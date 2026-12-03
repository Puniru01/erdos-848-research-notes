"""Verify archived bytes and provenance; optionally run the pinned static guard."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy


def digest(data):
    return hashlib.sha256(data).hexdigest()


def verify(root, static):
    manifest = json.loads((root / "SHA256SUMS.json").read_text(encoding="utf8"))
    for relative, expected in manifest.items():
        path = root / relative
        if not path.resolve().is_relative_to(root.resolve()):
            raise ValueError("Path outside archive")
        if digest(path.read_bytes()) != expected:
            raise ValueError("SHA-256 mismatch for " + relative)
    publication = json.loads((root / "PUBLICATION.json").read_text(encoding="utf8"))
    for label in ["current_candidate", "sidechat_original"]:
        record = publication[label]
        content = (root / record["path"]).read_bytes()
        if len(content) != record["bytes"] or digest(content) != record["sha256"]:
            raise ValueError("Candidate record mismatch for " + label)
    status = json.loads((root / publication["candidate_status_path"]).read_text(encoding="utf8"))
    current = publication["current_candidate"]
    if (status["sha256"], status["bytes"]) != (current["sha256"], current["bytes"]):
        raise ValueError("Status file disagrees with candidate")
    if status["whole_file_compilation"] != "unverified" or status["whole_file_kernel_replay"] != "unverified":
        raise ValueError("Unexpected whole-file validation claim")
    frozen = publication.get("frozen_statement")
    if frozen:
        frozen_bytes = (root / frozen["path"]).read_bytes()
        if digest(frozen_bytes) != frozen["sha256"]:
            raise ValueError("Frozen statement hash mismatch")
        if frozen_bytes not in (root / current["path"]).read_bytes():
            raise ValueError("Frozen statement missing from candidate")
    upstream = root / "research-work/erdos-848/alternatives/compact-upstream"
    blobs = json.loads((upstream / "blobs.json").read_text(encoding="utf8"))
    for relative, expected in blobs.items():
        content = (upstream / relative).read_bytes()
        header = ("blob " + str(len(content))).encode() + b"\0"
        if hashlib.sha1(header + content).hexdigest() != expected:
            raise ValueError("Upstream Git blob mismatch for " + relative)
    print("Archive hashes verified for", len(manifest), "files")
    print("Pinned upstream Git blobs verified for", len(blobs), "files")
    if static:
        checkout = root / "research-work/erdos-848-checkout"
        guard = runpy.run_path(str(checkout / "tools/goldbach.py"))
        guard["local_check_proof"]((root / current["path"]).read_bytes(), {"imports": []}, checkout)
        print("Pinned platform local static guard passed")
    print("Whole-file Lean compilation and independent kernel replay remain unverified")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static", action="store_true")
    options = parser.parse_args()
    verify(Path(__file__).resolve().parent, options.static)
