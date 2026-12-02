"""Recompute the published greedy states with ordinary Python integers."""
import ast
import hashlib
import json
import math
from pathlib import Path
import re
import time


here = Path(__file__).resolve().parent
upstream = here.parent / "alternatives/compact-upstream/proofs/Erdos848.erdos_848.R1.H1.lean"
raw = upstream.read_bytes()
source = raw.decode("utf-8")
states = {int(k): ast.literal_eval(xs) for k, xs in re.findall(
    r"^private def W(\d+) : List \(Nat × List Nat\) := (\[.*\])$", source, re.M)}
assert set(states) == set(range(101))
is_prime = bytearray(b"\1") * 29252
is_prime[:2] = b"\0\0"
for p in range(2, math.isqrt(len(is_prime) - 1) + 1):
    if is_prime[p]:
        for j in range(p * p, len(is_prime), p):
            is_prime[j] = 0
P_all = math.prod(n for n, b in enumerate(is_prime) if b)
P_one = math.prod(n for n, b in enumerate(is_prime) if b and n % 4 == 1)
for name, value in [("PA", P_all), ("P1", P_one)]:
    literal = re.search(rf"^def {name} : Nat := (0x[0-9a-fA-F]+)$", source, re.M)
    assert literal and int(literal[1], 16) == value, name


def square_check(m):
    return (m % 7 in (1, 2, 4) and m % 11 in (1, 3, 4, 5, 9)
            and m % 13 in (1, 3, 4, 9, 10, 12) and m % 17 in (1, 2, 4, 8, 9, 13, 15, 16)
            and math.isqrt(m) ** 2 == m)


def sq_self(v):
    n = v * v + 1
    g = math.gcd(n, P_one)
    m = n // g
    return (math.gcd(g, m) == 1 and
            (m < 855621001 or m % 120 % 48 > 2 or not square_check(m // 2 if m % 2 == 0 else m)))


def sq_pair(u, v):
    n = u * v + 1
    g = math.gcd(n, P_all)
    m = n // g
    return math.gcd(g, m) == 1 and (m < 855621001 or m % 120 % 48 != 1 or not square_check(m))


def fits(v, xs):
    return all(sq_pair(u, v) for u in xs)


def insert(v, window):
    r = v % 25
    if r == 7:
        window.insert(0, (0, [v]))
        del window[24:]
    elif r == 18:
        zero, first = window[0]
        assert zero == 0
        if fits(v, first):
            window[0] = (v, first)
            return
        for i, (w, xs) in enumerate(window[1:], 1):
            if w and fits(w, first) and fits(v, xs):
                window[i] = (v, xs)
                window[0] = (w, first)
                return
        raise ValueError(f"No swap for {v}")
    elif not sq_self(v):
        for i, (w, xs) in enumerate(window):
            if (w == 0 or sq_pair(w, v)) and fits(v, xs):
                window[i] = (w, [v, *xs])
                return
        raise ValueError(f"No compatible class for {v}")


start = time.monotonic()
cpu = time.process_time()
assert states[0] == [(18, [7])]
window = [(18, [7])]
checked = []
for k in range(1, 101):
    lo = 26 if k == 1 else 50000 * (k - 1) + 1
    hi = 50000 * k
    for v in range(lo, hi + 1):
        insert(v, window)
    assert window == states[k], f"State mismatch at {hi}"
    checked.append({"step": k, "lo": lo, "hi": hi, "classes_saved": len(window)})
result = {"audit": "Python integer replay of the published checkpoints",
          "upstream_sha256": hashlib.sha256(raw).hexdigest(),
          "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
          "prime_products_match": True, "initial_state_at": 25, "matched_checkpoints": len(checked),
          "seconds": round(time.monotonic() - start, 2), "cpu_seconds": round(time.process_time() - cpu, 2),
          "checkpoints": checked}
(here / "checked/prefix_values.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
print("Matched", len(checked), "checkpoints up to", hi, "in", result["seconds"], "seconds")
