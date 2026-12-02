"""Replace only the dense stepping function in the independently replayed checkpoint 50."""
from pathlib import Path

here = Path(__file__).resolve().parent
baseline = here.parent/'compact-mask/MaskedCheckpoint050.lean'
text = baseline.read_text(encoding='utf-8')
assert text.count('theorem check50 : runPacked ') == 1
text = text.replace('import MaskRuntime848', 'import EventRuntime848')
text = text.replace('theorem check50 : runPacked ', 'theorem check50 : Sparse848.runPacked ')
(here/'EventCheckpoint050.lean').write_bytes(text.encode())
word_start = text.index('private def words : List Nat :=')
word_end = text.index('\n\nset_option', word_start)
trace = 'import EventSound848\n\nnamespace Sparse848\n\n' + text[word_start:word_end]
trace += '\n\nset_option maxRecDepth 200000 in\nset_option maxHeartbeats 0 in\n'
trace += 'theorem trace50 : words.all blockAgrees = true := by decide +kernel\n\nend Sparse848\n'
(here/'EventTrace050.lean').write_bytes(trace.encode())
