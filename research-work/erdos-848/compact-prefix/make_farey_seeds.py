"""Generate short-denominator Farey brackets; Lean verifies all inequalities."""
from math import isqrt
from pathlib import Path


def packed_seed(k):
    a = isqrt(k)
    if a*a == k or k % 4 not in (1, 2):
        return 0
    b = d = 1
    c = a + 1
    while b+d <= 100000:
        u, s = a+c, b+d
        if u*u < k*s*s:
            a, b = u, s
        else:
            c, d = u, s
    assert max(a,c) < 2**23 and max(b,d) < 2**17
    return a + (b << 23) + (c << 40) + (d << 63)


def main():
    lines = ['namespace Erdos848Farey', '']
    rows = []
    for j in range(50):
        name = f'private def seedRow{j} : List Nat := '
        words = [str(packed_seed(k)) for k in range(50*j, 50*j + 50)]
        lines.extend([name + '[' + ','.join(words) + ']', ''])
        rows.append(f'seedRow{j}')
    lines.extend([
        'private def seedRows : List (List Nat) := [' + ','.join(rows) + ']',
        '',
        'def seed (k : Nat) : Nat × Nat × Nat × Nat :=',
        '  let n := (seedRows.getD (k/50) []).getD (k%50) 0',
        '  (n%8388608, (n/8388608)%131072, (n/1099511627776)%8388608, n/9223372036854775808)',
        '',
        'end Erdos848Farey',
    ])
    Path(__file__).with_name('FareySeeds.lean').write_text('\n'.join(lines) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
