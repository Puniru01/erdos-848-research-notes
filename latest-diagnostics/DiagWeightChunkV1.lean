import Mathlib

namespace DiagWeightDiagnostic
private def isSqfreeBool (n : ℕ) : Bool :=
  if n == 0 then false
  else
    let rec go (d : ℕ) (fuel : ℕ) : Bool :=
      match fuel with
      | 0 => true
      | f + 1 =>
        if d * d > n then true
        else if n % (d * d) == 0 then false
        else go (d + 1) f
    go 2 n


private def diagBadPrimes120 : List ℕ :=
  [3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107]


private def isDiagAdmissible120 (d : ℕ) : Bool :=
  2 ≤ d && d < 14400 && isSqfreeBool d && (d % 4 == 1 || d % 4 == 2) &&
  diagBadPrimes120.all (fun q => d % q != 0)


private def diagBands120 (d : ℕ) : ℕ :=
  if 3600 ≤ d then 1
  else if 900 ≤ d then 2
  else if 225 ≤ d then 3
  else if 57 ≤ d then 4
  else if 15 ≤ d then 5
  else if 4 ≤ d then 6
  else 7


private def diagWeightRange (start len : ℕ) : ℕ :=
  ((List.range' start len).filter isDiagAdmissible120 |>.map diagBands120).sum

private lemma diagWeightRange_add (start a b : ℕ) :
    diagWeightRange start (a+b) = diagWeightRange start a + diagWeightRange (start+a) b := by
  unfold diagWeightRange
  rw [← List.range'_append_1, List.filter_append, List.map_append, List.sum_append]

private def diagWeightTree : ℕ → ℕ → ℕ
  | 0, start => diagWeightRange start 900
  | k+1, start => diagWeightTree k start + diagWeightTree k (start + 900 * 2^k)

private lemma diagWeightTree_eq (k start : ℕ) :
    diagWeightTree k start = diagWeightRange start (900 * 2^k) := by
  induction k generalizing start with
  | zero => simp only [diagWeightTree, pow_zero, Nat.mul_one]
  | succ k ih =>
    have hlen : 900 * 2^(k+1) = 900 * 2^k + 900 * 2^k := by omega
    rw [diagWeightTree, ih, ih, ← diagWeightRange_add, hlen]

private lemma diagWeightChunk_0 : diagWeightRange 0 900 = 608 := by
  decide +kernel

private lemma diagWeightChunk_1 : diagWeightRange 900 900 = 370 := by
  decide +kernel

private lemma diagWeightChunk_2 : diagWeightRange 1800 900 = 358 := by
  decide +kernel

private lemma diagWeightChunk_3 : diagWeightRange 2700 900 = 356 := by
  decide +kernel

private lemma diagWeightChunk_4 : diagWeightRange 3600 900 = 175 := by
  decide +kernel

private lemma diagWeightChunk_5 : diagWeightRange 4500 900 = 174 := by
  decide +kernel

private lemma diagWeightChunk_6 : diagWeightRange 5400 900 = 172 := by
  decide +kernel

private lemma diagWeightChunk_7 : diagWeightRange 6300 900 = 175 := by
  decide +kernel

private lemma diagWeightChunk_8 : diagWeightRange 7200 900 = 178 := by
  decide +kernel

private lemma diagWeightChunk_9 : diagWeightRange 8100 900 = 164 := by
  decide +kernel

private lemma diagWeightChunk_10 : diagWeightRange 9000 900 = 171 := by
  decide +kernel

private lemma diagWeightChunk_11 : diagWeightRange 9900 900 = 168 := by
  decide +kernel

private lemma diagWeightChunk_12 : diagWeightRange 10800 900 = 171 := by
  decide +kernel

private lemma diagWeightChunk_13 : diagWeightRange 11700 900 = 170 := by
  decide +kernel

private lemma diagWeightChunk_14 : diagWeightRange 12600 900 = 172 := by
  decide +kernel

private lemma diagWeightChunk_15 : diagWeightRange 13500 900 = 162 := by
  decide +kernel

private lemma diag_weight_120_le :
    ((List.range 14400).filter isDiagAdmissible120 |>.map diagBands120).sum ≤ 3744 := by
  have h : diagWeightTree 4 0 = 3744 := by
    simp only [diagWeightTree]
    norm_num only [diagWeightChunk_0, diagWeightChunk_1, diagWeightChunk_2, diagWeightChunk_3, diagWeightChunk_4, diagWeightChunk_5, diagWeightChunk_6, diagWeightChunk_7, diagWeightChunk_8, diagWeightChunk_9, diagWeightChunk_10, diagWeightChunk_11, diagWeightChunk_12, diagWeightChunk_13, diagWeightChunk_14, diagWeightChunk_15]
  have hlen : 900 * 2^4 = 14400 := by decide
  rw [diagWeightTree_eq, hlen] at h
  rw [List.range_eq_range']
  change diagWeightRange 0 14400 ≤ 3744
  exact h.le

end DiagWeightDiagnostic
