import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Sqrt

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

private lemma diagWeightRange_add_le (start a b c d : ℕ)
    (ha : diagWeightRange start a ≤ c) (hb : diagWeightRange (start+a) b ≤ d) :
    diagWeightRange start (a+b) ≤ c+d :=
  Nat.le_trans (Nat.le_of_eq (diagWeightRange_add start a b)) (Nat.add_le_add ha hb)

private lemma diagWeightRange_to_range (n c : ℕ) (h : diagWeightRange 0 n ≤ c) :
    ((List.range n).filter isDiagAdmissible120 |>.map diagBands120).sum ≤ c := by
  have heq := congrArg
    (fun L : List ℕ => ((L.filter isDiagAdmissible120).map diagBands120).sum)
    (List.range_eq_range' (n := n))
  exact Nat.le_trans (Nat.le_of_eq heq) h

private lemma diagWeightChunk_0 : diagWeightRange 0 900 ≤ 608 := by
  decide +kernel

private lemma diagWeightChunk_1 : diagWeightRange 900 900 ≤ 370 := by
  decide +kernel

private lemma diagWeightChunk_2 : diagWeightRange 1800 900 ≤ 358 := by
  decide +kernel

private lemma diagWeightChunk_3 : diagWeightRange 2700 900 ≤ 356 := by
  decide +kernel

private lemma diagWeightChunk_4 : diagWeightRange 3600 900 ≤ 175 := by
  decide +kernel

private lemma diagWeightChunk_5 : diagWeightRange 4500 900 ≤ 174 := by
  decide +kernel

private lemma diagWeightChunk_6 : diagWeightRange 5400 900 ≤ 172 := by
  decide +kernel

private lemma diagWeightChunk_7 : diagWeightRange 6300 900 ≤ 175 := by
  decide +kernel

private lemma diagWeightChunk_8 : diagWeightRange 7200 900 ≤ 178 := by
  decide +kernel

private lemma diagWeightChunk_9 : diagWeightRange 8100 900 ≤ 164 := by
  decide +kernel

private lemma diagWeightChunk_10 : diagWeightRange 9000 900 ≤ 171 := by
  decide +kernel

private lemma diagWeightChunk_11 : diagWeightRange 9900 900 ≤ 168 := by
  decide +kernel

private lemma diagWeightChunk_12 : diagWeightRange 10800 900 ≤ 171 := by
  decide +kernel

private lemma diagWeightChunk_13 : diagWeightRange 11700 900 ≤ 170 := by
  decide +kernel

private lemma diagWeightChunk_14 : diagWeightRange 12600 900 ≤ 172 := by
  decide +kernel

private lemma diagWeightChunk_15 : diagWeightRange 13500 900 ≤ 162 := by
  decide +kernel

private lemma diagWeightNode_1_0 : diagWeightRange 0 1800 ≤ 978 :=
  diagWeightRange_add_le 0 900 900 608 370 diagWeightChunk_0 diagWeightChunk_1

private lemma diagWeightNode_1_1 : diagWeightRange 1800 1800 ≤ 714 :=
  diagWeightRange_add_le 1800 900 900 358 356 diagWeightChunk_2 diagWeightChunk_3

private lemma diagWeightNode_1_2 : diagWeightRange 3600 1800 ≤ 349 :=
  diagWeightRange_add_le 3600 900 900 175 174 diagWeightChunk_4 diagWeightChunk_5

private lemma diagWeightNode_1_3 : diagWeightRange 5400 1800 ≤ 347 :=
  diagWeightRange_add_le 5400 900 900 172 175 diagWeightChunk_6 diagWeightChunk_7

private lemma diagWeightNode_1_4 : diagWeightRange 7200 1800 ≤ 342 :=
  diagWeightRange_add_le 7200 900 900 178 164 diagWeightChunk_8 diagWeightChunk_9

private lemma diagWeightNode_1_5 : diagWeightRange 9000 1800 ≤ 339 :=
  diagWeightRange_add_le 9000 900 900 171 168 diagWeightChunk_10 diagWeightChunk_11

private lemma diagWeightNode_1_6 : diagWeightRange 10800 1800 ≤ 341 :=
  diagWeightRange_add_le 10800 900 900 171 170 diagWeightChunk_12 diagWeightChunk_13

private lemma diagWeightNode_1_7 : diagWeightRange 12600 1800 ≤ 334 :=
  diagWeightRange_add_le 12600 900 900 172 162 diagWeightChunk_14 diagWeightChunk_15

private lemma diagWeightNode_2_0 : diagWeightRange 0 3600 ≤ 1692 :=
  diagWeightRange_add_le 0 1800 1800 978 714 diagWeightNode_1_0 diagWeightNode_1_1

private lemma diagWeightNode_2_1 : diagWeightRange 3600 3600 ≤ 696 :=
  diagWeightRange_add_le 3600 1800 1800 349 347 diagWeightNode_1_2 diagWeightNode_1_3

private lemma diagWeightNode_2_2 : diagWeightRange 7200 3600 ≤ 681 :=
  diagWeightRange_add_le 7200 1800 1800 342 339 diagWeightNode_1_4 diagWeightNode_1_5

private lemma diagWeightNode_2_3 : diagWeightRange 10800 3600 ≤ 675 :=
  diagWeightRange_add_le 10800 1800 1800 341 334 diagWeightNode_1_6 diagWeightNode_1_7

private lemma diagWeightNode_3_0 : diagWeightRange 0 7200 ≤ 2388 :=
  diagWeightRange_add_le 0 3600 3600 1692 696 diagWeightNode_2_0 diagWeightNode_2_1

private lemma diagWeightNode_3_1 : diagWeightRange 7200 7200 ≤ 1356 :=
  diagWeightRange_add_le 7200 3600 3600 681 675 diagWeightNode_2_2 diagWeightNode_2_3

private lemma diagWeightNode_4_0 : diagWeightRange 0 14400 ≤ 3744 :=
  diagWeightRange_add_le 0 7200 7200 2388 1356 diagWeightNode_3_0 diagWeightNode_3_1

private lemma diag_weight_120_le :
    ((List.range 14400).filter isDiagAdmissible120 |>.map diagBands120).sum ≤ 3744 := by
  exact diagWeightRange_to_range 14400 3744 diagWeightNode_4_0

end DiagWeightDiagnostic
