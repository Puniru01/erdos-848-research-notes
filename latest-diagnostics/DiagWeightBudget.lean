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


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma diag_weight_120_le :
    ((List.range 14400).filter isDiagAdmissible120 |>.map diagBands120).sum ≤ 3744 := by
  decide +kernel


end DiagWeightDiagnostic
