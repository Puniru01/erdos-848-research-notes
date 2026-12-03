import Mathlib.Data.List.Basic

namespace QRNumeric848
private def isQRBool (q d : ℕ) : Bool :=
  if q == 2 then d % 2 == 1
  else d % q != 0 && (d % q) ^ ((q - 1) / 2) % q == 1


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


private def maxTailOfList : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, rem => if p ≤ rem then 1 + maxTailOfList ps (rem / p) else 0


private def checkQRTree (N_hi : ℕ) (tailList : List ℕ) (w : ℕ → ℕ) (mult bound : ℕ) :
    List ℕ → ℕ → ℕ → List ℕ → Bool
  | [], prod, k_cnt, D =>
    let t := maxTailOfList tailList (N_hi / prod)
    decide (mult * 2 ^ (k_cnt + t) * (D.map w).sum ≤ bound)
  | q :: qs, prod, k_cnt, D =>
    checkQRTree N_hi tailList w mult bound qs prod k_cnt D &&
    (if prod * q < N_hi then
      checkQRTree N_hi tailList w mult bound qs (prod * q) (k_cnt + 1) (D.filter (isQRBool q))
    else true)


private def D_mod25_40 : List ℕ :=
  (List.range 1601).filter (fun d => 1 ≤ d && (d % 5 == 2 || d % 5 == 3) && isSqfreeBool d)

private def D_mod25_48 : List ℕ :=
  (List.range 2305).filter (fun d => 1 ≤ d && (d % 5 == 2 || d % 5 == 3) && isSqfreeBool d)

private def D_sqf_40 : List ℕ :=
  (List.range 1601).filter (fun d => 1 ≤ d && isSqfreeBool d)

private def D_sqf_48 : List ℕ :=
  (List.range 2305).filter (fun d => 1 ≤ d && isSqfreeBool d)


private lemma checkQRTree_cons_true (N_hi : ℕ) (tailList : List ℕ) (w : ℕ → ℕ)
    (mult bound q prod k : ℕ) (qs D : List ℕ)
    (left : checkQRTree N_hi tailList w mult bound qs prod k D = true)
    (right : prod * q < N_hi →
      checkQRTree N_hi tailList w mult bound qs (prod*q) (k+1) (D.filter (isQRBool q)) = true) :
    checkQRTree N_hi tailList w mult bound (q::qs) prod k D = true := by
  rw [checkQRTree, left]
  simp only [Bool.true_and]
  split_ifs with h
  · exact right h
  · rfl



set_option maxHeartbeats 0 in
private lemma cert_gen_even4_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun d => 1 + 40 / d) 4 12416
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 4 0 (D_sqf_40.filter (fun d => d % 4 == 1)) = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel


end QRNumeric848
