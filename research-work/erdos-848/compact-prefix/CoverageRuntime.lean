import PackedMarks848

namespace Erdos848Coverage

def visit (L : Nat) (marked : Nat → Bool) (x : Nat) : Bool :=
  decide (L < x) || decide (x % 25 = 7) || decide (x % 25 = 18) || marked x

def occursByte (p i : Nat) : Nat → Bool
  | 0 => false
  | n+1 => if p=0 then false else decide (p%256-1=i) || occursByte (p >>> 8) i n

def ordinaryMark (x : Nat) : Bool :=
  occursByte (Masked848.packedAt ((x-1)/250)) ((x-1)%250) 250

def allNat (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allNat f n

theorem allNat_ok {f : Nat → Bool} {n j : Nat} (h : allNat f n = true)
    (hj : j < n) : f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : f n = true ∧ allNat f n = true := by
      simpa only [allNat, Bool.and_eq_true] using h
    by_cases he : j=n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

theorem allNat_of_forall {f : Nat → Bool} {n : Nat}
    (h : ∀ j<n, f j = true) : allNat f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f n && allNat f n) = true
    rw [h n (by omega), ih (fun j hj => h j (by omega))]
    rfl

def checkPair (L : Nat) (marked : Nat → Bool) (pair : Nat × Nat) : Bool :=
  let p := pair.1
  let r := pair.2
  let m := p*p
  if p=5 ∧ (r=7 ∨ r=18) then true else
    allNat (fun j => visit L marked (r+j*m)) (L/m+1) &&
      allNat (fun j => visit L marked (m-r+j*m)) (L/m+1)

def span (m r start count : Nat) : Bool :=
  allNat (fun j => visit 5000000 ordinaryMark (r+(j+start)*m)) count

theorem join_spans {m r start a b : Nat} (left : span m r start a = true)
    (right : span m r (start+a) b = true) : span m r start (a+b) = true := by
  apply allNat_of_forall
  intro j hj
  by_cases hlo : j<a
  · exact allNat_ok (f := fun y => visit 5000000 ordinaryMark (r+(y+start)*m)) left hlo
  · have hs : j-a < b := by omega
    have ht := allNat_ok right hs
    have he : j-a+(start+a) = j+start := by omega
    change visit 5000000 ordinaryMark (r + (j-a+(start+a))*m) = true at ht
    simpa only [he] using ht

end Erdos848Coverage
