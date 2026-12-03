import P848DSmall15
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Zify

namespace Small848
section

namespace Erdos848Coverage

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def table : { bs : List (List Nat) // SmallSieve848.smallRoots = SmallSieve848.rootsInBlocks 5 bs } :=
  ⟨_,rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def cold (e : Nat × Nat) : Bool := Dense.roots.contains e || checkPair 5000000 ordinaryMark e

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def okBlocks : Nat → List (List Nat) → Prop
  | _, [] => True
  | s, cs::bs => (SmallSieve848.rowRoots s cs).all cold = true ∧ okBlocks (s+1000) bs

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem blocks_imply (s : Nat) (bs : List (List Nat)) (h : okBlocks s bs) :
    (SmallSieve848.rootsInBlocks s bs).all cold = true := by
  induction bs generalizing s with
  | nil => rfl
  | cons cs bs ih =>
    obtain ⟨hh,ht⟩ := h
    simp only [SmallSieve848.rootsInBlocks, List.all_append, hh, ih (s+1000) ht, Bool.and_self]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def firstRoots : List (Nat × Nat) := [(5,7),(13,70),(17,38),(29,41),(37,117),(41,378),(53,500),(61,682),(73,776),(89,3861),(97,4052),(101,515),(109,5744),(113,1710),(137,6613),(149,1744),(157,11018),(173,13241),(181,3458),(193,5099),(197,1393),(229,16610),(233,26884),(241,15006),(257,2072),(269,13637),(277,31361),(281,4443),(293,26508),(313,7850),(317,37520),(337,31152),(349,39922),(353,37107),(373,6072),(389,4005),(397,32491),(401,4030),(409,43211),(421,12238),(433,55603),(449,51119),(457,21131),(461,55368),(509,95391),(521,25294),(541,70382),(557,109054),(569,5604),(577,6948),(593,123267),(601,106853),(613,21490),(617,155907),(641,182839),(653,51438),(661,158746),(673,97643),(677,8827),(701,243813),(709,60169),(733,34831),(757,243667),(761,29718),(769,119257),(773,205301),(797,112162),(809,282832),(821,29851),(829,115814),(853,273293),(857,28488),(877,183444),(881,262925),(929,254222),(937,253186),(941,428999),(953,417925),(977,365650),(997,98864)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem first_eq : SmallSieve848.rowRoots 5 (table.1.getD 0 []) = firstRoots := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point5 : cold (5,7) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point13 : cold (13,70) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point17 : cold (17,38) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point29 : cold (29,41) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point37 : cold (37,117) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point41 : cold (41,378) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point53 : cold (53,500) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point61 : cold (61,682) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point73 : cold (73,776) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point89 : cold (89,3861) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point97 : cold (97,4052) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point101 : cold (101,515) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point109 : cold (109,5744) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point113 : cold (113,1710) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point137 : cold (137,6613) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point149 : cold (149,1744) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point157 : cold (157,11018) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point173 : cold (173,13241) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point181 : cold (181,3458) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point193 : cold (193,5099) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point197 : cold (197,1393) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point229 : cold (229,16610) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point233 : cold (233,26884) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point241 : cold (241,15006) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point257 : cold (257,2072) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point269 : cold (269,13637) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point277 : cold (277,31361) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point281 : cold (281,4443) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point293 : cold (293,26508) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point313 : cold (313,7850) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point317 : cold (317,37520) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point337 : cold (337,31152) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point349 : cold (349,39922) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point353 : cold (353,37107) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point373 : cold (373,6072) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point389 : cold (389,4005) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point397 : cold (397,32491) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point401 : cold (401,4030) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point409 : cold (409,43211) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point421 : cold (421,12238) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point433 : cold (433,55603) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point449 : cold (449,51119) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point457 : cold (457,21131) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point461 : cold (461,55368) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point509 : cold (509,95391) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point521 : cold (521,25294) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point541 : cold (541,70382) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point557 : cold (557,109054) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point569 : cold (569,5604) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point577 : cold (577,6948) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point593 : cold (593,123267) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point601 : cold (601,106853) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point613 : cold (613,21490) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point617 : cold (617,155907) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point641 : cold (641,182839) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point653 : cold (653,51438) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point661 : cold (661,158746) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point673 : cold (673,97643) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point677 : cold (677,8827) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point701 : cold (701,243813) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point709 : cold (709,60169) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point733 : cold (733,34831) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point757 : cold (757,243667) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point761 : cold (761,29718) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point769 : cold (769,119257) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point773 : cold (773,205301) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point797 : cold (797,112162) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point809 : cold (809,282832) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point821 : cold (821,29851) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point829 : cold (829,115814) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point853 : cold (853,273293) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point857 : cold (857,28488) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point877 : cold (877,183444) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point881 : cold (881,262925) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point929 : cold (929,254222) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point937 : cold (937,253186) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point941 : cold (941,428999) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point953 : cold (953,417925) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point977 : cold (977,365650) = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem point997 : cold (997,98864) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c0 : (SmallSieve848.rowRoots 5 (table.1.getD 0 [])).all cold = true := by
  rw [first_eq]
  simp only [firstRoots, List.all_nil, List.all_cons, point5,point13,point17,point29,point37,point41,point53,point61,point73,point89,point97,point101,point109,point113,point137,point149,point157,point173,point181,point193,point197,point229,point233,point241,point257,point269,point277,point281,point293,point313,point317,point337,point349,point353,point373,point389,point397,point401,point409,point421,point433,point449,point457,point461,point509,point521,point541,point557,point569,point577,point593,point601,point613,point617,point641,point653,point661,point673,point677,point701,point709,point733,point757,point761,point769,point773,point797,point809,point821,point829,point853,point857,point877,point881,point929,point937,point941,point953,point977,point997, Bool.and_self]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c1 : (SmallSieve848.rowRoots 1005 (table.1.getD 1 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c2 : (SmallSieve848.rowRoots 2005 (table.1.getD 2 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c3 : (SmallSieve848.rowRoots 3005 (table.1.getD 3 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c4 : (SmallSieve848.rowRoots 4005 (table.1.getD 4 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c5 : (SmallSieve848.rowRoots 5005 (table.1.getD 5 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c6 : (SmallSieve848.rowRoots 6005 (table.1.getD 6 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c7 : (SmallSieve848.rowRoots 7005 (table.1.getD 7 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c8 : (SmallSieve848.rowRoots 8005 (table.1.getD 8 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c9 : (SmallSieve848.rowRoots 9005 (table.1.getD 9 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c10 : (SmallSieve848.rowRoots 10005 (table.1.getD 10 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c11 : (SmallSieve848.rowRoots 11005 (table.1.getD 11 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c12 : (SmallSieve848.rowRoots 12005 (table.1.getD 12 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c13 : (SmallSieve848.rowRoots 13005 (table.1.getD 13 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c14 : (SmallSieve848.rowRoots 14005 (table.1.getD 14 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c15 : (SmallSieve848.rowRoots 15005 (table.1.getD 15 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c16 : (SmallSieve848.rowRoots 16005 (table.1.getD 16 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c17 : (SmallSieve848.rowRoots 17005 (table.1.getD 17 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c18 : (SmallSieve848.rowRoots 18005 (table.1.getD 18 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c19 : (SmallSieve848.rowRoots 19005 (table.1.getD 19 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c20 : (SmallSieve848.rowRoots 20005 (table.1.getD 20 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c21 : (SmallSieve848.rowRoots 21005 (table.1.getD 21 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c22 : (SmallSieve848.rowRoots 22005 (table.1.getD 22 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c23 : (SmallSieve848.rowRoots 23005 (table.1.getD 23 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c24 : (SmallSieve848.rowRoots 24005 (table.1.getD 24 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c25 : (SmallSieve848.rowRoots 25005 (table.1.getD 25 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c26 : (SmallSieve848.rowRoots 26005 (table.1.getD 26 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c27 : (SmallSieve848.rowRoots 27005 (table.1.getD 27 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c28 : (SmallSieve848.rowRoots 28005 (table.1.getD 28 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c29 : (SmallSieve848.rowRoots 29005 (table.1.getD 29 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c30 : (SmallSieve848.rowRoots 30005 (table.1.getD 30 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c31 : (SmallSieve848.rowRoots 31005 (table.1.getD 31 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c32 : (SmallSieve848.rowRoots 32005 (table.1.getD 32 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c33 : (SmallSieve848.rowRoots 33005 (table.1.getD 33 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c34 : (SmallSieve848.rowRoots 34005 (table.1.getD 34 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c35 : (SmallSieve848.rowRoots 35005 (table.1.getD 35 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c36 : (SmallSieve848.rowRoots 36005 (table.1.getD 36 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c37 : (SmallSieve848.rowRoots 37005 (table.1.getD 37 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c38 : (SmallSieve848.rowRoots 38005 (table.1.getD 38 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c39 : (SmallSieve848.rowRoots 39005 (table.1.getD 39 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c40 : (SmallSieve848.rowRoots 40005 (table.1.getD 40 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c41 : (SmallSieve848.rowRoots 41005 (table.1.getD 41 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c42 : (SmallSieve848.rowRoots 42005 (table.1.getD 42 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c43 : (SmallSieve848.rowRoots 43005 (table.1.getD 43 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c44 : (SmallSieve848.rowRoots 44005 (table.1.getD 44 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c45 : (SmallSieve848.rowRoots 45005 (table.1.getD 45 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c46 : (SmallSieve848.rowRoots 46005 (table.1.getD 46 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c47 : (SmallSieve848.rowRoots 47005 (table.1.getD 47 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c48 : (SmallSieve848.rowRoots 48005 (table.1.getD 48 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c49 : (SmallSieve848.rowRoots 49005 (table.1.getD 49 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c50 : (SmallSieve848.rowRoots 50005 (table.1.getD 50 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c51 : (SmallSieve848.rowRoots 51005 (table.1.getD 51 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c52 : (SmallSieve848.rowRoots 52005 (table.1.getD 52 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c53 : (SmallSieve848.rowRoots 53005 (table.1.getD 53 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c54 : (SmallSieve848.rowRoots 54005 (table.1.getD 54 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c55 : (SmallSieve848.rowRoots 55005 (table.1.getD 55 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c56 : (SmallSieve848.rowRoots 56005 (table.1.getD 56 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c57 : (SmallSieve848.rowRoots 57005 (table.1.getD 57 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c58 : (SmallSieve848.rowRoots 58005 (table.1.getD 58 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c59 : (SmallSieve848.rowRoots 59005 (table.1.getD 59 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c60 : (SmallSieve848.rowRoots 60005 (table.1.getD 60 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c61 : (SmallSieve848.rowRoots 61005 (table.1.getD 61 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c62 : (SmallSieve848.rowRoots 62005 (table.1.getD 62 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c63 : (SmallSieve848.rowRoots 63005 (table.1.getD 63 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c64 : (SmallSieve848.rowRoots 64005 (table.1.getD 64 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c65 : (SmallSieve848.rowRoots 65005 (table.1.getD 65 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c66 : (SmallSieve848.rowRoots 66005 (table.1.getD 66 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c67 : (SmallSieve848.rowRoots 67005 (table.1.getD 67 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c68 : (SmallSieve848.rowRoots 68005 (table.1.getD 68 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c69 : (SmallSieve848.rowRoots 69005 (table.1.getD 69 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c70 : (SmallSieve848.rowRoots 70005 (table.1.getD 70 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c71 : (SmallSieve848.rowRoots 71005 (table.1.getD 71 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c72 : (SmallSieve848.rowRoots 72005 (table.1.getD 72 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c73 : (SmallSieve848.rowRoots 73005 (table.1.getD 73 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c74 : (SmallSieve848.rowRoots 74005 (table.1.getD 74 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c75 : (SmallSieve848.rowRoots 75005 (table.1.getD 75 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c76 : (SmallSieve848.rowRoots 76005 (table.1.getD 76 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c77 : (SmallSieve848.rowRoots 77005 (table.1.getD 77 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c78 : (SmallSieve848.rowRoots 78005 (table.1.getD 78 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c79 : (SmallSieve848.rowRoots 79005 (table.1.getD 79 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c80 : (SmallSieve848.rowRoots 80005 (table.1.getD 80 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c81 : (SmallSieve848.rowRoots 81005 (table.1.getD 81 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c82 : (SmallSieve848.rowRoots 82005 (table.1.getD 82 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c83 : (SmallSieve848.rowRoots 83005 (table.1.getD 83 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c84 : (SmallSieve848.rowRoots 84005 (table.1.getD 84 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c85 : (SmallSieve848.rowRoots 85005 (table.1.getD 85 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c86 : (SmallSieve848.rowRoots 86005 (table.1.getD 86 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c87 : (SmallSieve848.rowRoots 87005 (table.1.getD 87 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c88 : (SmallSieve848.rowRoots 88005 (table.1.getD 88 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c89 : (SmallSieve848.rowRoots 89005 (table.1.getD 89 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c90 : (SmallSieve848.rowRoots 90005 (table.1.getD 90 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c91 : (SmallSieve848.rowRoots 91005 (table.1.getD 91 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c92 : (SmallSieve848.rowRoots 92005 (table.1.getD 92 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c93 : (SmallSieve848.rowRoots 93005 (table.1.getD 93 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c94 : (SmallSieve848.rowRoots 94005 (table.1.getD 94 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c95 : (SmallSieve848.rowRoots 95005 (table.1.getD 95 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c96 : (SmallSieve848.rowRoots 96005 (table.1.getD 96 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c97 : (SmallSieve848.rowRoots 97005 (table.1.getD 97 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c98 : (SmallSieve848.rowRoots 98005 (table.1.getD 98 [])).all cold = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem c99 : (SmallSieve848.rowRoots 99005 (table.1.getD 99 [])).all cold = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem all_cold_blocks : okBlocks 5 table.1 :=
  ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,c96,c97,c98,c99,trivial⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem checked_cold :
    SmallSieve848.smallRoots.all (fun t => Dense.roots.contains t || checkPair 5000000 ordinaryMark t) = true := by
  rw [table.2]
  exact blocks_imply 5 table.1 all_cold_blocks

end Erdos848Coverage

end


end Small848
