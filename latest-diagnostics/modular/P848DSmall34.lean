import P848DSmall33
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

namespace Erdos848R1H1

theorem allSmall_masked (h : FullMaskCover) : ∀ N ≤ 5000000, ColoringOK N := by
  have u0 : Upto 25 MaskCheck848.W0 := start
  have u1 := advance_first h u0 MaskCheck848.endpoint1 (List.cons_ne_nil _ _)
  have u2 := advance_next h (i := 1) (by decide) (by decide) u1 MaskCheck848.endpoint2 (List.cons_ne_nil _ _)
  have u3 := advance_next h (i := 2) (by decide) (by decide) u2 MaskCheck848.endpoint3 (List.cons_ne_nil _ _)
  have u4 := advance_next h (i := 3) (by decide) (by decide) u3 MaskCheck848.endpoint4 (List.cons_ne_nil _ _)
  have u5 := advance_next h (i := 4) (by decide) (by decide) u4 MaskCheck848.endpoint5 (List.cons_ne_nil _ _)
  have u6 := advance_next h (i := 5) (by decide) (by decide) u5 MaskCheck848.endpoint6 (List.cons_ne_nil _ _)
  have u7 := advance_next h (i := 6) (by decide) (by decide) u6 MaskCheck848.endpoint7 (List.cons_ne_nil _ _)
  have u8 := advance_next h (i := 7) (by decide) (by decide) u7 MaskCheck848.endpoint8 (List.cons_ne_nil _ _)
  have u9 := advance_next h (i := 8) (by decide) (by decide) u8 MaskCheck848.endpoint9 (List.cons_ne_nil _ _)
  have u10 := advance_next h (i := 9) (by decide) (by decide) u9 MaskCheck848.endpoint10 (List.cons_ne_nil _ _)
  have u11 := advance_next h (i := 10) (by decide) (by decide) u10 MaskCheck848.endpoint11 (List.cons_ne_nil _ _)
  have u12 := advance_next h (i := 11) (by decide) (by decide) u11 MaskCheck848.endpoint12 (List.cons_ne_nil _ _)
  have u13 := advance_next h (i := 12) (by decide) (by decide) u12 MaskCheck848.endpoint13 (List.cons_ne_nil _ _)
  have u14 := advance_next h (i := 13) (by decide) (by decide) u13 MaskCheck848.endpoint14 (List.cons_ne_nil _ _)
  have u15 := advance_next h (i := 14) (by decide) (by decide) u14 MaskCheck848.endpoint15 (List.cons_ne_nil _ _)
  have u16 := advance_next h (i := 15) (by decide) (by decide) u15 MaskCheck848.endpoint16 (List.cons_ne_nil _ _)
  have u17 := advance_next h (i := 16) (by decide) (by decide) u16 MaskCheck848.endpoint17 (List.cons_ne_nil _ _)
  have u18 := advance_next h (i := 17) (by decide) (by decide) u17 MaskCheck848.endpoint18 (List.cons_ne_nil _ _)
  have u19 := advance_next h (i := 18) (by decide) (by decide) u18 MaskCheck848.endpoint19 (List.cons_ne_nil _ _)
  have u20 := advance_next h (i := 19) (by decide) (by decide) u19 MaskCheck848.endpoint20 (List.cons_ne_nil _ _)
  have u21 := advance_next h (i := 20) (by decide) (by decide) u20 MaskCheck848.endpoint21 (List.cons_ne_nil _ _)
  have u22 := advance_next h (i := 21) (by decide) (by decide) u21 MaskCheck848.endpoint22 (List.cons_ne_nil _ _)
  have u23 := advance_next h (i := 22) (by decide) (by decide) u22 MaskCheck848.endpoint23 (List.cons_ne_nil _ _)
  have u24 := advance_next h (i := 23) (by decide) (by decide) u23 MaskCheck848.endpoint24 (List.cons_ne_nil _ _)
  have u25 := advance_next h (i := 24) (by decide) (by decide) u24 MaskCheck848.endpoint25 (List.cons_ne_nil _ _)
  have u26 := advance_next h (i := 25) (by decide) (by decide) u25 MaskCheck848.endpoint26 (List.cons_ne_nil _ _)
  have u27 := advance_next h (i := 26) (by decide) (by decide) u26 MaskCheck848.endpoint27 (List.cons_ne_nil _ _)
  have u28 := advance_next h (i := 27) (by decide) (by decide) u27 MaskCheck848.endpoint28 (List.cons_ne_nil _ _)
  have u29 := advance_next h (i := 28) (by decide) (by decide) u28 MaskCheck848.endpoint29 (List.cons_ne_nil _ _)
  have u30 := advance_next h (i := 29) (by decide) (by decide) u29 MaskCheck848.endpoint30 (List.cons_ne_nil _ _)
  have u31 := advance_next h (i := 30) (by decide) (by decide) u30 MaskCheck848.endpoint31 (List.cons_ne_nil _ _)
  have u32 := advance_next h (i := 31) (by decide) (by decide) u31 MaskCheck848.endpoint32 (List.cons_ne_nil _ _)
  have u33 := advance_next h (i := 32) (by decide) (by decide) u32 MaskCheck848.endpoint33 (List.cons_ne_nil _ _)
  have u34 := advance_next h (i := 33) (by decide) (by decide) u33 MaskCheck848.endpoint34 (List.cons_ne_nil _ _)
  have u35 := advance_next h (i := 34) (by decide) (by decide) u34 MaskCheck848.endpoint35 (List.cons_ne_nil _ _)
  have u36 := advance_next h (i := 35) (by decide) (by decide) u35 MaskCheck848.endpoint36 (List.cons_ne_nil _ _)
  have u37 := advance_next h (i := 36) (by decide) (by decide) u36 MaskCheck848.endpoint37 (List.cons_ne_nil _ _)
  have u38 := advance_next h (i := 37) (by decide) (by decide) u37 MaskCheck848.endpoint38 (List.cons_ne_nil _ _)
  have u39 := advance_next h (i := 38) (by decide) (by decide) u38 MaskCheck848.endpoint39 (List.cons_ne_nil _ _)
  have u40 := advance_next h (i := 39) (by decide) (by decide) u39 MaskCheck848.endpoint40 (List.cons_ne_nil _ _)
  have u41 := advance_next h (i := 40) (by decide) (by decide) u40 MaskCheck848.endpoint41 (List.cons_ne_nil _ _)
  have u42 := advance_next h (i := 41) (by decide) (by decide) u41 MaskCheck848.endpoint42 (List.cons_ne_nil _ _)
  have u43 := advance_next h (i := 42) (by decide) (by decide) u42 MaskCheck848.endpoint43 (List.cons_ne_nil _ _)
  have u44 := advance_next h (i := 43) (by decide) (by decide) u43 MaskCheck848.endpoint44 (List.cons_ne_nil _ _)
  have u45 := advance_next h (i := 44) (by decide) (by decide) u44 MaskCheck848.endpoint45 (List.cons_ne_nil _ _)
  have u46 := advance_next h (i := 45) (by decide) (by decide) u45 MaskCheck848.endpoint46 (List.cons_ne_nil _ _)
  have u47 := advance_next h (i := 46) (by decide) (by decide) u46 MaskCheck848.endpoint47 (List.cons_ne_nil _ _)
  have u48 := advance_next h (i := 47) (by decide) (by decide) u47 MaskCheck848.endpoint48 (List.cons_ne_nil _ _)
  have u49 := advance_next h (i := 48) (by decide) (by decide) u48 MaskCheck848.endpoint49 (List.cons_ne_nil _ _)
  have u50 := advance_next h (i := 49) (by decide) (by decide) u49 MaskCheck848.endpoint50 (List.cons_ne_nil _ _)
  have u51 := advance_next h (i := 50) (by decide) (by decide) u50 MaskCheck848.endpoint51 (List.cons_ne_nil _ _)
  have u52 := advance_next h (i := 51) (by decide) (by decide) u51 MaskCheck848.endpoint52 (List.cons_ne_nil _ _)
  have u53 := advance_next h (i := 52) (by decide) (by decide) u52 MaskCheck848.endpoint53 (List.cons_ne_nil _ _)
  have u54 := advance_next h (i := 53) (by decide) (by decide) u53 MaskCheck848.endpoint54 (List.cons_ne_nil _ _)
  have u55 := advance_next h (i := 54) (by decide) (by decide) u54 MaskCheck848.endpoint55 (List.cons_ne_nil _ _)
  have u56 := advance_next h (i := 55) (by decide) (by decide) u55 MaskCheck848.endpoint56 (List.cons_ne_nil _ _)
  have u57 := advance_next h (i := 56) (by decide) (by decide) u56 MaskCheck848.endpoint57 (List.cons_ne_nil _ _)
  have u58 := advance_next h (i := 57) (by decide) (by decide) u57 MaskCheck848.endpoint58 (List.cons_ne_nil _ _)
  have u59 := advance_next h (i := 58) (by decide) (by decide) u58 MaskCheck848.endpoint59 (List.cons_ne_nil _ _)
  have u60 := advance_next h (i := 59) (by decide) (by decide) u59 MaskCheck848.endpoint60 (List.cons_ne_nil _ _)
  have u61 := advance_next h (i := 60) (by decide) (by decide) u60 MaskCheck848.endpoint61 (List.cons_ne_nil _ _)
  have u62 := advance_next h (i := 61) (by decide) (by decide) u61 MaskCheck848.endpoint62 (List.cons_ne_nil _ _)
  have u63 := advance_next h (i := 62) (by decide) (by decide) u62 MaskCheck848.endpoint63 (List.cons_ne_nil _ _)
  have u64 := advance_next h (i := 63) (by decide) (by decide) u63 MaskCheck848.endpoint64 (List.cons_ne_nil _ _)
  have u65 := advance_next h (i := 64) (by decide) (by decide) u64 MaskCheck848.endpoint65 (List.cons_ne_nil _ _)
  have u66 := advance_next h (i := 65) (by decide) (by decide) u65 MaskCheck848.endpoint66 (List.cons_ne_nil _ _)
  have u67 := advance_next h (i := 66) (by decide) (by decide) u66 MaskCheck848.endpoint67 (List.cons_ne_nil _ _)
  have u68 := advance_next h (i := 67) (by decide) (by decide) u67 MaskCheck848.endpoint68 (List.cons_ne_nil _ _)
  have u69 := advance_next h (i := 68) (by decide) (by decide) u68 MaskCheck848.endpoint69 (List.cons_ne_nil _ _)
  have u70 := advance_next h (i := 69) (by decide) (by decide) u69 MaskCheck848.endpoint70 (List.cons_ne_nil _ _)
  have u71 := advance_next h (i := 70) (by decide) (by decide) u70 MaskCheck848.endpoint71 (List.cons_ne_nil _ _)
  have u72 := advance_next h (i := 71) (by decide) (by decide) u71 MaskCheck848.endpoint72 (List.cons_ne_nil _ _)
  have u73 := advance_next h (i := 72) (by decide) (by decide) u72 MaskCheck848.endpoint73 (List.cons_ne_nil _ _)
  have u74 := advance_next h (i := 73) (by decide) (by decide) u73 MaskCheck848.endpoint74 (List.cons_ne_nil _ _)
  have u75 := advance_next h (i := 74) (by decide) (by decide) u74 MaskCheck848.endpoint75 (List.cons_ne_nil _ _)
  have u76 := advance_next h (i := 75) (by decide) (by decide) u75 MaskCheck848.endpoint76 (List.cons_ne_nil _ _)
  have u77 := advance_next h (i := 76) (by decide) (by decide) u76 MaskCheck848.endpoint77 (List.cons_ne_nil _ _)
  have u78 := advance_next h (i := 77) (by decide) (by decide) u77 MaskCheck848.endpoint78 (List.cons_ne_nil _ _)
  have u79 := advance_next h (i := 78) (by decide) (by decide) u78 MaskCheck848.endpoint79 (List.cons_ne_nil _ _)
  have u80 := advance_next h (i := 79) (by decide) (by decide) u79 MaskCheck848.endpoint80 (List.cons_ne_nil _ _)
  have u81 := advance_next h (i := 80) (by decide) (by decide) u80 MaskCheck848.endpoint81 (List.cons_ne_nil _ _)
  have u82 := advance_next h (i := 81) (by decide) (by decide) u81 MaskCheck848.endpoint82 (List.cons_ne_nil _ _)
  have u83 := advance_next h (i := 82) (by decide) (by decide) u82 MaskCheck848.endpoint83 (List.cons_ne_nil _ _)
  have u84 := advance_next h (i := 83) (by decide) (by decide) u83 MaskCheck848.endpoint84 (List.cons_ne_nil _ _)
  have u85 := advance_next h (i := 84) (by decide) (by decide) u84 MaskCheck848.endpoint85 (List.cons_ne_nil _ _)
  have u86 := advance_next h (i := 85) (by decide) (by decide) u85 MaskCheck848.endpoint86 (List.cons_ne_nil _ _)
  have u87 := advance_next h (i := 86) (by decide) (by decide) u86 MaskCheck848.endpoint87 (List.cons_ne_nil _ _)
  have u88 := advance_next h (i := 87) (by decide) (by decide) u87 MaskCheck848.endpoint88 (List.cons_ne_nil _ _)
  have u89 := advance_next h (i := 88) (by decide) (by decide) u88 MaskCheck848.endpoint89 (List.cons_ne_nil _ _)
  have u90 := advance_next h (i := 89) (by decide) (by decide) u89 MaskCheck848.endpoint90 (List.cons_ne_nil _ _)
  have u91 := advance_next h (i := 90) (by decide) (by decide) u90 MaskCheck848.endpoint91 (List.cons_ne_nil _ _)
  have u92 := advance_next h (i := 91) (by decide) (by decide) u91 MaskCheck848.endpoint92 (List.cons_ne_nil _ _)
  have u93 := advance_next h (i := 92) (by decide) (by decide) u92 MaskCheck848.endpoint93 (List.cons_ne_nil _ _)
  have u94 := advance_next h (i := 93) (by decide) (by decide) u93 MaskCheck848.endpoint94 (List.cons_ne_nil _ _)
  have u95 := advance_next h (i := 94) (by decide) (by decide) u94 MaskCheck848.endpoint95 (List.cons_ne_nil _ _)
  have u96 := advance_next h (i := 95) (by decide) (by decide) u95 MaskCheck848.endpoint96 (List.cons_ne_nil _ _)
  have u97 := advance_next h (i := 96) (by decide) (by decide) u96 MaskCheck848.endpoint97 (List.cons_ne_nil _ _)
  have u98 := advance_next h (i := 97) (by decide) (by decide) u97 MaskCheck848.endpoint98 (List.cons_ne_nil _ _)
  have u99 := advance_next h (i := 98) (by decide) (by decide) u98 MaskCheck848.endpoint99 (List.cons_ne_nil _ _)
  have u100 := advance_next h (i := 99) (by decide) (by decide) u99 MaskCheck848.endpoint100 (List.cons_ne_nil _ _)
  exact u100.2

end Erdos848R1H1

end

theorem OMA.solution : OMA.R_Erdos848_erdos_848_R1.H1 := by
  intro n _ hn
  exact Erdos848R1H1.allSmall_masked (fun _ hj => Erdos848Coverage.global_mask_covers hj) n hn

end Small848
