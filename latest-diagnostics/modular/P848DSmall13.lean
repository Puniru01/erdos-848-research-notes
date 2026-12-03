import P848DSmall12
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

namespace Erdos848Coverage.Dense

theorem checked_blocks {j : Nat} (hj : j < 20000) : blockOK j = true := by
  by_cases h50 : j < 10000
  · by_cases h25 : j < 5000
    · by_cases h12 : j < 2400
      · by_cases h6 : j < 1200
        · by_cases h3 : j < 600
          · by_cases h1 : j < 200
            · have h := allNat_ok (f := fun t => blockOK (t+0)) checkedGroup0 (j := j-0) (by omega)
              simpa only [show j-0+0=j by omega] using h
            · by_cases h2 : j < 400
              · have h := allNat_ok (f := fun t => blockOK (t+200)) checkedGroup1 (j := j-200) (by omega)
                simpa only [show j-200+200=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+400)) checkedGroup2 (j := j-400) (by omega)
                simpa only [show j-400+400=j by omega] using h
          · by_cases h4 : j < 800
            · have h := allNat_ok (f := fun t => blockOK (t+600)) checkedGroup3 (j := j-600) (by omega)
              simpa only [show j-600+600=j by omega] using h
            · by_cases h5 : j < 1000
              · have h := allNat_ok (f := fun t => blockOK (t+800)) checkedGroup4 (j := j-800) (by omega)
                simpa only [show j-800+800=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+1000)) checkedGroup5 (j := j-1000) (by omega)
                simpa only [show j-1000+1000=j by omega] using h
        · by_cases h9 : j < 1800
          · by_cases h7 : j < 1400
            · have h := allNat_ok (f := fun t => blockOK (t+1200)) checkedGroup6 (j := j-1200) (by omega)
              simpa only [show j-1200+1200=j by omega] using h
            · by_cases h8 : j < 1600
              · have h := allNat_ok (f := fun t => blockOK (t+1400)) checkedGroup7 (j := j-1400) (by omega)
                simpa only [show j-1400+1400=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+1600)) checkedGroup8 (j := j-1600) (by omega)
                simpa only [show j-1600+1600=j by omega] using h
          · by_cases h10 : j < 2000
            · have h := allNat_ok (f := fun t => blockOK (t+1800)) checkedGroup9 (j := j-1800) (by omega)
              simpa only [show j-1800+1800=j by omega] using h
            · by_cases h11 : j < 2200
              · have h := allNat_ok (f := fun t => blockOK (t+2000)) checkedGroup10 (j := j-2000) (by omega)
                simpa only [show j-2000+2000=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+2200)) checkedGroup11 (j := j-2200) (by omega)
                simpa only [show j-2200+2200=j by omega] using h
      · by_cases h18 : j < 3600
        · by_cases h15 : j < 3000
          · by_cases h13 : j < 2600
            · have h := allNat_ok (f := fun t => blockOK (t+2400)) checkedGroup12 (j := j-2400) (by omega)
              simpa only [show j-2400+2400=j by omega] using h
            · by_cases h14 : j < 2800
              · have h := allNat_ok (f := fun t => blockOK (t+2600)) checkedGroup13 (j := j-2600) (by omega)
                simpa only [show j-2600+2600=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+2800)) checkedGroup14 (j := j-2800) (by omega)
                simpa only [show j-2800+2800=j by omega] using h
          · by_cases h16 : j < 3200
            · have h := allNat_ok (f := fun t => blockOK (t+3000)) checkedGroup15 (j := j-3000) (by omega)
              simpa only [show j-3000+3000=j by omega] using h
            · by_cases h17 : j < 3400
              · have h := allNat_ok (f := fun t => blockOK (t+3200)) checkedGroup16 (j := j-3200) (by omega)
                simpa only [show j-3200+3200=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+3400)) checkedGroup17 (j := j-3400) (by omega)
                simpa only [show j-3400+3400=j by omega] using h
        · by_cases h21 : j < 4200
          · by_cases h19 : j < 3800
            · have h := allNat_ok (f := fun t => blockOK (t+3600)) checkedGroup18 (j := j-3600) (by omega)
              simpa only [show j-3600+3600=j by omega] using h
            · by_cases h20 : j < 4000
              · have h := allNat_ok (f := fun t => blockOK (t+3800)) checkedGroup19 (j := j-3800) (by omega)
                simpa only [show j-3800+3800=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+4000)) checkedGroup20 (j := j-4000) (by omega)
                simpa only [show j-4000+4000=j by omega] using h
          · by_cases h23 : j < 4600
            · by_cases h22 : j < 4400
              · have h := allNat_ok (f := fun t => blockOK (t+4200)) checkedGroup21 (j := j-4200) (by omega)
                simpa only [show j-4200+4200=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+4400)) checkedGroup22 (j := j-4400) (by omega)
                simpa only [show j-4400+4400=j by omega] using h
            · by_cases h24 : j < 4800
              · have h := allNat_ok (f := fun t => blockOK (t+4600)) checkedGroup23 (j := j-4600) (by omega)
                simpa only [show j-4600+4600=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+4800)) checkedGroup24 (j := j-4800) (by omega)
                simpa only [show j-4800+4800=j by omega] using h
    · by_cases h37 : j < 7400
      · by_cases h31 : j < 6200
        · by_cases h28 : j < 5600
          · by_cases h26 : j < 5200
            · have h := allNat_ok (f := fun t => blockOK (t+5000)) checkedGroup25 (j := j-5000) (by omega)
              simpa only [show j-5000+5000=j by omega] using h
            · by_cases h27 : j < 5400
              · have h := allNat_ok (f := fun t => blockOK (t+5200)) checkedGroup26 (j := j-5200) (by omega)
                simpa only [show j-5200+5200=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+5400)) checkedGroup27 (j := j-5400) (by omega)
                simpa only [show j-5400+5400=j by omega] using h
          · by_cases h29 : j < 5800
            · have h := allNat_ok (f := fun t => blockOK (t+5600)) checkedGroup28 (j := j-5600) (by omega)
              simpa only [show j-5600+5600=j by omega] using h
            · by_cases h30 : j < 6000
              · have h := allNat_ok (f := fun t => blockOK (t+5800)) checkedGroup29 (j := j-5800) (by omega)
                simpa only [show j-5800+5800=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+6000)) checkedGroup30 (j := j-6000) (by omega)
                simpa only [show j-6000+6000=j by omega] using h
        · by_cases h34 : j < 6800
          · by_cases h32 : j < 6400
            · have h := allNat_ok (f := fun t => blockOK (t+6200)) checkedGroup31 (j := j-6200) (by omega)
              simpa only [show j-6200+6200=j by omega] using h
            · by_cases h33 : j < 6600
              · have h := allNat_ok (f := fun t => blockOK (t+6400)) checkedGroup32 (j := j-6400) (by omega)
                simpa only [show j-6400+6400=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+6600)) checkedGroup33 (j := j-6600) (by omega)
                simpa only [show j-6600+6600=j by omega] using h
          · by_cases h35 : j < 7000
            · have h := allNat_ok (f := fun t => blockOK (t+6800)) checkedGroup34 (j := j-6800) (by omega)
              simpa only [show j-6800+6800=j by omega] using h
            · by_cases h36 : j < 7200
              · have h := allNat_ok (f := fun t => blockOK (t+7000)) checkedGroup35 (j := j-7000) (by omega)
                simpa only [show j-7000+7000=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+7200)) checkedGroup36 (j := j-7200) (by omega)
                simpa only [show j-7200+7200=j by omega] using h
      · by_cases h43 : j < 8600
        · by_cases h40 : j < 8000
          · by_cases h38 : j < 7600
            · have h := allNat_ok (f := fun t => blockOK (t+7400)) checkedGroup37 (j := j-7400) (by omega)
              simpa only [show j-7400+7400=j by omega] using h
            · by_cases h39 : j < 7800
              · have h := allNat_ok (f := fun t => blockOK (t+7600)) checkedGroup38 (j := j-7600) (by omega)
                simpa only [show j-7600+7600=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+7800)) checkedGroup39 (j := j-7800) (by omega)
                simpa only [show j-7800+7800=j by omega] using h
          · by_cases h41 : j < 8200
            · have h := allNat_ok (f := fun t => blockOK (t+8000)) checkedGroup40 (j := j-8000) (by omega)
              simpa only [show j-8000+8000=j by omega] using h
            · by_cases h42 : j < 8400
              · have h := allNat_ok (f := fun t => blockOK (t+8200)) checkedGroup41 (j := j-8200) (by omega)
                simpa only [show j-8200+8200=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+8400)) checkedGroup42 (j := j-8400) (by omega)
                simpa only [show j-8400+8400=j by omega] using h
        · by_cases h46 : j < 9200
          · by_cases h44 : j < 8800
            · have h := allNat_ok (f := fun t => blockOK (t+8600)) checkedGroup43 (j := j-8600) (by omega)
              simpa only [show j-8600+8600=j by omega] using h
            · by_cases h45 : j < 9000
              · have h := allNat_ok (f := fun t => blockOK (t+8800)) checkedGroup44 (j := j-8800) (by omega)
                simpa only [show j-8800+8800=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+9000)) checkedGroup45 (j := j-9000) (by omega)
                simpa only [show j-9000+9000=j by omega] using h
          · by_cases h48 : j < 9600
            · by_cases h47 : j < 9400
              · have h := allNat_ok (f := fun t => blockOK (t+9200)) checkedGroup46 (j := j-9200) (by omega)
                simpa only [show j-9200+9200=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+9400)) checkedGroup47 (j := j-9400) (by omega)
                simpa only [show j-9400+9400=j by omega] using h
            · by_cases h49 : j < 9800
              · have h := allNat_ok (f := fun t => blockOK (t+9600)) checkedGroup48 (j := j-9600) (by omega)
                simpa only [show j-9600+9600=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+9800)) checkedGroup49 (j := j-9800) (by omega)
                simpa only [show j-9800+9800=j by omega] using h
  · by_cases h75 : j < 15000
    · by_cases h62 : j < 12400
      · by_cases h56 : j < 11200
        · by_cases h53 : j < 10600
          · by_cases h51 : j < 10200
            · have h := allNat_ok (f := fun t => blockOK (t+10000)) checkedGroup50 (j := j-10000) (by omega)
              simpa only [show j-10000+10000=j by omega] using h
            · by_cases h52 : j < 10400
              · have h := allNat_ok (f := fun t => blockOK (t+10200)) checkedGroup51 (j := j-10200) (by omega)
                simpa only [show j-10200+10200=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+10400)) checkedGroup52 (j := j-10400) (by omega)
                simpa only [show j-10400+10400=j by omega] using h
          · by_cases h54 : j < 10800
            · have h := allNat_ok (f := fun t => blockOK (t+10600)) checkedGroup53 (j := j-10600) (by omega)
              simpa only [show j-10600+10600=j by omega] using h
            · by_cases h55 : j < 11000
              · have h := allNat_ok (f := fun t => blockOK (t+10800)) checkedGroup54 (j := j-10800) (by omega)
                simpa only [show j-10800+10800=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+11000)) checkedGroup55 (j := j-11000) (by omega)
                simpa only [show j-11000+11000=j by omega] using h
        · by_cases h59 : j < 11800
          · by_cases h57 : j < 11400
            · have h := allNat_ok (f := fun t => blockOK (t+11200)) checkedGroup56 (j := j-11200) (by omega)
              simpa only [show j-11200+11200=j by omega] using h
            · by_cases h58 : j < 11600
              · have h := allNat_ok (f := fun t => blockOK (t+11400)) checkedGroup57 (j := j-11400) (by omega)
                simpa only [show j-11400+11400=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+11600)) checkedGroup58 (j := j-11600) (by omega)
                simpa only [show j-11600+11600=j by omega] using h
          · by_cases h60 : j < 12000
            · have h := allNat_ok (f := fun t => blockOK (t+11800)) checkedGroup59 (j := j-11800) (by omega)
              simpa only [show j-11800+11800=j by omega] using h
            · by_cases h61 : j < 12200
              · have h := allNat_ok (f := fun t => blockOK (t+12000)) checkedGroup60 (j := j-12000) (by omega)
                simpa only [show j-12000+12000=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+12200)) checkedGroup61 (j := j-12200) (by omega)
                simpa only [show j-12200+12200=j by omega] using h
      · by_cases h68 : j < 13600
        · by_cases h65 : j < 13000
          · by_cases h63 : j < 12600
            · have h := allNat_ok (f := fun t => blockOK (t+12400)) checkedGroup62 (j := j-12400) (by omega)
              simpa only [show j-12400+12400=j by omega] using h
            · by_cases h64 : j < 12800
              · have h := allNat_ok (f := fun t => blockOK (t+12600)) checkedGroup63 (j := j-12600) (by omega)
                simpa only [show j-12600+12600=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+12800)) checkedGroup64 (j := j-12800) (by omega)
                simpa only [show j-12800+12800=j by omega] using h
          · by_cases h66 : j < 13200
            · have h := allNat_ok (f := fun t => blockOK (t+13000)) checkedGroup65 (j := j-13000) (by omega)
              simpa only [show j-13000+13000=j by omega] using h
            · by_cases h67 : j < 13400
              · have h := allNat_ok (f := fun t => blockOK (t+13200)) checkedGroup66 (j := j-13200) (by omega)
                simpa only [show j-13200+13200=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+13400)) checkedGroup67 (j := j-13400) (by omega)
                simpa only [show j-13400+13400=j by omega] using h
        · by_cases h71 : j < 14200
          · by_cases h69 : j < 13800
            · have h := allNat_ok (f := fun t => blockOK (t+13600)) checkedGroup68 (j := j-13600) (by omega)
              simpa only [show j-13600+13600=j by omega] using h
            · by_cases h70 : j < 14000
              · have h := allNat_ok (f := fun t => blockOK (t+13800)) checkedGroup69 (j := j-13800) (by omega)
                simpa only [show j-13800+13800=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+14000)) checkedGroup70 (j := j-14000) (by omega)
                simpa only [show j-14000+14000=j by omega] using h
          · by_cases h73 : j < 14600
            · by_cases h72 : j < 14400
              · have h := allNat_ok (f := fun t => blockOK (t+14200)) checkedGroup71 (j := j-14200) (by omega)
                simpa only [show j-14200+14200=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+14400)) checkedGroup72 (j := j-14400) (by omega)
                simpa only [show j-14400+14400=j by omega] using h
            · by_cases h74 : j < 14800
              · have h := allNat_ok (f := fun t => blockOK (t+14600)) checkedGroup73 (j := j-14600) (by omega)
                simpa only [show j-14600+14600=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+14800)) checkedGroup74 (j := j-14800) (by omega)
                simpa only [show j-14800+14800=j by omega] using h
    · by_cases h87 : j < 17400
      · by_cases h81 : j < 16200
        · by_cases h78 : j < 15600
          · by_cases h76 : j < 15200
            · have h := allNat_ok (f := fun t => blockOK (t+15000)) checkedGroup75 (j := j-15000) (by omega)
              simpa only [show j-15000+15000=j by omega] using h
            · by_cases h77 : j < 15400
              · have h := allNat_ok (f := fun t => blockOK (t+15200)) checkedGroup76 (j := j-15200) (by omega)
                simpa only [show j-15200+15200=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+15400)) checkedGroup77 (j := j-15400) (by omega)
                simpa only [show j-15400+15400=j by omega] using h
          · by_cases h79 : j < 15800
            · have h := allNat_ok (f := fun t => blockOK (t+15600)) checkedGroup78 (j := j-15600) (by omega)
              simpa only [show j-15600+15600=j by omega] using h
            · by_cases h80 : j < 16000
              · have h := allNat_ok (f := fun t => blockOK (t+15800)) checkedGroup79 (j := j-15800) (by omega)
                simpa only [show j-15800+15800=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+16000)) checkedGroup80 (j := j-16000) (by omega)
                simpa only [show j-16000+16000=j by omega] using h
        · by_cases h84 : j < 16800
          · by_cases h82 : j < 16400
            · have h := allNat_ok (f := fun t => blockOK (t+16200)) checkedGroup81 (j := j-16200) (by omega)
              simpa only [show j-16200+16200=j by omega] using h
            · by_cases h83 : j < 16600
              · have h := allNat_ok (f := fun t => blockOK (t+16400)) checkedGroup82 (j := j-16400) (by omega)
                simpa only [show j-16400+16400=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+16600)) checkedGroup83 (j := j-16600) (by omega)
                simpa only [show j-16600+16600=j by omega] using h
          · by_cases h85 : j < 17000
            · have h := allNat_ok (f := fun t => blockOK (t+16800)) checkedGroup84 (j := j-16800) (by omega)
              simpa only [show j-16800+16800=j by omega] using h
            · by_cases h86 : j < 17200
              · have h := allNat_ok (f := fun t => blockOK (t+17000)) checkedGroup85 (j := j-17000) (by omega)
                simpa only [show j-17000+17000=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+17200)) checkedGroup86 (j := j-17200) (by omega)
                simpa only [show j-17200+17200=j by omega] using h
      · by_cases h93 : j < 18600
        · by_cases h90 : j < 18000
          · by_cases h88 : j < 17600
            · have h := allNat_ok (f := fun t => blockOK (t+17400)) checkedGroup87 (j := j-17400) (by omega)
              simpa only [show j-17400+17400=j by omega] using h
            · by_cases h89 : j < 17800
              · have h := allNat_ok (f := fun t => blockOK (t+17600)) checkedGroup88 (j := j-17600) (by omega)
                simpa only [show j-17600+17600=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+17800)) checkedGroup89 (j := j-17800) (by omega)
                simpa only [show j-17800+17800=j by omega] using h
          · by_cases h91 : j < 18200
            · have h := allNat_ok (f := fun t => blockOK (t+18000)) checkedGroup90 (j := j-18000) (by omega)
              simpa only [show j-18000+18000=j by omega] using h
            · by_cases h92 : j < 18400
              · have h := allNat_ok (f := fun t => blockOK (t+18200)) checkedGroup91 (j := j-18200) (by omega)
                simpa only [show j-18200+18200=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+18400)) checkedGroup92 (j := j-18400) (by omega)
                simpa only [show j-18400+18400=j by omega] using h
        · by_cases h96 : j < 19200
          · by_cases h94 : j < 18800
            · have h := allNat_ok (f := fun t => blockOK (t+18600)) checkedGroup93 (j := j-18600) (by omega)
              simpa only [show j-18600+18600=j by omega] using h
            · by_cases h95 : j < 19000
              · have h := allNat_ok (f := fun t => blockOK (t+18800)) checkedGroup94 (j := j-18800) (by omega)
                simpa only [show j-18800+18800=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+19000)) checkedGroup95 (j := j-19000) (by omega)
                simpa only [show j-19000+19000=j by omega] using h
          · by_cases h98 : j < 19600
            · by_cases h97 : j < 19400
              · have h := allNat_ok (f := fun t => blockOK (t+19200)) checkedGroup96 (j := j-19200) (by omega)
                simpa only [show j-19200+19200=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+19400)) checkedGroup97 (j := j-19400) (by omega)
                simpa only [show j-19400+19400=j by omega] using h
            · by_cases h99 : j < 19800
              · have h := allNat_ok (f := fun t => blockOK (t+19600)) checkedGroup98 (j := j-19600) (by omega)
                simpa only [show j-19600+19600=j by omega] using h
              · have h := allNat_ok (f := fun t => blockOK (t+19800)) checkedGroup99 (j := j-19800) (by omega)
                simpa only [show j-19800+19800=j by omega] using h

end Erdos848Coverage.Dense

end


end Small848
