import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Erdos848Growth

theorem scaled_sum (n b y t r : ℝ) (hn : 1 ≤ n) (hb : b ≤ n) (hy : 1 ≤ y)
    (ht : 1 ≤ t) (hny : n ≤ 2*y*t) (hr : 0 ≤ r) (hbound : 1000000*r*t^2 ≤ n) :
    r * (2*(n+1)/y + (n*b+1)/y^2) ≤ n/50000 := by
  have hn0 : 0 ≤ n := le_trans zero_le_one hn
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hyt : (1 : ℝ) ≤ y*t := by
    calc 1 = 1*1 := by norm_num
         _ ≤ y*t := mul_le_mul hy ht zero_le_one hy0.le
  have e1 : 2*(n+1)/y ≤ 8*t := by
    apply (div_le_iff₀ hy0).mpr
    nlinarith only [hny, hyt]
  have hn2 : (1 : ℝ) ≤ n*n := by
    calc 1 = 1*1 := by norm_num
         _ ≤ n*n := mul_le_mul hn hn zero_le_one hn0
  have hnb := mul_le_mul_of_nonneg_left hb hn0
  have hs := mul_self_le_mul_self hn0 hny
  have e2 : (n*b+1)/y^2 ≤ 8*t^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hy0)).mpr
    nlinarith only [hnb, hn2, hs]
  have ht2 : t ≤ t^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (le_trans zero_le_one ht)]
  have hbracket : 2*(n+1)/y + (n*b+1)/y^2 ≤ 16*t^2 := by
    linarith only [e1, e2, ht2]
  have hrterm := mul_le_mul_of_nonneg_left hbracket hr
  have hrt : 0 ≤ r*t^2 := mul_nonneg hr (sq_nonneg t)
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 50000)).mpr
  nlinarith only [hrterm, hrt, hbound]

end Erdos848Growth
