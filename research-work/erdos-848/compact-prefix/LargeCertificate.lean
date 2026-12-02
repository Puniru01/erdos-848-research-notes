import LargeDiagonal
import FareySeeds

namespace Erdos848Farey

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem all_checked : (List.range 2500).all (checkK seed) = true := by decide +kernel

theorem large_square_exception {x q : ℕ} (hx : 1 ≤ x) (hcap : x ≤ 5000000)
    (hbig : 100000 < q) (hdiv : q*q ∣ x*x+1) : x ∈ exceptional :=
  large_square_exception_of_checks seed (fun _ hk => List.all_eq_true.mp all_checked _ (List.mem_range.mpr hk))
    hx hcap hbig hdiv

#print axioms large_square_exception

end Erdos848Farey
