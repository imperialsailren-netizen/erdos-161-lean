import Erdos161.Spec
import Erdos161.UpperBound
import Erdos161.T3
import Erdos161.CFS08
import Erdos161.T4Window
import Erdos161.AllTWindow
import Erdos161.NikiforovReduction

namespace Erdos161

/-- Universal upper bound for all `t ≥ 2` and `α ∈ (0, 1/2)`. -/
theorem upper_bound : Spec.TargetStmtUpperBound := UpperBound.target_proof

/-- Full unconditional `=Θ` threshold equivalence for `t = 3` on `(0, 1/2)`. -/
theorem t3_unconditional : Spec.TargetStmtT3 := T3.target_proof

/-- Conlon–Fox–Sudakov (2008) polylogarithmic lower bound for `t ≥ 2`. -/
theorem cfs08_lower_bound : Spec.TargetStmtCFS08LowerBound := CFS08.target_proof

/-- Quantitative exact-exponent window for `t = 4` on `(343 / 838, 1 / 2)`. -/
theorem t4_window : Spec.TargetStmtT4Window := T4Window.target_proof

/-- Universal exact-exponent discrepancy window for all `t ≥ 4` near `1 / 2`. -/
theorem all_t_window : Spec.TargetStmtAllTWindow := AllTWindow.target_proof

/-- Unconditional Nikiforov (2008), Erdős (1964) diagonal, and full conditional resolution of Erdős #161. -/
theorem nikiforov_reduction : Spec.TargetStmtNikiforovReduction := NikiforovReduction.target_proof

end Erdos161
