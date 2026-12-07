module

public import Erdos161.Spec
public import Erdos161.UpperBound
public import Erdos161.T3
public import Erdos161.CFS08
public import Erdos161.T4Window
public import Erdos161.AllTWindow
public import Erdos161.NikiforovReduction

@[expose] public section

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

/-- Unconditional Nikiforov (2008) theorem for all `2`-graphs (`HypergraphNikiforovAt 2 d`, `d ≥ 2`). -/
theorem nikiforov_graphs : ∀ d : ℕ, 2 ≤ d → Spec.HypergraphNikiforovAt 2 d :=
  NikiforovReduction.nikiforov_2008_graphs

/-- Unconditional Erdős (1964) diagonal theorem (`HypergraphNikiforovAt t t`, `t ≥ 2`). -/
theorem erdos_1964_diagonal : ∀ t : ℕ, 2 ≤ t → Spec.HypergraphNikiforovAt t t :=
  NikiforovReduction.erdos_1964_diagonal_nikiforov

/-- Full conditional resolution of Erdős Problem #161 assuming `HypergraphNikiforovConjecture`. -/
theorem of_hypergraph_nikiforov :
    Spec.HypergraphNikiforovConjecture → Spec.TargetStmt :=
  NikiforovReduction.nikiforov_implies_erdos161

/-- Bundled Nikiforov (2008), Erdős (1964) diagonal, and full conditional resolution of Erdős #161. -/
theorem nikiforov_reduction : Spec.TargetStmtNikiforovReduction := NikiforovReduction.target_proof

end Erdos161
