module

public import Erdos161.Spec
import Erdos161.UpperBound
import Erdos161.T3
import Erdos161.CFS08
import Erdos161.T4Window
import Erdos161.AllTWindow
import Erdos161.NikiforovReduction

@[expose] public section

/-!
# Proved Solution for Erdős Problem #161

Supplies kernel-checked Lean 4 proofs matching every theorem stated in `Challenge.lean`,
relying only on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Erdos161

open Filter Asymptotics Erdos161.Spec

/-- Probabilistic upper bound via exponential tilting (Erdős 1990; Conlon–Fox–Sudakov 2011). -/
theorem upper_bound :
    ∀ t : ℕ, 2 ≤ t → ∀ α : ℝ, 0 < α → α < 1 / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        (balancedColoringThreshold n t α : ℝ) ≤ C * (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1)) :=
  UpperBound.target_proof

/-- Full unconditional `=Θ` threshold equivalence for `t = 3` on `(0, 1/2)`. -/
theorem t3_unconditional :
    ∀ α β : ℝ, 0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
      (fun n ↦ (balancedColoringThreshold n 3 α : ℝ)) =Θ[atTop]
        (fun n ↦ (balancedColoringThreshold n 3 β : ℝ)) :=
  T3.target_proof

/-- Conlon–Fox–Sudakov (2010) polylogarithmic lower bound for all `t ≥ 2` and `α ∈ (0, 1/2)`. -/
theorem cfs08_lower_bound :
    ∀ t : ℕ, 2 ≤ t → ∀ α : ℝ, 0 < α → α < 1 / 2 →
      ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        c * (Real.log (n : ℝ)) ^ δ ≤ (balancedColoringThreshold n t α : ℝ) :=
  CFS08.target_proof

/-- Quantitative exact-exponent equivalence for `t = 4` on `(343 / 838, 1 / 2)`. -/
theorem t4_window :
    ∀ α β : ℝ, 343 / 838 < α → α < 1 / 2 → 343 / 838 < β → β < 1 / 2 →
      (fun n ↦ (balancedColoringThreshold n 4 α : ℝ)) =Θ[atTop]
        (fun n ↦ (balancedColoringThreshold n 4 β : ℝ)) :=
  T4Window.target_proof

/-- Universal exact-exponent discrepancy window for all `t ≥ 4` on
`(1/2 - erdos161UniversalGap t, 1/2)`. -/
theorem all_t_window :
    ∀ t : ℕ, 4 ≤ t →
      ∀ α β : ℝ,
        1 / 2 - erdos161UniversalGap t < α → α < 1 / 2 →
        1 / 2 - erdos161UniversalGap t < β → β < 1 / 2 →
        ((fun n ↦ (balancedColoringThreshold n t α : ℝ)) =Θ[atTop]
          (fun n ↦ (Real.log (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)))) ∧
        ((fun n ↦ (balancedColoringThreshold n t α : ℝ)) =Θ[atTop]
          (fun n ↦ (balancedColoringThreshold n t β : ℝ))) :=
  AllTWindow.target_proof

/-- Unconditional Nikiforov (2008) theorem for all `2`-graphs (`HypergraphNikiforovAt 2 d`). -/
theorem nikiforov_graphs : ∀ d : ℕ, 2 ≤ d → HypergraphNikiforovAt 2 d :=
  NikiforovReduction.nikiforov_2008_graphs

/-- Unconditional Erdős (1964) diagonal multipartite theorem (`HypergraphNikiforovAt t t`). -/
theorem erdos_1964_diagonal : ∀ t : ℕ, 2 ≤ t → HypergraphNikiforovAt t t :=
  NikiforovReduction.erdos_1964_diagonal_nikiforov

/-- Conditional resolution of Erdős Problem #161 assuming `HypergraphNikiforovConjecture`. -/
theorem of_hypergraph_nikiforov :
    HypergraphNikiforovConjecture →
      ∀ t : ℕ, 3 ≤ t → ∀ α β : ℝ,
        0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
        (fun n ↦ (balancedColoringThreshold n t α : ℝ)) =Θ[atTop]
          (fun n ↦ (balancedColoringThreshold n t β : ℝ)) :=
  NikiforovReduction.nikiforov_implies_erdos161

end Erdos161
