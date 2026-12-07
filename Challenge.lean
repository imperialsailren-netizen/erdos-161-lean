module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-!
# Erdős Problem #161: Threshold Windows and Hypergraph Nikiforov Reduction

This file states the eight theorems verified by `Solution.lean` for Erdős Problem #161.

The definition `Erdos161.Spec.balancedColoringThreshold` matches
`FormalConjecturesForMathlib.Hypergraph.balancedColoringThreshold` in
`google-deepmind/formal-conjectures`: the least `m` admitting a 2-coloring of `r`-subsets of
`Fin n` such that every `X ⊆ Fin n` with `|X| ≥ m` contains at least one and at least
`α * C(|X|, r)` edges of each color.

In November 2026, Dhruv Mubayi (`arXiv:2611.33108v1`) proved `HypergraphNikiforovAt t d` for all
`2 ≤ t ≤ d` (Theorem 1) and established `F_strict(n, α) = Θ_{t,α}((log n)^{1/(t-1)})` for all
`t ≥ 2` and `0 < α < 1/2` (Corollary 3), where `F_strict` requires strictly more than
`α * C(|X|, t)` edges of each color. For fixed `0 < α < 1/2`,
`F_strict(n, α/2) ≤ balancedColoringThreshold n t α ≤ F_strict(n, α)` (the `0 < count` clause
ensures the lower comparison also holds on sets with no edges), so Corollary 3 settles the
positive-density equivalence for `t ≥ 2`. The jump at `α = 0` for triples (`t = 3`) remains open.
Mubayi's Theorem 1 is not formalized in this repository; `Erdos161.of_hypergraph_nikiforov`
supplies the machine-checked reduction `HypergraphNikiforovConjecture → TargetStmt`.
-/

namespace Erdos161.Spec

open Filter Asymptotics
open scoped Classical

/-- The least vertex threshold `m` such that there exists a 2-coloring of the `r`-subsets of
`Fin n` in which every `X ⊆ Fin n` with `|X| ≥ m` has both `> 0` and `≥ α * C(|X|, r)` edges of
each color. Matches `FormalConjecturesForMathlib.Hypergraph.balancedColoringThreshold`. -/
noncomputable def balancedColoringThreshold (n r : ℕ) (α : ℝ) : ℕ :=
  sInf {m | ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), m ≤ X.card →
    ∀ b : Bool, let count := ((X.powersetCard r).filter (fun e ↦ c e = b)).card
    0 < count ∧ α * (X.card.choose r : ℝ) ≤ count}

/-- Auxiliary binomial-power sum `S_t(z) = ∑_{k=0}^{t-3} C(t-3, k) * (z + k)^t`. -/
noncomputable def erdos161PowerSum (t : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (t - 2), ((Nat.choose (t - 3) k : ℝ) * (z + (k : ℝ)) ^ t)

/-- Universal CFS11 + Erdős (1964) cubic divided-difference discrepancy half-width `Δ_CFS(t)`
at the rational nodes `z ∈ {0, 1/4, 5/4, 4}`. -/
noncomputable def erdos161UniversalGap (t : ℕ) : ℝ :=
  (55 * (Nat.factorial t : ℝ)) /
    (16 * (33 * erdos161PowerSum t 0
         + 44 * erdos161PowerSum t (1 / 4)
         + 12 * erdos161PowerSum t (5 / 4)
         + erdos161PowerSum t 4))

/-- `HypergraphNikiforovAt t d`: every `N`-vertex `t`-uniform hypergraph containing at least
`ε * N^d` copies of `K_d^{(t)}` contains a complete `d`-partite `t`-uniform subhypergraph
`K_d^{(t)}(m)` with part size `m ≥ c * (log N)^(1 / (t - 1))`. -/
def HypergraphNikiforovAt (t d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∀ H : Finset (Finset (Fin N)),
      H ⊆ (Finset.univ : Finset (Fin N)).powersetCard t →
      ε * (N : ℝ) ^ d ≤
        ((((Finset.univ : Finset (Fin N)).powersetCard d).filter
          (fun S ↦ S.powersetCard t ⊆ H)).card : ℝ) →
      ∃ (m : ℕ) (V : Fin d → Finset (Fin N)),
        c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤ (m : ℝ) ∧
        (∀ i j : Fin d, i ≠ j → Disjoint (V i) (V j)) ∧
        (∀ i : Fin d, (V i).card = m) ∧
        (∀ e : Finset (Fin N), e.card = t →
          (∀ x ∈ e, ∃ i : Fin d, x ∈ V i) →
          (∀ i : Fin d, ∀ x ∈ e, ∀ y ∈ e, x ∈ V i → y ∈ V i → x = y) →
          e ∈ H)

/-- The Hypergraph Nikiforov Conjecture for all uniformities `t ≥ 2` and clique orders `d ≥ t`
(Rödl–Schacht 2012; Girão–Hunter–Wigderson 2024; Fox–Wigderson–Zhou 2026; proved informally by
Mubayi 2026, Theorem 1). -/
def HypergraphNikiforovConjecture : Prop :=
  ∀ t d : ℕ, 2 ≤ t → t ≤ d → HypergraphNikiforovAt t d

end Erdos161.Spec

namespace Erdos161

open Filter Asymptotics Erdos161.Spec

/-- Probabilistic upper bound via exponential tilting (Erdős 1990; Conlon–Fox–Sudakov 2011):
for all `t ≥ 2` and `α ∈ (0, 1/2)`, `F^{(t)}(n, α) ≤ C_{t,α} (log n)^{1/(t-1)}` eventually. -/
theorem upper_bound :
    ∀ t : ℕ, 2 ≤ t → ∀ α : ℝ, 0 < α → α < 1 / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        (balancedColoringThreshold n t α : ℝ) ≤ C * (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1)) := by
  sorry

/-- Full unconditional `=Θ` threshold equivalence for `t = 3` on `(0, 1/2)`
(Conlon–Fox–Sudakov 2011). -/
theorem t3_unconditional :
    ∀ α β : ℝ, 0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
      (fun n ↦ (balancedColoringThreshold n 3 α : ℝ)) =Θ[atTop]
        (fun n ↦ (balancedColoringThreshold n 3 β : ℝ)) := by
  sorry

/-- Conlon–Fox–Sudakov (2010) polylogarithmic lower bound: for all `t ≥ 2` and `α ∈ (0, 1/2)`,
there exist `δ, c > 0` such that `c (log n)^δ ≤ F^{(t)}(n, α)` eventually. -/
theorem cfs08_lower_bound :
    ∀ t : ℕ, 2 ≤ t → ∀ α : ℝ, 0 < α → α < 1 / 2 →
      ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        c * (Real.log (n : ℝ)) ^ δ ≤ (balancedColoringThreshold n t α : ℝ) := by
  sorry

/-- Quantitative exact-exponent equivalence for `t = 4` on `(343 / 838, 1 / 2)` via
link-pigeonhole and 4-point Bernstein duality. -/
theorem t4_window :
    ∀ α β : ℝ, 343 / 838 < α → α < 1 / 2 → 343 / 838 < β → β < 1 / 2 →
      (fun n ↦ (balancedColoringThreshold n 4 α : ℝ)) =Θ[atTop]
        (fun n ↦ (balancedColoringThreshold n 4 β : ℝ)) := by
  sorry

/-- Universal exact-exponent discrepancy window for all `t ≥ 4` on
`(1/2 - erdos161UniversalGap t, 1/2)`: establishes `F^{(t)}(n, α) = Θ((log n)^{1/(t-1)})` and
`F^{(t)}(n, α) = Θ(F^{(t)}(n, β))`. -/
theorem all_t_window :
    ∀ t : ℕ, 4 ≤ t →
      ∀ α β : ℝ,
        1 / 2 - erdos161UniversalGap t < α → α < 1 / 2 →
        1 / 2 - erdos161UniversalGap t < β → β < 1 / 2 →
        ((fun n ↦ (balancedColoringThreshold n t α : ℝ)) =Θ[atTop]
          (fun n ↦ (Real.log (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)))) ∧
        ((fun n ↦ (balancedColoringThreshold n t α : ℝ)) =Θ[atTop]
          (fun n ↦ (balancedColoringThreshold n t β : ℝ))) := by
  sorry

/-- Unconditional Nikiforov (2008) theorem for all `2`-graphs: `HypergraphNikiforovAt 2 d` for
every `d ≥ 2`. -/
theorem nikiforov_graphs : ∀ d : ℕ, 2 ≤ d → HypergraphNikiforovAt 2 d := by
  sorry

/-- Unconditional Erdős (1964) diagonal multipartite theorem: `HypergraphNikiforovAt t t` for
every `t ≥ 2`. -/
theorem erdos_1964_diagonal : ∀ t : ℕ, 2 ≤ t → HypergraphNikiforovAt t t := by
  sorry

/-- Conditional resolution of Erdős Problem #161 (positive-density part): assuming
`HypergraphNikiforovConjecture` (supplied informally by Mubayi, `arXiv:2611.33108v1`, Theorem 1),
`F^{(t)}(n, α) = Θ_{n→∞}(F^{(t)}(n, β))` holds for all `t ≥ 3` and `α, β ∈ (0, 1/2)`. -/
theorem of_hypergraph_nikiforov :
    HypergraphNikiforovConjecture →
      ∀ t : ℕ, 3 ≤ t → ∀ α β : ℝ,
        0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
        (fun n ↦ (balancedColoringThreshold n t α : ℝ)) =Θ[atTop]
          (fun n ↦ (balancedColoringThreshold n t β : ℝ)) := by
  sorry

end Erdos161
