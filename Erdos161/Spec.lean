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

namespace Erdos161.Spec

open Filter Asymptotics
open scoped Classical

/-- Exact match to `FormalConjecturesForMathlib.Hypergraph.balancedColoringThreshold`:
    the least `m` such that there exists a 2-coloring of `r`-subsets of `Fin n` where every
    `X ⊆ Fin n` with `|X| ≥ m` has both `> 0` and `≥ α * C(|X|, r)` edges of each color. -/
noncomputable def balancedColoringThreshold (n r : ℕ) (α : ℝ) : ℕ :=
  sInf {m | ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), m ≤ X.card →
    ∀ b : Bool, let count := ((X.powersetCard r).filter (fun e ↦ c e = b)).card
    0 < count ∧ α * (X.card.choose r : ℝ) ≤ count}

def TargetStmt : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∀ α β : ℝ,
    0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
    (fun n ↦ (balancedColoringThreshold n t α : ℝ)) =Θ[atTop]
      (fun n ↦ (balancedColoringThreshold n t β : ℝ))

def TargetStmtUpperBound : Prop :=
  ∀ t : ℕ, 2 ≤ t → ∀ α : ℝ, 0 < α → α < 1 / 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (balancedColoringThreshold n t α : ℝ) ≤ C * (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1))

def TargetStmtT3 : Prop :=
  ∀ α β : ℝ, 0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
    (fun n ↦ (balancedColoringThreshold n 3 α : ℝ)) =Θ[atTop]
      (fun n ↦ (balancedColoringThreshold n 3 β : ℝ))

/-- Conlon–Fox–Sudakov (2008) polylogarithmic lower bound for all `t ≥ 2` and `α ∈ (0, 1/2)`. -/
def TargetStmtCFS08LowerBound : Prop :=
  ∀ t : ℕ, 2 ≤ t → ∀ α : ℝ, 0 < α → α < 1 / 2 →
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (Real.log (n : ℝ)) ^ δ ≤ (balancedColoringThreshold n t α : ℝ)

/-- Quantitative single-jump theorem for `t = 4` on `(343 / 838, 1 / 2)`
    (relative discrepancy `δ < 152 / 838 ≈ 0.1814`), proved via CFS11-on-3-link
    pigeonhole and 4-point Bernstein minimax duality (`27, 3375, 250, 1376`). -/
def TargetStmtT4Window : Prop :=
  ∀ α β : ℝ, 343 / 838 < α → α < 1 / 2 → 343 / 838 < β → β < 1 / 2 →
    (fun n ↦ (balancedColoringThreshold n 4 α : ℝ)) =Θ[atTop]
      (fun n ↦ (balancedColoringThreshold n 4 β : ℝ))


/-- Auxiliary binomial-power sum `S_t(z) = ∑_{k=0}^{t-3} C(t-3, k) * (z + k)^t`. -/
noncomputable def erdos161PowerSum (t : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (t - 2), ((Nat.choose (t - 3) k : ℝ) * (z + (k : ℝ)) ^ t)

/-- Universal CFS11 + Erdős(1964) cubic divided-difference discrepancy half-width `Δ_CFS(t)`
    at the fixed rational nodes `z ∈ {0, 1/4, 5/4, 4}` (integer weights `-33, 44, -12, 1`). -/
noncomputable def erdos161UniversalGap (t : ℕ) : ℝ :=
  (55 * (Nat.factorial t : ℝ)) /
    (16 * (33 * erdos161PowerSum t 0
         + 44 * erdos161PowerSum t (1 / 4)
         + 12 * erdos161PowerSum t (5 / 4)
         + erdos161PowerSum t 4))

/-- Universal All-`t ≥ 4` Quantitative Exact-Exponent Discrepancy Window Theorem for Erdős #161:
    For every uniformity `t ≥ 4` and all `α, β ∈ (1/2 - Δ_CFS(t), 1/2)`,
    `F^{(t)}(n, α) = Θ_{t,α}((log n)^{1/(t-1)})` and `F^{(t)}(n, α) = Θ_{t,α,β}(F^{(t)}(n, β))`. -/
def TargetStmtAllTWindow : Prop :=
  ∀ t : ℕ, 4 ≤ t →
    ∀ α β : ℝ,
      1 / 2 - erdos161UniversalGap t < α → α < 1 / 2 →
      1 / 2 - erdos161UniversalGap t < β → β < 1 / 2 →
      ((fun n ↦ (balancedColoringThreshold n t α : ℝ)) =Θ[atTop]
        (fun n ↦ (Real.log (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)))) ∧
      ((fun n ↦ (balancedColoringThreshold n t α : ℝ)) =Θ[atTop]
        (fun n ↦ (balancedColoringThreshold n t β : ℝ)))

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
    (Rödl–Schacht 2012; Girão–Hunter–Wigderson 2025; Fox–Wigderson–Zhou 2026). -/
def HypergraphNikiforovConjecture : Prop :=
  ∀ t d : ℕ, 2 ≤ t → t ≤ d → HypergraphNikiforovAt t d

/-- Complete Nikiforov Reduction & Unconditional Base Suite for Erdős Problem #161:
    (1) Unconditional Nikiforov (2008) theorem for all 2-graphs (`t = 2, ∀ d ≥ 2`);
    (2) Unconditional Erdős (1964) diagonal case for all uniformities (`∀ t ≥ 2, d = t`);
    (3) Conditional resolution of the full Erdős Problem #161 (`TargetStmt` for all `t ≥ 3`
        and all `α, β ∈ (0, 1/2)`) assuming `HypergraphNikiforovConjecture`. -/
def TargetStmtNikiforovReduction : Prop :=
  (∀ d : ℕ, 2 ≤ d → HypergraphNikiforovAt 2 d) ∧
  (∀ t : ℕ, 2 ≤ t → HypergraphNikiforovAt t t) ∧
  (HypergraphNikiforovConjecture → TargetStmt)

end Erdos161.Spec
