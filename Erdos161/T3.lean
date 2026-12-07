module

public import Erdos161.Spec
public import Mathlib

@[expose] public section

namespace Erdos161.T3
open Filter Asymptotics Erdos161.Spec

/-- For fixed α ∈ (0, 1/2), let E := (Finset.univ : Finset (Fin n)).powersetCard 3 and set u = α / (1 - α) ∈ (0, 1). For any finite set S of size M, the exact finite product identity ∑_{f : S → Bool} u ^ (count false f) = (1 + u) ^ M gives that the number of colorings c : E → Bool with count_b(X) ≤ α * M on a fixed k-subset X (M = C(k, 3)) is at most 2 ^ |E| * ((1 + u) / (2 * u ^ α)) ^ M. By strict convexity / KL divergence, ρ := (1 + u) / (2 * u ^ α) < 1, so δ := -Real.log ρ > 0. Taking m = ⌈C * √(log n)⌉ with C^2 > 24 / δ, for sufficiently large n we have m ≥ 3 and union-bounding over k ∈ [m, n], both colors b ∈ Bool, and all C(n, k) ≤ n^k subsets X of size k gives ∑_{k=m}^n 2 * n^k * exp(-δ * C(k, 3)) < 1. Hence there exists a coloring c where every X with |X| ≥ m has both counts > α * C(|X|, 3) > 0, yielding balancedColoringThreshold n 3 α ≤ m ≤ (C + 1) * √(log n). -/
lemma threshold_upper_probabilistic (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (balancedColoringThreshold n 3 α : ℝ) ≤ C * Real.sqrt (Real.log (n : ℝ)) := by
  set u : ℝ := α / (1 - α)
  have h1α : 0 < 1 - α := by linarith
  have hu0 : 0 < u := div_pos hα0 h1α
  have hu1 : u < 1 := by
    rw [div_lt_one h1α]
    linarith
  have hlogu_neg : Real.log u < 0 := Real.log_neg hu0 hu1
  have h1u : (1 + u) / 2 = 1 / (2 * (1 - α)) := by
    simp only [u]
    field_simp
    ring
  have h1u_pos : 0 < (1 + u) / 2 := by positivity
  set δ : ℝ := α * Real.log u - Real.log ((1 + u) / 2)
  have hδ : 0 < δ := by
    have h1 : Real.log (1 / (2 * α)) < 1 / (2 * α) - 1 := by
      apply Real.log_lt_sub_one_of_pos (by positivity)
      intro heq
      have : 2 * α = 1 := by
        field_simp at heq
        linarith
      linarith
    have h2 : Real.log (1 / (2 * (1 - α))) < 1 / (2 * (1 - α)) - 1 := by
      apply Real.log_lt_sub_one_of_pos (by positivity)
      intro heq
      have : 2 * (1 - α) = 1 := by
        field_simp at heq
        linarith
      linarith
    have hsum : α * Real.log (1 / (2 * α)) + (1 - α) * Real.log (1 / (2 * (1 - α))) < 0 := by
      have hα_mul := mul_lt_mul_of_pos_left h1 hα0
      have h1α_mul := mul_lt_mul_of_pos_left h2 h1α
      have hrhs : α * (1 / (2 * α) - 1) + (1 - α) * (1 / (2 * (1 - α)) - 1) = 0 := by
        field_simp
        ring
      linarith
    have hlog_eq : α * Real.log (1 / (2 * α)) + (1 - α) * Real.log (1 / (2 * (1 - α))) = -δ := by
      simp only [δ, h1u, u]
      rw [one_div, Real.log_inv, one_div, Real.log_inv,
        Real.log_mul (by norm_num) (ne_of_gt hα0),
        Real.log_mul (by norm_num) (ne_of_gt h1α),
        Real.log_div (ne_of_gt hα0) (ne_of_gt h1α)]
      ring
    linarith
  set C₀ : ℝ := Real.sqrt (48 / δ)
  have hC₀ : 0 < C₀ := Real.sqrt_pos.mpr (by positivity)
  have hC₀_sq : C₀ ^ 2 = 48 / δ := Real.sq_sqrt (by positivity)
  refine ⟨C₀ + 1, by positivity, ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev1 : ∀ᶠ n : ℕ in atTop, max (4 / C₀) 1 ≤ Real.sqrt (Real.log (n : ℝ)) :=
    htend.eventually_ge_atTop (max (4 / C₀) 1)
  have hev2 : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  filter_upwards [hev1, hev2] with n hsqrt hn2
  have hsqrt1 : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := le_trans (le_max_right _ _) hsqrt
  have hsqrt4 : 4 / C₀ ≤ Real.sqrt (Real.log (n : ℝ)) := le_trans (le_max_left _ _) hsqrt
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    by_contra hle
    push_neg at hle
    have : Real.sqrt (Real.log (n : ℝ)) = 0 := Real.sqrt_eq_zero_of_nonpos hle
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set m : ℕ := Nat.ceil (C₀ * Real.sqrt (Real.log (n : ℝ)))
  have hm_ge : C₀ * Real.sqrt (Real.log (n : ℝ)) ≤ (m : ℝ) := Nat.le_ceil _
  have hm4_real : (4 : ℝ) ≤ (m : ℝ) := by
    have h4 : (4 : ℝ) ≤ C₀ * Real.sqrt (Real.log (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hsqrt4 (le_of_lt hC₀)
      have hcancel : C₀ * (4 / C₀) = 4 := by field_simp
      linarith
    linarith
  have hm4 : 4 ≤ m := by exact_mod_cast hm4_real
  have hm_le_C : (m : ℝ) ≤ (C₀ + 1) * Real.sqrt (Real.log (n : ℝ)) := by
    have hlt : (m : ℝ) < C₀ * Real.sqrt (Real.log (n : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  suffices hmem : ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), m ≤ X.card →
      ∀ b : Bool, let count := ((X.powersetCard 3).filter (fun e ↦ c e = b)).card
      0 < count ∧ α * (X.card.choose 3 : ℝ) ≤ count by
    have hle : balancedColoringThreshold n 3 α ≤ m := Nat.sInf_le hmem
    have hle_real : (balancedColoringThreshold n 3 α : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
    exact le_trans hle_real hm_le_C
  let E : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 3
  let S : Finset (Fin n) → Finset ↥E := fun X ↦ Finset.univ.filter (fun e : ↥E ↦ e.1 ⊆ X)
  have hScard : ∀ X : Finset (Fin n), (S X).card = X.card.choose 3 := by
    intro X
    rw [← Finset.card_powersetCard 3 X]
    refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
    · intro e he
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rw [Finset.mem_powersetCard]
      exact ⟨he, (Finset.mem_powersetCard.mp e.2).2⟩
    · intro e₁ _ e₂ _ h
      exact Subtype.ext h
    · intro e he
      rw [Finset.mem_powersetCard] at he
      have heE : e ∈ E := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he.2⟩
      exact ⟨⟨e, heE⟩, by simp [S, he.1], rfl⟩
  let Bad : Finset (Fin n) → Bool → Finset (↥E → Bool) := fun X b ↦
    Finset.univ.filter (fun f ↦
      (((S X).filter (fun e ↦ f e = b)).card : ℝ) ≤ α * ((S X).card : ℝ))
  have hBad : ∀ (X : Finset (Fin n)) (b : Bool),
      ((Bad X b).card : ℝ) ≤
        (Fintype.card (↥E → Bool) : ℝ) * Real.exp (-δ * (X.card.choose 3 : ℝ)) := by
    intro X b
    let w : ↥E → Bool → ℝ := fun e val ↦ if e ∈ S X then (if val = b then u else 1) else 1
    have hprod_f : ∀ f : ↥E → Bool,
        ∏ e : ↥E, w e (f e) = u ^ ((S X).filter (fun e ↦ f e = b)).card := by
      intro f
      calc ∏ e : ↥E, w e (f e)
          = ∏ e ∈ S X, (if f e = b then u else 1) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : ↥E ↦ e ∈ S X)]
            have h1 : Finset.univ.filter (fun e : ↥E ↦ e ∈ S X) = S X := by ext; simp
            rw [h1]
            have h2 : ∏ e ∈ Finset.univ.filter (fun e : ↥E ↦ ¬ e ∈ S X), w e (f e) = 1 := by
              apply Finset.prod_eq_one
              intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
              simp [w, he]
            rw [h2, mul_one]
            apply Finset.prod_congr rfl
            intro e he
            simp [w, he]
        _ = ∏ e ∈ (S X).filter (fun e ↦ f e = b), u := by
            rw [← Finset.prod_filter_mul_prod_filter_not (S X) (fun e ↦ f e = b)]
            have h2 : ∏ e ∈ (S X).filter (fun e ↦ ¬ f e = b),
                (if f e = b then u else 1) = 1 := by
              apply Finset.prod_eq_one
              intro e he
              simp only [Finset.mem_filter] at he
              simp [he.2]
            rw [h2, mul_one]
            apply Finset.prod_congr rfl
            intro e he
            simp only [Finset.mem_filter] at he
            simp [he.2]
        _ = u ^ ((S X).filter (fun e ↦ f e = b)).card := by
            simp [Finset.prod_const]
    have hsum_prod : ∑ f : ↥E → Bool, u ^ ((S X).filter (fun e ↦ f e = b)).card =
        (2 : ℝ) ^ (Fintype.card ↥E) * ((1 + u) / 2) ^ (S X).card := by
      simp_rw [← hprod_f, ← Fintype.prod_sum]
      have hfactor : ∀ e : ↥E, ∑ val : Bool, w e val = if e ∈ S X then (1 + u) else 2 := by
        intro e
        cases b <;> by_cases he : e ∈ S X <;> simp [w, he, add_comm]
      simp_rw [hfactor]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : ↥E ↦ e ∈ S X)]
      have h1 : Finset.univ.filter (fun e : ↥E ↦ e ∈ S X) = S X := by ext; simp
      have hcard_add : (S X).card + (Finset.univ.filter (fun e : ↥E ↦ ¬ e ∈ S X)).card =
          Fintype.card ↥E := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ↥E))
          (p := fun e : ↥E ↦ e ∈ S X)
        rw [h1, Finset.card_univ] at this
        exact this
      rw [h1]
      have hp1 : ∏ e ∈ S X, (if e ∈ S X then (1 + u) else 2) = (1 + u) ^ (S X).card := by
        calc ∏ e ∈ S X, (if e ∈ S X then (1 + u) else 2)
            = ∏ _e ∈ S X, (1 + u) := Finset.prod_congr rfl (fun e he ↦ if_pos he)
          _ = (1 + u) ^ (S X).card := Finset.prod_const _
      have hp2 : ∏ e ∈ Finset.univ.filter (fun e : ↥E ↦ ¬ e ∈ S X),
          (if e ∈ S X then (1 + u) else 2) =
          (2 : ℝ) ^ (Finset.univ.filter (fun e : ↥E ↦ ¬ e ∈ S X)).card := by
        calc ∏ e ∈ Finset.univ.filter (fun e : ↥E ↦ ¬ e ∈ S X),
              (if e ∈ S X then (1 + u) else 2)
            = ∏ _e ∈ Finset.univ.filter (fun e : ↥E ↦ ¬ e ∈ S X), (2 : ℝ) :=
              Finset.prod_congr rfl (fun e he ↦ if_neg (Finset.mem_filter.mp he).2)
          _ = (2 : ℝ) ^ (Finset.univ.filter (fun e : ↥E ↦ ¬ e ∈ S X)).card := Finset.prod_const _
      rw [hp1, hp2, ← hcard_add, pow_add, div_pow]
      field_simp
    have hmarkov : ((Bad X b).card : ℝ) * Real.exp (α * ((S X).card : ℝ) * Real.log u) ≤
        ∑ f : ↥E → Bool, u ^ ((S X).filter (fun e ↦ f e = b)).card := by
      calc ((Bad X b).card : ℝ) * Real.exp (α * ((S X).card : ℝ) * Real.log u)
          = ∑ _f ∈ Bad X b, Real.exp (α * ((S X).card : ℝ) * Real.log u) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ f ∈ Bad X b, u ^ ((S X).filter (fun e ↦ f e = b)).card := by
            apply Finset.sum_le_sum
            intro f hf
            simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hf
            have hexp_le : α * ((S X).card : ℝ) * Real.log u ≤
                (((S X).filter (fun e ↦ f e = b)).card : ℝ) * Real.log u :=
              mul_le_mul_of_nonpos_right hf (le_of_lt hlogu_neg)
            calc Real.exp (α * ((S X).card : ℝ) * Real.log u)
                ≤ Real.exp ((((S X).filter (fun e ↦ f e = b)).card : ℝ) * Real.log u) :=
                  Real.exp_le_exp.mpr hexp_le
              _ = u ^ ((S X).filter (fun e ↦ f e = b)).card := by
                  rw [Real.exp_nat_mul, Real.exp_log hu0]
        _ ≤ ∑ f : ↥E → Bool, u ^ ((S X).filter (fun e ↦ f e = b)).card := by
            apply Finset.sum_le_univ_sum_of_nonneg
            intro f
            positivity
    rw [hsum_prod] at hmarkov
    have hpow_exp : ((1 + u) / 2) ^ (S X).card =
        Real.exp (((S X).card : ℝ) * Real.log ((1 + u) / 2)) := by
      rw [Real.exp_nat_mul, Real.exp_log h1u_pos]
    rw [hpow_exp] at hmarkov
    have hmul := mul_le_mul_of_nonneg_right hmarkov
      (le_of_lt (Real.exp_pos (-(α * ((S X).card : ℝ) * Real.log u))))
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
      mul_assoc, ← Real.exp_add] at hmul
    have hcard_fun : (Fintype.card (↥E → Bool) : ℝ) = (2 : ℝ) ^ (Fintype.card ↥E) := by
      simp
    rw [hcard_fun, ← hScard X]
    refine le_trans hmul (le_of_eq ?_)
    congr 2
    simp only [δ]
    ring
  let BigSets : Finset (Finset (Fin n)) := Finset.univ.filter (fun X : Finset (Fin n) ↦ m ≤ X.card)
  let BadAll : Finset (↥E → Bool) :=
    BigSets.biUnion (fun X ↦ Finset.univ.biUnion (fun b : Bool ↦ Bad X b))
  have hBadAll_card : (BadAll.card : ℝ) ≤
      (Fintype.card (↥E → Bool) : ℝ) *
        ∑ X ∈ BigSets, (2 : ℝ) * Real.exp (-δ * (X.card.choose 3 : ℝ)) := by
    calc (BadAll.card : ℝ)
        ≤ ∑ X ∈ BigSets, ((Finset.univ.biUnion (fun b : Bool ↦ Bad X b)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ X ∈ BigSets, ∑ b : Bool, ((Bad X b).card : ℝ) := by
          apply Finset.sum_le_sum
          intro X _
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ X ∈ BigSets, ∑ _b : Bool,
            (Fintype.card (↥E → Bool) : ℝ) * Real.exp (-δ * (X.card.choose 3 : ℝ)) := by
          apply Finset.sum_le_sum
          intro X _
          apply Finset.sum_le_sum
          intro b _
          exact hBad X b
      _ = (Fintype.card (↥E → Bool) : ℝ) *
            ∑ X ∈ BigSets, (2 : ℝ) * Real.exp (-δ * (X.card.choose 3 : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro X _
          simp only [Fintype.sum_bool]
          ring
  have hgroup : ∑ X ∈ BigSets, (2 : ℝ) * Real.exp (-δ * (X.card.choose 3 : ℝ)) =
      ∑ k ∈ Finset.Icc m n, (n.choose k : ℝ) * ((2 : ℝ) * Real.exp (-δ * (k.choose 3 : ℝ))) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc m n)]
    · apply Finset.sum_congr rfl
      intro k hk
      have hfib : BigSets.filter (fun X ↦ X.card = k) =
          (Finset.univ : Finset (Fin n)).powersetCard k := by
        ext X
        simp only [BigSets, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_powersetCard, Finset.subset_univ, Finset.mem_Icc] at hk ⊢
        constructor
        · rintro ⟨_, h⟩; exact h
        · intro h; exact ⟨h ▸ hk.1, h⟩
      rw [hfib]
      have hcongr : ∑ X ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (2 : ℝ) * Real.exp (-δ * (X.card.choose 3 : ℝ)) =
          ∑ _X ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (2 : ℝ) * Real.exp (-δ * (k.choose 3 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro X hX
        rw [(Finset.mem_powersetCard.mp hX).2]
      rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    · intro X hX
      simp only [BigSets, Finset.mem_filter, Finset.mem_univ, true_and] at hX
      rw [Finset.mem_Icc]
      exact ⟨hX, by simpa using Finset.card_le_univ X⟩
  have hchoose3 : ∀ k : ℕ, 4 ≤ k → (k : ℝ) ^ 3 ≤ 24 * (k.choose 3 : ℝ) := by
    intro k hk
    have hdesc : k.descFactorial 3 = 6 * k.choose 3 := by
      have h3 : Nat.factorial 3 = 6 := by decide
      rw [Nat.descFactorial_eq_factorial_mul_choose, h3]
    have hdesc2 : k.descFactorial 3 = k * (k - 1) * (k - 2) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    have hnat : k ^ 3 ≤ 4 * (k * (k - 1) * (k - 2)) := by
      have hk1 : 1 ≤ k := by omega
      have hk2 : 2 ≤ k := by omega
      zify [hk1, hk2]
      have hk4z : (4 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      have hcub : (0 : ℤ) ≤ (k : ℤ) ^ 2 * ((k : ℤ) - 4) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      linarith [show (4 : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2)) - (k : ℤ) ^ 3 =
        3 * ((k : ℤ) ^ 2 * ((k : ℤ) - 4)) + 8 * (k : ℤ) by ring]
    have hnat2 : k ^ 3 ≤ 24 * k.choose 3 := by omega
    exact_mod_cast hnat2
  have hsum_lt_one : ∑ X ∈ BigSets, (2 : ℝ) * Real.exp (-δ * (X.card.choose 3 : ℝ)) < 1 := by
    rw [hgroup]
    have hterm : ∀ k ∈ Finset.Icc m n,
        (n.choose k : ℝ) * ((2 : ℝ) * Real.exp (-δ * (k.choose 3 : ℝ))) ≤
          2 / (n : ℝ) ^ 4 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk4 : 4 ≤ k := le_trans hm4 hk.1
      have hk4_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      have hk_ge : C₀ * Real.sqrt (Real.log (n : ℝ)) ≤ (k : ℝ) :=
        le_trans hm_ge (by exact_mod_cast hk.1)
      have hk_sq : C₀ ^ 2 * Real.log (n : ℝ) ≤ (k : ℝ) ^ 2 := by
        have hsq := mul_self_le_mul_self (by positivity) hk_ge
        calc C₀ ^ 2 * Real.log (n : ℝ)
            = (C₀ * Real.sqrt (Real.log (n : ℝ))) * (C₀ * Real.sqrt (Real.log (n : ℝ))) := by
              rw [mul_mul_mul_comm, Real.mul_self_sqrt (le_of_lt hlog_pos), sq]
          _ ≤ (k : ℝ) * (k : ℝ) := hsq
          _ = (k : ℝ) ^ 2 := by rw [sq]
      have hδk2 : 2 * Real.log (n : ℝ) ≤ δ * (k : ℝ) ^ 2 / 24 := by
        rw [hC₀_sq] at hk_sq
        have hmul := mul_le_mul_of_nonneg_left hk_sq (le_of_lt hδ)
        have hcancel : δ * (48 / δ * Real.log (n : ℝ)) = 48 * Real.log (n : ℝ) := by field_simp
        linarith
      have hδk3 : 2 * (k : ℝ) * Real.log (n : ℝ) ≤ δ * (k.choose 3 : ℝ) := by
        have h1 : 2 * (k : ℝ) * Real.log (n : ℝ) ≤ δ * (k : ℝ) ^ 3 / 24 := by
          have := mul_le_mul_of_nonneg_left hδk2 (by positivity : (0 : ℝ) ≤ (k : ℝ))
          linarith
        have h2 : δ * (k : ℝ) ^ 3 / 24 ≤ δ * (k.choose 3 : ℝ) := by
          have := mul_le_mul_of_nonneg_left (hchoose3 k hk4) (le_of_lt hδ)
          linarith
        linarith
      have hchoose_le : (n.choose k : ℝ) ≤ Real.exp ((k : ℝ) * Real.log (n : ℝ)) := by
        have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
        rw [Real.exp_nat_mul, Real.exp_log hn_pos]
        exact h1
      have hexp_le : Real.exp ((k : ℝ) * Real.log (n : ℝ) + -δ * (k.choose 3 : ℝ)) ≤
          Real.exp (-(4 : ℝ) * Real.log (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have h4log : 4 * Real.log (n : ℝ) ≤ (k : ℝ) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hk4_real (le_of_lt hlog_pos)
        linarith
      have hexp4 : Real.exp (-(4 : ℝ) * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ 4 := by
        rw [neg_mul, Real.exp_neg, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
      calc (n.choose k : ℝ) * ((2 : ℝ) * Real.exp (-δ * (k.choose 3 : ℝ)))
          ≤ Real.exp ((k : ℝ) * Real.log (n : ℝ)) * ((2 : ℝ) * Real.exp (-δ * (k.choose 3 : ℝ))) := by
            apply mul_le_mul_of_nonneg_right hchoose_le (by positivity)
        _ = 2 * Real.exp ((k : ℝ) * Real.log (n : ℝ) + -δ * (k.choose 3 : ℝ)) := by
            rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Real.exp_add]
        _ ≤ 2 * Real.exp (-(4 : ℝ) * Real.log (n : ℝ)) := by
            apply mul_le_mul_of_nonneg_left hexp_le (by norm_num)
        _ = 2 / (n : ℝ) ^ 4 := by
            rw [hexp4]
            ring
    calc ∑ k ∈ Finset.Icc m n, (n.choose k : ℝ) * ((2 : ℝ) * Real.exp (-δ * (k.choose 3 : ℝ)))
        ≤ ∑ _k ∈ Finset.Icc m n, (2 / (n : ℝ) ^ 4) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc m n).card : ℝ) * (2 / (n : ℝ) ^ 4) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (2 / (n : ℝ) ^ 4) := by
          have hcard : (Finset.Icc m n).card ≤ n := by
            rw [Nat.card_Icc]
            omega
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ < 1 := by
          have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          have hn2_sq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          have hcube : (2 : ℝ) < (n : ℝ) ^ 3 := by nlinarith
          have : (n : ℝ) * (2 / (n : ℝ) ^ 4) = 2 / (n : ℝ) ^ 3 := by
            field_simp
          rw [this, div_lt_one (by positivity)]
          exact hcube
  have hBadAll_lt : BadAll.card < Fintype.card (↥E → Bool) := by
    have hpos : (0 : ℝ) < (Fintype.card (↥E → Bool) : ℝ) := by positivity
    have hlt_real : (BadAll.card : ℝ) < (Fintype.card (↥E → Bool) : ℝ) := by
      calc (BadAll.card : ℝ)
          ≤ (Fintype.card (↥E → Bool) : ℝ) *
              ∑ X ∈ BigSets, (2 : ℝ) * Real.exp (-δ * (X.card.choose 3 : ℝ)) := hBadAll_card
        _ < (Fintype.card (↥E → Bool) : ℝ) * 1 := mul_lt_mul_of_pos_left hsum_lt_one hpos
        _ = (Fintype.card (↥E → Bool) : ℝ) := mul_one _
    exact_mod_cast hlt_real
  have hne : (Finset.univ \ BadAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (↥E → Bool)) ⊆ BadAll := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨f, hf⟩ := hne
  rw [Finset.mem_sdiff] at hf
  have hf_not_bad : f ∉ BadAll := hf.2
  refine ⟨fun e ↦ if h : e ∈ E then f ⟨e, h⟩ else false, ?_⟩
  intro X hXm b
  have hX_big : X ∈ BigSets := by
    simp [BigSets, hXm]
  have hf_not : f ∉ Bad X b := by
    intro hmem
    apply hf_not_bad
    exact Finset.mem_biUnion.mpr ⟨X, hX_big, Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hmem⟩⟩
  simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hf_not
  have hcount_eq : ((X.powersetCard 3).filter
      (fun e ↦ (if h : e ∈ E then f ⟨e, h⟩ else false) = b)).card =
      ((S X).filter (fun e ↦ f e = b)).card := by
    refine Finset.card_bij (fun e he ↦ ⟨e, ?_⟩) ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_powersetCard] at he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he.1.2⟩
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at he
      have heE : e ∈ E := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he.1.2⟩
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and]
      refine ⟨he.1.1, ?_⟩
      simpa [heE] using he.2
    · intro e₁ _ e₂ _ h
      exact congrArg Subtype.val h
    · intro e he
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at he
      refine ⟨e.1, ?_, Subtype.eta e e.2⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨he.1, (Finset.mem_powersetCard.mp e.2).2⟩, by simp [e.2, he.2]⟩
  rw [hcount_eq]
  rw [hScard X] at hf_not
  have hchoose_pos : 0 < X.card.choose 3 := Nat.choose_pos (by omega)
  have hα_pos : 0 < α * (X.card.choose 3 : ℝ) := mul_pos hα0 (by exact_mod_cast hchoose_pos)
  refine ⟨?_, le_of_lt hf_not⟩
  have : (0 : ℝ) < (((S X).filter (fun e ↦ f e = b)).card : ℝ) := lt_trans hα_pos hf_not
  exact_mod_cast this

/-- Let a = (A.card + 1) / 2. If A = ∅ then a = 0 and A' = ∅, B' = B works trivially. Otherwise a ≥ 1. For every d : ℕ, elementary induction shows (d.choose a : ℤ) ≥ (d : ℤ) - a + 1. Let d(y) = (A.filter (fun x ↦ R x y)).card for y ∈ B, so ∑_{y ∈ B} d(y) = |R| ≥ |A|*|B|/2. Double counting pairs (A', y) with A' ∈ A.powersetCard a and ∀ x ∈ A', R x y gives ∑_{A' ∈ A.powersetCard a} |B'(A')| = ∑_{y ∈ B} (d(y)).choose a. When |A| = 2r (so a = r), this sum is ≥ |R| - (r - 1)*|B| ≥ |B| and C(2r, r) ≤ 2^(2r). When |A| = 2r + 1 (so a = r + 1), twice this sum is ≥ 2*|R| - 2*r*|B| ≥ |B| and 2*C(2r+1, r+1) ≤ 2^(2r+1). In both cases, by pigeonhole over the nonempty finset A.powersetCard a, there exists A' ⊆ A of size a whose common neighborhood B' ⊆ B satisfies B.card ≤ 2 ^ A.card * B'.card. -/
lemma cfs_lemma1_bipartite_dense {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [DecidableRel R]
    (hR : A.card * B.card ≤ 2 * ((A ×ˢ B).filter (fun p ↦ R p.1 p.2)).card) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      A'.card = (A.card + 1) / 2 ∧
      B.card ≤ 2 ^ A.card * B'.card ∧
      ∀ x ∈ A', ∀ y ∈ B', R x y := by
  by_cases hA : A.card = 0
  · refine ⟨∅, Finset.empty_subset A, B, Finset.Subset.refl B, ?_, ?_, ?_⟩
    · simp [hA]
    · simp [hA]
    · intro x hx
      exact absurd hx (Finset.notMem_empty x)
  · set n := A.card
    set a := (n + 1) / 2
    have ha1 : 1 ≤ a := by omega
    have han : a ≤ n := by omega
    have hchoose_lb : ∀ d : ℕ, d + 1 ≤ d.choose a + a := by
      intro d
      induction d with
      | zero => omega
      | succ d ih =>
        by_cases hda : d + 1 < a
        · omega
        · by_cases heq : d + 1 = a
          · rw [heq, Nat.choose_self]
            omega
          · have ha_succ : (a - 1).succ = a := by omega
            have hpos : 1 ≤ d.choose (a - 1) := Nat.choose_pos (by omega)
            have hch := Nat.choose_succ_succ d (a - 1)
            rw [ha_succ, Nat.succ_eq_add_one] at hch
            omega
    have hE : ((A ×ˢ B).filter (fun p ↦ R p.1 p.2)).card =
        ∑ y ∈ B, (A.filter (fun x ↦ R x y)).card := by
      calc ((A ×ˢ B).filter (fun p ↦ R p.1 p.2)).card
          = ∑ p ∈ A ×ˢ B, if R p.1 p.2 then 1 else 0 := by rw [Finset.card_filter]
        _ = ∑ x ∈ A, ∑ y ∈ B, if R x y then 1 else 0 := Finset.sum_product ..
        _ = ∑ y ∈ B, ∑ x ∈ A, if R x y then 1 else 0 := Finset.sum_comm
        _ = ∑ y ∈ B, (A.filter (fun x ↦ R x y)).card := by simp_rw [Finset.card_filter]
    let B' : Finset α → Finset β := fun A' ↦ B.filter (fun y ↦ ∀ x ∈ A', R x y)
    have hdouble : ∑ A' ∈ A.powersetCard a, (B' A').card =
        ∑ y ∈ B, ((A.filter (fun x ↦ R x y)).card).choose a := by
      calc ∑ A' ∈ A.powersetCard a, (B' A').card
          = ∑ A' ∈ A.powersetCard a, ∑ y ∈ B, if (∀ x ∈ A', R x y) then 1 else 0 := by
            simp_rw [B', Finset.card_filter]
        _ = ∑ y ∈ B, ∑ A' ∈ A.powersetCard a, if (∀ x ∈ A', R x y) then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ y ∈ B, ((A.powersetCard a).filter (fun A' ↦ ∀ x ∈ A', R x y)).card := by
            simp_rw [Finset.card_filter]
        _ = ∑ y ∈ B, ((A.filter (fun x ↦ R x y)).powersetCard a).card := by
            refine Finset.sum_congr rfl (fun y _ ↦ ?_)
            congr 1
            ext A'
            simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
            constructor
            · rintro ⟨⟨hsub, hcard⟩, hR'⟩
              exact ⟨fun x hx ↦ ⟨hsub hx, hR' x hx⟩, hcard⟩
            · rintro ⟨hsub, hcard⟩
              exact ⟨⟨fun x hx ↦ (hsub hx).1, hcard⟩, fun x hx ↦ (hsub hx).2⟩
        _ = ∑ y ∈ B, ((A.filter (fun x ↦ R x y)).card).choose a := by
            simp_rw [Finset.card_powersetCard]
    have hsum_lb : ((A ×ˢ B).filter (fun p ↦ R p.1 p.2)).card + B.card ≤
        (∑ A' ∈ A.powersetCard a, (B' A').card) + a * B.card := by
      rw [hE, hdouble]
      have h1 : ∑ y ∈ B, ((A.filter (fun x ↦ R x y)).card + 1) ≤
          ∑ y ∈ B, (((A.filter (fun x ↦ R x y)).card).choose a + a) :=
        Finset.sum_le_sum (fun y _ ↦ hchoose_lb _)
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
      linarith
    have hne : (A.powersetCard a).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard]
      exact Nat.choose_pos han
    obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := Finset.exists_max_image (A.powersetCard a) (fun X ↦ (B' X).card) hne
    have hsum_ub : ∑ A' ∈ A.powersetCard a, (B' A').card ≤ n.choose a * (B' A₀).card := by
      calc ∑ A' ∈ A.powersetCard a, (B' A').card
          ≤ ∑ _A' ∈ A.powersetCard a, (B' A₀).card := Finset.sum_le_sum hA₀_max
        _ = (A.powersetCard a).card * (B' A₀).card := by simp [Finset.sum_const]
        _ = n.choose a * (B' A₀).card := by rw [Finset.card_powersetCard]
    have hA₀_spec := Finset.mem_powersetCard.mp hA₀_mem
    refine ⟨A₀, hA₀_spec.1, B' A₀, Finset.filter_subset _ B, hA₀_spec.2, ?_, ?_⟩
    · rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
      · have ha_eq : a = r := by omega
        have hnb : n * B.card = 2 * (a * B.card) := by
          rw [hr, ha_eq]
          ring
        have hB_le : B.card ≤ ∑ A' ∈ A.powersetCard a, (B' A').card := by omega
        have hch_le : n.choose a ≤ 2 ^ n := by
          rw [← Nat.sum_range_choose n]
          exact Finset.single_le_sum (f := fun k ↦ n.choose k) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
        calc B.card
            ≤ ∑ A' ∈ A.powersetCard a, (B' A').card := hB_le
          _ ≤ n.choose a * (B' A₀).card := hsum_ub
          _ ≤ 2 ^ n * (B' A₀).card := Nat.mul_le_mul_right _ hch_le
      · have ha_eq : a = r + 1 := by omega
        have hnb : n * B.card + B.card = 2 * (a * B.card) := by
          rw [hr, ha_eq]
          ring
        have hB_le : B.card ≤ 2 * ∑ A' ∈ A.powersetCard a, (B' A').card := by omega
        have hch_le : 2 * n.choose a ≤ 2 ^ n := by
          rw [← Nat.sum_range_choose n]
          have hsub : ({r, r + 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            exact Finset.mem_range.mpr (by omega)
          have hpair : ∑ k ∈ ({r, r + 1} : Finset ℕ), n.choose k ≤
              ∑ k ∈ Finset.range (n + 1), n.choose k :=
            Finset.sum_le_sum_of_subset hsub
          rw [Finset.sum_pair (by omega)] at hpair
          have hsymm : n.choose r = n.choose a := by
            have h := Nat.choose_symm (show r ≤ n by omega)
            have hnr : n - r = a := by omega
            rw [hnr] at h
            exact h.symm
          rw [← ha_eq, hsymm] at hpair
          omega
        calc B.card
            ≤ 2 * ∑ A' ∈ A.powersetCard a, (B' A').card := hB_le
          _ ≤ 2 * (n.choose a * (B' A₀).card) := Nat.mul_le_mul_left 2 hsum_ub
          _ = (2 * n.choose a) * (B' A₀).card := by ring
          _ ≤ 2 ^ n * (B' A₀).card := Nat.mul_le_mul_right _ hch_le
    · intro x hx y hy
      exact (Finset.mem_filter.mp hy).2 x hx

/-- Let m = S.card. Since t < ε * m and 2 * ε * m^2 ≤ ∑_{v ∈ S} d(v) ≤ m * (m - 1) (by irreflexivity), we have m ≥ 1, ε < 1/2, and t < m. If t = 0, take U = ∅, W = S. For t ≥ 1, let d(v) = (S.filter (G v)).card; the average degree d̄ = (∑_{v ∈ S} d(v)) / m satisfies d̄ ≥ 2 * ε * m. Consider g(x) = ∏_{i=0}^{t-1} max(0, x - i) on ℝ, which is convex (product of nonnegative nondecreasing convex functions) and satisfies g(d) = t! * C(d, t) for all d : ℕ. By Jensen's inequality (ConvexOn.map_sum_le), (1/m) * ∑_{v ∈ S} t! * C(d(v), t) ≥ g(d̄) = ∏_{i=0}^{t-1} (d̄ - i) ≥ (ε * m)^t since d̄ - i > 2*ε*m - ε*m = ε*m. Double counting pairs (U, v) with U ∈ S.powersetCard t and ∀ u ∈ U, G u v gives ∑_{U ∈ S.powersetCard t} |W(U)| = ∑_{v ∈ S} C(d(v), t) ≥ m * (ε * m)^t / t! ≥ ε^t * m * C(m, t). By pigeonhole over S.powersetCard t, some U has |W(U)| ≥ ε^t * m; Disjoint U W holds by irreflexivity of G. -/
lemma cfs_lemma2_kst_dense {α : Type*} [DecidableEq α]
    (S : Finset α) (G : α → α → Prop) [DecidableRel G]
    (h_irrefl : ∀ x ∈ S, ¬ G x x) (h_symm : ∀ x ∈ S, ∀ y ∈ S, G x y → G y x)
    (ε : ℝ) (hε : 0 < ε) (t : ℕ) (ht : (t : ℝ) < ε * (S.card : ℝ))
    (h_edges : 2 * ε * (S.card : ℝ) ^ 2 ≤ (((S ×ˢ S).filter (fun p ↦ G p.1 p.2)).card : ℝ)) :
    ∃ U ⊆ S, ∃ W ⊆ S,
      Disjoint U W ∧ U.card = t ∧
      ε ^ t * (S.card : ℝ) ≤ (W.card : ℝ) ∧
      ∀ u ∈ U, ∀ w ∈ W, G u w := by
  have _ := h_symm
  set m := S.card
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := by
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hεm : 0 < ε * (m : ℝ) := lt_of_le_of_lt ht0 ht
    exact pos_of_mul_pos_right hεm (le_of_lt hε)
  have hm_pos : 0 < m := by exact_mod_cast hm_pos_real
  have hS_ne : S.Nonempty := Finset.card_pos.mp hm_pos
  have hedges_lt : ((S ×ˢ S).filter (fun p ↦ G p.1 p.2)).card < m * m := by
    obtain ⟨x₀, hx₀⟩ := hS_ne
    have hssub : (S ×ˢ S).filter (fun p ↦ G p.1 p.2) ⊂ S ×ˢ S := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have hmem : (x₀, x₀) ∈ (S ×ˢ S).filter (fun p ↦ G p.1 p.2) := by
        rw [heq]
        exact Finset.mem_product.mpr ⟨hx₀, hx₀⟩
      exact h_irrefl x₀ hx₀ (Finset.mem_filter.mp hmem).2
    simpa [m, Finset.card_product] using Finset.card_lt_card hssub
  have hε_lt : ε < 1 / 2 := by
    have hlt_real : (((S ×ˢ S).filter (fun p ↦ G p.1 p.2)).card : ℝ) < (m : ℝ) ^ 2 := by
      have : (((S ×ˢ S).filter (fun p ↦ G p.1 p.2)).card : ℝ) < ((m * m : ℕ) : ℝ) := by
        exact_mod_cast hedges_lt
      simpa [sq] using this
    have h2ε : 2 * ε * (m : ℝ) ^ 2 < 1 * (m : ℝ) ^ 2 := by linarith
    have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos_real
    have : 2 * ε < 1 := lt_of_mul_lt_mul_right h2ε (le_of_lt hm2_pos)
    linarith
  have ht_le_m : t ≤ m := by
    have hlt : (t : ℝ) < (m : ℝ) := by nlinarith
    exact le_of_lt (by exact_mod_cast hlt)
  let d : α → ℕ := fun w ↦ (S.filter (fun u ↦ G u w)).card
  have hE : ((S ×ˢ S).filter (fun p ↦ G p.1 p.2)).card = ∑ w ∈ S, d w := by
    calc ((S ×ˢ S).filter (fun p ↦ G p.1 p.2)).card
        = ∑ p ∈ S ×ˢ S, if G p.1 p.2 then 1 else 0 := by rw [Finset.card_filter]
      _ = ∑ u ∈ S, ∑ w ∈ S, if G u w then 1 else 0 := Finset.sum_product ..
      _ = ∑ w ∈ S, ∑ u ∈ S, if G u w then 1 else 0 := Finset.sum_comm
      _ = ∑ w ∈ S, d w := by simp_rw [d, Finset.card_filter]
  let W : Finset α → Finset α := fun U ↦ S.filter (fun w ↦ ∀ u ∈ U, G u w)
  have hdouble : ∑ U ∈ S.powersetCard t, (W U).card = ∑ w ∈ S, (d w).choose t := by
    calc ∑ U ∈ S.powersetCard t, (W U).card
        = ∑ U ∈ S.powersetCard t, ∑ w ∈ S, if (∀ u ∈ U, G u w) then 1 else 0 := by
          simp_rw [W, Finset.card_filter]
      _ = ∑ w ∈ S, ∑ U ∈ S.powersetCard t, if (∀ u ∈ U, G u w) then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ w ∈ S, ((S.powersetCard t).filter (fun U ↦ ∀ u ∈ U, G u w)).card := by
          simp_rw [Finset.card_filter]
      _ = ∑ w ∈ S, ((S.filter (fun u ↦ G u w)).powersetCard t).card := by
          refine Finset.sum_congr rfl (fun w _ ↦ ?_)
          congr 1
          ext U
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
          constructor
          · rintro ⟨⟨hsub, hcard⟩, hG⟩
            exact ⟨fun u hu ↦ ⟨hsub hu, hG u hu⟩, hcard⟩
          · rintro ⟨hsub, hcard⟩
            exact ⟨⟨fun u hu ↦ (hsub hu).1, hcard⟩, fun u hu ↦ (hsub hu).2⟩
      _ = ∑ w ∈ S, (d w).choose t := by
          simp_rw [d, Finset.card_powersetCard]
  let g : ℕ → ℝ → ℝ := fun k x ↦ ∏ i ∈ Finset.range k, max (0 : ℝ) (x - (i : ℝ))
  have hg_nonneg : ∀ k x, 0 ≤ g k x := fun k x ↦
    Finset.prod_nonneg (fun _ _ ↦ le_max_left _ _)
  have hg_mono : ∀ k, Monotone (g k) := fun k x y hxy ↦
    Finset.prod_le_prod₀ (fun _ _ ↦ le_max_left _ _)
      (fun _ _ ↦ max_le_max_left 0 (sub_le_sub_right hxy _))
  have hg_convex : ∀ k, ConvexOn ℝ Set.univ (g k) := by
    intro k
    induction k with
    | zero =>
      simpa [g] using (convexOn_const (1 : ℝ) convex_univ)
    | succ k ih =>
      refine ⟨convex_univ, ?_⟩
      intro x _ y _ a b ha hb hab
      simp only [g, Finset.prod_range_succ, smul_eq_mul]
      have h1 : g k (a * x + b * y) ≤ a * g k x + b * g k y := by
        simpa [g, smul_eq_mul] using ih.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      have h2 : max (0 : ℝ) (a * x + b * y - (k : ℝ)) ≤
          a * max (0 : ℝ) (x - (k : ℝ)) + b * max (0 : ℝ) (y - (k : ℝ)) := by
        refine max_le (by positivity) ?_
        have hx : x - (k : ℝ) ≤ max (0 : ℝ) (x - (k : ℝ)) := le_max_right _ _
        have hy : y - (k : ℝ) ≤ max (0 : ℝ) (y - (k : ℝ)) := le_max_right _ _
        have hlin : a * x + b * y - (k : ℝ) = a * (x - (k : ℝ)) + b * (y - (k : ℝ)) := by
          calc a * x + b * y - (k : ℝ)
              = a * x + b * y - (a + b) * (k : ℝ) := by rw [hab, one_mul]
            _ = a * (x - (k : ℝ)) + b * (y - (k : ℝ)) := by ring
        rw [hlin]
        exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      have hmul : g k (a * x + b * y) * max (0 : ℝ) (a * x + b * y - (k : ℝ)) ≤
          (a * g k x + b * g k y) *
            (a * max (0 : ℝ) (x - (k : ℝ)) + b * max (0 : ℝ) (y - (k : ℝ))) :=
        mul_le_mul h1 h2 (le_max_left _ _)
          (add_nonneg (mul_nonneg ha (hg_nonneg k x)) (mul_nonneg hb (hg_nonneg k y)))
      have hcheb : 0 ≤ (g k x - g k y) *
          (max (0 : ℝ) (x - (k : ℝ)) - max (0 : ℝ) (y - (k : ℝ))) := by
        rcases le_total x y with hxy | hyx
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (hg_mono k hxy))
            (sub_nonpos.mpr (max_le_max_left 0 (sub_le_sub_right hxy _)))
        · exact mul_nonneg
            (sub_nonneg.mpr (hg_mono k hyx))
            (sub_nonneg.mpr (max_le_max_left 0 (sub_le_sub_right hyx _)))
      have hid : a * (g k x * max (0 : ℝ) (x - (k : ℝ))) +
            b * (g k y * max (0 : ℝ) (y - (k : ℝ))) -
            (a * g k x + b * g k y) *
              (a * max (0 : ℝ) (x - (k : ℝ)) + b * max (0 : ℝ) (y - (k : ℝ))) =
          a * b * ((g k x - g k y) *
            (max (0 : ℝ) (x - (k : ℝ)) - max (0 : ℝ) (y - (k : ℝ)))) := by
        have ha1 : a = 1 - b := by linarith
        rw [ha1]
        ring
      have hdiff_nonneg : 0 ≤ a * b * ((g k x - g k y) *
          (max (0 : ℝ) (x - (k : ℝ)) - max (0 : ℝ) (y - (k : ℝ)))) :=
        mul_nonneg (mul_nonneg ha hb) hcheb
      linarith
  have hg_nat : ∀ k (n : ℕ), g k (n : ℝ) = (k.factorial : ℝ) * (n.choose k : ℝ) := by
    intro k n
    have hdesc : g k (n : ℝ) = (n.descFactorial k : ℝ) := by
      induction k with
      | zero => simp [g]
      | succ k ih =>
        rw [show g (k + 1) (n : ℝ) = g k (n : ℝ) * max (0 : ℝ) ((n : ℝ) - (k : ℝ)) by
          simp [g, Finset.prod_range_succ]]
        rw [ih, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
        congr 1
        by_cases hkn : k ≤ n
        · rw [Nat.cast_sub hkn, max_eq_right (sub_nonneg.mpr (by exact_mod_cast hkn))]
        · have hsub : n - k = 0 := Nat.sub_eq_zero_of_le (by omega)
          rw [hsub, Nat.cast_zero,
            max_eq_left (sub_nonpos.mpr (by exact_mod_cast (show n ≤ k by omega)))]
    rw [hdesc, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  let d_avg : ℝ := (∑ w ∈ S, (d w : ℝ)) / (m : ℝ)
  have hd_avg_lb : 2 * ε * (m : ℝ) ≤ d_avg := by
    have hsum_lb : 2 * ε * (m : ℝ) ^ 2 ≤ ∑ w ∈ S, (d w : ℝ) := by
      have hE_real : (((S ×ˢ S).filter (fun p ↦ G p.1 p.2)).card : ℝ) = ∑ w ∈ S, (d w : ℝ) := by
        exact_mod_cast hE
      linarith
    rw [le_div_iff₀ hm_pos_real]
    linarith [show 2 * ε * (m : ℝ) * (m : ℝ) = 2 * ε * (m : ℝ) ^ 2 by ring]
  have hjensen : (m : ℝ) * g t d_avg ≤
      (t.factorial : ℝ) * ∑ w ∈ S, ((d w).choose t : ℝ) := by
    have hsum_w : ∑ _w ∈ S, ((1 : ℝ) / (m : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos_real
      change (m : ℝ) * (1 / (m : ℝ)) = 1
      field_simp
    have hj := (hg_convex t).map_sum_le (t := S) (w := fun _ ↦ (1 : ℝ) / (m : ℝ))
      (p := fun w ↦ (d w : ℝ)) (fun _ _ ↦ by positivity) hsum_w (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul] at hj
    have hlhs : ∑ w ∈ S, (1 : ℝ) / (m : ℝ) * (d w : ℝ) = d_avg := by
      rw [← Finset.mul_sum]
      simp only [d_avg]
      ring
    have hrhs : ∑ w ∈ S, (1 : ℝ) / (m : ℝ) * g t (d w : ℝ) =
        (1 : ℝ) / (m : ℝ) * ((t.factorial : ℝ) * ∑ w ∈ S, ((d w).choose t : ℝ)) := by
      simp_rw [hg_nat t]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hlhs, hrhs] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt hm_pos_real)
    have hcancel : (m : ℝ) * ((1 : ℝ) / (m : ℝ) * ((t.factorial : ℝ) * ∑ w ∈ S, ((d w).choose t : ℝ))) =
        (t.factorial : ℝ) * ∑ w ∈ S, ((d w).choose t : ℝ) := by
      field_simp
    linarith
  have hg_avg_lb : (ε * (m : ℝ)) ^ t ≤ g t d_avg := by
    calc (ε * (m : ℝ)) ^ t
        = ∏ _i ∈ Finset.range t, (ε * (m : ℝ)) := by simp [Finset.prod_const]
      _ ≤ ∏ i ∈ Finset.range t, max (0 : ℝ) (d_avg - (i : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i hi ↦ ?_)
          have hi_lt : (i : ℝ) < (t : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
          exact le_trans (by linarith) (le_max_right (0 : ℝ) (d_avg - (i : ℝ)))
  have hdesc_le : m.descFactorial t ≤ m ^ t := by
    clear hjensen hg_avg_lb hd_avg_lb hdouble hE ht_le_m hε_lt hedges_lt ht h_edges
    induction t with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le m k) ih
  have hsum_W_lb : (m.choose t : ℝ) * (ε ^ t * (m : ℝ)) ≤
      ∑ U ∈ S.powersetCard t, ((W U).card : ℝ) := by
    have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
    have hchoose_le : (t.factorial : ℝ) * (m.choose t : ℝ) ≤ (m : ℝ) ^ t := by
      have : t.factorial * m.choose t ≤ m ^ t := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact hdesc_le
      exact_mod_cast this
    have hdouble_real : ∑ U ∈ S.powersetCard t, ((W U).card : ℝ) =
        ∑ w ∈ S, ((d w).choose t : ℝ) := by
      exact_mod_cast hdouble
    rw [hdouble_real]
    refine le_of_mul_le_mul_left ?_ hfac_pos
    calc (t.factorial : ℝ) * ((m.choose t : ℝ) * (ε ^ t * (m : ℝ)))
        = (ε ^ t * (m : ℝ)) * ((t.factorial : ℝ) * (m.choose t : ℝ)) := by ring
      _ ≤ (ε ^ t * (m : ℝ)) * (m : ℝ) ^ t :=
          mul_le_mul_of_nonneg_left hchoose_le (by positivity)
      _ = (m : ℝ) * (ε * (m : ℝ)) ^ t := by rw [mul_pow]; ring
      _ ≤ (m : ℝ) * g t d_avg :=
          mul_le_mul_of_nonneg_left hg_avg_lb (le_of_lt hm_pos_real)
      _ ≤ (t.factorial : ℝ) * ∑ w ∈ S, ((d w).choose t : ℝ) := hjensen
  have hne : (S.powersetCard t).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard]
    exact Nat.choose_pos ht_le_m
  obtain ⟨U₀, hU₀_mem, hU₀_max⟩ :=
    Finset.exists_max_image (S.powersetCard t) (fun U ↦ (W U).card) hne
  have hU₀_spec := Finset.mem_powersetCard.mp hU₀_mem
  refine ⟨U₀, hU₀_spec.1, W U₀, Finset.filter_subset _ S, ?_, hU₀_spec.2, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxU hxW
    exact h_irrefl x (hU₀_spec.1 hxU) ((Finset.mem_filter.mp hxW).2 x hxU)
  · have hsum_ub : ∑ U ∈ S.powersetCard t, ((W U).card : ℝ) ≤
        (m.choose t : ℝ) * ((W U₀).card : ℝ) := by
      calc ∑ U ∈ S.powersetCard t, ((W U).card : ℝ)
          ≤ ∑ _U ∈ S.powersetCard t, ((W U₀).card : ℝ) :=
            Finset.sum_le_sum (fun U hU ↦ by exact_mod_cast hU₀_max U hU)
        _ = ((S.powersetCard t).card : ℝ) * ((W U₀).card : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = (m.choose t : ℝ) * ((W U₀).card : ℝ) := by
            rw [Finset.card_powersetCard]
    have hch_pos : (0 : ℝ) < (m.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht_le_m
    exact le_of_mul_le_mul_left (le_trans hsum_W_lb hsum_ub) hch_pos
  · intro u hu w hw
    exact (Finset.mem_filter.mp hw).2 u hu

/-- First prove the elementary 2-color graph Ramsey bound: any symmetric 2-coloring of pairs on a set of size r = 4^(d-1) contains a monochromatic clique of size d - 1 (by standard Erdős-Szekeres neighborhood-halving induction showing R(s, t) ≤ C(s+t-2, s-1) ≤ 2^(s+t-2)). Set r = 4^(d-1), t₀ = 2^r * m where m = ⌈c_d * √(log N)⌉ with c_d > 0 sufficiently small depending only on r. Run r rounds starting from S_0 = Finset.univ : Finset (Fin N): at round i (0 ≤ i < r), we maintain S_i and pairwise disjoint V_{i,0}, ..., V_{i,i-1} (each of size ≥ 2^(r-i)*m) and edge colors χ(j, k) for j < k < i such that every triple in V_{i,j} × V_{i,k} × S_i has color χ(j, k). Starting from the complete graph G_0 on S_i (edge density ≥ 1/4), iterate j = 0, ..., i-1: pick the majority color χ(j, i) on V_{i,j} × E(G_j) and apply cfs_lemma1_bipartite_dense to halve V_{i,j} to V_{i+1,j} and shrink E(G_j) by at most 2^(-|V_{i,j}|). After i applications, G_i has edge density ε_i ≥ 2^(-2 - i * t₀) on S_i. Apply cfs_lemma2_kst_dense to G_i with t = t₀ to extract disjoint U = V_{i+1,i} (size t₀) and W = S_{i+1} (size ≥ ε_i^{t₀} * |S_i|). Across all r rounds, |S_r| ≥ N * 2^(-C_r * m^2) ≥ m for c_d small enough and N large enough. Finally, apply the 2-color graph Ramsey bound to χ on Fin r to find d - 1 indices i_1 < ... < i_{d-1} monochromatic in color b, and trim V_{r, i_1}, ..., V_{r, i_{d-1}}, S_r to size m. -/
lemma graph_ramsey_and_cfs_theorem2 (d : ℕ) (hd : 3 ≤ d) :
    ∃ c_d : ℝ, 0 < c_d ∧ ∀ᶠ N : ℕ in atTop,
      ∀ c : Finset (Fin N) → Bool,
        ∃ (b : Bool) (m : ℕ) (V : Fin d → Finset (Fin N)),
          c_d * Real.sqrt (Real.log (N : ℝ)) ≤ (m : ℝ) ∧
          Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧
          (∀ i : Fin d, (V i).card = m) ∧
          (∀ i j k : Fin d, i < j → j < k →
            ∀ x ∈ V i, ∀ y ∈ V j, ∀ z ∈ V k, c {x, y, z} = b) := by
  set r : ℕ := 4 ^ (d - 1)
  have hr_pos : 1 ≤ r := Nat.one_le_pow _ _ (by norm_num)
  set A₀ : ℕ := r * 2 ^ r
  have hA₀_pos : 1 ≤ A₀ := Nat.mul_pos hr_pos (Nat.one_le_pow _ _ (by norm_num))
  set M₀ : ℕ := 7 * A₀ ^ 2
  have hM₀_pos : 1 ≤ M₀ := Nat.mul_pos (by norm_num) (Nat.pow_pos hA₀_pos)
  set c_d : ℝ := 1 / (4 * (M₀ : ℝ))
  have hc_d_pos : 0 < c_d := by positivity
  -- Elementary 2-color graph Ramsey bound: R(s, t) ≤ (s + t - 2).choose (s - 1)
  have hramsey : ∀ (n s t : ℕ), s + t = n → 1 ≤ s → 1 ≤ t →
      ∀ (A : Finset (Fin r)) (f : Fin r → Fin r → Bool),
        (∀ x y, f x y = f y x) →
        (s + t - 2).choose (s - 1) ≤ A.card →
        (∃ K ⊆ A, K.card = s ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → f x y = true) ∨
        (∃ K ⊆ A, K.card = t ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → f x y = false) := by
    intro n
    induction n with
    | zero => intro s t hst hs; omega
    | succ n ih =>
      intro s t hst hs ht A f hfsym hcard
      by_cases hs1 : s = 1
      · subst hs1
        have hpos : 0 < A.card := by
          rw [Nat.sub_self, Nat.choose_zero_right] at hcard
          omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        left
        refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton v, ?_⟩
        intro x hx y hy hxy
        simp only [Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hxy
      · by_cases ht1 : t = 1
        · subst ht1
          have hpos : 0 < A.card := by
            have : (s + 1 - 2).choose (s - 1) = 1 := by
              rw [show s + 1 - 2 = s - 1 by omega]
              exact Nat.choose_self _
            omega
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
          right
          refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton v, ?_⟩
          intro x hx y hy hxy
          simp only [Finset.mem_singleton] at hx hy
          exact absurd (hx.trans hy.symm) hxy
        · have hchoose_eq : (s + t - 2).choose (s - 1) =
              (s + t - 3).choose (s - 2) + (s + t - 3).choose (s - 1) := by
            have h1 : s + t - 2 = (s + t - 3) + 1 := by omega
            have h2 : s - 1 = (s - 2) + 1 := by omega
            rw [h1, h2, Nat.choose_succ_succ]
          have hpos : 0 < A.card := by
            have : 1 ≤ (s + t - 2).choose (s - 1) := Nat.choose_pos (by omega)
            omega
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
          let A' := A.erase v
          have hA'_card : A'.card + 1 = A.card := Finset.card_erase_add_one hv
          let AT := A'.filter (fun x ↦ f v x = true)
          let AF := A'.filter (fun x ↦ f v x = false)
          have hpart : AT.card + AF.card = A'.card := by
            have h := Finset.card_filter_add_card_filter_not (s := A') (p := fun x ↦ f v x = true)
            have hAF : A'.filter (fun x ↦ ¬ f v x = true) = AF := by
              ext x; simp [AF]
            rw [hAF] at h
            exact h
          have hcases : (s + t - 3).choose (s - 2) ≤ AT.card ∨
              (s + t - 3).choose (s - 1) ≤ AF.card := by omega
          rcases hcases with hAT | hAF
          · have hrec := ih (s - 1) t (by omega) (by omega) ht AT f hfsym (by
              rw [show s - 1 + t - 2 = s + t - 3 by omega,
                  show s - 1 - 1 = s - 2 by omega]
              exact hAT)
            rcases hrec with ⟨K, hKsub, hKcard, hKf⟩ | ⟨K, hKsub, hKcard, hKf⟩
            · left
              have hvK : v ∉ K := fun h ↦
                (Finset.mem_erase.mp (Finset.mem_filter.mp (hKsub h)).1).1 rfl
              refine ⟨insert v K, ?_, ?_, ?_⟩
              · intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hxK
                · exact hv
                · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hKsub hxK)).1
              · rw [Finset.card_insert_of_notMem hvK, hKcard]
                omega
              · intro x hx y hy hxy
                rcases Finset.mem_insert.mp hx with rfl | hxK <;>
                rcases Finset.mem_insert.mp hy with rfl | hyK
                · exact absurd rfl hxy
                · exact (Finset.mem_filter.mp (hKsub hyK)).2
                · rw [hfsym]
                  exact (Finset.mem_filter.mp (hKsub hxK)).2
                · exact hKf x hxK y hyK hxy
            · right
              refine ⟨K, fun x hx ↦ Finset.mem_of_mem_erase (Finset.mem_filter.mp (hKsub hx)).1,
                hKcard, hKf⟩
          · have hrec := ih s (t - 1) (by omega) hs (by omega) AF f hfsym (by
              rw [show s + (t - 1) - 2 = s + t - 3 by omega]
              exact hAF)
            rcases hrec with ⟨K, hKsub, hKcard, hKf⟩ | ⟨K, hKsub, hKcard, hKf⟩
            · left
              refine ⟨K, fun x hx ↦ Finset.mem_of_mem_erase (Finset.mem_filter.mp (hKsub hx)).1,
                hKcard, hKf⟩
            · right
              have hvK : v ∉ K := fun h ↦
                (Finset.mem_erase.mp (Finset.mem_filter.mp (hKsub h)).1).1 rfl
              refine ⟨insert v K, ?_, ?_, ?_⟩
              · intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hxK
                · exact hv
                · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hKsub hxK)).1
              · rw [Finset.card_insert_of_notMem hvK, hKcard]
                omega
              · intro x hx y hy hxy
                rcases Finset.mem_insert.mp hx with rfl | hxK <;>
                rcases Finset.mem_insert.mp hy with rfl | hyK
                · exact absurd rfl hxy
                · exact (Finset.mem_filter.mp (hKsub hyK)).2
                · rw [hfsym]
                  exact (Finset.mem_filter.mp (hKsub hxK)).2
                · exact hKf x hxK y hyK hxy
  refine ⟨c_d, hc_d_pos, ?_⟩
  have htend : Tendsto (fun N : ℕ ↦ Real.sqrt (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev1 : ∀ᶠ N : ℕ in atTop, 1 / c_d ≤ Real.sqrt (Real.log (N : ℝ)) :=
    htend.eventually_ge_atTop (1 / c_d)
  have hev2 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
  filter_upwards [hev1, hev2] with N hsqrt hN2 c
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  set m : ℕ := Nat.ceil (c_d * Real.sqrt (Real.log (N : ℝ)))
  have hm_ge : c_d * Real.sqrt (Real.log (N : ℝ)) ≤ (m : ℝ) := Nat.le_ceil _
  have h1_le_cd_sqrt : 1 ≤ c_d * Real.sqrt (Real.log (N : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt (le_of_lt hc_d_pos)
    have hcancel : c_d * (1 / c_d) = 1 := by field_simp
    linarith
  have hm_pos : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := le_trans h1_le_cd_sqrt hm_ge
    exact_mod_cast this
  have hm_le_2 : (m : ℝ) ≤ 2 * (c_d * Real.sqrt (Real.log (N : ℝ))) := by
    have hlt : (m : ℝ) < c_d * Real.sqrt (Real.log (N : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hM₀_m2_le_log : (M₀ : ℝ) * (m : ℝ) ^ 2 ≤ Real.log (N : ℝ) := by
    have hm_sq : (m : ℝ) ^ 2 ≤ 4 * c_d ^ 2 * Real.log (N : ℝ) := by
      have hsq := mul_self_le_mul_self (by positivity) hm_le_2
      calc (m : ℝ) ^ 2 = (m : ℝ) * (m : ℝ) := sq (m : ℝ)
        _ ≤ (2 * (c_d * Real.sqrt (Real.log (N : ℝ)))) *
              (2 * (c_d * Real.sqrt (Real.log (N : ℝ)))) := hsq
        _ = 4 * c_d ^ 2 * (Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ))) := by ring
        _ = 4 * c_d ^ 2 * Real.log (N : ℝ) := by rw [Real.mul_self_sqrt (le_of_lt hlog_pos)]
    have hM₀_real : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_pos
    have h4cd : (M₀ : ℝ) * (4 * c_d ^ 2) ≤ 1 := by
      have heq : (M₀ : ℝ) * (4 * c_d ^ 2) = 1 / (4 * (M₀ : ℝ)) := by
        simp only [c_d]
        field_simp
      rw [heq, div_le_one (by positivity)]
      linarith
    calc (M₀ : ℝ) * (m : ℝ) ^ 2
        ≤ (M₀ : ℝ) * (4 * c_d ^ 2 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hm_sq (by positivity)
      _ = ((M₀ : ℝ) * (4 * c_d ^ 2)) * Real.log (N : ℝ) := by ring
      _ ≤ 1 * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right h4cd (le_of_lt hlog_pos)
      _ = Real.log (N : ℝ) := one_mul _
  have hpow2_le_N : (2 : ℝ) ^ (M₀ * m ^ 2) ≤ (N : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      linarith
    have hexp_arg : ((M₀ * m ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have hcast : ((M₀ * m ^ 2 : ℕ) : ℝ) = (M₀ : ℝ) * (m : ℝ) ^ 2 := by push_cast; ring
      rw [hcast]
      calc (M₀ : ℝ) * (m : ℝ) ^ 2 * Real.log 2
          ≤ (M₀ : ℝ) * (m : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
        _ = (M₀ : ℝ) * (m : ℝ) ^ 2 := mul_one _
        _ ≤ Real.log (N : ℝ) := hM₀_m2_le_log
    calc (2 : ℝ) ^ (M₀ * m ^ 2)
        = Real.exp (((M₀ * m ^ 2 : ℕ) : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr hexp_arg
      _ = (N : ℝ) := Real.exp_log hN_pos
  set t₀ : ℕ := 2 ^ r * m
  have ht₀_pos : 1 ≤ t₀ := Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) hm_pos
  set ε : ℝ := ((2 : ℝ) ^ (r * t₀ + 2))⁻¹
  have hε_pos : 0 < ε := by positivity
  have hε_le_quarter : ε ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (r * t₀ + 2) := by
      have : 2 ^ 2 ≤ 2 ^ (r * t₀ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    rw [one_div]
    exact inv_anti₀ (by norm_num) h4
  have hε_le_one : ε ≤ 1 := by linarith
  have ht₀_lt_N : (t₀ : ℝ) < ε ^ (r * t₀ + 1) * (N : ℝ) := by
    have hexp_le : t₀ + (r * t₀ + 2) * (r * t₀ + 1) ≤ M₀ * m ^ 2 := by
      have hrt₀ : r * t₀ = A₀ * m := by
        simp only [t₀, A₀]
        ring
      have h1 : 1 ≤ A₀ * m := Nat.mul_pos hA₀_pos hm_pos
      have h2 : A₀ * m ≤ A₀ ^ 2 * m ^ 2 := by nlinarith
      have h3 : t₀ ≤ A₀ * m := by
        calc t₀ = 1 * t₀ := (one_mul _).symm
          _ ≤ r * t₀ := Nat.mul_le_mul_right t₀ hr_pos
          _ = A₀ * m := hrt₀
      rw [hrt₀]
      simp only [M₀]
      nlinarith
    have hnat_lt : t₀ * 2 ^ ((r * t₀ + 2) * (r * t₀ + 1)) < 2 ^ (M₀ * m ^ 2) := by
      calc t₀ * 2 ^ ((r * t₀ + 2) * (r * t₀ + 1))
          < 2 ^ t₀ * 2 ^ ((r * t₀ + 2) * (r * t₀ + 1)) :=
            Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.pow_pos (by norm_num))
        _ = 2 ^ (t₀ + (r * t₀ + 2) * (r * t₀ + 1)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (M₀ * m ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp_le
    have hreal_lt : (t₀ : ℝ) * (2 : ℝ) ^ ((r * t₀ + 2) * (r * t₀ + 1)) < (N : ℝ) :=
      lt_of_lt_of_le (by exact_mod_cast hnat_lt) hpow2_le_N
    have hε_pow : ε ^ (r * t₀ + 1) = ((2 : ℝ) ^ ((r * t₀ + 2) * (r * t₀ + 1)))⁻¹ := by
      simp only [ε, inv_pow, ← pow_mul]
    rw [hε_pow]
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ ((r * t₀ + 2) * (r * t₀ + 1)) := by positivity
    rw [inv_mul_eq_div, lt_div_iff₀ hpos2]
    exact hreal_lt
  -- Run r rounds maintaining pairwise disjoint V 0, ..., V (i-1) and S
  have hrounds : ∀ i ≤ r,
      ∃ (S : Finset (Fin N)) (V : ℕ → Finset (Fin N)) (χ : ℕ → ℕ → Bool),
        (∀ j < i, Disjoint (V j) S) ∧
        (∀ j k, j < i → k < i → j ≠ k → Disjoint (V j) (V k)) ∧
        (∀ j < i, 2 ^ (r - i) * m ≤ (V j).card ∧ (V j).card ≤ t₀) ∧
        (ε ^ t₀) ^ i * (N : ℝ) ≤ (S.card : ℝ) ∧
        (∀ j k l, j < k → k < l → l < i →
          ∀ x ∈ V j, ∀ y ∈ V k, ∀ z ∈ V l, c {x, y, z} = χ j k) ∧
        (∀ j k, j < k → k < i →
          ∀ x ∈ V j, ∀ y ∈ V k, ∀ z ∈ S, c {x, y, z} = χ j k) := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨Finset.univ, fun _ ↦ ∅, fun _ _ ↦ false, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj; omega
      · intro j k hj; omega
      · intro j hj; omega
      · simp
      · intro j k l _ _ hl; omega
      · intro j k _ hk; omega
    | succ i ih =>
      obtain ⟨S, V, χ, hdisjS, hdisjV, hVcard, hScard, hcol3, hcolS⟩ := ih (by omega)
      have hir : i < r := by omega
      -- Check t₀ < ε * S.card and 2 ≤ S.card
      have ht₀_lt_εS : (t₀ : ℝ) < ε * (S.card : ℝ) := by
        have hpow_le : ε ^ (r * t₀ + 1) ≤ ε * (ε ^ t₀) ^ i := by
          have hexp : 1 + t₀ * i ≤ r * t₀ + 1 := by
            have : i * t₀ ≤ r * t₀ := Nat.mul_le_mul_right t₀ (le_of_lt hir)
            linarith [mul_comm t₀ i]
          calc ε ^ (r * t₀ + 1)
              ≤ ε ^ (1 + t₀ * i) := pow_le_pow_of_le_one (le_of_lt hε_pos) hε_le_one hexp
            _ = ε ^ 1 * ε ^ (t₀ * i) := pow_add ε 1 (t₀ * i)
            _ = ε * (ε ^ t₀) ^ i := by rw [pow_one, pow_mul]
        calc (t₀ : ℝ) < ε ^ (r * t₀ + 1) * (N : ℝ) := ht₀_lt_N
          _ ≤ (ε * (ε ^ t₀) ^ i) * (N : ℝ) :=
              mul_le_mul_of_nonneg_right hpow_le (le_of_lt hN_pos)
          _ = ε * ((ε ^ t₀) ^ i * (N : ℝ)) := by ring
          _ ≤ ε * (S.card : ℝ) := mul_le_mul_of_nonneg_left hScard (le_of_lt hε_pos)
      have hS_ge2 : 2 ≤ S.card := by
        have h1 : (1 : ℝ) < (1 / 4 : ℝ) * (S.card : ℝ) := by
          have h1t : (1 : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast ht₀_pos
          have hmul : ε * (S.card : ℝ) ≤ (1 / 4 : ℝ) * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_right hε_le_quarter (Nat.cast_nonneg _)
          linarith
        have : (4 : ℝ) < (S.card : ℝ) := by linarith
        have hnat : 4 < S.card := by exact_mod_cast this
        omega
      -- Inner loop over j = 0, ..., i - 1 applying cfs_lemma1_bipartite_dense
      let B₀ : Finset (Fin N × Fin N) := (S ×ˢ S).filter (fun p ↦ p.1 < p.2)
      have hinner : ∀ k ≤ i,
          ∃ (V' : ℕ → Finset (Fin N)) (B : Finset (Fin N × Fin N)) (row : ℕ → Bool),
            B ⊆ B₀ ∧
            B₀.card ≤ (2 ^ t₀) ^ k * B.card ∧
            (∀ j < k, V' j ⊆ V j ∧ (V' j).card = ((V j).card + 1) / 2) ∧
            (∀ j < k, ∀ v ∈ V' j, ∀ p ∈ B, c {v, p.1, p.2} = row j) := by
        intro k hk
        induction k with
        | zero =>
          refine ⟨V, B₀, fun _ ↦ false, Finset.Subset.refl B₀, by simp, ?_, ?_⟩
          · intro j hj; omega
          · intro j hj; omega
        | succ k ihk =>
          obtain ⟨V', B, row, hBsub, hBcard, hV'spec, hcolB⟩ := ihk (by omega)
          have hki : k < i := by omega
          have hpart :
              ((V k ×ˢ B).filter (fun q ↦ c {q.1, q.2.1, q.2.2} = true)).card +
              ((V k ×ˢ B).filter (fun q ↦ c {q.1, q.2.1, q.2.2} = false)).card =
              (V k).card * B.card := by
            have h := Finset.card_filter_add_card_filter_not (s := V k ×ˢ B)
              (p := fun q ↦ c {q.1, q.2.1, q.2.2} = true)
            have hf : (V k ×ˢ B).filter (fun q ↦ ¬ c {q.1, q.2.1, q.2.2} = true) =
                (V k ×ˢ B).filter (fun q ↦ c {q.1, q.2.1, q.2.2} = false) := by
              ext q; simp
            rw [hf, Finset.card_product] at h
            exact h
          have hmaj : ∃ b₀ : Bool,
              (V k).card * B.card ≤
                2 * ((V k ×ˢ B).filter (fun q ↦ c {q.1, q.2.1, q.2.2} = b₀)).card := by
            by_cases hle :
                (V k).card * B.card ≤
                  2 * ((V k ×ˢ B).filter (fun q ↦ c {q.1, q.2.1, q.2.2} = true)).card
            · exact ⟨true, hle⟩
            · exact ⟨false, by omega⟩
          obtain ⟨b₀, hb₀⟩ := hmaj
          obtain ⟨A', hA'sub, B', hB'sub, hA'card, hB'card, hR'⟩ :=
            cfs_lemma1_bipartite_dense (V k) B (fun v p ↦ c {v, p.1, p.2} = b₀) hb₀
          refine ⟨fun j ↦ if j = k then A' else V' j, B',
            fun j ↦ if j = k then b₀ else row j,
            Finset.Subset.trans hB'sub hBsub, ?_, ?_, ?_⟩
          · have hVk_le : (V k).card ≤ t₀ := (hVcard k hki).2
            have h2le : 2 ^ (V k).card ≤ 2 ^ t₀ := Nat.pow_le_pow_right (by norm_num) hVk_le
            calc B₀.card
                ≤ (2 ^ t₀) ^ k * B.card := hBcard
              _ ≤ (2 ^ t₀) ^ k * (2 ^ (V k).card * B'.card) :=
                  Nat.mul_le_mul_left _ hB'card
              _ ≤ (2 ^ t₀) ^ k * (2 ^ t₀ * B'.card) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2le)
              _ = (2 ^ t₀) ^ (k + 1) * B'.card := by rw [pow_succ]; ring
          · intro j hj
            by_cases hjk : j = k
            · subst hjk; simp [hA'sub, hA'card]
            · simp only [hjk, ↓reduceIte]
              exact hV'spec j (by omega)
          · intro j hj v hv p hp
            by_cases hjk : j = k
            · subst hjk
              simp only [↓reduceIte] at hv ⊢
              exact hR' v hv p hp
            · simp only [hjk, ↓reduceIte] at hv ⊢
              exact hcolB j (by omega) v hv p (hB'sub hp)
      obtain ⟨V', B, row, hBsub, hBcard, hV'spec, hcolB⟩ := hinner i (le_refl i)
      -- Construct symmetric irreflexive graph G on S from B
      let G : Fin N → Fin N → Prop := fun x y ↦ (x, y) ∈ B ∨ (y, x) ∈ B
      have hG_irrefl : ∀ x ∈ S, ¬ G x x := by
        intro x _ hx
        have hmem : (x, x) ∈ B := by rcases hx with h | h <;> exact h
        exact lt_irrefl x (Finset.mem_filter.mp (hBsub hmem)).2
      have hG_symm : ∀ x ∈ S, ∀ y ∈ S, G x y → G y x := by
        intro x _ y _ hxy
        exact hxy.symm
      -- Show 2 * B₀.card + S.card = S.card * S.card
      have hB₀_card : 2 * B₀.card + S.card = S.card * S.card := by
        have hdisj : Disjoint B₀ (B₀.image Prod.swap) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have hlt1 : p.1 < p.2 := (Finset.mem_filter.mp hp1).2
          obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hp2
          have hlt2 : q.1 < q.2 := (Finset.mem_filter.mp hq).2
          rw [← hqp] at hlt1
          exact lt_asymm hlt1 hlt2
        have hunion : B₀ ∪ B₀.image Prod.swap = (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_union, Finset.mem_image, Prod.exists, Prod.swap_prod_mk,
            Prod.mk.injEq, Finset.mem_filter, Finset.mem_product, B₀]
          constructor
          · rintro (⟨⟨hx, hy⟩, hlt⟩ | ⟨a, b, ⟨⟨ha, hb⟩, hlt⟩, rfl, rfl⟩)
            · exact ⟨⟨hx, hy⟩, ne_of_lt hlt⟩
            · exact ⟨⟨hb, ha⟩, ne_of_gt hlt⟩
          · rintro ⟨⟨hx, hy⟩, hne⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl ⟨⟨hx, hy⟩, hlt⟩
            · exact Or.inr ⟨y, x, ⟨⟨hy, hx⟩, hgt⟩, rfl, rfl⟩
        have hdiag : (S ×ˢ S).filter (fun p ↦ ¬ p.1 ≠ p.2) = S.image (fun x ↦ (x, x)) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_product, not_not, Finset.mem_image,
            Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
          · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨⟨ha, ha⟩, rfl⟩
        have hsum := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p ↦ p.1 ≠ p.2)
        rw [← hunion, hdiag, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective B₀ Prod.swap_injective,
          Finset.card_image_of_injective S (fun _ _ h ↦ (Prod.mk.inj h).1),
          Finset.card_product] at hsum
        omega
      -- Show 2 * B.card ≤ ((S ×ˢ S).filter (fun p ↦ G p.1 p.2)).card
      have hG_edges_lb : 2 * B.card ≤ ((S ×ˢ S).filter (fun p ↦ G p.1 p.2)).card := by
        have hdisj : Disjoint B (B.image Prod.swap) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have hlt1 : p.1 < p.2 := (Finset.mem_filter.mp (hBsub hp1)).2
          obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hp2
          have hlt2 : q.1 < q.2 := (Finset.mem_filter.mp (hBsub hq)).2
          rw [← hqp] at hlt1
          exact lt_asymm hlt1 hlt2
        have hsub : B ∪ B.image Prod.swap ⊆ (S ×ˢ S).filter (fun p ↦ G p.1 p.2) := by
          intro p hp
          rw [Finset.mem_filter]
          rcases Finset.mem_union.mp hp with hpB | hpS
          · exact ⟨(Finset.mem_filter.mp (hBsub hpB)).1, Or.inl hpB⟩
          · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hpS
            have hqS := Finset.mem_product.mp (Finset.mem_filter.mp (hBsub hq)).1
            exact ⟨Finset.mem_product.mpr ⟨hqS.2, hqS.1⟩, Or.inr hq⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective B Prod.swap_injective] at hle
        omega
      have hG_edges : 2 * ε * (S.card : ℝ) ^ 2 ≤
          (((S ×ˢ S).filter (fun p ↦ G p.1 p.2)).card : ℝ) := by
        have hS2_le_4B₀ : (S.card : ℝ) ^ 2 ≤ 4 * (B₀.card : ℝ) := by
          have hnat : S.card * S.card ≤ 4 * B₀.card := by nlinarith
          have hreal : ((S.card * S.card : ℕ) : ℝ) ≤ ((4 * B₀.card : ℕ) : ℝ) := by
            exact_mod_cast hnat
          simpa [sq] using hreal
        have hB₀_le : (B₀.card : ℝ) ≤ (2 : ℝ) ^ (r * t₀) * (B.card : ℝ) := by
          have hpow : (2 ^ t₀) ^ i ≤ 2 ^ (r * t₀) := by
            rw [← pow_mul]
            exact Nat.pow_le_pow_right (by norm_num)
              (by rw [mul_comm]; exact Nat.mul_le_mul_right t₀ (le_of_lt hir))
          have hnat : B₀.card ≤ 2 ^ (r * t₀) * B.card :=
            le_trans hBcard (Nat.mul_le_mul_right B.card hpow)
          exact_mod_cast hnat
        have h2B_le : 2 * (B.card : ℝ) ≤ (((S ×ˢ S).filter (fun p ↦ G p.1 p.2)).card : ℝ) := by
          exact_mod_cast hG_edges_lb
        have h2ε : 2 * ε * (S.card : ℝ) ^ 2 ≤ 2 * (B.card : ℝ) := by
          have hε_eq : ε * (4 * (2 : ℝ) ^ (r * t₀)) = 1 := by
            simp only [ε]
            rw [pow_add]
            norm_num
            field_simp
          calc 2 * ε * (S.card : ℝ) ^ 2
              ≤ 2 * ε * (4 * ((2 : ℝ) ^ (r * t₀) * (B.card : ℝ))) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                linarith [mul_le_mul_of_nonneg_left hB₀_le (by norm_num : (0 : ℝ) ≤ 4)]
            _ = 2 * (ε * (4 * (2 : ℝ) ^ (r * t₀))) * (B.card : ℝ) := by ring
            _ = 2 * (B.card : ℝ) := by rw [hε_eq]; ring
        exact le_trans h2ε h2B_le
      obtain ⟨U, hUsub, W, hWsub, hdisjUW, hUcard, hWcard, hGUW⟩ :=
        cfs_lemma2_kst_dense S G hG_irrefl hG_symm ε hε_pos t₀ ht₀_lt_εS hG_edges
      refine ⟨W,
        fun j ↦ if j < i then V' j else if j = i then U else ∅,
        fun j k ↦ if k < i then χ j k else if k = i then row j else false,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        by_cases hji : j < i
        · simp only [hji, ↓reduceIte]
          exact Disjoint.mono (hV'spec j hji).1 hWsub (hdisjS j hji)
        · have heq : j = i := by omega
          simp only [heq, lt_irrefl, ↓reduceIte]
          exact hdisjUW
      · intro j k hj hk hjk
        by_cases hji : j < i <;> by_cases hki : k < i
        · simp only [hji, hki, ↓reduceIte]
          exact Disjoint.mono (hV'spec j hji).1 (hV'spec k hki).1 (hdisjV j k hji hki hjk)
        · have hkeq : k = i := by omega
          simp only [hji, hkeq, lt_irrefl, ↓reduceIte]
          exact Disjoint.mono (hV'spec j hji).1 hUsub (hdisjS j hji)
        · have hjeq : j = i := by omega
          simp only [hjeq, hki, lt_irrefl, ↓reduceIte]
          exact (Disjoint.mono (hV'spec k hki).1 hUsub (hdisjS k hki)).symm
        · omega
      · intro j hj
        by_cases hji : j < i
        · simp only [hji, ↓reduceIte]
          have hsub := (hV'spec j hji).1
          have hcard := (hV'spec j hji).2
          have hVjb := hVcard j hji
          have hpow : 2 ^ (r - i) = 2 * 2 ^ (r - (i + 1)) := by
            have heq : r - i = (r - (i + 1)) + 1 := by omega
            rw [heq, pow_succ']
          refine ⟨?_, le_trans (Finset.card_le_card hsub) hVjb.2⟩
          rw [hcard]
          rw [hpow, mul_assoc] at hVjb
          omega
        · have heq : j = i := by omega
          simp only [heq, lt_irrefl, ↓reduceIte, hUcard]
          refine ⟨?_, le_refl t₀⟩
          exact Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by norm_num) (by omega))
      · calc (ε ^ t₀) ^ (i + 1) * (N : ℝ)
            = ε ^ t₀ * ((ε ^ t₀) ^ i * (N : ℝ)) := by rw [pow_succ']; ring
          _ ≤ ε ^ t₀ * (S.card : ℝ) := mul_le_mul_of_nonneg_left hScard (by positivity)
          _ ≤ (W.card : ℝ) := hWcard
      · intro j k l hjk hkl hl x hx y hy z hz
        have hji : j < i := by omega
        have hki : k < i := by omega
        simp only [hji, hki, ↓reduceIte] at hx hy ⊢
        by_cases hli : l < i
        · simp only [hli, ↓reduceIte] at hz
          exact hcol3 j k l hjk hkl hli x ((hV'spec j hji).1 hx)
            y ((hV'spec k hki).1 hy) z ((hV'spec l hli).1 hz)
        · have hleq : l = i := by omega
          simp only [hleq, lt_irrefl, ↓reduceIte] at hz
          exact hcolS j k hjk hki x ((hV'spec j hji).1 hx)
            y ((hV'spec k hki).1 hy) z (hUsub hz)
      · intro j k hjk hk x hx y hy z hz
        have hji : j < i := by omega
        simp only [hji, ↓reduceIte] at hx
        by_cases hki : k < i
        · simp only [hki, ↓reduceIte] at hy ⊢
          exact hcolS j k hjk hki x ((hV'spec j hji).1 hx)
            y ((hV'spec k hki).1 hy) z (hWsub hz)
        · have hkeq : k = i := by omega
          simp only [hkeq, lt_irrefl, ↓reduceIte] at hy ⊢
          rcases hGUW y hy z hz with hmem | hmem
          · exact hcolB j hji x hx (y, z) hmem
          · have hset : ({x, y, z} : Finset (Fin N)) = {x, z, y} := by
              ext w; simp [or_comm]
            rw [hset]
            exact hcolB j hji x hx (z, y) hmem
  -- Extract final r sets V_final 0, ..., V_final (r - 1) and colors χ_final
  obtain ⟨_S, V_final, χ_final, _, hdisjV, hVcard, _, hcol3, _⟩ := hrounds r (le_refl r)
  let f : Fin r → Fin r → Bool := fun a b ↦ if a < b then χ_final a.1 b.1 else χ_final b.1 a.1
  have hfsym : ∀ a b : Fin r, f a b = f b a := by
    intro a b
    simp only [f]
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · simp [hlt, not_lt.mpr (le_of_lt hlt)]
    · simp
    · simp [hgt, not_lt.mpr (le_of_lt hgt)]
  have hchoose_le_r : (d + d - 2).choose (d - 1) ≤ (Finset.univ : Finset (Fin r)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    calc (d + d - 2).choose (d - 1)
        ≤ ∑ k ∈ Finset.range ((d + d - 2) + 1), (d + d - 2).choose k :=
          Finset.single_le_sum (f := fun k ↦ (d + d - 2).choose k)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (d + d - 2) := Nat.sum_range_choose (d + d - 2)
      _ = 2 ^ (2 * (d - 1)) := by congr 1; omega
      _ = (2 ^ 2) ^ (d - 1) := pow_mul 2 2 (d - 1)
      _ = r := by rfl
  have hram := hramsey (d + d) d d rfl (by omega) (by omega) Finset.univ f hfsym hchoose_le_r
  have hmono : ∃ (b : Bool) (K : Finset (Fin r)),
      K.card = d ∧ ∀ a ∈ K, ∀ a' ∈ K, a ≠ a' → f a a' = b := by
    rcases hram with ⟨K, _, hKcard, hKf⟩ | ⟨K, _, hKcard, hKf⟩
    · exact ⟨true, K, hKcard, hKf⟩
    · exact ⟨false, K, hKcard, hKf⟩
  obtain ⟨b, K, hKcard, hKf⟩ := hmono
  let idx : Fin d ↪o Fin r := K.orderEmbOfFin hKcard
  have htrim : ∀ i : Fin d, ∃ W ⊆ V_final (idx i).1, W.card = m := fun i ↦
    Finset.exists_subset_card_eq (by simpa using (hVcard (idx i).1 (idx i).2).1)
  choose W hWsub hWcard using htrim
  refine ⟨b, m, W, hm_ge, ?_, hWcard, ?_⟩
  · intro i j hij
    have hidx_ne : (idx i).1 ≠ (idx j).1 := fun h ↦ hij (idx.injective (Fin.ext h))
    exact Disjoint.mono (hWsub i) (hWsub j)
      (hdisjV (idx i).1 (idx j).1 (idx i).2 (idx j).2 hidx_ne)
  · intro i j k hij hjk x hx y hy z hz
    have hij' : idx i < idx j := idx.strictMono hij
    have hjk' : idx j < idx k := idx.strictMono hjk
    have hcol := hcol3 (idx i).1 (idx j).1 (idx k).1 hij' hjk' (idx k).2
      x (hWsub i hx) y (hWsub j hy) z (hWsub k hz)
    have hfval : f (idx i) (idx j) = χ_final (idx i).1 (idx j).1 := by
      simp [f, hij']
    have hfb : f (idx i) (idx j) = b :=
      hKf (idx i) (Finset.orderEmbOfFin_mem K hKcard i)
        (idx j) (Finset.orderEmbOfFin_mem K hKcard j) (ne_of_lt hij')
    rw [hcol, ← hfval, hfb]

/-- Set d = Nat.ceil (4 / α) + 3 ≥ 3 and apply graph_ramsey_and_cfs_theorem2 to obtain c_d > 0. For sufficiently large n (so m ≥ c_d * √(log n) ≥ 1), given any coloring c : Finset (Fin n) → Bool, let b, m, V be the monochromatic complete d-partite 3-graph witness and set X = Finset.univ.biUnion V, which has X.card = d * m. The cross triples {x, y, z} (one from each of 3 distinct parts V i, V j, V k with i < j < k) are disjoint subsets of X.powersetCard 3 of total cardinality d.choose 3 * m^3, and all have color b. Hence the number of triples in X.powersetCard 3 of color !b is at most (d * m).choose 3 - d.choose 3 * m^3. Since (d * m).choose 3 ≤ d^3 * m^3 / 6 and d.choose 3 / (d^3 / 6) = (1 - 1/d)(1 - 2/d) > 1 - 3/d, we obtain ((d*m).choose 3 - d.choose 3 * m^3 : ℝ) < (3 / d) * ((d*m).choose 3 : ℝ) < α * ((d*m).choose 3 : ℝ) as d > 4/α > 3/α. Thus no coloring c is α-balanced at threshold ≤ d * m, so every M in the sInf set defining balancedColoringThreshold n 3 α satisfies d * m < M. Since the sInf set is nonempty (n + 1 belongs to it vacuously), c_d * √(log n) ≤ m ≤ d * m ≤ balancedColoringThreshold n 3 α. -/
lemma cfs_t3_lower_bound (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * Real.sqrt (Real.log (n : ℝ)) ≤ (balancedColoringThreshold n 3 α : ℝ) := by
  have _ := hα1
  set d : ℕ := Nat.ceil (4 / α) + 3
  have hd3 : 3 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_gt : 3 < α * (d : ℝ) := by
    have hceil : 4 / α ≤ (Nat.ceil (4 / α) : ℝ) := Nat.le_ceil (4 / α)
    have hd_cast : (d : ℝ) = (Nat.ceil (4 / α) : ℝ) + 3 := by
      simp [d]
    have hmul : 4 ≤ α * (Nat.ceil (4 / α) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hceil (le_of_lt hα0)
      have hcancel : α * (4 / α) = 4 := by field_simp
      linarith
    nlinarith
  obtain ⟨c_d, hc_d_pos, hev_ramsey⟩ := graph_ramsey_and_cfs_theorem2 d hd3
  refine ⟨c_d, hc_d_pos, ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev1 : ∀ᶠ n : ℕ in atTop, 1 / c_d ≤ Real.sqrt (Real.log (n : ℝ)) :=
    htend.eventually_ge_atTop (1 / c_d)
  filter_upwards [hev_ramsey, hev1] with n hram hsqrt
  have hcm1 : 1 ≤ c_d * Real.sqrt (Real.log (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hsqrt (le_of_lt hc_d_pos)
    have hcancel : c_d * (1 / c_d) = 1 := by field_simp
    linarith
  let S : Set ℕ := {M | ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), M ≤ X.card →
    ∀ b : Bool, let count := ((X.powersetCard 3).filter (fun e ↦ c e = b)).card
    0 < count ∧ α * (X.card.choose 3 : ℝ) ≤ count}
  have hSne : S.Nonempty := by
    refine ⟨n + 1, fun _ ↦ false, fun X hX ↦ ?_⟩
    have hle : X.card ≤ n := by simpa using Finset.card_le_univ X
    omega
  have hM_mem : balancedColoringThreshold n 3 α ∈ S := Nat.sInf_mem hSne
  obtain ⟨c, hc⟩ := hM_mem
  obtain ⟨b, m, V, hm_ge, hdisj, hVcard, hcol⟩ := hram c
  have hm1_real : (1 : ℝ) ≤ (m : ℝ) := le_trans hcm1 hm_ge
  have hm1 : 1 ≤ m := by exact_mod_cast hm1_real
  let X : Finset (Fin n) := Finset.univ.biUnion V
  have hXcard : X.card = d * m := by
    have hpd : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d)) V :=
      fun i _ j _ hij ↦ hdisj hij
    rw [Finset.card_biUnion hpd]
    simp [hVcard]
  let Idx : Finset (Fin d × Fin d × Fin d) :=
    Finset.univ.filter (fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2)
  have hIdx_inj : ∀ t₁ ∈ Idx, ∀ t₂ ∈ Idx,
      ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin d)) = {t₂.1, t₂.2.1, t₂.2.2} → t₁ = t₂ := by
    intro ⟨i₁, j₁, k₁⟩ ht₁ ⟨i₂, j₂, k₂⟩ ht₂ heq
    simp only [Idx, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    have hmem : ∀ a : Fin d, (a = i₁ ∨ a = j₁ ∨ a = k₁) ↔ (a = i₂ ∨ a = j₂ ∨ a = k₂) := by
      intro a
      simpa [Finset.ext_iff] using congrArg (fun s ↦ a ∈ s) heq
    have hi1 : i₁ = i₂ ∨ i₁ = j₂ ∨ i₁ = k₂ := (hmem i₁).mp (Or.inl rfl)
    have hi2 : i₂ = i₁ ∨ i₂ = j₁ ∨ i₂ = k₁ := (hmem i₂).mpr (Or.inl rfl)
    have hi : i₁ = i₂ := by
      rcases hi1 with h | h | h <;> rcases hi2 with h' | h' | h' <;>
        first | exact h | exact h'.symm | (exfalso; omega)
    have hk1 : k₁ = i₂ ∨ k₁ = j₂ ∨ k₁ = k₂ := (hmem k₁).mp (Or.inr (Or.inr rfl))
    have hk2 : k₂ = i₁ ∨ k₂ = j₁ ∨ k₂ = k₁ := (hmem k₂).mpr (Or.inr (Or.inr rfl))
    have hk : k₁ = k₂ := by
      rcases hk1 with h | h | h <;> rcases hk2 with h' | h' | h' <;>
        first | exact h | exact h'.symm | (exfalso; omega)
    have hj1 : j₁ = i₂ ∨ j₁ = j₂ ∨ j₁ = k₂ := (hmem j₁).mp (Or.inr (Or.inl rfl))
    have hj : j₁ = j₂ := by
      rcases hj1 with h | h | h
      · exfalso; subst hi; omega
      · exact h
      · exfalso; subst hk; omega
    subst hi; subst hj; subst hk; rfl
  have hIdx_card : Idx.card = d.choose 3 := by
    have hpow : ((Finset.univ : Finset (Fin d)).powersetCard 3).card = d.choose 3 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← hpow]
    refine Finset.card_bij (fun t _ ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin d))) ?_ hIdx_inj ?_
    · intro ⟨i, j, k⟩ ht
      simp only [Idx, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hij : i ≠ j := ne_of_lt ht.1
      have hik : i ≠ k := ne_of_lt (lt_trans ht.1 ht.2)
      have hjk : j ≠ k := ne_of_lt ht.2
      rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
        Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_singleton]
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      let e : Fin 3 ↪o Fin d := s.orderEmbOfFin hs.2
      have h01 : e 0 < e 1 := e.strictMono (by decide)
      have h12 : e 1 < e 2 := e.strictMono (by decide)
      refine ⟨(e 0, e 1, e 2), by simp [Idx, h01, h12], ?_⟩
      have hsub : ({e 0, e 1, e 2} : Finset (Fin d)) ⊆ s := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem s hs.2 _
      have hcard3 : ({e 0, e 1, e 2} : Finset (Fin d)).card = 3 := by
        have h01' : e 0 ≠ e 1 := ne_of_lt h01
        have h02' : e 0 ≠ e 2 := ne_of_lt (lt_trans h01 h12)
        have h12' : e 1 ≠ e 2 := ne_of_lt h12
        rw [Finset.card_insert_of_notMem (by simp [h01', h02']),
          Finset.card_insert_of_notMem (by simp [h12']), Finset.card_singleton]
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hs.2, hcard3])
  let CrossPart : Fin d × Fin d × Fin d → Finset (Finset (Fin n)) := fun t ↦
    (V t.1 ×ˢ (V t.2.1 ×ˢ V t.2.2)).image (fun p ↦ ({p.1, p.2.1, p.2.2} : Finset (Fin n)))
  let Cross : Finset (Finset (Fin n)) := Idx.biUnion CrossPart
  have hCrossPart_card : ∀ t ∈ Idx, (CrossPart t).card = m ^ 3 := by
    intro ⟨i, j, k⟩ ht
    simp only [Idx, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have hij : i ≠ j := ne_of_lt ht.1
    have hik : i ≠ k := ne_of_lt (lt_trans ht.1 ht.2)
    have hjk : j ≠ k := ne_of_lt ht.2
    dsimp only [CrossPart]
    rw [Finset.card_image_of_injOn]
    · simp [Finset.card_product, hVcard, pow_succ]
      ring
    · intro ⟨x₁, y₁, z₁⟩ hp₁ ⟨x₂, y₂, z₂⟩ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
      have hmem : ∀ w : Fin n, (w = x₁ ∨ w = y₁ ∨ w = z₁) ↔ (w = x₂ ∨ w = y₂ ∨ w = z₂) := by
        intro w
        simpa [Finset.ext_iff] using congrArg (fun s ↦ w ∈ s) heq
      have hx : x₁ = x₂ := by
        rcases (hmem x₁).mp (Or.inl rfl) with h | h | h
        · exact h
        · exfalso; exact Finset.disjoint_left.mp (hdisj hij) hp₁.1 (h ▸ hp₂.2.1)
        · exfalso; exact Finset.disjoint_left.mp (hdisj hik) hp₁.1 (h ▸ hp₂.2.2)
      have hy : y₁ = y₂ := by
        rcases (hmem y₁).mp (Or.inr (Or.inl rfl)) with h | h | h
        · exfalso; exact Finset.disjoint_left.mp (hdisj hij.symm) hp₁.2.1 (h ▸ hp₂.1)
        · exact h
        · exfalso; exact Finset.disjoint_left.mp (hdisj hjk) hp₁.2.1 (h ▸ hp₂.2.2)
      have hz : z₁ = z₂ := by
        rcases (hmem z₁).mp (Or.inr (Or.inr rfl)) with h | h | h
        · exfalso; exact Finset.disjoint_left.mp (hdisj hik.symm) hp₁.2.2 (h ▸ hp₂.1)
        · exfalso; exact Finset.disjoint_left.mp (hdisj hjk.symm) hp₁.2.2 (h ▸ hp₂.2.1)
        · exact h
      subst hx; subst hy; subst hz; rfl
  have hCrossPart_disj : Set.PairwiseDisjoint (Idx : Set (Fin d × Fin d × Fin d)) CrossPart := by
    intro t₁ ht₁ t₂ ht₂ hne
    change Disjoint (CrossPart t₁) (CrossPart t₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [CrossPart, Finset.mem_image, Finset.mem_product] at he₁ he₂
    obtain ⟨⟨x₁, y₁, z₁⟩, ⟨hx₁, hy₁, hz₁⟩, rfl⟩ := he₁
    obtain ⟨⟨x₂, y₂, z₂⟩, ⟨hx₂, hy₂, hz₂⟩, heq⟩ := he₂
    have hmem : ∀ w : Fin n, (w = x₁ ∨ w = y₁ ∨ w = z₁) ↔ (w = x₂ ∨ w = y₂ ∨ w = z₂) := by
      intro w
      simpa [Finset.ext_iff] using congrArg (fun s ↦ w ∈ s) heq.symm
    have hfind : ∀ (a : Fin d) (w : Fin n), w ∈ V a →
        (w = x₂ ∨ w = y₂ ∨ w = z₂) → a ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset (Fin d)) := by
      intro a w hwa hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hw with rfl | rfl | rfl
      · by_contra h; push_neg at h
        exact Finset.disjoint_left.mp (hdisj h.1) hwa hx₂
      · by_contra h; push_neg at h
        exact Finset.disjoint_left.mp (hdisj h.2.1) hwa hy₂
      · by_contra h; push_neg at h
        exact Finset.disjoint_left.mp (hdisj h.2.2) hwa hz₂
    have hfind' : ∀ (a : Fin d) (w : Fin n), w ∈ V a →
        (w = x₁ ∨ w = y₁ ∨ w = z₁) → a ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin d)) := by
      intro a w hwa hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hw with rfl | rfl | rfl
      · by_contra h; push_neg at h
        exact Finset.disjoint_left.mp (hdisj h.1) hwa hx₁
      · by_contra h; push_neg at h
        exact Finset.disjoint_left.mp (hdisj h.2.1) hwa hy₁
      · by_contra h; push_neg at h
        exact Finset.disjoint_left.mp (hdisj h.2.2) hwa hz₁
    have hset_eq : ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin d)) = {t₂.1, t₂.2.1, t₂.2.2} := by
      apply Finset.Subset.antisymm
      · intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact hfind _ x₁ hx₁ ((hmem x₁).mp (Or.inl rfl))
        · exact hfind _ y₁ hy₁ ((hmem y₁).mp (Or.inr (Or.inl rfl)))
        · exact hfind _ z₁ hz₁ ((hmem z₁).mp (Or.inr (Or.inr rfl)))
      · intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact hfind' _ x₂ hx₂ ((hmem x₂).mpr (Or.inl rfl))
        · exact hfind' _ y₂ hy₂ ((hmem y₂).mpr (Or.inr (Or.inl rfl)))
        · exact hfind' _ z₂ hz₂ ((hmem z₂).mpr (Or.inr (Or.inr rfl)))
    exact hne (hIdx_inj t₁ ht₁ t₂ ht₂ hset_eq)
  have hCross_card : Cross.card = d.choose 3 * m ^ 3 := by
    rw [Finset.card_biUnion hCrossPart_disj]
    rw [Finset.sum_congr rfl hCrossPart_card, Finset.sum_const, smul_eq_mul, hIdx_card]
  have hCross_sub : Cross ⊆ (X.powersetCard 3).filter (fun e ↦ c e = b) := by
    intro e he
    simp only [Cross, Finset.mem_biUnion, CrossPart, Finset.mem_image, Finset.mem_product] at he
    obtain ⟨⟨i, j, k⟩, ht, ⟨x, y, z⟩, ⟨hx, hy, hz⟩, rfl⟩ := he
    simp only [Idx, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, hcol i j k ht.1 ht.2 x hx y hy z hz⟩
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
      · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hy⟩
      · exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hz⟩
    · have hxy : x ≠ y := fun h ↦
        Finset.disjoint_left.mp (hdisj (ne_of_lt ht.1)) hx (h ▸ hy)
      have hxz : x ≠ z := fun h ↦
        Finset.disjoint_left.mp (hdisj (ne_of_lt (lt_trans ht.1 ht.2))) hx (h ▸ hz)
      have hyz : y ≠ z := fun h ↦
        Finset.disjoint_left.mp (hdisj (ne_of_lt ht.2)) hy (h ▸ hz)
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  set cnt : ℕ := ((X.powersetCard 3).filter (fun e ↦ c e = !b)).card
  have hcnt_add : cnt + d.choose 3 * m ^ 3 ≤ (d * m).choose 3 := by
    have hdisj_c : Disjoint ((X.powersetCard 3).filter (fun e ↦ c e = !b)) Cross := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      have h1 : c e = !b := (Finset.mem_filter.mp he1).2
      have h2 : c e = b := (Finset.mem_filter.mp (hCross_sub he2)).2
      rw [h2] at h1
      cases b <;> simp at h1
    have hunion_sub : ((X.powersetCard 3).filter (fun e ↦ c e = !b)) ∪ Cross ⊆
        X.powersetCard 3 :=
      Finset.union_subset (Finset.filter_subset _ _)
        (Finset.Subset.trans hCross_sub (Finset.filter_subset _ _))
    have hle := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj_c, hCross_card, Finset.card_powersetCard, hXcard] at hle
    exact hle
  have hch3_real : ∀ k : ℕ, 2 ≤ k →
      (6 : ℝ) * (k.choose 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
    intro k hk
    have h1 : k.descFactorial 3 = 6 * k.choose 3 := by
      have h3 : Nat.factorial 3 = 6 := by decide
      rw [Nat.descFactorial_eq_factorial_mul_choose, h3]
    have h2 : k.descFactorial 3 = k * (k - 1) * (k - 2) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    have hnat : 6 * k.choose 3 = k * (k - 1) * (k - 2) := by omega
    have hcast : ((6 * k.choose 3 : ℕ) : ℝ) = ((k * (k - 1) * (k - 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hk] at hcast
    exact hcast
  have hdm3 : 3 ≤ d * m := by nlinarith
  have h6d : (6 : ℝ) * (d.choose 3 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) :=
    hch3_real d (by omega)
  have h6dm : (6 : ℝ) * ((d * m).choose 3 : ℝ) =
      ((d : ℝ) * (m : ℝ)) * ((d : ℝ) * (m : ℝ) - 1) * ((d : ℝ) * (m : ℝ) - 2) := by
    simpa [Nat.cast_mul] using hch3_real (d * m) (by omega)
  have hcross_gt : ((d : ℝ) - 3) * ((d * m).choose 3 : ℝ) <
      (d : ℝ) * ((d.choose 3 : ℝ) * (m : ℝ) ^ 3) := by
    have hd3_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    have hdm_real : (3 : ℝ) ≤ (d : ℝ) * (m : ℝ) := by exact_mod_cast hdm3
    have hprod_le : ((d : ℝ) * (m : ℝ) - 1) * ((d : ℝ) * (m : ℝ) - 2) ≤
        ((d : ℝ) * (m : ℝ)) ^ 2 := by nlinarith
    have hmul_le : ((d : ℝ) - 3) * ((d : ℝ) * (m : ℝ)) *
        (((d : ℝ) * (m : ℝ) - 1) * ((d : ℝ) * (m : ℝ) - 2)) ≤
        ((d : ℝ) - 3) * ((d : ℝ) * (m : ℝ)) * ((d : ℝ) * (m : ℝ)) ^ 2 := by
      apply mul_le_mul_of_nonneg_left hprod_le
      nlinarith
    have hpos_diff : (0 : ℝ) < 2 * (d : ℝ) ^ 2 * (m : ℝ) ^ 3 := by positivity
    have hid : (d : ℝ) * ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) * (m : ℝ) ^ 3) -
        ((d : ℝ) - 3) * ((d : ℝ) * (m : ℝ)) * ((d : ℝ) * (m : ℝ)) ^ 2 =
        2 * (d : ℝ) ^ 2 * (m : ℝ) ^ 3 := by ring
    have h6lhs : (6 : ℝ) * (((d : ℝ) - 3) * ((d * m).choose 3 : ℝ)) =
        ((d : ℝ) - 3) * ((d : ℝ) * (m : ℝ)) *
          (((d : ℝ) * (m : ℝ) - 1) * ((d : ℝ) * (m : ℝ) - 2)) := by
      calc (6 : ℝ) * (((d : ℝ) - 3) * ((d * m).choose 3 : ℝ))
          = ((d : ℝ) - 3) * ((6 : ℝ) * ((d * m).choose 3 : ℝ)) := by ring
        _ = ((d : ℝ) - 3) * (((d : ℝ) * (m : ℝ)) * ((d : ℝ) * (m : ℝ) - 1) *
              ((d : ℝ) * (m : ℝ) - 2)) := by rw [h6dm]
        _ = ((d : ℝ) - 3) * ((d : ℝ) * (m : ℝ)) *
              (((d : ℝ) * (m : ℝ) - 1) * ((d : ℝ) * (m : ℝ) - 2)) := by ring
    have h6rhs : (6 : ℝ) * ((d : ℝ) * ((d.choose 3 : ℝ) * (m : ℝ) ^ 3)) =
        (d : ℝ) * ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) * (m : ℝ) ^ 3) := by
      calc (6 : ℝ) * ((d : ℝ) * ((d.choose 3 : ℝ) * (m : ℝ) ^ 3))
          = (d : ℝ) * (((6 : ℝ) * (d.choose 3 : ℝ)) * (m : ℝ) ^ 3) := by ring
        _ = (d : ℝ) * ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) * (m : ℝ) ^ 3) := by rw [h6d]
    linarith
  have hcnt_lt : (cnt : ℝ) < α * ((d * m).choose 3 : ℝ) := by
    have hcnt_add_real : (cnt : ℝ) + (d.choose 3 : ℝ) * (m : ℝ) ^ 3 ≤ ((d * m).choose 3 : ℝ) := by
      exact_mod_cast hcnt_add
    have hch_pos : (0 : ℝ) < ((d * m).choose 3 : ℝ) := by
      exact_mod_cast Nat.choose_pos hdm3
    have hd_cnt : (d : ℝ) * (cnt : ℝ) < 3 * ((d * m).choose 3 : ℝ) := by nlinarith
    have h3_lt : 3 * ((d * m).choose 3 : ℝ) < (d : ℝ) * (α * ((d * m).choose 3 : ℝ)) := by
      have := mul_lt_mul_of_pos_right hd_gt hch_pos
      linarith
    have hlt_mul : (d : ℝ) * (cnt : ℝ) < (d : ℝ) * (α * ((d * m).choose 3 : ℝ)) :=
      lt_trans hd_cnt h3_lt
    exact lt_of_mul_lt_mul_left hlt_mul (le_of_lt hd_pos)
  have hdm_lt : d * m < balancedColoringThreshold n 3 α := by
    by_contra hle
    push_neg at hle
    have hbal := hc X (by rw [hXcard]; exact hle) (!b)
    have hle_cnt : α * ((d * m).choose 3 : ℝ) ≤ (cnt : ℝ) := by
      simpa [cnt, hXcard] using hbal.2
    linarith
  have hm_le_dm : m ≤ d * m := Nat.le_mul_of_pos_left m (by omega)
  have hle_M : (m : ℝ) ≤ (balancedColoringThreshold n 3 α : ℝ) := by
    exact_mod_cast le_trans hm_le_dm (le_of_lt hdm_lt)
  exact le_trans hm_ge hle_M

/-- Unfold Erdos161.Spec.TargetStmtT3 and introduce α, β ∈ (0, 1/2). Apply threshold_upper_probabilistic to α and β to get C_α, C_β > 0, and cfs_t3_lower_bound to α and β to get c_α, c_β > 0. Combining the eventual inequalities gives eventually f_α n ≤ (C_α / c_β) * f_β n and f_β n ≤ (C_β / c_α) * f_α n (with both functions nonnegative), which yields both IsBigO directions via Asymptotics.isBigO_iff and hence IsTheta. -/
theorem target_proof : Erdos161.Spec.TargetStmtT3 := by
  intro α β hα0 hα1 hβ0 hβ1
  obtain ⟨Cα, hCα, hα_ub⟩ := threshold_upper_probabilistic α hα0 hα1
  obtain ⟨Cβ, hCβ, hβ_ub⟩ := threshold_upper_probabilistic β hβ0 hβ1
  obtain ⟨cα, hcα, hα_lb⟩ := cfs_t3_lower_bound α hα0 hα1
  obtain ⟨cβ, hcβ, hβ_lb⟩ := cfs_t3_lower_bound β hβ0 hβ1
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨Cα / cβ, ?_⟩
    filter_upwards [hα_ub, hβ_lb] with n h1 h2
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hmul := mul_le_mul_of_nonneg_left h2 (div_nonneg (le_of_lt hCα) (le_of_lt hcβ))
    have hcancel : Cα / cβ * (cβ * Real.sqrt (Real.log (n : ℝ))) =
        Cα * Real.sqrt (Real.log (n : ℝ)) := by
      field_simp
    linarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨Cβ / cα, ?_⟩
    filter_upwards [hβ_ub, hα_lb] with n h1 h2
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hmul := mul_le_mul_of_nonneg_left h2 (div_nonneg (le_of_lt hCβ) (le_of_lt hcα))
    have hcancel : Cβ / cα * (cα * Real.sqrt (Real.log (n : ℝ))) =
        Cβ * Real.sqrt (Real.log (n : ℝ)) := by
      field_simp
    linarith

end Erdos161.T3
