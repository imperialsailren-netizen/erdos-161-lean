module

public import Erdos161.Spec
public import Mathlib

@[expose] public section

namespace Erdos161.UpperBound
open Erdos161.Spec Filter

/-- For α ∈ (0, 1/2), use the Chernoff/Cramér exponential tilting bound with a positive parameter λ > 0 (e.g., λ = log((1 - α) / α) / 2 or explicit KL divergence δ = (1/2) * (1 - 2α)^2 / ... or optimizing E[exp(-λ X)] = ((1 + exp(-λ))/2)^N). Sum exp(λ * (α * N - count(f, b))) ≥ 1 over f ∈ A and bound the sum over all f : ι → Bool by (1 + exp(-λ))^N * exp(λ * α * N), yielding |A| ≤ 2^N * exp(-δ * N) for δ = -log((1 + exp(-λ))/2) - λ * α > 0. -/
lemma chernoff_kl_gap (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) : ∃ δ : ℝ, 0 < δ ∧ ∀ (ι : Type) [Fintype ι] (b : Bool) (A : Finset (ι → Bool)), (∀ f ∈ A, ((Finset.univ.filter (fun x : ι => f x = b)).card : ℝ) ≤ α * (Fintype.card ι : ℝ)) → (A.card : ℝ) ≤ (2 : ℝ) ^ (Fintype.card ι) * Real.exp (-δ * (Fintype.card ι : ℝ)) := by
  have h1α : 0 < 1 - α := by linarith
  set u : ℝ := α / (1 - α)
  have hu0 : 0 < u := div_pos hα0 h1α
  have hu1 : u < 1 := (div_lt_one h1α).2 (by linarith)
  have h1u : 1 + u = 1 / (1 - α) := by
    dsimp [u]
    field_simp
    ring
  have huα_pos : 0 < u ^ α := Real.rpow_pos_of_pos hu0 α
  set ρ : ℝ := (1 + u) / (2 * u ^ α)
  have hρ_pos : 0 < ρ := by positivity
  have hlog_ρ : Real.log ρ < 0 := by
    have hlog_eq : Real.log ρ =
        α * Real.log (1 / (2 * α)) + (1 - α) * Real.log (1 / (2 * (1 - α))) := by
      have h1u_pos : 0 < 1 + u := by linarith
      have h2_pos : (0 : ℝ) < 2 := by norm_num
      dsimp [ρ]
      rw [Real.log_div h1u_pos.ne' (by positivity),
        Real.log_mul h2_pos.ne' huα_pos.ne',
        Real.log_rpow hu0, h1u,
        Real.log_div one_ne_zero h1α.ne', Real.log_one,
        Real.log_div hα0.ne' h1α.ne',
        Real.log_div one_ne_zero (by positivity), Real.log_one,
        Real.log_div one_ne_zero (by positivity), Real.log_one,
        Real.log_mul h2_pos.ne' hα0.ne',
        Real.log_mul h2_pos.ne' h1α.ne']
      ring
    have hlt1 : Real.log (1 / (2 * α)) < 1 / (2 * α) - 1 :=
      Real.log_lt_sub_one_of_pos (by positivity) (by
        intro h
        have : 2 * α = 1 := by
          have := (div_eq_iff (by positivity : (2 * α : ℝ) ≠ 0)).mp h
          linarith
        linarith)
    have hlt2 : Real.log (1 / (2 * (1 - α))) < 1 / (2 * (1 - α)) - 1 :=
      Real.log_lt_sub_one_of_pos (by positivity) (by
        intro h
        have : 2 * (1 - α) = 1 := by
          have := (div_eq_iff (by positivity : (2 * (1 - α) : ℝ) ≠ 0)).mp h
          linarith
        linarith)
    have hmul1 : α * Real.log (1 / (2 * α)) < α * (1 / (2 * α) - 1) :=
      mul_lt_mul_of_pos_left hlt1 hα0
    have hmul2 : (1 - α) * Real.log (1 / (2 * (1 - α))) < (1 - α) * (1 / (2 * (1 - α)) - 1) :=
      mul_lt_mul_of_pos_left hlt2 h1α
    have hsum : α * (1 / (2 * α) - 1) + (1 - α) * (1 / (2 * (1 - α)) - 1) = 0 := by
      field_simp
      ring
    linarith
  refine ⟨-Real.log ρ, neg_pos.mpr hlog_ρ, ?_⟩
  intro ι _ b A hA
  let : DecidableEq ι := Classical.decEq ι
  set M := Fintype.card ι
  have h1 : (A.card : ℝ) * (u ^ α) ^ M ≤ ∑ f ∈ A, u ^ (Finset.univ.filter (fun x : ι => f x = b)).card := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun f hf => ?_
    calc (u ^ α) ^ M
        = (u ^ α) ^ (M : ℝ) := (Real.rpow_natCast (u ^ α) M).symm
      _ = u ^ (α * (M : ℝ)) := (Real.rpow_mul hu0.le α (M : ℝ)).symm
      _ ≤ u ^ (((Finset.univ.filter (fun x : ι => f x = b)).card : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hu0 hu1.le (hA f hf)
      _ = u ^ (Finset.univ.filter (fun x : ι => f x = b)).card :=
          Real.rpow_natCast u _
  have h2 : ∑ f ∈ A, u ^ (Finset.univ.filter (fun x : ι => f x = b)).card ≤
      ∑ f : ι → Bool, u ^ (Finset.univ.filter (fun x : ι => f x = b)).card :=
    Finset.sum_le_univ_sum_of_nonneg fun f => pow_nonneg hu0.le _
  have h3 : ∑ f : ι → Bool, u ^ (Finset.univ.filter (fun x : ι => f x = b)).card = (1 + u) ^ M := by
    have hterm : ∀ f : ι → Bool,
        u ^ (Finset.univ.filter (fun x : ι => f x = b)).card =
        ∏ x : ι, (if f x = b then u else 1) := by
      intro f
      rw [← Finset.prod_const, Finset.prod_filter]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : ι) (c : Bool) => if c = b then u else 1)]
    have hbool : ∑ c : Bool, (if c = b then u else 1) = 1 + u := by
      cases b <;> simp [add_comm]
    simp_rw [hbool]
    simp [M]
  have h4 : (A.card : ℝ) * (u ^ α) ^ M ≤ (1 + u) ^ M := h1.trans (h2.trans_eq h3)
  have h5 : (2 : ℝ) ^ M * Real.exp (-(-Real.log ρ) * (M : ℝ)) = (1 + u) ^ M / (u ^ α) ^ M := by
    rw [neg_neg, mul_comm (Real.log ρ) (M : ℝ), Real.exp_nat_mul, Real.exp_log hρ_pos,
      ← mul_pow, ← div_pow]
    congr 1
    dsimp [ρ]
    field_simp
  rw [h5, le_div_iff₀ (pow_pos huα_pos M)]
  exact h4

/-- Use k.choose t * t! = Nat.descFactorial k t = ∏ i ∈ Finset.range t, (k - i). Since 2 * t ≤ k, for every i < t we have k / 2 ≤ k - i, so (k / 2)^t ≤ ∏ i ∈ Finset.range t, (k - i) = (k.choose t) * t!. Dividing by t! gives k^t / (2^t * t!) ≤ k.choose t. -/
lemma choose_lower_bound (t k : ℕ) (ht : 2 ≤ t) (hk : 2 * t ≤ k) : (k : ℝ) ^ t / ((2 : ℝ) ^ t * (Nat.factorial t : ℝ)) ≤ (k.choose t : ℝ) := by
  have _ := ht
  have hnat : k ^ t ≤ (2 ^ t * Nat.factorial t) * k.choose t := by
    calc k ^ t
        = ∏ _j ∈ Finset.range t, k := by simp
      _ ≤ ∏ j ∈ Finset.range t, (2 * (k - j)) := by
          refine Finset.prod_le_prod fun j hj => ?_
          rw [Finset.mem_range] at hj
          omega
      _ = (∏ _j ∈ Finset.range t, 2) * ∏ j ∈ Finset.range t, (k - j) :=
          Finset.prod_mul_distrib
      _ = 2 ^ t * k.descFactorial t := by
          rw [Finset.prod_const, Finset.card_range, ← Nat.descFactorial_eq_prod_range]
      _ = 2 ^ t * (Nat.factorial t * k.choose t) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ = (2 ^ t * Nat.factorial t) * k.choose t := by ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ t * (Nat.factorial t : ℝ) := by positivity
  rw [div_le_iff₀ hpos, mul_comm]
  exact_mod_cast hnat

/-- Since t ≥ 2, the exponent 1 / ((t : ℝ) - 1) is positive. As n → ∞, Real.log (n : ℝ) → ∞, so (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1)) → ∞ and multiplying by C > 0 still tends to ∞, hence is eventually ≥ 2 * t. -/
lemma eventually_two_t_le (t : ℕ) (ht : 2 ≤ t) (C : ℝ) (hC : 0 < C) : ∀ᶠ n : ℕ in atTop, (2 * t : ℝ) ≤ C * (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1)) := by
  have ht' : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hp : 0 < 1 / ((t : ℝ) - 1) := by
    have : (0 : ℝ) < (t : ℝ) - 1 := by linarith
    positivity
  have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1))) atTop atTop :=
    (tendsto_rpow_atTop hp).comp h1
  have h3 : Tendsto (fun n : ℕ => C * (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1))) atTop atTop :=
    h2.const_mul_atTop hC
  exact h3.eventually (eventually_ge_atTop (2 * t : ℝ))

/-- Since t ≥ 2, 1 / ((t : ℝ) - 1) ≤ 1. For large n, Real.log (n : ℝ) ≥ 1 so (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1)) ≤ Real.log (n : ℝ). Since Real.log n = o(n) (or C * Real.log n ≤ n eventually via isLittleO_log_rpow_atTop / tendsto_log_div_rpow_atTop), C * (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1)) ≤ n eventually. -/
lemma eventually_rpow_log_le (t : ℕ) (ht : 2 ≤ t) (C : ℝ) (hC : 0 < C) : ∀ᶠ n : ℕ in atTop, C * (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1)) ≤ (n : ℝ) := by
  have ht' : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hp : 1 / ((t : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hlog_ge : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  have hlittleo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).bound (inv_pos.mpr hC)
  have hbound : ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ)‖ ≤ C⁻¹ * ‖(n : ℝ) ^ (1 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually hlittleo
  filter_upwards [hlog_ge, hbound] with n h1 h2
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := by linarith
  have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [Real.rpow_one, Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg hn_nonneg] at h2
  have hClog : C * Real.log (n : ℝ) ≤ (n : ℝ) := by
    calc C * Real.log (n : ℝ)
        ≤ C * (C⁻¹ * (n : ℝ)) := mul_le_mul_of_nonneg_left h2 hC.le
      _ = (n : ℝ) := by field_simp
  have hrpow : (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1)) ≤ Real.log (n : ℝ) := by
    calc (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1))
        ≤ (Real.log (n : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hp
      _ = Real.log (n : ℝ) := Real.rpow_one _
  calc C * (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1))
      ≤ C * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hrpow hC.le
    _ ≤ (n : ℝ) := hClog

/-- For each k ∈ Finset.Icc m n, we have 2 * t ≤ m ≤ k ≤ n and n ≥ 4 (so Real.log n > 0). By choose_lower_bound, (k.choose t : ℝ) ≥ k^t / (2^t * t!). Since k ≥ m ≥ C * (Real.log n)^(1/(t-1)) and C ≥ 1, t - 1 ≥ 1, we get k^(t-1) ≥ C^(t-1) * Real.log n ≥ C * Real.log n ≥ (4 * 2^t * t! / δ) * Real.log n, hence δ * (k.choose t : ℝ) ≥ 4 * k * Real.log n. Using (n.choose k : ℝ) ≤ (n : ℝ)^k = Real.exp (k * Real.log n), each summand is bounded by 2 * Real.exp (-3 * k * Real.log n) = 2 * ((1 / (n : ℝ)^3)^k) ≤ 2 * (1 / 4 : ℝ)^k. Summing the geometric series over k ∈ Finset.Icc m n with m ≥ 2 * t ≥ 4 gives ≤ 2 * (1/4)^4 / (1 - 1/4) = 1 / 96 < 1. -/
lemma summand_and_geom_tail (t n m : ℕ) (ht : 2 ≤ t) (hn : 4 ≤ n) (hm : 2 * t ≤ m) (hmn : m ≤ n) (δ C : ℝ) (hδ : 0 < δ) (hC1 : 1 ≤ C) (hC : 4 * (2 : ℝ) ^ t * (Nat.factorial t : ℝ) / δ ≤ C) (hmC : C * (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1)) ≤ (m : ℝ)) : (∑ k ∈ Finset.Icc m n, (n.choose k : ℝ) * 2 * Real.exp (-δ * (k.choose t : ℝ))) < 1 := by
  have _ := hmn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by linarith
  have hterm : ∀ k ∈ Finset.Icc m n,
      (n.choose k : ℝ) * 2 * Real.exp (-δ * (k.choose t : ℝ)) ≤ 2 * (1 / 4 : ℝ) ^ k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h2tk : 2 * t ≤ k := by omega
    have hchoose_t : (k : ℝ) ^ t / ((2 : ℝ) ^ t * (Nat.factorial t : ℝ)) ≤ (k.choose t : ℝ) :=
      choose_lower_bound t k ht h2tk
    have hC_pos : (0 : ℝ) < C := by linarith
    have hm_le_k : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hbase : C * (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1)) ≤ (k : ℝ) := hmC.trans hm_le_k
    have hpow : (C * (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1))) ^ (t - 1) ≤ (k : ℝ) ^ (t - 1) :=
      pow_le_pow_left₀ (by positivity) hbase (t - 1)
    have hrpow_cancel : ((Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1))) ^ (t - 1) = Real.log (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le, Nat.cast_sub (by omega : 1 ≤ t),
        Nat.cast_one, one_div_mul_cancel ht1_pos.ne', Real.rpow_one]
    rw [mul_pow, hrpow_cancel] at hpow
    have hC_le_pow : C ≤ C ^ (t - 1) := le_self_pow₀ hC1 (by omega : t - 1 ≠ 0)
    have hClog_le : C * Real.log (n : ℝ) ≤ (k : ℝ) ^ (t - 1) :=
      (mul_le_mul_of_nonneg_right hC_le_pow hlog_pos.le).trans hpow
    have hD_pos : (0 : ℝ) < (2 : ℝ) ^ t * (Nat.factorial t : ℝ) := by positivity
    have h4log_le :
        4 * (2 : ℝ) ^ t * (Nat.factorial t : ℝ) / δ * Real.log (n : ℝ) ≤ (k : ℝ) ^ (t - 1) :=
      (mul_le_mul_of_nonneg_right hC hlog_pos.le).trans hClog_le
    have hk_pow : (k : ℝ) ^ (t - 1) * (k : ℝ) = (k : ℝ) ^ t := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ t)]
    have hexp_bound : 4 * (k : ℝ) * Real.log (n : ℝ) ≤ δ * (k.choose t : ℝ) := by
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : 4 * (2 : ℝ) ^ t * (Nat.factorial t : ℝ) / δ * Real.log (n : ℝ) * (k : ℝ) ≤
          (k : ℝ) ^ t := by
        rw [← hk_pow]
        exact mul_le_mul_of_nonneg_right h4log_le hk_nonneg
      have h2 : 4 * (k : ℝ) * Real.log (n : ℝ) ≤
          δ * ((k : ℝ) ^ t / ((2 : ℝ) ^ t * (Nat.factorial t : ℝ))) := by
        have h1' := mul_le_mul_of_nonneg_left h1 (div_nonneg hδ.le hD_pos.le)
        calc 4 * (k : ℝ) * Real.log (n : ℝ)
            = δ / ((2 : ℝ) ^ t * (Nat.factorial t : ℝ)) *
                (4 * (2 : ℝ) ^ t * (Nat.factorial t : ℝ) / δ * Real.log (n : ℝ) * (k : ℝ)) := by
              field_simp
          _ ≤ δ / ((2 : ℝ) ^ t * (Nat.factorial t : ℝ)) * (k : ℝ) ^ t := h1'
          _ = δ * ((k : ℝ) ^ t / ((2 : ℝ) ^ t * (Nat.factorial t : ℝ))) := by ring
      exact h2.trans (mul_le_mul_of_nonneg_left hchoose_t hδ.le)
    have hchoose_le : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
      have hnat : n.choose k ≤ n ^ k := by
        calc n.choose k
            ≤ Nat.factorial k * n.choose k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
          _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
          _ ≤ n ^ k := Nat.descFactorial_le_pow n k
      exact_mod_cast hnat
    have hexp_le : Real.exp (-δ * (k.choose t : ℝ)) ≤ ((n : ℝ) ^ (4 * k))⁻¹ := by
      have hneg : -δ * (k.choose t : ℝ) ≤ -((4 * k : ℕ) * Real.log (n : ℝ)) := by
        push_cast
        linarith
      calc Real.exp (-δ * (k.choose t : ℝ))
          ≤ Real.exp (-((4 * k : ℕ) * Real.log (n : ℝ))) := Real.exp_le_exp.mpr hneg
        _ = (Real.exp ((4 * k : ℕ) * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
        _ = ((Real.exp (Real.log (n : ℝ))) ^ (4 * k))⁻¹ := by rw [Real.exp_nat_mul]
        _ = ((n : ℝ) ^ (4 * k))⁻¹ := by rw [Real.exp_log hn_pos]
    have hstep1 : (n.choose k : ℝ) * 2 * Real.exp (-δ * (k.choose t : ℝ)) ≤
        (n : ℝ) ^ k * 2 * ((n : ℝ) ^ (4 * k))⁻¹ := by
      have h1 : (n.choose k : ℝ) * 2 ≤ (n : ℝ) ^ k * 2 :=
        mul_le_mul_of_nonneg_right hchoose_le (by norm_num)
      exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
    have hstep2 : (n : ℝ) ^ k * 2 * ((n : ℝ) ^ (4 * k))⁻¹ = 2 * (((n : ℝ) ^ 3)⁻¹) ^ k := by
      have h4k : (n : ℝ) ^ (4 * k) = (n : ℝ) ^ k * ((n : ℝ) ^ 3) ^ k := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      rw [h4k, mul_inv, inv_pow]
      have hnk : (n : ℝ) ^ k ≠ 0 := by positivity
      field_simp
    have hinv_le : ((n : ℝ) ^ 3)⁻¹ ≤ (1 / 4 : ℝ) := by
      have hn3 : (4 : ℝ) ≤ (n : ℝ) ^ 3 :=
        le_trans (by norm_num : (4 : ℝ) ≤ (4 : ℝ) ^ 3) (pow_le_pow_left₀ (by norm_num) hn4 3)
      rw [one_div]
      exact inv_anti₀ (by norm_num) hn3
    calc (n.choose k : ℝ) * 2 * Real.exp (-δ * (k.choose t : ℝ))
        ≤ (n : ℝ) ^ k * 2 * ((n : ℝ) ^ (4 * k))⁻¹ := hstep1
      _ = 2 * (((n : ℝ) ^ 3)⁻¹) ^ k := hstep2
      _ ≤ 2 * (1 / 4 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv_le k) (by norm_num)
  have hsum_le : ∑ k ∈ Finset.Icc m n, (n.choose k : ℝ) * 2 * Real.exp (-δ * (k.choose t : ℝ)) ≤
      ∑ k ∈ Finset.Ico 2 (n + 1), 2 * (1 / 4 : ℝ) ^ k := by
    refine (Finset.sum_le_sum hterm).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_Ico]
    omega
  have hgeom : ∑ k ∈ Finset.Ico 2 (n + 1), 2 * (1 / 4 : ℝ) ^ k < 1 := by
    rw [← Finset.mul_sum, Finset.sum_Ico_eq_sub (f := fun k => (1 / 4 : ℝ) ^ k) (by omega : 2 ≤ n + 1)]
    rw [geom_sum_eq (show (1 / 4 : ℝ) ≠ 1 by norm_num) (n + 1)]
    have hr2 : ∑ k ∈ Finset.range 2, (1 / 4 : ℝ) ^ k = 5 / 4 := by
      simp [Finset.sum_range_succ]
      norm_num
    rw [hr2]
    have hpow_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ (n + 1) := by positivity
    have hdenom : (1 / 4 : ℝ) - 1 = -(3 / 4) := by norm_num
    rw [hdenom]
    linarith
  exact lt_of_le_of_lt hsum_le hgeom

/-- Let E be the Finset of all t-subsets of Fin n, and consider the finite space of colorings E → Bool of size 2^E.card. For each X : Finset (Fin n) with m ≤ X.card and each b : Bool, let Bad X b be the set of colorings f : E → Bool whose b-edge count on X.powersetCard t is ≤ α * (X.card.choose t : ℝ) (in particular, failing α * C(|X|, t) ≤ count). Factoring E → Bool into (X.powersetCard t → Bool) × ((E \ X.powersetCard t) → Bool) and applying hchernoff on ι = {e // e ∈ X.powersetCard t} gives |(Bad X b)| ≤ 2^E.card * exp(-δ * (X.card.choose t)). Taking a union bound over all X with m ≤ X.card (grouping by k = X.card ∈ Finset.Icc m n, with n.choose k subsets of size k) and b ∈ {false, true} yields total bad colorings ≤ 2^E.card * (∑ k ∈ Finset.Icc m n, (n.choose k) * 2 * exp(-δ * (k.choose t))) < 2^E.card. Hence there exists a good coloring f : E → Bool; extending f to Finset (Fin n) → Bool gives a coloring where every X with m ≤ X.card and every b : Bool has count ≥ α * (X.card.choose t) > 0 (since t ≤ m ≤ X.card and α > 0). Apply Nat.sInf_le to conclude balancedColoringThreshold n t α ≤ m. -/
lemma bad_colorings_exist_good (n t m : ℕ) (ht : 2 ≤ t) (hm : 2 * t ≤ m) (hmn : m ≤ n) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) (δ : ℝ) (hδ : 0 < δ) (hchernoff : ∀ (ι : Type) [Fintype ι] (b : Bool) (A : Finset (ι → Bool)), (∀ f ∈ A, ((Finset.univ.filter (fun x : ι => f x = b)).card : ℝ) ≤ α * (Fintype.card ι : ℝ)) → (A.card : ℝ) ≤ (2 : ℝ) ^ (Fintype.card ι) * Real.exp (-δ * (Fintype.card ι : ℝ))) (hsum : (∑ k ∈ Finset.Icc m n, (n.choose k : ℝ) * 2 * Real.exp (-δ * (k.choose t : ℝ))) < 1) : balancedColoringThreshold n t α ≤ m := by
  classical
  have _ := ht
  have _ := hmn
  have _ := hα1
  have _ := hδ
  let Ω := Finset (Fin n) → Bool
  let Bad : Finset (Fin n) → Bool → Finset Ω := fun X b =>
    Finset.univ.filter (fun c : Ω =>
      (((X.powersetCard t).filter (fun e => c e = b)).card : ℝ) < α * (X.card.choose t : ℝ))
  have hbad_card : ∀ (X : Finset (Fin n)) (b : Bool),
      ((Bad X b).card : ℝ) ≤ (Fintype.card Ω : ℝ) * Real.exp (-δ * (X.card.choose t : ℝ)) := by
    intro X b
    let S : Finset (Finset (Fin n)) := X.powersetCard t
    let ι := {e : Finset (Fin n) // e ∈ S}
    let ι' := {e : Finset (Fin n) // e ∉ S}
    have hcard_ι : Fintype.card ι = X.card.choose t := by
      rw [Fintype.card_coe, Finset.card_powersetCard]
    let e_split : Ω ≃ (ι → Bool) × (ι' → Bool) :=
      { toFun := fun c => (fun x => c x.1, fun x => c x.1)
        invFun := fun p e => if h : e ∈ S then p.1 ⟨e, h⟩ else p.2 ⟨e, h⟩
        left_inv := fun c => funext fun e => by by_cases h : e ∈ S <;> simp [h]
        right_inv := fun ⟨f, g⟩ => Prod.ext
          (funext fun ⟨e, h⟩ => by simp [h])
          (funext fun ⟨e, h⟩ => by simp [h]) }
    let A : Finset (ι → Bool) := Finset.univ.filter (fun f : ι → Bool =>
      ((Finset.univ.filter (fun x : ι => f x = b)).card : ℝ) < α * (Fintype.card ι : ℝ))
    have hA_bound : (A.card : ℝ) ≤ (2 : ℝ) ^ (Fintype.card ι) * Real.exp (-δ * (Fintype.card ι : ℝ)) := by
      apply hchernoff ι b A
      intro f hf
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact le_of_lt (by convert hf)
    have hcount_eq : ∀ c : Ω,
        (Finset.univ.filter (fun x : ι => c x.1 = b)).card = (S.filter (fun e => c e = b)).card := by
      intro c
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨x.2, hx⟩
      · intro x _ y _ hxy
        exact Subtype.ext hxy
      · intro e he
        simp only [Finset.mem_filter] at he
        exact ⟨⟨e, he.1⟩, by simp [he.2], rfl⟩
    have hBad_eq : (Bad X b).card = A.card * Fintype.card (ι' → Bool) := by
      have hbij : (Bad X b).card = (A ×ˢ (Finset.univ : Finset (ι' → Bool))).card := by
        refine Finset.card_bij (fun c _ => e_split c) ?_ ?_ ?_
        · intro c hc
          simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          simp only [Finset.mem_product, Finset.mem_univ, and_true, A, Finset.mem_filter, true_and]
          change ((Finset.univ.filter (fun x : ι => c x.1 = b)).card : ℝ) < α * (Fintype.card ι : ℝ)
          rw [hcount_eq c, hcard_ι]
          exact hc
        · intro c₁ _ c₂ _ h
          exact e_split.injective h
        · intro p hp
          refine ⟨e_split.symm p, ?_, e_split.apply_symm_apply p⟩
          simp only [Finset.mem_product, Finset.mem_univ, and_true, A, Finset.mem_filter, true_and] at hp
          simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]
          have hsub : ∀ x : ι, e_split.symm p x.1 = p.1 x := fun ⟨e, he⟩ => by
            simp [e_split, he]
          rw [← hcard_ι, ← hcount_eq (e_split.symm p)]
          simpa [hsub] using hp
      rw [hbij, Finset.card_product, Finset.card_univ]
    have hcard_Ω : Fintype.card Ω = 2 ^ Fintype.card ι * Fintype.card (ι' → Bool) := by
      rw [Fintype.card_congr e_split, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]
    have hcard_Ω_real : (Fintype.card Ω : ℝ) = (2 : ℝ) ^ (Fintype.card ι) * (Fintype.card (ι' → Bool) : ℝ) := by
      exact_mod_cast hcard_Ω
    calc ((Bad X b).card : ℝ)
        = (A.card : ℝ) * (Fintype.card (ι' → Bool) : ℝ) := by exact_mod_cast hBad_eq
      _ ≤ ((2 : ℝ) ^ (Fintype.card ι) * Real.exp (-δ * (Fintype.card ι : ℝ))) *
            (Fintype.card (ι' → Bool) : ℝ) :=
          mul_le_mul_of_nonneg_right hA_bound (Nat.cast_nonneg _)
      _ = ((2 : ℝ) ^ (Fintype.card ι) * (Fintype.card (ι' → Bool) : ℝ)) *
            Real.exp (-δ * (Fintype.card ι : ℝ)) := by ring
      _ = (Fintype.card Ω : ℝ) * Real.exp (-δ * (X.card.choose t : ℝ)) := by
          rw [hcard_Ω_real, hcard_ι]
  let AllBad : Finset Ω :=
    (Finset.Icc m n).biUnion fun k =>
      ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion fun X =>
        (Finset.univ : Finset Bool).biUnion fun b => Bad X b
  have hAllBad_nat : AllBad.card ≤
      ∑ k ∈ Finset.Icc m n, ∑ X ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ b : Bool, (Bad X b).card := by
    calc AllBad.card
        ≤ ∑ k ∈ Finset.Icc m n,
            (((Finset.univ : Finset (Fin n)).powersetCard k).biUnion fun X =>
              (Finset.univ : Finset Bool).biUnion fun b => Bad X b).card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.Icc m n,
            ∑ X ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ((Finset.univ : Finset Bool).biUnion fun b => Bad X b).card :=
          Finset.sum_le_sum fun k _ => Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.Icc m n,
            ∑ X ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ∑ b : Bool, (Bad X b).card :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun X _ => Finset.card_biUnion_le
  have hAllBad_real : (AllBad.card : ℝ) ≤
      (Fintype.card Ω : ℝ) * ∑ k ∈ Finset.Icc m n, (n.choose k : ℝ) * 2 * Real.exp (-δ * (k.choose t : ℝ)) := by
    have hnat_cast : (AllBad.card : ℝ) ≤
        ∑ k ∈ Finset.Icc m n, ∑ X ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ b : Bool, ((Bad X b).card : ℝ) := by
      exact_mod_cast hAllBad_nat
    refine hnat_cast.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    calc ∑ X ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ b : Bool, ((Bad X b).card : ℝ)
        ≤ ∑ X ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∑ _b : Bool, ((Fintype.card Ω : ℝ) * Real.exp (-δ * (k.choose t : ℝ))) := by
          refine Finset.sum_le_sum fun X hX => Finset.sum_le_sum fun b _ => ?_
          rw [Finset.mem_powersetCard] at hX
          rw [← hX.2]
          exact hbad_card X b
      _ = ((Finset.univ : Finset (Fin n)).powersetCard k).card *
            (2 * ((Fintype.card Ω : ℝ) * Real.exp (-δ * (k.choose t : ℝ)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card Ω : ℝ) * ((n.choose k : ℝ) * 2 * Real.exp (-δ * (k.choose t : ℝ))) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          ring
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hAllBad_lt_real : (AllBad.card : ℝ) < (Fintype.card Ω : ℝ) := by
    calc (AllBad.card : ℝ)
        ≤ (Fintype.card Ω : ℝ) * ∑ k ∈ Finset.Icc m n, (n.choose k : ℝ) * 2 * Real.exp (-δ * (k.choose t : ℝ)) :=
          hAllBad_real
      _ < (Fintype.card Ω : ℝ) * 1 := mul_lt_mul_of_pos_left hsum hΩ_pos
      _ = (Fintype.card Ω : ℝ) := mul_one _
  have hAllBad_lt : AllBad.card < (Finset.univ : Finset Ω).card := by
    rw [Finset.card_univ]
    exact_mod_cast hAllBad_lt_real
  obtain ⟨c, _, hc_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hAllBad_lt
  refine Nat.sInf_le ?_
  refine ⟨c, ?_⟩
  intro X hX b
  have hXn : X.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ X
  have hc_not_Bad : c ∉ Bad X b := by
    intro hmem
    apply hc_not_bad
    simp only [AllBad, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard,
      Finset.mem_univ, true_and]
    exact ⟨X.card, ⟨hX, hXn⟩, X, ⟨Finset.subset_univ X, rfl⟩, b, hmem⟩
  have hge : α * (X.card.choose t : ℝ) ≤
      (((X.powersetCard t).filter (fun e => c e = b)).card : ℝ) := by
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hc_not_Bad
    exact hc_not_Bad
  have hchoose_pos : 0 < X.card.choose t := Nat.choose_pos (by omega)
  have hcount_pos : 0 < ((X.powersetCard t).filter (fun e => c e = b)).card := by
    have hpos_real : (0 : ℝ) < (((X.powersetCard t).filter (fun e => c e = b)).card : ℝ) :=
      lt_of_lt_of_le (mul_pos hα0 (Nat.cast_pos.mpr hchoose_pos)) hge
    exact Nat.cast_pos.mp hpos_real
  exact ⟨hcount_pos, hge⟩

/-- Given t ≥ 2 and α ∈ (0, 1/2), obtain δ > 0 and hchernoff from chernoff_kl_gap. Set C = 1 + 4 * 2^t * t! / δ (so 1 ≤ C and 4 * 2^t * t! / δ ≤ C) and witness C + 1 > 0. For eventually all n : ℕ in atTop, we have 4 ≤ n, Real.exp 1 ≤ n (so 1 ≤ (Real.log n)^(1/(t-1))), 2 * t ≤ C * (Real.log n)^(1/(t-1)) (by eventually_two_t_le), and (C + 1) * (Real.log n)^(1/(t-1)) ≤ n (by eventually_rpow_log_le). Setting m = Nat.ceil (C * (Real.log n)^(1/(t-1))), we obtain 2 * t ≤ m, C * (Real.log n)^(1/(t-1)) ≤ m, and m ≤ C * (Real.log n)^(1/(t-1)) + 1 ≤ (C + 1) * (Real.log n)^(1/(t-1)) ≤ n. Apply summand_and_geom_tail and bad_colorings_exist_good to get balancedColoringThreshold n t α ≤ m ≤ (C + 1) * (Real.log n)^(1/(t-1)). -/
theorem target_proof : Erdos161.Spec.TargetStmtUpperBound := by
  intro t ht α hα0 hα1
  obtain ⟨δ, hδ, hchernoff⟩ := chernoff_kl_gap α hα0 hα1
  set C : ℝ := 1 + 4 * (2 : ℝ) ^ t * (Nat.factorial t : ℝ) / δ
  have hterm_pos : 0 < 4 * (2 : ℝ) ^ t * (Nat.factorial t : ℝ) / δ := by positivity
  have hC1 : 1 ≤ C := by linarith
  have hC_pos : 0 < C := by linarith
  have hC_bound : 4 * (2 : ℝ) ^ t * (Nat.factorial t : ℝ) / δ ≤ C := by linarith
  refine ⟨C + 1, by linarith, ?_⟩
  have h4 : ∀ᶠ n : ℕ in atTop, 4 ≤ n := eventually_ge_atTop 4
  have hexp : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  have h2t : ∀ᶠ n : ℕ in atTop, (2 * t : ℝ) ≤ C * (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1)) :=
    eventually_two_t_le t ht C hC_pos
  have hrpow_le : ∀ᶠ n : ℕ in atTop, (C + 1) * (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1)) ≤ (n : ℝ) :=
    eventually_rpow_log_le t ht (C + 1) (by linarith)
  filter_upwards [h4, hexp, h2t, hrpow_le] with n hn4 hlog1 h2t_n hCn_le
  set L : ℝ := (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1))
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
    have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hL1 : 1 ≤ L := by
    dsimp [L]
    exact Real.one_le_rpow hlog1 (by positivity)
  set m : ℕ := ⌈C * L⌉₊
  have hmC : C * L ≤ (m : ℝ) := Nat.le_ceil (C * L)
  have hm_lt : (m : ℝ) < C * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm_le_CL1 : (m : ℝ) ≤ (C + 1) * L := by linarith
  have hm_le_n_real : (m : ℝ) ≤ (n : ℝ) := hm_le_CL1.trans hCn_le
  have hmn : m ≤ n := by exact_mod_cast hm_le_n_real
  have h2t_m_real : ((2 * t : ℕ) : ℝ) ≤ (m : ℝ) := by
    push_cast
    exact h2t_n.trans hmC
  have hm : 2 * t ≤ m := by exact_mod_cast h2t_m_real
  have hsum : (∑ k ∈ Finset.Icc m n, (n.choose k : ℝ) * 2 * Real.exp (-δ * (k.choose t : ℝ))) < 1 :=
    summand_and_geom_tail t n m ht hn4 hm hmn δ C hδ hC1 hC_bound hmC
  have hthresh : balancedColoringThreshold n t α ≤ m :=
    bad_colorings_exist_good n t m ht hm hmn α hα0 hα1 δ hδ hchernoff hsum
  have hthresh_real : (balancedColoringThreshold n t α : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hthresh
  exact hthresh_real.trans hm_le_CL1

end Erdos161.UpperBound
