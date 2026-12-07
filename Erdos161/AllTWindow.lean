module

public import Erdos161.Spec
public import Mathlib
public import Erdos161.T3
public import Erdos161.CFS08
public import Erdos161.UpperBound

@[expose] public section

namespace Erdos161.AllTWindow
open Filter Asymptotics Erdos161.Spec

/-- For t >= 4, every term in erdos161PowerSum t z is nonnegative for z >= 0, and the k = t - 3 term of erdos161PowerSum t 4 is C(t-3, t-3) * (4 + (t - 3))^t = (t + 1)^t > 0. By induction on t >= 4 (base t = 4: 55 * 24 = 1320 < 5000 = 8 * 5^4; step t -> t + 1: 55 * (t + 1)! = (t + 1) * 55 * t! < 8 * (t + 1)^(t + 1) <= 8 * (t + 2)^(t + 1)), we have 55 * t! < 8 * (t + 1)^t <= 8 * erdos161PowerSum t 4 <= 8 * (33 * S_t(0) + 44 * S_t(1/4) + 12 * S_t(5/4) + S_t(4)). Dividing by 16 * (...) > 0 gives 0 < erdos161UniversalGap t < 1/2. -/
lemma universal_gap_bounds (t : ℕ) (ht : 4 ≤ t) : 0 < erdos161UniversalGap t ∧ erdos161UniversalGap t < 1 / 2 := by
  have hnonneg : ∀ z : ℝ, 0 ≤ z → 0 ≤ erdos161PowerSum t z := fun z hz => by
    unfold erdos161PowerSum
    exact Finset.sum_nonneg fun k _ => by positivity
  have hpow4 : ((t : ℝ) + 1) ^ t ≤ erdos161PowerSum t 4 := by
    unfold erdos161PowerSum
    have hmem : t - 3 ∈ Finset.range (t - 2) := by
      rw [Finset.mem_range]
      omega
    have hle := Finset.single_le_sum (f := fun k => ((Nat.choose (t - 3) k : ℝ) * (4 + (k : ℝ)) ^ t))
      (fun k _ => by positivity) hmem
    have hcast : (4 : ℝ) + ((t - 3 : ℕ) : ℝ) = (t : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : 3 ≤ t)]
      push_cast
      ring
    simpa [Nat.choose_self, hcast] using hle
  have hfact : ∀ n : ℕ, 4 ≤ n → 55 * (Nat.factorial n : ℝ) < 8 * ((n : ℝ) + 1) ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      norm_num [Nat.factorial]
    | succ k hk ih =>
      have h1 : 55 * (Nat.factorial (k + 1) : ℝ) < 8 * ((k : ℝ) + 1) ^ (k + 1) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        nlinarith
      have h2 : ((k : ℝ) + 1) ^ (k + 1) ≤ ((k : ℝ) + 1 + 1) ^ (k + 1) := by
        gcongr
        linarith
      push_cast
      linarith
  have hfact_t : 55 * (Nat.factorial t : ℝ) < 8 * ((t : ℝ) + 1) ^ t := hfact t ht
  have hS0 : 0 ≤ erdos161PowerSum t 0 := hnonneg 0 (by norm_num)
  have hS1 : 0 ≤ erdos161PowerSum t (1 / 4) := hnonneg (1 / 4) (by norm_num)
  have hS2 : 0 ≤ erdos161PowerSum t (5 / 4) := hnonneg (5 / 4) (by norm_num)
  have hnum_pos : (0 : ℝ) < 55 * (Nat.factorial t : ℝ) := by
    have : (0 : ℝ) < (Nat.factorial t : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    linarith
  unfold erdos161UniversalGap
  set D : ℝ := 16 * (33 * erdos161PowerSum t 0 + 44 * erdos161PowerSum t (1 / 4) +
      12 * erdos161PowerSum t (5 / 4) + erdos161PowerSum t 4)
  have hD_ge : 16 * ((t : ℝ) + 1) ^ t ≤ D := by
    dsimp [D]
    linarith
  have hD_gt : 2 * (55 * (Nat.factorial t : ℝ)) < D := by linarith
  have hD_pos : 0 < D := by linarith
  refine ⟨div_pos hnum_pos hD_pos, ?_⟩
  rw [div_lt_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Set K := (4 / c_d)^2 + 1. For small enough c0 > 0 (depending only on r, d, c_d) and eventually all N in atTop, set M := Nat.ceil (c0 * (Real.log (N : ℝ)) ^ (1 / ((r : ℝ) + 2))), s := Nat.ceil (Real.exp (K * (M : ℝ)^2)) + max N0 1 + 1, N' := N / 2, and eps := 1 / ((2 : ℝ)^(r + 1) * (Nat.factorial r : ℝ) * (s : ℝ)^(4 * d * M)). Then 1 <= M, N0 <= s, 1 <= s, 2 * r <= N', and Real.log s >= K * M^2 gives 4 * M <= c_d * Real.sqrt (Real.log s). For large N, s <= 2 * Real.exp (K * M^2), so 4 / eps <= C_{r,d} * (2 * Real.exp (K * M^2))^(4 * d * M) <= Real.exp (C' * M^3), and raising to (4 * 2^r) * (4 * M)^(r - 1) gives <= Real.exp (C'' * M^(r + 2)) <= Real.exp ((1 / 4) * Real.log N) <= N / 2 = N' when c0 is chosen small enough. Similarly s <= N / 2 so s + N' <= N, and 4 * (4 * M) / eps <= (4 / eps)^2 <= (4 / eps)^((4 * 2^r) * (4 * M)^(r - 1)) <= N'. -/
lemma cfs11_erdos64_params (r d : ℕ) (hr : 1 ≤ r) (hd : 4 ≤ d) (c_d : ℝ) (hc_d : 0 < c_d) (N0 : ℕ) : ∃ c0 : ℝ, 0 < c0 ∧ ∀ᶠ N : ℕ in atTop, ∃ (M s N' : ℕ) (ε : ℝ), 1 ≤ M ∧ c0 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((r : ℝ) + 2)) ≤ (M : ℝ) ∧ N0 ≤ s ∧ 1 ≤ s ∧ s + N' ≤ N ∧ 2 * r ≤ N' ∧ 4 * (M : ℝ) ≤ c_d * Real.sqrt (Real.log (s : ℝ)) ∧ ε = 1 / ((2 : ℝ) ^ (r + 1) * (Nat.factorial r : ℝ) * (s : ℝ) ^ (4 * d * M)) ∧ 0 < ε ∧ ε ≤ 1 ∧ 4 * ((4 * M : ℕ) : ℝ) ≤ ε * (N' : ℝ) ∧ (4 / ε) ^ ((4 * 2 ^ r : ℕ) * (4 * M) ^ (r - 1)) ≤ (N' : ℝ) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (4 / c_d) ^ 2 + 1 := ⟨_, rfl⟩
  have hK_ge1 : 1 ≤ K := by rw [hK]; linarith [sq_nonneg (4 / c_d)]
  have hK_ge : (4 / c_d) ^ 2 ≤ K := by rw [hK]; linarith
  have hK_pos : 0 < K := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 4 * (2 : ℝ) ^ (r + 1) * (Nat.factorial r : ℝ) := ⟨_, rfl⟩
  have hfact_ge1 : (1 : ℝ) ≤ (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := one_le_pow₀ (by norm_num)
  have hA_ge4 : 4 ≤ A := by
    rw [hA]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r + 1) * (Nat.factorial r : ℝ) :=
      one_le_mul_of_one_le_of_one_le h2pow_ge1 hfact_ge1
    nlinarith only [h1]
  have hA_pos : 0 < A := by linarith
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = A + 4 * (d : ℝ) * (K + 1) := ⟨_, rfl⟩
  have hC1_pos : 0 < C1 := by rw [hC1]; positivity
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = 4 * (2 : ℝ) ^ r * (4 : ℝ) ^ (r - 1) * C1 := ⟨_, rfl⟩
  have hC2_pos : 0 < C2 := by rw [hC2]; positivity
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = 1 / (4 * (C2 + 1)) := ⟨_, rfl⟩
  have hc0_pos : 0 < c0 := by rw [hc0]; positivity
  have h2c0_eq : 2 * c0 = 1 / (2 * (C2 + 1)) := by
    rw [hc0]
    have hne : C2 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have h2c0_le1 : 2 * c0 ≤ 1 := by
    rw [h2c0_eq, div_le_one (by positivity)]
    linarith
  have hC2_c0 : C2 * (2 * c0) ^ (r + 2) ≤ 1 / 2 := by
    have hpow : (2 * c0) ^ (r + 2) ≤ (2 * c0) ^ 1 :=
      pow_le_pow_of_le_one (by positivity) h2c0_le1 (by omega)
    rw [pow_one] at hpow
    have h1 : C2 * (2 * c0) ^ (r + 2) ≤ C2 * (2 * c0) :=
      mul_le_mul_of_nonneg_left hpow (le_of_lt hC2_pos)
    have h2 : C2 * (2 * c0) ≤ 1 / 2 := by
      rw [h2c0_eq, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact le_trans h1 h2
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ((max N0 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hB_ge2 : (2 : ℝ) ≤ B := by rw [hB]; exact_mod_cast le_max_right N0 2
  have hB_geN0 : (N0 : ℝ) ≤ B := by rw [hB]; exact_mod_cast le_max_left N0 2
  have hB_pos : 0 < B := by linarith
  obtain ⟨N_min, hN_min⟩ :
      ∃ N_min : ℕ, N_min = max (max 6 (4 * r)) (Nat.ceil (Real.exp ((B / c0) ^ (r + 2)))) :=
    ⟨_, rfl⟩
  refine ⟨c0, hc0_pos, Filter.eventually_atTop.mpr ⟨N_min, fun N hN => ?_⟩⟩
  have hN6 : 6 ≤ N := by
    rw [hN_min] at hN
    exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN4r : 4 * r ≤ N := by
    rw [hN_min] at hN
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_exp : Real.exp ((B / c0) ^ (r + 2)) ≤ (N : ℝ) := by
    have h1 : Real.exp ((B / c0) ^ (r + 2)) ≤ (Nat.ceil (Real.exp ((B / c0) ^ (r + 2))) : ℝ) :=
      Nat.le_ceil _
    have h2 : Nat.ceil (Real.exp ((B / c0) ^ (r + 2))) ≤ N := by
      rw [hN_min] at hN
      exact le_trans (le_max_right _ _) hN
    exact le_trans h1 (by exact_mod_cast h2)
  have hlog_ge : (B / c0) ^ (r + 2) ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp ((B / c0) ^ (r + 2))]
    exact Real.log_le_log (Real.exp_pos _) hN_exp
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := le_trans (by positivity) hlog_ge
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = c0 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((r : ℝ) + 2)) := ⟨_, rfl⟩
  have hx_ge_B : B ≤ x := by
    have hrpow := Real.rpow_le_rpow (by positivity) hlog_ge
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((r : ℝ) + 2))
    have hsimp : ((B / c0) ^ (r + 2)) ^ ((1 : ℝ) / ((r : ℝ) + 2)) = B / c0 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hmul1 : ((r + 2 : ℕ) : ℝ) * ((1 : ℝ) / ((r : ℝ) + 2)) = 1 := by
        push_cast
        have hne : (r : ℝ) + 2 ≠ 0 := by positivity
        field_simp
      rw [hmul1, Real.rpow_one]
    rw [hsimp] at hrpow
    have hmul := mul_le_mul_of_nonneg_left hrpow (le_of_lt hc0_pos)
    rw [hx]
    have hc0_ne : c0 ≠ 0 := ne_of_gt hc0_pos
    calc B = c0 * (B / c0) := by field_simp
      _ ≤ c0 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((r : ℝ) + 2)) := hmul
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = Nat.ceil x := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = Nat.ceil (Real.exp (K * (M : ℝ) ^ 2)) := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : ℕ, N' = N / 2 := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ,
      ε = 1 / ((2 : ℝ) ^ (r + 1) * (Nat.factorial r : ℝ) * (s : ℝ) ^ (4 * d * M)) := ⟨_, rfl⟩
  have hx_le_M : x ≤ (M : ℝ) := by rw [hM]; exact Nat.le_ceil x
  have hM_ge2_real : (2 : ℝ) ≤ (M : ℝ) := le_trans hB_ge2 (le_trans hx_ge_B hx_le_M)
  have hM_ge1_real : (1 : ℝ) ≤ (M : ℝ) := by linarith
  have hM_ge1 : 1 ≤ M := by exact_mod_cast hM_ge1_real
  have hM_le_2x : (M : ℝ) ≤ 2 * x := by
    have hlt : (M : ℝ) < x + 1 := by rw [hM]; exact Nat.ceil_lt_add_one (by linarith)
    linarith
  have hKM2_ge_B : B ≤ K * (M : ℝ) ^ 2 := by
    have hM_le_M2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_ge1_real]
    have hM2_le : (M : ℝ) ^ 2 ≤ K * (M : ℝ) ^ 2 := by nlinarith only [hK_ge1, hM_ge1_real]
    linarith
  have hexp_ge_B : B ≤ Real.exp (K * (M : ℝ) ^ 2) := by
    have := Real.add_one_le_exp (K * (M : ℝ) ^ 2)
    linarith
  have hexp_le_s : Real.exp (K * (M : ℝ) ^ 2) ≤ (s : ℝ) := by rw [hs]; exact Nat.le_ceil _
  have hs_ge_B : B ≤ (s : ℝ) := le_trans hexp_ge_B hexp_le_s
  have hs_ge_N0 : N0 ≤ s := by exact_mod_cast le_trans hB_geN0 hs_ge_B
  have hs_ge2_real : (2 : ℝ) ≤ (s : ℝ) := le_trans hB_ge2 hs_ge_B
  have hs_ge1_real : (1 : ℝ) ≤ (s : ℝ) := by linarith
  have hs_ge1 : 1 ≤ s := by exact_mod_cast hs_ge1_real
  have hs_le_2exp : (s : ℝ) ≤ 2 * Real.exp (K * (M : ℝ) ^ 2) := by
    have hlt : (s : ℝ) < Real.exp (K * (M : ℝ) ^ 2) + 1 := by
      rw [hs]; exact Nat.ceil_lt_add_one (le_of_lt (Real.exp_pos _))
    linarith
  have h2r_le_N' : 2 * r ≤ N' := by rw [hN']; omega
  have hlog_s_ge : K * (M : ℝ) ^ 2 ≤ Real.log (s : ℝ) := by
    rw [← Real.log_exp (K * (M : ℝ) ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le_s
  have h4M_le_cd : 4 * (M : ℝ) ≤ c_d * Real.sqrt (Real.log (s : ℝ)) := by
    have hsq : (4 * (M : ℝ) / c_d) ^ 2 ≤ Real.log (s : ℝ) := by
      have heq : (4 * (M : ℝ) / c_d) ^ 2 = (4 / c_d) ^ 2 * (M : ℝ) ^ 2 := by ring
      rw [heq]
      have hmul : (4 / c_d) ^ 2 * (M : ℝ) ^ 2 ≤ K * (M : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hK_ge (sq_nonneg _)
      exact le_trans hmul hlog_s_ge
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at hsqrt
    have := (div_le_iff₀ hc_d).mp hsqrt
    linarith
  have hε_pos : 0 < ε := by rw [hε]; positivity
  have hε_le_1 : ε ≤ 1 := by
    rw [hε]
    have hspow : (1 : ℝ) ≤ (s : ℝ) ^ (4 * d * M) := one_le_pow₀ hs_ge1_real
    have hdenom : 1 ≤ (2 : ℝ) ^ (r + 1) * (Nat.factorial r : ℝ) * (s : ℝ) ^ (4 * d * M) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2pow_ge1 hfact_ge1) hspow
    exact div_le_one_of_le₀ hdenom (by positivity)
  have h4divε : 4 / ε = A * (s : ℝ) ^ (4 * d * M) := by
    rw [hε, hA]
    have hne : (2 : ℝ) ^ (r + 1) * (Nat.factorial r : ℝ) * (s : ℝ) ^ (4 * d * M) ≠ 0 := by
      positivity
    field_simp
  have h4divε_ge4 : 4 ≤ 4 / ε := by
    rw [le_div_iff₀ hε_pos]
    nlinarith only [hε_pos, hε_le_1]
  have hs_le_exp : (s : ℝ) ≤ Real.exp ((K + 1) * (M : ℝ) ^ 2) := by
    have h2exp : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h1 : (s : ℝ) ≤ Real.exp 1 * Real.exp (K * (M : ℝ) ^ 2) :=
      le_trans hs_le_2exp (mul_le_mul_of_nonneg_right h2exp (le_of_lt (Real.exp_pos _)))
    rw [← Real.exp_add] at h1
    have h2 : 1 + K * (M : ℝ) ^ 2 ≤ (K + 1) * (M : ℝ) ^ 2 := by nlinarith only [hM_ge1_real]
    exact le_trans h1 (Real.exp_le_exp.mpr h2)
  have h4divε_le_exp : 4 / ε ≤ Real.exp (C1 * (M : ℝ) ^ 3) := by
    have hspow : (s : ℝ) ^ (4 * d * M) ≤ Real.exp (4 * (d : ℝ) * (K + 1) * (M : ℝ) ^ 3) := by
      have h1 : (s : ℝ) ^ (4 * d * M) ≤ (Real.exp ((K + 1) * (M : ℝ) ^ 2)) ^ (4 * d * M) :=
        pow_le_pow_left₀ (by positivity) hs_le_exp _
      rw [← Real.exp_nat_mul] at h1
      have heq : ((4 * d * M : ℕ) : ℝ) * ((K + 1) * (M : ℝ) ^ 2) =
          4 * (d : ℝ) * (K + 1) * (M : ℝ) ^ 3 := by
        push_cast
        ring
      rwa [heq] at h1
    have hA_le_exp : A ≤ Real.exp (A * (M : ℝ) ^ 3) := by
      have hM3 : (1 : ℝ) ≤ (M : ℝ) ^ 3 := one_le_pow₀ hM_ge1_real
      have h1 : A ≤ A * (M : ℝ) ^ 3 := le_mul_of_one_le_right (le_of_lt hA_pos) hM3
      have h2 := Real.add_one_le_exp (A * (M : ℝ) ^ 3)
      linarith
    rw [h4divε]
    have hmul := mul_le_mul hA_le_exp hspow (by positivity) (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at hmul
    have heq : A * (M : ℝ) ^ 3 + 4 * (d : ℝ) * (K + 1) * (M : ℝ) ^ 3 = C1 * (M : ℝ) ^ 3 := by
      rw [hC1]
      ring
    rwa [heq] at hmul
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = (4 * 2 ^ r : ℕ) * (4 * M) ^ (r - 1) := ⟨_, rfl⟩
  have hE_ge2 : 2 ≤ E := by
    rw [hE]
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    have h2 : 1 ≤ (4 * M) ^ (r - 1) := Nat.one_le_pow (r - 1) (4 * M) (by omega)
    nlinarith only [h1, h2]
  have hpow_le_N' : (4 / ε) ^ E ≤ (N' : ℝ) := by
    have h1 : (4 / ε) ^ E ≤ (Real.exp (C1 * (M : ℝ) ^ 3)) ^ E :=
      pow_le_pow_left₀ (by positivity) h4divε_le_exp E
    rw [← Real.exp_nat_mul] at h1
    have hE_eq : (E : ℝ) * (C1 * (M : ℝ) ^ 3) = C2 * (M : ℝ) ^ (r + 2) := by
      rw [hE, hC2]
      push_cast
      rw [mul_pow]
      have hpowM : (M : ℝ) ^ (r - 1) * (M : ℝ) ^ 3 = (M : ℝ) ^ (r + 2) := by
        rw [← pow_add, show r - 1 + 3 = r + 2 by omega]
      calc 4 * (2 : ℝ) ^ r * ((4 : ℝ) ^ (r - 1) * (M : ℝ) ^ (r - 1)) * (C1 * (M : ℝ) ^ 3)
          = 4 * (2 : ℝ) ^ r * (4 : ℝ) ^ (r - 1) * C1 * ((M : ℝ) ^ (r - 1) * (M : ℝ) ^ 3) := by ring
        _ = 4 * (2 : ℝ) ^ r * (4 : ℝ) ^ (r - 1) * C1 * (M : ℝ) ^ (r + 2) := by rw [hpowM]
    rw [hE_eq] at h1
    have hMpow_le : C2 * (M : ℝ) ^ (r + 2) ≤ (1 / 2) * Real.log (N : ℝ) := by
      have hMpow : (M : ℝ) ^ (r + 2) ≤ (2 * x) ^ (r + 2) :=
        pow_le_pow_left₀ (by positivity) hM_le_2x _
      have h2xpow : (2 * x) ^ (r + 2) = (2 * c0) ^ (r + 2) * Real.log (N : ℝ) := by
        have hlogpow : ((Real.log (N : ℝ)) ^ ((1 : ℝ) / ((r : ℝ) + 2))) ^ (r + 2) =
            Real.log (N : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_nonneg]
          have hmul1 : (1 : ℝ) / ((r : ℝ) + 2) * ((r + 2 : ℕ) : ℝ) = 1 := by
            push_cast
            have hne : (r : ℝ) + 2 ≠ 0 := by positivity
            field_simp
          rw [hmul1, Real.rpow_one]
        rw [hx, ← mul_assoc, mul_pow, hlogpow]
      rw [h2xpow] at hMpow
      calc C2 * (M : ℝ) ^ (r + 2)
          ≤ C2 * ((2 * c0) ^ (r + 2) * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hMpow (le_of_lt hC2_pos)
        _ = (C2 * (2 * c0) ^ (r + 2)) * Real.log (N : ℝ) := by ring
        _ ≤ (1 / 2) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_right hC2_c0 hlog_nonneg
    have h2 : Real.exp (C2 * (M : ℝ) ^ (r + 2)) ≤ Real.exp ((1 / 2) * Real.log (N : ℝ)) :=
      Real.exp_le_exp.mpr hMpow_le
    have h3 : Real.exp ((1 / 2) * Real.log (N : ℝ)) ≤ (N' : ℝ) := by
      have hsq_lhs : (Real.exp ((1 / 2) * Real.log (N : ℝ))) ^ 2 = (N : ℝ) := by
        rw [← Real.exp_nat_mul]
        have heq : ((2 : ℕ) : ℝ) * ((1 / 2) * Real.log (N : ℝ)) = Real.log (N : ℝ) := by
          push_cast
          ring
        rw [heq, Real.exp_log (by positivity)]
      have hN_le_sq : N ≤ N' ^ 2 := by
        rw [hN']
        have h1' : 3 ≤ N / 2 := by omega
        have h2' : N ≤ 2 * (N / 2) + 1 := by omega
        nlinarith only [h1', h2']
      have hsq_rhs : (N : ℝ) ≤ (N' : ℝ) ^ 2 := by exact_mod_cast hN_le_sq
      have hnonneg_lhs : 0 ≤ Real.exp ((1 / 2) * Real.log (N : ℝ)) := le_of_lt (Real.exp_pos _)
      have hnonneg_rhs : 0 ≤ (N' : ℝ) := Nat.cast_nonneg N'
      nlinarith only [hsq_lhs, hsq_rhs, hnonneg_lhs, hnonneg_rhs]
    exact le_trans h1 (le_trans h2 h3)
  have hs_add_N' : s + N' ≤ N := by
    have hs_le_4divε : (s : ℝ) ≤ 4 / ε := by
      rw [h4divε]
      have h1 : (s : ℝ) ≤ (s : ℝ) ^ (4 * d * M) := by
        have hpow : (s : ℝ) ^ 1 ≤ (s : ℝ) ^ (4 * d * M) :=
          pow_le_pow_right₀ hs_ge1_real (by nlinarith only [hd, hM_ge1])
        simpa using hpow
      nlinarith only [hA_ge4, h1, hs_ge1_real]
    have h4divε_le_pow : 4 / ε ≤ (4 / ε) ^ E := by
      have hpow : (4 / ε) ^ 1 ≤ (4 / ε) ^ E := pow_le_pow_right₀ (by linarith) (by omega)
      simpa using hpow
    have hs_le_N' : s ≤ N' := by
      exact_mod_cast le_trans hs_le_4divε (le_trans h4divε_le_pow hpow_le_N')
    rw [hN'] at hs_le_N' ⊢
    omega
  have h4_4M_le : 4 * ((4 * M : ℕ) : ℝ) ≤ ε * (N' : ℝ) := by
    have h4M_le_4divε : 4 * (M : ℝ) ≤ 4 / ε := by
      rw [h4divε]
      have hM_le_2M : (M : ℝ) ≤ (2 : ℝ) ^ M := by
        exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := M))
      have h2M_le_sM : (2 : ℝ) ^ M ≤ (s : ℝ) ^ M :=
        pow_le_pow_left₀ (by norm_num) hs_ge2_real M
      have hsM_le : (s : ℝ) ^ M ≤ (s : ℝ) ^ (4 * d * M) :=
        pow_le_pow_right₀ hs_ge1_real (by nlinarith only [hd, hM_ge1])
      have hM_le_spow : (M : ℝ) ≤ (s : ℝ) ^ (4 * d * M) :=
        le_trans hM_le_2M (le_trans h2M_le_sM hsM_le)
      nlinarith only [hA_ge4, hM_le_spow, hM_ge1_real]
    have hprod_le : (4 * (M : ℝ)) * (4 / ε) ≤ (N' : ℝ) := by
      have h1 : (4 * (M : ℝ)) * (4 / ε) ≤ (4 / ε) ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right h4M_le_4divε (by positivity)
      have h2 : (4 / ε) ^ 2 ≤ (4 / ε) ^ E := pow_le_pow_right₀ (by linarith) hE_ge2
      exact le_trans h1 (le_trans h2 hpow_le_N')
    have hmul := mul_le_mul_of_nonneg_left hprod_le (le_of_lt hε_pos)
    have hlhs : ε * ((4 * (M : ℝ)) * (4 / ε)) = 4 * ((4 * M : ℕ) : ℝ) := by
      push_cast
      have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
      field_simp
    rwa [hlhs] at hmul
  refine ⟨M, s, N', ε, hM_ge1, ?_, hs_ge_N0, hs_ge1, hs_add_N', h2r_le_N',
    h4M_le_cd, hε, hε_pos, hε_le_1, h4_4M_le, ?_⟩
  · rwa [← hx]
  · rwa [← hE]

/-- Apply hcfs to the link 3-graph coloring c' : Finset (Fin s) -> Bool defined by c' f = c (f.map embL ∪ e.map embR) to obtain b, m >= 4 * M, and pairwise disjoint V_0 : Fin d -> Finset (Fin s) of size m. Trim each V_0 i to a subset V i of size 4 * M using Finset.exists_subset_card_eq and Classical.choose; pairwise disjointness and monochromaticity of cross-triples are inherited by subsets. -/
lemma cfs11_induced_link_extract (N d M s N' : ℕ) (embL : Fin s ↪ Fin N) (embR : Fin N' ↪ Fin N) (c : Finset (Fin N) → Bool) (hcfs : ∀ c' : Finset (Fin s) → Bool, ∃ (b : Bool) (m : ℕ) (V : Fin d → Finset (Fin s)), 4 * M ≤ m ∧ Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧ (∀ i : Fin d, (V i).card = m) ∧ (∀ i j k : Fin d, i < j → j < k → ∀ x ∈ V i, ∀ y ∈ V j, ∀ z ∈ V k, c' {x, y, z} = b)) (e : Finset (Fin N')) : ∃ (b : Bool) (V : Fin d → Finset (Fin s)), Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧ (∀ i : Fin d, (V i).card = 4 * M) ∧ (∀ i j k : Fin d, i < j → j < k → ∀ x ∈ V i, ∀ y ∈ V j, ∀ z ∈ V k, c (({x, y, z} : Finset (Fin s)).map embL ∪ e.map embR) = b) := by
  obtain ⟨b, m, V0, hm, hdisj, hcard, hmono⟩ :=
    hcfs (fun f ↦ c (f.map embL ∪ e.map embR))
  have hsub : ∀ i : Fin d, ∃ W ⊆ V0 i, W.card = 4 * M := fun i ↦
    Finset.exists_subset_card_eq (by rw [hcard i]; exact hm)
  choose V hVsub hVcard using hsub
  refine ⟨b, V, ?_, hVcard, ?_⟩
  · intro i j hij
    exact (hdisj hij).mono (hVsub i) (hVsub j)
  · intro i j k hij hjk x hx y hy z hz
    exact hmono i j k hij hjk x (hVsub i hx) y (hVsub j hy) z (hVsub k hz)

/-- Let E := (Finset.univ : Finset (Fin N')).powersetCard r and T := (Finset.univ : Finset Bool) ×ˢ Fintype.piFinset (fun _ : Fin d ↦ (Finset.univ : Finset (Fin s)).powersetCard (4 * M)). Every e ∈ E maps under f into T. Since 2 * r ≤ N', E is nonempty and E.card = N'.choose r satisfies (N' : ℝ)^r / (2^r * r!) ≤ E.card (via N'.descFactorial r ≥ (N' / 2)^r). Also T.card = 2 * (s.choose (4 * M))^d ≤ 2 * s^(4 * d * M). By Finset.sum_fiberwise_of_maps_to over T (or choosing e0 ∈ E maximizing the fiber size), there exists e0 ∈ E such that (b, V) := f e0 satisfies E.card ≤ T.card * (E.filter (fun e ↦ f e = (b, V))).card. Dividing by T.card > 0 gives the density bound, while hf_disj and hf_card at e0 give pairwise disjointness and part sizes. -/
lemma pigeonhole_r_graph_density (r d M s N' : ℕ) (hs : 1 ≤ s) (h2r : 2 * r ≤ N') (f : Finset (Fin N') → Bool × (Fin d → Finset (Fin s))) (hf_card : ∀ e ∈ (Finset.univ : Finset (Fin N')).powersetCard r, ∀ i : Fin d, ((f e).2 i).card = 4 * M) (hf_disj : ∀ e ∈ (Finset.univ : Finset (Fin N')).powersetCard r, Pairwise (fun i j ↦ Disjoint ((f e).2 i) ((f e).2 j))) : ∃ (b : Bool) (V : Fin d → Finset (Fin s)), Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧ (∀ i : Fin d, (V i).card = 4 * M) ∧ (1 / ((2 : ℝ) ^ (r + 1) * (Nat.factorial r : ℝ) * (s : ℝ) ^ (4 * d * M))) * (N' : ℝ) ^ r ≤ ((((Finset.univ : Finset (Fin N')).powersetCard r).filter (fun e ↦ f e = (b, V))).card : ℝ) := by
  let E : Finset (Finset (Fin N')) := (Finset.univ : Finset (Fin N')).powersetCard r
  let T : Finset (Bool × (Fin d → Finset (Fin s))) :=
    (Finset.univ : Finset Bool) ×ˢ
      Fintype.piFinset (fun _ : Fin d ↦ (Finset.univ : Finset (Fin s)).powersetCard (4 * M))
  have hE_card : E.card = N'.choose r := by
    simp [E]
  have hE_nonempty : E.Nonempty := by
    rw [← Finset.card_pos, hE_card]
    exact Nat.choose_pos (by omega)
  have hmaps : ∀ e ∈ E, f e ∈ T := by
    intro e he
    rw [Finset.mem_product]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hf_card e he i⟩
  have hT_card_le : T.card ≤ 2 * s ^ (4 * d * M) := by
    have hT_card : T.card = 2 * (s.choose (4 * M)) ^ d := by
      simp [T, Finset.card_product, Fintype.card_piFinset]
    rw [hT_card]
    have hchoose : s.choose (4 * M) ≤ s ^ (4 * M) := by
      have h1 : s.choose (4 * M) ≤ s.descFactorial (4 * M) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      exact le_trans h1 (Nat.descFactorial_le_pow s (4 * M))
    have hpow : (s.choose (4 * M)) ^ d ≤ s ^ (4 * d * M) := by
      calc (s.choose (4 * M)) ^ d
          ≤ (s ^ (4 * M)) ^ d := Nat.pow_le_pow_left hchoose d
        _ = s ^ (4 * M * d) := (pow_mul s (4 * M) d).symm
        _ = s ^ (4 * d * M) := by ring_nf
    exact Nat.mul_le_mul_left 2 hpow
  let T' : Finset (Bool × (Fin d → Finset (Fin s))) := E.image f
  have hT'_sub : T' ⊆ T := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨e, he, rfl⟩
    exact hmaps e he
  have hT'_nonempty : T'.Nonempty := hE_nonempty.image f
  obtain ⟨t, ht_mem, ht_max⟩ :=
    Finset.exists_max_image T' (fun u ↦ (E.filter (fun e ↦ f e = u)).card) hT'_nonempty
  rcases Finset.mem_image.mp ht_mem with ⟨e0, he0, hfe0⟩
  have hE_le : E.card ≤ T.card * (E.filter (fun e ↦ f e = t)).card := by
    have hsum : E.card = ∑ u ∈ T', (E.filter (fun e ↦ f e = u)).card :=
      Finset.card_eq_sum_card_fiberwise (fun e he ↦
        Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_coe.mp he)))
    have hsum_le : ∑ u ∈ T', (E.filter (fun e ↦ f e = u)).card ≤
        ∑ _u ∈ T', (E.filter (fun e ↦ f e = t)).card :=
      Finset.sum_le_sum (fun u hu ↦ ht_max u hu)
    rw [Finset.sum_const, smul_eq_mul] at hsum_le
    calc E.card
        = ∑ u ∈ T', (E.filter (fun e ↦ f e = u)).card := hsum
      _ ≤ T'.card * (E.filter (fun e ↦ f e = t)).card := hsum_le
      _ ≤ T.card * (E.filter (fun e ↦ f e = t)).card :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hT'_sub)
  have hdesc : N' ^ r ≤ 2 ^ r * N'.descFactorial r := by
    rw [Nat.descFactorial_eq_prod_range]
    calc N' ^ r
        = ∏ _i ∈ Finset.range r, N' := by simp
      _ ≤ ∏ i ∈ Finset.range r, (2 * (N' - i)) := by
          refine Finset.prod_le_prod' (fun i hi ↦ ?_)
          rw [Finset.mem_range] at hi
          omega
      _ = (∏ _i ∈ Finset.range r, 2) * ∏ i ∈ Finset.range r, (N' - i) := Finset.prod_mul_distrib
      _ = 2 ^ r * ∏ i ∈ Finset.range r, (N' - i) := by simp
  have hnat : N' ^ r ≤ (2 ^ (r + 1) * Nat.factorial r * s ^ (4 * d * M)) *
      (E.filter (fun e ↦ f e = t)).card := by
    calc N' ^ r
        ≤ 2 ^ r * N'.descFactorial r := hdesc
      _ = 2 ^ r * (Nat.factorial r * N'.choose r) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ = 2 ^ r * (Nat.factorial r * E.card) := by rw [hE_card]
      _ ≤ 2 ^ r * (Nat.factorial r * (T.card * (E.filter (fun e ↦ f e = t)).card)) := by
          gcongr
      _ ≤ 2 ^ r * (Nat.factorial r * (2 * s ^ (4 * d * M) * (E.filter (fun e ↦ f e = t)).card)) := by
          gcongr
      _ = (2 ^ (r + 1) * Nat.factorial r * s ^ (4 * d * M)) *
          (E.filter (fun e ↦ f e = t)).card := by
          rw [pow_succ]
          ring
  refine ⟨t.1, t.2, ?_, ?_, ?_⟩
  · have h1 := hf_disj e0 he0
    rwa [hfe0] at h1
  · intro i
    have h1 := hf_card e0 he0 i
    rwa [hfe0] at h1
  · have hreal : (N' : ℝ) ^ r ≤
        ((2 : ℝ) ^ (r + 1) * (Nat.factorial r : ℝ) * (s : ℝ) ^ (4 * d * M)) *
        ((E.filter (fun e ↦ f e = (t.1, t.2))).card : ℝ) := by
      have hnat' : (N' : ℝ) ^ r ≤
          ((2 : ℝ) ^ (r + 1) * (Nat.factorial r : ℝ) * (s : ℝ) ^ (4 * d * M)) *
          ((E.filter (fun e ↦ f e = t)).card : ℝ) := by
        exact_mod_cast hnat
      simpa using hnat'
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (r + 1) * (Nat.factorial r : ℝ) * (s : ℝ) ^ (4 * d * M) := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hfact_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
      positivity
    rw [one_div_mul_eq_div, div_le_iff₀ hden_pos]
    linarith

/-- Invoke Erdos161.T3.graph_ramsey_and_cfs_theorem2 d (by omega) to obtain c_d > 0 and threshold N0 (via Filter.eventually_atTop). Invoke cfs11_erdos64_params r d hr hd c_d hc_d N0 to obtain c0 > 0 and eventually (M, s, N', ε). Split Fin N using disjoint embeddings embL : Fin s ↪ Fin N (i ↦ i) and embR : Fin N' ↪ Fin N (i ↦ s + i). Use cfs11_induced_link_extract and Classical.choose to assign each r-subset e of Fin N' a pair f e = (b_e, V_e). Apply pigeonhole_r_graph_density to get (b, V_s) and dense r-graph H := ((Finset.univ : Finset (Fin N')).powersetCard r).filter (fun e ↦ f e = (b, V_s)) with ε * (N' : ℝ)^r ≤ H.card. Apply Erdos161.CFS08.erdos_1964_complete_partite r hr (4 * M) N' (by omega) ε ... H to extract pairwise disjoint B_R : Fin r → Finset (Fin N') of size 4 * M whose every transversal lies in H. Push V_s forward by embL and B_R forward by embR to obtain V and B on Fin N. -/
lemma cfs11_erdos64_extract_all_t (r d : ℕ) (hr : 1 ≤ r) (hd : 4 ≤ d) : ∃ c0 : ℝ, 0 < c0 ∧ ∀ᶠ N : ℕ in atTop, ∀ c : Finset (Fin N) → Bool, ∃ (b : Bool) (M : ℕ) (V : Fin d → Finset (Fin N)) (B : Fin r → Finset (Fin N)), 1 ≤ M ∧ c0 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((r : ℝ) + 2)) ≤ (M : ℝ) ∧ Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧ Pairwise (fun l₁ l₂ ↦ Disjoint (B l₁) (B l₂)) ∧ (∀ i : Fin d, ∀ l : Fin r, Disjoint (V i) (B l)) ∧ (∀ i : Fin d, (V i).card = 4 * M) ∧ (∀ l : Fin r, (B l).card = 4 * M) ∧ (∀ i j k : Fin d, i < j → j < k → ∀ x ∈ V i, ∀ y ∈ V j, ∀ z ∈ V k, ∀ g : Fin r → Fin N, (∀ l : Fin r, g l ∈ B l) → c ({x, y, z} ∪ Finset.image g Finset.univ) = b) := by
  obtain ⟨c_d, hc_d, hev_cfs⟩ := Erdos161.T3.graph_ramsey_and_cfs_theorem2 d (by omega)
  rw [Filter.eventually_atTop] at hev_cfs
  obtain ⟨N0, hN0⟩ := hev_cfs
  obtain ⟨c0, hc0, hev_params⟩ := cfs11_erdos64_params r d hr hd c_d hc_d N0
  refine ⟨c0, hc0, ?_⟩
  filter_upwards [hev_params] with N hparams
  intro c
  obtain ⟨M, s, N', ε, hM1, hM_lb, hs_N0, hs1, hsN'_le, h2r_le, h4M_cd, hε_eq, hε_pos, hε_le1,
    h4M_eps, hpow_le⟩ := hparams
  let embL : Fin s ↪ Fin N :=
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦ by
      ext
      simpa using congrArg Fin.val h⟩
  let embR : Fin N' ↪ Fin N :=
    ⟨fun i ↦ ⟨s + i.val, by omega⟩, fun i j h ↦ by
      ext
      have hval := congrArg Fin.val h
      dsimp at hval
      omega⟩
  have hemb_disj : ∀ (a : Fin s) (u : Fin N'), embL a ≠ embR u := by
    intro a u h
    have ha : a.val < s := a.isLt
    have hval : a.val = s + u.val := congrArg Fin.val h
    omega
  have hcfs : ∀ c' : Finset (Fin s) → Bool,
      ∃ (b : Bool) (m : ℕ) (V : Fin d → Finset (Fin s)),
        4 * M ≤ m ∧ Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧
        (∀ i : Fin d, (V i).card = m) ∧
        (∀ i j k : Fin d, i < j → j < k →
          ∀ x ∈ V i, ∀ y ∈ V j, ∀ z ∈ V k, c' {x, y, z} = b) := by
    intro c'
    obtain ⟨b, m, V, hm, hdisj, hcard, hcol⟩ := hN0 s hs_N0 c'
    have h4M_le_m : 4 * M ≤ m := by
      have hreal : ((4 * M : ℕ) : ℝ) ≤ (m : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hreal
    exact ⟨b, m, V, h4M_le_m, hdisj, hcard, hcol⟩
  have hex : ∀ e : Finset (Fin N'),
      ∃ p : Bool × (Fin d → Finset (Fin s)),
        Pairwise (fun i j ↦ Disjoint (p.2 i) (p.2 j)) ∧
        (∀ i : Fin d, (p.2 i).card = 4 * M) ∧
        (∀ i j k : Fin d, i < j → j < k →
          ∀ x ∈ p.2 i, ∀ y ∈ p.2 j, ∀ z ∈ p.2 k,
            c (({x, y, z} : Finset (Fin s)).map embL ∪ e.map embR) = p.1) := by
    intro e
    obtain ⟨b, V, hdisj, hcard, hcol⟩ :=
      cfs11_induced_link_extract N d M s N' embL embR c hcfs e
    exact ⟨(b, V), hdisj, hcard, hcol⟩
  choose f hf_disj hf_card hf_col using hex
  obtain ⟨b, Vs, hVs_disj, hVs_card, hH_dens⟩ :=
    pigeonhole_r_graph_density r d M s N' hs1 h2r_le f
      (fun e _ i ↦ hf_card e i) (fun e _ ↦ hf_disj e)
  let H : Finset (Finset (Fin N')) :=
    ((Finset.univ : Finset (Fin N')).powersetCard r).filter (fun e ↦ f e = (b, Vs))
  have hH_sub : H ⊆ (Finset.univ : Finset (Fin N')).powersetCard r := Finset.filter_subset _ _
  have hH_card : ε * (N' : ℝ) ^ r ≤ (H.card : ℝ) := by
    rw [hε_eq]
    exact hH_dens
  obtain ⟨BR, hBR_disj, hBR_card, hBR_mem⟩ :=
    Erdos161.CFS08.erdos_1964_complete_partite r hr (4 * M) N' (by omega)
      ε hε_pos hε_le1 h4M_eps hpow_le H hH_sub hH_card
  let V : Fin d → Finset (Fin N) := fun i ↦ (Vs i).map embL
  let B : Fin r → Finset (Fin N) := fun l ↦ (BR l).map embR
  refine ⟨b, M, V, B, hM1, hM_lb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y', hy', hxy⟩
    have heq : x' = y' := embL.injective hxy.symm
    subst heq
    exact Finset.disjoint_left.mp (hVs_disj hij) hx' hy'
  · intro l₁ l₂ hl
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y', hy', hxy⟩
    have heq : x' = y' := embR.injective hxy.symm
    subst heq
    exact Finset.disjoint_left.mp (hBR_disj l₁ l₂ hl) hx' hy'
  · intro i l
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_map.mp hx with ⟨x', _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y', _, hxy⟩
    exact hemb_disj x' y' hxy.symm
  · intro i
    simp [V, hVs_card i]
  · intro l
    simp [B, hBR_card l]
  · intro i j k hij hjk x hx y hy z hz g hg
    rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
    rcases Finset.mem_map.mp hz with ⟨z', hz', rfl⟩
    have hg_ex : ∀ l : Fin r, ∃ u ∈ BR l, embR u = g l := fun l ↦ Finset.mem_map.mp (hg l)
    choose g' hg'_mem hg'_eq using hg_ex
    let e : Finset (Fin N') := Finset.image g' Finset.univ
    have he_mem : e ∈ H := hBR_mem g' hg'_mem
    have hfe : f e = (b, Vs) := (Finset.mem_filter.mp he_mem).2
    have hxyz : ({embL x', embL y', embL z'} : Finset (Fin N)) =
        ({x', y', z'} : Finset (Fin s)).map embL := by
      ext w
      simp
    have hg_img : Finset.image g Finset.univ = e.map embR := by
      ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map, e]
      constructor
      · rintro ⟨l, rfl⟩
        exact ⟨g' l, ⟨l, rfl⟩, hg'_eq l⟩
      · rintro ⟨u, ⟨l, rfl⟩, rfl⟩
        exact ⟨l, (hg'_eq l).symm⟩
    rw [hxyz, hg_img]
    have hcol := hf_col e i j k hij hjk x' (by rw [hfe]; exact hx')
      y' (by rw [hfe]; exact hy') z' (by rw [hfe]; exact hz')
    simpa [hfe] using hcol

/-- Let U_B := Finset.univ.biUnion B. Since A = Finset.univ.biUnion V is disjoint from each B l and the B l are pairwise disjoint of size 4 * M, any (r + 3)-subset e ⊆ A ∪ U_B with (e ∩ A).card = 3 and ∀ l, (e ∩ B l).Nonempty must satisfy (e ∩ B l).card = 1 for every l (since ∑ l, (e ∩ B l).card = (e ∩ U_B).card = r). Thus such edges e are in bijection with (A.powersetCard 3) ×ˢ Fintype.piFinset B via (T, g) ↦ T ∪ Finset.image g Finset.univ, giving exact total count A.card.choose 3 * (4 * M)^r. For the color-b lower bound, the cross-triples T = {x, y, z} with x ∈ V i, y ∈ V j, z ∈ V k (i < j < k) form a subset of A.powersetCard 3 of cardinality d.choose 3 * (4 * M)^3, and every pair (T, g) with such T has c (T ∪ Finset.image g Finset.univ) = b. Thus E*_b(3) ≥ d.choose 3 * (4 * M)^3 * (4 * M)^r. Since A.card = d * (4 * M) and 6 * (d * (4 * M)).choose 3 ≤ (d * (4 * M))^3 while 6 * d.choose 3 = d * (d - 1) * (d - 2), dividing by A.card.choose 3 > 0 gives ((d - 1) * (d - 2) / d^2) * (4 * M)^r ≤ E*_b(3) / A.card.choose 3. -/
lemma cross_edge_count_all_t {N : ℕ} (r d M : ℕ) (hd : 4 ≤ d) (hM : 1 ≤ M) (V : Fin d → Finset (Fin N)) (B : Fin r → Finset (Fin N)) (A : Finset (Fin N)) (hA : A = Finset.univ.biUnion V) (hdisjV : Pairwise (fun i j ↦ Disjoint (V i) (V j))) (hdisjB : Pairwise (fun l₁ l₂ ↦ Disjoint (B l₁) (B l₂))) (hdisjVB : ∀ i : Fin d, ∀ l : Fin r, Disjoint (V i) (B l)) (hVcard : ∀ i : Fin d, (V i).card = 4 * M) (hBcard : ∀ l : Fin r, (B l).card = 4 * M) (c : Finset (Fin N) → Bool) (b : Bool) (hcol : ∀ i j k : Fin d, i < j → j < k → ∀ x ∈ V i, ∀ y ∈ V j, ∀ z ∈ V k, ∀ g : Fin r → Fin N, (∀ l : Fin r, g l ∈ B l) → c ({x, y, z} ∪ Finset.image g Finset.univ) = b) : (((A ∪ Finset.univ.biUnion B).powersetCard (r + 3)).filter (fun e ↦ (e ∩ A).card = 3 ∧ ∀ l : Fin r, (e ∩ B l).Nonempty)).card = A.card.choose 3 * (4 * M) ^ r ∧ (((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) * (4 * (M : ℝ)) ^ r ≤ ((((A ∪ Finset.univ.biUnion B).powersetCard (r + 3)).filter (fun e ↦ (e ∩ A).card = 3 ∧ (∀ l : Fin r, (e ∩ B l).Nonempty) ∧ c e = b)).card : ℝ) / (A.card.choose 3 : ℝ) := by
  set UB : Finset (Fin N) := Finset.univ.biUnion B
  have hdisjAB : ∀ l : Fin r, Disjoint A (B l) := fun l ↦ by
    rw [hA, Finset.disjoint_biUnion_left]
    intro i _
    exact hdisjVB i l
  have hdisjAUB : Disjoint A UB := by
    rw [Finset.disjoint_biUnion_right]
    intro l _
    exact hdisjAB l
  have hAcard : A.card = d * (4 * M) := by
    rw [hA, Finset.card_biUnion (fun i _ j _ hij ↦ hdisjV hij)]
    simp [hVcard]
  set E : Finset (Finset (Fin N)) :=
    ((A ∪ UB).powersetCard (r + 3)).filter
      (fun e ↦ (e ∩ A).card = 3 ∧ ∀ l : Fin r, (e ∩ B l).Nonempty)
  set Eb : Finset (Finset (Fin N)) :=
    ((A ∪ UB).powersetCard (r + 3)).filter
      (fun e ↦ (e ∩ A).card = 3 ∧ (∀ l : Fin r, (e ∩ B l).Nonempty) ∧ c e = b)
  set dom : Finset (Finset (Fin N) × (Fin r → Fin N)) :=
    A.powersetCard 3 ×ˢ Fintype.piFinset B
  let φ : Finset (Fin N) × (Fin r → Fin N) → Finset (Fin N) :=
    fun p ↦ p.1 ∪ Finset.image p.2 Finset.univ
  have hφ_inter_A : ∀ p ∈ dom, φ p ∩ A = p.1 := by
    rintro ⟨T, g⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hT, hg⟩
    have hTA : T ⊆ A := (Finset.mem_powersetCard.mp hT).1
    have hgB : ∀ l : Fin r, g l ∈ B l := Fintype.mem_piFinset.mp hg
    ext x
    simp only [φ, Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx | ⟨l, rfl⟩, hxA⟩
      · exact hx
      · exact False.elim (Finset.disjoint_left.mp (hdisjAB l) hxA (hgB l))
    · intro hx
      exact ⟨Or.inl hx, hTA hx⟩
  have hφ_inter_B : ∀ p ∈ dom, ∀ l : Fin r, φ p ∩ B l = {p.2 l} := by
    rintro ⟨T, g⟩ hp l
    rcases Finset.mem_product.mp hp with ⟨hT, hg⟩
    have hTA : T ⊆ A := (Finset.mem_powersetCard.mp hT).1
    have hgB : ∀ l' : Fin r, g l' ∈ B l' := Fintype.mem_piFinset.mp hg
    ext x
    simp only [φ, Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hx | ⟨l', rfl⟩, hxB⟩
      · exact False.elim (Finset.disjoint_left.mp (hdisjAB l) (hTA hx) hxB)
      · have hl : l' = l := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisjB hne) (hgB l') hxB
        rw [hl]
    · rintro rfl
      exact ⟨Or.inr ⟨l, rfl⟩, hgB l⟩
  have hφ_mem : ∀ p ∈ dom, φ p ∈ E := by
    rintro ⟨T, g⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hT, hg⟩
    rcases Finset.mem_powersetCard.mp hT with ⟨hTA, hTcard⟩
    have hgB : ∀ l : Fin r, g l ∈ B l := Fintype.mem_piFinset.mp hg
    have hg_inj : Function.Injective g := by
      intro l₁ l₂ hEq
      by_contra hne
      exact Finset.disjoint_left.mp (hdisjB hne) (hgB l₁) (hEq ▸ hgB l₂)
    have hG_sub : Finset.image g Finset.univ ⊆ UB := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hgB l⟩
    have hTG_disj : Disjoint T (Finset.image g Finset.univ) :=
      hdisjAUB.mono hTA hG_sub
    have hcard : (φ (T, g)).card = r + 3 := by
      change (T ∪ Finset.image g Finset.univ).card = r + 3
      rw [Finset.card_union_of_disjoint hTG_disj, hTcard,
        Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
      omega
    have hsub : φ (T, g) ⊆ A ∪ UB :=
      Finset.union_subset (hTA.trans Finset.subset_union_left)
        (hG_sub.trans Finset.subset_union_right)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, ?_, ?_⟩
    · rw [hφ_inter_A (T, g) hp, hTcard]
    · intro l
      rw [hφ_inter_B (T, g) hp l]
      exact Finset.singleton_nonempty (g l)
  have hφ_inj : Set.InjOn φ (dom : Set (Finset (Fin N) × (Fin r → Fin N))) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h1 : p₁.1 = p₂.1 := by
      rw [← hφ_inter_A p₁ hp₁, hEq, hφ_inter_A p₂ hp₂]
    have h2 : p₁.2 = p₂.2 := by
      funext l
      have hsing : ({p₁.2 l} : Finset (Fin N)) = {p₂.2 l} := by
        rw [← hφ_inter_B p₁ hp₁ l, hEq, hφ_inter_B p₂ hp₂ l]
      exact Finset.singleton_injective hsing
    exact Prod.ext h1 h2
  have hφ_surj : ∀ e ∈ E, ∃ p ∈ dom, φ p = e := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heP, heA, heB⟩
    rcases Finset.mem_powersetCard.mp heP with ⟨heSub, heCard⟩
    have he_split : e = (e ∩ A) ∪ (e ∩ UB) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hx
        rcases Finset.mem_union.mp (heSub hx) with hxA | hxUB
        · exact Or.inl ⟨hx, hxA⟩
        · exact Or.inr ⟨hx, hxUB⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have heUB_card : (e ∩ UB).card = r := by
      have hdisj : Disjoint (e ∩ A) (e ∩ UB) :=
        hdisjAUB.mono Finset.inter_subset_right Finset.inter_subset_right
      have hsum : (e ∩ A).card + (e ∩ UB).card = e.card := by
        rw [← Finset.card_union_of_disjoint hdisj, ← he_split]
      omega
    have heUB_biUnion : e ∩ UB = Finset.univ.biUnion (fun l : Fin r ↦ e ∩ B l) := by
      ext x
      simp only [UB, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, l, hxB⟩
        exact ⟨l, hx, hxB⟩
      · rintro ⟨l, hx, hxB⟩
        exact ⟨hx, l, hxB⟩
    have hsum_B : ∑ l : Fin r, (e ∩ B l).card = r := by
      calc
        ∑ l : Fin r, (e ∩ B l).card
            = (Finset.univ.biUnion (fun l : Fin r ↦ e ∩ B l)).card := by
                symm
                refine Finset.card_biUnion fun l₁ _ l₂ _ hne ↦ ?_
                exact (hdisjB hne).mono Finset.inter_subset_right Finset.inter_subset_right
        _ = (e ∩ UB).card := by rw [← heUB_biUnion]
        _ = r := heUB_card
    have hcard_one : ∀ l : Fin r, (e ∩ B l).card = 1 := by
      have hle : ∀ l ∈ (Finset.univ : Finset (Fin r)), 1 ≤ (e ∩ B l).card :=
        fun l _ ↦ Finset.Nonempty.card_pos (heB l)
      have hsum_eq : ∑ l ∈ (Finset.univ : Finset (Fin r)), 1 =
          ∑ l ∈ (Finset.univ : Finset (Fin r)), (e ∩ B l).card := by
        simp [hsum_B]
      intro l
      exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq l (Finset.mem_univ l)).symm
    have hg_ex : ∀ l : Fin r, ∃ x : Fin N, e ∩ B l = {x} :=
      fun l ↦ Finset.card_eq_one.mp (hcard_one l)
    choose g hg using hg_ex
    have hgB : ∀ l : Fin r, g l ∈ B l := fun l ↦ by
      have hmem : g l ∈ e ∩ B l := by rw [hg l]; exact Finset.mem_singleton_self _
      exact (Finset.mem_inter.mp hmem).2
    have hge : ∀ l : Fin r, g l ∈ e := fun l ↦ by
      have hmem : g l ∈ e ∩ B l := by rw [hg l]; exact Finset.mem_singleton_self _
      exact (Finset.mem_inter.mp hmem).1
    refine ⟨(e ∩ A, g), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.inter_subset_right, heA⟩, Fintype.mem_piFinset.mpr hgB⟩, ?_⟩
    ext x
    simp only [φ, Finset.mem_union, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hx, _⟩ | ⟨l, rfl⟩)
      · exact hx
      · exact hge l
    · intro hx
      rcases Finset.mem_union.mp (heSub hx) with hxA | hxUB
      · exact Or.inl ⟨hx, hxA⟩
      · rcases Finset.mem_biUnion.mp hxUB with ⟨l, _, hxB⟩
        have hmem : x ∈ ({g l} : Finset (Fin N)) := by
          rw [← hg l]
          exact Finset.mem_inter.mpr ⟨hx, hxB⟩
        exact Or.inr ⟨l, (Finset.mem_singleton.mp hmem).symm⟩
  have hE_card : E.card = A.card.choose 3 * (4 * M) ^ r := by
    have hbij : dom.card = E.card :=
      Finset.card_bij (fun p _ ↦ φ p) hφ_mem (fun p₁ hp₁ p₂ hp₂ hEq ↦ hφ_inj hp₁ hp₂ hEq)
        (fun e he ↦ by rcases hφ_surj e he with ⟨p, hp, hpe⟩; exact ⟨p, hp, hpe⟩)
    rw [← hbij, Finset.card_product, Finset.card_powersetCard, Fintype.card_piFinset]
    simp [hBcard]
  refine ⟨hE_card, ?_⟩
  set D3 : Finset (Finset (Fin d)) := (Finset.univ : Finset (Fin d)).powersetCard 3
  let ord3 : (s : {s // s ∈ D3}) → Fin 3 ↪o Fin d :=
    fun s ↦ s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2
  set Sig : Finset (Σ s : {s // s ∈ D3}, Fin N × Fin N × Fin N) :=
    D3.attach.sigma (fun s ↦ V (ord3 s 0) ×ˢ (V (ord3 s 1) ×ˢ V (ord3 s 2)))
  let ψ : (Σ s : {s // s ∈ D3}, Fin N × Fin N × Fin N) → Finset (Fin N) :=
    fun ⟨_, x, y, z⟩ ↦ {x, y, z}
  have hψ_mem : ∀ q ∈ Sig, ψ q ∈ A.powersetCard 3 := by
    rintro ⟨s, x, y, z⟩ hq
    rcases Finset.mem_sigma.mp hq with ⟨_, hxyz⟩
    rcases Finset.mem_product.mp hxyz with ⟨hx, hyz⟩
    rcases Finset.mem_product.mp hyz with ⟨hy, hz⟩
    have h01 : ord3 s 0 ≠ ord3 s 1 := ne_of_lt ((ord3 s).strictMono (by decide))
    have h02 : ord3 s 0 ≠ ord3 s 2 := ne_of_lt ((ord3 s).strictMono (by decide))
    have h12 : ord3 s 1 ≠ ord3 s 2 := ne_of_lt ((ord3 s).strictMono (by decide))
    have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp (hdisjV h01) hx (h ▸ hy)
    have hxz : x ≠ z := fun h ↦ Finset.disjoint_left.mp (hdisjV h02) hx (h ▸ hz)
    have hyz_ne : y ≠ z := fun h ↦ Finset.disjoint_left.mp (hdisjV h12) hy (h ▸ hz)
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro w hw
      rw [hA, Finset.mem_biUnion]
      simp only [ψ, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨ord3 s 0, Finset.mem_univ _, hx⟩
      · exact ⟨ord3 s 1, Finset.mem_univ _, hy⟩
      · exact ⟨ord3 s 2, Finset.mem_univ _, hz⟩
    · simp only [ψ]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hyz_ne]
      · simp [hxy, hxz]
  have hψ_inj : Set.InjOn ψ (Sig : Set (Σ s : {s // s ∈ D3}, Fin N × Fin N × Fin N)) := by
    rintro ⟨s₁, x₁, y₁, z₁⟩ hq₁ ⟨s₂, x₂, y₂, z₂⟩ hq₂ hEq
    rcases Finset.mem_sigma.mp hq₁ with ⟨_, hxyz₁⟩
    rcases Finset.mem_product.mp hxyz₁ with ⟨hx₁, hyz₁⟩
    rcases Finset.mem_product.mp hyz₁ with ⟨hy₁, hz₁⟩
    rcases Finset.mem_sigma.mp hq₂ with ⟨_, hxyz₂⟩
    rcases Finset.mem_product.mp hxyz₂ with ⟨hx₂, hyz₂⟩
    rcases Finset.mem_product.mp hyz₂ with ⟨hy₂, hz₂⟩
    have hs_char : ∀ (s : {s // s ∈ D3}) (x y z : Fin N),
        x ∈ V (ord3 s 0) → y ∈ V (ord3 s 1) → z ∈ V (ord3 s 2) →
        ∀ i : Fin d, i ∈ s.1 ↔ (({x, y, z} : Finset (Fin N)) ∩ V i).Nonempty := by
      intro s x y z hx hy hz i
      constructor
      · intro hi
        have himg : i ∈ Finset.image (ord3 s) Finset.univ := by
          rwa [Finset.image_orderEmbOfFin_univ]
        rcases Finset.mem_image.mp himg with ⟨m, _, rfl⟩
        fin_cases m
        · exact ⟨x, Finset.mem_inter.mpr ⟨by simp, hx⟩⟩
        · exact ⟨y, Finset.mem_inter.mpr ⟨by simp, hy⟩⟩
        · exact ⟨z, Finset.mem_inter.mpr ⟨by simp, hz⟩⟩
      · rintro ⟨w, hw⟩
        rcases Finset.mem_inter.mp hw with ⟨hw3, hwV⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw3
        rcases hw3 with rfl | rfl | rfl
        · have hi : i = ord3 s 0 := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisjV hne) hwV hx
          rw [hi]
          exact Finset.orderEmbOfFin_mem _ _ 0
        · have hi : i = ord3 s 1 := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisjV hne) hwV hy
          rw [hi]
          exact Finset.orderEmbOfFin_mem _ _ 1
        · have hi : i = ord3 s 2 := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisjV hne) hwV hz
          rw [hi]
          exact Finset.orderEmbOfFin_mem _ _ 2
    have hs_eq : s₁ = s₂ := by
      apply Subtype.ext
      ext i
      rw [hs_char s₁ x₁ y₁ z₁ hx₁ hy₁ hz₁ i, hs_char s₂ x₂ y₂ z₂ hx₂ hy₂ hz₂ i]
      simpa [ψ] using congrArg (fun S ↦ (S ∩ V i).Nonempty) hEq
    subst hs_eq
    change ({x₁, y₁, z₁} : Finset (Fin N)) = {x₂, y₂, z₂} at hEq
    have h01 : ord3 s₁ 0 ≠ ord3 s₁ 1 := ne_of_lt ((ord3 s₁).strictMono (by decide))
    have h02 : ord3 s₁ 0 ≠ ord3 s₁ 2 := ne_of_lt ((ord3 s₁).strictMono (by decide))
    have h12 : ord3 s₁ 1 ≠ ord3 s₁ 2 := ne_of_lt ((ord3 s₁).strictMono (by decide))
    have hx_eq : x₁ = x₂ := by
      have hx1_mem : x₁ ∈ ({x₂, y₂, z₂} : Finset (Fin N)) := by
        rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1_mem
      rcases hx1_mem with rfl | rfl | rfl
      · rfl
      · exact False.elim (Finset.disjoint_left.mp (hdisjV h01) hx₁ hy₂)
      · exact False.elim (Finset.disjoint_left.mp (hdisjV h02) hx₁ hz₂)
    have hy_eq : y₁ = y₂ := by
      have hy1_mem : y₁ ∈ ({x₂, y₂, z₂} : Finset (Fin N)) := by
        rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1_mem
      rcases hy1_mem with rfl | rfl | rfl
      · exact False.elim (Finset.disjoint_left.mp (hdisjV h01.symm) hy₁ hx₂)
      · rfl
      · exact False.elim (Finset.disjoint_left.mp (hdisjV h12) hy₁ hz₂)
    have hz_eq : z₁ = z₂ := by
      have hz1_mem : z₁ ∈ ({x₂, y₂, z₂} : Finset (Fin N)) := by
        rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1_mem
      rcases hz1_mem with rfl | rfl | rfl
      · exact False.elim (Finset.disjoint_left.mp (hdisjV h02.symm) hz₁ hx₂)
      · exact False.elim (Finset.disjoint_left.mp (hdisjV h12.symm) hz₁ hy₂)
      · rfl
    simp [hx_eq, hy_eq, hz_eq]
  have hEb_card_nat : d.choose 3 * (4 * M) ^ 3 * (4 * M) ^ r ≤ Eb.card := by
    let Φ : (Σ s : {s // s ∈ D3}, Fin N × Fin N × Fin N) × (Fin r → Fin N) → Finset (Fin N) :=
      fun p ↦ φ (ψ p.1, p.2)
    have hΦ_maps : Set.MapsTo Φ ((Sig ×ˢ Fintype.piFinset B : Finset _) : Set _) (Eb : Set _) := by
      rintro ⟨⟨s, x, y, z⟩, g⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hq, hg⟩
      have hdom : (ψ ⟨s, x, y, z⟩, g) ∈ dom :=
        Finset.mem_product.mpr ⟨hψ_mem ⟨s, x, y, z⟩ hq, hg⟩
      have hE_mem : φ (ψ ⟨s, x, y, z⟩, g) ∈ E := hφ_mem _ hdom
      rcases Finset.mem_filter.mp hE_mem with ⟨hP, hA3, hBne⟩
      rcases Finset.mem_sigma.mp hq with ⟨_, hxyz⟩
      rcases Finset.mem_product.mp hxyz with ⟨hx, hyz⟩
      rcases Finset.mem_product.mp hyz with ⟨hy, hz⟩
      have hc_eq : c (φ (ψ ⟨s, x, y, z⟩, g)) = b :=
        hcol (ord3 s 0) (ord3 s 1) (ord3 s 2)
          ((ord3 s).strictMono (by decide)) ((ord3 s).strictMono (by decide))
          x hx y hy z hz g (Fintype.mem_piFinset.mp hg)
      exact Finset.mem_filter.mpr ⟨hP, hA3, hBne, hc_eq⟩
    have hΦ_inj : Set.InjOn Φ ((Sig ×ˢ Fintype.piFinset B : Finset _) : Set _) := by
      rintro ⟨q₁, g₁⟩ hp₁ ⟨q₂, g₂⟩ hp₂ hEq
      rcases Finset.mem_product.mp hp₁ with ⟨hq₁, hg₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hq₂, hg₂⟩
      have hdom₁ : (ψ q₁, g₁) ∈ dom := Finset.mem_product.mpr ⟨hψ_mem q₁ hq₁, hg₁⟩
      have hdom₂ : (ψ q₂, g₂) ∈ dom := Finset.mem_product.mpr ⟨hψ_mem q₂ hq₂, hg₂⟩
      have hp_eq : (ψ q₁, g₁) = (ψ q₂, g₂) := hφ_inj hdom₁ hdom₂ hEq
      have hψ_eq : ψ q₁ = ψ q₂ := congrArg Prod.fst hp_eq
      have hg_eq : g₁ = g₂ := congrArg Prod.snd hp_eq
      exact Prod.ext (hψ_inj hq₁ hq₂ hψ_eq) hg_eq
    have hle := Finset.card_le_card_of_injOn Φ hΦ_maps hΦ_inj
    have hSig_card : Sig.card = d.choose 3 * (4 * M) ^ 3 := by
      rw [Finset.card_sigma]
      simp only [Finset.card_product, hVcard, Finset.sum_const, Finset.card_attach, smul_eq_mul]
      have hD3 : D3.card = d.choose 3 := by
        simp [D3, Finset.card_powersetCard]
      rw [hD3]
      ring
    have hprod_card : (Sig ×ˢ Fintype.piFinset B).card = d.choose 3 * (4 * M) ^ 3 * (4 * M) ^ r := by
      rw [Finset.card_product, hSig_card, Fintype.card_piFinset]
      simp [hBcard]
    simpa [hprod_card] using hle
  have hEb_card_real : (d.choose 3 : ℝ) * (4 * (M : ℝ)) ^ 3 * (4 * (M : ℝ)) ^ r ≤ (Eb.card : ℝ) := by
    exact_mod_cast hEb_card_nat
  have h6choose_d : 6 * (d.choose 3 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
    have hdesc : d.descFactorial 3 = Nat.factorial 3 * d.choose 3 :=
      Nat.descFactorial_eq_factorial_mul_choose d 3
    have hdesc_val : d.descFactorial 3 = (d - 2) * ((d - 1) * d) := by
      simp [Nat.descFactorial_succ]
    have hnat : 6 * d.choose 3 = (d - 2) * ((d - 1) * d) := by
      have hfact : Nat.factorial 3 = 6 := by decide
      rw [hfact] at hdesc
      rw [← hdesc, hdesc_val]
    have hreal : (6 : ℝ) * (d.choose 3 : ℝ) = ((d - 2 : ℕ) : ℝ) * (((d - 1 : ℕ) : ℝ) * (d : ℝ)) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_sub (by omega : 1 ≤ d)] at hreal
    push_cast at hreal
    linarith
  have h6choose_A : 6 * (A.card.choose 3 : ℝ) ≤ (d : ℝ) ^ 3 * (4 * (M : ℝ)) ^ 3 := by
    have hdesc : A.card.descFactorial 3 = Nat.factorial 3 * A.card.choose 3 :=
      Nat.descFactorial_eq_factorial_mul_choose A.card 3
    have hle : A.card.descFactorial 3 ≤ A.card ^ 3 := Nat.descFactorial_le_pow A.card 3
    have hnat : 6 * A.card.choose 3 ≤ (d * (4 * M)) ^ 3 := by
      have hfact : Nat.factorial 3 = 6 := by decide
      rw [hfact] at hdesc
      rw [← hAcard, ← hdesc]
      exact hle
    have hreal : (6 : ℝ) * (A.card.choose 3 : ℝ) ≤ ((d * (4 * M)) ^ 3 : ℕ) := by
      exact_mod_cast hnat
    push_cast at hreal
    linarith [show ((d : ℝ) * (4 * (M : ℝ))) ^ 3 = (d : ℝ) ^ 3 * (4 * (M : ℝ)) ^ 3 by ring]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hA3_pos : (0 : ℝ) < (A.card.choose 3 : ℝ) := by
    have h3le : 3 ≤ A.card := by
      rw [hAcard]
      nlinarith
    exact Nat.cast_pos.mpr (Nat.choose_pos h3le)
  have hpow_nonneg : (0 : ℝ) ≤ (4 * (M : ℝ)) ^ r := by positivity
  have hd3_nonneg : (0 : ℝ) ≤ (d.choose 3 : ℝ) := by positivity
  have hstep1 : 6 * (d : ℝ) * (((d : ℝ) - 1) * ((d : ℝ) - 2) * (4 * (M : ℝ)) ^ r * (A.card.choose 3 : ℝ))
      ≤ 6 * (d : ℝ) * ((d : ℝ) ^ 2 * (Eb.card : ℝ)) := by
    calc
      6 * (d : ℝ) * (((d : ℝ) - 1) * ((d : ℝ) - 2) * (4 * (M : ℝ)) ^ r * (A.card.choose 3 : ℝ))
          = ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2)) * (6 * (A.card.choose 3 : ℝ)) * (4 * (M : ℝ)) ^ r := by ring
      _ = (6 * (d.choose 3 : ℝ)) * (6 * (A.card.choose 3 : ℝ)) * (4 * (M : ℝ)) ^ r := by rw [h6choose_d]
      _ ≤ (6 * (d.choose 3 : ℝ)) * ((d : ℝ) ^ 3 * (4 * (M : ℝ)) ^ 3) * (4 * (M : ℝ)) ^ r := by
          have h1 : 0 ≤ (6 * (d.choose 3 : ℝ)) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h6choose_A h1, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6choose_A h1) hpow_nonneg]
      _ = 6 * (d : ℝ) ^ 3 * ((d.choose 3 : ℝ) * (4 * (M : ℝ)) ^ 3 * (4 * (M : ℝ)) ^ r) := by ring
      _ ≤ 6 * (d : ℝ) ^ 3 * (Eb.card : ℝ) := by
          have h1 : 0 ≤ 6 * (d : ℝ) ^ 3 := by positivity
          exact mul_le_mul_of_nonneg_left hEb_card_real h1
      _ = 6 * (d : ℝ) * ((d : ℝ) ^ 2 * (Eb.card : ℝ)) := by ring
  have hstep2 : ((d : ℝ) - 1) * ((d : ℝ) - 2) * (4 * (M : ℝ)) ^ r * (A.card.choose 3 : ℝ)
      ≤ (d : ℝ) ^ 2 * (Eb.card : ℝ) := by
    have h6d : (0 : ℝ) < 6 * (d : ℝ) := by positivity
    exact le_of_mul_le_mul_left hstep1 h6d
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) ^ 2) hA3_pos]
  linarith

/-- Let B_I := I.biUnion B. Since Disjoint A B_I, an edge e ∈ (A ∪ B_I).powersetCard (r + 3) lies in (S ∪ B_I).powersetCard (r + 3) if and only if e ∩ A ⊆ S. Rewrite the LHS numerator as a double sum over S ∈ A.powersetCard a and e ∈ ((A ∪ B_I).powersetCard (r + 3)).filter (c · = col), swap sums, and group edges e by k := (e ∩ A).card ∈ Finset.range (r + 4). For each e with (e ∩ A).card = k, the number of S ∈ A.powersetCard a containing e ∩ A is 0 if k > a (matching a.choose k = 0) and (A.card - k).choose (a - k) if k ≤ a (bijecting S ↦ S \ (e ∩ A) onto (A \ (e ∩ A)).powersetCard (a - k)). By Nat.choose_mul, A.card.choose k * (A.card - k).choose (a - k) = A.card.choose a * a.choose k; dividing by A.card.choose a > 0 and A.card.choose k > 0 (since k ≤ A.card whenever the k-fiber is nonempty) yields the exact RHS. -/
lemma hypergeom_subset_avg_all_t {N : ℕ} (r : ℕ) (A : Finset (Fin N)) (B : Fin r → Finset (Fin N)) (hdisjAB : ∀ l : Fin r, Disjoint A (B l)) (c : Finset (Fin N) → Bool) (col : Bool) (a : ℕ) (ha : a ≤ A.card) (I : Finset (Fin r)) : (∑ S ∈ A.powersetCard a, ((((S ∪ I.biUnion B).powersetCard (r + 3)).filter (fun e ↦ c e = col)).card : ℝ)) / (A.card.choose a : ℝ) = ∑ k ∈ Finset.range (r + 4), ((a.choose k : ℝ) / (A.card.choose k : ℝ)) * ((((A ∪ I.biUnion B).powersetCard (r + 3)).filter (fun e ↦ (e ∩ A).card = k ∧ c e = col)).card : ℝ) := by
  let BI : Finset (Fin N) := I.biUnion B
  have hdisj : Disjoint A BI :=
    Finset.disjoint_left.mpr fun x hxA hxBI ↦ by
      rcases Finset.mem_biUnion.mp hxBI with ⟨l, _, hxl⟩
      exact Finset.disjoint_left.mp (hdisjAB l) hxA hxl
  let E : Finset (Finset (Fin N)) := ((A ∪ BI).powersetCard (r + 3)).filter (fun e ↦ c e = col)
  have hfilter_eq : ∀ S ∈ A.powersetCard a,
      (((S ∪ BI).powersetCard (r + 3)).filter (fun e ↦ c e = col)) =
        E.filter (fun e ↦ e ∩ A ⊆ S) := by
    intro S hS
    have hSA : S ⊆ A := (Finset.mem_powersetCard.mp hS).1
    ext e
    simp only [E, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨heSub, heCard⟩, hce⟩
      refine ⟨⟨⟨heSub.trans (Finset.union_subset_union_left hSA), heCard⟩, hce⟩, ?_⟩
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxe, hxA⟩
      rcases Finset.mem_union.mp (heSub hxe) with hxS | hxBI
      · exact hxS
      · exact False.elim (Finset.disjoint_left.mp hdisj hxA hxBI)
    · rintro ⟨⟨⟨heSub, heCard⟩, hce⟩, hinter⟩
      refine ⟨⟨?_, heCard⟩, hce⟩
      intro x hxe
      rcases Finset.mem_union.mp (heSub hxe) with hxA | hxBI
      · exact Finset.mem_union_left BI (hinter (Finset.mem_inter.mpr ⟨hxe, hxA⟩))
      · exact Finset.mem_union_right S hxBI
  have hswap : (∑ S ∈ A.powersetCard a,
      (((S ∪ BI).powersetCard (r + 3)).filter (fun e ↦ c e = col)).card) =
      ∑ e ∈ E, ((A.powersetCard a).filter (fun S ↦ e ∩ A ⊆ S)).card := by
    calc
      ∑ S ∈ A.powersetCard a, (((S ∪ BI).powersetCard (r + 3)).filter (fun e ↦ c e = col)).card
          = ∑ S ∈ A.powersetCard a, (E.filter (fun e ↦ e ∩ A ⊆ S)).card :=
            Finset.sum_congr rfl (fun S hS ↦ congrArg Finset.card (hfilter_eq S hS))
      _ = ∑ S ∈ A.powersetCard a, ∑ e ∈ E, if e ∩ A ⊆ S then 1 else 0 := by
            simp only [Finset.card_filter]
      _ = ∑ e ∈ E, ∑ S ∈ A.powersetCard a, if e ∩ A ⊆ S then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ E, ((A.powersetCard a).filter (fun S ↦ e ∩ A ⊆ S)).card := by
            simp only [Finset.card_filter]
  have hcount_mul : ∀ T : Finset (Fin N), T ⊆ A →
      ((A.powersetCard a).filter (fun S ↦ T ⊆ S)).card * A.card.choose T.card =
        a.choose T.card * A.card.choose a := by
    intro T hTA
    by_cases hka : T.card ≤ a
    · have hbij : ((A.powersetCard a).filter (fun S ↦ T ⊆ S)).card =
          ((A \ T).powersetCard (a - T.card)).card := by
        refine Finset.card_nbij' (fun S ↦ S \ T) (fun U ↦ U ∪ T) ?_ ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSp, hTS⟩
          rcases Finset.mem_powersetCard.mp hSp with ⟨hSA, hScard⟩
          refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hSA (Finset.Subset.refl T), ?_⟩
          rw [Finset.card_sdiff_of_subset hTS, hScard]
        · intro U hU
          rcases Finset.mem_powersetCard.mp hU with ⟨hUsub, hUcard⟩
          have hdisjUT : Disjoint U T :=
            Finset.disjoint_of_subset_left hUsub Finset.sdiff_disjoint
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.subset_union_right⟩
          · exact Finset.union_subset (hUsub.trans Finset.sdiff_subset) hTA
          · rw [Finset.card_union_of_disjoint hdisjUT, hUcard, Nat.sub_add_cancel hka]
        · intro S hS
          exact Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS).2
        · intro U hU
          have hdisjUT : Disjoint U T :=
            Finset.disjoint_of_subset_left (Finset.mem_powersetCard.mp hU).1 Finset.sdiff_disjoint
          exact Finset.union_sdiff_cancel_right hdisjUT
      rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hTA]
      have hcm : A.card.choose a * a.choose T.card =
          A.card.choose T.card * (A.card - T.card).choose (a - T.card) :=
        Nat.choose_mul hka
      linarith
    · have hemp : (A.powersetCard a).filter (fun S ↦ T ⊆ S) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro S hS hTS
        have hle : T.card ≤ S.card := Finset.card_le_card hTS
        rw [(Finset.mem_powersetCard.mp hS).2] at hle
        exact hka hle
      rw [hemp, Finset.card_empty, Nat.choose_eq_zero_of_lt (by omega : a < T.card)]
      simp
  have hAa_pos : (0 : ℝ) < (A.card.choose a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ha)
  have hterm : ∀ e ∈ E,
      (((A.powersetCard a).filter (fun S ↦ e ∩ A ⊆ S)).card : ℝ) / (A.card.choose a : ℝ) =
        (a.choose (e ∩ A).card : ℝ) / (A.card.choose (e ∩ A).card : ℝ) := by
    intro e _
    have hTA : e ∩ A ⊆ A := Finset.inter_subset_right
    have hkA : (e ∩ A).card ≤ A.card := Finset.card_le_card hTA
    have hAk_pos : (0 : ℝ) < (A.card.choose (e ∩ A).card : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkA)
    rw [div_eq_div_iff (ne_of_gt hAa_pos) (ne_of_gt hAk_pos)]
    exact_mod_cast hcount_mul (e ∩ A) hTA
  have hmaps : ∀ e ∈ E, (e ∩ A).card ∈ Finset.range (r + 4) := by
    intro e he
    have heCard : e.card = r + 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
    have hle : (e ∩ A).card ≤ e.card := Finset.card_le_card Finset.inter_subset_left
    rw [Finset.mem_range]
    omega
  calc
    (∑ S ∈ A.powersetCard a, ((((S ∪ BI).powersetCard (r + 3)).filter (fun e ↦ c e = col)).card : ℝ)) /
        (A.card.choose a : ℝ)
        = (∑ e ∈ E, (((A.powersetCard a).filter (fun S ↦ e ∩ A ⊆ S)).card : ℝ)) /
            (A.card.choose a : ℝ) := by
          congr 1
          exact_mod_cast hswap
    _ = ∑ e ∈ E, (((A.powersetCard a).filter (fun S ↦ e ∩ A ⊆ S)).card : ℝ) /
          (A.card.choose a : ℝ) := Finset.sum_div _ _ _
    _ = ∑ e ∈ E, ((a.choose (e ∩ A).card : ℝ) / (A.card.choose (e ∩ A).card : ℝ)) :=
          Finset.sum_congr rfl hterm
    _ = ∑ k ∈ Finset.range (r + 4),
          ∑ e ∈ E.filter (fun e ↦ (e ∩ A).card = k),
            ((a.choose (e ∩ A).card : ℝ) / (A.card.choose (e ∩ A).card : ℝ)) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ k ∈ Finset.range (r + 4),
          ((a.choose k : ℝ) / (A.card.choose k : ℝ)) *
            ((((A ∪ BI).powersetCard (r + 3)).filter (fun e ↦ (e ∩ A).card = k ∧ c e = col)).card : ℝ) := by
          refine Finset.sum_congr rfl (fun k _ ↦ ?_)
          have hinner :
              ∑ e ∈ E.filter (fun e ↦ (e ∩ A).card = k),
                ((a.choose (e ∩ A).card : ℝ) / (A.card.choose (e ∩ A).card : ℝ)) =
              ∑ _e ∈ E.filter (fun e ↦ (e ∩ A).card = k),
                ((a.choose k : ℝ) / (A.card.choose k : ℝ)) :=
            Finset.sum_congr rfl (fun e he ↦ by rw [(Finset.mem_filter.mp he).2])
          have hset : E.filter (fun e ↦ (e ∩ A).card = k) =
              ((A ∪ BI).powersetCard (r + 3)).filter (fun e ↦ (e ∩ A).card = k ∧ c e = col) := by
            ext e
            simp only [E, Finset.mem_filter]
            tauto
          rw [hinner, Finset.sum_const, nsmul_eq_mul, mul_comm, hset]

/-- Substitute hypergeom_subset_avg_all_t for each I : Finset (Fin r) and swap sums over I and k ∈ Finset.range (r + 4). For each k, express the k-edge count on A ∪ I.biUnion B as a sum over e ∈ ((A ∪ Finset.univ.biUnion B).powersetCard (r + 3)).filter (fun e ↦ (e ∩ A).card = k ∧ c e = col) of indicator (e ⊆ A ∪ I.biUnion B), and swap sums over I and e. By pairwise disjointness of A and B l, e ⊆ A ∪ I.biUnion B iff J_e ⊆ I where J_e := Finset.univ.filter (fun l ↦ (e ∩ B l).Nonempty). The inner alternating sum ∑_{J_e ⊆ I} (-1)^(r - I.card) equals ∑_{K ⊆ univ \ J_e} (-1)^((univ \ J_e).card - K.card) = (1 + (-1))^((univ \ J_e).card), which is 1 if J_e = univ and 0 otherwise. Finally, for k ≥ 4, no (r + 3)-set e can have (e ∩ A).card = k and (e ∩ B l).Nonempty for all l : Fin r (since e.card ≥ k + r > r + 3), so all terms with k ≥ 4 vanish, leaving Finset.range 4. -/
lemma ie_cubic_reduction_all_t {N : ℕ} (r : ℕ) (A : Finset (Fin N)) (B : Fin r → Finset (Fin N)) (hdisjAB : ∀ l : Fin r, Disjoint A (B l)) (hdisjB : Pairwise (fun l₁ l₂ ↦ Disjoint (B l₁) (B l₂))) (c : Finset (Fin N) → Bool) (col : Bool) (a : ℕ) (ha : a ≤ A.card) : ∑ I : Finset (Fin r), (-1 : ℝ) ^ (r - I.card) * ((∑ S ∈ A.powersetCard a, ((((S ∪ I.biUnion B).powersetCard (r + 3)).filter (fun e ↦ c e = col)).card : ℝ)) / (A.card.choose a : ℝ)) = ∑ k ∈ Finset.range 4, ((a.choose k : ℝ) / (A.card.choose k : ℝ)) * ((((A ∪ Finset.univ.biUnion B).powersetCard (r + 3)).filter (fun e ↦ (e ∩ A).card = k ∧ (∀ l : Fin r, (e ∩ B l).Nonempty) ∧ c e = col)).card : ℝ) := by
  have halt_powerset : ∀ S : Finset (Fin r),
      ∑ K ∈ S.powerset, (-1 : ℝ) ^ K.card = if S = ∅ then 1 else 0 := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
    · simp
    · rw [if_neg (Finset.Nonempty.ne_empty ⟨l, hl⟩)]
      have hS : S = insert l (S.erase l) := (Finset.insert_erase hl).symm
      have hl_not : l ∉ S.erase l := Finset.notMem_erase l S
      rw [hS, Finset.powerset_insert]
      have hdisjP : Disjoint (S.erase l).powerset ((S.erase l).powerset.image (insert l)) := by
        rw [Finset.disjoint_left]
        intro K hK1 hK2
        rcases Finset.mem_image.mp hK2 with ⟨K', _, rfl⟩
        exact hl_not ((Finset.mem_powerset.mp hK1) (Finset.mem_insert_self l K'))
      rw [Finset.sum_union hdisjP]
      have hinj : Set.InjOn (insert l) ((S.erase l).powerset : Set (Finset (Fin r))) := by
        intro K₁ hK₁ K₂ hK₂ hEq
        have h1 : l ∉ K₁ := fun h ↦ hl_not ((Finset.mem_powerset.mp hK₁) h)
        have h2 : l ∉ K₂ := fun h ↦ hl_not ((Finset.mem_powerset.mp hK₂) h)
        have h := congrArg (fun T ↦ T.erase l) hEq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using h
      rw [Finset.sum_image hinj, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun K hK ↦ ?_
      have hK_not : l ∉ K := fun h ↦ hl_not ((Finset.mem_powerset.mp hK) h)
      rw [Finset.card_insert_of_notMem hK_not, pow_succ]
      ring
  have halt_superset : ∀ J : Finset (Fin r),
      ∑ I : Finset (Fin r), (if J ⊆ I then (-1 : ℝ) ^ (r - I.card) else 0) =
        if J = Finset.univ then 1 else 0 := by
    intro J
    have h1 : (∑ I : Finset (Fin r), if J ⊆ I then (-1 : ℝ) ^ (r - I.card) else 0) =
        ∑ K ∈ Jᶜ.powerset, (-1 : ℝ) ^ K.card := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun I ↦ Iᶜ) (fun K ↦ Kᶜ) ?_ ?_ ?_ ?_ ?_
      · intro I hI
        rw [Finset.mem_powerset, Finset.compl_subset_compl]
        exact (Finset.mem_filter.mp hI).2
      · intro K hK
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← Finset.compl_subset_compl, compl_compl]
        exact Finset.mem_powerset.mp hK
      · intro I _
        exact compl_compl I
      · intro K _
        exact compl_compl K
      · intro I _
        congr 1
        rw [Finset.card_compl, Fintype.card_fin]
    rw [h1, halt_powerset Jᶜ]
    simp only [Finset.compl_eq_empty_iff]
  let U : Finset (Fin N) := A ∪ Finset.univ.biUnion B
  let Eall : ℕ → Finset (Finset (Fin N)) :=
    fun k ↦ (U.powersetCard (r + 3)).filter (fun e ↦ (e ∩ A).card = k ∧ c e = col)
  let Ecross : ℕ → Finset (Finset (Fin N)) :=
    fun k ↦ (U.powersetCard (r + 3)).filter
      (fun e ↦ (e ∩ A).card = k ∧ (∀ l : Fin r, (e ∩ B l).Nonempty) ∧ c e = col)
  have hsub_iff : ∀ (e : Finset (Fin N)), e ⊆ U → ∀ I : Finset (Fin r),
      e ⊆ A ∪ I.biUnion B ↔ Finset.univ.filter (fun l : Fin r ↦ (e ∩ B l).Nonempty) ⊆ I := by
    intro e heU I
    constructor
    · intro heI l hl
      rcases (Finset.mem_filter.mp hl).2 with ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxe, hxBl⟩
      rcases Finset.mem_union.mp (heI hxe) with hxA | hxBI
      · exact False.elim (Finset.disjoint_left.mp (hdisjAB l) hxA hxBl)
      · rcases Finset.mem_biUnion.mp hxBI with ⟨l', hl'I, hxBl'⟩
        have hll' : l = l' := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisjB hne) hxBl hxBl'
        rwa [hll']
    · intro hJI x hxe
      rcases Finset.mem_union.mp (heU hxe) with hxA | hxUB
      · exact Finset.mem_union_left _ hxA
      · rcases Finset.mem_biUnion.mp hxUB with ⟨l, _, hxBl⟩
        have hlI : l ∈ I :=
          hJI (Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxBl⟩⟩⟩)
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, hlI, hxBl⟩)
  have hIE : ∀ k : ℕ,
      ∑ I : Finset (Fin r), (-1 : ℝ) ^ (r - I.card) *
        ((((A ∪ I.biUnion B).powersetCard (r + 3)).filter (fun e ↦ (e ∩ A).card = k ∧ c e = col)).card : ℝ) =
      ((Ecross k).card : ℝ) := by
    intro k
    have hcard_eq : ∀ I : Finset (Fin r),
        ((((A ∪ I.biUnion B).powersetCard (r + 3)).filter (fun e ↦ (e ∩ A).card = k ∧ c e = col)).card : ℝ) =
        ∑ e ∈ Eall k, if e ⊆ A ∪ I.biUnion B then (1 : ℝ) else 0 := by
      intro I
      have hset : ((A ∪ I.biUnion B).powersetCard (r + 3)).filter (fun e ↦ (e ∩ A).card = k ∧ c e = col) =
          (Eall k).filter (fun e ↦ e ⊆ A ∪ I.biUnion B) := by
        ext e
        simp only [Eall, U, Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨heSub, heCard⟩, hA, hc⟩
          have hsubU : A ∪ I.biUnion B ⊆ A ∪ Finset.univ.biUnion B :=
            Finset.union_subset_union_right (Finset.biUnion_subset_biUnion_of_subset_left B (Finset.subset_univ I))
          exact ⟨⟨⟨heSub.trans hsubU, heCard⟩, hA, hc⟩, heSub⟩
        · rintro ⟨⟨⟨_, heCard⟩, hA, hc⟩, heSub⟩
          exact ⟨⟨heSub, heCard⟩, hA, hc⟩
      rw [hset, Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    calc
      ∑ I : Finset (Fin r), (-1 : ℝ) ^ (r - I.card) *
          ((((A ∪ I.biUnion B).powersetCard (r + 3)).filter (fun e ↦ (e ∩ A).card = k ∧ c e = col)).card : ℝ)
          = ∑ I : Finset (Fin r), (-1 : ℝ) ^ (r - I.card) *
              ∑ e ∈ Eall k, if e ⊆ A ∪ I.biUnion B then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun I _ ↦ by rw [hcard_eq I]
      _ = ∑ I : Finset (Fin r), ∑ e ∈ Eall k,
            if e ⊆ A ∪ I.biUnion B then (-1 : ℝ) ^ (r - I.card) else 0 := by
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            split_ifs <;> ring
      _ = ∑ e ∈ Eall k, ∑ I : Finset (Fin r),
            if e ⊆ A ∪ I.biUnion B then (-1 : ℝ) ^ (r - I.card) else 0 := Finset.sum_comm
      _ = ∑ e ∈ Eall k, if ∀ l : Fin r, (e ∩ B l).Nonempty then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            have heU : e ⊆ U := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).1
            have hinner : (∑ I : Finset (Fin r), if e ⊆ A ∪ I.biUnion B then (-1 : ℝ) ^ (r - I.card) else 0) =
                ∑ I : Finset (Fin r), if Finset.univ.filter (fun l : Fin r ↦ (e ∩ B l).Nonempty) ⊆ I then (-1 : ℝ) ^ (r - I.card) else 0 := by
              refine Finset.sum_congr rfl fun I _ ↦ ?_
              simp only [hsub_iff e heU I]
            rw [hinner, halt_superset]
            have heq : Finset.univ.filter (fun l : Fin r ↦ (e ∩ B l).Nonempty) = Finset.univ ↔
                ∀ l : Fin r, (e ∩ B l).Nonempty := by
              rw [Finset.filter_eq_self]
              simp
            simp only [heq]
      _ = ((Ecross k).card : ℝ) := by
            have hset : Ecross k = (Eall k).filter (fun e ↦ ∀ l : Fin r, (e ∩ B l).Nonempty) := by
              ext e
              simp only [Ecross, Eall, Finset.mem_filter]
              tauto
            rw [hset, Finset.card_filter, Nat.cast_sum]
            simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hvanish : ∀ k : ℕ, 4 ≤ k → Ecross k = ∅ := by
    intro k hk
    rw [Finset.filter_eq_empty_iff]
    intro e heP ⟨heA, heB, _⟩
    have heCard : e.card = r + 3 := (Finset.mem_powersetCard.mp heP).2
    let eB : Finset (Fin N) := Finset.univ.biUnion (fun l : Fin r ↦ e ∩ B l)
    have hdisj_AeB : Disjoint (e ∩ A) eB := by
      rw [Finset.disjoint_left]
      intro x hxA hxeB
      rcases Finset.mem_biUnion.mp hxeB with ⟨l, _, hxBl⟩
      exact Finset.disjoint_left.mp (hdisjAB l) (Finset.mem_inter.mp hxA).2 (Finset.mem_inter.mp hxBl).2
    have hsub_e : (e ∩ A) ∪ eB ⊆ e := by
      refine Finset.union_subset Finset.inter_subset_left ?_
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨l, _, hxl⟩
      exact (Finset.mem_inter.mp hxl).1
    have heB_card : r ≤ eB.card := by
      have hcard_bi : eB.card = ∑ l : Fin r, (e ∩ B l).card := by
        refine Finset.card_biUnion fun l₁ _ l₂ _ hne ↦ ?_
        exact (hdisjB hne).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [hcard_bi]
      calc
        r = ∑ _l : Fin r, 1 := by simp
        _ ≤ ∑ l : Fin r, (e ∩ B l).card :=
          Finset.sum_le_sum fun l _ ↦ Finset.Nonempty.card_pos (heB l)
    have hle : (e ∩ A).card + eB.card ≤ e.card := by
      rw [← Finset.card_union_of_disjoint hdisj_AeB]
      exact Finset.card_le_card hsub_e
    omega
  calc
    ∑ I : Finset (Fin r), (-1 : ℝ) ^ (r - I.card) *
        ((∑ S ∈ A.powersetCard a, ((((S ∪ I.biUnion B).powersetCard (r + 3)).filter (fun e ↦ c e = col)).card : ℝ)) / (A.card.choose a : ℝ))
        = ∑ I : Finset (Fin r), (-1 : ℝ) ^ (r - I.card) *
            ∑ k ∈ Finset.range (r + 4), ((a.choose k : ℝ) / (A.card.choose k : ℝ)) *
              ((((A ∪ I.biUnion B).powersetCard (r + 3)).filter (fun e ↦ (e ∩ A).card = k ∧ c e = col)).card : ℝ) :=
          Finset.sum_congr rfl fun I _ ↦ by rw [hypergeom_subset_avg_all_t r A B hdisjAB c col a ha I]
    _ = ∑ I : Finset (Fin r), ∑ k ∈ Finset.range (r + 4),
          ((a.choose k : ℝ) / (A.card.choose k : ℝ)) *
            ((-1 : ℝ) ^ (r - I.card) *
              ((((A ∪ I.biUnion B).powersetCard (r + 3)).filter (fun e ↦ (e ∩ A).card = k ∧ c e = col)).card : ℝ)) := by
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k ∈ Finset.range (r + 4), ∑ I : Finset (Fin r),
          ((a.choose k : ℝ) / (A.card.choose k : ℝ)) *
            ((-1 : ℝ) ^ (r - I.card) *
              ((((A ∪ I.biUnion B).powersetCard (r + 3)).filter (fun e ↦ (e ∩ A).card = k ∧ c e = col)).card : ℝ)) :=
          Finset.sum_comm
    _ = ∑ k ∈ Finset.range (r + 4), ((a.choose k : ℝ) / (A.card.choose k : ℝ)) * ((Ecross k).card : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_sum, hIE k]
    _ = ∑ k ∈ Finset.range 4, ((a.choose k : ℝ) / (A.card.choose k : ℝ)) * ((Ecross k).card : ℝ) := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega : 4 ≤ r + 4)) fun k _ hk4 ↦ ?_
          have h4le : 4 ≤ k := by
            rw [Finset.mem_range] at hk4
            omega
          rw [hvanish k h4le]
          simp

/-- For every n : ℕ, show (n.choose 0 : ℝ) = 1, (n.choose 1 : ℝ) = (n : ℝ), (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2, and (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 (checking n < 3 by case split and n ≥ 3 via Nat.descFactorial_eq_factorial_mul_choose). Substitute these four formulas at n ∈ {0, M, 5 * M, 16 * M} and close by ring. -/
lemma cubic_four_point_identity (M : ℕ) (c0 c1 c2 c3 : ℝ) : -33 * (c0 * ((0 : ℕ).choose 0 : ℝ) + c1 * ((0 : ℕ).choose 1 : ℝ) + c2 * ((0 : ℕ).choose 2 : ℝ) + c3 * ((0 : ℕ).choose 3 : ℝ)) + 44 * (c0 * (M.choose 0 : ℝ) + c1 * (M.choose 1 : ℝ) + c2 * (M.choose 2 : ℝ) + c3 * (M.choose 3 : ℝ)) - 12 * (c0 * ((5 * M).choose 0 : ℝ) + c1 * ((5 * M).choose 1 : ℝ) + c2 * ((5 * M).choose 2 : ℝ) + c3 * ((5 * M).choose 3 : ℝ)) + (c0 * ((16 * M).choose 0 : ℝ) + c1 * ((16 * M).choose 1 : ℝ) + c2 * ((16 * M).choose 2 : ℝ) + c3 * ((16 * M).choose 3 : ℝ)) = 440 * (M : ℝ) ^ 3 * c3 := by
  have h2 : ∀ n : ℕ, (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.choose_succ_succ]
      push_cast
      rw [ih]
      simp only [Nat.choose_one_right]
      ring
  have h3 : ∀ n : ℕ, (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.choose_succ_succ]
      push_cast
      rw [h2 n, ih]
      ring
  simp only [Nat.choose_zero_right, Nat.choose_one_right, h2, h3]
  push_cast
  ring

/-- Group the sum over I : Finset (Fin r) by k = I.card ∈ Finset.range (r + 1) using Finset.sum_fiberwise_of_maps_to; each fiber is (Finset.univ : Finset (Fin r)).powersetCard k of cardinality r.choose k. For each k, bound ((a + k * (4 * M)).choose (r + 3) : ℝ) ≤ ((a + k * (4 * M) : ℕ) : ℝ)^(r + 3) / ((r + 3).factorial : ℝ) using Nat.descFactorial_eq_factorial_mul_choose and Nat.descFactorial_le_pow. Substitute (a : ℝ) = 4 * (M : ℝ) * z so ((a + k * (4 * M) : ℕ) : ℝ) = 4 * (M : ℝ) * (z + (k : ℝ)), factor out (4 * (M : ℝ))^(r + 3) / ((r + 3).factorial : ℝ), and recognize erdos161PowerSum (r + 3) z (since (r + 3) - 2 = r + 1 and (r + 3) - 3 = r). -/
lemma power_sum_from_subsets (r M a : ℕ) (z : ℝ) (ha : (a : ℝ) = 4 * (M : ℝ) * z) : ∑ I : Finset (Fin r), (((a + I.card * (4 * M)).choose (r + 3) : ℕ) : ℝ) ≤ ((4 * (M : ℝ)) ^ (r + 3) / (Nat.factorial (r + 3) : ℝ)) * erdos161PowerSum (r + 3) z := by
  have hmaps : ∀ I ∈ (Finset.univ : Finset (Finset (Fin r))), I.card ∈ Finset.range (r + 1) := by
    intro I _
    rw [Finset.mem_range]
    have hle : I.card ≤ Fintype.card (Fin r) := Finset.card_le_univ I
    rw [Fintype.card_fin] at hle
    omega
  have hfiber_card : ∀ k : ℕ,
      ((Finset.univ : Finset (Finset (Fin r))).filter (fun I ↦ I.card = k)).card = r.choose k := by
    intro k
    have hset : (Finset.univ : Finset (Finset (Fin r))).filter (fun I ↦ I.card = k) =
        (Finset.univ : Finset (Fin r)).powersetCard k := by
      ext I
      simp [Finset.mem_powersetCard]
    rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hfact_pos : (0 : ℝ) < (Nat.factorial (r + 3) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (r + 3))
  have hchoose_le : ∀ n : ℕ,
      ((n.choose (r + 3) : ℕ) : ℝ) ≤ (n : ℝ) ^ (r + 3) / (Nat.factorial (r + 3) : ℝ) := by
    intro n
    rw [le_div_iff₀ hfact_pos]
    have hnat : n.choose (r + 3) * Nat.factorial (r + 3) ≤ n ^ (r + 3) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n (r + 3)
    exact_mod_cast hnat
  have hterm : ∀ k : ℕ,
      (((a + k * (4 * M)).choose (r + 3) : ℕ) : ℝ) ≤
        ((4 * (M : ℝ)) ^ (r + 3) / (Nat.factorial (r + 3) : ℝ)) * (z + (k : ℝ)) ^ (r + 3) := by
    intro k
    have hle := hchoose_le (a + k * (4 * M))
    have hcast : ((a + k * (4 * M) : ℕ) : ℝ) = 4 * (M : ℝ) * (z + (k : ℝ)) := by
      push_cast
      rw [ha]
      ring
    rw [hcast, mul_pow, mul_div_right_comm] at hle
    exact hle
  calc
    ∑ I : Finset (Fin r), (((a + I.card * (4 * M)).choose (r + 3) : ℕ) : ℝ)
        = ∑ k ∈ Finset.range (r + 1),
            ∑ I ∈ (Finset.univ : Finset (Finset (Fin r))).filter (fun I ↦ I.card = k),
              (((a + I.card * (4 * M)).choose (r + 3) : ℕ) : ℝ) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ k ∈ Finset.range (r + 1),
          (r.choose k : ℝ) * (((a + k * (4 * M)).choose (r + 3) : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hinner :
              ∑ I ∈ (Finset.univ : Finset (Finset (Fin r))).filter (fun I ↦ I.card = k),
                (((a + I.card * (4 * M)).choose (r + 3) : ℕ) : ℝ) =
              ∑ _I ∈ (Finset.univ : Finset (Finset (Fin r))).filter (fun I ↦ I.card = k),
                (((a + k * (4 * M)).choose (r + 3) : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_filter.mp hI).2]
          rw [hinner, Finset.sum_const, nsmul_eq_mul, hfiber_card k]
    _ ≤ ∑ k ∈ Finset.range (r + 1),
          (r.choose k : ℝ) *
            (((4 * (M : ℝ)) ^ (r + 3) / (Nat.factorial (r + 3) : ℝ)) * (z + (k : ℝ)) ^ (r + 3)) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hterm k) (Nat.cast_nonneg _)
    _ = ((4 * (M : ℝ)) ^ (r + 3) / (Nat.factorial (r + 3) : ℝ)) *
          ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * (z + (k : ℝ)) ^ (r + 3) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ((4 * (M : ℝ)) ^ (r + 3) / (Nat.factorial (r + 3) : ℝ)) * erdos161PowerSum (r + 3) z := by
          unfold erdos161PowerSum
          have h1 : r + 3 - 2 = r + 1 := by omega
          have h2 : r + 3 - 3 = r := by omega
          rw [h1, h2]

/-- Let G := erdos161UniversalGap (r + 3) > 0 (by universal_gap_bounds). Since 1/2 - α < G, set γ := 1 - (1/2 - α) / G > 0 and choose d := max 4 (Nat.ceil (6 / γ) + 1) ≥ 4, so 2 * (d - 1) * (d - 2) / d^2 - 1 > 1 - γ = (1/2 - α) / G. Apply cfs11_erdos64_extract_all_t r d hr hd to get c0 > 0 and eventually for N, given any coloring c, obtain (b, M, V, B) with M ≥ c0 * (log N)^(1/(r+2)) and M ≥ 1. Let m0 := balancedColoringThreshold N (r + 3) α; since N + 1 is in the sInf set, Nat.sInf_mem gives a coloring c balanced at threshold m0. Suppose for contradiction m0 ≤ M. Let A := Finset.univ.biUnion V (so A.card = 4 * d * M ≥ 16 * M). For every a ∈ {0, M, 5 * M, 16 * M}, I : Finset (Fin r), and S ∈ A.powersetCard a, set X := S ∪ I.biUnion B (with X.card = a + I.card * (4 * M)). If (a, I) = (0, ∅), X = ∅ so |count_b - count_!b| = 0 = (1 - 2α) * C(0, r+3); otherwise X.card ≥ M ≥ m0 so balance of c gives |count_b - count_!b| ≤ (1 - 2α) * C(X.card, r+3). Let D(a) be the alternating sum over I of the averaged difference (count_b - count_!b) on S ∪ I.biUnion B. By ie_cubic_reduction_all_t (subtracting col = !b from col = b), cubic_four_point_identity, and cross_edge_count_all_t, -33*D(0) + 44*D(M) - 12*D(5*M) + D(16*M) = 440 * M^3 * (2 * E*_b(3) / C(|A|, 3) - (4*M)^r) ≥ 440 * M^3 * (2*(d-1)*(d-2)/d^2 - 1) * (4*M)^r. On the other hand, triangle inequality + power_sum_from_subsets at z ∈ {0, 1/4, 5/4, 4} bounds the absolute value above by (1 - 2α) * ((4*M)^(r+3) / (r+3)!) * (33*S_{r+3}(0) + 44*S_{r+3}(1/4) + 12*S_{r+3}(5/4) + S_{r+3}(4)). Cancelling M^3 * (4*M)^r > 0 yields (2*(d-1)*(d-2)/d^2 - 1) * G ≤ 1/2 - α, contradicting the choice of d. Hence M < m0, giving c0 * (log N)^(1/(r+2)) ≤ m0. -/
lemma all_t_window_lower_bound (r : ℕ) (hr : 1 ≤ r) (α : ℝ) (hα_lo : 1 / 2 - erdos161UniversalGap (r + 3) < α) (hα_hi : α < 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((r : ℝ) + 2)) ≤ (balancedColoringThreshold N (r + 3) α : ℝ) := by
  set G : ℝ := erdos161UniversalGap (r + 3)
  have hG_bounds : 0 < G ∧ G < 1 / 2 := universal_gap_bounds (r + 3) (by omega)
  have hG_pos : 0 < G := hG_bounds.1
  have hgap_lt : 1 / 2 - α < G := by linarith
  set γ : ℝ := 1 - (1 / 2 - α) / G
  have hγ_pos : 0 < γ := by
    have hdiv : (1 / 2 - α) / G < 1 := (div_lt_one hG_pos).mpr hgap_lt
    linarith
  set d : ℕ := max 4 (Nat.ceil (6 / γ) + 1)
  have hd : 4 ≤ d := le_max_left 4 _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hd_gt : 6 / γ < (d : ℝ) := by
    have hceil : 6 / γ ≤ (Nat.ceil (6 / γ) : ℝ) := Nat.le_ceil (6 / γ)
    have hle : (Nat.ceil (6 / γ) + 1 : ℕ) ≤ d := le_max_right 4 _
    have hleR : ((Nat.ceil (6 / γ) : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast hle
    linarith
  have hd_ineq : 1 / 2 - α < (2 * (((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) - 1) * G := by
    have h6d : 6 / (d : ℝ) < γ := by
      rw [div_lt_iff₀ hd_pos]
      have h1 : 6 < (d : ℝ) * γ := by
        have := (div_lt_iff₀ hγ_pos).mp hd_gt
        linarith
      linarith
    have hrat : 1 - 6 / (d : ℝ) < 2 * (((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) - 1 := by
      have hdiff :
          (2 * (((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) - 1) - (1 - 6 / (d : ℝ)) =
            4 / (d : ℝ) ^ 2 := by
        field_simp [hd_ne]
        ring
      have hpos : (0 : ℝ) < 4 / (d : ℝ) ^ 2 := by positivity
      linarith
    have hgt : (1 / 2 - α) / G < 2 * (((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) - 1 := by
      have : (1 / 2 - α) / G = 1 - γ := by dsimp [γ]; ring
      linarith
    have := (div_lt_iff₀ hG_pos).mp hgt
    linarith
  obtain ⟨c0, hc0_pos, hev⟩ := cfs11_erdos64_extract_all_t r d hr hd
  refine ⟨c0, hc0_pos, ?_⟩
  filter_upwards [hev] with N hN
  set m0 : ℕ := balancedColoringThreshold N (r + 3) α
  let Sset : Set ℕ :=
    {m | ∃ c : Finset (Fin N) → Bool, ∀ X : Finset (Fin N), m ≤ X.card →
      ∀ b : Bool, let count := ((X.powersetCard (r + 3)).filter (fun e ↦ c e = b)).card
      0 < count ∧ α * (X.card.choose (r + 3) : ℝ) ≤ count}
  have hSset_ne : Sset.Nonempty := by
    refine ⟨N + 1, fun _ ↦ true, fun X hX ↦ ?_⟩
    have hcard : X.card ≤ N := by simpa using Finset.card_le_univ X
    omega
  have hm0_mem : m0 ∈ Sset := Nat.sInf_mem hSset_ne
  obtain ⟨c, hc_bal⟩ := hm0_mem
  obtain ⟨b, M, V, B, hM, hM_lb, hdisjV, hdisjB, hdisjVB, hVcard, hBcard, hcol⟩ := hN c
  have hM_lt_m0 : M < m0 := by
    by_contra hle
    push_neg at hle
    set A : Finset (Fin N) := Finset.univ.biUnion V
    have hA_card : A.card = d * (4 * M) := by
      rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisjV hij)]
      simp [hVcard]
    have hdisjAB : ∀ l : Fin r, Disjoint A (B l) := fun l ↦ by
      rw [Finset.disjoint_biUnion_left]
      exact fun i _ ↦ hdisjVB i l
    have hA_ge16 : 16 * M ≤ A.card := by
      rw [hA_card]
      have : 4 * (4 * M) ≤ d * (4 * M) := Nat.mul_le_mul_right (4 * M) hd
      omega
    let cnt : Finset (Fin N) → Bool → ℕ :=
      fun X col ↦ ((X.powersetCard (r + 3)).filter (fun e ↦ c e = col)).card
    have hcnt_sum : ∀ X : Finset (Fin N), cnt X b + cnt X (!b) = X.card.choose (r + 3) := by
      intro X
      have hneg : (X.powersetCard (r + 3)).filter (fun e ↦ c e = !b) =
          (X.powersetCard (r + 3)).filter (fun e ↦ ¬ c e = b) := by
        refine Finset.filter_congr fun e _ ↦ ?_
        cases c e <;> cases b <;> simp
      dsimp only [cnt]
      rw [hneg, Finset.card_filter_add_card_filter_not, Finset.card_powersetCard]
    have hdiff_bound : ∀ X : Finset (Fin N), X.card = 0 ∨ m0 ≤ X.card →
        |(cnt X b : ℝ) - (cnt X (!b) : ℝ)| ≤ (1 - 2 * α) * (X.card.choose (r + 3) : ℝ) := by
      intro X hX
      have hsumR : (cnt X b : ℝ) + (cnt X (!b) : ℝ) = (X.card.choose (r + 3) : ℝ) := by
        exact_mod_cast hcnt_sum X
      rcases hX with hzero | hge
      · have hch0 : X.card.choose (r + 3) = 0 := by
          rw [hzero]
          exact Nat.choose_eq_zero_of_lt (by omega)
        have hsum0 : cnt X b + cnt X (!b) = 0 := by rw [hcnt_sum X, hch0]
        have h1 : cnt X b = 0 := by omega
        have h2 : cnt X (!b) = 0 := by omega
        simp [h1, h2, hch0]
      · have hb1 : α * (X.card.choose (r + 3) : ℝ) ≤ (cnt X b : ℝ) := (hc_bal X hge b).2
        have hb2 : α * (X.card.choose (r + 3) : ℝ) ≤ (cnt X (!b) : ℝ) := (hc_bal X hge (!b)).2
        rw [abs_le]
        constructor <;> linarith
    have hX_card : ∀ (a : ℕ) (I : Finset (Fin r)) (S : Finset (Fin N)),
        S ∈ A.powersetCard a → (S ∪ I.biUnion B).card = a + I.card * (4 * M) := by
      intro a I S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨hSA, hScard⟩
      have hdisj_SI : Disjoint S (I.biUnion B) := by
        rw [Finset.disjoint_biUnion_right]
        intro l _
        exact Disjoint.mono_left hSA (hdisjAB l)
      have hIB_card : (I.biUnion B).card = I.card * (4 * M) := by
        rw [Finset.card_biUnion (fun l₁ _ l₂ _ hne ↦ hdisjB hne)]
        simp [hBcard]
      rw [Finset.card_union_of_disjoint hdisj_SI, hScard, hIB_card]
    let F : Bool → ℕ → ℝ := fun col a ↦
      ∑ I : Finset (Fin r), (-1 : ℝ) ^ (r - I.card) *
        ((∑ S ∈ A.powersetCard a, (cnt (S ∪ I.biUnion B) col : ℝ)) / (A.card.choose a : ℝ))
    let D : ℕ → ℝ := fun a ↦ F b a - F (!b) a
    have hD_abs : ∀ (a : ℕ) (z : ℝ), a ≤ A.card → (a = 0 ∨ M ≤ a) → (a : ℝ) = 4 * (M : ℝ) * z →
        |D a| ≤ (1 - 2 * α) * ((4 * (M : ℝ)) ^ (r + 3) / (Nat.factorial (r + 3) : ℝ)) *
          erdos161PowerSum (r + 3) z := by
      intro a z ha ha0M haz
      have hch_pos : (0 : ℝ) < (A.card.choose a : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos ha)
      have hD_eq : D a = ∑ I : Finset (Fin r), (-1 : ℝ) ^ (r - I.card) *
          ((∑ S ∈ A.powersetCard a, ((cnt (S ∪ I.biUnion B) b : ℝ) - (cnt (S ∪ I.biUnion B) (!b) : ℝ))) /
            (A.card.choose a : ℝ)) := by
        dsimp only [D, F]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
      have hstep1 : |D a| ≤ ∑ I : Finset (Fin r),
          (1 - 2 * α) * (((a + I.card * (4 * M)).choose (r + 3) : ℕ) : ℝ) := by
        rw [hD_eq]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun I _ ↦ ?_)
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div, abs_of_pos hch_pos]
        rw [div_le_iff₀ hch_pos]
        have hterm_le : ∀ S ∈ A.powersetCard a,
            |(cnt (S ∪ I.biUnion B) b : ℝ) - (cnt (S ∪ I.biUnion B) (!b) : ℝ)| ≤
              (1 - 2 * α) * (((a + I.card * (4 * M)).choose (r + 3) : ℕ) : ℝ) := by
          intro S hS
          have hXc : (S ∪ I.biUnion B).card = a + I.card * (4 * M) := hX_card a I S hS
          have hcond : (S ∪ I.biUnion B).card = 0 ∨ m0 ≤ (S ∪ I.biUnion B).card := by
            rw [hXc]
            rcases ha0M with rfl | hMa
            · by_cases hI : I.card = 0
              · left; simp [hI]
              · right
                have hI1 : 1 ≤ I.card := by omega
                have : 1 * (4 * M) ≤ I.card * (4 * M) := Nat.mul_le_mul_right (4 * M) hI1
                omega
            · right; omega
          simpa [hXc] using hdiff_bound (S ∪ I.biUnion B) hcond
        calc
          |∑ S ∈ A.powersetCard a, ((cnt (S ∪ I.biUnion B) b : ℝ) - (cnt (S ∪ I.biUnion B) (!b) : ℝ))|
              ≤ ∑ S ∈ A.powersetCard a, |(cnt (S ∪ I.biUnion B) b : ℝ) - (cnt (S ∪ I.biUnion B) (!b) : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _S ∈ A.powersetCard a, (1 - 2 * α) * (((a + I.card * (4 * M)).choose (r + 3) : ℕ) : ℝ) :=
                Finset.sum_le_sum hterm_le
          _ = (1 - 2 * α) * (((a + I.card * (4 * M)).choose (r + 3) : ℕ) : ℝ) * (A.card.choose a : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_comm]
      have hstep2 : ∑ I : Finset (Fin r), (1 - 2 * α) * (((a + I.card * (4 * M)).choose (r + 3) : ℕ) : ℝ) ≤
          (1 - 2 * α) * ((4 * (M : ℝ)) ^ (r + 3) / (Nat.factorial (r + 3) : ℝ)) *
            erdos161PowerSum (r + 3) z := by
        rw [← Finset.mul_sum, mul_assoc]
        exact mul_le_mul_of_nonneg_left (power_sum_from_subsets r M a z haz) (by linarith)
      exact le_trans hstep1 hstep2
    let Ecross : Bool → ℕ → Finset (Finset (Fin N)) := fun col k ↦
      ((A ∪ Finset.univ.biUnion B).powersetCard (r + 3)).filter
        (fun e ↦ (e ∩ A).card = k ∧ (∀ l : Fin r, (e ∩ B l).Nonempty) ∧ c e = col)
    let ck : ℕ → ℝ := fun k ↦
      (((Ecross b k).card : ℝ) - ((Ecross (!b) k).card : ℝ)) / (A.card.choose k : ℝ)
    have hD_poly : ∀ a : ℕ, a ≤ A.card →
        D a = ck 0 * (a.choose 0 : ℝ) + ck 1 * (a.choose 1 : ℝ) +
              ck 2 * (a.choose 2 : ℝ) + ck 3 * (a.choose 3 : ℝ) := by
      intro a ha
      have hFb := ie_cubic_reduction_all_t r A B hdisjAB hdisjB c b a ha
      have hFnb := ie_cubic_reduction_all_t r A B hdisjAB hdisjB c (!b) a ha
      have hD_sum : D a = ∑ k ∈ Finset.range 4, ck k * (a.choose k : ℝ) := by
        dsimp only [D, F, cnt]
        rw [hFb, hFnb, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [ck, Ecross]
        ring
      rw [hD_sum]
      simp [Finset.sum_range_succ]
    have hcomb_eq : -33 * D 0 + 44 * D M - 12 * D (5 * M) + D (16 * M) = 440 * (M : ℝ) ^ 3 * ck 3 := by
      rw [hD_poly 0 (by omega), hD_poly M (by omega), hD_poly (5 * M) (by omega), hD_poly (16 * M) hA_ge16]
      exact cubic_four_point_identity M (ck 0) (ck 1) (ck 2) (ck 3)
    have hcross := cross_edge_count_all_t r d M hd hM V B A rfl hdisjV hdisjB hdisjVB hVcard hBcard c b hcol
    let E3 : Finset (Finset (Fin N)) :=
      ((A ∪ Finset.univ.biUnion B).powersetCard (r + 3)).filter
        (fun e ↦ (e ∩ A).card = 3 ∧ ∀ l : Fin r, (e ∩ B l).Nonempty)
    have hE3_split : (Ecross b 3).card + (Ecross (!b) 3).card = E3.card := by
      have hb_eq : Ecross b 3 = E3.filter (fun e ↦ c e = b) := by
        ext e
        simp [Ecross, E3, and_assoc]
      have hnb_eq : Ecross (!b) 3 = E3.filter (fun e ↦ ¬ c e = b) := by
        have hbool : ∀ x y : Bool, x = !y ↔ ¬ x = y := by decide
        ext e
        simp only [Ecross, E3, Finset.mem_filter, and_assoc, hbool]
      rw [hb_eq, hnb_eq, Finset.card_filter_add_card_filter_not]
    have hA3_pos : (0 : ℝ) < (A.card.choose 3 : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega : 3 ≤ A.card))
    have hE3_div : (E3.card : ℝ) / (A.card.choose 3 : ℝ) = (4 * (M : ℝ)) ^ r := by
      have hnat : E3.card = A.card.choose 3 * (4 * M) ^ r := hcross.1
      have hreal : (E3.card : ℝ) = (A.card.choose 3 : ℝ) * (4 * (M : ℝ)) ^ r := by
        exact_mod_cast hnat
      rw [hreal, mul_div_cancel_left₀ _ (ne_of_gt hA3_pos)]
    have hck3_ge :
        (2 * (((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) - 1) * (4 * (M : ℝ)) ^ r ≤ ck 3 := by
      have hsplitR : ((Ecross b 3).card : ℝ) + ((Ecross (!b) 3).card : ℝ) = (E3.card : ℝ) := by
        exact_mod_cast hE3_split
      have hck3_eq : ck 3 = 2 * (((Ecross b 3).card : ℝ) / (A.card.choose 3 : ℝ)) -
          (E3.card : ℝ) / (A.card.choose 3 : ℝ) := by
        dsimp only [ck]
        have : ((Ecross b 3).card : ℝ) - ((Ecross (!b) 3).card : ℝ) =
            2 * ((Ecross b 3).card : ℝ) - (E3.card : ℝ) := by linarith
        rw [this]
        ring
      rw [hck3_eq, hE3_div]
      have hlb : (((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) * (4 * (M : ℝ)) ^ r ≤
          ((Ecross b 3).card : ℝ) / (A.card.choose 3 : ℝ) := hcross.2
      linarith
    set W : ℝ :=
      33 * erdos161PowerSum (r + 3) 0 + 44 * erdos161PowerSum (r + 3) (1 / 4) +
      12 * erdos161PowerSum (r + 3) (5 / 4) + erdos161PowerSum (r + 3) 4
    have hcomb_ub : -33 * D 0 + 44 * D M - 12 * D (5 * M) + D (16 * M) ≤
        (1 - 2 * α) * ((4 * (M : ℝ)) ^ (r + 3) / (Nat.factorial (r + 3) : ℝ)) * W := by
      have h0 := hD_abs 0 0 (by omega) (Or.inl rfl) (by ring)
      have h1 := hD_abs M (1 / 4) (by omega) (Or.inr le_rfl) (by ring)
      have h5 := hD_abs (5 * M) (5 / 4) (by omega) (Or.inr (by omega)) (by push_cast; ring)
      have h16 := hD_abs (16 * M) 4 hA_ge16 (Or.inr (by omega)) (by push_cast; ring)
      have ha0 : -D 0 ≤ |D 0| := neg_le_abs (D 0)
      have ha1 : D M ≤ |D M| := le_abs_self (D M)
      have ha5 : -D (5 * M) ≤ |D (5 * M)| := neg_le_abs (D (5 * M))
      have ha16 : D (16 * M) ≤ |D (16 * M)| := le_abs_self (D (16 * M))
      dsimp only [W]
      linarith
    have hcomb_lb :
        440 * (M : ℝ) ^ 3 * ((2 * (((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) - 1) * (4 * (M : ℝ)) ^ r) ≤
          -33 * D 0 + 44 * D M - 12 * D (5 * M) + D (16 * M) := by
      rw [hcomb_eq]
      exact mul_le_mul_of_nonneg_left hck3_ge (by positivity)
    have hmain_le :
        440 * (M : ℝ) ^ 3 * ((2 * (((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) - 1) * (4 * (M : ℝ)) ^ r) ≤
          (1 - 2 * α) * ((4 * (M : ℝ)) ^ (r + 3) / (Nat.factorial (r + 3) : ℝ)) * W :=
      le_trans hcomb_lb hcomb_ub
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hscale_pos : (0 : ℝ) < (M : ℝ) ^ 3 * (4 * (M : ℝ)) ^ r := by positivity
    have hcancel :
        440 * (2 * (((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) - 1) ≤
          (1 - 2 * α) * (64 * W / (Nat.factorial (r + 3) : ℝ)) := by
      have hpow_split : (4 * (M : ℝ)) ^ (r + 3) = 64 * ((M : ℝ) ^ 3 * (4 * (M : ℝ)) ^ r) := by
        rw [pow_add, mul_pow]
        ring
      have hL :
          440 * (M : ℝ) ^ 3 * ((2 * (((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) - 1) * (4 * (M : ℝ)) ^ r) =
            (440 * (2 * (((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) - 1)) * ((M : ℝ) ^ 3 * (4 * (M : ℝ)) ^ r) := by
        ring
      have hR :
          (1 - 2 * α) * ((4 * (M : ℝ)) ^ (r + 3) / (Nat.factorial (r + 3) : ℝ)) * W =
            ((1 - 2 * α) * (64 * W / (Nat.factorial (r + 3) : ℝ))) * ((M : ℝ) ^ 3 * (4 * (M : ℝ)) ^ r) := by
        rw [hpow_split]
        ring
      rw [hL, hR] at hmain_le
      exact le_of_mul_le_mul_right hmain_le hscale_pos
    have hfact_pos : (0 : ℝ) < (Nat.factorial (r + 3) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (r + 3))
    have hG_def : G = (55 * (Nat.factorial (r + 3) : ℝ)) / (16 * W) := rfl
    have h16W_pos : 0 < 16 * W := by
      by_contra hnp
      push_neg at hnp
      have hG_np : G ≤ 0 := by
        rw [hG_def]
        exact div_nonpos_of_nonneg_of_nonpos (by positivity) hnp
      linarith
    have h16WG : G * (16 * W) = 55 * (Nat.factorial (r + 3) : ℝ) := by
      rw [hG_def, div_mul_cancel₀ _ (ne_of_gt h16W_pos)]
    have hmulG := mul_le_mul_of_nonneg_right hcancel (le_of_lt hG_pos)
    have hRHS_eq :
        (1 - 2 * α) * (64 * W / (Nat.factorial (r + 3) : ℝ)) * G = 440 * (1 / 2 - α) := by
      have hfact_ne : (Nat.factorial (r + 3) : ℝ) ≠ 0 := ne_of_gt hfact_pos
      calc
        (1 - 2 * α) * (64 * W / (Nat.factorial (r + 3) : ℝ)) * G
            = (1 - 2 * α) * (4 * (G * (16 * W)) / (Nat.factorial (r + 3) : ℝ)) := by ring
        _ = (1 - 2 * α) * (4 * (55 * (Nat.factorial (r + 3) : ℝ)) / (Nat.factorial (r + 3) : ℝ)) := by
              rw [h16WG]
        _ = 440 * (1 / 2 - α) := by
              field_simp [hfact_ne]
              ring
    rw [hRHS_eq] at hmulG
    linarith
  have hM_le_m0 : (M : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast le_of_lt hM_lt_m0
  exact le_trans hM_lb hM_le_m0

/-- Unfold Erdos161.Spec.TargetStmtAllTWindow and introduce t ≥ 4 and α, β in (1/2 - erdos161UniversalGap t, 1/2). By universal_gap_bounds t ht, 0 < α and 0 < β. Set r := t - 3 (so 1 ≤ r, r + 3 = t, and (r : ℝ) + 2 = (t : ℝ) - 1). Combine all_t_window_lower_bound for α and β with Erdos161.UpperBound.target_proof for α and β to obtain both IsTheta[atTop] to (fun n ↦ (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1))), and hence IsTheta[atTop] to each other via IsTheta.trans and IsTheta.symm. -/
theorem target_proof : Erdos161.Spec.TargetStmtAllTWindow := by
  intro t ht α β hα_lo hα_hi hβ_lo hβ_hi
  have hgap := universal_gap_bounds t ht
  set r : ℕ := t - 3
  have hr : 1 ≤ r := by omega
  have hrt : r + 3 = t := by omega
  have hcast : (r : ℝ) + 2 = (t : ℝ) - 1 := by
    rw [← hrt]
    push_cast
    ring
  have htheta : ∀ γ : ℝ, 1 / 2 - erdos161UniversalGap t < γ → γ < 1 / 2 →
      (fun n ↦ (balancedColoringThreshold n t γ : ℝ)) =Θ[atTop]
        (fun n ↦ (Real.log (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1))) := by
    intro γ hγ_lo hγ_hi
    have hγ0 : 0 < γ := by linarith [hgap.2]
    obtain ⟨c, hc_pos, hlb⟩ := all_t_window_lower_bound r hr γ (by rwa [hrt]) hγ_hi
    obtain ⟨C, hC_pos, hub⟩ := Erdos161.UpperBound.target_proof t (by omega) γ hγ0 hγ_hi
    have hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
    refine ⟨?_, ?_⟩
    · rw [Asymptotics.isBigO_iff]
      refine ⟨C, ?_⟩
      filter_upwards [hub, hge1] with n hn hn1
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have hrpow_nn : 0 ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) :=
        Real.rpow_nonneg hlog_nn _
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrpow_nn]
      exact hn
    · rw [Asymptotics.isBigO_iff]
      refine ⟨c⁻¹, ?_⟩
      filter_upwards [hlb, hge1] with n hn hn1
      rw [hrt, hcast] at hn
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have hrpow_nn : 0 ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) :=
        Real.rpow_nonneg hlog_nn _
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrpow_nn]
      rw [inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
      exact hn
  have hα := htheta α hα_lo hα_hi
  have hβ := htheta β hβ_lo hβ_hi
  exact ⟨hα, hα.trans hβ.symm⟩

end Erdos161.AllTWindow
