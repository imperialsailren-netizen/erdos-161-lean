module

public import Erdos161.Spec
public import Mathlib
public import Erdos161.CFS08
public import Erdos161.UpperBound

@[expose] public section

namespace Erdos161.NikiforovReduction
open Filter Asymptotics

/-- Double-count pairs (S, w) with S ⊆ Fin m of size s and w ∈ W adjacent to all of S, applying convex_choose_sum_lower to obtain S of size s and T ⊆ W of size ≥ |W| * (c/8)^s completely joined to S. -/
lemma nikiforov_bipartite_kst (m N s : ℕ) (W : Finset (Fin N)) (F : Finset (Fin m × Fin N)) (hFsub : F ⊆ (Finset.univ : Finset (Fin m)) ×ˢ W) (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1 / 4) (hs : 1 ≤ s) (hsm : 2 * (s : ℝ) ≤ (c / 4) * (m : ℝ)) (hFcard : (c / 4) * (m : ℝ) * (W.card : ℝ) ≤ (F.card : ℝ)) : ∃ (S : Finset (Fin m)) (T : Finset (Fin N)), S.card = s ∧ T ⊆ W ∧ (W.card : ℝ) * (c / 8) ^ s ≤ (T.card : ℝ) ∧ ∀ k ∈ S, ∀ w ∈ T, (k, w) ∈ F := by
  have hs_le_m : s ≤ m := by
    have hsm' : (s : ℝ) ≤ (m : ℝ) := by
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      nlinarith
    exact_mod_cast hsm'
  rcases W.eq_empty_or_nonempty with rfl | hWne
  · have hle : s ≤ (Finset.univ : Finset (Fin m)).card := by
      simpa using hs_le_m
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hle
    refine ⟨S, ∅, hScard, Finset.empty_subset _, ?_, ?_⟩
    · simp
    · simp
  · let nbhd : Fin N → Finset (Fin m) :=
      fun w ↦ (Finset.univ : Finset (Fin m)).filter (fun k ↦ (k, w) ∈ F)
    let deg : Fin N → ℕ := fun w ↦ (nbhd w).card
    let J : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard s
    have hJ_card : J.card = m.choose s := by
      dsimp only [J]
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hJ_ne : J.Nonempty :=
      Finset.card_pos.mp (by rw [hJ_card]; exact Nat.choose_pos hs_le_m)
    have hsum_deg_nat : ∑ w ∈ W, deg w = F.card := by
      calc ∑ w ∈ W, deg w
          = ∑ w ∈ W, ∑ k : Fin m, (if (k, w) ∈ F then 1 else 0) := by
            simp only [deg, nbhd, Finset.card_filter]
        _ = ∑ k : Fin m, ∑ w ∈ W, (if (k, w) ∈ F then 1 else 0) := Finset.sum_comm
        _ = ∑ p ∈ (Finset.univ : Finset (Fin m)) ×ˢ W, (if p ∈ F then 1 else 0) := by
            rw [Finset.sum_product]
        _ = (((Finset.univ : Finset (Fin m)) ×ˢ W).filter (fun p ↦ p ∈ F)).card := by
            rw [Finset.card_filter]
        _ = F.card := by
            congr 1
            ext p
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun hp ↦ hFsub hp
    have hsum_deg_real : ∑ w ∈ W, (deg w : ℝ) = (F.card : ℝ) := by
      exact_mod_cast hsum_deg_nat
    have hsum_cond : 2 * (s : ℝ) * (W.card : ℝ) ≤ ∑ w ∈ W, (deg w : ℝ) := by
      calc 2 * (s : ℝ) * (W.card : ℝ)
          ≤ (c / 4) * (m : ℝ) * (W.card : ℝ) :=
            mul_le_mul_of_nonneg_right hsm (Nat.cast_nonneg _)
        _ ≤ (F.card : ℝ) := hFcard
        _ = ∑ w ∈ W, (deg w : ℝ) := hsum_deg_real.symm
    have hconv :=
      Erdos161.CFS08.convex_choose_sum_lower W hWne deg s hs hsum_cond
    have hchoose_mul_fact : m.choose s * Nat.factorial s ≤ m ^ s := by
      have hdesc : ∀ r, m.descFactorial r ≤ m ^ r := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Nat.descFactorial_succ, pow_succ']
          exact Nat.mul_le_mul (Nat.sub_le m r) ih
      calc m.choose s * Nat.factorial s
          = Nat.factorial s * m.choose s := mul_comm _ _
        _ = m.descFactorial s := (Nat.descFactorial_eq_factorial_mul_choose m s).symm
        _ ≤ m ^ s := hdesc s
    have hfact_pos : (0 : ℝ) < (Nat.factorial s : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos s)
    have hJ_div : (J.card : ℝ) ≤ (m : ℝ) ^ s / (Nat.factorial s : ℝ) := by
      rw [le_div_iff₀ hfact_pos, hJ_card]
      exact_mod_cast hchoose_mul_fact
    have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hWne.card_pos
    have havg_ge : (c / 4) * (m : ℝ) ≤ (∑ w ∈ W, (deg w : ℝ)) / (W.card : ℝ) := by
      rw [le_div_iff₀ hW_pos, hsum_deg_real]
      exact hFcard
    have hpow_ge : ((c / 8) * (m : ℝ)) ^ s ≤
        (((∑ w ∈ W, (deg w : ℝ)) / (W.card : ℝ)) / 2) ^ s := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have hdouble_nat : ∑ w ∈ W, (deg w).choose s =
        ∑ S ∈ J, (W.filter (fun w ↦ ∀ k ∈ S, (k, w) ∈ F)).card := by
      calc ∑ w ∈ W, (deg w).choose s
          = ∑ w ∈ W, ((nbhd w).powersetCard s).card := by
            simp only [deg, Finset.card_powersetCard]
        _ = ∑ w ∈ W, (J.filter (fun S ↦ ∀ k ∈ S, (k, w) ∈ F)).card := by
            refine Finset.sum_congr rfl (fun w _ ↦ ?_)
            congr 1
            ext S
            simp only [J, nbhd, Finset.mem_powersetCard, Finset.mem_filter,
              true_and, Finset.subset_iff, Finset.mem_univ]
            tauto
        _ = ∑ w ∈ W, ∑ S ∈ J, (if (∀ k ∈ S, (k, w) ∈ F) then 1 else 0) := by
            simp only [Finset.card_filter]
        _ = ∑ S ∈ J, ∑ w ∈ W, (if (∀ k ∈ S, (k, w) ∈ F) then 1 else 0) :=
            Finset.sum_comm
        _ = ∑ S ∈ J, (W.filter (fun w ↦ ∀ k ∈ S, (k, w) ∈ F)).card := by
            simp only [Finset.card_filter]
    have hdouble_real : ∑ w ∈ W, ((deg w).choose s : ℝ) =
        ∑ S ∈ J, ((W.filter (fun w ↦ ∀ k ∈ S, (k, w) ∈ F)).card : ℝ) := by
      exact_mod_cast hdouble_nat
    have hsum_S : (J.card : ℝ) * ((W.card : ℝ) * (c / 8) ^ s) ≤
        ∑ S ∈ J, ((W.filter (fun w ↦ ∀ k ∈ S, (k, w) ∈ F)).card : ℝ) := by
      calc (J.card : ℝ) * ((W.card : ℝ) * (c / 8) ^ s)
          ≤ ((m : ℝ) ^ s / (Nat.factorial s : ℝ)) * ((W.card : ℝ) * (c / 8) ^ s) :=
            mul_le_mul_of_nonneg_right hJ_div (by positivity)
        _ = (W.card : ℝ) * ((c / 8) * (m : ℝ)) ^ s / (Nat.factorial s : ℝ) := by
            rw [mul_pow]; ring
        _ ≤ (W.card : ℝ) * (((∑ w ∈ W, (deg w : ℝ)) / (W.card : ℝ)) / 2) ^ s /
            (Nat.factorial s : ℝ) := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hfact_pos)
            exact mul_le_mul_of_nonneg_left hpow_ge (Nat.cast_nonneg _)
        _ ≤ ∑ w ∈ W, ((deg w).choose s : ℝ) := hconv
        _ = ∑ S ∈ J, ((W.filter (fun w ↦ ∀ k ∈ S, (k, w) ∈ F)).card : ℝ) := hdouble_real
    have hex : ∃ S ∈ J, (W.card : ℝ) * (c / 8) ^ s ≤
        ((W.filter (fun w ↦ ∀ k ∈ S, (k, w) ∈ F)).card : ℝ) := by
      by_contra hnone
      push_neg at hnone
      have hlt : ∑ S ∈ J, ((W.filter (fun w ↦ ∀ k ∈ S, (k, w) ∈ F)).card : ℝ) <
          ∑ _S ∈ J, ((W.card : ℝ) * (c / 8) ^ s) :=
        Finset.sum_lt_sum_of_nonempty hJ_ne (fun S hS ↦ hnone S hS)
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      linarith
    obtain ⟨S, hSJ, hTcard⟩ := hex
    refine ⟨S, W.filter (fun w ↦ ∀ k ∈ S, (k, w) ∈ F),
      (Finset.mem_powersetCard.mp hSJ).2, Finset.filter_subset _ _, hTcard, ?_⟩
    intro k hk w hw
    exact (Finset.mem_filter.mp hw).2 k hk

/-- Iteratively remove all (d+1)-edges containing any d-shadow Q of codegree ≤ (c/2) * N, via strong induction on M.card. Since there are at most N^d d-subsets, at most (c/2) * N^(d+1) edges are deleted, leaving L of size ≥ (c/2) * N^(d+1), shadow size ≥ (c/2) * N^d, and every shadow d-set having codegree > (c/2) * N. -/
lemma nikiforov_clean_hypergraph (d N : ℕ) (hd : 2 ≤ d) (c : ℝ) (hc0 : 0 < c) (M0 : Finset (Finset (Fin N))) (hM0sub : M0 ⊆ (Finset.univ : Finset (Fin N)).powersetCard (d + 1)) (hM0card : c * (N : ℝ) ^ (d + 1) ≤ (M0.card : ℝ)) : ∃ L : Finset (Finset (Fin N)), L ⊆ M0 ∧ (c / 2) * (N : ℝ) ^ (d + 1) ≤ (L.card : ℝ) ∧ (c / 2) * (N : ℝ) ^ d ≤ ((((Finset.univ : Finset (Fin N)).powersetCard d).filter (fun Q ↦ ∃ R ∈ L, Q ⊆ R)).card : ℝ) ∧ ∀ Q ∈ (Finset.univ : Finset (Fin N)).powersetCard d, (∃ R ∈ L, Q ⊆ R) → (c / 2) * (N : ℝ) < ((L.filter (fun R ↦ Q ⊆ R)).card : ℝ) := by
  by_cases hN0 : N = 0
  · subst hN0
    refine ⟨∅, Finset.empty_subset _, ?_, ?_, ?_⟩
    · simp
    · have hd0 : d ≠ 0 := by omega
      simp [zero_pow hd0]
    · simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    let Ud : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard d
    let active : Finset (Finset (Fin N)) → Finset (Finset (Fin N)) :=
      fun M ↦ Ud.filter (fun Q ↦ ∃ R ∈ M, Q ⊆ R)
    have hclean : ∀ n : ℕ, ∀ M : Finset (Finset (Fin N)), M.card = n →
        ∃ L : Finset (Finset (Fin N)), L ⊆ M ∧
          (M.card : ℝ) - (L.card : ℝ) ≤
            (c / 2) * (N : ℝ) * (((active M).card : ℝ) - ((active L).card : ℝ)) ∧
          ∀ Q ∈ Ud, (∃ R ∈ L, Q ⊆ R) → (c / 2) * (N : ℝ) < ((L.filter (fun R ↦ Q ⊆ R)).card : ℝ) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro M hMcard
        by_cases hgood : ∀ Q ∈ Ud, (∃ R ∈ M, Q ⊆ R) →
            (c / 2) * (N : ℝ) < ((M.filter (fun R ↦ Q ⊆ R)).card : ℝ)
        · exact ⟨M, Finset.Subset.refl M, by simp, hgood⟩
        · push_neg at hgood
          obtain ⟨Q0, hQ0_Ud, ⟨R0, hR0_M, hQ0_R0⟩, hdeg_le⟩ := hgood
          let M1 : Finset (Finset (Fin N)) := M.filter (fun R ↦ ¬ Q0 ⊆ R)
          let Mrem : Finset (Finset (Fin N)) := M.filter (fun R ↦ Q0 ⊆ R)
          have hM1_sub : M1 ⊆ M := Finset.filter_subset _ _
          have hcard_split : Mrem.card + M1.card = M.card :=
            Finset.card_filter_add_card_filter_not (fun R ↦ Q0 ⊆ R)
          have hR0_rem : R0 ∈ Mrem := Finset.mem_filter.mpr ⟨hR0_M, hQ0_R0⟩
          have hMrem_pos : 0 < Mrem.card := Finset.card_pos.mpr ⟨R0, hR0_rem⟩
          have hM1_lt : M1.card < n := by omega
          have hact_sub : active M1 ⊆ active M := by
            intro Q hQ
            rcases Finset.mem_filter.mp hQ with ⟨hQUd, R, hRM1, hQR⟩
            exact Finset.mem_filter.mpr ⟨hQUd, R, hM1_sub hRM1, hQR⟩
          have hQ0_actM : Q0 ∈ active M :=
            Finset.mem_filter.mpr ⟨hQ0_Ud, R0, hR0_M, hQ0_R0⟩
          have hQ0_not_actM1 : Q0 ∉ active M1 := by
            intro hmem
            rcases Finset.mem_filter.mp hmem with ⟨_, R, hRM1, hQ0R⟩
            exact (Finset.mem_filter.mp hRM1).2 hQ0R
          have hact_lt : (active M1).card < (active M).card := by
            refine Finset.card_lt_card ?_
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨hact_sub, ?_⟩
            intro heq
            exact hQ0_not_actM1 (heq ▸ hQ0_actM)
          obtain ⟨L, hL_M1, hL_bound, hL_deg⟩ := ih M1.card hM1_lt M1 rfl
          refine ⟨L, hL_M1.trans hM1_sub, ?_, hL_deg⟩
          have hsplit_real : (Mrem.card : ℝ) + (M1.card : ℝ) = (M.card : ℝ) := by
            exact_mod_cast hcard_split
          have hact_step : ((active M1).card : ℝ) + 1 ≤ ((active M).card : ℝ) := by
            exact_mod_cast hact_lt
          have hcN_nonneg : 0 ≤ (c / 2) * (N : ℝ) := by positivity
          nlinarith
    obtain ⟨L, hL_M0, hL_bound, hL_deg⟩ := hclean M0.card M0 rfl
    have hact_M0_le : (active M0).card ≤ N ^ d := by
      have hsub : active M0 ⊆ Ud := Finset.filter_subset _ _
      have hcard_Ud : Ud.card = N.choose d := by
        dsimp only [Ud]
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hdesc : ∀ r, N.descFactorial r ≤ N ^ r := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Nat.descFactorial_succ, pow_succ']
          exact Nat.mul_le_mul (Nat.sub_le N r) ih
      have hchoose_le : N.choose d ≤ N ^ d := by
        calc N.choose d
            = 1 * N.choose d := (one_mul _).symm
          _ ≤ Nat.factorial d * N.choose d :=
              Nat.mul_le_mul_right _ (Nat.factorial_pos d)
          _ = N.descFactorial d := (Nat.descFactorial_eq_factorial_mul_choose N d).symm
          _ ≤ N ^ d := hdesc d
      calc (active M0).card
          ≤ Ud.card := Finset.card_le_card hsub
        _ = N.choose d := hcard_Ud
        _ ≤ N ^ d := hchoose_le
    have hact_M0_real : ((active M0).card : ℝ) ≤ (N : ℝ) ^ d := by
      exact_mod_cast hact_M0_le
    have hL_card : (c / 2) * (N : ℝ) ^ (d + 1) ≤ (L.card : ℝ) := by
      have hactL_nonneg : (0 : ℝ) ≤ ((active L).card : ℝ) := Nat.cast_nonneg _
      have hcN_nonneg : 0 ≤ (c / 2) * (N : ℝ) := by positivity
      have hpow : (N : ℝ) ^ (d + 1) = (N : ℝ) * (N : ℝ) ^ d := pow_succ' (N : ℝ) d
      have hstep : (M0.card : ℝ) - (L.card : ℝ) ≤ (c / 2) * (N : ℝ) * (N : ℝ) ^ d := by
        calc (M0.card : ℝ) - (L.card : ℝ)
            ≤ (c / 2) * (N : ℝ) * (((active M0).card : ℝ) - ((active L).card : ℝ)) := hL_bound
          _ ≤ (c / 2) * (N : ℝ) * (N : ℝ) ^ d :=
              mul_le_mul_of_nonneg_left (by linarith) hcN_nonneg
      nlinarith
    have hdouble_nat : L.card * (d + 1) ≤ (active L).card * N := by
      have hLHS : ∑ R ∈ L, ((active L).filter (fun Q ↦ Q ⊆ R)).card = L.card * (d + 1) := by
        calc ∑ R ∈ L, ((active L).filter (fun Q ↦ Q ⊆ R)).card
            = ∑ R ∈ L, (d + 1) := by
              refine Finset.sum_congr rfl (fun R hR ↦ ?_)
              have hR_card : R.card = d + 1 :=
                (Finset.mem_powersetCard.mp (hM0sub (hL_M0 hR))).2
              have hfilt_eq : (active L).filter (fun Q ↦ Q ⊆ R) = R.powersetCard d := by
                ext Q
                simp only [active, Ud, Finset.mem_filter, Finset.mem_powersetCard,
                  Finset.subset_univ, true_and]
                constructor
                · rintro ⟨⟨hQcard, _⟩, hQR⟩
                  exact ⟨hQR, hQcard⟩
                · rintro ⟨hQR, hQcard⟩
                  exact ⟨⟨hQcard, R, hR, hQR⟩, hQR⟩
              rw [hfilt_eq, Finset.card_powersetCard, hR_card, Nat.choose_succ_self_right]
          _ = L.card * (d + 1) := by simp
      have hswap : ∑ R ∈ L, ((active L).filter (fun Q ↦ Q ⊆ R)).card =
          ∑ Q ∈ active L, (L.filter (fun R ↦ Q ⊆ R)).card := by
        calc ∑ R ∈ L, ((active L).filter (fun Q ↦ Q ⊆ R)).card
            = ∑ R ∈ L, ∑ Q ∈ active L, (if Q ⊆ R then 1 else 0) := by
              simp only [Finset.card_filter]
          _ = ∑ Q ∈ active L, ∑ R ∈ L, (if Q ⊆ R then 1 else 0) := Finset.sum_comm
          _ = ∑ Q ∈ active L, (L.filter (fun R ↦ Q ⊆ R)).card := by
              simp only [Finset.card_filter]
      have hRHS : ∑ Q ∈ active L, (L.filter (fun R ↦ Q ⊆ R)).card ≤ (active L).card * N := by
        calc ∑ Q ∈ active L, (L.filter (fun R ↦ Q ⊆ R)).card
            ≤ ∑ _Q ∈ active L, N := by
              refine Finset.sum_le_sum (fun Q hQ ↦ ?_)
              have hQ_card : Q.card = d :=
                (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2
              have hsub_img : L.filter (fun R ↦ Q ⊆ R) ⊆
                  (Finset.univ : Finset (Fin N)).image (fun x ↦ insert x Q) := by
                intro R hR
                rcases Finset.mem_filter.mp hR with ⟨hRL, hQR⟩
                have hR_card : R.card = d + 1 :=
                  (Finset.mem_powersetCard.mp (hM0sub (hL_M0 hRL))).2
                have hsdiff_card : (R \ Q).card = 1 := by
                  rw [Finset.card_sdiff_of_subset hQR, hR_card, hQ_card]
                  omega
                obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsdiff_card
                refine Finset.mem_image.mpr ⟨x, Finset.mem_univ x, ?_⟩
                have hunion : (R \ Q) ∪ Q = R := Finset.sdiff_union_of_subset hQR
                rw [hx, Finset.singleton_union] at hunion
                exact hunion
              calc (L.filter (fun R ↦ Q ⊆ R)).card
                  ≤ ((Finset.univ : Finset (Fin N)).image (fun x ↦ insert x Q)).card :=
                    Finset.card_le_card hsub_img
                _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
                _ = N := by rw [Finset.card_univ, Fintype.card_fin]
          _ = (active L).card * N := by simp
      omega
    have hdouble_real : (L.card : ℝ) * ((d : ℝ) + 1) ≤ ((active L).card : ℝ) * (N : ℝ) := by
      exact_mod_cast hdouble_nat
    have hact_L_card : (c / 2) * (N : ℝ) ^ d ≤ ((active L).card : ℝ) := by
      have hmul : (c / 2) * (N : ℝ) ^ d * (N : ℝ) ≤ ((active L).card : ℝ) * (N : ℝ) := by
        have hpow : (N : ℝ) ^ (d + 1) = (N : ℝ) ^ d * (N : ℝ) := pow_succ (N : ℝ) d
        have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        have hL_nonneg : (0 : ℝ) ≤ (L.card : ℝ) := Nat.cast_nonneg L.card
        nlinarith
      exact le_of_mul_le_mul_right hmul hN_pos
    exact ⟨L, hL_M0, hL_card, hact_L_card, hL_deg⟩

/-- Base case d = 2 via Erdos161.CFS08.erdos_1964_complete_partite 2, finding a complete bipartite graph K_{s, s} inside M with s ≥ a * log N and indexing its two parts by g : Fin s → Fin 2 → Fin N. -/
lemma nikiforov_2008_cover_base (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1 / 4) : ∃ a : ℝ, 0 < a ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ M : Finset (Finset (Fin N)), M ⊆ (Finset.univ : Finset (Fin N)).powersetCard 2 → c * (N : ℝ) ^ 2 ≤ (M.card : ℝ) → ∃ (s : ℕ) (g : Fin s → Fin 2 → Fin N), a * Real.log (N : ℝ) ≤ (s : ℝ) ∧ 1 ≤ s ∧ Function.Injective (fun p : Fin s × Fin 2 ↦ g p.1 p.2) ∧ (∀ k : Fin s, Finset.univ.image (g k) ∈ M) ∧ (∀ i j : Fin 2, i ≠ j → ∀ k1 k2 : Fin s, ∃ R ∈ M, ({g k1 i, g k2 j} : Finset (Fin N)) ⊆ R) := by
  have h4c_gt1 : (1 : ℝ) < 4 / c := by
    rw [lt_div_iff₀ hc0]
    linarith
  have hlog4c_pos : 0 < Real.log (4 / c) := Real.log_pos h4c_gt1
  let a : ℝ := 1 / (64 * Real.log (4 / c))
  have ha_pos : 0 < a := by positivity
  refine ⟨a, ha_pos, ?_⟩
  let N0 : ℕ := max 1 (max (Nat.ceil (Real.exp (32 * Real.log (4 / c))))
    (Nat.ceil (((8 * a + 4) / c) ^ 2)))
  rw [Filter.eventually_atTop]
  refine ⟨N0, fun N hN M hMsub hMcard ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hN_exp : Real.exp (32 * Real.log (4 / c)) ≤ (N : ℝ) := by
    have hle : Nat.ceil (Real.exp (32 * Real.log (4 / c))) ≤ N :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have hN_sq : ((8 * a + 4) / c) ^ 2 ≤ (N : ℝ) := by
    have hle : Nat.ceil (((8 * a + 4) / c) ^ 2) ≤ N :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have hlogN_ge : 32 * Real.log (4 / c) ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp (32 * Real.log (4 / c))]
    exact Real.log_le_log (Real.exp_pos _) hN_exp
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := by linarith
  let s : ℕ := Nat.floor (a * Real.log (N : ℝ)) + 1
  have hs_ge1 : 1 ≤ s := by dsimp only [s]; omega
  have ha_log_le_s : a * Real.log (N : ℝ) ≤ (s : ℝ) := by
    have hlt := Nat.lt_floor_add_one (a * Real.log (N : ℝ))
    dsimp only [s]
    push_cast
    exact le_of_lt hlt
  have hs_le : (s : ℝ) ≤ a * Real.log (N : ℝ) + 1 := by
    have hfl : (Nat.floor (a * Real.log (N : ℝ)) : ℝ) ≤ a * Real.log (N : ℝ) :=
      Nat.floor_le (by positivity)
    dsimp only [s]
    push_cast
    linarith
  have hsN : 4 * (s : ℝ) ≤ c * (N : ℝ) := by
    have hlog_le_sqrt : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have hsq : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
        conv_lhs => rw [← Real.sq_sqrt (le_of_lt hN_pos)]
        rw [Real.log_pow]
        norm_num
      rw [hsq]
      have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_pos)
      linarith
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hN_ge1_real
    have hsqrt_ge : (8 * a + 4) / c ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le hN_sq
    have hmul : (8 * a + 4) * Real.sqrt (N : ℝ) ≤ c * (N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc0).mp hsqrt_ge)
        (Real.sqrt_nonneg (N : ℝ))
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hN_pos)
      nlinarith
    have hstep : 4 * (a * Real.log (N : ℝ) + 1) ≤ (8 * a + 4) * Real.sqrt (N : ℝ) := by
      nlinarith
    linarith
  have hNpow : (4 / c) ^ ((4 * 2 ^ 2 : ℕ) * s ^ (2 - 1)) ≤ (N : ℝ) := by
    have hlog_le : Real.log ((4 / c) ^ ((4 * 2 ^ 2 : ℕ) * s ^ (2 - 1))) ≤ Real.log (N : ℝ) := by
      rw [Real.log_pow]
      have hcast : (((4 * 2 ^ 2 : ℕ) * s ^ (2 - 1) : ℕ) : ℝ) = 16 * (s : ℝ) := by
        norm_num
      rw [hcast]
      have ha_cancel : 16 * a * Real.log (4 / c) = 1 / 4 := by
        dsimp only [a]
        field_simp
        ring
      calc 16 * (s : ℝ) * Real.log (4 / c)
          ≤ 16 * (a * Real.log (N : ℝ) + 1) * Real.log (4 / c) := by
            have : 0 ≤ 16 * Real.log (4 / c) := by positivity
            nlinarith
        _ = (16 * a * Real.log (4 / c)) * Real.log (N : ℝ) + 16 * Real.log (4 / c) := by ring
        _ = (1 / 4) * Real.log (N : ℝ) + 16 * Real.log (4 / c) := by rw [ha_cancel]
        _ ≤ Real.log (N : ℝ) := by linarith
    exact (Real.log_le_log_iff (by positivity) hN_pos).mp hlog_le
  obtain ⟨V, hVdisj, hVcard, hVmem⟩ :=
    Erdos161.CFS08.erdos_1964_complete_partite 2 (by omega) s N hs_ge1 c hc0
      (by linarith) hsN hNpow M hMsub hMcard
  let e : ∀ i : Fin 2, Fin s ≃ V i := fun i ↦ (Finset.equivFinOfCardEq (hVcard i)).symm
  let g : Fin s → Fin 2 → Fin N := fun k i ↦ (e i k).1
  have hg_mem : ∀ k i, g k i ∈ V i := fun k i ↦ (e i k).2
  refine ⟨s, g, ha_log_le_s, hs_ge1, ?_, ?_, ?_⟩
  · rintro ⟨k1, i1⟩ ⟨k2, i2⟩ hEq
    dsimp only at hEq
    have hi : i1 = i2 := by
      by_contra hne
      exact Finset.disjoint_left.mp (hVdisj i1 i2 hne) (hg_mem k1 i1) (hEq ▸ hg_mem k2 i2)
    subst hi
    have hk : k1 = k2 := (e i1).injective (Subtype.ext hEq)
    subst hk
    rfl
  · intro k
    exact hVmem (g k) (fun i ↦ hg_mem k i)
  · intro i j hij k1 k2
    let f : Fin 2 → Fin N := fun r ↦ if r = i then g k1 i else g k2 j
    have hf : ∀ r : Fin 2, f r ∈ V r := by
      intro r
      dsimp only [f]
      split_ifs with hr
      · subst hr; exact hg_mem k1 r
      · have hrj : r = j := by
          fin_cases r <;> fin_cases i <;> fin_cases j <;> simp_all
        subst hrj
        exact hg_mem k2 r
    refine ⟨Finset.univ.image f, hVmem f hf, ?_⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      simp [f]
    · refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
      simp [f, hij.symm]

/-- Set a := min (c * ad / 32) (1 / (4 * Real.log (8 / c))). Since 8 / c ≥ 32 > 1, Real.log (8 / c) > 0, so a > 0, 2 * a ≤ c * ad / 16, and a * Real.log (8 / c) ≤ 1 / 4. -/
lemma nikiforov_step_const_a (c ad : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1 / 4) (had : 0 < ad) : ∃ a : ℝ, 0 < a ∧ 2 * a ≤ c * ad / 16 ∧ a * Real.log (8 / c) ≤ 1 / 4 := by
  have h8c : (1 : ℝ) < 8 / c := by
    rw [lt_div_iff₀ hc0]
    linarith
  have hlog : 0 < Real.log (8 / c) := Real.log_pos h8c
  refine ⟨min (c * ad / 32) (1 / (4 * Real.log (8 / c))), ?_, ?_, ?_⟩
  · exact lt_min (by positivity) (by positivity)
  · have h1 : min (c * ad / 32) (1 / (4 * Real.log (8 / c))) ≤ c * ad / 32 := min_le_left _ _
    linarith
  · have h2 : min (c * ad / 32) (1 / (4 * Real.log (8 / c))) ≤ 1 / (4 * Real.log (8 / c)) :=
      min_le_right _ _
    calc min (c * ad / 32) (1 / (4 * Real.log (8 / c))) * Real.log (8 / c)
        ≤ (1 / (4 * Real.log (8 / c))) * Real.log (8 / c) :=
          mul_le_mul_of_nonneg_right h2 (le_of_lt hlog)
      _ = 1 / 4 := by field_simp

/-- Let L := Real.log (N : ℝ) ≥ 0 and q := Real.exp (L / 4) > 0. Show q ^ 4 = (N : ℝ) (via ← Real.exp_nat_mul and Real.exp_log) and L ≤ 4 * q (from Real.log_le_sub_one_of_pos (Real.exp_pos (L / 4))). Bound (m0 : ℝ) ≤ (ad / 2) * L ≤ 2 * ad * q via Nat.floor_le, giving ((d * m0 : ℕ) : ℝ) ≤ (c / 4) * q ^ 4 = (c / 4) * N. Take Real.log of hN_exp to get 2 + c / 4 ≤ (c * ad / 16) * L, use (s : ℝ) ≤ a * L + 1 (Nat.floor_le) and (ad / 2) * L - 1 ≤ (m0 : ℝ) (Nat.lt_floor_add_one), and conclude 2 * (s : ℝ) ≤ (c / 4) * (m0 : ℝ) by nlinarith. -/
lemma nikiforov_step_linear_bounds (d : ℕ) (c ad a : ℝ) (hc0 : 0 < c) (had : 0 < ad) (ha0 : 0 < a) (ha_lin : 2 * a ≤ c * ad / 16) (N m0 s : ℕ) (hN : 1 ≤ N) (hm0 : m0 = Nat.floor ((ad / 2) * Real.log (N : ℝ))) (hs : s = Nat.floor (a * Real.log (N : ℝ)) + 1) (hN_exp : Real.exp ((2 + c / 4) / (c * ad / 16)) ≤ (N : ℝ)) (hq3 : 8 * (d : ℝ) * ad / c ≤ (Real.exp (Real.log (N : ℝ) / 4)) ^ 3) : ((d * m0 : ℕ) : ℝ) ≤ (c / 4) * (N : ℝ) ∧ 2 * (s : ℝ) ≤ (c / 4) * (m0 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  set L : ℝ := Real.log (N : ℝ)
  have hL0 : 0 ≤ L := Real.log_nonneg hN1
  set q : ℝ := Real.exp (L / 4)
  have hqpos : 0 < q := Real.exp_pos (L / 4)
  have hq4 : q ^ 4 = (N : ℝ) := by
    calc q ^ 4 = Real.exp ((4 : ℕ) * (L / 4)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp L := by congr 1; push_cast; ring
      _ = (N : ℝ) := Real.exp_log hNpos
  have hLq : L ≤ 4 * q := by
    have h1 : L / 4 + 1 ≤ q := Real.add_one_le_exp (L / 4)
    linarith
  have hm0_le : (m0 : ℝ) ≤ (ad / 2) * L := by
    rw [hm0]
    exact Nat.floor_le (by positivity)
  have hdm0 : ((d * m0 : ℕ) : ℝ) ≤ (c / 4) * (N : ℝ) := by
    push_cast
    have hm0_q : (m0 : ℝ) ≤ 2 * ad * q := by nlinarith
    have h1 : (d : ℝ) * (m0 : ℝ) ≤ (d : ℝ) * (2 * ad * q) :=
      mul_le_mul_of_nonneg_left hm0_q (Nat.cast_nonneg d)
    have hq3' : 8 * (d : ℝ) * ad ≤ c * q ^ 3 := by
      have h := (div_le_iff₀ hc0).mp hq3
      linarith
    have h2 : (8 * (d : ℝ) * ad) * q ≤ (c * q ^ 3) * q :=
      mul_le_mul_of_nonneg_right hq3' (le_of_lt hqpos)
    have hq4' : (c * q ^ 3) * q = c * (N : ℝ) := by
      calc (c * q ^ 3) * q = c * q ^ 4 := by ring
        _ = c * (N : ℝ) := by rw [hq4]
    linarith
  have hsm0 : 2 * (s : ℝ) ≤ (c / 4) * (m0 : ℝ) := by
    have hlog_exp : (2 + c / 4) / (c * ad / 16) ≤ L := by
      have h := Real.log_le_log (Real.exp_pos _) hN_exp
      rwa [Real.log_exp] at h
    have hL_lb : 2 + c / 4 ≤ (c * ad / 16) * L := by
      have hpos : 0 < c * ad / 16 := by positivity
      have h := (div_le_iff₀ hpos).mp hlog_exp
      linarith
    have hs_le : (s : ℝ) ≤ a * L + 1 := by
      rw [hs]
      push_cast
      have h := Nat.floor_le (show 0 ≤ a * L by positivity)
      linarith
    have hm0_ge : (ad / 2) * L - 1 ≤ (m0 : ℝ) := by
      rw [hm0]
      have h := Nat.lt_floor_add_one ((ad / 2) * L)
      linarith
    have h2aL : 2 * a * L ≤ (c * ad / 16) * L :=
      mul_le_mul_of_nonneg_right ha_lin hL0
    nlinarith
  exact ⟨hdm0, hsm0⟩

/-- With L := Real.log (N : ℝ) ≥ 0 and q := Real.exp (L / 4) ≥ 1, q ^ 4 = N and L ≤ 4 * q, so (s : ℝ) ≤ a * L + 1 ≤ (4 * a + 1) * q. Since 8 / c > 1, Real.log ((8 / c) ^ s) = (s : ℝ) * Real.log (8 / c) ≤ (a * L + 1) * Real.log (8 / c) ≤ L / 4 + Real.log (8 / c) = Real.log (q * (8 / c)), so (8 / c) ^ s ≤ q * (8 / c) by Real.log_le_log_iff. Hence 2 * (s : ℝ) * (8 / c) ^ s ≤ (16 * (4 * a + 1) / c) * q ^ 2 ≤ q ^ 4 = N. Multiply by (c / 8) ^ s / 2 > 0. -/
lemma nikiforov_step_exp_bound (c a : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1 / 4) (ha0 : 0 < a) (ha_log : a * Real.log (8 / c) ≤ 1 / 4) (N s : ℕ) (hN : 1 ≤ N) (hs : s = Nat.floor (a * Real.log (N : ℝ)) + 1) (hq2 : 16 * (4 * a + 1) / c ≤ (Real.exp (Real.log (N : ℝ) / 4)) ^ 2) : (s : ℝ) ≤ ((N : ℝ) / 2) * (c / 8) ^ s := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  set L : ℝ := Real.log (N : ℝ)
  have hL0 : 0 ≤ L := Real.log_nonneg hN1
  set q : ℝ := Real.exp (L / 4)
  have hqpos : 0 < q := Real.exp_pos (L / 4)
  have hq_ge : L / 4 + 1 ≤ q := Real.add_one_le_exp (L / 4)
  have hLq : L ≤ 4 * q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hq4 : q ^ 4 = (N : ℝ) := by
    calc q ^ 4 = Real.exp ((4 : ℕ) * (L / 4)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp L := by congr 1; push_cast; ring
      _ = (N : ℝ) := Real.exp_log hNpos
  have hs_le : (s : ℝ) ≤ a * L + 1 := by
    rw [hs]
    push_cast
    have h := Nat.floor_le (show 0 ≤ a * L by positivity)
    linarith
  have hs_q : (s : ℝ) ≤ (4 * a + 1) * q := by nlinarith
  have h8c_gt1 : (1 : ℝ) < 8 / c := by
    rw [lt_div_iff₀ hc0]
    linarith
  have h8c_pos : 0 < 8 / c := by positivity
  have hlog8c_pos : 0 < Real.log (8 / c) := Real.log_pos h8c_gt1
  have hlog_pow : Real.log ((8 / c) ^ s) ≤ Real.log (q * (8 / c)) := by
    rw [Real.log_pow, Real.log_mul (ne_of_gt hqpos) (ne_of_gt h8c_pos), Real.log_exp]
    have h1 : (s : ℝ) * Real.log (8 / c) ≤ (a * L + 1) * Real.log (8 / c) :=
      mul_le_mul_of_nonneg_right hs_le (le_of_lt hlog8c_pos)
    have h2 : a * Real.log (8 / c) * L ≤ (1 / 4) * L :=
      mul_le_mul_of_nonneg_right ha_log hL0
    linarith
  have hpow_le : (8 / c) ^ s ≤ q * (8 / c) :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_pow
  have hmul_le : 2 * (s : ℝ) * (8 / c) ^ s ≤ (N : ℝ) := by
    have h1 : 2 * (s : ℝ) * (8 / c) ^ s ≤ 2 * ((4 * a + 1) * q) * (q * (8 / c)) := by
      have step1 : 2 * (s : ℝ) * (8 / c) ^ s ≤ 2 * (s : ℝ) * (q * (8 / c)) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have step2 : 2 * (s : ℝ) * (q * (8 / c)) ≤ 2 * ((4 * a + 1) * q) * (q * (8 / c)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h2 : 2 * ((4 * a + 1) * q) * (q * (8 / c)) = (16 * (4 * a + 1) / c) * q ^ 2 := by ring
    have h3 : (16 * (4 * a + 1) / c) * q ^ 2 ≤ q ^ 2 * q ^ 2 :=
      mul_le_mul_of_nonneg_right hq2 (sq_nonneg q)
    have h4 : q ^ 2 * q ^ 2 = (N : ℝ) := by
      calc q ^ 2 * q ^ 2 = q ^ 4 := by ring
        _ = (N : ℝ) := hq4
    linarith
  have hinv : (8 / c) ^ s * (c / 8) ^ s = 1 := by
    rw [← mul_pow]
    have h1 : (8 / c) * (c / 8) = 1 := by field_simp
    rw [h1, one_pow]
  calc (s : ℝ)
      = (s : ℝ) * ((8 / c) ^ s * (c / 8) ^ s) := by rw [hinv, mul_one]
    _ = (2 * (s : ℝ) * (8 / c) ^ s) * ((c / 8) ^ s / 2) := by ring
    _ ≤ (N : ℝ) * ((c / 8) ^ s / 2) := mul_le_mul_of_nonneg_right hmul_le (by positivity)
    _ = ((N : ℝ) / 2) * (c / 8) ^ s := by ring

/-- Obtain ⟨a, ha0, ha_lin, ha_log⟩ from nikiforov_step_const_a. Set K := max 1 (max (8 * (d : ℝ) * ad / c) (16 * (4 * a + 1) / c)) and N0 := max 1 (max (Nat.ceil (K ^ 4)) (Nat.ceil (Real.exp ((2 + c / 4) / (c * ad / 16))))). For N ≥ N0, witness m0 := Nat.floor ((ad / 2) * Real.log (N : ℝ)) and s := Nat.floor (a * Real.log (N : ℝ)) + 1, show K ≤ Real.exp (Real.log (N : ℝ) / 4), and apply nikiforov_step_linear_bounds and nikiforov_step_exp_bound. -/
lemma nikiforov_step_params (d : ℕ) (hd : 2 ≤ d) (c ad : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1 / 4) (had : 0 < ad) : ∃ a : ℝ, 0 < a ∧ ∀ᶠ N : ℕ in Filter.atTop, ∃ (m0 s : ℕ), (m0 : ℝ) ≤ ad * Real.log (N : ℝ) ∧ 1 ≤ N ∧ a * Real.log (N : ℝ) ≤ (s : ℝ) ∧ 1 ≤ s ∧ ((d * m0 : ℕ) : ℝ) ≤ (c / 4) * (N : ℝ) ∧ 2 * (s : ℝ) ≤ (c / 4) * (m0 : ℝ) ∧ (s : ℝ) ≤ ((N : ℝ) / 2) * (c / 8) ^ s := by
  have _ := hd
  obtain ⟨a, ha0, ha_lin, ha_log⟩ := nikiforov_step_const_a c ad hc0 hc1 had
  refine ⟨a, ha0, ?_⟩
  let K : ℝ := max 1 (max (8 * (d : ℝ) * ad / c) (16 * (4 * a + 1) / c))
  let N0 : ℕ := max 1 (max (Nat.ceil (K ^ 4)) (Nat.ceil (Real.exp ((2 + c / 4) / (c * ad / 16)))))
  rw [Filter.eventually_atTop]
  refine ⟨N0, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1_real
  have hNK4 : K ^ 4 ≤ (N : ℝ) := by
    have hle : Nat.ceil (K ^ 4) ≤ N :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have hN_exp : Real.exp ((2 + c / 4) / (c * ad / 16)) ≤ (N : ℝ) := by
    have hle : Nat.ceil (Real.exp ((2 + c / 4) / (c * ad / 16))) ≤ N :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  set q : ℝ := Real.exp (Real.log (N : ℝ) / 4)
  have hqpos : 0 < q := Real.exp_pos _
  have hq4 : q ^ 4 = (N : ℝ) := by
    calc q ^ 4 = Real.exp ((4 : ℕ) * (Real.log (N : ℝ) / 4)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (Real.log (N : ℝ)) := by congr 1; push_cast; ring
      _ = (N : ℝ) := Real.exp_log hNpos
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKq : K ≤ q := by
    by_contra hlt
    push_neg at hlt
    have hpow : q ^ 4 < K ^ 4 := pow_lt_pow_left₀ hlt (le_of_lt hqpos) (by norm_num)
    linarith
  have hq1 : 1 ≤ q := le_trans hK1 hKq
  have hq_le_q2 : q ≤ q ^ 2 := by nlinarith
  have hq2_le_q3 : q ^ 2 ≤ q ^ 3 := by
    have hsq : 0 ≤ q ^ 2 := sq_nonneg q
    nlinarith
  have hK_d : 8 * (d : ℝ) * ad / c ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK_a : 16 * (4 * a + 1) / c ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hq3 : 8 * (d : ℝ) * ad / c ≤ q ^ 3 := by linarith
  have hq2 : 16 * (4 * a + 1) / c ≤ q ^ 2 := by linarith
  let m0 : ℕ := Nat.floor ((ad / 2) * Real.log (N : ℝ))
  let s : ℕ := Nat.floor (a * Real.log (N : ℝ)) + 1
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1_real
  have hm0_le : (m0 : ℝ) ≤ ad * Real.log (N : ℝ) := by
    have hfl : (m0 : ℝ) ≤ (ad / 2) * Real.log (N : ℝ) := Nat.floor_le (by positivity)
    nlinarith
  have hs_ge : a * Real.log (N : ℝ) ≤ (s : ℝ) := by
    dsimp only [s]
    push_cast
    exact le_of_lt (Nat.lt_floor_add_one _)
  have hs1 : 1 ≤ s := by dsimp only [s]; omega
  obtain ⟨hdm0, hsm0⟩ :=
    nikiforov_step_linear_bounds d c ad a hc0 had ha0 ha_lin N m0 s hN1 rfl rfl hN_exp hq3
  have hexp := nikiforov_step_exp_bound c a hc0 hc1 ha0 ha_log N s hN1 rfl hq2
  exact ⟨m0, s, hm0_le, hN1, hs_ge, hs1, hdm0, hsm0, hexp⟩

/-- Let U := (Finset.univ : Finset (Fin m0 × Fin d)).image (fun p ↦ g0 p.1 p.2). Then U.card ≤ m0 * d = d * m0 and W.card = N - U.card, giving (N : ℝ) / 2 ≤ (W.card : ℝ). For each k : Fin m0, let Qk := Finset.univ.image (g0 k) (Qk.card = d by hg0_inj). Any R ∈ L.filter (fun R ↦ Qk ⊆ R) has R.card = d + 1, so (R \ Qk).card = 1; picking w ∈ R \ Qk gives R = insert w Qk (via Finset.eq_of_subset_of_card_le). Either w ∈ U or w ∈ W, so L.filter (fun R ↦ Qk ⊆ R) ⊆ U.image (fun w ↦ insert w Qk) ∪ (W.filter (fun w ↦ insert w Qk ∈ L)).image (fun w ↦ insert w Qk). Hence (L.filter (fun R ↦ Qk ⊆ R)).card ≤ U.card + (W.filter (fun w ↦ insert w Qk ∈ L)).card, giving (c / 4) * (W.card : ℝ) ≤ (c / 4) * (N : ℝ) ≤ ((W.filter (fun w ↦ insert w Qk ∈ L)).card : ℝ). Sum over k : Fin m0. -/
lemma nikiforov_extension_bipartite_bound (d N m0 : ℕ) (hd : 2 ≤ d) (hN : 1 ≤ N) (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1 / 4) (L : Finset (Finset (Fin N))) (hLsub : L ⊆ (Finset.univ : Finset (Fin N)).powersetCard (d + 1)) (g0 : Fin m0 → Fin d → Fin N) (hg0_inj : Function.Injective (fun p : Fin m0 × Fin d ↦ g0 p.1 p.2)) (hg0_deg : ∀ k : Fin m0, (c / 2) * (N : ℝ) < ((L.filter (fun R ↦ Finset.univ.image (g0 k) ⊆ R)).card : ℝ)) (hm0N : ((d * m0 : ℕ) : ℝ) ≤ (c / 4) * (N : ℝ)) (W : Finset (Fin N)) (hW : W = Finset.univ \ (Finset.univ : Finset (Fin m0 × Fin d)).image (fun p ↦ g0 p.1 p.2)) : (N : ℝ) / 2 ≤ (W.card : ℝ) ∧ (c / 4) * (m0 : ℝ) * (W.card : ℝ) ≤ ((((Finset.univ : Finset (Fin m0)) ×ˢ W).filter (fun kw ↦ insert kw.2 (Finset.univ.image (g0 kw.1)) ∈ L)).card : ℝ) := by
  have _ := hd
  have _ := hN
  set U : Finset (Fin N) := (Finset.univ : Finset (Fin m0 × Fin d)).image (fun p ↦ g0 p.1 p.2)
  have hU_card_nat : U.card ≤ d * m0 := by
    calc U.card
        ≤ (Finset.univ : Finset (Fin m0 × Fin d)).card := Finset.card_image_le
      _ = m0 * d := by simp [Fintype.card_prod]
      _ = d * m0 := Nat.mul_comm m0 d
  have hU_card_real : (U.card : ℝ) ≤ (c / 4) * (N : ℝ) := by
    have h1 : (U.card : ℝ) ≤ ((d * m0 : ℕ) : ℝ) := by exact_mod_cast hU_card_nat
    linarith
  have hWU_nat : W.card + U.card = N := by
    have hdisj : Disjoint W U := by
      rw [hW]
      exact Finset.sdiff_disjoint
    have hunion : W ∪ U = (Finset.univ : Finset (Fin N)) := by
      rw [hW]
      exact Finset.sdiff_union_of_subset (Finset.subset_univ U)
    calc W.card + U.card
        = (W ∪ U).card := (Finset.card_union_of_disjoint hdisj).symm
      _ = (Finset.univ : Finset (Fin N)).card := by rw [hunion]
      _ = N := by rw [Finset.card_univ, Fintype.card_fin]
  have hWU_real : (W.card : ℝ) + (U.card : ℝ) = (N : ℝ) := by exact_mod_cast hWU_nat
  have hW_le_N : (W.card : ℝ) ≤ (N : ℝ) := by
    have hU0 : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hW_lb : (N : ℝ) / 2 ≤ (W.card : ℝ) := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hper_k : ∀ k : Fin m0,
      (c / 4) * (W.card : ℝ) ≤
        ((W.filter (fun w ↦ insert w (Finset.univ.image (g0 k)) ∈ L)).card : ℝ) := by
    intro k
    set Qk : Finset (Fin N) := Finset.univ.image (g0 k)
    have hgk_inj : Function.Injective (g0 k) := by
      intro i1 i2 hEq
      have hpair : (k, i1) = (k, i2) := hg0_inj hEq
      exact congr_arg Prod.snd hpair
    have hQk_card : Qk.card = d := by
      dsimp only [Qk]
      rw [Finset.card_image_of_injective _ hgk_inj, Finset.card_univ, Fintype.card_fin]
    have hsub : L.filter (fun R ↦ Qk ⊆ R) ⊆
        U.image (fun w ↦ insert w Qk) ∪
          (W.filter (fun w ↦ insert w Qk ∈ L)).image (fun w ↦ insert w Qk) := by
      intro R hR
      rcases Finset.mem_filter.mp hR with ⟨hRL, hQkR⟩
      have hR_card : R.card = d + 1 := (Finset.mem_powersetCard.mp (hLsub hRL)).2
      have hsdiff_card : (R \ Qk).card = 1 := by
        rw [Finset.card_sdiff_of_subset hQkR, hR_card, hQk_card]
        omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hsdiff_card
      have hR_eq : insert w Qk = R := by
        have hunion : (R \ Qk) ∪ Qk = R := Finset.sdiff_union_of_subset hQkR
        rwa [hw, Finset.singleton_union] at hunion
      by_cases hwU : w ∈ U
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hwU, hR_eq⟩)
      · have hwW : w ∈ W := by
          rw [hW]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwU⟩
        have hwF : w ∈ W.filter (fun x ↦ insert x Qk ∈ L) :=
          Finset.mem_filter.mpr ⟨hwW, hR_eq.symm ▸ hRL⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hwF, hR_eq⟩)
    have hcard_nat : (L.filter (fun R ↦ Qk ⊆ R)).card ≤
        U.card + (W.filter (fun w ↦ insert w Qk ∈ L)).card := by
      calc (L.filter (fun R ↦ Qk ⊆ R)).card
          ≤ (U.image (fun w ↦ insert w Qk) ∪
              (W.filter (fun w ↦ insert w Qk ∈ L)).image (fun w ↦ insert w Qk)).card :=
            Finset.card_le_card hsub
        _ ≤ (U.image (fun w ↦ insert w Qk)).card +
              ((W.filter (fun w ↦ insert w Qk ∈ L)).image (fun w ↦ insert w Qk)).card :=
            Finset.card_union_le _ _
        _ ≤ U.card + (W.filter (fun w ↦ insert w Qk ∈ L)).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
    have hcard_real : ((L.filter (fun R ↦ Qk ⊆ R)).card : ℝ) ≤
        (U.card : ℝ) + ((W.filter (fun w ↦ insert w Qk ∈ L)).card : ℝ) := by
      exact_mod_cast hcard_nat
    have hdeg := hg0_deg k
    nlinarith
  have hsum_eq_nat :
      ∑ k : Fin m0, (W.filter (fun w ↦ insert w (Finset.univ.image (g0 k)) ∈ L)).card =
        (((Finset.univ : Finset (Fin m0)) ×ˢ W).filter
          (fun kw ↦ insert kw.2 (Finset.univ.image (g0 kw.1)) ∈ L)).card := by
    simp only [Finset.card_filter, Finset.sum_product]
  have hsum_eq_real :
      ∑ k : Fin m0, ((W.filter (fun w ↦ insert w (Finset.univ.image (g0 k)) ∈ L)).card : ℝ) =
        ((((Finset.univ : Finset (Fin m0)) ×ˢ W).filter
          (fun kw ↦ insert kw.2 (Finset.univ.image (g0 kw.1)) ∈ L)).card : ℝ) := by
    exact_mod_cast hsum_eq_nat
  have hF_lb : (c / 4) * (m0 : ℝ) * (W.card : ℝ) ≤
      ((((Finset.univ : Finset (Fin m0)) ×ˢ W).filter
        (fun kw ↦ insert kw.2 (Finset.univ.image (g0 kw.1)) ∈ L)).card : ℝ) := by
    calc (c / 4) * (m0 : ℝ) * (W.card : ℝ)
        = (m0 : ℝ) * ((c / 4) * (W.card : ℝ)) := by ring
      _ = ∑ _k : Fin m0, (c / 4) * (W.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ k : Fin m0, ((W.filter (fun w ↦ insert w (Finset.univ.image (g0 k)) ∈ L)).card : ℝ) :=
          Finset.sum_le_sum (fun k _ ↦ hper_k k)
      _ = ((((Finset.univ : Finset (Fin m0)) ×ˢ W).filter
            (fun kw ↦ insert kw.2 (Finset.univ.image (g0 kw.1)) ∈ L)).card : ℝ) := hsum_eq_real
  exact ⟨hW_lb, hF_lb⟩

/-- Pick T' ⊆ T with T'.card = s via Finset.exists_subset_card_eq hTcard. Use eS := (Finset.equivFinOfCardEq hScard).symm and eT := (Finset.equivFinOfCardEq hT'card).symm, and set g r := Fin.snoc (g0 (eS r).1) (eT r).1. Use Fin.lastCases on Fin (d + 1) indices to prove injectivity, Finset.univ.image (g r) = insert (eT r).1 (Finset.univ.image (g0 (eS r).1)) ∈ L, and cross-pair coverage. -/
lemma nikiforov_extend_cover (d N m0 s : ℕ) (L : Finset (Finset (Fin N))) (g0 : Fin m0 → Fin d → Fin N) (hg0_inj : Function.Injective (fun p : Fin m0 × Fin d ↦ g0 p.1 p.2)) (hg0_pair : ∀ i j : Fin d, i ≠ j → ∀ k1 k2 : Fin m0, ∃ R ∈ L, ({g0 k1 i, g0 k2 j} : Finset (Fin N)) ⊆ R) (S : Finset (Fin m0)) (hScard : S.card = s) (T : Finset (Fin N)) (hTcard : s ≤ T.card) (hTdisj : ∀ k : Fin m0, ∀ i : Fin d, g0 k i ∉ T) (hST : ∀ k ∈ S, ∀ w ∈ T, insert w (Finset.univ.image (g0 k)) ∈ L) : ∃ g : Fin s → Fin (d + 1) → Fin N, Function.Injective (fun p : Fin s × Fin (d + 1) ↦ g p.1 p.2) ∧ (∀ r : Fin s, Finset.univ.image (g r) ∈ L) ∧ (∀ i j : Fin (d + 1), i ≠ j → ∀ r1 r2 : Fin s, ∃ R ∈ L, ({g r1 i, g r2 j} : Finset (Fin N)) ⊆ R) := by
  obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hTcard
  let eS : Fin s ≃ S := (Finset.equivFinOfCardEq hScard).symm
  let eT : Fin s ≃ T' := (Finset.equivFinOfCardEq hT'card).symm
  let g : Fin s → Fin (d + 1) → Fin N :=
    fun r ↦ Fin.snoc (α := fun _ ↦ Fin N) (g0 (eS r).1) (eT r).1
  refine ⟨g, ?_, ?_, ?_⟩
  · rintro ⟨r1, i1⟩ ⟨r2, i2⟩ hEq
    dsimp only [g] at hEq
    induction i1 using Fin.lastCases with
    | last =>
      induction i2 using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last] at hEq
        have hr : r1 = r2 := eT.injective (Subtype.ext hEq)
        subst hr
        rfl
      | cast j2 =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
        exfalso
        exact hTdisj (eS r2).1 j2 (hEq ▸ hT'sub (eT r1).2)
    | cast j1 =>
      induction i2 using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
        exfalso
        exact hTdisj (eS r1).1 j1 (hEq.symm ▸ hT'sub (eT r2).2)
      | cast j2 =>
        simp only [Fin.snoc_castSucc] at hEq
        have hpair : ((eS r1).1, j1) = ((eS r2).1, j2) := hg0_inj hEq
        have hr : r1 = r2 := eS.injective (Subtype.ext (congr_arg Prod.fst hpair))
        have hj : j1 = j2 := congr_arg Prod.snd hpair
        subst hr
        subst hj
        rfl
  · intro r
    have himg : Finset.univ.image (g r) = insert (eT r).1 (Finset.univ.image (g0 (eS r).1)) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨i, rfl⟩
        induction i using Fin.lastCases with
        | last =>
          left
          simp [g]
        | cast j =>
          right
          exact ⟨j, by simp [g]⟩
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨Fin.last d, by simp [g]⟩
        · exact ⟨j.castSucc, by simp [g]⟩
    rw [himg]
    exact hST (eS r).1 (eS r).2 (eT r).1 (hT'sub (eT r).2)
  · intro i j hij r1 r2
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j' =>
        refine ⟨insert (eT r1).1 (Finset.univ.image (g0 (eS r2).1)),
          hST (eS r2).1 (eS r2).2 (eT r1).1 (hT'sub (eT r1).2), ?_⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · simp [g]
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j', Finset.mem_univ j', by simp [g]⟩)
    | cast i' =>
      induction j using Fin.lastCases with
      | last =>
        refine ⟨insert (eT r2).1 (Finset.univ.image (g0 (eS r1).1)),
          hST (eS r1).1 (eS r1).2 (eT r2).1 (hT'sub (eT r2).2), ?_⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i', Finset.mem_univ i', by simp [g]⟩)
        · simp [g]
      | cast j' =>
        have hi'j' : i' ≠ j' := fun h ↦ hij (congr_arg Fin.castSucc h)
        obtain ⟨R, hRL, hRsub⟩ := hg0_pair i' j' hi'j' (eS r1).1 (eS r2).1
        refine ⟨R, hRL, ?_⟩
        simpa [g] using hRsub

/-- Nat.le_induction on hd : 2 ≤ d, combining nikiforov_2008_cover_base in the base case and nikiforov_step_params, nikiforov_clean_hypergraph, IH at c / 2, Fin.castLE (m0 ≤ s0 from (m0 : ℝ) ≤ ad * Real.log N ≤ (s0 : ℝ)), nikiforov_extension_bipartite_bound, nikiforov_bipartite_kst, and nikiforov_extend_cover in the inductive step. -/
lemma nikiforov_2008_cover (d : ℕ) (hd : 2 ≤ d) : ∀ c : ℝ, 0 < c → c ≤ 1 / 4 → ∃ a : ℝ, 0 < a ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ M : Finset (Finset (Fin N)), M ⊆ (Finset.univ : Finset (Fin N)).powersetCard d → c * (N : ℝ) ^ d ≤ (M.card : ℝ) → ∃ (s : ℕ) (g : Fin s → Fin d → Fin N), a * Real.log (N : ℝ) ≤ (s : ℝ) ∧ 1 ≤ s ∧ Function.Injective (fun p : Fin s × Fin d ↦ g p.1 p.2) ∧ (∀ k : Fin s, Finset.univ.image (g k) ∈ M) ∧ (∀ i j : Fin d, i ≠ j → ∀ k1 k2 : Fin s, ∃ R ∈ M, ({g k1 i, g k2 j} : Finset (Fin N)) ⊆ R) := by
  induction d, hd using Nat.le_induction with
  | base =>
    exact nikiforov_2008_cover_base
  | succ d hd ih =>
    intro c hc0 hc1
    obtain ⟨ad, had0, hIH_ev⟩ := ih (c / 2) (by linarith) (by linarith)
    obtain ⟨a, ha0, hparams_ev⟩ := nikiforov_step_params d hd c ad hc0 hc1 had0
    refine ⟨a, ha0, ?_⟩
    filter_upwards [hIH_ev, hparams_ev] with N hIH hparams
    intro M hMsub hMcard
    obtain ⟨m0, s, hm0_le, hN1, hs_ge, hs1, hdm0, hsm0, hexp⟩ := hparams
    obtain ⟨L, hLsubM, _, hShcard, hLdeg⟩ :=
      nikiforov_clean_hypergraph d N hd c hc0 M hMsub hMcard
    let Sh : Finset (Finset (Fin N)) :=
      ((Finset.univ : Finset (Fin N)).powersetCard d).filter (fun Q ↦ ∃ R ∈ L, Q ⊆ R)
    obtain ⟨s0, g0_full, hs0_ge, _, hg0_full_inj, hg0_full_mem, hg0_full_pair⟩ :=
      hIH Sh (Finset.filter_subset _ _) hShcard
    have hm0_le_s0 : m0 ≤ s0 := by
      have hreal : (m0 : ℝ) ≤ (s0 : ℝ) := le_trans hm0_le hs0_ge
      exact_mod_cast hreal
    let g0 : Fin m0 → Fin d → Fin N := fun k i ↦ g0_full (Fin.castLE hm0_le_s0 k) i
    have hg0_inj : Function.Injective (fun p : Fin m0 × Fin d ↦ g0 p.1 p.2) := by
      rintro ⟨k1, i1⟩ ⟨k2, i2⟩ hEq
      have hpair : (Fin.castLE hm0_le_s0 k1, i1) = (Fin.castLE hm0_le_s0 k2, i2) :=
        hg0_full_inj hEq
      have hk : k1 = k2 := Fin.castLE_injective hm0_le_s0 (congr_arg Prod.fst hpair)
      have hi : i1 = i2 := congr_arg Prod.snd hpair
      subst hk
      subst hi
      rfl
    have hg0_deg : ∀ k : Fin m0,
        (c / 2) * (N : ℝ) < ((L.filter (fun R ↦ Finset.univ.image (g0 k) ⊆ R)).card : ℝ) := by
      intro k
      have hmem : Finset.univ.image (g0 k) ∈ Sh := hg0_full_mem (Fin.castLE hm0_le_s0 k)
      rcases Finset.mem_filter.mp hmem with ⟨hUd, hexR⟩
      exact hLdeg _ hUd hexR
    have hg0_pair : ∀ i j : Fin d, i ≠ j → ∀ k1 k2 : Fin m0,
        ∃ R ∈ L, ({g0 k1 i, g0 k2 j} : Finset (Fin N)) ⊆ R := by
      intro i j hij k1 k2
      obtain ⟨Q, hQSh, hsubQ⟩ :=
        hg0_full_pair i j hij (Fin.castLE hm0_le_s0 k1) (Fin.castLE hm0_le_s0 k2)
      obtain ⟨R, hRL, hQR⟩ := (Finset.mem_filter.mp hQSh).2
      exact ⟨R, hRL, hsubQ.trans hQR⟩
    let W : Finset (Fin N) :=
      Finset.univ \ (Finset.univ : Finset (Fin m0 × Fin d)).image (fun p ↦ g0 p.1 p.2)
    let F : Finset (Fin m0 × Fin N) :=
      ((Finset.univ : Finset (Fin m0)) ×ˢ W).filter
        (fun kw ↦ insert kw.2 (Finset.univ.image (g0 kw.1)) ∈ L)
    obtain ⟨hW_lb, hF_lb⟩ := nikiforov_extension_bipartite_bound d N m0 hd hN1 c hc0 hc1 L
      (hLsubM.trans hMsub) g0 hg0_inj hg0_deg hdm0 W rfl
    obtain ⟨S, T, hScard, hTsubW, hTcard_real, hST_F⟩ :=
      nikiforov_bipartite_kst m0 N s W F (Finset.filter_subset _ _) c hc0 hc1 hs1 hsm0 hF_lb
    have hTcard : s ≤ T.card := by
      have hreal : (s : ℝ) ≤ (T.card : ℝ) := by
        calc (s : ℝ)
            ≤ ((N : ℝ) / 2) * (c / 8) ^ s := hexp
          _ ≤ (W.card : ℝ) * (c / 8) ^ s :=
              mul_le_mul_of_nonneg_right hW_lb (by positivity)
          _ ≤ (T.card : ℝ) := hTcard_real
      exact_mod_cast hreal
    have hTdisj : ∀ k : Fin m0, ∀ i : Fin d, g0 k i ∉ T := by
      intro k i hmemT
      have hmemW : g0 k i ∈ W := hTsubW hmemT
      exact (Finset.mem_sdiff.mp hmemW).2
        (Finset.mem_image.mpr ⟨(k, i), Finset.mem_univ _, rfl⟩)
    have hST : ∀ k ∈ S, ∀ w ∈ T, insert w (Finset.univ.image (g0 k)) ∈ L := by
      intro k hk w hw
      exact (Finset.mem_filter.mp (hST_F k hk w hw)).2
    obtain ⟨g, hg_inj, hg_memL, hg_pairL⟩ :=
      nikiforov_extend_cover d N m0 s L g0 hg0_inj hg0_pair S hScard T hTcard hTdisj hST
    refine ⟨s, g, hs_ge, hs1, hg_inj, fun k ↦ hLsubM (hg_memL k), ?_⟩
    intro i j hij k1 k2
    obtain ⟨R, hRL, hRsub⟩ := hg_pairL i j hij k1 k2
    exact ⟨R, hLsubM hRL, hRsub⟩

/-- Given ε > 0, apply nikiforov_2008_cover d hd (min ε (1 / 4)) to M := ((Finset.univ : Finset (Fin N)).powersetCard d).filter (fun S ↦ S.powersetCard 2 ⊆ H) and set V i := Finset.univ.image (fun k ↦ g k i). Use ((1 : ℝ) / ((2 : ℝ) - 1)) = 1 and Real.rpow_one. -/
lemma nikiforov_2008_graphs : ∀ d : ℕ, 2 ≤ d → Erdos161.Spec.HypergraphNikiforovAt 2 d := by
  intro d hd ε hε
  let c : ℝ := min ε (1 / 4)
  have hc0 : 0 < c := lt_min hε (by norm_num)
  have hc1 : c ≤ 1 / 4 := min_le_right _ _
  have hcle : c ≤ ε := min_le_left _ _
  obtain ⟨a, ha0, hcov⟩ := nikiforov_2008_cover d hd c hc0 hc1
  refine ⟨a, ha0, ?_⟩
  filter_upwards [hcov] with N hN
  intro H _ hHcard
  let M : Finset (Finset (Fin N)) :=
    ((Finset.univ : Finset (Fin N)).powersetCard d).filter (fun S ↦ S.powersetCard 2 ⊆ H)
  have hMsub : M ⊆ (Finset.univ : Finset (Fin N)).powersetCard d := Finset.filter_subset _ _
  have hMcard : c * (N : ℝ) ^ d ≤ (M.card : ℝ) := by
    have hpow : (0 : ℝ) ≤ (N : ℝ) ^ d := by positivity
    calc c * (N : ℝ) ^ d
        ≤ ε * (N : ℝ) ^ d := mul_le_mul_of_nonneg_right hcle hpow
      _ ≤ (M.card : ℝ) := hHcard
  obtain ⟨s, g, hs_ge, _, hg_inj, _, hg_pair⟩ := hN M hMsub hMcard
  let V : Fin d → Finset (Fin N) := fun i ↦ (Finset.univ : Finset (Fin s)).image (fun k ↦ g k i)
  refine ⟨s, V, ?_, ?_, ?_, ?_⟩
  · have hexp : ((1 : ℝ) / (((2 : ℕ) : ℝ) - 1)) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
    exact hs_ge
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rcases Finset.mem_image.mp hxi with ⟨k1, -, rfl⟩
    rcases Finset.mem_image.mp hxj with ⟨k2, -, heq⟩
    have hpair : (k2, j) = (k1, i) := hg_inj heq
    exact hij (congr_arg Prod.snd hpair).symm
  · intro i
    have hinj_i : Function.Injective (fun k : Fin s ↦ g k i) := by
      intro k1 k2 heq
      exact congr_arg Prod.fst (hg_inj (a₁ := (k1, i)) (a₂ := (k2, i)) heq)
    dsimp only [V]
    rw [Finset.card_image_of_injective _ hinj_i, Finset.card_univ, Fintype.card_fin]
  · intro e he_card he_in he_cross
    rw [Finset.card_eq_two] at he_card
    rcases he_card with ⟨x, y, hxy, rfl⟩
    obtain ⟨i, hxi⟩ := he_in x (by simp)
    obtain ⟨j, hyj⟩ := he_in y (by simp)
    have hij : i ≠ j := by
      rintro rfl
      exact hxy (he_cross i x (by simp) y (by simp) hxi hyj)
    rcases Finset.mem_image.mp hxi with ⟨k1, -, rfl⟩
    rcases Finset.mem_image.mp hyj with ⟨k2, -, rfl⟩
    obtain ⟨R, hRM, hRsub⟩ := hg_pair i j hij k1 k2
    have hRpow : R.powersetCard 2 ⊆ H := (Finset.mem_filter.mp hRM).2
    apply hRpow
    rw [Finset.mem_powersetCard]
    exact ⟨hRsub, Finset.card_pair hxy⟩

/-- Set ε0 := min ε (1 / 2) (4 / ε0 ≥ 8 > 1) and c := ((1 : ℝ) / ((16 * 4 ^ t : ℝ) * Real.log (4 / ε0))) ^ ((1 : ℝ) / ((t : ℝ) - 1)) > 0. For large N (where 1 ≤ c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1))), set m := Nat.floor (c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1))) + 1 so 1 ≤ m, c * (Real.log N)^(1/(t-1)) ≤ (m : ℝ) (Nat.lt_floor_add_one), and m ≤ 2 * c * (Real.log N)^(1/(t-1)), giving (4 * 2 ^ t : ℝ) * (m : ℝ) ^ (t - 1) * Real.log (4 / ε0) ≤ Real.log N. Note S ∈ univ.powersetCard t has S.powersetCard t = {S}, apply Erdos161.CFS08.erdos_1964_complete_partite t (by omega) to H, and verify every cross-t-edge hits all t parts by pigeonhole (e = Finset.univ.biUnion (fun i ↦ e ∩ V i)). -/
lemma erdos_1964_diagonal_nikiforov : ∀ t : ℕ, 2 ≤ t → Erdos161.Spec.HypergraphNikiforovAt t t := by
  intro t ht ε hε
  let ε0 : ℝ := min ε (1 / 2)
  have hε0_pos : 0 < ε0 := lt_min hε (by norm_num)
  have hε0_half : ε0 ≤ 1 / 2 := min_le_right _ _
  have hε0_le1 : ε0 ≤ 1 := by linarith
  have hε0_le_ε : ε0 ≤ ε := min_le_left _ _
  have h4ε0_ge2 : (2 : ℝ) ≤ 4 / ε0 := by
    rw [le_div_iff₀ hε0_pos]
    linarith
  have h4ε0_gt1 : (1 : ℝ) < 4 / ε0 := by linarith
  have hlog4_pos : 0 < Real.log (4 / ε0) := Real.log_pos h4ε0_gt1
  have ht_sub_pos : (0 : ℝ) < (t : ℝ) - 1 := by
    have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have ht_cast_sub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  let p : ℝ := (1 : ℝ) / ((t : ℝ) - 1)
  have hp_pos : 0 < p := by positivity
  have hp_mul : p * ((t - 1 : ℕ) : ℝ) = 1 := by
    dsimp only [p]
    rw [ht_cast_sub]
    field_simp
  have hrpow_cancel : ∀ y : ℝ, 0 ≤ y → (y ^ p) ^ (t - 1) = y := by
    intro y hy
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy, hp_mul, Real.rpow_one]
  let B : ℝ := (16 * (4 : ℝ) ^ t) * Real.log (4 / ε0)
  have hB_pos : 0 < B := by positivity
  let c : ℝ := (1 / B) ^ p
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) p
  refine ⟨c, hc_pos, ?_⟩
  let N0 : ℕ := max 1 (Nat.ceil (Real.exp B))
  rw [Filter.eventually_atTop]
  refine ⟨N0, fun N hN H hHsub hHcard_filt ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_exp : Real.exp B ≤ (N : ℝ) := by
    have hle : Nat.ceil (Real.exp B) ≤ N := le_trans (le_max_right _ _) hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  let L : ℝ := Real.log (N : ℝ)
  have hB_le_L : B ≤ L := by
    have h := Real.log_le_log (Real.exp_pos B) hN_exp
    rwa [Real.log_exp] at h
  have hL_pos : 0 < L := lt_of_lt_of_le hB_pos hB_le_L
  let x : ℝ := c * L ^ p
  have hx_ge1 : (1 : ℝ) ≤ x := by
    have h1 : c * B ^ p = 1 := by
      dsimp only [c]
      rw [← Real.mul_rpow (by positivity) (by positivity), one_div_mul_cancel (ne_of_gt hB_pos),
        Real.one_rpow]
    have h2 : B ^ p ≤ L ^ p := Real.rpow_le_rpow (le_of_lt hB_pos) hB_le_L (le_of_lt hp_pos)
    calc (1 : ℝ)
        = c * B ^ p := h1.symm
      _ ≤ c * L ^ p := mul_le_mul_of_nonneg_left h2 (le_of_lt hc_pos)
  let m : ℕ := Nat.floor x + 1
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hm_ge : x ≤ (m : ℝ) := by
    dsimp only [m]
    push_cast
    exact le_of_lt (Nat.lt_floor_add_one x)
  have hm_le : (m : ℝ) ≤ 2 * x := by
    have hfl : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by linarith)
    dsimp only [m]
    push_cast
    linarith
  have hNpow : (4 / ε0) ^ ((4 * 2 ^ t : ℕ) * m ^ (t - 1)) ≤ (N : ℝ) := by
    have hlog_le : Real.log ((4 / ε0) ^ ((4 * 2 ^ t : ℕ) * m ^ (t - 1))) ≤ L := by
      rw [Real.log_pow]
      have hcast : (((4 * 2 ^ t : ℕ) * m ^ (t - 1) : ℕ) : ℝ) =
          (4 * (2 : ℝ) ^ t) * (m : ℝ) ^ (t - 1) := by
        push_cast
        ring
      rw [hcast]
      have hmpow : (m : ℝ) ^ (t - 1) ≤ (2 : ℝ) ^ (t - 1) * (1 / B) * L := by
        calc (m : ℝ) ^ (t - 1)
            ≤ (2 * x) ^ (t - 1) := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le (t - 1)
          _ = (2 : ℝ) ^ (t - 1) * c ^ (t - 1) * (L ^ p) ^ (t - 1) := by
              dsimp only [x]
              rw [mul_pow, mul_pow]
              ring
          _ = (2 : ℝ) ^ (t - 1) * (1 / B) * L := by
              rw [hrpow_cancel (1 / B) (by positivity), hrpow_cancel L (le_of_lt hL_pos)]
      have hpow2 : (2 : ℝ) ^ t * (2 : ℝ) ^ (t - 1) ≤ (4 : ℝ) ^ t := by
        have hle : (2 : ℝ) ^ (t - 1) ≤ (2 : ℝ) ^ t :=
          pow_le_pow_right₀ (by norm_num) (Nat.sub_le t 1)
        calc (2 : ℝ) ^ t * (2 : ℝ) ^ (t - 1)
            ≤ (2 : ℝ) ^ t * (2 : ℝ) ^ t := mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (2 * 2 : ℝ) ^ t := (mul_pow 2 2 t).symm
          _ = (4 : ℝ) ^ t := by norm_num
      have hcoeff : (4 * (2 : ℝ) ^ t) * ((2 : ℝ) ^ (t - 1) * (1 / B) * L) * Real.log (4 / ε0) ≤ L := by
        have hstep : (4 * (2 : ℝ) ^ t) * (2 : ℝ) ^ (t - 1) ≤ 16 * (4 : ℝ) ^ t := by
          have h4pos : (0 : ℝ) ≤ (4 : ℝ) ^ t := by positivity
          nlinarith
        have hcancel : (16 * (4 : ℝ) ^ t) * (1 / B) * Real.log (4 / ε0) = 1 := by
          dsimp only [B]
          field_simp
        have hfac : 0 ≤ (1 / B) * L * Real.log (4 / ε0) := by positivity
        calc (4 * (2 : ℝ) ^ t) * ((2 : ℝ) ^ (t - 1) * (1 / B) * L) * Real.log (4 / ε0)
            = ((4 * (2 : ℝ) ^ t) * (2 : ℝ) ^ (t - 1)) * ((1 / B) * L * Real.log (4 / ε0)) := by ring
          _ ≤ (16 * (4 : ℝ) ^ t) * ((1 / B) * L * Real.log (4 / ε0)) :=
              mul_le_mul_of_nonneg_right hstep hfac
          _ = ((16 * (4 : ℝ) ^ t) * (1 / B) * Real.log (4 / ε0)) * L := by ring
          _ = 1 * L := by rw [hcancel]
          _ = L := one_mul L
      calc (4 * (2 : ℝ) ^ t) * (m : ℝ) ^ (t - 1) * Real.log (4 / ε0)
          ≤ (4 * (2 : ℝ) ^ t) * ((2 : ℝ) ^ (t - 1) * (1 / B) * L) * Real.log (4 / ε0) := by
            have h1 : (4 * (2 : ℝ) ^ t) * (m : ℝ) ^ (t - 1) ≤
                (4 * (2 : ℝ) ^ t) * ((2 : ℝ) ^ (t - 1) * (1 / B) * L) :=
              mul_le_mul_of_nonneg_left hmpow (by positivity)
            exact mul_le_mul_of_nonneg_right h1 (le_of_lt hlog4_pos)
        _ ≤ L := hcoeff
    exact (Real.log_le_log_iff (by positivity) hN_pos).mp hlog_le
  have hmN : 4 * (m : ℝ) ≤ ε0 * (N : ℝ) := by
    have hm_le_pow : (m : ℝ) ≤ (4 / ε0) ^ m := by
      have hm2 : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
      have hm2_real : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hm2
      exact hm2_real.trans (pow_le_pow_left₀ (by norm_num) h4ε0_ge2 m)
    have hexp_le : m + 1 ≤ (4 * 2 ^ t : ℕ) * m ^ (t - 1) := by
      have h2t : 4 ≤ 2 ^ t := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
      have hmt : m ≤ m ^ (t - 1) := Nat.le_self_pow (by omega : t - 1 ≠ 0) m
      calc m + 1
          ≤ 2 * m := by omega
        _ ≤ (4 * 2 ^ t) * m := Nat.mul_le_mul_right m (by omega)
        _ ≤ (4 * 2 ^ t) * m ^ (t - 1) := Nat.mul_le_mul_left _ hmt
    have hdiv_le : (4 / ε0) * (m : ℝ) ≤ (N : ℝ) := by
      calc (4 / ε0) * (m : ℝ)
          ≤ (4 / ε0) * (4 / ε0) ^ m := mul_le_mul_of_nonneg_left hm_le_pow (by positivity)
        _ = (4 / ε0) ^ (m + 1) := (pow_succ' (4 / ε0) m).symm
        _ ≤ (4 / ε0) ^ ((4 * 2 ^ t : ℕ) * m ^ (t - 1)) :=
            pow_le_pow_right₀ (le_of_lt h4ε0_gt1) hexp_le
        _ ≤ (N : ℝ) := hNpow
    have hmul := mul_le_mul_of_nonneg_left hdiv_le (le_of_lt hε0_pos)
    have hlhs : ε0 * ((4 / ε0) * (m : ℝ)) = 4 * (m : ℝ) := by field_simp
    linarith
  have hfilt_eq : ((Finset.univ : Finset (Fin N)).powersetCard t).filter
      (fun S ↦ S.powersetCard t ⊆ H) = H := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hScard, hSpow⟩
      exact hSpow (Finset.mem_powersetCard.mpr ⟨Finset.Subset.rfl, hScard⟩)
    · intro hSH
      have hScard : S.card = t := (Finset.mem_powersetCard.mp (hHsub hSH)).2
      refine ⟨hScard, fun e he ↦ ?_⟩
      rcases Finset.mem_powersetCard.mp he with ⟨heS, hecard⟩
      have heq : e = S := Finset.eq_of_subset_of_card_le heS (by omega)
      exact heq ▸ hSH
  have hHcard : ε0 * (N : ℝ) ^ t ≤ (H.card : ℝ) := by
    rw [hfilt_eq] at hHcard_filt
    have hpow : (0 : ℝ) ≤ (N : ℝ) ^ t := by positivity
    calc ε0 * (N : ℝ) ^ t
        ≤ ε * (N : ℝ) ^ t := mul_le_mul_of_nonneg_right hε0_le_ε hpow
      _ ≤ (H.card : ℝ) := hHcard_filt
  obtain ⟨V, hVdisj, hVcard, hVmem⟩ :=
    Erdos161.CFS08.erdos_1964_complete_partite t (by omega) m N hm1 ε0 hε0_pos hε0_le1
      hmN hNpow H hHsub hHcard
  refine ⟨m, V, hm_ge, hVdisj, hVcard, ?_⟩
  intro e he_card he_in he_cross
  have hle1 : ∀ i : Fin t, (e ∩ V i).card ≤ 1 := by
    intro i
    rw [Finset.card_le_one]
    intro x hx y hy
    rcases Finset.mem_inter.mp hx with ⟨hxe, hxV⟩
    rcases Finset.mem_inter.mp hy with ⟨hye, hyV⟩
    exact he_cross i x hxe y hye hxV hyV
  have he_union : e = Finset.univ.biUnion (fun i : Fin t ↦ e ∩ V i) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · intro hxe
      obtain ⟨i, hxV⟩ := he_in x hxe
      exact ⟨i, hxe, hxV⟩
    · rintro ⟨_, hxe, _⟩
      exact hxe
  have hdisj_inter : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint
      (fun i : Fin t ↦ e ∩ V i) := by
    intro i _ j _ hij
    exact (hVdisj i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
  have hsum_card : ∑ i : Fin t, (e ∩ V i).card = t := by
    rw [← Finset.card_biUnion hdisj_inter, ← he_union, he_card]
  have hex : ∀ i : Fin t, ∃ x : Fin N, x ∈ e ∩ V i := by
    intro i
    apply Finset.card_pos.mp
    by_contra hnot
    have hzero : (e ∩ V i).card = 0 := by omega
    have hlt : ∑ j : Fin t, (e ∩ V j).card < ∑ _j : Fin t, 1 := by
      refine Finset.sum_lt_sum (fun j _ ↦ hle1 j) ⟨i, Finset.mem_univ i, ?_⟩
      omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
    omega
  let f : Fin t → Fin N := fun i ↦ Classical.choose (hex i)
  have hf_mem : ∀ i : Fin t, f i ∈ e ∩ V i := fun i ↦ Classical.choose_spec (hex i)
  have himg : Finset.image f Finset.univ = e := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (Finset.mem_inter.mp (hf_mem i)).1
    · intro hxe
      obtain ⟨i, hxV⟩ := he_in x hxe
      rcases Finset.mem_inter.mp (hf_mem i) with ⟨hfe, hfV⟩
      exact ⟨i, he_cross i (f i) hfe x hxe hfV hxV⟩
  rw [← himg]
  exact hVmem f (fun i ↦ (Finset.mem_inter.mp (hf_mem i)).2)

/-- Induction on k ≤ t proving ((d : ℝ) ^ k) * (1 - ((k * t : ℕ) : ℝ) / (d : ℝ)) ≤ ((Nat.descFactorial d k : ℕ) : ℝ), then specialize to k = t and apply hdt. -/
lemma falling_prod_gt_one_sub (t d : ℕ) (ht : 2 ≤ t) (htd : t ≤ d) (α : ℝ) (hα : 0 < α) (hdt : ((t * t : ℕ) : ℝ) / (d : ℝ) < α) : (1 - α) * ((d : ℝ) ^ t) < ((Nat.descFactorial d t : ℕ) : ℝ) := by
  have _ := hα
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast (show 0 < d by omega)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hind : ∀ k : ℕ, k ≤ t → ((d : ℝ) ^ k) * (1 - ((k * t : ℕ) : ℝ) / (d : ℝ)) ≤ ((Nat.descFactorial d k : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hkt
      have hk_le_t : k ≤ t := Nat.le_of_succ_le hkt
      have hk_le_d : k ≤ d := le_trans hk_le_t htd
      have hih := ih hk_le_t
      have hdk_nonneg : (0 : ℝ) ≤ (d : ℝ) - (k : ℝ) := by
        have : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk_le_d
        linarith
      have hstep : (d : ℝ) * (1 - (((k + 1) * t : ℕ) : ℝ) / (d : ℝ)) ≤ ((d : ℝ) - (k : ℝ)) * (1 - ((k * t : ℕ) : ℝ) / (d : ℝ)) := by
        have hkt_real : (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast hk_le_t
        have hnonneg : (0 : ℝ) ≤ (k : ℝ) * (k : ℝ) * (t : ℝ) / (d : ℝ) := by positivity
        push_cast
        have h1 : (d : ℝ) * (1 - ((k : ℝ) + 1) * (t : ℝ) / (d : ℝ)) = (d : ℝ) - ((k : ℝ) + 1) * (t : ℝ) := by
          field_simp [hd_ne]
        have h2 : ((d : ℝ) - (k : ℝ)) * (1 - (k : ℝ) * (t : ℝ) / (d : ℝ)) = (d : ℝ) - (k : ℝ) - (k : ℝ) * (t : ℝ) + (k : ℝ) * (k : ℝ) * (t : ℝ) / (d : ℝ) := by
          field_simp [hd_ne]
          ring
        linarith
      calc ((d : ℝ) ^ (k + 1)) * (1 - (((k + 1) * t : ℕ) : ℝ) / (d : ℝ))
          = ((d : ℝ) ^ k) * ((d : ℝ) * (1 - (((k + 1) * t : ℕ) : ℝ) / (d : ℝ))) := by
              rw [pow_succ]; ring
        _ ≤ ((d : ℝ) ^ k) * (((d : ℝ) - (k : ℝ)) * (1 - ((k * t : ℕ) : ℝ) / (d : ℝ))) := by
              exact mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = ((d : ℝ) - (k : ℝ)) * (((d : ℝ) ^ k) * (1 - ((k * t : ℕ) : ℝ) / (d : ℝ))) := by ring
        _ ≤ ((d : ℝ) - (k : ℝ)) * ((Nat.descFactorial d k : ℕ) : ℝ) := by
              exact mul_le_mul_of_nonneg_left hih hdk_nonneg
        _ = ((Nat.descFactorial d (k + 1) : ℕ) : ℝ) := by
              rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hk_le_d]
  have hspec := hind t le_rfl
  have hpow_pos : (0 : ℝ) < (d : ℝ) ^ t := pow_pos hd_pos t
  have h1 : (1 - α) * ((d : ℝ) ^ t) < (1 - ((t * t : ℕ) : ℝ) / (d : ℝ)) * ((d : ℝ) ^ t) := by
    exact mul_lt_mul_of_pos_right (by linarith) hpow_pos
  linarith

/-- First part by Finset.card_biUnion. Second part by induction on d generalizing t (V' := fun i : Fin d ↦ V (Fin.castSucc i) and W := V (Fin.last d), disjoint from X' := Finset.univ.biUnion V'): for t = 0, both sides are 1; for t = k + 1, partition cross-(k + 1)-edges of X' ∪ W according to Disjoint e W (d.choose (k + 1) * m ^ (k + 1) edges in X') vs ¬ Disjoint e W (e ∩ W = {w} and e \ W is a cross-k-edge of X', bijecting with (cross_k(X') ×ˢ W) via p ↦ insert p.2 p.1 of size d.choose k * m ^ k * m = d.choose k * m ^ (k + 1)), and conclude by Nat.choose_succ_succ. -/
lemma complete_partite_cross_card (N t d m : ℕ) (V : Fin d → Finset (Fin N)) (hdisj : ∀ i j : Fin d, i ≠ j → Disjoint (V i) (V j)) (hcard : ∀ i : Fin d, (V i).card = m) : (Finset.univ.biUnion V).card = d * m ∧ (((Finset.univ.biUnion V).powersetCard t).filter (fun e ↦ ∀ i : Fin d, ∀ x ∈ e, ∀ y ∈ e, x ∈ V i → y ∈ V i → x = y)).card = d.choose t * m ^ t := by
  constructor
  · have hpair : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint V :=
      fun i _ j _ hij ↦ hdisj i j hij
    rw [Finset.card_biUnion hpair]
    simp [hcard]
  · induction d generalizing t with
    | zero =>
      have hX : (Finset.univ.biUnion V : Finset (Fin N)) = ∅ := by simp
      rw [hX]
      cases t with
      | zero => simp
      | succ k => simp
    | succ d ih =>
      let V' : Fin d → Finset (Fin N) := fun i ↦ V i.castSucc
      let W : Finset (Fin N) := V (Fin.last d)
      let X' : Finset (Fin N) := Finset.univ.biUnion V'
      let X : Finset (Fin N) := Finset.univ.biUnion V
      have hdisj' : ∀ i j : Fin d, i ≠ j → Disjoint (V' i) (V' j) :=
        fun i j hij ↦ hdisj i.castSucc j.castSucc (fun h ↦ hij (Fin.castSucc_injective d h))
      have hcard' : ∀ i : Fin d, (V' i).card = m := fun i ↦ hcard i.castSucc
      have hWcard : W.card = m := hcard (Fin.last d)
      have hX_eq : X = X' ∪ W := by
        ext x
        simp only [X, X', W, V', Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hxi⟩
          refine Fin.lastCases ?_ ?_ i hxi
          · intro hxW
            exact Or.inr hxW
          · intro j hxj
            exact Or.inl ⟨j, hxj⟩
        · rintro (⟨j, hxj⟩ | hxW)
          · exact ⟨j.castSucc, hxj⟩
          · exact ⟨Fin.last d, hxW⟩
      have hX'W_disj : Disjoint X' W := by
        rw [Finset.disjoint_biUnion_left]
        intro i _
        exact hdisj i.castSucc (Fin.last d) (Fin.castSucc_ne_last i)
      cases t with
      | zero =>
        have hfilt : ((X.powersetCard 0).filter
            (fun e ↦ ∀ i : Fin (d + 1), ∀ x ∈ e, ∀ y ∈ e, x ∈ V i → y ∈ V i → x = y)) = {∅} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨_, rfl⟩, _⟩
            rfl
          · rintro rfl
            exact ⟨⟨Finset.empty_subset _, rfl⟩, fun _ _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
        change (((X.powersetCard 0).filter
          (fun e ↦ ∀ i : Fin (d + 1), ∀ x ∈ e, ∀ y ∈ e, x ∈ V i → y ∈ V i → x = y)).card) =
          (d + 1).choose 0 * m ^ 0
        rw [hfilt]
        simp
      | succ k =>
        let C : Finset (Finset (Fin N)) :=
          (X.powersetCard (k + 1)).filter
            (fun e ↦ ∀ i : Fin (d + 1), ∀ x ∈ e, ∀ y ∈ e, x ∈ V i → y ∈ V i → x = y)
        let A : Finset (Finset (Fin N)) :=
          (X'.powersetCard (k + 1)).filter
            (fun e ↦ ∀ i : Fin d, ∀ x ∈ e, ∀ y ∈ e, x ∈ V' i → y ∈ V' i → x = y)
        let Ck : Finset (Finset (Fin N)) :=
          (X'.powersetCard k).filter
            (fun e ↦ ∀ i : Fin d, ∀ x ∈ e, ∀ y ∈ e, x ∈ V' i → y ∈ V' i → x = y)
        let f : Finset (Fin N) × Fin N → Finset (Fin N) := fun p ↦ insert p.2 p.1
        let B : Finset (Finset (Fin N)) := (Ck ×ˢ W).image f
        have hAB_disj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro e heA heB
          have heX' : e ⊆ X' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heA).1).1
          rcases Finset.mem_image.mp heB with ⟨⟨e', w⟩, hmem, rfl⟩
          have hwW : w ∈ W := (Finset.mem_product.mp hmem).2
          exact Finset.disjoint_left.mp hX'W_disj (heX' (Finset.mem_insert_self w e')) hwW
        have hC_eq : C = A ∪ B := by
          ext e
          simp only [Finset.mem_union]
          constructor
          · intro heC
            rcases Finset.mem_filter.mp heC with ⟨hePow, heCross⟩
            rcases Finset.mem_powersetCard.mp hePow with ⟨heX, heCard⟩
            by_cases hw : ∃ w ∈ e, w ∈ W
            · right
              rcases hw with ⟨w, hwe, hwW⟩
              refine Finset.mem_image.mpr ⟨(e.erase w, w), Finset.mem_product.mpr ⟨?_, hwW⟩,
                Finset.insert_erase hwe⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
              · intro x hx
                rcases Finset.mem_erase.mp hx with ⟨hxne, hxe⟩
                have hxUW : x ∈ X' ∪ W := hX_eq ▸ heX hxe
                rcases Finset.mem_union.mp hxUW with hxX' | hxW
                · exact hxX'
                · exact (hxne (heCross (Fin.last d) x hxe w hwe hxW hwW)).elim
              · rw [Finset.card_erase_of_mem hwe, heCard]
                simp
              · intro i x hx y hy hxi hyi
                exact heCross i.castSucc x (Finset.mem_of_mem_erase hx) y
                  (Finset.mem_of_mem_erase hy) hxi hyi
            · left
              push_neg at hw
              refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, heCard⟩, ?_⟩
              · intro x hxe
                have hxUW : x ∈ X' ∪ W := hX_eq ▸ heX hxe
                exact (Finset.mem_union.mp hxUW).resolve_right (hw x hxe)
              · intro i x hxe y hye hxi hyi
                exact heCross i.castSucc x hxe y hye hxi hyi
          · rintro (heA | heB)
            · rcases Finset.mem_filter.mp heA with ⟨hePow, heCross⟩
              rcases Finset.mem_powersetCard.mp hePow with ⟨heX', heCard⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, heCard⟩, ?_⟩
              · rw [hX_eq]
                exact heX'.trans Finset.subset_union_left
              · intro i x hxe y hye hxi hyi
                refine Fin.lastCases ?_ ?_ i hxi hyi
                · intro hxW _
                  exact (Finset.disjoint_left.mp hX'W_disj (heX' hxe) hxW).elim
                · intro j hxj hyj
                  exact heCross j x hxe y hye hxj hyj
            · rcases Finset.mem_image.mp heB with ⟨⟨e', w⟩, hmem, rfl⟩
              rcases Finset.mem_product.mp hmem with ⟨he'Ck, hwW⟩
              rcases Finset.mem_filter.mp he'Ck with ⟨he'Pow, he'Cross⟩
              rcases Finset.mem_powersetCard.mp he'Pow with ⟨he'X', he'Card⟩
              have hw_not_e' : w ∉ e' := fun hwe' ↦
                Finset.disjoint_left.mp hX'W_disj (he'X' hwe') hwW
              refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
              · rw [hX_eq]
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hxe'
                · exact Finset.mem_union_right _ hwW
                · exact Finset.mem_union_left _ (he'X' hxe')
              · dsimp only [f]
                rw [Finset.card_insert_of_notMem hw_not_e', he'Card]
              · intro i x hx y hy hxi hyi
                refine Fin.lastCases ?_ ?_ i hxi hyi
                · intro hxW hyW
                  have hxw : x = w := by
                    rcases Finset.mem_insert.mp hx with rfl | hxe'
                    · rfl
                    · exact (Finset.disjoint_left.mp hX'W_disj (he'X' hxe') hxW).elim
                  have hyw : y = w := by
                    rcases Finset.mem_insert.mp hy with rfl | hye'
                    · rfl
                    · exact (Finset.disjoint_left.mp hX'W_disj (he'X' hye') hyW).elim
                  exact hxw.trans hyw.symm
                · intro j hxj hyj
                  have hxX' : x ∈ X' := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxj⟩
                  have hyX' : y ∈ X' := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hyj⟩
                  have hxe' : x ∈ e' := by
                    rcases Finset.mem_insert.mp hx with rfl | hxe'
                    · exact (Finset.disjoint_left.mp hX'W_disj hxX' hwW).elim
                    · exact hxe'
                  have hye' : y ∈ e' := by
                    rcases Finset.mem_insert.mp hy with rfl | hye'
                    · exact (Finset.disjoint_left.mp hX'W_disj hyX' hwW).elim
                    · exact hye'
                  exact he'Cross j x hxe' y hye' hxj hyj
        have hf_inj : Set.InjOn f ((Ck ×ˢ W : Finset (Finset (Fin N) × Fin N)) : Set _) := by
          rintro ⟨e1, w1⟩ h1 ⟨e2, w2⟩ h2 heq
          rcases Finset.mem_product.mp h1 with ⟨he1Ck, hw1W⟩
          rcases Finset.mem_product.mp h2 with ⟨he2Ck, hw2W⟩
          have he1X' : e1 ⊆ X' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he1Ck).1).1
          have he2X' : e2 ⊆ X' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he2Ck).1).1
          have hw1_not_e1 : w1 ∉ e1 := fun h ↦ Finset.disjoint_left.mp hX'W_disj (he1X' h) hw1W
          have hw1_not_e2 : w1 ∉ e2 := fun h ↦ Finset.disjoint_left.mp hX'W_disj (he2X' h) hw1W
          dsimp only [f] at heq
          have hw1_mem : w1 ∈ insert w2 e2 := heq ▸ Finset.mem_insert_self w1 e1
          have hw_eq : w1 = w2 := (Finset.mem_insert.mp hw1_mem).resolve_right hw1_not_e2
          subst hw_eq
          have he_eq : e1 = e2 := by
            have h : (insert w1 e1).erase w1 = (insert w1 e2).erase w1 :=
              congr_arg (fun s ↦ s.erase w1) heq
            rwa [Finset.erase_insert hw1_not_e1, Finset.erase_insert hw1_not_e2] at h
          subst he_eq
          rfl
        change C.card = (d + 1).choose (k + 1) * m ^ (k + 1)
        rw [hC_eq, Finset.card_union_of_disjoint hAB_disj,
          Finset.card_image_of_injOn hf_inj, Finset.card_product,
          ih (k + 1) V' hdisj' hcard', ih k V' hdisj' hcard', hWcard,
          Nat.choose_succ_succ]
        ring

/-- Combine complete_partite_cross_card, Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_le_pow, and falling_prod_gt_one_sub. -/
lemma complete_partite_cross_count_gt (N t d m : ℕ) (ht : 2 ≤ t) (htd : t ≤ d) (hm : 1 ≤ m) (α : ℝ) (hα : 0 < α) (hdt : ((t * t : ℕ) : ℝ) / (d : ℝ) < α) (V : Fin d → Finset (Fin N)) (hdisj : ∀ i j : Fin d, i ≠ j → Disjoint (V i) (V j)) (hcard : ∀ i : Fin d, (V i).card = m) : (1 - α) * (((Finset.univ.biUnion V).card.choose t : ℕ) : ℝ) < (((((Finset.univ.biUnion V).powersetCard t).filter (fun e ↦ ∀ i : Fin d, ∀ x ∈ e, ∀ y ∈ e, x ∈ V i → y ∈ V i → x = y)).card : ℕ) : ℝ) := by
  obtain ⟨hUcard, hCcard⟩ := complete_partite_cross_card N t d m V hdisj hcard
  rw [hUcard, hCcard]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmpow_pos : (0 : ℝ) < (m : ℝ) ^ t := pow_pos hm_pos t
  by_cases h1α : 0 ≤ 1 - α
  · have htf_pos : (0 : ℝ) < (t.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos t
    have hdesc_dm : ((Nat.descFactorial (d * m) t : ℕ) : ℝ) ≤ ((d * m : ℕ) : ℝ) ^ t := by
      exact_mod_cast Nat.descFactorial_le_pow (d * m) t
    have hfall := falling_prod_gt_one_sub t d ht htd α hα hdt
    have hstrict :
        (t.factorial : ℝ) * ((1 - α) * (((d * m).choose t : ℕ) : ℝ)) <
        (t.factorial : ℝ) * ((d.choose t * m ^ t : ℕ) : ℝ) := by
      calc (t.factorial : ℝ) * ((1 - α) * (((d * m).choose t : ℕ) : ℝ))
          = (1 - α) * ((t.factorial * (d * m).choose t : ℕ) : ℝ) := by push_cast; ring
        _ = (1 - α) * ((Nat.descFactorial (d * m) t : ℕ) : ℝ) := by
              rw [← Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ (1 - α) * (((d * m : ℕ) : ℝ) ^ t) :=
              mul_le_mul_of_nonneg_left hdesc_dm h1α
        _ = ((1 - α) * ((d : ℝ) ^ t)) * ((m : ℝ) ^ t) := by
              push_cast; rw [mul_pow]; ring
        _ < ((Nat.descFactorial d t : ℕ) : ℝ) * ((m : ℝ) ^ t) :=
              mul_lt_mul_of_pos_right hfall hmpow_pos
        _ = ((t.factorial * d.choose t : ℕ) : ℝ) * ((m : ℝ) ^ t) := by
              rw [Nat.descFactorial_eq_factorial_mul_choose]
        _ = (t.factorial : ℝ) * ((d.choose t * m ^ t : ℕ) : ℝ) := by
              push_cast; ring
    exact lt_of_mul_lt_mul_left hstrict (le_of_lt htf_pos)
  · have hlhs : (1 - α) * (((d * m).choose t : ℕ) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    have hrhs : (0 : ℝ) < ((d.choose t * m ^ t : ℕ) : ℝ) := by
      have hchoose_pos : 0 < d.choose t := Nat.choose_pos htd
      have hmpow_nat : 0 < m ^ t := Nat.pow_pos (by omega)
      exact_mod_cast Nat.mul_pos hchoose_pos hmpow_nat
    linarith

/-- Set d := Nat.ceil (((t * t : ℕ) : ℝ) / α) + t + 1, invoke Erdos161.CFS08.ramsey_supersaturation t d, hNik t d, Nat.sInf_mem (witness N + 1), and complete_partite_cross_count_gt on X := Finset.univ.biUnion V to show color !b has < α * X.card.choose t edges, forcing X.card < balancedColoringThreshold N t α. -/
lemma nikiforov_conditional_lower_bound (hNik : Erdos161.Spec.HypergraphNikiforovConjecture) (t : ℕ) (ht : 3 ≤ t) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) : ∃ c1 : ℝ, 0 < c1 ∧ ∀ᶠ N : ℕ in Filter.atTop, c1 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤ (Erdos161.Spec.balancedColoringThreshold N t α : ℝ) := by
  have _ := hα1
  let d : ℕ := Nat.ceil (((t * t : ℕ) : ℝ) / α) + t + 1
  have ht1 : 1 ≤ t := by omega
  have ht2 : 2 ≤ t := by omega
  have htd : t ≤ d := by dsimp only [d]; omega
  have hd_pos_nat : 0 < d := by dsimp only [d]; omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_nat
  have hdt : ((t * t : ℕ) : ℝ) / (d : ℝ) < α := by
    have hceil : ((t * t : ℕ) : ℝ) / α ≤ (Nat.ceil (((t * t : ℕ) : ℝ) / α) : ℝ) := Nat.le_ceil _
    have hlt_d : ((t * t : ℕ) : ℝ) / α < (d : ℝ) := by
      have hd_cast : (d : ℝ) = (Nat.ceil (((t * t : ℕ) : ℝ) / α) : ℝ) + (t : ℝ) + 1 := by
        dsimp only [d]
        push_cast
        ring
      have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      linarith
    rw [div_lt_iff₀ hd_pos]
    have hmul := (div_lt_iff₀ hα0).mp hlt_d
    linarith
  obtain ⟨ε, hε0, _, N0, hram⟩ := Erdos161.CFS08.ramsey_supersaturation t d ht1 htd
  obtain ⟨c0, hc0_pos, hNik_ev⟩ := hNik t d ht2 htd ε hε0
  let p : ℝ := (1 : ℝ) / ((t : ℝ) - 1)
  have ht_sub_pos : (0 : ℝ) < (t : ℝ) - 1 := by
    have ht_real : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hp_pos : 0 < p := by positivity
  have ht_cast_sub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub ht1, Nat.cast_one]
  let B : ℝ := (1 / c0) ^ (t - 1)
  have hB_pos : 0 < B := by positivity
  refine ⟨c0, hc0_pos, ?_⟩
  filter_upwards [hNik_ev, Filter.eventually_ge_atTop (max N0 (Nat.ceil (Real.exp B)))] with N hNik_N hN_ge
  have hN0 : N0 ≤ N := le_trans (le_max_left _ _) hN_ge
  have hN_exp : Real.exp B ≤ (N : ℝ) := by
    have hle : Nat.ceil (Real.exp B) ≤ N := le_trans (le_max_right _ _) hN_ge
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have hB_le_log : B ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos B) hN_exp
    rwa [Real.log_exp] at h
  have h1_le_target : (1 : ℝ) ≤ c0 * (Real.log (N : ℝ)) ^ p := by
    have hBp : B ^ p = 1 / c0 := by
      dsimp only [B, p]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / c0), ht_cast_sub]
      have hmul : ((t : ℝ) - 1) * (1 / ((t : ℝ) - 1)) = 1 := by field_simp
      rw [hmul, Real.rpow_one]
    have hpow_le : B ^ p ≤ (Real.log (N : ℝ)) ^ p :=
      Real.rpow_le_rpow (le_of_lt hB_pos) hB_le_log (le_of_lt hp_pos)
    calc (1 : ℝ)
        = c0 * (1 / c0) := by field_simp
      _ = c0 * B ^ p := by rw [hBp]
      _ ≤ c0 * (Real.log (N : ℝ)) ^ p := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hc0_pos)
  let S_set : Set ℕ :=
    {m | ∃ c : Finset (Fin N) → Bool, ∀ X : Finset (Fin N), m ≤ X.card →
      ∀ b : Bool, let count := ((X.powersetCard t).filter (fun e ↦ c e = b)).card
      0 < count ∧ α * (X.card.choose t : ℝ) ≤ count}
  have hS_ne : S_set.Nonempty := by
    refine ⟨N + 1, fun _ ↦ false, fun X hX ↦ ?_⟩
    have hle : X.card ≤ N := by
      simpa using X.card_le_univ
    omega
  have hmem : Erdos161.Spec.balancedColoringThreshold N t α ∈ S_set := Nat.sInf_mem hS_ne
  obtain ⟨c, hc⟩ := hmem
  obtain ⟨b, hb⟩ := hram N hN0 c
  let H : Finset (Finset (Fin N)) :=
    ((Finset.univ : Finset (Fin N)).powersetCard t).filter (fun e ↦ c e = b)
  have hHsub : H ⊆ (Finset.univ : Finset (Fin N)).powersetCard t := Finset.filter_subset _ _
  have hfilt_eq :
      ((Finset.univ : Finset (Fin N)).powersetCard d).filter (fun S ↦ S.powersetCard t ⊆ H) =
      ((Finset.univ : Finset (Fin N)).powersetCard d).filter
        (fun S ↦ ∀ e ∈ S.powersetCard t, c e = b) := by
    ext S
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor
    · intro hS e he
      exact (Finset.mem_filter.mp (hS he)).2
    · intro hS e he
      refine Finset.mem_filter.mpr ⟨?_, hS e he⟩
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ e, (Finset.mem_powersetCard.mp he).2⟩
  have hHcard : ε * (N : ℝ) ^ d ≤
      ((((Finset.univ : Finset (Fin N)).powersetCard d).filter
        (fun S ↦ S.powersetCard t ⊆ H)).card : ℝ) := by
    rw [hfilt_eq]
    exact hb
  obtain ⟨m, V, hm_ge, hV_disj, hV_card, hV_cross⟩ := hNik_N H hHsub hHcard
  have hm1 : 1 ≤ m := by
    have h1m : (1 : ℝ) ≤ (m : ℝ) := le_trans h1_le_target hm_ge
    exact_mod_cast h1m
  let X : Finset (Fin N) := Finset.univ.biUnion V
  have hX_card : X.card = d * m :=
    (complete_partite_cross_card N t d m V hV_disj hV_card).1
  let Cross : Finset (Finset (Fin N)) :=
    (X.powersetCard t).filter
      (fun e ↦ ∀ i : Fin d, ∀ x ∈ e, ∀ y ∈ e, x ∈ V i → y ∈ V i → x = y)
  have hCross_gt : (1 - α) * ((X.card.choose t : ℕ) : ℝ) < ((Cross.card : ℕ) : ℝ) :=
    complete_partite_cross_count_gt N t d m ht2 htd hm1 α hα0 hdt V hV_disj hV_card
  have hCross_sub : Cross ⊆ (X.powersetCard t).filter (fun e ↦ c e = b) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨hePow, heCross⟩
    rcases Finset.mem_powersetCard.mp hePow with ⟨heX, heCard⟩
    refine Finset.mem_filter.mpr ⟨hePow, ?_⟩
    have he_in : ∀ x ∈ e, ∃ i : Fin d, x ∈ V i := by
      intro x hx
      have hxX : x ∈ Finset.univ.biUnion V := heX hx
      rcases Finset.mem_biUnion.mp hxX with ⟨i, -, hxi⟩
      exact ⟨i, hxi⟩
    exact (Finset.mem_filter.mp (hV_cross e heCard he_in heCross)).2
  have hdisj_col : Disjoint ((X.powersetCard t).filter (fun e ↦ c e = b))
      ((X.powersetCard t).filter (fun e ↦ c e = !b)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have hb1 : c e = b := (Finset.mem_filter.mp h1).2
    have hb2 : c e = !b := (Finset.mem_filter.mp h2).2
    have hcontra : b = !b := hb1.symm.trans hb2
    cases b <;> simp at hcontra
  have hsum_col_nat :
      ((X.powersetCard t).filter (fun e ↦ c e = b)).card +
      ((X.powersetCard t).filter (fun e ↦ c e = !b)).card ≤ X.card.choose t := by
    calc ((X.powersetCard t).filter (fun e ↦ c e = b)).card +
          ((X.powersetCard t).filter (fun e ↦ c e = !b)).card
        = (((X.powersetCard t).filter (fun e ↦ c e = b)) ∪
            ((X.powersetCard t).filter (fun e ↦ c e = !b))).card :=
          (Finset.card_union_of_disjoint hdisj_col).symm
      _ ≤ (X.powersetCard t).card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      _ = X.card.choose t := Finset.card_powersetCard t X
  have hCross_le_b : (Cross.card : ℝ) ≤
      ((((X.powersetCard t).filter (fun e ↦ c e = b)).card : ℕ) : ℝ) := by
    exact_mod_cast Finset.card_le_card hCross_sub
  have hsum_col_real :
      ((((X.powersetCard t).filter (fun e ↦ c e = b)).card : ℕ) : ℝ) +
      ((((X.powersetCard t).filter (fun e ↦ c e = !b)).card : ℕ) : ℝ) ≤
      ((X.card.choose t : ℕ) : ℝ) := by
    exact_mod_cast hsum_col_nat
  have hnotb_lt :
      ((((X.powersetCard t).filter (fun e ↦ c e = !b)).card : ℕ) : ℝ) <
      α * ((X.card.choose t : ℕ) : ℝ) := by
    linarith
  have hX_lt_thresh : X.card < Erdos161.Spec.balancedColoringThreshold N t α := by
    by_contra hge
    push_neg at hge
    have hbal := (hc X hge (!b)).2
    linarith
  have hm_le_X : (m : ℝ) ≤ (X.card : ℝ) := by
    rw [hX_card]
    have hnat : m ≤ d * m := Nat.le_mul_of_pos_left m hd_pos_nat
    exact_mod_cast hnat
  have hX_le_thresh : (X.card : ℝ) ≤ (Erdos161.Spec.balancedColoringThreshold N t α : ℝ) := by
    exact_mod_cast le_of_lt hX_lt_thresh
  exact hm_ge.trans (hm_le_X.trans hX_le_thresh)

/-- Combine nikiforov_conditional_lower_bound and Erdos161.UpperBound.target_proof via Asymptotics.IsTheta, IsTheta.trans, and IsTheta.symm. -/
lemma nikiforov_implies_erdos161 : Erdos161.Spec.HypergraphNikiforovConjecture → Erdos161.Spec.TargetStmt := by
  intro hNik t ht α β hα0 hα1 hβ0 hβ1
  let g : ℕ → ℝ := fun n ↦ (Real.log (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1))
  have htheta : ∀ γ : ℝ, 0 < γ → γ < 1 / 2 →
      (fun n ↦ (Erdos161.Spec.balancedColoringThreshold n t γ : ℝ)) =Θ[atTop] g := by
    intro γ hγ0 hγ1
    obtain ⟨c1, hc1_pos, hlow⟩ := nikiforov_conditional_lower_bound hNik t ht γ hγ0 hγ1
    obtain ⟨C, hC_pos, hupp⟩ := Erdos161.UpperBound.target_proof t (by omega) γ hγ0 hγ1
    have hg_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ g n := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact Real.rpow_nonneg (Real.log_nonneg hn1) _
    refine ⟨?_, ?_⟩
    · refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
      filter_upwards [hupp, hg_nonneg] with n hn hgn
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hgn]
      exact hn
    · refine Asymptotics.isBigO_iff.mpr ⟨c1⁻¹, ?_⟩
      filter_upwards [hlow, hg_nonneg] with n hn hgn
      rw [Real.norm_of_nonneg hgn, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hmul : c1 * g n ≤ (Erdos161.Spec.balancedColoringThreshold n t γ : ℝ) := hn
      calc g n = c1⁻¹ * (c1 * g n) := by field_simp
        _ ≤ c1⁻¹ * (Erdos161.Spec.balancedColoringThreshold n t γ : ℝ) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc1_pos.le)
  exact (htheta α hα0 hα1).trans (htheta β hβ0 hβ1).symm

/-- Combine the three conjuncts directly: ⟨nikiforov_2008_graphs, erdos_1964_diagonal_nikiforov, nikiforov_implies_erdos161⟩. -/
theorem target_proof : Erdos161.Spec.TargetStmtNikiforovReduction := by
  exact ⟨nikiforov_2008_graphs, erdos_1964_diagonal_nikiforov, nikiforov_implies_erdos161⟩

end Erdos161.NikiforovReduction
