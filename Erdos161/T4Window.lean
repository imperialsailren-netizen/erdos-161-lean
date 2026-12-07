module

public import Erdos161.Spec
public import Mathlib
public import Erdos161.T3
public import Erdos161.UpperBound

@[expose] public section

namespace Erdos161.T4Window
open Erdos161.Spec Filter Asymptotics

/-- By Finset.card_biUnion using pairwise disjointness hdisjW, the cardinality of Finset.univ.biUnion W is the sum over i : Fin d of (W i).card = k, which equals d * k. -/
lemma biUnion_card_eq_mul (N d k : ℕ) (W : Fin d → Finset (Fin N)) (hdisjW : Pairwise (fun i j ↦ Disjoint (W i) (W j))) (hWcard : ∀ i : Fin d, (W i).card = k) : (Finset.univ.biUnion W).card = d * k := by
  rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisjW hij)]
  simp [hWcard]

/-- Map each 3-element subset s of Fin d (from Finset.univ.powersetCard 3) to its sorted triple of elements in Fin d × Fin d × Fin d using Finset.orderEmbOfFin. This map is injective into the filtered set of strictly increasing triples, so d.choose 3 = (Finset.univ.powersetCard 3).card ≤ card of increasing triples. -/
lemma card_increasing_triples_ge (d : ℕ) : d.choose 3 ≤ ((Finset.univ : Finset (Fin d × Fin d × Fin d)).filter (fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2)).card := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hpos : 0 < d := Nat.pos_of_ne_zero hd
    let z : Fin d := ⟨0, hpos⟩
    let f : Finset (Fin d) → Fin d × Fin d × Fin d := fun I ↦
      if hI : I.card = 3 then
        let e := I.orderEmbOfFin hI
        (e 0, e 1, e 2)
      else (z, z, z)
    calc d.choose 3
        = ((Finset.univ : Finset (Fin d)).powersetCard 3).card := by simp
      _ ≤ _ := by
        apply Finset.card_le_card_of_injOn f
        · intro I hI
          have hIc : I.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hI)).2
          simp only [f, hIc, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(I.orderEmbOfFin hIc).strictMono (by decide), (I.orderEmbOfFin hIc).strictMono (by decide)⟩
        · intro I₁ hI₁ I₂ hI₂ heq
          have h1 : I₁.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hI₁)).2
          have h2 : I₂.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hI₂)).2
          simp only [f, h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
          have hfun : ∀ k : Fin 3, I₁.orderEmbOfFin h1 k = I₂.orderEmbOfFin h2 k := by
            intro k; fin_cases k
            · exact heq.1
            · exact heq.2.1
            · exact heq.2.2
          have hemb : (⇑(I₁.orderEmbOfFin h1) : Fin 3 → Fin d) = ⇑(I₂.orderEmbOfFin h2) := funext hfun
          have hcoe : (I₁ : Set (Fin d)) = (I₂ : Set (Fin d)) := by
            rw [← Finset.range_orderEmbOfFin I₁ h1, ← Finset.range_orderEmbOfFin I₂ h2, hemb]
          exact Finset.coe_injective hcoe

/-- For each strictly increasing triple (i, j, l) in Fin d and each (x, y, u, z) ∈ W i × W j × W l × B, the map sending ((i, j, l), x, y, u, z) to ({x, y, u}, z) is injective into ((Finset.univ.biUnion W).powersetCard 3 ×ˢ B).filter (fun p ↦ c (insert p.2 p.1) = b) by pairwise disjointness of W and hcol. Counting the domain via card_increasing_triples_ge and hWcard gives d.choose 3 * k ^ 3 * B.card. -/
lemma cross_triple_filtered_card_ge (N d k : ℕ) (W : Fin d → Finset (Fin N)) (B : Finset (Fin N)) (hdisjW : Pairwise (fun i j ↦ Disjoint (W i) (W j))) (hWcard : ∀ i : Fin d, (W i).card = k) (c : Finset (Fin N) → Bool) (b : Bool) (hcol : ∀ i j l : Fin d, i < j → j < l → ∀ x ∈ W i, ∀ y ∈ W j, ∀ u ∈ W l, ∀ z ∈ B, c (insert z {x, y, u}) = b) : d.choose 3 * k ^ 3 * B.card ≤ ((((Finset.univ.biUnion W).powersetCard 3 ×ˢ B).filter (fun p ↦ c (insert p.2 p.1) = b)).card) := by
  let Idx : Finset (Fin d × Fin d × Fin d) :=
    (Finset.univ : Finset (Fin d × Fin d × Fin d)).filter (fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2)
  let Dom : Finset ((Σ _ : Fin d × Fin d × Fin d, Fin N × Fin N × Fin N) × Fin N) :=
    (Idx.sigma (fun t ↦ W t.1 ×ˢ (W t.2.1 ×ˢ W t.2.2))) ×ˢ B
  have hDom_card : Dom.card = Idx.card * k ^ 3 * B.card := by
    simp only [Dom, Finset.card_product, Finset.card_sigma, hWcard, Finset.sum_const, smul_eq_mul]
    ring
  have hidx_eq : ∀ {i j : Fin d} {x : Fin N}, x ∈ W i → x ∈ W j → i = j := by
    intro i j x hxi hxj
    by_contra hij
    exact Finset.disjoint_left.mp (hdisjW hij) hxi hxj
  have hne_of_lt : ∀ {i j : Fin d}, i < j → ∀ {x y : Fin N}, x ∈ W i → y ∈ W j → x ≠ y := by
    intro i j hij x y hx hy hxy
    exact ne_of_lt hij (hidx_eq hx (hxy ▸ hy))
  let f : (Σ _ : Fin d × Fin d × Fin d, Fin N × Fin N × Fin N) × Fin N → Finset (Fin N) × Fin N :=
    fun p ↦ ({p.1.2.1, p.1.2.2.1, p.1.2.2.2}, p.2)
  calc d.choose 3 * k ^ 3 * B.card
      ≤ Idx.card * k ^ 3 * B.card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_increasing_triples_ge d))
    _ = Dom.card := hDom_card.symm
    _ ≤ ((((Finset.univ.biUnion W).powersetCard 3 ×ˢ B).filter (fun p ↦ c (insert p.2 p.1) = b)).card) := by
        apply Finset.card_le_card_of_injOn f
        · rintro ⟨⟨⟨i, j, l⟩, x, y, u⟩, z⟩ hp
          simp only [Dom, Idx, Finset.mem_coe, Finset.mem_product, Finset.mem_sigma,
            Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rcases hp with ⟨⟨⟨hij, hjl⟩, hx, hy, hu⟩, hz⟩
          have hil : i < l := lt_trans hij hjl
          have hxy : x ≠ y := hne_of_lt hij hx hy
          have hxu : x ≠ u := hne_of_lt hil hx hu
          have hyu : y ≠ u := hne_of_lt hjl hy hu
          simp only [f, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
            Finset.mem_powersetCard]
          refine ⟨⟨⟨?_, ?_⟩, hz⟩, hcol i j l hij hjl x hx y hy u hu z hz⟩
          · intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
            rcases hv with rfl | rfl | rfl
            · exact ⟨i, hx⟩
            · exact ⟨j, hy⟩
            · exact ⟨l, hu⟩
          · simp [Finset.card_insert_of_notMem, hxy, hxu, hyu]
        · rintro ⟨⟨⟨i₁, j₁, l₁⟩, x₁, y₁, u₁⟩, z₁⟩ hp₁ ⟨⟨⟨i₂, j₂, l₂⟩, x₂, y₂, u₂⟩, z₂⟩ hp₂ heq
          simp only [Dom, Idx, Finset.mem_coe, Finset.mem_product, Finset.mem_sigma,
            Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          rcases hp₁ with ⟨⟨⟨hij₁, hjl₁⟩, hx₁, hy₁, hu₁⟩, _⟩
          rcases hp₂ with ⟨⟨⟨hij₂, hjl₂⟩, hx₂, hy₂, hu₂⟩, _⟩
          simp only [f, Prod.mk.injEq] at heq
          rcases heq with ⟨hset, hz⟩
          have mem_triple : ∀ {a : Fin N} {ia : Fin d},
              a ∈ ({x₁, y₁, u₁} : Finset (Fin N)) → a ∈ W ia →
              ia = i₂ ∨ ia = j₂ ∨ ia = l₂ := by
            intro a ia ha hia
            rw [hset] at ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl | rfl
            · exact Or.inl (hidx_eq hia hx₂)
            · exact Or.inr (Or.inl (hidx_eq hia hy₂))
            · exact Or.inr (Or.inr (hidx_eq hia hu₂))
          have hi₁ : i₁ = i₂ ∨ i₁ = j₂ ∨ i₁ = l₂ := mem_triple (by simp) hx₁
          have hj₁ : j₁ = i₂ ∨ j₁ = j₂ ∨ j₁ = l₂ := mem_triple (by simp) hy₁
          have hl₁ : l₁ = i₂ ∨ l₁ = j₂ ∨ l₁ = l₂ := mem_triple (by simp) hu₁
          have hi_eq : i₁ = i₂ := by
            rcases hi₁ with h | h | h <;> rcases hj₁ with h' | h' | h' <;> rcases hl₁ with h'' | h'' | h'' <;>
              (try exact h) <;> (exfalso; omega)
          have hj_eq : j₁ = j₂ := by
            rcases hi₁ with h | h | h <;> rcases hj₁ with h' | h' | h' <;> rcases hl₁ with h'' | h'' | h'' <;>
              (try exact h') <;> (exfalso; omega)
          have hl_eq : l₁ = l₂ := by
            rcases hi₁ with h | h | h <;> rcases hj₁ with h' | h' | h' <;> rcases hl₁ with h'' | h'' | h'' <;>
              (try exact h'') <;> (exfalso; omega)
          subst hi_eq hj_eq hl_eq hz
          have hx_eq : x₁ = x₂ := by
            have hx : x₁ ∈ ({x₂, y₂, u₂} : Finset (Fin N)) := hset ▸ (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · rfl
            · exact absurd (hidx_eq hx₁ hy₂) (ne_of_lt hij₁)
            · exact absurd (hidx_eq hx₁ hu₂) (ne_of_lt (lt_trans hij₁ hjl₁))
          have hy_eq : y₁ = y₂ := by
            have hy : y₁ ∈ ({x₂, y₂, u₂} : Finset (Fin N)) := hset ▸ (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact absurd (hidx_eq hy₁ hx₂) (ne_of_gt hij₁)
            · rfl
            · exact absurd (hidx_eq hy₁ hu₂) (ne_of_lt hjl₁)
          have hu_eq : u₁ = u₂ := by
            have hu : u₁ ∈ ({x₂, y₂, u₂} : Finset (Fin N)) := hset ▸ (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact absurd (hidx_eq hu₁ hx₂) (ne_of_gt (lt_trans hij₁ hjl₁))
            · exact absurd (hidx_eq hu₁ hy₂) (ne_of_gt hjl₁)
            · rfl
          subst hx_eq hy_eq hu_eq
          rfl

/-- Expand (d * k).choose 3 = (d * k) * (d * k - 1) * (d * k - 2) / 6 and d.choose 3 = d * (d - 1) * (d - 2) / 6. Since (d - 3) * (d * k) * (d * k - 1) * (d * k - 2) ≤ d * d * (d - 1) * (d - 2) * k ^ 3 for d ≥ 3, k ≥ 1 (clear denominators by multiplying by 6 * d), nlinarith closes the real inequality. -/
lemma cross_triple_density_arith (d k m : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ k) : (1 - 3 / (d : ℝ)) * ((((d * k).choose 3 * m : ℕ) : ℝ)) ≤ ((d.choose 3 * k ^ 3 * m : ℕ) : ℝ) := by
  have _ := hk
  have hchoose : ∀ n : ℕ, 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    intro n
    have h := Nat.descFactorial_eq_factorial_mul_choose n 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, Nat.sub_zero,
      mul_one] at h
    linarith
  have hnat : (d - 3) * (d * k).choose 3 ≤ d * (d.choose 3 * k ^ 3) := by
    have h1 : 6 * (d * k).choose 3 = (d * k) * (d * k - 1) * (d * k - 2) := hchoose (d * k)
    have h2 : 6 * d.choose 3 = d * (d - 1) * (d - 2) := hchoose d
    have hsub1 : (d - 3) * d * d ≤ d * (d - 1) * (d - 2) := by
      zify [show 1 ≤ d by omega, show 2 ≤ d by omega, hd]
      nlinarith
    have hmul : 6 * ((d - 3) * (d * k).choose 3) ≤ 6 * (d * (d.choose 3 * k ^ 3)) := by
      have hdk1 : d * k - 1 ≤ d * k := Nat.sub_le _ _
      have hdk2 : d * k - 2 ≤ d * k := Nat.sub_le _ _
      calc 6 * ((d - 3) * (d * k).choose 3)
          = (d - 3) * (6 * (d * k).choose 3) := by ring
        _ = (d - 3) * ((d * k) * (d * k - 1) * (d * k - 2)) := by rw [h1]
        _ ≤ (d - 3) * ((d * k) * (d * k) * (d * k)) := by gcongr
        _ = ((d - 3) * d * d) * (d * k ^ 3) := by ring
        _ ≤ (d * (d - 1) * (d - 2)) * (d * k ^ 3) := by gcongr
        _ = 6 * (d * (d.choose 3 * k ^ 3)) := by rw [← h2]; ring
    omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hreal : ((d - 3 : ℕ) : ℝ) * ((d * k).choose 3 : ℝ) ≤
      (d : ℝ) * ((d.choose 3 * k ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hsub : 1 - 3 / (d : ℝ) = ((d - 3 : ℕ) : ℝ) / (d : ℝ) := by
    rw [Nat.cast_sub hd]
    push_cast
    field_simp
  push_cast at hreal ⊢
  rw [hsub]
  have hdiv : ((d - 3 : ℕ) : ℝ) / (d : ℝ) * ((d * k).choose 3 : ℝ) ≤
      (d.choose 3 : ℝ) * (k : ℝ) ^ 3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos]
    linarith
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

/-- Combine biUnion_card_eq_mul (giving (Finset.univ.biUnion W).card = d * k and thus ((Finset.univ.biUnion W).powersetCard 3).card = (d * k).choose 3), cross_triple_density_arith with m = B.card, and Nat.cast_le applied to cross_triple_filtered_card_ge. -/
lemma cross_triple_density_bound (N d k : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ k) (W : Fin d → Finset (Fin N)) (B : Finset (Fin N)) (hdisjW : Pairwise (fun i j ↦ Disjoint (W i) (W j))) (hWcard : ∀ i : Fin d, (W i).card = k) (c : Finset (Fin N) → Bool) (b : Bool) (hcol : ∀ i j l : Fin d, i < j → j < l → ∀ x ∈ W i, ∀ y ∈ W j, ∀ u ∈ W l, ∀ z ∈ B, c (insert z {x, y, u}) = b) : (Finset.univ.biUnion W).card = d * k ∧ (1 - 3 / (d : ℝ)) * ((((Finset.univ.biUnion W).powersetCard 3).card * B.card : ℕ) : ℝ) ≤ (((((Finset.univ.biUnion W).powersetCard 3 ×ˢ B).filter (fun p ↦ c (insert p.2 p.1) = b)).card : ℕ) : ℝ) := by
  have hU : (Finset.univ.biUnion W).card = d * k :=
    biUnion_card_eq_mul N d k W hdisjW hWcard
  refine ⟨hU, ?_⟩
  rw [Finset.card_powersetCard, hU]
  exact le_trans
    (cross_triple_density_arith d k B.card hd hk)
    (Nat.cast_le.mpr (cross_triple_filtered_card_ge N d k W B hdisjW hWcard c b hcol))

/-- Choose M = ⌊exp((log N)^(2/3) / A)⌋ or M = ⌊N^(1/2)⌋? No: we need M^(d*k) * (d*k) ≤ (N - M)/2, so d * k * log M ≤ log N - O(log log N), and k ≤ c_d * sqrt(log M) with k ≥ c1 * (log N)^(1/3). Taking log M ≈ c_M * (log N)^(2/3) gives sqrt(log M) ≈ sqrt(c_M) * (log N)^(1/3) and d * k * log M ≈ d * c1 * c_M * (log N), so choosing small positive c_M and c1 ensures d * k * log M ≤ (1/2) * log N and k ≤ c_d * sqrt(log M) for all sufficiently large N. -/
lemma link_params_eventually (d : ℕ) (hd : 4 ≤ d) (c_d : ℝ) (hc_d : 0 < c_d) (M0 : ℕ) : ∃ c1 : ℝ, 0 < c1 ∧ ∀ᶠ N : ℕ in atTop, ∃ k M : ℕ, 1 ≤ k ∧ 1 ≤ M ∧ M0 ≤ M ∧ M ≤ N ∧ c1 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 3) ≤ (k : ℝ) ∧ (k : ℝ) ≤ c_d * Real.sqrt (Real.log (M : ℝ)) ∧ 2 * M ^ (d * k) * (d * k) ≤ N - M := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let β : ℝ := (4 * (d : ℝ) * c_d + 1)⁻¹
  have hβ_pos : 0 < β := by positivity
  have hβ_le_one : β ≤ 1 := by
    dsimp [β]
    rw [inv_le_one₀ (by positivity)]
    linarith [mul_pos hd_pos hc_d]
  let a : ℝ := c_d * β
  have ha_pos : 0 < a := mul_pos hc_d hβ_pos
  have hda : (d : ℝ) * a ≤ 1 / 4 := by
    dsimp [a, β]
    rw [show (d : ℝ) * (c_d * (4 * (d : ℝ) * c_d + 1)⁻¹) =
      ((d : ℝ) * c_d) / (4 * (d : ℝ) * c_d + 1) by ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let c1 : ℝ := a / 2
  have hc1_pos : 0 < c1 := by positivity
  refine ⟨c1, hc1_pos, ?_⟩
  let X0 : ℝ := max 2 (max (2 / a) ((M0 : ℝ) / β ^ 2))
  have hX0_ge_2 : 2 ≤ X0 := le_max_left _ _
  have hX0_ge_a : 2 / a ≤ X0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hX0_ge_M0 : (M0 : ℝ) / β ^ 2 ≤ X0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hX0_pos : 0 < X0 := by linarith
  rw [Filter.eventually_atTop]
  refine ⟨⌈Real.exp (X0 ^ 3)⌉₊, fun N hN ↦ ?_⟩
  have hN_ge_exp : Real.exp (X0 ^ 3) ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN_ge_exp
  have hL_ge : X0 ^ 3 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos (X0 ^ 3)) hN_ge_exp
    rwa [Real.log_exp] at h
  set L : ℝ := Real.log (N : ℝ)
  have hL_nonneg : 0 ≤ L := le_trans (by positivity) hL_ge
  set x : ℝ := L ^ ((1 : ℝ) / 3)
  have hx_ge_X0 : X0 ≤ x := by
    have h1 : (X0 ^ 3) ^ ((1 : ℝ) / 3) ≤ L ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hL_ge (by positivity)
    have h2 : (X0 ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = X0 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hX0_pos)]
      norm_num
    rw [h2] at h1
    exact h1
  have hx_ge_2 : 2 ≤ x := le_trans hX0_ge_2 hx_ge_X0
  have hx_nonneg : 0 ≤ x := by linarith
  have hx_cube : x ^ 3 = L := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_nonneg]
    norm_num
  let k : ℕ := ⌊a * x⌋₊
  let u : ℝ := β ^ 2 * x ^ 2
  have hu_nonneg : 0 ≤ u := by positivity
  let M : ℕ := ⌈Real.exp u⌉₊
  have hax_ge_2 : 2 ≤ a * x := by
    have h := (div_le_iff₀ ha_pos).mp (le_trans hX0_ge_a hx_ge_X0)
    linarith
  have hk_ge_1 : 1 ≤ k := by
    have h2k : 2 ≤ k := Nat.le_floor hax_ge_2
    omega
  have hM_ge_exp : Real.exp u ≤ (M : ℝ) := Nat.le_ceil _
  have hM_ge_1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := le_trans (Real.one_le_exp hu_nonneg) hM_ge_exp
    exact_mod_cast h1
  have hM_ge_M0 : M0 ≤ M := by
    have h1 : (M0 : ℝ) ≤ β ^ 2 * x := by
      have h := (div_le_iff₀ (show 0 < β ^ 2 by positivity)).mp (le_trans hX0_ge_M0 hx_ge_X0)
      linarith
    have h2 : β ^ 2 * x ≤ u := by
      dsimp [u]
      have hx_le_sq : x ≤ x ^ 2 := by nlinarith only [hx_ge_2]
      exact mul_le_mul_of_nonneg_left hx_le_sq (by positivity)
    have h3 : (M0 : ℝ) ≤ (M : ℝ) := by
      have h4 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
      linarith
    exact_mod_cast h3
  have hk_lower : c1 * x ≤ (k : ℝ) := by
    have h1 : a * x - 1 < (k : ℝ) := Nat.sub_one_lt_floor (a * x)
    dsimp [c1]
    linarith
  have hk_le_ax : (k : ℝ) ≤ a * x := Nat.floor_le (by positivity)
  have hk_upper : (k : ℝ) ≤ c_d * Real.sqrt (Real.log (M : ℝ)) := by
    have hlogM : (β * x) ^ 2 ≤ Real.log (M : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos u) hM_ge_exp
      rw [Real.log_exp] at h
      have hu_eq : u = (β * x) ^ 2 := by dsimp [u]; ring
      rwa [← hu_eq]
    have hsqrt : β * x ≤ Real.sqrt (Real.log (M : ℝ)) := by
      have h := Real.sqrt_le_sqrt hlogM
      rwa [Real.sqrt_sq (by positivity)] at h
    calc (k : ℝ) ≤ a * x := hk_le_ax
      _ = c_d * (β * x) := by dsimp [a]; ring
      _ ≤ c_d * Real.sqrt (Real.log (M : ℝ)) := mul_le_mul_of_nonneg_left hsqrt (le_of_lt hc_d)
  have hmain_nat : 2 * M ^ (d * k) * (d * k) + M ≤ N := by
    have hdk_pos_nat : 1 ≤ d * k := Nat.mul_pos (by omega) hk_ge_1
    have hM_le_pow : M ≤ M ^ (d * k) := by
      calc M = M ^ 1 := (pow_one M).symm
        _ ≤ M ^ (d * k) := Nat.pow_le_pow_right hM_ge_1 hdk_pos_nat
    have hM_le_term : M ≤ M ^ (d * k) * (d * k) :=
      le_trans hM_le_pow (Nat.le_mul_of_pos_right _ hdk_pos_nat)
    have hstep1 : 2 * M ^ (d * k) * (d * k) + M ≤ 3 * (d * k) * M ^ (d * k) := by
      linarith [hM_le_term]
    have hM_upper : (M : ℝ) ≤ Real.exp (u + 1) := by
      have h1 : (M : ℝ) < Real.exp u + 1 := Nat.ceil_lt_add_one (le_of_lt (Real.exp_pos u))
      have h2 : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu_nonneg
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : Real.exp u + 1 ≤ Real.exp (u + 1) := by
        rw [Real.exp_add]
        nlinarith only [h2, h3]
      linarith
    have hpow_upper : ((M ^ (d * k) : ℕ) : ℝ) ≤ Real.exp (((d * k : ℕ) : ℝ) * (u + 1)) := by
      rw [Nat.cast_pow, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg M) hM_upper (d * k)
    have hlin_upper : (3 * ((d * k : ℕ) : ℝ)) ≤ Real.exp (3 * ((d * k : ℕ) : ℝ)) := by
      linarith [Real.add_one_le_exp (3 * ((d * k : ℕ) : ℝ))]
    have hexp_bound : ((3 * (d * k) * M ^ (d * k) : ℕ) : ℝ) ≤ (N : ℝ) := by
      have hdk_le : ((d * k : ℕ) : ℝ) ≤ (1 / 4) * x := by
        rw [Nat.cast_mul]
        calc (d : ℝ) * (k : ℝ) ≤ (d : ℝ) * (a * x) :=
              mul_le_mul_of_nonneg_left hk_le_ax (le_of_lt hd_pos)
          _ = ((d : ℝ) * a) * x := by ring
          _ ≤ (1 / 4) * x := mul_le_mul_of_nonneg_right hda hx_nonneg
      have hu4_le : u + 4 ≤ 2 * x ^ 2 := by
        have hβ2 : β ^ 2 ≤ 1 := by nlinarith only [hβ_pos, hβ_le_one]
        have hx2 : 4 ≤ x ^ 2 := by nlinarith only [hx_ge_2]
        have hu_le : u ≤ x ^ 2 := by
          calc u = β ^ 2 * x ^ 2 := rfl
            _ ≤ 1 * x ^ 2 := mul_le_mul_of_nonneg_right hβ2 (by positivity)
            _ = x ^ 2 := one_mul _
        linarith
      have hexp_arg : 3 * ((d * k : ℕ) : ℝ) + ((d * k : ℕ) : ℝ) * (u + 1) ≤ L := by
        have hprod : ((d * k : ℕ) : ℝ) * (u + 4) ≤ ((1 / 4) * x) * (2 * x ^ 2) :=
          mul_le_mul hdk_le hu4_le (by positivity) (by positivity)
        have h1 : 3 * ((d * k : ℕ) : ℝ) + ((d * k : ℕ) : ℝ) * (u + 1) =
            ((d * k : ℕ) : ℝ) * (u + 4) := by ring
        have h2 : ((1 / 4) * x) * (2 * x ^ 2) = (1 / 2) * x ^ 3 := by ring
        have h3 : 0 ≤ x ^ 3 := by positivity
        linarith [hx_cube]
      calc ((3 * (d * k) * M ^ (d * k) : ℕ) : ℝ)
          = (3 * ((d * k : ℕ) : ℝ)) * ((M ^ (d * k) : ℕ) : ℝ) := by push_cast; ring
        _ ≤ Real.exp (3 * ((d * k : ℕ) : ℝ)) * Real.exp (((d * k : ℕ) : ℝ) * (u + 1)) :=
            mul_le_mul hlin_upper hpow_upper (by positivity) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (3 * ((d * k : ℕ) : ℝ) + ((d * k : ℕ) : ℝ) * (u + 1)) :=
            (Real.exp_add _ _).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr hexp_arg
        _ = (N : ℝ) := Real.exp_log hN_pos
    have hstep2 : 3 * (d * k) * M ^ (d * k) ≤ N := by exact_mod_cast hexp_bound
    exact le_trans hstep1 hstep2
  exact ⟨k, M, hk_ge_1, hM_ge_1, hM_ge_M0, by omega, hk_lower, hk_upper, by omega⟩

/-- For each z : Fin N, define the 3-uniform link coloring c_z on Fin M by c_z e = c (insert z (e.map (Fin.castLEEmb hMN))). Apply hcfs to c_z to obtain color b, size m ≥ k, and pairwise disjoint V : Fin d → Finset (Fin M) of cardinality m. For each i : Fin d, pick an injection Fin k → V i (via Finset.orderEmbOfFin or Finset.exists_subset_card_eq + Fintype.equivFin) to define (f z).2 i : Fin k → Fin M, and set (f z).1 = b. Classical.choose packages f, and the four properties follow directly from injectivity and the CFS coloring guarantee. -/
lemma extract_link_tuple (N M d k : ℕ) (hMN : M ≤ N) (c : Finset (Fin N) → Bool) (hcfs : ∀ c' : Finset (Fin M) → Bool, ∃ (b : Bool) (m : ℕ) (V : Fin d → Finset (Fin M)), k ≤ m ∧ Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧ (∀ i : Fin d, (V i).card = m) ∧ (∀ i j l : Fin d, i < j → j < l → ∀ x ∈ V i, ∀ y ∈ V j, ∀ z ∈ V l, c' {x, y, z} = b)) : ∃ f : Fin N → Bool × (Fin d → Fin k → Fin M), ∀ z : Fin N, Pairwise (fun i j ↦ Disjoint ((Finset.univ.image ((f z).2 i)).map (Fin.castLEEmb hMN)) ((Finset.univ.image ((f z).2 j)).map (Fin.castLEEmb hMN))) ∧ (∀ i : Fin d, ((Finset.univ.image ((f z).2 i)).map (Fin.castLEEmb hMN)).card = k) ∧ (∀ i : Fin d, ∀ x ∈ (Finset.univ.image ((f z).2 i)).map (Fin.castLEEmb hMN), x.val < M) ∧ (∀ i j l : Fin d, i < j → j < l → ∀ x ∈ (Finset.univ.image ((f z).2 i)).map (Fin.castLEEmb hMN), ∀ y ∈ (Finset.univ.image ((f z).2 j)).map (Fin.castLEEmb hMN), ∀ u ∈ (Finset.univ.image ((f z).2 l)).map (Fin.castLEEmb hMN), c (insert z {x, y, u}) = (f z).1) := by
  have hpointwise : ∀ z : Fin N,
      ∃ p : Bool × (Fin d → Fin k → Fin M),
        Pairwise (fun i j ↦ Disjoint ((Finset.univ.image (p.2 i)).map (Fin.castLEEmb hMN))
          ((Finset.univ.image (p.2 j)).map (Fin.castLEEmb hMN))) ∧
        (∀ i : Fin d, ((Finset.univ.image (p.2 i)).map (Fin.castLEEmb hMN)).card = k) ∧
        (∀ i : Fin d, ∀ x ∈ (Finset.univ.image (p.2 i)).map (Fin.castLEEmb hMN), x.val < M) ∧
        (∀ i j l : Fin d, i < j → j < l →
          ∀ x ∈ (Finset.univ.image (p.2 i)).map (Fin.castLEEmb hMN),
          ∀ y ∈ (Finset.univ.image (p.2 j)).map (Fin.castLEEmb hMN),
          ∀ u ∈ (Finset.univ.image (p.2 l)).map (Fin.castLEEmb hMN),
          c (insert z {x, y, u}) = p.1) := by
    intro z
    let cz : Finset (Fin M) → Bool := fun e ↦ c (insert z (e.map (Fin.castLEEmb hMN)))
    obtain ⟨b, m, V, hkm, hdisj, hcard, hcol⟩ := hcfs cz
    let g : Fin d → Fin k → Fin M := fun i t ↦ (V i).orderEmbOfFin (hcard i) (Fin.castLE hkm t)
    have hg_inj : ∀ i : Fin d, Function.Injective (g i) := by
      intro i t₁ t₂ ht
      have hcast : Fin.castLE hkm t₁ = Fin.castLE hkm t₂ :=
        ((V i).orderEmbOfFin (hcard i)).injective ht
      exact Fin.ext (by simpa using congrArg Fin.val hcast)
    have hsub : ∀ i : Fin d, Finset.univ.image (g i) ⊆ V i := by
      intro i x hx
      rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      exact Finset.orderEmbOfFin_mem (V i) (hcard i) (Fin.castLE hkm t)
    refine ⟨(b, g), ?_, ?_, ?_, ?_⟩
    · intro i j hij
      simpa using ((hdisj hij).mono (hsub i) (hsub j))
    · intro i
      rw [Finset.card_map, Finset.card_image_of_injective _ (hg_inj i), Finset.card_fin]
    · intro i x hx
      rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
      exact a.isLt
    · intro i j l hij hjl x hx y hy u hu
      rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
      rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
      rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
      have h := hcol i j l hij hjl x' (hsub i hx') y' (hsub j hy') u' (hsub l hu')
      simpa only [cz, Finset.map_insert, Finset.map_singleton] using h
  choose f hf using hpointwise
  exact ⟨f, hf⟩

/-- By contradiction: if every fiber (S.filter (fun x ↦ f x = y)).card < q, then summing over y ∈ Finset.univ gives S.card = ∑ y, (S.filter (fun x ↦ f x = y)).card < Fintype.card β * q (using hβ : 0 < Fintype.card β and Finset.sum_lt_sum_of_nonempty), contradicting hcard. -/
lemma pigeonhole_fiber {α β : Type*} [Fintype β] [DecidableEq β] (S : Finset α) (f : α → β) (q : ℕ) (hβ : 0 < Fintype.card β) (hcard : Fintype.card β * q ≤ S.card) : ∃ y : β, q ≤ (S.filter (fun x ↦ f x = y)).card := by
  by_contra h
  push_neg at h
  have hne : (Finset.univ : Finset β).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hβ)
  have hsum_eq : ∑ y : β, (S.filter (fun x ↦ f x = y)).card = S.card := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := Finset.univ)
      (fun x _ ↦ Finset.mem_univ (f x))).symm
  have hsum_lt : ∑ y : β, (S.filter (fun x ↦ f x = y)).card < ∑ _y : β, q :=
    Finset.sum_lt_sum_of_nonempty hne (fun y _ ↦ h y)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_lt
  omega

/-- Set d = 4 * d0 ≥ 4. Apply Erdos161.T3.graph_ramsey_and_cfs_theorem2 to d to get c_d > 0 and threshold M0. Apply link_params_eventually to get c1 > 0 and eventually k, M with M0 ≤ M ≤ N, k ≥ c1 (log N)^(1/3), k ≤ c_d sqrt(log M), and 2 * M^(d*k) * (d*k) ≤ N - M. Apply extract_link_tuple to get f : Fin N → Bool × (Fin d → Fin k → Fin M). Restrict S to {z : Fin N | M ≤ z.val} (of card N - M). The codomain has cardinality 2 * M^(d*k), so pigeonhole_fiber yields a fiber B ⊆ S of size ≥ d * k = 4 * (d0 * k) sharing a common color b and tuple W : Fin d → Finset (Fin N) inside {x | x.val < M}, hence Disjoint A B where A = Finset.univ.biUnion W. Set M_part = d0 * k and apply cross_triple_density_bound. -/
lemma cfs11_on_link_t4 (d0 : ℕ) (hd0 : 1 ≤ d0) : ∃ c0 : ℝ, 0 < c0 ∧ ∀ᶠ N : ℕ in atTop, ∀ c : Finset (Fin N) → Bool, ∃ (b : Bool) (M_part : ℕ) (A B : Finset (Fin N)), c0 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 3) ≤ (M_part : ℝ) ∧ Disjoint A B ∧ A.card = 4 * M_part ∧ 4 * M_part ≤ B.card ∧ (1 - 3 / ((4 * d0 : ℕ) : ℝ)) * (((A.powersetCard 3).card * B.card : ℕ) : ℝ) ≤ ((((A.powersetCard 3 ×ˢ B).filter (fun p ↦ c (insert p.2 p.1) = b)).card : ℕ) : ℝ) := by
  let d : ℕ := 4 * d0
  have hd4 : 4 ≤ d := by omega
  have hd3 : 3 ≤ d := by omega
  obtain ⟨c_d, hc_d_pos, hev_cfs⟩ := Erdos161.T3.graph_ramsey_and_cfs_theorem2 d hd3
  rw [Filter.eventually_atTop] at hev_cfs
  obtain ⟨M0, hM0⟩ := hev_cfs
  obtain ⟨c1, hc1_pos, hev_params⟩ := link_params_eventually d hd4 c_d hc_d_pos M0
  refine ⟨c1, hc1_pos, ?_⟩
  filter_upwards [hev_params] with N hparams
  intro c
  obtain ⟨k, M, hk1, hM1, hM_ge_M0, hMN, hk_lower, hk_upper, hcomb⟩ := hparams
  have hcfs : ∀ c' : Finset (Fin M) → Bool,
      ∃ (b : Bool) (m : ℕ) (V : Fin d → Finset (Fin M)),
        k ≤ m ∧ Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧
        (∀ i : Fin d, (V i).card = m) ∧
        (∀ i j l : Fin d, i < j → j < l →
          ∀ x ∈ V i, ∀ y ∈ V j, ∀ z ∈ V l, c' {x, y, z} = b) := by
    intro c'
    obtain ⟨b, m, V, hm, hdisj, hcard, hcol⟩ := hM0 M hM_ge_M0 c'
    have hkm : k ≤ m := by
      have : (k : ℝ) ≤ (m : ℝ) := le_trans hk_upper hm
      exact_mod_cast this
    exact ⟨b, m, V, hkm, hdisj, hcard, hcol⟩
  obtain ⟨f, hf⟩ := extract_link_tuple N M d k hMN c hcfs
  let S : Finset (Fin N) := Finset.univ.filter (fun z : Fin N ↦ M ≤ z.val)
  have hS_lt : (Finset.univ.filter (fun z : Fin N ↦ z.val < M)).card = M := by
    have heq : Finset.univ.filter (fun z : Fin N ↦ z.val < M) =
        (Finset.univ : Finset (Fin M)).map (Fin.castLEEmb hMN) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      constructor
      · intro hz
        exact ⟨⟨z.val, hz⟩, Fin.ext rfl⟩
      · rintro ⟨a, rfl⟩
        exact a.isLt
    rw [heq, Finset.card_map, Finset.card_fin]
  have hS_card : S.card = N - M := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun z : Fin N ↦ z.val < M)
    have hnot : Finset.univ.filter (fun z : Fin N ↦ ¬ z.val < M) = S := by
      ext z
      simp [S, not_lt]
    rw [hS_lt, hnot, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  have hβ_card : Fintype.card (Bool × (Fin d → Fin k → Fin M)) = 2 * M ^ (d * k) := by
    simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm]
  have hβ_pos : 0 < Fintype.card (Bool × (Fin d → Fin k → Fin M)) := by
    rw [hβ_card]
    positivity
  have hcard_pigeon : Fintype.card (Bool × (Fin d → Fin k → Fin M)) * (d * k) ≤ S.card := by
    rw [hβ_card, hS_card]
    exact hcomb
  obtain ⟨y, hy⟩ := pigeonhole_fiber S f (d * k) hβ_pos hcard_pigeon
  let B : Finset (Fin N) := S.filter (fun z ↦ f z = y)
  have hB_card : d * k ≤ B.card := hy
  have hdk_pos : 0 < d * k := Nat.mul_pos (by omega) (by omega)
  obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (lt_of_lt_of_le hdk_pos hB_card)
  have hz0_eq : f z0 = y := (Finset.mem_filter.mp hz0).2
  let b : Bool := y.1
  let W : Fin d → Finset (Fin N) := fun i ↦ (Finset.univ.image (y.2 i)).map (Fin.castLEEmb hMN)
  let A : Finset (Fin N) := Finset.univ.biUnion W
  let M_part : ℕ := d0 * k
  have hfz0 := hf z0
  rw [hz0_eq] at hfz0
  have hdisjW : Pairwise (fun i j ↦ Disjoint (W i) (W j)) := hfz0.1
  have hWcard : ∀ i : Fin d, (W i).card = k := hfz0.2.1
  have hWlt : ∀ i : Fin d, ∀ x ∈ W i, x.val < M := hfz0.2.2.1
  have hcol : ∀ i j l : Fin d, i < j → j < l →
      ∀ x ∈ W i, ∀ y' ∈ W j, ∀ u ∈ W l, ∀ z ∈ B, c (insert z {x, y', u}) = b := by
    intro i j l hij hjl x hx y' hy' u hu z hz
    have hfz := (hf z).2.2.2
    have hfz_eq : f z = y := (Finset.mem_filter.mp hz).2
    rw [hfz_eq] at hfz
    exact hfz i j l hij hjl x hx y' hy' u hu
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_biUnion.mp hxA with ⟨i, _, hxi⟩
    have hlt : x.val < M := hWlt i x hxi
    have hge : M ≤ x.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hxB).1).2
    omega
  have hbound := cross_triple_density_bound N d k hd3 hk1 W B hdisjW hWcard c b hcol
  have hM_part_ge : c1 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 3) ≤ (M_part : ℝ) := by
    have hk_le : k ≤ M_part := by
      dsimp [M_part]
      calc k = 1 * k := (one_mul k).symm
        _ ≤ d0 * k := Nat.mul_le_mul_right k hd0
    exact le_trans hk_lower (by exact_mod_cast hk_le)
  have hA_card : A.card = 4 * M_part := by
    rw [hbound.1]
    dsimp [d, M_part]
    ring
  have hB_ge : 4 * M_part ≤ B.card := by
    have hmul : 4 * M_part = d * k := by dsimp [d, M_part]; ring
    omega
  exact ⟨b, M_part, A, B, hM_part_ge, hdisjAB, hA_card, hB_ge, hbound.2⟩

/-- Average the count of col-colored 4-edges in X = A' ∪ B' over all pairs (A', B') ∈ A.powersetCard a ×ˢ B.powersetCard b_sz. Every such X has |X| = a + b_sz, so hbal bounds the average between α * C(a+b_sz, 4) and (1-α) * C(a+b_sz, 4). By double counting, each 4-edge e ⊆ A ∪ B with |e ∩ A| = j appears in exactly C(|A|-j, a-j) * C(|B|-(4-j), b_sz-(4-j)) pairs (A', B'). Using the identity C(|A|-j, a-j) / C(|A|, a) = C(a, j) / C(|A|, j) (and similarly for B), dividing by C(|A|, a) * C(|B|, b_sz) yields the weighted sum over j ∈ Finset.range 5. -/
lemma hypergeom_avg_identity (N : ℕ) (A B : Finset (Fin N)) (hdisj : Disjoint A B) (hA : 4 ≤ A.card) (hB : 4 ≤ B.card) (a b_sz : ℕ) (ha : a ≤ A.card) (hb : b_sz ≤ B.card) (hab : 4 ≤ a + b_sz) (c : Finset (Fin N) → Bool) (col : Bool) (α : ℝ) (hbal : ∀ X : Finset (Fin N), a + b_sz ≤ X.card → α * ((X.card.choose 4 : ℕ) : ℝ) ≤ ((((X.powersetCard 4).filter (fun e ↦ c e = col)).card : ℕ) : ℝ) ∧ ((((X.powersetCard 4).filter (fun e ↦ c e = col)).card : ℕ) : ℝ) ≤ (1 - α) * ((X.card.choose 4 : ℕ) : ℝ)) : α * (((a + b_sz).choose 4 : ℕ) : ℝ) ≤ ∑ j ∈ Finset.range 5, (((((A ∪ B).powersetCard 4).filter (fun e ↦ (e ∩ A).card = j ∧ c e = col)).card : ℝ) / ((A.card.choose j * B.card.choose (4 - j) : ℕ) : ℝ)) * ((a.choose j * b_sz.choose (4 - j) : ℕ) : ℝ) ∧ ∑ j ∈ Finset.range 5, (((((A ∪ B).powersetCard 4).filter (fun e ↦ (e ∩ A).card = j ∧ c e = col)).card : ℝ) / ((A.card.choose j * B.card.choose (4 - j) : ℕ) : ℝ)) * ((a.choose j * b_sz.choose (4 - j) : ℕ) : ℝ) ≤ (1 - α) * (((a + b_sz).choose 4 : ℕ) : ℝ) := by
  have _ := hab
  have hsubset_card : ∀ (S T : Finset (Fin N)) (k : ℕ), T ⊆ S →
      ((S.powersetCard k).filter (fun X ↦ T ⊆ X)).card * S.card.choose T.card =
        S.card.choose k * k.choose T.card := by
    intro S T k hTS
    by_cases hTk : T.card ≤ k
    · have hcard : ((S.powersetCard k).filter (fun X ↦ T ⊆ X)).card =
          (S.card - T.card).choose (k - T.card) := by
        rw [← Finset.card_sdiff_of_subset hTS, ← Finset.card_powersetCard]
        symm
        refine Finset.card_bij (fun Y _ ↦ Y ∪ T) ?_ ?_ ?_
        · intro Y hY
          rw [Finset.mem_powersetCard] at hY
          have hdisjY : Disjoint Y T :=
            disjoint_sdiff_self_left.mono_left hY.1
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.union_subset (hY.1.trans Finset.sdiff_subset) hTS, ?_⟩,
            Finset.subset_union_right⟩
          rw [Finset.card_union_of_disjoint hdisjY, hY.2, Nat.sub_add_cancel hTk]
        · intro Y₁ hY₁ Y₂ hY₂ heq
          have h1 : Y₁ ⊆ S \ T := (Finset.mem_powersetCard.mp hY₁).1
          have h2 : Y₂ ⊆ S \ T := (Finset.mem_powersetCard.mp hY₂).1
          have hd1 : Disjoint Y₁ T := disjoint_sdiff_self_left.mono_left h1
          have hd2 : Disjoint Y₂ T := disjoint_sdiff_self_left.mono_left h2
          calc Y₁ = (Y₁ ∪ T) \ T := (Finset.union_sdiff_cancel_right hd1).symm
            _ = (Y₂ ∪ T) \ T := by rw [heq]
            _ = Y₂ := Finset.union_sdiff_cancel_right hd2
        · intro X hX
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hX
          refine ⟨X \ T, ?_, Finset.sdiff_union_of_subset hX.2⟩
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.sdiff_subset_sdiff hX.1.1 (Finset.Subset.refl T),
            by rw [Finset.card_sdiff_of_subset hX.2, hX.1.2]⟩
      rw [hcard, mul_comm]
      exact (Nat.choose_mul (n := S.card) hTk).symm
    · have hempty : (S.powersetCard k).filter (fun X ↦ T ⊆ X) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro X hX hTX
        have hXc : X.card = k := (Finset.mem_powersetCard.mp hX).2
        have := Finset.card_le_card hTX
        omega
      rw [hempty, Finset.card_empty, zero_mul, Nat.choose_eq_zero_of_lt (not_le.mp hTk), mul_zero]
  let P : Finset (Finset (Fin N) × Finset (Fin N)) :=
    A.powersetCard a ×ˢ B.powersetCard b_sz
  let E : Finset (Finset (Fin N)) :=
    ((A ∪ B).powersetCard 4).filter (fun e ↦ c e = col)
  have hP_card : P.card = A.card.choose a * B.card.choose b_sz := by
    simp [P]
  have hP_pos_nat : 0 < P.card := by
    rw [hP_card]
    exact Nat.mul_pos (Nat.choose_pos ha) (Nat.choose_pos hb)
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP_pos_nat
  have hp_card : ∀ p ∈ P, (p.1 ∪ p.2).card = a + b_sz := by
    intro p hp
    simp only [P, Finset.mem_product, Finset.mem_powersetCard] at hp
    rw [Finset.card_union_of_disjoint (hdisj.mono hp.1.1 hp.2.1), hp.1.2, hp.2.2]
  have hp_edges : ∀ p ∈ P,
      ((p.1 ∪ p.2).powersetCard 4).filter (fun e ↦ c e = col) =
        E.filter (fun e ↦ e ⊆ p.1 ∪ p.2) := by
    intro p hp
    simp only [P, Finset.mem_product, Finset.mem_powersetCard] at hp
    ext e
    simp only [E, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨he, hcard⟩, hc⟩
      exact ⟨⟨⟨he.trans (Finset.union_subset_union hp.1.1 hp.2.1), hcard⟩, hc⟩, he⟩
    · rintro ⟨⟨⟨_, hcard⟩, hc⟩, he⟩
      exact ⟨⟨he, hcard⟩, hc⟩
  have hdouble :
      ∑ p ∈ P, (((p.1 ∪ p.2).powersetCard 4).filter (fun e ↦ c e = col)).card =
        ∑ e ∈ E, (P.filter (fun p ↦ e ⊆ p.1 ∪ p.2)).card := by
    calc ∑ p ∈ P, (((p.1 ∪ p.2).powersetCard 4).filter (fun e ↦ c e = col)).card
        = ∑ p ∈ P, (E.filter (fun e ↦ e ⊆ p.1 ∪ p.2)).card :=
            Finset.sum_congr rfl (fun p hp ↦ by rw [hp_edges p hp])
      _ = ∑ p ∈ P, ∑ e ∈ E, if e ⊆ p.1 ∪ p.2 then 1 else 0 := by
            refine Finset.sum_congr rfl (fun p _ ↦ ?_)
            rw [Finset.card_filter]
      _ = ∑ e ∈ E, ∑ p ∈ P, if e ⊆ p.1 ∪ p.2 then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ E, (P.filter (fun p ↦ e ⊆ p.1 ∪ p.2)).card := by
            refine Finset.sum_congr rfl (fun e _ ↦ ?_)
            rw [Finset.card_filter]
  have he_count : ∀ e ∈ E,
      (P.filter (fun p ↦ e ⊆ p.1 ∪ p.2)).card *
        (A.card.choose (e ∩ A).card * B.card.choose (4 - (e ∩ A).card)) =
      P.card * (a.choose (e ∩ A).card * b_sz.choose (4 - (e ∩ A).card)) := by
    intro e he
    have he_sub : e ⊆ A ∪ B := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).1
    have he_card : e.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
    have he_union : e = (e ∩ A) ∪ (e ∩ B) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr he_sub]
    have he_disj : Disjoint (e ∩ A) (e ∩ B) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have heB_card : (e ∩ B).card = 4 - (e ∩ A).card := by
      have hsum : (e ∩ A).card + (e ∩ B).card = 4 := by
        rw [← Finset.card_union_of_disjoint he_disj, ← he_union, he_card]
      omega
    have hfilt : P.filter (fun p ↦ e ⊆ p.1 ∪ p.2) =
        ((A.powersetCard a).filter (fun A' ↦ e ∩ A ⊆ A')) ×ˢ
        ((B.powersetCard b_sz).filter (fun B' ↦ e ∩ B ⊆ B')) := by
      ext ⟨A', B'⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨⟨hA'A, hA'c⟩, ⟨hB'B, hB'c⟩⟩, heAB⟩
        refine ⟨⟨⟨hA'A, hA'c⟩, ?_⟩, ⟨⟨hB'B, hB'c⟩, ?_⟩⟩
        · intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxe, hxA⟩
          rcases Finset.mem_union.mp (heAB hxe) with hxA' | hxB'
          · exact hxA'
          · exact absurd (hB'B hxB') (Finset.disjoint_left.mp hdisj hxA)
        · intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxe, hxB⟩
          rcases Finset.mem_union.mp (heAB hxe) with hxA' | hxB'
          · exact absurd (hA'A hxA') (Finset.disjoint_right.mp hdisj hxB)
          · exact hxB'
      · rintro ⟨⟨⟨hA'A, hA'c⟩, h1⟩, ⟨⟨hB'B, hB'c⟩, h2⟩⟩
        refine ⟨⟨⟨hA'A, hA'c⟩, ⟨hB'B, hB'c⟩⟩, ?_⟩
        rw [he_union]
        exact Finset.union_subset_union h1 h2
    rw [hfilt, Finset.card_product, hP_card, ← heB_card]
    have h1 := hsubset_card A (e ∩ A) a Finset.inter_subset_right
    have h2 := hsubset_card B (e ∩ B) b_sz Finset.inter_subset_right
    calc (((A.powersetCard a).filter (fun A' ↦ e ∩ A ⊆ A')).card *
          ((B.powersetCard b_sz).filter (fun B' ↦ e ∩ B ⊆ B')).card) *
          (A.card.choose (e ∩ A).card * B.card.choose (e ∩ B).card)
        = (((A.powersetCard a).filter (fun A' ↦ e ∩ A ⊆ A')).card * A.card.choose (e ∩ A).card) *
          (((B.powersetCard b_sz).filter (fun B' ↦ e ∩ B ⊆ B')).card * B.card.choose (e ∩ B).card) := by
          ring
      _ = (A.card.choose a * a.choose (e ∩ A).card) *
          (B.card.choose b_sz * b_sz.choose (e ∩ B).card) := by rw [h1, h2]
      _ = (A.card.choose a * B.card.choose b_sz) *
          (a.choose (e ∩ A).card * b_sz.choose (e ∩ B).card) := by ring
  have hsum_eq :
      ((∑ p ∈ P, (((p.1 ∪ p.2).powersetCard 4).filter (fun e ↦ c e = col)).card : ℕ) : ℝ) =
      (P.card : ℝ) *
        ∑ j ∈ Finset.range 5,
          (((((A ∪ B).powersetCard 4).filter (fun e ↦ (e ∩ A).card = j ∧ c e = col)).card : ℝ) /
            ((A.card.choose j * B.card.choose (4 - j) : ℕ) : ℝ)) *
          ((a.choose j * b_sz.choose (4 - j) : ℕ) : ℝ) := by
    rw [hdouble, Nat.cast_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range 5) (g := fun e ↦ (e ∩ A).card)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      have hj4 : j ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hdenom_pos : (0 : ℝ) < ((A.card.choose j * B.card.choose (4 - j) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.choose_pos (le_trans hj4 hA))
          (Nat.choose_pos (le_trans (Nat.sub_le 4 j) hB))
      have hfilt_eq : E.filter (fun e ↦ (e ∩ A).card = j) =
          ((A ∪ B).powersetCard 4).filter (fun e ↦ (e ∩ A).card = j ∧ c e = col) := by
        ext e
        simp only [E, Finset.mem_filter]
        tauto
      have hterm : ∀ e ∈ E.filter (fun e ↦ (e ∩ A).card = j),
          ((P.filter (fun p ↦ e ⊆ p.1 ∪ p.2)).card : ℝ) =
          (P.card : ℝ) * (((a.choose j * b_sz.choose (4 - j) : ℕ) : ℝ) /
            ((A.card.choose j * B.card.choose (4 - j) : ℕ) : ℝ)) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heE, hej⟩
        have hnat := he_count e heE
        rw [hej] at hnat
        have hreal : ((P.filter (fun p ↦ e ⊆ p.1 ∪ p.2)).card : ℝ) *
            ((A.card.choose j * B.card.choose (4 - j) : ℕ) : ℝ) =
            (P.card : ℝ) * ((a.choose j * b_sz.choose (4 - j) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [mul_div_assoc', eq_div_iff (ne_of_gt hdenom_pos)]
        exact hreal
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hfilt_eq]
      ring
    · intro e he
      rw [Finset.mem_range]
      have he_card : e.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
      have hle : (e ∩ A).card ≤ e.card := Finset.card_le_card Finset.inter_subset_left
      omega
  have hlower :
      (P.card : ℝ) * (α * (((a + b_sz).choose 4 : ℕ) : ℝ)) ≤
      ((∑ p ∈ P, (((p.1 ∪ p.2).powersetCard 4).filter (fun e ↦ c e = col)).card : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    calc (P.card : ℝ) * (α * (((a + b_sz).choose 4 : ℕ) : ℝ))
        = ∑ _p ∈ P, α * (((a + b_sz).choose 4 : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P, ((((p.1 ∪ p.2).powersetCard 4).filter (fun e ↦ c e = col)).card : ℝ) := by
            refine Finset.sum_le_sum (fun p hp ↦ ?_)
            have h := (hbal (p.1 ∪ p.2) (le_of_eq (hp_card p hp).symm)).1
            rwa [hp_card p hp] at h
  have hupper :
      ((∑ p ∈ P, (((p.1 ∪ p.2).powersetCard 4).filter (fun e ↦ c e = col)).card : ℕ) : ℝ) ≤
      (P.card : ℝ) * ((1 - α) * (((a + b_sz).choose 4 : ℕ) : ℝ)) := by
    rw [Nat.cast_sum]
    calc ∑ p ∈ P, ((((p.1 ∪ p.2).powersetCard 4).filter (fun e ↦ c e = col)).card : ℝ)
        ≤ ∑ _p ∈ P, (1 - α) * (((a + b_sz).choose 4 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum (fun p hp ↦ ?_)
            have h := (hbal (p.1 ∪ p.2) (le_of_eq (hp_card p hp).symm)).2
            rwa [hp_card p hp] at h
      _ = (P.card : ℝ) * ((1 - α) * (((a + b_sz).choose 4 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq] at hlower hupper
  exact ⟨le_of_mul_le_mul_left hlower hP_pos, le_of_mul_le_mul_left hupper hP_pos⟩

/-- Case split on j ∈ Finset.range 5 (j = 0, 1, 2, 3, 4). In each case, both numerator and denominator are degree-4 polynomials in M with explicit leading coefficients. Dividing numerator and denominator by M^4 and using tendsto_const_div_atTop_nhds_zero_nat yields the limit (Nat.choose 4 j) * p^j * (1-p)^(4-j) for p = 2/5 and p = 4/5. -/
lemma bernstein_weight_tendsto (j : ℕ) (hj : j ∈ Finset.range 5) : Tendsto (fun M : ℕ ↦ ((((2 * M).choose j * (3 * M).choose (4 - j) : ℕ) : ℝ) / (((5 * M).choose 4 : ℕ) : ℝ))) atTop (nhds ((Nat.choose 4 j : ℝ) * (2 / 5 : ℝ) ^ j * (3 / 5 : ℝ) ^ (4 - j))) ∧ Tendsto (fun M : ℕ ↦ ((((4 * M).choose j * M.choose (4 - j) : ℕ) : ℝ) / (((5 * M).choose 4 : ℕ) : ℝ))) atTop (nhds ((Nat.choose 4 j : ℝ) * (4 / 5 : ℝ) ^ j * (1 / 5 : ℝ) ^ (4 - j))) := by
  have hj4 : j ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose_lim : ∀ (a k : ℕ), 1 ≤ a →
      Tendsto (fun M : ℕ ↦ (((a * M).choose k : ℕ) : ℝ) / (M : ℝ) ^ k)
        atTop (nhds ((a : ℝ) ^ k / (k.factorial : ℝ))) := by
    intro a k ha
    have hprod : Tendsto (fun M : ℕ ↦ ∏ i ∈ Finset.range k, ((a : ℝ) - (i : ℝ) / (M : ℝ)))
        atTop (nhds ((a : ℝ) ^ k)) := by
      have h1 : Tendsto (fun M : ℕ ↦ ∏ i ∈ Finset.range k, ((a : ℝ) - (i : ℝ) / (M : ℝ)))
          atTop (nhds (∏ _i ∈ Finset.range k, (a : ℝ))) := by
        refine tendsto_finsetProd (Finset.range k) (fun i _ ↦ ?_)
        have hzero : Tendsto (fun M : ℕ ↦ (i : ℝ) / (M : ℝ)) atTop (nhds 0) :=
          tendsto_const_div_atTop_nhds_zero_nat (i : ℝ)
        simpa using tendsto_const_nhds.sub hzero
      simpa [Finset.prod_const, Finset.card_range] using h1
    have hdiv : Tendsto (fun M : ℕ ↦ (∏ i ∈ Finset.range k, ((a : ℝ) - (i : ℝ) / (M : ℝ))) / (k.factorial : ℝ))
        atTop (nhds ((a : ℝ) ^ k / (k.factorial : ℝ))) :=
      hprod.div_const (k.factorial : ℝ)
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (max k 1)] with M hM
    have hMk : k ≤ M := le_trans (le_max_left k 1) hM
    have hM1 : 1 ≤ M := le_trans (le_max_right k 1) hM
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hdesc_nat : (k.factorial : ℝ) * (((a * M).choose k : ℕ) : ℝ) =
        ∏ i ∈ Finset.range k, ((a : ℝ) * (M : ℝ) - (i : ℝ)) := by
      have h1 : ((k.factorial * (a * M).choose k : ℕ) : ℝ) = (((a * M).descFactorial k : ℕ) : ℝ) := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (a * M) k).symm
      rw [Nat.cast_mul] at h1
      rw [h1, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl (fun i hi ↦ ?_)
      have hi_lt : i < k := Finset.mem_range.mp hi
      have hi_le : i ≤ a * M := by nlinarith
      rw [Nat.cast_sub hi_le, Nat.cast_mul]
    have hprod_eq : ∏ i ∈ Finset.range k, ((a : ℝ) - (i : ℝ) / (M : ℝ)) =
        (∏ i ∈ Finset.range k, ((a : ℝ) * (M : ℝ) - (i : ℝ))) / (M : ℝ) ^ k := by
      calc ∏ i ∈ Finset.range k, ((a : ℝ) - (i : ℝ) / (M : ℝ))
          = ∏ i ∈ Finset.range k, (((a : ℝ) * (M : ℝ) - (i : ℝ)) / (M : ℝ)) := by
              refine Finset.prod_congr rfl (fun i _ ↦ ?_)
              field_simp [hM_ne]
        _ = (∏ i ∈ Finset.range k, ((a : ℝ) * (M : ℝ) - (i : ℝ))) / (∏ _i ∈ Finset.range k, (M : ℝ)) := by
              rw [Finset.prod_div_distrib]
        _ = (∏ i ∈ Finset.range k, ((a : ℝ) * (M : ℝ) - (i : ℝ))) / (M : ℝ) ^ k := by
              simp [Finset.prod_const, Finset.card_range]
    rw [hprod_eq, ← hdesc_nat]
    field_simp [hM_ne, hfac_ne]
  have hratio : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
      Tendsto (fun M : ℕ ↦
        ((((a * M).choose j * (b * M).choose (4 - j) : ℕ) : ℝ) / (((5 * M).choose 4 : ℕ) : ℝ)))
        atTop (nhds ((Nat.choose 4 j : ℝ) * ((a : ℝ) / 5) ^ j * ((b : ℝ) / 5) ^ (4 - j))) := by
    intro a b ha hb
    have hnum := (hchoose_lim a j ha).mul (hchoose_lim b (4 - j) hb)
    have hden := hchoose_lim 5 4 (by omega)
    have hden_ne : ((5 : ℕ) : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ) ≠ 0 := by norm_num
    have hq := hnum.div hden hden_ne
    have hlim_eq :
        (((a : ℝ) ^ j / (j.factorial : ℝ)) * ((b : ℝ) ^ (4 - j) / ((4 - j).factorial : ℝ))) /
          (((5 : ℕ) : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)) =
        (Nat.choose 4 j : ℝ) * ((a : ℝ) / 5) ^ j * ((b : ℝ) / 5) ^ (4 - j) := by
      have hch : (Nat.choose 4 j : ℝ) * (j.factorial : ℝ) * ((4 - j).factorial : ℝ) = ((4 : ℕ).factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj4
      have h5 : (5 : ℝ) ^ 4 = (5 : ℝ) ^ j * (5 : ℝ) ^ (4 - j) := by
        rw [← pow_add, Nat.add_sub_of_le hj4]
      have hfj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hf4j : ((4 - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (4 - j))
      have hf4 : ((4 : ℕ).factorial : ℝ) ≠ 0 := by norm_num
      rw [div_pow, div_pow]
      push_cast
      rw [h5, ← hch]
      field_simp [hfj, hf4j, hf4]
    rw [hlim_eq] at hq
    refine hq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hMpow : (M : ℝ) ^ j * (M : ℝ) ^ (4 - j) = (M : ℝ) ^ 4 := by
      rw [← pow_add, Nat.add_sub_of_le hj4]
    simp only [Pi.div_apply, Nat.cast_mul]
    rw [div_mul_div_comm, hMpow, div_div_div_cancel_right₀ (pow_ne_zero 4 hM_ne)]
  constructor
  · simpa using hratio 2 3 (by omega) (by omega)
  · simpa [one_mul] using hratio 4 1 (by omega) (by omega)

/-- Direct linear arithmetic (linarith) using the dual nonnegative multipliers (27, 3375, 250, 1376) on the four constraints (h0, h4, hp1, hp2) together with h2 and h3 to eliminate ρ0, ρ1, ρ2, ρ3, ρ4 and yield 5028 * α ≤ 2058 + 4969 * ε. -/
lemma bernstein_4point_algebra (α ρ0 ρ1 ρ2 ρ3 ρ4 ε : ℝ) (h2 : 0 ≤ ρ2) (h3 : 1 - ε ≤ ρ3) (h0 : ρ0 ≤ 1 - α) (h4 : α ≤ ρ4) (hp1 : α - ε ≤ (16 / 625) * ρ4 + (96 / 625) * ρ3 + (216 / 625) * ρ2 + (216 / 625) * ρ1 + (81 / 625) * ρ0) (hp2 : (256 / 625) * ρ4 + (256 / 625) * ρ3 + (96 / 625) * ρ2 + (16 / 625) * ρ1 + (1 / 625) * ρ0 ≤ 1 - α + ε) : 5028 * α ≤ 2058 + 4969 * ε := by
  linarith

/-- Since 343 / 838 < α, we have 5028 * α > 2058, so pick ε > 0 with 2058 + 4969 * ε < 5028 * α. Choose d0 large enough that 3 / (4 * d0) ≤ ε, and apply cfs11_on_link_t4 to get c0 > 0. For large N, suppose balancedColoringThreshold N 4 α < M_part; then there is a coloring c balanced on all subsets of size ≥ M_part (and hence ≥ 4 * M_part and ≥ 5 * M_part). Applying cfs11_on_link_t4 gives disjoint A, B with |A| = 4 * M_part ≤ |B| and cross-triple density ρ3 ≥ 1 - ε. Since ρ_j ∈ [0, 1], applying hypergeom_avg_identity at (a, b) = (2*M_part, 3*M_part) and (4*M_part, M_part), together with balance on A (giving ρ4 ≥ α) and B (giving ρ0 ≤ 1 - α) and bernstein_weight_tendsto for large M_part, produces the hypotheses of bernstein_4point_algebra, yielding 5028 * α ≤ 2058 + 4969 * ε, contradiction. Thus balancedColoringThreshold N 4 α ≥ M_part ≥ c0 * (log N)^(1/3). -/
lemma t4_window_lower_bound (α : ℝ) (hα1 : 343 / 838 < α) (hα2 : α < 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) ≤ (balancedColoringThreshold n 4 α : ℝ) := by
  have _ := hα2
  let ε : ℝ := (5028 * α - 2058) / 9938
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hαε : 2058 + 4969 * ε < 5028 * α := by dsimp [ε]; linarith
  let d0 : ℕ := Nat.ceil (3 / (4 * ε)) + 1
  have hd0 : 1 ≤ d0 := Nat.le_add_left 1 _
  have hd0_eps : 3 / ((4 * d0 : ℕ) : ℝ) ≤ ε := by
    have hceil : 3 / (4 * ε) ≤ (d0 : ℝ) := by
      dsimp [d0]
      push_cast
      linarith [Nat.le_ceil (3 / (4 * ε))]
    have h4d0_pos : (0 : ℝ) < ((4 * d0 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 4 * d0)
    rw [div_le_iff₀ h4d0_pos]
    have h3 : 3 ≤ (d0 : ℝ) * (4 * ε) := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ε)).mp hceil
    push_cast
    linarith
  obtain ⟨c0, hc0, hcfs⟩ := cfs11_on_link_t4 d0 hd0
  have hbern_all : ∀ᶠ M : ℕ in atTop,
      1 ≤ M ∧
      ∀ j ∈ Finset.range 5,
        ((((2 * M).choose j * (3 * M).choose (4 - j) : ℕ) : ℝ) / (((5 * M).choose 4 : ℕ) : ℝ)) ≤
          (Nat.choose 4 j : ℝ) * (2 / 5 : ℝ) ^ j * (3 / 5 : ℝ) ^ (4 - j) + ε / 5 ∧
        (Nat.choose 4 j : ℝ) * (4 / 5 : ℝ) ^ j * (1 / 5 : ℝ) ^ (4 - j) - ε / 5 ≤
          ((((4 * M).choose j * M.choose (4 - j) : ℕ) : ℝ) / (((5 * M).choose 4 : ℕ) : ℝ)) := by
    have h1 : ∀ j ∈ Finset.range 5, ∀ᶠ M : ℕ in atTop,
        ((((2 * M).choose j * (3 * M).choose (4 - j) : ℕ) : ℝ) / (((5 * M).choose 4 : ℕ) : ℝ)) ≤
          (Nat.choose 4 j : ℝ) * (2 / 5 : ℝ) ^ j * (3 / 5 : ℝ) ^ (4 - j) + ε / 5 ∧
        (Nat.choose 4 j : ℝ) * (4 / 5 : ℝ) ^ j * (1 / 5 : ℝ) ^ (4 - j) - ε / 5 ≤
          ((((4 * M).choose j * M.choose (4 - j) : ℕ) : ℝ) / (((5 * M).choose 4 : ℕ) : ℝ)) := by
      intro j hj
      have ht := bernstein_weight_tendsto j hj
      have ha := ht.1.eventually (Iio_mem_nhds (by linarith :
        (Nat.choose 4 j : ℝ) * (2 / 5 : ℝ) ^ j * (3 / 5 : ℝ) ^ (4 - j) <
        (Nat.choose 4 j : ℝ) * (2 / 5 : ℝ) ^ j * (3 / 5 : ℝ) ^ (4 - j) + ε / 5))
      have hb := ht.2.eventually (Ioi_mem_nhds (by linarith :
        (Nat.choose 4 j : ℝ) * (4 / 5 : ℝ) ^ j * (1 / 5 : ℝ) ^ (4 - j) - ε / 5 <
        (Nat.choose 4 j : ℝ) * (4 / 5 : ℝ) ^ j * (1 / 5 : ℝ) ^ (4 - j)))
      filter_upwards [ha, hb] with M hMa hMb
      exact ⟨le_of_lt hMa, le_of_lt hMb⟩
    have hall := (Filter.eventually_all_finset (Finset.range 5)).mpr h1
    filter_upwards [Filter.eventually_ge_atTop 1, hall] with M hM1 hMj
    exact ⟨hM1, hMj⟩
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp hbern_all
  have hlog_tendsto : Tendsto (fun N : ℕ ↦ c0 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 3)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc0
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 3)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hM0_ev : ∀ᶠ N : ℕ in atTop, (M0 : ℝ) ≤ c0 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 3) :=
    hlog_tendsto.eventually (Filter.eventually_ge_atTop (M0 : ℝ))
  refine ⟨c0, hc0, ?_⟩
  filter_upwards [hcfs, hM0_ev] with N hN hNM0
  let S : Set ℕ := {m | ∃ c : Finset (Fin N) → Bool, ∀ X : Finset (Fin N), m ≤ X.card →
    ∀ b : Bool, let count := ((X.powersetCard 4).filter (fun e ↦ c e = b)).card
    0 < count ∧ α * (X.card.choose 4 : ℝ) ≤ count}
  have hS_nonempty : S.Nonempty := by
    refine ⟨N + 1, fun _ ↦ false, fun X hX ↦ ?_⟩
    have hle : X.card ≤ N := by
      simpa using X.card_le_univ
    omega
  have hm_mem : balancedColoringThreshold N 4 α ∈ S := Nat.sInf_mem hS_nonempty
  obtain ⟨c, hc_bal⟩ := hm_mem
  obtain ⟨b, M_part, A, B, hM_part_ge, hdisjAB, hA_card, hB_ge, hcross⟩ := hN c
  suffices hle : M_part ≤ balancedColoringThreshold N 4 α by
    exact le_trans hM_part_ge (Nat.cast_le.mpr hle)
  by_contra hlt
  push_neg at hlt
  have hM_ge_M0 : M0 ≤ M_part := by
    exact_mod_cast le_trans hNM0 hM_part_ge
  obtain ⟨hM1, hbernM⟩ := hM0 M_part hM_ge_M0
  have hA4 : 4 ≤ A.card := by omega
  have hB4 : 4 ≤ B.card := by omega
  have hbal_both : ∀ X : Finset (Fin N), M_part ≤ X.card →
      α * ((X.card.choose 4 : ℕ) : ℝ) ≤ ((((X.powersetCard 4).filter (fun e ↦ c e = b)).card : ℕ) : ℝ) ∧
      ((((X.powersetCard 4).filter (fun e ↦ c e = b)).card : ℕ) : ℝ) ≤ (1 - α) * ((X.card.choose 4 : ℕ) : ℝ) := by
    intro X hX
    have hX' : balancedColoringThreshold N 4 α ≤ X.card := le_trans (le_of_lt hlt) hX
    have hb1 := (hc_bal X hX' b).2
    have hb2 := (hc_bal X hX' (!b)).2
    have hpart : ((X.powersetCard 4).filter (fun e ↦ c e = b)).card +
        ((X.powersetCard 4).filter (fun e ↦ c e = !b)).card = X.card.choose 4 := by
      have hnot : (X.powersetCard 4).filter (fun e ↦ c e = !b) =
          (X.powersetCard 4).filter (fun e ↦ ¬ (c e = b)) := by
        ext e
        simp only [Finset.mem_filter]
        cases c e <;> cases b <;> simp
      rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_powersetCard]
    have hpart_real : ((((X.powersetCard 4).filter (fun e ↦ c e = b)).card : ℕ) : ℝ) +
        ((((X.powersetCard 4).filter (fun e ↦ c e = !b)).card : ℕ) : ℝ) = ((X.card.choose 4 : ℕ) : ℝ) := by
      exact_mod_cast hpart
    exact ⟨hb1, by linarith⟩
  let ρ : ℕ → ℝ := fun j ↦
    (((((A ∪ B).powersetCard 4).filter (fun e ↦ (e ∩ A).card = j ∧ c e = b)).card : ℝ) /
      ((A.card.choose j * B.card.choose (4 - j) : ℕ) : ℝ))
  have hρ_nonneg : ∀ j : ℕ, 0 ≤ ρ j := fun j ↦ by dsimp [ρ]; positivity
  have hρ_le_one : ∀ j ∈ Finset.range 5, ρ j ≤ 1 := by
    intro j hj
    have hj4 : j ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdenom_pos : (0 : ℝ) < ((A.card.choose j * B.card.choose (4 - j) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.choose_pos (le_trans hj4 hA4))
        (Nat.choose_pos (le_trans (Nat.sub_le 4 j) hB4))
    dsimp [ρ]
    rw [div_le_one hdenom_pos]
    have hcard_le :
        (((A ∪ B).powersetCard 4).filter (fun e ↦ (e ∩ A).card = j ∧ c e = b)).card ≤
          A.card.choose j * B.card.choose (4 - j) := by
      have hrhs : A.card.choose j * B.card.choose (4 - j) =
          (A.powersetCard j ×ˢ B.powersetCard (4 - j)).card := by
        simp
      rw [hrhs]
      apply Finset.card_le_card_of_injOn (fun e ↦ (e ∩ A, e ∩ B))
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at he
        rcases he with ⟨⟨heAB, hecard⟩, hej, _⟩
        have he_union : e = (e ∩ A) ∪ (e ∩ B) := by
          rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr heAB]
        have he_disj : Disjoint (e ∩ A) (e ∩ B) :=
          hdisjAB.mono Finset.inter_subset_right Finset.inter_subset_right
        have heB_card : (e ∩ B).card = 4 - j := by
          have hsum : (e ∩ A).card + (e ∩ B).card = 4 := by
            rw [← Finset.card_union_of_disjoint he_disj, ← he_union, hecard]
          omega
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard]
        exact ⟨⟨Finset.inter_subset_right, hej⟩, ⟨Finset.inter_subset_right, heB_card⟩⟩
      · intro e₁ he₁ e₂ he₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at he₁ he₂
        simp only [Prod.mk.injEq] at heq
        have h1 : e₁ = (e₁ ∩ A) ∪ (e₁ ∩ B) := by
          rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr he₁.1.1]
        have h2 : e₂ = (e₂ ∩ A) ∪ (e₂ ∩ B) := by
          rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr he₂.1.1]
        rw [h1, h2, heq.1, heq.2]
    exact_mod_cast hcard_le
  have h2 : 0 ≤ ρ 2 := hρ_nonneg 2
  have h0 : ρ 0 ≤ 1 - α := by
    have hset : ((A ∪ B).powersetCard 4).filter (fun e ↦ (e ∩ A).card = 0 ∧ c e = b) =
        (B.powersetCard 4).filter (fun e ↦ c e = b) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨heAB, hcard⟩, h0c, hcb⟩
        have hempty : e ∩ A = ∅ := Finset.card_eq_zero.mp h0c
        refine ⟨⟨?_, hcard⟩, hcb⟩
        intro x hxe
        rcases Finset.mem_union.mp (heAB hxe) with hxA | hxB
        · exfalso
          have hx : x ∈ e ∩ A := Finset.mem_inter.mpr ⟨hxe, hxA⟩
          rw [hempty] at hx
          exact Finset.notMem_empty x hx
        · exact hxB
      · rintro ⟨⟨heB, hcard⟩, hcb⟩
        refine ⟨⟨heB.trans Finset.subset_union_right, hcard⟩, ?_, hcb⟩
        rw [Finset.card_eq_zero]
        ext x
        simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hxe hxA
        exact Finset.disjoint_left.mp hdisjAB hxA (heB hxe)
    have hB_pos : (0 : ℝ) < (B.card.choose 4 : ℝ) := by
      exact_mod_cast Nat.choose_pos hB4
    have hB_bal := (hbal_both B (by omega)).2
    dsimp [ρ]
    rw [hset]
    simp only [Nat.choose_zero_right, one_mul]
    exact (div_le_iff₀ hB_pos).mpr hB_bal
  have h4 : α ≤ ρ 4 := by
    have hset : ((A ∪ B).powersetCard 4).filter (fun e ↦ (e ∩ A).card = 4 ∧ c e = b) =
        (A.powersetCard 4).filter (fun e ↦ c e = b) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨_, hcard⟩, h4c, hcb⟩
        have heq : e ∩ A = e :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have heA : e ⊆ A := by
          rw [← heq]
          exact Finset.inter_subset_right
        exact ⟨⟨heA, hcard⟩, hcb⟩
      · rintro ⟨⟨heA, hcard⟩, hcb⟩
        refine ⟨⟨heA.trans Finset.subset_union_left, hcard⟩, ?_, hcb⟩
        rw [Finset.inter_eq_left.mpr heA, hcard]
    have hA_pos : (0 : ℝ) < (A.card.choose 4 : ℝ) := by
      exact_mod_cast Nat.choose_pos hA4
    have hA_bal := (hbal_both A (by omega)).1
    dsimp [ρ]
    rw [hset]
    simp only [Nat.choose_zero_right, mul_one]
    exact (le_div_iff₀ hA_pos).mpr hA_bal
  have h3 : 1 - ε ≤ ρ 3 := by
    have hcard_le :
        ((A.powersetCard 3 ×ˢ B).filter (fun p ↦ c (insert p.2 p.1) = b)).card ≤
          (((A ∪ B).powersetCard 4).filter (fun e ↦ (e ∩ A).card = 3 ∧ c e = b)).card := by
      apply Finset.card_le_card_of_injOn (fun p ↦ insert p.2 p.1)
      · rintro ⟨s, z⟩ hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hp
        rcases hp with ⟨⟨⟨hsA, hsc⟩, hzB⟩, hcb⟩
        have hzA : z ∉ A := Finset.disjoint_right.mp hdisjAB hzB
        have hzs : z ∉ s := fun h ↦ hzA (hsA h)
        have hinter : insert z s ∩ A = s := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxs, hxA⟩
            · exact absurd hxA hzA
            · exact hxs
          · intro hxs
            exact ⟨Or.inr hxs, hsA hxs⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨?_, ?_⟩, ?_, hcb⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact Finset.mem_union_right A hzB
          · exact Finset.mem_union_left B (hsA hxs)
        · rw [Finset.card_insert_of_notMem hzs, hsc]
        · rw [hinter, hsc]
      · rintro ⟨s₁, z₁⟩ hp₁ ⟨s₂, z₂⟩ hp₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hp₁ hp₂
        rcases hp₁ with ⟨⟨⟨hs₁A, _⟩, hz₁B⟩, _⟩
        rcases hp₂ with ⟨⟨⟨hs₂A, _⟩, hz₂B⟩, _⟩
        have hz₁A : z₁ ∉ A := Finset.disjoint_right.mp hdisjAB hz₁B
        have hz₂A : z₂ ∉ A := Finset.disjoint_right.mp hdisjAB hz₂B
        have hs_eq : s₁ = s₂ := by
          ext x
          have hmem := Finset.ext_iff.mp heq x
          simp only [Finset.mem_insert] at hmem
          constructor
          · intro hx
            rcases hmem.mp (Or.inr hx) with rfl | hx2
            · exact absurd (hs₁A hx) hz₂A
            · exact hx2
          · intro hx
            rcases hmem.mpr (Or.inr hx) with rfl | hx1
            · exact absurd (hs₂A hx) hz₁A
            · exact hx1
        have hz_eq : z₁ = z₂ := by
          have hmem := Finset.ext_iff.mp heq z₁
          simp only [Finset.mem_insert, true_or, true_iff] at hmem
          rcases hmem with rfl | hz₁s₂
          · rfl
          · exact absurd (hs₂A hz₁s₂) hz₁A
        exact Prod.ext hs_eq hz_eq
    have hdenom_eq : (A.powersetCard 3).card * B.card = A.card.choose 3 * B.card.choose (4 - 3) := by
      simp
    have hdenom_pos : (0 : ℝ) < ((A.card.choose 3 * B.card.choose (4 - 3) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega : 3 ≤ A.card))
        (Nat.choose_pos (by omega : 4 - 3 ≤ B.card))
    have hcard_real :
        ((((A.powersetCard 3 ×ˢ B).filter (fun p ↦ c (insert p.2 p.1) = b)).card : ℕ) : ℝ) ≤
        (((((A ∪ B).powersetCard 4).filter (fun e ↦ (e ∩ A).card = 3 ∧ c e = b)).card : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    dsimp [ρ]
    rw [le_div_iff₀ hdenom_pos]
    calc (1 - ε) * ((A.card.choose 3 * B.card.choose (4 - 3) : ℕ) : ℝ)
        ≤ (1 - 3 / ((4 * d0 : ℕ) : ℝ)) * ((A.card.choose 3 * B.card.choose (4 - 3) : ℕ) : ℝ) := by
            exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hdenom_pos)
      _ = (1 - 3 / ((4 * d0 : ℕ) : ℝ)) * (((A.powersetCard 3).card * B.card : ℕ) : ℝ) := by
            rw [hdenom_eq]
      _ ≤ ((((A.powersetCard 3 ×ˢ B).filter (fun p ↦ c (insert p.2 p.1) = b)).card : ℕ) : ℝ) := hcross
      _ ≤ (((((A ∪ B).powersetCard 4).filter (fun e ↦ (e ∩ A).card = 3 ∧ c e = b)).card : ℕ) : ℝ) := hcard_real
  have hD_pos : (0 : ℝ) < (((5 * M_part).choose 4 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 4 ≤ 5 * M_part)
  have h5_1 : 2 * M_part + 3 * M_part = 5 * M_part := by omega
  have h5_2 : 4 * M_part + M_part = 5 * M_part := by omega
  have hhyp1 := (hypergeom_avg_identity N A B hdisjAB hA4 hB4 (2 * M_part) (3 * M_part)
    (by omega) (by omega) (by omega) c b α (fun X hX ↦ hbal_both X (by omega))).1
  rw [h5_1] at hhyp1
  have hhyp2 := (hypergeom_avg_identity N A B hdisjAB hA4 hB4 (4 * M_part) M_part
    (by omega) (by omega) (by omega) c b α (fun X hX ↦ hbal_both X (by omega))).2
  rw [h5_2] at hhyp2
  have hp1 : α - ε ≤ (16 / 625) * ρ 4 + (96 / 625) * ρ 3 + (216 / 625) * ρ 2 +
      (216 / 625) * ρ 1 + (81 / 625) * ρ 0 := by
    have hdiv : α ≤ ∑ j ∈ Finset.range 5,
        ρ j * ((((2 * M_part).choose j * (3 * M_part).choose (4 - j) : ℕ) : ℝ) /
          (((5 * M_part).choose 4 : ℕ) : ℝ)) := by
      have h1 := (le_div_iff₀ hD_pos).mpr hhyp1
      rw [Finset.sum_div] at h1
      refine le_trans h1 (le_of_eq ?_)
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      dsimp [ρ]
      ring
    have hsum_le :
        ∑ j ∈ Finset.range 5,
          ρ j * ((((2 * M_part).choose j * (3 * M_part).choose (4 - j) : ℕ) : ℝ) /
            (((5 * M_part).choose 4 : ℕ) : ℝ)) ≤
        ∑ j ∈ Finset.range 5,
          (ρ j * ((Nat.choose 4 j : ℝ) * (2 / 5 : ℝ) ^ j * (3 / 5 : ℝ) ^ (4 - j)) + ε / 5) := by
      refine Finset.sum_le_sum (fun j hj ↦ ?_)
      have hw := (hbernM j hj).1
      have hρ0 := hρ_nonneg j
      have hρ1 := hρ_le_one j hj
      calc ρ j * ((((2 * M_part).choose j * (3 * M_part).choose (4 - j) : ℕ) : ℝ) /
              (((5 * M_part).choose 4 : ℕ) : ℝ))
          ≤ ρ j * ((Nat.choose 4 j : ℝ) * (2 / 5 : ℝ) ^ j * (3 / 5 : ℝ) ^ (4 - j) + ε / 5) :=
              mul_le_mul_of_nonneg_left hw hρ0
        _ = ρ j * ((Nat.choose 4 j : ℝ) * (2 / 5 : ℝ) ^ j * (3 / 5 : ℝ) ^ (4 - j)) + ρ j * (ε / 5) := by ring
        _ ≤ ρ j * ((Nat.choose 4 j : ℝ) * (2 / 5 : ℝ) ^ j * (3 / 5 : ℝ) ^ (4 - j)) + 1 * (ε / 5) := by
              gcongr
        _ = ρ j * ((Nat.choose 4 j : ℝ) * (2 / 5 : ℝ) ^ j * (3 / 5 : ℝ) ^ (4 - j)) + ε / 5 := by ring
    have hcomb := le_trans hdiv hsum_le
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hcomb
    norm_num [Nat.choose] at hcomb
    linarith
  have hp2 : (256 / 625) * ρ 4 + (256 / 625) * ρ 3 + (96 / 625) * ρ 2 +
      (16 / 625) * ρ 1 + (1 / 625) * ρ 0 ≤ 1 - α + ε := by
    have hdiv : ∑ j ∈ Finset.range 5,
        ρ j * ((((4 * M_part).choose j * M_part.choose (4 - j) : ℕ) : ℝ) /
          (((5 * M_part).choose 4 : ℕ) : ℝ)) ≤ 1 - α := by
      have h1 := (div_le_iff₀ hD_pos).mpr hhyp2
      rw [Finset.sum_div] at h1
      refine le_trans (le_of_eq ?_) h1
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      dsimp [ρ]
      ring
    have hsum_ge :
        ∑ j ∈ Finset.range 5,
          (ρ j * ((Nat.choose 4 j : ℝ) * (4 / 5 : ℝ) ^ j * (1 / 5 : ℝ) ^ (4 - j)) - ε / 5) ≤
        ∑ j ∈ Finset.range 5,
          ρ j * ((((4 * M_part).choose j * M_part.choose (4 - j) : ℕ) : ℝ) /
            (((5 * M_part).choose 4 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum (fun j hj ↦ ?_)
      have hw := (hbernM j hj).2
      have hρ0 := hρ_nonneg j
      have hρ1 := hρ_le_one j hj
      calc ρ j * ((Nat.choose 4 j : ℝ) * (4 / 5 : ℝ) ^ j * (1 / 5 : ℝ) ^ (4 - j)) - ε / 5
          = ρ j * ((Nat.choose 4 j : ℝ) * (4 / 5 : ℝ) ^ j * (1 / 5 : ℝ) ^ (4 - j)) - 1 * (ε / 5) := by ring
        _ ≤ ρ j * ((Nat.choose 4 j : ℝ) * (4 / 5 : ℝ) ^ j * (1 / 5 : ℝ) ^ (4 - j)) - ρ j * (ε / 5) := by
              have : ρ j * (ε / 5) ≤ 1 * (ε / 5) := by gcongr
              linarith
        _ = ρ j * ((Nat.choose 4 j : ℝ) * (4 / 5 : ℝ) ^ j * (1 / 5 : ℝ) ^ (4 - j) - ε / 5) := by ring
        _ ≤ ρ j * ((((4 * M_part).choose j * M_part.choose (4 - j) : ℕ) : ℝ) /
              (((5 * M_part).choose 4 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hw hρ0
    have hcomb := le_trans hsum_ge hdiv
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hcomb
    norm_num [Nat.choose] at hcomb
    linarith
  have hcontra := bernstein_4point_algebra α (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) ε h2 h3 h0 h4 hp1 hp2
  linarith

/-- Unfold TargetStmtT4Window. For any α, β ∈ (343/838, 1/2), both balancedColoringThreshold n 4 α and balancedColoringThreshold n 4 β are bounded below by c * (log n)^(1/3) (by t4_window_lower_bound) and bounded above by C * (log n)^(1/3) (by Erdos161.UpperBound.target_proof at t = 4). Hence each is =O[atTop] of the other, establishing =Θ[atTop]. -/
theorem target_proof : Erdos161.Spec.TargetStmtT4Window := by
  intro α β hα1 hα2 hβ1 hβ2
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  obtain ⟨Cα, hCα, hα_ub⟩ := Erdos161.UpperBound.target_proof 4 (by norm_num) α hα0 hα2
  obtain ⟨Cβ, hCβ, hβ_ub⟩ := Erdos161.UpperBound.target_proof 4 (by norm_num) β hβ0 hβ2
  obtain ⟨cα, hcα, hα_lb⟩ := t4_window_lower_bound α hα1 hα2
  obtain ⟨cβ, hcβ, hβ_lb⟩ := t4_window_lower_bound β hβ1 hβ2
  have hexp : (1 : ℝ) / ((4 : ℕ) - 1 : ℝ) = (1 : ℝ) / 3 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨Cα / cβ, ?_⟩
    filter_upwards [hα_ub, hβ_lb] with n h1 h2
    rw [hexp] at h1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hmul := mul_le_mul_of_nonneg_left h2 (div_nonneg (le_of_lt hCα) (le_of_lt hcβ))
    have hcancel : Cα / cβ * (cβ * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)) =
        Cα * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) := by
      field_simp
    linarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨Cβ / cα, ?_⟩
    filter_upwards [hβ_ub, hα_lb] with n h1 h2
    rw [hexp] at h1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hmul := mul_le_mul_of_nonneg_left h2 (div_nonneg (le_of_lt hCβ) (le_of_lt hcα))
    have hcancel : Cβ / cα * (cα * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)) =
        Cβ * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) := by
      field_simp
    linarith

end Erdos161.T4Window
