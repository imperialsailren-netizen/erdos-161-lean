module

public import Erdos161.Spec
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Erdos161.CFS08
open Filter

/-- Prove the finite 2-color hypergraph Ramsey theorem by induction on t >= 1. Base case t = 1: take R = p + q; partition V by the color of singletons {v} and apply pigeonhole + Finset.exists_subset_card_eq. Inductive step t -> t + 1: inner induction on p + q. If p <= t or q <= t, take R = max p q (any subset of size p or q has empty (t+1)-powerset). Otherwise let p' = R(t+1; p-1, q), q' = R(t+1; p, q-1), and R_link = R(t; p', q'), and set R = max (max p q) (R_link + 1). Pick v in V, color t-subsets e of V.erase v by c (insert v e), apply IH for t to get a monochromatic link subset S' of size p' or q', and apply inner IH on S'. -/
lemma hypergraph_ramsey_exists (t : ℕ) (ht : 1 ≤ t) (p q : ℕ) :
    ∃ R : ℕ, max p q ≤ R ∧
      ∀ (V : Finset ℕ) (c : Finset ℕ → Bool), R ≤ V.card →
        (∃ S ⊆ V, S.card = p ∧ ∀ e ∈ S.powersetCard t, c e = false) ∨
        (∃ S ⊆ V, S.card = q ∧ ∀ e ∈ S.powersetCard t, c e = true) := by
  induction t, ht using Nat.le_induction generalizing p q with
  | base =>
    refine ⟨p + q, by omega, ?_⟩
    intro V c hV
    let V0 := V.filter (fun v ↦ c {v} = false)
    let V1 := V.filter (fun v ↦ c {v} = true)
    have hV1 : V1 = V.filter (fun v ↦ ¬ c {v} = false) := by
      ext v
      simp only [V1, Finset.mem_filter, Bool.not_eq_false]
    have hcard : V0.card + V1.card = V.card := by
      rw [hV1]
      exact Finset.card_filter_add_card_filter_not (fun v ↦ c {v} = false)
    by_cases hp : p ≤ V0.card
    · obtain ⟨S, hSV0, hScard⟩ := Finset.exists_subset_card_eq hp
      left
      refine ⟨S, hSV0.trans (Finset.filter_subset _ _), hScard, ?_⟩
      intro e he
      rw [Finset.mem_powersetCard] at he
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp he.2
      have hv : v ∈ V0 := hSV0 (he.1 (Finset.mem_singleton_self v))
      exact (Finset.mem_filter.mp hv).2
    · have hq : q ≤ V1.card := by omega
      obtain ⟨S, hSV1, hScard⟩ := Finset.exists_subset_card_eq hq
      right
      refine ⟨S, hSV1.trans (Finset.filter_subset _ _), hScard, ?_⟩
      intro e he
      rw [Finset.mem_powersetCard] at he
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp he.2
      have hv : v ∈ V1 := hSV1 (he.1 (Finset.mem_singleton_self v))
      exact (Finset.mem_filter.mp hv).2
  | succ t ht ih =>
    suffices h : ∀ s p q, p + q = s →
        ∃ R : ℕ, max p q ≤ R ∧
          ∀ (V : Finset ℕ) (c : Finset ℕ → Bool), R ≤ V.card →
            (∃ S ⊆ V, S.card = p ∧ ∀ e ∈ S.powersetCard (t + 1), c e = false) ∨
            (∃ S ⊆ V, S.card = q ∧ ∀ e ∈ S.powersetCard (t + 1), c e = true) by
      exact h (p + q) p q rfl
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ihs =>
      intro p q hpq
      by_cases hp : p ≤ t
      · refine ⟨max p q, le_rfl, ?_⟩
        intro V c hV
        obtain ⟨S, hSV, hScard⟩ := Finset.exists_subset_card_eq (show p ≤ V.card by omega)
        left
        refine ⟨S, hSV, hScard, ?_⟩
        intro e he
        rw [Finset.mem_powersetCard] at he
        have := Finset.card_le_card he.1
        omega
      · by_cases hq : q ≤ t
        · refine ⟨max p q, le_rfl, ?_⟩
          intro V c hV
          obtain ⟨S, hSV, hScard⟩ := Finset.exists_subset_card_eq (show q ≤ V.card by omega)
          right
          refine ⟨S, hSV, hScard, ?_⟩
          intro e he
          rw [Finset.mem_powersetCard] at he
          have := Finset.card_le_card he.1
          omega
        · obtain ⟨p', hp'_ge, hp'_prop⟩ := ihs (p - 1 + q) (by omega) (p - 1) q rfl
          obtain ⟨q', hq'_ge, hq'_prop⟩ := ihs (p + (q - 1)) (by omega) p (q - 1) rfl
          obtain ⟨R_link, hR_link_ge, hR_link_prop⟩ := ih p' q'
          refine ⟨max (max p q) (R_link + 1), le_max_left _ _, ?_⟩
          intro V c hV
          have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨v, hv⟩ := hVne
          let V' := V.erase v
          have hV'_card : R_link ≤ V'.card := by
            dsimp only [V']
            rw [Finset.card_erase_of_mem hv]
            omega
          rcases hR_link_prop V' (fun e ↦ c (insert v e)) hV'_card with
            ⟨S', hS'V', hS'card, hS'c⟩ | ⟨S', hS'V', hS'card, hS'c⟩
          · have hS'V : S' ⊆ V := hS'V'.trans (Finset.erase_subset v V)
            have hvS' : v ∉ S' := fun h ↦ (Finset.notMem_erase v V) (hS'V' h)
            rcases hp'_prop S' c (by omega) with
              ⟨S, hSS', hScard, hSc⟩ | ⟨S, hSS', hScard, hSc⟩
            · left
              have hvS : v ∉ S := fun h ↦ hvS' (hSS' h)
              refine ⟨insert v S, Finset.insert_subset hv (hSS'.trans hS'V), ?_, ?_⟩
              · rw [Finset.card_insert_of_notMem hvS, hScard]
                omega
              · intro e he
                rw [Finset.mem_powersetCard] at he
                by_cases hve : v ∈ e
                · have he' : e.erase v ∈ S'.powersetCard t := by
                    rw [Finset.mem_powersetCard]
                    refine ⟨?_, ?_⟩
                    · intro x hx
                      rw [Finset.mem_erase] at hx
                      have hxe := he.1 hx.2
                      rw [Finset.mem_insert] at hxe
                      exact hSS' (hxe.resolve_left hx.1)
                    · rw [Finset.card_erase_of_mem hve, he.2]
                      omega
                  have := hS'c (e.erase v) he'
                  rwa [Finset.insert_erase hve] at this
                · have heS : e ∈ S.powersetCard (t + 1) := by
                    rw [Finset.mem_powersetCard]
                    refine ⟨?_, he.2⟩
                    intro x hx
                    have hxe := he.1 hx
                    rw [Finset.mem_insert] at hxe
                    exact hxe.resolve_left (fun hxv ↦ hve (hxv ▸ hx))
                  exact hSc e heS
            · right
              exact ⟨S, hSS'.trans hS'V, hScard, hSc⟩
          · have hS'V : S' ⊆ V := hS'V'.trans (Finset.erase_subset v V)
            have hvS' : v ∉ S' := fun h ↦ (Finset.notMem_erase v V) (hS'V' h)
            rcases hq'_prop S' c (by omega) with
              ⟨S, hSS', hScard, hSc⟩ | ⟨S, hSS', hScard, hSc⟩
            · left
              exact ⟨S, hSS'.trans hS'V, hScard, hSc⟩
            · right
              have hvS : v ∉ S := fun h ↦ hvS' (hSS' h)
              refine ⟨insert v S, Finset.insert_subset hv (hSS'.trans hS'V), ?_, ?_⟩
              · rw [Finset.card_insert_of_notMem hvS, hScard]
                omega
              · intro e he
                rw [Finset.mem_powersetCard] at he
                by_cases hve : v ∈ e
                · have he' : e.erase v ∈ S'.powersetCard t := by
                    rw [Finset.mem_powersetCard]
                    refine ⟨?_, ?_⟩
                    · intro x hx
                      rw [Finset.mem_erase] at hx
                      have hxe := he.1 hx.2
                      rw [Finset.mem_insert] at hxe
                      exact hSS' (hxe.resolve_left hx.1)
                    · rw [Finset.card_erase_of_mem hve, he.2]
                      omega
                  have := hS'c (e.erase v) he'
                  rwa [Finset.insert_erase hve] at this
                · have heS : e ∈ S.powersetCard (t + 1) := by
                    rw [Finset.mem_powersetCard]
                    refine ⟨?_, he.2⟩
                    intro x hx
                    have hxe := he.1 hx
                    rw [Finset.mem_insert] at hxe
                    exact hxe.resolve_left (fun hxv ↦ hve (hxv ▸ hx))
                  exact hSc e heS

/-- Apply hypergraph_ramsey_exists with t and p = q = d to obtain R >= d. Set N0 = max R (2 * d) and eps = 1 / (2 * (R.choose d : Real) * 2 ^ d * (Nat.factorial d : Real)) (so 0 < eps <= 1). For N >= N0 and coloring c, transport c along Fin.val to Finset Nat so every R-subset T of Fin N contains a monochromatic d-subset S. Double-count pairs (T, S) with |T| = R, |S| = d, S <= T monochromatic: N.choose R <= (|M_false| + |M_true|) * (N - d).choose (R - d). Using Nat.choose_mul (N.choose R * R.choose d = N.choose d * (N - d).choose (R - d)) and cancelling (N - d).choose (R - d) > 0 gives N.choose d <= (|M_false| + |M_true|) * R.choose d. Pigeonhole over Bool yields a color b with |M_b| >= (N.choose d) / (2 * R.choose d). Finally, for N >= 2 * d, (N.choose d : Real) * d! = N.descFactorial d >= (N / 2) ^ d, giving |M_b| >= eps * N ^ d. -/
lemma ramsey_supersaturation (t d : ℕ) (ht : 1 ≤ t) (hd : t ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ c : Finset (Fin N) → Bool, ∃ b : Bool,
        ε * (N : ℝ) ^ d ≤
          ((((Finset.univ : Finset (Fin N)).powersetCard d).filter
            (fun S ↦ ∀ e ∈ S.powersetCard t, c e = b)).card : ℝ) := by
  let _ := hd
  obtain ⟨R, hRge, hRprop⟩ := hypergraph_ramsey_exists t ht d d
  have hdR : d ≤ R := by omega
  have hRchoose_pos : 0 < R.choose d := Nat.choose_pos hdR
  have hfact_pos : 0 < Nat.factorial d := Nat.factorial_pos d
  let C_nat : ℕ := 2 * R.choose d * 2 ^ d * Nat.factorial d
  have hC_pos : 0 < C_nat := by positivity
  have hC_ge1 : (1 : ℝ) ≤ (C_nat : ℝ) := by exact_mod_cast hC_pos
  refine ⟨1 / (C_nat : ℝ), by positivity, ?_, max R (2 * d), ?_⟩
  · rw [div_le_one (by positivity)]
    exact hC_ge1
  · intro N hN c
    have hRN : R ≤ N := le_trans (le_max_left _ _) hN
    have h2dN : 2 * d ≤ N := le_trans (le_max_right _ _) hN
    let Mfalse := ((Finset.univ : Finset (Fin N)).powersetCard d).filter
      (fun S ↦ ∀ e ∈ S.powersetCard t, c e = false)
    let Mtrue := ((Finset.univ : Finset (Fin N)).powersetCard d).filter
      (fun S ↦ ∀ e ∈ S.powersetCard t, c e = true)
    let M := Mfalse ∪ Mtrue
    let U_R := (Finset.univ : Finset (Fin N)).powersetCard R
    let lift : Finset ℕ → Finset (Fin N) :=
      fun e ↦ Finset.univ.filter (fun x : Fin N ↦ x.val ∈ e)
    have hlift_image : ∀ A : Finset (Fin N), lift (A.image Fin.val) = A := by
      intro A
      ext x
      simp [lift, Fin.val_injective.eq_iff]
    have hcover : U_R ⊆ M.biUnion (fun S ↦ U_R.filter (fun T ↦ S ⊆ T)) := by
      intro T hT
      have hTcard : T.card = R := (Finset.mem_powersetCard.mp hT).2
      let V : Finset ℕ := T.image Fin.val
      have hVcard : V.card = R := by
        dsimp only [V]
        rw [Finset.card_image_of_injective _ Fin.val_injective, hTcard]
      have hram := hRprop V (fun e ↦ c (lift e)) (by omega)
      have hfrom : ∀ b : Bool,
          (∃ S' ⊆ V, S'.card = d ∧ ∀ e' ∈ S'.powersetCard t, c (lift e') = b) →
          ∃ S ∈ ((Finset.univ : Finset (Fin N)).powersetCard d).filter
            (fun S ↦ ∀ e ∈ S.powersetCard t, c e = b), S ⊆ T := by
        intro b ⟨S', hS'V, hS'card, hS'c⟩
        refine ⟨lift S', ?_, ?_⟩
        · have hS'eq : (lift S').image Fin.val = S' := by
            ext n
            simp only [Finset.mem_image, lift, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨x, hx, rfl⟩
              exact hx
            · intro hn
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hS'V hn)
              exact ⟨x, hn, rfl⟩
          have hcard : (lift S').card = d := by
            rw [← Finset.card_image_of_injective (lift S') Fin.val_injective, hS'eq, hS'card]
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, hcard⟩, ?_⟩
          intro e he
          rw [Finset.mem_powersetCard] at he
          have he' : e.image Fin.val ∈ S'.powersetCard t := by
            rw [Finset.mem_powersetCard]
            refine ⟨?_, ?_⟩
            · rw [← hS'eq]
              exact Finset.image_subset_image he.1
            · rw [Finset.card_image_of_injective _ Fin.val_injective, he.2]
          have := hS'c (e.image Fin.val) he'
          rwa [hlift_image] at this
        · intro x hx
          simp only [lift, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨y, hyT, hyx⟩ := Finset.mem_image.mp (hS'V hx)
          have : y = x := Fin.val_injective hyx
          rwa [← this]
      rw [Finset.mem_biUnion]
      rcases hram with h0 | h1
      · obtain ⟨S, hSM, hST⟩ := hfrom false h0
        exact ⟨S, Finset.mem_union_left _ hSM, Finset.mem_filter.mpr ⟨hT, hST⟩⟩
      · obtain ⟨S, hSM, hST⟩ := hfrom true h1
        exact ⟨S, Finset.mem_union_right _ hSM, Finset.mem_filter.mpr ⟨hT, hST⟩⟩
    have hfiber : ∀ S ∈ M, (U_R.filter (fun T ↦ S ⊆ T)).card ≤ (N - d).choose (R - d) := by
      intro S hSM
      have hScard : S.card = d := by
        rcases Finset.mem_union.mp hSM with h0 | h1
        · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h0).1).2
        · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).2
      have hsub : U_R.filter (fun T ↦ S ⊆ T) ⊆
          ((Finset.univ \ S).powersetCard (R - d)).image (fun A ↦ S ∪ A) := by
        intro T hT
        rw [Finset.mem_filter] at hT
        have hTcard : T.card = R := (Finset.mem_powersetCard.mp hT.1).2
        rw [Finset.mem_image]
        refine ⟨T \ S, ?_, Finset.union_sdiff_of_subset hT.2⟩
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl, ?_⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT.2, hTcard, hScard]
      calc (U_R.filter (fun T ↦ S ⊆ T)).card
          ≤ (((Finset.univ \ S).powersetCard (R - d)).image (fun A ↦ S ∪ A)).card :=
            Finset.card_le_card hsub
        _ ≤ ((Finset.univ \ S).powersetCard (R - d)).card := Finset.card_image_le
        _ = (Finset.univ \ S).card.choose (R - d) := Finset.card_powersetCard _ _
        _ = (N - d).choose (R - d) := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
                Finset.card_univ, Fintype.card_fin, hScard]
    have hcount1 : N.choose R ≤ M.card * (N - d).choose (R - d) := by
      calc N.choose R
          = U_R.card := by
            dsimp only [U_R]
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        _ ≤ (M.biUnion (fun S ↦ U_R.filter (fun T ↦ S ⊆ T))).card :=
            Finset.card_le_card hcover
        _ ≤ ∑ S ∈ M, (U_R.filter (fun T ↦ S ⊆ T)).card := Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ M, (N - d).choose (R - d) := Finset.sum_le_sum hfiber
        _ = M.card * (N - d).choose (R - d) := by rw [Finset.sum_const, smul_eq_mul]
    have hcount2 : N.choose d ≤ (Mfalse.card + Mtrue.card) * R.choose d := by
      have hmul : N.choose d * (N - d).choose (R - d) ≤
          (Mfalse.card + Mtrue.card) * R.choose d * (N - d).choose (R - d) := by
        calc N.choose d * (N - d).choose (R - d)
            = N.choose R * R.choose d := (Nat.choose_mul hdR).symm
          _ ≤ (M.card * (N - d).choose (R - d)) * R.choose d :=
              Nat.mul_le_mul_right _ hcount1
          _ ≤ ((Mfalse.card + Mtrue.card) * (N - d).choose (R - d)) * R.choose d := by
              have hMun : M.card ≤ Mfalse.card + Mtrue.card := Finset.card_union_le _ _
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hMun)
          _ = (Mfalse.card + Mtrue.card) * R.choose d * (N - d).choose (R - d) := by ring
      have hpos : 0 < (N - d).choose (R - d) := Nat.choose_pos (by omega)
      exact Nat.le_of_mul_le_mul_right hmul hpos
    have hdesc : ∀ k ≤ d, N ^ k ≤ 2 ^ k * N.descFactorial k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hstep : N ≤ 2 * (N - k) := by omega
        calc N ^ (k + 1)
            = N * N ^ k := by ring
          _ ≤ (2 * (N - k)) * (2 ^ k * N.descFactorial k) :=
              Nat.mul_le_mul hstep (ih (by omega))
          _ = 2 ^ (k + 1) * ((N - k) * N.descFactorial k) := by ring
          _ = 2 ^ (k + 1) * N.descFactorial (k + 1) := by rw [Nat.descFactorial_succ]
    have hNd : N ^ d ≤ 2 ^ d * (Nat.factorial d * N.choose d) := by
      simpa [Nat.descFactorial_eq_factorial_mul_choose] using hdesc d le_rfl
    have hfinal : ∀ b : Bool,
        Mfalse.card + Mtrue.card ≤ 2 *
          ((((Finset.univ : Finset (Fin N)).powersetCard d).filter
            (fun S ↦ ∀ e ∈ S.powersetCard t, c e = b)).card) →
        (1 / (C_nat : ℝ)) * (N : ℝ) ^ d ≤
          ((((Finset.univ : Finset (Fin N)).powersetCard d).filter
            (fun S ↦ ∀ e ∈ S.powersetCard t, c e = b)).card : ℝ) := by
      intro b hb
      set Mb := (((Finset.univ : Finset (Fin N)).powersetCard d).filter
        (fun S ↦ ∀ e ∈ S.powersetCard t, c e = b)).card
      have hnat : N ^ d ≤ C_nat * Mb := by
        calc N ^ d
            ≤ 2 ^ d * (Nat.factorial d * N.choose d) := hNd
          _ ≤ 2 ^ d * (Nat.factorial d * ((Mfalse.card + Mtrue.card) * R.choose d)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcount2)
          _ ≤ 2 ^ d * (Nat.factorial d * ((2 * Mb) * R.choose d)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb))
          _ = C_nat * Mb := by dsimp only [C_nat]; ring
      have hreal : (N : ℝ) ^ d ≤ (C_nat : ℝ) * (Mb : ℝ) := by
        exact_mod_cast hnat
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      exact hreal
    by_cases hcmp : Mtrue.card ≤ Mfalse.card
    · exact ⟨false, hfinal false (by dsimp only [Mfalse, Mtrue] at hcmp ⊢; omega)⟩
    · exact ⟨true, hfinal true (by dsimp only [Mfalse, Mtrue] at hcmp ⊢; omega)⟩

/-- Define f : Real -> Real := fun x => (max 0 (x - (m : Real))) ^ m. For every x : Nat, show f (x : Real) <= ((x.choose m : Real) * (Nat.factorial m : Real)) (trivial when x <= m since f(x) = 0; when x > m use (x - m)^m <= x.descFactorial m = x.choose m * m!). Show f is convex on Set.univ (composition of convex nonneg function x |-> max 0 (x - m) with convex monotone function y |-> y^m on [0, infty)). Apply ConvexOn.map_sum_le on I with uniform weights 1 / (I.card : Real). From 2 * m * |I| <= sum deg, the average avg = (sum deg) / |I| satisfies avg / 2 <= avg - m <= max 0 (avg - m), hence |I| * (avg / 2)^m <= sum f(deg i) <= (sum (deg i).choose m) * m!. Divide by m! > 0. -/
lemma convex_choose_sum_lower {α : Type*} (I : Finset α) (hI : I.Nonempty)
    (deg : α → ℕ) (m : ℕ) (hm : 1 ≤ m)
    (hsum : 2 * (m : ℝ) * (I.card : ℝ) ≤ ∑ i ∈ I, (deg i : ℝ)) :
    (I.card : ℝ) * (((∑ i ∈ I, (deg i : ℝ)) / (I.card : ℝ)) / 2) ^ m / (Nat.factorial m : ℝ) ≤
      ∑ i ∈ I, ((deg i).choose m : ℝ) := by
  let f : ℝ → ℝ := fun x ↦ (max 0 (x - (m : ℝ))) ^ m
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul, f]
    have hlin : max 0 (a * x + b * y - (m : ℝ)) ≤
        a * max 0 (x - (m : ℝ)) + b * max 0 (y - (m : ℝ)) := by
      apply max_le
      · positivity
      · have h1 : x - (m : ℝ) ≤ max 0 (x - (m : ℝ)) := le_max_right _ _
        have h2 : y - (m : ℝ) ≤ max 0 (y - (m : ℝ)) := le_max_right _ _
        have h3 : a * x + b * y - (m : ℝ) = a * (x - (m : ℝ)) + b * (y - (m : ℝ)) := by
          calc a * x + b * y - (m : ℝ)
              = a * x + b * y - (a + b) * (m : ℝ) := by rw [hab, one_mul]
            _ = a * (x - (m : ℝ)) + b * (y - (m : ℝ)) := by ring
        rw [h3]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    have hpow := (convexOn_pow m : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun z : ℝ ↦ z ^ m)).2
      (show (0 : ℝ) ≤ max 0 (x - (m : ℝ)) from le_max_left _ _)
      (show (0 : ℝ) ≤ max 0 (y - (m : ℝ)) from le_max_left _ _)
      ha hb hab
    simp only [smul_eq_mul] at hpow
    exact (pow_le_pow_left₀ (le_max_left _ _) hlin m).trans hpow
  have hf_nat : ∀ x : ℕ, f (x : ℝ) ≤ ((x.choose m : ℝ) * (Nat.factorial m : ℝ)) := by
    intro x
    dsimp only [f]
    by_cases hxm : x ≤ m
    · have hsub : (x : ℝ) - (m : ℝ) ≤ 0 := by
        have : (x : ℝ) ≤ (m : ℝ) := by exact_mod_cast hxm
        linarith
      rw [max_eq_left hsub, zero_pow (by omega)]
      positivity
    · have hmx : m ≤ x := by omega
      have hsub : (x : ℝ) - (m : ℝ) = ((x - m : ℕ) : ℝ) := (Nat.cast_sub hmx).symm
      rw [hsub, max_eq_right (Nat.cast_nonneg _)]
      have hdesc : ∀ k ≤ m, (x - m) ^ k ≤ x.descFactorial k := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          calc (x - m) ^ (k + 1)
              = (x - m) * (x - m) ^ k := by ring
            _ ≤ (x - k) * x.descFactorial k := Nat.mul_le_mul (by omega) (ih (by omega))
            _ = x.descFactorial (k + 1) := (Nat.descFactorial_succ x k).symm
      have hnat : (x - m) ^ m ≤ x.choose m * Nat.factorial m := by
        calc (x - m) ^ m
            ≤ x.descFactorial m := hdesc m le_rfl
          _ = Nat.factorial m * x.choose m := Nat.descFactorial_eq_factorial_mul_choose x m
          _ = x.choose m * Nat.factorial m := mul_comm _ _
      exact_mod_cast hnat
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hI_ne : (I.card : ℝ) ≠ 0 := ne_of_gt hI_pos
  let avg : ℝ := (∑ i ∈ I, (deg i : ℝ)) / (I.card : ℝ)
  have hjensen := hf_conv.map_sum_le
    (t := I) (w := fun _ ↦ (I.card : ℝ)⁻¹) (p := fun i ↦ (deg i : ℝ))
    (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hI_ne])
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at hjensen
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hjensen
  have havg_eq : (I.card : ℝ)⁻¹ * ∑ i ∈ I, (deg i : ℝ) = avg := by
    dsimp only [avg]
    rw [div_eq_inv_mul]
  rw [havg_eq] at hjensen
  have havg_ge : 2 * (m : ℝ) ≤ avg := by
    dsimp only [avg]
    rw [le_div_iff₀ hI_pos]
    exact hsum
  have havg_nonneg : 0 ≤ avg / 2 := by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have havg_pow : (avg / 2) ^ m ≤ f avg := by
    dsimp only [f]
    apply pow_le_pow_left₀ havg_nonneg
    exact le_trans (by linarith) (le_max_right 0 (avg - (m : ℝ)))
  have hstep : (I.card : ℝ) * (avg / 2) ^ m ≤ ∑ i ∈ I, f (deg i : ℝ) := by
    have h1 : (avg / 2) ^ m ≤ (I.card : ℝ)⁻¹ * ∑ i ∈ I, f (deg i : ℝ) := havg_pow.trans hjensen
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hI_pos)
    rwa [← mul_assoc, mul_inv_cancel₀ hI_ne, one_mul] at h2
  have hsum_le : ∑ i ∈ I, f (deg i : ℝ) ≤
      (∑ i ∈ I, ((deg i).choose m : ℝ)) * (Nat.factorial m : ℝ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ ↦ hf_nat (deg i))
  have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [div_le_iff₀ hfact_pos]
  exact hstep.trans hsum_le

/-- Let I = (Finset.univ : Finset (Fin N)).powersetCard d and J = (Finset.univ : Finset (Fin N)).powersetCard m. From 0 < eps * N^(d+1) <= H.card and 4 * m <= eps * N <= N, deduce d + 1 <= N and m <= N, so I and J are nonempty. For e in I, define deg e = (Finset.univ.filter (fun u => u notin e /\ insert u e in H)).card. Double-counting pairs (e, u) with insert u e in H gives sum_{e in I} deg e = (d + 1) * H.card >= (d + 1) * eps * N^(d+1). Since |I| = N.choose d <= N^d and d >= 1, we have 2 * m * |I| <= eps * N * N^d <= (d + 1) * eps * N^(d+1) <= sum deg. Apply convex_choose_sum_lower to obtain sum_{e in I} (deg e).choose m >= |I| * (avg / 2)^m / m! >= ((d + 1) * eps / 2)^m * N^(m*(d+1)) / (|I|^(m-1) * m!) >= (eps / 2)^m * N^m * N^d / m!. By double counting, sum_{e in I} (deg e).choose m = sum_{U in J} (I.filter (fun e => Disjoint e U /\ forall u in U, insert u e in H)).card. Since |J| = N.choose m <= N^m / m!, pigeonhole over U in J yields U with count >= (eps / 2)^m * N^d. -/
lemma erdos_1964_step (d m N : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hmN : 4 * (m : ℝ) ≤ ε * (N : ℝ))
    (H : Finset (Finset (Fin N)))
    (hHsub : H ⊆ (Finset.univ : Finset (Fin N)).powersetCard (d + 1))
    (hHcard : ε * (N : ℝ) ^ (d + 1) ≤ (H.card : ℝ)) :
    ∃ U ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
      (ε / 2) ^ m * (N : ℝ) ^ d ≤
        ((((Finset.univ : Finset (Fin N)).powersetCard d).filter
          (fun e ↦ Disjoint e U ∧ ∀ u ∈ U, insert u e ∈ H)).card : ℝ) := by
  let _ := hd
  let I := (Finset.univ : Finset (Fin N)).powersetCard d
  let J := (Finset.univ : Finset (Fin N)).powersetCard m
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hεN_le : ε * (N : ℝ) ≤ (N : ℝ) := by nlinarith
  have hm_le_N : m ≤ N := by
    have : (m : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hH_pos : 0 < H.card := by
    have : (0 : ℝ) < (H.card : ℝ) := lt_of_lt_of_le (by positivity) hHcard
    exact_mod_cast this
  have hdN : d + 1 ≤ N := by
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hH_pos
    have hf' := Finset.mem_powersetCard.mp (hHsub hf)
    have hcard := Finset.card_le_card hf'.1
    rw [Finset.card_univ, Fintype.card_fin, hf'.2] at hcard
    exact hcard
  have hI_card : I.card = N.choose d := by
    dsimp only [I]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hJ_card : J.card = N.choose m := by
    dsimp only [J]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by rw [hI_card]; exact Nat.choose_pos (by omega))
  have hJ_ne : J.Nonempty := Finset.card_pos.mp (by rw [hJ_card]; exact Nat.choose_pos hm_le_N)
  let link : Finset (Fin N) → Finset (Fin N) :=
    fun e ↦ Finset.univ.filter (fun u : Fin N ↦ u ∉ e ∧ insert u e ∈ H)
  let deg : Finset (Fin N) → ℕ := fun e ↦ (link e).card
  have hdeg_eq : ∀ e ∈ I, deg e = (H.filter (fun f ↦ e ⊆ f)).card := by
    intro e he
    have he_card : e.card = d := (Finset.mem_powersetCard.mp he).2
    dsimp only [deg]
    refine Finset.card_bij (fun u _ ↦ insert u e) ?_ ?_ ?_
    · intro u hu
      simp only [link, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact Finset.mem_filter.mpr ⟨hu.2, Finset.subset_insert u e⟩
    · intro u₁ hu₁ u₂ hu₂ hEq
      simp only [link, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      have hmem : u₁ ∈ insert u₂ e := hEq ▸ Finset.mem_insert_self u₁ e
      exact (Finset.mem_insert.mp hmem).resolve_right hu₁.1
    · intro f hf
      rw [Finset.mem_filter] at hf
      have hf_card : f.card = d + 1 := (Finset.mem_powersetCard.mp (hHsub hf.1)).2
      have hsdiff_card : (f \ e).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hf.2, hf_card, he_card]
        omega
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hsdiff_card
      have hu_mem : u ∈ f \ e := hu_eq ▸ Finset.mem_singleton_self u
      rw [Finset.mem_sdiff] at hu_mem
      have hins : insert u e = f := by
        calc insert u e
            = {u} ∪ e := Finset.insert_eq u e
          _ = (f \ e) ∪ e := by rw [hu_eq]
          _ = f := Finset.sdiff_union_of_subset hf.2
      refine ⟨u, ?_, hins⟩
      simp only [link, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hu_mem.2, hins.symm ▸ hf.1⟩
  have hsum_deg_nat : ∑ e ∈ I, deg e = (d + 1) * H.card := by
    calc ∑ e ∈ I, deg e
        = ∑ e ∈ I, (H.filter (fun f ↦ e ⊆ f)).card := Finset.sum_congr rfl hdeg_eq
      _ = ∑ e ∈ I, ∑ f ∈ H, (if e ⊆ f then 1 else 0) := by
          simp only [Finset.card_filter]
      _ = ∑ f ∈ H, ∑ e ∈ I, (if e ⊆ f then 1 else 0) := Finset.sum_comm
      _ = ∑ f ∈ H, (I.filter (fun e ↦ e ⊆ f)).card := by
          simp only [Finset.card_filter]
      _ = ∑ f ∈ H, (f.powersetCard d).card := by
          refine Finset.sum_congr rfl (fun f _ ↦ ?_)
          congr 1
          ext e
          simp only [I, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          tauto
      _ = ∑ _f ∈ H, (d + 1) := by
          refine Finset.sum_congr rfl (fun f hf ↦ ?_)
          have hf_card : f.card = d + 1 := (Finset.mem_powersetCard.mp (hHsub hf)).2
          rw [Finset.card_powersetCard, hf_card, Nat.choose_succ_self_right]
      _ = (d + 1) * H.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hchoose_mul_fact : ∀ k, N.choose k * Nat.factorial k ≤ N ^ k := by
    intro k
    have hdesc : ∀ r, N.descFactorial r ≤ N ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.descFactorial_succ, pow_succ']
        exact Nat.mul_le_mul (Nat.sub_le N r) ih
    calc N.choose k * Nat.factorial k
        = Nat.factorial k * N.choose k := mul_comm _ _
      _ = N.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose N k).symm
      _ ≤ N ^ k := hdesc k
  have hI_le : (I.card : ℝ) ≤ (N : ℝ) ^ d := by
    have hnat : I.card ≤ N ^ d := by
      rw [hI_card]
      calc N.choose d
          ≤ N.choose d * Nat.factorial d := Nat.le_mul_of_pos_right _ (Nat.factorial_pos d)
        _ ≤ N ^ d := hchoose_mul_fact d
    exact_mod_cast hnat
  have hJ_le : (J.card : ℝ) * (Nat.factorial m : ℝ) ≤ (N : ℝ) ^ m := by
    rw [hJ_card]
    exact_mod_cast hchoose_mul_fact m
  let S : ℝ := ∑ e ∈ I, (deg e : ℝ)
  have hS_eq : S = ((d + 1 : ℕ) : ℝ) * (H.card : ℝ) := by
    dsimp only [S]
    exact_mod_cast hsum_deg_nat
  have hS_ge : ε * (N : ℝ) ^ (d + 1) ≤ S := by
    rw [hS_eq]
    have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
    calc ε * (N : ℝ) ^ (d + 1)
        = 1 * (ε * (N : ℝ) ^ (d + 1)) := (one_mul _).symm
      _ ≤ ((d + 1 : ℕ) : ℝ) * (H.card : ℝ) :=
          mul_le_mul hd1 hHcard (by positivity) (by positivity)
  have hsum_cond : 2 * (m : ℝ) * (I.card : ℝ) ≤ S := by
    have h2m : 2 * (m : ℝ) ≤ ε * (N : ℝ) := by linarith
    calc 2 * (m : ℝ) * (I.card : ℝ)
        ≤ (ε * (N : ℝ)) * (N : ℝ) ^ d :=
          mul_le_mul h2m hI_le (Nat.cast_nonneg _) (by positivity)
      _ = ε * (N : ℝ) ^ (d + 1) := by ring
      _ ≤ S := hS_ge
  have hconv := convex_choose_sum_lower I hI_ne deg m hm hsum_cond
  have hlow : (ε / 2) ^ m * (N : ℝ) ^ m * (N : ℝ) ^ d / (Nat.factorial m : ℝ) ≤
      (I.card : ℝ) * ((S / (I.card : ℝ)) / 2) ^ m / (Nat.factorial m : ℝ) := by
    have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    apply div_le_div_of_nonneg_right _ (le_of_lt hfact_pos)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [hk]
    have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI_ne.card_pos
    have hI_ne0 : (I.card : ℝ) ≠ 0 := ne_of_gt hI_pos
    have hrhs : (I.card : ℝ) * ((S / (I.card : ℝ)) / 2) ^ (k + 1) =
        S ^ (k + 1) / ((I.card : ℝ) ^ k * 2 ^ (k + 1)) := by
      rw [div_div, div_pow, mul_pow, pow_succ (I.card : ℝ) k]
      field_simp
    rw [hrhs, le_div_iff₀ (by positivity)]
    have hA_pow : (I.card : ℝ) ^ k ≤ ((N : ℝ) ^ d) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hI_le k
    calc (ε / 2) ^ (k + 1) * (N : ℝ) ^ (k + 1) * (N : ℝ) ^ d * ((I.card : ℝ) ^ k * 2 ^ (k + 1))
        = ε ^ (k + 1) * (N : ℝ) ^ (k + 1) * (N : ℝ) ^ d * (I.card : ℝ) ^ k := by
          rw [div_pow]
          field_simp
      _ ≤ ε ^ (k + 1) * (N : ℝ) ^ (k + 1) * (N : ℝ) ^ d * ((N : ℝ) ^ d) ^ k :=
          mul_le_mul_of_nonneg_left hA_pow (by positivity)
      _ = (ε * (N : ℝ) ^ (d + 1)) ^ (k + 1) := by ring
      _ ≤ S ^ (k + 1) := pow_le_pow_left₀ (by positivity) hS_ge (k + 1)
  have hdouble_nat : ∑ e ∈ I, (deg e).choose m =
      ∑ U ∈ J, (I.filter (fun e ↦ Disjoint e U ∧ ∀ u ∈ U, insert u e ∈ H)).card := by
    calc ∑ e ∈ I, (deg e).choose m
        = ∑ e ∈ I, ((link e).powersetCard m).card := by
          simp only [deg, Finset.card_powersetCard]
      _ = ∑ e ∈ I, (J.filter (fun U ↦ Disjoint e U ∧ ∀ u ∈ U, insert u e ∈ H)).card := by
          refine Finset.sum_congr rfl (fun e _ ↦ ?_)
          congr 1
          ext U
          simp only [J, link, Finset.mem_powersetCard, Finset.mem_filter,
            Finset.subset_univ, true_and, Finset.disjoint_right]
          simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hsub, hcard⟩
            exact ⟨hcard, fun u hu ↦ (hsub hu).1, fun u hu ↦ (hsub hu).2⟩
          · rintro ⟨hcard, hdisj, hins⟩
            exact ⟨fun u hu ↦ ⟨hdisj hu, hins u hu⟩, hcard⟩
      _ = ∑ e ∈ I, ∑ U ∈ J, (if (Disjoint e U ∧ ∀ u ∈ U, insert u e ∈ H) then 1 else 0) := by
          simp only [Finset.card_filter]
      _ = ∑ U ∈ J, ∑ e ∈ I, (if (Disjoint e U ∧ ∀ u ∈ U, insert u e ∈ H) then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ U ∈ J, (I.filter (fun e ↦ Disjoint e U ∧ ∀ u ∈ U, insert u e ∈ H)).card := by
          simp only [Finset.card_filter]
  have hsum_U : (J.card : ℝ) * ((ε / 2) ^ m * (N : ℝ) ^ d) ≤
      ∑ U ∈ J, ((I.filter (fun e ↦ Disjoint e U ∧ ∀ u ∈ U, insert u e ∈ H)).card : ℝ) := by
    have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hJ_div : (J.card : ℝ) ≤ (N : ℝ) ^ m / (Nat.factorial m : ℝ) := by
      rw [le_div_iff₀ hfact_pos]
      exact hJ_le
    have hdouble_real : ∑ e ∈ I, ((deg e).choose m : ℝ) =
        ∑ U ∈ J, ((I.filter (fun e ↦ Disjoint e U ∧ ∀ u ∈ U, insert u e ∈ H)).card : ℝ) := by
      exact_mod_cast hdouble_nat
    calc (J.card : ℝ) * ((ε / 2) ^ m * (N : ℝ) ^ d)
        ≤ ((N : ℝ) ^ m / (Nat.factorial m : ℝ)) * ((ε / 2) ^ m * (N : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_right hJ_div (by positivity)
      _ = (ε / 2) ^ m * (N : ℝ) ^ m * (N : ℝ) ^ d / (Nat.factorial m : ℝ) := by ring
      _ ≤ (I.card : ℝ) * ((S / (I.card : ℝ)) / 2) ^ m / (Nat.factorial m : ℝ) := hlow
      _ ≤ ∑ e ∈ I, ((deg e).choose m : ℝ) := hconv
      _ = ∑ U ∈ J, ((I.filter (fun e ↦ Disjoint e U ∧ ∀ u ∈ U, insert u e ∈ H)).card : ℝ) :=
          hdouble_real
  by_contra hnone
  push_neg at hnone
  have hlt : ∑ U ∈ J, ((I.filter (fun e ↦ Disjoint e U ∧ ∀ u ∈ U, insert u e ∈ H)).card : ℝ) <
      ∑ _U ∈ J, ((ε / 2) ^ m * (N : ℝ) ^ d) :=
    Finset.sum_lt_sum_of_nonempty hJ_ne (fun U hU ↦ hnone U hU)
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  linarith

/-- Induction on d >= 1. Base case d = 1: the set S = {v : Fin N | {v} in H} has card = H.card >= eps * N >= 4 * m >= m, so pick V 0 <= S of size m. Inductive step d -> d + 1 (with d >= 1): apply erdos_1964_step to H to get U of size m such that H' = (univ.powersetCard d).filter (fun e => Disjoint e U /\ forall u in U, insert u e in H) satisfies eps' * N^d <= H'.card with eps' = (eps / 2)^m in (0, 1]. Verify the IH hypotheses for (d, m, N, eps'): since 4 / eps' = 4 * (2 / eps)^m <= (4 / eps)^(2 * m) (as eps <= 1 and m >= 1), raising to (4 * 2^d) * m^(d-1) gives (4 / eps')^((4 * 2^d) * m^(d-1)) <= (4 / eps)^((4 * 2^(d+1)) * m^d) <= N, and similarly 4 * m / eps' <= (4 / eps)^(3 * m) <= (4 / eps)^((4 * 2^(d+1)) * m^d) <= N gives 4 * m <= eps' * N. By IH obtain V' : Fin d -> Finset (Fin N) for H'. Set V = Fin.cons U V'. Each V' i is disjoint from U because any v in V' i extends to a transversal e in H' (using m >= 1) and Disjoint e U. For any transversal f of V, Finset.image f Finset.univ = insert (f 0) (Finset.image (f ∘ Fin.succ) Finset.univ) is in H. -/
lemma erdos_1964_complete_partite (d : ℕ) (hd : 1 ≤ d) :
    ∀ (m N : ℕ) (hm : 1 ≤ m) (ε : ℝ), 0 < ε → ε ≤ 1 →
      4 * (m : ℝ) ≤ ε * (N : ℝ) →
      (4 / ε) ^ ((4 * 2 ^ d : ℕ) * m ^ (d - 1)) ≤ (N : ℝ) →
      ∀ H : Finset (Finset (Fin N)),
        H ⊆ (Finset.univ : Finset (Fin N)).powersetCard d →
        ε * (N : ℝ) ^ d ≤ (H.card : ℝ) →
        ∃ V : Fin d → Finset (Fin N),
          (∀ i j : Fin d, i ≠ j → Disjoint (V i) (V j)) ∧
          (∀ i : Fin d, (V i).card = m) ∧
          (∀ f : Fin d → Fin N, (∀ i : Fin d, f i ∈ V i) → Finset.image f Finset.univ ∈ H) := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro m N hm ε hε0 hε1 hmN _hNpow H hHsub hHcard
    let S : Finset (Fin N) := Finset.univ.filter (fun v : Fin N ↦ ({v} : Finset (Fin N)) ∈ H)
    have hScard_eq : S.card = H.card := by
      refine Finset.card_bij (fun v _ ↦ ({v} : Finset (Fin N))) ?_ ?_ ?_
      · intro v hv
        exact (Finset.mem_filter.mp hv).2
      · intro v₁ _ v₂ _ hEq
        exact Finset.singleton_injective hEq
      · intro e he
        have he1 : e.card = 1 := (Finset.mem_powersetCard.mp (hHsub he)).2
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp he1
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, he⟩, rfl⟩
    have hm_le_S : m ≤ S.card := by
      have hm_real : (m : ℝ) ≤ (S.card : ℝ) := by
        rw [hScard_eq]
        have h1 : ε * (N : ℝ) = ε * (N : ℝ) ^ 1 := by ring
        have h0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      exact_mod_cast hm_real
    obtain ⟨V0, hV0S, hV0card⟩ := Finset.exists_subset_card_eq hm_le_S
    refine ⟨fun _ ↦ V0, ?_, fun _ ↦ hV0card, ?_⟩
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
    · intro f hf
      have himg : Finset.image f Finset.univ = {f 0} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩
          rw [Subsingleton.elim i 0]
        · rintro rfl
          exact ⟨0, rfl⟩
      rw [himg]
      exact (Finset.mem_filter.mp (hV0S (hf 0))).2
  | succ d hd ih =>
    intro m N hm ε hε0 hε1 hmN hNpow H hHsub hHcard
    obtain ⟨U, hUmem, hH'card⟩ := erdos_1964_step d m N hd hm ε hε0 hε1 hmN H hHsub hHcard
    have hUcard : U.card = m := (Finset.mem_powersetCard.mp hUmem).2
    let H' : Finset (Finset (Fin N)) :=
      ((Finset.univ : Finset (Fin N)).powersetCard d).filter
        (fun e ↦ Disjoint e U ∧ ∀ u ∈ U, insert u e ∈ H)
    let ε' : ℝ := (ε / 2) ^ m
    have hε'0 : 0 < ε' := by positivity
    have hε'1 : ε' ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h4_le : (4 : ℝ) ≤ 4 / ε := by
      rw [le_div_iff₀ hε0]
      linarith
    have h1_le : (1 : ℝ) ≤ 4 / ε := by linarith
    have h4div_le : 4 / ε' ≤ (4 / ε) ^ (2 * m) := by
      have h4div_eq : 4 / ε' = 4 * (2 / ε) ^ m := by
        dsimp only [ε']
        rw [div_pow, div_pow]
        field_simp
      rw [h4div_eq]
      have h2le4 : (2 / ε) ^ m ≤ (4 / ε) ^ m :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by norm_num) (le_of_lt hε0)) m
      calc 4 * (2 / ε) ^ m
          ≤ (4 / ε) * (4 / ε) ^ m :=
            mul_le_mul h4_le h2le4 (by positivity) (by positivity)
        _ = (4 / ε) ^ (m + 1) := by rw [pow_succ']
        _ ≤ (4 / ε) ^ (2 * m) := pow_le_pow_right₀ h1_le (by omega)
    have hexp_eq : 2 * m * ((4 * 2 ^ d : ℕ) * m ^ (d - 1)) =
        (4 * 2 ^ (d + 1) : ℕ) * m ^ (d + 1 - 1) := by
      have hmd : m * m ^ (d - 1) = m ^ d := by
        conv_rhs => rw [← Nat.sub_add_cancel hd]
        rw [pow_succ']
      simp only [Nat.add_sub_cancel]
      calc 2 * m * (4 * 2 ^ d * m ^ (d - 1))
          = (4 * (2 ^ d * 2)) * (m * m ^ (d - 1)) := by ring
        _ = (4 * 2 ^ (d + 1)) * m ^ d := by rw [← pow_succ, hmd]
    have hNpow' : (4 / ε') ^ ((4 * 2 ^ d : ℕ) * m ^ (d - 1)) ≤ (N : ℝ) := by
      calc (4 / ε') ^ ((4 * 2 ^ d : ℕ) * m ^ (d - 1))
          ≤ ((4 / ε) ^ (2 * m)) ^ ((4 * 2 ^ d : ℕ) * m ^ (d - 1)) :=
            pow_le_pow_left₀ (by positivity) h4div_le _
        _ = (4 / ε) ^ (2 * m * ((4 * 2 ^ d : ℕ) * m ^ (d - 1))) := (pow_mul _ _ _).symm
        _ = (4 / ε) ^ ((4 * 2 ^ (d + 1) : ℕ) * m ^ (d + 1 - 1)) := by rw [hexp_eq]
        _ ≤ (N : ℝ) := hNpow
    have hmN' : 4 * (m : ℝ) ≤ ε' * (N : ℝ) := by
      have hm_le_pow : (m : ℝ) ≤ (4 / ε) ^ m := by
        have hm2 : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
        have hm2_real : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hm2
        exact hm2_real.trans (pow_le_pow_left₀ (by norm_num) (by linarith) m)
      have h3m_le : 3 * m ≤ (4 * 2 ^ (d + 1) : ℕ) * m ^ (d + 1 - 1) := by
        simp only [Nat.add_sub_cancel]
        have hpow2 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
        have hmd : m ≤ m ^ d := Nat.le_self_pow (by omega : d ≠ 0) m
        calc 3 * m
            ≤ (4 * 2 ^ (d + 1)) * m := Nat.mul_le_mul_right m (by omega)
          _ ≤ (4 * 2 ^ (d + 1)) * m ^ d := Nat.mul_le_mul_left _ hmd
      have hdiv_le_N : 4 * (m : ℝ) / ε' ≤ (N : ℝ) := by
        calc 4 * (m : ℝ) / ε'
            = (m : ℝ) * (4 / ε') := by ring
          _ ≤ (4 / ε) ^ m * (4 / ε) ^ (2 * m) :=
            mul_le_mul hm_le_pow h4div_le (by positivity) (by positivity)
          _ = (4 / ε) ^ (3 * m) := by rw [← pow_add]; ring_nf
          _ ≤ (4 / ε) ^ ((4 * 2 ^ (d + 1) : ℕ) * m ^ (d + 1 - 1)) :=
            pow_le_pow_right₀ h1_le h3m_le
          _ ≤ (N : ℝ) := hNpow
      have := (div_le_iff₀ hε'0).mp hdiv_le_N
      linarith
    obtain ⟨V', hV'_disj, hV'_card, hV'_mem⟩ :=
      ih m N hm ε' hε'0 hε'1 hmN' hNpow' H' (Finset.filter_subset _ _) hH'card
    have hV'_disj_U : ∀ i : Fin d, Disjoint (V' i) U := by
      intro i
      rw [Finset.disjoint_left]
      intro v hv
      have hne : ∀ j : Fin d, (V' j).Nonempty := fun j ↦
        Finset.card_pos.mp (by rw [hV'_card j]; omega)
      let f : Fin d → Fin N := fun j ↦ if j = i then v else (hne j).choose
      have hf : ∀ j : Fin d, f j ∈ V' j := by
        intro j
        dsimp only [f]
        split_ifs with hji
        · exact hji ▸ hv
        · exact (hne j).choose_spec
      have hfH' : Finset.image f Finset.univ ∈ H' := hV'_mem f hf
      have hdisj : Disjoint (Finset.image f Finset.univ) U := (Finset.mem_filter.mp hfH').2.1
      have hv_img : v ∈ Finset.image f Finset.univ := by
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        simp [f]
      exact Finset.disjoint_left.mp hdisj hv_img
    let V : Fin (d + 1) → Finset (Fin N) := Fin.cons U V'
    refine ⟨V, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · intro hij; exact absurd rfl hij
        · intro _; exact (hV'_disj_U j').symm
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · intro _; exact hV'_disj_U i'
        · intro hij
          have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.succ h)
          exact hV'_disj i' j' hij'
    · intro i
      refine Fin.cases hUcard (fun i' ↦ hV'_card i') i
    · intro f hf
      have hf' : ∀ i : Fin d, (f ∘ Fin.succ) i ∈ V' i := fun i ↦ hf i.succ
      have hmemH' : Finset.image (f ∘ Fin.succ) Finset.univ ∈ H' := hV'_mem (f ∘ Fin.succ) hf'
      have hins : insert (f 0) (Finset.image (f ∘ Fin.succ) Finset.univ) ∈ H :=
        (Finset.mem_filter.mp hmemH').2.2 (f 0) (hf 0)
      have himg : Finset.image f Finset.univ =
          insert (f 0) (Finset.image (f ∘ Fin.succ) Finset.univ) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Function.comp_apply]
        constructor
        · rintro ⟨i, rfl⟩
          exact Fin.cases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨j.succ, rfl⟩
      rw [himg]
      exact hins

/-- Set d = Nat.ceil ((t : Real)^2 / alpha) + t + 1 (so d >= t + 1 >= 3) and delta = 1 / ((d : Real) - 1) > 0. Apply ramsey_supersaturation with t, d to get eps in (0, 1] and N0. Choose c1 > 0 small enough that (4 * 2^d : Real) * c1^(d - 1) * Real.log (4 / eps) <= 1, and set c0 = c1 / 2. For N sufficiently large in atTop, N >= N0, N >= 2, m := Nat.floor (c1 * (Real.log N)^delta) >= 1, c0 * (Real.log N)^delta <= m <= d * m, 4 * m <= eps * N, and (4 / eps)^((4 * 2^d) * m^(d - 1)) <= N (by taking logs and using ((Real.log N)^delta)^(d-1) = Real.log N). For any c : Finset (Fin N) -> Bool, ramsey_supersaturation gives b : Bool and H = {S in univ.powersetCard d | all t-subsets of S have color b} with eps * N^d <= H.card. Apply erdos_1964_complete_partite to H to get pairwise disjoint V : Fin d -> Finset (Fin N) of size m each whose transversals lie in H. Set X = Finset.univ.biUnion V, so X.card = d * m >= c0 * (Real.log N)^delta. Every rainbow t-subset of X (choosing t parts and 1 vertex from each) extends to a transversal of V and therefore has color b; there are (d.choose t) * m^t such t-subsets. Hence the count of !b-colored t-subsets in X is at most (d * m).choose t - (d.choose t) * m^t. Using (d * m).choose t <= d^t * m^t / t!, (d - t)^t / t! <= d.choose t, Bernoulli's inequality (1 - t/d)^t >= 1 - t^2/d, and t^2/d < alpha (since d > t^2 / alpha), deduce (1 - alpha) * ((d * m).choose t : Real) < (d.choose t : Real) * (m : Real)^t, so the !b-count is strictly less than alpha * ((X.card.choose t) : Real). -/
lemma cfs08_blowup_imbalance (t : ℕ) (ht : 2 ≤ t) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ᶠ N : ℕ in atTop,
      ∀ c : Finset (Fin N) → Bool,
        ∃ X : Finset (Fin N),
          c0 * (Real.log (N : ℝ)) ^ (1 / (((Nat.ceil ((t : ℝ) ^ 2 / α) + t + 1 : ℕ) : ℝ) - 1)) ≤
            (X.card : ℝ) ∧
          ∃ b : Bool,
            (((X.powersetCard t).filter (fun e ↦ c e = b)).card : ℝ) <
              α * ((X.card.choose t) : ℝ) := by
  let d : ℕ := Nat.ceil ((t : ℝ) ^ 2 / α) + t + 1
  let δ : ℝ := 1 / ((d : ℝ) - 1)
  have hd_ge : t + 1 ≤ d := by dsimp only [d]; omega
  have hd_pos_nat : 1 ≤ d := by omega
  have hd_ge2 : 2 ≤ d := by omega
  have hd_sub1_pos : 1 ≤ d - 1 := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_sub1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd_pos_nat, Nat.cast_one]
  have hd_sub1_real_ge1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    rw [← hd_sub1_eq]
    exact_mod_cast hd_sub1_pos
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    positivity
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]
    rw [div_le_one (by linarith)]
    exact hd_sub1_real_ge1
  have hδ_mul : δ * ((d - 1 : ℕ) : ℝ) = 1 := by
    dsimp only [δ]
    rw [hd_sub1_eq, one_div_mul_cancel (by linarith)]
  have hmul_δ : ((d - 1 : ℕ) : ℝ) * δ = 1 := by rw [mul_comm, hδ_mul]
  obtain ⟨ε, hε0, hε1, N0, hram⟩ := ramsey_supersaturation t d (by omega) (by omega)
  have h4div_gt1 : (1 : ℝ) < 4 / ε := by
    rw [lt_div_iff₀ hε0]
    linarith
  have hlog4_pos : 0 < Real.log (4 / ε) := Real.log_pos h4div_gt1
  let K : ℝ := ((4 * 2 ^ d : ℕ) : ℝ) * Real.log (4 / ε)
  have hK_pos : 0 < K := by
    dsimp only [K]
    positivity
  let c1 : ℝ := min 1 (1 / K)
  have hc1_pos : 0 < c1 := lt_min zero_lt_one (one_div_pos.mpr hK_pos)
  have hc1_le1 : c1 ≤ 1 := min_le_left _ _
  have hc1_leK : c1 ≤ 1 / K := min_le_right _ _
  have hKc1 : K * c1 ^ (d - 1) ≤ 1 := by
    have hpow : c1 ^ (d - 1) ≤ c1 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d - 1 ≠ 0)
      rw [hk, pow_succ']
      have hk1 : c1 ^ k ≤ 1 := pow_le_one₀ (le_of_lt hc1_pos) hc1_le1
      nlinarith
    calc K * c1 ^ (d - 1)
        ≤ K * (1 / K) := mul_le_mul_of_nonneg_left (hpow.trans hc1_leK) (le_of_lt hK_pos)
      _ = 1 := mul_one_div_cancel (ne_of_gt hK_pos)
  let c0 : ℝ := c1 / 2
  refine ⟨c0, by positivity, ?_⟩
  let N1 : ℕ := max N0 (max (Nat.ceil (Real.exp 1))
    (max (Nat.ceil (Real.exp ((2 / c1) ^ (d - 1)))) (Nat.ceil ((8 * c1 / ε) ^ 2))))
  rw [Filter.eventually_atTop]
  refine ⟨N1, fun N hN c ↦ ?_⟩
  have hN0 : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN_exp1 : Real.exp 1 ≤ (N : ℝ) := by
    have hle : Nat.ceil (Real.exp 1) ≤ N :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have hN_exp2 : Real.exp ((2 / c1) ^ (d - 1)) ≤ (N : ℝ) := by
    have hle : Nat.ceil (Real.exp ((2 / c1) ^ (d - 1))) ≤ N :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have hN_sq : (8 * c1 / ε) ^ 2 ≤ (N : ℝ) := by
    have hle : Nat.ceil ((8 * c1 / ε) ^ 2) ≤ N :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hN_exp1
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hN_exp1
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlogN_ge1
  have hlogN_ge2 : (2 / c1) ^ (d - 1) ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp ((2 / c1) ^ (d - 1))]
    exact Real.log_le_log (Real.exp_pos _) hN_exp2
  have h2_le_c1L : 2 ≤ c1 * (Real.log (N : ℝ)) ^ δ := by
    have h1 : ((2 / c1) ^ (d - 1 : ℕ)) ^ δ ≤ (Real.log (N : ℝ)) ^ δ :=
      Real.rpow_le_rpow (by positivity) hlogN_ge2 (le_of_lt hδ_pos)
    have h2 : ((2 / c1) ^ (d - 1 : ℕ)) ^ δ = 2 / c1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hmul_δ, Real.rpow_one]
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (le_of_lt hc1_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hc1_pos)] at h3
  let m : ℕ := Nat.floor (c1 * (Real.log (N : ℝ)) ^ δ)
  have hm_ge2 : 2 ≤ m := Nat.le_floor (by exact_mod_cast h2_le_c1L)
  have hm_ge1 : 1 ≤ m := by omega
  have hm_le : (m : ℝ) ≤ c1 * (Real.log (N : ℝ)) ^ δ := Nat.floor_le (by positivity)
  have hc0L_le_m : c0 * (Real.log (N : ℝ)) ^ δ ≤ (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one (c1 * (Real.log (N : ℝ)) ^ δ)
    dsimp only [c0, m] at hlt ⊢
    linarith
  have hmN : 4 * (m : ℝ) ≤ ε * (N : ℝ) := by
    have hL_le_log : (Real.log (N : ℝ)) ^ δ ≤ Real.log (N : ℝ) := by
      calc (Real.log (N : ℝ)) ^ δ
          ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogN_ge1 hδ_le1
        _ = Real.log (N : ℝ) := Real.rpow_one _
    have hlog_le_sqrt : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have hsq : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
        conv_lhs => rw [← Real.sq_sqrt (le_of_lt hN_pos)]
        rw [Real.log_pow]
        norm_num
      rw [hsq]
      have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_pos)
      linarith
    have hsqrt_ge : 8 * c1 / ε ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le hN_sq
    have h8 : 8 * c1 * Real.sqrt (N : ℝ) ≤ ε * (N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε0).mp hsqrt_ge) (Real.sqrt_nonneg (N : ℝ))
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (le_of_lt hN_pos)
      nlinarith
    calc 4 * (m : ℝ)
        ≤ 4 * (c1 * (Real.log (N : ℝ)) ^ δ) := by linarith
      _ ≤ 4 * (c1 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_le_log (le_of_lt hc1_pos)) (by norm_num)
      _ ≤ 4 * (c1 * (2 * Real.sqrt (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le_sqrt (le_of_lt hc1_pos)) (by norm_num)
      _ = 8 * c1 * Real.sqrt (N : ℝ) := by ring
      _ ≤ ε * (N : ℝ) := h8
  have hNpow : (4 / ε) ^ ((4 * 2 ^ d : ℕ) * m ^ (d - 1)) ≤ (N : ℝ) := by
    have hpow_le : (m : ℝ) ^ (d - 1) ≤ c1 ^ (d - 1) * Real.log (N : ℝ) := by
      have hLpow : ((Real.log (N : ℝ)) ^ δ) ^ (d - 1) = Real.log (N : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hlogN_pos), hδ_mul, Real.rpow_one]
      calc (m : ℝ) ^ (d - 1)
          ≤ (c1 * (Real.log (N : ℝ)) ^ δ) ^ (d - 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le _
        _ = c1 ^ (d - 1) * ((Real.log (N : ℝ)) ^ δ) ^ (d - 1) := mul_pow _ _ _
        _ = c1 ^ (d - 1) * Real.log (N : ℝ) := by rw [hLpow]
    have hlog_le : Real.log ((4 / ε) ^ ((4 * 2 ^ d : ℕ) * m ^ (d - 1))) ≤ Real.log (N : ℝ) := by
      rw [Real.log_pow]
      have hcast : (((4 * 2 ^ d : ℕ) * m ^ (d - 1) : ℕ) : ℝ) =
          ((4 * 2 ^ d : ℕ) : ℝ) * (m : ℝ) ^ (d - 1) := by push_cast; rfl
      rw [hcast]
      calc ((4 * 2 ^ d : ℕ) : ℝ) * (m : ℝ) ^ (d - 1) * Real.log (4 / ε)
          ≤ ((4 * 2 ^ d : ℕ) : ℝ) * (c1 ^ (d - 1) * Real.log (N : ℝ)) * Real.log (4 / ε) := by
            apply mul_le_mul_of_nonneg_right _ (le_of_lt hlog4_pos)
            exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (K * c1 ^ (d - 1)) * Real.log (N : ℝ) := by dsimp only [K]; ring
        _ ≤ 1 * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right hKc1 (le_of_lt hlogN_pos)
        _ = Real.log (N : ℝ) := one_mul _
    exact (Real.log_le_log_iff (by positivity) hN_pos).mp hlog_le
  obtain ⟨b, hb⟩ := hram N hN0 c
  let H : Finset (Finset (Fin N)) :=
    ((Finset.univ : Finset (Fin N)).powersetCard d).filter
      (fun S ↦ ∀ e ∈ S.powersetCard t, c e = b)
  obtain ⟨V, hV_disj, hV_card, hV_mem⟩ :=
    erdos_1964_complete_partite d hd_pos_nat m N hm_ge1 ε hε0 hε1 hmN hNpow H
      (Finset.filter_subset _ _) hb
  let X : Finset (Fin N) := Finset.univ.biUnion V
  have hX_card : X.card = d * m := by
    dsimp only [X]
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hV_disj i j hij)]
    simp [hV_card]
  have hX_ge : c0 * (Real.log (N : ℝ)) ^ δ ≤ (X.card : ℝ) := by
    rw [hX_card]
    have hmd : (m : ℝ) ≤ ((d * m : ℕ) : ℝ) := by
      have : m ≤ d * m := Nat.le_mul_of_pos_left m (by omega)
      exact_mod_cast this
    exact hc0L_le_m.trans hmd
  refine ⟨X, hX_ge, !b, ?_⟩
  have hV_ne : ∀ i : Fin d, (V i).Nonempty := fun i ↦
    Finset.card_pos.mp (by rw [hV_card i]; omega)
  let J : Finset (Finset (Fin d)) := (Finset.univ : Finset (Fin d)).powersetCard t
  let R : Finset (Fin d) → Finset (Finset (Fin N)) := fun I ↦
    (Fintype.piFinset (fun i : I ↦ V i.1)).image (fun g ↦ Finset.univ.image g)
  have hR_card : ∀ I ∈ J, (R I).card = m ^ t := by
    intro I hI
    have hI_card : I.card = t := (Finset.mem_powersetCard.mp hI).2
    dsimp only [R]
    rw [Finset.card_image_of_injOn]
    · rw [Fintype.card_piFinset]
      simp [hV_card, hI_card]
    · intro g₁ hg₁ g₂ hg₂ hEq
      dsimp only at hEq
      rw [Finset.mem_coe, Fintype.mem_piFinset] at hg₁ hg₂
      funext i
      have hmem : g₁ i ∈ Finset.univ.image g₂ := by
        rw [← hEq]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have hij : i.1 = j.1 := by
        by_contra hne
        exact Finset.disjoint_left.mp (hV_disj i.1 j.1 hne) (hg₁ i) (hj ▸ hg₂ j)
      have : i = j := Subtype.ext hij
      rw [← hj, this]
  have hR_disj : (J : Set (Finset (Fin d))).PairwiseDisjoint R := by
    intro I₁ _ I₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    dsimp only [R] at he₁ he₂
    obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨g₂, hg₂, hEq⟩ := Finset.mem_image.mp he₂
    rw [Fintype.mem_piFinset] at hg₁ hg₂
    apply hne
    ext k
    constructor
    · intro hk₁
      have hmem : g₁ ⟨k, hk₁⟩ ∈ Finset.univ.image g₂ := by
        rw [hEq]
        exact Finset.mem_image.mpr ⟨⟨k, hk₁⟩, Finset.mem_univ _, rfl⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have hkj : k = j.1 := by
        by_contra hkj_ne
        exact Finset.disjoint_left.mp (hV_disj k j.1 hkj_ne) (hg₁ ⟨k, hk₁⟩) (hj ▸ hg₂ j)
      rw [hkj]
      exact j.2
    · intro hk₂
      have hmem : g₂ ⟨k, hk₂⟩ ∈ Finset.univ.image g₁ := by
        rw [← hEq]
        exact Finset.mem_image.mpr ⟨⟨k, hk₂⟩, Finset.mem_univ _, rfl⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      have hki : k = i.1 := by
        by_contra hki_ne
        exact Finset.disjoint_left.mp (hV_disj k i.1 hki_ne) (hg₂ ⟨k, hk₂⟩) (hi ▸ hg₁ i)
      rw [hki]
      exact i.2
  have hR_sub : J.biUnion R ⊆ (X.powersetCard t).filter (fun e ↦ c e = b) := by
    intro e he
    obtain ⟨I, hI, heR⟩ := Finset.mem_biUnion.mp he
    have hI_card : I.card = t := (Finset.mem_powersetCard.mp hI).2
    dsimp only [R] at heR
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp heR
    rw [Fintype.mem_piFinset] at hg
    have hg_inj : Function.Injective g := by
      intro i j hij
      have hval : i.1 = j.1 := by
        by_contra hne
        exact Finset.disjoint_left.mp (hV_disj i.1 j.1 hne) (hg i) (hij ▸ hg j)
      exact Subtype.ext hval
    have he_card : (Finset.univ.image g).card = t := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_coe, hI_card]
    have he_subX : Finset.univ.image g ⊆ X := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, hg i⟩
    let f : Fin d → Fin N := fun k ↦ if hk : k ∈ I then g ⟨k, hk⟩ else (hV_ne k).choose
    have hf : ∀ k : Fin d, f k ∈ V k := by
      intro k
      dsimp only [f]
      split_ifs with hk
      · exact hg ⟨k, hk⟩
      · exact (hV_ne k).choose_spec
    have hfH : Finset.image f Finset.univ ∈ H := hV_mem f hf
    have hf_mono : ∀ e' ∈ (Finset.image f Finset.univ).powersetCard t, c e' = b :=
      (Finset.mem_filter.mp hfH).2
    have he_subS : Finset.univ.image g ⊆ Finset.image f Finset.univ := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨i.1, Finset.mem_univ _, ?_⟩
      simp [f, i.2]
    have hce : c (Finset.univ.image g) = b :=
      hf_mono _ (Finset.mem_powersetCard.mpr ⟨he_subS, he_card⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨he_subX, he_card⟩, hce⟩
  have hgood_ge : d.choose t * m ^ t ≤ ((X.powersetCard t).filter (fun e ↦ c e = b)).card := by
    calc d.choose t * m ^ t
        = J.card * m ^ t := by
          dsimp only [J]
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ = ∑ _I ∈ J, m ^ t := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ I ∈ J, (R I).card := Finset.sum_congr rfl (fun I hI ↦ (hR_card I hI).symm)
      _ = (J.biUnion R).card := (Finset.card_biUnion hR_disj).symm
      _ ≤ ((X.powersetCard t).filter (fun e ↦ c e = b)).card := Finset.card_le_card hR_sub
  have hpart : ((X.powersetCard t).filter (fun e ↦ c e = !b)).card +
      ((X.powersetCard t).filter (fun e ↦ c e = b)).card = X.card.choose t := by
    have hfilt : (X.powersetCard t).filter (fun e ↦ c e = !b) =
        (X.powersetCard t).filter (fun e ↦ ¬ c e = b) := by
      ext e
      simp only [Finset.mem_filter]
      cases c e <;> cases b <;> simp
    rw [hfilt, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_powersetCard]
  have hchoose_upper : (d * m).choose t * Nat.factorial t ≤ (d * m) ^ t := by
    have hdesc : ∀ r, (d * m).descFactorial r ≤ (d * m) ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.descFactorial_succ, pow_succ']
        exact Nat.mul_le_mul (Nat.sub_le _ _) ih
    calc (d * m).choose t * Nat.factorial t
        = Nat.factorial t * (d * m).choose t := mul_comm _ _
      _ = (d * m).descFactorial t := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
      _ ≤ (d * m) ^ t := hdesc t
  have hchoose_lower : (d - t) ^ t ≤ d.choose t * Nat.factorial t := by
    have hdesc : ∀ k ≤ t, (d - t) ^ k ≤ d.descFactorial k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        calc (d - t) ^ (k + 1)
            = (d - t) * (d - t) ^ k := by ring
          _ ≤ (d - k) * d.descFactorial k := Nat.mul_le_mul (by omega) (ih (by omega))
          _ = d.descFactorial (k + 1) := (Nat.descFactorial_succ d k).symm
    calc (d - t) ^ t
        ≤ d.descFactorial t := hdesc t le_rfl
      _ = Nat.factorial t * d.choose t := Nat.descFactorial_eq_factorial_mul_choose d t
      _ = d.choose t * Nat.factorial t := mul_comm _ _
  have hbernoulli : ∀ (x : ℝ), 0 ≤ x → x ≤ 1 → ∀ k : ℕ, 1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
    intro x hx0 hx1 k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have h1 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hkx : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
      linarith
  have ht2_lt : (t : ℝ) ^ 2 / (d : ℝ) < α := by
    have hceil : (t : ℝ) ^ 2 / α < (d : ℝ) := by
      have h1 : (t : ℝ) ^ 2 / α ≤ (Nat.ceil ((t : ℝ) ^ 2 / α) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((t : ℝ) ^ 2 / α) : ℝ) < (d : ℝ) := by
        dsimp only [d]
        push_cast
        linarith
      exact lt_of_le_of_lt h1 h2
    rw [div_lt_iff₀ hd_pos]
    have := (div_lt_iff₀ hα0).mp hceil
    linarith
  have hstrict : (1 - α) * (((d * m).choose t : ℕ) : ℝ) <
      ((d.choose t : ℕ) : ℝ) * (m : ℝ) ^ t := by
    have hfact_pos : (0 : ℝ) < (Nat.factorial t : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    have hupper_real : (((d * m).choose t : ℕ) : ℝ) * (Nat.factorial t : ℝ) ≤
        (d : ℝ) ^ t * (m : ℝ) ^ t := by
      have h1 : (((d * m).choose t : ℕ) : ℝ) * (Nat.factorial t : ℝ) ≤ ((d * m : ℕ) : ℝ) ^ t := by
        exact_mod_cast hchoose_upper
      simpa [Nat.cast_mul, mul_pow] using h1
    have hlower_real : ((d : ℝ) - (t : ℝ)) ^ t ≤
        ((d.choose t : ℕ) : ℝ) * (Nat.factorial t : ℝ) := by
      have h1 : (((d - t : ℕ) : ℝ)) ^ t ≤ ((d.choose t : ℕ) : ℝ) * (Nat.factorial t : ℝ) := by
        exact_mod_cast hchoose_lower
      rwa [Nat.cast_sub (by omega : t ≤ d)] at h1
    have hbern_t : 1 - (t : ℝ) ^ 2 / (d : ℝ) ≤ (1 - (t : ℝ) / (d : ℝ)) ^ t := by
      have htd0 : 0 ≤ (t : ℝ) / (d : ℝ) := by positivity
      have htd1 : (t : ℝ) / (d : ℝ) ≤ 1 := by
        rw [div_le_one hd_pos]
        exact_mod_cast (show t ≤ d by omega)
      have hb' := hbernoulli ((t : ℝ) / (d : ℝ)) htd0 htd1 t
      have hsq : (t : ℝ) * ((t : ℝ) / (d : ℝ)) = (t : ℝ) ^ 2 / (d : ℝ) := by ring
      rwa [hsq] at hb'
    have hbern_mul : (1 - (t : ℝ) ^ 2 / (d : ℝ)) * (d : ℝ) ^ t ≤ ((d : ℝ) - (t : ℝ)) ^ t := by
      have hmul := mul_le_mul_of_nonneg_right hbern_t (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ t)
      have hrew : (1 - (t : ℝ) / (d : ℝ)) ^ t * (d : ℝ) ^ t = ((d : ℝ) - (t : ℝ)) ^ t := by
        rw [← mul_pow, sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hd_pos)]
      rwa [hrew] at hmul
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdm_pos : (0 : ℝ) < (d : ℝ) ^ t * (m : ℝ) ^ t := by positivity
    have hlt_fact : (1 - α) * (((d * m).choose t : ℕ) : ℝ) * (Nat.factorial t : ℝ) <
        ((d.choose t : ℕ) : ℝ) * (m : ℝ) ^ t * (Nat.factorial t : ℝ) := by
      calc (1 - α) * (((d * m).choose t : ℕ) : ℝ) * (Nat.factorial t : ℝ)
          = (1 - α) * ((((d * m).choose t : ℕ) : ℝ) * (Nat.factorial t : ℝ)) := by ring
        _ ≤ (1 - α) * ((d : ℝ) ^ t * (m : ℝ) ^ t) :=
            mul_le_mul_of_nonneg_left hupper_real (by linarith)
        _ < (1 - (t : ℝ) ^ 2 / (d : ℝ)) * ((d : ℝ) ^ t * (m : ℝ) ^ t) :=
            mul_lt_mul_of_pos_right (by linarith) hdm_pos
        _ = ((1 - (t : ℝ) ^ 2 / (d : ℝ)) * (d : ℝ) ^ t) * (m : ℝ) ^ t := by ring
        _ ≤ ((d : ℝ) - (t : ℝ)) ^ t * (m : ℝ) ^ t :=
            mul_le_mul_of_nonneg_right hbern_mul (by positivity)
        _ ≤ (((d.choose t : ℕ) : ℝ) * (Nat.factorial t : ℝ)) * (m : ℝ) ^ t :=
            mul_le_mul_of_nonneg_right hlower_real (by positivity)
        _ = ((d.choose t : ℕ) : ℝ) * (m : ℝ) ^ t * (Nat.factorial t : ℝ) := by ring
    exact lt_of_mul_lt_mul_right hlt_fact (le_of_lt hfact_pos)
  have hgood_real : ((d.choose t : ℕ) : ℝ) * (m : ℝ) ^ t ≤
      (((X.powersetCard t).filter (fun e ↦ c e = b)).card : ℝ) := by
    exact_mod_cast hgood_ge
  have hpart_real : (((X.powersetCard t).filter (fun e ↦ c e = !b)).card : ℝ) +
      (((X.powersetCard t).filter (fun e ↦ c e = b)).card : ℝ) = ((X.card.choose t : ℕ) : ℝ) := by
    exact_mod_cast hpart
  rw [hX_card] at hpart_real ⊢
  linarith

/-- Unfold Erdos161.Spec.TargetStmtCFS08LowerBound. Given t >= 2 and 0 < alpha < 1/2, set d = Nat.ceil ((t : Real)^2 / alpha) + t + 1 and delta = 1 / ((d : Real) - 1) > 0, and apply cfs08_blowup_imbalance to obtain c0 > 0 and the eventual imbalance property. For each N where the property holds, the defining set S of balancedColoringThreshold N t alpha is nonempty (N + 1 in S vacuously since X.card <= N). Hence m := balancedColoringThreshold N t alpha = sInf S belongs to S by Nat.sInf_mem, giving a coloring c where every X with m <= X.card has at least alpha * X.card.choose t edges of each color. Applying the imbalance property to c produces X with c0 * (Real.log N)^delta <= X.card and some color b having strictly fewer than alpha * X.card.choose t edges, which forces X.card < m and hence c0 * (Real.log N)^delta <= (m : Real). -/
theorem target_proof : Erdos161.Spec.TargetStmtCFS08LowerBound := by
  intro t ht α hα0 hα1
  let d : ℕ := Nat.ceil ((t : ℝ) ^ 2 / α) + t + 1
  let δ : ℝ := 1 / ((d : ℝ) - 1)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have hd_gt1 : (1 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 1 < d by dsimp only [d]; omega)
    have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    positivity
  obtain ⟨c0, hc0_pos, hev⟩ := cfs08_blowup_imbalance t ht α hα0 hα1
  refine ⟨δ, c0, hδ_pos, hc0_pos, ?_⟩
  refine hev.mono ?_
  intro N hN
  have hSne :
      {m | ∃ c : Finset (Fin N) → Bool, ∀ X : Finset (Fin N), m ≤ X.card →
        ∀ b : Bool, let count := ((X.powersetCard t).filter (fun e ↦ c e = b)).card
        0 < count ∧ α * (X.card.choose t : ℝ) ≤ count}.Nonempty := by
    refine ⟨N + 1, fun _ ↦ false, ?_⟩
    intro X hX
    have hXle : X.card ≤ N := by
      calc X.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ X)
        _ = N := by simp
    omega
  have hm_mem := Nat.sInf_mem hSne
  change ∃ c : Finset (Fin N) → Bool, ∀ X : Finset (Fin N),
      Erdos161.Spec.balancedColoringThreshold N t α ≤ X.card →
      ∀ b : Bool, let count := ((X.powersetCard t).filter (fun e ↦ c e = b)).card
      0 < count ∧ α * (X.card.choose t : ℝ) ≤ count at hm_mem
  obtain ⟨c, hc⟩ := hm_mem
  obtain ⟨X, hX_low, b, hb_lt⟩ := hN c
  have hX_lt_m : X.card < Erdos161.Spec.balancedColoringThreshold N t α := by
    by_contra hge
    push_neg at hge
    have hbal := (hc X hge b).2
    linarith
  have hX_le_m_real : (X.card : ℝ) ≤ (Erdos161.Spec.balancedColoringThreshold N t α : ℝ) := by
    exact_mod_cast le_of_lt hX_lt_m
  exact hX_low.trans hX_le_m_real

end Erdos161.CFS08
