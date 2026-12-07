module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v2),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.PeelOffTkSkIntersections

import Mathlib.Tactic

/-!
# First-Order Derivative Identities for `T_k` and `S_k`

This module formalizes `lem_derivative_Tk` and `lem_derivative_Sk` (`\label{derivative T_k}`,
`\label{derivative S_k}`) from Section 4.2 (`lines 1538–1755`) and Appendix A.2 of Sheng–Wu
(`arXiv:2312.15774v2`). See `PeelOffTkSk.lean` for documented source discrepancies handled cleanly.
-/

public section

open Finset Filter MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-! ### 3b. First-Order Derivative Identities (`lem_derivative_Tk`, `lem_derivative_Sk`) -/

lemma nu0Deriv_spinFun_2M {N S M : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (F : (Fin M → Spin S) → ℝ) {v₁ v₂ : Fin M} (hv₁₂ : v₁ ≠ v₂)
    (hF_swap : ∀ s, F (s ∘ Equiv.swap v₁ v₂) = -F s)
    (G₀ : (Fin M → Config N S) → ℝ)
    (hG₀ : ∀ σ τ : Fin M → Config N S,
      (∀ r : Fin M, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) → G₀ σ = G₀ τ) :
    let eM2 := eM2' M
    nu0Deriv (N := N) (S := S) hN β D h
        (fun σ : Fin M → Config N S ↦ F (fun r ↦ σ r (lastSiteIdx hN)) * G₀ σ) =
      (β ^ 2 / 2) * ∑ a : Fin (2 * M), ∑ b : Fin (2 * M),
        replicaSign M a b *
          nu0Fixed (S := S) β D h
            (fun s ↦ F (s ∘ eM2) * (Spin.toReal (s a) * Spin.toReal (s b))) *
          nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
            (overlapMinus hN a b σ - targetOverlap S β D h a b) * G₀ (σ ∘ eM2)) := by
  dsimp only
  let eM2 := eM2' M; let e4 : Fin M ↪ Fin (4 * M) := Fin.castLEEmb (by omega : M ≤ 4 * M)
  let e24 : Fin (2 * M) ↪ Fin (4 * M) :=
    ⟨fun a ↦ Fin.cast (by omega : 2 * M + 2 * M = 4 * M) (Fin.castAdd (2 * M) a), fun _ _ hab ↦
      Fin.ext (by simpa [Fin.ext_iff] using hab)⟩
  have he_comp : ∀ r : Fin M, e24 (eM2 r) = e4 r := fun r ↦
    Fin.ext ((show (e24 (eM2 r)).1 = (eM2' M r).1 from rfl).trans (eM2'_def M r))
  have hterm : ∀ x y : Fin (4 * M),
      nu0 (N := N) (S := S) hN β D h (fun σ : Fin (4 * M) → Config N S ↦
          lastSpinProd hN x y σ * (overlapMinus hN x y σ - targetOverlap S β D h x y) *
            (F (fun r ↦ (σ ∘ e4) r (lastSiteIdx hN)) * G₀ (σ ∘ e4))) =
        nu0Fixed (S := S) β D h
            (fun s ↦ F (s ∘ e4) * (Spin.toReal (s x) * Spin.toReal (s y))) *
          nu0 (N := N) (S := S) hN β D h (fun σ : Fin (4 * M) → Config N S ↦
            (overlapMinus hN x y σ - targetOverlap S β D h x y) * G₀ (σ ∘ e4)) := fun x y ↦ by
    let Fxy : (Fin (4 * M) → Spin S) → ℝ :=
      fun s ↦ F (s ∘ e4) * (Spin.toReal (s x) * Spin.toReal (s y))
    let Gxy : (Fin (4 * M) → Config N S) → ℝ :=
      fun σ ↦ (overlapMinus hN x y σ - targetOverlap S β D h x y) * G₀ (σ ∘ e4)
    have hfun : (fun σ : Fin (4 * M) → Config N S ↦
        lastSpinProd hN x y σ * (overlapMinus hN x y σ - targetOverlap S β D h x y) *
          (F (fun r ↦ (σ ∘ e4) r (lastSiteIdx hN)) * G₀ (σ ∘ e4))) =
        fun σ ↦ Fxy (fun r ↦ σ r (lastSiteIdx hN)) * Gxy σ := by
      ext σ
      simp only [Fxy, Gxy, lastSpinProd_def, lastSpin_def, lastSiteIdx_def, Function.comp_def]
      ring
    rw [hfun]
    exact nu0_lastSpin_mul_eq (N := N) (S := S) hN β D h Fxy Gxy fun σ τ hinit ↦ by
      dsimp only [Gxy]
      rw [overlapMinus_eq_of_eq_init hN x y hinit,
        hG₀ (σ ∘ e4) (τ ∘ e4) fun r i hi ↦ hinit (e4 r) i hi]
  have hF4_swap : ∀ s : Fin (4 * M) → Spin S,
      F ((s ∘ Equiv.swap (e4 v₁) (e4 v₂)) ∘ e4) = -F (s ∘ e4) := fun s ↦ by
    have hc : (s ∘ Equiv.swap (e4 v₁) (e4 v₂)) ∘ e4 = (s ∘ e4) ∘ Equiv.swap v₁ v₂ := by
      ext r; simp only [Function.comp_apply]
      by_cases h1 : r = v₁; · subst h1; simp
      · by_cases h2 : r = v₂; · subst h2; simp
        · simp [Equiv.swap_apply_of_ne_of_ne (e4.injective.ne h1) (e4.injective.ne h2),
            Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hc, hF_swap]
  rw [nu0Deriv_eq_sum_replicaSign hN β D h _]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  let na := Fin.cast (by omega : 2 * M + 2 * M = 4 * M) (Fin.natAdd (2 * M) a)
  let nb := Fin.cast (by omega : 2 * M + 2 * M = 4 * M) (Fin.natAdd (2 * M) b)
  have hna0 : nu0 (N := N) (S := S) hN β D h (fun σ : Fin (4 * M) → Config N S ↦
      lastSpinProd hN na nb σ * (overlapMinus hN na nb σ - targetOverlap S β D h na nb) *
        (F (fun r ↦ (σ ∘ e4) r (lastSiteIdx hN)) * G₀ (σ ∘ e4))) = 0 := by
    rw [hterm]
    have hna : ∀ z : Fin M, na ≠ e4 z := fun z h0 ↦ by
      have hv := congrArg Fin.val h0
      simp only [na, e4, Fin.val_cast, Fin.val_natAdd, Fin.coe_castLEEmb, Fin.val_castLE] at hv
      omega
    have hnb : ∀ z : Fin M, nb ≠ e4 z := fun z h0 ↦ by
      have hv := congrArg Fin.val h0
      simp only [nb, e4, Fin.val_cast, Fin.val_natAdd, Fin.coe_castLEEmb, Fin.val_castLE] at hv
      omega
    have hcard : ({na, nb} ∩ ({e4 v₁, e4 v₂} : Finset (Fin (4 * M)))).card ≠ 1 := by
      rw [show ({na, nb} ∩ ({e4 v₁, e4 v₂} : Finset (Fin (4 * M)))) = ∅ from
        Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz.1 with rfl | rfl <;> rcases hz.2 with h0 | h0
          exacts [hna _ h0, hna _ h0, hnb _ h0, hnb _ h0], Finset.card_empty]; decide
    rw [(nu0Fixed_antisymm_swap β D h (fun s ↦ F (s ∘ e4)) hF4_swap).1 _ _ hcard, zero_mul]
  change replicaSign M a b * (nu0 hN β D h (fun σ ↦ lastSpinProd hN (e24 a) (e24 b) σ *
      (overlapMinus hN (e24 a) (e24 b) σ - targetOverlap S β D h (e24 a) (e24 b)) *
      (F (fun r ↦ (σ ∘ e4) r (lastSiteIdx hN)) * G₀ (σ ∘ e4))) - _) = _
  rw [hna0, sub_zero, hterm]
  have h1 : nu0Fixed (S := S) β D h
      (fun s ↦ F (s ∘ e4) * (Spin.toReal (s (e24 a)) * Spin.toReal (s (e24 b)))) =
      nu0Fixed (S := S) β D h (fun s ↦ F (s ∘ eM2) * (Spin.toReal (s a) * Spin.toReal (s b))) :=
    nu0Fixed_reindex_eq' β D h e24 _ _ fun s ↦ by
      simp only [Function.comp_apply, show (s ∘ e24) ∘ eM2 = s ∘ e4 from funext fun r ↦ by
        simp [Function.comp_apply, he_comp]]
  have h2 : nu0 (N := N) (S := S) hN β D h (fun σ : Fin (4 * M) → Config N S ↦
      (overlapMinus hN (e24 a) (e24 b) σ - targetOverlap S β D h (e24 a) (e24 b)) *
        G₀ (σ ∘ e4)) =
      nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
        (overlapMinus hN a b σ - targetOverlap S β D h a b) * G₀ (σ ∘ eM2)) := by
    let H : (Fin (2 * M) → Config N S) → ℝ :=
      fun τ ↦ (overlapMinus hN a b τ - targetOverlap S β D h a b) * G₀ (τ ∘ eM2)
    have hcomp : (fun σ : Fin (4 * M) → Config N S ↦
        (overlapMinus hN (e24 a) (e24 b) σ - targetOverlap S β D h (e24 a) (e24 b)) *
          G₀ (σ ∘ e4)) = fun σ ↦ H (σ ∘ e24) := by
      ext σ; dsimp only [H]
      rw [show targetOverlap S β D h (e24 a) (e24 b) = targetOverlap S β D h a b by
        by_cases hab : a = b; · subst hab; simp
        · rw [targetOverlap_of_ne S β D h (e24.injective.ne hab), targetOverlap_of_ne S β D h hab]]
      simp only [overlapMinus_def, overlap_def, lastSpinProd_def, lastSpin_def,
        Function.comp_apply, show (σ ∘ e24) ∘ eM2 = σ ∘ e4 from funext fun r ↦ by
        simp [Function.comp_apply, he_comp]]
    rw [hcomp]; exact nu0_reindex (S := S) hN β D h e24 H
  rw [h1, h2, mul_assoc]

lemma sum_fin_pair_symm_eq {K : ℕ} {u₁ u₂ : Fin K} (hu : u₁ ≠ u₂)
    (T : Fin K → Fin K → ℝ) (hSym : ∀ a b, T a b = T b a)
    (hVan : ∀ a b, ({a, b} ∩ ({u₁, u₂} : Finset (Fin K))).card ≠ 1 → T a b = 0) :
    (∑ a : Fin K, ∑ b : Fin K, T a b) =
      (T u₁ u₁ + T u₂ u₂) + 2 * ∑ k ∈ Finset.univ \ {u₁, u₂}, (T u₁ k + T u₂ k) := by
  classical
  have h12 : T u₁ u₂ = 0 := hVan u₁ u₂ (by rw [Finset.inter_self, Finset.card_pair hu]; decide)
  have h21 : T u₂ u₁ = 0 := hSym u₁ u₂ ▸ h12
  have hinner1 : ∀ a : Fin K, (∑ b : Fin K, T a b) =
      (∑ b ∈ Finset.univ \ {u₁, u₂}, T a b) + (T a u₁ + T a u₂) := fun a ↦ by
    rw [← Finset.sum_sdiff (Finset.subset_univ ({u₁, u₂} : Finset (Fin K))), Finset.sum_pair hu]
  rw [← Finset.sum_sdiff (Finset.subset_univ ({u₁, u₂} : Finset (Fin K))), Finset.sum_pair hu,
    hinner1 u₁, hinner1 u₂, h12, h21, add_zero, zero_add]
  have hout : (∑ a ∈ Finset.univ \ {u₁, u₂}, ∑ b : Fin K, T a b) =
      ∑ a ∈ Finset.univ \ {u₁, u₂}, (T u₁ a + T u₂ a) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hinner1 a, Finset.sum_eq_zero, zero_add, hSym a u₁, hSym a u₂]
    intro b hb; apply hVan a b
    have ha' : a ≠ u₁ ∧ a ≠ u₂ := by simpa using ha
    have hb' : b ≠ u₁ ∧ b ≠ u₂ := by simpa using hb
    rw [show {a, b} ∩ ({u₁, u₂} : Finset (Fin K)) = ∅ from by
      ext z; simp [ha'.1, ha'.2, hb'.1, hb'.2], Finset.card_empty]; decide
  rw [hout, Finset.sum_add_distrib]; ring

lemma sum_compl_eM2_split {M : ℕ} (S_ex : Finset (Fin M)) {v₁ v₂ : Fin M}
    (hv₁ : v₁ ∈ S_ex) (hv₂ : v₂ ∈ S_ex) (hv₁₂ : v₁ ≠ v₂) (f : Fin (2 * M) → ℝ) :
    (∑ k ∈ (Finset.univ : Finset (Fin (2 * M))) \ {eM2' M v₁, eM2' M v₂}, f k) =
      (∑ y ∈ S_ex \ {v₁, v₂}, f (eM2' M y)) + (∑ y ∈ S_ex, f (shiftM' M y)) +
        ∑ y ∈ Finset.univ \ S_ex, (f (eM2' M y) + f (shiftM' M y)) := by
  classical
  let eM2 := eM2' M; let shiftM := shiftM' M
  let A : Finset (Fin (2 * M)) := Finset.univ.image eM2
  let B : Finset (Fin (2 * M)) := Finset.univ.image shiftM
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    rcases Finset.mem_image.mp hk1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hk2 with ⟨y, _, hy⟩
    exact eM2'_ne_shiftM' x y hy.symm
  have huniv : (Finset.univ : Finset (Fin (2 * M))) = A ∪ B := by
    ext k; refine ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ k⟩
    rw [Finset.mem_union]
    rcases lt_or_ge k.1 M with hk | hk
    · exact Or.inl (Finset.mem_image.mpr ⟨⟨k.1, hk⟩, Finset.mem_univ _,
        Fin.ext (by change (eM2' M ⟨k.1, hk⟩).1 = k.1; rw [eM2'_def])⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨⟨k.1 - M, by omega⟩, Finset.mem_univ _,
        Fin.ext (by change (shiftM' M ⟨k.1 - M, _⟩).1 = k.1; rw [shiftM'_def]; simp; omega)⟩)
  have hsubA : ({eM2 v₁, eM2 v₂} : Finset (Fin (2 * M))) ⊆ A := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_image_of_mem eM2 (Finset.mem_univ _)
  have hsdiff : (Finset.univ : Finset (Fin (2 * M))) \ {eM2 v₁, eM2 v₂} =
      (A \ {eM2 v₁, eM2 v₂}) ∪ B := by
    rw [huniv, Finset.union_sdiff_distrib,
      Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_of_subset_right hsubA hdisj.symm)]
  have hA_eq : A \ {eM2 v₁, eM2 v₂} = (Finset.univ \ {v₁, v₂}).image eM2 := by
    ext k; simp only [A, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨⟨y, hy⟩, hne⟩ ↦ ⟨y, fun h ↦ hne ?_, hy⟩,
      fun ⟨y, hy, h0⟩ ↦ ⟨⟨y, h0⟩, fun h ↦ hy ?_⟩⟩
    · subst hy; rcases h with rfl | rfl <;> simp
    · subst h0; rcases h with h | h <;>
        [exact Or.inl (eM2.injective h); exact Or.inr (eM2.injective h)]
  have hdiffS : (Finset.univ \ {v₁, v₂}) \ (S_ex \ {v₁, v₂}) = Finset.univ \ S_ex := by
    ext y; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨hy12, hyS⟩ hy ↦ hyS ⟨hy, hy12⟩,
      fun hyS ↦ ⟨fun h ↦ hyS (by rcases h with rfl | rfl; exacts [hv₁, hv₂]), fun ⟨hy, _⟩ ↦ hyS hy⟩⟩
  rw [hsdiff, Finset.sum_union (Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj), hA_eq,
    Finset.sum_image (fun a _ b _ h ↦ eM2.injective h),
    ← Finset.sum_sdiff (Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)),
    hdiffS, Finset.sum_image (fun a _ b _ h ↦ shiftM'_inj h),
    ← Finset.sum_sdiff (Finset.subset_univ S_ex), Finset.sum_add_distrib]; ring

lemma nu0_shiftM_tk_isOrderNO {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    {v₀ : Fin factors.length} (hv₀ : v₀ ∈ s) (k₀ : Fin n) (z : Fin (n + 2 * factors.length)) :
    let L := factors.length; let M := n + 2 * L
    let e := freshEmb n L; let r₁ := freshR1 n L; let eM2 := eM2' M; let shiftM := shiftM' M
    isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
            (overlapMinus hN (eM2 (e k₀)) (shiftM z) σ -
              overlapMinus hN (eM2 (r₁ v₀)) (shiftM z) σ) *
              ovMinusProd hN β D h factors (s.erase v₀) (σ ∘ eM2)) -
          nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
            basisTk β D h k₀ g σ * evalProd β D h factors (s.erase v₀) g σ)
      else 0) := by
  let L := factors.length; let M := n + 2 * L
  let e := freshEmb n L; let r₁ := freshR1 n L; let eM2 := eM2' M; let shiftM := shiftM' M
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  have hcor := isOrderNO_sub
    (nu0_overlapMinus_sub_q_mul_G0_cor D h hβ0 hβ factors s hv₀
      (a := eM2 (e k₀)) (b := shiftM z) (eM2'_ne_shiftM' _ _))
    (nu0_overlapMinus_sub_q_mul_G0_cor D h hβ0 hβ factors s hv₀
      (a := eM2 (r₁ v₀)) (b := shiftM z) (eM2'_ne_shiftM' _ _))
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hcor
  simp only [hN, ↓reduceDIte]
  let Gm : (Fin (2 * M) → Config N S) → ℝ :=
    fun σ ↦ ovMinusProd hN β D h factors (s.erase v₀) (σ ∘ eM2)
  let Gf : (Fin (2 * M) → Config N S) → ℝ :=
    fun σ ↦ ovProd β D h factors (s.erase v₀) (σ ∘ eM2)
  have hnu0_eq : nu0 (N := N) (S := S) hN β D h (fun σ ↦
        (overlapMinus hN (eM2 (e k₀)) (shiftM z) σ -
          overlapMinus hN (eM2 (r₁ v₀)) (shiftM z) σ) * Gm σ) =
      nu0 hN β D h (fun σ ↦ (overlapMinus hN (eM2 (e k₀)) (shiftM z) σ - q) * Gm σ) -
        nu0 hN β D h (fun σ ↦ (overlapMinus hN (eM2 (r₁ v₀)) (shiftM z) σ - q) * Gm σ) := by
    rw [← nu0_sub]; congr 1; ext σ; ring
  have hnu_eq : nu (N := N) (S := S) β D h
        (fun σ ↦ (overlap (eM2 (e k₀)) (shiftM z) σ - q) * Gf σ) -
      nu β D h (fun σ ↦ (overlap (eM2 (r₁ v₀)) (shiftM z) σ - q) * Gf σ) =
      nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
        basisTk β D h k₀ g σ * evalProd β D h factors (s.erase v₀) g σ) := by
    rw [← nu_sub, show (fun σ ↦ (overlap (eM2 (e k₀)) (shiftM z) σ - q) * Gf σ -
        (overlap (eM2 (r₁ v₀)) (shiftM z) σ - q) * Gf σ) = fun σ ↦
        (overlap (eM2 (e k₀)) (shiftM z) σ - overlap (eM2 (r₁ v₀)) (shiftM z) σ) * Gf σ from
      funext fun _ ↦ by ring, nu_def, nuDisorderReplica_def]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    have hind := ovProd_comp_eM2_indep (N := N) (S := S) β D h factors (s.erase v₀)
      (Finset.notMem_erase v₀ s) z
    have hq := quenchedExpect_overlap_Tk_mul (N := N) (S := S) β D h g
      (eM2'_ne_shiftM' (r₁ v₀) z) (eM2'_ne_shiftM' (e k₀) z) Gf hind.1 hind.2
    let H1 : (Fin M → Config N S) → ℝ :=
      fun τ ↦ basisTk β D h (e k₀) g τ * ovProd β D h factors (s.erase v₀) τ
    have hcomp1 : (fun σ ↦ basisTk β D h (eM2 (e k₀)) g σ * Gf σ) = fun σ ↦ H1 (σ ∘ eM2) := by
      ext σ; simp [H1, basisTk_def, Gf]
    have htk_indep : ∀ v ∈ s.erase v₀, ∀ r ∈ ({freshR1 n L v, freshR2 n L v} : Set (Fin M)),
        ∀ σ τ : Fin M → Config N S, (∀ j ≠ r, σ j = τ j) →
          basisTk β D h (e k₀) g σ = basisTk β D h (e k₀) g τ := fun v _ r hr σ τ hst ↦ by
      simp only [basisTk_def, hst (e k₀) ((fresh_mem_indep hr).1 k₀)]
    let H2 : (Fin n → Config N S) → ℝ :=
      fun τ ↦ basisTk β D h k₀ g τ * evalProd β D h factors (s.erase v₀) g τ
    have hcomp2 : (fun σ : Fin M → Config N S ↦
        basisTk β D h (e k₀) g σ * ∏ v ∈ s.erase v₀, basisEvalGen β D h p q (factors.get v) g
          (σ ∘ e)) = fun σ ↦ H2 (σ ∘ e) := by
      ext σ; dsimp only [H2, p, q]; simp [evalProd_def, basisTk_def]
    dsimp only; rw [hq, hcomp1, quenchedExpect_reindex β D h g eM2 H1]
    dsimp only [H1]; simp_rw [ovProd_def]
    rw [quenchedExpect_extra_prod_basisOverlapFactor β D h p q g factors (s.erase v₀) _ htk_indep,
      hcomp2]; exact quenchedExpect_reindex β D h g e H2
  dsimp only [Gm, Gf, L, M, e, r₁, eM2, shiftM, p, q] at hnu0_eq hnu_eq ⊢
  linear_combination -hnu0_eq - hnu_eq

lemma nu0_basisOverlapFactorMinus_replace {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    {v₀ : Fin factors.length} (hv₀ : v₀ ∈ s) (newIdx : BasisIdx n) :
    let L := factors.length; let M := n + 2 * L
    let e := freshEmb n L; let r₁ := freshR1 n L; let r₂ := freshR2 n L
    let p := fixedPointP S β D h; let q := fixedPointQ S β D h
    isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin M → Config N S ↦
            basisOverlapFactorMinus hN p q e newIdx (r₁ v₀) (r₂ v₀) σ *
              ovMinusProd hN β D h factors (s.erase v₀) σ) -
          nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
            basisEvalGen β D h p q newIdx g σ * evalProd β D h factors (s.erase v₀) g σ)
      else 0) := by
  classical
  let L := factors.length; let M := n + 2 * L
  let e := freshEmb n L; let r₁ := freshR1 n L; let r₂ := freshR2 n L
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  let idx' : Fin L → BasisIdx n := Function.update (fun v ↦ factors.get v) v₀ newIdx
  have hcor := cor_last_spin D h hβ0 hβ s (fun _ ↦ e) idx' r₁ r₂
    (fun v _ ↦ freshR1_ne_freshR2 v v) (fun v _ ↦ freshR1_not_range' v)
    (fun v _ ↦ freshR2_not_range' v)
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hcor
  simp only [hN, ↓reduceDIte]
  have hL : (fun σ : Fin M → Config N S ↦
        ∏ v ∈ s, basisOverlapFactorMinus hN p q e (idx' v) (r₁ v) (r₂ v) σ) =
      fun σ ↦ basisOverlapFactorMinus hN p q e newIdx (r₁ v₀) (r₂ v₀) σ *
        ovMinusProd hN β D h factors (s.erase v₀) σ := by
    ext σ; rw [← Finset.mul_prod_erase s _ hv₀]
    dsimp only [idx']; rw [ovMinusProd_def, Function.update_self]; congr 1
    exact Finset.prod_congr rfl fun v hv ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  have hR : nu (N := N) (S := S) β D h (fun σ : Fin M → Config N S ↦
        ∏ v ∈ s, basisOverlapFactor p q e (idx' v) (r₁ v) (r₂ v) σ) =
      nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
        basisEvalGen β D h p q newIdx g σ * evalProd β D h factors (s.erase v₀) g σ) := by
    rw [nu_def, nuDisorderReplica_def]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    have hsplit : (fun σ : Fin M → Config N S ↦
          ∏ v ∈ s, basisOverlapFactor p q e (idx' v) (r₁ v) (r₂ v) σ) =
        fun σ ↦ basisOverlapFactor p q e newIdx (r₁ v₀) (r₂ v₀) σ *
          ovProd (N := N) (S := S) β D h factors (s.erase v₀) σ := by
      ext σ; rw [← Finset.mul_prod_erase s _ hv₀]
      dsimp only [idx']; rw [ovProd_def, Function.update_self]; congr 1
      exact Finset.prod_congr rfl fun v hv ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
    have hq1 := quenchedExpect_basisEvalGen_mul (N := N) (S := S) β D h p q g e newIdx
      (freshR1_ne_freshR2 v₀ v₀) (freshR1_not_range' v₀) (freshR2_not_range' v₀)
      (ovProd (N := N) (S := S) β D h factors (s.erase v₀))
      (ovProd_indep_fresh (N := N) (S := S) β D h factors (s.erase v₀)
        (Finset.notMem_erase v₀ s) (Set.mem_insert _ _))
      (ovProd_indep_fresh (N := N) (S := S) β D h factors (s.erase v₀)
        (Finset.notMem_erase v₀ s) (Set.mem_insert_of_mem _ rfl))
    have hbg_indep : ∀ v ∈ s.erase v₀, ∀ r ∈ ({r₁ v, r₂ v} : Set (Fin M)),
        ∀ σ τ : Fin M → Config N S, (∀ j ≠ r, σ j = τ j) →
          basisEvalGen β D h p q newIdx g (σ ∘ e) = basisEvalGen β D h p q newIdx g (τ ∘ e) :=
      fun v _ r hr σ τ hst ↦ by
        rw [show σ ∘ e = τ ∘ e from funext fun j ↦ hst (e j) ((fresh_mem_indep hr).1 j)]
    let H : (Fin n → Config N S) → ℝ :=
      fun τ ↦ basisEvalGen β D h p q newIdx g τ * evalProd β D h factors (s.erase v₀) g τ
    have hcomp : (fun σ : Fin M → Config N S ↦ basisEvalGen β D h p q newIdx g (σ ∘ e) *
            ∏ v ∈ s.erase v₀, basisEvalGen β D h p q (factors.get v) g (σ ∘ e)) =
        fun σ ↦ H (σ ∘ e) := funext fun σ ↦ by dsimp only [H, p, q]; rw [evalProd_def]
    dsimp only; rw [hsplit, hq1]; simp_rw [ovProd_def]
    rw [quenchedExpect_extra_prod_basisOverlapFactor β D h p q g factors (s.erase v₀) _ hbg_indep,
      hcomp]; exact quenchedExpect_reindex β D h g e H
  dsimp only [L, M, e, r₁, r₂, p, q] at hL hR ⊢; rw [hL, hR]

lemma nu0Deriv_tkSk_decomp {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    {v₀ : Fin factors.length} (hv₀ : v₀ ∈ s) (k₀ : Fin n)
    (hno_tkl : ∀ v ∈ s.erase v₀, ∀ pair, factors.get v ≠ .tkl pair)
    (F : (Fin (n + 2 * factors.length) → Spin S) → ℝ)
    (S_ex : Finset (Fin (n + 2 * factors.length)))
    (hv₁_mem : freshEmb n factors.length k₀ ∈ S_ex)
    (hv₂_mem : freshR1 n factors.length v₀ ∈ S_ex)
    (hr₂_nmem : ∀ u ∈ s.erase v₀, freshR2 n factors.length u ∉ S_ex)
    (cDiag cEx cG : ℝ)
    (hF_swap : ∀ τ,
      F (τ ∘ Equiv.swap (freshEmb n factors.length k₀) (freshR1 n factors.length v₀)) = -F τ)
    (h11 : nu0Fixed (S := S) β D h (fun τ ↦ F (τ ∘ eM2' (n + 2 * factors.length)) *
      (Spin.toReal (τ (eM2' (n + 2 * factors.length) (freshEmb n factors.length k₀))) *
       Spin.toReal (τ (eM2' (n + 2 * factors.length) (freshEmb n factors.length k₀))))) = cDiag)
    (hex : ∀ z ∈ S_ex \ {freshEmb n factors.length k₀, freshR1 n factors.length v₀},
      nu0Fixed (S := S) β D h (fun τ ↦ F (τ ∘ eM2' (n + 2 * factors.length)) *
        (Spin.toReal (τ (eM2' (n + 2 * factors.length) (freshEmb n factors.length k₀))) *
         Spin.toReal (τ (eM2' (n + 2 * factors.length) z)))) = cEx)
    (hgen : ∀ k : Fin (2 * (n + 2 * factors.length)),
      (∀ z ∈ S_ex, k ≠ eM2' (n + 2 * factors.length) z) →
      nu0Fixed (S := S) β D h (fun τ ↦ F (τ ∘ eM2' (n + 2 * factors.length)) *
        (Spin.toReal (τ (eM2' (n + 2 * factors.length) (freshEmb n factors.length k₀))) *
         Spin.toReal (τ k))) = cG)
    (exVal : ℕ → ℝ)
    (hex_ord : isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        let L := factors.length; let M := n + 2 * L
        let e := freshEmb n L; let r₁ := freshR1 n L; let eM2 := eM2' M
        (∑ z ∈ S_ex \ {e k₀, r₁ v₀}, cEx *
          nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
            (overlapMinus hN (eM2 (e k₀)) (eM2 z) σ -
              overlapMinus hN (eM2 (r₁ v₀)) (eM2 z) σ) *
              ovMinusProd hN β D h factors (s.erase v₀) (σ ∘ eM2))) - exVal N
      else 0)) :
    let L := factors.length; let M := n + 2 * L
    isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        nu0Deriv (N := N) (S := S) hN β D h (fun σ : Fin M → Config N S ↦
            F (fun r ↦ σ r (lastSiteIdx hN)) * ovMinusProd hN β D h factors (s.erase v₀) σ) -
          ((β ^ 2 / 2) * cDiag *
              nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
                basisSl β D h k₀ g σ * evalProd β D h factors (s.erase v₀) g σ) +
            β ^ 2 * exVal N -
            β ^ 2 * (S_ex.card : ℝ) * cG *
              nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
                basisTk β D h k₀ g σ * evalProd β D h factors (s.erase v₀) g σ) +
            β ^ 2 * cG * scaledVarA2 N S β D h *
              ∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀),
                nuDisorderReplica (N := N) (S := S) β D h
                  (evalProd β D h factors ((s.erase v₀).erase u)))
      else 0) := by
  classical
  let L := factors.length; let M := n + 2 * L
  let e := freshEmb n L; let r₁ := freshR1 n L; let r₂ := freshR2 n L
  let eM2 := eM2' M; let shiftM := shiftM' M
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  let v₁ := e k₀; let v₂ := r₁ v₀
  have hv₁₂ : v₁ ≠ v₂ := fun h0 ↦ freshR1_not_range' v₀ ⟨k₀, h0⟩
  let u₁ := eM2 v₁; let u₂ := eM2 v₂
  have hu₁₂ : u₁ ≠ u₂ := eM2.injective.ne hv₁₂
  let F2 : (Fin (2 * M) → Spin S) → ℝ := fun τ ↦ F (τ ∘ eM2)
  have hF2_swap : ∀ τ : Fin (2 * M) → Spin S, F2 (τ ∘ Equiv.swap u₁ u₂) = -F2 τ := fun τ ↦ by
    have hc : (τ ∘ Equiv.swap u₁ u₂) ∘ eM2 = (τ ∘ eM2) ∘ Equiv.swap v₁ v₂ := by
      ext r; simp only [Function.comp_apply]
      by_cases h1 : r = v₁; · subst h1; simp [u₁, u₂]
      · by_cases h2 : r = v₂; · subst h2; simp [u₁, u₂]
        · simp [Equiv.swap_apply_of_ne_of_ne (eM2.injective.ne h1) (eM2.injective.ne h2),
            Equiv.swap_apply_of_ne_of_ne h1 h2, u₁, u₂]
    change F ((τ ∘ Equiv.swap u₁ u₂) ∘ eM2) = -F (τ ∘ eM2); rw [hc, hF_swap]
  have hsym := nu0Fixed_antisymm_swap β D h F2 hF2_swap
  have h22 : nu0Fixed (S := S) β D h (fun τ ↦ F2 τ * (Spin.toReal (τ u₂) * Spin.toReal (τ u₂))) =
      -cDiag :=
    (nu0Fixed_swap_neg' β D h (Equiv.swap u₁ u₂) F2
      (fun τ ↦ Spin.toReal (τ u₂) * Spin.toReal (τ u₂))
      (fun τ ↦ Spin.toReal (τ u₁) * Spin.toReal (τ u₁)) hF2_swap fun τ ↦ by simp).trans
      (by rw [show cDiag = _ from h11.symm])
  have hdiag_ord : isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        (β ^ 2 / 2) * cDiag *
          (nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
              (overlapMinus hN u₁ u₁ σ - overlapMinus hN u₂ u₂ σ) *
                ovMinusProd hN β D h factors (s.erase v₀) (σ ∘ eM2)) -
            nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
              basisSl β D h k₀ g σ * evalProd β D h factors (s.erase v₀) g σ))
      else 0) := by
    have hrep := isOrderNO_const_mul ((β ^ 2 / 2) * cDiag)
      (nu0_basisOverlapFactorMinus_replace D h hβ0 hβ factors s hv₀ (.sk k₀))
    refine (isOrderNO_congr fun N hN ↦ ?_).mp hrep
    simp only [hN, ↓reduceDIte]
    let H : (Fin M → Config N S) → ℝ := fun τ ↦
      basisOverlapFactorMinus hN p q e (.sk k₀) (r₁ v₀) (r₂ v₀) τ *
        ovMinusProd hN β D h factors (s.erase v₀) τ
    have hnu_re : nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
          (overlapMinus hN u₁ u₁ σ - overlapMinus hN u₂ u₂ σ) *
            ovMinusProd hN β D h factors (s.erase v₀) (σ ∘ eM2)) =
        nu0 hN β D h H := by
      rw [show (fun σ : Fin (2 * M) → Config N S ↦
            (overlapMinus hN u₁ u₁ σ - overlapMinus hN u₂ u₂ σ) *
              ovMinusProd hN β D h factors (s.erase v₀) (σ ∘ eM2)) = fun σ ↦ H (σ ∘ eM2) from
        funext fun σ ↦ by
          simp only [H, basisOverlapFactorMinus_sk, overlapMinus_def, overlap_def, lastSpinProd_def,
            lastSpin_def, u₁, u₂, v₁, v₂]; rfl]
      exact nu0_reindex (S := S) hN β D h eM2 H
    dsimp only [L, M, p, q, e, r₁, r₂, H] at hnu_re ⊢; simp only [basisEvalGen_sk]; rw [hnu_re]
  have hsh_ord : isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        ∑ z ∈ S_ex, (-(β ^ 2 * cG)) *
          (nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
              (overlapMinus hN u₁ (shiftM z) σ - overlapMinus hN u₂ (shiftM z) σ) *
                ovMinusProd hN β D h factors (s.erase v₀) (σ ∘ eM2)) -
            nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
              basisTk β D h k₀ g σ * evalProd β D h factors (s.erase v₀) g σ))
      else 0) :=
    (isOrderNO_congr fun N hN ↦ by simp only [hN, ↓reduceDIte]; rfl).mp
      (isOrderNO_sum S_ex fun z _ ↦ isOrderNO_const_mul (-(β ^ 2 * cG))
        (nu0_shiftM_tk_isOrderNO D h hβ0 hβ factors s hv₀ k₀ z))
  have hy_ord : isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        ∑ y ∈ Finset.univ \ S_ex, (β ^ 2 * cG) *
          (nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
              ((overlapMinus hN u₁ (eM2 y) σ - q) - (overlapMinus hN u₂ (eM2 y) σ - q) -
                (overlapMinus hN u₁ (shiftM y) σ - q) +
                (overlapMinus hN u₂ (shiftM y) σ - q)) *
                ovMinusProd hN β D h factors (s.erase v₀) (σ ∘ eM2)) -
            ∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀ ∧ y = r₂ u),
              scaledVarA2 N S β D h *
                nuDisorderReplica (N := N) (S := S) β D h
                  (evalProd β D h factors ((s.erase v₀).erase u)))
      else 0) :=
    (isOrderNO_congr fun N hN ↦ by simp only [hN, ↓reduceDIte]; rfl).mp
      (isOrderNO_sum (Finset.univ \ S_ex) fun (y : Fin M) hy ↦ isOrderNO_const_mul (β ^ 2 * cG)
        (tklDiff_pair_isOrderNO D h hβ0 hβ factors s hv₀ k₀ hno_tkl (y := y)
          (fun h0 ↦ (Finset.mem_sdiff.mp hy).2 (h0 ▸ hv₁_mem))
          (fun h0 ↦ (Finset.mem_sdiff.mp hy).2 (h0 ▸ hv₂_mem))))
  refine (isOrderNO_congr fun N hN ↦ ?_).mp
    (isOrderNO_add (isOrderNO_add hdiag_ord (isOrderNO_const_mul (β ^ 2) hex_ord))
      (isOrderNO_add hsh_ord hy_ord))
  simp only [hN, ↓reduceDIte]
  let Gm : (Fin (2 * M) → Config N S) → ℝ :=
    fun σ ↦ ovMinusProd hN β D h factors (s.erase v₀) (σ ∘ eM2)
  let T : Fin (2 * M) → Fin (2 * M) → ℝ := fun a b ↦
    replicaSign M a b * nu0Fixed (S := S) β D h
      (fun τ ↦ F2 τ * (Spin.toReal (τ a) * Spin.toReal (τ b))) *
      nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
        (overlapMinus hN a b σ - targetOverlap S β D h a b) * Gm σ)
  have hT_sym : ∀ a b, T a b = T b a := fun a b ↦ by
    dsimp only [T]
    have hrs : replicaSign M a b = replicaSign M b a := by
      simp only [replicaSign_def]; congr 1; exact propext (by tauto)
    have hnf : nu0Fixed (S := S) β D h
        (fun τ ↦ F2 τ * (Spin.toReal (τ a) * Spin.toReal (τ b))) =
        nu0Fixed (S := S) β D h (fun τ ↦ F2 τ * (Spin.toReal (τ b) * Spin.toReal (τ a))) := by
      congr 1; ext τ; ring
    have hnu : nu0 hN β D h (fun σ ↦ (overlapMinus hN a b σ - targetOverlap S β D h a b) * Gm σ) =
        nu0 hN β D h (fun σ ↦ (overlapMinus hN b a σ - targetOverlap S β D h b a) * Gm σ) := by
      have hto : targetOverlap S β D h a b = targetOverlap S β D h b a := by
        by_cases hab : a = b; · subst hab; rfl
        · rw [targetOverlap_of_ne S β D h hab, targetOverlap_of_ne S β D h (Ne.symm hab)]
      congr 1; ext σ; rw [overlapMinus_comm, hto]
    rw [hrs, hnf, hnu]
  have hderiv : nu0Deriv (N := N) (S := S) hN β D h (fun σ : Fin M → Config N S ↦
        F (fun r ↦ σ r (lastSiteIdx hN)) * ovMinusProd hN β D h factors (s.erase v₀) σ) =
      (β ^ 2 / 2) * ((T u₁ u₁ + T u₂ u₂) +
        2 * ∑ k ∈ Finset.univ \ {u₁, u₂}, (T u₁ k + T u₂ k)) := by
    have hnu := nu0Deriv_spinFun_2M hN β D h F hv₁₂ hF_swap
      (ovMinusProd hN β D h factors (s.erase v₀)) fun σ τ hinit ↦ by
        rw [ovMinusProd_def, ovMinusProd_def]
        exact Finset.prod_congr rfl fun v _ ↦
          basisOverlapFactorMinus_eq_of_eq_init hN p q e (factors.get v) (r₁ v) (r₂ v) hinit
    rw [hnu, ← sum_fin_pair_symm_eq hu₁₂ T hT_sym fun a b hc ↦ by
      dsimp only [T]; rw [hsym.1 a b hc, mul_zero, zero_mul]]
  have hdiag_eq : T u₁ u₁ + T u₂ u₂ = cDiag * nu0 hN β D h (fun σ : Fin (2 * M) → Config N S ↦
      (overlapMinus hN u₁ u₁ σ - overlapMinus hN u₂ u₂ σ) * Gm σ) := by
    have hs1 : replicaSign M u₁ u₁ = 1 := by
      simp [replicaSign_def, show u₁.1 < M from by dsimp [u₁]; rw [eM2'_def]; exact v₁.isLt]
    have hs2 : replicaSign M u₂ u₂ = 1 := by
      simp [replicaSign_def, show u₂.1 < M from by dsimp [u₂]; rw [eM2'_def]; exact v₂.isLt]
    have hsub : nu0 hN β D h (fun σ : Fin (2 * M) → Config N S ↦
          (overlapMinus hN u₁ u₁ σ - targetOverlap S β D h u₁ u₁) * Gm σ) -
        nu0 hN β D h (fun σ : Fin (2 * M) → Config N S ↦
          (overlapMinus hN u₂ u₂ σ - targetOverlap S β D h u₂ u₂) * Gm σ) =
        nu0 hN β D h (fun σ : Fin (2 * M) → Config N S ↦
          (overlapMinus hN u₁ u₁ σ - overlapMinus hN u₂ u₂ σ) * Gm σ) := by
      rw [targetOverlap_self, targetOverlap_self, ← nu0_sub]; congr 1; ext σ; ring
    dsimp only [T]; rw [hs1, hs2, h11, h22]; linear_combination cDiag * hsub
  have hpair_eval : ∀ k : Fin (2 * M), k ≠ u₁ → k ≠ u₂ →
      T u₁ k + T u₂ k = replicaSign M u₁ k *
        nu0Fixed (S := S) β D h (fun τ ↦ F2 τ * (Spin.toReal (τ u₁) * Spin.toReal (τ k))) *
        nu0 hN β D h (fun σ : Fin (2 * M) → Config N S ↦
          (overlapMinus hN u₁ k σ - overlapMinus hN u₂ k σ) * Gm σ) := fun k hk1 hk2 ↦ by
    have hrs : replicaSign M u₂ k = replicaSign M u₁ k := by
      simp [replicaSign_def, show u₁.1 < M from by dsimp [u₁]; rw [eM2'_def]; exact v₁.isLt,
        show u₂.1 < M from by dsimp [u₂]; rw [eM2'_def]; exact v₂.isLt]
    have hU2 : nu0Fixed (S := S) β D h (fun τ ↦ F2 τ * (Spin.toReal (τ u₂) * Spin.toReal (τ k))) =
        -nu0Fixed (S := S) β D h (fun τ ↦ F2 τ * (Spin.toReal (τ u₁) * Spin.toReal (τ k))) := by
      linarith [hsym.2 k hk1 hk2]
    have hsub : nu0 hN β D h (fun σ : Fin (2 * M) → Config N S ↦
          (overlapMinus hN u₁ k σ - targetOverlap S β D h u₁ k) * Gm σ) -
        nu0 hN β D h (fun σ : Fin (2 * M) → Config N S ↦
          (overlapMinus hN u₂ k σ - targetOverlap S β D h u₂ k) * Gm σ) =
        nu0 hN β D h (fun σ : Fin (2 * M) → Config N S ↦
          (overlapMinus hN u₁ k σ - overlapMinus hN u₂ k σ) * Gm σ) := by
      rw [targetOverlap_of_ne S β D h hk1.symm, targetOverlap_of_ne S β D h hk2.symm, ← nu0_sub]
      congr 1; ext σ; ring
    dsimp only [T]; rw [hrs, hU2]
    linear_combination replicaSign M u₁ k *
      (nu0Fixed (S := S) β D h fun τ ↦ F2 τ * (Spin.toReal (τ u₁) * Spin.toReal (τ k))) * hsub
  have hsplit := sum_compl_eM2_split S_ex hv₁_mem hv₂_mem hv₁₂
    (fun k ↦ if k = u₁ ∨ k = u₂ then 0 else T u₁ k + T u₂ k)
  have hcompl_eq : (∑ k ∈ Finset.univ \ {u₁, u₂}, (T u₁ k + T u₂ k)) =
      ∑ k ∈ Finset.univ \ {u₁, u₂}, if k = u₁ ∨ k = u₂ then 0 else T u₁ k + T u₂ k :=
    Finset.sum_congr rfl fun k hk ↦ by simp [show ¬(k = u₁ ∨ k = u₂) from by simpa using hk]
  have hrs_e : ∀ y : Fin M, replicaSign M u₁ (eM2 y) = 1 := fun y ↦ by
    simp [replicaSign_def, show u₁.1 < M from by dsimp [u₁]; rw [eM2'_def]; exact v₁.isLt,
      show (eM2 y).1 < M from by dsimp [eM2]; rw [eM2'_def]; exact y.isLt]
  have hrs_s : ∀ y : Fin M, replicaSign M u₁ (shiftM y) = -1 := fun y ↦ by
    simp [replicaSign_def, show u₁.1 < M from by dsimp [u₁]; rw [eM2'_def]; exact v₁.isLt,
      show ¬(shiftM y).1 < M from by dsimp [shiftM]; rw [shiftM'_def]; omega]
  have hEx_eq : (∑ y ∈ S_ex \ {v₁, v₂},
        if eM2 y = u₁ ∨ eM2 y = u₂ then 0 else T u₁ (eM2 y) + T u₂ (eM2 y)) =
      ∑ z ∈ S_ex \ {v₁, v₂}, cEx * nu0 hN β D h (fun σ : Fin (2 * M) → Config N S ↦
        (overlapMinus hN u₁ (eM2 z) σ - overlapMinus hN u₂ (eM2 z) σ) * Gm σ) := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz12 : z ≠ v₁ ∧ z ≠ v₂ := by
      have hz' := Finset.mem_sdiff.mp hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
      exact hz'.2
    have hzu1 : eM2 z ≠ u₁ := eM2.injective.ne hz12.1
    have hzu2 : eM2 z ≠ u₂ := eM2.injective.ne hz12.2
    simp only [hzu1, hzu2, or_self, ↓reduceIte]
    rw [hpair_eval _ hzu1 hzu2, hrs_e, one_mul, show nu0Fixed (S := S) β D h
      (fun τ ↦ F2 τ * (Spin.toReal (τ u₁) * Spin.toReal (τ (eM2 z)))) = cEx from hex z hz]
  have hSh_eq : (∑ y ∈ S_ex,
        if shiftM y = u₁ ∨ shiftM y = u₂ then 0 else T u₁ (shiftM y) + T u₂ (shiftM y)) =
      (-cG) * ∑ z ∈ S_ex, nu0 hN β D h (fun σ : Fin (2 * M) → Config N S ↦
        (overlapMinus hN u₁ (shiftM z) σ - overlapMinus hN u₂ (shiftM z) σ) * Gm σ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hzu1 : shiftM z ≠ u₁ := (eM2'_ne_shiftM' v₁ z).symm
    have hzu2 : shiftM z ≠ u₂ := (eM2'_ne_shiftM' v₂ z).symm
    simp only [hzu1, hzu2, or_self, ↓reduceIte]
    rw [hpair_eval _ hzu1 hzu2, hrs_s, hgen (shiftM z) fun w _ ↦ (eM2'_ne_shiftM' w z).symm]
    ring
  have hY_eq : (∑ y ∈ Finset.univ \ S_ex,
        ((if eM2 y = u₁ ∨ eM2 y = u₂ then 0 else T u₁ (eM2 y) + T u₂ (eM2 y)) +
          if shiftM y = u₁ ∨ shiftM y = u₂ then 0 else T u₁ (shiftM y) + T u₂ (shiftM y))) =
      cG * ∑ y ∈ Finset.univ \ S_ex, nu0 hN β D h (fun σ : Fin (2 * M) → Config N S ↦
        ((overlapMinus hN u₁ (eM2 y) σ - q) - (overlapMinus hN u₂ (eM2 y) σ - q) -
          (overlapMinus hN u₁ (shiftM y) σ - q) +
          (overlapMinus hN u₂ (shiftM y) σ - q)) * Gm σ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyS : y ∉ S_ex := (Finset.mem_sdiff.mp hy).2
    have hyu1 : eM2 y ≠ u₁ := eM2.injective.ne fun h0 ↦ hyS (h0 ▸ hv₁_mem)
    have hyu2 : eM2 y ≠ u₂ := eM2.injective.ne fun h0 ↦ hyS (h0 ▸ hv₂_mem)
    have hsu1 : shiftM y ≠ u₁ := (eM2'_ne_shiftM' v₁ y).symm
    have hsu2 : shiftM y ≠ u₂ := (eM2'_ne_shiftM' v₂ y).symm
    have hc1 : nu0Fixed (S := S) β D h
        (fun τ ↦ F2 τ * (Spin.toReal (τ u₁) * Spin.toReal (τ (eM2 y)))) = cG :=
      hgen (eM2 y) fun w hw h0 ↦ hyS (eM2.injective h0 ▸ hw)
    have hc2 : nu0Fixed (S := S) β D h
        (fun τ ↦ F2 τ * (Spin.toReal (τ u₁) * Spin.toReal (τ (shiftM y)))) = cG :=
      hgen (shiftM y) fun w _ ↦ (eM2'_ne_shiftM' w y).symm
    simp only [hyu1, hyu2, hsu1, hsu2, or_self, ↓reduceIte]
    rw [hpair_eval _ hyu1 hyu2, hpair_eval _ hsu1 hsu2, hrs_e, hrs_s, hc1, hc2, one_mul,
      show (fun σ ↦ ((overlapMinus hN u₁ (eM2 y) σ - q) - (overlapMinus hN u₂ (eM2 y) σ - q) -
          (overlapMinus hN u₁ (shiftM y) σ - q) + (overlapMinus hN u₂ (shiftM y) σ - q)) * Gm σ) =
        fun σ ↦ (overlapMinus hN u₁ (eM2 y) σ - overlapMinus hN u₂ (eM2 y) σ) * Gm σ -
          (overlapMinus hN u₁ (shiftM y) σ - overlapMinus hN u₂ (shiftM y) σ) * Gm σ from
        funext fun _ ↦ by ring, nu0_sub]; ring
  have hsum_u : (∑ y ∈ Finset.univ \ S_ex,
        ∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀ ∧ y = r₂ u),
          scaledVarA2 N S β D h *
            nuDisorderReplica (N := N) (S := S) β D h
              (evalProd β D h factors ((s.erase v₀).erase u))) =
      ∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀),
        scaledVarA2 N S β D h *
          nuDisorderReplica (N := N) (S := S) β D h
            (evalProd β D h factors ((s.erase v₀).erase u)) := by
    have heq1 : ∀ y : Fin M,
        (∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀ ∧ y = r₂ u),
          scaledVarA2 N S β D h *
            nuDisorderReplica (N := N) (S := S) β D h
              (evalProd β D h factors ((s.erase v₀).erase u))) =
        ∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀),
          if y = r₂ u then scaledVarA2 N S β D h *
            nuDisorderReplica (N := N) (S := S) β D h
              (evalProd β D h factors ((s.erase v₀).erase u)) else 0 := fun y ↦ by
      rw [← Finset.sum_filter, show ((s.erase v₀).filter fun u ↦ factors.get u = .tk k₀).filter
        (fun u ↦ y = r₂ u) = (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀ ∧ y = r₂ u) by
        ext u; simp only [Finset.mem_filter]; tauto]
    simp_rw [heq1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      hr₂_nmem u (Finset.mem_filter.mp hu).1⟩)]
  have hsh_sum : (∑ z ∈ S_ex, -(β ^ 2 * cG) *
        (nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
            (overlapMinus hN u₁ (shiftM z) σ - overlapMinus hN u₂ (shiftM z) σ) * Gm σ) -
          nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
            basisTk β D h k₀ g σ * evalProd β D h factors (s.erase v₀) g σ))) =
      -(β ^ 2 * cG) *
        ((∑ z ∈ S_ex, nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
            (overlapMinus hN u₁ (shiftM z) σ - overlapMinus hN u₂ (shiftM z) σ) * Gm σ)) -
          (S_ex.card : ℝ) * nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin n → Config N S) ↦
              basisTk β D h k₀ g σ * evalProd β D h factors (s.erase v₀) g σ)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hy_sum : (∑ y ∈ Finset.univ \ S_ex, (β ^ 2 * cG) *
        (nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
            ((overlapMinus hN u₁ (eM2 y) σ - q) - (overlapMinus hN u₂ (eM2 y) σ - q) -
              (overlapMinus hN u₁ (shiftM y) σ - q) +
              (overlapMinus hN u₂ (shiftM y) σ - q)) * Gm σ) -
          ∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀ ∧ y = r₂ u),
            scaledVarA2 N S β D h *
              nuDisorderReplica (N := N) (S := S) β D h
                (evalProd β D h factors ((s.erase v₀).erase u)))) =
      (β ^ 2 * cG) *
        ((∑ y ∈ Finset.univ \ S_ex, nu0 (N := N) (S := S) hN β D h
          (fun σ : Fin (2 * M) → Config N S ↦
            ((overlapMinus hN u₁ (eM2 y) σ - q) - (overlapMinus hN u₂ (eM2 y) σ - q) -
              (overlapMinus hN u₁ (shiftM y) σ - q) +
              (overlapMinus hN u₂ (shiftM y) σ - q)) * Gm σ)) -
          scaledVarA2 N S β D h * ∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀),
            nuDisorderReplica (N := N) (S := S) β D h
              (evalProd β D h factors ((s.erase v₀).erase u))) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_u, ← Finset.mul_sum]
  dsimp only [L, M, e, r₁, r₂, eM2, shiftM, p, q, v₁, v₂, u₁, u₂, Gm] at *
  rw [hderiv, hdiag_eq, hcompl_eq, hsplit, hEx_eq, hSh_eq, hY_eq, hsh_sum, hy_sum]; ring

/-- First-order derivative structure (`\label{derivative T_k}`) for a `T_{k₀}` factor. -/
theorem lem_derivative_Tk {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    {v₀ : Fin factors.length} (hv₀ : v₀ ∈ s) {k₀ : Fin n}
    (hv₀_eq : factors.get v₀ = .tk k₀)
    (hno_tkl : ∀ v ∈ s.erase v₀, ∀ pair, factors.get v ≠ .tkl pair) :
    let p := fixedPointP S β D h
    let q := fixedPointQ S β D h
    isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        nu0Deriv hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
            basisLastSpinFactor hN p q (freshEmb n factors.length) (factors.get v₀)
                (freshR1 n factors.length v₀) (freshR2 n factors.length v₀) σ *
              ∏ v ∈ s.erase v₀,
                basisOverlapFactorMinus hN p q (freshEmb n factors.length) (factors.get v)
                  (freshR1 n factors.length v) (freshR2 n factors.length v) σ) -
          (β ^ 2 * (constF S β D h - 3 * constG S β D h) *
              nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
                ∏ v ∈ s, basisEvalGen β D h p q (factors.get v) g σ) +
            (β ^ 2 / 2) * constH S β D h *
              nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
                basisSl β D h k₀ g σ *
                  ∏ v ∈ s.erase v₀, basisEvalGen β D h p q (factors.get v) g σ) +
            β ^ 2 * constG S β D h * scaledVarA2 N S β D h *
              ∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀),
                nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
                  ∏ v ∈ (s.erase v₀).erase u, basisEvalGen β D h p q (factors.get v) g σ))
      else 0) := by
  let L := factors.length; let M := n + 2 * L
  let e := freshEmb n L; let r₁ := freshR1 n L; let r₂ := freshR2 n L; let eM2 := eM2' M
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  let v₁ := e k₀; let v₂ := r₁ v₀; let v₃ := r₂ v₀
  have hv₁₂ : v₁ ≠ v₂ := fun h0 ↦ freshR1_not_range' v₀ ⟨k₀, h0⟩
  have hv₁₃ : v₁ ≠ v₃ := fun h0 ↦ freshR2_not_range' v₀ ⟨k₀, h0⟩
  have hv₂₃ : v₂ ≠ v₃ := freshR1_ne_freshR2 v₀ v₀
  let S_ex : Finset (Fin M) := {v₁, v₂, v₃}
  have hS_card : S_ex.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hv₁₂, hv₁₃]), Finset.card_pair hv₂₃]
  have hr₂_nmem : ∀ u ∈ s.erase v₀, r₂ u ∉ S_ex := fun u hu hmem ↦ by
    simp only [S_ex, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h0 | h0
    exacts [freshR2_not_range' u ⟨k₀, h0.symm⟩, freshR1_ne_freshR2 v₀ u h0.symm,
      Finset.ne_of_mem_erase hu (freshR2_inj h0)]
  have hF_swap : ∀ τ : Fin M → Spin S, tkSpinF v₁ v₂ v₃ (τ ∘ Equiv.swap v₁ v₂) =
      -tkSpinF v₁ v₂ v₃ τ := fun τ ↦ by
    simp [tkSpinF_def, Equiv.swap_apply_of_ne_of_ne hv₁₃.symm hv₂₃.symm]
  have hev := nu0Fixed_tk_eval (S := S) β D h
    (eM2.injective.ne hv₁₂) (eM2.injective.ne hv₁₃) (eM2.injective.ne hv₂₃)
  have hex : ∀ z ∈ S_ex \ {v₁, v₂}, nu0Fixed (S := S) β D h (fun τ ↦
      tkSpinF v₁ v₂ v₃ (τ ∘ eM2) *
        (Spin.toReal (τ (eM2 v₁)) * Spin.toReal (τ (eM2 z)))) = constF S β D h := by
    intro z hz
    have hz3 : z = v₃ := by
      simp only [S_ex, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rcases hz.1 with rfl | rfl | rfl <;> tauto
    subst hz3; simp_rw [tkSpinF_def]; exact hev.2.2.1
  have hgen : ∀ k : Fin (2 * M), (∀ z ∈ S_ex, k ≠ eM2 z) →
      nu0Fixed (S := S) β D h (fun τ ↦ tkSpinF v₁ v₂ v₃ (τ ∘ eM2) *
        (Spin.toReal (τ (eM2 v₁)) * Spin.toReal (τ k))) = constG S β D h := fun k hk ↦ by
    simp_rw [tkSpinF_def]
    exact (hev.2.2.2.2 k (hk _ (by simp [S_ex])) (hk _ (by simp [S_ex])) (hk _ (by simp [S_ex]))).1
  let exVal : ℕ → ℝ := fun N ↦ constF S β D h *
    nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
      basisEvalGen β D h p q (.tk k₀) g σ * evalProd β D h factors (s.erase v₀) g σ)
  have hS_sdiff : S_ex \ {v₁, v₂} = {v₃} := by
    ext z; simp only [S_ex, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun ⟨hz, h1, h2⟩ ↦ by rcases hz with rfl | rfl | rfl <;> tauto,
      fun h0 ↦ ⟨Or.inr (Or.inr h0), h0 ▸ hv₁₃.symm, h0 ▸ hv₂₃.symm⟩⟩
  have hex_ord : isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        (∑ z ∈ S_ex \ {v₁, v₂}, constF S β D h *
          nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
            (overlapMinus hN (eM2 v₁) (eM2 z) σ - overlapMinus hN (eM2 v₂) (eM2 z) σ) *
              ovMinusProd hN β D h factors (s.erase v₀) (σ ∘ eM2))) - exVal N
      else 0) := by
    have hr := isOrderNO_const_mul (constF S β D h)
      (nu0_basisOverlapFactorMinus_replace D h hβ0 hβ factors s hv₀ (.tk k₀))
    refine (isOrderNO_congr fun N hN ↦ ?_).mp hr
    simp only [hN, ↓reduceDIte, hS_sdiff, Finset.sum_singleton]
    let H : (Fin M → Config N S) → ℝ := fun τ ↦
      basisOverlapFactorMinus hN p q e (.tk k₀) (r₁ v₀) (r₂ v₀) τ *
        ovMinusProd hN β D h factors (s.erase v₀) τ
    have hnu_re : nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
          (overlapMinus hN (eM2 v₁) (eM2 v₃) σ - overlapMinus hN (eM2 v₂) (eM2 v₃) σ) *
            ovMinusProd hN β D h factors (s.erase v₀) (σ ∘ eM2)) =
        nu0 (N := N) (S := S) hN β D h H := by
      rw [show (fun σ : Fin (2 * M) → Config N S ↦
            (overlapMinus hN (eM2 v₁) (eM2 v₃) σ - overlapMinus hN (eM2 v₂) (eM2 v₃) σ) *
              ovMinusProd hN β D h factors (s.erase v₀) (σ ∘ eM2)) = fun σ ↦ H (σ ∘ eM2) from
        funext fun σ ↦ by
          simp only [H, basisOverlapFactorMinus_tk, overlapMinus_def, overlap_def, lastSpinProd_def,
            lastSpin_def, v₁, v₂, v₃]; rfl]
      exact nu0_reindex (S := S) hN β D h eM2 H
    dsimp only [exVal, L, M, e, r₁, r₂, p, q, v₁, v₂, v₃, H] at hnu_re ⊢; rw [hnu_re]; ring
  have hd := nu0Deriv_tkSk_decomp D h hβ0 hβ factors s hv₀ k₀ hno_tkl (tkSpinF v₁ v₂ v₃) S_ex
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    hr₂_nmem (constH S β D h) (constF S β D h) (constG S β D h) hF_swap
    (by simp_rw [tkSpinF_def]; exact hev.1) hex hgen exVal hex_ord
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hd
  simp only [hN, ↓reduceDIte, hS_card, Nat.cast_ofNat]
  have hF_eq : (fun σ : Fin M → Config N S ↦
        tkSpinF v₁ v₂ v₃ (fun r ↦ σ r (lastSiteIdx hN)) *
          ovMinusProd hN β D h factors (s.erase v₀) σ) =
      fun σ ↦ basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
        ∏ v ∈ s.erase v₀, basisOverlapFactorMinus hN p q e (factors.get v) (r₁ v) (r₂ v) σ := by
    ext σ; rw [hv₀_eq, basisLastSpinFactor_tk]
    simp only [tkSpinF_def, ovMinusProd_def, lastSpinProd_def, lastSpin_def, lastSiteIdx_def,
      v₁, v₂, v₃]
    rfl
  have hex_prod : (fun g (σ : Fin n → Config N S) ↦
        basisEvalGen β D h p q (.tk k₀) g σ * evalProd β D h factors (s.erase v₀) g σ) =
      fun g σ ↦ ∏ v ∈ s, basisEvalGen β D h p q (factors.get v) g σ := by
    ext g σ; dsimp only [p, q]; rw [evalProd_def, ← hv₀_eq]
    exact Finset.mul_prod_erase s (fun v ↦ basisEvalGen β D h p q (factors.get v) g σ) hv₀
  have htk_prod : (fun g (σ : Fin n → Config N S) ↦
        basisTk β D h k₀ g σ * evalProd β D h factors (s.erase v₀) g σ) =
      fun g σ ↦ ∏ v ∈ s, basisEvalGen β D h p q (factors.get v) g σ := by
    simpa only [basisEvalGen_tk] using hex_prod
  have hsl_eq : (fun g (σ : Fin n → Config N S) ↦
        basisSl β D h k₀ g σ * evalProd β D h factors (s.erase v₀) g σ) =
      fun g σ ↦ basisSl β D h k₀ g σ *
        ∏ v ∈ s.erase v₀, basisEvalGen β D h p q (factors.get v) g σ :=
    funext fun _ ↦ funext fun _ ↦ congrArg (_ * ·) (evalProd_def β D h factors _ _ _)
  have hsum_eq : (∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀),
      nuDisorderReplica (N := N) (S := S) β D h (evalProd β D h factors ((s.erase v₀).erase u))) =
      ∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀),
        nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
          ∏ v ∈ (s.erase v₀).erase u, basisEvalGen β D h p q (factors.get v) g σ) :=
    Finset.sum_congr rfl fun _ _ ↦
      congrArg (nuDisorderReplica (N := N) (S := S) β D h) (funext fun _ ↦ funext fun _ ↦
        evalProd_def β D h factors _ _ _)
  dsimp only [exVal] at hex_prod ⊢
  rw [hF_eq, hex_prod, htk_prod, hsl_eq, hsum_eq]; dsimp only [L, e, r₁, r₂, p, q]; ring

/-- First-order derivative structure (`\label{derivative S_k}`) for an `S_{k₀}` factor. -/
theorem lem_derivative_Sk {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    {v₀ : Fin factors.length} (hv₀ : v₀ ∈ s) {k₀ : Fin n}
    (hv₀_eq : factors.get v₀ = .sk k₀)
    (hno_tkl : ∀ v ∈ s.erase v₀, ∀ pair, factors.get v ≠ .tkl pair) :
    let p := fixedPointP S β D h
    let q := fixedPointQ S β D h
    isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        nu0Deriv hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
            basisLastSpinFactor hN p q (freshEmb n factors.length) (factors.get v₀)
                (freshR1 n factors.length v₀) (freshR2 n factors.length v₀) σ *
              ∏ v ∈ s.erase v₀,
                basisOverlapFactorMinus hN p q (freshEmb n factors.length) (factors.get v)
                  (freshR1 n factors.length v) (freshR2 n factors.length v) σ) -
          ((β ^ 2 / 2) * constD S β D h *
              nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
                ∏ v ∈ s, basisEvalGen β D h p q (factors.get v) g σ) -
            2 * β ^ 2 * constE S β D h *
              nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
                basisTk β D h k₀ g σ *
                  ∏ v ∈ s.erase v₀, basisEvalGen β D h p q (factors.get v) g σ) +
            β ^ 2 * constE S β D h * scaledVarA2 N S β D h *
              ∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀),
                nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
                  ∏ v ∈ (s.erase v₀).erase u, basisEvalGen β D h p q (factors.get v) g σ))
      else 0) := by
  let L := factors.length; let M := n + 2 * L
  let e := freshEmb n L; let r₁ := freshR1 n L; let r₂ := freshR2 n L; let eM2 := eM2' M
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  let v₁ := e k₀; let v₂ := r₁ v₀
  have hv₁₂ : v₁ ≠ v₂ := fun h0 ↦ freshR1_not_range' v₀ ⟨k₀, h0⟩
  let S_ex : Finset (Fin M) := {v₁, v₂}
  have hS_card : S_ex.card = 2 := Finset.card_pair hv₁₂
  have hr₂_nmem : ∀ u ∈ s.erase v₀, r₂ u ∉ S_ex := fun u _ hmem ↦ by
    simp only [S_ex, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h0
    exacts [freshR2_not_range' u ⟨k₀, h0.symm⟩, freshR1_ne_freshR2 v₀ u h0.symm]
  have hF_swap : ∀ τ : Fin M → Spin S, skSpinF v₁ v₂ (τ ∘ Equiv.swap v₁ v₂) =
      -skSpinF v₁ v₂ τ := fun τ ↦ by simp [skSpinF_def]
  have hev := nu0Fixed_sk_eval (S := S) β D h (eM2.injective.ne hv₁₂)
  have hex : ∀ z ∈ S_ex \ {v₁, v₂}, nu0Fixed (S := S) β D h (fun τ ↦
      skSpinF v₁ v₂ (τ ∘ eM2) *
        (Spin.toReal (τ (eM2 v₁)) * Spin.toReal (τ (eM2 z)))) = 0 := fun z hz ↦ by
    simp [S_ex] at hz
  have hgen : ∀ k : Fin (2 * M), (∀ z ∈ S_ex, k ≠ eM2 z) →
      nu0Fixed (S := S) β D h (fun τ ↦ skSpinF v₁ v₂ (τ ∘ eM2) *
        (Spin.toReal (τ (eM2 v₁)) * Spin.toReal (τ k))) = constE S β D h := fun k hk ↦ by
    simp_rw [skSpinF_def]
    exact (hev.2.2 k (hk _ (by simp [S_ex])) (hk _ (by simp [S_ex]))).1
  have hex_ord : isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        (∑ z ∈ S_ex \ {v₁, v₂}, 0 *
          nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
            (overlapMinus hN (eM2 v₁) (eM2 z) σ - overlapMinus hN (eM2 v₂) (eM2 z) σ) *
              ovMinusProd hN β D h factors (s.erase v₀) (σ ∘ eM2))) - 0
      else 0) :=
    (isOrderNO_congr fun N hN ↦ by simp [hN, S_ex]).mpr (isOrderNO_zero ((s.card : ℝ) + 1))
  have hd := nu0Deriv_tkSk_decomp D h hβ0 hβ factors s hv₀ k₀ hno_tkl (skSpinF v₁ v₂) S_ex
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    hr₂_nmem (constD S β D h) 0 (constE S β D h)
    hF_swap (by simp_rw [skSpinF_def]; exact hev.1) hex hgen (fun _ ↦ 0) hex_ord
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hd
  simp only [hN, ↓reduceDIte, hS_card, Nat.cast_ofNat]
  have hF_eq : (fun σ : Fin M → Config N S ↦
        skSpinF v₁ v₂ (fun r ↦ σ r (lastSiteIdx hN)) *
          ovMinusProd hN β D h factors (s.erase v₀) σ) =
      fun σ ↦ basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
        ∏ v ∈ s.erase v₀, basisOverlapFactorMinus hN p q e (factors.get v) (r₁ v) (r₂ v) σ := by
    ext σ; rw [hv₀_eq, basisLastSpinFactor_sk]
    simp only [skSpinF_def, ovMinusProd_def, lastSpinProd_def, lastSpin_def, lastSiteIdx_def,
      v₁, v₂, sq]
    rfl
  have hsl_prod : (fun g (σ : Fin n → Config N S) ↦
        basisSl β D h k₀ g σ * evalProd β D h factors (s.erase v₀) g σ) =
      fun g σ ↦ ∏ v ∈ s, basisEvalGen β D h p q (factors.get v) g σ := by
    ext g σ; dsimp only [p, q]; rw [evalProd_def]
    rw [← basisEvalGen_sk β D h (fixedPointP S β D h) (fixedPointQ S β D h) k₀ g σ, ← hv₀_eq]
    exact Finset.mul_prod_erase s (fun v ↦ basisEvalGen β D h p q (factors.get v) g σ) hv₀
  have htk_eq : (fun g (σ : Fin n → Config N S) ↦
        basisTk β D h k₀ g σ * evalProd β D h factors (s.erase v₀) g σ) =
      fun g σ ↦ basisTk β D h k₀ g σ *
        ∏ v ∈ s.erase v₀, basisEvalGen β D h p q (factors.get v) g σ :=
    funext fun _ ↦ funext fun _ ↦ congrArg (_ * ·) (evalProd_def β D h factors _ _ _)
  have hsum_eq : (∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀),
      nuDisorderReplica (N := N) (S := S) β D h (evalProd β D h factors ((s.erase v₀).erase u))) =
      ∑ u ∈ (s.erase v₀).filter (fun u ↦ factors.get u = .tk k₀),
        nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
          ∏ v ∈ (s.erase v₀).erase u, basisEvalGen β D h p q (factors.get v) g σ) :=
    Finset.sum_congr rfl fun _ _ ↦
      congrArg (nuDisorderReplica (N := N) (S := S) β D h) (funext fun _ ↦ funext fun _ ↦
        evalProd_def β D h factors _ _ _)
  rw [hF_eq, hsl_prod, htk_eq, hsum_eq]; dsimp only [L, e, r₁, r₂, p, q]; ring


end Papers.arxiv_2312_15774
