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

public import Papers.arxiv_2312_15774.IntersectionSTBase

import Mathlib.Tactic

/-!
# Intersection Decoupling for `(T, S)` Cavity Derivatives

This module formalizes Appendix A.3 (`\label{lem: T terms intersections}` and
`\label{lem: S term intersections}`, lines 2522–2557) of Sheng–Wu (`arXiv:2312.15774v2`),
evaluating annealed replica-intersection expectations
`nu0 ((R^-_{x, y} - targetOverlap x y) * ∏ U^-_v)` for arbitrary `(T, S)` basis products in terms
of `nuST N S β D h a b` and peeled-off variance constants up to `O_N(|t| + 2)`.

## Source correspondence & errata

- Appendix A.3 (`\label{lem: T terms intersections}`, lines 2522–2542;
  `\label{lem: S term intersections}`, lines 2544–2557).
- In `main.tex:2527, 2549`, `(S_a, S)` is a display typo for `(S_a, T)`, and in
  `main.tex:2530, 2536`, `T_b Y_b X` is a display typo for `T_b X Y_b` (with $Y_b \in \{T_b, S_b\}$
  and $X \in \{T, S\}$); this module formalizes the exact identities.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2312_15774

/-! ### 1. Five Intersection Regimes for `nu` -/

private lemma integrable_add' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma integrable_fin2_err_sum (N S m : ℕ) (β D h : ℝ)
    (coeff : Fin m → ℝ) (c01 cT0 cS0 cT1 cS1 a b : Fin m → ℕ) :
    Integrable (fun g ↦ quenchedExpect β D h g (fun σ : Fin 2 → Config N S ↦
      ∑ i : Fin m, coeff i *
        fin2Monom (S := S) β D h (c01 i) (cT0 i) (cS0 i) (cT1 i) (cS1 i) (a i) (b i) g σ))
      (disorderMeasure N) := by
  simp_rw [quenchedExpect_finset_sum, quenchedExpect_const_mul]
  exact integrable_finset_sum_st _ _ fun i _ ↦
    (integrable_fin2Monom N S β D h _ _ _ _ _ _ _).const_mul _

private lemma nu_zero_hit {N S : ℕ} (β D h : ℝ)
    (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length)) {K : ℕ}
    (emb : Fin (0 + 2 * factors.length) ↪ Fin K) (x y : Fin K)
    (hx0 : ∀ u ∈ t, ¬ factorHits factors emb u x)
    (hy0 : ∀ u ∈ t, ¬ factorHits factors emb u y) :
    let cT := countT factors t; let cS := countS factors t
    nu (N := N) (S := S) β D h (fun σ : Fin K → Config N S ↦
        (overlap x y σ - targetOverlap S β D h x y) * ovProd β D h factors t (σ ∘ emb)) =
      if x = y then nuST N S β D h cT (cS + 1) else nuST N S β D h (cT + 1) cS := by
  classical
  dsimp only
  let cT := countT factors t; let cS := countS factors t
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  have hindep : ∀ v ∈ t \ (∅ : Finset (Fin factors.length)),
      ∀ r : Fin K, factorHits factors emb v r →
        ∀ σ τ : Fin K → Config N S, (∀ j ≠ r, σ j = τ j) →
          overlap x y σ - targetOverlap S β D h x y = overlap x y τ - targetOverlap S β D h x y :=
    fun v hv r hr σ τ hst ↦ by
      have hvt := (Finset.mem_sdiff.mp hv).1
      have hrx : r ≠ x := fun h0 ↦ hx0 v hvt (h0 ▸ hr)
      have hry : r ≠ y := fun h0 ↦ hy0 v hvt (h0 ▸ hr)
      simp only [overlap_def, hst x hrx.symm, hst y hry.symm]
  have heq : ∀ g : Disorder N, quenchedExpect β D h g (fun σ : Fin K → Config N S ↦
        (overlap x y σ - targetOverlap S β D h x y) * ovProd β D h factors t (σ ∘ emb)) =
      basisTGen (S := S) β D h q g ^ (if x = y then cT else cT + 1) *
        basisSGen (S := S) β D h p g ^ (if x = y then cS + 1 else cS) := fun g ↦ by
    have hsp := quenchedExpect_prod_st_split (S := S) β D h g factors emb t ∅
      (Finset.empty_subset _) (fun σ ↦ overlap x y σ - targetOverlap S β D h x y) hindep
    simp only [ovProd_def] at hsp ⊢; rw [hsp]
    simp only [Finset.sdiff_empty, Finset.prod_empty, mul_one]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, targetOverlap_self]
      let e1 : Fin 1 ↪ Fin K := ⟨fun _ ↦ x, fun _ _ _ ↦ Subsingleton.elim _ _⟩
      have h1 : (fun σ : Fin K → Config N S ↦ overlap x x σ - p) =
          fun σ ↦ basisSl β D h 0 g (σ ∘ e1) + basisSGen (S := S) β D h p g := funext fun σ ↦ by
        rw [selfOverlap_sub_eq_basis β D h p x g σ]
        simp only [basisSl_def, Function.comp_apply]; dsimp only [e1]; rfl
      rw [h1, quenchedExpect_add, quenchedExpect_const,
        quenchedExpect_reindex β D h g e1 (fun τ ↦ basisSl β D h 0 g τ),
        quenchedExpect_basisSl, zero_add]
      change basisTGen (S := S) β D h q g ^ cT * basisSGen (S := S) β D h p g ^ cS *
        basisSGen (S := S) β D h p g = _
      ring
    · simp only [hxy, ↓reduceIte, targetOverlap_of_ne S β D h hxy]
      let e2 := emb2 hxy
      have h1 : (fun σ : Fin K → Config N S ↦ overlap x y σ - q) =
          fun σ ↦ (basisTkl β D h 0 1 g (σ ∘ e2) + basisTk β D h 0 g (σ ∘ e2) +
            basisTk β D h 1 g (σ ∘ e2)) + basisTGen (S := S) β D h q g := funext fun σ ↦ by
        rw [overlap_sub_eq_basis β D h q x y g σ]
        dsimp only [e2]; simp [basisTkl_def, basisTk_def]
      rw [h1, quenchedExpect_add, quenchedExpect_const,
        quenchedExpect_reindex β D h g e2
          (fun τ ↦ basisTkl β D h 0 1 g τ + basisTk β D h 0 g τ + basisTk β D h 1 g τ),
        quenchedExpect_add, quenchedExpect_add, quenchedExpect_basisTkl β D h (by decide) g,
        quenchedExpect_basisTk, quenchedExpect_basisTk, zero_add, zero_add, zero_add]
      change basisTGen (S := S) β D h q g ^ cT * basisSGen (S := S) β D h p g ^ cS *
        basisTGen (S := S) β D h q g = _
      ring
  rw [nu_def]
  simp_rw [heq]
  by_cases hxy : x = y
  · simp only [hxy, ↓reduceIte]
    rw [nuST_def, nuDisorderReplica_def]
    simp only [quenchedExpect_const]; rfl
  · simp only [hxy, ↓reduceIte]
    rw [nuST_def, nuDisorderReplica_def]
    simp only [quenchedExpect_const]; rfl

private lemma nu_one_hit_diag {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length)) {K : ℕ}
    (emb : Fin (0 + 2 * factors.length) ↪ Fin K) (x : Fin K) {u : Fin factors.length}
    (hu : u ∈ t) (hux : factorHits factors emb u x) :
    let cT := countT factors t; let cS := countS factors t
    isOrderNO ((t.card : ℝ) + 2) (fun N ↦ if 1 ≤ N then
      nu (N := N) (S := S) β D h (fun σ : Fin K → Config N S ↦
          (overlap x x σ - targetOverlap S β D h x x) *
            ovProd β D h factors t (σ ∘ emb)) -
        (nuST N S β D h cT (cS + 1) +
          if factors.get u = .t then scaledCovC1 N S β D h * nuST N S β D h (cT - 1) cS
          else scaledVarB1 N S β D h * nuST N S β D h cT (cS - 1))
    else 0) := by
  classical
  let cT := countT factors t; let cS := countS factors t
  let L := factors.length; let r₁ := freshR1 0 L; let r₂ := freshR2 0 L
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  have hindep : ∀ v ∈ t \ {u}, ∀ r : Fin K, factorHits factors emb v r →
      ∀ {N : ℕ} (σ τ : Fin K → Config N S), (∀ j ≠ r, σ j = τ j) →
        overlap x x σ - targetOverlap S β D h x x = overlap x x τ - targetOverlap S β D h x x :=
    fun v hv r hr _ σ τ hst ↦ by
      have hne : v ≠ u := by simpa using (Finset.mem_sdiff.mp hv).2
      have hrx : r ≠ x := fun h0 ↦ hne (factorHits_eq_of_eq hr (h0 ▸ hux))
      simp only [overlap_def, hst x hrx.symm]
  have hemb_t : ∀ (N : ℕ) (g : Disorder N), factors.get u = .t →
      quenchedExpect β D h g (fun σ : Fin K → Config N S ↦
        (overlap x x σ - p) * basisOverlapFactor p q (freshEmb 0 L) (factors.get u) (r₁ u) (r₂ u)
          (σ ∘ emb)) =
      quenchedExpect β D h g (fun τ : Fin 1 → Config N S ↦
        basisTk β D h 0 g τ * basisSl β D h 0 g τ) +
        basisTGen (S := S) β D h q g * basisSGen (S := S) β D h p g := fun N g hft ↦ by
    rw [hft]; simp only [basisOverlapFactor_t]
    have hux' : x = emb (r₁ u) ∨ x = emb (r₂ u) := by
      rw [factorHits_def, hft] at hux; exact hux
    let y : Fin K := if x = emb (r₁ u) then emb (r₂ u) else emb (r₁ u)
    have hxy : x ≠ y := by
      rcases hux' with h0 | h0
      · dsimp only [y]; simp only [h0, ↓reduceIte]
        exact emb.injective.ne (freshR1_ne_freshR2 u u)
      · have hne : x ≠ emb (r₁ u) := h0 ▸ emb.injective.ne (freshR1_ne_freshR2 u u).symm
        dsimp only [y]; simp only [hne, ↓reduceIte]; rw [h0]
        exact emb.injective.ne (freshR1_ne_freshR2 u u).symm
    have hU : ∀ σ : Fin K → Config N S,
        overlap (r₁ u) (r₂ u) (σ ∘ emb) - q = overlap x y σ - q := fun σ ↦ by
      simp only [overlap_def, Function.comp_apply]
      rcases hux' with h0 | h0
      · dsimp only [y]; simp only [h0, ↓reduceIte]
      · have hne : x ≠ emb (r₁ u) := h0 ▸ emb.injective.ne (freshR1_ne_freshR2 u u).symm
        dsimp only [y]; simp only [hne, ↓reduceIte]; rw [← h0]
        exact congrArg (fun z ↦ z / (N : ℝ) - q) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    simp_rw [hU]
    have hred := quenchedExpect_overlap_sub_q_mul_of_indep_right (S := S) β D h q g hxy
      (fun σ : Fin K → Config N S ↦ overlap x x σ - p) fun σ τ hst ↦ by
        simp only [overlap_def, hst x hxy]
    rw [show (fun σ : Fin K → Config N S ↦ (overlap x x σ - p) * (overlap x y σ - q)) =
        fun σ ↦ (overlap x y σ - q) * (overlap x x σ - p) from funext fun _ ↦ mul_comm _ _,
      hred]
    let e1 : Fin 1 ↪ Fin K := ⟨fun _ ↦ x, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    have h1 : (fun σ : Fin K → Config N S ↦
          (basisTk β D h x g σ + basisTGen (S := S) β D h q g) * (overlap x x σ - p)) =
        fun σ ↦ (basisTk β D h 0 g (σ ∘ e1) + basisTGen (S := S) β D h q g) *
          (basisSl β D h 0 g (σ ∘ e1) + basisSGen (S := S) β D h p g) := funext fun σ ↦ by
      rw [selfOverlap_sub_eq_basis β D h p x g σ]
      simp only [basisTk_def, basisSl_def, Function.comp_apply]; dsimp only [e1]; rfl
    rw [h1, quenchedExpect_reindex β D h g e1 (fun τ ↦
      (basisTk β D h 0 g τ + basisTGen (S := S) β D h q g) *
        (basisSl β D h 0 g τ + basisSGen (S := S) β D h p g))]
    have hexp : (fun τ : Fin 1 → Config N S ↦
          (basisTk β D h 0 g τ + basisTGen (S := S) β D h q g) *
            (basisSl β D h 0 g τ + basisSGen (S := S) β D h p g)) =
        fun τ ↦ basisTk β D h 0 g τ * basisSl β D h 0 g τ +
          basisSGen (S := S) β D h p g * basisTk β D h 0 g τ +
          basisTGen (S := S) β D h q g * basisSl β D h 0 g τ +
          basisTGen (S := S) β D h q g * basisSGen (S := S) β D h p g := funext fun _ ↦ by ring
    rw [hexp, quenchedExpect_add, quenchedExpect_add, quenchedExpect_add,
      quenchedExpect_const_mul, quenchedExpect_const_mul, quenchedExpect_const,
      quenchedExpect_basisTk, quenchedExpect_basisSl, mul_zero, mul_zero, add_zero, add_zero]
  have hemb_s : ∀ (N : ℕ) (g : Disorder N), factors.get u = .s →
      quenchedExpect β D h g (fun σ : Fin K → Config N S ↦
        (overlap x x σ - p) * basisOverlapFactor p q (freshEmb 0 L) (factors.get u) (r₁ u) (r₂ u)
          (σ ∘ emb)) =
      quenchedExpect β D h g (fun τ : Fin 1 → Config N S ↦ basisSl β D h 0 g τ ^ 2) +
        basisSGen (S := S) β D h p g ^ 2 := fun N g hfs ↦ by
    rw [hfs]; simp only [basisOverlapFactor_s]
    have hux' : x = emb (r₁ u) := by rw [factorHits_def, hfs] at hux; exact hux
    let e1 : Fin 1 ↪ Fin K := ⟨fun _ ↦ x, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    have h1 : (fun σ : Fin K → Config N S ↦
          (overlap x x σ - p) * (overlap (r₁ u) (r₁ u) (σ ∘ emb) - p)) =
        fun σ ↦ (basisSl β D h 0 g (σ ∘ e1) + basisSGen (S := S) β D h p g) ^ 2 :=
      funext fun σ ↦ by
        have ho : overlap (r₁ u) (r₁ u) (σ ∘ emb) = overlap x x σ := by
          simp only [overlap_def, Function.comp_apply]; rw [← hux']
        rw [ho, selfOverlap_sub_eq_basis β D h p x g σ, sq]
        simp only [basisSl_def, Function.comp_apply]; dsimp only [e1]; rfl
    rw [h1, quenchedExpect_reindex β D h g e1
      (fun τ ↦ (basisSl β D h 0 g τ + basisSGen (S := S) β D h p g) ^ 2)]
    have hexp : (fun τ : Fin 1 → Config N S ↦
          (basisSl β D h 0 g τ + basisSGen (S := S) β D h p g) ^ 2) =
        fun τ ↦ basisSl β D h 0 g τ ^ 2 +
          (2 * basisSGen (S := S) β D h p g) * basisSl β D h 0 g τ +
          basisSGen (S := S) β D h p g ^ 2 := funext fun _ ↦ by ring
    rw [hexp, quenchedExpect_add, quenchedExpect_add, quenchedExpect_const_mul,
      quenchedExpect_const, quenchedExpect_basisSl, mul_zero, add_zero]
  rcases basisIdx0_eq_t_or_s (factors.get u) with hft | hfs
  · have hc := countT_erase_of_t hu hft
    have hpeel := peel_tkSk_fin1_st (S := S) D h hβ0 hβ 1 1 (cT - 1) cS
    have hdeg : ((1 + 1 + (cT - 1) + cS : ℕ) + 1 : ℝ) = (t.card : ℝ) + 2 := by
      have hcT_pos : 1 ≤ cT := by
        dsimp only [cT]; rw [countT_def]
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hft⟩⟩
      have := countT_add_countS factors t
      exact_mod_cast (by omega : 1 + 1 + (cT - 1) + cS + 1 = t.card + 2)
    rw [hdeg] at hpeel
    refine (isOrderNO_congr fun N hN ↦ ?_).mp hpeel
    rw [show ((1 : ℕ) : ℤ) = 1 from rfl,
      (bivarGaussianMoment_one_div_sigma1 D h hβ0 hβ N hN).2.2]
    simp only [hN, ↓reduceIte, hft, pow_one]
    have hnu : nu (N := N) (S := S) β D h (fun σ : Fin K → Config N S ↦
          (overlap x x σ - targetOverlap S β D h x x) * ovProd β D h factors t (σ ∘ emb)) =
        nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 1 → Config N S) ↦
          basisTk β D h 0 g σ * basisSl β D h 0 g σ *
            basisTGen (S := S) β D h q g ^ (cT - 1) * basisSGen (S := S) β D h p g ^ cS) +
        nuST N S β D h cT (cS + 1) := by
      rw [nu_def, nuST_eq_nuDisorderReplica_const (n := 1), nuDisorderReplica_def,
        nuDisorderReplica_def, ← integral_add
          (by simpa [p, q] using integrable_fin1Monom N S β D h 1 1 (cT - 1) cS)
          (by simpa [p, q] using integrable_fin1Monom N S β D h 0 0 cT (cS + 1))]
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      have hsp := quenchedExpect_prod_st_split (S := S) β D h g factors emb t {u}
        (Finset.singleton_subset_iff.mpr hu) (fun σ ↦ overlap x x σ - targetOverlap S β D h x x)
        fun v hv r hr σ τ hst ↦ hindep v (by simpa using hv) r hr σ τ hst
      simp only [ovProd_def] at *; rw [hsp]
      simp only [Finset.prod_singleton, Finset.sdiff_singleton_eq_erase, hc.1, hc.2,
        targetOverlap_self]
      rw [hemb_t N g hft]
      have hcT_pos : 1 ≤ cT := by
        dsimp only [cT]; rw [countT_def]
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hft⟩⟩
      have hpow : basisTGen (S := S) β D h q g ^ (cT - 1) * basisSGen (S := S) β D h p g ^ cS *
          (basisTGen (S := S) β D h q g * basisSGen (S := S) β D h p g) =
          basisTGen (S := S) β D h q g ^ cT * basisSGen (S := S) β D h p g ^ (cS + 1) := by
        calc
          _ = (basisTGen (S := S) β D h q g ^ (cT - 1) * basisTGen (S := S) β D h q g) *
                (basisSGen (S := S) β D h p g ^ cS * basisSGen (S := S) β D h p g) := by ring
          _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hcT_pos, ← pow_succ]
      rw [mul_add, quenchedExpect_const]
      exact congrArg₂ (· + ·)
        (by rw [← quenchedExpect_const_mul]; congr 1; ext τ; ring) hpow
    rw [hnu]; ring
  · have hc := countS_erase_of_s hu hfs
    have hpeel := peel_tkSk_fin1_st (S := S) D h hβ0 hβ 0 2 cT (cS - 1)
    have hdeg : ((0 + 2 + cT + (cS - 1) : ℕ) + 1 : ℝ) = (t.card : ℝ) + 2 := by
      have hcS_pos : 1 ≤ cS := by
        dsimp only [cS]; rw [countS_def]
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hfs⟩⟩
      have := countT_add_countS factors t
      exact_mod_cast (by omega : 0 + 2 + cT + (cS - 1) + 1 = t.card + 2)
    rw [hdeg] at hpeel
    refine (isOrderNO_congr fun N hN ↦ ?_).mp hpeel
    rw [show ((0 : ℕ) : ℤ) = 0 from rfl, show ((2 : ℕ) : ℤ) = 2 from rfl,
      (bivarGaussianMoment_one_div_sigma1 D h hβ0 hβ N hN).2.1]
    simp only [hN, ↓reduceIte, hfs, show (BasisIdx.s : BasisIdx 0) ≠ .t from by simp,
      pow_zero, one_mul]
    have hnu : nu (N := N) (S := S) β D h (fun σ : Fin K → Config N S ↦
          (overlap x x σ - targetOverlap S β D h x x) * ovProd β D h factors t (σ ∘ emb)) =
        nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 1 → Config N S) ↦
          basisSl β D h 0 g σ ^ 2 *
            basisTGen (S := S) β D h q g ^ cT * basisSGen (S := S) β D h p g ^ (cS - 1)) +
        nuST N S β D h cT (cS + 1) := by
      rw [nu_def, nuST_eq_nuDisorderReplica_const (n := 1), nuDisorderReplica_def,
        nuDisorderReplica_def, ← integral_add
          (by simpa [p, q] using integrable_fin1Monom N S β D h 0 2 cT (cS - 1))
          (by simpa [p, q] using integrable_fin1Monom N S β D h 0 0 cT (cS + 1))]
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      have hsp := quenchedExpect_prod_st_split (S := S) β D h g factors emb t {u}
        (Finset.singleton_subset_iff.mpr hu) (fun σ ↦ overlap x x σ - targetOverlap S β D h x x)
        fun v hv r hr σ τ hst ↦ hindep v (by simpa using hv) r hr σ τ hst
      simp only [ovProd_def] at *; rw [hsp]
      simp only [Finset.prod_singleton, Finset.sdiff_singleton_eq_erase, hc.1, hc.2,
        targetOverlap_self]
      rw [hemb_s N g hfs]
      have hcS_pos : 1 ≤ cS := by
        dsimp only [cS]; rw [countS_def]
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hfs⟩⟩
      have hpow : basisTGen (S := S) β D h q g ^ cT * basisSGen (S := S) β D h p g ^ (cS - 1) *
          basisSGen (S := S) β D h p g ^ 2 =
          basisTGen (S := S) β D h q g ^ cT * basisSGen (S := S) β D h p g ^ (cS + 1) := by
        calc
          _ = basisTGen (S := S) β D h q g ^ cT *
                (basisSGen (S := S) β D h p g ^ (cS - 1) * basisSGen (S := S) β D h p g ^ 2) := by
              ring
          _ = _ := by rw [← pow_add, show cS - 1 + 2 = cS + 1 by omega]
      rw [mul_add, quenchedExpect_const]
      exact congrArg₂ (· + ·)
        (by rw [← quenchedExpect_const_mul]; congr 1; ext τ; ring) hpow
    rw [hnu]; ring

private lemma nu_one_hit_same_offdiag {S : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length)) {K : ℕ}
    (emb : Fin (0 + 2 * factors.length) ↪ Fin K) {x y : Fin K} (hxy : x ≠ y)
    {u : Fin factors.length} (hu : u ∈ t)
    (hux : factorHits factors emb u x) (huy : factorHits factors emb u y) :
    let cT := countT factors t; let cS := countS factors t
    isOrderNO ((t.card : ℝ) + 2) (fun N ↦ if 1 ≤ N then
      nu (N := N) (S := S) β D h (fun σ : Fin K → Config N S ↦
          (overlap x y σ - targetOverlap S β D h x y) * ovProd β D h factors t (σ ∘ emb)) -
        (nuST N S β D h (cT + 1) cS +
          (scaledVarA2 N S β D h + 2 * scaledVarA1 N S β D h) * nuST N S β D h (cT - 1) cS)
    else 0) := by
  classical
  let cT := countT factors t; let cS := countS factors t
  let L := factors.length; let r₁ := freshR1 0 L; let r₂ := freshR2 0 L
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  have hft : factors.get u = .t := by
    rcases basisIdx0_eq_t_or_s (factors.get u) with ht | hs
    · exact ht
    · exfalso; rw [factorHits_def, hs] at hux huy; exact hxy (hux.trans huy.symm)
  have hc := countT_erase_of_t hu hft
  have hcT_pos : 1 ≤ cT := by
    dsimp only [cT]; rw [countT_def]
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hft⟩⟩
  have hcard : countT factors t + countS factors t = t.card := countT_add_countS factors t
  have hindep : ∀ v ∈ t \ {u}, ∀ r : Fin K, factorHits factors emb v r →
      ∀ {N : ℕ} (σ τ : Fin K → Config N S), (∀ j ≠ r, σ j = τ j) →
        overlap x y σ - targetOverlap S β D h x y = overlap x y τ - targetOverlap S β D h x y :=
    fun v hv r hr _ σ τ hst ↦ by
      have hne : v ≠ u := by simpa using (Finset.mem_sdiff.mp hv).2
      have hrx : r ≠ x := fun h0 ↦ hne (factorHits_eq_of_eq hr (h0 ▸ hux))
      have hry : r ≠ y := fun h0 ↦ hne (factorHits_eq_of_eq hr (h0 ▸ huy))
      simp only [overlap_def, hst x hrx.symm, hst y hry.symm]
  have hpair : ∀ {N : ℕ} (σ : Fin K → Config N S),
      overlap (r₁ u) (r₂ u) (σ ∘ emb) = overlap x y σ := fun {N} σ ↦ by
    have hux' : x = emb (r₁ u) ∨ x = emb (r₂ u) := by
      rw [factorHits_def, hft] at hux; exact hux
    have huy' : y = emb (r₁ u) ∨ y = emb (r₂ u) := by
      rw [factorHits_def, hft] at huy; exact huy
    simp only [overlap_def, Function.comp_apply]
    rcases hux' with h0 | h0 <;> rcases huy' with h1 | h1
    · exact False.elim (hxy (h0.trans h1.symm))
    · rw [← h0, ← h1]
    · rw [← h0, ← h1]; exact congrArg (· / (N : ℝ)) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    · exact False.elim (hxy (h0.trans h1.symm))
  let c01 : Fin 6 → ℕ := ![1, 1, 1, 0, 0, 0]
  let cT0 : Fin 6 → ℕ := ![1, 0, 0, 1, 1, 0]
  let cT1 : Fin 6 → ℕ := ![0, 1, 0, 1, 0, 1]
  let a : Fin 6 → ℕ := ![cT - 1, cT - 1, cT, cT - 1, cT, cT]
  let b : Fin 6 → ℕ := ![cS, cS, cS, cS, cS, cS]
  let coeff : Fin 6 → ℝ := ![2, 2, 2, 2, 2, 2]
  have hdeg3 : (t.card : ℝ) + 2 ≤ ((cT - 1 : ℕ) : ℝ) + cS + 3 := by
    exact_mod_cast (by omega : t.card + 2 ≤ cT - 1 + cS + 3)
  have h01 := isOrderNO_fin2_tkl2 D h hβ0 hβ (cT - 1) cS hdeg3
  have ht0 := isOrderNO_fin2_deg2_t0sq D h hβ0 hβ (cT - 1) cS hdeg3
  have ht1 := isOrderNO_fin2_deg2_t1sq D h hβ0 hβ (cT - 1) cS hdeg3
  have herr := isOrderNO_fin2_err_sum D h hβ0 hβ ((t.card : ℝ) + 2) coeff
    c01 cT0 0 cT1 0 a b fun i ↦ by
      dsimp only [c01, cT0, cT1, a, b]
      fin_cases i
      · exact Or.inl ⟨rfl, by dsimp; norm_cast; omega⟩
      · exact Or.inl ⟨rfl, by dsimp; norm_cast; omega⟩
      · exact Or.inl ⟨rfl, by dsimp; norm_cast; omega⟩
      · exact Or.inr ⟨rfl, Or.inl (by decide), by dsimp; norm_cast; omega⟩
      · exact Or.inr ⟨rfl, Or.inl (by decide), by dsimp; norm_cast; omega⟩
      · exact Or.inr ⟨rfl, Or.inr (by decide), by dsimp; norm_cast; omega⟩
  simp only [Pi.zero_apply] at herr
  have htot := isOrderNO_add (isOrderNO_add (isOrderNO_add h01 ht0) ht1) herr
  refine (isOrderNO_congr fun N hN ↦ ?_).mp htot
  simp only [hN, ↓reduceIte]
  have hnu : nu (N := N) (S := S) β D h (fun σ : Fin K → Config N S ↦
        (overlap x y σ - targetOverlap S β D h x y) * ovProd β D h factors t (σ ∘ emb)) =
      nuST N S β D h (cT + 1) cS +
        nuDisorderReplica (N := N) (S := S) β D h (fin2Monom (S := S) β D h 2 0 0 0 0 (cT - 1) cS) +
        nuDisorderReplica (N := N) (S := S) β D h (fin2Monom (S := S) β D h 0 2 0 0 0 (cT - 1) cS) +
        nuDisorderReplica (N := N) (S := S) β D h (fin2Monom (S := S) β D h 0 0 0 2 0 (cT - 1) cS) +
        nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 2 → Config N S) ↦
          ∑ i : Fin 6, coeff i *
            fin2Monom (S := S) β D h (c01 i) (cT0 i) 0 (cT1 i) 0 (a i) (b i) g σ) := by
    rw [nu_def, nuST_eq_nuDisorderReplica_const (n := 2),
      show nuDisorderReplica (N := N) (S := S) β D h (fun g (_ : Fin 2 → Config N S) ↦
          basisTGen (S := S) β D h q g ^ (cT + 1) * basisSGen (S := S) β D h p g ^ cS) =
        nuDisorderReplica (N := N) (S := S) β D h
          (fin2Monom (S := S) β D h 0 0 0 0 0 (cT + 1) cS) from
        congrArg (nuDisorderReplica (N := N) (S := S) β D h) (funext fun g ↦ funext fun σ ↦ by
          dsimp only [p, q]; simp [fin2Monom_def])]
    simp only [nuDisorderReplica_def]
    have hi0 := integrable_fin2Monom N S β D h 0 0 0 0 0 (cT + 1) cS
    have hi1 := integrable_fin2Monom N S β D h 2 0 0 0 0 (cT - 1) cS
    have hi2 := integrable_fin2Monom N S β D h 0 2 0 0 0 (cT - 1) cS
    have hi3 := integrable_fin2Monom N S β D h 0 0 0 2 0 (cT - 1) cS
    have hi4 := integrable_fin2_err_sum N S 6 β D h coeff c01 cT0 0 cT1 0 a b
    simp only [Pi.zero_apply] at hi4
    rw [← integral_add hi0 hi1, ← integral_add (integrable_add' hi0 hi1) hi2,
      ← integral_add (integrable_add' (integrable_add' hi0 hi1) hi2) hi3,
      ← integral_add (integrable_add' (integrable_add' (integrable_add' hi0 hi1) hi2) hi3) hi4]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    dsimp only
    have hsp := quenchedExpect_prod_st_split (S := S) β D h g factors emb t {u}
      (Finset.singleton_subset_iff.mpr hu) (fun σ ↦ overlap x y σ - targetOverlap S β D h x y)
      fun v hv r hr σ τ hst ↦ hindep v (by simpa using hv) r hr σ τ hst
    simp only [ovProd_def] at *; rw [hsp]
    simp only [Finset.prod_singleton, Finset.sdiff_singleton_eq_erase, hc.1, hc.2,
      targetOverlap_of_ne S β D h hxy, hft, basisOverlapFactor_t]
    have hpair' : ∀ σ : Fin K → Config N S, overlap (freshR1 0 factors.length u)
        (freshR2 0 factors.length u) (σ ∘ emb) = overlap x y σ := fun σ ↦ hpair σ
    simp_rw [hpair']
    let e2 := emb2 hxy
    have h1 : (fun σ : Fin K → Config N S ↦ (overlap x y σ - q) * (overlap x y σ - q)) =
        fun σ ↦ (basisTkl β D h 0 1 g (σ ∘ e2) + basisTk β D h 0 g (σ ∘ e2) +
          basisTk β D h 1 g (σ ∘ e2) + basisTGen (S := S) β D h q g) ^ 2 := funext fun σ ↦ by
      rw [overlap_sub_eq_basis β D h q x y g σ]
      dsimp only [e2]; simp [basisTkl_def, basisTk_def, sq]
    dsimp only [q] at h1
    rw [h1, quenchedExpect_reindex β D h g e2 (fun τ ↦
        (basisTkl β D h 0 1 g τ + basisTk β D h 0 g τ + basisTk β D h 1 g τ +
          basisTGen (S := S) β D h q g) ^ 2),
      ← quenchedExpect_const_mul, ← quenchedExpect_add, ← quenchedExpect_add,
      ← quenchedExpect_add, ← quenchedExpect_add]
    refine congrArg (quenchedExpect β D h g) (funext fun τ ↦ ?_)
    have hpow : basisTGen (S := S) β D h q g ^ cT =
        basisTGen (S := S) β D h q g ^ (cT - 1) * basisTGen (S := S) β D h q g := by
      conv_lhs => rw [show cT = (cT - 1) + 1 from by omega, pow_succ]
    have hpow1 : basisTGen (S := S) β D h q g ^ (cT + 1) =
        basisTGen (S := S) β D h q g ^ (cT - 1) * basisTGen (S := S) β D h q g ^ 2 := by
      conv_lhs => rw [show cT + 1 = (cT - 1) + 2 from by omega, pow_add]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, fin2Monom_def, coeff, c01, cT0, cT1, a, b,
      Matrix.cons_val_zero, Matrix.cons_val_succ, pow_zero, pow_one, one_mul, mul_one]
    dsimp only [cT, cS, p, q] at hpow hpow1 ⊢; simp_rw [hpow, hpow1]
    ring
  rw [hnu]; ring

private lemma nu_one_hit_offdiag {S : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length)) {K : ℕ}
    (emb : Fin (0 + 2 * factors.length) ↪ Fin K) {z₁ z₂ : Fin K} (hz : z₁ ≠ z₂)
    {u : Fin factors.length} (hu : u ∈ t)
    (huz1 : factorHits factors emb u z₁) (huz2 : ¬ factorHits factors emb u z₂)
    (hrest1 : ∀ v ∈ t, v ≠ u → ¬ factorHits factors emb v z₁)
    (hrest2 : ∀ v ∈ t, v ≠ u → ¬ factorHits factors emb v z₂) :
    let cT := countT factors t; let cS := countS factors t
    isOrderNO ((t.card : ℝ) + 2) (fun N ↦ if 1 ≤ N then
      nu (N := N) (S := S) β D h (fun σ : Fin K → Config N S ↦
          (overlap z₁ z₂ σ - fixedPointQ S β D h) * ovProd β D h factors t (σ ∘ emb)) -
        (nuST N S β D h (cT + 1) cS +
          (if factors.get u = .t then scaledVarA1 N S β D h * nuST N S β D h (cT - 1) cS
           else scaledCovC1 N S β D h * nuST N S β D h cT (cS - 1)))
    else 0) := by
  classical
  let cT := countT factors t; let cS := countS factors t
  let L := factors.length; let r₁ := freshR1 0 L; let r₂ := freshR2 0 L
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  have hcard := countT_add_countS factors t
  have hindep : ∀ v ∈ t \ {u}, ∀ r : Fin K, factorHits factors emb v r →
      ∀ {N : ℕ} (σ τ : Fin K → Config N S), (∀ j ≠ r, σ j = τ j) →
        overlap z₁ z₂ σ - q = overlap z₁ z₂ τ - q := fun v hv r hr _ σ τ hst ↦ by
    have hvt := (Finset.mem_sdiff.mp hv).1
    have hne : v ≠ u := by simpa using (Finset.mem_sdiff.mp hv).2
    have hr1 : r ≠ z₁ := fun h0 ↦ hrest1 v hvt hne (h0 ▸ hr)
    have hr2 : r ≠ z₂ := fun h0 ↦ hrest2 v hvt hne (h0 ▸ hr)
    simp only [overlap_def, hst z₁ hr1.symm, hst z₂ hr2.symm]
  let e2 := emb2 hz
  have hz_ov : ∀ {N : ℕ} (g : Disorder N) (σ : Fin K → Config N S),
      overlap z₁ z₂ σ - q = basisTkl β D h 0 1 g (σ ∘ e2) + basisTk β D h 0 g (σ ∘ e2) +
        basisTk β D h 1 g (σ ∘ e2) + basisTGen (S := S) β D h q g := fun g σ ↦ by
    rw [overlap_sub_eq_basis β D h q z₁ z₂ g σ]
    dsimp only [e2]; simp [basisTkl_def, basisTk_def]
  rcases basisIdx0_eq_t_or_s (factors.get u) with hft | hfs
  · have hc := countT_erase_of_t hu hft
    have hcT_pos : 1 ≤ cT := by
      dsimp only [cT]; rw [countT_def]
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hft⟩⟩
    let c01 : Fin 5 → ℕ := ![1, 1, 0, 0, 0]
    let cT0 : Fin 5 → ℕ := ![1, 0, 1, 1, 0]
    let cT1 : Fin 5 → ℕ := ![0, 0, 1, 0, 1]
    let a : Fin 5 → ℕ := ![cT - 1, cT, cT - 1, cT, cT]
    let b : Fin 5 → ℕ := ![cS, cS, cS, cS, cS]
    let coeff : Fin 5 → ℝ := ![1, 1, 1, 2, 1]
    have hdeg3 : (t.card : ℝ) + 2 ≤ ((cT - 1 : ℕ) : ℝ) + cS + 3 := by
      exact_mod_cast (by omega : t.card + 2 ≤ cT - 1 + cS + 3)
    have ht0 := isOrderNO_fin2_deg2_t0sq D h hβ0 hβ (cT - 1) cS (H := (t.card : ℝ) + 2) hdeg3
    have herr := isOrderNO_fin2_err_sum D h hβ0 hβ ((t.card : ℝ) + 2) coeff
      c01 cT0 0 cT1 0 a b fun i ↦ by
        dsimp only [c01, cT0, cT1, a, b]
        fin_cases i
        · exact Or.inl ⟨rfl, by dsimp; norm_cast; omega⟩
        · exact Or.inl ⟨rfl, by dsimp; norm_cast; omega⟩
        · exact Or.inr ⟨rfl, Or.inl (by decide), by dsimp; norm_cast; omega⟩
        · exact Or.inr ⟨rfl, Or.inl (by decide), by dsimp; norm_cast; omega⟩
        · exact Or.inr ⟨rfl, Or.inr (by decide), by dsimp; norm_cast; omega⟩
    simp only [Pi.zero_apply] at herr
    refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_add ht0 herr)
    simp only [hN, ↓reduceIte, hft]
    have hemb : ∀ g : Disorder N, quenchedExpect β D h g (fun σ : Fin K → Config N S ↦
          (overlap z₁ z₂ σ - q) * basisOverlapFactor p q (freshEmb 0 L) .t (r₁ u) (r₂ u)
            (σ ∘ emb)) =
        quenchedExpect β D h g (fun τ : Fin 2 → Config N S ↦
          (basisTkl β D h 0 1 g τ + basisTk β D h 0 g τ + basisTk β D h 1 g τ +
            basisTGen (S := S) β D h q g) *
          (basisTk β D h 0 g τ + basisTGen (S := S) β D h q g)) := fun g ↦ by
      simp only [basisOverlapFactor_t]
      have huz' : z₁ = emb (r₁ u) ∨ z₁ = emb (r₂ u) := by
        rw [factorHits_def, hft] at huz1; exact huz1
      let r' : Fin K := if z₁ = emb (r₁ u) then emb (r₂ u) else emb (r₁ u)
      have hr'1 : z₁ ≠ r' := by
        rcases huz' with h0 | h0
        · dsimp only [r']; simp only [h0, ↓reduceIte]
          exact emb.injective.ne (freshR1_ne_freshR2 u u)
        · have hne : z₁ ≠ emb (r₁ u) := h0 ▸ emb.injective.ne (freshR1_ne_freshR2 u u).symm
          dsimp only [r']; simp only [hne, ↓reduceIte]; rw [h0]
          exact emb.injective.ne (freshR1_ne_freshR2 u u).symm
      have hr'2 : z₂ ≠ r' := fun h0 ↦ huz2 (by
        rw [factorHits_def, hft]; dsimp only [r'] at h0; split_ifs at h0
        exacts [Or.inr h0, Or.inl h0])
      have hU : ∀ σ : Fin K → Config N S,
          overlap (r₁ u) (r₂ u) (σ ∘ emb) - q = overlap z₁ r' σ - q := fun σ ↦ by
        simp only [overlap_def, Function.comp_apply]
        rcases huz' with h0 | h0
        · dsimp only [r']; simp only [h0, ↓reduceIte]
        · have hne : z₁ ≠ emb (r₁ u) := h0 ▸ emb.injective.ne (freshR1_ne_freshR2 u u).symm
          dsimp only [r']; simp only [hne, ↓reduceIte]; rw [← h0]
          exact congrArg (fun z ↦ z / (N : ℝ) - q) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
      simp_rw [hU]
      rw [show (fun σ : Fin K → Config N S ↦ (overlap z₁ z₂ σ - q) * (overlap z₁ r' σ - q)) =
          fun σ ↦ (overlap z₁ r' σ - q) * (overlap z₁ z₂ σ - q) from funext fun _ ↦ mul_comm _ _,
        quenchedExpect_overlap_sub_q_mul_of_indep_right (S := S) β D h q g hr'1
          (fun σ ↦ overlap z₁ z₂ σ - q) fun σ τ hst ↦ by
            simp only [overlap_def, hst z₁ hr'1, hst z₂ hr'2]]
      rw [show (fun σ : Fin K → Config N S ↦
            (basisTk β D h z₁ g σ + basisTGen (S := S) β D h q g) * (overlap z₁ z₂ σ - q)) =
          fun σ ↦ ((basisTkl β D h 0 1 g (σ ∘ e2) + basisTk β D h 0 g (σ ∘ e2) +
            basisTk β D h 1 g (σ ∘ e2) + basisTGen (S := S) β D h q g) *
            (basisTk β D h 0 g (σ ∘ e2) + basisTGen (S := S) β D h q g)) from funext fun σ ↦ by
              rw [hz_ov g σ]; dsimp only [e2]; simp [basisTk_def]; ring,
        quenchedExpect_reindex β D h g e2 (fun τ ↦
          (basisTkl β D h 0 1 g τ + basisTk β D h 0 g τ + basisTk β D h 1 g τ +
            basisTGen (S := S) β D h q g) *
          (basisTk β D h 0 g τ + basisTGen (S := S) β D h q g))]
    have hnu : nu (N := N) (S := S) β D h (fun σ : Fin K → Config N S ↦
          (overlap z₁ z₂ σ - q) * ovProd β D h factors t (σ ∘ emb)) =
        nuST N S β D h (cT + 1) cS +
          nuDisorderReplica (N := N) (S := S) β D h
            (fin2Monom (S := S) β D h 0 2 0 0 0 (cT - 1) cS) +
          nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 2 → Config N S) ↦
            ∑ i : Fin 5, coeff i *
              fin2Monom (S := S) β D h (c01 i) (cT0 i) 0 (cT1 i) 0 (a i) (b i) g σ) := by
      rw [nu_def, nuST_eq_nuDisorderReplica_const (n := 2),
        show nuDisorderReplica (N := N) (S := S) β D h (fun g (_ : Fin 2 → Config N S) ↦
            basisTGen (S := S) β D h q g ^ (cT + 1) * basisSGen (S := S) β D h p g ^ cS) =
          nuDisorderReplica (N := N) (S := S) β D h
            (fin2Monom (S := S) β D h 0 0 0 0 0 (cT + 1) cS) from
          congrArg (nuDisorderReplica (N := N) (S := S) β D h) (funext fun g ↦ funext fun σ ↦ by
            dsimp only [p, q]; simp [fin2Monom_def])]
      simp only [nuDisorderReplica_def]
      have hi0 := integrable_fin2Monom N S β D h 0 0 0 0 0 (cT + 1) cS
      have hi1 := integrable_fin2Monom N S β D h 0 2 0 0 0 (cT - 1) cS
      have hi2 := integrable_fin2_err_sum N S 5 β D h coeff c01 cT0 0 cT1 0 a b
      simp only [Pi.zero_apply] at hi2
      rw [← integral_add hi0 hi1, ← integral_add (integrable_add' hi0 hi1) hi2]
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      dsimp only
      have hsp := quenchedExpect_prod_st_split (S := S) β D h g factors emb t {u}
        (Finset.singleton_subset_iff.mpr hu) (fun σ ↦ overlap z₁ z₂ σ - q)
        fun v hv r hr σ τ hst ↦ hindep v (by simpa using hv) r hr σ τ hst
      simp only [ovProd_def] at *; rw [hsp]
      simp only [Finset.prod_singleton, Finset.sdiff_singleton_eq_erase, hc.1, hc.2, hft]
      rw [hemb g, ← quenchedExpect_const_mul, ← quenchedExpect_add, ← quenchedExpect_add]
      refine congrArg (quenchedExpect β D h g) (funext fun τ ↦ ?_)
      have hpow : basisTGen (S := S) β D h q g ^ cT =
          basisTGen (S := S) β D h q g ^ (cT - 1) * basisTGen (S := S) β D h q g := by
        conv_lhs => rw [show cT = (cT - 1) + 1 from by omega, pow_succ]
      have hpow1 : basisTGen (S := S) β D h q g ^ (cT + 1) =
          basisTGen (S := S) β D h q g ^ (cT - 1) * basisTGen (S := S) β D h q g ^ 2 := by
        conv_lhs => rw [show cT + 1 = (cT - 1) + 2 from by omega, pow_add]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, fin2Monom_def, coeff, c01, cT0, cT1, a, b,
        Matrix.cons_val_zero, Matrix.cons_val_succ, pow_zero, pow_one, one_mul, mul_one]
      dsimp only [cT, cS, p, q] at hpow hpow1 ⊢; simp_rw [hpow, hpow1]
      ring
    rw [hnu]; ring
  · have hc := countS_erase_of_s hu hfs
    have hcS_pos : 1 ≤ cS := by
      dsimp only [cS]; rw [countS_def]
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hfs⟩⟩
    let c01 : Fin 6 → ℕ := ![1, 1, 0, 0, 0, 0]
    let cT0 : Fin 6 → ℕ := ![0, 0, 0, 0, 1, 0]
    let cS0 : Fin 6 → ℕ := ![1, 0, 1, 1, 0, 0]
    let cT1 : Fin 6 → ℕ := ![0, 0, 1, 0, 0, 1]
    let a : Fin 6 → ℕ := ![cT, cT, cT, cT + 1, cT, cT]
    let b : Fin 6 → ℕ := ![cS - 1, cS, cS - 1, cS - 1, cS, cS]
    let coeff : Fin 6 → ℝ := ![1, 1, 1, 1, 1, 1]
    have hdeg3 : (t.card : ℝ) + 2 ≤ (cT : ℝ) + ((cS - 1 : ℕ) : ℝ) + 3 := by
      exact_mod_cast (by omega : t.card + 2 ≤ cT + (cS - 1) + 3)
    have hts := isOrderNO_fin2_deg2_t0s0 D h hβ0 hβ cT (cS - 1) (H := (t.card : ℝ) + 2) hdeg3
    have herr := isOrderNO_fin2_err_sum D h hβ0 hβ ((t.card : ℝ) + 2) coeff
      c01 cT0 cS0 cT1 0 a b fun i ↦ by
        dsimp only [c01, cT0, cS0, cT1, a, b]
        fin_cases i
        · exact Or.inl ⟨rfl, by dsimp; norm_cast; omega⟩
        · exact Or.inl ⟨rfl, by dsimp; norm_cast; omega⟩
        · exact Or.inr ⟨rfl, Or.inl (by decide), by dsimp; norm_cast; omega⟩
        · exact Or.inr ⟨rfl, Or.inl (by decide), by dsimp; norm_cast; omega⟩
        · exact Or.inr ⟨rfl, Or.inl (by decide), by dsimp; norm_cast; omega⟩
        · exact Or.inr ⟨rfl, Or.inr (by decide), by dsimp; norm_cast; omega⟩
    simp only [Pi.zero_apply] at herr
    refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_add hts herr)
    simp only [hN, ↓reduceIte, hfs, show (BasisIdx.s : BasisIdx 0) ≠ .t from by simp]
    have hemb : ∀ g : Disorder N, quenchedExpect β D h g (fun σ : Fin K → Config N S ↦
          (overlap z₁ z₂ σ - q) * basisOverlapFactor p q (freshEmb 0 L) .s (r₁ u) (r₂ u)
            (σ ∘ emb)) =
        quenchedExpect β D h g (fun τ : Fin 2 → Config N S ↦
          (basisTkl β D h 0 1 g τ + basisTk β D h 0 g τ + basisTk β D h 1 g τ +
            basisTGen (S := S) β D h q g) *
          (basisSl β D h 0 g τ + basisSGen (S := S) β D h p g)) := fun g ↦ by
      simp only [basisOverlapFactor_s]
      have huz' : z₁ = emb (r₁ u) := by rw [factorHits_def, hfs] at huz1; exact huz1
      rw [show (fun σ : Fin K → Config N S ↦
            (overlap z₁ z₂ σ - q) * (overlap (r₁ u) (r₁ u) (σ ∘ emb) - p)) =
          fun σ ↦ ((basisTkl β D h 0 1 g (σ ∘ e2) + basisTk β D h 0 g (σ ∘ e2) +
            basisTk β D h 1 g (σ ∘ e2) + basisTGen (S := S) β D h q g) *
            (basisSl β D h 0 g (σ ∘ e2) + basisSGen (S := S) β D h p g)) from funext fun σ ↦ by
              have ho : overlap (r₁ u) (r₁ u) (σ ∘ emb) = overlap z₁ z₁ σ := by
                simp only [overlap_def, Function.comp_apply]; rw [← huz']
              rw [ho, hz_ov g σ, selfOverlap_sub_eq_basis β D h p z₁ g σ]
              dsimp only [e2]; simp [basisSl_def],
        quenchedExpect_reindex β D h g e2 (fun τ ↦
          (basisTkl β D h 0 1 g τ + basisTk β D h 0 g τ + basisTk β D h 1 g τ +
            basisTGen (S := S) β D h q g) *
          (basisSl β D h 0 g τ + basisSGen (S := S) β D h p g))]
    have hnu : nu (N := N) (S := S) β D h (fun σ : Fin K → Config N S ↦
          (overlap z₁ z₂ σ - q) * ovProd β D h factors t (σ ∘ emb)) =
        nuST N S β D h (cT + 1) cS +
          nuDisorderReplica (N := N) (S := S) β D h
            (fin2Monom (S := S) β D h 0 1 1 0 0 cT (cS - 1)) +
          nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 2 → Config N S) ↦
            ∑ i : Fin 6, coeff i *
              fin2Monom (S := S) β D h (c01 i) (cT0 i) (cS0 i) (cT1 i) 0 (a i) (b i) g σ) := by
      rw [nu_def, nuST_eq_nuDisorderReplica_const (n := 2),
        show nuDisorderReplica (N := N) (S := S) β D h (fun g (_ : Fin 2 → Config N S) ↦
            basisTGen (S := S) β D h q g ^ (cT + 1) * basisSGen (S := S) β D h p g ^ cS) =
          nuDisorderReplica (N := N) (S := S) β D h
            (fin2Monom (S := S) β D h 0 0 0 0 0 (cT + 1) cS) from
          congrArg (nuDisorderReplica (N := N) (S := S) β D h) (funext fun g ↦ funext fun σ ↦ by
            dsimp only [p, q]; simp [fin2Monom_def])]
      simp only [nuDisorderReplica_def]
      have hi0 := integrable_fin2Monom N S β D h 0 0 0 0 0 (cT + 1) cS
      have hi1 := integrable_fin2Monom N S β D h 0 1 1 0 0 cT (cS - 1)
      have hi2 := integrable_fin2_err_sum N S 6 β D h coeff c01 cT0 cS0 cT1 0 a b
      simp only [Pi.zero_apply] at hi2
      rw [← integral_add hi0 hi1, ← integral_add (integrable_add' hi0 hi1) hi2]
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      dsimp only
      have hsp := quenchedExpect_prod_st_split (S := S) β D h g factors emb t {u}
        (Finset.singleton_subset_iff.mpr hu) (fun σ ↦ overlap z₁ z₂ σ - q)
        fun v hv r hr σ τ hst ↦ hindep v (by simpa using hv) r hr σ τ hst
      simp only [ovProd_def] at *; rw [hsp]
      simp only [Finset.prod_singleton, Finset.sdiff_singleton_eq_erase, hc.1, hc.2, hfs]
      rw [hemb g, ← quenchedExpect_const_mul, ← quenchedExpect_add, ← quenchedExpect_add]
      refine congrArg (quenchedExpect β D h g) (funext fun τ ↦ ?_)
      have hpow : basisSGen (S := S) β D h p g ^ cS =
          basisSGen (S := S) β D h p g ^ (cS - 1) * basisSGen (S := S) β D h p g := by
        conv_lhs => rw [show cS = (cS - 1) + 1 from by omega, pow_succ]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, fin2Monom_def, coeff, c01, cT0, cS0, cT1, a,
        b, Matrix.cons_val_zero, Matrix.cons_val_succ, pow_zero, pow_one, one_mul, mul_one]
      dsimp only [cT, cS, p, q] at hpow ⊢; simp_rw [hpow]
      ring
    rw [hnu]; ring

private lemma two_hits_fin2_peel {S : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (isT1 isT2 : Bool) (cT' cS' : ℕ) :
    let cT := cT' + (if isT1 then 1 else 0) + (if isT2 then 1 else 0)
    let cS := cS' + (if isT1 then 0 else 1) + (if isT2 then 0 else 1)
    let term1 := fun N ↦ if isT1 then scaledVarA1 N S β D h * nuST N S β D h (cT - 1) cS
      else scaledCovC1 N S β D h * nuST N S β D h cT (cS - 1)
    let term2 := fun N ↦ if isT2 then scaledVarA1 N S β D h * nuST N S β D h (cT - 1) cS
      else scaledCovC1 N S β D h * nuST N S β D h cT (cS - 1)
    isOrderNO ((cT' : ℝ) + cS' + 4) (fun N ↦ if 1 ≤ N then
      nuDisorderReplica (N := N) (S := S) β D h (fun g (τ : Fin 2 → Config N S) ↦
        basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ cT' *
          basisSGen (S := S) β D h (fixedPointP S β D h) g ^ cS' *
          (basisTkl β D h 0 1 g τ + basisTk β D h 0 g τ + basisTk β D h 1 g τ +
            basisTGen (S := S) β D h (fixedPointQ S β D h) g) *
          (if isT1 then basisTk β D h 0 g τ + basisTGen (S := S) β D h (fixedPointQ S β D h) g
           else basisSl β D h 0 g τ + basisSGen (S := S) β D h (fixedPointP S β D h) g) *
          (if isT2 then basisTk β D h 1 g τ + basisTGen (S := S) β D h (fixedPointQ S β D h) g
           else basisSl β D h 1 g τ + basisSGen (S := S) β D h (fixedPointP S β D h) g)) -
        (nuST N S β D h (cT + 1) cS + term1 N + term2 N)
    else 0) := by
  dsimp only
  cases isT1 <;> cases isT2 <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  · -- (false, false): u₁ = .s, u₂ = .s; cT = cT', cS = cS' + 2
    have hts0 := isOrderNO_fin2_deg2_t0s0 D h hβ0 hβ cT' (cS' + 1)
      (H := (cT' : ℝ) + cS' + 4) (by push_cast; linarith)
    have hts1 := isOrderNO_fin2_deg2_t1s1 D h hβ0 hβ cT' (cS' + 1)
      (H := (cT' : ℝ) + cS' + 4) (by push_cast; linarith)
    let c01 : Fin 13 → ℕ := ![1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    let cT0 : Fin 13 → ℕ := ![0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0]
    let cS0 : Fin 13 → ℕ := ![1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0]
    let cT1 : Fin 13 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0]
    let cS1 : Fin 13 → ℕ := ![1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1]
    let a : Fin 13 → ℕ := ![cT', cT', cT', cT', cT', cT', cT', cT', cT', cT',
      cT' + 1, cT' + 1, cT' + 1]
    let b : Fin 13 → ℕ := ![cS', cS' + 1, cS' + 1, cS' + 2, cS', cS' + 1, cS' + 2,
      cS', cS' + 1, cS' + 2, cS', cS' + 1, cS' + 1]
    let coeff : Fin 13 → ℝ := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    have herr := isOrderNO_fin2_err_sum D h hβ0 hβ ((cT' : ℝ) + cS' + 4) coeff
      c01 cT0 cS0 cT1 cS1 a b fun i ↦ by
        dsimp only [c01, cT0, cS0, cT1, cS1, a, b]
        fin_cases i <;> first
          | exact Or.inl ⟨rfl, by dsimp; push_cast; linarith⟩
          | exact Or.inr ⟨rfl, Or.inl (by decide), by dsimp; push_cast; linarith⟩
          | exact Or.inr ⟨rfl, Or.inr (by decide), by dsimp; push_cast; linarith⟩
    refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_add (isOrderNO_add hts0 hts1) herr)
    simp only [hN, ↓reduceIte, show cS' + 1 + 1 - 1 = cS' + 1 from by omega]
    have hnu : nuDisorderReplica (N := N) (S := S) β D h (fun g (τ : Fin 2 → Config N S) ↦
          basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ cT' *
            basisSGen (S := S) β D h (fixedPointP S β D h) g ^ cS' *
            (basisTkl β D h 0 1 g τ + basisTk β D h 0 g τ + basisTk β D h 1 g τ +
              basisTGen (S := S) β D h (fixedPointQ S β D h) g) *
            (basisSl β D h 0 g τ + basisSGen (S := S) β D h (fixedPointP S β D h) g) *
            (basisSl β D h 1 g τ + basisSGen (S := S) β D h (fixedPointP S β D h) g)) =
        nuST N S β D h (cT' + 1) (cS' + 1 + 1) +
          nuDisorderReplica (N := N) (S := S) β D h
            (fin2Monom (S := S) β D h 0 1 1 0 0 cT' (cS' + 1)) +
          nuDisorderReplica (N := N) (S := S) β D h
            (fin2Monom (S := S) β D h 0 0 0 1 1 cT' (cS' + 1)) +
          nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 2 → Config N S) ↦
            ∑ i : Fin 13, coeff i * fin2Monom (S := S) β D h
              (c01 i) (cT0 i) (cS0 i) (cT1 i) (cS1 i) (a i) (b i) g σ) := by
      rw [nuST_eq_nuDisorderReplica_const (n := 2),
        show nuDisorderReplica (N := N) (S := S) β D h (fun g (_ : Fin 2 → Config N S) ↦
            basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ (cT' + 1) *
              basisSGen (S := S) β D h (fixedPointP S β D h) g ^ (cS' + 1 + 1)) =
          nuDisorderReplica (N := N) (S := S) β D h
            (fin2Monom (S := S) β D h 0 0 0 0 0 (cT' + 1) (cS' + 1 + 1)) from
          congrArg (nuDisorderReplica (N := N) (S := S) β D h)
            (funext fun g ↦ funext fun σ ↦ by simp [fin2Monom_def])]
      simp only [nuDisorderReplica_def]
      have hi0 := integrable_fin2Monom N S β D h 0 0 0 0 0 (cT' + 1) (cS' + 1 + 1)
      have hi1 := integrable_fin2Monom N S β D h 0 1 1 0 0 cT' (cS' + 1)
      have hi2 := integrable_fin2Monom N S β D h 0 0 0 1 1 cT' (cS' + 1)
      have hi3 := integrable_fin2_err_sum N S 13 β D h coeff c01 cT0 cS0 cT1 cS1 a b
      rw [← integral_add hi0 hi1, ← integral_add (integrable_add' hi0 hi1) hi2,
        ← integral_add (integrable_add' (integrable_add' hi0 hi1) hi2) hi3]
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      dsimp only
      rw [← quenchedExpect_add, ← quenchedExpect_add, ← quenchedExpect_add]
      refine congrArg (quenchedExpect β D h g) (funext fun τ ↦ ?_)
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, fin2Monom_def, coeff, c01, cT0, cS0, cT1,
        cS1, a, b, Matrix.cons_val_zero, Matrix.cons_val_succ, pow_zero, pow_one, one_mul, mul_one,
        pow_add]
      ring
    rw [hnu]; ring
  · -- (false, true): u₁ = .s, u₂ = .t; cT = cT' + 1, cS = cS' + 1
    have hts0 := isOrderNO_fin2_deg2_t0s0 D h hβ0 hβ (cT' + 1) cS'
      (H := (cT' : ℝ) + cS' + 4) (by push_cast; linarith)
    have ht1 := isOrderNO_fin2_deg2_t1sq D h hβ0 hβ cT' (cS' + 1)
      (H := (cT' : ℝ) + cS' + 4) (by push_cast; linarith)
    let c01 : Fin 11 → ℕ := ![1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]
    let cT0 : Fin 11 → ℕ := ![0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0]
    let cS0 : Fin 11 → ℕ := ![1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1]
    let cT1 : Fin 11 → ℕ := ![1, 0, 1, 0, 1, 1, 0, 2, 1, 1, 0]
    let a : Fin 11 → ℕ := ![cT', cT' + 1, cT', cT' + 1, cT', cT', cT' + 1,
      cT', cT' + 1, cT' + 1, cT' + 2]
    let b : Fin 11 → ℕ := ![cS', cS', cS' + 1, cS' + 1, cS', cS' + 1, cS' + 1,
      cS', cS', cS' + 1, cS']
    let coeff : Fin 11 → ℝ := ![1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1]
    have herr := isOrderNO_fin2_err_sum D h hβ0 hβ ((cT' : ℝ) + cS' + 4) coeff
      c01 cT0 cS0 cT1 0 a b fun i ↦ by
        dsimp only [c01, cT0, cS0, cT1, a, b]
        fin_cases i <;> first
          | exact Or.inl ⟨rfl, by dsimp; push_cast; linarith⟩
          | exact Or.inr ⟨rfl, Or.inl (by decide), by dsimp; push_cast; linarith⟩
          | exact Or.inr ⟨rfl, Or.inr (by decide), by dsimp; push_cast; linarith⟩
    simp only [Pi.zero_apply] at herr
    refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_add (isOrderNO_add hts0 ht1) herr)
    simp only [hN, ↓reduceIte, Nat.add_sub_cancel]
    have hnu : nuDisorderReplica (N := N) (S := S) β D h (fun g (τ : Fin 2 → Config N S) ↦
          basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ cT' *
            basisSGen (S := S) β D h (fixedPointP S β D h) g ^ cS' *
            (basisTkl β D h 0 1 g τ + basisTk β D h 0 g τ + basisTk β D h 1 g τ +
              basisTGen (S := S) β D h (fixedPointQ S β D h) g) *
            (basisSl β D h 0 g τ + basisSGen (S := S) β D h (fixedPointP S β D h) g) *
            (basisTk β D h 1 g τ + basisTGen (S := S) β D h (fixedPointQ S β D h) g)) =
        nuST N S β D h (cT' + 1 + 1) (cS' + 1) +
          nuDisorderReplica (N := N) (S := S) β D h
            (fin2Monom (S := S) β D h 0 1 1 0 0 (cT' + 1) cS') +
          nuDisorderReplica (N := N) (S := S) β D h
            (fin2Monom (S := S) β D h 0 0 0 2 0 cT' (cS' + 1)) +
          nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 2 → Config N S) ↦
            ∑ i : Fin 11, coeff i * fin2Monom (S := S) β D h
              (c01 i) (cT0 i) (cS0 i) (cT1 i) 0 (a i) (b i) g σ) := by
      rw [nuST_eq_nuDisorderReplica_const (n := 2),
        show nuDisorderReplica (N := N) (S := S) β D h (fun g (_ : Fin 2 → Config N S) ↦
            basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ (cT' + 1 + 1) *
              basisSGen (S := S) β D h (fixedPointP S β D h) g ^ (cS' + 1)) =
          nuDisorderReplica (N := N) (S := S) β D h
            (fin2Monom (S := S) β D h 0 0 0 0 0 (cT' + 1 + 1) (cS' + 1)) from
          congrArg (nuDisorderReplica (N := N) (S := S) β D h)
            (funext fun g ↦ funext fun σ ↦ by simp [fin2Monom_def])]
      simp only [nuDisorderReplica_def]
      have hi0 := integrable_fin2Monom N S β D h 0 0 0 0 0 (cT' + 1 + 1) (cS' + 1)
      have hi1 := integrable_fin2Monom N S β D h 0 1 1 0 0 (cT' + 1) cS'
      have hi2 := integrable_fin2Monom N S β D h 0 0 0 2 0 cT' (cS' + 1)
      have hi3 := integrable_fin2_err_sum N S 11 β D h coeff c01 cT0 cS0 cT1 0 a b
      simp only [Pi.zero_apply] at hi3
      rw [← integral_add hi0 hi1, ← integral_add (integrable_add' hi0 hi1) hi2,
        ← integral_add (integrable_add' (integrable_add' hi0 hi1) hi2) hi3]
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      dsimp only
      rw [← quenchedExpect_add, ← quenchedExpect_add, ← quenchedExpect_add]
      refine congrArg (quenchedExpect β D h g) (funext fun τ ↦ ?_)
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, fin2Monom_def, coeff, c01, cT0, cS0, cT1, a,
        b, Matrix.cons_val_zero, Matrix.cons_val_succ, pow_zero, pow_one, one_mul, mul_one,
        pow_add, pow_two]
      ring
    rw [hnu]; ring
  · -- (true, false): u₁ = .t, u₂ = .s; cT = cT' + 1, cS = cS' + 1
    have ht0 := isOrderNO_fin2_deg2_t0sq D h hβ0 hβ cT' (cS' + 1)
      (H := (cT' : ℝ) + cS' + 4) (by push_cast; linarith)
    have hts1 := isOrderNO_fin2_deg2_t1s1 D h hβ0 hβ (cT' + 1) cS'
      (H := (cT' : ℝ) + cS' + 4) (by push_cast; linarith)
    let c01 : Fin 11 → ℕ := ![1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]
    let cT0 : Fin 11 → ℕ := ![1, 1, 0, 0, 2, 1, 0, 1, 1, 1, 0]
    let cT1 : Fin 11 → ℕ := ![0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0]
    let cS1 : Fin 11 → ℕ := ![1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1]
    let a : Fin 11 → ℕ := ![cT', cT', cT' + 1, cT' + 1, cT', cT', cT' + 1,
      cT' + 1, cT' + 1, cT', cT' + 2]
    let b : Fin 11 → ℕ := ![cS', cS' + 1, cS', cS' + 1, cS', cS', cS' + 1,
      cS', cS' + 1, cS' + 1, cS']
    let coeff : Fin 11 → ℝ := ![1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1]
    have herr := isOrderNO_fin2_err_sum D h hβ0 hβ ((cT' : ℝ) + cS' + 4) coeff
      c01 cT0 0 cT1 cS1 a b fun i ↦ by
        dsimp only [c01, cT0, cT1, cS1, a, b]
        fin_cases i <;> first
          | exact Or.inl ⟨rfl, by dsimp; push_cast; linarith⟩
          | exact Or.inr ⟨rfl, Or.inl (by decide), by dsimp; push_cast; linarith⟩
          | exact Or.inr ⟨rfl, Or.inr (by decide), by dsimp; push_cast; linarith⟩
    simp only [Pi.zero_apply] at herr
    refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_add (isOrderNO_add ht0 hts1) herr)
    simp only [hN, ↓reduceIte, Nat.add_sub_cancel]
    have hnu : nuDisorderReplica (N := N) (S := S) β D h (fun g (τ : Fin 2 → Config N S) ↦
          basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ cT' *
            basisSGen (S := S) β D h (fixedPointP S β D h) g ^ cS' *
            (basisTkl β D h 0 1 g τ + basisTk β D h 0 g τ + basisTk β D h 1 g τ +
              basisTGen (S := S) β D h (fixedPointQ S β D h) g) *
            (basisTk β D h 0 g τ + basisTGen (S := S) β D h (fixedPointQ S β D h) g) *
            (basisSl β D h 1 g τ + basisSGen (S := S) β D h (fixedPointP S β D h) g)) =
        nuST N S β D h (cT' + 1 + 1) (cS' + 1) +
          nuDisorderReplica (N := N) (S := S) β D h
            (fin2Monom (S := S) β D h 0 2 0 0 0 cT' (cS' + 1)) +
          nuDisorderReplica (N := N) (S := S) β D h
            (fin2Monom (S := S) β D h 0 0 0 1 1 (cT' + 1) cS') +
          nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 2 → Config N S) ↦
            ∑ i : Fin 11, coeff i * fin2Monom (S := S) β D h
              (c01 i) (cT0 i) 0 (cT1 i) (cS1 i) (a i) (b i) g σ) := by
      rw [nuST_eq_nuDisorderReplica_const (n := 2),
        show nuDisorderReplica (N := N) (S := S) β D h (fun g (_ : Fin 2 → Config N S) ↦
            basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ (cT' + 1 + 1) *
              basisSGen (S := S) β D h (fixedPointP S β D h) g ^ (cS' + 1)) =
          nuDisorderReplica (N := N) (S := S) β D h
            (fin2Monom (S := S) β D h 0 0 0 0 0 (cT' + 1 + 1) (cS' + 1)) from
          congrArg (nuDisorderReplica (N := N) (S := S) β D h)
            (funext fun g ↦ funext fun σ ↦ by simp [fin2Monom_def])]
      simp only [nuDisorderReplica_def]
      have hi0 := integrable_fin2Monom N S β D h 0 0 0 0 0 (cT' + 1 + 1) (cS' + 1)
      have hi1 := integrable_fin2Monom N S β D h 0 2 0 0 0 cT' (cS' + 1)
      have hi2 := integrable_fin2Monom N S β D h 0 0 0 1 1 (cT' + 1) cS'
      have hi3 := integrable_fin2_err_sum N S 11 β D h coeff c01 cT0 0 cT1 cS1 a b
      simp only [Pi.zero_apply] at hi3
      rw [← integral_add hi0 hi1, ← integral_add (integrable_add' hi0 hi1) hi2,
        ← integral_add (integrable_add' (integrable_add' hi0 hi1) hi2) hi3]
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      dsimp only
      rw [← quenchedExpect_add, ← quenchedExpect_add, ← quenchedExpect_add]
      refine congrArg (quenchedExpect β D h g) (funext fun τ ↦ ?_)
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, fin2Monom_def, coeff, c01, cT0, cT1, cS1, a,
        b, Matrix.cons_val_zero, Matrix.cons_val_succ, pow_zero, pow_one, one_mul, mul_one,
        pow_add, pow_two]
      ring
    rw [hnu]; ring
  · -- (true, true): u₁ = .t, u₂ = .t; cT = cT' + 2, cS = cS'
    have ht0 := isOrderNO_fin2_deg2_t0sq D h hβ0 hβ (cT' + 1) cS'
      (H := (cT' : ℝ) + cS' + 4) (by push_cast; linarith)
    have ht1 := isOrderNO_fin2_deg2_t1sq D h hβ0 hβ (cT' + 1) cS'
      (H := (cT' : ℝ) + cS' + 4) (by push_cast; linarith)
    let c01 : Fin 9 → ℕ := ![1, 1, 1, 1, 0, 0, 0, 0, 0]
    let cT0 : Fin 9 → ℕ := ![1, 1, 0, 0, 2, 1, 1, 1, 0]
    let cT1 : Fin 9 → ℕ := ![1, 0, 1, 0, 1, 2, 1, 0, 1]
    let a : Fin 9 → ℕ := ![cT', cT' + 1, cT' + 1, cT' + 2, cT', cT', cT' + 1, cT' + 2, cT' + 2]
    let b : Fin 9 → ℕ := ![cS', cS', cS', cS', cS', cS', cS', cS', cS']
    let coeff : Fin 9 → ℝ := ![1, 1, 1, 1, 1, 1, 3, 2, 2]
    have herr := isOrderNO_fin2_err_sum D h hβ0 hβ ((cT' : ℝ) + cS' + 4) coeff
      c01 cT0 0 cT1 0 a b fun i ↦ by
        dsimp only [c01, cT0, cT1, a, b]
        fin_cases i <;> first
          | exact Or.inl ⟨rfl, by dsimp; push_cast; linarith⟩
          | exact Or.inr ⟨rfl, Or.inl (by decide), by dsimp; push_cast; linarith⟩
          | exact Or.inr ⟨rfl, Or.inr (by decide), by dsimp; push_cast; linarith⟩
    simp only [Pi.zero_apply] at herr
    refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_add (isOrderNO_add ht0 ht1) herr)
    simp only [hN, ↓reduceIte, show cT' + 1 + 1 - 1 = cT' + 1 from by omega]
    have hnu : nuDisorderReplica (N := N) (S := S) β D h (fun g (τ : Fin 2 → Config N S) ↦
          basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ cT' *
            basisSGen (S := S) β D h (fixedPointP S β D h) g ^ cS' *
            (basisTkl β D h 0 1 g τ + basisTk β D h 0 g τ + basisTk β D h 1 g τ +
              basisTGen (S := S) β D h (fixedPointQ S β D h) g) *
            (basisTk β D h 0 g τ + basisTGen (S := S) β D h (fixedPointQ S β D h) g) *
            (basisTk β D h 1 g τ + basisTGen (S := S) β D h (fixedPointQ S β D h) g)) =
        nuST N S β D h (cT' + 1 + 1 + 1) cS' +
          nuDisorderReplica (N := N) (S := S) β D h
            (fin2Monom (S := S) β D h 0 2 0 0 0 (cT' + 1) cS') +
          nuDisorderReplica (N := N) (S := S) β D h
            (fin2Monom (S := S) β D h 0 0 0 2 0 (cT' + 1) cS') +
          nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin 2 → Config N S) ↦
            ∑ i : Fin 9, coeff i * fin2Monom (S := S) β D h
              (c01 i) (cT0 i) 0 (cT1 i) 0 (a i) (b i) g σ) := by
      rw [nuST_eq_nuDisorderReplica_const (n := 2),
        show nuDisorderReplica (N := N) (S := S) β D h (fun g (_ : Fin 2 → Config N S) ↦
            basisTGen (S := S) β D h (fixedPointQ S β D h) g ^ (cT' + 1 + 1 + 1) *
              basisSGen (S := S) β D h (fixedPointP S β D h) g ^ cS') =
          nuDisorderReplica (N := N) (S := S) β D h
            (fin2Monom (S := S) β D h 0 0 0 0 0 (cT' + 1 + 1 + 1) cS') from
          congrArg (nuDisorderReplica (N := N) (S := S) β D h)
            (funext fun g ↦ funext fun σ ↦ by simp [fin2Monom_def])]
      simp only [nuDisorderReplica_def]
      have hi0 := integrable_fin2Monom N S β D h 0 0 0 0 0 (cT' + 1 + 1 + 1) cS'
      have hi1 := integrable_fin2Monom N S β D h 0 2 0 0 0 (cT' + 1) cS'
      have hi2 := integrable_fin2Monom N S β D h 0 0 0 2 0 (cT' + 1) cS'
      have hi3 := integrable_fin2_err_sum N S 9 β D h coeff c01 cT0 0 cT1 0 a b
      simp only [Pi.zero_apply] at hi3
      rw [← integral_add hi0 hi1, ← integral_add (integrable_add' hi0 hi1) hi2,
        ← integral_add (integrable_add' (integrable_add' hi0 hi1) hi2) hi3]
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      dsimp only
      rw [← quenchedExpect_add, ← quenchedExpect_add, ← quenchedExpect_add]
      refine congrArg (quenchedExpect β D h g) (funext fun τ ↦ ?_)
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, fin2Monom_def, coeff, c01, cT0, cT1, a, b,
        Matrix.cons_val_zero, Matrix.cons_val_succ, pow_zero, pow_one, one_mul, mul_one, pow_add,
        pow_two]
      ring
    rw [hnu]; ring

private lemma nu_two_hits_offdiag {S : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length)) {K : ℕ}
    (emb : Fin (0 + 2 * factors.length) ↪ Fin K) {x y : Fin K} (hxy : x ≠ y)
    {u₁ u₂ : Fin factors.length} (hu₁ : u₁ ∈ t) (hu₂ : u₂ ∈ t) (hu₁₂ : u₁ ≠ u₂)
    (hu₁x : factorHits factors emb u₁ x) (hu₁y : ¬ factorHits factors emb u₁ y)
    (hu₂y : factorHits factors emb u₂ y) (hu₂x : ¬ factorHits factors emb u₂ x) :
    let cT := countT factors t; let cS := countS factors t
    let singleTerm : Fin factors.length → ℕ → ℝ := fun u N ↦
      if factors.get u = .t then scaledVarA1 N S β D h * nuST N S β D h (cT - 1) cS
      else scaledCovC1 N S β D h * nuST N S β D h cT (cS - 1)
    isOrderNO ((t.card : ℝ) + 2) (fun N ↦ if 1 ≤ N then
      nu (N := N) (S := S) β D h (fun σ : Fin K → Config N S ↦
          (overlap x y σ - fixedPointQ S β D h) * ovProd β D h factors t (σ ∘ emb)) -
        (nuST N S β D h (cT + 1) cS + singleTerm u₁ N + singleTerm u₂ N)
    else 0) := by
  classical
  dsimp only
  let L := factors.length; let r₁ := freshR1 0 L; let r₂ := freshR2 0 L
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  let hit : Finset (Fin L) := {u₁, u₂}
  have hsub : hit ⊆ t := Finset.insert_subset_iff.mpr ⟨hu₁, Finset.singleton_subset_iff.mpr hu₂⟩
  have hindep : ∀ v ∈ t \ hit, ∀ r : Fin K, factorHits factors emb v r →
      ∀ {N : ℕ} (σ τ : Fin K → Config N S), (∀ j ≠ r, σ j = τ j) →
        overlap x y σ - q = overlap x y τ - q := fun v hv r hr _ σ τ hst ↦ by
    have hnv1 : v ≠ u₁ := fun h0 ↦ (Finset.mem_sdiff.mp hv).2 (h0 ▸ Finset.mem_insert_self _ _)
    have hnv2 : v ≠ u₂ := fun h0 ↦ (Finset.mem_sdiff.mp hv).2
      (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h0))
    have hrx : r ≠ x := fun h0 ↦ hnv1 (factorHits_eq_of_eq hr (h0 ▸ hu₁x))
    have hry : r ≠ y := fun h0 ↦ hnv2 (factorHits_eq_of_eq hr (h0 ▸ hu₂y))
    simp only [overlap_def, hst x hrx.symm, hst y hry.symm]
  let isT1 : Bool := decide (factors.get u₁ = .t)
  let isT2 : Bool := decide (factors.get u₂ = .t)
  let t' := t \ hit
  have ht'_eq : t' = (t.erase u₁).erase u₂ := by
    ext v; simp only [t', hit, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_erase, not_or]; tauto
  have hcard_hit : hit.card = 2 := Finset.card_pair hu₁₂
  have hcard_t : 2 ≤ t.card := hcard_hit ▸ Finset.card_le_card hsub
  have hcard' : (countT factors t' : ℝ) + countS factors t' + 4 = (t.card : ℝ) + 2 := by
    have h1 := countT_add_countS factors t'
    have h2 : t'.card = t.card - 2 := by rw [Finset.card_sdiff_of_subset hsub, hcard_hit]
    exact_mod_cast (by omega : countT factors t' + countS factors t' + 4 = t.card + 2)
  have hu₂_er : u₂ ∈ t.erase u₁ := Finset.mem_erase.mpr ⟨hu₁₂.symm, hu₂⟩
  have hpos_of_t : ∀ {u : Fin L} {s : Finset (Fin L)}, u ∈ s → factors.get u = .t →
      1 ≤ countT factors s := fun {u s} hus hft ↦ by
    rw [countT_def]; exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hus, hft⟩⟩
  have hpos_of_s : ∀ {u : Fin L} {s : Finset (Fin L)}, u ∈ s → factors.get u = .s →
      1 ≤ countS factors s := fun {u s} hus hfs ↦ by
    rw [countS_def]; exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hus, hfs⟩⟩
  have hc_rel : countT factors t = countT factors t' + (if isT1 then 1 else 0) +
      (if isT2 then 1 else 0) ∧
      countS factors t = countS factors t' + (if isT1 then 0 else 1) +
        (if isT2 then 0 else 1) := by
    rw [ht'_eq]
    rcases basisIdx0_eq_t_or_s (factors.get u₁) with ht1 | hs1 <;>
      rcases basisIdx0_eq_t_or_s (factors.get u₂) with ht2 | hs2
    · have h1 := countT_erase_of_t hu₁ ht1; have h2 := countT_erase_of_t hu₂_er ht2
      have hp1 := hpos_of_t hu₁ ht1; have hp2 := hpos_of_t hu₂_er ht2
      simp only [isT1, isT2, ht1, ht2, decide_true, ↓reduceIte]; omega
    · have h1 := countT_erase_of_t hu₁ ht1; have h2 := countS_erase_of_s hu₂_er hs2
      have hp1 := hpos_of_t hu₁ ht1; have hp2 := hpos_of_s hu₂_er hs2
      simp only [isT1, isT2, ht1, hs2, show (BasisIdx.s : BasisIdx 0) ≠ .t from by simp,
        decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    · have h1 := countS_erase_of_s hu₁ hs1; have h2 := countT_erase_of_t hu₂_er ht2
      have hp1 := hpos_of_s hu₁ hs1; have hp2 := hpos_of_t hu₂_er ht2
      simp only [isT1, isT2, hs1, ht2, show (BasisIdx.s : BasisIdx 0) ≠ .t from by simp,
        decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    · have h1 := countS_erase_of_s hu₁ hs1; have h2 := countS_erase_of_s hu₂_er hs2
      have hp1 := hpos_of_s hu₁ hs1; have hp2 := hpos_of_s hu₂_er hs2
      simp only [isT1, isT2, hs1, hs2, show (BasisIdx.s : BasisIdx 0) ≠ .t from by simp,
        decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  have hpeel := two_hits_fin2_peel D h hβ0 hβ isT1 isT2 (countT factors t') (countS factors t')
  rw [hcard'] at hpeel
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hpeel
  simp only [hN, ↓reduceIte, hc_rel.1.symm, hc_rel.2.symm]
  have hnu : nu (N := N) (S := S) β D h (fun σ : Fin K → Config N S ↦
        (overlap x y σ - q) * ovProd β D h factors t (σ ∘ emb)) =
      nuDisorderReplica (N := N) (S := S) β D h (fun g (τ : Fin 2 → Config N S) ↦
        basisTGen (S := S) β D h q g ^ countT factors t' *
          basisSGen (S := S) β D h p g ^ countS factors t' *
          (basisTkl β D h 0 1 g τ + basisTk β D h 0 g τ + basisTk β D h 1 g τ +
            basisTGen (S := S) β D h q g) *
          (if isT1 then basisTk β D h 0 g τ + basisTGen (S := S) β D h q g
           else basisSl β D h 0 g τ + basisSGen (S := S) β D h p g) *
          (if isT2 then basisTk β D h 1 g τ + basisTGen (S := S) β D h q g
           else basisSl β D h 1 g τ + basisSGen (S := S) β D h p g)) := by
    rw [nu_def, nuDisorderReplica_def]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    have hsp := quenchedExpect_prod_st_split (S := S) β D h g factors emb t hit hsub
      (fun σ ↦ overlap x y σ - q) fun v hv r hr σ τ hst ↦ hindep v hv r hr σ τ hst
    simp only [ovProd_def] at *; rw [hsp]
    have hhit_prod : (fun σ : Fin K → Config N S ↦ (overlap x y σ - q) *
          ∏ v ∈ hit, basisOverlapFactor p q (freshEmb 0 factors.length) (factors.get v)
            (freshR1 0 factors.length v) (freshR2 0 factors.length v) (σ ∘ emb)) =
        fun σ ↦ (overlap x y σ - q) *
          (basisOverlapFactor p q (freshEmb 0 L) (factors.get u₁) (r₁ u₁) (r₂ u₁) (σ ∘ emb) *
           basisOverlapFactor p q (freshEmb 0 L) (factors.get u₂) (r₁ u₂) (r₂ u₂) (σ ∘ emb)) :=
      funext fun σ ↦ by dsimp only [L, r₁, r₂]; rw [Finset.prod_pair hu₁₂]
    rw [hhit_prod]
    let e2 := emb2 hxy
    have hstep1 : quenchedExpect β D h g (fun σ : Fin K → Config N S ↦
          (overlap x y σ - q) *
            (basisOverlapFactor p q (freshEmb 0 L) (factors.get u₁) (r₁ u₁) (r₂ u₁) (σ ∘ emb) *
              basisOverlapFactor p q (freshEmb 0 L) (factors.get u₂) (r₁ u₂) (r₂ u₂) (σ ∘ emb))) =
        quenchedExpect β D h g (fun σ : Fin K → Config N S ↦
          (overlap x y σ - q) *
            (if isT1 then basisTk β D h x g σ + basisTGen (S := S) β D h q g
             else basisSl β D h x g σ + basisSGen (S := S) β D h p g) *
            basisOverlapFactor p q (freshEmb 0 L) (factors.get u₂) (r₁ u₂) (r₂ u₂) (σ ∘ emb)) := by
      rcases basisIdx0_eq_t_or_s (factors.get u₁) with h1 | h1
      · simp only [isT1, h1, decide_true, ↓reduceIte, basisOverlapFactor_t]
        have hu1' : x = emb (r₁ u₁) ∨ x = emb (r₂ u₁) := by
          rw [factorHits_def, h1] at hu₁x; exact hu₁x
        let r' : Fin K := if x = emb (r₁ u₁) then emb (r₂ u₁) else emb (r₁ u₁)
        have hr'x : x ≠ r' := by
          rcases hu1' with h0 | h0
          · dsimp only [r']; simp only [h0, ↓reduceIte]
            exact emb.injective.ne (freshR1_ne_freshR2 u₁ u₁)
          · have hne : x ≠ emb (r₁ u₁) := h0 ▸ emb.injective.ne (freshR1_ne_freshR2 u₁ u₁).symm
            dsimp only [r']; simp only [hne, ↓reduceIte]; rw [h0]
            exact emb.injective.ne (freshR1_ne_freshR2 u₁ u₁).symm
        have hr'y : y ≠ r' := fun h0 ↦ hu₁y (by
          rw [factorHits_def, h1]; dsimp only [r'] at h0; split_ifs at h0
          exacts [Or.inr h0, Or.inl h0])
        have hr'u2 : r' ≠ emb (r₁ u₂) ∧ r' ≠ emb (r₂ u₂) := by
          dsimp only [r']; split_ifs
          · exact ⟨emb.injective.ne (freshR1_ne_freshR2 u₂ u₁).symm,
              emb.injective.ne fun h0 ↦ hu₁₂ (freshR2_inj h0)⟩
          · exact ⟨emb.injective.ne fun h0 ↦ hu₁₂ (freshR1_inj h0),
              emb.injective.ne (freshR1_ne_freshR2 u₁ u₂)⟩
        have hU1 : ∀ σ : Fin K → Config N S,
            overlap (r₁ u₁) (r₂ u₁) (σ ∘ emb) - q = overlap x r' σ - q := fun σ ↦ by
          simp only [overlap_def, Function.comp_apply]
          rcases hu1' with h0 | h0
          · dsimp only [r']; simp only [h0, ↓reduceIte]
          · have hne : x ≠ emb (r₁ u₁) := h0 ▸ emb.injective.ne (freshR1_ne_freshR2 u₁ u₁).symm
            dsimp only [r']; simp only [hne, ↓reduceIte]; rw [← h0]
            exact congrArg (fun z ↦ z / (N : ℝ) - q) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
        simp_rw [hU1]
        rw [show (fun σ : Fin K → Config N S ↦ (overlap x y σ - q) * ((overlap x r' σ - q) *
              basisOverlapFactor p q (freshEmb 0 L) (factors.get u₂) (r₁ u₂) (r₂ u₂) (σ ∘ emb))) =
            fun σ ↦ (overlap x r' σ - q) * ((overlap x y σ - q) *
              basisOverlapFactor p q (freshEmb 0 L) (factors.get u₂) (r₁ u₂) (r₂ u₂) (σ ∘ emb))
            from funext fun _ ↦ by ring,
          quenchedExpect_overlap_sub_q_mul_of_indep_right (S := S) β D h q g hr'x _
            fun σ τ hst ↦ by
              simp only [overlap_def, hst x hr'x, hst y hr'y]
              congr 1; exact basisOverlapFactor_eq_of_comp p q _ (factors.get u₂) (σ ∘ emb)
                (τ ∘ emb) (hst _ hr'u2.1.symm) (hst _ hr'u2.2.symm) fun k ↦ Fin.elim0 k]
        congr 1; ext σ; ring
      · simp only [isT1, h1, show (BasisIdx.s : BasisIdx 0) ≠ .t from by simp, decide_false,
          Bool.false_eq_true, ↓reduceIte, basisOverlapFactor_s]
        have hu1' : x = emb (r₁ u₁) := by rw [factorHits_def, h1] at hu₁x; exact hu₁x
        congr 1; ext σ
        have ho : overlap (r₁ u₁) (r₁ u₁) (σ ∘ emb) = overlap x x σ := by
          simp only [overlap_def, Function.comp_apply]; rw [← hu1']
        rw [ho, selfOverlap_sub_eq_basis β D h p x g σ]; ring
    have hstep2 : quenchedExpect β D h g (fun σ : Fin K → Config N S ↦
          (overlap x y σ - q) *
            (if isT1 then basisTk β D h x g σ + basisTGen (S := S) β D h q g
             else basisSl β D h x g σ + basisSGen (S := S) β D h p g) *
            basisOverlapFactor p q (freshEmb 0 L) (factors.get u₂) (r₁ u₂) (r₂ u₂) (σ ∘ emb)) =
        quenchedExpect β D h g (fun τ : Fin 2 → Config N S ↦
          (basisTkl β D h 0 1 g τ + basisTk β D h 0 g τ + basisTk β D h 1 g τ +
            basisTGen (S := S) β D h q g) *
          (if isT1 then basisTk β D h 0 g τ + basisTGen (S := S) β D h q g
           else basisSl β D h 0 g τ + basisSGen (S := S) β D h p g) *
          (if isT2 then basisTk β D h 1 g τ + basisTGen (S := S) β D h q g
           else basisSl β D h 1 g τ + basisSGen (S := S) β D h p g)) := by
      have hfin : quenchedExpect β D h g (fun σ : Fin K → Config N S ↦
            (overlap x y σ - q) *
              (if isT1 then basisTk β D h x g σ + basisTGen (S := S) β D h q g
               else basisSl β D h x g σ + basisSGen (S := S) β D h p g) *
              basisOverlapFactor p q (freshEmb 0 L) (factors.get u₂) (r₁ u₂) (r₂ u₂) (σ ∘ emb)) =
          quenchedExpect β D h g (fun σ : Fin K → Config N S ↦
            (overlap x y σ - q) *
              (if isT1 then basisTk β D h x g σ + basisTGen (S := S) β D h q g
               else basisSl β D h x g σ + basisSGen (S := S) β D h p g) *
              (if isT2 then basisTk β D h y g σ + basisTGen (S := S) β D h q g
               else basisSl β D h y g σ + basisSGen (S := S) β D h p g)) := by
        rcases basisIdx0_eq_t_or_s (factors.get u₂) with h2 | h2
        · simp only [isT2, h2, decide_true, ↓reduceIte, basisOverlapFactor_t]
          have hu2' : y = emb (r₁ u₂) ∨ y = emb (r₂ u₂) := by
            rw [factorHits_def, h2] at hu₂y; exact hu₂y
          let r' : Fin K := if y = emb (r₁ u₂) then emb (r₂ u₂) else emb (r₁ u₂)
          have hr'y : y ≠ r' := by
            rcases hu2' with h0 | h0
            · dsimp only [r']; simp only [h0, ↓reduceIte]
              exact emb.injective.ne (freshR1_ne_freshR2 u₂ u₂)
            · have hne : y ≠ emb (r₁ u₂) := h0 ▸ emb.injective.ne (freshR1_ne_freshR2 u₂ u₂).symm
              dsimp only [r']; simp only [hne, ↓reduceIte]; rw [h0]
              exact emb.injective.ne (freshR1_ne_freshR2 u₂ u₂).symm
          have hr'x : x ≠ r' := fun h0 ↦ hu₂x (by
            rw [factorHits_def, h2]; dsimp only [r'] at h0; split_ifs at h0
            exacts [Or.inr h0, Or.inl h0])
          have hU2 : ∀ σ : Fin K → Config N S,
              overlap (r₁ u₂) (r₂ u₂) (σ ∘ emb) - q = overlap y r' σ - q := fun σ ↦ by
            simp only [overlap_def, Function.comp_apply]
            rcases hu2' with h0 | h0
            · dsimp only [r']; simp only [h0, ↓reduceIte]
            · have hne : y ≠ emb (r₁ u₂) := h0 ▸ emb.injective.ne (freshR1_ne_freshR2 u₂ u₂).symm
              dsimp only [r']; simp only [hne, ↓reduceIte]; rw [← h0]
              exact congrArg (fun z ↦ z / (N : ℝ) - q)
                (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
          simp_rw [hU2]
          rw [show (fun σ : Fin K → Config N S ↦ (overlap x y σ - q) *
                (if isT1 then basisTk β D h x g σ + basisTGen (S := S) β D h q g
                 else basisSl β D h x g σ + basisSGen (S := S) β D h p g) *
                (overlap y r' σ - q)) = fun σ ↦ (overlap y r' σ - q) * ((overlap x y σ - q) *
                (if isT1 then basisTk β D h x g σ + basisTGen (S := S) β D h q g
                 else basisSl β D h x g σ + basisSGen (S := S) β D h p g))
              from funext fun _ ↦ by ring,
            quenchedExpect_overlap_sub_q_mul_of_indep_right (S := S) β D h q g hr'y _
              fun σ τ hst ↦ by
                simp only [overlap_def, hst x hr'x, hst y hr'y, basisTk_def, basisSl_def]]
          congr 1; ext σ; ring
        · simp only [isT2, h2, show (BasisIdx.s : BasisIdx 0) ≠ .t from by simp, decide_false,
            Bool.false_eq_true, ↓reduceIte, basisOverlapFactor_s]
          have hu2' : y = emb (r₁ u₂) := by rw [factorHits_def, h2] at hu₂y; exact hu₂y
          congr 1; ext σ
          have ho : overlap (r₁ u₂) (r₁ u₂) (σ ∘ emb) = overlap y y σ := by
            simp only [overlap_def, Function.comp_apply]; rw [← hu2']
          rw [ho, selfOverlap_sub_eq_basis β D h p y g σ]
      rw [hfin, show (fun σ : Fin K → Config N S ↦ (overlap x y σ - q) *
            (if isT1 then basisTk β D h x g σ + basisTGen (S := S) β D h q g
             else basisSl β D h x g σ + basisSGen (S := S) β D h p g) *
            (if isT2 then basisTk β D h y g σ + basisTGen (S := S) β D h q g
             else basisSl β D h y g σ + basisSGen (S := S) β D h p g)) = fun σ ↦
            (basisTkl β D h 0 1 g (σ ∘ e2) + basisTk β D h 0 g (σ ∘ e2) +
              basisTk β D h 1 g (σ ∘ e2) + basisTGen (S := S) β D h q g) *
            (if isT1 then basisTk β D h 0 g (σ ∘ e2) + basisTGen (S := S) β D h q g
             else basisSl β D h 0 g (σ ∘ e2) + basisSGen (S := S) β D h p g) *
            (if isT2 then basisTk β D h 1 g (σ ∘ e2) + basisTGen (S := S) β D h q g
             else basisSl β D h 1 g (σ ∘ e2) + basisSGen (S := S) β D h p g) from funext fun σ ↦ by
              rw [overlap_sub_eq_basis β D h q x y g σ]
              dsimp only [e2]; simp [basisTkl_def, basisTk_def, basisSl_def],
        quenchedExpect_reindex β D h g e2 (fun τ ↦
          (basisTkl β D h 0 1 g τ + basisTk β D h 0 g τ + basisTk β D h 1 g τ +
            basisTGen (S := S) β D h q g) *
          (if isT1 then basisTk β D h 0 g τ + basisTGen (S := S) β D h q g
           else basisSl β D h 0 g τ + basisSGen (S := S) β D h p g) *
          (if isT2 then basisTk β D h 1 g τ + basisTGen (S := S) β D h q g
           else basisSl β D h 1 g τ + basisSGen (S := S) β D h p g))]
    rw [hstep1, hstep2, ← quenchedExpect_const_mul]
    congr 1; ext τ; ring
  rw [hnu]
  simp only [isT1, isT2, decide_eq_true_eq]; ring

/-! ### 2. Unified Intersection Theorem and Appendix A.3 Lemmas -/

/-- Unified Appendix A.3 intersection evaluation for
`(R^-_{x, y} - targetOverlap x y) * ovMinusProd t` with error `O_N(|t| + 2)`. -/
theorem nu0_overlapMinus_sub_target_mul_ovMinusProd_st {S : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length)) {K : ℕ}
    (emb : Fin (0 + 2 * factors.length) ↪ Fin K) (x y : Fin K) :
    isOrderNO ((t.card : ℝ) + 2) (fun N ↦
      if hN : 1 ≤ N then
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin K → Config N S ↦
            (overlapMinus hN x y σ - targetOverlap S β D h x y) *
              ovMinusProd hN β D h factors t (σ ∘ emb)) -
          stInterCorrection S β D h N factors emb x y t
      else 0) := by
  classical
  let L := factors.length; let e := freshEmb 0 L; let r₁ := freshR1 0 L; let r₂ := freshR2 0 L
  have hlast := cor_last_spin_overlap_basis_mixed (S := S) (n := 0) (m := K) D h hβ0 hβ
    t (∅ : Finset (Fin L)) (fun _ ↦ e.trans emb) (fun v ↦ factors.get v)
    (fun v ↦ emb (r₁ v)) (fun v ↦ emb (r₂ v))
    (fun v _ ↦ emb.injective.ne (freshR1_ne_freshR2 v v))
    (fun v _ ⟨k, _⟩ ↦ Fin.elim0 k) (fun v _ ⟨k, _⟩ ↦ Fin.elim0 k)
    (fun _ ↦ e.trans emb) (fun v ↦ factors.get v) (fun v ↦ emb (r₁ v)) (fun v ↦ emb (r₂ v))
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    [(x, y)] [] (fun _ _ ↦ 1) 1 (fun _ _ _ ↦ by norm_num)
  have hcard : (([(x, y)].length + ([] : List (Fin K × Fin K)).length + t.card +
      (∅ : Finset (Fin L)).card : ℕ) + 1 : ℝ) = (t.card : ℝ) + 2 := by
    simp only [List.length_singleton, List.length_nil, Finset.card_empty, add_zero, Nat.cast_add,
      Nat.cast_one]
    ring
  rw [hcard] at hlast
  have hnu0_nu : isOrderNO ((t.card : ℝ) + 2) (fun N ↦ if hN : 1 ≤ N then
      nu0 (N := N) (S := S) hN β D h (fun σ : Fin K → Config N S ↦
          (overlapMinus hN x y σ - targetOverlap S β D h x y) *
            ovMinusProd hN β D h factors t (σ ∘ emb)) -
        nu (N := N) (S := S) β D h (fun σ : Fin K → Config N S ↦
          (overlap x y σ - targetOverlap S β D h x y) *
            ovProd β D h factors t (σ ∘ emb)) else 0) := by
    refine (isOrderNO_congr fun N hN ↦ ?_).mp hlast
    simp only [hN, ↓reduceDIte, List.length_singleton, Fin.prod_univ_one, List.length_nil,
      Fin.prod_univ_zero, Finset.prod_empty, one_mul, mul_one]
    rw [show ([(x, y)] : List _).get 0 = (x, y) from rfl]
    simp only [ovMinusProd_def, ovProd_def, L, e, r₁, r₂, basisOverlapFactorMinus_comp,
      basisOverlapFactor_comp]
  have hnu_st : isOrderNO ((t.card : ℝ) + 2) (fun N ↦ if 1 ≤ N then
      nu (N := N) (S := S) β D h (fun σ : Fin K → Config N S ↦
          (overlap x y σ - targetOverlap S β D h x y) * ovProd β D h factors t (σ ∘ emb)) -
        stInterCorrection S β D h N factors emb x y t else 0) := by
    by_cases hxy : x = y
    · subst hxy
      by_cases hne : (t.filter (fun w ↦ factorHits factors emb w x)).Nonempty
      · obtain ⟨u, hu_mem⟩ := hne
        have hu := (Finset.mem_filter.mp hu_mem).1
        have hux := (Finset.mem_filter.mp hu_mem).2
        have hx_eq : t.filter (fun w ↦ factorHits factors emb w x) = {u} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hu_mem, fun w hw ↦
            factorHits_eq_of_eq (Finset.mem_filter.mp hw).2 hux⟩
        refine (isOrderNO_congr fun N hN ↦ ?_).mp
          (nu_one_hit_diag D h hβ0 hβ factors t emb x hu hux)
        simp only [hN, ↓reduceIte]
        rw [stInterCorrection_def]; simp only [↓reduceIte, hx_eq, Finset.sum_singleton]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hx0 : ∀ u ∈ t, ¬ factorHits factors emb u x := fun u hu hux ↦ by
          have : u ∈ t.filter (fun w ↦ factorHits factors emb w x) :=
            Finset.mem_filter.mpr ⟨hu, hux⟩
          rw [hne] at this; simp at this
        refine (isOrderNO_congr fun N hN ↦ ?_).mpr (isOrderNO_zero ((t.card : ℝ) + 2))
        simp only [hN, ↓reduceIte]
        rw [stInterCorrection_def, nu_zero_hit β D h factors t emb x x hx0 hx0]
        simp only [↓reduceIte, hne, Finset.sum_empty, add_zero, sub_self]
    · by_cases hboth : ∃ u ∈ t, factorHits factors emb u x ∧ factorHits factors emb u y
      · obtain ⟨u, hu, hux, huy⟩ := hboth
        refine (isOrderNO_congr fun N hN ↦ ?_).mp
          (nu_one_hit_same_offdiag D h hβ0 hβ factors t emb hxy hu hux huy)
        simp only [hN, ↓reduceIte]
        have h_ex : ∃ w ∈ t, factorHits factors emb w x ∧ factorHits factors emb w y :=
          ⟨u, hu, hux, huy⟩
        rw [stInterCorrection_def]; simp only [hxy, ↓reduceIte, h_ex]
      · have hno_both : ∀ u ∈ t, factorHits factors emb u x → ¬ factorHits factors emb u y :=
          fun u hu hux huy ↦ hboth ⟨u, hu, hux, huy⟩
        by_cases hnx : (t.filter (fun w ↦ factorHits factors emb w x)).Nonempty <;>
          by_cases hny : (t.filter (fun w ↦ factorHits factors emb w y)).Nonempty
        · obtain ⟨u₁, hu₁_mem⟩ := hnx; obtain ⟨u₂, hu₂_mem⟩ := hny
          have hu₁ := (Finset.mem_filter.mp hu₁_mem).1
          have hu₁x := (Finset.mem_filter.mp hu₁_mem).2
          have hu₂ := (Finset.mem_filter.mp hu₂_mem).1
          have hu₂y := (Finset.mem_filter.mp hu₂_mem).2
          have hu₁₂ : u₁ ≠ u₂ := fun h0 ↦ hno_both u₁ hu₁ hu₁x (h0 ▸ hu₂y)
          have hx_eq : t.filter (fun w ↦ factorHits factors emb w x) = {u₁} :=
            Finset.eq_singleton_iff_unique_mem.mpr ⟨hu₁_mem, fun w hw ↦
              factorHits_eq_of_eq (Finset.mem_filter.mp hw).2 hu₁x⟩
          have hy_eq : t.filter (fun w ↦ factorHits factors emb w y) = {u₂} :=
            Finset.eq_singleton_iff_unique_mem.mpr ⟨hu₂_mem, fun w hw ↦
              factorHits_eq_of_eq (Finset.mem_filter.mp hw).2 hu₂y⟩
          refine (isOrderNO_congr fun N hN ↦ ?_).mp
            (nu_two_hits_offdiag D h hβ0 hβ factors t emb hxy hu₁ hu₂ hu₁₂ hu₁x
              (hno_both u₁ hu₁ hu₁x) hu₂y fun h0 ↦ hno_both u₂ hu₂ h0 hu₂y)
          simp only [hN, ↓reduceIte, targetOverlap_of_ne S β D h hxy]
          rw [stInterCorrection_def]; simp only [hxy, ↓reduceIte, hboth, hx_eq, hy_eq,
            Finset.sum_singleton]
        · obtain ⟨u, hu_mem⟩ := hnx
          rw [Finset.not_nonempty_iff_eq_empty] at hny
          have hu := (Finset.mem_filter.mp hu_mem).1
          have hux := (Finset.mem_filter.mp hu_mem).2
          have hx_eq : t.filter (fun w ↦ factorHits factors emb w x) = {u} :=
            Finset.eq_singleton_iff_unique_mem.mpr ⟨hu_mem, fun w hw ↦
              factorHits_eq_of_eq (Finset.mem_filter.mp hw).2 hux⟩
          have hr1 : ∀ v ∈ t, v ≠ u → ¬ factorHits factors emb v x :=
            fun v _ hne h0 ↦ hne (factorHits_eq_of_eq h0 hux)
          have hr2 : ∀ v ∈ t, v ≠ u → ¬ factorHits factors emb v y := fun v hv _ h0 ↦ by
            have : v ∈ t.filter (fun w ↦ factorHits factors emb w y) :=
              Finset.mem_filter.mpr ⟨hv, h0⟩
            rw [hny] at this; simp at this
          refine (isOrderNO_congr fun N hN ↦ ?_).mp
            (nu_one_hit_offdiag D h hβ0 hβ factors t emb hxy hu hux (hno_both u hu hux) hr1 hr2)
          simp only [hN, ↓reduceIte, targetOverlap_of_ne S β D h hxy]
          rw [stInterCorrection_def]
          simp only [hxy, ↓reduceIte, hboth, hx_eq, hny, Finset.sum_singleton, Finset.sum_empty,
            add_zero]
        · rw [Finset.not_nonempty_iff_eq_empty] at hnx
          obtain ⟨u, hu_mem⟩ := hny
          have hu := (Finset.mem_filter.mp hu_mem).1
          have huy := (Finset.mem_filter.mp hu_mem).2
          have hy_eq : t.filter (fun w ↦ factorHits factors emb w y) = {u} :=
            Finset.eq_singleton_iff_unique_mem.mpr ⟨hu_mem, fun w hw ↦
              factorHits_eq_of_eq (Finset.mem_filter.mp hw).2 huy⟩
          have hr1 : ∀ v ∈ t, v ≠ u → ¬ factorHits factors emb v y :=
            fun v _ hne h0 ↦ hne (factorHits_eq_of_eq h0 huy)
          have hr2 : ∀ v ∈ t, v ≠ u → ¬ factorHits factors emb v x := fun v hv _ h0 ↦ by
            have : v ∈ t.filter (fun w ↦ factorHits factors emb w x) :=
              Finset.mem_filter.mpr ⟨hv, h0⟩
            rw [hnx] at this; simp at this
          refine (isOrderNO_congr fun N hN ↦ ?_).mp
            (nu_one_hit_offdiag D h hβ0 hβ factors t emb (Ne.symm hxy) hu huy
              (fun h0 ↦ hno_both u hu h0 huy) hr1 hr2)
          simp only [hN, ↓reduceIte, targetOverlap_of_ne S β D h hxy]
          rw [stInterCorrection_def]
          simp only [hxy, ↓reduceIte, hboth, hnx, hy_eq, Finset.sum_empty, Finset.sum_singleton,
            add_zero]
          simp_rw [overlap_comm y x]
        · rw [Finset.not_nonempty_iff_eq_empty] at hnx hny
          have hx0 : ∀ u ∈ t, ¬ factorHits factors emb u x := fun u hu h0 ↦ by
            have : u ∈ t.filter (fun w ↦ factorHits factors emb w x) :=
              Finset.mem_filter.mpr ⟨hu, h0⟩
            rw [hnx] at this; simp at this
          have hy0 : ∀ u ∈ t, ¬ factorHits factors emb u y := fun u hu h0 ↦ by
            have : u ∈ t.filter (fun w ↦ factorHits factors emb w y) :=
              Finset.mem_filter.mpr ⟨hu, h0⟩
            rw [hny] at this; simp at this
          refine (isOrderNO_congr fun N hN ↦ ?_).mpr (isOrderNO_zero ((t.card : ℝ) + 2))
          simp only [hN, ↓reduceIte]
          rw [stInterCorrection_def, nu_zero_hit β D h factors t emb x y hx0 hy0]
          simp only [hxy, ↓reduceIte, hboth, hnx, hny, Finset.sum_empty, add_zero, sub_self]
  refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_add hnu0_nu hnu_st)
  simp only [hN, ↓reduceDIte, ↓reduceIte]; ring

/-- Appendix A.3 (`\label{lem: T terms intersections}`, lines 2522–2542): off-diagonal `(x ≠ y)`
trichotomy for `nu0 ((R^-_{x, y} - q) * ovMinusProd t)` up to `O_N(|t| + 2)`, covering zero
intersections, one factor hitting one endpoint, and two distinct factors hitting `x` and `y`. -/
theorem lem_T_terms_intersections {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length)) {K : ℕ}
    (emb : Fin (0 + 2 * factors.length) ↪ Fin K) {x y : Fin K} (hxy : x ≠ y) :
    let cT := countT factors t; let cS := countS factors t
    let singleTerm : Fin factors.length → ℕ → ℝ := fun u N ↦
      if factors.get u = .t then scaledVarA1 N S β D h * nuST N S β D h (cT - 1) cS
      else scaledCovC1 N S β D h * nuST N S β D h cT (cS - 1)
    ((∀ u ∈ t, ¬ factorHits factors emb u x ∧ ¬ factorHits factors emb u y) →
      isOrderNO ((t.card : ℝ) + 2) (fun N ↦ if hN : 1 ≤ N then
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin K → Config N S ↦
            (overlapMinus hN x y σ - fixedPointQ S β D h) *
              ovMinusProd hN β D h factors t (σ ∘ emb)) -
          nuST N S β D h (cT + 1) cS else 0)) ∧
    (∀ u ∈ t, factorHits factors emb u x → ¬ factorHits factors emb u y →
      (∀ v ∈ t, v ≠ u → ¬ factorHits factors emb v y) →
      isOrderNO ((t.card : ℝ) + 2) (fun N ↦ if hN : 1 ≤ N then
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin K → Config N S ↦
            (overlapMinus hN x y σ - fixedPointQ S β D h) *
              ovMinusProd hN β D h factors t (σ ∘ emb)) -
          (nuST N S β D h (cT + 1) cS + singleTerm u N) else 0)) ∧
    (∀ u₁ ∈ t, ∀ u₂ ∈ t, u₁ ≠ u₂ →
      factorHits factors emb u₁ x → ¬ factorHits factors emb u₁ y →
      factorHits factors emb u₂ y → ¬ factorHits factors emb u₂ x →
      isOrderNO ((t.card : ℝ) + 2) (fun N ↦ if hN : 1 ≤ N then
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin K → Config N S ↦
            (overlapMinus hN x y σ - fixedPointQ S β D h) *
              ovMinusProd hN β D h factors t (σ ∘ emb)) -
          (nuST N S β D h (cT + 1) cS + singleTerm u₁ N + singleTerm u₂ N) else 0)) := by
  classical
  dsimp only
  refine ⟨fun hnone ↦ ?_, fun u hu hux huy hresty ↦ ?_,
    fun u₁ hu₁ u₂ hu₂ hu₁₂ hu₁x hu₁y hu₂y hu₂x ↦ ?_⟩
  · have hmain := nu0_overlapMinus_sub_target_mul_ovMinusProd_st D h hβ0 hβ factors t emb x y
    refine (isOrderNO_congr fun N hN ↦ ?_).mp hmain
    have hfx : t.filter (fun w ↦ factorHits factors emb w x) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun w hw ↦ (hnone w hw).1
    have hfy : t.filter (fun w ↦ factorHits factors emb w y) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun w hw ↦ (hnone w hw).2
    have hboth : ¬ ∃ u ∈ t, factorHits factors emb u x ∧ factorHits factors emb u y :=
      fun ⟨w, hw, hwx, _⟩ ↦ (hnone w hw).1 hwx
    simp only [hN, ↓reduceDIte, targetOverlap_of_ne S β D h hxy]
    rw [stInterCorrection_def]
    simp only [hxy, ↓reduceIte, hboth, hfx, hfy, Finset.sum_empty, add_zero]
  · have hmain := nu0_overlapMinus_sub_target_mul_ovMinusProd_st D h hβ0 hβ factors t emb x y
    refine (isOrderNO_congr fun N hN ↦ ?_).mp hmain
    have hfx : t.filter (fun w ↦ factorHits factors emb w x) = {u} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hu, hux⟩, fun w hw ↦
        factorHits_eq_of_eq (Finset.mem_filter.mp hw).2 hux⟩
    have hfy : t.filter (fun w ↦ factorHits factors emb w y) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun w hw ↦ by
        by_cases hwu : w = u
        · exact hwu ▸ huy
        · exact hresty w hw hwu
    have hboth : ¬ ∃ w ∈ t, factorHits factors emb w x ∧ factorHits factors emb w y :=
      fun ⟨w, _, hwx, hwy⟩ ↦ by rw [factorHits_eq_of_eq hwx hux] at hwy; exact huy hwy
    simp only [hN, ↓reduceDIte, targetOverlap_of_ne S β D h hxy]
    rw [stInterCorrection_def]
    simp only [hxy, ↓reduceIte, hboth, hfx, hfy, Finset.sum_singleton, Finset.sum_empty, add_zero]
  · have hmain := nu0_overlapMinus_sub_target_mul_ovMinusProd_st D h hβ0 hβ factors t emb x y
    refine (isOrderNO_congr fun N hN ↦ ?_).mp hmain
    have hfx : t.filter (fun w ↦ factorHits factors emb w x) = {u₁} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hu₁, hu₁x⟩, fun w hw ↦
        factorHits_eq_of_eq (Finset.mem_filter.mp hw).2 hu₁x⟩
    have hfy : t.filter (fun w ↦ factorHits factors emb w y) = {u₂} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hu₂, hu₂y⟩, fun w hw ↦
        factorHits_eq_of_eq (Finset.mem_filter.mp hw).2 hu₂y⟩
    have hboth : ¬ ∃ w ∈ t, factorHits factors emb w x ∧ factorHits factors emb w y :=
      fun ⟨w, _, hwx, hwy⟩ ↦ hu₁₂ ((factorHits_eq_of_eq hwx hu₁x).symm.trans
        (factorHits_eq_of_eq hwy hu₂y))
    simp only [hN, ↓reduceDIte, targetOverlap_of_ne S β D h hxy]
    rw [stInterCorrection_def]
    simp only [hxy, ↓reduceIte, hboth, hfx, hfy, Finset.sum_singleton]

/-- Appendix A.3 (`\label{lem: S term intersections}`, lines 2544–2557): diagonal `(x = y)`
dichotomy for `nu0 ((R^-_{x, x} - p) * ovMinusProd t)` up to `O_N(|t| + 2)`, covering zero
intersections and one factor hitting `x`. -/
theorem lem_S_term_intersections {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx 0)) (t : Finset (Fin factors.length)) {K : ℕ}
    (emb : Fin (0 + 2 * factors.length) ↪ Fin K) (x : Fin K) :
    let cT := countT factors t; let cS := countS factors t
    ((∀ u ∈ t, ¬ factorHits factors emb u x) →
      isOrderNO ((t.card : ℝ) + 2) (fun N ↦ if hN : 1 ≤ N then
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin K → Config N S ↦
            (overlapMinus hN x x σ - fixedPointP S β D h) *
              ovMinusProd hN β D h factors t (σ ∘ emb)) -
          nuST N S β D h cT (cS + 1) else 0)) ∧
    (∀ u ∈ t, factorHits factors emb u x →
      isOrderNO ((t.card : ℝ) + 2) (fun N ↦ if hN : 1 ≤ N then
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin K → Config N S ↦
            (overlapMinus hN x x σ - fixedPointP S β D h) *
              ovMinusProd hN β D h factors t (σ ∘ emb)) -
          (nuST N S β D h cT (cS + 1) +
            if factors.get u = .t then scaledCovC1 N S β D h * nuST N S β D h (cT - 1) cS
            else scaledVarB1 N S β D h * nuST N S β D h cT (cS - 1)) else 0)) := by
  classical
  dsimp only
  refine ⟨fun hnone ↦ ?_, fun u hu hux ↦ ?_⟩
  · have hmain := nu0_overlapMinus_sub_target_mul_ovMinusProd_st D h hβ0 hβ factors t emb x x
    refine (isOrderNO_congr fun N hN ↦ ?_).mp hmain
    have hfx : t.filter (fun w ↦ factorHits factors emb w x) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun w hw ↦ hnone w hw
    simp only [hN, ↓reduceDIte, targetOverlap_self]
    rw [stInterCorrection_def]; simp only [↓reduceIte, hfx, Finset.sum_empty, add_zero]
  · have hmain := nu0_overlapMinus_sub_target_mul_ovMinusProd_st D h hβ0 hβ factors t emb x x
    refine (isOrderNO_congr fun N hN ↦ ?_).mp hmain
    have hfx : t.filter (fun w ↦ factorHits factors emb w x) = {u} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hu, hux⟩, fun w hw ↦
        factorHits_eq_of_eq (Finset.mem_filter.mp hw).2 hux⟩
    simp only [hN, ↓reduceDIte, targetOverlap_self]
    rw [stInterCorrection_def]; simp only [↓reduceIte, hfx, Finset.sum_singleton]

end Papers.arxiv_2312_15774
