/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soroosh Shafiee, Fatma Kılınç-Karzan,
   "Constrained Optimization of Rank-One Functions with Indicator Variables", arXiv:2303.18158
   (v1), https://arxiv.org/abs/2303.18158. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18158.RankOneSignConstrainedAux

/-!
# Closed Convex Hulls of Sign-Constrained Rank-One Mixed-Binary Sets (`arxiv-2303.18158`)

This module formalizes the main closed convex hull characterization for rank-one convex functions
with sign-constrained continuous variables and pairwise co-occurring binary indicators from
Section 3.3 of Soroosh Shafiee and Fatma Kılınç-Karzan (`sections/`),
building on the recession-direction lemma, lifted auxiliary sets, and convex-hull lifting in
`Papers.arxiv_2303_18158.RankOneSignConstrainedAux`:

1. **Closed convex hull of the lifted set**: computes
   `closure (convexHull ℝ (rankOneSignHat I Z a h))` by reducing to the conic mixed-binary
   description `closure_convexHull_auxSetW`.
2. **Closedness and slice approximation**: establishes closedness of the linear projection via
   `Convex.isClosed_linear_image` and proves the reverse slice-closure inclusion across the three
   exhaustive regimes ($\mathcal{I} \ne \mathrm{univ}$, mixed signs in $a$, and uniform sign in $a$
   with $\mathcal{I} = \mathrm{univ}$).
3. **Main theorem and witness**: characterizes the closed convex hull of
   `rankOneSet (signConstrainedSpace I) Z a h` in terms of `closedPerspective h` and
   `convexHull ℝ (omegaSet Z)`
   (`Papers.arxiv_2303_18158.closure_convexHull_rankOneSet_of_signConstrained`), together with a
   concrete non-vacuity witness on `Fin 2`
   (`Papers.arxiv_2303_18158.exists_signConstrained_rankOne_witness`).

## Main declarations

* `Papers.arxiv_2303_18158.closure_convexHull_rankOneSet_of_signConstrained`: closed convex hull
  description of the sign-constrained rank-one mixed-binary epigraph set.
* `Papers.arxiv_2303_18158.exists_signConstrained_rankOne_witness`: concrete non-vacuity witness
  on `Fin 2` with `h(x) = x^2` and `Z = binaryCube (Fin 2)`.

## Source correspondence

Read against `sections/application.tex` (ll. 408–664):
* `\label{asmp:nonnegative}` (ll. 417–420): hypotheses of the main theorem.
* `\label{thm:nonnegative}` (ll. 429–442, 595–662):
  `Papers.arxiv_2303_18158.closure_convexHull_rankOneSet_of_signConstrained`.
* Remark 3 (`\label{rmk:han}`, `application.tex:444-449`): commentary comparing the $2d$-variable
  extended formulation of `\label{thm:nonnegative}` via $\Omega(\mathcal{Z})$ with earlier
  unconstrained Fourier–Motzkin formulations (no standalone formal claim beyond
  `\label{thm:nonnegative}`).

## Formalization Notes

1. `sections/application.tex` (l. 631, proof of `\label{thm:nonnegative}`): applies the
   relative-interior slice-closure lemma to the slice $a^\top x = a^\top s$,
   claiming the relative-interior qualification holds automatically. When $\mathcal{I} = [d]$ and
   all entries of $a$ have the same sign, every point of $\mathrm{conv}(\widehat{\mathcal{T}})$
   satisfies $0 \le s_i \le x_i$, so the slice $a^\top x = a^\top s$ forces $x = s$ and lies
   strictly on the boundary of $\mathrm{conv}(\widehat{\mathcal{T}})$, missing its relative
   interior. The theorem statement remains true unconditionally: we prove closedness directly via
   `Convex.isClosed_linear_image` and obtain the reverse inclusion by direct sequence approximation
   splitting into the three exhaustive regimes ($\mathcal{I} \ne \mathrm{univ}$, mixed signs in
   $a$, and uniform sign in $a$ with $\mathcal{I} = \mathrm{univ}$).
-/

public section
noncomputable section

namespace Papers.arxiv_2303_18158

open Filter Set Topology
open scoped BigOperators

/-! ### Closed Convex Hull of `rankOneSignHat` and Main Theorem -/

section MainTheorem

private def rankOneSignHatPi {ι : Type*} (a : ι → ℝ) (i : ι) : (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun p := a i * p.1
  map_add' p₁ p₂ := by change a i * (p₁.1 + p₂.1) = a i * p₁.1 + a i * p₂.1; ring
  map_smul' c p := by change a i * (c * p.1) = c * (a i * p.1); ring

private def rankOneSignHatConeMap {ι : Type*} (_ : ι) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun p := (p.1, p.2, p.2 - p.1)
  map_add' p₁ p₂ := Prod.ext rfl (Prod.ext rfl (by
    change (p₁.2 + p₂.2) - (p₁.1 + p₂.1) = (p₁.2 - p₁.1) + (p₂.2 - p₂.1); ring))
  map_smul' c p := Prod.ext rfl (Prod.ext rfl (by
    change c * p.2 - c * p.1 = c * (p.2 - p.1); ring))

private def rankOneSignHatCone {ι : Type*} (I : Set ι) (i : ι) :
    PointedCone ℝ (ℝ × ℝ × ℝ) := by
  classical
  exact if i ∈ I then
    { carrier := {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2}
      zero_mem' := ⟨le_rfl, le_rfl, le_rfl⟩
      add_mem' := fun hp hq ↦ ⟨add_nonneg hp.1 hq.1, add_nonneg hp.2.1 hq.2.1,
        add_nonneg hp.2.2 hq.2.2⟩
      smul_mem' := fun c _ hp ↦ ⟨mul_nonneg c.2 hp.1, mul_nonneg c.2 hp.2.1,
        mul_nonneg c.2 hp.2.2⟩ }
  else ⊤

private def rankOneSignHatDelta {ι : Type*} [Fintype ι] (Z : Set (ι → ℝ)) : Set (ι ⊕ ι → ℝ) :=
  {δ | (fun i ↦ δ (Sum.inl i), fun i ↦ δ (Sum.inr i)) ∈ omegaSet Z}

private def rankOneSignHatEquiv (ι : Type*) :
    ((ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) ≃L[ℝ]
      ((Π _ : ι, ℝ × ℝ) × (ι → ℝ) × (ι ⊕ ι → ℝ)) where
  toFun q := (fun i ↦ (q.2.2.1 i, q.1 i), q.2.2.2.2, Sum.elim q.2.2.2.1 q.2.1)
  invFun p := (fun i ↦ (p.1 i).2, fun i ↦ p.2.2 (Sum.inr i),
    fun i ↦ (p.1 i).1, fun i ↦ p.2.2 (Sum.inl i), p.2.1)
  left_inv _ := rfl
  right_inv := fun ⟨_, _, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (by ext (i | i) <;> rfl))
  map_add' _ _ := Prod.ext rfl (Prod.ext rfl (by ext (i | i) <;> rfl))
  map_smul' _ _ := Prod.ext rfl (Prod.ext rfl (by ext (i | i) <;> rfl))
  continuous_toFun := by
    refine Continuous.prodMk (continuous_pi fun _ ↦ by fun_prop)
      (Continuous.prodMk (by fun_prop) (continuous_pi fun k ↦ ?_))
    rcases k with i | i <;> exact (continuous_apply i).comp (by fun_prop)
  continuous_invFun := by
    refine Continuous.prodMk (continuous_pi fun _ ↦ by fun_prop)
      (Continuous.prodMk (continuous_pi fun _ ↦ by fun_prop)
        (Continuous.prodMk (continuous_pi fun _ ↦ by fun_prop)
          (Continuous.prodMk (continuous_pi fun _ ↦ by fun_prop) (by fun_prop))))

private lemma rankOneSignHat_auxSetW_equiv {ι : Type*} [Fintype ι]
    (I : Set ι) {Z : Set (ι → ℝ)} (hZ_sub : Z ⊆ binaryCube ι)
    (hZ_pair : ∀ i j : ι, ∃ z ∈ Z, z i = 1 ∧ z j = 1)
    {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) (h : ℝ → EReal) :
    (∀ i, IsClosed (rankOneSignHatCone I i : Set (ℝ × ℝ × ℝ))) ∧
      rankOneSignHatDelta Z ⊆ binaryCube (ι ⊕ ι) ∧
      (∀ i : ι, ∃ δ ∈ rankOneSignHatDelta Z, δ (Sum.inl i) = 1) ∧
      (∀ w z : ι → ℝ, Sum.elim w z ∈ convexHull ℝ (rankOneSignHatDelta Z) ↔
        (w, z) ∈ convexHull ℝ (omegaSet Z)) ∧
      (rankOneSignHatEquiv ι '' rankOneSignHat I Z a h =
        auxSetW Sum.inl (rankOneSignHatPi a) rankOneSignHatConeMap (rankOneSignHatCone I)
          (fun _ ↦ h) (rankOneSignHatDelta Z)) ∧
      (∀ s x : ι → ℝ, (∀ i, (s i, x i, x i - s i) ∈ rankOneSignHatCone I i) ↔
        x ∈ signConstrainedSpace I ∧ s ∈ signConstrainedSpace I ∧ ∀ i ∈ I, s i ≤ x i) := by
  classical
  have hC_closed : ∀ i, IsClosed (rankOneSignHatCone I i : Set (ℝ × ℝ × ℝ)) := fun i ↦ by
    by_cases hi : i ∈ I
    · simp only [rankOneSignHatCone, hi, ↓reduceIte]
      change IsClosed {q : ℝ × ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2}
      exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
          (isClosed_le continuous_const (continuous_snd.comp continuous_snd)))
    · simp [rankOneSignHatCone, hi]
  have hΔ_sub : rankOneSignHatDelta Z ⊆ binaryCube (ι ⊕ ι) := by
    intro δ hδ
    obtain ⟨hw, hz, -, -⟩ := mem_omegaSet_iff.mp hδ
    rw [mem_binaryCube_iff]
    rintro (i | i)
    · exact hw i
    · exact mem_binaryCube_iff.mp (hZ_sub hz) i
  have hΔ_act : ∀ i : ι, ∃ δ ∈ rankOneSignHatDelta Z, δ (Sum.inl i) = 1 := fun i ↦ by
    obtain ⟨z, hz, hzi, -⟩ := hZ_pair i i
    refine ⟨Sum.elim (Pi.single i (1 : ℝ)) z, ?_, by simp⟩
    refine mem_omegaSet_iff.mpr
      ⟨fun j ↦ by by_cases hji : j = i <;> simp [hji], hz, by simp, fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simp [hzi]
    · simp only [Sum.elim_inl, Sum.elim_inr, Pi.single_eq_of_ne hji]
      rcases mem_binaryCube_iff.mp (hZ_sub hz) j with h0 | h1 <;> linarith
  let fΩ : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] (ι ⊕ ι → ℝ) :=
    { toFun := fun q ↦ Sum.elim q.1 q.2
      map_add' := fun _ _ ↦ by ext (i | i) <;> rfl
      map_smul' := fun _ _ ↦ by ext (i | i) <;> rfl }
  have hfΩ_inj : Function.Injective fΩ := fun _ _ hp ↦
    Prod.ext (funext fun i ↦ congrFun hp (Sum.inl i)) (funext fun i ↦ congrFun hp (Sum.inr i))
  have hΔ_img : rankOneSignHatDelta Z = fΩ '' omegaSet Z := by
    ext δ
    exact ⟨fun hδ ↦ ⟨(fun i ↦ δ (Sum.inl i), fun i ↦ δ (Sum.inr i)), hδ,
      by ext (i | i) <;> rfl⟩, fun ⟨⟨_, _⟩, hq, heq⟩ ↦ heq ▸ hq⟩
  have hconv_Δ : ∀ w z : ι → ℝ,
      Sum.elim w z ∈ convexHull ℝ (rankOneSignHatDelta Z) ↔
        (w, z) ∈ convexHull ℝ (omegaSet Z) := fun w z ↦ by
    rw [hΔ_img, ← fΩ.image_convexHull]
    exact ⟨fun ⟨q, hq, heq⟩ ↦ (hfΩ_inj (by exact heq : fΩ q = fΩ (w, z))) ▸ hq,
      fun hq ↦ ⟨(w, z), hq, rfl⟩⟩
  have hcone_iff : ∀ s x : ι → ℝ, (∀ i, (s i, x i, x i - s i) ∈ rankOneSignHatCone I i) ↔
      x ∈ signConstrainedSpace I ∧ s ∈ signConstrainedSpace I ∧ ∀ i ∈ I, s i ≤ x i := by
    intro s x
    refine ⟨fun hC ↦ ⟨mem_signConstrainedSpace_iff.mpr fun i hi ↦ ?_,
        mem_signConstrainedSpace_iff.mpr fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨hx, hs, hsle⟩ i ↦ ?_⟩
    · have hCi := hC i; simp only [rankOneSignHatCone, hi, ↓reduceIte] at hCi; exact hCi.2.1
    · have hCi := hC i; simp only [rankOneSignHatCone, hi, ↓reduceIte] at hCi; exact hCi.1
    · have hCi := hC i
      simp only [rankOneSignHatCone, hi, ↓reduceIte] at hCi
      exact sub_nonneg.mp hCi.2.2
    · by_cases hi : i ∈ I
      · simp only [rankOneSignHatCone, hi, ↓reduceIte]
        exact ⟨mem_signConstrainedSpace_iff.mp hs i hi,
          mem_signConstrainedSpace_iff.mp hx i hi, sub_nonneg.mpr (hsle i hi)⟩
      · simp [rankOneSignHatCone, hi]
  have he_img : rankOneSignHatEquiv ι '' rankOneSignHat I Z a h =
      auxSetW Sum.inl (rankOneSignHatPi a) rankOneSignHatConeMap (rankOneSignHatCone I)
        (fun _ ↦ h) (rankOneSignHatDelta Z) := by
    let e := rankOneSignHatEquiv ι
    ext p
    have hmem_e : p ∈ e '' rankOneSignHat I Z a h ↔ e.symm p ∈ rankOneSignHat I Z a h :=
      ⟨fun ⟨q, hq, hqe⟩ ↦ hqe ▸ (e.symm_apply_apply q).symm ▸ hq,
        fun hp ↦ ⟨e.symm p, hp, e.apply_symm_apply p⟩⟩
    rw [hmem_e, mem_rankOneSignHat_iff, mem_auxSetW_iff]
    constructor
    · rintro ⟨hx, hs, hht, hcomp, homega, hsle⟩
      refine ⟨homega, hht, fun i ↦ ?_, (hcone_iff _ _).mpr ⟨hx, hs, hsle⟩⟩
      change a i * (p.1 i).1 * (1 - p.2.2 (Sum.inl i)) = 0
      have hi : (p.1 i).1 * (1 - p.2.2 (Sum.inl i)) = 0 := hcomp i
      rw [mul_assoc, hi, mul_zero]
    · rintro ⟨hδ, hht, hcomp, hC⟩
      obtain ⟨hx, hs, hsle⟩ := (hcone_iff _ _).mp hC
      refine ⟨hx, hs, hht, fun i ↦ ?_, hδ, hsle⟩
      have hci : a i * (p.1 i).1 * (1 - p.2.2 (Sum.inl i)) = 0 := hcomp i
      rw [mul_assoc] at hci
      exact (mul_eq_zero.mp hci).resolve_left (ha i)
  exact ⟨hC_closed, hΔ_sub, hΔ_act, hconv_Δ, he_img, hcone_iff⟩

private lemma closure_convexHull_rankOneSignHat {ι : Type*} [Fintype ι]
    (I : Set ι) {Z : Set (ι → ℝ)} (hZ_sub : Z ⊆ binaryCube ι)
    (hZ_pair : ∀ i j : ι, ∃ z ∈ Z, z i = 1 ∧ z j = 1)
    {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) {h : ℝ → EReal}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ (realEpigraph h)) (hh0 : h 0 = 0) :
    closure (convexHull ℝ (rankOneSignHat I Z a h)) =
      {q : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) |
        q.1 ∈ signConstrainedSpace I ∧ q.2.2.1 ∈ signConstrainedSpace I ∧
        (∀ i, closedPerspective h (a i * q.2.2.1 i, q.2.2.2.1 i) ≤ (q.2.2.2.2 i : EReal)) ∧
        (q.2.2.2.1, q.2.1) ∈ convexHull ℝ (omegaSet Z) ∧
        ∀ i ∈ I, q.2.2.1 i ≤ q.1 i} := by
  classical
  let e := rankOneSignHatEquiv ι
  obtain ⟨hC_closed, hΔ_sub, hΔ_act, hconv_Δ, he_img, hcone_iff⟩ :=
    rankOneSignHat_auxSetW_equiv I hZ_sub hZ_pair ha h
  have himg_cl : e '' closure (convexHull ℝ (rankOneSignHat I Z a h)) =
      closure (convexHull ℝ (auxSetW Sum.inl (rankOneSignHatPi a) rankOneSignHatConeMap
        (rankOneSignHatCone I) (fun _ ↦ h) (rankOneSignHatDelta Z))) := by
    rw [show (e : _ → _) = e.toHomeomorph from rfl, e.toHomeomorph.image_closure,
      show (e.toHomeomorph : _ → _) = e.toLinearEquiv.toLinearMap from rfl,
      LinearMap.image_convexHull,
      show (e.toLinearEquiv.toLinearMap : _ → _) = e from rfl, he_img]
  ext q
  rw [← e.injective.mem_set_image, himg_cl,
    closure_convexHull_auxSetW Sum.inl (rankOneSignHatPi a) rankOneSignHatConeMap
      (rankOneSignHatCone I) hC_closed (fun _ ↦ hh) (fun _ ↦ hlsc)
      (fun _ ↦ hconv) (fun _ ↦ hh0) hΔ_sub hΔ_act]
  simp only [Set.mem_ofPred_eq]
  change (Sum.elim q.2.2.2.1 q.2.1 ∈ convexHull ℝ (rankOneSignHatDelta Z) ∧
      (∀ i, closedPerspective h (a i * q.2.2.1 i, q.2.2.2.1 i) ≤ (q.2.2.2.2 i : EReal)) ∧
      ∀ i, (q.2.2.1 i, q.1 i, q.1 i - q.2.2.1 i) ∈ rankOneSignHatCone I i) ↔ _
  rw [hconv_Δ, hcone_iff]
  tauto

private lemma recessionCone_rankOneSignSlice_ker_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {I : Set ι} {Z : Set (ι → ℝ)} (hZ_sub : Z ⊆ binaryCube ι)
    (hZ_pair : ∀ i j : ι, ∃ z ∈ Z, z i = 1 ∧ z j = 1)
    {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) {h : ℝ → EReal}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ (realEpigraph h)) (hh0 : h 0 = 0) (hnonlin : ¬ IsLinearEReal h) :
    let C : Set (ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) :=
      {η | η.2 ∈ closure (convexHull ℝ (rankOneSignHat I Z a h)) ∧
        ∑ i, η.2.2.2.2.2 i = η.1 ∧ ∑ i, a i * η.2.2.2.1 i = ∑ i, a i * η.2.1 i}
    ∀ η ∈ Set.recessionCone ℝ C, (η.1, η.2.1, η.2.2.1) = (0 : ℝ × (ι → ℝ) × (ι → ℝ)) →
      η = 0 := by
  classical
  intro C ⟨τ, x, z, s, w, t⟩ hrec hA0
  have hcl_hat := closure_convexHull_rankOneSignHat I hZ_sub hZ_pair ha hh hlsc hconv hh0
  have hτ0 : τ = 0 := congrArg Prod.fst hA0
  have hx0 : x = 0 := congrArg (fun q ↦ q.2.1) hA0
  have hz0 : z = 0 := congrArg (fun q ↦ q.2.2) hA0
  subst hτ0; subst hx0; subst hz0
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨z₀, hz₀_mem, -, -⟩ := hZ_pair i₀ i₀
  have hbase : ((0 : ℝ), (0 : ι → ℝ), z₀, (0 : ι → ℝ), (0 : ι → ℝ), (0 : ι → ℝ)) ∈ C := by
    refine ⟨subset_closure (subset_convexHull ℝ (rankOneSignHat I Z a h) ?_), by simp, by simp⟩
    rw [mem_rankOneSignHat_iff]
    refine ⟨zero_mem_signConstrainedSpace I, zero_mem_signConstrainedSpace I,
      fun _ ↦ by simp [hh0], fun _ ↦ by simp,
      mem_omegaSet_iff.mpr ⟨fun _ ↦ .inl rfl, hz₀_mem, by simp, fun i ↦ ?_⟩, fun _ _ ↦ le_rfl⟩
    change (0 : ℝ) ≤ z₀ i
    rcases mem_binaryCube_iff.mp (hZ_sub hz₀_mem) i with h0 | h1 <;> linarith
  have hw0 : w = 0 := by
    ext i
    have hsub_box : convexHull ℝ (omegaSet Z) ⊆
        {q : (ι → ℝ) × (ι → ℝ) | ∀ j, 0 ≤ q.1 j ∧ q.1 j ≤ 1} :=
      convexHull_min (fun q hq j ↦ by rcases (mem_omegaSet_iff.mp hq).1 j with h | h <;> simp [h])
        fun _ hq₁ _ hq₂ c d hc hd _ j ↦ by
          simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact ⟨add_nonneg (mul_nonneg hc (hq₁ j).1) (mul_nonneg hd (hq₂ j).1),
            by nlinarith [(hq₁ j).2, (hq₂ j).2]⟩
    have hbound : ∀ r : ℝ, 0 ≤ r → 0 ≤ r * w i ∧ r * w i ≤ 1 := fun r hr ↦ by
      have hmem_cl := (Set.mem_recessionCone.mp hrec _ hbase r hr).1
      rw [hcl_hat] at hmem_cl
      simpa using hsub_box hmem_cl.2.2.2.1 i
    rcases lt_trichotomy (w i) 0 with hneg | hzero | hpos
    · have := (hbound 1 zero_le_one).1; linarith
    · exact hzero
    · have := (hbound (2 / w i) (div_nonneg (by norm_num) hpos.le)).2
      rw [div_mul_cancel₀ _ hpos.ne'] at this; linarith
  subst hw0
  obtain ⟨hmem_cl1, ht_sum1, ha_sum1⟩ := Set.mem_recessionCone.mp hrec _ hbase 1 zero_le_one
  rw [hcl_hat] at hmem_cl1
  simp only [one_smul] at hmem_cl1 ht_sum1 ha_sum1
  have hq_mem : ∀ i ∈ (Finset.univ : Finset ι),
      (t i, a i * s i, (0 : ℝ)) ∈ perspEpigraph (closedPerspective h) := fun i _ ↦ by
    rw [mem_perspEpigraph_iff]
    simpa using hmem_cl1.2.2.1 i
  have hq_sum : ∑ i ∈ (Finset.univ : Finset ι), (t i, a i * s i, (0 : ℝ)) = 0 := by
    refine Prod.ext (by simpa [Prod.fst_sum] using ht_sum1)
      (Prod.ext (by simpa [Prod.snd_sum, Prod.fst_sum] using ha_sum1) (by simp [Prod.snd_sum]))
  have hnoline : ¬ ∃ q d : ℝ × ℝ, d ≠ 0 ∧ ∀ γ : ℝ, q + γ • d ∈ realEpigraph h :=
    (exists_line_realEpigraph_iff_isLinearEReal hh hconv hh0).not.mpr hnonlin
  have hzero_each : ∀ i : ι, (t i, a i * s i, (0 : ℝ)) = 0 := fun i ↦
    eq_zero_of_sum_eq_zero_of_mem_perspEpigraph_closedPerspective hh hconv hnoline
      hq_mem hq_sum (Finset.mem_univ i)
  have ht0 : t = 0 := funext fun i ↦ congrArg Prod.fst (hzero_each i)
  have hs0 : s = 0 := funext fun i ↦
    (mul_eq_zero.mp (congrArg (fun q ↦ q.2.1) (hzero_each i))).resolve_left (ha i)
  simp [ht0, hs0]

private lemma image_rankOneSignSlice_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {I : Set ι} {Z : Set (ι → ℝ)} (hZ_sub : Z ⊆ binaryCube ι)
    (hZ_pair : ∀ i j : ι, ∃ z ∈ Z, z i = 1 ∧ z j = 1)
    {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) {h : ℝ → EReal}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ (realEpigraph h)) (hh0 : h 0 = 0) :
    let C : Set (ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) :=
      {η | η.2 ∈ closure (convexHull ℝ (rankOneSignHat I Z a h)) ∧
        ∑ i, η.2.2.2.2.2 i = η.1 ∧ ∑ i, a i * η.2.2.2.1 i = ∑ i, a i * η.2.1 i}
    (fun η : ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦
      (η.1, η.2.1, η.2.2.1)) '' C =
      {p : ℝ × (ι → ℝ) × (ι → ℝ) | p.2.1 ∈ signConstrainedSpace I ∧ ∃ s w : ι → ℝ,
        ∑ i, closedPerspective h (a i * s i, w i) ≤ (p.1 : EReal) ∧
        (∀ i ∈ I, 0 ≤ s i ∧ s i ≤ p.2.1 i) ∧
        ∑ i, a i * s i = ∑ i, a i * p.2.1 i ∧
        (w, p.2.2) ∈ convexHull ℝ (omegaSet Z)} := by
  classical
  intro C
  have hcl_hat := closure_convexHull_rankOneSignHat I hZ_sub hZ_pair ha hh hlsc hconv hh0
  ext ⟨τ, x, z⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Prod.mk.injEq, C]
  constructor
  · rintro ⟨_, _, _, s, w, t, ⟨hhat_cl, ht_sum, hax_eq⟩, rfl, rfl, rfl⟩
    rw [hcl_hat] at hhat_cl
    obtain ⟨hx_sign, hs_sign, hpersp, homega, hsle⟩ := hhat_cl
    have hne_bot : ∀ i : ι, closedPerspective h (a i * s i, w i) ≠ ⊥ := fun i ↦
      (isProper_closedPerspective hh).ne_bot _
    refine ⟨hx_sign, s, w,
      (exists_sum_eq_of_ereal_le_iff hne_bot _).mp ⟨t, hpersp, ht_sum⟩,
      fun i hi ↦ ⟨mem_signConstrainedSpace_iff.mp hs_sign i hi, hsle i hi⟩, hax_eq, homega⟩
  · rintro ⟨hx_sign, s, w, hpersp_sum, hs_bounds, hax_eq, homega⟩
    have hne_bot : ∀ i : ι, closedPerspective h (a i * s i, w i) ≠ ⊥ := fun i ↦
      (isProper_closedPerspective hh).ne_bot _
    obtain ⟨t, hpersp, ht_sum⟩ := (exists_sum_eq_of_ereal_le_iff hne_bot τ).mpr hpersp_sum
    refine ⟨τ, x, z, s, w, t, ⟨?_, ht_sum, hax_eq⟩, rfl, rfl, rfl⟩
    rw [hcl_hat]
    exact ⟨hx_sign, mem_signConstrainedSpace_iff.mpr fun i hi ↦ (hs_bounds i hi).1,
      hpersp, homega, fun i hi ↦ (hs_bounds i hi).2⟩

private lemma shift_fst_mem_convexHull_rankOneSignHat {ι : Type*} [Fintype ι]
    {I : Set ι} {Z : Set (ι → ℝ)} {a : ι → ℝ} {h : ℝ → EReal}
    (v : ι → ℝ) (hv : ∀ i ∈ I, 0 ≤ v i)
    {q : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)}
    (hq : q ∈ convexHull ℝ (rankOneSignHat I Z a h)) :
    (q.1 + v, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2) ∈
      convexHull ℝ (rankOneSignHat I Z a h) := by
  let Hat := rankOneSignHat I Z a h
  let T_v : ((ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) →ᵃ[ℝ]
      ((ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) :=
    { toFun := fun r ↦ (r.1 + v, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)
      linear := LinearMap.id
      map_vadd' := fun p₁ p₂ ↦ by
        ext i <;> simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Pi.add_apply,
          LinearMap.id_apply]; ring }
  have hT_mem : ∀ r ∈ Hat, T_v r ∈ Hat := fun r hr ↦ by
    rw [mem_rankOneSignHat_iff] at hr ⊢
    obtain ⟨hrx, hrs, hht, hcomp, homega, hrsle⟩ := hr
    refine ⟨mem_signConstrainedSpace_iff.mpr fun i hi ↦ ?_, hrs, hht, hcomp, homega,
      fun i hi ↦ ?_⟩
    · exact add_nonneg (mem_signConstrainedSpace_iff.mp hrx i hi) (hv i hi)
    · change r.2.2.1 i ≤ r.1 i + v i
      linarith [hv i hi, hrsle i hi]
  have himg : T_v '' convexHull ℝ Hat ⊆ convexHull ℝ Hat := by
    rw [AffineMap.image_convexHull]
    exact convexHull_mono (fun _ ⟨r, hr, hre⟩ ↦ hre ▸ hT_mem r hr)
  exact himg ⟨q, hq, rfl⟩

private lemma exists_seq_mixed_sign_rankOneSignHat {ι : Type*} [Fintype ι]
    {I : Set ι} {Z : Set (ι → ℝ)} {a : ι → ℝ} {h : ℝ → EReal} {x : ι → ℝ}
    {u : ℕ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)}
    (hu_mem : ∀ n, u n ∈ convexHull ℝ (rankOneSignHat I Z a h))
    (hxn_lim : Tendsto (fun n ↦ (u n).1) atTop (𝓝 x))
    (hdn_lim : Tendsto (fun n ↦ ∑ i, a i * ((u n).1 i - (u n).2.2.1 i)) atTop (𝓝 0))
    {i₁ i₂ : ι} (hi₁ : 0 < a i₁) (hi₂ : a i₂ < 0) :
    ∃ xn' : ℕ → (ι → ℝ),
      (∀ n, (xn' n, (u n).2.1, (u n).2.2.1, (u n).2.2.2.1, (u n).2.2.2.2) ∈
        convexHull ℝ (rankOneSignHat I Z a h)) ∧
      (∀ n, ∑ i, a i * (u n).2.2.1 i = ∑ i, a i * xn' n i) ∧
      Tendsto xn' atTop (𝓝 x) := by
  classical
  let dn : ℕ → ℝ := fun n ↦ ∑ i, a i * ((u n).1 i - (u n).2.2.1 i)
  let e₁ : ι → ℝ := Pi.single i₁ (1 : ℝ)
  let e₂ : ι → ℝ := Pi.single i₂ (1 : ℝ)
  let vn : ℕ → (ι → ℝ) := fun n ↦
    if 0 ≤ dn n then (dn n / (-a i₂)) • e₂ else ((-dn n) / a i₁) • e₁
  let xn' : ℕ → (ι → ℝ) := fun n ↦ (u n).1 + vn n
  have hvn_nonneg : ∀ n i, 0 ≤ vn n i := fun n i ↦ by
    dsimp only [vn]
    split_ifs with hdn
    · by_cases hi : i = i₂
      · subst hi; simp [e₂, div_nonneg hdn (neg_nonneg.mpr hi₂.le)]
      · simp [e₂, Pi.single_eq_of_ne hi]
    · by_cases hi : i = i₁
      · subst hi; simp [e₁, div_nonneg (neg_nonneg.mpr (le_of_not_ge hdn)) hi₁.le]
      · simp [e₁, Pi.single_eq_of_ne hi]
  have hsum_eq : ∀ n, ∑ i, a i * (u n).2.2.1 i = ∑ i, a i * xn' n i := fun n ↦ by
    have hsum_vn : ∑ i, a i * vn n i = -dn n := by
      dsimp only [vn]
      split_ifs with hdn
      · rw [Finset.sum_eq_single i₂]
        · simp only [e₂, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          field_simp [hi₂.ne]
        · intro i _ hi; simp [e₂, Pi.single_eq_of_ne hi]
        · intro hmem; exact (hmem (Finset.mem_univ i₂)).elim
      · rw [Finset.sum_eq_single i₁]
        · simp only [e₁, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          field_simp [hi₁.ne']
        · intro i _ hi; simp [e₁, Pi.single_eq_of_ne hi]
        · intro hmem; exact (hmem (Finset.mem_univ i₁)).elim
    have hsplit : ∑ i, a i * xn' n i = (∑ i, a i * (u n).1 i) + ∑ i, a i * vn n i := by
      simp only [xn', Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hsplit, hsum_vn]
    simp only [dn, mul_sub, Finset.sum_sub_distrib]
    ring
  have hbound : ∀ i n, ‖vn n i‖ ≤ |dn n| * max (|a i₂|⁻¹) (|a i₁|⁻¹) := fun i n ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hvn_nonneg n i)]
    dsimp only [vn]
    split_ifs with hdn
    · by_cases hi : i = i₂
      · subst hi
        simp only [e₂, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          div_eq_mul_inv, abs_of_nonneg hdn, abs_of_neg hi₂]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hdn
      · rw [Pi.smul_apply, smul_eq_mul]
        simp only [e₂, Pi.single_eq_of_ne hi, mul_zero]
        positivity
    · by_cases hi : i = i₁
      · subst hi
        simp only [e₁, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          div_eq_mul_inv, abs_of_neg (not_le.mp hdn), abs_of_pos hi₁]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
      · rw [Pi.smul_apply, smul_eq_mul]
        simp only [e₁, Pi.single_eq_of_ne hi, mul_zero]
        positivity
  have hvn_lim : Tendsto vn atTop (𝓝 0) := tendsto_pi_nhds.mpr fun i ↦
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (hbound i)
      (by simpa using (hdn_lim.abs).mul_const (max (|a i₂|⁻¹) (|a i₁|⁻¹))))
  exact ⟨xn', fun n ↦ shift_fst_mem_convexHull_rankOneSignHat (vn n)
    (fun i _ ↦ hvn_nonneg n i) (hu_mem n), hsum_eq,
    by simpa only [add_zero] using hxn_lim.add hvn_lim⟩

private lemma exists_seq_convexHull_rankOneSignHat_of_slice {ι : Type*} [Fintype ι]
    {I : Set ι} {Z : Set (ι → ℝ)} {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) {h : ℝ → EReal}
    {x s : ι → ℝ} (hax_eq : ∑ i, a i * s i = ∑ i, a i * x i)
    (hs_le_x : ∀ i ∈ I, s i ≤ x i)
    {u : ℕ → (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)}
    (hu_mem : ∀ n, u n ∈ convexHull ℝ (rankOneSignHat I Z a h))
    (hxn_lim : Tendsto (fun n ↦ (u n).1) atTop (𝓝 x))
    (hsn_lim : Tendsto (fun n ↦ (u n).2.2.1) atTop (𝓝 s)) :
    ∃ xn' : ℕ → (ι → ℝ),
      (∀ n, (xn' n, (u n).2.1, (u n).2.2.1, (u n).2.2.2.1, (u n).2.2.2.2) ∈
        convexHull ℝ (rankOneSignHat I Z a h)) ∧
      (∀ n, ∑ i, a i * (u n).2.2.1 i = ∑ i, a i * xn' n i) ∧
      Tendsto xn' atTop (𝓝 x) := by
  classical
  let Hat := rankOneSignHat I Z a h
  let xn : ℕ → (ι → ℝ) := fun n ↦ (u n).1
  let sn : ℕ → (ι → ℝ) := fun n ↦ (u n).2.2.1
  let dn : ℕ → ℝ := fun n ↦ ∑ i, a i * (xn n i - sn n i)
  have hdn_lim : Tendsto dn atTop (𝓝 0) := by
    have h0 : ∑ i, a i * (x i - s i) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hax_eq, sub_self]
    have hcont : Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦ ∑ i, a i * (p.1 i - p.2 i)) := by
      fun_prop
    rw [← h0]
    exact (hcont.tendsto (x, s)).comp (hxn_lim.prodMk_nhds hsn_lim)
  by_cases hI_ne : ∃ i₀ : ι, i₀ ∉ I
  · obtain ⟨i₀, hi₀⟩ := hI_ne
    let e₀ : ι → ℝ := Pi.single i₀ (1 : ℝ)
    let xn' : ℕ → (ι → ℝ) := fun n ↦ xn n + (-(dn n / a i₀)) • e₀
    refine ⟨xn', fun n ↦ shift_fst_mem_convexHull_rankOneSignHat ((-(dn n / a i₀)) • e₀)
      (fun i hi ↦ ?_) (hu_mem n), fun n ↦ ?_, ?_⟩
    · have hne : i ≠ i₀ := fun heq ↦ hi₀ (heq ▸ hi)
      simp [e₀, Pi.single_eq_of_ne hne]
    · have hsingle : ∑ i, a i * ((-(dn n / a i₀)) • e₀) i = -dn n := by
        rw [Finset.sum_eq_single i₀]
        · simp [e₀, mul_div_cancel₀ _ (ha i₀)]
        · intro i _ hi; simp [e₀, Pi.single_eq_of_ne hi]
        · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
      have hsplit : ∑ i, a i * xn' n i =
          (∑ i, a i * xn n i) + ∑ i, a i * ((-(dn n / a i₀)) • e₀) i := by
        simp only [xn', Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [hsplit, hsingle]
      simp only [dn, mul_sub, Finset.sum_sub_distrib]
      ring
    · have hzero : Tendsto (fun n ↦ (-(dn n / a i₀)) • e₀) atTop (𝓝 0) := by
        simpa using ((hdn_lim.div_const (a i₀)).neg).smul_const e₀
      simpa only [add_zero] using hxn_lim.add hzero
  · push Not at hI_ne
    by_cases hmixed : (∃ i₁ : ι, 0 < a i₁) ∧ (∃ i₂ : ι, a i₂ < 0)
    · obtain ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ := hmixed
      exact exists_seq_mixed_sign_rankOneSignHat hu_mem hxn_lim hdn_lim hi₁ hi₂
    · have hxs_le : ∀ i : ι, 0 ≤ x i - s i := fun i ↦ sub_nonneg.mpr (hs_le_x i (hI_ne i))
      have hxs_eq : x = s := by
        have hsum0 : ∑ i, a i * (x i - s i) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, hax_eq, sub_self]
        have hsign_all : (∀ i, 0 < a i) ∨ (∀ i, a i < 0) := by
          by_cases hpos : ∃ i₁, 0 < a i₁
          · exact Or.inl fun i ↦ lt_of_le_of_ne (not_lt.mp fun hlt ↦ hmixed ⟨hpos, ⟨i, hlt⟩⟩)
              (ha i).symm
          · push Not at hpos; exact Or.inr fun i ↦ lt_of_le_of_ne (hpos i) (ha i)
        ext i; rcases hsign_all with hall_pos | hall_neg
        · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
            mul_nonneg (hall_pos k).le (hxs_le k)).mp hsum0 i (Finset.mem_univ i)
          exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (hall_pos i).ne')
        · have hsum0' : ∑ k, (-a k) * (x k - s k) = 0 := by
            simp only [neg_mul, Finset.sum_neg_distrib, hsum0, neg_zero]
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
            mul_nonneg (neg_pos.mpr (hall_neg k)).le (hxs_le k)).mp hsum0' i (Finset.mem_univ i)
          exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (neg_pos.mpr (hall_neg i)).ne')
      let P : ((ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) →ₗ[ℝ]
          ((ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) :=
        { toFun := fun q ↦ (q.2.2.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2)
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hP_hat : ∀ r ∈ Hat, P r ∈ Hat := fun r hr ↦ by
        rw [mem_rankOneSignHat_iff] at hr ⊢
        obtain ⟨_, hrs, hht, hcomp, homega, _⟩ := hr
        exact ⟨hrs, hrs, hht, hcomp, homega, fun _ _ ↦ le_rfl⟩
      have hP_conv : ∀ q ∈ convexHull ℝ Hat, P q ∈ convexHull ℝ Hat := fun q hq ↦ by
        have hsub : P '' convexHull ℝ Hat ⊆ convexHull ℝ Hat := by
          rw [P.image_convexHull]
          exact convexHull_mono (fun _ ⟨r, hr, hre⟩ ↦ hre ▸ hP_hat r hr)
        exact hsub ⟨q, hq, rfl⟩
      exact ⟨sn, fun n ↦ hP_conv (u n) (hu_mem n), fun _ ↦ rfl, hxs_eq ▸ hsn_lim⟩

private lemma mem_closure_convexHull_rankOneSignBar_of_slice {ι : Type*} [Fintype ι]
    {I : Set ι} {Z : Set (ι → ℝ)} (hZ_sub : Z ⊆ binaryCube ι)
    (hZ_pair : ∀ i j : ι, ∃ z ∈ Z, z i = 1 ∧ z j = 1)
    {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) {h : ℝ → EReal}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ (realEpigraph h)) (hh0 : h 0 = 0)
    {τ : ℝ} {x z s w t : ι → ℝ}
    (hhat_cl : (x, z, s, w, t) ∈ closure (convexHull ℝ (rankOneSignHat I Z a h)))
    (ht_sum : ∑ i, t i = τ) (hax_eq : ∑ i, a i * s i = ∑ i, a i * x i) :
    (τ, x, z) ∈ closure (convexHull ℝ (rankOneSignBar I Z a h)) := by
  classical
  have hcl_hat := closure_convexHull_rankOneSignHat I hZ_sub hZ_pair ha hh hlsc hconv hh0
  have hs_le_x : ∀ i ∈ I, s i ≤ x i := by
    have hcl := hhat_cl; rw [hcl_hat] at hcl; exact hcl.2.2.2.2
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hhat_cl
  have hτn_lim : Tendsto (fun n ↦ ∑ i, (u n).2.2.2.2 i) atTop (𝓝 τ) := by
    have hcont : Continuous (fun q : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦
        ∑ i, q.2.2.2.2 i) := by fun_prop
    rw [← ht_sum]; exact (hcont.tendsto _).comp hu_lim
  obtain ⟨xn', hxn'_mem, hxn'_eq, hxn'_lim⟩ := exists_seq_convexHull_rankOneSignHat_of_slice ha
    hax_eq hs_le_x hu_mem ((continuous_fst.tendsto _).comp hu_lim)
    (((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hu_lim)
  refine mem_closure_of_tendsto (hτn_lim.prodMk_nhds (hxn'_lim.prodMk_nhds
    (((continuous_fst.comp continuous_snd).tendsto _).comp hu_lim)))
    (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [convexHull_rankOneSignBar]
  exact ⟨(u n).2.2.1, (u n).2.2.2.1, (u n).2.2.2.2, hxn'_mem n, rfl, hxn'_eq n⟩

/-- **Closed convex hull of a sign-constrained rank-one mixed-binary epigraph set.**
Under pairwise co-occurrence of `Z ⊆ binaryCube ι`, nonzero weights `a`, and a nonlinear, proper,
lower semicontinuous, convex function `h : ℝ → EReal` with `h 0 = 0`, the closed convex hull of
`rankOneSet (signConstrainedSpace I) Z a h` is characterized by introducing continuous copies `s`
and binary indicators `w` coupled via `closedPerspective h` and `convexHull ℝ (omegaSet Z)`. -/
theorem closure_convexHull_rankOneSet_of_signConstrained {ι : Type*} [Fintype ι] [Nonempty ι]
    {I : Set ι} {Z : Set (ι → ℝ)} (hZ_sub : Z ⊆ binaryCube ι)
    (hZ_pair : ∀ i j : ι, ∃ z ∈ Z, z i = 1 ∧ z j = 1)
    {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) {h : ℝ → EReal}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ (realEpigraph h)) (hh0 : h 0 = 0) (hnonlin : ¬ IsLinearEReal h) :
    closure (convexHull ℝ (rankOneSet (signConstrainedSpace I) Z a h)) =
      {p : ℝ × (ι → ℝ) × (ι → ℝ) | p.2.1 ∈ signConstrainedSpace I ∧ ∃ s w : ι → ℝ,
        ∑ i, closedPerspective h (a i * s i, w i) ≤ (p.1 : EReal) ∧
        (∀ i ∈ I, 0 ≤ s i ∧ s i ≤ p.2.1 i) ∧
        ∑ i, a i * s i = ∑ i, a i * p.2.1 i ∧
        (w, p.2.2) ∈ convexHull ℝ (omegaSet Z)} := by
  classical
  let Hat := rankOneSignHat I Z a h
  let C : Set (ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) :=
    {η | η.2 ∈ closure (convexHull ℝ Hat) ∧
      ∑ i, η.2.2.2.2.2 i = η.1 ∧ ∑ i, a i * η.2.2.2.1 i = ∑ i, a i * η.2.1 i}
  let A : (ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) →ₗ[ℝ]
      (ℝ × (ι → ℝ) × (ι → ℝ)) :=
    { toFun := fun η ↦ (η.1, η.2.1, η.2.2.1), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hC_conv : Convex ℝ C := by
    rintro η₁ ⟨h1, ht1, ha1⟩ η₂ ⟨h2, ht2, ha2⟩ c d hc hd hcd
    refine ⟨(convex_convexHull ℝ Hat).closure h1 h2 hc hd hcd, ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ht1, ht2]
    · have hlin (u v : ι → ℝ) :
          ∑ i, a i * (c • u + d • v) i = c * ∑ i, a i * u i + d * ∑ i, a i * v i := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
      change ∑ i, a i * (c • η₁.2.2.2.1 + d • η₂.2.2.2.1) i =
        ∑ i, a i * (c • η₁.2.1 + d • η₂.2.1) i
      rw [hlin, hlin, ha1, ha2]
  have hC_closed : IsClosed C := (isClosed_closure.preimage continuous_snd).inter
    ((isClosed_eq (by fun_prop) continuous_fst).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  have hAC_closed : IsClosed (A '' C) := hC_conv.isClosed_linear_image hC_closed A
    (recessionCone_rankOneSignSlice_ker_eq_zero hZ_sub hZ_pair ha hh hlsc hconv hh0 hnonlin)
  have hAC_eq := image_rankOneSignSlice_eq (I := I) hZ_sub hZ_pair ha hh hlsc hconv hh0
  rw [closure_convexHull_rankOneSet_eq_signBar hZ_sub hZ_pair ha hh0, ← hAC_eq]
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (convexHull_min (fun p hp ↦ ?_) (hC_conv.linear_image A)) hAC_closed
    rw [mem_rankOneSignBar_iff] at hp; obtain ⟨s, w, t, hhat, hax, ht⟩ := hp
    exact ⟨(p.1, p.2.1, p.2.2, s, w, t),
      ⟨subset_closure (subset_convexHull ℝ Hat hhat), ht, hax.symm⟩, rfl⟩
  · rintro _ ⟨⟨τ, x, z, s, w, t⟩, ⟨hhat_cl, ht_sum, hax_eq⟩, rfl⟩
    exact mem_closure_convexHull_rankOneSignBar_of_slice hZ_sub hZ_pair ha hh hlsc hconv hh0
      hhat_cl ht_sum hax_eq

end MainTheorem

/-! ### Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness for `closure_convexHull_rankOneSet_of_signConstrained` on `Fin 2`:
for `I = {0}`, `Z = binaryCube (Fin 2)`, `a = (1, 1)`, and `h(x) = x ^ 2`, all hypotheses hold and
the theorem evaluates the closed convex hull of the sign-constrained rank-one mixed-binary set. -/
theorem exists_signConstrained_rankOne_witness :
    ∃ (I : Set (Fin 2)) (Z : Set (Fin 2 → ℝ)) (a : Fin 2 → ℝ) (h : ℝ → EReal),
      Z ⊆ binaryCube (Fin 2) ∧
      (∀ i j : Fin 2, ∃ z ∈ Z, z i = 1 ∧ z j = 1) ∧
      (∀ i : Fin 2, a i ≠ 0) ∧
      TauCeti.IsProper h ∧
      LowerSemicontinuous h ∧
      Convex ℝ (realEpigraph h) ∧
      h 0 = 0 ∧
      ¬ IsLinearEReal h ∧
      closure (convexHull ℝ (rankOneSet (signConstrainedSpace I) Z a h)) =
        {p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) | p.2.1 ∈ signConstrainedSpace I ∧
          ∃ s w : Fin 2 → ℝ,
            ∑ i, closedPerspective h (a i * s i, w i) ≤ (p.1 : EReal) ∧
            (∀ i ∈ I, 0 ≤ s i ∧ s i ≤ p.2.1 i) ∧
            ∑ i, a i * s i = ∑ i, a i * p.2.1 i ∧
            (w, p.2.2) ∈ convexHull ℝ (omegaSet Z)} := by
  let I : Set (Fin 2) := {0}
  let Z : Set (Fin 2 → ℝ) := binaryCube (Fin 2)
  let a : Fin 2 → ℝ := fun _ ↦ 1
  let h : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
  have hh : TauCeti.IsProper h := TauCeti.isProper_coe (fun x : ℝ ↦ x ^ 2)
  have hlsc : LowerSemicontinuous h :=
    (continuous_coe_real_ereal.comp (continuous_pow 2)).lowerSemicontinuous
  have hconv : Convex ℝ (realEpigraph h) := by
    intro q₁ hq₁ q₂ hq₂ c d hc hd hcd
    simp only [mem_realEpigraph_iff, h, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hq₁ hq₂ ⊢
    have hdiff : 0 ≤ c * d * (q₁.2 - q₂.2) ^ 2 := mul_nonneg (mul_nonneg hc hd) (sq_nonneg _)
    have hid : (c * q₁.2 + d * q₂.2) ^ 2 + c * d * (q₁.2 - q₂.2) ^ 2 =
        (c + d) * (c * q₁.2 ^ 2 + d * q₂.2 ^ 2) := by ring
    rw [hcd, one_mul] at hid
    linarith [mul_le_mul_of_nonneg_left hq₁ hc, mul_le_mul_of_nonneg_left hq₂ hd]
  have hnonlin : ¬ IsLinearEReal h := by
    rw [isLinearEReal_iff]; rintro ⟨c, hc⟩
    have h1 := hc 1; have hm1 := hc (-1)
    simp only [h, EReal.coe_eq_coe_iff] at h1 hm1; linarith
  have hZ_pair : ∀ i j : Fin 2, ∃ z ∈ Z, z i = 1 ∧ z j = 1 :=
    fun _ _ ↦ ⟨fun _ ↦ 1, mem_binaryCube_iff.mpr fun _ ↦ Or.inr rfl, rfl, rfl⟩
  refine ⟨I, Z, a, h, Subset.rfl, hZ_pair, fun _ ↦ one_ne_zero, hh, hlsc, hconv, by simp [h],
    hnonlin, closure_convexHull_rankOneSet_of_signConstrained Subset.rfl hZ_pair
      (fun _ ↦ one_ne_zero) hh hlsc hconv (by simp [h]) hnonlin⟩

end Witness

end Papers.arxiv_2303_18158

end
end
