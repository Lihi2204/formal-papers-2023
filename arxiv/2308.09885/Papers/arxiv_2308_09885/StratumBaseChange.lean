module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Cai, Houshan Fu, Suijie Wang,
   "One-element Extensions of Hyperplane Arrangements", arXiv:2308.09885,
   https://arxiv.org/abs/2308.09885. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09885.PrimeReduction

/-!
# Base-Change Invariance of Stratum Characteristic Polynomials

Formalization of base-change compatibility of `stratumCharPoly` over finite fields for
Hang Cai, Houshan Fu, and Suijie Wang, *"One-element Extensions of Hyperplane Arrangements"*
(`arXiv:2308.09885`):

- `adjBaseChangeIso`, `exists_hyperplaneSet_eq_of_orderIso`, `mem_arrStratum_adjBaseChangeIso`:
  canonical base-change isomorphism on `AffineFlat (inducedAdjointArr A)` and hyperplane
  correspondence.
- `stratumCharPoly_eq_charPolyExt_mapRingHomArr`: extending scalars along `φ : F →+* E` between
  finite fields preserves `stratumCharPoly A X`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2308_09885

open scoped Finset
open HyperplaneArrangement Module Polynomial

/-! ### Base-change invariance of `stratumCharPoly` over finite fields -/

section StratumBaseChange

private lemma mapRingHomArr_comp {F K L : Type*} [Field F] [Field K] [Field L]
    (f₁ : F →+* K) (f₂ : K →+* L) {ι : Type*} {d : ℕ}
    (A : ι → ((Fin d → F) →ₗ[F] F) × F) :
    mapRingHomArr f₂ (mapRingHomArr f₁ A) = mapRingHomArr (f₂.comp f₁) A := by
  ext i : 1
  rw [mapRingHomArr_apply, mapRingHomArr_apply, mapRingHomArr_apply,
    hypPair_def, hypPair_def, hypPair_def]
  refine Prod.ext (congrArg dotForm (funext fun j ↦ ?_)) (by simp)
  simp [normalVec_mapRingHomArr]

/-- The linear functional of each zero-flat hyperplane in `inducedAdjointArr B` is nonzero. -/
lemma inducedAdjointArr_inl_lin_ne_zero {K : Type*} [Field K] {d m : ℕ}
    (B : Fin m → ((Fin d → K) →ₗ[K] K) × K) (v : zeroFlats B) :
    (inducedAdjointArr B (Sum.inl v)).1 ≠ 0 := by
  rw [inducedAdjointArr_inl, inducedAdjointZero_apply, hypPair_def, ne_eq, dotForm_eq_zero_iff]
  intro h0; simpa using congrFun h0 (Fin.last d)

/-- The linear functional of each one-flat hyperplane in `inducedAdjointArr B` is nonzero. -/
lemma inducedAdjointArr_inr_lin_ne_zero {K : Type*} [Field K] {d m : ℕ}
    (B : Fin m → ((Fin d → K) →ₗ[K] K) × K) (L : oneFlats B) :
    (inducedAdjointArr B (Sum.inr L)).1 ≠ 0 := by
  rw [inducedAdjointArr_inr, inducedAdjointOne_apply, hypPair_def, ne_eq, dotForm_eq_zero_iff]
  intro h0; apply oneFlatGen_ne_zero B L; ext j; simpa using congrFun h0 (Fin.castSucc j)

/-- Any flat of `C₁` lies in `affineFlatFinset C₂` when every nonzero hyperplane of `C₁`
matches a nonzero hyperplane of `C₂`. -/
lemma affineFlatFinset_subset_of_same_hyp {K V ι₁ ι₂ : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Fintype ι₁] [Fintype ι₂]
    (C₁ : ι₁ → (V →ₗ[K] K) × K) (C₂ : ι₂ → (V →ₗ[K] K) × K)
    (hm : ∀ i, (C₁ i).1 ≠ 0 → ∃ j, (C₂ j).1 ≠ 0 ∧
      affineHyperplaneSet (C₂ j) = affineHyperplaneSet (C₁ i))
    (Z : AffineFlat C₁) : Z.1 ∈ affineFlatFinset C₂ := by
  classical
  obtain ⟨hne, S, hSnz, hSZ⟩ := mem_affineFlatFinset_iff.mp Z.2
  choose f hf_ne hf_eq using fun i : S ↦ hm i.1 (hSnz i.1 i.2)
  refine mem_affineFlatFinset_iff.mpr ⟨hne, S.attach.image f,
    fun j hj ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hj; hi ▸ hf_ne i, ?_⟩
  ext x; change x ∈ ⋂ i ∈ S.attach.image f, affineHyperplaneSet (C₂ i) ↔ x ∈ OrderDual.ofDual Z.1
  rw [← hSZ]; simp only [Set.mem_iInter, Finset.mem_image, Finset.mem_attach, true_and]
  exact ⟨fun h i hi ↦ (hf_eq ⟨i, hi⟩) ▸ h (f ⟨i, hi⟩) ⟨⟨i, hi⟩, rfl⟩,
    fun h j ⟨i, hj⟩ ↦ hj ▸ (hf_eq i).symm ▸ h i.1 i.2⟩

private lemma adjBaseChange_hyp_corresp {F E : Type*} [Field F] [Field E] (φ : F →+* E)
    {d m : ℕ} (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    (∀ k, (mapRingHomArr φ (inducedAdjointArr A) k).1 ≠ 0 →
      ∃ k', (inducedAdjointArr (mapRingHomArr φ A) k').1 ≠ 0 ∧
        affineHyperplaneSet (inducedAdjointArr (mapRingHomArr φ A) k') =
          affineHyperplaneSet (mapRingHomArr φ (inducedAdjointArr A) k)) ∧
    (∀ k', (inducedAdjointArr (mapRingHomArr φ A) k').1 ≠ 0 →
      ∃ k, (mapRingHomArr φ (inducedAdjointArr A) k).1 ≠ 0 ∧
        affineHyperplaneSet (mapRingHomArr φ (inducedAdjointArr A) k) =
          affineHyperplaneSet (inducedAdjointArr (mapRingHomArr φ A) k')) := by
  classical
  let A' := mapRingHomArr φ A
  let eA := affineFlatOrderIso_mapRingHomArr φ A
  let eL := affineFlatOrderIso_mapRingHomArr φ (linearizeArr A)
  have hlin_eq : linearizeArr A' = mapRingHomArr φ (linearizeArr A) := by
    ext i : 1; dsimp only [A']; rw [linearizeArr_apply, mapRingHomArr_apply, mapRingHomArr_apply,
      hypPair_def, hypPair_def]
    refine Prod.ext (congrArg dotForm (funext fun j ↦ congrArg φ ?_)) (by simp)
    rw [normalVec_apply_eq, normalVec_apply_eq, linearizeArr_apply]
  have hzero_img : ∀ v : zeroFlats A,
      (eA ⟨OrderDual.toDual ({v.1} : Set (Fin d → F)), mem_zeroFlats_iff.mp v.2⟩).set =
        {fun j ↦ φ (v.1 j)} := by
    intro v
    let Xv : AffineFlat A := ⟨OrderDual.toDual ({v.1} : Set (Fin d → F)), mem_zeroFlats_iff.mp v.2⟩
    have hd0 : affineFlatDim (eA Xv) = 0 := by
      have hXv : Xv.set = {v.1} := rfl
      rw [affineFlatDim_orderIso_eq (by simp) eA Xv, affineFlatDim_def, hXv]; simp
    let S := (mem_affineFlatFinset_iff.mp Xv.2).2.choose
    have hS_eq : (⋂ i ∈ S, affineHyperplaneSet (A i)) = {v.1} :=
      (mem_affineFlatFinset_iff.mp Xv.2).2.choose_spec.2
    have hφv : (fun j ↦ φ (v.1 j)) ∈ (eA Xv).set := by
      rw [set_affineFlatOrderIso_mapRingHomArr]; refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
      have hvi := mem_affineHyperplaneSet_iff.mp
        (Set.mem_iInter₂.mp (hS_eq.symm ▸ Set.mem_singleton v.1) i hi)
      rw [mem_affineHyperplaneSet_iff, mapRingHomArr_apply, hypPair_def]
      simp only [dotForm_apply, ← map_mul, ← map_sum]
      have hsum : ∑ j : Fin d, normalVec A i j * v.1 j = (A i).2 := by
        have h1 := LinearMap.congr_fun (dotForm_normalVec A i) v.1
        rw [dotForm_apply] at h1; exact h1.trans hvi
      rw [hsum]
    exact singleton_of_affineFlatDim_eq_zero (eA Xv) hd0 hφv
  have hzero_pair : ∀ (v : zeroFlats A) (w : zeroFlats A'), w.1 = (fun j ↦ φ (v.1 j)) →
      (mapRingHomArr φ (inducedAdjointArr A) (Sum.inl v)).1 ≠ 0 ∧
      (inducedAdjointArr A' (Sum.inl w)).1 ≠ 0 ∧
      affineHyperplaneSet (inducedAdjointArr A' (Sum.inl w)) =
        affineHyperplaneSet (mapRingHomArr φ (inducedAdjointArr A) (Sum.inl v)) := by
    intro v w hw
    refine ⟨?_, inducedAdjointArr_inl_lin_ne_zero A' w, ?_⟩
    · rw [mapRingHomArr_apply, normalVec_inducedAdjointArr_inl, hypPair_def, ne_eq,
        dotForm_eq_zero_iff]
      intro h0; simpa using congrFun h0 (Fin.last d)
    · rw [inducedAdjointArr_inl, inducedAdjointZero_apply, mapRingHomArr_apply,
        normalVec_inducedAdjointArr_inl, inducedAdjointArr_inl, inducedAdjointZero_apply,
        hypPair_def, hypPair_def, hypPair_def, map_zero]
      congr 1; refine Prod.ext (congrArg dotForm (funext fun k ↦ ?_)) rfl
      exact Fin.lastCases (by simp) (fun j ↦ by simp [hw]) k
  have hone_pair : ∀ (L : oneFlats A) (L' : oneFlats A')
      (XL : AffineFlat (linearizeArr A)), XL.set = (L.1 : Set (Fin d → F)) →
      (L'.1 : Set (Fin d → E)) = (eL XL).set →
      (mapRingHomArr φ (inducedAdjointArr A) (Sum.inr L)).1 ≠ 0 ∧
      (inducedAdjointArr A' (Sum.inr L')).1 ≠ 0 ∧
      affineHyperplaneSet (inducedAdjointArr A' (Sum.inr L')) =
        affineHyperplaneSet (mapRingHomArr φ (inducedAdjointArr A) (Sum.inr L)) := by
    intro L L' XL hXL hL'
    let S := (mem_affineFlatFinset_iff.mp XL.2).2.choose
    have hS_eq : (⋂ i ∈ S, affineHyperplaneSet (linearizeArr A i)) = XL.set :=
      (mem_affineFlatFinset_iff.mp XL.2).2.choose_spec.2
    have hgen_mem : (fun j ↦ φ (oneFlatGen A L j)) ∈ (eL XL).set := by
      rw [set_affineFlatOrderIso_mapRingHomArr]; refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
      have hg_in : oneFlatGen A L ∈ XL.set := by rw [hXL]; exact oneFlatGen_mem A L
      have hgi := mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp (hS_eq ▸ hg_in) i hi)
      rw [mem_affineHyperplaneSet_iff, mapRingHomArr_apply, hypPair_def]
      simp only [dotForm_apply, ← map_mul, ← map_sum]
      have hsum : ∑ j : Fin d, normalVec (linearizeArr A) i j * oneFlatGen A L j = 0 := by
        have h1 := LinearMap.congr_fun (dotForm_normalVec (linearizeArr A) i) (oneFlatGen A L)
        rw [dotForm_apply] at h1; rw [h1, hgi, linearizeArr_apply]
      rw [hsum, linearizeArr_apply, map_zero]
    have hgen_span : (fun j ↦ φ (oneFlatGen A L j)) ∈ L'.1 := by
      rw [← SetLike.mem_coe, hL']; exact hgen_mem
    rw [← span_oneFlatGen_eq A' L', Submodule.mem_span_singleton] at hgen_span
    obtain ⟨c, hceq⟩ := hgen_span
    have hc : c ≠ 0 := fun hc0 ↦ oneFlatGen_ne_zero A L (funext fun j ↦ φ.injective (by
      have hj := congrFun hceq j; simp [hc0] at hj; exact hj.symm.trans (map_zero φ).symm))
    refine ⟨?_, inducedAdjointArr_inr_lin_ne_zero A' L', ?_⟩
    · rw [mapRingHomArr_apply, normalVec_inducedAdjointArr_inr, hypPair_def, ne_eq,
        dotForm_eq_zero_iff]
      intro h0; apply oneFlatGen_ne_zero A L; ext j; apply φ.injective
      simpa using congrFun h0 (Fin.castSucc j)
    · have hmap_eq : mapRingHomArr φ (inducedAdjointArr A) (Sum.inr L) =
          hypPair (c • Fin.snoc (oneFlatGen A' L') 0) 0 := by
        rw [mapRingHomArr_apply, normalVec_inducedAdjointArr_inr, inducedAdjointArr_inr,
          inducedAdjointOne_apply, hypPair_def, hypPair_def, hypPair_def, map_zero]
        refine Prod.ext (congrArg dotForm (funext fun k ↦ ?_)) rfl
        exact Fin.lastCases (by simp) (fun j ↦ by simp [(congrFun hceq j).symm]) k
      rw [inducedAdjointArr_inr, inducedAdjointOne_apply, hmap_eq]
      exact (scale_hypPair_zero_eq _ hc).symm
  refine ⟨?_, ?_⟩
  · rintro (v | L) _
    · let Xv : AffineFlat A :=
        ⟨OrderDual.toDual ({v.1} : Set (Fin d → F)), mem_zeroFlats_iff.mp v.2⟩
      have hw_mem : (fun j ↦ φ (v.1 j)) ∈ zeroFlats A' := mem_zeroFlats_iff.mpr (by
        have himg := hzero_img v; change (eA Xv).set = _ at himg; exact himg ▸ (eA Xv).2)
      exact ⟨Sum.inl ⟨_, hw_mem⟩, (hzero_pair v ⟨_, hw_mem⟩ rfl).2.1,
        (hzero_pair v ⟨_, hw_mem⟩ rfl).2.2⟩
    · obtain ⟨hL1, XL, hXL⟩ := mem_oneFlats_iff.mp L.2
      let YL : AffineFlat (linearizeArr A') := ⟨(eL XL).1, by rw [hlin_eq]; exact (eL XL).2⟩
      have hd1 : finrank E (vectorSpan E YL.set) = 1 := by
        have := affineFlatDim_orderIso_eq (by simp) eL XL
        rw [affineFlatDim_def, affineFlatDim_def, hXL, hL1] at this; exact this
      let L' : oneFlats A' := ⟨vectorSpan E YL.set, mem_oneFlats_iff.mpr ⟨hd1, YL, rfl⟩⟩
      obtain ⟨_, h2, h3⟩ := hone_pair L L' XL
        ((linearizeFlat_set_eq_vectorSpan XL).trans (congrArg SetLike.coe hXL))
        (linearizeFlat_set_eq_vectorSpan YL).symm
      exact ⟨Sum.inr L', h2, h3⟩
  · rintro (w | L') _
    · let Xw : AffineFlat A' :=
        ⟨OrderDual.toDual ({w.1} : Set (Fin d → E)), mem_zeroFlats_iff.mp w.2⟩
      have hd0 : affineFlatDim (eA.symm Xw) = 0 := by
        have hXw : Xw.set = {w.1} := rfl
        have := affineFlatDim_orderIso_eq (by simp) eA (eA.symm Xw)
        rw [eA.apply_symm_apply] at this; rw [← this, affineFlatDim_def, hXw]; simp
      obtain ⟨v₀, hv₀⟩ := (eA.symm Xw).set_nonempty
      have hset : (eA.symm Xw).set = {v₀} := singleton_of_affineFlatDim_eq_zero _ hd0 hv₀
      let v : zeroFlats A := ⟨v₀, mem_zeroFlats_iff.mpr (by
        have h2 := (eA.symm Xw).2; rw [AffineFlat.set_def] at hset; rwa [← hset])⟩
      have hXv : (⟨OrderDual.toDual ({v.1} : Set (Fin d → F)), mem_zeroFlats_iff.mp v.2⟩ :
          AffineFlat A) = eA.symm Xw :=
        AffineFlat.ext (by change ({v₀} : Set _) = _; exact hset.symm)
      have hw_eq : w.1 = fun j ↦ φ (v.1 j) := by
        have h1 := hzero_img v; rw [hXv, eA.apply_symm_apply] at h1
        exact Set.singleton_eq_singleton_iff.mp h1
      exact ⟨Sum.inl v, (hzero_pair v w hw_eq).1, (hzero_pair v w hw_eq).2.2.symm⟩
    · obtain ⟨hL'1, YL', hYL'⟩ := mem_oneFlats_iff.mp L'.2
      let Y0 : AffineFlat (mapRingHomArr φ (linearizeArr A)) :=
        ⟨YL'.1, by rw [← hlin_eq]; exact YL'.2⟩
      let X0 : AffineFlat (linearizeArr A) := eL.symm Y0
      have hd1 : finrank F (vectorSpan F X0.set) = 1 := by
        have := affineFlatDim_orderIso_eq (by simp) eL X0
        rw [eL.apply_symm_apply, affineFlatDim_def, affineFlatDim_def,
          show Y0.set = YL'.set from rfl, hYL', hL'1] at this; exact this.symm
      let L : oneFlats A := ⟨vectorSpan F X0.set, mem_oneFlats_iff.mpr ⟨hd1, X0, rfl⟩⟩
      have hL'eq : (L'.1 : Set (Fin d → E)) = (eL X0).set := by
        rw [eL.apply_symm_apply]; change (L'.1 : Set _) = YL'.set
        rw [← hYL']; exact (linearizeFlat_set_eq_vectorSpan YL').symm
      obtain ⟨h1, _, h3⟩ := hone_pair L L' X0 (linearizeFlat_set_eq_vectorSpan X0) hL'eq
      exact ⟨Sum.inr L, h1, h3.symm⟩

/-- Canonical set-preserving order isomorphism between flats of
`mapRingHomArr φ (inducedAdjointArr A)` and flats of `inducedAdjointArr (mapRingHomArr φ A)`. -/
noncomputable def adjBaseChangeIso {F E : Type*} [Field F] [Field E] (φ : F →+* E)
    {d m : ℕ} (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    AffineFlat (mapRingHomArr φ (inducedAdjointArr A)) ≃o
      AffineFlat (inducedAdjointArr (mapRingHomArr φ A)) where
  toFun Z := ⟨Z.1, affineFlatFinset_subset_of_same_hyp _ _ (adjBaseChange_hyp_corresp φ A).1 Z⟩
  invFun W := ⟨W.1, affineFlatFinset_subset_of_same_hyp _ _ (adjBaseChange_hyp_corresp φ A).2 W⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma hyperplaneSet_eq_of_iInter_subset {K : Type*} [Field K] {d : ℕ}
    {h₁ : ((Fin (d + 1) → K) →ₗ[K] K) × K} (hh₁ : h₁.1 ≠ 0)
    {x₀ : Fin (d + 1) → K} (hx₁ : x₀ ∈ affineHyperplaneSet h₁)
    {h₂ : ((Fin (d + 1) → K) →ₗ[K] K) × K} (hh₂ : h₂.1 ≠ 0)
    (hsub : affineHyperplaneSet h₁ ⊆ affineHyperplaneSet h₂) :
    affineHyperplaneSet h₂ = affineHyperplaneSet h₁ := by
  classical
  have hvs₁ : vectorSpan K (affineHyperplaneSet h₁) = LinearMap.ker h₁.1 := by
    have hs : (⋂ i ∈ ({()} : Finset Unit),
        affineHyperplaneSet ((fun _ : Unit ↦ h₁) i)) = affineHyperplaneSet h₁ := by
      ext z; simp
    have hi : (⨅ i ∈ ({()} : Finset Unit),
        LinearMap.ker ((fun _ : Unit ↦ h₁) i).1) = LinearMap.ker h₁.1 := by
      ext z; simp
    exact (vectorSpan_affineFlat_eq_iInf_ker (A := fun _ : Unit ↦ h₁) (S := {()})
      ⟨x₀, hx₁⟩ hs).trans hi
  have hvs₂ : vectorSpan K (affineHyperplaneSet h₂) = LinearMap.ker h₂.1 := by
    have hs : (⋂ i ∈ ({()} : Finset Unit),
        affineHyperplaneSet ((fun _ : Unit ↦ h₂) i)) = affineHyperplaneSet h₂ := by
      ext z; simp
    have hi : (⨅ i ∈ ({()} : Finset Unit),
        LinearMap.ker ((fun _ : Unit ↦ h₂) i).1) = LinearMap.ker h₂.1 := by
      ext z; simp
    exact (vectorSpan_affineFlat_eq_iInf_ker (A := fun _ : Unit ↦ h₂) (S := {()})
      ⟨x₀, hsub hx₁⟩ hs).trans hi
  have hker_eq : LinearMap.ker h₁.1 = LinearMap.ker h₂.1 := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro v hv; rw [← hvs₂]; exact vectorSpan_mono K hsub (hvs₁ ▸ hv)
    · have h1 := finrank_ker_add_one_of_ne_zero hh₁
      have h2 := finrank_ker_add_one_of_ne_zero hh₂; omega
  have hx₂ := mem_affineHyperplaneSet_iff.mp (hsub hx₁)
  rw [mem_affineHyperplaneSet_iff] at hx₁
  ext x; rw [mem_affineHyperplaneSet_iff, mem_affineHyperplaneSet_iff]
  have hmem₁ : x - x₀ ∈ LinearMap.ker h₁.1 ↔ h₁.1 x = h₁.2 := by
    rw [LinearMap.mem_ker, map_sub, hx₁, sub_eq_zero]
  have hmem₂ : x - x₀ ∈ LinearMap.ker h₂.1 ↔ h₂.1 x = h₂.2 := by
    rw [LinearMap.mem_ker, map_sub, hx₂, sub_eq_zero]
  rw [← hmem₁, ← hmem₂, hker_eq]

/-- A set-preserving order isomorphism of affine flats pulls back every nonempty nonzero hyperplane
of `C₂` to a hyperplane of `C₁` with identical point set. -/
lemma exists_hyperplaneSet_eq_of_orderIso {K ι₁ ι₂ : Type*} [Field K] {d : ℕ}
    [Fintype ι₁] [Fintype ι₂]
    {C₁ : ι₁ → ((Fin (d + 1) → K) →ₗ[K] K) × K}
    {C₂ : ι₂ → ((Fin (d + 1) → K) →ₗ[K] K) × K}
    (e : AffineFlat C₁ ≃o AffineFlat C₂) (he : ∀ Z, (e Z).set = Z.set)
    (k : ι₂) (hk : (C₂ k).1 ≠ 0) (hne : (affineHyperplaneSet (C₂ k)).Nonempty) :
    ∃ j : ι₁, (C₁ j).1 ≠ 0 ∧ affineHyperplaneSet (C₁ j) = affineHyperplaneSet (C₂ k) := by
  classical
  let Hk : AffineFlat C₂ := ⟨OrderDual.toDual (affineHyperplaneSet (C₂ k)),
    mem_affineFlatFinset_iff.mpr ⟨hne, {k}, fun j hj ↦ (Finset.mem_singleton.mp hj) ▸ hk,
      by simp⟩⟩
  obtain ⟨⟨x₀, hx₀⟩, S, hS_nz, hSH⟩ := mem_affineFlatFinset_iff.mp (e.symm Hk).2
  have hHk_set : Hk.set = ⋂ j ∈ S, affineHyperplaneSet (C₁ j) := by
    calc Hk.set = (e (e.symm Hk)).set := by rw [e.apply_symm_apply]
      _ = (e.symm Hk).set := he (e.symm Hk)
      _ = ⋂ j ∈ S, affineHyperplaneSet (C₁ j) := hSH.symm
  have hS_ne : S.Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hHk_set
    have h_univ : (⋂ j ∈ (∅ : Finset ι₁), affineHyperplaneSet (C₁ j)) = Set.univ := by ext x; simp
    have hd_hk : affineFlatDim Hk = d + 1 := by
      rw [affineFlatDim_def, hHk_set, h_univ, vectorSpan_univ_eq_top, finrank_top]
      exact Module.finrank_fin_fun K
    have hvs : vectorSpan K Hk.set = LinearMap.ker (C₂ k).1 := by
      have hs : (⋂ i ∈ ({k} : Finset ι₂), affineHyperplaneSet (C₂ i)) = Hk.set := by
        rw [AffineFlat.set_def]; ext z; simp [Hk]
      have hi : (⨅ i ∈ ({k} : Finset ι₂), LinearMap.ker (C₂ i).1) = LinearMap.ker (C₂ k).1 := by
        ext z; simp
      exact (vectorSpan_affineFlat_eq_iInf_ker (A := C₂) (S := {k}) Hk.set_nonempty hs).trans hi
    have hd_hk' : affineFlatDim Hk + 1 = d + 1 := by
      rw [affineFlatDim_def, hvs]; exact finrank_ker_add_one_of_ne_zero hk
    omega
  obtain ⟨j₀, hj₀⟩ := hS_ne
  have hx₀' : x₀ ∈ ⋂ j ∈ S, affineHyperplaneSet (C₁ j) := hSH ▸ hx₀
  exact ⟨j₀, hS_nz j₀ hj₀, hyperplaneSet_eq_of_iInter_subset hk (hHk_set ▸ hx₀') (hS_nz j₀ hj₀)
    (by change Hk.set ⊆ _; rw [hHk_set]; exact Set.iInter₂_subset j₀ hj₀)⟩

/-- Transfer of stratum membership across `adjBaseChangeIso φ A`. -/
lemma mem_arrStratum_adjBaseChangeIso {F E : Type*} [Field F] [Field E]
    (φ : F →+* E) {d m : ℕ} (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (Z : AffineFlat (mapRingHomArr φ (inducedAdjointArr A)))
    {w : Fin (d + 1) → E}
    (hw : w ∈ arrStratum (mapRingHomArr φ (inducedAdjointArr A)) Z) :
    w ∈ arrStratum (inducedAdjointArr (mapRingHomArr φ A)) (adjBaseChangeIso φ A Z) := by
  classical
  have hset : (adjBaseChangeIso φ A Z).set = Z.set := rfl
  refine mem_arrStratum_iff.mpr ⟨hset ▸ (mem_arrStratum_iff.mp hw).1, fun k hnot hmem ↦ ?_⟩
  have hnz : (inducedAdjointArr (mapRingHomArr φ A) k).1 ≠ 0 := by
    rcases k with v | L
    · exact inducedAdjointArr_inl_lin_ne_zero _ v
    · exact inducedAdjointArr_inr_lin_ne_zero _ L
  obtain ⟨j, _, hj_eq⟩ := exists_hyperplaneSet_eq_of_orderIso
    (adjBaseChangeIso φ A) (fun _ ↦ rfl) k hnz ⟨w, hmem⟩
  exact (mem_arrStratum_iff.mp hw).2 j (fun hsub ↦ hnot (by rw [hset, ← hj_eq]; exact hsub))
    (hj_eq ▸ hmem)

private lemma mem_mapRingHomArr_inducedAdjoint_iff_subset {F K : Type*} [Field F] [Field K]
    (f : F →+* K) {d m : ℕ} (A : Fin m → ((Fin d → F) →ₗ[F] F) × F)
    (X : AffineFlat (inducedAdjointArr A)) {u : Fin (d + 1) → K}
    (hu : u ∈ arrStratum (mapRingHomArr f (inducedAdjointArr A))
      (affineFlatOrderIso_mapRingHomArr f (inducedAdjointArr A) X))
    (j₀ : zeroFlats A ⊕ oneFlats A) :
    u ∈ affineHyperplaneSet (mapRingHomArr f (inducedAdjointArr A) j₀) ↔
      X.set ⊆ affineHyperplaneSet (inducedAdjointArr A j₀) := by
  classical
  let S_X := (mem_affineFlatFinset_iff.mp X.2).2.choose
  have hS_eq : (⋂ k ∈ S_X, affineHyperplaneSet (inducedAdjointArr A k)) = X.set :=
    (mem_affineFlatFinset_iff.mp X.2).2.choose_spec.2
  have hu_iInter :
      u ∈ ⋂ k ∈ S_X, affineHyperplaneSet (mapRingHomArr f (inducedAdjointArr A) k) := by
    have hmem1 := (mem_arrStratum_iff.mp hu).1
    rwa [set_affineFlatOrderIso_mapRingHomArr] at hmem1
  have hm1 : coeffMat (mapRingHomArr f (inducedAdjointArr A)) (insert j₀ S_X) =
      (coeffMat (inducedAdjointArr A) (insert j₀ S_X)).map f := by
    ext i j; simp [coeffMat_apply, normalVec_mapRingHomArr]
  have hm2 : coeffMat (mapRingHomArr f (inducedAdjointArr A)) S_X =
      (coeffMat (inducedAdjointArr A) S_X).map f := by
    ext i j; simp [coeffMat_apply, normalVec_mapRingHomArr]
  have hm3 : augMat (mapRingHomArr f (inducedAdjointArr A)) (insert j₀ S_X) =
      (augMat (inducedAdjointArr A) (insert j₀ S_X)).map f := by
    ext i l; refine Fin.lastCases ?_ ?_ l
    · rw [Matrix.map_apply, augMat_apply, augMat_apply]; simp [mapRingHomArr_apply, hypPair_def]
    · intro j; rw [Matrix.map_apply, augMat_apply, augMat_apply]; simp [normalVec_mapRingHomArr]
  refine ⟨fun hmem ↦ ?_, fun hsub ↦ ?_⟩
  · by_contra hnot
    have hnotE : ¬ (affineFlatOrderIso_mapRingHomArr f (inducedAdjointArr A) X).set ⊆
        affineHyperplaneSet (mapRingHomArr f (inducedAdjointArr A) j₀) := by
      rw [set_affineFlatOrderIso_mapRingHomArr]; intro hsubE
      have hrkE := ((subset_hyperplane_iff_rank_eq (mapRingHomArr f (inducedAdjointArr A))
        ⟨u, hu_iInter⟩ j₀).mp hsubE).2
      rw [hm1, hm2, matrix_rank_map_ringHom, matrix_rank_map_ringHom] at hrkE
      have hne_ins : (⋂ k ∈ insert j₀ S_X,
          affineHyperplaneSet (mapRingHomArr f (inducedAdjointArr A) k)).Nonempty :=
        ⟨u, Set.mem_iInter₂.mpr fun k hk ↦ (Finset.mem_insert.mp hk).elim
          (· ▸ hmem) (fun hk' ↦ Set.mem_iInter₂.mp hu_iInter k hk')⟩
      have hsubF := ((subset_hyperplane_iff_rank_eq (inducedAdjointArr A)
        (hS_eq.symm ▸ X.set_nonempty) j₀).mpr ⟨?_, hrkE⟩)
      · exact hnot (hS_eq ▸ hsubF)
      · rw [nonempty_iInter_iff_rank_eq] at hne_ins ⊢
        rw [hm1, hm3, matrix_rank_map_ringHom, matrix_rank_map_ringHom] at hne_ins; exact hne_ins
    exact (mem_arrStratum_iff.mp hu).2 j₀ hnotE hmem
  · obtain ⟨hneF, hrkF⟩ := (subset_hyperplane_iff_rank_eq (inducedAdjointArr A)
      (hS_eq.symm ▸ X.set_nonempty) j₀).mp (hS_eq.symm ▸ hsub)
    have hsubE := ((subset_hyperplane_iff_rank_eq (mapRingHomArr f (inducedAdjointArr A))
      ⟨u, hu_iInter⟩ j₀).mpr ?_)
    · exact hsubE hu_iInter
    · rw [nonempty_iInter_iff_rank_eq] at hneF ⊢
      rw [hm1, hm2, hm3, matrix_rank_map_ringHom, matrix_rank_map_ringHom, matrix_rank_map_ringHom]
      exact ⟨hneF, hrkF⟩

/-- Compatibility of `stratumCharPoly A X` with scalar extension `φ : F →+* E` between finite
fields. -/
theorem stratumCharPoly_eq_charPolyExt_mapRingHomArr {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] (φ : F →+* E) {d m : ℕ}
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {X : AffineFlat (inducedAdjointArr A)} {α : Fin d → E} {a : E}
    (hp : Fin.snoc α a ∈ arrStratum (mapRingHomArr φ (inducedAdjointArr A))
      (affineFlatOrderIso_mapRingHomArr φ (inducedAdjointArr A) X)) :
    stratumCharPoly A X = charPolyExt (extendArr (mapRingHomArr φ A) α a) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype E := Fintype.ofFinite E
  have hA' : IsEssentialArr (mapRingHomArr φ A) := isEssentialArr_mapRingHomArr φ hA
  by_cases hex : ∃ u : (Fin d → F) × F, Fin.snoc u.1 u.2 ∈ arrStratum (inducedAdjointArr A) X
  · rw [stratumCharPoly_def, dite_eq_left hex]
    have hp_u := mem_arrStratum_adjBaseChangeIso φ A _
      (mem_arrStratum_mapRingHomArr φ hex.choose_spec)
    rw [← charPolyExt_mapRingHomArr φ (extendArr A hex.choose.1 hex.choose.2),
      ← extendArr_mapRingHomArr φ A]
    exact (stratumCharPoly_eq_charPolyExt_extendArr hA' hp_u).symm.trans
      (stratumCharPoly_eq_charPolyExt_extendArr hA'
        (mem_arrStratum_adjBaseChangeIso φ A _ hp))
  · have hfin : Nonempty (Fintype F) := ⟨inferInstance⟩
    let p := ringChar F
    have hp_prime : Fact (Nat.Prime p) := ⟨CharP.prime_ringChar (R := F)⟩
    rw [stratumCharPoly_def, dite_eq_right hex, dite_eq_left hfin]
    let hexE := exists_galoisField_ringHom_card_gt F (Fintype.card (zeroFlats A ⊕ oneFlats A))
    let k := hexE.choose
    let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
    let φ₀ : F →+* GaloisField p k := hexE.choose_spec.2.1.some
    let X₀ := affineFlatOrderIso_mapRingHomArr φ₀ (inducedAdjointArr A) X
    let hlt : Fintype.card (zeroFlats A ⊕ oneFlats A) < Fintype.card (GaloisField p k) :=
      Nat.card_eq_fintype_card (α := GaloisField p k) ▸ hexE.choose_spec.2.2
    let u₀ := (nonempty_arrStratum_of_card_lt (mapRingHomArr φ₀ (inducedAdjointArr A)) X₀
      hlt).choose
    have hu₀_mem : Fin.snoc (Fin.init u₀) (u₀ (Fin.last d)) ∈
        arrStratum (mapRingHomArr φ₀ (inducedAdjointArr A)) X₀ := by
      rw [Fin.snoc_init_self]
      exact (nonempty_arrStratum_of_card_lt _ X₀ hlt).choose_spec
    have hcharE : CharP E p := charP_of_injective_ringHom φ.injective p
    let _ : Algebra (ZMod p) F := ZMod.algebra F p
    let _ : Algebra (ZMod p) (GaloisField p k) := ZMod.algebra (GaloisField p k) p
    let _ : Algebra (ZMod p) E := ZMod.algebra E p
    let r₀ := finrank (ZMod p) (GaloisField p k)
    let r₁ := finrank (ZMod p) E
    have hr₀ : 0 < r₀ := finrank_pos
    have hr₁ : 0 < r₁ := finrank_pos
    let E_both := GaloisField p (r₀ * r₁)
    let _ : Fintype E_both := Fintype.ofFinite _
    have hmul_ne : r₀ * r₁ ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hfr_both : finrank (ZMod p) E_both = r₀ * r₁ := GaloisField.finrank p hmul_ne
    have hdvd₀ : finrank (ZMod p) (GaloisField p k) ∣ finrank (ZMod p) E_both := by
      rw [hfr_both]; exact dvd_mul_right r₀ r₁
    let ψ₀ : GaloisField p k →+* E_both := (FiniteField.nonempty_algHom_of_finrank_dvd
      (F := ZMod p) (K := GaloisField p k) (L := E_both) hdvd₀).some.toRingHom
    let _ : Algebra F E := RingHom.toAlgebra φ
    let _ : Algebra F E_both := RingHom.toAlgebra (ψ₀.comp φ₀)
    have hdvdF : finrank F E ∣ finrank F E_both := by
      have hm1 := Module.finrank_mul_finrank (ZMod p) F E
      have hm2 : finrank (ZMod p) F * finrank F E_both = r₀ * r₁ :=
        (Module.finrank_mul_finrank (ZMod p) F E_both).trans hfr_both
      change finrank (ZMod p) F * finrank F E = r₁ at hm1
      have hmul_eq : finrank (ZMod p) F * finrank F E_both =
          finrank (ZMod p) F * (finrank F E * r₀) := by
        calc finrank (ZMod p) F * finrank F E_both = r₀ * r₁ := hm2
          _ = r₀ * (finrank (ZMod p) F * finrank F E) := by rw [hm1]
          _ = finrank (ZMod p) F * (finrank F E * r₀) := by ring
      exact ⟨r₀, Nat.eq_of_mul_eq_mul_left finrank_pos hmul_eq⟩
    let g : E →ₐ[F] E_both := (FiniteField.nonempty_algHom_of_finrank_dvd hdvdF).some
    let ψ₁ : E →+* E_both := g.toRingHom
    have hcomp : ψ₁.comp φ = ψ₀.comp φ₀ := RingHom.ext fun x ↦ g.commutes x
    have h_eq₀ := mem_arrStratum_mapRingHomArr ψ₀
      (mem_arrStratum_adjBaseChangeIso φ₀ A X₀ hu₀_mem)
    have h_eq₁ := mem_arrStratum_mapRingHomArr ψ₁
      (mem_arrStratum_adjBaseChangeIso φ A _ hp)
    rw [← charPolyExt_mapRingHomArr ψ₀, ← extendArr_mapRingHomArr ψ₀,
      ← charPolyExt_mapRingHomArr ψ₁, ← extendArr_mapRingHomArr ψ₁]
    let A_both := mapRingHomArr (ψ₁.comp φ) A
    have hA_both₁ : mapRingHomArr ψ₁ (mapRingHomArr φ A) = A_both := mapRingHomArr_comp φ ψ₁ A
    have hA_both₀ : mapRingHomArr ψ₀ (mapRingHomArr φ₀ A) = A_both := by
      rw [mapRingHomArr_comp, ← hcomp]
    let X₁ := adjBaseChangeIso ψ₁ (mapRingHomArr φ A)
      (affineFlatOrderIso_mapRingHomArr ψ₁ (inducedAdjointArr (mapRingHomArr φ A))
        (adjBaseChangeIso φ A (affineFlatOrderIso_mapRingHomArr φ (inducedAdjointArr A) X)))
    let X₀' := adjBaseChangeIso ψ₀ (mapRingHomArr φ₀ A)
      (affineFlatOrderIso_mapRingHomArr ψ₀ (inducedAdjointArr (mapRingHomArr φ₀ A))
        (adjBaseChangeIso φ₀ A X₀))
    let Y₁ : AffineFlat (inducedAdjointArr A_both) := ⟨X₁.1, hA_both₁ ▸ X₁.2⟩
    let Y₀ : AffineFlat (inducedAdjointArr A_both) := ⟨X₀'.1, hA_both₀ ▸ X₀'.2⟩
    let w₁ : Fin (d + 1) → E_both := Fin.snoc (fun j ↦ ψ₁ (α j)) (ψ₁ a)
    let w₀ : Fin (d + 1) → E_both :=
      Fin.snoc (fun j ↦ ψ₀ (Fin.init u₀ j)) (ψ₀ (u₀ (Fin.last d)))
    have h_tr : ∀ (B₁ B₂ : Fin m → ((Fin d → E_both) →ₗ[E_both] E_both) × E_both)
        (hB : B₁ = B₂) (Z₁ : AffineFlat (inducedAdjointArr B₁))
        (Z₂ : AffineFlat (inducedAdjointArr B₂)) (w : Fin (d + 1) → E_both),
        Z₁.1 = Z₂.1 → w ∈ arrStratum (inducedAdjointArr B₁) Z₁ →
        w ∈ arrStratum (inducedAdjointArr B₂) Z₂ := by
      rintro B₁ _ rfl Z₁ Z₂ _ hZ; obtain rfl := AffineFlat.ext hZ; exact id
    have hw₁_mem : w₁ ∈ arrStratum (inducedAdjointArr A_both) Y₁ :=
      h_tr _ _ hA_both₁ X₁ Y₁ w₁ rfl
        (mem_arrStratum_adjBaseChangeIso ψ₁ (mapRingHomArr φ A) _ h_eq₁)
    have hw₀_mem : w₀ ∈ arrStratum (inducedAdjointArr A_both) Y₀ :=
      h_tr _ _ hA_both₀ X₀' Y₀ w₀ rfl
        (mem_arrStratum_adjBaseChangeIso ψ₀ (mapRingHomArr φ₀ A) _ h_eq₀)
    have h_same_hyp : ∀ k : zeroFlats A_both ⊕ oneFlats A_both,
        (w₁ ∈ affineHyperplaneSet (inducedAdjointArr A_both k)) ↔
          (w₀ ∈ affineHyperplaneSet (inducedAdjointArr A_both k)) := by
      intro k
      have hnz : (inducedAdjointArr A_both k).1 ≠ 0 := by
        rcases k with v | L
        · exact inducedAdjointArr_inl_lin_ne_zero _ v
        · exact inducedAdjointArr_inr_lin_ne_zero _ L
      have h0_k : (0 : Fin (d + 1) → E_both) ∈
          affineHyperplaneSet (inducedAdjointArr A_both k) := by
        rcases k with v | L <;> simp [inducedAdjointArr_inl, inducedAdjointArr_inr, hypPair_def]
      obtain ⟨j₀, _, hj₀_eq⟩ := exists_hyperplaneSet_eq_of_orderIso
        (adjBaseChangeIso (ψ₁.comp φ) A) (fun _ ↦ rfl) k hnz ⟨0, h0_k⟩
      rw [← hj₀_eq]
      have hw₁_iff :
          w₁ ∈ affineHyperplaneSet (mapRingHomArr (ψ₁.comp φ) (inducedAdjointArr A) j₀) ↔
            X.set ⊆ affineHyperplaneSet (inducedAdjointArr A j₀) := by
        let sα : Fin (d + 1) → E := Fin.snoc α a
        have h1 : ∀ i, ψ₁ (sα i) = w₁ i := fun i ↦
          Fin.lastCases (by simp [w₁, sα]) (fun j ↦ by simp [w₁, sα]) i
        rw [← mapRingHomArr_comp φ ψ₁]
        have h_step1 :
            w₁ ∈ affineHyperplaneSet
                (mapRingHomArr ψ₁ (mapRingHomArr φ (inducedAdjointArr A)) j₀) ↔
              sα ∈ affineHyperplaneSet (mapRingHomArr φ (inducedAdjointArr A) j₀) := by
          rw [mem_affineHyperplaneSet_iff, mem_affineHyperplaneSet_iff, mapRingHomArr_apply,
            hypPair_def]
          simp only [dotForm_apply, ← h1, ← map_mul, ← map_sum]
          have hsum := LinearMap.congr_fun
            (dotForm_normalVec (mapRingHomArr φ (inducedAdjointArr A)) j₀) sα
          rw [dotForm_apply] at hsum; rw [hsum]; exact ψ₁.injective.eq_iff
        rw [h_step1]; exact mem_mapRingHomArr_inducedAdjoint_iff_subset φ A X hp j₀
      have hw₀_iff :
          w₀ ∈ affineHyperplaneSet (mapRingHomArr (ψ₁.comp φ) (inducedAdjointArr A) j₀) ↔
            X.set ⊆ affineHyperplaneSet (inducedAdjointArr A j₀) := by
        have h0 : ∀ i, ψ₀ (u₀ i) = w₀ i := fun i ↦
          Fin.lastCases (by simp [w₀]) (fun j ↦ by simp [w₀, Fin.init]) i
        rw [hcomp, ← mapRingHomArr_comp φ₀ ψ₀]
        have h_step0 :
            w₀ ∈ affineHyperplaneSet
                (mapRingHomArr ψ₀ (mapRingHomArr φ₀ (inducedAdjointArr A)) j₀) ↔
              u₀ ∈ affineHyperplaneSet (mapRingHomArr φ₀ (inducedAdjointArr A) j₀) := by
          rw [mem_affineHyperplaneSet_iff, mem_affineHyperplaneSet_iff, mapRingHomArr_apply,
            hypPair_def]
          simp only [dotForm_apply, ← h0, ← map_mul, ← map_sum]
          have hsum := LinearMap.congr_fun
            (dotForm_normalVec (mapRingHomArr φ₀ (inducedAdjointArr A)) j₀) u₀
          rw [dotForm_apply] at hsum; rw [hsum]; exact ψ₀.injective.eq_iff
        rw [h_step0]
        exact mem_mapRingHomArr_inducedAdjoint_iff_subset φ₀ A X
          (nonempty_arrStratum_of_card_lt _ X₀ hlt).choose_spec j₀
      exact hw₁_iff.trans hw₀_iff.symm
    have hY_eq : Y₁ = Y₀ := by
      have hle01 : Y₀ ≤ Y₁ := by
        rw [← (mem_arrStratum_iff_stratumFlat_eq _ w₁ Y₁).mp hw₁_mem, le_stratumFlat_iff]
        obtain ⟨_, S₀, _, hS₀⟩ := mem_affineFlatFinset_iff.mp Y₀.2
        rw [AffineFlat.set_def, ← hS₀]; refine Set.mem_iInter₂.mpr fun k hk ↦ (h_same_hyp k).mpr ?_
        have hw₀Y₀ := (mem_arrStratum_iff.mp hw₀_mem).1
        rw [AffineFlat.set_def, ← hS₀] at hw₀Y₀; exact Set.mem_iInter₂.mp hw₀Y₀ k hk
      have hle10 : Y₁ ≤ Y₀ := by
        rw [← (mem_arrStratum_iff_stratumFlat_eq _ w₀ Y₀).mp hw₀_mem, le_stratumFlat_iff]
        obtain ⟨_, S₁, _, hS₁⟩ := mem_affineFlatFinset_iff.mp Y₁.2
        rw [AffineFlat.set_def, ← hS₁]; refine Set.mem_iInter₂.mpr fun k hk ↦ (h_same_hyp k).mp ?_
        have hw₁Y₁ := (mem_arrStratum_iff.mp hw₁_mem).1
        rw [AffineFlat.set_def, ← hS₁] at hw₁Y₁; exact Set.mem_iInter₂.mp hw₁Y₁ k hk
      exact le_antisymm hle10 hle01
    have hw₁_mem' : w₁ ∈ arrStratum (inducedAdjointArr A_both) Y₀ := hY_eq ▸ hw₁_mem
    have h_both_ess : IsEssentialArr A_both := isEssentialArr_mapRingHomArr (ψ₁.comp φ) hA
    rw [hA_both₁, hA_both₀]
    exact (stratumCharPoly_eq_charPolyExt_extendArr h_both_ess hw₀_mem).symm.trans
      (stratumCharPoly_eq_charPolyExt_extendArr h_both_ess hw₁_mem')

end StratumBaseChange

end Papers.arxiv_2308_09885
