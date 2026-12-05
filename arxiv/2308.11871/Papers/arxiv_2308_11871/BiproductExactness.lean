module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wajid Mannan, "Homotopy types of truncated
   projective resolutions", arXiv:2308.11871, https://arxiv.org/abs/2308.11871, DOI:
   https://doi.org/10.4310/HHA.2007.v9.n2.a16. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11871.Stabilization
public import TauCeti.Algebra.Homology.ShortComplex.Biproduct

/-!
# Biproduct Exactness and the Two-by-Two Comparison Matrix

This module establishes the homological exactness and block-matrix isomorphism lemmas needed for
the inductive comparison argument in Section 2 of W. H. Mannan, *"Homotopy types of truncated
projective resolutions"* (`arXiv:2308.11871`, *Homology, Homotopy and Applications* 9(2), 445–449,
2007):

- `shortComplexExact_biprod_mk` and `shortComplexExact_biprod`: binary biproducts of exact short
  complexes in any preadditive category with binary biproducts are exact.
- `mannanMatrixIso`: the two-by-two block isomorphism `A ⊞ B ≅ B ⊞ A` built from `f : A ⟶ B`
  and `g : B ⟶ A`, together with its component injection and `fst`-intertwining laws.
- `stabilizeAltDiff_zero_comp_aug`, `exact_stabilizeAltDiff_aug`, and
  `exact_stabilizeAltDiff_succ`: exactness of the stabilized differentials `δ_{i+1}` at the
  augmentation degree `0` and at positive degrees `k + 1`.

## Main declarations

- `Papers.arxiv_2308_11871.shortComplexExact_biprod_mk`,
  `Papers.arxiv_2308_11871.shortComplexExact_biprod`.
- `Papers.arxiv_2308_11871.mannanMatrixIso`,
  `Papers.arxiv_2308_11871.mannanMatrixIso_hom_comp_fst_comp`,
  `Papers.arxiv_2308_11871.mannanMatrixIso_inv_comp_fst_comp`.
- `Papers.arxiv_2308_11871.stabilizeAltDiff_zero_comp_aug`,
  `Papers.arxiv_2308_11871.exact_stabilizeAltDiff_aug`,
  `Papers.arxiv_2308_11871.exact_stabilizeAltDiff_succ`.

## Source correspondence

- `main.tex`:
  - Section 2 two-by-two invertible comparison matrix (lines 278–287, 346–355): `mannanMatrixIso`.
  - Section 2 exactness of the stabilized sequences (lines 231–257, 326–340):
    `exact_stabilizeAltDiff_aug`, `exact_stabilizeAltDiff_succ`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_11871

open CategoryTheory Category Limits ZeroObject

section BiproductExactness

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

/-- The binary biproduct short complex formed by `biprod.map S₁.f S₂.f` and
`biprod.map S₁.g S₂.g` is exact whenever `S₁` and `S₂` are exact. -/
theorem shortComplexExact_biprod_mk (S₁ S₂ : ShortComplex C) (h₁ : S₁.Exact) (h₂ : S₂.Exact) :
    (ShortComplex.mk (biprod.map S₁.f S₂.f) (biprod.map S₁.g S₂.g)
      (by apply biprod.hom_ext' <;> simp [reassoc_of% S₁.zero, reassoc_of% S₂.zero])).Exact := by
  let S := ShortComplex.mk (biprod.map S₁.f S₂.f) (biprod.map S₁.g S₂.g)
    (by apply biprod.hom_ext' <;> simp [reassoc_of% S₁.zero, reassoc_of% S₂.zero])
  have hs₁ : S₁.HasHomology := h₁.hasHomology
  have hs₂ : S₂.HasHomology := h₂.hasHomology
  let d₁ := S₁.homologyData
  let d₂ := S₂.homologyData
  have hz₁ : IsZero d₁.left.H := d₁.exact_iff.1 h₁
  have hz₂ : IsZero d₂.left.H := d₂.exact_iff.1 h₂
  have hzL : IsZero (d₁.left.H ⊞ d₂.left.H) := (biprod_isZero_iff _ _).2 ⟨hz₁, hz₂⟩
  have hz₁R : IsZero d₁.right.H := IsZero.of_iso hz₁ d₁.iso.symm
  have hz₂R : IsZero d₂.right.H := IsZero.of_iso hz₂ d₂.iso.symm
  have hzR : IsZero (d₁.right.H ⊞ d₂.right.H) := (biprod_isZero_iff _ _).2 ⟨hz₁R, hz₂R⟩
  have hepi₁ : Epi d₁.left.f' := h₁.epi_f' d₁.left
  have hepi₂ : Epi d₂.left.f' := h₂.epi_f' d₂.left
  have hmono₁ : Mono d₁.right.g' := h₁.mono_g' d₁.right
  have hmono₂ : Mono d₂.right.g' := h₂.mono_g' d₂.right
  have wi : biprod.map d₁.left.i d₂.left.i ≫ S.g = 0 := by
    dsimp [S]
    apply biprod.hom_ext' <;> simp [reassoc_of% d₁.left.wi, reassoc_of% d₂.left.wi]
  have hi : IsLimit (KernelFork.ofι (biprod.map d₁.left.i d₂.left.i) wi) :=
    KernelFork.IsLimit.ofι _ _
      (fun k hk ↦ biprod.lift
        (d₁.left.liftK (k ≫ biprod.fst) (by
          have h := hk =≫ (biprod.fst : S₁.X₃ ⊞ S₂.X₃ ⟶ S₁.X₃)
          dsimp [S] at h
          rw [Category.assoc, biprod.map_fst, zero_comp, ← Category.assoc] at h
          exact h))
        (d₂.left.liftK (k ≫ biprod.snd) (by
          have h := hk =≫ (biprod.snd : S₁.X₃ ⊞ S₂.X₃ ⟶ S₂.X₃)
          dsimp [S] at h
          rw [Category.assoc, biprod.map_snd, zero_comp, ← Category.assoc] at h
          exact h)))
      (fun _ _ ↦ by apply biprod.hom_ext <;> simp)
      (fun _ _ _ hb ↦ by
        apply biprod.hom_ext
        · rw [← cancel_mono d₁.left.i, Category.assoc, ← biprod.map_fst, ← Category.assoc, hb,
            biprod.lift_fst, d₁.left.liftK_i]
        · rw [← cancel_mono d₂.left.i, Category.assoc, ← biprod.map_snd, ← Category.assoc, hb,
            biprod.lift_snd, d₂.left.liftK_i])
  have hf' : hi.lift (KernelFork.ofι S.f S.zero) = biprod.map d₁.left.f' d₂.left.f' := by
    have hι := Fork.IsLimit.lift_ι (t := KernelFork.ofι S.f S.zero) hi
    simp only [KernelFork.ι_ofι] at hι
    apply biprod.hom_ext
    · rw [← cancel_mono d₁.left.i, Category.assoc, ← biprod.map_fst (g := d₂.left.i),
        ← Category.assoc, hι]
      dsimp [S]
      rw [biprod.map_fst, biprod.map_fst, Category.assoc, d₁.left.f'_i]
    · rw [← cancel_mono d₂.left.i, Category.assoc, ← biprod.map_snd (f := d₁.left.i),
        ← Category.assoc, hι]
      dsimp [S]
      rw [biprod.map_snd, biprod.map_snd, Category.assoc, d₂.left.f'_i]
  have wπ : hi.lift (KernelFork.ofι S.f S.zero) ≫ biprod.map d₁.left.π d₂.left.π = 0 := by
    rw [hf']
    apply biprod.hom_ext' <;> simp
  have hπ : IsColimit (CokernelCofork.ofπ (biprod.map d₁.left.π d₂.left.π) wπ) :=
    CokernelCofork.IsColimit.ofπ _ _
      (fun _ _ ↦ 0)
      (fun k hk ↦ by
        rw [comp_zero]
        symm
        apply biprod.hom_ext'
        · rw [comp_zero]
          apply (cancel_epi d₁.left.f').mp
          rw [comp_zero]
          rw [hf'] at hk
          have h := (biprod.inl : S₁.X₁ ⟶ S₁.X₁ ⊞ S₂.X₁) ≫= hk
          rw [biprod.inl_map_assoc, comp_zero] at h
          exact h
        · rw [comp_zero]
          apply (cancel_epi d₂.left.f').mp
          rw [comp_zero]
          rw [hf'] at hk
          have h := (biprod.inr : S₂.X₁ ⟶ S₁.X₁ ⊞ S₂.X₁) ≫= hk
          rw [biprod.inr_map_assoc, comp_zero] at h
          exact h)
      (fun _ _ _ _ ↦ hzL.eq_of_src _ _)
  let hdL : S.LeftHomologyData :=
    { K := d₁.left.K ⊞ d₂.left.K
      H := d₁.left.H ⊞ d₂.left.H
      i := biprod.map d₁.left.i d₂.left.i
      π := biprod.map d₁.left.π d₂.left.π
      wi := wi
      hi := hi
      wπ := wπ
      hπ := hπ }
  have wp : S.f ≫ biprod.map d₁.right.p d₂.right.p = 0 := by
    dsimp [S]
    apply biprod.hom_ext' <;> simp [reassoc_of% d₁.right.wp, reassoc_of% d₂.right.wp]
  have hp : IsColimit (CokernelCofork.ofπ (biprod.map d₁.right.p d₂.right.p) wp) :=
    CokernelCofork.IsColimit.ofπ _ _
      (fun k hk ↦ biprod.desc
        (d₁.right.descQ (biprod.inl ≫ k) (by
          have h := (biprod.inl : S₁.X₁ ⟶ S₁.X₁ ⊞ S₂.X₁) ≫= hk
          dsimp [S] at h
          rw [biprod.inl_map_assoc, comp_zero] at h
          exact h))
        (d₂.right.descQ (biprod.inr ≫ k) (by
          have h := (biprod.inr : S₂.X₁ ⟶ S₁.X₁ ⊞ S₂.X₁) ≫= hk
          dsimp [S] at h
          rw [biprod.inr_map_assoc, comp_zero] at h
          exact h)))
      (fun _ _ ↦ by apply biprod.hom_ext' <;> simp)
      (fun _ _ _ hb ↦ by
        apply biprod.hom_ext'
        · rw [← cancel_epi d₁.right.p, ← biprod.inl_map_assoc, hb,
            biprod.inl_desc, d₁.right.p_descQ]
        · rw [← cancel_epi d₂.right.p, ← biprod.inr_map_assoc, hb,
            biprod.inr_desc, d₂.right.p_descQ])
  have hg' : hp.desc (CokernelCofork.ofπ S.g S.zero) = biprod.map d₁.right.g' d₂.right.g' := by
    have hπ := Cofork.IsColimit.π_desc (t := CokernelCofork.ofπ S.g S.zero) hp
    simp only [CokernelCofork.π_ofπ] at hπ
    apply biprod.hom_ext'
    · rw [← cancel_epi d₁.right.p, ← biprod.inl_map_assoc (g := d₂.right.p), hπ]
      dsimp [S]
      rw [biprod.inl_map, biprod.inl_map, d₁.right.p_g'_assoc]
    · rw [← cancel_epi d₂.right.p, ← biprod.inr_map_assoc (f := d₁.right.p), hπ]
      dsimp [S]
      rw [biprod.inr_map, biprod.inr_map, d₂.right.p_g'_assoc]
  have wι : biprod.map d₁.right.ι d₂.right.ι ≫ hp.desc (CokernelCofork.ofπ S.g S.zero) = 0 := by
    rw [hg']
    apply biprod.hom_ext' <;> simp
  have hι : IsLimit (KernelFork.ofι (biprod.map d₁.right.ι d₂.right.ι) wι) :=
    KernelFork.IsLimit.ofι _ _
      (fun _ _ ↦ 0)
      (fun k hk ↦ by
        rw [zero_comp]
        symm
        apply biprod.hom_ext
        · rw [zero_comp]
          apply (cancel_mono d₁.right.g').mp
          rw [zero_comp]
          rw [hg'] at hk
          have h := hk =≫ (biprod.fst : S₁.X₃ ⊞ S₂.X₃ ⟶ S₁.X₃)
          rw [Category.assoc, biprod.map_fst, zero_comp, ← Category.assoc] at h
          exact h
        · rw [zero_comp]
          apply (cancel_mono d₂.right.g').mp
          rw [zero_comp]
          rw [hg'] at hk
          have h := hk =≫ (biprod.snd : S₁.X₃ ⊞ S₂.X₃ ⟶ S₂.X₃)
          rw [Category.assoc, biprod.map_snd, zero_comp, ← Category.assoc] at h
          exact h)
      (fun _ _ _ _ ↦ hzR.eq_of_tgt _ _)
  let hdR : S.RightHomologyData :=
    { Q := d₁.right.Q ⊞ d₂.right.Q
      H := d₁.right.H ⊞ d₂.right.H
      p := biprod.map d₁.right.p d₂.right.p
      ι := biprod.map d₁.right.ι d₂.right.ι
      wp := wp
      hp := hp
      wι := wι
      hι := hι }
  let hd : S.HomologyData :=
    { left := hdL
      right := hdR
      iso := biprod.mapIso d₁.iso d₂.iso
      comm := by
        dsimp [hdL, hdR]
        apply biprod.hom_ext' <;> simp [reassoc_of% d₁.comm, reassoc_of% d₂.comm] }
  exact ⟨hd, hzL⟩

/-- The componentwise binary biproduct `S₁.biprod S₂` of two exact short complexes is exact. -/
theorem shortComplexExact_biprod (S₁ S₂ : ShortComplex C) (h₁ : S₁.Exact) (h₂ : S₂.Exact) :
    (S₁.biprod S₂).Exact :=
  shortComplexExact_biprod_mk S₁ S₂ h₁ h₂

end BiproductExactness

section MannanMatrix

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

private def mannanMatrixHom {A B : C} (f : A ⟶ B) (g : B ⟶ A) : A ⊞ B ⟶ B ⊞ A :=
  biprod.desc (biprod.lift f (𝟙 A)) (biprod.lift (𝟙 B - g ≫ f) (-g))

private lemma mannanMatrixHom_comp_mannanMatrixHom {A B : C} (f : A ⟶ B) (g : B ⟶ A) :
    mannanMatrixHom f g ≫ mannanMatrixHom g f = 𝟙 (A ⊞ B) := by
  dsimp only [mannanMatrixHom]
  apply biprod.hom_ext'
  · rw [biprod.inl_desc_assoc, Category.comp_id]
    apply biprod.hom_ext
    · simp [Preadditive.add_comp, Category.assoc]
    · simp [Preadditive.add_comp, Category.assoc]
  · rw [biprod.inr_desc_assoc, Category.comp_id]
    apply biprod.hom_ext
    · simp only [biprod.lift_desc, Preadditive.add_comp, Category.assoc, biprod.lift_fst,
        Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.neg_comp, Category.id_comp,
        Category.comp_id, neg_sub, biprod.inr_fst]
      abel
    · simp [Preadditive.add_comp, Category.assoc]

/-- The two-by-two Mannan comparison matrix isomorphism `A ⊞ B ≅ B ⊞ A` associated to
`f : A ⟶ B` and `g : B ⟶ A`, acting by `[[f, 1 - g ≫ f], [1, -g]]` on `A ⊞ B`. -/
def mannanMatrixIso {A B : C} (f : A ⟶ B) (g : B ⟶ A) : A ⊞ B ≅ B ⊞ A where
  hom := mannanMatrixHom f g
  inv := mannanMatrixHom g f
  hom_inv_id := mannanMatrixHom_comp_mannanMatrixHom f g
  inv_hom_id := mannanMatrixHom_comp_mannanMatrixHom g f

@[reassoc (attr := simp)]
lemma inl_comp_mannanMatrixIso_hom {A B : C} (f : A ⟶ B) (g : B ⟶ A) :
    (biprod.inl : A ⟶ A ⊞ B) ≫ (mannanMatrixIso f g).hom = biprod.lift f (𝟙 A) := by
  dsimp only [mannanMatrixIso, mannanMatrixHom]
  exact biprod.inl_desc _ _

@[reassoc (attr := simp)]
lemma inr_comp_mannanMatrixIso_hom {A B : C} (f : A ⟶ B) (g : B ⟶ A) :
    (biprod.inr : B ⟶ A ⊞ B) ≫ (mannanMatrixIso f g).hom = biprod.lift (𝟙 B - g ≫ f) (-g) := by
  dsimp only [mannanMatrixIso, mannanMatrixHom]
  exact biprod.inr_desc _ _

@[reassoc (attr := simp)]
lemma inl_comp_mannanMatrixIso_inv {A B : C} (f : A ⟶ B) (g : B ⟶ A) :
    (biprod.inl : B ⟶ B ⊞ A) ≫ (mannanMatrixIso f g).inv = biprod.lift g (𝟙 B) := by
  dsimp only [mannanMatrixIso, mannanMatrixHom]
  exact biprod.inl_desc _ _

@[reassoc (attr := simp)]
lemma inr_comp_mannanMatrixIso_inv {A B : C} (f : A ⟶ B) (g : B ⟶ A) :
    (biprod.inr : A ⟶ B ⊞ A) ≫ (mannanMatrixIso f g).inv = biprod.lift (𝟙 A - f ≫ g) (-f) := by
  dsimp only [mannanMatrixIso, mannanMatrixHom]
  exact biprod.inr_desc _ _

/-- Forward `fst`-intertwining property of `mannanMatrixIso f g` given `f ≫ α = β` and
`g ≫ β = α`. -/
@[reassoc]
lemma mannanMatrixIso_hom_comp_fst_comp {A B Z : C} (f : A ⟶ B) (g : B ⟶ A)
    (α : B ⟶ Z) (β : A ⟶ Z) (hf : f ≫ α = β) (hg : g ≫ β = α) :
    (mannanMatrixIso f g).hom ≫ biprod.fst ≫ α = biprod.fst ≫ β := by
  apply biprod.hom_ext'
  · simp [hf]
  · simp [hg, hf]

/-- Inverse `fst`-intertwining property of `mannanMatrixIso f g` given `f ≫ α = β` and
`g ≫ β = α`. -/
@[reassoc]
lemma mannanMatrixIso_inv_comp_fst_comp {A B Z : C} (f : A ⟶ B) (g : B ⟶ A)
    (α : B ⟶ Z) (β : A ⟶ Z) (hf : f ≫ α = β) (hg : g ≫ β = α) :
    (mannanMatrixIso f g).inv ≫ biprod.fst ≫ β = biprod.fst ≫ α := by
  rw [Iso.inv_comp_eq, mannanMatrixIso_hom_comp_fst_comp f g α β hf hg]

end MannanMatrix

section StabilizationExactness

section Helpers

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

private lemma stabilizeAltObjZeroIso_inv_eq (P Q : ℕ → C) :
    (stabilizeAltObjZeroIso P Q).inv = stabilizeAltIncl P Q 0 := by
  rw [← Category.id_comp (stabilizeAltObjZeroIso P Q).inv,
    ← stabilizeAltIncl_zero_comp_zeroIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

@[reassoc]
private lemma inl_comp_stabilizeAltObjSuccIso_inv (P Q : ℕ → C) (i : ℕ) :
    (biprod.inl : stabilizeAltObj Q P i ⟶ stabilizeAltObj Q P i ⊞ P (i + 1)) ≫
      (stabilizeAltObjSuccIso P Q i).inv = stabilizeAltPrevIncl P Q i := by
  rw [Iso.comp_inv_eq, stabilizeAltPrevIncl_comp_stabilizeAltObjSuccIso_hom]

@[reassoc]
private lemma inr_comp_stabilizeAltObjSuccIso_inv (P Q : ℕ → C) (i : ℕ) :
    (biprod.inr : P (i + 1) ⟶ stabilizeAltObj Q P i ⊞ P (i + 1)) ≫
      (stabilizeAltObjSuccIso P Q i).inv = stabilizeAltIncl P Q (i + 1) := by
  rw [Iso.comp_inv_eq, stabilizeAltIncl_comp_stabilizeAltObjSuccIso_hom]

end Helpers

section ZeroAug

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

/-- The degree-`0` stabilized differential `stabilizeAltDiff P Q 0` composed with the
augmentation `biprod.fst ≫ (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε` vanishes whenever
`P.d 1 0 ≫ ε = 0`. -/
@[reassoc]
lemma stabilizeAltDiff_zero_comp_aug (P Q : ChainComplex C ℕ) {M : C}
    (ε : P.X 0 ⟶ M) (w : P.d 1 0 ≫ ε = 0) :
    stabilizeAltDiff P Q 0 ≫ biprod.fst ≫ (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε = 0 := by
  apply stabilizeAltObj_succ_hom_ext
  · rw [stabilizeAltPrevIncl_comp_stabilizeAltDiff_assoc, biprod.inr_fst_assoc, zero_comp,
      comp_zero]
  · rw [stabilizeAltIncl_succ_comp_stabilizeAltDiff_assoc, biprod.inl_fst_assoc,
      stabilizeAltIncl_zero_comp_zeroIso_hom_assoc, w, comp_zero]

end ZeroAug

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Exactness of the degree-`0` stabilized differential `stabilizeAltDiff P Q 0` followed by the
augmentation `biprod.fst ≫ (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε`. -/
theorem exact_stabilizeAltDiff_aug (P Q : ChainComplex C ℕ) {M : C}
    (ε : P.X 0 ⟶ M) (w : P.d 1 0 ≫ ε = 0)
    (hP₀ : (ShortComplex.mk (P.d 1 0) ε w).Exact) :
    (ShortComplex.mk (stabilizeAltDiff P Q 0)
      (biprod.fst ≫ (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε)
      (stabilizeAltDiff_zero_comp_aug P Q ε w)).Exact := by
  let A₁ := ShortComplex.mk (P.d 1 0) ε w
  let A₂ := ShortComplex.mk (𝟙 (Q.X 0)) (0 : Q.X 0 ⟶ 0) comp_zero
  have hA₂ : A₂.Exact :=
    (ShortComplex.Splitting.ofIsIsoOfIsZero A₂ inferInstance (Limits.isZero_zero C)).exact
  have hB := shortComplexExact_biprod A₁ A₂ hP₀ hA₂
  let e₁ : P.X 1 ⊞ Q.X 0 ≅ stabilizeAltObj P.X Q.X 1 :=
    biprod.braiding' (P.X 1) (Q.X 0) ≪≫
      biprod.mapIso (stabilizeAltObjZeroIso Q.X P.X).symm (Iso.refl _) ≪≫
      (stabilizeAltObjSuccIso P.X Q.X 0).symm
  let e₂ : P.X 0 ⊞ Q.X 0 ≅ stabilizeAltObj P.X Q.X 0 ⊞ stabilizeAltObj Q.X P.X 0 :=
    biprod.mapIso (stabilizeAltObjZeroIso P.X Q.X).symm (stabilizeAltObjZeroIso Q.X P.X).symm
  let e₃ : M ⊞ (0 : C) ≅ M := (isoBiprodZero (Limits.isZero_zero C)).symm
  have hf : e₁.hom ≫ stabilizeAltDiff P Q 0 = (A₁.biprod A₂).f ≫ e₂.hom := by
    change e₁.hom ≫ stabilizeAltDiff P Q 0 = biprod.map (P.d 1 0) (𝟙 (Q.X 0)) ≫ e₂.hom
    apply biprod.hom_ext'
    · simp only [e₁, e₂, Iso.trans_hom, Iso.symm_hom, biprod.braiding'_hom, biprod.mapIso_hom,
        Category.assoc, biprod.inl_desc_assoc, biprod.inr_map_assoc, Iso.refl_hom,
        Category.id_comp, inr_comp_stabilizeAltObjSuccIso_inv_assoc,
        stabilizeAltIncl_succ_comp_stabilizeAltDiff, biprod.inl_map_assoc, biprod.inl_map,
        stabilizeAltObjZeroIso_inv_eq]
    · simp only [e₁, e₂, Iso.trans_hom, Iso.symm_hom, biprod.braiding'_hom, biprod.mapIso_hom,
        Category.assoc, biprod.inr_desc_assoc, biprod.inl_map_assoc,
        inl_comp_stabilizeAltObjSuccIso_inv_assoc, stabilizeAltPrevIncl_comp_stabilizeAltDiff,
        biprod.inr_map_assoc, Category.id_comp, biprod.inr_map]
  have hg : e₂.hom ≫ biprod.fst ≫ (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε =
      (A₁.biprod A₂).g ≫ e₃.hom := by
    change e₂.hom ≫ biprod.fst ≫ (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε =
      biprod.map ε (0 : Q.X 0 ⟶ 0) ≫ e₃.hom
    apply biprod.hom_ext'
    · simp only [e₂, e₃, Iso.symm_hom, biprod.mapIso_hom, isoBiprodZero_inv, biprod.inl_map_assoc,
        biprod.inl_fst_assoc, Iso.inv_hom_id_assoc, biprod.inl_fst, Category.comp_id]
    · simp only [e₂, e₃, Iso.symm_hom, biprod.mapIso_hom, isoBiprodZero_inv, biprod.inr_map_assoc,
        biprod.inr_fst_assoc, zero_comp, comp_zero]
  exact ShortComplex.exact_of_iso (ShortComplex.isoMk e₁ e₂ e₃ hf hg) hB

/-- Exactness of the stabilized differential sequence at degree `k + 1` whenever `P` is exact at
`k + 1`. -/
theorem exact_stabilizeAltDiff_succ (P Q : ChainComplex C ℕ) (k : ℕ) (hPk : P.ExactAt (k + 1)) :
    (ShortComplex.mk (stabilizeAltDiff P Q (k + 1)) (biprod.fst ≫ stabilizeAltDiff P Q k)
      (stabilizeAltDiff_comp_fst_comp_stabilizeAltDiff P Q k)).Exact := by
  let A₁ := ShortComplex.mk (P.d (k + 2) (k + 1)) (P.d (k + 1) k ≫ stabilizeAltIncl P.X Q.X k)
    (by rw [P.d_comp_d_assoc, zero_comp])
  have hPsc : (P.sc' (k + 2) (k + 1) k).Exact :=
    (P.exactAt_iff' (k + 2) (k + 1) k (by simp) (by simp)).mp hPk
  let φ : P.sc' (k + 2) (k + 1) k ⟶ A₁ :=
    ShortComplex.homMk (𝟙 (P.X (k + 2))) (𝟙 (P.X (k + 1))) (stabilizeAltIncl P.X Q.X k)
      (by simp [A₁]) (by simp [A₁])
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ.τ₃ := by change Mono (stabilizeAltIncl P.X Q.X k); infer_instance
  have hA₁ : A₁.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp hPsc
  let A₂ := ShortComplex.mk (0 : 0 ⟶ stabilizeAltObj Q.X P.X k)
    (𝟙 (stabilizeAltObj Q.X P.X k)) zero_comp
  have hA₂ : A₂.Exact :=
    (ShortComplex.Splitting.ofIsZeroOfIsIso A₂ (Limits.isZero_zero C) inferInstance).exact
  let A₃ := ShortComplex.mk (𝟙 (stabilizeAltObj Q.X P.X (k + 1)))
    (0 : stabilizeAltObj Q.X P.X (k + 1) ⟶ 0) comp_zero
  have hA₃ : A₃.Exact :=
    (ShortComplex.Splitting.ofIsIsoOfIsZero A₃ inferInstance (Limits.isZero_zero C)).exact
  have hB := shortComplexExact_biprod (A₂.biprod A₁) A₃
    (shortComplexExact_biprod A₂ A₁ hA₂ hA₁) hA₃
  let e₁ : (0 ⊞ P.X (k + 2)) ⊞ stabilizeAltObj Q.X P.X (k + 1) ≅
      stabilizeAltObj P.X Q.X (k + 2) :=
    { hom := biprod.desc (biprod.desc 0 (stabilizeAltIncl P.X Q.X (k + 2)))
        (stabilizeAltPrevIncl P.X Q.X (k + 1))
      inv := (stabilizeAltObjSuccIso P.X Q.X (k + 1)).hom ≫
        biprod.desc biprod.inr (biprod.inr ≫ biprod.inl)
      hom_inv_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext'
          · exact (Limits.isZero_zero C).eq_of_src _ _
          · simp [stabilizeAltIncl_comp_stabilizeAltObjSuccIso_hom_assoc]
        · simp [stabilizeAltPrevIncl_comp_stabilizeAltObjSuccIso_hom_assoc]
      inv_hom_id := by
        apply stabilizeAltObj_succ_hom_ext
        · simp only [Category.assoc, stabilizeAltPrevIncl_comp_stabilizeAltObjSuccIso_hom_assoc,
            biprod.inl_desc_assoc, biprod.inr_desc, Category.comp_id]
        · simp only [Category.assoc, stabilizeAltIncl_comp_stabilizeAltObjSuccIso_hom_assoc,
            biprod.inr_desc_assoc, biprod.inl_desc, biprod.inr_desc, Category.comp_id] }
  let e₂ : (stabilizeAltObj Q.X P.X k ⊞ P.X (k + 1)) ⊞ stabilizeAltObj Q.X P.X (k + 1) ≅
      stabilizeAltObj P.X Q.X (k + 1) ⊞ stabilizeAltObj Q.X P.X (k + 1) :=
    biprod.mapIso (stabilizeAltObjSuccIso P.X Q.X k).symm (Iso.refl _)
  let e₃ : (stabilizeAltObj Q.X P.X k ⊞ stabilizeAltObj P.X Q.X k) ⊞ (0 : C) ≅
      stabilizeAltObj P.X Q.X k ⊞ stabilizeAltObj Q.X P.X k :=
    (isoBiprodZero (Limits.isZero_zero C)).symm ≪≫
      biprod.braiding' (stabilizeAltObj Q.X P.X k) (stabilizeAltObj P.X Q.X k)
  have hf : e₁.hom ≫ stabilizeAltDiff P Q (k + 1) =
      ((A₂.biprod A₁).biprod A₃).f ≫ e₂.hom := by
    change e₁.hom ≫ stabilizeAltDiff P Q (k + 1) =
      biprod.map (biprod.map (0 : 0 ⟶ stabilizeAltObj Q.X P.X k) (P.d (k + 2) (k + 1)))
        (𝟙 (stabilizeAltObj Q.X P.X (k + 1))) ≫ e₂.hom
    apply biprod.hom_ext'
    · apply biprod.hom_ext'
      · exact (Limits.isZero_zero C).eq_of_src _ _
      · simp only [e₁, e₂, Iso.symm_hom, biprod.mapIso_hom, Iso.refl_hom, biprod.inl_desc_assoc,
          biprod.inr_desc_assoc, stabilizeAltIncl_succ_comp_stabilizeAltDiff, biprod.inl_map_assoc,
          biprod.inr_map_assoc, inr_comp_stabilizeAltObjSuccIso_inv_assoc, biprod.inl_map]
    · simp only [e₁, e₂, Iso.symm_hom, biprod.mapIso_hom, Iso.refl_hom, biprod.inr_desc_assoc,
        stabilizeAltPrevIncl_comp_stabilizeAltDiff, biprod.inr_map_assoc, Category.id_comp,
        biprod.inr_map]
  have hg : e₂.hom ≫ biprod.fst ≫ stabilizeAltDiff P Q k =
      ((A₂.biprod A₁).biprod A₃).g ≫ e₃.hom := by
    change e₂.hom ≫ biprod.fst ≫ stabilizeAltDiff P Q k =
      biprod.map (biprod.map (𝟙 (stabilizeAltObj Q.X P.X k))
        (P.d (k + 1) k ≫ stabilizeAltIncl P.X Q.X k)) (0 : stabilizeAltObj Q.X P.X (k + 1) ⟶ 0) ≫
        e₃.hom
    apply biprod.hom_ext'
    · apply biprod.hom_ext'
      · simp only [e₂, e₃, Iso.symm_hom, Iso.trans_hom, biprod.mapIso_hom, isoBiprodZero_inv,
          biprod.braiding'_hom, biprod.inl_map_assoc, biprod.inl_fst_assoc,
          inl_comp_stabilizeAltObjSuccIso_inv_assoc, stabilizeAltPrevIncl_comp_stabilizeAltDiff,
          Category.id_comp, biprod.inl_desc]
      · simp only [e₂, e₃, Iso.symm_hom, Iso.trans_hom, biprod.mapIso_hom, isoBiprodZero_inv,
          biprod.braiding'_hom, Category.assoc, biprod.inl_map_assoc, biprod.inl_fst_assoc,
          inr_comp_stabilizeAltObjSuccIso_inv_assoc, stabilizeAltIncl_succ_comp_stabilizeAltDiff,
          biprod.inr_map_assoc, biprod.inr_desc]
    · simp only [e₂, e₃, Iso.symm_hom, Iso.trans_hom, biprod.mapIso_hom, isoBiprodZero_inv,
        biprod.inr_map_assoc, biprod.inr_fst_assoc, zero_comp, comp_zero]
  exact ShortComplex.exact_of_iso (ShortComplex.isoMk e₁ e₂ e₃ hf hg) hB

end StabilizationExactness

end Papers.arxiv_2308_11871
