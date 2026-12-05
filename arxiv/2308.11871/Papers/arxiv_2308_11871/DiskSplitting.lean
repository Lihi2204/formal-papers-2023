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

public import PaperLib.Algebra.Homology.CanonicalDecomposition
public import PaperLib.Algebra.Homology.ElementaryDisk
public import Papers.arxiv_2308_11871.Interpolating

/-!
# Disk-Splitting Homotopy Equivalences for Truncated Stabilizations

This module constructs the chain homotopy equivalence between the top-stabilized truncated complex
`stabilizeTopChain P n (Sₙ)` and the fully stabilized complex `stabilizedFull P Q n` from
Section 2 of W. H. Mannan, *"Homotopy types of truncated projective resolutions"*
(`arXiv:2308.11871`, *Homology, Homotopy and Applications* 9(2), 445–449, 2007), by splitting off
elementary disk complexes `D(Sᵣ)` across `intermediateStabilize P Q n r` (`0 ≤ r < n`).

## Main declarations

- `Papers.arxiv_2308_11871.intermediateStabilizeSuccIso`: one-step biproduct splitting
  `𝒞_{r+1} ≅ 𝒞ᵣ ⊞ D(Sᵣ)` for `r < n`.
- `Papers.arxiv_2308_11871.intermediateStabilizeStepHomotopyEquiv`: one-step `HomotopyEquiv`
  `𝒞ᵣ ≃ 𝒞_{r+1}` for `r < n`.
- `Papers.arxiv_2308_11871.intermediateStabilizeToSelfHomotopyEquiv`: `HomotopyEquiv` connecting
  `𝒞₀` and `𝒞ₙ`.
- `Papers.arxiv_2308_11871.stabilizeTopHomotopyEquivStabilizedFull`: explicit `HomotopyEquiv`
  between `(1)` and `𝒞ₙ`.
- `Papers.arxiv_2308_11871.stabilizeTopHomotopyEquivStabilizedFull_hom_f_zero_of_pos`,
  `Papers.arxiv_2308_11871.stabilizeTopHomotopyEquivStabilizedFull_inv_f_zero_of_pos`,
  `Papers.arxiv_2308_11871.stabilizeTopHomotopyEquivStabilizedFull_hom_f_zero_zero`,
  `Papers.arxiv_2308_11871.stabilizeTopHomotopyEquivStabilizedFull_inv_f_zero_zero`,
  `Papers.arxiv_2308_11871.stabilizeTopHomotopyEquivStabilizedFull_hom_f_zero_comp_of_pos`,
  `Papers.arxiv_2308_11871.stabilizeTopHomotopyEquivStabilizedFull_inv_f_zero_comp_of_pos`,
  `Papers.arxiv_2308_11871.stabilizeTopHomotopyEquivStabilizedFull_hom_f_zero_comp_zero`,
  `Papers.arxiv_2308_11871.stabilizeTopHomotopyEquivStabilizedFull_inv_f_zero_comp_zero`:
  degree-`0` formulas and augmentation-intertwining laws.

## Source correspondence

- `main.tex`:
  - Section 2 step-by-step disk splitting `𝒞ᵣ ≃ 𝒞_{r+1}` and `(1) ≃ 𝒞ₙ` (lines 180–192,
    221–223): `intermediateStabilizeSuccIso`, `intermediateStabilizeStepHomotopyEquiv`,
    `stabilizeTopHomotopyEquivStabilizedFull`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_11871

open CategoryTheory Category Limits ZeroObject PaperLib
open scoped PaperLib.HomologicalComplex

section BiproductIsos

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

private def biprodInlIsoOfIsZero (X : C) {Y : C} (hY : IsZero Y) : X ≅ X ⊞ Y where
  hom := biprod.inl
  inv := biprod.fst
  hom_inv_id := biprod.inl_fst
  inv_hom_id := by
    apply biprod.hom_ext'
    · simp
    · exact hY.eq_of_src _ _

@[simp]
private lemma biprodInlIsoOfIsZero_hom (X : C) {Y : C} (hY : IsZero Y) :
    (biprodInlIsoOfIsZero X hY).hom = biprod.inl := rfl

private def biprodSwapIso (A B : C) : A ⊞ B ≅ B ⊞ A where
  hom := biprod.desc biprod.inr biprod.inl
  inv := biprod.desc biprod.inr biprod.inl
  hom_inv_id := by apply biprod.hom_ext' <;> simp
  inv_hom_id := by apply biprod.hom_ext' <;> simp

@[reassoc (attr := simp)]
private lemma inl_comp_biprodSwapIso_hom (A B : C) :
    (biprod.inl : A ⟶ A ⊞ B) ≫ (biprodSwapIso A B).hom = biprod.inr :=
  biprod.inl_desc _ _

@[reassoc (attr := simp)]
private lemma inr_comp_biprodSwapIso_hom (A B : C) :
    (biprod.inr : B ⟶ A ⊞ B) ≫ (biprodSwapIso A B).hom = biprod.inl :=
  biprod.inr_desc _ _

private def biprodAssocSwapIso (A B E : C) : (A ⊞ B) ⊞ E ≅ (B ⊞ E) ⊞ A where
  hom := biprod.desc (biprod.desc biprod.inr (biprod.inl ≫ biprod.inl))
    (biprod.inr ≫ biprod.inl)
  inv := biprod.desc (biprod.desc (biprod.inr ≫ biprod.inl) biprod.inr)
    (biprod.inl ≫ biprod.inl)
  hom_inv_id := by apply biprod.hom_ext' <;> [apply biprod.hom_ext'; skip] <;> simp
  inv_hom_id := by apply biprod.hom_ext' <;> [apply biprod.hom_ext'; skip] <;> simp

@[reassoc (attr := simp)]
private lemma inl_inl_comp_biprodAssocSwapIso_hom (A B E : C) :
    (biprod.inl : A ⟶ A ⊞ B) ≫ biprod.inl ≫ (biprodAssocSwapIso A B E).hom = biprod.inr := by
  simp [biprodAssocSwapIso]

@[reassoc (attr := simp)]
private lemma inr_inl_comp_biprodAssocSwapIso_hom (A B E : C) :
    (biprod.inr : B ⟶ A ⊞ B) ≫ biprod.inl ≫ (biprodAssocSwapIso A B E).hom =
      biprod.inl ≫ biprod.inl := by
  simp [biprodAssocSwapIso]

@[reassoc (attr := simp)]
private lemma inr_comp_biprodAssocSwapIso_hom (A B E : C) :
    (biprod.inr : E ⟶ (A ⊞ B) ⊞ E) ≫ (biprodAssocSwapIso A B E).hom =
      biprod.inr ≫ biprod.inl := by
  simp [biprodAssocSwapIso]

private lemma biprod_map_id (A B : C) :
    biprod.map (𝟙 A) (𝟙 B) = 𝟙 (A ⊞ B) := by
  apply biprod.hom_ext' <;> simp

private lemma biprod_inl_f_comp_biprodXIso'_hom (K L : ChainComplex C ℕ) (k : ℕ) :
    (biprod.inl : K ⟶ K ⊞ L).f k ≫ (HomologicalComplex.biprodXIso' K L k).hom = biprod.inl := by
  apply biprod.hom_ext
  · simp only [HomologicalComplex.biprodXIso'_hom, Category.assoc, biprod.lift_fst,
      HomologicalComplex.inl_f_comp_fst_f, biprod.inl_fst]
  · simp only [HomologicalComplex.biprodXIso'_hom, Category.assoc, biprod.lift_snd,
      HomologicalComplex.inl_f_comp_snd_f, biprod.inl_snd]

private lemma biprodXIso'_inv_comp_biprod_fst_f (K L : ChainComplex C ℕ) (k : ℕ) :
    (HomologicalComplex.biprodXIso' K L k).inv ≫ (biprod.fst : K ⊞ L ⟶ K).f k = biprod.fst := by
  apply biprod.hom_ext'
  · simp only [HomologicalComplex.biprodXIso'_inv, biprod.inl_desc_assoc,
      HomologicalComplex.inl_f_comp_fst_f, biprod.inl_fst]
  · simp only [HomologicalComplex.biprodXIso'_inv, biprod.inr_desc_assoc,
      HomologicalComplex.inr_f_comp_fst_f, biprod.inr_fst]

end BiproductIsos

section DiskSplitting

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

private lemma down_rel_succ (r : ℕ) : (ComplexShape.down ℕ).Rel (r + 1) r := by simp

omit [HasZeroObject C] in
private lemma isZero_biprod {X Y : C} (hX : IsZero X) (hY : IsZero Y) : IsZero (X ⊞ Y) := by
  rw [IsZero.iff_id_eq_zero]
  apply biprod.hom_ext'
  · simp only [Category.comp_id, comp_zero]
    exact hX.eq_of_src _ _
  · simp only [Category.comp_id, comp_zero]
    exact hY.eq_of_src _ _

omit [HasBinaryBiproducts C] in
private lemma isZero_diskComplex_X (S : C) {r k : ℕ} (hk1 : k ≠ r + 1) (hk0 : k ≠ r) :
    IsZero ((HomologicalComplex.diskComplex (ComplexShape.down ℕ) (down_rel_succ r) S).X k) :=
  HomologicalComplex.isZero_double_X _ _ k hk1 hk0

omit [HasZeroObject C] [HasBinaryBiproducts C] in
private lemma complex_d_congr {K L : ChainComplex C ℕ} (h : K = L) (i j : ℕ) :
    K.d i j = eqToHom (by rw [h]) ≫ L.d i j ≫ eqToHom (by rw [h]) := by
  subst h
  simp

omit [HasBinaryBiproducts C] in
private def diskXIso₀ (S : C) (r : ℕ) :
    (HomologicalComplex.diskComplex (ComplexShape.down ℕ) (down_rel_succ r) S).X (r + 1) ≅ S :=
  eqToIso (by rw [HomologicalComplex.diskComplex_def]) ≪≫
    HomologicalComplex.doubleXIso₀ (𝟙 S) (down_rel_succ r)

omit [HasBinaryBiproducts C] in
private def diskXIso₁ (S : C) (r : ℕ) :
    (HomologicalComplex.diskComplex (ComplexShape.down ℕ) (down_rel_succ r) S).X r ≅ S :=
  eqToIso (by rw [HomologicalComplex.diskComplex_def]) ≪≫
    HomologicalComplex.doubleXIso₁ (𝟙 S) (down_rel_succ r) (Nat.succ_ne_self r)

omit [HasBinaryBiproducts C] in
private lemma disk_d (S : C) (r : ℕ) :
    (HomologicalComplex.diskComplex (ComplexShape.down ℕ) (down_rel_succ r) S).d (r + 1) r =
      (diskXIso₀ S r).hom ≫ (diskXIso₁ S r).inv := by
  rw [complex_d_congr (HomologicalComplex.diskComplex_def _ (down_rel_succ r) S) (r + 1) r,
    HomologicalComplex.double_d (𝟙 S) (down_rel_succ r) (Nat.succ_ne_self r)]
  simp only [diskXIso₀, diskXIso₁, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv,
    Category.id_comp, Category.assoc]

omit [HasBinaryBiproducts C] in
private lemma disk_d_eq_zero (S : C) (r : ℕ) {a b : ℕ} (ha : a ≠ r + 1) :
    (HomologicalComplex.diskComplex (ComplexShape.down ℕ) (down_rel_succ r) S).d a b = 0 := by
  rw [HomologicalComplex.diskComplex_def]
  exact HomologicalComplex.double_d_eq_zero₀ (𝟙 S) _ a b ha

private def diskStepIsoAux (P Q : ChainComplex C ℕ) {n r : ℕ} (hrn : r < n) (k : ℕ) :
    (intermediateStabilize P Q n (r + 1)).X k ≅
      (intermediateStabilize P Q n r).X k ⊞
        (HomologicalComplex.diskComplex (ComplexShape.down ℕ) (down_rel_succ r)
          (stabilizeAltObj Q.X P.X r)).X k :=
  if hnk : n < k then
    IsZero.iso (isZero_intermediateStabilize_X_gt P Q n (r + 1) hnk)
      (isZero_biprod (isZero_intermediateStabilize_X_gt P Q n r hnk)
        (isZero_diskComplex_X (stabilizeAltObj Q.X P.X r) (by omega) (by omega)))
  else if hkr : k < r then
    (intermediateStabilizeXIsoLt P Q n (r + 1) (by omega) (by omega)) ≪≫
      (intermediateStabilizeXIsoLt P Q n r (by omega) hkr).symm ≪≫
      biprodInlIsoOfIsZero _
        (isZero_diskComplex_X (stabilizeAltObj Q.X P.X r) (by omega) (by omega))
  else if hkr_eq : k = r then
    (intermediateStabilize P Q n (r + 1)).XIsoOfEq hkr_eq ≪≫
      intermediateStabilizeXIsoLt P Q n (r + 1) hrn.le (Nat.lt_succ_self r) ≪≫
      biprod.mapIso (intermediateStabilizeXIsoEqMid P Q hrn).symm
        (diskXIso₁ (stabilizeAltObj Q.X P.X r) r).symm ≪≫
      biprod.mapIso ((intermediateStabilize P Q n r).XIsoOfEq hkr_eq.symm)
        ((HomologicalComplex.diskComplex (ComplexShape.down ℕ) (down_rel_succ r)
          (stabilizeAltObj Q.X P.X r)).XIsoOfEq hkr_eq.symm)
  else if hkr1 : k = r + 1 then
    if hr1n : r + 1 = n then
      (eqToIso (by rw [hkr1, hr1n]) :
          (intermediateStabilize P Q n (r + 1)).X k ≅ (intermediateStabilize P Q n n).X n) ≪≫
        intermediateStabilizeXIsoEqEnd P Q n ≪≫
        (eqToIso (by rw [hr1n]) :
          (stabilizeAltObj P.X Q.X n ⊞ stabilizeAltObj Q.X P.X n) ≅
            (stabilizeAltObj P.X Q.X (r + 1) ⊞ stabilizeAltObj Q.X P.X (r + 1))) ≪≫
        biprod.mapIso (stabilizeAltObjSuccIso P.X Q.X r) (Iso.refl _) ≪≫
        biprodAssocSwapIso (stabilizeAltObj Q.X P.X r) (P.X (r + 1))
          (stabilizeAltObj Q.X P.X (r + 1)) ≪≫
        biprod.mapIso
          ((eqToIso (by rw [hr1n]) :
              (P.X (r + 1) ⊞ stabilizeAltObj Q.X P.X (r + 1)) ≅
                (P.X n ⊞ stabilizeAltObj Q.X P.X n)) ≪≫
            (intermediateStabilizeXIsoTop P Q hrn).symm ≪≫
            (intermediateStabilize P Q n r).XIsoOfEq (hkr1.trans hr1n).symm)
          ((diskXIso₀ (stabilizeAltObj Q.X P.X r) r).symm ≪≫
            (HomologicalComplex.diskComplex (ComplexShape.down ℕ) (down_rel_succ r)
              (stabilizeAltObj Q.X P.X r)).XIsoOfEq hkr1.symm)
    else
      (intermediateStabilize P Q n (r + 1)).XIsoOfEq hkr1 ≪≫
        intermediateStabilizeXIsoEqMid P Q (by omega) ≪≫
        stabilizeAltObjSuccIso P.X Q.X r ≪≫
        biprodSwapIso (stabilizeAltObj Q.X P.X r) (P.X (r + 1)) ≪≫
        biprod.mapIso (intermediateStabilizeXIsoUpper P Q (Nat.lt_succ_self r) (by omega)).symm
          (diskXIso₀ (stabilizeAltObj Q.X P.X r) r).symm ≪≫
        biprod.mapIso ((intermediateStabilize P Q n r).XIsoOfEq hkr1.symm)
          ((HomologicalComplex.diskComplex (ComplexShape.down ℕ) (down_rel_succ r)
            (stabilizeAltObj Q.X P.X r)).XIsoOfEq hkr1.symm)
  else if hkn : k = n then
    (intermediateStabilize P Q n (r + 1)).XIsoOfEq hkn ≪≫
      intermediateStabilizeXIsoTop P Q (by omega) ≪≫
      (intermediateStabilizeXIsoTop P Q hrn).symm ≪≫
      ((intermediateStabilize P Q n r).XIsoOfEq hkn).symm ≪≫
      biprodInlIsoOfIsZero _
        (isZero_diskComplex_X (stabilizeAltObj Q.X P.X r) (by omega) (by omega))
  else
    intermediateStabilizeXIsoUpper P Q (by omega) (by omega) ≪≫
      (intermediateStabilizeXIsoUpper P Q (by omega) (by omega)).symm ≪≫
      biprodInlIsoOfIsZero _
        (isZero_diskComplex_X (stabilizeAltObj Q.X P.X r) (by omega) (by omega))

private lemma diskStepIsoAux_lt (P Q : ChainComplex C ℕ) {n r k : ℕ} (hrn : r < n)
    (hkr : k < r) :
    (diskStepIsoAux P Q hrn k).hom =
      (intermediateStabilizeXIsoLt P Q n (r + 1) (by omega) (by omega)).hom ≫
        (intermediateStabilizeXIsoLt P Q n r (by omega) hkr).inv ≫ biprod.inl := by
  unfold diskStepIsoAux
  rw [dite_eq_right (by omega), dite_eq_left hkr]
  rfl

private lemma diskStepIsoAux_eq_r (P Q : ChainComplex C ℕ) {n r : ℕ} (hrn : r < n) :
    (diskStepIsoAux P Q hrn r).hom =
      (intermediateStabilizeXIsoLt P Q n (r + 1) hrn.le (Nat.lt_succ_self r)).hom ≫
        biprod.map (intermediateStabilizeXIsoEqMid P Q hrn).inv
          (diskXIso₁ (stabilizeAltObj Q.X P.X r) r).inv := by
  unfold diskStepIsoAux
  rw [dite_eq_right (by omega), dite_eq_right (Nat.lt_irrefl r), dite_eq_left rfl]
  simp only [Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom, HomologicalComplex.XIsoOfEq,
    eqToIso_refl, Iso.refl_hom, biprod_map_id, Category.id_comp, Category.comp_id]

private lemma diskStepIsoAux_succ_eq (P Q : ChainComplex C ℕ) (r : ℕ) :
    (diskStepIsoAux P Q (Nat.lt_succ_self r) (r + 1)).hom =
      (intermediateStabilizeXIsoEqEnd P Q (r + 1)).hom ≫
        biprod.map (stabilizeAltObjSuccIso P.X Q.X r).hom (𝟙 _) ≫
        (biprodAssocSwapIso (stabilizeAltObj Q.X P.X r) (P.X (r + 1))
          (stabilizeAltObj Q.X P.X (r + 1))).hom ≫
        biprod.map (intermediateStabilizeXIsoTop P Q (Nat.lt_succ_self r)).inv
          (diskXIso₀ (stabilizeAltObj Q.X P.X r) r).inv := by
  unfold diskStepIsoAux
  rw [dite_eq_right (Nat.lt_irrefl _), dite_eq_right (by omega),
    dite_eq_right (by omega : ¬ r + 1 = r), dite_eq_left rfl, dite_eq_left rfl]
  simp only [Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom, HomologicalComplex.XIsoOfEq,
    eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]

private lemma diskStepIsoAux_succ_lt (P Q : ChainComplex C ℕ) {n r : ℕ} (hrn : r + 1 < n) :
    (diskStepIsoAux P Q (Nat.lt_of_succ_lt hrn) (r + 1)).hom =
      (intermediateStabilizeXIsoEqMid P Q hrn).hom ≫
        (stabilizeAltObjSuccIso P.X Q.X r).hom ≫
        (biprodSwapIso (stabilizeAltObj Q.X P.X r) (P.X (r + 1))).hom ≫
        biprod.map (intermediateStabilizeXIsoUpper P Q (Nat.lt_succ_self r) hrn).inv
          (diskXIso₀ (stabilizeAltObj Q.X P.X r) r).inv := by
  unfold diskStepIsoAux
  rw [dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega : ¬ r + 1 = r), dite_eq_left rfl, dite_eq_right hrn.ne]
  simp only [Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom, HomologicalComplex.XIsoOfEq,
    eqToIso_refl, Iso.refl_hom, biprod_map_id, Category.id_comp, Category.comp_id]

private lemma diskStepIsoAux_top (P Q : ChainComplex C ℕ) {n r : ℕ} (hr1n : r + 1 < n) :
    (diskStepIsoAux P Q (Nat.lt_of_succ_lt hr1n) n).hom =
      (intermediateStabilizeXIsoTop P Q hr1n).hom ≫
        (intermediateStabilizeXIsoTop P Q (Nat.lt_of_succ_lt hr1n)).inv ≫ biprod.inl := by
  unfold diskStepIsoAux
  rw [dite_eq_right (Nat.lt_irrefl _), dite_eq_right (by omega),
    dite_eq_right (by omega : ¬ n = r), dite_eq_right (by omega : ¬ n = r + 1), dite_eq_left rfl]
  simp only [Iso.trans_hom, Iso.symm_hom, biprodInlIsoOfIsZero_hom, HomologicalComplex.XIsoOfEq,
    eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp]

private lemma diskStepIsoAux_upper (P Q : ChainComplex C ℕ) {n r k : ℕ} (hrn : r < n)
    (hrk : r + 1 < k) (hkn : k < n) :
    (diskStepIsoAux P Q hrn k).hom =
      (intermediateStabilizeXIsoUpper P Q hrk hkn).hom ≫
        (intermediateStabilizeXIsoUpper P Q (Nat.lt_of_succ_lt hrk) hkn).inv ≫ biprod.inl := by
  unfold diskStepIsoAux
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right hkn.ne]
  rfl

private lemma diskStepIsoAux_comm (P Q : ChainComplex C ℕ) {n r : ℕ} (hrn : r < n) (k : ℕ) :
    (intermediateStabilize P Q n (r + 1)).d (k + 1) k ≫ (diskStepIsoAux P Q hrn k).hom =
      (diskStepIsoAux P Q hrn (k + 1)).hom ≫
        biprod.map ((intermediateStabilize P Q n r).d (k + 1) k)
          ((HomologicalComplex.diskComplex (ComplexShape.down ℕ) (down_rel_succ r)
            (stabilizeAltObj Q.X P.X r)).d (k + 1) k) := by
  by_cases hkn : n ≤ k
  · exact (isZero_intermediateStabilize_X_gt P Q n (r + 1) (by omega)).eq_of_src _ _
  have hk1n : k + 1 ≤ n := by omega
  by_cases h1 : k + 1 < r
  · have hD : (HomologicalComplex.diskComplex (ComplexShape.down ℕ) (down_rel_succ r)
        (stabilizeAltObj Q.X P.X r)).d (k + 1) k = 0 :=
      disk_d_eq_zero _ r (by omega)
    rw [diskStepIsoAux_lt P Q hrn (by omega), diskStepIsoAux_lt P Q hrn h1,
      intermediateStabilize_d_lt P Q hk1n h1, intermediateStabilize_d_lt P Q hk1n (by omega), hD]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_map]
  · by_cases h2 : k + 1 = r
    · subst h2
      have hD : (HomologicalComplex.diskComplex (ComplexShape.down ℕ) (down_rel_succ (k + 1))
          (stabilizeAltObj Q.X P.X (k + 1))).d (k + 1) k = 0 :=
        disk_d_eq_zero _ (k + 1) (by omega)
      rw [diskStepIsoAux_lt P Q hrn (Nat.lt_succ_self k), diskStepIsoAux_eq_r P Q hrn,
        intermediateStabilize_d_lt P Q hk1n (Nat.lt_succ_self (k + 1)),
        intermediateStabilize_d_eq_mid P Q hrn, hD]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [cancel_epi (intermediateStabilizeXIsoLt P Q n (k + 1 + 1) hk1n
        (Nat.lt_succ_self (k + 1))).hom]
      apply biprod.hom_ext'
      · simp only [Category.assoc, biprod.inl_fst_assoc, biprod.inl_map_assoc, biprod.inl_map,
          Iso.inv_hom_id_assoc]
      · simp only [biprod.inr_fst_assoc, zero_comp, comp_zero, biprod.inr_map_assoc,
          biprod.inr_map]
    · by_cases h3 : k = r
      · subst h3
        rw [diskStepIsoAux_eq_r P Q hrn, disk_d (stabilizeAltObj Q.X P.X k) k]
        by_cases hk1n' : k + 1 = n
        · subst hk1n'
          rw [diskStepIsoAux_succ_eq P Q k, intermediateStabilize_d_eq_end P Q k,
            intermediateStabilize_d_above_eq P Q k]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          rw [cancel_epi (intermediateStabilizeXIsoEqEnd P Q (k + 1)).hom]
          apply biprod.hom_ext'
          · apply stabilizeAltObj_succ_hom_ext
            · simp only [Category.assoc, stabilizeAltPrevIncl_comp_stabilizeAltDiff_assoc,
                biprod.inl_fst_assoc, stabilizeAltPrevIncl_comp_stabilizeAltObjSuccIso_hom_assoc,
                inl_inl_comp_biprodAssocSwapIso_hom_assoc, biprod.inr_map_assoc, biprod.inr_map,
                biprod.inl_map_assoc, Iso.inv_hom_id_assoc]
            · simp only [Category.assoc, stabilizeAltIncl_succ_comp_stabilizeAltDiff_assoc,
                biprod.inl_fst_assoc, stabilizeAltIncl_comp_stabilizeAltObjSuccIso_hom_assoc,
                inr_inl_comp_biprodAssocSwapIso_hom_assoc, biprod.inl_map_assoc, biprod.inl_map,
                Iso.inv_hom_id_assoc]
          · simp only [Category.assoc, biprod.inr_map_assoc, Category.id_comp,
              inr_comp_biprodAssocSwapIso_hom_assoc, biprod.inl_map_assoc, biprod.inl_map,
              Iso.inv_hom_id_assoc, biprod.inr_fst_assoc, zero_comp]
        · have hk1n_lt : k + 1 < n := by omega
          rw [diskStepIsoAux_succ_lt P Q hk1n_lt, intermediateStabilize_d_eq_mid P Q hk1n_lt,
            intermediateStabilize_d_above_lt P Q hk1n_lt]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          rw [cancel_epi (intermediateStabilizeXIsoEqMid P Q hk1n_lt).hom]
          apply stabilizeAltObj_succ_hom_ext
          · simp only [Category.assoc, stabilizeAltPrevIncl_comp_stabilizeAltDiff_assoc,
              stabilizeAltPrevIncl_comp_stabilizeAltObjSuccIso_hom_assoc,
              inl_comp_biprodSwapIso_hom_assoc, biprod.inr_map_assoc, biprod.inr_map,
              Iso.inv_hom_id_assoc]
          · simp only [Category.assoc, stabilizeAltIncl_succ_comp_stabilizeAltDiff_assoc,
              stabilizeAltIncl_comp_stabilizeAltObjSuccIso_hom_assoc,
              inr_comp_biprodSwapIso_hom_assoc, biprod.inl_map_assoc, biprod.inl_map,
              Iso.inv_hom_id_assoc]
      · by_cases h4 : k = r + 1
        · subst h4
          have hD : (HomologicalComplex.diskComplex (ComplexShape.down ℕ) (down_rel_succ r)
              (stabilizeAltObj Q.X P.X r)).d (r + 1 + 1) (r + 1) = 0 :=
            disk_d_eq_zero _ r (by omega)
          rw [diskStepIsoAux_succ_lt P Q (by omega : r + 1 < n), hD]
          by_cases hk2n : r + 1 + 1 = n
          · subst hk2n
            rw [diskStepIsoAux_top P Q (by omega : r + 1 < r + 1 + 1),
              intermediateStabilize_d_above_eq P Q (r + 1),
              intermediateStabilize_d_top P Q (Nat.lt_succ_self r)]
            simp only [Category.assoc, Iso.inv_hom_id_assoc,
              stabilizeAltIncl_comp_stabilizeAltObjSuccIso_hom_assoc,
              inr_comp_biprodSwapIso_hom_assoc, biprod.inl_map]
          · rw [diskStepIsoAux_upper P Q hrn (by omega) (by omega),
              intermediateStabilize_d_above_lt P Q (by omega),
              intermediateStabilize_d_upper P Q (Nat.lt_succ_self r) (by omega)]
            simp only [Category.assoc, Iso.inv_hom_id_assoc,
              stabilizeAltIncl_comp_stabilizeAltObjSuccIso_hom_assoc,
              inr_comp_biprodSwapIso_hom_assoc, biprod.inl_map]
        · have hD : (HomologicalComplex.diskComplex (ComplexShape.down ℕ) (down_rel_succ r)
              (stabilizeAltObj Q.X P.X r)).d (k + 1) k = 0 :=
            disk_d_eq_zero _ r (by omega)
          rw [diskStepIsoAux_upper P Q hrn (by omega) (by omega), hD]
          by_cases hk1n' : k + 1 = n
          · subst hk1n'
            rw [diskStepIsoAux_top P Q (by omega : r + 1 < k + 1),
              intermediateStabilize_d_top P Q (by omega : r + 1 < k),
              intermediateStabilize_d_top P Q (by omega : r < k)]
            simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_map]
          · rw [diskStepIsoAux_upper P Q hrn (by omega) (by omega : k + 1 < n),
              intermediateStabilize_d_upper P Q (by omega) (by omega : k + 1 < n),
              intermediateStabilize_d_upper P Q (by omega) (by omega : k + 1 < n)]
            simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_map]

/-- One-step disk splitting isomorphism `𝒞_{r+1} ≅ 𝒞ᵣ ⊞ D(Sᵣ)` for `r < n`. -/
def intermediateStabilizeSuccIso (P Q : ChainComplex C ℕ) {n r : ℕ}
    (hrn : r < n) :
    intermediateStabilize P Q n (r + 1) ≅
      intermediateStabilize P Q n r ⊞
        HomologicalComplex.diskComplex (ComplexShape.down ℕ)
          (by simp : (ComplexShape.down ℕ).Rel (r + 1) r) (stabilizeAltObj Q.X P.X r) := by
  let D := HomologicalComplex.diskComplex (ComplexShape.down ℕ) (down_rel_succ r)
    (stabilizeAltObj Q.X P.X r)
  refine HomologicalComplex.Hom.isoOfComponents
    (fun k ↦ diskStepIsoAux P Q hrn k ≪≫
      (HomologicalComplex.biprodXIso' (intermediateStabilize P Q n r) D k).symm) ?_
  intro i j hij
  rw [ComplexShape.down_Rel] at hij
  subst hij
  dsimp only [D]
  simp only [Iso.trans_hom, Iso.symm_hom, HomologicalComplex.biprod_d_eq, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← diskStepIsoAux_comm P Q hrn j, Category.assoc]

/-- Explicit one-step chain homotopy equivalence `𝒞ᵣ ≃ 𝒞_{r+1}` induced by splitting off the
elementary disk complex `D(Sᵣ)` for `r < n`. -/
def intermediateStabilizeStepHomotopyEquiv (P Q : ChainComplex C ℕ) {n r : ℕ}
    (hrn : r < n) :
    HomotopyEquiv (intermediateStabilize P Q n r) (intermediateStabilize P Q n (r + 1)) :=
  (HomologicalComplex.biprodInlHomotopyEquiv (intermediateStabilize P Q n r) _
    (HomologicalComplex.diskComplexHomotopy (down_rel_succ r) (Nat.succ_ne_self r)
      (stabilizeAltObj Q.X P.X r))).trans
    (HomotopyEquiv.ofIso (intermediateStabilizeSuccIso P Q hrn).symm)

private def intermediateStabilizeZeroToHomotopyEquiv (P Q : ChainComplex C ℕ)
    (n : ℕ) : ∀ r ≤ n, HomotopyEquiv (intermediateStabilize P Q n 0) (intermediateStabilize P Q n r)
  | 0, _ => HomotopyEquiv.refl _
  | r + 1, hr =>
    (intermediateStabilizeZeroToHomotopyEquiv P Q n r (Nat.le_of_lt hr)).trans
      (intermediateStabilizeStepHomotopyEquiv P Q hr)

/-- Chain homotopy equivalence `𝒞₀ ≃ 𝒞ₙ` connecting the initial and final interpolating
complexes. -/
def intermediateStabilizeToSelfHomotopyEquiv (P Q : ChainComplex C ℕ) (n : ℕ) :
    HomotopyEquiv (intermediateStabilize P Q n 0) (intermediateStabilize P Q n n) :=
  intermediateStabilizeZeroToHomotopyEquiv P Q n n (le_refl n)

/-- Explicit chain homotopy equivalence between the top-stabilized complex
`stabilizeTopChain P n (Sₙ)` and the fully stabilized complex `stabilizedFull P Q n`. -/
def stabilizeTopHomotopyEquivStabilizedFull (P Q : ChainComplex C ℕ) (n : ℕ) :
    HomotopyEquiv (stabilizeTopChain P n (stabilizeAltObj Q.X P.X n)) (stabilizedFull P Q n) :=
  ((HomotopyEquiv.ofIso (intermediateStabilizeZeroIso P Q n).symm).trans
    (intermediateStabilizeZeroToHomotopyEquiv P Q n n (le_refl n))).trans
    (HomotopyEquiv.ofIso (intermediateStabilizeSelfIso P Q n))

private lemma diskStepIsoAux_lt_inv (P Q : ChainComplex C ℕ) {n r k : ℕ} (hrn : r < n)
    (hkr : k < r) :
    (diskStepIsoAux P Q hrn k).inv =
      biprod.fst ≫
        (intermediateStabilizeXIsoLt P Q n r (by omega) hkr).hom ≫
        (intermediateStabilizeXIsoLt P Q n (r + 1) (by omega) (by omega)).inv := by
  rw [← cancel_epi (diskStepIsoAux P Q hrn k).hom, Iso.hom_inv_id, diskStepIsoAux_lt P Q hrn hkr]
  simp only [Category.assoc, biprod.inl_fst_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

private lemma diskStepIsoAux_eq_r_inv (P Q : ChainComplex C ℕ) {n r : ℕ} (hrn : r < n) :
    (diskStepIsoAux P Q hrn r).inv =
      biprod.map (intermediateStabilizeXIsoEqMid P Q hrn).hom
        (diskXIso₁ (stabilizeAltObj Q.X P.X r) r).hom ≫
        (intermediateStabilizeXIsoLt P Q n (r + 1) hrn.le (Nat.lt_succ_self r)).inv := by
  rw [← cancel_epi (diskStepIsoAux P Q hrn r).hom, Iso.hom_inv_id, diskStepIsoAux_eq_r P Q hrn]
  simp only [Category.assoc]
  have hmap :
      biprod.map (intermediateStabilizeXIsoEqMid P Q hrn).inv
          (diskXIso₁ (stabilizeAltObj Q.X P.X r) r).inv ≫
        biprod.map (intermediateStabilizeXIsoEqMid P Q hrn).hom
          (diskXIso₁ (stabilizeAltObj Q.X P.X r) r).hom = 𝟙 _ := by
    apply biprod.hom_ext' <;>
      simp only [biprod.inl_map_assoc, biprod.inr_map_assoc, biprod.inl_map, biprod.inr_map,
        Iso.inv_hom_id_assoc, Category.comp_id]
  rw [← Category.assoc _ _ (intermediateStabilizeXIsoLt P Q n (r + 1) hrn.le
    (Nat.lt_succ_self r)).inv, hmap, Category.id_comp, Iso.hom_inv_id]

private lemma intermediateStabilizeStepHomotopyEquiv_hom_f_zero_zero (P Q : ChainComplex C ℕ)
    {n : ℕ} (hn : 0 < n) :
    (intermediateStabilizeStepHomotopyEquiv P Q hn).hom.f 0 =
      (intermediateStabilizeXIsoEqMid P Q hn).hom ≫
        biprod.inl ≫
        (intermediateStabilizeXIsoLt P Q n 1 hn.le (Nat.lt_succ_self 0)).inv := by
  have hhom :
      (intermediateStabilizeStepHomotopyEquiv P Q hn).hom =
        biprod.inl ≫ (intermediateStabilizeSuccIso P Q hn).inv := rfl
  rw [hhom, HomologicalComplex.comp_f]
  simp only [intermediateStabilizeSuccIso, HomologicalComplex.Hom.isoOfComponents_inv_f,
    Iso.trans_inv, Iso.symm_inv]
  rw [← Category.assoc, biprod_inl_f_comp_biprodXIso'_hom,
    diskStepIsoAux_eq_r_inv, biprod.inl_map_assoc]

private lemma intermediateStabilizeStepHomotopyEquiv_inv_f_zero_zero (P Q : ChainComplex C ℕ)
    {n : ℕ} (hn : 0 < n) :
    (intermediateStabilizeStepHomotopyEquiv P Q hn).inv.f 0 =
      (intermediateStabilizeXIsoLt P Q n 1 hn.le (Nat.lt_succ_self 0)).hom ≫
        biprod.fst ≫
        (intermediateStabilizeXIsoEqMid P Q hn).inv := by
  have hinv :
      (intermediateStabilizeStepHomotopyEquiv P Q hn).inv =
        (intermediateStabilizeSuccIso P Q hn).hom ≫ biprod.fst := rfl
  rw [hinv, HomologicalComplex.comp_f]
  simp only [intermediateStabilizeSuccIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [biprodXIso'_inv_comp_biprod_fst_f, diskStepIsoAux_eq_r, Category.assoc, biprod.map_fst]

private lemma intermediateStabilizeStepHomotopyEquiv_hom_f_zero_pos (P Q : ChainComplex C ℕ)
    {n r : ℕ} (hr0 : 0 < r) (hrn : r < n) :
    (intermediateStabilizeStepHomotopyEquiv P Q hrn).hom.f 0 =
      (intermediateStabilizeXIsoLt P Q n r (Nat.zero_le n) hr0).hom ≫
        (intermediateStabilizeXIsoLt P Q n (r + 1) (Nat.zero_le n) (Nat.succ_pos r)).inv := by
  have hhom :
      (intermediateStabilizeStepHomotopyEquiv P Q hrn).hom =
        biprod.inl ≫ (intermediateStabilizeSuccIso P Q hrn).inv := rfl
  rw [hhom, HomologicalComplex.comp_f]
  simp only [intermediateStabilizeSuccIso, HomologicalComplex.Hom.isoOfComponents_inv_f,
    Iso.trans_inv, Iso.symm_inv]
  rw [← Category.assoc, biprod_inl_f_comp_biprodXIso'_hom,
    diskStepIsoAux_lt_inv P Q hrn hr0, biprod.inl_fst_assoc]

private lemma intermediateStabilizeStepHomotopyEquiv_inv_f_zero_pos (P Q : ChainComplex C ℕ)
    {n r : ℕ} (hr0 : 0 < r) (hrn : r < n) :
    (intermediateStabilizeStepHomotopyEquiv P Q hrn).inv.f 0 =
      (intermediateStabilizeXIsoLt P Q n (r + 1) (Nat.zero_le n) (Nat.succ_pos r)).hom ≫
        (intermediateStabilizeXIsoLt P Q n r (Nat.zero_le n) hr0).inv := by
  have hinv :
      (intermediateStabilizeStepHomotopyEquiv P Q hrn).inv =
        (intermediateStabilizeSuccIso P Q hrn).hom ≫ biprod.fst := rfl
  rw [hinv, HomologicalComplex.comp_f]
  simp only [intermediateStabilizeSuccIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [biprodXIso'_inv_comp_biprod_fst_f, diskStepIsoAux_lt P Q hrn hr0,
    Category.assoc, Category.assoc, biprod.inl_fst, Category.comp_id]

private lemma intermediateStabilizeZeroToHomotopyEquiv_hom_f_zero (P Q : ChainComplex C ℕ)
    (n : ℕ) : ∀ (r : ℕ) (hr : r ≤ n) (hr0 : 0 < r),
      (intermediateStabilizeZeroToHomotopyEquiv P Q n r hr).hom.f 0 =
        (intermediateStabilizeXIsoEqMid P Q (lt_of_lt_of_le hr0 hr)).hom ≫
          biprod.inl ≫
          (intermediateStabilizeXIsoLt P Q n r (Nat.zero_le n) hr0).inv
  | 0, _, hr0 => absurd hr0 (Nat.lt_irrefl 0)
  | 1, hr, _ => by
    have heq :
        intermediateStabilizeZeroToHomotopyEquiv P Q n 1 hr =
          (HomotopyEquiv.refl _).trans (intermediateStabilizeStepHomotopyEquiv P Q hr) := rfl
    rw [heq, HomotopyEquiv.trans_hom, HomotopyEquiv.refl_hom, HomologicalComplex.comp_f,
      HomologicalComplex.id_f, Category.id_comp,
      intermediateStabilizeStepHomotopyEquiv_hom_f_zero_zero]
  | m + 2, hr, _ => by
    have ih := intermediateStabilizeZeroToHomotopyEquiv_hom_f_zero P Q n (m + 1)
      (Nat.le_of_lt hr) (Nat.succ_pos m)
    have heq :
        intermediateStabilizeZeroToHomotopyEquiv P Q n (m + 2) hr =
          (intermediateStabilizeZeroToHomotopyEquiv P Q n (m + 1) (Nat.le_of_lt hr)).trans
            (intermediateStabilizeStepHomotopyEquiv P Q hr) := rfl
    rw [heq, HomotopyEquiv.trans_hom, HomologicalComplex.comp_f, ih,
      intermediateStabilizeStepHomotopyEquiv_hom_f_zero_pos P Q (Nat.succ_pos m) hr]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

private lemma intermediateStabilizeZeroToHomotopyEquiv_inv_f_zero (P Q : ChainComplex C ℕ)
    (n : ℕ) : ∀ (r : ℕ) (hr : r ≤ n) (hr0 : 0 < r),
      (intermediateStabilizeZeroToHomotopyEquiv P Q n r hr).inv.f 0 =
        (intermediateStabilizeXIsoLt P Q n r (Nat.zero_le n) hr0).hom ≫
          biprod.fst ≫
          (intermediateStabilizeXIsoEqMid P Q (lt_of_lt_of_le hr0 hr)).inv
  | 0, _, hr0 => absurd hr0 (Nat.lt_irrefl 0)
  | 1, hr, _ => by
    have heq :
        intermediateStabilizeZeroToHomotopyEquiv P Q n 1 hr =
          (HomotopyEquiv.refl _).trans (intermediateStabilizeStepHomotopyEquiv P Q hr) := rfl
    rw [heq, HomotopyEquiv.trans_inv, HomotopyEquiv.refl_inv, HomologicalComplex.comp_f,
      HomologicalComplex.id_f, Category.comp_id,
      intermediateStabilizeStepHomotopyEquiv_inv_f_zero_zero]
  | m + 2, hr, _ => by
    have ih := intermediateStabilizeZeroToHomotopyEquiv_inv_f_zero P Q n (m + 1)
      (Nat.le_of_lt hr) (Nat.succ_pos m)
    have heq :
        intermediateStabilizeZeroToHomotopyEquiv P Q n (m + 2) hr =
          (intermediateStabilizeZeroToHomotopyEquiv P Q n (m + 1) (Nat.le_of_lt hr)).trans
            (intermediateStabilizeStepHomotopyEquiv P Q hr) := rfl
    rw [heq, HomotopyEquiv.trans_inv, HomologicalComplex.comp_f, ih,
      intermediateStabilizeStepHomotopyEquiv_inv_f_zero_pos P Q (Nat.succ_pos m) hr]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Explicit degree-`0` formula for the forward map of
`stabilizeTopHomotopyEquivStabilizedFull P Q n` when `0 < n`. -/
@[reassoc]
theorem stabilizeTopHomotopyEquivStabilizedFull_hom_f_zero_of_pos
    (P Q : ChainComplex C ℕ) {n : ℕ} (hn : 0 < n) :
    (stabilizeTopHomotopyEquivStabilizedFull P Q n).hom.f 0 =
      (stabilizeTopChainXIsoLt P n (stabilizeAltObj Q.X P.X n) hn).hom ≫
        (stabilizeAltObjZeroIso P.X Q.X).inv ≫
        biprod.inl ≫
        (stabilizedFullXIsoLe P Q n (Nat.zero_le n)).inv := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    rw [stabilizeTopHomotopyEquivStabilizedFull, HomotopyEquiv.trans_hom, HomotopyEquiv.trans_hom,
      HomologicalComplex.comp_f, HomologicalComplex.comp_f]
    have hz1 : (HomotopyEquiv.ofIso (intermediateStabilizeZeroIso P Q (m + 1)).symm).hom =
        (intermediateStabilizeZeroIso P Q (m + 1)).inv := rfl
    have hz2 : (HomotopyEquiv.ofIso (intermediateStabilizeSelfIso P Q (m + 1))).hom =
        (intermediateStabilizeSelfIso P Q (m + 1)).hom := rfl
    rw [hz1, hz2, intermediateStabilizeZeroIso_succ_inv_f_zero P Q m,
      intermediateStabilizeZeroToHomotopyEquiv_hom_f_zero P Q (m + 1) (m + 1) (le_refl _) hn,
      intermediateStabilizeSelfIso_hom_f_zero_of_pos P Q hn]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Explicit degree-`0` formula for the backward map of
`stabilizeTopHomotopyEquivStabilizedFull P Q n` when `0 < n`. -/
@[reassoc]
theorem stabilizeTopHomotopyEquivStabilizedFull_inv_f_zero_of_pos
    (P Q : ChainComplex C ℕ) {n : ℕ} (hn : 0 < n) :
    (stabilizeTopHomotopyEquivStabilizedFull P Q n).inv.f 0 =
      (stabilizedFullXIsoLe P Q n (Nat.zero_le n)).hom ≫
        biprod.fst ≫
        (stabilizeAltObjZeroIso P.X Q.X).hom ≫
        (stabilizeTopChainXIsoLt P n (stabilizeAltObj Q.X P.X n) hn).inv := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    rw [stabilizeTopHomotopyEquivStabilizedFull, HomotopyEquiv.trans_inv, HomotopyEquiv.trans_inv,
      HomologicalComplex.comp_f, HomologicalComplex.comp_f]
    have hz1 : (HomotopyEquiv.ofIso (intermediateStabilizeZeroIso P Q (m + 1)).symm).inv =
        (intermediateStabilizeZeroIso P Q (m + 1)).hom := rfl
    have hz2 : (HomotopyEquiv.ofIso (intermediateStabilizeSelfIso P Q (m + 1))).inv =
        (intermediateStabilizeSelfIso P Q (m + 1)).inv := rfl
    rw [hz1, hz2, intermediateStabilizeSelfIso_inv_f_zero_of_pos P Q hn,
      intermediateStabilizeZeroToHomotopyEquiv_inv_f_zero P Q (m + 1) (m + 1) (le_refl _) hn,
      intermediateStabilizeZeroIso_succ_hom_f_zero P Q m]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Explicit degree-`0` formula for the forward map of
`stabilizeTopHomotopyEquivStabilizedFull P Q 0`. -/
@[reassoc]
theorem stabilizeTopHomotopyEquivStabilizedFull_hom_f_zero_zero
    (P Q : ChainComplex C ℕ) :
    (stabilizeTopHomotopyEquivStabilizedFull P Q 0).hom.f 0 =
      (stabilizeTopChainXIsoEq P 0 (stabilizeAltObj Q.X P.X 0)).hom ≫
        biprod.map (stabilizeAltObjZeroIso P.X Q.X).inv (𝟙 _) ≫
        (stabilizedFullXIsoLe P Q 0 (le_refl 0)).inv := by
  rw [stabilizeTopHomotopyEquivStabilizedFull, HomotopyEquiv.trans_hom, HomotopyEquiv.trans_hom,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  have hz1 : (HomotopyEquiv.ofIso (intermediateStabilizeZeroIso P Q 0).symm).hom =
      (intermediateStabilizeZeroIso P Q 0).inv := rfl
  have hm : (intermediateStabilizeZeroToHomotopyEquiv P Q 0 0 (le_refl 0)).hom =
      𝟙 (intermediateStabilize P Q 0 0) := rfl
  have hz2 : (HomotopyEquiv.ofIso (intermediateStabilizeSelfIso P Q 0)).hom =
      (intermediateStabilizeSelfIso P Q 0).hom := rfl
  rw [hz1, hm, hz2, HomologicalComplex.id_f, Category.comp_id,
    intermediateStabilizeZeroIso_zero_inv_f_zero P Q,
    intermediateStabilizeSelfIso_hom_f_zero_zero P Q]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Explicit degree-`0` formula for the backward map of
`stabilizeTopHomotopyEquivStabilizedFull P Q 0`. -/
@[reassoc]
theorem stabilizeTopHomotopyEquivStabilizedFull_inv_f_zero_zero
    (P Q : ChainComplex C ℕ) :
    (stabilizeTopHomotopyEquivStabilizedFull P Q 0).inv.f 0 =
      (stabilizedFullXIsoLe P Q 0 (le_refl 0)).hom ≫
        biprod.map (stabilizeAltObjZeroIso P.X Q.X).hom (𝟙 _) ≫
        (stabilizeTopChainXIsoEq P 0 (stabilizeAltObj Q.X P.X 0)).inv := by
  rw [stabilizeTopHomotopyEquivStabilizedFull, HomotopyEquiv.trans_inv, HomotopyEquiv.trans_inv,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  have hz1 : (HomotopyEquiv.ofIso (intermediateStabilizeZeroIso P Q 0).symm).inv =
      (intermediateStabilizeZeroIso P Q 0).hom := rfl
  have hm : (intermediateStabilizeZeroToHomotopyEquiv P Q 0 0 (le_refl 0)).inv =
      𝟙 (intermediateStabilize P Q 0 0) := rfl
  have hz2 : (HomotopyEquiv.ofIso (intermediateStabilizeSelfIso P Q 0)).inv =
      (intermediateStabilizeSelfIso P Q 0).inv := rfl
  rw [hz1, hm, hz2, HomologicalComplex.id_f, Category.id_comp,
    intermediateStabilizeSelfIso_inv_f_zero_zero P Q,
    intermediateStabilizeZeroIso_zero_hom_f_zero P Q]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Forward degree-`0` augmentation compatibility for
`stabilizeTopHomotopyEquivStabilizedFull P Q n` when `0 < n`. -/
@[reassoc]
theorem stabilizeTopHomotopyEquivStabilizedFull_hom_f_zero_comp_of_pos
    (P Q : ChainComplex C ℕ) {n : ℕ} (hn : 0 < n) {M : C} (ε : P.X 0 ⟶ M) :
    (stabilizeTopHomotopyEquivStabilizedFull P Q n).hom.f 0 ≫
        (stabilizedFullXIsoLe P Q n (Nat.zero_le n)).hom ≫
        biprod.fst ≫ (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε =
      (stabilizeTopChainXIsoLt P n (stabilizeAltObj Q.X P.X n) hn).hom ≫ ε := by
  rw [stabilizeTopHomotopyEquivStabilizedFull_hom_f_zero_of_pos_assoc P Q hn]
  simp only [Iso.inv_hom_id_assoc, biprod.inl_fst_assoc]

/-- Backward degree-`0` augmentation compatibility for
`stabilizeTopHomotopyEquivStabilizedFull P Q n` when `0 < n`. -/
@[reassoc]
theorem stabilizeTopHomotopyEquivStabilizedFull_inv_f_zero_comp_of_pos
    (P Q : ChainComplex C ℕ) {n : ℕ} (hn : 0 < n) {M : C} (ε : P.X 0 ⟶ M) :
    (stabilizeTopHomotopyEquivStabilizedFull P Q n).inv.f 0 ≫
        (stabilizeTopChainXIsoLt P n (stabilizeAltObj Q.X P.X n) hn).hom ≫ ε =
      (stabilizedFullXIsoLe P Q n (Nat.zero_le n)).hom ≫
        biprod.fst ≫ (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε := by
  rw [stabilizeTopHomotopyEquivStabilizedFull_inv_f_zero_of_pos_assoc P Q hn]
  simp only [Iso.inv_hom_id_assoc]

/-- Forward degree-`0` augmentation compatibility for
`stabilizeTopHomotopyEquivStabilizedFull P Q 0`. -/
@[reassoc]
theorem stabilizeTopHomotopyEquivStabilizedFull_hom_f_zero_comp_zero
    (P Q : ChainComplex C ℕ) {M : C} (ε : P.X 0 ⟶ M) :
    (stabilizeTopHomotopyEquivStabilizedFull P Q 0).hom.f 0 ≫
        (stabilizedFullXIsoLe P Q 0 (le_refl 0)).hom ≫
        biprod.fst ≫ (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε =
      (stabilizeTopChainXIsoEq P 0 (stabilizeAltObj Q.X P.X 0)).hom ≫ biprod.fst ≫ ε := by
  rw [stabilizeTopHomotopyEquivStabilizedFull_hom_f_zero_zero_assoc P Q]
  simp only [Iso.inv_hom_id_assoc, biprod.map_fst_assoc]

/-- Backward degree-`0` augmentation compatibility for
`stabilizeTopHomotopyEquivStabilizedFull P Q 0`. -/
@[reassoc]
theorem stabilizeTopHomotopyEquivStabilizedFull_inv_f_zero_comp_zero
    (P Q : ChainComplex C ℕ) {M : C} (ε : P.X 0 ⟶ M) :
    (stabilizeTopHomotopyEquivStabilizedFull P Q 0).inv.f 0 ≫
        (stabilizeTopChainXIsoEq P 0 (stabilizeAltObj Q.X P.X 0)).hom ≫ biprod.fst ≫ ε =
      (stabilizedFullXIsoLe P Q 0 (le_refl 0)).hom ≫
        biprod.fst ≫ (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ε := by
  rw [stabilizeTopHomotopyEquivStabilizedFull_inv_f_zero_zero_assoc P Q]
  simp only [Iso.inv_hom_id_assoc, biprod.map_fst_assoc]

end DiskSplitting

end Papers.arxiv_2308_11871
