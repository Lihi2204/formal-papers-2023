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

/-!
# Interpolating Stabilized Complexes and Endpoint Identifications

This module constructs the interpolating chain complexes `intermediateStabilize P Q n r`
(`0 ≤ r ≤ n`) from Section 2 of W. H. Mannan, *"Homotopy types of truncated projective
resolutions"* (`arXiv:2308.11871`, *Homology, Homotopy and Applications* 9(2), 445–449, 2007),
and establishes the endpoint chain isomorphisms identifying `𝒞₀` with `(1)` and `𝒞ₙ` with the
fully stabilized complex.

## Main declarations

- `Papers.arxiv_2308_11871.intermediateStabilizeObj`,
  `Papers.arxiv_2308_11871.intermediateStabilize`: the interpolating complex `𝒞ᵣ` for
  `0 ≤ r ≤ n`.
- `Papers.arxiv_2308_11871.intermediateStabilizeXIsoLt`,
  `Papers.arxiv_2308_11871.intermediateStabilizeXIsoEqEnd`,
  `Papers.arxiv_2308_11871.intermediateStabilizeXIsoEqMid`,
  `Papers.arxiv_2308_11871.intermediateStabilizeXIsoTop`,
  `Papers.arxiv_2308_11871.intermediateStabilizeXIsoUpper`: degreewise object isomorphisms for
  `intermediateStabilize`.
- `Papers.arxiv_2308_11871.intermediateStabilizeZeroIso`: canonical isomorphism `𝒞₀ ≅ (1)`.
- `Papers.arxiv_2308_11871.intermediateStabilizeSelfIso`: canonical isomorphism identifying
  `intermediateStabilize P Q n n` with `stabilizedFull P Q n`.

## Source correspondence

- `main.tex`:
  - Section 2 interpolating complexes `𝒞ᵣ` and `𝒞ₙ` (lines 156–181):
    `intermediateStabilize`, `intermediateStabilizeZeroIso`, `intermediateStabilizeSelfIso`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_11871

open CategoryTheory Category Limits ZeroObject

section InterpolatingComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Underlying degree-`k` object of the interpolating chain complex `𝒞ᵣ` for `0 ≤ r ≤ n`. -/
def intermediateStabilizeObj (P Q : ChainComplex C ℕ) (n r k : ℕ) : C :=
  if n < k then 0
  else if k < r then stabilizeAltObj P.X Q.X k ⊞ stabilizeAltObj Q.X P.X k
  else if k = r then
    if r = n then stabilizeAltObj P.X Q.X n ⊞ stabilizeAltObj Q.X P.X n
    else stabilizeAltObj P.X Q.X r
  else if k = n then P.X n ⊞ stabilizeAltObj Q.X P.X n
  else P.X k

/-- Degrees above `n` in `intermediateStabilizeObj` are zero. -/
lemma intermediateStabilizeObj_gt (P Q : ChainComplex C ℕ) {n r k : ℕ} (hk : n < k) :
    intermediateStabilizeObj P Q n r k = 0 := by
  simp [intermediateStabilizeObj, hk]

/-- Lower stabilized range `k < r ≤ n` in `intermediateStabilizeObj`. -/
lemma intermediateStabilizeObj_lt (P Q : ChainComplex C ℕ) {n r k : ℕ} (hkn : k ≤ n) (hkr : k < r) :
    intermediateStabilizeObj P Q n r k =
      (stabilizeAltObj P.X Q.X k ⊞ stabilizeAltObj Q.X P.X k) := by
  simp [intermediateStabilizeObj, Nat.not_lt.mpr hkn, hkr]

/-- Endpoint degree `k = r = n` in `intermediateStabilizeObj`. -/
lemma intermediateStabilizeObj_eq_end (P Q : ChainComplex C ℕ) (n : ℕ) :
    intermediateStabilizeObj P Q n n n =
      (stabilizeAltObj P.X Q.X n ⊞ stabilizeAltObj Q.X P.X n) := by
  simp [intermediateStabilizeObj]

/-- Equality variant of `intermediateStabilizeObj_eq_end`. -/
lemma intermediateStabilizeObj_eq_end_of_eq (P Q : ChainComplex C ℕ) {n r k : ℕ}
    (h1 : k = r) (h2 : r = n) :
    intermediateStabilizeObj P Q n r k =
      (stabilizeAltObj P.X Q.X k ⊞ stabilizeAltObj Q.X P.X k) := by
  subst h1
  subst h2
  exact intermediateStabilizeObj_eq_end P Q _

/-- Pivot degree `k = r < n` in `intermediateStabilizeObj`. -/
lemma intermediateStabilizeObj_eq_mid (P Q : ChainComplex C ℕ) {n r : ℕ} (hrn : r < n) :
    intermediateStabilizeObj P Q n r r = stabilizeAltObj P.X Q.X r := by
  simp [intermediateStabilizeObj, Nat.not_lt.mpr hrn.le, hrn.ne]

/-- Equality variant of `intermediateStabilizeObj_eq_mid`. -/
lemma intermediateStabilizeObj_eq_mid_of_eq (P Q : ChainComplex C ℕ) {n r k : ℕ}
    (hkr : k = r) (hrn : r < n) :
    intermediateStabilizeObj P Q n r k = stabilizeAltObj P.X Q.X k := by
  subst hkr
  exact intermediateStabilizeObj_eq_mid P Q hrn

/-- Top degree `k = n` when `r < n` in `intermediateStabilizeObj`. -/
lemma intermediateStabilizeObj_top (P Q : ChainComplex C ℕ) {n r : ℕ} (hrn : r < n) :
    intermediateStabilizeObj P Q n r n = (P.X n ⊞ stabilizeAltObj Q.X P.X n) := by
  simp [intermediateStabilizeObj, Nat.not_lt.mpr hrn.le, hrn.ne']

/-- Equality variant of `intermediateStabilizeObj_top`. -/
lemma intermediateStabilizeObj_top_of_eq (P Q : ChainComplex C ℕ) {n r k : ℕ}
    (hkn : k = n) (hrn : r < n) :
    intermediateStabilizeObj P Q n r k = (P.X k ⊞ stabilizeAltObj Q.X P.X k) := by
  subst hkn
  exact intermediateStabilizeObj_top P Q hrn

/-- Unstabilized intermediate degrees `r < k < n` in `intermediateStabilizeObj`. -/
lemma intermediateStabilizeObj_upper (P Q : ChainComplex C ℕ) {n r k : ℕ} (hrk : r < k)
    (hkn : k < n) : intermediateStabilizeObj P Q n r k = P.X k := by
  simp [intermediateStabilizeObj, Nat.not_lt.mpr hkn.le, Nat.not_lt.mpr hrk.le, hrk.ne', hkn.ne]

/-- The interpolating chain complex `𝒞ᵣ` (`0 ≤ r ≤ n`) connecting
`stabilizeTopChain P n (Sₙ)` (`r = 0`) with `stabilizedFull P Q n` (`r = n`). -/
def intermediateStabilize (P Q : ChainComplex C ℕ) (n r : ℕ) : ChainComplex C ℕ :=
  ChainComplex.of (intermediateStabilizeObj P Q n r)
    (fun k ↦
      if hkn : k + 1 ≤ n then
        if h1 : k + 1 < r then
          eqToHom (intermediateStabilizeObj_lt P Q hkn h1) ≫ biprod.fst ≫
            stabilizeAltDiff P Q k ≫
            eqToHom (intermediateStabilizeObj_lt P Q (Nat.le_of_lt hkn)
              (Nat.lt_of_succ_lt h1)).symm
        else if h2 : k + 1 = r then
          if hrn : r = n then
            eqToHom (intermediateStabilizeObj_eq_end_of_eq P Q h2 hrn) ≫ biprod.fst ≫
              stabilizeAltDiff P Q k ≫
              eqToHom (intermediateStabilizeObj_lt P Q (Nat.le_of_lt hkn) (by omega)).symm
          else
            eqToHom (intermediateStabilizeObj_eq_mid_of_eq P Q h2 (by omega)) ≫
              stabilizeAltDiff P Q k ≫
              eqToHom (intermediateStabilizeObj_lt P Q (Nat.le_of_lt hkn) (by omega)).symm
        else if h3 : k = r then
          if hk1n : k + 1 = n then
            eqToHom (intermediateStabilizeObj_top_of_eq P Q hk1n (by omega)) ≫
              biprod.fst ≫ P.d (k + 1) k ≫ stabilizeAltIncl P.X Q.X k ≫
              eqToHom (intermediateStabilizeObj_eq_mid_of_eq P Q h3 (by omega)).symm
          else
            eqToHom (intermediateStabilizeObj_upper P Q (by omega) (by omega)) ≫
              P.d (k + 1) k ≫ stabilizeAltIncl P.X Q.X k ≫
              eqToHom (intermediateStabilizeObj_eq_mid_of_eq P Q h3 (by omega)).symm
        else
          if hk1n : k + 1 = n then
            eqToHom (intermediateStabilizeObj_top_of_eq P Q hk1n (by omega)) ≫ biprod.fst ≫
              P.d (k + 1) k ≫
              eqToHom (intermediateStabilizeObj_upper P Q (by omega) (by omega)).symm
          else
            eqToHom (intermediateStabilizeObj_upper P Q (by omega) (by omega)) ≫
              P.d (k + 1) k ≫
              eqToHom (intermediateStabilizeObj_upper P Q (by omega) (by omega)).symm
      else 0)
    (fun k ↦ by
      split_ifs
      all_goals try omega
      all_goals simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        stabilizeAltDiff_comp_fst_comp_stabilizeAltDiff_assoc,
        d_comp_stabilizeAltIncl_succ_comp_stabilizeAltDiff_assoc,
        P.d_comp_d_assoc, zero_comp, comp_zero])

@[simp]
lemma intermediateStabilize_X (P Q : ChainComplex C ℕ) (n r k : ℕ) :
    (intermediateStabilize P Q n r).X k = intermediateStabilizeObj P Q n r k := by rfl

/-- Degrees above `n` in `intermediateStabilize P Q n r` are zero objects. -/
lemma isZero_intermediateStabilize_X_gt (P Q : ChainComplex C ℕ) (n r : ℕ) {k : ℕ}
    (hk : n < k) : IsZero ((intermediateStabilize P Q n r).X k) := by
  rw [intermediateStabilize_X, intermediateStabilizeObj_gt P Q hk]
  exact Limits.isZero_zero C

/-- Degree-`k` isomorphism `(intermediateStabilize P Q n r).X k ≅ T_k ⊞ S_k` for `k ≤ n`,
`k < r`. -/
def intermediateStabilizeXIsoLt (P Q : ChainComplex C ℕ) (n r : ℕ) {k : ℕ}
    (hkn : k ≤ n) (hkr : k < r) :
    (intermediateStabilize P Q n r).X k ≅ stabilizeAltObj P.X Q.X k ⊞ stabilizeAltObj Q.X P.X k :=
  eqToIso (intermediateStabilizeObj_lt P Q hkn hkr)

/-- Degree-`n` isomorphism `(intermediateStabilize P Q n n).X n ≅ T_n ⊞ S_n`. -/
def intermediateStabilizeXIsoEqEnd (P Q : ChainComplex C ℕ) (n : ℕ) :
    (intermediateStabilize P Q n n).X n ≅ stabilizeAltObj P.X Q.X n ⊞ stabilizeAltObj Q.X P.X n :=
  eqToIso (intermediateStabilizeObj_eq_end P Q n)

/-- Degree-`r` isomorphism `(intermediateStabilize P Q n r).X r ≅ T_r` for `r < n`. -/
def intermediateStabilizeXIsoEqMid (P Q : ChainComplex C ℕ) {n r : ℕ} (hrn : r < n) :
    (intermediateStabilize P Q n r).X r ≅ stabilizeAltObj P.X Q.X r :=
  eqToIso (intermediateStabilizeObj_eq_mid P Q hrn)

/-- Degree-`n` isomorphism `(intermediateStabilize P Q n r).X n ≅ P.X n ⊞ S_n` for `r < n`. -/
def intermediateStabilizeXIsoTop (P Q : ChainComplex C ℕ) {n r : ℕ} (hrn : r < n) :
    (intermediateStabilize P Q n r).X n ≅ P.X n ⊞ stabilizeAltObj Q.X P.X n :=
  eqToIso (intermediateStabilizeObj_top P Q hrn)

/-- Degree-`k` isomorphism `(intermediateStabilize P Q n r).X k ≅ P.X k` for `r < k < n`. -/
def intermediateStabilizeXIsoUpper (P Q : ChainComplex C ℕ) {n r k : ℕ}
    (hrk : r < k) (hkn : k < n) :
    (intermediateStabilize P Q n r).X k ≅ P.X k :=
  eqToIso (intermediateStabilizeObj_upper P Q hrk hkn)

@[simp]
lemma intermediateStabilize_d_lt (P Q : ChainComplex C ℕ) {n r k : ℕ}
    (hkn : k + 1 ≤ n) (hkr : k + 1 < r) :
    (intermediateStabilize P Q n r).d (k + 1) k =
      (intermediateStabilizeXIsoLt P Q n r hkn hkr).hom ≫ biprod.fst ≫ stabilizeAltDiff P Q k ≫
        (intermediateStabilizeXIsoLt P Q n r (Nat.le_of_lt hkn)
          (Nat.lt_of_succ_lt hkr)).inv := by
  dsimp only [intermediateStabilize]
  rw [ChainComplex.of_d, dite_eq_left hkn, dite_eq_left hkr]
  rfl

@[simp]
lemma intermediateStabilize_d_eq_end (P Q : ChainComplex C ℕ) (m : ℕ) :
    (intermediateStabilize P Q (m + 1) (m + 1)).d (m + 1) m =
      (intermediateStabilizeXIsoEqEnd P Q (m + 1)).hom ≫ biprod.fst ≫ stabilizeAltDiff P Q m ≫
        (intermediateStabilizeXIsoLt P Q (m + 1) (m + 1) (Nat.le_succ m)
          (Nat.lt_succ_self m)).inv := by
  dsimp only [intermediateStabilize]
  rw [ChainComplex.of_d, dite_eq_left (le_refl _), dite_eq_right (Nat.lt_irrefl _),
    dite_eq_left rfl, dite_eq_left rfl]
  rfl

@[simp]
lemma intermediateStabilize_d_eq_mid (P Q : ChainComplex C ℕ) {n m : ℕ} (hrn : m + 1 < n) :
    (intermediateStabilize P Q n (m + 1)).d (m + 1) m =
      (intermediateStabilizeXIsoEqMid P Q hrn).hom ≫ stabilizeAltDiff P Q m ≫
        (intermediateStabilizeXIsoLt P Q n (m + 1) (Nat.le_of_lt (Nat.lt_of_succ_lt hrn))
          (Nat.lt_succ_self m)).inv := by
  dsimp only [intermediateStabilize]
  rw [ChainComplex.of_d, dite_eq_left hrn.le, dite_eq_right (Nat.lt_irrefl _), dite_eq_left rfl,
    dite_eq_right hrn.ne]
  rfl

@[simp]
lemma intermediateStabilize_d_above_eq (P Q : ChainComplex C ℕ) (r : ℕ) :
    (intermediateStabilize P Q (r + 1) r).d (r + 1) r =
      (intermediateStabilizeXIsoTop P Q (Nat.lt_succ_self r)).hom ≫ biprod.fst ≫
        P.d (r + 1) r ≫ stabilizeAltIncl P.X Q.X r ≫
        (intermediateStabilizeXIsoEqMid P Q (Nat.lt_succ_self r)).inv := by
  dsimp only [intermediateStabilize]
  rw [ChainComplex.of_d, dite_eq_left (le_refl _), dite_eq_right (Nat.not_lt.mpr (Nat.le_succ r)),
    dite_eq_right (Nat.succ_ne_self r), dite_eq_left rfl, dite_eq_left rfl]
  rfl

@[simp]
lemma intermediateStabilize_d_above_lt (P Q : ChainComplex C ℕ) {n r : ℕ} (hrn : r + 1 < n) :
    (intermediateStabilize P Q n r).d (r + 1) r =
      (intermediateStabilizeXIsoUpper P Q (Nat.lt_succ_self r) hrn).hom ≫
        P.d (r + 1) r ≫ stabilizeAltIncl P.X Q.X r ≫
        (intermediateStabilizeXIsoEqMid P Q (Nat.lt_trans (Nat.lt_succ_self r) hrn)).inv := by
  dsimp only [intermediateStabilize]
  rw [ChainComplex.of_d, dite_eq_left hrn.le, dite_eq_right (Nat.not_lt.mpr (Nat.le_succ r)),
    dite_eq_right (Nat.succ_ne_self r), dite_eq_left rfl, dite_eq_right hrn.ne]
  rfl

@[simp]
lemma intermediateStabilize_d_top (P Q : ChainComplex C ℕ) {m r : ℕ} (hrm : r < m) :
    (intermediateStabilize P Q (m + 1) r).d (m + 1) m =
      (intermediateStabilizeXIsoTop P Q (Nat.lt_succ_of_lt hrm)).hom ≫ biprod.fst ≫
        P.d (m + 1) m ≫ (intermediateStabilizeXIsoUpper P Q hrm (Nat.lt_succ_self m)).inv := by
  dsimp only [intermediateStabilize]
  rw [ChainComplex.of_d, dite_eq_left (le_refl _), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right hrm.ne', dite_eq_left rfl]
  rfl

@[simp]
lemma intermediateStabilize_d_upper (P Q : ChainComplex C ℕ) {n r k : ℕ}
    (hrk : r < k) (hkn : k + 1 < n) :
    (intermediateStabilize P Q n r).d (k + 1) k =
      (intermediateStabilizeXIsoUpper P Q (Nat.lt_trans hrk (Nat.lt_succ_self k)) hkn).hom ≫
        P.d (k + 1) k ≫ (intermediateStabilizeXIsoUpper P Q hrk
          (Nat.lt_trans (Nat.lt_succ_self k) hkn)).inv := by
  dsimp only [intermediateStabilize]
  rw [ChainComplex.of_d, dite_eq_left hkn.le, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right hrk.ne', dite_eq_right hkn.ne]
  rfl

@[simp]
lemma intermediateStabilize_d_eq_zero_of_le (P Q : ChainComplex C ℕ) {n r k : ℕ} (hk : n ≤ k) :
    (intermediateStabilize P Q n r).d (k + 1) k = 0 := by
  dsimp only [intermediateStabilize]
  rw [ChainComplex.of_d, dite_eq_right (by omega)]
  rfl

end InterpolatingComplex

section EndpointIsos

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

private def intermediateStabilizeZeroIsoZero (P Q : ChainComplex C ℕ) :
    intermediateStabilize P Q 0 0 ≅ stabilizeTopChain P 0 (stabilizeAltObj Q.X P.X 0) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun k ↦
    if hk : 0 < k then
      IsZero.iso (isZero_intermediateStabilize_X_gt P Q 0 0 hk)
        (isZero_stabilizeTopChain_X_gt P 0 _ hk)
    else
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
      (intermediateStabilize P Q 0 0).XIsoOfEq hk0 ≪≫
        intermediateStabilizeXIsoEqEnd P Q 0 ≪≫
        biprod.mapIso (stabilizeAltObjZeroIso P.X Q.X) (Iso.refl _) ≪≫
        (stabilizeTopChainXIsoEq P 0 _).symm ≪≫
        ((stabilizeTopChain P 0 _).XIsoOfEq hk0.symm)) ?_
  intro i j hij
  rw [ComplexShape.down_Rel] at hij
  subst hij
  exact (isZero_intermediateStabilize_X_gt P Q 0 0 (Nat.succ_pos j)).eq_of_src _ _

private def intermediateStabilizeZeroIsoAux (P Q : ChainComplex C ℕ) {n : ℕ} (hn0 : 0 < n)
    (k : ℕ) :
    (intermediateStabilize P Q n 0).X k ≅
      (stabilizeTopChain P n (stabilizeAltObj Q.X P.X n)).X k :=
  if hnk : n < k then
    IsZero.iso (isZero_intermediateStabilize_X_gt P Q n 0 hnk)
      (isZero_stabilizeTopChain_X_gt P n _ hnk)
  else if hk0 : k = 0 then
    (intermediateStabilize P Q n 0).XIsoOfEq hk0 ≪≫
      intermediateStabilizeXIsoEqMid P Q hn0 ≪≫
      stabilizeAltObjZeroIso P.X Q.X ≪≫
      (stabilizeTopChainXIsoLt P n _ hn0).symm ≪≫
      ((stabilizeTopChain P n _).XIsoOfEq hk0.symm)
  else if hkn : k = n then
    (intermediateStabilize P Q n 0).XIsoOfEq hkn ≪≫
      intermediateStabilizeXIsoTop P Q hn0 ≪≫
      (stabilizeTopChainXIsoEq P n _).symm ≪≫
      ((stabilizeTopChain P n _).XIsoOfEq hkn.symm)
  else
    intermediateStabilizeXIsoUpper P Q (by omega) (by omega) ≪≫
      (stabilizeTopChainXIsoLt P n _ (by omega)).symm

private lemma intermediateStabilizeZeroIsoAux_zero (P Q : ChainComplex C ℕ) {n : ℕ}
    (hn0 : 0 < n) :
    (intermediateStabilizeZeroIsoAux P Q hn0 0).hom =
      (intermediateStabilizeXIsoEqMid P Q hn0).hom ≫
        (stabilizeAltObjZeroIso P.X Q.X).hom ≫
        (stabilizeTopChainXIsoLt P n _ hn0).inv := by
  unfold intermediateStabilizeZeroIsoAux
  rw [dite_eq_right (by omega), dite_eq_left rfl]
  simp only [Iso.trans_hom, Iso.symm_hom, HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom,
    Category.id_comp, Category.comp_id]

private lemma intermediateStabilizeZeroIsoAux_top (P Q : ChainComplex C ℕ) {n : ℕ}
    (hn0 : 0 < n) :
    (intermediateStabilizeZeroIsoAux P Q hn0 n).hom =
      (intermediateStabilizeXIsoTop P Q hn0).hom ≫
        (stabilizeTopChainXIsoEq P n _).inv := by
  unfold intermediateStabilizeZeroIsoAux
  rw [dite_eq_right (Nat.lt_irrefl n), dite_eq_right hn0.ne', dite_eq_left rfl]
  simp only [Iso.trans_hom, Iso.symm_hom, HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom,
    Category.id_comp, Category.comp_id]

private lemma intermediateStabilizeZeroIsoAux_upper (P Q : ChainComplex C ℕ) {n k : ℕ}
    (hk0 : 0 < k) (hkn : k < n) :
    (intermediateStabilizeZeroIsoAux P Q (hk0.trans hkn) k).hom =
      (intermediateStabilizeXIsoUpper P Q hk0 hkn).hom ≫
        (stabilizeTopChainXIsoLt P n _ hkn).inv := by
  unfold intermediateStabilizeZeroIsoAux
  rw [dite_eq_right (by omega), dite_eq_right hk0.ne', dite_eq_right hkn.ne]
  rfl

private def intermediateStabilizeZeroIsoSucc (P Q : ChainComplex C ℕ) {n : ℕ} (hn0 : 0 < n) :
    intermediateStabilize P Q n 0 ≅ stabilizeTopChain P n (stabilizeAltObj Q.X P.X n) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (intermediateStabilizeZeroIsoAux P Q hn0) ?_
  intro i j hij
  rw [ComplexShape.down_Rel] at hij
  subst hij
  by_cases hkn : j + 1 ≤ n
  · cases j with
    | zero =>
      by_cases hn1 : 1 < n
      · rw [intermediateStabilizeZeroIsoAux_zero P Q hn0,
          show intermediateStabilizeZeroIsoAux P Q hn0 (0 + 1) =
            intermediateStabilizeZeroIsoAux P Q hn0 1 from rfl,
          intermediateStabilizeZeroIsoAux_upper P Q (by omega : 0 < 1) hn1,
          intermediateStabilize_d_above_lt P Q hn1, stabilizeTopChain_d_lt P n _ hn1]
        simp only [Category.assoc, Iso.inv_hom_id_assoc,
          stabilizeAltIncl_zero_comp_zeroIso_hom_assoc]
      · have hn1' : n = 1 := by omega
        subst hn1'
        rw [intermediateStabilizeZeroIsoAux_zero P Q hn0,
          show intermediateStabilizeZeroIsoAux P Q hn0 (0 + 1) =
            intermediateStabilizeZeroIsoAux P Q hn0 1 from rfl,
          intermediateStabilizeZeroIsoAux_top P Q hn0,
          intermediateStabilize_d_above_eq P Q 0, stabilizeTopChain_d_top P 0]
        simp only [Category.assoc, Iso.inv_hom_id_assoc,
          stabilizeAltIncl_zero_comp_zeroIso_hom_assoc]
    | succ m =>
      by_cases hkn' : m + 1 + 1 < n
      · rw [intermediateStabilizeZeroIsoAux_upper P Q (by omega : 0 < m + 1) (by omega),
          intermediateStabilizeZeroIsoAux_upper P Q (by omega : 0 < m + 1 + 1) hkn',
          intermediateStabilize_d_upper P Q (by omega : 0 < m + 1) hkn',
          stabilizeTopChain_d_lt P n _ hkn']
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      · have heq : n = m + 1 + 1 := by omega
        subst heq
        rw [intermediateStabilizeZeroIsoAux_upper P Q (by omega : 0 < m + 1) (by omega),
          intermediateStabilizeZeroIsoAux_top P Q hn0,
          intermediateStabilize_d_top P Q (by omega : 0 < m + 1),
          stabilizeTopChain_d_top P (m + 1)]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · apply (isZero_intermediateStabilize_X_gt P Q n 0 (by omega)).eq_of_src

/-- Canonical isomorphism identifying `intermediateStabilize P Q n 0` with the top-stabilized
complex `stabilizeTopChain P n (Sₙ)`. -/
def intermediateStabilizeZeroIso (P Q : ChainComplex C ℕ) (n : ℕ) :
    intermediateStabilize P Q n 0 ≅ stabilizeTopChain P n (stabilizeAltObj Q.X P.X n) :=
  match n with
  | 0 => intermediateStabilizeZeroIsoZero P Q
  | n + 1 => intermediateStabilizeZeroIsoSucc P Q (Nat.succ_pos n)

@[simp]
lemma intermediateStabilizeZeroIso_zero_hom_f_zero (P Q : ChainComplex C ℕ) :
    (intermediateStabilizeZeroIso P Q 0).hom.f 0 =
      (intermediateStabilizeXIsoEqEnd P Q 0).hom ≫
        biprod.map (stabilizeAltObjZeroIso P.X Q.X).hom (𝟙 _) ≫
        (stabilizeTopChainXIsoEq P 0 (stabilizeAltObj Q.X P.X 0)).inv := by
  simp only [intermediateStabilizeZeroIso, intermediateStabilizeZeroIsoZero,
    HomologicalComplex.Hom.isoOfComponents_hom_f, dite_eq_right (Nat.lt_irrefl 0),
    HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom,
    biprod.mapIso_hom, Category.id_comp, Category.comp_id]

@[simp]
lemma intermediateStabilizeZeroIso_zero_inv_f_zero (P Q : ChainComplex C ℕ) :
    (intermediateStabilizeZeroIso P Q 0).inv.f 0 =
      (stabilizeTopChainXIsoEq P 0 (stabilizeAltObj Q.X P.X 0)).hom ≫
        biprod.map (stabilizeAltObjZeroIso P.X Q.X).inv (𝟙 _) ≫
        (intermediateStabilizeXIsoEqEnd P Q 0).inv := by
  simp only [intermediateStabilizeZeroIso, intermediateStabilizeZeroIsoZero,
    HomologicalComplex.Hom.isoOfComponents_inv_f, dite_eq_right (Nat.lt_irrefl 0),
    HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_inv, Iso.trans_inv, Iso.symm_inv,
    biprod.mapIso_inv, Category.id_comp, Category.comp_id, Category.assoc]

@[simp]
lemma intermediateStabilizeZeroIso_succ_hom_f_zero (P Q : ChainComplex C ℕ) (m : ℕ) :
    (intermediateStabilizeZeroIso P Q (m + 1)).hom.f 0 =
      (intermediateStabilizeXIsoEqMid P Q (Nat.succ_pos m)).hom ≫
        (stabilizeAltObjZeroIso P.X Q.X).hom ≫
        (stabilizeTopChainXIsoLt P (m + 1) _ (Nat.succ_pos m)).inv := by
  exact intermediateStabilizeZeroIsoAux_zero P Q (Nat.succ_pos m)

@[simp]
lemma intermediateStabilizeZeroIso_succ_inv_f_zero (P Q : ChainComplex C ℕ) (m : ℕ) :
    (intermediateStabilizeZeroIso P Q (m + 1)).inv.f 0 =
      (stabilizeTopChainXIsoLt P (m + 1) _ (Nat.succ_pos m)).hom ≫
        (stabilizeAltObjZeroIso P.X Q.X).inv ≫
        (intermediateStabilizeXIsoEqMid P Q (Nat.succ_pos m)).inv := by
  rw [← cancel_epi ((intermediateStabilizeZeroIso P Q (m + 1)).hom.f 0),
    ← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f,
    intermediateStabilizeZeroIso_succ_hom_f_zero]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

private def intermediateStabilizeSelfIsoAux (P Q : ChainComplex C ℕ) (n k : ℕ) :
    (intermediateStabilize P Q n n).X k ≅ (stabilizedFull P Q n).X k :=
  if hnk : n < k then
    IsZero.iso (isZero_intermediateStabilize_X_gt P Q n n hnk)
      (isZero_stabilizedFull_X_gt P Q n hnk)
  else if hkn : k = n then
    (intermediateStabilize P Q n n).XIsoOfEq hkn ≪≫
      intermediateStabilizeXIsoEqEnd P Q n ≪≫
      (stabilizedFullXIsoLe P Q n (le_refl n)).symm ≪≫
      ((stabilizedFull P Q n).XIsoOfEq hkn.symm)
  else
    intermediateStabilizeXIsoLt P Q n n (by omega) (by omega) ≪≫
      (stabilizedFullXIsoLe P Q n (by omega)).symm

private lemma intermediateStabilizeSelfIsoAux_lt (P Q : ChainComplex C ℕ) {n k : ℕ}
    (hkn : k < n) :
    (intermediateStabilizeSelfIsoAux P Q n k).hom =
      (intermediateStabilizeXIsoLt P Q n n hkn.le hkn).hom ≫
        (stabilizedFullXIsoLe P Q n hkn.le).inv := by
  unfold intermediateStabilizeSelfIsoAux
  rw [dite_eq_right (by omega), dite_eq_right hkn.ne]
  rfl

private lemma intermediateStabilizeSelfIsoAux_eq (P Q : ChainComplex C ℕ) (n : ℕ) :
    (intermediateStabilizeSelfIsoAux P Q n n).hom =
      (intermediateStabilizeXIsoEqEnd P Q n).hom ≫
        (stabilizedFullXIsoLe P Q n (le_refl n)).inv := by
  unfold intermediateStabilizeSelfIsoAux
  rw [dite_eq_right (Nat.lt_irrefl n), dite_eq_left rfl]
  simp only [Iso.trans_hom, Iso.symm_hom, HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom,
    Category.id_comp, Category.comp_id]

/-- Canonical isomorphism identifying `intermediateStabilize P Q n n` with the fully stabilized
complex `stabilizedFull P Q n`. -/
def intermediateStabilizeSelfIso (P Q : ChainComplex C ℕ) (n : ℕ) :
    intermediateStabilize P Q n n ≅ stabilizedFull P Q n := by
  refine HomologicalComplex.Hom.isoOfComponents
    (intermediateStabilizeSelfIsoAux P Q n) ?_
  intro i j hij
  rw [ComplexShape.down_Rel] at hij
  subst hij
  by_cases hkn : j + 1 ≤ n
  · rcases eq_or_lt_of_le hkn with heq | hlt
    · have hn' : n = j + 1 := heq.symm
      subst hn'
      rw [intermediateStabilizeSelfIsoAux_lt P Q (Nat.lt_succ_self j),
        intermediateStabilizeSelfIsoAux_eq P Q (j + 1),
        intermediateStabilize_d_eq_end P Q j, stabilizedFull_d_le P Q (j + 1) (le_refl _)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · rw [intermediateStabilizeSelfIsoAux_lt P Q hlt,
        intermediateStabilizeSelfIsoAux_lt P Q (Nat.lt_of_succ_lt hlt),
        intermediateStabilize_d_lt P Q hkn hlt, stabilizedFull_d_le P Q n hkn]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · apply (isZero_intermediateStabilize_X_gt P Q n n (by omega)).eq_of_src

@[simp]
lemma intermediateStabilizeSelfIso_hom_f_zero_of_pos (P Q : ChainComplex C ℕ) {n : ℕ}
    (hn : 0 < n) :
    (intermediateStabilizeSelfIso P Q n).hom.f 0 =
      (intermediateStabilizeXIsoLt P Q n n (Nat.zero_le n) hn).hom ≫
        (stabilizedFullXIsoLe P Q n (Nat.zero_le n)).inv :=
  intermediateStabilizeSelfIsoAux_lt P Q hn

@[simp]
lemma intermediateStabilizeSelfIso_inv_f_zero_of_pos (P Q : ChainComplex C ℕ) {n : ℕ}
    (hn : 0 < n) :
    (intermediateStabilizeSelfIso P Q n).inv.f 0 =
      (stabilizedFullXIsoLe P Q n (Nat.zero_le n)).hom ≫
        (intermediateStabilizeXIsoLt P Q n n (Nat.zero_le n) hn).inv := by
  rw [← cancel_epi ((intermediateStabilizeSelfIso P Q n).hom.f 0),
    ← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f,
    intermediateStabilizeSelfIso_hom_f_zero_of_pos P Q hn]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

@[simp]
lemma intermediateStabilizeSelfIso_hom_f_zero_zero (P Q : ChainComplex C ℕ) :
    (intermediateStabilizeSelfIso P Q 0).hom.f 0 =
      (intermediateStabilizeXIsoEqEnd P Q 0).hom ≫
        (stabilizedFullXIsoLe P Q 0 (le_refl 0)).inv :=
  intermediateStabilizeSelfIsoAux_eq P Q 0

@[simp]
lemma intermediateStabilizeSelfIso_inv_f_zero_zero (P Q : ChainComplex C ℕ) :
    (intermediateStabilizeSelfIso P Q 0).inv.f 0 =
      (stabilizedFullXIsoLe P Q 0 (le_refl 0)).hom ≫
        (intermediateStabilizeXIsoEqEnd P Q 0).inv := by
  rw [← cancel_epi ((intermediateStabilizeSelfIso P Q 0).hom.f 0),
    ← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f,
    intermediateStabilizeSelfIso_hom_f_zero_zero]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

end EndpointIsos

end Papers.arxiv_2308_11871
