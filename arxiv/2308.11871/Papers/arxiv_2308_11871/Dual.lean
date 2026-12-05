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

public import Papers.arxiv_2308_11871.Comparison

/-!
# Duality and Stabilization for Truncated Injective Resolutions

This module establishes the opposite-category duality bridge between `ℕ`-indexed cochain complexes
in a preadditive category `C` and `ℕ`-indexed chain complexes in `Cᵒᵖ`, and deduces the
categorical stabilization theorem for truncated injective resolutions from Section 3 of
W. H. Mannan, *"Homotopy types of truncated projective resolutions"* (`arXiv:2308.11871`,
*Homology, Homotopy and Applications* 9(2), 445–449, 2007):

- `opChain`, `opChainMap`, `unopChainMap`, `unopHomotopy`, and `unopHomotopyEquiv`: functorial
  duality taking a chain homotopy equivalence `HomotopyEquiv (opChain I) (opChain J)` in
  `ChainComplex Cᵒᵖ ℕ` to a cochain homotopy equivalence `HomotopyEquiv I J` in
  `CochainComplex C ℕ`.
- `stabilizeTopCochainOpChainIso`: chain isomorphism identifying
  `opChain (stabilizeTopCochain I n S)` with `stabilizeTopChain (opChain I) n (op S)`.
- `stabilizeTopHomotopyEquivOfInjective`: explicit cochain `HomotopyEquiv` between
  `stabilizeTopCochain I n (S'ₙ)` and `stabilizeTopCochain J n (T'ₙ)` for two length-`n` truncated
  injective resolutions of `M`, together with forward and backward degree-`0` coaugmentation
  compatibility theorems (`0 < n` and `n = 0`).

## Main declarations

- `Papers.arxiv_2308_11871.opChain`, `Papers.arxiv_2308_11871.opChainMap`,
  `Papers.arxiv_2308_11871.unopChainMap`, `Papers.arxiv_2308_11871.unopHomotopy`,
  `Papers.arxiv_2308_11871.unopHomotopyEquiv`.
- `Papers.arxiv_2308_11871.exactAt_opChain_of_exactAt`,
  `Papers.arxiv_2308_11871.stabilizeAltObjOpIso`,
  `Papers.arxiv_2308_11871.stabilizeTopChainIsoOfIso`,
  `Papers.arxiv_2308_11871.stabilizeTopCochainOpChainIso`.
- `Papers.arxiv_2308_11871.stabilizeTopHomotopyEquivOfInjective`,
  `Papers.arxiv_2308_11871.stabilizeTopHomotopyEquivOfInjective_hom_f_zero_comp_of_pos`,
  `Papers.arxiv_2308_11871.stabilizeTopHomotopyEquivOfInjective_inv_f_zero_comp_of_pos`,
  `Papers.arxiv_2308_11871.stabilizeTopHomotopyEquivOfInjective_hom_f_zero_comp_zero`,
  `Papers.arxiv_2308_11871.stabilizeTopHomotopyEquivOfInjective_inv_f_zero_comp_zero`.

## Source correspondence

- `main.tex`:
  - Section 3 Theorem (`thm`, lines 408–418): dualization to injective resolutions via opposite
    category chain complexes.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_11871

open CategoryTheory Category Limits ZeroObject Opposite

section OpChainDuality

variable {C : Type*} [Category* C]

section

variable [HasZeroMorphisms C]

/-- Opposite `ℕ`-indexed chain complex in `Cᵒᵖ` associated to a cochain complex `I` in `C`,
sending degree `i` to `op (I.X i)` and differential `i ⟶ j` to `(I.d j i).op`. -/
abbrev opChain (I : CochainComplex C ℕ) : ChainComplex Cᵒᵖ ℕ where
  X i := op (I.X i)
  d i j := (I.d j i).op
  shape i j hij := by rw [I.shape j i hij, op_zero]
  d_comp_d' _ _ _ _ _ := by rw [← op_comp, I.d_comp_d, op_zero]

/-- Degree-`i` object of `opChain I` is `op (I.X i)`. -/
lemma opChain_X (I : CochainComplex C ℕ) (i : ℕ) : (opChain I).X i = op (I.X i) := by rfl

/-- Differential `(opChain I).d i j` equals `(I.d j i).op`. -/
lemma opChain_d (I : CochainComplex C ℕ) (i j : ℕ) : (opChain I).d i j = (I.d j i).op := by rfl

/-- Opposite chain map `opChain J ⟶ opChain I` induced by a cochain map `f : I ⟶ J`. -/
@[expose] def opChainMap {I J : CochainComplex C ℕ} (f : I ⟶ J) : opChain J ⟶ opChain I where
  f i := (f.f i).op
  comm' i j _ := by rw [opChain_d, opChain_d, ← op_comp, ← op_comp, f.comm j i]

@[simp]
lemma opChainMap_f {I J : CochainComplex C ℕ} (f : I ⟶ J) (i : ℕ) :
    (opChainMap f).f i = (f.f i).op := by rfl

/-- Cochain map `I ⟶ J` obtained by unopping a chain map `φ : opChain J ⟶ opChain I`. -/
@[expose] def unopChainMap {I J : CochainComplex C ℕ} (φ : opChain J ⟶ opChain I) : I ⟶ J where
  f i := (φ.f i).unop
  comm' i j _ := Quiver.Hom.op_inj (by
    rw [op_comp, op_comp, Quiver.Hom.op_unop, Quiver.Hom.op_unop]
    exact (φ.comm j i).symm)

@[simp]
lemma unopChainMap_f {I J : CochainComplex C ℕ} (φ : opChain J ⟶ opChain I) (i : ℕ) :
    (unopChainMap φ).f i = (φ.f i).unop := by rfl

@[simp]
lemma unopChainMap_id (I : CochainComplex C ℕ) :
    unopChainMap (𝟙 (opChain I)) = 𝟙 I := by
  ext i
  simp

@[simp]
lemma unopChainMap_comp {I J K : CochainComplex C ℕ} (φ : opChain K ⟶ opChain J)
    (ψ : opChain J ⟶ opChain I) :
    unopChainMap (φ ≫ ψ) = unopChainMap ψ ≫ unopChainMap φ := by
  ext i
  simp

end

section

variable [Preadditive C]

/-- Dualizes a chain homotopy between `φ₁, φ₂ : opChain J ⟶ opChain I` to a cochain homotopy
between `unopChainMap φ₁` and `unopChainMap φ₂`. -/
@[expose] def unopHomotopy {I J : CochainComplex C ℕ} {φ₁ φ₂ : opChain J ⟶ opChain I}
    (h : Homotopy φ₁ φ₂) : Homotopy (unopChainMap φ₁) (unopChainMap φ₂) where
  hom a b := (h.hom b a).unop
  zero a b hab := Quiver.Hom.op_inj (by
    rw [Quiver.Hom.op_unop, op_zero]
    exact h.zero b a hab)
  comm k := by
    have hk := congrArg Quiver.Hom.unop (h.comm k)
    cases k with
    | zero =>
      have hd1 : dNext 0 h.hom = 0 :=
        dNext_eq_zero h.hom 0 (by simp)
      have hp1 : prevD 0 h.hom = h.hom 0 1 ≫ (opChain I).d 1 0 :=
        prevD_eq h.hom (by simp)
      have hd2 : dNext 0 (fun a b ↦ (h.hom b a).unop) = I.d 0 1 ≫ (h.hom 0 1).unop :=
        dNext_eq (fun a b ↦ (h.hom b a).unop) (by simp)
      have hp2 : prevD 0 (fun a b ↦ (h.hom b a).unop) = 0 :=
        prevD_eq_zero (fun a b ↦ (h.hom b a).unop) 0 (by simp)
      rw [hd1, hp1, zero_add] at hk
      rw [unopChainMap_f, unopChainMap_f, hd2, hp2, add_zero]
      simpa [unop_add, unop_comp] using hk
    | succ m =>
      have hd1 : dNext (m + 1) h.hom = (opChain J).d (m + 1) m ≫ h.hom m (m + 1) :=
        dNext_eq h.hom (by simp)
      have hp1 : prevD (m + 1) h.hom = h.hom (m + 1) (m + 2) ≫ (opChain I).d (m + 2) (m + 1) :=
        prevD_eq h.hom (by simp)
      have hd2 : dNext (m + 1) (fun a b ↦ (h.hom b a).unop) =
          I.d (m + 1) (m + 2) ≫ (h.hom (m + 1) (m + 2)).unop :=
        dNext_eq (fun a b ↦ (h.hom b a).unop) (by simp)
      have hp2 : prevD (m + 1) (fun a b ↦ (h.hom b a).unop) =
          (h.hom m (m + 1)).unop ≫ J.d m (m + 1) :=
        prevD_eq (fun a b ↦ (h.hom b a).unop) (by simp)
      rw [hd1, hp1] at hk
      rw [unopChainMap_f, unopChainMap_f, hd2, hp2, add_comm (I.d _ _ ≫ _) (_ ≫ J.d _ _)]
      simpa [unop_add, unop_comp, add_assoc] using hk

/-- Dualizes a chain homotopy equivalence `opChain I ≃ opChain J` in `ChainComplex Cᵒᵖ ℕ` to a
cochain homotopy equivalence `I ≃ J` in `CochainComplex C ℕ`. -/
@[expose] def unopHomotopyEquiv {I J : CochainComplex C ℕ}
    (e : HomotopyEquiv (opChain I) (opChain J)) : HomotopyEquiv I J where
  hom := unopChainMap e.inv
  inv := unopChainMap e.hom
  homotopyHomInvId := by
    rw [← unopChainMap_comp, ← unopChainMap_id]
    exact unopHomotopy e.homotopyHomInvId
  homotopyInvHomId := by
    rw [← unopChainMap_comp, ← unopChainMap_id]
    exact unopHomotopy e.homotopyInvHomId

@[simp]
lemma unopHomotopyEquiv_hom {I J : CochainComplex C ℕ}
    (e : HomotopyEquiv (opChain I) (opChain J)) :
    (unopHomotopyEquiv e).hom = unopChainMap e.inv := by rfl

@[simp]
lemma unopHomotopyEquiv_inv {I J : CochainComplex C ℕ}
    (e : HomotopyEquiv (opChain I) (opChain J)) :
    (unopHomotopyEquiv e).inv = unopChainMap e.hom := by rfl

end

/-- Opposite-category exactness of `opChain I` at degree `k ≥ 1`. -/
lemma exactAt_opChain_of_exactAt [HasZeroMorphisms C] (I : CochainComplex C ℕ) (k : ℕ)
    (h1 : 1 ≤ k) (hI : I.ExactAt k) : (opChain I).ExactAt k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1
  have hsc : (I.sc' m (m + 1) (m + 2)).Exact :=
    (I.exactAt_iff' m (m + 1) (m + 2) (by simp) (by simp)).mp hI
  have hop : (I.sc' m (m + 1) (m + 2)).op.Exact := hsc.op
  have hiso : (I.sc' m (m + 1) (m + 2)).op ≅ (opChain I).sc' (m + 2) (m + 1) m :=
    Iso.refl _
  exact ((opChain I).exactAt_iff' (m + 2) (m + 1) m (by simp) (by simp)).mpr
    (ShortComplex.exact_of_iso hiso hop)

end OpChainDuality

section OppositeStabilization

variable {C : Type*} [Category* C]

section Objects

variable [HasZeroMorphisms C] [HasBinaryBiproducts C]

/-- Canonical isomorphism identifying `op (stabilizeAltObj P Q i)` in `Cᵒᵖ` with the alternating
stabilizing object `stabilizeAltObj (fun k ↦ op (P k)) (fun k ↦ op (Q k)) i`. -/
@[expose] def stabilizeAltObjOpIso (P Q : ℕ → C) :
    ∀ i : ℕ, op (stabilizeAltObj P Q i) ≅ stabilizeAltObj (fun k ↦ op (P k)) (fun k ↦ op (Q k)) i
  | 0 => Iso.refl _
  | i + 1 =>
    biprod.opIso (stabilizeAltObj Q P i) (P (i + 1)) ≪≫
      biprod.mapIso (stabilizeAltObjOpIso Q P i) (Iso.refl _)

/-- Degree-`0` identity for `stabilizeAltObjOpIso`. -/
lemma stabilizeAltObjOpIso_zero (P Q : ℕ → C) :
    stabilizeAltObjOpIso P Q 0 = Iso.refl (op (P 0)) := by rfl

end Objects

section IsoInvariance

variable [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Changing the top-stabilizing object of `stabilizeTopChain P n -` along an isomorphism
`e : S₁ ≅ S₂` induces a chain isomorphism `stabilizeTopChain P n S₁ ≅ stabilizeTopChain P n S₂`. -/
def stabilizeTopChainIsoOfIso (P : ChainComplex C ℕ) (n : ℕ) {S₁ S₂ : C} (e : S₁ ≅ S₂) :
    stabilizeTopChain P n S₁ ≅ stabilizeTopChain P n S₂ := by
  refine HomologicalComplex.Hom.isoOfComponents (fun k ↦
    if hk : k < n then
      stabilizeTopChainXIsoLt P n S₁ hk ≪≫ (stabilizeTopChainXIsoLt P n S₂ hk).symm
    else if hkn : k = n then
      (stabilizeTopChain P n S₁).XIsoOfEq hkn ≪≫ stabilizeTopChainXIsoEq P n S₁ ≪≫
        biprod.mapIso (Iso.refl (P.X n)) e ≪≫ (stabilizeTopChainXIsoEq P n S₂).symm ≪≫
        ((stabilizeTopChain P n S₂).XIsoOfEq hkn).symm
    else
      IsZero.iso (isZero_stabilizeTopChain_X_gt P n S₁ (by omega))
        (isZero_stabilizeTopChain_X_gt P n S₂ (by omega))) ?_
  intro i j hij
  rw [ComplexShape.down_Rel] at hij
  subst hij
  by_cases hj1 : j + 1 < n
  · rw [dite_eq_left hj1, dite_eq_left (Nat.lt_trans (Nat.lt_succ_self j) hj1),
      stabilizeTopChain_d_lt P n S₁ hj1, stabilizeTopChain_d_lt P n S₂ hj1]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  · by_cases hj2 : j + 1 = n
    · obtain ⟨m, hm⟩ : ∃ m, j = m ∧ m + 1 = n := ⟨j, rfl, hj2⟩
      rcases hm with ⟨rfl, rfl⟩
      rw [dite_eq_right (Nat.lt_irrefl (j + 1)), dite_eq_left rfl,
        dite_eq_left (Nat.lt_succ_self j), stabilizeTopChain_d_top P j S₁,
        stabilizeTopChain_d_top P j S₂]
      simp only [HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
        Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom, Category.id_comp, Category.comp_id,
        Category.assoc, Iso.inv_hom_id_assoc, biprod.map_fst_assoc]
    · have hjn : n ≤ j := by omega
      rw [stabilizeTopChain_d_eq_zero_of_le P S₁ hjn, zero_comp]
      rw [dite_eq_right (by omega), dite_eq_right (by omega),
        stabilizeTopChain_d_eq_zero_of_le P S₂ hjn, comp_zero]

@[simp]
lemma stabilizeTopChainIsoOfIso_hom_f_lt (P : ChainComplex C ℕ) {n k : ℕ} {S₁ S₂ : C}
    (e : S₁ ≅ S₂) (hk : k < n) :
    (stabilizeTopChainIsoOfIso P n e).hom.f k =
      (stabilizeTopChainXIsoLt P n S₁ hk).hom ≫ (stabilizeTopChainXIsoLt P n S₂ hk).inv := by
  simp only [stabilizeTopChainIsoOfIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    dite_eq_left hk, Iso.trans_hom, Iso.symm_hom]

@[simp]
lemma stabilizeTopChainIsoOfIso_inv_f_lt (P : ChainComplex C ℕ) {n k : ℕ} {S₁ S₂ : C}
    (e : S₁ ≅ S₂) (hk : k < n) :
    (stabilizeTopChainIsoOfIso P n e).inv.f k =
      (stabilizeTopChainXIsoLt P n S₂ hk).hom ≫ (stabilizeTopChainXIsoLt P n S₁ hk).inv := by
  simp only [stabilizeTopChainIsoOfIso, HomologicalComplex.Hom.isoOfComponents_inv_f,
    dite_eq_left hk, Iso.trans_inv, Iso.symm_inv]

@[reassoc (attr := simp)]
lemma stabilizeTopChainIsoOfIso_hom_f_eq_comp_fst (P : ChainComplex C ℕ) (n : ℕ) {S₁ S₂ : C}
    (e : S₁ ≅ S₂) :
    (stabilizeTopChainIsoOfIso P n e).hom.f n ≫ (stabilizeTopChainXIsoEq P n S₂).hom ≫ biprod.fst =
      (stabilizeTopChainXIsoEq P n S₁).hom ≫ biprod.fst := by
  simp only [stabilizeTopChainIsoOfIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    dite_eq_right (Nat.lt_irrefl n), dite_eq_left rfl, HomologicalComplex.XIsoOfEq, eqToIso_refl,
    Iso.refl_hom, Iso.refl_inv, Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom, Category.id_comp,
    Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc, biprod.map_fst]

@[reassoc (attr := simp)]
lemma stabilizeTopChainIsoOfIso_inv_f_eq_comp_fst (P : ChainComplex C ℕ) (n : ℕ) {S₁ S₂ : C}
    (e : S₁ ≅ S₂) :
    (stabilizeTopChainIsoOfIso P n e).inv.f n ≫ (stabilizeTopChainXIsoEq P n S₁).hom ≫ biprod.fst =
      (stabilizeTopChainXIsoEq P n S₂).hom ≫ biprod.fst := by
  simp only [stabilizeTopChainIsoOfIso, HomologicalComplex.Hom.isoOfComponents_inv_f,
    dite_eq_right (Nat.lt_irrefl n), dite_eq_left rfl, HomologicalComplex.XIsoOfEq, eqToIso_refl,
    Iso.refl_hom, Iso.refl_inv, Iso.trans_inv, Iso.symm_inv, biprod.mapIso_inv, Category.id_comp,
    Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc, biprod.map_fst]

end IsoInvariance

end OppositeStabilization

section TopOpChainIso

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

omit [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] in
@[reassoc]
private lemma iso_hom_op_comp_inv_op {X Y : C} (e : X ≅ Y) :
    e.hom.op ≫ e.inv.op = 𝟙 (op Y) := by
  rw [← op_comp, Iso.inv_hom_id, op_id]

/-- Chain isomorphism `opChain (stabilizeTopCochain I n S) ≅
stabilizeTopChain (opChain I) n (op S)` relating the dual of a top-stabilized cochain
complex to the top-stabilized chain complex of the opposite complex. -/
def stabilizeTopCochainOpChainIso (I : CochainComplex C ℕ) (n : ℕ) (S : C) :
    opChain (stabilizeTopCochain I n S) ≅ stabilizeTopChain (opChain I) n (op S) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun k ↦
    if hk : k < n then
      (stabilizeTopCochainXIsoLt I n S hk).op.symm ≪≫
        (stabilizeTopChainXIsoLt (opChain I) n (op S) hk).symm
    else if hkn : k = n then
      ((stabilizeTopCochain I n S).XIsoOfEq hkn).op.symm ≪≫
        (stabilizeTopCochainXIsoEq I n S).op.symm ≪≫
        biprod.opIso (I.X n) S ≪≫
        (stabilizeTopChainXIsoEq (opChain I) n (op S)).symm ≪≫
        ((stabilizeTopChain (opChain I) n (op S)).XIsoOfEq hkn).symm
    else
      IsZero.iso (isZero_stabilizeTopCochain_X_gt I n S (by omega)).op
        (isZero_stabilizeTopChain_X_gt (opChain I) n (op S) (by omega))) ?_
  intro i j hij
  rw [ComplexShape.down_Rel] at hij
  subst hij
  by_cases hj1 : j + 1 < n
  · rw [dite_eq_left hj1, dite_eq_left (Nat.lt_trans (Nat.lt_succ_self j) hj1),
      opChain_d, stabilizeTopCochain_d_lt I n S hj1,
      stabilizeTopChain_d_lt (opChain I) n (op S) hj1]
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.op_inv, op_comp, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [iso_hom_op_comp_inv_op_assoc]
  · by_cases hj2 : j + 1 = n
    · obtain ⟨m, hm⟩ : ∃ m, j = m ∧ m + 1 = n := ⟨j, rfl, hj2⟩
      rcases hm with ⟨rfl, rfl⟩
      rw [dite_eq_right (Nat.lt_irrefl (j + 1)), dite_eq_left rfl,
        dite_eq_left (Nat.lt_succ_self j), opChain_d, stabilizeTopCochain_d_top I j S,
        stabilizeTopChain_d_top (opChain I) j (op S)]
      simp only [HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_inv, Iso.trans_hom,
        Iso.symm_hom, Iso.op_inv, op_id, op_comp, Category.id_comp, Category.comp_id,
        Category.assoc, Iso.inv_hom_id_assoc, biprod.opIso_hom_fst_assoc]
      rw [iso_hom_op_comp_inv_op_assoc]
    · have hjn : n ≤ j := by omega
      rw [opChain_d, stabilizeTopCochain_d_eq_zero_of_le I S hjn, op_zero, zero_comp]
      rw [dite_eq_right (by omega), dite_eq_right (by omega),
        stabilizeTopChain_d_eq_zero_of_le (opChain I) (op S) hjn, comp_zero]

@[simp]
lemma stabilizeTopCochainOpChainIso_hom_f_lt (I : CochainComplex C ℕ) {n k : ℕ} (S : C)
    (hk : k < n) :
    (stabilizeTopCochainOpChainIso I n S).hom.f k =
      (stabilizeTopCochainXIsoLt I n S hk).inv.op ≫
        (stabilizeTopChainXIsoLt (opChain I) n (op S) hk).inv := by
  simp only [stabilizeTopCochainOpChainIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    dite_eq_left hk, Iso.trans_hom, Iso.symm_hom, Iso.op_inv]

@[simp]
lemma stabilizeTopCochainOpChainIso_inv_f_lt (I : CochainComplex C ℕ) {n k : ℕ} (S : C)
    (hk : k < n) :
    (stabilizeTopCochainOpChainIso I n S).inv.f k =
      (stabilizeTopChainXIsoLt (opChain I) n (op S) hk).hom ≫
        (stabilizeTopCochainXIsoLt I n S hk).hom.op := by
  simp only [stabilizeTopCochainOpChainIso, HomologicalComplex.Hom.isoOfComponents_inv_f,
    dite_eq_left hk, Iso.trans_inv, Iso.symm_inv, Iso.op_hom]

@[reassoc (attr := simp)]
lemma stabilizeTopCochainOpChainIso_hom_f_eq_comp_fst (I : CochainComplex C ℕ) (n : ℕ) (S : C) :
    (stabilizeTopCochainOpChainIso I n S).hom.f n ≫
        (stabilizeTopChainXIsoEq (opChain I) n (op S)).hom ≫ biprod.fst =
      (stabilizeTopCochainXIsoEq I n S).inv.op ≫ biprod.inl.op := by
  simp only [stabilizeTopCochainOpChainIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    dite_eq_right (Nat.lt_irrefl n), dite_eq_left rfl, HomologicalComplex.XIsoOfEq, eqToIso_refl,
    Iso.refl_inv, Iso.trans_hom, Iso.symm_hom, Iso.op_inv, op_id, Category.id_comp,
    Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc, biprod.opIso_hom_fst]

@[reassoc (attr := simp)]
lemma stabilizeTopCochainOpChainIso_inv_f_eq_comp_inl_op (I : CochainComplex C ℕ) (n : ℕ) (S : C) :
    (stabilizeTopCochainOpChainIso I n S).inv.f n ≫
        (stabilizeTopCochainXIsoEq I n S).inv.op ≫ biprod.inl.op =
      (stabilizeTopChainXIsoEq (opChain I) n (op S)).hom ≫ biprod.fst := by
  simp only [stabilizeTopCochainOpChainIso, HomologicalComplex.Hom.isoOfComponents_inv_f,
    dite_eq_right (Nat.lt_irrefl n), dite_eq_left rfl, HomologicalComplex.XIsoOfEq, eqToIso_refl,
    Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, Iso.op_hom, op_id, Category.id_comp,
    Category.comp_id, Category.assoc]
  rw [iso_hom_op_comp_inv_op_assoc, biprod.opIso_inv_inl_op]

end TopOpChainIso

section InjectiveStabilization

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

private def stabilizeTopOpFullBridge (I J : CochainComplex C ℕ) (n : ℕ) :
    opChain (stabilizeTopCochain I n (stabilizeAltObj J.X I.X n)) ≅
      stabilizeTopChain (opChain I) n
        (stabilizeAltObj (opChain J).X (opChain I).X n) :=
  stabilizeTopCochainOpChainIso I n (stabilizeAltObj J.X I.X n) ≪≫
    stabilizeTopChainIsoOfIso (opChain I) n (stabilizeAltObjOpIso J.X I.X n)

private def opProjectiveEquiv (I J : CochainComplex C ℕ) (n : ℕ) {M : C}
    (η : M ⟶ I.X 0) (η' : M ⟶ J.X 0) (hη : Mono η) (hη' : Mono η')
    (wI : 0 < n → η ≫ I.d 0 1 = 0) (wJ : 0 < n → η' ≫ J.d 0 1 = 0)
    (hI₀ : ∀ hn : 0 < n, (ShortComplex.mk η (I.d 0 1) (wI hn)).Exact)
    (hJ₀ : ∀ hn : 0 < n, (ShortComplex.mk η' (J.d 0 1) (wJ hn)).Exact)
    (hI : ∀ k, 1 ≤ k → k < n → I.ExactAt k)
    (hJ : ∀ k, 1 ≤ k → k < n → J.ExactAt k)
    (hIinj : ∀ i ≤ n, Injective (I.X i)) (hJinj : ∀ i ≤ n, Injective (J.X i)) :
    HomotopyEquiv
      (stabilizeTopChain (opChain I) n
        (stabilizeAltObj (opChain J).X (opChain I).X n))
      (stabilizeTopChain (opChain J) n
        (stabilizeAltObj (opChain I).X (opChain J).X n)) :=
  let hεI : Epi (η.op : (opChain I).X 0 ⟶ op M) := inferInstance
  let hεJ : Epi (η'.op : (opChain J).X 0 ⟶ op M) := inferInstance
  let wIop : 0 < n → (opChain I).d 1 0 ≫ η.op = 0 := fun hn ↦ by
    rw [opChain_d, ← op_comp, wI hn, op_zero]
  let wJop : 0 < n → (opChain J).d 1 0 ≫ η'.op = 0 := fun hn ↦ by
    rw [opChain_d, ← op_comp, wJ hn, op_zero]
  let hIop₀ : ∀ hn : 0 < n,
      (ShortComplex.mk ((opChain I).d 1 0) η.op (wIop hn)).Exact := fun hn ↦
    (hI₀ hn).op
  let hJop₀ : ∀ hn : 0 < n,
      (ShortComplex.mk ((opChain J).d 1 0) η'.op (wJop hn)).Exact := fun hn ↦
    (hJ₀ hn).op
  let hIop : ∀ k, 1 ≤ k → k < n → (opChain I).ExactAt k := fun k hk1 hkn ↦
    exactAt_opChain_of_exactAt I k hk1 (hI k hk1 hkn)
  let hJop : ∀ k, 1 ≤ k → k < n → (opChain J).ExactAt k := fun k hk1 hkn ↦
    exactAt_opChain_of_exactAt J k hk1 (hJ k hk1 hkn)
  let hIopProj : ∀ i ≤ n, Projective ((opChain I).X i) := fun i hi ↦ by
    have _ : Injective (I.X i) := hIinj i hi
    infer_instance
  let hJopProj : ∀ i ≤ n, Projective ((opChain J).X i) := fun i hi ↦ by
    have _ : Injective (J.X i) := hJinj i hi
    infer_instance
  stabilizeTopHomotopyEquivOfProjective (opChain I) (opChain J) n η.op η'.op
    hεI hεJ wIop wJop hIop₀ hJop₀ hIop hJop hIopProj hJopProj

private def stabilizeTopOpHomotopyEquivAux (I J : CochainComplex C ℕ) (n : ℕ) {M : C}
    (η : M ⟶ I.X 0) (η' : M ⟶ J.X 0) (hη : Mono η) (hη' : Mono η')
    (wI : 0 < n → η ≫ I.d 0 1 = 0) (wJ : 0 < n → η' ≫ J.d 0 1 = 0)
    (hI₀ : ∀ hn : 0 < n, (ShortComplex.mk η (I.d 0 1) (wI hn)).Exact)
    (hJ₀ : ∀ hn : 0 < n, (ShortComplex.mk η' (J.d 0 1) (wJ hn)).Exact)
    (hI : ∀ k, 1 ≤ k → k < n → I.ExactAt k)
    (hJ : ∀ k, 1 ≤ k → k < n → J.ExactAt k)
    (hIinj : ∀ i ≤ n, Injective (I.X i)) (hJinj : ∀ i ≤ n, Injective (J.X i)) :
    HomotopyEquiv (opChain (stabilizeTopCochain I n (stabilizeAltObj J.X I.X n)))
      (opChain (stabilizeTopCochain J n (stabilizeAltObj I.X J.X n))) :=
  let eOp := opProjectiveEquiv I J n η η' hη hη' wI wJ hI₀ hJ₀ hI hJ hIinj hJinj
  (HomotopyEquiv.ofIso (stabilizeTopOpFullBridge I J n)).trans
    (eOp.trans (HomotopyEquiv.ofIso (stabilizeTopOpFullBridge J I n)).symm)

@[reassoc]
private lemma opProjectiveEquiv_hom_f_zero_comp_of_pos
    (I J : CochainComplex C ℕ) {n : ℕ} (hn : 0 < n) {M : C}
    (η : M ⟶ I.X 0) (η' : M ⟶ J.X 0) (hη : Mono η) (hη' : Mono η')
    (wI : 0 < n → η ≫ I.d 0 1 = 0) (wJ : 0 < n → η' ≫ J.d 0 1 = 0)
    (hI₀ : ∀ hn' : 0 < n, (ShortComplex.mk η (I.d 0 1) (wI hn')).Exact)
    (hJ₀ : ∀ hn' : 0 < n, (ShortComplex.mk η' (J.d 0 1) (wJ hn')).Exact)
    (hI : ∀ k, 1 ≤ k → k < n → I.ExactAt k)
    (hJ : ∀ k, 1 ≤ k → k < n → J.ExactAt k)
    (hIinj : ∀ i ≤ n, Injective (I.X i)) (hJinj : ∀ i ≤ n, Injective (J.X i)) :
    (opProjectiveEquiv I J n η η' hη hη' wI wJ hI₀ hJ₀ hI hJ hIinj hJinj).hom.f 0 ≫
        (stabilizeTopChainXIsoLt (opChain J) n
          (stabilizeAltObj (opChain I).X (opChain J).X n) hn).hom ≫ η'.op =
      (stabilizeTopChainXIsoLt (opChain I) n
        (stabilizeAltObj (opChain J).X (opChain I).X n) hn).hom ≫ η.op :=
  stabilizeTopHomotopyEquivOfProjective_hom_f_zero_comp_of_pos
    (opChain I) (opChain J) hn η.op η'.op _ _ _ _ _ _ _ _ _ _

@[reassoc]
private lemma opProjectiveEquiv_inv_f_zero_comp_of_pos
    (I J : CochainComplex C ℕ) {n : ℕ} (hn : 0 < n) {M : C}
    (η : M ⟶ I.X 0) (η' : M ⟶ J.X 0) (hη : Mono η) (hη' : Mono η')
    (wI : 0 < n → η ≫ I.d 0 1 = 0) (wJ : 0 < n → η' ≫ J.d 0 1 = 0)
    (hI₀ : ∀ hn' : 0 < n, (ShortComplex.mk η (I.d 0 1) (wI hn')).Exact)
    (hJ₀ : ∀ hn' : 0 < n, (ShortComplex.mk η' (J.d 0 1) (wJ hn')).Exact)
    (hI : ∀ k, 1 ≤ k → k < n → I.ExactAt k)
    (hJ : ∀ k, 1 ≤ k → k < n → J.ExactAt k)
    (hIinj : ∀ i ≤ n, Injective (I.X i)) (hJinj : ∀ i ≤ n, Injective (J.X i)) :
    (opProjectiveEquiv I J n η η' hη hη' wI wJ hI₀ hJ₀ hI hJ hIinj hJinj).inv.f 0 ≫
        (stabilizeTopChainXIsoLt (opChain I) n
          (stabilizeAltObj (opChain J).X (opChain I).X n) hn).hom ≫ η.op =
      (stabilizeTopChainXIsoLt (opChain J) n
        (stabilizeAltObj (opChain I).X (opChain J).X n) hn).hom ≫ η'.op :=
  stabilizeTopHomotopyEquivOfProjective_inv_f_zero_comp_of_pos
    (opChain I) (opChain J) hn η.op η'.op _ _ _ _ _ _ _ _ _ _

@[reassoc]
private lemma opProjectiveEquiv_hom_f_zero_comp_zero
    (I J : CochainComplex C ℕ) {M : C}
    (η : M ⟶ I.X 0) (η' : M ⟶ J.X 0) (hη : Mono η) (hη' : Mono η')
    (wI : 0 < 0 → η ≫ I.d 0 1 = 0) (wJ : 0 < 0 → η' ≫ J.d 0 1 = 0)
    (hI₀ : ∀ hn' : 0 < 0, (ShortComplex.mk η (I.d 0 1) (wI hn')).Exact)
    (hJ₀ : ∀ hn' : 0 < 0, (ShortComplex.mk η' (J.d 0 1) (wJ hn')).Exact)
    (hI : ∀ k, 1 ≤ k → k < 0 → I.ExactAt k)
    (hJ : ∀ k, 1 ≤ k → k < 0 → J.ExactAt k)
    (hIinj : ∀ i ≤ 0, Injective (I.X i)) (hJinj : ∀ i ≤ 0, Injective (J.X i)) :
    (opProjectiveEquiv I J 0 η η' hη hη' wI wJ hI₀ hJ₀ hI hJ hIinj hJinj).hom.f 0 ≫
        (stabilizeTopChainXIsoEq (opChain J) 0
          (stabilizeAltObj (opChain I).X (opChain J).X 0)).hom ≫ biprod.fst ≫ η'.op =
      (stabilizeTopChainXIsoEq (opChain I) 0
        (stabilizeAltObj (opChain J).X (opChain I).X 0)).hom ≫ biprod.fst ≫ η.op :=
  stabilizeTopHomotopyEquivOfProjective_hom_f_zero_comp_zero
    (opChain I) (opChain J) η.op η'.op _ _ _ _ _ _ _ _ _ _

@[reassoc]
private lemma opProjectiveEquiv_inv_f_zero_comp_zero
    (I J : CochainComplex C ℕ) {M : C}
    (η : M ⟶ I.X 0) (η' : M ⟶ J.X 0) (hη : Mono η) (hη' : Mono η')
    (wI : 0 < 0 → η ≫ I.d 0 1 = 0) (wJ : 0 < 0 → η' ≫ J.d 0 1 = 0)
    (hI₀ : ∀ hn' : 0 < 0, (ShortComplex.mk η (I.d 0 1) (wI hn')).Exact)
    (hJ₀ : ∀ hn' : 0 < 0, (ShortComplex.mk η' (J.d 0 1) (wJ hn')).Exact)
    (hI : ∀ k, 1 ≤ k → k < 0 → I.ExactAt k)
    (hJ : ∀ k, 1 ≤ k → k < 0 → J.ExactAt k)
    (hIinj : ∀ i ≤ 0, Injective (I.X i)) (hJinj : ∀ i ≤ 0, Injective (J.X i)) :
    (opProjectiveEquiv I J 0 η η' hη hη' wI wJ hI₀ hJ₀ hI hJ hIinj hJinj).inv.f 0 ≫
        (stabilizeTopChainXIsoEq (opChain I) 0
          (stabilizeAltObj (opChain J).X (opChain I).X 0)).hom ≫ biprod.fst ≫ η.op =
      (stabilizeTopChainXIsoEq (opChain J) 0
        (stabilizeAltObj (opChain I).X (opChain J).X 0)).hom ≫ biprod.fst ≫ η'.op :=
  stabilizeTopHomotopyEquivOfProjective_inv_f_zero_comp_zero
    (opChain I) (opChain J) η.op η'.op _ _ _ _ _ _ _ _ _ _

/-- Categorical injective stabilization theorem: given two length-`n` truncated injective
resolutions `(I, η)` and `(J, η')` of `M`, their top-stabilized truncated cochain complexes
`stabilizeTopCochain I n (S'ₙ)` and `stabilizeTopCochain J n (T'ₙ)` are cochain homotopy
equivalent. -/
def stabilizeTopHomotopyEquivOfInjective (I J : CochainComplex C ℕ) (n : ℕ) {M : C}
    (η : M ⟶ I.X 0) (η' : M ⟶ J.X 0) (hη : Mono η) (hη' : Mono η')
    (wI : 0 < n → η ≫ I.d 0 1 = 0) (wJ : 0 < n → η' ≫ J.d 0 1 = 0)
    (hI₀ : ∀ hn : 0 < n, (ShortComplex.mk η (I.d 0 1) (wI hn)).Exact)
    (hJ₀ : ∀ hn : 0 < n, (ShortComplex.mk η' (J.d 0 1) (wJ hn)).Exact)
    (hI : ∀ k, 1 ≤ k → k < n → I.ExactAt k)
    (hJ : ∀ k, 1 ≤ k → k < n → J.ExactAt k)
    (hIinj : ∀ i ≤ n, Injective (I.X i)) (hJinj : ∀ i ≤ n, Injective (J.X i)) :
    HomotopyEquiv (stabilizeTopCochain I n (stabilizeAltObj J.X I.X n))
      (stabilizeTopCochain J n (stabilizeAltObj I.X J.X n)) :=
  unopHomotopyEquiv
    (stabilizeTopOpHomotopyEquivAux I J n η η' hη hη' wI wJ hI₀ hJ₀ hI hJ hIinj hJinj)

/-- Forward degree-`0` coaugmentation compatibility for
`stabilizeTopHomotopyEquivOfInjective` when `0 < n`. -/
@[reassoc]
theorem stabilizeTopHomotopyEquivOfInjective_hom_f_zero_comp_of_pos
    (I J : CochainComplex C ℕ) {n : ℕ} (hn : 0 < n) {M : C}
    (η : M ⟶ I.X 0) (η' : M ⟶ J.X 0) (hη : Mono η) (hη' : Mono η')
    (wI : 0 < n → η ≫ I.d 0 1 = 0) (wJ : 0 < n → η' ≫ J.d 0 1 = 0)
    (hI₀ : ∀ hn' : 0 < n, (ShortComplex.mk η (I.d 0 1) (wI hn')).Exact)
    (hJ₀ : ∀ hn' : 0 < n, (ShortComplex.mk η' (J.d 0 1) (wJ hn')).Exact)
    (hI : ∀ k, 1 ≤ k → k < n → I.ExactAt k)
    (hJ : ∀ k, 1 ≤ k → k < n → J.ExactAt k)
    (hIinj : ∀ i ≤ n, Injective (I.X i)) (hJinj : ∀ i ≤ n, Injective (J.X i)) :
    η ≫ (stabilizeTopCochainXIsoLt I n (stabilizeAltObj J.X I.X n) hn).inv ≫
        (stabilizeTopHomotopyEquivOfInjective I J n η η' hη hη' wI wJ hI₀ hJ₀ hI hJ hIinj
          hJinj).hom.f 0 =
      η' ≫ (stabilizeTopCochainXIsoLt J n (stabilizeAltObj I.X J.X n) hn).inv := by
  apply Quiver.Hom.op_inj
  rw [op_comp, op_comp, op_comp, stabilizeTopHomotopyEquivOfInjective, unopHomotopyEquiv_hom,
    unopChainMap_f, Quiver.Hom.op_unop, stabilizeTopOpHomotopyEquivAux, HomotopyEquiv.trans_inv,
    HomotopyEquiv.trans_inv, HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  have hL : (HomotopyEquiv.ofIso (stabilizeTopOpFullBridge I J n)).inv =
      (stabilizeTopOpFullBridge I J n).inv := rfl
  have hR : (HomotopyEquiv.ofIso (stabilizeTopOpFullBridge J I n)).symm.inv =
      (stabilizeTopOpFullBridge J I n).hom := rfl
  rw [hL, hR, stabilizeTopOpFullBridge, stabilizeTopOpFullBridge, Iso.trans_inv, Iso.trans_hom,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  simp only [stabilizeTopChainIsoOfIso_inv_f_lt _ _ hn,
    stabilizeTopCochainOpChainIso_inv_f_lt _ _ hn, stabilizeTopChainIsoOfIso_hom_f_lt _ _ hn,
    stabilizeTopCochainOpChainIso_hom_f_lt _ _ hn, Category.assoc, Iso.inv_hom_id_assoc]
  rw [iso_hom_op_comp_inv_op_assoc, opProjectiveEquiv_inv_f_zero_comp_of_pos,
    Iso.inv_hom_id_assoc]

/-- Backward degree-`0` coaugmentation compatibility for
`stabilizeTopHomotopyEquivOfInjective` when `0 < n`. -/
@[reassoc]
theorem stabilizeTopHomotopyEquivOfInjective_inv_f_zero_comp_of_pos
    (I J : CochainComplex C ℕ) {n : ℕ} (hn : 0 < n) {M : C}
    (η : M ⟶ I.X 0) (η' : M ⟶ J.X 0) (hη : Mono η) (hη' : Mono η')
    (wI : 0 < n → η ≫ I.d 0 1 = 0) (wJ : 0 < n → η' ≫ J.d 0 1 = 0)
    (hI₀ : ∀ hn' : 0 < n, (ShortComplex.mk η (I.d 0 1) (wI hn')).Exact)
    (hJ₀ : ∀ hn' : 0 < n, (ShortComplex.mk η' (J.d 0 1) (wJ hn')).Exact)
    (hI : ∀ k, 1 ≤ k → k < n → I.ExactAt k)
    (hJ : ∀ k, 1 ≤ k → k < n → J.ExactAt k)
    (hIinj : ∀ i ≤ n, Injective (I.X i)) (hJinj : ∀ i ≤ n, Injective (J.X i)) :
    η' ≫ (stabilizeTopCochainXIsoLt J n (stabilizeAltObj I.X J.X n) hn).inv ≫
        (stabilizeTopHomotopyEquivOfInjective I J n η η' hη hη' wI wJ hI₀ hJ₀ hI hJ hIinj
          hJinj).inv.f 0 =
      η ≫ (stabilizeTopCochainXIsoLt I n (stabilizeAltObj J.X I.X n) hn).inv := by
  apply Quiver.Hom.op_inj
  rw [op_comp, op_comp, op_comp, stabilizeTopHomotopyEquivOfInjective, unopHomotopyEquiv_inv,
    unopChainMap_f, Quiver.Hom.op_unop, stabilizeTopOpHomotopyEquivAux, HomotopyEquiv.trans_hom,
    HomotopyEquiv.trans_hom, HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  have hL : (HomotopyEquiv.ofIso (stabilizeTopOpFullBridge I J n)).hom =
      (stabilizeTopOpFullBridge I J n).hom := rfl
  have hR : (HomotopyEquiv.ofIso (stabilizeTopOpFullBridge J I n)).symm.hom =
      (stabilizeTopOpFullBridge J I n).inv := rfl
  rw [hL, hR, stabilizeTopOpFullBridge, stabilizeTopOpFullBridge, Iso.trans_hom, Iso.trans_inv,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  simp only [stabilizeTopChainIsoOfIso_inv_f_lt _ _ hn,
    stabilizeTopCochainOpChainIso_inv_f_lt _ _ hn, stabilizeTopChainIsoOfIso_hom_f_lt _ _ hn,
    stabilizeTopCochainOpChainIso_hom_f_lt _ _ hn, Category.assoc, Iso.inv_hom_id_assoc]
  rw [iso_hom_op_comp_inv_op_assoc, opProjectiveEquiv_hom_f_zero_comp_of_pos,
    Iso.inv_hom_id_assoc]

/-- Forward degree-`0` coaugmentation compatibility for
`stabilizeTopHomotopyEquivOfInjective` at truncation length `n = 0`. -/
@[reassoc]
theorem stabilizeTopHomotopyEquivOfInjective_hom_f_zero_comp_zero
    (I J : CochainComplex C ℕ) {M : C}
    (η : M ⟶ I.X 0) (η' : M ⟶ J.X 0) (hη : Mono η) (hη' : Mono η')
    (wI : 0 < 0 → η ≫ I.d 0 1 = 0) (wJ : 0 < 0 → η' ≫ J.d 0 1 = 0)
    (hI₀ : ∀ hn' : 0 < 0, (ShortComplex.mk η (I.d 0 1) (wI hn')).Exact)
    (hJ₀ : ∀ hn' : 0 < 0, (ShortComplex.mk η' (J.d 0 1) (wJ hn')).Exact)
    (hI : ∀ k, 1 ≤ k → k < 0 → I.ExactAt k)
    (hJ : ∀ k, 1 ≤ k → k < 0 → J.ExactAt k)
    (hIinj : ∀ i ≤ 0, Injective (I.X i)) (hJinj : ∀ i ≤ 0, Injective (J.X i)) :
    η ≫ biprod.inl ≫
        (stabilizeTopCochainXIsoEq I 0 (stabilizeAltObj J.X I.X 0)).inv ≫
        (stabilizeTopHomotopyEquivOfInjective I J 0 η η' hη hη' wI wJ hI₀ hJ₀ hI hJ hIinj
          hJinj).hom.f 0 =
      η' ≫ biprod.inl ≫
        (stabilizeTopCochainXIsoEq J 0 (stabilizeAltObj I.X J.X 0)).inv := by
  apply Quiver.Hom.op_inj
  rw [op_comp, op_comp, op_comp, op_comp, op_comp, stabilizeTopHomotopyEquivOfInjective,
    unopHomotopyEquiv_hom, unopChainMap_f, Quiver.Hom.op_unop, stabilizeTopOpHomotopyEquivAux,
    HomotopyEquiv.trans_inv, HomotopyEquiv.trans_inv, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f]
  have hL : (HomotopyEquiv.ofIso (stabilizeTopOpFullBridge I J 0)).inv =
      (stabilizeTopOpFullBridge I J 0).inv := rfl
  have hR : (HomotopyEquiv.ofIso (stabilizeTopOpFullBridge J I 0)).symm.inv =
      (stabilizeTopOpFullBridge J I 0).hom := rfl
  rw [hL, hR, stabilizeTopOpFullBridge, stabilizeTopOpFullBridge, Iso.trans_inv, Iso.trans_hom,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  simp only [Category.assoc]
  rw [stabilizeTopCochainOpChainIso_inv_f_eq_comp_inl_op_assoc,
    stabilizeTopChainIsoOfIso_inv_f_eq_comp_fst_assoc,
    opProjectiveEquiv_inv_f_zero_comp_zero,
    stabilizeTopChainIsoOfIso_hom_f_eq_comp_fst_assoc,
    stabilizeTopCochainOpChainIso_hom_f_eq_comp_fst_assoc]

/-- Backward degree-`0` coaugmentation compatibility for
`stabilizeTopHomotopyEquivOfInjective` at truncation length `n = 0`. -/
@[reassoc]
theorem stabilizeTopHomotopyEquivOfInjective_inv_f_zero_comp_zero
    (I J : CochainComplex C ℕ) {M : C}
    (η : M ⟶ I.X 0) (η' : M ⟶ J.X 0) (hη : Mono η) (hη' : Mono η')
    (wI : 0 < 0 → η ≫ I.d 0 1 = 0) (wJ : 0 < 0 → η' ≫ J.d 0 1 = 0)
    (hI₀ : ∀ hn' : 0 < 0, (ShortComplex.mk η (I.d 0 1) (wI hn')).Exact)
    (hJ₀ : ∀ hn' : 0 < 0, (ShortComplex.mk η' (J.d 0 1) (wJ hn')).Exact)
    (hI : ∀ k, 1 ≤ k → k < 0 → I.ExactAt k)
    (hJ : ∀ k, 1 ≤ k → k < 0 → J.ExactAt k)
    (hIinj : ∀ i ≤ 0, Injective (I.X i)) (hJinj : ∀ i ≤ 0, Injective (J.X i)) :
    η' ≫ biprod.inl ≫
        (stabilizeTopCochainXIsoEq J 0 (stabilizeAltObj I.X J.X 0)).inv ≫
        (stabilizeTopHomotopyEquivOfInjective I J 0 η η' hη hη' wI wJ hI₀ hJ₀ hI hJ hIinj
          hJinj).inv.f 0 =
      η ≫ biprod.inl ≫
        (stabilizeTopCochainXIsoEq I 0 (stabilizeAltObj J.X I.X 0)).inv := by
  apply Quiver.Hom.op_inj
  rw [op_comp, op_comp, op_comp, op_comp, op_comp, stabilizeTopHomotopyEquivOfInjective,
    unopHomotopyEquiv_inv, unopChainMap_f, Quiver.Hom.op_unop, stabilizeTopOpHomotopyEquivAux,
    HomotopyEquiv.trans_hom, HomotopyEquiv.trans_hom, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f]
  have hL : (HomotopyEquiv.ofIso (stabilizeTopOpFullBridge I J 0)).hom =
      (stabilizeTopOpFullBridge I J 0).hom := rfl
  have hR : (HomotopyEquiv.ofIso (stabilizeTopOpFullBridge J I 0)).symm.hom =
      (stabilizeTopOpFullBridge J I 0).inv := rfl
  rw [hL, hR, stabilizeTopOpFullBridge, stabilizeTopOpFullBridge, Iso.trans_hom, Iso.trans_inv,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  simp only [Category.assoc]
  rw [stabilizeTopCochainOpChainIso_inv_f_eq_comp_inl_op_assoc,
    stabilizeTopChainIsoOfIso_inv_f_eq_comp_fst_assoc,
    opProjectiveEquiv_hom_f_zero_comp_zero,
    stabilizeTopChainIsoOfIso_hom_f_eq_comp_fst_assoc,
    stabilizeTopCochainOpChainIso_hom_f_eq_comp_fst_assoc]

end InjectiveStabilization

end Papers.arxiv_2308_11871
