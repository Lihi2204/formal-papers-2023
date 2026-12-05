module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Bell, Daniel Smertnig, Hellis Tamm,
   "Duality of Lattices Associated to Left and Right Quotients", arXiv:2306.02491,
   https://arxiv.org/abs/2306.02491, DOI: https://doi.org/10.4204/EPTCS.386.5. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.OrderDual
public import Papers.arxiv_2306_02491.AutomataAndAtoms

import Mathlib.Order.Hom.Lattice

/-!
# Duality Isomorphisms for Quotient Union and Intersection Lattices

This module formalizes Sections 5 and 6 and proves Theorem 1 (`thm:main`) of Bell, Smertnig, and
Tamm, *Duality of Lattices Associated to Left and Right Quotients* (`arXiv:2306.02491`).

## Main definitions

* `psi`, `psi'`: the anti-isomorphism maps between `LeftUnionLattice L` and `RightUnionLattice L`
  (Equations `eq:Psi`, `eq:Psi'`).
* `phi`, `phi'`: the anti-isomorphism maps between `LeftInterLattice L` and `RightInterLattice L`
  (Equations `eq:Phi`, `eq:Phi'`).
* `unionLatticeDualIso`: the explicit lattice isomorphism
  `LeftUnionLattice L ≃o (RightUnionLattice L)ᵒᵈ` (Theorem 1(a)).
* `interLatticeDualIso`: the explicit lattice isomorphism
  `LeftInterLattice L ≃o (RightInterLattice L)ᵒᵈ` (Theorem 1(b)).

## Main results

* `psi'_psi`, `psi_psi'` (Lemma 7, `lem:inverse`).
* `psi_le_psi_iff`, `psi_sup`, `psi_inf` (Lemma 8, `prop:inclusion`).
* `phi'_phi`, `phi_phi'` (Lemma 9, `lem:inverse2`).
* `phi_le_phi_iff`, `phi_inf`, `phi_sup` (Lemma 10, `prop:inclusion2`).
* `main_duality_theorem` (Theorem 1, `thm:main`).
-/

public section

namespace Papers.arxiv_2306_02491

universe u

variable {α : Type u}

/-! ### Section 5: The Isomorphism `Latt(L, ∪, L) ≅ Latt(L, ∪, R)*` -/

/-- The map `Ψ : Latt(L, ∪, L) → Latt(L, ∪, R)` defined by
`Ψ(X) = ⋃_{i : A_i ⊈ X} R_i` (Equation `eq:Psi`). -/
def psi (L : Language α) (X : LeftUnionLattice L) : RightUnionLattice L where
  carrier := ⨆ (R : RightQuotient L) (_ : ¬ leftAtomOf L R ≤ X.carrier), R.val
  exists_biSup := ⟨{ R | ¬ leftAtomOf L R ≤ X.carrier }, rfl⟩

/-- The underlying language of `psi L X`. -/
@[simp]
theorem psi_carrier (L : Language α) (X : LeftUnionLattice L) :
    (psi L X).carrier = ⨆ (R : RightQuotient L) (_ : ¬ leftAtomOf L R ≤ X.carrier), R.val := by
  rfl

/-- The inverse map `Ψ' : Latt(L, ∪, R) → Latt(L, ∪, L)` defined by
`Ψ'(Y) = ⋃_{i : B_i ⊈ Y} L_i` (Equation `eq:Psi'`). -/
def psi' (L : Language α) (Y : RightUnionLattice L) : LeftUnionLattice L where
  carrier := ⨆ (K : LeftQuotient L) (_ : ¬ rightAtomOf L K ≤ Y.carrier), K.val
  exists_biSup := ⟨{ K | ¬ rightAtomOf L K ≤ Y.carrier }, rfl⟩

/-- The underlying language of `psi' L Y`. -/
@[simp]
theorem psi'_carrier (L : Language α) (Y : RightUnionLattice L) :
    (psi' L Y).carrier = ⨆ (K : LeftQuotient L) (_ : ¬ rightAtomOf L K ≤ Y.carrier), K.val := by
  rfl

/-- Right-atom expansion of `Ψ(X)` (Equation `eq:PsiY`):
`Ψ(X) = ⋃_{j : L_j ⊈ X} B_j`. -/
theorem psi_carrier_eq_biSup_rightAtom (L : Language α) (X : LeftUnionLattice L) :
    (psi L X).carrier = ⨆ (K : LeftQuotient L) (_ : ¬ K.val ≤ X.carrier), rightAtomOf L K :=
  biSup_rightQuotient_of_not_le L X.carrier

/-- Left-atom expansion of `Ψ'(Y)`:
`Ψ'(Y) = ⋃_{j : R_j ⊈ Y} A_j`. -/
theorem psi'_carrier_eq_biSup_leftAtom (L : Language α) (Y : RightUnionLattice L) :
    (psi' L Y).carrier = ⨆ (R : RightQuotient L) (_ : ¬ R.val ≤ Y.carrier), leftAtomOf L R :=
  biSup_leftQuotient_of_not_le L Y.carrier

/-- A right atom `B_j` is contained in `Ψ(X)` iff `L_j ⊈ X`. -/
theorem rightAtomOf_le_psi_iff (L : Language α) (X : LeftUnionLattice L) (K : LeftQuotient L) :
    rightAtomOf L K ≤ (psi L X).carrier ↔ ¬ K.val ≤ X.carrier := by
  rw [psi_carrier_eq_biSup_rightAtom]
  constructor
  · intro hle
    rcases language_ne_bot_iff.mp (rightAtomOf_ne_bot L K) with ⟨u, hu⟩
    have hu' : u ∈ ⨆ (K' : LeftQuotient L) (_ : ¬ K'.val ≤ X.carrier), rightAtomOf L K' :=
      language_le_iff.mp hle u hu
    rw [mem_iSup_prop_language] at hu'
    rcases hu' with ⟨K', hK'nX, huK'⟩
    have h1 : L.leftQuotient u = K.val := mem_rightAtomOf.mp hu
    have h2 : L.leftQuotient u = K'.val := mem_rightAtomOf.mp huK'
    have hKK' : K = K' := Subtype.ext (h1.symm.trans h2)
    rwa [hKK']
  · intro hKnX
    exact le_iSup₂ (f := fun (K : LeftQuotient L) (_ : ¬ K.val ≤ X.carrier) ↦ rightAtomOf L K)
      K hKnX

/-- A left atom `A_i` is contained in `Ψ'(Y)` iff `R_i ⊈ Y`. -/
theorem leftAtomOf_le_psi'_iff (L : Language α) (Y : RightUnionLattice L) (R : RightQuotient L) :
    leftAtomOf L R ≤ (psi' L Y).carrier ↔ ¬ R.val ≤ Y.carrier := by
  rw [psi'_carrier_eq_biSup_leftAtom]
  constructor
  · intro hle
    rcases language_ne_bot_iff.mp (leftAtomOf_ne_bot L R) with ⟨w, hw⟩
    have hw' : w ∈ ⨆ (R' : RightQuotient L) (_ : ¬ R'.val ≤ Y.carrier), leftAtomOf L R' :=
      language_le_iff.mp hle w hw
    rw [mem_iSup_prop_language] at hw'
    rcases hw' with ⟨R', hR'nY, hwR'⟩
    have h1 : rightQuotient L w = R.val := mem_leftAtomOf.mp hw
    have h2 : rightQuotient L w = R'.val := mem_leftAtomOf.mp hwR'
    have hRR' : R = R' := Subtype.ext (h1.symm.trans h2)
    rwa [hRR']
  · intro hRnY
    exact le_iSup₂ (f := fun (R : RightQuotient L) (_ : ¬ R.val ≤ Y.carrier) ↦ leftAtomOf L R)
      R hRnY

/-- **Lemma 7 (first half)** (`lem:inverse`, `main.tex:826-828`): `Ψ'(Ψ(X)) = X`. -/
@[simp]
theorem psi'_psi (L : Language α) (X : LeftUnionLattice L) : psi' L (psi L X) = X := by
  ext1
  rw [psi'_carrier]
  have hiff : ∀ K : LeftQuotient L, ¬ rightAtomOf L K ≤ (psi L X).carrier ↔ K.val ≤ X.carrier := by
    intro K
    rw [rightAtomOf_le_psi_iff, not_not]
  calc
    (⨆ (K : LeftQuotient L) (_ : ¬ rightAtomOf L K ≤ (psi L X).carrier), K.val)
      = ⨆ (K : LeftQuotient L) (_ : K.val ≤ X.carrier), K.val := by
        ext w
        simp only [mem_iSup_prop_language, hiff]
    _ = X.carrier := X.eq_biSup_le.symm

/-- **Lemma 7 (second half)** (`lem:inverse`, `main.tex:826-828`): `Ψ(Ψ'(Y)) = Y`. -/
@[simp]
theorem psi_psi' (L : Language α) (Y : RightUnionLattice L) : psi L (psi' L Y) = Y := by
  ext1
  rw [psi_carrier]
  have hiff : ∀ R : RightQuotient L, ¬ leftAtomOf L R ≤ (psi' L Y).carrier ↔ R.val ≤ Y.carrier := by
    intro R
    rw [leftAtomOf_le_psi'_iff, not_not]
  calc
    (⨆ (R : RightQuotient L) (_ : ¬ leftAtomOf L R ≤ (psi' L Y).carrier), R.val)
      = ⨆ (R : RightQuotient L) (_ : R.val ≤ Y.carrier), R.val := by
        ext u
        simp only [mem_iSup_prop_language, hiff]
    _ = Y.carrier := Y.eq_biSup_le.symm

/-- `Ψ` is antitone. -/
theorem psi_antitone (L : Language α) : Antitone (psi L) := by
  intro U₁ U₂ hle
  rw [RightUnionLattice.le_iff, psi_carrier, psi_carrier]
  refine iSup₂_le fun R hRnU₂ ↦ ?_
  exact le_iSup₂_of_le R (fun hRU₁ ↦ hRnU₂ (hRU₁.trans hle)) le_rfl

/-- `Ψ'` is antitone. -/
theorem psi'_antitone (L : Language α) : Antitone (psi' L) := by
  intro V₁ V₂ hle
  rw [LeftUnionLattice.le_iff, psi'_carrier, psi'_carrier]
  refine iSup₂_le fun K hKnV₂ ↦ ?_
  exact le_iSup₂_of_le K (fun hKV₁ ↦ hKnV₂ (hKV₁.trans hle)) le_rfl

/-- **Lemma 8 (1)** (`prop:inclusion`, `main.tex:845`):
`U₁ ⊆ U₂ ↔ Ψ(U₂) ⊆ Ψ(U₁)` for `U₁, U₂ ∈ Latt(L, ∪, L)`. -/
theorem psi_le_psi_iff (L : Language α) (U₁ U₂ : LeftUnionLattice L) :
    U₁ ≤ U₂ ↔ psi L U₂ ≤ psi L U₁ := by
  constructor
  · exact fun h ↦ psi_antitone L h
  · intro h
    have h' := psi'_antitone L h
    rwa [psi'_psi, psi'_psi] at h'

/-- **Lemma 8 (2)** (`prop:inclusion`, `main.tex:846`):
`Ψ(U₁ ∪ U₂)` is the meet `Ψ(U₁) ⊓ Ψ(U₂)` (the largest union of right quotients contained in
`Ψ(U₁) ∩ Ψ(U₂)`). -/
theorem psi_sup (L : Language α) (U₁ U₂ : LeftUnionLattice L) :
    psi L (U₁ ⊔ U₂) = psi L U₁ ⊓ psi L U₂ := by
  apply le_antisymm
  · exact le_inf (psi_antitone L le_sup_left) (psi_antitone L le_sup_right)
  · have h1 : U₁ ≤ psi' L (psi L U₁ ⊓ psi L U₂) := by
      have := psi'_antitone L (inf_le_left (a := psi L U₁) (b := psi L U₂))
      rwa [psi'_psi] at this
    have h2 : U₂ ≤ psi' L (psi L U₁ ⊓ psi L U₂) := by
      have := psi'_antitone L (inf_le_right (a := psi L U₁) (b := psi L U₂))
      rwa [psi'_psi] at this
    have hsup : U₁ ⊔ U₂ ≤ psi' L (psi L U₁ ⊓ psi L U₂) := sup_le h1 h2
    have hpsi := psi_antitone L hsup
    rwa [psi_psi'] at hpsi

/-- **Lemma 8 (3)** (`prop:inclusion`, `main.tex:847`):
if `V = U₁ ⊓ U₂` is the largest union of left quotients contained in `U₁ ∩ U₂`, then
`Ψ(V) = Ψ(U₁) ∪ Ψ(U₂)`. -/
theorem psi_inf (L : Language α) (U₁ U₂ : LeftUnionLattice L) :
    psi L (U₁ ⊓ U₂) = psi L U₁ ⊔ psi L U₂ := by
  apply le_antisymm
  · have hle : (psi L (U₁ ⊓ U₂)).carrier ≤ (psi L U₁ ⊔ psi L U₂).carrier := by
      rw [psi_carrier_eq_biSup_rightAtom, RightUnionLattice.sup_carrier]
      refine iSup₂_le fun K hKnV ↦ ?_
      have hnotboth : ¬ (K.val ≤ U₁.carrier ∧ K.val ≤ U₂.carrier) := by
        rintro ⟨h1, h2⟩
        apply hKnV
        rw [LeftUnionLattice.inf_carrier]
        exact le_iSup₂_of_le K (le_inf h1 h2) le_rfl
      rw [not_and_or] at hnotboth
      rcases hnotboth with h1 | h2
      · exact ((rightAtomOf_le_psi_iff L U₁ K).mpr h1).trans le_sup_left
      · exact ((rightAtomOf_le_psi_iff L U₂ K).mpr h2).trans le_sup_right
    exact hle
  · exact sup_le (psi_antitone L inf_le_left) (psi_antitone L inf_le_right)

/-- **Theorem 1 (a)** (`thm:main`, `main.tex:324`):
explicit order/lattice isomorphism `Latt(L, ∪, L) ≃o Latt(L, ∪, R)ᵒᵈ` induced by `Ψ` and `Ψ'`. -/
def unionLatticeDualIso (L : Language α) : LeftUnionLattice L ≃o (RightUnionLattice L)ᵒᵈ where
  toFun X := OrderDual.toDual (psi L X)
  invFun Y := psi' L (OrderDual.ofDual Y)
  left_inv X := by
    simp only [OrderDual.ofDual_toDual, psi'_psi]
  right_inv Y := by
    simp only [psi_psi', OrderDual.toDual_ofDual]
  map_rel_iff' := by
    intro U₁ U₂
    change OrderDual.toDual (psi L U₁) ≤ OrderDual.toDual (psi L U₂) ↔ U₁ ≤ U₂
    rw [OrderDual.toDual_le_toDual]
    exact (psi_le_psi_iff L U₁ U₂).symm

/-- `unionLatticeDualIso` applies `OrderDual.toDual ∘ psi L`. -/
@[simp]
theorem unionLatticeDualIso_apply (L : Language α) (X : LeftUnionLattice L) :
    unionLatticeDualIso L X = OrderDual.toDual (psi L X) := by
  rfl

/-- `(unionLatticeDualIso L).symm` applies `psi' L ∘ OrderDual.ofDual`. -/
@[simp]
theorem unionLatticeDualIso_symm_apply (L : Language α) (Y : (RightUnionLattice L)ᵒᵈ) :
    (unionLatticeDualIso L).symm Y = psi' L (OrderDual.ofDual Y) := by
  rfl

/-- Explicit verification of the lattice-isomorphism axioms (`main.tex:319`) for
`unionLatticeDualIso`: strict order, join, and meet preservation. -/
theorem unionLatticeDualIso_lattice_axioms (L : Language α) (U₁ U₂ : LeftUnionLattice L) :
    (U₁ < U₂ ↔ unionLatticeDualIso L U₁ < unionLatticeDualIso L U₂) ∧
    unionLatticeDualIso L (U₁ ⊔ U₂) = unionLatticeDualIso L U₁ ⊔ unionLatticeDualIso L U₂ ∧
    unionLatticeDualIso L (U₁ ⊓ U₂) = unionLatticeDualIso L U₁ ⊓ unionLatticeDualIso L U₂ :=
  ⟨(unionLatticeDualIso L).lt_iff_lt.symm,
    (unionLatticeDualIso L).map_sup U₁ U₂,
    (unionLatticeDualIso L).map_inf U₁ U₂⟩

/-! ### Section 6: The Isomorphism `Latt(L, ∩, L) ≅ Latt(L, ∩, R)*` -/

/-- The map `Φ : Latt(L, ∩, L) → Latt(L, ∩, R)` defined by
`Φ(X) = ⋂_{j : A_j ⊆ X} R_j` (Equation `eq:Phi`). -/
def phi (L : Language α) (X : LeftInterLattice L) : RightInterLattice L where
  carrier := ⨅ (R : RightQuotient L) (_ : leftAtomOf L R ≤ X.carrier), R.val
  exists_biInf := ⟨{ R | leftAtomOf L R ≤ X.carrier }, rfl⟩

/-- The underlying language of `phi L X`. -/
@[simp]
theorem phi_carrier (L : Language α) (X : LeftInterLattice L) :
    (phi L X).carrier = ⨅ (R : RightQuotient L) (_ : leftAtomOf L R ≤ X.carrier), R.val := by
  rfl

/-- The inverse map `Φ' : Latt(L, ∩, R) → Latt(L, ∩, L)` defined by
`Φ'(Y) = ⋂_{j : B_j ⊆ Y} L_j` (Equation `eq:Phi'`). -/
def phi' (L : Language α) (Y : RightInterLattice L) : LeftInterLattice L where
  carrier := ⨅ (K : LeftQuotient L) (_ : rightAtomOf L K ≤ Y.carrier), K.val
  exists_biInf := ⟨{ K | rightAtomOf L K ≤ Y.carrier }, rfl⟩

/-- The underlying language of `phi' L Y`. -/
@[simp]
theorem phi'_carrier (L : Language α) (Y : RightInterLattice L) :
    (phi' L Y).carrier = ⨅ (K : LeftQuotient L) (_ : rightAtomOf L K ≤ Y.carrier), K.val := by
  rfl

/-- Right-atom expansion of `Φ(X)` via Lemma 6(2):
`Φ(X) = ⋃_{i : X ⊆ L_i} B_i`. -/
theorem phi_carrier_eq_biSup_rightAtom (L : Language α) (X : LeftInterLattice L) :
    (phi L X).carrier = ⨆ (K : LeftQuotient L) (_ : X.carrier ≤ K.val), rightAtomOf L K :=
  biInf_rightQuotient_of_le X.isUnionOfLeftAtoms

/-- Left-atom expansion of `Φ'(Y)` via Lemma 6(4):
`Φ'(Y) = ⋃_{i : Y ⊆ R_i} A_i`. -/
theorem phi'_carrier_eq_biSup_leftAtom (L : Language α) (Y : RightInterLattice L) :
    (phi' L Y).carrier = ⨆ (R : RightQuotient L) (_ : Y.carrier ≤ R.val), leftAtomOf L R :=
  biInf_leftQuotient_of_le Y.isUnionOfRightAtoms

/-- A right atom `B_i` is contained in `Φ(X)` iff `X ⊆ L_i`. -/
theorem rightAtomOf_le_phi_iff (L : Language α) (X : LeftInterLattice L) (K : LeftQuotient L) :
    rightAtomOf L K ≤ (phi L X).carrier ↔ X.carrier ≤ K.val := by
  rw [phi_carrier_eq_biSup_rightAtom]
  constructor
  · intro hle
    rcases language_ne_bot_iff.mp (rightAtomOf_ne_bot L K) with ⟨u, hu⟩
    have hu' : u ∈ ⨆ (K' : LeftQuotient L) (_ : X.carrier ≤ K'.val), rightAtomOf L K' :=
      language_le_iff.mp hle u hu
    rw [mem_iSup_prop_language] at hu'
    rcases hu' with ⟨K', hXK', huK'⟩
    have h1 : L.leftQuotient u = K.val := mem_rightAtomOf.mp hu
    have h2 : L.leftQuotient u = K'.val := mem_rightAtomOf.mp huK'
    have hKK' : K = K' := Subtype.ext (h1.symm.trans h2)
    rwa [hKK']
  · intro hXK
    exact le_iSup₂ (f := fun (K : LeftQuotient L) (_ : X.carrier ≤ K.val) ↦ rightAtomOf L K)
      K hXK

/-- A left atom `A_i` is contained in `Φ'(Y)` iff `Y ⊆ R_i`. -/
theorem leftAtomOf_le_phi'_iff (L : Language α) (Y : RightInterLattice L) (R : RightQuotient L) :
    leftAtomOf L R ≤ (phi' L Y).carrier ↔ Y.carrier ≤ R.val := by
  rw [phi'_carrier_eq_biSup_leftAtom]
  constructor
  · intro hle
    rcases language_ne_bot_iff.mp (leftAtomOf_ne_bot L R) with ⟨w, hw⟩
    have hw' : w ∈ ⨆ (R' : RightQuotient L) (_ : Y.carrier ≤ R'.val), leftAtomOf L R' :=
      language_le_iff.mp hle w hw
    rw [mem_iSup_prop_language] at hw'
    rcases hw' with ⟨R', hYR', hwR'⟩
    have h1 : rightQuotient L w = R.val := mem_leftAtomOf.mp hw
    have h2 : rightQuotient L w = R'.val := mem_leftAtomOf.mp hwR'
    have hRR' : R = R' := Subtype.ext (h1.symm.trans h2)
    rwa [hRR']
  · intro hYR
    exact le_iSup₂ (f := fun (R : RightQuotient L) (_ : Y.carrier ≤ R.val) ↦ leftAtomOf L R)
      R hYR

/-- **Lemma 9 (first half)** (`lem:inverse2`, `main.tex:904-906`): `Φ'(Φ(X)) = X`. -/
@[simp]
theorem phi'_phi (L : Language α) (X : LeftInterLattice L) : phi' L (phi L X) = X := by
  ext1
  rw [phi'_carrier]
  calc
    (⨅ (K : LeftQuotient L) (_ : rightAtomOf L K ≤ (phi L X).carrier), K.val)
      = ⨅ (K : LeftQuotient L) (_ : X.carrier ≤ K.val), K.val := by
        ext w
        simp only [mem_iInf_prop_language, rightAtomOf_le_phi_iff]
    _ = X.carrier := X.eq_biInf_le.symm

/-- **Lemma 9 (second half)** (`lem:inverse2`, `main.tex:904-906`): `Φ(Φ'(Y)) = Y`. -/
@[simp]
theorem phi_phi' (L : Language α) (Y : RightInterLattice L) : phi L (phi' L Y) = Y := by
  ext1
  rw [phi_carrier]
  calc
    (⨅ (R : RightQuotient L) (_ : leftAtomOf L R ≤ (phi' L Y).carrier), R.val)
      = ⨅ (R : RightQuotient L) (_ : Y.carrier ≤ R.val), R.val := by
        ext u
        simp only [mem_iInf_prop_language, leftAtomOf_le_phi'_iff]
    _ = Y.carrier := Y.eq_biInf_le.symm

/-- `Φ` is antitone. -/
theorem phi_antitone (L : Language α) : Antitone (phi L) := by
  intro U₁ U₂ hle
  rw [RightInterLattice.le_iff, phi_carrier, phi_carrier]
  refine le_iInf₂ fun R hRU₁ ↦ ?_
  exact iInf₂_le_of_le R (hRU₁.trans hle) le_rfl

/-- `Φ'` is antitone. -/
theorem phi'_antitone (L : Language α) : Antitone (phi' L) := by
  intro V₁ V₂ hle
  rw [LeftInterLattice.le_iff, phi'_carrier, phi'_carrier]
  refine le_iInf₂ fun K hKV₁ ↦ ?_
  exact iInf₂_le_of_le K (hKV₁.trans hle) le_rfl

/-- **Lemma 10 (1)** (`prop:inclusion2`, `main.tex:917`):
`U₁ ⊆ U₂ ↔ Φ(U₂) ⊆ Φ(U₁)` for `U₁, U₂ ∈ Latt(L, ∩, L)`. -/
theorem phi_le_phi_iff (L : Language α) (U₁ U₂ : LeftInterLattice L) :
    U₁ ≤ U₂ ↔ phi L U₂ ≤ phi L U₁ := by
  constructor
  · exact fun h ↦ phi_antitone L h
  · intro h
    have h' := phi'_antitone L h
    rwa [phi'_phi, phi'_phi] at h'

/-- **Lemma 10 (2)** (`prop:inclusion2`, `main.tex:918`):
`Φ(U₁ ∩ U₂)` is the join `Φ(U₁) ⊔ Φ(U₂)` (the smallest intersection of right quotients containing
`Φ(U₁) ∪ Φ(U₂)`). -/
theorem phi_inf (L : Language α) (U₁ U₂ : LeftInterLattice L) :
    phi L (U₁ ⊓ U₂) = phi L U₁ ⊔ phi L U₂ := by
  apply le_antisymm
  · have h1 : phi' L (phi L U₁ ⊔ phi L U₂) ≤ U₁ := by
      have := phi'_antitone L (le_sup_left (a := phi L U₁) (b := phi L U₂))
      rwa [phi'_phi] at this
    have h2 : phi' L (phi L U₁ ⊔ phi L U₂) ≤ U₂ := by
      have := phi'_antitone L (le_sup_right (a := phi L U₁) (b := phi L U₂))
      rwa [phi'_phi] at this
    have hinf : phi' L (phi L U₁ ⊔ phi L U₂) ≤ U₁ ⊓ U₂ := le_inf h1 h2
    have hphi := phi_antitone L hinf
    rwa [phi_phi'] at hphi
  · exact sup_le (phi_antitone L inf_le_left) (phi_antitone L inf_le_right)

/-- **Lemma 10 (3)** (`prop:inclusion2`, `main.tex:919`):
if `V = U₁ ⊔ U₂` is the smallest intersection of left quotients containing `U₁ ∪ U₂`, then
`Φ(V) = Φ(U₁) ∩ Φ(U₂)`. -/
theorem phi_sup (L : Language α) (U₁ U₂ : LeftInterLattice L) :
    phi L (U₁ ⊔ U₂) = phi L U₁ ⊓ phi L U₂ := by
  apply le_antisymm
  · exact le_inf (phi_antitone L le_sup_left) (phi_antitone L le_sup_right)
  · have h1 : U₁ ≤ phi' L (phi L U₁ ⊓ phi L U₂) := by
      have := phi'_antitone L (inf_le_left (a := phi L U₁) (b := phi L U₂))
      rwa [phi'_phi] at this
    have h2 : U₂ ≤ phi' L (phi L U₁ ⊓ phi L U₂) := by
      have := phi'_antitone L (inf_le_right (a := phi L U₁) (b := phi L U₂))
      rwa [phi'_phi] at this
    have hsup : U₁ ⊔ U₂ ≤ phi' L (phi L U₁ ⊓ phi L U₂) := sup_le h1 h2
    have hphi := phi_antitone L hsup
    rwa [phi_phi'] at hphi

/-- **Theorem 1 (b)** (`thm:main`, `main.tex:325`):
explicit order/lattice isomorphism `Latt(L, ∩, L) ≃o Latt(L, ∩, R)ᵒᵈ` induced by `Φ` and `Φ'`. -/
def interLatticeDualIso (L : Language α) : LeftInterLattice L ≃o (RightInterLattice L)ᵒᵈ where
  toFun X := OrderDual.toDual (phi L X)
  invFun Y := phi' L (OrderDual.ofDual Y)
  left_inv X := by
    simp only [OrderDual.ofDual_toDual, phi'_phi]
  right_inv Y := by
    simp only [phi_phi', OrderDual.toDual_ofDual]
  map_rel_iff' := by
    intro U₁ U₂
    change OrderDual.toDual (phi L U₁) ≤ OrderDual.toDual (phi L U₂) ↔ U₁ ≤ U₂
    rw [OrderDual.toDual_le_toDual]
    exact (phi_le_phi_iff L U₁ U₂).symm

/-- `interLatticeDualIso` applies `OrderDual.toDual ∘ phi L`. -/
@[simp]
theorem interLatticeDualIso_apply (L : Language α) (X : LeftInterLattice L) :
    interLatticeDualIso L X = OrderDual.toDual (phi L X) := by
  rfl

/-- `(interLatticeDualIso L).symm` applies `phi' L ∘ OrderDual.ofDual`. -/
@[simp]
theorem interLatticeDualIso_symm_apply (L : Language α) (Y : (RightInterLattice L)ᵒᵈ) :
    (interLatticeDualIso L).symm Y = phi' L (OrderDual.ofDual Y) := by
  rfl

/-- Explicit verification of the lattice-isomorphism axioms (`main.tex:319`) for
`interLatticeDualIso`: strict order, join, and meet preservation. -/
theorem interLatticeDualIso_lattice_axioms (L : Language α) (U₁ U₂ : LeftInterLattice L) :
    (U₁ < U₂ ↔ interLatticeDualIso L U₁ < interLatticeDualIso L U₂) ∧
    interLatticeDualIso L (U₁ ⊔ U₂) = interLatticeDualIso L U₁ ⊔ interLatticeDualIso L U₂ ∧
    interLatticeDualIso L (U₁ ⊓ U₂) = interLatticeDualIso L U₁ ⊓ interLatticeDualIso L U₂ :=
  ⟨(interLatticeDualIso L).lt_iff_lt.symm,
    (interLatticeDualIso L).map_sup U₁ U₂,
    (interLatticeDualIso L).map_inf U₁ U₂⟩

/-- **Theorem 1** (`thm:main`, `main.tex:321-329`):
for every regular language `L`, the four quotient lattices are finite,
(a) `Latt(L, ∪, L)` is isomorphic to the dual lattice of `Latt(L, ∪, R)`, and
(b) `Latt(L, ∩, L)` is isomorphic to the dual lattice of `Latt(L, ∩, R)`. -/
theorem main_duality_theorem {L : Language α} (hL : L.IsRegular) :
    Finite (LeftUnionLattice L) ∧ Finite (RightUnionLattice L) ∧
    Finite (LeftInterLattice L) ∧ Finite (RightInterLattice L) ∧
    Nonempty (LeftUnionLattice L ≃o (RightUnionLattice L)ᵒᵈ) ∧
    Nonempty (LeftInterLattice L ≃o (RightInterLattice L)ᵒᵈ) :=
  ⟨finite_leftUnionLattice hL, finite_rightUnionLattice hL,
    finite_leftInterLattice hL, finite_rightInterLattice hL,
    ⟨unionLatticeDualIso L⟩, ⟨interLatticeDualIso L⟩⟩

end Papers.arxiv_2306_02491

end
