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

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Alternating Stabilizing Objects and Truncated Stabilized Complexes

This module defines the basic objects, split inclusions, differentials, and truncated chain and
cochain complexes from Sections 1–3 of W. H. Mannan, *"Homotopy types of truncated projective
resolutions"* (`arXiv:2308.11871`, *Homology, Homotopy and Applications* 9(2), 445–449, 2007):

- Given two object sequences `P, Q : ℕ → C` in a category with binary biproducts and zero
  morphisms, `stabilizeAltObj P Q` constructs the alternating stabilizing sequence
  `T₀ = P₀`, `S₀ = Q₀`, `T_{i+1} = Sᵢ ⊕ P_{i+1}`, `S_{i+1} = Tᵢ ⊕ Q_{i+1}`, with split
  monomorphism inclusions `stabilizeAltIncl P Q i : P i ⟶ T i`, projective permanence
  `projective_stabilizeAltObj`, and injective permanence `injective_stabilizeAltObj`.
- For chain complexes `P, Q : ChainComplex C ℕ` in a preadditive category,
  `stabilizeAltDiff P Q i : T_{i+1} ⟶ Tᵢ ⊞ Sᵢ` defines the stabilized differential
  `(ιᵢ ∘ ∂_{i+1}) ⊕ id`, satisfying `δᵢ ∘ biprod.fst ∘ δ_{i+1} = 0`.
- `stabilizeTopChain P n S` is the top-stabilized truncated chain complex
  `Pₙ ⊕ S —(∂ₙ ⊕ 0)→ P_{n-1} → … → P₀`, `stabilizedFull P Q n` is the fully stabilized complex
  `Tₙ ⊕ Sₙ —(δₙ ⊕ 0)→ … —(δ₁ ⊕ 0)→ T₀ ⊕ S₀`, and dually `stabilizeTopCochain I n S` is the
  top-stabilized truncated cochain complex `I⁰ → … → Iⁿ⁻¹ —(∂ⁿ⁻¹, 0)→ Iⁿ ⊕ S`.

## Main declarations

- `Papers.arxiv_2308_11871.stabilizeAltObj`,
  `Papers.arxiv_2308_11871.stabilizeAltObjZeroIso`,
  `Papers.arxiv_2308_11871.stabilizeAltObjSuccIso`,
  `Papers.arxiv_2308_11871.stabilizeAltObj_succ_hom_ext`,
  `Papers.arxiv_2308_11871.projective_stabilizeAltObj`,
  `Papers.arxiv_2308_11871.injective_stabilizeAltObj`,
  `Papers.arxiv_2308_11871.stabilizeAltPrevIncl`,
  `Papers.arxiv_2308_11871.stabilizeAltIncl`,
  `Papers.arxiv_2308_11871.instIsSplitMonoStabilizeAltIncl`.
- `Papers.arxiv_2308_11871.stabilizeAltDiff`.
- `Papers.arxiv_2308_11871.stabilizeTopChainObj`,
  `Papers.arxiv_2308_11871.stabilizeTopChain`,
  `Papers.arxiv_2308_11871.stabilizeTopChainXIsoLt`,
  `Papers.arxiv_2308_11871.stabilizeTopChainXIsoEq`.
- `Papers.arxiv_2308_11871.stabilizedFullObj`,
  `Papers.arxiv_2308_11871.stabilizedFull`,
  `Papers.arxiv_2308_11871.stabilizedFullXIsoLe`.
- `Papers.arxiv_2308_11871.stabilizeTopCochainObj`,
  `Papers.arxiv_2308_11871.stabilizeTopCochain`,
  `Papers.arxiv_2308_11871.stabilizeTopCochainXIsoLt`,
  `Papers.arxiv_2308_11871.stabilizeTopCochainXIsoEq`.

## Source correspondence

- `main.tex`:
  - Section 1 Theorem (`thm`, lines 102–126): `(1)`, `(2)`, `Tᵢ`, `Sᵢ`.
  - Section 2 Constructions (lines 134–178): `ιᵢ`, `δᵢ`, `𝒞ₙ`.
  - Section 3 Theorem (`thm`, lines 412–418): dual truncated complexes.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_11871

open CategoryTheory Category Limits ZeroObject

section AlternatingObjects

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

/-- Alternating stabilizing biproduct family for two object sequences `P, Q : ℕ → C`, defined by
`T₀ = P₀` and `T_{i+1} = Sᵢ ⊞ P_{i+1}` where `Sᵢ = stabilizeAltObj Q P i`. -/
@[expose] def stabilizeAltObj (P Q : ℕ → C) : ℕ → C
  | 0 => P 0
  | i + 1 => stabilizeAltObj Q P i ⊞ P (i + 1)

/-- Degree-`0` definitional identity for `stabilizeAltObj`. -/
lemma stabilizeAltObj_zero (P Q : ℕ → C) : stabilizeAltObj P Q 0 = P 0 := rfl

/-- Inductive step identity for `stabilizeAltObj`. -/
lemma stabilizeAltObj_succ (P Q : ℕ → C) (i : ℕ) :
    stabilizeAltObj P Q (i + 1) = (stabilizeAltObj Q P i ⊞ P (i + 1)) := rfl

/-- Alternating stabilizing objects preserve degreewise projectivity up to degree `n`. -/
lemma projective_stabilizeAltObj [Preadditive C] {P Q : ℕ → C} :
    ∀ n : ℕ, (∀ i ≤ n, Projective (P i)) → (∀ i ≤ n, Projective (Q i)) →
      Projective (stabilizeAltObj P Q n)
  | 0, hP, _ => hP 0 (le_refl 0)
  | n + 1, hP, hQ => by
    rw [stabilizeAltObj_succ]
    have hS := projective_stabilizeAltObj n (fun i hi ↦ hQ i (Nat.le_succ_of_le hi))
      (fun i hi ↦ hP i (Nat.le_succ_of_le hi))
    have hPn := hP (n + 1) (le_refl (n + 1))
    infer_instance

/-- Alternating stabilizing objects preserve degreewise injectivity up to degree `n`. -/
lemma injective_stabilizeAltObj [Preadditive C] {P Q : ℕ → C} :
    ∀ n : ℕ, (∀ i ≤ n, Injective (P i)) → (∀ i ≤ n, Injective (Q i)) →
      Injective (stabilizeAltObj P Q n)
  | 0, hP, _ => hP 0 (le_refl 0)
  | n + 1, hP, hQ => by
    rw [stabilizeAltObj_succ]
    have hS := injective_stabilizeAltObj n (fun i hi ↦ hQ i (Nat.le_succ_of_le hi))
      (fun i hi ↦ hP i (Nat.le_succ_of_le hi))
    have hPn := hP (n + 1) (le_refl (n + 1))
    infer_instance

/-- Canonical summand inclusion `Sᵢ ⟶ stabilizeAltObj P Q (i + 1)` of the previous
alternating term (`biprod.inl`). -/
def stabilizeAltPrevIncl (P Q : ℕ → C) (i : ℕ) :
    stabilizeAltObj Q P i ⟶ stabilizeAltObj P Q (i + 1) :=
  biprod.inl

/-- Canonical summand inclusion `P i ⟶ stabilizeAltObj P Q i`, equal to `𝟙 (P 0)` in degree `0`
and `biprod.inr` in positive degrees. -/
def stabilizeAltIncl (P Q : ℕ → C) : ∀ i : ℕ, P i ⟶ stabilizeAltObj P Q i
  | 0 => 𝟙 (P 0)
  | _ + 1 => biprod.inr

/-- Degree-`0` inclusion `stabilizeAltIncl P Q 0` equals `𝟙 (P 0)`. -/
lemma stabilizeAltIncl_zero (P Q : ℕ → C) : stabilizeAltIncl P Q 0 = 𝟙 (P 0) := by rfl

/-- Positive-degree inclusion `stabilizeAltIncl P Q (i + 1)` equals `biprod.inr`. -/
lemma stabilizeAltIncl_succ (P Q : ℕ → C) (i : ℕ) :
    stabilizeAltIncl P Q (i + 1) =
      (biprod.inr : P (i + 1) ⟶ stabilizeAltObj Q P i ⊞ P (i + 1)) := by rfl

/-- Every inclusion `stabilizeAltIncl P Q i` is a split monomorphism. -/
instance instIsSplitMonoStabilizeAltIncl (P Q : ℕ → C) :
    ∀ i : ℕ, IsSplitMono (stabilizeAltIncl P Q i)
  | 0 => inferInstanceAs (IsSplitMono (𝟙 (P 0)))
  | i + 1 =>
    { exists_splitMono := ⟨⟨(biprod.snd : stabilizeAltObj Q P i ⊞ P (i + 1) ⟶ P (i + 1)),
        biprod.inr_snd⟩⟩ }

/-- Definitional isomorphism `stabilizeAltObj P Q 0 ≅ P 0`. -/
@[expose] def stabilizeAltObjZeroIso (P Q : ℕ → C) : stabilizeAltObj P Q 0 ≅ P 0 :=
  Iso.refl _

@[reassoc (attr := simp)]
lemma stabilizeAltIncl_zero_comp_zeroIso_hom (P Q : ℕ → C) :
    stabilizeAltIncl P Q 0 ≫ (stabilizeAltObjZeroIso P Q).hom = 𝟙 (P 0) := by
  simp [stabilizeAltObjZeroIso, stabilizeAltIncl_zero, stabilizeAltObj_zero]

/-- Definitional biproduct isomorphism `stabilizeAltObj P Q (i + 1) ≅ Sᵢ ⊞ P (i + 1)`. -/
def stabilizeAltObjSuccIso (P Q : ℕ → C) (i : ℕ) :
    stabilizeAltObj P Q (i + 1) ≅ stabilizeAltObj Q P i ⊞ P (i + 1) :=
  Iso.refl _

@[reassoc (attr := simp)]
lemma stabilizeAltPrevIncl_comp_stabilizeAltObjSuccIso_hom (P Q : ℕ → C) (i : ℕ) :
    stabilizeAltPrevIncl P Q i ≫ (stabilizeAltObjSuccIso P Q i).hom = biprod.inl := by
  simp [stabilizeAltPrevIncl, stabilizeAltObjSuccIso, stabilizeAltObj_succ]

@[reassoc (attr := simp)]
lemma stabilizeAltIncl_comp_stabilizeAltObjSuccIso_hom (P Q : ℕ → C) (i : ℕ) :
    stabilizeAltIncl P Q (i + 1) ≫ (stabilizeAltObjSuccIso P Q i).hom = biprod.inr := by
  simp [stabilizeAltObjSuccIso, stabilizeAltIncl_succ, stabilizeAltObj_succ]

/-- Extensionality for morphisms out of `stabilizeAltObj P Q (i + 1)` via the `Sᵢ` inclusion
`stabilizeAltPrevIncl P Q i` and the `P (i + 1)` inclusion `stabilizeAltIncl P Q (i + 1)`. -/
lemma stabilizeAltObj_succ_hom_ext (P Q : ℕ → C) {i : ℕ} {Z : C}
    {f g : stabilizeAltObj P Q (i + 1) ⟶ Z}
    (h₁ : stabilizeAltPrevIncl P Q i ≫ f = stabilizeAltPrevIncl P Q i ≫ g)
    (h₂ : stabilizeAltIncl P Q (i + 1) ≫ f = stabilizeAltIncl P Q (i + 1) ≫ g) : f = g := by
  apply biprod.hom_ext'
  · exact h₁
  · exact h₂

end AlternatingObjects

section StabilizedDifferentials

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

/-- Stabilized differential `δ_{i+1} : T_{i+1} ⟶ Tᵢ ⊞ Sᵢ` acting by `ιᵢ ∘ ∂_{i+1}` into `Tᵢ`
on the `P_{i+1}` summand and `𝟙 (Sᵢ)` into `Sᵢ` on the `Sᵢ` summand. -/
def stabilizeAltDiff (P Q : ChainComplex C ℕ) (i : ℕ) :
    stabilizeAltObj P.X Q.X (i + 1) ⟶ stabilizeAltObj P.X Q.X i ⊞ stabilizeAltObj Q.X P.X i :=
  biprod.desc biprod.inr (P.d (i + 1) i ≫ stabilizeAltIncl P.X Q.X i ≫ biprod.inl)

@[reassoc (attr := simp)]
lemma stabilizeAltPrevIncl_comp_stabilizeAltDiff (P Q : ChainComplex C ℕ) (i : ℕ) :
    stabilizeAltPrevIncl P.X Q.X i ≫ stabilizeAltDiff P Q i = biprod.inr :=
  biprod.inl_desc _ _

@[reassoc (attr := simp)]
lemma stabilizeAltIncl_succ_comp_stabilizeAltDiff (P Q : ChainComplex C ℕ) (i : ℕ) :
    stabilizeAltIncl P.X Q.X (i + 1) ≫ stabilizeAltDiff P Q i =
      P.d (i + 1) i ≫ stabilizeAltIncl P.X Q.X i ≫ biprod.inl :=
  biprod.inr_desc _ _

@[reassoc (attr := simp)]
lemma stabilizeAltDiff_comp_fst (P Q : ChainComplex C ℕ) (i : ℕ) :
    stabilizeAltDiff P Q i ≫ biprod.fst =
      biprod.desc 0 (P.d (i + 1) i ≫ stabilizeAltIncl P.X Q.X i) := by
  apply biprod.hom_ext' <;> simp [stabilizeAltDiff, stabilizeAltObj_succ]

@[reassoc (attr := simp)]
lemma stabilizeAltDiff_comp_snd (P Q : ChainComplex C ℕ) (i : ℕ) :
    stabilizeAltDiff P Q i ≫ biprod.snd =
      biprod.desc (𝟙 (stabilizeAltObj Q.X P.X i)) 0 := by
  apply biprod.hom_ext' <;> simp [stabilizeAltDiff, stabilizeAltObj_succ]

@[reassoc]
lemma stabilizeAltDiff_comp_fst_comp_stabilizeAltDiff (P Q : ChainComplex C ℕ) (i : ℕ) :
    stabilizeAltDiff P Q (i + 1) ≫ biprod.fst ≫ stabilizeAltDiff P Q i = 0 := by
  rw [stabilizeAltDiff_comp_fst_assoc]
  have h0 :
      ((biprod.desc (0 : stabilizeAltObj Q.X P.X (i + 1) ⟶ stabilizeAltObj P.X Q.X (i + 1))
          (P.d (i + 1 + 1) (i + 1) ≫ stabilizeAltIncl P.X Q.X (i + 1)) ≫
        stabilizeAltDiff P Q i) :
        stabilizeAltObj Q.X P.X (i + 1) ⊞ P.X (i + 1 + 1) ⟶
          stabilizeAltObj P.X Q.X i ⊞ stabilizeAltObj Q.X P.X i) = 0 := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, zero_comp, comp_zero]
    · rw [biprod.inr_desc_assoc, Category.assoc, stabilizeAltIncl_succ_comp_stabilizeAltDiff,
        P.d_comp_d_assoc, zero_comp, comp_zero]
  exact h0

@[reassoc]
lemma d_comp_stabilizeAltIncl_succ_comp_stabilizeAltDiff (P Q : ChainComplex C ℕ) (i : ℕ) :
    P.d (i + 1 + 1) (i + 1) ≫ stabilizeAltIncl P.X Q.X (i + 1) ≫ stabilizeAltDiff P Q i = 0 := by
  rw [stabilizeAltIncl_succ_comp_stabilizeAltDiff, P.d_comp_d_assoc, zero_comp]

end StabilizedDifferentials

section ComplexConstructions

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Underlying degree-`k` object of `stabilizeTopChain P n S`. -/
def stabilizeTopChainObj (P : ChainComplex C ℕ) (n : ℕ) (S : C) (k : ℕ) : C :=
  if k < n then P.X k else if k = n then P.X n ⊞ S else 0

@[simp]
lemma stabilizeTopChainObj_lt (P : ChainComplex C ℕ) {n k : ℕ} (S : C) (hk : k < n) :
    stabilizeTopChainObj P n S k = P.X k := by
  simp [stabilizeTopChainObj, hk]

@[simp]
lemma stabilizeTopChainObj_eq (P : ChainComplex C ℕ) (n : ℕ) (S : C) :
    stabilizeTopChainObj P n S n = (P.X n ⊞ S) := by
  simp [stabilizeTopChainObj]

/-- Equality variant of `stabilizeTopChainObj_eq`. -/
lemma stabilizeTopChainObj_eq_of_eq (P : ChainComplex C ℕ) {n k : ℕ} (S : C) (hk : k = n) :
    stabilizeTopChainObj P n S k = (P.X k ⊞ S) := by
  subst hk
  exact stabilizeTopChainObj_eq P k S

@[simp]
lemma stabilizeTopChainObj_gt (P : ChainComplex C ℕ) {n k : ℕ} (S : C) (hk : n < k) :
    stabilizeTopChainObj P n S k = 0 := by
  simp [stabilizeTopChainObj, Nat.not_lt.mpr hk.le, hk.ne']

/-- The truncated chain complex `Pₙ ⊞ S —(∂ₙ ⊕ 0)→ P_{n-1} → … → P₀` obtained by truncating
`P` above degree `n` and stabilizing its degree-`n` term by `S`. -/
def stabilizeTopChain (P : ChainComplex C ℕ) (n : ℕ) (S : C) : ChainComplex C ℕ :=
  ChainComplex.of (stabilizeTopChainObj P n S)
    (fun k ↦
      if hk1 : k + 1 < n then
        eqToHom (stabilizeTopChainObj_lt P S hk1) ≫ P.d (k + 1) k ≫
          eqToHom (stabilizeTopChainObj_lt P S (Nat.lt_trans (Nat.lt_succ_self k) hk1)).symm
      else if hk2 : k + 1 = n then
        eqToHom (stabilizeTopChainObj_eq_of_eq P S hk2) ≫ biprod.fst ≫ P.d (k + 1) k ≫
          eqToHom (stabilizeTopChainObj_lt P S (by omega)).symm
      else 0)
    (fun k ↦ by
      split_ifs
      all_goals try omega
      · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          P.d_comp_d_assoc, zero_comp, comp_zero]
      · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          P.d_comp_d_assoc, zero_comp, comp_zero]
      · simp only [zero_comp]
      · simp only [zero_comp])

@[simp]
lemma stabilizeTopChain_X (P : ChainComplex C ℕ) (n : ℕ) (S : C) (k : ℕ) :
    (stabilizeTopChain P n S).X k = stabilizeTopChainObj P n S k := by rfl

/-- Degree-`k` isomorphism `(stabilizeTopChain P n S).X k ≅ P.X k` for `k < n`. -/
def stabilizeTopChainXIsoLt (P : ChainComplex C ℕ) (n : ℕ) (S : C) {k : ℕ} (hk : k < n) :
    (stabilizeTopChain P n S).X k ≅ P.X k :=
  eqToIso (stabilizeTopChainObj_lt P S hk)

/-- Degree-`n` isomorphism `(stabilizeTopChain P n S).X n ≅ P.X n ⊞ S`. -/
def stabilizeTopChainXIsoEq (P : ChainComplex C ℕ) (n : ℕ) (S : C) :
    (stabilizeTopChain P n S).X n ≅ P.X n ⊞ S :=
  eqToIso (stabilizeTopChainObj_eq P n S)

/-- Degrees above the truncation bound `n` of `stabilizeTopChain P n S` are zero objects. -/
lemma isZero_stabilizeTopChain_X_gt (P : ChainComplex C ℕ) (n : ℕ) (S : C) {k : ℕ} (hk : n < k) :
    IsZero ((stabilizeTopChain P n S).X k) := by
  rw [stabilizeTopChain_X, stabilizeTopChainObj_gt P S hk]
  exact Limits.isZero_zero C

@[simp]
lemma stabilizeTopChain_d_lt (P : ChainComplex C ℕ) (n : ℕ) (S : C) {k : ℕ} (hk : k + 1 < n) :
    (stabilizeTopChain P n S).d (k + 1) k =
      (stabilizeTopChainXIsoLt P n S hk).hom ≫ P.d (k + 1) k ≫
        (stabilizeTopChainXIsoLt P n S (Nat.lt_trans (Nat.lt_succ_self k) hk)).inv := by
  dsimp only [stabilizeTopChain]
  rw [ChainComplex.of_d, dite_eq_left hk]
  rfl

@[simp]
lemma stabilizeTopChain_d_top (P : ChainComplex C ℕ) (m : ℕ) (S : C) :
    (stabilizeTopChain P (m + 1) S).d (m + 1) m =
      (stabilizeTopChainXIsoEq P (m + 1) S).hom ≫ biprod.fst ≫ P.d (m + 1) m ≫
        (stabilizeTopChainXIsoLt P (m + 1) S (Nat.lt_succ_self m)).inv := by
  dsimp only [stabilizeTopChain]
  rw [ChainComplex.of_d, dite_eq_right (Nat.lt_irrefl _), dite_eq_left rfl]
  rfl

@[simp]
lemma stabilizeTopChain_d_eq_zero_of_le (P : ChainComplex C ℕ) {n k : ℕ} (S : C) (hk : n ≤ k) :
    (stabilizeTopChain P n S).d (k + 1) k = 0 := by
  dsimp only [stabilizeTopChain]
  rw [ChainComplex.of_d, dite_eq_right (by omega), dite_eq_right (by omega)]
  rfl

/-- Underlying degree-`k` object of `stabilizedFull P Q n`. -/
def stabilizedFullObj (P Q : ChainComplex C ℕ) (n k : ℕ) : C :=
  if k ≤ n then stabilizeAltObj P.X Q.X k ⊞ stabilizeAltObj Q.X P.X k else 0

@[simp]
lemma stabilizedFullObj_le (P Q : ChainComplex C ℕ) {n k : ℕ} (hk : k ≤ n) :
    stabilizedFullObj P Q n k = (stabilizeAltObj P.X Q.X k ⊞ stabilizeAltObj Q.X P.X k) := by
  simp [stabilizedFullObj, hk]

@[simp]
lemma stabilizedFullObj_gt (P Q : ChainComplex C ℕ) {n k : ℕ} (hk : n < k) :
    stabilizedFullObj P Q n k = 0 := by
  simp [stabilizedFullObj, Nat.not_le.mpr hk]

/-- The fully stabilized chain complex `Tₙ ⊞ Sₙ —(δₙ ⊕ 0)→ … —(δ₁ ⊕ 0)→ T₀ ⊕ S₀` truncated
above degree `n`. -/
def stabilizedFull (P Q : ChainComplex C ℕ) (n : ℕ) : ChainComplex C ℕ :=
  ChainComplex.of (stabilizedFullObj P Q n)
    (fun k ↦
      if hk : k + 1 ≤ n then
        eqToHom (stabilizedFullObj_le P Q hk) ≫ biprod.fst ≫ stabilizeAltDiff P Q k ≫
          eqToHom (stabilizedFullObj_le P Q (Nat.le_of_lt hk)).symm
      else 0)
    (fun k ↦ by
      split_ifs
      all_goals try omega
      · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          stabilizeAltDiff_comp_fst_comp_stabilizeAltDiff_assoc, zero_comp, comp_zero]
      · simp only [zero_comp]
      · simp only [zero_comp])

@[simp]
lemma stabilizedFull_X (P Q : ChainComplex C ℕ) (n k : ℕ) :
    (stabilizedFull P Q n).X k = stabilizedFullObj P Q n k := by rfl

/-- Degree-`k` isomorphism `(stabilizedFull P Q n).X k ≅ T_k ⊞ S_k` for `k ≤ n`. -/
def stabilizedFullXIsoLe (P Q : ChainComplex C ℕ) (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    (stabilizedFull P Q n).X k ≅ stabilizeAltObj P.X Q.X k ⊞ stabilizeAltObj Q.X P.X k :=
  eqToIso (stabilizedFullObj_le P Q hk)

/-- Degrees above the truncation bound `n` of `stabilizedFull P Q n` are zero objects. -/
lemma isZero_stabilizedFull_X_gt (P Q : ChainComplex C ℕ) (n : ℕ) {k : ℕ} (hk : n < k) :
    IsZero ((stabilizedFull P Q n).X k) := by
  rw [stabilizedFull_X, stabilizedFullObj_gt P Q hk]
  exact Limits.isZero_zero C

@[simp]
lemma stabilizedFull_d_le (P Q : ChainComplex C ℕ) (n : ℕ) {k : ℕ} (hk : k + 1 ≤ n) :
    (stabilizedFull P Q n).d (k + 1) k =
      (stabilizedFullXIsoLe P Q n hk).hom ≫ biprod.fst ≫ stabilizeAltDiff P Q k ≫
        (stabilizedFullXIsoLe P Q n (Nat.le_of_lt hk)).inv := by
  dsimp only [stabilizedFull]
  rw [ChainComplex.of_d, dite_eq_left hk]
  rfl

@[simp]
lemma stabilizedFull_d_eq_zero_of_le (P Q : ChainComplex C ℕ) {n k : ℕ} (hk : n ≤ k) :
    (stabilizedFull P Q n).d (k + 1) k = 0 := by
  dsimp only [stabilizedFull]
  rw [ChainComplex.of_d, dite_eq_right (by omega)]
  rfl

/-- Underlying degree-`k` object of `stabilizeTopCochain I n S`. -/
def stabilizeTopCochainObj (I : CochainComplex C ℕ) (n : ℕ) (S : C) (k : ℕ) : C :=
  if k < n then I.X k else if k = n then I.X n ⊞ S else 0

@[simp]
lemma stabilizeTopCochainObj_lt (I : CochainComplex C ℕ) {n k : ℕ} (S : C) (hk : k < n) :
    stabilizeTopCochainObj I n S k = I.X k := by
  simp [stabilizeTopCochainObj, hk]

@[simp]
lemma stabilizeTopCochainObj_eq (I : CochainComplex C ℕ) (n : ℕ) (S : C) :
    stabilizeTopCochainObj I n S n = (I.X n ⊞ S) := by
  simp [stabilizeTopCochainObj]

/-- Equality variant of `stabilizeTopCochainObj_eq`. -/
lemma stabilizeTopCochainObj_eq_of_eq (I : CochainComplex C ℕ) {n k : ℕ} (S : C) (hk : k = n) :
    stabilizeTopCochainObj I n S k = (I.X k ⊞ S) := by
  subst hk
  exact stabilizeTopCochainObj_eq I k S

@[simp]
lemma stabilizeTopCochainObj_gt (I : CochainComplex C ℕ) {n k : ℕ} (S : C) (hk : n < k) :
    stabilizeTopCochainObj I n S k = 0 := by
  simp [stabilizeTopCochainObj, Nat.not_lt.mpr hk.le, hk.ne']

/-- The truncated cochain complex `I⁰ → … → Iⁿ⁻¹ —(∂ⁿ⁻¹, 0)→ Iⁿ ⊞ S` obtained by truncating
`I` above degree `n` and stabilizing its degree-`n` term by `S`. -/
def stabilizeTopCochain (I : CochainComplex C ℕ) (n : ℕ) (S : C) : CochainComplex C ℕ :=
  CochainComplex.of (stabilizeTopCochainObj I n S)
    (fun k ↦
      if hk1 : k + 1 < n then
        eqToHom (stabilizeTopCochainObj_lt I S (Nat.lt_trans (Nat.lt_succ_self k) hk1)) ≫
          I.d k (k + 1) ≫ eqToHom (stabilizeTopCochainObj_lt I S hk1).symm
      else if hk2 : k + 1 = n then
        eqToHom (stabilizeTopCochainObj_lt I S (by omega)) ≫ I.d k (k + 1) ≫ biprod.inl ≫
          eqToHom (stabilizeTopCochainObj_eq_of_eq I S hk2).symm
      else 0)
    (fun k ↦ by
      split_ifs
      all_goals try omega
      · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          I.d_comp_d_assoc, zero_comp, comp_zero]
      · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          I.d_comp_d_assoc, zero_comp, comp_zero]
      · simp only [comp_zero]
      · simp only [comp_zero])

@[simp]
lemma stabilizeTopCochain_X (I : CochainComplex C ℕ) (n : ℕ) (S : C) (k : ℕ) :
    (stabilizeTopCochain I n S).X k = stabilizeTopCochainObj I n S k := by rfl

/-- Degree-`k` isomorphism `(stabilizeTopCochain I n S).X k ≅ I.X k` for `k < n`. -/
def stabilizeTopCochainXIsoLt (I : CochainComplex C ℕ) (n : ℕ) (S : C) {k : ℕ} (hk : k < n) :
    (stabilizeTopCochain I n S).X k ≅ I.X k :=
  eqToIso (stabilizeTopCochainObj_lt I S hk)

/-- Degree-`n` isomorphism `(stabilizeTopCochain I n S).X n ≅ I.X n ⊞ S`. -/
def stabilizeTopCochainXIsoEq (I : CochainComplex C ℕ) (n : ℕ) (S : C) :
    (stabilizeTopCochain I n S).X n ≅ I.X n ⊞ S :=
  eqToIso (stabilizeTopCochainObj_eq I n S)

/-- Degrees above the truncation bound `n` of `stabilizeTopCochain I n S` are zero. -/
lemma isZero_stabilizeTopCochain_X_gt (I : CochainComplex C ℕ) (n : ℕ) (S : C) {k : ℕ}
    (hk : n < k) : IsZero ((stabilizeTopCochain I n S).X k) := by
  rw [stabilizeTopCochain_X, stabilizeTopCochainObj_gt I S hk]
  exact Limits.isZero_zero C

@[simp]
lemma stabilizeTopCochain_d_lt (I : CochainComplex C ℕ) (n : ℕ) (S : C) {k : ℕ} (hk : k + 1 < n) :
    (stabilizeTopCochain I n S).d k (k + 1) =
      (stabilizeTopCochainXIsoLt I n S (Nat.lt_trans (Nat.lt_succ_self k) hk)).hom ≫
        I.d k (k + 1) ≫ (stabilizeTopCochainXIsoLt I n S hk).inv := by
  dsimp only [stabilizeTopCochain]
  rw [CochainComplex.of_d, dite_eq_left hk]
  rfl

@[simp]
lemma stabilizeTopCochain_d_top (I : CochainComplex C ℕ) (m : ℕ) (S : C) :
    (stabilizeTopCochain I (m + 1) S).d m (m + 1) =
      (stabilizeTopCochainXIsoLt I (m + 1) S (Nat.lt_succ_self m)).hom ≫ I.d m (m + 1) ≫
        biprod.inl ≫ (stabilizeTopCochainXIsoEq I (m + 1) S).inv := by
  dsimp only [stabilizeTopCochain]
  rw [CochainComplex.of_d, dite_eq_right (Nat.lt_irrefl _), dite_eq_left rfl]
  rfl

@[simp]
lemma stabilizeTopCochain_d_eq_zero_of_le (I : CochainComplex C ℕ) {n k : ℕ} (S : C) (hk : n ≤ k) :
    (stabilizeTopCochain I n S).d k (k + 1) = 0 := by
  dsimp only [stabilizeTopCochain]
  rw [CochainComplex.of_d, dite_eq_right (by omega), dite_eq_right (by omega)]
  rfl

end ComplexConstructions

end Papers.arxiv_2308_11871
