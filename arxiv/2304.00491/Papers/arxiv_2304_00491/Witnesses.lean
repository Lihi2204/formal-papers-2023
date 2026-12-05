module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Asrorov, U. Bekbaev, I. Rakhimov, "A
   Complete classification of two-dimensional endo-commutative algebras over an arbitrary
   field", arXiv:2304.00491, https://arxiv.org/abs/2304.00491v3. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2304_00491.Curled
public import Papers.arxiv_2304_00491.EndoCommutative

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Classification Witnesses Across Characteristic Regimes

Constructs concrete two-dimensional non-trivial, zeropotent, curled, and endo-commutative
algebras over `ℚ`, `ZMod 2`, `GaloisField 2 2`, and `ZMod 3`, proving that every characteristic
and structural hypothesis in Lemma 1, Eq. `(2.3)`, Theorems 1–14, and Corollary 1 of
Asrorov–Bekbaev–Rakhimov (`arXiv:2304.00491v3`) is jointly satisfiable on non-degenerate carriers.
-/

public section

namespace Papers.arxiv_2304_00491

open NonAssocRing
open scoped Kronecker

section Helpers

private theorem matA3_eq {F : Type*} [Field F] (α₁ α₄ β₂ : F) :
    matA3 α₁ α₄ β₂ = ⟨α₁, 0, 0, α₄, 0, β₂, 1 - α₁, 0⟩ := rfl

private theorem matA3_2_eq {F : Type*} [Field F] (α₁ α₄ β₂ : F) :
    matA3_2 α₁ α₄ β₂ = ⟨α₁, 0, 0, α₄, 0, β₂, 1 + α₁, 0⟩ := rfl

private theorem matA3_3_eq {F : Type*} [Field F] (α₁ α₄ β₂ : F) :
    matA3_3 α₁ α₄ β₂ = ⟨α₁, 0, 0, α₄, 0, β₂, 1 - α₁, 0⟩ := rfl

private theorem finrank_structConst2Alg {F : Type*} [Field F] (M : StructConst2 F) :
    Module.finrank F (StructConst2Alg M) = 2 := by
  rw [← (StructConst2Alg.linearEquiv (R := F) (M := M)).finrank_eq]
  norm_num [Module.finrank_prod]

private theorem nontrivialMul_of_b3_eq_one {F : Type*} [Field F] {M : StructConst2 F}
    (hb3 : M.b₃ = 1) : ∃ x y : StructConst2Alg M, x * y ≠ 0 := by
  refine ⟨⟨0, 1⟩, ⟨1, 0⟩, fun h ↦ ?_⟩
  have hb := congrArg StructConst2Alg.snd h
  simp [hb3] at hb

private theorem exists_ne_zero_one_gf4 : ∃ c : GaloisField 2 2, c ≠ 0 ∧ c ≠ 1 := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  by_contra! hall
  have hsub : (Finset.univ : Finset (GaloisField 2 2)) ⊆ ({0, 1} : Finset (GaloisField 2 2)) := by
    intro x _
    rcases em (x = 0) with rfl | hx0
    · simp
    · simp [hall x hx0]
  have hle := Finset.card_le_card hsub
  have hle2 : ({(0 : GaloisField 2 2), 1} : Finset (GaloisField 2 2)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  rw [Finset.card_univ, hcard] at hle
  omega

private theorem witness_hyps_rat :
    let A := StructConst2Alg (matA3 (0 : ℚ) 0 (-1))
    (2 : ℚ) ≠ 0 ∧ (3 : ℚ) ≠ 0 ∧ FiniteDimensional ℚ A ∧
    Module.finrank ℚ A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧ IsCurled ℚ A ∧ IsZeropotent A := by
  intro A
  have hfin : FiniteDimensional ℚ A :=
    Module.Finite.equiv (StructConst2Alg.linearEquiv (R := ℚ) (M := matA3 0 0 (-1)))
  have hzero : IsZeropotent A := by
    rw [StructConst2Alg.isZeropotent_iff, matA3_eq]
    simp
  exact ⟨by norm_num, by norm_num, hfin, finrank_structConst2Alg _,
    nontrivialMul_of_b3_eq_one (by rw [matA3_eq]; simp),
    hzero.isEndoCommutative, hzero.isCurled, hzero⟩

private theorem witness_hyps_zmod2 :
    let A := StructConst2Alg (matA3_2 (0 : ZMod 2) 0 1)
    (2 : ZMod 2) = 0 ∧ FiniteDimensional (ZMod 2) A ∧
    Module.finrank (ZMod 2) A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧ IsCurled (ZMod 2) A ∧ IsZeropotent A := by
  intro A
  have hfin : FiniteDimensional (ZMod 2) A :=
    Module.Finite.equiv (StructConst2Alg.linearEquiv (R := ZMod 2) (M := matA3_2 0 0 1))
  have hzero : IsZeropotent A := by
    rw [StructConst2Alg.isZeropotent_iff, matA3_2_eq]
    decide
  exact ⟨rfl, hfin, finrank_structConst2Alg _,
    nontrivialMul_of_b3_eq_one (by rw [matA3_2_eq]; simp),
    hzero.isEndoCommutative, hzero.isCurled, hzero⟩

private theorem witness_hyps_gf4 :
    let A := StructConst2Alg (matA3_2 (0 : GaloisField 2 2) 0 1)
    (2 : GaloisField 2 2) = 0 ∧ (∃ c : GaloisField 2 2, c ≠ 0 ∧ c ≠ 1) ∧
    FiniteDimensional (GaloisField 2 2) A ∧
    Module.finrank (GaloisField 2 2) A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧ IsCurled (GaloisField 2 2) A ∧ IsZeropotent A := by
  intro A
  have h2 : (2 : GaloisField 2 2) = 0 := by
    simpa using CharP.cast_eq_zero (GaloisField 2 2) 2
  have hfin : FiniteDimensional (GaloisField 2 2) A :=
    Module.Finite.equiv
      (StructConst2Alg.linearEquiv (R := GaloisField 2 2) (M := matA3_2 0 0 1))
  have hzero : IsZeropotent A := by
    rw [StructConst2Alg.isZeropotent_iff, matA3_2_eq]
    refine ⟨rfl, by ring, rfl, rfl, ?_, rfl⟩
    linear_combination h2
  exact ⟨h2, exists_ne_zero_one_gf4, hfin, finrank_structConst2Alg _,
    nontrivialMul_of_b3_eq_one (by rw [matA3_2_eq]; simp),
    hzero.isEndoCommutative, hzero.isCurled, hzero⟩

private theorem witness_hyps_zmod3 :
    let A := StructConst2Alg (matA3_3 (0 : ZMod 3) 0 (-1))
    (3 : ZMod 3) = 0 ∧ FiniteDimensional (ZMod 3) A ∧
    Module.finrank (ZMod 3) A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧ IsCurled (ZMod 3) A ∧ IsZeropotent A := by
  intro A
  have hfin : FiniteDimensional (ZMod 3) A :=
    Module.Finite.equiv (StructConst2Alg.linearEquiv (R := ZMod 3) (M := matA3_3 0 0 (-1)))
  have hzero : IsZeropotent A := by
    rw [StructConst2Alg.isZeropotent_iff, matA3_3_eq]
    decide
  exact ⟨rfl, hfin, finrank_structConst2Alg _,
    nontrivialMul_of_b3_eq_one (by rw [matA3_3_eq]; simp),
    hzero.isEndoCommutative, hzero.isCurled, hzero⟩

end Helpers

/-! ### 1. Witnesses over `ℚ` ($\mathrm{Char}(\mathbb{F}) \neq 2, 3$) -/

/-- Unconditional non-degenerate witness for Theorem 1 (`classification_char_ne_two_three`)
over `ℚ` realized by `StructConst2Alg (matA3 (0 : ℚ) 0 (-1))`. -/
theorem witness_classification_char_ne_two_three :
    let A := StructConst2Alg (matA3 (0 : ℚ) 0 (-1))
    (2 : ℚ) ≠ 0 ∧ (3 : ℚ) ≠ 0 ∧ Module.finrank ℚ A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧ IsCurled ℚ A ∧ IsZeropotent A ∧
    ∃ c : CatalogChar0 ℚ, Nonempty (NonUnitalAlgEquiv ℚ A (StructConst2Alg c.matrix)) := by
  intro A
  obtain ⟨h2, h3, _, hdim, hnontriv, hendo, hcurled, hzero⟩ := witness_hyps_rat
  exact ⟨h2, h3, hdim, hnontriv, hendo, hcurled, hzero,
    (classification_char_ne_two_three h2 h3 A hdim hnontriv).1⟩

/-- Unconditional non-degenerate witness for Theorem 4
(`classification_endoCommutative_char_ne_two_three`) over `ℚ`. -/
theorem witness_classification_endoCommutative_char_ne_two_three :
    let A := StructConst2Alg (matA3 (0 : ℚ) 0 (-1))
    (2 : ℚ) ≠ 0 ∧ (3 : ℚ) ≠ 0 ∧ Module.finrank ℚ A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧ IsCurled ℚ A ∧ IsZeropotent A ∧
    ∃ e : EndoCatalogChar0 ℚ, Nonempty (NonUnitalAlgEquiv ℚ A (StructConst2Alg e.matrix)) := by
  intro A
  obtain ⟨h2, h3, _, hdim, hnontriv, hendo, hcurled, hzero⟩ := witness_hyps_rat
  exact ⟨h2, h3, hdim, hnontriv, hendo, hcurled, hzero,
    (classification_endoCommutative_char_ne_two_three h2 h3 A hdim hnontriv).1.mp hendo⟩

/-- Unconditional non-degenerate witness for Theorem 7 (`classification_curled_char_ne_two_three`)
over `ℚ`. -/
theorem witness_classification_curled_char_ne_two_three :
    let A := StructConst2Alg (matA3 (0 : ℚ) 0 (-1))
    (2 : ℚ) ≠ 0 ∧ (3 : ℚ) ≠ 0 ∧ Module.finrank ℚ A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧ IsCurled ℚ A ∧ IsZeropotent A ∧
    ∃! c : CurledCatalogChar0 ℚ, Nonempty (NonUnitalAlgEquiv ℚ A (StructConst2Alg c.matrix)) := by
  intro A
  obtain ⟨h2, h3, _, hdim, hnontriv, hendo, hcurled, hzero⟩ := witness_hyps_rat
  exact ⟨h2, h3, hdim, hnontriv, hendo, hcurled, hzero,
    (classification_curled_char_ne_two_three h2 h3 A hdim hnontriv).1.mp hcurled⟩

/-- Unconditional non-degenerate witness for Theorem 11
(`classification_endoCommutative_curled_char_ne_two_three`) over `ℚ`. -/
theorem witness_classification_endoCommutative_curled_char_ne_two_three :
    let A := StructConst2Alg (matA3 (0 : ℚ) 0 (-1))
    (2 : ℚ) ≠ 0 ∧ (3 : ℚ) ≠ 0 ∧ Module.finrank ℚ A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧ IsCurled ℚ A ∧ IsZeropotent A ∧
    ∃! c : EndoCurledCatalogChar0 ℚ,
      Nonempty (NonUnitalAlgEquiv ℚ A (StructConst2Alg c.matrix)) := by
  intro A
  obtain ⟨h2, h3, _, hdim, hnontriv, hendo, hcurled, hzero⟩ := witness_hyps_rat
  exact ⟨h2, h3, hdim, hnontriv, hendo, hcurled, hzero,
    (classification_endoCommutative_curled_char_ne_two_three h2 h3 A hdim hnontriv).1.mp
      ⟨hendo, hcurled⟩⟩

/-- Non-degenerate witness for Lemma 1 (`\label{ECA}`, Eq. `(2.2)`,
`isEndoCommutative_iff_msc_kronecker`) over `ℚ` realized by
`StructConst2Alg (matA3 (2 : ℚ)⁻¹ 1 (-(2 : ℚ)⁻¹))`. -/
theorem witness_lemma1_msc_kronecker :
    let A := StructConst2Alg (matA3 (2 : ℚ)⁻¹ 1 (-(2 : ℚ)⁻¹))
    let b := structConst2Alg_basis (matA3 (2 : ℚ)⁻¹ 1 (-(2 : ℚ)⁻¹))
    Module.finrank ℚ A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧ IsEndoCommutative A ∧
      (∀ x y : Matrix (Fin 2) Unit ℚ,
        msc b * (msc b ⊗ₖ msc b) *
          ((x ⊗ₖ x) ⊗ₖ (y ⊗ₖ y) - (x ⊗ₖ y) ⊗ₖ (x ⊗ₖ y)) = 0) := by
  intro A b
  have hdim : Module.finrank ℚ A = 2 := finrank_structConst2Alg _
  have hnontriv : ∃ x y : A, x * y ≠ 0 :=
    (EndoCatalogChar0.a3NegHalf (1 : ℚ) one_ne_zero).nontrivialMul
  have hendo : IsEndoCommutative A :=
    (EndoCatalogChar0.a3NegHalf (1 : ℚ) one_ne_zero).isEndoCommutative (by norm_num)
  exact ⟨hdim, hnontriv, hendo, (isEndoCommutative_iff_msc_kronecker b).mp hendo⟩

/-- Non-degenerate witness for Eq. `(2.3)` (`\label{C}`, `isCurled_iff_msc_kronecker`) over `ℚ`
realized by the non-zeropotent curled algebra `StructConst2Alg (matA3 (1 : ℚ) 0 1)`. -/
theorem witness_eq2_3_curled_msc :
    let A := StructConst2Alg (matA3 (1 : ℚ) 0 1)
    let b := structConst2Alg_basis (matA3 (1 : ℚ) 0 1)
    Module.finrank ℚ A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧ IsCurled ℚ A ∧ ¬ IsZeropotent A ∧
      (∀ x : Matrix (Fin 2) Unit ℚ,
        ∃ r : ℚ, (msc b * (x ⊗ₖ x)).submatrix id (fun _ ↦ ((), ())) - r • x = 0) := by
  intro A b
  have hdim : Module.finrank ℚ A = 2 := finrank_structConst2Alg _
  have hnontriv : ∃ x y : A, x * y ≠ 0 := by
    refine (StructConst2Alg.nontrivialMul_iff (M := matA3 (1 : ℚ) 0 1)).mpr fun h ↦ ?_
    have h1 := congrArg StructConst2.a₁ h
    simp [matA3_eq] at h1
  have hcurled : IsCurled ℚ A := by
    have hc : ∃ c : ℚ, c ≠ 0 ∧ c ≠ 1 := ⟨2, by norm_num, by norm_num⟩
    rw [StructConst2Alg.isCurled_iff_of_exists_ne_zero_one hc, matA3_eq]
    norm_num
  have hnotzero : ¬ IsZeropotent A := by
    rw [StructConst2Alg.isZeropotent_iff, matA3_eq]
    norm_num
  exact ⟨hdim, hnontriv, hcurled, hnotzero, (isCurled_iff_msc_kronecker b).mp hcurled⟩

/-- Non-degenerate witness over `ℚ` realizing the `a3NegHalf` ($A_3(1/2, 1, -1/2)$) branch of
Theorem 4 (`classification_endoCommutative_char_ne_two_three`). -/
theorem witness_theorem4_a3NegHalf :
    let A := StructConst2Alg (matA3 (2 : ℚ)⁻¹ 1 (-(2 : ℚ)⁻¹))
    (2 : ℚ) ≠ 0 ∧ (3 : ℚ) ≠ 0 ∧ Module.finrank ℚ A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧
    Nonempty (NonUnitalAlgEquiv ℚ A
      (StructConst2Alg (EndoCatalogChar0.a3NegHalf (1 : ℚ) one_ne_zero).matrix)) := by
  intro A
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have h3 : (3 : ℚ) ≠ 0 := by norm_num
  have hdim : Module.finrank ℚ A = 2 := finrank_structConst2Alg _
  have hnontriv : ∃ x y : A, x * y ≠ 0 :=
    (EndoCatalogChar0.a3NegHalf (1 : ℚ) one_ne_zero).nontrivialMul
  have hiso : Nonempty (NonUnitalAlgEquiv ℚ A
      (StructConst2Alg (EndoCatalogChar0.a3NegHalf (1 : ℚ) one_ne_zero).matrix)) :=
    ⟨NonUnitalAlgEquiv.refl ℚ _⟩
  have : FiniteDimensional ℚ A :=
    Module.Finite.equiv
      (StructConst2Alg.linearEquiv (R := ℚ) (M := matA3 (2 : ℚ)⁻¹ 1 (-(2 : ℚ)⁻¹)))
  have hendo : IsEndoCommutative A :=
    (classification_endoCommutative_char_ne_two_three h2 h3 A hdim hnontriv).1.mpr
      ⟨EndoCatalogChar0.a3NegHalf (1 : ℚ) one_ne_zero, hiso⟩
  exact ⟨h2, h3, hdim, hnontriv, hendo, hiso⟩

/-- Non-degenerate witness over `ℚ` instantiating `theorem4_alpha4_scaling_equiv` at
`α₄ = 1` and `a = 2` (so `a ^ 2 * α₄ = 4 ≠ 1`) for $A_3(1/2, \alpha_4, 1/2)$,
$A_3(1/2, \alpha_4, -1/2)$, and $A_7(1/2, \alpha_4)$. -/
theorem witness_theorem4_alpha4_scaling :
    (1 : ℚ) ≠ 4 ∧ (4 : ℚ) = (2 : ℚ) ^ 2 * 1 ∧
    Nonempty (NonUnitalAlgEquiv ℚ
      (StructConst2Alg (matA3 (2 : ℚ)⁻¹ 1 (2 : ℚ)⁻¹))
      (StructConst2Alg (matA3 (2 : ℚ)⁻¹ 4 (2 : ℚ)⁻¹))) ∧
    Nonempty (NonUnitalAlgEquiv ℚ
      (StructConst2Alg (matA3 (2 : ℚ)⁻¹ 1 (-(2 : ℚ)⁻¹)))
      (StructConst2Alg (matA3 (2 : ℚ)⁻¹ 4 (-(2 : ℚ)⁻¹)))) ∧
    Nonempty (NonUnitalAlgEquiv ℚ
      (StructConst2Alg (matA7 (2 : ℚ)⁻¹ 1))
      (StructConst2Alg (matA7 (2 : ℚ)⁻¹ 4))) := by
  have h14 : (1 : ℚ) ≠ 4 := by norm_num
  have h4 : (4 : ℚ) = (2 : ℚ) ^ 2 * 1 := by norm_num
  obtain ⟨h3pos, h3neg, h7⟩ := theorem4_alpha4_scaling_equiv (1 : ℚ) 2 (by norm_num)
  rw [← h4] at h3pos h3neg h7
  exact ⟨h14, h4, h3pos, h3neg, h7⟩

/-! ### 2. Witnesses over `ZMod 2` ($\mathrm{Char}(\mathbb{F}) = 2$, $\mathbb{F} = \mathbb{Z}_2$) -/

/-- Unconditional non-degenerate witness for Theorem 2 (`classification_char_eq_two`)
over `ZMod 2` realized by `StructConst2Alg (matA3_2 (0 : ZMod 2) 0 1)`. -/
theorem witness_classification_char_eq_two :
    let A := StructConst2Alg (matA3_2 (0 : ZMod 2) 0 1)
    (2 : ZMod 2) = 0 ∧ Module.finrank (ZMod 2) A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧ IsCurled (ZMod 2) A ∧ IsZeropotent A ∧
    ∃ c : CatalogChar2 (ZMod 2),
      Nonempty (NonUnitalAlgEquiv (ZMod 2) A (StructConst2Alg c.matrix)) := by
  intro A
  obtain ⟨h2, _, hdim, hnontriv, hendo, hcurled, hzero⟩ := witness_hyps_zmod2
  exact ⟨h2, hdim, hnontriv, hendo, hcurled, hzero,
    (classification_char_eq_two h2 A hdim hnontriv).1⟩

/-- Unconditional non-degenerate witness for Theorem 5
(`classification_endoCommutative_char_eq_two`) over `ZMod 2`. -/
theorem witness_classification_endoCommutative_char_eq_two :
    let A := StructConst2Alg (matA3_2 (0 : ZMod 2) 0 1)
    (2 : ZMod 2) = 0 ∧ Module.finrank (ZMod 2) A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧ IsCurled (ZMod 2) A ∧ IsZeropotent A ∧
    ∃ e : EndoCatalogChar2 (ZMod 2),
      Nonempty (NonUnitalAlgEquiv (ZMod 2) A (StructConst2Alg e.matrix)) := by
  intro A
  obtain ⟨h2, _, hdim, hnontriv, hendo, hcurled, hzero⟩ := witness_hyps_zmod2
  exact ⟨h2, hdim, hnontriv, hendo, hcurled, hzero,
    (classification_endoCommutative_char_eq_two h2 A hdim hnontriv).1.mp hendo⟩

/-- Unconditional non-degenerate witness for Corollary 1
(`classification_endoCommutative_zmod2`) over `ZMod 2`. -/
theorem witness_classification_endoCommutative_zmod2 :
    let A := StructConst2Alg (matA3_2 (0 : ZMod 2) 0 1)
    Module.finrank (ZMod 2) A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧ IsCurled (ZMod 2) A ∧ IsZeropotent A ∧
    ∃! e : EndoCatalogZMod2,
      Nonempty (NonUnitalAlgEquiv (ZMod 2) A (StructConst2Alg e.matrix)) := by
  intro A
  obtain ⟨_, _, hdim, hnontriv, hendo, hcurled, hzero⟩ := witness_hyps_zmod2
  exact ⟨hdim, hnontriv, hendo, hcurled, hzero,
    (classification_endoCommutative_zmod2 A hdim hnontriv).mp hendo⟩

/-- Unconditional non-degenerate witness for Theorem 9 (`classification_curled_zmod2`)
over `ZMod 2`. -/
theorem witness_classification_curled_zmod2 :
    let A := StructConst2Alg (matA3_2 (0 : ZMod 2) 0 1)
    Module.finrank (ZMod 2) A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧ IsCurled (ZMod 2) A ∧ IsZeropotent A ∧
    ∃! c : CurledCatalogZMod2,
      Nonempty (NonUnitalAlgEquiv (ZMod 2) A (StructConst2Alg c.matrix)) := by
  intro A
  obtain ⟨_, _, hdim, hnontriv, hendo, hcurled, hzero⟩ := witness_hyps_zmod2
  exact ⟨hdim, hnontriv, hendo, hcurled, hzero,
    (classification_curled_zmod2 A hdim hnontriv).1.mp hcurled⟩

/-- Unconditional non-degenerate witness for Theorem 13
(`classification_endoCommutative_curled_zmod2`) over `ZMod 2`. -/
theorem witness_classification_endoCommutative_curled_zmod2 :
    let A := StructConst2Alg (matA3_2 (0 : ZMod 2) 0 1)
    Module.finrank (ZMod 2) A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧ IsCurled (ZMod 2) A ∧ IsZeropotent A ∧
    ∃! c : EndoCurledCatalogZMod2,
      Nonempty (NonUnitalAlgEquiv (ZMod 2) A (StructConst2Alg c.matrix)) := by
  intro A
  obtain ⟨_, _, hdim, hnontriv, hendo, hcurled, hzero⟩ := witness_hyps_zmod2
  exact ⟨hdim, hnontriv, hendo, hcurled, hzero,
    (classification_endoCommutative_curled_zmod2 A hdim hnontriv).1.mp ⟨hendo, hcurled⟩⟩

/-! ### 3. Witnesses over `GaloisField 2 2` ($\mathrm{Char}(\mathbb{F}) = 2$,
$\mathbb{F} \not\simeq \mathbb{Z}_2$) -/

/-- Unconditional non-degenerate witness for Theorem 8
(`classification_curled_char_eq_two_ne_zmod2`) over `GaloisField 2 2`
realized by `StructConst2Alg (matA3_2 (0 : GaloisField 2 2) 0 1)`. -/
theorem witness_classification_curled_char_eq_two_ne_zmod2 :
    let A := StructConst2Alg (matA3_2 (0 : GaloisField 2 2) 0 1)
    (2 : GaloisField 2 2) = 0 ∧ (∃ c : GaloisField 2 2, c ≠ 0 ∧ c ≠ 1) ∧
    Module.finrank (GaloisField 2 2) A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧ IsCurled (GaloisField 2 2) A ∧ IsZeropotent A ∧
    ∃! c : CurledCatalogChar2 (GaloisField 2 2),
      Nonempty (NonUnitalAlgEquiv (GaloisField 2 2) A (StructConst2Alg c.matrix)) := by
  intro A
  obtain ⟨h2, hc, _, hdim, hnontriv, hendo, hcurled, hzero⟩ := witness_hyps_gf4
  exact ⟨h2, hc, hdim, hnontriv, hendo, hcurled, hzero,
    (classification_curled_char_eq_two_ne_zmod2 h2 hc A hdim hnontriv).1.mp hcurled⟩

/-- Unconditional non-degenerate witness for Theorem 12
(`classification_endoCommutative_curled_char_eq_two_ne_zmod2`) over `GaloisField 2 2`. -/
theorem witness_classification_endoCommutative_curled_char_eq_two_ne_zmod2 :
    let A := StructConst2Alg (matA3_2 (0 : GaloisField 2 2) 0 1)
    (2 : GaloisField 2 2) = 0 ∧ (∃ c : GaloisField 2 2, c ≠ 0 ∧ c ≠ 1) ∧
    Module.finrank (GaloisField 2 2) A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧ IsCurled (GaloisField 2 2) A ∧ IsZeropotent A ∧
    ∃! c : EndoCurledCatalogChar2 (GaloisField 2 2),
      Nonempty (NonUnitalAlgEquiv (GaloisField 2 2) A (StructConst2Alg c.matrix)) := by
  intro A
  obtain ⟨h2, hc, _, hdim, hnontriv, hendo, hcurled, hzero⟩ := witness_hyps_gf4
  exact ⟨h2, hc, hdim, hnontriv, hendo, hcurled, hzero,
    (classification_endoCommutative_curled_char_eq_two_ne_zmod2 h2 hc A hdim hnontriv).1.mp
      ⟨hendo, hcurled⟩⟩

/-- Concrete non-vacuous counterexample over `GaloisField 2 2` instantiating
`counterexample_theorem5_a4Zero`: there exists `α₁ ∈ GaloisField 2 2` with `α₁ ≠ 0` and `α₁ ≠ 1`
such that the two-dimensional non-trivial algebra `StructConst2Alg (matA4_2 α₁ 0 0)` fails to be
endo-commutative. -/
theorem witness_counterexample_theorem5_a4Zero :
    ∃ α₁ : GaloisField 2 2, α₁ ≠ 0 ∧ α₁ ≠ 1 ∧
      Module.finrank (GaloisField 2 2) (StructConst2Alg (matA4_2 α₁ 0 0)) = 2 ∧
      (∃ x y : StructConst2Alg (matA4_2 α₁ 0 0), x * y ≠ 0) ∧
      ¬ IsEndoCommutative (StructConst2Alg (matA4_2 α₁ 0 0)) := by
  have h2 : (2 : GaloisField 2 2) = 0 := by
    simpa using CharP.cast_eq_zero (GaloisField 2 2) 2
  obtain ⟨α₁, hα₁0, hα₁1⟩ := exists_ne_zero_one_gf4
  refine ⟨α₁, hα₁0, hα₁1, finrank_structConst2Alg _, ?_,
    counterexample_theorem5_a4Zero h2 hα₁0 hα₁1 0⟩
  exact (CatalogChar2.a4 α₁ 0 0).nontrivialMul

/-! ### 4. Witnesses over `ZMod 3` ($\mathrm{Char}(\mathbb{F}) = 3$) -/

/-- Unconditional non-degenerate witness for Theorem 3 (`classification_char_eq_three`)
over `ZMod 3` realized by `StructConst2Alg (matA3_3 (0 : ZMod 3) 0 (-1))`. -/
theorem witness_classification_char_eq_three :
    let A := StructConst2Alg (matA3_3 (0 : ZMod 3) 0 (-1))
    (3 : ZMod 3) = 0 ∧ Module.finrank (ZMod 3) A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧ IsCurled (ZMod 3) A ∧ IsZeropotent A ∧
    ∃ c : CatalogChar3 (ZMod 3),
      Nonempty (NonUnitalAlgEquiv (ZMod 3) A (StructConst2Alg c.matrix)) := by
  intro A
  obtain ⟨h3, _, hdim, hnontriv, hendo, hcurled, hzero⟩ := witness_hyps_zmod3
  exact ⟨h3, hdim, hnontriv, hendo, hcurled, hzero,
    (classification_char_eq_three h3 A hdim hnontriv).1⟩

/-- Unconditional non-degenerate witness for Theorem 6
(`classification_endoCommutative_char_eq_three`) over `ZMod 3`. -/
theorem witness_classification_endoCommutative_char_eq_three :
    let A := StructConst2Alg (matA3_3 (0 : ZMod 3) 0 (-1))
    (3 : ZMod 3) = 0 ∧ Module.finrank (ZMod 3) A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧ IsCurled (ZMod 3) A ∧ IsZeropotent A ∧
    ∃ e : EndoCatalogChar3 (ZMod 3),
      Nonempty (NonUnitalAlgEquiv (ZMod 3) A (StructConst2Alg e.matrix)) := by
  intro A
  obtain ⟨h3, _, hdim, hnontriv, hendo, hcurled, hzero⟩ := witness_hyps_zmod3
  exact ⟨h3, hdim, hnontriv, hendo, hcurled, hzero,
    (classification_endoCommutative_char_eq_three h3 A hdim hnontriv).1.mp hendo⟩

/-- Unconditional non-degenerate witness for Theorem 10 (`classification_curled_char_eq_three`)
over `ZMod 3`. -/
theorem witness_classification_curled_char_eq_three :
    let A := StructConst2Alg (matA3_3 (0 : ZMod 3) 0 (-1))
    (3 : ZMod 3) = 0 ∧ Module.finrank (ZMod 3) A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧ IsCurled (ZMod 3) A ∧ IsZeropotent A ∧
    ∃! c : CurledCatalogChar3 (ZMod 3),
      Nonempty (NonUnitalAlgEquiv (ZMod 3) A (StructConst2Alg c.matrix)) := by
  intro A
  obtain ⟨h3, _, hdim, hnontriv, hendo, hcurled, hzero⟩ := witness_hyps_zmod3
  exact ⟨h3, hdim, hnontriv, hendo, hcurled, hzero,
    (classification_curled_char_eq_three h3 A hdim hnontriv).1.mp hcurled⟩

/-- Unconditional non-degenerate witness for Theorem 14
(`classification_endoCommutative_curled_char_eq_three`) over `ZMod 3`. -/
theorem witness_classification_endoCommutative_curled_char_eq_three :
    let A := StructConst2Alg (matA3_3 (0 : ZMod 3) 0 (-1))
    (3 : ZMod 3) = 0 ∧ Module.finrank (ZMod 3) A = 2 ∧ (∃ x y : A, x * y ≠ 0) ∧
    IsEndoCommutative A ∧ IsCurled (ZMod 3) A ∧ IsZeropotent A ∧
    ∃! c : EndoCurledCatalogChar3 (ZMod 3),
      Nonempty (NonUnitalAlgEquiv (ZMod 3) A (StructConst2Alg c.matrix)) := by
  intro A
  obtain ⟨h3, _, hdim, hnontriv, hendo, hcurled, hzero⟩ := witness_hyps_zmod3
  exact ⟨h3, hdim, hnontriv, hendo, hcurled, hzero,
    (classification_endoCommutative_curled_char_eq_three h3 A hdim hnontriv).1.mp
      ⟨hendo, hcurled⟩⟩

end Papers.arxiv_2304_00491
