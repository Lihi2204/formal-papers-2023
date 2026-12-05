module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrii Dmytryshyn, "Versal deformations: A
   tool of linear algebra", arXiv:2312.14910 (v1), https://arxiv.org/abs/2312.14910v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14910.JordanVersal

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Bundle Codimension via Miniversal Deformations

Codimension of similarity orbits and matrix bundles in `Matrix (Fin n) (Fin n) ℂ` computed via
miniversal deformations, natural-number subtraction non-truncation bounds, vanishing contribution
of eigenvalues of algebraic multiplicity one, and the parametric family
`A_q = J_3(λ₁) ⊕ J_1(λ₂) ⊕ ⋯ ⊕ J_1(λ_q)` of constant bundle codimension `2` and strictly
increasing bundle dimension `(q + 2)^2 - 2`.

## Main declarations

* `Papers.arxiv_2312_14910.orbitCodim`, `orbitCodim_def`,
  `orbitCodim_eq_finrank_commutantSubmodule`, `orbitCodim_eq_miniversal_params`,
  `orbitCodim_conj`: similarity-orbit codimension `n ^ 2 - dim_ℂ T(A)`.
* `finrank_orbitTangentSpace_le_sq`, `card_distinctEigenvalues_le_finrank_commutantSubmodule`,
  `card_distinctEigenvalues_le_orbitCodim`, `bundleCodim`, `bundleCodim_def`,
  `bundleCodim_eq_orbitCodim_sub`, `bundleCodim_eq_finrank_commutant_sub`,
  `bundleCodim_eq_miniversal_params_sub`, `bundleCodim_le_sq`: bundle codimension formula
  `codim(ℬ(A)) = codim(𝒪(A)) - #distinctEigenvalues(A)` and exact non-truncation bounds.
* `bundleCodim_toMatrix_eq`, `bundleCodim_conj`, `bundleCodim_invariant_of_mem_jordanBundle`,
  `bundleCodim_summand_eq_zero_of_algMult_one`: closed Jordan block-size formula, bundle
  invariance, and zero contribution of eigenvalues of algebraic multiplicity `1`.
* `example32JordanForm`, `finrank_arnoldSubmodule_example32JordanForm`,
  `card_distinctEigenvalues_example32JordanForm`, `bundleCodim_example32JordanForm`,
  `example32_bundleDim_ne_of_ne`, `example32_bundle_codim_and_dim`: verification that `A_q`
  (`q ≥ 1`) has `q + 2` miniversal parameters, `q` distinct eigenvalues, constant bundle
  codimension `2`, and pairwise distinct bundle dimensions `(q + 2)^2 - 2`.

## Source correspondence

In `MinDef_Andrii.tex` (`arXiv:2312.14910v1`):

* Section 3, lines 850–867: `orbitCodim`,
  `orbitCodim_eq_finrank_commutantSubmodule`, `orbitCodim_eq_miniversal_params`, `orbitCodim_conj`.
* Section 3, Equation (3.1) (`\label{buncod}`, lines 869–877):
  `bundleCodim`, `card_distinctEigenvalues_le_orbitCodim`, `bundleCodim_eq_finrank_commutant_sub`,
  `bundleCodim_eq_miniversal_params_sub`, `bundleCodim_toMatrix_eq`,
  `bundleCodim_invariant_of_mem_jordanBundle`, `bundleCodim_summand_eq_zero_of_algMult_one`.
* Section 3, Example 3.2 (`\label{cobumd}`, lines 878–896): `example32JordanForm`,
  `finrank_arnoldSubmodule_example32JordanForm`, `card_distinctEigenvalues_example32JordanForm`,
  `bundleCodim_example32JordanForm`, `example32_bundleDim_ne_of_ne`,
  `example32_bundle_codim_and_dim`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Finset Matrix

namespace Papers.arxiv_2312_14910

/-! ### Orbit and Bundle Codimension Formulas and Multiplicity-One Vanishing -/

section BundleCodimension

/-- The codimension `codim(𝒪(A)) = n ^ 2 - dim_ℂ T(A)` of `similarityOrbit A` in
`Matrix (Fin n) (Fin n) ℂ`. -/
def orbitCodim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℕ :=
  n ^ 2 - Module.finrank ℂ (orbitTangentSpace A)

/-- Definitional unfolding of `orbitCodim`. -/
theorem orbitCodim_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    orbitCodim A = n ^ 2 - Module.finrank ℂ (orbitTangentSpace A) := by
  rw [orbitCodim]

/-- The dimension of `orbitTangentSpace A` never exceeds the ambient dimension `n ^ 2`. -/
theorem finrank_orbitTangentSpace_le_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ (orbitTangentSpace A) ≤ n ^ 2 := by
  have h := finrank_orbitTangentSpace_add_finrank_commutantSubmodule A
  omega

/-- The codimension `orbitCodim A` equals `dim_ℂ Z(A)` (`Module.finrank ℂ (commutantSubmodule A)`).
-/
theorem orbitCodim_eq_finrank_commutantSubmodule {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    orbitCodim A = Module.finrank ℂ (commutantSubmodule A) := by
  rw [orbitCodim_def, sub_finrank_orbitTangentSpace_eq_finrank_commutantSubmodule]

/-- For every miniversal `k`-parameter deformation `𝒜` of `A`, `orbitCodim A = k`. -/
theorem orbitCodim_eq_miniversal_params {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {𝒜 : Deformation A k} (h𝒜 : 𝒜.IsMiniversal) :
    orbitCodim A = k := by
  rw [orbitCodim_def, ((Deformation.isMiniversal_iff 𝒜).mp h𝒜).2]

/-- Conjugation by `S ∈ GL (Fin n) ℂ` preserves `orbitCodim`. -/
theorem orbitCodim_conj {n : ℕ} (S : GL (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    orbitCodim (((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * A *
      (S : Matrix (Fin n) (Fin n) ℂ)) = orbitCodim A := by
  let φ : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun X := ((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * X *
        (S : Matrix (Fin n) (Fin n) ℂ)
      invFun Y := (S : Matrix (Fin n) (Fin n) ℂ) * Y *
        ((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      left_inv X := by simp [Matrix.mul_assoc]
      right_inv Y := by simp [Matrix.mul_assoc]
      map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' c X := by simp }
  have hmap :
      Submodule.map φ.toLinearMap (commutantSubmodule A) =
        commutantSubmodule (((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * A *
          (S : Matrix (Fin n) (Fin n) ℂ)) := by
    ext Y
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_commutantSubmodule_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨X, hX, rfl⟩
      change (((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * X *
          (S : Matrix (Fin n) (Fin n) ℂ)) *
          (((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * A *
            (S : Matrix (Fin n) (Fin n) ℂ)) =
        (((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * A *
          (S : Matrix (Fin n) (Fin n) ℂ)) *
          (((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * X *
            (S : Matrix (Fin n) (Fin n) ℂ))
      have hXA : X * A = A * X := hX
      calc
        (((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * X * (S : Matrix (Fin n) (Fin n) ℂ)) *
            (((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * A *
              (S : Matrix (Fin n) (Fin n) ℂ))
            = ((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * (X * A) *
                (S : Matrix (Fin n) (Fin n) ℂ) := by simp [Matrix.mul_assoc]
        _ = ((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * (A * X) *
                (S : Matrix (Fin n) (Fin n) ℂ) := by rw [hXA]
        _ = (((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * A *
              (S : Matrix (Fin n) (Fin n) ℂ)) *
              (((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * X *
                (S : Matrix (Fin n) (Fin n) ℂ)) := by simp [Matrix.mul_assoc]
    · intro hY
      refine ⟨φ.symm Y, ?_, φ.apply_symm_apply Y⟩
      change ((S : Matrix (Fin n) (Fin n) ℂ) * Y *
          ((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) * A =
        A * ((S : Matrix (Fin n) (Fin n) ℂ) * Y *
          ((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))
      calc
        ((S : Matrix (Fin n) (Fin n) ℂ) * Y *
            ((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) * A
            = (S : Matrix (Fin n) (Fin n) ℂ) *
                (Y * (((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * A *
                  (S : Matrix (Fin n) (Fin n) ℂ))) *
                ((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
              simp [Matrix.mul_assoc]
        _ = (S : Matrix (Fin n) (Fin n) ℂ) *
                ((((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * A *
                  (S : Matrix (Fin n) (Fin n) ℂ)) * Y) *
                ((S⁻¹ : GL (Fin n) (ℂ)) : Matrix (Fin n) (Fin n) ℂ) := by rw [hY]
        _ = A * ((S : Matrix (Fin n) (Fin n) ℂ) * Y *
              ((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) := by
              simp [Matrix.mul_assoc]
  rw [orbitCodim_eq_finrank_commutantSubmodule, orbitCodim_eq_finrank_commutantSubmodule,
    ← hmap, LinearEquiv.finrank_map_eq]

/-- The number of distinct eigenvalues of `A` never exceeds `dim_ℂ Z(A)`. -/
theorem card_distinctEigenvalues_le_finrank_commutantSubmodule {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    A.distinctEigenvalues.card ≤ Module.finrank ℂ (commutantSubmodule A) := by
  obtain ⟨J, S, hS⟩ := exists_units_conj_jordanForm_complex A
  have heig : A.distinctEigenvalues.card = J.r := by
    rw [← card_distinctEigenvalues_toMatrix J, ← hS, distinctEigenvalues_conj]
  have hcomm : Module.finrank ℂ (commutantSubmodule A) =
      Module.finrank ℂ J.arnoldSubmodule := by
    rw [← orbitCodim_eq_finrank_commutantSubmodule, ← orbitCodim_conj S A, hS,
      orbitCodim_eq_finrank_commutantSubmodule,
      (finrank_arnoldToeplitzSubmodule_eq_finrank_commutantSubmodule J).2]
  rw [heig, hcomm, J.finrank_arnoldSubmodule]
  have hge (i : Fin J.r) :
      1 ≤ ∑ p : Fin (J.numBlocks i), ∑ q : Fin (J.numBlocks i),
        min (J.blockSize i p) (J.blockSize i q) := by
    let j0 : Fin (J.numBlocks i) := ⟨0, J.numBlocks_pos i⟩
    have h0 : 1 ≤ min (J.blockSize i j0) (J.blockSize i j0) := by
      rw [min_self]; exact J.blockSize_pos i j0
    have h1 : min (J.blockSize i j0) (J.blockSize i j0) ≤
        ∑ q : Fin (J.numBlocks i), min (J.blockSize i j0) (J.blockSize i q) :=
      Finset.single_le_sum (f := fun q ↦ min (J.blockSize i j0) (J.blockSize i q))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j0)
    have h2 : (∑ q : Fin (J.numBlocks i), min (J.blockSize i j0) (J.blockSize i q)) ≤
        ∑ p : Fin (J.numBlocks i), ∑ q : Fin (J.numBlocks i),
          min (J.blockSize i p) (J.blockSize i q) :=
      Finset.single_le_sum
        (f := fun p ↦ ∑ q : Fin (J.numBlocks i), min (J.blockSize i p) (J.blockSize i q))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j0)
    exact le_trans h0 (le_trans h1 h2)
  calc
    J.r = ∑ _ : Fin J.r, 1 := by simp
    _ ≤ ∑ i : Fin J.r, ∑ p : Fin (J.numBlocks i), ∑ q : Fin (J.numBlocks i),
          min (J.blockSize i p) (J.blockSize i q) := Finset.sum_le_sum fun i _ ↦ hge i

/-- `A.distinctEigenvalues.card ≤ orbitCodim A` holds for every square complex matrix `A`,
guaranteeing that `bundleCodim A` never truncates at zero. -/
theorem card_distinctEigenvalues_le_orbitCodim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.distinctEigenvalues.card ≤ orbitCodim A := by
  rw [orbitCodim_eq_finrank_commutantSubmodule]
  exact card_distinctEigenvalues_le_finrank_commutantSubmodule A

/-- The codimension `codim(ℬ(A)) = codim(𝒪(A)) - #{distinct eigenvalues of A}` of the Jordan
bundle `jordanBundle A` in `Matrix (Fin n) (Fin n) ℂ`. -/
def bundleCodim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℕ :=
  n ^ 2 - Module.finrank ℂ (orbitTangentSpace A) - A.distinctEigenvalues.card

/-- Definitional unfolding of `bundleCodim`. -/
theorem bundleCodim_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    bundleCodim A =
      n ^ 2 - Module.finrank ℂ (orbitTangentSpace A) - A.distinctEigenvalues.card := by
  rw [bundleCodim]

/-- `bundleCodim A` equals `orbitCodim A - A.distinctEigenvalues.card`. -/
theorem bundleCodim_eq_orbitCodim_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    bundleCodim A = orbitCodim A - A.distinctEigenvalues.card := by
  rw [bundleCodim_def, orbitCodim_def]

/-- `bundleCodim A` never exceeds the ambient matrix space dimension `n ^ 2`. -/
theorem bundleCodim_le_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    bundleCodim A ≤ n ^ 2 := by
  rw [bundleCodim_def]; omega

/-- Bundle codimension equals `dim_ℂ Z(A) - #{distinct eigenvalues of A}`. -/
theorem bundleCodim_eq_finrank_commutant_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    bundleCodim A = Module.finrank ℂ (commutantSubmodule A) - A.distinctEigenvalues.card := by
  rw [bundleCodim_def, sub_finrank_orbitTangentSpace_eq_finrank_commutantSubmodule]

/-- **Bundle codimension via miniversal deformations.** If `𝒜 : Deformation A k` is miniversal,
then `bundleCodim A = k - A.distinctEigenvalues.card`. -/
theorem bundleCodim_eq_miniversal_params_sub {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {𝒜 : Deformation A k} (h𝒜 : 𝒜.IsMiniversal) :
    bundleCodim A = k - A.distinctEigenvalues.card := by
  rw [bundleCodim_def, ((Deformation.isMiniversal_iff 𝒜).mp h𝒜).2]

/-- Closed Jordan block-size formula for `bundleCodim J.toMatrix`: each distinct eigenvalue `i`
contributes `(∑ j, (2 * j + 1) * J.blockSize i j) - 1`. -/
theorem bundleCodim_toMatrix_eq {n : ℕ} (J : JordanForm ℂ n) :
    bundleCodim J.toMatrix =
      ∑ i : Fin J.r, ((∑ j : Fin (J.numBlocks i), (2 * (j : ℕ) + 1) * J.blockSize i j) - 1) := by
  have hcodim : bundleCodim J.toMatrix = Module.finrank ℂ J.arnoldSubmodule - J.r := by
    rw [bundleCodim_eq_miniversal_params_sub (isMiniversal_arnoldDeformation J),
      card_distinctEigenvalues_toMatrix]
  have hge (i : Fin J.r) :
      1 ≤ ∑ j : Fin (J.numBlocks i), (2 * (j : ℕ) + 1) * J.blockSize i j := by
    let j0 : Fin (J.numBlocks i) := ⟨0, J.numBlocks_pos i⟩
    have h0 : 1 ≤ (2 * (j0 : ℕ) + 1) * J.blockSize i j0 := by
      have hb := J.blockSize_pos i j0
      simp only [j0, mul_zero, zero_add, one_mul]; exact hb
    exact le_trans h0 (Finset.single_le_sum
      (f := fun j : Fin (J.numBlocks i) ↦ (2 * (j : ℕ) + 1) * J.blockSize i j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j0))
  rw [hcodim, J.finrank_arnoldSubmodule]
  simp_rw [J.sum_min_blockSize_eq_sum_odd_mul]
  have hJr : J.r = ∑ _ : Fin J.r, 1 := by simp
  have hsum_add :
      (∑ i : Fin J.r,
        ((∑ j : Fin (J.numBlocks i), (2 * (j : ℕ) + 1) * J.blockSize i j) - 1)) + J.r =
        ∑ i : Fin J.r, ∑ j : Fin (J.numBlocks i), (2 * (j : ℕ) + 1) * J.blockSize i j := by
    calc
      (∑ i : Fin J.r,
          ((∑ j : Fin (J.numBlocks i), (2 * (j : ℕ) + 1) * J.blockSize i j) - 1)) + J.r
          = (∑ i : Fin J.r,
              ((∑ j : Fin (J.numBlocks i), (2 * (j : ℕ) + 1) * J.blockSize i j) - 1)) +
            ∑ _ : Fin J.r, 1 := by rw [← hJr]
      _ = ∑ i : Fin J.r,
            (((∑ j : Fin (J.numBlocks i), (2 * (j : ℕ) + 1) * J.blockSize i j) - 1) + 1) := by
          rw [← Finset.sum_add_distrib]
      _ = ∑ i : Fin J.r, ∑ j : Fin (J.numBlocks i), (2 * (j : ℕ) + 1) * J.blockSize i j :=
          Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hge i)
  omega

/-- Conjugation by `S ∈ GL (Fin n) ℂ` preserves `bundleCodim`. -/
theorem bundleCodim_conj {n : ℕ} (S : GL (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    bundleCodim (((S⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * A *
      (S : Matrix (Fin n) (Fin n) ℂ)) = bundleCodim A := by
  rw [bundleCodim_eq_orbitCodim_sub, bundleCodim_eq_orbitCodim_sub, orbitCodim_conj,
    distinctEigenvalues_conj]

/-- `bundleCodim` is invariant across every Jordan bundle: `B ∈ jordanBundle A → bundleCodim B =
bundleCodim A`. -/
theorem bundleCodim_invariant_of_mem_jordanBundle {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hmem : B ∈ jordanBundle A) : bundleCodim B = bundleCodim A := by
  obtain ⟨J, S_A, hS_A⟩ := exists_units_conj_jordanForm_complex A
  have hB_J : B ∈ jordanBundle J.toMatrix := by
    rw [mem_jordanBundle_iff, ← hS_A, segreCharacteristic_conj]; exact mem_jordanBundle_iff.mp hmem
  obtain ⟨μ, hμ, S_B, hS_B⟩ := exists_replaceEigenval_conj_of_mem_jordanBundle hB_J
  have hA_eq : bundleCodim A = bundleCodim J.toMatrix := by rw [← hS_A, bundleCodim_conj]
  have hB_eq : bundleCodim B = bundleCodim (J.replaceEigenval μ hμ).toMatrix := by
    rw [← hS_B, bundleCodim_conj]
  rw [hA_eq, hB_eq, bundleCodim_toMatrix_eq, bundleCodim_toMatrix_eq]; rfl

/-- An eigenvalue `i` of algebraic multiplicity `∑ j, J.blockSize i j = 1` contributes `0` to
`bundleCodim J.toMatrix`. -/
theorem bundleCodim_summand_eq_zero_of_algMult_one {n : ℕ} (J : JordanForm ℂ n) (i : Fin J.r)
    (hmult : ∑ j : Fin (J.numBlocks i), J.blockSize i j = 1) :
    (∑ j : Fin (J.numBlocks i), (2 * (j : ℕ) + 1) * J.blockSize i j) - 1 = 0 := by
  have hnb : J.numBlocks i = 1 := by
    have hle : ∑ _ : Fin (J.numBlocks i), 1 ≤ ∑ j : Fin (J.numBlocks i), J.blockSize i j :=
      Finset.sum_le_sum fun j _ ↦ J.blockSize_pos i j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hmult] at hle
    have hpos := J.numBlocks_pos i; omega
  have hbs (j : Fin (J.numBlocks i)) : J.blockSize i j = 1 := by
    have hpos := J.blockSize_pos i j
    have hle : J.blockSize i j ≤ ∑ j' : Fin (J.numBlocks i), J.blockSize i j' :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    rw [hmult] at hle; omega
  have hsum : ∑ j : Fin (J.numBlocks i), (2 * (j : ℕ) + 1) * J.blockSize i j = 1 := by
    have h1 : ∀ j : Fin (J.numBlocks i), (2 * (j : ℕ) + 1) * J.blockSize i j = 1 := fun j ↦ by
      have hj0 : (j : ℕ) = 0 := by have := j.isLt; omega
      rw [hbs j, hj0]
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hnb, smul_eq_mul, mul_one]
  rw [hsum]

end BundleCodimension

/-! ### Parametric Family `A_q = J_3(λ₁) ⊕ J_1(λ₂) ⊕ ⋯ ⊕ J_1(λ_q)` -/

section Example32

/-- Canonical `(q + 2) × (q + 2)` Jordan form `A_q = J_3(λ₁) ⊕ J_1(λ₂) ⊕ ⋯ ⊕ J_1(λ_q)` for
`q ≥ 1` and pairwise distinct eigenvalues `lam : Fin q → ℂ`. -/
@[expose]
def example32JordanForm (q : ℕ) (hq : 1 ≤ q) (lam : Fin q → ℂ) (hlam : Function.Injective lam) :
    JordanForm ℂ (q + 2) where
  r := q
  eigenval := lam
  injective_eigenval := hlam
  numBlocks _ := 1
  numBlocks_pos _ := Nat.zero_lt_one
  blockSize i _ := if (i : ℕ) = 0 then 3 else 1
  blockSize_pos i _ := by split_ifs <;> decide
  antitone_blockSize _ a b hab := by
    have ha : (a : ℕ) = 0 := by have := a.isLt; omega
    have hb : (b : ℕ) = 0 := by have := b.isLt; omega
    have : a = b := Fin.ext (ha.trans hb.symm)
    subst this; exact le_rfl
  sum_blockSize := by
    let i0 : Fin q := ⟨0, hq⟩
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i : Fin q ↦ ∑ _ : Fin 1, (if (i : ℕ) = 0 then 3 else 1)) (Finset.mem_univ i0)
    have herase :
        ∑ i ∈ Finset.univ.erase i0, ∑ _ : Fin 1, (if (i : ℕ) = 0 then 3 else 1) = q - 1 := by
      have hterm :
          ∀ i ∈ Finset.univ.erase i0, (∑ _ : Fin 1, (if (i : ℕ) = 0 then 3 else 1)) = 1 := by
        intro i hi
        have hne : (i : ℕ) ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h0)
        simp [hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hi0 : (∑ _ : Fin 1, (if (i0 : ℕ) = 0 then 3 else 1)) = 3 := by simp [i0]
    rw [← hsplit, hi0, herase]; omega

/-- The miniversal deformation of `A_q` has `q + 2` parameters (`codim(𝒪(A_q)) = q + 2`). -/
theorem finrank_arnoldSubmodule_example32JordanForm (q : ℕ) (hq : 1 ≤ q) (lam : Fin q → ℂ)
    (hlam : Function.Injective lam) :
    Module.finrank ℂ (example32JordanForm q hq lam hlam).arnoldSubmodule = q + 2 := by
  rw [JordanForm.finrank_arnoldSubmodule]
  change (∑ i : Fin q, ∑ _ : Fin 1, ∑ _ : Fin 1,
    min (if (i : ℕ) = 0 then 3 else 1) (if (i : ℕ) = 0 then 3 else 1)) = q + 2
  let i0 : Fin q := ⟨0, hq⟩
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i : Fin q ↦ ∑ _ : Fin 1, ∑ _ : Fin 1,
      min (if (i : ℕ) = 0 then 3 else 1) (if (i : ℕ) = 0 then 3 else 1))
    (Finset.mem_univ i0)
  have hi0 :
      (∑ _ : Fin 1, ∑ _ : Fin 1,
        min (if (i0 : ℕ) = 0 then 3 else 1) (if (i0 : ℕ) = 0 then 3 else 1)) = 3 := by
    simp [i0]
  have herase :
      ∑ i ∈ Finset.univ.erase i0, ∑ _ : Fin 1, ∑ _ : Fin 1,
        min (if (i : ℕ) = 0 then 3 else 1) (if (i : ℕ) = 0 then 3 else 1) = q - 1 := by
    have hterm :
        ∀ i ∈ Finset.univ.erase i0,
          (∑ _ : Fin 1, ∑ _ : Fin 1,
            min (if (i : ℕ) = 0 then 3 else 1) (if (i : ℕ) = 0 then 3 else 1)) = 1 := by
      intro i hi
      have hne : (i : ℕ) ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h0)
      simp [hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i0),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [← hsplit, hi0, herase]; omega

/-- `A_q` has `q` distinct eigenvalues. -/
theorem card_distinctEigenvalues_example32JordanForm (q : ℕ) (hq : 1 ≤ q) (lam : Fin q → ℂ)
    (hlam : Function.Injective lam) :
    (example32JordanForm q hq lam hlam).toMatrix.distinctEigenvalues.card = q := by
  rw [card_distinctEigenvalues_toMatrix]; rfl

/-- For every `q ≥ 1`, `bundleCodim A_q = 2` (independent of `q`). -/
theorem bundleCodim_example32JordanForm (q : ℕ) (hq : 1 ≤ q) (lam : Fin q → ℂ)
    (hlam : Function.Injective lam) :
    bundleCodim (example32JordanForm q hq lam hlam).toMatrix = 2 := by
  rw [bundleCodim_eq_miniversal_params_sub
    (isMiniversal_arnoldDeformation (example32JordanForm q hq lam hlam)),
    finrank_arnoldSubmodule_example32JordanForm, card_distinctEigenvalues_example32JordanForm]
  omega

/-- Distinct values `q₁ ≠ q₂` yield distinct bundle dimensions `(q + 2) ^ 2 - bundleCodim A_q`. -/
theorem example32_bundleDim_ne_of_ne {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (lam₁ : Fin q₁ → ℂ) (hlam₁ : Function.Injective lam₁)
    (lam₂ : Fin q₂ → ℂ) (hlam₂ : Function.Injective lam₂) (hne : q₁ ≠ q₂) :
    (q₁ + 2) ^ 2 - bundleCodim (example32JordanForm q₁ hq₁ lam₁ hlam₁).toMatrix ≠
      (q₂ + 2) ^ 2 - bundleCodim (example32JordanForm q₂ hq₂ lam₂ hlam₂).toMatrix := by
  rw [bundleCodim_example32JordanForm, bundleCodim_example32JordanForm]
  intro heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsq : (q₁ + 2) ^ 2 < (q₂ + 2) ^ 2 := by nlinarith
    have hge : 2 ≤ (q₁ + 2) ^ 2 := by nlinarith
    omega
  · have hsq : (q₂ + 2) ^ 2 < (q₁ + 2) ^ 2 := by nlinarith
    have hge : 2 ≤ (q₂ + 2) ^ 2 := by nlinarith
    omega

/-- For every `q ≥ 1`, the miniversal deformation of `A_q` has `q + 2` parameters, `A_q` has `q`
distinct eigenvalues, `bundleCodim A_q = 2`, and the bundle dimension in ambient space
`(q + 2) ^ 2` equals `(q + 2) ^ 2 - 2`. -/
theorem example32_bundle_codim_and_dim (q : ℕ) (hq : 1 ≤ q) (lam : Fin q → ℂ)
    (hlam : Function.Injective lam) :
    Module.finrank ℂ (example32JordanForm q hq lam hlam).arnoldSubmodule = q + 2 ∧
      (example32JordanForm q hq lam hlam).toMatrix.distinctEigenvalues.card = q ∧
      bundleCodim (example32JordanForm q hq lam hlam).toMatrix = 2 ∧
      (q + 2) ^ 2 - bundleCodim (example32JordanForm q hq lam hlam).toMatrix = (q + 2) ^ 2 - 2 :=
  ⟨finrank_arnoldSubmodule_example32JordanForm q hq lam hlam,
    card_distinctEigenvalues_example32JordanForm q hq lam hlam,
    bundleCodim_example32JordanForm q hq lam hlam,
    by rw [bundleCodim_example32JordanForm]⟩

end Example32

end Papers.arxiv_2312_14910
