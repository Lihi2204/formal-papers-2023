module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.GroupTheory.Perm.Sign
public import Papers.arxiv_2307_11439.CircularLimit

/-!
# Quantum-State Tensor Flattenings, Projectors, and Permutation Signs

Finite-$N$ and limiting quantum-state flattenings ($S_{1,N}$, $S_{2,N}$, $S_{3,N}'$, and literal
$S_{3,N}$), their free-word representatives, the symmetric and alternating projectors in
$\mathbb{C}[\mathfrak{S}_k]$, and the gluing signature law $\mathrm{sg}(\eta_1 \sqcup \eta_2) =
\mathrm{sg}(\eta_1)\,\mathrm{sg}(\eta_2)$.

## Main declarations

- `symTensorMat`, `altTensorMat`, `hermSymTensorMatLiteral`, `hermSymTensorMat`: finite-$N$
  quantum-state flattenings $S_{1,N}$, $S_{2,N}$, literal $S_{3,N}$, and repaired $S_{3,N}'$.
- `hermSymTensorMat_isHermitian`, `hermSymTensorMatLiteral_isHermitian`: self-adjointness.
- `limitSym1`, `limitAlt2`, `limitHermSym3`: limiting elements
  $s_1, s_2, s_3 \in \mathrm{LimitAlg}\,k$.
- `symProjAlg`, `altProjAlg`: symmetric and alternating projectors in $\mathbb{C}[\mathfrak{S}_k]$.
- `symFreeWord`, `altFreeWord`, `hermSymFreeWord`, `hermSymLiteralFreeWord`: free-word lifts.
- `sign_permGluing`: multiplicative signature identity on `permGluing`.

## Source correspondence

Supports Lemma `\label{InternalLemma}` and Corollary `\label{MainAppl}` of `arXiv:2307.11439v1`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory TauCeti
open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2307_11439

local notation3 "SkAlg " k:arg => MonoidAlgebra ℂ (Equiv.Perm (Fin k))

section QuantumStateMatricesAndLimits

open scoped LimitWordStar SkGroupAlgStar

/-- Bosonic (symmetric) flattened matrix
$S_{1,N} = ((2k)!\, k!\, c)^{-1/2} \sum_{\sigma \in \mathfrak{S}_{2k}} M_{N,\sigma}$. -/
noncomputable def symTensorMat (N k : ℕ) (c : ℝ) (T : (Fin (2 * k) → Fin N) → ℂ) :
    Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ :=
  ((((((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) * c).sqrt)⁻¹ : ℝ) : ℂ) •
    ∑ σ : Equiv.Perm (Fin (2 * k)), flattening T σ

theorem symTensorMat_def (N k : ℕ) (c : ℝ) (T : (Fin (2 * k) → Fin N) → ℂ) :
    symTensorMat N k c T =
      ((((((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) * c).sqrt)⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin (2 * k)), flattening T σ := by
  rw [symTensorMat]

/-- Antisymmetric (fermionic) flattened matrix
$S_{2,N} = ((2k)!\, k!\, c)^{-1/2} \sum_{\sigma \in \mathfrak{S}_{2k}} \mathrm{sg}(\sigma)
M_{N,\sigma}$. -/
noncomputable def altTensorMat (N k : ℕ) (c : ℝ) (T : (Fin (2 * k) → Fin N) → ℂ) :
    Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ :=
  ((((((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) * c).sqrt)⁻¹ : ℝ) : ℂ) •
    ∑ σ : Equiv.Perm (Fin (2 * k)), ((Equiv.Perm.sign σ : ℤ) : ℂ) • flattening T σ

theorem altTensorMat_def (N k : ℕ) (c : ℝ) (T : (Fin (2 * k) → Fin N) → ℂ) :
    altTensorMat N k c T =
      ((((((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) * c).sqrt)⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin (2 * k)), ((Equiv.Perm.sign σ : ℤ) : ℂ) • flattening T σ := by
  rw [altTensorMat]

/-- Literal symmetric Hermitian matrix $S_{3,N}$ as written in Corollary `\label{MainAppl}`
(`tensor-hyper.tex:186` and `599`), with prefactor $(2\sqrt{(2k)!\, k!\,(c + \Re c')})^{-1}$. -/
noncomputable def hermSymTensorMatLiteral (N k : ℕ) (c : ℝ) (c' : ℂ)
    (T : (Fin (2 * k) → Fin N) → ℂ) : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ :=
  (((2 * (((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) *
      (c + c'.re)).sqrt)⁻¹ : ℝ) : ℂ) •
    ∑ σ : Equiv.Perm (Fin (2 * k)), (flattening T σ + (flattening T σ)ᴴ)

theorem hermSymTensorMatLiteral_def (N k : ℕ) (c : ℝ) (c' : ℂ)
    (T : (Fin (2 * k) → Fin N) → ℂ) :
    hermSymTensorMatLiteral N k c c' T =
      (((2 * (((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) *
          (c + c'.re)).sqrt)⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin (2 * k)), (flattening T σ + (flattening T σ)ᴴ) := by
  rw [hermSymTensorMatLiteral]

/-- Repaired symmetric Hermitian matrix
$S_{3,N}' = ((2k)!\, k!\, 2(c + \Re c'))^{-1/2} \sum_{\sigma \in \mathfrak{S}_{2k}}
(M_{N,\sigma} + M_{N,\sigma}^*)$, matching `tensor-hyper.tex:605`. -/
noncomputable def hermSymTensorMat (N k : ℕ) (c : ℝ) (c' : ℂ)
    (T : (Fin (2 * k) → Fin N) → ℂ) : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ :=
  ((((((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) * 2 *
      (c + c'.re)).sqrt)⁻¹ : ℝ) : ℂ) •
    ∑ σ : Equiv.Perm (Fin (2 * k)), (flattening T σ + (flattening T σ)ᴴ)

theorem hermSymTensorMat_def (N k : ℕ) (c : ℝ) (c' : ℂ)
    (T : (Fin (2 * k) → Fin N) → ℂ) :
    hermSymTensorMat N k c c' T =
      ((((((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) * 2 *
          (c + c'.re)).sqrt)⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin (2 * k)), (flattening T σ + (flattening T σ)ᴴ) := by
  rw [hermSymTensorMat]

private lemma isHermitian_real_smul_sum_add_conjTranspose {n : Type*} (r : ℝ)
    {ι : Type*} (s : Finset ι) (F : ι → Matrix n n ℂ) :
    ((r : ℂ) • ∑ σ ∈ s, (F σ + (F σ)ᴴ)).IsHermitian := by
  change ((r : ℂ) • ∑ σ ∈ s, (F σ + (F σ)ᴴ))ᴴ = _
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

/-- `hermSymTensorMat` is Hermitian for all parameters `(c, c')` and tensors `T`. -/
theorem hermSymTensorMat_isHermitian (N k : ℕ) (c : ℝ) (c' : ℂ)
    (T : (Fin (2 * k) → Fin N) → ℂ) :
    (hermSymTensorMat N k c c' T).IsHermitian := by
  rw [hermSymTensorMat_def]
  exact isHermitian_real_smul_sum_add_conjTranspose _ _ _

/-- `hermSymTensorMatLiteral` is Hermitian for all parameters `(c, c')` and tensors `T`. -/
theorem hermSymTensorMatLiteral_isHermitian (N k : ℕ) (c : ℝ) (c' : ℂ)
    (T : (Fin (2 * k) → Fin N) → ℂ) :
    (hermSymTensorMatLiteral N k c c' T).IsHermitian := by
  rw [hermSymTensorMatLiteral_def]
  exact isHermitian_real_smul_sum_add_conjTranspose _ _ _

/-- Limiting bosonic element $s_1 \in \mathrm{LimitAlg}\,k$. -/
noncomputable def limitSym1 (k : ℕ) (c : ℝ) : LimitAlg k :=
  ((((((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) * c).sqrt)⁻¹ : ℝ) : ℂ) •
    ∑ σ : Equiv.Perm (Fin (2 * k)), limitGen k σ

theorem limitSym1_def (k : ℕ) (c : ℝ) :
    limitSym1 k c =
      ((((((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) * c).sqrt)⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin (2 * k)), limitGen k σ := by
  rw [limitSym1]

/-- Limiting antisymmetric element $s_2 \in \mathrm{LimitAlg}\,k$. -/
noncomputable def limitAlt2 (k : ℕ) (c : ℝ) : LimitAlg k :=
  ((((((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) * c).sqrt)⁻¹ : ℝ) : ℂ) •
    ∑ σ : Equiv.Perm (Fin (2 * k)), ((Equiv.Perm.sign σ : ℤ) : ℂ) • limitGen k σ

theorem limitAlt2_def (k : ℕ) (c : ℝ) :
    limitAlt2 k c =
      ((((((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) * c).sqrt)⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin (2 * k)), ((Equiv.Perm.sign σ : ℤ) : ℂ) • limitGen k σ := by
  rw [limitAlt2]

/-- Limiting symmetric Hermitian element $s_3 \in \mathrm{LimitAlg}\,k$. -/
noncomputable def limitHermSym3 (k : ℕ) (c : ℝ) (c' : ℂ) : LimitAlg k :=
  ((((((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) * 2 *
      (c + c'.re)).sqrt)⁻¹ : ℝ) : ℂ) •
    ∑ σ : Equiv.Perm (Fin (2 * k)), (limitGen k σ + star (limitGen k σ))

theorem limitHermSym3_def (k : ℕ) (c : ℝ) (c' : ℂ) :
    limitHermSym3 k c c' =
      ((((((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) * 2 *
          (c + c'.re)).sqrt)⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin (2 * k)), (limitGen k σ + star (limitGen k σ)) := by
  rw [limitHermSym3]

@[simp]
theorem star_limitHermSym3 (k : ℕ) (c : ℝ) (c' : ℂ) :
    star (limitHermSym3 k c c') = limitHermSym3 k c c' := by
  rw [limitHermSym3_def, star_smul, Complex.star_def, Complex.conj_ofReal, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [star_add, star_star, add_comm]

/-- Symmetric projector $(k!)^{-1} \sum_{\eta \in \mathfrak{S}_k} u_\eta$ in
$\mathbb{C}[\mathfrak{S}_k]$. -/
noncomputable def symProjAlg (k : ℕ) : SkAlg k :=
  ((Nat.factorial k : ℂ)⁻¹) • ∑ η : Equiv.Perm (Fin k), groupAlgBasis k η

theorem symProjAlg_def (k : ℕ) :
    symProjAlg k = ((Nat.factorial k : ℂ)⁻¹) • ∑ η : Equiv.Perm (Fin k), groupAlgBasis k η := by
  rw [symProjAlg]

/-- Alternating projector $(k!)^{-1} \sum_{\eta \in \mathfrak{S}_k} \mathrm{sg}(\eta) u_\eta$ in
$\mathbb{C}[\mathfrak{S}_k]$. -/
noncomputable def altProjAlg (k : ℕ) : SkAlg k :=
  ((Nat.factorial k : ℂ)⁻¹) •
    ∑ η : Equiv.Perm (Fin k), ((Equiv.Perm.sign η : ℤ) : ℂ) • groupAlgBasis k η

theorem altProjAlg_def (k : ℕ) :
    altProjAlg k = ((Nat.factorial k : ℂ)⁻¹) •
      ∑ η : Equiv.Perm (Fin k), ((Equiv.Perm.sign η : ℤ) : ℂ) • groupAlgBasis k η := by
  rw [altProjAlg]

@[simp]
theorem unitCoeff_symProjAlg (k : ℕ) : unitCoeff (symProjAlg k) = (Nat.factorial k : ℂ)⁻¹ := by
  classical
  rw [symProjAlg_def, map_smul, map_sum]
  simp [smul_eq_mul]

@[simp]
theorem unitCoeff_altProjAlg (k : ℕ) : unitCoeff (altProjAlg k) = (Nat.factorial k : ℂ)⁻¹ := by
  classical
  rw [altProjAlg_def, map_smul, map_sum]
  simp [smul_eq_mul]

/-- Free-word lift of `limitSym1` in `FreeWordAlg k`. -/
noncomputable def symFreeWord (k : ℕ) (c : ℝ) : FreeWordAlg k :=
  ((((((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) * c).sqrt)⁻¹ : ℝ) : ℂ) •
    ∑ σ : Equiv.Perm (Fin (2 * k)), MonoidAlgebra.single (FreeMonoid.of (Sum.inl (σ, false))) 1

/-- Free-word lift of `limitAlt2` in `FreeWordAlg k`. -/
noncomputable def altFreeWord (k : ℕ) (c : ℝ) : FreeWordAlg k :=
  ((((((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) * c).sqrt)⁻¹ : ℝ) : ℂ) •
    ∑ σ : Equiv.Perm (Fin (2 * k)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) •
        MonoidAlgebra.single (FreeMonoid.of (Sum.inl (σ, false))) 1

/-- Free-word lift of `limitHermSym3` in `FreeWordAlg k`. -/
noncomputable def hermSymFreeWord (k : ℕ) (c : ℝ) (c' : ℂ) : FreeWordAlg k :=
  ((((((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) * 2 *
      (c + c'.re)).sqrt)⁻¹ : ℝ) : ℂ) •
    ∑ σ : Equiv.Perm (Fin (2 * k)),
      (MonoidAlgebra.single (FreeMonoid.of (Sum.inl (σ, false))) 1 +
        MonoidAlgebra.single (FreeMonoid.of (Sum.inl (σ, true))) 1)

/-- Free-word lift of `hermSymTensorMatLiteral` in `FreeWordAlg k`. -/
noncomputable def hermSymLiteralFreeWord (k : ℕ) (c : ℝ) (c' : ℂ) : FreeWordAlg k :=
  (((2 * (((Nat.factorial (2 * k) * Nat.factorial k : ℕ) : ℝ) *
      (c + c'.re)).sqrt)⁻¹ : ℝ) : ℂ) •
    ∑ σ : Equiv.Perm (Fin (2 * k)),
      (MonoidAlgebra.single (FreeMonoid.of (Sum.inl (σ, false))) 1 +
        MonoidAlgebra.single (FreeMonoid.of (Sum.inl (σ, true))) 1)

@[simp]
theorem evalTensor_symFreeWord (N k : ℕ) (c : ℝ) (T : (Fin (2 * k) → Fin N) → ℂ) :
    evalTensor N T (symFreeWord k c) = symTensorMat N k c T := by
  rw [symFreeWord, symTensorMat_def]
  simp_rw [map_smul, map_sum, evalTensor_single_inl_false]

@[simp]
theorem limitMk_symFreeWord (k : ℕ) (c : ℝ) :
    limitMk k (symFreeWord k c) = limitSym1 k c := by
  rw [symFreeWord, limitSym1_def]
  simp_rw [map_smul, map_sum, ← limitGen_def]

@[simp]
theorem evalTensor_altFreeWord (N k : ℕ) (c : ℝ) (T : (Fin (2 * k) → Fin N) → ℂ) :
    evalTensor N T (altFreeWord k c) = altTensorMat N k c T := by
  rw [altFreeWord, altTensorMat_def]
  simp only [map_smul, map_sum, evalTensor_single_inl_false]

@[simp]
theorem limitMk_altFreeWord (k : ℕ) (c : ℝ) :
    limitMk k (altFreeWord k c) = limitAlt2 k c := by
  rw [altFreeWord, limitAlt2_def]
  simp only [map_smul, map_sum, ← limitGen_def]

@[simp]
theorem evalTensor_hermSymFreeWord (N k : ℕ) (c : ℝ) (c' : ℂ)
    (T : (Fin (2 * k) → Fin N) → ℂ) :
    evalTensor N T (hermSymFreeWord k c c') = hermSymTensorMat N k c c' T := by
  rw [hermSymFreeWord, hermSymTensorMat_def]
  simp_rw [map_smul, map_sum, map_add, evalTensor_single_inl_false, evalTensor_single_inl_true]

@[simp]
theorem limitMk_hermSymFreeWord (k : ℕ) (c : ℝ) (c' : ℂ) :
    limitMk k (hermSymFreeWord k c c') = limitHermSym3 k c c' := by
  rw [hermSymFreeWord, limitHermSym3_def]
  simp_rw [map_smul, map_sum, map_add, ← limitGen_def, ← star_limitGen]

@[simp]
theorem evalTensor_hermSymLiteralFreeWord (N k : ℕ) (c : ℝ) (c' : ℂ)
    (T : (Fin (2 * k) → Fin N) → ℂ) :
    evalTensor N T (hermSymLiteralFreeWord k c c') = hermSymTensorMatLiteral N k c c' T := by
  rw [hermSymLiteralFreeWord, hermSymTensorMatLiteral_def]
  simp_rw [map_smul, map_sum, map_add, evalTensor_single_inl_false, evalTensor_single_inl_true]

private lemma permGluing_swap_left {k : ℕ} (x y : Fin k) :
    permGluing (Equiv.swap x y) (1 : Equiv.Perm (Fin k)) =
      Equiv.swap ⟨x.1, by omega⟩ ⟨y.1, by omega⟩ := by
  ext r
  by_cases hr : (r : ℕ) < k
  · have hr' : r = ⟨r.1, by omega⟩ := Fin.ext rfl
    rw [hr', permGluing_apply_lt (hr := hr)]
    simp only [Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val]
  · have hlt_ge : r.1 - k < k := by omega
    have hr' : r = ⟨(r.1 - k) + k, by omega⟩ := Fin.ext (Nat.sub_add_cancel (by omega)).symm
    rw [hr', permGluing_apply_ge (hr := hlt_ge)]
    simp only [Equiv.Perm.one_apply, Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val,
      Fin.val_mk]
    split_ifs <;> omega

private lemma permGluing_swap_right {k : ℕ} (x y : Fin k) :
    permGluing (1 : Equiv.Perm (Fin k)) (Equiv.swap x y) =
      Equiv.swap ⟨x.1 + k, by omega⟩ ⟨y.1 + k, by omega⟩ := by
  ext r
  by_cases hr : (r : ℕ) < k
  · have hr' : r = ⟨r.1, by omega⟩ := Fin.ext rfl
    rw [hr', permGluing_apply_lt (hr := hr)]
    simp only [Equiv.Perm.one_apply, Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val]
    split_ifs <;> omega
  · have hlt_ge : r.1 - k < k := by omega
    have hr' : r = ⟨(r.1 - k) + k, by omega⟩ := Fin.ext (Nat.sub_add_cancel (by omega)).symm
    rw [hr', permGluing_apply_ge (hr := hlt_ge)]
    simp only [Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val]
    split_ifs <;> omega

private lemma sign_permGluing_one_right {k : ℕ} (η : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (permGluing η (1 : Equiv.Perm (Fin k))) = Equiv.Perm.sign η := by
  induction η using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
    have hsplit : permGluing (Equiv.swap x y * f) (1 : Equiv.Perm (Fin k)) =
        permGluing (Equiv.swap x y) 1 * permGluing f 1 := by
      rw [permGluing_mul, one_mul]
    rw [hsplit, map_mul, map_mul, ih, permGluing_swap_left]
    have hsw1 : (Equiv.swap x y).IsSwap := ⟨x, y, hxy, rfl⟩
    have hsw2 : (Equiv.swap (⟨x.1, by omega⟩ : Fin (2 * k)) ⟨y.1, by omega⟩).IsSwap :=
      ⟨_, _, fun h ↦ hxy (Fin.ext (by simpa using congrArg Fin.val h)), rfl⟩
    rw [hsw1.sign_eq, hsw2.sign_eq]

private lemma sign_permGluing_one_left {k : ℕ} (η : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (permGluing (1 : Equiv.Perm (Fin k)) η) = Equiv.Perm.sign η := by
  induction η using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
    have hsplit : permGluing (1 : Equiv.Perm (Fin k)) (Equiv.swap x y * f) =
        permGluing 1 (Equiv.swap x y) * permGluing 1 f := by
      rw [permGluing_mul, one_mul]
    rw [hsplit, map_mul, map_mul, ih, permGluing_swap_right]
    have hsw1 : (Equiv.swap x y).IsSwap := ⟨x, y, hxy, rfl⟩
    have hsw2 :
        (Equiv.swap (⟨x.1 + k, by omega⟩ : Fin (2 * k)) ⟨y.1 + k, by omega⟩).IsSwap :=
      ⟨_, _, fun h ↦ hxy (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)), rfl⟩
    rw [hsw1.sign_eq, hsw2.sign_eq]

/-- Signature of a glued permutation:
$\mathrm{sg}(\eta_1 \sqcup \eta_2) = \mathrm{sg}(\eta_1)\,\mathrm{sg}(\eta_2)$. -/
theorem sign_permGluing {k : ℕ} (η₁ η₂ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (permGluing η₁ η₂) = Equiv.Perm.sign η₁ * Equiv.Perm.sign η₂ := by
  rw [show permGluing η₁ η₂ = permGluing η₁ 1 * permGluing 1 η₂ by
      rw [permGluing_mul, mul_one, one_mul],
    map_mul, sign_permGluing_one_right, sign_permGluing_one_left]

end QuantumStateMatricesAndLimits

end Papers.arxiv_2307_11439
