module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Bi-orthogonal spinors
   associated to T -pseudo-Hermitian Rashba Hamiltonian : Time reversal in Clifford Algebra
   Cl3(R) and Pseudo-Supersymmetry", arXiv:2304.08097 (v1), https://arxiv.org/abs/2304.08097.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08097.CliffordBasic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Generalized Clifford Momentum and Non-Hermitian Rashba Hamiltonian

This module formalizes Section 4 of Arindam Chakraborty,
*Bi-orthogonal spinors associated to $\mathcal{T}$-pseudo-Hermitian Rashba Hamiltonian :
Time reversal in Clifford Algebra $Cl_3(\mathbb{R})$ and Pseudo-Supersymmetry*
(`arXiv:2304.08097v1`), under standard Lean axioms.

## Main declarations

- `partialDir`, `partialDirScalar`, `partialDir2D`, `momOp`, `momOpScalar`, `momOp2D`:
  spatial partial derivatives and linear momentum operators $P_j = -i \partial_{x_j}$ on 2D and
  3D spinor fields, with linearity, product rule, 1D `deriv` equivalence, and Schwarz symmetry.
- `cliffordMomentum`, `cliffordContract`, `cliffordWedge`: generalized Clifford momentum
  $\wp_\gamma^Q = \sum_j e_j^\gamma (P_j + Q_j)$ and its contraction/exterior decomposition.
- `hamiltonianAB`, `hamiltonianBA`, `blockHamiltonian`, `theorem4_coupled_schrodinger`,
  `theorem4_block_schrodinger`, `hamiltonianAB_eq_explicit`, `hamiltonianBA_eq_explicit`:
  decoupling of the coupled linearized system into the $4 \times 4$ block Schrödinger equation
  and explicit bivector expansions.
- `rashbaPotA`, `rashbaPotB`, `generalizedRashba_eq`, `generalizedRashbaBA_eq`:
  generalized 3D non-Hermitian Rashba Hamiltonian for $A = B^\star = -i \alpha$.
- `rashbaPlus`, `rashbaMinus`, `rashba2DPlus`, `rashba2DMinus`, `rashbaSymbolPlus`,
  `rashbaSymbolMinus`: 2D non-Hermitian Rashba Hamiltonians $R^\pm_{\pm\gamma}$, Hermitian
  reduction at $\gamma = 0$, plane-wave symbol action, adjoint identity
  $(R^+_\gamma)^\dagger = R^+_{-\gamma}$, non-Hermiticity, and similarity isospectrality.
- `wpMag`, `magFieldB3`, `rashbaMagPlus`, `rashbaMagMinus`, `rashbaMagPlus_eq`,
  `rashbaMagMinus_eq`, `counterexample_magnetic_field_remark`, `zeeman_timeRev_pseudoHermitian`:
  magnetic-field extension, exact Zeeman expansion, Landau-gauge witness for the factor
  discrepancies in the printed magnetic-field remark, and $\mathcal{T}$-pseudo-Hermiticity.

## Source correspondence

- `main.tex` (`arXiv:2304.08097v1`), Section 4
  (lines 276–361): Definition 4, Theorem 4 (lines 285–321), the Rashba specialization
  (lines 334–341), and Remark 5 on the magnetic-field extension (lines 349–358).
-/

public section

open Matrix Complex
open scoped ComplexConjugate

namespace Papers.arxiv_2304_08097

/-! ### Auxiliary `γ`-deformed bivector multiplication lemmas -/

private lemma eGamma_mul_zero_one (γ : ℝ) : eGamma γ 0 * eGamma γ 1 = e12Gamma γ := by
  rw [e12Gamma_eq_I_smul]
  ext a b; fin_cases a <;> fin_cases b <;>
    (simp [eGamma_zero_eq, eGamma_one_eq, eGamma_two_eq, Matrix.mul_apply, Fin.sum_univ_two]; ring)

private lemma eGamma_mul_one_two (γ : ℝ) : eGamma γ 1 * eGamma γ 2 = e23Gamma γ := by
  rw [e23Gamma_eq_I_smul]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [eGamma_zero_eq, eGamma_one_eq, eGamma_two_eq, Matrix.mul_apply, Fin.sum_univ_two]

private lemma eGamma_mul_two_zero {γ : ℝ} (hγ : |γ| < 1) :
    eGamma γ 2 * eGamma γ 0 = e31Gamma γ := by
  have hS : IsUnit (gammaSimilarity γ).det := by
    rw [gammaSimilarity_det, isUnit_iff_ne_zero]
    exact Complex.ofReal_ne_zero.mpr (omega_ne_zero hγ)
  have h20 : pauliMat 2 * pauliMat 0 = I • pauliMat 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliMat_zero, pauliMat_one, pauliMat_two, Matrix.mul_apply, Fin.sum_univ_two]
  rw [e31Gamma_eq_I_smul hγ, ← gammaSimilarity_conj_pauli hγ 2,
    ← gammaSimilarity_conj_pauli hγ 0, ← gammaSimilarity_conj_pauli hγ 1]
  calc
    gammaSimilarity γ * pauliMat 2 * (gammaSimilarity γ)⁻¹ *
        (gammaSimilarity γ * pauliMat 0 * (gammaSimilarity γ)⁻¹)
      = gammaSimilarity γ * pauliMat 2 * ((gammaSimilarity γ)⁻¹ * gammaSimilarity γ) *
          pauliMat 0 * (gammaSimilarity γ)⁻¹ := by simp [Matrix.mul_assoc]
    _ = gammaSimilarity γ * (pauliMat 2 * pauliMat 0) * (gammaSimilarity γ)⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hS]; simp [Matrix.mul_assoc]
    _ = I • (gammaSimilarity γ * pauliMat 1 * (gammaSimilarity γ)⁻¹) := by
        rw [h20, Matrix.mul_smul, Matrix.smul_mul]

private lemma eGamma_mul_one_zero (γ : ℝ) : eGamma γ 1 * eGamma γ 0 = -e12Gamma γ := by
  rw [eGamma_anticomm γ (by decide), eGamma_mul_zero_one]

private lemma eGamma_mul_two_one (γ : ℝ) : eGamma γ 2 * eGamma γ 1 = -e23Gamma γ := by
  rw [eGamma_anticomm γ (by decide), eGamma_mul_one_two]

private lemma eGamma_mul_zero_two {γ : ℝ} (hγ : |γ| < 1) :
    eGamma γ 0 * eGamma γ 2 = -e31Gamma γ := by
  rw [eGamma_anticomm γ (by decide), eGamma_mul_two_zero hγ]

/-! ### Spatial partial derivatives and momentum operators -/

/-- Standard basis vector of `ℝ²` along coordinate `j : Fin 2`. -/
noncomputable def stdBasis2 (j : Fin 2) : Fin 2 → ℝ := Pi.single j 1

/-- Entrywise evaluation of `stdBasis2`. -/
lemma stdBasis2_apply (j k : Fin 2) : stdBasis2 j k = if k = j then 1 else 0 := by
  simp [stdBasis2, Pi.single_apply]

/-- Spatial partial derivative `∂_{x_j}` of a 2-component spinor field on `ℝ³`. -/
noncomputable def partialDir (j : Fin 3) (f : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) :
    Fin 2 → ℂ :=
  fderiv ℝ f x (stdBasis3 j)

/-- Unfolding identity for `partialDir`. -/
lemma partialDir_def (j : Fin 3) (f : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) :
    partialDir j f x = fderiv ℝ f x (stdBasis3 j) := by rw [partialDir]

/-- Spatial partial derivative `∂_{x_j}` of a complex scalar field on `ℝ³`. -/
noncomputable def partialDirScalar (j : Fin 3) (g : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  fderiv ℝ g x (stdBasis3 j)

/-- Unfolding identity for `partialDirScalar`. -/
lemma partialDirScalar_def (j : Fin 3) (g : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) :
    partialDirScalar j g x = fderiv ℝ g x (stdBasis3 j) := by rw [partialDirScalar]

/-- Spatial partial derivative `∂_{x_j}` of a 2-component spinor field on `ℝ²`. -/
noncomputable def partialDir2D (j : Fin 2) (f : (Fin 2 → ℝ) → (Fin 2 → ℂ)) (x : Fin 2 → ℝ) :
    Fin 2 → ℂ :=
  fderiv ℝ f x (stdBasis2 j)

/-- Unfolding identity for `partialDir2D`. -/
lemma partialDir2D_def (j : Fin 2) (f : (Fin 2 → ℝ) → (Fin 2 → ℂ)) (x : Fin 2 → ℝ) :
    partialDir2D j f x = fderiv ℝ f x (stdBasis2 j) := by rw [partialDir2D]

private noncomputable def mulVecCLM (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ k : Fin 2, (M i k) • (ContinuousLinearMap.proj (R := ℝ) k)

private lemma mulVecCLM_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    mulVecCLM M v = M *ᵥ v := by
  ext i; simp [mulVecCLM, Matrix.mulVec, dotProduct]

private noncomputable def complexSmulCLM (c : ℂ) : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  c • ContinuousLinearMap.id ℝ (Fin 2 → ℂ)

private lemma complexSmulCLM_apply (c : ℂ) (v : Fin 2 → ℂ) : complexSmulCLM c v = c • v := rfl

private lemma hasDerivAt_update3 (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ Function.update x j s) (stdBasis3 j) (x j) := by
  rw [hasDerivAt_pi]; intro k
  by_cases hkj : k = j
  · subst hkj
    have hfn : (fun s : ℝ ↦ Function.update x k s k) = fun s ↦ s :=
      funext fun s ↦ Function.update_self k s x
    rw [hfn, stdBasis3_apply]; simp only [ite_true]
    exact hasDerivAt_id (x k)
  · have hfn : (fun s : ℝ ↦ Function.update x j s k) = fun _ ↦ x k :=
      funext fun s ↦ Function.update_of_ne hkj s x
    rw [hfn, stdBasis3_apply]; simp only [hkj, ite_false]
    exact hasDerivAt_const (x j) (x k)

/-- For a differentiable spinor field, `partialDir` agrees with the 1D coordinate derivative. -/
theorem partialDir_eq_deriv {f : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) :
    partialDir j f x = deriv (fun s : ℝ ↦ f (Function.update x j s)) (x j) := by
  have h1 : HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact (h1.comp_hasDerivAt (x j) (hasDerivAt_update3 x j)).deriv.symm

/-- For a differentiable scalar field, `partialDirScalar` agrees with the 1D derivative. -/
theorem partialDirScalar_eq_deriv {g : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ} (j : Fin 3)
    (hg : DifferentiableAt ℝ g x) :
    partialDirScalar j g x = deriv (fun s : ℝ ↦ g (Function.update x j s)) (x j) := by
  have h1 : HasFDerivAt g (fderiv ℝ g x) (Function.update x j (x j)) := by
    simpa [Function.update_eq_self] using hg.hasFDerivAt
  exact (h1.comp_hasDerivAt (x j) (hasDerivAt_update3 x j)).deriv.symm

/-- The partial derivative of a constant spinor field vanishes. -/
@[simp] lemma partialDir_const (j : Fin 3) (c : Fin 2 → ℂ) (x : Fin 3 → ℝ) :
    partialDir j (fun _ ↦ c) x = 0 := by simp [partialDir]

/-- The partial derivative of a constant scalar field vanishes. -/
@[simp] lemma partialDirScalar_const (j : Fin 3) (c : ℂ) (x : Fin 3 → ℝ) :
    partialDirScalar j (fun _ ↦ c) x = 0 := by simp [partialDirScalar]

/-- Additivity of `partialDir`. -/
lemma partialDir_add {f g : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDir j (fun y ↦ f y + g y) x = partialDir j f x + partialDir j g x := by
  simp only [partialDir, fderiv_fun_add hf hg, add_apply]

/-- Complex scalar homogeneity of `partialDir`. -/
lemma partialDir_const_smul {f : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} (j : Fin 3)
    (c : ℂ) (hf : DifferentiableAt ℝ f x) :
    partialDir j (fun y ↦ c • f y) x = c • partialDir j f x := by
  have h := ((complexSmulCLM c).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  have hfun : (fun y ↦ c • f y) = (complexSmulCLM c) ∘ f :=
    funext fun y ↦ (complexSmulCLM_apply c (f y)).symm
  rw [partialDir, hfun, h]; rfl

/-- Finite-sum linearity of `partialDir`. -/
lemma partialDir_sum {ι : Type*} (s : Finset ι) {F : ι → (Fin 3 → ℝ) → (Fin 2 → ℂ)}
    {x : Fin 3 → ℝ} (j : Fin 3) (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    partialDir j (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, partialDir j (F i) x := by
  have h : HasFDerivAt (fun y ↦ ∑ i ∈ s, F i y) (∑ i ∈ s, fderiv ℝ (F i) x) x :=
    HasFDerivAt.fun_sum fun i hi ↦ (hF i hi).hasFDerivAt
  rw [partialDir, h.fderiv, sum_apply]; rfl

/-- Commutation of `partialDir` with left multiplication by a constant `2 × 2` matrix. -/
lemma partialDir_mulVec (M : Matrix (Fin 2) (Fin 2) ℂ) {f : (Fin 3 → ℝ) → (Fin 2 → ℂ)}
    {x : Fin 3 → ℝ} (j : Fin 3) (hf : DifferentiableAt ℝ f x) :
    partialDir j (fun y ↦ M *ᵥ f y) x = M *ᵥ partialDir j f x := by
  have h := ((mulVecCLM M).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  have hfun : (fun y ↦ M *ᵥ f y) = (mulVecCLM M) ∘ f :=
    funext fun y ↦ (mulVecCLM_apply M (f y)).symm
  rw [partialDir, hfun, h, ContinuousLinearMap.comp_apply, mulVecCLM_apply]; rfl

/-- Differentiability is preserved by left multiplication by a constant matrix. -/
lemma differentiableAt_mulVec (M : Matrix (Fin 2) (Fin 2) ℂ) {f : (Fin 3 → ℝ) → (Fin 2 → ℂ)}
    {x : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ M *ᵥ f y) x := by
  have hfun : (fun y ↦ M *ᵥ f y) = (mulVecCLM M) ∘ f :=
    funext fun y ↦ (mulVecCLM_apply M (f y)).symm
  rw [hfun]
  exact (mulVecCLM M).differentiableAt.comp x hf

/-- Product rule for `partialDir` applied to a scalar field times a spinor field. -/
lemma partialDir_smul {g : (Fin 3 → ℝ) → ℂ} {f : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ}
    (j : Fin 3) (hg : DifferentiableAt ℝ g x) (hf : DifferentiableAt ℝ f x) :
    partialDir j (fun y ↦ g y • f y) x =
      partialDirScalar j g x • f x + g x • partialDir j f x := by
  have h := (hg.hasFDerivAt.fun_smul hf.hasFDerivAt).fderiv
  rw [partialDir, h, add_comm]; rfl

/-- Differentiability of a scalar-multiplied spinor field. -/
lemma differentiableAt_smul_spinor {g : (Fin 3 → ℝ) → ℂ} {f : (Fin 3 → ℝ) → (Fin 2 → ℂ)}
    {x : Fin 3 → ℝ} (hg : DifferentiableAt ℝ g x) (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ g y • f y) x :=
  (hg.hasFDerivAt.fun_smul hf.hasFDerivAt).differentiableAt

/-- A `C²` spinor field has differentiable first partial derivatives. -/
lemma differentiableAt_partialDir {f : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} (j : Fin 3)
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (partialDir j f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (ContinuousLinearMap.apply ℝ (Fin 2 → ℂ) (stdBasis3 j)).differentiableAt.comp x hfd

/-- Schwarz symmetry of mixed second partial derivatives for `C²` spinor fields. -/
theorem partialDir_comm {f : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} (j k : Fin 3)
    (hf : ContDiffAt ℝ 2 f x) :
    partialDir j (partialDir k f) x = partialDir k (partialDir j f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hstep : ∀ a b : Fin 3,
      partialDir a (partialDir b f) x = fderiv ℝ (fderiv ℝ f) x (stdBasis3 a) (stdBasis3 b) := by
    intro a b
    have h := ((ContinuousLinearMap.apply ℝ (Fin 2 → ℂ) (stdBasis3 b)).hasFDerivAt.comp x
      hfd.hasFDerivAt).fderiv
    have hfun : partialDir b f =
        (ContinuousLinearMap.apply ℝ (Fin 2 → ℂ) (stdBasis3 b)) ∘ (fderiv ℝ f) := rfl
    rw [partialDir, hfun, h]; rfl
  rw [hstep j k, hstep k j]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (stdBasis3 j) (stdBasis3 k)

/-- Quantum linear momentum operator `P_j = -i ∂_{x_j}` on 3D spinor fields. -/
noncomputable def momOp (j : Fin 3) (f : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) :
    Fin 2 → ℂ := (-I) • partialDir j f x

/-- Unfolding identity for `momOp`. -/
lemma momOp_def (j : Fin 3) (f : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) :
    momOp j f x = (-I) • partialDir j f x := by rw [momOp]

/-- Quantum linear momentum operator `P_j = -i ∂_{x_j}` on 3D scalar fields. -/
noncomputable def momOpScalar (j : Fin 3) (g : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  (-I) * partialDirScalar j g x

/-- Unfolding identity for `momOpScalar`. -/
lemma momOpScalar_def (j : Fin 3) (g : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) :
    momOpScalar j g x = (-I) * partialDirScalar j g x := by rw [momOpScalar]

/-- Quantum linear momentum operator `P_j = -i ∂_{x_j}` on 2D spinor fields. -/
noncomputable def momOp2D (j : Fin 2) (f : (Fin 2 → ℝ) → (Fin 2 → ℂ)) (x : Fin 2 → ℝ) :
    Fin 2 → ℂ := (-I) • partialDir2D j f x

/-- Unfolding identity for `momOp2D`. -/
lemma momOp2D_def (j : Fin 2) (f : (Fin 2 → ℝ) → (Fin 2 → ℂ)) (x : Fin 2 → ℝ) :
    momOp2D j f x = (-I) • partialDir2D j f x := by rw [momOp2D]

/-- Momentum of a constant spinor vanishes. -/
@[simp] lemma momOp_const (j : Fin 3) (c : Fin 2 → ℂ) (x : Fin 3 → ℝ) :
    momOp j (fun _ ↦ c) x = 0 := by simp [momOp]

/-- Momentum of a constant scalar vanishes. -/
@[simp] lemma momOpScalar_const (j : Fin 3) (c : ℂ) (x : Fin 3 → ℝ) :
    momOpScalar j (fun _ ↦ c) x = 0 := by simp [momOpScalar]

/-- Additivity of `momOp`. -/
lemma momOp_add {f g : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    momOp j (fun y ↦ f y + g y) x = momOp j f x + momOp j g x := by
  rw [momOp, partialDir_add j hf hg, smul_add]; rfl

/-- Complex scalar homogeneity of `momOp`. -/
lemma momOp_const_smul {f : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} (j : Fin 3)
    (c : ℂ) (hf : DifferentiableAt ℝ f x) :
    momOp j (fun y ↦ c • f y) x = c • momOp j f x := by
  rw [momOp, partialDir_const_smul j c hf, smul_smul, mul_comm, ← smul_smul]; rfl

/-- Finite-sum linearity of `momOp`. -/
lemma momOp_sum {ι : Type*} (s : Finset ι) {F : ι → (Fin 3 → ℝ) → (Fin 2 → ℂ)}
    {x : Fin 3 → ℝ} (j : Fin 3) (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    momOp j (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, momOp j (F i) x := by
  rw [momOp, partialDir_sum s j hF, Finset.smul_sum]; rfl

/-- Commutation of `momOp` with left multiplication by a constant `2 × 2` matrix. -/
lemma momOp_mulVec (M : Matrix (Fin 2) (Fin 2) ℂ) {f : (Fin 3 → ℝ) → (Fin 2 → ℂ)}
    {x : Fin 3 → ℝ} (j : Fin 3) (hf : DifferentiableAt ℝ f x) :
    momOp j (fun y ↦ M *ᵥ f y) x = M *ᵥ momOp j f x := by
  rw [momOp, partialDir_mulVec M j hf, ← Matrix.mulVec_smul]; rfl

/-- Product rule `P_j (g • ψ) = (P_j g) • ψ + g • (P_j ψ)`. -/
lemma momOp_smul {g : (Fin 3 → ℝ) → ℂ} {f : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ}
    (j : Fin 3) (hg : DifferentiableAt ℝ g x) (hf : DifferentiableAt ℝ f x) :
    momOp j (fun y ↦ g y • f y) x = momOpScalar j g x • f x + g x • momOp j f x := by
  rw [momOp, momOp, momOpScalar, partialDir_smul j hg hf]
  ext a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Differentiability of `momOp j f` for `C²` spinor fields. -/
lemma differentiableAt_momOp {f : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} (j : Fin 3)
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (momOp j f) x := by
  have hfun : momOp j f = (complexSmulCLM (-I)) ∘ partialDir j f :=
    funext fun y ↦ by rw [momOp, Function.comp_apply, complexSmulCLM_apply]
  rw [hfun]
  exact (complexSmulCLM (-I)).differentiableAt.comp x (differentiableAt_partialDir j hf)

/-- Commutation of momentum components `P_j P_k ψ = P_k P_j ψ` on `C²` spinors. -/
theorem momOp_comm {f : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} (j k : Fin 3)
    (hf : ContDiffAt ℝ 2 f x) : momOp j (momOp k f) x = momOp k (momOp j f) x := by
  have hk := differentiableAt_partialDir k hf
  have hj := differentiableAt_partialDir j hf
  change (-I) • partialDir j (fun y ↦ (-I) • partialDir k f y) x =
    (-I) • partialDir k (fun y ↦ (-I) • partialDir j f y) x
  rw [partialDir_const_smul j (-I) hk, partialDir_const_smul k (-I) hj, partialDir_comm j k hf]

/-! ### Generalized Clifford momentum, contraction, and exterior product -/

/-- Covariant momentum component `(P_j + Q_j) ψ`. -/
noncomputable def covMomOp (Q : Fin 3 → (Fin 3 → ℝ) → ℂ) (j : Fin 3)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) : Fin 2 → ℂ :=
  momOp j ψ x + (Q j x) • ψ x

/-- Differentiability of `covMomOp Q j ψ` for `C²` spinors and differentiable potentials. -/
lemma differentiableAt_covMomOp {Q : Fin 3 → (Fin 3 → ℝ) → ℂ} {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)}
    {x : Fin 3 → ℝ} (j : Fin 3) (hψ : ContDiffAt ℝ 2 ψ x) (hQ : DifferentiableAt ℝ (Q j) x) :
    DifferentiableAt ℝ (covMomOp Q j ψ) x :=
  (differentiableAt_momOp j hψ).add
    (differentiableAt_smul_spinor hQ (hψ.differentiableAt (by norm_num)))

/-- Generalized Clifford momentum operator `℘_γ^Q ψ = ∑_j e_j^γ (P_j + Q_j) ψ`. -/
noncomputable def cliffordMomentum (γ : ℝ) (Q : Fin 3 → (Fin 3 → ℝ) → ℂ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) : Fin 2 → ℂ :=
  ∑ j : Fin 3, (eGamma γ j) *ᵥ (momOp j ψ x + (Q j x) • ψ x)

/-- Unfolding identity for `cliffordMomentum`. -/
lemma cliffordMomentum_def (γ : ℝ) (Q : Fin 3 → (Fin 3 → ℝ) → ℂ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) :
    cliffordMomentum γ Q ψ x = ∑ j : Fin 3, (eGamma γ j) *ᵥ (momOp j ψ x + (Q j x) • ψ x) := by
  rw [cliffordMomentum]

/-- Complex scalar homogeneity of `cliffordMomentum`. -/
lemma cliffordMomentum_const_smul (γ : ℝ) (Q : Fin 3 → (Fin 3 → ℝ) → ℂ)
    {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} (c : ℂ) (hψ : DifferentiableAt ℝ ψ x) :
    cliffordMomentum γ Q (fun y ↦ c • ψ y) x = c • cliffordMomentum γ Q ψ x := by
  simp only [cliffordMomentum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [momOp_const_smul j c hψ, smul_smul, mul_comm (Q j x) c, ← smul_smul, ← smul_add,
    Matrix.mulVec_smul]

/-- Contraction (grade-0 / diagonal) part of the product of two Clifford momenta. -/
noncomputable def cliffordContract (γ : ℝ) (B A : Fin 3 → (Fin 3 → ℝ) → ℂ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) : Fin 2 → ℂ :=
  ∑ j : Fin 3, (eGamma γ j * eGamma γ j) *ᵥ covMomOp B j (covMomOp A j ψ) x

/-- Unfolding identity for `cliffordContract`. -/
lemma cliffordContract_def (γ : ℝ) (B A : Fin 3 → (Fin 3 → ℝ) → ℂ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) :
    cliffordContract γ B A ψ x =
      ∑ j : Fin 3, (eGamma γ j * eGamma γ j) *ᵥ covMomOp B j (covMomOp A j ψ) x := by
  rw [cliffordContract]

/-- Exterior (grade-2 / bivector) part of the product of two Clifford momenta. -/
noncomputable def cliffordWedge (γ : ℝ) (B A : Fin 3 → (Fin 3 → ℝ) → ℂ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) : Fin 2 → ℂ :=
  ∑ j : Fin 3, ∑ k : Fin 3,
    if j = k then 0 else (eGamma γ j * eGamma γ k) *ᵥ covMomOp B j (covMomOp A k ψ) x

/-- Unfolding identity for `cliffordWedge`. -/
lemma cliffordWedge_def (γ : ℝ) (B A : Fin 3 → (Fin 3 → ℝ) → ℂ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) :
    cliffordWedge γ B A ψ x =
      ∑ j : Fin 3, ∑ k : Fin 3,
        if j = k then 0 else (eGamma γ j * eGamma γ k) *ᵥ covMomOp B j (covMomOp A k ψ) x := by
  rw [cliffordWedge]

/-- Clifford product decomposition `℘_γ^B ℘_γ^A ψ = ℘_γ^B ⌋ ℘_γ^A ψ + ℘_γ^B ∧ ℘_γ^A ψ`. -/
theorem cliffordMomentum_comp_eq_contract_add_wedge (γ : ℝ) (B A : Fin 3 → (Fin 3 → ℝ) → ℂ)
    {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hA : ∀ k : Fin 3, DifferentiableAt ℝ (A k) x) :
    cliffordMomentum γ B (cliffordMomentum γ A ψ) x =
      cliffordContract γ B A ψ x + cliffordWedge γ B A ψ x := by
  have hcov : ∀ k : Fin 3, DifferentiableAt ℝ (covMomOp A k ψ) x :=
    fun k ↦ differentiableAt_covMomOp k hψ (hA k)
  have hterm : ∀ j : Fin 3,
      (eGamma γ j) *ᵥ (momOp j (cliffordMomentum γ A ψ) x + B j x • cliffordMomentum γ A ψ x) =
        ∑ k : Fin 3, (eGamma γ j * eGamma γ k) *ᵥ covMomOp B j (covMomOp A k ψ) x := by
    intro j
    have hmom : momOp j (cliffordMomentum γ A ψ) x =
        ∑ k : Fin 3, (eGamma γ k) *ᵥ momOp j (covMomOp A k ψ) x := by
      change momOp j (fun y ↦ ∑ k : Fin 3, (eGamma γ k) *ᵥ covMomOp A k ψ y) x = _
      rw [momOp_sum Finset.univ j (fun k _ ↦ differentiableAt_mulVec _ (hcov k))]
      exact Finset.sum_congr rfl fun k _ ↦ momOp_mulVec _ j (hcov k)
    rw [hmom, show cliffordMomentum γ A ψ x = ∑ k, (eGamma γ k) *ᵥ covMomOp A k ψ x from rfl,
      Finset.smul_sum, ← Finset.sum_add_distrib, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add, Matrix.mulVec_mulVec]; rfl
  rw [cliffordContract, cliffordWedge, ← Finset.sum_add_distrib, cliffordMomentum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hterm j, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  congr 1
  simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp [eq_comm]

private lemma covMomOp_comp_eq (B A : Fin 3 → (Fin 3 → ℝ) → ℂ) (j k : Fin 3)
    {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hAk : DifferentiableAt ℝ (A k) x) :
    covMomOp B j (covMomOp A k ψ) x =
      momOp j (momOp k ψ) x + momOp j (fun y ↦ A k y • ψ y) x +
        B j x • momOp k ψ x + (B j x * A k x) • ψ x := by
  have h1 := differentiableAt_momOp k hψ
  have h2 := differentiableAt_smul_spinor hAk (hψ.differentiableAt (by norm_num))
  have hfun : covMomOp A k ψ = fun y ↦ momOp k ψ y + A k y • ψ y := rfl
  rw [covMomOp, hfun, momOp_add j h1 h2, smul_add, smul_smul]; abel

/-- Explicit expansion of the contraction term. -/
theorem cliffordContract_eq (γ : ℝ) (B A : Fin 3 → (Fin 3 → ℝ) → ℂ)
    {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hA : ∀ k : Fin 3, DifferentiableAt ℝ (A k) x) :
    cliffordContract γ B A ψ x =
      ∑ j : Fin 3, (eGamma γ j * eGamma γ j) *ᵥ
        (momOp j (momOp j ψ) x + momOp j (fun y ↦ A j y • ψ y) x +
          B j x • momOp j ψ x + (B j x * A j x) • ψ x) := by
  rw [cliffordContract]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [covMomOp_comp_eq B A j j hψ (hA j)]

/-- Simplified contraction term for `|γ| < 1` using `(e_j^γ)² = 1`. -/
theorem cliffordContract_eq_of_abs_lt_one {γ : ℝ} (hγ : |γ| < 1)
    (B A : Fin 3 → (Fin 3 → ℝ) → ℂ) {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hA : ∀ k : Fin 3, DifferentiableAt ℝ (A k) x) :
    cliffordContract γ B A ψ x =
      ∑ j : Fin 3, (momOp j (momOp j ψ) x + momOp j (fun y ↦ A j y • ψ y) x +
        B j x • momOp j ψ x + (B j x * A j x) • ψ x) := by
  rw [cliffordContract_eq γ B A hψ hA]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [eGamma_mul_self hγ, Matrix.one_mulVec]

/-- Explicit off-diagonal expansion of `cliffordWedge`, where `P_j P_k ψ` cancels by Schwarz
symmetry and generator anticommutation. -/
theorem cliffordWedge_eq_sum_ne (γ : ℝ) (B A : Fin 3 → (Fin 3 → ℝ) → ℂ)
    {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hA : ∀ k : Fin 3, DifferentiableAt ℝ (A k) x) :
    cliffordWedge γ B A ψ x =
      ∑ j : Fin 3, ∑ k : Fin 3, if j = k then 0 else
        (eGamma γ j * eGamma γ k) *ᵥ
          (momOp j (fun y ↦ A k y • ψ y) x + B j x • momOp k ψ x + (B j x * A k x) • ψ x) := by
  have hcancel :
      (∑ j : Fin 3, ∑ k : Fin 3, if j = k then (0 : Fin 2 → ℂ) else
        (eGamma γ j * eGamma γ k) *ᵥ momOp j (momOp k ψ) x) = 0 := by
    simp only [Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    rw [eGamma_anticomm γ (by decide : (1 : Fin 3) ≠ 0),
      eGamma_anticomm γ (by decide : (2 : Fin 3) ≠ 0),
      eGamma_anticomm γ (by decide : (2 : Fin 3) ≠ 1),
      momOp_comm 1 0 hψ, momOp_comm 2 0 hψ, momOp_comm 2 1 hψ]
    simp only [Matrix.neg_mulVec]; abel
  have hdecomp :
      cliffordWedge γ B A ψ x =
        (∑ j : Fin 3, ∑ k : Fin 3, if j = k then 0 else
          (eGamma γ j * eGamma γ k) *ᵥ momOp j (momOp k ψ) x) +
        (∑ j : Fin 3, ∑ k : Fin 3, if j = k then 0 else
          (eGamma γ j * eGamma γ k) *ᵥ
            (momOp j (fun y ↦ A k y • ψ y) x + B j x • momOp k ψ x + (B j x * A k x) • ψ x)) := by
    rw [cliffordWedge, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · simp
    · rw [covMomOp_comp_eq B A j k hψ (hA k), ← Matrix.mulVec_add]; congr 1; abel
  rw [hdecomp, hcancel, zero_add]

/-- Bivector expansion of `cliffordWedge` in the basis `{e₁₂^γ, e₂₃^γ, e₃₁^γ}` for `|γ| < 1`. -/
theorem cliffordWedge_eq_bivectors {γ : ℝ} (hγ : |γ| < 1) (B A : Fin 3 → (Fin 3 → ℝ) → ℂ)
    {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hA : ∀ k : Fin 3, DifferentiableAt ℝ (A k) x) :
    cliffordWedge γ B A ψ x =
      (e12Gamma γ) *ᵥ
        ((momOpScalar 0 (A 1) x - momOpScalar 1 (A 0) x + B 0 x * A 1 x - B 1 x * A 0 x) • ψ x +
          (B 0 x - A 0 x) • momOp 1 ψ x - (B 1 x - A 1 x) • momOp 0 ψ x) +
      (e23Gamma γ) *ᵥ
        ((momOpScalar 1 (A 2) x - momOpScalar 2 (A 1) x + B 1 x * A 2 x - B 2 x * A 1 x) • ψ x +
          (B 1 x - A 1 x) • momOp 2 ψ x - (B 2 x - A 2 x) • momOp 1 ψ x) +
      (e31Gamma γ) *ᵥ
        ((momOpScalar 2 (A 0) x - momOpScalar 0 (A 2) x + B 2 x * A 0 x - B 0 x * A 2 x) • ψ x +
          (B 2 x - A 2 x) • momOp 0 ψ x - (B 0 x - A 0 x) • momOp 2 ψ x) := by
  have hψd := hψ.differentiableAt (by norm_num)
  have hpair : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (j k : Fin 3),
      M *ᵥ (momOp j (fun y ↦ A k y • ψ y) x + B j x • momOp k ψ x + (B j x * A k x) • ψ x) +
      (-M) *ᵥ (momOp k (fun y ↦ A j y • ψ y) x + B k x • momOp j ψ x + (B k x * A j x) • ψ x) =
      M *ᵥ ((momOpScalar j (A k) x - momOpScalar k (A j) x +
          B j x * A k x - B k x * A j x) • ψ x +
        (B j x - A j x) • momOp k ψ x - (B k x - A k x) • momOp j ψ x) := by
    intro M j k
    rw [Matrix.neg_mulVec, ← sub_eq_add_neg, ← Matrix.mulVec_sub]
    congr 1; rw [momOp_smul j (hA k) hψd, momOp_smul k (hA j) hψd]
    ext a; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [cliffordWedge_eq_sum_ne γ B A hψ hA]
  simp only [Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, zero_add, add_zero]
  rw [eGamma_mul_zero_one, eGamma_mul_one_zero, eGamma_mul_one_two, eGamma_mul_two_one,
    eGamma_mul_two_zero hγ, eGamma_mul_zero_two hγ,
    ← hpair (e12Gamma γ) 0 1, ← hpair (e23Gamma γ) 1 2, ← hpair (e31Gamma γ) 2 0]; abel

/-! ### Coupled linearized system and `4 × 4` block Schrödinger equation -/

/-- Upper block Hamiltonian `H_γ^{AB} = (1/2) ℘_γ^B ℘_γ^A`. -/
noncomputable def hamiltonianAB (γ : ℝ) (A B : Fin 3 → (Fin 3 → ℝ) → ℂ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) : Fin 2 → ℂ :=
  (1 / 2 : ℂ) • cliffordMomentum γ B (cliffordMomentum γ A ψ) x

/-- Unfolding identity for `hamiltonianAB`. -/
lemma hamiltonianAB_def (γ : ℝ) (A B : Fin 3 → (Fin 3 → ℝ) → ℂ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) :
    hamiltonianAB γ A B ψ x =
      (1 / 2 : ℂ) • cliffordMomentum γ B (cliffordMomentum γ A ψ) x := by rw [hamiltonianAB]

/-- Lower block Hamiltonian `H_γ^{BA} = (1/2) ℘_γ^A ℘_γ^B`. -/
noncomputable def hamiltonianBA (γ : ℝ) (A B : Fin 3 → (Fin 3 → ℝ) → ℂ)
    (η : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) : Fin 2 → ℂ :=
  (1 / 2 : ℂ) • cliffordMomentum γ A (cliffordMomentum γ B η) x

/-- Unfolding identity for `hamiltonianBA`. -/
lemma hamiltonianBA_def (γ : ℝ) (A B : Fin 3 → (Fin 3 → ℝ) → ℂ)
    (η : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) :
    hamiltonianBA γ A B η x =
      (1 / 2 : ℂ) • cliffordMomentum γ A (cliffordMomentum γ B η) x := by rw [hamiltonianBA]

/-- Symmetry relation `H_γ^{BA} = H_γ^{AB}` with `A` and `B` swapped. -/
lemma hamiltonianBA_eq_hamiltonianAB (γ : ℝ) (A B : Fin 3 → (Fin 3 → ℝ) → ℂ) :
    hamiltonianBA γ A B = hamiltonianAB γ B A := by
  funext η x; rw [hamiltonianBA, hamiltonianAB]

/-- Block-diagonal `4 × 4` Hamiltonian `H_γ = diag(H_γ^{AB}, H_γ^{BA})` on `Fin 2 ⊕ Fin 2 → ℂ`. -/
noncomputable def blockHamiltonian (γ : ℝ) (A B : Fin 3 → (Fin 3 → ℝ) → ℂ)
    (Ψ : (Fin 3 → ℝ) → (Fin 2 ⊕ Fin 2 → ℂ)) (x : Fin 3 → ℝ) : Fin 2 ⊕ Fin 2 → ℂ :=
  Sum.elim (hamiltonianAB γ A B (fun y ↦ Ψ y ∘ Sum.inl) x)
    (hamiltonianBA γ A B (fun y ↦ Ψ y ∘ Sum.inr) x)

/-- Decoupling of the linearized first-order Clifford momentum system into two second-order
Schrödinger equations `H_γ^{AB} ψ = E ψ` and `H_γ^{BA} η = E η`. -/
theorem theorem4_coupled_schrodinger (γ : ℝ) (A B : Fin 3 → (Fin 3 → ℝ) → ℂ) (E : ℂ)
    {ψ η : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ}
    (hψ : DifferentiableAt ℝ ψ x) (hη : DifferentiableAt ℝ η x)
    (ha : ∀ y, cliffordMomentum γ A ψ y + (2 * I) • η y = 0)
    (hb : ∀ y, cliffordMomentum γ B η y - (I * E) • ψ y = 0) :
    hamiltonianAB γ A B ψ x = E • ψ x ∧ hamiltonianBA γ A B η x = E • η x := by
  have ha' : cliffordMomentum γ A ψ = fun y ↦ (-2 * I) • η y := funext fun y ↦ by
    simpa [neg_smul, neg_mul] using eq_neg_of_add_eq_zero_left (ha y)
  have hb' : cliffordMomentum γ B η = fun y ↦ (I * E) • ψ y := funext fun y ↦
    sub_eq_zero.mp (hb y)
  constructor
  · rw [hamiltonianAB, ha', cliffordMomentum_const_smul γ B (-2 * I) hη, hb', smul_smul, smul_smul]
    congr 1; ring_nf; rw [I_sq]; ring
  · rw [hamiltonianBA, hb', cliffordMomentum_const_smul γ A (I * E) hψ, ha', smul_smul, smul_smul]
    congr 1; ring_nf; rw [I_sq]; ring

/-- Decoupling into the `4 × 4` block-diagonal Schrödinger equation `H_γ Ψ = E Ψ`. -/
theorem theorem4_block_schrodinger (γ : ℝ) (A B : Fin 3 → (Fin 3 → ℝ) → ℂ) (E : ℂ)
    {ψ η : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ}
    (hψ : DifferentiableAt ℝ ψ x) (hη : DifferentiableAt ℝ η x)
    (ha : ∀ y, cliffordMomentum γ A ψ y + (2 * I) • η y = 0)
    (hb : ∀ y, cliffordMomentum γ B η y - (I * E) • ψ y = 0) :
    blockHamiltonian γ A B (fun y ↦ Sum.elim (ψ y) (η y)) x = E • Sum.elim (ψ x) (η x) := by
  obtain ⟨hAB, hBA⟩ := theorem4_coupled_schrodinger γ A B E hψ hη ha hb
  ext i; cases i with
  | inl a => change hamiltonianAB γ A B ψ x a = E * ψ x a; rw [hAB]; rfl
  | inr a => change hamiltonianBA γ A B η x a = E * η x a; rw [hBA]; rfl

/-- Explicit expansion of `H_γ^{AB} ψ` into diagonal `(e_j^γ)²` and off-diagonal `e_j^γ e_k^γ`
terms. -/
theorem hamiltonianAB_eq_explicit (γ : ℝ) (A B : Fin 3 → (Fin 3 → ℝ) → ℂ)
    {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hA : ∀ k : Fin 3, DifferentiableAt ℝ (A k) x) :
    hamiltonianAB γ A B ψ x =
      (1 / 2 : ℂ) •
        (∑ j : Fin 3, (eGamma γ j * eGamma γ j) *ᵥ
            (momOp j (momOp j ψ) x + momOp j (fun y ↦ A j y • ψ y) x +
              B j x • momOp j ψ x + (B j x * A j x) • ψ x) +
          ∑ j : Fin 3, ∑ k : Fin 3, if j = k then 0 else
            (eGamma γ j * eGamma γ k) *ᵥ
              (momOp j (fun y ↦ A k y • ψ y) x + B j x • momOp k ψ x + (B j x * A k x) • ψ x)) := by
  rw [hamiltonianAB, cliffordMomentum_comp_eq_contract_add_wedge γ B A hψ hA,
    cliffordContract_eq γ B A hψ hA, cliffordWedge_eq_sum_ne γ B A hψ hA]

/-- Explicit expansion of `H_γ^{BA} η` into diagonal `(e_j^γ)²` and off-diagonal `e_j^γ e_k^γ`
terms. -/
theorem hamiltonianBA_eq_explicit (γ : ℝ) (A B : Fin 3 → (Fin 3 → ℝ) → ℂ)
    {η : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ}
    (hη : ContDiffAt ℝ 2 η x) (hB : ∀ k : Fin 3, DifferentiableAt ℝ (B k) x) :
    hamiltonianBA γ A B η x =
      (1 / 2 : ℂ) •
        (∑ j : Fin 3, (eGamma γ j * eGamma γ j) *ᵥ
            (momOp j (momOp j η) x + momOp j (fun y ↦ B j y • η y) x +
              A j x • momOp j η x + (A j x * B j x) • η x) +
          ∑ j : Fin 3, ∑ k : Fin 3, if j = k then 0 else
            (eGamma γ j * eGamma γ k) *ᵥ
              (momOp j (fun y ↦ B k y • η y) x + A j x • momOp k η x + (A j x * B k x) • η x)) :=
  hamiltonianAB_eq_explicit γ B A hη hB

/-! ### Generalized 3D Rashba Hamiltonian -/

/-- Constant purely imaginary potential `A_j = -i α_j` for the generalized Rashba Hamiltonian. -/
noncomputable def rashbaPotA (α : Fin 3 → ℝ) : Fin 3 → (Fin 3 → ℝ) → ℂ :=
  fun j _ ↦ -I * (α j : ℂ)

lemma rashbaPotA_def (α : Fin 3 → ℝ) (j : Fin 3) (x : Fin 3 → ℝ) :
    rashbaPotA α j x = -I * (α j : ℂ) := by rw [rashbaPotA]

/-- Constant purely imaginary potential `B_j = i α_j` for the generalized Rashba Hamiltonian. -/
noncomputable def rashbaPotB (α : Fin 3 → ℝ) : Fin 3 → (Fin 3 → ℝ) → ℂ :=
  fun j _ ↦ I * (α j : ℂ)

lemma rashbaPotB_def (α : Fin 3 → ℝ) (j : Fin 3) (x : Fin 3 → ℝ) :
    rashbaPotB α j x = I * (α j : ℂ) := by rw [rashbaPotB]

/-- Complex-conjugation relation `A = B⋆` for the constant Rashba potentials. -/
lemma rashbaPotA_eq_star_rashbaPotB (α : Fin 3 → ℝ) (j : Fin 3) (x : Fin 3 → ℝ) :
    rashbaPotA α j x = star (rashbaPotB α j x) := by simp [rashbaPotA, rashbaPotB]

/-- Explicit generalized 3D non-Hermitian Rashba Hamiltonian obtained from `H_γ^{AB}` with
`A = B⋆ = -i α`. -/
theorem generalizedRashba_eq {γ : ℝ} (hγ : |γ| < 1) (α : Fin 3 → ℝ)
    {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} (hψ : ContDiffAt ℝ 2 ψ x) :
    hamiltonianAB γ (rashbaPotA α) (rashbaPotB α) ψ x =
      (1 / 2 : ℂ) • (∑ j : Fin 3, momOp j (momOp j ψ) x + (∑ j : Fin 3, (α j : ℂ) ^ 2) • ψ x) +
      I • ((e12Gamma γ) *ᵥ ((α 0 : ℂ) • momOp 1 ψ x - (α 1 : ℂ) • momOp 0 ψ x) +
        (e23Gamma γ) *ᵥ ((α 1 : ℂ) • momOp 2 ψ x - (α 2 : ℂ) • momOp 1 ψ x) +
        (e31Gamma γ) *ᵥ ((α 2 : ℂ) • momOp 0 ψ x - (α 0 : ℂ) • momOp 2 ψ x)) := by
  have hA : ∀ k : Fin 3, DifferentiableAt ℝ (rashbaPotA α k) x := fun _ ↦ differentiableAt_const _
  have hψd := hψ.differentiableAt (by norm_num)
  have hAmom : ∀ j k : Fin 3, momOpScalar j (rashbaPotA α k) x = 0 :=
    fun j k ↦ momOpScalar_const j _ x
  rw [hamiltonianAB, cliffordMomentum_comp_eq_contract_add_wedge γ _ _ hψ hA,
    cliffordContract_eq_of_abs_lt_one hγ _ _ hψ hA,
    cliffordWedge_eq_bivectors hγ _ _ hψ hA, smul_add]
  congr 1
  · congr 1
    rw [Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [rashbaPotA, rashbaPotB]
    rw [momOp_const_smul j (-I * (α j : ℂ)) hψd]
    ext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring_nf; rw [I_sq]; ring
  · have hpair : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℝ) (u v : Fin 2 → ℂ),
        (1 / 2 : ℂ) • M *ᵥ
            ((0 - 0 + I * (a : ℂ) * (-I * (b : ℂ)) - I * (b : ℂ) * (-I * (a : ℂ))) • ψ x +
              (I * (a : ℂ) - -I * (a : ℂ)) • u - (I * (b : ℂ) - -I * (b : ℂ)) • v) =
          I • (M *ᵥ ((a : ℂ) • u - (b : ℂ) • v)) := by
      intro M a b u v
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul]; congr 1
      ext c; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
    simp only [hAmom, rashbaPotA, rashbaPotB, smul_add]
    rw [hpair, hpair, hpair]

/-- Swapping `A` and `B` sends `α ↦ -α`, yielding `H_γ^{BA}` with opposite spin-orbit sign. -/
theorem generalizedRashbaBA_eq {γ : ℝ} (hγ : |γ| < 1) (α : Fin 3 → ℝ)
    {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} (hψ : ContDiffAt ℝ 2 ψ x) :
    hamiltonianBA γ (rashbaPotA α) (rashbaPotB α) ψ x =
      (1 / 2 : ℂ) • (∑ j : Fin 3, momOp j (momOp j ψ) x + (∑ j : Fin 3, (α j : ℂ) ^ 2) • ψ x) -
      I • ((e12Gamma γ) *ᵥ ((α 0 : ℂ) • momOp 1 ψ x - (α 1 : ℂ) • momOp 0 ψ x) +
        (e23Gamma γ) *ᵥ ((α 1 : ℂ) • momOp 2 ψ x - (α 2 : ℂ) • momOp 1 ψ x) +
        (e31Gamma γ) *ᵥ ((α 2 : ℂ) • momOp 0 ψ x - (α 0 : ℂ) • momOp 2 ψ x)) := by
  have hAeq : rashbaPotA (-α) = rashbaPotB α := funext fun j ↦ funext fun _ ↦ by
    simp [rashbaPotA, rashbaPotB]
  have hBeq : rashbaPotB (-α) = rashbaPotA α := funext fun j ↦ funext fun _ ↦ by
    simp [rashbaPotA, rashbaPotB]
  rw [hamiltonianBA_eq_hamiltonianAB, ← hAeq, ← hBeq, generalizedRashba_eq hγ (-α) hψ]
  simp only [Pi.neg_apply, Complex.ofReal_neg, neg_sq, neg_smul]
  have hneg : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ),
      M *ᵥ (-u - -v) = -(M *ᵥ (u - v)) := fun M u v ↦ by rw [← Matrix.mulVec_neg]; congr 1; abel
  rw [hneg, hneg, hneg]; simp only [← neg_add, smul_neg, sub_eq_add_neg]

/-! ### 2D non-Hermitian Rashba Hamiltonians `R^±_{±γ}` and momentum symbols -/

/-- The parameter vector `(0, 0, β)` selecting the 2D Rashba spin-orbit coupling. -/
def rashbaAlpha (β : ℝ) : Fin 3 → ℝ := ![0, 0, β]

lemma rashbaAlpha_def (β : ℝ) : rashbaAlpha β = ![0, 0, β] := by rw [rashbaAlpha]

@[simp] lemma rashbaAlpha_zero (β : ℝ) : rashbaAlpha β 0 = 0 := by rw [rashbaAlpha]; rfl
@[simp] lemma rashbaAlpha_one (β : ℝ) : rashbaAlpha β 1 = 0 := by rw [rashbaAlpha]; rfl
@[simp] lemma rashbaAlpha_two (β : ℝ) : rashbaAlpha β 2 = β := by rw [rashbaAlpha]; rfl

/-- The 2D non-Hermitian Rashba Hamiltonian `R^+_γ` acting on 3D spinor fields. -/
noncomputable def rashbaPlus (γ β : ℝ) (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) :
    Fin 2 → ℂ :=
  (1 / 2 : ℂ) • (momOp 0 (momOp 0 ψ) x + momOp 1 (momOp 1 ψ) x + ((β : ℂ) ^ 2) • ψ x) +
    (I * (β : ℂ)) • ((e31Gamma γ) *ᵥ momOp 0 ψ x - (e23Gamma γ) *ᵥ momOp 1 ψ x)

/-- Unfolding identity for `rashbaPlus`. -/
lemma rashbaPlus_def (γ β : ℝ) (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) :
    rashbaPlus γ β ψ x =
      (1 / 2 : ℂ) • (momOp 0 (momOp 0 ψ) x + momOp 1 (momOp 1 ψ) x + ((β : ℂ) ^ 2) • ψ x) +
        (I * (β : ℂ)) • ((e31Gamma γ) *ᵥ momOp 0 ψ x - (e23Gamma γ) *ᵥ momOp 1 ψ x) := by
  rw [rashbaPlus]

/-- The partner Rashba Hamiltonian `R^-_γ`, obtained by replacing `β ↦ -β`. -/
noncomputable def rashbaMinus (γ β : ℝ) (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) :
    Fin 2 → ℂ := rashbaPlus γ (-β) ψ x

/-- Unfolding identity for `rashbaMinus`. -/
lemma rashbaMinus_def (γ β : ℝ) (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) :
    rashbaMinus γ β ψ x = rashbaPlus γ (-β) ψ x := by rw [rashbaMinus]

/-- Explicit sign-flipped expansion of `rashbaMinus`. -/
lemma rashbaMinus_eq (γ β : ℝ) (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) :
    rashbaMinus γ β ψ x =
      (1 / 2 : ℂ) • (momOp 0 (momOp 0 ψ) x + momOp 1 (momOp 1 ψ) x + ((β : ℂ) ^ 2) • ψ x) -
        (I * (β : ℂ)) • ((e31Gamma γ) *ᵥ momOp 0 ψ x - (e23Gamma γ) *ᵥ momOp 1 ψ x) := by
  rw [rashbaMinus, rashbaPlus]; ext a; simp [Pi.sub_apply]; ring

/-- Purely 2D non-Hermitian Rashba Hamiltonian `R^+_γ` acting on `(Fin 2 → ℝ) → (Fin 2 → ℂ)`. -/
noncomputable def rashba2DPlus (γ β : ℝ) (ψ : (Fin 2 → ℝ) → (Fin 2 → ℂ)) (x : Fin 2 → ℝ) :
    Fin 2 → ℂ :=
  (1 / 2 : ℂ) • (momOp2D 0 (momOp2D 0 ψ) x + momOp2D 1 (momOp2D 1 ψ) x + ((β : ℂ) ^ 2) • ψ x) +
    (I * (β : ℂ)) • ((e31Gamma γ) *ᵥ momOp2D 0 ψ x - (e23Gamma γ) *ᵥ momOp2D 1 ψ x)

/-- Unfolding identity for `rashba2DPlus`. -/
lemma rashba2DPlus_def (γ β : ℝ) (ψ : (Fin 2 → ℝ) → (Fin 2 → ℂ)) (x : Fin 2 → ℝ) :
    rashba2DPlus γ β ψ x =
      (1 / 2 : ℂ) • (momOp2D 0 (momOp2D 0 ψ) x + momOp2D 1 (momOp2D 1 ψ) x +
          ((β : ℂ) ^ 2) • ψ x) +
        (I * (β : ℂ)) • ((e31Gamma γ) *ᵥ momOp2D 0 ψ x - (e23Gamma γ) *ᵥ momOp2D 1 ψ x) := by
  rw [rashba2DPlus]

/-- Purely 2D partner Rashba Hamiltonian `R^-_γ`. -/
noncomputable def rashba2DMinus (γ β : ℝ) (ψ : (Fin 2 → ℝ) → (Fin 2 → ℂ)) (x : Fin 2 → ℝ) :
    Fin 2 → ℂ := rashba2DPlus γ (-β) ψ x

/-- Unfolding identity for `rashba2DMinus`. -/
lemma rashba2DMinus_def (γ β : ℝ) (ψ : (Fin 2 → ℝ) → (Fin 2 → ℂ)) (x : Fin 2 → ℝ) :
    rashba2DMinus γ β ψ x = rashba2DPlus γ (-β) ψ x := by rw [rashba2DMinus]

/-- Reduction of `H_γ^{AB}` to `R^+_γ` for `α = (0, 0, β)` when `P₃ ψ = 0` and `P₃² ψ = 0`. -/
theorem hamiltonianAB_eq_rashbaPlus {γ : ℝ} (hγ : |γ| < 1) (β : ℝ)
    {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} (hψ : ContDiffAt ℝ 2 ψ x)
    (hP3 : momOp 2 ψ x = 0) (hP3sq : momOp 2 (momOp 2 ψ) x = 0) :
    hamiltonianAB γ (rashbaPotA (rashbaAlpha β)) (rashbaPotB (rashbaAlpha β)) ψ x =
      rashbaPlus γ β ψ x := by
  rw [generalizedRashba_eq hγ (rashbaAlpha β) hψ, rashbaPlus]
  simp only [Fin.sum_univ_three, hP3, hP3sq]
  have ha0 : rashbaAlpha β 0 = 0 := rfl
  have ha1 : rashbaAlpha β 1 = 0 := rfl
  have ha2 : rashbaAlpha β 2 = β := rfl
  rw [ha0, ha1, ha2]
  ext a; simp [Matrix.mulVec_smul, Matrix.mulVec_neg]; ring

/-- Reduction of `H_γ^{BA}` to `R^-_γ` for `α = (0, 0, β)` when `P₃ ψ = 0` and `P₃² ψ = 0`. -/
theorem hamiltonianBA_eq_rashbaMinus {γ : ℝ} (hγ : |γ| < 1) (β : ℝ)
    {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} (hψ : ContDiffAt ℝ 2 ψ x)
    (hP3 : momOp 2 ψ x = 0) (hP3sq : momOp 2 (momOp 2 ψ) x = 0) :
    hamiltonianBA γ (rashbaPotA (rashbaAlpha β)) (rashbaPotB (rashbaAlpha β)) ψ x =
      rashbaMinus γ β ψ x := by
  rw [generalizedRashbaBA_eq hγ (rashbaAlpha β) hψ, rashbaMinus_eq]
  simp only [Fin.sum_univ_three, hP3, hP3sq]
  have ha0 : rashbaAlpha β 0 = 0 := rfl
  have ha1 : rashbaAlpha β 1 = 0 := rfl
  have ha2 : rashbaAlpha β 2 = β := rfl
  rw [ha0, ha1, ha2]
  ext a; simp [Matrix.mulVec_smul, Matrix.mulVec_neg]; ring

private noncomputable def proj2CLM : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ![x 0, x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }

/-- Lifting a 2D spinor field to `ℝ³` makes `P₃` vanish and identifies `rashbaPlus` with
`rashba2DPlus`. -/
theorem rashbaPlus_lift2D (γ β : ℝ) {φ : (Fin 2 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ ![x 0, x 1]) :
    momOp 2 (fun y : Fin 3 → ℝ ↦ φ ![y 0, y 1]) x = 0 ∧
    rashbaPlus γ β (fun y : Fin 3 → ℝ ↦ φ ![y 0, y 1]) x = rashba2DPlus γ β φ ![x 0, x 1] := by
  have hp0 : proj2CLM (stdBasis3 0) = stdBasis2 0 := by
    ext i; fin_cases i <;> simp [proj2CLM, stdBasis3_apply, stdBasis2_apply]
  have hp1 : proj2CLM (stdBasis3 1) = stdBasis2 1 := by
    ext i; fin_cases i <;> simp [proj2CLM, stdBasis3_apply, stdBasis2_apply]
  have hp2 : proj2CLM (stdBasis3 2) = 0 := by
    ext i; fin_cases i <;> simp [proj2CLM, stdBasis3_apply]
  have hpart : ∀ j : Fin 3,
      partialDir j (fun y : Fin 3 → ℝ ↦ φ ![y 0, y 1]) x =
        fderiv ℝ φ ![x 0, x 1] (proj2CLM (stdBasis3 j)) := fun j ↦ by
    have h := ((hφ.differentiableAt (by norm_num)).hasFDerivAt.comp x proj2CLM.hasFDerivAt).fderiv
    have hfun : (fun y : Fin 3 → ℝ ↦ φ ![y 0, y 1]) = φ ∘ proj2CLM := rfl
    rw [partialDir, hfun, h]; rfl
  have hm0 : momOp 0 (fun y : Fin 3 → ℝ ↦ φ ![y 0, y 1]) x = momOp2D 0 φ ![x 0, x 1] := by
    rw [momOp, hpart 0, hp0]; rfl
  have hm1 : momOp 1 (fun y : Fin 3 → ℝ ↦ φ ![y 0, y 1]) x = momOp2D 1 φ ![x 0, x 1] := by
    rw [momOp, hpart 1, hp1]; rfl
  have hm2 : momOp 2 (fun y : Fin 3 → ℝ ↦ φ ![y 0, y 1]) x = 0 := by
    rw [momOp, hpart 2, hp2, map_zero, smul_zero]
  have h2nd : ∀ (a : Fin 2) (j : Fin 3) (hj : proj2CLM (stdBasis3 j) = stdBasis2 a),
      momOp j (momOp j (fun y : Fin 3 → ℝ ↦ φ ![y 0, y 1])) x =
        momOp2D a (momOp2D a φ) ![x 0, x 1] := by
    intro a j hj
    have hfd : DifferentiableAt ℝ (fderiv ℝ φ) ![x 0, x 1] :=
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hmom_d : DifferentiableAt ℝ (momOp2D a φ) ![x 0, x 1] := by
      have hfun : momOp2D a φ =
          (complexSmulCLM (-I)) ∘ (ContinuousLinearMap.apply ℝ (Fin 2 → ℂ) (stdBasis2 a)) ∘
            fderiv ℝ φ :=
        funext fun y ↦ by rw [momOp2D, partialDir2D]; rfl
      rw [hfun]
      exact (complexSmulCLM (-I)).differentiableAt.comp ![x 0, x 1]
        ((ContinuousLinearMap.apply ℝ (Fin 2 → ℂ) (stdBasis2 a)).differentiableAt.comp
          ![x 0, x 1] hfd)
    have hloc : momOp j (fun y : Fin 3 → ℝ ↦ φ ![y 0, y 1]) =ᶠ[nhds x]
        fun y : Fin 3 → ℝ ↦ momOp2D a φ ![y 0, y 1] := by
      have hC2_ev : ∀ᶠ z in nhds (proj2CLM x), DifferentiableAt ℝ φ z :=
        (hφ.eventually (by norm_num)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
      filter_upwards [proj2CLM.continuous.continuousAt.preimage_mem_nhds hC2_ev] with y hy
      have h := (hy.hasFDerivAt.comp y proj2CLM.hasFDerivAt).fderiv
      have hfun : (fun z : Fin 3 → ℝ ↦ φ ![z 0, z 1]) = φ ∘ proj2CLM := rfl
      rw [momOp, partialDir, hfun, h]; simp [ContinuousLinearMap.comp_apply, hj, momOp2D,
        partialDir2D]; rfl
    have h2 := (hmom_d.hasFDerivAt.comp x proj2CLM.hasFDerivAt).fderiv
    have hfun2 : (fun y : Fin 3 → ℝ ↦ momOp2D a φ ![y 0, y 1]) = (momOp2D a φ) ∘ proj2CLM := rfl
    rw [momOp, partialDir, hloc.fderiv_eq, hfun2, h2]
    simp [ContinuousLinearMap.comp_apply, hj, momOp2D, partialDir2D]
  exact ⟨hm2, by rw [rashbaPlus, rashba2DPlus, hm0, hm1, h2nd 0 0 hp0, h2nd 1 1 hp1]⟩

/-- At `γ = 0`, `rashbaPlus` reduces to the conventional Hermitian Rashba Hamiltonian with
standard Pauli matrices `σ₁, σ₂`. -/
theorem rashbaPlus_zero_gamma (β : ℝ) (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) :
    rashbaPlus 0 β ψ x =
      (1 / 2 : ℂ) • (momOp 0 (momOp 0 ψ) x + momOp 1 (momOp 1 ψ) x + ((β : ℂ) ^ 2) • ψ x) +
        (β : ℂ) • ((pauliMat 0) *ᵥ momOp 1 ψ x - (pauliMat 1) *ᵥ momOp 0 ψ x) := by
  rw [rashbaPlus, e31Gamma_eq_I_smul (by norm_num), e23Gamma_eq_I_smul, eGamma_zero_param,
    eGamma_zero_param]
  congr 1; ext a; simp [Matrix.smul_mulVec]; ring_nf; rw [I_sq]; ring

/-- Momentum-space `2 × 2` matrix symbol of `R^+_γ` at 2D momentum `p = (p₁, p₂)`. -/
noncomputable def rashbaSymbolPlus (γ β : ℝ) (p : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℂ) * ((p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (β : ℂ) ^ 2)) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (I * (β : ℂ)) • ((p 0 : ℂ) • e31Gamma γ - (p 1 : ℂ) • e23Gamma γ)

/-- Unfolding identity for `rashbaSymbolPlus`. -/
lemma rashbaSymbolPlus_def (γ β : ℝ) (p : Fin 2 → ℝ) :
    rashbaSymbolPlus γ β p =
      ((1 / 2 : ℂ) * ((p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (β : ℂ) ^ 2)) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (I * (β : ℂ)) • ((p 0 : ℂ) • e31Gamma γ - (p 1 : ℂ) • e23Gamma γ) := by
  rw [rashbaSymbolPlus]

/-- Momentum-space `2 × 2` matrix symbol of `R^-_γ` at 2D momentum `p = (p₁, p₂)`. -/
noncomputable def rashbaSymbolMinus (γ β : ℝ) (p : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rashbaSymbolPlus γ (-β) p

/-- Unfolding identity for `rashbaSymbolMinus`. -/
lemma rashbaSymbolMinus_def (γ β : ℝ) (p : Fin 2 → ℝ) :
    rashbaSymbolMinus γ β p = rashbaSymbolPlus γ (-β) p := by rw [rashbaSymbolMinus]

/-- Explicit sign-flipped formula for `rashbaSymbolMinus`. -/
lemma rashbaSymbolMinus_eq (γ β : ℝ) (p : Fin 2 → ℝ) :
    rashbaSymbolMinus γ β p =
      ((1 / 2 : ℂ) * ((p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (β : ℂ) ^ 2)) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (I * (β : ℂ)) • ((p 0 : ℂ) • e31Gamma γ - (p 1 : ℂ) • e23Gamma γ) := by
  rw [rashbaSymbolMinus, rashbaSymbolPlus]; ext a b; simp; ring

/-- Explicit `2 × 2` matrix entries of `rashbaSymbolPlus` for `|γ| < 1`. -/
theorem rashbaSymbolPlus_explicit {γ : ℝ} (hγ : |γ| < 1) (β : ℝ) (p : Fin 2 → ℝ) :
    let E : ℂ := (1 / 2 : ℂ) * ((p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (β : ℂ) ^ 2)
    rashbaSymbolPlus γ β p = Matrix.of (fun a b : Fin 2 ↦
      match a, b with
      | 0, 0 => E - I * (β : ℂ) * (p 1 : ℂ) * (γ : ℂ) * ((omega γ : ℂ)⁻¹)
      | 0, 1 => I * (β : ℂ) * (p 0 : ℂ) + (β : ℂ) * (p 1 : ℂ) * ((omega γ : ℂ)⁻¹)
      | 1, 0 => -I * (β : ℂ) * (p 0 : ℂ) + (β : ℂ) * (p 1 : ℂ) * ((omega γ : ℂ)⁻¹)
      | 1, 1 => E + I * (β : ℂ) * (p 1 : ℂ) * (γ : ℂ) * ((omega γ : ℂ)⁻¹)) := by
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  dsimp only; rw [rashbaSymbolPlus, e31Gamma_explicit hγ, e23Gamma_eq_I_smul, eGamma_zero_eq]
  ext a b; fin_cases a <;> fin_cases b <;>
    (simp [Matrix.of_apply]; ring_nf; simp only [I_sq, hI3]; ring)

/-- Conventional Hermitian Rashba symbol at `γ = 0`. -/
theorem rashbaSymbolPlus_zero_gamma (β : ℝ) (p : Fin 2 → ℝ) :
    rashbaSymbolPlus 0 β p =
      ((1 / 2 : ℂ) * ((p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (β : ℂ) ^ 2)) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (β : ℂ) • ((p 1 : ℂ) • pauliMat 0 - (p 0 : ℂ) • pauliMat 1) := by
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  rw [rashbaSymbolPlus, e31Gamma_eq_I_smul (by norm_num), e23Gamma_eq_I_smul,
    eGamma_zero_param, eGamma_zero_param]
  congr 1; ext a b; fin_cases a <;> fin_cases b
  · simp [pauliMat_zero, pauliMat_one]
  · simp only [Matrix.smul_apply, Matrix.sub_apply, pauliMat_zero, pauliMat_one, Matrix.of_apply,
      smul_eq_mul, mul_one]
    ring_nf; simp only [I_sq, hI3]; ring
  · simp only [Matrix.smul_apply, Matrix.sub_apply, pauliMat_zero, pauliMat_one, Matrix.of_apply,
      smul_eq_mul, mul_one]
    ring_nf; simp only [I_sq, hI3]; ring
  · simp [pauliMat_zero, pauliMat_one]

/-- Adjoint identity `(R^+_γ)† = R^+_{-γ}` for momentum-space symbols (`|γ| < 1`). -/
theorem rashbaSymbolPlus_conjTranspose {γ : ℝ} (hγ : |γ| < 1) (β : ℝ) (p : Fin 2 → ℝ) :
    (rashbaSymbolPlus γ β p)ᴴ = rashbaSymbolPlus (-γ) β p := by
  rw [rashbaSymbolPlus, rashbaSymbolPlus, conjTranspose_add, conjTranspose_smul,
    conjTranspose_smul, conjTranspose_one, conjTranspose_sub, conjTranspose_smul,
    conjTranspose_smul, e31Gamma_conjTranspose hγ, e23Gamma_conjTranspose]
  ext a b; simp; ring

/-- Adjoint identity `(R^-_γ)† = R^-_{-γ}` for momentum-space symbols (`|γ| < 1`). -/
theorem rashbaSymbolMinus_conjTranspose {γ : ℝ} (hγ : |γ| < 1) (β : ℝ) (p : Fin 2 → ℝ) :
    (rashbaSymbolMinus γ β p)ᴴ = rashbaSymbolMinus (-γ) β p :=
  rashbaSymbolPlus_conjTranspose hγ (-β) p

/-- At `γ = 0`, the Rashba symbol is Hermitian. -/
theorem isHermitian_rashbaSymbolPlus_zero (β : ℝ) (p : Fin 2 → ℝ) :
    (rashbaSymbolPlus 0 β p).IsHermitian := by
  rw [Matrix.IsHermitian, rashbaSymbolPlus_conjTranspose (by norm_num), neg_zero]

/-- For `|γ| < 1`, `γ ≠ 0`, `β ≠ 0`, and `p₂ ≠ 0`, `R^+_γ(p)` is not Hermitian. -/
theorem not_isHermitian_rashbaSymbolPlus {γ β : ℝ} {p : Fin 2 → ℝ}
    (hγ : |γ| < 1) (hγ0 : γ ≠ 0) (hβ : β ≠ 0) (hp2 : p 1 ≠ 0) :
    ¬ (rashbaSymbolPlus γ β p).IsHermitian := by
  intro hH
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).im) hH
  have hng : |-γ| < 1 := by simpa using hγ
  rw [rashbaSymbolPlus_conjTranspose hγ, rashbaSymbolPlus_explicit hng,
    rashbaSymbolPlus_explicit hγ] at h00
  simp only [Matrix.of_apply, omega_neg] at h00
  have hEim : (((1 / 2 : ℂ) * ((p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (β : ℂ) ^ 2))).im = 0 := by
    rw [show (1 / 2 : ℂ) * ((p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (β : ℂ) ^ 2) =
      (((1 / 2 : ℝ) * (p 0 ^ 2 + p 1 ^ 2 + β ^ 2) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
  have hterm : ∀ c : ℝ, (I * (β : ℂ) * (p 1 : ℂ) * (c : ℂ) * ((omega γ : ℂ)⁻¹)).im =
      β * p 1 * c * (omega γ)⁻¹ := fun c ↦ by
    rw [show I * (β : ℂ) * (p 1 : ℂ) * (c : ℂ) * ((omega γ : ℂ)⁻¹) =
      I * (((β * p 1 * c * (omega γ)⁻¹ : ℝ) : ℂ)) by push_cast; ring]
    simp [Complex.mul_im]
  rw [Complex.sub_im, Complex.sub_im, hEim, hterm (-γ), hterm γ] at h00
  have hprod : β * p 1 * γ * (omega γ)⁻¹ = 0 := by linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hβ hp2) hγ0) (inv_ne_zero (omega_ne_zero hγ)) hprod

/-- Action of `rashba2DPlus` on a plane wave `e^{i (p₁ x₁ + p₂ x₂)} v` equals multiplication by
the momentum-space symbol `rashbaSymbolPlus γ β p`. -/
theorem rashba2DPlus_planeWave (γ β : ℝ) (p : Fin 2 → ℝ) (v : Fin 2 → ℂ) (x : Fin 2 → ℝ) :
    rashba2DPlus γ β (fun y ↦ Complex.exp (I * ((p 0 * y 0 + p 1 * y 1 : ℝ) : ℂ)) • v) x =
      Complex.exp (I * ((p 0 * x 0 + p 1 * x 1 : ℝ) : ℂ)) • (rashbaSymbolPlus γ β p *ᵥ v) := by
  let L : (Fin 2 → ℝ) →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ I * ((p 0 * y 0 + p 1 * y 1 : ℝ) : ℂ)
        map_add' := fun y z ↦ by simp only [Pi.add_apply]; push_cast; ring
        map_smul' := fun r y ↦ by
          change I * ((p 0 * (r * y 0) + p 1 * (r * y 1) : ℝ) : ℂ) =
            (r : ℂ) * (I * ((p 0 * y 0 + p 1 * y 1 : ℝ) : ℂ))
          push_cast; ring }
  have hmom_pw : ∀ (j : Fin 2) (w : Fin 2 → ℂ) (y : Fin 2 → ℝ),
      momOp2D j (fun z ↦ Complex.exp (L z) • w) y = (p j : ℂ) • (Complex.exp (L y) • w) := by
    intro j w y
    have h1 : HasFDerivAt Complex.exp
        ((Complex.exp (L y)) • ContinuousLinearMap.id ℝ ℂ) (L y) := by
      convert (Complex.hasDerivAt_exp (L y)).hasFDerivAt.restrictScalars ℝ using 1
      ext z; simp [mul_comm]
    have hcomp_eq : (Complex.exp (L y) • ContinuousLinearMap.id ℝ ℂ).comp L =
        Complex.exp (L y) • L := by ext z; simp
    have hexp : HasFDerivAt (fun z ↦ Complex.exp (L z)) ((Complex.exp (L y)) • L) y := by
      rw [← hcomp_eq]
      exact h1.comp y L.hasFDerivAt
    rw [momOp2D, partialDir2D, (hexp.smul_const w).fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, smul_smul]
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · have hL0 : L (stdBasis2 0) = I * (p 0 : ℂ) := by
        simp [L, stdBasis2_apply]
      rw [hL0]
      congr 1; linear_combination -(p 0 : ℂ) * Complex.exp (L y) * I_sq
    · have hL1 : L (stdBasis2 1) = I * (p 1 : ℂ) := by
        simp [L, stdBasis2_apply]
      rw [hL1]
      congr 1; linear_combination -(p 1 : ℂ) * Complex.exp (L y) * I_sq
  have h0 : momOp2D 0 (fun z ↦ Complex.exp (L z) • v) =
      fun y ↦ Complex.exp (L y) • ((p 0 : ℂ) • v) := funext fun y ↦ by
    rw [hmom_pw 0 v y, smul_smul, mul_comm, ← smul_smul]
  have h1 : momOp2D 1 (fun z ↦ Complex.exp (L z) • v) =
      fun y ↦ Complex.exp (L y) • ((p 1 : ℂ) • v) := funext fun y ↦ by
    rw [hmom_pw 1 v y, smul_smul, mul_comm, ← smul_smul]
  rw [rashba2DPlus, rashbaSymbolPlus, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  change (1 / 2 : ℂ) • (momOp2D 0 (momOp2D 0 (fun z ↦ Complex.exp (L z) • v)) x +
      momOp2D 1 (momOp2D 1 (fun z ↦ Complex.exp (L z) • v)) x +
      ((β : ℂ) ^ 2) • (Complex.exp (L x) • v)) +
    (I * (β : ℂ)) • (e31Gamma γ *ᵥ momOp2D 0 (fun z ↦ Complex.exp (L z) • v) x -
      e23Gamma γ *ᵥ momOp2D 1 (fun z ↦ Complex.exp (L z) • v) x) = _
  rw [h0, h1, hmom_pw 0, hmom_pw 1]
  have hLx : L x = I * ((p 0 * x 0 + p 1 * x 1 : ℝ) : ℂ) := rfl
  ext a; simp [hLx, Matrix.mulVec_smul]; ring

/-- Operator-level non-Hermiticity: for `|γ| < 1`, `γ ≠ 0`, and `β ≠ 0`, `R^+_γ ≠ R^+_{-γ}`. -/
theorem rashba2DPlus_ne_neg_gamma {γ β : ℝ} (hγ : |γ| < 1) (hγ0 : γ ≠ 0) (hβ : β ≠ 0) :
    rashba2DPlus γ β ≠ rashba2DPlus (-γ) β := by
  intro heq
  apply not_isHermitian_rashbaSymbolPlus hγ hγ0 hβ (p := ![0, 1]) (by norm_num)
  rw [Matrix.IsHermitian, rashbaSymbolPlus_conjTranspose hγ]
  ext a b
  have hval := congrArg (fun op ↦
    op (fun y ↦ Complex.exp (I * ((![0, 1] 0 * y 0 + ![0, 1] 1 * y 1 : ℝ) : ℂ)) •
      Pi.single b 1) 0 a) heq
  rw [rashba2DPlus_planeWave, rashba2DPlus_planeWave] at hval
  simpa [Matrix.mulVec_single] using hval.symm

/-- Similarity conjugation `S(γ) R^+_0(p) S(γ)⁻¹ = R^+_γ(p)` for `|γ| < 1`. -/
theorem gammaSimilarity_conj_rashbaSymbolPlus {γ : ℝ} (hγ : |γ| < 1) (β : ℝ) (p : Fin 2 → ℝ) :
    gammaSimilarity γ * rashbaSymbolPlus 0 β p * (gammaSimilarity γ)⁻¹ =
      rashbaSymbolPlus γ β p := by
  have hS : IsUnit (gammaSimilarity γ).det := by
    rw [gammaSimilarity_det, isUnit_iff_ne_zero]
    exact Complex.ofReal_ne_zero.mpr (omega_ne_zero hγ)
  have h1 : gammaSimilarity γ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * (gammaSimilarity γ)⁻¹ = 1 := by
    rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ hS]
  have h31 : gammaSimilarity γ * e31Gamma 0 * (gammaSimilarity γ)⁻¹ = e31Gamma γ := by
    rw [e31Gamma_eq_I_smul (by norm_num), e31Gamma_eq_I_smul hγ, eGamma_zero_param,
      Matrix.mul_smul, Matrix.smul_mul, gammaSimilarity_conj_pauli hγ]
  have h23 : gammaSimilarity γ * e23Gamma 0 * (gammaSimilarity γ)⁻¹ = e23Gamma γ := by
    rw [e23Gamma_eq_I_smul, e23Gamma_eq_I_smul, eGamma_zero_param,
      Matrix.mul_smul, Matrix.smul_mul, gammaSimilarity_conj_pauli hγ]
  rw [rashbaSymbolPlus, rashbaSymbolPlus, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, h1, h31, h23]

/-- Isospectrality of `R^+_γ` and `R^+_0`: their characteristic polynomials coincide for
`|γ| < 1`. -/
theorem rashbaSymbolPlus_charpoly_eq_zero {γ : ℝ} (hγ : |γ| < 1) (β : ℝ) (p : Fin 2 → ℝ) :
    (rashbaSymbolPlus γ β p).charpoly = (rashbaSymbolPlus 0 β p).charpoly := by
  have hS : IsUnit (gammaSimilarity γ).det := by
    rw [gammaSimilarity_det, isUnit_iff_ne_zero]
    exact Complex.ofReal_ne_zero.mpr (omega_ne_zero hγ)
  rw [← gammaSimilarity_conj_rashbaSymbolPlus hγ, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hS, Matrix.one_mul]

/-- Trace of `R^+_γ(p)` equals `p₁² + p₂² + β²`, independent of `γ`. -/
theorem rashbaSymbolPlus_trace {γ : ℝ} (hγ : |γ| < 1) (β : ℝ) (p : Fin 2 → ℝ) :
    (rashbaSymbolPlus γ β p).trace = (p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (β : ℂ) ^ 2 := by
  rw [rashbaSymbolPlus_explicit hγ, Matrix.trace_fin_two]; simp only [Matrix.of_apply]; ring

/-- Determinant of `R^+_γ(p)` equals `E² - β² (p₁² + p₂²)`, independent of `γ`. -/
theorem rashbaSymbolPlus_det {γ : ℝ} (hγ : |γ| < 1) (β : ℝ) (p : Fin 2 → ℝ) :
    (rashbaSymbolPlus γ β p).det =
      ((1 / 2 : ℂ) * ((p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (β : ℂ) ^ 2)) ^ 2 -
        (β : ℂ) ^ 2 * ((p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2) := by
  have hω : (omega γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omega_ne_zero hγ)
  have hsq : (omega γ : ℂ) ^ 2 = 1 - (γ : ℂ) ^ 2 := by exact_mod_cast omega_sq hγ
  have hmain : ((omega γ : ℂ)⁻¹) ^ 2 * (1 - (γ : ℂ) ^ 2) = 1 := by
    rw [inv_pow]; field_simp [hω]; linear_combination -hsq
  rw [rashbaSymbolPlus_explicit hγ, Matrix.det_fin_two]; simp only [Matrix.of_apply]
  linear_combination -(β : ℂ) ^ 2 * (p 1 : ℂ) ^ 2 * hmain +
    (β : ℂ) ^ 2 * ((p 0 : ℂ) ^ 2 - (p 1 : ℂ) ^ 2 * (γ : ℂ) ^ 2 * ((omega γ : ℂ)⁻¹) ^ 2) * I_sq

/-! ### Magnetic-field extension, exact Zeeman expansion, and remark counterexample -/

/-- Electromagnetic potential `Q_j = A^v_j + s · i α_j` with `A^v = (A^v₁, A^v₂, 0)`. -/
noncomputable def magPot (Av : Fin 2 → (Fin 3 → ℝ) → ℂ) (α : Fin 3 → ℝ) (s : ℝ)
    (j : Fin 3) (x : Fin 3 → ℝ) : ℂ :=
  (match j with | 0 => Av 0 x | 1 => Av 1 x | 2 => 0) + (s : ℂ) * I * (α j : ℂ)

lemma magPot_def (Av : Fin 2 → (Fin 3 → ℝ) → ℂ) (α : Fin 3 → ℝ) (s : ℝ)
    (j : Fin 3) (x : Fin 3 → ℝ) :
    magPot Av α s j x =
      (match j with | 0 => Av 0 x | 1 => Av 1 x | 2 => 0) + (s : ℂ) * I * (α j : ℂ) := by
  fin_cases j <;> simp [magPot]

/-- Clifford momentum in a magnetic field `℘_γ^{A^v + s i α}`. -/
noncomputable def wpMag (γ : ℝ) (Av : Fin 2 → (Fin 3 → ℝ) → ℂ) (α : Fin 3 → ℝ) (s : ℝ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) : Fin 2 → ℂ :=
  cliffordMomentum γ (magPot Av α s) ψ x

/-- Unfolding identity for `wpMag`. -/
lemma wpMag_def (γ : ℝ) (Av : Fin 2 → (Fin 3 → ℝ) → ℂ) (α : Fin 3 → ℝ) (s : ℝ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) :
    wpMag γ Av α s ψ x = cliffordMomentum γ (magPot Av α s) ψ x := by rw [wpMag]

/-- Perpendicular magnetic field `B₃ = ∂₁ A^v₂ - ∂₂ A^v₁ = i (P × A^v)₃`. -/
noncomputable def magFieldB3 (Av : Fin 2 → (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  partialDirScalar 0 (Av 1) x - partialDirScalar 1 (Av 0) x

/-- Identity `B₃ = i (P₁ A^v₂ - P₂ A^v₁)` matching `B = i P × A^v`. -/
lemma magFieldB3_eq_I_curl (Av : Fin 2 → (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) :
    magFieldB3 Av x = I * (momOpScalar 0 (Av 1) x - momOpScalar 1 (Av 0) x) := by
  simp only [magFieldB3, momOpScalar]; ring_nf; rw [I_sq]; ring

/-- Magnetic Rashba Hamiltonian `H^+ = (1/2) ℘^+ ℘^-` with vector potential `A^v`. -/
noncomputable def rashbaMagPlus (γ β : ℝ) (Av : Fin 2 → (Fin 3 → ℝ) → ℂ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) : Fin 2 → ℂ :=
  (1 / 2 : ℂ) • wpMag γ Av (rashbaAlpha β) 1 (wpMag γ Av (rashbaAlpha β) (-1) ψ) x

/-- Partner magnetic Rashba Hamiltonian `H^- = (1/2) ℘^- ℘^+` with vector potential `A^v`. -/
noncomputable def rashbaMagMinus (γ β : ℝ) (Av : Fin 2 → (Fin 3 → ℝ) → ℂ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) : Fin 2 → ℂ :=
  (1 / 2 : ℂ) • wpMag γ Av (rashbaAlpha β) (-1) (wpMag γ Av (rashbaAlpha β) 1 ψ) x

/-- Unfolding identity for `rashbaMagPlus`. -/
lemma rashbaMagPlus_def (γ β : ℝ) (Av : Fin 2 → (Fin 3 → ℝ) → ℂ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) :
    rashbaMagPlus γ β Av ψ x =
      (1 / 2 : ℂ) • wpMag γ Av (rashbaAlpha β) 1 (wpMag γ Av (rashbaAlpha β) (-1) ψ) x := by
  rw [rashbaMagPlus]

/-- Unfolding identity for `rashbaMagMinus`. -/
lemma rashbaMagMinus_def (γ β : ℝ) (Av : Fin 2 → (Fin 3 → ℝ) → ℂ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) :
    rashbaMagMinus γ β Av ψ x =
      (1 / 2 : ℂ) • wpMag γ Av (rashbaAlpha β) (-1) (wpMag γ Av (rashbaAlpha β) 1 ψ) x := by
  rw [rashbaMagMinus]

private lemma rashbaMag_eq_aux {γ : ℝ} (hγ : |γ| < 1) (β s : ℝ) (hs : s ^ 2 = 1)
    (Av : Fin 2 → (Fin 3 → ℝ) → ℂ) {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x)
    (hAv0 : DifferentiableAt ℝ (Av 0) x) (hAv1 : DifferentiableAt ℝ (Av 1) x)
    (hB1 : partialDirScalar 2 (Av 1) x = 0) (hB2 : partialDirScalar 2 (Av 0) x = 0)
    (hP3 : momOp 2 ψ x = 0) (hP3sq : momOp 2 (momOp 2 ψ) x = 0) :
    let cov1 := fun f y ↦ momOp 0 f y + Av 0 y • f y
    let cov2 := fun f y ↦ momOp 1 f y + Av 1 y • f y
    (1 / 2 : ℂ) • wpMag γ Av (rashbaAlpha β) s (wpMag γ Av (rashbaAlpha β) (-s) ψ) x =
      (1 / 2 : ℂ) • (cov1 (cov1 ψ) x + cov2 (cov2 ψ) x + ((β : ℂ) ^ 2) • ψ x) +
        ((s : ℂ) * I * (β : ℂ)) • ((e31Gamma γ) *ᵥ cov1 ψ x - (e23Gamma γ) *ᵥ cov2 ψ x) +
        ((1 / 2 : ℂ) * magFieldB3 Av x) • ((eGamma γ 2) *ᵥ ψ x) := by
  dsimp only
  have hψd := hψ.differentiableAt (by norm_num)
  have hQ0 : ∀ t : ℝ, magPot Av (rashbaAlpha β) t 0 = Av 0 := fun t ↦ funext fun y ↦ by
    simp [magPot, rashbaAlpha]
  have hQ1 : ∀ t : ℝ, magPot Av (rashbaAlpha β) t 1 = Av 1 := fun t ↦ funext fun y ↦ by
    simp [magPot, rashbaAlpha]
  have hQ2 : ∀ t : ℝ, magPot Av (rashbaAlpha β) t 2 = fun _ ↦ (t : ℂ) * I * (β : ℂ) :=
    fun t ↦ funext fun y ↦ by
      have ha2 : rashbaAlpha β 2 = β := rfl
      simp [magPot, ha2]
  have hAm : ∀ k : Fin 3, DifferentiableAt ℝ (magPot Av (rashbaAlpha β) (-s) k) x := fun k ↦ by
    match k with
    | 0 => rw [hQ0]; exact hAv0
    | 1 => rw [hQ1]; exact hAv1
    | 2 => rw [hQ2]; exact differentiableAt_const _
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hP2_Av0 : momOpScalar 2 (Av 0) x = 0 := by simp [momOpScalar, hB2]
  have hP2_Av1 : momOpScalar 2 (Av 1) x = 0 := by simp [momOpScalar, hB1]
  have hwp_comp :
      wpMag γ Av (rashbaAlpha β) s (wpMag γ Av (rashbaAlpha β) (-s) ψ) x =
        cliffordMomentum γ (magPot Av (rashbaAlpha β) s)
          (cliffordMomentum γ (magPot Av (rashbaAlpha β) (-s)) ψ) x := rfl
  rw [hwp_comp, cliffordMomentum_comp_eq_contract_add_wedge γ _ _ hψ hAm,
    cliffordContract_eq_of_abs_lt_one hγ _ _ hψ hAm,
    cliffordWedge_eq_bivectors hγ _ _ hψ hAm, smul_add]
  have hcontract :
      (∑ j : Fin 3, (momOp j (momOp j ψ) x +
          momOp j (fun y ↦ magPot Av (rashbaAlpha β) (-s) j y • ψ y) x +
          magPot Av (rashbaAlpha β) s j x • momOp j ψ x +
          (magPot Av (rashbaAlpha β) s j x * magPot Av (rashbaAlpha β) (-s) j x) • ψ x)) =
        (momOp 0 (fun y ↦ momOp 0 ψ y + Av 0 y • ψ y) x +
            Av 0 x • (momOp 0 ψ x + Av 0 x • ψ x)) +
          (momOp 1 (fun y ↦ momOp 1 ψ y + Av 1 y • ψ y) x +
            Av 1 x • (momOp 1 ψ x + Av 1 x • ψ x)) +
          ((β : ℂ) ^ 2) • ψ x := by
    simp only [Fin.sum_univ_three, hQ0, hQ1, hQ2, hP3, hP3sq, smul_zero, add_zero]
    rw [momOp_add 0 (differentiableAt_momOp 0 hψ) (differentiableAt_smul_spinor hAv0 hψd),
      momOp_add 1 (differentiableAt_momOp 1 hψ) (differentiableAt_smul_spinor hAv1 hψd),
      momOp_const_smul 2 (((-s : ℝ) : ℂ) * I * (β : ℂ)) hψd, hP3, smul_zero, zero_add]
    ext a; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Complex.ofReal_neg]
    linear_combination ((β : ℂ) ^ 2 * ψ x a) * hsC -
      ((s : ℂ) ^ 2 * (β : ℂ) ^ 2 * ψ x a) * I_sq
  rw [hcontract]
  rw [add_assoc ((1 / 2 : ℂ) • _)]
  congr 1
  simp only [hQ0, hQ1, hQ2, hP2_Av0, hP2_Av1, hP3, momOpScalar_const, smul_zero,
    Complex.ofReal_neg, zero_add, add_zero, sub_zero]
  rw [e12Gamma_eq_I_smul, magFieldB3_eq_I_curl]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]
  ext a; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Exact expansion of `(1/2) ℘^+ ℘^-` in a perpendicular magnetic field `B = (0, 0, B₃)`,
showing both the `(1/2) β²` shift and the `(1/2) e₃^γ B₃` Zeeman coefficient. -/
theorem rashbaMagPlus_eq {γ : ℝ} (hγ : |γ| < 1) (β : ℝ) (Av : Fin 2 → (Fin 3 → ℝ) → ℂ)
    {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} (hψ : ContDiffAt ℝ 2 ψ x)
    (hAv0 : DifferentiableAt ℝ (Av 0) x) (hAv1 : DifferentiableAt ℝ (Av 1) x)
    (hB1 : partialDirScalar 2 (Av 1) x = 0) (hB2 : partialDirScalar 2 (Av 0) x = 0)
    (hP3 : momOp 2 ψ x = 0) (hP3sq : momOp 2 (momOp 2 ψ) x = 0) :
    let cov1 := fun f y ↦ momOp 0 f y + Av 0 y • f y
    let cov2 := fun f y ↦ momOp 1 f y + Av 1 y • f y
    rashbaMagPlus γ β Av ψ x =
      (1 / 2 : ℂ) • (cov1 (cov1 ψ) x + cov2 (cov2 ψ) x + ((β : ℂ) ^ 2) • ψ x) +
        (I * (β : ℂ)) • ((e31Gamma γ) *ᵥ cov1 ψ x - (e23Gamma γ) *ᵥ cov2 ψ x) +
        ((1 / 2 : ℂ) * magFieldB3 Av x) • ((eGamma γ 2) *ᵥ ψ x) := by
  simpa [rashbaMagPlus] using
    rashbaMag_eq_aux hγ β 1 (by norm_num) Av hψ hAv0 hAv1 hB1 hB2 hP3 hP3sq

/-- Exact expansion of `(1/2) ℘^- ℘^+` in a perpendicular magnetic field `B = (0, 0, B₃)`. -/
theorem rashbaMagMinus_eq {γ : ℝ} (hγ : |γ| < 1) (β : ℝ) (Av : Fin 2 → (Fin 3 → ℝ) → ℂ)
    {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} (hψ : ContDiffAt ℝ 2 ψ x)
    (hAv0 : DifferentiableAt ℝ (Av 0) x) (hAv1 : DifferentiableAt ℝ (Av 1) x)
    (hB1 : partialDirScalar 2 (Av 1) x = 0) (hB2 : partialDirScalar 2 (Av 0) x = 0)
    (hP3 : momOp 2 ψ x = 0) (hP3sq : momOp 2 (momOp 2 ψ) x = 0) :
    let cov1 := fun f y ↦ momOp 0 f y + Av 0 y • f y
    let cov2 := fun f y ↦ momOp 1 f y + Av 1 y • f y
    rashbaMagMinus γ β Av ψ x =
      (1 / 2 : ℂ) • (cov1 (cov1 ψ) x + cov2 (cov2 ψ) x + ((β : ℂ) ^ 2) • ψ x) -
        (I * (β : ℂ)) • ((e31Gamma γ) *ᵥ cov1 ψ x - (e23Gamma γ) *ᵥ cov2 ψ x) +
        ((1 / 2 : ℂ) * magFieldB3 Av x) • ((eGamma γ 2) *ᵥ ψ x) := by
  have h := rashbaMag_eq_aux hγ β (-1) (by norm_num) Av hψ hAv0 hAv1 hB1 hB2 hP3 hP3sq
  dsimp only at h ⊢
  rw [neg_neg] at h
  rw [rashbaMagMinus, h]
  ext a; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg,
    Complex.ofReal_one]; ring

/-- Right-hand side of the printed magnetic-field formula (omitting `(1/2) β²` and using
coefficient `1` on `e₃^γ B₃`). -/
noncomputable def rashbaMagPrintedRHS (γ β : ℝ) (Av : Fin 2 → (Fin 3 → ℝ) → ℂ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ) : Fin 2 → ℂ :=
  let cov1 := fun f y ↦ momOp 0 f y + Av 0 y • f y
  let cov2 := fun f y ↦ momOp 1 f y + Av 1 y • f y
  (1 / 2 : ℂ) • (cov1 (cov1 ψ) x + cov2 (cov2 ψ) x) +
    (I * (β : ℂ)) • ((e31Gamma γ) *ᵥ cov1 ψ x - (e23Gamma γ) *ᵥ cov2 ψ x) +
    (magFieldB3 Av x) • ((eGamma γ 2) *ᵥ ψ x)

/-- Landau-gauge counterexample showing that the printed magnetic-field identity disagrees with
both `(1/2) ℘^+ ℘^-` and `℘^+ ℘^-` on smooth `x₃`-independent fields with uniform `B₃ = 1`. -/
theorem counterexample_magnetic_field_remark :
    let Av : Fin 2 → (Fin 3 → ℝ) → ℂ := fun i x ↦ match i with | 0 => 0 | 1 => (x 0 : ℂ)
    let ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ) := fun _ ↦ ![1, 0]
    ContDiff ℝ 2 ψ ∧ (∀ i, ContDiff ℝ 2 (Av i)) ∧ magFieldB3 Av 0 = 1 ∧
      rashbaMagPlus 0 2 Av ψ 0 ≠ rashbaMagPrintedRHS 0 2 Av ψ 0 ∧
      wpMag 0 Av (rashbaAlpha 2) 1 (wpMag 0 Av (rashbaAlpha 2) (-1) ψ) 0 ≠
        rashbaMagPrintedRHS 0 2 Av ψ 0 := by
  let Av : Fin 2 → (Fin 3 → ℝ) → ℂ := fun i x ↦ match i with | 0 => 0 | 1 => (x 0 : ℂ)
  let ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ) := fun _ ↦ ![1, 0]
  let L0 : (Fin 3 → ℝ) →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ (x 0 : ℂ)
        map_add' := fun x y ↦ by simp
        map_smul' := fun r x ↦ by simp }
  have hAv1_eq : Av 1 = L0 := rfl
  have hC2_Av : ∀ i, ContDiff ℝ 2 (Av i) := fun i ↦ by
    fin_cases i
    · exact contDiff_const
    · rw [hAv1_eq]; exact L0.contDiff
  have hB3 : magFieldB3 Av 0 = 1 := by
    have h0 : partialDirScalar 1 (Av 0) 0 = 0 := partialDirScalar_const 1 0 0
    have h1 : partialDirScalar 0 (Av 1) 0 = 1 := by
      rw [partialDirScalar, hAv1_eq, L0.fderiv]
      simp [L0, stdBasis3_apply]
    rw [magFieldB3, h0, h1, sub_zero]
  have hB1 : partialDirScalar 2 (Av 1) 0 = 0 := by
    rw [partialDirScalar, hAv1_eq, L0.fderiv]; simp [L0, stdBasis3_apply]
  have hB2 : partialDirScalar 2 (Av 0) 0 = 0 := partialDirScalar_const 2 0 0
  have hcov1 : (fun y ↦ momOp 0 ψ y + Av 0 y • ψ y) = fun _ ↦ 0 := funext fun y ↦ by
    simp [ψ, Av]
  have hcov2 : (fun y ↦ momOp 1 ψ y + Av 1 y • ψ y) = fun y ↦ L0 y • (![1, 0] : Fin 2 → ℂ) :=
    funext fun y ↦ by simp [ψ, Av, L0]
  have hcov2_sq : momOp 1 (fun y ↦ momOp 1 ψ y + Av 1 y • ψ y) 0 +
      Av 1 0 • (momOp 1 ψ 0 + Av 1 0 • ψ 0) = 0 := by
    rw [hcov2]
    have hd : partialDirScalar 1 L0 0 = 0 := by
      rw [partialDirScalar, L0.fderiv]; simp [L0, stdBasis3_apply]
    have hm : momOp 1 (fun y ↦ L0 y • (![1, 0] : Fin 2 → ℂ)) 0 = 0 := by
      rw [momOp_smul 1 L0.differentiableAt (differentiableAt_const _), momOpScalar, hd,
        momOp_const]; simp
    rw [hm]; simp [Av]
  have hP3 : momOp 2 ψ 0 = 0 := momOp_const 2 (![1, 0] : Fin 2 → ℂ) 0
  have hP3sq : momOp 2 (momOp 2 ψ) 0 = 0 := by
    have hfun : momOp 2 ψ = fun _ ↦ 0 := funext fun y ↦ momOp_const 2 (![1, 0] : Fin 2 → ℂ) y
    rw [hfun, momOp_const]
  have hexact := rashbaMagPlus_eq (by norm_num : |(0 : ℝ)| < 1) 2 Av (x := 0)
    contDiff_const.contDiffAt ((hC2_Av 0).contDiffAt.differentiableAt (by norm_num))
    ((hC2_Av 1).contDiffAt.differentiableAt (by norm_num)) hB1 hB2 hP3 hP3sq
  dsimp only at hexact
  have hcov1_0 : momOp 0 ψ 0 + Av 0 0 • ψ 0 = 0 := congrFun hcov1 0
  have hcov2_0 : momOp 1 ψ 0 + Av 1 0 • ψ 0 = 0 := by simp [ψ, Av]
  have hcov1_sq : momOp 0 (fun y ↦ momOp 0 ψ y + Av 0 y • ψ y) 0 +
      Av 0 0 • (momOp 0 ψ 0 + Av 0 0 • ψ 0) = 0 := by
    rw [hcov1, momOp_const, hcov1_0]; simp
  have he2 : eGamma 0 2 *ᵥ (![1, 0] : Fin 2 → ℂ) = ![1, 0] := by
    rw [eGamma_zero_param]; ext a; fin_cases a <;>
      simp [pauliMat_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hplus_val : rashbaMagPlus 0 2 Av ψ 0 0 = (5 / 2 : ℂ) := by
    have h0 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) hexact
    rw [hcov1_sq, hcov2_sq, hcov1_0, hcov2_0, hB3, he2] at h0
    simp only [zero_add, Matrix.mulVec_zero, sub_self, smul_zero, add_zero, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
    rw [h0]; norm_num
  have hprint_val : rashbaMagPrintedRHS 0 2 Av ψ 0 0 = 1 := by
    have h0 : rashbaMagPrintedRHS 0 2 Av ψ 0 =
        (1 / 2 : ℂ) • ((momOp 0 (fun y ↦ momOp 0 ψ y + Av 0 y • ψ y) 0 +
          Av 0 0 • (momOp 0 ψ 0 + Av 0 0 • ψ 0)) +
          (momOp 1 (fun y ↦ momOp 1 ψ y + Av 1 y • ψ y) 0 +
          Av 1 0 • (momOp 1 ψ 0 + Av 1 0 • ψ 0))) +
        (I * (2 : ℂ)) • ((e31Gamma 0) *ᵥ (momOp 0 ψ 0 + Av 0 0 • ψ 0) -
          (e23Gamma 0) *ᵥ (momOp 1 ψ 0 + Av 1 0 • ψ 0)) +
        (magFieldB3 Av 0) • ((eGamma 0 2) *ᵥ ψ 0) := rfl
    rw [h0, hcov1_sq, hcov2_sq, hcov1_0, hcov2_0, hB3, he2]
    simp
  have hunscaled_val :
      wpMag 0 Av (rashbaAlpha 2) 1 (wpMag 0 Av (rashbaAlpha 2) (-1) ψ) 0 0 = 5 := by
    have h2 : rashbaMagPlus 0 2 Av ψ 0 0 =
        (1 / 2 : ℂ) * wpMag 0 Av (rashbaAlpha 2) 1 (wpMag 0 Av (rashbaAlpha 2) (-1) ψ) 0 0 := rfl
    rw [hplus_val] at h2
    linear_combination -2 * h2
  refine ⟨contDiff_const, hC2_Av, hB3, ?_, ?_⟩
  · intro heq; have h0 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) heq
    rw [hplus_val, hprint_val] at h0; norm_num at h0
  · intro heq; have h0 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) heq
    rw [hunscaled_val, hprint_val] at h0; norm_num at h0

/-- Time-reversal conjugation of the `γ`-deformed generators: `T⁻¹ e_m^γ T = -e_m^{-γ}`, where
`T(v) = (-v₂⋆, v₁⋆)` and `T⁻¹(v) = (v₂⋆, -v₁⋆)`. -/
theorem eGamma_timeRev_conj (γ : ℝ) (i : Fin 3) (v : Fin 2 → ℂ) :
    let T : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun w ↦ ![-star (w 1), star (w 0)]
    let Tinv : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun w ↦ ![star (w 1), -star (w 0)]
    Tinv ((eGamma γ i) *ᵥ T v) = (-eGamma (-γ) i) *ᵥ v := by
  dsimp only
  fin_cases i
  · ext a; rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
    · simp [eGamma_zero_eq, omega_neg, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [eGamma_zero_eq, omega_neg, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · ext a; fin_cases a <;>
      simp [eGamma_one_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext a; rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
    · simp [eGamma_two_eq, omega_neg, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [eGamma_two_eq, omega_neg, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- `T`-pseudo-Hermiticity of the Zeeman term under time reversal `B₃ ↦ -B₃`:
`T⁻¹ (e₃^γ (-B₃)) T = (e₃^γ B₃)†`. -/
theorem zeeman_timeRev_pseudoHermitian (γ B3 : ℝ) (v : Fin 2 → ℂ) :
    let T : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun w ↦ ![-star (w 1), star (w 0)]
    let Tinv : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun w ↦ ![star (w 1), -star (w 0)]
    Tinv ((((-B3 : ℝ) : ℂ) • eGamma γ 2) *ᵥ T v) = (((B3 : ℂ) • eGamma γ 2)ᴴ) *ᵥ v := by
  dsimp only
  have hTinv_smul : ∀ (r : ℝ) (w : Fin 2 → ℂ),
      (![star (((r : ℂ) • w) 1), -star (((r : ℂ) • w) 0)] : Fin 2 → ℂ) =
        (r : ℂ) • ![star (w 1), -star (w 0)] := fun r w ↦ by
    ext a; fin_cases a <;> simp
  have hconj := eGamma_timeRev_conj γ 2 v
  dsimp only at hconj
  rw [Matrix.smul_mulVec, hTinv_smul (-B3), hconj, conjTranspose_smul, eGamma_conjTranspose]
  ext a; simp [Matrix.neg_mulVec, Matrix.smul_mulVec]

/-- Effective magnetic-field rewrite `i β (e₃₁^γ P₁ - e₂₃^γ P₂) = β (P₂ e₁^γ - P₁ e₂^γ)`
(`β Ω · e^γ` with `Ω = P₂ u₁ - P₁ u₂`, Section 8) for `|γ| < 1`. -/
theorem rashbaInteraction_eq_omega_dot_eGamma {γ : ℝ} (hγ : |γ| < 1) (β : ℝ)
    (ψ : (Fin 2 → ℝ) → (Fin 2 → ℂ)) (x : Fin 2 → ℝ) :
    (I * (β : ℂ)) • ((e31Gamma γ) *ᵥ momOp2D 0 ψ x - (e23Gamma γ) *ᵥ momOp2D 1 ψ x) =
      (β : ℂ) • ((eGamma γ 0) *ᵥ momOp2D 1 ψ x - (eGamma γ 1) *ᵥ momOp2D 0 ψ x) := by
  rw [e31Gamma_eq_I_smul hγ, e23Gamma_eq_I_smul]
  ext a
  simp only [Matrix.smul_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring_nf; rw [I_sq]; ring

end Papers.arxiv_2304_08097
