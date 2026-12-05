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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2304_08097.CliffordBasic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Galilei Group and Covariance of the Free 3D Schrödinger Equation

Formalization of the first half of Section 3 (`\label{sectionlevy}`, lines 180–216) of Arindam
Chakraborty, *Bi-orthogonal spinors associated to $\mathcal{T}$-pseudo-Hermitian Rashba
Hamiltonian : Time reversal in Clifford Algebra $Cl_3(\mathbb{R})$ and Pseudo-Supersymmetry*
(`arXiv:2304.08097v1`), under standard Lean axioms.

## Main declarations

- `partialX`, `partialT`, `laplacian3`: spatial and temporal partial derivatives and the 3D
  Euclidean Laplacian.
- `GalileiTransform`, `galileiAct`, `HomogeneousGalilei`, `homogeneousGalileiSubgroup`,
  `spacetimeTranslationSubgroup`, `galileiTransform_equiv_semidirect`,
  `homogeneousGalilei_equiv_semidirect`: Definition 3 and Remark 2 on $G(1,3)$, $HG(1,3)$, and
  their semidirect product decompositions.
- `IsFreeSchrodingerSolution`, `galileiPhase`, `galileiTransformWave`,
  `galileiTransformWave_probDensity`, `galileiPhaseTransform_timeDeriv`,
  `galileiPhaseTransform_spaceDeriv`, `galileiPhaseTransform_laplacian`,
  `galilei_covariance_freeSchrodinger`, `galilei_phase_unique`: Theorem 2 on Galilean covariance
  of the 3D free Schrödinger equation, chain-rule identities, probability density invariance, and
  uniqueness of the ray-representation phase modulo an additive constant.
-/

public section

open Matrix Complex
open scoped Matrix

namespace Papers.arxiv_2304_08097

/-! ### Spatial and temporal differential operators -/

/-- Spatial partial derivative along coordinate `j : Fin 3` via `fderiv`. -/
noncomputable def partialX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin 3) (f : (Fin 3 → ℝ) → E) (x : Fin 3 → ℝ) : E :=
  fderiv ℝ f x (Pi.single j 1)

lemma partialX_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin 3) (f : (Fin 3 → ℝ) → E) (x : Fin 3 → ℝ) :
    partialX j f x = fderiv ℝ f x (Pi.single j 1) := by rw [partialX]

/-- Time partial derivative of a spacetime field `f : (Fin 3 → ℝ) → ℝ → E`. -/
noncomputable def partialT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 3 → ℝ) → ℝ → E) (x : Fin 3 → ℝ) (t : ℝ) : E :=
  deriv (f x) t

/-- Three-dimensional Euclidean Laplacian `∑ j, ∂²_{x_j} f`. -/
noncomputable def laplacian3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 3 → ℝ) → E) (x : Fin 3 → ℝ) : E :=
  ∑ j : Fin 3, partialX j (partialX j f) x

lemma laplacian3_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 3 → ℝ) → E) (x : Fin 3 → ℝ) :
    laplacian3 f x = ∑ j : Fin 3, partialX j (partialX j f) x := by rw [laplacian3]

section CalculusHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma vec_eq_sum_single (v : Fin 3 → ℝ) :
    v = ∑ k : Fin 3, v k • Pi.single k (1 : ℝ) := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

@[simp]
lemma partialX_const (j : Fin 3) (c : E) (x : Fin 3 → ℝ) :
    partialX j (fun _ ↦ c) x = 0 := by simp [partialX]

lemma partialX_add {f g : (Fin 3 → ℝ) → E} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    partialX j (fun y ↦ f y + g y) x = partialX j f x + partialX j g x := by
  simp [partialX, fderiv_fun_add hf hg]

lemma partialX_sub {f g : (Fin 3 → ℝ) → E} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    partialX j (fun y ↦ f y - g y) x = partialX j f x - partialX j g x := by
  simp [partialX, fderiv_fun_sub hf hg]

lemma partialX_smul {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] {f : (Fin 3 → ℝ) → E} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (c : 𝕜) (j : Fin 3) :
    partialX j (fun y ↦ c • f y) x = c • partialX j f x := by
  simp [partialX, (hf.hasFDerivAt.fun_const_smul c).fderiv]

lemma partialX_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin 3 → ℝ) → E}
    {x : Fin 3 → ℝ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (j : Fin 3) :
    partialX j (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, partialX j (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [partialX_const]
  | insert a s ha ih =>
    rw [show (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y from
        funext fun y ↦ Finset.sum_insert ha,
      partialX_add (hf a (Finset.mem_insert_self a s))
        (DifferentiableAt.fun_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private noncomputable def mulVecComplexCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (Fin n → ℂ) →L[ℝ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ k : Fin n, A i k • ContinuousLinearMap.proj (R := ℝ) k

private lemma mulVecComplexCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    mulVecComplexCLM A v = A *ᵥ v := by
  ext i; simp [mulVecComplexCLM, Matrix.mulVec, dotProduct]

lemma differentiableAt_mulVec_complex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    {f : (Fin 3 → ℝ) → (Fin n → ℂ)} {x : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ A *ᵥ f y) x := by
  have hfun : (fun y ↦ A *ᵥ f y) = mulVecComplexCLM A ∘ f :=
    funext fun y ↦ (mulVecComplexCLM_apply A (f y)).symm
  rw [hfun]
  exact (mulVecComplexCLM A).differentiableAt.comp x hf

lemma partialX_mulVec_complex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    {f : (Fin 3 → ℝ) → (Fin n → ℂ)} {x : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    partialX j (fun y ↦ A *ᵥ f y) x = A *ᵥ partialX j f x := by
  have h := ((mulVecComplexCLM A).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  have hfun : (fun y ↦ A *ᵥ f y) = mulVecComplexCLM A ∘ f :=
    funext fun y ↦ (mulVecComplexCLM_apply A (f y)).symm
  rw [partialX, hfun, h, ContinuousLinearMap.comp_apply, mulVecComplexCLM_apply]; rfl

lemma differentiable_partialX {f : (Fin 3 → ℝ) → E} (hf : ContDiff ℝ 2 f) (j : Fin 3) :
    Differentiable ℝ (partialX j f) := by
  rw [show partialX j f = (ContinuousLinearMap.apply ℝ E (Pi.single j (1 : ℝ))) ∘ fderiv ℝ f
    from funext fun _ ↦ by simp [partialX]]
  exact ((ContinuousLinearMap.apply ℝ E (Pi.single j (1 : ℝ))).contDiff.comp
    (hf.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2))).differentiable one_ne_zero

lemma partialX_comm {f : (Fin 3 → ℝ) → E} (hf : ContDiff ℝ 2 f)
    (i j : Fin 3) (x : Fin 3 → ℝ) :
    partialX i (partialX j f) x = partialX j (partialX i f) x := by
  have hsym := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero x
  have happ : ∀ a b : Fin 3,
      partialX a (partialX b f) x =
        (fderiv ℝ (fderiv ℝ f) x (Pi.single a (1 : ℝ))) (Pi.single b (1 : ℝ)) :=
    fun a b ↦ by
      have hc : HasFDerivAt (partialX b f)
          ((ContinuousLinearMap.apply ℝ E (Pi.single b (1 : ℝ))).comp
            (fderiv ℝ (fderiv ℝ f) x)) x := by
        rw [show partialX b f = (ContinuousLinearMap.apply ℝ E (Pi.single b (1 : ℝ))) ∘ fderiv ℝ f
          from funext fun _ ↦ by simp [partialX]]
        exact (ContinuousLinearMap.apply ℝ E (Pi.single b (1 : ℝ)) |>.hasFDerivAt
          (x := fderiv ℝ f x)).comp x hfd.hasFDerivAt
      simp [partialX, hc.fderiv]
  rw [happ i j, happ j i]; exact hsym (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))

private lemma partialX_affine (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ)
    {f : (Fin 3 → ℝ) → E} {x : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f (A *ᵥ x + c)) (j : Fin 3) :
    partialX j (fun y ↦ f (A *ᵥ y + c)) x = ∑ k : Fin 3, A k j • partialX k f (A *ᵥ x + c) := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin A).toContinuousLinearMap
  have haff : HasFDerivAt (fun y ↦ A *ᵥ y + c) L x := by
    have h := L.hasFDerivAt (x := x).fun_add (hasFDerivAt_const c x)
    rw [add_zero] at h
    exact h
  have hcomp : HasFDerivAt (fun y ↦ f (A *ᵥ y + c)) ((fderiv ℝ f (A *ᵥ x + c)).comp L) x :=
    hf.hasFDerivAt.comp x haff
  have hLv : L (Pi.single j 1) = ∑ k : Fin 3, A k j • Pi.single k (1 : ℝ) := by
    rw [vec_eq_sum_single (L (Pi.single j 1))]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [L, Matrix.mulVec, dotProduct, Pi.single_apply]
  simp only [partialX, hcomp.fderiv, ContinuousLinearMap.comp_apply, hLv, map_sum, map_smul]

private lemma partialX_ofReal {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    partialX j (fun y ↦ Complex.ofReal (f y)) x = Complex.ofReal (partialX j f x) := by
  have hc : HasFDerivAt (fun y ↦ Complex.ofReal (f y))
      (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  simp [partialX, hc.fderiv]

private lemma partialX_mul_complex {f g : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    partialX j (fun y ↦ f y * g y) x = partialX j f x * g x + f x * partialX j g x := by
  simp only [partialX, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]; ring

private lemma partialX_cexp_I {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    partialX j (fun y ↦ Complex.exp (I * Complex.ofReal (f y))) x =
      Complex.exp (I * Complex.ofReal (f x)) * (I * Complex.ofReal (partialX j f x)) := by
  have hof : HasFDerivAt (fun y ↦ Complex.ofReal (f y))
      (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have h1 : HasFDerivAt (fun y ↦ I * Complex.ofReal (f y))
      (I • (Complex.ofRealCLM.comp (fderiv ℝ f x))) x :=
    hof.fun_const_smul I
  have hexp0 : HasFDerivAt Complex.exp
      (Complex.exp (I * Complex.ofReal (f x)) • ContinuousLinearMap.id ℝ ℂ)
      (I * Complex.ofReal (f x)) := by
    convert (Complex.hasDerivAt_exp (I * Complex.ofReal (f x))).hasFDerivAt.restrictScalars ℝ
      using 1
    ext z; simp [mul_comm]
  have h2 : HasFDerivAt (fun y ↦ Complex.exp (I * Complex.ofReal (f y)))
      ((Complex.exp (I * Complex.ofReal (f x)) • ContinuousLinearMap.id ℝ ℂ).comp
        (I • (Complex.ofRealCLM.comp (fderiv ℝ f x)))) x :=
    hexp0.comp x h1
  rw [partialX, h2.fderiv]
  simp [partialX]

private lemma partialX_cexp_I_mul {f : (Fin 3 → ℝ) → ℝ} {ψ : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hψ : DifferentiableAt ℝ ψ x) (j : Fin 3) :
    partialX j (fun y ↦ Complex.exp (I * Complex.ofReal (f y)) * ψ y) x =
      Complex.exp (I * Complex.ofReal (f x)) *
        (I * Complex.ofReal (partialX j f x) * ψ x + partialX j ψ x) := by
  have harg : DifferentiableAt ℝ (fun y ↦ I * Complex.ofReal (f y)) x :=
    (Complex.ofRealCLM.differentiableAt.comp x hf).const_mul I
  have hexp : DifferentiableAt ℝ (fun y ↦ Complex.exp (I * Complex.ofReal (f y))) x :=
    (((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).differentiableAt).comp x harg
  rw [partialX_mul_complex hexp hψ j, partialX_cexp_I hf j]; ring

private lemma contDiff_spaceSlice {f : (Fin 3 → ℝ) → ℝ → E} {n : ℕ}
    (hf : ContDiff ℝ (n : ℕ) (Function.uncurry f)) (t : ℝ) :
    ContDiff ℝ (n : ℕ) (fun y ↦ f y t) := hf.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_timeSlice {f : (Fin 3 → ℝ) → ℝ → E} {n : ℕ}
    (hf : ContDiff ℝ (n : ℕ) (Function.uncurry f)) (x : Fin 3 → ℝ) :
    ContDiff ℝ (n : ℕ) (f x) := hf.comp (contDiff_const.prodMk contDiff_id)

private lemma partialT_comp_affine_path {F : (Fin 3 → ℝ) → ℝ → E}
    {x₀ w : Fin 3 → ℝ} {t₀ b : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x₀ + t₀ • w, t₀ - b)) :
    deriv (fun s ↦ F (x₀ + s • w) (s - b)) t₀ =
      partialT F (x₀ + t₀ • w) (t₀ - b) +
        ∑ j : Fin 3, w j • partialX j (fun y ↦ F y (t₀ - b)) (x₀ + t₀ • w) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ x₀ + s • w) w t₀ := by
    have h := (hasDerivAt_const t₀ x₀).fun_add ((hasDerivAt_id t₀).smul_const w)
    simpa [one_smul] using h
  have h2 : HasDerivAt (fun s : ℝ ↦ s - b) 1 t₀ := by
    simpa using (hasDerivAt_id t₀).fun_sub (hasDerivAt_const t₀ b)
  have hpath : HasDerivAt (fun s : ℝ ↦ (x₀ + s • w, s - b)) (w, 1) t₀ := h1.prodMk h2
  have hcomp := (hF.hasFDerivAt.comp_hasDerivAt t₀ hpath).deriv
  change deriv (Function.uncurry F ∘ fun s ↦ (x₀ + s • w, s - b)) t₀ = _
  rw [hcomp]
  have hsplit : (w, (1 : ℝ)) = (0, (1 : ℝ)) + (w, (0 : ℝ)) := by ext <;> simp
  rw [hsplit, map_add]
  have ht : fderiv ℝ (Function.uncurry F) (x₀ + t₀ • w, t₀ - b) (0, 1) =
      partialT F (x₀ + t₀ • w) (t₀ - b) := by
    have hp : HasDerivAt (fun s : ℝ ↦ (x₀ + t₀ • w, s)) (0, 1) (t₀ - b) :=
      (hasDerivAt_const (t₀ - b) (x₀ + t₀ • w)).prodMk (hasDerivAt_id (t₀ - b))
    exact (hF.hasFDerivAt.comp_hasDerivAt (t₀ - b) hp).deriv.symm
  have hslice : HasFDerivAt (fun y ↦ F y (t₀ - b))
      ((fderiv ℝ (Function.uncurry F) (x₀ + t₀ • w, t₀ - b)).comp
        ((ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).prod 0)) (x₀ + t₀ • w) := by
    have hprod : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (y, t₀ - b))
        ((ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).prod 0) (x₀ + t₀ • w) :=
      (hasFDerivAt_id (x₀ + t₀ • w)).prodMk (hasFDerivAt_const (t₀ - b) (x₀ + t₀ • w))
    exact hF.hasFDerivAt.comp (x₀ + t₀ • w) hprod
  have hw : (w, (0 : ℝ)) = ∑ j : Fin 3, w j • (Pi.single j (1 : ℝ), (0 : ℝ)) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  rw [ht, hw, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; simp [partialX, hslice.fderiv]

end CalculusHelpers

/-! ### The Galilei group `G(1, 3)` and homogeneous Galilei group `HG(1, 3)` -/

section GalileiGroup

/-- The inverse of a rotation matrix in `SO(3)` has underlying matrix `Rᵀ`. -/
@[simp]
lemma so3_inv_coe (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : (R⁻¹).1 = R.1ᵀ := by
  change star R.1 = R.1ᵀ
  simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Orthogonality relation `R * Rᵀ = 1` for `R ∈ SO(3)`. -/
@[simp]
lemma so3_mul_transpose (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : R.1 * R.1ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using R.2.1.2

/-- Orthogonality relation `Rᵀ * R = 1` for `R ∈ SO(3)`. -/
@[simp]
lemma so3_transpose_mul (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : R.1ᵀ * R.1 = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using R.2.1.1

/-- Every rotation in `SO(3)` preserves the Euclidean dot product. -/
lemma so3_dotProduct (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u w : Fin 3 → ℝ) :
    (R.1 *ᵥ u) ⬝ᵥ (R.1 *ᵥ w) = u ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose, so3_transpose_mul, Matrix.one_mulVec]

/-- The transpose of a rotation in `SO(3)` preserves the Euclidean dot product. -/
private lemma so3_transpose_dotProduct (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u w : Fin 3 → ℝ) :
    (R.1ᵀ *ᵥ u) ⬝ᵥ (R.1ᵀ *ᵥ w) = u ⬝ᵥ w := by
  simpa [so3_inv_coe] using so3_dotProduct R⁻¹ u w

/-- An element of the Galilei group `G(1, 3)` parametrized by space translation `a ∈ ℝ³`,
time translation `b ∈ ℝ`, pure boost velocity `v ∈ ℝ³`, and rotation `R ∈ SO(3)`. -/
@[ext]
structure GalileiTransform where
  /-- Spatial translation vector `a ∈ ℝ³`. -/
  a : Fin 3 → ℝ
  /-- Temporal translation `b ∈ ℝ`. -/
  b : ℝ
  /-- Galilean boost velocity `v ∈ ℝ³`. -/
  v : Fin 3 → ℝ
  /-- Spatial rotation matrix `R ∈ SO(3)`. -/
  R : Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- Spacetime action of the Galilei group `G(1, 3)` on `(x, t) ∈ ℝ³ × ℝ`:
`x' = R x + t v + a` and `t' = t + b`. -/
def galileiAct (g : GalileiTransform) (x : Fin 3 → ℝ) (t : ℝ) : (Fin 3 → ℝ) × ℝ :=
  (g.R.1 *ᵥ x + t • g.v + g.a, t + g.b)

@[simp] lemma galileiAct_fst (g : GalileiTransform) (x : Fin 3 → ℝ) (t : ℝ) :
    (galileiAct g x t).1 = g.R.1 *ᵥ x + t • g.v + g.a := by rw [galileiAct]

@[simp] lemma galileiAct_snd (g : GalileiTransform) (x : Fin 3 → ℝ) (t : ℝ) :
    (galileiAct g x t).2 = t + g.b := by rw [galileiAct]

instance : One GalileiTransform where one := ⟨0, 0, 0, 1⟩
instance : Mul GalileiTransform where
  mul g₁ g₂ := ⟨g₁.a + g₁.R.1 *ᵥ g₂.a + g₂.b • g₁.v, g₁.b + g₂.b,
    g₁.v + g₁.R.1 *ᵥ g₂.v, g₁.R * g₂.R⟩
instance : Inv GalileiTransform where
  inv g := ⟨g.R.1ᵀ *ᵥ (g.b • g.v - g.a), -g.b, -(g.R.1ᵀ *ᵥ g.v), g.R⁻¹⟩

@[simp] lemma GalileiTransform.one_a : (1 : GalileiTransform).a = 0 := by rfl
@[simp] lemma GalileiTransform.one_b : (1 : GalileiTransform).b = 0 := by rfl
@[simp] lemma GalileiTransform.one_v : (1 : GalileiTransform).v = 0 := by rfl
@[simp] lemma GalileiTransform.one_R : (1 : GalileiTransform).R = 1 := by rfl
@[simp] lemma GalileiTransform.mul_a (g₁ g₂ : GalileiTransform) :
    (g₁ * g₂).a = g₁.a + g₁.R.1 *ᵥ g₂.a + g₂.b • g₁.v := by rfl
@[simp] lemma GalileiTransform.mul_b (g₁ g₂ : GalileiTransform) :
    (g₁ * g₂).b = g₁.b + g₂.b := by rfl
@[simp] lemma GalileiTransform.mul_v (g₁ g₂ : GalileiTransform) :
    (g₁ * g₂).v = g₁.v + g₁.R.1 *ᵥ g₂.v := by rfl
@[simp] lemma GalileiTransform.mul_R (g₁ g₂ : GalileiTransform) :
    (g₁ * g₂).R = g₁.R * g₂.R := by rfl
@[simp] lemma GalileiTransform.inv_a (g : GalileiTransform) :
    g⁻¹.a = g.R.1ᵀ *ᵥ (g.b • g.v - g.a) := by rfl
@[simp] lemma GalileiTransform.inv_b (g : GalileiTransform) : g⁻¹.b = -g.b := by rfl
@[simp] lemma GalileiTransform.inv_v (g : GalileiTransform) : g⁻¹.v = -(g.R.1ᵀ *ᵥ g.v) := by rfl
@[simp] lemma GalileiTransform.inv_R (g : GalileiTransform) : g⁻¹.R = g.R⁻¹ := by rfl

instance : Group GalileiTransform where
  mul_assoc g₁ g₂ g₃ := by
    refine GalileiTransform.ext ?_ (add_assoc _ _ _) ?_ (mul_assoc _ _ _)
    · simp only [GalileiTransform.mul_a, GalileiTransform.mul_b, GalileiTransform.mul_v,
        GalileiTransform.mul_R, Submonoid.coe_mul, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, add_smul, smul_add]; abel
    · simp only [GalileiTransform.mul_v, GalileiTransform.mul_R, Submonoid.coe_mul,
        Matrix.mulVec_add, Matrix.mulVec_mulVec]; abel
  one_mul g := GalileiTransform.ext (by simp) (by simp) (by simp) (one_mul _)
  mul_one g := GalileiTransform.ext (by simp) (by simp) (by simp) (mul_one _)
  inv_mul_cancel g := by
    refine GalileiTransform.ext ?_ (neg_add_cancel _) ?_ (inv_mul_cancel _)
    · simp only [GalileiTransform.mul_a, GalileiTransform.inv_a, GalileiTransform.inv_v,
        GalileiTransform.inv_R, so3_inv_coe, GalileiTransform.one_a, Matrix.mulVec_sub,
        Matrix.mulVec_smul, smul_neg]; abel
    · simp [so3_inv_coe]

/-- The identity Galilei transformation fixes every spacetime point. -/
@[simp]
theorem galileiAct_one (x : Fin 3 → ℝ) (t : ℝ) : galileiAct 1 x t = (x, t) := by
  ext <;> simp

/-- Composition of Galilei transformations matches the group law on `GalileiTransform`. -/
theorem galileiAct_mul (g₁ g₂ : GalileiTransform) (x : Fin 3 → ℝ) (t : ℝ) :
    galileiAct (g₁ * g₂) x t = galileiAct g₁ (galileiAct g₂ x t).1 (galileiAct g₂ x t).2 := by
  refine Prod.ext ?_ (by simp; ring)
  simp only [galileiAct_fst, galileiAct_snd, GalileiTransform.mul_a, GalileiTransform.mul_v,
    GalileiTransform.mul_R, Submonoid.coe_mul, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, add_smul, smul_add]
  abel

/-- Left-inverse property of the Galilei spacetime action. -/
theorem galileiAct_inv_left (g : GalileiTransform) (x : Fin 3 → ℝ) (t : ℝ) :
    galileiAct g⁻¹ (galileiAct g x t).1 (galileiAct g x t).2 = (x, t) := by
  rw [← galileiAct_mul, inv_mul_cancel, galileiAct_one]

/-- Right-inverse property of the Galilei spacetime action. -/
theorem galileiAct_inv_right (g : GalileiTransform) (x' : Fin 3 → ℝ) (t' : ℝ) :
    galileiAct g (galileiAct g⁻¹ x' t').1 (galileiAct g⁻¹ x' t').2 = (x', t') := by
  rw [← galileiAct_mul, mul_inv_cancel, galileiAct_one]

/-- An element of the homogeneous Galilei group `HG(1, 3)` (`a = 0`, `b = 0`), consisting of
pure Galilei boosts `v ∈ ℝ³` and spatial rotations `R ∈ SO(3)`. -/
@[ext]
structure HomogeneousGalilei where
  /-- Galilean boost velocity `v ∈ ℝ³`. -/
  v : Fin 3 → ℝ
  /-- Spatial rotation matrix `R ∈ SO(3)`. -/
  R : Matrix.specialOrthogonalGroup (Fin 3) ℝ

instance : One HomogeneousGalilei where one := ⟨0, 1⟩
instance : Mul HomogeneousGalilei where mul h₁ h₂ := ⟨h₁.v + h₁.R.1 *ᵥ h₂.v, h₁.R * h₂.R⟩
instance : Inv HomogeneousGalilei where inv h := ⟨-(h.R.1ᵀ *ᵥ h.v), h.R⁻¹⟩

@[simp] lemma HomogeneousGalilei.one_v : (1 : HomogeneousGalilei).v = 0 := by rfl
@[simp] lemma HomogeneousGalilei.one_R : (1 : HomogeneousGalilei).R = 1 := by rfl
@[simp] lemma HomogeneousGalilei.mul_v (h₁ h₂ : HomogeneousGalilei) :
    (h₁ * h₂).v = h₁.v + h₁.R.1 *ᵥ h₂.v := by rfl
@[simp] lemma HomogeneousGalilei.mul_R (h₁ h₂ : HomogeneousGalilei) :
    (h₁ * h₂).R = h₁.R * h₂.R := by rfl
@[simp] lemma HomogeneousGalilei.inv_v (h : HomogeneousGalilei) :
    h⁻¹.v = -(h.R.1ᵀ *ᵥ h.v) := by rfl
@[simp] lemma HomogeneousGalilei.inv_R (h : HomogeneousGalilei) : h⁻¹.R = h.R⁻¹ := by rfl

instance : Group HomogeneousGalilei where
  mul_assoc h₁ h₂ h₃ := HomogeneousGalilei.ext (by
    simp only [HomogeneousGalilei.mul_v, HomogeneousGalilei.mul_R, Submonoid.coe_mul,
      Matrix.mulVec_add, Matrix.mulVec_mulVec]; abel) (mul_assoc _ _ _)
  one_mul h := HomogeneousGalilei.ext (by simp) (one_mul _)
  mul_one h := HomogeneousGalilei.ext (by simp) (mul_one _)
  inv_mul_cancel h := HomogeneousGalilei.ext (by simp [so3_inv_coe]) (inv_mul_cancel _)

/-- The homogeneous Galilei group `HG(1, 3)` realized as the subgroup `{a = 0, b = 0}` of
`GalileiTransform`. -/
def homogeneousGalileiSubgroup : Subgroup GalileiTransform where
  carrier := {g | g.a = 0 ∧ g.b = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨ha₁, hb₁⟩ ⟨ha₂, hb₂⟩
    exact ⟨by simp [ha₁, ha₂, hb₂], by simp [hb₁, hb₂]⟩
  inv_mem' := by rintro g ⟨ha, hb⟩; exact ⟨by simp [ha, hb], by simp [hb]⟩

/-- Group isomorphism between `HomogeneousGalilei` and `homogeneousGalileiSubgroup`. -/
def homogeneousGalileiEquivSubgroup : HomogeneousGalilei ≃* homogeneousGalileiSubgroup where
  toFun h := ⟨⟨0, 0, h.v, h.R⟩, ⟨rfl, rfl⟩⟩
  invFun g := ⟨g.1.v, g.1.R⟩
  left_inv _ := rfl
  right_inv g := Subtype.ext (GalileiTransform.ext g.2.1.symm g.2.2.symm rfl rfl)
  map_mul' _ _ := Subtype.ext (GalileiTransform.ext (by simp) (by simp) rfl rfl)

/-- The Abelian normal subgroup of space and time translations `{v = 0, R = 1}` in `G(1, 3)`. -/
def spacetimeTranslationSubgroup : Subgroup GalileiTransform where
  carrier := {g | g.v = 0 ∧ g.R = 1}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨hv₁, hR₁⟩ ⟨hv₂, hR₂⟩
    exact ⟨by simp [hv₁, hv₂], by simp [hR₁, hR₂]⟩
  inv_mem' := by rintro g ⟨hv, hR⟩; exact ⟨by simp [hv], by simp [hR]⟩

/-- The spacetime translation subgroup is Abelian. -/
theorem spacetimeTranslationSubgroup_comm (g₁ g₂ : spacetimeTranslationSubgroup) :
    g₁ * g₂ = g₂ * g₁ := by
  apply Subtype.ext
  refine GalileiTransform.ext ?_ (add_comm _ _) ?_ ?_
  · simp [g₁.2.1, g₁.2.2, g₂.2.1, g₂.2.2, add_comm]
  · simp [g₁.2.1, g₂.2.1]
  · simp [g₁.2.2, g₂.2.2]

/-- The spacetime translation subgroup is normal in `G(1, 3)`. -/
instance : spacetimeTranslationSubgroup.Normal where
  conj_mem n hn g := ⟨by
    simp only [GalileiTransform.mul_v, GalileiTransform.inv_v, GalileiTransform.mul_R,
      hn.1, hn.2, mul_one, Matrix.mulVec_zero, add_zero, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, so3_mul_transpose, Matrix.one_mulVec, add_neg_cancel],
    by simp [hn.2]⟩

/-- Automorphism action of `HomogeneousGalilei` on spacetime translations
`Multiplicative ((Fin 3 → ℝ) × ℝ)` given by `(v, R) ⬝ (a, b) = (R a + b v, b)`. -/
def galileiSemidirectAction :
    HomogeneousGalilei →* MulAut (Multiplicative ((Fin 3 → ℝ) × ℝ)) where
  toFun h :=
    { toFun := fun x ↦ Multiplicative.ofAdd
        (h.R.1 *ᵥ (Multiplicative.toAdd x).1 + (Multiplicative.toAdd x).2 • h.v,
          (Multiplicative.toAdd x).2)
      invFun := fun x ↦ Multiplicative.ofAdd
        (h.R.1ᵀ *ᵥ ((Multiplicative.toAdd x).1 - (Multiplicative.toAdd x).2 • h.v),
          (Multiplicative.toAdd x).2)
      left_inv := fun x ↦ by
        apply Multiplicative.toAdd.injective
        refine Prod.ext ?_ rfl
        simp [Matrix.mulVec_mulVec, so3_transpose_mul]
      right_inv := fun x ↦ by
        apply Multiplicative.toAdd.injective
        refine Prod.ext ?_ rfl
        simp [Matrix.mulVec_mulVec, so3_mul_transpose]
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        refine Prod.ext ?_ rfl
        simp only [toAdd_ofAdd, toAdd_mul, Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, add_smul]
        abel }
  map_one' := by
    ext1 x
    apply Multiplicative.toAdd.injective
    refine Prod.ext ?_ rfl
    simp
  map_mul' h₁ h₂ := by
    ext1 x
    apply Multiplicative.toAdd.injective
    refine Prod.ext ?_ rfl
    dsimp
    rw [HomogeneousGalilei.mul_R, HomogeneousGalilei.mul_v, Submonoid.coe_mul,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, smul_add]
    abel

/-- Explicit semidirect product isomorphism `G(1, 3) ≃* (ℝ³ × ℝ) ⋊ HG(1, 3)`. -/
def galileiTransform_equiv_semidirect :
    GalileiTransform ≃*
      SemidirectProduct (Multiplicative ((Fin 3 → ℝ) × ℝ)) HomogeneousGalilei
        galileiSemidirectAction where
  toFun g := ⟨Multiplicative.ofAdd (g.a, g.b), ⟨g.v, g.R⟩⟩
  invFun p := ⟨(Multiplicative.toAdd p.left).1, (Multiplicative.toAdd p.left).2,
    p.right.v, p.right.R⟩
  left_inv _ := rfl
  right_inv p := SemidirectProduct.ext (by simp) rfl
  map_mul' g₁ g₂ := by
    refine SemidirectProduct.ext ?_ rfl
    apply Multiplicative.toAdd.injective
    change (g₁.a + g₁.R.1 *ᵥ g₂.a + g₂.b • g₁.v, g₁.b + g₂.b) =
      Multiplicative.toAdd (Multiplicative.ofAdd (g₁.a, g₁.b) *
        galileiSemidirectAction ⟨g₁.v, g₁.R⟩ (Multiplicative.ofAdd (g₂.a, g₂.b)))
    refine Prod.ext ?_ rfl
    dsimp [galileiSemidirectAction]
    abel

/-- Rotation action of `SO(3)` on Galilean boosts `Multiplicative (Fin 3 → ℝ)`. -/
def boostRotationAction :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ →* MulAut (Multiplicative (Fin 3 → ℝ)) where
  toFun R :=
    { toFun := fun v ↦ Multiplicative.ofAdd (R.1 *ᵥ Multiplicative.toAdd v)
      invFun := fun v ↦ Multiplicative.ofAdd (R.1ᵀ *ᵥ Multiplicative.toAdd v)
      left_inv := fun v ↦ Multiplicative.toAdd.injective (by simp [Matrix.mulVec_mulVec])
      right_inv := fun v ↦ Multiplicative.toAdd.injective (by simp [Matrix.mulVec_mulVec])
      map_mul' := fun u v ↦ Multiplicative.toAdd.injective (by simp [Matrix.mulVec_add]) }
  map_one' := by ext1 v; exact Multiplicative.toAdd.injective (by simp)
  map_mul' R₁ R₂ := by
    ext1 v; exact Multiplicative.toAdd.injective (by simp [Matrix.mulVec_mulVec])

/-- Explicit semidirect product isomorphism `HG(1, 3) ≃* ℝ³ ⋊ SO(3)`. -/
def homogeneousGalilei_equiv_semidirect :
    HomogeneousGalilei ≃*
      SemidirectProduct (Multiplicative (Fin 3 → ℝ)) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        boostRotationAction where
  toFun h := ⟨Multiplicative.ofAdd h.v, h.R⟩
  invFun p := ⟨Multiplicative.toAdd p.left, p.right⟩
  left_inv _ := rfl
  right_inv p := SemidirectProduct.ext (by simp) rfl
  map_mul' h₁ h₂ := by
    refine SemidirectProduct.ext ?_ rfl
    apply Multiplicative.toAdd.injective
    change h₁.v + h₁.R.1 *ᵥ h₂.v =
      Multiplicative.toAdd (Multiplicative.ofAdd h₁.v *
        boostRotationAction h₁.R (Multiplicative.ofAdd h₂.v))
    dsimp [boostRotationAction]

end GalileiGroup

/-! ### Galilean covariance of the free 3D Schrödinger equation -/

section GalileiSchrodinger

/-- A complex spacetime wave function `ψ` solves the free 3D time-dependent Schrödinger equation
`-(1/2) ∇² ψ = i ∂_t ψ`. -/
def IsFreeSchrodingerSolution (ψ : (Fin 3 → ℝ) → ℝ → ℂ) : Prop :=
  ∀ x t, -(1 / 2 : ℂ) * laplacian3 (fun y ↦ ψ y t) x = I * partialT ψ x t

/-- The Galilean ray-representation phase function
`f(x, t) = (1/2) (v · v) t + ∑ j, v_j (R x)_j + c`. -/
noncomputable def galileiPhase (v : Fin 3 → ℝ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (c : ℝ) (x : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (v ⬝ᵥ v) * t + ∑ j : Fin 3, v j * (R.1 *ᵥ x) j + c

/-- Wave function transformed under a Galilei transformation `g` with an arbitrary real phase
function `f(x, t)`: `ψ'(x', t') = exp(i f(x, t)) ψ(x, t)` for `(x', t') = galileiAct g x t`. -/
noncomputable def galileiPhaseTransformWave (g : GalileiTransform)
    (f : (Fin 3 → ℝ) → ℝ → ℝ) (ψ : (Fin 3 → ℝ) → ℝ → ℂ)
    (x' : Fin 3 → ℝ) (t' : ℝ) : ℂ :=
  let xt := galileiAct g⁻¹ x' t'
  Complex.exp (I * Complex.ofReal (f xt.1 xt.2)) * ψ xt.1 xt.2

/-- Wave function transformed under the unitary ray representation of `G(1, 3)` with the
Galilean phase `galileiPhase g.v g.R c`. -/
noncomputable def galileiTransformWave (g : GalileiTransform) (c : ℝ)
    (ψ : (Fin 3 → ℝ) → ℝ → ℂ) (x' : Fin 3 → ℝ) (t' : ℝ) : ℂ :=
  galileiPhaseTransformWave g (galileiPhase g.v g.R c) ψ x' t'

lemma galileiPhaseTransformWave_act (g : GalileiTransform) (f : (Fin 3 → ℝ) → ℝ → ℝ)
    (ψ : (Fin 3 → ℝ) → ℝ → ℂ) (x : Fin 3 → ℝ) (t : ℝ) :
    galileiPhaseTransformWave g f ψ (galileiAct g x t).1 (galileiAct g x t).2 =
      Complex.exp (I * Complex.ofReal (f x t)) * ψ x t := by
  simp only [galileiPhaseTransformWave, galileiAct_inv_left]

lemma galileiTransformWave_act (g : GalileiTransform) (c : ℝ)
    (ψ : (Fin 3 → ℝ) → ℝ → ℂ) (x : Fin 3 → ℝ) (t : ℝ) :
    galileiTransformWave g c ψ (galileiAct g x t).1 (galileiAct g x t).2 =
      Complex.exp (I * Complex.ofReal (galileiPhase g.v g.R c x t)) * ψ x t :=
  galileiPhaseTransformWave_act g _ ψ x t

/-- The Galilean ray representation preserves the localized probability density
`|ψ'(x', t')|² = |ψ(x, t)|²`. -/
theorem galileiTransformWave_probDensity (g : GalileiTransform) (c : ℝ)
    (ψ : (Fin 3 → ℝ) → ℝ → ℂ) (x : Fin 3 → ℝ) (t : ℝ) :
    ‖galileiTransformWave g c ψ (galileiAct g x t).1 (galileiAct g x t).2‖ ^ 2 =
      ‖ψ x t‖ ^ 2 := by
  rw [galileiTransformWave_act, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The 3D Euclidean Laplacian is invariant under orthogonal affine coordinate changes
`x' ↦ Rᵀ x' + c` for `R ∈ SO(3)`. -/
theorem laplacian3_orthogonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c : Fin 3 → ℝ)
    {f : (Fin 3 → ℝ) → E} (hf : ContDiff ℝ 2 f) (x' : Fin 3 → ℝ) :
    laplacian3 (fun y ↦ f (R.1ᵀ *ᵥ y + c)) x' = laplacian3 f (R.1ᵀ *ᵥ x' + c) := by
  have haff : DifferentiableAt ℝ (fun y ↦ R.1ᵀ *ᵥ y + c) x' :=
    ((Matrix.mulVecLin R.1ᵀ).toContinuousLinearMap.differentiableAt).fun_add
      (differentiableAt_const c)
  have hfirst : ∀ j : Fin 3, partialX j (fun y ↦ f (R.1ᵀ *ᵥ y + c)) =
      fun y ↦ ∑ k : Fin 3, R.1 j k • partialX k f (R.1ᵀ *ᵥ y + c) := fun j ↦ by
    ext1 y
    rw [partialX_affine R.1ᵀ c (hf.differentiable two_ne_zero _) j]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.transpose_apply]
  have hsecond : ∀ j : Fin 3,
      partialX j (partialX j (fun y ↦ f (R.1ᵀ *ᵥ y + c))) x' =
        ∑ k : Fin 3, ∑ m : Fin 3,
          (R.1 j k * R.1 j m) • partialX m (partialX k f) (R.1ᵀ *ᵥ x' + c) := fun j ↦ by
    have hsum_d : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
        DifferentiableAt ℝ (fun y ↦ R.1 j k • partialX k f (R.1ᵀ *ᵥ y + c)) x' :=
      fun k _ ↦ ((differentiable_partialX hf k _).comp x' haff).const_smul (R.1 j k)
    rw [hfirst j, partialX_sum Finset.univ hsum_d j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : DifferentiableAt ℝ (fun y ↦ partialX k f (R.1ᵀ *ᵥ y + c)) x' :=
      (differentiable_partialX hf k _).comp x' haff
    rw [partialX_smul hk (R.1 j k) j,
      partialX_affine R.1ᵀ c (differentiable_partialX hf k _) j, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [Matrix.transpose_apply, smul_smul]
  simp only [laplacian3, hsecond]
  calc ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
        (R.1 j k * R.1 j m) • partialX m (partialX k f) (R.1ᵀ *ᵥ x' + c)
      = ∑ k : Fin 3, ∑ m : Fin 3,
          (∑ j : Fin 3, R.1 j k * R.1 j m) • partialX m (partialX k f) (R.1ᵀ *ᵥ x' + c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦ (Finset.sum_smul ..).symm
    _ = ∑ k : Fin 3, ∑ m : Fin 3,
          (if k = m then (1 : ℝ) else 0) • partialX m (partialX k f) (R.1ᵀ *ᵥ x' + c) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        have h : ∑ j : Fin 3, R.1 j k * R.1 j m = if k = m then 1 else 0 := by
          have hm := congrArg (fun N : Matrix (Fin 3) (Fin 3) ℝ ↦ N k m) (so3_transpose_mul R)
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hm
        rw [h]
    _ = ∑ k : Fin 3, partialX k (partialX k f) (R.1ᵀ *ᵥ x' + c) :=
        Finset.sum_congr rfl fun k _ ↦ by simp

private lemma galileiPhaseTransformWave_spaceSlice (g : GalileiTransform)
    (f : (Fin 3 → ℝ) → ℝ → ℝ) (ψ : (Fin 3 → ℝ) → ℝ → ℂ) (x : Fin 3 → ℝ) (t : ℝ) :
    let t' := (galileiAct g x t).2
    let c₀ := t' • (-(g.R.1ᵀ *ᵥ g.v)) + g.R.1ᵀ *ᵥ (g.b • g.v - g.a)
    g.R.1ᵀ *ᵥ (galileiAct g x t).1 + c₀ = x ∧
      (fun y ↦ galileiPhaseTransformWave g f ψ y t') =
        fun y ↦ Complex.exp (I * Complex.ofReal (f (g.R.1ᵀ *ᵥ y + c₀) t)) *
          ψ (g.R.1ᵀ *ᵥ y + c₀) t := by
  intro t' c₀
  refine ⟨by
    have h := congrArg Prod.fst (galileiAct_inv_left g x t)
    simpa [t', c₀, add_assoc] using h, funext fun y ↦ ?_⟩
  have ht : t' + (-g.b) = t := by simp [t']
  simp only [galileiPhaseTransformWave, galileiAct_fst, galileiAct_snd, GalileiTransform.inv_a,
    GalileiTransform.inv_b, GalileiTransform.inv_v, GalileiTransform.inv_R, so3_inv_coe, ht]
  simp only [c₀, add_assoc]

/-- Exact Galilean chain-rule identity for the time derivative `i ∂_{t'} ψ'`. -/
theorem galileiPhaseTransform_timeDeriv (g : GalileiTransform)
    {f : (Fin 3 → ℝ) → ℝ → ℝ} {ψ : (Fin 3 → ℝ) → ℝ → ℂ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (x : Fin 3 → ℝ) (t : ℝ) :
    let x' := (galileiAct g x t).1
    let t' := (galileiAct g x t).2
    let ψ' := galileiPhaseTransformWave g f ψ
    I * partialT ψ' x' t' =
      Complex.exp (I * Complex.ofReal (f x t)) *
        (I * partialT ψ x t -
          I * ∑ j : Fin 3, Complex.ofReal ((g.R.1ᵀ *ᵥ g.v) j) * partialX j (fun y ↦ ψ y t) x +
          Complex.ofReal (∑ j : Fin 3, (g.R.1ᵀ *ᵥ g.v) j * partialX j (fun y ↦ f y t) x -
            partialT f x t) * ψ x t) := by
  intro x' t' ψ'
  let F : (Fin 3 → ℝ) → ℝ → ℂ := fun y s ↦ Complex.exp (I * Complex.ofReal (f y s)) * ψ y s
  have hF_cd : ContDiff ℝ 2 (Function.uncurry F) :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hf)).cexp).mul hψ
  let x₀ : Fin 3 → ℝ := g.R.1ᵀ *ᵥ x' + g.R.1ᵀ *ᵥ (g.b • g.v - g.a)
  have hxt : x₀ + t' • (-(g.R.1ᵀ *ᵥ g.v)) = x := by
    have h := congrArg Prod.fst (galileiAct_inv_left g x t)
    simp only [galileiAct_fst, GalileiTransform.inv_a, GalileiTransform.inv_v,
      GalileiTransform.inv_R, so3_inv_coe] at h
    simpa [x', t', x₀, add_assoc, add_comm, add_left_comm] using h
  have ht' : t' - g.b = t := by simp [t']
  have hpath : ψ' x' = fun s ↦ F (x₀ + s • (-(g.R.1ᵀ *ᵥ g.v))) (s - g.b) := by
    ext s
    have hx_arg : g.R.1ᵀ *ᵥ x' + s • (-(g.R.1ᵀ *ᵥ g.v)) + g.R.1ᵀ *ᵥ (g.b • g.v + -g.a) =
        x₀ + s • (-(g.R.1ᵀ *ᵥ g.v)) := by
      simp only [x₀, sub_eq_add_neg]; abel
    simp only [ψ', F, galileiPhaseTransformWave, galileiAct_fst, galileiAct_snd,
      GalileiTransform.inv_a, GalileiTransform.inv_b, GalileiTransform.inv_v,
      GalileiTransform.inv_R, so3_inv_coe, sub_eq_add_neg, hx_arg]
  have hder : partialT ψ' x' t' =
      partialT F x t -
        ∑ j : Fin 3, Complex.ofReal ((g.R.1ᵀ *ᵥ g.v) j) * partialX j (fun y ↦ F y t) x := by
    change deriv (ψ' x') t' = _
    rw [hpath,
      partialT_comp_affine_path (by rw [hxt, ht']; exact hF_cd.differentiable two_ne_zero _),
      hxt, ht']
    simp [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, Complex.real_smul, sub_eq_add_neg]
  have hFt : partialT F x t = Complex.exp (I * Complex.ofReal (f x t)) *
      (I * Complex.ofReal (partialT f x t) * ψ x t + partialT ψ x t) := by
    have hft := (contDiff_timeSlice hf x).differentiable two_ne_zero t
    have hψt := (contDiff_timeSlice hψ x).differentiable two_ne_zero t
    have hexp : HasDerivAt (fun s ↦ Complex.exp (I * Complex.ofReal (f x s)))
        (Complex.exp (I * Complex.ofReal (f x t)) * (I * Complex.ofReal (partialT f x t))) t := by
      simpa [partialT, mul_comm] using ((hft.hasDerivAt.ofReal_comp).const_mul I).cexp
    change deriv (fun s ↦ Complex.exp (I * Complex.ofReal (f x s)) * ψ x s) t = _
    rw [(hexp.fun_mul hψt.hasDerivAt).deriv]
    simp only [partialT]; ring
  have hFx : ∀ j : Fin 3, partialX j (fun y ↦ F y t) x = Complex.exp (I * Complex.ofReal (f x t)) *
      (I * Complex.ofReal (partialX j (fun y ↦ f y t) x) * ψ x t +
        partialX j (fun y ↦ ψ y t) x) := fun j ↦
    partialX_cexp_I_mul ((contDiff_spaceSlice hf t).differentiable two_ne_zero x)
      ((contDiff_spaceSlice hψ t).differentiable two_ne_zero x) j
  rw [hder, hFt]
  have hsum :
      ∑ j : Fin 3, Complex.ofReal ((g.R.1ᵀ *ᵥ g.v) j) * partialX j (fun y ↦ F y t) x =
      Complex.exp (I * Complex.ofReal (f x t)) *
        (I * (∑ j : Fin 3, Complex.ofReal ((g.R.1ᵀ *ᵥ g.v) j) *
            Complex.ofReal (partialX j (fun y ↦ f y t) x)) * ψ x t +
          ∑ j : Fin 3, Complex.ofReal ((g.R.1ᵀ *ᵥ g.v) j) * partialX j (fun y ↦ ψ y t) x) := by
    simp only [hFx, mul_add, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul]
  ring_nf; rw [I_sq]; ring

/-- Exact Galilean chain-rule identity for the spatial derivative `∂_{x'_j} ψ'`. -/
theorem galileiPhaseTransform_spaceDeriv (g : GalileiTransform)
    {f : (Fin 3 → ℝ) → ℝ → ℝ} {ψ : (Fin 3 → ℝ) → ℝ → ℂ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (x : Fin 3 → ℝ) (t : ℝ) (j : Fin 3) :
    let x' := (galileiAct g x t).1
    let t' := (galileiAct g x t).2
    let ψ' := galileiPhaseTransformWave g f ψ
    partialX j (fun y ↦ ψ' y t') x' =
      Complex.exp (I * Complex.ofReal (f x t)) *
        ∑ k : Fin 3, Complex.ofReal (g.R.1 j k) *
          (I * Complex.ofReal (partialX k (fun y ↦ f y t) x) * ψ x t +
            partialX k (fun y ↦ ψ y t) x) := by
  intro x' t' ψ'
  let F : (Fin 3 → ℝ) → ℂ := fun y ↦ Complex.exp (I * Complex.ofReal (f y t)) * ψ y t
  obtain ⟨hc, hfun⟩ := galileiPhaseTransformWave_spaceSlice g f ψ x t
  have hF_diff : Differentiable ℝ F :=
    (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_spaceSlice hf t))).cexp).mul
      (contDiff_spaceSlice hψ t)).differentiable two_ne_zero
  rw [show (fun y ↦ ψ' y t') = fun y ↦ F (g.R.1ᵀ *ᵥ y + _) from hfun,
    partialX_affine g.R.1ᵀ _ (hF_diff _) j, hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_apply, Complex.real_smul,
    partialX_cexp_I_mul ((contDiff_spaceSlice hf t).differentiable two_ne_zero x)
      ((contDiff_spaceSlice hψ t).differentiable two_ne_zero x) k]
  ring

/-- Exact Galilean chain-rule identity for the 3D Laplacian `∇'² ψ'`. -/
theorem galileiPhaseTransform_laplacian (g : GalileiTransform)
    {f : (Fin 3 → ℝ) → ℝ → ℝ} {ψ : (Fin 3 → ℝ) → ℝ → ℂ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (x : Fin 3 → ℝ) (t : ℝ) :
    let x' := (galileiAct g x t).1
    let t' := (galileiAct g x t).2
    let ψ' := galileiPhaseTransformWave g f ψ
    laplacian3 (fun y ↦ ψ' y t') x' =
      Complex.exp (I * Complex.ofReal (f x t)) *
        (laplacian3 (fun y ↦ ψ y t) x +
          2 * I * ∑ k : Fin 3, Complex.ofReal (partialX k (fun y ↦ f y t) x) *
            partialX k (fun y ↦ ψ y t) x +
          (I * Complex.ofReal (laplacian3 (fun y ↦ f y t) x) -
            ∑ k : Fin 3, Complex.ofReal (partialX k (fun y ↦ f y t) x) ^ 2) * ψ x t) := by
  intro x' t' ψ'
  let F : (Fin 3 → ℝ) → ℂ := fun y ↦ Complex.exp (I * Complex.ofReal (f y t)) * ψ y t
  obtain ⟨hc, hfun⟩ := galileiPhaseTransformWave_spaceSlice g f ψ x t
  have hf_cd : ContDiff ℝ 2 (fun y ↦ f y t) := contDiff_spaceSlice hf t
  have hψ_cd : ContDiff ℝ 2 (fun y ↦ ψ y t) := contDiff_spaceSlice hψ t
  have hF_cd : ContDiff ℝ 2 F :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hf_cd)).cexp).mul hψ_cd
  rw [show (fun y ↦ ψ' y t') = fun y ↦ F (g.R.1ᵀ *ᵥ y + _) from hfun,
    laplacian3_orthogonal g.R _ hF_cd x', hc]
  have hterm : ∀ k : Fin 3,
      partialX k (partialX k F) x = Complex.exp (I * Complex.ofReal (f x t)) *
        (partialX k (partialX k (fun y ↦ ψ y t)) x +
          2 * I * Complex.ofReal (partialX k (fun y ↦ f y t) x) * partialX k (fun y ↦ ψ y t) x +
          (I * Complex.ofReal (partialX k (partialX k (fun y ↦ f y t)) x) -
            Complex.ofReal (partialX k (fun y ↦ f y t) x) ^ 2) * ψ x t) := fun k ↦ by
    have hfirst : partialX k F = fun y ↦ Complex.exp (I * Complex.ofReal (f y t)) *
        (I * Complex.ofReal (partialX k (fun z ↦ f z t) y) * ψ y t +
          partialX k (fun z ↦ ψ z t) y) :=
      funext fun y ↦ partialX_cexp_I_mul (hf_cd.differentiable two_ne_zero y)
        (hψ_cd.differentiable two_ne_zero y) k
    have hdfx := differentiable_partialX hf_cd k x
    have hof_d : DifferentiableAt ℝ (fun y ↦ Complex.ofReal (partialX k (fun z ↦ f z t) y)) x :=
      Complex.ofRealCLM.differentiableAt.comp x hdfx
    have hprod_d := (hof_d.const_mul I).fun_mul (hψ_cd.differentiable two_ne_zero x)
    have hsmul_I : partialX k (fun y ↦ I * Complex.ofReal (partialX k (fun z ↦ f z t) y)) x =
        I * Complex.ofReal (partialX k (partialX k (fun y ↦ f y t)) x) := by
      change partialX k (fun y ↦ I • Complex.ofReal (partialX k (fun z ↦ f z t) y)) x = _
      rw [partialX_smul hof_d I k, partialX_ofReal hdfx k, smul_eq_mul]
    rw [hfirst, partialX_cexp_I_mul (hf_cd.differentiable two_ne_zero x)
        (hprod_d.fun_add (differentiable_partialX hψ_cd k x)) k,
      partialX_add hprod_d (differentiable_partialX hψ_cd k x) k,
      partialX_mul_complex (hof_d.const_mul I) (hψ_cd.differentiable two_ne_zero x) k,
      hsmul_I]
    ring_nf; rw [I_sq]; ring
  simp only [laplacian3, hterm, Fin.sum_univ_three, Complex.ofReal_add]
  ring

/-- Master transformation identity for the free Schrödinger residual under a Galilei
transformation with an arbitrary `C²` phase function `f`. -/
theorem galileiPhaseTransform_schrodinger_residual (g : GalileiTransform)
    {f : (Fin 3 → ℝ) → ℝ → ℝ} {ψ : (Fin 3 → ℝ) → ℝ → ℂ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (x : Fin 3 → ℝ) (t : ℝ) :
    let x' := (galileiAct g x t).1
    let t' := (galileiAct g x t).2
    let ψ' := galileiPhaseTransformWave g f ψ;
    -(1 / 2 : ℂ) * laplacian3 (fun y ↦ ψ' y t') x' - I * partialT ψ' x' t' =
      Complex.exp (I * Complex.ofReal (f x t)) *
        ((-(1 / 2 : ℂ) * laplacian3 (fun y ↦ ψ y t) x - I * partialT ψ x t) -
          I * ∑ k : Fin 3,
            Complex.ofReal (partialX k (fun y ↦ f y t) x - (g.R.1ᵀ *ᵥ g.v) k) *
              partialX k (fun y ↦ ψ y t) x +
          (Complex.ofReal ((1 / 2 : ℝ) * ∑ k : Fin 3, partialX k (fun y ↦ f y t) x ^ 2 -
              ∑ k : Fin 3, (g.R.1ᵀ *ᵥ g.v) k * partialX k (fun y ↦ f y t) x +
              partialT f x t) -
            (1 / 2 : ℂ) * I * Complex.ofReal (laplacian3 (fun y ↦ f y t) x)) * ψ x t) := by
  intro x' t' ψ'
  rw [galileiPhaseTransform_laplacian g hf hψ x t,
    galileiPhaseTransform_timeDeriv g hf hψ x t]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hlin :
      ∑ k : Fin 3, (Complex.ofReal (partialX k (fun y ↦ f y t) x) -
          Complex.ofReal ((g.R.1ᵀ *ᵥ g.v) k)) * partialX k (fun y ↦ ψ y t) x =
        (∑ k : Fin 3, Complex.ofReal (partialX k (fun y ↦ f y t) x) *
          partialX k (fun y ↦ ψ y t) x) -
        (∑ k : Fin 3, Complex.ofReal ((g.R.1ᵀ *ᵥ g.v) k) * partialX k (fun y ↦ ψ y t) x) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlin]; ring

private lemma galileiPhase_eq_dot (v : Fin 3 → ℝ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (c : ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    galileiPhase v R c x t = (1 / 2 : ℝ) * (v ⬝ᵥ v) * t + (R.1ᵀ *ᵥ v) ⬝ᵥ x + c := by
  simp only [galileiPhase, dotProduct, Matrix.mulVec]
  congr 1; congr 1
  calc ∑ j : Fin 3, v j * ∑ k : Fin 3, R.1 j k * x k
      = ∑ j : Fin 3, ∑ k : Fin 3, v j * R.1 j k * x k :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ k : Fin 3, (∑ j : Fin 3, R.1ᵀ k j * v j) * x k := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_apply]; ring

private lemma contDiff_galileiPhase (v : Fin 3 → ℝ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (c : ℝ) : ContDiff ℝ 2 (Function.uncurry (galileiPhase v R c)) := by
  have hfun : Function.uncurry (galileiPhase v R c) = fun p : (Fin 3 → ℝ) × ℝ ↦
      (1 / 2 : ℝ) * (v ⬝ᵥ v) * p.2 + (∑ k : Fin 3, (R.1ᵀ *ᵥ v) k * p.1 k) + c := by
    ext ⟨x, t⟩; simpa [Function.uncurry, dotProduct] using galileiPhase_eq_dot v R c x t
  rw [hfun]
  have hsum : ContDiff ℝ 2 (fun p : (Fin 3 → ℝ) × ℝ ↦ ∑ k : Fin 3, (R.1ᵀ *ᵥ v) k * p.1 k) :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_pi.mp contDiff_fst k)
  exact ((contDiff_const.mul contDiff_snd).add hsum).add contDiff_const

/-- Spatial partial derivative of the Galilean phase: `∂_{x_j} f = (Rᵀ v)_j`. -/
lemma galileiPhase_partialX (v : Fin 3 → ℝ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (c : ℝ) (x : Fin 3 → ℝ) (t : ℝ) (j : Fin 3) :
    partialX j (fun y ↦ galileiPhase v R c y t) x = (R.1ᵀ *ᵥ v) j := by
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ∑ k : Fin 3, (R.1ᵀ *ᵥ v) k • ContinuousLinearMap.proj (R := ℝ) k
  let c₀ : ℝ := (1 / 2 : ℝ) * (v ⬝ᵥ v) * t + c
  have hfun : (fun y ↦ galileiPhase v R c y t) = fun y ↦ L y + c₀ := by
    ext y; rw [galileiPhase_eq_dot]; simp [L, c₀, dotProduct]; ring
  have hd : HasFDerivAt (fun y ↦ galileiPhase v R c y t) L x := by
    rw [hfun]
    have h := (L.hasFDerivAt (x := x)).fun_add (hasFDerivAt_const c₀ x)
    rwa [add_zero] at h
  rw [partialX, hd.fderiv]
  simp [L, Pi.single_apply]

/-- Time partial derivative of the Galilean phase: `∂_t f = (1/2) (v · v)`. -/
lemma galileiPhase_partialT (v : Fin 3 → ℝ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (c : ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    partialT (galileiPhase v R c) x t = (1 / 2 : ℝ) * (v ⬝ᵥ v) := by
  let c₀ : ℝ := ∑ j : Fin 3, v j * (R.1 *ᵥ x) j + c
  have hfun : galileiPhase v R c x = fun s ↦ ((1 / 2 : ℝ) * (v ⬝ᵥ v)) * s + c₀ :=
    funext fun s ↦ by simp [galileiPhase, c₀]; ring
  change deriv (galileiPhase v R c x) t = _
  rw [hfun]
  have hd : HasDerivAt (fun s ↦ ((1 / 2 : ℝ) * (v ⬝ᵥ v)) * s + c₀)
      ((1 / 2 : ℝ) * (v ⬝ᵥ v)) t := by
    have h := ((hasDerivAt_id t).const_mul ((1 / 2 : ℝ) * (v ⬝ᵥ v))).fun_add
      (hasDerivAt_const t c₀)
    simpa using h
  exact hd.deriv

/-- The Galilean phase is harmonic in space: `∇² f = 0`. -/
lemma galileiPhase_laplacian (v : Fin 3 → ℝ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (c : ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    laplacian3 (fun y ↦ galileiPhase v R c y t) x = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hc : partialX j (fun y ↦ galileiPhase v R c y t) = fun _ ↦ (R.1ᵀ *ᵥ v) j :=
    funext fun y ↦ galileiPhase_partialX v R c y t j
  rw [hc, partialX_const]

/-- For `galileiPhase g.v g.R c`, the Schrödinger residual transforms covariantly by
`exp(i f(x, t))`. -/
theorem galileiTransformWave_schrodinger_residual (g : GalileiTransform) (c : ℝ)
    {ψ : (Fin 3 → ℝ) → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (x : Fin 3 → ℝ) (t : ℝ) :
    let x' := (galileiAct g x t).1
    let t' := (galileiAct g x t).2
    let ψ' := galileiTransformWave g c ψ;
    -(1 / 2 : ℂ) * laplacian3 (fun y ↦ ψ' y t') x' - I * partialT ψ' x' t' =
      Complex.exp (I * Complex.ofReal (galileiPhase g.v g.R c x t)) *
        (-(1 / 2 : ℂ) * laplacian3 (fun y ↦ ψ y t) x - I * partialT ψ x t) := by
  intro x' t' ψ'
  rw [show ψ' = galileiPhaseTransformWave g (galileiPhase g.v g.R c) ψ from rfl,
    galileiPhaseTransform_schrodinger_residual g (contDiff_galileiPhase g.v g.R c) hψ x t]
  have hnorm : ∑ k : Fin 3, (g.R.1ᵀ *ᵥ g.v) k ^ 2 = g.v ⬝ᵥ g.v := by
    simpa [dotProduct, pow_two] using so3_transpose_dotProduct g.R g.v g.v
  have hnorm' : ∑ k : Fin 3, (g.R.1ᵀ *ᵥ g.v) k * (g.R.1ᵀ *ᵥ g.v) k = g.v ⬝ᵥ g.v := by
    simpa [dotProduct] using so3_transpose_dotProduct g.R g.v g.v
  simp only [galileiPhase_partialX, galileiPhase_partialT, galileiPhase_laplacian,
    sub_self, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero,
    hnorm, hnorm']
  have hz : (1 / 2 : ℝ) * (g.v ⬝ᵥ g.v) - (g.v ⬝ᵥ g.v) + (1 / 2 : ℝ) * (g.v ⬝ᵥ g.v) = 0 := by ring
  rw [hz]; simp

/-- Galilean covariance of the free 3D Schrödinger equation for `galileiTransformWave`. -/
theorem galileiTransformWave_isFreeSchrodingerSolution_iff (g : GalileiTransform) (c : ℝ)
    {ψ : (Fin 3 → ℝ) → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    IsFreeSchrodingerSolution (galileiTransformWave g c ψ) ↔ IsFreeSchrodingerSolution ψ := by
  constructor
  · intro h x t
    have hres := galileiTransformWave_schrodinger_residual g c hψ x t
    dsimp only at hres
    rw [sub_eq_zero.mpr (h _ _)] at hres
    exact sub_eq_zero.mp ((mul_eq_zero.mp hres.symm).resolve_left (Complex.exp_ne_zero _))
  · intro h x' t'
    have hres := galileiTransformWave_schrodinger_residual g c hψ
      (galileiAct g⁻¹ x' t').1 (galileiAct g⁻¹ x' t').2
    dsimp only at hres
    rw [congrArg Prod.fst (galileiAct_inv_right g x' t'),
      congrArg Prod.snd (galileiAct_inv_right g x' t'), h _ _, sub_self, mul_zero] at hres
    exact sub_eq_zero.mp hres

/-- Galilean covariance of the free 3D Schrödinger equation for any pair of wave functions
related by `ψ'(x', t') = exp(i f(x, t)) ψ(x, t)`. -/
theorem galilei_covariance_freeSchrodinger (g : GalileiTransform) (c : ℝ)
    {ψ ψ' : (Fin 3 → ℝ) → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hrel : ∀ x t, ψ' (galileiAct g x t).1 (galileiAct g x t).2 =
      Complex.exp (I * Complex.ofReal (galileiPhase g.v g.R c x t)) * ψ x t) :
    IsFreeSchrodingerSolution ψ' ↔ IsFreeSchrodingerSolution ψ := by
  have heq : ψ' = galileiTransformWave g c ψ := by
    ext x' t'
    have h := hrel (galileiAct g⁻¹ x' t').1 (galileiAct g⁻¹ x' t').2
    rw [congrArg Prod.fst (galileiAct_inv_right g x' t'),
      congrArg Prod.snd (galileiAct_inv_right g x' t')] at h
    simpa [galileiTransformWave, galileiPhaseTransformWave] using h
  rw [heq]; exact galileiTransformWave_isFreeSchrodingerSolution_iff g c hψ

private lemma planeWave_contDiff (p : Fin 3 → ℝ) :
    ContDiff ℝ 2 (Function.uncurry fun (x : Fin 3 → ℝ) (t : ℝ) ↦
      Complex.exp (I * Complex.ofReal (p ⬝ᵥ x - (1 / 2 : ℝ) * (p ⬝ᵥ p) * t))) := by
  have harg : ContDiff ℝ 2 (fun q : (Fin 3 → ℝ) × ℝ ↦
      (∑ k : Fin 3, p k * q.1 k) - (1 / 2 : ℝ) * (p ⬝ᵥ p) * q.2) :=
    (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_pi.mp contDiff_fst k)).sub
      (contDiff_const.mul contDiff_snd)
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp harg)).cexp

private lemma planeWave_partialX (p x : Fin 3 → ℝ) (t : ℝ) (j : Fin 3) :
    partialX j (fun y ↦
      Complex.exp (I * Complex.ofReal (p ⬝ᵥ y - (1 / 2 : ℝ) * (p ⬝ᵥ p) * t))) x =
      I * Complex.ofReal (p j) *
        Complex.exp (I * Complex.ofReal (p ⬝ᵥ x - (1 / 2 : ℝ) * (p ⬝ᵥ p) * t)) := by
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := ∑ k : Fin 3, p k • ContinuousLinearMap.proj (R := ℝ) k
  let c₀ : ℝ := (1 / 2 : ℝ) * (p ⬝ᵥ p) * t
  have hL : HasFDerivAt (fun y ↦ p ⬝ᵥ y - (1 / 2 : ℝ) * (p ⬝ᵥ p) * t) L x := by
    have hfun : (fun y ↦ p ⬝ᵥ y - (1 / 2 : ℝ) * (p ⬝ᵥ p) * t) = fun y ↦ L y - c₀ :=
      funext fun y ↦ by simp [L, c₀, dotProduct]
    rw [hfun]
    have h := (L.hasFDerivAt (x := x)).fun_sub (hasFDerivAt_const c₀ x)
    rwa [sub_zero] at h
  rw [partialX_cexp_I hL.differentiableAt j]
  have hφ : partialX j (fun y ↦ p ⬝ᵥ y - (1 / 2 : ℝ) * (p ⬝ᵥ p) * t) x = p j := by
    rw [partialX, hL.fderiv]
    simp [L, Pi.single_apply]
  rw [hφ]; ring

private lemma planeWave_isFreeSchrodingerSolution (p : Fin 3 → ℝ) :
    IsFreeSchrodingerSolution (fun (x : Fin 3 → ℝ) (t : ℝ) ↦
      Complex.exp (I * Complex.ofReal (p ⬝ᵥ x - (1 / 2 : ℝ) * (p ⬝ᵥ p) * t))) := by
  intro x t
  let ψ : (Fin 3 → ℝ) → ℝ → ℂ := fun y s ↦
    Complex.exp (I * Complex.ofReal (p ⬝ᵥ y - (1 / 2 : ℝ) * (p ⬝ᵥ p) * s))
  have hlap : laplacian3 (fun y ↦ ψ y t) x = -Complex.ofReal (p ⬝ᵥ p) * ψ x t := by
    have h2 : ∀ j : Fin 3, partialX j (partialX j (fun y ↦ ψ y t)) x =
        -(Complex.ofReal (p j) ^ 2) * ψ x t := fun j ↦ by
      have h1 : partialX j (fun y ↦ ψ y t) = fun y ↦ (I * Complex.ofReal (p j)) • ψ y t :=
        funext fun y ↦ by simpa [ψ, smul_eq_mul] using planeWave_partialX p y t j
      have hpw : partialX j (fun y ↦ ψ y t) x = I * Complex.ofReal (p j) * ψ x t :=
        planeWave_partialX p x t j
      rw [h1, partialX_smul ((contDiff_spaceSlice (planeWave_contDiff p) t).differentiable
        two_ne_zero x), hpw]
      simp only [smul_eq_mul]
      linear_combination (Complex.ofReal (p j)) ^ 2 * ψ x t * I_sq
    simp only [laplacian3, h2, ← Finset.sum_mul, ← Finset.sum_neg_distrib, dotProduct,
      Complex.ofReal_sum, Complex.ofReal_mul, sq]
  have hdt : partialT ψ x t = (-I * Complex.ofReal ((1 / 2 : ℝ) * (p ⬝ᵥ p))) * ψ x t := by
    change deriv (ψ x) t = _
    have hr : HasDerivAt (fun s : ℝ ↦ p ⬝ᵥ x - (1 / 2 : ℝ) * (p ⬝ᵥ p) * s)
        (-((1 / 2 : ℝ) * (p ⬝ᵥ p))) t := by
      simpa using (hasDerivAt_const t (p ⬝ᵥ x)).fun_sub
        ((hasDerivAt_id t).const_mul ((1 / 2 : ℝ) * (p ⬝ᵥ p)))
    simpa [ψ, mul_comm, mul_neg, neg_mul] using ((hr.ofReal_comp).const_mul I).cexp.deriv
  rw [hlap, hdt]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring_nf; rw [I_sq]; ring

/-- Uniqueness of the Galilean ray-representation phase modulo an additive real constant:
any `C²` phase function `f(x, t)` that preserves all `C²` free Schrödinger solutions under
a Galilei transformation `g` must equal `galileiPhase g.v g.R c` for some `c : ℝ`. -/
theorem galilei_phase_unique (g : GalileiTransform) {f : (Fin 3 → ℝ) → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hcov : ∀ ψ : (Fin 3 → ℝ) → ℝ → ℂ, ContDiff ℝ 2 (Function.uncurry ψ) →
      IsFreeSchrodingerSolution ψ →
      IsFreeSchrodingerSolution (galileiPhaseTransformWave g f ψ)) :
    ∃ c : ℝ, ∀ x t, f x t = galileiPhase g.v g.R c x t := by
  have heval : ∀ (p x : Fin 3 → ℝ) (t : ℝ),
      (∑ k : Fin 3, Complex.ofReal (partialX k (fun y ↦ f y t) x - (g.R.1ᵀ *ᵥ g.v) k) *
        Complex.ofReal (p k)) +
      (Complex.ofReal ((1 / 2 : ℝ) * ∑ k : Fin 3, partialX k (fun y ↦ f y t) x ^ 2 -
          ∑ k : Fin 3, (g.R.1ᵀ *ᵥ g.v) k * partialX k (fun y ↦ f y t) x + partialT f x t) -
        (1 / 2 : ℂ) * I * Complex.ofReal (laplacian3 (fun y ↦ f y t) x)) = 0 := by
    intro p x t
    let ψ : (Fin 3 → ℝ) → ℝ → ℂ := fun y s ↦
      Complex.exp (I * Complex.ofReal (p ⬝ᵥ y - (1 / 2 : ℝ) * (p ⬝ᵥ p) * s))
    have hsol := hcov ψ (planeWave_contDiff p) (planeWave_isFreeSchrodingerSolution p)
    have hres := galileiPhaseTransform_schrodinger_residual g hf (planeWave_contDiff p) x t
    dsimp only at hres
    rw [sub_eq_zero.mpr (hsol _ _), planeWave_isFreeSchrodingerSolution p x t, sub_self,
      zero_sub] at hres
    have h1 := (mul_eq_zero.mp hres.symm).resolve_left (Complex.exp_ne_zero _)
    have hs :
        -(I * ∑ k : Fin 3, Complex.ofReal (partialX k (fun y ↦ f y t) x - (g.R.1ᵀ *ᵥ g.v) k) *
          partialX k (fun y ↦ ψ y t) x) =
        (∑ k : Fin 3, Complex.ofReal (partialX k (fun y ↦ f y t) x - (g.R.1ᵀ *ᵥ g.v) k) *
          Complex.ofReal (p k)) * ψ x t := by
      dsimp only [ψ]
      simp only [planeWave_partialX p x t, Finset.mul_sum, ← Finset.sum_neg_distrib,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by
        linear_combination
          -Complex.ofReal (partialX k (fun y ↦ f y t) x - (g.R.1ᵀ *ᵥ g.v) k) *
            Complex.ofReal (p k) *
            Complex.exp (I * Complex.ofReal (p ⬝ᵥ x - (1 / 2 : ℝ) * (p ⬝ᵥ p) * t)) * I_sq
    rw [hs, ← add_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_right (Complex.exp_ne_zero _)
  have hdx_eq : ∀ x t j, partialX j (fun y ↦ f y t) x = (g.R.1ᵀ *ᵥ g.v) j := by
    intro x t j
    have h0 := heval 0 x t
    have hj := heval (Pi.single j 1) x t
    simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero,
      zero_add] at h0
    rw [h0, add_zero, Finset.sum_eq_single j] at hj
    · simpa [sub_eq_zero] using hj
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  have hdt_eq : ∀ x t, partialT f x t = (1 / 2 : ℝ) * (g.v ⬝ᵥ g.v) := by
    intro x t
    have h0 := heval 0 x t
    simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, zero_add,
      hdx_eq] at h0
    have hre := congrArg Complex.re h0
    have hnorm : ∑ k : Fin 3, (g.R.1ᵀ *ᵥ g.v) k ^ 2 = g.v ⬝ᵥ g.v := by
      simpa [dotProduct, pow_two] using so3_transpose_dotProduct g.R g.v g.v
    have hnorm' : ∑ k : Fin 3, (g.R.1ᵀ *ᵥ g.v) k * (g.R.1ᵀ *ᵥ g.v) k = g.v ⬝ᵥ g.v := by
      simpa [dotProduct] using so3_transpose_dotProduct g.R g.v g.v
    simp [hnorm, hnorm'] at hre
    linarith
  let h : (Fin 3 → ℝ) → ℝ → ℝ := fun x t ↦ f x t - galileiPhase g.v g.R 0 x t
  have hh_x : ∀ t, Differentiable ℝ (fun z ↦ h z t) := fun t ↦
    ((contDiff_spaceSlice hf t).sub
      (contDiff_spaceSlice (contDiff_galileiPhase g.v g.R 0) t)).differentiable two_ne_zero
  have hh_t : Differentiable ℝ (fun s ↦ h 0 s) :=
    ((contDiff_timeSlice hf 0).sub
      (contDiff_timeSlice (contDiff_galileiPhase g.v g.R 0) 0)).differentiable two_ne_zero
  have hconst_x : ∀ t x, h x t = h 0 t := fun t x ↦ by
    refine is_const_of_fderiv_eq_zero (hh_x t) (fun y ↦ ?_) x 0
    ext v
    rw [vec_eq_sum_single v, map_sum, zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hfj : fderiv ℝ (fun z ↦ h z t) y (Pi.single j 1) = 0 := by
      change partialX j (fun z ↦ f z t - galileiPhase g.v g.R 0 z t) y = 0
      rw [partialX_sub ((contDiff_spaceSlice hf t).differentiable two_ne_zero y)
          ((contDiff_spaceSlice (contDiff_galileiPhase g.v g.R 0) t).differentiable two_ne_zero y),
        hdx_eq, galileiPhase_partialX, sub_self]
    rw [map_smul, hfj, smul_zero]
  have hconst_t : ∀ t, h 0 t = h 0 0 := fun t ↦
    is_const_of_deriv_eq_zero hh_t
      (fun s ↦ by
        have hd := (((contDiff_timeSlice hf 0).differentiable two_ne_zero s).hasDerivAt.fun_sub
          ((contDiff_timeSlice (contDiff_galileiPhase g.v g.R 0) 0).differentiable
            two_ne_zero s).hasDerivAt).deriv
        change deriv (fun r ↦ f 0 r - galileiPhase g.v g.R 0 0 r) s = 0
        rw [hd]
        change partialT f 0 s - partialT (galileiPhase g.v g.R 0) 0 s = 0
        rw [hdt_eq, galileiPhase_partialT, sub_self]) t 0
  refine ⟨f 0 0, fun x t ↦ ?_⟩
  have hval : h x t = f 0 0 := by rw [hconst_x t x, hconst_t t]; simp [h, galileiPhase]
  have hshift : galileiPhase g.v g.R (f 0 0) x t = galileiPhase g.v g.R 0 x t + f 0 0 := by
    simp [galileiPhase]
  linarith [hval, hshift]

end GalileiSchrodinger

end Papers.arxiv_2304_08097
