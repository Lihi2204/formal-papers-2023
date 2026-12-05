module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Amit Acharya, "Hidden
   convexity in the heat, linear transport, and Euler's rigid body equations: A computational
   approach", arXiv:2304.09418 (v1), https://arxiv.org/abs/2304.09418. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2304_09418.EulerRigidBodyDuality

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix

/-!
# Continuum Newton-Raphson Linearization and Directional Jacobian for Euler's System

Formalization in Lean under standard Lean axioms of the continuum dual-to-primal (DtP)
linearization, directional Jacobian bilinear form, three-integral partial-derivative decomposition,
and exact directional derivative of the weak residual for Euler's rigid-body system with and
without Rayleigh damping from Uditnarayan Kouskiya and Amit Acharya, *"Hidden convexity in the
heat, linear transport, and Euler's rigid body equations: A computational approach"*,
`arXiv:2304.09418v1` (`https://arxiv.org/abs/2304.09418`).

## Main declarations

- **DtP variation and continuity API**: `eulerDtPVar_zero_left`, `eulerDtPVar_add`,
  `eulerDtPVar_smul`, `eulerDtPVar_eq_sum_partial`, `eulerDtPVar_apply_eq_sum_partial`,
  `eulerDtPVar_eq_sum_deriv_single`, `continuousOn_eulerDerivVecF_comp`,
  `continuousOn_inv_eulerDualMatrix_base`, `continuousOn_eulerDtP_base`.
- **Continuum directional Jacobian and linearization**: `eulerJacobian`, `eulerJacobian_def`,
  `eulerJacobian_apply`, `eulerJacobian_eq_three_integrals`, `eulerJacobian_zero_dlam`,
  `eulerJacobian_zero_δlam`, `eulerJacobian_smul_dlam`, `eulerJacobian_smul_δlam`,
  `eulerJacobian_add_dlam`, `eulerJacobian_add_δlam`,
  `hasDerivAt_eulerWeakResidual_eq_eulerJacobian`.

## Source correspondence

Read against `dual_heat_wave_ERB.tex` (`arXiv:2304.09418v1`,
Section 5.3 `\label{sec:euler_algorithm}`, lines 845–860 and 918–961): continuum weak residual
`\eqref{eq:euler_resi}` and directional Jacobian $J[d\lambda; \delta\lambda]$.

-/

public section

noncomputable section

namespace Papers.arxiv_2304_09418

open Matrix Set Filter
open scoped Interval Matrix Topology

/-! ### 1. Continuum Newton-Raphson Residual, DtP Linearization, and Jacobian -/

section ContinuumNewtonRaphson

private lemma deriv_zero_fun : deriv (0 : ℝ → Fin 3 → ℝ) = 0 := by
  ext t i; exact congrFun (hasDerivAt_const t (0 : Fin 3 → ℝ)).deriv i

/-- Vanishing of `eulerDtPVar` at zero dual perturbation `(0, 0)`. -/
@[simp]
theorem eulerDtPVar_zero_left (I : Fin 3 → ℝ) (ν a : ℝ) (ω lam : Fin 3 → ℝ) :
    eulerDtPVar I ν a ω lam 0 0 = 0 := by simp [eulerDtPVar_def]

/-- Additivity of `eulerDtPVar` in the dual perturbation pair `(dlam, dlam')`. -/
theorem eulerDtPVar_add (I : Fin 3 → ℝ) (ν a : ℝ) (ω lam dlam₁ dlam₂ dlam'₁ dlam'₂ : Fin 3 → ℝ) :
    eulerDtPVar I ν a ω lam (dlam₁ + dlam₂) (dlam'₁ + dlam'₂) =
      eulerDtPVar I ν a ω lam dlam₁ dlam'₁ + eulerDtPVar I ν a ω lam dlam₂ dlam'₂ := by
  rw [eulerDtPVar_def, eulerDtPVar_def, eulerDtPVar_def, ← Matrix.mulVec_add]
  congr 1; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel

/-- Scalar homogeneity of `eulerDtPVar` in the dual perturbation pair `(dlam, dlam')`. -/
theorem eulerDtPVar_smul (I : Fin 3 → ℝ) (ν a c : ℝ) (ω lam dlam dlam' : Fin 3 → ℝ) :
    eulerDtPVar I ν a ω lam (c • dlam) (c • dlam') =
      c • eulerDtPVar I ν a ω lam dlam dlam' := by
  rw [eulerDtPVar_def, eulerDtPVar_def, ← Matrix.mulVec_smul]
  congr 1; simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_add]

/-- Componentwise partial-derivative expansion of `eulerDtPVar`:
$\delta\hat{\omega} = \sum_{j=0}^2 \bigl(\delta\lambda_j\,\mathbb{K}^{-1}\mathbf{f}_j +
\delta\dot{\lambda}_j\,\mathbb{K}^{-1}\mathbf{g}_j\bigr)$. -/
theorem eulerDtPVar_eq_sum_partial (I : Fin 3 → ℝ) (ν a : ℝ) (ω lam dlam dlam' : Fin 3 → ℝ) :
    eulerDtPVar I ν a ω lam dlam dlam' =
      ∑ j : Fin 3,
        (dlam j • ((eulerDualMatrix I a lam)⁻¹ *ᵥ eulerDerivVecF I ν ω j) +
          dlam' j • ((eulerDualMatrix I a lam)⁻¹ *ᵥ eulerDerivVecG I j)) := by
  rw [eulerDtPVar_def, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- Coordinatewise partial-derivative expansion of `eulerDtPVar`. -/
theorem eulerDtPVar_apply_eq_sum_partial (I : Fin 3 → ℝ) (ν a : ℝ)
    (ω lam dlam dlam' : Fin 3 → ℝ) (i : Fin 3) :
    eulerDtPVar I ν a ω lam dlam dlam' i =
      ∑ j : Fin 3,
        (((eulerDualMatrix I a lam)⁻¹ *ᵥ eulerDerivVecF I ν ω j) i * dlam j +
          ((eulerDualMatrix I a lam)⁻¹ *ᵥ eulerDerivVecG I j) i * dlam' j) := by
  rw [eulerDtPVar_eq_sum_partial]
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (dlam _),
    mul_comm (dlam' _)]

/-- Bridge between `eulerDtPVar` and actual coordinate partial derivatives of `eulerDtP`. -/
theorem eulerDtPVar_eq_sum_deriv_single {I : Fin 3 → ℝ} {ν a : ℝ}
    {ωBase lam lam' dlam dlam' : Fin 3 → ℝ}
    (hK : IsUnit (eulerDualMatrix I a lam).det) :
    eulerDtPVar I ν a (eulerDtP I ν a ωBase lam lam') lam dlam dlam' =
      ∑ j : Fin 3,
        (dlam j • deriv (fun s : ℝ ↦
            eulerDtP I ν a ωBase (lam + s • Pi.single j 1) lam') 0 +
          dlam' j • deriv (fun s : ℝ ↦
            eulerDtP I ν a ωBase lam (lam' + s • Pi.single j 1)) 0) := by
  rw [eulerDtPVar_eq_sum_partial]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [(hasDerivAt_eulerDtP_lam_single hK j).deriv,
      (hasDerivAt_eulerDtP_lamDeriv_single I ν a ωBase lam lam' j).deriv]

/-- Continuum Newton-Raphson Jacobian functional $J[d\lambda; \delta\lambda]$. -/
def eulerJacobian (I : Fin 3 → ℝ) (ν a T : ℝ) (ωBase lam dlam δlam : ℝ → Fin 3 → ℝ) : ℝ :=
  let ωhat := fun t ↦ eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)
  let dωhat := fun t ↦ eulerDtPVar I ν a (ωhat t) (lam t) (dlam t) (deriv dlam t)
  ∫ t in (0 : ℝ)..T, ∑ i : Fin 3,
    ((-I i * deriv δlam t i + ν * I i * δlam t i) * dωhat t i +
      eulerCoeff I i * δlam t i * ωhat t (i + 2) * dωhat t (i + 1) +
      eulerCoeff I i * δlam t i * ωhat t (i + 1) * dωhat t (i + 2))

/-- Definitional expansion of `eulerJacobian`. -/
theorem eulerJacobian_def (I : Fin 3 → ℝ) (ν a T : ℝ) (ωBase lam dlam δlam : ℝ → Fin 3 → ℝ) :
    eulerJacobian I ν a T ωBase lam dlam δlam =
      let ωhat := fun t ↦ eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)
      let dωhat := fun t ↦ eulerDtPVar I ν a (ωhat t) (lam t) (dlam t) (deriv dlam t)
      ∫ t in (0 : ℝ)..T, ∑ i : Fin 3,
        ((-I i * deriv δlam t i + ν * I i * δlam t i) * dωhat t i +
          eulerCoeff I i * δlam t i * ωhat t (i + 2) * dωhat t (i + 1) +
          eulerCoeff I i * δlam t i * ωhat t (i + 1) * dωhat t (i + 2)) := by rfl

/-- Evaluation of `eulerJacobian`. -/
@[simp, grind =]
theorem eulerJacobian_apply (I : Fin 3 → ℝ) (ν a T : ℝ) (ωBase lam dlam δlam : ℝ → Fin 3 → ℝ) :
    eulerJacobian I ν a T ωBase lam dlam δlam =
      let ωhat := fun t ↦ eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)
      let dωhat := fun t ↦ eulerDtPVar I ν a (ωhat t) (lam t) (dlam t) (deriv dlam t)
      ∫ t in (0 : ℝ)..T, ∑ i : Fin 3,
        ((-I i * deriv δlam t i + ν * I i * δlam t i) * dωhat t i +
          eulerCoeff I i * δlam t i * ωhat t (i + 2) * dωhat t (i + 1) +
          eulerCoeff I i * δlam t i * ωhat t (i + 1) * dωhat t (i + 2)) := by rfl

private lemma continuous_deriv_of_contDiff_one' {f : ℝ → Fin 3 → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (deriv f) := by
  rw [continuous_pi_iff]; intro i
  have hproj : ContDiff ℝ 1 (fun t ↦ f t i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.comp hf
  have heq : (fun t ↦ deriv f t i) = deriv (fun t ↦ f t i) := by
    ext t; exact ((hasDerivAt_pi.mp ((hf.differentiable one_ne_zero t).hasDerivAt)) i).deriv.symm
  rw [heq]; exact hproj.continuous_deriv le_rfl

private lemma continuous_eulerDualMatrix' (I : Fin 3 → ℝ) (a : ℝ) :
    Continuous (eulerDualMatrix I a) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [eulerDualMatrix_apply] <;> fun_prop

private lemma continuousAt_inv_eulerDualMatrix' {I : Fin 3 → ℝ} {a : ℝ} {lam : Fin 3 → ℝ}
    (hK : IsUnit (eulerDualMatrix I a lam).det) :
    ContinuousAt (fun μ ↦ (eulerDualMatrix I a μ)⁻¹) lam := by
  have hinv : ContinuousAt Ring.inverse (eulerDualMatrix I a lam).det := by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hK.ne_zero
  exact (continuousAt_matrix_inv _ hinv).comp (continuous_eulerDualMatrix' I a).continuousAt

private lemma exists_radius_of_continuous_isUnit' {f : ℝ × ℝ → ℝ} (hf : Continuous f) (T : ℝ)
    (hK : ∀ t ∈ uIcc 0 T, IsUnit (f (0, t))) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε ∈ Icc (-r) r, ∀ t ∈ uIcc 0 T, IsUnit (f (ε, t)) := by
  have hU_open : IsOpen {p : ℝ × ℝ | f p ≠ 0} :=
    hf.isOpen_preimage _ (isOpen_ne (x := (0 : ℝ)))
  have h0_sub : ({0} : Set ℝ) ×ˢ uIcc 0 T ⊆ {p : ℝ × ℝ | f p ≠ 0} := by
    rintro ⟨ε, t⟩ ⟨hε, ht⟩; rw [mem_singleton_iff] at hε; subst hε; exact (hK t ht).ne_zero
  obtain ⟨u, _, hu_open, _, h0u, htv, hu_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc hU_open h0_sub
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hu_open 0 (h0u (mem_singleton 0))
  refine ⟨δ / 2, half_pos hδ_pos, fun ε hε t ht ↦ isUnit_iff_ne_zero.mpr (hu_sub ⟨?_, htv ht⟩)⟩
  refine hball ?_
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith [hε.1], by linarith [hε.2]⟩

private lemma exists_radius_isUnit_eulerDualMatrix' {I : Fin 3 → ℝ} {a T : ℝ}
    {lam dlam : ℝ → Fin 3 → ℝ} (hlam : Continuous lam) (hdlam : Continuous dlam)
    (hK : ∀ t ∈ uIcc 0 T, IsUnit (eulerDualMatrix I a (lam t)).det) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε ∈ Icc (-r) r, ∀ t ∈ uIcc 0 T,
      IsUnit (eulerDualMatrix I a (lam t + ε • dlam t)).det := by
  let c : ℝ × ℝ → Fin 3 → ℝ := fun p i ↦ (lam p.2 i + p.1 * dlam p.2 i) * eulerCoeff I i
  let f : ℝ × ℝ → ℝ := fun p ↦
    a ^ 3 - a * (c p 0 ^ 2 + c p 1 ^ 2 + c p 2 ^ 2) + 2 * c p 0 * c p 1 * c p 2
  have hc : ∀ i : Fin 3, Continuous fun p : ℝ × ℝ ↦ c p i := fun i ↦
    (((continuous_apply i).comp (hlam.comp continuous_snd)).add
      (continuous_fst.mul ((continuous_apply i).comp (hdlam.comp continuous_snd)))).mul
      continuous_const
  have hf_cont : Continuous f :=
    (continuous_const.sub (continuous_const.mul
      ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)))).add
      (((continuous_const.mul (hc 0)).mul (hc 1)).mul (hc 2))
  have hf_eq : ∀ ε t : ℝ, f (ε, t) = (eulerDualMatrix I a (lam t + ε • dlam t)).det :=
    fun ε t ↦ (det_eulerDualMatrix I a (lam t + ε • dlam t)).symm
  obtain ⟨r, hr, hunit⟩ := exists_radius_of_continuous_isUnit' hf_cont T fun t ht ↦ by
    rw [hf_eq, zero_smul, add_zero]; exact hK t ht
  exact ⟨r, hr, fun ε hε t ht ↦ by rw [← hf_eq ε t]; exact hunit ε hε t ht⟩

private lemma continuousOn_inv_eulerDualMatrix_pert {I : Fin 3 → ℝ} {a : ℝ}
    {K_prod : Set (ℝ × ℝ)} {lam dlam : ℝ → Fin 3 → ℝ}
    (hlam : Continuous lam) (hdlam : Continuous dlam)
    (hunit : ∀ p ∈ K_prod, IsUnit (eulerDualMatrix I a (lam p.2 + p.1 • dlam p.2)).det) :
    ContinuousOn (fun p : ℝ × ℝ ↦ (eulerDualMatrix I a (lam p.2 + p.1 • dlam p.2))⁻¹) K_prod := by
  let μP : ℝ × ℝ → Fin 3 → ℝ := fun p ↦ lam p.2 + p.1 • dlam p.2
  have hμP_cont : Continuous μP :=
    (hlam.comp continuous_snd).add (continuous_fst.smul (hdlam.comp continuous_snd))
  exact fun p hp ↦ (ContinuousAt.comp (f := μP)
    (continuousAt_inv_eulerDualMatrix' (hunit p hp))
    (hμP_cont.continuousAt (x := p))).continuousWithinAt

private lemma continuousOn_eulerDtP_pert' (I : Fin 3 → ℝ) (ν : ℝ) {a : ℝ} {K_prod : Set (ℝ × ℝ)}
    {ωBase lam lam' dlam dlam' : ℝ → Fin 3 → ℝ}
    (hωBase : Continuous ωBase) (hlam : Continuous lam) (hlam' : Continuous lam')
    (hdlam : Continuous dlam) (hdlam' : Continuous dlam')
    (hunit : ∀ p ∈ K_prod, IsUnit (eulerDualMatrix I a (lam p.2 + p.1 • dlam p.2)).det) :
    ContinuousOn (fun p : ℝ × ℝ ↦ eulerDtP I ν a (ωBase p.2)
        (lam p.2 + p.1 • dlam p.2) (lam' p.2 + p.1 • dlam' p.2)) K_prod := by
  have heq : (fun p : ℝ × ℝ ↦ eulerDtP I ν a (ωBase p.2)
      (lam p.2 + p.1 • dlam p.2) (lam' p.2 + p.1 • dlam' p.2)) =
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦ q.1 *ᵥ q.2) ∘
        fun p : ℝ × ℝ ↦ ((eulerDualMatrix I a (lam p.2 + p.1 • dlam p.2))⁻¹,
          fun j : Fin 3 ↦ a * ωBase p.2 j + I j * (lam' p.2 j + p.1 * dlam' p.2 j) -
            ν * I j * (lam p.2 j + p.1 * dlam p.2 j)) := by
    ext p i; rw [eulerDtP_def]; rfl
  have hrhs : Continuous fun p : ℝ × ℝ ↦ fun j : Fin 3 ↦
      a * ωBase p.2 j + I j * (lam' p.2 j + p.1 * dlam' p.2 j) -
        ν * I j * (lam p.2 j + p.1 * dlam p.2 j) :=
    continuous_pi fun j ↦
      ((continuous_const.mul ((continuous_apply j).comp (hωBase.comp continuous_snd))).add
        (continuous_const.mul (((continuous_apply j).comp (hlam'.comp continuous_snd)).add
          (continuous_fst.mul ((continuous_apply j).comp (hdlam'.comp continuous_snd)))))).sub
        (continuous_const.mul (((continuous_apply j).comp (hlam.comp continuous_snd)).add
          (continuous_fst.mul ((continuous_apply j).comp (hdlam.comp continuous_snd)))))
  rw [heq]
  exact (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
    ((continuousOn_inv_eulerDualMatrix_pert hlam hdlam hunit).prodMk hrhs.continuousOn)

/-- Continuity of the partial-derivative vector `x ↦ eulerDerivVecF I ν (w x) k` along any
continuous curve `w` on `S`. -/
theorem continuousOn_eulerDerivVecF_comp (I : Fin 3 → ℝ) (ν : ℝ) {α : Type*}
    [TopologicalSpace α] {S : Set α} {w : α → Fin 3 → ℝ} (hw : ContinuousOn w S) (k : Fin 3) :
    ContinuousOn (fun x ↦ eulerDerivVecF I ν (w x) k) S := by
  have hwi : ∀ m : Fin 3, ContinuousOn (fun x ↦ w x m) S := fun m ↦
    (continuous_apply m).comp_continuousOn hw
  rw [continuousOn_pi]; intro j
  match k, j with
  | 0, 0 => simp only [eulerDerivVecF_zero]; exact continuousOn_const
  | 0, 1 => simp only [eulerDerivVecF_zero]; exact continuousOn_const.mul (hwi 2)
  | 0, 2 => simp only [eulerDerivVecF_zero]; exact continuousOn_const.mul (hwi 1)
  | 1, 0 => simp only [eulerDerivVecF_one]; exact continuousOn_const.mul (hwi 2)
  | 1, 1 => simp only [eulerDerivVecF_one]; exact continuousOn_const
  | 1, 2 => simp only [eulerDerivVecF_one]; exact continuousOn_const.mul (hwi 0)
  | 2, 0 => simp only [eulerDerivVecF_two]; exact continuousOn_const.mul (hwi 1)
  | 2, 1 => simp only [eulerDerivVecF_two]; exact continuousOn_const.mul (hwi 0)
  | 2, 2 => simp only [eulerDerivVecF_two]; exact continuousOn_const

private lemma continuousOn_eulerDtPVar_pert (I : Fin 3 → ℝ) (ν : ℝ) {a : ℝ}
    {K_prod : Set (ℝ × ℝ)} {lam dlam dlam' : ℝ → Fin 3 → ℝ} {w : ℝ → ℝ → Fin 3 → ℝ}
    (hlam : Continuous lam) (hdlam : Continuous dlam) (hdlam' : Continuous dlam')
    (hw : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) K_prod)
    (hunit : ∀ p ∈ K_prod, IsUnit (eulerDualMatrix I a (lam p.2 + p.1 • dlam p.2)).det) :
    ContinuousOn (fun p : ℝ × ℝ ↦ eulerDtPVar I ν a (w p.1 p.2)
        (lam p.2 + p.1 • dlam p.2) (dlam p.2) (dlam' p.2)) K_prod := by
  have heq : (fun p : ℝ × ℝ ↦ eulerDtPVar I ν a (w p.1 p.2)
      (lam p.2 + p.1 • dlam p.2) (dlam p.2) (dlam' p.2)) =
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦ q.1 *ᵥ q.2) ∘
        fun p : ℝ × ℝ ↦ ((eulerDualMatrix I a (lam p.2 + p.1 • dlam p.2))⁻¹,
          ∑ k : Fin 3, dlam p.2 k • eulerDerivVecF I ν (w p.1 p.2) k +
            ∑ k : Fin 3, dlam' p.2 k • eulerDerivVecG I k) := by
    ext p i; rw [eulerDtPVar_def]; rfl
  have hrhs : ContinuousOn (fun p : ℝ × ℝ ↦
      ∑ k : Fin 3, dlam p.2 k • eulerDerivVecF I ν (w p.1 p.2) k +
        ∑ k : Fin 3, dlam' p.2 k • eulerDerivVecG I k) K_prod :=
    (continuousOn_finsetSum Finset.univ fun k _ ↦
      ((continuous_apply k).comp (hdlam.comp continuous_snd)).continuousOn.smul
        (continuousOn_eulerDerivVecF_comp I ν hw k)).fun_add
      (continuousOn_finsetSum Finset.univ fun k _ ↦
        ((continuous_apply k).comp (hdlam'.comp continuous_snd)).continuousOn.smul
          continuousOn_const)
  rw [heq]
  exact (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
    ((continuousOn_inv_eulerDualMatrix_pert hlam hdlam hunit).prodMk hrhs)

private lemma continuousOn_eulerWeakAndJac_integrands (I : Fin 3 → ℝ) (ν : ℝ)
    {K_prod : Set (ℝ × ℝ)} {δlam δlam' : ℝ → Fin 3 → ℝ} {w dw : ℝ → ℝ → Fin 3 → ℝ}
    (hδlam : Continuous δlam) (hδlam' : Continuous δlam')
    (hw : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) K_prod)
    (hdw : ContinuousOn (fun p : ℝ × ℝ ↦ dw p.1 p.2) K_prod) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∑ i : Fin 3,
        (-I i * w p.1 p.2 i * δlam' p.2 i +
          δlam p.2 i * eulerCoeff I i * (w p.1 p.2 (i + 1) * w p.1 p.2 (i + 2)) +
          ν * I i * δlam p.2 i * w p.1 p.2 i)) K_prod ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ∑ i : Fin 3,
        ((-I i * δlam' p.2 i + ν * I i * δlam p.2 i) * dw p.1 p.2 i +
          eulerCoeff I i * δlam p.2 i * w p.1 p.2 (i + 2) * dw p.1 p.2 (i + 1) +
          eulerCoeff I i * δlam p.2 i * w p.1 p.2 (i + 1) * dw p.1 p.2 (i + 2))) K_prod := by
  have hwi : ∀ j : Fin 3, ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2 j) K_prod := fun j ↦
    (continuous_apply j).comp_continuousOn hw
  have hdwi : ∀ j : Fin 3, ContinuousOn (fun p : ℝ × ℝ ↦ dw p.1 p.2 j) K_prod := fun j ↦
    (continuous_apply j).comp_continuousOn hdw
  have hδi : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ ↦ δlam p.2 i) K_prod := fun i ↦
    ((continuous_apply i).comp (hδlam.comp continuous_snd)).continuousOn
  have hδ'i : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ ↦ δlam' p.2 i) K_prod := fun i ↦
    ((continuous_apply i).comp (hδlam'.comp continuous_snd)).continuousOn
  refine ⟨continuousOn_finsetSum Finset.univ fun i _ ↦ ?_,
      continuousOn_finsetSum Finset.univ fun i _ ↦ ?_⟩
  · exact (((continuousOn_const.fun_mul (hwi i)).fun_mul (hδ'i i)).fun_add
      (((hδi i).fun_mul continuousOn_const).fun_mul
        ((hwi (i + 1)).fun_mul (hwi (i + 2))))).fun_add
      ((continuousOn_const.fun_mul (hδi i)).fun_mul (hwi i))
  · exact ((((continuousOn_const.fun_mul (hδ'i i)).fun_add
        (continuousOn_const.fun_mul (hδi i))).fun_mul (hdwi i)).fun_add
      (((continuousOn_const.fun_mul (hδi i)).fun_mul (hwi (i + 2))).fun_mul
        (hdwi (i + 1)))).fun_add
      (((continuousOn_const.fun_mul (hδi i)).fun_mul (hwi (i + 1))).fun_mul
        (hdwi (i + 2)))

/-- Continuity of the inverse dual Hessian `t ↦ (eulerDualMatrix I a (lam t))⁻¹` on `uIcc 0 T`
whenever `lam` is continuous and `det K(I, a, lam t)` is a unit on `uIcc 0 T`. -/
theorem continuousOn_inv_eulerDualMatrix_base {I : Fin 3 → ℝ} {a T : ℝ}
    {lam : ℝ → Fin 3 → ℝ} (hlam : Continuous lam)
    (hK : ∀ t ∈ uIcc 0 T, IsUnit (eulerDualMatrix I a (lam t)).det) :
    ContinuousOn (fun t ↦ (eulerDualMatrix I a (lam t))⁻¹) (uIcc 0 T) :=
  fun t ht ↦ ((continuousAt_inv_eulerDualMatrix' (hK t ht)).comp
    (hlam.continuousAt (x := t))).continuousWithinAt

/-- Continuity of the DtP-recovered primal trajectory `t ↦ eulerDtP I ν a (ωBase t) (lam t)
(deriv lam t)` on `uIcc 0 T` for continuous `ωBase` and $C^1$ `lam` with invertible dual
Hessian. -/
theorem continuousOn_eulerDtP_base {I : Fin 3 → ℝ} (ν : ℝ) {a T : ℝ}
    {ωBase lam : ℝ → Fin 3 → ℝ} (hωBase : Continuous ωBase) (hlam : ContDiff ℝ 1 lam)
    (hK : ∀ t ∈ uIcc 0 T, IsUnit (eulerDualMatrix I a (lam t)).det) :
    ContinuousOn (fun t ↦ eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)) (uIcc 0 T) := by
  have heq : (fun t ↦ eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)) =
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦ q.1 *ᵥ q.2) ∘
        fun t ↦ ((eulerDualMatrix I a (lam t))⁻¹,
          fun j ↦ a * ωBase t j + I j * deriv lam t j - ν * I j * lam t j) := by
    ext t i; rw [eulerDtP_def]; rfl
  have hlam' := continuous_deriv_of_contDiff_one' hlam
  have hrhs : Continuous fun t ↦ fun j : Fin 3 ↦
      a * ωBase t j + I j * deriv lam t j - ν * I j * lam t j :=
    continuous_pi fun j ↦
      ((continuous_const.mul ((continuous_apply j).comp hωBase)).add
        (continuous_const.mul ((continuous_apply j).comp hlam'))).sub
        (continuous_const.mul ((continuous_apply j).comp hlam.continuous))
  rw [heq]
  exact (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
    ((continuousOn_inv_eulerDualMatrix_base hlam.continuous hK).prodMk hrhs.continuousOn)

private lemma continuousOn_eulerDtPVar_base {I : Fin 3 → ℝ} (ν : ℝ) {a T : ℝ}
    {ωBase lam dlam : ℝ → Fin 3 → ℝ}
    (hωBase : Continuous ωBase) (hlam : ContDiff ℝ 1 lam) (hdlam : ContDiff ℝ 1 dlam)
    (hK : ∀ t ∈ uIcc 0 T, IsUnit (eulerDualMatrix I a (lam t)).det) :
    ContinuousOn (fun t ↦ eulerDtPVar I ν a
        (eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)) (lam t) (dlam t) (deriv dlam t))
      (uIcc 0 T) := by
  have hdlam' := continuous_deriv_of_contDiff_one' hdlam
  have hω := continuousOn_eulerDtP_base ν hωBase hlam hK
  have heq : (fun t ↦ eulerDtPVar I ν a
      (eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)) (lam t) (dlam t) (deriv dlam t)) =
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦ q.1 *ᵥ q.2) ∘
        fun t ↦ ((eulerDualMatrix I a (lam t))⁻¹,
          ∑ k : Fin 3, dlam t k • eulerDerivVecF I ν
            (eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)) k +
            ∑ k : Fin 3, deriv dlam t k • eulerDerivVecG I k) := by
    ext t i; rw [eulerDtPVar_def]; rfl
  have hrhs : ContinuousOn (fun t ↦
      ∑ k : Fin 3, dlam t k • eulerDerivVecF I ν
        (eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)) k +
        ∑ k : Fin 3, deriv dlam t k • eulerDerivVecG I k) (uIcc 0 T) :=
    (continuousOn_finsetSum Finset.univ fun k _ ↦
      ((continuous_apply k).comp hdlam.continuous).continuousOn.smul
        (continuousOn_eulerDerivVecF_comp I ν hω k)).fun_add
      (continuousOn_finsetSum Finset.univ fun k _ ↦
        ((continuous_apply k).comp hdlam').continuousOn.smul continuousOn_const)
  rw [heq]
  exact (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
    ((continuousOn_inv_eulerDualMatrix_base hlam.continuous hK).prodMk hrhs)

private lemma intervalIntegrable_eulerJacobian_parts {I : Fin 3 → ℝ} (ν : ℝ) {a T : ℝ}
    {ωBase lam dlam δlam : ℝ → Fin 3 → ℝ}
    (hωBase : Continuous ωBase) (hlam : ContDiff ℝ 1 lam)
    (hdlam : ContDiff ℝ 1 dlam) (hδlam : ContDiff ℝ 1 δlam)
    (hK : ∀ t ∈ uIcc 0 T, IsUnit (eulerDualMatrix I a (lam t)).det) :
    IntervalIntegrable (fun t ↦ ∑ i : Fin 3, (-I i * deriv δlam t i + ν * I i * δlam t i) *
        eulerDtPVar I ν a (eulerDtP I ν a (ωBase t) (lam t) (deriv lam t))
          (lam t) (dlam t) (deriv dlam t) i) MeasureTheory.volume 0 T ∧
      IntervalIntegrable (fun t ↦ ∑ i : Fin 3, eulerCoeff I i * δlam t i *
          eulerDtP I ν a (ωBase t) (lam t) (deriv lam t) (i + 2) *
          eulerDtPVar I ν a (eulerDtP I ν a (ωBase t) (lam t) (deriv lam t))
            (lam t) (dlam t) (deriv dlam t) (i + 1)) MeasureTheory.volume 0 T ∧
      IntervalIntegrable (fun t ↦ ∑ i : Fin 3, eulerCoeff I i * δlam t i *
          eulerDtP I ν a (ωBase t) (lam t) (deriv lam t) (i + 1) *
          eulerDtPVar I ν a (eulerDtP I ν a (ωBase t) (lam t) (deriv lam t))
            (lam t) (dlam t) (deriv dlam t) (i + 2)) MeasureTheory.volume 0 T := by
  have hω_i : ∀ k : Fin 3, ContinuousOn
      (fun t ↦ eulerDtP I ν a (ωBase t) (lam t) (deriv lam t) k) (uIcc 0 T) := fun k ↦
    (continuous_apply k).comp_continuousOn (continuousOn_eulerDtP_base ν hωBase hlam hK)
  have hdw_i : ∀ k : Fin 3, ContinuousOn (fun t ↦ eulerDtPVar I ν a
      (eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)) (lam t) (dlam t) (deriv dlam t) k)
      (uIcc 0 T) := fun k ↦
    (continuous_apply k).comp_continuousOn (continuousOn_eulerDtPVar_base ν hωBase hlam hdlam hK)
  have hδ_i : ∀ i : Fin 3, ContinuousOn (fun t ↦ δlam t i) (uIcc 0 T) := fun i ↦
    ((continuous_apply i).comp hδlam.continuous).continuousOn
  have hδ'_i : ∀ i : Fin 3, ContinuousOn (fun t ↦ deriv δlam t i) (uIcc 0 T) := fun i ↦
    ((continuous_apply i).comp (continuous_deriv_of_contDiff_one' hδlam)).continuousOn
  refine ⟨(continuousOn_finsetSum Finset.univ fun i _ ↦
      ((continuousOn_const.fun_mul (hδ'_i i)).fun_add
        (continuousOn_const.fun_mul (hδ_i i))).fun_mul (hdw_i i)).intervalIntegrable,
    (continuousOn_finsetSum Finset.univ fun i _ ↦
      ((continuousOn_const.fun_mul (hδ_i i)).fun_mul (hω_i (i + 2))).fun_mul
        (hdw_i (i + 1))).intervalIntegrable,
    (continuousOn_finsetSum Finset.univ fun i _ ↦
      ((continuousOn_const.fun_mul (hδ_i i)).fun_mul (hω_i (i + 1))).fun_mul
        (hdw_i (i + 2))).intervalIntegrable⟩

/-- Decomposition of `eulerJacobian` into the three explicit partial-derivative integrals. -/
theorem eulerJacobian_eq_three_integrals {I : Fin 3 → ℝ} {ν a T : ℝ}
    {ωBase lam dlam δlam : ℝ → Fin 3 → ℝ}
    (hωBase : Continuous ωBase) (hlam : ContDiff ℝ 1 lam)
    (hdlam : ContDiff ℝ 1 dlam) (hδlam : ContDiff ℝ 1 δlam)
    (hK : ∀ t ∈ Set.uIcc 0 T, IsUnit (eulerDualMatrix I a (lam t)).det) :
    let ωhat : ℝ → Fin 3 → ℝ := fun t ↦ eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)
    let pLam : ℝ → Fin 3 → Fin 3 → ℝ :=
      fun t j ↦ (eulerDualMatrix I a (lam t))⁻¹ *ᵥ eulerDerivVecF I ν (ωhat t) j
    let pLam' : ℝ → Fin 3 → Fin 3 → ℝ :=
      fun t j ↦ (eulerDualMatrix I a (lam t))⁻¹ *ᵥ eulerDerivVecG I j
    eulerJacobian I ν a T ωBase lam dlam δlam =
      (∫ t in (0 : ℝ)..T, ∑ i : Fin 3, (-I i * deriv δlam t i + ν * I i * δlam t i) *
        ∑ j : Fin 3, (pLam t j i * dlam t j + pLam' t j i * deriv dlam t j)) +
      (∫ t in (0 : ℝ)..T, ∑ i : Fin 3, eulerCoeff I i * δlam t i * ωhat t (i + 2) *
        ∑ j : Fin 3, (pLam t j (i + 1) * dlam t j + pLam' t j (i + 1) * deriv dlam t j)) +
      (∫ t in (0 : ℝ)..T, ∑ i : Fin 3, eulerCoeff I i * δlam t i * ωhat t (i + 1) *
        ∑ j : Fin 3, (pLam t j (i + 2) * dlam t j + pLam' t j (i + 2) * deriv dlam t j)) := by
  intro ωhat pLam pLam'
  obtain ⟨h1_int, h2_int, h3_int⟩ :=
    intervalIntegrable_eulerJacobian_parts ν hωBase hlam hdlam hδlam hK
  rw [eulerJacobian_def]
  have hsum_congr : ∀ t ∈ uIcc 0 T,
      (∑ i : Fin 3,
        ((-I i * deriv δlam t i + ν * I i * δlam t i) *
            eulerDtPVar I ν a (ωhat t) (lam t) (dlam t) (deriv dlam t) i +
          eulerCoeff I i * δlam t i * ωhat t (i + 2) *
            eulerDtPVar I ν a (ωhat t) (lam t) (dlam t) (deriv dlam t) (i + 1) +
          eulerCoeff I i * δlam t i * ωhat t (i + 1) *
            eulerDtPVar I ν a (ωhat t) (lam t) (dlam t) (deriv dlam t) (i + 2))) =
      (∑ i : Fin 3, (-I i * deriv δlam t i + ν * I i * δlam t i) *
        eulerDtPVar I ν a (ωhat t) (lam t) (dlam t) (deriv dlam t) i) +
      (∑ i : Fin 3, eulerCoeff I i * δlam t i * ωhat t (i + 2) *
        eulerDtPVar I ν a (ωhat t) (lam t) (dlam t) (deriv dlam t) (i + 1)) +
      (∑ i : Fin 3, eulerCoeff I i * δlam t i * ωhat t (i + 1) *
        eulerDtPVar I ν a (ωhat t) (lam t) (dlam t) (deriv dlam t) (i + 2)) := fun t _ ↦ by
    simp only [Finset.sum_add_distrib]
  rw [intervalIntegral.integral_congr hsum_congr,
    intervalIntegral.integral_add (h1_int.add h2_int) h3_int,
    intervalIntegral.integral_add h1_int h2_int]
  congr 1
  · congr 1
    · exact intervalIntegral.integral_congr fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [eulerDtPVar_apply_eq_sum_partial]
    · exact intervalIntegral.integral_congr fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [eulerDtPVar_apply_eq_sum_partial]
  · exact intervalIntegral.integral_congr fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [eulerDtPVar_apply_eq_sum_partial]

/-- Vanishing of `eulerJacobian` at zero perturbation `dlam = 0`. -/
theorem eulerJacobian_zero_dlam (I : Fin 3 → ℝ) (ν a T : ℝ) (ωBase lam δlam : ℝ → Fin 3 → ℝ) :
    eulerJacobian I ν a T ωBase lam 0 δlam = 0 := by
  rw [eulerJacobian_def, deriv_zero_fun]; simp

/-- Vanishing of `eulerJacobian` at zero test function `δlam = 0`. -/
theorem eulerJacobian_zero_δlam (I : Fin 3 → ℝ) (ν a T : ℝ) (ωBase lam dlam : ℝ → Fin 3 → ℝ) :
    eulerJacobian I ν a T ωBase lam dlam 0 = 0 := by
  rw [eulerJacobian_def, deriv_zero_fun]; simp

/-- Scalar homogeneity of `eulerJacobian` in the perturbation direction `dlam`. -/
theorem eulerJacobian_smul_dlam (I : Fin 3 → ℝ) (ν a T c : ℝ)
    (ωBase lam dlam δlam : ℝ → Fin 3 → ℝ) :
    eulerJacobian I ν a T ωBase lam (c • dlam) δlam =
      c * eulerJacobian I ν a T ωBase lam dlam δlam := by
  rw [eulerJacobian_def, eulerJacobian_def, ← smul_eq_mul, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only
  rw [deriv_const_smul_field c dlam, show (c • dlam) t = c • dlam t from rfl, eulerDtPVar_smul,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Scalar homogeneity of `eulerJacobian` in the test function `δlam`. -/
theorem eulerJacobian_smul_δlam (I : Fin 3 → ℝ) (ν a T c : ℝ)
    (ωBase lam dlam δlam : ℝ → Fin 3 → ℝ) :
    eulerJacobian I ν a T ωBase lam dlam (c • δlam) =
      c * eulerJacobian I ν a T ωBase lam dlam δlam := by
  rw [eulerJacobian_def, eulerJacobian_def, ← smul_eq_mul, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only
  rw [deriv_const_smul_field c δlam, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma intervalIntegrable_eulerJacobian_integrand {I : Fin 3 → ℝ} (ν : ℝ) {a T : ℝ}
    {ωBase lam dlam δlam : ℝ → Fin 3 → ℝ}
    (hωBase : Continuous ωBase) (hlam : ContDiff ℝ 1 lam)
    (hdlam : ContDiff ℝ 1 dlam) (hδlam : ContDiff ℝ 1 δlam)
    (hK : ∀ t ∈ uIcc 0 T, IsUnit (eulerDualMatrix I a (lam t)).det) :
    IntervalIntegrable (fun t ↦
      let ωhat := eulerDtP I ν a (ωBase t) (lam t) (deriv lam t)
      let dωhat := eulerDtPVar I ν a ωhat (lam t) (dlam t) (deriv dlam t)
      ∑ i : Fin 3,
        ((-I i * deriv δlam t i + ν * I i * δlam t i) * dωhat i +
          eulerCoeff I i * δlam t i * ωhat (i + 2) * dωhat (i + 1) +
          eulerCoeff I i * δlam t i * ωhat (i + 1) * dωhat (i + 2)))
      MeasureTheory.volume 0 T := by
  obtain ⟨h1, h2, h3⟩ := intervalIntegrable_eulerJacobian_parts ν hωBase hlam hdlam hδlam hK
  exact (intervalIntegrable_congr fun t _ ↦ by simp only [← Finset.sum_add_distrib]).mp
    ((h1.add h2).add h3)

/-- Additivity of `eulerJacobian` in the perturbation direction `dlam`. -/
theorem eulerJacobian_add_dlam {I : Fin 3 → ℝ} {ν a T : ℝ}
    {ωBase lam dlam₁ dlam₂ δlam : ℝ → Fin 3 → ℝ}
    (hωBase : Continuous ωBase) (hlam : ContDiff ℝ 1 lam)
    (hd₁ : ContDiff ℝ 1 dlam₁) (hd₂ : ContDiff ℝ 1 dlam₂) (hδlam : ContDiff ℝ 1 δlam)
    (hK : ∀ t ∈ Set.uIcc 0 T, IsUnit (eulerDualMatrix I a (lam t)).det) :
    eulerJacobian I ν a T ωBase lam (dlam₁ + dlam₂) δlam =
      eulerJacobian I ν a T ωBase lam dlam₁ δlam +
        eulerJacobian I ν a T ωBase lam dlam₂ δlam := by
  have h1 := intervalIntegrable_eulerJacobian_integrand ν hωBase hlam hd₁ hδlam hK
  have h2 := intervalIntegrable_eulerJacobian_integrand ν hωBase hlam hd₂ hδlam hK
  rw [eulerJacobian_def, eulerJacobian_def, eulerJacobian_def,
    ← intervalIntegral.integral_add h1 h2]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only
  rw [deriv_add (hd₁.differentiable one_ne_zero t) (hd₂.differentiable one_ne_zero t),
    show (dlam₁ + dlam₂) t = dlam₁ t + dlam₂ t from rfl, eulerDtPVar_add,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.add_apply]; ring

/-- Additivity of `eulerJacobian` in the test function `δlam`. -/
theorem eulerJacobian_add_δlam {I : Fin 3 → ℝ} {ν a T : ℝ}
    {ωBase lam dlam δlam₁ δlam₂ : ℝ → Fin 3 → ℝ}
    (hωBase : Continuous ωBase) (hlam : ContDiff ℝ 1 lam)
    (hdlam : ContDiff ℝ 1 dlam) (hδ₁ : ContDiff ℝ 1 δlam₁) (hδ₂ : ContDiff ℝ 1 δlam₂)
    (hK : ∀ t ∈ Set.uIcc 0 T, IsUnit (eulerDualMatrix I a (lam t)).det) :
    eulerJacobian I ν a T ωBase lam dlam (δlam₁ + δlam₂) =
      eulerJacobian I ν a T ωBase lam dlam δlam₁ +
        eulerJacobian I ν a T ωBase lam dlam δlam₂ := by
  have h1 := intervalIntegrable_eulerJacobian_integrand ν hωBase hlam hdlam hδ₁ hK
  have h2 := intervalIntegrable_eulerJacobian_integrand ν hωBase hlam hdlam hδ₂ hK
  rw [eulerJacobian_def, eulerJacobian_def, eulerJacobian_def,
    ← intervalIntegral.integral_add h1 h2]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only
  rw [deriv_add (hδ₁.differentiable one_ne_zero t) (hδ₂.differentiable one_ne_zero t),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.add_apply]; ring

private lemma hasDerivAt_eulerWeakResidual_integrand_of_hasDerivAt {I : Fin 3 → ℝ} {ν : ℝ}
    {δΔ δΔ' : Fin 3 → ℝ} {w : ℝ → Fin 3 → ℝ} {dw : Fin 3 → ℝ} {ε₀ : ℝ}
    (hw : HasDerivAt w dw ε₀) :
    HasDerivAt (fun x : ℝ ↦ ∑ i : Fin 3,
        (-I i * w x i * δΔ' i + δΔ i * eulerCoeff I i * (w x (i + 1) * w x (i + 2)) +
          ν * I i * δΔ i * w x i))
      (∑ i : Fin 3,
        ((-I i * δΔ' i + ν * I i * δΔ i) * dw i +
          eulerCoeff I i * δΔ i * w ε₀ (i + 2) * dw (i + 1) +
          eulerCoeff I i * δΔ i * w ε₀ (i + 1) * dw (i + 2))) ε₀ := by
  have hwc := hasDerivAt_pi.mp hw
  let termD : Fin 3 → ℝ := fun i ↦
    -I i * dw i * δΔ' i +
      δΔ i * eulerCoeff I i * (dw (i + 1) * w ε₀ (i + 2) + w ε₀ (i + 1) * dw (i + 2)) +
      ν * I i * δΔ i * dw i
  have hsum : HasDerivAt (fun x : ℝ ↦ ∑ i : Fin 3,
      (-I i * w x i * δΔ' i + δΔ i * eulerCoeff I i * (w x (i + 1) * w x (i + 2)) +
        ν * I i * δΔ i * w x i)) (∑ i : Fin 3, termD i) ε₀ :=
    HasDerivAt.fun_sum fun i _ ↦
      (((((hwc i).const_mul (-I i)).mul_const (δΔ' i)).congr_deriv (by ring)).fun_add
        (((hwc (i + 1)).mul (hwc (i + 2))).const_mul (δΔ i * eulerCoeff I i))).fun_add
        ((hwc i).const_mul (ν * I i * δΔ i))
  exact hsum.congr_deriv (Finset.sum_congr rfl fun i _ ↦ by dsimp only [termD]; ring)

/-- **Exact continuum Newton-Raphson linearization:** for continuous `ωBase` and $C^1$ curves
`lam, dlam, δlam : ℝ → Fin 3 → ℝ` satisfying $\det \mathbb{K}(I, a, \lambda(t)) \neq 0$ for all
$t \in \mathrm{uIcc}(0, T)$, the directional derivative at $\varepsilon = 0$ of the weak residual
along $\lambda + \varepsilon\,d\lambda$ equals `eulerJacobian I ν a T ωBase lam dlam δlam`. -/
theorem hasDerivAt_eulerWeakResidual_eq_eulerJacobian
    {I : Fin 3 → ℝ} {ν a T : ℝ} {ω₀ : Fin 3 → ℝ}
    {ωBase lam dlam δlam : ℝ → Fin 3 → ℝ}
    (hωBase : Continuous ωBase) (hlam : ContDiff ℝ 1 lam)
    (hdlam : ContDiff ℝ 1 dlam) (hδlam : ContDiff ℝ 1 δlam)
    (hK : ∀ t ∈ Set.uIcc 0 T, IsUnit (eulerDualMatrix I a (lam t)).det) :
    HasDerivAt
      (fun ε : ℝ ↦ eulerWeakResidual I ν T ω₀
        (fun t ↦ eulerDtP I ν a (ωBase t) (lam t + ε • dlam t)
          (deriv (fun r ↦ lam r + ε • dlam r) t)) δlam)
      (eulerJacobian I ν a T ωBase lam dlam δlam) 0 := by
  have hd_pert : ∀ (ε t : ℝ),
      deriv (fun r ↦ lam r + ε • dlam r) t = deriv lam t + ε • deriv dlam t := fun ε t ↦
    (hasDerivAt_pi.mpr fun i ↦
      (hasDerivAt_pi.mp ((hlam.differentiable one_ne_zero t).hasDerivAt) i).fun_add
        ((hasDerivAt_pi.mp ((hdlam.differentiable one_ne_zero t).hasDerivAt) i).const_mul
          ε)).deriv
  obtain ⟨r, hr_pos, hs_unit⟩ :=
    exists_radius_isUnit_eulerDualMatrix' hlam.continuous hdlam.continuous hK
  let s : Set ℝ := Icc (-r) r
  have hs_nhds : s ∈ nhds (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr hr_pos) hr_pos
  have h0s : (0 : ℝ) ∈ s := ⟨neg_nonpos.mpr hr_pos.le, hr_pos.le⟩
  obtain ⟨w, hw_def⟩ : ∃ w : ℝ → ℝ → Fin 3 → ℝ, ∀ ε t : ℝ,
      w ε t = eulerDtP I ν a (ωBase t) (lam t + ε • dlam t)
        (deriv lam t + ε • deriv dlam t) := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨dw, hdw_def⟩ : ∃ dw : ℝ → ℝ → Fin 3 → ℝ, ∀ ε t : ℝ,
      dw ε t = eulerDtPVar I ν a (w ε t) (lam t + ε • dlam t) (dlam t) (deriv dlam t) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hlam' := continuous_deriv_of_contDiff_one' hlam
  have hdlam' := continuous_deriv_of_contDiff_one' hdlam
  have hδlam' := continuous_deriv_of_contDiff_one' hδlam
  have hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (s ×ˢ uIcc 0 T) := by
    have heq : (fun p : ℝ × ℝ ↦ w p.1 p.2) = fun p : ℝ × ℝ ↦
        eulerDtP I ν a (ωBase p.2) (lam p.2 + p.1 • dlam p.2)
          (deriv lam p.2 + p.1 • deriv dlam p.2) := by ext ⟨ε, t⟩ i; rw [hw_def]
    rw [heq]
    exact continuousOn_eulerDtP_pert' I ν hωBase hlam.continuous hlam' hdlam.continuous hdlam'
      fun p hp ↦ hs_unit p.1 hp.1 p.2 hp.2
  have hdw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ dw p.1 p.2) (s ×ˢ uIcc 0 T) := by
    have heq : (fun p : ℝ × ℝ ↦ dw p.1 p.2) = fun p : ℝ × ℝ ↦
        eulerDtPVar I ν a (w p.1 p.2) (lam p.2 + p.1 • dlam p.2) (dlam p.2) (deriv dlam p.2) := by
      ext ⟨ε, t⟩ i; rw [hdw_def]
    rw [heq]
    exact continuousOn_eulerDtPVar_pert I ν hlam.continuous hdlam.continuous hdlam' hw_cont
      fun p hp ↦ hs_unit p.1 hp.1 p.2 hp.2
  let F : ℝ → ℝ → ℝ := fun ε t ↦ ∑ i : Fin 3,
    (-I i * w ε t i * deriv δlam t i +
      δlam t i * eulerCoeff I i * (w ε t (i + 1) * w ε t (i + 2)) +
      ν * I i * δlam t i * w ε t i)
  let F' : ℝ → ℝ → ℝ := fun ε t ↦ ∑ i : Fin 3,
    ((-I i * deriv δlam t i + ν * I i * δlam t i) * dw ε t i +
      eulerCoeff I i * δlam t i * w ε t (i + 2) * dw ε t (i + 1) +
      eulerCoeff I i * δlam t i * w ε t (i + 1) * dw ε t (i + 2))
  have hFF' := continuousOn_eulerWeakAndJac_integrands I ν
    (K_prod := s ×ˢ uIcc 0 T) hδlam.continuous hδlam' hw_cont hdw_cont
  have hF_cont_prod : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (s ×ˢ uIcc 0 T) := hFF'.1
  have hF'_cont_prod : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (s ×ˢ uIcc 0 T) := hFF'.2
  have hF_slice : ∀ ε ∈ s, ContinuousOn (F ε) (uIcc 0 T) := fun ε hε ↦
    ContinuousOn.comp (f := fun t : ℝ ↦ (ε, t)) hF_cont_prod
      (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hε, ht⟩
  have hF'_0_cont : ContinuousOn (F' 0) (uIcc 0 T) :=
    ContinuousOn.comp (f := fun t : ℝ ↦ ((0 : ℝ), t)) hF'_cont_prod
      (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨h0s, ht⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hF'_cont_prod
  have hF_meas : ∀ᶠ ε in nhds (0 : ℝ),
      MeasureTheory.AEStronglyMeasurable (F ε) (MeasureTheory.volume.restrict (Ι 0 T)) :=
    (Filter.eventually_of_mem hs_nhds hF_slice).mono fun _ hcont ↦
      hcont.intervalIntegrable.aestronglyMeasurable_restrict_uIoc
  have hF0_int : IntervalIntegrable (F 0) MeasureTheory.volume 0 T :=
    (hF_slice 0 h0s).intervalIntegrable
  have hF'0_meas : MeasureTheory.AEStronglyMeasurable (F' 0)
      (MeasureTheory.volume.restrict (Ι 0 T)) :=
    hF'_0_cont.intervalIntegrable.aestronglyMeasurable_restrict_uIoc
  have h_bound : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Ι 0 T → ∀ ε ∈ s, ‖F' ε t‖ ≤ M :=
    Filter.Eventually.of_forall fun t ht ε hε ↦ hM (ε, t) ⟨hε, uIoc_subset_uIcc ht⟩
  have h_diff : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Ι 0 T → ∀ ε ∈ s,
      HasDerivAt (fun x ↦ F x t) (F' ε t) ε :=
    Filter.Eventually.of_forall fun t ht ε hε ↦ by
      have hμ : HasDerivAt (fun x ↦ lam t + x • dlam t) (dlam t) ε :=
        hasDerivAt_pi.mpr fun j ↦
          ((hasDerivAt_const ε (lam t j)).add
            ((hasDerivAt_id ε).mul_const (dlam t j))).congr_deriv (by simp)
      have hμ' : HasDerivAt (fun x ↦ deriv lam t + x • deriv dlam t) (deriv dlam t) ε :=
        hasDerivAt_pi.mpr fun j ↦
          ((hasDerivAt_const ε (deriv lam t j)).add
            ((hasDerivAt_id ε).mul_const (deriv dlam t j))).congr_deriv (by simp)
      have hw_at : HasDerivAt (fun x ↦ w x t) (dw ε t) ε := by
        have hj := hasDerivAt_eulerDtP_joint (ν := ν) (a := a) (ωBase := ωBase t) hμ hμ'
          (hs_unit ε hε t (uIoc_subset_uIcc ht))
        exact (hj.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ hw_def x t)).congr_deriv
          (by rw [hdw_def ε t, hw_def ε t])
      exact hasDerivAt_eulerWeakResidual_integrand_of_hasDerivAt hw_at
  have hint_deriv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs_nhds hF_meas hF0_int hF'0_meas h_bound intervalIntegrable_const h_diff).2
  have hfun_eq : (fun ε : ℝ ↦ eulerWeakResidual I ν T ω₀
      (fun t ↦ eulerDtP I ν a (ωBase t) (lam t + ε • dlam t)
        (deriv (fun r ↦ lam r + ε • dlam r) t)) δlam) =
      fun ε : ℝ ↦ (∫ t in (0 : ℝ)..T, F ε t) - ∑ i : Fin 3, I i * ω₀ i * δlam 0 i := by
    ext ε; rw [eulerWeakResidual_def]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [F]; rw [hw_def, hd_pert]
  have hjac_eq : (∫ t in (0 : ℝ)..T, F' 0 t) = eulerJacobian I ν a T ωBase lam dlam δlam := by
    rw [eulerJacobian_def]; dsimp only
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [F']; rw [hdw_def, hw_def]; simp only [zero_smul, add_zero]
  rw [hfun_eq, ← hjac_eq]
  exact hint_deriv.sub_const (∑ i : Fin 3, I i * ω₀ i * δlam 0 i)

end ContinuumNewtonRaphson


end Papers.arxiv_2304_09418
