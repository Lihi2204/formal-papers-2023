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

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Analysis.Complex.PowerSeries.Polydisc

/-!
# Holomorphic Matrix Deformations, Versality, and Orbit Codimension

Holomorphic deformations of complex square matrices under similarity, equivalence and pullback of
deformations, versal and miniversal deformations, similarity orbits, tangent and commutant
subspaces, the Neumann-type conjugation expansion, and Arnold's analytic transversality and
codimension theorems via the holomorphic inverse function theorem.

## Main declarations

* `Papers.arxiv_2312_14910.exists_hasSum_monomial_iff_analyticAt`: convergent monomial series
  characterization of `AnalyticAt ℂ φ 0` for `φ : (Fin l → ℂ) → ℂ`.
* `Deformation`, `Deformation.const`, `Deformation.linear`, `Deformation.ofAnalyticAt`,
  `Deformation.analyticAt_zero`: holomorphic matrix deformations
  `𝒜 : (Fin k → ℂ) → Matrix (Fin n) (Fin n) ℂ` on an open neighborhood of `0`.
* `Deformation.Equivalent`, `Deformation.equivalent_equivalence`, `Deformation.pullback`,
  `Deformation.IsVersal`, `Deformation.isVersal_iff_analyticAt`, `Deformation.IsMiniversal`:
  similarity equivalence, analytic pullback, and versal and miniversal deformations.
* `similarityOrbit`, `similarityOrbit_eq_orbit_conjAct`, `adCommutator`, `orbitTangentSpace`,
  `commutantSubmodule`, `conj_one_sub_smul_eq`: similarity orbits, commutator tangent and
  centralizer spaces, and the Neumann conjugation expansion.
* `Deformation.IsVersal.orbitTangentSpace_sup_range_fderiv_eq_top`,
  `Deformation.exists_analytic_similarity_reduction_of_sup_eq_top`,
  `Deformation.isVersal_of_orbitTangentSpace_sup_range_fderiv_eq_top`,
  `Deformation.isVersal_iff_orbitTangentSpace_sup_range_fderiv_eq_top`,
  `isVersal_linear_iff`: analytic transversality criterion and analytic similarity reduction
  `(S E)⁻¹ * (A + E) * S E = 𝒜 (ψ E)`.
* `sub_finrank_orbitTangentSpace_eq_finrank_commutantSubmodule`, `Deformation.isMiniversal_iff`,
  `isMiniversal_linear_iff`, `exists_linear_isMiniversal`, `jordanTwoZero_isMiniversal`: orbit
  codimension, commutant dimension, miniversal existence and characterization, and `2 × 2` Jordan
  verification.

## Source correspondence

In `MinDef_Andrii.tex` (`arXiv:2312.14910v1`):

* Section 2, Definitions 2.1–2.3 and
  Example 2.6: `Deformation`, `Deformation.Equivalent`,
  `exists_hasSum_monomial_iff_analyticAt`, `Deformation.pullback`, `Deformation.IsVersal`,
  `Deformation.isVersal_iff_analyticAt`, `Deformation.IsMiniversal`, `jordanTwoZero_isMiniversal`.
* Section 3, lines 821–867 and Lemma 3.1:
  `similarityOrbit`, `similarityOrbit_eq_orbit_conjAct`, `adCommutator`, `orbitTangentSpace`,
  `commutantSubmodule`, `conj_one_sub_smul_eq`,
  `Deformation.isVersal_iff_orbitTangentSpace_sup_range_fderiv_eq_top`,
  `Deformation.exists_analytic_similarity_reduction_of_sup_eq_top`, `isVersal_linear_iff`,
  `Deformation.isMiniversal_iff`, `sub_finrank_orbitTangentSpace_eq_finrank_commutantSubmodule`,
  `isMiniversal_linear_iff`, `exists_linear_isMiniversal`.

## Formalization Notes
None.
-/

public section
noncomputable section
open Filter Matrix Metric Set Topology
open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_2312_14910
/-! ### Multivariate Monomial Power Series and Analyticity Helpers -/

/-- A complex-valued map `φ : (Fin l → ℂ) → ℂ` is represented near `0` by an unconditionally
convergent multivariate monomial power series `∑_α c α * ∏ j, ε j ^ α j` if and only if `φ` is
complex-analytic at `0`. -/
theorem exists_hasSum_monomial_iff_analyticAt {l : ℕ} {φ : (Fin l → ℂ) → ℂ} :
    (∃ c : (Fin l → ℕ) → ℂ, ∀ᶠ ε in 𝓝 (0 : Fin l → ℂ),
      HasSum (fun α : Fin l → ℕ ↦ c α * ∏ j : Fin l, ε j ^ α j) (φ ε)) ↔ AnalyticAt ℂ φ 0 := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hc
    have hr : 0 < δ / 2 := half_pos hδ
    let w : Fin l → ℂ := fun _ ↦ ((δ / 2 : ℝ) : ℂ)
    have hw_norm (j : Fin l) : ‖w j‖ = δ / 2 := by simp [w, abs_of_pos hδ]
    have hw_mem : w ∈ ball (0 : Fin l → ℂ) δ := mem_ball.mpr ((dist_pi_lt_iff hδ).mpr fun j ↦ by
      rw [Pi.zero_apply, dist_zero_right, hw_norm j]; exact half_lt_self hδ)
    have hsum_w : HasSum (fun α : Fin l → ℕ ↦ (∏ j : Fin l, w j ^ α j) • c α) (φ w) := by
      simpa only [smul_eq_mul, mul_comm] using hball w hw_mem
    obtain ⟨M, hM⟩ := (tendsto_zero_iff_norm_tendsto_zero.mp
      hsum_w.summable.tendsto_cofinite_zero).bddAbove_range_of_cofinite
    have han := Complex.analyticOnNhd_monomial_tsum_of_norm_smul_le (fun α ↦ hM ⟨α, rfl⟩)
    have h0_mem : (0 : Fin l → ℂ) ∈ univ.pi fun j : Fin l ↦ ball (0 : ℂ) ‖w j‖ := fun j _ ↦ by
      rw [Pi.zero_apply, mem_ball_zero_iff, norm_zero, hw_norm j]; exact hr
    refine (han 0 h0_mem).congr ?_
    filter_upwards [hc] with ε hε
    exact (by simpa only [smul_eq_mul, mul_comm] using hε :
      HasSum (fun α : Fin l → ℕ ↦ (∏ j : Fin l, ε j ^ α j) • c α) (φ ε)).tsum_eq
  · intro hφ
    let U : Set (Fin l → ℂ) := interior {z | AnalyticAt ℂ φ z}
    have h0U : (0 : Fin l → ℂ) ∈ U := mem_interior_iff_mem_nhds.mpr hφ.eventually_analyticAt
    have hdiff : DifferentiableOn ℂ φ U := fun _ hz ↦
      (interior_subset hz).differentiableAt.differentiableWithinAt
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0U
    let R : Fin l → ℝ := fun _ ↦ δ / 2
    have hR (j : Fin l) : 0 < R j := half_pos hδ
    have hsub : (univ.pi fun j : Fin l ↦ closedBall (0 : ℂ) (R j)) ⊆ U := fun z hz ↦
      hball (mem_ball.mpr ((dist_pi_lt_iff hδ).mpr fun j ↦ by
        have hzj : ‖z j‖ ≤ δ / 2 := by
          simpa only [mem_closedBall, dist_zero_right, R] using hz j trivial
        simpa only [Pi.zero_apply, dist_zero_right] using hzj.trans_lt (half_lt_self hδ)))
    refine ⟨Complex.holomorphicTaylorCoeff φ 0, ?_⟩
    have hnhds : (univ.pi fun j : Fin l ↦ ball (0 : ℂ) (R j)) ∈ 𝓝 (0 : Fin l → ℂ) :=
      (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball).mem_nhds fun j _ ↦ mem_ball_self (hR j)
    filter_upwards [hnhds] with ε hε
    simpa only [Pi.zero_apply, sub_zero, smul_eq_mul, mul_comm] using
      Complex.hasSum_holomorphicTaylorCoeff (c := 0) isOpen_interior hdiff hR hsub hε

private lemma analyticAt_pi_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {k : ℕ} {φ : E → (Fin k → ℂ)} {x₀ : E} :
    AnalyticAt ℂ φ x₀ ↔ ∀ i : Fin k, AnalyticAt ℂ (fun x ↦ φ x i) x₀ := by
  refine ⟨fun hφ i ↦ ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i).analyticAt
    (φ x₀)).comp hφ, fun hcoord ↦ ?_⟩
  rw [show φ = fun x ↦ ∑ i : Fin k, φ x i • Pi.single i (1 : ℂ) by
    ext x j; simp [Finset.sum_apply, Pi.single_apply]]
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ (hcoord i).smul analyticAt_const

private def entryCLM {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] private lemma entryCLM_apply {n : ℕ} (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℂ) :
    entryCLM i j M = M i j := rfl
private lemma matrix_eq_sum_single_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℂ) := by
  ext a b; simp [Matrix.single, Matrix.sum_apply, ite_and]

private lemma differentiable_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (t : Finset ι) {g : ι → E → ℂ} (hg : ∀ i ∈ t, Differentiable ℂ (g i)) :
    Differentiable ℂ (fun x ↦ ∏ i ∈ t, g i x) := by
  classical
  induction t using Finset.induction with
  | empty => simpa only [Finset.prod_empty] using differentiable_const (1 : ℂ)
  | insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).mul (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma differentiable_matrix_det {n : ℕ} :
    Differentiable ℂ (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) := by
  rw [show (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) = fun M ↦
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ i) i by
    ext M; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
  exact Differentiable.fun_sum fun σ _ ↦ (differentiable_const _).mul
    (differentiable_finset_prod Finset.univ fun i _ ↦ (entryCLM (σ i) i).differentiable)

private lemma differentiable_matrix_adjugate {n : ℕ} :
    Differentiable ℂ (Matrix.adjugate : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) := by
  rw [show (Matrix.adjugate : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) =
      fun M ↦ ∑ i : Fin n, ∑ j : Fin n, M.adjugate i j • Matrix.single i j (1 : ℂ) from
    funext fun M ↦ matrix_eq_sum_single_apply M.adjugate]
  refine Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun j _ ↦ ?_
  let upd : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ := fun M ↦
    ∑ a : Fin n, ∑ b : Fin n, (M.updateRow j (Pi.single i 1) a b) • Matrix.single a b (1 : ℂ)
  have hupd_eq (M : Matrix (Fin n) (Fin n) ℂ) : upd M = M.updateRow j (Pi.single i 1) :=
    (matrix_eq_sum_single_apply _).symm
  have hupd_diff : Differentiable ℂ upd :=
    Differentiable.fun_sum fun a _ ↦ Differentiable.fun_sum fun b _ ↦ by
      by_cases ha : a = j
      · subst ha; simp only [Matrix.updateRow_self]
        exact (differentiable_const _).smul_const (Matrix.single a b (1 : ℂ))
      · simp only [Matrix.updateRow_ne ha]
        exact (entryCLM a b).differentiable.smul_const (Matrix.single a b (1 : ℂ))
  have hij : (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.adjugate i j • Matrix.single i j (1 : ℂ)) =
      fun M ↦ (upd M).det • Matrix.single i j (1 : ℂ) := by
    ext M a b; rw [hupd_eq, Matrix.adjugate_apply]
  rw [hij]; exact (differentiable_matrix_det.comp hupd_diff).smul_const _

private lemma analyticAt_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {f : E → Matrix (Fin n) (Fin n) ℂ} {x₀ : E}
    (hf : AnalyticAt ℂ f x₀) (hu : IsUnit (f x₀)) : AnalyticAt ℂ (fun x ↦ (f x)⁻¹) x₀ := by
  have hdet_ne : (f x₀).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hdet_an := (differentiable_matrix_det.differentiableOn.analyticAt_of_finiteDimensional
    Filter.univ_mem).comp hf
  have hadj_an := (differentiable_matrix_adjugate.differentiableOn.analyticAt_of_finiteDimensional
    Filter.univ_mem).comp hf
  rw [show (fun x ↦ (f x)⁻¹) = fun x ↦ ((f x).det)⁻¹ • (f x).adjugate by
    ext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact (hdet_an.inv hdet_ne).smul hadj_an

private lemma analyticAt_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {f g : E → Matrix (Fin n) (Fin n) ℂ} {x₀ : E}
    (hf : AnalyticAt ℂ f x₀) (hg : AnalyticAt ℂ g x₀) : AnalyticAt ℂ (fun x ↦ f x * g x) x₀ := by
  have hf' (i j : Fin n) := ((entryCLM i j).analyticAt (f x₀)).comp hf
  have hg' (i j : Fin n) := ((entryCLM i j).analyticAt (g x₀)).comp hg
  rw [show (fun x ↦ f x * g x) = fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
      (∑ l : Fin n, f x i l * g x l j) • Matrix.single i j (1 : ℂ) from
    funext fun x ↦ by simpa only [Matrix.mul_apply] using matrix_eq_sum_single_apply (f x * g x)]
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
    Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
      (Finset.analyticAt_fun_sum Finset.univ fun l _ ↦ (hf' i l).mul (hg' l j)).smul
        analyticAt_const
private lemma isUnit_inv_and_inv_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : IsUnit M) :
    IsUnit M⁻¹ ∧ (M⁻¹)⁻¹ = M ∧ M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp h
  have hmul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hinv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ hdet
  have hu_inv : IsUnit M⁻¹ := IsUnit.of_mul_eq_one M hinv_mul
  refine ⟨hu_inv, ?_, hmul_inv, hinv_mul⟩
  rw [← Matrix.mul_one (M⁻¹)⁻¹, ← hinv_mul, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_inv), Matrix.one_mul]

/-! ### Holomorphic Matrix Deformations -/

/-- A holomorphic `k`-parameter deformation of `A : Matrix (Fin n) (Fin n) ℂ`: a complex
differentiable map `toFun : (Fin k → ℂ) → Matrix (Fin n) (Fin n) ℂ` on an open neighborhood
`domain` of `0` satisfying `toFun 0 = A`. -/
@[ext]
structure Deformation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) where
  /-- Open parameter neighborhood of the origin in `Fin k → ℂ`. -/
  domain : Set (Fin k → ℂ)
  /-- Openness of `domain`. -/
  isOpen_domain : IsOpen domain
  /-- Membership of `0` in `domain`. -/
  zero_mem_domain : (0 : Fin k → ℂ) ∈ domain
  /-- Underlying matrix-valued parameter map. -/
  toFun : (Fin k → ℂ) → Matrix (Fin n) (Fin n) ℂ
  /-- Complex differentiability of `toFun` on `domain`. -/
  differentiableOn_toFun : DifferentiableOn ℂ toFun domain
  /-- Basepoint condition `toFun 0 = A`. -/
  map_zero : toFun 0 = A

namespace Deformation
section Basic

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {k : ℕ}

/-- Underlying parameter function of a `Deformation`, used for `CoeFun`. -/
@[coe] def coeFn (𝒜 : Deformation A k) : (Fin k → ℂ) → Matrix (Fin n) (Fin n) ℂ := 𝒜.toFun

/-- Coercion of a matrix deformation to `(Fin k → ℂ) → Matrix (Fin n) (Fin n) ℂ`. -/
instance instCoeFun :
    CoeFun (Deformation A k) (fun _ ↦ (Fin k → ℂ) → Matrix (Fin n) (Fin n) ℂ) := ⟨coeFn⟩
@[simp, grind =] theorem toFun_eq_coe (𝒜 : Deformation A k) : 𝒜.toFun = 𝒜 := by rw [coeFn]

/-- Evaluating any deformation `𝒜` at `0` yields `A`. -/
@[simp, grind =] theorem apply_zero (𝒜 : Deformation A k) : 𝒜 0 = A := by
  rw [coeFn]; exact 𝒜.map_zero
@[simp, grind =] theorem coe_mk (U : Set (Fin k → ℂ)) (hU : IsOpen U) (h0 : (0 : Fin k → ℂ) ∈ U)
    (f : (Fin k → ℂ) → Matrix (Fin n) (Fin n) ℂ) (hf : DifferentiableOn ℂ f U) (hf0 : f 0 = A)
    (ε : Fin k → ℂ) : (⟨U, hU, h0, f, hf, hf0⟩ : Deformation A k) ε = f ε := by rw [coeFn]
/-- The domain of a deformation belongs to `𝓝 0`. -/
theorem domain_mem_nhds (𝒜 : Deformation A k) : 𝒜.domain ∈ 𝓝 (0 : Fin k → ℂ) :=
  𝒜.isOpen_domain.mem_nhds 𝒜.zero_mem_domain
/-- Every deformation is complex-analytic at the origin `0`. -/
theorem analyticAt_zero (𝒜 : Deformation A k) : AnalyticAt ℂ 𝒜 0 := by
  rw [← toFun_eq_coe]
  exact 𝒜.differentiableOn_toFun.analyticAt_of_finiteDimensional 𝒜.domain_mem_nhds
/-- Every deformation is complex-differentiable at `0`. -/
theorem differentiableAt_zero (𝒜 : Deformation A k) : DifferentiableAt ℂ 𝒜 0 := by
  rw [← toFun_eq_coe]; exact 𝒜.differentiableOn_toFun.differentiableAt 𝒜.domain_mem_nhds
/-- Every deformation is continuous at `0`. -/
theorem continuousAt_zero (𝒜 : Deformation A k) : ContinuousAt 𝒜 0 :=
  𝒜.differentiableAt_zero.continuousAt

/-- Constant `k`-parameter deformation `ε ↦ A` defined on `Set.univ`. -/
def const (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : Deformation A k :=
  ⟨Set.univ, isOpen_univ, trivial, fun _ ↦ A, differentiableOn_const A, rfl⟩
@[simp, grind =] theorem const_domain (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    (const A k).domain = Set.univ := by rw [const]
@[simp, grind =] theorem const_apply (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (ε : Fin k → ℂ) :
    const A k ε = A := by rw [coeFn, const]

/-- Affine-linear `k`-parameter deformation `δ ↦ A + Δ δ` defined on `Set.univ`. -/
def linear (A : Matrix (Fin n) (Fin n) ℂ)
    (Δ : (Fin k → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) : Deformation A k :=
  ⟨Set.univ, isOpen_univ, trivial, fun δ ↦ A + Δ δ,
    ((differentiable_const A).add Δ.toContinuousLinearMap.differentiable).differentiableOn, by simp⟩
@[simp, grind =] theorem linear_domain (A : Matrix (Fin n) (Fin n) ℂ)
    (Δ : (Fin k → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) : (linear A Δ).domain = Set.univ := by
  rw [linear]
@[simp, grind =] theorem linear_apply (A : Matrix (Fin n) (Fin n) ℂ)
    (Δ : (Fin k → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) (δ : Fin k → ℂ) :
    linear A Δ δ = A + Δ δ := by rw [coeFn, linear]
/-- The Fréchet derivative of `Deformation.linear A Δ` at `0` is `Δ.toContinuousLinearMap`. -/
@[simp] theorem fderiv_linear_zero (A : Matrix (Fin n) (Fin n) ℂ)
    (Δ : (Fin k → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    fderiv ℂ (linear A Δ) 0 = Δ.toContinuousLinearMap := by
  rw [show (linear A Δ : (Fin k → ℂ) → Matrix (Fin n) (Fin n) ℂ) =
    fun δ ↦ A + Δ.toContinuousLinearMap δ by ext δ; simp]
  have hfd := ((hasFDerivAt_const A (0 : Fin k → ℂ)).fun_add
    (Δ.toContinuousLinearMap.hasFDerivAt (x := 0))).fderiv
  exact ContinuousLinearMap.ext fun δ ↦ (DFunLike.congr_fun hfd δ).trans (zero_add (Δ δ))

/-- Construct a `Deformation A k` from any map `f` complex-analytic at `0` with `f 0 = A`. -/
def ofAnalyticAt {f : (Fin k → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = A) : Deformation A k :=
  ⟨interior {z | AnalyticAt ℂ f z}, isOpen_interior,
    mem_interior_iff_mem_nhds.mpr hf.eventually_analyticAt, f,
    fun _ hz ↦ (interior_subset hz).differentiableAt.differentiableWithinAt, hf0⟩
@[simp, grind =] theorem ofAnalyticAt_apply {f : (Fin k → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = A) (ε : Fin k → ℂ) :
    ofAnalyticAt hf hf0 ε = f ε := by rw [coeFn, ofAnalyticAt]

private def invDeform (ℐ : Deformation (1 : Matrix (Fin n) (Fin n) ℂ) k) :
    Deformation (1 : Matrix (Fin n) (Fin n) ℂ) k where
  domain := {ε ∈ ℐ.domain | (ℐ ε).det ≠ 0}
  isOpen_domain := isOpen_iff_mem_nhds.mpr fun ε ⟨hε_dom, hε_det⟩ ↦ by
    have hnhds : ℐ.domain ∈ 𝓝 ε := ℐ.isOpen_domain.mem_nhds hε_dom
    have hcont : ContinuousAt (fun x ↦ (ℐ x).det) ε := by
      rw [← toFun_eq_coe]
      exact continuous_id.matrix_det.continuousAt.comp
        (ℐ.differentiableOn_toFun.continuousOn.continuousAt hnhds)
    filter_upwards [hnhds, hcont.eventually_ne hε_det] with x hx_dom hx_det using ⟨hx_dom, hx_det⟩
  zero_mem_domain := ⟨ℐ.zero_mem_domain, by simp⟩
  toFun := fun ε ↦ (ℐ ε)⁻¹
  differentiableOn_toFun := by
    have hℐ : DifferentiableOn ℂ ℐ {ε ∈ ℐ.domain | (ℐ ε).det ≠ 0} := by
      rw [← toFun_eq_coe]; exact ℐ.differentiableOn_toFun.mono fun _ h ↦ h.1
    rw [show (fun ε ↦ (ℐ ε)⁻¹) = fun ε ↦ ((ℐ ε).det)⁻¹ • (ℐ ε).adjugate by
      ext ε; rw [Matrix.inv_def, Ring.inverse_eq_inv']]
    exact ((differentiable_matrix_det.comp_differentiableOn hℐ).inv fun _ h ↦ h.2).smul
      (differentiable_matrix_adjugate.comp_differentiableOn hℐ)
  map_zero := by simp

private def mulDeform (ℐ₁ ℐ₂ : Deformation (1 : Matrix (Fin n) (Fin n) ℂ) k) :
    Deformation (1 : Matrix (Fin n) (Fin n) ℂ) k where
  domain := ℐ₁.domain ∩ ℐ₂.domain
  isOpen_domain := ℐ₁.isOpen_domain.inter ℐ₂.isOpen_domain
  zero_mem_domain := ⟨ℐ₁.zero_mem_domain, ℐ₂.zero_mem_domain⟩
  toFun := fun ε ↦ ℐ₁ ε * ℐ₂ ε
  differentiableOn_toFun := by
    simp only [← toFun_eq_coe]
    exact (ℐ₁.differentiableOn_toFun.mono Set.inter_subset_left).mul
      (ℐ₂.differentiableOn_toFun.mono Set.inter_subset_right)
  map_zero := by simp

end Basic

/-! ### Equivalence and Pullback of Deformations -/

section EquivalenceAndPullback

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {k : ℕ}

/-- Two `k`-parameter deformations `𝒜` and `ℬ` of `A` are equivalent if there exists a deformation
`ℐ` of `1` such that `IsUnit (ℐ ε)` and `ℬ ε = (ℐ ε)⁻¹ * 𝒜 ε * ℐ ε` near `0`. -/
def Equivalent (𝒜 ℬ : Deformation A k) : Prop :=
  ∃ ℐ : Deformation (1 : Matrix (Fin n) (Fin n) ℂ) k,
    ∀ᶠ ε in 𝓝 (0 : Fin k → ℂ), IsUnit (ℐ ε) ∧ ℬ ε = (ℐ ε)⁻¹ * 𝒜 ε * ℐ ε
/-- Definitional unfolding of `Deformation.Equivalent`. -/
theorem equivalent_def (𝒜 ℬ : Deformation A k) :
    𝒜.Equivalent ℬ ↔ ∃ ℐ : Deformation (1 : Matrix (Fin n) (Fin n) ℂ) k,
      ∀ᶠ ε in 𝓝 (0 : Fin k → ℂ), IsUnit (ℐ ε) ∧ ℬ ε = (ℐ ε)⁻¹ * 𝒜 ε * ℐ ε := by rw [Equivalent]
/-- Reflexivity of `Deformation.Equivalent`. -/
theorem Equivalent.refl (𝒜 : Deformation A k) : 𝒜.Equivalent 𝒜 :=
  ⟨const 1 k, Eventually.of_forall fun _ ↦ ⟨isUnit_one, by simp⟩⟩
/-- Deformations whose underlying functions agree near `0` are equivalent via `const 1 k`. -/
theorem Equivalent.of_eventuallyEq {𝒜 ℬ : Deformation A k} (h : (𝒜 : _ → _) =ᶠ[𝓝 0] ℬ) :
    𝒜.Equivalent ℬ :=
  ⟨const 1 k, by filter_upwards [h] with _ hε using ⟨isUnit_one, by simpa using hε.symm⟩⟩
/-- Symmetry of `Deformation.Equivalent`. -/
theorem Equivalent.symm {𝒜 ℬ : Deformation A k} (h : 𝒜.Equivalent ℬ) : ℬ.Equivalent 𝒜 := by
  obtain ⟨ℐ, hℐ⟩ := h; refine ⟨invDeform ℐ, ?_⟩
  filter_upwards [hℐ] with ε ⟨hu, hℬ⟩
  obtain ⟨hu_inv, hinv_inv, hmul_inv, _⟩ := isUnit_inv_and_inv_inv hu
  refine ⟨hu_inv, ?_⟩; rw [coeFn, invDeform, coe_mk, hinv_inv, hℬ]
  calc
    𝒜 ε = (ℐ ε * (ℐ ε)⁻¹) * 𝒜 ε * (ℐ ε * (ℐ ε)⁻¹) := by rw [hmul_inv, one_mul, mul_one]
    _ = ℐ ε * ((ℐ ε)⁻¹ * 𝒜 ε * ℐ ε) * (ℐ ε)⁻¹ := by simp [Matrix.mul_assoc]
/-- Transitivity of `Deformation.Equivalent`. -/
theorem Equivalent.trans {𝒜 ℬ 𝒞 : Deformation A k}
    (h₁ : 𝒜.Equivalent ℬ) (h₂ : ℬ.Equivalent 𝒞) : 𝒜.Equivalent 𝒞 := by
  obtain ⟨ℐ₁, hℐ₁⟩ := h₁; obtain ⟨ℐ₂, hℐ₂⟩ := h₂; refine ⟨mulDeform ℐ₁ ℐ₂, ?_⟩
  filter_upwards [hℐ₁, hℐ₂] with ε ⟨hu₁, hℬ⟩ ⟨hu₂, h𝒞⟩
  rw [coeFn, mulDeform]
  exact ⟨hu₁.mul hu₂, by simp only [Matrix.mul_inv_rev, h𝒞, hℬ, Matrix.mul_assoc]⟩
/-- `Deformation.Equivalent` is an equivalence relation on `Deformation A k`. -/
theorem equivalent_equivalence (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    Equivalence (@Equivalent n A k) := ⟨Equivalent.refl, Equivalent.symm, Equivalent.trans⟩

/-- Pullback `ε ↦ 𝒜 (φ ε)` of `𝒜` along an analytic parameter map `φ` with `φ 0 = 0`. -/
def pullback (𝒜 : Deformation A k) {l : ℕ} (φ : (Fin l → ℂ) → (Fin k → ℂ))
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0) : Deformation A l where
  domain := interior ({ε | AnalyticAt ℂ φ ε} ∩ φ ⁻¹' 𝒜.domain)
  isOpen_domain := isOpen_interior
  zero_mem_domain := mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hφ.eventually_analyticAt
    (hφ.continuousAt.preimage_mem_nhds (hφ0.symm ▸ 𝒜.domain_mem_nhds)))
  toFun := fun ε ↦ 𝒜 (φ ε)
  differentiableOn_toFun := by
    rw [← toFun_eq_coe]
    exact 𝒜.differentiableOn_toFun.comp
      (fun ε hε ↦
        ((interior_subset hε : AnalyticAt ℂ φ ε ∧ _).1).differentiableAt.differentiableWithinAt)
      (fun ε hε ↦ (interior_subset hε : AnalyticAt ℂ φ ε ∧ _).2)
  map_zero := by simp [hφ0]
@[simp, grind =] theorem pullback_domain (𝒜 : Deformation A k) {l : ℕ}
    (φ : (Fin l → ℂ) → (Fin k → ℂ)) (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0) :
    (𝒜.pullback φ hφ hφ0).domain = interior ({ε | AnalyticAt ℂ φ ε} ∩ φ ⁻¹' 𝒜.domain) := by
  rw [pullback]
@[simp, grind =] theorem pullback_apply (𝒜 : Deformation A k) {l : ℕ}
    (φ : (Fin l → ℂ) → (Fin k → ℂ)) (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0) (ε : Fin l → ℂ) :
    𝒜.pullback φ hφ hφ0 ε = 𝒜 (φ ε) := by rw [coeFn, pullback]

end EquivalenceAndPullback

/-! ### Versal and Miniversal Deformations -/

section Versality

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {k : ℕ}

/-- A `k`-parameter deformation `𝒜` of `A` is *versal* if every `l`-parameter deformation `ℬ` of `A`
is equivalent to an induced deformation `ε ↦ 𝒜 (φ ε)` on an open neighborhood `U` of `0` with
`φ '' U ⊆ 𝒜.domain`, where each coordinate `φ · i` is represented near `0` by a convergent
multivariate monomial power series vanishing at `0`. -/
def IsVersal (𝒜 : Deformation A k) : Prop :=
  ∀ (l : ℕ) (ℬ : Deformation A l),
    ∃ (φ : (Fin l → ℂ) → (Fin k → ℂ)) (c : Fin k → (Fin l → ℕ) → ℂ) (U : Set (Fin l → ℂ))
      (hU_open : IsOpen U) (h0U : (0 : Fin l → ℂ) ∈ U)
      (hdiff : DifferentiableOn ℂ (fun ε ↦ 𝒜 (φ ε)) U) (hφ0 : ∀ i : Fin k, φ 0 i = 0),
      φ '' U ⊆ 𝒜.domain ∧
      (∀ᶠ ε in 𝓝 (0 : Fin l → ℂ),
        ∀ i : Fin k, HasSum (fun α : Fin l → ℕ ↦ c i α * ∏ j : Fin l, ε j ^ α j) (φ ε i)) ∧
      ℬ.Equivalent ⟨U, hU_open, h0U, fun ε ↦ 𝒜 (φ ε), hdiff, by
        have h0 : φ 0 = (0 : Fin k → ℂ) := funext hφ0; rw [h0, apply_zero]⟩

/-- Definitional unfolding of `Deformation.IsVersal`. -/
theorem isVersal_def (𝒜 : Deformation A k) :
    𝒜.IsVersal ↔ ∀ (l : ℕ) (ℬ : Deformation A l),
      ∃ (φ : (Fin l → ℂ) → (Fin k → ℂ)) (c : Fin k → (Fin l → ℕ) → ℂ) (U : Set (Fin l → ℂ))
        (hU_open : IsOpen U) (h0U : (0 : Fin l → ℂ) ∈ U)
        (hdiff : DifferentiableOn ℂ (fun ε ↦ 𝒜 (φ ε)) U) (hφ0 : ∀ i : Fin k, φ 0 i = 0),
        φ '' U ⊆ 𝒜.domain ∧
        (∀ᶠ ε in 𝓝 (0 : Fin l → ℂ),
          ∀ i : Fin k, HasSum (fun α : Fin l → ℕ ↦ c i α * ∏ j : Fin l, ε j ^ α j) (φ ε i)) ∧
        ℬ.Equivalent ⟨U, hU_open, h0U, fun ε ↦ 𝒜 (φ ε), hdiff, by
          have h0 : φ 0 = (0 : Fin k → ℂ) := funext hφ0; rw [h0, apply_zero]⟩ := by rw [IsVersal]

/-- Analytic pullback characterization of versality: `𝒜` is versal iff every deformation `ℬ` of `A`
is equivalent to `𝒜.pullback φ hφ hφ0` for some map `φ` analytic at `0` with `φ 0 = 0`. -/
@[simp] theorem isVersal_iff_analyticAt (𝒜 : Deformation A k) :
    𝒜.IsVersal ↔ ∀ (l : ℕ) (ℬ : Deformation A l),
      ∃ (φ : (Fin l → ℂ) → (Fin k → ℂ)) (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0),
        ℬ.Equivalent (𝒜.pullback φ hφ hφ0) := by
  rw [isVersal_def]; constructor
  · intro hV l ℬ
    obtain ⟨φ, c, U, hU_open, h0U, hdiff, hφ0, _, hsum, heq⟩ := hV l ℬ
    have hφ_an : AnalyticAt ℂ φ 0 := analyticAt_pi_iff.mpr fun i ↦
      exists_hasSum_monomial_iff_analyticAt.mp ⟨c i, by filter_upwards [hsum] with ε hε using hε i⟩
    exact ⟨φ, hφ_an, funext hφ0,
      heq.trans (Equivalent.of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp))⟩
  · intro hV l ℬ
    obtain ⟨φ, hφ, hφ0, heq⟩ := hV l ℬ
    choose c hc using fun i : Fin k ↦
      exists_hasSum_monomial_iff_analyticAt.mpr (analyticAt_pi_iff.mp hφ i)
    let P := 𝒜.pullback φ hφ hφ0
    have hdiff_P : DifferentiableOn ℂ (fun ε ↦ 𝒜 (φ ε)) P.domain := by
      rw [show (fun ε ↦ 𝒜 (φ ε)) = P.toFun from funext fun _ ↦ by simp [P]]
      exact P.differentiableOn_toFun
    have hmaps : φ '' P.domain ⊆ 𝒜.domain := by
      dsimp only [P]; rw [pullback_domain]; rintro _ ⟨ε, hε, rfl⟩; exact (interior_subset hε).2
    exact ⟨φ, c, P.domain, P.isOpen_domain, P.zero_mem_domain, hdiff_P,
      fun i ↦ congr_fun hφ0 i, hmaps, Filter.eventually_all.mpr hc,
      heq.trans (Equivalent.of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [P]))⟩

/-- A `k`-parameter deformation `𝒜` of `A` is *miniversal* if it is versal and has minimal
parameter count `k` among all versal deformations of `A`. -/
def IsMiniversal (𝒜 : Deformation A k) : Prop :=
  𝒜.IsVersal ∧ ∀ k' : ℕ, (∃ 𝒜' : Deformation A k', 𝒜'.IsVersal) → k ≤ k'
/-- Definitional unfolding of `Deformation.IsMiniversal`. -/
theorem isMiniversal_def (𝒜 : Deformation A k) :
    𝒜.IsMiniversal ↔ 𝒜.IsVersal ∧ ∀ k' : ℕ, (∃ 𝒜' : Deformation A k', 𝒜'.IsVersal) → k ≤ k' := by
  rw [IsMiniversal]
/-- Every miniversal deformation is versal. -/
theorem IsMiniversal.isVersal {𝒜 : Deformation A k} (h : 𝒜.IsMiniversal) : 𝒜.IsVersal := h.1
end Versality
end Deformation

/-! ### Similarity Orbit, Tangent Space, Commutant, and Conjugation Expansion -/

section OrbitAndTangent

/-- The similarity orbit `𝒪(A) = {C⁻¹ A C | C ∈ GL_n(ℂ)}` of `A : Matrix (Fin n) (Fin n) ℂ`. -/
def similarityOrbit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {B | ∃ C : GL (Fin n) ℂ, (C⁻¹ : GL (Fin n) ℂ) * A * (C : Matrix (Fin n) (Fin n) ℂ) = B}

/-- Definitional unfolding of `similarityOrbit`. -/
theorem similarityOrbit_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : similarityOrbit A =
    {B | ∃ C : GL (Fin n) ℂ, (C⁻¹ : GL (Fin n) ℂ) * A * (C : Matrix (Fin n) (Fin n) ℂ) = B} := by
  rw [similarityOrbit]
/-- Membership characterization for `similarityOrbit`. -/
theorem mem_similarityOrbit_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} : B ∈ similarityOrbit A ↔
    ∃ C : GL (Fin n) ℂ, (C⁻¹ : GL (Fin n) ℂ) * A * (C : Matrix (Fin n) (Fin n) ℂ) = B := by
  rw [similarityOrbit_def]; rfl
/-- Every matrix belongs to its own similarity orbit. -/
theorem self_mem_similarityOrbit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A ∈ similarityOrbit A := by rw [mem_similarityOrbit_iff]; exact ⟨1, by simp⟩
/-- `similarityOrbit A` coincides with `MulAction.orbit (ConjAct (GL (Fin n) ℂ)) A`. -/
@[simp] theorem similarityOrbit_eq_orbit_conjAct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    similarityOrbit A = MulAction.orbit (ConjAct (GL (Fin n) ℂ)) A := by
  ext B; simp only [mem_similarityOrbit_iff, MulAction.mem_orbit_iff,
    ConjAct.toConjAct.surjective.exists, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C⁻¹, by simpa using hC⟩, fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by simpa using hg⟩⟩

/-- Right-minus-left commutator linear map `X ↦ X * A - A * X` on `Matrix (Fin n) (Fin n) ℂ`. -/
def adCommutator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun X := X * A - A * X
  map_add' X Y := by simp [add_mul, mul_add, add_sub_add_comm]
  map_smul' c X := by simp [smul_sub]
/-- Definitional unfolding of `adCommutator`. -/
theorem adCommutator_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (adCommutator A : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) =
      fun X ↦ X * A - A * X := by ext X; rw [adCommutator]; rfl
@[simp, grind =] theorem adCommutator_apply {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℂ) :
    adCommutator A X = X * A - A * X := by rw [adCommutator]; rfl

/-- Tangent space `T(A) = {X * A - A * X | X ∈ ℂ^{n × n}}` to `similarityOrbit A` at `A`. -/
def orbitTangentSpace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) := LinearMap.range (adCommutator A)
/-- Definitional unfolding of `orbitTangentSpace`. -/
theorem orbitTangentSpace_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    orbitTangentSpace A = LinearMap.range (adCommutator A) := by rw [orbitTangentSpace]
@[simp, grind =] theorem mem_orbitTangentSpace_iff {n : ℕ} {A Y : Matrix (Fin n) (Fin n) ℂ} :
    Y ∈ orbitTangentSpace A ↔ ∃ X : Matrix (Fin n) (Fin n) ℂ, X * A - A * X = Y := by
  rw [orbitTangentSpace_def, LinearMap.mem_range]; simp only [adCommutator_apply]

/-- Commutant (centralizer) submodule `{X ∈ ℂ^{n × n} | X * A = A * X}` of `A`. -/
def commutantSubmodule {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) := LinearMap.ker (adCommutator A)
/-- Definitional unfolding of `commutantSubmodule`. -/
theorem commutantSubmodule_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    commutantSubmodule A = LinearMap.ker (adCommutator A) := by rw [commutantSubmodule]
@[simp, grind =] theorem mem_commutantSubmodule_iff {n : ℕ} {A X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ commutantSubmodule A ↔ X * A = A * X := by
  rw [commutantSubmodule_def, LinearMap.mem_ker, adCommutator_apply, sub_eq_zero]

/-- Exact second-order Neumann conjugation expansion: whenever `1 - ε • X` is a unit,
`(1 - ε • X)⁻¹ * A * (1 - ε • X) = A + ε • (X * A - A * X) +
  ε ^ 2 • (X * (1 - ε • X)⁻¹ * (X * A - A * X))`. -/
theorem conj_one_sub_smul_eq {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℂ) {ε : ℂ}
    (h : IsUnit (1 - ε • X)) : (1 - ε • X)⁻¹ * A * (1 - ε • X) =
      A + ε • (X * A - A * X) + ε ^ 2 • (X * (1 - ε • X)⁻¹ * (X * A - A * X)) := by
  obtain ⟨_, _, hmul_inv, hinv_mul⟩ := isUnit_inv_and_inv_inv h
  have h1U : 1 - (1 - ε • X) = ε • X := sub_sub_cancel 1 (ε • X)
  have hcomm : A * (1 - ε • X) - (1 - ε • X) * A = ε • (X * A - A * X) := by
    rw [mul_sub, mul_one, mul_smul_comm, sub_mul, one_mul, smul_mul_assoc, sub_sub_sub_cancel_left,
      ← smul_sub]
  generalize 1 - ε • X = U at hmul_inv hinv_mul h1U hcomm ⊢
  have hres : U⁻¹ = 1 + ε • (X * U⁻¹) := eq_add_of_sub_eq' (calc
    U⁻¹ - 1 = 1 * U⁻¹ - U * U⁻¹ := by rw [one_mul, hmul_inv]
    _ = (1 - U) * U⁻¹ := (sub_mul 1 U U⁻¹).symm
    _ = ε • (X * U⁻¹) := by rw [h1U, smul_mul_assoc])
  calc
    U⁻¹ * A * U = A + U⁻¹ * (A * U - U * A) := by
      rw [mul_sub, Matrix.mul_assoc, ← Matrix.mul_assoc U⁻¹ U A, hinv_mul, one_mul, add_sub_cancel]
    _ = A + (1 + ε • (X * U⁻¹)) * (ε • (X * A - A * X)) := by rw [hcomm, ← hres]
    _ = A + ε • (X * A - A * X) + ε ^ 2 • (X * U⁻¹ * (X * A - A * X)) := by
      rw [add_mul, one_mul, mul_smul_comm, smul_mul_assoc, smul_smul, ← sq, Matrix.mul_assoc X U⁻¹,
        add_assoc]

end OrbitAndTangent

/-! ### Analytic Transversality Engine and Universal Similarity Reduction -/

namespace Deformation
section Transversality

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {k : ℕ}

/-- If `𝒜 : Deformation A k` is versal, then `orbitTangentSpace A` and the range of
`fderiv ℂ 𝒜 0` span `Matrix (Fin n) (Fin n) ℂ`. -/
theorem IsVersal.orbitTangentSpace_sup_range_fderiv_eq_top {𝒜 : Deformation A k}
    (h𝒜 : 𝒜.IsVersal) :
    orbitTangentSpace A ⊔ LinearMap.range (fderiv ℂ 𝒜 0).toLinearMap = ⊤ := by
  rw [Submodule.eq_top_iff']; intro M
  let Δ₁ : (Fin 1 → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    (LinearMap.toSpanSingleton ℂ (Matrix (Fin n) (Fin n) ℂ) M).comp (LinearMap.proj (0 : Fin 1))
  obtain ⟨φ, hφ, hφ0, ℐ, hℐ⟩ := (isVersal_iff_analyticAt 𝒜).mp h𝒜 1 (linear A Δ₁)
  let γ : ℂ →L[ℂ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℂ ℂ
  have hγ0 : γ 0 = 0 := γ.map_zero
  have hℐ0 : HasFDerivAt ℐ (fderiv ℂ ℐ 0) (γ 0) := hγ0.symm ▸ ℐ.differentiableAt_zero.hasFDerivAt
  have hφ_fd : HasFDerivAt φ (fderiv ℂ φ 0) (γ 0) := hγ0.symm ▸ hφ.differentiableAt.hasFDerivAt
  have h𝒜0 : HasFDerivAt 𝒜 (fderiv ℂ 𝒜 0) (φ (γ 0)) := by
    rw [hγ0, hφ0]; exact 𝒜.differentiableAt_zero.hasFDerivAt
  let X : Matrix (Fin n) (Fin n) ℂ := fderiv ℂ ℐ 0 (γ 1)
  let v : Fin k → ℂ := fderiv ℂ φ 0 (γ 1)
  have hs_deriv : HasDerivAt (fun t : ℂ ↦ ℐ (γ t)) X 0 := hℐ0.comp_hasDerivAt 0 γ.hasDerivAt
  have ha_deriv : HasDerivAt (fun t : ℂ ↦ 𝒜 (φ (γ t))) (fderiv ℂ 𝒜 0 v) 0 :=
    h𝒜0.comp_hasDerivAt 0 (hφ_fd.comp_hasDerivAt 0 γ.hasDerivAt)
  have hev : (fun t : ℂ ↦ (A + t • M) * ℐ (γ t)) =ᶠ[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ ℐ (γ t) * 𝒜 (φ (γ t)) := by
    have hpull : ∀ᶠ t : ℂ in 𝓝 0,
        IsUnit (ℐ (γ t)) ∧ 𝒜 (φ (γ t)) = (ℐ (γ t))⁻¹ * (linear A Δ₁ (γ t)) * ℐ (γ t) :=
      γ.continuous.continuousAt.eventually (hγ0.symm ▸ hℐ)
    filter_upwards [hpull] with t ⟨hu, ht⟩
    obtain ⟨_, _, hmul_inv, _⟩ := isUnit_inv_and_inv_inv hu
    have hlin : linear A Δ₁ (γ t) = A + t • M := by simp [Δ₁, γ]
    rw [hlin] at ht; rw [ht, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul_inv, one_mul]
  have heq_mat : M + A * X = X * A + fderiv ℂ 𝒜 0 v := by
    ext i j
    have hs_ij (a b : Fin n) : HasDerivAt (fun t : ℂ ↦ ℐ (γ t) a b) (X a b) 0 :=
      (entryCLM a b).hasFDerivAt.comp_hasDerivAt 0 hs_deriv
    have ha_ij (a b : Fin n) : HasDerivAt (fun t : ℂ ↦ 𝒜 (φ (γ t)) a b) (fderiv ℂ 𝒜 0 v a b) 0 :=
      (entryCLM a b).hasFDerivAt.comp_hasDerivAt 0 ha_deriv
    have hlhs : HasDerivAt (fun t : ℂ ↦ ∑ l : Fin n, (A i l + t * M i l) * ℐ (γ t) l j)
        (∑ l : Fin n, (M i l * ℐ (γ 0) l j + (A i l + 0 * M i l) * X l j)) 0 := by
      refine HasDerivAt.fun_sum fun l _ ↦ ?_
      have hlin_l : HasDerivAt (fun t : ℂ ↦ A i l + t * M i l) (M i l) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (M i l)).const_add (A i l)
      exact hlin_l.fun_mul (hs_ij l j)
    have hrhs : HasDerivAt (fun t : ℂ ↦ ∑ l : Fin n, ℐ (γ t) i l * 𝒜 (φ (γ t)) l j)
        (∑ l : Fin n, (X i l * 𝒜 (φ (γ 0)) l j + ℐ (γ 0) i l * fderiv ℂ 𝒜 0 v l j)) 0 :=
      HasDerivAt.fun_sum fun l _ ↦ (hs_ij i l).fun_mul (ha_ij l j)
    have hev_ij : (fun t : ℂ ↦ ∑ l : Fin n, (A i l + t * M i l) * ℐ (γ t) l j) =ᶠ[𝓝 0]
        fun t : ℂ ↦ ∑ l : Fin n, ℐ (γ t) i l * 𝒜 (φ (γ t)) l j := hev.mono fun t ht ↦ by
      simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
        congr_fun (congr_fun ht i) j
    have heq_ij := (hrhs.congr_of_eventuallyEq hev_ij).unique hlhs
    simp only [hγ0, hφ0, apply_zero, zero_mul, add_zero, Finset.sum_add_distrib, ← Matrix.mul_apply,
      mul_one, one_mul] at heq_ij
    simpa only [Matrix.add_apply] using heq_ij.symm
  rw [show M = (X * A - A * X) + fderiv ℂ 𝒜 0 v by
    rw [← add_sub_cancel_right M (A * X), heq_mat]; abel]
  exact Submodule.add_mem_sup (mem_orbitTangentSpace_iff.mpr ⟨X, rfl⟩) ⟨v, rfl⟩

private lemma hasStrictFDerivAt_conj_deformation (𝒜 : Deformation A k) :
    HasStrictFDerivAt
      (fun p : Matrix (Fin n) (Fin n) ℂ × (Fin k → ℂ) ↦ (1 - p.1)⁻¹ * 𝒜 p.2 * (1 - p.1))
      (LinearMap.coprod (adCommutator A) (fderiv ℂ 𝒜 0).toLinearMap).toContinuousLinearMap (0, 0) ∧
    AnalyticAt ℂ
      (fun p : Matrix (Fin n) (Fin n) ℂ × (Fin k → ℂ) ↦ (1 - p.1)⁻¹ * 𝒜 p.2 * (1 - p.1))
      (0, 0) := by
  let Φ : Matrix (Fin n) (Fin n) ℂ × (Fin k → ℂ) → Matrix (Fin n) (Fin n) ℂ :=
    fun p ↦ (1 - p.1)⁻¹ * 𝒜 p.2 * (1 - p.1)
  have h1sub : AnalyticAt ℂ (fun p : Matrix (Fin n) (Fin n) ℂ × (Fin k → ℂ) ↦ 1 - p.1) (0, 0) :=
    analyticAt_const.sub analyticAt_fst
  have hΦ_an : AnalyticAt ℂ Φ (0, 0) :=
    analyticAt_matrix_mul (analyticAt_matrix_mul (analyticAt_matrix_inv h1sub (by simp))
      (𝒜.analyticAt_zero.comp_of_eq analyticAt_snd rfl)) h1sub
  refine ⟨?_, hΦ_an⟩
  suffices hfderiv : fderiv ℂ Φ (0, 0) =
      (LinearMap.coprod (adCommutator A) (fderiv ℂ 𝒜 0).toLinearMap).toContinuousLinearMap by
    rw [← hfderiv]; exact hΦ_an.hasStrictFDerivAt
  refine ContinuousLinearMap.ext fun ⟨X, δ⟩ ↦ ?_
  rw [show (X, δ) = (X, 0) + (0, δ) by simp, map_add, map_add]; congr 1
  · let γ₁ : ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ × (Fin k → ℂ) :=
      ContinuousLinearMap.prod (ContinuousLinearMap.toSpanSingleton ℂ X) 0
    have hΦ_fd₁ : HasFDerivAt Φ (fderiv ℂ Φ (0, 0)) (γ₁ 0) := by
      rw [γ₁.map_zero]; exact hΦ_an.differentiableAt.hasFDerivAt
    have hd₁ : HasDerivAt (fun t : ℂ ↦ Φ (γ₁ t)) (fderiv ℂ Φ (0, 0) (X, 0)) 0 := by
      rw [show (X, (0 : Fin k → ℂ)) = γ₁ 1 by simp [γ₁]]
      exact hΦ_fd₁.comp_hasDerivAt 0 γ₁.hasDerivAt
    have hunit_t : ∀ᶠ t : ℂ in 𝓝 0, IsUnit ((1 : Matrix (Fin n) (Fin n) ℂ) - t • X) := by
      have hcont : ContinuousAt (fun t : ℂ ↦ ((1 : Matrix (Fin n) (Fin n) ℂ) - t • X).det) 0 :=
        continuous_id.matrix_det.comp (continuous_const.sub (continuous_id.smul continuous_const))
          |>.continuousAt
      have h0 : ((1 : Matrix (Fin n) (Fin n) ℂ) - (0 : ℂ) • X).det ≠ 0 := by simp
      filter_upwards [hcont.eventually_ne h0] with t ht
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht)
    have hneumann : (fun t : ℂ ↦ Φ (γ₁ t)) =ᶠ[𝓝 (0 : ℂ)] fun t : ℂ ↦
        A + t • (X * A - A * X) + t ^ 2 • (X * (1 - t • X)⁻¹ * (X * A - A * X)) := by
      filter_upwards [hunit_t] with t ht using by simpa [Φ, γ₁] using conj_one_sub_smul_eq A X ht
    let R_rem : ℂ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ X * (1 - t • X)⁻¹ * (X * A - A * X)
    have hR_an : AnalyticAt ℂ R_rem 0 := analyticAt_matrix_mul
      (analyticAt_matrix_mul analyticAt_const (analyticAt_matrix_inv
        (analyticAt_const.sub (analyticAt_id.smul analyticAt_const)) (by simp))) analyticAt_const
    ext i j
    have hd₁_ij : HasDerivAt (fun t : ℂ ↦ Φ (γ₁ t) i j) (fderiv ℂ Φ (0, 0) (X, 0) i j) 0 :=
      (entryCLM i j).hasFDerivAt.comp_hasDerivAt 0 hd₁
    have hsq_deriv : HasDerivAt (fun t : ℂ ↦ t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℂ)
    have hrem_ij := hsq_deriv.fun_mul
      ((((entryCLM i j).analyticAt (R_rem 0)).comp hR_an).differentiableAt.hasDerivAt)
    simp only [zero_mul, sq, mul_zero, add_zero] at hrem_ij
    have hlin_ij : HasDerivAt (fun t : ℂ ↦ A i j + t * (X * A - A * X) i j)
        ((X * A - A * X) i j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const ((X * A - A * X) i j)).const_add (A i j)
    have hrhs_ij := hlin_ij.fun_add hrem_ij; simp only [add_zero] at hrhs_ij
    have hneumann_ij : (fun t : ℂ ↦ Φ (γ₁ t) i j) =ᶠ[𝓝 0]
        fun t : ℂ ↦ A i j + t * (X * A - A * X) i j + (t * t) * R_rem t i j :=
      hneumann.mono fun t ht ↦ by simpa [R_rem, sq] using congr_fun (congr_fun ht i) j
    have heq_ij := (hrhs_ij.congr_of_eventuallyEq hneumann_ij).unique hd₁_ij
    simpa [LinearMap.coprod_apply] using heq_ij.symm
  · let γ₂ : ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ × (Fin k → ℂ) :=
      ContinuousLinearMap.prod 0 (ContinuousLinearMap.toSpanSingleton ℂ δ)
    have hΦ_fd₂ : HasFDerivAt Φ (fderiv ℂ Φ (0, 0)) (γ₂ 0) := by
      rw [γ₂.map_zero]; exact hΦ_an.differentiableAt.hasFDerivAt
    have hd₂ : HasDerivAt (fun t : ℂ ↦ Φ (γ₂ t)) (fderiv ℂ Φ (0, 0) (0, δ)) 0 := by
      rw [show ((0 : Matrix (Fin n) (Fin n) ℂ), δ) = γ₂ 1 by simp [γ₂]]
      exact hΦ_fd₂.comp_hasDerivAt 0 γ₂.hasDerivAt
    let linδ : ℂ →L[ℂ] (Fin k → ℂ) := ContinuousLinearMap.toSpanSingleton ℂ δ
    have h𝒜_fd : HasFDerivAt 𝒜 (fderiv ℂ 𝒜 0) (linδ 0) := by
      rw [linδ.map_zero]; exact 𝒜.differentiableAt_zero.hasFDerivAt
    have h𝒜_deriv : HasDerivAt (fun t : ℂ ↦ 𝒜 (linδ t)) (fderiv ℂ 𝒜 0 (linδ 1)) 0 :=
      h𝒜_fd.comp_hasDerivAt 0 linδ.hasDerivAt
    rw [show (fun t : ℂ ↦ Φ (γ₂ t)) = fun t ↦ 𝒜 (linδ t) by ext t; simp [Φ, γ₂, linδ]] at hd₂
    have heq := hd₂.unique h𝒜_deriv
    simpa [linδ, LinearMap.coprod_apply] using heq

/-- **Universal analytic similarity reduction.** If
`orbitTangentSpace A ⊔ LinearMap.range (fderiv ℂ 𝒜 0).toLinearMap = ⊤`, then there exist maps
`S : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ` and
`ψ : Matrix (Fin n) (Fin n) ℂ → (Fin k → ℂ)` analytic at `0` with `S 0 = 1` and `ψ 0 = 0` such that
`ψ E ∈ 𝒜.domain`, `IsUnit (S E)`, and `(S E)⁻¹ * (A + E) * S E = 𝒜 (ψ E)` near `0`. -/
theorem exists_analytic_similarity_reduction_of_sup_eq_top (𝒜 : Deformation A k)
    (h𝒜 : orbitTangentSpace A ⊔ LinearMap.range (fderiv ℂ 𝒜 0).toLinearMap = ⊤) :
    ∃ (S : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
      (ψ : Matrix (Fin n) (Fin n) ℂ → (Fin k → ℂ)),
      AnalyticAt ℂ S 0 ∧ AnalyticAt ℂ ψ 0 ∧ S 0 = 1 ∧ ψ 0 = 0 ∧
      ∀ᶠ E in 𝓝 (0 : Matrix (Fin n) (Fin n) ℂ),
        ψ E ∈ 𝒜.domain ∧ IsUnit (S E) ∧ (S E)⁻¹ * (A + E) * S E = 𝒜 (ψ E) := by
  let L := LinearMap.coprod (adCommutator A) (fderiv ℂ 𝒜 0).toLinearMap
  have hL_surj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, LinearMap.range_coprod, ← orbitTangentSpace_def]; exact h𝒜
  let b := Module.finBasis ℂ (Matrix (Fin n) (Fin n) ℂ)
  let R₀ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ × (Fin k → ℂ) :=
    b.constr ℂ fun idx ↦ Classical.choose (hL_surj (b idx))
  have hLF : L.comp R₀ = LinearMap.id := b.ext fun idx ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, R₀, Module.Basis.constr_basis]
    exact Classical.choose_spec (hL_surj (b idx))
  let R := R₀.toContinuousLinearMap
  obtain ⟨hΦ_strict, hΦ_an⟩ := hasStrictFDerivAt_conj_deformation 𝒜
  let Φ : Matrix (Fin n) (Fin n) ℂ × (Fin k → ℂ) → Matrix (Fin n) (Fin n) ℂ :=
    fun p ↦ (1 - p.1)⁻¹ * 𝒜 p.2 * (1 - p.1)
  let G : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ := fun M ↦ Φ (R M)
  have hG0 : G 0 = A := by simp [G, Φ, R]
  have hG_an : AnalyticAt ℂ G 0 := hΦ_an.comp_of_eq (R.analyticAt 0) R.map_zero
  let eId : Matrix (Fin n) (Fin n) ℂ ≃L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    (LinearIsometryEquiv.refl ℂ (Matrix (Fin n) (Fin n) ℂ)).toContinuousLinearEquiv
  have hΦ_at_R0 : HasStrictFDerivAt Φ L.toContinuousLinearMap (R 0) := by
    have hR0 : R 0 = (0, 0) := R.map_zero; rw [hR0]; exact hΦ_strict
  have hG_strict : HasStrictFDerivAt G (eId : _ →L[ℂ] _) 0 := by
    have hcomp := hΦ_at_R0.comp (0 : Matrix (Fin n) (Fin n) ℂ) R.hasStrictFDerivAt
    have huniq := hG_an.differentiableAt.hasFDerivAt.unique hcomp.hasFDerivAt
    have hfd_G : fderiv ℂ G 0 = (eId : _ →L[ℂ] _) := ContinuousLinearMap.ext fun M ↦
      (DFunLike.congr_fun huniq M).trans (LinearMap.congr_fun hLF M)
    exact hfd_G ▸ hG_an.hasStrictFDerivAt
  let f := hG_strict.toOpenPartialHomeomorph G
  have h0_src : (0 : Matrix (Fin n) (Fin n) ℂ) ∈ f.source :=
    hG_strict.mem_toOpenPartialHomeomorph_source
  obtain ⟨p, hp_ser⟩ := hG_an
  let curry1 := (continuousMultilinearCurryFin1 ℂ (Matrix (Fin n) (Fin n) ℂ)
    (Matrix (Fin n) (Fin n) ℂ)).toLinearEquiv
  have hp1 : p 1 = (continuousMultilinearCurryFin1 ℂ (Matrix (Fin n) (Fin n) ℂ)
      (Matrix (Fin n) (Fin n) ℂ)).symm eId.toContinuousLinearMap :=
    curry1.eq_symm_apply.mpr (hp_ser.hasFDerivAt.unique hG_strict.hasFDerivAt)
  have hGinv_an : AnalyticAt ℂ f.symm A :=
    hG0 ▸ (f.hasFPowerSeriesAt_symm h0_src hp_ser hp1).analyticAt
  have hGinv_A : f.symm A = 0 := hG0 ▸ f.left_inv h0_src
  have hright_inv : ∀ᶠ M in 𝓝 A, G (f.symm M) = M := hG0 ▸ f.eventually_right_inverse' h0_src
  let shiftA : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ := fun E ↦ A + E
  have hshift_an : AnalyticAt ℂ shiftA 0 := analyticAt_const.add analyticAt_id
  have hGs0 : f.symm (shiftA 0) = 0 := by simp [shiftA, hGinv_A]
  let H : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ × (Fin k → ℂ) :=
    fun E ↦ R (f.symm (shiftA E))
  have hH0 : H 0 = (0, 0) := by simp [H, hGs0, R.map_zero]; rfl
  have hH_an : AnalyticAt ℂ H 0 :=
    (R.analyticAt 0).comp_of_eq (hGinv_an.comp_of_eq hshift_an (add_zero A)) hGs0
  let X : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ := fun E ↦ (H E).1
  let ψ : Matrix (Fin n) (Fin n) ℂ → (Fin k → ℂ) := fun E ↦ (H E).2
  have hX_an : AnalyticAt ℂ X 0 := analyticAt_fst.comp hH_an
  have hψ_an : AnalyticAt ℂ ψ 0 := analyticAt_snd.comp hH_an
  have hX0 : X 0 = 0 := congr_arg Prod.fst hH0; have hψ0 : ψ 0 = 0 := congr_arg Prod.snd hH0
  let S : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ := fun E ↦ (1 - X E)⁻¹
  have hS_an : AnalyticAt ℂ S 0 :=
    analyticAt_matrix_inv (analyticAt_const.sub hX_an) (by simp [hX0])
  have hψ_dom := hψ_an.continuousAt.eventually (hψ0.symm ▸ 𝒜.domain_mem_nhds)
  have hX_unit : ∀ᶠ E in 𝓝 0, IsUnit (1 - X E) := by
    have hcont : ContinuousAt (fun E ↦ (1 - X E).det) 0 :=
      continuous_id.matrix_det.continuousAt.comp (continuousAt_const.sub hX_an.continuousAt)
    have h0 : (1 - X 0).det ≠ 0 := by simp [hX0]
    filter_upwards [hcont.eventually_ne h0] with E hE
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hE)
  have hG_eq : ∀ᶠ E in 𝓝 0, G (f.symm (A + E)) = A + E :=
    hshift_an.continuousAt.eventually ((add_zero A).symm ▸ hright_inv)
  refine ⟨S, ψ, hS_an, hψ_an, by simp [S, hX0], hψ0, ?_⟩
  filter_upwards [hψ_dom, hX_unit, hG_eq] with E hdom hunit heq
  obtain ⟨hS_unit, hS_inv, hmul_inv, _⟩ := isUnit_inv_and_inv_inv hunit
  refine ⟨hdom, hS_unit, ?_⟩; change ((1 - X E)⁻¹)⁻¹ * (A + E) * (1 - X E)⁻¹ = 𝒜 (ψ E)
  rw [hS_inv, ← heq]
  calc
    (1 - X E) * ((1 - X E)⁻¹ * 𝒜 (ψ E) * (1 - X E)) * (1 - X E)⁻¹
        = ((1 - X E) * (1 - X E)⁻¹) * 𝒜 (ψ E) * ((1 - X E) * (1 - X E)⁻¹) := by
          simp [Matrix.mul_assoc]
    _ = 𝒜 (ψ E) := by rw [hmul_inv, one_mul, mul_one]
/-- **Converse analytic transversality theorem.** If
`orbitTangentSpace A ⊔ LinearMap.range (fderiv ℂ 𝒜 0).toLinearMap = ⊤`, then `𝒜` is versal. -/
theorem isVersal_of_orbitTangentSpace_sup_range_fderiv_eq_top (𝒜 : Deformation A k)
    (h𝒜 : orbitTangentSpace A ⊔ LinearMap.range (fderiv ℂ 𝒜 0).toLinearMap = ⊤) :
    𝒜.IsVersal := by
  obtain ⟨S, ψ, hS_an, hψ_an, hS0, hψ0, hev⟩ :=
    exists_analytic_similarity_reduction_of_sup_eq_top 𝒜 h𝒜
  rw [isVersal_iff_analyticAt]; intro l ℬ
  let E : (Fin l → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun ε ↦ ℬ ε - A
  have hE_an : AnalyticAt ℂ E 0 := ℬ.analyticAt_zero.sub analyticAt_const
  have hE0 : E 0 = 0 := by simp [E]
  let φ : (Fin l → ℂ) → (Fin k → ℂ) := fun ε ↦ ψ (E ε)
  have hφ_an : AnalyticAt ℂ φ 0 := hψ_an.comp_of_eq hE_an hE0
  have hφ0 : φ 0 = 0 := by simp [φ, hE0, hψ0]
  let sFun : (Fin l → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun ε ↦ S (E ε)
  have hs_an : AnalyticAt ℂ sFun 0 := hS_an.comp_of_eq hE_an hE0
  refine ⟨φ, hφ_an, hφ0, ofAnalyticAt hs_an (by simp [sFun, hE0, hS0]), ?_⟩
  filter_upwards [hE_an.continuousAt.eventually (hE0.symm ▸ hev)] with ε ⟨_, hunit, hred⟩
  simp only [ofAnalyticAt_apply, pullback_apply, sFun, φ]
  rw [add_sub_cancel A (ℬ ε)] at hred; exact ⟨hunit, hred.symm⟩
/-- **Analytic transversality characterization of versal matrix deformations.** A holomorphic
deformation `𝒜 : Deformation A k` is versal if and only if `orbitTangentSpace A` and the range of
`fderiv ℂ 𝒜 0` span `Matrix (Fin n) (Fin n) ℂ`. -/
theorem isVersal_iff_orbitTangentSpace_sup_range_fderiv_eq_top (𝒜 : Deformation A k) :
    𝒜.IsVersal ↔ orbitTangentSpace A ⊔ LinearMap.range (fderiv ℂ 𝒜 0).toLinearMap = ⊤ :=
  ⟨IsVersal.orbitTangentSpace_sup_range_fderiv_eq_top,
    isVersal_of_orbitTangentSpace_sup_range_fderiv_eq_top 𝒜⟩
/-- Every versal deformation `𝒜` admits a universal analytic similarity reduction
`(S E)⁻¹ * (A + E) * S E = 𝒜 (ψ E)` for all perturbations `E` near `0`. -/
theorem IsVersal.exists_analytic_similarity_reduction {𝒜 : Deformation A k} (h𝒜 : 𝒜.IsVersal) :
    ∃ (S : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
      (ψ : Matrix (Fin n) (Fin n) ℂ → (Fin k → ℂ)),
      AnalyticAt ℂ S 0 ∧ AnalyticAt ℂ ψ 0 ∧ S 0 = 1 ∧ ψ 0 = 0 ∧
      ∀ᶠ E in 𝓝 (0 : Matrix (Fin n) (Fin n) ℂ),
        ψ E ∈ 𝒜.domain ∧ IsUnit (S E) ∧ (S E)⁻¹ * (A + E) * S E = 𝒜 (ψ E) :=
  exists_analytic_similarity_reduction_of_sup_eq_top 𝒜 h𝒜.orbitTangentSpace_sup_range_fderiv_eq_top
end Transversality
end Deformation

/-! ### Linear Transversality, Orbit Codimension, and Miniversal Deformations -/

section CodimensionAndMiniversal

/-- **Transversality criterion for linear deformations.** For any `A : Matrix (Fin n) (Fin n) ℂ`
and `Δ : (Fin k → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ`, `Deformation.linear A Δ` is versal if and
only if `orbitTangentSpace A ⊔ LinearMap.range Δ = ⊤`. -/
theorem isVersal_linear_iff {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (Δ : (Fin k → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    (Deformation.linear A Δ).IsVersal ↔ orbitTangentSpace A ⊔ LinearMap.range Δ = ⊤ := by
  rw [Deformation.isVersal_iff_orbitTangentSpace_sup_range_fderiv_eq_top,
    Deformation.fderiv_linear_zero]; rfl

private lemma finrank_matrix_sq (n : ℕ) :
    Module.finrank ℂ (Matrix (Fin n) (Fin n) ℂ) = n ^ 2 := by simp [Module.finrank_matrix, sq]
/-- Rank-nullity identity for `adCommutator A`: the dimensions of `orbitTangentSpace A` and
`commutantSubmodule A` sum to `n ^ 2`. -/
theorem finrank_orbitTangentSpace_add_finrank_commutantSubmodule {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ (orbitTangentSpace A) + Module.finrank ℂ (commutantSubmodule A) = n ^ 2 := by
  rw [orbitTangentSpace_def, commutantSubmodule_def,
    LinearMap.finrank_range_add_finrank_ker (adCommutator A), finrank_matrix_sq]
/-- The codimension `n ^ 2 - dim_ℂ T(A)` of the similarity orbit of `A` equals the dimension of the
commutant space `{X | X * A = A * X}`. -/
theorem sub_finrank_orbitTangentSpace_eq_finrank_commutantSubmodule {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    n ^ 2 - Module.finrank ℂ (orbitTangentSpace A) = Module.finrank ℂ (commutantSubmodule A) := by
  have h := finrank_orbitTangentSpace_add_finrank_commutantSubmodule A; omega
/-- Every versal `k`-parameter deformation of `A` has at least `n ^ 2 - dim_ℂ T(A)` parameters. -/
theorem Deformation.IsVersal.sub_finrank_orbitTangentSpace_le {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {𝒜 : Deformation A k} (h𝒜 : 𝒜.IsVersal) :
    n ^ 2 - Module.finrank ℂ (orbitTangentSpace A) ≤ k := by
  have htop_dim : Module.finrank ℂ
      (orbitTangentSpace A ⊔ LinearMap.range (fderiv ℂ 𝒜 0).toLinearMap :
        Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) = n ^ 2 := by
    rw [h𝒜.orbitTangentSpace_sup_range_fderiv_eq_top, finrank_top, finrank_matrix_sq]
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    (orbitTangentSpace A) (LinearMap.range (fderiv ℂ 𝒜 0).toLinearMap)
  have hrange_le : Module.finrank ℂ (LinearMap.range (fderiv ℂ 𝒜 0).toLinearMap) ≤ k := by
    simpa using LinearMap.finrank_range_le (fderiv ℂ 𝒜 0).toLinearMap
  omega

/-- Every matrix `A : Matrix (Fin n) (Fin n) ℂ` admits an injective linear map
`Δ : (Fin (n ^ 2 - Module.finrank ℂ (orbitTangentSpace A)) → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ`
whose range is complementary to `orbitTangentSpace A` and for which `Deformation.linear A Δ` is
miniversal. -/
theorem exists_linear_isMiniversal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ Δ : (Fin (n ^ 2 - Module.finrank ℂ (orbitTangentSpace A)) → ℂ) →ₗ[ℂ]
        Matrix (Fin n) (Fin n) ℂ,
      IsCompl (orbitTangentSpace A) (LinearMap.range Δ) ∧
      Function.Injective Δ ∧ (Deformation.linear A Δ).IsMiniversal := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (orbitTangentSpace A)
  have hW_dim : Module.finrank ℂ W = n ^ 2 - Module.finrank ℂ (orbitTangentSpace A) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (orbitTangentSpace A) W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, finrank_matrix_sq, add_zero]
      at hadd; omega
  let m := n ^ 2 - Module.finrank ℂ (orbitTangentSpace A)
  let e : (Fin m → ℂ) ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq (Fin m → ℂ) W (by simp [m, hW_dim])
  let Δ : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ := W.subtype.comp e.toLinearMap
  have hΔ_inj : Function.Injective Δ := fun _ _ hxy ↦ e.injective (Subtype.ext hxy)
  have hΔ_range : LinearMap.range Δ = W := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  have hΔ_compl : IsCompl (orbitTangentSpace A) (LinearMap.range Δ) := hΔ_range ▸ hW
  refine ⟨Δ, hΔ_compl, hΔ_inj, ?_⟩; rw [Deformation.isMiniversal_def]
  exact ⟨(isVersal_linear_iff A Δ).mpr hΔ_compl.sup_eq_top,
    fun _ ⟨_, h𝒜'⟩ ↦ h𝒜'.sub_finrank_orbitTangentSpace_le⟩
/-- **Codimension characterization of miniversal deformations.** A `k`-parameter deformation `𝒜` of
`A` is miniversal iff `𝒜` is versal and `k = n ^ 2 - Module.finrank ℂ (orbitTangentSpace A)`. -/
theorem Deformation.isMiniversal_iff {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (𝒜 : Deformation A k) :
    𝒜.IsMiniversal ↔ 𝒜.IsVersal ∧ k = n ^ 2 - Module.finrank ℂ (orbitTangentSpace A) := by
  rw [Deformation.isMiniversal_def]
  refine ⟨fun ⟨hV, hmin⟩ ↦ ?_, fun ⟨hV, hk⟩ ↦ ⟨hV, hk ▸ fun _ ⟨_, h𝒜'⟩ ↦
    h𝒜'.sub_finrank_orbitTangentSpace_le⟩⟩
  obtain ⟨Δ, _, _, hΔ_mini⟩ := exists_linear_isMiniversal A
  exact ⟨hV, le_antisymm (hmin _ ⟨Deformation.linear A Δ, hΔ_mini.isVersal⟩)
    hV.sub_finrank_orbitTangentSpace_le⟩
/-- Commutant-dimension characterization of miniversal deformations: `𝒜 : Deformation A k` is
miniversal if and only if `𝒜` is versal and `k = Module.finrank ℂ (commutantSubmodule A)`. -/
theorem Deformation.isMiniversal_iff_isVersal_and_eq_finrank_commutantSubmodule {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (𝒜 : Deformation A k) :
    𝒜.IsMiniversal ↔ 𝒜.IsVersal ∧ k = Module.finrank ℂ (commutantSubmodule A) := by
  rw [𝒜.isMiniversal_iff, sub_finrank_orbitTangentSpace_eq_finrank_commutantSubmodule]
/-- **Characterization of miniversal linear deformations.** `Deformation.linear A Δ` is miniversal
iff `LinearMap.range Δ` is complementary to `orbitTangentSpace A` and `Δ` is injective. -/
theorem isMiniversal_linear_iff {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (Δ : (Fin k → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    (Deformation.linear A Δ).IsMiniversal ↔
      IsCompl (orbitTangentSpace A) (LinearMap.range Δ) ∧ Function.Injective Δ := by
  rw [Deformation.isMiniversal_iff, isVersal_linear_iff]; constructor
  · rintro ⟨hsup, hk⟩
    have htop_dim : Module.finrank ℂ
        (orbitTangentSpace A ⊔ LinearMap.range Δ : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) =
        n ^ 2 := by rw [hsup, finrank_top, finrank_matrix_sq]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (orbitTangentSpace A) (LinearMap.range Δ)
    have htan_sum := finrank_orbitTangentSpace_add_finrank_commutantSubmodule A
    have hker := LinearMap.finrank_range_add_finrank_ker Δ
    rw [Module.finrank_fin_fun ℂ] at hker
    have hinf_zero : Module.finrank ℂ ↥(orbitTangentSpace A ⊓ LinearMap.range Δ) = 0 := by omega
    have hker_zero : Module.finrank ℂ (LinearMap.ker Δ) = 0 := by omega
    exact ⟨IsCompl.of_eq (Submodule.finrank_eq_zero.mp hinf_zero) hsup,
      LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker_zero)⟩
  · rintro ⟨hcompl, hinj⟩
    refine ⟨hcompl.sup_eq_top, ?_⟩
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (orbitTangentSpace A) (LinearMap.range Δ)
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, finrank_matrix_sq,
      add_zero, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun] at hadd; omega

end CodimensionAndMiniversal

/-! ### Non-Degenerate Intended-Domain Verification: `2 × 2` Nilpotent Jordan Block -/

section TwoByTwoJordanWitness

/-- The `2 × 2` nilpotent Jordan block `J₂(0)` with `1` in entry `(0, 1)` and `0` elsewhere. -/
def jordanTwoZero : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
/-- Definitional unfolding of `jordanTwoZero`. -/
theorem jordanTwoZero_def :
    jordanTwoZero = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0 := by
  rw [jordanTwoZero]

/-- Bottom-row `2`-parameter perturbation map `δ ↦ [0, 0; δ 0, δ 1]` for `jordanTwoZero`. -/
def jordanTwoZeroParam : (Fin 2 → ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun δ := Matrix.of fun i j ↦ if i = 1 then δ j else 0
  map_add' _ _ := by ext i j; by_cases hi : i = 1 <;> simp [hi]
  map_smul' _ _ := by ext i j; by_cases hi : i = 1 <;> simp [hi]
/-- Definitional unfolding of `jordanTwoZeroParam`. -/
theorem jordanTwoZeroParam_def (δ : Fin 2 → ℂ) :
    jordanTwoZeroParam δ = Matrix.of fun i j : Fin 2 ↦ if i = 1 then δ j else 0 := by
  rw [jordanTwoZeroParam]; rfl
@[simp, grind =] theorem jordanTwoZeroParam_apply (δ : Fin 2 → ℂ) (i j : Fin 2) :
    jordanTwoZeroParam δ i j = if i = 1 then δ j else 0 := by rw [jordanTwoZeroParam]; rfl

/-- The bottom-row `2`-parameter deformation `δ ↦ J₂(0) + [0, 0; δ 0, δ 1]` is a miniversal
deformation of `J₂(0)`, and `dim_ℂ (commutantSubmodule J₂(0)) = 2`. -/
theorem jordanTwoZero_isMiniversal :
    (Deformation.linear jordanTwoZero jordanTwoZeroParam).IsMiniversal ∧
      Module.finrank ℂ (commutantSubmodule jordanTwoZero) = 2 := by
  have hmini : (Deformation.linear jordanTwoZero jordanTwoZeroParam).IsMiniversal := by
    rw [isMiniversal_linear_iff]
    refine ⟨IsCompl.of_eq ?_ ?_, fun δ₁ δ₂ h ↦ funext fun j ↦ by
      simpa using congr_fun (congr_fun h 1) j⟩
    · rw [eq_bot_iff]; rintro M ⟨hM_tan, ⟨δ, hδ⟩⟩
      change M ∈ orbitTangentSpace jordanTwoZero at hM_tan
      obtain ⟨X, rfl⟩ := mem_orbitTangentSpace_iff.mp hM_tan
      have e00 : -X 1 0 = 0 := by
        simpa [jordanTwoZero_def, Matrix.mul_apply] using (congr_fun (congr_fun hδ 0) 0).symm
      have e01 : X 0 0 - X 1 1 = 0 := by
        simpa [jordanTwoZero_def, Matrix.mul_apply] using (congr_fun (congr_fun hδ 0) 1).symm
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [jordanTwoZero_def, Matrix.mul_apply, neg_eq_zero.mp e00, sub_eq_zero.mp e01]
    · rw [Submodule.eq_top_iff']; intro M
      let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then M 0 1 else if i = 1 ∧ j = 0 then -M 0 0 else 0
      let δ : Fin 2 → ℂ := fun j ↦ if j = 0 then M 1 0 else M 1 1 + M 0 0
      refine Submodule.mem_sup.mpr ⟨X * jordanTwoZero - jordanTwoZero * X,
        mem_orbitTangentSpace_iff.mpr ⟨X, rfl⟩, jordanTwoZeroParam δ, ⟨δ, rfl⟩, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [jordanTwoZero_def, Matrix.mul_apply, X, δ]
  exact ⟨hmini, ((Deformation.isMiniversal_iff_isVersal_and_eq_finrank_commutantSubmodule _).mp
    hmini).2.symm⟩

end TwoByTwoJordanWitness
end Papers.arxiv_2312_14910
