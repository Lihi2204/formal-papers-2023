module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Levine, Donald Richards, Jianxi Su,
   "Non-Steepness and Maximum Likelihood Estimation Properties of the Truncated Multivariate
   Normal Distributions", arXiv:2303.10287 (v3), https://arxiv.org/abs/2303.10287. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10287.SingleTruncated

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.PosDef

/-!
# Single-Component Truncated Multivariate Normal Exponential Family: Non-Steepness

Formalization of Section 5 (`\label{sec_several_untruncated}`, Theorem 5.2
`\label{thm_single_comp_non_steep}`) and its proof in Section 7.4 of Levine, Richards, and Su
(`arXiv:2303.10287v3`) under
standard Lean axioms: gradient operators on $\mathbb{R}^d \times \mathcal{S}^{d \times d}$,
differentiation under the integral sign on $\mathcal{D}_1$, dominated-convergence gradient limits
along $(\boldsymbol{\theta}_0, \boldsymbol{\Theta}_n) \to (\boldsymbol{\theta}_0,
\boldsymbol{\Theta}_0) \in \mathcal{D} \cap \partial\Omega$, and non-steepness for all
$d \ge 1$, together with `v3` proof-body discrepancy witnesses in Section 7.4.

## Main declarations

- Interior and gradient operators: `singleParamInterior`, `singleSymBasisMat`,
  `singleGradThetaCGF`, `singleGradMatCGF`, `singleCGFGradNormSq`, `IsSingleSteepAt`,
  `IsSingleSteepExpFamily`.
- Boundary witness and non-steepness: `singleNegOneVec`,
  `singleBoundaryMat`, `singleApproxMat`, `singleApproxMat_mem_full`,
  `mem_singleNaturalParamSpace_inter_frontier_singleParamInterior`, `tendsto_singleCGFGradNormSq`,
  `not_isSingleSteepAt_boundary`, `not_isSingleSteepExpFamily`, `single_trunc_witness_d2`.
- Section 7.4 `v3` proof-body witnesses: `singleApproxMat_notMem_singleOmegaZero`,
  `not_isOpen_singleOmegaZero`, `erratum_single_gradTheta1_sign_d2_v3`, `erratum_eq_tr_M_d2_v3`.
-/

public section

namespace Papers.arxiv_2303_10287

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix MatrixOrder

private abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

private lemma inner_toEuclideanLin_eq_sum' {m : ℕ} (A : Mat m) (u v : E m) :
    ⟪u, A.toEuclideanLin v⟫ = ∑ i, ∑ j, A i j * u i * v j := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### Gradient Operators, Interior, and Steepness (Theorem 5.2) -/

/-- Parameter interior $\Omega = \mathrm{Int}(\mathcal{D})$. -/
def singleParamInterior (d : ℕ) (hd : 1 ≤ d) : Set (EuclideanSpace ℝ (Fin d) × SymMat d) :=
  interior (singleNaturalParamSpace d hd)
theorem singleParamInterior_def (d : ℕ) (hd : 1 ≤ d) :
    singleParamInterior d hd = interior (singleNaturalParamSpace d hd) := by
      rw [singleParamInterior]
@[simp] theorem mem_singleParamInterior_iff {d : ℕ} (hd : 1 ≤ d)
    {p : EuclideanSpace ℝ (Fin d) × SymMat d} :
    p ∈ singleParamInterior d hd ↔ p ∈ interior (singleNaturalParamSpace d hd) := Iff.rfl
theorem singleOmegaFull_subset_singleParamInterior (d : ℕ) (hd : 1 ≤ d) :
    singleOmegaFull d hd ⊆ singleParamInterior d hd :=
  interior_maximal (singleOmegaFull_subset_singleNaturalParamSpace d hd)
    (isOpen_singleOmegaFull d hd)
/-- Symmetric matrix basis $\mathbf{E}^{(i,j)} = \frac{1}{2}(\mathbf{E}_{ij} + \mathbf{E}_{ji})$. -/
noncomputable def singleSymBasisMat (d : ℕ) (i j : Fin d) : SymMat d :=
  mkSymMat ((1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1))
    (Matrix.IsSymm.smul (by ext a b; simp only [Matrix.transpose_apply, Matrix.add_apply,
      Matrix.single_apply, and_comm]; ring) _)
private lemma inner_singleSymBasisMat (d : ℕ) (i j : Fin d) (w : E d) :
    ⟪w, (singleSymBasisMat d i j : Mat d).toEuclideanLin w⟫ = w i * w j := by
  have hsingle : ∀ a b : Fin d, ⟪w, (Matrix.single a b (1 : ℝ)).toEuclideanLin w⟫ = w a * w b := by
    intro a b; rw [inner_toEuclideanLin_eq_sum', Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b] <;> simp +contextual [eq_comm]
    · exact fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx.symm]
    · exact fun ha ↦ False.elim (ha (Finset.mem_univ a))
  rw [show (singleSymBasisMat d i j : Mat d) =
      (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1) from coe_mkSymMat _ _,
    map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_right,
    inner_add_right, hsingle i j, hsingle j i]; ring
/-- Gradient $\nabla_{\boldsymbol{\theta}} K_T$. -/
noncomputable def singleGradThetaCGF (d : ℕ) (hd : 1 ≤ d)
    (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦
    deriv (fun s ↦ singleCGF d hd (WithLp.toLp 2 (Function.update θ.ofLp j s)) M) (θ j)
@[simp] theorem singleGradThetaCGF_apply (d : ℕ) (hd : 1 ≤ d)
    (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) (j : Fin d) :
    singleGradThetaCGF d hd θ M j =
      deriv (fun s ↦ singleCGF d hd (WithLp.toLp 2 (Function.update θ.ofLp j s)) M) (θ j) := by
  rw [singleGradThetaCGF]
/-- Matrix gradient $\nabla_{\boldsymbol{\Theta}} K_T$. -/
noncomputable def singleGradMatCGF (d : ℕ) (hd : 1 ≤ d)
    (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ deriv (fun s : ℝ ↦ singleCGF d hd θ (M + s • singleSymBasisMat d i j)) 0
@[simp] theorem singleGradMatCGF_apply (d : ℕ) (hd : 1 ≤ d)
    (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) (i j : Fin d) :
    singleGradMatCGF d hd θ M i j =
      deriv (fun s : ℝ ↦ singleCGF d hd θ (M + s • singleSymBasisMat d i j)) 0 := by
  rw [singleGradMatCGF, Matrix.of_apply]
theorem singleGradMatCGF_isSymm (d : ℕ) (hd : 1 ≤ d)
    (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) : (singleGradMatCGF d hd θ M).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, singleGradMatCGF_apply]
  rw [show singleSymBasisMat d j i = singleSymBasisMat d i j from
    Subtype.ext (by simp only [singleSymBasisMat, coe_mkSymMat, add_comm])]
/-- Squared gradient norm $\|\nabla_{\boldsymbol{\omega}} K_T\|^2$. -/
noncomputable def singleCGFGradNormSq (d : ℕ) (hd : 1 ≤ d)
    (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) : ℝ :=
  ‖singleGradThetaCGF d hd θ M‖ ^ 2 +
    Matrix.trace (singleGradMatCGF d hd θ M * singleGradMatCGF d hd θ M)
theorem singleCGFGradNormSq_def (d : ℕ) (hd : 1 ≤ d)
    (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    singleCGFGradNormSq d hd θ M = ‖singleGradThetaCGF d hd θ M‖ ^ 2 +
      Matrix.trace (singleGradMatCGF d hd θ M * singleGradMatCGF d hd θ M) := by
  rw [singleCGFGradNormSq]
/-- Steepness at a boundary point $\boldsymbol{\omega}_0 \in \partial\Omega$. -/
def IsSingleSteepAt (d : ℕ) (hd : 1 ≤ d) (p0 : EuclideanSpace ℝ (Fin d) × SymMat d) : Prop :=
  Tendsto (fun p ↦ singleCGFGradNormSq d hd p.1 p.2)
    (nhdsWithin p0 (singleParamInterior d hd)) atTop
theorem isSingleSteepAt_def (d : ℕ) (hd : 1 ≤ d) (p0 : EuclideanSpace ℝ (Fin d) × SymMat d) :
    IsSingleSteepAt d hd p0 ↔ Tendsto (fun p ↦ singleCGFGradNormSq d hd p.1 p.2)
      (nhdsWithin p0 (singleParamInterior d hd)) atTop := Iff.rfl
/-- Steepness of the single-component truncated exponential family. -/
def IsSingleSteepExpFamily (d : ℕ) (hd : 1 ≤ d) : Prop :=
  ∀ p0 ∈ frontier (singleParamInterior d hd), IsSingleSteepAt d hd p0

/-! ### Differentiation Under the Integral Sign on $\mathcal{D}_1$ -/

private lemma hasDerivAt_log_integral_quad_pert {d : ℕ} (hd : 1 ≤ d) {θ : E d} {M : SymMat d}
    (hp : (θ, M) ∈ singleOmegaFull d hd) {q : E d → ℝ} (hq_cont : Continuous q)
    (hq_bound : ∀ w, |q w| ≤ 1 + ‖w‖ ^ 2) :
    HasDerivAt (fun s : ℝ ↦ Real.log (∫ w, Real.exp (natLinearForm d θ M w + s * q w)
        ∂(singleTruncLebesgue d hd)))
      ((∫ w, q w * Real.exp (natLinearForm d θ M w) ∂(singleTruncLebesgue d hd)) /
        singleLaplaceTransform d hd θ M) 0 := by
  let Id : SymMat d := mkSymMat 1 Matrix.isSymm_one
  have hcont : Continuous (fun r : ℝ ↦ M - r • Id) :=
    Continuous.subtype_mk (continuous_const.sub (continuous_id.smul continuous_const)) _
  have hopen : IsOpen {A : SymMat d | (A : Mat d).PosDef} :=
    Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin d) (𝕜 := ℝ)
  obtain ⟨r0, hr0_pos, hr0_ball⟩ := Metric.mem_nhds_iff.mp
    ((hcont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
      (by simpa using hopen.mem_nhds ((mem_singleOmegaFull_iff hd).mp hp)))
  let r : ℝ := r0 / 2; have hr_pos : 0 < r := half_pos hr0_pos
  have hr_mem : (M - r • Id : Mat d).PosDef := hr0_ball (by
    rw [Metric.mem_ball, dist_zero_right,
      Real.norm_of_nonneg hr_pos.le]; exact half_lt_self hr0_pos)
  let F : ℝ → E d → ℝ := fun s w ↦ Real.exp (natLinearForm d θ M w + s * q w)
  let F' : ℝ → E d → ℝ := fun s w ↦ q w * F s w
  let C : ℝ := (2 / r) * Real.exp r
  let bound : E d → ℝ := fun w ↦ C * Real.exp (natLinearForm d θ (M - r • Id) w)
  have hF_int : Integrable (F 0) (singleTruncLebesgue d hd) := by
    simpa [F] using (mem_singleNaturalParamSpace_iff hd).mp
      (singleOmegaFull_subset_singleNaturalParamSpace d hd hp)
  have hbound_int : Integrable bound (singleTruncLebesgue d hd) :=
    ((mem_singleNaturalParamSpace_iff hd (p := (θ, M - r • Id))).mp
      (singleOmegaFull_subset_singleNaturalParamSpace d hd
        ((mem_singleOmegaFull_iff hd (p := (θ, M - r • Id))).mpr hr_mem))).const_mul C
  have hMr : ∀ w : E d, natLinearForm d θ (M - r • Id) w = natLinearForm d θ M w + r * ‖w‖ ^ 2 :=
    fun w ↦ by
      rw [natLinearForm_def, natLinearForm_def,
        show ((M - r • Id : SymMat d) : Mat d) = (M : Mat d) - r • (1 : Mat d) from by
          change (M : Mat d) - r • (Id : Mat d) = _; simp [Id],
        map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
        inner_smul_right, show (1 : Mat d).toEuclideanLin w = w from by
          ext i; simp [Matrix.toEuclideanLin], real_inner_self_eq_norm_sq]; ring
  have h_bound : ∀ᵐ w ∂(singleTruncLebesgue d hd),
      ∀ s ∈ Metric.ball (0 : ℝ) (r / 2), ‖F' s w‖ ≤ bound w := Eventually.of_forall fun w s hs ↦ by
    have hs_abs : |s| < r / 2 := by simpa using Metric.mem_ball.mp hs
    have hsq : s * q w ≤ (r / 2) * (1 + ‖w‖ ^ 2) :=
      ((le_abs_self _).trans_eq (abs_mul _ _)).trans
        (mul_le_mul hs_abs.le (hq_bound w) (abs_nonneg _) (by positivity))
    have hlin : |q w| ≤ (2 / r) * Real.exp ((r / 2) * (1 + ‖w‖ ^ 2)) := by
      have hexp : (r / 2) * |q w| ≤ Real.exp ((r / 2) * (1 + ‖w‖ ^ 2)) :=
        (mul_le_mul_of_nonneg_left (hq_bound w) (by positivity)).trans
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
      calc |q w| = (2 / r) * ((r / 2) * |q w|) := by field_simp [hr_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
    dsimp only [F', bound, F, C]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), hMr w]
    calc |q w| * Real.exp (natLinearForm d θ M w + s * q w)
        ≤ ((2 / r) * Real.exp ((r / 2) * (1 + ‖w‖ ^ 2))) *
            Real.exp (natLinearForm d θ M w + (r / 2) * (1 + ‖w‖ ^ 2)) :=
          mul_le_mul hlin (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by positivity)
      _ = (2 / r) * Real.exp r * Real.exp (natLinearForm d θ M w + r * ‖w‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hderivL : HasDerivAt (fun s : ℝ ↦ ∫ w, F s w ∂(singleTruncLebesgue d hd))
      (∫ w, F' 0 w ∂(singleTruncLebesgue d hd)) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (Metric.ball_mem_nhds (0 : ℝ) (half_pos hr_pos))
      (Eventually.of_forall fun s ↦ (Real.continuous_exp.comp
        ((continuous_natLinearForm θ M).add (continuous_const.mul hq_cont))).aestronglyMeasurable)
      hF_int
      (hq_cont.mul (Real.continuous_exp.comp ((continuous_natLinearForm θ M).add
        ((continuous_const (y := (0 : ℝ))).mul hq_cont)))).aestronglyMeasurable
      h_bound hbound_int
      (Eventually.of_forall fun w s _ ↦ by
        have hlin : HasDerivAt (fun t ↦ natLinearForm d θ M w + t * q w) (q w) s := by
          simpa using ((hasDerivAt_id s).mul_const (q w)).const_add (natLinearForm d θ M w)
        convert hlin.exp using 1; dsimp only [F', F]; ring)).2
  have hL_pos := singleLaplaceTransform_pos_of_mem hd
    (singleOmegaFull_subset_singleNaturalParamSpace d hd hp)
  simpa [F', F, singleLaplaceTransform_def] using
    hderivL.log (by simpa [F, singleLaplaceTransform_def] using hL_pos.ne')
private lemma singleGradThetaCGF_of_mem_full {d : ℕ} (hd : 1 ≤ d) {θ : E d} {M : SymMat d}
    (hp : (θ, M) ∈ singleOmegaFull d hd) (j : Fin d) :
    singleGradThetaCGF d hd θ M j =
      (∫ w, w j * Real.exp (natLinearForm d θ M w) ∂(singleTruncLebesgue d hd)) /
        singleLaplaceTransform d hd θ M := by
  have hq : ∀ w : E d, |w j| ≤ 1 + ‖w‖ ^ 2 := fun w ↦ by
    have h1 : |w j| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
    nlinarith [sq_nonneg (‖w‖ - 1)]
  have hupd : ∀ s : ℝ, ∀ w : E d,
      natLinearForm d (WithLp.toLp 2 (Function.update θ.ofLp j (θ j + s))) M w =
        natLinearForm d θ M w + s * w j := fun s w ↦ by
    rw [natLinearForm_eq_sum, natLinearForm_eq_sum]
    have hsum : (∑ i : Fin d, (WithLp.toLp 2 (Function.update θ.ofLp j (θ j + s))) i * w i) =
        (∑ i : Fin d, θ i * w i) + s * w j := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ (fun i ↦ θ.ofLp i * w.ofLp i) (Finset.mem_univ j)]
      simp only [Function.update_self]
      rw [Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]; ring
    rw [hsum]; ring
  have hder := hasDerivAt_log_integral_quad_pert hd hp (q := fun w ↦ w j)
    (PiLp.continuous_apply 2 _ j) hq
  rw [← show (fun s : ℝ ↦ singleCGF d hd (WithLp.toLp 2 (Function.update θ.ofLp j (θ j + s))) M) =
      fun s ↦ Real.log (∫ w, Real.exp (natLinearForm d θ M w + s * w j) ∂(singleTruncLebesgue d hd))
      from funext fun s ↦ by
        rw [singleCGF_def, singleLaplaceTransform_def]; simp_rw [hupd s]] at hder
  have hcomp := HasDerivAt.comp (h := fun r : ℝ ↦ r - θ j) (θ j)
    (by rwa [← sub_self (θ j)] at hder) (by simpa using (hasDerivAt_id (θ j)).sub_const (θ j))
  rw [singleGradThetaCGF_apply, show (fun r : ℝ ↦ singleCGF d hd
      (WithLp.toLp 2 (Function.update θ.ofLp j r)) M) =
      (fun s ↦ singleCGF d hd (WithLp.toLp 2 (Function.update θ.ofLp j (θ j + s))) M) ∘
        fun r ↦ r - θ j from funext fun r ↦ by simp]
  simpa using hcomp.deriv
private lemma singleGradMatCGF_of_mem_full {d : ℕ} (hd : 1 ≤ d) {θ : E d} {M : SymMat d}
    (hp : (θ, M) ∈ singleOmegaFull d hd) (i j : Fin d) :
    singleGradMatCGF d hd θ M i j =
      -((∫ w, (w i * w j) * Real.exp (natLinearForm d θ M w) ∂(singleTruncLebesgue d hd)) /
        singleLaplaceTransform d hd θ M) := by
  have hq : ∀ w : E d, |-(w i * w j)| ≤ 1 + ‖w‖ ^ 2 := fun w ↦ by
    have hi : |w i| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
    have hj : |w j| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
    rw [abs_neg, abs_mul]; nlinarith [mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _),
      sq_nonneg ‖w‖]
  have hadd : ∀ s : ℝ, ∀ w : E d, natLinearForm d θ (M + s • singleSymBasisMat d i j) w =
      natLinearForm d θ M w + s * (-(w i * w j)) := fun s w ↦ by
    rw [natLinearForm_def, natLinearForm_def,
      show ((M + s • singleSymBasisMat d i j : SymMat d) : Mat d) =
        (M : Mat d) + s • (singleSymBasisMat d i j : Mat d) from rfl,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
      inner_smul_right, inner_singleSymBasisMat]; ring
  have hder := hasDerivAt_log_integral_quad_pert hd hp (q := fun w ↦ -(w i * w j))
    ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)).neg hq
  rw [singleGradMatCGF_apply, show (fun s : ℝ ↦ singleCGF d hd θ (M +
    s • singleSymBasisMat d i j)) =
      fun s ↦ Real.log (∫ w, Real.exp (natLinearForm d θ M w + s * (-(w i * w j)))
        ∂(singleTruncLebesgue d hd)) from funext fun s ↦ by
    rw [singleCGF_def, singleLaplaceTransform_def]; simp_rw [hadd s], hder.deriv]
  simp_rw [neg_mul, integral_neg, neg_div]

/-! ### Boundary Witness and Non-Steepness (Theorem 5.2) -/

/-- Boundary linear parameter $\boldsymbol{\theta}_0 = (-1, 0, \ldots, 0)'$. -/
noncomputable def singleNegOneVec (d : ℕ) (hd : 1 ≤ d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ if i = ⟨0, hd⟩ then (-1 : ℝ) else 0
@[simp] theorem singleNegOneVec_apply (d : ℕ) (hd : 1 ≤ d) (i : Fin d) :
    singleNegOneVec d hd i = if i = ⟨0, hd⟩ then (-1 : ℝ) else 0 := by rw [singleNegOneVec]
/-- Boundary quadratic parameter $\boldsymbol{\Theta}_0 = \mathrm{diag}(0, 1, \ldots, 1)$. -/
def singleBoundaryMat (d : ℕ) (hd : 1 ≤ d) : SymMat d :=
  mkSymMat (Matrix.diagonal fun i : Fin d ↦ if i = ⟨0, hd⟩ then (0 : ℝ) else 1)
    (Matrix.isSymm_diagonal _)
@[simp] theorem coe_singleBoundaryMat (d : ℕ) (hd : 1 ≤ d) :
    (singleBoundaryMat d hd : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal fun i : Fin d ↦ if i = ⟨0, hd⟩ then (0 : ℝ) else 1 := by
  rw [singleBoundaryMat, coe_mkSymMat]
/-- Approximating interior sequence $\boldsymbol{\Theta}_n =
\mathrm{diag}((n+1)^{-1}, 1, \ldots, 1) \in \mathcal{S}_d^{d \times d}$. -/
noncomputable def singleApproxMat (d : ℕ) (hd : 1 ≤ d) (n : ℕ) : SymMat d :=
  mkSymMat (Matrix.diagonal fun i : Fin d ↦ if i = ⟨0, hd⟩ then ((n : ℝ) + 1)⁻¹ else 1)
    (Matrix.isSymm_diagonal _)
@[simp] theorem coe_singleApproxMat (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    (singleApproxMat d hd n : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal fun i : Fin d ↦ if i = ⟨0, hd⟩ then ((n : ℝ) + 1)⁻¹ else 1 := by
  rw [singleApproxMat, coe_mkSymMat]
private noncomputable def singleOutsideMat (d : ℕ) (hd : 1 ≤ d) (n : ℕ) : SymMat d :=
  mkSymMat (Matrix.diagonal fun i : Fin d ↦ if i = ⟨0, hd⟩ then -((n : ℝ) + 1)⁻¹ else 1)
    (Matrix.isSymm_diagonal _)
/-- The approximating interior point $(\boldsymbol{\theta}_0, \boldsymbol{\Theta}_n)$ lies
in the full-rank stratum $\mathcal{D}_1$. -/
theorem singleApproxMat_mem_full (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    (singleNegOneVec d hd, singleApproxMat d hd n) ∈ singleOmegaFull d hd := by
  rw [mem_singleOmegaFull_iff, coe_singleApproxMat, Matrix.posDef_diagonal_iff]
  intro i; split_ifs <;> positivity
private lemma tendsto_diag_symMat {d : ℕ} (hd : 1 ≤ d) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (singleNegOneVec d hd,
      mkSymMat (Matrix.diagonal fun i : Fin d ↦ if i = ⟨0, hd⟩ then a n else 1)
        (Matrix.isSymm_diagonal _)))
      atTop (𝓝 (singleNegOneVec d hd, singleBoundaryMat d hd)) := by
  have hcont : Continuous (fun x : ℝ ↦
      mkSymMat (Matrix.diagonal fun i : Fin d ↦ if i = ⟨0, hd⟩ then x else 1)
        (Matrix.isSymm_diagonal _)) := by
    rw [continuous_induced_rng]
    simpa only [Function.comp_def, coe_mkSymMat] using
      Continuous.matrix_diagonal (continuous_pi fun i : Fin d ↦ by
        by_cases hi : i = ⟨0, hd⟩
        · simp only [hi, ↓reduceIte]; exact continuous_id
        · simp only [hi, ↓reduceIte]; exact continuous_const)
  have h0 : mkSymMat (Matrix.diagonal fun i : Fin d ↦ if i = ⟨0, hd⟩ then (0 : ℝ) else 1)
      (Matrix.isSymm_diagonal _) = singleBoundaryMat d hd := Subtype.ext (by simp)
  exact tendsto_const_nhds.prodMk_nhds (h0 ▸ (hcont.tendsto 0).comp ha)
private lemma tendsto_inv_add_one : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
private lemma tendsto_singleApproxMat (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ ↦ (singleNegOneVec d hd, singleApproxMat d hd n)) atTop
      (𝓝 (singleNegOneVec d hd, singleBoundaryMat d hd)) := by
  simpa only [singleApproxMat] using tendsto_diag_symMat hd _ tendsto_inv_add_one
/-- The boundary point $(\boldsymbol{\theta}_0, \boldsymbol{\Theta}_0)$ lies in
$\mathcal{D} \cap \partial \Omega$. -/
theorem mem_singleNaturalParamSpace_inter_frontier_singleParamInterior (d : ℕ) (hd : 1 ≤ d) :
    (singleNegOneVec d hd, singleBoundaryMat d hd) ∈
      singleNaturalParamSpace d hd ∩ frontier (singleParamInterior d hd) := by
  have hinr_ne : ∀ j : Fin (d - 1), singleBlockEquiv hd (Sum.inr j) ≠ ⟨0, hd⟩ := fun j h ↦ by
    have := congrArg Fin.val h; simp at this
  have hsub22 : subMat22 hd (singleBoundaryMat d hd) = 1 := by
    ext i j; simp only [subMat22_apply, coe_singleBoundaryMat, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, hinr_ne i]
    · have hne : singleBlockEquiv hd (Sum.inr i) ≠ singleBlockEquiv hd (Sum.inr j) :=
        fun h ↦ hij (Sum.inr.inj ((singleBlockEquiv hd).injective h))
      simp only [hij, hne, ↓reduceIte]
  have hsub12 : subMat12 hd (singleBoundaryMat d hd) = 0 := by ext i j; simp [subMat12_apply]
  have hsub11 : subMat11 hd (singleBoundaryMat d hd) = 0 := by ext i j; simp [subMat11_apply]
  have hmemD : (singleNegOneVec d hd, singleBoundaryMat d hd) ∈ singleNaturalParamSpace d hd := by
    rw [singleNaturalParamSpace_eq]
    refine Or.inl ((mem_singleOmegaZero_iff hd).mpr
      ⟨by rw [condTheta1_def, hsub12]; simp, hsub22 ▸ Matrix.PosDef.one,
        by rw [condMat11_def, hsub11, hsub12, Matrix.schurComplement_zero_left]; rfl⟩)
  have hmem_clos : (singleNegOneVec d hd, singleBoundaryMat d hd) ∈
      closure (singleParamInterior d hd) :=
    mem_closure_of_tendsto (tendsto_singleApproxMat d hd) (Eventually.of_forall fun n ↦
      singleOmegaFull_subset_singleParamInterior d hd (singleApproxMat_mem_full d hd n))
  have hnot_int : (singleNegOneVec d hd, singleBoundaryMat d hd) ∉ singleParamInterior d hd := by
    intro hint
    have hlim_out : Tendsto (fun n : ℕ ↦ (singleNegOneVec d hd, singleOutsideMat d hd n)) atTop
        (𝓝 (singleNegOneVec d hd, singleBoundaryMat d hd)) := by
      simpa only [singleOutsideMat] using
        tendsto_diag_symMat hd _ (by simpa using tendsto_inv_add_one.neg)
    obtain ⟨n, hn⟩ := (hlim_out.eventually (isOpen_interior.mem_nhds hint)).exists
    have hnD := interior_subset hn; rw [singleNaturalParamSpace_eq] at hnD
    have h12 : subMat12 hd (singleOutsideMat d hd n) = 0 := by
      ext i j; simp [subMat12_apply, singleOutsideMat]
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    rcases hnD with h0 | h1
    · have hc0 := ((mem_singleOmegaZero_iff hd).mp h0).2.2
      rw [condMat11_def, h12, Matrix.schurComplement_zero_left, subMat11_apply,
        singleOutsideMat, coe_mkSymMat, Matrix.diagonal_apply_eq] at hc0
      simp only [↓reduceIte] at hc0; linarith
    · rw [mem_singleOmegaFull_iff] at h1
      simp only [singleOutsideMat, coe_mkSymMat, Matrix.posDef_diagonal_iff] at h1
      have h0 := h1 ⟨0, hd⟩; simp only [↓reduceIte] at h0; linarith
  refine ⟨hmemD, hmem_clos, ?_⟩; rwa [singleParamInterior_def, interior_interior]

/-! ### Exact Coordinate Factorization and 1D DCT Limit -/

private lemma integral_prod_singleTruncLebesgue {d : ℕ} (hd : 1 ≤ d) (g : Fin d → ℝ → ℝ) :
    (∫ w, (∏ i : Fin d, g i (w i)) ∂(singleTruncLebesgue d hd)) =
      ∏ i : Fin d, ∫ x : ℝ, g i x
        ∂(volume.restrict (if i = ⟨0, hd⟩ then Ioi (0 : ℝ) else univ)) := by
  let s : Fin d → Set ℝ := fun i ↦ if i = ⟨0, hd⟩ then Ioi (0 : ℝ) else univ
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' Set.univ.pi s =
      singleTruncSet d hd := by
    ext w; simp only [mem_preimage, mem_univ_pi, mem_singleTruncSet_iff, s]
    change (∀ i : Fin d, w i ∈ if i = ⟨0, hd⟩ then Ioi (0 : ℝ) else univ) ↔ 0 < w ⟨0, hd⟩
    refine ⟨fun h ↦ by simpa using h ⟨0, hd⟩, fun hw i ↦ ?_⟩
    split_ifs with hi
    · subst hi; exact hw
    · trivial
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
      (singleTruncLebesgue d hd) (Measure.pi fun i : Fin d ↦ volume.restrict (s i)) := by
    have h0 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
      |>.restrict_preimage_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
        (Set.univ.pi s)
    rw [hpre, ← singleTruncLebesgue_def] at h0
    rwa [show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ))
      from rfl, Measure.restrict_pi_pi] at h0
  have heq := hmp.integral_comp' (g := fun x : Fin d → ℝ ↦ ∏ i : Fin d, g i (x i))
  change (∫ w, (∏ i : Fin d, g i (w i)) ∂(singleTruncLebesgue d hd)) = _ at heq
  rw [heq]; exact integral_fintype_prod_eq_prod g
private lemma integral_exp_neg_sq_one : ∫ x : ℝ, Real.exp (-x ^ 2) = Real.sqrt Real.pi := by
  simpa using integral_gaussian (1 : ℝ)
private lemma integral_mul_exp_neg_sq_zero : ∫ x : ℝ, x * Real.exp (-x ^ 2) = 0 := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x : ℝ ↦ x * Real.exp (-x ^ 2))
  rw [show (fun x : ℝ ↦ (-x) * Real.exp (-(-x) ^ 2)) = fun x ↦ -(x * Real.exp (-x ^ 2)) from
    funext fun x ↦ by ring_nf, integral_neg] at h; linarith
private lemma integral_sq_mul_exp_neg_sq :
    ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 := by
  let F : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * x * Real.exp (-x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt F
      (x ^ 2 * Real.exp (-x ^ 2) - (1 / 2 : ℝ) * Real.exp (-x ^ 2)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t) (-(1 / 2 : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(1 / 2 : ℝ))
    have h2 : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-(2 * x)) x := by
      convert (hasDerivAt_pow 2 x).neg using 1; ring
    convert h1.mul h2.exp using 1; ring
  have hg : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-x ^ 2)) volume := by
    refine ((integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul 2).mono'
      (((continuous_pow 2).mul (Real.continuous_exp.comp
        (continuous_pow 2).neg)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_nonneg _))]
    have hle := (le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp ((1 / 2 : ℝ) * x ^ 2))
    calc x ^ 2 * Real.exp (-x ^ 2) = 2 * ((1 / 2 : ℝ) * x ^ 2) * Real.exp (-x ^ 2) := by ring
      _ ≤ 2 * Real.exp ((1 / 2 : ℝ) * x ^ 2) * Real.exp (-x ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle zero_le_two) (Real.exp_nonneg _)
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (b := 1) zero_lt_one)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith),
        abs_of_nonneg (Real.exp_nonneg _), Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by linarith)
    simpa [F, mul_assoc] using h1.const_mul (-(1 / 2 : ℝ))
  have h0 := integral_of_hasDerivAt_of_tendsto hderiv (hsq.sub (hg.const_mul (1 / 2 : ℝ)))
    (by simpa [Function.comp_def, F] using (htop.comp tendsto_neg_atBot_atTop).neg) htop
  rw [integral_sub hsq (hg.const_mul (1 / 2 : ℝ)), integral_const_mul,
    integral_exp_neg_sq_one, sub_zero] at h0; linarith
private noncomputable def momentI (k n : ℕ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-x - ((n : ℝ) + 1)⁻¹ * x ^ 2)
private lemma natLinearForm_approx_eq_prod {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (w : E d) :
    Real.exp (natLinearForm d (singleNegOneVec d hd) (singleApproxMat d hd n) w) =
      ∏ i : Fin d, if i = ⟨0, hd⟩ then Real.exp (-w i - ((n : ℝ) + 1)⁻¹ * w i ^ 2)
        else Real.exp (-w i ^ 2) := by
  rw [show (∏ i : Fin d, if i = ⟨0, hd⟩ then Real.exp (-w i - ((n : ℝ) + 1)⁻¹ * w i ^ 2)
      else Real.exp (-w i ^ 2)) = Real.exp (∑ i : Fin d, if i = ⟨0, hd⟩ then
        -w i - ((n : ℝ) + 1)⁻¹ * w i ^ 2 else -w i ^ 2) by
      rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> rfl,
    natLinearForm_eq_sum]; congr 1
  have hlin : (∑ i : Fin d, singleNegOneVec d hd i * w i) = -w ⟨0, hd⟩ := by
    rw [Finset.sum_eq_single ⟨0, hd⟩] <;> simp +contextual
  have hquad : (∑ i, ∑ j, (singleApproxMat d hd n : Mat d) i j * w i * w j) =
      ∑ i : Fin d, (if i = ⟨0, hd⟩ then ((n : ℝ) + 1)⁻¹ else 1) * w i ^ 2 := by
    simp_rw [coe_singleApproxMat]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq]; ring
    · exact fun j _ hji ↦ by simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  have h1 : (∑ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d),
      (if i = ⟨0, hd⟩ then ((n : ℝ) + 1)⁻¹ else 1) * w i ^ 2) =
      ∑ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), w i ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  have h2 : (∑ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d),
      if i = ⟨0, hd⟩ then -w i - ((n : ℝ) + 1)⁻¹ * w i ^ 2 else -w i ^ 2) =
      -(∑ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), w i ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  rw [hlin, hquad, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d)),
    ← Finset.add_sum_erase Finset.univ (fun i : Fin d ↦ if i = ⟨0, hd⟩ then _ else _)
      (Finset.mem_univ (⟨0, hd⟩ : Fin d))]
  simp only [↓reduceIte]; rw [h1, h2]; ring
private lemma momentI_zero_pos (n : ℕ) : 0 < momentI 0 n := by
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-x - ((n : ℝ) + 1)⁻¹ * x ^ 2)) (Ioi 0) :=
    (integrableOn_Ioi_exp_mul (a := -1) (by norm_num)).mono'
      (Real.continuous_exp.comp
        (continuous_id.neg.sub (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        have : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ * x ^ 2 := by positivity
        exact Real.exp_le_exp.mpr (by linarith)))
  have hne : (∫ x in Ioi (0 : ℝ), Real.exp (-x - ((n : ℝ) + 1)⁻¹ * x ^ 2)) ≠ 0 := fun h0 ↦ by
    have : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨fun hz ↦ by
      rw [Measure.restrict_eq_zero] at hz
      exact isOpen_Ioi.measure_ne_zero volume nonempty_Ioi hz⟩
    obtain ⟨x, hx⟩ :=
      ((integral_eq_zero_iff_of_nonneg (fun x ↦ Real.exp_nonneg _) hint).mp h0).exists
    exact (Real.exp_pos _).ne' hx
  simpa [momentI] using lt_of_le_of_ne (integral_nonneg fun x ↦ Real.exp_nonneg _) (Ne.symm hne)
private lemma singleTrunc_ratio_coord {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (j : Fin d) (p : ℝ → ℝ) :
    (∫ w, p (w j) * Real.exp (natLinearForm d (singleNegOneVec d hd) (singleApproxMat d hd n) w)
        ∂(singleTruncLebesgue d hd)) /
      singleLaplaceTransform d hd (singleNegOneVec d hd) (singleApproxMat d hd n) =
    if j = ⟨0, hd⟩ then
      (∫ x in Ioi (0 : ℝ), p x * Real.exp (-x - ((n : ℝ) + 1)⁻¹ * x ^ 2)) / momentI 0 n
    else (∫ x : ℝ, p x * Real.exp (-x ^ 2)) / Real.sqrt Real.pi := by
  let g0 : Fin d → ℝ → ℝ := fun i x ↦
    if i = ⟨0, hd⟩ then Real.exp (-x - ((n : ℝ) + 1)⁻¹ * x ^ 2) else Real.exp (-x ^ 2)
  let gj : Fin d → ℝ → ℝ := fun i x ↦ (if i = j then p x else 1) * g0 i x
  let μ : Fin d → Measure ℝ := fun i ↦ volume.restrict (if i = ⟨0, hd⟩ then Ioi (0 : ℝ) else univ)
  have hnum : (∫ w, p (w j) *
      Real.exp (natLinearForm d (singleNegOneVec d hd) (singleApproxMat d hd n) w)
      ∂(singleTruncLebesgue d hd)) = ∏ i : Fin d, ∫ x : ℝ, gj i x ∂μ i := by
    simp_rw [show ∀ w : E d,
        p (w j) * Real.exp (natLinearForm d (singleNegOneVec d hd) (singleApproxMat d hd n) w) =
          ∏ i : Fin d, gj i (w i) from fun w ↦ by
      rw [natLinearForm_approx_eq_prod hd n w, Finset.prod_mul_distrib]
      congr 1; rw [Finset.prod_eq_single j] <;> simp +contextual]
    exact integral_prod_singleTruncLebesgue hd gj
  have hden : singleLaplaceTransform d hd (singleNegOneVec d hd) (singleApproxMat d hd n) =
      ∏ i : Fin d, ∫ x : ℝ, g0 i x ∂μ i := by
    rw [singleLaplaceTransform_def]; simp_rw [natLinearForm_approx_eq_prod hd n]
    exact integral_prod_singleTruncLebesgue hd g0
  have hpeq : (∏ i ∈ Finset.univ.erase j, ∫ x, gj i x ∂μ i) =
      ∏ i ∈ Finset.univ.erase j, ∫ x, g0 i x ∂μ i :=
    Finset.prod_congr rfl fun i hi ↦ by simp [gj, Finset.ne_of_mem_erase hi]
  rw [hnum, hden, ← Finset.mul_prod_erase Finset.univ (fun i ↦ ∫ x, gj i x ∂μ i)
    (Finset.mem_univ j), ← Finset.mul_prod_erase Finset.univ (fun i ↦ ∫ x, g0 i x ∂μ i)
    (Finset.mem_univ j), hpeq]
  have hpos_i : ∀ i : Fin d, (∫ x, g0 i x ∂μ i) ≠ 0 := fun i ↦ by
    by_cases hi : i = ⟨0, hd⟩
    · subst hi; simpa [g0, μ, momentI] using (momentI_zero_pos n).ne'
    · simp only [g0, μ, hi, ↓reduceIte, Measure.restrict_univ, integral_exp_neg_sq_one]
      exact (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hpos_i i)]
  by_cases hj : j = ⟨0, hd⟩
  · subst hj; simp [gj, g0, μ, momentI]
  · simp [gj, g0, μ, hj, Measure.restrict_univ, integral_exp_neg_sq_one]
private lemma singleCGFGradNormSq_approx_eq (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    singleCGFGradNormSq d hd (singleNegOneVec d hd) (singleApproxMat d hd n) =
      (momentI 1 n / momentI 0 n) ^ 2 + (momentI 2 n / momentI 0 n) ^ 2 + ((d : ℝ) - 1) / 4 := by
  let θ0 := singleNegOneVec d hd; let Mn := singleApproxMat d hd n
  have hfull : (θ0, Mn) ∈ singleOmegaFull d hd := singleApproxMat_mem_full d hd n
  have hgradθ : ∀ j : Fin d, singleGradThetaCGF d hd θ0 Mn j =
      if j = ⟨0, hd⟩ then momentI 1 n / momentI 0 n else 0 := fun j ↦ by
    rw [singleGradThetaCGF_of_mem_full hd hfull j, singleTrunc_ratio_coord hd n j (fun x ↦ x)]
    split_ifs <;> simp [momentI, integral_mul_exp_neg_sq_zero]
  have hgradM : ∀ i j : Fin d, singleGradMatCGF d hd θ0 Mn i j =
      if i = j then if i = ⟨0, hd⟩ then -(momentI 2 n / momentI 0 n) else -(1 / 2 : ℝ) else 0 := by
    intro i j; rw [singleGradMatCGF_of_mem_full hd hfull i j]
    by_cases hij : i = j
    · subst hij
      rw [show (fun w : E d ↦ (w i * w i) * Real.exp (natLinearForm d θ0 Mn w)) =
          fun w ↦ (w i) ^ 2 * Real.exp (natLinearForm d θ0 Mn w) from funext fun w ↦ by ring,
        singleTrunc_ratio_coord hd n i (fun x ↦ x ^ 2)]; simp only [↓reduceIte]
      by_cases hi : i = ⟨0, hd⟩
      · simp [hi, momentI]
      · simp only [hi, ↓reduceIte, integral_sq_mul_exp_neg_sq]
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    · simp only [hij, ↓reduceIte]
      let g0 : Fin d → ℝ → ℝ := fun k x ↦
        if k = ⟨0, hd⟩ then Real.exp (-x - ((n : ℝ) + 1)⁻¹ * x ^ 2) else Real.exp (-x ^ 2)
      let gij : Fin d → ℝ → ℝ :=
        fun k x ↦ (if k = i then x else 1) * (if k = j then x else 1) * g0 k x
      simp_rw [show ∀ w : E d, (w i * w j) * Real.exp (natLinearForm d θ0 Mn w) =
          ∏ k : Fin d, gij k (w k) from fun w ↦ by
        rw [natLinearForm_approx_eq_prod hd n w, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          show (∏ k : Fin d, if k = i then w k else 1) = w i by
            rw [Finset.prod_eq_single i] <;> simp +contextual,
          show (∏ k : Fin d, if k = j then w k else 1) = w j by
            rw [Finset.prod_eq_single j] <;> simp +contextual]]
      rw [integral_prod_singleTruncLebesgue hd gij]
      have hzero : ∃ k : Fin d, (∫ x : ℝ, gij k x
          ∂(volume.restrict (if k = ⟨0, hd⟩ then Ioi (0 : ℝ) else univ))) = 0 := by
        by_cases hi0 : i = ⟨0, hd⟩
        · exact ⟨j, by simp [gij, g0, show j ≠ ⟨0, hd⟩ from fun h ↦ hij (hi0.trans h.symm),
            Ne.symm hij, Measure.restrict_univ, integral_mul_exp_neg_sq_zero]⟩
        · exact ⟨i, by simp [gij, g0, hi0, hij, Measure.restrict_univ,
            integral_mul_exp_neg_sq_zero]⟩
      obtain ⟨k, hk⟩ := hzero; rw [Finset.prod_eq_zero (Finset.mem_univ k) hk, zero_div, neg_zero]
  rw [singleCGFGradNormSq_def]
  have hnormθ : ‖singleGradThetaCGF d hd θ0 Mn‖ ^ 2 = (momentI 1 n / momentI 0 n) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · rw [hgradθ ⟨0, hd⟩, Real.norm_eq_abs, sq_abs]; simp
    · exact fun j _ hj ↦ by rw [hgradθ j]; simp [hj]
    · exact fun h0 ↦ False.elim (h0 (Finset.mem_univ _))
  have htr : Matrix.trace (singleGradMatCGF d hd θ0 Mn * singleGradMatCGF d hd θ0 Mn) =
      (momentI 2 n / momentI 0 n) ^ 2 + ((d : ℝ) - 1) / 4 := by
    rw [Matrix.trace]
    have hdiag : ∀ i : Fin d,
        (singleGradMatCGF d hd θ0 Mn * singleGradMatCGF d hd θ0 Mn) i i =
          if i = ⟨0, hd⟩ then (momentI 2 n / momentI 0 n) ^ 2 else (1 / 4 : ℝ) := fun i ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [hgradM i i]; simp only [↓reduceIte]; split_ifs <;> ring
      · exact fun j _ hji ↦ by rw [hgradM i j]; simp [Ne.symm hji]
      · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
    simp_rw [Matrix.diag_apply, hdiag]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d))]
    simp only [↓reduceIte]
    have hrest : (∑ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d),
        if i = ⟨0, hd⟩ then (momentI 2 n / momentI 0 n) ^ 2 else (1 / 4 : ℝ)) =
        ∑ _i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), (1 / 4 : ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]; ring
  rw [hnormθ, htr]; ring
private lemma tendsto_momentI (k : ℕ)
    (hk : IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-x)) (Ioi 0)) :
    Tendsto (fun n : ℕ ↦ momentI k n) atTop (𝓝 (∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-x))) := by
  refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ x ^ k * Real.exp (-x))
    (fun n ↦ ((continuous_pow k).mul (Real.continuous_exp.comp
      (continuous_id.neg.sub (continuous_const.mul (continuous_pow 2))))).aestronglyMeasurable)
    hk (fun n ↦ (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ by
      have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx0 k) (Real.exp_nonneg _))]
      have : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ * x ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg hx0 k)))
    (Eventually.of_forall fun x ↦ ?_)
  have hsub : Tendsto (fun n : ℕ ↦ -x - ((n : ℝ) + 1)⁻¹ * x ^ 2) atTop (𝓝 (-x)) := by
    simpa using (tendsto_const_nhds (x := -x)).sub (tendsto_inv_add_one.mul_const (x ^ 2))
  exact ((Real.continuous_exp.tendsto (-x)).comp hsub).const_mul (x ^ k)
/-- Theorem 5.2 gradient limit: along $(\boldsymbol{\theta}_0, \boldsymbol{\Theta}_n)$,
$\|\nabla_{\boldsymbol{\omega}} K_T\|^2 \to 5 + \frac{d - 1}{4} < \infty$. -/
theorem tendsto_singleCGFGradNormSq (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ ↦ singleCGFGradNormSq d hd (singleNegOneVec d hd) (singleApproxMat d hd n))
      atTop (𝓝 (5 + ((d : ℝ) - 1) / 4)) := by
  have hI0 : Tendsto (fun n ↦ momentI 0 n) atTop (𝓝 1) := by
    have h := tendsto_momentI 0 (by simpa using integrableOn_Ioi_exp_mul (a := -1) (by norm_num))
    rwa [show (∫ x in Ioi (0 : ℝ), x ^ 0 * Real.exp (-x)) = 1 by
      simpa using setIntegral_Ioi_exp_mul (a := -1) (by norm_num)] at h
  have hI1 : Tendsto (fun n ↦ momentI 1 n) atTop (𝓝 1) := by
    have h := tendsto_momentI 1
      (by simpa using integrableOn_Ioi_mul_exp_mul (a := -1) (by norm_num))
    rwa [show (∫ x in Ioi (0 : ℝ), x ^ 1 * Real.exp (-x)) = 1 by
      simpa using setIntegral_Ioi_mul_exp_mul (a := -1) (by norm_num)] at h
  have hI2 : Tendsto (fun n ↦ momentI 2 n) atTop (𝓝 2) := by
    have h := tendsto_momentI 2
      (by simpa using integrableOn_Ioi_sq_mul_exp_mul (a := -1) (by norm_num))
    rwa [show (∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-x)) = 2 by
      simpa using setIntegral_Ioi_sq_mul_exp_mul (a := -1) (by norm_num)] at h
  simp_rw [singleCGFGradNormSq_approx_eq d hd]
  rw [show (5 + ((d : ℝ) - 1) / 4 : ℝ) = (1 / 1) ^ 2 + (2 / 1) ^ 2 + ((d : ℝ) - 1) / 4 by norm_num]
  exact (((hI1.div hI0 one_ne_zero).pow 2).add
    ((hI2.div hI0 one_ne_zero).pow 2)).add tendsto_const_nhds
private lemma not_isSingleSteepAt_of_seq {d : ℕ} {hd : 1 ≤ d} {p0 : E d × SymMat d}
    {p_seq : ℕ → E d × SymMat d} (hp_mem : ∀ n, p_seq n ∈ singleParamInterior d hd)
    (hp_lim : Tendsto p_seq atTop (𝓝 p0)) {L : ℝ}
    (hgrad : Tendsto (fun n ↦ singleCGFGradNormSq d hd (p_seq n).1 (p_seq n).2) atTop (𝓝 L)) :
    ¬ IsSingleSteepAt d hd p0 := fun hsteep ↦
  not_tendsto_atTop_of_tendsto_nhds hgrad (hsteep.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_lim
      (Eventually.of_forall hp_mem)))
/-- Pointwise failure of steepness at $(\boldsymbol{\theta}_0, \boldsymbol{\Theta}_0) \in
\partial \Omega$. -/
theorem not_isSingleSteepAt_boundary (d : ℕ) (hd : 1 ≤ d) :
    ¬ IsSingleSteepAt d hd (singleNegOneVec d hd, singleBoundaryMat d hd) :=
  not_isSingleSteepAt_of_seq
    (fun n ↦ singleOmegaFull_subset_singleParamInterior d hd (singleApproxMat_mem_full d hd n))
    (tendsto_singleApproxMat d hd) (tendsto_singleCGFGradNormSq d hd)
/-- Theorem 5.2: for every dimension $d \ge 1$, the
single-component truncated multivariate normal exponential family is not steep. -/
theorem not_isSingleSteepExpFamily {d : ℕ} (hd : 1 ≤ d) : ¬ IsSingleSteepExpFamily d hd :=
  fun hsteep ↦ not_isSingleSteepAt_boundary d hd
    (hsteep _ (mem_singleNaturalParamSpace_inter_frontier_singleParamInterior d hd).2)
/-- Concrete $d = 2$ non-vacuity witness inhabiting $\mathcal{D}_0$, $\mathcal{D}_1$, and
non-steepness of the single-component truncated bivariate normal exponential family. -/
theorem single_trunc_witness_d2 :
    (singleNegOneVec 2 (by norm_num), singleBoundaryMat 2 (by norm_num)) ∈
        singleOmegaZero 2 (by norm_num) ∧
      (singleNegOneVec 2 (by norm_num), singleApproxMat 2 (by norm_num) 0) ∈
        singleOmegaFull 2 (by norm_num) ∧
      ¬ IsSingleSteepExpFamily 2 (by norm_num) := by
  refine ⟨?_, singleApproxMat_mem_full 2 (by norm_num) 0, not_isSingleSteepExpFamily (by norm_num)⟩
  have hmem := (mem_singleNaturalParamSpace_inter_frontier_singleParamInterior 2 (by norm_num)).1
  rw [singleNaturalParamSpace_eq] at hmem; rcases hmem with h0 | h1
  · exact h0
  · exfalso; rw [mem_singleOmegaFull_iff, coe_singleBoundaryMat, Matrix.posDef_diagonal_iff] at h1
    have := h1 ⟨0, by norm_num⟩; simp at this

/-! ### Section 7.4 `v3` Proof-Body Discrepancy Witnesses -/

/-- Erratum witness for `arXiv:2303.10287v3`
(`truncated_multivariate_normal_TEST_v6.tex:1229`, proof of `\label{thm_single_comp_non_steep}`):
the approximating parameter pair $(\boldsymbol{\theta}_0, \boldsymbol{\Theta}_n)$ lies in
$\mathcal{D}_1$ (`singleOmegaFull`), not in the degenerate stratum $\mathcal{D}_0$
(`singleOmegaZero`). -/
theorem singleApproxMat_notMem_singleOmegaZero (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    (singleNegOneVec d hd, singleApproxMat d hd n) ∉ singleOmegaZero d hd := by
  intro h0
  have h1 := singleApproxMat_mem_full d hd n
  rw [mem_singleOmegaFull_iff, posDef_iff_subMat22_posDef_and_condMat11_pos hd] at h1
  have hc0 := ((mem_singleOmegaZero_iff hd).mp h0).2.2
  linarith [h1.2]

/-- Erratum witness for `arXiv:2303.10287v3`
(`truncated_multivariate_normal_TEST_v6.tex:1229`, proof of `\label{thm_single_comp_non_steep}`):
the boundary stratum $\mathcal{D}_0$ (`singleOmegaZero`) is not open in any dimension
$d \ge 1$, since $(\boldsymbol{\theta}_0, \boldsymbol{\Theta}_0) \in \mathcal{D}_0$ lies in
$\partial\Omega$ outside $\mathrm{Int}(\mathcal{D})$. -/
theorem not_isOpen_singleOmegaZero (d : ℕ) (hd : 1 ≤ d) :
    ¬ IsOpen (singleOmegaZero d hd) := by
  intro hopen
  have hmem := mem_singleNaturalParamSpace_inter_frontier_singleParamInterior d hd
  have h0 : (singleNegOneVec d hd, singleBoundaryMat d hd) ∈ singleOmegaZero d hd := by
    have hD := hmem.1
    rw [singleNaturalParamSpace_eq] at hD
    rcases hD with h0 | h1
    · exact h0
    · exfalso
      rw [mem_singleOmegaFull_iff, coe_singleBoundaryMat, Matrix.posDef_diagonal_iff] at h1
      have hdiag := h1 ⟨0, hd⟩
      simp at hdiag
  have hsub : singleOmegaZero d hd ⊆ singleNaturalParamSpace d hd := fun _ hp ↦ by
    rw [singleNaturalParamSpace_eq]; exact Or.inl hp
  have hint : (singleNegOneVec d hd, singleBoundaryMat d hd) ∈
      interior (singleNaturalParamSpace d hd) :=
    interior_maximal hsub hopen h0
  exact hmem.2.2 (by simpa [singleParamInterior_def] using hint)

/-- Erratum witness for `arXiv:2303.10287v3`
(`truncated_multivariate_normal_TEST_v6.tex:1255`, proof of `\label{thm_single_comp_non_steep}`):
for $\theta_{0,1} = -2 < 0$,
$(\int_0^\infty t_1 e^{\theta_{0,1} t_1}\,dt_1) / (\int_0^\infty e^{\theta_{0,1} t_1}\,dt_1) =
-\theta_{0,1}^{-1} = \frac{1}{2}$, whereas the `v3` proof body omits the minus sign and writes
$\theta_{0,1}^{-1} = -\frac{1}{2}$. -/
theorem erratum_single_gradTheta1_sign_d2_v3 :
    (∫ t₁ in Ioi (0 : ℝ), t₁ * Real.exp (-2 * t₁)) /
        (∫ t₁ in Ioi (0 : ℝ), Real.exp (-2 * t₁)) = 1 / 2 ∧
      (1 / 2 : ℝ) ≠ (-2 : ℝ)⁻¹ := by
  rw [setIntegral_Ioi_mul_exp_mul (by norm_num), setIntegral_Ioi_exp_mul (by norm_num)]
  norm_num

/-- Erratum witness for `arXiv:2303.10287v3` (`\label{eq_tr_M}`,
`truncated_multivariate_normal_TEST_v6.tex:1362`): for $d = 2$, $\theta_{0,1} = -2$, and
$\boldsymbol{\Theta}_{0,22} = \mathbf{I}_1$, the trace integral evaluates to
$-(2\theta_{0,1}^{-3} + \frac{1}{2}\mathrm{tr}(\boldsymbol{\Theta}_{0,22}^{-1})\theta_{0,1}^{-1})
= \frac{1}{2}$, whereas `\label{eq_tr_M}` writes $\theta_{0,1}$ instead of $\theta_{0,1}^{-1}$ in
the second term. -/
theorem erratum_eq_tr_M_d2_v3 :
    (∫ t₁ in Ioi (0 : ℝ),
        (t₁ ^ 2 + (1 / 2 : ℝ) * Matrix.trace ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)) *
          Real.exp (-2 * t₁)) = 1 / 2 ∧
      (1 / 2 : ℝ) ≠
        -(2 * (-2 : ℝ) ^ (-3 : ℤ) +
          (1 / 2 : ℝ) * Matrix.trace ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹) * (-2 : ℝ)) := by
  have htr : Matrix.trace ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹) = 1 := by simp
  rw [htr, mul_one]
  have heq :
      (fun t₁ : ℝ ↦ (t₁ ^ 2 + (1 / 2 : ℝ)) * Real.exp (-2 * t₁)) =
        fun t₁ : ℝ ↦ t₁ ^ 2 * Real.exp (-2 * t₁) + (1 / 2 : ℝ) * Real.exp (-2 * t₁) :=
    funext fun t₁ ↦ by ring
  rw [heq, integral_add (integrableOn_Ioi_sq_mul_exp_mul (by norm_num))
      ((integrableOn_Ioi_exp_mul (by norm_num)).const_mul _),
    integral_const_mul, setIntegral_Ioi_sq_mul_exp_mul (by norm_num),
    setIntegral_Ioi_exp_mul (by norm_num)]
  norm_num

end Papers.arxiv_2303_10287
