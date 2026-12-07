module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Veviurko, Wendelin Böhmer, Mathijs
   de Weerdt, "You Shall Pass: Dealing with the Zero-Gradient Problem in Predict and Optimize
   for Convex Optimization", arXiv:2307.16304 (v2), https://arxiv.org/abs/2307.16304. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2307_16304.QPApproximation
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local Smoothing, Exact Jacobian, and Smoothed Training Dynamics

This module formalizes the local smoothing ball construction, its closed-form projection solution
and exact Fréchet derivative, the curved-boundary unit-disk counterexample to the tangential
eigenvalue claim, the non-decreasing task performance theorem for smoothed updates on general
closed convex feasible sets, projection distance regularization, and the complete smoothed
Predict-and-Optimize parameter update step from Sections 3.3 and 3.4 and Appendix A of Grigorii
Veviurko, Wendelin Böhmer, and Mathijs de Weerdt, *You Shall Pass: Dealing with the Zero-Gradient
Problem in Predict and Optimize for Convex Optimization* (`arXiv:2307.16304v2`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16304.isLocalSmoothedSolution_localSmoothedSolution`,
  `Papers.arxiv_2307_16304.unique_isLocalSmoothedSolution`,
  `Papers.arxiv_2307_16304.localSmoothedSolution_self`,
  `Papers.arxiv_2307_16304.smoothedOrthProj`,
  `Papers.arxiv_2307_16304.adjoint_smoothedOrthProj`,
  `Papers.arxiv_2307_16304.hasFDerivAt_localSmoothedSolution`,
  `Papers.arxiv_2307_16304.hasFDerivAt_localSmoothedSolution_self`,
  `Papers.arxiv_2307_16304.fderiv_localSmoothedSolution_eq`,
  `Papers.arxiv_2307_16304.fderiv_localSmoothedSolution_apply_internalGrad`,
  `Papers.arxiv_2307_16304.fderiv_localSmoothedSolution_apply_of_orth`,
  `Papers.arxiv_2307_16304.fderiv_localSmoothedSolution_apply_ne_self_of_orth`,
  `Papers.arxiv_2307_16304.tendsto_localSmoothedScale_atTop_one`,
  `Papers.arxiv_2307_16304.ker_fderiv_localSmoothedSolution_eq_span`: closed-form optimality,
  consistency $x^\ast_r(\hat{w}) = \hat{x}$, self-adjoint orthogonal projection $P_{e_1^\perp}$,
  exact Fréchet derivative
  $\nabla_{\hat{w}} x^\ast_r(\hat{w}) = \frac{r}{r + \|\hat{w} - \hat{x}\|_2} P_{e_1^\perp}$
  (and the identity when $\hat{w} = \hat{x}$), strict contraction of tangential eigenvalues for
  finite $r > 0$, and one-dimensional null space
  $\mathbb{R} \cdot \nabla_x f_{\mathrm{QP}}(\hat{x}, \hat{w})$.
* `Papers.arxiv_2307_16304.unitDiskConstraint`,
  `Papers.arxiv_2307_16304.not_fderiv_qpSolution_eq_id_on_orth_unitDisk`: curved-boundary
  counterexample on the closed unit disk satisfying all standing assumptions while scaling
  tangential derivatives of the Euclidean projection by $\frac{1}{2} \neq 1$.
* `Papers.arxiv_2307_16304.fderiv_trueObjective_qpSolution_apply_smoothedUpdate`,
  `Papers.arxiv_2307_16304.eventually_trueObjective_qpSolution_ge_of_smoothedUpdate`,
  `Papers.arxiv_2307_16304.eventually_trueObjective_qpSolution_ge_of_localSmoothed`:
  exact first-order improvement rate for affine constraints and general closed-convex
  non-decreasing task performance guarantee
  $f(x^\ast_{\mathrm{QP}}(\hat{w} + t \Delta\hat{w}), w) \ge f(x^\ast_{\mathrm{QP}}(\hat{w}), w)$
  for small $t > 0$ under both the scaled orthogonal projection update and the exact locally
  smoothed Jacobian adjoint update.
* `Papers.arxiv_2307_16304.hasGradientAt_projDistPenalty`,
  `Papers.arxiv_2307_16304.regPerturbation`,
  `Papers.arxiv_2307_16304.inner_smoothedOrthProj_regPerturbation_eq_zero`,
  `Papers.arxiv_2307_16304.smoothedTrainingStep`,
  `Papers.arxiv_2307_16304.not_inner_unsquared_proj_eq_zero`: projection distance regularization
  gradient, orthogonality between smoothed task updates and regularization updates, the complete
  parameter update step, and a witness that omitting the square on $\|e_1\|_2$ breaks
  orthogonality.

## Source correspondence

* Section 3.3 (Definition 3.10, Property 3.11 `\label{property:smooth-jacobian}`, Theorem 3.12
  `\label{theorem:smooth-update}`, Appendix A Proof of Theorem 3.12):
  `isLocalSmoothedSolution_localSmoothedSolution`, `localSmoothedSolution_self`,
  `smoothedOrthProj`, `adjoint_smoothedOrthProj`, `hasFDerivAt_localSmoothedSolution`,
  `hasFDerivAt_localSmoothedSolution_self`, `fderiv_localSmoothedSolution_apply_ne_self_of_orth`,
  `ker_fderiv_localSmoothedSolution_eq_span`, `not_fderiv_qpSolution_eq_id_on_orth_unitDisk`,
  `fderiv_trueObjective_qpSolution_apply_smoothedUpdate`,
  `eventually_trueObjective_qpSolution_ge_of_smoothedUpdate`,
  `eventually_trueObjective_qpSolution_ge_of_localSmoothed`.
* Section 3.4 (`\label{eq:reg}`, Algorithm 1 `\label{alg:training}`):
  `hasGradientAt_projDistPenalty`, `regPerturbation`,
  `inner_smoothedOrthProj_regPerturbation_eq_zero`, `smoothedTrainingStep`,
  `not_inner_unsquared_proj_eq_zero`.

## Formalization Notes

1. **Curvature scaling in the QP and locally smoothed Jacobians along tangential directions**:
   When the active boundary has nonzero curvature, tangential eigenvalues are strictly less than
   $1$. For the closed unit disk $g_0(x) = \|x\|_2^2 - 1 \le 0$ at $\hat{w} = (2, 0)$,
   $\hat{x} = (1, 0)$ (`not_fderiv_qpSolution_eq_id_on_orth_unitDisk`) and for every locally
   smoothed ball $\mathcal{C}_r(\hat{x}, \hat{w})$ of finite radius $r > 0$ with
   $\hat{w} \neq \hat{x}$ (`hasFDerivAt_localSmoothedSolution`,
   `fderiv_localSmoothedSolution_apply_ne_self_of_orth`), the tangential eigenvalue on $e_1^\perp$
   is $\frac{r}{r + \|\hat{w} - \hat{x}\|_2} \in (0, 1)$, converging to $1$ as $r \to \infty$
   (`tendsto_localSmoothedScale_atTop_one`). Because this factor is a positive scalar multiple of
   $P_{e_1^\perp}$, both the exact ball-smoothed Jacobian adjoint update and the unscaled
   projection update satisfy the non-decreasing task performance theorem on general closed convex
   feasible sets (`eventually_trueObjective_qpSolution_ge_of_smoothedUpdate`,
   `eventually_trueObjective_qpSolution_ge_of_localSmoothed`).
2. **Missing square in Algorithm 1 line 4**:
   Line 4 of Algorithm 1 writes $f^0 \gets \hat{f}_x \frac{f_x^\top \hat{f}_x}{\|\hat{f}_x\|_2}$
   with an unsquared norm in the denominator, whereas orthogonal projection onto
   $\mathbb{R} \cdot \hat{f}_x$ requires $\|\hat{f}_x\|_2^2$ (`smoothedOrthProj_apply_eq_sub`,
   `not_inner_unsquared_proj_eq_zero`).

See `README.md#formalization-notes` for complete documentation.
-/

public section

namespace Papers.arxiv_2307_16304

open Set Finset Filter InnerProductSpace
open scoped Topology Gradient RealInnerProductSpace

/-! ### Section 3.3: Local Smoothing, Exact Jacobian, and Curved-Boundary Counterexample -/

/-- For $r > 0$ and any $w \in \mathbb{R}^n$, the closed-form ball projection
`localSmoothedSolution xhat what r w` solves the local smoothed QP problem
$P_r(\hat{x}, \hat{w})$ at target $w$. -/
theorem isLocalSmoothedSolution_localSmoothedSolution {n : ℕ}
    (xhat what : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (w : EuclideanSpace ℝ (Fin n)) :
    IsLocalSmoothedSolution xhat what r w (localSmoothedSolution xhat what r w) := by
  let c := smoothCenter xhat what r
  rw [isLocalSmoothedSolution_def, localSmoothedSolution_def]
  change (if ‖w - c‖ ≤ r then w else c + (r / ‖w - c‖) • (w - c)) ∈
      localSmoothedFeasibleSet xhat what r ∧
    ∀ y ∈ localSmoothedFeasibleSet xhat what r,
      qpObjective y w ≤ qpObjective (if ‖w - c‖ ≤ r then w else c + (r / ‖w - c‖) • (w - c)) w
  split_ifs with hle
  · exact ⟨hle, fun _ _ ↦ by simp [qpObjective_apply]⟩
  · have hgt : r < ‖w - c‖ := not_le.mp hle
    have hnorm_pos : 0 < ‖w - c‖ := hr.trans hgt
    have hmem : c + (r / ‖w - c‖) • (w - c) ∈ localSmoothedFeasibleSet xhat what r := by
      rw [mem_localSmoothedFeasibleSet_iff]
      change ‖c + (r / ‖w - c‖) • (w - c) - c‖ ≤ r
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hnorm_pos.le),
        div_mul_cancel₀ _ hnorm_pos.ne']
    refine ⟨hmem, fun y hy ↦ ?_⟩
    rw [mem_localSmoothedFeasibleSet_iff] at hy
    change ‖y - c‖ ≤ r at hy
    simp only [qpObjective_apply, neg_le_neg_iff]
    have hsub : c + (r / ‖w - c‖) • (w - c) - w = (r / ‖w - c‖ - 1) • (w - c) := by
      rw [sub_smul, one_smul]; abel
    have hnorm_xw : ‖c + (r / ‖w - c‖) • (w - c) - w‖ = ‖w - c‖ - r := by
      have hneg : r / ‖w - c‖ - 1 < 0 := sub_neg.mpr ((div_lt_one hnorm_pos).mpr hgt)
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_neg hneg, neg_sub, sub_mul, one_mul,
        div_mul_cancel₀ _ hnorm_pos.ne']
    have hdist : ‖w - c‖ - r ≤ ‖y - w‖ := by
      have htri : ‖w - c‖ - ‖y - c‖ ≤ ‖(w - c) - (y - c)‖ := norm_sub_norm_le (w - c) (y - c)
      rw [sub_sub_sub_cancel_right w y c, norm_sub_rev w y] at htri; linarith
    rw [hnorm_xw]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hgt.le) hdist 2

/-- For $r > 0$, the optimal solution of the local smoothed problem $P_r(\hat{x}, \hat{w})$ at
target $w$ is unique and equals `localSmoothedSolution xhat what r w`. -/
theorem unique_isLocalSmoothedSolution {n : ℕ}
    {xhat what : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {w x : EuclideanSpace ℝ (Fin n)} (hx : IsLocalSmoothedSolution xhat what r w x) :
    x = localSmoothedSolution xhat what r w := by
  let x₀ := localSmoothedSolution xhat what r w
  have hx₀ := isLocalSmoothedSolution_localSmoothedSolution xhat what hr w
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x₀ ∈ localSmoothedFeasibleSet xhat what r := by
    rw [localSmoothedFeasibleSet_eq_closedBall]
    exact convex_closedBall (smoothCenter xhat what r) r
      (by simpa [localSmoothedFeasibleSet_eq_closedBall] using hx.1)
      (by simpa [localSmoothedFeasibleSet_eq_closedBall] using hx₀.1)
      (by positivity) (by positivity) (by ring)
  have hstrict := (strictConcaveOn_qpObjective w).2 (mem_univ x) (mem_univ x₀) hne
    (by positivity : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < 1 / 2) (by ring)
  have hle1 := hx.2 _ hmid_mem
  have hle2 := hx₀.2 x hx.1
  simp only [smul_eq_mul] at hstrict; linarith

/-- Explicit formula for $\hat{w} - \mathrm{smoothCenter}(\hat{x}, \hat{w}, r)$ when
$\hat{w} \neq \hat{x}$. -/
private theorem sub_smoothCenter_eq {n : ℕ}
    {xhat what : EuclideanSpace ℝ (Fin n)} {r : ℝ} (h : what ≠ xhat) :
    what - smoothCenter xhat what r =
      ((‖what - xhat‖ + r) / ‖what - xhat‖) • (what - xhat) := by
  have hne : ‖what - xhat‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [smoothCenter_eq_sub_smul_sub h]
  have h1 : what - (xhat - (r / ‖what - xhat‖) • (what - xhat)) =
      (1 : ℝ) • (what - xhat) + (r / ‖what - xhat‖) • (what - xhat) := by rw [one_smul]; abel
  rw [h1, ← add_smul, one_add_div hne]

/-- For $r > 0$, the local smoothed problem $P_r(\hat{x}, \hat{w})$ evaluated at $\hat{w}$ recovers
$\hat{x}$: $x^\ast_r(\hat{w}) = \hat{x}$. -/
theorem localSmoothedSolution_self {n : ℕ}
    (xhat what : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    localSmoothedSolution xhat what r what = xhat := by
  by_cases h : what = xhat
  · subst h
    have hc : smoothCenter what what r = what := by
      rw [smoothCenter_def, gradient_qpObjective]; simp
    rw [localSmoothedSolution_def, hc]
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (by simpa using hr.le))
  · have hne : ‖what - xhat‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have hpos : 0 < ‖what - xhat‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hc := smoothCenter_eq_sub_smul_sub (r := r) h
    have hdiff := sub_smoothCenter_eq (r := r) h
    have hnorm : ‖what - smoothCenter xhat what r‖ = ‖what - xhat‖ + r := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hpos.le),
        div_mul_cancel₀ _ hne]
    have hnotle : ¬ ‖what - smoothCenter xhat what r‖ ≤ r := by rw [hnorm]; linarith
    rw [localSmoothedSolution_def, ite_eq_right_iff.mpr fun hle ↦ False.elim (hnotle hle),
      hnorm, hdiff, hc, smul_smul]
    have hscalar : r / (‖what - xhat‖ + r) * ((‖what - xhat‖ + r) / ‖what - xhat‖) =
        r / ‖what - xhat‖ := by
      have hsum_ne : ‖what - xhat‖ + r ≠ 0 := by linarith
      field_simp [hne, hsum_ne]
    rw [hscalar, sub_add_cancel]

/-- The orthogonal projection operator $P_{e_1^\perp}$ onto the hyperplane orthogonal to the
internal gradient $e_1 = \nabla_x f_{\mathrm{QP}}(\hat{x}, \hat{w})$. -/
noncomputable def smoothedOrthProj {n : ℕ} (xhat what : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ℝ ∙ ∇ (fun x ↦ qpObjective x what) xhat)ᗮ.starProjection

theorem smoothedOrthProj_def {n : ℕ} (xhat what : EuclideanSpace ℝ (Fin n)) :
    smoothedOrthProj xhat what =
      (ℝ ∙ ∇ (fun x ↦ qpObjective x what) xhat)ᗮ.starProjection := by rfl

/-- Congruence of `Submodule.starProjection` under submodule equality. -/
private theorem starProjection_congr {n : ℕ}
    {K₁ K₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hK : K₁ = K₂) :
    K₁.starProjection = K₂.starProjection := by
  ext v : 1
  have h1 : K₁.starProjection v ∈ K₂ := hK ▸ Submodule.starProjection_apply_mem K₁ v
  have h2 : v - K₁.starProjection v ∈ K₂ᗮ :=
    hK ▸ Submodule.sub_starProjection_mem_orthogonal (K := K₁) v
  exact (Submodule.eq_starProjection_of_mem_orthogonal h1 h2).symm

/-- `smoothedOrthProj xhat what` coincides with the orthogonal projection onto
$(\mathbb{R} \cdot (\hat{w} - \hat{x}))^\perp$. -/
theorem smoothedOrthProj_eq_starProjection_sub {n : ℕ}
    (xhat what : EuclideanSpace ℝ (Fin n)) :
    smoothedOrthProj xhat what = (ℝ ∙ (what - xhat))ᗮ.starProjection := by
  rw [smoothedOrthProj_def]
  refine starProjection_congr (congrArg Submodule.orthogonal ?_)
  rw [gradient_qpObjective]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (2 : ℝ) two_ne_zero) _

/-- The orthogonal projection `smoothedOrthProj xhat what` annihilates the internal gradient
$e_1 = \nabla_x f_{\mathrm{QP}}(\hat{x}, \hat{w})$. -/
theorem smoothedOrthProj_apply_internalGrad {n : ℕ} (xhat what : EuclideanSpace ℝ (Fin n)) :
    smoothedOrthProj xhat what (∇ (fun x ↦ qpObjective x what) xhat) = 0 := by
  rw [smoothedOrthProj_def]
  exact Submodule.starProjection_orthogonalComplement_singleton_eq_zero _

/-- The orthogonal projection `smoothedOrthProj xhat what` fixes every vector $v$ orthogonal to
the internal gradient $e_1 = \nabla_x f_{\mathrm{QP}}(\hat{x}, \hat{w})$. -/
theorem smoothedOrthProj_apply_of_inner_eq_zero {n : ℕ}
    {xhat what v : EuclideanSpace ℝ (Fin n)}
    (hv : ⟪∇ (fun x ↦ qpObjective x what) xhat, v⟫_ℝ = 0) :
    smoothedOrthProj xhat what v = v := by
  rw [smoothedOrthProj_def, Submodule.starProjection_eq_self_iff,
    Submodule.mem_orthogonal_singleton_iff_inner_right]
  exact hv

/-- Closed-form vector formula for `smoothedOrthProj xhat what v`:
$P_{e_1^\perp}(v) = v - \frac{\langle v, e_1 \rangle}{\|e_1\|_2^2} e_1$ where
$e_1 = \nabla_x f_{\mathrm{QP}}(\hat{x}, \hat{w})$. -/
theorem smoothedOrthProj_apply_eq_sub {n : ℕ} (xhat what v : EuclideanSpace ℝ (Fin n)) :
    smoothedOrthProj xhat what v =
      v - (⟪v, ∇ (fun x ↦ qpObjective x what) xhat⟫_ℝ /
        ‖∇ (fun x ↦ qpObjective x what) xhat‖ ^ 2) •
        ∇ (fun x ↦ qpObjective x what) xhat := by
  rw [smoothedOrthProj_def, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton, real_inner_comm, RCLike.ofReal_real_eq_id, id_eq]

/-- The orthogonal projection operator `smoothedOrthProj xhat what` is self-adjoint with respect to
the Euclidean inner product. -/
theorem adjoint_smoothedOrthProj {n : ℕ} (xhat what : EuclideanSpace ℝ (Fin n)) :
    (smoothedOrthProj xhat what).adjoint = smoothedOrthProj xhat what := by
  ext x : 1
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, smoothedOrthProj_def]
  exact (Submodule.inner_starProjection_left_eq_right _ x y).symm

/-- Fréchet derivative of the exterior ball projection map
$w \mapsto c + \frac{r}{\|w - c\|_2} (w - c)$ at any point $w_0 \neq c$. -/
private theorem hasFDerivAt_ballProjOutside {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    {w₀ : EuclideanSpace ℝ (Fin n)} (hw₀ : w₀ ≠ c) :
    HasFDerivAt (fun w ↦ c + (r / ‖w - c‖) • (w - c))
      ((r / ‖w₀ - c‖) • (ℝ ∙ (w₀ - c))ᗮ.starProjection) w₀ := by
  let u := w₀ - c
  have hu : u ≠ 0 := sub_ne_zero.mpr hw₀
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnorm_ne : ‖u‖ ≠ 0 := hnorm_pos.ne'
  have hsub : HasFDerivAt (fun w ↦ w - c)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) w₀ :=
    (hasFDerivAt_id w₀).sub_const c
  have hnorm : HasFDerivAt (fun w ↦ ‖w - c‖)
      ((1 / (2 * √(‖u‖ ^ 2))) •
        (2 • (innerSL ℝ u).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) w₀ := by
    have hsqrt := hsub.norm_sq.sqrt (pow_ne_zero 2 hnorm_ne)
    have hfun : (fun w : EuclideanSpace ℝ (Fin n) ↦ √(‖w - c‖ ^ 2)) = fun w ↦ ‖w - c‖ := by
      ext w; exact Real.sqrt_sq (norm_nonneg _)
    rwa [hfun] at hsqrt
  have hinv := (hasFDerivAt_inv' (𝕜 := ℝ) (R := ℝ) hnorm_ne).comp w₀ hnorm
  have hprod := ((hinv.smul hsub).const_smul r).const_add c
  have hfun_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦
      c + (r • (Inv.inv ∘ fun w ↦ ‖w - c‖) • fun w ↦ w - c) x) =
      fun w ↦ c + (r / ‖w - c‖) • (w - c) := by ext w i; simp [div_eq_mul_inv, mul_smul]
  rw [hfun_eq] at hprod
  refine hprod.congr_fderiv ?_
  ext v i
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, innerSL_apply_apply,
    Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
    Real.sqrt_sq hnorm_pos.le, nsmul_eq_mul, Nat.cast_ofNat,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  change r * (‖u‖⁻¹ * v.ofLp i +
      (-(‖u‖⁻¹ * ((1 / (2 * ‖u‖)) * (2 * ⟪u, v⟫_ℝ)) * ‖u‖⁻¹)) * u.ofLp i) =
    (r / ‖u‖) * (v.ofLp i - (⟪u, v⟫_ℝ / ‖u‖ ^ 2) * u.ofLp i)
  field_simp [hnorm_ne]; ring

/-- For $r > 0$ and $\hat{w} \neq \hat{x}$, the locally smoothed solution operator
$w \mapsto x^\ast_r(w)$ is Fréchet differentiable at $\hat{w}$ with Fréchet derivative
$\nabla_{\hat{w}} x^\ast_r(\hat{w}) = \frac{r}{r + \|\hat{w} - \hat{x}\|_2} P_{e_1^\perp}$. -/
theorem hasFDerivAt_localSmoothedSolution {n : ℕ}
    {xhat what : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hne : what ≠ xhat) :
    HasFDerivAt (localSmoothedSolution xhat what r)
      ((r / (r + ‖what - xhat‖)) • smoothedOrthProj xhat what) what := by
  let c := smoothCenter xhat what r
  have hpos : 0 < ‖what - xhat‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hnorm_ne : ‖what - xhat‖ ≠ 0 := hpos.ne'
  have hdiff : what - c = ((‖what - xhat‖ + r) / ‖what - xhat‖) • (what - xhat) :=
    sub_smoothCenter_eq (r := r) hne
  have hnorm_wc : ‖what - c‖ = r + ‖what - xhat‖ := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hpos.le),
      div_mul_cancel₀ _ hnorm_ne, add_comm]
  have hgt : r < ‖what - c‖ := by rw [hnorm_wc]; linarith
  have hwc_ne : what ≠ c := sub_ne_zero.mp (norm_ne_zero_iff.mp (hr.trans hgt).ne')
  have hev : localSmoothedSolution xhat what r =ᶠ[𝓝 what]
      fun w ↦ c + (r / ‖w - c‖) • (w - c) := by
    have hcont : Continuous (fun w ↦ ‖w - c‖) := by fun_prop
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hgt)] with w hw
    rw [localSmoothedSolution_def]
    exact ite_eq_right_iff.mpr fun hle ↦ False.elim ((not_le.mpr hw) hle)
  have hball := (hasFDerivAt_ballProjOutside c r hwc_ne).congr_of_eventuallyEq hev
  refine hball.congr_fderiv ?_
  have hspan : ℝ ∙ (what - c) = ℝ ∙ (what - xhat) := by
    rw [hdiff]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (div_ne_zero (by linarith) hnorm_ne)) _
  rw [hnorm_wc, smoothedOrthProj_eq_starProjection_sub,
    starProjection_congr (congrArg Submodule.orthogonal hspan)]

/-- For $r > 0$ and $\hat{w} = \hat{x}$, the locally smoothed solution operator
$w \mapsto x^\ast_r(w)$ coincides with the identity map in a neighborhood of $\hat{w}$ and hence
has Fréchet derivative equal to the identity operator at $\hat{w}$. -/
theorem hasFDerivAt_localSmoothedSolution_self {n : ℕ}
    {xhat what : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (heq : what = xhat) :
    HasFDerivAt (localSmoothedSolution xhat what r)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) what := by
  subst heq
  have hc : smoothCenter what what r = what := by
    rw [smoothCenter_def, gradient_qpObjective]; simp
  have hev : localSmoothedSolution what what r =ᶠ[𝓝 what] id := by
    filter_upwards [Metric.ball_mem_nhds what hr] with w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [localSmoothedSolution_def, hc]
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hw.le)
  exact (hasFDerivAt_id what).congr_of_eventuallyEq hev

/-- Explicit formula for the Fréchet derivative $\nabla_{\hat{w}} x^\ast_r(\hat{w})$ of the local
smoothed solution map at $\hat{w}$ when $r > 0$ and $\hat{w} \neq \hat{x}$. -/
theorem fderiv_localSmoothedSolution_eq {n : ℕ}
    {xhat what : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hne : what ≠ xhat) :
    fderiv ℝ (localSmoothedSolution xhat what r) what =
      (r / (r + ‖what - xhat‖)) • smoothedOrthProj xhat what :=
  (hasFDerivAt_localSmoothedSolution hr hne).fderiv

/-- The Jacobian $\nabla_{\hat{w}} x^\ast_r(\hat{w})$ of the locally smoothed problem maps the
internal gradient $e_1 = \nabla_x f_{\mathrm{QP}}(\hat{x}, \hat{w})$ to $0$ (first diagonal entry
in an orthogonal basis $\{e_1, e_2, \dots, e_n\}$ is $0$). -/
theorem fderiv_localSmoothedSolution_apply_internalGrad {n : ℕ}
    {xhat what : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hne : what ≠ xhat) :
    fderiv ℝ (localSmoothedSolution xhat what r) what
      (∇ (fun x ↦ qpObjective x what) xhat) = 0 := by
  rw [fderiv_localSmoothedSolution_eq hr hne, smul_apply,
    smoothedOrthProj_apply_internalGrad, smul_zero]

/-- On every vector $e$ orthogonal to $e_1 = \nabla_x f_{\mathrm{QP}}(\hat{x}, \hat{w})$, the
Jacobian $\nabla_{\hat{w}} x^\ast_r(\hat{w})$ of the locally smoothed problem acts by scalar
multiplication by $\frac{r}{r + \|\hat{w} - \hat{x}\|_2} \in (0, 1)$. -/
theorem fderiv_localSmoothedSolution_apply_of_orth {n : ℕ}
    {xhat what e : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hne : what ≠ xhat)
    (he : ⟪∇ (fun x ↦ qpObjective x what) xhat, e⟫_ℝ = 0) :
    fderiv ℝ (localSmoothedSolution xhat what r) what e =
      (r / (r + ‖what - xhat‖)) • e := by
  rw [fderiv_localSmoothedSolution_eq hr hne, smul_apply,
    smoothedOrthProj_apply_of_inner_eq_zero he]

/-- For every finite smoothing radius $r > 0$, every $\hat{w} \neq \hat{x}$, and every nonzero
vector $e \perp \nabla_x f_{\mathrm{QP}}(\hat{x}, \hat{w})$, the tangential eigenvalue
$\frac{r}{r + \|\hat{w} - \hat{x}\|_2}$ lies strictly in $(0, 1)$, so the locally smoothed Jacobian
strictly contracts $e$ and does not act as the identity on $e_1^\perp$. -/
theorem fderiv_localSmoothedSolution_apply_ne_self_of_orth {n : ℕ}
    {xhat what e : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hne : what ≠ xhat)
    (he_ne : e ≠ 0) (he : ⟪∇ (fun x ↦ qpObjective x what) xhat, e⟫_ℝ = 0) :
    0 < r / (r + ‖what - xhat‖) ∧ r / (r + ‖what - xhat‖) < 1 ∧
      fderiv ℝ (localSmoothedSolution xhat what r) what e ≠ e := by
  have hnorm_pos : 0 < ‖what - xhat‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hden_pos : 0 < r + ‖what - xhat‖ := by linarith
  have hpos : 0 < r / (r + ‖what - xhat‖) := div_pos hr hden_pos
  have hlt : r / (r + ‖what - xhat‖) < 1 := (div_lt_one hden_pos).mpr (by linarith)
  refine ⟨hpos, hlt, ?_⟩
  rw [fderiv_localSmoothedSolution_apply_of_orth hr hne he]
  intro hfix
  have hsub0 : (r / (r + ‖what - xhat‖) - 1) • e = 0 := by
    rw [sub_smul, one_smul, hfix, sub_self]
  exact he_ne ((smul_eq_zero.mp hsub0).resolve_left (sub_ne_zero.mpr hlt.ne))

/-- As the smoothing radius $r \to \infty$, the tangential eigenvalue
$\frac{r}{r + \|\hat{w} - \hat{x}\|_2}$ of $\nabla_{\hat{w}} x^\ast_r(\hat{w})$ converges to $1$. -/
theorem tendsto_localSmoothedScale_atTop_one {n : ℕ}
    (xhat what : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun r : ℝ ↦ r / (r + ‖what - xhat‖)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun r : ℝ ↦ 1 / (1 + ‖what - xhat‖ * r⁻¹)) atTop (𝓝 (1 / (1 + 0))) := by
    refine tendsto_const_nhds.div ?_ (by norm_num)
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul ‖what - xhat‖)
  rw [add_zero, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp [hr_ne]

/-- For $r > 0$ and $\hat{w} \neq \hat{x}$, the null space (kernel) of the smoothed Jacobian
$\nabla_{\hat{w}} x^\ast_r(\hat{w})$ is strictly one-dimensional and spanned by the internal
gradient $e_1 = \nabla_x f_{\mathrm{QP}}(\hat{x}, \hat{w})$. -/
theorem ker_fderiv_localSmoothedSolution_eq_span {n : ℕ}
    {xhat what : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hne : what ≠ xhat) :
    LinearMap.ker (fderiv ℝ (localSmoothedSolution xhat what r) what).toLinearMap =
      ℝ ∙ ∇ (fun x ↦ qpObjective x what) xhat := by
  have hpos : 0 < ‖what - xhat‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hscale_ne : r / (r + ‖what - xhat‖) ≠ 0 := div_ne_zero hr.ne' (by linarith)
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    fderiv_localSmoothedSolution_eq hr hne, smul_apply,
    smul_eq_zero, hscale_ne, false_or, smoothedOrthProj_def,
    Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]

/-! ### Curved-Boundary Counterexample to Lemma 3.9 on the Unit Disk -/

/-- The single convex quadratic constraint $g_0(x) = \|x\|_2^2 - 1$ defining the closed unit disk
in $\mathbb{R}^2$. -/
noncomputable def unitDiskConstraint : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ x ↦ ‖x‖ ^ 2 - 1

theorem unitDiskConstraint_def :
    unitDiskConstraint = fun (_ : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) ↦ ‖x‖ ^ 2 - 1 := by rfl

/-- The prediction point $\hat{w} = (2, 0) \in \mathbb{R}^2$ for the unit-disk counterexample. -/
noncomputable def unitDiskWhat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]

theorem unitDiskWhat_def : unitDiskWhat = WithLp.toLp 2 ![2, 0] := by rfl

/-- The QP projection $\hat{x} = (1, 0) \in \mathbb{R}^2$ of $\hat{w} = (2, 0)$ onto the closed
unit disk. -/
noncomputable def unitDiskXhat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

theorem unitDiskXhat_def : unitDiskXhat = WithLp.toLp 2 ![1, 0] := by rfl

/-- The unit tangent vector $e_1 = (0, 1) \in \mathcal{N}(\hat{x})^\perp$ at $\hat{x} = (1, 0)$ on
the unit circle. -/
noncomputable def unitDiskTangent : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

theorem unitDiskTangent_def : unitDiskTangent = WithLp.toLp 2 ![0, 1] := by rfl

/-- At every point $x \in \mathbb{R}^2$, the constraint normal of `unitDiskConstraint` is
$\nabla_x g_0(x) = 2 x$. -/
theorem constraintNormal_unitDiskConstraint (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    constraintNormal unitDiskConstraint i x = (2 : ℝ) • x := by
  have hgrad : HasGradientAt (unitDiskConstraint i) ((2 : ℝ) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, unitDiskConstraint_def]
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 - 1)
        (2 • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) x :=
      (hasFDerivAt_id x).norm_sq.sub_const 1
    exact h1.congr_fderiv (by ext v; simp [toDual_apply_apply])
  exact hgrad.gradient

/-- The closed unit disk constraint $g_0(x) = \|x\|_2^2 - 1$ satisfies `SatisfiesAssumption2`
(convexity, differentiability, and linear independence of active constraint gradients on the unit
circle). -/
theorem satisfiesAssumption2_unitDiskConstraint :
    SatisfiesAssumption2 unitDiskConstraint := by
  classical
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun x _ ↦ ?_⟩
  · have hfun : unitDiskConstraint i = fun y ↦ -qpObjective y 0 + (-1 : ℝ) := by
      ext y; simp [unitDiskConstraint_def, qpObjective_apply, sub_eq_add_neg]
    rw [hfun]; exact (concaveOn_qpObjective 0).neg.add_const (-1)
  · rw [unitDiskConstraint_def]
    exact (differentiable_id.norm_sq ℝ).sub (differentiable_const 1)
  · rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hact : ‖x‖ ^ 2 - 1 = 0 := by
      simpa [unitDiskConstraint_def] using mem_activeIndices_iff.mp j.2
    have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hact; norm_num at hact
    have hsum : ∑ i : activeIndices unitDiskConstraint x,
        c i • constraintNormal unitDiskConstraint i.1 x = c j • ((2 : ℝ) • x) := by
      rw [Finset.sum_eq_single j]
      · rw [constraintNormal_unitDiskConstraint]
      · intro k _ hkj; exact False.elim (hkj (Subtype.ext (Subsingleton.elim k.1 j.1)))
      · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
    rw [hsum, smul_eq_zero] at hc
    exact hc.resolve_right (smul_ne_zero two_ne_zero hx_ne)

/-- All standing regularity assumptions, strict complementary slackness, and tangential
orthogonality hold at $\hat{x} = (1, 0)$, $\hat{w} = (2, 0)$ for `unitDiskConstraint`, yet the QP
Jacobian $\nabla_{\hat{w}} x^\ast_{\mathrm{QP}}(\hat{w})$ scales the nonzero tangential vector
$e = (0, 1) \in \mathcal{N}(\hat{x})^\perp$ by $\frac{1}{2}$ rather than fixing it. -/
theorem not_fderiv_qpSolution_eq_id_on_orth_unitDisk :
    SatisfiesAssumption1
      (qpObjective : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) ∧
    SatisfiesAssumption2 unitDiskConstraint ∧
    SatisfiesAssumption3
      (qpObjective : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) ∧
    HasStrictComplementarySlackness qpObjective unitDiskConstraint
      unitDiskXhat unitDiskWhat (fun _ ↦ 1) ∧
    IsQPSolution unitDiskConstraint unitDiskWhat unitDiskXhat ∧
    unitDiskTangent ∈ (gradientConeSpan unitDiskConstraint unitDiskXhat)ᗮ ∧
    unitDiskTangent ≠ 0 ∧
    fderiv ℝ (qpSolution unitDiskConstraint) unitDiskWhat unitDiskTangent =
      (1 / 2 : ℝ) • unitDiskTangent ∧
    fderiv ℝ (qpSolution unitDiskConstraint) unitDiskWhat unitDiskTangent ≠
      unitDiskTangent := by
  have hnorm_xhat : ‖unitDiskXhat‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [unitDiskXhat_def, Fin.sum_univ_two]
  have hact_xhat : (0 : Fin 1) ∈ activeIndices unitDiskConstraint unitDiskXhat := by
    simp [mem_activeIndices_iff, unitDiskConstraint_def, hnorm_xhat]
  have hfeas_xhat : unitDiskXhat ∈ feasibleSet unitDiskConstraint := fun i ↦ by
    rw [Subsingleton.elim i 0, mem_activeIndices_iff.mp hact_xhat]
  have hsub_wx : unitDiskWhat - unitDiskXhat = unitDiskXhat := by
    ext i; fin_cases i <;> simp [unitDiskWhat_def, unitDiskXhat_def]; ring
  have hscs : HasStrictComplementarySlackness qpObjective unitDiskConstraint
      unitDiskXhat unitDiskWhat (fun _ ↦ 1) := by
    refine ⟨⟨hfeas_xhat, fun _ ↦ zero_le_one, fun i ↦ ?_, ?_⟩, fun _ _ ↦ zero_lt_one⟩
    · rw [Subsingleton.elim i 0, mem_activeIndices_iff.mp hact_xhat, mul_zero]
    · rw [gradient_qpObjective, Fin.sum_univ_one, one_smul,
        constraintNormal_unitDiskConstraint, hsub_wx]
  have hsol : IsQPSolution unitDiskConstraint unitDiskWhat unitDiskXhat :=
    hscs.1.isQPSolution satisfiesAssumption2_unitDiskConstraint
  have hinner_orth : ⟪unitDiskXhat, unitDiskTangent⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      unitDiskXhat_def, unitDiskTangent_def]
  have horth : unitDiskTangent ∈ (gradientConeSpan unitDiskConstraint unitDiskXhat)ᗮ := by
    rw [gradientConeSpan_def, Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, -, rfl⟩
      dsimp
      rw [← constraintNormal_def, constraintNormal_unitDiskConstraint,
        real_inner_smul_left, hinner_orth, mul_zero]
    · simp
    · intro u₁ u₂ _ _ h₁ h₂; rw [inner_add_left, h₁, h₂, add_zero]
    · intro c u₁ _ h₁; rw [real_inner_smul_left, h₁, mul_zero]
  have htan_ne : unitDiskTangent ≠ 0 := fun h0 ↦ by
    have h1 : unitDiskTangent.ofLp 1 = 0 := congr($h0 1)
    simp [unitDiskTangent_def] at h1
  have hnorm_wx : ‖unitDiskWhat - unitDiskXhat‖ = 1 := by
    rw [hsub_wx, ← Real.sqrt_sq (norm_nonneg _), hnorm_xhat, Real.sqrt_one]
  have hne_wx : unitDiskWhat ≠ unitDiskXhat := fun heq ↦ by
    rw [heq, sub_self, norm_zero] at hnorm_wx; norm_num at hnorm_wx
  have hcenter : smoothCenter unitDiskXhat unitDiskWhat 1 = 0 := by
    rw [smoothCenter_eq_sub_smul_sub hne_wx, hnorm_wx, hsub_wx, div_one, one_smul, sub_self]
  have hset_eq : feasibleSet unitDiskConstraint =
      localSmoothedFeasibleSet unitDiskXhat unitDiskWhat 1 := by
    ext y
    simp only [mem_feasibleSet_iff, mem_localSmoothedFeasibleSet_iff, hcenter, sub_zero,
      unitDiskConstraint_def]
    refine ⟨fun h ↦ (abs_le_of_sq_le_sq' (by linarith [h 0]) zero_le_one).2, fun h i ↦ ?_⟩
    have h1 : ‖y‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg y) h 2
    linarith
  have hqp_eq : qpSolution unitDiskConstraint =
      localSmoothedSolution unitDiskXhat unitDiskWhat 1 := by
    ext w : 1
    have hsm := isLocalSmoothedSolution_localSmoothedSolution
      unitDiskXhat unitDiskWhat zero_lt_one w
    have hqp : IsQPSolution unitDiskConstraint w
        (localSmoothedSolution unitDiskXhat unitDiskWhat 1 w) := by
      rw [isQPSolution_def, isInternalSolution_def, hset_eq, ← isLocalSmoothedSolution_def]
      exact hsm
    exact qpSolution_eq_of_isQPSolution
      (convex_feasibleSet_of_assumption2 satisfiesAssumption2_unitDiskConstraint) hqp
  have hfderiv : fderiv ℝ (qpSolution unitDiskConstraint) unitDiskWhat unitDiskTangent =
      (1 / 2 : ℝ) • unitDiskTangent := by
    rw [hqp_eq, fderiv_localSmoothedSolution_apply_of_orth zero_lt_one hne_wx]
    · rw [hnorm_wx]; norm_num
    · rw [gradient_qpObjective, hsub_wx, real_inner_smul_left, hinner_orth, mul_zero]
  have hne_id : fderiv ℝ (qpSolution unitDiskConstraint) unitDiskWhat unitDiskTangent ≠
      unitDiskTangent := by
    rw [hfderiv]
    intro heq
    have hsub0 : ((1 / 2 : ℝ) - 1) • unitDiskTangent = 0 := by
      rw [sub_smul, one_smul, heq, sub_self]
    exact htan_ne ((smul_eq_zero.mp hsub0).resolve_left (by norm_num))
  exact ⟨satisfiesAssumption1_qpObjective, satisfiesAssumption2_unitDiskConstraint,
    satisfiesAssumption3_qpObjective, hscs, hsol, horth, htan_ne, hfderiv, hne_id⟩

/-! ### Theorem 3.12: Non-Decreasing Task Performance Under Smoothed Updates -/

/-- Under strict complementary slackness at $(\hat{x}, \hat{w})$, for every vector $v \in
\mathbb{R}^n$, the difference $v - P_{e_1^\perp}(v)$ belongs to $\mathcal{N}(\hat{x}) =
\mathrm{gradientConeSpan}(g, \hat{x})$. -/
theorem sub_smoothedOrthProj_mem_gradientConeSpan {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {xhat what : EuclideanSpace ℝ (Fin n)} {α : Fin l → ℝ}
    (hscs : HasStrictComplementarySlackness qpObjective g xhat what α)
    (v : EuclideanSpace ℝ (Fin n)) :
    v - smoothedOrthProj xhat what v ∈ gradientConeSpan g xhat := by
  have he1 : ∇ (fun x ↦ qpObjective x what) xhat ∈ gradientConeSpan g xhat :=
    gradientCone_subset_gradientConeSpan g xhat
      ⟨α, hscs.1.2.1, fun _ hi ↦ hscs.1.eq_zero_of_not_mem_activeIndices hi, hscs.1.2.2.2⟩
  rw [smoothedOrthProj_apply_eq_sub, sub_sub_cancel]
  exact Submodule.smul_mem _ _ he1

/-- Under strict complementary slackness at $(\hat{x}, \hat{w})$, projecting onto $e_1^\perp$ via
`smoothedOrthProj` and then onto $\mathcal{N}(\hat{x})^\perp$ coincides with projecting directly
onto $\mathcal{N}(\hat{x})^\perp$. -/
theorem starProjection_orth_smoothedOrthProj {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {xhat what : EuclideanSpace ℝ (Fin n)} {α : Fin l → ℝ}
    (hscs : HasStrictComplementarySlackness qpObjective g xhat what α)
    (v : EuclideanSpace ℝ (Fin n)) :
    (gradientConeSpan g xhat)ᗮ.starProjection (smoothedOrthProj xhat what v) =
      (gradientConeSpan g xhat)ᗮ.starProjection v := by
  have hzero : (gradientConeSpan g xhat)ᗮ.starProjection
      (v - smoothedOrthProj xhat what v) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero
      (sub_smoothedOrthProj_mem_gradientConeSpan hscs v)
  rwa [map_sub, sub_eq_zero, eq_comm] at hzero

/-- Fréchet derivative of the true task objective $w' \mapsto f(x^\ast_{\mathrm{QP}}(w'), w)$ at
$\hat{w}$ for an affine constraint system under strict complementary slackness. -/
theorem hasFDerivAt_trueObjective_qpSolution_of_affine {n l : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} {a : Fin l → EuclideanSpace ℝ (Fin n)}
    {b : Fin l → ℝ} (haff : IsAffineConstraintSystem g a b) (hg : SatisfiesAssumption2 g)
    {xhat what : EuclideanSpace ℝ (Fin n)} {α : Fin l → ℝ}
    (hscs : HasStrictComplementarySlackness qpObjective g xhat what α)
    {w : W} (hf : DifferentiableAt ℝ (fun x ↦ f x w) xhat) :
    HasFDerivAt (fun w' ↦ f (qpSolution g w') w)
      ((fderiv ℝ (fun x ↦ f x w) xhat).comp (gradientConeSpan g xhat)ᗮ.starProjection) what := by
  have hxhat : qpSolution g what = xhat :=
    qpSolution_eq_of_isQPSolution (convex_feasibleSet_of_assumption2 hg) (hscs.1.isQPSolution hg)
  have hf' : HasFDerivAt (fun x ↦ f x w)
      (fderiv ℝ (fun x ↦ f x w) xhat) (qpSolution g what) := by rw [hxhat]; exact hf.hasFDerivAt
  exact hf'.comp what (hasFDerivAt_qpSolution_of_affine haff hg hscs)

/-- Along $\Delta\hat{w} = c \cdot P_{e_1^\perp}(\nabla_x f(\hat{x}, w))$, the first-order rate of
change of the true objective $f(x^\ast_{\mathrm{QP}}(\hat{w} + t \Delta\hat{w}), w)$ at $t = 0$
equals $c \|P_{\mathcal{N}(\hat{x})^\perp}(\nabla_x f(\hat{x}, w))\|_2^2 \ge 0$ for an affine
constraint system under strict complementary slackness. -/
theorem fderiv_trueObjective_qpSolution_apply_smoothedUpdate {n l : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} {a : Fin l → EuclideanSpace ℝ (Fin n)}
    {b : Fin l → ℝ} (haff : IsAffineConstraintSystem g a b) (hg : SatisfiesAssumption2 g)
    {xhat what : EuclideanSpace ℝ (Fin n)} {α : Fin l → ℝ}
    (hscs : HasStrictComplementarySlackness qpObjective g xhat what α)
    {w : W} (hf : DifferentiableAt ℝ (fun x ↦ f x w) xhat) (c : ℝ) :
    let fx := ∇ (fun x ↦ f x w) xhat
    let Δwhat := c • smoothedOrthProj xhat what fx
    fderiv ℝ (fun w' ↦ f (qpSolution g w') w) what Δwhat =
      c * ‖(gradientConeSpan g xhat)ᗮ.starProjection fx‖ ^ 2 := by
  intro fx Δwhat
  rw [(hasFDerivAt_trueObjective_qpSolution_of_affine haff hg hscs hf).fderiv]
  simp only [ContinuousLinearMap.comp_apply, Δwhat, map_smul, smul_eq_mul,
    starProjection_orth_smoothedOrthProj hscs fx]
  congr 1
  have hgrad : fderiv ℝ (fun x ↦ f x w) xhat
      ((gradientConeSpan g xhat)ᗮ.starProjection fx) =
      ⟪fx, (gradientConeSpan g xhat)ᗮ.starProjection fx⟫_ℝ := by
    simp [fx, gradient, toDual_symm_apply]
  rw [hgrad, real_inner_comm]
  change RCLike.re (⟪(gradientConeSpan g xhat)ᗮ.starProjection fx, fx⟫_ℝ) = _
  rw [Submodule.re_inner_starProjection_eq_normSq]; rfl

/-- Quadratic Taylor lower bound for a $C^2$ scalar function at $x_0$: there exist $\rho > 0$ and
$L \ge 0$ such that for every $y \in B(x_0, \rho)$,
$h(y) - h(x_0) \ge \langle \nabla h(x_0), y - x_0 \rangle - L \|y - x_0\|_2^2$. -/
private theorem exists_quadratic_lower_bound_of_contDiffAt {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hh : ContDiffAt ℝ 2 h x₀) :
    ∃ ρ > 0, ∃ L ≥ 0, ∀ y ∈ Metric.ball x₀ ρ,
      ⟪∇ h x₀, y - x₀⟫_ℝ - L * ‖y - x₀‖ ^ 2 ≤ h y - h x₀ := by
  have hh_ev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ h y := by
    filter_upwards [hh.eventually (by simp)] with y hy
    exact hy.differentiableAt (by decide)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ h) x₀ :=
    (hh.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  let D₂ := fderiv ℝ (fderiv ℝ h) x₀
  let L : ℝ := ‖D₂‖ + 1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hlip_ev : ∀ᶠ y in 𝓝 x₀, ‖fderiv ℝ h y - fderiv ℝ h x₀‖ ≤ L * ‖y - x₀‖ := by
    have hrem : ∀ᶠ y in 𝓝 x₀,
        ‖fderiv ℝ h y - fderiv ℝ h x₀ - D₂ (y - x₀)‖ ≤ (1 : ℝ) * ‖y - x₀‖ :=
      (hasFDerivAt_iff_isLittleO.mp hfderiv_diff.hasFDerivAt).bound zero_lt_one
    filter_upwards [hrem] with y hy
    calc
      ‖fderiv ℝ h y - fderiv ℝ h x₀‖
          = ‖(fderiv ℝ h y - fderiv ℝ h x₀ - D₂ (y - x₀)) + D₂ (y - x₀)‖ := by abel_nf
      _ ≤ ‖fderiv ℝ h y - fderiv ℝ h x₀ - D₂ (y - x₀)‖ + ‖D₂ (y - x₀)‖ := norm_add_le _ _
      _ ≤ (1 : ℝ) * ‖y - x₀‖ + ‖D₂‖ * ‖y - x₀‖ := add_le_add hy (D₂.le_opNorm _)
      _ = L * ‖y - x₀‖ := by dsimp [L]; ring
  rcases Metric.eventually_nhds_iff.mp (hh_ev.and hlip_ev) with ⟨ρ, hρ, hball⟩
  refine ⟨ρ, hρ, L, hL, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let d := y - x₀
  let φ : ℝ → ℝ := fun s ↦ h (x₀ + s • d) - h x₀ - s * ⟪∇ h x₀, d⟫_ℝ
  have hgrad0 : fderiv ℝ h x₀ d = ⟪∇ h x₀, d⟫_ℝ := by simp [gradient, toDual_symm_apply]
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt φ ((fderiv ℝ h (x₀ + s • d) - fderiv ℝ h x₀) d) (Set.Icc 0 1) s := by
    intro s hs
    have hmem : dist (x₀ + s • d) x₀ < ρ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      calc
        s * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ < ρ := by simpa [d] using hy
    have hdiff_s : DifferentiableAt ℝ h (x₀ + s • d) := (hball hmem).1
    have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • d) d s := by
      simpa using ((hasDerivAt_id s).smul_const d).const_add x₀
    have hcomp : HasDerivAt (fun t : ℝ ↦ h (x₀ + t • d)) (fderiv ℝ h (x₀ + s • d) d) s :=
      hdiff_s.hasFDerivAt.comp_hasDerivAt s hline
    have hlin : HasDerivAt (fun t : ℝ ↦ t * ⟪∇ h x₀, d⟫_ℝ) ⟪∇ h x₀, d⟫_ℝ s := by
      simpa using (hasDerivAt_id s).mul_const ⟪∇ h x₀, d⟫_ℝ
    have hsub : HasDerivAt φ (fderiv ℝ h (x₀ + s • d) d - ⟪∇ h x₀, d⟫_ℝ) s :=
      (hcomp.sub_const (h x₀)).sub hlin
    rw [← hgrad0, ← sub_apply] at hsub
    exact hsub.hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(fderiv ℝ h (x₀ + s • d) - fderiv ℝ h x₀) d‖ ≤ L * ‖d‖ ^ 2 := by
    intro s hs
    have hmem : dist (x₀ + s • d) x₀ < ρ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      calc
        s * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ < ρ := by simpa [d] using hy
    have hlip_s : ‖fderiv ℝ h (x₀ + s • d) - fderiv ℝ h x₀‖ ≤ L * ‖(x₀ + s • d) - x₀‖ :=
      (hball hmem).2
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1] at hlip_s
    calc
      ‖(fderiv ℝ h (x₀ + s • d) - fderiv ℝ h x₀) d‖
          ≤ ‖fderiv ℝ h (x₀ + s • d) - fderiv ℝ h x₀‖ * ‖d‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * (s * ‖d‖)) * ‖d‖ := mul_le_mul_of_nonneg_right hlip_s (norm_nonneg _)
      _ ≤ (L * (1 * ‖d‖)) * ‖d‖ := by
            have h1 : s * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hL) (norm_nonneg _)
      _ = L * ‖d‖ ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = h y - h x₀ - ⟪∇ h x₀, d⟫_ℝ := by simp [φ, d]
  rw [hφ1, hφ0, sub_zero, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at hmvt
  linarith [(abs_le.mp hmvt).1]

/-- Non-decreasing task performance under the smoothed orthogonal projection update on any general
closed convex feasible set satisfying `SatisfiesAssumption2`: for any $C^2$ objective at
$\hat{x} = x^\ast_{\mathrm{QP}}(\hat{w})$ and any positive scaling $c > 0$, perturbing $\hat{w}$
along $\Delta\hat{w} = c \cdot P_{e_1^\perp}(\nabla_x f(\hat{x}, w))$ satisfies
$f(x^\ast_{\mathrm{QP}}(\hat{w}), w) \le f(x^\ast_{\mathrm{QP}}(\hat{w} + t \Delta\hat{w}), w)$
for all sufficiently small $t > 0$. -/
theorem eventually_trueObjective_qpSolution_ge_of_smoothedUpdate {n l : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} (hg : SatisfiesAssumption2 g)
    (hne : (feasibleSet g).Nonempty) {what : EuclideanSpace ℝ (Fin n)} {w : W}
    (hf : ContDiffAt ℝ 2 (fun x ↦ f x w) (qpSolution g what)) {c : ℝ} (hc : 0 < c) :
    let xhat := qpSolution g what
    let fx := ∇ (fun x ↦ f x w) xhat
    let Δwhat := c • smoothedOrthProj xhat what fx
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      f (qpSolution g what) w ≤ f (qpSolution g (what + t • Δwhat)) w := by
  intro xhat fx Δwhat
  let e1 := ∇ (fun x ↦ qpObjective x what) xhat
  let β : ℝ := ⟪fx, e1⟫_ℝ / ‖e1‖ ^ 2
  have hconv : Convex ℝ (feasibleSet g) := convex_feasibleSet_of_assumption2 hg
  have hxhat_vi := (isQPSolution_iff_inner_le hconv what xhat).mp
    (isQPSolution_qpSolution hg hne what)
  obtain ⟨ρ, hρ, L, hL, htaylor⟩ := exists_quadratic_lower_bound_of_contDiffAt hf
  have hfx_decomp : fx = c⁻¹ • Δwhat + β • e1 := by
    have hproj : smoothedOrthProj xhat what fx = fx - β • e1 :=
      smoothedOrthProj_apply_eq_sub xhat what fx
    have hc_inv : c⁻¹ • Δwhat = smoothedOrthProj xhat what fx := by
      dsimp [Δwhat]
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rw [hc_inv, hproj, sub_add_cancel]
  let M : ℝ := 2 * |β| + L
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let ε₁ : ℝ := ρ / (‖Δwhat‖ + 1)
  let ε₂ : ℝ := c⁻¹ / (M + 1)
  have hε : 0 < min ε₁ ε₂ := lt_min (div_pos hρ (by positivity))
    (div_pos (inv_pos.mpr hc) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  have ht_pos : 0 < t := ht.1
  have ht_lt1 : t < ε₁ := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht_lt2 : t < ε₂ := lt_of_lt_of_le ht.2 (min_le_right _ _)
  let xt := qpSolution g (what + t • Δwhat)
  let δ := xt - xhat
  have hxt_vi := (isQPSolution_iff_inner_le hconv (what + t • Δwhat) xt).mp
    (isQPSolution_qpSolution hg hne (what + t • Δwhat))
  have hvi1 : ⟪what - xhat, δ⟫_ℝ ≤ 0 := hxhat_vi.2 xt hxt_vi.1
  have hvi2 : ⟪(what + t • Δwhat) - xt, xhat - xt⟫_ℝ ≤ 0 := hxt_vi.2 xhat hxhat_vi.1
  have hvi_comb : ‖δ‖ ^ 2 - ⟪what - xhat, δ⟫_ℝ ≤ t * ⟪Δwhat, δ⟫_ℝ := by
    have hsub1 : (what + t • Δwhat) - xt = (what - xhat) + t • Δwhat - δ := by dsimp [δ]; abel
    have hsub2 : xhat - xt = -δ := by dsimp [δ]; abel
    rw [hsub1, hsub2, inner_neg_right, inner_sub_left, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq] at hvi2
    linarith
  have hδ_sq : ‖δ‖ ^ 2 ≤ t * ⟪Δwhat, δ⟫_ℝ := by linarith
  have hinner_dw_nonneg : 0 ≤ ⟪Δwhat, δ⟫_ℝ :=
    nonneg_of_mul_nonneg_right ((sq_nonneg ‖δ‖).trans hδ_sq) ht_pos
  have he1_eq : e1 = (2 : ℝ) • (what - xhat) := gradient_qpObjective xhat what
  have he1_nonneg : 0 ≤ -⟪e1, δ⟫_ℝ := by
    rw [he1_eq, real_inner_smul_left]
    linarith
  have he1_upper : -⟪e1, δ⟫_ℝ ≤ 2 * t * ⟪Δwhat, δ⟫_ℝ := by
    rw [he1_eq, real_inner_smul_left]
    have hsq : 0 ≤ ‖δ‖ ^ 2 := sq_nonneg _
    linarith
  have hδ_norm_le : ‖δ‖ ≤ t * ‖Δwhat‖ := by
    by_cases hδ0 : δ = 0
    · rw [hδ0, norm_zero]; positivity
    · have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ0
      have hcs : ⟪Δwhat, δ⟫_ℝ ≤ ‖Δwhat‖ * ‖δ‖ := real_inner_le_norm Δwhat δ
      have hsq_le : ‖δ‖ * ‖δ‖ ≤ (t * ‖Δwhat‖) * ‖δ‖ := by
        calc
          ‖δ‖ * ‖δ‖ = ‖δ‖ ^ 2 := (sq ‖δ‖).symm
          _ ≤ t * ⟪Δwhat, δ⟫_ℝ := hδ_sq
          _ ≤ t * (‖Δwhat‖ * ‖δ‖) := mul_le_mul_of_nonneg_left hcs ht_pos.le
          _ = (t * ‖Δwhat‖) * ‖δ‖ := by ring
      exact le_of_mul_le_mul_right hsq_le hδ_pos
  have hxt_ball : xt ∈ Metric.ball xhat ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖xt - xhat‖ ≤ t * ‖Δwhat‖ := hδ_norm_le
      _ ≤ t * (‖Δwhat‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
      _ < ε₁ * (‖Δwhat‖ + 1) := mul_lt_mul_of_pos_right ht_lt1 (by positivity)
      _ = ρ := div_mul_cancel₀ ρ (by positivity)
  have hquad := htaylor xt hxt_ball
  have hfx_inner : ⟪fx, δ⟫_ℝ = c⁻¹ * ⟪Δwhat, δ⟫_ℝ + β * ⟪e1, δ⟫_ℝ := by
    rw [hfx_decomp, inner_add_left, real_inner_smul_left Δwhat, real_inner_smul_left e1]
  have hβ_bound : -2 * |β| * t * ⟪Δwhat, δ⟫_ℝ ≤ β * ⟪e1, δ⟫_ℝ := by
    have h1 : -|β| * (-⟪e1, δ⟫_ℝ) ≤ (-β) * (-⟪e1, δ⟫_ℝ) :=
      mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self β)) he1_nonneg
    have h2 : |β| * (-⟪e1, δ⟫_ℝ) ≤ |β| * (2 * t * ⟪Δwhat, δ⟫_ℝ) :=
      mul_le_mul_of_nonneg_left he1_upper (abs_nonneg β)
    linarith
  have hL_bound : L * ‖δ‖ ^ 2 ≤ L * (t * ⟪Δwhat, δ⟫_ℝ) :=
    mul_le_mul_of_nonneg_left hδ_sq hL
  have hcoeff_nonneg : 0 ≤ c⁻¹ - M * t := by
    have ht_M : M * t ≤ c⁻¹ := by
      calc
        M * t ≤ (M + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
        _ ≤ (M + 1) * ε₂ := mul_le_mul_of_nonneg_left ht_lt2.le (by positivity)
        _ = c⁻¹ := mul_div_cancel₀ c⁻¹ (by positivity)
    linarith
  have hprod_nonneg : 0 ≤ (c⁻¹ - M * t) * ⟪Δwhat, δ⟫_ℝ :=
    mul_nonneg hcoeff_nonneg hinner_dw_nonneg
  have hdiff_ge : (c⁻¹ - M * t) * ⟪Δwhat, δ⟫_ℝ ≤ f xt w - f xhat w := by
    change ⟪fx, δ⟫_ℝ - L * ‖δ‖ ^ 2 ≤ f xt w - f xhat w at hquad
    rw [hfx_inner] at hquad
    dsimp [M]
    linarith
  linarith

/-- Non-decreasing task performance under the exact locally smoothed QP Jacobian adjoint update on
any general closed convex feasible set satisfying `SatisfiesAssumption1` and
`SatisfiesAssumption2`: setting
$\Delta\hat{w} = (\nabla_{\hat{w}} x^\ast_r(\hat{w}))^\ast \nabla_x f(\hat{x}, w)$ for any
smoothing radius $r > 0$ satisfies
$f(x^\ast_{\mathrm{QP}}(\hat{w}), w) \le f(x^\ast_{\mathrm{QP}}(\hat{w} + t \Delta\hat{w}), w)$
for all sufficiently small $t > 0$ (covering both $\hat{w} \neq \hat{x}$ and $\hat{w} = \hat{x}$).
-/
theorem eventually_trueObjective_qpSolution_ge_of_localSmoothed {n l : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : SatisfiesAssumption1 f) (hg : SatisfiesAssumption2 g)
    (hne : (feasibleSet g).Nonempty) {r : ℝ} (hr : 0 < r)
    (what : EuclideanSpace ℝ (Fin n)) (w : W) :
    let xhat := qpSolution g what
    let fx := ∇ (fun x ↦ f x w) xhat
    let Δwhat := (fderiv ℝ (localSmoothedSolution xhat what r) what).adjoint fx
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      f (qpSolution g what) w ≤ f (qpSolution g (what + t • Δwhat)) w := by
  intro xhat fx Δwhat
  have hf_at : ContDiffAt ℝ 2 (fun x ↦ f x w) xhat := (hf w).2.contDiffAt
  by_cases hwx : what = xhat
  · have hΔ : Δwhat = (1 : ℝ) • smoothedOrthProj xhat what fx := by
      dsimp [Δwhat]
      rw [(hasFDerivAt_localSmoothedSolution_self hr hwx).fderiv,
        ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, one_smul,
        smoothedOrthProj_apply_eq_sub, gradient_qpObjective, hwx, sub_self, smul_zero,
        smul_zero, sub_zero]
    rw [hΔ]
    exact eventually_trueObjective_qpSolution_ge_of_smoothedUpdate hg hne hf_at zero_lt_one
  · have hscale_pos : 0 < r / (r + ‖what - xhat‖) :=
      div_pos hr (add_pos_of_pos_of_nonneg hr (norm_nonneg _))
    have hΔ : Δwhat = (r / (r + ‖what - xhat‖)) • smoothedOrthProj xhat what fx := by
      dsimp [Δwhat]
      rw [fderiv_localSmoothedSolution_eq hr hwx, map_smul,
        adjoint_smoothedOrthProj, smul_apply]
    rw [hΔ]
    exact eventually_trueObjective_qpSolution_ge_of_smoothedUpdate hg hne hf_at hscale_pos

/-! ### Section 3.4: Projection Distance Regularization and Algorithm 1 Training Step -/

/-- The projection distance regularization penalty $p(\hat{w}) = \alpha \|\hat{x} - \hat{w}\|_2^2$
has gradient $\nabla_{\hat{w}} p(\hat{w}) = 2 \alpha (\hat{w} - \hat{x})$ with respect to
$\hat{w}$. -/
theorem hasGradientAt_projDistPenalty {n : ℕ}
    (α : ℝ) (xhat what : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (projDistPenalty α xhat) ((2 * α) • (what - xhat)) what := by
  have hfun : projDistPenalty α xhat = fun w ↦ α * ‖w - xhat‖ ^ 2 := by
    ext w; simp [projDistPenalty_apply, norm_sub_rev]
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w - xhat)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) what :=
    (hasFDerivAt_id what).sub_const xhat
  refine ((hsub.norm_sq).const_mul α).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, toDual_apply_apply,
    real_inner_smul_left, inner_sub_left, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The gradient $\nabla_{\hat{w}} p(\hat{w})$ of the projection distance penalty equals
$2 \alpha (\hat{w} - \hat{x})$. -/
theorem gradient_projDistPenalty {n : ℕ} (α : ℝ) (xhat what : EuclideanSpace ℝ (Fin n)) :
    ∇ (projDistPenalty α xhat) what = (2 * α) • (what - xhat) :=
  (hasGradientAt_projDistPenalty α xhat what).gradient

/-- The negative-gradient projection distance regularization perturbation
$\Delta\hat{w}^{\mathrm{reg}} = -\nabla_{\hat{w}} p(\hat{w}) = 2 \alpha (\hat{x} - \hat{w})$. -/
noncomputable def regPerturbation {n : ℕ}
    (α : ℝ) (xhat what : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 * α) • (xhat - what)

theorem regPerturbation_def {n : ℕ} (α : ℝ) (xhat what : EuclideanSpace ℝ (Fin n)) :
    regPerturbation α xhat what = (2 * α) • (xhat - what) := by rfl

@[simp, grind =]
theorem regPerturbation_apply {n : ℕ} (α : ℝ) (xhat what : EuclideanSpace ℝ (Fin n)) :
    regPerturbation α xhat what = (2 * α) • (xhat - what) := by rfl

/-- The regularization perturbation $\Delta\hat{w}^{\mathrm{reg}} = 2 \alpha (\hat{x} - \hat{w})$
is parallel to the internal gradient $e_1 = \nabla_x f_{\mathrm{QP}}(\hat{x}, \hat{w}) =
2 (\hat{w} - \hat{x})$ and points in the opposite direction:
$\Delta\hat{w}^{\mathrm{reg}} = -\alpha \nabla_x f_{\mathrm{QP}}(\hat{x}, \hat{w})$. -/
theorem regPerturbation_eq_neg_smul_internalGrad {n : ℕ}
    (α : ℝ) (xhat what : EuclideanSpace ℝ (Fin n)) :
    regPerturbation α xhat what = (-α) • ∇ (fun x ↦ qpObjective x what) xhat := by
  rw [regPerturbation_def, gradient_qpObjective, smul_smul, ← neg_sub what xhat, smul_neg,
    ← neg_smul]
  ring_nf

/-- The smoothed task perturbation $P_{e_1^\perp}(v)$ and the projection-distance regularization
perturbation $\Delta\hat{w}^{\mathrm{reg}}$ act in mutually orthogonal subspaces ($e_1^\perp$ and
$\mathbb{R} \cdot e_1$): their inner product vanishes for every vector $v \in \mathbb{R}^n$. -/
theorem inner_smoothedOrthProj_regPerturbation_eq_zero {n : ℕ}
    (α : ℝ) (xhat what v : EuclideanSpace ℝ (Fin n)) :
    ⟪smoothedOrthProj xhat what v, regPerturbation α xhat what⟫_ℝ = 0 := by
  rw [regPerturbation_eq_neg_smul_internalGrad, real_inner_smul_right, smoothedOrthProj_def]
  have horth : ⟪(ℝ ∙ ∇ (fun x ↦ qpObjective x what) xhat)ᗮ.starProjection v,
      ∇ (fun x ↦ qpObjective x what) xhat⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (Submodule.starProjection_apply_mem _ v)
  rw [horth, mul_zero]

/-- Complete parameter update step $\theta \gets \theta + \eta \Delta\theta$ of the smoothed QP
training algorithm for a single problem instance $(o, w)$, combining the QP decision
$\hat{x} = x^\ast_{\mathrm{QP}}(\phi_\theta(o))$, the smoothed task perturbation
$\Delta\hat{w} = P_{e_1^\perp}(\nabla_x f(\hat{x}, w))$, the projection distance regularization
perturbation $\Delta\hat{w}^{\mathrm{reg}} = 2 \alpha (\hat{x} - \hat{w})$, and the model Jacobian
pullback $(\nabla_\theta \phi_\theta(o))^\ast(\Delta\hat{w} + \Delta\hat{w}^{\mathrm{reg}})$. -/
noncomputable def smoothedTrainingStep {n m l : ℕ} {O W : Type*}
    (f : EuclideanSpace ℝ (Fin n) → W → ℝ) (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (φ : EuclideanSpace ℝ (Fin m) → O → EuclideanSpace ℝ (Fin n))
    (α η : ℝ) (o : O) (w : W) (θ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  let what := φ θ o
  let xhat := qpSolution g what
  let fx := ∇ (fun x ↦ f x w) xhat
  let Δwhat := smoothedOrthProj xhat what fx
  let ΔwhatReg := regPerturbation α xhat what
  let Δθ := (fderiv ℝ (fun θ' ↦ φ θ' o) θ).adjoint (Δwhat + ΔwhatReg)
  θ + η • Δθ

theorem smoothedTrainingStep_def {n m l : ℕ} {O W : Type*}
    (f : EuclideanSpace ℝ (Fin n) → W → ℝ) (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (φ : EuclideanSpace ℝ (Fin m) → O → EuclideanSpace ℝ (Fin n))
    (α η : ℝ) (o : O) (w : W) (θ : EuclideanSpace ℝ (Fin m)) :
    smoothedTrainingStep f g φ α η o w θ =
      θ + η • (fderiv ℝ (fun θ' ↦ φ θ' o) θ).adjoint
        (smoothedOrthProj (qpSolution g (φ θ o)) (φ θ o)
          (∇ (fun x ↦ f x w) (qpSolution g (φ θ o))) +
          regPerturbation α (qpSolution g (φ θ o)) (φ θ o)) := by rfl

@[simp, grind =]
theorem smoothedTrainingStep_apply {n m l : ℕ} {O W : Type*}
    (f : EuclideanSpace ℝ (Fin n) → W → ℝ) (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (φ : EuclideanSpace ℝ (Fin m) → O → EuclideanSpace ℝ (Fin n))
    (α η : ℝ) (o : O) (w : W) (θ : EuclideanSpace ℝ (Fin m)) :
    smoothedTrainingStep f g φ α η o w θ =
      θ + η • (fderiv ℝ (fun θ' ↦ φ θ' o) θ).adjoint
        (smoothedOrthProj (qpSolution g (φ θ o)) (φ θ o)
          (∇ (fun x ↦ f x w) (qpSolution g (φ θ o))) +
          regPerturbation α (qpSolution g (φ θ o)) (φ θ o)) := by rfl

/-- Omitting the square on $\|e_1\|_2$ in the orthogonal-projection formula destroys orthogonality
to $e_1$: whenever $\langle f_x, e_1 \rangle \neq 0$ and $\|e_1\|_2 \neq 1$, the residual
$f_x - \frac{\langle f_x, e_1 \rangle}{\|e_1\|_2} e_1$ has nonzero inner product
$\langle f_x, e_1 \rangle (1 - \|e_1\|_2) \neq 0$ with $e_1$. -/
theorem not_inner_unsquared_proj_eq_zero {n : ℕ} {fx e1 : EuclideanSpace ℝ (Fin n)}
    (hinner : ⟪fx, e1⟫_ℝ ≠ 0) (hnorm : ‖e1‖ ≠ 1) :
    ⟪fx - (⟪fx, e1⟫_ℝ / ‖e1‖) • e1, e1⟫_ℝ ≠ 0 := by
  have he1_ne : ‖e1‖ ≠ 0 := by
    intro h0
    exact hinner (by rw [norm_eq_zero.mp h0, inner_zero_right])
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hsimp : ⟪fx, e1⟫_ℝ - ⟪fx, e1⟫_ℝ / ‖e1‖ * ‖e1‖ ^ 2 = ⟪fx, e1⟫_ℝ * (1 - ‖e1‖) := by
    field_simp [he1_ne]
  rw [hsimp]
  exact mul_ne_zero hinner (sub_ne_zero.mpr (Ne.symm hnorm))

end Papers.arxiv_2307_16304
