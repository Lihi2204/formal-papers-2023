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

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2307_16304.Defs

/-!
# Quadratic Programming Approximation and Jacobian Analysis

This module formalizes the quadratic programming (QP) decision approximation, its Euclidean
projection variational characterization, firm nonexpansiveness, KKT sufficiency, local constancy
along the active normal span under strict complementary slackness, and exact Fréchet derivative
representation for affine active constraints from Section 3.2 and Appendix A of Grigorii Veviurko,
Wendelin Böhmer, and Mathijs de Weerdt, *You Shall Pass: Dealing with the Zero-Gradient Problem in
Predict and Optimize for Convex Optimization* (`arXiv:2307.16304v2`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16304.strictConcaveOn_qpObjective`,
  `Papers.arxiv_2307_16304.concaveOn_qpObjective`,
  `Papers.arxiv_2307_16304.satisfiesAssumption1_qpObjective`,
  `Papers.arxiv_2307_16304.satisfiesAssumption3_qpObjective`: strict concavity and smoothness of
  the quadratic programming objective $f_{\mathrm{QP}}(x, \hat{w}) = -\|x - \hat{w}\|_2^2$.
* `Papers.arxiv_2307_16304.isQPSolution_iff_inner_le`,
  `Papers.arxiv_2307_16304.unique_isQPSolution`,
  `Papers.arxiv_2307_16304.existsUnique_isQPSolution`,
  `Papers.arxiv_2307_16304.qpSolution`,
  `Papers.arxiv_2307_16304.range_qpSolution_eq_feasibleSet`,
  `Papers.arxiv_2307_16304.norm_qpSolution_sub_sq_le_inner`: variational inequality, existence,
  uniqueness, surjectivity onto $\mathcal{C}$, and firm nonexpansiveness of the QP projection
  operator $x^\ast_{\mathrm{QP}}(\hat{w})$.
* `Papers.arxiv_2307_16304.isQPSolution_of_gradient_mem_gradientCone`,
  `Papers.arxiv_2307_16304.IsKKTMultiplier.isQPSolution`,
  `Papers.arxiv_2307_16304.qpSolution_eq_self_near_of_mem_interior`,
  `Papers.arxiv_2307_16304.hasFDerivAt_qpSolution_of_mem_interior`,
  `Papers.arxiv_2307_16304.qpSolution_eventually_const_along_gradientConeSpan`,
  `Papers.arxiv_2307_16304.hasDerivAt_qpSolution_zero_of_mem_gradientConeSpan`: KKT sufficiency
  and local constancy of $x^\ast_{\mathrm{QP}}$ along perturbations in $\mathcal{N}(\hat{x})$ under
  strict complementary slackness for general convex constraints.
* `Papers.arxiv_2307_16304.IsAffineConstraintSystem`,
  `Papers.arxiv_2307_16304.eventually_qpSolution_eq_of_affine`,
  `Papers.arxiv_2307_16304.hasFDerivAt_qpSolution_of_affine`,
  `Papers.arxiv_2307_16304.fderiv_qpSolution_eq_starProjection`,
  `Papers.arxiv_2307_16304.fderiv_qpSolution_apply_of_mem_gradientConeSpan`,
  `Papers.arxiv_2307_16304.fderiv_qpSolution_apply_of_mem_orth`: exact orthogonal projection
  representation $\nabla_{\hat{w}} x^\ast_{\mathrm{QP}}(\hat{w}) = P_{\mathcal{N}(\hat{x})^\perp}$
  for affine constraints under strict complementary slackness.

## Source correspondence

* Section 3.2 (`\label{eq:qp}`, Appendix A Proof of Lemma 3.9):
  `strictConcaveOn_qpObjective`, `existsUnique_isQPSolution`, `qpSolution`,
  `range_qpSolution_eq_feasibleSet`, `qpSolution_eventually_const_along_gradientConeSpan`,
  `hasFDerivAt_qpSolution_of_affine`, `fderiv_qpSolution_apply_of_mem_gradientConeSpan`,
  `fderiv_qpSolution_apply_of_mem_orth`.

## Formalization Notes

For general nonlinear convex constraints $g_i(x) \le 0$, directional derivatives of
$x^\ast_{\mathrm{QP}}(\hat{w})$ along $\mathcal{N}(\hat{x})$ vanish as claimed
(`qpSolution_eventually_const_along_gradientConeSpan`), and for affine constraints the Jacobian
equals the orthogonal projection $P_{\mathcal{N}(\hat{x})^\perp}$ with eigenvalues $0$ on
$\mathcal{N}(\hat{x})$ and $1$ on $\mathcal{N}(\hat{x})^\perp$
(`hasFDerivAt_qpSolution_of_affine`). When the active boundary has positive curvature, tangential
eigenvalues are strictly smaller than $1$; see
`Papers.arxiv_2307_16304.not_fderiv_qpSolution_eq_id_on_orth_unitDisk` in
`Papers/arxiv_2307_16304/LocalSmoothing.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_16304

open Set Finset Filter InnerProductSpace
open scoped Topology Gradient RealInnerProductSpace

/-! ### Section 3.2: Quadratic Programming Approximation -/

/-- Exact convexity identity for the squared Euclidean norm: for $a + b = 1$,
$a \|u\|_2^2 + b \|v\|_2^2 - \|a u + b v\|_2^2 = a b \|u - v\|_2^2$. -/
private theorem norm_sq_convex_combination_sub {n : ℕ} (u v : EuclideanSpace ℝ (Fin n))
    {a b : ℝ} (hab : a + b = 1) :
    a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
  have h1 : ‖a • u + b • v‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]; ring
  have h2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have hb : b = 1 - a := by linarith
  rw [h1, h2, hb]; ring

/-- For every prediction $\hat{w} \in \mathbb{R}^n$, the quadratic programming internal objective
$x \mapsto f_{\mathrm{QP}}(x, \hat{w}) = -\|x - \hat{w}\|_2^2$ is strictly concave on
$\mathbb{R}^n$. -/
theorem strictConcaveOn_qpObjective {n : ℕ} (what : EuclideanSpace ℝ (Fin n)) :
    StrictConcaveOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ qpObjective x what) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [qpObjective_apply, smul_eq_mul]
  have hcomb : a • x + b • y - what = a • (x - what) + b • (y - what) := by
    calc
      a • x + b • y - what = a • x + b • y - (a + b) • what := by rw [hab, one_smul]
      _ = a • (x - what) + b • (y - what) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hcomb]
  have hid := norm_sq_convex_combination_sub (x - what) (y - what) hab
  rw [sub_sub_sub_cancel_right x y what] at hid
  have hpos : 0 < a * b * ‖x - y‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
  linarith

/-- For every prediction $\hat{w} \in \mathbb{R}^n$, the quadratic programming internal objective
$x \mapsto f_{\mathrm{QP}}(x, \hat{w})$ is concave on $\mathbb{R}^n$. -/
theorem concaveOn_qpObjective {n : ℕ} (what : EuclideanSpace ℝ (Fin n)) :
    ConcaveOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ qpObjective x what) :=
  (strictConcaveOn_qpObjective what).concaveOn

/-- The quadratic programming internal objective
$f_{\mathrm{QP}}(x, \hat{w}) = -\|x - \hat{w}\|_2^2$ satisfies `SatisfiesAssumption1`
(concavity and $C^2$ smoothness in $x$). -/
theorem satisfiesAssumption1_qpObjective {n : ℕ} :
    SatisfiesAssumption1
      (qpObjective : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) := fun what ↦ by
  refine ⟨concaveOn_qpObjective what, ?_⟩
  change ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ -‖x - what‖ ^ 2)
  exact ((contDiff_id.sub contDiff_const).norm_sq ℝ).neg

/-- The quadratic programming internal objective
$f_{\mathrm{QP}}(x, \hat{w}) = -\|x - \hat{w}\|_2^2$ satisfies `SatisfiesAssumption3`
($C^2$ smoothness in $\hat{w}$). -/
theorem satisfiesAssumption3_qpObjective {n : ℕ} :
    SatisfiesAssumption3
      (qpObjective : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) := fun x ↦ by
  change ContDiff ℝ 2 (fun what : EuclideanSpace ℝ (Fin n) ↦ -‖x - what‖ ^ 2)
  exact ((contDiff_const.sub contDiff_id).norm_sq ℝ).neg

/-- When the feasible set $\mathcal{C}$ is convex, a point $x \in \mathbb{R}^n$ solves the QP
internal problem $\arg\max_{y \in \mathcal{C}} -\|y - \hat{w}\|_2^2$ if and only if $x \in
\mathcal{C}$ and $x$ satisfies the Hilbert projection variational inequality
$\langle \hat{w} - x, y - x \rangle \le 0$ for all $y \in \mathcal{C}$. -/
theorem isQPSolution_iff_inner_le {n l : ℕ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : Convex ℝ (feasibleSet g)) (what x : EuclideanSpace ℝ (Fin n)) :
    IsQPSolution g what x ↔
      x ∈ feasibleSet g ∧ ∀ y ∈ feasibleSet g, ⟪what - x, y - x⟫_ℝ ≤ 0 := by
  rw [isQPSolution_def, isInternalSolution_def]
  simp only [qpObjective_apply, neg_le_neg_iff]
  refine and_congr_right fun hx ↦ ⟨fun hle y hy ↦ ?_, fun hinner y hy ↦ ?_⟩
  · let p := ⟪what - x, y - x⟫_ℝ
    let q := ‖y - x‖ ^ 2
    have hθ (θ : ℝ) (hθ₁ : 0 < θ) (hθ₂ : θ ≤ 1) : 2 * p ≤ θ * q := by
      have hz : θ • y + (1 - θ) • x ∈ feasibleSet g :=
        hconv hy hx hθ₁.le (sub_nonneg.mpr hθ₂) (add_sub_cancel _ _)
      have hsq : ‖x - what‖ ^ 2 ≤ ‖(θ • y + (1 - θ) • x) - what‖ ^ 2 := hle _ hz
      have hsub : (θ • y + (1 - θ) • x) - what = (x - what) + θ • (y - x) := by
        rw [sub_smul, smul_sub, one_smul]; abel
      rw [hsub, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs] at hsq
      have hp : ⟪x - what, y - x⟫_ℝ = -p := by dsimp [p]; rw [← inner_neg_left, neg_sub]
      rw [hp] at hsq
      have hmul : 0 ≤ θ * (θ * q - 2 * p) := by dsimp [q]; linarith
      have hnonneg : 0 ≤ θ * q - 2 * p := nonneg_of_mul_nonneg_right hmul hθ₁
      linarith
    by_cases hq : q = 0
    · have h1 := hθ 1 zero_lt_one le_rfl; rw [hq, mul_zero] at h1; linarith
    · have hq_pos : 0 < q := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hq)
      by_contra hp; rw [not_le] at hp
      let θ := min (1 : ℝ) (p / q)
      have h1 : 2 * p ≤ θ * q := hθ θ (lt_min zero_lt_one (div_pos hp hq_pos)) (min_le_left _ _)
      have h2 : θ * q ≤ p := by
        calc
          θ * q ≤ (p / q) * q := mul_le_mul_of_nonneg_right (min_le_right _ _) hq_pos.le
          _ = p := div_mul_cancel₀ p hq
      linarith
  · have hsub : y - what = (x - what) + (y - x) := by abel
    have hp : ⟪x - what, y - x⟫_ℝ = -⟪what - x, y - x⟫_ℝ := by rw [← inner_neg_left, neg_sub]
    have hle := hinner y hy
    have hsq : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
    rw [hsub, norm_add_sq_real, hp]; linarith

/-- If the feasible set $\mathcal{C}$ is convex, the QP internal solution $x^\ast_{\mathrm{QP}}
(\hat{w})$ is unique whenever it exists. -/
theorem unique_isQPSolution {n l : ℕ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : Convex ℝ (feasibleSet g)) {what x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : IsQPSolution g what x₁) (hx₂ : IsQPSolution g what x₂) : x₁ = x₂ := by
  rw [isQPSolution_iff_inner_le hconv] at hx₁ hx₂
  have h1 : ⟪what - x₁, x₂ - x₁⟫_ℝ ≤ 0 := hx₁.2 x₂ hx₂.1
  have h2 : ⟪what - x₂, x₁ - x₂⟫_ℝ ≤ 0 := hx₂.2 x₁ hx₁.1
  have h_id : ‖x₁ - x₂‖ ^ 2 = ⟪what - x₁, x₂ - x₁⟫_ℝ + ⟪what - x₂, x₁ - x₂⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    have h_neg : x₂ - x₁ = -(x₁ - x₂) := by abel
    have h_sub : (what - x₂) - (what - x₁) = x₁ - x₂ := by abel
    rw [h_neg, inner_neg_right, ← sub_eq_neg_add, ← inner_sub_left, h_sub]
  have hzero : ‖x₁ - x₂‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- Under `SatisfiesAssumption2` and nonemptiness of the feasible set $\mathcal{C}$, for every
prediction $\hat{w} \in \mathbb{R}^n$ there exists a unique QP internal solution
$x^\ast_{\mathrm{QP}}(\hat{w}) \in \mathcal{C}$. -/
theorem existsUnique_isQPSolution {n l : ℕ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : SatisfiesAssumption2 g) (hne : (feasibleSet g).Nonempty)
    (what : EuclideanSpace ℝ (Fin n)) : ∃! x : EuclideanSpace ℝ (Fin n), IsQPSolution g what x := by
  have hconv : Convex ℝ (feasibleSet g) := convex_feasibleSet_of_assumption2 hg
  have hcomp : IsComplete (feasibleSet g) := (isClosed_feasibleSet_of_assumption2 hg).isComplete
  obtain ⟨x, hx, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hcomp hconv what
  have hsol : IsQPSolution g what x :=
    (isQPSolution_iff_inner_le hconv what x).mpr
      ⟨hx, (norm_eq_iInf_iff_real_inner_le_zero hconv hx).mp hmin⟩
  exact ⟨x, hsol, fun y hy ↦ unique_isQPSolution hconv hy hsol⟩

/-- The quadratic programming decision operator $x^\ast_{\mathrm{QP}}(\hat{w})$, selecting the
Euclidean projection of $\hat{w}$ onto the feasible set $\mathcal{C}$. -/
noncomputable def qpSolution {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (what : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Classical.epsilon (fun x ↦ IsQPSolution g what x)

theorem qpSolution_def {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (what : EuclideanSpace ℝ (Fin n)) :
    qpSolution g what = Classical.epsilon (fun x ↦ IsQPSolution g what x) := by rfl

/-- If a QP solution exists for $\hat{w}$, then `qpSolution g what` satisfies `IsQPSolution`. -/
theorem isQPSolution_qpSolution_of_exists {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} {what : EuclideanSpace ℝ (Fin n)}
    (h : ∃ x, IsQPSolution g what x) : IsQPSolution g what (qpSolution g what) :=
  Classical.epsilon_spec h

/-- Under `SatisfiesAssumption2` and nonemptiness of $\mathcal{C}$, `qpSolution g what` is the
optimal QP solution for $\hat{w}$. -/
theorem isQPSolution_qpSolution {n l : ℕ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : SatisfiesAssumption2 g) (hne : (feasibleSet g).Nonempty)
    (what : EuclideanSpace ℝ (Fin n)) : IsQPSolution g what (qpSolution g what) :=
  isQPSolution_qpSolution_of_exists (existsUnique_isQPSolution hg hne what).exists

/-- Under `SatisfiesAssumption2` and nonemptiness of $\mathcal{C}$, `qpSolution g what` lies in the
feasible set $\mathcal{C}$. -/
theorem qpSolution_mem_feasibleSet {n l : ℕ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : SatisfiesAssumption2 g) (hne : (feasibleSet g).Nonempty)
    (what : EuclideanSpace ℝ (Fin n)) : qpSolution g what ∈ feasibleSet g :=
  (isQPSolution_qpSolution hg hne what).1

/-- When $\mathcal{C}$ is convex, any point $x$ satisfying `IsQPSolution g what x` coincides with
`qpSolution g what`. -/
theorem qpSolution_eq_of_isQPSolution {n l : ℕ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : Convex ℝ (feasibleSet g)) {what x : EuclideanSpace ℝ (Fin n)}
    (hx : IsQPSolution g what x) : qpSolution g what = x :=
  unique_isQPSolution hconv (isQPSolution_qpSolution_of_exists ⟨x, hx⟩) hx

/-- Under `SatisfiesAssumption2` and nonemptiness of $\mathcal{C}$, `qpSolution g what = x` holds
if and only if `IsQPSolution g what x`. -/
theorem qpSolution_eq_iff_isQPSolution {n l : ℕ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : SatisfiesAssumption2 g) (hne : (feasibleSet g).Nonempty)
    {what x : EuclideanSpace ℝ (Fin n)} : qpSolution g what = x ↔ IsQPSolution g what x :=
  ⟨fun h ↦ h ▸ isQPSolution_qpSolution hg hne what,
    qpSolution_eq_of_isQPSolution (convex_feasibleSet_of_assumption2 hg)⟩

/-- Every feasible point $x \in \mathcal{C}$ is its own QP solution ($x^\ast_{\mathrm{QP}}(x) = x$).
-/
theorem isQPSolution_self_of_mem {n l : ℕ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ feasibleSet g) : IsQPSolution g x x :=
  (isQPSolution_iff_norm_sub_le g x x).mpr ⟨hx, fun _ _ ↦ by simp⟩

/-- The QP solution operator fixes every point of the feasible set $\mathcal{C}$. -/
theorem qpSolution_self_of_mem {n l : ℕ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ feasibleSet g) : qpSolution g x = x := by
  have hsol := isQPSolution_qpSolution_of_exists ⟨x, isQPSolution_self_of_mem hx⟩
  rw [isQPSolution_iff_norm_sub_le] at hsol
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hsol.2 x hx))

/-- Under `SatisfiesAssumption2` and nonemptiness of $\mathcal{C}$, the range of the QP decision
map $x^\ast_{\mathrm{QP}}$ equals the entire feasible set $\mathcal{C}$:
$\forall x \in \mathcal{C},\, \exists \hat{w},\, x = x^\ast_{\mathrm{QP}}(\hat{w})$. -/
theorem range_qpSolution_eq_feasibleSet {n l : ℕ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : SatisfiesAssumption2 g) (hne : (feasibleSet g).Nonempty) :
    Set.range (qpSolution g) = feasibleSet g := by
  ext x
  exact ⟨fun ⟨what, h⟩ ↦ h ▸ qpSolution_mem_feasibleSet hg hne what,
    fun hx ↦ ⟨x, qpSolution_self_of_mem hx⟩⟩

/-- Firm nonexpansiveness of the QP Euclidean projection operator: for any two predictions
$w_1, w_2 \in \mathbb{R}^n$,
$\|x^\ast_{\mathrm{QP}}(w_2) - x^\ast_{\mathrm{QP}}(w_1)\|_2^2 \le
\langle w_2 - w_1, x^\ast_{\mathrm{QP}}(w_2) - x^\ast_{\mathrm{QP}}(w_1) \rangle$. -/
theorem norm_qpSolution_sub_sq_le_inner {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} (hg : SatisfiesAssumption2 g)
    (hne : (feasibleSet g).Nonempty) (w₁ w₂ : EuclideanSpace ℝ (Fin n)) :
    ‖qpSolution g w₂ - qpSolution g w₁‖ ^ 2 ≤
      ⟪w₂ - w₁, qpSolution g w₂ - qpSolution g w₁⟫_ℝ := by
  have hconv := convex_feasibleSet_of_assumption2 hg
  have h1 := (isQPSolution_iff_inner_le hconv w₁ _).mp (isQPSolution_qpSolution hg hne w₁)
  have h2 := (isQPSolution_iff_inner_le hconv w₂ _).mp (isQPSolution_qpSolution hg hne w₂)
  have hle1 : ⟪w₁ - qpSolution g w₁, qpSolution g w₂ - qpSolution g w₁⟫_ℝ ≤ 0 := h1.2 _ h2.1
  have hle2 : ⟪w₂ - qpSolution g w₂, qpSolution g w₁ - qpSolution g w₂⟫_ℝ ≤ 0 := h2.2 _ h1.1
  have hneg : qpSolution g w₁ - qpSolution g w₂ = -(qpSolution g w₂ - qpSolution g w₁) := by abel
  rw [hneg, inner_neg_right] at hle2
  have hdiff : (w₂ - qpSolution g w₂) - (w₁ - qpSolution g w₁) =
      (w₂ - w₁) - (qpSolution g w₂ - qpSolution g w₁) := by abel
  have hinner : ⟪(w₂ - w₁) - (qpSolution g w₂ - qpSolution g w₁),
      qpSolution g w₂ - qpSolution g w₁⟫_ℝ ≥ 0 := by
    rw [← hdiff, inner_sub_left]; linarith
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hinner
  linarith

/-! ### KKT Sufficiency and Section 3.2 / Appendix A Jacobian Analysis -/

/-- Directional difference quotient limit along $t \to 0^+$ from a Fréchet derivative. -/
private theorem tendsto_slope_of_hasFDerivAt {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hΦ : HasFDerivAt Φ f' x₀)
    (d : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (Φ (x₀ + t • d) - Φ x₀)) (𝓝[>] 0) (𝓝 (f' d)) := by
  by_cases hd : d = 0
  · subst hd
    have h0 : (fun t : ℝ ↦ t⁻¹ * (Φ (x₀ + t • (0 : EuclideanSpace ℝ (Fin n))) - Φ x₀)) =
        fun _ ↦ f' 0 := by ext t; simp
    rw [h0]; exact tendsto_const_nhds
  · have hnorm_ne : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
    have hline : Tendsto (fun t : ℝ ↦ x₀ + t • d) (𝓝[>] 0) (𝓝 x₀) := by
      have hc : Continuous (fun t : ℝ ↦ x₀ + t • d) := by fun_prop
      have h0 : x₀ + (0 : ℝ) • d = x₀ := by simp
      exact (hc.tendsto 0).mono_left inf_le_left |>.trans (by rw [h0])
    have hmul := ((hasFDerivAt_iff_tendsto.mp hΦ).comp hline).const_mul ‖d‖
    rw [mul_zero] at hmul
    have hcongr : (fun t : ℝ ↦ ‖d‖ * (‖(x₀ + t • d) - x₀‖⁻¹ *
        ‖Φ (x₀ + t • d) - Φ x₀ - f' ((x₀ + t • d) - x₀)‖)) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ ‖t⁻¹ * (Φ (x₀ + t • d) - Φ x₀) - f' d‖ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
        ContinuousLinearMap.map_smul, smul_eq_mul]
      have hcancel : ‖d‖ * ((t * ‖d‖)⁻¹ * ‖Φ (x₀ + t • d) - Φ x₀ - t * f' d‖) =
          t⁻¹ * ‖Φ (x₀ + t • d) - Φ x₀ - t * f' d‖ := by
        rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_right_comm ‖d‖ t⁻¹,
          mul_inv_cancel₀ hnorm_ne, one_mul]
      rw [hcancel]
      conv_lhs => rw [← Real.norm_of_nonneg (inv_nonneg.mpr ht.le), ← norm_mul]
      congr 1
      rw [mul_sub, inv_mul_cancel_left₀ ht.ne']
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (hmul.congr' hcongr)

/-- First-order convexity inequality: for any function $\varphi : \mathbb{R}^n \to \mathbb{R}$ that
is convex on $\mathbb{R}^n$ and differentiable at $x$,
$\langle \nabla \varphi(x), y - x \rangle \le \varphi(y) - \varphi(x)$ for all $y \in \mathbb{R}^n$.
-/
private theorem inner_gradient_le_sub_of_convexOn {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    {x : EuclideanSpace ℝ (Fin n)} (hdiff : DifferentiableAt ℝ φ x)
    (y : EuclideanSpace ℝ (Fin n)) : ⟪∇ φ x, y - x⟫_ℝ ≤ φ y - φ x := by
  have hLim := tendsto_slope_of_hasFDerivAt hdiff.hasFDerivAt (y - x)
  have hgrad : fderiv ℝ φ x (y - x) = ⟪∇ φ x, y - x⟫_ℝ := by simp [gradient, toDual_symm_apply]
  rw [hgrad] at hLim
  refine le_of_tendsto hLim ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by rw [sub_smul, smul_sub, one_smul]; abel
  have hφ := hconv.2 (mem_univ x) (mem_univ y) (by linarith [ht.2]) ht.1.le (sub_add_cancel 1 t)
  rw [← hcomb] at hφ
  simp only [smul_eq_mul] at hφ
  rw [inv_mul_le_iff₀ ht.1]; linarith

/-- Sufficiency of the gradient cone condition for the QP problem: if each constraint $g_i$ is
convex and differentiable, $x \in \mathcal{C}$, and $\nabla_x f_{\mathrm{QP}}(x, \hat{w}) \in G(x)$,
then $x$ is the optimal QP solution for $\hat{w}$. -/
theorem isQPSolution_of_gradient_mem_gradientCone {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ i : Fin l, ConvexOn ℝ Set.univ (g i) ∧ Differentiable ℝ (g i))
    {what x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ feasibleSet g)
    (hgrad : ∇ (fun y ↦ qpObjective y what) x ∈ gradientCone g x) : IsQPSolution g what x := by
  have hconv : Convex ℝ (feasibleSet g) := fun u hu v hv a b ha hb hab i ↦ by
    calc
      g i (a • u + b • v) ≤ a • g i u + b • g i v :=
        (hg i).1.2 (mem_univ u) (mem_univ v) ha hb hab
      _ ≤ a • (0 : ℝ) + b • (0 : ℝ) := add_le_add (smul_le_smul_of_nonneg_left (hu i) ha)
        (smul_le_smul_of_nonneg_left (hv i) hb)
      _ = 0 := by simp
  rw [isQPSolution_iff_inner_le hconv]
  refine ⟨hx, fun y hy ↦ ?_⟩
  rcases hgrad with ⟨α, hα, hact, hsum⟩
  rw [gradient_qpObjective] at hsum
  have h2 : 2 * ⟪what - x, y - x⟫_ℝ ≤ 0 := by
    calc
      2 * ⟪what - x, y - x⟫_ℝ = ⟪(2 : ℝ) • (what - x), y - x⟫_ℝ := by rw [real_inner_smul_left]
      _ = ⟪∑ i : Fin l, α i • constraintNormal g i x, y - x⟫_ℝ := by rw [hsum]
      _ = ∑ i : Fin l, α i * ⟪∇ (g i) x, y - x⟫_ℝ := by
        rw [sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, constraintNormal_def]
      _ ≤ ∑ i : Fin l, (0 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : i ∈ activeIndices g x
        · have hgi := inner_gradient_le_sub_of_convexOn (hg i).1 ((hg i).2 x) y
          rw [mem_activeIndices_iff.mp hi, sub_zero] at hgi
          exact mul_nonpos_of_nonneg_of_nonpos (hα i) (hgi.trans (hy i))
        · rw [hact i hi, zero_mul]
      _ = 0 := by simp
  linarith

/-- Any KKT point of the QP problem under `SatisfiesAssumption2` is the unique QP solution. -/
theorem IsKKTMultiplier.isQPSolution {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} (hg : SatisfiesAssumption2 g)
    {xhat what : EuclideanSpace ℝ (Fin n)} {α : Fin l → ℝ}
    (hkkt : IsKKTMultiplier qpObjective g xhat what α) : IsQPSolution g what xhat :=
  isQPSolution_of_gradient_mem_gradientCone hg.1 hkkt.1
    ⟨α, hkkt.2.1, fun _ hi ↦ hkkt.eq_zero_of_not_mem_activeIndices hi, hkkt.2.2.2⟩

/-- If $\hat{w}$ lies in the interior of the feasible set $\mathcal{C}$, then $x^\ast_{\mathrm{QP}}$
coincides with the identity map in a neighborhood of $\hat{w}$. -/
theorem qpSolution_eq_self_near_of_mem_interior {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} {what : EuclideanSpace ℝ (Fin n)}
    (h : what ∈ interior (feasibleSet g)) : ∀ᶠ w in 𝓝 what, qpSolution g w = w := by
  filter_upwards [mem_interior_iff_mem_nhds.mp h] with w hw using qpSolution_self_of_mem hw

/-- If $\hat{w}$ lies in the interior of the feasible set $\mathcal{C}$, then $x^\ast_{\mathrm{QP}}$
has Fréchet derivative equal to the identity operator at $\hat{w}$. -/
theorem hasFDerivAt_qpSolution_of_mem_interior {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} {what : EuclideanSpace ℝ (Fin n)}
    (h : what ∈ interior (feasibleSet g)) :
    HasFDerivAt (qpSolution g) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) what :=
  (hasFDerivAt_id what).congr_of_eventuallyEq (qpSolution_eq_self_near_of_mem_interior h)

/-- Every vector $v \in \mathcal{N}(\hat{x}) = \mathrm{gradientConeSpan}(g, \hat{x})$ can be
represented as a linear combination $\sum_{i=1}^l \delta_i n_i(\hat{x})$ whose coefficients
$\delta_i$ vanish on all inactive constraints $i \notin I(\hat{x})$. -/
theorem exists_sum_eq_of_mem_gradientConeSpan {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} {x v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ gradientConeSpan g x) :
    ∃ δ : Fin l → ℝ, (∀ i, i ∉ activeIndices g x → δ i = 0) ∧
      v = ∑ i : Fin l, δ i • constraintNormal g i x := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i₀, hi₀, rfl⟩
    refine ⟨fun i ↦ if i = i₀ then 1 else 0, fun i hi ↦ ?_, by simp⟩
    have hne : i ≠ i₀ := fun h ↦ hi (h ▸ hi₀)
    simp [hne]
  · exact ⟨0, fun _ _ ↦ rfl, by simp⟩
  · rintro u₁ u₂ - - ⟨δ₁, hδ₁, rfl⟩ ⟨δ₂, hδ₂, rfl⟩
    exact ⟨fun i ↦ δ₁ i + δ₂ i, fun i hi ↦ by simp [hδ₁ i hi, hδ₂ i hi],
      by simp [add_smul, Finset.sum_add_distrib]⟩
  · rintro c u - ⟨δ, hδ, rfl⟩
    exact ⟨fun i ↦ c * δ i, fun i hi ↦ by simp [hδ i hi],
      by simp [mul_smul, ← Finset.smul_sum]⟩

/-- Under `SatisfiesAssumption2` and strict complementary slackness at $(\hat{x}, \hat{w})$, for
every perturbation direction $\Delta\hat{w} \in \mathcal{N}(\hat{x})$ there exists $\epsilon > 0$
such that for all $|t| < \epsilon$, $\hat{x}$ remains the unique QP optimal solution for
$\hat{w} + t \Delta\hat{w}$. -/
theorem qpSolution_eventually_const_along_gradientConeSpan {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} (hg : SatisfiesAssumption2 g)
    {xhat what : EuclideanSpace ℝ (Fin n)} {α : Fin l → ℝ}
    (hscs : HasStrictComplementarySlackness qpObjective g xhat what α)
    {dw : EuclideanSpace ℝ (Fin n)} (hdw : dw ∈ gradientConeSpan g xhat) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε →
      IsQPSolution g (what + t • dw) xhat ∧ qpSolution g (what + t • dw) = xhat := by
  obtain ⟨δ, hδ_inact, hdw_eq⟩ := exists_sum_eq_of_mem_gradientConeSpan hdw
  have h_ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : Fin l, 0 ≤ α i + 2 * t * δ i := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ activeIndices g xhat
    · have hcont : ContinuousAt (fun t : ℝ ↦ α i + 2 * t * δ i) 0 := by fun_prop
      have hpos : 0 < α i + 2 * (0 : ℝ) * δ i := by simpa using hscs.2 i hi
      filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with t ht using ht.le
    · filter_upwards with t
      rw [hscs.1.eq_zero_of_not_mem_activeIndices hi, hδ_inact i hi]
      ring_nf; exact le_rfl
  rcases Metric.eventually_nhds_iff.mp h_ev with ⟨ε, hε, hball⟩
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have hαt : ∀ i : Fin l, 0 ≤ α i + 2 * t * δ i := hball (by simpa [Real.dist_eq] using ht)
  have hsol : IsQPSolution g (what + t • dw) xhat := by
    refine isQPSolution_of_gradient_mem_gradientCone hg.1 hscs.1.1 ?_
    refine ⟨fun i ↦ α i + 2 * t * δ i, hαt, fun i hi ↦ ?_, ?_⟩
    · dsimp
      rw [hscs.1.eq_zero_of_not_mem_activeIndices hi, hδ_inact i hi]; ring
    · rw [gradient_qpObjective, add_sub_right_comm, smul_add, smul_smul, ← gradient_qpObjective,
        hscs.1.2.2.2, hdw_eq, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [add_smul, smul_smul]
  exact ⟨hsol, qpSolution_eq_of_isQPSolution (convex_feasibleSet_of_assumption2 hg) hsol⟩

/-- Under `SatisfiesAssumption2` and strict complementary slackness at $(\hat{x}, \hat{w})$, the
directional derivative of $x^\ast_{\mathrm{QP}}$ at $\hat{w}$ along any direction
$\Delta\hat{w} \in \mathcal{N}(\hat{x})$ is zero. -/
theorem hasDerivAt_qpSolution_zero_of_mem_gradientConeSpan {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} (hg : SatisfiesAssumption2 g)
    {xhat what : EuclideanSpace ℝ (Fin n)} {α : Fin l → ℝ}
    (hscs : HasStrictComplementarySlackness qpObjective g xhat what α)
    {dw : EuclideanSpace ℝ (Fin n)} (hdw : dw ∈ gradientConeSpan g xhat) :
    HasDerivAt (fun t : ℝ ↦ qpSolution g (what + t • dw)) 0 0 := by
  obtain ⟨ε, hε, hconst⟩ := qpSolution_eventually_const_along_gradientConeSpan hg hscs hdw
  have hev : (fun t : ℝ ↦ qpSolution g (what + t • dw)) =ᶠ[𝓝 0] fun _ ↦ xhat := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    exact (hconst t (by simpa [Real.dist_eq] using ht)).2
  exact (hasDerivAt_const (0 : ℝ) xhat).congr_of_eventuallyEq hev

/-! ### Exact QP Jacobian for Affine Constraint Systems -/

/-- A constraint family $g : \mathrm{Fin}\ l \to \mathbb{R}^n \to \mathbb{R}$ is an affine
constraint system with normal vectors $a_i \in \mathbb{R}^n$ and right-hand sides $b_i \in
\mathbb{R}$ if $g_i(x) = \langle a_i, x \rangle - b_i$ for all $i$ and $x$. -/
def IsAffineConstraintSystem {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (a : Fin l → EuclideanSpace ℝ (Fin n)) (b : Fin l → ℝ) : Prop :=
  ∀ i x, g i x = ⟪a i, x⟫_ℝ - b i

theorem isAffineConstraintSystem_def {n l : ℕ} (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ)
    (a : Fin l → EuclideanSpace ℝ (Fin n)) (b : Fin l → ℝ) :
    IsAffineConstraintSystem g a b ↔ ∀ i x, g i x = ⟪a i, x⟫_ℝ - b i := by rfl

@[simp, grind =]
theorem isAffineConstraintSystem_iff {n l : ℕ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {a : Fin l → EuclideanSpace ℝ (Fin n)} {b : Fin l → ℝ} :
    IsAffineConstraintSystem g a b ↔ ∀ i x, g i x = ⟪a i, x⟫_ℝ - b i := by rfl

/-- Each constraint $g_i(x) = \langle a_i, x \rangle - b_i$ of an affine constraint system has
constant gradient $\nabla_x g_i(x) = a_i$. -/
theorem IsAffineConstraintSystem.hasGradientAt {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} {a : Fin l → EuclideanSpace ℝ (Fin n)}
    {b : Fin l → ℝ} (haff : IsAffineConstraintSystem g a b) (i : Fin l)
    (x : EuclideanSpace ℝ (Fin n)) : HasGradientAt (g i) (a i) x := by
  have hfun : g i = fun y ↦ ⟪a i, y⟫_ℝ - b i := funext (haff i)
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  exact (((innerSL ℝ (a i)).hasFDerivAt).sub_const (b i)).congr_fderiv (by ext v; rfl)

/-- The constraint normal $n_i(x) = \nabla_x g_i(x)$ of an affine constraint system is constant
and equal to $a_i$. -/
theorem IsAffineConstraintSystem.constraintNormal_eq {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} {a : Fin l → EuclideanSpace ℝ (Fin n)}
    {b : Fin l → ℝ} (haff : IsAffineConstraintSystem g a b) (i : Fin l)
    (x : EuclideanSpace ℝ (Fin n)) : constraintNormal g i x = a i :=
  (haff.hasGradientAt i x).gradient

/-- Existence of a continuous linear coordinate map on $\mathbb{R}^n$ decomposing the orthogonal
projection onto $\mathcal{N}(\hat{x})$ as a linear combination of active constraint normals. -/
private theorem exists_continuous_linear_coords_gradientConeSpan {n l : ℕ}
    (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ) (xhat : EuclideanSpace ℝ (Fin n)) :
    ∃ R : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin l → ℝ),
      (∀ i, i ∉ activeIndices g xhat → ∀ u, R u i = 0) ∧
      ∀ u : EuclideanSpace ℝ (Fin n),
        (gradientConeSpan g xhat).starProjection u =
          ∑ i : Fin l, (R u i) • constraintNormal g i xhat := by
  let N := gradientConeSpan g xhat
  let b := Module.Basis.ofVectorSpace ℝ N
  let δ₀ : Module.Basis.ofVectorSpaceIndex ℝ N → (Fin l → ℝ) := fun e ↦
    (exists_sum_eq_of_mem_gradientConeSpan (b e).2).choose
  have hδ₀_inact : ∀ e i, i ∉ activeIndices g xhat → δ₀ e i = 0 := fun e ↦
    (exists_sum_eq_of_mem_gradientConeSpan (b e).2).choose_spec.1
  have hδ₀_sum : ∀ e, (b e : EuclideanSpace ℝ (Fin n)) =
      ∑ i : Fin l, (δ₀ e i) • constraintNormal g i xhat := fun e ↦
    (exists_sum_eq_of_mem_gradientConeSpan (b e).2).choose_spec.2
  let R₀ : N →ₗ[ℝ] (Fin l → ℝ) := b.constr ℝ δ₀
  let L : (Fin l → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun c ↦ ∑ i : Fin l, c i • constraintNormal g i xhat
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [mul_smul, Finset.smul_sum] }
  have hLR₀ : L ∘ₗ R₀ = N.subtype := by
    refine b.ext fun e ↦ ?_
    simp only [LinearMap.comp_apply, R₀, Module.Basis.constr_basis, L, LinearMap.coe_mk,
      Submodule.subtype_apply]
    exact (hδ₀_sum e).symm
  have hR₀_inact : ∀ i, i ∉ activeIndices g xhat → ∀ v : N, R₀ v i = 0 := by
    intro i hi
    have hzero : (LinearMap.proj i) ∘ₗ R₀ = 0 := by
      refine b.ext fun e ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, R₀, Module.Basis.constr_basis,
        LinearMap.zero_apply]
      exact hδ₀_inact e i hi
    exact fun v ↦ congr($hzero v)
  let Rlin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin l → ℝ) :=
    R₀ ∘ₗ N.orthogonalProjectionOnto.toLinearMap
  let R : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin l → ℝ) :=
    { Rlin with cont := Rlin.continuous_of_finiteDimensional }
  exact ⟨R, fun i hi u ↦ hR₀_inact i hi (N.orthogonalProjectionOnto u),
    fun u ↦ congr($hLR₀ (N.orthogonalProjectionOnto u)).symm⟩

/-- For an affine constraint system satisfying `SatisfiesAssumption2` and strict complementary
slackness at $(\hat{x}, \hat{w})$, the QP decision map $x^\ast_{\mathrm{QP}}(w')$ coincides with
the affine orthogonal projection $\hat{x} + P_{\mathcal{N}(\hat{x})^\perp}(w' - \hat{w})$ for all
$w'$ in a neighborhood of $\hat{w}$. -/
theorem eventually_qpSolution_eq_of_affine {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} {a : Fin l → EuclideanSpace ℝ (Fin n)}
    {b : Fin l → ℝ} (haff : IsAffineConstraintSystem g a b) (hg : SatisfiesAssumption2 g)
    {xhat what : EuclideanSpace ℝ (Fin n)} {α : Fin l → ℝ}
    (hscs : HasStrictComplementarySlackness qpObjective g xhat what α) :
    ∀ᶠ w' in 𝓝 what,
      qpSolution g w' = xhat + (gradientConeSpan g xhat)ᗮ.starProjection (w' - what) := by
  let N := gradientConeSpan g xhat
  let P := Nᗮ.starProjection
  let p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun w' ↦ xhat + P (w' - what)
  have hp_cont : Continuous p := by fun_prop
  have hp_what : p what = xhat := by simp [p]
  have hp_act : ∀ w' : EuclideanSpace ℝ (Fin n),
      ∀ i ∈ activeIndices g xhat, g i (p w') = 0 := by
    intro w' i hi
    have hai : a i ∈ N := by
      rw [← haff.constraintNormal_eq i xhat]
      exact constraintNormal_mem_gradientConeSpan hi
    have horth : ⟪a i, P (w' - what)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' N (P (w' - what))).mp
        (Submodule.starProjection_apply_mem Nᗮ (w' - what)) (a i) hai
    calc
      g i (p w') = ⟪a i, xhat + P (w' - what)⟫_ℝ - b i := haff i (p w')
      _ = (⟪a i, xhat⟫_ℝ - b i) + ⟪a i, P (w' - what)⟫_ℝ := by rw [inner_add_right]; ring
      _ = g i xhat + 0 := by rw [← haff i xhat, horth]
      _ = 0 := by rw [add_zero, mem_activeIndices_iff.mp hi]
  have hp_inact : ∀ᶠ w' in 𝓝 what,
      ∀ i : Fin l, i ∉ activeIndices g xhat → g i (p w') < 0 := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ activeIndices g xhat
    · filter_upwards with w' hnot using False.elim (hnot hi)
    · have hlt : g i xhat < 0 := lt_of_le_of_ne (hscs.1.1 i) (mem_activeIndices_iff.not.mp hi)
      have hcont_i : Continuous (fun w' ↦ g i (p w')) := ((hg.1 i).2.continuous).comp hp_cont
      have hpos : g i (p what) < 0 := by simpa [hp_what] using hlt
      filter_upwards [hcont_i.continuousAt.eventually (gt_mem_nhds hpos)] with w' hw' _ using hw'
  obtain ⟨R, hR_inact, hR_sum⟩ := exists_continuous_linear_coords_gradientConeSpan g xhat
  have hα_pos : ∀ᶠ w' in 𝓝 what, ∀ i : Fin l, 0 ≤ α i + 2 * R (w' - what) i := by
    rw [eventually_all]
    intro i
    by_cases hi : i ∈ activeIndices g xhat
    · have hcont_R : Continuous (fun w' ↦ α i + 2 * R (w' - what) i) := by fun_prop
      have h0 : 0 < α i + 2 * R (what - what) i := by simpa using hscs.2 i hi
      filter_upwards [hcont_R.continuousAt.eventually (lt_mem_nhds h0)] with w' hw' using hw'.le
    · filter_upwards with w'
      rw [hscs.1.eq_zero_of_not_mem_activeIndices hi, hR_inact i hi (w' - what)]
      ring_nf; exact le_rfl
  filter_upwards [hp_inact, hα_pos] with w' hw'_inact hw'_α
  have hp_feas : p w' ∈ feasibleSet g := by
    intro i
    by_cases hi : i ∈ activeIndices g xhat
    · exact (hp_act w' i hi).le
    · exact (hw'_inact i hi).le
  have hp_active_eq : activeIndices g (p w') = activeIndices g xhat := by
    ext i
    simp only [mem_activeIndices_iff]
    exact ⟨fun h0 ↦ by_contra fun hi ↦ (hw'_inact i hi).ne h0, hp_act w' i⟩
  have hsol : IsQPSolution g w' (p w') := by
    refine isQPSolution_of_gradient_mem_gradientCone hg.1 hp_feas ?_
    refine ⟨fun i ↦ α i + 2 * R (w' - what) i, hw'_α, fun i hi ↦ ?_, ?_⟩
    · rw [hp_active_eq] at hi; dsimp
      rw [hscs.1.eq_zero_of_not_mem_activeIndices hi, hR_inact i hi (w' - what)]; ring
    · rw [gradient_qpObjective]
      have hdecomp : w' - p w' = (what - xhat) + N.starProjection (w' - what) := by
        dsimp [p, P]; rw [Submodule.starProjection_orthogonal_val]; abel
      rw [hdecomp, smul_add, ← gradient_qpObjective, hscs.1.2.2.2, hR_sum (w' - what),
        Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [haff.constraintNormal_eq i xhat, haff.constraintNormal_eq i (p w'), add_smul, smul_smul]
  exact qpSolution_eq_of_isQPSolution (convex_feasibleSet_of_assumption2 hg) hsol

/-- For an affine constraint system satisfying `SatisfiesAssumption2` and strict complementary
slackness at $(\hat{x}, \hat{w})$, the Fréchet derivative of $x^\ast_{\mathrm{QP}}$ at $\hat{w}$ is
the orthogonal projection $P_{\mathcal{N}(\hat{x})^\perp}$ onto the orthogonal complement of the
active normal span $\mathcal{N}(\hat{x})$. -/
theorem hasFDerivAt_qpSolution_of_affine {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} {a : Fin l → EuclideanSpace ℝ (Fin n)}
    {b : Fin l → ℝ} (haff : IsAffineConstraintSystem g a b) (hg : SatisfiesAssumption2 g)
    {xhat what : EuclideanSpace ℝ (Fin n)} {α : Fin l → ℝ}
    (hscs : HasStrictComplementarySlackness qpObjective g xhat what α) :
    HasFDerivAt (qpSolution g) (gradientConeSpan g xhat)ᗮ.starProjection what := by
  let P := (gradientConeSpan g xhat)ᗮ.starProjection
  have hlin : HasFDerivAt (fun w' ↦ xhat + P (w' - what)) P what := by
    simpa using (P.hasFDerivAt.comp what ((hasFDerivAt_id what).sub_const what)).const_add xhat
  exact hlin.congr_of_eventuallyEq (eventually_qpSolution_eq_of_affine haff hg hscs)

/-- Under the hypotheses of `hasFDerivAt_qpSolution_of_affine`, the Fréchet derivative
$\nabla_{\hat{w}} x^\ast_{\mathrm{QP}}(\hat{w})$ equals
`(gradientConeSpan g xhat)ᗮ.starProjection`. -/
theorem fderiv_qpSolution_eq_starProjection {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} {a : Fin l → EuclideanSpace ℝ (Fin n)}
    {b : Fin l → ℝ} (haff : IsAffineConstraintSystem g a b) (hg : SatisfiesAssumption2 g)
    {xhat what : EuclideanSpace ℝ (Fin n)} {α : Fin l → ℝ}
    (hscs : HasStrictComplementarySlackness qpObjective g xhat what α) :
    fderiv ℝ (qpSolution g) what = (gradientConeSpan g xhat)ᗮ.starProjection :=
  (hasFDerivAt_qpSolution_of_affine haff hg hscs).fderiv

/-- Under the hypotheses of `hasFDerivAt_qpSolution_of_affine`, the Jacobian
$\nabla_{\hat{w}} x^\ast_{\mathrm{QP}}(\hat{w})$ maps every vector $v \in \mathcal{N}(\hat{x})$
(and in particular every active constraint normal $n_i(\hat{x})$, $i \in I(\hat{x})$) to $0$. -/
theorem fderiv_qpSolution_apply_of_mem_gradientConeSpan {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} {a : Fin l → EuclideanSpace ℝ (Fin n)}
    {b : Fin l → ℝ} (haff : IsAffineConstraintSystem g a b) (hg : SatisfiesAssumption2 g)
    {xhat what : EuclideanSpace ℝ (Fin n)} {α : Fin l → ℝ}
    (hscs : HasStrictComplementarySlackness qpObjective g xhat what α)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ gradientConeSpan g xhat) :
    fderiv ℝ (qpSolution g) what v = 0 := by
  rw [fderiv_qpSolution_eq_starProjection haff hg hscs]
  exact Submodule.starProjection_orthogonal_apply_eq_zero hv

/-- Under the hypotheses of `hasFDerivAt_qpSolution_of_affine`, the Jacobian
$\nabla_{\hat{w}} x^\ast_{\mathrm{QP}}(\hat{w})$ fixes every vector
$e \in \mathcal{N}(\hat{x})^\perp$ (eigenvalue $1$). -/
theorem fderiv_qpSolution_apply_of_mem_orth {n l : ℕ}
    {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ} {a : Fin l → EuclideanSpace ℝ (Fin n)}
    {b : Fin l → ℝ} (haff : IsAffineConstraintSystem g a b) (hg : SatisfiesAssumption2 g)
    {xhat what : EuclideanSpace ℝ (Fin n)} {α : Fin l → ℝ}
    (hscs : HasStrictComplementarySlackness qpObjective g xhat what α)
    {e : EuclideanSpace ℝ (Fin n)} (he : e ∈ (gradientConeSpan g xhat)ᗮ) :
    fderiv ℝ (qpSolution g) what e = e := by
  rw [fderiv_qpSolution_eq_starProjection haff hg hscs]
  exact Submodule.starProjection_eq_self_iff.mpr he

end Papers.arxiv_2307_16304
