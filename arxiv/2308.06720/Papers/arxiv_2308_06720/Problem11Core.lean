module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xintai Chen, Biqian Feng, Yongpeng Wu,
   Derrick Wing Kwan Ng, Robert Schober, "Joint Beamforming and Antenna Movement Design for
   Moveable Antenna Systems Based on Statistical CSI", arXiv:2308.06720 (v2),
   https://arxiv.org/abs/2308.06720v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06720.ChannelSmoothness
public import Papers.arxiv_2308_06720.ConvergenceCore
public import Papers.arxiv_2308_06720.MovementModes

import PaperLib.Optimization.SuccessiveConvex.Stationarity
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2308_06720.FiniteSlaterKKT

/-!
# Minorant CSSCA KKT Stationarity Core

This module formalizes the finite-constraint minorant CSSCA KKT stationarity theory for
Section IV-C (line 349) of `arXiv:2308.06720v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), matching the Section III-A step-size rule `γ^t / ρ^t → 0`
(line 220) and operator-valued / scalar concave quadratic minorants.

## Main declarations

* `IsFiniteKKTStationaryOn`, `SatisfiesMFCQOn`: KKT stationarity and MFCQ.
* `quadOpMinorant`, `quadMinorant`, `gradient_quadOpMinorant`, `concaveOn_quadOpMinorant`,
  `convex_opMinorantFeasible`: operator and scalar concave quadratic minorants.
* `exists_unique_opVI_minorant_max`, `tendsto_subseq_minorant_max_of_mfcq`,
  `mfcq_kkt_limit_of_subseq`, `cluster_point_kkt_of_mfcq`: subproblem uniqueness, MFCQ continuity,
  and cluster-point KKT stationarity.
* `cssca_finiteOpMinorant_ae_stationarity`, `cssca_finiteMinorant_ae_stationarity`: a.s. CSSCA
  convergence at all MFCQ cluster points (`MapClusterPt`) under `γ r / τ r → 0`.
-/

public section
namespace Papers.arxiv_2308_06720
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal Matrix.Norms.Frobenius ComplexOrder
noncomputable section

section MinorantBasic
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Mangasarian–Fromovitz constraint qualification (MFCQ) at `xStar ∈ S` for `0 ≤ g j x`. -/
def SatisfiesMFCQOn [CompleteSpace E] (S : Set E) (g : ι → E → ℝ) (xStar : E) : Prop :=
  ∃ d ∈ S, ∀ j, g j xStar = 0 → 0 < ⟪gradient (g j) xStar, d - xStar⟫_ℝ

lemma satisfiesMFCQOn_iff [CompleteSpace E] (S : Set E) (g : ι → E → ℝ) (xStar : E) :
    SatisfiesMFCQOn S g xStar ↔
      ∃ d ∈ S, ∀ j, g j xStar = 0 → 0 < ⟪gradient (g j) xStar, d - xStar⟫_ℝ := by
  unfold SatisfiesMFCQOn; rfl

/-- First-order KKT stationarity for maximizing `f` over `S` subject to `0 ≤ g j x`. -/
def IsFiniteKKTStationaryOn [CompleteSpace E] [Fintype ι] (S : Set E) (f : E → ℝ)
    (g : ι → E → ℝ) (xStar : E) : Prop :=
  xStar ∈ S ∧ (∀ j, 0 ≤ g j xStar) ∧ ∃ lam : ι → ℝ, (∀ j, 0 ≤ lam j) ∧
    (∀ j, lam j * g j xStar = 0) ∧
    ∀ y ∈ S, ⟪gradient f xStar + ∑ j, lam j • gradient (g j) xStar, y - xStar⟫_ℝ ≤ 0

lemma isFiniteKKTStationaryOn_iff [CompleteSpace E] [Fintype ι] (S : Set E) (f : E → ℝ)
    (g : ι → E → ℝ) (xStar : E) : IsFiniteKKTStationaryOn S f g xStar ↔ xStar ∈ S ∧
      (∀ j, 0 ≤ g j xStar) ∧ ∃ lam : ι → ℝ, (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * g j xStar = 0) ∧
      ∀ y ∈ S, ⟪gradient f xStar + ∑ j, lam j • gradient (g j) xStar, y - xStar⟫_ℝ ≤ 0 := by
  unfold IsFiniteKKTStationaryOn; rfl

/-- Operator-valued quadratic minorant `g x + ⟪gradient g x, y - x⟫_ℝ + ⟪B (y - x), y - x⟫_ℝ`. -/
def quadOpMinorant [CompleteSpace E] (g : E → ℝ) (B : E →L[ℝ] E) (x y : E) : ℝ :=
  g x + ⟪gradient g x, y - x⟫_ℝ + ⟪B (y - x), y - x⟫_ℝ

lemma quadOpMinorant_apply [CompleteSpace E] (g : E → ℝ) (B : E →L[ℝ] E) (x y : E) :
    quadOpMinorant g B x y = g x + ⟪gradient g x, y - x⟫_ℝ + ⟪B (y - x), y - x⟫_ℝ := by
  unfold quadOpMinorant; rfl

@[simp] lemma quadOpMinorant_self [CompleteSpace E] (g : E → ℝ) (B : E →L[ℝ] E) (x : E) :
    quadOpMinorant g B x x = g x := by simp [quadOpMinorant_apply]

/-- Scalar proximal quadratic minorant `g x + ⟪gradient g x, y - x⟫_ℝ + τ * ‖y - x‖ ^ 2`. -/
def quadMinorant [CompleteSpace E] (g : E → ℝ) (τ : ℝ) (x y : E) : ℝ :=
  g x + ⟪gradient g x, y - x⟫_ℝ + τ * ‖y - x‖ ^ 2

lemma quadMinorant_apply [CompleteSpace E] (g : E → ℝ) (τ : ℝ) (x y : E) :
    quadMinorant g τ x y = g x + ⟪gradient g x, y - x⟫_ℝ + τ * ‖y - x‖ ^ 2 := by
  unfold quadMinorant; rfl

@[simp] lemma quadMinorant_self [CompleteSpace E] (g : E → ℝ) (τ : ℝ) (x : E) :
    quadMinorant g τ x x = g x := by simp [quadMinorant_apply]

lemma quadMinorant_eq_quadOpMinorant [CompleteSpace E] (g : E → ℝ) (τ : ℝ) (x y : E) :
    quadMinorant g τ x y = quadOpMinorant g (τ • ContinuousLinearMap.id ℝ E) x y := by
  simp [quadMinorant_apply, quadOpMinorant_apply, real_inner_smul_left]

private lemma hasFDerivAt_quadOpForm (A : E →L[ℝ] E)
    (hA : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (p : E) (q : ℝ) (z : E) :
    HasFDerivAt (fun y ↦ ⟪A y, y⟫_ℝ + ⟪p, y⟫_ℝ + q) (innerSL ℝ ((2 : ℝ) • A z + p)) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro δ hδ
  filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hδ (by positivity : 0 < ‖A‖ + 1))]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hEq : (⟪A (z + h), z + h⟫_ℝ + ⟪p, z + h⟫_ℝ + q) - (⟪A z, z⟫_ℝ + ⟪p, z⟫_ℝ + q) -
      (innerSL ℝ ((2 : ℝ) • A z + p)) h = ⟪A h, h⟫_ℝ := by
    rw [innerSL_apply_apply, map_add, inner_add_left, inner_add_left, inner_add_right,
      inner_add_right, inner_add_right, real_inner_smul_left, hA z h, real_inner_comm (A h) z]; ring
  have h1 : ‖A‖ * ‖h‖ + ‖h‖ ≤ δ := by
    have := (le_div_iff₀ (by positivity : 0 < ‖A‖ + 1)).mp hh.le; nlinarith
  rw [hEq, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_right (A.le_opNorm h)
    (norm_nonneg h)).trans (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg h])
      (norm_nonneg h))

private lemma hasFDerivAt_quadOpMinorant [CompleteSpace E] {g : E → ℝ} {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ) (x y : E) :
    HasFDerivAt (quadOpMinorant g B x) (innerSL ℝ (gradient g x + (2 : ℝ) • B (y - x))) y := by
  refine ((hasFDerivAt_quadOpForm B hB_symm (gradient g x) (g x) (y - x)).comp y
    ((hasFDerivAt_id y).sub_const x) |>.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp only [Function.comp_apply, id_eq, quadOpMinorant_apply]; ring)).congr_fderiv
    (by ext v; simp [add_comm])

/-- Differentiability of `quadOpMinorant g B x` when `B` is self-adjoint. -/
theorem differentiableAt_quadOpMinorant [CompleteSpace E] {g : E → ℝ} {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ) (x y : E) :
    DifferentiableAt ℝ (quadOpMinorant g B x) y :=
  (hasFDerivAt_quadOpMinorant hB_symm x y).differentiableAt

/-- Hilbert-space gradient of `quadOpMinorant g B x` when `B` is self-adjoint:
`gradient (quadOpMinorant g B x) y = gradient g x + (2 : ℝ) • B (y - x)`. -/
theorem gradient_quadOpMinorant [CompleteSpace E] {g : E → ℝ} {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ) (x y : E) :
    gradient (quadOpMinorant g B x) y = gradient g x + (2 : ℝ) • B (y - x) :=
  (hasGradientAt_iff_hasFDerivAt.mpr
    ((hasFDerivAt_quadOpMinorant hB_symm x y).congr_fderiv (by ext w; rfl))).gradient

private lemma concaveOn_opQuadForm {A : E →L[ℝ] E} (hA_nonpos : ∀ u : E, ⟪A u, u⟫_ℝ ≤ 0)
    (p : E) (q : ℝ) : ConcaveOn ℝ Set.univ (fun y ↦ ⟪A y, y⟫_ℝ + ⟪p, y⟫_ℝ + q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have hdiff : ⟪A (a • x + b • y), a • x + b • y⟫_ℝ - (a * ⟪A x, x⟫_ℝ + b * ⟪A y, y⟫_ℝ) =
      -(a * b) * ⟪A (x - y), x - y⟫_ℝ := by
    simp only [map_add, map_smul, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    have h1 : a ^ 2 - a = -(a * b) := by nlinarith
    have h2 : b ^ 2 - b = -(a * b) := by nlinarith
    calc _ = (a ^ 2 - a) * ⟪A x, x⟫_ℝ + (b ^ 2 - b) * ⟪A y, y⟫_ℝ +
          a * b * (⟪A x, y⟫_ℝ + ⟪A y, x⟫_ℝ) := by ring
      _ = _ := by rw [h1, h2]; ring
  have hlin : a * ⟪p, x⟫_ℝ + b * ⟪p, y⟫_ℝ = ⟪p, a • x + b • y⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith [mul_nonneg ha hb, hA_nonpos (x - y),
    show a * q + b * q = q by rw [← add_mul, hab, one_mul]]

/-- Global concavity of `quadOpMinorant g B x` when `B` is negative semidefinite. -/
theorem concaveOn_quadOpMinorant [CompleteSpace E] (g : E → ℝ) {B : E →L[ℝ] E}
    (hB_nonpos : ∀ u : E, ⟪B u, u⟫_ℝ ≤ 0) (x : E) :
    ConcaveOn ℝ Set.univ (quadOpMinorant g B x) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  have hc := (concaveOn_opQuadForm hB_nonpos (gradient g x) (g x)).2
    (Set.mem_univ (y₁ - x)) (Set.mem_univ (y₂ - x)) ha hb hab
  have hsub : a • y₁ + b • y₂ - x = a • (y₁ - x) + b • (y₂ - x) := calc
    a • y₁ + b • y₂ - x = a • y₁ + b • y₂ - (a + b) • x := by rw [hab, one_smul]
    _ = a • (y₁ - x) + b • (y₂ - x) := by module
  simp only [quadOpMinorant_apply, smul_eq_mul] at hc ⊢; rw [hsub]; linarith

/-- Convexity of the minorant-constrained subproblem feasible set
`{y ∈ S | ∀ j, 0 ≤ quadOpMinorant (g j) (B_g j) z y}`. -/
theorem convex_opMinorantFeasible [CompleteSpace E] {S : Set E} (hS : Convex ℝ S) (g : ι → E → ℝ)
    {B_g : ι → E →L[ℝ] E} (hBg_nonpos : ∀ j, ∀ u : E, ⟪B_g j u, u⟫_ℝ ≤ 0) (z : E) :
    Convex ℝ {y ∈ S | ∀ j, 0 ≤ quadOpMinorant (g j) (B_g j) z y} := fun x h₁ y h₂ a b ha hb
      hab ↦ ⟨hS h₁.1 h₂.1 ha hb hab, fun j ↦ by
  have hc := (concaveOn_quadOpMinorant (g j) (hBg_nonpos j) z).2 (Set.mem_univ x) (Set.mem_univ y)
    ha hb hab
  simp only [smul_eq_mul] at hc; nlinarith [h₁.2 j, h₂.2 j]⟩

private lemma continuous_quadOpMinorant [CompleteSpace E] (g : E → ℝ) (B : E →L[ℝ] E) (z : E) :
    Continuous (quadOpMinorant g B z) := by
  rw [show quadOpMinorant g B z = fun y ↦ g z + ⟪gradient g z, y - z⟫_ℝ + ⟪B (y - z), y - z⟫_ℝ
    by ext y; exact quadOpMinorant_apply g B z y]
  exact (continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))).add
    ((B.continuous.comp (continuous_id.sub continuous_const)).inner
      (continuous_id.sub continuous_const))

private lemma isClosed_opMinorantFeasible [CompleteSpace E] {S : Set E} (hS_closed : IsClosed S)
    (g : ι → E → ℝ) (B_g : ι → E →L[ℝ] E) (z : E) :
    IsClosed {y ∈ S | ∀ j, 0 ≤ quadOpMinorant (g j) (B_g j) z y} := by
  rw [show {y ∈ S | ∀ j, 0 ≤ quadOpMinorant (g j) (B_g j) z y} =
      S ∩ ⋂ j, (quadOpMinorant (g j) (B_g j) z) ⁻¹' Set.Ici 0 by ext; simp]
  exact hS_closed.inter (isClosed_iInter fun j ↦
    isClosed_Ici.preimage (continuous_quadOpMinorant (g j) (B_g j) z))

private def opQuadSurrogateConst (A : E →L[ℝ] E) (τ : ℕ → ℝ) (q₀ : ℝ) (x : ℕ → E)
    (v : ℕ → ℝ) (g : ℕ → E) : ℕ → ℝ
  | 0 => q₀
  | r + 1 => (1 - τ r) * opQuadSurrogateConst A τ q₀ x v g r +
      τ r * (v r - ⟪g r, x r⟫_ℝ + ⟪A (x r), x r⟫_ℝ)

private lemma opQuadSurrogateEval_eq_quadratic {A : E →L[ℝ] E}
    (hA : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ) (x : ℕ → E)
    (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) (y : E) : opQuadSurrogateEval A τ p₀ q₀ x v g r y =
      ⟪A y, y⟫_ℝ + ⟪opQuadSurrogateCoeff A τ p₀ x g r, y⟫_ℝ +
        opQuadSurrogateConst A τ q₀ x v g r := by
  induction r with
  | zero => simp [opQuadSurrogateConst]
  | succ r ih =>
    have hA_sub : ⟪A (y - x r), y - x r⟫_ℝ =
        ⟪A y, y⟫_ℝ - 2 * ⟪A (x r), y⟫_ℝ + ⟪A (x r), x r⟫_ℝ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hA y (x r),
        real_inner_comm (A (x r))]; ring
    rw [opQuadSurrogateEval_succ, ih, opQuadSurrogateCoeff_succ, opQuadSurrogateConst,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left,
      real_inner_smul_left, inner_sub_right, hA_sub]; ring

private lemma concaveOn_opQuadSurrogateEval {A : E →L[ℝ] E}
    (hA_symm : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (hA_nonpos : ∀ u : E, ⟪A u, u⟫_ℝ ≤ 0)
    (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ) (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) :
    ConcaveOn ℝ Set.univ (opQuadSurrogateEval A τ p₀ q₀ x v g r) := by
  rw [show opQuadSurrogateEval A τ p₀ q₀ x v g r = fun y ↦ ⟪A y, y⟫_ℝ +
      ⟪opQuadSurrogateCoeff A τ p₀ x g r, y⟫_ℝ + opQuadSurrogateConst A τ q₀ x v g r by
    ext y; exact opQuadSurrogateEval_eq_quadratic hA_symm τ p₀ q₀ x v g r y]
  exact concaveOn_opQuadForm hA_nonpos _ _

private lemma opQuadSurrogateEval_eq_add_inner_add_opQuad {A : E →L[ℝ] E}
    (hA_symm : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ) (x : ℕ → E)
    (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) (y z : E) : opQuadSurrogateEval A τ p₀ q₀ x v g r y =
      opQuadSurrogateEval A τ p₀ q₀ x v g r z +
        ⟪(2 : ℝ) • A z + opQuadSurrogateCoeff A τ p₀ x g r, y - z⟫_ℝ + ⟪A (y - z), y - z⟫_ℝ := by
  rw [opQuadSurrogateEval_eq_quadratic hA_symm, opQuadSurrogateEval_eq_quadratic hA_symm,
    show ⟪A (y - z), y - z⟫_ℝ = ⟪A y, y⟫_ℝ - 2 * ⟪A z, y⟫_ℝ + ⟪A z, z⟫_ℝ by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hA_symm y z,
        real_inner_comm y (A z)]; ring,
    inner_add_left, real_inner_smul_left, inner_sub_right, inner_sub_right]; ring

end MinorantBasic

section MinorantTheory
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma tendsto_finset_sum_seq {α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset α) (f : α → ℕ → M) (a : α → M)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_grad_of_lip {S : Set E} {h : E → ℝ} {L : ℝ}
    (hlip : ∀ y ∈ S, ∀ z ∈ S, ‖gradient h y - gradient h z‖ ≤ L * ‖y - z‖) {x : ℕ → E}
    {xStar : E} (hx : ∀ k, x k ∈ S) (hxS : xStar ∈ S) (ht : Tendsto x atTop (𝓝 xStar)) :
    Tendsto (fun k ↦ gradient h (x k)) atTop (𝓝 (gradient h xStar)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦
    (hlip _ (hx k) xStar hxS).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)))
    (by simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul (max L 0)))

private lemma tendsto_quadOpMinorant {S : Set E} {g : E → ℝ} {B : E →L[ℝ] E} {L_g : ℝ}
    (hg_diff : ∀ z ∈ S, DifferentiableAt ℝ g z)
    (hg_lip : ∀ y ∈ S, ∀ z ∈ S, ‖gradient g y - gradient g z‖ ≤ L_g * ‖y - z‖) {x y : ℕ → E}
    {zStar yStar : E} (hx_mem : ∀ k, x k ∈ S) (hzStar_mem : zStar ∈ S)
    (hx_tend : Tendsto x atTop (𝓝 zStar)) (hy_tend : Tendsto y atTop (𝓝 yStar)) :
    Tendsto (fun k ↦ quadOpMinorant g B (x k) (y k)) atTop (𝓝 (quadOpMinorant g B zStar yStar))
      := by
  simp_rw [quadOpMinorant_apply]
  have hdiff_t := hy_tend.sub hx_tend
  exact (((hg_diff zStar hzStar_mem).continuousAt.tendsto.comp hx_tend).add
    ((tendsto_grad_of_lip hg_lip hx_mem hzStar_mem hx_tend).inner hdiff_t)).add
    (((B.continuous.tendsto (yStar - zStar)).comp hdiff_t).inner hdiff_t)

private lemma exists_mfcq_minorant_slater_point [Finite ι] {S : Set E}
    (hS_conv : Convex ℝ S) {g : ι → E → ℝ} {B_g : ι → E →L[ℝ] E} {zStar : E}
    (hzStar_mem : zStar ∈ S) (hg_feas : ∀ j, 0 ≤ g j zStar) (hMFCQ : SatisfiesMFCQOn S g zStar) :
    ∃ (d : E) (α : ℝ), d ∈ S ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧ ((1 - α) • zStar + α • d) ∈ S ∧
      ∀ j, 0 < g j zStar + α * ⟪gradient (g j) zStar, d - zStar⟫_ℝ +
        α ^ 2 * ⟪B_g j (d - zStar), d - zStar⟫_ℝ := by
  obtain ⟨d, hd_mem, hd_pos⟩ := hMFCQ
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := (0 : ℝ))).mp
    (Filter.eventually_all.mpr fun j ↦ by
      rcases (hg_feas j).eq_or_lt with hj0 | hjpos
      · filter_upwards [self_mem_nhdsWithin, ((tendsto_const_nhds.add (tendsto_id.mul
          (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ ⟪B_g j (d - zStar), d - zStar⟫_ℝ) _
            _))).mono_left nhdsWithin_le_nhds).eventually
          (lt_mem_nhds <| by simpa only [zero_mul, add_zero] using hd_pos j hj0.symm)] with
          α hα0 hlin
        have hαp : 0 < α := Set.mem_Ioi.mp hα0; dsimp only [id_eq] at hlin
        change 0 < g j zStar + α * ⟪gradient (g j) zStar, d - zStar⟫_ℝ +
          α ^ 2 * ⟪B_g j (d - zStar), d - zStar⟫_ℝ
        rw [← hj0, zero_add]; nlinarith
      · exact (((continuous_const.add (continuous_id.mul continuous_const)).add
          ((continuous_id.pow 2).mul continuous_const)).tendsto 0
          |>.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds <| by simpa using hjpos))
  have hu_pos : 0 < u := hu; let α := min u 1 / 2
  have hα_pos : 0 < α := half_pos (lt_min hu_pos zero_lt_one)
  refine ⟨d, α, hd_mem, ⟨hα_pos, by dsimp [α]; linarith [min_le_right u 1]⟩,
    hS_conv hzStar_mem hd_mem (by dsimp [α]; linarith [min_le_right u 1]) hα_pos.le (by ring),
    hsub ⟨hα_pos, by dsimp [α]; linarith [min_le_left u 1]⟩⟩

private lemma isMaxOn_opQuadForm_vi {K : Set E} (hK : Convex ℝ K) {A : E →L[ℝ] E}
    (hA_symm : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (p : E) {y : E} (hy : y ∈ K)
    (hmax : IsMaxOn (fun w ↦ ⟪A w, w⟫_ℝ + ⟪p, w⟫_ℝ) K y) :
    ∀ w ∈ K, ⟪(2 : ℝ) • A y + p, w - y⟫_ℝ ≤ 0 := by
  simpa only [opQuadSurrogateCoeff_zero] using
    inner_opQuadSurrogate_vi_of_isMaxOn hA_symm hK (fun _ ↦ 0) p 0 (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) 0 hy fun w hw ↦ by
      rw [opQuadSurrogateEval_zero, opQuadSurrogateEval_zero, add_zero, add_zero]; exact hmax hw

omit [CompleteSpace E] in
private lemma opVI_unique_of_neg {K : Set E} {A : E →L[ℝ] E} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hA_neg : ∀ u : E, ⟪A u, u⟫_ℝ ≤ -ε₀ * ‖u‖ ^ 2) {p y₁ y₂ : E} (hy₁ : y₁ ∈ K) (hy₂ : y₂ ∈ K)
    (hvi₁ : ∀ w ∈ K, ⟪(2 : ℝ) • A y₁ + p, w - y₁⟫_ℝ ≤ 0)
    (hvi₂ : ∀ w ∈ K, ⟪(2 : ℝ) • A y₂ + p, w - y₂⟫_ℝ ≤ 0) : y₁ = y₂ := by
  have h1 := hvi₁ y₂ hy₂; have h2 := hvi₂ y₁ hy₁
  rw [show y₂ - y₁ = -(y₁ - y₂) by abel, inner_neg_right] at h1
  have hinn : ⟪(2 : ℝ) • A (y₁ - y₂), y₁ - y₂⟫_ℝ =
      ⟪(2 : ℝ) • A y₁ + p, y₁ - y₂⟫_ℝ - ⟪(2 : ℝ) • A y₂ + p, y₁ - y₂⟫_ℝ := by
    rw [← show ((2 : ℝ) • A y₁ + p) - ((2 : ℝ) • A y₂ + p) = (2 : ℝ) • A (y₁ - y₂) by
      rw [map_sub, smul_sub]; abel, inner_sub_left]
  rw [real_inner_smul_left] at hinn
  have hsq : 2 * ε₀ * ‖y₁ - y₂‖ ^ 2 ≤ 0 := by linarith [hA_neg (y₁ - y₂)]
  have hn0 : ‖y₁ - y₂‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hsq (by positivity)) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn0))

/-- Existence and uniqueness of the maximizer of `y ↦ ⟪A y, y⟫_ℝ + ⟪p, y⟫_ℝ` over the convex
compact minorant feasible set `K(z) = {y ∈ S | ∀ j, 0 ≤ quadOpMinorant (g j) (B_g j) z y}`. -/
theorem exists_unique_opVI_minorant_max {S : Set E} (hS_conv : Convex ℝ S)
    (hS_comp : IsCompact S) (g : ι → E → ℝ) {A : E →L[ℝ] E} {ε₀ : ℝ} {B_g : ι → E →L[ℝ] E}
    (hA_symm : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (hε₀ : 0 < ε₀)
    (hA_neg : ∀ u : E, ⟪A u, u⟫_ℝ ≤ -ε₀ * ‖u‖ ^ 2)
    (hBg_nonpos : ∀ j, ∀ u : E, ⟪B_g j u, u⟫_ℝ ≤ 0) {z : E} (hz_mem : z ∈ S)
    (hz_feas : ∀ j, 0 ≤ g j z) (p : E) :
    let K := {y ∈ S | ∀ j, 0 ≤ quadOpMinorant (g j) (B_g j) z y}
    ∃! yStar ∈ K, IsMaxOn (fun y ↦ ⟪A y, y⟫_ℝ + ⟪p, y⟫_ℝ) K yStar := by
  intro K
  have hK_ne : K.Nonempty := ⟨z, hz_mem, fun j ↦ by rw [quadOpMinorant_self]; exact hz_feas j⟩
  have hK_conv : Convex ℝ K := convex_opMinorantFeasible hS_conv g hBg_nonpos z
  have hK_comp : IsCompact K := hS_comp.of_isClosed_subset
    (isClosed_opMinorantFeasible hS_comp.isClosed g B_g z) (fun _ hy ↦ hy.1)
  have hcont : ContinuousOn (fun y ↦ ⟪A y, y⟫_ℝ + ⟪p, y⟫_ℝ) K :=
    ((A.continuous.inner continuous_id).add (continuous_const.inner continuous_id)).continuousOn
  obtain ⟨yStar, hyStar_mem, hyStar_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont
  exact ⟨yStar, ⟨hyStar_mem, hyStar_max⟩, fun y' ⟨hy'_mem, hy'_max⟩ ↦ opVI_unique_of_neg hε₀
    hA_neg hy'_mem hyStar_mem (isMaxOn_opQuadForm_vi hK_conv hA_symm p hy'_mem hy'_max)
    (isMaxOn_opQuadForm_vi hK_conv hA_symm p hyStar_mem hyStar_max)⟩

/-- Subsequential KKT stationarity at an MFCQ limit point `xStar` when both `x (φ k) → xStar` and
`xHat (φ k) → xStar` and the surrogate gradient tracking error vanishes (`e_post → 0`). -/
theorem mfcq_kkt_limit_of_subseq [Fintype ι] {S : Set E} (hS_conv : Convex ℝ S)
    (hS_comp : IsCompact S) {f : E → ℝ} {g : ι → E → ℝ} {L L_g : ℝ} {A : E →L[ℝ] E} {ε₀ : ℝ}
    {p₀ : E} {B_g : ι → E →L[ℝ] E} (hA_symm : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (hε₀ : 0 < ε₀)
    (hA_neg : ∀ u : E, ⟪A u, u⟫_ℝ ≤ -ε₀ * ‖u‖ ^ 2)
    (hBg_symm : ∀ j, ∀ u v : E, ⟪B_g j u, v⟫_ℝ = ⟪u, B_g j v⟫_ℝ)
    (hBg_nonpos : ∀ j, ∀ u : E, ⟪B_g j u, u⟫_ℝ ≤ 0)
    (hf_lip : ∀ y ∈ S, ∀ z ∈ S, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    (hg_diff : ∀ j, ∀ z ∈ S, DifferentiableAt ℝ (g j) z)
    (hg_lip : ∀ j, ∀ y ∈ S, ∀ z ∈ S, ‖gradient (g j) y - gradient (g j) z‖ ≤ L_g * ‖y - z‖)
    {τ : ℕ → ℝ} {x_seq xHat_seq g_seq : ℕ → E} (hx_mem : ∀ r, x_seq r ∈ S)
    (hxHat_mem : ∀ r, xHat_seq r ∈ S)
    (hxHat_feas : ∀ r j, 0 ≤ quadOpMinorant (g j) (B_g j) (x_seq r) (xHat_seq r))
    (hxHat_max : ∀ r, ∀ y ∈ S, (∀ j, 0 ≤ quadOpMinorant (g j) (B_g j) (x_seq r) y) →
      opQuadSurrogateEval A τ p₀ 0 x_seq (fun _ ↦ 0) g_seq (r + 1) y ≤
        opQuadSurrogateEval A τ p₀ 0 x_seq (fun _ ↦ 0) g_seq (r + 1) (xHat_seq r))
    (he_post_0 : Tendsto (fun r ↦ (2 : ℝ) • A (x_seq r) + opQuadSurrogateCoeff A τ p₀
      x_seq g_seq (r + 1) - gradient f (x_seq r)) atTop (𝓝 0)) {xStar : E}
    (hxStar_mem : xStar ∈ S) (hg_feas : ∀ j, 0 ≤ g j xStar) {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hx_tend : Tendsto (fun k ↦ x_seq (φ k)) atTop (𝓝 xStar))
    (hxHat_tend : Tendsto (fun k ↦ xHat_seq (φ k)) atTop (𝓝 xStar))
    (hMFCQ : SatisfiesMFCQOn S g xStar) : IsFiniteKKTStationaryOn S f g xStar := by
  let p := opQuadSurrogateCoeff A τ p₀ x_seq g_seq
  have hgrad_surr : Tendsto (fun k ↦ (2 : ℝ) • A (xHat_seq (φ k)) + p (φ k + 1)) atTop
      (𝓝 (gradient f xStar)) := by
    have hAd0 : Tendsto (fun k ↦ (2 : ℝ) • A (xHat_seq (φ k) - x_seq (φ k))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, map_zero, smul_zero] using ((A.continuous.tendsto 0).comp
        (by simpa only [sub_self] using hxHat_tend.sub hx_tend)).const_smul (2 : ℝ)
    have he_sub : Tendsto (fun k ↦ (2 : ℝ) • A (x_seq (φ k)) + p (φ k + 1) -
        gradient f (x_seq (φ k))) atTop (𝓝 0) := he_post_0.comp hφ_mono.tendsto_atTop
    have hsum := ((tendsto_grad_of_lip hf_lip (fun k ↦ hx_mem (φ k)) hxStar_mem hx_tend).add
      he_sub).add hAd0
    rw [add_zero, add_zero] at hsum; exact hsum.congr fun k ↦ by rw [map_sub, smul_sub]; abel
  by_cases hι : Nonempty ι
  · obtain ⟨d, α, hd_mem, hα, _, hΦ_pos⟩ :=
      exists_mfcq_minorant_slater_point hS_conv (B_g := B_g) hxStar_mem hg_feas hMFCQ
    have hgradg := fun j ↦ tendsto_grad_of_lip (hg_lip j) (fun k ↦ hx_mem (φ k)) hxStar_mem hx_tend
    let Φ : ι → ℝ := fun j ↦ g j xStar + α * ⟪gradient (g j) xStar, d - xStar⟫_ℝ +
      α ^ 2 * ⟪B_g j (d - xStar), d - xStar⟫_ℝ
    let δ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ Φ j / 2)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff (H := Finset.univ_nonempty)).mpr fun j _ ↦
      half_pos (hΦ_pos j)
    let y_k : ℕ → E := fun k ↦ (1 - α) • x_seq (φ k) + α • d
    have hy_mem : ∀ k, y_k k ∈ S := fun k ↦
      hS_conv (hx_mem (φ k)) hd_mem (by linarith [hα.2]) hα.1.le (by ring)
    have hsurr_tend : ∀ j, Tendsto (fun k ↦ quadOpMinorant (g j) (B_g j) (x_seq (φ k)) (y_k k))
        atTop (𝓝 (Φ j)) := fun j ↦ by
      rw [show (fun k ↦ quadOpMinorant (g j) (B_g j) (x_seq (φ k)) (y_k k)) = fun k ↦ g j
          (x_seq (φ k)) + α * ⟪gradient (g j) (x_seq (φ k)), d - x_seq (φ k)⟫_ℝ +
          α * (α * ⟪B_g j (d - x_seq (φ k)), d - x_seq (φ k)⟫_ℝ) by
        ext k; rw [quadOpMinorant_apply, show y_k k - x_seq (φ k) = α • (d - x_seq (φ k)) by
          dsimp [y_k]; module, real_inner_smul_right, map_smul, real_inner_smul_left,
          real_inner_smul_right]]
      have hd_tend := (tendsto_const_nhds (x := d)).sub hx_tend
      simpa only [Φ, sq, mul_assoc, Function.comp_apply] using
        (((hg_diff j xStar hxStar_mem).continuousAt.tendsto.comp hx_tend).add
          (((hgradg j).inner hd_tend).const_mul α)).add (((((B_g j).continuous.tendsto
            (d - xStar) |>.comp hd_tend).inner hd_tend).const_mul α).const_mul α)
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr fun j ↦
      (hsurr_tend j).eventually (le_mem_nhds <| (Finset.inf'_le (f := fun l ↦ Φ l / 2)
        (Finset.mem_univ j)).trans_lt (half_lt_self (hΦ_pos j))))
    obtain ⟨R_S, hR_S⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hS_comp.isBounded
    have hRS : ∀ z ∈ S, ‖z‖ ≤ R_S := fun z hz ↦ by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR_S hz
    obtain ⟨B_p, hB_p⟩ := (Metric.isBounded_range_of_tendsto _ hgrad_surr).subset_closedBall 0
    let D_S := 2 * max R_S 0; let M := (B_p * D_S + ‖A‖ * D_S ^ 2) / δ
    have hAnonpos : ∀ w : E, ⟪A w, w⟫_ℝ ≤ 0 := fun w ↦
      (hA_neg w).trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    have hkkt : ∀ k : ℕ, ∃ lam : ι → ℝ, (∀ j, lam j ∈ Set.Icc 0 M) ∧
        (∀ j, lam j * quadOpMinorant (g j) (B_g j) (x_seq (φ (k + K₁)))
          (xHat_seq (φ (k + K₁))) = 0) ∧
        (∀ y ∈ S, ⟪(2 : ℝ) • A (xHat_seq (φ (k + K₁))) + p (φ (k + K₁) + 1) + ∑ j, lam j •
          (gradient (g j) (x_seq (φ (k + K₁))) + (2 : ℝ) • B_g j (xHat_seq (φ (k + K₁)) -
            x_seq (φ (k + K₁)))), y - xHat_seq (φ (k + K₁))⟫_ℝ ≤ 0) := fun k ↦ by
      let idx := φ (k + K₁)
      obtain ⟨lam, hlam_nn, hcomp, hlag, hvi⟩ := exists_kkt_multipliers_finite_concave_subproblem
        hS_conv ((concaveOn_opQuadSurrogateEval hA_symm hAnonpos τ p₀ 0 x_seq (fun _ ↦ 0) g_seq
          (idx + 1)).subset (Set.subset_univ S) hS_conv)
        (fun j ↦ (concaveOn_quadOpMinorant (g j) (hBg_nonpos j) (x_seq idx)).subset
          (Set.subset_univ S) hS_conv) (hxHat_mem idx) (hxHat_feas idx) (hxHat_max idx)
        (hy_mem (k + K₁)) (fun j ↦ hδ_pos.trans_le (hK₁ (k + K₁) (Nat.le_add_left _ _) j))
        (hasFDerivAt_opQuadSurrogateEval hA_symm τ p₀ 0 x_seq (fun _ ↦ 0) g_seq
          (idx + 1) (xHat_seq idx)).differentiableAt
        (fun j ↦ differentiableAt_quadOpMinorant (hBg_symm j) (x_seq idx) (xHat_seq idx))
      have hsum_le : ∑ j, lam j ≤ M := by
        refine (sum_mul_le_of_slater_lagrange hlam_nn hcomp hlag (hy_mem (k + K₁)) hδ_pos
          (fun j ↦ hK₁ (k + K₁) (Nat.le_add_left _ _) j)).trans
          (div_le_div_of_nonneg_right ?_ hδ_pos.le)
        rw [opQuadSurrogateEval_eq_add_inner_add_opQuad hA_symm τ p₀ 0 x_seq (fun _ ↦ 0) g_seq
          (idx + 1) (y_k (k + K₁)) (xHat_seq idx)]
        have hd : ‖y_k (k + K₁) - xHat_seq idx‖ ≤ D_S := (norm_sub_le _ _).trans <| by
          linarith [hRS _ (hy_mem (k + K₁)), hRS _ (hxHat_mem idx), le_max_left R_S 0]
        have hBp_bd : ‖(2 : ℝ) • A (xHat_seq idx) + p (idx + 1)‖ ≤ B_p := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hB_p (Set.mem_range_self (k + K₁))
        have hlin : -⟪(2 : ℝ) • A (xHat_seq idx) + p (idx + 1), y_k (k + K₁) - xHat_seq idx⟫_ℝ ≤
            B_p * D_S := by
          rw [← inner_neg_right]; refine (real_inner_le_norm _ _).trans ?_
          rw [norm_neg]; exact mul_le_mul hBp_bd hd (norm_nonneg _) ((norm_nonneg _).trans hBp_bd)
        have hquad : -⟪A (y_k (k + K₁) - xHat_seq idx), y_k (k + K₁) - xHat_seq idx⟫_ℝ ≤
            ‖A‖ * D_S ^ 2 := (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans <|
          (mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)).trans <| by
            rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hd 2) (norm_nonneg A))
        linarith
      refine ⟨lam, fun j ↦ ⟨hlam_nn j, (Finset.single_le_sum (fun l _ ↦ hlam_nn l)
        (Finset.mem_univ j)).trans hsum_le⟩, hcomp, fun y hy ↦ ?_⟩
      simpa only [gradient_opQuadSurrogateEval hA_symm, gradient_quadOpMinorant (hBg_symm _)]
        using hvi y hy
    choose lam hlam_mem hlam_comp hlam_vi using hkkt
    obtain ⟨lamStar, hlamStar_mem, ψ', hψ'_mono, hlam_tend⟩ := (isCompact_univ_pi fun _ : ι ↦
      isCompact_Icc (a := (0 : ℝ)) (b := M)).tendsto_subseq fun k ↦ Set.mem_univ_pi.mpr (hlam_mem k)
    let κ : ℕ → ℕ := fun m ↦ ψ' m + K₁
    have hκ_mono : StrictMono κ := fun a b hab ↦ Nat.add_lt_add_right (hψ'_mono hab) K₁
    have hx_κ : Tendsto (fun m ↦ x_seq (φ (κ m))) atTop (𝓝 xStar) :=
      hx_tend.comp hκ_mono.tendsto_atTop
    have hxHat_κ : Tendsto (fun m ↦ xHat_seq (φ (κ m))) atTop (𝓝 xStar) :=
      hxHat_tend.comp hκ_mono.tendsto_atTop
    have hdx_sub : Tendsto (fun m ↦ xHat_seq (φ (κ m)) - x_seq (φ (κ m))) atTop (𝓝 0) := by
      simpa only [sub_self] using hxHat_κ.sub hx_κ
    refine ⟨hxStar_mem, hg_feas, lamStar, fun j ↦ (Set.mem_univ_pi.mp hlamStar_mem j).1,
      fun j ↦ tendsto_nhds_unique (((tendsto_pi_nhds.mp hlam_tend) j).mul (by
        simpa only [quadOpMinorant_self] using tendsto_quadOpMinorant (B := B_g j) (hg_diff j)
          (hg_lip j) (fun m ↦ hx_mem (φ (κ m))) hxStar_mem hx_κ hxHat_κ))
        (tendsto_const_nhds.congr fun m ↦ (hlam_comp (ψ' m) j).symm),
      fun y hy ↦ le_of_tendsto (((hgrad_surr.comp hκ_mono.tendsto_atTop).add
        (tendsto_finset_sum_seq Finset.univ _ _ fun j _ ↦ ((tendsto_pi_nhds.mp hlam_tend) j).smul
          (by
            have hB0 : Tendsto (fun m ↦ (2 : ℝ) • B_g j (xHat_seq (φ (κ m)) -
                x_seq (φ (κ m)))) atTop (𝓝 0) := by
              simpa only [Function.comp_apply, map_zero, smul_zero] using
                (((B_g j).continuous.tendsto 0).comp hdx_sub).const_smul (2 : ℝ)
            have hgj : Tendsto (fun m ↦ gradient (g j) (x_seq (φ (κ m)))) atTop
                (𝓝 (gradient (g j) xStar)) := (hgradg j).comp hκ_mono.tendsto_atTop
            simpa only [add_zero] using hgj.add hB0))).inner
        ((tendsto_const_nhds (x := y)).sub hxHat_κ))
        (Filter.Eventually.of_forall fun m ↦ hlam_vi (ψ' m) y hy)⟩
  · rw [not_nonempty_iff] at hι; refine ⟨hxStar_mem, hg_feas, isEmptyElim, fun j ↦
      (IsEmpty.false j).elim, fun j ↦ (IsEmpty.false j).elim, fun y hy ↦ ?_⟩
    rw [Fintype.sum_empty, add_zero]
    exact le_of_tendsto (hgrad_surr.inner (tendsto_const_nhds.sub hxHat_tend))
      (Filter.Eventually.of_forall fun k ↦ inner_opQuadSurrogate_vi_of_isMaxOn hA_symm hS_conv
        τ p₀ 0 x_seq (fun _ ↦ 0) g_seq (φ k + 1) (hxHat_mem (φ k))
        (fun z hz ↦ hxHat_max (φ k) z hz fun j ↦ (IsEmpty.false j).elim) y hy)

/-- Continuity of subproblem maximizers under MFCQ: if `x_seq (φ k) → zStar`,
`opQuadSurrogateCoeff ... (φ k + 1) → pStar`, and `yStar` is the unique maximizer of
`y ↦ ⟪A y, y⟫_ℝ + ⟪pStar, y⟫_ℝ` on `K(zStar)`, then `xHat_seq (φ k) → yStar`. -/
theorem tendsto_subseq_minorant_max_of_mfcq [Finite ι] {S : Set E} (hS_conv : Convex ℝ S)
    (hS_comp : IsCompact S) {g : ι → E → ℝ} {L_g : ℝ} {A : E →L[ℝ] E} {ε₀ : ℝ} {p₀ : E}
    {B_g : ι → E →L[ℝ] E} (hA_symm : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (hε₀ : 0 < ε₀)
    (hA_neg : ∀ u : E, ⟪A u, u⟫_ℝ ≤ -ε₀ * ‖u‖ ^ 2)
    (hBg_nonpos : ∀ j, ∀ u : E, ⟪B_g j u, u⟫_ℝ ≤ 0)
    (hg_diff : ∀ j, ∀ z ∈ S, DifferentiableAt ℝ (g j) z)
    (hg_lip : ∀ j, ∀ y ∈ S, ∀ z ∈ S, ‖gradient (g j) y - gradient (g j) z‖ ≤ L_g * ‖y - z‖)
    {τ : ℕ → ℝ} {x_seq xHat_seq g_seq : ℕ → E} {zStar yStar pStar : E}
    (hzStar_mem : zStar ∈ S) (hg_feas : ∀ j, 0 ≤ g j zStar) (hMFCQ : SatisfiesMFCQOn S g zStar)
    (hyStar_mem : yStar ∈ S) (hyStar_feas : ∀ j, 0 ≤ quadOpMinorant (g j) (B_g j) zStar yStar)
    (hyStar_max : ∀ y ∈ S, (∀ j, 0 ≤ quadOpMinorant (g j) (B_g j) zStar y) →
      ⟪A y, y⟫_ℝ + ⟪pStar, y⟫_ℝ ≤ ⟪A yStar, yStar⟫_ℝ + ⟪pStar, yStar⟫_ℝ)
    {φ : ℕ → ℕ} (hx_mem : ∀ k, x_seq (φ k) ∈ S) (hxHat_mem : ∀ k, xHat_seq (φ k) ∈ S)
    (hxHat_feas : ∀ k j, 0 ≤ quadOpMinorant (g j) (B_g j) (x_seq (φ k)) (xHat_seq (φ k)))
    (hxHat_max : ∀ k, ∀ y ∈ S, (∀ j, 0 ≤ quadOpMinorant (g j) (B_g j) (x_seq (φ k)) y) →
      opQuadSurrogateEval A τ p₀ 0 x_seq (fun _ ↦ 0) g_seq (φ k + 1) y ≤
        opQuadSurrogateEval A τ p₀ 0 x_seq (fun _ ↦ 0) g_seq (φ k + 1) (xHat_seq (φ k)))
    (hx_tend : Tendsto (fun k ↦ x_seq (φ k)) atTop (𝓝 zStar))
    (hp_tend : Tendsto (fun k ↦ opQuadSurrogateCoeff A τ p₀ x_seq g_seq (φ k + 1)) atTop
      (𝓝 pStar)) : Tendsto (fun k ↦ xHat_seq (φ k)) atTop (𝓝 yStar) := by
  have hxHat_vi : ∀ k, ∀ y ∈ S, (∀ j, 0 ≤ quadOpMinorant (g j) (B_g j) (x_seq (φ k)) y) →
      ⟪(2 : ℝ) • A (xHat_seq (φ k)) + opQuadSurrogateCoeff A τ p₀ x_seq g_seq (φ k + 1),
        y - xHat_seq (φ k)⟫_ℝ ≤ 0 := fun k y hy hfy ↦ inner_opQuadSurrogate_vi_of_isMaxOn hA_symm
    (convex_opMinorantFeasible hS_conv g hBg_nonpos (x_seq (φ k))) τ p₀ 0 x_seq (fun _ ↦ 0) g_seq
    (φ k + 1) ⟨hxHat_mem k, hxHat_feas k⟩ (fun w hw ↦ hxHat_max k w hw.1 hw.2) y ⟨hy, hfy⟩
  refine Optimization.tendsto_of_isCompact_of_unique_mapClusterPt hS_comp hxHat_mem
    fun yBar hcl ↦ ?_
  obtain ⟨ψ, hψ_mono, hyHat_tend⟩ := hcl.tendsto_subseq
  have hx_ψ := hx_tend.comp hψ_mono.tendsto_atTop; have hp_ψ := hp_tend.comp hψ_mono.tendsto_atTop
  have hyBar_mem : yBar ∈ S :=
    hS_comp.isClosed.mem_of_tendsto hyHat_tend (Eventually.of_forall fun m ↦ hxHat_mem (ψ m))
  have hyBar_feas : ∀ j, 0 ≤ quadOpMinorant (g j) (B_g j) zStar yBar := fun j ↦ ge_of_tendsto
    (tendsto_quadOpMinorant (B := B_g j) (hg_diff j) (hg_lip j) (fun m ↦ hx_mem (ψ m))
      hzStar_mem hx_ψ hyHat_tend) (Eventually.of_forall fun m ↦ hxHat_feas (ψ m) j)
  let Kz := {y ∈ S | ∀ j, 0 ≤ quadOpMinorant (g j) (B_g j) zStar y}
  have hyStar_vi := isMaxOn_opQuadForm_vi (convex_opMinorantFeasible hS_conv g hBg_nonpos zStar)
    hA_symm pStar ⟨hyStar_mem, hyStar_feas⟩ (fun w hw ↦ hyStar_max w hw.1 hw.2)
  have hyBar_vi : ∀ w ∈ Kz, ⟪(2 : ℝ) • A yBar + pStar, w - yBar⟫_ℝ ≤ 0 := fun w hw ↦ by
    have hsur_ψ : Tendsto (fun m ↦ (2 : ℝ) • A (xHat_seq (φ (ψ m))) +
        opQuadSurrogateCoeff A τ p₀ x_seq g_seq (φ (ψ m) + 1)) atTop
        (𝓝 ((2 : ℝ) • A yBar + pStar)) :=
      (((A.continuous.tendsto yBar).comp hyHat_tend).const_smul (2 : ℝ)).add hp_ψ
    by_cases hι : Nonempty ι
    · obtain ⟨d, α, _, _, hw_s_mem, hΦ_pos⟩ :=
        exists_mfcq_minorant_slater_point hS_conv (B_g := B_g) hzStar_mem hg_feas hMFCQ
      let w_s : E := (1 - α) • zStar + α • d
      have hw_s_pos : ∀ j, 0 < quadOpMinorant (g j) (B_g j) zStar w_s := fun j ↦ by
        rw [quadOpMinorant_apply, show w_s - zStar = α • (d - zStar) by dsimp [w_s]; module,
          real_inner_smul_right, map_smul, real_inner_smul_left, real_inner_smul_right]
        linarith [hΦ_pos j]
      have hw_theta : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
          ⟪(2 : ℝ) • A yBar + pStar, ((1 - θ) • w + θ • w_s) - yBar⟫_ℝ ≤ 0 := fun θ hθ ↦ by
        let wθ := (1 - θ) • w + θ • w_s
        have hwθ_pos : ∀ j, 0 < quadOpMinorant (g j) (B_g j) zStar wθ := fun j ↦ by
          have hc := (concaveOn_quadOpMinorant (g j) (hBg_nonpos j) zStar).2 (Set.mem_univ w)
            (Set.mem_univ w_s) (by linarith [hθ.2] : 0 ≤ 1 - θ) hθ.1.le (by ring)
          simp only [smul_eq_mul] at hc
          nlinarith [mul_nonneg (by linarith [hθ.2] : 0 ≤ 1 - θ) (hw.2 j),
            mul_pos hθ.1 (hw_s_pos j)]
        obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr fun j ↦
          (tendsto_quadOpMinorant (B := B_g j) (hg_diff j) (hg_lip j) (fun m ↦ hx_mem (ψ m))
            hzStar_mem hx_ψ (tendsto_const_nhds (x := wθ))).eventually (le_mem_nhds (hwθ_pos j)))
        exact le_of_tendsto (hsur_ψ.inner (tendsto_const_nhds.sub hyHat_tend)) (eventually_atTop.mpr
          ⟨M₀, fun m hm ↦ hxHat_vi (ψ m) wθ (hS_conv hw.1 hw_s_mem (by linarith [hθ.2]) hθ.1.le
            (by ring)) (fun j ↦ hM₀ m hm j)⟩)
      let θ_seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
      have hθ_0 : Tendsto θ_seq atTop (𝓝 0) := by
        simpa only [θ_seq, one_div, Function.comp_def, id_eq] using tendsto_inv_atTop_zero.comp
          ((tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_id).comp
            tendsto_natCast_atTop_atTop)
      have hwθ_tend : Tendsto (fun n ↦ (1 - θ_seq n) • w + θ_seq n • w_s) atTop (𝓝 w) := by
        simpa only [sub_zero, one_smul, zero_smul, add_zero] using
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hθ_0).smul_const w).add (hθ_0.smul_const w_s)
      exact le_of_tendsto (tendsto_const_nhds.inner (hwθ_tend.sub tendsto_const_nhds))
        (Eventually.of_forall fun n ↦ hw_theta (θ_seq n) ⟨by positivity,
          (div_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n])).mpr (by linarith)⟩)
    · rw [not_nonempty_iff] at hι
      exact le_of_tendsto (hsur_ψ.inner (tendsto_const_nhds.sub hyHat_tend))
        (Eventually.of_forall fun m ↦ hxHat_vi (ψ m) w hw.1 fun j ↦ (IsEmpty.false j).elim)
  exact opVI_unique_of_neg hε₀ hA_neg (K := Kz) ⟨hyBar_mem, hyBar_feas⟩ ⟨hyStar_mem, hyStar_feas⟩
    hyBar_vi hyStar_vi

/-- Every cluster point `zStar` (`MapClusterPt zStar atTop x_seq`) satisfying MFCQ is a fixed point
of the limit subproblem (`yStar = zStar`) and is therefore `IsFiniteKKTStationaryOn S f g zStar`. -/
theorem cluster_point_kkt_of_mfcq [Fintype ι] {S : Set E} (hS_conv : Convex ℝ S)
    (hS_comp : IsCompact S) {f : E → ℝ} {g : ι → E → ℝ} {L L_g : ℝ} {A : E →L[ℝ] E} {ε₀ : ℝ}
    {p₀ : E} {B_g : ι → E →L[ℝ] E} (hA_symm : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (hε₀ : 0 < ε₀)
    (hA_neg : ∀ u : E, ⟪A u, u⟫_ℝ ≤ -ε₀ * ‖u‖ ^ 2)
    (hBg_symm : ∀ j, ∀ u v : E, ⟪B_g j u, v⟫_ℝ = ⟪u, B_g j v⟫_ℝ)
    (hBg_nonpos : ∀ j, ∀ u : E, ⟪B_g j u, u⟫_ℝ ≤ 0)
    (hf_lip : ∀ y ∈ S, ∀ z ∈ S, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    (hg_diff : ∀ j, ∀ z ∈ S, DifferentiableAt ℝ (g j) z)
    (hg_lip : ∀ j, ∀ y ∈ S, ∀ z ∈ S, ‖gradient (g j) y - gradient (g j) z‖ ≤ L_g * ‖y - z‖)
    {τ γ : ℕ → ℝ} (hγ_pos : ∀ r, 0 < γ r) (hγ_ns : ¬ Summable γ) {x_seq xHat_seq g_seq : ℕ → E}
    (hx_mem : ∀ r, x_seq r ∈ S) (hx_feas : ∀ r j, 0 ≤ g j (x_seq r))
    (hxHat_mem : ∀ r, xHat_seq r ∈ S)
    (hxHat_feas : ∀ r j, 0 ≤ quadOpMinorant (g j) (B_g j) (x_seq r) (xHat_seq r))
    (hx_upd : ∀ r, x_seq (r + 1) - x_seq r = γ r • (xHat_seq r - x_seq r))
    (hxHat_max : ∀ r, ∀ y ∈ S, (∀ j, 0 ≤ quadOpMinorant (g j) (B_g j) (x_seq r) y) →
      opQuadSurrogateEval A τ p₀ 0 x_seq (fun _ ↦ 0) g_seq (r + 1) y ≤
        opQuadSurrogateEval A τ p₀ 0 x_seq (fun _ ↦ 0) g_seq (r + 1) (xHat_seq r))
    (hsum : Summable (fun r ↦ γ r * ‖xHat_seq r - x_seq r‖ ^ 2))
    (he_post_0 : Tendsto (fun r ↦ (2 : ℝ) • A (x_seq r) +
      opQuadSurrogateCoeff A τ p₀ x_seq g_seq (r + 1) - gradient f (x_seq r)) atTop (𝓝 0))
    {zStar : E} (hcl : MapClusterPt zStar atTop x_seq) (hMFCQ : SatisfiesMFCQOn S g zStar) :
    IsFiniteKKTStationaryOn S f g zStar := by
  obtain ⟨φ, hφ_mono, hx_tend⟩ := hcl.tendsto_subseq
  have hzStar_mem : zStar ∈ S :=
    hS_comp.isClosed.mem_of_tendsto hx_tend (Eventually.of_forall fun k ↦ hx_mem (φ k))
  have hg_feas : ∀ j, 0 ≤ g j zStar := fun j ↦
    ge_of_tendsto ((hg_diff j zStar hzStar_mem).continuousAt.tendsto.comp hx_tend)
      (Eventually.of_forall fun k ↦ hx_feas (φ k) j)
  let pStar : E := gradient f zStar - (2 : ℝ) • A zStar
  obtain ⟨yStar, ⟨⟨hyStar_mem, hyStar_feas⟩, hyStar_max⟩, _⟩ := exists_unique_opVI_minorant_max
    hS_conv hS_comp g hA_symm hε₀ hA_neg hBg_nonpos hzStar_mem hg_feas pStar
  have hp_tend_of : ∀ {ψ : ℕ → ℕ}, StrictMono ψ → Tendsto (fun k ↦ x_seq (ψ k)) atTop (𝓝 zStar) →
      Tendsto (fun k ↦ opQuadSurrogateCoeff A τ p₀ x_seq g_seq (ψ k + 1)) atTop (𝓝 pStar) := by
    intro ψ hψ_mono hx_ψ
    have hadd := ((tendsto_grad_of_lip hf_lip (fun k ↦ hx_mem (ψ k)) hzStar_mem hx_ψ).sub
      (((A.continuous.tendsto zStar).comp hx_ψ).const_smul (2 : ℝ))).add
      (he_post_0.comp hψ_mono.tendsto_atTop)
    rw [add_zero] at hadd; exact hadd.congr fun k ↦ by dsimp [Function.comp_def]; abel
  have hyStar_eq : yStar = zStar := by
    by_contra hne
    let δ : ℝ := ‖yStar - zStar‖ / 3
    have hδ_pos : 0 < δ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    have hloc : ∃ η > 0, ∃ R₀ : ℕ, ∀ r ≥ R₀, ‖x_seq r - zStar‖ < η →
        ‖xHat_seq r - yStar‖ < δ := by
      by_contra hnot; push Not at hnot
      have hpick : ∀ k N : ℕ, ∃ r ≥ N, ‖x_seq r - zStar‖ < 1 / ((k : ℝ) + 1) ∧
          δ ≤ ‖xHat_seq r - yStar‖ := fun k N ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity) N
      let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hpick 0 0))
        fun k pv ↦ Classical.choose (hpick (k + 1) (pv + 1))
      have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
        Nat.lt_of_succ_le (Classical.choose_spec (hpick (k + 1) (ψ k + 1))).1
      have hψ_pt : ∀ k, ‖x_seq (ψ k) - zStar‖ < 1 / ((k : ℝ) + 1) ∧ δ ≤ ‖xHat_seq (ψ k) - yStar‖
        | 0 => (Classical.choose_spec (hpick 0 0)).2
        | k + 1 => (Classical.choose_spec (hpick (k + 1) (ψ k + 1))).2
      have hx_ψ : Tendsto (fun k ↦ x_seq (ψ k)) atTop (𝓝 zStar) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ (hψ_pt k).1.le) tendsto_one_div_add_atTop_nhds_zero_nat)
      have hxHat_ψ := tendsto_subseq_minorant_max_of_mfcq hS_conv hS_comp hA_symm hε₀ hA_neg
        hBg_nonpos hg_diff hg_lip hzStar_mem hg_feas hMFCQ hyStar_mem hyStar_feas
        (fun y hy hfy ↦ hyStar_max ⟨hy, hfy⟩) (fun k ↦ hx_mem (ψ k)) (fun k ↦ hxHat_mem (ψ k))
        (fun k ↦ hxHat_feas (ψ k)) (fun k ↦ hxHat_max (ψ k)) hx_ψ (hp_tend_of hψ_mono hx_ψ)
      obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hxHat_ψ δ hδ_pos
      have h1 := hk₀ k₀ le_rfl; rw [dist_eq_norm] at h1; linarith [(hψ_pt k₀).2]
    obtain ⟨η₀, hη₀_pos, R₀, hR₀⟩ := hloc
    let η := min η₀ δ; have hη_pos : 0 < η := lt_min hη₀_pos hδ_pos
    have hgap : ∀ r ≥ R₀, ‖x_seq r - zStar‖ < η → δ ≤ ‖xHat_seq r - x_seq r‖ := fun r hr hx_lt ↦ by
      have h1 := hR₀ r hr (hx_lt.trans_le (min_le_left _ _))
      have h2 := hx_lt.trans_le (min_le_right _ _)
      rw [norm_sub_rev (xHat_seq r) yStar] at h1
      linarith [norm_sub_le_norm_sub_add_norm_sub yStar (xHat_seq r) zStar,
        norm_sub_le_norm_sub_add_norm_sub (xHat_seq r) (x_seq r) zStar,
        show ‖yStar - zStar‖ = 3 * δ by dsimp [δ]; ring]
    obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hsum.hasSum.tendsto_sum_nat (δ * (η / 2))
      (by positivity)
    have htail_bd : ∀ a b : ℕ, R₁ ≤ a → a ≤ b →
        ∑ r ∈ Finset.Ico a b, γ r * ‖xHat_seq r - x_seq r‖ ^ 2 < δ * (η / 2) := fun a b ha hab ↦ by
      have hsum_le := hsum.sum_le_tsum (Finset.range b) fun r _ ↦ mul_nonneg (hγ_pos r).le
        (sq_nonneg _)
      have hda := hR₁ a ha; rw [Real.dist_eq] at hda; rw [Finset.sum_Ico_eq_sub _ hab]
      linarith [(abs_lt.mp hda).1]
    obtain ⟨r₀, hr₀_ge, hr₀_ball⟩ := (Filter.frequently_atTop.mp ((mapClusterPt_iff_frequently.mp
      hcl) (Metric.ball zStar (η / 2)) (Metric.ball_mem_nhds zStar (half_pos hη_pos)))) (max R₀ R₁)
    rw [Metric.mem_ball, dist_eq_norm] at hr₀_ball
    by_cases hstay : ∀ r ≥ r₀, ‖x_seq r - zStar‖ < η
    · refine hγ_ns <| (summable_nat_add_iff r₀).mp <| Summable.of_nonneg_of_le
        (fun _ ↦ (hγ_pos _).le) (fun m ↦ ?_) (((summable_nat_add_iff r₀).mpr hsum).mul_left
          (δ ^ 2)⁻¹)
      have hgm := hgap (m + r₀) ((le_max_left R₀ R₁).trans (hr₀_ge.trans (Nat.le_add_left r₀ m)))
        (hstay _ (Nat.le_add_left r₀ m))
      have h1 : 1 ≤ (δ ^ 2)⁻¹ * ‖xHat_seq (m + r₀) - x_seq (m + r₀)‖ ^ 2 := by
        rw [inv_mul_eq_div, one_le_div (by positivity)]
        exact pow_le_pow_left₀ hδ_pos.le hgm 2
      exact (le_mul_of_one_le_right (hγ_pos _).le h1).trans_eq (by ring)
    · push Not at hstay; obtain ⟨m₀, hm₀_ge, hm₀_out⟩ := hstay
      let exitSet : Finset ℕ := (Finset.Icc r₀ m₀).filter (fun r ↦ η ≤ ‖x_seq r - zStar‖)
      have hm₀_mem : m₀ ∈ exitSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm₀_ge, le_rfl⟩, hm₀_out⟩
      let n : ℕ := exitSet.min' ⟨m₀, hm₀_mem⟩; have hn_mem := Finset.min'_mem exitSet ⟨m₀, hm₀_mem⟩
      have hr₀_lt_n : r₀ < n := by
        rcases (Finset.mem_Icc.mp (Finset.mem_filter.mp hn_mem).1).1.eq_or_lt with heq | hlt
        · linarith [show η ≤ ‖x_seq r₀ - zStar‖ from heq ▸ (Finset.mem_filter.mp hn_mem).2]
        · exact hlt
      have hin_ico : ∀ r ∈ Finset.Ico r₀ n, ‖x_seq r - zStar‖ < η := fun r hr ↦ by
        by_contra hge; push Not at hge
        have := Finset.min'_le exitSet r (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨(Finset.mem_Ico.mp hr).1, (Finset.mem_Ico.mp hr).2.le.trans
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hn_mem).1).2⟩, hge⟩)
        have := (Finset.mem_Ico.mp hr).2; omega
      have hsum_vec : x_seq n - x_seq r₀ = ∑ r ∈ Finset.Ico r₀ n, (x_seq (r + 1) - x_seq r) := by
        induction n, hr₀_lt_n.le using Nat.le_induction with
        | base => simp
        | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ← ih]; abel
      have htele : η / 2 < ∑ r ∈ Finset.Ico r₀ n, γ r * ‖xHat_seq r - x_seq r‖ := calc
        η / 2 < ‖x_seq n - x_seq r₀‖ := by
            linarith [norm_sub_le_norm_sub_add_norm_sub (x_seq n) (x_seq r₀) zStar,
              (Finset.mem_filter.mp hn_mem).2]
        _ ≤ ∑ r ∈ Finset.Ico r₀ n, ‖x_seq (r + 1) - x_seq r‖ := hsum_vec ▸ norm_sum_le _ _
        _ = ∑ r ∈ Finset.Ico r₀ n, γ r * ‖xHat_seq r - x_seq r‖ := Finset.sum_congr rfl fun r _ ↦
            by rw [hx_upd r, norm_smul, Real.norm_of_nonneg (hγ_pos r).le]
      have hstep_le : ∑ r ∈ Finset.Ico r₀ n, γ r * ‖xHat_seq r - x_seq r‖ ≤
          δ⁻¹ * ∑ r ∈ Finset.Ico r₀ n, γ r * ‖xHat_seq r - x_seq r‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr ↦ ?_
        have hgr := hgap r ((le_max_left R₀ R₁).trans (hr₀_ge.trans (Finset.mem_Ico.mp hr).1))
          (hin_ico r hr)
        have h1 : ‖xHat_seq r - x_seq r‖ ≤ δ⁻¹ * ‖xHat_seq r - x_seq r‖ ^ 2 := by
          rw [inv_mul_eq_div, le_div_iff₀ hδ_pos, sq]
          nlinarith [norm_nonneg (xHat_seq r - x_seq r)]
        exact (mul_le_mul_of_nonneg_left h1 (hγ_pos r).le).trans_eq (by ring)
      have hlt_tail := mul_lt_mul_of_pos_left
        (htail_bd r₀ n ((le_max_right R₀ R₁).trans hr₀_ge) hr₀_lt_n.le) (inv_pos.mpr hδ_pos)
      rw [inv_mul_cancel_left₀ hδ_pos.ne'] at hlt_tail; linarith
  have hxHat_tend := tendsto_subseq_minorant_max_of_mfcq hS_conv hS_comp hA_symm hε₀ hA_neg
    hBg_nonpos hg_diff hg_lip hzStar_mem hg_feas hMFCQ (hyStar_eq ▸ hyStar_mem)
    (fun j ↦ hyStar_eq ▸ hyStar_feas j)
    (fun y hy hfy ↦ by rw [← hyStar_eq]; exact hyStar_max ⟨hy, hfy⟩) (fun k ↦ hx_mem (φ k))
    (fun k ↦ hxHat_mem (φ k)) (fun k ↦ hxHat_feas (φ k)) (fun k ↦ hxHat_max (φ k)) hx_tend
    (hp_tend_of hφ_mono hx_tend)
  exact mfcq_kkt_limit_of_subseq hS_conv hS_comp hA_symm hε₀ hA_neg hBg_symm hBg_nonpos hf_lip
    hg_diff hg_lip hx_mem hxHat_mem hxHat_feas hxHat_max he_post_0 hzStar_mem hg_feas hφ_mono
    hx_tend hxHat_tend hMFCQ

/-- Almost-sure CSSCA KKT convergence at **every** cluster point (`MapClusterPt`) satisfying
MFCQ for smooth maximization with operator curvature `A` and finitely many concave operator
minorant constraints (`B_g j`), under the Section III-A (line 220) step-size rule
`γ r / τ r → 0` (Section IV-C, line 349 of `arXiv:2308.06720v2`). -/
theorem cssca_finiteOpMinorant_ae_stationarity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} [Fintype ι] {S : Set E}
    (hS_conv : Convex ℝ S) (hS_comp : IsCompact S) {f : E → ℝ} {g : ι → E → ℝ} {L L_g : ℝ}
    {A : E →L[ℝ] E} {ε₀ σ_g : ℝ} {p₀ : E} {B_g : ι → E →L[ℝ] E}
    (hA_symm : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (hε₀ : 0 < ε₀)
    (hA_neg : ∀ u : E, ⟪A u, u⟫_ℝ ≤ -ε₀ * ‖u‖ ^ 2)
    (hBg_symm : ∀ j, ∀ u v : E, ⟪B_g j u, v⟫_ℝ = ⟪u, B_g j v⟫_ℝ)
    (hBg_nonpos : ∀ j, ∀ u : E, ⟪B_g j u, u⟫_ℝ ≤ 0) (hf_diff : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hf_lip : ∀ y ∈ S, ∀ z ∈ S, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    (hg_diff : ∀ j, ∀ z ∈ S, DifferentiableAt ℝ (g j) z)
    (hg_lip : ∀ j, ∀ y ∈ S, ∀ z ∈ S, ‖gradient (g j) y - gradient (g j) z‖ ≤ L_g * ‖y - z‖)
    (hg_minor : ∀ j, ∀ x ∈ S, ∀ y ∈ S, quadOpMinorant (g j) (B_g j) x y ≤ g j y)
    {τ γ : ℕ → ℝ} (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1) (hτ_ns : ¬ Summable τ)
    (hτ_sq : Summable (fun r ↦ τ r ^ 2)) (hγ_pos : ∀ r, 0 < γ r) (hγ_le : ∀ r, γ r ≤ 1)
    (hγ_ns : ¬ Summable γ) (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hγτ_zero : Tendsto (fun r ↦ γ r / τ r) atTop (𝓝 0)) {x xHat g_obj : ℕ → Ω → E}
    (hx0_mem : ∀ ω, x 0 ω ∈ S) (hx0_feas : ∀ ω j, 0 ≤ g j (x 0 ω)) (hxHat_mem : ∀ r ω, xHat r ω ∈ S)
    (hxHat_feas : ∀ r ω j, 0 ≤ quadOpMinorant (g j) (B_g j) (x r ω) (xHat r ω))
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hxHat_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (xHat r))
    (hg_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g_obj r)) (hg_memLp : ∀ r, MemLp (g_obj r) 2 μ)
    (hg_unbiased : ∀ r, μ[g_obj r | ℱ r] =ᵐ[μ] fun ω ↦ gradient f (x r ω))
    (hg_var : ∀ r, μ[fun ω ↦ ‖g_obj r ω - gradient f (x r ω)‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g ^ 2)
    (hx_upd : ∀ r ω, x (r + 1) ω = convexUpdate (γ r) (x r ω) (xHat r ω))
    (hxHat_max : ∀ r ω, ∀ y ∈ S, (∀ j, 0 ≤ quadOpMinorant (g j) (B_g j) (x r ω) y) →
      opQuadSurrogateEval A τ p₀ 0 (x · ω) (fun _ ↦ 0) (g_obj · ω) (r + 1) y ≤
        opQuadSurrogateEval A τ p₀ 0 (x · ω) (fun _ ↦ 0) (g_obj · ω) (r + 1) (xHat r ω)) :
    ∀ᵐ ω ∂μ, (∀ r, x r ω ∈ S ∧ ∀ j, 0 ≤ g j (x r ω)) ∧
      Summable (fun r ↦ γ r * ‖xHat r ω - x r ω‖ ^ 2) ∧
      (∃ xStar ∈ S, MapClusterPt xStar atTop (x · ω)) ∧
      (∀ xStar, MapClusterPt xStar atTop (x · ω) → xStar ∈ S ∧ (∀ j, 0 ≤ g j xStar) ∧
        (SatisfiesMFCQOn S g xStar → IsFiniteKKTStationaryOn S f g xStar)) := by
  have hΩ_ne : Nonempty Ω := by_contra fun h ↦ zero_ne_one ((by
    rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measure_empty] :
      (μ Set.univ : ℝ≥0∞) = 0).symm.trans measure_univ)
  have hfeas : ∀ r ω, x r ω ∈ S ∧ ∀ j, 0 ≤ g j (x r ω) := fun r ω ↦ Nat.rec ⟨hx0_mem ω, hx0_feas ω⟩
    (fun k ih ↦ by
      have hxn : x (k + 1) ω ∈ {y ∈ S | ∀ j, 0 ≤ quadOpMinorant (g j) (B_g j) (x k ω) y} := by
        rw [hx_upd k ω]
        exact convexUpdate_mem_of_convex (convex_opMinorantFeasible hS_conv g hBg_nonpos (x k ω))
          (hγ_pos k).le (hγ_le k) ⟨ih.1, fun j ↦ by rw [quadOpMinorant_self]; exact ih.2 j⟩
          ⟨hxHat_mem k ω, hxHat_feas k ω⟩
      exact ⟨hxn.1, fun j ↦ (hxn.2 j).trans (hg_minor j _ ih.1 _ hxn.1)⟩) r
  have hvi_cur : ∀ r ω,
      ⟪(2 : ℝ) • A (xHat r ω) + opQuadSurrogateCoeff A τ p₀ (x · ω) (g_obj · ω) (r + 1),
        x r ω - xHat r ω⟫_ℝ ≤ 0 := fun r ω ↦
    inner_opQuadSurrogate_vi_of_isMaxOn hA_symm
      (convex_opMinorantFeasible hS_conv g hBg_nonpos (x r ω)) τ p₀ 0 (x · ω) (fun _ ↦ 0)
      (g_obj · ω) (r + 1) ⟨hxHat_mem r ω, hxHat_feas r ω⟩ (fun y hy ↦ hxHat_max r ω y hy.1 hy.2)
      (x r ω) ⟨(hfeas r ω).1, fun j ↦ by rw [quadOpMinorant_self]; exact (hfeas r ω).2 j⟩
  have hae := cssca_op_ae_error_and_summable_step_sq ⟨x 0 hΩ_ne.some, hx0_mem hΩ_ne.some⟩ hS_conv
    hS_comp.isClosed hS_comp.isBounded hA_symm hε₀ hA_neg hf_diff hf_lip hτ_pos hτ_le hτ_ns hτ_sq
    hγ_pos hγ_le hγ_zero hγτ_zero hx0_mem hxHat_mem hx0_meas hxHat_meas hg_meas hg_memLp
    hg_unbiased hg_var hx_upd hvi_cur
  filter_upwards [hae] with ω ⟨he_post_0, hsum⟩
  obtain ⟨x0Star, hx0Star_mem, hcp0⟩ := hS_comp.exists_clusterPt (f := map (x · ω) atTop)
    (le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall fun r ↦ (hfeas r ω).1)))
  refine ⟨(fun r ↦ hfeas r ω), hsum, ⟨x0Star, hx0Star_mem, hcp0⟩, fun xStar hcl ↦ ?_⟩
  obtain ⟨φ, _, hx_tend⟩ := hcl.tendsto_subseq
  have hxStar_mem : xStar ∈ S :=
    hS_comp.isClosed.mem_of_tendsto hx_tend (Eventually.of_forall fun k ↦ (hfeas (φ k) ω).1)
  refine ⟨hxStar_mem, fun j ↦ ge_of_tendsto
      ((hg_diff j xStar hxStar_mem).continuousAt.tendsto.comp hx_tend)
      (Eventually.of_forall fun k ↦ (hfeas (φ k) ω).2 j),
    fun hMFCQ ↦ cluster_point_kkt_of_mfcq hS_conv hS_comp hA_symm hε₀ hA_neg hBg_symm hBg_nonpos
      hf_lip hg_diff hg_lip hγ_pos hγ_ns (fun r ↦ (hfeas r ω).1) (fun r ↦ (hfeas r ω).2)
      (hxHat_mem · ω) (hxHat_feas · ω) (fun r ↦ by rw [hx_upd r ω, convexUpdate_def]; module)
      (hxHat_max · ω) hsum (tendsto_zero_iff_norm_tendsto_zero.mpr he_post_0) hcl hMFCQ⟩

/-- Scalar specialization of `cssca_finiteOpMinorant_ae_stationarity` for scalar surrogate
curvature `ε < 0` and scalar quadratic minorants `quadMinorant (g j) (τ_g j)` (`τ_g j ≤ 0`). -/
theorem cssca_finiteMinorant_ae_stationarity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} [Fintype ι] {S : Set E}
    (hS_conv : Convex ℝ S) (hS_comp : IsCompact S) {f : E → ℝ} {g : ι → E → ℝ}
    {L L_g ε σ_g : ℝ} {p₀ : E} {τ_g : ι → ℝ} (hε : ε < 0) (hτg_nonpos : ∀ j, τ_g j ≤ 0)
    (hf_diff : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hf_lip : ∀ y ∈ S, ∀ z ∈ S, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    (hg_diff : ∀ j, ∀ z ∈ S, DifferentiableAt ℝ (g j) z)
    (hg_lip : ∀ j, ∀ y ∈ S, ∀ z ∈ S, ‖gradient (g j) y - gradient (g j) z‖ ≤ L_g * ‖y - z‖)
    (hg_minor : ∀ j, ∀ x ∈ S, ∀ y ∈ S, quadMinorant (g j) (τ_g j) x y ≤ g j y)
    {τ γ : ℕ → ℝ} (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1) (hτ_ns : ¬ Summable τ)
    (hτ_sq : Summable (fun r ↦ τ r ^ 2)) (hγ_pos : ∀ r, 0 < γ r) (hγ_le : ∀ r, γ r ≤ 1)
    (hγ_ns : ¬ Summable γ) (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hγτ_zero : Tendsto (fun r ↦ γ r / τ r) atTop (𝓝 0)) {x xHat g_obj : ℕ → Ω → E}
    (hx0_mem : ∀ ω, x 0 ω ∈ S) (hx0_feas : ∀ ω j, 0 ≤ g j (x 0 ω)) (hxHat_mem : ∀ r ω, xHat r ω ∈ S)
    (hxHat_feas : ∀ r ω j, 0 ≤ quadMinorant (g j) (τ_g j) (x r ω) (xHat r ω))
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hxHat_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (xHat r))
    (hg_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g_obj r)) (hg_memLp : ∀ r, MemLp (g_obj r) 2 μ)
    (hg_unbiased : ∀ r, μ[g_obj r | ℱ r] =ᵐ[μ] fun ω ↦ gradient f (x r ω))
    (hg_var : ∀ r, μ[fun ω ↦ ‖g_obj r ω - gradient f (x r ω)‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g ^ 2)
    (hx_upd : ∀ r ω, x (r + 1) ω = convexUpdate (γ r) (x r ω) (xHat r ω))
    (hxHat_max : ∀ r ω, ∀ y ∈ S, (∀ j, 0 ≤ quadMinorant (g j) (τ_g j) (x r ω) y) →
      Optimization.quadSurrogateEval ε τ p₀ 0 (x · ω) (fun _ ↦ 0) (g_obj · ω) (r + 1) y ≤
        Optimization.quadSurrogateEval ε τ p₀ 0 (x · ω) (fun _ ↦ 0) (g_obj · ω) (r + 1)
          (xHat r ω)) :
    ∀ᵐ ω ∂μ, (∀ r, x r ω ∈ S ∧ ∀ j, 0 ≤ g j (x r ω)) ∧
      Summable (fun r ↦ γ r * ‖xHat r ω - x r ω‖ ^ 2) ∧
      (∃ xStar ∈ S, MapClusterPt xStar atTop (x · ω)) ∧
      (∀ xStar, MapClusterPt xStar atTop (x · ω) → xStar ∈ S ∧ (∀ j, 0 ≤ g j xStar) ∧
        (SatisfiesMFCQOn S g xStar → IsFiniteKKTStationaryOn S f g xStar)) :=
  cssca_finiteOpMinorant_ae_stationarity hS_conv hS_comp (A := ε • ContinuousLinearMap.id ℝ E)
    (ε₀ := -ε) (B_g := fun j ↦ τ_g j • ContinuousLinearMap.id ℝ E)
    (fun _ _ ↦ by simp [real_inner_smul_left, real_inner_smul_right]) (neg_pos.mpr hε)
    (fun _ ↦ by simp [real_inner_smul_left])
    (fun _ _ _ ↦ by simp [real_inner_smul_left, real_inner_smul_right])
    (fun j u ↦ by
      rw [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      exact mul_nonpos_of_nonpos_of_nonneg (hτg_nonpos j) (sq_nonneg _))
    hf_diff hf_lip hg_diff hg_lip
    (fun j x hx y hy ↦ by simpa only [quadMinorant_eq_quadOpMinorant] using hg_minor j x hx y hy)
    hτ_pos hτ_le hτ_ns hτ_sq hγ_pos hγ_le hγ_ns hγ_zero hγτ_zero hx0_mem hx0_feas hxHat_mem
    (fun r ω j ↦ by simpa only [quadMinorant_eq_quadOpMinorant] using hxHat_feas r ω j)
    hx0_meas hxHat_meas hg_meas hg_memLp hg_unbiased hg_var hx_upd
    (fun r ω y hy hfy ↦ by
      simpa only [opQuadSurrogateEval_smul_id] using hxHat_max r ω y hy
        (fun j ↦ by simpa only [quadMinorant_eq_quadOpMinorant] using hfy j))

end MinorantTheory

end
end Papers.arxiv_2308_06720
