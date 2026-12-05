module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xintai Chen, Biqian Feng, Yongpeng Wu,
   Derrick Wing Kwan Ng, Robert Schober, "Joint Beamforming and Antenna Movement Design for
   Moveable Antenna Systems Based on Statistical CSI", arXiv:2308.06720 (v1),
   https://arxiv.org/abs/2308.06720v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SuccessiveConvex.Basic
public import Papers.arxiv_2308_06720.CSSCA
public import Papers.arxiv_2308_06720.ConvexProjection
public import Papers.arxiv_2308_06720.RobbinsSiegmund

/-!
# Almost-Sure CSSCA Variational-Inequality Stationarity Core

Proves `cssca_op_ae_error_and_summable_step_sq`, `cssca_convexConstrained_op_ae_stationarity`
(negative-definite self-adjoint curvature `A : E →L[ℝ] E`), and
`cssca_convexConstrained_ae_stationarity` (scalar `ε < 0`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), matching `γ^t / τ^t → 0` in Section III-A (line 220) and
Section IV-C (line 349) of `arXiv:2308.06720v1`.
-/

public section
namespace Papers.arxiv_2308_06720
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
noncomputable section

/-- First-order variational-inequality stationarity for maximization over `C`:
`xStar ∈ C` and `⟪∇f(xStar), y - xStar⟫ ≤ 0` for all `y ∈ C`. -/
def IsVariationalStationaryOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (C : Set E) (f : E → ℝ) (xStar : E) : Prop :=
  xStar ∈ C ∧ ∀ y ∈ C, ⟪gradient f xStar, y - xStar⟫_ℝ ≤ 0

lemma isVariationalStationaryOn_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (C : Set E) (f : E → ℝ) (xStar : E) :
    IsVariationalStationaryOn C f xStar ↔
      xStar ∈ C ∧ ∀ y ∈ C, ⟪gradient f xStar, y - xStar⟫_ℝ ≤ 0 := Iff.rfl

section OpSurrogate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Operator-valued recursive quadratic surrogate `f_r : E → ℝ` with curvature `A : E →L[ℝ] E`. -/
def opQuadSurrogateEval (A : E →L[ℝ] E) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) : ℕ → E → ℝ
  | 0, y => ⟪A y, y⟫_ℝ + ⟪p₀, y⟫_ℝ + q₀
  | r + 1, y => (1 - τ r) * opQuadSurrogateEval A τ p₀ q₀ x v g r y +
      τ r * (v r + ⟪g r, y - x r⟫_ℝ + ⟪A (y - x r), y - x r⟫_ℝ)

@[simp, grind =] lemma opQuadSurrogateEval_zero (A : E →L[ℝ] E) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (y : E) :
    opQuadSurrogateEval A τ p₀ q₀ x v g 0 y = ⟪A y, y⟫_ℝ + ⟪p₀, y⟫_ℝ + q₀ := by
  conv_lhs => unfold opQuadSurrogateEval

@[simp, grind =] lemma opQuadSurrogateEval_succ (A : E →L[ℝ] E) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) (y : E) :
    opQuadSurrogateEval A τ p₀ q₀ x v g (r + 1) y = (1 - τ r) * opQuadSurrogateEval A τ p₀ q₀ x v
      g r y + τ r * (v r + ⟪g r, y - x r⟫_ℝ + ⟪A (y - x r), y - x r⟫_ℝ) := by
  conv_lhs => unfold opQuadSurrogateEval

/-- Recursive linear coefficient sequence `p_r ∈ E` of `opQuadSurrogateEval`. -/
def opQuadSurrogateCoeff (A : E →L[ℝ] E) (τ : ℕ → ℝ) (p₀ : E) (x g : ℕ → E) : ℕ → E
  | 0 => p₀
  | r + 1 => (1 - τ r) • opQuadSurrogateCoeff A τ p₀ x g r + τ r • (g r - (2 : ℝ) • A (x r))

@[simp, grind =] lemma opQuadSurrogateCoeff_zero (A : E →L[ℝ] E) (τ : ℕ → ℝ) (p₀ : E)
    (x g : ℕ → E) : opQuadSurrogateCoeff A τ p₀ x g 0 = p₀ := by
  conv_lhs => unfold opQuadSurrogateCoeff

@[simp, grind =] lemma opQuadSurrogateCoeff_succ (A : E →L[ℝ] E) (τ : ℕ → ℝ) (p₀ : E)
    (x g : ℕ → E) (r : ℕ) : opQuadSurrogateCoeff A τ p₀ x g (r + 1) =
      (1 - τ r) • opQuadSurrogateCoeff A τ p₀ x g r + τ r • (g r - (2 : ℝ) • A (x r)) := by
  conv_lhs => unfold opQuadSurrogateCoeff

private lemma hasFDerivAt_opQuadForm (A : E →L[ℝ] E)
    (hA : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (p : E) (q : ℝ) (z : E) :
    HasFDerivAt (fun y ↦ ⟪A y, y⟫_ℝ + ⟪p, y⟫_ℝ + q)
      (innerSL ℝ ((2 : ℝ) • A z + p)) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro δ hδ
  filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hδ (by positivity : 0 < ‖A‖ + 1))]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hEq : (⟪A (z + h), z + h⟫_ℝ + ⟪p, z + h⟫_ℝ + q) - (⟪A z, z⟫_ℝ + ⟪p, z⟫_ℝ + q) -
      (innerSL ℝ ((2 : ℝ) • A z + p)) h = ⟪A h, h⟫_ℝ := by
    rw [innerSL_apply_apply, map_add, inner_add_left, inner_add_left, inner_add_right,
      inner_add_right, inner_add_right, real_inner_smul_left, hA z h, real_inner_comm (A h) z]
    ring
  have h2 : ‖A‖ * ‖h‖ + ‖h‖ ≤ δ := by
    have h1 := (le_div_iff₀ (by positivity : 0 < ‖A‖ + 1)).mp hh.le
    rw [mul_add, mul_one, mul_comm] at h1; exact h1
  rw [hEq, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_right (A.le_opNorm h)
    (norm_nonneg h)).trans (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg h])
    (norm_nonneg h))

theorem hasFDerivAt_opQuadSurrogateEval {A : E →L[ℝ] E} (hA : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ) (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) (y : E) :
    HasFDerivAt (opQuadSurrogateEval A τ p₀ q₀ x v g r)
      (innerSL ℝ ((2 : ℝ) • A y + opQuadSurrogateCoeff A τ p₀ x g r)) y := by
  induction r with
  | zero =>
    exact (hasFDerivAt_opQuadForm A hA p₀ q₀ y).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ opQuadSurrogateEval_zero A τ p₀ q₀ x v g z)
      |>.congr_fderiv (by rw [opQuadSurrogateCoeff_zero])
  | succ r ih =>
    have hstep : HasFDerivAt (fun z ↦ v r + ⟪g r, z - x r⟫_ℝ + ⟪A (z - x r), z - x r⟫_ℝ)
        (innerSL ℝ ((2 : ℝ) • A (y - x r) + g r)) y :=
      (((hasFDerivAt_opQuadForm A hA (g r) (v r) (y - x r)).comp y
        ((hasFDerivAt_id y).sub_const (x r))).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        simp only [Function.comp_apply, id_eq]; ring)).congr_fderiv
        (ContinuousLinearMap.comp_id _)
    refine (((ih.const_smul (1 - τ r)).add (hstep.const_smul (τ r))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by
        simp only [opQuadSurrogateEval_succ, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul])).congr_fderiv
      ?_
    ext w; simp only [opQuadSurrogateCoeff_succ, add_apply, smul_apply,
      innerSL_apply_apply, map_sub, smul_eq_mul, inner_add_left, inner_sub_left,
      real_inner_smul_left]; ring

theorem gradient_opQuadSurrogateEval [CompleteSpace E] {A : E →L[ℝ] E}
    (hA : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) (y : E) :
    gradient (opQuadSurrogateEval A τ p₀ q₀ x v g r) y =
      (2 : ℝ) • A y + opQuadSurrogateCoeff A τ p₀ x g r :=
  (hasGradientAt_iff_hasFDerivAt.mpr
    ((hasFDerivAt_opQuadSurrogateEval hA τ p₀ q₀ x v g r y).congr_fderiv (by ext w; rfl))).gradient

theorem inner_opQuadSurrogate_vi_of_isMaxOn [CompleteSpace E] {A : E →L[ℝ] E}
    (hA : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) {C : Set E} (hC : Convex ℝ C) (τ : ℕ → ℝ)
    (p₀ : E) (q₀ : ℝ) (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) {z : E} (hz : z ∈ C)
    (hmax : ∀ y ∈ C, opQuadSurrogateEval A τ p₀ q₀ x v g r y ≤
      opQuadSurrogateEval A τ p₀ q₀ x v g r z) :
    ∀ y ∈ C, ⟪(2 : ℝ) • A z + opQuadSurrogateCoeff A τ p₀ x g r, y - z⟫_ℝ ≤ 0 := fun y hy ↦ by
  have hvi := Optimization.inner_gradient_nonpos_of_isMaxOn_convex hC hz (fun w hw ↦ hmax w hw)
    (hasFDerivAt_opQuadSurrogateEval hA τ p₀ q₀ x v g r z).differentiableAt hy
  rwa [gradient_opQuadSurrogateEval hA] at hvi

theorem opQuadSurrogateEval_smul_id (ε : ℝ) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ) (x : ℕ → E)
    (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) (y : E) : opQuadSurrogateEval (ε • ContinuousLinearMap.id ℝ E)
      τ p₀ q₀ x v g r y = Optimization.quadSurrogateEval ε τ p₀ q₀ x v g r y := by
  induction r with
  | zero => simp only [opQuadSurrogateEval_zero, Optimization.quadSurrogateEval_zero,
      smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  | succ r ih => simp only [opQuadSurrogateEval_succ, Optimization.quadSurrogateEval_succ, ih,
      smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
end OpSurrogate

section DetHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma bounded_convex_smooth_bounds {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C)
    (hC_bdd : Bornology.IsBounded C) {f : E → ℝ} {L : ℝ} (hf_diff : ∀ z ∈ C, DifferentiableAt ℝ f z)
    (hf_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖) :
    ∃ R ≥ 0, ∃ M_f ≥ 0, (∀ z ∈ C, ‖z‖ ≤ R) ∧ (∀ y ∈ C, ∀ z ∈ C, ‖y - z‖ ≤ 2 * R) ∧
      (∀ z ∈ C, |f z| ≤ M_f) ∧
      (∀ y ∈ C, ∀ z ∈ C, ‖gradient f y - gradient f z‖ ≤ max L 0 * ‖y - z‖) := by
  obtain ⟨R_C, hR_C⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hC_bdd
  let R := max R_C 0; let z₀ := hC_ne.some; have hz₀ := hC_ne.some_mem; have hL' := le_max_right L 0
  have hf_l' : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f y - gradient f z‖ ≤ max L 0 * ‖y - z‖ :=
    fun y hy z hz ↦ (hf_lip y hy z hz).trans (mul_le_mul_of_nonneg_right (le_max_left L 0)
      (norm_nonneg _))
  have hC_n : ∀ z ∈ C, ‖z‖ ≤ R := fun z hz ↦ (show ‖z‖ ≤ R_C by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR_C hz).trans (le_max_left _ _)
  have hC_d : ∀ y ∈ C, ∀ z ∈ C, ‖y - z‖ ≤ 2 * R := fun y hy z hz ↦
    (norm_sub_le y z).trans (by linarith [hC_n y hy, hC_n z hz])
  refine ⟨R, le_max_right _ _, |f z₀| + ‖gradient f z₀‖ * (2 * R) + max L 0 * (2 * R) ^ 2,
    by positivity, hC_n, hC_d, fun z hz ↦ ?_, hf_l'⟩
  have hmvt := abs_le.mp (smooth_mvt_bound hC_conv hL' hf_diff hf_l' hz₀ hz)
  have hinner := (abs_real_inner_le_norm (gradient f z₀) (z - z₀)).trans
    (mul_le_mul_of_nonneg_left (hC_d z hz z₀ hz₀) (norm_nonneg _))
  have hquad := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (hC_d z hz z₀ hz₀) 2) hL'
  rw [abs_le] at hinner ⊢; constructor <;> linarith [le_abs_self (f z₀), neg_le_abs (f z₀)]

omit [CompleteSpace E] in
private lemma opVI_solution_lipschitz {C : Set E} {A : E →L[ℝ] E} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hA_neg : ∀ u : E, ⟪A u, u⟫_ℝ ≤ -ε₀ * ‖u‖ ^ 2) {v₁ v₂ p₁ p₂ : E} (hv₁ : v₁ ∈ C)
    (hv₂ : v₂ ∈ C) (hvi₁ : ∀ y ∈ C, ⟪(2 : ℝ) • A v₁ + p₁, y - v₁⟫_ℝ ≤ 0)
    (hvi₂ : ∀ y ∈ C, ⟪(2 : ℝ) • A v₂ + p₂, y - v₂⟫_ℝ ≤ 0) :
    ‖v₁ - v₂‖ ≤ (1 / (2 * ε₀)) * ‖p₁ - p₂‖ := by
  have h1 := hvi₁ v₂ hv₂; have h2 := hvi₂ v₁ hv₁
  rw [show v₂ - v₁ = -(v₁ - v₂) by abel, inner_neg_right] at h1
  have heq : ⟪(2 : ℝ) • A v₁ + p₁ - ((2 : ℝ) • A v₂ + p₂), v₁ - v₂⟫_ℝ =
      2 * ⟪A (v₁ - v₂), v₁ - v₂⟫_ℝ + ⟪p₁ - p₂, v₁ - v₂⟫_ℝ := by
    rw [show (2 : ℝ) • A v₁ + p₁ - ((2 : ℝ) • A v₂ + p₂) = (2 : ℝ) • A (v₁ - v₂) + (p₁ - p₂)
      by rw [map_sub, smul_sub]; abel, inner_add_left, real_inner_smul_left]
  have hsum : -2 * ⟪A (v₁ - v₂), v₁ - v₂⟫_ℝ ≤ ⟪p₁ - p₂, v₁ - v₂⟫_ℝ := by
    have := inner_sub_left (𝕜 := ℝ) ((2 : ℝ) • A v₁ + p₁) ((2 : ℝ) • A v₂ + p₂) (v₁ - v₂)
    linarith
  have hsq : 2 * ε₀ * ‖v₁ - v₂‖ ^ 2 ≤ ‖p₁ - p₂‖ * ‖v₁ - v₂‖ :=
    (by linarith [hA_neg (v₁ - v₂)] : 2 * ε₀ * ‖v₁ - v₂‖ ^ 2 ≤ -2 * ⟪A (v₁ - v₂), v₁ - v₂⟫_ℝ).trans
      (hsum.trans (real_inner_le_norm _ _))
  by_cases h0 : ‖v₁ - v₂‖ = 0
  · rw [h0]; positivity
  · have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity : 0 < 2 * ε₀)]; nlinarith

private lemma exists_opVI_solution {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C)
    (hC_closed : IsClosed C) {A : E →L[ℝ] E} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hA_neg : ∀ u : E, ⟪A u, u⟫_ℝ ≤ -ε₀ * ‖u‖ ^ 2) (p : E) :
    ∃ v ∈ C, ∀ y ∈ C, ⟪(2 : ℝ) • A v + p, y - v⟫_ℝ ≤ 0 := by
  let s := min (ε₀ / (2 * (‖A‖ ^ 2 + 1))) (1 / (4 * ε₀)); have hs_pos : 0 < s := by positivity
  have h4 : 4 * s * ε₀ ≤ 1 := by
    rw [mul_assoc, mul_comm s ε₀, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
  have hK_nn : 0 ≤ 1 - 2 * s * ε₀ := by linarith [mul_pos hs_pos hε₀]
  let K := Real.sqrt (1 - 2 * s * ε₀)
  have hK_lt : K < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith [mul_pos hs_pos hε₀])
  let T : E → E := fun v ↦ convexProj hC_ne hC_conv hC_closed (v + s • ((2 : ℝ) • A v + p))
  have hT_lip : ∀ u v, ‖T u - T v‖ ≤ K * ‖u - v‖ := fun u v ↦ by
    have h1 : s * (‖A‖ ^ 2 + 1) ≤ ε₀ / 2 := (le_div_iff₀ (by positivity : 0 < ‖A‖ ^ 2 + 1)).mp
      ((min_le_left _ _).trans_eq (div_div _ _ _).symm)
    rw [mul_add, mul_one] at h1
    have h4s : 4 * s ^ 2 * ‖A‖ ^ 2 ≤ 2 * s * ε₀ := by
      have := mul_le_mul_of_nonneg_left (by linarith : s * ‖A‖ ^ 2 ≤ ε₀ / 2)
        (by linarith : (0 : ℝ) ≤ 4 * s); linarith
    have h4An : (2 * s * ‖A (u - v)‖) ^ 2 ≤ (2 * s * ε₀) * ‖u - v‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (u - v))
        2).trans_eq (mul_pow _ _ 2)) (by positivity : (0 : ℝ) ≤ 4 * s ^ 2) |>.trans_eq
        (by ring)).trans_eq' (by ring) |>.trans (mul_le_mul_of_nonneg_right h4s (sq_nonneg _))
    refine le_of_sq_le_sq ((pow_le_pow_left₀ (norm_nonneg _) (norm_convexProj_sub hC_ne hC_conv
      hC_closed _ _) 2).trans ?_) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [show (u + s • ((2 : ℝ) • A u + p)) - (v + s • ((2 : ℝ) • A v + p)) = (u - v) + (2 * s) •
        A (u - v) by rw [map_sub]; module, norm_add_sq_real, norm_smul,
      Real.norm_of_nonneg (by positivity), real_inner_smul_right, real_inner_comm (A (u - v)) _,
      mul_pow, mul_pow, show (K * ‖u - v‖) ^ 2 = (1 - 2 * s * ε₀) * ‖u - v‖ ^ 2 by
        rw [mul_pow, Real.sq_sqrt hK_nn]]
    linarith [mul_le_mul_of_nonneg_left (hA_neg (u - v)) (by linarith : (0 : ℝ) ≤ 4 * s)]
  let u : ℕ → E := Nat.rec hC_ne.some fun _ prev ↦ T prev
  have hdist : ∀ n, dist (u n) (u (n + 1)) ≤ dist (u 0) (u 1) * K ^ n := fun n ↦ Nat.rec (by simp)
    (fun k ih ↦ by
      rw [dist_eq_norm, norm_sub_rev,
        show u (k + 2) - u (k + 1) = T (u (k + 1)) - T (u k) from rfl]
      exact (hT_lip _ _).trans <| (mul_le_mul_of_nonneg_left
        ((le_of_eq (by rw [← dist_eq_norm, dist_comm])).trans ih)
        (show 0 ≤ K from Real.sqrt_nonneg _)).trans_eq
        (by simp only [Nat.succ_eq_add_one]; ring)) n
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric K _ hK_lt hdist)
  have hTv : T v = v := tendsto_nhds_unique (((LipschitzWith.of_dist_le_mul (K := ⟨K,
    Real.sqrt_nonneg _⟩) fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hT_lip a b).continuous.tendsto
    v).comp hv) (hv.comp (tendsto_add_atTop_nat 1))
  have hTv' : convexProj hC_ne hC_conv hC_closed (v + s • ((2 : ℝ) • A v + p)) = v := hTv
  refine ⟨v, hTv' ▸ convexProj_mem hC_ne hC_conv hC_closed _, fun y hy ↦ ?_⟩
  have hvi := convexProj_vi hC_ne hC_conv hC_closed (v + s • ((2 : ℝ) • A v + p)) hy
  rw [hTv', add_sub_cancel_left, real_inner_smul_left] at hvi
  exact nonpos_of_mul_nonpos_right hvi hs_pos

private lemma tendsto_residual_zero_of_summable {C : Set E} (hC_ne : C.Nonempty)
    (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) {f : E → ℝ} {A : E →L[ℝ] E} {L' R ε₀ : ℝ}
    (hL' : 0 ≤ L') (hR : 0 ≤ R) (hε₀ : 0 < ε₀) (hA_neg : ∀ u : E, ⟪A u, u⟫_ℝ ≤ -ε₀ * ‖u‖ ^ 2)
    (hf_l' : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f y - gradient f z‖ ≤ L' * ‖y - z‖)
    (hC_d : ∀ y ∈ C, ∀ z ∈ C, ‖y - z‖ ≤ 2 * R) {γ : ℕ → ℝ} (hγ_pos : ∀ r, 0 < γ r)
    (hγ_ns : ¬ Summable γ) (hγ_zero : Tendsto γ atTop (𝓝 0))
    {x xHat p e_post : ℕ → E} (hx_mem : ∀ r, x r ∈ C)
    (hxHat_mem : ∀ r, xHat r ∈ C) (hx_upd : ∀ r, x (r + 1) = convexUpdate (γ r) (x r) (xHat r))
    (hvi : ∀ r, ∀ y ∈ C, ⟪(2 : ℝ) • A (xHat r) + p (r + 1), y - xHat r⟫_ℝ ≤ 0)
    (he_post_def : ∀ r, e_post r = (2 : ℝ) • A (x r) + p (r + 1) - gradient f (x r))
    (he_post_0 : Tendsto (fun r ↦ ‖e_post r‖) atTop (𝓝 0))
    (hsum_γd2 : Summable (fun r ↦ γ r * ‖xHat r - x r‖ ^ 2)) :
    Tendsto (fun r ↦ ‖xHat r - x r‖) atTop (𝓝 0) := by
  let α := 1 / (2 * ε₀); have hα_p : 0 < α := by positivity
  choose xStarM hxS_m hxS_v using fun z ↦
    exists_opVI_solution hC_ne hC_conv hC_closed hε₀ hA_neg (gradient f z - (2 : ℝ) • A z)
  have hlipM : ∀ y ∈ C, ∀ z ∈ C, ‖xStarM y - xStarM z‖ ≤ α * (L' + 2 * ‖A‖) * ‖y - z‖ :=
    fun y hy z hz ↦ (opVI_solution_lipschitz hε₀ hA_neg (hxS_m y) (hxS_m z) (hxS_v y)
      (hxS_v z)).trans (by
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hα_p.le
        rw [show (gradient f y - (2 : ℝ) • A y) - (gradient f z - (2 : ℝ) • A z) =
            (gradient f y - gradient f z) - (2 : ℝ) • A (y - z) by rw [map_sub, smul_sub]; abel]
        have hA2 : ‖(2 : ℝ) • A (y - z)‖ ≤ 2 * ‖A‖ * ‖y - z‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
          exact (mul_le_mul_of_nonneg_left (A.le_opNorm _) (by norm_num)).trans_eq (by ring)
        exact (norm_sub_le _ _).trans (by linarith [hf_l' y hy z hz]))
  have hdiff_0 : Tendsto (fun r ↦ ‖xStarM (x r) - x r‖ - ‖xHat r - x r‖) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun r ↦ α * ‖e_post r‖) (fun r ↦ by
      rw [Real.norm_eq_abs]; refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [show (xStarM (x r) - x r) - (xHat r - x r) = -(xHat r - xStarM (x r)) by abel, norm_neg]
      exact (opVI_solution_lipschitz hε₀ hA_neg (hxHat_mem r) (hxS_m (x r)) (hvi r)
        (hxS_v (x r))).trans_eq (by rw [show p (r + 1) - (gradient f (x r) - (2 : ℝ) • A (x r)) =
          e_post r by rw [he_post_def r]; abel]))
      (by simpa only [mul_zero] using he_post_0.const_mul α)
  have hu_0 := tendsto_zero_of_summable_mul_of_lipschitz (fun _ ↦ norm_nonneg _)
    (fun r ↦ (hγ_pos r).le) hγ_ns hγ_zero hsum_γd2 hdiff_0
    (L := (α * (L' + 2 * ‖A‖) + 1) * (2 * R)) (by positivity) fun r ↦ by
      have hb : |‖xStarM (x (r + 1)) - x (r + 1)‖ - ‖xStarM (x r) - x r‖| ≤
          ‖xStarM (x (r + 1)) - xStarM (x r)‖ + ‖x (r + 1) - x r‖ := by
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [sub_sub_sub_comm]
        exact norm_sub_le _ _
      have hdx : x (r + 1) - x r = γ r • (xHat r - x r) := by
        rw [hx_upd r, convexUpdate_def]; module
      have hc := hlipM _ (hx_mem (r + 1)) _ (hx_mem r); have hd := hC_d _ (hxHat_mem r) _
        (hx_mem r)
      rw [hdx, norm_smul, Real.norm_of_nonneg (hγ_pos r).le] at hb hc
      have hbd := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (hγ_pos r).le)
        (by positivity : 0 ≤ α * (L' + 2 * ‖A‖) + 1)
      linarith
  simpa only [sub_sub_cancel, sub_zero] using (hu_0.sub hdiff_0).congr fun r ↦ sub_sub_cancel _ _

private lemma cluster_point_variational_stationary {C : Set E} (hC_ne : C.Nonempty)
    (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) {f : E → ℝ} {A : E →L[ℝ] E} {L' : ℝ}
    (hL' : 0 ≤ L') (hf_l' : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f y - gradient f z‖ ≤ L' * ‖y - z‖)
    {x xHat p e_post : ℕ → E} (hx_mem : ∀ r, x r ∈ C)
    (hvi : ∀ r, ∀ y ∈ C, ⟪(2 : ℝ) • A (xHat r) + p (r + 1), y - xHat r⟫_ℝ ≤ 0)
    (he_post_def : ∀ r, e_post r = (2 : ℝ) • A (x r) + p (r + 1) - gradient f (x r))
    (he_post_0 : Tendsto (fun r ↦ ‖e_post r‖) atTop (𝓝 0))
    (hd_0 : Tendsto (fun r ↦ ‖xHat r - x r‖) atTop (𝓝 0))
    {xStar : E} (hcl : MapClusterPt xStar atTop x) : IsVariationalStationaryOn C f xStar := by
  let l : Filter ℕ := atTop ⊓ comap x (𝓝 xStar)
  have hl_ne : l.NeBot := (Filter.map_neBot_iff x).mp (by
    dsimp [l]; rw [Filter.push_pull, inf_comm]; exact hcl)
  have hx_l : Tendsto x l (𝓝 xStar) := tendsto_comap.mono_left inf_le_right
  have hxS_m : xStar ∈ C := hC_closed.mem_of_tendsto hx_l (Eventually.of_forall hx_mem)
  refine ⟨hxS_m, fun y hy ↦ ?_⟩
  have he_post_l := (tendsto_zero_iff_norm_tendsto_zero.mpr he_post_0).mono_left
    (inf_le_left : l ≤ atTop)
  have hd_l := (tendsto_zero_iff_norm_tendsto_zero.mpr hd_0).mono_left (inf_le_left : l ≤ atTop)
  have hxH_l : Tendsto xHat l (𝓝 xStar) := by
    rw [show xHat = fun r ↦ x r + (xHat r - x r) by ext r; abel]; simpa using hx_l.add hd_l
  have hgr_l : Tendsto (fun r ↦ gradient f (x r)) l (𝓝 (gradient f xStar)) := by
    rw [show (fun r ↦ gradient f (x r)) = fun r ↦ gradient f (convexProj hC_ne hC_conv hC_closed
        (x r)) by ext r; rw [convexProj_self hC_ne hC_conv hC_closed (hx_mem r)],
      ← convexProj_self hC_ne hC_conv hC_closed hxS_m]
    exact ((continuous_grad_convexProj hC_ne hC_conv hC_closed hL' hf_l').tendsto xStar).comp hx_l
  have hsur_l : Tendsto (fun r ↦ (2 : ℝ) • A (xHat r) + p (r + 1)) l (𝓝 (gradient f xStar)) := by
    rw [show (fun r ↦ (2 : ℝ) • A (xHat r) + p (r + 1)) = fun r ↦ gradient f (x r) + e_post r +
        (2 : ℝ) • A (xHat r - x r) by ext r; rw [he_post_def r, map_sub, smul_sub]; abel]
    have hAd_l : Tendsto (fun r ↦ (2 : ℝ) • A (xHat r - x r)) l (𝓝 0) := by
      simpa only [Function.comp_apply, map_zero, smul_zero] using
        ((A.continuous.tendsto 0).comp hd_l).const_smul (2 : ℝ)
    simpa only [add_zero] using (hgr_l.add he_post_l).add hAd_l
  exact le_of_tendsto (hsur_l.inner (tendsto_const_nhds.sub hxH_l))
    (Eventually.of_forall fun r ↦ hvi r y hy)
end DetHelpers

section StochHelpers
variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma iterates_meas_memLp {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C)
    (hC_closed : IsClosed C) {f : E → ℝ} (A : E →L[ℝ] E) {L' R : ℝ} (hL' : 0 ≤ L')
    (hC_n : ∀ z ∈ C, ‖z‖ ≤ R) (hC_d : ∀ y ∈ C, ∀ z ∈ C, ‖y - z‖ ≤ 2 * R)
    (hf_l' : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f y - gradient f z‖ ≤ L' * ‖y - z‖)
    (τ γ : ℕ → ℝ) (p₀ : E) {x xHat g : ℕ → Ω → E} (hx_mem : ∀ r ω, x r ω ∈ C)
    (hx0_m : StronglyMeasurable[ℱ 0] (x 0)) (hxHat_m : ∀ r, StronglyMeasurable[ℱ (r + 1)]
    (xHat r)) (hg_m : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g r)) (hg_Lp : ∀ r, MemLp (g r) 2 μ)
    (hx_upd : ∀ r ω, x (r + 1) ω = convexUpdate (γ r) (x r ω) (xHat r ω)) :
    let p : ℕ → Ω → E := fun r ω ↦ opQuadSurrogateCoeff A τ p₀ (x · ω) (g · ω) r
    let e : ℕ → Ω → E := fun r ω ↦ (2 : ℝ) • A (x r ω) + p r ω - gradient f (x r ω)
    let e_post : ℕ → Ω → E := fun r ω ↦ (2 : ℝ) • A (x r ω) + p (r + 1) ω - gradient f (x r ω)
    ∀ r, StronglyMeasurable[ℱ r] (x r) ∧ StronglyMeasurable[ℱ r] (fun ω ↦ gradient f (x r ω)) ∧
      MemLp (fun ω ↦ gradient f (x r ω)) 2 μ ∧ StronglyMeasurable[ℱ r] (e r) ∧ MemLp (e r) 2 μ ∧
      MemLp (e_post r) 2 μ := by
  intro p e e_post r
  have hx_m : ∀ k, StronglyMeasurable[ℱ k] (x k) := fun k ↦ Nat.rec hx0_m (fun j ih ↦ by
    rw [show x (j + 1) = fun ω ↦ (1 - γ j) • x j ω + γ j • xHat j ω by
      ext ω; rw [hx_upd j ω, convexUpdate_def]]
    exact ((ih.const_smul (1 - γ j)).mono (ℱ.mono (Nat.le_succ j))).add
      ((hxHat_m j).const_smul (γ j))) k
  have hgx_m : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ gradient f (x k ω)) := fun k ↦
    (show (fun ω ↦ gradient f (x k ω)) = (fun z ↦ gradient f (convexProj hC_ne hC_conv hC_closed
      z)) ∘ (x k) by ext ω; exact congrArg (gradient f) (convexProj_self hC_ne hC_conv hC_closed
      (hx_mem k ω)).symm) ▸ (continuous_grad_convexProj hC_ne hC_conv hC_closed hL'
      hf_l').comp_stronglyMeasurable (hx_m k)
  have hgx_Lp : ∀ k, MemLp (fun ω ↦ gradient f (x k ω)) 2 μ := fun k ↦ MemLp.of_bound
    ((hgx_m k).mono (ℱ.le k)).aestronglyMeasurable (‖gradient f hC_ne.some‖ + L' * (2 * R))
    (Eventually.of_forall fun ω ↦ by
      have h1 := norm_add_le (gradient f (x k ω) - gradient f hC_ne.some) (gradient f hC_ne.some)
      rw [sub_add_cancel] at h1; linarith [(hf_l' _ (hx_mem k ω) _ hC_ne.some_mem).trans
        (mul_le_mul_of_nonneg_left (hC_d _ (hx_mem k ω) _ hC_ne.some_mem) hL')])
  have hAx_m : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ A (x k ω)) := fun k ↦
    A.continuous.comp_stronglyMeasurable (hx_m k)
  have hAx_Lp : ∀ k, MemLp (fun ω ↦ A (x k ω)) 2 μ := fun k ↦ MemLp.of_bound
    ((hAx_m k).mono (ℱ.le k)).aestronglyMeasurable (‖A‖ * R) (Eventually.of_forall fun ω ↦
      (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC_n _ (hx_mem k ω)) (norm_nonneg A)))
  have hp_mi : ∀ k, StronglyMeasurable[ℱ k] (p k) ∧ MemLp (p k) 2 μ := fun k ↦ Nat.rec
    ⟨by rw [show p 0 = fun _ ↦ p₀ by ext ω; simp only [p, opQuadSurrogateCoeff_zero]]
        exact stronglyMeasurable_const,
     by rw [show p 0 = fun _ ↦ p₀ by ext ω; simp only [p, opQuadSurrogateCoeff_zero]]
        exact memLp_const p₀⟩
    (fun j ih ↦ by
      rw [show p (j + 1) = fun ω ↦ (1 - τ j) • p j ω + τ j • (g j ω - (2 : ℝ) • A (x j ω)) by
        ext ω; simp only [p, opQuadSurrogateCoeff_succ]]
      exact ⟨((ih.1.const_smul (1 - τ j)).mono (ℱ.mono (Nat.le_succ j))).add (((hg_m j).sub
          (((hAx_m j).const_smul (2 : ℝ)).mono (ℱ.mono (Nat.le_succ j)))).const_smul (τ j)),
        (ih.2.const_smul (1 - τ j)).add
          (((hg_Lp j).sub ((hAx_Lp j).const_smul (2 : ℝ))).const_smul (τ j))⟩) k
  exact ⟨hx_m r, hgx_m r, hgx_Lp r, (((hAx_m r).const_smul (2 : ℝ)).add (hp_mi r).1).sub (hgx_m r),
    (((hAx_Lp r).const_smul (2 : ℝ)).add (hp_mi r).2).sub (hgx_Lp r),
    (((hAx_Lp r).const_smul (2 : ℝ)).add (hp_mi (r + 1)).2).sub (hgx_Lp r)⟩

private lemma ae_tendsto_zero_eTilde {τ : ℕ → ℝ} {σ_g : ℝ} (hτ_pos : ∀ r, 0 < τ r)
    (hτ_le : ∀ r, τ r ≤ 1) (hτ_ns : ¬ Summable τ) (hτ_sq : Summable (fun r ↦ τ r ^ 2))
    {e0 : Ω → E} {ξ : ℕ → Ω → E} (he0_m : StronglyMeasurable[ℱ 0] e0) (he0_Lp : MemLp e0 2 μ)
    (hξ_m : ∀ r, StronglyMeasurable[ℱ (r + 1)] (ξ r)) (hξ_Lp : ∀ r, MemLp (ξ r) 2 μ)
    (hξ_c0 : ∀ r, μ[ξ r | ℱ r] =ᵐ[μ] 0)
    (hξ_var : ∀ r, μ[fun ω ↦ ‖ξ r ω‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g ^ 2) :
    let eTilde : ℕ → Ω → E := Nat.rec e0 fun r prev ω ↦ (1 - τ r) • prev ω + τ r • ξ r ω
    ∀ᵐ ω ∂μ, Tendsto (fun r ↦ ‖eTilde r ω‖) atTop (𝓝 0) := by
  intro eTilde
  have heT_mi : ∀ r, StronglyMeasurable[ℱ r] (eTilde r) ∧ MemLp (eTilde r) 2 μ := fun r ↦
    Nat.rec ⟨he0_m, he0_Lp⟩ (fun k ih ↦ ⟨((ih.1.const_smul (1 - τ k)).mono (ℱ.mono
      (Nat.le_succ k))).add ((hξ_m k).const_smul (τ k)), (ih.2.const_smul (1 - τ k)).add
      ((hξ_Lp k).const_smul (τ k))⟩) r
  have htrack := robbins_siegmund_ae_zero (ℱ := ℱ) (V := fun r ω ↦ ‖eTilde r ω‖ ^ 2)
    (c := fun r ↦ τ r ^ 2 * σ_g ^ 2) hτ_pos hτ_ns (fun _ ↦ by positivity)
    (hτ_sq.mul_right (σ_g ^ 2)) (fun _ _ ↦ sq_nonneg _)
    (fun r ↦ (heT_mi r).1.norm.pow 2) (fun r ↦ (heT_mi r).2.norm.integrable_sq) fun r ↦ by
      filter_upwards [condExp_norm_sq_add_le (ℱ.le r) (hτ_pos r).le ((heT_mi r).1.const_smul
        (1 - τ r)) ((heT_mi r).2.const_smul (1 - τ r)) (hξ_Lp r) (hξ_c0 r) (hξ_var r)] with ω hle
      simp only [Pi.smul_apply] at hle; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hle
      have h1 : (1 - τ r) ^ 2 ≤ 1 - τ r := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (hτ_le r)) (hτ_pos r).le]
      nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖eTilde r ω‖)]
  filter_upwards [htrack] with ω ⟨_, he_sq0⟩
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp he_sq0

private lemma ae_tendsto_zero_surrogate_error {τ γ : ℕ → ℝ} {σ_g M_δ : ℝ}
    (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1) (hτ_ns : ¬ Summable τ)
    (hτ_sq : Summable (fun r ↦ τ r ^ 2)) (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hγτ_zero : Tendsto (fun r ↦ γ r / τ r) atTop (𝓝 0))
    {e e_post ξ δ : ℕ → Ω → E} (he0_m : StronglyMeasurable[ℱ 0] (e 0))
    (he0_Lp : MemLp (e 0) 2 μ) (hξ_m : ∀ r, StronglyMeasurable[ℱ (r + 1)] (ξ r))
    (hξ_Lp : ∀ r, MemLp (ξ r) 2 μ) (hξ_c0 : ∀ r, μ[ξ r | ℱ r] =ᵐ[μ] 0)
    (hξ_var : ∀ r, μ[fun ω ↦ ‖ξ r ω‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g ^ 2)
    (hδ_n : ∀ r ω, ‖δ r ω‖ ≤ M_δ * γ r) (he_post_eq : ∀ r ω, e_post r ω = (1 - τ r) • e r ω +
    τ r • ξ r ω) (he_succ_eq : ∀ r ω, e (r + 1) ω = e_post r ω + δ r ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun r ↦ ‖e r ω‖) atTop (𝓝 0) ∧
      Tendsto (fun r ↦ ‖e_post r ω‖) atTop (𝓝 0) := by
  let eTilde : ℕ → Ω → E := Nat.rec (e 0) fun r prev ω ↦ (1 - τ r) • prev ω + τ r • ξ r ω
  let η : ℕ → Ω → E := Nat.rec (fun _ ↦ 0) fun r prev ω ↦ (1 - τ r) • prev ω + δ r ω
  have hsplit : ∀ r ω, e r ω = eTilde r ω + η r ω := fun r ω ↦ Nat.rec (by simp [eTilde, η])
    (fun k ih ↦ by rw [he_succ_eq k ω, he_post_eq k ω, ih]; simp only [eTilde, η, smul_add]; abel) r
  filter_upwards [ae_tendsto_zero_eTilde hτ_pos hτ_le hτ_ns hτ_sq he0_m he0_Lp hξ_m hξ_Lp hξ_c0
      hξ_var] with ω heT_0
  have hη_0 : Tendsto (fun r ↦ ‖η r ω‖) atTop (𝓝 0) :=
    ProbabilityTheory.tendsto_zero_of_contraction_perturbation (fun _ ↦ norm_nonneg _)
      (fun r ↦ (hτ_pos r).le) (fun _ ↦ le_rfl) hτ_ns (Eventually.of_forall hτ_le)
      (by simpa only [mul_zero] using hγτ_zero.const_mul M_δ) summable_zero
      (Eventually.of_forall fun r ↦ by
        have h1 : ‖(1 - τ r) • η r ω + δ r ω‖ ≤ (1 - τ r) * ‖η r ω‖ + M_δ * γ r :=
          (norm_add_le _ _).trans (add_le_add (by
            rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hτ_le r))]) (hδ_n r ω))
        have hdiv : τ r * (M_δ * (γ r / τ r)) = M_δ * γ r := by
          rw [mul_left_comm, mul_div_cancel₀ _ (hτ_pos r).ne']
        change ‖(1 - τ r) • η r ω + δ r ω‖ ≤ (1 - τ r) * ‖η r ω‖ + τ r * (M_δ * (γ r / τ r)) + 0
        linarith)
  have he_0 : Tendsto (fun r ↦ ‖e r ω‖) atTop (𝓝 0) :=
    squeeze_zero (g := fun r ↦ ‖eTilde r ω‖ + ‖η r ω‖) (fun _ ↦ norm_nonneg _)
      (fun r ↦ by rw [hsplit r ω]; exact norm_add_le _ _)
      (by simpa only [add_zero] using heT_0.add hη_0)
  exact ⟨he_0, squeeze_zero (g := fun r ↦ ‖e (r + 1) ω‖ + M_δ * γ r) (fun _ ↦ norm_nonneg _)
    (fun r ↦ by
      rw [show e_post r ω = e (r + 1) ω - δ r ω by rw [he_succ_eq r ω, add_sub_cancel_right]]
      linarith [norm_sub_le (e (r + 1) ω) (δ r ω), hδ_n r ω])
    (by simpa only [Function.comp_apply, mul_zero, add_zero] using
      (he_0.comp (tendsto_add_atTop_nat 1)).add (hγ_zero.const_mul M_δ))⟩

private lemma condExp_lyapunov_step_le {τ : ℕ → ℝ} {σ_g : ℝ} (hτ_pos : ∀ r, 0 < τ r)
    (hτ_le : ∀ r, τ r ≤ 1) (r : ℕ) {g_cur W_next step : Ω → ℝ} {e_cur e_post ξ : Ω → E}
    (hg_m : StronglyMeasurable[ℱ r] g_cur) (hg_i : Integrable g_cur μ)
    (he_m : StronglyMeasurable[ℱ r] e_cur) (he_Lp : MemLp e_cur 2 μ)
    (hW_next_i : Integrable W_next μ) (hstep_i : Integrable step μ) (hξ_Lp : MemLp ξ 2 μ)
    (hξ_c0 : μ[ξ | ℱ r] =ᵐ[μ] 0) (hξ_var : μ[fun ω ↦ ‖ξ ω‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g ^ 2)
    (he_post_eq : ∀ ω, e_post ω = (1 - τ r) • e_cur ω + τ r • ξ ω) (he_post_Lp : MemLp e_post 2 μ)
    (hpw : ∀ ω, W_next ω + step ω ≤ g_cur ω + (1 + 3 / 4 * τ r) * ‖e_post ω‖ ^ 2 +
      τ r * ‖e_cur ω‖ ^ 2) : μ[fun ω ↦ W_next ω + step ω | ℱ r] ≤ᵐ[μ]
        fun ω ↦ g_cur ω + ‖e_cur ω‖ ^ 2 + 2 * σ_g ^ 2 * τ r ^ 2 := by
  have h1 := condExp_mono (m := ℱ r) (hW_next_i.add hstep_i) ((hg_i.add
    (he_post_Lp.norm.integrable_sq.smul (1 + 3 / 4 * τ r))).add (he_Lp.norm.integrable_sq.smul
    (τ r))) (Eventually.of_forall hpw)
  have hce_post : μ[fun ω ↦ ‖e_post ω‖ ^ 2 | ℱ r] ≤ᵐ[μ]
      fun ω ↦ (1 - τ r) ^ 2 * ‖e_cur ω‖ ^ 2 + τ r ^ 2 * σ_g ^ 2 := by
    rw [show (fun ω ↦ ‖e_post ω‖ ^ 2) = fun ω ↦ ‖(1 - τ r) • e_cur ω + τ r • ξ ω‖ ^ 2 by
      ext ω; rw [he_post_eq ω]]
    filter_upwards [condExp_norm_sq_add_le (ℱ.le r) (hτ_pos r).le (he_m.const_smul (1 - τ r))
      (he_Lp.const_smul (1 - τ r)) hξ_Lp hξ_c0 hξ_var] with ω hle
    simp only [Pi.smul_apply] at hle; rwa [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hle
  have hce : μ[fun ω ↦ ‖e_cur ω‖ ^ 2 | ℱ r] =ᵐ[μ] fun ω ↦ ‖e_cur ω‖ ^ 2 :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le r)
      (he_m.norm.pow 2 : StronglyMeasurable[ℱ r] (fun ω ↦ ‖e_cur ω‖ ^ 2))
      he_Lp.norm.integrable_sq)
  filter_upwards [h1, condExp_add (hg_i.add (he_post_Lp.norm.integrable_sq.smul
      (1 + 3 / 4 * τ r))) (he_Lp.norm.integrable_sq.smul (τ r)) (ℱ r),
    condExp_add hg_i (he_post_Lp.norm.integrable_sq.smul (1 + 3 / 4 * τ r)) (ℱ r),
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le r) hg_m hg_i),
    condExp_smul (1 + 3 / 4 * τ r) (fun ω ↦ ‖e_post ω‖ ^ 2) (ℱ r),
    condExp_smul (τ r) (fun ω ↦ ‖e_cur ω‖ ^ 2) (ℱ r), hce, hce_post] with
      ω hm ha1 ha2 hcg hsm1 hsm2 hce' hpce
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hcg, hsm1, Pi.smul_apply, smul_eq_mul,
    hsm2, Pi.smul_apply, smul_eq_mul, hce'] at hm
  change μ[fun ω ↦ W_next ω + step ω | ℱ r] ω ≤ _ at hm
  have hτ1 : 0 ≤ (1 - τ r) * τ r := mul_nonneg (sub_nonneg.mpr (hτ_le r)) (hτ_pos r).le
  have hτ2 : 0 ≤ (1 - τ r) * τ r ^ 2 := mul_nonneg (sub_nonneg.mpr (hτ_le r)) (sq_nonneg _)
  have hc1 : (1 + 3 / 4 * τ r) * (1 - τ r) ^ 2 + τ r ≤ 1 := by
    have heq : (1 + 3 / 4 * τ r) * (1 - τ r) ^ 2 + τ r =
        1 - 1 / 4 * ((1 - τ r) * τ r + 3 * ((1 - τ r) * τ r ^ 2)) := by ring
    linarith
  have hc2 : (1 + 3 / 4 * τ r) * (τ r ^ 2 * σ_g ^ 2) ≤ 2 * σ_g ^ 2 * τ r ^ 2 :=
    (mul_le_mul_of_nonneg_right (by linarith [hτ_le r] : 1 + 3 / 4 * τ r ≤ 2)
      (by positivity : 0 ≤ τ r ^ 2 * σ_g ^ 2)).trans_eq (by ring)
  have hterm1 := mul_le_mul_of_nonneg_left hpce (by linarith [hτ_pos r] : 0 ≤ 1 + 3 / 4 * τ r)
  have hterm2 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖e_cur ω‖)
  have hexp : (1 + 3 / 4 * τ r) * ((1 - τ r) ^ 2 * ‖e_cur ω‖ ^ 2 + τ r ^ 2 * σ_g ^ 2) +
      τ r * ‖e_cur ω‖ ^ 2 = ((1 + 3 / 4 * τ r) * (1 - τ r) ^ 2 + τ r) * ‖e_cur ω‖ ^ 2 +
      (1 + 3 / 4 * τ r) * (τ r ^ 2 * σ_g ^ 2) := by ring
  linarith

private lemma pointwise_lyapunov_step_le {C : Set E} (hC_conv : Convex ℝ C) {f : E → ℝ}
    {A : E →L[ℝ] E} {L' ε₀ γ τ : ℝ} (hL' : 0 ≤ L') (hε₀ : 0 < ε₀) (hγ : 0 < γ) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hA_neg : ∀ u : E, ⟪A u, u⟫_ℝ ≤ -ε₀ * ‖u‖ ^ 2)
    (hf_diff : ∀ z ∈ C, DifferentiableAt ℝ f z)
    (hf_l' : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f y - gradient f z‖ ≤ L' * ‖y - z‖)
    {x_cur x_next xHat_cur p_next e_post_cur e_next δ_cur : E} (hx_cur : x_cur ∈ C)
    (hx_next : x_next ∈ C) (hdx : x_next - x_cur = γ • (xHat_cur - x_cur))
    (hvi_cur : ⟪(2 : ℝ) • A xHat_cur + p_next, x_cur - xHat_cur⟫_ℝ ≤ 0)
    (he_post : e_post_cur = (2 : ℝ) • A x_cur + p_next - gradient f x_cur)
    (he_next : e_next = e_post_cur + δ_cur)
    (hδ : ‖δ_cur‖ ≤ (2 * ‖A‖ + L') * γ * ‖xHat_cur - x_cur‖)
    (hcond1 : L' * γ + 3 * (2 * ‖A‖ + L') ^ 2 * (γ / τ) ≤ ε₀ / 2) (hcond2 : γ / (2 * ε₀) ≤ τ / 4) :
    (f x_cur - f x_next) + ‖e_next‖ ^ 2 + ε₀ * (γ * ‖xHat_cur - x_cur‖ ^ 2) ≤
      (1 + 3 / 4 * τ) * ‖e_post_cur‖ ^ 2 := by
  have hsm := (abs_le.mp (smooth_mvt_bound hC_conv hL' hf_diff hf_l' hx_cur hx_next)).1
  rw [hdx, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow] at hsm
  have hvi_r := hvi_cur
  rw [show x_cur - xHat_cur = -(xHat_cur - x_cur) by abel, inner_neg_right] at hvi_r
  have hlb : (2 * ε₀) * ‖xHat_cur - x_cur‖ ^ 2 - ‖e_post_cur‖ * ‖xHat_cur - x_cur‖ ≤
      ⟪gradient f x_cur, xHat_cur - x_cur⟫_ℝ := by
    rw [show gradient f x_cur = ((2 : ℝ) • A xHat_cur + p_next) -
        (2 : ℝ) • A (xHat_cur - x_cur) - e_post_cur by
      rw [he_post, map_sub, smul_sub]; abel, inner_sub_left, inner_sub_left, real_inner_smul_left]
    linarith [hA_neg (xHat_cur - x_cur), real_inner_le_norm e_post_cur (xHat_cur - x_cur)]
  have hy_cs : γ * ‖e_post_cur‖ * ‖xHat_cur - x_cur‖ ≤
      (ε₀ / 2) * (γ * ‖xHat_cur - x_cur‖ ^ 2) + (τ / 4) * ‖e_post_cur‖ ^ 2 := by
    have h1 : 2 * ε₀ * (γ * ‖e_post_cur‖ * ‖xHat_cur - x_cur‖) ≤
        2 * ε₀ * ((ε₀ / 2) * (γ * ‖xHat_cur - x_cur‖ ^ 2)) + γ * ‖e_post_cur‖ ^ 2 := by
      have hsq := sq_nonneg (ε₀ * ‖xHat_cur - x_cur‖ - ‖e_post_cur‖)
      nlinarith [hγ.le]
    have h2 : γ * ‖e_post_cur‖ ^ 2 ≤ 2 * ε₀ * ((τ / 4) * ‖e_post_cur‖ ^ 2) := by
      have h2' := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcond2 (sq_nonneg ‖e_post_cur‖)) (by positivity : 0 ≤ 2 * ε₀)
      have hdiv : 2 * ε₀ * ((γ / (2 * ε₀)) * ‖e_post_cur‖ ^ 2) = γ * ‖e_post_cur‖ ^ 2 := by
        field_simp [hε₀.ne']
      linarith
    exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 2 * ε₀)
  have hδ_sq : (3 / τ) * ‖δ_cur‖ ^ 2 ≤
      3 * (2 * ‖A‖ + L') ^ 2 * (γ / τ) * (γ * ‖xHat_cur - x_cur‖ ^ 2) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hδ 2)
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hτ.le)).trans_eq (by field_simp [hτ.ne'])
  have hcomb := mul_le_mul_of_nonneg_right hcond1 (mul_nonneg hγ.le (sq_nonneg ‖xHat_cur - x_cur‖))
  have hy := he_next ▸ norm_sq_add_young hτ hτ1 e_post_cur δ_cur
  nlinarith [mul_le_mul_of_nonneg_left hlb hγ.le]

private lemma lyapunov_W_step_meas_int {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C)
    (hC_closed : IsClosed C) {f : E → ℝ} {R M_f ε₀ : ℝ}
    (hf_diff : ∀ z ∈ C, DifferentiableAt ℝ f z)
    (hC_d : ∀ y ∈ C, ∀ z ∈ C, ‖y - z‖ ≤ 2 * R) (hf_abs : ∀ z ∈ C, |f z| ≤ M_f)
    {τ γ : ℕ → ℝ} {x xHat e : ℕ → Ω → E} (hx_mem : ∀ r ω, x r ω ∈ C)
    (hxHat_mem : ∀ r ω, xHat r ω ∈ C) (hx_m : ∀ r, StronglyMeasurable[ℱ r] (x r))
    (hxHat_m : ∀ r, StronglyMeasurable[ℱ (r + 1)] (xHat r))
    (he_m : ∀ r, StronglyMeasurable[ℱ r] (e r)) (he_Lp : ∀ r, MemLp (e r) 2 μ) (r : ℕ) :
    let hf : Ω → ℝ := fun ω ↦ M_f - f (x r ω)
    let st : Ω → ℝ := fun ω ↦ ε₀ * (γ r * ‖xHat r ω - x r ω‖ ^ 2) + τ r * ‖e r ω‖ ^ 2
    StronglyMeasurable[ℱ r] hf ∧ Integrable hf μ ∧
      StronglyMeasurable[ℱ (r + 1)] st ∧ Integrable st μ := by
  have hf_cont : Continuous (fun z ↦ f (convexProj hC_ne hC_conv hC_closed z)) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hf_diff _ (convexProj_mem hC_ne hC_conv hC_closed
      z)).continuousAt.comp (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
        simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using norm_convexProj_sub hC_ne hC_conv
          hC_closed u v).continuous.continuousAt
  have hf_m : StronglyMeasurable[ℱ r] (fun ω ↦ M_f - f (x r ω)) :=
    stronglyMeasurable_const.sub ((show (fun ω ↦ f (x r ω)) = (fun z ↦ f (convexProj hC_ne
      hC_conv hC_closed z)) ∘ (x r) by ext ω; exact congrArg f (convexProj_self hC_ne hC_conv
      hC_closed (hx_mem r ω)).symm) ▸ hf_cont.comp_stronglyMeasurable (hx_m r))
  have hf_i : Integrable (fun ω ↦ M_f - f (x r ω)) μ := Integrable.of_bound
    ((hf_m.mono (ℱ.le r)).aestronglyMeasurable) (2 * M_f) (Eventually.of_forall fun ω ↦ by
      have hfb := abs_le.mp (hf_abs _ (hx_mem r ω)); rw [Real.norm_eq_abs, abs_le]; constructor <;>
        linarith)
  have hstep_m : StronglyMeasurable[ℱ (r + 1)]
      (fun ω ↦ ε₀ * (γ r * ‖xHat r ω - x r ω‖ ^ 2) + τ r * ‖e r ω‖ ^ 2) :=
    ((((hxHat_m r).sub ((hx_m r).mono (ℱ.mono (Nat.le_succ r)))).norm.pow 2).const_mul
      (γ r)).const_mul ε₀ |>.add (((he_m r).norm.pow 2).mono (ℱ.mono (Nat.le_succ r)) |>.const_mul
      (τ r))
  have hstep_i : Integrable
      (fun ω ↦ ε₀ * (γ r * ‖xHat r ω - x r ω‖ ^ 2) + τ r * ‖e r ω‖ ^ 2) μ :=
    ((Integrable.of_bound (((((hxHat_m r).sub ((hx_m r).mono (ℱ.mono (Nat.le_succ r)))).norm.pow
      2).mono (ℱ.le (r + 1))).aestronglyMeasurable) ((2 * R) ^ 2) (Eventually.of_forall fun ω ↦ by
        simp only [Pi.pow_apply, Pi.sub_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC_d _ (hxHat_mem r ω) _ (hx_mem r ω))
          2)).const_mul (γ r)).const_mul ε₀ |>.add ((he_Lp r).norm.integrable_sq.const_mul (τ r))
  exact ⟨hf_m, hf_i, hstep_m, hstep_i⟩

private lemma ae_summable_gamma_step_sq {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C)
    (hC_closed : IsClosed C) {f : E → ℝ} {A : E →L[ℝ] E} {L' R M_f ε₀ σ_g : ℝ} (hL' : 0 ≤ L')
    (hε₀ : 0 < ε₀) (hA_neg : ∀ u : E, ⟪A u, u⟫_ℝ ≤ -ε₀ * ‖u‖ ^ 2)
    (hf_diff : ∀ z ∈ C, DifferentiableAt ℝ f z)
    (hf_l' : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f y - gradient f z‖ ≤ L' * ‖y - z‖)
    (hC_d : ∀ y ∈ C, ∀ z ∈ C, ‖y - z‖ ≤ 2 * R) (hf_abs : ∀ z ∈ C, |f z| ≤ M_f)
    {τ γ : ℕ → ℝ} (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1) (hτ_sq : Summable fun r ↦ τ r ^ 2)
    (hγ_pos : ∀ r, 0 < γ r) (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hγτ_zero : Tendsto (fun r ↦ γ r / τ r) atTop (𝓝 0)) {x xHat p e e_post ξ δ : ℕ → Ω → E}
    (hx_mem : ∀ r ω, x r ω ∈ C) (hxHat_mem : ∀ r ω, xHat r ω ∈ C)
    (hx_m : ∀ r, StronglyMeasurable[ℱ r] (x r)) (hxHat_m : ∀ r, StronglyMeasurable[ℱ (r + 1)]
    (xHat r)) (he_m : ∀ r, StronglyMeasurable[ℱ r] (e r)) (he_Lp : ∀ r, MemLp (e r) 2 μ)
    (hξ_Lp : ∀ r, MemLp (ξ r) 2 μ) (hξ_c0 : ∀ r, μ[ξ r | ℱ r] =ᵐ[μ] 0)
    (hξ_var : ∀ r, μ[fun ω ↦ ‖ξ r ω‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g ^ 2)
    (he_post_Lp : ∀ r, MemLp (e_post r) 2 μ) (hx_upd : ∀ r ω, x (r + 1) ω = convexUpdate (γ r)
    (x r ω) (xHat r ω))
    (hvi_cur : ∀ r ω, ⟪(2 : ℝ) • A (xHat r ω) + p (r + 1) ω, x r ω - xHat r ω⟫_ℝ ≤ 0)
    (he_post_def : ∀ r ω, e_post r ω = (2 : ℝ) • A (x r ω) + p (r + 1) ω -
    gradient f (x r ω)) (he_post_eq : ∀ r ω, e_post r ω = (1 - τ r) • e r ω + τ r • ξ r ω)
    (he_succ_eq : ∀ r ω, e (r + 1) ω = e_post r ω + δ r ω) (hδ_n : ∀ r ω, ‖δ r ω‖ ≤
    (2 * ‖A‖ + L') * γ r * ‖xHat r ω - x r ω‖) :
    ∀ᵐ ω ∂μ, Summable (fun r ↦ γ r * ‖xHat r ω - x r ω‖ ^ 2) := by
  have hlim : Tendsto (fun r ↦ L' * γ r + 3 * (2 * ‖A‖ + L') ^ 2 * (γ r / τ r)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hγ_zero.const_mul L').add (hγτ_zero.const_mul (3 * (2 * ‖A‖ + L') ^ 2))
  obtain ⟨N, hN⟩ := ((hlim.eventually (gt_mem_nhds (half_pos hε₀))).and
    (hγτ_zero.eventually (gt_mem_nhds (half_pos hε₀)))).exists_forall_of_atTop
  have hmi := lyapunov_W_step_meas_int hC_ne hC_conv hC_closed (ε₀ := ε₀) (τ := τ) (γ := γ)
    hf_diff hC_d hf_abs hx_mem hxHat_mem hx_m hxHat_m he_m he_Lp
  let W : ℕ → Ω → ℝ := fun r ω ↦ (M_f - f (x r ω)) + ‖e r ω‖ ^ 2
  let step : ℕ → Ω → ℝ := fun r ω ↦ ε₀ * (γ r * ‖xHat r ω - x r ω‖ ^ 2) + τ r * ‖e r ω‖ ^ 2
  have htail := tail_robbins_siegmund_ae_summable N (W := W) (step := step)
    (c := fun r ↦ 2 * σ_g ^ 2 * τ r ^ 2) (fun r ω ↦ add_nonneg (sub_nonneg.mpr
      (le_trans (le_abs_self _) (hf_abs _ (hx_mem r ω)))) (sq_nonneg _))
    (fun r ↦ (hmi r).1.add ((he_m r).norm.pow 2)) (fun r ↦ (hmi r).2.1.add
      (he_Lp r).norm.integrable_sq) (fun r ω ↦ add_nonneg (mul_nonneg hε₀.le (mul_nonneg
      (hγ_pos r).le (sq_nonneg _))) (mul_nonneg (hτ_pos r).le (sq_nonneg _)))
    (fun r ↦ (hmi r).2.2.1) (fun r ↦ (hmi r).2.2.2) (fun _ ↦ by positivity)
    (hτ_sq.mul_left (2 * σ_g ^ 2)) fun r hr ↦ by
      have hcond2 : γ r / (2 * ε₀) ≤ τ r / 4 := by
        have := (div_le_iff₀ (hτ_pos r)).mp (hN r hr).2.le
        rw [div_le_iff₀ (by positivity : 0 < 2 * ε₀)]; linarith
      refine condExp_lyapunov_step_le hτ_pos hτ_le r (hmi r).1 (hmi r).2.1 (he_m r) (he_Lp r)
        ((hmi (r + 1)).2.1.add (he_Lp (r + 1)).norm.integrable_sq) (hmi r).2.2.2 (hξ_Lp r)
        (hξ_c0 r) (hξ_var r) (he_post_eq r) (he_post_Lp r) fun ω ↦ by
          have hpt := pointwise_lyapunov_step_le hC_conv hL' hε₀ (hγ_pos r) (hτ_pos r) (hτ_le r)
            hA_neg hf_diff hf_l' (hx_mem r ω) (hx_mem (r + 1) ω)
            (by rw [hx_upd r ω, convexUpdate_def]; module) (hvi_cur r ω) (he_post_def r ω)
            (he_succ_eq r ω) (hδ_n r ω) (hN r hr).1.le hcond2
          dsimp only [W, step]; linarith
  filter_upwards [htail] with ω hstep_sum
  exact (Summable.of_nonneg_of_le (fun r ↦ mul_nonneg hε₀.le (mul_nonneg (hγ_pos r).le
    (sq_nonneg _))) (fun r ↦ le_add_of_nonneg_right (mul_nonneg (hτ_pos r).le (sq_nonneg _)))
    hstep_sum).mul_left ε₀⁻¹ |>.congr fun r ↦ by simp [inv_mul_cancel_left₀ hε₀.ne']
end StochHelpers

/-- Almost-sure surrogate gradient error convergence and summable squared step differences for
CSSCA with negative-definite curvature operator `A : E →L[ℝ] E` under `γ r / τ r → 0`,
requiring only the variational inequality at the current iterate `x r ω`. -/
theorem cssca_op_ae_error_and_summable_step_sq
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) (hC_closed : IsClosed C)
    (hC_bdd : Bornology.IsBounded C) {f : E → ℝ} {L : ℝ} {A : E →L[ℝ] E} {ε₀ σ_g : ℝ} {p₀ : E}
    (_hA_symm : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (hε₀ : 0 < ε₀)
    (hA_neg : ∀ u : E, ⟪A u, u⟫_ℝ ≤ -ε₀ * ‖u‖ ^ 2)
    (hf_diff : ∀ z ∈ C, DifferentiableAt ℝ f z)
    (hf_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    {τ γ : ℕ → ℝ} (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1) (hτ_ns : ¬ Summable τ)
    (hτ_sq : Summable (fun r ↦ τ r ^ 2)) (hγ_pos : ∀ r, 0 < γ r) (hγ_le : ∀ r, γ r ≤ 1)
    (hγ_zero : Tendsto γ atTop (𝓝 0)) (hγτ_zero : Tendsto (fun r ↦ γ r / τ r) atTop (𝓝 0))
    {x xHat g : ℕ → Ω → E} (hx0_mem : ∀ ω, x 0 ω ∈ C) (hxHat_mem : ∀ r ω, xHat r ω ∈ C)
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hxHat_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (xHat r))
    (hg_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g r)) (hg_memLp : ∀ r, MemLp (g r) 2 μ)
    (hg_unbiased : ∀ r, μ[g r | ℱ r] =ᵐ[μ] fun ω ↦ gradient f (x r ω))
    (hg_var : ∀ r, μ[fun ω ↦ ‖g r ω - gradient f (x r ω)‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g ^ 2)
    (hx_upd : ∀ r ω, x (r + 1) ω = convexUpdate (γ r) (x r ω) (xHat r ω))
    (hvi_cur : ∀ r ω,
      ⟪(2 : ℝ) • A (xHat r ω) + opQuadSurrogateCoeff A τ p₀ (x · ω) (g · ω) (r + 1),
        x r ω - xHat r ω⟫_ℝ ≤ 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun r ↦ ‖(2 : ℝ) • A (x r ω) +
        opQuadSurrogateCoeff A τ p₀ (x · ω) (g · ω) (r + 1) - gradient f (x r ω)‖) atTop (𝓝 0) ∧
      Summable (fun r ↦ γ r * ‖xHat r ω - x r ω‖ ^ 2) := by
  have hx_mem : ∀ r ω, x r ω ∈ C := fun r ω ↦ Nat.rec (hx0_mem ω) (fun k ih ↦ by
    rw [hx_upd k ω]; exact convexUpdate_mem_of_convex hC_conv (hγ_pos k).le (hγ_le k) ih
      (hxHat_mem k ω)) r
  obtain ⟨R, _, M_f, _, hC_n, hC_d, hf_abs, hf_l'⟩ :=
    bounded_convex_smooth_bounds hC_ne hC_conv hC_bdd hf_diff hf_lip
  have hL' : 0 ≤ max L 0 := le_max_right L 0
  have hinfo := iterates_meas_memLp hC_ne hC_conv hC_closed A hL' hC_n hC_d hf_l' τ γ p₀
    hx_mem hx0_meas hxHat_meas hg_meas hg_memLp hx_upd
  let p : ℕ → Ω → E := fun r ω ↦ opQuadSurrogateCoeff A τ p₀ (x · ω) (g · ω) r
  let e : ℕ → Ω → E := fun r ω ↦ (2 : ℝ) • A (x r ω) + p r ω - gradient f (x r ω)
  let ξ : ℕ → Ω → E := fun r ω ↦ g r ω - gradient f (x r ω)
  let e_post : ℕ → Ω → E := fun r ω ↦ (2 : ℝ) • A (x r ω) + p (r + 1) ω - gradient f (x r ω)
  let δ : ℕ → Ω → E := fun r ω ↦
    (2 : ℝ) • A (x (r + 1) ω - x r ω) - (gradient f (x (r + 1) ω) - gradient f (x r ω))
  have hξ_c0 : ∀ r, μ[ξ r | ℱ r] =ᵐ[μ] 0 := fun r ↦ by
    filter_upwards [condExp_sub ((hg_memLp r).integrable one_le_two)
        ((hinfo r).2.2.1.integrable one_le_two) (ℱ r), hg_unbiased r,
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le r) (hinfo r).2.1
        ((hinfo r).2.2.1.integrable one_le_two))] with ω h1 h2 h3
    change μ[g r - (fun ω ↦ gradient f (x r ω)) | ℱ r] ω =
      0; rw [h1, Pi.sub_apply, h2, h3, sub_self]
  have he_post_eq : ∀ r ω, e_post r ω = (1 - τ r) • e r ω + τ r • ξ r ω := fun r ω ↦ by
    dsimp [e_post, e, ξ, p]; rw [opQuadSurrogateCoeff_succ]; module
  have he_succ_eq : ∀ r ω, e (r + 1) ω = e_post r ω + δ r ω := fun r ω ↦ by
    dsimp [e, e_post, δ]; rw [map_sub, smul_sub]; abel
  have hδ_mul : ∀ r ω, ‖δ r ω‖ ≤ (2 * ‖A‖ + max L 0) * γ r * ‖xHat r ω - x r ω‖ := fun r ω ↦ by
    have hdx : x (r + 1) ω - x r ω = γ r • (xHat r ω - x r ω) := by
      rw [hx_upd r ω, convexUpdate_def]; module
    have h1 : ‖(2 : ℝ) • A (x (r + 1) ω - x r ω)‖ ≤ 2 * ‖A‖ * γ r * ‖xHat r ω - x r ω‖ := by
      rw [hdx, map_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2), Real.norm_of_nonneg (hγ_pos r).le]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (A.le_opNorm _) (hγ_pos r).le)
        (by norm_num)).trans_eq (by ring)
    have h2 : ‖gradient f (x (r + 1) ω) - gradient f (x r ω)‖ ≤
        max L 0 * γ r * ‖xHat r ω - x r ω‖ := by
      refine (hf_l' _ (hx_mem (r + 1) ω) _ (hx_mem r ω)).trans ?_
      rw [hdx, norm_smul, Real.norm_of_nonneg (hγ_pos r).le]; nlinarith [hL']
    exact (norm_sub_le _ _).trans (by linarith)
  have hae_err := ae_tendsto_zero_surrogate_error (M_δ := (2 * ‖A‖ + max L 0) * (2 * R))
    hτ_pos hτ_le hτ_ns hτ_sq hγ_zero hγτ_zero (hinfo 0).2.2.2.1 (hinfo 0).2.2.2.2.1
    (fun r ↦ (hg_meas r).sub (((hinfo r).2.1).mono (ℱ.mono (Nat.le_succ r))))
    (fun r ↦ (hg_memLp r).sub (hinfo r).2.2.1) hξ_c0 hg_var (fun r ω ↦ (hδ_mul r ω).trans (by
      have h1 : ‖xHat r ω - x r ω‖ ≤ 2 * R := hC_d _ (hxHat_mem r ω) _ (hx_mem r ω)
      have h2 : 0 ≤ (2 * ‖A‖ + max L 0) * γ r := mul_nonneg (by positivity) (hγ_pos r).le
      nlinarith)) he_post_eq he_succ_eq
  have hae_sum := ae_summable_gamma_step_sq (p := p) hC_ne hC_conv hC_closed hL' hε₀ hA_neg hf_diff
    hf_l' hC_d hf_abs hτ_pos hτ_le hτ_sq hγ_pos hγ_zero hγτ_zero hx_mem hxHat_mem
    (fun r ↦ (hinfo r).1) hxHat_meas (fun r ↦ (hinfo r).2.2.2.1)
    (fun r ↦ (hinfo r).2.2.2.2.1) (fun r ↦ (hg_memLp r).sub (hinfo r).2.2.1) hξ_c0 hg_var
    (fun r ↦ (hinfo r).2.2.2.2.2) hx_upd hvi_cur (fun _ _ ↦ rfl) he_post_eq he_succ_eq hδ_mul
  filter_upwards [hae_err, hae_sum] with ω ⟨_, he_post_0⟩ hsum_γd2
  exact ⟨he_post_0, hsum_γd2⟩

/-- Almost-sure CSSCA convergence for convex-constrained smooth maximization with negative-definite
self-adjoint curvature operator `A : E →L[ℝ] E` (Section IV-C, line 349 of `arXiv:2308.06720v1`)
under the two-timescale condition `γ r / τ r → 0` (Section III-A, line 220). -/
theorem cssca_convexConstrained_op_ae_stationarity
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) (hC_closed : IsClosed C)
    (hC_bdd : Bornology.IsBounded C) {f : E → ℝ} {L : ℝ} {A : E →L[ℝ] E} {ε₀ σ_g : ℝ} {p₀ : E}
    (hA_symm : ∀ u v : E, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (hε₀ : 0 < ε₀)
    (hA_neg : ∀ u : E, ⟪A u, u⟫_ℝ ≤ -ε₀ * ‖u‖ ^ 2)
    (hf_diff : ∀ z ∈ C, DifferentiableAt ℝ f z)
    (hf_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    {τ γ : ℕ → ℝ} (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1) (hτ_ns : ¬ Summable τ)
    (hτ_sq : Summable (fun r ↦ τ r ^ 2)) (hγ_pos : ∀ r, 0 < γ r) (hγ_le : ∀ r, γ r ≤ 1)
    (hγ_ns : ¬ Summable γ) (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hγτ_zero : Tendsto (fun r ↦ γ r / τ r) atTop (𝓝 0))
    {x xHat : ℕ → Ω → E} {g : ℕ → Ω → E}
    (hx0_mem : ∀ ω, x 0 ω ∈ C) (hxHat_mem : ∀ r ω, xHat r ω ∈ C)
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hxHat_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (xHat r))
    (hg_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g r)) (hg_memLp : ∀ r, MemLp (g r) 2 μ)
    (hg_unbiased : ∀ r, μ[g r | ℱ r] =ᵐ[μ] fun ω ↦ gradient f (x r ω))
    (hg_var : ∀ r, μ[fun ω ↦ ‖g r ω - gradient f (x r ω)‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g ^ 2)
    (hx_upd : ∀ r ω, x (r + 1) ω = convexUpdate (γ r) (x r ω) (xHat r ω))
    (hxHat_max : ∀ r ω, ∀ y ∈ C,
      opQuadSurrogateEval A τ p₀ 0 (x · ω) (fun _ ↦ 0) (g · ω) (r + 1) y ≤
        opQuadSurrogateEval A τ p₀ 0 (x · ω) (fun _ ↦ 0) (g · ω) (r + 1) (xHat r ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun r ↦ ‖xHat r ω - x r ω‖) atTop (𝓝 0) ∧
      (∀ xStar : E, MapClusterPt xStar atTop (x · ω) → IsVariationalStationaryOn C f xStar) := by
  have hx_mem : ∀ r ω, x r ω ∈ C := fun r ω ↦ Nat.rec (hx0_mem ω) (fun k ih ↦ by
    rw [hx_upd k ω]; exact convexUpdate_mem_of_convex hC_conv (hγ_pos k).le (hγ_le k) ih
      (hxHat_mem k ω)) r
  obtain ⟨R, hR, _, _, _, hC_d, _, hf_l'⟩ :=
    bounded_convex_smooth_bounds hC_ne hC_conv hC_bdd hf_diff hf_lip
  have hL' : 0 ≤ max L 0 := le_max_right L 0
  have hvi : ∀ r ω, ∀ y ∈ C,
      ⟪(2 : ℝ) • A (xHat r ω) + opQuadSurrogateCoeff A τ p₀ (x · ω) (g · ω) (r + 1),
        y - xHat r ω⟫_ℝ ≤ 0 :=
    fun r ω ↦ inner_opQuadSurrogate_vi_of_isMaxOn hA_symm hC_conv τ p₀ 0 (x · ω) (fun _ ↦ 0)
      (g · ω) (r + 1) (hxHat_mem r ω) (hxHat_max r ω)
  have hae := cssca_op_ae_error_and_summable_step_sq hC_ne hC_conv hC_closed hC_bdd hA_symm hε₀
    hA_neg hf_diff hf_lip hτ_pos hτ_le hτ_ns hτ_sq hγ_pos hγ_le hγ_zero hγτ_zero hx0_mem hxHat_mem
    hx0_meas hxHat_meas hg_meas hg_memLp hg_unbiased hg_var hx_upd
    fun r ω ↦ hvi r ω (x r ω) (hx_mem r ω)
  filter_upwards [hae] with ω ⟨he_post_0, hsum_γd2⟩
  have hd_0 := tendsto_residual_zero_of_summable (p := fun r ↦ opQuadSurrogateCoeff A τ p₀ (x · ω)
      (g · ω) r) hC_ne hC_conv hC_closed hL' hR hε₀ hA_neg hf_l' hC_d hγ_pos hγ_ns hγ_zero
    (hx_mem · ω) (hxHat_mem · ω) (hx_upd · ω) (hvi · ω) (fun _ ↦ rfl) he_post_0 hsum_γd2
  exact ⟨hd_0, fun xStar hcl ↦ cluster_point_variational_stationary (p := fun r ↦
    opQuadSurrogateCoeff A τ p₀ (x · ω) (g · ω) r) hC_ne hC_conv hC_closed hL' hf_l' (hx_mem · ω)
    (hvi · ω) (fun _ ↦ rfl) he_post_0 hd_0 hcl⟩

/-- Almost-sure CSSCA convergence for convex-constrained smooth maximization (Section IV-C,
line 349 of `arXiv:2308.06720v1`) under `γ r / τ r → 0` (Section III-A, line 220):
`‖xHat r ω - x r ω‖ → 0` a.s. and every cluster point of `(x r ω)` is variational-inequality
stationary on `C`. -/
theorem cssca_convexConstrained_ae_stationarity
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) (hC_closed : IsClosed C)
    (hC_bdd : Bornology.IsBounded C) {f : E → ℝ} {L ε σ_g : ℝ} {p₀ : E} (hε : ε < 0)
    (hf_diff : ∀ z ∈ C, DifferentiableAt ℝ f z)
    (hf_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    {τ γ : ℕ → ℝ} (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1) (hτ_ns : ¬ Summable τ)
    (hτ_sq : Summable (fun r ↦ τ r ^ 2)) (hγ_pos : ∀ r, 0 < γ r) (hγ_le : ∀ r, γ r ≤ 1)
    (hγ_ns : ¬ Summable γ) (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hγτ_zero : Tendsto (fun r ↦ γ r / τ r) atTop (𝓝 0)) {x xHat : ℕ → Ω → E} {g : ℕ → Ω → E}
    (hx0_mem : ∀ ω, x 0 ω ∈ C) (hxHat_mem : ∀ r ω, xHat r ω ∈ C)
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hxHat_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (xHat r))
    (hg_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g r)) (hg_memLp : ∀ r, MemLp (g r) 2 μ)
    (hg_unbiased : ∀ r, μ[g r | ℱ r] =ᵐ[μ] fun ω ↦ gradient f (x r ω))
    (hg_var : ∀ r, μ[fun ω ↦ ‖g r ω - gradient f (x r ω)‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g ^ 2)
    (hx_upd : ∀ r ω, x (r + 1) ω = convexUpdate (γ r) (x r ω) (xHat r ω))
    (hxHat_max : ∀ r ω, ∀ y ∈ C,
      Optimization.quadSurrogateEval ε τ p₀ 0 (x · ω) (fun _ ↦ 0) (g · ω) (r + 1) y ≤
        Optimization.quadSurrogateEval ε τ p₀ 0 (x · ω) (fun _ ↦ 0) (g · ω) (r + 1) (xHat r ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun r ↦ ‖xHat r ω - x r ω‖) atTop (𝓝 0) ∧
      (∀ xStar : E, MapClusterPt xStar atTop (x · ω) → IsVariationalStationaryOn C f xStar) :=
  cssca_convexConstrained_op_ae_stationarity hC_ne hC_conv hC_closed hC_bdd
    (A := ε • ContinuousLinearMap.id ℝ E) (ε₀ := -ε)
    (fun u v ↦ by simp [real_inner_smul_left, real_inner_smul_right]) (neg_pos.mpr hε)
    (fun u ↦ by simp [real_inner_smul_left])
    hf_diff hf_lip hτ_pos hτ_le hτ_ns hτ_sq hγ_pos hγ_le hγ_ns hγ_zero hγτ_zero
    hx0_mem hxHat_mem hx0_meas hxHat_meas hg_meas hg_memLp hg_unbiased hg_var hx_upd
    fun r ω y hy ↦ by simpa only [opQuadSurrogateEval_smul_id] using hxHat_max r ω y hy

end
end Papers.arxiv_2308_06720
