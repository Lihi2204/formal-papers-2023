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
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Problem (23) Compact Convex Geometry and CSSCA Convergence Instantiation

Section IV-C (line 349) of `arXiv:2308.06720v2` cites Liu–Lau–Kananian [14, Thm. 1] without proof
for Problems (11) and (23). Building on `cssca_convexConstrained_op_ae_stationarity` in
`Papers.arxiv_2308_06720.ConvergenceCore` and achievable-rate smoothness in
`Papers.arxiv_2308_06720.ChannelSmoothness`, this module establishes Problem (23)'s compact
convex product Hilbert-space geometry (`Problem23Space`, `problem23FeasibleSet`,
`isCompact_problem23FeasibleSet`), defines the bounded linear block-curvature operator
`problem23CurvatureOp` with three independent negative curvature parameters `τ_t, τ_r, τ_Q < 0`
matching Section III-A eq. (12a)–(12c) (line 167), instantiates almost-sure cluster-point
existence and variational-inequality stationarity directly on Problem (23)
(`cssca_problem23_ae_stationarity`) under the exact two-timescale condition `γ^t / ρ^t → 0`
of Section III-A (line 220), specializes directly to the MIMO average achievable rate objective
`avgAchievableRate` for both general finite measures (`cssca_problem23_rate_ae_stationarity`) and
finite channel spaces (`cssca_problem23_rate_ae_stationarity_of_finite`), and verifies the
eq. (12d)–(12e) separation surrogate linearization link (`sepSurrogate_eq_linearized_minorant`).
The unconditional genuinely stochastic (`Ω = Bool`, positive noise `σ_g = 1/2 > 0`, nonlinear
smooth objective `L = 1`) `m = n = Fin 2` non-vacuity witness lives in
`Papers.arxiv_2308_06720.ConvergenceWitness`.
-/

public section
namespace Papers.arxiv_2308_06720
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal Matrix.Norms.Frobenius ComplexOrder
noncomputable section

/-! ### Problem (23) Joint Product Hilbert-Space Geometry and Instantiation -/

/-- Joint finite-dimensional real Hilbert space for Problem (23) decision variables `(t, r, Q)`. -/
abbrev Problem23Space (m n : Type*) :=
  WithLp 2 (WithLp 2 (PiLp 2 (fun _ : n ↦ EuclideanSpace ℝ (Fin 2)) ×
    PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 2))) × PiLp 2 (fun _ : n × n ↦ ℂ))

/-- Definitional equality between `Problem23Space m n` and `JointDesignSpace m n`. -/
lemma problem23Space_eq_jointDesignSpace (m n : Type*) :
    Problem23Space m n = JointDesignSpace m n := rfl

/-- Canonical identification of `PiLp 2 (fun _ : n × n ↦ ℂ)` with `Matrix n n ℂ`. -/
def matrixOfCoord {n : Type*} (q : PiLp 2 (fun _ : n × n ↦ ℂ)) : Matrix n n ℂ := fun i j ↦ q (i, j)

@[simp] lemma matrixOfCoord_apply {n : Type*} (q : PiLp 2 (fun _ : n × n ↦ ℂ)) (i j : n) :
    matrixOfCoord q i j = q (i, j) := by unfold matrixOfCoord; rfl

/-- Identification between `matrixOfCoord` and `coordToMatrix`. -/
lemma matrixOfCoord_eq_coordToMatrix {n : Type*} (q : PiLp 2 (fun _ : n × n ↦ ℂ)) :
    matrixOfCoord q = coordToMatrix q := by
  ext i j
  simp

/-- `matrixOfCoord` preserves the Frobenius norm. -/
theorem norm_matrixOfCoord {n : Type*} [Fintype n] (q : PiLp 2 (fun _ : n × n ↦ ℂ)) :
    ‖matrixOfCoord q‖ = ‖q‖ := by
  have : ‖matrixOfCoord q‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [frobenius_norm_sq, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]; rfl
  nlinarith [norm_nonneg (matrixOfCoord q), norm_nonneg q]

private lemma problem23Space_inner_eq {m n : Type*} [Fintype m] [Fintype n]
    (u v : Problem23Space m n) :
    ⟪u, v⟫_ℝ = ⟪u.ofLp.1.ofLp.1, v.ofLp.1.ofLp.1⟫_ℝ +
      ⟪u.ofLp.1.ofLp.2, v.ofLp.1.ofLp.2⟫_ℝ + ⟪u.ofLp.2, v.ofLp.2⟫_ℝ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]

private lemma problem23Space_norm_sq_eq {m n : Type*} [Fintype m] [Fintype n]
    (u : Problem23Space m n) :
    ‖u‖ ^ 2 = ‖u.ofLp.1.ofLp.1‖ ^ 2 + ‖u.ofLp.1.ofLp.2‖ ^ 2 + ‖u.ofLp.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, problem23Space_inner_eq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Bounded linear block-curvature operator on `Problem23Space m n` acting as
`(τ_t • t, τ_r • r, τ_Q • Q)` for independent block curvature parameters `(τ_t, τ_r, τ_Q)`
(Section III-A, eq. (12a)–(12c), line 167). -/
def problem23CurvatureOp {m n : Type*} [Fintype m] [Fintype n] (τ_t τ_r τ_Q : ℝ) :
    Problem23Space m n →L[ℝ] Problem23Space m n :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        WithLp.toLp 2 (WithLp.toLp 2 (τ_t • u.ofLp.1.ofLp.1, τ_r • u.ofLp.1.ofLp.2),
          τ_Q • u.ofLp.2)
      map_add' := fun u v ↦ WithLp.ofLp_injective 2 (Prod.ext
        (WithLp.ofLp_injective 2 (Prod.ext
          (by rw [WithLp.ofLp_add, Prod.fst_add, WithLp.ofLp_add, Prod.fst_add, smul_add]; rfl)
          (by rw [WithLp.ofLp_add, Prod.fst_add, WithLp.ofLp_add, Prod.snd_add, smul_add]; rfl)))
        (by rw [WithLp.ofLp_add, Prod.snd_add, smul_add]; rfl))
      map_smul' := fun c u ↦ WithLp.ofLp_injective 2 (Prod.ext
        (WithLp.ofLp_injective 2 (Prod.ext
          (by rw [RingHom.id_apply, WithLp.ofLp_smul, Prod.smul_fst, WithLp.ofLp_smul,
            Prod.smul_fst, smul_comm]; rfl)
          (by rw [RingHom.id_apply, WithLp.ofLp_smul, Prod.smul_fst, WithLp.ofLp_smul,
            Prod.smul_snd, smul_comm]; rfl)))
        (by rw [RingHom.id_apply, WithLp.ofLp_smul, Prod.smul_snd, smul_comm]; rfl)) }
    (max |τ_t| (max |τ_r| |τ_Q|))
    (fun u ↦ by
      set C := max |τ_t| (max |τ_r| |τ_Q|)
      have hC_nn : 0 ≤ C := le_max_of_le_left (abs_nonneg τ_t)
      have hCt : |τ_t| ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
      have hCr : |τ_r| ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
        ((le_max_left _ _).trans (le_max_right _ _)) 2
      have hCQ : |τ_Q| ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
        ((le_max_right _ _).trans (le_max_right _ _)) 2
      have hsq : ‖WithLp.toLp 2 (WithLp.toLp 2 (τ_t • u.ofLp.1.ofLp.1, τ_r • u.ofLp.1.ofLp.2),
          τ_Q • u.ofLp.2)‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
        rw [problem23Space_norm_sq_eq, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, mul_pow,
          problem23Space_norm_sq_eq]
        nlinarith [mul_le_mul_of_nonneg_right hCt (sq_nonneg ‖u.ofLp.1.ofLp.1‖),
          mul_le_mul_of_nonneg_right hCr (sq_nonneg ‖u.ofLp.1.ofLp.2‖),
          mul_le_mul_of_nonneg_right hCQ (sq_nonneg ‖u.ofLp.2‖)]
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC_nn (norm_nonneg u)) hsq)

lemma problem23CurvatureOp_apply {m n : Type*} [Fintype m] [Fintype n]
    (τ_t τ_r τ_Q : ℝ) (u : Problem23Space m n) :
    problem23CurvatureOp τ_t τ_r τ_Q u =
      WithLp.toLp 2 (WithLp.toLp 2 (τ_t • u.ofLp.1.ofLp.1, τ_r • u.ofLp.1.ofLp.2),
        τ_Q • u.ofLp.2) := by
  unfold problem23CurvatureOp
  rfl

lemma problem23CurvatureOp_apply_tx {m n : Type*} [Fintype m] [Fintype n]
    (τ_t τ_r τ_Q : ℝ) (u : Problem23Space m n) :
    (problem23CurvatureOp τ_t τ_r τ_Q u).ofLp.1.ofLp.1 = τ_t • u.ofLp.1.ofLp.1 := by
  rw [problem23CurvatureOp_apply]

lemma problem23CurvatureOp_apply_rx {m n : Type*} [Fintype m] [Fintype n]
    (τ_t τ_r τ_Q : ℝ) (u : Problem23Space m n) :
    (problem23CurvatureOp τ_t τ_r τ_Q u).ofLp.1.ofLp.2 = τ_r • u.ofLp.1.ofLp.2 := by
  rw [problem23CurvatureOp_apply]

lemma problem23CurvatureOp_apply_cov {m n : Type*} [Fintype m] [Fintype n]
    (τ_t τ_r τ_Q : ℝ) (u : Problem23Space m n) :
    (problem23CurvatureOp τ_t τ_r τ_Q u).ofLp.2 = τ_Q • u.ofLp.2 := by
  rw [problem23CurvatureOp_apply]

private lemma problem23CurvatureOp_inner_eq {m n : Type*} [Fintype m] [Fintype n]
    (τ_t τ_r τ_Q : ℝ) (u v : Problem23Space m n) :
    ⟪problem23CurvatureOp τ_t τ_r τ_Q u, v⟫_ℝ =
      τ_t * ⟪u.ofLp.1.ofLp.1, v.ofLp.1.ofLp.1⟫_ℝ +
      τ_r * ⟪u.ofLp.1.ofLp.2, v.ofLp.1.ofLp.2⟫_ℝ +
      τ_Q * ⟪u.ofLp.2, v.ofLp.2⟫_ℝ := by
  rw [problem23Space_inner_eq, problem23CurvatureOp_apply_tx, problem23CurvatureOp_apply_rx,
    problem23CurvatureOp_apply_cov, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left]

/-- `problem23CurvatureOp τ_t τ_r τ_Q` is self-adjoint on `Problem23Space m n`. -/
theorem problem23CurvatureOp_symm {m n : Type*} [Fintype m] [Fintype n] (τ_t τ_r τ_Q : ℝ) :
    ∀ u v : Problem23Space m n,
      ⟪problem23CurvatureOp τ_t τ_r τ_Q u, v⟫_ℝ =
        ⟪u, problem23CurvatureOp τ_t τ_r τ_Q v⟫_ℝ := by
  intro u v
  rw [problem23CurvatureOp_inner_eq, real_inner_comm (problem23CurvatureOp τ_t τ_r τ_Q v) u,
    problem23CurvatureOp_inner_eq, real_inner_comm u.ofLp.1.ofLp.1,
    real_inner_comm u.ofLp.1.ofLp.2, real_inner_comm u.ofLp.2]

/-- If `τ_t, τ_r, τ_Q < 0`, then `problem23CurvatureOp τ_t τ_r τ_Q` is uniformly negative definite
with coercivity constant `ε₀ = min (-τ_t) (min (-τ_r) (-τ_Q)) > 0`. -/
theorem problem23CurvatureOp_neg {m n : Type*} [Fintype m] [Fintype n]
    {τ_t τ_r τ_Q : ℝ} (hτt : τ_t < 0) (hτr : τ_r < 0) (hτQ : τ_Q < 0) :
    let ε₀ := min (-τ_t) (min (-τ_r) (-τ_Q))
    0 < ε₀ ∧ ∀ u : Problem23Space m n,
      ⟪problem23CurvatureOp τ_t τ_r τ_Q u, u⟫_ℝ ≤ -ε₀ * ‖u‖ ^ 2 := by
  intro ε₀
  refine ⟨lt_min (neg_pos.mpr hτt) (lt_min (neg_pos.mpr hτr) (neg_pos.mpr hτQ)), fun u ↦ ?_⟩
  have ht : τ_t ≤ -ε₀ := by linarith [min_le_left (-τ_t) (min (-τ_r) (-τ_Q))]
  have hr : τ_r ≤ -ε₀ := by
    linarith [min_le_right (-τ_t) (min (-τ_r) (-τ_Q)), min_le_left (-τ_r) (-τ_Q)]
  have hQ : τ_Q ≤ -ε₀ := by
    linarith [min_le_right (-τ_t) (min (-τ_r) (-τ_Q)), min_le_right (-τ_r) (-τ_Q)]
  rw [problem23CurvatureOp_inner_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, problem23Space_norm_sq_eq]
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖u.ofLp.1.ofLp.1‖),
    mul_le_mul_of_nonneg_right hr (sq_nonneg ‖u.ofLp.1.ofLp.2‖),
    mul_le_mul_of_nonneg_right hQ (sq_nonneg ‖u.ofLp.2‖)]

/-- Block quadratic form identity for `problem23CurvatureOp`, matching eq. (12a)–(12c). -/
theorem opQuadSurrogateEval_problem23CurvatureOp_apply {m n : Type*} [Fintype m] [Fintype n]
    (τ_t τ_r τ_Q : ℝ) (y : Problem23Space m n) :
    ⟪problem23CurvatureOp τ_t τ_r τ_Q y, y⟫_ℝ =
      τ_t * ‖y.ofLp.1.ofLp.1‖ ^ 2 + τ_r * ‖y.ofLp.1.ofLp.2‖ ^ 2 +
        τ_Q * ‖matrixOfCoord y.ofLp.2‖ ^ 2 := by
  rw [problem23CurvatureOp_inner_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, norm_matrixOfCoord]

section Problem23
variable {m n : Type*} [Fintype n] (xl_t xu_t yl_t yu_t : n → ℝ)
  (xl_r xu_r yl_r yu_r : m → ℝ) (P : ℝ)
/-- Joint feasible set of Problem (23) in `Problem23Space m n`. -/
def problem23FeasibleSet : Set (Problem23Space m n) :=
  {x | (∀ i, x.ofLp.1.ofLp.1 i ∈ planarMovementRegion (xl_t i) (xu_t i) (yl_t i) (yu_t i)) ∧
       (∀ j, x.ofLp.1.ofLp.2 j ∈ planarMovementRegion (xl_r j) (xu_r j) (yl_r j) (yu_r j)) ∧
       matrixOfCoord x.ofLp.2 ∈ psdTraceBall P}
lemma mem_problem23FeasibleSet_iff (x : Problem23Space m n) :
    x ∈ problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P ↔
      (∀ i, x.ofLp.1.ofLp.1 i ∈ planarMovementRegion (xl_t i) (xu_t i) (yl_t i) (yu_t i)) ∧
      (∀ j, x.ofLp.1.ofLp.2 j ∈ planarMovementRegion (xl_r j) (xu_r j) (yl_r j) (yu_r j)) ∧
      matrixOfCoord x.ofLp.2 ∈ psdTraceBall P := Iff.rfl
/-- Problem (23) feasible set is nonempty whenever every box is nonempty and `0 ≤ P`. -/
theorem nonempty_problem23FeasibleSet {xl_t xu_t yl_t yu_t : n → ℝ} {xl_r xu_r yl_r yu_r : m → ℝ}
    {P : ℝ} (hxt : ∀ i, xl_t i ≤ xu_t i) (hyt : ∀ i, yl_t i ≤ yu_t i)
    (hxr : ∀ j, xl_r j ≤ xu_r j) (hyr : ∀ j, yl_r j ≤ yu_r j) (hP : 0 ≤ P) :
    (problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P).Nonempty :=
  ⟨WithLp.toLp 2 (WithLp.toLp 2
      (WithLp.toLp 2 (fun i ↦ projectPlanarRegion (xl_t i) (xu_t i) (yl_t i) (yu_t i) 0),
       WithLp.toLp 2 (fun j ↦ projectPlanarRegion (xl_r j) (xu_r j) (yl_r j) (yu_r j) 0)), 0),
    fun i ↦ projectPlanarRegion_mem_planarMovementRegion (hxt i) (hyt i) 0,
    fun j ↦ projectPlanarRegion_mem_planarMovementRegion (hxr j) (hyr j) 0, by
      rw [mem_psdTraceBall_iff, show matrixOfCoord (0 : PiLp 2 (fun _ : n × n ↦ ℂ)) = 0 by
        ext i j; simp]; exact ⟨Matrix.PosSemidef.zero, by simpa using hP⟩⟩
/-- Problem (23) feasible set is convex over `ℝ`. -/
theorem convex_problem23FeasibleSet :
    Convex ℝ (problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P) :=
  fun x hx y hy a b ha hb hab ↦
    ⟨fun i ↦ convex_planarMovementRegion _ _ _ _ (hx.1 i) (hy.1 i) ha hb hab,
     fun j ↦ convex_planarMovementRegion _ _ _ _ (hx.2.1 j) (hy.2.1 j) ha hb hab, by
      rw [show matrixOfCoord (a • x + b • y).ofLp.2 =
          a • matrixOfCoord x.ofLp.2 + b • matrixOfCoord y.ofLp.2 by ext i j; simp]
      exact convex_psdTraceBall P hx.2.2 hy.2.2 ha hb hab⟩
/-- Problem (23) feasible set is closed in `Problem23Space m n`. -/
theorem isClosed_problem23FeasibleSet :
    IsClosed (problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P) := by
  have he1 := (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (PiLp 2 (fun _ : n ↦
    EuclideanSpace ℝ (Fin 2)) × PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 2))))
    (PiLp 2 (fun _ : n × n ↦ ℂ))).continuous
  have he2 := (WithLp.prodContinuousLinearEquiv 2 ℝ (PiLp 2 (fun _ : n ↦ EuclideanSpace ℝ (Fin 2)))
    (PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 2)))).continuous.comp (continuous_fst.comp he1)
  have hEq : problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P =
      (⋂ i, {x | x.ofLp.1.ofLp.1 i ∈ planarMovementRegion (xl_t i) (xu_t i) (yl_t i) (yu_t i)}) ∩
      (⋂ j, {x | x.ofLp.1.ofLp.2 j ∈ planarMovementRegion (xl_r j) (xu_r j) (yl_r j) (yu_r j)}) ∩
      {x | matrixOfCoord x.ofLp.2 ∈ psdTraceBall P} := by
    ext x; simp only [problem23FeasibleSet, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, and_assoc]
  rw [hEq]; exact ((isClosed_iInter fun i ↦ (isClosed_planarMovementRegion _ _ _ _).preimage
      ((PiLp.continuous_apply 2 _ i).comp (continuous_fst.comp he2))).inter
    (isClosed_iInter fun j ↦ (isClosed_planarMovementRegion _ _ _ _).preimage
      ((PiLp.continuous_apply 2 _ j).comp (continuous_snd.comp he2)))).inter
    ((isClosed_psdTraceBall P).preimage (continuous_pi fun i ↦ continuous_pi fun j ↦
      (PiLp.continuous_apply 2 (fun _ : n × n ↦ ℂ) (i, j)).comp (continuous_snd.comp he1)))
/-- Problem (23) feasible set is bounded in `Problem23Space m n`. -/
theorem isBounded_problem23FeasibleSet [Finite m] :
    Bornology.IsBounded (problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P) := by
  have : Fintype m := Fintype.ofFinite m
  classical
  choose Rt hRt using fun i ↦ (Metric.isBounded_iff_subset_closedBall 0).mp
    (isBounded_planarMovementRegion (xl_t i) (xu_t i) (yl_t i) (yu_t i))
  choose Rr hRr using fun j ↦ (Metric.isBounded_iff_subset_closedBall 0).mp
    (isBounded_planarMovementRegion (xl_r j) (xu_r j) (yl_r j) (yu_r j))
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt ((∑ i : n, Rt i ^ 2) + (∑ j : m, Rr j ^ 2) + (max P 0) ^ 2), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x)]
  refine Real.sqrt_le_sqrt ?_
  have ⟨hQ_psd, hQ_tr⟩ := (mem_psdTraceBall_iff P _).mp hx.2.2
  rw [show ‖x‖ ^ 2 = (∑ i : n, ‖x.ofLp.1.ofLp.1 i‖ ^ 2) + (∑ j : m, ‖x.ofLp.1.ofLp.2 j‖ ^ 2) +
      ‖matrixOfCoord x.ofLp.2‖ ^ 2 by
    rw [norm_matrixOfCoord, problem23Space_norm_sq_eq, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]]
  exact add_le_add (add_le_add
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hRt i (hx.1 i)) 2)
    (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hRr j (hx.2.1 j)) 2))
    (pow_le_pow_left₀ (norm_nonneg _)
      ((frobenius_norm_le_trace_re_of_posSemidef hQ_psd).trans (hQ_tr.trans (le_max_left P 0))) 2)
/-- Problem (23) feasible set is compact in `Problem23Space m n`. -/
theorem isCompact_problem23FeasibleSet [Finite m] :
    IsCompact (problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P) := by
  have : Fintype m := Fintype.ofFinite m
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_problem23FeasibleSet ..)
    (isBounded_problem23FeasibleSet ..)
end Problem23

/-- Almost-sure CSSCA convergence instantiated directly on Problem (23) (,
Section IV-C, line 349) with independent negative block curvatures `(τ_t, τ_r, τ_Q)` (Section III-A
eq. (12a)–(12c), line 167) and two-timescale condition `γ r / τ r → 0` (line 220), including
guaranteed cluster-point existence via compactness. -/
theorem cssca_problem23_ae_stationarity
    {Ω m n : Type*} [Fintype m] [Fintype n] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {xl_t xu_t yl_t yu_t : n → ℝ} {xl_r xu_r yl_r yu_r : m → ℝ} {P : ℝ}
    (hxt : ∀ i, xl_t i ≤ xu_t i) (hyt : ∀ i, yl_t i ≤ yu_t i)
    (hxr : ∀ j, xl_r j ≤ xu_r j) (hyr : ∀ j, yl_r j ≤ yu_r j) (hP : 0 ≤ P)
    {f : Problem23Space m n → ℝ} {L τ_t τ_r τ_Q σ_g : ℝ} {p₀ : Problem23Space m n}
    (hτt : τ_t < 0) (hτr : τ_r < 0) (hτQ : τ_Q < 0)
    (hf_diff : ∀ z ∈ problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P,
      DifferentiableAt ℝ f z)
    (hf_lip : ∀ y ∈ problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P,
      ∀ z ∈ problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P,
      ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    {τ γ : ℕ → ℝ} (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1) (hτ_ns : ¬ Summable τ)
    (hτ_sq : Summable (fun r ↦ τ r ^ 2)) (hγ_pos : ∀ r, 0 < γ r) (hγ_le : ∀ r, γ r ≤ 1)
    (hγ_ns : ¬ Summable γ) (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hγτ_zero : Tendsto (fun r ↦ γ r / τ r) atTop (𝓝 0))
    {x xHat : ℕ → Ω → Problem23Space m n} {g : ℕ → Ω → Problem23Space m n}
    (hx0_mem : ∀ ω, x 0 ω ∈ problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P)
    (hxHat_mem : ∀ r ω, xHat r ω ∈ problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P)
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hxHat_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (xHat r))
    (hg_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g r)) (hg_memLp : ∀ r, MemLp (g r) 2 μ)
    (hg_unbiased : ∀ r, μ[g r | ℱ r] =ᵐ[μ] fun ω ↦ gradient f (x r ω))
    (hg_var : ∀ r, μ[fun ω ↦ ‖g r ω - gradient f (x r ω)‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g ^ 2)
    (hx_upd : ∀ r ω, x (r + 1) ω = convexUpdate (γ r) (x r ω) (xHat r ω))
    (hxHat_max : ∀ r ω, ∀ y ∈ problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P,
      opQuadSurrogateEval (problem23CurvatureOp τ_t τ_r τ_Q) τ p₀ 0 (x · ω) (fun _ ↦ 0) (g · ω)
          (r + 1) y ≤
        opQuadSurrogateEval (problem23CurvatureOp τ_t τ_r τ_Q) τ p₀ 0 (x · ω) (fun _ ↦ 0) (g · ω)
          (r + 1) (xHat r ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun r ↦ ‖xHat r ω - x r ω‖) atTop (𝓝 0) ∧
      (∃ xStar : Problem23Space m n, MapClusterPt xStar atTop (x · ω)) ∧
      (∀ xStar : Problem23Space m n, MapClusterPt xStar atTop (x · ω) →
        IsVariationalStationaryOn
          (problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P) f xStar) := by
  have hC_comp := isCompact_problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P
  obtain ⟨hε₀, hA_neg⟩ := problem23CurvatureOp_neg (m := m) (n := n) hτt hτr hτQ
  filter_upwards [cssca_convexConstrained_op_ae_stationarity
    (nonempty_problem23FeasibleSet hxt hyt hxr hyr hP) (convex_problem23FeasibleSet ..)
    hC_comp.isClosed hC_comp.isBounded (problem23CurvatureOp_symm τ_t τ_r τ_Q) hε₀ hA_neg
    hf_diff hf_lip hτ_pos hτ_le hτ_ns hτ_sq hγ_pos hγ_le hγ_ns hγ_zero hγτ_zero
    hx0_mem hxHat_mem hx0_meas hxHat_meas hg_meas hg_memLp hg_unbiased hg_var
    hx_upd hxHat_max] with ω ⟨hres, hstat⟩
  obtain ⟨xStar, _, hcp⟩ := hC_comp.exists_clusterPt (f := map (x · ω) atTop)
    (le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall fun k ↦
      Nat.rec (hx0_mem ω) (fun j ih ↦ show x (j + 1) ω ∈ _ by
        rw [hx_upd j ω]
        exact convexUpdate_mem_of_convex (convex_problem23FeasibleSet ..)
          (hγ_pos j).le (hγ_le j) ih (hxHat_mem j ω)) k)))
  exact ⟨hres, ⟨xStar, hcp⟩, hstat⟩

/-- Almost-sure CSSCA variational-inequality stationarity instantiated directly on the Problem (23)
MIMO average achievable rate objective `avgAchievableRate μG σ H` for an arbitrary finite measure
`(ΩG, μG)` (Section III-A lines 167 & 220; Section IV-C line 349). -/
theorem cssca_problem23_rate_ae_stationarity
    {Ω ΩG m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    [MeasurableSpace ΩG] {μG : Measure ΩG} {σ : ℝ}
    {H : (n → EuclideanSpace ℝ (Fin 2)) → (m → EuclideanSpace ℝ (Fin 2)) → ΩG → Matrix m n ℂ}
    {xl_t xu_t yl_t yu_t : n → ℝ} {xl_r xu_r yl_r yu_r : m → ℝ} {P : ℝ}
    (hxt : ∀ i, xl_t i ≤ xu_t i) (hyt : ∀ i, yl_t i ≤ yu_t i)
    (hxr : ∀ j, xl_r j ≤ xu_r j) (hyr : ∀ j, yl_r j ≤ yu_r j) (hP : 0 ≤ P)
    {U : Set (Problem23Space m n)} (hU : IsOpen U)
    (hCU : problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P ⊆ U)
    (h_cd : ∀ ωG : ΩG, ContDiffOn ℝ 2
      (fun z : Problem23Space m n ↦
        achievableRate σ (H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 ωG) (matrixOfCoord z.ofLp.2)) U)
    (h_meas : ∀ z ∈ U, AEStronglyMeasurable
      (fun ωG : ΩG ↦
        achievableRate σ (H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 ωG) (matrixOfCoord z.ofLp.2)) μG)
    (h_int : ∀ z ∈ problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P,
      Integrable (fun ωG : ΩG ↦
        achievableRate σ (H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 ωG) (matrixOfCoord z.ofLp.2)) μG)
    {L₀ L₁ : ΩG → ℝ} (hL₀_int : Integrable L₀ μG) (hL₁_int : Integrable L₁ μG)
    (hL₀_bound : ∀ᵐ ωG ∂μG, ∀ z ∈ U,
      ‖fderiv ℝ (fun w : Problem23Space m n ↦
        achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (matrixOfCoord w.ofLp.2)) z‖ ≤
        L₀ ωG)
    (hL₁_bound : ∀ᵐ ωG ∂μG,
      ∀ y ∈ problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P,
      ∀ z ∈ problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P,
      ‖gradient (fun w : Problem23Space m n ↦
          achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (matrixOfCoord w.ofLp.2)) y -
        gradient (fun w : Problem23Space m n ↦
          achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (matrixOfCoord w.ofLp.2)) z‖ ≤
        L₁ ωG * ‖y - z‖)
    {τ_t τ_r τ_Q σ_g : ℝ} {p₀ : Problem23Space m n}
    (hτt : τ_t < 0) (hτr : τ_r < 0) (hτQ : τ_Q < 0)
    {τ γ : ℕ → ℝ} (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1) (hτ_ns : ¬ Summable τ)
    (hτ_sq : Summable (fun r ↦ τ r ^ 2)) (hγ_pos : ∀ r, 0 < γ r) (hγ_le : ∀ r, γ r ≤ 1)
    (hγ_ns : ¬ Summable γ) (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hγτ_zero : Tendsto (fun r ↦ γ r / τ r) atTop (𝓝 0))
    {x xHat : ℕ → Ω → Problem23Space m n} {g : ℕ → Ω → Problem23Space m n}
    (hx0_mem : ∀ ω, x 0 ω ∈ problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P)
    (hxHat_mem : ∀ r ω,
      xHat r ω ∈ problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P)
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hxHat_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (xHat r))
    (hg_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g r)) (hg_memLp : ∀ r, MemLp (g r) 2 μ)
    (hg_unbiased : ∀ r, μ[g r | ℱ r] =ᵐ[μ] fun ω ↦
      gradient (fun w : Problem23Space m n ↦
        avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (matrixOfCoord w.ofLp.2))
        (x r ω))
    (hg_var : ∀ r, μ[fun ω ↦ ‖g r ω - gradient (fun w : Problem23Space m n ↦
        avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (matrixOfCoord w.ofLp.2))
        (x r ω)‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g ^ 2)
    (hx_upd : ∀ r ω, x (r + 1) ω = convexUpdate (γ r) (x r ω) (xHat r ω))
    (hxHat_max : ∀ r ω, ∀ y ∈ problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P,
      opQuadSurrogateEval (problem23CurvatureOp τ_t τ_r τ_Q) τ p₀ 0 (x · ω) (fun _ ↦ 0) (g · ω)
          (r + 1) y ≤
        opQuadSurrogateEval (problem23CurvatureOp τ_t τ_r τ_Q) τ p₀ 0 (x · ω) (fun _ ↦ 0) (g · ω)
          (r + 1) (xHat r ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun r ↦ ‖xHat r ω - x r ω‖) atTop (𝓝 0) ∧
      (∃ xStar : Problem23Space m n, MapClusterPt xStar atTop (x · ω)) ∧
      (∀ xStar : Problem23Space m n, MapClusterPt xStar atTop (x · ω) →
        IsVariationalStationaryOn
          (problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P)
          (fun w : Problem23Space m n ↦
            avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (matrixOfCoord w.ofLp.2))
          xStar) := by
  let C := problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P
  have hrate_eq : ∀ ωG : ΩG,
      (fun w : Problem23Space m n ↦
        achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (matrixOfCoord w.ofLp.2)) =
      fun w : JointDesignSpace m n ↦
        achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2) :=
    fun ωG ↦ funext fun w ↦ by rw [matrixOfCoord_eq_coordToMatrix]
  have havg_eq :
      (fun w : Problem23Space m n ↦
        avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (matrixOfCoord w.ofLp.2)) =
      fun w : JointDesignSpace m n ↦
        avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2) :=
    funext fun w ↦ by rw [matrixOfCoord_eq_coordToMatrix]
  have h_cd' : ∀ ωG : ΩG, ContDiffOn ℝ 2
      (fun z : JointDesignSpace m n ↦
        achievableRate σ (H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 ωG) (coordToMatrix z.ofLp.2)) U :=
    fun ωG ↦ by rw [← hrate_eq ωG]; exact h_cd ωG
  have h_meas' : ∀ z ∈ U, AEStronglyMeasurable
      (fun ωG : ΩG ↦
        achievableRate σ (H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 ωG) (coordToMatrix z.ofLp.2)) μG :=
    fun z hz ↦ by
      have hm := h_meas z hz
      simp only [matrixOfCoord_eq_coordToMatrix] at hm
      exact hm
  have h_int' : ∀ z ∈ C, Integrable
      (fun ωG : ΩG ↦
        achievableRate σ (H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 ωG) (coordToMatrix z.ofLp.2)) μG :=
    fun z hz ↦ by
      have hi := h_int z hz
      simp only [matrixOfCoord_eq_coordToMatrix] at hi
      exact hi
  have hL₀' : ∀ᵐ ωG ∂μG, ∀ z ∈ U,
      ‖fderiv ℝ (fun w : JointDesignSpace m n ↦
        achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) z‖ ≤
        L₀ ωG := by
    filter_upwards [hL₀_bound] with ωG hωG z hz
    rw [← hrate_eq ωG]
    exact hωG z hz
  have hL₁' : ∀ᵐ ωG ∂μG, ∀ y ∈ C, ∀ z ∈ C,
      ‖gradient (fun w : JointDesignSpace m n ↦
          achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) y -
        gradient (fun w : JointDesignSpace m n ↦
          achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) z‖ ≤
        L₁ ωG * ‖y - z‖ := by
    filter_upwards [hL₁_bound] with ωG hωG y hy z hz
    rw [← hrate_eq ωG]
    exact hωG y hy z hz
  obtain ⟨hf_diff, L, _, hf_lip⟩ := avgAchievableRate_diff_and_lipOn_of_dominated
    (H := H) (C := C) (U := U) (L₀ := L₀) (L₁ := L₁)
    σ hU hCU h_cd' h_meas' h_int' hL₀_int hL₁_int hL₀' hL₁'
  rw [← havg_eq] at hf_diff hf_lip
  exact cssca_problem23_ae_stationarity hxt hyt hxr hyr hP hτt hτr hτQ hf_diff hf_lip
    hτ_pos hτ_le hτ_ns hτ_sq hγ_pos hγ_le hγ_ns hγ_zero hγτ_zero
    hx0_mem hxHat_mem hx0_meas hxHat_meas hg_meas hg_memLp hg_unbiased hg_var
    hx_upd hxHat_max

/-- Finite-space convenience instantiation of `cssca_problem23_ae_stationarity` on the
MIMO average achievable rate objective `avgAchievableRate μG σ H` assuming `C²` channel
realizations `H · · ωG` (Section III-A lines 167 & 220; Section IV-C line 349). -/
theorem cssca_problem23_rate_ae_stationarity_of_finite
    {Ω ΩG m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    [Finite ΩG] [MeasurableSpace ΩG] [MeasurableSingletonClass ΩG]
    {μG : Measure ΩG} [IsFiniteMeasure μG] {σ : ℝ}
    {H : (n → EuclideanSpace ℝ (Fin 2)) → (m → EuclideanSpace ℝ (Fin 2)) → ΩG → Matrix m n ℂ}
    (hH : ∀ ωG : ΩG, ContDiff ℝ 2
      (fun p : (n → EuclideanSpace ℝ (Fin 2)) × (m → EuclideanSpace ℝ (Fin 2)) ↦ H p.1 p.2 ωG))
    {xl_t xu_t yl_t yu_t : n → ℝ} {xl_r xu_r yl_r yu_r : m → ℝ} {P : ℝ}
    (hxt : ∀ i, xl_t i ≤ xu_t i) (hyt : ∀ i, yl_t i ≤ yu_t i)
    (hxr : ∀ j, xl_r j ≤ xu_r j) (hyr : ∀ j, yl_r j ≤ yu_r j) (hP : 0 ≤ P)
    {τ_t τ_r τ_Q σ_g : ℝ} {p₀ : Problem23Space m n}
    (hτt : τ_t < 0) (hτr : τ_r < 0) (hτQ : τ_Q < 0)
    {τ γ : ℕ → ℝ} (hτ_pos : ∀ r, 0 < τ r) (hτ_le : ∀ r, τ r ≤ 1) (hτ_ns : ¬ Summable τ)
    (hτ_sq : Summable (fun r ↦ τ r ^ 2)) (hγ_pos : ∀ r, 0 < γ r) (hγ_le : ∀ r, γ r ≤ 1)
    (hγ_ns : ¬ Summable γ) (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hγτ_zero : Tendsto (fun r ↦ γ r / τ r) atTop (𝓝 0))
    {x xHat : ℕ → Ω → Problem23Space m n} {g : ℕ → Ω → Problem23Space m n}
    (hx0_mem : ∀ ω, x 0 ω ∈ problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P)
    (hxHat_mem : ∀ r ω,
      xHat r ω ∈ problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P)
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hxHat_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (xHat r))
    (hg_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g r)) (hg_memLp : ∀ r, MemLp (g r) 2 μ)
    (hg_unbiased : ∀ r, μ[g r | ℱ r] =ᵐ[μ] fun ω ↦
      gradient (fun w : Problem23Space m n ↦
        avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (matrixOfCoord w.ofLp.2))
        (x r ω))
    (hg_var : ∀ r, μ[fun ω ↦ ‖g r ω - gradient (fun w : Problem23Space m n ↦
        avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (matrixOfCoord w.ofLp.2))
        (x r ω)‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g ^ 2)
    (hx_upd : ∀ r ω, x (r + 1) ω = convexUpdate (γ r) (x r ω) (xHat r ω))
    (hxHat_max : ∀ r ω, ∀ y ∈ problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P,
      opQuadSurrogateEval (problem23CurvatureOp τ_t τ_r τ_Q) τ p₀ 0 (x · ω) (fun _ ↦ 0) (g · ω)
          (r + 1) y ≤
        opQuadSurrogateEval (problem23CurvatureOp τ_t τ_r τ_Q) τ p₀ 0 (x · ω) (fun _ ↦ 0) (g · ω)
          (r + 1) (xHat r ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun r ↦ ‖xHat r ω - x r ω‖) atTop (𝓝 0) ∧
      (∃ xStar : Problem23Space m n, MapClusterPt xStar atTop (x · ω)) ∧
      (∀ xStar : Problem23Space m n, MapClusterPt xStar atTop (x · ω) →
        IsVariationalStationaryOn
          (problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P)
          (fun w : Problem23Space m n ↦
            avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (matrixOfCoord w.ofLp.2))
          xStar) := by
  let C := problem23FeasibleSet xl_t xu_t yl_t yu_t xl_r xu_r yl_r yu_r P
  have havg_eq :
      (fun w : Problem23Space m n ↦
        avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (matrixOfCoord w.ofLp.2)) =
      fun w : JointDesignSpace m n ↦
        avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2) :=
    funext fun w ↦ by rw [matrixOfCoord_eq_coordToMatrix]
  obtain ⟨hf_diff, L, _, hf_lip⟩ := avgAchievableRate_diff_and_lipOn
    (H := H) (C := C) μG σ hH
    (convex_problem23FeasibleSet ..) (isCompact_problem23FeasibleSet ..)
    (fun _ hx ↦ by
      rw [← matrixOfCoord_eq_coordToMatrix]
      exact ((mem_psdTraceBall_iff P _).mp hx.2.2).1)
  rw [← havg_eq] at hf_diff hf_lip
  exact cssca_problem23_ae_stationarity hxt hyt hxr hyr hP hτt hτr hτQ hf_diff hf_lip
    hτ_pos hτ_le hτ_ns hτ_sq hγ_pos hγ_le hγ_ns hγ_zero hγτ_zero
    hx0_mem hxHat_mem hx0_meas hxHat_meas hg_meas hg_memLp hg_unbiased hg_var
    hx_upd hxHat_max

/-- Exact linearization identity for eqs. (12d)–(12e): for `f_sep(p₁, p₂) = ‖p₁ - p₂‖^2 - D^2`,
the proximal first-order quadratic minorant at `(p₁_t, p₂_t)` with gradient
`(2(p₁_t - p₂_t), -2(p₁_t - p₂_t))` and curvature `τ` equals `sepSurrogate τ p₁_t p₂_t p₁ p₂`
minus `D^2`. -/
theorem sepSurrogate_eq_linearized_minorant (τ D : ℝ) (p₁_t p₂_t p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    (‖p₁_t - p₂_t‖ ^ 2 - D ^ 2) +
        (⟪(2 : ℝ) • (p₁_t - p₂_t), p₁ - p₁_t⟫_ℝ + ⟪-(2 : ℝ) • (p₁_t - p₂_t), p₂ - p₂_t⟫_ℝ) +
        τ * (‖p₁ - p₁_t‖ ^ 2 + ‖p₂ - p₂_t‖ ^ 2) =
      sepSurrogate τ p₁_t p₂_t p₁ p₂ - D ^ 2 := by
  have : ⟪p₁_t - p₂_t, p₁ - p₁_t⟫_ℝ - ⟪p₁_t - p₂_t, p₂ - p₂_t⟫_ℝ =
      ⟪p₁_t - p₂_t, p₁ - p₂⟫_ℝ - ‖p₁_t - p₂_t‖ ^ 2 := by
    rw [← inner_sub_right, show (p₁ - p₁_t) - (p₂ - p₂_t) = (p₁ - p₂) - (p₁_t - p₂_t) by abel,
      inner_sub_right, real_inner_self_eq_norm_sq]
  rw [sepSurrogate_def, real_inner_smul_left, neg_smul, inner_neg_left, real_inner_smul_left]
  linarith

end
end Papers.arxiv_2308_06720
