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

public import Papers.arxiv_2308_06720.Problem11Core

/-!
# Almost-Sure CSSCA KKT Convergence for Problem (11)

This module instantiates Section IV-C (line 349) almost-sure CSSCA KKT convergence for all limit
points of the non-convex Problem (11) of `arXiv:2308.06720v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), matching the Section III-A
step-size rule `γ^t / ρ^t → 0` (line 220), independent block curvatures
`τ_{\hat s_t}, τ_{\hat s_r}, τ_{\hat s_Q} < 0` (eqs. (12a)–(12c)), and exact block-wise
separation minorants `ḡ_{(i,j)}^t`, `h̄_{(i,j)}^t` (eqs. (12d)–(12e)).

## Main declarations

* `problem11BaseSet`, `SepIndex`, `problem11SepConstraint`, `problem11CurvatureOp`,
  `problem11SepOp`, `problem11SepConstraint_quadOpMinorant_eq_sepSurrogate_inl`,
  `problem11SepConstraint_quadOpMinorant_eq_sepSurrogate_inr`: Problem (11) geometry, eqs.
  (12a)–(12c) block curvature, and exact eqs. (12d)–(12e) block separation minorants.
* `cssca_problem11_rate_ae_stationarity`, `cssca_problem11_rate_ae_stationarity_of_finite`:
  almost-sure CSSCA KKT convergence for Problem (11) with `avgAchievableRate`.
-/

public section
namespace Papers.arxiv_2308_06720
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal Matrix.Norms.Frobenius ComplexOrder
noncomputable section

section Problem11
variable {m n : Type*}

/-- Convex compact base set for Problem (11) in `JointDesignSpace m n`. -/
def problem11BaseSet [Fintype n] (Ct Cr : Set (EuclideanSpace ℝ (Fin 2))) (P : ℝ) :
    Set (JointDesignSpace m n) :=
  {z | (∀ i, z.ofLp.1.ofLp.1 i ∈ Ct) ∧ (∀ j, z.ofLp.1.ofLp.2 j ∈ Cr) ∧
    coordToMatrix z.ofLp.2 ∈ psdTraceBall P}

lemma mem_problem11BaseSet_iff [Fintype n] (Ct Cr : Set (EuclideanSpace ℝ (Fin 2))) (P : ℝ)
    (z : JointDesignSpace m n) : z ∈ problem11BaseSet Ct Cr P ↔ (∀ i, z.ofLp.1.ofLp.1 i ∈ Ct) ∧
      (∀ j, z.ofLp.1.ofLp.2 j ∈ Cr) ∧ coordToMatrix z.ofLp.2 ∈ psdTraceBall P := Iff.rfl

/-- Convexity of `problem11BaseSet` when `Ct` and `Cr` are convex. -/
theorem convex_problem11BaseSet [Fintype n] {Ct Cr : Set (EuclideanSpace ℝ (Fin 2))} (P : ℝ)
    (hCt : Convex ℝ Ct) (hCr : Convex ℝ Cr) :
    Convex ℝ (problem11BaseSet (m := m) (n := n) Ct Cr P) := fun x hx y hy a b ha hb hab ↦
  ⟨fun i ↦ hCt (hx.1 i) (hy.1 i) ha hb hab, fun j ↦ hCr (hx.2.1 j) (hy.2.1 j) ha hb hab, by
    rw [show coordToMatrix (a • x + b • y).ofLp.2 = a • coordToMatrix x.ofLp.2 +
      b • coordToMatrix y.ofLp.2 by ext i j; simp]
    exact convex_psdTraceBall P hx.2.2 hy.2.2 ha hb hab⟩

private lemma sum_sq_le_card_mul {κ : Type*} [Fintype κ]
    {C : Set (EuclideanSpace ℝ (Fin 2))} {R : ℝ} (hCR : C ⊆ Metric.closedBall 0 R)
    (u : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 2))) (hu : ∀ i, u i ∈ C) :
    ∑ i : κ, ‖u i‖ ^ 2 ≤ Fintype.card κ * (max R 0) ^ 2 := by
  calc ∑ i : κ, ‖u i‖ ^ 2 ≤ ∑ _ : κ, (max R 0) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have hi : ‖u i‖ ≤ R := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using hCR (hu i)
        exact pow_le_pow_left₀ (norm_nonneg _) (hi.trans (le_max_left _ _)) 2
    _ = Fintype.card κ * (max R 0) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Compactness of `problem11BaseSet` when `Ct` and `Cr` are compact. -/
theorem isCompact_problem11BaseSet [Finite m] [Fintype n]
    {Ct Cr : Set (EuclideanSpace ℝ (Fin 2))} (P : ℝ) (hCt : IsCompact Ct) (hCr : IsCompact Cr) :
    IsCompact (problem11BaseSet (m := m) (n := n) Ct Cr P) := by
  have := Fintype.ofFinite m; classical
  have hc1 : Continuous (fun z : JointDesignSpace m n ↦ z.ofLp) := WithLp.prod_continuous_ofLp ..
  have hc2 := (WithLp.prod_continuous_ofLp ..).comp (continuous_fst.comp hc1)
  have hcont_Q : Continuous (fun z : JointDesignSpace m n ↦ coordToMatrix z.ofLp.2) := by
    rw [show (fun z : JointDesignSpace m n ↦ coordToMatrix z.ofLp.2) = fun z i j ↦ z.ofLp.2 (i, j)
      by ext z i j; rw [coordToMatrix_apply]]
    exact continuous_pi fun i ↦ continuous_pi fun j ↦
      (PiLp.continuous_apply 2 (fun _ : n × n ↦ ℂ) (i, j)).comp (continuous_snd.comp hc1)
  have hcl : IsClosed (problem11BaseSet (m := m) (n := n) Ct Cr P) := by
    rw [show problem11BaseSet (m := m) (n := n) Ct Cr P = (⋂ i, {z | z.ofLp.1.ofLp.1 i ∈ Ct}) ∩
        (⋂ j, {z | z.ofLp.1.ofLp.2 j ∈ Cr}) ∩ (fun z ↦ coordToMatrix z.ofLp.2) ⁻¹' psdTraceBall P
        by ext z; simp only [mem_problem11BaseSet_iff, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_preimage, Set.mem_ofPred_eq, and_assoc]]
    exact ((isClosed_iInter fun i ↦ hCt.isClosed.preimage ((PiLp.continuous_apply 2 _ i).comp
      (continuous_fst.comp hc2))).inter (isClosed_iInter fun j ↦ hCr.isClosed.preimage
      ((PiLp.continuous_apply 2 _ j).comp (continuous_snd.comp hc2)))).inter
      ((isClosed_psdTraceBall P).preimage hcont_Q)
  obtain ⟨Rt, hRt⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hCt.isBounded
  obtain ⟨Rr, hRr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hCr.isBounded
  refine Metric.isCompact_of_isClosed_isBounded hcl ((Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨Real.sqrt (Fintype.card n * (max Rt 0) ^ 2 + Fintype.card m * (max Rr 0) ^ 2 +
      (max P 0) ^ 2), fun z hz ↦ ?_⟩)
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg z)]
  have ⟨hQ_psd, hQ_tr⟩ := (mem_psdTraceBall_iff P _).mp hz.2.2
  have hnorm_sq : ‖z‖ ^ 2 = (∑ i : n, ‖z.ofLp.1.ofLp.1 i‖ ^ 2) +
      (∑ j : m, ‖z.ofLp.1.ofLp.2 j‖ ^ 2) + ‖coordToMatrix z.ofLp.2‖ ^ 2 := by
    rw [norm_coordToMatrix, ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply,
      WithLp.prod_inner_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hQ_sq : ‖coordToMatrix z.ofLp.2‖ ^ 2 ≤ (max P 0) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    ((frobenius_norm_le_trace_re_of_posSemidef hQ_psd).trans (hQ_tr.trans (le_max_left P 0))) 2
  rw [hnorm_sq]; exact Real.sqrt_le_sqrt (by
    linarith [sum_sq_le_card_mul hRt z.ofLp.1.ofLp.1 hz.1,
      sum_sq_le_card_mul hRr z.ofLp.1.ofLp.2 hz.2.1, hQ_sq])

/-- Index type for distinct ordered pairs of transmit (`inl`) and receive (`inr`) antennas. -/
abbrev SepIndex (m n : Type*) := {p : n × n // p.1 ≠ p.2} ⊕ {p : m × m // p.1 ≠ p.2}

/-- Pairwise squared-distance separation constraint `‖p_i - p_j‖^2 - D^2 ≥ 0` on
`JointDesignSpace m n` for Problem (11) (, eqs. (11b)–(11c)). -/
def problem11SepConstraint (D : ℝ) (idx : SepIndex m n) (z : JointDesignSpace m n) : ℝ :=
  match idx with
  | Sum.inl ⟨(i, j), _⟩ => ‖z.ofLp.1.ofLp.1 i - z.ofLp.1.ofLp.1 j‖ ^ 2 - D ^ 2
  | Sum.inr ⟨(i, j), _⟩ => ‖z.ofLp.1.ofLp.2 i - z.ofLp.1.ofLp.2 j‖ ^ 2 - D ^ 2

@[simp] lemma problem11SepConstraint_inl (D : ℝ) (i j : n) (hij : i ≠ j)
    (z : JointDesignSpace m n) : problem11SepConstraint D (Sum.inl ⟨(i, j), hij⟩) z =
      ‖z.ofLp.1.ofLp.1 i - z.ofLp.1.ofLp.1 j‖ ^ 2 - D ^ 2 := by
  unfold problem11SepConstraint; rfl

@[simp] lemma problem11SepConstraint_inr (D : ℝ) (i j : m) (hij : i ≠ j)
    (z : JointDesignSpace m n) : problem11SepConstraint D (Sum.inr ⟨(i, j), hij⟩) z =
      ‖z.ofLp.1.ofLp.2 i - z.ofLp.1.ofLp.2 j‖ ^ 2 - D ^ 2 := by
  unfold problem11SepConstraint; rfl

private lemma joint_norm_sq [Fintype m] [Fintype n] (z : JointDesignSpace m n) :
    ‖z‖ ^ 2 = ‖z.ofLp.1.ofLp.1‖ ^ 2 + ‖z.ofLp.1.ofLp.2‖ ^ 2 + ‖z.ofLp.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private lemma joint_block_norm_le [Fintype m] [Fintype n] (z : JointDesignSpace m n) :
    ‖z.ofLp.1.ofLp.1‖ ≤ ‖z‖ ∧ ‖z.ofLp.1.ofLp.2‖ ≤ ‖z‖ ∧ ‖z.ofLp.2‖ ≤ ‖z‖ := by
  have hsq := joint_norm_sq z; have hn := norm_nonneg z
  have h1 := norm_nonneg z.ofLp.1.ofLp.1; have h2 := norm_nonneg z.ofLp.1.ofLp.2
  have h3 := norm_nonneg z.ofLp.2; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Block-diagonal curvature operator on `JointDesignSpace m n` with independent block curvatures
`τ_t`, `τ_r`, and `τ_Q` matching `τ_{\hat s_t}`, `τ_{\hat s_r}`, and `τ_{\hat s_Q}` in
eqs. (12a)–(12c) of `arXiv:2308.06720v1`. -/
def problem11CurvatureOp [Fintype m] [Fintype n] (τ_t τ_r τ_Q : ℝ) :
    JointDesignSpace m n →L[ℝ] JointDesignSpace m n :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2
        (WithLp.toLp 2 (τ_t • z.ofLp.1.ofLp.1, τ_r • z.ofLp.1.ofLp.2), τ_Q • z.ofLp.2)
      map_add' := fun _ _ ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext (WithLp.ofLp_injective 2 ?_) (smul_add ..)
        exact Prod.ext (smul_add ..) (smul_add ..)
      map_smul' := fun _ _ ↦ by
        apply WithLp.ofLp_injective 2; simp only [RingHom.id_apply]
        refine Prod.ext (WithLp.ofLp_injective 2 ?_) (smul_comm ..)
        exact Prod.ext (smul_comm ..) (smul_comm ..) }
    (max |τ_t| (max |τ_r| |τ_Q|)) fun z ↦ by
      let M := max |τ_t| (max |τ_r| |τ_Q|)
      have hM : 0 ≤ M := (abs_nonneg τ_t).trans (le_max_left _ _)
      have hsq : ‖WithLp.toLp 2 (WithLp.toLp 2 (τ_t • z.ofLp.1.ofLp.1, τ_r • z.ofLp.1.ofLp.2),
          τ_Q • z.ofLp.2)‖ ^ 2 ≤ (M * ‖z‖) ^ 2 := by
        rw [joint_norm_sq, WithLp.ofLp_toLp, WithLp.ofLp_toLp, norm_smul, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow,
          mul_pow, joint_norm_sq z]
        have ht : |τ_t| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
        have hr : |τ_r| ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) ((le_max_left _ _).trans (le_max_right _ _)) 2
        have hQ : |τ_Q| ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) ((le_max_right _ _).trans (le_max_right _ _)) 2
        nlinarith [sq_nonneg ‖z.ofLp.1.ofLp.1‖, sq_nonneg ‖z.ofLp.1.ofLp.2‖, sq_nonneg ‖z.ofLp.2‖]
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hM (norm_nonneg z)) hsq

lemma problem11CurvatureOp_apply [Fintype m] [Fintype n] (τ_t τ_r τ_Q : ℝ)
    (z : JointDesignSpace m n) : problem11CurvatureOp τ_t τ_r τ_Q z = WithLp.toLp 2
      (WithLp.toLp 2 (τ_t • z.ofLp.1.ofLp.1, τ_r • z.ofLp.1.ofLp.2), τ_Q • z.ofLp.2) := by
  unfold problem11CurvatureOp; rfl

/-- Inner product expansion of `problem11CurvatureOp τ_t τ_r τ_Q` across the `(t, r, Q)` blocks. -/
theorem inner_problem11CurvatureOp [Fintype m] [Fintype n] (τ_t τ_r τ_Q : ℝ)
    (u v : JointDesignSpace m n) : ⟪problem11CurvatureOp τ_t τ_r τ_Q u, v⟫_ℝ =
      τ_t * ⟪u.ofLp.1.ofLp.1, v.ofLp.1.ofLp.1⟫_ℝ + τ_r * ⟪u.ofLp.1.ofLp.2, v.ofLp.1.ofLp.2⟫_ℝ +
        τ_Q * ⟪u.ofLp.2, v.ofLp.2⟫_ℝ := by
  rw [problem11CurvatureOp_apply]; simp only [WithLp.prod_inner_apply, real_inner_smul_left]

/-- Self-adjointness of `problem11CurvatureOp τ_t τ_r τ_Q`. -/
theorem problem11CurvatureOp_symm [Fintype m] [Fintype n] (τ_t τ_r τ_Q : ℝ)
    (u v : JointDesignSpace m n) :
    ⟪problem11CurvatureOp τ_t τ_r τ_Q u, v⟫_ℝ = ⟪u, problem11CurvatureOp τ_t τ_r τ_Q v⟫_ℝ := by
  rw [inner_problem11CurvatureOp, real_inner_comm (y := u), inner_problem11CurvatureOp,
    real_inner_comm (u.ofLp.1.ofLp.1), real_inner_comm (u.ofLp.1.ofLp.2),
    real_inner_comm (u.ofLp.2)]

/-- Negative-definiteness of `problem11CurvatureOp τ_t τ_r τ_Q` with constant
`min (-τ_t) (min (-τ_r) (-τ_Q)) > 0` whenever `τ_t, τ_r, τ_Q < 0`. -/
theorem inner_problem11CurvatureOp_self_le [Fintype m] [Fintype n] (τ_t τ_r τ_Q : ℝ)
    (u : JointDesignSpace m n) : ⟪problem11CurvatureOp τ_t τ_r τ_Q u, u⟫_ℝ ≤
      -(min (-τ_t) (min (-τ_r) (-τ_Q))) * ‖u‖ ^ 2 := by
  rw [inner_problem11CurvatureOp, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, joint_norm_sq u]
  have ht : τ_t ≤ -min (-τ_t) (min (-τ_r) (-τ_Q)) := by
    linarith [min_le_left (-τ_t) (min (-τ_r) (-τ_Q))]
  have hr : τ_r ≤ -min (-τ_t) (min (-τ_r) (-τ_Q)) := by
    linarith [min_le_right (-τ_t) (min (-τ_r) (-τ_Q)), min_le_left (-τ_r) (-τ_Q)]
  have hQ : τ_Q ≤ -min (-τ_t) (min (-τ_r) (-τ_Q)) := by
    linarith [min_le_right (-τ_t) (min (-τ_r) (-τ_Q)), min_le_right (-τ_r) (-τ_Q)]
  nlinarith [sq_nonneg ‖u.ofLp.1.ofLp.1‖, sq_nonneg ‖u.ofLp.1.ofLp.2‖, sq_nonneg ‖u.ofLp.2‖]

/-- Exact block decomposition of `opQuadSurrogateEval (problem11CurvatureOp τ_t τ_r τ_Q)` into the
sum of the three independent eq. (12a)–(12c) quadratic surrogates on `t`, `r`, and `Q`. -/
theorem opQuadSurrogateEval_problem11CurvatureOp_eq [Fintype m] [Fintype n] (τ_t τ_r τ_Q : ℝ)
    (τ : ℕ → ℝ) (p₀ : JointDesignSpace m n) (q₀ : ℝ) (x : ℕ → JointDesignSpace m n)
    (v : ℕ → ℝ) (g : ℕ → JointDesignSpace m n) (r : ℕ) (y : JointDesignSpace m n) :
    opQuadSurrogateEval (problem11CurvatureOp τ_t τ_r τ_Q) τ p₀ q₀ x v g r y =
      Optimization.quadSurrogateEval τ_t τ p₀.ofLp.1.ofLp.1 q₀ (fun k ↦ (x k).ofLp.1.ofLp.1) v
        (fun k ↦ (g k).ofLp.1.ofLp.1) r y.ofLp.1.ofLp.1 +
      Optimization.quadSurrogateEval τ_r τ p₀.ofLp.1.ofLp.2 0 (fun k ↦ (x k).ofLp.1.ofLp.2)
        (fun _ ↦ 0) (fun k ↦ (g k).ofLp.1.ofLp.2) r y.ofLp.1.ofLp.2 +
      Optimization.quadSurrogateEval τ_Q τ p₀.ofLp.2 0 (fun k ↦ (x k).ofLp.2) (fun _ ↦ 0)
        (fun k ↦ (g k).ofLp.2) r y.ofLp.2 := by
  induction r with
  | zero =>
    rw [opQuadSurrogateEval_zero, Optimization.quadSurrogateEval_zero,
      Optimization.quadSurrogateEval_zero, Optimization.quadSurrogateEval_zero,
      inner_problem11CurvatureOp, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
  | succ r ih =>
    rw [opQuadSurrogateEval_succ, Optimization.quadSurrogateEval_succ,
      Optimization.quadSurrogateEval_succ, Optimization.quadSurrogateEval_succ, ih,
      inner_problem11CurvatureOp, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, real_inner_self_eq_norm_sq]; ring

private def pairGradVec {ι : Type*} [DecidableEq ι] (i j : ι) (Δ : EuclideanSpace ℝ (Fin 2)) :
    PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 (Pi.single i ((2 : ℝ) • Δ) + Pi.single j ((-2 : ℝ) • Δ))

private lemma piLp_single_pair_inner {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι)
    (Δ : EuclideanSpace ℝ (Fin 2)) (v : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin 2))) :
    ⟪pairGradVec i j Δ, v⟫_ℝ = 2 * ⟪Δ, v i - v j⟫_ℝ := by
  rw [PiLp.inner_apply]; simp only [pairGradVec, Pi.add_apply, PiLp.toLp_apply, inner_add_left]
  rw [Finset.sum_add_distrib, Finset.sum_eq_single i (fun _ _ hk ↦ by
      simp only [Pi.single_eq_of_ne hk, inner_zero_left]) (fun h ↦ (h (Finset.mem_univ i)).elim),
    Finset.sum_eq_single j (fun _ _ hk ↦ by simp only [Pi.single_eq_of_ne hk, inner_zero_left])
      (fun h ↦ (h (Finset.mem_univ j)).elim), Pi.single_eq_same, Pi.single_eq_same,
    real_inner_smul_left, real_inner_smul_left, inner_sub_right]; ring

private def jointTxE (m n : Type*) :
    PiLp 2 (fun _ : n ↦ EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] JointDesignSpace m n where
  toFun u := WithLp.toLp 2 (WithLp.toLp 2 (u, 0), 0)
  map_add' _ _ := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (WithLp.ofLp_injective 2 ?_) (by simp); exact Prod.ext rfl (by simp)
  map_smul' _ _ := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (WithLp.ofLp_injective 2 ?_) (by simp); exact Prod.ext rfl (by simp)

private def jointRxE (m n : Type*) :
    PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] JointDesignSpace m n where
  toFun u := WithLp.toLp 2 (WithLp.toLp 2 (0, u), 0)
  map_add' _ _ := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (WithLp.ofLp_injective 2 ?_) (by simp); exact Prod.ext (by simp) rfl
  map_smul' _ _ := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (WithLp.ofLp_injective 2 ?_) (by simp); exact Prod.ext (by simp) rfl

private def pairCurvVec {ι : Type*} [DecidableEq ι] (i j : ι) (τ : ℝ)
    (u : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin 2))) :
    PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 (Pi.single i (τ • u i) + Pi.single j (τ • u j))

private lemma pairCurvVec_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (τ : ℝ) (u : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin 2))) :
    ‖pairCurvVec i j τ u‖ ≤ |τ| * ‖u‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (abs_nonneg _) (norm_nonneg _)) ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_; simp only [pairCurvVec, PiLp.toLp_apply, Pi.add_apply]
  by_cases hki : k = i
  · subst hki; rw [Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero, norm_smul,
      Real.norm_eq_abs, mul_pow]
  · by_cases hkj : k = j
    · subst hkj; rw [Pi.single_eq_of_ne hij.symm, Pi.single_eq_same, zero_add, norm_smul,
        Real.norm_eq_abs, mul_pow]
    · rw [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, add_zero, norm_zero,
        zero_pow two_ne_zero]; positivity

private lemma inner_pairCurvVec {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (τ : ℝ)
    (u v : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin 2))) :
    ⟪pairCurvVec i j τ u, v⟫_ℝ = τ * (⟪u i, v i⟫_ℝ + ⟪u j, v j⟫_ℝ) := by
  rw [PiLp.inner_apply]; simp only [pairCurvVec, PiLp.toLp_apply, Pi.add_apply, inner_add_left]
  rw [Finset.sum_add_distrib, Finset.sum_eq_single i (fun _ _ hk ↦ by simp [hk])
      (fun h ↦ (h (Finset.mem_univ i)).elim),
    Finset.sum_eq_single j (fun _ _ hk ↦ by simp [hk]) (fun h ↦ (h (Finset.mem_univ j)).elim),
    Pi.single_eq_same, Pi.single_eq_same, real_inner_smul_left, real_inner_smul_left]; ring

private def pairCurvOp [Fintype m] [Fintype n] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : JointDesignSpace m n →L[ℝ] PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin 2)))
    (emb : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] JointDesignSpace m n)
    (h_iso : ∀ u, ‖emb u‖ = ‖u‖) (h_sub : ∀ w, ‖π w‖ ≤ ‖w‖) {i j : ι} (hij : i ≠ j)
    (τ : ℝ) : JointDesignSpace m n →L[ℝ] JointDesignSpace m n :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ emb (pairCurvVec i j τ (π u))
      map_add' := fun a b ↦ by
        rw [← map_add]; congr 1; apply PiLp.ext; intro k
        by_cases hki : k = i <;> by_cases hkj : k = j <;>
          simp [pairCurvVec, hki, hkj, hij, hij.symm, smul_add]
      map_smul' := fun c a ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; apply PiLp.ext; intro k
        simp only [pairCurvVec, map_smul, PiLp.toLp_apply, PiLp.smul_apply, Pi.add_apply,
          Pi.smul_apply, Pi.single_smul, smul_comm τ c, smul_add] }
    |τ| fun u ↦ (h_iso _).le.trans ((pairCurvVec_norm_le hij τ (π u)).trans
      (mul_le_mul_of_nonneg_left (h_sub u) (abs_nonneg _)))

private def jointTxCLM [Fintype m] [Fintype n] :
    JointDesignSpace m n →L[ℝ] PiLp 2 (fun _ : n ↦ EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ w.ofLp.1.ofLp.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun w ↦ by rw [one_mul]; exact (joint_block_norm_le w).1

private def jointRxCLM [Fintype m] [Fintype n] :
    JointDesignSpace m n →L[ℝ] PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ w.ofLp.1.ofLp.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun w ↦ by rw [one_mul]; exact (joint_block_norm_le w).2.1

private lemma jointTxE_adj [Fintype m] [Fintype n] (u) (v : JointDesignSpace m n) :
    ⟪jointTxE m n u, v⟫_ℝ = ⟪u, jointTxCLM v⟫_ℝ := by
  dsimp only [jointTxE, jointTxCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, inner_zero_left, inner_zero_left,
    add_zero, add_zero]; rfl

private lemma jointRxE_adj [Fintype m] [Fintype n] (u) (v : JointDesignSpace m n) :
    ⟪jointRxE m n u, v⟫_ℝ = ⟪u, jointRxCLM v⟫_ℝ := by
  dsimp only [jointRxE, jointRxCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, inner_zero_left, inner_zero_left,
    zero_add, add_zero]; rfl

private lemma jointTxE_iso [Fintype m] [Fintype n]
    (u : PiLp 2 (fun _ : n ↦ EuclideanSpace ℝ (Fin 2))) : ‖jointTxE m n u‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [joint_norm_sq]; simp [jointTxE])

private lemma jointRxE_iso [Fintype m] [Fintype n]
    (u : PiLp 2 (fun _ : m ↦ EuclideanSpace ℝ (Fin 2))) : ‖jointRxE m n u‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [joint_norm_sq]; simp [jointRxE])

private lemma inner_pairCurvOp [Fintype m] [Fintype n] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : JointDesignSpace m n →L[ℝ] PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin 2)))
    (emb : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] JointDesignSpace m n)
    (h_adj : ∀ u v, ⟪emb u, v⟫_ℝ = ⟪u, π v⟫_ℝ) (h_iso : ∀ u, ‖emb u‖ = ‖u‖)
    (h_sub : ∀ w, ‖π w‖ ≤ ‖w‖) {i j : ι} (hij : i ≠ j) (τ : ℝ) (u w : JointDesignSpace m n) :
    ⟪pairCurvOp π emb h_iso h_sub hij τ u, w⟫_ℝ = τ * (⟪π u i, π w i⟫_ℝ + ⟪π u j, π w j⟫_ℝ) := by
  dsimp only [pairCurvOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h_adj, inner_pairCurvVec]

/-- Block-diagonal separation-minorant curvature operator on `JointDesignSpace m n` acting solely
on the two antenna positions `(i, j)` of `idx : SepIndex m n` with scalar curvature `τ`, so that
`quadOpMinorant (problem11SepConstraint D idx) (problem11SepOp idx τ)` matches eqs. (12d)–(12e)
exactly with zero cross-block terms. -/
def problem11SepOp [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (idx : SepIndex m n)
    (τ : ℝ) : JointDesignSpace m n →L[ℝ] JointDesignSpace m n :=
  match idx with
  | Sum.inl ⟨(_, _), hij⟩ =>
      pairCurvOp jointTxCLM (jointTxE m n) jointTxE_iso (fun w ↦ (joint_block_norm_le w).1) hij τ
  | Sum.inr ⟨(_, _), hij⟩ =>
      pairCurvOp jointRxCLM (jointRxE m n) jointRxE_iso (fun w ↦ (joint_block_norm_le w).2.1) hij τ

theorem inner_problem11SepOp_inl [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (i j : n) (hij : i ≠ j) (τ : ℝ) (u w : JointDesignSpace m n) :
    ⟪problem11SepOp (m := m) (Sum.inl ⟨(i, j), hij⟩) τ u, w⟫_ℝ =
      τ * (⟪u.ofLp.1.ofLp.1 i, w.ofLp.1.ofLp.1 i⟫_ℝ + ⟪u.ofLp.1.ofLp.1 j, w.ofLp.1.ofLp.1 j⟫_ℝ) :=
  inner_pairCurvOp jointTxCLM (jointTxE m n) jointTxE_adj jointTxE_iso
    (fun z ↦ (joint_block_norm_le z).1) hij τ u w

theorem inner_problem11SepOp_inr [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (i j : m) (hij : i ≠ j) (τ : ℝ) (u w : JointDesignSpace m n) :
    ⟪problem11SepOp (n := n) (Sum.inr ⟨(i, j), hij⟩) τ u, w⟫_ℝ =
      τ * (⟪u.ofLp.1.ofLp.2 i, w.ofLp.1.ofLp.2 i⟫_ℝ + ⟪u.ofLp.1.ofLp.2 j, w.ofLp.1.ofLp.2 j⟫_ℝ) :=
  inner_pairCurvOp jointRxCLM (jointRxE m n) jointRxE_adj jointRxE_iso
    (fun z ↦ (joint_block_norm_le z).2.1) hij τ u w

/-- Self-adjointness of `problem11SepOp idx τ`. -/
theorem problem11SepOp_symm [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (idx : SepIndex m n) (τ : ℝ) (u w : JointDesignSpace m n) :
    ⟪problem11SepOp idx τ u, w⟫_ℝ = ⟪u, problem11SepOp idx τ w⟫_ℝ := by
  rcases idx with ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩
  · rw [inner_problem11SepOp_inl, real_inner_comm (y := u), inner_problem11SepOp_inl,
      real_inner_comm (u.ofLp.1.ofLp.1 i), real_inner_comm (u.ofLp.1.ofLp.1 j)]
  · rw [inner_problem11SepOp_inr, real_inner_comm (y := u), inner_problem11SepOp_inr,
      real_inner_comm (u.ofLp.1.ofLp.2 i), real_inner_comm (u.ofLp.1.ofLp.2 j)]

/-- Negative semidefiniteness of `problem11SepOp idx τ` whenever `τ ≤ 0`. -/
theorem inner_problem11SepOp_self_nonpos [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (idx : SepIndex m n) {τ : ℝ} (hτ : τ ≤ 0) (u : JointDesignSpace m n) :
    ⟪problem11SepOp idx τ u, u⟫_ℝ ≤ 0 := by
  rcases idx with ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩
  · rw [inner_problem11SepOp_inl, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact mul_nonpos_of_nonpos_of_nonneg hτ (by positivity)
  · rw [inner_problem11SepOp_inr, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact mul_nonpos_of_nonpos_of_nonneg hτ (by positivity)

private lemma pair_grad_calc [Fintype m] [Fintype n] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : JointDesignSpace m n →L[ℝ] PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin 2)))
    (emb : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] JointDesignSpace m n)
    (h_adj : ∀ u v, ⟪emb u, v⟫_ℝ = ⟪u, π v⟫_ℝ) (h_iso : ∀ u, ‖emb u‖ = ‖u‖)
    (h_sub : ∀ w, ‖π w‖ ≤ ‖w‖) {i j : ι} (hij : i ≠ j) (D : ℝ) :
    (∀ z, HasGradientAt (fun w ↦ ‖π w i - π w j‖ ^ 2 - D ^ 2)
      (emb (pairGradVec i j (π z i - π z j))) z) ∧
    (∀ y z, ‖emb (pairGradVec i j (π y i - π y j)) -
        emb (pairGradVec i j (π z i - π z j))‖ ≤ 4 * ‖y - z‖) := by
  refine ⟨fun z ↦ ?_, fun y z ↦ ?_⟩
  · let clm : JointDesignSpace m n →L[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.mkContinuous
      { toFun := fun w ↦ π w i - π w j
        map_add' := fun _ _ ↦ by simp only [map_add, PiLp.add_apply]; abel
        map_smul' := fun _ _ ↦ by simp [smul_sub] } 2 fun w ↦ (norm_sub_le _ _).trans <| by
        linarith [(PiLp.norm_apply_le (π w) i).trans (h_sub w),
          (PiLp.norm_apply_le (π w) j).trans (h_sub w)]
    refine hasGradientAt_iff_hasFDerivAt.mpr ((((hasStrictFDerivAt_norm_sq (clm z)).hasFDerivAt.comp
      z clm.hasFDerivAt).sub_const (D ^ 2)).congr_fderiv ?_)
    ext v; simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
      Nat.cast_ofNat, InnerProductSpace.toDual_apply_apply, clm, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [h_adj, piLp_single_pair_inner]
  · have hsubΔ : pairGradVec i j (π y i - π y j) - pairGradVec i j (π z i - π z j) =
        pairGradVec i j ((π y i - π y j) - (π z i - π z j)) := by
      apply PiLp.ext; intro k; by_cases hki : k = i <;> by_cases hkj : k = j <;>
        simp [pairGradVec, hki, hkj, hij, hij.symm, smul_sub]
    have hns : ∀ Δ, ‖pairGradVec i j Δ‖ ^ 2 = 8 * ‖Δ‖ ^ 2 := fun Δ ↦ by
      rw [← real_inner_self_eq_norm_sq, piLp_single_pair_inner]
      simp only [pairGradVec, PiLp.toLp_apply, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, add_zero, zero_add]
      rw [show (2 : ℝ) • Δ - (-2 : ℝ) • Δ = (4 : ℝ) • Δ by module, real_inner_smul_right,
        real_inner_self_eq_norm_sq]; ring
    have h2 : ‖π (y - z) i‖ ^ 2 + ‖π (y - z) j‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
      classical
      have hp : ‖π (y - z) i‖ ^ 2 + ‖π (y - z) j‖ ^ 2 ≤ ‖π (y - z)‖ ^ 2 := by
        conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
        rw [← Finset.sum_pair (f := fun k ↦ ‖π (y - z) k‖ ^ 2) hij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      exact hp.trans (pow_le_pow_left₀ (norm_nonneg _) (h_sub (y - z)) 2)
    have hΔ : ‖(π y i - π y j) - (π z i - π z j)‖ ^ 2 ≤
        2 * (‖π (y - z) i‖ ^ 2 + ‖π (y - z) j‖ ^ 2) := by
      rw [show (π y i - π y j) - (π z i - π z j) = π (y - z) i - π (y - z) j by
        simp only [map_sub, PiLp.sub_apply]; abel]
      linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (π (y - z) i) (π (y - z) j)) 2,
        sq_nonneg (‖π (y - z) i‖ - ‖π (y - z) j‖)]
    rw [← map_sub, h_iso, hsubΔ]; exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      (by rw [hns]; linarith)

/-- Explicit gradient vector of `problem11SepConstraint D idx` on `JointDesignSpace m n`. -/
def problem11SepGradient [DecidableEq m] [DecidableEq n] (idx : SepIndex m n)
    (z : JointDesignSpace m n) : JointDesignSpace m n :=
  match idx with
  | Sum.inl ⟨(i, j), _⟩ => jointTxE m n (pairGradVec i j (z.ofLp.1.ofLp.1 i - z.ofLp.1.ofLp.1 j))
  | Sum.inr ⟨(i, j), _⟩ => jointRxE m n (pairGradVec i j (z.ofLp.1.ofLp.2 i - z.ofLp.1.ofLp.2 j))

/-- Explicit Hilbert-space gradient assertion for `problem11SepConstraint D idx`. -/
theorem hasGradientAt_problem11SepConstraint [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (D : ℝ) (idx : SepIndex m n) (z : JointDesignSpace m n) :
    HasGradientAt (problem11SepConstraint D idx) (problem11SepGradient idx z) z := by
  rcases idx with ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩
  · exact (pair_grad_calc jointTxCLM (jointTxE m n) jointTxE_adj jointTxE_iso
      (fun w ↦ (joint_block_norm_le w).1) hij D).1 z
  · exact (pair_grad_calc jointRxCLM (jointRxE m n) jointRxE_adj jointRxE_iso
      (fun w ↦ (joint_block_norm_le w).2.1) hij D).1 z

/-- Closed-form Hilbert-space gradient of `problem11SepConstraint D idx`. -/
theorem gradient_problem11SepConstraint [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (D : ℝ) (idx : SepIndex m n) (z : JointDesignSpace m n) :
    gradient (problem11SepConstraint D idx) z = problem11SepGradient idx z :=
  (hasGradientAt_problem11SepConstraint D idx z).gradient

/-- Fréchet differentiability of `problem11SepConstraint D idx` on `JointDesignSpace m n`. -/
theorem differentiableAt_problem11SepConstraint [Finite m] [Finite n] (D : ℝ) (idx : SepIndex m n)
    (z : JointDesignSpace m n) : DifferentiableAt ℝ (problem11SepConstraint D idx) z := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n; classical
  exact (hasGradientAt_problem11SepConstraint D idx z).differentiableAt

/-- Global 4-Lipschitz gradient continuity of `problem11SepConstraint D idx`. -/
theorem norm_gradient_problem11SepConstraint_sub_le [Fintype m] [Fintype n] (D : ℝ)
    (idx : SepIndex m n) (y z : JointDesignSpace m n) : ‖gradient (problem11SepConstraint D idx) y -
      gradient (problem11SepConstraint D idx) z‖ ≤ 4 * ‖y - z‖ := by
  classical
  rw [gradient_problem11SepConstraint, gradient_problem11SepConstraint]
  rcases idx with ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩
  · exact (pair_grad_calc jointTxCLM (jointTxE m n) jointTxE_adj jointTxE_iso
      (fun w ↦ (joint_block_norm_le w).1) hij D).2 y z
  · exact (pair_grad_calc jointRxCLM (jointRxE m n) jointRxE_adj jointRxE_iso
      (fun w ↦ (joint_block_norm_le w).2.1) hij D).2 y z

private lemma pair_minorant_eq_sepSurrogate {D τ : ℝ} (p₀i p₀j pi pj : EuclideanSpace ℝ (Fin 2)) :
    (‖p₀i - p₀j‖ ^ 2 - D ^ 2) + 2 * ⟪p₀i - p₀j, (pi - p₀i) - (pj - p₀j)⟫_ℝ +
        τ * (‖pi - p₀i‖ ^ 2 + ‖pj - p₀j‖ ^ 2) = sepSurrogate τ p₀i p₀j pi pj - D ^ 2 := by
  rw [show (pi - p₀i) - (pj - p₀j) = (pi - pj) - (p₀i - p₀j) by abel, inner_sub_right,
    real_inner_self_eq_norm_sq, sepSurrogate_def]; ring

/-- Exact eq. (12d) equality: `quadOpMinorant` with `problem11SepOp` on a transmit pair equals
`sepSurrogate` minus `D ^ 2` with zero cross-block terms. -/
theorem problem11SepConstraint_quadOpMinorant_eq_sepSurrogate_inl [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (D τ : ℝ) (i j : n) (hij : i ≠ j)
    (z₀ z : JointDesignSpace m n) :
    quadOpMinorant (problem11SepConstraint D (Sum.inl ⟨(i, j), hij⟩))
        (problem11SepOp (Sum.inl ⟨(i, j), hij⟩) τ) z₀ z = sepSurrogate τ (z₀.ofLp.1.ofLp.1 i)
        (z₀.ofLp.1.ofLp.1 j) (z.ofLp.1.ofLp.1 i) (z.ofLp.1.ofLp.1 j) - D ^ 2 := by
  rw [quadOpMinorant_apply, problem11SepConstraint_inl, gradient_problem11SepConstraint,
    inner_problem11SepOp_inl, show ⟪problem11SepGradient (m := m) (Sum.inl ⟨(i, j), hij⟩) z₀,
      z - z₀⟫_ℝ = 2 * ⟪z₀.ofLp.1.ofLp.1 i - z₀.ofLp.1.ofLp.1 j,
        (z.ofLp.1.ofLp.1 i - z₀.ofLp.1.ofLp.1 i) - (z.ofLp.1.ofLp.1 j - z₀.ofLp.1.ofLp.1 j)⟫_ℝ by
      dsimp only [problem11SepGradient]; rw [jointTxE_adj, piLp_single_pair_inner]; rfl,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact pair_minorant_eq_sepSurrogate _ _ _ _

/-- Exact eq. (12e) equality: `quadOpMinorant` with `problem11SepOp` on a receive pair equals
`sepSurrogate` minus `D ^ 2` with zero cross-block terms. -/
theorem problem11SepConstraint_quadOpMinorant_eq_sepSurrogate_inr [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (D τ : ℝ) (i j : m) (hij : i ≠ j)
    (z₀ z : JointDesignSpace m n) :
    quadOpMinorant (problem11SepConstraint D (Sum.inr ⟨(i, j), hij⟩))
        (problem11SepOp (Sum.inr ⟨(i, j), hij⟩) τ) z₀ z = sepSurrogate τ (z₀.ofLp.1.ofLp.2 i)
        (z₀.ofLp.1.ofLp.2 j) (z.ofLp.1.ofLp.2 i) (z.ofLp.1.ofLp.2 j) - D ^ 2 := by
  rw [quadOpMinorant_apply, problem11SepConstraint_inr, gradient_problem11SepConstraint,
    inner_problem11SepOp_inr, show ⟪problem11SepGradient (n := n) (Sum.inr ⟨(i, j), hij⟩) z₀,
      z - z₀⟫_ℝ = 2 * ⟪z₀.ofLp.1.ofLp.2 i - z₀.ofLp.1.ofLp.2 j,
        (z.ofLp.1.ofLp.2 i - z₀.ofLp.1.ofLp.2 i) - (z.ofLp.1.ofLp.2 j - z₀.ofLp.1.ofLp.2 j)⟫_ℝ by
      dsimp only [problem11SepGradient]; rw [jointRxE_adj, piLp_single_pair_inner]; rfl,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact pair_minorant_eq_sepSurrogate _ _ _ _

/-- Global minorant soundness of `quadOpMinorant` with `problem11SepOp idx τ` for `τ ≤ 0`. -/
theorem problem11SepConstraint_quadOpMinorant_le [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (D : ℝ) {τ : ℝ} (hτ : τ ≤ 0) (idx : SepIndex m n)
    (z₀ z : JointDesignSpace m n) : quadOpMinorant (problem11SepConstraint D idx)
      (problem11SepOp idx τ) z₀ z ≤ problem11SepConstraint D idx z := by
  rcases idx with ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩
  · rw [problem11SepConstraint_quadOpMinorant_eq_sepSurrogate_inl, problem11SepConstraint_inl]
    linarith [sepSurrogate_le_norm_sub_sq hτ (z₀.ofLp.1.ofLp.1 i) (z₀.ofLp.1.ofLp.1 j)
      (z.ofLp.1.ofLp.1 i) (z.ofLp.1.ofLp.1 j)]
  · rw [problem11SepConstraint_quadOpMinorant_eq_sepSurrogate_inr, problem11SepConstraint_inr]
    linarith [sepSurrogate_le_norm_sub_sq hτ (z₀.ofLp.1.ofLp.2 i) (z₀.ofLp.1.ofLp.2 j)
      (z.ofLp.1.ofLp.2 i) (z.ofLp.1.ofLp.2 j)]

/-- Almost-sure CSSCA KKT convergence at **every** MFCQ limit point for Problem (11)
(, Section IV-C, line 349 of `arXiv:2308.06720v1`) on an **arbitrary finite
measure space** `(ΩG, μG)` via dominated `C²` smoothness
(`avgAchievableRate_diff_and_lipOn_of_dominated`), independent block curvatures
`τ_t, τ_r, τ_Q < 0` (eq. (12a)–(12c)), exact block-wise separation minorants `problem11SepOp`
(eq. (12d)–(12e)), and step-size rule `γ r / τ r → 0` (line 220). -/
theorem cssca_problem11_rate_ae_stationarity {Ω ΩG m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} [MeasurableSpace ΩG] {μG : Measure ΩG} {σ : ℝ}
    {H : (n → EuclideanSpace ℝ (Fin 2)) → (m → EuclideanSpace ℝ (Fin 2)) → ΩG → Matrix m n ℂ}
    {Ct Cr : Set (EuclideanSpace ℝ (Fin 2))} (hCt_conv : Convex ℝ Ct) (hCt_comp : IsCompact Ct)
    (hCr_conv : Convex ℝ Cr) (hCr_comp : IsCompact Cr) {D P τ_t τ_r τ_Q σ_g : ℝ}
    {U : Set (JointDesignSpace m n)} (hU : IsOpen U) (hSU : problem11BaseSet Ct Cr P ⊆ U)
    (h_cd : ∀ ωG : ΩG, ContDiffOn ℝ 2 (fun z : JointDesignSpace m n ↦
      achievableRate σ (H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 ωG) (coordToMatrix z.ofLp.2)) U)
    (h_meas : ∀ z ∈ U, AEStronglyMeasurable (fun ωG : ΩG ↦
      achievableRate σ (H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 ωG) (coordToMatrix z.ofLp.2)) μG)
    (h_int : ∀ z ∈ problem11BaseSet Ct Cr P, Integrable (fun ωG : ΩG ↦
      achievableRate σ (H z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 ωG) (coordToMatrix z.ofLp.2)) μG)
    {L₀ L₁ : ΩG → ℝ} (hL₀_int : Integrable L₀ μG) (hL₁_int : Integrable L₁ μG)
    (hL₀_bound : ∀ᵐ ωG ∂μG, ∀ z ∈ U, ‖fderiv ℝ (fun w : JointDesignSpace m n ↦
      achievableRate σ (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) z‖ ≤ L₀ ωG)
    (hL₁_bound : ∀ᵐ ωG ∂μG, ∀ y ∈ problem11BaseSet Ct Cr P, ∀ z ∈ problem11BaseSet Ct Cr P,
      ‖gradient (fun w : JointDesignSpace m n ↦ achievableRate σ
          (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) y -
        gradient (fun w : JointDesignSpace m n ↦ achievableRate σ
          (H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 ωG) (coordToMatrix w.ofLp.2)) z‖ ≤
        L₁ ωG * ‖y - z‖)
    {p₀ : JointDesignSpace m n} {τ_g : SepIndex m n → ℝ} (hτt_neg : τ_t < 0) (hτr_neg : τ_r < 0)
    (hτQ_neg : τ_Q < 0) (hτg_nonpos : ∀ j, τ_g j ≤ 0) {τ γ : ℕ → ℝ} (hτ_pos : ∀ r, 0 < τ r)
    (hτ_le : ∀ r, τ r ≤ 1) (hτ_ns : ¬ Summable τ) (hτ_sq : Summable (fun r ↦ τ r ^ 2))
    (hγ_pos : ∀ r, 0 < γ r) (hγ_le : ∀ r, γ r ≤ 1) (hγ_ns : ¬ Summable γ)
    (hγ_zero : Tendsto γ atTop (𝓝 0)) (hγτ_zero : Tendsto (fun r ↦ γ r / τ r) atTop (𝓝 0))
    {x xHat g_obj : ℕ → Ω → JointDesignSpace m n} (hx0_mem : ∀ ω, x 0 ω ∈ problem11BaseSet Ct Cr P)
    (hx0_feas : ∀ ω j, 0 ≤ problem11SepConstraint D j (x 0 ω))
    (hxHat_mem : ∀ r ω, xHat r ω ∈ problem11BaseSet Ct Cr P)
    (hxHat_feas : ∀ r ω j, 0 ≤ quadOpMinorant (problem11SepConstraint D j)
      (problem11SepOp j (τ_g j)) (x r ω) (xHat r ω))
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hxHat_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (xHat r))
    (hg_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g_obj r)) (hg_memLp : ∀ r, MemLp (g_obj r) 2 μ)
    (hg_unbiased : ∀ r, μ[g_obj r | ℱ r] =ᵐ[μ] fun ω ↦ gradient (fun w : JointDesignSpace m n ↦
      avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2)) (x r ω))
    (hg_var : ∀ r, μ[fun ω ↦ ‖g_obj r ω - gradient (fun w : JointDesignSpace m n ↦
      avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2))
      (x r ω)‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g ^ 2)
    (hx_upd : ∀ r ω, x (r + 1) ω = convexUpdate (γ r) (x r ω) (xHat r ω))
    (hxHat_max : ∀ r ω, ∀ y ∈ problem11BaseSet Ct Cr P, (∀ j, 0 ≤ quadOpMinorant
      (problem11SepConstraint D j) (problem11SepOp j (τ_g j)) (x r ω) y) →
      opQuadSurrogateEval (problem11CurvatureOp τ_t τ_r τ_Q) τ p₀ 0 (x · ω) (fun _ ↦ 0)
        (g_obj · ω) (r + 1) y ≤ opQuadSurrogateEval (problem11CurvatureOp τ_t τ_r τ_Q) τ p₀ 0
        (x · ω) (fun _ ↦ 0) (g_obj · ω) (r + 1) (xHat r ω)) :
    ∀ᵐ ω ∂μ, (∀ r, x r ω ∈ problem11BaseSet Ct Cr P ∧
        ∀ j, 0 ≤ problem11SepConstraint D j (x r ω)) ∧
      Summable (fun r ↦ γ r * ‖xHat r ω - x r ω‖ ^ 2) ∧
      (∃ xStar ∈ problem11BaseSet Ct Cr P, MapClusterPt xStar atTop (x · ω)) ∧
      (∀ xStar, MapClusterPt xStar atTop (x · ω) → xStar ∈ problem11BaseSet Ct Cr P ∧
        (∀ j, 0 ≤ problem11SepConstraint D j xStar) ∧
        (SatisfiesMFCQOn (problem11BaseSet Ct Cr P) (problem11SepConstraint D) xStar →
          IsFiniteKKTStationaryOn (problem11BaseSet Ct Cr P) (fun w : JointDesignSpace m n ↦
            avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2))
            (problem11SepConstraint D) xStar)) := by
  obtain ⟨hf_diff, L, _, hf_lip⟩ := avgAchievableRate_diff_and_lipOn_of_dominated σ hU hSU h_cd
    h_meas h_int hL₀_int hL₁_int hL₀_bound hL₁_bound
  have hε₀ : 0 < min (-τ_t) (min (-τ_r) (-τ_Q)) :=
    lt_min (neg_pos.mpr hτt_neg) (lt_min (neg_pos.mpr hτr_neg) (neg_pos.mpr hτQ_neg))
  exact cssca_finiteOpMinorant_ae_stationarity (E := JointDesignSpace m n) (ι := SepIndex m n)
    (S := problem11BaseSet Ct Cr P) (convex_problem11BaseSet P hCt_conv hCr_conv)
    (isCompact_problem11BaseSet P hCt_comp hCr_comp) (f := _) (g := problem11SepConstraint D)
    (L := L) (L_g := 4) (A := problem11CurvatureOp τ_t τ_r τ_Q) (ε₀ := _)
    (B_g := fun j ↦ problem11SepOp j (τ_g j)) (problem11CurvatureOp_symm τ_t τ_r τ_Q) hε₀
    (inner_problem11CurvatureOp_self_le τ_t τ_r τ_Q) (fun j ↦ problem11SepOp_symm j (τ_g j))
    (fun j ↦ inner_problem11SepOp_self_nonpos j (hτg_nonpos j)) hf_diff hf_lip
    (fun j z _ ↦ differentiableAt_problem11SepConstraint D j z)
    (fun j y _ z _ ↦ norm_gradient_problem11SepConstraint_sub_le D j y z)
    (fun j x _ y _ ↦ problem11SepConstraint_quadOpMinorant_le D (hτg_nonpos j) j x y)
    hτ_pos hτ_le hτ_ns hτ_sq hγ_pos hγ_le hγ_ns hγ_zero hγτ_zero hx0_mem hx0_feas hxHat_mem
    hxHat_feas hx0_meas hxHat_meas hg_meas hg_memLp hg_unbiased
    (fun r ↦ by filter_upwards [hg_var r] with ω hω; convert hω) hx_upd hxHat_max

/-- Finite-space convenience corollary of `cssca_problem11_rate_ae_stationarity` for `[Finite ΩG]`
with `C²` channel realizations `H · · ωG`. -/
theorem cssca_problem11_rate_ae_stationarity_of_finite {Ω ΩG m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} [Finite ΩG] [MeasurableSpace ΩG]
    [MeasurableSingletonClass ΩG] {μG : Measure ΩG} [IsFiniteMeasure μG] {σ : ℝ}
    {H : (n → EuclideanSpace ℝ (Fin 2)) → (m → EuclideanSpace ℝ (Fin 2)) → ΩG → Matrix m n ℂ}
    (hH : ∀ ωG : ΩG, ContDiff ℝ 2
      (fun p : (n → EuclideanSpace ℝ (Fin 2)) × (m → EuclideanSpace ℝ (Fin 2)) ↦ H p.1 p.2 ωG))
    {Ct Cr : Set (EuclideanSpace ℝ (Fin 2))} (hCt_conv : Convex ℝ Ct) (hCt_comp : IsCompact Ct)
    (hCr_conv : Convex ℝ Cr) (hCr_comp : IsCompact Cr) {D P τ_t τ_r τ_Q σ_g : ℝ}
    {p₀ : JointDesignSpace m n} {τ_g : SepIndex m n → ℝ} (hτt_neg : τ_t < 0) (hτr_neg : τ_r < 0)
    (hτQ_neg : τ_Q < 0) (hτg_nonpos : ∀ j, τ_g j ≤ 0) {τ γ : ℕ → ℝ} (hτ_pos : ∀ r, 0 < τ r)
    (hτ_le : ∀ r, τ r ≤ 1) (hτ_ns : ¬ Summable τ) (hτ_sq : Summable (fun r ↦ τ r ^ 2))
    (hγ_pos : ∀ r, 0 < γ r) (hγ_le : ∀ r, γ r ≤ 1) (hγ_ns : ¬ Summable γ)
    (hγ_zero : Tendsto γ atTop (𝓝 0)) (hγτ_zero : Tendsto (fun r ↦ γ r / τ r) atTop (𝓝 0))
    {x xHat g_obj : ℕ → Ω → JointDesignSpace m n} (hx0_mem : ∀ ω, x 0 ω ∈ problem11BaseSet Ct Cr P)
    (hx0_feas : ∀ ω j, 0 ≤ problem11SepConstraint D j (x 0 ω))
    (hxHat_mem : ∀ r ω, xHat r ω ∈ problem11BaseSet Ct Cr P)
    (hxHat_feas : ∀ r ω j, 0 ≤ quadOpMinorant (problem11SepConstraint D j)
      (problem11SepOp j (τ_g j)) (x r ω) (xHat r ω))
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hxHat_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (xHat r))
    (hg_meas : ∀ r, StronglyMeasurable[ℱ (r + 1)] (g_obj r)) (hg_memLp : ∀ r, MemLp (g_obj r) 2 μ)
    (hg_unbiased : ∀ r, μ[g_obj r | ℱ r] =ᵐ[μ] fun ω ↦ gradient (fun w : JointDesignSpace m n ↦
      avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2)) (x r ω))
    (hg_var : ∀ r, μ[fun ω ↦ ‖g_obj r ω - gradient (fun w : JointDesignSpace m n ↦
      avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2))
      (x r ω)‖ ^ 2 | ℱ r] ≤ᵐ[μ] fun _ ↦ σ_g ^ 2)
    (hx_upd : ∀ r ω, x (r + 1) ω = convexUpdate (γ r) (x r ω) (xHat r ω))
    (hxHat_max : ∀ r ω, ∀ y ∈ problem11BaseSet Ct Cr P, (∀ j, 0 ≤ quadOpMinorant
      (problem11SepConstraint D j) (problem11SepOp j (τ_g j)) (x r ω) y) →
      opQuadSurrogateEval (problem11CurvatureOp τ_t τ_r τ_Q) τ p₀ 0 (x · ω) (fun _ ↦ 0)
        (g_obj · ω) (r + 1) y ≤ opQuadSurrogateEval (problem11CurvatureOp τ_t τ_r τ_Q) τ p₀ 0
        (x · ω) (fun _ ↦ 0) (g_obj · ω) (r + 1) (xHat r ω)) :
    ∀ᵐ ω ∂μ, (∀ r, x r ω ∈ problem11BaseSet Ct Cr P ∧
        ∀ j, 0 ≤ problem11SepConstraint D j (x r ω)) ∧
      Summable (fun r ↦ γ r * ‖xHat r ω - x r ω‖ ^ 2) ∧
      (∃ xStar ∈ problem11BaseSet Ct Cr P, MapClusterPt xStar atTop (x · ω)) ∧
      (∀ xStar, MapClusterPt xStar atTop (x · ω) → xStar ∈ problem11BaseSet Ct Cr P ∧
        (∀ j, 0 ≤ problem11SepConstraint D j xStar) ∧
        (SatisfiesMFCQOn (problem11BaseSet Ct Cr P) (problem11SepConstraint D) xStar →
          IsFiniteKKTStationaryOn (problem11BaseSet Ct Cr P) (fun w : JointDesignSpace m n ↦
            avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2))
            (problem11SepConstraint D) xStar)) := by
  obtain ⟨hf_diff, L, _, hf_lip⟩ := avgAchievableRate_diff_and_lipOn μG σ hH
    (convex_problem11BaseSet P hCt_conv hCr_conv) (isCompact_problem11BaseSet P hCt_comp hCr_comp)
    (fun _ hz ↦ ((mem_psdTraceBall_iff P _).mp hz.2.2).1)
  have hε₀ : 0 < min (-τ_t) (min (-τ_r) (-τ_Q)) :=
    lt_min (neg_pos.mpr hτt_neg) (lt_min (neg_pos.mpr hτr_neg) (neg_pos.mpr hτQ_neg))
  exact cssca_finiteOpMinorant_ae_stationarity (E := JointDesignSpace m n) (ι := SepIndex m n)
    (S := problem11BaseSet Ct Cr P) (convex_problem11BaseSet P hCt_conv hCr_conv)
    (isCompact_problem11BaseSet P hCt_comp hCr_comp) (f := _) (g := problem11SepConstraint D)
    (L := L) (L_g := 4) (A := problem11CurvatureOp τ_t τ_r τ_Q) (ε₀ := _)
    (B_g := fun j ↦ problem11SepOp j (τ_g j)) (problem11CurvatureOp_symm τ_t τ_r τ_Q) hε₀
    (inner_problem11CurvatureOp_self_le τ_t τ_r τ_Q) (fun j ↦ problem11SepOp_symm j (τ_g j))
    (fun j ↦ inner_problem11SepOp_self_nonpos j (hτg_nonpos j)) hf_diff hf_lip
    (fun j z _ ↦ differentiableAt_problem11SepConstraint D j z)
    (fun j y _ z _ ↦ norm_gradient_problem11SepConstraint_sub_le D j y z)
    (fun j x _ y _ ↦ problem11SepConstraint_quadOpMinorant_le D (hτg_nonpos j) j x y)
    hτ_pos hτ_le hτ_ns hτ_sq hγ_pos hγ_le hγ_ns hγ_zero hγτ_zero hx0_mem hx0_feas hxHat_mem
    hxHat_feas hx0_meas hxHat_meas hg_meas hg_memLp hg_unbiased
    (fun r ↦ by filter_upwards [hg_var r] with ω hω; convert hω) hx_upd hxHat_max

end Problem11
end
end Papers.arxiv_2308_06720

