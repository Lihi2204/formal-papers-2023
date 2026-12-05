module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Xiaoming Yuan, Hangrui Yue,
"Accelerated primal-dual methods with enlarged step sizes and operator learning for nonsmooth
optimal control problems", arXiv:2307.00296 (v1), https://arxiv.org/abs/2307.00296v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2307_00296.EllipticPDEControl
public import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Concrete 2D Unit-Disk Witnesses and Infinite-Dimensional Counterexamples

Concrete instantiations on the open two-dimensional unit disk
$\Omega = B(0, 1) \subset \mathbb{R}^2$ (`unitDisk2D`) verifying joint non-vacuity of the main
theorems and witnessing on infinite-dimensional $L^2(B(0, 1))$ PDE instances the subtle boundary
conditions and typographical discrepancies documented in `README.md#formalization-notes`, proved
under standard Lean
axioms:

- **Concrete 2D unit-disk domain**: `unitDisk2D`, `isBounded_unitDisk2D`, `nonempty_unitDisk2D`.
- **Joint main-theorem non-vacuity witness**:
  `exists_unitDisk2D_sparseElliptic_enlarged_convergence` exhibits a genuine non-zero weak
  Dirichlet Poisson operator $S = (-\Delta)^{-1}$ on $L^2(B(0, 1))$, sparse
  $L^1 + I_{U_{\mathrm{ad}}}$ regularization ($\alpha = 1, \mu = 1$, $-1 \le u \le 1$ a.e.), and
  enlarged step sizes $r, s > 0$ strictly exceeding the $\frac{4}{3} \cdot \frac{1}{\|S\|^2}$
  convex threshold while guaranteeing unique optimal pair solvability and global strong
  $L^2(B(0, 1))$ convergence of both `pdIter` and `ladmmIter`.
- **Infinite-dimensional PDE counterexamples**:
  - `unitDisk2D_not_ladmmIter_vi_org1_literal` (`PDOL_final_1.tex`, line 377 `\label{VIorg1}`),
  - `unitDisk2D_not_ladmmIter_lam_sub_lamStar_norm_eq_literal` (`PDOL_final_1.tex`, line 630),
  - `exists_unitDisk2D_lpBoxClamp_not_memLp_top` (`PDOL_final_1.tex`, lines 867–869, 883, and
    1202–1203: $a, b \in L^2(B(0, 1))$ with $a < 0 < b$ a.e. such that
    $P_{U_{\mathrm{ad}}}(v) \notin L^\infty(B(0, 1))$).

## Main declarations

- `Papers.arxiv_2307_00296.unitDisk2D`,
  `Papers.arxiv_2307_00296.isBounded_unitDisk2D`,
  `Papers.arxiv_2307_00296.nonempty_unitDisk2D`.
- `Papers.arxiv_2307_00296.exists_unitDisk2D_sparseElliptic_enlarged_convergence`.
- `Papers.arxiv_2307_00296.unitDisk2D_not_ladmmIter_vi_org1_literal`,
  `Papers.arxiv_2307_00296.unitDisk2D_not_ladmmIter_lam_sub_lamStar_norm_eq_literal`,
  `Papers.arxiv_2307_00296.exists_unitDisk2D_lpBoxClamp_not_memLp_top`.

## Source correspondence

Anchored to `PDOL_final_1.tex` (`arXiv:2307.00296v1`):
Section 1.3, Section 2.3 (`\label{VIorg1}`, Theorem 2.7, and line 630),
and Section 4.1.
-/

public section

namespace Papers.arxiv_2307_00296

open Bornology Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Two-Dimensional Unit Disk $B(0, 1) \subset \mathbb{R}^2$ -/

/-- The open unit disk $B(0, 1) \subset \mathbb{R}^2$ as an open domain in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitDisk2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

theorem unitDisk2D_coe :
    (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1 := by rfl

/-- Boundedness of the open unit disk $B(0, 1) \subset \mathbb{R}^2$. -/
theorem isBounded_unitDisk2D :
    IsBounded (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) :=
  Metric.isBounded_ball

/-- Nonemptiness of the open unit disk $B(0, 1) \subset \mathbb{R}^2$. -/
theorem nonempty_unitDisk2D :
    (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨0, Metric.mem_ball_self zero_lt_one⟩

local instance instIsFiniteMeasureUnitDisk2D :
    IsFiniteMeasure (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
  isFiniteMeasure_restrict_of_isBounded isBounded_unitDisk2D

private lemma unitDisk2D_const_bounds_le :
    (Lp.const 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) (-1 : ℝ)) ≤ᵐ[
      volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))]
      Lp.const 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ) := by
  let ν := volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))
  filter_upwards [Lp.coeFn_const 2 ν (-1 : ℝ), Lp.coeFn_const 2 ν (1 : ℝ)] with x ha hb
  rw [ha, hb, Function.const_apply, Function.const_apply]
  norm_num

private lemma norm_const_one_unitDisk2D_pos :
    0 < ‖Lp.const 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)‖ := by
  let ν := volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))
  rw [MeasureTheory.Lp.norm_const' 2 ν (1 : ℝ) (by norm_num) (by simp), norm_one, one_mul]
  have hpos_vol : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hlt_vol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) < ⊤ := measure_ball_lt_top
  have huniv :
      ν.real Set.univ = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal := by
    rw [Measure.real_def, Measure.restrict_apply_univ, unitDisk2D_coe]
  rw [huniv]
  exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos_vol.ne' hlt_vol.ne) _

/-! ### Joint Main-Theorem Non-Vacuity Witness on $B(0, 1) \subset \mathbb{R}^2$ -/

/-- Joint non-vacuity of the sparse Dirichlet Poisson optimal control problem and enlarged-step-size
primal-dual / linearized ADMM global strong convergence theorems on the infinite-dimensional space
$L^2(B(0, 1))$ over the 2D unit disk $B(0, 1) \subset \mathbb{R}^2$: the weak Dirichlet Laplacian
solution operator $S = (-\Delta)^{-1}$ is non-zero, strictly enlarged step sizes $r, s > 0$ exist
with $\frac{4}{3} \cdot \frac{1}{\|S\|^2} < r s < \frac{4 + 2 r}{3} \cdot \frac{1}{\|S\|^2}$, a
unique optimal control–state pair $(u^\star, w^\star) \in L^2(B(0, 1)) \times H^1_0(B(0, 1))$
exists, and both `pdIter` and `ladmmIter` converge strongly in $L^2(B(0, 1))$ from arbitrary
initial iterates. -/
theorem exists_unitDisk2D_sparseElliptic_enlarged_convergence
    (y_d u0 p0 y0 lam0 :
      Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))) :
    let S := dirichletLaplacianSolOp (n := 1) isBounded_unitDisk2D
    let a := Lp.const 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) (-1 : ℝ)
    let b := Lp.const 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)
    let θ := sparseBoxPotential _ (1 : ℝ) a b
    S ≠ 0 ∧
      (∃! p : _ × TauCeti.W1p0 volume unitDisk2D 2,
        IsDirichletPoissonState p.1 p.2 ∧
          IsMinOn (fun q ↦ sparseEllipticObj y_d 1 1 a b q.1 q.2)
            {q | IsDirichletPoissonState q.1 q.2} p) ∧
      ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
        (4 / 3) * (1 / ‖S‖ ^ 2) < r * s ∧
        r * s < ((4 + 2 * (1 : ℝ) * r) / 3) * (1 / ‖S‖ ^ 2) ∧
        (∃! q : _ × _, IsPdSaddlePoint S y_d 1 θ q.1 q.2 ∧
          Tendsto (fun k ↦ (pdIter S y_d 1 θ r s u0 p0 k).1) atTop (𝓝 q.1) ∧
          Tendsto (fun k ↦ (pdIter S y_d 1 θ r s u0 p0 k).2) atTop (𝓝 q.2)) ∧
        (∃! p : _ × _ × _, IsControlSaddlePoint S y_d 1 θ p.1 p.2.1 p.2.2 ∧
          Tendsto (fun k ↦ (ladmmIter S y_d 1 θ r s u0 y0 lam0 k).1) atTop (𝓝 p.1) ∧
          Tendsto (fun k ↦ (ladmmIter S y_d 1 θ r s u0 y0 lam0 k).2.1) atTop (𝓝 p.2.1) ∧
          Tendsto (fun k ↦ (ladmmIter S y_d 1 θ r s u0 y0 lam0 k).2.2) atTop (𝓝 p.2.2)) := by
  intro S a b θ
  have hS_ne : S ≠ 0 := dirichletLaplacianSolOp_ne_zero isBounded_unitDisk2D nonempty_unitDisk2D
  have hab : a ≤ᵐ[volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))] b :=
    unitDisk2D_const_bounds_le
  refine ⟨hS_ne, sparseElliptic_existsUnique_optimal_pair isBounded_unitDisk2D y_d zero_lt_one
    zero_le_one hab, ?_⟩
  obtain ⟨r, hr, s, hs, hcp, henl⟩ := exists_strictly_enlarged_stepSizes hS_ne zero_lt_one
  exact ⟨r, s, hr, hs, hcp, henl,
    sparseElliptic_pdIter_tendsto_strong_div isBounded_unitDisk2D y_d zero_lt_one zero_le_one hab
      hr hs henl u0 p0,
    sparseElliptic_ladmmIter_tendsto_strong_div isBounded_unitDisk2D y_d zero_lt_one zero_le_one
      hab hr hs henl u0 y0 lam0⟩

/-! ### Infinite-Dimensional $L^2(B(0, 1))$ Counterexamples to Source Discrepancies -/

/-- Infinite-dimensional PDE counterexample on $L^2(B(0, 1))$ showing that replacing $y^{k+1}$ by
$y^k$ in the leading term $y^k - y_d - s(S u^k - y^{k+1}) - \lambda^k$ of the $y$-subproblem
variational inequality yields a strictly negative inner product at $k = 0$ for the Dirichlet
Poisson sparse optimal control problem. -/
theorem unitDisk2D_not_ladmmIter_vi_org1_literal :
    let S := dirichletLaplacianSolOp (n := 1) isBounded_unitDisk2D
    let a := Lp.const 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) (-1 : ℝ)
    let b := Lp.const 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)
    let θ := sparseBoxPotential _ (1 : ℝ) a b
    ∃ y_d u0 y0 lam0 y : Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))),
      let cur := ladmmIter S y_d 1 θ 1 1 u0 y0 lam0 0
      let next := ladmmIter S y_d 1 θ 1 1 u0 y0 lam0 1
      ⟪y - next.2.1, cur.2.1 - y_d - (1 : ℝ) • (S cur.1 - next.2.1) - cur.2.2⟫_ℝ < 0 := by
  intro S a b θ
  let y0 := Lp.const 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)
  refine ⟨0, 0, y0, 0, -y0, ?_⟩
  have hy1 : (ladmmIter S 0 1 θ 1 1 0 y0 0 1).2.1 = 0 := by
    rw [ladmmIter_succ, ladmmIter_zero, ladmmYStep_def]
    simp
  have hcur : ladmmIter S 0 1 θ 1 1 0 y0 0 0 = (0, y0, 0) := ladmmIter_zero S 0 1 θ 1 1 0 y0 0
  dsimp only
  rw [hcur, hy1]
  simp only [sub_zero, map_zero, one_smul, inner_neg_left, real_inner_self_eq_norm_sq,
    Left.neg_neg_iff]
  exact sq_pos_of_pos norm_const_one_unitDisk2D_pos

private lemma isControlSaddlePoint_zero_sparseBoxPotential {X : Type*} [MeasurableSpace X]
    {ν : Measure X} (S : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ)
    {a b : Lp ℝ 2 ν} (h0_mem : (0 : Lp ℝ 2 ν) ∈ lpBoxAdmissibleSet ν a b) :
    IsControlSaddlePoint S 0 α (sparseBoxPotential ν μ a b) 0 0 0 := by
  have hθ0 : sparseBoxPotential ν μ a b 0 = 0 := by
    rw [sparseBoxPotential_of_mem μ h0_mem]
    have hint0 : ∫ x, |(0 : Lp ℝ 2 ν) x| ∂ν = 0 := by
      have hae : (fun x ↦ |(0 : Lp ℝ 2 ν) x|) =ᵐ[ν] 0 := by
        filter_upwards [Lp.coeFn_zero ℝ 2 ν] with x hx
        rw [hx, Pi.zero_apply, abs_zero]
      rw [integral_congr_ae hae, Pi.zero_def, integral_zero]
    rw [hint0, mul_zero, EReal.coe_zero]
  have hθ_nonneg (u : Lp ℝ 2 ν) : (0 : EReal) ≤ sparseBoxPotential ν μ a b u := by
    by_cases hu : u ∈ lpBoxAdmissibleSet ν a b
    · rw [sparseBoxPotential_of_mem μ hu, EReal.coe_nonneg]
      exact mul_nonneg hμ (integral_nonneg fun _ ↦ abs_nonneg _)
    · rw [sparseBoxPotential_of_notMem μ hu]
      exact le_top
  rw [isControlSaddlePoint_iff]
  refine ⟨fun lam ↦ ?_, fun u y ↦ ?_⟩
  · rw [admmControlLagrangian_of_feasible S 0 α _ (map_zero S).symm lam,
      admmControlLagrangian_of_feasible S 0 α _ (map_zero S).symm 0]
  · rw [admmControlLagrangian_zero_lam, admmControlLagrangian_zero_lam,
      optimalControlConstrainedObj_def, optimalControlConstrainedObj_def,
      trackingCostEReal_def, trackingCostEReal_def, trackingCost_self, EReal.coe_zero, zero_add,
      controlRegFunctional_def, norm_zero, sq, mul_zero, mul_zero, EReal.coe_zero, zero_add, hθ0]
    refine add_nonneg (EReal.coe_nonneg.2 (trackingCost_nonneg 0 y)) ?_
    rw [controlRegFunctional_def]
    exact add_nonneg (EReal.coe_nonneg.2 (by positivity)) (hθ_nonneg u)

private lemma ne_ladmmIter_lam_sub_lamStar_norm_literal {U Y : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (S : U →L[ℝ] Y) (α : ℝ) (θ : U → EReal) (r : ℝ) {s : ℝ} (hs : 0 < s)
    {y0 : Y} (hy0 : 0 < ‖y0‖) :
    let ad := ladmmIter S 0 α θ r s 0 y0 0
    ‖(ad 0).2.2 - 0‖ ≠ ‖-s • (S (ad 0).1 - (ad 0).2.1) + ((ad 1).2.1 - 0)‖ := by
  intro ad
  have hy1 : (ad 1).2.1 = 0 := by
    dsimp only [ad]; rw [ladmmIter_succ, ladmmIter_zero, ladmmYStep_def]; simp
  have hcur : ad 0 = (0, y0, 0) := ladmmIter_zero S 0 α θ r s 0 y0 0
  rw [hcur, hy1]
  dsimp only
  rw [sub_zero, norm_zero, map_zero, zero_sub, smul_neg, neg_smul, neg_neg, add_zero, norm_smul,
    Real.norm_of_nonneg hs.le]
  exact (mul_pos hs hy0).ne

/-- Infinite-dimensional PDE counterexample on $L^2(B(0, 1))$ showing that under strictly enlarged
step sizes $r, s > 0$ with $r s \|S\|^2 < \frac{4 + 2 r}{3}$ and saddle point
$(u^\star, y^\star, \lambda^\star) = (0, 0, 0)$, the norm $\|\lambda^k - \lambda^\star\|$ differs
at $k = 0$ from $\|-s(S u^k - y^k) + (y^{k+1} - y^\star)\|$ when $y^k$ is written in place of
$y^{k+1}$. -/
theorem unitDisk2D_not_ladmmIter_lam_sub_lamStar_norm_eq_literal :
    let S := dirichletLaplacianSolOp (n := 1) isBounded_unitDisk2D
    let a := Lp.const 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) (-1 : ℝ)
    let b := Lp.const 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)
    let θ := sparseBoxPotential _ (1 : ℝ) a b
    ∃ (r s : ℝ) (u0 y0 lam0 :
        Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))),
      0 < r ∧ 0 < s ∧ r * s * ‖S‖ ^ 2 < (4 + 2 * (1 : ℝ) * r) / 3 ∧
      IsControlSaddlePoint S 0 1 θ 0 0 0 ∧
      let ad := ladmmIter S 0 1 θ r s u0 y0 lam0
      ‖(ad 0).2.2 - 0‖ ≠ ‖-s • (S (ad 0).1 - (ad 0).2.1) + ((ad 1).2.1 - 0)‖ := by
  intro S a b θ
  let ν := volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))
  have hS_ne : S ≠ 0 := dirichletLaplacianSolOp_ne_zero isBounded_unitDisk2D nonempty_unitDisk2D
  obtain ⟨r, hr, s, hs, -, henl⟩ := exists_strictly_enlarged_stepSizes hS_ne zero_lt_one
  have hrs : r * s * ‖S‖ ^ 2 < (4 + 2 * (1 : ℝ) * r) / 3 :=
    (stepSize_mul_lt_of_lt_div hr hs henl).2
  have h0_mem : (0 : Lp ℝ 2 ν) ∈ lpBoxAdmissibleSet ν a b := by
    rw [mem_lpBoxAdmissibleSet_iff]
    filter_upwards [Lp.coeFn_const 2 ν (-1 : ℝ), Lp.coeFn_const 2 ν (1 : ℝ),
      Lp.coeFn_zero ℝ 2 ν] with x ha hb h0
    dsimp only [a, b]
    rw [ha, hb, h0, Function.const_apply, Function.const_apply, Pi.zero_apply]
    norm_num
  have hsad : IsControlSaddlePoint S 0 1 θ 0 0 0 :=
    isControlSaddlePoint_zero_sparseBoxPotential S zero_le_one zero_le_one h0_mem
  exact ⟨r, s, 0, Lp.const 2 ν (1 : ℝ), 0, hr, hs, hrs, hsad,
    ne_ladmmIter_lam_sub_lamStar_norm_literal S 1 θ r hs norm_const_one_unitDisk2D_pos⟩

private lemma measurableSet_dyadicDisk (k : ℕ) :
    MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 2 : ℝ) ^ (k + 1))) :=
  Metric.isOpen_ball.measurableSet

private noncomputable def dyadicDiskIndicator (k : ℕ) :
    Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) :=
  indicatorConstLp 2 (measurableSet_dyadicDisk k) (measure_ne_top _ _) (1 : ℝ)

private lemma dyadicDiskIndicator_def (k : ℕ) :
    dyadicDiskIndicator k =
      indicatorConstLp 2 (measurableSet_dyadicDisk k) (measure_ne_top _ _) (1 : ℝ) := by rfl

private lemma dyadicDisk_subset_unitDisk2D (k : ℕ) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 2 : ℝ) ^ (k + 1)) ⊆
      (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [unitDisk2D_coe]
  refine Metric.ball_subset_ball ?_
  have hle : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_pos k)
  linarith

private lemma dyadicDisk_measureReal_eq (k : ℕ) :
    (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))).real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 2 : ℝ) ^ (k + 1))) =
      ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal := by
  have hr : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  rw [Measure.real_def, Measure.restrict_apply (measurableSet_dyadicDisk k),
    Set.inter_eq_self_of_subset_left (dyadicDisk_subset_unitDisk2D k),
    Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin 2)) hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]

private lemma summable_dyadicDiskIndicator : Summable dyadicDiskIndicator := by
  set V0 : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal
  have hV0 : 0 ≤ V0 := ENNReal.toReal_nonneg
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (f := fun k ↦ ((1 / 2 : ℝ) * Real.sqrt V0) * (1 / 2 : ℝ) ^ k) (fun k ↦ ?_)
    (summable_geometric_two.mul_left _))
  have hle := MeasureTheory.norm_indicatorConstLp_le (p := 2)
    (μ := volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))
    (hs := measurableSet_dyadicDisk k) (hμs := measure_ne_top _ _) (c := (1 : ℝ))
  have hrad : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) * Real.sqrt V0 := by positivity
  have hmeas_sq : (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))).real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 2 : ℝ) ^ (k + 1))) =
      ((1 / 2 : ℝ) ^ (k + 1) * Real.sqrt V0) ^ 2 := by
    rw [dyadicDisk_measureReal_eq k, mul_pow, Real.sq_sqrt hV0]
  have hexp : (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [dyadicDiskIndicator_def]
  calc
    ‖indicatorConstLp 2 (measurableSet_dyadicDisk k) (measure_ne_top _ _) (1 : ℝ)‖ ≤ ‖(1 : ℝ)‖ *
        ((volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))).real
          (Metric.ball 0 ((1 / 2 : ℝ) ^ (k + 1)))) ^ (1 / (2 : ℝ≥0∞).toReal) := hle
    _ = (((1 / 2 : ℝ) ^ (k + 1) * Real.sqrt V0) ^ 2) ^ (1 / 2 : ℝ) := by
      rw [norm_one, one_mul, hmeas_sq, hexp]
    _ = (1 / 2 : ℝ) ^ (k + 1) * Real.sqrt V0 := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hrad]
    _ = ((1 / 2 : ℝ) * Real.sqrt V0) * (1 / 2 : ℝ) ^ k := by rw [pow_succ]; ring

/-- Infinite-dimensional counterexample on $B(0, 1) \subset \mathbb{R}^2$ demonstrating that when
$a, b \in L^2(\Omega)$ satisfy $a < 0 < b$ almost everywhere, the pointwise box-clamping operator
$P_{U_{\mathrm{ad}}}(v) = \max\{a, \min\{v, b\}\}$ need not map $L^2(\Omega)$ into
$L^\infty(\Omega)$ (whereas `lpBoxAdmissibleSet` coincides with the $L^\infty$-restricted set
whenever $a, b \in L^2(\Omega) \cap L^\infty(\Omega)$ by `lpBoxAdmissibleSet_eq_inter_memLp_top`).
-/
theorem exists_unitDisk2D_lpBoxClamp_not_memLp_top :
    let ν := volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))
    ∃ a b v : Lp ℝ 2 ν,
      (∀ᵐ x ∂ν, a x < 0 ∧ 0 < b x) ∧
      ∃ hab : a ≤ᵐ[ν] b, ¬ MemLp (lpBoxClamp hab v) ⊤ ν := by
  intro ν
  let s : Lp ℝ 2 ν := ∑' k, dyadicDiskIndicator k
  have hs_sum : HasSum dyadicDiskIndicator s := summable_dyadicDiskIndicator.hasSum
  have hg_nonneg (k : ℕ) : ∀ᵐ x ∂ν, 0 ≤ dyadicDiskIndicator k x := by
    rw [dyadicDiskIndicator_def]
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_dyadicDisk k)
      (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with x hx
    rw [hx]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hpart_nonneg (N : ℕ) : ∀ᵐ x ∂ν, 0 ≤ (∑ k ∈ Finset.range N, dyadicDiskIndicator k) x := by
    induction N with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℝ 2 ν] with x hx
      rw [hx, Pi.zero_apply]
    | succ m ih =>
      filter_upwards [ih, hg_nonneg m,
        Lp.coeFn_add (∑ k ∈ Finset.range m, dyadicDiskIndicator k) (dyadicDiskIndicator m)]
        with x h1 h2 hadd
      rw [Finset.sum_range_succ, hadd, Pi.add_apply]; linarith
  obtain ⟨φ, -, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hs_sum.tendsto_sum_nat).exists_seq_tendsto_ae
  have hs_nonneg : ∀ᵐ x ∂ν, 0 ≤ s x := by
    filter_upwards [hφ_ae, ae_all_iff.2 fun n ↦ hpart_nonneg (φ n)] with x hlim hge
    exact ge_of_tendsto' hlim hge
  let a : Lp ℝ 2 ν := Lp.const 2 ν (-1 : ℝ)
  let b : Lp ℝ 2 ν := Lp.const 2 ν (1 : ℝ) + s
  have hab_strict : ∀ᵐ x ∂ν, a x < 0 ∧ 0 < b x := by
    filter_upwards [Lp.coeFn_const 2 ν (-1 : ℝ), Lp.coeFn_const 2 ν (1 : ℝ),
      Lp.coeFn_add (Lp.const 2 ν (1 : ℝ)) s, hs_nonneg] with x ha hb1 hadd hsx
    rw [ha, Function.const_apply, hadd, Pi.add_apply, hb1, Function.const_apply]
    exact ⟨by norm_num, by linarith⟩
  have hab : a ≤ᵐ[ν] b := hab_strict.mono fun _ hx ↦ hx.1.le.trans hx.2.le
  refine ⟨a, b, b, hab_strict, hab, fun hb_clamp_top ↦ ?_⟩
  have hb_mem : b ∈ lpBoxAdmissibleSet ν a b :=
    mem_lpBoxAdmissibleSet_iff.2 (hab.mono fun _ hx ↦ ⟨hx, le_rfl⟩)
  rw [lpBoxClamp_eq_self hab hb_mem] at hb_clamp_top
  let B : Lp ℝ ∞ ν := hb_clamp_top.toLp b
  set C : ℝ := ‖B‖
  have hb_le_C : ∀ᵐ x ∂ν, b x ≤ C := by
    filter_upwards [hb_clamp_top.coeFn_toLp, MeasureTheory.Lp.ae_norm_le_norm_top B] with x hEq hle
    have hnorm : ‖b x‖ ≤ C := by rwa [← hEq]
    exact (le_abs_self (b x)).trans (Real.norm_eq_abs (b x) ▸ hnorm)
  let N : ℕ := Nat.floor C + 1
  set BN := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 2 : ℝ) ^ (N + 1))
  have hBN_pos : 0 < ν.real BN := by
    rw [dyadicDisk_measureReal_eq N]
    exact mul_pos (by positivity)
      (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne)
  have hupper : ⟪dyadicDiskIndicator N, b⟫_ℝ ≤ C * ν.real BN := by
    rw [dyadicDiskIndicator_def,
      MeasureTheory.L2.inner_indicatorConstLp_one (measurableSet_dyadicDisk N)
        (measure_ne_top _ _) b]
    have hint_b : IntegrableOn b BN ν := ((Lp.memLp b).integrable one_le_two).integrableOn
    have hint_C : IntegrableOn (fun _ ↦ C) BN ν := integrableOn_const (measure_ne_top ν BN)
    refine (integral_mono_ae hint_b hint_C (ae_restrict_of_ae hb_le_C)).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h1_inner : ⟪dyadicDiskIndicator N, Lp.const 2 ν (1 : ℝ)⟫_ℝ = ν.real BN := by
    rw [dyadicDiskIndicator_def,
      MeasureTheory.L2.inner_indicatorConstLp_one (measurableSet_dyadicDisk N)
        (measure_ne_top _ _)]
    have hconst_ae : ∀ᵐ x ∂ν.restrict BN, (Lp.const 2 ν (1 : ℝ)) x = 1 :=
      ae_restrict_of_ae (Lp.coeFn_const 2 ν (1 : ℝ))
    rw [integral_congr_ae hconst_ae, setIntegral_const, smul_eq_mul, mul_one]
  have hs_inner_sum : HasSum (fun k ↦ ⟪dyadicDiskIndicator N, dyadicDiskIndicator k⟫_ℝ)
      ⟪dyadicDiskIndicator N, s⟫_ℝ := by
    simpa only [innerSL_apply_apply] using hs_sum.mapL (innerSL ℝ (dyadicDiskIndicator N))
  have hterm_nonneg (k : ℕ) : 0 ≤ ⟪dyadicDiskIndicator N, dyadicDiskIndicator k⟫_ℝ := by
    rw [dyadicDiskIndicator_def, dyadicDiskIndicator_def,
      MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
        (measurableSet_dyadicDisk N) (measurableSet_dyadicDisk k)
        (measure_ne_top _ _) (measure_ne_top _ _)]
    exact measureReal_nonneg
  have hterm_eq {k : ℕ} (hk : k ∈ Finset.range (N + 1)) :
      ⟪dyadicDiskIndicator N, dyadicDiskIndicator k⟫_ℝ = ν.real BN := by
    rw [dyadicDiskIndicator_def, dyadicDiskIndicator_def,
      MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
        (measurableSet_dyadicDisk N) (measurableSet_dyadicDisk k)
        (measure_ne_top _ _) (measure_ne_top _ _)]
    have hrad : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num)
        (Nat.succ_le_succ (Finset.mem_range_succ_iff.1 hk))
    rw [Set.inter_eq_self_of_subset_left (Metric.ball_subset_ball hrad)]
  have hs_lower : (N + 1 : ℝ) * ν.real BN ≤ ⟪dyadicDiskIndicator N, s⟫_ℝ := by
    have hsum_le := hs_inner_sum.summable.sum_le_tsum (Finset.range (N + 1))
      fun k _ ↦ hterm_nonneg k
    rw [hs_inner_sum.tsum_eq, Finset.sum_congr rfl fun k hk ↦ hterm_eq hk, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum_le
    exact hsum_le
  have hlower : (N + 2 : ℝ) * ν.real BN ≤ ⟪dyadicDiskIndicator N, b⟫_ℝ := by
    dsimp only [b]
    rw [inner_add_right, h1_inner]
    linarith
  have hN_le_C : (N + 2 : ℝ) ≤ C := le_of_mul_le_mul_right (hlower.trans hupper) hBN_pos
  have hlt : C < (N : ℝ) := by
    dsimp only [N]; push_cast; exact Nat.lt_floor_add_one C
  linarith

end Papers.arxiv_2307_00296
