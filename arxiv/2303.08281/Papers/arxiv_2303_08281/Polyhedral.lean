module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinten A. Graham, Frederic Marazzato,
   Peter R. Wolenski, "A Bisection Method to Solve The Elvis Problem With Convex Bounded
   Velocity Sets", arXiv:2303.08281v1, https://arxiv.org/abs/2303.08281v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08281.Bisection
public import Papers.arxiv_2303_08281.Examples

/-!
# Section 4.2: Polyhedral Velocity Sets, Solution Regions, and Bisection Benchmarks

Formalization of Section 4.2 of Graham–Marazzato–Wolenski (*A bisection method to solve the Elvis
problem with convex bounded velocity sets*, `arXiv:2303.08281`): polyhedral square velocity sets
containing the origin (`unitSquare` and `diamondSquare`, together with the scaled and vertically
shifted family `scaledSquare c`, `shiftedDiamond c q`), the three-region solution structure relative
to $\Pi_\Sigma(\mathbf{x}_1)$ with $\mathbf{x}_0 = (0, -1)^\top$, non-uniqueness and two-step
termination at $y^{\mathrm{ref}} = -1.5$ for $\mathbf{x}_1 = (-2, 1)^\top$, and uniqueness plus
continuous linear $O(2^{-k})$ bisection convergence to $y^{\mathrm{ref}} = 0.5$ for
$\mathbf{x}_1 = (0.5, 1)^\top$.

## Main declarations

- `Papers.arxiv_2303_08281.diamondSquare`,
  `Papers.arxiv_2303_08281.isAdmissibleDynamics_diamondSquare`,
  `Papers.arxiv_2303_08281.gauge_diamondSquare`,
  `Papers.arxiv_2303_08281.not_strictConvex_diamondSquare`.
- `Papers.arxiv_2303_08281.scaledSquare`, `Papers.arxiv_2303_08281.shiftedDiamond`,
  `Papers.arxiv_2303_08281.isAdmissibleDynamics_scaledSquare`,
  `Papers.arxiv_2303_08281.isAdmissibleDynamics_shiftedDiamond`,
  `Papers.arxiv_2303_08281.polyhedralX₀`.
- `Papers.arxiv_2303_08281.polyhedralFamily_region1_iff`,
  `Papers.arxiv_2303_08281.polyhedralFamily_region2_iff`,
  `Papers.arxiv_2303_08281.polyhedralFamily_region3_iff`,
  `Papers.arxiv_2303_08281.polyhedral_region1_iff`,
  `Papers.arxiv_2303_08281.polyhedral_region2_iff`,
  `Papers.arxiv_2303_08281.polyhedral_region3_iff`.
- `Papers.arxiv_2303_08281.polyReg1X₁`,
  `Papers.arxiv_2303_08281.polyReg1_isElvisSolution_ref`,
  `Papers.arxiv_2303_08281.polyReg1_not_unique`,
  `Papers.arxiv_2303_08281.polyReg1_bisection_halts_two_steps`.
- `Papers.arxiv_2303_08281.polyReg2X₁`,
  `Papers.arxiv_2303_08281.polyReg2_existsUnique`,
  `Papers.arxiv_2303_08281.polyReg2_delta_eq_neg_one`,
  `Papers.arxiv_2303_08281.polyReg2_bisectionSeqChosen_eq`,
  `Papers.arxiv_2303_08281.polyReg2_bisectionSeqChosen_continuous_convergence`.

## Source correspondence

- Section 4.2 (`Algorithm.tex:342–363`): polyhedral square velocity sets `unitSquare` and
  `diamondSquare` (`diamondSquare_def`; generalized to `scaledSquare` / `scaledSquare_def` and
  `shiftedDiamond` / `shiftedDiamond_def`), starting point `polyhedralX₀` (`polyhedralX₀_def`),
  three-region solution characterization (`polyhedral_region1_iff`, `polyhedral_region2_iff`,
  `polyhedral_region3_iff`), Region 1 non-uniqueness and two-step halt at `-1.5` for
  `polyReg1X₁` (`polyReg1X₁_def`, `polyReg1_bisection_halts_two_steps`), and Region 2 unique
  solution plus continuous linear convergence to `0.5` for `polyReg2X₁` (`polyReg2X₁_def`,
  `polyReg2_bisectionSeqChosen_continuous_convergence`).
-/

@[expose] public section

open Filter Set
open scoped Pointwise Topology RealInnerProductSpace

namespace Papers.arxiv_2303_08281

/-! ### Private planar norm and seminorm helpers -/

private lemma norm_sq_plane' (v : EuclideanPlane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq v
  rw [Fin.sum_univ_two] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

private lemma norm_plane_eq_sqrt' (v : EuclideanPlane) :
    ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  rw [← norm_sq_plane', Real.sqrt_sq (norm_nonneg _)]

private lemma inner_plane_eq (w u : EuclideanPlane) :
    inner ℝ w u = w 0 * u 0 + w 1 * u 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private noncomputable def diamondSeminorm : Seminorm ℝ EuclideanPlane where
  toFun v := |v 0| + |v 1|
  map_zero' := by simp
  add_le' u v := by
    simp only [PiLp.add_apply]
    linarith [abs_add_le (u 0) (v 0), abs_add_le (u 1) (v 1)]
  neg' v := by simp
  smul' c v := by
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs]
    ring

private lemma diamondSeminorm_apply (v : EuclideanPlane) :
    diamondSeminorm v = |v 0| + |v 1| := rfl

private noncomputable def scaledLinfSeminorm (c : ℝ) (hc : 0 < c) : Seminorm ℝ EuclideanPlane where
  toFun v := max |v 0| |v 1| / c
  map_zero' := by simp
  add_le' u v := by
    simp only [PiLp.add_apply]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hc.le
    rw [max_le_iff]
    exact ⟨(abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)),
      (abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))⟩
  neg' v := by simp
  smul' k v := by
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs,
      ← mul_max_of_nonneg _ _ (abs_nonneg k), mul_div_assoc]

private lemma scaledLinfSeminorm_apply (c : ℝ) (hc : 0 < c) (v : EuclideanPlane) :
    scaledLinfSeminorm c hc v = max |v 0| |v 1| / c := rfl

/-! ### Diamond square velocity set and scaled / shifted square-diamond family -/

/-- Unit diamond ($\ell_1$ square) velocity set
$\{v \in \mathbb{R}^2 \mid |v_0| + |v_1| \le 1\}$. -/
def diamondSquare : Set EuclideanPlane := {v | |v 0| + |v 1| ≤ 1}

/-- Definitional unfolding of `diamondSquare`. -/
theorem diamondSquare_def : diamondSquare = {v : EuclideanPlane | |v 0| + |v 1| ≤ 1} := rfl

/-- Membership criterion for `diamondSquare`. -/
@[simp, grind =]
theorem mem_diamondSquare_iff {v : EuclideanPlane} :
    v ∈ diamondSquare ↔ |v 0| + |v 1| ≤ 1 := Iff.rfl

private lemma diamondSquare_eq_setOf_seminorm :
    diamondSquare = {v | diamondSeminorm v ≤ 1} := by
  ext v
  rw [mem_diamondSquare_iff, Set.mem_ofPred_eq, diamondSeminorm_apply]

/-- `diamondSquare` is an admissible dynamics set in $\mathcal{C}_0$. -/
theorem isAdmissibleDynamics_diamondSquare :
    VariationalAnalysis.IsAdmissibleDynamics diamondSquare := by
  rw [diamondSquare_eq_setOf_seminorm]
  refine VariationalAnalysis.isAdmissibleDynamics_setOf_seminorm_le_one diamondSeminorm
    ⟨1, zero_lt_one, fun v ↦ ?_⟩ ⟨2, zero_lt_two, fun v ↦ ?_⟩
  · rw [one_mul, diamondSeminorm_apply]
    have hsq : ‖v‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
      rw [norm_sq_plane']
      have h0 : v 0 ^ 2 = |v 0| ^ 2 := (sq_abs (v 0)).symm
      have h1 : v 1 ^ 2 = |v 1| ^ 2 := (sq_abs (v 1)).symm
      nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
    exact le_of_sq_le_sq hsq (add_nonneg (abs_nonneg _) (abs_nonneg _))
  · rw [diamondSeminorm_apply, norm_plane_eq_sqrt']
    have ha0 : |v 0| ≤ Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (v 1)])
    have ha1 : |v 1| ≤ Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (v 0)])
    linarith

/-- Explicit Minkowski gauge formula for `diamondSquare`. -/
theorem gauge_diamondSquare (v : EuclideanPlane) :
    gauge diamondSquare v = |v 0| + |v 1| := by
  rw [diamondSquare_eq_setOf_seminorm, VariationalAnalysis.gauge_setOf_seminorm_le_one,
    diamondSeminorm_apply]

/-- `diamondSquare` is not strictly convex. -/
theorem not_strictConvex_diamondSquare : ¬ StrictConvex ℝ diamondSquare := by
  intro hsc
  have hx : (!₂[1, 0] : EuclideanPlane) ∈ diamondSquare := by
    rw [mem_diamondSquare_iff]
    norm_num
  have hy : (!₂[0, 1] : EuclideanPlane) ∈ diamondSquare := by
    rw [mem_diamondSquare_iff]
    norm_num
  have hne : (!₂[1, 0] : EuclideanPlane) ≠ !₂[0, 1] := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanPlane ↦ z 0) h
    norm_num at h0
  have hint : ((1 / 2 : ℝ) • (!₂[1, 0] : EuclideanPlane) +
      (1 / 2 : ℝ) • (!₂[0, 1] : EuclideanPlane)) ∈ interior diamondSquare :=
    hsc hx hy hne (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r, hrpos, hr⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  have hmid : (1 / 2 : ℝ) • (!₂[1, 0] : EuclideanPlane) +
      (1 / 2 : ℝ) • (!₂[0, 1] : EuclideanPlane) = !₂[1 / 2, 1 / 2] := by
    ext i
    fin_cases i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; norm_num
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; norm_num
  rw [hmid] at hr
  have hout : (!₂[1 / 2 + r / 2, 1 / 2] : EuclideanPlane) ∈
      Metric.ball (!₂[1 / 2, 1 / 2] : EuclideanPlane) r := by
    rw [Metric.mem_ball, dist_eq_norm, norm_plane_eq_sqrt']
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 / 2 + r / 2 - 1 / 2) ^ 2 + (1 / 2 - 1 / 2) ^ 2 = (r / 2) ^ 2 by ring,
      Real.sqrt_sq (half_pos hrpos).le]
    exact half_lt_self hrpos
  have hmem := mem_diamondSquare_iff.1 (hr hout)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmem
  have hpos : 0 < 1 / 2 + r / 2 := by linarith
  rw [abs_of_pos hpos, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hmem
  linarith

/-- Axis-aligned scaled square velocity set `[-c, c]^2`. -/
def scaledSquare (c : ℝ) : Set EuclideanPlane := {v | max |v 0| |v 1| ≤ c}

/-- Definitional unfolding of `scaledSquare`. -/
theorem scaledSquare_def (c : ℝ) :
    scaledSquare c = {v : EuclideanPlane | max |v 0| |v 1| ≤ c} := rfl

/-- Membership criterion for `scaledSquare`. -/
@[simp, grind =]
theorem mem_scaledSquare_iff {c : ℝ} {v : EuclideanPlane} :
    v ∈ scaledSquare c ↔ max |v 0| |v 1| ≤ c := Iff.rfl

/-- `scaledSquare 1` coincides with `unitSquare`. -/
theorem scaledSquare_one : scaledSquare 1 = unitSquare := by
  ext v
  simp [mem_scaledSquare_iff, mem_unitSquare_iff]

private lemma scaledSquare_eq_setOf_seminorm {c : ℝ} (hc : 0 < c) :
    scaledSquare c = {v | scaledLinfSeminorm c hc v ≤ 1} := by
  ext v
  rw [mem_scaledSquare_iff, Set.mem_ofPred_eq, scaledLinfSeminorm_apply, div_le_one hc]

/-- `scaledSquare c` is an admissible dynamics set for any `c > 0`. -/
theorem isAdmissibleDynamics_scaledSquare {c : ℝ} (hc : 0 < c) :
    VariationalAnalysis.IsAdmissibleDynamics (scaledSquare c) := by
  rw [scaledSquare_eq_setOf_seminorm hc]
  refine VariationalAnalysis.isAdmissibleDynamics_setOf_seminorm_le_one (scaledLinfSeminorm c hc)
    ⟨1 / (2 * c), by positivity, fun v ↦ ?_⟩ ⟨1 / c, by positivity, fun v ↦ ?_⟩
  · rw [scaledLinfSeminorm_apply, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) hc]
    have hm0 : |v 0| ≤ max |v 0| |v 1| := le_max_left _ _
    have hm1 : |v 1| ≤ max |v 0| |v 1| := le_max_right _ _
    have hsq : ‖v‖ ^ 2 ≤ (2 * max |v 0| |v 1|) ^ 2 := by
      rw [norm_sq_plane']
      have h0 : v 0 ^ 2 ≤ (max |v 0| |v 1|) ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (v 0)]) hm0
      have h1 : v 1 ^ 2 ≤ (max |v 0| |v 1|) ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (v 1)]) hm1
      nlinarith [sq_nonneg (max |v 0| |v 1|)]
    have hle : ‖v‖ ≤ 2 * max |v 0| |v 1| :=
      le_of_sq_le_sq hsq (mul_nonneg zero_le_two (le_trans (abs_nonneg _) hm0))
    calc ‖v‖ * c ≤ (2 * max |v 0| |v 1|) * c := mul_le_mul_of_nonneg_right hle hc.le
      _ = max |v 0| |v 1| * (2 * c) := by ring
  · rw [scaledLinfSeminorm_apply, one_div_mul_eq_div, norm_plane_eq_sqrt']
    refine div_le_div_of_nonneg_right (max_le ?_ ?_) hc.le
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (v 1)])
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (v 0)])

/-- Explicit Minkowski gauge formula for `scaledSquare c` (`c > 0`). -/
theorem gauge_scaledSquare {c : ℝ} (hc : 0 < c) (v : EuclideanPlane) :
    gauge (scaledSquare c) v = max |v 0| |v 1| / c := by
  rw [scaledSquare_eq_setOf_seminorm hc, VariationalAnalysis.gauge_setOf_seminorm_le_one,
    scaledLinfSeminorm_apply]

/-- Vertically shifted diamond velocity set `{v | |v 0| + |v 1 - q| ≤ c - q}` with upper vertex
`(0, c)` and center `(0, q)`. When `c > 0` and `q ≤ 0`, `0 ∈ interior (shiftedDiamond c q)`. -/
def shiftedDiamond (c q : ℝ) : Set EuclideanPlane := {v | |v 0| + |v 1 - q| ≤ c - q}

/-- Definitional unfolding of `shiftedDiamond`. -/
theorem shiftedDiamond_def (c q : ℝ) :
    shiftedDiamond c q = {v : EuclideanPlane | |v 0| + |v 1 - q| ≤ c - q} := rfl

/-- Membership criterion for `shiftedDiamond`. -/
@[simp, grind =]
theorem mem_shiftedDiamond_iff {c q : ℝ} {v : EuclideanPlane} :
    v ∈ shiftedDiamond c q ↔ |v 0| + |v 1 - q| ≤ c - q := Iff.rfl

/-- `shiftedDiamond 1 0` coincides with `diamondSquare`. -/
theorem shiftedDiamond_one_zero : shiftedDiamond 1 0 = diamondSquare := by
  ext v
  simp [mem_shiftedDiamond_iff, mem_diamondSquare_iff]

/-- `shiftedDiamond c q` is an admissible dynamics set in $\mathcal{C}_0$ whenever `0 < c` and
`q ≤ 0`. -/
theorem isAdmissibleDynamics_shiftedDiamond {c q : ℝ} (hc : 0 < c) (hq : q ≤ 0) :
    VariationalAnalysis.IsAdmissibleDynamics (shiftedDiamond c q) := by
  have hcont0 : Continuous (fun v : EuclideanPlane ↦ v 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hcont1 : Continuous (fun v : EuclideanPlane ↦ v 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hcl : IsClosed (shiftedDiamond c q) := by
    rw [shiftedDiamond_def]
    exact isClosed_le (hcont0.abs.add ((hcont1.sub continuous_const).abs)) continuous_const
  have hbdd : Bornology.IsBounded (shiftedDiamond c q) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanPlane)).2
      ⟨2 * (c - 2 * q), fun v hv ↦ ?_⟩
    rw [mem_shiftedDiamond_iff] at hv
    have hv0 : |v 0| ≤ c - 2 * q := by linarith [abs_nonneg (v 1 - q)]
    have hv1 : |v 1| ≤ c - 2 * q := by
      have htri : |v 1| ≤ |v 1 - q| + |q| := by
        simpa [sub_add_cancel] using abs_add_le (v 1 - q) q
      rw [abs_of_nonpos hq] at htri
      linarith [abs_nonneg (v 0)]
    rw [mem_closedBall_zero_iff, norm_plane_eq_sqrt']
    have hsq : v 0 ^ 2 + v 1 ^ 2 ≤ (2 * (c - 2 * q)) ^ 2 := by
      have h0 : v 0 ^ 2 ≤ (c - 2 * q) ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (v 0)]) hv0
      have h1 : v 1 ^ 2 ≤ (c - 2 * q) ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (v 1)]) hv1
      nlinarith [show 0 ≤ c - 2 * q by linarith]
    exact (Real.sqrt_le_left (by linarith)).2 hsq
  have hconv : Convex ℝ (shiftedDiamond c q) := by
    intro u hu v hv a b ha hb hab
    rw [mem_shiftedDiamond_iff] at hu hv ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 : |a * u 0 + b * v 0| ≤ a * |u 0| + b * |v 0| := by
      calc |a * u 0 + b * v 0| ≤ |a * u 0| + |b * v 0| := abs_add_le _ _
        _ = a * |u 0| + b * |v 0| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have h1 : |a * u 1 + b * v 1 - q| ≤ a * |u 1 - q| + b * |v 1 - q| := by
      have hcomb : a * u 1 + b * v 1 - q = a * (u 1 - q) + b * (v 1 - q) := by
        calc a * u 1 + b * v 1 - q = a * u 1 + b * v 1 - (a + b) * q := by rw [hab, one_mul]
          _ = a * (u 1 - q) + b * (v 1 - q) := by ring
      rw [hcomb]
      calc |a * (u 1 - q) + b * (v 1 - q)| ≤ |a * (u 1 - q)| + |b * (v 1 - q)| := abs_add_le _ _
        _ = a * |u 1 - q| + b * |v 1 - q| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith
  have hball : Metric.ball (0 : EuclideanPlane) (c / 2) ⊆ shiftedDiamond c q := by
    intro v hv
    rw [mem_ball_zero_iff] at hv
    have hv0 : |v 0| < c / 2 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v 0).trans_lt hv
    have hv1 : |v 1| < c / 2 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v 1).trans_lt hv
    have htri : |v 1 - q| ≤ |v 1| + |q| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le (v 1) (-q)
    rw [abs_of_nonpos hq] at htri
    rw [mem_shiftedDiamond_iff]
    linarith
  have hint : (0 : EuclideanPlane) ∈ interior (shiftedDiamond c q) :=
    interior_mono hball
      (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self (half_pos hc))
  exact (VariationalAnalysis.isAdmissibleDynamics_iff).2 ⟨hcl, hbdd, hconv, hint⟩

/-- Along the horizontal upper-half-plane slice `(d, 1)`, the gauge of `shiftedDiamond c q`
(`c > 0`, `q ≤ 0`) is independent of the downward shift `q` and equals `(|d| + 1) / c`. -/
theorem gauge_shiftedDiamond_top {c q : ℝ} (hc : 0 < c) (hq : q ≤ 0) (d : ℝ) :
    gauge (shiftedDiamond c q) !₂[d, 1] = (|d| + 1) / c := by
  let t₀ : ℝ := (|d| + 1) / c
  have ht₀ : 0 < t₀ := by positivity
  have hset : {t : ℝ | t ∈ Set.Ioi 0 ∧ t⁻¹ • (!₂[d, 1] : EuclideanPlane) ∈ shiftedDiamond c q} =
      Set.Ici t₀ := by
    ext t
    rw [Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_Ioi]
    constructor
    · rintro ⟨ht, hmem⟩
      rw [mem_shiftedDiamond_iff] at hmem
      have hc0 : (t⁻¹ • (!₂[d, 1] : EuclideanPlane)) 0 = d / t := by
        simp [PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
      have hc1 : (t⁻¹ • (!₂[d, 1] : EuclideanPlane)) 1 = 1 / t := by
        simp [PiLp.smul_apply, smul_eq_mul]
      rw [hc0, hc1, abs_div, abs_of_pos ht] at hmem
      have hpos1 : 0 < 1 / t - q := by
        have : 0 < 1 / t := one_div_pos.2 ht
        linarith
      rw [abs_of_pos hpos1] at hmem
      have hdiv : (|d| + 1) / t ≤ c := by
        calc (|d| + 1) / t = |d| / t + (1 / t - q) + q := by ring
          _ ≤ (c - q) + q := add_le_add_left hmem q
          _ = c := by ring
      exact (div_le_iff₀' hc).2 ((div_le_iff₀ ht).1 hdiv)
    · intro hle
      have ht : 0 < t := lt_of_lt_of_le ht₀ hle
      refine ⟨ht, ?_⟩
      rw [mem_shiftedDiamond_iff]
      have hc0 : (t⁻¹ • (!₂[d, 1] : EuclideanPlane)) 0 = d / t := by
        simp [PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
      have hc1 : (t⁻¹ • (!₂[d, 1] : EuclideanPlane)) 1 = 1 / t := by
        simp [PiLp.smul_apply, smul_eq_mul]
      rw [hc0, hc1, abs_div, abs_of_pos ht]
      have hpos1 : 0 < 1 / t - q := by
        have : 0 < 1 / t := one_div_pos.2 ht
        linarith
      rw [abs_of_pos hpos1]
      have hdiv : (|d| + 1) / t ≤ c := (div_le_iff₀ ht).2 ((div_le_iff₀' hc).1 hle)
      calc |d| / t + (1 / t - q) = (|d| + 1) / t - q := by ring
        _ ≤ c - q := sub_le_sub_right hdiv q
  rw [gauge_def', hset, csInf_Ici]

/-- Starting point $\mathbf{x}_0 = (0, -1)^\top$ for the polyhedral velocity test cases. -/
def polyhedralX₀ : EuclideanPlane := !₂[0, -1]

/-- Definitional unfolding of `polyhedralX₀`. -/
theorem polyhedralX₀_def : polyhedralX₀ = !₂[0, -1] := rfl

/-- `polyhedralX₀` lies in `lowerHalfPlane`. -/
theorem polyhedralX₀_mem_lowerHalfPlane : polyhedralX₀ ∈ lowerHalfPlane := by
  rw [mem_lowerHalfPlane_iff, polyhedralX₀_def]
  norm_num

/-! ### Explicit 1D objective and three solution regions -/

/-- Closed-form 1D Elvis objective for the scaled/shifted square-diamond family
`(scaledSquare c, shiftedDiamond c q)` with `x₀ = (0, -1)` and `x₁ = (a, 1)`. -/
theorem elvisObj1D_polyhedralFamily_eq {c q : ℝ} (hc : 0 < c) (hq : q ≤ 0) (a y : ℝ) :
    elvisObj1D (scaledSquare c) (shiftedDiamond c q) polyhedralX₀ !₂[a, 1] y =
      (max |y| 1 + |y - a| + 1) / c := by
  rw [elvisObj1D_eq, polyhedralX₀_def]
  have hv0 : xAxisPoint y - (!₂[0, -1] : EuclideanPlane) = !₂[y, 1] := by
    ext i; fin_cases i <;> simp
  have hv1 : (!₂[a, 1] : EuclideanPlane) - xAxisPoint y = !₂[a - y, 1] := by
    ext i; fin_cases i <;> simp
  rw [hv0, hv1, gauge_scaledSquare hc, gauge_shiftedDiamond_top hc hq]
  have hm0 : (!₂[y, 1] : EuclideanPlane) 0 = y := rfl
  have hm1 : (!₂[y, 1] : EuclideanPlane) 1 = 1 := rfl
  rw [hm0, hm1, abs_one, abs_sub_comm a y]
  ring

/-- Closed-form 1D Elvis objective for `(unitSquare, diamondSquare)` with `x₀ = (0, -1)` and any
target `x₁ : EuclideanPlane` satisfying `x₁ 1 = 1`. -/
theorem polyhedral_elvisObj1D_eq {x₁ : EuclideanPlane} (hx₁ : x₁ 1 = 1) (y : ℝ) :
    elvisObj1D unitSquare diamondSquare polyhedralX₀ x₁ y =
      max |y| 1 + |y - xAxisProj x₁| + 1 := by
  have hx₁_eq : x₁ = !₂[xAxisProj x₁, 1] := by
    ext i
    fin_cases i
    · simp [xAxisProj_apply]
    · simp [hx₁]
  conv_lhs => rw [hx₁_eq]
  rw [← scaledSquare_one, ← shiftedDiamond_one_zero,
    elvisObj1D_polyhedralFamily_eq zero_lt_one le_rfl, div_one]

private lemma polyhedral_1D_min_region1 (a y : ℝ) :
    1 - a ≤ max |y| 1 + |y - a| + 1 ∧
      (max |y| 1 + |y - a| + 1 = 1 - a ↔ y ∈ Set.Icc a (-1)) := by
  have h1 : -y ≤ max |y| 1 := (neg_le_abs y).trans (le_max_left _ _)
  have h2 : 1 ≤ max |y| 1 := le_max_right _ _
  have h3 : y - a ≤ |y - a| := le_abs_self (y - a)
  have h4 : a - y ≤ |y - a| := by simpa [abs_sub_comm] using le_abs_self (a - y)
  refine ⟨by linarith, ⟨fun heq ↦ ⟨by linarith, by linarith⟩, fun hy ↦ ?_⟩⟩
  have hya : |y - a| = y - a := abs_of_nonneg (sub_nonneg.2 hy.1)
  have hy1 : |y| = -y := abs_of_nonpos (by linarith [hy.2])
  have hmax : max |y| 1 = -y := by
    rw [hy1]
    exact max_eq_left (by linarith [hy.2])
  linarith

private lemma polyhedral_1D_min_region2 {a : ℝ} (ha : -1 ≤ a) (ha' : a ≤ 1) (y : ℝ) :
    2 ≤ max |y| 1 + |y - a| + 1 ∧
      (max |y| 1 + |y - a| + 1 = 2 ↔ y = a) := by
  have h1 : 1 ≤ max |y| 1 := le_max_right _ _
  have h2 : 0 ≤ |y - a| := abs_nonneg _
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hy ↦ ?_⟩⟩
  · have habs : |y - a| = 0 := by linarith
    exact sub_eq_zero.1 (abs_eq_zero.1 habs)
  · subst hy
    have hmax : max |y| 1 = 1 := max_eq_right (abs_le.2 ⟨ha, ha'⟩)
    rw [hmax, sub_self, abs_zero]
    norm_num

private lemma polyhedral_1D_min_region3 (a y : ℝ) :
    1 + a ≤ max |y| 1 + |y - a| + 1 ∧
      (max |y| 1 + |y - a| + 1 = 1 + a ↔ y ∈ Set.Icc 1 a) := by
  have h1 : y ≤ max |y| 1 := (le_abs_self y).trans (le_max_left _ _)
  have h2 : 1 ≤ max |y| 1 := le_max_right _ _
  have h3 : a - y ≤ |y - a| := by simpa [abs_sub_comm] using le_abs_self (a - y)
  have h4 : y - a ≤ |y - a| := le_abs_self (y - a)
  refine ⟨by linarith, ⟨fun heq ↦ ⟨by linarith, by linarith⟩, fun hy ↦ ?_⟩⟩
  have hya : |y - a| = a - y := by
    rw [abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.2 hy.2)
  have hy1 : |y| = y := abs_of_nonneg (by linarith [hy.1])
  have hmax : max |y| 1 = y := by
    rw [hy1]
    exact max_eq_left hy.1
  linarith

/-- **Region 1 (family)**: when `a < -1`, the exact solution set for `(scaledSquare c,
shiftedDiamond c q)` with `x₀ = (0, -1)` and `x₁ = (a, 1)` is `[a, -1] × {0}`. -/
theorem polyhedralFamily_region1_iff {c q a : ℝ} (hc : 0 < c) (hq : q ≤ 0) (ha : a < -1)
    (z : EuclideanPlane) :
    IsElvisSolution (scaledSquare c) (shiftedDiamond c q) xAxisInterface polyhedralX₀
        !₂[a, 1] z ↔
      z ∈ xAxisInterface ∧ z 0 ∈ Set.Icc a (-1) := by
  rw [isElvisSolution_iff_isMinOn_elvisObj1D]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hmin
    have hle : elvisObj1D (scaledSquare c) (shiftedDiamond c q) polyhedralX₀ !₂[a, 1]
          (xAxisProj z) ≤
        elvisObj1D (scaledSquare c) (shiftedDiamond c q) polyhedralX₀ !₂[a, 1] a :=
      hmin (mem_univ a)
    rw [elvisObj1D_polyhedralFamily_eq hc hq, elvisObj1D_polyhedralFamily_eq hc hq] at hle
    have hval := (polyhedral_1D_min_region1 a a).2.2 (left_mem_Icc.2 ha.le)
    rw [hval] at hle
    have hmul : max |xAxisProj z| 1 + |xAxisProj z - a| + 1 ≤ 1 - a :=
      (div_le_div_iff_of_pos_right hc).1 hle
    have hge := (polyhedral_1D_min_region1 a (xAxisProj z)).1
    exact (polyhedral_1D_min_region1 a (xAxisProj z)).2.1 (le_antisymm hmul hge)
  · intro hz t _
    change elvisObj1D (scaledSquare c) (shiftedDiamond c q) polyhedralX₀ !₂[a, 1] (xAxisProj z) ≤
      elvisObj1D (scaledSquare c) (shiftedDiamond c q) polyhedralX₀ !₂[a, 1] t
    rw [elvisObj1D_polyhedralFamily_eq hc hq, elvisObj1D_polyhedralFamily_eq hc hq]
    have hval := (polyhedral_1D_min_region1 a (xAxisProj z)).2.2 hz
    rw [hval]
    exact div_le_div_of_nonneg_right (polyhedral_1D_min_region1 a t).1 hc.le

/-- **Region 1 non-uniqueness (family)**: when `a < -1`, `(scaledSquare c, shiftedDiamond c q)`
admits two distinct Elvis solutions `xAxisPoint a` and `xAxisPoint (-1)`. -/
theorem polyhedralFamily_region1_nonunique {c q a : ℝ} (hc : 0 < c) (hq : q ≤ 0) (ha : a < -1) :
    ∃ y₁ y₂ : EuclideanPlane,
      IsElvisSolution (scaledSquare c) (shiftedDiamond c q) xAxisInterface polyhedralX₀
        !₂[a, 1] y₁ ∧
      IsElvisSolution (scaledSquare c) (shiftedDiamond c q) xAxisInterface polyhedralX₀
        !₂[a, 1] y₂ ∧
      y₁ ≠ y₂ := by
  refine ⟨xAxisPoint a, xAxisPoint (-1), ?_, ?_, fun h ↦ ?_⟩
  · rw [polyhedralFamily_region1_iff hc hq ha]
    exact ⟨xAxisPoint_mem_xAxisInterface a, by simp [ha.le]⟩
  · rw [polyhedralFamily_region1_iff hc hq ha]
    exact ⟨xAxisPoint_mem_xAxisInterface (-1), by simp [ha.le]⟩
  · have h0 := congrArg (fun z : EuclideanPlane ↦ z 0) h
    simp only [xAxisPoint_apply_zero] at h0
    linarith

/-- **Region 2 (family)**: when `-1 ≤ a ≤ 1`, `xAxisPoint a = (a, 0)` is the unique Elvis
solution for `(scaledSquare c, shiftedDiamond c q)` with `x₀ = (0, -1)` and `x₁ = (a, 1)`. -/
theorem polyhedralFamily_region2_iff {c q a : ℝ} (hc : 0 < c) (hq : q ≤ 0)
    (ha : -1 ≤ a) (ha' : a ≤ 1) (z : EuclideanPlane) :
    IsElvisSolution (scaledSquare c) (shiftedDiamond c q) xAxisInterface polyhedralX₀
        !₂[a, 1] z ↔
      z = xAxisPoint a := by
  rw [isElvisSolution_iff_isMinOn_elvisObj1D]
  constructor
  · rintro ⟨hzI, hmin⟩
    have hle : elvisObj1D (scaledSquare c) (shiftedDiamond c q) polyhedralX₀ !₂[a, 1]
          (xAxisProj z) ≤
        elvisObj1D (scaledSquare c) (shiftedDiamond c q) polyhedralX₀ !₂[a, 1] a :=
      hmin (mem_univ a)
    rw [elvisObj1D_polyhedralFamily_eq hc hq, elvisObj1D_polyhedralFamily_eq hc hq] at hle
    have hval := (polyhedral_1D_min_region2 ha ha' a).2.2 rfl
    rw [hval] at hle
    have hmul : max |xAxisProj z| 1 + |xAxisProj z - a| + 1 ≤ 2 :=
      (div_le_div_iff_of_pos_right hc).1 hle
    have hge := (polyhedral_1D_min_region2 ha ha' (xAxisProj z)).1
    have hproj : xAxisProj z = a :=
      (polyhedral_1D_min_region2 ha ha' (xAxisProj z)).2.1 (le_antisymm hmul hge)
    rw [← xAxisPoint_xAxisProj_of_mem hzI, hproj]
  · intro hz
    subst hz
    refine ⟨xAxisPoint_mem_xAxisInterface a, fun t _ ↦ ?_⟩
    change elvisObj1D (scaledSquare c) (shiftedDiamond c q) polyhedralX₀ !₂[a, 1]
        (xAxisProj (xAxisPoint a)) ≤
      elvisObj1D (scaledSquare c) (shiftedDiamond c q) polyhedralX₀ !₂[a, 1] t
    rw [elvisObj1D_polyhedralFamily_eq hc hq, elvisObj1D_polyhedralFamily_eq hc hq,
      xAxisProj_xAxisPoint, (polyhedral_1D_min_region2 ha ha' a).2.2 rfl]
    exact div_le_div_of_nonneg_right (polyhedral_1D_min_region2 ha ha' t).1 hc.le

/-- **Region 2 uniqueness (family)**: when `-1 ≤ a ≤ 1`, there exists a unique solution to `(P)`
for `(scaledSquare c, shiftedDiamond c q)`. -/
theorem existsUnique_polyhedralFamily_region2 {c q a : ℝ} (hc : 0 < c) (hq : q ≤ 0)
    (ha : -1 ≤ a) (ha' : a ≤ 1) :
    ∃! z : EuclideanPlane,
      IsElvisSolution (scaledSquare c) (shiftedDiamond c q) xAxisInterface polyhedralX₀
        !₂[a, 1] z :=
  ⟨xAxisPoint a, (polyhedralFamily_region2_iff hc hq ha ha' _).2 rfl,
    fun z hz ↦ (polyhedralFamily_region2_iff hc hq ha ha' z).1 hz⟩

/-- **Region 3 (family)**: when `1 < a`, the exact solution set for `(scaledSquare c,
shiftedDiamond c q)` with `x₀ = (0, -1)` and `x₁ = (a, 1)` is `[1, a] × {0}`. -/
theorem polyhedralFamily_region3_iff {c q a : ℝ} (hc : 0 < c) (hq : q ≤ 0) (ha : 1 < a)
    (z : EuclideanPlane) :
    IsElvisSolution (scaledSquare c) (shiftedDiamond c q) xAxisInterface polyhedralX₀
        !₂[a, 1] z ↔
      z ∈ xAxisInterface ∧ z 0 ∈ Set.Icc 1 a := by
  rw [isElvisSolution_iff_isMinOn_elvisObj1D]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hmin
    have hle : elvisObj1D (scaledSquare c) (shiftedDiamond c q) polyhedralX₀ !₂[a, 1]
          (xAxisProj z) ≤
        elvisObj1D (scaledSquare c) (shiftedDiamond c q) polyhedralX₀ !₂[a, 1] 1 :=
      hmin (mem_univ 1)
    rw [elvisObj1D_polyhedralFamily_eq hc hq, elvisObj1D_polyhedralFamily_eq hc hq] at hle
    have hval := (polyhedral_1D_min_region3 a 1).2.2 (left_mem_Icc.2 ha.le)
    rw [hval] at hle
    have hmul : max |xAxisProj z| 1 + |xAxisProj z - a| + 1 ≤ 1 + a :=
      (div_le_div_iff_of_pos_right hc).1 hle
    have hge := (polyhedral_1D_min_region3 a (xAxisProj z)).1
    exact (polyhedral_1D_min_region3 a (xAxisProj z)).2.1 (le_antisymm hmul hge)
  · intro hz t _
    change elvisObj1D (scaledSquare c) (shiftedDiamond c q) polyhedralX₀ !₂[a, 1] (xAxisProj z) ≤
      elvisObj1D (scaledSquare c) (shiftedDiamond c q) polyhedralX₀ !₂[a, 1] t
    rw [elvisObj1D_polyhedralFamily_eq hc hq, elvisObj1D_polyhedralFamily_eq hc hq]
    have hval := (polyhedral_1D_min_region3 a (xAxisProj z)).2.2 hz
    rw [hval]
    exact div_le_div_of_nonneg_right (polyhedral_1D_min_region3 a t).1 hc.le

/-- **Region 3 non-uniqueness (family)**: when `1 < a`, `(scaledSquare c, shiftedDiamond c q)`
admits two distinct Elvis solutions `xAxisPoint 1` and `xAxisPoint a`. -/
theorem polyhedralFamily_region3_nonunique {c q a : ℝ} (hc : 0 < c) (hq : q ≤ 0) (ha : 1 < a) :
    ∃ y₁ y₂ : EuclideanPlane,
      IsElvisSolution (scaledSquare c) (shiftedDiamond c q) xAxisInterface polyhedralX₀
        !₂[a, 1] y₁ ∧
      IsElvisSolution (scaledSquare c) (shiftedDiamond c q) xAxisInterface polyhedralX₀
        !₂[a, 1] y₂ ∧
      y₁ ≠ y₂ := by
  refine ⟨xAxisPoint 1, xAxisPoint a, ?_, ?_, fun h ↦ ?_⟩
  · rw [polyhedralFamily_region3_iff hc hq ha]
    exact ⟨xAxisPoint_mem_xAxisInterface 1, by simp [ha.le]⟩
  · rw [polyhedralFamily_region3_iff hc hq ha]
    exact ⟨xAxisPoint_mem_xAxisInterface a, by simp [ha.le]⟩
  · have h0 := congrArg (fun z : EuclideanPlane ↦ z 0) h
    simp only [xAxisPoint_apply_zero] at h0
    linarith

/-- **Region 1** (`Π_Σ(x₁) < -1`): for `F₀ = unitSquare`, `F₁ = diamondSquare`, `x₀ = (0, -1)`,
and `x₁` with `x₁ 1 = 1` and `xAxisProj x₁ < -1`, the exact solution set is
`[xAxisProj x₁, -1] × {0}`. -/
theorem polyhedral_region1_iff {x₁ : EuclideanPlane} (hx₁ : x₁ 1 = 1) (hreg : xAxisProj x₁ < -1)
    (z : EuclideanPlane) :
    IsElvisSolution unitSquare diamondSquare xAxisInterface polyhedralX₀ x₁ z ↔
      z ∈ xAxisInterface ∧ z 0 ∈ Set.Icc (xAxisProj x₁) (-1) := by
  have hx₁_eq : x₁ = !₂[xAxisProj x₁, 1] := by
    ext i; fin_cases i <;> simp [xAxisProj_apply, hx₁]
  conv_lhs => rw [hx₁_eq]
  rw [← scaledSquare_one, ← shiftedDiamond_one_zero]
  exact polyhedralFamily_region1_iff zero_lt_one le_rfl hreg z

/-- **Region 1 non-uniqueness**: whenever `x₁ 1 = 1` and `xAxisProj x₁ < -1`, there are at least
two distinct Elvis solutions. -/
theorem polyhedral_region1_nonunique {x₁ : EuclideanPlane} (hx₁ : x₁ 1 = 1)
    (hreg : xAxisProj x₁ < -1) :
    ∃ y₁ y₂ : EuclideanPlane,
      IsElvisSolution unitSquare diamondSquare xAxisInterface polyhedralX₀ x₁ y₁ ∧
      IsElvisSolution unitSquare diamondSquare xAxisInterface polyhedralX₀ x₁ y₂ ∧
      y₁ ≠ y₂ := by
  have hx₁_eq : x₁ = !₂[xAxisProj x₁, 1] := by
    ext i; fin_cases i <;> simp [xAxisProj_apply, hx₁]
  rw [hx₁_eq, ← scaledSquare_one, ← shiftedDiamond_one_zero]
  exact polyhedralFamily_region1_nonunique zero_lt_one le_rfl hreg

/-- **Region 2** (`-1 ≤ Π_Σ(x₁) ≤ 1`): for `F₀ = unitSquare`, `F₁ = diamondSquare`,
`x₀ = (0, -1)`, and `x₁` with `x₁ 1 = 1`, `-1 ≤ xAxisProj x₁ ≤ 1`, `xAxisPoint (xAxisProj x₁)`
is the unique Elvis solution. -/
theorem polyhedral_region2_iff {x₁ : EuclideanPlane} (hx₁ : x₁ 1 = 1)
    (hlo : -1 ≤ xAxisProj x₁) (hhi : xAxisProj x₁ ≤ 1) (z : EuclideanPlane) :
    IsElvisSolution unitSquare diamondSquare xAxisInterface polyhedralX₀ x₁ z ↔
      z = xAxisPoint (xAxisProj x₁) := by
  have hx₁_eq : x₁ = !₂[xAxisProj x₁, 1] := by
    ext i; fin_cases i <;> simp [xAxisProj_apply, hx₁]
  conv_lhs => rw [hx₁_eq]
  rw [← scaledSquare_one, ← shiftedDiamond_one_zero]
  exact polyhedralFamily_region2_iff zero_lt_one le_rfl hlo hhi z

/-- **Region 3** (`1 < Π_Σ(x₁)`): for `F₀ = unitSquare`, `F₁ = diamondSquare`, `x₀ = (0, -1)`,
and `x₁` with `x₁ 1 = 1` and `1 < xAxisProj x₁`, the exact solution set is
`[1, xAxisProj x₁] × {0}`. -/
theorem polyhedral_region3_iff {x₁ : EuclideanPlane} (hx₁ : x₁ 1 = 1) (hreg : 1 < xAxisProj x₁)
    (z : EuclideanPlane) :
    IsElvisSolution unitSquare diamondSquare xAxisInterface polyhedralX₀ x₁ z ↔
      z ∈ xAxisInterface ∧ z 0 ∈ Set.Icc 1 (xAxisProj x₁) := by
  have hx₁_eq : x₁ = !₂[xAxisProj x₁, 1] := by
    ext i; fin_cases i <;> simp [xAxisProj_apply, hx₁]
  conv_lhs => rw [hx₁_eq]
  rw [← scaledSquare_one, ← shiftedDiamond_one_zero]
  exact polyhedralFamily_region3_iff zero_lt_one le_rfl hreg z

/-- **Region 3 non-uniqueness**: whenever `x₁ 1 = 1` and `1 < xAxisProj x₁`, there are at least
two distinct Elvis solutions. -/
theorem polyhedral_region3_nonunique {x₁ : EuclideanPlane} (hx₁ : x₁ 1 = 1)
    (hreg : 1 < xAxisProj x₁) :
    ∃ y₁ y₂ : EuclideanPlane,
      IsElvisSolution unitSquare diamondSquare xAxisInterface polyhedralX₀ x₁ y₁ ∧
      IsElvisSolution unitSquare diamondSquare xAxisInterface polyhedralX₀ x₁ y₂ ∧
      y₁ ≠ y₂ := by
  have hx₁_eq : x₁ = !₂[xAxisProj x₁, 1] := by
    ext i; fin_cases i <;> simp [xAxisProj_apply, hx₁]
  rw [hx₁_eq, ← scaledSquare_one, ← shiftedDiamond_one_zero]
  exact polyhedralFamily_region3_nonunique zero_lt_one le_rfl hreg

/-! ### Benchmark 1 (Region 1): `x₁ = (-2, 1)`, two-step halt at `y^ref = -1.5` -/

/-- Region 1 target point $\mathbf{x}_1 = (-2, 1)^\top$. -/
def polyReg1X₁ : EuclideanPlane := !₂[-2, 1]

/-- Definitional unfolding of `polyReg1X₁`. -/
theorem polyReg1X₁_def : polyReg1X₁ = !₂[-2, 1] := rfl

/-- `polyReg1X₁` lies in `upperHalfPlane`. -/
theorem polyReg1X₁_mem_upperHalfPlane : polyReg1X₁ ∈ upperHalfPlane := by
  rw [mem_upperHalfPlane_iff, polyReg1X₁_def]
  norm_num

/-- Exact characterization of the Region 1 solutions for `x₁ = (-2, 1)`: all points `(t, 0)` with
`t ∈ [-2, -1]`. -/
theorem polyReg1_isElvisSolution_iff (z : EuclideanPlane) :
    IsElvisSolution unitSquare diamondSquare xAxisInterface polyhedralX₀ polyReg1X₁ z ↔
      z ∈ xAxisInterface ∧ z 0 ∈ Set.Icc (-2 : ℝ) (-1) := by
  have hx1 : polyReg1X₁ 1 = 1 := rfl
  have hp : xAxisProj polyReg1X₁ = -2 := by simp [xAxisProj_apply, polyReg1X₁_def]
  have h := polyhedral_region1_iff hx1 (by rw [hp]; norm_num) z
  rwa [hp] at h

/-- The reference point `y^ref = (-1.5, 0)` solves `(P)` for `x₁ = (-2, 1)`. -/
theorem polyReg1_isElvisSolution_ref :
    IsElvisSolution unitSquare diamondSquare xAxisInterface polyhedralX₀ polyReg1X₁
      (xAxisPoint (-3 / 2)) := by
  rw [polyReg1_isElvisSolution_iff]
  refine ⟨xAxisPoint_mem_xAxisInterface _, ?_⟩
  rw [xAxisPoint_apply_zero]
  norm_num

/-- Non-uniqueness for `x₁ = (-2, 1)`: `(-2, 0)` and `(-1, 0)` are distinct solutions. -/
theorem polyReg1_not_unique :
    ∃ y₁ y₂ : EuclideanPlane,
      IsElvisSolution unitSquare diamondSquare xAxisInterface polyhedralX₀ polyReg1X₁ y₁ ∧
      IsElvisSolution unitSquare diamondSquare xAxisInterface polyhedralX₀ polyReg1X₁ y₂ ∧
      y₁ ≠ y₂ :=
  polyhedral_region1_nonunique (x₁ := polyReg1X₁) rfl
    (by rw [xAxisProj_apply, polyReg1X₁_def]; norm_num)

private lemma dual_unitSquare_polar_and_normal (w v : EuclideanPlane)
    (hw : |w 0| + |w 1| = 1) (hv : v ∈ unitSquare) (hwv : inner ℝ w v = 1) :
    let ζ := InnerProductSpace.toDual ℝ EuclideanPlane w
    ζ ∈ VariationalAnalysis.dualNormalCone unitSquare v ∧
      gauge (VariationalAnalysis.oneSidedPolar unitSquare) ζ = 1 := by
  intro ζ
  have hpol : ζ ∈ VariationalAnalysis.oneSidedPolar unitSquare := by
    rw [VariationalAnalysis.mem_oneSidedPolar_iff]
    intro u hu
    rw [mem_unitSquare_iff, max_le_iff] at hu
    change inner ℝ w u ≤ 1
    rw [inner_plane_eq]
    calc w 0 * u 0 + w 1 * u 1 ≤ |w 0| * |u 0| + |w 1| * |u 1| :=
          add_le_add (le_trans (le_abs_self _) (by rw [abs_mul]))
            (le_trans (le_abs_self _) (by rw [abs_mul]))
      _ ≤ |w 0| * 1 + |w 1| * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hu.1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _))
      _ = 1 := by linarith
  have hN : ζ ∈ VariationalAnalysis.dualNormalCone unitSquare v := by
    rw [VariationalAnalysis.mem_dualNormalCone_iff]
    refine ⟨hv, fun u hu ↦ ?_⟩
    rw [map_sub]
    have h1 : ζ u ≤ 1 := VariationalAnalysis.mem_oneSidedPolar_iff.1 hpol u hu
    have h2 : ζ v = 1 := by
      change inner ℝ w v = 1
      exact hwv
    linarith
  have hsup : VariationalAnalysis.realSupportFun unitSquare ζ = 1 := by
    have hle1 : VariationalAnalysis.realSupportFun unitSquare ζ ≤ 1 :=
      (VariationalAnalysis.mem_oneSidedPolar_iff_realSupportFun_le_one
        ⟨0, interior_subset isAdmissibleDynamics_unitSquare.2.2.2⟩
        isAdmissibleDynamics_unitSquare.2.1).1 hpol
    have hbdd : BddAbove ((fun x : EuclideanPlane ↦ ζ x) '' unitSquare) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact VariationalAnalysis.mem_oneSidedPolar_iff.1 hpol u hu
    have h1le : 1 ≤ VariationalAnalysis.realSupportFun unitSquare ζ := by
      rw [VariationalAnalysis.realSupportFun_def]
      calc (1 : ℝ) = ζ v := by change (1 : ℝ) = inner ℝ w v; exact hwv.symm
        _ ≤ sSup ((fun x : EuclideanPlane ↦ ζ x) '' unitSquare) := le_csSup hbdd ⟨v, hv, rfl⟩
    exact le_antisymm hle1 h1le
  refine ⟨hN, ?_⟩
  rw [VariationalAnalysis.gauge_oneSidedPolar_eq_realSupportFun isAdmissibleDynamics_unitSquare,
    hsup]

private lemma dual_diamondSquare_polar_and_normal (w v : EuclideanPlane)
    (hw : max |w 0| |w 1| = 1) (hv : v ∈ diamondSquare) (hwv : inner ℝ w v = 1) :
    let ζ := InnerProductSpace.toDual ℝ EuclideanPlane w
    ζ ∈ VariationalAnalysis.dualNormalCone diamondSquare v ∧
      gauge (VariationalAnalysis.oneSidedPolar diamondSquare) ζ = 1 := by
  intro ζ
  have hpol : ζ ∈ VariationalAnalysis.oneSidedPolar diamondSquare := by
    rw [VariationalAnalysis.mem_oneSidedPolar_iff]
    intro u hu
    rw [mem_diamondSquare_iff] at hu
    change inner ℝ w u ≤ 1
    rw [inner_plane_eq]
    have hm0 : |w 0| ≤ 1 := hw ▸ le_max_left _ _
    have hm1 : |w 1| ≤ 1 := hw ▸ le_max_right _ _
    calc w 0 * u 0 + w 1 * u 1 ≤ |w 0| * |u 0| + |w 1| * |u 1| :=
          add_le_add (le_trans (le_abs_self _) (by rw [abs_mul]))
            (le_trans (le_abs_self _) (by rw [abs_mul]))
      _ ≤ 1 * |u 0| + 1 * |u 1| :=
          add_le_add (mul_le_mul_of_nonneg_right hm0 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hm1 (abs_nonneg _))
      _ = |u 0| + |u 1| := by ring
      _ ≤ 1 := hu
  have hN : ζ ∈ VariationalAnalysis.dualNormalCone diamondSquare v := by
    rw [VariationalAnalysis.mem_dualNormalCone_iff]
    refine ⟨hv, fun u hu ↦ ?_⟩
    rw [map_sub]
    have h1 : ζ u ≤ 1 := VariationalAnalysis.mem_oneSidedPolar_iff.1 hpol u hu
    have h2 : ζ v = 1 := by
      change inner ℝ w v = 1
      exact hwv
    linarith
  have hsup : VariationalAnalysis.realSupportFun diamondSquare ζ = 1 := by
    have hle1 : VariationalAnalysis.realSupportFun diamondSquare ζ ≤ 1 :=
      (VariationalAnalysis.mem_oneSidedPolar_iff_realSupportFun_le_one
        ⟨0, interior_subset isAdmissibleDynamics_diamondSquare.2.2.2⟩
        isAdmissibleDynamics_diamondSquare.2.1).1 hpol
    have hbdd : BddAbove ((fun x : EuclideanPlane ↦ ζ x) '' diamondSquare) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact VariationalAnalysis.mem_oneSidedPolar_iff.1 hpol u hu
    have h1le : 1 ≤ VariationalAnalysis.realSupportFun diamondSquare ζ := by
      rw [VariationalAnalysis.realSupportFun_def]
      calc (1 : ℝ) = ζ v := by change (1 : ℝ) = inner ℝ w v; exact hwv.symm
        _ ≤ sSup ((fun x : EuclideanPlane ↦ ζ x) '' diamondSquare) := le_csSup hbdd ⟨v, hv, rfl⟩
    exact le_antisymm hle1 h1le
  refine ⟨hN, ?_⟩
  rw [VariationalAnalysis.gauge_oneSidedPolar_eq_realSupportFun isAdmissibleDynamics_diamondSquare,
    hsup]

/-- Step-3 dual choice sequence `ζ₀` for the Region 1 benchmark `x₁ = (-2, 1)`:
`ζ₀ 0 = (0, 1)` at the corner `y⁰ = -1`, and `ζ₀ k = (-1, 0)` for `k ≥ 1`. -/
noncomputable def polyReg1Zeta₀ : ℕ → StrongDual ℝ EuclideanPlane
  | 0 => InnerProductSpace.toDual ℝ EuclideanPlane !₂[0, 1]
  | _ + 1 => InnerProductSpace.toDual ℝ EuclideanPlane !₂[-1, 0]

/-- Step-3 dual choice sequence `ζ₁` for the Region 1 benchmark `x₁ = (-2, 1)`:
`ζ₁ k = (1, -1)` (so `-ζ₁ k = (-1, 1)`). -/
noncomputable def polyReg1Zeta₁ : ℕ → StrongDual ℝ EuclideanPlane :=
  fun _ ↦ InnerProductSpace.toDual ℝ EuclideanPlane !₂[1, -1]

private lemma polyReg1_delta_zero :
    bisectionDelta (polyReg1Zeta₀ 0) (polyReg1Zeta₁ 0) = 1 := by
  rw [bisectionDelta_eq_apply]
  change (InnerProductSpace.toDual ℝ EuclideanPlane !₂[0, 1]) (EuclideanSpace.single 0 1) +
    (InnerProductSpace.toDual ℝ EuclideanPlane !₂[1, -1]) (EuclideanSpace.single 0 1) = 1
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    EuclideanSpace.single]
  norm_num

private lemma polyReg1_delta_one :
    bisectionDelta (polyReg1Zeta₀ 1) (polyReg1Zeta₁ 1) = 0 := by
  rw [bisectionDelta_eq_apply]
  change (InnerProductSpace.toDual ℝ EuclideanPlane !₂[-1, 0]) (EuclideanSpace.single 0 1) +
    (InnerProductSpace.toDual ℝ EuclideanPlane !₂[1, -1]) (EuclideanSpace.single 0 1) = 0
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    EuclideanSpace.single]
  norm_num

private lemma polyReg1_neg_zeta1_norm_cone (y : ℝ) (hy : -2 ≤ y) :
    -polyReg1Zeta₁ 0 ∈ VariationalAnalysis.dualNormalCone diamondSquare
        ((gauge diamondSquare (polyReg1X₁ - xAxisPoint y))⁻¹ •
          (polyReg1X₁ - xAxisPoint y)) ∧
      gauge (VariationalAnalysis.oneSidedPolar diamondSquare) (-polyReg1Zeta₁ 0) = 1 := by
  let v₁ : EuclideanPlane := polyReg1X₁ - xAxisPoint y
  change -polyReg1Zeta₁ 0 ∈ VariationalAnalysis.dualNormalCone diamondSquare
      ((gauge diamondSquare v₁)⁻¹ • v₁) ∧ _
  have hv1 : v₁ = !₂[-2 - y, 1] := by
    ext i; fin_cases i <;> simp [v₁, polyReg1X₁_def]
  have hneg : -polyReg1Zeta₁ 0 = InnerProductSpace.toDual ℝ EuclideanPlane !₂[-1, 1] := by
    rw [polyReg1Zeta₁, ← map_neg]
    congr 1
    ext i; fin_cases i <;> simp
  rw [hneg]
  have hg : gauge diamondSquare v₁ = |-2 - y| + 1 := by
    rw [hv1, gauge_diamondSquare]
    simp
  have hsum_pos : 0 < |-2 - y| + 1 := by positivity
  let u : EuclideanPlane := (gauge diamondSquare v₁)⁻¹ • v₁
  have hu_eq : u = (|-2 - y| + 1)⁻¹ • (!₂[-2 - y, 1] : EuclideanPlane) := by
    dsimp [u]
    rw [hg, hv1]
  have hc0 : u 0 = (-2 - y) / (|-2 - y| + 1) := by
    simp [hu_eq, inv_mul_eq_div]
  have hc1 : u 1 = 1 / (|-2 - y| + 1) := by
    simp [hu_eq]
  have hu_mem : u ∈ diamondSquare := by
    rw [mem_diamondSquare_iff, hc0, hc1, abs_div, abs_div, abs_of_pos hsum_pos,
      abs_of_pos zero_lt_one, ← add_div, div_self hsum_pos.ne']
  have hinner : inner ℝ (!₂[-1, 1] : EuclideanPlane) u = 1 := by
    rw [inner_plane_eq]
    have hneg0 : (!₂[-1, 1] : EuclideanPlane) 0 = -1 := rfl
    have hneg1 : (!₂[-1, 1] : EuclideanPlane) 1 = 1 := rfl
    have hy2 : -2 - y ≤ 0 := by linarith
    have habs : |-2 - y| = -(-2 - y) := abs_of_nonpos hy2
    rw [hneg0, hneg1, hc0, hc1, habs]
    have hpos' : 0 < -(-2 - y) + 1 := by linarith
    field_simp [hpos'.ne']
  refine dual_diamondSquare_polar_and_normal !₂[-1, 1] u ?_ hu_mem hinner
  norm_num

private lemma polyReg1_b1_of_lt {ε : ℝ} (hε : 0 ≤ ε) (hlt1 : ε < 1) :
    bisectionSeqInverted ε 0 (-2) polyReg1Zeta₀ polyReg1Zeta₁ 1 = ⟨-1, -2, false⟩ := by
  rw [bisectionSeqInverted_succ, bisectionSeqInverted_zero, polyReg1_delta_zero,
    bisectionStepInverted_def]
  simp only [Bool.false_eq_true, ↓reduceIte, show ¬ ((1 : ℝ) < -ε) by linarith, hlt1]
  ext
  · simp only [BisectionBracket.midpoint_def]; norm_num
  · rfl
  · rfl

private lemma polyReg1_b1_of_ge {ε : ℝ} (hlt1 : ¬ ε < 1) :
    bisectionSeqInverted ε 0 (-2) polyReg1Zeta₀ polyReg1Zeta₁ 1 = ⟨0, -2, true⟩ := by
  rw [bisectionSeqInverted_succ, bisectionSeqInverted_zero, polyReg1_delta_zero,
    bisectionStepInverted_def]
  simp only [Bool.false_eq_true, ↓reduceIte, show ¬ ((1 : ℝ) < -ε) by linarith, hlt1]

private lemma polyReg1_b2_of_lt {ε : ℝ} (hε : 0 ≤ ε) (hlt1 : ε < 1) :
    bisectionSeqInverted ε 0 (-2) polyReg1Zeta₀ polyReg1Zeta₁ 2 = ⟨-1, -2, true⟩ := by
  rw [bisectionSeqInverted_succ, polyReg1_b1_of_lt hε hlt1, polyReg1_delta_one,
    bisectionStepInverted_def]
  simp only [Bool.false_eq_true, ↓reduceIte, show ¬ ((0 : ℝ) < -ε) by linarith,
    show ¬ (ε < (0 : ℝ)) by linarith]

/-- Validity of Step 3 dual vectors along the Region 1 inverted bisection sequence
`bisectionSeqInverted ε 0 (-2) polyReg1Zeta₀ polyReg1Zeta₁` for every tolerance `0 ≤ ε`. -/
theorem polyReg1_bisectionStepValid {ε : ℝ} (hε : 0 ≤ ε) :
    BisectionStepValid unitSquare diamondSquare polyhedralX₀ polyReg1X₁
      (bisectionSeqInverted ε 0 (-2) polyReg1Zeta₀ polyReg1Zeta₁)
      polyReg1Zeta₀ polyReg1Zeta₁ := by
  let b := bisectionSeqInverted ε 0 (-2) polyReg1Zeta₀ polyReg1Zeta₁
  have hb0 : b 0 = ⟨0, -2, false⟩ := rfl
  have hm0 : (b 0).midpoint = -1 := by
    rw [BisectionBracket.midpoint_def, hb0]
    norm_num
  have hstep0 :
      polyReg1Zeta₀ 0 ∈ VariationalAnalysis.dualNormalCone unitSquare
          ((gauge unitSquare (xAxisPoint (-1) - polyhedralX₀))⁻¹ •
            (xAxisPoint (-1) - polyhedralX₀)) ∧
        gauge (VariationalAnalysis.oneSidedPolar unitSquare) (polyReg1Zeta₀ 0) = 1 ∧
      -polyReg1Zeta₁ 0 ∈ VariationalAnalysis.dualNormalCone diamondSquare
          ((gauge diamondSquare (polyReg1X₁ - xAxisPoint (-1)))⁻¹ •
            (polyReg1X₁ - xAxisPoint (-1))) ∧
        gauge (VariationalAnalysis.oneSidedPolar diamondSquare) (-polyReg1Zeta₁ 0) = 1 := by
    have hv0 : xAxisPoint (-1) - polyhedralX₀ = !₂[-1, 1] := by
      ext i; fin_cases i <;> simp [polyhedralX₀_def]
    have hg0 : gauge unitSquare (xAxisPoint (-1) - polyhedralX₀) = 1 := by
      rw [hv0, gauge_unitSquare]
      norm_num
    have h0 : polyReg1Zeta₀ 0 ∈ VariationalAnalysis.dualNormalCone unitSquare
          ((gauge unitSquare (xAxisPoint (-1) - polyhedralX₀))⁻¹ •
            (xAxisPoint (-1) - polyhedralX₀)) ∧
        gauge (VariationalAnalysis.oneSidedPolar unitSquare) (polyReg1Zeta₀ 0) = 1 := by
      rw [hg0, inv_one, one_smul, hv0, polyReg1Zeta₀]
      refine dual_unitSquare_polar_and_normal !₂[0, 1] !₂[-1, 1] (by norm_num)
        (by rw [mem_unitSquare_iff]; norm_num) ?_
      rw [inner_plane_eq]
      norm_num
    have h1 := polyReg1_neg_zeta1_norm_cone (-1) (by norm_num)
    exact ⟨h0.1, h0.2, h1.1, h1.2⟩
  intro k hk
  rcases k with _ | _ | k
  · rw [hm0]
    exact hstep0
  · by_cases hlt1 : ε < 1
    · have hb1 : b 1 = ⟨-1, -2, false⟩ := polyReg1_b1_of_lt hε hlt1
      have hm1 : (b 1).midpoint = -3 / 2 := by
        rw [BisectionBracket.midpoint_def, hb1]
        norm_num
      change _ ∧ _ ∧ -polyReg1Zeta₁ 1 ∈ _ ∧ _
      have hm1' : (bisectionSeqInverted ε 0 (-2) polyReg1Zeta₀ polyReg1Zeta₁ 1).midpoint =
          -3 / 2 := hm1
      rw [hm1']
      have hv0 : xAxisPoint (-3 / 2) - polyhedralX₀ = !₂[-3 / 2, 1] := by
        ext i; fin_cases i <;> simp [polyhedralX₀_def]
      have hg0 : gauge unitSquare (xAxisPoint (-3 / 2) - polyhedralX₀) = 3 / 2 := by
        rw [hv0, gauge_unitSquare]
        norm_num
      let u0 : EuclideanPlane := (3 / 2 : ℝ)⁻¹ • !₂[-3 / 2, 1]
      have hu0_eq : u0 = !₂[-1, 2 / 3] := by
        ext i; fin_cases i <;> simp [u0]
      have h0 : polyReg1Zeta₀ 1 ∈ VariationalAnalysis.dualNormalCone unitSquare
            ((gauge unitSquare (xAxisPoint (-3 / 2) - polyhedralX₀))⁻¹ •
              (xAxisPoint (-3 / 2) - polyhedralX₀)) ∧
          gauge (VariationalAnalysis.oneSidedPolar unitSquare) (polyReg1Zeta₀ 1) = 1 := by
        rw [hg0, hv0]
        change InnerProductSpace.toDual ℝ EuclideanPlane !₂[-1, 0] ∈ _ ∧ _
        rw [show (3 / 2 : ℝ)⁻¹ • (!₂[-3 / 2, 1] : EuclideanPlane) = !₂[-1, 2 / 3] from hu0_eq]
        refine dual_unitSquare_polar_and_normal !₂[-1, 0] !₂[-1, 2 / 3] (by norm_num)
          (by rw [mem_unitSquare_iff]; norm_num) ?_
        rw [inner_plane_eq]
        norm_num
      have h1 := polyReg1_neg_zeta1_norm_cone (-3 / 2) (by norm_num)
      exact ⟨h0.1, h0.2, h1.1, h1.2⟩
    · have hb1 := polyReg1_b1_of_ge hlt1
      rw [hb1] at hk
      cases hk
  · exfalso
    by_cases hlt1 : ε < 1
    · have hterm : ∀ m : ℕ, (b (m + 2)).terminated = true := by
        intro m
        induction m with
        | zero =>
          dsimp only [b]
          rw [polyReg1_b2_of_lt hε hlt1]
        | succ m ih =>
          rw [show m + 1 + 2 = (m + 2) + 1 by omega]
          change (bisectionStepInverted ε _ (b (m + 2))).terminated = true
          rw [bisectionStepInverted_def, ih]
          simp [ih]
      have hk' := hterm k
      rw [show k + 2 = k + 1 + 1 by omega] at hk'
      rw [hk'] at hk
      cases hk
    · have hterm : ∀ m : ℕ, (b (m + 1)).terminated = true := by
        intro m
        induction m with
        | zero =>
          dsimp only [b]
          rw [polyReg1_b1_of_ge hlt1]
        | succ m ih =>
          change (bisectionStepInverted ε _ (b (m + 1))).terminated = true
          rw [bisectionStepInverted_def, ih]
          simp [ih]
      have hk' := hterm (k + 1)
      rw [hk'] at hk
      cases hk

/-- **Two-step halt at `y^ref = -1.5` in Region 1**: for `x₀ = (0, -1)`, `x₁ = (-2, 1)`, and
any tolerance `0 ≤ ε < 1`, the inverted bisection sequence starting from `(0, -2)` produces
`y⁰ = -1`, `y¹ = -1.5`, halts at step 2 with `b 2 = ⟨-1, -2, true⟩`, and returns the exact Elvis
solution `(-1.5, 0)`. -/
theorem polyReg1_bisection_halts_two_steps {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) :
    let b := bisectionSeqInverted ε 0 (-2) polyReg1Zeta₀ polyReg1Zeta₁
    (b 0).midpoint = -1 ∧ (b 0).terminated = false ∧
    (b 1).midpoint = -3 / 2 ∧ (b 1).terminated = false ∧
    (b 2).terminated = true ∧ (b 2).midpoint = -3 / 2 ∧
    IsElvisSolution unitSquare diamondSquare xAxisInterface polyhedralX₀ polyReg1X₁
      (xAxisPoint (b 2).midpoint) ∧
    BisectionLinearBound unitSquare diamondSquare polyhedralX₀ polyReg1X₁ ε
      (fun k ↦ (b k).swap) 2 (-3 / 2) := by
  let b := bisectionSeqInverted ε 0 (-2) polyReg1Zeta₀ polyReg1Zeta₁
  have hb0 : b 0 = ⟨0, -2, false⟩ := rfl
  have hb1 : b 1 = ⟨-1, -2, false⟩ := polyReg1_b1_of_lt hε hε1
  have hb2 : b 2 = ⟨-1, -2, true⟩ := polyReg1_b2_of_lt hε hε1
  have hm0 : (b 0).midpoint = -1 := by rw [BisectionBracket.midpoint_def, hb0]; norm_num
  have hm1 : (b 1).midpoint = -3 / 2 := by rw [BisectionBracket.midpoint_def, hb1]; norm_num
  have hm2 : (b 2).midpoint = -3 / 2 := by rw [BisectionBracket.midpoint_def, hb2]; norm_num
  have ht0 : (b 0).terminated = false := by simp [hb0]
  have ht1 : (b 1).terminated = false := by simp [hb1]
  have ht2 : (b 2).terminated = true := by simp [hb2]
  have hsol2 : IsElvisSolution unitSquare diamondSquare xAxisInterface polyhedralX₀ polyReg1X₁
      (xAxisPoint (b 2).midpoint) := by
    rw [hm2]
    exact polyReg1_isElvisSolution_ref
  have hmin : IsMinOn (elvisObj1D unitSquare diamondSquare polyhedralX₀ polyReg1X₁) Set.univ
      (-3 / 2) :=
    isMinOn_elvisObj1D_iff_isElvisSolution.2 polyReg1_isElvisSolution_ref
  have hconv := bisectionSeqInverted_linear_convergence isAdmissibleDynamics_unitSquare
    isAdmissibleDynamics_diamondSquare polyhedralX₀_mem_lowerHalfPlane
    polyReg1X₁_mem_upperHalfPlane hε (by norm_num : (-2 : ℝ) < 0) hmin
    (by norm_num : (-3 / 2 : ℝ) ∈ Set.Icc (-2 : ℝ) 0) (polyReg1_bisectionStepValid hε)
  rw [show (0 : ℝ) - (-2) = 2 by norm_num] at hconv
  exact ⟨hm0, ht0, hm1, ht1, ht2, hm2, hsol2, hconv⟩

/-! ### Benchmark 2 (Region 2): `x₁ = (0.5, 1)`, uniqueness and continuous bisection to `0.5` -/

/-- Region 2 target point $\mathbf{x}_1 = (0.5, 1)^\top$. -/
noncomputable def polyReg2X₁ : EuclideanPlane := !₂[1 / 2, 1]

/-- Definitional unfolding of `polyReg2X₁`. -/
theorem polyReg2X₁_def : polyReg2X₁ = !₂[1 / 2, 1] := rfl

/-- `polyReg2X₁` lies in `upperHalfPlane`. -/
theorem polyReg2X₁_mem_upperHalfPlane : polyReg2X₁ ∈ upperHalfPlane := by
  rw [mem_upperHalfPlane_iff, polyReg2X₁_def]
  norm_num

/-- Exact solution characterization for `x₁ = (0.5, 1)`: `z` solves `(P)` iff
`z = xAxisPoint (1 / 2) = (0.5, 0)`. -/
theorem polyReg2_isElvisSolution_iff (z : EuclideanPlane) :
    IsElvisSolution unitSquare diamondSquare xAxisInterface polyhedralX₀ polyReg2X₁ z ↔
      z = xAxisPoint (1 / 2) := by
  have hx1 : polyReg2X₁ 1 = 1 := by simp [polyReg2X₁_def]
  have hp : xAxisProj polyReg2X₁ = 1 / 2 := by simp [xAxisProj_apply, polyReg2X₁_def]
  have h := polyhedral_region2_iff hx1 (by rw [hp]; norm_num) (by rw [hp]; norm_num) z
  rwa [hp] at h

/-- Unique solution for `x₁ = (0.5, 1)`: `y^ref = (0.5, 0)` is the unique solution to `(P)`. -/
theorem polyReg2_existsUnique :
    ∃! z : EuclideanPlane,
      IsElvisSolution unitSquare diamondSquare xAxisInterface polyhedralX₀ polyReg2X₁ z :=
  ⟨xAxisPoint (1 / 2), (polyReg2_isElvisSolution_iff _).2 rfl,
    fun z hz ↦ (polyReg2_isElvisSolution_iff z).1 hz⟩

/-- For any `y ∈ (0, 1 / 2)` in Region 2 with `x₁ = (0.5, 1)`, every pair of valid Step-3 dual
normal-cone vectors `(ζ₀, ζ₁)` satisfies `bisectionDelta ζ₀ ζ₁ = -1`. -/
theorem polyReg2_delta_eq_neg_one {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 2)
    {ζ₀ ζ₁ : StrongDual ℝ EuclideanPlane}
    (hN₀ : ζ₀ ∈ VariationalAnalysis.dualNormalCone unitSquare
      ((gauge unitSquare (xAxisPoint y - polyhedralX₀))⁻¹ • (xAxisPoint y - polyhedralX₀)))
    (hN₁ : -ζ₁ ∈ VariationalAnalysis.dualNormalCone diamondSquare
      ((gauge diamondSquare (polyReg2X₁ - xAxisPoint y))⁻¹ • (polyReg2X₁ - xAxisPoint y)))
    (hp₁ : gauge (VariationalAnalysis.oneSidedPolar diamondSquare) (-ζ₁) = 1) :
    bisectionDelta ζ₀ ζ₁ = -1 := by
  have hv₀ : xAxisPoint y - polyhedralX₀ = !₂[y, 1] := by
    ext i; fin_cases i <;> simp [polyhedralX₀_def]
  have hg₀ : gauge unitSquare (xAxisPoint y - polyhedralX₀) = 1 := by
    rw [hv₀, gauge_unitSquare]
    have habs : |y| = y := abs_of_pos hy0
    have h1 : (!₂[y, 1] : EuclideanPlane) 0 = y := rfl
    have h2 : (!₂[y, 1] : EuclideanPlane) 1 = 1 := rfl
    rw [h1, h2, abs_one, habs]
    exact max_eq_right (by linarith)
  rw [hg₀, inv_one, one_smul, hv₀] at hN₀
  have hζ₀_plus : ζ₀ (!₂[1, 1] - !₂[y, 1]) ≤ 0 :=
    (VariationalAnalysis.mem_dualNormalCone_iff.1 hN₀).2 !₂[1, 1]
      (by rw [mem_unitSquare_iff]; norm_num)
  have hζ₀_minus : ζ₀ (!₂[-1, 1] - !₂[y, 1]) ≤ 0 :=
    (VariationalAnalysis.mem_dualNormalCone_iff.1 hN₀).2 !₂[-1, 1]
      (by rw [mem_unitSquare_iff]; norm_num)
  have hd_plus : (!₂[1, 1] : EuclideanPlane) - !₂[y, 1] =
      (1 - y) • EuclideanSpace.single (0 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  have hd_minus : (!₂[-1, 1] : EuclideanPlane) - !₂[y, 1] =
      (-1 - y) • EuclideanSpace.single (0 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [hd_plus, map_smul, smul_eq_mul] at hζ₀_plus
  rw [hd_minus, map_smul, smul_eq_mul] at hζ₀_minus
  have hζ₀_le : ζ₀ (EuclideanSpace.single (0 : Fin 2) 1) ≤ 0 :=
    nonpos_of_mul_nonpos_right hζ₀_plus (by linarith)
  have hζ₀_ge : 0 ≤ ζ₀ (EuclideanSpace.single (0 : Fin 2) 1) := by
    have hneg : 0 ≤ (1 + y) * ζ₀ (EuclideanSpace.single (0 : Fin 2) 1) := by linarith
    exact nonneg_of_mul_nonneg_right hneg (by linarith)
  have hζ₀_zero : ζ₀ (EuclideanSpace.single (0 : Fin 2) 1) = 0 := le_antisymm hζ₀_le hζ₀_ge
  let d : ℝ := 1 / 2 - y
  have hdpos : 0 < d := by dsimp [d]; linarith
  have hv₁ : polyReg2X₁ - xAxisPoint y = !₂[d, 1] := by
    ext i; fin_cases i <;> simp [polyReg2X₁_def, d]
  have hg₁ : gauge diamondSquare (polyReg2X₁ - xAxisPoint y) = d + 1 := by
    rw [hv₁, gauge_diamondSquare]
    have h1 : (!₂[d, 1] : EuclideanPlane) 0 = d := rfl
    have h2 : (!₂[d, 1] : EuclideanPlane) 1 = 1 := rfl
    rw [h1, h2, abs_of_pos hdpos, abs_one]
  let η : StrongDual ℝ EuclideanPlane := -ζ₁
  let v : EuclideanPlane := (d + 1)⁻¹ • !₂[d, 1]
  have hNη : η ∈ VariationalAnalysis.dualNormalCone diamondSquare v := by
    change -ζ₁ ∈ VariationalAnalysis.dualNormalCone diamondSquare ((d + 1)⁻¹ • !₂[d, 1])
    rw [← hv₁, ← hg₁]
    exact hN₁
  have hη₁ : η (!₂[1, 0] - v) ≤ 0 :=
    (VariationalAnalysis.mem_dualNormalCone_iff.1 hNη).2 !₂[1, 0]
      (by rw [mem_diamondSquare_iff]; norm_num)
  have hη₂ : η (!₂[0, 1] - v) ≤ 0 :=
    (VariationalAnalysis.mem_dualNormalCone_iff.1 hNη).2 !₂[0, 1]
      (by rw [mem_diamondSquare_iff]; norm_num)
  have hdiff1 : (!₂[1, 0] : EuclideanPlane) - v =
      (1 / (d + 1)) • (EuclideanSpace.single (0 : Fin 2) 1 -
        EuclideanSpace.single (1 : Fin 2) 1) := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, PiLp.smul_apply,
        Matrix.cons_val_zero, smul_eq_mul, EuclideanSpace.single, v]
      norm_num
      field_simp [(by linarith : d + 1 ≠ 0)]
      ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply, PiLp.smul_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, EuclideanSpace.single, v]
      norm_num
  have hdiff2 : (!₂[0, 1] : EuclideanPlane) - v =
      (d / (d + 1)) • (EuclideanSpace.single (1 : Fin 2) 1 -
        EuclideanSpace.single (0 : Fin 2) 1) := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, PiLp.smul_apply,
        Matrix.cons_val_zero, smul_eq_mul, EuclideanSpace.single, v]
      norm_num
      field_simp [(by linarith : d + 1 ≠ 0)]
    · simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply, PiLp.smul_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, EuclideanSpace.single, v]
      norm_num
      field_simp [(by linarith : d + 1 ≠ 0)]
      ring
  rw [hdiff1, map_smul, map_sub, smul_eq_mul] at hη₁
  rw [hdiff2, map_smul, map_sub, smul_eq_mul] at hη₂
  have hsub1 : η (EuclideanSpace.single (0 : Fin 2) 1) -
      η (EuclideanSpace.single (1 : Fin 2) 1) ≤ 0 :=
    nonpos_of_mul_nonpos_right hη₁ (by positivity)
  have hsub2 : η (EuclideanSpace.single (1 : Fin 2) 1) -
      η (EuclideanSpace.single (0 : Fin 2) 1) ≤ 0 :=
    nonpos_of_mul_nonpos_right hη₂ (by positivity)
  have heq_η : η (EuclideanSpace.single (1 : Fin 2) 1) =
      η (EuclideanSpace.single (0 : Fin 2) 1) := by linarith
  let α : ℝ := η (EuclideanSpace.single (0 : Fin 2) 1)
  have hη_eval (u : EuclideanPlane) : η u = α * (u 0 + u 1) := by
    have hdec : u = u 0 • EuclideanSpace.single (0 : Fin 2) 1 +
        u 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    conv_lhs => rw [hdec]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, heq_η]
    change u 0 * α + u 1 * α = α * (u 0 + u 1)
    ring
  have hη_zero : η (0 - v) ≤ 0 :=
    (VariationalAnalysis.mem_dualNormalCone_iff.1 hNη).2 0
      (interior_subset isAdmissibleDynamics_diamondSquare.2.2.2)
  have hv_eval : η v = α := by
    rw [hη_eval]
    have hc0 : v 0 = d / (d + 1) := by simp [v, inv_mul_eq_div]
    have hc1 : v 1 = 1 / (d + 1) := by simp [v]
    rw [hc0, hc1]
    field_simp [(by linarith : d + 1 ≠ 0)]
  have hα_nonneg : 0 ≤ α := by
    rw [zero_sub, map_neg, hv_eval] at hη_zero
    linarith
  have hsup1 : VariationalAnalysis.realSupportFun diamondSquare η = 1 := by
    simpa [η, VariationalAnalysis.gauge_oneSidedPolar_eq_realSupportFun
      isAdmissibleDynamics_diamondSquare] using hp₁
  have hsupα : VariationalAnalysis.realSupportFun diamondSquare η = α := by
    rw [VariationalAnalysis.realSupportFun_def]
    refine le_antisymm (csSup_le ⟨η 0, 0, interior_subset isAdmissibleDynamics_diamondSquare.2.2.2,
      rfl⟩ ?_) ?_
    · rintro _ ⟨u, hu, rfl⟩
      rw [mem_diamondSquare_iff] at hu
      change η u ≤ α
      rw [hη_eval]
      calc α * (u 0 + u 1) ≤ α * (|u 0| + |u 1|) :=
            mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) (le_abs_self _)) hα_nonneg
        _ ≤ α * 1 := mul_le_mul_of_nonneg_left hu hα_nonneg
        _ = α := mul_one α
    · have hbdd : BddAbove ((fun x : EuclideanPlane ↦ η x) '' diamondSquare) := by
        refine ⟨α, ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        rw [mem_diamondSquare_iff] at hu
        change η u ≤ α
        rw [hη_eval]
        calc α * (u 0 + u 1) ≤ α * (|u 0| + |u 1|) :=
              mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) (le_abs_self _)) hα_nonneg
          _ ≤ α * 1 := mul_le_mul_of_nonneg_left hu hα_nonneg
          _ = α := mul_one α
      have h1_mem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ diamondSquare := by
        rw [mem_diamondSquare_iff]
        simp [EuclideanSpace.single]
      calc α = η (EuclideanSpace.single (0 : Fin 2) 1) := rfl
        _ ≤ sSup ((fun x : EuclideanPlane ↦ η x) '' diamondSquare) :=
            le_csSup hbdd ⟨_, h1_mem, rfl⟩
  have hα1 : α = 1 := by linarith
  have hζ₁_eq : ζ₁ (EuclideanSpace.single (0 : Fin 2) 1) = -1 := by
    have hη_eq : (-ζ₁) (EuclideanSpace.single (0 : Fin 2) 1) = 1 := by simpa [α, η] using hα1
    change -(ζ₁ (EuclideanSpace.single (0 : Fin 2) 1)) = 1 at hη_eq
    linarith
  rw [bisectionDelta_eq_apply]
  change ζ₀ (EuclideanSpace.single (0 : Fin 2) 1) +
    ζ₁ (EuclideanSpace.single (0 : Fin 2) 1) = -1
  linarith

/-- Explicit closed-form iterates of `bisectionSeqChosen` for the Region 2 benchmark
`x₁ = (0.5, 1)` starting from `[0, 0.5]` with any tolerance `ε < 1`: for every `k : ℕ`,
`b k = ⟨0.5 - 0.5 / 2^k, 0.5, false⟩` and `|(b k).midpoint - 0.5| = 0.5 / 2^(k + 1)`. -/
theorem polyReg2_bisectionSeqChosen_eq {ε : ℝ} (hε1 : ε < 1) (k : ℕ) :
    let b := bisectionSeqChosen isAdmissibleDynamics_unitSquare
      isAdmissibleDynamics_diamondSquare polyhedralX₀_mem_lowerHalfPlane
      polyReg2X₁_mem_upperHalfPlane ε 0 (1 / 2)
    b k = ⟨1 / 2 - (1 / 2 : ℝ) / 2 ^ k, 1 / 2, false⟩ ∧
    (b k).midpoint = 1 / 2 - (1 / 2 : ℝ) / 2 ^ (k + 1) ∧
    |(b k).midpoint - 1 / 2| = (1 / 2 : ℝ) / 2 ^ (k + 1) := by
  let b := bisectionSeqChosen isAdmissibleDynamics_unitSquare
    isAdmissibleDynamics_diamondSquare polyhedralX₀_mem_lowerHalfPlane
    polyReg2X₁_mem_upperHalfPlane ε 0 (1 / 2)
  have hbk : ∀ n : ℕ, b n = ⟨1 / 2 - (1 / 2 : ℝ) / 2 ^ n, 1 / 2, false⟩ := by
    intro n
    induction n with
    | zero =>
      rw [show b 0 = ⟨0, 1 / 2, false⟩ from rfl]
      ext <;> norm_num
    | succ n ih =>
      have hm : (b n).midpoint = 1 / 2 - (1 / 2 : ℝ) / 2 ^ (n + 1) := by
        rw [BisectionBracket.midpoint_def, ih]
        dsimp only
        rw [pow_succ]
        ring
      have hpow_ge : (2 : ℝ) ≤ 2 ^ (n + 1) := by
        have h1 : (2 : ℕ) ≤ 2 ^ (n + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos n)
        exact_mod_cast h1
      have hdiv_lt : (1 / 2 : ℝ) / 2 ^ (n + 1) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      have hdiv_pos : 0 < (1 / 2 : ℝ) / 2 ^ (n + 1) := by positivity
      have hy0 : 0 < (b n).midpoint := by rw [hm]; linarith
      have hy1 : (b n).midpoint < 1 / 2 := by rw [hm]; linarith
      have hspec := chooseBisectionSubgradients_spec isAdmissibleDynamics_unitSquare
        isAdmissibleDynamics_diamondSquare polyhedralX₀_mem_lowerHalfPlane
        polyReg2X₁_mem_upperHalfPlane (b n).midpoint
      have hδ : bisectionDelta
          (chooseBisectionSubgradients isAdmissibleDynamics_unitSquare
            isAdmissibleDynamics_diamondSquare polyhedralX₀_mem_lowerHalfPlane
            polyReg2X₁_mem_upperHalfPlane (b n).midpoint).1
          (chooseBisectionSubgradients isAdmissibleDynamics_unitSquare
            isAdmissibleDynamics_diamondSquare polyhedralX₀_mem_lowerHalfPlane
            polyReg2X₁_mem_upperHalfPlane (b n).midpoint).2 = -1 :=
        polyReg2_delta_eq_neg_one hy0 hy1 hspec.1 hspec.2.2.1 hspec.2.2.2
      change bisectionSeqChosen isAdmissibleDynamics_unitSquare
        isAdmissibleDynamics_diamondSquare polyhedralX₀_mem_lowerHalfPlane
        polyReg2X₁_mem_upperHalfPlane ε 0 (1 / 2) (n + 1) = _
      rw [bisectionSeqChosen_succ]
      change bisectionStep ε _ (b n) = _
      rw [hδ, bisectionStep_of_lt_neg (by rw [ih]) (by linarith), hm, ih]
  have hbn := hbk k
  have hm : (b k).midpoint = 1 / 2 - (1 / 2 : ℝ) / 2 ^ (k + 1) := by
    rw [BisectionBracket.midpoint_def, hbn]
    dsimp only
    rw [pow_succ]
    ring
  have habs : |(b k).midpoint - 1 / 2| = (1 / 2 : ℝ) / 2 ^ (k + 1) := by
    rw [hm, show 1 / 2 - (1 / 2 : ℝ) / 2 ^ (k + 1) - 1 / 2 = -((1 / 2 : ℝ) / 2 ^ (k + 1)) by
      ring, abs_neg, abs_of_pos (by positivity)]
  exact ⟨hbn, hm, habs⟩

/-- **Continuous bisection convergence in Region 2**: for `x₀ = (0, -1)`, `x₁ = (0.5, 1)`, and
any tolerance `0 ≤ ε < 1`, `bisectionSeqChosen` starting from `[0, 0.5]` never terminates early
and converges linearly to `y^ref = 0.5` with `|y^k - 0.5| = (1/2) / 2^(k + 1) → 0`. -/
theorem polyReg2_bisectionSeqChosen_continuous_convergence {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) :
    let b := bisectionSeqChosen isAdmissibleDynamics_unitSquare
      isAdmissibleDynamics_diamondSquare polyhedralX₀_mem_lowerHalfPlane
      polyReg2X₁_mem_upperHalfPlane ε 0 (1 / 2)
    (∀ k : ℕ, (b k).terminated = false) ∧
    (∀ k : ℕ, |(b k).midpoint - 1 / 2| = (1 / 2 : ℝ) / 2 ^ (k + 1)) ∧
    BisectionLinearBound unitSquare diamondSquare polyhedralX₀ polyReg2X₁ ε b (1 / 2) (1 / 2) ∧
    Tendsto (fun k : ℕ ↦ |(b k).midpoint - 1 / 2|) atTop (𝓝 0) := by
  let b := bisectionSeqChosen isAdmissibleDynamics_unitSquare
    isAdmissibleDynamics_diamondSquare polyhedralX₀_mem_lowerHalfPlane
    polyReg2X₁_mem_upperHalfPlane ε 0 (1 / 2)
  have hterm : ∀ k : ℕ, (b k).terminated = false := fun k ↦ by
    have hk := (polyReg2_bisectionSeqChosen_eq hε1 k).1
    dsimp only [b]
    rw [hk]
  have herr : ∀ k : ℕ, |(b k).midpoint - 1 / 2| = (1 / 2 : ℝ) / 2 ^ (k + 1) := fun k ↦
    (polyReg2_bisectionSeqChosen_eq hε1 k).2.2
  have hmin : IsMinOn (elvisObj1D unitSquare diamondSquare polyhedralX₀ polyReg2X₁) Set.univ
      (1 / 2) :=
    isMinOn_elvisObj1D_iff_isElvisSolution.2 ((polyReg2_isElvisSolution_iff _).2 rfl)
  have hconv := bisectionSeqChosen_linear_convergence isAdmissibleDynamics_unitSquare
    isAdmissibleDynamics_diamondSquare polyhedralX₀_mem_lowerHalfPlane
    polyReg2X₁_mem_upperHalfPlane hε (by norm_num : (0 : ℝ) < 1 / 2) hmin
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2))
  rw [sub_zero] at hconv
  exact ⟨hterm, herr, hconv, (hconv.2.2.2 hterm).1⟩

end Papers.arxiv_2303_08281
