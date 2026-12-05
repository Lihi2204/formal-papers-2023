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

public import Papers.arxiv_2308_06720.CovarianceOptimization

/-!
# Simplified Antenna Movement Modes and Closed-Form Box Projection

This module formalizes Section IV-A and IV-B (Linear and Planar Antenna Movement Modes,
eqs. (23)–(27), Fig. 2), Problem (23) feasible covariance geometry (`psdTraceBall`), and a
concrete 4-antenna (`M = N = 4`, Section V) full-pipeline intended-domain non-vacuity verification
for `arXiv:2308.06720v1`. Section IV-C almost-sure CSSCA convergence lives in
`Papers.arxiv_2308_06720.Convergence`.

## Main declarations

* `Papers.arxiv_2308_06720.linearMovementRegion`,
  `Papers.arxiv_2308_06720.planarMovementRegion`,
  `Papers.arxiv_2308_06720.linearMovementRegion_eq_planarMovementRegion`: linear and planar
  per-antenna movement regions, with convexity,
  closedness, and boundedness theorems.
* `Papers.arxiv_2308_06720.isSeparated_of_region_separated`,
  `Papers.arxiv_2308_06720.planarMovementRegion_separated_of_gap`,
  `Papers.arxiv_2308_06720.simplifiedFeasible_iff_generalFeasible`: pairwise region separation
  criterion (matching Fig. 2) and equivalence reducing Problem (11) to Problem (23).
* `Papers.arxiv_2308_06720.projIcc`, `Papers.arxiv_2308_06720.projectPlanarRegion`,
  `Papers.arxiv_2308_06720.projectAntennaBox`,
  `Papers.arxiv_2308_06720.unconstrainedOptPosition`,
  `Papers.arxiv_2308_06720.optBoxPosition`,
  `Papers.arxiv_2308_06720.posQuadraticSurrogate_le_optBoxPosition`,
  `Papers.arxiv_2308_06720.optBoxPosition_unique_maximizer`,
  `Papers.arxiv_2308_06720.posQuadraticSurrogate_le_optBoxPosition_linear`,
  `Papers.arxiv_2308_06720.optBoxPosition_unique_maximizer_linear`: closed-form box projection
  operator `ℬ{·}` and unique global optimality of `t̄^t = ℬ{b_t^t / (-2 a_t^t)}` and
  `r̄^t = ℬ{b_r^t / (-2 a_r^t)}` for Subproblems (24)–(25) in both planar and linear modes.
* `Papers.arxiv_2308_06720.psdTraceBall`, `Papers.arxiv_2308_06720.mem_psdTraceBall_iff`,
  `Papers.arxiv_2308_06720.nonempty_psdTraceBall`,
  `Papers.arxiv_2308_06720.convex_psdTraceBall`,
  `Papers.arxiv_2308_06720.isClosed_psdTraceBall`,
  `Papers.arxiv_2308_06720.isBounded_psdTraceBall`: convex-compact geometry of the Problem (23)
  PSD trace-constrained covariance set.
* `Papers.arxiv_2308_06720.intendedDomain_fourAntenna_nonvacuous`: concrete `M = N = 4`,
  `D = λ/2`, `X = λ` witness jointly satisfying the channel model, pairwise separation,
  Problem (11) feasibility, Proposition 1 active-power optimality, Section IV box projection, and
  strictly positive achievable rate.

## Source correspondence

* Section IV-A, lines 280–295, 309 and Fig. 2:
  `linearMovementRegion`, `planarMovementRegion`, `linearMovementRegion_eq_planarMovementRegion`,
  `planarMovementRegion_separated_of_gap`.
* Section IV-B, eqs. (23)–(27) (lines 324–346, , ,
  ): `isSeparated_of_region_separated`,
  `simplifiedFeasible_iff_generalFeasible`, `projIcc`, `projectPlanarRegion`,
  `projectAntennaBox`, `unconstrainedOptPosition`, `optBoxPosition`,
  `posQuadraticSurrogate_le_optBoxPosition`, `optBoxPosition_unique_maximizer`,
  `posQuadraticSurrogate_le_optBoxPosition_linear`, `optBoxPosition_unique_maximizer_linear`.
* Section IV-C (Problem (23) feasible covariance set; CSSCA convergence in
  `Papers.arxiv_2308_06720.Convergence`): `psdTraceBall`, `nonempty_psdTraceBall`,
  `convex_psdTraceBall`, `isClosed_psdTraceBall`, `isBounded_psdTraceBall`.
* Section V, line 370 (`M = N = 4`, `D = λ/2`, `X = λ`): `intendedDomain_fourAntenna_nonvacuous`.

## Formalization notes

No discrepancies in this module (see `Papers/arxiv_2308_06720/CovarianceOptimization.lean` and
`Papers/arxiv_2308_06720/README.md` `## Formalization Notes` for the active vs. inactive
power-constraint multiplier analysis in Proposition 1).
-/

public section

namespace Papers.arxiv_2308_06720

open Matrix Complex
open scoped Matrix.Norms.Frobenius ComplexOrder

noncomputable section

variable {k m n : Type*}

/-! ### Section IV-A: Linear and Planar Movement Regions -/

/-- Linear movement mode feasible region `𝒞_{t,i} = [x_i^l, x_i^u] × {y_i^f}` for a single
movable antenna (Section IV-A, line 295, Fig. 2a ). -/
def linearMovementRegion (xl xu yf : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc xl xu ∧ p 1 = yf}

lemma mem_linearMovementRegion_iff (xl xu yf : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ linearMovementRegion xl xu yf ↔ p 0 ∈ Set.Icc xl xu ∧ p 1 = yf := by
  rfl

/-- Planar movement mode feasible region `𝒞_{t,i} = [x_i^l, x_i^u] × [y_i^l, y_i^u]` for a
single movable antenna (Section IV-A, line 309, Fig. 2b ). -/
def planarMovementRegion (xl xu yl yu : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc xl xu ∧ p 1 ∈ Set.Icc yl yu}

lemma mem_planarMovementRegion_iff (xl xu yl yu : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ planarMovementRegion xl xu yl yu ↔ p 0 ∈ Set.Icc xl xu ∧ p 1 ∈ Set.Icc yl yu := by
  rfl

/-- The linear movement region `[xl, xu] × {yf}` is the special case of the planar movement
region `[xl, xu] × [yl, yu]` with `yl = yu = yf`. -/
theorem linearMovementRegion_eq_planarMovementRegion (xl xu yf : ℝ) :
    linearMovementRegion xl xu yf = planarMovementRegion xl xu yf yf := by
  ext p
  simp [linearMovementRegion, planarMovementRegion]

/-- Every planar movement region `[xl, xu] × [yl, yu]` is convex. -/
theorem convex_planarMovementRegion (xl xu yl yu : ℝ) :
    Convex ℝ (planarMovementRegion xl xu yl yu) := by
  intro p hp q hq a b ha hb hab
  have hp0l : xl ≤ p 0 := hp.1.1
  have hp0u : p 0 ≤ xu := hp.1.2
  have hq0l : xl ≤ q 0 := hq.1.1
  have hq0u : q 0 ≤ xu := hq.1.2
  have hp1l : yl ≤ p 1 := hp.2.1
  have hp1u : p 1 ≤ yu := hp.2.2
  have hq1l : yl ≤ q 1 := hq.2.1
  have hq1u : q 1 ≤ yu := hq.2.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change xl ≤ a * p 0 + b * q 0
    have := add_le_add (mul_le_mul_of_nonneg_left hp0l ha) (mul_le_mul_of_nonneg_left hq0l hb)
    linarith [show a * xl + b * xl = xl by rw [← add_mul, hab, one_mul]]
  · change a * p 0 + b * q 0 ≤ xu
    have := add_le_add (mul_le_mul_of_nonneg_left hp0u ha) (mul_le_mul_of_nonneg_left hq0u hb)
    linarith [show a * xu + b * xu = xu by rw [← add_mul, hab, one_mul]]
  · change yl ≤ a * p 1 + b * q 1
    have := add_le_add (mul_le_mul_of_nonneg_left hp1l ha) (mul_le_mul_of_nonneg_left hq1l hb)
    linarith [show a * yl + b * yl = yl by rw [← add_mul, hab, one_mul]]
  · change a * p 1 + b * q 1 ≤ yu
    have := add_le_add (mul_le_mul_of_nonneg_left hp1u ha) (mul_le_mul_of_nonneg_left hq1u hb)
    linarith [show a * yu + b * yu = yu by rw [← add_mul, hab, one_mul]]

/-- Every linear movement region `[xl, xu] × {yf}` is convex. -/
theorem convex_linearMovementRegion (xl xu yf : ℝ) :
    Convex ℝ (linearMovementRegion xl xu yf) := by
  rw [linearMovementRegion_eq_planarMovementRegion]
  exact convex_planarMovementRegion xl xu yf yf

/-- Every planar movement region `[xl, xu] × [yl, yu]` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_planarMovementRegion (xl xu yl yu : ℝ) :
    IsClosed (planarMovementRegion xl xu yl yu) := by
  have h0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)

/-- Every planar movement region `[xl, xu] × [yl, yu]` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_planarMovementRegion (xl xu yl yu : ℝ) :
    Bornology.IsBounded (planarMovementRegion xl xu yl yu) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max |xl| |xu| + max |yl| |yu|, fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h0 : |p 0| ≤ max |xl| |xu| := by
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le xl, hp.1.1, le_max_left |xl| |xu|],
      by linarith [le_abs_self xu, hp.1.2, le_max_right |xl| |xu|]⟩
  have h1 : |p 1| ≤ max |yl| |yu| := by
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le yl, hp.2.1, le_max_left |yl| |yu|],
      by linarith [le_abs_self yu, hp.2.2, le_max_right |yl| |yu|]⟩
  have hsq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [sq]
  have hmx : 0 ≤ max |xl| |xu| := (abs_nonneg xl).trans (le_max_left _ _)
  have hmy : 0 ≤ max |yl| |yu| := (abs_nonneg yl).trans (le_max_left _ _)
  have hle_sq : ‖p‖ ^ 2 ≤ (max |xl| |xu| + max |yl| |yu|) ^ 2 := by
    rw [hsq]
    have h0sq : p 0 ^ 2 ≤ (max |xl| |xu|) ^ 2 := by
      rw [← sq_abs (p 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have h1sq : p 1 ^ 2 ≤ (max |yl| |yu|) ^ 2 := by
      rw [← sq_abs (p 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith
  have hR : 0 ≤ max |xl| |xu| + max |yl| |yu| := by linarith
  nlinarith [norm_nonneg p]

/-! ### Section IV-B: Region Separation and Reduction of Problem (11) to Problem (23) -/

/-- If distinct antenna movement regions `C i` and `C j` (`i ≠ j`) are separated by at least
distance `D` (Section IV, line 280 and Fig. 2), then any antenna position profile `p` with
`p i ∈ C i` automatically satisfies `IsSeparated D p`. -/
theorem isSeparated_of_region_separated {D : ℝ} {C : k → Set (EuclideanSpace ℝ (Fin 2))}
    (hsep : ∀ i j : k, i ≠ j → ∀ p ∈ C i, ∀ q ∈ C j, D ≤ ‖p - q‖)
    {p : k → EuclideanSpace ℝ (Fin 2)} (hp : ∀ i : k, p i ∈ C i) :
    IsSeparated D p :=
  (isSeparated_def D p).mpr fun i j hij ↦ hsep i j hij (p i) (hp i) (p j) (hp j)

/-- Geometric separation criterion for axis-aligned planar/linear movement boxes (Fig. 2): if two
boxes `[xl₁, xu₁] × [yl₁, yu₁]` and `[xl₂, xu₂] × [yl₂, yu₂]` are separated by a horizontal or
vertical gap of at least `D ≥ 0`, then every pair of points `(p, q)` in the two boxes satisfies
`D ≤ ‖p - q‖`. -/
theorem planarMovementRegion_separated_of_gap {D xl₁ xu₁ yl₁ yu₁ xl₂ xu₂ yl₂ yu₂ : ℝ}
    (hD : 0 ≤ D)
    (hgap : xu₁ + D ≤ xl₂ ∨ xu₂ + D ≤ xl₁ ∨ yu₁ + D ≤ yl₂ ∨ yu₂ + D ≤ yl₁)
    {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ planarMovementRegion xl₁ xu₁ yl₁ yu₁)
    (hq : q ∈ planarMovementRegion xl₂ xu₂ yl₂ yu₂) :
    D ≤ ‖p - q‖ := by
  have hsq : ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [PiLp.sub_apply, sq]
  have hDsq : D ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [hsq]
    rcases hgap with h | h | h | h
    · nlinarith [hp.1.2, hq.1.1, sq_nonneg (p 1 - q 1)]
    · nlinarith [hp.1.1, hq.1.2, sq_nonneg (p 1 - q 1)]
    · nlinarith [hp.2.2, hq.2.1, sq_nonneg (p 0 - q 0)]
    · nlinarith [hp.2.1, hq.2.2, sq_nonneg (p 0 - q 0)]
  nlinarith [norm_nonneg (p - q)]

/-- Reduction of Problem (11) to Problem (23) (,
Section IV-B, lines 325–332): when the per-antenna transmit regions `Ct i` and receive regions
`Cr j` are pairwise separated by distance `D`, the pairwise separation constraints (11b)–(11c)
are redundant and hold automatically on the product of the per-antenna regions. -/
theorem simplifiedFeasible_iff_generalFeasible [Fintype n] (D P : ℝ)
    (Ct : n → Set (EuclideanSpace ℝ (Fin 2))) (Cr : m → Set (EuclideanSpace ℝ (Fin 2)))
    (hCt : ∀ i j : n, i ≠ j → ∀ p ∈ Ct i, ∀ q ∈ Ct j, D ≤ ‖p - q‖)
    (hCr : ∀ i j : m, i ≠ j → ∀ p ∈ Cr i, ∀ q ∈ Cr j, D ≤ ‖p - q‖)
    (t : n → EuclideanSpace ℝ (Fin 2)) (r : m → EuclideanSpace ℝ (Fin 2))
    (Q : Matrix n n ℂ) :
    ((∀ i, t i ∈ Ct i) ∧ (∀ j, r j ∈ Cr j) ∧ Q.PosSemidef ∧ Q.trace.re ≤ P) ↔
      ((∀ i, t i ∈ Ct i) ∧ (∀ j, r j ∈ Cr j) ∧ Q.PosSemidef ∧
        IsSeparated D t ∧ IsSeparated D r ∧ Q.trace.re ≤ P) := by
  refine ⟨fun ⟨ht, hr, hQ, hP⟩ ↦
    ⟨ht, hr, hQ, isSeparated_of_region_separated hCt ht,
      isSeparated_of_region_separated hCr hr, hP⟩,
    fun ⟨ht, hr, hQ, _, _, hP⟩ ↦ ⟨ht, hr, hQ, hP⟩⟩

/-! ### Section IV-B: Closed-Form Box Projection Optimization (eqs. (24)–(27)) -/

/-- One-dimensional projection (clamping) of `x : ℝ` onto the closed interval `[l, u]`. -/
def projIcc (l u x : ℝ) : ℝ :=
  max l (min u x)

lemma projIcc_def (l u x : ℝ) : projIcc l u x = max l (min u x) := by
  rfl

/-- For `l ≤ u`, `projIcc l u x` lies in `Set.Icc l u`. -/
theorem projIcc_mem_Icc {l u : ℝ} (hlu : l ≤ u) (x : ℝ) :
    projIcc l u x ∈ Set.Icc l u := by
  unfold projIcc
  exact ⟨le_max_left l _, max_le hlu (min_le_left u x)⟩

/-- If `x ∈ Set.Icc l u`, then `projIcc l u x = x`. -/
@[simp]
theorem projIcc_eq_self {l u x : ℝ} (hx : x ∈ Set.Icc l u) :
    projIcc l u x = x := by
  unfold projIcc
  rw [min_eq_right hx.2, max_eq_right hx.1]

/-- One-dimensional projection variational inequality: for `l ≤ u` and any `y ∈ Set.Icc l u`,
`0 ≤ (projIcc l u x - x) * (y - projIcc l u x)`. -/
theorem projIcc_variational_nonneg {l u : ℝ} (hlu : l ≤ u) (x : ℝ)
    {y : ℝ} (hy : y ∈ Set.Icc l u) :
    0 ≤ (projIcc l u x - x) * (y - projIcc l u x) := by
  unfold projIcc
  by_cases hxu : u ≤ x
  · rw [min_eq_left hxu, max_eq_right hlu]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hy.2])
  · push Not at hxu
    rw [min_eq_right (le_of_lt hxu)]
    by_cases hxl : x ≤ l
    · rw [max_eq_left hxl]
      exact mul_nonneg (by linarith) (by linarith [hy.1])
    · push Not at hxl
      rw [max_eq_right (le_of_lt hxl), sub_self, zero_mul]

/-- Strong 1D projection distance decomposition: for `l ≤ u` and `y ∈ Set.Icc l u`,
`(projIcc l u x - x)^2 + (y - projIcc l u x)^2 ≤ (y - x)^2`. -/
theorem sq_sub_projIcc_add_sq_le {l u : ℝ} (hlu : l ≤ u) (x : ℝ)
    {y : ℝ} (hy : y ∈ Set.Icc l u) :
    (projIcc l u x - x) ^ 2 + (y - projIcc l u x) ^ 2 ≤ (y - x) ^ 2 := by
  have hvar := projIcc_variational_nonneg hlu x hy
  nlinarith

private lemma euclideanSpace_fin2_inner (v w : EuclideanSpace ℝ (Fin 2)) :
    @inner ℝ _ _ v w = v 0 * w 0 + v 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma euclideanSpace_fin2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, euclideanSpace_fin2_inner]
  ring

/-- Projection of a 2D point `p : EuclideanSpace ℝ (Fin 2)` onto the planar box
`[xl, xu] × [yl, yu]` (Section IV-B, line 345). -/
def projectPlanarRegion (xl xu yl yu : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun idx : Fin 2 ↦
    if idx = 0 then projIcc xl xu (p 0) else projIcc yl yu (p 1)

@[simp]
lemma projectPlanarRegion_apply_zero (xl xu yl yu : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    projectPlanarRegion xl xu yl yu p 0 = projIcc xl xu (p 0) := by
  rfl

@[simp]
lemma projectPlanarRegion_apply_one (xl xu yl yu : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    projectPlanarRegion xl xu yl yu p 1 = projIcc yl yu (p 1) := by
  rfl

/-- For `xl ≤ xu` and `yl ≤ yu`, `projectPlanarRegion xl xu yl yu p` belongs to
`planarMovementRegion xl xu yl yu`. -/
theorem projectPlanarRegion_mem_planarMovementRegion {xl xu yl yu : ℝ}
    (hx : xl ≤ xu) (hy : yl ≤ yu) (p : EuclideanSpace ℝ (Fin 2)) :
    projectPlanarRegion xl xu yl yu p ∈ planarMovementRegion xl xu yl yu :=
  ⟨projIcc_mem_Icc hx (p 0), projIcc_mem_Icc hy (p 1)⟩

/-- When `yl = yu = yf` and `xl ≤ xu`, `projectPlanarRegion xl xu yf yf p` belongs to
`linearMovementRegion xl xu yf`. -/
theorem projectPlanarRegion_mem_linearMovementRegion {xl xu : ℝ} (hx : xl ≤ xu) (yf : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    projectPlanarRegion xl xu yf yf p ∈ linearMovementRegion xl xu yf := by
  rw [linearMovementRegion_eq_planarMovementRegion]
  exact projectPlanarRegion_mem_planarMovementRegion hx le_rfl p

/-- Strong 2D box-projection distance inequality on `EuclideanSpace ℝ (Fin 2)`: for `xl ≤ xu`,
`yl ≤ yu`, and any `q ∈ planarMovementRegion xl xu yl yu`,
`‖projectPlanarRegion xl xu yl yu p - p‖^2`
`+ ‖q - projectPlanarRegion xl xu yl yu p‖^2 ≤ ‖q - p‖^2`. -/
theorem norm_sub_projectPlanarRegion_sq_add_le {xl xu yl yu : ℝ}
    (hx : xl ≤ xu) (hy : yl ≤ yu) (p : EuclideanSpace ℝ (Fin 2))
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ planarMovementRegion xl xu yl yu) :
    ‖projectPlanarRegion xl xu yl yu p - p‖ ^ 2 +
      ‖q - projectPlanarRegion xl xu yl yu p‖ ^ 2 ≤ ‖q - p‖ ^ 2 := by
  simp_rw [euclideanSpace_fin2_norm_sq, PiLp.sub_apply, projectPlanarRegion_apply_zero,
    projectPlanarRegion_apply_one]
  have h0 := sq_sub_projIcc_add_sq_le hx (p 0) hq.1
  have h1 := sq_sub_projIcc_add_sq_le hy (p 1) hq.2
  linarith

/-- Multi-antenna feasible-region projection operator `ℬ{x}` (Section IV-B, eqs. (26)–(27),
lines 340–345). -/
def projectAntennaBox (xl xu yl yu : k → ℝ)
    (p : k → EuclideanSpace ℝ (Fin 2)) : k → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ projectPlanarRegion (xl i) (xu i) (yl i) (yu i) (p i)

lemma projectAntennaBox_apply (xl xu yl yu : k → ℝ)
    (p : k → EuclideanSpace ℝ (Fin 2)) (i : k) :
    projectAntennaBox xl xu yl yu p i = projectPlanarRegion (xl i) (xu i) (yl i) (yu i) (p i) := by
  rfl

/-- Unconstrained quadratic surrogate stationary point `b^t / (-2 a^t)` for antenna positions
(Section IV-B, line 345). -/
def unconstrainedOptPosition (a : ℝ) (b : k → EuclideanSpace ℝ (Fin 2)) :
    k → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ (-1 / (2 * a)) • b i

lemma unconstrainedOptPosition_apply (a : ℝ) (b : k → EuclideanSpace ℝ (Fin 2)) (i : k) :
    unconstrainedOptPosition a b i = (-1 / (2 * a)) • b i := by
  rfl

/-- Closed-form antenna position solution `p̄^t = ℬ{b^t / (-2 a^t)}` for Subproblems (24) and
(25) (Section IV-B, eqs. (26)–(27), lines 340–345; note that the simplified-mode surrogates
`f̄_{S,t}^t`, `f̄_{S,r}^t` in eqs. (24)–(25) have the same quadratic form as eq. (12a)–(12b)). -/
def optBoxPosition (a : ℝ) (b : k → EuclideanSpace ℝ (Fin 2)) (xl xu yl yu : k → ℝ) :
    k → EuclideanSpace ℝ (Fin 2) :=
  projectAntennaBox xl xu yl yu (unconstrainedOptPosition a b)

lemma optBoxPosition_def (a : ℝ) (b : k → EuclideanSpace ℝ (Fin 2)) (xl xu yl yu : k → ℝ) :
    optBoxPosition a b xl xu yl yu =
      projectAntennaBox xl xu yl yu (unconstrainedOptPosition a b) := by
  rfl

/-- Every antenna coordinate of `optBoxPosition a b xl xu yl yu` lies in its planar movement
region `planarMovementRegion (xl i) (xu i) (yl i) (yu i)`. -/
theorem optBoxPosition_mem_planarMovementRegion (a : ℝ) (b : k → EuclideanSpace ℝ (Fin 2))
    {xl xu yl yu : k → ℝ} (hx : ∀ i, xl i ≤ xu i) (hy : ∀ i, yl i ≤ yu i) (i : k) :
    optBoxPosition a b xl xu yl yu i ∈ planarMovementRegion (xl i) (xu i) (yl i) (yu i) :=
  projectPlanarRegion_mem_planarMovementRegion (hx i) (hy i) _

/-- When `yl = yu = yf`, every antenna coordinate of `optBoxPosition a b xl xu yf yf` lies in its
linear movement region `linearMovementRegion (xl i) (xu i) (yf i)`. -/
theorem optBoxPosition_mem_linearMovementRegion (a : ℝ) (b : k → EuclideanSpace ℝ (Fin 2))
    {xl xu : k → ℝ} (hx : ∀ i, xl i ≤ xu i) (yf : k → ℝ) (i : k) :
    optBoxPosition a b xl xu yf yf i ∈ linearMovementRegion (xl i) (xu i) (yf i) :=
  projectPlanarRegion_mem_linearMovementRegion (hx i) (yf i) _

/-- Completion-of-squares identity for the position quadratic surrogate
`f̄_p^t(p) = a ‖p - b / (-2a)‖^2 + c - ‖b‖^2 / (4a)` whenever `a ≠ 0`
(Section IV-B, line 345). -/
theorem posQuadraticSurrogate_eq_completed_square [Fintype k] {a : ℝ} (ha : a ≠ 0)
    (b : k → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (p : k → EuclideanSpace ℝ (Fin 2)) :
    posQuadraticSurrogate a b c p =
      a * (∑ i : k, ‖p i - unconstrainedOptPosition a b i‖ ^ 2) +
        c - (1 / (4 * a)) * (∑ i : k, ‖b i‖ ^ 2) := by
  rw [posQuadraticSurrogate_def]
  unfold unconstrainedOptPosition
  have hcomp : ∀ i : k,
      ‖p i - (-1 / (2 * a)) • b i‖ ^ 2 =
        ‖p i‖ ^ 2 + (1 / a) * @inner ℝ _ _ (b i) (p i) +
          (1 / (4 * a ^ 2)) * ‖b i‖ ^ 2 := by
    intro i
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_comm (p i) (b i)]
    field_simp [ha]
    ring
  simp_rw [hcomp, Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp [ha]
  ring

/-- Unconstrained optimality of `b / (-2a)` (Section IV-B, line 345): for `a < 0`,
`unconstrainedOptPosition a b` maximizes `posQuadraticSurrogate a b c` over all unconstrained
position vectors `p`. -/
theorem posQuadraticSurrogate_le_unconstrainedOptPosition [Fintype k] {a : ℝ} (ha : a < 0)
    (b : k → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (p : k → EuclideanSpace ℝ (Fin 2)) :
    posQuadraticSurrogate a b c p ≤
      posQuadraticSurrogate a b c (unconstrainedOptPosition a b) := by
  rw [posQuadraticSurrogate_eq_completed_square (ne_of_lt ha) b c p,
    posQuadraticSurrogate_eq_completed_square (ne_of_lt ha) b c (unconstrainedOptPosition a b)]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero]
  have hnonneg : 0 ≤ ∑ i : k, ‖p i - unconstrainedOptPosition a b i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hle : a * (∑ i : k, ‖p i - unconstrainedOptPosition a b i‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) hnonneg
  linarith

/-- Strong concavity inequality for the closed-form box projection solution `optBoxPosition` of
Subproblems (24)–(25) and Equations (26)–(27) (, ,
Section IV-B, lines 335–345): for `a < 0`, `xl i ≤ xu i`, `yl i ≤ yu i`, and any feasible
`p` with `p i ∈ planarMovementRegion (xl i) (xu i) (yl i) (yu i)`,
`posQuadraticSurrogate a b c p - posQuadraticSurrogate a b c (optBoxPosition a b xl xu yl yu)`
`≤ a * ∑ i, ‖p i - optBoxPosition a b xl xu yl yu i‖^2 ≤ 0`. -/
theorem posQuadraticSurrogate_sub_optBoxPosition_le [Fintype k] {a : ℝ} (ha : a < 0)
    (b : k → EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    {xl xu yl yu : k → ℝ} (hx : ∀ i, xl i ≤ xu i) (hy : ∀ i, yl i ≤ yu i)
    {p : k → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ i, p i ∈ planarMovementRegion (xl i) (xu i) (yl i) (yu i)) :
    posQuadraticSurrogate a b c p -
      posQuadraticSurrogate a b c (optBoxPosition a b xl xu yl yu) ≤
        a * ∑ i : k, ‖p i - optBoxPosition a b xl xu yl yu i‖ ^ 2 := by
  rw [posQuadraticSurrogate_eq_completed_square (ne_of_lt ha) b c p,
    posQuadraticSurrogate_eq_completed_square (ne_of_lt ha) b c (optBoxPosition a b xl xu yl yu)]
  have hsum :
      (∑ i : k, ‖optBoxPosition a b xl xu yl yu i - unconstrainedOptPosition a b i‖ ^ 2) +
        (∑ i : k, ‖p i - optBoxPosition a b xl xu yl yu i‖ ^ 2) ≤
          ∑ i : k, ‖p i - unconstrainedOptPosition a b i‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦
      norm_sub_projectPlanarRegion_sq_add_le (hx i) (hy i)
        (unconstrainedOptPosition a b i) (hp i)
  nlinarith

/-- Global optimality of the closed-form box projection `optBoxPosition a b xl xu yl yu` for
Subproblems (24) and (25) in the planar movement mode (Section IV-B, eqs. (24)–(27)). -/
theorem posQuadraticSurrogate_le_optBoxPosition [Fintype k] {a : ℝ} (ha : a < 0)
    (b : k → EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    {xl xu yl yu : k → ℝ} (hx : ∀ i, xl i ≤ xu i) (hy : ∀ i, yl i ≤ yu i)
    {p : k → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ i, p i ∈ planarMovementRegion (xl i) (xu i) (yl i) (yu i)) :
    posQuadraticSurrogate a b c p ≤
      posQuadraticSurrogate a b c (optBoxPosition a b xl xu yl yu) := by
  have h1 := posQuadraticSurrogate_sub_optBoxPosition_le ha b c hx hy hp
  have h2 : a * (∑ i : k, ‖p i - optBoxPosition a b xl xu yl yu i‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha)
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  linarith

/-- Strict uniqueness of the closed-form box projection solution `optBoxPosition a b xl xu yl yu`
for Subproblems (24) and (25) in the planar movement mode (Section IV-B, eqs. (24)–(27)). -/
theorem optBoxPosition_unique_maximizer [Fintype k] {a : ℝ} (ha : a < 0)
    (b : k → EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    {xl xu yl yu : k → ℝ} (hx : ∀ i, xl i ≤ xu i) (hy : ∀ i, yl i ≤ yu i)
    {p : k → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ i, p i ∈ planarMovementRegion (xl i) (xu i) (yl i) (yu i))
    (heq : posQuadraticSurrogate a b c p =
      posQuadraticSurrogate a b c (optBoxPosition a b xl xu yl yu)) :
    p = optBoxPosition a b xl xu yl yu := by
  have h1 := posQuadraticSurrogate_sub_optBoxPosition_le ha b c hx hy hp
  have hnonneg : 0 ≤ ∑ i : k, ‖p i - optBoxPosition a b xl xu yl yu i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hzero : (∑ i : k, ‖p i - optBoxPosition a b xl xu yl yu i‖ ^ 2) = 0 := by
    by_contra hne
    have hpos : 0 < ∑ i : k, ‖p i - optBoxPosition a b xl xu yl yu i‖ ^ 2 :=
      lt_of_le_of_ne hnonneg (Ne.symm hne)
    have hneg : a * (∑ i : k, ‖p i - optBoxPosition a b xl xu yl yu i‖ ^ 2) < 0 :=
      mul_neg_of_neg_of_pos ha hpos
    linarith
  funext i
  have hi0 : ‖p i - optBoxPosition a b xl xu yl yu i‖ ^ 2 = 0 :=
    le_antisymm
      ((Finset.single_le_sum
        (fun j _ ↦ sq_nonneg ‖p j - optBoxPosition a b xl xu yl yu j‖)
        (Finset.mem_univ i)).trans (le_of_eq hzero))
      (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi0))

/-- Global optimality of the closed-form box projection `optBoxPosition a b xl xu yf yf` for
Subproblems (24) and (25) in the linear movement mode (Section IV-A & IV-B, eqs. (24)–(27)). -/
theorem posQuadraticSurrogate_le_optBoxPosition_linear [Fintype k] {a : ℝ} (ha : a < 0)
    (b : k → EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    {xl xu : k → ℝ} (hx : ∀ i, xl i ≤ xu i) (yf : k → ℝ)
    {p : k → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ i, p i ∈ linearMovementRegion (xl i) (xu i) (yf i)) :
    posQuadraticSurrogate a b c p ≤
      posQuadraticSurrogate a b c (optBoxPosition a b xl xu yf yf) :=
  posQuadraticSurrogate_le_optBoxPosition ha b c hx (fun _ ↦ le_rfl)
    (fun i ↦ by rw [← linearMovementRegion_eq_planarMovementRegion]; exact hp i)

/-- Strict uniqueness of the closed-form box projection solution `optBoxPosition a b xl xu yf yf`
for Subproblems (24) and (25) in the linear movement mode (Section IV-A & IV-B, eqs. (24)–(27)). -/
theorem optBoxPosition_unique_maximizer_linear [Fintype k] {a : ℝ} (ha : a < 0)
    (b : k → EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    {xl xu : k → ℝ} (hx : ∀ i, xl i ≤ xu i) (yf : k → ℝ)
    {p : k → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ i, p i ∈ linearMovementRegion (xl i) (xu i) (yf i))
    (heq : posQuadraticSurrogate a b c p =
      posQuadraticSurrogate a b c (optBoxPosition a b xl xu yf yf)) :
    p = optBoxPosition a b xl xu yf yf :=
  optBoxPosition_unique_maximizer ha b c hx (fun _ ↦ le_rfl)
    (fun i ↦ by rw [← linearMovementRegion_eq_planarMovementRegion]; exact hp i) heq

/-! ### Section IV-C: Problem (23) Feasible Geometry -/

/-- Positive semidefinite trace-constrained covariance set `{Q : Matrix n n ℂ | Q ⪰ 0 ∧ Tr(Q) ≤ P}`
appearing in Problems (11), (18), and (23). -/
def psdTraceBall [Fintype n] (P : ℝ) : Set (Matrix n n ℂ) :=
  {Q | Q.PosSemidef ∧ Q.trace.re ≤ P}

lemma mem_psdTraceBall_iff [Fintype n] (P : ℝ) (Q : Matrix n n ℂ) :
    Q ∈ psdTraceBall P ↔ Q.PosSemidef ∧ Q.trace.re ≤ P := by
  rfl

/-- For `0 ≤ P`, `psdTraceBall P` is nonempty (contains `0`). -/
theorem nonempty_psdTraceBall [Fintype n] {P : ℝ} (hP : 0 ≤ P) :
    (psdTraceBall (n := n) P).Nonempty :=
  ⟨0, Matrix.PosSemidef.zero, by simpa using hP⟩

/-- For every `P : ℝ`, `psdTraceBall P` is convex over `ℝ`. -/
theorem convex_psdTraceBall [Fintype n] (P : ℝ) :
    Convex ℝ (psdTraceBall (n := n) P) := by
  intro Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab
  have h1 : Q₁.trace.re ≤ P := hQ₁.2
  have h2 : Q₂.trace.re ≤ P := hQ₂.2
  refine ⟨(hQ₁.1.smul ha).add (hQ₂.1.smul hb), ?_⟩
  simp only [trace_add, trace_smul, add_re, real_smul, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero]
  have hle := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  linarith [show a * P + b * P = P by rw [← add_mul, hab, one_mul]]

/-- For every `P : ℝ`, `psdTraceBall P` is closed in the Frobenius-norm topology on
`Matrix n n ℂ`. -/
theorem isClosed_psdTraceBall [Fintype n] (P : ℝ) :
    IsClosed (psdTraceBall (n := n) P) := by
  have htr_cont : Continuous (fun Q : Matrix n n ℂ ↦ Q.trace.re) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    fun_prop
  have htr_closed : IsClosed {Q : Matrix n n ℂ | Q.trace.re ≤ P} :=
    isClosed_Iic.preimage htr_cont
  have hpsd_closed : IsClosed {Q : Matrix n n ℂ | Q.PosSemidef} := by
    have hHerm : IsClosed {Q : Matrix n n ℂ | Q.IsHermitian} := by
      have hsub : {Q : Matrix n n ℂ | Q.IsHermitian} =
          ⋂ i : n, ⋂ j : n, {Q : Matrix n n ℂ | star (Q j i) = Q i j} := by
        ext Q
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro h i j
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h i) j
        · intro h
          ext i j
          simpa [Matrix.conjTranspose_apply] using h i j
      rw [hsub]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
      exact isClosed_eq
        (continuous_star.comp ((continuous_apply i).comp (continuous_apply j)))
        ((continuous_apply j).comp (continuous_apply i))
    have hquad : IsClosed {Q : Matrix n n ℂ | ∀ x : n → ℂ, 0 ≤ star x ⬝ᵥ Q *ᵥ x} := by
      have hset : {Q : Matrix n n ℂ | ∀ x : n → ℂ, 0 ≤ star x ⬝ᵥ Q *ᵥ x} =
          ⋂ x : n → ℂ, {Q : Matrix n n ℂ | 0 ≤ (star x ⬝ᵥ Q *ᵥ x).re ∧
            (star x ⬝ᵥ Q *ᵥ x).im = 0} := by
        ext Q
        simp [Complex.nonneg_iff, eq_comm]
      rw [hset]
      refine isClosed_iInter fun x ↦ ?_
      have hcont : Continuous (fun Q : Matrix n n ℂ ↦ star x ⬝ᵥ Q *ᵥ x) := by
        simp only [dotProduct, Matrix.mulVec]
        fun_prop
      exact (isClosed_Ici.preimage (Complex.continuous_re.comp hcont)).inter
        (isClosed_eq (Complex.continuous_im.comp hcont) continuous_const)
    have heq : {Q : Matrix n n ℂ | Q.PosSemidef} =
        {Q : Matrix n n ℂ | Q.IsHermitian} ∩
          {Q : Matrix n n ℂ | ∀ x : n → ℂ, 0 ≤ star x ⬝ᵥ Q *ᵥ x} := by
      ext Q
      exact Matrix.posSemidef_iff_dotProduct_mulVec
    rw [heq]
    exact hHerm.inter hquad
  exact hpsd_closed.inter htr_closed

/-- For every `P : ℝ`, `psdTraceBall P` is bounded in the Frobenius norm (`‖Q‖ ≤ max P 0`). -/
theorem isBounded_psdTraceBall [Fintype n] [DecidableEq n] (P : ℝ) :
    Bornology.IsBounded (psdTraceBall (n := n) P) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max P 0, fun Q hQ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (frobenius_norm_le_trace_re_of_posSemidef hQ.1).trans (hQ.2.trans (le_max_left P 0))

/-! ### Section V: Concrete 4-Antenna (`M = N = 4`) Intended-Domain Non-Vacuity Verification -/

/-- Concrete 4-antenna (`M = N = 4`, `D = λ/2`, `X = λ`, Section V, line 370) full-pipeline
intended-domain verification showing that the hypotheses of the Rician/Rayleigh channel model,
pairwise separation, Problem (11) feasibility, Proposition 1 active-power covariance water-filling,
Section IV planar box projection, and strictly positive achievable rate are jointly inhabited on
non-degenerate 4-element movable antenna arrays. -/
theorem intendedDomain_fourAntenna_nonvacuous :
    ∃ (lam D P aQ aPos : ℝ) (BQ : Matrix (Fin 4) (Fin 4) ℂ) (hBQ : BQ.IsHermitian)
      (b : Fin 4 → EuclideanSpace ℝ (Fin 2)) (xl xu yl yu : Fin 4 → ℝ)
      (uStar : ℝ),
      0 < lam ∧ D = lam / 2 ∧ 0 < P ∧ aQ < 0 ∧ aPos < 0 ∧
      (∀ i : Fin 4, xu i - xl i = lam ∧ yu i - yl i = lam) ∧
      0 ≤ uStar ∧
      (optCovarianceMatrix aQ hBQ uStar).PosSemidef ∧
      (optCovarianceMatrix aQ hBQ uStar).trace.re = P ∧
      (∀ i : Fin 4,
        optBoxPosition aPos b xl xu yl yu i ∈
          planarMovementRegion (xl i) (xu i) (yl i) (yu i)) ∧
      IsSeparated D (optBoxPosition aPos b xl xu yl yu) ∧
      IsGeneralFeasible (planarMovementRegion 0 7 0 1) (planarMovementRegion 0 7 0 1) D P
        (optBoxPosition aPos b xl xu yl yu)
        (optBoxPosition aPos b xl xu yl yu)
        (optCovarianceMatrix aQ hBQ uStar) ∧
      0 < achievableRate 1
        (losChannelMatrix lam 1 (Real.pi / 4) (Real.pi / 3) (Real.pi / 6) (Real.pi / 4)
          (optBoxPosition aPos b xl xu yl yu) (optBoxPosition aPos b xl xu yl yu))
        (optCovarianceMatrix aQ hBQ uStar) := by
  let lam : ℝ := 1
  let D : ℝ := 1 / 2
  let P : ℝ := 2
  let aQ : ℝ := -1
  let aPos : ℝ := -1
  let BQ : Matrix (Fin 4) (Fin 4) ℂ := (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
  have hBQ : BQ.IsHermitian := by
    dsimp [BQ]
    exact isHermitian_one.smul (.all (2 : ℝ))
  have heig : ∀ i : Fin 4, hBQ.eigenvalues i = 2 := by
    intro i
    have hv := hBQ.mulVec_eigenvectorBasis i
    have hv_ne : (hBQ.eigenvectorBasis i : Fin 4 → ℂ) ≠ 0 := by
      intro h0
      have h1 := hBQ.eigenvectorBasis.orthonormal.1 i
      have hvec : hBQ.eigenvectorBasis i = 0 := by
        ext j
        exact congrFun h0 j
      rw [hvec, norm_zero] at h1
      norm_num at h1
    have hsmul : BQ *ᵥ (hBQ.eigenvectorBasis i : Fin 4 → ℂ) =
        (2 : ℝ) • (hBQ.eigenvectorBasis i : Fin 4 → ℂ) := by
      simp [BQ, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hsmul] at hv
    have hsub : ((2 : ℝ) - hBQ.eigenvalues i) • (hBQ.eigenvectorBasis i : Fin 4 → ℂ) = 0 := by
      rw [sub_smul, hv, sub_self]
    have hzero : (2 : ℝ) - hBQ.eigenvalues i = 0 :=
      (smul_eq_zero.mp hsub).resolve_right hv_ne
    linarith
  let b : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    WithLp.toLp 2 fun _ ↦ (i.val : ℝ)
  let xl : Fin 4 → ℝ := fun i ↦ (2 * i.val : ℝ)
  let xu : Fin 4 → ℝ := fun i ↦ (2 * i.val + 1 : ℝ)
  let yl : Fin 4 → ℝ := fun _ ↦ 0
  let yu : Fin 4 → ℝ := fun _ ↦ 1
  have haQ : aQ < 0 := by norm_num [aQ]
  have hP0 : 0 ≤ P := by norm_num [P]
  have hP_active : P ≤ ∑ i : Fin 4, waterFillingDiag aQ hBQ.eigenvalues 0 i := by
    simp_rw [waterFillingDiag_def, heig]
    dsimp [aQ, P]
    norm_num
  obtain ⟨uStar, hu0, huWfTr, hQ_psd, hQ_tr, _, _⟩ :=
    proposition_1_optCovarianceMatrix haQ hBQ 0 hP0 hP_active
  have huStar_eq : uStar = 1 := by
    refine waterFilling_multiplier_unique_of_pos haQ hBQ.eigenvalues (P := P)
      (by norm_num [P]) ?_ ?_
    · rw [← trace_re_waterFillingMatrix]
      exact huWfTr
    · simp_rw [waterFillingDiag_def, heig]
      dsimp [aQ, P]
      norm_num
  have hQ_eq : optCovarianceMatrix aQ hBQ uStar =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [optCovarianceMatrix_def, huStar_eq]
    have hwf : waterFillingMatrix aQ hBQ.eigenvalues 1 =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      ext i j
      rw [waterFillingMatrix_def]
      by_cases hij : i = j
      · subst hij
        simp [waterFillingDiag_def, heig, aQ]
        norm_num
      · simp [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hwf, mul_smul_comm, smul_mul_assoc, mul_one, ← star_eq_conjTranspose,
      ← Unitary.coe_star, Unitary.coe_mul_star_self]
  have hbox_mem : ∀ i : Fin 4,
      optBoxPosition aPos b xl xu yl yu i ∈ planarMovementRegion (xl i) (xu i) (yl i) (yu i) :=
    fun i ↦ optBoxPosition_mem_planarMovementRegion aPos b
      (fun j ↦ by dsimp [xl, xu]; linarith) (fun j ↦ by norm_num [yl, yu]) i
  have hsep : IsSeparated D (optBoxPosition aPos b xl xu yl yu) := by
    refine isSeparated_of_region_separated (C := fun i ↦ planarMovementRegion (xl i) (xu i)
      (yl i) (yu i)) (fun i j hij p hp q hq ↦ ?_) hbox_mem
    refine planarMovementRegion_separated_of_gap (by norm_num [D]) ?_ hp hq
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left
      have hle : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
      dsimp [xl, xu, D]
      linarith
    · right; left
      have hle : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
      dsimp [xl, xu, D]
      linarith
  have hregion_mem : ∀ i : Fin 4,
      optBoxPosition aPos b xl xu yl yu i ∈ planarMovementRegion 0 7 0 1 := by
    intro i
    have hi := hbox_mem i
    have hi_le : (i.val : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have hi_nonneg : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
    refine ⟨⟨?_, ?_⟩, hi.2⟩
    · dsimp [xl] at hi
      linarith [hi.1.1]
    · dsimp [xu] at hi
      linarith [hi.1.2]
  have hfeas : IsGeneralFeasible (planarMovementRegion 0 7 0 1) (planarMovementRegion 0 7 0 1) D P
      (optBoxPosition aPos b xl xu yl yu) (optBoxPosition aPos b xl xu yl yu)
      (optCovarianceMatrix aQ hBQ uStar) :=
    (isGeneralFeasible_iff (planarMovementRegion 0 7 0 1)
      (planarMovementRegion 0 7 0 1) D P _ _ _).mpr
      ⟨hregion_mem, hregion_mem, hQ_psd, hsep, hsep, le_of_eq hQ_tr⟩
  -- Prove `0 < achievableRate 1 H Q` by bounding `det(1 + M) ≥ 1 + Tr(M) = 3/2 > 1`.
  let H := losChannelMatrix lam 1 (Real.pi / 4) (Real.pi / 3) (Real.pi / 6) (Real.pi / 4)
    (optBoxPosition aPos b xl xu yl yu) (optBoxPosition aPos b xl xu yl yu)
  have hrate_pos : 0 < achievableRate 1 H (optCovarianceMatrix aQ hBQ uStar) := by
    apply achievableRate_pos_of_det_re_gt_one
    rw [signalPlusNoiseMatrix_def]
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      (1 / (1 : ℝ) ^ 2 : ℝ) • (H * optCovarianceMatrix aQ hBQ uStar * Hᴴ)
    have hM_psd : M.PosSemidef := by
      dsimp [M]
      have h1 : (H * optCovarianceMatrix aQ hBQ uStar * Hᴴ).PosSemidef := by
        simpa only [conjTranspose_conjTranspose] using hQ_psd.conjTranspose_mul_mul_same Hᴴ
      exact h1.smul (by positivity)
    rw [det_one_add_posSemidef_eq_prod hM_psd, Complex.ofReal_re]
    have hprod_ge : 1 + ∑ i : Fin 4, hM_psd.isHermitian.eigenvalues i ≤
        ∏ i : Fin 4, (1 + hM_psd.isHermitian.eigenvalues i) := by
      suffices ∀ s : Finset (Fin 4),
          1 + ∑ i ∈ s, hM_psd.isHermitian.eigenvalues i ≤
            ∏ i ∈ s, (1 + hM_psd.isHermitian.eigenvalues i) from this Finset.univ
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.prod_cons]
        have ha0 : 0 ≤ hM_psd.isHermitian.eigenvalues a := hM_psd.eigenvalues_nonneg a
        have hs0 : 0 ≤ ∑ i ∈ s, hM_psd.isHermitian.eigenvalues i :=
          Finset.sum_nonneg fun i _ ↦ hM_psd.eigenvalues_nonneg i
        nlinarith
    have htr_M : (∑ i : Fin 4, hM_psd.isHermitian.eigenvalues i) = 1 / 2 := by
      have h1 : M.trace.re = ∑ i : Fin 4, hM_psd.isHermitian.eigenvalues i := by
        simpa [Complex.re_sum] using congrArg Complex.re hM_psd.isHermitian.trace_eq_sum_eigenvalues
      rw [← h1]
      dsimp [M]
      rw [hQ_eq, mul_smul_comm, mul_one, smul_mul_assoc, smul_smul,
        trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have htr_HH : (H * Hᴴ).trace.re = ‖H‖ ^ 2 := by
        rw [trace_mul_comm, trace_re_conjTranspose_mul_self]
      rw [htr_HH]
      have hH_norm : ‖H‖ ^ 2 = 1 := by
        dsimp [H]
        rw [frobenius_norm_sq_losChannelMatrix]
        simp
      rw [hH_norm]
      norm_num
    linarith
  refine ⟨lam, D, P, aQ, aPos, BQ, hBQ, b, xl, xu, yl, yu, uStar,
    by norm_num [lam], by norm_num [D, lam], by norm_num [P], haQ, by norm_num [aPos],
    fun i ↦ ⟨by dsimp [xl, xu, lam]; ring, by norm_num [yl, yu, lam]⟩,
    hu0, hQ_psd, hQ_tr, hbox_mem, hsep, hfeas, hrate_pos⟩

end

end Papers.arxiv_2308_06720
