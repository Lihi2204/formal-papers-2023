module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleš Vavpetič, Emil Žagar, "Optimal
   approximation of spherical squares by tensor product quadratic B\'ezier patches",
   arXiv:2303.04434 (v1), https://arxiv.org/abs/2303.04434. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04434.SymmReparam
public import Papers.arxiv_2303_04434.AngleBracket

/-!
# Global Extrema on the Angle Set and Parameter Square

This module establishes Theorem 3.9 (`thm:extrema_of_f`) on the parameter bracket `[α_l, α_r]`
along the center-matching curve `β = β₀(α)`, proves equivalence of the minimax problems on `∠`
and on `[-1, 1]^2`, deduces existence of a globally optimal parameter pair `(α*, β*)` on
`[-1, 1]^2`, and constructs an explicit counterexample showing that the unqualified statement of
Theorem 3.9 fails outside `[α_l, α_r]`.

## Main declarations

* `Papers.«arxiv-2303.04434».extrema_of_f_on_bracket`: attainment of the minimum and maximum of
  `f(·, ·, α, β₀(α))` over `[-1, 1]^2` on the angle set `∠` for `α ∈ [α_l, α_r]`.
* `Papers.«arxiv-2303.04434».patchMaxSimplifiedError_eq_angleMaxSimplifiedError_of_bracket` and
  `Papers.«arxiv-2303.04434».isOptimalPatchPair_of_isOptimalAnglePair_bracket`: reduction of global
  minimax optimality on `[-1, 1]^2` to minimax optimality on `∠`.
* `Papers.«arxiv-2303.04434».exists_optimal_patch_pair`: existence of `(α*, β*) ∈ (0, ∞)^2`
  minimizing `sup_{(u, v) ∈ [-1, 1]^2} |f(u, v, α, β)|`.
* `Papers.«arxiv-2303.04434».counterexample_extrema_of_f`: explicit interior point `(-9 / 10, 0)`
  strictly below `inf_{∠} f` for `(a, α, β) = (7 / 10, 4 / 5, 5)`.

## Source correspondence

* Section 3 (`thm:extrema_of_f` and lines 637–658) of `arXiv:2303.04434v1`.
* Theorem 3.9 (`extrema_of_f_on_bracket`) incorporates the bracket `α ∈ [α_l, α_r]` and
  center-matching condition `β = β₀(α)` used in lines 578–653; outside this regime,
  `counterexample_extrema_of_f` exhibits `(a, α, β) = (7 / 10, 4 / 5, 5)` with
  `f(-9 / 10, 0, α, β) < f(u, v, α, β)` for all `(u, v) ∈ ∠`.
-/

public section

namespace Papers.arxiv_2303_04434

/-! ### Axis and Boundary Bounds on the Fundamental Triangle -/

private noncomputable def fRow0 (u2x t u1t : ℝ) : ℝ :=
  u2x ^ 4 * ((141 / 5) * u1t ^ 2 + 82 * t * u1t + (269 / 5) * t ^ 2)

private noncomputable def fRow1 (x u2x t u1t : ℝ) : ℝ :=
  x * u2x ^ 3 * ((881 / 5) * u1t ^ 2 + 538 * t * u1t + (1809 / 5) * t ^ 2)

private noncomputable def fRow2 (x u2x t u1t : ℝ) : ℝ :=
  x ^ 2 * u2x ^ 2 * ((10061 / 25) * u1t ^ 2 + (32238 / 25) * t * u1t + (22301 / 25) * t ^ 2)

private noncomputable def fRow3 (x u2x t u1t : ℝ) : ℝ :=
  x ^ 3 * u2x * ((9911 / 25) * u1t ^ 2 + (33178 / 25) * t * u1t + (23711 / 25) * t ^ 2)

private noncomputable def fRow4 (x t u1t : ℝ) : ℝ :=
  x ^ 4 * ((3518 / 25) * u1t ^ 2 + (12244 / 25) * t * u1t + (9038 / 25) * t ^ 2)

private noncomputable def fPoly15 (x u2x t u1t : ℝ) : ℝ :=
  fRow0 u2x t u1t + fRow1 x u2x t u1t + fRow2 x u2x t u1t + fRow3 x u2x t u1t + fRow4 x t u1t

private lemma fPoly15_nonneg {x u2x t u1t : ℝ} (hx : 0 ≤ x) (hu2x : 0 ≤ u2x)
    (ht : 0 ≤ t) (hu1t : 0 ≤ u1t) : 0 ≤ fPoly15 x u2x t u1t := by
  have hr0 : 0 ≤ fRow0 u2x t u1t := by unfold fRow0; positivity
  have hr1 : 0 ≤ fRow1 x u2x t u1t := by unfold fRow1; positivity
  have hr2 : 0 ≤ fRow2 x u2x t u1t := by unfold fRow2; positivity
  have hr3 : 0 ≤ fRow3 x u2x t u1t := by unfold fRow3; positivity
  have hr4 : 0 ≤ fRow4 x t u1t := by unfold fRow4; positivity
  unfold fPoly15
  linarith

private lemma simplifiedRadialError_axis_bounds {a α u : ℝ} (ha : IsAdmissibleSquareParam a)
    (hα : α ∈ Set.Icc ((1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)))
      ((1 + a ^ 4 / 5) / (2 * (1 - a ^ 2))))
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    diagonalError a α (equalCenterBeta a α) (1 / 2) ≤
      simplifiedRadialError a α (equalCenterBeta a α) u 0 ∧
    simplifiedRadialError a α (equalCenterBeta a α) u 0 ≤
      diagonalError a α (equalCenterBeta a α) 0 := by
  have hx0 : 0 < a ^ 2 := sq_pos_of_pos ha.pos
  have hx1 : a ^ 2 ≤ 1 / 2 := ha.sq_le_half
  have hux : 0 < 1 - a ^ 2 := ha.one_sub_sq_pos
  have hu2x : 0 ≤ 1 - 2 * a ^ 2 := ha.one_sub_two_sq_nonneg
  have hu_sq1 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  have hu_one_sub : 0 ≤ 1 - u ^ 2 := by linarith
  have hs_sq : Real.sqrt (1 - 2 * a ^ 2) ^ 2 = 1 - 2 * a ^ 2 := Real.sq_sqrt hu2x
  have hr_sq : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (le_of_lt hux)
  have hsr_lb : 1 - 3 / 2 * a ^ 2 - (a ^ 2) ^ 2 ≤
      Real.sqrt (1 - 2 * a ^ 2) * Real.sqrt (1 - a ^ 2) := by
    have h := (sqrt_prod_bounds ha).1
    have ha4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
    linarith
  have ha4_pos : 0 < (a ^ 2) ^ 2 := sq_pos_of_pos hx0
  have hspan : 0 < (1 + (a ^ 2) ^ 2 / 5) / (2 * (1 - a ^ 2)) -
      (1 - (a ^ 2) ^ 2 / 5) / (2 * (1 - a ^ 2)) := by
    have hdiff : (1 + (a ^ 2) ^ 2 / 5) / (2 * (1 - a ^ 2)) -
        (1 - (a ^ 2) ^ 2 / 5) / (2 * (1 - a ^ 2)) = (a ^ 2) ^ 2 / (5 * (1 - a ^ 2)) := by
      have h1 : 1 - a ^ 2 ≠ 0 := ne_of_gt hux; field_simp; ring
    rw [hdiff]; positivity
  have hα' : α ∈ Set.Icc ((1 - (a ^ 2) ^ 2 / 5) / (2 * (1 - a ^ 2)))
      ((1 + (a ^ 2) ^ 2 / 5) / (2 * (1 - a ^ 2))) := by
    have ha4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
    rwa [← ha4]
  have haxis_id : simplifiedRadialError a α (equalCenterBeta a α) u 0 =
      ((1 + 2 * α) ^ 2 / 4) *
        (1 - a ^ 2 - (Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - 2 * a ^ 2)) ^ 2 *
          u ^ 2 * (1 - u ^ 2)) - 1 := by
    rw [simplifiedRadialError_eq, equalCenterBeta_apply]
    generalize hs : Real.sqrt (1 - 2 * a ^ 2) = s at hs_sq
    generalize hr : Real.sqrt (1 - a ^ 2) = r at hr_sq
    ring_nf; rw [hs_sq, hr_sq]; ring
  have hd0_id : diagonalError a α (equalCenterBeta a α) 0 =
      ((1 + 2 * α) ^ 2 / 4) * (1 - a ^ 2) - 1 := by
    rw [diagonalError_zero, equalCenterBeta_apply]
    generalize hs : Real.sqrt (1 - 2 * a ^ 2) = s at hs_sq
    generalize hr : Real.sqrt (1 - a ^ 2) = r at hr_sq
    ring_nf; rw [hr_sq]; ring
  have hu_quarter : u ^ 2 * (1 - u ^ 2) ≤ 1 / 4 := by nlinarith [sq_nonneg (u ^ 2 - 1 / 2)]
  have hupper : simplifiedRadialError a α (equalCenterBeta a α) u 0 ≤
      diagonalError a α (equalCenterBeta a α) 0 := by
    rw [haxis_id, hd0_id]
    have h1 : 0 ≤ ((1 + 2 * α) ^ 2 / 4) *
        ((Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - 2 * a ^ 2)) ^ 2 * u ^ 2 * (1 - u ^ 2)) := by
      positivity
    linarith
  have hmid_le : ((1 + 2 * α) ^ 2 / 4) *
      (1 - a ^ 2 - (Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - 2 * a ^ 2)) ^ 2 / 4) - 1 ≤
      simplifiedRadialError a α (equalCenterBeta a α) u 0 := by
    rw [haxis_id]
    have h1 : 0 ≤ ((1 + 2 * α) ^ 2 / 4) *
        (Real.sqrt (1 - a ^ 2) - Real.sqrt (1 - 2 * a ^ 2)) ^ 2 := by positivity
    nlinarith
  have hd_half : diagonalError a α (equalCenterBeta a α) (1 / 2) =
      2 * (a * (1 / 2) * (1 + (1 / 2 : ℝ) ^ 2 + 2 * α * (1 - (1 / 2 : ℝ) ^ 2)) / 2) ^ 2
      + ((Real.sqrt (1 - 2 * a ^ 2) * (1 + (1 / 2 : ℝ) ^ 2) ^ 2
          + 4 * α * Real.sqrt (1 - 2 * a ^ 2) * (1 - (1 / 2 : ℝ) ^ 4)
          + (2 * Real.sqrt (1 - a ^ 2) * (1 + 2 * α)
              - Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α)) * (1 - (1 / 2 : ℝ) ^ 2) ^ 2) / 4) ^ 2
      - 1 := by rw [diagonalError_apply, equalCenterBeta_apply]; ring
  rw [hd_half]
  generalize hx : a ^ 2 = x at hx0 hx1 hux hu2x hs_sq hr_sq hsr_lb ha4_pos hspan hα' hmid_le
  generalize hs : Real.sqrt (1 - 2 * x) = s at hs_sq hsr_lb hmid_le
  generalize hr : Real.sqrt (1 - x) = r at hr_sq hsr_lb hmid_le
  obtain ⟨t, ht_def⟩ : ∃ t, t = (α - (1 - x ^ 2 / 5) / (2 * (1 - x))) /
      ((1 + x ^ 2 / 5) / (2 * (1 - x)) - (1 - x ^ 2 / 5) / (2 * (1 - x))) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht_def]
    exact div_nonneg (sub_nonneg.mpr hα'.1) (le_of_lt hspan)
  have hu1t : 0 ≤ 1 - t := by
    have ht1 : t ≤ 1 := by
      rw [ht_def, div_le_one hspan]
      linarith [hα'.2]
    linarith
  have hα_eq : α = (1 + (2 * t - 1) * x ^ 2 / 5) / (2 * (1 - x)) := by
    rw [ht_def]
    have h1 : 1 - x ≠ 0 := ne_of_gt hux
    have h2 : (1 + x ^ 2 / 5) / (2 * (1 - x)) - (1 - x ^ 2 / 5) / (2 * (1 - x)) ≠ 0 :=
      ne_of_gt hspan
    field_simp; ring
  have hdiff_id : ((1 + 2 * α) ^ 2 / 4) * (1 - x - (r - s) ^ 2 / 4) - 1
      - (2 * (a * (1 / 2) * (1 + (1 / 2 : ℝ) ^ 2 + 2 * α * (1 - (1 / 2 : ℝ) ^ 2)) / 2) ^ 2
        + ((s * (1 + (1 / 2 : ℝ) ^ 2) ^ 2 + 4 * α * s * (1 - (1 / 2 : ℝ) ^ 4)
            + (2 * r * (1 + 2 * α) - s * (1 + 4 * α)) * (1 - (1 / 2 : ℝ) ^ 2) ^ 2) / 4) ^ 2
        - 1) =
      (2 * ((1 + 2 * α) * (1 - x)) * (10 * ((1 + 2 * α) * (1 - x)) - 18 * (1 - x)) * (s * r)
        + (x ^ 2 * fPoly15 x (1 - 2 * x) t (1 - t)
          - 2 * ((1 + 2 * α) * (1 - x)) * (10 * ((1 + 2 * α) * (1 - x)) - 18 * (1 - x))
            * (1 - 3 / 2 * x - x ^ 2))) / (1024 * (1 - x) ^ 2) := by
    rw [hα_eq]
    unfold fPoly15 fRow0 fRow1 fRow2 fRow3 fRow4
    have h1 : 1 - x ≠ 0 := ne_of_gt hux
    field_simp; ring_nf; rw [hx, hs_sq, hr_sq]; ring
  have hcoef_pos :
      0 ≤ 2 * ((1 + 2 * α) * (1 - x)) * (10 * ((1 + 2 * α) * (1 - x)) - 18 * (1 - x)) := by
    have hw : (1 + 2 * α) * (1 - x) = 2 - x + (2 * t - 1) * x ^ 2 / 5 := by
      rw [hα_eq]; have h1 : 1 - x ≠ 0 := ne_of_gt hux; field_simp; ring
    rw [hw]
    have hw_pos : 0 < 2 - x + (2 * t - 1) * x ^ 2 / 5 := by
      nlinarith only [hx0, hx1, ht0, hu1t]
    have hw2_pos : 0 ≤ 10 * (2 - x + (2 * t - 1) * x ^ 2 / 5) - 18 * (1 - x) := by
      nlinarith only [hx0, hx1, ht0, hu1t]
    positivity
  have hf15_nonneg : 0 ≤ fPoly15 x (1 - 2 * x) t (1 - t) :=
    fPoly15_nonneg (le_of_lt hx0) hu2x ht0 hu1t
  have hnum_nonneg :
      0 ≤ 2 * ((1 + 2 * α) * (1 - x)) * (10 * ((1 + 2 * α) * (1 - x)) - 18 * (1 - x)) * (s * r)
        + (x ^ 2 * fPoly15 x (1 - 2 * x) t (1 - t)
          - 2 * ((1 + 2 * α) * (1 - x)) * (10 * ((1 + 2 * α) * (1 - x)) - 18 * (1 - x))
            * (1 - 3 / 2 * x - x ^ 2)) := by
    have hmul : 2 * ((1 + 2 * α) * (1 - x)) * (10 * ((1 + 2 * α) * (1 - x)) - 18 * (1 - x)) *
          (1 - 3 / 2 * x - x ^ 2) ≤
        2 * ((1 + 2 * α) * (1 - x)) * (10 * ((1 + 2 * α) * (1 - x)) - 18 * (1 - x)) * (s * r) :=
      mul_le_mul_of_nonneg_left hsr_lb hcoef_pos
    have hx2f : 0 ≤ x ^ 2 * fPoly15 x (1 - 2 * x) t (1 - t) := by positivity
    linarith
  generalize hnum :
      2 * ((1 + 2 * α) * (1 - x)) * (10 * ((1 + 2 * α) * (1 - x)) - 18 * (1 - x)) * (s * r)
        + (x ^ 2 * fPoly15 x (1 - 2 * x) t (1 - t)
          - 2 * ((1 + 2 * α) * (1 - x)) * (10 * ((1 + 2 * α) * (1 - x)) - 18 * (1 - x))
            * (1 - 3 / 2 * x - x ^ 2)) = num at hdiff_id hnum_nonneg
  have hlower :
      2 * (a * (1 / 2) * (1 + (1 / 2 : ℝ) ^ 2 + 2 * α * (1 - (1 / 2 : ℝ) ^ 2)) / 2) ^ 2
        + ((s * (1 + (1 / 2 : ℝ) ^ 2) ^ 2 + 4 * α * s * (1 - (1 / 2 : ℝ) ^ 4)
            + (2 * r * (1 + 2 * α) - s * (1 + 4 * α)) * (1 - (1 / 2 : ℝ) ^ 2) ^ 2) / 4) ^ 2
        - 1 ≤
      ((1 + 2 * α) ^ 2 / 4) * (1 - x - (r - s) ^ 2 / 4) - 1 := by
    have hdiv : 0 ≤ num / (1024 * (1 - x) ^ 2) := by positivity
    linarith
  exact ⟨le_trans hlower hmid_le, hupper⟩

private def closedTriangleDomain : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}

private lemma openTriangleDomain_subset_closedTriangleDomain :
    openTriangleDomain ⊆ closedTriangleDomain := by
  rintro ⟨u, v⟩ hp
  rw [mem_openTriangleDomain_iff] at hp
  exact ⟨le_of_lt hp.2.2.1, le_of_lt hp.2.2.2, le_of_lt hp.2.1⟩

private lemma isOpen_openTriangleDomain' : IsOpen openTriangleDomain := by
  have h : openTriangleDomain =
      {p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | p.1 < 1} ∩
        {p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.2 < p.1} := by
    ext p; simp [Set.mem_inter_iff, and_assoc]
  rw [h]
  exact (((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)).inter
    (isOpen_lt continuous_const continuous_snd)).inter
    (isOpen_lt continuous_snd continuous_fst)

private lemma isCompact_closedTriangleDomain : IsCompact closedTriangleDomain := by
  have hsub : closedTriangleDomain ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨u, v⟩ ⟨hv0, hvu, hu1⟩
    exact ⟨⟨by linarith, hu1⟩, ⟨hv0, by linarith⟩⟩
  have hclosed : IsClosed closedTriangleDomain :=
    (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_fst).inter
        (isClosed_le continuous_fst continuous_const))
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Continuity of the simplified radial error `(u, v) ↦ f(u, v, α, β)` on `ℝ × ℝ`. -/
lemma continuous_simplifiedRadialError (a α β : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ simplifiedRadialError a α β p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ simplifiedRadialError a α β p.1 p.2) =
      fun p : ℝ × ℝ ↦ (a * p.1 * (1 + p.2 ^ 2 + 2 * α * (1 - p.2 ^ 2)) / 2) ^ 2
        + (a * p.2 * (1 + p.1 ^ 2 + 2 * α * (1 - p.1 ^ 2)) / 2) ^ 2
        + ((Real.sqrt (1 - 2 * a ^ 2) * (1 + p.1 ^ 2) * (1 + p.2 ^ 2)
            + 4 * α * Real.sqrt (1 - 2 * a ^ 2) * (1 - p.1 ^ 2 * p.2 ^ 2)
            + β * (1 - p.1 ^ 2) * (1 - p.2 ^ 2)) / 4) ^ 2 - 1 := by
    ext p; exact simplifiedRadialError_eq a α β p.1 p.2
  rw [heq]; fun_prop

private lemma boundary_triangle_bounds {a α : ℝ} (ha : IsAdmissibleSquareParam a)
    (hα : α ∈ Set.Icc ((1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)))
      ((1 + a ^ 4 / 5) / (2 * (1 - a ^ 2))))
    {p : ℝ × ℝ} (hp : p ∈ closedTriangleDomain \ openTriangleDomain) :
    (∃ q ∈ angleSet,
      simplifiedRadialError a α (equalCenterBeta a α) q.1 q.2 ≤
        simplifiedRadialError a α (equalCenterBeta a α) p.1 p.2) ∧
    (∃ q ∈ angleSet,
      simplifiedRadialError a α (equalCenterBeta a α) p.1 p.2 ≤
        simplifiedRadialError a α (equalCenterBeta a α) q.1 q.2) := by
  rcases hp with ⟨⟨hv0, hvu, hu1⟩, hnot_open⟩
  have hcases : p.2 = 0 ∨ p.2 = p.1 ∨ p.1 = 1 := by
    by_contra hnone; push Not at hnone
    rcases hnone with ⟨hv_ne, hvu_ne, hu_ne⟩
    have hv_pos : 0 < p.2 := lt_of_le_of_ne hv0 (Ne.symm hv_ne)
    exact hnot_open ((mem_openTriangleDomain_iff p).mpr
      ⟨lt_of_lt_of_le hv_pos hvu, lt_of_le_of_ne hu1 hu_ne, hv_pos,
        lt_of_le_of_ne hvu hvu_ne⟩)
  rcases hcases with hv_eq | hvu_eq | hu_eq
  · have hp_eq : simplifiedRadialError a α (equalCenterBeta a α) p.1 p.2 =
        simplifiedRadialError a α (equalCenterBeta a α) p.1 0 := by rw [hv_eq]
    obtain ⟨hlow, hhigh⟩ := simplifiedRadialError_axis_bounds ha hα ⟨by linarith, hu1⟩
    rw [← simplifiedRadialError_diagonal] at hlow hhigh
    exact ⟨⟨(1 / 2, 1 / 2),
        (mem_angleSet_iff _).mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
          Or.inl rfl⟩,
        by linarith⟩,
      ⟨(0, 0),
        (mem_angleSet_iff _).mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
          Or.inl rfl⟩,
        by linarith⟩⟩
  · have hmem : (p.1, p.1) ∈ angleSet :=
      (mem_angleSet_iff _).mpr ⟨⟨by linarith, hu1⟩, ⟨by linarith, hu1⟩, Or.inl rfl⟩
    refine ⟨⟨(p.1, p.1), hmem, ?_⟩, ⟨(p.1, p.1), hmem, ?_⟩⟩ <;> rw [hvu_eq]
  · have hp_eq : simplifiedRadialError a α (equalCenterBeta a α) p.1 p.2 =
        simplifiedRadialError a α (equalCenterBeta a α) p.2 (-1) := by
      calc simplifiedRadialError a α (equalCenterBeta a α) p.1 p.2
          = simplifiedRadialError a α (equalCenterBeta a α) 1 p.2 := by rw [hu_eq]
        _ = simplifiedRadialError a α (equalCenterBeta a α) p.2 1 :=
          simplifiedRadialError_swap a α (equalCenterBeta a α) 1 p.2
        _ = simplifiedRadialError a α (equalCenterBeta a α) p.2 (-1) :=
          (simplifiedRadialError_neg_right a α (equalCenterBeta a α) p.2 1).symm
    have hmem : (p.2, (-1 : ℝ)) ∈ angleSet := by
      rw [mem_angleSet_iff]
      exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, ⟨by norm_num, by norm_num⟩, Or.inr rfl⟩
    exact ⟨⟨(p.2, -1), hmem, le_of_eq hp_eq.symm⟩, ⟨(p.2, -1), hmem, le_of_eq hp_eq⟩⟩

/-! ### Theorem 3.9 and Global Minimax Optimality on `[-1, 1]^2` -/

/-- **Theorem 3.9 (`thm:extrema_of_f`) on the parameter bracket**: for `0 < a ≤ √2 / 2`,
`α ∈ [α_l, α_r]`, and `β = β₀(α)`, the minimum and maximum of `f(·, ·, α, β)` over `[-1, 1]^2`
are attained on the angle set `∠ = {(u, v) ∈ [-1, 1]^2 | u = v ∨ v = -1}`. -/
theorem extrema_of_f_on_bracket {a α β : ℝ} (ha : IsAdmissibleSquareParam a)
    (hα : α ∈ Set.Icc ((1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)))
      ((1 + a ^ 4 / 5) / (2 * (1 - a ^ 2))))
    (hβ : β = equalCenterBeta a α)
    {u v : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    (∃ p ∈ angleSet, simplifiedRadialError a α β p.1 p.2 ≤ simplifiedRadialError a α β u v) ∧
    (∃ q ∈ angleSet, simplifiedRadialError a α β u v ≤ simplifiedRadialError a α β q.1 q.2) := by
  subst hβ
  have hne : closedTriangleDomain.Nonempty := ⟨(0, 0), ⟨le_rfl, le_rfl, zero_le_one⟩⟩
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := isCompact_closedTriangleDomain.exists_isMinOn hne
    (continuous_simplifiedRadialError a α (equalCenterBeta a α)).continuousOn
  obtain ⟨p_max, hp_max_mem, hp_max⟩ := isCompact_closedTriangleDomain.exists_isMaxOn hne
    (continuous_simplifiedRadialError a α (equalCenterBeta a α)).continuousOn
  have hp_min_open :
      IsMinOn (fun p : ℝ × ℝ ↦ simplifiedRadialError a α (equalCenterBeta a α) p.1 p.2)
        openTriangleDomain p_min :=
    fun x hx ↦ hp_min (openTriangleDomain_subset_closedTriangleDomain hx)
  have hp_max_open :
      IsMaxOn (fun p : ℝ × ℝ ↦ simplifiedRadialError a α (equalCenterBeta a α) p.1 p.2)
        openTriangleDomain p_max :=
    fun x hx ↦ hp_max (openTriangleDomain_subset_closedTriangleDomain hx)
  have hp_min_bdry : p_min ∈ closedTriangleDomain \ openTriangleDomain :=
    ⟨hp_min_mem, fun hopen ↦ no_isLocalExtrOn_openTriangleDomain ha hα hopen
      (Or.inl (eventually_nhdsWithin_of_forall hp_min_open))⟩
  have hp_max_bdry : p_max ∈ closedTriangleDomain \ openTriangleDomain :=
    ⟨hp_max_mem, fun hopen ↦ no_isLocalExtrOn_openTriangleDomain ha hα hopen
      (Or.inr (eventually_nhdsWithin_of_forall hp_max_open))⟩
  set u' := max |u| |v|
  set v' := min |u| |v|
  have hp'_mem : (u', v') ∈ closedTriangleDomain :=
    ⟨le_min (abs_nonneg u) (abs_nonneg v), min_le_max, max_le (abs_le.mpr hu) (abs_le.mpr hv)⟩
  have hf_abs : simplifiedRadialError a α (equalCenterBeta a α) |u| |v| =
      simplifiedRadialError a α (equalCenterBeta a α) u v := by
    rcases le_total 0 u with hu0 | hu0 <;> rcases le_total 0 v with hv0 | hv0
    · rw [abs_of_nonneg hu0, abs_of_nonneg hv0]
    · rw [abs_of_nonneg hu0, abs_of_nonpos hv0, simplifiedRadialError_neg_right]
    · rw [abs_of_nonpos hu0, abs_of_nonneg hv0, simplifiedRadialError_neg_left]
    · rw [abs_of_nonpos hu0, abs_of_nonpos hv0, simplifiedRadialError_neg_left,
        simplifiedRadialError_neg_right]
  have hf_symm : simplifiedRadialError a α (equalCenterBeta a α) u' v' =
      simplifiedRadialError a α (equalCenterBeta a α) u v := by
    rcases le_total |u| |v| with huv | hvu
    · rw [show u' = |v| from max_eq_right huv, show v' = |u| from min_eq_left huv,
        simplifiedRadialError_swap, hf_abs]
    · rw [show u' = |u| from max_eq_left hvu, show v' = |v| from min_eq_right hvu, hf_abs]
  obtain ⟨q_min, hq_min_mem, hq_min_le⟩ := (boundary_triangle_bounds ha hα hp_min_bdry).1
  obtain ⟨q_max, hq_max_mem, hq_max_ge⟩ := (boundary_triangle_bounds ha hα hp_max_bdry).2
  have h1 : simplifiedRadialError a α (equalCenterBeta a α) p_min.1 p_min.2 ≤
      simplifiedRadialError a α (equalCenterBeta a α) u' v' := hp_min hp'_mem
  have h2 : simplifiedRadialError a α (equalCenterBeta a α) u' v' ≤
      simplifiedRadialError a α (equalCenterBeta a α) p_max.1 p_max.2 := hp_max hp'_mem
  exact ⟨⟨q_min, hq_min_mem, le_trans hq_min_le (h1.trans_eq hf_symm)⟩,
    ⟨q_max, hq_max_mem, le_trans (hf_symm.symm.trans_le h2) hq_max_ge⟩⟩

/-- Upper boundedness of `|f(u, v, α, β)|` over `(u, v) ∈ [-1, 1]^2`. -/
lemma bddAbove_abs_simplifiedRadialError (a α β : ℝ) :
    BddAbove {r : ℝ | ∃ u ∈ Set.Icc (-1 : ℝ) 1, ∃ v ∈ Set.Icc (-1 : ℝ) 1,
      r = |simplifiedRadialError a α β u v|} := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc.prod isCompact_Icc).image
    (continuous_simplifiedRadialError a α β).abs).bddAbove
  exact ⟨M, by rintro r ⟨u, hu, v, hv, rfl⟩; exact hM ⟨(u, v), ⟨hu, hv⟩, rfl⟩⟩

/-- Upper boundedness of `|f(p.1, p.2, α, β)|` over `p ∈ ∠`. -/
lemma bddAbove_angle_simplifiedRadialError (a α β : ℝ) :
    BddAbove {r : ℝ | ∃ p ∈ angleSet, r = |simplifiedRadialError a α β p.1 p.2|} := by
  obtain ⟨M, hM⟩ := bddAbove_abs_simplifiedRadialError a α β
  exact ⟨M, by
    rintro r ⟨p, hp, rfl⟩
    rw [mem_angleSet_iff] at hp
    exact hM ⟨p.1, hp.1, p.2, hp.2.1, rfl⟩⟩

/-- On the bracket `α ∈ [α_l, α_r]` with `β = β₀(α)`, the supremum of `|f|` on `[-1, 1]^2`
equals its supremum on `∠`. -/
theorem patchMaxSimplifiedError_eq_angleMaxSimplifiedError_of_bracket {a α β : ℝ}
    (ha : IsAdmissibleSquareParam a)
    (hα : α ∈ Set.Icc ((1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)))
      ((1 + a ^ 4 / 5) / (2 * (1 - a ^ 2))))
    (hβ : β = equalCenterBeta a α) :
    patchMaxSimplifiedError a α β = angleMaxSimplifiedError a α β := by
  rw [patchMaxSimplifiedError_def, angleMaxSimplifiedError_def]
  have hne_angle : {r : ℝ | ∃ p ∈ angleSet, r = |simplifiedRadialError a α β p.1 p.2|}.Nonempty :=
    ⟨|simplifiedRadialError a α β 0 0|, ⟨(0, 0),
      (mem_angleSet_iff _).mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
        Or.inl rfl⟩,
      rfl⟩⟩
  have hne_patch : {r : ℝ | ∃ u ∈ Set.Icc (-1 : ℝ) 1, ∃ v ∈ Set.Icc (-1 : ℝ) 1,
      r = |simplifiedRadialError a α β u v|}.Nonempty :=
    ⟨|simplifiedRadialError a α β 0 0|,
      ⟨0, ⟨by norm_num, by norm_num⟩, 0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  apply le_antisymm
  · refine csSup_le hne_patch ?_
    rintro r ⟨u, hu, v, hv, rfl⟩
    obtain ⟨⟨p, hp, hp_le⟩, ⟨q, hq, hq_ge⟩⟩ := extrema_of_f_on_bracket ha hα hβ hu hv
    have hp_abs := abs_le.mp
      (le_csSup (bddAbove_angle_simplifiedRadialError a α β) ⟨p, hp, rfl⟩)
    have hq_abs := abs_le.mp
      (le_csSup (bddAbove_angle_simplifiedRadialError a α β) ⟨q, hq, rfl⟩)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · refine csSup_le_csSup (bddAbove_abs_simplifiedRadialError a α β) hne_angle ?_
    rintro r ⟨p, hp, rfl⟩
    rw [mem_angleSet_iff] at hp
    exact ⟨p.1, hp.1, p.2, hp.2.1, rfl⟩

/-- Any pair `(α*, β*)` minimizing `sup_{(u, v) ∈ ∠} |f(u, v, α, β)|` with `β* = β₀(α*)` and
`α* ∈ [α_l, α_r]` globally minimizes `sup_{(u, v) ∈ [-1, 1]^2} |f(u, v, α, β)|` over all
`α, β > 0`. -/
theorem isOptimalPatchPair_of_isOptimalAnglePair_bracket {a αStar βStar : ℝ}
    (ha : IsAdmissibleSquareParam a) (hOpt : IsOptimalAnglePair a αStar βStar)
    (hβ : βStar = equalCenterBeta a αStar)
    (hα : αStar ∈ Set.Icc ((1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)))
      ((1 + a ^ 4 / 5) / (2 * (1 - a ^ 2)))) :
    IsOptimalPatchPair a αStar βStar := by
  rw [isOptimalAnglePair_iff] at hOpt
  rw [isOptimalPatchPair_iff]
  refine ⟨hOpt.1, hOpt.2.1, fun α' hα' β' hβ' ↦ ?_⟩
  rw [patchMaxSimplifiedError_eq_angleMaxSimplifiedError_of_bracket ha hα hβ]
  have h1 := hOpt.2.2 α' hα' β' hβ'
  have hne_angle :
      {r : ℝ | ∃ p ∈ angleSet, r = |simplifiedRadialError a α' β' p.1 p.2|}.Nonempty :=
    ⟨|simplifiedRadialError a α' β' 0 0|, ⟨(0, 0),
      (mem_angleSet_iff _).mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
        Or.inl rfl⟩,
      rfl⟩⟩
  have h2 : angleMaxSimplifiedError a α' β' ≤ patchMaxSimplifiedError a α' β' := by
    rw [angleMaxSimplifiedError_def, patchMaxSimplifiedError_def]
    refine csSup_le_csSup (bddAbove_abs_simplifiedRadialError a α' β') hne_angle ?_
    rintro r ⟨p, hp, rfl⟩
    rw [mem_angleSet_iff] at hp
    exact ⟨p.1, hp.1, p.2, hp.2.1, rfl⟩
  linarith

/-- Existence of a globally optimal parameter pair `(α*, β*) ∈ (0, ∞)^2` minimizing the maximum
simplified radial error `sup_{(u, v) ∈ [-1, 1]^2} |f(u, v, α, β)|`. -/
theorem exists_optimal_patch_pair {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    ∃ αStar βStar, IsOptimalPatchPair a αStar βStar := by
  obtain ⟨αStar, βStar, hOpt⟩ := exists_optimal_angle_pair ha
  obtain ⟨hβ, hαl, hαr⟩ := optimal_angle_pair_mem_bracket ha hOpt
  rw [alphaLeft_apply] at hαl
  rw [alphaRight_apply] at hαr
  exact ⟨αStar, βStar,
    isOptimalPatchPair_of_isOptimalAnglePair_bracket ha hOpt hβ ⟨le_of_lt hαl, le_of_lt hαr⟩⟩

/-! ### Counterexample to Unqualified Theorem 3.9 -/

/-- Counterexample showing that `thm:extrema_of_f` fails without the parameter bracket and
center-matching hypotheses: for `a = 7 / 10`, `α = 4 / 5 > 0`, and `β = 5 > 0`, the interior
point `(-9 / 10, 0) ∈ [-1, 1]^2` has strictly smaller simplified radial error than every point
on `∠`. -/
theorem counterexample_extrema_of_f :
    IsAdmissibleSquareParam (7 / 10) ∧
    (0 : ℝ) < 4 / 5 ∧
    (0 : ℝ) < 5 ∧
    (-9 / 10 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧
    (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧
    ∀ p ∈ angleSet,
      simplifiedRadialError (7 / 10) (4 / 5) 5 (-9 / 10) 0 <
        simplifiedRadialError (7 / 10) (4 / 5) 5 p.1 p.2 := by
  have ha : IsAdmissibleSquareParam (7 / 10) := by
    rw [isAdmissibleSquareParam_iff]
    refine ⟨by norm_num, ?_⟩
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have hs_sq : Real.sqrt (1 - 2 * (7 / 10 : ℝ) ^ 2) ^ 2 = 1 / 50 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hs_pos : 0 < Real.sqrt (1 - 2 * (7 / 10 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  have hf_pt : simplifiedRadialError (7 / 10) (4 / 5) 5 (-9 / 10) 0 < -145 / 1000 := by
    rw [simplifiedRadialError_eq]
    generalize hs : Real.sqrt (1 - 2 * (7 / 10 : ℝ) ^ 2) = s at hs_sq hs_pos
    have hs_ub : s < 15 / 100 := by nlinarith
    have hid : ((7 / 10 : ℝ) * (-9 / 10) * (1 + 0 ^ 2 + 2 * (4 / 5) * (1 - 0 ^ 2)) / 2) ^ 2
        + ((7 / 10 : ℝ) * 0 * (1 + (-9 / 10) ^ 2 + 2 * (4 / 5) * (1 - (-9 / 10) ^ 2)) / 2) ^ 2
        + ((s * (1 + (-9 / 10) ^ 2) * (1 + 0 ^ 2)
            + 4 * (4 / 5) * s * (1 - (-9 / 10) ^ 2 * 0 ^ 2)
            + 5 * (1 - (-9 / 10) ^ 2) * (1 - 0 ^ 2)) / 4) ^ 2 - 1 =
        251001 / 160000 * s ^ 2 + 9519 / 16000 * s - 1091331 / 4000000 := by ring
    rw [hid, hs_sq]; nlinarith
  refine ⟨ha, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨u, v⟩ hp
  rw [mem_angleSet_iff] at hp
  rcases hp with ⟨hu, hv, hbranch⟩
  dsimp only at hu hv hbranch
  have hu_sq1 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  have hu_sq0 : 0 ≤ u ^ 2 := sq_nonneg u
  rcases hbranch with hdiag | hside
  · rw [← hdiag, simplifiedRadialError_diagonal, diagonalError_apply]
    generalize hs : Real.sqrt (1 - 2 * (7 / 10 : ℝ) ^ 2) = s at hs_sq hs_pos
    have hZ_nonneg : 0 ≤ s * (1 + u ^ 2) ^ 2
        + 4 * (4 / 5) * s * (1 - u ^ 4) + 5 * (1 - u ^ 2) ^ 2 := by
      have h1 : 0 ≤ 1 - u ^ 4 := by nlinarith
      positivity
    have hZ_lb : 7 / 50 * (1 + u ^ 2) ^ 2 + 56 / 125 * (1 - u ^ 4) + 5 * (1 - u ^ 2) ^ 2 ≤
        s * (1 + u ^ 2) ^ 2 + 4 * (4 / 5) * s * (1 - u ^ 4) + 5 * (1 - u ^ 2) ^ 2 := by
      have hs_lb : 7 / 50 ≤ s := by nlinarith
      have h1 : 0 ≤ 1 - u ^ 4 := by nlinarith
      nlinarith [sq_nonneg (1 + u ^ 2)]
    have hZ_sq :
        (7 / 50 * (1 + u ^ 2) ^ 2 + 56 / 125 * (1 - u ^ 4) + 5 * (1 - u ^ 2) ^ 2) ^ 2 ≤
        (s * (1 + u ^ 2) ^ 2 + 4 * (4 / 5) * s * (1 - u ^ 4) + 5 * (1 - u ^ 2) ^ 2) ^ 2 := by
      have h0 : 0 ≤ 7 / 50 * (1 + u ^ 2) ^ 2 + 56 / 125 * (1 - u ^ 4) + 5 * (1 - u ^ 2) ^ 2 := by
        have h1 : 0 ≤ 1 - u ^ 4 := by nlinarith
        positivity
      nlinarith
    have hpoly_lb : (-145 / 1000 : ℝ) ≤
        2 * ((7 / 10 : ℝ) * u * (1 + u ^ 2 + 2 * (4 / 5) * (1 - u ^ 2)) / 2) ^ 2
        + ((7 / 50 * (1 + u ^ 2) ^ 2 + 56 / 125 * (1 - u ^ 4) + 5 * (1 - u ^ 2) ^ 2) / 4) ^ 2
        - 1 := by
      have hdiff :
          2 * ((7 / 10 : ℝ) * u * (1 + u ^ 2 + 2 * (4 / 5) * (1 - u ^ 2)) / 2) ^ 2
            + ((7 / 50 * (1 + u ^ 2) ^ 2 + 56 / 125 * (1 - u ^ 4) + 5 * (1 - u ^ 2) ^ 2) / 4) ^ 2
            - 1 - (-145 / 1000) =
          ((1173 * (u ^ 2) ^ 2 - 2450 * u ^ 2 + 1044) ^ 2
            + 135120 * u ^ 2 * (u ^ 2 - 3 / 10) ^ 2
            + 100 * (u ^ 2) ^ 2
            + 47110 * (u ^ 2 - 3 / 10) ^ 2
            + (7574 / 5) * (1 - u ^ 2)
            + (9183 / 10)) / 1000000 := by ring
      have h1 : 0 ≤ 1 - u ^ 2 := by linarith
      have hpos : 0 ≤ ((1173 * (u ^ 2) ^ 2 - 2450 * u ^ 2 + 1044) ^ 2
            + 135120 * u ^ 2 * (u ^ 2 - 3 / 10) ^ 2
            + 100 * (u ^ 2) ^ 2
            + 47110 * (u ^ 2 - 3 / 10) ^ 2
            + (7574 / 5) * (1 - u ^ 2)
            + (9183 / 10)) / 1000000 := by positivity
      linarith
    linarith
  · rw [hside, simplifiedRadialError_side ha, sideError_apply]
    have hdiff : (7 / 10 : ℝ) ^ 2 * u ^ 2
        + (1 - (7 / 10 : ℝ) ^ 2) * ((1 + u ^ 2 + 2 * (4 / 5) * (1 - u ^ 2)) / 2) ^ 2 - 1
        - (-145 / 1000) = (459 * (u ^ 2) ^ 2 + 922 * u ^ 2 + 69) / 10000 := by ring
    have hpos : 0 ≤ (459 * (u ^ 2) ^ 2 + 922 * u ^ 2 + 69) / 10000 := by positivity
    linarith

end Papers.arxiv_2303_04434
