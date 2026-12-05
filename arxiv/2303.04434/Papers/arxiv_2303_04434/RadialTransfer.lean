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

public import Papers.arxiv_2303_04434.GlobalExtrema
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Radial Error Minimax Transfer and Equioscillation Characterization

This module formalizes the minimax transfer from the simplified radial error `f = ‖p‖^2 - 1` to
the true radial error `g = ‖p‖ - 1 = √(f + 1) - 1`, together with the equioscillation algorithm
characterization from Section 3 of `arXiv:2303.04434v1`.

## Main declarations

* `Papers.«arxiv-2303.04434».patchMaxRadialError` and
  `Papers.«arxiv-2303.04434».angleMaxRadialError`: supremum of `|g(u, v, α, β)|` over
  `[-1, 1]^2` and over the angle set `∠`.
* `Papers.«arxiv-2303.04434».extrema_of_radialError_on_bracket`: equality
  `patchMaxRadialError a α β = angleMaxRadialError a α β` on `[α_l, α_r]` with `β = β₀(α)`.
* `Papers.«arxiv-2303.04434».radialError_optimal_of_simplified_optimal`: two-sided minimax bounds
  `√(1 + M*) - 1 ≤ patchMaxRadialError a α' β'` and
  `patchMaxRadialError a α* β* ≤ 1 - √(1 - M*)` for any optimal pair `(α*, β*)` of `f`.
* `Papers.«arxiv-2303.04434».equioscillationSystem_characterization`: global minimax optimality of
  any equioscillating solution `(u₀, α)` of `∂f_d/∂u = 0` and `f_d(0) + f_d(u₀) = 0`.

## Source correspondence

* Section 2 (lines 161–162) and Section 3 (lines 659–676) of `arXiv:2303.04434v1`.
* Replacing `f` by `g = √(f + 1) - 1` yields the optimal radial error approximant via the same
  reduction to `∠` (`extrema_of_radialError_on_bracket`), while the optimizers `(α*, β*)` of
  `sup |f|` and `sup |g|` differ at `O(a⁴)` due to the asymmetry between `√(1 + M) - 1` and
  `1 - √(1 - M)` (`radialError_optimal_of_simplified_optimal`).
-/

public section

namespace Papers.arxiv_2303_04434

/-! ### Radial Error Minimax Transfer -/

/-- Maximum radial error `sup_{(u, v) ∈ [-1, 1]^2} |g(u, v, α, β)|` on the square. -/
noncomputable def patchMaxRadialError (a α β : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ u ∈ Set.Icc (-1 : ℝ) 1, ∃ v ∈ Set.Icc (-1 : ℝ) 1,
    r = |radialError a α β u v|}

lemma patchMaxRadialError_def (a α β : ℝ) :
    patchMaxRadialError a α β =
      sSup {r : ℝ | ∃ u ∈ Set.Icc (-1 : ℝ) 1, ∃ v ∈ Set.Icc (-1 : ℝ) 1,
        r = |radialError a α β u v|} := by
  unfold patchMaxRadialError
  rfl

lemma patchMaxRadialError_apply (a α β : ℝ) :
    patchMaxRadialError a α β =
      sSup {r : ℝ | ∃ u ∈ Set.Icc (-1 : ℝ) 1, ∃ v ∈ Set.Icc (-1 : ℝ) 1,
        r = |radialError a α β u v|} := by
  unfold patchMaxRadialError
  rfl

/-- Maximum radial error `sup_{(u, v) ∈ ∠} |g(u, v, α, β)|` on the angle set `∠`. -/
noncomputable def angleMaxRadialError (a α β : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ p ∈ angleSet, r = |radialError a α β p.1 p.2|}

lemma angleMaxRadialError_def (a α β : ℝ) :
    angleMaxRadialError a α β =
      sSup {r : ℝ | ∃ p ∈ angleSet, r = |radialError a α β p.1 p.2|} := by
  unfold angleMaxRadialError
  rfl

lemma angleMaxRadialError_apply (a α β : ℝ) :
    angleMaxRadialError a α β =
      sSup {r : ℝ | ∃ p ∈ angleSet, r = |radialError a α β p.1 p.2|} := by
  unfold angleMaxRadialError
  rfl

private lemma continuous_radialError (a α β : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ radialError a α β p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ radialError a α β p.1 p.2) =
      fun p : ℝ × ℝ ↦ Real.sqrt (simplifiedRadialError a α β p.1 p.2 + 1) - 1 := by
    ext p; exact radialError_eq_sqrt a α β p.1 p.2
  rw [heq]
  exact ((continuous_simplifiedRadialError a α β).add continuous_const).sqrt.sub continuous_const

private lemma bddAbove_abs_radialError (a α β : ℝ) :
    BddAbove {r : ℝ | ∃ u ∈ Set.Icc (-1 : ℝ) 1, ∃ v ∈ Set.Icc (-1 : ℝ) 1,
      r = |radialError a α β u v|} := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc.prod isCompact_Icc).image
    (continuous_radialError a α β).abs).bddAbove
  exact ⟨M, by rintro r ⟨u, hu, v, hv, rfl⟩; exact hM ⟨(u, v), ⟨hu, hv⟩, rfl⟩⟩

/-- On the bracket `α ∈ [α_l, α_r]` with `β = β₀(α)`, the radial error `g = √(f + 1) - 1`
attains its minimum and maximum on `∠`, yielding
`patchMaxRadialError a α β = angleMaxRadialError a α β`. -/
theorem extrema_of_radialError_on_bracket {a α β : ℝ} (ha : IsAdmissibleSquareParam a)
    (hα : α ∈ Set.Icc ((1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)))
      ((1 + a ^ 4 / 5) / (2 * (1 - a ^ 2))))
    (hβ : β = equalCenterBeta a α) :
    patchMaxRadialError a α β = angleMaxRadialError a α β := by
  rw [patchMaxRadialError_def, angleMaxRadialError_def]
  have hne_angle : {r : ℝ | ∃ p ∈ angleSet, r = |radialError a α β p.1 p.2|}.Nonempty :=
    ⟨|radialError a α β 0 0|, ⟨(0, 0),
      (mem_angleSet_iff _).mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
        Or.inl rfl⟩,
      rfl⟩⟩
  have hne_patch : {r : ℝ | ∃ u ∈ Set.Icc (-1 : ℝ) 1, ∃ v ∈ Set.Icc (-1 : ℝ) 1,
      r = |radialError a α β u v|}.Nonempty :=
    ⟨|radialError a α β 0 0|,
      ⟨0, ⟨by norm_num, by norm_num⟩, 0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hbdd_angle : BddAbove {r : ℝ | ∃ p ∈ angleSet, r = |radialError a α β p.1 p.2|} := by
    obtain ⟨M, hM⟩ := bddAbove_abs_radialError a α β
    exact ⟨M, by
      rintro r ⟨p, hp, rfl⟩
      rw [mem_angleSet_iff] at hp
      exact hM ⟨p.1, hp.1, p.2, hp.2.1, rfl⟩⟩
  apply le_antisymm
  · refine csSup_le hne_patch ?_
    rintro r ⟨u, hu, v, hv, rfl⟩
    obtain ⟨⟨p, hp, hp_le⟩, ⟨q, hq, hq_ge⟩⟩ := extrema_of_f_on_bracket ha hα hβ hu hv
    have hp_g : radialError a α β p.1 p.2 ≤ radialError a α β u v := by
      rw [radialError_eq_sqrt, radialError_eq_sqrt]
      linarith [Real.sqrt_le_sqrt (by linarith : simplifiedRadialError a α β p.1 p.2 + 1 ≤
        simplifiedRadialError a α β u v + 1)]
    have hq_g : radialError a α β u v ≤ radialError a α β q.1 q.2 := by
      rw [radialError_eq_sqrt, radialError_eq_sqrt]
      linarith [Real.sqrt_le_sqrt (by linarith : simplifiedRadialError a α β u v + 1 ≤
        simplifiedRadialError a α β q.1 q.2 + 1)]
    have hp_abs := abs_le.mp (le_csSup hbdd_angle ⟨p, hp, rfl⟩)
    have hq_abs := abs_le.mp (le_csSup hbdd_angle ⟨q, hq, rfl⟩)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · refine csSup_le_csSup (bddAbove_abs_radialError a α β) hne_angle ?_
    rintro r ⟨p, hp, rfl⟩
    rw [mem_angleSet_iff] at hp
    exact ⟨p.1, hp.1, p.2, hp.2.1, rfl⟩

/-- Minimax radial error transfer from simplified radial error `f` to `g = √(f + 1) - 1`:
whenever `(α*, β*)` minimizes `patchMaxSimplifiedError` with
`M* = patchMaxSimplifiedError a α* β* < 1`,
`patchMaxRadialError a α* β* ≤ 1 - √(1 - M*)` and `√(1 + M*) - 1 ≤ patchMaxRadialError a α' β'`
for every `α', β' > 0`. -/
theorem radialError_optimal_of_simplified_optimal {a αStar βStar : ℝ}
    (hOpt : IsOptimalPatchPair a αStar βStar)
    (hSmall : patchMaxSimplifiedError a αStar βStar < 1) :
    patchMaxRadialError a αStar βStar ≤
      1 - Real.sqrt (1 - patchMaxSimplifiedError a αStar βStar) ∧
    ∀ α' > 0, ∀ β' > 0,
      Real.sqrt (1 + patchMaxSimplifiedError a αStar βStar) - 1 ≤
        patchMaxRadialError a α' β' := by
  rw [isOptimalPatchPair_iff] at hOpt
  have hMStar_nonneg : 0 ≤ patchMaxSimplifiedError a αStar βStar := by
    rw [patchMaxSimplifiedError_def]
    exact le_trans (abs_nonneg _) (le_csSup (bddAbove_abs_simplifiedRadialError a αStar βStar)
      ⟨0, ⟨by norm_num, by norm_num⟩, 0, ⟨by norm_num, by norm_num⟩, rfl⟩)
  constructor
  · have hne : {r : ℝ | ∃ u ∈ Set.Icc (-1 : ℝ) 1, ∃ v ∈ Set.Icc (-1 : ℝ) 1,
        r = |radialError a αStar βStar u v|}.Nonempty :=
      ⟨|radialError a αStar βStar 0 0|,
        ⟨0, ⟨by norm_num, by norm_num⟩, 0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
    refine csSup_le hne ?_
    rintro r ⟨u, hu, v, hv, rfl⟩
    rw [radialError_eq_sqrt]
    have hy_ge : -1 ≤ simplifiedRadialError a αStar βStar u v :=
      simplifiedRadialError_ge_neg_one a αStar βStar u v
    have hy_le0 : |simplifiedRadialError a αStar βStar u v| ≤
        patchMaxSimplifiedError a αStar βStar := by
      rw [patchMaxSimplifiedError_def]
      exact le_csSup (bddAbove_abs_simplifiedRadialError a αStar βStar) ⟨u, hu, v, hv, rfl⟩
    generalize hMStar : patchMaxSimplifiedError a αStar βStar = MStar
      at hSmall hMStar_nonneg hy_le0
    generalize hy : simplifiedRadialError a αStar βStar u v = y at hy_ge hy_le0
    have hy_le := abs_le.mp hy_le0
    have hlow : Real.sqrt (1 - MStar) ≤ Real.sqrt (y + 1) := Real.sqrt_le_sqrt (by linarith)
    have hhigh : Real.sqrt (y + 1) ≤ 2 - Real.sqrt (1 - MStar) := by
      have hs_le1 : Real.sqrt (1 - MStar) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt (by linarith : 1 - MStar ≤ 1)
      have hs_sq : Real.sqrt (1 - MStar) ^ 2 = 1 - MStar := Real.sq_sqrt (by linarith)
      have h2s : 2 * Real.sqrt (1 - MStar) ≤ 2 - MStar := by
        have h0 : 0 ≤ Real.sqrt (1 - MStar) := Real.sqrt_nonneg _
        nlinarith
      have hsq : y + 1 ≤ (2 - Real.sqrt (1 - MStar)) ^ 2 := by
        calc y + 1 ≤ MStar + 1 := by linarith
          _ ≤ 4 - 4 * Real.sqrt (1 - MStar) + (1 - MStar) := by linarith
          _ = 4 - 4 * Real.sqrt (1 - MStar) + Real.sqrt (1 - MStar) ^ 2 := by rw [hs_sq]
          _ = (2 - Real.sqrt (1 - MStar)) ^ 2 := by ring
      nlinarith [Real.sqrt_nonneg (y + 1), Real.sq_sqrt (by linarith : 0 ≤ y + 1)]
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · intro α' hα' β' hβ'
    have hM'_ge : patchMaxSimplifiedError a αStar βStar ≤ patchMaxSimplifiedError a α' β' :=
      hOpt.2.2 α' hα' β' hβ'
    have hne_sq : (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1).Nonempty :=
      ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
    obtain ⟨p₀, hp₀_mem, hp₀_max⟩ :=
      (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne_sq
        (continuous_simplifiedRadialError a α' β').abs.continuousOn
    have hsup_eq : patchMaxSimplifiedError a α' β' =
        |simplifiedRadialError a α' β' p₀.1 p₀.2| := by
      rw [patchMaxSimplifiedError_def]
      apply le_antisymm
      · refine csSup_le ⟨|simplifiedRadialError a α' β' 0 0|,
          ⟨0, ⟨by norm_num, by norm_num⟩, 0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
        rintro r ⟨u, hu, v, hv, rfl⟩
        exact @hp₀_max (u, v) ⟨hu, hv⟩
      · exact le_csSup (bddAbove_abs_simplifiedRadialError a α' β')
          ⟨p₀.1, hp₀_mem.1, p₀.2, hp₀_mem.2, rfl⟩
    have hy₀_ge : -1 ≤ simplifiedRadialError a α' β' p₀.1 p₀.2 :=
      simplifiedRadialError_ge_neg_one a α' β' p₀.1 p₀.2
    have hg_le : |radialError a α' β' p₀.1 p₀.2| ≤ patchMaxRadialError a α' β' :=
      le_csSup (bddAbove_abs_radialError a α' β') ⟨p₀.1, hp₀_mem.1, p₀.2, hp₀_mem.2, rfl⟩
    rw [radialError_eq_sqrt] at hg_le
    have hM'_ge' : patchMaxSimplifiedError a αStar βStar ≤
        |simplifiedRadialError a α' β' p₀.1 p₀.2| := hsup_eq ▸ hM'_ge
    generalize hMStar : patchMaxSimplifiedError a αStar βStar = MStar
      at hSmall hMStar_nonneg hM'_ge'
    generalize hy₀ : simplifiedRadialError a α' β' p₀.1 p₀.2 = y₀ at hy₀_ge hg_le hM'_ge'
    rcases le_total 0 y₀ with hy₀0 | hy₀0
    · rw [abs_of_nonneg hy₀0] at hM'_ge'
      have h1 : Real.sqrt (1 + MStar) ≤ Real.sqrt (y₀ + 1) := Real.sqrt_le_sqrt (by linarith)
      have h2 : 0 ≤ Real.sqrt (y₀ + 1) - 1 := by
        have : 1 ≤ Real.sqrt (y₀ + 1) := by
          simpa using Real.sqrt_le_sqrt (by linarith : 1 ≤ y₀ + 1)
        linarith
      rw [abs_of_nonneg h2] at hg_le
      linarith
    · rw [abs_of_nonpos hy₀0] at hM'_ge'
      have h1 : Real.sqrt (y₀ + 1) ≤ Real.sqrt (1 - MStar) := Real.sqrt_le_sqrt (by linarith)
      have h2 : Real.sqrt (y₀ + 1) - 1 ≤ 0 := by
        have : Real.sqrt (y₀ + 1) ≤ 1 := by
          simpa using Real.sqrt_le_sqrt (by linarith : y₀ + 1 ≤ 1)
        linarith
      rw [abs_of_nonpos h2] at hg_le
      have hsum_le2 : Real.sqrt (1 + MStar) + Real.sqrt (1 - MStar) ≤ 2 := by
        have hs1 : Real.sqrt (1 + MStar) ^ 2 = 1 + MStar := Real.sq_sqrt (by linarith)
        have hs2 : Real.sqrt (1 - MStar) ^ 2 = 1 - MStar := Real.sq_sqrt (by linarith)
        have hprod : Real.sqrt (1 + MStar) * Real.sqrt (1 - MStar) ≤ 1 := by
          have hsq : (Real.sqrt (1 + MStar) * Real.sqrt (1 - MStar)) ^ 2 ≤ 1 ^ 2 := by
            calc (Real.sqrt (1 + MStar) * Real.sqrt (1 - MStar)) ^ 2
                = Real.sqrt (1 + MStar) ^ 2 * Real.sqrt (1 - MStar) ^ 2 := by ring
              _ = (1 + MStar) * (1 - MStar) := by rw [hs1, hs2]
              _ = 1 - MStar ^ 2 := by ring
              _ ≤ 1 ^ 2 := by nlinarith
          nlinarith [Real.sqrt_nonneg (1 + MStar), Real.sqrt_nonneg (1 - MStar)]
        nlinarith [Real.sqrt_nonneg (1 + MStar), Real.sqrt_nonneg (1 - MStar)]
      linarith

/-! ### Equioscillation Algorithm Characterization -/

private lemma equioscillation_sideError_abs_le {a α β : ℝ}
    (ha : IsAdmissibleSquareParam a)
    (hα : α ∈ Set.Ioo ((1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)))
      ((1 + a ^ 4 / 5) / (2 * (1 - a ^ 2))))
    (hβ : β = equalCenterBeta a α)
    (hM_pos : 0 < diagonalError a α β 0)
    (hmin_diag : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      |diagonalError a α β u| ≤ diagonalError a α β 0)
    {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    |sideError a α u| ≤ diagonalError a α β 0 := by
  have hx0 : 0 < a ^ 2 := sq_pos_of_pos ha.pos
  have hx1 : a ^ 2 ≤ 1 / 2 := ha.sq_le_half
  have hux : 0 < 1 - a ^ 2 := ha.one_sub_sq_pos
  have hu2x : 0 ≤ 1 - 2 * a ^ 2 := ha.one_sub_two_sq_nonneg
  have hα_half : 1 / 2 < α := by
    have h1 : 1 / 2 < (1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)) := by
      rw [lt_div_iff₀ (by linarith)]
      have ha4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
      nlinarith
    linarith [hα.1]
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := hβ ▸ equalCenterBeta_pos ha (le_of_lt hα_pos)
  have hM_eq_fs0 : sideError a α 0 = diagonalError a α β 0 :=
    ((diagonalError_zero_eq_sideError_zero_iff ha (le_of_lt hα_pos) hβ_pos).mpr hβ).symm
  have hu_sq1 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  have hu_one_sub : 0 ≤ 1 - u ^ 2 := by linarith
  have hupper : sideError a α u ≤ diagonalError a α β 0 := by
    have hid : sideError a α u - ((1 - u ^ 2) * sideError a α 0 + u ^ 2 * sideError a α 1) =
        -u ^ 2 * (1 - u ^ 2) * (1 - a ^ 2) * (1 - 2 * α) ^ 2 / 4 := by
      simp only [sideError_apply]; ring
    rw [sideError_one, hM_eq_fs0] at hid
    have hsq : 0 ≤ u ^ 2 * (1 - u ^ 2) * (1 - a ^ 2) * (1 - 2 * α) ^ 2 / 4 := by positivity
    nlinarith [sq_nonneg u, hM_pos]
  have hlower : -diagonalError a α β 0 ≤ sideError a α u := by
    rcases le_total (1 / (2 * (1 - a ^ 2))) α with hα_ge | hα_le
    · have hmon : sideError a (1 / (2 * (1 - a ^ 2))) u ≤ sideError a α u := by
        have hid : sideError a α u - sideError a (1 / (2 * (1 - a ^ 2))) u =
            (1 - a ^ 2) * (1 - u ^ 2) * (α - 1 / (2 * (1 - a ^ 2))) *
              (1 + u ^ 2 + (α + 1 / (2 * (1 - a ^ 2))) * (1 - u ^ 2)) := by
          simp only [sideError_apply]; ring
        have hpos1 : 0 < 1 / (2 * (1 - a ^ 2)) := by positivity
        have hnonneg : 0 ≤ (1 - a ^ 2) * (1 - u ^ 2) * (α - 1 / (2 * (1 - a ^ 2))) *
            (1 + u ^ 2 + (α + 1 / (2 * (1 - a ^ 2))) * (1 - u ^ 2)) := by
          have : 0 ≤ α - 1 / (2 * (1 - a ^ 2)) := sub_nonneg.mpr hα_ge
          positivity
        linarith
      have hbd : 0 ≤ sideError a (1 / (2 * (1 - a ^ 2))) u := by
        have hid : sideError a (1 / (2 * (1 - a ^ 2))) u =
            a ^ 4 * (1 - u ^ 2) ^ 2 / (4 * (1 - a ^ 2)) := by
          simp only [sideError_apply]; have hne : 1 - a ^ 2 ≠ 0 := ne_of_gt hux; field_simp; ring
        rw [hid]; positivity
      linarith
    · have hs_sq : Real.sqrt (1 - 2 * a ^ 2) ^ 2 = 1 - 2 * a ^ 2 := Real.sq_sqrt hu2x
      have hr_sq : Real.sqrt (1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (le_of_lt hux)
      have hsr_ub1 : Real.sqrt (1 - 2 * a ^ 2) * Real.sqrt (1 - a ^ 2) ≤
          1 - 3 / 2 * a ^ 2 := (sqrt_prod_bounds ha).2
      have hsr_ub2 : Real.sqrt (1 - 2 * a ^ 2) * Real.sqrt (1 - a ^ 2) ≤
          1 - 3 / 2 * a ^ 2 - (a ^ 2) ^ 2 / 8 := by
        have hsr_sq : (Real.sqrt (1 - 2 * a ^ 2) * Real.sqrt (1 - a ^ 2)) ^ 2 =
            (1 - 2 * a ^ 2) * (1 - a ^ 2) := by
          calc (Real.sqrt (1 - 2 * a ^ 2) * Real.sqrt (1 - a ^ 2)) ^ 2
              = Real.sqrt (1 - 2 * a ^ 2) ^ 2 * Real.sqrt (1 - a ^ 2) ^ 2 := by ring
            _ = (1 - 2 * a ^ 2) * (1 - a ^ 2) := by rw [hs_sq, hr_sq]
        have hlow0 : 0 ≤ 1 - 3 / 2 * a ^ 2 - (a ^ 2) ^ 2 / 8 := by nlinarith
        have hdiff : (1 - 3 / 2 * a ^ 2 - (a ^ 2) ^ 2 / 8) ^ 2 -
            (Real.sqrt (1 - 2 * a ^ 2) * Real.sqrt (1 - a ^ 2)) ^ 2 =
            (a ^ 2) ^ 3 * (24 + a ^ 2) / 64 := by rw [hsr_sq]; ring
        have hpos : 0 ≤ (1 - 3 / 2 * a ^ 2 - (a ^ 2) ^ 2 / 8) ^ 2 -
            (Real.sqrt (1 - 2 * a ^ 2) * Real.sqrt (1 - a ^ 2)) ^ 2 := by
          rw [hdiff]; positivity
        nlinarith [Real.sqrt_nonneg (1 - 2 * a ^ 2), Real.sqrt_nonneg (1 - a ^ 2)]
      have hdiag_low := (abs_le.mp (hmin_diag u hu)).1
      have hfs_ge_fd : diagonalError a α β u ≤ sideError a α u := by
        rw [hβ, sideError_apply, diagonalError_apply, equalCenterBeta_apply]
        have hα_le' : 2 * (1 - a ^ 2) * α ≤ 1 := by
          have h := (le_div_iff₀ (by linarith)).mp hα_le
          linarith
        generalize hx : a ^ 2 = x at hx0 hx1 hux hu2x hs_sq hr_sq hsr_ub1 hsr_ub2 hα_le'
        generalize hs : Real.sqrt (1 - 2 * x) = s at hs_sq hsr_ub1 hsr_ub2
        generalize hr : Real.sqrt (1 - x) = r at hr_sq hsr_ub1 hsr_ub2
        obtain ⟨w, hw_def⟩ : ∃ w, w = 2 * (1 - x) * (α - 1 / 2) / x := ⟨_, rfl⟩
        have hw0 : 0 ≤ w := by
          rw [hw_def]
          have : 0 ≤ α - 1 / 2 := by linarith
          positivity
        have hw1 : w ≤ 1 := by rw [hw_def, div_le_one hx0]; linarith
        have hα_w : α = x / (2 * (1 - x)) * w + 1 / 2 := by
          rw [hw_def]; have hx_ne : x ≠ 0 := ne_of_gt hx0
          have hux_ne : 1 - x ≠ 0 := ne_of_gt hux; field_simp; ring
        have h1 : x * u ^ 2
              + (1 - x) * ((1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2) ^ 2 - 1
            - (2 * (a * u * (1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2) ^ 2
              + ((s * (1 + u ^ 2) ^ 2 + 4 * α * s * (1 - u ^ 4)
                  + (2 * r * (1 + 2 * α) - s * (1 + 4 * α)) * (1 - u ^ 2) ^ 2) / 4) ^ 2
              - 1) =
            u ^ 2 * (1 - u ^ 2) *
              (2 * (1 - s * r - 3 / 2 * x) * (1 - u ^ 2) * (2 - u ^ 2) + x) * (1 - w)
            + (u ^ 2 * (1 - u ^ 2) ^ 2 / (1 - x)) *
              ((1 - s * r - 3 / 2 * x) * (4 - 2 * u ^ 2 - x * u ^ 2) + x ^ 2 * u ^ 2 / 2) *
              w * (1 - w)
            + (u ^ 2 * (1 - u ^ 2) ^ 2 / (4 * (1 - x) ^ 2)) *
              ((1 - s * r - 3 / 2 * x - x ^ 2 / 8) * (8 - 4 * x) * (2 - x - u ^ 2)
                + 1 / 2 * x ^ 3 * (x + 3 * u ^ 2)) * w ^ 2 := by
          rw [hα_w]; have hux_ne : 1 - x ≠ 0 := ne_of_gt hux
          field_simp; ring_nf; rw [hs_sq, hr_sq, hx]; ring
        have ha1 : 0 ≤ 1 - s * r - 3 / 2 * x := by linarith only [hsr_ub1]
        have ha2 : 0 ≤ 1 - s * r - 3 / 2 * x - x ^ 2 / 8 := by linarith only [hsr_ub2]
        have ha3 : 0 ≤ 2 - u ^ 2 := by linarith only [hu_sq1]
        have ha4 : 0 ≤ 4 - 2 * u ^ 2 - x * u ^ 2 := by nlinarith only [hx0, hx1, hu_sq1]
        have ha5 : 0 ≤ 8 - 4 * x := by linarith only [hx1]
        have ha6 : 0 ≤ 2 - x - u ^ 2 := by linarith only [hx1, hu_sq1]
        have ha7 : 0 ≤ 1 - w := by linarith only [hw1]
        have hb1 : 0 ≤ 2 * (1 - s * r - 3 / 2 * x) * (1 - u ^ 2) * (2 - u ^ 2) + x := by
          positivity
        have hb2 : 0 ≤ (1 - s * r - 3 / 2 * x) * (4 - 2 * u ^ 2 - x * u ^ 2) +
            x ^ 2 * u ^ 2 / 2 := by positivity
        have hb3 : 0 ≤ (1 - s * r - 3 / 2 * x - x ^ 2 / 8) * (8 - 4 * x) * (2 - x - u ^ 2) +
            1 / 2 * x ^ 3 * (x + 3 * u ^ 2) := by positivity
        have ht1 : 0 ≤ u ^ 2 * (1 - u ^ 2) *
            (2 * (1 - s * r - 3 / 2 * x) * (1 - u ^ 2) * (2 - u ^ 2) + x) * (1 - w) :=
          mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg u) hu_one_sub) hb1) ha7
        have ht2 : 0 ≤ (u ^ 2 * (1 - u ^ 2) ^ 2 / (1 - x)) *
            ((1 - s * r - 3 / 2 * x) * (4 - 2 * u ^ 2 - x * u ^ 2) + x ^ 2 * u ^ 2 / 2) *
            w * (1 - w) :=
          mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg
            (mul_nonneg (sq_nonneg u) (sq_nonneg (1 - u ^ 2))) (le_of_lt hux)) hb2) hw0) ha7
        have ht3 : 0 ≤ (u ^ 2 * (1 - u ^ 2) ^ 2 / (4 * (1 - x) ^ 2)) *
            ((1 - s * r - 3 / 2 * x - x ^ 2 / 8) * (8 - 4 * x) * (2 - x - u ^ 2)
              + 1 / 2 * x ^ 3 * (x + 3 * u ^ 2)) * w ^ 2 :=
          mul_nonneg (mul_nonneg (div_nonneg
            (mul_nonneg (sq_nonneg u) (sq_nonneg (1 - u ^ 2))) (by positivity)) hb3) (sq_nonneg w)
        linarith only [h1, ht1, ht2, ht3]
      linarith only [hdiag_low, hfs_ge_fd]
  rw [abs_le]
  exact ⟨hlower, hupper⟩

/-- **Equioscillation algorithm characterization** (Section 3, lines 662–673): if `β = β₀(α)`
matches the center errors `f_d(0, α, β) = f_s(0, α)` and `(u₀, α) ∈ (0, 1) × (α_l, α_r)`
solves the equioscillation condition `f_d(0, α, β) + f_d(u₀, α, β) = 0` with
`|f_d(u, α, β)| ≤ f_d(0, α, β)` on `[-1, 1]`, then `(α, β)` is globally minimax optimal on
`[-1, 1]^2`. -/
theorem equioscillationSystem_characterization {a α β u₀ : ℝ}
    (ha : IsAdmissibleSquareParam a)
    (hα : α ∈ Set.Ioo ((1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)))
      ((1 + a ^ 4 / 5) / (2 * (1 - a ^ 2))))
    (hβ : β = equalCenterBeta a α)
    (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hequi : diagonalError a α β 0 + diagonalError a α β u₀ = 0)
    (hmin_diag : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      |diagonalError a α β u| ≤ diagonalError a α β 0) :
    IsOptimalPatchPair a α β := by
  have hx0 : 0 < a ^ 2 := sq_pos_of_pos ha.pos
  have hx1 : a ^ 2 ≤ 1 / 2 := ha.sq_le_half
  have hux : 0 < 1 - a ^ 2 := ha.one_sub_sq_pos
  have hα_half : 1 / 2 < α := by
    have h1 : 1 / 2 < (1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)) := by
      rw [lt_div_iff₀ (by linarith)]
      have ha4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
      nlinarith
    linarith [hα.1]
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := hβ ▸ equalCenterBeta_pos ha (le_of_lt hα_pos)
  have hM_eq_fs0 : sideError a α 0 = diagonalError a α β 0 :=
    ((diagonalError_zero_eq_sideError_zero_iff ha (le_of_lt hα_pos) hβ_pos).mpr hβ).symm
  have hM_pos : 0 < diagonalError a α β 0 := by
    rw [← hM_eq_fs0, sideError_zero]
    have h1 : (1 - a ^ 2) * ((1 + 2 * ((1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)))) / 2) ^ 2 - 1 =
        a ^ 4 * (5 + 10 * a ^ 2 + a ^ 4) / (100 * (1 - a ^ 2)) := by
      have hne : 1 - a ^ 2 ≠ 0 := ne_of_gt hux; field_simp; ring
    have ha4 : 0 < a ^ 4 := pow_pos ha.pos 4
    have h2 : 0 < a ^ 4 * (5 + 10 * a ^ 2 + a ^ 4) / (100 * (1 - a ^ 2)) := by positivity
    have h3 : (1 + 2 * ((1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)))) / 2 < (1 + 2 * α) / 2 := by
      linarith [hα.1]
    have h4 : 0 < (1 + 2 * ((1 - a ^ 4 / 5) / (2 * (1 - a ^ 2)))) / 2 := by
      have ha4_lt : 0 < 1 - a ^ 4 / 5 := by
        have : a ^ 4 = (a ^ 2) ^ 2 := by ring
        nlinarith only [hx0, hx1, this]
      positivity
    nlinarith
  have hside_le : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |sideError a α u| ≤ diagonalError a α β 0 :=
    fun _ hu ↦ equioscillation_sideError_abs_le ha hα hβ hM_pos hmin_diag hu
  have hangle_max : angleMaxSimplifiedError a α β = diagonalError a α β 0 := by
    rw [angleMaxSimplifiedError_def]
    have hne_angle :
        {r : ℝ | ∃ p ∈ angleSet, r = |simplifiedRadialError a α β p.1 p.2|}.Nonempty :=
      ⟨|simplifiedRadialError a α β 0 0|, ⟨(0, 0),
        (mem_angleSet_iff _).mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
          Or.inl rfl⟩,
        rfl⟩⟩
    apply le_antisymm
    · refine csSup_le hne_angle ?_
      rintro r ⟨⟨u, v⟩, hp, rfl⟩
      rw [mem_angleSet_iff] at hp
      rcases hp with ⟨hu, hv, hbranch⟩
      dsimp only at hu hv hbranch
      rcases hbranch with hdiag | hside
      · rw [← hdiag, simplifiedRadialError_diagonal]
        exact hmin_diag u hu
      · rw [hside, simplifiedRadialError_side ha]
        exact hside_le u hu
    · have h0 : |simplifiedRadialError a α β 0 0| ≤
          sSup {r : ℝ | ∃ p ∈ angleSet, r = |simplifiedRadialError a α β p.1 p.2|} :=
        le_csSup (bddAbove_angle_simplifiedRadialError a α β) ⟨(0, 0),
          (mem_angleSet_iff _).mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
            Or.inl rfl⟩,
          rfl⟩
      rw [simplifiedRadialError_diagonal, abs_of_pos hM_pos] at h0
      exact h0
  have hopt_angle : IsOptimalAnglePair a α β := by
    rw [isOptimalAnglePair_iff]
    refine ⟨hα_pos, hβ_pos, fun α' hα' β' hβ' ↦ ?_⟩
    rw [hangle_max]
    by_contra hlt
    push Not at hlt
    have hfs0' : |sideError a α' 0| < diagonalError a α β 0 := by
      have h1 : |simplifiedRadialError a α' β' 0 (-1)| ≤ angleMaxSimplifiedError a α' β' := by
        rw [angleMaxSimplifiedError_def]
        exact le_csSup (bddAbove_angle_simplifiedRadialError a α' β') ⟨(0, -1),
          (mem_angleSet_iff (0, -1)).mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
            Or.inr rfl⟩,
          rfl⟩
      rw [simplifiedRadialError_side ha] at h1
      linarith
    have hfd0' : |diagonalError a α' β' 0| < diagonalError a α β 0 := by
      have h1 : |simplifiedRadialError a α' β' 0 0| ≤ angleMaxSimplifiedError a α' β' := by
        rw [angleMaxSimplifiedError_def]
        exact le_csSup (bddAbove_angle_simplifiedRadialError a α' β') ⟨(0, 0),
          (mem_angleSet_iff (0, 0)).mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
            Or.inl rfl⟩,
          rfl⟩
      rw [simplifiedRadialError_diagonal] at h1
      linarith
    have hfdu0' : |diagonalError a α' β' u₀| < diagonalError a α β 0 := by
      have h1 : |simplifiedRadialError a α' β' u₀ u₀| ≤ angleMaxSimplifiedError a α' β' := by
        rw [angleMaxSimplifiedError_def]
        exact le_csSup (bddAbove_angle_simplifiedRadialError a α' β') ⟨(u₀, u₀),
          (mem_angleSet_iff (u₀, u₀)).mpr
            ⟨⟨by dsimp; linarith [hu₀.1], by dsimp; linarith [hu₀.2]⟩,
              ⟨by dsimp; linarith [hu₀.1], by dsimp; linarith [hu₀.2]⟩, Or.inl rfl⟩,
          rfl⟩
      rw [simplifiedRadialError_diagonal] at h1
      linarith
    have hα'_lt : α' < α := by
      have hfs_lt : sideError a α' 0 < sideError a α 0 := by
        rw [hM_eq_fs0]; exact (abs_lt.mp hfs0').2
      rw [sideError_zero, sideError_zero] at hfs_lt
      have hpos1 : 0 < (1 + 2 * α') / 2 := by linarith
      have hpos2 : 0 < (1 + 2 * α) / 2 := by linarith
      have hsq : ((1 + 2 * α') / 2) ^ 2 < ((1 + 2 * α) / 2) ^ 2 := by
        nlinarith only [hfs_lt, hux]
      nlinarith only [hsq, hpos1, hpos2]
    have hβ_diff : β' - β < 4 * Real.sqrt (1 - 2 * a ^ 2) * (α - α') := by
      have hfd0_lt : diagonalError a α' β' 0 < diagonalError a α β 0 := (abs_lt.mp hfd0').2
      rw [diagonalError_zero, diagonalError_zero] at hfd0_lt
      have hs0' : 0 ≤ Real.sqrt (1 - 2 * a ^ 2) := Real.sqrt_nonneg _
      have hpos1 : 0 < (Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α') + β') / 4 := by positivity
      have hpos2 : 0 < (Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α) + β) / 4 := by positivity
      have hlin : (Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α') + β') / 4 <
          (Real.sqrt (1 - 2 * a ^ 2) * (1 + 4 * α) + β) / 4 := by
        nlinarith only [hfd0_lt, hpos1, hpos2]
      linarith
    have hu₀_pos : 0 < u₀ := hu₀.1
    have hu0_1 : u₀ ^ 2 < 1 := by nlinarith [hu₀.1, hu₀.2]
    have hu0_pos : 0 < u₀ ^ 2 := sq_pos_of_pos hu₀.1
    have hu0_sub : 0 < 1 - u₀ ^ 2 := by linarith
    have hs0' : 0 ≤ Real.sqrt (1 - 2 * a ^ 2) := Real.sqrt_nonneg _
    have hZ_le : Real.sqrt (1 - 2 * a ^ 2) * (1 + u₀ ^ 2) ^ 2
          + 4 * α' * Real.sqrt (1 - 2 * a ^ 2) * (1 - u₀ ^ 4) + β' * (1 - u₀ ^ 2) ^ 2 ≤
        Real.sqrt (1 - 2 * a ^ 2) * (1 + u₀ ^ 2) ^ 2
          + 4 * α * Real.sqrt (1 - 2 * a ^ 2) * (1 - u₀ ^ 4) + β * (1 - u₀ ^ 2) ^ 2 := by
      have hdiff_Z :
          (Real.sqrt (1 - 2 * a ^ 2) * (1 + u₀ ^ 2) ^ 2
            + 4 * α' * Real.sqrt (1 - 2 * a ^ 2) * (1 - u₀ ^ 4) + β' * (1 - u₀ ^ 2) ^ 2)
          - (Real.sqrt (1 - 2 * a ^ 2) * (1 + u₀ ^ 2) ^ 2
            + 4 * α * Real.sqrt (1 - 2 * a ^ 2) * (1 - u₀ ^ 4) + β * (1 - u₀ ^ 2) ^ 2) =
          (β' - β - 4 * Real.sqrt (1 - 2 * a ^ 2) * (α - α')) * (1 - u₀ ^ 2) ^ 2
            - 8 * Real.sqrt (1 - 2 * a ^ 2) * (α - α') * u₀ ^ 2 * (1 - u₀ ^ 2) := by ring
      have ht1 : (β' - β - 4 * Real.sqrt (1 - 2 * a ^ 2) * (α - α')) * (1 - u₀ ^ 2) ^ 2 ≤ 0 := by
        have : β' - β - 4 * Real.sqrt (1 - 2 * a ^ 2) * (α - α') < 0 := by linarith
        nlinarith only [this, sq_pos_of_pos hu0_sub]
      have ht2 : 0 ≤ 8 * Real.sqrt (1 - 2 * a ^ 2) * (α - α') * u₀ ^ 2 * (1 - u₀ ^ 2) := by
        have : 0 < α - α' := sub_pos.mpr hα'_lt
        positivity
      linarith only [hdiff_Z, ht1, ht2]
    have hfdu0_lt : diagonalError a α' β' u₀ < diagonalError a α β u₀ := by
      rw [diagonalError_apply, diagonalError_apply]
      have ha_pos : 0 < a := ha.pos
      have h1 : 0 < a * u₀ * (1 + u₀ ^ 2 + 2 * α' * (1 - u₀ ^ 2)) / 2 := by positivity
      have h2 : a * u₀ * (1 + u₀ ^ 2 + 2 * α' * (1 - u₀ ^ 2)) / 2 <
          a * u₀ * (1 + u₀ ^ 2 + 2 * α * (1 - u₀ ^ 2)) / 2 := by
        have : 0 < a * u₀ * (1 - u₀ ^ 2) := by positivity
        nlinarith only [this, hα'_lt]
      have hZ_nonneg : 0 ≤ Real.sqrt (1 - 2 * a ^ 2) * (1 + u₀ ^ 2) ^ 2
          + 4 * α' * Real.sqrt (1 - 2 * a ^ 2) * (1 - u₀ ^ 4) + β' * (1 - u₀ ^ 2) ^ 2 := by
        have : 0 ≤ 1 - u₀ ^ 4 := by nlinarith only [hu0_pos, hu0_1]
        positivity
      nlinarith only [h1, h2, hZ_nonneg, hZ_le]
    have hlow' := (abs_lt.mp hfdu0').1
    linarith
  exact isOptimalPatchPair_of_isOptimalAnglePair_bracket ha hopt_angle hβ
    ⟨le_of_lt hα.1, le_of_lt hα.2⟩

end Papers.arxiv_2303_04434
