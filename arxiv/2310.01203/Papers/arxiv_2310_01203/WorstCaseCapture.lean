module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braulio Mora, Alexander Von Moll, Isaac
   Weintraub, David W. Casbeer, and Animesh Chakravarthy, "Escape from an Orbiting Pursuer with a
   Nonzero Capture Radius", arXiv:2310.01203 (v1), https://arxiv.org/abs/2310.01203v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_01203.Kinematics

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.Compact

/-!
# Touch-and-Go Capture and Worst-Case Capture Variational Analysis

Touch-and-go capture conditions, half-circle geometric offset bounds, compact variational
optimization of the maximum angular capture range, non-wrapping optimality, the exit-point versus
touch-and-go worst-case capture dichotomy, parametric monotonicity, and concrete benchmark
witnesses for `arXiv:2310.01203v1`, proved in Lean with standard axioms on
`EuclideanSpace ℝ (Fin 2)`:

* **Touch-and-go capture**: predicate `IsTouchAndGoCapture` encoding interior capture time
  `t ∈ (0, exitTime)`, exact boundary contact `losDist = ρ`, zero distance rate `Ṙ_PE(t) = 0`, and
  global grazing minimum `ρ ≤ losDist` across `[0, exitTime]`, together with Fermat's interior
  grazing derivative theorem `hasDerivAt_zero_of_local_grazing`, relative velocity angle
  characterization `isTouchAndGoCapture_cos_eq`, and speed-normalization invariance.
* **Geometric half-circle bound and unique offset lift**: whenever `‖pE0‖ + ρ < R` and `0 ≤ ρ`,
  every ring point `P ∈ containmentRing R` capturing the evader on `[0, exitTime]` satisfies the
  strictly positive inner-product lower bound `R * (R - ρ) ≤ ⟪exitPoint pE0 R ψE, P⟫_ℝ`
  (`inner_exitPoint_ge_of_capture`, `inner_exitPoint_pos_of_capture`), yielding a unique angular
  offset `φ ∈ (-π / 2, π / 2)` from the exit-point ray (`existsUnique_offset_of_capture`).
* **Worst-case capture variational problem and non-wrapping optimality**: compact configuration
  space `captureConfigSet`, linear angular-range objective `captureConfigObjective`, supremum
  `worstCaseRange`, and worst-case initial angle `worstCaseInitialAngle`, with compactness,
  nonemptiness, attainment of the maximum, feasibility of `worstCaseInitialAngle`, and exact
  non-wrapping optimality (`not_capturesBeforeEscape_of_range_gt_worstCaseRange`,
  `le_worstCaseRange_of_capturesBeforeEscape`).
* **Worst-case capture dichotomy and analytic criterion**: exact boundary contact
  `losDist_eq_rho_of_maximizer` at every maximizer, global trajectory grazing
  `losDist_ge_rho_of_worstCaseInitialAngle`, the dichotomy `worstCase_exc_or_touchAndGo` proving
  that every worst-case capture is either exit-point capture (`t* = exitTime`,
  `φ* = chordOffsetAngle R ρ`) or interior touch-and-go capture (`IsTouchAndGoCapture`), and the
  analytic exit-rate criterion `touchAndGo_of_pos_exit_losRate`.
* **Speed normalization, parametric monotonicity, point-capture limit, and benchmarks**:
  invariance under normalizing `(vP, vE)` to `(speedRatio vP vE, 1)`, monotonicity in `ρ` and `vP`,
  point-capture (`ρ = 0`) collapse to exit-point capture, and benchmark witnesses on
  `R = 1, ρ = 1 / 2, vP = 1 / 2, vE = 1, a = -1, pE0 = evaderAxisInit (2 / 5)` inhabiting both the
  touch-and-go (`ψE = 3 * π / 2`) and exit-point (`ψE = 0`) worst-case regimes.

## Main declarations

* `Papers.arxiv_2310_01203.IsTouchAndGoCapture`,
  `Papers.arxiv_2310_01203.IsTouchAndGoCapture.capturesAt`,
  `Papers.arxiv_2310_01203.IsTouchAndGoCapture.capturesBeforeEscape`,
  `Papers.arxiv_2310_01203.hasDerivAt_zero_of_local_grazing`,
  `Papers.arxiv_2310_01203.isTouchAndGoCapture_iff_grazing`,
  `Papers.arxiv_2310_01203.isTouchAndGoCapture_cos_eq`,
  `Papers.arxiv_2310_01203.isTouchAndGoCapture_iff_normalized`.
* `Papers.arxiv_2310_01203.inner_exitPoint_ge_of_capture`,
  `Papers.arxiv_2310_01203.inner_exitPoint_pos_of_capture`,
  `Papers.arxiv_2310_01203.existsUnique_offset_of_capture`.
* `Papers.arxiv_2310_01203.captureConfigSet`,
  `Papers.arxiv_2310_01203.captureConfigObjective`,
  `Papers.arxiv_2310_01203.worstCaseRange`,
  `Papers.arxiv_2310_01203.worstCaseInitialAngle`,
  `Papers.arxiv_2310_01203.isCompact_captureConfigSet`,
  `Papers.arxiv_2310_01203.captureConfigSet_nonempty`,
  `Papers.arxiv_2310_01203.exists_maximizer_captureConfigSet`,
  `Papers.arxiv_2310_01203.capturesBeforeEscape_worstCaseInitialAngle`,
  `Papers.arxiv_2310_01203.not_capturesBeforeEscape_of_range_gt_worstCaseRange`,
  `Papers.arxiv_2310_01203.le_worstCaseRange_of_capturesBeforeEscape`,
  `Papers.arxiv_2310_01203.worstCaseRange_ge_exit_chord`,
  `Papers.arxiv_2310_01203.worstCaseRange_lt_pi_div_two_add_two`.
* `Papers.arxiv_2310_01203.losDist_eq_rho_of_maximizer`,
  `Papers.arxiv_2310_01203.losDist_ge_rho_of_worstCaseInitialAngle`,
  `Papers.arxiv_2310_01203.worstCase_exc_or_touchAndGo`,
  `Papers.arxiv_2310_01203.exists_worstCase_exc_or_touchAndGo`,
  `Papers.arxiv_2310_01203.exists_touchAndGo_of_exit_chord_lt_worstCaseRange`,
  `Papers.arxiv_2310_01203.touchAndGo_of_pos_exit_losRate`.
* `Papers.arxiv_2310_01203.worstCaseRange_normalized`,
  `Papers.arxiv_2310_01203.worstCaseInitialAngle_normalized`,
  `Papers.arxiv_2310_01203.worstCaseRange_mono_rho`,
  `Papers.arxiv_2310_01203.worstCaseRange_mono_pursuerSpeed`,
  `Papers.arxiv_2310_01203.worstCaseRange_zero_rho`,
  `Papers.arxiv_2310_01203.benchmark_worstCase_touchAndGo_witness`,
  `Papers.arxiv_2310_01203.benchmark_worstCase_exc_witness`.

## Source correspondence

* `ContainmentRingMoraACC24.tex`:
  - Section III-A4 (`Touch-and-Go Capture`, lines 376–397): `IsTouchAndGoCapture`,
    `hasDerivAt_zero_of_local_grazing`, `isTouchAndGoCapture_iff_grazing`,
    `isTouchAndGoCapture_cos_eq`, `isTouchAndGoCapture_iff_normalized`.
  - Section III-A2 (`Exit Point Capture` non-optimality analysis, line 296):
    `touchAndGo_of_pos_exit_losRate`.
  - Section III-B (`Worst-case Capture`, lines 398–406): `inner_exitPoint_ge_of_capture`,
    `inner_exitPoint_pos_of_capture`, `existsUnique_offset_of_capture`, `captureConfigSet`,
    `captureConfigObjective`, `worstCaseRange`, `worstCaseInitialAngle`,
    `isCompact_captureConfigSet`, `captureConfigSet_nonempty`,
    `exists_maximizer_captureConfigSet`, `capturesBeforeEscape_worstCaseInitialAngle`,
    `not_capturesBeforeEscape_of_range_gt_worstCaseRange`, `losDist_eq_rho_of_maximizer`,
    `losDist_ge_rho_of_worstCaseInitialAngle`, `worstCase_exc_or_touchAndGo`,
    `benchmark_worstCase_touchAndGo_witness`, `benchmark_worstCase_exc_witness`.
  - Section IV (lines 410–423): `worstCaseRange_normalized`,
    `worstCaseRange_mono_rho`, `worstCaseRange_mono_pursuerSpeed`, `worstCaseRange_zero_rho`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_01203

open Filter Metric Set
open scoped EuclideanGeometry InnerProductSpace Real Topology

/-! ### Private Planar, Circle-Lifting, and Calculus Helpers -/

private lemma planar_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

private lemma continuous_unitDir : Continuous EuclideanGeometry.unitDir := by
  have h : EuclideanGeometry.unitDir =
      (fun q : ℝ × ℝ ↦ EuclideanGeometry.planarPoint q.1 q.2) ∘
        fun θ : ℝ ↦ (Real.cos θ, Real.sin θ) := funext EuclideanGeometry.unitDir_def
  rw [h]
  exact EuclideanGeometry.continuous_planarPoint.comp
    (Real.continuous_cos.prodMk Real.continuous_sin)

private lemma eq_smul_unitDir_arctan2 {v : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hv : ‖v‖ = R) (hR : 0 ≤ R) :
    v = R • EuclideanGeometry.unitDir (Real.arctan2 (v 1) (v 0)) := by
  have hsqrt : Real.sqrt (v 0 ^ 2 + v 1 ^ 2) = R := by
    rw [← norm_sq_fin2, Real.sqrt_sq (norm_nonneg v), hv]
  have hR_nn : 0 ≤ R := hR
  let _ := hR_nn
  apply planar_ext
  · rw [PiLp.smul_apply, smul_eq_mul, EuclideanGeometry.unitDir_apply_zero, ← hsqrt,
      Real.norm_mul_cos_arctan2]
  · rw [PiLp.smul_apply, smul_eq_mul, EuclideanGeometry.unitDir_apply_one, ← hsqrt,
      Real.norm_mul_sin_arctan2]

private lemma exitPoint_eq_smul_unitDir_arctan2 {pE0 : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hp : ‖pE0‖ < R) (ψE : ℝ) :
    exitPoint pE0 R ψE = R • EuclideanGeometry.unitDir
      (Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0)) :=
  eq_smul_unitDir_arctan2 (norm_exitPoint hp ψE) (le_trans (norm_nonneg pE0) hp.le)

private lemma unitDir_sub_mul_inj_of_abs_lt {a θF α β : ℝ} (ha : a ^ 2 = 1)
    (habs : |α - β| < 2 * Real.pi)
    (heq : EuclideanGeometry.unitDir (θF - a * α) = EuclideanGeometry.unitDir (θF - a * β)) :
    α = β := by
  have hinner : ⟪EuclideanGeometry.unitDir (θF - a * α),
      EuclideanGeometry.unitDir (θF - a * β)⟫_ℝ = 1 := by
    rw [heq, EuclideanGeometry.inner_unitDir_unitDir, sub_self, Real.cos_zero]
  rw [EuclideanGeometry.inner_unitDir_unitDir] at hinner
  have hcos : Real.cos (α - β) = 1 := by
    rcases sq_eq_one_iff.mp ha with rfl | rfl
    · rw [show θF - 1 * α - (θF - 1 * β) = -(α - β) by ring, Real.cos_neg] at hinner
      exact hinner
    · rw [show θF - -1 * α - (θF - -1 * β) = α - β by ring] at hinner
      exact hinner
  have hbounds := abs_lt.mp habs
  linarith [(Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hbounds.1]) hbounds.2).mp hcos]

private lemma pursuerAngle_sub_mul (R vP a θF δ t : ℝ) :
    pursuerAngle R vP a (θF - a * δ) t = θF - a * (δ - (vP / R) * t) := by
  rw [pursuerAngle_def]; ring

private lemma pursuerPos_sub_mul (R vP a θF δ t : ℝ) :
    pursuerPos R vP a (θF - a * δ) t =
      R • EuclideanGeometry.unitDir (θF - a * (δ - (vP / R) * t)) := by
  rw [pursuerPos_def, pursuerAngle_sub_mul]

private lemma chordOffsetAngle_le_pi_div_three {R c : ℝ} (hR : 0 < R) (hc0 : 0 ≤ c) (hc : c ≤ R) :
    chordOffsetAngle R c ≤ Real.pi / 3 := by
  have h2R : 0 < 2 * R := by positivity
  have hdiv : c / (2 * R) ≤ Real.sin (Real.pi / 6) := by
    rw [Real.sin_pi_div_six]; exact (div_le_div_iff₀ h2R zero_lt_two).mpr (by linarith)
  have harc := Real.monotone_arcsin hdiv
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at harc
  let _ := hc0
  rw [chordOffsetAngle_def]; linarith

/-! ### Section 1: Touch-and-Go Capture -/

/-- Touch-and-go capture at interior time `t`: capture occurs strictly inside the open escape
interval `(0, exitTime pE0 R vE ψE)`, the line-of-sight distance at `t` equals `ρ`, the time
derivative of the line-of-sight distance vanishes at `t`, and `ρ` is a global minimum of the
line-of-sight distance across `[0, exitTime pE0 R vE ψE]`. -/
def IsTouchAndGoCapture (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE a ψE θP0 t : ℝ) : Prop :=
  t ∈ Set.Ioo 0 (exitTime pE0 R vE ψE) ∧
    losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) = ρ ∧
    HasDerivAt (fun s ↦ losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s)) 0 t ∧
    ∀ s ∈ Set.Icc 0 (exitTime pE0 R vE ψE),
      ρ ≤ losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s)

/-- Definitional unfolding of `IsTouchAndGoCapture`. -/
theorem isTouchAndGoCapture_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE a ψE θP0 t : ℝ) :
    IsTouchAndGoCapture pE0 R ρ vP vE a ψE θP0 t =
      (t ∈ Set.Ioo 0 (exitTime pE0 R vE ψE) ∧
        losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) = ρ ∧
        HasDerivAt (fun s ↦ losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s)) 0 t ∧
        ∀ s ∈ Set.Icc 0 (exitTime pE0 R vE ψE),
          ρ ≤ losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s)) := by
  rw [IsTouchAndGoCapture]

@[grind =]
theorem isTouchAndGoCapture_iff {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vP vE a ψE θP0 t : ℝ} :
    IsTouchAndGoCapture pE0 R ρ vP vE a ψE θP0 t ↔
      t ∈ Set.Ioo 0 (exitTime pE0 R vE ψE) ∧
        losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) = ρ ∧
        HasDerivAt (fun s ↦ losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s)) 0 t ∧
        ∀ s ∈ Set.Icc 0 (exitTime pE0 R vE ψE),
          ρ ≤ losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s) := by
  rw [isTouchAndGoCapture_def]

/-- Every touch-and-go capture at time `t` satisfies `CapturesAt` at `t`. -/
theorem IsTouchAndGoCapture.capturesAt {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE θP0 t : ℝ} (h : IsTouchAndGoCapture pE0 R ρ vP vE a ψE θP0 t) :
    CapturesAt pE0 R ρ vP vE a ψE θP0 t := by
  rw [capturesAt_iff]; exact ⟨Set.Ioo_subset_Icc_self h.1, h.2.1.le⟩

/-- Every touch-and-go capture witnesses `CapturesBeforeEscape`. -/
theorem IsTouchAndGoCapture.capturesBeforeEscape {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE θP0 t : ℝ} (h : IsTouchAndGoCapture pE0 R ρ vP vE a ψE θP0 t) :
    CapturesBeforeEscape pE0 R ρ vP vE a ψE θP0 := by
  rw [capturesBeforeEscape_iff]; exact ⟨t, h.capturesAt⟩

/-- **Fermat's interior grazing theorem**: if `R ≠ 0`, `a ^ 2 = 1`, `0 < ρ`, and the line-of-sight
distance attains the global lower bound `ρ` over `[0, exitTime pE0 R vE ψE]` at an interior instant
`t ∈ (0, exitTime pE0 R vE ψE)`, then the distance rate automatically vanishes at `t`. -/
theorem hasDerivAt_zero_of_local_grazing {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE θP0 t : ℝ} (hR : R ≠ 0) (ha : a ^ 2 = 1) (hρ : 0 < ρ)
    (ht : t ∈ Set.Ioo 0 (exitTime pE0 R vE ψE))
    (hdist : losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) = ρ)
    (hmin : ∀ s ∈ Set.Icc 0 (exitTime pE0 R vE ψE),
      ρ ≤ losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s)) :
    HasDerivAt (fun s ↦ losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s)) 0 t := by
  have hne : losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) ≠ 0 := by linarith
  have hd := hasDerivAt_losDist (pE0 := pE0) (vE := vE) (ψE := ψE) (vP := vP) (θP0 := θP0)
    (t := t) hR ha hne
  have hloc : IsLocalMin
      (fun s ↦ losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s)) t := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact hdist.trans_le (hmin s hs)
  rwa [hloc.hasDerivAt_eq_zero hd] at hd

/-- Under `R ≠ 0`, `a ^ 2 = 1`, and `0 < ρ`, `IsTouchAndGoCapture` is equivalent to interior
contact `losDist = ρ` together with the grazing bound `ρ ≤ losDist` across
`[0, exitTime pE0 R vE ψE]`. -/
theorem isTouchAndGoCapture_iff_grazing {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE θP0 t : ℝ} (hR : R ≠ 0) (ha : a ^ 2 = 1) (hρ : 0 < ρ) :
    IsTouchAndGoCapture pE0 R ρ vP vE a ψE θP0 t ↔
      t ∈ Set.Ioo 0 (exitTime pE0 R vE ψE) ∧
        losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) = ρ ∧
        ∀ s ∈ Set.Icc 0 (exitTime pE0 R vE ψE),
          ρ ≤ losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s) :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.2⟩,
    fun ⟨ht, hdist, hmin⟩ ↦ ⟨ht, hdist, hasDerivAt_zero_of_local_grazing hR ha hρ ht hdist hmin,
      hmin⟩⟩

/-- Relative-angle characterization of `IsTouchAndGoCapture`: for `R ≠ 0`, `a ^ 2 = 1`, and
`0 < ρ`, the vanishing distance-rate condition is equivalent to equality of the line-of-sight
velocity projections `vE * cos ϕE = vP * cos σP`. -/
theorem isTouchAndGoCapture_cos_eq {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE θP0 t : ℝ} (hR : R ≠ 0) (ha : a ^ 2 = 1) (hρ : 0 < ρ) :
    IsTouchAndGoCapture pE0 R ρ vP vE a ψE θP0 t ↔
      t ∈ Set.Ioo 0 (exitTime pE0 R vE ψE) ∧
        losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) = ρ ∧
        vE * Real.cos (evaderRelAngle ψE
            (losAngle (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t))) =
          vP * Real.cos (pursuerRelAngle
            (pursuerHeading (pursuerAngle R vP a θP0 t) a)
            (losAngle (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t))) ∧
        ∀ s ∈ Set.Icc 0 (exitTime pE0 R vE ψE),
          ρ ≤ losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s) := by
  rw [isTouchAndGoCapture_iff]
  constructor
  · rintro ⟨ht, hdist, hd0, hmin⟩
    have hne : losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) ≠ 0 := by linarith
    have hd := hasDerivAt_losDist (pE0 := pE0) (vE := vE) (ψE := ψE) (vP := vP) (θP0 := θP0)
      (t := t) hR ha hne
    exact ⟨ht, hdist, sub_eq_zero.mp (hd.unique hd0), hmin⟩
  · rintro ⟨ht, hdist, hcos, hmin⟩
    have hne : losDist (pursuerPos R vP a θP0 t) (evaderPos pE0 vE ψE t) ≠ 0 := by linarith
    have hd := hasDerivAt_losDist (pE0 := pE0) (vE := vE) (ψE := ψE) (vP := vP) (θP0 := θP0)
      (t := t) hR ha hne
    rw [sub_eq_zero.mpr hcos] at hd
    exact ⟨ht, hdist, hd, hmin⟩

/-- Time-rescaling equivalence for `IsTouchAndGoCapture` under normalizing speeds `(vP, vE)` to
`(speedRatio vP vE, 1)` when `R ≠ 0` and `0 < vE`. -/
theorem isTouchAndGoCapture_iff_normalized {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE θP0 t : ℝ} (hR : R ≠ 0) (hvE : 0 < vE) :
    IsTouchAndGoCapture pE0 R ρ vP vE a ψE θP0 t ↔
      IsTouchAndGoCapture pE0 R ρ (speedRatio vP vE) 1 a ψE θP0 (vE * t) := by
  let f := fun s ↦ losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s)
  let g := fun τ ↦ losDist (pursuerPos R (speedRatio vP vE) a θP0 τ) (evaderPos pE0 1 ψE τ)
  have hfg : ∀ s, f s = g (vE * s) := fun s ↦ by
    dsimp only [f, g]; rw [pursuerPos_normalized hR hvE.ne', ← evaderPos_normalized]
  have hgf : ∀ τ, g τ = f (vE⁻¹ * τ) := fun τ ↦ by
    rw [hfg, ← mul_assoc, mul_inv_cancel₀ hvE.ne', one_mul]
  rw [isTouchAndGoCapture_iff, isTouchAndGoCapture_iff]
  constructor
  · rintro ⟨ht, hdist, hd, hmin⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.mem_Ioo, exitTime_def, div_one]
      rw [Set.mem_Ioo, exitTime_def, lt_div_iff₀ hvE] at ht
      exact ⟨mul_pos hvE ht.1, by linarith [mul_comm t vE]⟩
    · change g (vE * t) = ρ; rwa [← hfg]
    · change HasDerivAt g 0 (vE * t)
      rw [show g = f ∘ fun τ ↦ vE⁻¹ * τ from funext hgf]
      have hid : HasDerivAt (fun τ ↦ vE⁻¹ * τ) vE⁻¹ (vE * t) := by
        simpa using (hasDerivAt_id (vE * t)).const_mul vE⁻¹
      have hd' : HasDerivAt f 0 (vE⁻¹ * (vE * t)) := by
        rwa [← mul_assoc, inv_mul_cancel₀ hvE.ne', one_mul]
      simpa using hd'.comp (vE * t) hid
    · intro τ hτ
      change ρ ≤ g τ; rw [hgf]
      refine hmin (vE⁻¹ * τ) ?_
      rw [Set.mem_Icc, exitTime_def, div_one] at hτ
      rw [Set.mem_Icc, exitTime_def, div_eq_inv_mul]
      exact ⟨mul_nonneg (inv_nonneg.mpr hvE.le) hτ.1,
        mul_le_mul_of_nonneg_left hτ.2 (inv_nonneg.mpr hvE.le)⟩
  · rintro ⟨ht, hdist, hd, hmin⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.mem_Ioo, exitTime_def, div_one] at ht
      rw [Set.mem_Ioo, exitTime_def, lt_div_iff₀ hvE]
      exact ⟨pos_of_mul_pos_right ht.1 hvE.le, by linarith [mul_comm t vE]⟩
    · change f t = ρ; rwa [hfg]
    · change HasDerivAt f 0 t
      rw [show f = g ∘ fun s ↦ vE * s from funext hfg]
      have hid : HasDerivAt (fun s ↦ vE * s) vE t := by simpa using (hasDerivAt_id t).const_mul vE
      simpa using hd.comp t hid
    · intro s hs
      change ρ ≤ f s; rw [hfg]
      refine hmin (vE * s) ?_
      rw [Set.mem_Icc, exitTime_def, le_div_iff₀ hvE] at hs
      rw [Set.mem_Icc, exitTime_def, div_one]
      exact ⟨mul_nonneg hvE.le hs.1, by linarith [mul_comm s vE]⟩

/-! ### Section 2: Geometric Half-Circle Bound and Unique Angular Offset Lift -/

private lemma inner_exitPoint_algebraic {R ρ r₀ d s₀ yQ yF qNorm pn pu : ℝ}
    (hr₀ : 0 ≤ r₀) (h_init : r₀ + ρ < R) (hρ : 0 ≤ ρ) (hs₀ : s₀ ≤ yQ) (hyF : yQ ≤ yF)
    (hq_ge : R - ρ ≤ qNorm) (hpE0_sq : d ^ 2 + s₀ ^ 2 = r₀ ^ 2)
    (hQ_sq : d ^ 2 + yQ ^ 2 = qNorm ^ 2) (hP_sq : pn ^ 2 + pu ^ 2 = R ^ 2)
    (hQP_ge : R * (R - ρ) ≤ d * pn + yQ * pu) :
    R * (R - ρ) ≤ d * pn + yF * pu := by
  have hR_sub : 0 < R - ρ := by linarith
  have hR : 0 < R := by linarith
  have hq_gt : r₀ < qNorm := by linarith
  have hs₀_lt_yQ_sq : s₀ ^ 2 < yQ ^ 2 := by nlinarith
  have hyQ_pos : 0 < yQ := by nlinarith
  have hd_sq : d ^ 2 ≤ r₀ ^ 2 := by nlinarith [sq_nonneg s₀]
  have hpn_sq : pn ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg pu]
  have hdpn_sq : (d * pn) ^ 2 ≤ (r₀ * R) ^ 2 := by
    calc
      (d * pn) ^ 2 = d ^ 2 * pn ^ 2 := mul_pow d pn 2
      _ ≤ r₀ ^ 2 * R ^ 2 := mul_le_mul hd_sq hpn_sq (sq_nonneg pn) (sq_nonneg r₀)
      _ = (r₀ * R) ^ 2 := (mul_pow r₀ R 2).symm
  have hdpn_le : d * pn ≤ r₀ * R := by nlinarith [mul_nonneg hr₀ hR.le]
  have hdpn_lt : d * pn < R * (R - ρ) := by nlinarith
  have hpu_pos : 0 < pu := by nlinarith
  nlinarith

/-- **Sharp half-circle inner-product bound**: whenever `‖pE0‖ + ρ < R`, `0 ≤ ρ`, and `0 < vE`, any
point `P ∈ containmentRing R` within distance `ρ` of `evaderPos pE0 vE ψE t` at any time
`t ∈ [0, exitTime pE0 R vE ψE]` satisfies `R * (R - ρ) ≤ ⟪exitPoint pE0 R ψE, P⟫_ℝ`. -/
theorem inner_exitPoint_ge_of_capture {pE0 P : EuclideanSpace ℝ (Fin 2)} {R ρ vE ψE t : ℝ}
    (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvE : 0 < vE)
    (ht : t ∈ Set.Icc 0 (exitTime pE0 R vE ψE)) (hP : P ∈ containmentRing R)
    (hcap : losDist P (evaderPos pE0 vE ψE t) ≤ ρ) :
    R * (R - ρ) ≤ ⟪exitPoint pE0 R ψE, P⟫_ℝ := by
  have hR_sub : 0 < R - ρ := by linarith [norm_nonneg pE0]
  have hP_norm : ‖P‖ = R := mem_containmentRing_iff.mp hP
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.unitDir ψE
  let n : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.unitDir (ψE + Real.pi / 2)
  have hparseval : ∀ v w : EuclideanSpace ℝ (Fin 2),
      ⟪v, w⟫_ℝ = ⟪v, n⟫_ℝ * ⟪w, n⟫_ℝ + ⟪v, u⟫_ℝ * ⟪w, u⟫_ℝ := fun v w ↦ by
    simp_rw [inner_fin2]
    simp only [u, n, EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    linear_combination -(v 0 * w 0 + v 1 * w 1) * Real.cos_sq_add_sin_sq ψE
  have hnorm_sq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = ⟪v, n⟫_ℝ ^ 2 + ⟪v, u⟫_ℝ ^ 2 :=
    fun v ↦ by rw [← real_inner_self_eq_norm_sq, hparseval]; ring
  have hun : ⟪u, n⟫_ℝ = 0 := by
    rw [EuclideanGeometry.inner_unitDir_unitDir,
      show ψE - (ψE + Real.pi / 2) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  have huu : ⟪u, u⟫_ℝ = 1 := by
    rw [EuclideanGeometry.inner_unitDir_unitDir, sub_self, Real.cos_zero]
  let Q := evaderPos pE0 vE ψE t
  let F := exitPoint pE0 R ψE
  have hQn : ⟪Q, n⟫_ℝ = ⟪pE0, n⟫_ℝ := by
    dsimp only [Q]; rw [evaderPos_def, inner_add_left, inner_smul_left, hun, mul_zero, add_zero]
  have hFn : ⟪F, n⟫_ℝ = ⟪pE0, n⟫_ℝ := by
    dsimp only [F]; rw [exitPoint_def, inner_add_left, inner_smul_left, hun, mul_zero, add_zero]
  have hyQ_eq : ⟪Q, u⟫_ℝ = ⟪pE0, u⟫_ℝ + vE * t := by
    dsimp only [Q]; rw [evaderPos_def, inner_add_left, inner_smul_left, huu]; simp
  have hyF_eq : ⟪F, u⟫_ℝ = ⟪pE0, u⟫_ℝ + exitDist pE0 R ψE := by
    dsimp only [F]; rw [exitPoint_def, inner_add_left, inner_smul_left, huu]; simp
  have hvt0 : 0 ≤ vE * t := mul_nonneg hvE.le ht.1
  have hvt_le : vE * t ≤ exitDist pE0 R ψE := by
    have hmul := mul_le_mul_of_nonneg_left ht.2 hvE.le
    rwa [exitTime_def, mul_div_cancel₀ _ hvE.ne'] at hmul
  have hQ_ge : R - ρ ≤ ‖Q‖ := by
    have htri : R ≤ ‖Q‖ + losDist P Q := by
      calc
        R = ‖P‖ := hP_norm.symm
        _ = ‖Q + (P - Q)‖ := by rw [add_sub_cancel]
        _ ≤ ‖Q‖ + ‖P - Q‖ := norm_add_le _ _
        _ = ‖Q‖ + losDist P Q := by rw [losDist_def, dist_comm, dist_eq_norm]
    linarith [show losDist P Q ≤ ρ from hcap]
  have hQP_ge : R * (R - ρ) ≤ ⟪pE0, n⟫_ℝ * ⟪P, n⟫_ℝ + ⟪Q, u⟫_ℝ * ⟪P, u⟫_ℝ := by
    have hdist_sq : ‖Q - P‖ ^ 2 ≤ ρ ^ 2 := by
      have hd_le : ‖Q - P‖ ≤ ρ := by rwa [← dist_eq_norm, ← losDist_def]
      nlinarith [norm_nonneg (Q - P)]
    have hexp : ‖Q - P‖ ^ 2 = ‖Q‖ ^ 2 - 2 * ⟪Q, P⟫_ℝ + ‖P‖ ^ 2 := norm_sub_sq_real Q P
    have hQ_sq_ge : (R - ρ) ^ 2 ≤ ‖Q‖ ^ 2 := by nlinarith
    rw [hexp, hP_norm, hparseval Q P, hQn] at hdist_sq
    linarith
  rw [show exitPoint pE0 R ψE = F from rfl, hparseval F P, hFn]
  exact inner_exitPoint_algebraic (norm_nonneg pE0) h_init hρ (by linarith) (by linarith) hQ_ge
    (hnorm_sq pE0).symm (by rw [hnorm_sq Q, hQn]) (by rw [← hnorm_sq P, hP_norm]) hQP_ge

/-- **Strict half-circle bound**: whenever `‖pE0‖ + ρ < R`, `0 ≤ ρ`, and `0 < vE`, any ring point
`P ∈ containmentRing R` capturing the evader on `[0, exitTime pE0 R vE ψE]` lies strictly in the
open half-plane `0 < ⟪exitPoint pE0 R ψE, P⟫_ℝ` centered on the exit ray. -/
theorem inner_exitPoint_pos_of_capture {pE0 P : EuclideanSpace ℝ (Fin 2)} {R ρ vE ψE t : ℝ}
    (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvE : 0 < vE)
    (ht : t ∈ Set.Icc 0 (exitTime pE0 R vE ψE)) (hP : P ∈ containmentRing R)
    (hcap : losDist P (evaderPos pE0 vE ψE t) ≤ ρ) :
    0 < ⟪exitPoint pE0 R ψE, P⟫_ℝ := by
  have hR_sub : 0 < R - ρ := by linarith [norm_nonneg pE0]
  have hR : 0 < R := by linarith
  exact lt_of_lt_of_le (mul_pos hR hR_sub)
    (inner_exitPoint_ge_of_capture h_init hρ hvE ht hP hcap)

/-- **Unique half-circle angular offset lift**: for `‖pE0‖ + ρ < R`, `0 ≤ ρ`, `0 < vE`, and
`a ^ 2 = 1`, any ring point `P ∈ containmentRing R` within `ρ` of `evaderPos pE0 vE ψE t` for
`t ∈ [0, exitTime pE0 R vE ψE]` admits a unique angular offset `φ ∈ (-π / 2, π / 2)` satisfying
`P = R • unitDir (arctan2 (exitPoint_y) (exitPoint_x) - a * φ)`. -/
theorem existsUnique_offset_of_capture {pE0 P : EuclideanSpace ℝ (Fin 2)}
    {R ρ vE a ψE t : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvE : 0 < vE)
    (ha : a ^ 2 = 1) (ht : t ∈ Set.Icc 0 (exitTime pE0 R vE ψE))
    (hP : P ∈ containmentRing R) (hcap : losDist P (evaderPos pE0 vE ψE t) ≤ ρ) :
    ∃! φ, φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      P = R • EuclideanGeometry.unitDir
        (Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0) - a * φ) := by
  have hp : ‖pE0‖ < R := by linarith
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  have hP_norm : ‖P‖ = R := mem_containmentRing_iff.mp hP
  set θF := Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0)
  have hF_eq : exitPoint pE0 R ψE = R • EuclideanGeometry.unitDir θF :=
    exitPoint_eq_smul_unitDir_arctan2 hp ψE
  let w : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.planarRot (-θF) (R⁻¹ • P)
  have hw_norm : ‖w‖ = 1 := by
    rw [(EuclideanGeometry.planarRot (-θF)).norm_map, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hP_norm, inv_mul_cancel₀ hR.ne']
  set ψ := Real.arctan2 (w 1) (w 0)
  have hψ_ioc : ψ ∈ Set.Ioc (-Real.pi) Real.pi := Real.arctan2_mem_Ioc _ _
  have hw_eq : w = EuclideanGeometry.unitDir ψ := by
    simpa using eq_smul_unitDir_arctan2 hw_norm zero_le_one
  have hP_ψ : P = R • EuclideanGeometry.unitDir (θF + ψ) := by
    have hunit : EuclideanGeometry.unitDir (θF + ψ) = R⁻¹ • P := by
      rw [EuclideanGeometry.unitDir_add, ← hw_eq]
      change EuclideanGeometry.planarRot θF
        (EuclideanGeometry.planarRot (-θF) (R⁻¹ • P)) = R⁻¹ • P
      rw [← EuclideanGeometry.planarRot_symm, (EuclideanGeometry.planarRot θF).apply_symm_apply]
    rw [hunit, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hcos_pos : 0 < Real.cos ψ := by
    have hpos := inner_exitPoint_pos_of_capture h_init hρ hvE ht hP hcap
    rw [hF_eq, hP_ψ, inner_smul_left, inner_smul_right,
      EuclideanGeometry.inner_unitDir_unitDir, show θF - (θF + ψ) = -ψ by ring,
      Real.cos_neg] at hpos
    simp only [conj_trivial] at hpos
    nlinarith [mul_pos hR hR]
  have hψ_abs : |ψ| < Real.pi / 2 := by
    by_contra hge
    push Not at hge
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (abs_le.mpr ⟨hψ_ioc.1.le, hψ_ioc.2⟩) hge
    rw [Real.cos_abs, Real.cos_pi_div_two] at hle
    linarith
  have hang_a : θF - a * (-a * ψ) = θF + ψ := by
    rcases sq_eq_one_iff.mp ha with rfl | rfl <;> ring
  refine ⟨-a * ψ, ⟨?_, by rw [hang_a, hP_ψ]⟩, ?_⟩
  · have hb := abs_lt.mp hψ_abs
    rcases sq_eq_one_iff.mp ha with rfl | rfl <;> exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · rintro φ' ⟨hφ'_mem, hP_φ'⟩
    have hEq_unit : EuclideanGeometry.unitDir (θF - a * φ') =
        EuclideanGeometry.unitDir (θF - a * (-a * ψ)) :=
      (smul_right_inj hR.ne').mp (by rw [← hP_φ', hP_ψ, hang_a])
    have habs_φ' : |φ'| < Real.pi / 2 := abs_lt.mpr ⟨by linarith [hφ'_mem.1], hφ'_mem.2⟩
    have habs_aψ : |-a * ψ| < Real.pi / 2 := by
      rcases sq_eq_one_iff.mp ha with rfl | rfl <;> simpa using hψ_abs
    have habs_diff : |φ' - (-a * ψ)| < 2 * Real.pi := by
      linarith [abs_sub φ' (-a * ψ), Real.pi_pos]
    exact unitDir_sub_mul_inj_of_abs_lt ha habs_diff hEq_unit

/-! ### Section 3: Worst-Case Capture Configuration Set, Compactness, and Optimality -/

/-- Set of non-wrapping capture configurations `(t, φ)` with `t ∈ [0, exitTime pE0 R vE ψE]` and
`φ ∈ [-π / 2, π / 2]` such that the ring point at angular offset `-a * φ` from the exit ray lies
within distance `ρ` of `evaderPos pE0 vE ψE t`. -/
noncomputable def captureConfigSet (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vE a ψE : ℝ) :
    Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.1 ∈ Set.Icc 0 (exitTime pE0 R vE ψE) ∧
    q.2 ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) ∧
    losDist (R • EuclideanGeometry.unitDir
      (Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0) - a * q.2))
      (evaderPos pE0 vE ψE q.1) ≤ ρ}

/-- Definitional unfolding of `captureConfigSet`. -/
theorem captureConfigSet_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vE a ψE : ℝ) :
    captureConfigSet pE0 R ρ vE a ψE =
      {q : ℝ × ℝ | q.1 ∈ Set.Icc 0 (exitTime pE0 R vE ψE) ∧
        q.2 ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) ∧
        losDist (R • EuclideanGeometry.unitDir
          (Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0) - a * q.2))
          (evaderPos pE0 vE ψE q.1) ≤ ρ} := by rw [captureConfigSet]

@[grind =]
theorem mem_captureConfigSet_iff {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vE a ψE : ℝ} {q : ℝ × ℝ} :
    q ∈ captureConfigSet pE0 R ρ vE a ψE ↔
      q.1 ∈ Set.Icc 0 (exitTime pE0 R vE ψE) ∧
        q.2 ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) ∧
        losDist (R • EuclideanGeometry.unitDir
          (Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0) - a * q.2))
          (evaderPos pE0 vE ψE q.1) ≤ ρ := by rw [captureConfigSet_def]; rfl

/-- Angular-range objective `φ + (vP / R) * t` measuring the backtracked angular separation from
the exit ray to the pursuer's initial angle for capture configuration `q = (t, φ)`. -/
noncomputable def captureConfigObjective (R vP : ℝ) (q : ℝ × ℝ) : ℝ := q.2 + (vP / R) * q.1

/-- Definitional unfolding of `captureConfigObjective`. -/
theorem captureConfigObjective_def (R vP : ℝ) (q : ℝ × ℝ) :
    captureConfigObjective R vP q = q.2 + (vP / R) * q.1 := by rw [captureConfigObjective]

@[simp, grind =]
theorem captureConfigObjective_mk (R vP t φ : ℝ) :
    captureConfigObjective R vP (t, φ) = φ + (vP / R) * t := by
  rw [captureConfigObjective_def]

/-- Continuity of `captureConfigObjective R vP` on `ℝ × ℝ`. -/
theorem continuous_captureConfigObjective (R vP : ℝ) : Continuous (captureConfigObjective R vP) :=
  continuous_snd.add (continuous_const.mul continuous_fst)

/-- Maximum backtracked angular range `sSup (captureConfigObjective R vP '' captureConfigSet ...)`
from the exit ray over all feasible capture configurations. -/
noncomputable def worstCaseRange (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE a ψE : ℝ) : ℝ :=
  sSup (captureConfigObjective R vP '' captureConfigSet pE0 R ρ vE a ψE)

/-- Definitional unfolding of `worstCaseRange`. -/
theorem worstCaseRange_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE a ψE : ℝ) :
    worstCaseRange pE0 R ρ vP vE a ψE =
      sSup (captureConfigObjective R vP '' captureConfigSet pE0 R ρ vE a ψE) := by
  rw [worstCaseRange]

/-- Worst-case initial pursuer angle `θF - a * worstCaseRange` positioned furthest back along the
containment ring from the exit point ray while still capturing the evader before escape. -/
noncomputable def worstCaseInitialAngle (pE0 : EuclideanSpace ℝ (Fin 2))
    (R ρ vP vE a ψE : ℝ) : ℝ :=
  Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0) -
    a * worstCaseRange pE0 R ρ vP vE a ψE

/-- Definitional unfolding of `worstCaseInitialAngle`. -/
theorem worstCaseInitialAngle_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE a ψE : ℝ) :
    worstCaseInitialAngle pE0 R ρ vP vE a ψE =
      Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0) -
        a * worstCaseRange pE0 R ρ vP vE a ψE := by rw [worstCaseInitialAngle]

@[simp, grind =]
theorem pursuerAngle_worstCaseInitialAngle (pE0 : EuclideanSpace ℝ (Fin 2))
    (R ρ vP vE a ψE t : ℝ) :
    pursuerAngle R vP a (worstCaseInitialAngle pE0 R ρ vP vE a ψE) t =
      Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0) -
        a * (worstCaseRange pE0 R ρ vP vE a ψE - (vP / R) * t) := by
  rw [worstCaseInitialAngle_def, pursuerAngle_sub_mul]

/-- Closedness of `captureConfigSet` in `ℝ × ℝ`. -/
theorem isClosed_captureConfigSet (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vE a ψE : ℝ) :
    IsClosed (captureConfigSet pE0 R ρ vE a ψE) := by
  set θF := Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0)
  have h1 : IsClosed {q : ℝ × ℝ | q.1 ∈ Set.Icc 0 (exitTime pE0 R vE ψE)} :=
    isClosed_Icc.preimage continuous_fst
  have h2 : IsClosed {q : ℝ × ℝ | q.2 ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)} :=
    isClosed_Icc.preimage continuous_snd
  have hrot : Continuous (fun q : ℝ × ℝ ↦ θF - a * q.2) :=
    continuous_const.sub (continuous_const.mul continuous_snd)
  have hP : Continuous (fun q : ℝ × ℝ ↦ R • EuclideanGeometry.unitDir (θF - a * q.2)) :=
    (continuous_unitDir.comp hrot).const_smul R
  have hE : Continuous (fun q : ℝ × ℝ ↦ evaderPos pE0 vE ψE q.1) :=
    (continuous_evaderPos pE0 vE ψE).comp continuous_fst
  have hlos : Continuous (fun q : ℝ × ℝ ↦
      losDist (R • EuclideanGeometry.unitDir (θF - a * q.2)) (evaderPos pE0 vE ψE q.1)) := by
    rw [show (fun q : ℝ × ℝ ↦
        losDist (R • EuclideanGeometry.unitDir (θF - a * q.2)) (evaderPos pE0 vE ψE q.1)) =
      fun q : ℝ × ℝ ↦ dist (evaderPos pE0 vE ψE q.1)
        (R • EuclideanGeometry.unitDir (θF - a * q.2)) from funext fun _ ↦ losDist_def _ _]
    exact hE.dist hP
  exact h1.inter (h2.inter (isClosed_le hlos continuous_const))

/-- Compactness of `captureConfigSet` in `ℝ × ℝ`. -/
theorem isCompact_captureConfigSet (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vE a ψE : ℝ) :
    IsCompact (captureConfigSet pE0 R ρ vE a ψE) := by
  have hbox : IsCompact
      (Set.Icc 0 (exitTime pE0 R vE ψE) ×ˢ Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
    isCompact_Icc.prod isCompact_Icc
  exact hbox.of_isClosed_subset (isClosed_captureConfigSet pE0 R ρ vE a ψE)
    fun _ hq ↦ ⟨hq.1, hq.2.1⟩

private lemma bddAbove_image_captureConfigSet (pE0 : EuclideanSpace ℝ (Fin 2))
    (R ρ vP vE a ψE : ℝ) :
    BddAbove (captureConfigObjective R vP '' captureConfigSet pE0 R ρ vE a ψE) :=
  ((isCompact_captureConfigSet pE0 R ρ vE a ψE).image
    (continuous_captureConfigObjective R vP)).bddAbove

/-- When `‖pE0‖ + ρ < R` and `0 ≤ ρ`, every feasible configuration `q ∈ captureConfigSet` has
strictly positive capture time `0 < q.1`. -/
theorem pos_fst_of_mem_captureConfigSet {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vE a ψE : ℝ} {q : ℝ × ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ)
    (hq : q ∈ captureConfigSet pE0 R ρ vE a ψE) : 0 < q.1 := by
  have hR : 0 < R := by linarith [norm_nonneg pE0]
  rcases hq with ⟨hq1, _, hlos⟩
  refine lt_of_le_of_ne hq1.1 ?_
  intro hzero
  rw [← hzero, evaderPos_zero, losDist_def, dist_eq_norm] at hlos
  set P := R • EuclideanGeometry.unitDir
    (Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0) - a * q.2)
  have hP_norm : ‖P‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, EuclideanGeometry.norm_unitDir, mul_one]
  have htri : R ≤ ‖pE0‖ + ‖pE0 - P‖ := by
    calc
      R = ‖P‖ := hP_norm.symm
      _ = ‖pE0 - (pE0 - P)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖pE0‖ + ‖pE0 - P‖ := norm_sub_le _ _
  linarith

/-- When `‖pE0‖ + ρ < R`, `0 ≤ ρ`, `0 < vE`, and `a ^ 2 = 1`, every feasible configuration
`q ∈ captureConfigSet` lies strictly inside the open offset interval `(-π / 2, π / 2)`. -/
theorem snd_mem_Ioo_of_mem_captureConfigSet {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vE a ψE : ℝ} {q : ℝ × ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvE : 0 < vE)
    (ha : a ^ 2 = 1) (hq : q ∈ captureConfigSet pE0 R ρ vE a ψE) :
    q.2 ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  have hR : 0 < R := by linarith [norm_nonneg pE0]
  set θF := Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0)
  set P := R • EuclideanGeometry.unitDir (θF - a * q.2)
  have hP : P ∈ containmentRing R := by
    rw [mem_containmentRing_iff, norm_smul, Real.norm_of_nonneg hR.le,
      EuclideanGeometry.norm_unitDir, mul_one]
  obtain ⟨φ', ⟨hφ'_ioo, hP_eq⟩, _⟩ :=
    existsUnique_offset_of_capture h_init hρ hvE ha hq.1 hP hq.2.2
  have hunit : EuclideanGeometry.unitDir (θF - a * q.2) =
      EuclideanGeometry.unitDir (θF - a * φ') := (smul_right_inj hR.ne').mp hP_eq
  have habs_q2 : |q.2| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith [hq.2.1.1], hq.2.1.2⟩
  have habs_φ' : |φ'| < Real.pi / 2 := abs_lt.mpr ⟨by linarith [hφ'_ioo.1], hφ'_ioo.2⟩
  have habs_diff : |q.2 - φ'| < 2 * Real.pi := by
    calc
      |q.2 - φ'| ≤ |q.2| + |φ'| := abs_sub _ _
      _ < Real.pi / 2 + Real.pi / 2 := lt_of_le_of_lt (add_le_add_left habs_q2 _)
        (by linarith [habs_φ'])
      _ < 2 * Real.pi := by linarith [Real.pi_pos]
  rwa [unitDir_sub_mul_inj_of_abs_lt ha habs_diff hunit]

/-- Exit-point chord configuration `(exitTime pE0 R vE ψE, chordOffsetAngle R ρ)` belongs to
`captureConfigSet` whenever `‖pE0‖ + ρ < R`, `0 ≤ ρ`, `0 < vE`, and `a ^ 2 = 1`. -/
theorem exit_chord_mem_captureConfigSet {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vE a ψE : ℝ}
    (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvE : 0 < vE) (ha : a ^ 2 = 1) :
    (exitTime pE0 R vE ψE, chordOffsetAngle R ρ) ∈ captureConfigSet pE0 R ρ vE a ψE := by
  have hp : ‖pE0‖ < R := by linarith
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  have hρ_le_R : ρ ≤ R := by linarith [norm_nonneg pE0]
  rw [mem_captureConfigSet_iff]
  dsimp only
  refine ⟨⟨(exitTime_pos hp hvE ψE).le, le_rfl⟩, ?_, ?_⟩
  · exact ⟨by linarith [chordOffsetAngle_nonneg hR hρ (by linarith : ρ ≤ 2 * R), Real.pi_pos],
      (chordOffsetAngle_le_pi_div_three hR hρ hρ_le_R).trans (by linarith [Real.pi_pos])⟩
  · set θF := Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0)
    rw [evaderPos_exitTime pE0 R hvE.ne' ψE, losDist_def, dist_comm]
    have hF : exitPoint pE0 R ψE = R • EuclideanGeometry.unitDir θF :=
      exitPoint_eq_smul_unitDir_arctan2 hp ψE
    rw [hF]
    exact (dist_smul_unitDir_sub_chordOffsetAngle hR hρ (by linarith) ha θF).le

/-- Nonemptiness of `captureConfigSet` whenever `‖pE0‖ + ρ < R`, `0 ≤ ρ`, `0 < vE`, and
`a ^ 2 = 1`. -/
theorem captureConfigSet_nonempty {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vE a ψE : ℝ}
    (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvE : 0 < vE) (ha : a ^ 2 = 1) :
    (captureConfigSet pE0 R ρ vE a ψE).Nonempty :=
  ⟨(exitTime pE0 R vE ψE, chordOffsetAngle R ρ),
    exit_chord_mem_captureConfigSet h_init hρ hvE ha⟩

/-- Existence of a global maximizer `q ∈ captureConfigSet` attaining `worstCaseRange`. -/
theorem exists_maximizer_captureConfigSet {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvE : 0 < vE)
    (ha : a ^ 2 = 1) :
    ∃ q ∈ captureConfigSet pE0 R ρ vE a ψE,
      captureConfigObjective R vP q = worstCaseRange pE0 R ρ vP vE a ψE ∧
        ∀ q' ∈ captureConfigSet pE0 R ρ vE a ψE,
          captureConfigObjective R vP q' ≤ captureConfigObjective R vP q := by
  have hcomp := isCompact_captureConfigSet pE0 R ρ vE a ψE
  have hne := captureConfigSet_nonempty (a := a) (ψE := ψE) h_init hρ hvE ha
  obtain ⟨q, hq, hmax⟩ :=
    hcomp.exists_isMaxOn hne (continuous_captureConfigObjective R vP).continuousOn
  refine ⟨q, hq, ?_, fun q' hq' ↦ hmax hq'⟩
  rw [worstCaseRange_def]
  refine le_antisymm (le_csSup (bddAbove_image_captureConfigSet pE0 R ρ vP vE a ψE)
    (Set.mem_image_of_mem _ hq)) ?_
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨q', hq', rfl⟩
  exact hmax hq'

/-- Lower bound on `worstCaseRange` from the exit-point chord configuration:
`chordOffsetAngle R ρ + (vP / vE) * (exitDist pE0 R ψE / R) ≤ worstCaseRange`. -/
theorem worstCaseRange_ge_exit_chord {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vP vE a ψE : ℝ}
    (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvE : 0 < vE) (ha : a ^ 2 = 1) :
    chordOffsetAngle R ρ + (vP / vE) * (exitDist pE0 R ψE / R) ≤
      worstCaseRange pE0 R ρ vP vE a ψE := by
  have hmem := exit_chord_mem_captureConfigSet (a := a) (ψE := ψE) h_init hρ hvE ha
  have hle := le_csSup (bddAbove_image_captureConfigSet pE0 R ρ vP vE a ψE)
    (Set.mem_image_of_mem (captureConfigObjective R vP) hmem)
  rw [captureConfigObjective_mk, exitTime_def, ← worstCaseRange_def] at hle
  linarith [show (vP / vE) * (exitDist pE0 R ψE / R) =
    (vP / R) * (exitDist pE0 R ψE / vE) by ring]

/-- Strict non-wrapping upper bound `worstCaseRange < π / 2 + 2` for `‖pE0‖ + ρ < R`, `0 ≤ ρ`,
`0 ≤ vP`, `vP < vE`, and `a ^ 2 = 1`. -/
theorem worstCaseRange_lt_pi_div_two_add_two {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvP0 : 0 ≤ vP)
    (hvP : vP < vE) (ha : a ^ 2 = 1) :
    worstCaseRange pE0 R ρ vP vE a ψE < Real.pi / 2 + 2 := by
  have hvE : 0 < vE := lt_of_le_of_lt hvP0 hvP
  have hp : ‖pE0‖ < R := by linarith
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  obtain ⟨q, hq, hmax, _⟩ := exists_maximizer_captureConfigSet (vP := vP) (ψE := ψE) h_init hρ
    hvE ha
  have hq2 := snd_mem_Ioo_of_mem_captureConfigSet h_init hρ hvE ha hq
  have hterm : (vP / R) * q.1 ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hq.1.2 (div_nonneg hvP0 hR.le)
    have h2 : (vP / R) * exitTime pE0 R vE ψE = (vP / vE) * (exitDist pE0 R ψE / R) := by
      rw [exitTime_def]; ring
    have h3 : exitDist pE0 R ψE / R ≤ 2 :=
      (div_le_iff₀ hR).mpr (by linarith [exitDist_le_add_norm hp ψE])
    have h5 := mul_le_mul ((div_le_one hvE).mpr hvP.le) h3
      (div_nonneg (exitDist_pos hp ψE).le hR.le) zero_le_one
    linarith
  rw [← hmax, captureConfigObjective_def]
  linarith [hq2.2]

/-- Every feasible configuration `q ∈ captureConfigSet` yields a valid initial pursuer angle
`θF - a * captureConfigObjective R vP q` that captures the evader at time `q.1`. -/
theorem capturesBeforeEscape_of_mem_captureConfigSet {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE : ℝ} {q : ℝ × ℝ} (hq : q ∈ captureConfigSet pE0 R ρ vE a ψE) :
    CapturesBeforeEscape pE0 R ρ vP vE a ψE
      (Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0) -
        a * captureConfigObjective R vP q) := by
  rw [capturesBeforeEscape_iff]
  refine ⟨q.1, ?_⟩
  rw [capturesAt_iff]
  refine ⟨hq.1, ?_⟩
  rw [pursuerPos_sub_mul, captureConfigObjective_def,
    show q.2 + vP / R * q.1 - vP / R * q.1 = q.2 by ring]
  exact hq.2.2

/-- The worst-case initial angle `worstCaseInitialAngle` captures the evader before escape whenever
`‖pE0‖ + ρ < R`, `0 ≤ ρ`, `0 < vE`, and `a ^ 2 = 1`. -/
theorem capturesBeforeEscape_worstCaseInitialAngle {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvE : 0 < vE)
    (ha : a ^ 2 = 1) :
    CapturesBeforeEscape pE0 R ρ vP vE a ψE (worstCaseInitialAngle pE0 R ρ vP vE a ψE) := by
  obtain ⟨q, hq, hmax, _⟩ := exists_maximizer_captureConfigSet (vP := vP) (ψE := ψE) h_init hρ
    hvE ha
  rw [worstCaseInitialAngle_def, ← hmax]
  exact capturesBeforeEscape_of_mem_captureConfigSet hq

/-- **Exact non-wrapping optimality of `worstCaseRange`**: for `‖pE0‖ + ρ < R`, `0 ≤ ρ`, `0 ≤ vP`,
`0 < vE`, and `a ^ 2 = 1`, no initial angle at backtracked angular distance `δ` strictly exceeding
`worstCaseRange` (up to the opposite-side circle wrap threshold `δ < 3 * π / 2`, which strictly
contains `π / 2 + 2`) can capture the evader before escape. -/
theorem not_capturesBeforeEscape_of_range_gt_worstCaseRange {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE δ : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvP0 : 0 ≤ vP)
    (hvE : 0 < vE) (ha : a ^ 2 = 1) (hgt : worstCaseRange pE0 R ρ vP vE a ψE < δ)
    (hδ : δ < 3 * Real.pi / 2) :
    ¬ CapturesBeforeEscape pE0 R ρ vP vE a ψE
      (Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0) - a * δ) := by
  have hR : 0 < R := by linarith [norm_nonneg pE0]
  set θF := Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0)
  rw [capturesBeforeEscape_iff]
  rintro ⟨t, ht_cap⟩
  rw [capturesAt_iff] at ht_cap
  obtain ⟨ht, hlos⟩ := ht_cap
  have hP : pursuerPos R vP a (θF - a * δ) t ∈ containmentRing R :=
    pursuerPos_mem_containmentRing hR.le vP a (θF - a * δ) t
  obtain ⟨φ, ⟨hφ_ioo, hP_eq⟩, _⟩ :=
    existsUnique_offset_of_capture h_init hρ hvE ha ht hP hlos
  have hmem : (t, φ) ∈ captureConfigSet pE0 R ρ vE a ψE :=
    ⟨ht, Set.Ioo_subset_Icc_self hφ_ioo, by dsimp only; rw [← hP_eq]; exact hlos⟩
  have hobj_le : φ + (vP / R) * t ≤ worstCaseRange pE0 R ρ vP vE a ψE := by
    rw [worstCaseRange_def]
    exact le_csSup (bddAbove_image_captureConfigSet pE0 R ρ vP vE a ψE)
      (Set.mem_image_of_mem (captureConfigObjective R vP) hmem)
  have hunit : EuclideanGeometry.unitDir (θF - a * (δ - (vP / R) * t)) =
      EuclideanGeometry.unitDir (θF - a * φ) := by
    rw [pursuerPos_sub_mul] at hP_eq; exact (smul_right_inj hR.ne').mp hP_eq
  have hdiff_pos : 0 < δ - (vP / R) * t - φ := by linarith
  have hvt_nn : 0 ≤ (vP / R) * t := mul_nonneg (div_nonneg hvP0 hR.le) ht.1
  have habs : |δ - (vP / R) * t - φ| < 2 * Real.pi := by
    rw [abs_of_pos hdiff_pos]; linarith [hφ_ioo.1]
  linarith [unitDir_sub_mul_inj_of_abs_lt ha habs hunit]

/-- Contrapositive range upper bound: every initial angle `θF - a * δ` with `δ < 3 * π / 2` that
captures the evader before escape satisfies `δ ≤ worstCaseRange`. -/
theorem le_worstCaseRange_of_capturesBeforeEscape {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE δ : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvP0 : 0 ≤ vP)
    (hvE : 0 < vE) (ha : a ^ 2 = 1) (hδ : δ < 3 * Real.pi / 2)
    (hcap : CapturesBeforeEscape pE0 R ρ vP vE a ψE
      (Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0) - a * δ)) :
    δ ≤ worstCaseRange pE0 R ρ vP vE a ψE := by
  by_contra hlt; push Not at hlt
  exact not_capturesBeforeEscape_of_range_gt_worstCaseRange h_init hρ hvP0 hvE ha hlt hδ hcap

/-! ### Section 4: Worst-Case Boundary Contact, Global Grazing, and Dichotomy -/

/-- **Boundary contact at every maximizer**: if `q ∈ captureConfigSet` maximizes
`captureConfigObjective R vP`, then the line-of-sight distance at `q` equals `ρ` (any strict
interior slack `< ρ` allows increasing `q.2` inside `(-π / 2, π / 2)` to obtain a strictly larger
angular range). -/
theorem losDist_eq_rho_of_maximizer {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vP vE a ψE : ℝ}
    {q : ℝ × ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvE : 0 < vE) (ha : a ^ 2 = 1)
    (hq : q ∈ captureConfigSet pE0 R ρ vE a ψE)
    (hmax : captureConfigObjective R vP q = worstCaseRange pE0 R ρ vP vE a ψE) :
    losDist
      (R • EuclideanGeometry.unitDir
        (Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0) - a * q.2))
      (evaderPos pE0 vE ψE q.1) = ρ := by
  refine le_antisymm hq.2.2 ?_
  by_contra hlt; push Not at hlt
  set θF := Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0)
  have hq2_ioo := snd_mem_Ioo_of_mem_captureConfigSet h_init hρ hvE ha hq
  let g : ℝ → ℝ := fun φ ↦
    losDist (R • EuclideanGeometry.unitDir (θF - a * φ)) (evaderPos pE0 vE ψE q.1)
  have hg_cont : Continuous g := by
    have hrot : Continuous (fun φ : ℝ ↦ θF - a * φ) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    rw [show g = fun φ ↦ dist (evaderPos pE0 vE ψE q.1)
      (R • EuclideanGeometry.unitDir (θF - a * φ)) from funext fun _ ↦ losDist_def _ _]
    exact continuous_const.dist ((continuous_unitDir.comp hrot).const_smul R)
  have hopen : IsOpen ({φ : ℝ | g φ < ρ} ∩ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :=
    (isOpen_lt hg_cont continuous_const).inter isOpen_Ioo
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen q.2 ⟨hlt, hq2_ioo⟩
  have hmem_ball : q.2 + ε / 2 ∈ Metric.ball q.2 ε := by
    rw [Metric.mem_ball, Real.dist_eq, show q.2 + ε / 2 - q.2 = ε / 2 by ring,
      abs_of_pos (half_pos hε_pos)]
    linarith
  rcases hball hmem_ball with ⟨hg_lt, hφ'_ioo⟩
  have hmem' : (q.1, q.2 + ε / 2) ∈ captureConfigSet pE0 R ρ vE a ψE :=
    ⟨hq.1, Set.Ioo_subset_Icc_self hφ'_ioo, hg_lt.le⟩
  have hle : captureConfigObjective R vP (q.1, q.2 + ε / 2) ≤
      worstCaseRange pE0 R ρ vP vE a ψE := by
    rw [worstCaseRange_def]
    exact le_csSup (bddAbove_image_captureConfigSet pE0 R ρ vP vE a ψE)
      (Set.mem_image_of_mem _ hmem')
  rw [← hmax, captureConfigObjective_mk, captureConfigObjective_def] at hle
  linarith

/-- **Global grazing along the worst-case trajectory**: under `‖pE0‖ + ρ < R`, `0 ≤ ρ`, `0 ≤ vP`,
`vP < vE`, and `a ^ 2 = 1`, the pursuer starting at `worstCaseInitialAngle` never enters the open
disk of radius `ρ` around the evader at any time `s ∈ [0, exitTime pE0 R vE ψE]`. -/
theorem losDist_ge_rho_of_worstCaseInitialAngle {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE s : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvP0 : 0 ≤ vP)
    (hvP : vP < vE) (ha : a ^ 2 = 1) (hs : s ∈ Set.Icc 0 (exitTime pE0 R vE ψE)) :
    ρ ≤ losDist (pursuerPos R vP a (worstCaseInitialAngle pE0 R ρ vP vE a ψE) s)
      (evaderPos pE0 vE ψE s) := by
  have hvE : 0 < vE := lt_of_le_of_lt hvP0 hvP
  have hp : ‖pE0‖ < R := by linarith
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  set θF := Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0)
  obtain ⟨q, hq, hmax, _⟩ := exists_maximizer_captureConfigSet (vP := vP) (ψE := ψE) h_init hρ
    hvE ha
  have hq2_ioo := snd_mem_Ioo_of_mem_captureConfigSet h_init hρ hvE ha hq
  by_contra hlt; push Not at hlt
  set Ps := pursuerPos R vP a (worstCaseInitialAngle pE0 R ρ vP vE a ψE) s
  have hPs_ring : Ps ∈ containmentRing R :=
    pursuerPos_mem_containmentRing hR.le vP a (worstCaseInitialAngle pE0 R ρ vP vE a ψE) s
  obtain ⟨ψ, ⟨hψ_ioo, hPs_eq⟩, _⟩ :=
    existsUnique_offset_of_capture h_init hρ hvE ha hs hPs_ring hlt.le
  have hPs_formula : Ps =
      R • EuclideanGeometry.unitDir (θF - a * (q.2 + (vP / R) * (q.1 - s))) := by
    change pursuerPos R vP a (worstCaseInitialAngle pE0 R ρ vP vE a ψE) s = _
    rw [worstCaseInitialAngle_def, pursuerPos_sub_mul, ← hmax, captureConfigObjective_def]
    congr 2; ring
  have hunit : EuclideanGeometry.unitDir (θF - a * (q.2 + (vP / R) * (q.1 - s))) =
      EuclideanGeometry.unitDir (θF - a * ψ) := by
    rw [hPs_formula] at hPs_eq; exact (smul_right_inj hR.ne').mp hPs_eq
  have habs_ts : |q.1 - s| ≤ exitTime pE0 R vE ψE :=
    abs_sub_le_iff.mpr ⟨by linarith [hq.1.2, hs.1], by linarith [hs.2, hq.1.1]⟩
  have hstep_lt : |(vP / R) * (q.1 - s)| < 2 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hvP0 hR.le)]
    have h1 := mul_le_mul_of_nonneg_left habs_ts (div_nonneg hvP0 hR.le)
    have h2 : (vP / R) * exitTime pE0 R vE ψE = (vP / vE) * (exitDist pE0 R ψE / R) := by
      rw [exitTime_def]; ring
    have h3 : exitDist pE0 R ψE / R < 2 :=
      (div_lt_iff₀ hR).mpr (by linarith [exitDist_le_add_norm hp ψE])
    by_cases hvP_zero : vP = 0
    · simp [hvP_zero]
    · have hvP_pos : 0 < vP := lt_of_le_of_ne hvP0 (Ne.symm hvP_zero)
      have h5 := mul_lt_mul_of_pos_of_nonneg ((div_le_one hvE).mpr hvP.le) h3
        (div_pos hvP_pos hvE) (by positivity)
      linarith
  have habs_q2 : |q.2| < Real.pi / 2 := abs_lt.mpr ⟨by linarith [hq2_ioo.1], hq2_ioo.2⟩
  have habs_ψ : |ψ| < Real.pi / 2 := abs_lt.mpr ⟨by linarith [hψ_ioo.1], hψ_ioo.2⟩
  have habs_all : |q.2 + (vP / R) * (q.1 - s) - ψ| < 2 * Real.pi := by
    linarith [abs_sub (q.2 + (vP / R) * (q.1 - s)) ψ, abs_add_le q.2 ((vP / R) * (q.1 - s)),
      Real.two_le_pi]
  have hψ_eq : q.2 + (vP / R) * (q.1 - s) = ψ := unitDir_sub_mul_inj_of_abs_lt ha habs_all hunit
  have hmem_s : (s, ψ) ∈ captureConfigSet pE0 R ρ vE a ψE :=
    ⟨hs, Set.Ioo_subset_Icc_self hψ_ioo, by dsimp only; rw [← hPs_eq]; exact hlt.le⟩
  have hmax_s : captureConfigObjective R vP (s, ψ) = worstCaseRange pE0 R ρ vP vE a ψE := by
    rw [captureConfigObjective_mk, ← hψ_eq, ← hmax, captureConfigObjective_def]; ring
  have heq_rho := losDist_eq_rho_of_maximizer h_init hρ hvE ha hmem_s hmax_s
  dsimp only at heq_rho
  rw [← hPs_eq] at heq_rho
  linarith

/-- **Worst-case capture dichotomy**: for `‖pE0‖ + ρ < R`, `0 < ρ`, `0 ≤ vP`, `vP < vE`, and
`a ^ 2 = 1`, every maximizer `q = (t*, φ*) ∈ captureConfigSet` attaining `worstCaseRange` is
either:
1. **Exit-point capture**: `t* = exitTime pE0 R vE ψE`, `φ* = chordOffsetAngle R ρ`, and
   `worstCaseRange = chordOffsetAngle R ρ + (vP / vE) * (exitDist pE0 R ψE / R)`, or
2. **Touch-and-go capture**: `t* ∈ (0, exitTime pE0 R vE ψE)` and
   `IsTouchAndGoCapture pE0 R ρ vP vE a ψE (worstCaseInitialAngle pE0 R ρ vP vE a ψE) t*`. -/
theorem worstCase_exc_or_touchAndGo {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vP vE a ψE : ℝ}
    {q : ℝ × ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 < ρ) (hvP0 : 0 ≤ vP) (hvP : vP < vE)
    (ha : a ^ 2 = 1) (hq : q ∈ captureConfigSet pE0 R ρ vE a ψE)
    (hmax : captureConfigObjective R vP q = worstCaseRange pE0 R ρ vP vE a ψE) :
    (q.1 = exitTime pE0 R vE ψE ∧ q.2 = chordOffsetAngle R ρ ∧
        worstCaseRange pE0 R ρ vP vE a ψE =
          chordOffsetAngle R ρ + (vP / vE) * (exitDist pE0 R ψE / R)) ∨
      (q.1 ∈ Set.Ioo 0 (exitTime pE0 R vE ψE) ∧
        IsTouchAndGoCapture pE0 R ρ vP vE a ψE
          (worstCaseInitialAngle pE0 R ρ vP vE a ψE) q.1) := by
  have hvE : 0 < vE := lt_of_le_of_lt hvP0 hvP
  have hp : ‖pE0‖ < R := by linarith
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  have hq1_pos : 0 < q.1 := pos_fst_of_mem_captureConfigSet h_init hρ.le hq
  have hdist_eq := losDist_eq_rho_of_maximizer h_init hρ.le hvE ha hq hmax
  set θF := Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0)
  have hF : exitPoint pE0 R ψE = R • EuclideanGeometry.unitDir θF :=
    exitPoint_eq_smul_unitDir_arctan2 hp ψE
  rcases lt_or_eq_of_le hq.1.2 with hlt | heq_exit
  · right
    have ht_ioo : q.1 ∈ Set.Ioo 0 (exitTime pE0 R vE ψE) := ⟨hq1_pos, hlt⟩
    have hpos_eq : pursuerPos R vP a (worstCaseInitialAngle pE0 R ρ vP vE a ψE) q.1 =
        R • EuclideanGeometry.unitDir (θF - a * q.2) := by
      rw [worstCaseInitialAngle_def, pursuerPos_sub_mul, ← hmax, captureConfigObjective_def]
      congr 2; ring
    have hlos_wc : losDist (pursuerPos R vP a (worstCaseInitialAngle pE0 R ρ vP vE a ψE) q.1)
        (evaderPos pE0 vE ψE q.1) = ρ := by rwa [hpos_eq]
    exact ⟨ht_ioo, (isTouchAndGoCapture_iff_grazing hR.ne' ha hρ).mpr ⟨ht_ioo, hlos_wc,
      fun s hs ↦ losDist_ge_rho_of_worstCaseInitialAngle h_init hρ.le hvP0 hvP ha hs⟩⟩
  · left
    rw [heq_exit, evaderPos_exitTime pE0 R hvE.ne' ψE, losDist_def, dist_comm, hF,
      dist_smul_unitDir hR.le, show (θF - a * q.2 - θF) / 2 = -a * (q.2 / 2) by ring] at hdist_eq
    have hq2_le : |q.2| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith [hq.2.1.1], hq.2.1.2⟩
    have habs_two : |(2 : ℝ)| = 2 := by norm_num
    have habs_sin : |Real.sin (-a * (q.2 / 2))| = Real.sin (|q.2| / 2) := by
      have habs_a : |Real.sin (-a * (q.2 / 2))| = |Real.sin (q.2 / 2)| := by
        rcases sq_eq_one_iff.mp ha with rfl | rfl <;> simp
      have hq2_abs : |q.2 / 2| ≤ Real.pi := by rw [abs_div, habs_two]; linarith [Real.pi_pos]
      rw [habs_a, Real.abs_sin_eq_sin_abs_of_abs_le_pi hq2_abs, abs_div, habs_two]
    rw [habs_sin] at hdist_eq
    have hsin_eq : Real.sin (|q.2| / 2) = ρ / (2 * R) := by
      field_simp [hR.ne'] at hdist_eq ⊢; linarith
    have harcsin : |q.2| / 2 = Real.arcsin (ρ / (2 * R)) := by
      rw [← hsin_eq, Real.arcsin_sin (by linarith [abs_nonneg q.2, Real.pi_pos])
        (by linarith [abs_nonneg q.2])]
    have habs_chord : |q.2| = chordOffsetAngle R ρ := by rw [chordOffsetAngle_def]; linarith
    have hge_exc := worstCaseRange_ge_exit_chord (vP := vP) (a := a) (ψE := ψE) h_init hρ.le hvE ha
    have hq2_ge : chordOffsetAngle R ρ ≤ q.2 := by
      rw [← hmax, captureConfigObjective_def, heq_exit, exitTime_def] at hge_exc
      linarith [show (vP / vE) * (exitDist pE0 R ψE / R) =
        (vP / R) * (exitDist pE0 R ψE / vE) by ring]
    have hq2_eq : q.2 = chordOffsetAngle R ρ :=
      le_antisymm ((le_abs_self q.2).trans_eq habs_chord) hq2_ge
    refine ⟨heq_exit, hq2_eq, ?_⟩
    rw [← hmax, captureConfigObjective_def, heq_exit, hq2_eq, exitTime_def]; ring

/-- Existential form of the worst-case capture dichotomy: either `worstCaseRange` equals the
exit-point chord formula, or `worstCaseInitialAngle` achieves interior `IsTouchAndGoCapture`. -/
theorem exists_worstCase_exc_or_touchAndGo {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 < ρ) (hvP0 : 0 ≤ vP)
    (hvP : vP < vE) (ha : a ^ 2 = 1) :
    worstCaseRange pE0 R ρ vP vE a ψE =
        chordOffsetAngle R ρ + (vP / vE) * (exitDist pE0 R ψE / R) ∨
      ∃ t ∈ Set.Ioo 0 (exitTime pE0 R vE ψE),
        IsTouchAndGoCapture pE0 R ρ vP vE a ψE
          (worstCaseInitialAngle pE0 R ρ vP vE a ψE) t := by
  obtain ⟨q, hq, hmax, _⟩ := exists_maximizer_captureConfigSet (vP := vP) (ψE := ψE) h_init hρ.le
    (lt_of_le_of_lt hvP0 hvP) ha
  rcases worstCase_exc_or_touchAndGo h_init hρ hvP0 hvP ha hq hmax with ⟨_, _, hwc⟩ | ⟨ht, htgc⟩
  · exact Or.inl hwc
  · exact Or.inr ⟨q.1, ht, htgc⟩

/-- Whenever `worstCaseRange` strictly exceeds the exit-point capture range, `worstCaseInitialAngle`
necessarily realizes an interior touch-and-go capture. -/
theorem exists_touchAndGo_of_exit_chord_lt_worstCaseRange {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 < ρ) (hvP0 : 0 ≤ vP)
    (hvP : vP < vE) (ha : a ^ 2 = 1)
    (hlt : chordOffsetAngle R ρ + (vP / vE) * (exitDist pE0 R ψE / R) <
      worstCaseRange pE0 R ρ vP vE a ψE) :
    ∃ t ∈ Set.Ioo 0 (exitTime pE0 R vE ψE),
      IsTouchAndGoCapture pE0 R ρ vP vE a ψE
        (worstCaseInitialAngle pE0 R ρ vP vE a ψE) t :=
  (exists_worstCase_exc_or_touchAndGo h_init hρ hvP0 hvP ha).resolve_left hlt.ne'

/-- **Analytic exit-rate criterion for touch-and-go capture**: if the relative distance rate at
`exitTime` along the exit-point capture trajectory is strictly positive, i.e.,
`R * vP * sin (chordOffsetAngle R ρ) < ⟪exitPoint - P_exc, vE • unitDir ψE⟫_ℝ`, then:
1. the exit-point capture trajectory already captures the evader strictly inside radius `ρ` at an
   earlier interior time `s ∈ (0, exitTime)`,
2. `worstCaseRange` strictly exceeds the exit-point chord range, and
3. `worstCaseInitialAngle` achieves interior `IsTouchAndGoCapture`. -/
theorem touchAndGo_of_pos_exit_losRate {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 < ρ) (hvP0 : 0 ≤ vP)
    (hvP : vP < vE) (ha : a ^ 2 = 1)
    (hrate : R * vP * Real.sin (chordOffsetAngle R ρ) <
      ⟪exitPoint pE0 R ψE -
          R • EuclideanGeometry.unitDir
            (Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0) -
              a * chordOffsetAngle R ρ),
        vE • EuclideanGeometry.unitDir ψE⟫_ℝ) :
    (∃ s ∈ Set.Ioo 0 (exitTime pE0 R vE ψE),
        losDist
          (pursuerPos R vP a
            (Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0) -
              a * (chordOffsetAngle R ρ + (vP / vE) * (exitDist pE0 R ψE / R))) s)
          (evaderPos pE0 vE ψE s) < ρ) ∧
      chordOffsetAngle R ρ + (vP / vE) * (exitDist pE0 R ψE / R) <
        worstCaseRange pE0 R ρ vP vE a ψE ∧
      ∃ t ∈ Set.Ioo 0 (exitTime pE0 R vE ψE),
        IsTouchAndGoCapture pE0 R ρ vP vE a ψE
          (worstCaseInitialAngle pE0 R ρ vP vE a ψE) t := by
  have hvE : 0 < vE := lt_of_le_of_lt hvP0 hvP
  have hp : ‖pE0‖ < R := by linarith
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  set θF := Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0)
  have hF : exitPoint pE0 R ψE = R • EuclideanGeometry.unitDir θF :=
    exitPoint_eq_smul_unitDir_arctan2 hp ψE
  set φ_exc := chordOffsetAngle R ρ
  set δ_exc := φ_exc + (vP / vE) * (exitDist pE0 R ψE / R)
  set θP_exc := θF - a * δ_exc
  set t_exit := exitTime pE0 R vE ψE
  have ht_pos : 0 < t_exit := exitTime_pos hp hvE ψE
  have hangle_exit : pursuerAngle R vP a θP_exc t_exit = θF - a * φ_exc := by
    rw [pursuerAngle_sub_mul]
    congr 2
    rw [show t_exit = exitDist pE0 R ψE / vE from exitTime_def pE0 R vE ψE]
    dsimp only [δ_exc]; ring
  have hP_exit : pursuerPos R vP a θP_exc t_exit =
      R • EuclideanGeometry.unitDir (θF - a * φ_exc) := by rw [pursuerPos_def, hangle_exit]
  have hE_exit : evaderPos pE0 vE ψE t_exit = exitPoint pE0 R ψE :=
    evaderPos_exitTime pE0 R hvE.ne' ψE
  let g : ℝ → ℝ := fun s ↦
    (evaderPos pE0 vE ψE s 0 - pursuerPos R vP a θP_exc s 0) ^ 2 +
      (evaderPos pE0 vE ψE s 1 - pursuerPos R vP a θP_exc s 1) ^ 2
  have hg_eq : ∀ s, g s = losDist (pursuerPos R vP a θP_exc s) (evaderPos pE0 vE ψE s) ^ 2 :=
    fun s ↦ by rw [losDist_def, EuclideanGeometry.dist_sq_eq]
  have hg_exit : g t_exit = ρ ^ 2 := by
    rw [hg_eq, hP_exit, hE_exit, losDist_def, dist_comm, hF,
      dist_smul_unitDir_sub_chordOffsetAngle hR hρ.le (by linarith [norm_nonneg pE0]) ha θF]
  set ψP_exit := pursuerHeading (θF - a * φ_exc) a
  have hdx : HasDerivAt (fun s ↦ evaderPos pE0 vE ψE s 0 - pursuerPos R vP a θP_exc s 0)
      (vE * Real.cos ψE - vP * Real.cos ψP_exit) t_exit := by
    have hp0 := hasDerivAt_pursuerPos_zero (vP := vP) (θP0 := θP_exc) (t := t_exit) hR.ne' ha
    rw [hangle_exit] at hp0
    exact (hasDerivAt_evaderPos_zero pE0 vE ψE t_exit).sub hp0
  have hdy : HasDerivAt (fun s ↦ evaderPos pE0 vE ψE s 1 - pursuerPos R vP a θP_exc s 1)
      (vE * Real.sin ψE - vP * Real.sin ψP_exit) t_exit := by
    have hp1 := hasDerivAt_pursuerPos_one (vP := vP) (θP0 := θP_exc) (t := t_exit) hR.ne' ha
    rw [hangle_exit] at hp1
    exact (hasDerivAt_evaderPos_one pE0 vE ψE t_exit).sub hp1
  let d_vec := exitPoint pE0 R ψE - R • EuclideanGeometry.unitDir (θF - a * φ_exc)
  have hg_deriv : HasDerivAt g
      (2 * ⟪d_vec, vE • EuclideanGeometry.unitDir ψE - vP • EuclideanGeometry.unitDir ψP_exit⟫_ℝ)
      t_exit := by
    convert (hdx.pow 2).add (hdy.pow 2) using 1
    rw [hE_exit, hP_exit, inner_fin2]
    simp only [d_vec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one]
    ring
  have hP_perp : ⟪R • EuclideanGeometry.unitDir (θF - a * φ_exc),
      vP • EuclideanGeometry.unitDir ψP_exit⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_smul_right, EuclideanGeometry.inner_unitDir_unitDir]
    have hdiff : θF - a * φ_exc - ψP_exit = -a * (Real.pi / 2) := by
      dsimp only [ψP_exit]; rw [pursuerHeading_def]; ring
    rw [hdiff]
    rcases sq_eq_one_iff.mp ha with rfl | rfl <;> simp
  have hF_proj : ⟪exitPoint pE0 R ψE, vP • EuclideanGeometry.unitDir ψP_exit⟫_ℝ =
      R * vP * Real.sin φ_exc := by
    rw [hF, inner_smul_left, inner_smul_right, EuclideanGeometry.inner_unitDir_unitDir]
    have hdiff : θF - ψP_exit = a * (φ_exc - Real.pi / 2) := by
      dsimp only [ψP_exit]; rw [pursuerHeading_def]; ring
    rw [hdiff]
    rcases sq_eq_one_iff.mp ha with rfl | rfl
    · simp [Real.cos_sub_pi_div_two]; ring
    · rw [show -1 * (φ_exc - Real.pi / 2) = Real.pi / 2 - φ_exc by ring]
      simp [Real.cos_pi_div_two_sub]; ring
  have hd_pos : 0 <
      2 * ⟪d_vec, vE • EuclideanGeometry.unitDir ψE -
        vP • EuclideanGeometry.unitDir ψP_exit⟫_ℝ := by
    rw [inner_sub_right]
    have hd_proj : ⟪d_vec, vP • EuclideanGeometry.unitDir ψP_exit⟫_ℝ = R * vP * Real.sin φ_exc := by
      dsimp only [d_vec]; rw [inner_sub_left, hF_proj, hP_perp, sub_zero]
    rw [hd_proj]
    have hrate' : R * vP * Real.sin φ_exc < ⟪d_vec, vE • EuclideanGeometry.unitDir ψE⟫_ℝ := hrate
    linarith
  have hev : ∀ᶠ τ in 𝓝[<] (0 : ℝ),
      τ ∈ Set.Ioo (-t_exit) 0 ∧ 0 < τ⁻¹ • (g (t_exit + τ) - g t_exit) :=
    Filter.Eventually.and (Ioo_mem_nhdsLT (neg_lt_zero.mpr ht_pos))
      (hg_deriv.tendsto_slope_zero_left.eventually (Ioi_mem_nhds hd_pos))
  obtain ⟨τ, hτ_ioo, hslope_pos⟩ := hev.exists
  let s := t_exit + τ
  have hs_ioo : s ∈ Set.Ioo 0 t_exit := ⟨by linarith [hτ_ioo.1], by linarith [hτ_ioo.2]⟩
  have hg_lt : g s < ρ ^ 2 := by
    rw [smul_eq_mul] at hslope_pos
    have hτ_inv_neg : τ⁻¹ < 0 := inv_lt_zero.mpr hτ_ioo.2
    have hsub_neg : g s - g t_exit < 0 := by dsimp only [s]; nlinarith
    linarith [hg_exit]
  have hlos_lt : losDist (pursuerPos R vP a θP_exc s) (evaderPos pE0 vE ψE s) < ρ := by
    rw [hg_eq] at hg_lt
    nlinarith [losDist_nonneg (pursuerPos R vP a θP_exc s) (evaderPos pE0 vE ψE s)]
  have hstrict_range : δ_exc < worstCaseRange pE0 R ρ vP vE a ψE := by
    have hle := worstCaseRange_ge_exit_chord (vP := vP) (a := a) (ψE := ψE) h_init hρ.le hvE ha
    refine lt_of_le_of_ne hle ?_
    intro heq
    have htheta_eq : worstCaseInitialAngle pE0 R ρ vP vE a ψE = θP_exc := by
      rw [worstCaseInitialAngle_def, ← heq]
    have hge := losDist_ge_rho_of_worstCaseInitialAngle (vP := vP) (a := a) (ψE := ψE) (s := s)
      h_init hρ.le hvP0 hvP ha (Set.Ioo_subset_Icc_self hs_ioo)
    rw [htheta_eq] at hge
    linarith
  exact ⟨⟨s, hs_ioo, hlos_lt⟩, hstrict_range,
    exists_touchAndGo_of_exit_chord_lt_worstCaseRange h_init hρ hvP0 hvP ha hstrict_range⟩

/-! ### Section 5: Normalization, Parametric Monotonicity, Point Limit, and Benchmarks -/

/-- Speed-normalization invariance of `worstCaseRange`: normalizing `(vP, vE)` to
`(speedRatio vP vE, 1)` for `R ≠ 0` and `0 < vE` leaves `worstCaseRange` unchanged. -/
theorem worstCaseRange_normalized {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vP vE a ψE : ℝ}
    (hR : R ≠ 0) (hvE : 0 < vE) :
    worstCaseRange pE0 R ρ vP vE a ψE =
      worstCaseRange pE0 R ρ (speedRatio vP vE) 1 a ψE := by
  have _ := hR
  have himage : captureConfigObjective R vP '' captureConfigSet pE0 R ρ vE a ψE =
      captureConfigObjective R (speedRatio vP vE) '' captureConfigSet pE0 R ρ 1 a ψE := by
    ext z
    constructor
    · rintro ⟨⟨t, φ⟩, ⟨ht, hφ, hlos⟩, rfl⟩
      refine ⟨(vE * t, φ), ⟨?_, hφ, ?_⟩, ?_⟩
      · rw [Set.mem_Icc, exitTime_def, div_one]
        rw [Set.mem_Icc, exitTime_def, le_div_iff₀ hvE] at ht
        exact ⟨mul_nonneg hvE.le ht.1, by linarith [mul_comm t vE]⟩
      · dsimp only at hlos ⊢; rwa [← evaderPos_normalized]
      · rw [captureConfigObjective_mk, captureConfigObjective_mk, speedRatio_def]
        congr 1
        calc
          vP / vE / R * (vE * t) = vP / R * (vE⁻¹ * vE) * t := by ring
          _ = vP / R * t := by rw [inv_mul_cancel₀ hvE.ne', mul_one]
    · rintro ⟨⟨τ, φ⟩, ⟨hτ, hφ, hlos⟩, rfl⟩
      refine ⟨(τ / vE, φ), ⟨?_, hφ, ?_⟩, ?_⟩
      · rw [Set.mem_Icc, exitTime_def, div_one] at hτ
        rw [Set.mem_Icc, exitTime_def]
        exact ⟨div_nonneg hτ.1 hvE.le, div_le_div_of_nonneg_right hτ.2 hvE.le⟩
      · dsimp only at hlos ⊢; rwa [evaderPos_normalized, mul_div_cancel₀ τ hvE.ne']
      · rw [captureConfigObjective_mk, captureConfigObjective_mk, speedRatio_def]; congr 1; ring
  rw [worstCaseRange_def, worstCaseRange_def, himage]

/-- Speed-normalization invariance of `worstCaseInitialAngle` for `R ≠ 0` and `0 < vE`. -/
theorem worstCaseInitialAngle_normalized {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE : ℝ} (hR : R ≠ 0) (hvE : 0 < vE) :
    worstCaseInitialAngle pE0 R ρ vP vE a ψE =
      worstCaseInitialAngle pE0 R ρ (speedRatio vP vE) 1 a ψE := by
  rw [worstCaseInitialAngle_def, worstCaseInitialAngle_def, worstCaseRange_normalized hR hvE]

/-- Monotonicity of `captureConfigSet` with respect to the capture radius `ρ`. -/
theorem captureConfigSet_mono_rho {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ₁ ρ₂ vE a ψE : ℝ}
    (hρ : ρ₁ ≤ ρ₂) :
    captureConfigSet pE0 R ρ₁ vE a ψE ⊆ captureConfigSet pE0 R ρ₂ vE a ψE :=
  fun _ hq ↦ ⟨hq.1, hq.2.1, hq.2.2.trans hρ⟩

/-- Monotonicity of `worstCaseRange` in the capture radius `ρ`: larger capture radius yields a
weakly larger worst-case angular range. -/
theorem worstCaseRange_mono_rho {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ₁ ρ₂ vP vE a ψE : ℝ} (h_init : ‖pE0‖ + ρ₂ < R) (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂)
    (hvE : 0 < vE) (ha : a ^ 2 = 1) :
    worstCaseRange pE0 R ρ₁ vP vE a ψE ≤ worstCaseRange pE0 R ρ₂ vP vE a ψE := by
  have hinit₁ : ‖pE0‖ + ρ₁ < R := by linarith
  have hne₁ := (captureConfigSet_nonempty (a := a) (ψE := ψE) hinit₁ hρ₁ hvE ha).image
    (captureConfigObjective R vP)
  rw [worstCaseRange_def, worstCaseRange_def]
  exact csSup_le_csSup (bddAbove_image_captureConfigSet pE0 R ρ₂ vP vE a ψE) hne₁
    (Set.image_mono (captureConfigSet_mono_rho hρ))

/-- Monotonicity of `worstCaseRange` in the pursuer speed `vP`: faster pursuers cover a weakly
larger worst-case angular range. -/
theorem worstCaseRange_mono_pursuerSpeed {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP₁ vP₂ vE a ψE : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvE : 0 < vE)
    (ha : a ^ 2 = 1) (hvP : vP₁ ≤ vP₂) :
    worstCaseRange pE0 R ρ vP₁ vE a ψE ≤ worstCaseRange pE0 R ρ vP₂ vE a ψE := by
  have hR : 0 < R := by linarith [norm_nonneg pE0]
  have hne := (captureConfigSet_nonempty (a := a) (ψE := ψE) h_init hρ hvE ha).image
    (captureConfigObjective R vP₁)
  rw [worstCaseRange_def, worstCaseRange_def]
  refine csSup_le hne ?_
  rintro _ ⟨q, hq, rfl⟩
  have hle_obj : captureConfigObjective R vP₁ q ≤ captureConfigObjective R vP₂ q := by
    rw [captureConfigObjective_def, captureConfigObjective_def]
    linarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hvP hR.le) hq.1.1]
  exact hle_obj.trans (le_csSup (bddAbove_image_captureConfigSet pE0 R ρ vP₂ vE a ψE)
    (Set.mem_image_of_mem _ hq))

/-- Point-capture collapse (`ρ = 0`): when `‖pE0‖ < R`, `0 < vE`, and `a ^ 2 = 1`, the only
feasible capture configuration in `captureConfigSet` is `(exitTime pE0 R vE ψE, 0)`. -/
theorem captureConfigSet_zero_rho {pE0 : EuclideanSpace ℝ (Fin 2)} {R vE a ψE : ℝ}
    (hp : ‖pE0‖ < R) (hvE : 0 < vE) (ha : a ^ 2 = 1) :
    captureConfigSet pE0 R 0 vE a ψE = {(exitTime pE0 R vE ψE, 0)} := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  set θF := Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0)
  have hF : exitPoint pE0 R ψE = R • EuclideanGeometry.unitDir θF :=
    exitPoint_eq_smul_unitDir_arctan2 hp ψE
  ext q
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hq
    have hlos0 : losDist (R • EuclideanGeometry.unitDir (θF - a * q.2))
        (evaderPos pE0 vE ψE q.1) = 0 := le_antisymm hq.2.2 (losDist_nonneg _ _)
    have heq_pos : evaderPos pE0 vE ψE q.1 = R • EuclideanGeometry.unitDir (θF - a * q.2) :=
      losDist_eq_zero_iff.mp hlos0
    have hmem_ring : evaderPos pE0 vE ψE q.1 ∈ containmentRing R := by
      rw [heq_pos, mem_containmentRing_iff, norm_smul, Real.norm_of_nonneg hR.le,
        EuclideanGeometry.norm_unitDir, mul_one]
    have hq1_eq : q.1 = exitTime pE0 R vE ψE :=
      (evaderPos_mem_containmentRing_iff hp hvE hq.1.1).mp hmem_ring
    rw [hq1_eq, evaderPos_exitTime pE0 R hvE.ne' ψE, hF] at heq_pos
    have hunit : EuclideanGeometry.unitDir (θF - a * 0) =
        EuclideanGeometry.unitDir (θF - a * q.2) := by
      rw [mul_zero, sub_zero]; exact (smul_right_inj hR.ne').mp heq_pos
    have habs : |0 - q.2| < 2 * Real.pi := by
      rw [zero_sub, abs_neg]
      have hle : |q.2| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith [hq.2.1.1], hq.2.1.2⟩
      linarith [Real.pi_pos]
    exact Prod.ext hq1_eq (unitDir_sub_mul_inj_of_abs_lt ha habs hunit).symm
  · rintro rfl
    have hmem := exit_chord_mem_captureConfigSet (pE0 := pE0) (R := R) (ρ := 0) (vE := vE)
      (a := a) (ψE := ψE) (by linarith) le_rfl hvE ha
    rwa [chordOffsetAngle_zero hR.ne'] at hmem

/-- Point-capture closed form for `worstCaseRange` (`ρ = 0`): for `‖pE0‖ < R`, `0 < vE`, and
`a ^ 2 = 1`, `worstCaseRange pE0 R 0 vP vE a ψE = (vP / vE) * (exitDist pE0 R ψE / R)`. -/
theorem worstCaseRange_zero_rho {pE0 : EuclideanSpace ℝ (Fin 2)} {R vP vE a ψE : ℝ}
    (hp : ‖pE0‖ < R) (hvE : 0 < vE) (ha : a ^ 2 = 1) :
    worstCaseRange pE0 R 0 vP vE a ψE = (vP / vE) * (exitDist pE0 R ψE / R) := by
  rw [worstCaseRange_def, captureConfigSet_zero_rho hp hvE ha, Set.image_singleton, csSup_singleton,
    captureConfigObjective_mk, exitTime_def]
  ring

/-! ### Concrete Intended-Domain Benchmark Witnesses -/

/-- **Touch-and-go worst-case benchmark witness**: on the canonical parameter set `R = 1`,
`ρ = 1 / 2`, `vP = 1 / 2`, `vE = 1`, `a = -1`, `pE0 = evaderAxisInit (2 / 5)` at downward heading
`ψE = 3 * π / 2`, worst-case capture strictly exceeds the exit-point capture range and realizes an
interior `IsTouchAndGoCapture` along `worstCaseInitialAngle`. -/
theorem benchmark_worstCase_touchAndGo_witness :
    chordOffsetAngle 1 (1 / 2) +
        (1 / 2 / 1) * (exitDist (evaderAxisInit (2 / 5)) 1 (3 * Real.pi / 2) / 1) <
      worstCaseRange (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (-1) (3 * Real.pi / 2) ∧
    ∃ t ∈ Set.Ioo 0 (exitTime (evaderAxisInit (2 / 5)) 1 1 (3 * Real.pi / 2)),
      IsTouchAndGoCapture (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (-1) (3 * Real.pi / 2)
        (worstCaseInitialAngle (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (-1)
          (3 * Real.pi / 2)) t := by
  let pE0 := evaderAxisInit (2 / 5)
  let ψE := 3 * Real.pi / 2
  have hcos_ψE : Real.cos ψE = 0 := by
    rw [show ψE = Real.pi / 2 + Real.pi by dsimp only [ψE]; ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hsin_ψE : Real.sin ψE = -1 := by
    rw [show ψE = Real.pi / 2 + Real.pi by dsimp only [ψE]; ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  have h_init : ‖pE0‖ + (1 / 2 : ℝ) < 1 := by
    dsimp only [pE0]; rw [norm_evaderAxisInit]; norm_num
  have hp : ‖pE0‖ < (1 : ℝ) := by linarith
  have hexit_dist : exitDist pE0 1 ψE = Real.sqrt (21 / 25) := by
    dsimp only [pE0]; rw [exitDist_evaderAxisInit, hcos_ψE, hsin_ψE]; norm_num
  let F := exitPoint pE0 1 ψE
  have hF0 : F 0 = 2 / 5 := by
    dsimp only [F, pE0]; rw [exitPoint_apply_zero, evaderAxisInit_apply_zero, hcos_ψE]; ring
  have hF1 : F 1 = -Real.sqrt (21 / 25) := by
    dsimp only [F, pE0]
    rw [exitPoint_apply_one, evaderAxisInit_apply_one, hexit_dist, hsin_ψE]; ring
  set θF := Real.arctan2 (F 1) (F 0)
  have hF_unit : F = EuclideanGeometry.unitDir θF := by
    have h := exitPoint_eq_smul_unitDir_arctan2 hp ψE
    rwa [one_smul] at h
  have hcos_θF : Real.cos θF = 2 / 5 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hF_unit
    rw [hF0, EuclideanGeometry.unitDir_apply_zero] at h
    exact h.symm
  have hsin_θF : Real.sin θF = -Real.sqrt (21 / 25) := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hF_unit
    rw [hF1, EuclideanGeometry.unitDir_apply_one] at h
    exact h.symm
  set φ_exc := chordOffsetAngle 1 (1 / 2)
  have hsin_half : Real.sin (φ_exc / 2) = 1 / 4 := by
    have h : φ_exc / 2 = Real.arcsin (1 / 4) := by
      dsimp only [φ_exc]; rw [chordOffsetAngle_def]; ring_nf
    rw [h, Real.sin_arcsin (by norm_num) (by norm_num)]
  have hcos_half : Real.cos (φ_exc / 2) = Real.sqrt (15 / 16) := by
    have h0 : 0 ≤ φ_exc := chordOffsetAngle_nonneg zero_lt_one (by norm_num) (by norm_num)
    have h1 : φ_exc ≤ Real.pi := chordOffsetAngle_le_pi zero_lt_one (by norm_num) (by norm_num)
    rw [Real.cos_eq_sqrt_one_sub_sin_sq (by linarith) (by linarith), hsin_half]
    norm_num
  have hsin_exc : Real.sin φ_exc = Real.sqrt (15 / 16) / 2 := by
    conv_lhs => rw [show φ_exc = 2 * (φ_exc / 2) by ring, Real.sin_two_mul]
    rw [hsin_half, hcos_half]; ring
  have hcos_exc : Real.cos φ_exc = 7 / 8 := by
    conv_lhs => rw [show φ_exc = 2 * (φ_exc / 2) by ring, Real.cos_two_mul']
    have hcs := Real.cos_sq_add_sin_sq (φ_exc / 2)
    rw [hsin_half] at hcs ⊢
    norm_num at hcs ⊢
    linarith
  have hrate : (1 : ℝ) * (1 / 2) * Real.sin φ_exc <
      ⟪F - (1 : ℝ) • EuclideanGeometry.unitDir (θF - (-1) * φ_exc),
        (1 : ℝ) • EuclideanGeometry.unitDir ψE⟫_ℝ := by
    rw [one_smul, one_smul, inner_fin2]
    simp only [PiLp.sub_apply, EuclideanGeometry.unitDir_apply_zero,
      EuclideanGeometry.unitDir_apply_one, hcos_ψE, hsin_ψE,
      show θF - (-1) * φ_exc = θF + φ_exc by ring, Real.sin_add,
      hF1, hcos_θF, hsin_θF, hsin_exc, hcos_exc]
    have h15 : 0 ≤ Real.sqrt (15 / 16) := Real.sqrt_nonneg _
    have h21 : 0 ≤ Real.sqrt (21 / 25) := Real.sqrt_nonneg _
    have hsq15 : Real.sqrt (15 / 16) ^ 2 = 15 / 16 := Real.sq_sqrt (by norm_num)
    have hsq21 : Real.sqrt (21 / 25) ^ 2 = 21 / 25 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hres := touchAndGo_of_pos_exit_losRate (pE0 := pE0) (R := 1) (ρ := 1 / 2) (vP := 1 / 2)
    (vE := 1) (a := -1) (ψE := ψE) h_init (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hrate
  exact ⟨hres.2.1, hres.2.2⟩

/-- **Exit-point worst-case benchmark witness**: on the same canonical parameter set `R = 1`,
`ρ = 1 / 2`, `vP = 1 / 2`, `vE = 1`, `a = -1`, `pE0 = evaderAxisInit (2 / 5)` at horizontal escape
heading `ψE = 0`, worst-case capture is strictly of exit-point type with exact worst-case range
`chordOffsetAngle 1 (1 / 2) + 3 / 10`. -/
theorem benchmark_worstCase_exc_witness :
    worstCaseRange (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (-1) 0 =
      chordOffsetAngle 1 (1 / 2) + 3 / 10 := by
  let pE0 := evaderAxisInit (2 / 5)
  have h_init : ‖pE0‖ + (1 / 2 : ℝ) < 1 := by
    dsimp only [pE0]; rw [norm_evaderAxisInit]; norm_num
  have hexit_dist : exitDist pE0 1 0 = 3 / 5 := by
    dsimp only [pE0]; rw [exitDist_evaderAxisInit]; norm_num
  have hexit_time : exitTime pE0 1 1 0 = 3 / 5 := by
    rw [exitTime_def, hexit_dist, div_one]
  have hF0 : exitPoint pE0 1 0 0 = 1 := by
    dsimp only [pE0]
    rw [exitPoint_apply_zero, evaderAxisInit_apply_zero, hexit_dist, Real.cos_zero]; norm_num
  have hF1 : exitPoint pE0 1 0 1 = 0 := by
    dsimp only [pE0]; rw [exitPoint_apply_one, evaderAxisInit_apply_one, Real.sin_zero]; ring
  have hθF : Real.arctan2 (exitPoint pE0 1 0 1) (exitPoint pE0 1 0 0) = 0 := by
    rw [hF1, hF0]; exact Real.arctan2_eq_zero_iff.mpr ⟨zero_le_one, rfl⟩
  have hge := worstCaseRange_ge_exit_chord (pE0 := pE0) (R := 1) (ρ := 1 / 2) (vP := 1 / 2)
    (vE := 1) (a := -1) (ψE := 0) h_init (by norm_num) zero_lt_one (by norm_num)
  rw [hexit_dist] at hge
  refine le_antisymm ?_ (by linarith)
  have hne := (captureConfigSet_nonempty (pE0 := pE0) (R := 1) (ρ := 1 / 2) (vE := 1) (a := -1)
    (ψE := 0) h_init (by norm_num) zero_lt_one (by norm_num)).image
    (captureConfigObjective 1 (1 / 2))
  rw [worstCaseRange_def]
  refine csSup_le hne ?_
  rintro _ ⟨⟨t, φ⟩, hq, rfl⟩
  rw [captureConfigObjective_mk]
  rcases hq with ⟨ht, hφ, hlos⟩
  dsimp only at ht hφ hlos
  rw [hexit_time] at ht
  rw [hθF] at hlos
  let u := 3 / 5 - t
  have hu_def : u = 3 / 5 - t := rfl
  have hu0 : 0 ≤ u := by linarith [ht.2]
  have hu_le : u ≤ 3 / 5 := by linarith [ht.1]
  have hdist_sq : u ^ 2 + 4 * (1 - u) * Real.sin (φ / 2) ^ 2 ≤ 1 / 4 := by
    have hd : (evaderPos pE0 1 0 t 0 -
        ((1 : ℝ) • EuclideanGeometry.unitDir (0 - (-1) * φ)) 0) ^ 2 +
      (evaderPos pE0 1 0 t 1 -
        ((1 : ℝ) • EuclideanGeometry.unitDir (0 - (-1) * φ)) 1) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← EuclideanGeometry.dist_sq_eq, ← losDist_def]
      nlinarith [losDist_nonneg ((1 : ℝ) • EuclideanGeometry.unitDir (0 - (-1) * φ))
        (evaderPos pE0 1 0 t)]
    dsimp only [pE0] at hd
    simp only [evaderPos_apply_zero, evaderPos_apply_one, evaderAxisInit_apply_zero,
      evaderAxisInit_apply_one, Real.cos_zero, Real.sin_zero, one_mul, mul_one, mul_zero,
      add_zero, one_smul, show 0 - (-1) * φ = φ by ring,
      EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one] at hd
    have hcos_two : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
      conv_lhs => rw [show φ = 2 * (φ / 2) by ring, Real.cos_two_mul']
      linear_combination Real.cos_sq_add_sin_sq (φ / 2)
    have hcs := Real.cos_sq_add_sin_sq φ
    rw [show 2 / 5 + t = 1 - u by linarith [hu_def]] at hd
    nlinarith
  let a₀ := Real.arcsin (1 / 4)
  have hchord : chordOffsetAngle 1 (1 / 2) = 2 * a₀ := by
    rw [chordOffsetAngle_def]; dsimp only [a₀]; congr 1; norm_num
  rw [hchord]
  rcases le_or_gt (φ / 2) a₀ with hle | hgt
  · linarith
  · have ha₀_pos : 0 ≤ a₀ := Real.arcsin_nonneg.mpr (by norm_num)
    have hsin_a₀ : Real.sin a₀ = 1 / 4 := Real.sin_arcsin (by norm_num) (by norm_num)
    have hb₀_le : φ / 2 ≤ Real.pi / 4 := by linarith [hφ.2]
    have hsin_gt : 1 / 4 < Real.sin (φ / 2) := by
      rw [← hsin_a₀]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos, ha₀_pos])
        (by linarith [Real.pi_pos, hb₀_le]) hgt
    have hu_lt_quarter : u < 1 / 4 := by
      have hsin_sq : 1 / 16 < Real.sin (φ / 2) ^ 2 := by nlinarith
      have hpos : 0 < (1 - u) * (Real.sin (φ / 2) ^ 2 - 1 / 16) :=
        mul_pos (by linarith) (by linarith)
      nlinarith
    have hsin_sq_lt : Real.sin (φ / 2) ^ 2 < 1 / 12 := by nlinarith
    have hsin_diff_le : Real.sin (φ / 2) - 1 / 4 ≤ u / 6 := by
      have hprod : (Real.sin (φ / 2) - 1 / 4) * (Real.sin (φ / 2) + 1 / 4) =
          Real.sin (φ / 2) ^ 2 - 1 / 16 := by ring
      have h2 : 3 * (Real.sin (φ / 2) ^ 2 - 1 / 16) ≤ u / 4 := by nlinarith
      nlinarith
    let f : ℝ → ℝ := fun x ↦ x - a₀
    let B : ℝ → ℝ := fun x ↦ (5 / 4) * (Real.sin x - Real.sin a₀)
    have hf_cont : ContinuousOn f (Set.Icc a₀ (φ / 2)) :=
      (continuous_id.sub continuous_const).continuousOn
    have hB_cont : ContinuousOn B (Set.Icc a₀ (φ / 2)) :=
      (continuous_const.mul (Real.continuous_sin.sub continuous_const)).continuousOn
    have hf_deriv : ∀ x ∈ Set.Ico a₀ (φ / 2), HasDerivWithinAt f 1 (Set.Ici x) x :=
      fun x _ ↦ ((hasDerivAt_id x).sub_const a₀).hasDerivWithinAt
    have hB_deriv : ∀ x ∈ Set.Ico a₀ (φ / 2),
        HasDerivWithinAt B ((5 / 4) * Real.cos x) (Set.Ici x) x := fun x _ ↦
      (((Real.hasDerivAt_sin x).sub_const (Real.sin a₀)).const_mul (5 / 4)).hasDerivWithinAt
    have hbound : ∀ x ∈ Set.Ico a₀ (φ / 2), 1 ≤ (5 / 4) * Real.cos x := by
      intro x hx
      have hsin_x_nn : 0 ≤ Real.sin x :=
        Real.sin_nonneg_of_nonneg_of_le_pi (ha₀_pos.trans hx.1)
          (hx.2.le.trans (by linarith [Real.pi_pos, hb₀_le]))
      have hsin_x_le : Real.sin x ≤ Real.sin (φ / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, ha₀_pos, hx.1])
          (by linarith [Real.pi_pos, hb₀_le]) hx.2.le
      have hcos_x_pos : 0 < Real.cos x :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ha₀_pos, hx.1],
          by linarith [Real.pi_pos, hb₀_le, hx.2]⟩
      have hcs := Real.cos_sq_add_sin_sq x
      have hcos_sq : (4 / 5) ^ 2 < Real.cos x ^ 2 := by nlinarith
      nlinarith
    have hmvt := image_le_of_deriv_right_le_deriv_boundary hf_cont hf_deriv
      (by simp [f, B]) hB_cont hB_deriv hbound ⟨hgt.le, le_rfl⟩
    dsimp only [f, B] at hmvt
    rw [hsin_a₀] at hmvt
    linarith

end Papers.arxiv_2310_01203
