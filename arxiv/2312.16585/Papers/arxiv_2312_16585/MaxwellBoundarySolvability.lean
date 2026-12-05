module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ruo Li, Yixiao Lu, Yanli Wang,
"A highly efficient asymptotic preserving IMEX method for the quantum BGK equation",
arXiv:2312.16585 (v1), https://arxiv.org/abs/2312.16585v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_16585.MaxwellBoundary

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quantum Maxwell Wall Solvability and Adjusted Supercritical Bose Boundary

Fermi–Dirac and Bose–Einstein wall fugacity solvability, the critical Bose normal-flux bound and
supercritical breakdown, the repaired scaled critical Bose boundary condition, and genuine-carrier
counterexamples to the sign-reversed literal display of Section 5.4 of
Li, Lu, and Wang (`arXiv:2312.16585v1`), proved entirely under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2312_16585`:

* Fermi wall solvability (`0 < θ₀`): `strictMonoOn_fermi_incomingWallNormalFlux`,
  `tendsto_fermi_incomingWallNormalFlux_zero`, `tendsto_fermi_incomingWallNormalFlux_atTop`,
  `existsUnique_fermi_wall_fugacity`, `existsUnique_fermi_wall_fugacity_three`.
* Bose critical wall flux & solvability dichotomy (`θ₀ < 0`): `criticalBoseWallFlux`,
  `criticalBoseWallFlux_def`, `criticalBoseWallFlux_pos`, `criticalBoseWallFlux_three_eq`,
  `incomingWallNormalFlux_bose_critical`, `strictMonoOn_bose_incomingWallNormalFlux`,
  `existsUnique_bose_wall_fugacity`, `existsUnique_bose_wall_fugacity_three`,
  `not_exists_bose_wall_fugacity_of_gt`, `not_exists_bose_wall_fugacity_three_of_gt`,
  `exists_supercritical_bose_wall_state`.
* Adjusted critical Bose boundary condition & erratum counterexamples:
  `adjustedQuantumMaxwellBoundary`, `adjustedQuantumMaxwellBoundary_def`,
  `adjustedQuantumMaxwellBoundary_apply`, `adjustedQuantumMaxwellBoundary_one`,
  `adjustedQuantumMaxwellBoundary_nonneg`,
  `boundaryNormalMassFlux_adjustedQuantumMaxwellBoundary`,
  `existsUnique_adjusted_bose_wall_scale`, `existsUnique_adjusted_bose_wall_scale_three`,
  `paperLiteralAdjustedBoundary`, `paperLiteralAdjustedBoundary_def`,
  `paperLiteralAdjustedBoundary_apply`, `paperAdjustedBoundary_literal_halfspace_flux_pos`,
  `paperOutgoingAdjustedBoundary`, `paperOutgoingAdjustedBoundary_def`,
  `paperOutgoingAdjustedBoundary_apply`,
  `paperAdjustedBoundary_outgoing_branch_forces_unit_scale`.

## Source correspondence

* `article_experiment.tex`, Section 5.4 (`\label{sec:cavity}`, lines 293–315):
  `\label{eq:Boundary}`, `\label{eq:ad_BC}`.

## Formalization Notes

* `article_experiment.tex:310` (`\eqref{eq:ad_BC}`, `arXiv:2312.16585v1`) writes
  `f^w(t, x_0, v) = C^w M_q^w(t, x_0, v)` with `z^w = -1 / θ_0` on `(v - u^w) · n_0 ≥ 0`,
  reversing the incoming-velocity inequality `(v - u^w) · n_0 ≤ 0` of `\eqref{eq:Boundary}`
  (where `n_0` is the outer unit normal). On `{v | 0 ≤ (v - u^w) · n_0}`, a positive multiple
  `C^w M_q^w` alone has strictly positive normal flux for every `C^w > 0`
  (`paperAdjustedBoundary_literal_halfspace_flux_pos`), while replacing the outgoing branch
  `(v - u^w) · n_0 ≥ 0` in `\eqref{eq:Boundary}` by `C^w M_q^w` forces `C^w = 1` and discards
  the interior trace `f` (`paperAdjustedBoundary_outgoing_branch_forces_unit_scale`). The sharp
  repair `adjustedQuantumMaxwellBoundary` rescales `criticalBoseMaxwellian uWall TWall θ₀` by
  `C^w > 0` on the incoming half-space `(v - u^w) · n_0 ≤ 0` while keeping `f` on
  `(v - u^w) · n_0 > 0`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2312_16585

/-! ### Section 3: Fermi–Dirac Wall Fugacity Solvability (`0 < θ₀`) -/

section FermiWallSolvability

private lemma hasDerivAt_scaled_polylog {s θ₀ z : ℝ} (hs : 1 < s) (hθ : θ₀ ≠ 0)
    (hz : 0 < z) (hy : -1 < z * θ₀) :
    HasDerivAt (fun w ↦ -(1 / θ₀) * Real.boseEinsteinIntegral s (-w * θ₀))
      (Real.boseEinsteinIntegral (s - 1) (-z * θ₀) / (-z * θ₀)) z := by
  have hy_lt : -z * θ₀ < 1 := by linarith
  have hy_ne : -z * θ₀ ≠ 0 :=
    (neg_mul z θ₀).symm ▸ neg_ne_zero.mpr (mul_ne_zero hz.ne' hθ)
  have hlin : HasDerivAt (fun w : ℝ ↦ -w * θ₀) (-θ₀) z := by
    simpa [neg_mul] using (hasDerivAt_id z).neg.mul_const θ₀
  have hcomp := (Real.hasDerivAt_boseEinsteinIntegral hs hy_lt hy_ne).comp z hlin
  have hmul := hcomp.const_mul (-(1 / θ₀))
  refine hmul.congr_deriv ?_
  field_simp [hθ]

/-- In the Fermi–Dirac regime (`0 < θ₀`, `2 ≤ D`, `0 < TWall`, `‖n₀‖ = 1`), the incoming wall
normal mass flux is strictly increasing with respect to the wall fugacity `zWall ∈ (0, ∞)`. -/
theorem strictMonoOn_fermi_incomingWallNormalFlux {D : ℕ} (hD : 2 ≤ D)
    (uWall : EuclideanSpace ℝ (Fin D)) {n₀ : EuclideanSpace ℝ (Fin D)} (hn₀ : ‖n₀‖ = 1)
    {TWall θ₀ : ℝ} (hT : 0 < TWall) (hθ : 0 < θ₀) :
    StrictMonoOn (fun zWall ↦ incomingWallNormalFlux uWall n₀ zWall TWall θ₀) (Ioi 0) := by
  let s : ℝ := ((D + 1 : ℕ) : ℝ) / 2
  have hs : 1 < s := by
    dsimp [s]; have : (3 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ D + 1)
    linarith
  let C : ℝ := (2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) * TWall ^ s
  have hC : 0 < C :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hT _)
  let g : ℝ → ℝ := fun z ↦ C * (-(1 / θ₀) * Real.boseEinsteinIntegral s (-z * θ₀))
  have hg_cont : ContinuousOn g (Ioi 0) := by
    refine continuousOn_const.mul (continuousOn_const.mul ?_)
    refine (Real.continuousOn_boseEinsteinIntegral_Iio (by linarith)).comp
      ((continuous_id.neg.mul continuous_const).continuousOn) fun z (hz : 0 < z) ↦ ?_
    change -z * θ₀ < 1
    nlinarith
  have hg_deriv : ∀ z ∈ interior (Ioi (0 : ℝ)), 0 < deriv g z := by
    rw [interior_Ioi]
    intro z (hz : 0 < z)
    have hy_neg : -z * θ₀ < 0 := by nlinarith
    have hd := (hasDerivAt_scaled_polylog hs hθ.ne' hz (by nlinarith)).const_mul C
    rw [hd.deriv]
    exact mul_pos hC (div_pos_of_neg_of_neg
      (Real.boseEinsteinIntegral_neg_of_neg (by linarith) hy_neg) hy_neg)
  have hmono_g : StrictMonoOn g (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hg_cont hg_deriv
  refine hmono_g.congr fun z (hz : 0 < z) ↦ ?_
  rw [incomingWallNormalFlux_eq_polylog hD uWall hn₀ hz hT hθ.ne' (by nlinarith)]
  dsimp [g, C, s]; ring

/-- Right-hand limit `incomingWallNormalFlux → 0` as `zWall → 0⁺` in the Fermi–Dirac regime. -/
theorem tendsto_fermi_incomingWallNormalFlux_zero {D : ℕ} (hD : 2 ≤ D)
    (uWall : EuclideanSpace ℝ (Fin D)) {n₀ : EuclideanSpace ℝ (Fin D)} (hn₀ : ‖n₀‖ = 1)
    {TWall θ₀ : ℝ} (hT : 0 < TWall) (hθ : 0 < θ₀) :
    Tendsto (fun zWall ↦ incomingWallNormalFlux uWall n₀ zWall TWall θ₀)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  let s : ℝ := ((D + 1 : ℕ) : ℝ) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  let C : ℝ := -(1 / θ₀) * (2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) * TWall ^ s
  let g : ℝ → ℝ := fun z ↦ C * Real.boseEinsteinIntegral s (-z * θ₀)
  have hg0 : g 0 = 0 := by simp [g, Real.boseEinsteinIntegral_zero]
  have hg_cont : ContinuousAt g 0 := by
    refine continuousAt_const.mul ?_
    exact ((Real.continuousOn_boseEinsteinIntegral_Iio hs).continuousAt
      (Iio_mem_nhds zero_lt_one)).comp_of_eq
      (continuous_id.neg.mul continuous_const).continuousAt (by simp)
  have htend : Tendsto g (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h : Tendsto g (nhdsWithin 0 (Ioi 0)) (nhds (g 0)) := hg_cont.continuousWithinAt.tendsto
    rwa [hg0] at h
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  rw [incomingWallNormalFlux_eq_polylog hD uWall hn₀ hz hT hθ.ne' (by nlinarith)]

/-- Unbounded growth `incomingWallNormalFlux → +∞` as `zWall → +∞` in the Fermi–Dirac regime
(`0 < θ₀`, `2 ≤ D`), driven by Sommerfeld logarithmic polylogarithm growth
`(log(z^w θ₀))^{(D+1)/2}`. -/
theorem tendsto_fermi_incomingWallNormalFlux_atTop {D : ℕ} (hD : 2 ≤ D)
    (uWall : EuclideanSpace ℝ (Fin D)) {n₀ : EuclideanSpace ℝ (Fin D)} (hn₀ : ‖n₀‖ = 1)
    {TWall θ₀ : ℝ} (hT : 0 < TWall) (hθ : 0 < θ₀) :
    Tendsto (fun zWall ↦ incomingWallNormalFlux uWall n₀ zWall TWall θ₀) atTop atTop := by
  let s : ℝ := ((D + 1 : ℕ) : ℝ) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hlog_atBot : Tendsto (fun y : ℝ ↦ (Real.log (-y)) ^ s) atBot atTop :=
    (tendsto_rpow_atTop hs).comp (Real.tendsto_log_atTop.comp tendsto_neg_atBot_atTop)
  have hpos_lim : 0 < 1 / Real.Gamma (s + 1) :=
    div_pos zero_lt_one (Real.Gamma_pos_of_pos (by positivity))
  have hprod := Filter.Tendsto.pos_mul_atTop hpos_lim
    (Real.tendsto_neg_boseEinsteinIntegral_div_log_rpow_atBot hs) hlog_atBot
  have hneg_poly_atBot :
      Tendsto (fun y : ℝ ↦ -Real.boseEinsteinIntegral s y) atBot atTop := by
    refine hprod.congr' ?_
    filter_upwards [eventually_lt_atBot (-1 : ℝ)] with y hy
    have hlog_pos : 0 < Real.log (-y) := Real.log_pos (by linarith)
    exact div_mul_cancel₀ (-Real.boseEinsteinIntegral s y)
      (Real.rpow_pos_of_pos hlog_pos s).ne'
  have hy_atBot : Tendsto (fun z : ℝ ↦ -z * θ₀) atTop atBot := by
    have h1 : Tendsto (fun z : ℝ ↦ z * (-θ₀)) atTop atBot :=
      tendsto_id.atTop_mul_const_of_neg (neg_lt_zero.mpr hθ)
    exact h1.congr fun z ↦ by ring
  have hcomp : Tendsto (fun z : ℝ ↦ -Real.boseEinsteinIntegral s (-z * θ₀)) atTop atTop :=
    hneg_poly_atBot.comp hy_atBot
  let K : ℝ := (1 / θ₀) * (2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) * TWall ^ s
  have hK : 0 < K := by positivity
  have hscaled :
      Tendsto (fun z : ℝ ↦ K * (-Real.boseEinsteinIntegral s (-z * θ₀))) atTop atTop :=
    Filter.Tendsto.pos_mul_atTop hK tendsto_const_nhds hcomp
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [incomingWallNormalFlux_eq_polylog hD uWall hn₀ hz hT hθ.ne' (by nlinarith)]
  dsimp [K, s]; ring

/-- Unique Fermi–Dirac wall fugacity solvability (`2 ≤ D`, `0 < θ₀`, `0 < TWall`, `‖n₀‖ = 1`):
for every interior state `f` with integrable and strictly positive outgoing normal mass flux,
there exists a unique wall fugacity `zWall > 0` satisfying zero boundary normal mass flux. -/
theorem existsUnique_fermi_wall_fugacity {D : ℕ} (hD : 2 ≤ D)
    (uWall : EuclideanSpace ℝ (Fin D)) {n₀ : EuclideanSpace ℝ (Fin D)} (hn₀ : ‖n₀‖ = 1)
    {TWall θ₀ : ℝ} (hT : 0 < TWall) (hθ : 0 < θ₀)
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hOut_int : IntegrableOn (fun v ↦ inner ℝ (v - uWall) n₀ * f v)
      {v | 0 < inner ℝ (v - uWall) n₀})
    (hOut_pos : 0 < outgoingNormalMassFlux uWall n₀ f) :
    ∃! zWall : ℝ, 0 < zWall ∧
      boundaryNormalMassFlux uWall n₀ (quantumMaxwellBoundary zWall uWall TWall θ₀ n₀ f) = 0 := by
  let s : ℝ := ((D + 1 : ℕ) : ℝ) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  let C : ℝ := -(1 / θ₀) * (2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) * TWall ^ s
  let g : ℝ → ℝ := fun z ↦ C * Real.boseEinsteinIntegral s (-z * θ₀)
  have hg_eq : ∀ {z : ℝ}, 0 < z → incomingWallNormalFlux uWall n₀ z TWall θ₀ = g z := by
    intro z hz
    rw [incomingWallNormalFlux_eq_polylog hD uWall hn₀ hz hT hθ.ne' (by nlinarith)]
  have hg0 : g 0 = 0 := by simp [g, Real.boseEinsteinIntegral_zero]
  have hg_cont : ContinuousOn g (Ici 0) := by
    refine continuousOn_const.mul ?_
    refine (Real.continuousOn_boseEinsteinIntegral_Iio hs).comp
      ((continuous_id.neg.mul continuous_const).continuousOn) fun z (hz : 0 ≤ z) ↦ ?_
    change -z * θ₀ < 1
    nlinarith
  have hatTop := tendsto_fermi_incomingWallNormalFlux_atTop hD uWall hn₀ hT hθ
  obtain ⟨Z, hZ_ge, hZ_pos⟩ :=
    ((tendsto_atTop.mp hatTop (outgoingNormalMassFlux uWall n₀ f)).and
      (eventually_gt_atTop (0 : ℝ))).exists
  rw [hg_eq hZ_pos] at hZ_ge
  have hmem : outgoingNormalMassFlux uWall n₀ f ∈ Icc (g 0) (g Z) :=
    ⟨by rw [hg0]; exact hOut_pos.le, hZ_ge⟩
  obtain ⟨zWall, hz_mem, hz_val⟩ :=
    intermediate_value_Icc hZ_pos.le (hg_cont.mono Icc_subset_Ici_self) hmem
  have hz_pos : 0 < zWall := lt_of_le_of_ne hz_mem.1 fun h0 ↦ by
    have hz_val0 : g 0 = outgoingNormalMassFlux uWall n₀ f := by rw [h0]; exact hz_val
    rw [hg0] at hz_val0
    linarith
  have hzero_iff : ∀ {z : ℝ}, 0 < z →
      (boundaryNormalMassFlux uWall n₀ (quantumMaxwellBoundary z uWall TWall θ₀ n₀ f) = 0 ↔
        incomingWallNormalFlux uWall n₀ z TWall θ₀ = outgoingNormalMassFlux uWall n₀ f) := by
    intro z hz
    exact boundaryNormalMassFlux_quantumMaxwellBoundary_eq_zero_iff uWall n₀ z TWall θ₀ f
      (integrableOn_incomingWallNormalFlux hD uWall hn₀ hz hT (by nlinarith)) hOut_int
  have hmono := strictMonoOn_fermi_incomingWallNormalFlux hD uWall hn₀ hT hθ
  refine ⟨zWall, ⟨hz_pos, (hzero_iff hz_pos).mpr ((hg_eq hz_pos).trans hz_val)⟩, ?_⟩
  rintro z' ⟨hz'_pos, hz'_zero⟩
  exact hmono.injOn hz'_pos hz_pos (((hzero_iff hz'_pos).mp hz'_zero).trans
    ((hg_eq hz_pos).trans hz_val).symm)

/-- Three-dimensional specialization (`D = 3`) of unique Fermi–Dirac wall fugacity
solvability. -/
theorem existsUnique_fermi_wall_fugacity_three
    (uWall : EuclideanSpace ℝ (Fin 3)) {n₀ : EuclideanSpace ℝ (Fin 3)} (hn₀ : ‖n₀‖ = 1)
    {TWall θ₀ : ℝ} (hT : 0 < TWall) (hθ : 0 < θ₀)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hOut_int : IntegrableOn (fun v ↦ inner ℝ (v - uWall) n₀ * f v)
      {v | 0 < inner ℝ (v - uWall) n₀})
    (hOut_pos : 0 < outgoingNormalMassFlux uWall n₀ f) :
    ∃! zWall : ℝ, 0 < zWall ∧
      boundaryNormalMassFlux uWall n₀ (quantumMaxwellBoundary zWall uWall TWall θ₀ n₀ f) = 0 :=
  existsUnique_fermi_wall_fugacity (by decide : 2 ≤ 3) uWall hn₀ hT hθ hOut_int hOut_pos

end FermiWallSolvability

/-! ### Section 4: Critical Bose Wall Flux and Solvability Dichotomy (`θ₀ < 0`) -/

section BoseWallDichotomy

/-- Maximum admissible incoming normal mass flux of a Bose–Einstein quantum Maxwellian wall
(`θ₀ < 0`), attained at the critical fugacity `z^w = -θ₀⁻¹`:
`(2 π)^{(D-1)/2} (T^w)^{(D+1)/2} / |θ₀| * Li_{(D+1)/2}(1)`. -/
noncomputable def criticalBoseWallFlux (D : ℕ) (TWall θ₀ : ℝ) : ℝ :=
  (2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) * TWall ^ (((D + 1 : ℕ) : ℝ) / 2) / |θ₀| *
    Real.boseEinsteinIntegral (((D + 1 : ℕ) : ℝ) / 2) 1

/-- Unfolding identity for `criticalBoseWallFlux`. -/
theorem criticalBoseWallFlux_def (D : ℕ) (TWall θ₀ : ℝ) :
    criticalBoseWallFlux D TWall θ₀ =
      (2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) * TWall ^ (((D + 1 : ℕ) : ℝ) / 2) / |θ₀| *
        Real.boseEinsteinIntegral (((D + 1 : ℕ) : ℝ) / 2) 1 := by
  rfl

/-- Strict positivity of `criticalBoseWallFlux` for `2 ≤ D`, `0 < TWall`, and `θ₀ ≠ 0`. -/
theorem criticalBoseWallFlux_pos {D : ℕ} (hD : 2 ≤ D) {TWall θ₀ : ℝ}
    (hT : 0 < TWall) (hθ : θ₀ ≠ 0) :
    0 < criticalBoseWallFlux D TWall θ₀ := by
  rw [criticalBoseWallFlux_def]
  have hs : 1 < ((D + 1 : ℕ) : ℝ) / 2 := by
    have : (3 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ D + 1)
    linarith
  have h1 : 0 < (2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < TWall ^ (((D + 1 : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos hT _
  have h3 : 0 < |θ₀| := abs_pos.mpr hθ
  have h4 : 0 < Real.boseEinsteinIntegral (((D + 1 : ℕ) : ℝ) / 2) 1 :=
    Real.boseEinsteinIntegral_one_right_pos hs
  positivity

/-- Three-dimensional closed form `criticalBoseWallFlux 3 TWall θ₀ = π^3 (T^w)^2 / (3 |θ₀|)`. -/
theorem criticalBoseWallFlux_three_eq (TWall θ₀ : ℝ) :
    criticalBoseWallFlux 3 TWall θ₀ = Real.pi ^ 3 * TWall ^ 2 / (3 * |θ₀|) := by
  have h1 : ((3 - 1 : ℕ) : ℝ) / 2 = 1 := by norm_num
  have h2 : ((3 + 1 : ℕ) : ℝ) / 2 = 2 := by norm_num
  rw [criticalBoseWallFlux_def, h1, h2, Real.rpow_one, Real.rpow_two,
    Real.boseEinsteinIntegral_two_one]
  ring

/-- At the critical Bose fugacity `zWall = -θ₀⁻¹` (`θ₀ < 0`), `incomingWallNormalFlux` equals
`criticalBoseWallFlux D TWall θ₀` across all dimensions `2 ≤ D`. -/
theorem incomingWallNormalFlux_bose_critical {D : ℕ} (hD : 2 ≤ D)
    (uWall : EuclideanSpace ℝ (Fin D)) {n₀ : EuclideanSpace ℝ (Fin D)} (hn₀ : ‖n₀‖ = 1)
    {TWall θ₀ : ℝ} (hT : 0 < TWall) (hθ : θ₀ < 0) :
    incomingWallNormalFlux uWall n₀ (-θ₀⁻¹) TWall θ₀ = criticalBoseWallFlux D TWall θ₀ := by
  have hz : 0 < -θ₀⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hθ)
  have hcrit : (-θ₀⁻¹) * θ₀ = -1 := by rw [neg_mul, inv_mul_cancel₀ hθ.ne]
  rw [incomingWallNormalFlux_eq_polylog hD uWall hn₀ hz hT hθ.ne hcrit.ge,
    show -(-θ₀⁻¹) * θ₀ = 1 by linear_combination -hcrit, criticalBoseWallFlux_def,
    abs_of_neg hθ]
  field_simp [hθ.ne]

private lemma strictMonoOn_bose_polylog_model {D : ℕ} (hD : 2 ≤ D) {TWall θ₀ : ℝ}
    (hT : 0 < TWall) (hθ : θ₀ < 0) :
    ContinuousOn (fun z ↦ -(1 / θ₀) * (2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) *
        TWall ^ (((D + 1 : ℕ) : ℝ) / 2) *
        Real.boseEinsteinIntegral (((D + 1 : ℕ) : ℝ) / 2) (-z * θ₀))
      (Icc 0 (-θ₀⁻¹)) ∧
    StrictMonoOn (fun z ↦ -(1 / θ₀) * (2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) *
        TWall ^ (((D + 1 : ℕ) : ℝ) / 2) *
        Real.boseEinsteinIntegral (((D + 1 : ℕ) : ℝ) / 2) (-z * θ₀))
      (Icc 0 (-θ₀⁻¹)) := by
  let s : ℝ := ((D + 1 : ℕ) : ℝ) / 2
  have hs : 1 < s := by
    dsimp [s]; have : (3 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ D + 1)
    linarith
  let C : ℝ := (2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) * TWall ^ s
  have hC : 0 < C :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hT _)
  let g : ℝ → ℝ := fun z ↦ -(1 / θ₀) * (2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) *
    TWall ^ s * Real.boseEinsteinIntegral s (-z * θ₀)
  have hg_cont : ContinuousOn g (Icc 0 (-θ₀⁻¹)) := by
    refine continuousOn_const.mul ?_
    refine (Real.continuousOn_boseEinsteinIntegral_Iic hs).comp
      ((continuous_id.neg.mul continuous_const).continuousOn) fun z hz ↦ ?_
    change -z * θ₀ ≤ 1
    have hmul := mul_le_mul_of_nonneg_right hz.2 (neg_nonneg.mpr hθ.le)
    rw [neg_mul_neg, inv_mul_cancel₀ hθ.ne, mul_neg, ← neg_mul] at hmul
    exact hmul
  have hg_deriv : ∀ z ∈ interior (Icc 0 (-θ₀⁻¹)), 0 < deriv g z := by
    rw [interior_Icc]
    intro z ⟨hz0, hzc⟩
    have hy_lt : -z * θ₀ < 1 := by
      have hmul := mul_lt_mul_of_pos_right hzc (neg_pos.mpr hθ)
      rw [neg_mul_neg, inv_mul_cancel₀ hθ.ne, mul_neg, ← neg_mul] at hmul
      exact hmul
    have hy_pos : 0 < -z * θ₀ := by nlinarith
    have hd_eq : g = fun w ↦ C * (-(1 / θ₀) * Real.boseEinsteinIntegral s (-w * θ₀)) := by
      ext w; dsimp [g, C]; ring
    rw [hd_eq, ((hasDerivAt_scaled_polylog hs hθ.ne hz0 (by linarith)).const_mul C).deriv]
    exact mul_pos hC (div_pos
      (Real.boseEinsteinIntegral_pos_of_mem_Ioo (by linarith) ⟨hy_pos, hy_lt⟩) hy_pos)
  exact ⟨hg_cont, strictMonoOn_of_deriv_pos (convex_Icc 0 (-θ₀⁻¹)) hg_cont hg_deriv⟩

/-- Strict monotonicity of `incomingWallNormalFlux` with respect to `zWall ∈ (0, -θ₀⁻¹]` in the
Bose–Einstein regime (`θ₀ < 0`, `2 ≤ D`, `0 < TWall`, `‖n₀‖ = 1`). -/
theorem strictMonoOn_bose_incomingWallNormalFlux {D : ℕ} (hD : 2 ≤ D)
    (uWall : EuclideanSpace ℝ (Fin D)) {n₀ : EuclideanSpace ℝ (Fin D)} (hn₀ : ‖n₀‖ = 1)
    {TWall θ₀ : ℝ} (hT : 0 < TWall) (hθ : θ₀ < 0) :
    StrictMonoOn (fun zWall ↦ incomingWallNormalFlux uWall n₀ zWall TWall θ₀)
      (Ioc 0 (-θ₀⁻¹)) := by
  refine ((strictMonoOn_bose_polylog_model hD hT hθ).2.mono Ioc_subset_Icc_self).congr ?_
  intro z ⟨hz0, hzc⟩
  have hy : -1 ≤ z * θ₀ := by
    have hmul := mul_le_mul_of_nonneg_right hzc (neg_nonneg.mpr hθ.le)
    rw [neg_mul_neg, inv_mul_cancel₀ hθ.ne] at hmul
    linarith
  exact (incomingWallNormalFlux_eq_polylog hD uWall hn₀ hz0 hT hθ.ne hy).symm

/-- Subcritical/critical Bose wall solvability (`2 ≤ D`, `θ₀ < 0`, `0 < TWall`, `‖n₀‖ = 1`):
whenever `0 < outgoingNormalMassFlux uWall n₀ f ≤ criticalBoseWallFlux D TWall θ₀`, there exists
a unique admissible wall fugacity `zWall ∈ (0, -θ₀⁻¹]` satisfying zero normal mass flux. -/
theorem existsUnique_bose_wall_fugacity {D : ℕ} (hD : 2 ≤ D)
    (uWall : EuclideanSpace ℝ (Fin D)) {n₀ : EuclideanSpace ℝ (Fin D)} (hn₀ : ‖n₀‖ = 1)
    {TWall θ₀ : ℝ} (hT : 0 < TWall) (hθ : θ₀ < 0)
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hOut_int : IntegrableOn (fun v ↦ inner ℝ (v - uWall) n₀ * f v)
      {v | 0 < inner ℝ (v - uWall) n₀})
    (hOut_pos : 0 < outgoingNormalMassFlux uWall n₀ f)
    (hOut_le : outgoingNormalMassFlux uWall n₀ f ≤ criticalBoseWallFlux D TWall θ₀) :
    ∃! zWall : ℝ, zWall ∈ Ioc 0 (-θ₀⁻¹) ∧
      boundaryNormalMassFlux uWall n₀ (quantumMaxwellBoundary zWall uWall TWall θ₀ n₀ f) = 0 := by
  let g : ℝ → ℝ := fun z ↦ -(1 / θ₀) * (2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) *
    TWall ^ (((D + 1 : ℕ) : ℝ) / 2) *
    Real.boseEinsteinIntegral (((D + 1 : ℕ) : ℝ) / 2) (-z * θ₀)
  obtain ⟨hg_cont, hg_mono⟩ := strictMonoOn_bose_polylog_model hD hT hθ
  have hzc_pos : 0 < -θ₀⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hθ)
  have hg_eq : ∀ {z : ℝ}, z ∈ Ioc 0 (-θ₀⁻¹) →
      incomingWallNormalFlux uWall n₀ z TWall θ₀ = g z := by
    intro z ⟨hz0, hzc⟩
    have hy : -1 ≤ z * θ₀ := by
      have hmul := mul_le_mul_of_nonneg_right hzc (neg_nonneg.mpr hθ.le)
      rw [neg_mul_neg, inv_mul_cancel₀ hθ.ne] at hmul; linarith
    exact incomingWallNormalFlux_eq_polylog hD uWall hn₀ hz0 hT hθ.ne hy
  have hg0 : g 0 = 0 := by simp [g, Real.boseEinsteinIntegral_zero]
  have hgc : g (-θ₀⁻¹) = criticalBoseWallFlux D TWall θ₀ := by
    rw [← hg_eq ⟨hzc_pos, le_rfl⟩, incomingWallNormalFlux_bose_critical hD uWall hn₀ hT hθ]
  have hmem : outgoingNormalMassFlux uWall n₀ f ∈ Icc (g 0) (g (-θ₀⁻¹)) :=
    ⟨by rw [hg0]; exact hOut_pos.le, by rw [hgc]; exact hOut_le⟩
  obtain ⟨zWall, hz_cc, hz_val⟩ := intermediate_value_Icc hzc_pos.le hg_cont hmem
  have hz0 : 0 < zWall := lt_of_le_of_ne hz_cc.1 fun h0 ↦ by
    have hz_val0 : g 0 = outgoingNormalMassFlux uWall n₀ f := by rw [h0]; exact hz_val
    rw [hg0] at hz_val0
    linarith
  have hz_mem : zWall ∈ Ioc 0 (-θ₀⁻¹) := ⟨hz0, hz_cc.2⟩
  have hzero_iff : ∀ {z : ℝ}, z ∈ Ioc 0 (-θ₀⁻¹) →
      (boundaryNormalMassFlux uWall n₀ (quantumMaxwellBoundary z uWall TWall θ₀ n₀ f) = 0 ↔
        incomingWallNormalFlux uWall n₀ z TWall θ₀ = outgoingNormalMassFlux uWall n₀ f) := by
    intro z ⟨hz_p, hz_le⟩
    have hy : -1 ≤ z * θ₀ := by
      have hmul := mul_le_mul_of_nonneg_right hz_le (neg_nonneg.mpr hθ.le)
      rw [neg_mul_neg, inv_mul_cancel₀ hθ.ne] at hmul; linarith
    exact boundaryNormalMassFlux_quantumMaxwellBoundary_eq_zero_iff uWall n₀ z TWall θ₀ f
      (integrableOn_incomingWallNormalFlux hD uWall hn₀ hz_p hT hy) hOut_int
  refine ⟨zWall, ⟨hz_mem, (hzero_iff hz_mem).mpr ((hg_eq hz_mem).trans hz_val)⟩, ?_⟩
  rintro z' ⟨hz'_mem, hz'_zero⟩
  exact hg_mono.injOn (Ioc_subset_Icc_self hz'_mem) (Ioc_subset_Icc_self hz_mem)
    (((hg_eq hz'_mem).symm.trans ((hzero_iff hz'_mem).mp hz'_zero)).trans hz_val.symm)

/-- Three-dimensional specialization (`D = 3`) of subcritical/critical Bose wall solvability. -/
theorem existsUnique_bose_wall_fugacity_three
    (uWall : EuclideanSpace ℝ (Fin 3)) {n₀ : EuclideanSpace ℝ (Fin 3)} (hn₀ : ‖n₀‖ = 1)
    {TWall θ₀ : ℝ} (hT : 0 < TWall) (hθ : θ₀ < 0)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hOut_int : IntegrableOn (fun v ↦ inner ℝ (v - uWall) n₀ * f v)
      {v | 0 < inner ℝ (v - uWall) n₀})
    (hOut_pos : 0 < outgoingNormalMassFlux uWall n₀ f)
    (hOut_le : outgoingNormalMassFlux uWall n₀ f ≤ Real.pi ^ 3 * TWall ^ 2 / (3 * |θ₀|)) :
    ∃! zWall : ℝ, zWall ∈ Ioc 0 (-θ₀⁻¹) ∧
      boundaryNormalMassFlux uWall n₀ (quantumMaxwellBoundary zWall uWall TWall θ₀ n₀ f) = 0 :=
  existsUnique_bose_wall_fugacity (by decide : 2 ≤ 3) uWall hn₀ hT hθ hOut_int hOut_pos
    (by rwa [criticalBoseWallFlux_three_eq])

/-- Supercritical Bose wall non-existence (`2 ≤ D`, `θ₀ < 0`, `0 < TWall`, `‖n₀‖ = 1`):
whenever `criticalBoseWallFlux D TWall θ₀ < outgoingNormalMassFlux uWall n₀ f`, no admissible
Bose wall fugacity `zWall ∈ (0, -θ₀⁻¹]` can achieve zero boundary normal mass flux. -/
theorem not_exists_bose_wall_fugacity_of_gt {D : ℕ} (hD : 2 ≤ D)
    (uWall : EuclideanSpace ℝ (Fin D)) {n₀ : EuclideanSpace ℝ (Fin D)} (hn₀ : ‖n₀‖ = 1)
    {TWall θ₀ : ℝ} (hT : 0 < TWall) (hθ : θ₀ < 0)
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hOut_int : IntegrableOn (fun v ↦ inner ℝ (v - uWall) n₀ * f v)
      {v | 0 < inner ℝ (v - uWall) n₀})
    (hSuper : criticalBoseWallFlux D TWall θ₀ < outgoingNormalMassFlux uWall n₀ f) :
    ¬ ∃ zWall ∈ Ioc 0 (-θ₀⁻¹),
      boundaryNormalMassFlux uWall n₀ (quantumMaxwellBoundary zWall uWall TWall θ₀ n₀ f) = 0 := by
  rintro ⟨zWall, ⟨hz0, hzc⟩, hzero⟩
  have hy : -1 ≤ zWall * θ₀ := by
    have hmul := mul_le_mul_of_nonneg_right hzc (neg_nonneg.mpr hθ.le)
    rw [neg_mul_neg, inv_mul_cancel₀ hθ.ne] at hmul; linarith
  have heq := (boundaryNormalMassFlux_quantumMaxwellBoundary_eq_zero_iff uWall n₀ zWall TWall θ₀ f
    (integrableOn_incomingWallNormalFlux hD uWall hn₀ hz0 hT hy) hOut_int).mp hzero
  have hzc_pos : 0 < -θ₀⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hθ)
  have hmono := (strictMonoOn_bose_incomingWallNormalFlux hD uWall hn₀ hT hθ).monotoneOn
  have hle :
      incomingWallNormalFlux uWall n₀ zWall TWall θ₀ ≤ criticalBoseWallFlux D TWall θ₀ := by
    rw [← incomingWallNormalFlux_bose_critical hD uWall hn₀ hT hθ]
    exact hmono ⟨hz0, hzc⟩ ⟨hzc_pos, le_rfl⟩ hzc
  linarith

/-- Three-dimensional specialization (`D = 3`) of supercritical Bose wall fugacity failure. -/
theorem not_exists_bose_wall_fugacity_three_of_gt
    (uWall : EuclideanSpace ℝ (Fin 3)) {n₀ : EuclideanSpace ℝ (Fin 3)} (hn₀ : ‖n₀‖ = 1)
    {TWall θ₀ : ℝ} (hT : 0 < TWall) (hθ : θ₀ < 0)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hOut_int : IntegrableOn (fun v ↦ inner ℝ (v - uWall) n₀ * f v)
      {v | 0 < inner ℝ (v - uWall) n₀})
    (hSuper : Real.pi ^ 3 * TWall ^ 2 / (3 * |θ₀|) < outgoingNormalMassFlux uWall n₀ f) :
    ¬ ∃ zWall ∈ Ioc 0 (-θ₀⁻¹),
      boundaryNormalMassFlux uWall n₀ (quantumMaxwellBoundary zWall uWall TWall θ₀ n₀ f) = 0 :=
  not_exists_bose_wall_fugacity_of_gt (by decide : 2 ≤ 3) uWall hn₀ hT hθ hOut_int
    (by rwa [criticalBoseWallFlux_three_eq])

/-- Smooth non-negative supercritical Bose interior state witness in three velocity dimensions
(`D = 3`): for every wall state `(uWall, TWall > 0, θ₀ < 0, ‖n₀‖ = 1)`, a high-density classical
Maxwellian `f = MeasureTheory.globalMaxwellian ρ uWall TWall` is smooth, strictly positive, has
integrable outgoing normal flux exceeding `criticalBoseWallFlux 3 TWall θ₀`, and admits no
unadjusted Bose wall fugacity `zWall ∈ (0, -θ₀⁻¹]` with zero boundary normal mass flux. -/
theorem exists_supercritical_bose_wall_state
    (uWall : EuclideanSpace ℝ (Fin 3)) {n₀ : EuclideanSpace ℝ (Fin 3)} (hn₀ : ‖n₀‖ = 1)
    {TWall θ₀ : ℝ} (hT : 0 < TWall) (hθ : θ₀ < 0) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ ∞ f ∧ (∀ v, 0 < f v) ∧
      IntegrableOn (fun v ↦ inner ℝ (v - uWall) n₀ * f v) {v | 0 < inner ℝ (v - uWall) n₀} ∧
      criticalBoseWallFlux 3 TWall θ₀ < outgoingNormalMassFlux uWall n₀ f ∧
      ¬ ∃ zWall ∈ Ioc 0 (-θ₀⁻¹),
        boundaryNormalMassFlux uWall n₀
          (quantumMaxwellBoundary zWall uWall TWall θ₀ n₀ f) = 0 := by
  let c_flux : ℝ := Real.sqrt (TWall / (2 * Real.pi))
  have hc_pos : 0 < c_flux := Real.sqrt_pos.mpr (by positivity)
  have hcrit_pos : 0 < criticalBoseWallFlux 3 TWall θ₀ :=
    criticalBoseWallFlux_pos (by decide : 2 ≤ 3) hT hθ.ne
  let ρ : ℝ := (criticalBoseWallFlux 3 TWall θ₀ + 1) / c_flux
  have hρ : 0 < ρ := div_pos (by linarith) hc_pos
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := globalMaxwellian ρ uWall TWall
  have hf_smooth : ContDiff ℝ ∞ f := by
    have heq : f = fun v : EuclideanSpace ℝ (Fin 3) ↦
        ρ * (2 * Real.pi * TWall) ^ (-(3 : ℝ) / 2) *
          Real.exp (-((∑ i : Fin 3, (v i - uWall i) ^ 2) / (2 * TWall))) := by
      ext v
      simp [f, globalMaxwellian_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
        neg_div]
    rw [heq]
    refine contDiff_const.mul (Real.contDiff_exp.comp ?_)
    refine (ContDiff.div_const (ContDiff.sum fun i _ ↦ ?_) (2 * TWall)).neg
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const).pow 2
  have hf_pos : ∀ v, 0 < f v := fun v ↦ globalMaxwellian_pos hρ hT uWall v
  have hf_int := integrableOn_outgoingNormalMassFlux_globalMaxwellian (by decide : 2 ≤ 3)
    uWall hn₀ hρ hT
  have hf_flux : criticalBoseWallFlux 3 TWall θ₀ < outgoingNormalMassFlux uWall n₀ f := by
    dsimp [f]
    rw [outgoingNormalMassFlux_globalMaxwellian (by decide : 2 ≤ 3) uWall hn₀ hρ hT]
    change criticalBoseWallFlux 3 TWall θ₀ < ρ * c_flux
    dsimp [ρ]
    rw [div_mul_cancel₀ _ hc_pos.ne']
    linarith
  exact ⟨f, hf_smooth, hf_pos, hf_int, hf_flux,
    not_exists_bose_wall_fugacity_of_gt (by decide : 2 ≤ 3) uWall hn₀ hT hθ hf_int hf_flux⟩

end BoseWallDichotomy

/-! ### Section 5: Adjusted Critical Bose Wall Boundary Condition and Source Erratum -/

section AdjustedBoseBoundary

/-- Repaired supercritical Bose quantum Maxwell boundary distribution: incoming velocities
(`⟨v - uWall, n₀⟩ ≤ 0`) are modeled by `Cw * criticalBoseMaxwellian uWall TWall θ₀ v` (`Cw > 0`)
at the critical fugacity `z^w = -θ₀⁻¹`, while outgoing velocities (`⟨v - uWall, n₀⟩ > 0`) retain
the interior distribution `f`. -/
noncomputable def adjustedQuantumMaxwellBoundary {D : ℕ} (Cw : ℝ)
    (uWall : EuclideanSpace ℝ (Fin D)) (TWall θ₀ : ℝ) (n₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  if inner ℝ (v - uWall) n₀ ≤ 0 then Cw * criticalBoseMaxwellian uWall TWall θ₀ v else f v

/-- Unfolding identity for `adjustedQuantumMaxwellBoundary`. -/
theorem adjustedQuantumMaxwellBoundary_def {D : ℕ} (Cw : ℝ)
    (uWall : EuclideanSpace ℝ (Fin D)) (TWall θ₀ : ℝ) (n₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    adjustedQuantumMaxwellBoundary Cw uWall TWall θ₀ n₀ f =
      fun v ↦ if inner ℝ (v - uWall) n₀ ≤ 0 then
        Cw * criticalBoseMaxwellian uWall TWall θ₀ v else f v := by
  rfl

/-- Pointwise evaluation of `adjustedQuantumMaxwellBoundary`. -/
@[simp, grind =]
theorem adjustedQuantumMaxwellBoundary_apply {D : ℕ} (Cw : ℝ)
    (uWall : EuclideanSpace ℝ (Fin D)) (TWall θ₀ : ℝ) (n₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    adjustedQuantumMaxwellBoundary Cw uWall TWall θ₀ n₀ f v =
      if inner ℝ (v - uWall) n₀ ≤ 0 then
        Cw * criticalBoseMaxwellian uWall TWall θ₀ v else f v := by
  rfl

/-- At unit scaling `Cw = 1`, `adjustedQuantumMaxwellBoundary` coincides with the standard
critical-fugacity `quantumMaxwellBoundary (-θ₀⁻¹) uWall TWall θ₀ n₀ f`. -/
theorem adjustedQuantumMaxwellBoundary_one {D : ℕ} (uWall : EuclideanSpace ℝ (Fin D))
    (TWall θ₀ : ℝ) (n₀ : EuclideanSpace ℝ (Fin D)) (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    adjustedQuantumMaxwellBoundary 1 uWall TWall θ₀ n₀ f =
      quantumMaxwellBoundary (-θ₀⁻¹) uWall TWall θ₀ n₀ f := by
  ext v
  simp [adjustedQuantumMaxwellBoundary_apply, quantumMaxwellBoundary_apply]

/-- Pointwise non-negativity of `adjustedQuantumMaxwellBoundary` for `0 ≤ Cw`, `0 < TWall`,
`θ₀ < 0`, and `f ≥ 0` on outgoing velocities. -/
theorem adjustedQuantumMaxwellBoundary_nonneg {D : ℕ} {Cw TWall θ₀ : ℝ}
    (hCw : 0 ≤ Cw) (hT : 0 < TWall) (hθ : θ₀ < 0) (uWall n₀ : EuclideanSpace ℝ (Fin D))
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ∀ v, 0 < inner ℝ (v - uWall) n₀ → 0 ≤ f v)
    (v : EuclideanSpace ℝ (Fin D)) :
    0 ≤ adjustedQuantumMaxwellBoundary Cw uWall TWall θ₀ n₀ f v := by
  rw [adjustedQuantumMaxwellBoundary_apply]
  split_ifs with hv
  · exact mul_nonneg hCw (criticalBoseMaxwellian_nonneg hT hθ uWall v)
  · exact hf v (not_le.mp hv)

/-- Exact normal mass flux decomposition for `adjustedQuantumMaxwellBoundary` (`2 ≤ D`,
`‖n₀‖ = 1`, `0 < TWall`, `θ₀ < 0`): net boundary normal mass flux equals
`outgoingNormalMassFlux uWall n₀ f - Cw * criticalBoseWallFlux D TWall θ₀`. -/
theorem boundaryNormalMassFlux_adjustedQuantumMaxwellBoundary {D : ℕ} (hD : 2 ≤ D)
    (Cw : ℝ) (uWall : EuclideanSpace ℝ (Fin D)) {n₀ : EuclideanSpace ℝ (Fin D)} (hn₀ : ‖n₀‖ = 1)
    {TWall θ₀ : ℝ} (hT : 0 < TWall) (hθ : θ₀ < 0)
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hOut : IntegrableOn (fun v ↦ inner ℝ (v - uWall) n₀ * f v)
      {v | 0 < inner ℝ (v - uWall) n₀}) :
    boundaryNormalMassFlux uWall n₀ (adjustedQuantumMaxwellBoundary Cw uWall TWall θ₀ n₀ f) =
      outgoingNormalMassFlux uWall n₀ f - Cw * criticalBoseWallFlux D TWall θ₀ := by
  let s := {v : EuclideanSpace ℝ (Fin D) | inner ℝ (v - uWall) n₀ ≤ 0}
  have hs : MeasurableSet s := measurableSet_incomingHalfSpace uWall n₀
  have hsc : sᶜ = {v : EuclideanSpace ℝ (Fin D) | 0 < inner ℝ (v - uWall) n₀} := by
    ext v; simp [s]
  have hz : 0 < -θ₀⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hθ)
  have hcrit : (-θ₀⁻¹) * θ₀ = -1 := by rw [neg_mul, inv_mul_cancel₀ hθ.ne]
  have hIn₀ := integrableOn_incomingWallNormalFlux hD uWall hn₀ hz hT hcrit.ge
  let F : EuclideanSpace ℝ (Fin D) → ℝ :=
    fun v ↦ inner ℝ (v - uWall) n₀ * adjustedQuantumMaxwellBoundary Cw uWall TWall θ₀ n₀ f v
  have hFs : IntegrableOn F s := by
    have hIn_scaled : IntegrableOn
        (fun v ↦ (-Cw) * ((-inner ℝ (v - uWall) n₀) *
          quantumMaxwellian (-θ₀⁻¹) uWall TWall θ₀ v)) s :=
      hIn₀.const_mul (-Cw)
    refine hIn_scaled.congr_fun (fun v hv ↦ ?_) hs
    dsimp [F, s] at hv ⊢
    rw [adjustedQuantumMaxwellBoundary_apply, ite_eq_left_iff.mpr fun h ↦ absurd hv h,
      criticalBoseMaxwellian_apply]
    ring
  have hFsc : IntegrableOn F sᶜ := by
    rw [hsc]
    refine hOut.congr_fun (fun v hv ↦ ?_) (measurableSet_outgoingHalfSpace uWall n₀)
    dsimp [F]
    rw [adjustedQuantumMaxwellBoundary_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hv)]
  have hF : Integrable F :=
    integrableOn_univ.mp (by simpa [union_compl_self] using hFs.union hFsc)
  rw [boundaryNormalMassFlux_apply, show (fun v ↦ inner ℝ (v - uWall) n₀ *
      adjustedQuantumMaxwellBoundary Cw uWall TWall θ₀ n₀ f v) = F from rfl,
    ← integral_add_compl hs hF]
  have hIntS : (∫ v in s, F v) = -Cw * criticalBoseWallFlux D TWall θ₀ := by
    rw [← incomingWallNormalFlux_bose_critical hD uWall hn₀ hT hθ,
      incomingWallNormalFlux_apply, ← integral_const_mul]
    refine setIntegral_congr_fun hs fun v hv ↦ ?_
    dsimp [F, s] at hv ⊢
    rw [adjustedQuantumMaxwellBoundary_apply, ite_eq_left_iff.mpr fun h ↦ absurd hv h,
      criticalBoseMaxwellian_apply]
    ring
  have hIntSc : (∫ v in sᶜ, F v) = outgoingNormalMassFlux uWall n₀ f := by
    rw [hsc, outgoingNormalMassFlux_apply]
    refine setIntegral_congr_fun (measurableSet_outgoingHalfSpace uWall n₀) fun v hv ↦ ?_
    dsimp [F]
    rw [adjustedQuantumMaxwellBoundary_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hv)]
  rw [hIntS, hIntSc]; ring

/-- Unique solvability and supercritical characterization of the adjusted Bose wall scale
`Cw > 0` (`2 ≤ D`, `‖n₀‖ = 1`, `0 < TWall`, `θ₀ < 0`): for any interior state `f` with integrable
and strictly positive outgoing normal mass flux, `Cw = outgoingNormalMassFlux uWall n₀ f /
criticalBoseWallFlux D TWall θ₀` is the unique positive constant achieving zero normal mass flux,
and `1 < Cw` holds if and only if `f` is supercritical. -/
theorem existsUnique_adjusted_bose_wall_scale {D : ℕ} (hD : 2 ≤ D)
    (uWall : EuclideanSpace ℝ (Fin D)) {n₀ : EuclideanSpace ℝ (Fin D)} (hn₀ : ‖n₀‖ = 1)
    {TWall θ₀ : ℝ} (hT : 0 < TWall) (hθ : θ₀ < 0)
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hOut_int : IntegrableOn (fun v ↦ inner ℝ (v - uWall) n₀ * f v)
      {v | 0 < inner ℝ (v - uWall) n₀})
    (hOut_pos : 0 < outgoingNormalMassFlux uWall n₀ f) :
    (∃! Cw : ℝ, 0 < Cw ∧
      boundaryNormalMassFlux uWall n₀
        (adjustedQuantumMaxwellBoundary Cw uWall TWall θ₀ n₀ f) = 0) ∧
    (∀ Cw : ℝ,
      boundaryNormalMassFlux uWall n₀
        (adjustedQuantumMaxwellBoundary Cw uWall TWall θ₀ n₀ f) = 0 →
      Cw = outgoingNormalMassFlux uWall n₀ f / criticalBoseWallFlux D TWall θ₀ ∧
      (1 < Cw ↔ criticalBoseWallFlux D TWall θ₀ < outgoingNormalMassFlux uWall n₀ f)) := by
  have hcrit_pos : 0 < criticalBoseWallFlux D TWall θ₀ :=
    criticalBoseWallFlux_pos hD hT hθ.ne
  let C₀ := outgoingNormalMassFlux uWall n₀ f / criticalBoseWallFlux D TWall θ₀
  have hC₀_pos : 0 < C₀ := div_pos hOut_pos hcrit_pos
  have hsol : ∀ Cw : ℝ,
      boundaryNormalMassFlux uWall n₀
        (adjustedQuantumMaxwellBoundary Cw uWall TWall θ₀ n₀ f) = 0 ↔ Cw = C₀ := by
    intro Cw
    rw [boundaryNormalMassFlux_adjustedQuantumMaxwellBoundary hD Cw uWall hn₀ hT hθ hOut_int,
      sub_eq_zero, eq_comm, ← eq_div_iff hcrit_pos.ne']
  refine ⟨⟨C₀, ⟨hC₀_pos, (hsol C₀).mpr rfl⟩, fun Cw ⟨_, h0⟩ ↦ (hsol Cw).mp h0⟩, ?_⟩
  intro Cw h0
  have hCw_eq : Cw = C₀ := (hsol Cw).mp h0
  exact ⟨hCw_eq, by rw [hCw_eq, one_lt_div hcrit_pos]⟩

/-- Three-dimensional specialization (`D = 3`) of unique adjusted Bose wall scale solvability. -/
theorem existsUnique_adjusted_bose_wall_scale_three
    (uWall : EuclideanSpace ℝ (Fin 3)) {n₀ : EuclideanSpace ℝ (Fin 3)} (hn₀ : ‖n₀‖ = 1)
    {TWall θ₀ : ℝ} (hT : 0 < TWall) (hθ : θ₀ < 0)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hOut_int : IntegrableOn (fun v ↦ inner ℝ (v - uWall) n₀ * f v)
      {v | 0 < inner ℝ (v - uWall) n₀})
    (hOut_pos : 0 < outgoingNormalMassFlux uWall n₀ f) :
    ∃! Cw : ℝ, 0 < Cw ∧
      boundaryNormalMassFlux uWall n₀
        (adjustedQuantumMaxwellBoundary Cw uWall TWall θ₀ n₀ f) = 0 :=
  (existsUnique_adjusted_bose_wall_scale (by decide : 2 ≤ 3) uWall hn₀ hT hθ hOut_int
    hOut_pos).1

/-- Literal half-space distribution written in the unedited supercritical Bose wall display:
`Cw * criticalBoseMaxwellian uWall TWall θ₀ v` on `{v | 0 ≤ ⟨v - uWall, n₀⟩}` and `0` on
`{v | ⟨v - uWall, n₀⟩ < 0}`. -/
noncomputable def paperLiteralAdjustedBoundary {D : ℕ} (Cw : ℝ)
    (uWall : EuclideanSpace ℝ (Fin D)) (TWall θ₀ : ℝ) (n₀ : EuclideanSpace ℝ (Fin D))
    (v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  if 0 ≤ inner ℝ (v - uWall) n₀ then Cw * criticalBoseMaxwellian uWall TWall θ₀ v else 0

/-- Unfolding identity for `paperLiteralAdjustedBoundary`. -/
theorem paperLiteralAdjustedBoundary_def {D : ℕ} (Cw : ℝ)
    (uWall : EuclideanSpace ℝ (Fin D)) (TWall θ₀ : ℝ) (n₀ : EuclideanSpace ℝ (Fin D)) :
    paperLiteralAdjustedBoundary Cw uWall TWall θ₀ n₀ =
      fun v ↦ if 0 ≤ inner ℝ (v - uWall) n₀ then
        Cw * criticalBoseMaxwellian uWall TWall θ₀ v else 0 := by
  rfl

/-- Pointwise evaluation of `paperLiteralAdjustedBoundary`. -/
@[simp, grind =]
theorem paperLiteralAdjustedBoundary_apply {D : ℕ} (Cw : ℝ)
    (uWall : EuclideanSpace ℝ (Fin D)) (TWall θ₀ : ℝ) (n₀ : EuclideanSpace ℝ (Fin D))
    (v : EuclideanSpace ℝ (Fin D)) :
    paperLiteralAdjustedBoundary Cw uWall TWall θ₀ n₀ v =
      if 0 ≤ inner ℝ (v - uWall) n₀ then
        Cw * criticalBoseMaxwellian uWall TWall θ₀ v else 0 := by
  rfl

/-- First genuine-carrier counterexample (`D = 3`, `0 < TWall`, `θ₀ < 0`, `‖n₀‖ = 1`): if the
adjusted critical Bose distribution is supported on the reversed inequality `{v | 0 ≤ ⟨v - uWall,
n₀⟩}` as `paperLiteralAdjustedBoundary Cw uWall TWall θ₀ n₀`, its boundary normal mass flux
equals `Cw * (π^3 (T^w)^2 / (3 |θ₀|)) > 0` for every `Cw > 0`, so no `Cw > 0` achieves zero
normal mass flux. -/
theorem paperAdjustedBoundary_literal_halfspace_flux_pos
    (uWall : EuclideanSpace ℝ (Fin 3)) {n₀ : EuclideanSpace ℝ (Fin 3)} (hn₀ : ‖n₀‖ = 1)
    {Cw TWall θ₀ : ℝ} (hCw : 0 < Cw) (hT : 0 < TWall) (hθ : θ₀ < 0) :
    boundaryNormalMassFlux uWall n₀ (paperLiteralAdjustedBoundary Cw uWall TWall θ₀ n₀) =
      Cw * (Real.pi ^ 3 * TWall ^ 2 / (3 * |θ₀|)) ∧
    0 < boundaryNormalMassFlux uWall n₀ (paperLiteralAdjustedBoundary Cw uWall TWall θ₀ n₀) := by
  have hpoint : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        inner ℝ (v - uWall) n₀ * paperLiteralAdjustedBoundary Cw uWall TWall θ₀ n₀ v) =
      fun v ↦ Cw * Set.indicator {v | 0 < inner ℝ (v - uWall) n₀}
        (fun w ↦ inner ℝ (w - uWall) n₀ * quantumMaxwellian (-θ₀⁻¹) uWall TWall θ₀ w) v := by
    ext v
    rw [paperLiteralAdjustedBoundary_apply]
    by_cases hpos : 0 < inner ℝ (v - uWall) n₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos.le h, Set.indicator_of_mem hpos,
        criticalBoseMaxwellian_apply]; ring
    · rw [Set.indicator_of_notMem hpos, mul_zero]
      by_cases hge : 0 ≤ inner ℝ (v - uWall) n₀
      · have hz : inner ℝ (v - uWall) n₀ = 0 := by linarith
        rw [hz, zero_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge, mul_zero]
  have heq : boundaryNormalMassFlux uWall n₀
      (paperLiteralAdjustedBoundary Cw uWall TWall θ₀ n₀) =
      Cw * (Real.pi ^ 3 * TWall ^ 2 / (3 * |θ₀|)) := by
    rw [boundaryNormalMassFlux_apply, hpoint, integral_const_mul,
      integral_indicator (measurableSet_outgoingHalfSpace uWall n₀),
      ← outgoingNormalMassFlux_apply,
      (outgoingNormalMassFlux_quantumMaxwellian_eq uWall n₀ (-θ₀⁻¹) TWall θ₀).2,
      incomingWallNormalFlux_three_bose_critical uWall (by rw [norm_neg]; exact hn₀) hT hθ]
  refine ⟨heq, heq ▸ mul_pos hCw
    (div_pos (by positivity) (mul_pos zero_lt_three (abs_pos.mpr hθ.ne)))⟩

/-- Alternative literal reading of the reversed inequality `0 ≤ ⟨v - uWall, n₀⟩`: keeping the
critical Bose wall equilibrium on `⟨v - uWall, n₀⟩ < 0` while replacing the outgoing branch
`0 ≤ ⟨v - uWall, n₀⟩` by `Cw * criticalBoseMaxwellian uWall TWall θ₀ v`. -/
noncomputable def paperOutgoingAdjustedBoundary {D : ℕ} (Cw : ℝ)
    (uWall : EuclideanSpace ℝ (Fin D)) (TWall θ₀ : ℝ) (n₀ : EuclideanSpace ℝ (Fin D))
    (v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  if 0 ≤ inner ℝ (v - uWall) n₀ then
    Cw * criticalBoseMaxwellian uWall TWall θ₀ v
  else
    criticalBoseMaxwellian uWall TWall θ₀ v

/-- Unfolding identity for `paperOutgoingAdjustedBoundary`. -/
theorem paperOutgoingAdjustedBoundary_def {D : ℕ} (Cw : ℝ)
    (uWall : EuclideanSpace ℝ (Fin D)) (TWall θ₀ : ℝ) (n₀ : EuclideanSpace ℝ (Fin D)) :
    paperOutgoingAdjustedBoundary Cw uWall TWall θ₀ n₀ =
      fun v ↦ if 0 ≤ inner ℝ (v - uWall) n₀ then
        Cw * criticalBoseMaxwellian uWall TWall θ₀ v
      else
        criticalBoseMaxwellian uWall TWall θ₀ v := by
  rfl

/-- Pointwise evaluation of `paperOutgoingAdjustedBoundary`. -/
@[simp, grind =]
theorem paperOutgoingAdjustedBoundary_apply {D : ℕ} (Cw : ℝ)
    (uWall : EuclideanSpace ℝ (Fin D)) (TWall θ₀ : ℝ) (n₀ : EuclideanSpace ℝ (Fin D))
    (v : EuclideanSpace ℝ (Fin D)) :
    paperOutgoingAdjustedBoundary Cw uWall TWall θ₀ n₀ v =
      if 0 ≤ inner ℝ (v - uWall) n₀ then
        Cw * criticalBoseMaxwellian uWall TWall θ₀ v
      else
        criticalBoseMaxwellian uWall TWall θ₀ v := by
  rfl

/-- Second genuine-carrier counterexample (`D = 3`, `0 < TWall`, `θ₀ < 0`, `‖n₀‖ = 1`): placing
`Cw * criticalBoseMaxwellian uWall TWall θ₀` on the outgoing branch `0 ≤ ⟨v - uWall, n₀⟩` while
retaining `criticalBoseMaxwellian uWall TWall θ₀` on `⟨v - uWall, n₀⟩ < 0` yields net flux
`(Cw - 1) * (π^3 (T^w)^2 / (3 |θ₀|))`, so zero normal flux forces `Cw = 1`, collapsing the
distribution to `criticalBoseMaxwellian uWall TWall θ₀` and strictly under-matching every
supercritical interior outgoing flux. -/
theorem paperAdjustedBoundary_outgoing_branch_forces_unit_scale
    (uWall : EuclideanSpace ℝ (Fin 3)) {n₀ : EuclideanSpace ℝ (Fin 3)} (hn₀ : ‖n₀‖ = 1)
    {Cw TWall θ₀ : ℝ} (hT : 0 < TWall) (hθ : θ₀ < 0) :
    (boundaryNormalMassFlux uWall n₀
        (paperOutgoingAdjustedBoundary Cw uWall TWall θ₀ n₀) = 0 ↔ Cw = 1) ∧
    paperOutgoingAdjustedBoundary 1 uWall TWall θ₀ n₀ =
      criticalBoseMaxwellian uWall TWall θ₀ ∧
    outgoingNormalMassFlux uWall n₀ (paperOutgoingAdjustedBoundary 1 uWall TWall θ₀ n₀) =
      criticalBoseWallFlux 3 TWall θ₀ := by
  have hz : 0 < -θ₀⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hθ)
  have hcrit : (-θ₀⁻¹) * θ₀ = -1 := by rw [neg_mul, inv_mul_cancel₀ hθ.ne]
  have hOut_int : IntegrableOn
      (fun v ↦ inner ℝ (v - uWall) n₀ * quantumMaxwellian (-θ₀⁻¹) uWall TWall θ₀ v)
      {v | 0 < inner ℝ (v - uWall) n₀} :=
    (outgoingNormalMassFlux_quantumMaxwellian_eq uWall n₀ (-θ₀⁻¹) TWall θ₀).1.mpr
      (integrableOn_incomingWallNormalFlux (by decide : 2 ≤ 3) uWall
        (by rw [norm_neg]; exact hn₀) hz hT hcrit.ge)
  have hIn_int : IntegrableOn
      (fun v ↦ (-inner ℝ (v - uWall) n₀) * quantumMaxwellian (-θ₀⁻¹) uWall TWall θ₀ v)
      {v | inner ℝ (v - uWall) n₀ ≤ 0} :=
    integrableOn_incomingWallNormalFlux (by decide : 2 ≤ 3) uWall hn₀ hz hT hcrit.ge
  have hpoint : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        inner ℝ (v - uWall) n₀ * paperOutgoingAdjustedBoundary Cw uWall TWall θ₀ n₀ v) =
      fun v ↦ Cw * Set.indicator {v | 0 < inner ℝ (v - uWall) n₀}
          (fun w ↦ inner ℝ (w - uWall) n₀ * quantumMaxwellian (-θ₀⁻¹) uWall TWall θ₀ w) v -
        Set.indicator {v | inner ℝ (v - uWall) n₀ ≤ 0}
          (fun w ↦ (-inner ℝ (w - uWall) n₀) * quantumMaxwellian (-θ₀⁻¹) uWall TWall θ₀ w) v := by
    ext v
    rw [paperOutgoingAdjustedBoundary_apply]
    by_cases hpos : 0 < inner ℝ (v - uWall) n₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos.le h, Set.indicator_of_mem hpos,
        Set.indicator_of_notMem (not_le.mpr hpos), criticalBoseMaxwellian_apply]; ring
    · rw [Set.indicator_of_notMem hpos, mul_zero, zero_sub]
      have hle : inner ℝ (v - uWall) n₀ ≤ 0 := not_lt.mp hpos
      rw [Set.indicator_of_mem hle]
      by_cases hge : 0 ≤ inner ℝ (v - uWall) n₀
      · have hz0 : inner ℝ (v - uWall) n₀ = 0 := by linarith
        rw [hz0]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge, criticalBoseMaxwellian_apply]; ring
  have h1_int := ((integrable_indicator_iff (measurableSet_outgoingHalfSpace uWall n₀)).mpr
    hOut_int).const_mul Cw
  have h2_int :=
    (integrable_indicator_iff (measurableSet_incomingHalfSpace uWall n₀)).mpr hIn_int
  have hflux : boundaryNormalMassFlux uWall n₀
      (paperOutgoingAdjustedBoundary Cw uWall TWall θ₀ n₀) =
      (Cw - 1) * criticalBoseWallFlux 3 TWall θ₀ := by
    rw [boundaryNormalMassFlux_apply, hpoint, integral_sub h1_int h2_int, integral_const_mul,
      integral_indicator (measurableSet_outgoingHalfSpace uWall n₀),
      integral_indicator (measurableSet_incomingHalfSpace uWall n₀),
      ← outgoingNormalMassFlux_apply, ← incomingWallNormalFlux_apply,
      (outgoingNormalMassFlux_quantumMaxwellian_eq uWall n₀ (-θ₀⁻¹) TWall θ₀).2,
      incomingWallNormalFlux_bose_critical (by decide : 2 ≤ 3) uWall
        (by rw [norm_neg]; exact hn₀) hT hθ,
      incomingWallNormalFlux_bose_critical (by decide : 2 ≤ 3) uWall hn₀ hT hθ]
    ring
  have hcrit_pos : 0 < criticalBoseWallFlux 3 TWall θ₀ :=
    criticalBoseWallFlux_pos (by decide : 2 ≤ 3) hT hθ.ne
  have hone : paperOutgoingAdjustedBoundary 1 uWall TWall θ₀ n₀ =
      criticalBoseMaxwellian uWall TWall θ₀ := by
    ext v; simp [paperOutgoingAdjustedBoundary_apply]
  refine ⟨?_, hone, ?_⟩
  · rw [hflux, mul_eq_zero, or_iff_left hcrit_pos.ne', sub_eq_zero]
  · rw [hone, criticalBoseMaxwellian_def,
      (outgoingNormalMassFlux_quantumMaxwellian_eq uWall n₀ (-θ₀⁻¹) TWall θ₀).2,
      incomingWallNormalFlux_bose_critical (by decide : 2 ≤ 3) uWall
        (by rw [norm_neg]; exact hn₀) hT hθ]

end AdjustedBoseBoundary

end Papers.arxiv_2312_16585
