module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni F. Gronchi, Giulio Baù, Clara
   Grassi, "Revisiting the computation of the critical points of the Keplerian distance",
   arXiv:2305.13900 (v2), https://arxiv.org/abs/2305.13900v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13900.ReliabilityTests

import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Analytic MOID and Nodal-Distance Bounds

Formalizes the sharp Section 6.1 reliability-test upper bounds of Gronchi, Baù, and Grassi
(`arXiv:2305.13900v2`, `kepdist_new.tex:1471-1611`) under standard Lean axioms:

1. **Gronchi–Valsecchi optimal circular-orbit MOID bound**:
   * `keplerDmin_circular_le_max_iInf` and `keplerDmin_circular_le_gvOptimalBound`: for every
     elliptic orbit `o₁` with `o₁.argPeri ∈ [0, π / 2]` and circular reference orbit of radius
     `r₂ > 0`, `keplerDmin o₁ ⟨r₂, 0, 0, 0, 0⟩ ≤ gvOptimalBound o₁.periapsis r₂ o₁.argPeri`.
   * `keplerDmin_coplanar_circular_eq` and `iInf_sqrt_gvParabolicDistSq_eq_gvDelta`: exact
     attainment of the two branches `r₂ - q` (on coplanar circular orbits) and `gvDelta q r₂ om`
     (as the global infimum of the perpendicular parabolic-circular distance).
2. **Gronchi–Niederman optimal nodal-distance bound**:
   * `gnEStar_radicand_eq_sum_sq` and `gnEStar_radicand_nonneg`: sum-of-squares decomposition
     and universal nonnegativity of the radicand in `gnEStar`.
   * `deltaNod_le_gnMaxDeltaNodBound`: for every elliptic orbit `o₂`, `0 < q`,
     `om ∈ (0, π / 2]`, `e₁ ∈ [0, 1]`, and `ωMut₂ : ℝ`,
     `deltaNod q e₁ om o₂.periapsis o₂.e ωMut₂ ≤ gnMaxDeltaNodBound o₂ q om`.
   * `exists_mem_gnSetCPrime_deltaNod_eq_gnMaxDeltaNodBound` and
     `sSup_deltaNod_gnSetCPrime_eq_gnMaxDeltaNodBound`: exact attainment of `gnMaxDeltaNodBound`
     on the compact parameter rectangle `gnSetCPrime = [0, 1] × [0, π]`.
   * `keplerDmin_le_gnMaxDeltaNodBound` and `keplerDmin_le_gnMaxDeltaNodBound_of_mutualNodes`:
     combined 3D MOID reliability bounds
     `keplerDmin o₁ o₂ ≤ gnMaxDeltaNodBound o₂ o₁.periapsis ωMut₁`.

## Main declarations

* `Papers.arxiv_2305_13900.keplerDmin_circular_le_gvOptimalBound`
* `Papers.arxiv_2305_13900.keplerDmin_coplanar_circular_eq`
* `Papers.arxiv_2305_13900.iInf_sqrt_gvParabolicDistSq_eq_gvDelta`
* `Papers.arxiv_2305_13900.gnEStar_radicand_eq_sum_sq`
* `Papers.arxiv_2305_13900.deltaNod_le_gnMaxDeltaNodBound`
* `Papers.arxiv_2305_13900.sSup_deltaNod_gnSetCPrime_eq_gnMaxDeltaNodBound`
* `Papers.arxiv_2305_13900.keplerDmin_le_gnMaxDeltaNodBound`

## Source correspondence

* `kepdist_new.tex`, Section 6.1 (`kepdist_new.tex:1471-1611`),
  Equations `\eqref{bounds_q_om}`, `\eqref{deltaomega}`, `\eqref{deltanod}`, and
  `\eqref{maxdeltanodbound}`.

## Formalization Notes

* Equation `\eqref{bounds_q_om}` uses `gvOptimalBound` defined via `gvRootXi`, the unique real
  root of the corrected cubic `gvCubicCorrected` retaining the factor `r₂` before `cos ω`
  (see `ReliabilityTests.lean` for `hasDerivAt_gvParabolicDistSq` and `gvRootXi_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_13900

open Real Set

/-! ### Part 1: Gronchi–Valsecchi Optimal Circular-Orbit MOID Bound -/

private lemma exists_cos_sin_of_unit {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ f : ℝ, Real.cos f = c ∧ Real.sin f = s := by
  let w : ℂ := ⟨c, s⟩
  have hnorm : ‖w‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    have hmul : c * c + s * s = 1 := by linear_combination hcs
    rw [hmul, Real.sqrt_one]
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hnorm
  exact ⟨w.arg, by rw [Complex.cos_arg hw0, hnorm, div_one],
    by rw [Complex.sin_arg, hnorm, div_one]⟩

private lemma eccPos_circular_node_eq (o₁ : KeplerOrbit) (r₂ : ℝ) :
    eccPos ⟨r₂, 0, 0, 0, 0⟩ o₁.node =
      (r₂ * Real.cos o₁.argPeri) • mathcalP o₁ +
        (-r₂ * Real.sin o₁.argPeri) • mathcalQ o₁ := by
  have hc := Real.cos_sq_add_sin_sq o₁.argPeri
  ext j
  simp only [eccPos_def, eccX_def, eccY_def, mathcalP_def, mathcalQ_def, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  fin_cases j
  · simp only [Fin.zero_eta, perifocalP_zero, perifocalQ_zero, Real.cos_zero, Real.sin_zero]
    norm_num
    linear_combination -r₂ * Real.cos o₁.node * hc
  · simp only [Fin.mk_one, perifocalP_one, perifocalQ_one, Real.cos_zero, Real.sin_zero]
    norm_num
    linear_combination -r₂ * Real.sin o₁.node * hc
  · simp only [Fin.reduceFinMk, perifocalP_two, perifocalQ_two, Real.sin_zero]
    ring

private lemma norm_sq_linComb_perifocal (o : KeplerOrbit) (a b : ℝ) :
    ‖a • mathcalP o + b • mathcalQ o‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, mathcalP_def, mathcalQ_def]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_perifocalP_self, inner_perifocalQ_self, inner_perifocalP_perifocalQ,
    inner_perifocalQ_perifocalP, RCLike.conj_to_real]
  ring

private lemma keplerDmin_circular_le_sqrt_perifocal {o₁ : KeplerOrbit} (ho₁ : o₁.IsElliptic)
    (r₂ f : ℝ) :
    keplerDmin o₁ ⟨r₂, 0, 0, 0, 0⟩ ≤
      Real.sqrt ((trueX o₁.toConic f - r₂ * Real.cos o₁.argPeri) ^ 2 +
        (trueY o₁.toConic f + r₂ * Real.sin o₁.argPeri) ^ 2) := by
  obtain ⟨u₁, hu₁⟩ := exists_eccPos_eq_truePos ho₁ f
  have hle := keplerDmin_le_eccDist o₁ ⟨r₂, 0, 0, 0, 0⟩ u₁ o₁.node
  rw [eccDist_def, hu₁, eccPos_circular_node_eq o₁ r₂] at hle
  have hvec : truePos o₁.toConic f -
      ((r₂ * Real.cos o₁.argPeri) • mathcalP o₁ + (-r₂ * Real.sin o₁.argPeri) • mathcalQ o₁) =
      (trueX o₁.toConic f - r₂ * Real.cos o₁.argPeri) • mathcalP o₁ +
        (trueY o₁.toConic f + r₂ * Real.sin o₁.argPeri) • mathcalQ o₁ := by
    rw [truePos_def, KeplerOrbit.toConic_incl, KeplerOrbit.toConic_node,
      KeplerOrbit.toConic_argPeri, ← mathcalP_def, ← mathcalQ_def]
    ext j; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
  have hnorm : ‖(trueX o₁.toConic f - r₂ * Real.cos o₁.argPeri) • mathcalP o₁ +
      (trueY o₁.toConic f + r₂ * Real.sin o₁.argPeri) • mathcalQ o₁‖ =
      Real.sqrt ((trueX o₁.toConic f - r₂ * Real.cos o₁.argPeri) ^ 2 +
        (trueY o₁.toConic f + r₂ * Real.sin o₁.argPeri) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_linComb_perifocal]
  rwa [hvec, hnorm] at hle

private lemma keplerDmin_circular_le_of_trueRadius_le {o₁ : KeplerOrbit} (ho₁ : o₁.IsElliptic)
    (r₂ : ℝ) (hrad : trueRadius o₁.toConic (-o₁.argPeri) ≤ r₂) :
    keplerDmin o₁ ⟨r₂, 0, 0, 0, 0⟩ ≤ r₂ - o₁.periapsis := by
  rcases (KeplerOrbit.isElliptic_iff o₁).mp ho₁ with ⟨ha, he0, he1⟩
  have hq : 0 < o₁.periapsis := by rw [KeplerOrbit.periapsis_def]; nlinarith
  have hden : 0 < 1 + o₁.e * Real.cos (-o₁.argPeri) := by
    simpa [KeplerOrbit.toConic_e] using
      one_add_e_mul_cos_pos (o := o₁.toConic) (by simpa using he0) (by simpa using he1)
        (-o₁.argPeri)
  have hden_le : 1 + o₁.e * Real.cos (-o₁.argPeri) ≤ 1 + o₁.e := by
    nlinarith [Real.cos_le_one (-o₁.argPeri)]
  have hq_le : o₁.periapsis ≤ trueRadius o₁.toConic (-o₁.argPeri) := by
    rw [trueRadius_def, KeplerOrbit.toConic_param, KeplerOrbit.toConic_e, KeplerOrbit.param_def,
      KeplerOrbit.periapsis_def, le_div_iff₀ hden]
    calc
      o₁.a * (1 - o₁.e) * (1 + o₁.e * Real.cos (-o₁.argPeri))
        ≤ o₁.a * (1 - o₁.e) * (1 + o₁.e) :=
          mul_le_mul_of_nonneg_left hden_le (mul_nonneg ha.le (sub_pos.mpr he1).le)
      _ = o₁.a * (1 - o₁.e ^ 2) := by ring
  have hstep := keplerDmin_circular_le_sqrt_perifocal ho₁ r₂ (-o₁.argPeri)
  have hsq : (trueX o₁.toConic (-o₁.argPeri) - r₂ * Real.cos o₁.argPeri) ^ 2 +
      (trueY o₁.toConic (-o₁.argPeri) + r₂ * Real.sin o₁.argPeri) ^ 2 =
      (r₂ - trueRadius o₁.toConic (-o₁.argPeri)) ^ 2 := by
    rw [trueX_def, trueY_def, Real.cos_neg, Real.sin_neg]
    set r := trueRadius o₁.toConic (-o₁.argPeri)
    linear_combination (r₂ - r) ^ 2 * Real.cos_sq_add_sin_sq o₁.argPeri
  rw [hsq, Real.sqrt_sq (sub_nonneg.mpr hrad)] at hstep
  exact hstep.trans (sub_le_sub_left hq_le r₂)

private lemma keplerDmin_circular_le_of_lt_trueRadius_at {o₁ : KeplerOrbit} (ho₁ : o₁.IsElliptic)
    {r₂ : ℝ} (hr₂ : 0 < r₂) (hrad : r₂ < trueRadius o₁.toConic (-o₁.argPeri)) (ξ : ℝ) :
    keplerDmin o₁ ⟨r₂, 0, 0, 0, 0⟩ ≤
      Real.sqrt (gvParabolicDistSq o₁.periapsis r₂ o₁.argPeri ξ) := by
  rcases (KeplerOrbit.isElliptic_iff o₁).mp ho₁ with ⟨ha, he0, he1⟩
  have hq : 0 < o₁.periapsis := by rw [KeplerOrbit.periapsis_def]; nlinarith
  have hparam : o₁.toConic.param = o₁.periapsis * (1 + o₁.e) := by
    rw [KeplerOrbit.toConic_param, KeplerOrbit.param_def, KeplerOrbit.periapsis_def]; ring
  set q := o₁.periapsis
  set e := o₁.e
  set om := o₁.argPeri
  set x₀ : ℝ := r₂ * Real.cos om
  set y₀ : ℝ := -r₂ * Real.sin om
  set x₁ : ℝ := (4 * q ^ 2 - ξ ^ 2) / (4 * q)
  set y₁ : ℝ := -ξ
  let xt : ℝ → ℝ := fun t ↦ x₀ + t * (x₁ - x₀)
  let yt : ℝ → ℝ := fun t ↦ y₀ + t * (y₁ - y₀)
  let Φ : ℝ → ℝ := fun t ↦ Real.sqrt (xt t ^ 2 + yt t ^ 2) - q * (1 + e) + e * xt t
  have hcont : ContinuousOn Φ (Icc 0 1) := by fun_prop
  have hΦ0 : Φ 0 ≤ 0 := by
    have hden : 0 < 1 + e * Real.cos om := by
      simpa [Real.cos_neg] using
        one_add_e_mul_cos_pos (o := o₁.toConic) (by simpa using he0) (by simpa using he1) (-om)
    rw [trueRadius_def, hparam, KeplerOrbit.toConic_e, Real.cos_neg, lt_div_iff₀ hden] at hrad
    have hr0 : xt 0 ^ 2 + yt 0 ^ 2 = r₂ ^ 2 := by
      dsimp [xt, yt, x₀, y₀]; linear_combination r₂ ^ 2 * Real.cos_sq_add_sin_sq om
    dsimp [Φ]; rw [hr0, Real.sqrt_sq hr₂.le]
    dsimp [xt, x₀]; linarith
  have hΦ1 : 0 ≤ Φ 1 := by
    have hx1 : xt 1 = x₁ := by dsimp [xt]; ring
    have hy1 : yt 1 = y₁ := by dsimp [yt]; ring
    have hr1 : x₁ ^ 2 + y₁ ^ 2 = ((4 * q ^ 2 + ξ ^ 2) / (4 * q)) ^ 2 := by
      dsimp [x₁, y₁]; field_simp [hq.ne']; ring
    have hnn : 0 ≤ (4 * q ^ 2 + ξ ^ 2) / (4 * q) := by positivity
    have hval : (4 * q ^ 2 + ξ ^ 2) / (4 * q) - q * (1 + e) + e * x₁ =
        (1 - e) * ξ ^ 2 / (4 * q) := by
      dsimp [x₁]; field_simp [hq.ne']; ring
    dsimp [Φ]; rw [hx1, hy1, hr1, Real.sqrt_sq hnn, hval]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr he1.le) (sq_nonneg ξ)) (by positivity)
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc zero_le_one hcont ⟨hΦ0, hΦ1⟩
  set X := xt t
  set Y := yt t
  set R := Real.sqrt (X ^ 2 + Y ^ 2)
  have hR_sq : R ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt (by positivity)
  have hX_le_R : X ≤ R :=
    (le_abs_self X).trans
      (by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg Y]))
  have hReX : R + e * X = q * (1 + e) := by dsimp [Φ, X, Y, R] at ht0; linarith
  have hR_pos : 0 < R := by nlinarith [mul_le_mul_of_nonneg_left hX_le_R he0]
  have hunit : (X / R) ^ 2 + (Y / R) ^ 2 = 1 := by
    field_simp [hR_pos.ne']; linarith [hR_sq]
  obtain ⟨f, hcf, hsf⟩ := exists_cos_sin_of_unit hunit
  have hrad_f : trueRadius o₁.toConic f = R := by
    rw [trueRadius_def, hparam, KeplerOrbit.toConic_e, hcf]
    have h1 : 1 + e * (X / R) = q * (1 + e) / R := by
      field_simp [hR_pos.ne']; linarith [hReX]
    rw [h1]; field_simp [hR_pos.ne', hq.ne', show (1 + e) ≠ 0 by linarith]
  have htx : trueX o₁.toConic f = X := by
    rw [trueX_def, hrad_f, hcf, mul_div_cancel₀ _ hR_pos.ne']
  have hty : trueY o₁.toConic f = Y := by
    rw [trueY_def, hrad_f, hsf, mul_div_cancel₀ _ hR_pos.ne']
  have hdistSq : (X - r₂ * Real.cos om) ^ 2 + (Y + r₂ * Real.sin om) ^ 2 =
      t ^ 2 * gvParabolicDistSq q r₂ om ξ := by
    rw [gvParabolicDistSq_def]
    dsimp [X, Y, xt, yt, x₀, y₀, x₁, y₁]; ring
  have hstep := keplerDmin_circular_le_sqrt_perifocal ho₁ r₂ f
  rw [htx, hty, hdistSq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.1] at hstep
  have hsq_nn : 0 ≤ Real.sqrt (gvParabolicDistSq q r₂ om ξ) := Real.sqrt_nonneg _
  exact hstep.trans ((mul_le_mul_of_nonneg_right ht.2 hsq_nn).trans (one_mul _).le)

/-- General circular-orbit MOID upper bound without restricting `o₁.argPeri`: for every
elliptic orbit `o₁` and any circular reference-plane orbit of radius `r₂ > 0`, `keplerDmin` is
bounded by `max (r₂ - o₁.periapsis) (⨅ ξ : ℝ, √(gvParabolicDistSq o₁.periapsis r₂ o₁.argPeri ξ))`.
-/
theorem keplerDmin_circular_le_max_iInf {o₁ : KeplerOrbit} (ho₁ : o₁.IsElliptic)
    {r₂ : ℝ} (hr₂ : 0 < r₂) :
    keplerDmin o₁ ⟨r₂, 0, 0, 0, 0⟩ ≤
      max (r₂ - o₁.periapsis)
        (⨅ ξ : ℝ, Real.sqrt (gvParabolicDistSq o₁.periapsis r₂ o₁.argPeri ξ)) := by
  rcases le_or_gt (trueRadius o₁.toConic (-o₁.argPeri)) r₂ with hle | hlt
  · exact (keplerDmin_circular_le_of_trueRadius_le ho₁ r₂ hle).trans (le_max_left _ _)
  · exact (le_ciInf fun ξ ↦
      keplerDmin_circular_le_of_lt_trueRadius_at ho₁ hr₂ hlt ξ).trans (le_max_right _ _)

/-- Global infimum characterization of `gvDelta`: for `0 < q`, `0 ≤ r₂`, and `om ∈ [0, π / 2]`,
`⨅ x : ℝ, √(gvParabolicDistSq q r₂ om x) = gvDelta q r₂ om`. -/
theorem iInf_sqrt_gvParabolicDistSq_eq_gvDelta {q r₂ om : ℝ} (hq : 0 < q) (hr₂ : 0 ≤ r₂)
    (hom : om ∈ Icc 0 (Real.pi / 2)) :
    (⨅ x : ℝ, Real.sqrt (gvParabolicDistSq q r₂ om x)) = gvDelta q r₂ om := by
  have hbdd : BddBelow (range fun x : ℝ ↦ Real.sqrt (gvParabolicDistSq q r₂ om x)) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact Real.sqrt_nonneg _⟩
  rw [gvDelta_def]
  exact le_antisymm (ciInf_le hbdd (gvRootXi q r₂ om))
    (le_ciInf fun x ↦ Real.sqrt_le_sqrt (gvParabolicDistSq_gvRootXi_le hq hr₂ hom x))

/-- Gronchi–Valsecchi optimal circular-orbit MOID upper bound: for any elliptic orbit `o₁` with
`o₁.argPeri ∈ [0, π / 2]` and any circular reference-plane orbit of radius `r₂ > 0`,
`keplerDmin o₁ ⟨r₂, 0, 0, 0, 0⟩ ≤ gvOptimalBound o₁.periapsis r₂ o₁.argPeri`. -/
theorem keplerDmin_circular_le_gvOptimalBound {o₁ : KeplerOrbit} (ho₁ : o₁.IsElliptic)
    (hom : o₁.argPeri ∈ Icc 0 (Real.pi / 2)) {r₂ : ℝ} (hr₂ : 0 < r₂) :
    keplerDmin o₁ ⟨r₂, 0, 0, 0, 0⟩ ≤ gvOptimalBound o₁.periapsis r₂ o₁.argPeri := by
  rcases (KeplerOrbit.isElliptic_iff o₁).mp ho₁ with ⟨ha, _, he1⟩
  have hq : 0 < o₁.periapsis := by rw [KeplerOrbit.periapsis_def]; nlinarith
  rw [gvOptimalBound_def, ← iInf_sqrt_gvParabolicDistSq_eq_gvDelta hq hr₂.le hom]
  exact keplerDmin_circular_le_max_iInf ho₁ hr₂

private lemma norm_torusEccPos_circular {r : ℝ} (hr : 0 ≤ r) (om : ℝ)
    (u : AddCircle (2 * Real.pi)) :
    ‖torusEccPos ⟨r, 0, 0, 0, om⟩ u‖ = r := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [torusEccPos_coe, eccPos_def]
  have hsq : ‖eccX ⟨r, 0, 0, 0, om⟩ t • mathcalP ⟨r, 0, 0, 0, om⟩ +
      eccY ⟨r, 0, 0, 0, om⟩ t • mathcalQ ⟨r, 0, 0, 0, om⟩‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_linComb_perifocal, eccX_def, eccY_def]
    dsimp only; norm_num
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq t
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hr]

/-- Exact MOID between coplanar circular orbits `⟨q, 0, 0, 0, om⟩` and `⟨r₂, 0, 0, 0, 0⟩`:
`keplerDmin` equals `|r₂ - q|`, witnessing attainment of the `r₂ - q` branch of
`gvOptimalBound` when `q ≤ r₂`. -/
theorem keplerDmin_coplanar_circular_eq {q r₂ : ℝ} (hq : 0 < q) (hr₂ : 0 < r₂) (om : ℝ) :
    keplerDmin ⟨q, 0, 0, 0, om⟩ ⟨r₂, 0, 0, 0, 0⟩ = |r₂ - q| := by
  set o₁ : KeplerOrbit := ⟨q, 0, 0, 0, om⟩
  set o₂ : KeplerOrbit := ⟨r₂, 0, 0, 0, 0⟩
  refine le_antisymm ?_ ?_
  · have hle := keplerDmin_le_eccDist o₁ o₂ 0 om
    have hdiff : eccPos o₁ 0 - eccPos o₂ om = (q - r₂) • mathcalP o₁ := by
      ext j
      simp only [o₁, o₂, eccPos_def, eccX_def, eccY_def, mathcalP_def, mathcalQ_def,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases j
      · simp [perifocalP_zero, perifocalQ_zero]; ring
      · simp [perifocalP_one, perifocalQ_one]; ring
      · simp [perifocalP_two, perifocalQ_two]
    rw [eccDist_def, hdiff, norm_smul, Real.norm_eq_abs, mathcalP_def, norm_perifocalP, mul_one,
      abs_sub_comm] at hle
    exact hle
  · rw [keplerDmin_def]
    refine le_ciInf fun x ↦ ?_
    rw [torusEccDist_def, abs_sub_comm]
    have h1 := norm_torusEccPos_circular hq.le om (x 0)
    have h2 := norm_torusEccPos_circular hr₂.le 0 (x 1)
    simpa only [o₁, o₂, h1, h2] using
      abs_norm_sub_norm_le (torusEccPos o₁ (x 0)) (torusEccPos o₂ (x 1))

/-- Coplanar circular attainment of `r₂ - q` when `q ≤ r₂`. -/
theorem keplerDmin_coplanar_circular_eq_sub {q r₂ : ℝ} (hq : 0 < q) (hqr : q ≤ r₂) (om : ℝ) :
    keplerDmin ⟨q, 0, 0, 0, om⟩ ⟨r₂, 0, 0, 0, 0⟩ = r₂ - q := by
  rw [keplerDmin_coplanar_circular_eq hq (lt_of_lt_of_le hq hqr) om,
    abs_of_nonneg (sub_nonneg.mpr hqr)]

/-! ### Part 2: Gronchi–Niederman Optimal Nodal-Distance Bound -/

/-- Exact sum-of-squares decomposition of the radicand inside `gnEStar`. -/
theorem gnEStar_radicand_eq_sum_sq (o₂ : KeplerOrbit) (q om : ℝ) :
    q ^ 2 * (1 - o₂.e ^ 2) ^ 2 +
        4 * o₂.param * Real.cos om ^ 2 * (o₂.param - q * (1 - o₂.e ^ 2)) =
      (q * (1 - o₂.e ^ 2) - 2 * o₂.param * Real.cos om ^ 2) ^ 2 +
        4 * o₂.param ^ 2 * Real.cos om ^ 2 * Real.sin om ^ 2 := by
  linear_combination -4 * o₂.param ^ 2 * Real.cos om ^ 2 * Real.cos_sq_add_sin_sq om

/-- Universal nonnegativity of the radicand inside `gnEStar`. -/
theorem gnEStar_radicand_nonneg (o₂ : KeplerOrbit) (q om : ℝ) :
    0 ≤ q ^ 2 * (1 - o₂.e ^ 2) ^ 2 +
      4 * o₂.param * Real.cos om ^ 2 * (o₂.param - q * (1 - o₂.e ^ 2)) := by
  rw [gnEStar_radicand_eq_sum_sq]; positivity

private lemma cos_nonneg_and_lt_one_of_mem_Ioc {om : ℝ} (hom : om ∈ Ioc 0 (Real.pi / 2)) :
    0 ≤ Real.cos om ∧ Real.cos om < 1 ∧ 0 < Real.sin om := by
  refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [hom.1, Real.pi_pos], hom.2⟩, ?_,
    Real.sin_pos_of_pos_of_lt_pi hom.1 (by linarith [hom.2, Real.pi_pos])⟩
  simpa only [Real.cos_zero] using
    Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hom.2, Real.pi_pos]) hom.1

private lemma elliptic_orbit_identities {o₂ : KeplerOrbit} (ho₂ : o₂.IsElliptic) :
    0 < o₂.param ∧ 0 < o₂.periapsis ∧ 0 < o₂.apoapsis ∧
      o₂.periapsis * (1 + o₂.e) = o₂.param ∧
      o₂.apoapsis * (1 - o₂.e) = o₂.param ∧
      (1 - o₂.e ^ 2) * (o₂.apoapsis + o₂.periapsis) = 2 * o₂.param := by
  rcases (KeplerOrbit.isElliptic_iff o₂).mp ho₂ with ⟨ha, he0, he1⟩
  rw [KeplerOrbit.param_def, KeplerOrbit.periapsis_def, KeplerOrbit.apoapsis_def]
  have h1 : 0 < 1 - o₂.e := sub_pos.mpr he1
  have h2 : 0 < 1 + o₂.e := by linarith
  have h3 : 0 < 1 - o₂.e ^ 2 := by nlinarith
  exact ⟨mul_pos ha h3, mul_pos ha h1, mul_pos ha h2, by ring, by ring, by ring⟩

private lemma gnXiStarPrime_root_and_bounds {o₂ : KeplerOrbit} (ho₂ : o₂.IsElliptic)
    {q om : ℝ} (hq : 0 < q) (hom : om ∈ Ioc 0 (Real.pi / 2)) :
    0 ≤ gnXiStarPrime o₂ q om ∧
      0 ≤ gnXiHatStarPrime o₂ q om ∧
      gnXiHatStarPrime o₂ q om ≤ o₂.e ∧
      4 * q * Real.cos om * (1 - gnXiStarPrime o₂ q om ^ 2) -
        2 * o₂.param * Real.sin om ^ 2 * gnXiStarPrime o₂ q om = 0 := by
  obtain ⟨hc0, _, hs0⟩ := cos_nonneg_and_lt_one_of_mem_Ioc hom
  obtain ⟨hp₂, _, _, _, _, _⟩ := elliptic_orbit_identities ho₂
  rcases (KeplerOrbit.isElliptic_iff o₂).mp ho₂ with ⟨_, he0, _⟩
  set c₁ := Real.cos om
  set s₁ := Real.sin om
  set R := Real.sqrt (o₂.param ^ 2 * s₁ ^ 4 + 16 * q ^ 2 * c₁ ^ 2)
  set D := o₂.param * s₁ ^ 2 + R
  have hD_pos : 0 < D := add_pos_of_pos_of_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hR_sq : R ^ 2 = o₂.param ^ 2 * s₁ ^ 4 + 16 * q ^ 2 * c₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hxi_eq : gnXiStarPrime o₂ q om = 4 * q * c₁ / D := gnXiStarPrime_def o₂ q om
  have hxi_nn : 0 ≤ gnXiStarPrime o₂ q om := by rw [hxi_eq]; positivity
  have hhat_nn : 0 ≤ gnXiHatStarPrime o₂ q om := by
    rw [gnXiHatStarPrime_def]; exact le_min hxi_nn he0
  have hhat_le : gnXiHatStarPrime o₂ q om ≤ o₂.e := by
    rw [gnXiHatStarPrime_def]; exact min_le_right _ _
  refine ⟨hxi_nn, hhat_nn, hhat_le, ?_⟩
  rw [hxi_eq]
  field_simp [hD_pos.ne']
  dsimp [D]
  linear_combination 4 * q * c₁ * hR_sq

private lemma uppExtOm_eq_and_le {o₂ : KeplerOrbit} (ho₂ : o₂.IsElliptic)
    {q om : ℝ} (hq : 0 < q) (hom : om ∈ Ioc 0 (Real.pi / 2)) :
    uppExtOm o₂ q om =
      2 * q / (1 + Real.cos om) - o₂.param / (1 + gnXiHatStarPrime o₂ q om) ∧
    uppExtOm o₂ q om ≤
      2 * q / (1 - Real.cos om) - o₂.param / (1 - gnXiHatStarPrime o₂ q om) := by
  obtain ⟨hc0, hc1, hs0⟩ := cos_nonneg_and_lt_one_of_mem_Ioc hom
  obtain ⟨hp₂, _, _, hqp₂, _, _⟩ := elliptic_orbit_identities ho₂
  rcases (KeplerOrbit.isElliptic_iff o₂).mp ho₂ with ⟨_, he0, he1⟩
  obtain ⟨hxi_nn, hhat_nn, hhat_le, hroot⟩ := gnXiStarPrime_root_and_bounds ho₂ hq hom
  set c₁ := Real.cos om
  set s₁ := Real.sin om
  set ξs := gnXiStarPrime o₂ q om
  set ξh := gnXiHatStarPrime o₂ q om
  have hc_pos₁ : 0 < 1 - c₁ := sub_pos.mpr hc1
  have hc_pos₂ : 0 < 1 + c₁ := by linarith
  have hhat_lt1 : ξh < 1 := lt_of_le_of_lt hhat_le he1
  have h1m : 0 < 1 - ξh := sub_pos.mpr hhat_lt1
  have h1p : 0 < 1 + ξh := by linarith
  have hxi_le_hat : ξh ≤ ξs := by
    dsimp only [ξh, ξs]; rw [gnXiHatStarPrime_def]; exact min_le_left _ _
  have hP_hat : 0 ≤ 4 * q * c₁ * (1 - ξh ^ 2) - 2 * o₂.param * s₁ ^ 2 * ξh := by
    have hdiff : (4 * q * c₁ * (1 - ξh ^ 2) - 2 * o₂.param * s₁ ^ 2 * ξh) -
        (4 * q * c₁ * (1 - ξs ^ 2) - 2 * o₂.param * s₁ ^ 2 * ξs) =
        (ξs - ξh) * (4 * q * c₁ * (ξs + ξh) + 2 * o₂.param * s₁ ^ 2) := by ring
    have hmul : 0 ≤ (ξs - ξh) * (4 * q * c₁ * (ξs + ξh) + 2 * o₂.param * s₁ ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hxi_le_hat) (by positivity)
    linarith [hroot]
  have hdiff_eq : s₁ ^ 2 * (1 - ξh ^ 2) *
      ((2 * q / (1 - c₁) - o₂.param / (1 - ξh)) -
        (2 * q / (1 + c₁) - o₂.param / (1 + ξh))) =
      4 * q * c₁ * (1 - ξh ^ 2) - 2 * o₂.param * s₁ ^ 2 * ξh := by
    have hs_eq : s₁ ^ 2 = 1 - c₁ ^ 2 := by linear_combination Real.cos_sq_add_sin_sq om
    have h1 : 1 - c₁ ^ 2 = (1 - c₁) * (1 + c₁) := by ring
    have h2 : 1 - ξh ^ 2 = (1 - ξh) * (1 + ξh) := by ring
    rw [hs_eq, h1, h2]
    field_simp [hc_pos₁.ne', hc_pos₂.ne', h1m.ne', h1p.ne']
    ring
  have hinc_le_dec :
      2 * q / (1 + c₁) - o₂.param / (1 + ξh) ≤ 2 * q / (1 - c₁) - o₂.param / (1 - ξh) := by
    have hpos : 0 < s₁ ^ 2 * (1 - ξh ^ 2) := mul_pos (sq_pos_of_pos hs0) (by nlinarith)
    nlinarith [hP_hat, hdiff_eq]
  have hq₂_eq : o₂.periapsis = o₂.param / (1 + o₂.e) := by
    rw [eq_div_iff (by linarith), hqp₂]
  have hinc_le_e2 : 2 * q / (1 + c₁) - o₂.param / (1 + ξh) ≤ 2 * q / (1 + c₁) - o₂.periapsis := by
    rw [hq₂_eq]
    have hdiv : o₂.param / (1 + o₂.e) ≤ o₂.param / (1 + ξh) :=
      div_le_div_of_nonneg_left hp₂.le h1p (by linarith)
    linarith
  refine ⟨?_, by rw [uppExtOm_def]; exact min_le_left _ _⟩
  rw [uppExtOm_def]
  rcases le_or_gt ξs o₂.e with hle | hgt
  · have hhat_eq : ξh = ξs := by dsimp [ξh]; rw [gnXiHatStarPrime_def, min_eq_left hle]
    have hdec_eq_inc :
        2 * q / (1 - c₁) - o₂.param / (1 - ξh) = 2 * q / (1 + c₁) - o₂.param / (1 + ξh) := by
      have hpos : 0 < s₁ ^ 2 * (1 - ξh ^ 2) := mul_pos (sq_pos_of_pos hs0) (by nlinarith)
      rw [← hhat_eq] at hroot
      nlinarith [hroot, hdiff_eq]
    rw [hdec_eq_inc, min_eq_left hinc_le_e2]
  · have hhat_eq : ξh = o₂.e := by dsimp [ξh]; rw [gnXiHatStarPrime_def, min_eq_right hgt.le]
    have hq₂_inc : 2 * q / (1 + c₁) - o₂.periapsis = 2 * q / (1 + c₁) - o₂.param / (1 + ξh) := by
      rw [hq₂_eq, hhat_eq]
    rw [hq₂_inc, min_eq_right hinc_le_dec]

private lemma min_ext_le_uppExtOm {o₂ : KeplerOrbit} (ho₂ : o₂.IsElliptic)
    {q om ξ : ℝ} (hq : 0 < q) (hom : om ∈ Ioc 0 (Real.pi / 2)) (hξ : ξ ∈ Icc (-o₂.e) o₂.e) :
    min (2 * q / (1 + Real.cos om) - o₂.param / (1 + ξ))
        (2 * q / (1 - Real.cos om) - o₂.param / (1 - ξ)) ≤
      uppExtOm o₂ q om := by
  obtain ⟨hp₂, _, _, _, _, _⟩ := elliptic_orbit_identities ho₂
  rcases (KeplerOrbit.isElliptic_iff o₂).mp ho₂ with ⟨_, _, he1⟩
  obtain ⟨_, hhat_nn, hhat_le, _⟩ := gnXiStarPrime_root_and_bounds ho₂ hq hom
  obtain ⟨hupp_eq, _⟩ := uppExtOm_eq_and_le ho₂ hq hom
  set ξh := gnXiHatStarPrime o₂ q om
  have h1pξ : 0 < 1 + ξ := by linarith [hξ.1]
  have h1mξ : 0 < 1 - ξ := by linarith [hξ.2]
  rcases le_or_gt ξ ξh with hle | hgt
  · refine (min_le_left _ _).trans ?_
    rw [hupp_eq]
    have hdiv : o₂.param / (1 + ξh) ≤ o₂.param / (1 + ξ) :=
      div_le_div_of_nonneg_left hp₂.le h1pξ (by linarith)
    linarith
  · have hlt_e : gnXiStarPrime o₂ q om < o₂.e := by
      by_contra hge
      have heq : ξh = o₂.e := by
        dsimp [ξh]; rw [gnXiHatStarPrime_def, min_eq_right (not_lt.mp hge)]
      linarith [hξ.2]
    have hhat_eq : ξh = gnXiStarPrime o₂ q om := by
      dsimp [ξh]; rw [gnXiHatStarPrime_def, min_eq_left hlt_e.le]
    obtain ⟨hc0, hc1, hs0⟩ := cos_nonneg_and_lt_one_of_mem_Ioc hom
    obtain ⟨_, _, _, hroot⟩ := gnXiStarPrime_root_and_bounds ho₂ hq hom
    have h1m : 0 < 1 - ξh := by linarith [hhat_le]
    have h1p : 0 < 1 + ξh := by linarith [hhat_nn]
    have hc_pos₁ : 0 < 1 - Real.cos om := sub_pos.mpr hc1
    have hc_pos₂ : 0 < 1 + Real.cos om := by linarith
    have hdiff_eq : Real.sin om ^ 2 * (1 - ξh ^ 2) *
        ((2 * q / (1 - Real.cos om) - o₂.param / (1 - ξh)) -
          (2 * q / (1 + Real.cos om) - o₂.param / (1 + ξh))) = 0 := by
      have hs_eq : Real.sin om ^ 2 = 1 - Real.cos om ^ 2 := by
        linear_combination Real.cos_sq_add_sin_sq om
      have h1 : 1 - Real.cos om ^ 2 = (1 - Real.cos om) * (1 + Real.cos om) := by ring
      have h2 : 1 - ξh ^ 2 = (1 - ξh) * (1 + ξh) := by ring
      rw [hs_eq, h1, h2]
      field_simp [hc_pos₁.ne', hc_pos₂.ne', h1m.ne', h1p.ne']
      rw [hhat_eq]
      linear_combination hroot + 2 * o₂.param * gnXiStarPrime o₂ q om * hs_eq
    have hdec_eq_upp : 2 * q / (1 - Real.cos om) - o₂.param / (1 - ξh) = uppExtOm o₂ q om := by
      have hpos : 0 < Real.sin om ^ 2 * (1 - ξh ^ 2) :=
        mul_pos (sq_pos_of_pos hs0) (by nlinarith)
      rw [hupp_eq]; nlinarith [hdiff_eq]
    refine (min_le_right _ _).trans ?_
    rw [← hdec_eq_upp]
    have hdiv : o₂.param / (1 - ξh) ≤ o₂.param / (1 - ξ) :=
      div_le_div_of_nonneg_left hp₂.le h1mξ (by linarith)
    linarith

private lemma gnEStar_root_and_sign {o₂ : KeplerOrbit} (ho₂ : o₂.IsElliptic)
    {q : ℝ} (hq : 0 < q) (om : ℝ) :
    -o₂.param * Real.cos om ^ 2 * gnEStar o₂ q om ^ 2 -
        q * (1 - o₂.e ^ 2) * gnEStar o₂ q om + (o₂.param - q * (1 - o₂.e ^ 2)) = 0 ∧
      (gnEStar o₂ q om < 0 ↔ o₂.param - q * (1 - o₂.e ^ 2) < 0) := by
  rcases (KeplerOrbit.isElliptic_iff o₂).mp ho₂ with ⟨_, he0, he1⟩
  set A := o₂.param - q * (1 - o₂.e ^ 2)
  set B := q * (1 - o₂.e ^ 2)
  have hB_pos : 0 < B := mul_pos hq (by nlinarith)
  set R := Real.sqrt (B ^ 2 + 4 * o₂.param * Real.cos om ^ 2 * A)
  set D := B + R
  have hD_pos : 0 < D := add_pos_of_pos_of_nonneg hB_pos (Real.sqrt_nonneg _)
  have hrad : 0 ≤ B ^ 2 + 4 * o₂.param * Real.cos om ^ 2 * A := by
    dsimp only [B, A]; rw [mul_pow]; exact gnEStar_radicand_nonneg o₂ q om
  have hR_sq : R ^ 2 = B ^ 2 + 4 * o₂.param * Real.cos om ^ 2 * A := Real.sq_sqrt hrad
  have he_eq : gnEStar o₂ q om = 2 * A / D := by
    rw [gnEStar_def]; dsimp only [A, D, R, B]; rw [mul_pow]
  refine ⟨?_, ?_⟩
  · rw [he_eq]
    field_simp [hD_pos.ne']
    dsimp [D]
    linear_combination A * hR_sq
  · rw [he_eq, div_neg_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨by linarith, hD_pos⟩⟩
    rcases h with ⟨_, hD⟩ | ⟨hA, _⟩ <;> linarith

private lemma link_diff_identity {o₂ : KeplerOrbit} (ho₂ : o₂.IsElliptic)
    {q om x : ℝ} (hom : om ∈ Ioc 0 (Real.pi / 2)) (hx : x ∈ Icc 0 1) :
    (1 - o₂.e ^ 2) * (1 - Real.cos om ^ 2 * x ^ 2) *
        ((o₂.apoapsis - nodalRadiusPlus q x om) - (nodalRadiusMinus q x om - o₂.periapsis)) =
      2 * (-o₂.param * Real.cos om ^ 2 * x ^ 2 -
        q * (1 - o₂.e ^ 2) * x + (o₂.param - q * (1 - o₂.e ^ 2))) := by
  obtain ⟨hc0, hc1, _⟩ := cos_nonneg_and_lt_one_of_mem_Ioc hom
  obtain ⟨_, _, _, _, _, hsum⟩ := elliptic_orbit_identities ho₂
  have h1p : 0 < 1 + x * Real.cos om := by nlinarith [hx.1]
  have h1m : 0 < 1 - x * Real.cos om := by nlinarith [hx.2]
  have hfac : 1 - Real.cos om ^ 2 * x ^ 2 =
      (1 + x * Real.cos om) * (1 - x * Real.cos om) := by ring
  rw [nodalRadiusPlus_def, nodalRadiusMinus_def, hfac]
  field_simp [h1p.ne', h1m.ne']
  linear_combination (1 + x * Real.cos om) * (1 - x * Real.cos om) * hsum

private lemma nodalRadius_mono_on_Icc {q om x y : ℝ} (hq : 0 < q)
    (hom : om ∈ Ioc 0 (Real.pi / 2)) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hxy : x ≤ y) :
    nodalRadiusPlus q x om ≤ nodalRadiusPlus q y om ∧
      nodalRadiusMinus q x om ≤ nodalRadiusMinus q y om := by
  obtain ⟨hc0, hc1, _⟩ := cos_nonneg_and_lt_one_of_mem_Ioc hom
  have hxp : 0 < 1 + x * Real.cos om := by nlinarith [hx.1]
  have hyp : 0 < 1 + y * Real.cos om := by nlinarith [hy.1]
  have hxm : 0 < 1 - x * Real.cos om := by nlinarith [hx.2]
  have hym : 0 < 1 - y * Real.cos om := by nlinarith [hy.2]
  refine ⟨?_, ?_⟩
  · rw [nodalRadiusPlus_def, nodalRadiusPlus_def, div_le_div_iff₀ hxp hyp]
    have hdiff : q * (1 + y) * (1 + x * Real.cos om) - q * (1 + x) * (1 + y * Real.cos om) =
        q * (1 - Real.cos om) * (y - x) := by ring
    have hnn : 0 ≤ q * (1 - Real.cos om) * (y - x) :=
      mul_nonneg (mul_nonneg hq.le (sub_nonneg.mpr hc1.le)) (sub_nonneg.mpr hxy)
    linarith
  · rw [nodalRadiusMinus_def, nodalRadiusMinus_def, div_le_div_iff₀ hxm hym]
    have hdiff : q * (1 + y) * (1 - x * Real.cos om) - q * (1 + x) * (1 - y * Real.cos om) =
        q * (1 + Real.cos om) * (y - x) := by ring
    have hnn : 0 ≤ q * (1 + Real.cos om) * (y - x) :=
      mul_nonneg (mul_nonneg hq.le (by linarith)) (sub_nonneg.mpr hxy)
    linarith

private lemma uppLinkOm_characterization {o₂ : KeplerOrbit} (ho₂ : o₂.IsElliptic)
    {q om : ℝ} (hq : 0 < q) (hom : om ∈ Ioc 0 (Real.pi / 2)) :
    min (o₂.apoapsis - nodalRadiusPlus q (gnEHatStar o₂ q om) om)
        (nodalRadiusMinus q (gnEHatStar o₂ q om) om - o₂.periapsis) =
      uppLinkOm o₂ q om ∧
      (0 < gnEHatStar o₂ q om →
        nodalRadiusMinus q (gnEHatStar o₂ q om) om - o₂.periapsis = uppLinkOm o₂ q om) ∧
      (gnEHatStar o₂ q om < 1 →
        o₂.apoapsis - nodalRadiusPlus q (gnEHatStar o₂ q om) om = uppLinkOm o₂ q om) := by
  obtain ⟨hc0, hc1, _⟩ := cos_nonneg_and_lt_one_of_mem_Ioc hom
  obtain ⟨hp₂, _, _, _, _, _⟩ := elliptic_orbit_identities ho₂
  rcases (KeplerOrbit.isElliptic_iff o₂).mp ho₂ with ⟨_, he0, he1⟩
  obtain ⟨hroot, hneg_iff⟩ := gnEStar_root_and_sign ho₂ hq om
  set es := gnEStar o₂ q om
  set eh := gnEHatStar o₂ q om
  have heh_mem : eh ∈ Icc 0 1 := gnEHatStar_mem_Icc o₂ q om
  have hr1 : nodalRadiusMinus q 1 om = 2 * q / (1 - Real.cos om) := by
    rw [nodalRadiusMinus_def]; ring
  have h1e2 : 0 < 1 - o₂.e ^ 2 := by nlinarith
  have h1cx (x : ℝ) (hx : x ∈ Icc 0 1) : 0 < 1 - Real.cos om ^ 2 * x ^ 2 := by
    have hcx : Real.cos om * x < 1 := by nlinarith [hx.2]
    have hcx0 : 0 ≤ Real.cos om * x := mul_nonneg hc0 hx.1
    nlinarith
  rcases lt_or_ge es 0 with hlt0 | hge0
  · have heh0 : eh = 0 := by
      dsimp [eh]; rw [gnEHatStar_def, min_eq_left (by linarith), max_eq_left hlt0.le]
    have hA_neg : o₂.param - q * (1 - o₂.e ^ 2) < 0 := hneg_iff.mp hlt0
    have hid0 := link_diff_identity ho₂ (q := q) hom (left_mem_Icc.mpr zero_le_one)
    have hpos0 : 0 < (1 - o₂.e ^ 2) * (1 - Real.cos om ^ 2 * 0 ^ 2) :=
      mul_pos h1e2 (h1cx 0 (left_mem_Icc.mpr zero_le_one))
    have hdec_lt_inc0 :
        o₂.apoapsis - nodalRadiusPlus q 0 om < nodalRadiusMinus q 0 om - o₂.periapsis := by
      nlinarith [hid0, hA_neg, hpos0]
    have hinc0_le_1 :
        nodalRadiusMinus q 0 om - o₂.periapsis ≤ nodalRadiusMinus q 1 om - o₂.periapsis := by
      have hm := (nodalRadius_mono_on_Icc hq hom ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        zero_le_one).2
      linarith
    have hupp_eq : uppLinkOm o₂ q om = o₂.apoapsis - nodalRadiusPlus q 0 om := by
      rw [uppLinkOm_def, ← hr1]
      change min (o₂.apoapsis - nodalRadiusPlus q eh om) _ = _
      rw [heh0, min_eq_left (hdec_lt_inc0.le.trans hinc0_le_1)]
    refine ⟨?_, fun hpos ↦ by linarith [heh0], fun _ ↦ by rw [heh0, hupp_eq]⟩
    rw [heh0, hupp_eq, min_eq_left hdec_lt_inc0.le]
  · rcases le_or_gt es 1 with hle1 | hgt1
    · have heh_eq : eh = es := by
        dsimp [eh]; rw [gnEHatStar_def, min_eq_left hle1, max_eq_right hge0]
      have hpos : 0 < (1 - o₂.e ^ 2) * (1 - Real.cos om ^ 2 * eh ^ 2) :=
        mul_pos h1e2 (h1cx eh heh_mem)
      have hid := link_diff_identity ho₂ (q := q) hom heh_mem
      have hdec_eq_inc :
          o₂.apoapsis - nodalRadiusPlus q eh om = nodalRadiusMinus q eh om - o₂.periapsis := by
        rw [← heh_eq] at hroot; nlinarith [hid, hroot, hpos]
      have hinc_le_1 :
          nodalRadiusMinus q eh om - o₂.periapsis ≤ nodalRadiusMinus q 1 om - o₂.periapsis := by
        have hm := (nodalRadius_mono_on_Icc hq hom heh_mem ⟨zero_le_one, le_rfl⟩ heh_mem.2).2
        linarith
      have hupp_eq : uppLinkOm o₂ q om = nodalRadiusMinus q eh om - o₂.periapsis := by
        rw [uppLinkOm_def, ← hr1]; change min (o₂.apoapsis - nodalRadiusPlus q eh om) _ = _
        rw [hdec_eq_inc, min_eq_left hinc_le_1]
      exact ⟨by rw [hupp_eq, min_eq_right hdec_eq_inc.symm.le],
        fun _ ↦ hupp_eq.symm, fun _ ↦ hdec_eq_inc.trans hupp_eq.symm⟩
    · have heh1 : eh = 1 := by
        dsimp [eh]; rw [gnEHatStar_def, min_eq_right hgt1.le, max_eq_right zero_le_one]
      have hP1_pos :
          0 < -o₂.param * Real.cos om ^ 2 * 1 ^ 2 - q * (1 - o₂.e ^ 2) * 1 +
            (o₂.param - q * (1 - o₂.e ^ 2)) := by
        have hdiff : (-o₂.param * Real.cos om ^ 2 * 1 ^ 2 - q * (1 - o₂.e ^ 2) * 1 +
              (o₂.param - q * (1 - o₂.e ^ 2))) -
            (-o₂.param * Real.cos om ^ 2 * es ^ 2 - q * (1 - o₂.e ^ 2) * es +
              (o₂.param - q * (1 - o₂.e ^ 2))) =
            (es - 1) * (o₂.param * Real.cos om ^ 2 * (es + 1) + q * (1 - o₂.e ^ 2)) := by ring
        have hmul : 0 < (es - 1) * (o₂.param * Real.cos om ^ 2 * (es + 1) + q * (1 - o₂.e ^ 2)) :=
          mul_pos (sub_pos.mpr hgt1)
            (add_pos_of_nonneg_of_pos (by positivity) (mul_pos hq h1e2))
        linarith [hroot]
      have hpos1 : 0 < (1 - o₂.e ^ 2) * (1 - Real.cos om ^ 2 * 1 ^ 2) :=
        mul_pos h1e2 (h1cx 1 ⟨zero_le_one, le_rfl⟩)
      have hid1 := link_diff_identity ho₂ (q := q) hom ⟨zero_le_one, le_rfl⟩
      have hinc1_lt_dec1 :
          nodalRadiusMinus q 1 om - o₂.periapsis < o₂.apoapsis - nodalRadiusPlus q 1 om := by
        nlinarith [hid1, hP1_pos, hpos1]
      have hupp_eq : uppLinkOm o₂ q om = nodalRadiusMinus q 1 om - o₂.periapsis := by
        rw [uppLinkOm_def, ← hr1]; change min (o₂.apoapsis - nodalRadiusPlus q eh om) _ = _
        rw [heh1, min_eq_right hinc1_lt_dec1.le]
      exact ⟨by rw [heh1, hupp_eq, min_eq_right hinc1_lt_dec1.le],
        fun _ ↦ by rw [heh1, hupp_eq], fun hlt ↦ by linarith [heh1]⟩

private lemma min_link_le_uppLinkOm {o₂ : KeplerOrbit} (ho₂ : o₂.IsElliptic)
    {q om e₁ : ℝ} (hq : 0 < q) (hom : om ∈ Ioc 0 (Real.pi / 2)) (he₁ : e₁ ∈ Icc 0 1) :
    min (o₂.apoapsis - nodalRadiusPlus q e₁ om) (nodalRadiusMinus q e₁ om - o₂.periapsis) ≤
      uppLinkOm o₂ q om := by
  obtain ⟨hmin_eq, hinc_eq, hdec_eq⟩ := uppLinkOm_characterization ho₂ hq hom
  set eh := gnEHatStar o₂ q om
  have heh_mem : eh ∈ Icc 0 1 := gnEHatStar_mem_Icc o₂ q om
  rcases lt_trichotomy e₁ eh with hlt | rfl | hgt
  · have hm := (nodalRadius_mono_on_Icc hq hom he₁ heh_mem hlt.le).2
    rw [← hinc_eq (lt_of_le_of_lt he₁.1 hlt)]
    exact (min_le_right _ _).trans (sub_le_sub_right hm _)
  · exact hmin_eq.le
  · have hm := (nodalRadius_mono_on_Icc hq hom heh_mem he₁ hgt.le).1
    rw [← hdec_eq (lt_of_lt_of_le hgt he₁.2)]
    exact (min_le_left _ _).trans (sub_le_sub_left hm _)

/-- Gronchi–Niederman optimal nodal-distance upper bound: for every elliptic orbit `o₂`,
`0 < q`, `om ∈ (0, π / 2]`, `e₁ ∈ [0, 1]`, and `ωMut₂ : ℝ`,
`deltaNod q e₁ om o₂.periapsis o₂.e ωMut₂ ≤ gnMaxDeltaNodBound o₂ q om`. -/
theorem deltaNod_le_gnMaxDeltaNodBound {o₂ : KeplerOrbit} (ho₂ : o₂.IsElliptic)
    {q om e₁ : ℝ} (hq : 0 < q) (hom : om ∈ Ioc 0 (Real.pi / 2)) (he₁ : e₁ ∈ Icc 0 1)
    (ωMut₂ : ℝ) :
    deltaNod q e₁ om o₂.periapsis o₂.e ωMut₂ ≤ gnMaxDeltaNodBound o₂ q om := by
  obtain ⟨hc0, hc1, _⟩ := cos_nonneg_and_lt_one_of_mem_Ioc hom
  obtain ⟨hp₂, hq₂, hQ₂, hqp₂, hQp₂, _⟩ := elliptic_orbit_identities ho₂
  rcases (KeplerOrbit.isElliptic_iff o₂).mp ho₂ with ⟨_, he₂0, he₂1⟩
  set ξ := o₂.e * Real.cos ωMut₂
  have hξ_mem : ξ ∈ Icc (-o₂.e) o₂.e :=
    ⟨by nlinarith [Real.neg_one_le_cos ωMut₂], by nlinarith [Real.cos_le_one ωMut₂]⟩
  have h1pξ : 0 < 1 + ξ := by linarith [hξ_mem.1]
  have h1mξ : 0 < 1 - ξ := by linarith [hξ_mem.2]
  have hrp₂ : nodalRadiusPlus o₂.periapsis o₂.e ωMut₂ = o₂.param / (1 + ξ) := by
    rw [nodalRadiusPlus_def, hqp₂]
  have hrm₂ : nodalRadiusMinus o₂.periapsis o₂.e ωMut₂ = o₂.param / (1 - ξ) := by
    rw [nodalRadiusMinus_def, hqp₂]
  have hrp₂_bounds : o₂.periapsis ≤ nodalRadiusPlus o₂.periapsis o₂.e ωMut₂ ∧
      nodalRadiusPlus o₂.periapsis o₂.e ωMut₂ ≤ o₂.apoapsis := by
    rw [hrp₂, le_div_iff₀ h1pξ, div_le_iff₀ h1pξ]
    refine ⟨?_, ?_⟩
    · calc o₂.periapsis * (1 + ξ) ≤ o₂.periapsis * (1 + o₂.e) :=
          mul_le_mul_of_nonneg_left (by linarith [hξ_mem.2]) hq₂.le
        _ = o₂.param := hqp₂
    · calc o₂.param = o₂.apoapsis * (1 - o₂.e) := hQp₂.symm
        _ ≤ o₂.apoapsis * (1 + ξ) := mul_le_mul_of_nonneg_left (by linarith [hξ_mem.1]) hQ₂.le
  have hrm₂_bounds : o₂.periapsis ≤ nodalRadiusMinus o₂.periapsis o₂.e ωMut₂ ∧
      nodalRadiusMinus o₂.periapsis o₂.e ωMut₂ ≤ o₂.apoapsis := by
    rw [hrm₂, le_div_iff₀ h1mξ, div_le_iff₀ h1mξ]
    refine ⟨?_, ?_⟩
    · calc o₂.periapsis * (1 - ξ) ≤ o₂.periapsis * (1 + o₂.e) :=
          mul_le_mul_of_nonneg_left (by linarith [hξ_mem.1]) hq₂.le
        _ = o₂.param := hqp₂
    · calc o₂.param = o₂.apoapsis * (1 - o₂.e) := hQp₂.symm
        _ ≤ o₂.apoapsis * (1 - ξ) := mul_le_mul_of_nonneg_left (by linarith [hξ_mem.2]) hQ₂.le
  have hr₁_mono0 := nodalRadius_mono_on_Icc hq hom ⟨le_rfl, zero_le_one⟩ he₁ he₁.1
  have hr₁_mono1 := nodalRadius_mono_on_Icc hq hom he₁ ⟨zero_le_one, le_rfl⟩ he₁.2
  have hrp₁_0 : nodalRadiusPlus q 0 om = q := by simp [nodalRadiusPlus_def]
  have hrm₁_0 : nodalRadiusMinus q 0 om = q := by simp [nodalRadiusMinus_def]
  have hrp₁_1 : nodalRadiusPlus q 1 om = 2 * q / (1 + Real.cos om) := by
    rw [nodalRadiusPlus_def]; ring
  have hrm₁_1 : nodalRadiusMinus q 1 om = 2 * q / (1 - Real.cos om) := by
    rw [nodalRadiusMinus_def]; ring
  have hrp₁_le_rm₁ : nodalRadiusPlus q e₁ om ≤ nodalRadiusMinus q e₁ om := by
    have hp : 0 < 1 + e₁ * Real.cos om := by nlinarith [he₁.1]
    have hm : 0 < 1 - e₁ * Real.cos om := by nlinarith [he₁.2]
    rw [nodalRadiusPlus_def, nodalRadiusMinus_def]
    exact div_le_div_of_nonneg_left (mul_nonneg hq.le (by linarith [he₁.1])) hm
      (by nlinarith [he₁.1])
  set dp := dnodPlus q e₁ om o₂.periapsis o₂.e ωMut₂
  set dm := dnodMinus q e₁ om o₂.periapsis o₂.e ωMut₂
  rw [deltaNod_def, gnMaxDeltaNodBound_def]
  rcases le_or_gt 0 dp with hdp | hdp
  · rcases le_or_gt 0 dm with hdm | hdm
    · -- Internal case: 0 ≤ dp and 0 ≤ dm
      have hmin_r₂ : min (nodalRadiusPlus o₂.periapsis o₂.e ωMut₂)
          (nodalRadiusMinus o₂.periapsis o₂.e ωMut₂) ≤ o₂.param := by
        rw [hrp₂, hrm₂]
        rcases le_or_gt 0 ξ with hξ0 | hξ0
        · exact (min_le_left _ _).trans ((div_le_iff₀ h1pξ).mpr (by nlinarith))
        · exact (min_le_right _ _).trans ((div_le_iff₀ h1mξ).mpr (by nlinarith))
      have hint : min |dp| |dm| ≤ uppIntOm o₂ q := by
        rw [abs_of_nonneg hdp, abs_of_nonneg hdm, uppIntOm_def]
        dsimp [dp, dm]; rw [dnodPlus_def, dnodMinus_def]
        rcases le_total (nodalRadiusPlus o₂.periapsis o₂.e ωMut₂)
          (nodalRadiusMinus o₂.periapsis o₂.e ωMut₂) with hle | hle
        · rw [min_eq_left hle] at hmin_r₂
          exact (min_le_left _ _).trans (by linarith [hr₁_mono0.1, hrp₁_0])
        · rw [min_eq_right hle] at hmin_r₂
          exact (min_le_right _ _).trans (by linarith [hr₁_mono0.2, hrm₁_0])
      exact hint.trans (le_max_left _ _)
    · -- Linking case 1: 0 ≤ dp and dm < 0
      have hlink : min |dp| |dm| ≤ uppLinkOm o₂ q om := by
        rw [abs_of_nonneg hdp, abs_of_neg hdm]
        refine (min_le_min ?_ ?_).trans (min_link_le_uppLinkOm ho₂ hq hom he₁)
        · dsimp [dp]; rw [dnodPlus_def]; linarith [hrp₂_bounds.2]
        · dsimp [dm]; rw [dnodMinus_def]; linarith [hrm₂_bounds.1]
      exact hlink.trans ((le_max_right _ _).trans (le_max_right _ _))
  · rcases le_or_gt 0 dm with hdm | hdm
    · -- Linking case 2: dp < 0 and 0 ≤ dm
      have hlink : min |dp| |dm| ≤ uppLinkOm o₂ q om := by
        rw [abs_of_neg hdp, abs_of_nonneg hdm, min_comm]
        refine (min_le_min ?_ ?_).trans (min_link_le_uppLinkOm ho₂ hq hom he₁)
        · dsimp [dm]; rw [dnodMinus_def]; linarith [hrm₂_bounds.2, hrp₁_le_rm₁]
        · dsimp [dp]; rw [dnodPlus_def]; linarith [hrp₂_bounds.1, hrp₁_le_rm₁]
      exact hlink.trans ((le_max_right _ _).trans (le_max_right _ _))
    · -- External case: dp < 0 and dm < 0
      have hext : min |dp| |dm| ≤ uppExtOm o₂ q om := by
        rw [abs_of_neg hdp, abs_of_neg hdm]
        refine (min_le_min ?_ ?_).trans (min_ext_le_uppExtOm ho₂ hq hom hξ_mem)
        · dsimp [dp]; rw [dnodPlus_def, hrp₂]; linarith [hr₁_mono1.1, hrp₁_1]
        · dsimp [dm]; rw [dnodMinus_def, hrm₂]; linarith [hr₁_mono1.2, hrm₁_1]
      exact hext.trans ((le_max_left _ _).trans (le_max_right _ _))

/-- Exact attainment of `gnMaxDeltaNodBound` on the compact parameter rectangle
`gnSetCPrime = [0, 1] × [0, π]`: at least one of the three boundary/crossing configurations
`(0, π / 2)`, `(1, arccos(ξ̂_*' / e₂))`, or `(ê_*, π)` attains `gnMaxDeltaNodBound o₂ q om`. -/
theorem exists_mem_gnSetCPrime_deltaNod_eq_gnMaxDeltaNodBound {o₂ : KeplerOrbit}
    (ho₂ : o₂.IsElliptic) {q om : ℝ} (hq : 0 < q) (hom : om ∈ Ioc 0 (Real.pi / 2)) :
    ∃ p ∈ gnSetCPrime, deltaNod q p.1 om o₂.periapsis o₂.e p.2 = gnMaxDeltaNodBound o₂ q om := by
  obtain ⟨_, _, _, hqp₂, hQp₂, _⟩ := elliptic_orbit_identities ho₂
  rcases (KeplerOrbit.isElliptic_iff o₂).mp ho₂ with ⟨_, he₂0, he₂1⟩
  obtain ⟨hxi_nn, hhat_nn, hhat_le, _⟩ := gnXiStarPrime_root_and_bounds ho₂ hq hom
  obtain ⟨huppExt_eq, huppExt_le⟩ := uppExtOm_eq_and_le ho₂ hq hom
  obtain ⟨huppLink_eq, _, _⟩ := uppLinkOm_characterization ho₂ hq hom
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  -- Candidate 1: (0, π / 2) for the internal branch
  let pInt : ℝ × ℝ := (0, Real.pi / 2)
  have hpInt_mem : pInt ∈ gnSetCPrime := by
    rw [gnSetCPrime_def]
    dsimp [pInt]; exact ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith, by linarith⟩⟩
  have hpInt_ge : uppIntOm o₂ q ≤ deltaNod q pInt.1 om o₂.periapsis o₂.e pInt.2 := by
    rw [deltaNod_def, dnodPlus_def, dnodMinus_def, nodalRadiusPlus_def, nodalRadiusPlus_def,
      nodalRadiusMinus_def, nodalRadiusMinus_def]
    dsimp [pInt]
    simp only [Real.cos_pi_div_two, mul_zero, zero_mul, add_zero, sub_zero, div_one, mul_one,
      hqp₂, ← uppIntOm_def, min_self]
    exact le_abs_self _
  -- Candidate 2: (1, ωExt) for the external branch
  let ωExt : ℝ := if o₂.e = 0 then Real.pi / 2 else Real.arccos (gnXiHatStarPrime o₂ q om / o₂.e)
  let pExt : ℝ × ℝ := (1, ωExt)
  have hpExt_mem : pExt ∈ gnSetCPrime := by
    rw [gnSetCPrime_def]
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    dsimp [pExt, ωExt]
    split_ifs
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hξ_ext : o₂.e * Real.cos ωExt = gnXiHatStarPrime o₂ q om := by
    dsimp [ωExt]
    split_ifs with he0
    · have h0 : gnXiHatStarPrime o₂ q om = 0 := by
        rw [gnXiHatStarPrime_def, he0, min_eq_right hxi_nn]
      rw [he0, zero_mul, h0]
    · have he_pos : 0 < o₂.e := lt_of_le_of_ne he₂0 (Ne.symm he0)
      have hdiv_ge : -1 ≤ gnXiHatStarPrime o₂ q om / o₂.e :=
        le_trans (by norm_num) (div_nonneg hhat_nn he_pos.le)
      have hdiv_le : gnXiHatStarPrime o₂ q om / o₂.e ≤ 1 := (div_le_one he_pos).mpr hhat_le
      rw [Real.cos_arccos hdiv_ge hdiv_le, mul_div_cancel₀ _ he0]
  have hpExt_ge : uppExtOm o₂ q om ≤ deltaNod q pExt.1 om o₂.periapsis o₂.e pExt.2 := by
    rw [deltaNod_def, le_min_iff]
    have hrp1 : nodalRadiusPlus q 1 om = 2 * q / (1 + Real.cos om) := by
      rw [nodalRadiusPlus_def]; ring
    have hrm1 : nodalRadiusMinus q 1 om = 2 * q / (1 - Real.cos om) := by
      rw [nodalRadiusMinus_def]; ring
    have hrp2 : nodalRadiusPlus o₂.periapsis o₂.e ωExt =
        o₂.param / (1 + gnXiHatStarPrime o₂ q om) := by
      rw [nodalRadiusPlus_def, hqp₂, hξ_ext]
    have hrm2 : nodalRadiusMinus o₂.periapsis o₂.e ωExt =
        o₂.param / (1 - gnXiHatStarPrime o₂ q om) := by
      rw [nodalRadiusMinus_def, hqp₂, hξ_ext]
    refine ⟨?_, ?_⟩
    · refine (le_of_eq ?_).trans (neg_le_abs _)
      dsimp [pExt]; rw [dnodPlus_def, hrp1, hrp2, huppExt_eq]; ring
    · refine huppExt_le.trans ((le_of_eq ?_).trans (neg_le_abs _))
      dsimp [pExt]; rw [dnodMinus_def, hrm1, hrm2]; ring
  -- Candidate 3: (gnEHatStar o₂ q om, π) for the linking branch
  let pLink : ℝ × ℝ := (gnEHatStar o₂ q om, Real.pi)
  have hpLink_mem : pLink ∈ gnSetCPrime := by
    rw [gnSetCPrime_def]; exact ⟨gnEHatStar_mem_Icc o₂ q om, ⟨hpi_nn, le_rfl⟩⟩
  have hpLink_ge : uppLinkOm o₂ q om ≤ deltaNod q pLink.1 om o₂.periapsis o₂.e pLink.2 := by
    have hrp2 : nodalRadiusPlus o₂.periapsis o₂.e Real.pi = o₂.apoapsis := by
      rw [nodalRadiusPlus_def, Real.cos_pi, mul_neg_one, ← sub_eq_add_neg, hqp₂,
        ← hQp₂, mul_div_cancel_right₀ _ (sub_pos.mpr he₂1).ne']
    have hrm2 : nodalRadiusMinus o₂.periapsis o₂.e Real.pi = o₂.periapsis := by
      rw [nodalRadiusMinus_def, Real.cos_pi, mul_neg_one, sub_neg_eq_add,
        mul_div_cancel_right₀ _ (by linarith)]
    rw [deltaNod_def, le_min_iff, ← huppLink_eq]
    refine ⟨?_, ?_⟩
    · refine (min_le_left _ _).trans ((le_of_eq ?_).trans (le_abs_self _))
      dsimp [pLink]; rw [dnodPlus_def, hrp2]
    · refine (min_le_right _ _).trans ((le_of_eq ?_).trans (neg_le_abs _))
      dsimp [pLink]; rw [dnodMinus_def, hrm2]; ring
  -- Select the branch attaining max {uppIntOm, max {uppExtOm, uppLinkOm}}
  rcases le_total (max (uppExtOm o₂ q om) (uppLinkOm o₂ q om)) (uppIntOm o₂ q) with h1 | h1
  · have hmax : gnMaxDeltaNodBound o₂ q om = uppIntOm o₂ q := by
      rw [gnMaxDeltaNodBound_def, max_eq_left h1]
    refine ⟨pInt, hpInt_mem, le_antisymm ?_ (hmax ▸ hpInt_ge)⟩
    exact deltaNod_le_gnMaxDeltaNodBound ho₂ hq hom ⟨le_rfl, zero_le_one⟩ _
  · have hmax1 : gnMaxDeltaNodBound o₂ q om = max (uppExtOm o₂ q om) (uppLinkOm o₂ q om) := by
      rw [gnMaxDeltaNodBound_def, max_eq_right h1]
    rcases le_total (uppLinkOm o₂ q om) (uppExtOm o₂ q om) with h2 | h2
    · have hmax : gnMaxDeltaNodBound o₂ q om = uppExtOm o₂ q om := by
        rw [hmax1, max_eq_left h2]
      refine ⟨pExt, hpExt_mem, le_antisymm ?_ (hmax ▸ hpExt_ge)⟩
      exact deltaNod_le_gnMaxDeltaNodBound ho₂ hq hom ⟨zero_le_one, le_rfl⟩ _
    · have hmax : gnMaxDeltaNodBound o₂ q om = uppLinkOm o₂ q om := by
        rw [hmax1, max_eq_right h2]
      refine ⟨pLink, hpLink_mem, le_antisymm ?_ (hmax ▸ hpLink_ge)⟩
      exact deltaNod_le_gnMaxDeltaNodBound ho₂ hq hom (gnEHatStar_mem_Icc o₂ q om) _

/-- `gnMaxDeltaNodBound o₂ q om` is the greatest element of the image of `deltaNod` over
`gnSetCPrime = [0, 1] × [0, π]`. -/
theorem isGreatest_deltaNod_gnSetCPrime {o₂ : KeplerOrbit} (ho₂ : o₂.IsElliptic)
    {q om : ℝ} (hq : 0 < q) (hom : om ∈ Ioc 0 (Real.pi / 2)) :
    IsGreatest ((fun p : ℝ × ℝ ↦ deltaNod q p.1 om o₂.periapsis o₂.e p.2) '' gnSetCPrime)
      (gnMaxDeltaNodBound o₂ q om) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp, heq⟩ := exists_mem_gnSetCPrime_deltaNod_eq_gnMaxDeltaNodBound ho₂ hq hom
    exact ⟨p, hp, heq⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [gnSetCPrime_def] at hp
    exact deltaNod_le_gnMaxDeltaNodBound ho₂ hq hom hp.1 p.2

/-- Exact supremum equation `\eqref{maxdeltanodbound}` of Gronchi and Niederman:
`sSup ((fun p ↦ deltaNod q p.1 om o₂.periapsis o₂.e p.2) '' gnSetCPrime)` equals
`gnMaxDeltaNodBound o₂ q om` for every elliptic orbit `o₂`, `0 < q`, and `om ∈ (0, π / 2]`. -/
theorem sSup_deltaNod_gnSetCPrime_eq_gnMaxDeltaNodBound {o₂ : KeplerOrbit} (ho₂ : o₂.IsElliptic)
    {q om : ℝ} (hq : 0 < q) (hom : om ∈ Ioc 0 (Real.pi / 2)) :
    sSup ((fun p : ℝ × ℝ ↦ deltaNod q p.1 om o₂.periapsis o₂.e p.2) '' gnSetCPrime) =
      gnMaxDeltaNodBound o₂ q om :=
  (isGreatest_deltaNod_gnSetCPrime ho₂ hq hom).csSup_eq

/-- Combined 3D MOID reliability upper bound (mutual argument of pericenter convention): for any
two elliptic orbits `o₁, o₂` whose mutual line of nodes lies at mutual arguments of pericenter
`(ωMut₁, ωMut₂)` with `ωMut₁ ∈ (0, π / 2]`,
`keplerDmin o₁ o₂ ≤ gnMaxDeltaNodBound o₂ o₁.periapsis ωMut₁`. -/
theorem keplerDmin_le_gnMaxDeltaNodBound {o₁ o₂ : KeplerOrbit} (ho₁ : o₁.IsElliptic)
    (ho₂ : o₂.IsElliptic) {ωMut₁ ωMut₂ : ℝ} (hom : ωMut₁ ∈ Ioc 0 (Real.pi / 2))
    (hnode : Real.cos ωMut₁ • mathcalP o₁ - Real.sin ωMut₁ • mathcalQ o₁ =
      Real.cos ωMut₂ • mathfrakP o₂ - Real.sin ωMut₂ • mathfrakQ o₂) :
    keplerDmin o₁ o₂ ≤ gnMaxDeltaNodBound o₂ o₁.periapsis ωMut₁ := by
  rcases (KeplerOrbit.isElliptic_iff o₁).mp ho₁ with ⟨ha₁, he₁0, he₁1⟩
  have hq₁ : 0 < o₁.periapsis := by rw [KeplerOrbit.periapsis_def]; nlinarith
  exact (keplerDmin_le_deltaNod_of_mutualArgPeri ho₁ ho₂ hnode).trans
    (deltaNod_le_gnMaxDeltaNodBound ho₂ hq₁ hom ⟨he₁0, he₁1.le⟩ ωMut₂)

/-- Combined 3D MOID reliability upper bound (direct mutual-node angle convention): for any two
elliptic orbits `o₁, o₂` sharing a unit node direction at angles `(ωMut₁, ωMut₂)` with
`ωMut₁ ∈ (0, π / 2]`, `keplerDmin o₁ o₂ ≤ gnMaxDeltaNodBound o₂ o₁.periapsis ωMut₁`. -/
theorem keplerDmin_le_gnMaxDeltaNodBound_of_mutualNodes {o₁ o₂ : KeplerOrbit}
    (ho₁ : o₁.IsElliptic) (ho₂ : o₂.IsElliptic) {ωMut₁ ωMut₂ : ℝ}
    (hom : ωMut₁ ∈ Ioc 0 (Real.pi / 2))
    (hnode : Real.cos ωMut₁ • mathcalP o₁ + Real.sin ωMut₁ • mathcalQ o₁ =
      Real.cos ωMut₂ • mathfrakP o₂ + Real.sin ωMut₂ • mathfrakQ o₂) :
    keplerDmin o₁ o₂ ≤ gnMaxDeltaNodBound o₂ o₁.periapsis ωMut₁ := by
  rcases (KeplerOrbit.isElliptic_iff o₁).mp ho₁ with ⟨ha₁, he₁0, he₁1⟩
  have hq₁ : 0 < o₁.periapsis := by rw [KeplerOrbit.periapsis_def]; nlinarith
  exact (keplerDmin_le_deltaNod ho₁ ho₂ hnode).trans
    (deltaNod_le_gnMaxDeltaNodBound ho₂ hq₁ hom ⟨he₁0, he₁1.le⟩ ωMut₂)

end Papers.arxiv_2305_13900

end

end
