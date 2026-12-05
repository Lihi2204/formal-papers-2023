module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Golse, "A Duality-Based Proof of
   the Triangle Inequality for the Wasserstein Distances", arXiv:2308.03133,
   https://arxiv.org/abs/2308.03133. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Papers.arxiv_2308_03133.KantorovichDuality

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# General Duality-Based Proof of the Triangle Inequality for $\mathcal{W}_p$

Sections 4–5 of François Golse, *A Duality-Based Proof of the Triangle Inequality for the
Wasserstein Distances* (`arXiv:2308.03133`, `main.tex`).

## Main declarations

- `Papers.arxiv_2308_03133.optConvexSlack`, `Papers.arxiv_2308_03133.youngShiftFactor`,
  `Papers.arxiv_2308_03133.optConvexSlack_def`, `Papers.arxiv_2308_03133.youngShiftFactor_def`,
  `Papers.arxiv_2308_03133.youngShiftFactor_eq_one_add_optConvexSlack`,
  `Papers.arxiv_2308_03133.youngShiftFactor_eq_rpow_div`,
  `Papers.arxiv_2308_03133.one_lt_youngShiftFactor`,
  `Papers.arxiv_2308_03133.youngShiftFactor_pos`, `Papers.arxiv_2308_03133.optConvexSlack_pos`,
  `Papers.arxiv_2308_03133.optConvexSlack_two`, and `Papers.arxiv_2308_03133.youngShiftFactor_two`:
  the optimal convex slack `f(η)` and Young shift factor `1 + f(η)` for `p > 1` (including `p = 2`).
- `Papers.arxiv_2308_03133.hasDerivAt_concave_aux`,
  `Papers.arxiv_2308_03133.erratum_bijection_counterexample`,
  `Papers.arxiv_2308_03133.deriv_concave_aux_strictAntiOn_and_bijOn`,
  `Papers.arxiv_2308_03133.concaveOn_one_add_rpow_rpow`,
  `Papers.arxiv_2308_03133.lemma2_pow_add_le`, and
  `Papers.arxiv_2308_03133.optConvexSlack_eq_sSup`: concavity of `Z ↦ (1 + Z^(1/p))^p`, disproof and
  repair of the derivative bijection image, Lemma 2, and the supremum characterization of `f(η)`.
- `Papers.arxiv_2308_03133.betaEta`, `Papers.arxiv_2308_03133.betaEta_def`,
  `Papers.arxiv_2308_03133.betaEta_eq_iInf`,
  `Papers.arxiv_2308_03133.betaEta_le`, `Papers.arxiv_2308_03133.betaEta_add_le`,
  `Papers.arxiv_2308_03133.betaEta_rescaled_isDPConcave`,
  `Papers.arxiv_2308_03133.measurable_betaEta`,
  `Papers.arxiv_2308_03133.lemma3_potential_bound`,
  `Papers.arxiv_2308_03133.lemma3_potential_add_bound`,
  `Papers.arxiv_2308_03133.betaEta_finite`, `Papers.arxiv_2308_03133.betaEta_integrable`, and
  `Papers.arxiv_2308_03133.wassersteinDist_rpow_le_eta`: the intermediate potential `β_η`, Lemma 3,
  integrability in `L¹(μ)`, and the `(1 + η)`-inequality for `W_p^p` (`1 < p`).
- `Papers.arxiv_2308_03133.optEta_identity`,
  `Papers.arxiv_2308_03133.wassersteinDist_one_triangle`, and
  `wassersteinDist_triangle`: the optimal parameter identity, Kantorovich–Rubinstein
  triangle inequality for `p = 1`, and full duality-based triangle inequality on `𝒫_p(E)` for
  all `1 ≤ p < ∞` (generalizing past `p ≠ 2`).
- `Papers.arxiv_2308_03133.dyadicBadMeasure`,
  `Papers.arxiv_2308_03133.hasFiniteMoment_two_dyadicBadMeasure`,
  `Papers.arxiv_2308_03133.not_hasFiniteMoment_three_dyadicBadMeasure`, and
  `erratum_triangle_p2_counterexample`: dyadic counterexample refuting the source
  claim under `𝒫_2(E)` hypotheses for `p > 2`.

## Source correspondence

- `main.tex`, Section 4 (lines 305–506: `\eqref{Triang-p}`,
  `\eqref{Ineq-2}`, Lemma 2, `\eqref{DefBeta-p}`, Lemma 3, `\eqref{Ineq-eta-p}`) and Section 5
  (lines 509–521).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2308_03133

section ConvexSlack

/-- Optimal convex slack
`f(η) = ((η + 1)^(p / (p - 1)) - (η + 1)) / ((η + 1)^(1 / (p - 1)) - 1)^p - 1` for
`p > 1`, `η > 0`. -/
def optConvexSlack (p η : ℝ) : ℝ :=
  ((η + 1) ^ (p / (p - 1)) - (η + 1)) / ((η + 1) ^ (1 / (p - 1)) - 1) ^ p - 1

/-- Young shift factor
`1 + f(η) = ((η + 1)^(p / (p - 1)) - (η + 1)) / ((η + 1)^(1 / (p - 1)) - 1)^p`. -/
def youngShiftFactor (p η : ℝ) : ℝ :=
  ((η + 1) ^ (p / (p - 1)) - (η + 1)) / ((η + 1) ^ (1 / (p - 1)) - 1) ^ p

theorem optConvexSlack_def (p η : ℝ) :
    optConvexSlack p η =
      ((η + 1) ^ (p / (p - 1)) - (η + 1)) / ((η + 1) ^ (1 / (p - 1)) - 1) ^ p - 1 := by
  rw [optConvexSlack]

theorem youngShiftFactor_def (p η : ℝ) :
    youngShiftFactor p η =
      ((η + 1) ^ (p / (p - 1)) - (η + 1)) / ((η + 1) ^ (1 / (p - 1)) - 1) ^ p := by
  rw [youngShiftFactor]

theorem youngShiftFactor_eq_one_add_optConvexSlack (p η : ℝ) :
    youngShiftFactor p η = 1 + optConvexSlack p η := by
  rw [youngShiftFactor_def, optConvexSlack_def]; ring

private lemma rpow_eq_rpow_pred_mul {x p : ℝ} (hx : 0 < x) :
    x ^ p = x ^ (p - 1) * x := by
  conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hx, Real.rpow_one]

/-- Rewriting `youngShiftFactor p η` in terms of `u := (η + 1) ^ (1 / (p - 1)) > 1` as
`(u / (u - 1)) ^ (p - 1)`. -/
theorem youngShiftFactor_eq_rpow_div {p η : ℝ} (hp : 1 < p) (hη : 0 < η) :
    youngShiftFactor p η =
      ((η + 1) ^ (1 / (p - 1)) / ((η + 1) ^ (1 / (p - 1)) - 1)) ^ (p - 1) := by
  set u : ℝ := (η + 1) ^ (1 / (p - 1))
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hη0 : 0 ≤ η + 1 := by linarith
  have hu1 : 1 < u := Real.one_lt_rpow (lt_add_of_pos_left 1 hη) (one_div_pos.2 hp1)
  have hu0 : 0 < u := zero_lt_one.trans hu1
  have hu_sub0 : 0 < u - 1 := sub_pos.2 hu1
  have hup : u ^ p = (η + 1) ^ (p / (p - 1)) := by
    dsimp [u]; rw [← Real.rpow_mul hη0, one_div_mul_eq_div]
  have hup1 : u ^ (p - 1) = η + 1 := by
    dsimp [u]; rw [← Real.rpow_mul hη0, one_div_mul_cancel hp1.ne', Real.rpow_one]
  have hnum : (η + 1) ^ (p / (p - 1)) - (η + 1) = u ^ (p - 1) * (u - 1) := by
    rw [← hup, ← hup1, rpow_eq_rpow_pred_mul hu0]; ring
  have hden : (u - 1) ^ p = (u - 1) ^ (p - 1) * (u - 1) := rpow_eq_rpow_pred_mul hu_sub0
  rw [youngShiftFactor_def]
  change ((η + 1) ^ (p / (p - 1)) - (η + 1)) / (u - 1) ^ p = (u / (u - 1)) ^ (p - 1)
  rw [hnum, hden, mul_div_mul_right _ _ hu_sub0.ne', Real.div_rpow hu0.le hu_sub0.le]

/-- Strict lower bound `1 < youngShiftFactor p η` for `1 < p` and `0 < η`. -/
theorem one_lt_youngShiftFactor {p η : ℝ} (hp : 1 < p) (hη : 0 < η) :
    1 < youngShiftFactor p η := by
  set u : ℝ := (η + 1) ^ (1 / (p - 1))
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hu1 : 1 < u := Real.one_lt_rpow (lt_add_of_pos_left 1 hη) (one_div_pos.2 hp1)
  have hu_sub0 : 0 < u - 1 := sub_pos.2 hu1
  have hquot : 1 < u / (u - 1) := (one_lt_div hu_sub0).2 (sub_lt_self u zero_lt_one)
  rw [youngShiftFactor_eq_rpow_div hp hη]
  exact Real.one_lt_rpow hquot hp1

/-- Positivity of `youngShiftFactor p η` for `1 < p` and `0 < η`. -/
theorem youngShiftFactor_pos {p η : ℝ} (hp : 1 < p) (hη : 0 < η) :
    0 < youngShiftFactor p η :=
  zero_lt_one.trans (one_lt_youngShiftFactor hp hη)

/-- Positivity of `optConvexSlack p η` for `1 < p` and `0 < η`. -/
theorem optConvexSlack_pos {p η : ℝ} (hp : 1 < p) (hη : 0 < η) :
    0 < optConvexSlack p η := by
  have hlt := one_lt_youngShiftFactor hp hη
  rw [youngShiftFactor_eq_one_add_optConvexSlack] at hlt
  linarith

/-- Specialization at `p = 2`: `optConvexSlack 2 η = 1 / η` for `0 < η`. -/
theorem optConvexSlack_two {η : ℝ} (hη : 0 < η) :
    optConvexSlack 2 η = 1 / η := by
  rw [optConvexSlack_def]
  have h22 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  have h12 : (1 : ℝ) / (2 - 1) = 1 := by norm_num
  rw [h22, h12, Real.rpow_one, Real.rpow_two, Real.rpow_two, show η + 1 - 1 = η by ring]
  field_simp [hη.ne']
  ring

/-- Specialization at `p = 2`: `youngShiftFactor 2 η = 1 + 1 / η` for `0 < η`. -/
theorem youngShiftFactor_two {η : ℝ} (hη : 0 < η) :
    youngShiftFactor 2 η = 1 + 1 / η := by
  rw [youngShiftFactor_eq_one_add_optConvexSlack, optConvexSlack_two hη]

/-- Derivative formula `d/dZ (1 + Z^(1/p))^p = (Z^(-1/p) + 1)^(p - 1)` for `1 < p` and `Z > 0`. -/
theorem hasDerivAt_concave_aux {p Z : ℝ} (hp : 1 < p) (hZ : 0 < Z) :
    HasDerivAt (fun z : ℝ ↦ (1 + z ^ (1 / p)) ^ p) ((Z ^ (-1 / p) + 1) ^ (p - 1)) Z := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hinner : HasDerivAt (fun z : ℝ ↦ 1 + z ^ (1 / p)) ((1 / p) * Z ^ (1 / p - 1)) Z := by
    simpa using (Real.hasDerivAt_rpow_const (p := 1 / p) (Or.inl hZ.ne')).const_add 1
  have h0 : 0 ≤ Z ^ (1 / p) := Real.rpow_nonneg hZ.le _
  have houter := hinner.rpow_const (p := p) (Or.inl (by linarith))
  convert houter using 1
  have hexp : 1 / p - 1 = (-1 / p) * (p - 1) := by field_simp; ring
  have hmul : (1 + Z ^ (1 / p)) * Z ^ (-1 / p) = Z ^ (-1 / p) + 1 := by
    rw [add_mul, one_mul, ← Real.rpow_add hZ, show 1 / p + -1 / p = 0 by ring, Real.rpow_zero]
  calc (Z ^ (-1 / p) + 1) ^ (p - 1)
      = ((1 + Z ^ (1 / p)) * Z ^ (-1 / p)) ^ (p - 1) := by rw [hmul]
    _ = (1 + Z ^ (1 / p)) ^ (p - 1) * (Z ^ (-1 / p)) ^ (p - 1) :=
        Real.mul_rpow (by linarith) (Real.rpow_nonneg hZ.le _)
    _ = (1 + Z ^ (1 / p)) ^ (p - 1) * Z ^ (1 / p - 1) := by rw [← Real.rpow_mul hZ.le, hexp]
    _ = (1 / p * Z ^ (1 / p - 1)) * p * (1 + Z ^ (1 / p)) ^ (p - 1) := by field_simp

/-- Counterexample refuting bijectivity onto `(0, +∞)`: for `1 < p`, the derivative map
`Z ↦ (Z ^ (-1 / p) + 1) ^ (p - 1)` is NOT a bijection from `(0, +∞)` to `(0, +∞)`, since all
its values exceed `1`. -/
theorem erratum_bijection_counterexample {p : ℝ} (hp : 1 < p) :
    ¬ Set.BijOn (fun Z : ℝ ↦ (Z ^ (-1 / p) + 1) ^ (p - 1)) (Set.Ioi 0) (Set.Ioi 0) := by
  intro hbij
  obtain ⟨Z, hZ, hZeq⟩ := hbij.surjOn (zero_lt_one : (1 : ℝ) ∈ Set.Ioi 0)
  have hZpow : 0 < Z ^ (-1 / p) := Real.rpow_pos_of_pos hZ _
  linarith [Real.one_lt_rpow (by linarith : 1 < Z ^ (-1 / p) + 1) (sub_pos.2 hp)]

/-- Repaired derivative bijection: for `1 < p`, `Z ↦ (Z ^ (-1 / p) + 1) ^ (p - 1)` is strictly
antitone on `Set.Ioi 0` and gives a bijection from `Set.Ioi 0` onto `Set.Ioi 1`. -/
theorem deriv_concave_aux_strictAntiOn_and_bijOn {p : ℝ} (hp : 1 < p) :
    StrictAntiOn (fun Z : ℝ ↦ (Z ^ (-1 / p) + 1) ^ (p - 1)) (Set.Ioi 0) ∧
      Set.BijOn (fun Z : ℝ ↦ (Z ^ (-1 / p) + 1) ^ (p - 1)) (Set.Ioi 0) (Set.Ioi 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hneg : -1 / p < 0 := div_neg_of_neg_of_pos (by norm_num) hp0
  have hanti : StrictAntiOn (fun Z : ℝ ↦ (Z ^ (-1 / p) + 1) ^ (p - 1)) (Set.Ioi 0) := by
    intro Z₁ hZ₁ Z₂ hZ₂ hlt
    have hpow : Z₂ ^ (-1 / p) < Z₁ ^ (-1 / p) := Real.rpow_lt_rpow_of_neg hZ₁ hlt hneg
    have hpos : 0 ≤ Z₂ ^ (-1 / p) + 1 := add_nonneg (Real.rpow_nonneg (le_of_lt hZ₂) _) zero_le_one
    exact Real.rpow_lt_rpow hpos (by linarith) hp1
  refine ⟨hanti, ⟨fun Z hZ ↦ ?_, hanti.injOn, fun y hy ↦ ?_⟩⟩
  · have hZpow : 0 < Z ^ (-1 / p) := Real.rpow_pos_of_pos hZ _
    exact Real.one_lt_rpow (by linarith) hp1
  · have hy1 : 1 < y := hy
    have hy0 : 0 ≤ y := zero_le_one.trans hy1.le
    have hy_pow : 1 < y ^ (1 / (p - 1)) := Real.one_lt_rpow hy1 (one_div_pos.2 hp1)
    have hsub_pos : 0 < y ^ (1 / (p - 1)) - 1 := sub_pos.2 hy_pow
    refine ⟨(y ^ (1 / (p - 1)) - 1) ^ (-p), Real.rpow_pos_of_pos hsub_pos _, ?_⟩
    dsimp only
    rw [← Real.rpow_mul hsub_pos.le, show (-p) * (-1 / p) = 1 by field_simp [hp0.ne'],
      Real.rpow_one, sub_add_cancel, ← Real.rpow_mul hy0, one_div_mul_cancel hp1.ne',
      Real.rpow_one]

/-- Concavity of `Z ↦ (1 + Z ^ (1 / p)) ^ p` on `Set.Ici 0` for `1 < p`. -/
theorem concaveOn_one_add_rpow_rpow {p : ℝ} (hp : 1 < p) :
    ConcaveOn ℝ (Set.Ici 0) (fun Z : ℝ ↦ (1 + Z ^ (1 / p)) ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hf_cont : Continuous fun Z : ℝ ↦ (1 + Z ^ (1 / p)) ^ p :=
    (continuous_const.add
      (continuous_id.rpow_const fun _ ↦ Or.inr (one_div_pos.2 hp0).le)).rpow_const
      fun _ ↦ Or.inr hp0.le
  have hf_diff :
      DifferentiableOn ℝ (fun Z : ℝ ↦ (1 + Z ^ (1 / p)) ^ p) (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    exact fun Z hZ ↦ (hasDerivAt_concave_aux hp hZ).differentiableAt.differentiableWithinAt
  have hf_anti : AntitoneOn (deriv fun Z : ℝ ↦ (1 + Z ^ (1 / p)) ^ p) (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    exact (deriv_concave_aux_strictAntiOn_and_bijOn hp).1.antitoneOn.congr fun Z hZ ↦
      (hasDerivAt_concave_aux hp hZ).deriv.symm
  exact hf_anti.concaveOn_of_deriv (convex_Ici 0) hf_cont.continuousOn hf_diff

/-- Young-type shifted power sum inequality: for all `1 < p`, `0 < η`, `0 ≤ X`, `0 ≤ Y`,
`(X + Y) ^ p ≤ (1 + η) * X ^ p + youngShiftFactor p η * Y ^ p`. -/
theorem lemma2_pow_add_le {p η X Y : ℝ} (hp : 1 < p) (hη : 0 < η) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (X + Y) ^ p ≤ (1 + η) * X ^ p + youngShiftFactor p η * Y ^ p := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hη1 : 1 < η + 1 := lt_add_of_pos_left 1 hη
  have hη0 : 0 < η + 1 := zero_lt_one.trans hη1
  set u : ℝ := (η + 1) ^ (1 / (p - 1))
  have hu1 : 1 < u := Real.one_lt_rpow hη1 (one_div_pos.2 hp1)
  have hu0 : 0 < u := zero_lt_one.trans hu1
  set t : ℝ := u⁻¹
  have ht0 : 0 < t := inv_pos.2 hu0
  have ht1 : t < 1 := inv_lt_one_of_one_lt₀ hu1
  have h1t0 : 0 < 1 - t := sub_pos.2 ht1
  have ha0 : 0 ≤ X / t := div_nonneg hX ht0.le
  have hb0 : 0 ≤ Y / (1 - t) := div_nonneg hY h1t0.le
  have hconv := (convexOn_rpow hp.le).2 ha0 hb0 ht0.le h1t0.le (add_sub_cancel t 1)
  have hcomb : t • (X / t) + (1 - t) • (Y / (1 - t)) = X + Y := by
    simp only [smul_eq_mul, mul_div_cancel₀ _ ht0.ne', mul_div_cancel₀ _ h1t0.ne']
  have htp1 : (t ^ (p - 1))⁻¹ = 1 + η := by
    have hup1 : u ^ (p - 1) = η + 1 := by
      dsimp [u]; rw [← Real.rpow_mul hη0.le, one_div_mul_cancel hp1.ne', Real.rpow_one]
    dsimp [t]; rw [Real.inv_rpow hu0.le, hup1, inv_inv, add_comm]
  have hleft : t • (X / t) ^ p = (1 + η) * X ^ p := by
    simp only [smul_eq_mul]
    rw [Real.div_rpow hX ht0.le, rpow_eq_rpow_pred_mul ht0]
    calc t * (X ^ p / (t ^ (p - 1) * t)) = (t ^ (p - 1))⁻¹ * X ^ p := by field_simp [ht0.ne']
      _ = (1 + η) * X ^ p := by rw [htp1]
  have hinv : (1 - t)⁻¹ = u / (u - 1) := by dsimp [t]; field_simp [hu0.ne', (sub_pos.2 hu1).ne']
  have hright : (1 - t) • (Y / (1 - t)) ^ p = youngShiftFactor p η * Y ^ p := by
    simp only [smul_eq_mul]
    rw [Real.div_rpow hY h1t0.le, rpow_eq_rpow_pred_mul h1t0]
    calc (1 - t) * (Y ^ p / ((1 - t) ^ (p - 1) * (1 - t)))
        = (1 - t)⁻¹ ^ (p - 1) * Y ^ p := by rw [Real.inv_rpow h1t0.le]; field_simp [h1t0.ne']
      _ = (u / (u - 1)) ^ (p - 1) * Y ^ p := by rw [hinv]
      _ = youngShiftFactor p η * Y ^ p := by rw [youngShiftFactor_eq_rpow_div hp hη]
  rw [hcomb, hleft, hright] at hconv
  exact hconv

/-- Supremum characterization of `optConvexSlack p η` for `1 < p` and `0 < η`. -/
theorem optConvexSlack_eq_sSup {p η : ℝ} (hp : 1 < p) (hη : 0 < η) :
    optConvexSlack p η =
      sSup ((fun Z : ℝ ↦ -η * Z - 1 - Z + (1 + Z ^ (1 / p)) ^ p) '' Set.Ioi 0) := by
  set g : ℝ → ℝ := fun Z ↦ -η * Z - 1 - Z + (1 + Z ^ (1 / p)) ^ p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  set u : ℝ := (η + 1) ^ (1 / (p - 1))
  have hu1 : 1 < u := Real.one_lt_rpow (lt_add_of_pos_left 1 hη) (one_div_pos.2 hp1)
  have hu_sub0 : 0 < u - 1 := sub_pos.2 hu1
  set Z₀ : ℝ := (u - 1) ^ (-p)
  have hZ₀_pos : 0 < Z₀ := Real.rpow_pos_of_pos hu_sub0 _
  have hS_ne : (g '' Set.Ioi 0).Nonempty := ⟨g Z₀, Z₀, hZ₀_pos, rfl⟩
  have hS_ub : ∀ r ∈ g '' Set.Ioi 0, r ≤ optConvexSlack p η := by
    rintro r ⟨Z, hZ, rfl⟩
    have hZ0 : 0 ≤ (Z : ℝ) := le_of_lt hZ
    have h2 := lemma2_pow_add_le hp hη (Real.rpow_nonneg hZ0 (1 / p)) zero_le_one
    rw [← Real.rpow_mul hZ0, one_div_mul_cancel hp0.ne', Real.rpow_one,
      Real.one_rpow, mul_one, add_comm (Z ^ (1 / p)) 1,
      youngShiftFactor_eq_one_add_optConvexSlack] at h2
    dsimp [g]
    linarith
  have hS_bdd : BddAbove (g '' Set.Ioi 0) := ⟨optConvexSlack p η, hS_ub⟩
  refine le_antisymm ?_ (csSup_le hS_ne hS_ub)
  have hval : g Z₀ = optConvexSlack p η := by
    have hZ₀_1p : Z₀ ^ (1 / p) = 1 / (u - 1) := by
      dsimp [Z₀]
      rw [← Real.rpow_mul hu_sub0.le, neg_mul, mul_one_div_cancel hp0.ne', Real.rpow_neg_one,
        one_div]
    have h1Z₀ : (1 + Z₀ ^ (1 / p)) ^ p = (η + 1) ^ (p / (p - 1)) / (u - 1) ^ p := by
      rw [hZ₀_1p]
      have hsum : 1 + 1 / (u - 1) = u / (u - 1) := by
        field_simp [hu_sub0.ne']
        ring
      rw [hsum, Real.div_rpow (zero_le_one.trans hu1.le) hu_sub0.le]
      congr 1
      dsimp [u]
      rw [← Real.rpow_mul (by linarith), one_div_mul_eq_div]
    have hZ₀_eq : Z₀ = 1 / (u - 1) ^ p := by
      dsimp [Z₀]
      rw [Real.rpow_neg hu_sub0.le, one_div]
    dsimp [g]
    rw [h1Z₀, hZ₀_eq, optConvexSlack_def]
    have hu_def : (η + 1) ^ (1 / (p - 1)) = u := rfl
    rw [hu_def]
    ring
  rw [← hval]
  exact le_csSup hS_bdd ⟨Z₀, hZ₀_pos, rfl⟩

/-- Optimal choice of `η := (b / a + 1) ^ (p - 1) - 1` for `1 < p`, `0 < a`, `0 < b`, satisfying
`0 < η` and `(1 + η) * a ^ p + youngShiftFactor p η * b ^ p = (a + b) ^ p`. -/
theorem optEta_identity {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b) :
    let η : ℝ := (b / a + 1) ^ (p - 1) - 1
    0 < η ∧ (1 + η) * a ^ p + youngShiftFactor p η * b ^ p = (a + b) ^ p := by
  intro η
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hba : 0 < b / a := div_pos hb ha
  have hba1 : 1 < b / a + 1 := lt_add_of_pos_left 1 hba
  have hη1 : 1 < (b / a + 1) ^ (p - 1) := Real.one_lt_rpow hba1 hp1
  have hη : 0 < η := sub_pos.2 hη1
  refine ⟨hη, ?_⟩
  have h1η : 1 + η = (b / a + 1) ^ (p - 1) := by dsimp [η]; ring
  have hη_add1 : η + 1 = (b / a + 1) ^ (p - 1) := by dsimp [η]; ring
  set u : ℝ := (η + 1) ^ (1 / (p - 1))
  have hu : u = b / a + 1 := by
    dsimp [u]
    rw [hη_add1, ← Real.rpow_mul (zero_le_one.trans hba1.le), mul_one_div_cancel hp1.ne',
      Real.rpow_one]
  have hyoung : youngShiftFactor p η = ((a + b) / b) ^ (p - 1) := by
    rw [youngShiftFactor_eq_rpow_div hp hη]
    change (u / (u - 1)) ^ (p - 1) = ((a + b) / b) ^ (p - 1)
    rw [hu]
    congr 1
    field_simp [ha.ne', hb.ne']
    ring
  have h1η' : 1 + η = ((a + b) / a) ^ (p - 1) := by
    rw [h1η]
    congr 1
    field_simp [ha.ne']
    ring
  have hab0 : 0 < a + b := add_pos ha hb
  rw [h1η', hyoung, Real.div_rpow hab0.le ha.le, Real.div_rpow hab0.le hb.le,
    rpow_eq_rpow_pred_mul (p := p) ha, rpow_eq_rpow_pred_mul (p := p) hb,
    rpow_eq_rpow_pred_mul (p := p) hab0]
  field_simp [(Real.rpow_pos_of_pos ha _).ne', (Real.rpow_pos_of_pos hb _).ne']

end ConvexSlack

section BetaEta

variable {E : Type*} [MetricSpace E]

/-- The intermediate potential `β_η` defined by scaling the `p`-Legendre transform of
`(youngShiftFactor p η)⁻¹ * γ` by `youngShiftFactor p η`. -/
def betaEta (p : ℝ) (γ : E → EReal) (η : ℝ) (y : E) : EReal :=
  ((youngShiftFactor p η : ℝ) : EReal) *
    pLegendreTransform p (fun z ↦ ((((youngShiftFactor p η)⁻¹ : ℝ) : EReal) * γ z)) y

theorem betaEta_def (p : ℝ) (γ : E → EReal) (η : ℝ) (y : E) :
    betaEta p γ η y =
      ((youngShiftFactor p η : ℝ) : EReal) *
        pLegendreTransform p (fun z ↦ ((((youngShiftFactor p η)⁻¹ : ℝ) : EReal) * γ z)) y := by
  rw [betaEta]

/-- Infimal representation of `β_η(y)` for `1 < p` and `0 < η`. -/
theorem betaEta_eq_iInf {p η : ℝ} (hp : 1 < p) (hη : 0 < η) (γ : E → EReal) (y : E) :
    betaEta p γ η y =
      ⨅ z : E, ((youngShiftFactor p η * dist z y ^ p : ℝ) : EReal) - γ z := by
  rw [betaEta_def, coe_mul_pLegendreTransform_coe_inv_mul (youngShiftFactor_pos hp hη) γ y]

/-- Upper bound on `β_η(y)` from any point `z : E`. -/
theorem betaEta_le {p η : ℝ} (hp : 1 < p) (hη : 0 < η) (γ : E → EReal) (y z : E) :
    betaEta p γ η y ≤ ((youngShiftFactor p η * dist z y ^ p : ℝ) : EReal) - γ z := by
  rw [betaEta_eq_iInf hp hη]
  exact iInf_le _ z

/-- Dual-feasibility form `β_η(y) + γ(z) ≤ youngShiftFactor p η * d(y, z)^p` for `1 < p` and
`0 < η`. -/
theorem betaEta_add_le {p η : ℝ} (hp : 1 < p) (hη : 0 < η) (γ : E → EReal) (y z : E) :
    betaEta p γ η y + γ z ≤ ((youngShiftFactor p η * dist y z ^ p : ℝ) : EReal) := by
  simpa only [dist_comm] using EReal.add_le_of_le_sub (betaEta_le hp hη γ y z)

private lemma coe_inv_mul_coe_mul_ereal {c : ℝ} (hc : 0 < c) (w : EReal) :
    ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * w) = w := by
  induction w using EReal.rec with
  | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 hc),
      EReal.mul_bot_of_pos (EReal.coe_pos.2 (inv_pos.2 hc))]
  | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.2 hc),
      EReal.mul_top_of_pos (EReal.coe_pos.2 (inv_pos.2 hc))]
  | coe r => norm_cast; field_simp

/-- The rescaled potential `y ↦ (youngShiftFactor p η)⁻¹ * β_η(y)` is `d^p`-concave for `1 < p`
and `0 < η` whenever `γ` avoids `⊤` and is not identically `⊥`. -/
theorem betaEta_rescaled_isDPConcave {p η : ℝ} (hp : 1 < p) (hη : 0 < η)
    {γ : E → EReal} (hγ_top : ∀ z, γ z ≠ ⊤) (hγ_bot : ∃ z₀, γ z₀ ≠ ⊥) :
    IsDPConcave p (fun y ↦ ((((youngShiftFactor p η)⁻¹ : ℝ) : EReal) * betaEta p γ η y)) := by
  have hc : 0 < youngShiftFactor p η := youngShiftFactor_pos hp hη
  have hcinv : 0 < (youngShiftFactor p η)⁻¹ := inv_pos.2 hc
  have heq : (fun y ↦ ((((youngShiftFactor p η)⁻¹ : ℝ) : EReal) * betaEta p γ η y)) =
      pLegendreTransform p (fun z ↦ ((((youngShiftFactor p η)⁻¹ : ℝ) : EReal) * γ z)) := by
    ext y
    rw [betaEta_def, coe_inv_mul_coe_mul_ereal hc]
  rw [heq]
  refine isDPConcave_pLegendreTransform p (fun z ↦ ?_) ?_
  · induction hz : γ z using EReal.rec with
    | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 hcinv)]; simp
    | top => exact absurd hz (hγ_top z)
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
  · obtain ⟨z₀, hz₀⟩ := hγ_bot
    refine ⟨z₀, ?_⟩
    induction hz : γ z₀ using EReal.rec with
    | bot => exact absurd hz hz₀
    | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.2 hcinv)]; simp
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _

private lemma exists_witness_of_betaEta_lt {p η : ℝ} (hp : 1 < p) (hη : 0 < η)
    {γ : E → EReal} (hγ_top : ∀ z, γ z ≠ ⊤) {y : E} {B : ℝ}
    (hlt : betaEta p γ η y < (B : EReal)) :
    ∃ z : E, γ z ≠ ⊥ ∧ γ z ≠ ⊤ ∧
      youngShiftFactor p η * dist z y ^ p - (γ z).toReal < B := by
  rw [betaEta_eq_iInf hp hη, iInf_lt_iff] at hlt
  obtain ⟨z, hz⟩ := hlt
  have hz_bot : γ z ≠ ⊥ := by
    intro hbot
    rw [hbot, EReal.sub_bot (EReal.coe_ne_bot _)] at hz
    exact not_top_lt hz
  have hz_top : γ z ≠ ⊤ := hγ_top z
  refine ⟨z, hz_bot, hz_top, ?_⟩
  have hcoe : ((γ z).toReal : EReal) = γ z := EReal.coe_toReal hz_top hz_bot
  rw [← hcoe, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hz
  exact hz

/-- Pointwise potential difference bound for `1 < p` and `0 < η`: whenever
`α ≤ pLegendreTransform p γ`, `α x - β_η(y) ≤ (1 + η) * d(x, y)^p` for all `x, y : E`. -/
theorem lemma3_potential_bound {p η : ℝ} (hp : 1 < p) (hη : 0 < η)
    {α γ : E → EReal} (hαγ : α ≤ pLegendreTransform p γ) (x y : E) :
    α x - betaEta p γ η y ≤ (((1 + η) * dist x y ^ p : ℝ) : EReal) := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
  by_cases hx_bot : α x = ⊥
  · rw [hx_bot, EReal.bot_sub]
    exact bot_le
  by_cases hx_top : α x = ⊤
  · have hγ_all_bot : ∀ z : E, γ z = ⊥ := by
      intro z
      by_contra hne
      have hle : (⊤ : EReal) ≤ ((dist z x ^ p : ℝ) : EReal) - γ z :=
        hx_top ▸ (hαγ x).trans (pLegendreTransform_le p γ z x)
      induction hz : γ z using EReal.rec with
      | bot => exact hne hz
      | top => rw [hz, EReal.sub_top] at hle; exact absurd hle (by simp)
      | coe g => rw [hz, ← EReal.coe_sub] at hle; exact not_le_of_gt (EReal.coe_lt_top _) hle
    have hβ_top : betaEta p γ η y = ⊤ := by
      rw [betaEta_eq_iInf hp hη]
      refine eq_top_iff.2 (le_iInf fun z ↦ ?_)
      rw [hγ_all_bot z, EReal.sub_bot (EReal.coe_ne_bot _)]
    rw [hx_top, hβ_top, EReal.sub_top]
    exact bot_le
  have ha_coe : ((α x).toReal : EReal) = α x := EReal.coe_toReal hx_top hx_bot
  have hγ_top : ∀ z : E, γ z ≠ ⊤ := by
    intro z hz
    have hle := (hαγ x).trans (pLegendreTransform_le p γ z x)
    rw [hz, EReal.sub_top, le_bot_iff] at hle
    exact hx_bot hle
  by_cases hβ_top : betaEta p γ η y = ⊤
  · rw [hβ_top, EReal.sub_top]
    exact bot_le
  have htri_bound : ∀ z : E, γ z ≠ ⊥ →
      (α x).toReal - (youngShiftFactor p η * dist z y ^ p - (γ z).toReal) ≤
        (1 + η) * dist x y ^ p := by
    intro z hz_bot
    have ha_le : (α x).toReal ≤ dist x z ^ p - (γ z).toReal := by
      have h1 : α x ≤ ((dist x z ^ p : ℝ) : EReal) - γ z := by
        simpa only [dist_comm] using (hαγ x).trans (pLegendreTransform_le p γ z x)
      rw [← ha_coe, ← EReal.coe_toReal (hγ_top z) hz_bot, ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at h1
      exact h1
    have hd_tri : dist x z ^ p ≤ (dist x y + dist z y) ^ p :=
      dist_comm z y ▸ Real.rpow_le_rpow dist_nonneg (dist_triangle x y z) hp0
    have hlem2 := lemma2_pow_add_le hp hη (dist_nonneg (x := x) (y := y))
      (dist_nonneg (x := z) (y := y))
    linarith
  by_cases hβ_bot : betaEta p γ η y = ⊥
  · exfalso
    have hlt : betaEta p γ η y < (((α x).toReal - (1 + η) * dist x y ^ p - 1 : ℝ) : EReal) :=
      hβ_bot ▸ EReal.bot_lt_coe _
    obtain ⟨z, hz_bot, _, hz_lt⟩ := exists_witness_of_betaEta_lt hp hη hγ_top hlt
    linarith [htri_bound z hz_bot]
  have hb_coe : ((betaEta p γ η y).toReal : EReal) = betaEta p γ η y :=
    EReal.coe_toReal hβ_top hβ_bot
  rw [← ha_coe, ← hb_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff, le_iff_forall_pos_lt_add]
  intro ε hε
  have hlt : betaEta p γ η y < (((betaEta p γ η y).toReal + ε : ℝ) : EReal) := by
    nth_rw 1 [← hb_coe]
    rw [EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨zε, hzε_bot, _, hzε_lt⟩ := exists_witness_of_betaEta_lt hp hη hγ_top hlt
  linarith [htri_bound zε hzε_bot]

/-- Additive dual-feasibility form of the potential bound for `1 < p` and `0 < η`:
`α x + (-β_η(y)) ≤ (1 + η) * d(x, y)^p`. -/
theorem lemma3_potential_add_bound {p η : ℝ} (hp : 1 < p) (hη : 0 < η)
    {α γ : E → EReal} (hαγ : α ≤ pLegendreTransform p γ) (x y : E) :
    α x + (-betaEta p γ η y) ≤ (((1 + η) * dist x y ^ p : ℝ) : EReal) :=
  sub_eq_add_neg (α x) _ ▸ lemma3_potential_bound hp hη hαγ x y

/-- Finiteness of `β_η(y)` for every `y : E` under non-degeneracy of `(α, γ)`. -/
theorem betaEta_finite {p η : ℝ} (hp : 1 < p) (hη : 0 < η)
    {α γ : E → EReal} (hαγ : α ≤ pLegendreTransform p γ)
    (hα_top : ∀ x, α x ≠ ⊤) (hα_bot : ∃ x₀, α x₀ ≠ ⊥)
    (hγ_top : ∀ z, γ z ≠ ⊤) (hγ_bot : ∃ z₀, γ z₀ ≠ ⊥) :
    ∀ y : E, betaEta p γ η y ≠ ⊥ ∧ betaEta p γ η y ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hα_bot
  obtain ⟨z₀, hz₀⟩ := hγ_bot
  intro y
  refine ⟨?_, ?_⟩
  · intro hbot
    have h3 := lemma3_potential_bound hp hη hαγ x₀ y
    rw [hbot, ← EReal.coe_toReal (hα_top x₀) hx₀, EReal.coe_sub_bot] at h3
    exact not_le_of_gt (EReal.coe_lt_top _) h3
  · intro htop
    have hle := betaEta_le hp hη γ y z₀
    rw [htop, ← EReal.coe_toReal (hγ_top z₀) hz₀, ← EReal.coe_sub] at hle
    exact not_le_of_gt (EReal.coe_lt_top _) hle

end BetaEta

section BetaEtaMeasurable

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Borel measurability of `β_η` for `0 ≤ p`. -/
theorem measurable_betaEta {p η : ℝ} (hp : 0 ≤ p) (γ : E → EReal) :
    Measurable (betaEta p γ η) := by
  have hfun : betaEta p γ η = fun y ↦ ((youngShiftFactor p η : ℝ) : EReal) *
      pLegendreTransform p (fun z ↦ ((((youngShiftFactor p η)⁻¹ : ℝ) : EReal) * γ z)) y :=
    funext (betaEta_def p γ η)
  rw [hfun]
  exact measurable_const.mul (measurable_pLegendreTransform hp _)

end BetaEtaMeasurable

section BetaEtaIntegrable

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Integrability `β_η ∈ L¹(m)` for `m ∈ 𝒫_p(E)`, `1 < p`, and `0 < η`, proved by sandwiching
`(betaEta p γ η y).toReal` between the lower bound from `α x₀` and the upper bound from `γ z₀`.
-/
theorem betaEta_integrable {p η : ℝ} (hp : 1 < p) (hη : 0 < η)
    (m : ProbabilityMeasure E)
    (hm : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (m : Measure E))
    {α γ : E → EReal} (hαγ : α ≤ pLegendreTransform p γ)
    (hα_top : ∀ x, α x ≠ ⊤) (hα_bot : ∃ x₀, α x₀ ≠ ⊥)
    (hγ_top : ∀ z, γ z ≠ ⊤) (hγ_bot : ∃ z₀, γ z₀ ≠ ⊥) :
    Integrable (fun y ↦ (betaEta p γ η y).toReal) (m : Measure E) := by
  obtain ⟨x₀, hx₀⟩ := hα_bot
  obtain ⟨z₀, hz₀⟩ := hγ_bot
  have hfin := betaEta_finite hp hη hαγ hα_top ⟨x₀, hx₀⟩ hγ_top ⟨z₀, hz₀⟩
  have : Nonempty E := ⟨x₀⟩
  have hint_m := (hasFiniteMoment_iff_forall_integrable_dist_rpow (zero_lt_one.trans hp)).1 hm
  set c : ℝ := youngShiftFactor p η
  have hdom : Integrable (fun y ↦
      |(α x₀).toReal| + (1 + η) * dist x₀ y ^ p +
        c * dist z₀ y ^ p + |(γ z₀).toReal|) (m : Measure E) :=
    (((integrable_const _).add ((hint_m x₀).const_mul _)).add
      ((hint_m z₀).const_mul _)).add (integrable_const _)
  refine hdom.mono'
    (measurable_betaEta (zero_lt_one.trans hp).le γ).ereal_toReal.aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  have hlow : (α x₀).toReal - (1 + η) * dist x₀ y ^ p ≤ (betaEta p γ η y).toReal := by
    have h3 := lemma3_potential_bound hp hη hαγ x₀ y
    rw [← EReal.coe_toReal (hα_top x₀) hx₀, ← EReal.coe_toReal (hfin y).2 (hfin y).1,
      ← EReal.coe_sub, EReal.coe_le_coe_iff] at h3
    linarith
  have hup : (betaEta p γ η y).toReal ≤ c * dist z₀ y ^ p - (γ z₀).toReal := by
    have hle := betaEta_le hp hη γ y z₀
    rw [← EReal.coe_toReal (hfin y).2 (hfin y).1, ← EReal.coe_toReal (hγ_top z₀) hz₀,
      ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
    exact hle
  rw [Real.norm_eq_abs, abs_le]
  have h1 : 0 ≤ (1 + η) * dist x₀ y ^ p := mul_nonneg (by linarith) (Real.rpow_nonneg dist_nonneg _)
  have h2 : 0 ≤ c * dist z₀ y ^ p :=
    mul_nonneg (youngShiftFactor_pos hp hη).le (Real.rpow_nonneg dist_nonneg _)
  constructor
  · linarith [neg_abs_le ((α x₀).toReal), abs_nonneg ((γ z₀).toReal)]
  · linarith [le_abs_self (-(γ z₀).toReal), abs_neg ((γ z₀).toReal),
      abs_nonneg ((α x₀).toReal)]

end BetaEtaIntegrable

section GeneralTriangle

variable {E : Type*} [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

private lemma coe_mul_add_ereal {c : ℝ} (hc : 0 < c) {u v : EReal}
    (hu : u ≠ ⊤) (hv : v ≠ ⊤) :
    (c : EReal) * (u + v) = (c : EReal) * u + (c : EReal) * v := by
  induction u using EReal.rec with
  | bot =>
    rw [EReal.bot_add _, EReal.mul_bot_of_pos (EReal.coe_pos.2 hc), EReal.bot_add]
  | top => exact absurd rfl hu
  | coe r =>
    induction v using EReal.rec with
    | bot => rw [EReal.add_bot _, EReal.mul_bot_of_pos (EReal.coe_pos.2 hc), EReal.add_bot]
    | top => exact absurd rfl hv
    | coe s => norm_cast; ring

private lemma toReal_coe_mul_of_pos {c : ℝ} (hc : 0 < c) (w : EReal) :
    ((c : EReal) * w).toReal = c * w.toReal := by
  induction w using EReal.rec with
  | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 hc)]; simp
  | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.2 hc)]; simp
  | coe r => norm_cast

private lemma coe_mul_ne_top_of_pos {c : ℝ} (hc : 0 < c) {w : EReal} (hw : w ≠ ⊤) :
    (c : EReal) * w ≠ ⊤ := by
  induction w using EReal.rec with
  | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 hc)]; simp
  | top => exact absurd rfl hw
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _

private lemma coe_mul_ne_bot_of_pos {c : ℝ} (hc : 0 < c) {w : EReal} (hw : w ≠ ⊥) :
    (c : EReal) * w ≠ ⊥ := by
  induction w using EReal.rec with
  | bot => exact absurd rfl hw
  | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.2 hc)]; simp
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _

/-- Weighted `p`-Wasserstein bound for `1 < p`, `0 < η`, and `l, m, n ∈ 𝒫_p(E)`:
`W_p(l, n)^p ≤ (1 + η) * W_p(l, m)^p + youngShiftFactor p η * W_p(m, n)^p`. -/
theorem wassersteinDist_rpow_le_eta {p η : ℝ} (hp : 1 < p) (hη : 0 < η)
    (l m n : ProbabilityMeasure E)
    (hl : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (l : Measure E))
    (hm : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (m : Measure E))
    (hn : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (n : Measure E)) :
    wassersteinDist p (l : Measure E) (n : Measure E) ^ p ≤
      (1 + η) * wassersteinDist p (l : Measure E) (m : Measure E) ^ p +
        youngShiftFactor p η * wassersteinDist p (m : Measure E) (n : Measure E) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨α, γ, _, _, _, hα_eq, hα_top, hγ_top, hα_bot, hγ_bot, hα_int, hγ_int, hWln⟩ :=
    exists_optimal_kantorovich_potentials hp0 l n hl hn
  obtain ⟨x₀, hx₀⟩ := hα_bot.exists
  obtain ⟨z₀, hz₀⟩ := hγ_bot.exists
  have hβ_fin := betaEta_finite hp hη hα_eq.le hα_top ⟨x₀, hx₀⟩ hγ_top ⟨z₀, hz₀⟩
  have hβ_int := betaEta_integrable hp hη m hm hα_eq.le hα_top ⟨x₀, hx₀⟩ hγ_top ⟨z₀, hz₀⟩
  have h1η : 0 < 1 + η := by linarith
  have h1η_inv : 0 < (1 + η)⁻¹ := inv_pos.2 h1η
  have hβ_neg_top : ∀ y : E, -betaEta p γ η y ≠ ⊤ := fun y ↦ by
    simp [EReal.neg_eq_top_iff, (hβ_fin y).1]
  have hβ_neg_bot : ∀ y : E, -betaEta p γ η y ≠ ⊥ := fun y ↦ by
    simp [EReal.neg_eq_bot_iff, (hβ_fin y).2]
  have hscale : ∀ {c : ℝ} (hc : 0 < c) {u v : EReal} {d : ℝ},
      u ≠ ⊤ → v ≠ ⊤ → u + v ≤ ((c * d : ℝ) : EReal) →
      ((c⁻¹ : ℝ) : EReal) * u + ((c⁻¹ : ℝ) : EReal) * v ≤ (d : EReal) := by
    intro c hc u v d hu hv huv
    have hcinv := inv_pos.2 hc
    rw [← coe_mul_add_ereal hcinv hu hv]
    refine (mul_le_mul_of_nonneg_left huv (EReal.coe_pos.2 hcinv).le).trans_eq ?_
    norm_cast
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have hWlm := kantorovichDualValue_ereal_le_wassersteinDist_rpow hp0 hl hm
    (a := fun x ↦ (((1 + η)⁻¹ : ℝ) : EReal) * α x)
    (b := fun y ↦ (((1 + η)⁻¹ : ℝ) : EReal) * (-betaEta p γ η y))
    (fun x ↦ coe_mul_ne_top_of_pos h1η_inv (hα_top x))
    (fun y ↦ coe_mul_ne_top_of_pos h1η_inv (hβ_neg_top y))
    (hα_bot.mono fun x hx ↦ coe_mul_ne_bot_of_pos h1η_inv hx)
    (.of_forall fun y ↦ coe_mul_ne_bot_of_pos h1η_inv (hβ_neg_bot y))
    (by simpa only [toReal_coe_mul_of_pos h1η_inv] using hα_int.const_mul (1 + η)⁻¹)
    (by simpa only [toReal_coe_mul_of_pos h1η_inv, EReal.toReal_neg_eq, Pi.neg_apply] using
      hβ_int.neg.const_mul (1 + η)⁻¹)
    (fun x y ↦ hscale h1η (hα_top x) (hβ_neg_top y)
      (lemma3_potential_add_bound hp hη hα_eq.le x y))
  simp only [toReal_coe_mul_of_pos h1η_inv, EReal.toReal_neg_eq, integral_const_mul,
    integral_neg] at hWlm
  have hc : 0 < youngShiftFactor p η := youngShiftFactor_pos hp hη
  have hc_inv : 0 < (youngShiftFactor p η)⁻¹ := inv_pos.2 hc
  have hWmn := kantorovichDualValue_ereal_le_wassersteinDist_rpow hp0 hm hn
    (a := fun y ↦ (((youngShiftFactor p η)⁻¹ : ℝ) : EReal) * betaEta p γ η y)
    (b := fun z ↦ (((youngShiftFactor p η)⁻¹ : ℝ) : EReal) * γ z)
    (fun y ↦ coe_mul_ne_top_of_pos hc_inv (hβ_fin y).2)
    (fun z ↦ coe_mul_ne_top_of_pos hc_inv (hγ_top z))
    (.of_forall fun y ↦ coe_mul_ne_bot_of_pos hc_inv (hβ_fin y).1)
    (hγ_bot.mono fun z hz ↦ coe_mul_ne_bot_of_pos hc_inv hz)
    (by simpa only [toReal_coe_mul_of_pos hc_inv] using hβ_int.const_mul (youngShiftFactor p η)⁻¹)
    (by simpa only [toReal_coe_mul_of_pos hc_inv] using hγ_int.const_mul (youngShiftFactor p η)⁻¹)
    (fun y z ↦ hscale hc (hβ_fin y).2 (hγ_top z) (betaEta_add_le hp hη γ y z))
  simp only [toReal_coe_mul_of_pos hc_inv, integral_const_mul] at hWmn
  have h1 : ∫ x, (α x).toReal ∂(l : Measure E) - ∫ y, (betaEta p γ η y).toReal ∂(m : Measure E) ≤
      (1 + η) * wassersteinDist p (l : Measure E) (m : Measure E) ^ p := by
    have hmul := mul_le_mul_of_nonneg_left hWlm h1η.le
    linarith [show (1 + η) * ((1 + η)⁻¹ * ∫ x, (α x).toReal ∂(l : Measure E) +
      (1 + η)⁻¹ * -∫ y, (betaEta p γ η y).toReal ∂(m : Measure E)) =
      ∫ x, (α x).toReal ∂(l : Measure E) - ∫ y, (betaEta p γ η y).toReal ∂(m : Measure E) by
      field_simp [h1η.ne']; ring]
  have h2 : ∫ y, (betaEta p γ η y).toReal ∂(m : Measure E) + ∫ z, (γ z).toReal ∂(n : Measure E) ≤
      youngShiftFactor p η * wassersteinDist p (m : Measure E) (n : Measure E) ^ p := by
    have hmul := mul_le_mul_of_nonneg_left hWmn hc.le
    linarith [show youngShiftFactor p η * ((youngShiftFactor p η)⁻¹ *
      ∫ y, (betaEta p γ η y).toReal ∂(m : Measure E) +
      (youngShiftFactor p η)⁻¹ * ∫ z, (γ z).toReal ∂(n : Measure E)) =
      ∫ y, (betaEta p γ η y).toReal ∂(m : Measure E) + ∫ z, (γ z).toReal ∂(n : Measure E) by
      field_simp [hc.ne']]
  linarith [hWln]

/-- **Triangle inequality for `W₁`** via Kantorovich–Rubinstein duality
(`wassersteinDist_one_eq_sSup_lipschitz` and
`TauCeti.HasFiniteMoment.integrable_of_lipschitzWith`). -/
theorem wassersteinDist_one_triangle
    (l m n : ProbabilityMeasure E)
    (hl : TauCeti.HasFiniteMoment 1 (l : Measure E))
    (hm : TauCeti.HasFiniteMoment 1 (m : Measure E))
    (hn : TauCeti.HasFiniteMoment 1 (n : Measure E)) :
    wassersteinDist 1 (l : Measure E) (n : Measure E) ≤
      wassersteinDist 1 (l : Measure E) (m : Measure E) +
        wassersteinDist 1 (m : Measure E) (n : Measure E) := by
  let S : ProbabilityMeasure E → ProbabilityMeasure E → Set ℝ := fun μ ν ↦
    {r : ℝ | ∃ φ : E → ℝ, LipschitzWith 1 φ ∧
      r = |∫ z, φ z ∂(μ : Measure E) - ∫ z, φ z ∂(ν : Measure E)|}
  have hbdd : ∀ μ ν : ProbabilityMeasure E,
      TauCeti.HasFiniteMoment 1 (μ : Measure E) →
      TauCeti.HasFiniteMoment 1 (ν : Measure E) →
      BddAbove (S μ ν) := by
    intro μ ν hμ hν
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (μ : Measure E)
    have hdist_lip : LipschitzWith 1 (fun x : E ↦ dist x x₀) := LipschitzWith.dist_left x₀
    have hdμ : Integrable (fun x : E ↦ dist x x₀) (μ : Measure E) :=
      hμ.integrable_of_lipschitzWith hdist_lip
    have hdν : Integrable (fun y : E ↦ dist y x₀) (ν : Measure E) :=
      hν.integrable_of_lipschitzWith hdist_lip
    refine ⟨∫ x, dist x x₀ ∂(μ : Measure E) + ∫ y, dist y x₀ ∂(ν : Measure E), ?_⟩
    rintro r ⟨φ, hφ, rfl⟩
    have hφμ := hμ.integrable_of_lipschitzWith hφ
    have hφν := hν.integrable_of_lipschitzWith hφ
    have hshift : ∫ z, φ z ∂(μ : Measure E) - ∫ z, φ z ∂(ν : Measure E) =
        ∫ z, (φ z - φ x₀) ∂(μ : Measure E) - ∫ z, (φ z - φ x₀) ∂(ν : Measure E) := by
      rw [integral_sub hφμ (integrable_const _), integral_sub hφν (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul, sub_sub_sub_cancel_right]
    have hbound : ∀ (ρ : ProbabilityMeasure E),
        Integrable (fun z ↦ dist z x₀) (ρ : Measure E) →
        Integrable φ (ρ : Measure E) →
        |∫ z, (φ z - φ x₀) ∂(ρ : Measure E)| ≤ ∫ z, dist z x₀ ∂(ρ : Measure E) := by
      intro ρ hdρ hφρ
      refine (abs_integral_le_integral_abs).trans
        (integral_mono (hφρ.sub (integrable_const _)).abs hdρ fun z ↦ ?_)
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hφ.dist_le_mul z x₀
    rw [hshift]
    exact (abs_sub _ _).trans (add_le_add (hbound μ hdμ hφμ) (hbound ν hdν hφν))
  rw [wassersteinDist_one_eq_sSup_lipschitz l n hl hn]
  refine csSup_le ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩ ?_
  rintro r ⟨φ, hφ, rfl⟩
  have htri : |∫ z, φ z ∂(l : Measure E) - ∫ z, φ z ∂(n : Measure E)| ≤
      |∫ z, φ z ∂(l : Measure E) - ∫ z, φ z ∂(m : Measure E)| +
        |∫ z, φ z ∂(m : Measure E) - ∫ z, φ z ∂(n : Measure E)| := by
    rw [show ∫ z, φ z ∂(l : Measure E) - ∫ z, φ z ∂(n : Measure E) =
        (∫ z, φ z ∂(l : Measure E) - ∫ z, φ z ∂(m : Measure E)) +
          (∫ z, φ z ∂(m : Measure E) - ∫ z, φ z ∂(n : Measure E)) by ring]
    exact abs_add_le _ _
  have h1 : |∫ z, φ z ∂(l : Measure E) - ∫ z, φ z ∂(m : Measure E)| ≤
      wassersteinDist 1 (l : Measure E) (m : Measure E) := by
    rw [wassersteinDist_one_eq_sSup_lipschitz l m hl hm]
    exact le_csSup (hbdd l m hl hm) ⟨φ, hφ, rfl⟩
  have h2 : |∫ z, φ z ∂(m : Measure E) - ∫ z, φ z ∂(n : Measure E)| ≤
      wassersteinDist 1 (m : Measure E) (n : Measure E) := by
    rw [wassersteinDist_one_eq_sSup_lipschitz m n hm hn]
    exact le_csSup (hbdd m n hm hn) ⟨φ, hφ, rfl⟩
  exact htri.trans (add_le_add h1 h2)

/-- **Duality-based triangle inequality for `W_p`** on `𝒫_p(E)` for all `1 ≤ p < ∞`, covering
`p = 1` via Kantorovich–Rubinstein duality and all `1 < p` via `wassersteinDist_rpow_le_eta` and
`optEta_identity`. -/
theorem wassersteinDist_triangle {p : ℝ} (hp : 1 ≤ p)
    (l m n : ProbabilityMeasure E)
    (hl : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (l : Measure E))
    (hm : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (m : Measure E))
    (hn : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (n : Measure E)) :
    wassersteinDist p (l : Measure E) (n : Measure E) ≤
      wassersteinDist p (l : Measure E) (m : Measure E) +
        wassersteinDist p (m : Measure E) (n : Measure E) := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · rw [ENNReal.ofReal_one] at hl hm hn
    exact wassersteinDist_one_triangle l m n hl hm hn
  by_cases hlm : l = m
  · subst hlm
    simp only [wassersteinDist_self, zero_add, le_refl]
  by_cases hmn : m = n
  · subst hmn
    simp only [wassersteinDist_self, add_zero, le_refl]
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have ha : 0 < wassersteinDist p (l : Measure E) (m : Measure E) :=
    wassersteinDist_pos_of_ne hp0 hl hm hlm
  have hb : 0 < wassersteinDist p (m : Measure E) (n : Measure E) :=
    wassersteinDist_pos_of_ne hp0 hm hn hmn
  obtain ⟨hη_pos, hη_eq⟩ := optEta_identity hp1 ha hb
  have hineq := wassersteinDist_rpow_le_eta hp1 hη_pos l m n hl hm hn
  rw [hη_eq] at hineq
  exact (Real.rpow_le_rpow_iff (wassersteinDist_nonneg p _ _)
    (add_nonneg ha.le hb.le) hp0).1 hineq

end GeneralTriangle

section ErratumCounterexample

private lemma hasSum_dyadicWeight :
    HasSum (fun k : ℕ ↦ (5 / 6 : ℝ) * (1 / 6 : ℝ) ^ k) 1 := by
  have hmul := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 6 : ℝ) < 1)).mul_left
    (5 / 6 : ℝ)
  convert hmul using 1
  norm_num

/-- Dyadic probability measure on `ℝ` with finite second moment (`∫ |x|² dμ = 5 / 2`) but
infinite third moment (`∫ |x|³ dμ = ∞`), showing `𝒫_2(ℝ)` does not embed into `𝒫_3(ℝ)`. -/
def dyadicBadMeasure : ProbabilityMeasure ℝ :=
  ⟨Measure.sum fun k : ℕ ↦
    ENNReal.ofReal ((5 / 6 : ℝ) * (1 / 6 : ℝ) ^ k) • Measure.dirac ((2 : ℝ) ^ k),
    HasSum.isProbabilityMeasure_sum_dirac (fun _ ↦ by positivity) hasSum_dyadicWeight⟩

private lemma lintegral_edist_rpow_dyadicBadMeasure (p : ℝ) (hp : 0 ≤ p) :
    ∫⁻ x, edist (0 : ℝ) x ^ p ∂(dyadicBadMeasure : Measure ℝ) =
      ∑' k : ℕ, ENNReal.ofReal ((5 / 6 : ℝ) * (1 / 6 : ℝ) ^ k) *
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) := by
  change ∫⁻ x, edist (0 : ℝ) x ^ p ∂(Measure.sum fun k : ℕ ↦
    ENNReal.ofReal ((5 / 6 : ℝ) * (1 / 6 : ℝ) ^ k) • Measure.dirac ((2 : ℝ) ^ k)) = _
  rw [lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_edist_right.pow_const p), smul_eq_mul]
  have hnonneg : 0 ≤ (2 : ℝ) ^ k := by positivity
  rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnonneg,
    ENNReal.ofReal_rpow_of_nonneg hnonneg hp]

/-- `dyadicBadMeasure` lies in `𝒫_2(ℝ)`. -/
theorem hasFiniteMoment_two_dyadicBadMeasure :
    TauCeti.HasFiniteMoment (ENNReal.ofReal 2) (dyadicBadMeasure : Measure ℝ) := by
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
    (ENNReal.ofReal_pos.2 zero_lt_two).ne' ENNReal.ofReal_ne_top (0 : ℝ),
    ENNReal.toReal_ofReal zero_le_two, lintegral_edist_rpow_dyadicBadMeasure 2 zero_le_two]
  have hterm : (fun k : ℕ ↦ ENNReal.ofReal ((5 / 6 : ℝ) * (1 / 6 : ℝ) ^ k) *
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ (2 : ℝ))) =
      fun k : ℕ ↦ ENNReal.ofReal ((5 / 6 : ℝ) * (2 / 3 : ℝ) ^ k) := by
    ext k
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_two, show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num, mul_assoc, ← mul_pow]
    norm_num
  have hgeom : HasSum (fun k : ℕ ↦ (5 / 6 : ℝ) * (2 / 3 : ℝ) ^ k)
      ((5 / 6 : ℝ) * (1 - 2 / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (5 / 6 : ℝ)
  rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom.summable]
  exact ENNReal.ofReal_ne_top

/-- `dyadicBadMeasure` does not lie in `𝒫_3(ℝ)`. -/
theorem not_hasFiniteMoment_three_dyadicBadMeasure :
    ¬ TauCeti.HasFiniteMoment (ENNReal.ofReal 3) (dyadicBadMeasure : Measure ℝ) := by
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
    (ENNReal.ofReal_pos.2 (by norm_num)).ne' ENNReal.ofReal_ne_top (0 : ℝ),
    ENNReal.toReal_ofReal (by norm_num),
    lintegral_edist_rpow_dyadicBadMeasure 3 (by norm_num), not_not]
  have hlb : ∀ k : ℕ, ENNReal.ofReal (5 / 6 : ℝ) ≤
      ENNReal.ofReal ((5 / 6 : ℝ) * (1 / 6 : ℝ) ^ k) *
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ (3 : ℝ)) := by
    intro k
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : ((2 : ℝ) ^ k) ^ (3 : ℝ) = (8 : ℝ) ^ k := by
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_comm k 3,
        pow_mul]; norm_num
    rw [hpow, mul_assoc, ← mul_pow]
    have hratio : (1 : ℝ) ≤ ((1 / 6 : ℝ) * 8) ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  exact top_le_iff.1 <|
    (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.2 (by norm_num)).ne').symm.trans_le
      (tsum_le_tsum hlb)

/-- Counterexample showing `𝒫_2` moments do not suffice when `p > 2` (here `p = 3`): the
extended `ℝ≥0∞`-valued distance `TauCeti.wassersteinEDist` equals `⊤` (violating finiteness),
and the real-valued `wassersteinDist` violates the triangle inequality. -/
theorem erratum_triangle_p2_counterexample :
    ∃ (p : ℝ) (l m n : ProbabilityMeasure ℝ),
      1 ≤ p ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal 2) (l : Measure ℝ) ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal 2) (m : Measure ℝ) ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal 2) (n : Measure ℝ) ∧
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (l : Measure ℝ) (m : Measure ℝ) = ⊤ ∧
      ¬ (wassersteinDist p (l : Measure ℝ) (n : Measure ℝ) ≤
        wassersteinDist p (l : Measure ℝ) (m : Measure ℝ) +
          wassersteinDist p (m : Measure ℝ) (n : Measure ℝ)) := by
  let l : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
  let m : ProbabilityMeasure ℝ := dyadicBadMeasure
  let n : ProbabilityMeasure ℝ := ⟨Measure.dirac 1, Measure.dirac.isProbabilityMeasure⟩
  have hlm_top :
      TauCeti.wassersteinEDist (ENNReal.ofReal 3) (l : Measure ℝ) (m : Measure ℝ) = ⊤ := by
    by_contra hne
    exact not_hasFiniteMoment_three_dyadicBadMeasure
      ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist (0 : ℝ)
        (m : Measure ℝ)).2 hne)
  have hmn_top :
      TauCeti.wassersteinEDist (ENNReal.ofReal 3) (m : Measure ℝ) (n : Measure ℝ) = ⊤ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    by_contra hne
    exact not_hasFiniteMoment_three_dyadicBadMeasure
      ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist (1 : ℝ)
        (m : Measure ℝ)).2 hne)
  refine ⟨3, l, m, n, by norm_num, TauCeti.hasFiniteMoment_dirac _ _,
    hasFiniteMoment_two_dyadicBadMeasure, TauCeti.hasFiniteMoment_dirac _ _, hlm_top, ?_⟩
  have hlm_zero : wassersteinDist 3 (l : Measure ℝ) (m : Measure ℝ) = 0 := by
    rw [wassersteinDist_def, hlm_top, ENNReal.toReal_top]
  have hmn_zero : wassersteinDist 3 (m : Measure ℝ) (n : Measure ℝ) = 0 := by
    rw [wassersteinDist_def, hmn_top, ENNReal.toReal_top]
  have hln_one : wassersteinDist 3 (l : Measure ℝ) (n : Measure ℝ) = 1 := by
    rw [wassersteinDist_def]
    change (TauCeti.wassersteinEDist (ENNReal.ofReal 3) (Measure.dirac (0 : ℝ))
      (Measure.dirac (1 : ℝ))).toReal = 1
    rw [TauCeti.wassersteinEDist_dirac_dirac (ENNReal.ofReal_pos.2 (by norm_num)).ne']
    simp [edist_dist]
  rw [hlm_zero, hmn_zero, hln_one]
  norm_num

end ErratumCounterexample

end Papers.arxiv_2308_03133

end

end
