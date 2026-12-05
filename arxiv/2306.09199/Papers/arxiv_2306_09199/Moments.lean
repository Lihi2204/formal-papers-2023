module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Federica Ferrarese, Claudia
   Totzeck, "Kinetic based optimization enhanced by genetic dynamics", arXiv:2306.09199 (v1),
   https://arxiv.org/abs/2306.09199v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09199.MeanField
public import Papers.arxiv_2306_09199.VarianceDecomposition
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Moment Estimates and Exponential Concentration (Section 4.1)

This module formalizes Proposition 1 and Corollary 1 in
Section 4.1 of Giacomo Albi, Federica Ferrarese, and Claudia Totzeck,
*Kinetic based optimization enhanced by genetic dynamics* (`arXiv:2306.09199v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Proposition 1**: proves the exact `Ici 0` and interior `(0, ∞)` evolution
   equations for the total mean `m'(t) = ν_F • (xHat(t) - m(t))`
   (`hasDerivWithinAt_totalFirstMoment_general`, `prop1_hasDerivWithinAt_totalFirstMoment`,
   `prop1_hasDerivAt_totalFirstMoment`) and the sharp subpopulation variance differential
   inequality
   `V'(t) ≤ (-2 ν_F + σTilde) V(t) + (σTilde ρ₀ ρ₁ + π_LF ρ₁ + π_FL ρ₀) ‖M₀(t) - M₁(t)‖^2`
   (`prop1_derivWithin_totalSubpopVariance_le`).
2. **Corollary 1**: proves the exact `Ici 0` time derivative and
   sharp unconditional-diagonal differential inequality for `W(t) = ‖M₀(t) - M₁(t)‖^2` in `ℝ^d`
   (`corollary1_hasDerivWithinAt_meanDiff_sq`, `corollary1_derivWithin_meanDiff_sq_le`), constructs
   the explicit Lyapunov weight `hurwitzLyapunovWeight` and decay rate `hurwitzDecayRate` under
   `IsHurwitzMomentParams`, proves exponential convergence `‖M₀(t) - M₁(t)‖^2 → 0` and
   `V(t) → 0` as `t → ∞` (`corollary1_exponential_decay_explicit`, `corollary1_exponential_decay`),
   and establishes joint non-vacuity of `IsHurwitzMomentParams` for all parameters at sufficiently
   large `ν_F` (`exists_nuF_isHurwitzMomentParams`).

## Main declarations

- `Papers.arxiv_2306_09199.hasDerivWithinAt_totalFirstMoment_general`,
  `Papers.arxiv_2306_09199.prop1_hasDerivWithinAt_totalFirstMoment`,
  `Papers.arxiv_2306_09199.prop1_hasDerivAt_totalFirstMoment`,
  `Papers.arxiv_2306_09199.prop1_derivWithin_totalSubpopVariance_le`: Proposition 1 mean ODE and
  variance inequality.
- `Papers.arxiv_2306_09199.corollary1_hasDerivWithinAt_meanDiff_sq`,
  `Papers.arxiv_2306_09199.corollary1_derivWithin_meanDiff_sq_le`,
  `Papers.arxiv_2306_09199.hurwitzLyapunovWeight`,
  `Papers.arxiv_2306_09199.hurwitzDecayRate`,
  `Papers.arxiv_2306_09199.corollary1_exponential_decay_explicit`,
  `Papers.arxiv_2306_09199.corollary1_exponential_decay`,
  `Papers.arxiv_2306_09199.exists_nuF_isHurwitzMomentParams`: Corollary 1 separation inequality,
  exponential decay of `‖M₀(t) - M₁(t)‖^2` and `V(t)`, and parameter non-vacuity.

## Source correspondence

- Proposition 1, Equations `(\ref{eq:estimates})`–`(\ref{eq:moments_F_L})`, and
  Corollary 1 (`AFT_arxiv.tex`,
  Section 4.1).

## Formalization notes

- In Proposition 1 (`\label{prop:1}`, Eq. `(\ref{eq:estimates})`), the printed coefficient of
  `‖M₀ - M₁‖^2` writes `- π_LF ρ₁ - π_FL ρ₀`; under the forward transition signs in Eq.
  `(\ref{eq:master_0})` and Eq. `(\ref{eq:boltz_strong_lead_foll})`, the exact contribution is
  `+ π_LF ρ₁ + π_FL ρ₀`.
- In Corollary 1, the intermediate vector inequality
  `xHat(t) ≥ b_{\overline{\mathcal{E}}} m(t)` (`(\ref{eq:estimate_xhat})`) and positive
  semidefiniteness of the non-symmetric matrix in `(\ref{eq:derivative_M0M1})` fail in `ℝ^d` and
  for negative coordinates; here Corollary 1 is proved unconditionally in `ℝ^d` via the coupled
  `(V, ‖M₀ - M₁‖^2)` Lyapunov functional under `IsHurwitzMomentParams`, with an unconditionally
  positive diagonal `π_FL + π_LF + ν_F > 0` satisfied for all sufficiently large `ν_F`
  (`exists_nuF_isHurwitzMomentParams`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2306_09199

/-! ### Proposition 1: Evolution of the total mean and subpopulation variance -/

private lemma stationary_follower_pos {π_LF π_FL : ℝ} (hLF : 0 < π_LF) (hFL : 0 < π_FL) :
    0 < stationaryFollowerFraction π_LF π_FL :=
  div_pos hLF (add_pos hLF hFL)

private lemma stationary_leader_pos {π_LF π_FL : ℝ} (hLF : 0 < π_LF) (hFL : 0 < π_FL) :
    0 < stationaryLeaderFraction π_LF π_FL :=
  div_pos hFL (add_pos hLF hFL)

private lemma stationary_detailed_balance (π_LF π_FL : ℝ) :
    π_FL * stationaryFollowerFraction π_LF π_FL -
      π_LF * stationaryLeaderFraction π_LF π_FL = 0 := by
  rw [stationaryFollowerFraction_def, stationaryLeaderFraction_def]
  ring

private lemma stationary_fractions_pos_and_sum {π_LF π_FL : ℝ}
    (hLF : 0 < π_LF) (hFL : 0 < π_FL) :
    0 < stationaryFollowerFraction π_LF π_FL ∧
      0 < stationaryLeaderFraction π_LF π_FL ∧
      stationaryFollowerFraction π_LF π_FL + stationaryLeaderFraction π_LF π_FL = 1 :=
  ⟨stationary_follower_pos hLF hFL, stationary_leader_pos hLF hFL, by
    rw [stationaryFollowerFraction_def, stationaryLeaderFraction_def, ← add_div,
      div_self (add_pos hLF hFL).ne']⟩

private lemma integrable_norm_f₀ {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F ν_L σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_L σ_F f₀ f₁)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ ‖x‖ * f₀ t x) volume := by
  simpa only [pow_one] using hsol.integrable_poly_f₀ t ht 1 (by norm_num)

private lemma integrable_norm_f₁ {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F ν_L σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_L σ_F f₀ f₁)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ ‖x‖ * f₁ t x) volume := by
  simpa only [pow_one] using hsol.integrable_poly_f₁ t ht 1 (by norm_num)

/-- General total population first-moment evolution (`\label{eq:proof_mean}`,
`AFT_arxiv.tex:486`) for arbitrary relaxation rates `ν_F, ν_L`:
`m'(t) = (ν_F ρ₀) • (M₁(t) - M₀(t)) + ν_L • (xHat(t) - M₁(t))`. -/
theorem hasDerivWithinAt_totalFirstMoment_general {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F ν_L σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_L σ_F f₀ f₁)
    {t : ℝ} (ht : 0 ≤ t) :
    let ρ₀ := stationaryFollowerFraction π_LF π_FL
    let ρ₁ := stationaryLeaderFraction π_LF π_FL
    let M₀ := normFirstMoment ρ₀ (f₀ t)
    let M₁ := normFirstMoment ρ₁ (f₁ t)
    let xHat := weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))
    HasDerivWithinAt (fun s ↦ totalFirstMoment (f₀ s) (f₁ s))
      ((ν_F * ρ₀) • (M₁ - M₀) + ν_L • (xHat - M₁)) (Ici 0) t := by
  dsimp only
  have hadd := (hsol.hasDerivWithinAt_m₀ ht).add (hsol.hasDerivWithinAt_m₁ ht)
  refine hadd.congr_deriv ?_
  rw [normFirstMoment_def, normFirstMoment_def, firstMoment_def, firstMoment_def]
  abel

/-- **Proposition 1 (`\label{prop:1}`, first identity on `[0, ∞)`)**: under
`IsMeanFieldGCBOSolution` and `ν_L = ν_F`, the total population mean `m(t) = m₀(t) + m₁(t)` solves
`m'(t) = ν_F • (xHat(t) - m(t))` within `Ici 0` for all `t ≥ 0`. -/
theorem prop1_hasDerivWithinAt_totalFirstMoment {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_F σ_F f₀ f₁)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ totalFirstMoment (f₀ s) (f₁ s))
      (ν_F • (weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t)) -
        totalFirstMoment (f₀ t) (f₁ t))) (Ici 0) t := by
  obtain ⟨hρ₀_pos, hρ₁_pos, hsum⟩ :=
    stationary_fractions_pos_and_sum hsol.π_LF_pos hsol.π_FL_pos
  set ρ₀ := stationaryFollowerFraction π_LF π_FL
  set ρ₁ := stationaryLeaderFraction π_LF π_FL
  set xHat := weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))
  set M₀ := normFirstMoment ρ₀ (f₀ t)
  set M₁ := normFirstMoment ρ₁ (f₁ t)
  refine (hasDerivWithinAt_totalFirstMoment_general hsol ht).congr_deriv ?_
  have hm_eq : totalFirstMoment (f₀ t) (f₁ t) = ρ₀ • M₀ + ρ₁ • M₁ :=
    totalFirstMoment_eq_add_smul hρ₀_pos.ne' hρ₁_pos.ne' (f₀ t) (f₁ t)
  have h1 : M₁ = (ρ₀ + ρ₁) • M₁ := by rw [hsum, one_smul]
  calc
    (ν_F * ρ₀) • (M₁ - M₀) + ν_F • (xHat - M₁)
      = ν_F • (ρ₀ • (M₁ - M₀) + (xHat - M₁)) := by rw [smul_add, mul_smul]
    _ = ν_F • (xHat - (ρ₀ • M₀ + (ρ₀ + ρ₁) • M₁ - ρ₀ • M₁)) := by
          rw [← h1]; congr 1; rw [smul_sub]; abel
    _ = ν_F • (xHat - (ρ₀ • M₀ + ρ₁ • M₁)) := by
          congr 2; rw [add_smul]; abel
    _ = ν_F • (xHat - totalFirstMoment (f₀ t) (f₁ t)) := by rw [hm_eq]

/-- **Proposition 1 (`\label{prop:1}`, first identity on `(0, ∞)`)**: under
`IsMeanFieldGCBOSolution` and `ν_L = ν_F`, the total population mean `m(t) = m₀(t) + m₁(t)` solves
`m'(t) = ν_F • (xHat(t) - m(t))` for all `t > 0`. -/
theorem prop1_hasDerivAt_totalFirstMoment {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_F σ_F f₀ f₁)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ totalFirstMoment (f₀ s) (f₁ s))
      (ν_F • (weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t)) -
        totalFirstMoment (f₀ t) (f₁ t))) t :=
  (prop1_hasDerivWithinAt_totalFirstMoment hsol ht.le).hasDerivAt (Ici_mem_nhds ht)

private lemma hasDerivWithinAt_speciesVariance {d : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {D : ℝ}
    (hf_nonneg : ∀ s, 0 ≤ s → ∀ x, 0 ≤ f s x)
    (hint : ∀ s, 0 ≤ s → Integrable (f s) volume)
    (hm1 : ∀ s, 0 ≤ s → Integrable (fun x ↦ ‖x‖ * f s x) volume)
    (hm2 : ∀ s, 0 ≤ s → Integrable (fun x ↦ ‖x‖ ^ 2 * f s x) volume)
    (hmass : ∀ s, 0 ≤ s → speciesMass (f s) = ρ)
    (hderiv_m : ∃ dm : EuclideanSpace ℝ (Fin d),
      HasDerivWithinAt (fun s ↦ firstMoment (f s)) dm (Ici 0) t)
    (hderiv_c : HasDerivWithinAt
      (fun s ↦ ∫ x, ‖x - normFirstMoment ρ (f t)‖ ^ 2 * f s x ∂volume) D (Ici 0) t) :
    HasDerivWithinAt (fun s ↦ speciesVariance ρ (f s)) D (Ici 0) t := by
  obtain ⟨dm, hdm⟩ := hderiv_m
  set M_t := normFirstMoment ρ (f t)
  have hM_deriv :
      HasDerivWithinAt (fun s ↦ normFirstMoment ρ (f s) - M_t) (ρ⁻¹ • dm) (Ici 0) t :=
    (hdm.const_smul ρ⁻¹).sub_const M_t
  have hquad_deriv :
      HasDerivWithinAt (fun s ↦ ρ * ‖normFirstMoment ρ (f s) - M_t‖ ^ 2) 0 (Ici 0) t := by
    have hsq := (hM_deriv.norm_sq).const_mul ρ
    have hzero : ρ * (2 * inner ℝ (normFirstMoment ρ (f t) - M_t) (ρ⁻¹ • dm)) = 0 := by
      simp [M_t]
    rwa [hzero] at hsq
  have hdiff_deriv :
      HasDerivWithinAt
        (fun s ↦ (∫ x, ‖x - M_t‖ ^ 2 * f s x ∂volume) - ρ * ‖normFirstMoment ρ (f s) - M_t‖ ^ 2)
        D (Ici 0) t := by
    have hsub := hderiv_c.sub hquad_deriv
    have hzero : D - 0 = D := sub_zero D
    rwa [hzero] at hsub
  refine hdiff_deriv.congr (fun s (hs : 0 ≤ s) ↦ ?_) ?_
  · rw [integral_norm_sub_sq_mul (hf_nonneg s hs) (hint s hs) (hm1 s hs) (hm2 s hs) M_t,
      speciesVariance_eq_secondMoment_sub hρ (hf_nonneg s hs) (hint s hs) (hm1 s hs) (hm2 s hs)
        (hmass s hs),
      hmass s hs]
    set M_s := normFirstMoment ρ (f s)
    have hm_s : firstMoment (f s) = ρ • M_s := by
      rw [show M_s = normFirstMoment ρ (f s) from rfl, normFirstMoment_def, smul_smul,
        mul_inv_cancel₀ hρ, one_smul]
    rw [hm_s, inner_smul_left, conj_trivial, norm_sub_sq_real]
    ring
  · simp [M_t, speciesVariance_def]

private lemma integral_norm_sub_sq_transition_eq {d : ℕ}
    {fₐ f_b : EuclideanSpace ℝ (Fin d) → ℝ} {ρₐ ρ_b : ℝ} (hρₐ : ρₐ ≠ 0)
    (ha_nn : ∀ x, 0 ≤ fₐ x) (hb_nn : ∀ x, 0 ≤ f_b x)
    (ha_int : Integrable fₐ volume) (hb_int : Integrable f_b volume)
    (ha1 : Integrable (fun x ↦ ‖x‖ * fₐ x) volume)
    (ha2 : Integrable (fun x ↦ ‖x‖ ^ 2 * fₐ x) volume)
    (hb2 : Integrable (fun x ↦ ‖x‖ ^ 2 * f_b x) volume)
    (hma : speciesMass fₐ = ρₐ) (a b : ℝ) :
    ∫ x, ‖x - normFirstMoment ρ_b f_b‖ ^ 2 * (a * fₐ x - b * f_b x) ∂volume =
      a * (speciesVariance ρₐ fₐ + ρₐ * ‖normFirstMoment ρₐ fₐ - normFirstMoment ρ_b f_b‖ ^ 2) -
        b * speciesVariance ρ_b f_b := by
  set Mₐ := normFirstMoment ρₐ fₐ
  set M_b := normFirstMoment ρ_b f_b
  have hsq_a := integrable_norm_sub_sq_mul ha_nn ha_int ha2 M_b
  have hsq_b := integrable_norm_sub_sq_mul hb_nn hb_int hb2 M_b
  have hrew : (fun x ↦ ‖x - M_b‖ ^ 2 * (a * fₐ x - b * f_b x)) =
      fun x ↦ a * (‖x - M_b‖ ^ 2 * fₐ x) - b * (‖x - M_b‖ ^ 2 * f_b x) := by
    funext x; ring
  rw [hrew, integral_sub (hsq_a.const_mul _) (hsq_b.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_norm_sub_sq_mul ha_nn ha_int ha1 ha2 M_b,
    speciesVariance_eq_secondMoment_sub hρₐ ha_nn ha_int ha1 ha2 hma, hma]
  have hmₐ_eq : firstMoment fₐ = ρₐ • Mₐ := by
    rw [show Mₐ = normFirstMoment ρₐ fₐ from rfl, normFirstMoment_def, smul_smul,
      mul_inv_cancel₀ hρₐ, one_smul]
  rw [hmₐ_eq, inner_smul_left, conj_trivial, norm_sub_sq_real, speciesVariance_def]
  ring

private lemma integral_inner_sub_drift_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ} (hρ : ρ ≠ 0) (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hm1 : Integrable (fun x ↦ ‖x‖ * f x) volume)
    (hm2 : Integrable (fun x ↦ ‖x‖ ^ 2 * f x) volume)
    (hmass : speciesMass f = ρ) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, inner ℝ (x - normFirstMoment ρ f) (v - x) * f x ∂volume =
      -speciesVariance ρ f := by
  set M := normFirstMoment ρ f
  have hsq := integrable_norm_sub_sq_mul hf_nn hf_int hm2 M
  have hrew : (fun x ↦ inner ℝ (x - M) (v - x) * f x) =
      fun x ↦ inner ℝ (f x • (x - M)) (v - M) - ‖x - M‖ ^ 2 * f x := by
    funext x
    have hvec : v - x = (v - M) - (x - M) := by abel
    rw [hvec, inner_sub_right, real_inner_self_eq_norm_sq, inner_smul_left, conj_trivial]
    ring
  have hint_x : Integrable (fun x ↦ f x • x) volume :=
    hm1.mono' (hf_int.aestronglyMeasurable.smul aestronglyMeasurable_id)
      (ae_of_all _ fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf_nn x), mul_comm])
  have hint_vec : Integrable (fun x ↦ f x • (x - M)) volume := by
    rw [show (fun x ↦ f x • (x - M)) = fun x ↦ f x • x - f x • M from funext fun x ↦ smul_sub _ _ _]
    exact hint_x.sub (hf_int.smul_const M)
  have hzero_mean : ∫ x, f x • (x - M) ∂volume = 0 := by
    rw [show (fun x ↦ f x • (x - M)) = fun x ↦ f x • x - f x • M from funext fun x ↦ smul_sub _ _ _,
      integral_sub hint_x (hf_int.smul_const M), integral_smul_const]
    have hmass' : ∫ x, f x ∂volume = ρ := hmass
    rw [hmass', ← firstMoment_def, show M = normFirstMoment ρ f from rfl, normFirstMoment_def,
      smul_smul, mul_inv_cancel₀ hρ, one_smul, sub_self]
  have hinn_comm : ∫ x, inner ℝ (f x • (x - M)) (v - M) ∂volume =
      inner ℝ (∫ x, f x • (x - M) ∂volume) (v - M) := by
    have h1 : (fun x ↦ inner ℝ (f x • (x - M)) (v - M)) =
        fun x ↦ innerSL ℝ (v - M) (f x • (x - M)) := by
      funext x; simp only [innerSL_apply_apply, real_inner_comm]
    rw [h1, (innerSL ℝ (v - M)).integral_comp_comm hint_vec, innerSL_apply_apply, real_inner_comm]
  rw [hrew, integral_sub (hint_vec.inner_const _) hsq, hinn_comm, hzero_mean, inner_zero_left,
    zero_sub, speciesVariance_def]

/-- **Proposition 1 (`\label{prop:1}`, variance inequality)**: under `IsMeanFieldGCBOSolution` and
`ν_L = ν_F`, the subpopulation variance `V(t) = v₀(t) + v₁(t)` satisfies
`V'(t) ≤ (-2 ν_F + σTilde) V(t) + (σTilde ρ₀ ρ₁ + π_LF ρ₁ + π_FL ρ₀) ‖M₀(t) - M₁(t)‖^2`. -/
theorem prop1_derivWithin_totalSubpopVariance_le {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F σ_F eMin eMax : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_F σ_F f₀ f₁)
    (hE_low : ∀ x, eMin ≤ E x) (hE_high : ∀ x, E x ≤ eMax)
    {t : ℝ} (ht : 0 ≤ t) :
    let ρ₀ := stationaryFollowerFraction π_LF π_FL
    let ρ₁ := stationaryLeaderFraction π_LF π_FL
    let σTilde := effectiveDiffusionCoeff kind d σ_F α eMin eMax
    derivWithin (fun s ↦ totalSubpopVariance ρ₀ ρ₁ (f₀ s) (f₁ s)) (Ici 0) t ≤
      (-2 * ν_F + σTilde) * totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t) +
        (σTilde * ρ₀ * ρ₁ + π_LF * ρ₁ + π_FL * ρ₀) *
          ‖normFirstMoment ρ₀ (f₀ t) - normFirstMoment ρ₁ (f₁ t)‖ ^ 2 := by
  obtain ⟨hρ₀_pos, hρ₁_pos, _⟩ :=
    stationary_fractions_pos_and_sum hsol.π_LF_pos hsol.π_FL_pos
  set ρ₀ := stationaryFollowerFraction π_LF π_FL
  set ρ₁ := stationaryLeaderFraction π_LF π_FL
  set M₀ := normFirstMoment ρ₀ (f₀ t)
  set M₁ := normFirstMoment ρ₁ (f₁ t)
  set xHat := weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))
  set σTilde := effectiveDiffusionCoeff kind d σ_F α eMin eMax
  have hnorm_t := hsol.normalized t ht
  have hm1₀_t := integrable_norm_f₀ hsol ht
  have hm1₁_t := integrable_norm_f₁ hsol ht
  have hm2₀_t := hsol.integrable_poly_f₀ t ht 2 (by norm_num)
  have hm2₁_t := hsol.integrable_poly_f₁ t ht 2 (by norm_num)
  have hd_v₀ := hasDerivWithinAt_speciesVariance hρ₀_pos.ne'
    (fun s hs ↦ (hsol.normalized s hs).f₀_nonneg)
    (fun s hs ↦ (hsol.normalized s hs).integrable_f₀)
    (fun s hs ↦ integrable_norm_f₀ hsol hs)
    (fun s hs ↦ hsol.integrable_poly_f₀ s hs 2 (by norm_num))
    (fun s hs ↦ (hsol.normalized s hs).mass_f₀_eq)
    ⟨_, hsol.hasDerivWithinAt_m₀ ht⟩ (hsol.hasDerivWithinAt_centered_sq_f₀ ht M₀)
  have hd_v₁ := hasDerivWithinAt_speciesVariance hρ₁_pos.ne'
    (fun s hs ↦ (hsol.normalized s hs).f₁_nonneg)
    (fun s hs ↦ (hsol.normalized s hs).integrable_f₁)
    (fun s hs ↦ integrable_norm_f₁ hsol hs)
    (fun s hs ↦ hsol.integrable_poly_f₁ s hs 2 (by norm_num))
    (fun s hs ↦ (hsol.normalized s hs).mass_f₁_eq)
    ⟨_, hsol.hasDerivWithinAt_m₁ ht⟩ (hsol.hasDerivWithinAt_centered_sq_f₁ ht M₁)
  have hd_V : HasDerivWithinAt (fun s ↦ totalSubpopVariance ρ₀ ρ₁ (f₀ s) (f₁ s))
      (((∫ x, ‖x - M₀‖ ^ 2 * (π_LF * f₁ t x - π_FL * f₀ t x) ∂volume) +
          σ_F ^ 2 * ∫ x, Matrix.trace
            (diffusionMatrix kind (xHat - x) * diffusionMatrix kind (xHat - x)) * f₀ t x ∂volume +
          2 * ν_F * ∫ x, inner ℝ (x - M₀) (M₁ - x) * f₀ t x ∂volume) +
        ((∫ x, ‖x - M₁‖ ^ 2 * (π_FL * f₀ t x - π_LF * f₁ t x) ∂volume) +
          2 * (ν_F / ρ₁) * ∫ x, inner ℝ (x - M₁) (xHat - x) * f₁ t x ∂volume)) (Ici 0) t :=
    hd_v₀.add hd_v₁
  dsimp only
  rw [hd_V.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  have htrans₀ := integral_norm_sub_sq_transition_eq (ρ_b := ρ₀) hρ₁_pos.ne' hnorm_t.f₁_nonneg
    hnorm_t.f₀_nonneg hnorm_t.integrable_f₁ hnorm_t.integrable_f₀ hm1₁_t hm2₁_t hm2₀_t
    hnorm_t.mass_f₁_eq π_LF π_FL
  have htrans₁ := integral_norm_sub_sq_transition_eq (ρ_b := ρ₁) hρ₀_pos.ne' hnorm_t.f₀_nonneg
    hnorm_t.f₁_nonneg hnorm_t.integrable_f₀ hnorm_t.integrable_f₁ hm1₀_t hm2₀_t hm2₁_t
    hnorm_t.mass_f₀_eq π_FL π_LF
  have htrans_sum :
      (∫ x, ‖x - M₀‖ ^ 2 * (π_LF * f₁ t x - π_FL * f₀ t x) ∂volume) +
        (∫ x, ‖x - M₁‖ ^ 2 * (π_FL * f₀ t x - π_LF * f₁ t x) ∂volume) =
      (π_LF * ρ₁ + π_FL * ρ₀) * ‖M₀ - M₁‖ ^ 2 := by
    rw [htrans₀, htrans₁, norm_sub_rev M₁ M₀]
    ring
  have hdrift₀ := integral_inner_sub_drift_eq hρ₀_pos.ne' hnorm_t.f₀_nonneg hnorm_t.integrable_f₀
    hm1₀_t hm2₀_t hnorm_t.mass_f₀_eq M₁
  have hdrift₁ := integral_inner_sub_drift_eq hρ₁_pos.ne' hnorm_t.f₁_nonneg hnorm_t.integrable_f₁
    hm1₁_t hm2₁_t hnorm_t.mass_f₁_eq xHat
  have hdrift_bound :
      2 * ν_F * (-speciesVariance ρ₀ (f₀ t)) +
        2 * (ν_F / ρ₁) * (-speciesVariance ρ₁ (f₁ t)) ≤
      -2 * ν_F * totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t) := by
    have hv₁_nn := speciesVariance_nonneg ρ₁ hnorm_t.f₁_nonneg
    have hdiv_ge : 1 ≤ 1 / ρ₁ := (one_le_div hρ₁_pos).mpr hnorm_t.ρ₁_lt_one.le
    have h1 : 1 * speciesVariance ρ₁ (f₁ t) ≤ (1 / ρ₁) * speciesVariance ρ₁ (f₁ t) :=
      mul_le_mul_of_nonneg_right hdiv_ge hv₁_nn
    have h2 : 2 * (ν_F / ρ₁) * speciesVariance ρ₁ (f₁ t) =
        2 * ν_F * ((1 / ρ₁) * speciesVariance ρ₁ (f₁ t)) := by ring
    rw [totalSubpopVariance_def]
    nlinarith [hsol.ν_F_nonneg]
  have hdiff_bound :
      σ_F ^ 2 *
        ∫ x, Matrix.trace
          (diffusionMatrix kind (xHat - x) * diffusionMatrix kind (xHat - x)) * f₀ t x ∂volume ≤
      σTilde *
        (totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t) + ρ₀ * ρ₁ * ‖M₀ - M₁‖ ^ 2) := by
    simp_rw [trace_diffusionMatrix_sq_eq]
    have hpull :
        ∫ x, diffusionDimFactor kind d * ‖xHat - x‖ ^ 2 * f₀ t x ∂volume =
          diffusionDimFactor kind d * ∫ x, ‖xHat - x‖ ^ 2 * f₀ t x ∂volume := by
      have h1 : (fun x ↦ diffusionDimFactor kind d * ‖xHat - x‖ ^ 2 * f₀ t x) =
          fun x ↦ diffusionDimFactor kind d * (‖xHat - x‖ ^ 2 * f₀ t x) := by
        funext x; ring
      rw [h1, integral_const_mul]
    rw [hpull]
    have hxHat := integral_norm_weightedConsensusPoint_sub_sq_f₀_le
      hsol.α_pos.le hsol.measurable_E hnorm_t hE_low hE_high hm1₀_t hm1₁_t hm2₀_t hm2₁_t
    have hσ_eq :
        σ_F ^ 2 * (diffusionDimFactor kind d * gibbsUpperFactor α eMin eMax) = σTilde := by
      dsimp only [σTilde]
      rw [effectiveDiffusionCoeff_def]
      ring
    calc
      σ_F ^ 2 * (diffusionDimFactor kind d * ∫ x, ‖xHat - x‖ ^ 2 * f₀ t x ∂volume)
        ≤ σ_F ^ 2 * (diffusionDimFactor kind d * (gibbsUpperFactor α eMin eMax *
            (totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t) + ρ₀ * ρ₁ * ‖M₀ - M₁‖ ^ 2))) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hxHat (diffusionDimFactor_nonneg kind d))
                (sq_nonneg σ_F)
      _ = (σ_F ^ 2 * (diffusionDimFactor kind d * gibbsUpperFactor α eMin eMax)) *
            (totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t) + ρ₀ * ρ₁ * ‖M₀ - M₁‖ ^ 2) := by ring
      _ = σTilde * (totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t) + ρ₀ * ρ₁ * ‖M₀ - M₁‖ ^ 2) := by
            rw [hσ_eq]
  rw [hdrift₀, hdrift₁] at *
  linarith

/-! ### Corollary 1: Coupled Lyapunov functional and exponential decay -/

/-- Exact `Ici 0` time derivative of the inter-species mean separation `‖M₀(t) - M₁(t)‖^2`:
`d/dt ‖M₀ - M₁‖^2 = -2 (π_FL + π_LF + ν_F / ρ₁) ‖M₀ - M₁‖^2 -
(2 ν_F / ρ₁) ⟪M₀ - M₁, xHat - m⟫`. -/
theorem corollary1_hasDerivWithinAt_meanDiff_sq {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_F σ_F f₀ f₁)
    {t : ℝ} (ht : 0 ≤ t) :
    let ρ₀ := stationaryFollowerFraction π_LF π_FL
    let ρ₁ := stationaryLeaderFraction π_LF π_FL
    let M₀ := normFirstMoment ρ₀ (f₀ t)
    let M₁ := normFirstMoment ρ₁ (f₁ t)
    let xHat := weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))
    let m := totalFirstMoment (f₀ t) (f₁ t)
    HasDerivWithinAt (fun s ↦ ‖normFirstMoment ρ₀ (f₀ s) - normFirstMoment ρ₁ (f₁ s)‖ ^ 2)
      (-2 * (π_FL + π_LF + ν_F / ρ₁) * ‖M₀ - M₁‖ ^ 2 -
        (2 * ν_F / ρ₁) * inner ℝ (M₀ - M₁) (xHat - m)) (Ici 0) t := by
  obtain ⟨hρ₀_pos, hρ₁_pos, hsum⟩ :=
    stationary_fractions_pos_and_sum hsol.π_LF_pos hsol.π_FL_pos
  set ρ₀ := stationaryFollowerFraction π_LF π_FL
  set ρ₁ := stationaryLeaderFraction π_LF π_FL
  set M₀ := normFirstMoment ρ₀ (f₀ t)
  set M₁ := normFirstMoment ρ₁ (f₁ t)
  set xHat := weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))
  set m := totalFirstMoment (f₀ t) (f₁ t)
  have hd_M₀ :
      HasDerivWithinAt (fun s ↦ normFirstMoment ρ₀ (f₀ s))
        (ρ₀⁻¹ • ((π_LF * ρ₁) • M₁ - (π_FL * ρ₀) • M₀ + (ν_F * ρ₀) • (M₁ - M₀))) (Ici 0) t :=
    (hsol.hasDerivWithinAt_m₀ ht).const_smul ρ₀⁻¹
  have hd_M₁ :
      HasDerivWithinAt (fun s ↦ normFirstMoment ρ₁ (f₁ s))
        (ρ₁⁻¹ • ((π_FL * ρ₀) • M₀ - (π_LF * ρ₁) • M₁ + ν_F • (xHat - M₁))) (Ici 0) t :=
    (hsol.hasDerivWithinAt_m₁ ht).const_smul ρ₁⁻¹
  have hbal : π_FL * ρ₀ = π_LF * ρ₁ := by
    have := stationary_detailed_balance π_LF π_FL
    linarith
  have hd_diff :
      HasDerivWithinAt (fun s ↦ normFirstMoment ρ₀ (f₀ s) - normFirstMoment ρ₁ (f₁ s))
        (-(π_FL + π_LF + ν_F / ρ₁) • (M₀ - M₁) - (ν_F / ρ₁) • (xHat - m)) (Ici 0) t := by
    refine (hd_M₀.sub hd_M₁).congr_deriv ?_
    have hm_eq : m = ρ₀ • M₀ + ρ₁ • M₁ :=
      totalFirstMoment_eq_add_smul hρ₀_pos.ne' hρ₁_pos.ne' (f₀ t) (f₁ t)
    have hM₀_rhs :
        ρ₀⁻¹ • ((π_LF * ρ₁) • M₁ - (π_FL * ρ₀) • M₀ + (ν_F * ρ₀) • (M₁ - M₀)) =
          -(π_FL + ν_F) • (M₀ - M₁) := by
      have ha1 : ρ₀⁻¹ * (π_FL * ρ₀) = π_FL := by field_simp [hρ₀_pos.ne']
      have ha2 : ρ₀⁻¹ * (ν_F * ρ₀) = ν_F := by field_simp [hρ₀_pos.ne']
      rw [← hbal, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, ha1, ha2]
      module
    have hM₁_rhs :
        ρ₁⁻¹ • ((π_FL * ρ₀) • M₀ - (π_LF * ρ₁) • M₁ + ν_F • (xHat - M₁)) =
          (π_LF + ν_F * ρ₀ / ρ₁) • (M₀ - M₁) + (ν_F / ρ₁) • (xHat - m) := by
      have hc1 : ρ₁⁻¹ * (π_LF * ρ₁) = π_LF := by field_simp [hρ₁_pos.ne']
      have hc2 : ρ₁⁻¹ * ν_F = ν_F / ρ₁ := by ring
      have hc3 : (ν_F / ρ₁) * ρ₀ = ν_F * ρ₀ / ρ₁ := by ring
      rw [hbal, hm_eq, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, hc1, hc2]
      calc
        π_LF • M₀ - π_LF • M₁ + (ν_F / ρ₁) • (xHat - M₁)
          = (π_LF + (ν_F / ρ₁) * ρ₀) • (M₀ - M₁) +
              (ν_F / ρ₁) • (xHat - (ρ₀ • M₀ + (ρ₀ + ρ₁) • M₁ - ρ₀ • M₁)) := by
              rw [hsum, one_smul]
              module
        _ = (π_LF + ν_F * ρ₀ / ρ₁) • (M₀ - M₁) + (ν_F / ρ₁) • (xHat - (ρ₀ • M₀ + ρ₁ • M₁)) := by
              rw [hc3]
              congr 2
              module
    have hc : π_FL + ν_F + (π_LF + ν_F * ρ₀ / ρ₁) = π_FL + π_LF + ν_F / ρ₁ := by
      field_simp [hρ₁_pos.ne']
      linear_combination ν_F * hsum
    rw [hM₀_rhs, hM₁_rhs, ← hc]
    module
  refine hd_diff.norm_sq.congr_deriv ?_
  rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

private lemma integral_abs_mul_norm_sub_sq_le {d : ℕ}
    {φ f : EuclideanSpace ℝ (Fin d) → ℝ} (c : EuclideanSpace ℝ (Fin d))
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hφ2 : Integrable (fun x ↦ φ x ^ 2 * f x) volume)
    (hφn : Integrable (fun x ↦ (|φ x| * ‖x - c‖) * f x) volume)
    (hn2 : Integrable (fun x ↦ ‖x - c‖ ^ 2 * f x) volume) :
    (∫ x, (|φ x| * ‖x - c‖) * f x ∂volume) ^ 2 ≤
      (∫ x, φ x ^ 2 * f x ∂volume) * (∫ x, ‖x - c‖ ^ 2 * f x ∂volume) := by
  set A := ∫ x, φ x ^ 2 * f x ∂volume
  set B := ∫ x, (|φ x| * ‖x - c‖) * f x ∂volume
  set C := ∫ x, ‖x - c‖ ^ 2 * f x ∂volume
  have hA_nn : 0 ≤ A := integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hf_nonneg x)
  have hquad (s : ℝ) : 0 ≤ A * s ^ 2 + (2 * B) * s + C := by
    have hnn : 0 ≤ ∫ x, (s * |φ x| + ‖x - c‖) ^ 2 * f x ∂volume :=
      integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hf_nonneg x)
    have hrew : (fun x ↦ (s * |φ x| + ‖x - c‖) ^ 2 * f x) =
        fun x ↦ (s ^ 2 * (φ x ^ 2 * f x) + 2 * s * ((|φ x| * ‖x - c‖) * f x)) +
          ‖x - c‖ ^ 2 * f x := by
      funext x
      calc
        (s * |φ x| + ‖x - c‖) ^ 2 * f x
          = (s ^ 2 * (|φ x| ^ 2 * f x) + 2 * s * ((|φ x| * ‖x - c‖) * f x)) +
              ‖x - c‖ ^ 2 * f x := by ring
        _ = (s ^ 2 * (φ x ^ 2 * f x) + 2 * s * ((|φ x| * ‖x - c‖) * f x)) +
              ‖x - c‖ ^ 2 * f x := by rw [sq_abs]
    have hadd1 :
        ∫ x, (s ^ 2 * (φ x ^ 2 * f x) + 2 * s * ((|φ x| * ‖x - c‖) * f x)) +
            ‖x - c‖ ^ 2 * f x ∂volume =
          (∫ x, s ^ 2 * (φ x ^ 2 * f x) + 2 * s * ((|φ x| * ‖x - c‖) * f x) ∂volume) +
            ∫ x, ‖x - c‖ ^ 2 * f x ∂volume :=
      integral_add ((hφ2.const_mul (s ^ 2)).add (hφn.const_mul (2 * s))) hn2
    have hadd2 :
        ∫ x, s ^ 2 * (φ x ^ 2 * f x) + 2 * s * ((|φ x| * ‖x - c‖) * f x) ∂volume =
          (∫ x, s ^ 2 * (φ x ^ 2 * f x) ∂volume) +
            ∫ x, 2 * s * ((|φ x| * ‖x - c‖) * f x) ∂volume :=
      integral_add (hφ2.const_mul (s ^ 2)) (hφn.const_mul (2 * s))
    rw [hrew, hadd1, hadd2, integral_const_mul, integral_const_mul] at hnn
    linarith
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hB_ne
      have hq := hquad (-(C + 1) / (2 * B))
      rw [← hA0] at hq
      have hlin : (0 : ℝ) * (-(C + 1) / (2 * B)) ^ 2 + (2 * B) * (-(C + 1) / (2 * B)) + C =
          -1 := by
        field_simp [hB_ne]
        ring
      linarith
    rw [hB0, ← hA0]
    norm_num
  · have hq := hquad (-B / A)
    have halg : A * (-B / A) ^ 2 + (2 * B) * (-B / A) + C = C - B ^ 2 / A := by
      field_simp [hA_pos.ne']
      ring
    rw [halg, sub_nonneg, div_le_iff₀ hA_pos] at hq
    linarith [mul_comm C A]

private lemma add_sq_le_add_mul_add_of_sq_le {A₀ A₁ B₀ B₁ v₀ v₁ : ℝ}
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁)
    (h₀ : B₀ ^ 2 ≤ A₀ * v₀) (h₁ : B₁ ^ 2 ≤ A₁ * v₁) :
    (B₀ + B₁) ^ 2 ≤ (A₀ + A₁) * (v₀ + v₁) := by
  have hcross_sq : (2 * B₀ * B₁) ^ 2 ≤ (A₀ * v₁ + A₁ * v₀) ^ 2 := by
    have hmul : 4 * B₀ ^ 2 * B₁ ^ 2 ≤ 4 * (A₀ * v₀) * (A₁ * v₁) := by
      have := mul_le_mul h₀ h₁ (sq_nonneg B₁) (mul_nonneg hA₀ hv₀)
      linarith
    have hamgm : 4 * (A₀ * v₁) * (A₁ * v₀) ≤ (A₀ * v₁ + A₁ * v₀) ^ 2 := by
      nlinarith [sq_nonneg (A₀ * v₁ - A₁ * v₀)]
    calc
      (2 * B₀ * B₁) ^ 2 = 4 * B₀ ^ 2 * B₁ ^ 2 := by ring
      _ ≤ 4 * (A₀ * v₀) * (A₁ * v₁) := hmul
      _ = 4 * (A₀ * v₁) * (A₁ * v₀) := by ring
      _ ≤ (A₀ * v₁ + A₁ * v₀) ^ 2 := hamgm
  have hcross : 2 * B₀ * B₁ ≤ A₀ * v₁ + A₁ * v₀ :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hcross_sq
  linarith [show (B₀ + B₁) ^ 2 = B₀ ^ 2 + B₁ ^ 2 + 2 * B₀ * B₁ by ring,
    show (A₀ + A₁) * (v₀ + v₁) = A₀ * v₀ + A₁ * v₁ + (A₀ * v₁ + A₁ * v₀) by ring]

private lemma species_gibbs_deviation_parts {d : ℕ}
    {u f : EuclideanSpace ℝ (Fin d) → ℝ} {ρ bHigh : ℝ}
    (hu_meas : Measurable u) (hu_nn : ∀ x, 0 ≤ u x) (hu_le : ∀ x, u x ≤ bHigh)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hm1 : Integrable (fun x ↦ ‖x‖ * f x) volume)
    (hm2 : Integrable (fun x ↦ ‖x‖ ^ 2 * f x) volume)
    (hmass : speciesMass f = ρ) :
    let M := normFirstMoment ρ f
    let θ := ∫ x, u x * f x ∂volume
    Integrable (fun x ↦ u x * f x) volume ∧
      Integrable (fun x ↦ (u x - 1) ^ 2 * f x) volume ∧
      Integrable (fun x ↦ (u x * f x) • x) volume ∧
      Integrable (fun x ↦ f x • x) volume ∧
      (∫ x, (u x * f x) • x ∂volume) - firstMoment f =
        (∫ x, ((u x - 1) * f x) • (x - M) ∂volume) + (θ - ρ) • M ∧
      ‖∫ x, ((u x - 1) * f x) • (x - M) ∂volume‖ ≤
        ∫ x, (|u x - 1| * ‖x - M‖) * f x ∂volume ∧
      (∫ x, (|u x - 1| * ‖x - M‖) * f x ∂volume) ^ 2 ≤
        (∫ x, (u x - 1) ^ 2 * f x ∂volume) * speciesVariance ρ f := by
  dsimp only
  set M := normFirstMoment ρ f
  set θ := ∫ x, u x * f x ∂volume
  have hbHigh_nn : 0 ≤ bHigh := (hu_nn 0).trans (hu_le 0)
  have hu_abs (x : EuclideanSpace ℝ (Fin d)) : |u x - 1| ≤ bHigh + 1 := by
    calc
      |u x - 1| ≤ |u x| + |1| := abs_sub (u x) 1
      _ = u x + 1 := by rw [abs_of_nonneg (hu_nn x), abs_one]
      _ ≤ bHigh + 1 := by linarith [hu_le x]
  have huf_int : Integrable (fun x ↦ u x * f x) volume := by
    refine (hf_int.const_mul bHigh).mono'
      (hu_meas.aestronglyMeasurable.mul hf_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hu_nn x) (hf_nn x))]
    exact mul_le_mul_of_nonneg_right (hu_le x) (hf_nn x)
  have hu2f_int : Integrable (fun x ↦ (u x - 1) ^ 2 * f x) volume := by
    refine (hf_int.const_mul ((bHigh + 1) ^ 2)).mono'
      (((hu_meas.sub measurable_const).pow_const 2).aestronglyMeasurable.mul
        hf_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf_nn x))]
    have hsq : (u x - 1) ^ 2 ≤ (bHigh + 1) ^ 2 := by
      rw [← sq_abs (u x - 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu_abs x) 2
    exact mul_le_mul_of_nonneg_right hsq (hf_nn x)
  have huf_vec : Integrable (fun x ↦ (u x * f x) • x) volume := by
    refine (hm1.const_mul bHigh).mono'
      ((hu_meas.aestronglyMeasurable.mul hf_int.aestronglyMeasurable).smul
        aestronglyMeasurable_id) (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hu_nn x) (hf_nn x)),
      mul_comm ‖x‖ (f x), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hu_le x) (hf_nn x))
      (norm_nonneg x)
  have hf_vec : Integrable (fun x ↦ f x • x) volume := by
    refine hm1.mono' (hf_int.aestronglyMeasurable.smul aestronglyMeasurable_id)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf_nn x), mul_comm]
  have hsub_m1 : Integrable (fun x ↦ ‖x - M‖ * f x) volume := by
    refine (hm1.add (hf_int.const_mul ‖M‖)).mono'
      (((continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).mul
        hf_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hf_nn x))]
    have := mul_le_mul_of_nonneg_right (norm_sub_le x M) (hf_nn x)
    linarith [mul_comm ‖M‖ (f x)]
  have hu_norm1 : Integrable (fun x ↦ (|u x - 1| * ‖x - M‖) * f x) volume := by
    have hmeas : AEStronglyMeasurable (fun x ↦ (|u x - 1| * ‖x - M‖) * f x) volume :=
      (((continuous_abs.measurable.comp
        (hu_meas.sub measurable_const)).aestronglyMeasurable).mul
        (continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).mul
        hf_int.aestronglyMeasurable
    refine (hsub_m1.const_mul (bHigh + 1)).mono' hmeas (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (hf_nn x))]
    calc
      (|u x - 1| * ‖x - M‖) * f x = |u x - 1| * (‖x - M‖ * f x) := by ring
      _ ≤ (bHigh + 1) * (‖x - M‖ * f x) :=
            mul_le_mul_of_nonneg_right (hu_abs x) (mul_nonneg (norm_nonneg _) (hf_nn x))
  have hrem_vec : Integrable (fun x ↦ ((u x - 1) * f x) • (x - M)) volume := by
    refine hu_norm1.mono'
      ((((hu_meas.sub measurable_const).aestronglyMeasurable).mul
        hf_int.aestronglyMeasurable).smul
        (continuous_id.sub continuous_const).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn x)]
    exact le_of_eq (by ring)
  have hconst_vec : Integrable (fun x ↦ ((u x - 1) * f x) • M) volume :=
    ((huf_int.sub hf_int).congr
      (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)).smul_const M
  have hsplit : (∫ x, (u x * f x) • x ∂volume) - firstMoment f =
      (∫ x, ((u x - 1) * f x) • (x - M) ∂volume) + (θ - ρ) • M := by
    have hrew : (fun x ↦ (u x * f x) • x - f x • x) =
        fun x ↦ ((u x - 1) * f x) • (x - M) + ((u x - 1) * f x) • M := by
      funext x
      module
    have hθ : ∫ x, (u x - 1) * f x ∂volume = θ - ρ := by
      have hmass' : ∫ x, f x ∂volume = ρ := hmass
      rw [show (fun x ↦ (u x - 1) * f x) = fun x ↦ u x * f x - f x from funext fun x ↦ by ring,
        integral_sub huf_int hf_int, hmass']
    rw [firstMoment_def, ← integral_sub huf_vec hf_vec, hrew,
      integral_add hrem_vec hconst_vec, integral_smul_const, hθ]
  have hnorm_rem : ‖∫ x, ((u x - 1) * f x) • (x - M) ∂volume‖ ≤
      ∫ x, (|u x - 1| * ‖x - M‖) * f x ∂volume := by
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn x)]
    ring
  have hcs : (∫ x, (|u x - 1| * ‖x - M‖) * f x ∂volume) ^ 2 ≤
      (∫ x, (u x - 1) ^ 2 * f x ∂volume) * speciesVariance ρ f := by
    rw [speciesVariance_def]
    exact integral_abs_mul_norm_sub_sq_le M hf_nn hu2f_int hu_norm1
      (integrable_norm_sub_sq_mul hf_nn hf_int hm2 M)
  exact ⟨huf_int, hu2f_int, huf_vec, hf_vec, hsplit, hnorm_rem, hcs⟩

private lemma gibbs_normalized_weight_props {d : ℕ} {E g : EuclideanSpace ℝ (Fin d) → ℝ}
    {α eMin eMax : ℝ} (hα : 0 ≤ α) (hE_meas : Measurable E) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g volume) (hg_mass : ∫ x, g x ∂volume = 1)
    (hE_low : ∀ x, eMin ≤ E x) (hE_high : ∀ x, E x ≤ eMax) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (gibbsPartition E α g)⁻¹ * Real.exp (-α * E x)
    let bHigh := gibbsUpperFactor α eMin eMax
    Measurable u ∧ (∀ x, 0 ≤ u x) ∧ (∀ x, u x ≤ bHigh) ∧
      (∫ x, u x * g x ∂volume = 1) ∧
      (∫ x, (u x - 1) ^ 2 * g x ∂volume ≤ bHigh - 1) ∧
      weightedConsensusPoint E α g = ∫ x, (u x * g x) • x ∂volume := by
  dsimp only
  set Z := gibbsPartition E α g
  set bHigh := gibbsUpperFactor α eMin eMax
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Z⁻¹ * Real.exp (-α * E x)
  obtain ⟨hZ_low, _⟩ := gibbsPartition_bounds hα hE_meas hg_nn hg_int hg_mass hE_low hE_high
  have hZ_pos : 0 < Z := (Real.exp_pos _).trans_le hZ_low
  have hw_int : Integrable (fun x ↦ Real.exp (-α * E x) * g x) volume :=
    integrable_gibbsWeight hα hE_meas hg_nn hg_int hE_low
  have hu_meas : Measurable u :=
    measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul hE_meas))
  have hu_nn (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ u x :=
    mul_nonneg (inv_nonneg.mpr hZ_pos.le) (Real.exp_nonneg _)
  have hu_le (x : EuclideanSpace ℝ (Fin d)) : u x ≤ bHigh := by
    have hexp : Real.exp (-α * E x) ≤ Real.exp (-α * eMin) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hE_low x) (neg_nonpos.mpr hα))
    calc
      u x = Real.exp (-α * E x) / Z := by dsimp [u]; ring
      _ ≤ Real.exp (-α * eMin) / Real.exp (-α * eMax) :=
            div_le_div₀ (Real.exp_nonneg _) hexp (Real.exp_pos _) hZ_low
      _ = bHigh := by
            rw [← Real.exp_sub, show bHigh = gibbsUpperFactor α eMin eMax from rfl,
              gibbsUpperFactor_def]
            congr 1; ring
  have hug_eq (x : EuclideanSpace ℝ (Fin d)) : u x * g x = Z⁻¹ * (Real.exp (-α * E x) * g x) := by
    dsimp [u]; ring
  have hug_int : Integrable (fun x ↦ u x * g x) volume := by
    simpa only [hug_eq] using hw_int.const_mul Z⁻¹
  have hug_integral : ∫ x, u x * g x ∂volume = 1 := by
    have hZ_eq : (∫ x, Real.exp (-α * E x) * g x ∂volume) = Z := rfl
    calc
      ∫ x, u x * g x ∂volume = ∫ x, Z⁻¹ * (Real.exp (-α * E x) * g x) ∂volume := by
            simp_rw [hug_eq]
      _ = Z⁻¹ * ∫ x, Real.exp (-α * E x) * g x ∂volume := integral_const_mul _ _
      _ = Z⁻¹ * Z := by rw [hZ_eq]
      _ = 1 := inv_mul_cancel₀ hZ_pos.ne'
  have hu_sq_g_int : Integrable (fun x ↦ u x ^ 2 * g x) volume := by
    refine (hg_int.const_mul (bHigh ^ 2)).mono'
      ((hu_meas.pow_const 2).aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hg_nn x))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hu_nn x) (hu_le x) 2) (hg_nn x)
  have hu2_le : ∫ x, (u x - 1) ^ 2 * g x ∂volume ≤ bHigh - 1 := by
    have hrew : (fun x ↦ (u x - 1) ^ 2 * g x) =
        fun x ↦ (u x ^ 2 * g x - 2 * (u x * g x)) + g x := by
      funext x; ring
    have hsq_le : ∫ x, u x ^ 2 * g x ∂volume ≤ bHigh := by
      calc
        ∫ x, u x ^ 2 * g x ∂volume ≤ ∫ x, bHigh * (u x * g x) ∂volume := by
            refine integral_mono hu_sq_g_int (hug_int.const_mul bHigh) fun x ↦ ?_
            rw [show u x ^ 2 * g x = u x * (u x * g x) by ring]
            exact mul_le_mul_of_nonneg_right (hu_le x) (mul_nonneg (hu_nn x) (hg_nn x))
        _ = bHigh * ∫ x, u x * g x ∂volume := integral_const_mul _ _
        _ = bHigh := by rw [hug_integral, mul_one]
    have h1 : ∫ x, (u x ^ 2 * g x - 2 * (u x * g x)) + g x ∂volume =
        (∫ x, u x ^ 2 * g x - 2 * (u x * g x) ∂volume) + ∫ x, g x ∂volume :=
      integral_add (hu_sq_g_int.sub (hug_int.const_mul 2)) hg_int
    have h2 : ∫ x, u x ^ 2 * g x - 2 * (u x * g x) ∂volume =
        (∫ x, u x ^ 2 * g x ∂volume) - ∫ x, 2 * (u x * g x) ∂volume :=
      integral_sub hu_sq_g_int (hug_int.const_mul 2)
    rw [hrew, h1, h2, integral_const_mul, hug_integral, hg_mass]
    linarith
  have hxHat_eq : weightedConsensusPoint E α g = ∫ x, (u x * g x) • x ∂volume := by
    have hrew : (fun x ↦ (u x * g x) • x) =
        fun x ↦ Z⁻¹ • ((Real.exp (-α * E x) * g x) • x) := by
      funext x; dsimp only [u]; rw [smul_smul, mul_assoc]
    rw [hrew, integral_smul, weightedConsensusPoint_def]
  exact ⟨hu_meas, hu_nn, hu_le, hug_integral, hu2_le, hxHat_eq⟩

private lemma solution_time_slice_props {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F ν_L σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_L σ_F f₀ f₁)
    {t : ℝ} (ht : 0 ≤ t) :
    0 < stationaryFollowerFraction π_LF π_FL ∧
      0 < stationaryLeaderFraction π_LF π_FL ∧
      stationaryFollowerFraction π_LF π_FL + stationaryLeaderFraction π_LF π_FL = 1 ∧
      IsNormalizedTwoSpecies (f₀ t) (f₁ t)
        (stationaryFollowerFraction π_LF π_FL)
        (stationaryLeaderFraction π_LF π_FL) ∧
      Integrable (fun x ↦ ‖x‖ * f₀ t x) volume ∧
      Integrable (fun x ↦ ‖x‖ * f₁ t x) volume ∧
      Integrable (fun x ↦ ‖x‖ ^ 2 * f₀ t x) volume ∧
      Integrable (fun x ↦ ‖x‖ ^ 2 * f₁ t x) volume :=
  ⟨stationary_follower_pos hsol.π_LF_pos hsol.π_FL_pos,
    stationary_leader_pos hsol.π_LF_pos hsol.π_FL_pos,
    (stationary_fractions_pos_and_sum hsol.π_LF_pos hsol.π_FL_pos).2.2,
    hsol.normalized t ht, integrable_norm_f₀ hsol ht, integrable_norm_f₁ hsol ht,
    hsol.integrable_poly_f₀ t ht 2 (by norm_num), hsol.integrable_poly_f₁ t ht 2 (by norm_num)⟩

/-- Sharp unconditional-diagonal differential inequality for `W(t) = ‖M₀(t) - M₁(t)‖^2`:
`W'(t) ≤ (ν_F^2 (b_{\underline{\mathcal{E}}} - 1) / ((π_FL + π_LF + ν_F) ρ₁^2)) V(t) -
(π_FL + π_LF + ν_F) W(t)`. -/
theorem corollary1_derivWithin_meanDiff_sq_le {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F σ_F eMin eMax : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_F σ_F f₀ f₁)
    (hE_low : ∀ x, eMin ≤ E x) (hE_high : ∀ x, E x ≤ eMax)
    {t : ℝ} (ht : 0 ≤ t) :
    let ρ₀ := stationaryFollowerFraction π_LF π_FL
    let ρ₁ := stationaryLeaderFraction π_LF π_FL
    let bHigh := gibbsUpperFactor α eMin eMax
    derivWithin (fun s ↦ ‖normFirstMoment ρ₀ (f₀ s) - normFirstMoment ρ₁ (f₁ s)‖ ^ 2) (Ici 0) t ≤
      (ν_F ^ 2 * (bHigh - 1) / ((π_FL + π_LF + ν_F) * ρ₁ ^ 2)) *
          totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t) -
        (π_FL + π_LF + ν_F) *
          ‖normFirstMoment ρ₀ (f₀ t) - normFirstMoment ρ₁ (f₁ t)‖ ^ 2 := by
  obtain ⟨hρ₀_pos, hρ₁_pos, hsum, hnorm_t, hm1₀_t, hm1₁_t, hm2₀_t, hm2₁_t⟩ :=
    solution_time_slice_props hsol ht
  set ρ₀ := stationaryFollowerFraction π_LF π_FL
  set ρ₁ := stationaryLeaderFraction π_LF π_FL
  set M₀ := normFirstMoment ρ₀ (f₀ t)
  set M₁ := normFirstMoment ρ₁ (f₁ t)
  set g := totalDensity (f₀ t) (f₁ t)
  set xHat := weightedConsensusPoint E α g
  set m := totalFirstMoment (f₀ t) (f₁ t)
  set bHigh := gibbsUpperFactor α eMin eMax
  set γ := π_FL + π_LF + ν_F
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith [hsol.π_FL_pos, hsol.π_LF_pos, hsol.ν_F_nonneg]
  have hd_eq := corollary1_hasDerivWithinAt_meanDiff_sq hsol ht
  dsimp only
  rw [hd_eq.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (gibbsPartition E α g)⁻¹ * Real.exp (-α * E x)
  obtain ⟨hu_meas, hu_nn, hu_le, hug_int, hu2_le, hxHat_eq⟩ :=
    gibbs_normalized_weight_props hsol.α_pos.le hsol.measurable_E hnorm_t.totalDensity_nonneg
      hnorm_t.integrable_totalDensity hnorm_t.mass_totalDensity_eq_one hE_low hE_high
  obtain ⟨hu0_int, hu20_int, hu0_vec, _, hsplit₀, hnorm_R₀, hcs₀⟩ :=
    species_gibbs_deviation_parts hu_meas hu_nn hu_le hnorm_t.f₀_nonneg hnorm_t.integrable_f₀
      hm1₀_t hm2₀_t hnorm_t.mass_f₀_eq
  obtain ⟨hu1_int, hu21_int, hu1_vec, _, hsplit₁, hnorm_R₁, hcs₁⟩ :=
    species_gibbs_deviation_parts hu_meas hu_nn hu_le hnorm_t.f₁_nonneg hnorm_t.integrable_f₁
      hm1₁_t hm2₁_t hnorm_t.mass_f₁_eq
  set θ₀ := ∫ x, u x * f₀ t x ∂volume
  set θ₁ := ∫ x, u x * f₁ t x ∂volume
  have hθ₀_nn : 0 ≤ θ₀ := integral_nonneg fun x ↦ mul_nonneg (hu_nn x) (hnorm_t.f₀_nonneg x)
  have hθ_sum : θ₀ + θ₁ = 1 := by
    rw [← integral_add hu0_int hu1_int]
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hug_int
    dsimp only [g, totalDensity_def]; ring
  have hxHat_sub_m :
      xHat - m =
        (∫ x, ((u x - 1) * f₀ t x) • (x - M₀) ∂volume) +
          (∫ x, ((u x - 1) * f₁ t x) • (x - M₁) ∂volume) +
          (θ₀ - ρ₀) • (M₀ - M₁) := by
    have hxHat_split : xHat = (∫ x, (u x * f₀ t x) • x ∂volume) +
        ∫ x, (u x * f₁ t x) • x ∂volume := by
      rw [show xHat = weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t)) from rfl,
        hxHat_eq, ← integral_add hu0_vec hu1_vec]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [g, totalDensity_def]
      rw [mul_add, add_smul]
    have hθ₁_eq : θ₁ - ρ₁ = -(θ₀ - ρ₀) := by linarith
    calc
      xHat - m = ((∫ x, (u x * f₀ t x) • x ∂volume) - firstMoment (f₀ t)) +
          ((∫ x, (u x * f₁ t x) • x ∂volume) - firstMoment (f₁ t)) := by
            rw [hxHat_split, show m = firstMoment (f₀ t) + firstMoment (f₁ t) from rfl]; abel
      _ = ((∫ x, ((u x - 1) * f₀ t x) • (x - M₀) ∂volume) + (θ₀ - ρ₀) • M₀) +
            ((∫ x, ((u x - 1) * f₁ t x) • (x - M₁) ∂volume) + (θ₁ - ρ₁) • M₁) := by
            rw [hsplit₀, hsplit₁]
      _ = (∫ x, ((u x - 1) * f₀ t x) • (x - M₀) ∂volume) +
            (∫ x, ((u x - 1) * f₁ t x) • (x - M₁) ∂volume) + (θ₀ - ρ₀) • (M₀ - M₁) := by
            rw [hθ₁_eq]; module
  set R₀ := ∫ x, ((u x - 1) * f₀ t x) • (x - M₀) ∂volume
  set R₁ := ∫ x, ((u x - 1) * f₁ t x) • (x - M₁) ∂volume
  set B₀ := ∫ x, (|u x - 1| * ‖x - M₀‖) * f₀ t x ∂volume
  set B₁ := ∫ x, (|u x - 1| * ‖x - M₁‖) * f₁ t x ∂volume
  set A₀ := ∫ x, (u x - 1) ^ 2 * f₀ t x ∂volume
  set A₁ := ∫ x, (u x - 1) ^ 2 * f₁ t x ∂volume
  set V := totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t)
  have hA₀_nn : 0 ≤ A₀ := integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hnorm_t.f₀_nonneg x)
  have hA₁_nn : 0 ≤ A₁ := integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hnorm_t.f₁_nonneg x)
  have hB₀_nn : 0 ≤ B₀ :=
    integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (hnorm_t.f₀_nonneg x)
  have hB₁_nn : 0 ≤ B₁ :=
    integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (hnorm_t.f₁_nonneg x)
  have hv₀_nn := speciesVariance_nonneg ρ₀ hnorm_t.f₀_nonneg
  have hv₁_nn := speciesVariance_nonneg ρ₁ hnorm_t.f₁_nonneg
  have hB_sq : (B₀ + B₁) ^ 2 ≤ (bHigh - 1) * V := by
    have hsum_A : A₀ + A₁ ≤ bHigh - 1 := by
      have heq : A₀ + A₁ = ∫ x, (u x - 1) ^ 2 * g x ∂volume := by
        rw [← integral_add hu20_int hu21_int]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [g, totalDensity_def]; ring
      exact heq ▸ hu2_le
    have hAB := add_sq_le_add_mul_add_of_sq_le hA₀_nn hA₁_nn hB₀_nn hB₁_nn hv₀_nn hv₁_nn hcs₀ hcs₁
    have hV_eq : speciesVariance ρ₀ (f₀ t) + speciesVariance ρ₁ (f₁ t) = V := rfl
    rw [hV_eq] at hAB
    exact hAB.trans (mul_le_mul_of_nonneg_right hsum_A (add_nonneg hv₀_nn hv₁_nn))
  have hinner_eq : inner ℝ (M₀ - M₁) (xHat - m) =
      inner ℝ (M₀ - M₁) R₀ + inner ℝ (M₀ - M₁) R₁ + (θ₀ - ρ₀) * ‖M₀ - M₁‖ ^ 2 := by
    rw [hxHat_sub_m, inner_add_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hdiag_le :
      -2 * (π_FL + π_LF + ν_F / ρ₁) * ‖M₀ - M₁‖ ^ 2 -
          (2 * ν_F / ρ₁) * ((θ₀ - ρ₀) * ‖M₀ - M₁‖ ^ 2) ≤
        -2 * γ * ‖M₀ - M₁‖ ^ 2 := by
    have hcoeff : 2 * (π_FL + π_LF + ν_F / ρ₁) + (2 * ν_F / ρ₁) * (θ₀ - ρ₀) =
        2 * γ + 2 * (ν_F / ρ₁) * θ₀ := by
      have hρ : 1 - ρ₀ = ρ₁ := by linarith [hsum]
      have hν_eq : ν_F / ρ₁ + (ν_F / ρ₁) * (θ₀ - ρ₀) = ν_F + (ν_F / ρ₁) * θ₀ := by
        calc
          ν_F / ρ₁ + (ν_F / ρ₁) * (θ₀ - ρ₀)
            = (ν_F / ρ₁) * (1 - ρ₀) + (ν_F / ρ₁) * θ₀ := by ring
          _ = (ν_F / ρ₁) * ρ₁ + (ν_F / ρ₁) * θ₀ := by rw [hρ]
          _ = ν_F + (ν_F / ρ₁) * θ₀ := by rw [div_mul_cancel₀ _ hρ₁_pos.ne']
      calc
        2 * (π_FL + π_LF + ν_F / ρ₁) + (2 * ν_F / ρ₁) * (θ₀ - ρ₀)
          = 2 * (π_FL + π_LF) + 2 * (ν_F / ρ₁ + (ν_F / ρ₁) * (θ₀ - ρ₀)) := by ring
        _ = 2 * (π_FL + π_LF) + 2 * (ν_F + (ν_F / ρ₁) * θ₀) := by rw [hν_eq]
        _ = 2 * γ + 2 * (ν_F / ρ₁) * θ₀ := by dsimp only [γ]; ring
    have hextra : 0 ≤ 2 * (ν_F / ρ₁) * θ₀ * ‖M₀ - M₁‖ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (div_nonneg hsol.ν_F_nonneg hρ₁_pos.le))
        hθ₀_nn) (sq_nonneg _)
    nlinarith [hcoeff, hextra]
  have hrem_bound :
      -(2 * ν_F / ρ₁) * (inner ℝ (M₀ - M₁) R₀ + inner ℝ (M₀ - M₁) R₁) ≤
        γ * ‖M₀ - M₁‖ ^ 2 + (ν_F ^ 2 * (bHigh - 1) / (γ * ρ₁ ^ 2)) * V := by
    have h1 : -(inner ℝ (M₀ - M₁) R₀ + inner ℝ (M₀ - M₁) R₁) ≤
        ‖M₀ - M₁‖ * (B₀ + B₁) := by
      have hi₀ : -inner ℝ (M₀ - M₁) R₀ ≤ ‖M₀ - M₁‖ * B₀ :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left hnorm_R₀ (norm_nonneg _)))
      have hi₁ : -inner ℝ (M₀ - M₁) R₁ ≤ ‖M₀ - M₁‖ * B₁ :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left hnorm_R₁ (norm_nonneg _)))
      linarith
    have h2 : -(2 * ν_F / ρ₁) * (inner ℝ (M₀ - M₁) R₀ + inner ℝ (M₀ - M₁) R₁) ≤
        (2 * ν_F / ρ₁) * (‖M₀ - M₁‖ * (B₀ + B₁)) := by
      have hcoeff_nn : 0 ≤ 2 * ν_F / ρ₁ :=
        div_nonneg (mul_nonneg zero_le_two hsol.ν_F_nonneg) hρ₁_pos.le
      calc
        -(2 * ν_F / ρ₁) * (inner ℝ (M₀ - M₁) R₀ + inner ℝ (M₀ - M₁) R₁)
          = (2 * ν_F / ρ₁) * (-(inner ℝ (M₀ - M₁) R₀ + inner ℝ (M₀ - M₁) R₁)) := by ring
        _ ≤ (2 * ν_F / ρ₁) * (‖M₀ - M₁‖ * (B₀ + B₁)) := mul_le_mul_of_nonneg_left h1 hcoeff_nn
    have hyoung : 2 * γ * ρ₁ * ν_F * (B₀ + B₁) * ‖M₀ - M₁‖ ≤
        γ ^ 2 * ρ₁ ^ 2 * ‖M₀ - M₁‖ ^ 2 + ν_F ^ 2 * ((bHigh - 1) * V) := by
      have hsq : 0 ≤ (γ * ρ₁ * ‖M₀ - M₁‖ - ν_F * (B₀ + B₁)) ^ 2 := sq_nonneg _
      have hnu : ν_F ^ 2 * (B₀ + B₁) ^ 2 ≤ ν_F ^ 2 * ((bHigh - 1) * V) :=
        mul_le_mul_of_nonneg_left hB_sq (sq_nonneg ν_F)
      linarith
    have hden_pos : 0 < γ * ρ₁ ^ 2 := mul_pos hγ_pos (sq_pos_of_pos hρ₁_pos)
    have hdiv := div_le_div_of_nonneg_right hyoung hden_pos.le
    have hlhs : (2 * γ * ρ₁ * ν_F * (B₀ + B₁) * ‖M₀ - M₁‖) / (γ * ρ₁ ^ 2) =
        (2 * ν_F / ρ₁) * (‖M₀ - M₁‖ * (B₀ + B₁)) := by
      field_simp [hγ_pos.ne', hρ₁_pos.ne']
    have hrhs : (γ ^ 2 * ρ₁ ^ 2 * ‖M₀ - M₁‖ ^ 2 + ν_F ^ 2 * ((bHigh - 1) * V)) / (γ * ρ₁ ^ 2) =
        γ * ‖M₀ - M₁‖ ^ 2 + (ν_F ^ 2 * (bHigh - 1) / (γ * ρ₁ ^ 2)) * V := by
      field_simp [hγ_pos.ne', hρ₁_pos.ne']
    rw [hlhs, hrhs] at hdiv
    exact h2.trans hdiv
  rw [hinner_eq]
  linarith [hdiag_le, hrem_bound]

/-- Exponential decay helper on `[0, ∞)`: if `L : ℝ → ℝ` is differentiable on `Ici 0` with
`derivWithin L (Ici 0) t ≤ -μ₀ * L t` for all `t ≥ 0`, then `L t ≤ L 0 * Real.exp (-μ₀ * t)`. -/
private lemma exp_decay_of_derivWithin_le {L : ℝ → ℝ} {μ₀ : ℝ}
    (hdiff : ∀ t : ℝ, 0 ≤ t → DifferentiableWithinAt ℝ L (Ici 0) t)
    (hbound : ∀ t : ℝ, 0 ≤ t → derivWithin L (Ici 0) t ≤ -μ₀ * L t)
    {t : ℝ} (ht : 0 ≤ t) :
    L t ≤ L 0 * Real.exp (-μ₀ * t) := by
  let g : ℝ → ℝ := fun s ↦ L s * Real.exp (μ₀ * s)
  have hexp_diff (s : ℝ) : DifferentiableAt ℝ (fun u : ℝ ↦ Real.exp (μ₀ * u)) s :=
    (Real.differentiable_exp.comp (differentiable_id.const_mul μ₀)).differentiableAt
  have hg_anti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s (hs : 0 ≤ s) ↦
        ((hdiff s hs).mul (hexp_diff s).differentiableWithinAt).continuousWithinAt)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Ici] at hs
      have hg_diff : DifferentiableWithinAt ℝ g (Ici 0) s :=
        (hdiff s hs.le).mul (hexp_diff s).differentiableWithinAt
      exact hg_diff.mono interior_subset
    · rw [interior_Ici] at hs
      have hds : HasDerivWithinAt g
          (derivWithin L (Ici 0) s * Real.exp (μ₀ * s) + L s * (μ₀ * Real.exp (μ₀ * s)))
          (Ici 0) s := by
        have hL := (hdiff s hs.le).hasDerivWithinAt
        have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (μ₀ * u)) (μ₀ * Real.exp (μ₀ * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul μ₀).exp
        exact hL.mul hexp.hasDerivWithinAt
      have hnhds : Ici (0 : ℝ) ∈ 𝓝 s :=
        Filter.mem_of_superset (Ioi_mem_nhds hs) Ioi_subset_Ici_self
      have hds_at : HasDerivAt g
          (derivWithin L (Ici 0) s * Real.exp (μ₀ * s) + L s * (μ₀ * Real.exp (μ₀ * s))) s :=
        hds.hasDerivAt hnhds
      rw [hds_at.deriv]
      have hb := hbound s hs.le
      have hexp_pos : 0 < Real.exp (μ₀ * s) := Real.exp_pos _
      nlinarith
  have hle := hg_anti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  dsimp only [g] at hle
  rw [mul_zero, Real.exp_zero, mul_one] at hle
  calc
    L t = L t * Real.exp (μ₀ * t) * Real.exp (-μ₀ * t) := by
          rw [mul_assoc, ← Real.exp_add]
          have : μ₀ * t + -μ₀ * t = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
    _ ≤ L 0 * Real.exp (-μ₀ * t) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- Explicit Lyapunov weight `κ > 0` coupling `V(t)` and `‖M₀(t) - M₁(t)‖^2` in Corollary 1. -/
noncomputable def hurwitzLyapunovWeight (kind : DiffusionKind) (d : ℕ)
    (α π_LF π_FL ν_F σ_F eMin eMax : ℝ) : ℝ :=
  let ρ₀ := stationaryFollowerFraction π_LF π_FL
  let ρ₁ := stationaryLeaderFraction π_LF π_FL
  let σTilde := effectiveDiffusionCoeff kind d σ_F α eMin eMax
  let bHigh := gibbsUpperFactor α eMin eMax
  let a₁₁ := 2 * ν_F - σTilde
  let a₁₂ := σTilde * ρ₀ * ρ₁ + π_LF * ρ₁ + π_FL * ρ₀
  let a₂₁ := ν_F ^ 2 * (bHigh - 1) / ((π_FL + π_LF + ν_F) * ρ₁ ^ 2)
  let a₂₂ := π_FL + π_LF + ν_F
  (a₂₁ / a₁₁ + a₂₂ / a₁₂) / 2

/-- Explicit exponential decay rate `μ₀ > 0` of the coupled Lyapunov functional
`κ V(t) + ‖M₀(t) - M₁(t)‖^2` in Corollary 1. -/
noncomputable def hurwitzDecayRate (kind : DiffusionKind) (d : ℕ)
    (α π_LF π_FL ν_F σ_F eMin eMax : ℝ) : ℝ :=
  let ρ₀ := stationaryFollowerFraction π_LF π_FL
  let ρ₁ := stationaryLeaderFraction π_LF π_FL
  let σTilde := effectiveDiffusionCoeff kind d σ_F α eMin eMax
  let bHigh := gibbsUpperFactor α eMin eMax
  let a₁₁ := 2 * ν_F - σTilde
  let a₁₂ := σTilde * ρ₀ * ρ₁ + π_LF * ρ₁ + π_FL * ρ₀
  let a₂₁ := ν_F ^ 2 * (bHigh - 1) / ((π_FL + π_LF + ν_F) * ρ₁ ^ 2)
  let a₂₂ := π_FL + π_LF + ν_F
  let κ := hurwitzLyapunovWeight kind d α π_LF π_FL ν_F σ_F eMin eMax
  min ((κ * a₁₁ - a₂₁) / κ) (a₂₂ - κ * a₁₂)

private lemma differentiableWithinAt_totalSubpopVariance {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_F σ_F f₀ f₁)
    {t : ℝ} (ht : 0 ≤ t) :
    let ρ₀ := stationaryFollowerFraction π_LF π_FL
    let ρ₁ := stationaryLeaderFraction π_LF π_FL
    DifferentiableWithinAt ℝ (fun s ↦ totalSubpopVariance ρ₀ ρ₁ (f₀ s) (f₁ s)) (Ici 0) t := by
  set ρ₀ := stationaryFollowerFraction π_LF π_FL
  set ρ₁ := stationaryLeaderFraction π_LF π_FL
  have hρ₀_pos := stationary_follower_pos hsol.π_LF_pos hsol.π_FL_pos
  have hρ₁_pos := stationary_leader_pos hsol.π_LF_pos hsol.π_FL_pos
  have hd₀ := hasDerivWithinAt_speciesVariance hρ₀_pos.ne'
    (fun s hs ↦ (hsol.normalized s hs).f₀_nonneg)
    (fun s hs ↦ (hsol.normalized s hs).integrable_f₀)
    (fun s hs ↦ integrable_norm_f₀ hsol hs)
    (fun s hs ↦ hsol.integrable_poly_f₀ s hs 2 (by norm_num))
    (fun s hs ↦ (hsol.normalized s hs).mass_f₀_eq)
    ⟨_, hsol.hasDerivWithinAt_m₀ ht⟩
    (hsol.hasDerivWithinAt_centered_sq_f₀ ht (normFirstMoment ρ₀ (f₀ t)))
  have hd₁ := hasDerivWithinAt_speciesVariance hρ₁_pos.ne'
    (fun s hs ↦ (hsol.normalized s hs).f₁_nonneg)
    (fun s hs ↦ (hsol.normalized s hs).integrable_f₁)
    (fun s hs ↦ integrable_norm_f₁ hsol hs)
    (fun s hs ↦ hsol.integrable_poly_f₁ s hs 2 (by norm_num))
    (fun s hs ↦ (hsol.normalized s hs).mass_f₁_eq)
    ⟨_, hsol.hasDerivWithinAt_m₁ ht⟩
    (hsol.hasDerivWithinAt_centered_sq_f₁ ht (normFirstMoment ρ₁ (f₁ t)))
  exact (hd₀.add hd₁).differentiableWithinAt

/-- Explicit version of **Corollary 1**: with
`κ = hurwitzLyapunovWeight ... > 0` and `μ₀ = hurwitzDecayRate ... > 0`, the Lyapunov
functional `κ V(t) + ‖M₀(t) - M₁(t)‖^2` decays at rate `exp(-μ₀ t)`. -/
theorem corollary1_exponential_decay_explicit {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F σ_F eMin eMax : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_F σ_F f₀ f₁)
    (hE_low : ∀ x, eMin ≤ E x) (hE_high : ∀ x, E x ≤ eMax)
    (hhur : IsHurwitzMomentParams kind d α π_LF π_FL ν_F σ_F eMin eMax) :
    let ρ₀ := stationaryFollowerFraction π_LF π_FL
    let ρ₁ := stationaryLeaderFraction π_LF π_FL
    let κ := hurwitzLyapunovWeight kind d α π_LF π_FL ν_F σ_F eMin eMax
    let μ₀ := hurwitzDecayRate kind d α π_LF π_FL ν_F σ_F eMin eMax
    0 < κ ∧ 0 < μ₀ ∧
      (∀ t : ℝ, 0 ≤ t →
        κ * totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t) +
            ‖normFirstMoment ρ₀ (f₀ t) - normFirstMoment ρ₁ (f₁ t)‖ ^ 2 ≤
          (κ * totalSubpopVariance ρ₀ ρ₁ (f₀ 0) (f₁ 0) +
            ‖normFirstMoment ρ₀ (f₀ 0) - normFirstMoment ρ₁ (f₁ 0)‖ ^ 2) *
            Real.exp (-μ₀ * t)) ∧
      Tendsto (fun t : ℝ ↦ ‖normFirstMoment ρ₀ (f₀ t) - normFirstMoment ρ₁ (f₁ t)‖ ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t)) atTop (𝓝 0) := by
  set ρ₀ := stationaryFollowerFraction π_LF π_FL
  set ρ₁ := stationaryLeaderFraction π_LF π_FL
  set σTilde := effectiveDiffusionCoeff kind d σ_F α eMin eMax
  set bHigh := gibbsUpperFactor α eMin eMax
  set a₁₁ := 2 * ν_F - σTilde
  set a₁₂ := σTilde * ρ₀ * ρ₁ + π_LF * ρ₁ + π_FL * ρ₀
  set a₂₁ := ν_F ^ 2 * (bHigh - 1) / ((π_FL + π_LF + ν_F) * ρ₁ ^ 2)
  set a₂₂ := π_FL + π_LF + ν_F
  have ha₁₁ : 0 < a₁₁ := hhur.diag_variance_pos
  have ha₂₂ : 0 < a₂₂ := hhur.diag_mean_pos
  have hdet : a₁₂ * a₂₁ < a₁₁ * a₂₂ := hhur.det_pos
  have hρ₀_pos : 0 < ρ₀ := stationary_follower_pos hsol.π_LF_pos hsol.π_FL_pos
  have hρ₁_pos : 0 < ρ₁ := stationary_leader_pos hsol.π_LF_pos hsol.π_FL_pos
  have ha₁₂_pos : 0 < a₁₂ := by
    have h1 : 0 ≤ σTilde * ρ₀ * ρ₁ :=
      mul_nonneg
        (mul_nonneg (effectiveDiffusionCoeff_nonneg kind d σ_F α eMin eMax) hρ₀_pos.le)
        hρ₁_pos.le
    have h2 : 0 < π_LF * ρ₁ := mul_pos hsol.π_LF_pos hρ₁_pos
    have h3 : 0 < π_FL * ρ₀ := mul_pos hsol.π_FL_pos hρ₀_pos
    dsimp only [a₁₂]; linarith
  have hbHigh_ge_one : 1 ≤ bHigh := by
    rw [show bHigh = gibbsUpperFactor α eMin eMax from rfl, gibbsUpperFactor_def, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr
      (mul_nonneg hsol.α_pos.le (sub_nonneg.mpr ((hE_low 0).trans (hE_high 0))))
  have ha₂₁_nn : 0 ≤ a₂₁ :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hbHigh_ge_one))
      (mul_nonneg ha₂₂.le (sq_nonneg _))
  set κ := hurwitzLyapunovWeight kind d α π_LF π_FL ν_F σ_F eMin eMax
  have hκ_eq : κ = (a₂₁ / a₁₁ + a₂₂ / a₁₂) / 2 := rfl
  have hκ_pos : 0 < κ := by
    have h1 : 0 ≤ a₂₁ / a₁₁ := div_nonneg ha₂₁_nn ha₁₁.le
    have h2 : 0 < a₂₂ / a₁₂ := div_pos ha₂₂ ha₁₂_pos
    rw [hκ_eq]; linarith
  have hκ_low : a₂₁ / a₁₁ < κ := by
    have hlt : a₂₁ / a₁₁ < a₂₂ / a₁₂ := by
      rw [div_lt_div_iff₀ ha₁₁ ha₁₂_pos]
      linarith [mul_comm a₂₁ a₁₂]
    rw [hκ_eq]; linarith
  have hκ_high : κ < a₂₂ / a₁₂ := by
    have hlt : a₂₁ / a₁₁ < a₂₂ / a₁₂ := by
      rw [div_lt_div_iff₀ ha₁₁ ha₁₂_pos]
      linarith [mul_comm a₂₁ a₁₂]
    rw [hκ_eq]; linarith
  have hcV : 0 < κ * a₁₁ - a₂₁ := by
    have := (div_lt_iff₀ ha₁₁).mp hκ_low
    linarith
  have hcW : 0 < a₂₂ - κ * a₁₂ := by
    have := (lt_div_iff₀ ha₁₂_pos).mp hκ_high
    linarith
  set μ₀ := hurwitzDecayRate kind d α π_LF π_FL ν_F σ_F eMin eMax
  have hμ₀_eq : μ₀ = min ((κ * a₁₁ - a₂₁) / κ) (a₂₂ - κ * a₁₂) := rfl
  have hμ₀_pos : 0 < μ₀ := by
    rw [hμ₀_eq]
    exact lt_min (div_pos hcV hκ_pos) hcW
  let V : ℝ → ℝ := fun t ↦ totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t)
  let W : ℝ → ℝ := fun t ↦ ‖normFirstMoment ρ₀ (f₀ t) - normFirstMoment ρ₁ (f₁ t)‖ ^ 2
  let L : ℝ → ℝ := fun t ↦ κ * V t + W t
  have hV_diff (t : ℝ) (ht : 0 ≤ t) : DifferentiableWithinAt ℝ V (Ici 0) t :=
    differentiableWithinAt_totalSubpopVariance hsol ht
  have hW_diff (t : ℝ) (ht : 0 ≤ t) : DifferentiableWithinAt ℝ W (Ici 0) t :=
    (corollary1_hasDerivWithinAt_meanDiff_sq hsol ht).differentiableWithinAt
  have hL_bound (t : ℝ) (ht : 0 ≤ t) : derivWithin L (Ici 0) t ≤ -μ₀ * L t := by
    have hV_d := prop1_derivWithin_totalSubpopVariance_le hsol hE_low hE_high ht
    have hW_d := corollary1_derivWithin_meanDiff_sq_le hsol hE_low hE_high ht
    dsimp only at hV_d hW_d
    have hL_eq :
        derivWithin L (Ici 0) t = κ * derivWithin V (Ici 0) t + derivWithin W (Ici 0) t := by
      have hdL :
          HasDerivWithinAt L (κ * derivWithin V (Ici 0) t + derivWithin W (Ici 0) t) (Ici 0) t :=
        (((hV_diff t ht).hasDerivWithinAt).const_mul κ).add ((hW_diff t ht).hasDerivWithinAt)
      exact hdL.derivWithin (uniqueDiffOn_Ici 0 t ht)
    rw [hL_eq]
    have hμV : μ₀ ≤ (κ * a₁₁ - a₂₁) / κ := by rw [hμ₀_eq]; exact min_le_left _ _
    have hμW : μ₀ ≤ a₂₂ - κ * a₁₂ := by rw [hμ₀_eq]; exact min_le_right _ _
    have hV_nn : 0 ≤ V t :=
      totalSubpopVariance_nonneg ρ₀ ρ₁ (hsol.normalized t ht).f₀_nonneg
        (hsol.normalized t ht).f₁_nonneg
    have hW_nn : 0 ≤ W t := sq_nonneg _
    have h1 : μ₀ * κ ≤ κ * a₁₁ - a₂₁ := (le_div_iff₀ hκ_pos).mp hμV
    have h2 : μ₀ * (κ * V t + W t) ≤ (κ * a₁₁ - a₂₁) * V t + (a₂₂ - κ * a₁₂) * W t := by
      nlinarith
    have hV_d' : derivWithin V (Ici 0) t ≤ -a₁₁ * V t + a₁₂ * W t := by
      dsimp only [V, W, a₁₁, a₁₂, σTilde, ρ₀, ρ₁]
      linarith [hV_d]
    have hW_d' : derivWithin W (Ici 0) t ≤ a₂₁ * V t - a₂₂ * W t := by
      dsimp only [V, W, a₂₁, a₂₂, bHigh, ρ₀, ρ₁]
      linarith [hW_d]
    dsimp only [L]
    nlinarith [hκ_pos]
  have hdecay (t : ℝ) (ht : 0 ≤ t) : L t ≤ L 0 * Real.exp (-μ₀ * t) :=
    exp_decay_of_derivWithin_le (L := L)
      (fun s hs ↦ ((hV_diff s hs).const_mul κ).add (hW_diff s hs))
      hL_bound ht
  have hexp_tendsto : Tendsto (fun t : ℝ ↦ L 0 * Real.exp (-μ₀ * t)) atTop (𝓝 0) := by
    have h1 := Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hμ₀_pos)
    have hlin : Tendsto (fun t : ℝ ↦ -μ₀ * t) atTop atBot :=
      h1.congr fun t ↦ by dsimp [Function.comp_def]; ring
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (L 0)
  refine ⟨hκ_pos, hμ₀_pos, hdecay, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tendsto ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      exact sq_nonneg _
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hV_nn := totalSubpopVariance_nonneg ρ₀ ρ₁ (hsol.normalized t ht).f₀_nonneg
        (hsol.normalized t ht).f₁_nonneg
      have hL_le := hdecay t ht
      dsimp only [L, V, W] at hL_le
      nlinarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hexp_tendsto.div_const κ) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact totalSubpopVariance_nonneg ρ₀ ρ₁ (hsol.normalized t ht).f₀_nonneg
        (hsol.normalized t ht).f₁_nonneg
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hL_le := hdecay t ht
      dsimp only [L, V, W] at hL_le
      have hW_nn : 0 ≤ ‖normFirstMoment ρ₀ (f₀ t) - normFirstMoment ρ₁ (f₁ t)‖ ^ 2 := sq_nonneg _
      rw [le_div_iff₀ hκ_pos]
      have hexp_neg : Real.exp (-(μ₀ * t)) = Real.exp (-μ₀ * t) := by congr 1; ring
      have hcomm : totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t) * κ =
          κ * totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t) := mul_comm _ _
      rw [hexp_neg]
      linarith

/-- **Corollary 1**: under `IsMeanFieldGCBOSolution`, `ν_L = ν_F`, and
`IsHurwitzMomentParams`, there exist explicit positive constants `κ > 0` and `μ₀ > 0` such
that both `V(t)` and `‖M₀(t) - M₁(t)‖^2` decay exponentially to `0` as `t → ∞`. -/
theorem corollary1_exponential_decay {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F σ_F eMin eMax : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_F σ_F f₀ f₁)
    (hE_low : ∀ x, eMin ≤ E x) (hE_high : ∀ x, E x ≤ eMax)
    (hhur : IsHurwitzMomentParams kind d α π_LF π_FL ν_F σ_F eMin eMax) :
    let ρ₀ := stationaryFollowerFraction π_LF π_FL
    let ρ₁ := stationaryLeaderFraction π_LF π_FL
    ∃ (κ μ₀ : ℝ), 0 < κ ∧ 0 < μ₀ ∧
      (∀ t : ℝ, 0 ≤ t →
        κ * totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t) +
            ‖normFirstMoment ρ₀ (f₀ t) - normFirstMoment ρ₁ (f₁ t)‖ ^ 2 ≤
          (κ * totalSubpopVariance ρ₀ ρ₁ (f₀ 0) (f₁ 0) +
            ‖normFirstMoment ρ₀ (f₀ 0) - normFirstMoment ρ₁ (f₁ 0)‖ ^ 2) *
            Real.exp (-μ₀ * t)) ∧
      Tendsto (fun t : ℝ ↦ ‖normFirstMoment ρ₀ (f₀ t) - normFirstMoment ρ₁ (f₁ t)‖ ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ totalSubpopVariance ρ₀ ρ₁ (f₀ t) (f₁ t)) atTop (𝓝 0) :=
  ⟨hurwitzLyapunovWeight kind d α π_LF π_FL ν_F σ_F eMin eMax,
    hurwitzDecayRate kind d α π_LF π_FL ν_F σ_F eMin eMax,
    corollary1_exponential_decay_explicit hsol hE_low hE_high hhur⟩

/-- Joint intended-domain non-vacuity of `IsHurwitzMomentParams`: for every diffusion kind,
dimension `d`, inverse temperature `α ≥ 0`, positive transition rates `π_LF, π_FL > 0`,
diffusion noise `σ_F`, and energy bounds `eMin ≤ eMax`, every sufficiently large relaxation rate
`ν_F > 0` satisfies both `effectiveDiffusionCoeff kind d σ_F α eMin eMax < 2 * ν_F` and
`IsHurwitzMomentParams kind d α π_LF π_FL ν_F σ_F eMin eMax`. -/
theorem exists_nuF_isHurwitzMomentParams (kind : DiffusionKind) (d : ℕ)
    {α π_LF π_FL σ_F eMin eMax : ℝ}
    (hα : 0 ≤ α) (hLF : 0 < π_LF) (hFL : 0 < π_FL) (he : eMin ≤ eMax) :
    ∃ ν_F : ℝ, 0 < ν_F ∧
      effectiveDiffusionCoeff kind d σ_F α eMin eMax < 2 * ν_F ∧
      IsHurwitzMomentParams kind d α π_LF π_FL ν_F σ_F eMin eMax := by
  set ρ₀ := stationaryFollowerFraction π_LF π_FL
  set ρ₁ := stationaryLeaderFraction π_LF π_FL
  have hρ₀_pos : 0 < ρ₀ := stationary_follower_pos hLF hFL
  have hρ₁_pos : 0 < ρ₁ := stationary_leader_pos hLF hFL
  set σTilde := effectiveDiffusionCoeff kind d σ_F α eMin eMax
  have hσ_nn : 0 ≤ σTilde := effectiveDiffusionCoeff_nonneg kind d σ_F α eMin eMax
  set bHigh := gibbsUpperFactor α eMin eMax
  have hb_ge : 1 ≤ bHigh := by
    rw [show bHigh = gibbsUpperFactor α eMin eMax from rfl, gibbsUpperFactor_def, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hα (sub_nonneg.mpr he))
  set a₁₂ := σTilde * ρ₀ * ρ₁ + π_LF * ρ₁ + π_FL * ρ₀
  have ha₁₂_pos : 0 < a₁₂ := by
    have h1 : 0 ≤ σTilde * ρ₀ * ρ₁ := mul_nonneg (mul_nonneg hσ_nn hρ₀_pos.le) hρ₁_pos.le
    have h2 : 0 < π_LF * ρ₁ := mul_pos hLF hρ₁_pos
    have h3 : 0 < π_FL * ρ₀ := mul_pos hFL hρ₀_pos
    dsimp only [a₁₂]; linarith
  set C := a₁₂ * (bHigh - 1) / ρ₁ ^ 2
  have hC_nn : 0 ≤ C := div_nonneg (mul_nonneg ha₁₂_pos.le (sub_nonneg.mpr hb_ge)) (sq_nonneg _)
  set ν_F := σTilde + C + 1
  have hν_pos : 0 < ν_F := by dsimp only [ν_F]; linarith [hσ_nn, hC_nn]
  have hdiag₁ : 0 < 2 * ν_F - σTilde := by dsimp only [ν_F]; linarith [hσ_nn, hC_nn]
  have hdiag₂ : 0 < π_FL + π_LF + ν_F := by linarith [hLF, hFL, hν_pos]
  refine ⟨ν_F, hν_pos, by linarith [hdiag₁],
    { diag_variance_pos := hdiag₁
      diag_mean_pos := hdiag₂
      det_pos := ?_ }⟩
  set γ := π_FL + π_LF + ν_F
  have hlhs_eq : a₁₂ * (ν_F ^ 2 * (bHigh - 1) / (γ * ρ₁ ^ 2)) = (C * ν_F ^ 2) / γ := by
    dsimp only [C]
    field_simp [hdiag₂.ne', hρ₁_pos.ne']
  change a₁₂ * (ν_F ^ 2 * (bHigh - 1) / (γ * ρ₁ ^ 2)) < (2 * ν_F - σTilde) * γ
  rw [hlhs_eq, div_lt_iff₀ hdiag₂]
  have hC_lt : C < ν_F := by dsimp only [ν_F]; linarith [hσ_nn]
  have h1 : C * ν_F ^ 2 < ν_F * ν_F ^ 2 := mul_lt_mul_of_pos_right hC_lt (sq_pos_of_pos hν_pos)
  have hν_le_diag₁ : ν_F ≤ 2 * ν_F - σTilde := by dsimp only [ν_F]; linarith [hC_nn]
  have hν_le_γ : ν_F ≤ γ := by dsimp only [γ]; linarith [hLF, hFL]
  have hγ_sq : ν_F ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ hν_pos.le hν_le_γ 2
  have h2 : ν_F * ν_F ^ 2 ≤ (2 * ν_F - σTilde) * γ * γ := by
    calc
      ν_F * ν_F ^ 2 ≤ (2 * ν_F - σTilde) * γ ^ 2 :=
        mul_le_mul hν_le_diag₁ hγ_sq (sq_nonneg _) hdiag₁.le
      _ = (2 * ν_F - σTilde) * γ * γ := by ring
  exact h1.trans_le h2

end Papers.arxiv_2306_09199
