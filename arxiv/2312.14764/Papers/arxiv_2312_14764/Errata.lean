module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Scantamburlo, Giovanni F. Gronchi,
   Giulio Baù, "Orbit determination from one position vector and a very short arc of optical
   observations", arXiv:2312.14764 (v1), https://arxiv.org/abs/2312.14764. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14764.Defs
public import Papers.arxiv_2312_14764.Elimination
public import Papers.arxiv_2312_14764.OrbitSelection

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compiling Counterexamples for Formula Sign Discrepancies

Compiling counterexamples on physical, non-degenerate configurations satisfying all standing
assumptions of `arXiv:2312.14764v1` (`OD_mixed.tex`), documenting three sign discrepancies.

## Main declarations

- `errataWitnessObs`, `errataWitnessObs_isPhysical`, `errataWitnessObs_W₁₂_ne_zero`,
  `errataWitnessObs_Q1_100_ne_zero`, `errataWitnessObs_r₁_dot_D₂_ne_zero`,
  `errataWitnessObs_D₁_dot_erho₂_ne_zero`: physical non-degenerate witness observation.
- `erratum_Q1_000_sign_counterexample`: counterexample to the printed sign of `Q^{(1)}_{000}`.
- `erratum_q2_sign_counterexample`, `erratum_rhodot2_formula_counterexample`: counterexamples to
  the printed signs in `\mathfrak{q}_2` and the eliminated `\dot{\rho}_2` formula.
- `printedGradPhi5R1`, `printedGradPhi5V1`, `erratum_gradPhi5R1_counterexample`,
  `erratum_gradPhi5V1_counterexample`: Fréchet-derivative disproofs (via `HasFDerivAt.unique`) on
  a circular Keplerian orbit.

## Source correspondence

- `OD_mixed.tex:451` (Sec. 4.2): sign of `Q^{(1)}_{000}` (`erratum_Q1_000_sign_counterexample`).
- `OD_mixed.tex:436, 508-510` (Sec. 4.2, eq. `rhodot2`): signs in `\mathfrak{q}_2` and
  `\dot{\rho}_2` (`erratum_q2_sign_counterexample`, `erratum_rhodot2_formula_counterexample`).
- `OD_mixed.tex:1133-1139` (Sec. 6.2): signs in `\partial\Phi_5 / \partial\mathbf{r}_1` and
  `\partial\Phi_5 / \partial\dot{\mathbf{r}}_1` (`erratum_gradPhi5R1_counterexample`,
  `erratum_gradPhi5V1_counterexample`).

## Formalization notes

This module supplies the compiling Lean counterexamples corresponding to Items 1–3 of
`## Formalization Notes` in `Papers/arxiv-2312.14764/README.md`.
-/

namespace Papers.arxiv_2312_14764

open MvPolynomial
open scoped Matrix

public section

private lemma vec6_0 (a b c d e f : ℝ) : ![a, b, c, d, e, f] varRhoDot1 = a := rfl
private lemma vec6_1 (a b c d e f : ℝ) : ![a, b, c, d, e, f] varRhoDot2 = b := rfl
private lemma vec6_2 (a b c d e f : ℝ) : ![a, b, c, d, e, f] varXi1 = c := rfl
private lemma vec6_4 (a b c d e f : ℝ) : ![a, b, c, d, e, f] varZeta1 = e := rfl
private lemma vec6_5 (a b c d e f : ℝ) : ![a, b, c, d, e, f] varRho2 = f := rfl

private lemma aeval_dot_c_diff (obs : MixedObservation) (x : Fin 6 → ℝ) (u : Fin 3 → ℝ) :
    aeval x ((c₁Poly obs - c₂Poly obs) ⬝ᵥ liftVec u) = (c₁Val obs x - c₂Val obs x) ⬝ᵥ u := by
  simp only [dotProduct, Fin.sum_univ_three, map_add, map_mul, map_sub, Pi.sub_apply,
    liftVec_apply, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    aeval_c₁Poly, aeval_c₂Poly]

private lemma aeval_zero_c_diff (obs : MixedObservation) (u : Fin 3 → ℝ) :
    aeval (0 : Fin 6 → ℝ) ((c₁Poly obs - c₂Poly obs) ⬝ᵥ liftVec u) = (obs.P₁ - obs.G₂) ⬝ᵥ u := by
  rw [aeval_dot_c_diff, c₁Val_eq_linear, c₂Val_eq_poly]; simp

/-! ### Physical Non-Degenerate Witness Observation -/

/-- Concrete physical non-degenerate mixed observation witnessing the angular-momentum sign
discrepancies. -/
noncomputable def errataWitnessObs : MixedObservation :=
  ⟨3, ⟨0, 0, 1⟩, ⟨Real.pi / 2, 0, 1, 1⟩, ![1, 1, 2], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0]⟩
lemma errataWitnessObs_def :
    errataWitnessObs = ⟨3, ⟨0, 0, 1⟩, ⟨Real.pi / 2, 0, 1, 1⟩,
      ![1, 1, 2], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0]⟩ := by rfl

private lemma obs_erho₁ : errataWitnessObs.erho₁ = ![1, 0, 0] := by
  ext i; fin_cases i <;> simp [MixedObservation.erho₁_def, errataWitnessObs_def]
private lemma obs_erho₂ : errataWitnessObs.erho₂ = ![0, 1, 0] := by
  ext i; fin_cases i <;> simp [MixedObservation.erho₂_def, errataWitnessObs_def]
private lemma obs_r₁ : errataWitnessObs.r₁ = ![2, 1, 2] := by
  rw [MixedObservation.r₁_def, obs_erho₁, errataWitnessObs_def]; ext i; fin_cases i <;> norm_num
private lemma obs_D₁ : errataWitnessObs.D₁ = ![0, 2, -1] := by
  rw [MixedObservation.D₁_def, obs_erho₁, errataWitnessObs_def]
  ext i; fin_cases i <;> norm_num [cross_apply]
private lemma obs_D₂ : errataWitnessObs.D₂ = ![-1, 0, 0] := by
  rw [MixedObservation.D₂_def, obs_erho₂, errataWitnessObs_def]
  ext i; fin_cases i <;> norm_num [cross_apply]
private lemma obs_W₁₂ : errataWitnessObs.W₁₂ = ![0, 1, 2] := by
  rw [MixedObservation.W₁₂_def, obs_D₁, obs_D₂]; ext i; fin_cases i <;> norm_num [cross_apply]
private lemma obs_P₁ : errataWitnessObs.P₁ = ![-2, 0, 2] := by
  rw [MixedObservation.P₁_def, obs_r₁, errataWitnessObs_def]
  ext i; fin_cases i <;> norm_num [cross_apply]
private lemma obs_G₂ : errataWitnessObs.G₂ = ![0, 1, 0] := by
  rw [MixedObservation.G₂_def, errataWitnessObs_def]; ext i; fin_cases i <;> norm_num [cross_apply]
private lemma obs_D₁_cross_W₁₂ : errataWitnessObs.D₁ ⨯₃ errataWitnessObs.W₁₂ = ![5, 0, 0] := by
  rw [obs_D₁, obs_W₁₂]; ext i; fin_cases i <;> norm_num [cross_apply]
private lemma obs_W₁₂_dot_self : errataWitnessObs.W₁₂ ⬝ᵥ errataWitnessObs.W₁₂ = 5 := by
  rw [obs_W₁₂]; norm_num [dotProduct, Fin.sum_univ_three]
private lemma obs_Q1_100 : errataWitnessObs.Q1_100 = 4 := by
  have he : errataWitnessObs.edelta₁ = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [MixedObservation.edelta₁_def, errataWitnessObs_def]
  rw [MixedObservation.Q1_100_eq, obs_r₁, he, obs_D₂]; norm_num [dotProduct, Fin.sum_univ_three]
private lemma obs_Q1_000 : errataWitnessObs.Q1_000 = 3 := by
  have h1 : errataWitnessObs.Q1_000 = aeval (0 : Fin 6 → ℝ) (q1Poly errataWitnessObs) := by
    rw [q1Poly_eq]; simp
  rw [h1, q1Poly_def, aeval_zero_c_diff, obs_P₁, obs_G₂, obs_W₁₂]
  norm_num [dotProduct, Fin.sum_univ_three]
private lemma obs_Q2_000 : errataWitnessObs.Q2_000 = -10 := by
  have h1 : errataWitnessObs.Q2_000 = aeval (0 : Fin 6 → ℝ) (q2Poly errataWitnessObs) := by
    rw [q2Poly_eq]; simp
  rw [h1, q2Poly_def, aeval_zero_c_diff, obs_P₁, obs_G₂, obs_D₁_cross_W₁₂]
  norm_num [dotProduct, Fin.sum_univ_three]
private lemma obs_Q2_100 : errataWitnessObs.Q2_100 = -10 := by
  have hN : errataWitnessObs.N₁ = ![-2, 0, 2] := by
    have he : errataWitnessObs.ealpha₁ = ![0, 1, 0] := by
      ext i; fin_cases i <;> simp [MixedObservation.ealpha₁_def, errataWitnessObs_def]
    rw [MixedObservation.N₁_def, obs_r₁, he]; ext i; fin_cases i <;> norm_num [cross_apply]
  have h1 : aeval (![0, 0, 1, 0, 0, 0] : Fin 6 → ℝ) (q2Poly errataWitnessObs) =
      errataWitnessObs.Q2_100 + errataWitnessObs.Q2_000 := by
    rw [q2Poly_eq]; simp [vec6_2, vec6_4, vec6_5]
  rw [q2Poly_def, aeval_dot_c_diff, c₁Val_eq_linear, c₂Val_eq_poly, vec6_0, vec6_1, vec6_2,
    vec6_4, vec6_5, hN, obs_P₁, obs_G₂, obs_D₁_cross_W₁₂, obs_Q2_000] at h1
  norm_num [dotProduct, Fin.sum_univ_three] at h1; linarith

/-- `errataWitnessObs` satisfies all standing physical domain assumptions. -/
theorem errataWitnessObs_isPhysical : errataWitnessObs.IsPhysical := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [MixedObservation.isPhysical_iff, TopocentricPosition.isPhysical_iff,
    OpticalAttributable.isPhysical_iff]
  refine ⟨by rw [errataWitnessObs_def]; norm_num,
    by rw [errataWitnessObs_def]; exact ⟨by linarith, hpi, by linarith, by linarith, by norm_num⟩,
    by rw [errataWitnessObs_def]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun h0 ↦ by have hc := congr_fun h0 0; rw [obs_r₁] at hc; norm_num at hc⟩

/-- Non-degeneracy `\mathbf{W}_{12} \neq \mathbf{0}` for `errataWitnessObs`. -/
theorem errataWitnessObs_W₁₂_ne_zero : errataWitnessObs.W₁₂ ≠ 0 := fun h0 ↦ by
  have hc := congr_fun h0 1; rw [obs_W₁₂] at hc; norm_num at hc
/-- Non-degeneracy `Q^{(1)}_{100} \neq 0` for `errataWitnessObs`. -/
theorem errataWitnessObs_Q1_100_ne_zero : errataWitnessObs.Q1_100 ≠ 0 := by
  rw [obs_Q1_100]; norm_num
/-- Non-degeneracy `\mathbf{r}_1 \cdot \mathbf{D}_2 \neq 0` for `errataWitnessObs`. -/
theorem errataWitnessObs_r₁_dot_D₂_ne_zero : errataWitnessObs.r₁ ⬝ᵥ errataWitnessObs.D₂ ≠ 0 := by
  rw [obs_r₁, obs_D₂]; norm_num [dotProduct, Fin.sum_univ_three]
/-- Non-degeneracy `\mathbf{D}_1 \cdot \hat{\mathbf{e}}_2^\rho \neq 0` for `errataWitnessObs`. -/
theorem errataWitnessObs_D₁_dot_erho₂_ne_zero :
    errataWitnessObs.D₁ ⬝ᵥ errataWitnessObs.erho₂ ≠ 0 := by
  rw [obs_D₁, obs_erho₂]; norm_num [dotProduct, Fin.sum_univ_three]

/-! ### Discrepancy 1: Sign of `Q^{(1)}_{000}` -/

/-- Counterexample showing `(\mathbf{G}_2 - \mathbf{P}_1) \cdot \mathbf{W}_{12} = -3`, whereas
the constant term `Q^{(1)}_{000} = \mathfrak{q}_1(\mathbf{0}) = 3`. -/
theorem erratum_Q1_000_sign_counterexample :
    errataWitnessObs.IsPhysical ∧ errataWitnessObs.Q1_000 = 3 ∧
    (errataWitnessObs.G₂ - errataWitnessObs.P₁) ⬝ᵥ errataWitnessObs.W₁₂ = -3 ∧
    (errataWitnessObs.G₂ - errataWitnessObs.P₁) ⬝ᵥ errataWitnessObs.W₁₂ ≠
      aeval (0 : Fin 6 → ℝ) (q1Poly errataWitnessObs) := by
  have hpr : (errataWitnessObs.G₂ - errataWitnessObs.P₁) ⬝ᵥ errataWitnessObs.W₁₂ = -3 := by
    rw [obs_G₂, obs_P₁, obs_W₁₂]; norm_num [dotProduct, Fin.sum_univ_three]
  have hq1 : aeval (0 : Fin 6 → ℝ) (q1Poly errataWitnessObs) = 3 := by
    rw [q1Poly_eq]; simp [obs_Q1_000]
  exact ⟨errataWitnessObs_isPhysical, obs_Q1_000, hpr, by rw [hpr, hq1]; norm_num⟩

/-! ### Discrepancy 2: Signs in `\mathfrak{q}_2` and `\dot{\rho}_2` -/

/-- Counterexample at `x = ![0, 1, 0, 0, 0, 0]` showing `-|\mathbf{W}_{12}|^2 \dot{\rho}_2 +
Q^{(2)}_{000}` differs from `\mathfrak{q}_2(x)` by `2|\mathbf{W}_{12}|^2 = 10 \neq 0`. -/
theorem erratum_q2_sign_counterexample :
    let x : Fin 6 → ℝ := ![0, 1, 0, 0, 0, 0]
    let printed : ℝ :=
      -(errataWitnessObs.W₁₂ ⬝ᵥ errataWitnessObs.W₁₂) * x varRhoDot2 + errataWitnessObs.Q2_000
    errataWitnessObs.IsPhysical ∧
    aeval x (q2Poly errataWitnessObs) - printed =
      2 * (errataWitnessObs.W₁₂ ⬝ᵥ errataWitnessObs.W₁₂) ∧
    2 * (errataWitnessObs.W₁₂ ⬝ᵥ errataWitnessObs.W₁₂) = 10 ∧
    printed ≠ aeval x (q2Poly errataWitnessObs) := by
  dsimp only
  have hq2 : aeval (![0, 1, 0, 0, 0, 0] : Fin 6 → ℝ) (q2Poly errataWitnessObs) =
      (errataWitnessObs.W₁₂ ⬝ᵥ errataWitnessObs.W₁₂) * 1 + errataWitnessObs.Q2_000 := by
    rw [q2Poly_eq]; simp [vec6_2, vec6_4, vec6_5]
  refine ⟨errataWitnessObs_isPhysical, by rw [hq2, vec6_1]; ring,
    by rw [obs_W₁₂_dot_self]; norm_num,
    by rw [hq2, vec6_1, obs_W₁₂_dot_self, obs_Q2_000]; norm_num⟩

private lemma xi1Elim_eval_zero (obs : MixedObservation) :
    aeval (![0, 0] : Fin 2 → ℝ) (xi1Elim obs) = -(obs.Q1_000 / obs.Q1_100) := by
  rw [xi1Elim_def, h1Poly_def, h1RhoPoly_def]; simp

private lemma h2Poly_eval_zero (obs : MixedObservation) :
    aeval (![0, 0] : Fin 2 → ℝ) (h2Poly obs) =
      (obs.Q2_000 * obs.Q1_100 - obs.Q1_000 * obs.Q2_100) /
        ((obs.W₁₂ ⬝ᵥ obs.W₁₂) * obs.Q1_100) := by
  rw [h2Poly_def, h2RhoPoly_def]; simp

/-- Counterexample at `(\zeta_1, \rho_2) = (0, 0)` showing `+h_2(0, 0)` fails `\mathfrak{q}_2 = 0`,
whereas `rhoDot2Elim = -h_2` solves both `\mathfrak{q}_1 = 0` and `\mathfrak{q}_2 = 0`. -/
theorem erratum_rhodot2_formula_counterexample :
    let ξ₁ : ℝ := aeval (![0, 0] : Fin 2 → ℝ) (xi1Elim errataWitnessObs)
    let ρdot₂_printed : ℝ := aeval (![0, 0] : Fin 2 → ℝ) (h2Poly errataWitnessObs)
    let ρdot₂_repaired : ℝ := aeval (![0, 0] : Fin 2 → ℝ) (rhoDot2Elim errataWitnessObs)
    errataWitnessObs.IsPhysical ∧ errataWitnessObs.Q1_100 ≠ 0 ∧ errataWitnessObs.W₁₂ ≠ 0 ∧
    ρdot₂_printed = -ρdot₂_repaired ∧
    aeval (![0, ρdot₂_printed, ξ₁, 0, 0, 0] : Fin 6 → ℝ) (q1Poly errataWitnessObs) = 0 ∧
    aeval (![0, ρdot₂_printed, ξ₁, 0, 0, 0] : Fin 6 → ℝ) (q2Poly errataWitnessObs) ≠ 0 ∧
    aeval (![0, ρdot₂_repaired, ξ₁, 0, 0, 0] : Fin 6 → ℝ) (q1Poly errataWitnessObs) = 0 ∧
    aeval (![0, ρdot₂_repaired, ξ₁, 0, 0, 0] : Fin 6 → ℝ) (q2Poly errataWitnessObs) = 0 := by
  dsimp only
  have hxi1 : aeval (![0, 0] : Fin 2 → ℝ) (xi1Elim errataWitnessObs) = -3 / 4 := by
    rw [xi1Elim_eval_zero, obs_Q1_000, obs_Q1_100]; norm_num
  have hpr : aeval (![0, 0] : Fin 2 → ℝ) (h2Poly errataWitnessObs) = -1 / 2 := by
    rw [h2Poly_eval_zero, obs_Q2_000, obs_Q1_100, obs_Q1_000, obs_Q2_100, obs_W₁₂_dot_self]
    norm_num
  have hrep : aeval (![0, 0] : Fin 2 → ℝ) (rhoDot2Elim errataWitnessObs) = 1 / 2 := by
    rw [rhoDot2Elim_def, map_neg, hpr]; norm_num
  have hq1 : ∀ y : ℝ, aeval (![0, y, aeval (![0, 0] : Fin 2 → ℝ) (xi1Elim errataWitnessObs),
      0, 0, 0] : Fin 6 → ℝ) (q1Poly errataWitnessObs) = 0 := fun y ↦ by
    rw [q1Poly_eq, hxi1]; simp [vec6_2, vec6_4, vec6_5, obs_Q1_100, obs_Q1_000]; norm_num
  refine ⟨errataWitnessObs_isPhysical, errataWitnessObs_Q1_100_ne_zero,
    errataWitnessObs_W₁₂_ne_zero, by rw [hpr, hrep]; norm_num, hq1 _, ?_, hq1 _, ?_⟩
  · rw [q2Poly_eq, hpr, hxi1]
    simp [vec6_2, vec6_4, vec6_5, obs_W₁₂_dot_self, obs_Q2_100, obs_Q2_000]; norm_num
  · rw [q2Poly_eq, hrep, hxi1]
    simp [vec6_2, vec6_4, vec6_5, obs_W₁₂_dot_self, obs_Q2_100, obs_Q2_000]; norm_num

/-! ### Discrepancy 3: Signs in `\partial\Phi_5 / \partial(\mathbf{r}_1, \dot{\mathbf{r}}_1)` -/

/-- Candidate gradient expression for `\partial\Phi_5 / \partial\mathbf{r}_1` with negated
`\mathcal{E}_1` sign. -/
noncomputable def printedGradPhi5R1 (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(v₁ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • v₁ - (μ / euclidNorm r₁ ^ 3 * (r₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂)))) • r₁ +
    (r₂ - q₂) ⨯₃ (-(v₁ ⬝ᵥ r₁) • v₁ -
      ((1 / 2) * (v₂ ⬝ᵥ v₂) - (1 / 2) * (v₁ ⬝ᵥ v₁) + μ / euclidNorm r₁) • r₂ +
      (v₂ ⬝ᵥ r₂) • v₂)
lemma printedGradPhi5R1_def (μ : ℝ) (q₂ r₁ v₁ r₂ v₂ : Fin 3 → ℝ) :
    printedGradPhi5R1 μ q₂ r₁ v₁ r₂ v₂ = -(v₁ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • v₁ -
      (μ / euclidNorm r₁ ^ 3 * (r₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂)))) • r₁ +
      (r₂ - q₂) ⨯₃ (-(v₁ ⬝ᵥ r₁) • v₁ -
        ((1 / 2) * (v₂ ⬝ᵥ v₂) - (1 / 2) * (v₁ ⬝ᵥ v₁) + μ / euclidNorm r₁) • r₂ +
        (v₂ ⬝ᵥ r₂) • v₂) := by rfl

/-- Candidate gradient expression for `\partial\Phi_5 / \partial\dot{\mathbf{r}}_1` with positive
third term. -/
def printedGradPhi5V1 (q₂ r₁ v₁ r₂ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(v₁ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • r₁ - (v₁ ⬝ᵥ r₁) • (r₁ ⨯₃ (r₂ - q₂)) +
    (r₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • v₁
lemma printedGradPhi5V1_def (q₂ r₁ v₁ r₂ : Fin 3 → ℝ) :
    printedGradPhi5V1 q₂ r₁ v₁ r₂ = -(v₁ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • r₁ -
      (v₁ ⬝ᵥ r₁) • (r₁ ⨯₃ (r₂ - q₂)) + (r₂ ⬝ᵥ (r₁ ⨯₃ (r₂ - q₂))) • v₁ := by rfl

private lemma dotCLM_injective : Function.Injective dotCLM := by
  intro g₁ g₂ h; ext i; simpa [dotCLM_apply] using DFunLike.congr_fun h (Pi.single i 1)
private lemma circ_ne_zero : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 ∧ (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 :=
  ⟨fun h ↦ by have h0 := congr_fun h 0; norm_num at h0,
   fun h ↦ by have h1 := congr_fun h 1; norm_num at h1⟩

/-- Fréchet-derivative counterexample on a circular Keplerian orbit solving
`\boldsymbol{\Phi} = \mathbf{0}` disproving `printedGradPhi5R1`. -/
theorem erratum_gradPhi5R1_counterexample :
    let μ : ℝ := 1; let q₂ : Fin 3 → ℝ := ![0, 0, 1]; let r₁ : Fin 3 → ℝ := ![1, 0, 0]
    let v₁ : Fin 3 → ℝ := ![0, 1, 0]; let r₂ : Fin 3 → ℝ := ![0, 1, 0]
    let v₂ : Fin 3 → ℝ := ![-1, 0, 0]
    0 < μ ∧ r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ angularMomentum r₁ v₁ = angularMomentum r₂ v₂ ∧
    keplerEnergy μ r₁ v₁ = keplerEnergy μ r₂ v₂ ∧ laplaceLenz μ r₁ v₁ = laplaceLenz μ r₂ v₂ ∧
    phi4 μ q₂ r₁ v₁ r₂ v₂ = 0 ∧ phi5 μ q₂ r₁ v₁ r₂ v₂ = 0 ∧
    ¬ HasFDerivAt (fun r₁' ↦ phi5 μ q₂ r₁' v₁ r₂ v₂)
      (dotCLM (printedGradPhi5R1 μ q₂ r₁ v₁ r₂ v₂)) r₁ ∧
    HasFDerivAt (fun r₁' ↦ phi5 μ q₂ r₁' v₁ r₂ v₂) (dotCLM (gradPhi5R1 μ q₂ r₁ v₁ r₂ v₂)) r₁ := by
  dsimp only; obtain ⟨hc, hE, hL, h4, h5, hne⟩ := gradPhi5R1_printed_ne_actual
  have hact := hasFDerivAt_phi5_r1 1 ![0, 0, 1] ![1, 0, 0] ![0, 1, 0] ![0, 1, 0] ![-1, 0, 0]
    circ_ne_zero.1
  refine ⟨by norm_num, circ_ne_zero.1, circ_ne_zero.2, hc, hE, hL, h4, h5, fun hpr ↦ ?_, hact⟩
  exact hne (by rw [← printedGradPhi5R1_def]; exact dotCLM_injective (hpr.unique hact))

/-- Fréchet-derivative counterexample on the same circular Keplerian orbit disproving
`printedGradPhi5V1`. -/
theorem erratum_gradPhi5V1_counterexample :
    let μ : ℝ := 1; let q₂ : Fin 3 → ℝ := ![0, 0, 1]; let r₁ : Fin 3 → ℝ := ![1, 0, 0]
    let v₁ : Fin 3 → ℝ := ![0, 1, 0]; let r₂ : Fin 3 → ℝ := ![0, 1, 0]
    let v₂ : Fin 3 → ℝ := ![-1, 0, 0]
    0 < μ ∧ r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ angularMomentum r₁ v₁ = angularMomentum r₂ v₂ ∧
    keplerEnergy μ r₁ v₁ = keplerEnergy μ r₂ v₂ ∧ laplaceLenz μ r₁ v₁ = laplaceLenz μ r₂ v₂ ∧
    phi4 μ q₂ r₁ v₁ r₂ v₂ = 0 ∧ phi5 μ q₂ r₁ v₁ r₂ v₂ = 0 ∧
    ¬ HasFDerivAt (fun v₁' ↦ phi5 μ q₂ r₁ v₁' r₂ v₂) (dotCLM (printedGradPhi5V1 q₂ r₁ v₁ r₂)) v₁ ∧
    HasFDerivAt (fun v₁' ↦ phi5 μ q₂ r₁ v₁' r₂ v₂) (dotCLM (gradPhi5V1 q₂ r₁ v₁ r₂)) v₁ := by
  dsimp only; obtain ⟨hc, hE, hL, h4, h5, _⟩ := gradPhi5R1_printed_ne_actual
  have hact := hasFDerivAt_phi5_v1 1 ![0, 0, 1] ![1, 0, 0] ![0, 1, 0] ![0, 1, 0] ![-1, 0, 0]
  refine ⟨by norm_num, circ_ne_zero.1, circ_ne_zero.2, hc, hE, hL, h4, h5, fun hpr ↦ ?_, hact⟩
  exact gradPhi5V1_printed_ne_actual
    (by rw [← printedGradPhi5V1_def]; exact dotCLM_injective (hpr.unique hact))

end

end Papers.arxiv_2312_14764
