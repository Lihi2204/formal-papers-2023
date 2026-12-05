module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subrata Dey, S Ghorai, Malay Banerjee,
   "Analytical detection of stationary and dynamic patterns in a prey-predator model with
   reproductive Allee effect in prey growth", arXiv:2302.02582v1,
   https://arxiv.org/abs/2302.02582, DOI: https://doi.org/10.1007/s00285-023-01957-x. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_02582/README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2302_02582.Defs

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.PiecewiseSmooth
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Scaling Identities, Equilibrium Classification, and Nonlinear Stability of the Temporal Model

This module formalizes the single-species Allee growth parameterizations, nondimensionalization,
functional-response reductions, complete nonnegative equilibrium classification, Fréchet
derivatives, Jacobian formulas, and nonlinear dynamical stability/instability theorems from §1 and
§2.1 of Subrata Dey, S Ghorai, and Malay Banerjee, *Analytical detection of stationary and dynamic
patterns in a prey-predator model with reproductive Allee effect in prey growth*
(`arXiv:2302.02582v1`), verified under standard Lean axioms.

Two compiled-source discrepancies in §2–§2.1 of `arXiv:2302.02582v1` are captured with exact
repairs and
explicit counterexamples:
1. In the nondimensionalization of equation `(6)` to `(7)` (`main.tex`, line 165), the printed
   parameter `σ = a b / d` omits a factor of `b`; the true dimensionless parameter is `σ = a b² / d`
   (`dimensionalField_eq_temporalField`, `hasDerivAt_dimensionalField_iff`, and
   `nondimensionalization_printed_sigma_counterexample`).
2. In the reduced coexistence Jacobian `(11)` (`main.tex`, line 215), entry `a₁₀` omits a factor
   `u_*` in `u_* v_* / (β v_* + α + u_*)²`; consequently `equilibriumJacobian` differs from
   `coexistenceJacobian` at every interior equilibrium, while `coexistenceJacobian.IsHurwitzStable`
   strictly implies `equilibriumJacobian.IsHurwitzStable` (`equilibriumJacobian_coexistence_rel`,
   `equilibriumJacobian_ne_coexistenceJacobian`, and `isLocallyAsymptoticallyStable_coexistence`).

## Main declarations

* Allee parameterizations, scaling & functional responses:
  `twoSexAlleeGrowth_eq_reproductiveAlleeGrowth`,
  `reproductiveAlleeGrowth_eq_multiplicativeAlleeGrowth`, `reproductiveAllee_perCapita_neg_iff`,
  `dimensionalField_eq_temporalField`, `hasDerivAt_dimensionalField_iff`,
  `nondimensionalization_printed_sigma_counterexample`, `beddingtonDeAngelisResponse_zero_p`,
  `beddingtonDeAngelisResponse_zero_q`, `reactionF₁_zero_alpha`, `reactionF₂_zero_alpha`,
  `reactionF₁_zero_beta`, `reactionF₂_zero_beta`.
* Nullclines & complete equilibrium classification:
  `reactionF₁_eq_mul_preyNullcline`, `reactionF₂_eq_mul_predatorNullcline`,
  `preyNullcline_zero_right`, `interiorCubic_eq_sub`, `isTemporalEquilibrium_trivial`,
  `preyNullcline_neg_of_lt_four_mul`, `isTemporalEquilibrium_iff_eq_trivial_of_lt_four_mul`,
  `not_isInteriorEquilibrium_of_le_four_mul`, `axialRoot₁_eq_half_of_eq_four_mul`,
  `axialRoot₂_eq_half_of_eq_four_mul`, `axialPoly_eq_zero_iff_of_eq_four_mul`,
  `isTemporalEquilibrium_axial_iff_of_eq_four_mul`, `axialRoots_bounds_and_vieta`,
  `axialPoly_eq_mul_roots`, `axialPoly_eq_zero_iff_of_gt_four_mul`,
  `axialPoly_pos_iff_of_gt_four_mul`, `isTemporalEquilibrium_axialEquilibrium₁`,
  `isTemporalEquilibrium_axialEquilibrium₂`, `isTemporalEquilibrium_axial_iff_of_gt_four_mul`,
  `interior_denom_eq_mul`, `isInteriorEquilibrium_iff_cubic`, `exists_isInteriorEquilibrium`,
  `exists_isInteriorEquilibrium_of_gt_transcritical`.
* Fréchet derivative, Jacobians, and nonlinear stability:
  `contDiffAt_temporalField`, `hasFDerivAt_temporalField`, `equilibriumJacobian_coexistence_rel`,
  `equilibriumJacobian_ne_coexistenceJacobian`, `equilibriumJacobian_coexistence_trace_lt`,
  `equilibriumJacobian_coexistence_det_gt`, `equilibriumJacobian_coexistence_det_eq_deriv_cubic`,
  `coexistenceJacobian_trace`, `coexistenceJacobian_det`, `coexistenceJacobian_isHurwitzStable_iff`,
  `equilibriumJacobian_trivial`, `equilibriumJacobian_trivial_charpoly_roots`,
  `isHurwitzStable_trivial`, `isLocallyAsymptoticallyStable_trivial`, `equilibriumJacobian_axial`,
  `equilibriumJacobian_axial_charpoly_roots`, `isLocallyAsymptoticallyStable_axial`,
  `isLocallyAsymptoticallyStable_axial_of_gamma_gt_one`,
  `isLocallyAsymptoticallyStable_axial_of_gamma_le_one`, `not_isLyapunovStable_axial_saddle`,
  `not_isLyapunovStable_axial_source`, `isLocallyAsymptoticallyStable_coexistence_true`,
  `isLocallyAsymptoticallyStable_coexistence`, `not_isLyapunovStable_coexistence_of_det_neg`,
  `not_isLyapunovStable_coexistence_of_trace_pos`.
* Appendix C functional-response reductions (`α = 0` and `β = 0`):
  `isInteriorEquilibrium_zero_alpha_iff`, `isInteriorEquilibrium_zero_beta_subsingleton`,
  `isInteriorEquilibrium_zero_beta_iff`, `equilibriumJacobian_zero_beta_trace_det`,
  `hollingTypeII_stability_sigma_dependent_counterexample`,
  `isHurwitzStable_zero_beta_forall_sigma`.
-/

public section

open Filter Matrix Metric Polynomial Set Topology
open scoped ContDiff NNReal

noncomputable section

namespace Papers.arxiv_2302_02582

/-! ### 1. Allee Parameterizations, Nondimensionalization, and Functional Responses -/

/-- Equivalence between two-sex Allee growth and reproductive Allee growth under `a = R₁ / K₁` and
`b = K₁` (`K₁ ≠ 0`). -/
theorem twoSexAlleeGrowth_eq_reproductiveAlleeGrowth (R₁ K₁ c N : ℝ) (hK₁ : K₁ ≠ 0) :
    twoSexAlleeGrowth R₁ K₁ c N = reproductiveAlleeGrowth (R₁ / K₁) K₁ c N := by
  simp only [twoSexAlleeGrowth_apply, reproductiveAlleeGrowth_apply]; field_simp [hK₁]

/-- Algebraic equivalence between reproductive Allee growth `a N² (b - N) - c N` and multiplicative
Allee growth `r N (1 - N / K) (N / K - θ / K)` when `4 c < a b²` (`0 < a`, `0 < b`). -/
theorem reproductiveAlleeGrowth_eq_multiplicativeAlleeGrowth {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdisc : 4 * c < a * b ^ 2) (N : ℝ) :
    let N₁ := b / 2 - Real.sqrt (b ^ 2 / 4 - c / a)
    let N₂ := b / 2 + Real.sqrt (b ^ 2 / 4 - c / a)
    reproductiveAlleeGrowth a b c N = multiplicativeAlleeGrowth (a * N₂ ^ 2) N₂ N₁ N := by
  intro N₁ N₂
  have hd_pos : 0 < b ^ 2 / 4 - c / a := by
    rw [sub_pos, div_lt_div_iff₀ ha (by norm_num : (0 : ℝ) < 4)]; linarith
  have hs_pos : 0 < Real.sqrt (b ^ 2 / 4 - c / a) := Real.sqrt_pos.mpr hd_pos
  have hN₂_pos : 0 < N₂ := by dsimp [N₂]; linarith
  have hs_sq : Real.sqrt (b ^ 2 / 4 - c / a) ^ 2 = b ^ 2 / 4 - c / a := Real.sq_sqrt hd_pos.le
  have hprod : N₁ * N₂ = c / a := by dsimp [N₁, N₂]; linear_combination -hs_sq
  have hsum : N₁ + N₂ = b := by dsimp [N₁, N₂]; ring
  simp only [reproductiveAlleeGrowth_apply, multiplicativeAlleeGrowth_apply]
  have hfac : (a * N₂ ^ 2) * N * (1 - N / N₂) * (N / N₂ - N₁ / N₂) =
      a * N * ((N₁ + N₂) * N - N ^ 2 - N₁ * N₂) := by field_simp [hN₂_pos.ne']; ring
  rw [hfac, hsum, hprod]; field_simp [ha.ne']

/-- Under `0 < a`, `0 < b`, `0 < c`, and `4 c < a b²`, the thresholds `0 < N₁ < N₂` satisfy
`a N (b - N) - c < 0 ↔ N < N₁ ∨ N₂ < N`. -/
theorem reproductiveAllee_perCapita_neg_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hdisc : 4 * c < a * b ^ 2) (N : ℝ) :
    let N₁ := b / 2 - Real.sqrt (b ^ 2 / 4 - c / a)
    let N₂ := b / 2 + Real.sqrt (b ^ 2 / 4 - c / a)
    0 < N₁ ∧ N₁ < N₂ ∧ (a * N * (b - N) - c < 0 ↔ N < N₁ ∨ N₂ < N) := by
  intro N₁ N₂
  have hd_pos : 0 < b ^ 2 / 4 - c / a := by
    rw [sub_pos, div_lt_div_iff₀ ha (by norm_num : (0 : ℝ) < 4)]; linarith
  set s := Real.sqrt (b ^ 2 / 4 - c / a)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd_pos
  have hs_sq : s ^ 2 = b ^ 2 / 4 - c / a := Real.sq_sqrt hd_pos.le
  have hs_lt : s < b / 2 := by
    rw [← Real.sqrt_sq (half_pos hb).le]
    exact Real.sqrt_lt_sqrt hd_pos.le (by linarith [div_pos hc ha])
  have hquad : a * N * (b - N) - c = -a * (N - N₁) * (N - N₂) := by
    dsimp [N₁, N₂]
    have h1 : (N - (b / 2 - s)) * (N - (b / 2 + s)) = (N - b / 2) ^ 2 - (b ^ 2 / 4 - c / a) := by
      linear_combination -hs_sq
    rw [show -a * (N - (b / 2 - s)) * (N - (b / 2 + s)) =
      -a * ((N - (b / 2 - s)) * (N - (b / 2 + s))) by ring, h1]
    field_simp [ha.ne']; ring
  refine ⟨by dsimp [N₁]; linarith, by dsimp [N₁, N₂]; linarith, ?_⟩
  rw [hquad]; constructor
  · intro hneg; rcases mul_pos_iff.mp (by nlinarith : 0 < (N - N₁) * (N - N₂)) with ⟨_, _⟩ | ⟨_, _⟩
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (hlt | hgt)
    · have := mul_pos_of_neg_of_neg (by linarith : N - N₁ < 0)
        (by dsimp [N₁, N₂] at hlt ⊢; linarith : N - N₂ < 0); nlinarith
    · have := mul_pos (by dsimp [N₁, N₂] at hgt ⊢; linarith : 0 < N - N₁)
        (by linarith : 0 < N - N₂); nlinarith

/-- Pointwise rescaling identity relating `dimensionalField` and `temporalField` under `α = p / b`,
`β = q d / m`, `γ = e m / d`, `σ = a b² / d`, and `η = c / d`. -/
theorem dimensionalField_eq_temporalField (a c e p q : ℝ) {b d m : ℝ} (hb : b ≠ 0) (hd : d ≠ 0)
    (hm : m ≠ 0) (N P : ℝ) :
    let u := N / b
    let v := m * P / (b * d)
    let F := temporalField (a * b ^ 2 / d) (c / d) (p / b) (q * d / m) (e * m / d) (u, v)
    dimensionalField a b c d e m p q (N, P) = (b * d * F.1, (b * d ^ 2 / m) * F.2) := by
  intro u v F
  have hden : p + N + q * P = b * (p / b + u + (q * d / m) * v) := by
    dsimp [u, v]; field_simp [hb, hd, hm]
  ext
  · simp only [dimensionalField_apply, F, temporalField_apply, reactionF₁_apply, hden]
    by_cases h0 : p / b + u + q * d / m * v = 0
    · rw [h0, mul_zero, div_zero, div_zero]; dsimp [u]; field_simp [hb, hd]; ring
    · dsimp [u, v]; field_simp [hb, hd, hm, h0]
  · simp only [dimensionalField_apply, F, temporalField_apply, reactionF₂_apply, hden]
    by_cases h0 : p / b + u + q * d / m * v = 0
    · rw [h0, mul_zero, div_zero, div_zero]; dsimp [v]; field_simp [hb, hd, hm]; ring
    · dsimp [u, v]; field_simp [hb, hd, hm, h0]

/-- Trajectory-level nondimensionalization equivalence between `(N, P)` at `T = t / d` and
`(u(t), v(t)) = (N(t / d) / b, m P(t / d) / (b d))` at `t` under `σ = a b² / d`, `η = c / d`,
`α = p / b`, `β = q d / m`, and `γ = e m / d`. -/
theorem hasDerivAt_dimensionalField_iff (a c e p q : ℝ) {b d m : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hm : 0 < m) (N P : ℝ → ℝ) (t : ℝ) :
    let u := fun s ↦ N (s / d) / b
    let v := fun s ↦ m * P (s / d) / (b * d)
    let F := temporalField (a * b ^ 2 / d) (c / d) (p / b) (q * d / m) (e * m / d) (u t, v t)
    (HasDerivAt N (dimensionalField a b c d e m p q (N (t / d), P (t / d))).1 (t / d) ∧
      HasDerivAt P (dimensionalField a b c d e m p q (N (t / d), P (t / d))).2 (t / d)) ↔
    HasDerivAt (fun s ↦ (u s, v s)) F t := by
  intro u v F
  have hscale := dimensionalField_eq_temporalField a c e p q hb.ne' hd.ne' hm.ne'
    (N (t / d)) (P (t / d))
  have hs1 : (dimensionalField a b c d e m p q (N (t / d), P (t / d))).1 = b * d * F.1 :=
    congrArg Prod.fst hscale
  have hs2 : (dimensionalField a b c d e m p q (N (t / d), P (t / d))).2 = b * d ^ 2 / m * F.2 :=
    congrArg Prod.snd hscale
  have ht_div : HasDerivAt (fun s : ℝ ↦ s / d) (1 / d) t := by
    simpa using (hasDerivAt_id t).div_const d
  constructor
  · rintro ⟨hN, hP⟩
    have hu : HasDerivAt u F.1 t := ((hN.scomp t ht_div).div_const b).congr_deriv
      (by rw [hs1]; simp only [smul_eq_mul]; generalize F.1 = x; field_simp [hb.ne', hd.ne'])
    have hv : HasDerivAt v F.2 t :=
      (((hP.scomp t ht_div).const_mul m).div_const (b * d)).congr_deriv (by
        rw [hs2]; simp only [smul_eq_mul]; generalize F.2 = x; field_simp [hb.ne', hd.ne', hm.ne'])
    exact hu.prodMk hv
  · intro huv
    have hu : HasDerivAt u F.1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t huv
    have hv : HasDerivAt v F.2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t huv
    have hmul_d : HasDerivAt (fun τ : ℝ ↦ τ * d) d (t / d) := by
      simpa using (hasDerivAt_id (t / d)).mul_const d
    have htd : t / d * d = t := div_mul_cancel₀ t hd.ne'
    have hN : HasDerivAt N (b * d * F.1) (t / d) := by
      have hc := ((show HasDerivAt u F.1 (t / d * d) by rwa [htd]).scomp (t / d) hmul_d).mul_const b
      dsimp only [Function.comp_def] at hc
      have hfun : (fun x ↦ u (x * d) * b) = N := by
        ext x; dsimp [u]; rw [mul_div_cancel_right₀ x hd.ne', div_mul_cancel₀ _ hb.ne']
      rw [hfun] at hc; exact hc.congr_deriv (by simp only [smul_eq_mul]; ring)
    have hP : HasDerivAt P ((b * d ^ 2 / m) * F.2) (t / d) := by
      have hc := (((show HasDerivAt v F.2 (t / d * d) by rwa [htd]).scomp (t / d)
        hmul_d).mul_const (b * d)).div_const m
      dsimp only [Function.comp_def] at hc
      have hfun : (fun x ↦ v (x * d) * (b * d) / m) = P := by
        ext x; dsimp [v]; rw [mul_div_cancel_right₀ x hd.ne']; field_simp [hb.ne', hd.ne', hm.ne']
      rw [hfun] at hc
      exact hc.congr_deriv (by simp only [smul_eq_mul]; generalize F.2 = x; field_simp [hm.ne'])
    rw [hs1, hs2]; exact ⟨hN, hP⟩

/-- Counterexample refuting the misprinted parameter `σ = a b / d` on strictly positive dimensional
parameters (`a = 1, b = 2, c = 1, d = 1, e = 1, m = 1, p = 1, q = 1, N = 1, P = 0`). -/
theorem nondimensionalization_printed_sigma_counterexample :
    ∃ a b c d e m p q N P : ℝ,
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < m ∧ 0 < p ∧ 0 < q ∧ 0 < N ∧ 0 ≤ P ∧
      (dimensionalField a b c d e m p q (N, P)).1 / (b * d) ≠
        reactionF₁ (a * b / d) (c / d) (p / b) (q * d / m) (N / b) (m * P / (b * d)) := by
  refine ⟨1, 2, 1, 1, 1, 1, 1, 1, 1, 0, ?_⟩
  norm_num [dimensionalField_apply, reactionF₁_apply]

/-- At `p = 0`, `beddingtonDeAngelisResponse` reduces to `m N / (N + q P)`. -/
theorem beddingtonDeAngelisResponse_zero_p (m q N P : ℝ) :
    beddingtonDeAngelisResponse m 0 q N P = m * N / (N + q * P) := by
  simp [beddingtonDeAngelisResponse_apply]

/-- At `q = 0`, `beddingtonDeAngelisResponse` reduces to `m N / (p + N)`. -/
theorem beddingtonDeAngelisResponse_zero_q (m p N P : ℝ) :
    beddingtonDeAngelisResponse m p 0 N P = m * N / (p + N) := by
  simp [beddingtonDeAngelisResponse_apply]

/-- At `α = 0`, `reactionF₁` reduces to ratio-dependent prey reaction kinetics. -/
theorem reactionF₁_zero_alpha (σ η β u v : ℝ) :
    reactionF₁ σ η 0 β u v = (σ * u ^ 2 * (1 - u) - η * u) - u * v / (u + β * v) := by
  simp [reactionF₁_apply]

/-- At `α = 0`, `reactionF₂` reduces to ratio-dependent predator reaction kinetics. -/
theorem reactionF₂_zero_alpha (β γ u v : ℝ) :
    reactionF₂ 0 β γ u v = γ * u * v / (u + β * v) - v := by
  simp [reactionF₂_apply]

/-- At `β = 0`, `reactionF₁` reduces to Holling type-II prey reaction kinetics. -/
theorem reactionF₁_zero_beta (σ η α u v : ℝ) :
    reactionF₁ σ η α 0 u v = (σ * u ^ 2 * (1 - u) - η * u) - u * v / (α + u) := by
  simp [reactionF₁_apply]

/-- At `β = 0`, `reactionF₂` reduces to Holling type-II predator reaction kinetics. -/
theorem reactionF₂_zero_beta (α γ u v : ℝ) :
    reactionF₂ α 0 γ u v = γ * u * v / (α + u) - v := by
  simp [reactionF₂_apply]

/-! ### 2. Nullcline Identities and Complete Equilibrium Classification -/

/-- Factorization `F₁(u, v) = u f₁(u, v)` of the prey reaction rate. -/
theorem reactionF₁_eq_mul_preyNullcline (σ η α β u v : ℝ) :
    reactionF₁ σ η α β u v = u * preyNullcline σ η α β u v := by
  simp only [reactionF₁_apply, preyNullcline_apply]; rw [mul_sub, mul_div_assoc]; ring

/-- Factorization `F₂(u, v) = v f₂(u, v)` of the predator reaction rate. -/
theorem reactionF₂_eq_mul_predatorNullcline (α β γ u v : ℝ) :
    reactionF₂ α β γ u v = v * predatorNullcline α β γ u v := by
  simp only [reactionF₂_apply, predatorNullcline_apply]
  rw [mul_sub, mul_one, ← mul_div_assoc]; ring

/-- On the predator-free axis `v = 0`, `preyNullcline` coincides with `axialPoly`. -/
theorem preyNullcline_zero_right (σ η α β u : ℝ) :
    preyNullcline σ η α β u 0 = axialPoly σ η u := by
  simp [preyNullcline_apply, axialPoly_apply]

/-- Polynomial identity expressing `interiorCubic` in terms of `axialPoly`. -/
theorem interiorCubic_eq_sub (α β γ σ η u : ℝ) :
    interiorCubic α β γ σ η u = ((γ - 1) * u - α) - β * γ * u * axialPoly σ η u := by
  simp only [interiorCubic_apply, axialPoly_apply]; ring

/-- The extinction state `E₀ = (0, 0)` is always a nonnegative temporal equilibrium. -/
theorem isTemporalEquilibrium_trivial (σ η α β γ : ℝ) :
    IsTemporalEquilibrium σ η α β γ trivialEquilibrium := by simp

private lemma axialPoly_complete_sq (σ η u : ℝ) :
    axialPoly σ η u = -σ * (u - 1 / 2) ^ 2 + (σ - 4 * η) / 4 := by
  simp only [axialPoly_apply]; ring

/-- When `σ < 4 η` (`0 < σ`, `0 < α`, `0 ≤ β`), `preyNullcline` is strictly negative on
`{u > 0, v ≥ 0}`. -/
theorem preyNullcline_neg_of_lt_four_mul {σ η α β u v : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hβ : 0 ≤ β) (hlt : σ < 4 * η) (hu : 0 < u) (hv : 0 ≤ v) :
    preyNullcline σ η α β u v < 0 := by
  have hdiv : 0 ≤ v / (α + u + β * v) := div_nonneg hv (by nlinarith)
  have hax : axialPoly σ η u < 0 := by
    rw [axialPoly_complete_sq]; nlinarith [sq_nonneg (u - 1 / 2)]
  rw [preyNullcline_apply, ← axialPoly_apply]; linarith

/-- When `σ < 4 η` (`0 < α`, `0 < β`, `0 < σ`), `trivialEquilibrium` is the unique nonnegative
equilibrium of `temporalField`. -/
theorem isTemporalEquilibrium_iff_eq_trivial_of_lt_four_mul {σ η α β γ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hσ : 0 < σ) (hlt : σ < 4 * η) (E : ℝ × ℝ) :
    IsTemporalEquilibrium σ η α β γ E ↔ E = trivialEquilibrium := by
  constructor
  · intro hE
    obtain ⟨hu0, hv0, hF⟩ := (isTemporalEquilibrium_iff σ η α β γ E).mp hE
    have hF1 : reactionF₁ σ η α β E.1 E.2 = 0 := by simpa using congrArg Prod.fst hF
    have hF2 : reactionF₂ α β γ E.1 E.2 = 0 := by simpa using congrArg Prod.snd hF
    have hu_eq : E.1 = 0 := by
      rcases hu0.eq_or_lt with h0 | hu_pos
      · exact h0.symm
      · rw [reactionF₁_eq_mul_preyNullcline] at hF1
        nlinarith [preyNullcline_neg_of_lt_four_mul hσ hα hβ.le hlt hu_pos hv0]
    rw [hu_eq] at hF2
    simp only [reactionF₂_apply, mul_zero, zero_mul, zero_div, zero_sub, neg_eq_zero] at hF2
    rw [trivialEquilibrium_eq]; exact Prod.ext hu_eq hF2
  · rintro rfl; exact isTemporalEquilibrium_trivial σ η α β γ

/-- When `σ ≤ 4 η` (`0 < α`, `0 < β`, `0 < σ`), no interior coexistence equilibrium exists. -/
theorem not_isInteriorEquilibrium_of_le_four_mul {σ η α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hσ : 0 < σ) (hle : σ ≤ 4 * η) (E : ℝ × ℝ) :
    ¬ IsInteriorEquilibrium σ η α β γ E := by
  intro hE
  obtain ⟨hu, hv, hF⟩ := (isInteriorEquilibrium_iff σ η α β γ E).mp hE
  have hF1 : reactionF₁ σ η α β E.1 E.2 = 0 := by simpa using congrArg Prod.fst hF
  rw [reactionF₁_eq_mul_preyNullcline, mul_eq_zero] at hF1
  have hf1 : preyNullcline σ η α β E.1 E.2 = 0 := hF1.resolve_left hu.ne'
  have hdiv : 0 < E.2 / (α + E.1 + β * E.2) := div_pos hv (by nlinarith)
  have hax : axialPoly σ η E.1 ≤ 0 := by
    rw [axialPoly_complete_sq]; nlinarith [sq_nonneg (E.1 - 1 / 2)]
  rw [preyNullcline_apply, ← axialPoly_apply] at hf1; linarith

/-- At `σ = 4 η` (`η ≠ 0`), `axialRoot₁ σ η = 1 / 2`. -/
theorem axialRoot₁_eq_half_of_eq_four_mul {σ η : ℝ} (hη : η ≠ 0) (hσ : σ = 4 * η) :
    axialRoot₁ σ η = 1 / 2 := by
  subst hσ; rw [axialRoot₁_def, show (4 * η) ^ 2 - 4 * (4 * η) * η = 0 by ring, Real.sqrt_zero]
  field_simp [hη]; ring

/-- At `σ = 4 η` (`η ≠ 0`), `axialRoot₂ σ η = 1 / 2`. -/
theorem axialRoot₂_eq_half_of_eq_four_mul {σ η : ℝ} (hη : η ≠ 0) (hσ : σ = 4 * η) :
    axialRoot₂ σ η = 1 / 2 := by
  subst hσ; rw [axialRoot₂_def, show (4 * η) ^ 2 - 4 * (4 * η) * η = 0 by ring, Real.sqrt_zero]
  field_simp [hη]; ring

/-- At `σ = 4 η` (`η ≠ 0`), `axialPoly σ η u = 0 ↔ u = 1 / 2`. -/
theorem axialPoly_eq_zero_iff_of_eq_four_mul {σ η : ℝ} (hη : η ≠ 0) (hσ : σ = 4 * η) (u : ℝ) :
    axialPoly σ η u = 0 ↔ u = 1 / 2 := by
  subst hσ; rw [axialPoly_complete_sq, show (4 * η - 4 * η) / 4 = 0 by ring, add_zero, mul_eq_zero,
    neg_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  exact or_iff_right (mul_ne_zero (by norm_num) hη)

/-- At `σ = 4 η` (`0 < η`), `(1 / 2, 0)` is the unique positive axial equilibrium. -/
theorem isTemporalEquilibrium_axial_iff_of_eq_four_mul {σ η α β γ u : ℝ} (hη : 0 < η)
    (hσ : σ = 4 * η) (hu : 0 < u) :
    IsTemporalEquilibrium σ η α β γ (u, 0) ↔ u = 1 / 2 := by
  rw [isTemporalEquilibrium_iff, temporalField_apply, reactionF₁_eq_mul_preyNullcline,
    preyNullcline_zero_right, reactionF₂_eq_mul_predatorNullcline, zero_mul]
  simp only [hu.le, le_rfl, true_and, Prod.mk.injEq, and_true, mul_eq_zero]
  rw [or_iff_right hu.ne', axialPoly_eq_zero_iff_of_eq_four_mul hη.ne' hσ]

/-- For `4 η < σ` (`0 < σ`, `0 < η`), `0 < u₂ < 1 / 2 < u₁ < 1`, `u₁ + u₂ = 1`, and
`u₁ u₂ = η / σ`. -/
theorem axialRoots_bounds_and_vieta {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (hgt : 4 * η < σ) :
    0 < axialRoot₂ σ η ∧ axialRoot₂ σ η < 1 / 2 ∧ 1 / 2 < axialRoot₁ σ η ∧
      axialRoot₁ σ η < 1 ∧ axialRoot₁ σ η + axialRoot₂ σ η = 1 ∧
      axialRoot₁ σ η * axialRoot₂ σ η = η / σ := by
  have hdisc : 0 < σ ^ 2 - 4 * σ * η := by nlinarith
  set s := Real.sqrt (σ ^ 2 - 4 * σ * η)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_sq : s ^ 2 = σ ^ 2 - 4 * σ * η := Real.sq_sqrt hdisc.le
  have hs_lt : s < σ := by
    rw [← Real.sqrt_sq hσ.le]; exact Real.sqrt_lt_sqrt hdisc.le (by nlinarith)
  rw [axialRoot₁_def, axialRoot₂_def]
  refine ⟨div_pos (by linarith) (by positivity),
    (div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)).mpr (by linarith),
    (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)).mpr (by linarith),
    (div_lt_iff₀ (by positivity)).mpr (by linarith), by field_simp [hσ.ne']; ring, ?_⟩
  have hmul : (σ + s) * (σ - s) = 4 * σ * η := by linear_combination -hs_sq
  rw [show (σ + s) / (2 * σ) * ((σ - s) / (2 * σ)) = (σ + s) * (σ - s) / (4 * σ ^ 2) by ring, hmul]
  field_simp [hσ.ne']

/-- When `4 η ≤ σ` (`0 < σ`), `axialPoly σ η u = -σ (u - u₁) (u - u₂)`. -/
theorem axialPoly_eq_mul_roots {σ η : ℝ} (hσ : 0 < σ) (hle : 4 * η ≤ σ) (u : ℝ) :
    axialPoly σ η u = -σ * (u - axialRoot₁ σ η) * (u - axialRoot₂ σ η) := by
  rw [axialPoly_apply, axialRoot₁_def, axialRoot₂_def]
  set s := Real.sqrt (σ ^ 2 - 4 * σ * η)
  have hs_sq : s ^ 2 = σ ^ 2 - 4 * σ * η := Real.sq_sqrt (by nlinarith)
  have hprod : (σ + s) * (σ - s) = 4 * σ * η := by linear_combination -hs_sq
  have hfac : -σ * (u - (σ + s) / (2 * σ)) * (u - (σ - s) / (2 * σ)) =
      σ * u * (1 - u) - (σ + s) * (σ - s) / (4 * σ) := by field_simp [hσ.ne']; ring
  rw [hfac, hprod]; field_simp [hσ.ne']

/-- For `4 η < σ` (`0 < σ`), `axialPoly σ η u = 0 ↔ u = u₁ ∨ u = u₂`. -/
theorem axialPoly_eq_zero_iff_of_gt_four_mul {σ η : ℝ} (hσ : 0 < σ) (hgt : 4 * η < σ) (u : ℝ) :
    axialPoly σ η u = 0 ↔ u = axialRoot₁ σ η ∨ u = axialRoot₂ σ η := by
  rw [axialPoly_eq_mul_roots hσ hgt.le, mul_assoc, mul_eq_zero, neg_eq_zero,
    or_iff_right hσ.ne', mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- For `4 η < σ` (`0 < σ`), `0 < axialPoly σ η u ↔ axialRoot₂ σ η < u ∧ u < axialRoot₁ σ η`. -/
theorem axialPoly_pos_iff_of_gt_four_mul {σ η : ℝ} (hσ : 0 < σ) (hgt : 4 * η < σ) (u : ℝ) :
    0 < axialPoly σ η u ↔ axialRoot₂ σ η < u ∧ u < axialRoot₁ σ η := by
  have hdisc : 0 < σ ^ 2 - 4 * σ * η := by nlinarith
  have hlt_roots : axialRoot₂ σ η < axialRoot₁ σ η := by
    rw [axialRoot₁_def, axialRoot₂_def]
    exact div_lt_div_of_pos_right (by linarith [Real.sqrt_pos.mpr hdisc]) (by positivity)
  rw [axialPoly_eq_mul_roots hσ hgt.le]; constructor
  · intro hpos
    rcases mul_neg_iff.mp (by nlinarith : (u - axialRoot₁ σ η) * (u - axialRoot₂ σ η) < 0)
      with ⟨_, _⟩ | ⟨_, _⟩
    · linarith
    · exact ⟨by linarith, by linarith⟩
  · rintro ⟨h2, h1⟩
    have := mul_neg_of_neg_of_pos (by linarith : u - axialRoot₁ σ η < 0)
      (by linarith : 0 < u - axialRoot₂ σ η); nlinarith

/-- For `4 η ≤ σ` (`0 < σ`, `0 < η`), `axialEquilibrium₁ σ η` is a nonnegative equilibrium. -/
theorem isTemporalEquilibrium_axialEquilibrium₁ {σ η α β γ : ℝ} (hσ : 0 < σ) (_hη : 0 < η)
    (hle : 4 * η ≤ σ) : IsTemporalEquilibrium σ η α β γ (axialEquilibrium₁ σ η) := by
  have hu1 : 0 ≤ axialRoot₁ σ η := by
    rw [axialRoot₁_def]; exact div_nonneg (by linarith [Real.sqrt_nonneg (σ ^ 2 - 4 * σ * η)])
      (by positivity)
  rw [isTemporalEquilibrium_iff, axialEquilibrium₁_eq, temporalField_apply,
    reactionF₁_eq_mul_preyNullcline, preyNullcline_zero_right, reactionF₂_eq_mul_predatorNullcline,
    zero_mul]
  refine ⟨hu1, le_rfl, Prod.ext ?_ rfl⟩; rw [axialPoly_eq_mul_roots hσ hle]; ring

/-- For `4 η ≤ σ` (`0 < σ`, `0 < η`), `axialEquilibrium₂ σ η` is a nonnegative equilibrium. -/
theorem isTemporalEquilibrium_axialEquilibrium₂ {σ η α β γ : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (hle : 4 * η ≤ σ) : IsTemporalEquilibrium σ η α β γ (axialEquilibrium₂ σ η) := by
  rcases hle.eq_or_lt with rfl | hgt
  · rw [axialEquilibrium₂_eq, axialRoot₂_eq_half_of_eq_four_mul hη.ne' rfl,
      ← axialRoot₁_eq_half_of_eq_four_mul hη.ne' rfl, ← axialEquilibrium₁_eq]
    exact isTemporalEquilibrium_axialEquilibrium₁ hσ hη le_rfl
  · obtain ⟨hu2, -⟩ := axialRoots_bounds_and_vieta hσ hη hgt
    rw [isTemporalEquilibrium_iff, axialEquilibrium₂_eq, temporalField_apply,
      reactionF₁_eq_mul_preyNullcline, preyNullcline_zero_right,
      reactionF₂_eq_mul_predatorNullcline, zero_mul]
    refine ⟨hu2.le, le_rfl, Prod.ext ?_ rfl⟩; rw [axialPoly_eq_mul_roots hσ hgt.le]; ring

/-- For `4 η < σ` (`0 < σ`), `(u, 0)` (`u > 0`) is a temporal equilibrium iff `u = u₁` or
`u = u₂`. -/
theorem isTemporalEquilibrium_axial_iff_of_gt_four_mul {σ η α β γ u : ℝ} (hσ : 0 < σ)
    (hgt : 4 * η < σ) (hu : 0 < u) :
    IsTemporalEquilibrium σ η α β γ (u, 0) ↔ u = axialRoot₁ σ η ∨ u = axialRoot₂ σ η := by
  rw [isTemporalEquilibrium_iff, temporalField_apply, reactionF₁_eq_mul_preyNullcline,
    preyNullcline_zero_right, reactionF₂_eq_mul_predatorNullcline, zero_mul]
  simp only [hu.le, le_rfl, true_and, Prod.mk.injEq, and_true, mul_eq_zero]
  rw [or_iff_right hu.ne', axialPoly_eq_zero_iff_of_gt_four_mul hσ hgt]

/-- At any interior equilibrium `(u_*, v_*)` (`0 ≤ α`, `0 ≤ β`), `α + u_* + β v_* = γ u_*`. -/
theorem interior_denom_eq_mul {σ η α β γ uStar vStar : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar)) :
    α + uStar + β * vStar = γ * uStar := by
  obtain ⟨hu, hv, hF⟩ := (isInteriorEquilibrium_iff σ η α β γ (uStar, vStar)).mp hE
  have hden : 0 < α + uStar + β * vStar := by nlinarith
  have hF2 : reactionF₂ α β γ uStar vStar = 0 := by simpa using congrArg Prod.snd hF
  rw [reactionF₂_eq_mul_predatorNullcline, mul_eq_zero] at hF2
  have hf2 : predatorNullcline α β γ uStar vStar = 0 := hF2.resolve_left hv.ne'
  rw [predatorNullcline_apply, sub_eq_zero, div_eq_iff hden.ne', one_mul] at hf2
  exact hf2.symm

/-- Complete algebraic characterization of interior coexistence equilibria `(u_*, v_*)` for
positive parameters `α, β, γ, σ, η > 0`. -/
theorem isInteriorEquilibrium_iff_cubic {σ η α β γ uStar vStar : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hσ : 0 < σ) (_hη : 0 < η) :
    IsInteriorEquilibrium σ η α β γ (uStar, vStar) ↔
      1 < γ ∧ 4 * η < σ ∧ max (α / (γ - 1)) (axialRoot₂ σ η) < uStar ∧
        uStar < axialRoot₁ σ η ∧ interiorCubic α β γ σ η uStar = 0 ∧
        vStar = predatorEquilibriumCoord α β γ uStar := by
  constructor
  · intro hE
    have hden_eq := interior_denom_eq_mul hα.le hβ.le hE
    obtain ⟨hu, hv, hF⟩ := (isInteriorEquilibrium_iff σ η α β γ (uStar, vStar)).mp hE
    have hv_eq : vStar = predatorEquilibriumCoord α β γ uStar := by
      rw [predatorEquilibriumCoord_apply, eq_div_iff hβ.ne']; linarith
    have hnum_pos : 0 < (γ - 1) * uStar - α := by
      have : β * vStar = (γ - 1) * uStar - α := by linarith
      nlinarith
    have hγ1_pos : 0 < γ - 1 := by by_contra hle; push Not at hle; nlinarith
    have hu_gt_tc : α / (γ - 1) < uStar := (div_lt_iff₀ hγ1_pos).mpr (by linarith)
    have h4 : 4 * η < σ := by
      by_contra hle; push Not at hle
      exact not_isInteriorEquilibrium_of_le_four_mul hα hβ hσ hle (uStar, vStar) hE
    have hF1 : reactionF₁ σ η α β uStar vStar = 0 := by simpa using congrArg Prod.fst hF
    rw [reactionF₁_eq_mul_preyNullcline, mul_eq_zero] at hF1
    have hf1 : preyNullcline σ η α β uStar vStar = 0 := hF1.resolve_left hu.ne'
    rw [preyNullcline_apply, hden_eq, sub_eq_zero] at hf1
    have hax_pos : 0 < axialPoly σ η uStar := by rw [axialPoly_apply, hf1]; positivity
    obtain ⟨hu_gt2, hu_lt1⟩ := (axialPoly_pos_iff_of_gt_four_mul hσ h4 uStar).mp hax_pos
    have hcub : interiorCubic α β γ σ η uStar = 0 := by
      rw [interiorCubic_eq_sub, axialPoly_apply, hf1]
      have hgu : γ * uStar ≠ 0 := mul_ne_zero hγ.ne' hu.ne'
      field_simp [hgu]; linarith
    exact ⟨by linarith, h4, max_lt hu_gt_tc hu_gt2, hu_lt1, hcub, hv_eq⟩
  · rintro ⟨hγ1, h4, hmax, hu_lt1, hcub, rfl⟩
    have hγ1_pos : 0 < γ - 1 := sub_pos.mpr hγ1
    have hu_gt_tc : α / (γ - 1) < uStar := (le_max_left _ _).trans_lt hmax
    have hu : 0 < uStar := (div_pos hα hγ1_pos).trans hu_gt_tc
    have hv : 0 < predatorEquilibriumCoord α β γ uStar := by
      rw [predatorEquilibriumCoord_apply]
      exact div_pos (by linarith [(div_lt_iff₀ hγ1_pos).mp hu_gt_tc]) hβ
    have hden_eq : α + uStar + β * predatorEquilibriumCoord α β γ uStar = γ * uStar := by
      rw [predatorEquilibriumCoord_apply, mul_div_cancel₀ _ hβ.ne']; ring
    have hgu : γ * uStar ≠ 0 := mul_ne_zero (by linarith) hu.ne'
    rw [isInteriorEquilibrium_iff]; refine ⟨hu, hv, Prod.ext ?_ ?_⟩
    · rw [temporalField_apply, reactionF₁_eq_mul_preyNullcline, preyNullcline_apply, hden_eq]
      rw [interiorCubic_eq_sub] at hcub
      have hbv : β * predatorEquilibriumCoord α β γ uStar = (γ - 1) * uStar - α := by
        rw [predatorEquilibriumCoord_apply, mul_div_cancel₀ _ hβ.ne']; ring
      have hax : axialPoly σ η uStar = predatorEquilibriumCoord α β γ uStar / (γ * uStar) := by
        rw [eq_div_iff hgu]
        exact mul_left_cancel₀ hβ.ne' (by linarith : β * (axialPoly σ η uStar * (γ * uStar)) =
          β * predatorEquilibriumCoord α β γ uStar)
      rw [← axialPoly_apply, hax, sub_self, mul_zero]
    · rw [temporalField_apply, reactionF₂_eq_mul_predatorNullcline, predatorNullcline_apply,
        hden_eq, div_self hgu, sub_self, mul_zero]

/-- Intermediate-value existence of an interior coexistence equilibrium whenever `1 < γ`,
`4 η < σ`, and `axialRoot₂ σ η < α / (γ - 1) < axialRoot₁ σ η`. -/
theorem exists_isInteriorEquilibrium {σ η α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η)
    (hγ1 : 1 < γ) (h4 : 4 * η < σ) (hlo : axialRoot₂ σ η < α / (γ - 1))
    (hhi : α / (γ - 1) < axialRoot₁ σ η) :
    ∃ E : ℝ × ℝ, IsInteriorEquilibrium σ η α β γ E := by
  have hσ : 0 < σ := by linarith
  have hγ : 0 < γ := by linarith
  have hγ1_pos : 0 < γ - 1 := sub_pos.mpr hγ1
  set a := α / (γ - 1); set b := axialRoot₁ σ η
  have hQa : interiorCubic α β γ σ η a < 0 := by
    rw [interiorCubic_eq_sub, show (γ - 1) * a - α = 0 by dsimp [a]; field_simp [hγ1_pos.ne']; ring,
      zero_sub, neg_lt_zero]
    exact mul_pos (mul_pos (mul_pos hβ hγ) (div_pos hα hγ1_pos))
      ((axialPoly_pos_iff_of_gt_four_mul hσ h4 a).mpr ⟨hlo, hhi⟩)
  have hQb : 0 < interiorCubic α β γ σ η b := by
    rw [interiorCubic_eq_sub,
      (axialPoly_eq_zero_iff_of_gt_four_mul hσ h4 b).mpr (Or.inl rfl), mul_zero, sub_zero]
    linarith [(div_lt_iff₀ hγ1_pos).mp hhi]
  have hcont : ContinuousOn (interiorCubic α β γ σ η) (Icc a b) := by
    rw [interiorCubic_def]; fun_prop
  obtain ⟨uStar, hu_mem, hQ0⟩ := intermediate_value_Icc hhi.le hcont ⟨hQa.le, hQb.le⟩
  have hu_gt_a : a < uStar := lt_of_le_of_ne hu_mem.1 fun h ↦ by subst h; linarith
  have hu_lt_b : uStar < b := lt_of_le_of_ne hu_mem.2 fun h ↦ by subst h; linarith
  exact ⟨(uStar, predatorEquilibriumCoord α β γ uStar),
    (isInteriorEquilibrium_iff_cubic hα hβ hγ hσ hη).mpr
      ⟨hγ1, h4, max_lt hu_gt_a (hlo.trans hu_gt_a), hu_lt_b, hQ0, rfl⟩⟩

/-- Whenever `α + 1 < γ` and `transcriticalThreshold α γ η < σ`, an interior coexistence equilibrium
exists for every `β > 0`. -/
theorem exists_isInteriorEquilibrium_of_gt_transcritical {σ η α β γ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hη : 0 < η) (hγ : α + 1 < γ) (hσ : transcriticalThreshold α γ η < σ) :
    ∃ E : ℝ × ℝ, IsInteriorEquilibrium σ η α β γ E := by
  have hγ1 : 1 < γ := by linarith
  have hγ1_pos : 0 < γ - 1 := sub_pos.mpr hγ1
  have hden_pos : 0 < α * (γ - α - 1) := mul_pos hα (by linarith)
  rw [transcriticalThreshold_apply] at hσ
  have hσ_pos : 0 < σ := (div_pos (mul_pos hη (sq_pos_of_pos hγ1_pos)) hden_pos).trans hσ
  have hax_pos : 0 < axialPoly σ η (α / (γ - 1)) := by
    rw [axialPoly_apply, show σ * (α / (γ - 1)) * (1 - α / (γ - 1)) - η =
        (σ * (α * (γ - α - 1)) - η * (γ - 1) ^ 2) / (γ - 1) ^ 2 by
      field_simp [hγ1_pos.ne']; ring]
    exact div_pos (by linarith [(div_lt_iff₀ hden_pos).mp hσ]) (sq_pos_of_pos hγ1_pos)
  have h4 : 4 * η < σ := by
    rw [axialPoly_complete_sq] at hax_pos; nlinarith [sq_nonneg (α / (γ - 1) - 1 / 2)]
  obtain ⟨hlo, hhi⟩ := (axialPoly_pos_iff_of_gt_four_mul hσ_pos h4 _).mp hax_pos
  exact exists_isInteriorEquilibrium hα hβ hη hγ1 h4 hlo hhi

/-! ### 3. Fréchet Derivative, Jacobians, and Dynamical Stability -/

/-- Whenever `α + u + β v ≠ 0`, `temporalField σ η α β γ` is `C^∞` at `(u, v)`. -/
theorem contDiffAt_temporalField {σ η α β γ u v : ℝ} (hden : α + u + β * v ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞ω) (temporalField σ η α β γ) (u, v) := by
  rw [temporalField_def]; simp only [reactionF₁_apply, reactionF₂_apply]
  fun_prop (disch := exact hden)

/-- Exact Fréchet derivative of `temporalField σ η α β γ` at `(u, v)` when `α + u + β v ≠ 0`. -/
theorem hasFDerivAt_temporalField {σ η α β γ u v : ℝ} (hden : α + u + β * v ≠ 0) :
    HasFDerivAt (temporalField σ η α β γ)
      (ODE.prodMatrixCLM (equilibriumJacobian σ η α β γ u v)) (u, v) := by
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  set D : ℝ := α + u + β * v with hD_def
  have hfst : HasFDerivAt Prod.fst fstL (u, v) := fstL.hasFDerivAt
  have hsnd : HasFDerivAt Prod.snd sndL (u, v) := sndL.hasFDerivAt
  have hD : HasFDerivAt (fun z : ℝ × ℝ ↦ α + z.1 + β * z.2) (fstL + β • sndL) (u, v) := by
    simpa only [zero_add] using ((hasFDerivAt_const α (u, v)).fun_add hfst).fun_add
      (hsnd.const_mul β)
  have hD_inv : HasFDerivAt (fun z : ℝ × ℝ ↦ (α + z.1 + β * z.2)⁻¹)
      ((-1 / D ^ 2) • (fstL + β • sndL)) (u, v) :=
    ((hasDerivAt_inv hden).hasFDerivAt.comp (u, v) hD).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by simp [D, neg_div]; ring)
  have huv : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 * z.2) (v • fstL + u • sndL) (u, v) :=
    (hfst.fun_mul hsnd).congr_fderiv (ContinuousLinearMap.ext fun z ↦ by simp [fstL, sndL]; ring)
  have hquot := huv.fun_mul hD_inv
  have h1d : HasDerivAt (fun x : ℝ ↦ σ * x ^ 2 * (1 - x) - η * x) (σ * u * (2 - 3 * u) - η) u := by
    refine ((((hasDerivAt_pow 2 u).const_mul σ).mul
      ((hasDerivAt_id u).const_sub 1)).sub ((hasDerivAt_id u).const_mul η)).congr_deriv ?_
    dsimp only [id_eq]; ring
  have hpoly : HasFDerivAt (fun z : ℝ × ℝ ↦ σ * z.1 ^ 2 * (1 - z.1) - η * z.1)
      ((σ * u * (2 - 3 * u) - η) • fstL) (u, v) := by
    refine (h1d.hasFDerivAt.comp (u, v) hfst).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp [fstL]; ring
  have hF1 : HasFDerivAt (fun z : ℝ × ℝ ↦ reactionF₁ σ η α β z.1 z.2)
      ((equilibriumJacobian σ η α β γ u v 0 0) • fstL +
        (equilibriumJacobian σ η α β γ u v 0 1) • sndL) (u, v) := by
    simp only [reactionF₁_apply, div_eq_mul_inv]
    refine (hpoly.fun_sub hquot).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp only [equilibriumJacobian_def, ← hD_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_apply, add_apply, smul_apply, fstL, sndL,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, div_eq_mul_inv]
    field_simp [hden]; ring
  have hF2 : HasFDerivAt (fun z : ℝ × ℝ ↦ reactionF₂ α β γ z.1 z.2)
      ((equilibriumJacobian σ η α β γ u v 1 0) • fstL +
        (equilibriumJacobian σ η α β γ u v 1 1) • sndL) (u, v) := by
    have hγq := (hquot.const_mul γ).congr_of_eventuallyEq
      (f₁ := fun z : ℝ × ℝ ↦ γ * z.1 * z.2 * (α + z.1 + β * z.2)⁻¹)
      (Eventually.of_forall fun z ↦ by dsimp only; ring)
    simp only [reactionF₂_apply, div_eq_mul_inv]
    refine (hγq.fun_sub hsnd).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp only [equilibriumJacobian_def, ← hD_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_apply, add_apply, smul_apply, fstL, sndL,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, div_eq_mul_inv]
    field_simp [hden]; ring
  rw [temporalField_def, ODE.prodMatrixCLM_def]
  exact hF1.prodMk hF2

/-- Entrywise relationship between `equilibriumJacobian` and `coexistenceJacobian` at any interior
equilibrium `(u_*, v_*)`: entry `(0, 0)` differs by `-(1 - u_*) v_* / (β v_* + α + u_*)²`. -/
theorem equilibriumJacobian_coexistence_rel {σ η α β γ uStar vStar : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar)) :
    let D := β * vStar + α + uStar
    equilibriumJacobian σ η α β γ uStar vStar =
      coexistenceJacobian σ α β γ uStar vStar - !![(1 - uStar) * vStar / D ^ 2, 0; 0, 0] := by
  intro D
  have hden_eq := interior_denom_eq_mul hα.le hβ.le hE
  obtain ⟨hu, hv, hF⟩ := (isInteriorEquilibrium_iff σ η α β γ (uStar, vStar)).mp hE
  have hD_eq : α + uStar + β * vStar = D := by dsimp [D]; ring
  have hD_pos : 0 < D := by rw [← hD_eq]; nlinarith
  have hF1 : reactionF₁ σ η α β uStar vStar = 0 := by simpa using congrArg Prod.fst hF
  rw [reactionF₁_eq_mul_preyNullcline, mul_eq_zero] at hF1
  have hf1 : preyNullcline σ η α β uStar vStar = 0 := hF1.resolve_left hu.ne'
  rw [preyNullcline_apply, hD_eq] at hf1
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, equilibriumJacobian_def, coexistenceJacobian_def,
      coexistenceJacA10_apply, hD_eq, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero]
    rw [show β * vStar + α + uStar = D from rfl, show η = σ * uStar * (1 - uStar) - vStar / D by
      linarith]
    field_simp [hD_pos.ne']; ring
  · simp only [Fin.zero_eta, Fin.mk_one, equilibriumJacobian_def, coexistenceJacobian_def,
      coexistenceJacA01_apply, hD_eq, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero]
    rfl
  · simp only [Fin.zero_eta, Fin.mk_one, equilibriumJacobian_def, coexistenceJacobian_def,
      coexistenceJacB10_apply, hD_eq, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero]
    rw [show β * vStar + α + uStar = D from rfl]; ring
  · simp only [Fin.mk_one, equilibriumJacobian_def, coexistenceJacobian_def,
      coexistenceJacB01_apply, hD_eq, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, sub_zero]
    rw [show β * vStar + α + uStar = D from rfl, show γ * uStar = D from hden_eq.symm.trans hD_eq]
    field_simp [hD_pos.ne']; ring

private lemma interior_coexistence_diff_pos {σ η α β γ uStar vStar : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hσ : 0 < σ) (hη : 0 < η) (hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar)) :
    0 < (1 - uStar) * vStar / (β * vStar + α + uStar) ^ 2 ∧
      0 < β * vStar / (β * vStar + α + uStar) := by
  obtain ⟨_, h4, _, hu_lt1, _, _⟩ := (isInteriorEquilibrium_iff_cubic hα hβ hγ hσ hη).mp hE
  obtain ⟨_, _, _, h1_lt1, _, _⟩ := axialRoots_bounds_and_vieta hσ hη h4
  obtain ⟨hu, hv, _⟩ := (isInteriorEquilibrium_iff σ η α β γ (uStar, vStar)).mp hE
  have hD : 0 < β * vStar + α + uStar := by linarith [mul_pos hβ hv]
  exact ⟨div_pos (mul_pos (sub_pos.mpr (hu_lt1.trans h1_lt1)) hv) (sq_pos_of_pos hD),
    div_pos (mul_pos hβ hv) hD⟩

/-- At every interior coexistence equilibrium (`α, β, γ, σ, η > 0`), `equilibriumJacobian` differs
strictly from `coexistenceJacobian`. -/
theorem equilibriumJacobian_ne_coexistenceJacobian {σ η α β γ uStar vStar : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hσ : 0 < σ) (hη : 0 < η)
    (hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar)) :
    equilibriumJacobian σ η α β γ uStar vStar ≠ coexistenceJacobian σ α β γ uStar vStar := by
  obtain ⟨hpos, _⟩ := interior_coexistence_diff_pos hα hβ hγ hσ hη hE
  intro heq
  have h00 := congrFun (congrFun (equilibriumJacobian_coexistence_rel hα hβ hE) 0) 0
  rw [heq] at h00
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero] at h00
  linarith

/-- At any interior equilibrium, `(equilibriumJacobian ...).trace < coexistenceTrace ...`. -/
theorem equilibriumJacobian_coexistence_trace_lt {σ η α β γ uStar vStar : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hσ : 0 < σ) (hη : 0 < η)
    (hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar)) :
    (equilibriumJacobian σ η α β γ uStar vStar).trace < coexistenceTrace σ α β uStar vStar := by
  obtain ⟨hpos, _⟩ := interior_coexistence_diff_pos hα hβ hγ hσ hη hE
  rw [equilibriumJacobian_coexistence_rel hα hβ hE, Matrix.trace_fin_two, coexistenceJacobian_def,
    coexistenceTrace_apply]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
  linarith

/-- At any interior equilibrium, `coexistenceDet ... < (equilibriumJacobian ...).det`. -/
theorem equilibriumJacobian_coexistence_det_gt {σ η α β γ uStar vStar : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hσ : 0 < σ) (hη : 0 < η)
    (hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar)) :
    coexistenceDet σ α β γ uStar vStar < (equilibriumJacobian σ η α β γ uStar vStar).det := by
  obtain ⟨hpos1, hpos2⟩ := interior_coexistence_diff_pos hα hβ hγ hσ hη hE
  have hpos := mul_pos hpos1 hpos2
  rw [equilibriumJacobian_coexistence_rel hα hβ hE, Matrix.det_fin_two, coexistenceJacobian_def,
    coexistenceDet_apply, coexistenceJacB01_apply]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
  linarith

/-- Determinant identity `det J(E_*) = (v_* / (γ² u_*)) Q'(u_*)` at any interior equilibrium. -/
theorem equilibriumJacobian_coexistence_det_eq_deriv_cubic {σ η α β γ uStar vStar : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar)) :
    (equilibriumJacobian σ η α β γ uStar vStar).det =
      vStar / (γ ^ 2 * uStar) * deriv (interiorCubic α β γ σ η) uStar := by
  have hden_eq := interior_denom_eq_mul hα.le hβ.le hE
  obtain ⟨hu, _, hF⟩ := (isInteriorEquilibrium_iff σ η α β γ (uStar, vStar)).mp hE
  have hF1 : reactionF₁ σ η α β uStar vStar = 0 := by simpa using congrArg Prod.fst hF
  rw [reactionF₁_eq_mul_preyNullcline, mul_eq_zero] at hF1
  have hf1 : preyNullcline σ η α β uStar vStar = 0 := hF1.resolve_left hu.ne'
  rw [preyNullcline_apply, hden_eq] at hf1
  have hdQ : deriv (interiorCubic α β γ σ η) uStar =
      3 * (σ * γ * β) * uStar ^ 2 - 2 * (σ * γ * β) * uStar + (β * η * γ + γ - 1) := by
    have hd : HasDerivAt (interiorCubic α β γ σ η)
        ((σ * γ * β) * (3 * uStar ^ (3 - 1)) - (σ * γ * β) * (2 * uStar ^ (2 - 1)) +
          (β * η * γ + γ - 1) * 1 - 0) uStar := by
      rw [interiorCubic_def]
      exact ((((hasDerivAt_pow 3 uStar).const_mul (σ * γ * β)).sub
        ((hasDerivAt_pow 2 uStar).const_mul (σ * γ * β))).add
        ((hasDerivAt_id uStar).const_mul (β * η * γ + γ - 1))).sub (hasDerivAt_const uStar α)
    rw [hd.deriv]; ring
  have hD_eq : β * vStar + α + uStar = γ * uStar := by linarith
  rw [equilibriumJacobian_coexistence_rel hα hβ hE, Matrix.det_fin_two, coexistenceJacobian_def,
    hdQ]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
    coexistenceJacA10_apply, coexistenceJacA01_apply, coexistenceJacB10_apply,
    coexistenceJacB01_apply, hD_eq]
  have hgu : γ * uStar ≠ 0 := mul_ne_zero hγ.ne' hu.ne'
  rw [show η = σ * uStar * (1 - uStar) - vStar / (γ * uStar) by linarith]
  field_simp [hγ.ne', hu.ne', hgu]
  rw [show α = (γ - 1) * uStar - β * vStar by linarith]; ring

/-- Trace of `coexistenceJacobian` equals `coexistenceTrace`. -/
@[simp]
theorem coexistenceJacobian_trace (σ α β γ uStar vStar : ℝ) :
    (coexistenceJacobian σ α β γ uStar vStar).trace = coexistenceTrace σ α β uStar vStar := by
  rw [coexistenceJacobian_def, Matrix.trace_fin_two, coexistenceTrace_apply]; rfl

/-- Determinant of `coexistenceJacobian` equals `coexistenceDet`. -/
@[simp]
theorem coexistenceJacobian_det (σ α β γ uStar vStar : ℝ) :
    (coexistenceJacobian σ α β γ uStar vStar).det = coexistenceDet σ α β γ uStar vStar := by
  rw [coexistenceJacobian_def, Matrix.det_fin_two, coexistenceDet_apply]; rfl

/-- Routh–Hurwitz characterization for `coexistenceJacobian`. -/
theorem coexistenceJacobian_isHurwitzStable_iff (σ α β γ uStar vStar : ℝ) :
    (coexistenceJacobian σ α β γ uStar vStar).IsHurwitzStable ↔
      coexistenceTrace σ α β uStar vStar < 0 ∧ 0 < coexistenceDet σ α β γ uStar vStar := by
  rw [Matrix.isHurwitzStable_fin_two_iff, coexistenceJacobian_trace, coexistenceJacobian_det]

/-- Exact diagonal Jacobian at the trivial equilibrium `E₀ = (0, 0)`. -/
theorem equilibriumJacobian_trivial (σ η α β γ : ℝ) :
    equilibriumJacobian σ η α β γ 0 0 = !![-η, 0; 0, -1] := by
  rw [equilibriumJacobian_def]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Characteristic roots of `equilibriumJacobian` at `E₀ = (0, 0)` are `-η` and `-1`. -/
theorem equilibriumJacobian_trivial_charpoly_roots (σ η α β γ : ℝ) (μ : ℂ) :
    ((equilibriumJacobian σ η α β γ 0 0).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = -(η : ℂ) ∨ μ = -1 := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, equilibriumJacobian_trivial, ODE.isPlanarCharRoot_iff]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero,
    Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_one]
  rw [show μ ^ 2 - (-(η : ℂ) + -1) * μ + -(η : ℂ) * -1 = (μ + (η : ℂ)) * (μ + 1) by ring,
    mul_eq_zero, add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg]

/-- When `0 < η`, `equilibriumJacobian σ η α β γ 0 0` is Hurwitz stable. -/
theorem isHurwitzStable_trivial {σ η α β γ : ℝ} (hη : 0 < η) :
    (equilibriumJacobian σ η α β γ 0 0).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, equilibriumJacobian_trivial, Matrix.trace_fin_two,
    Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linarith, by linarith⟩

/-- Nonlinear local asymptotic stability of `trivialEquilibrium = (0, 0)` when `α ≠ 0` and
`0 < η`. -/
theorem isLocallyAsymptoticallyStable_trivial {σ η α β γ : ℝ} (hα : α ≠ 0) (hη : 0 < η) :
    ODE.IsLocallyAsymptoticallyStable (temporalField σ η α β γ) trivialEquilibrium := by
  obtain ⟨htr, hdet⟩ := (Matrix.isHurwitzStable_fin_two_iff _).mp
    (isHurwitzStable_trivial (σ := σ) (α := α) (β := β) (γ := γ) hη)
  have hF0 : temporalField σ η α β γ trivialEquilibrium = 0 :=
    ((isTemporalEquilibrium_iff σ η α β γ trivialEquilibrium).mp
      (isTemporalEquilibrium_trivial σ η α β γ)).2.2
  rw [trivialEquilibrium_eq] at hF0 ⊢
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hF0
    (hasFDerivAt_temporalField (by simpa using hα)) htr hdet

/-- Upper-triangular Jacobian at any axial equilibrium `(u_j, 0)` with `axialPoly σ η u_j = 0`. -/
theorem equilibriumJacobian_axial {σ η α β γ u : ℝ} (hax : axialPoly σ η u = 0) :
    equilibriumJacobian σ η α β γ u 0 =
      !![σ * u * (1 - 2 * u), -(u * (α + u) / (α + u) ^ 2); 0, γ * u / (α + u) - 1] := by
  rw [axialPoly_apply] at hax; rw [equilibriumJacobian_def]
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, mul_zero, add_zero, zero_div,
      sub_zero]; linarith
  · simp [Matrix.of_apply]
  · simp [Matrix.of_apply]
  · simp [Matrix.of_apply]

/-- Eigenvalues of `equilibriumJacobian` at an axial equilibrium `(u_j, 0)` are
`σ u_j (1 - 2 u_j)` and `γ u_j / (α + u_j) - 1`. -/
theorem equilibriumJacobian_axial_charpoly_roots {σ η α β γ u : ℝ} (hax : axialPoly σ η u = 0)
    (μ : ℂ) :
    ((equilibriumJacobian σ η α β γ u 0).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = ((σ * u * (1 - 2 * u) : ℝ) : ℂ) ∨ μ = ((γ * u / (α + u) - 1 : ℝ) : ℂ) := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, equilibriumJacobian_axial hax, ODE.isPlanarCharRoot_iff]
  set a : ℝ := σ * u * (1 - 2 * u)
  set b : ℝ := γ * u / (α + u) - 1
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero,
    Complex.ofReal_add, Complex.ofReal_mul]
  rw [show μ ^ 2 - ((a : ℂ) + (b : ℂ)) * μ + (a : ℂ) * (b : ℂ) = (μ - (a : ℂ)) * (μ - (b : ℂ)) by
    ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma temporalField_axial_eq_zero {σ η α β γ u : ℝ} (hax : axialPoly σ η u = 0) :
    temporalField σ η α β γ (u, 0) = 0 := by
  rw [temporalField_apply, reactionF₁_eq_mul_preyNullcline, preyNullcline_zero_right, hax,
    mul_zero, reactionF₂_eq_mul_predatorNullcline, zero_mul]; rfl

/-- Nonlinear local asymptotic stability of an axial equilibrium `(u_j, 0)` when `1 / 2 < u_j` and
`(γ - 1) u_j < α` (`0 < α`, `0 < σ`). -/
theorem isLocallyAsymptoticallyStable_axial {σ η α β γ u : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hax : axialPoly σ η u = 0) (hu_half : 1 / 2 < u) (hpred : (γ - 1) * u < α) :
    ODE.IsLocallyAsymptoticallyStable (temporalField σ η α β γ) (u, 0) := by
  have hu_pos : 0 < u := by linarith
  have hden : 0 < α + u := by linarith
  have hlam1 : σ * u * (1 - 2 * u) < 0 := mul_neg_of_pos_of_neg (mul_pos hσ hu_pos) (by linarith)
  have hlam2 : γ * u / (α + u) - 1 < 0 := by rw [sub_neg, div_lt_one hden]; linarith
  refine ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (temporalField_axial_eq_zero hax) (hasFDerivAt_temporalField (by simpa using hden.ne')) ?_ ?_
  · rw [equilibriumJacobian_axial hax, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  · rw [equilibriumJacobian_axial hax, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
    exact mul_pos_of_neg_of_neg hlam1 hlam2

/-- Specialization to `1 < γ`: an axial equilibrium `(u_j, 0)` with `1 / 2 < u_j < α / (γ - 1)` is
locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_axial_of_gamma_gt_one {σ η α β γ u : ℝ} (hα : 0 < α)
    (hσ : 0 < σ) (hγ : 1 < γ) (hax : axialPoly σ η u = 0) (hu_half : 1 / 2 < u)
    (hu_tc : u < α / (γ - 1)) :
    ODE.IsLocallyAsymptoticallyStable (temporalField σ η α β γ) (u, 0) :=
  isLocallyAsymptoticallyStable_axial hα hσ hax hu_half
    (by linarith [(lt_div_iff₀ (sub_pos.mpr hγ)).mp hu_tc])

/-- When `γ ≤ 1` (`0 < α`, `0 < σ`), an axial equilibrium `(u_j, 0)` with `1 / 2 < u_j` is
unconditionally locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_axial_of_gamma_le_one {σ η α β γ u : ℝ} (hα : 0 < α)
    (hσ : 0 < σ) (hγ : γ ≤ 1) (hax : axialPoly σ η u = 0) (hu_half : 1 / 2 < u) :
    ODE.IsLocallyAsymptoticallyStable (temporalField σ η α β γ) (u, 0) :=
  isLocallyAsymptoticallyStable_axial hα hσ hax hu_half (by nlinarith)

/-- Nonlinear saddle instability `¬ IsLyapunovStable` of an axial equilibrium `(u_j, 0)` (`u_j > 0`)
when `1 < γ` and either `max (α / (γ - 1)) (1 / 2) < u_j` or `u_j < min (α / (γ - 1)) (1 / 2)`. -/
theorem not_isLyapunovStable_axial_saddle {σ η α β γ u : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hγ : 1 < γ) (hu : 0 < u) (hax : axialPoly σ η u = 0)
    (hsaddle : max (α / (γ - 1)) (1 / 2) < u ∨ u < min (α / (γ - 1)) (1 / 2)) :
    ¬ ODE.IsLyapunovStable (temporalField σ η α β γ) (u, 0) := by
  have hden : 0 < α + u := by linarith
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hdet : (equilibriumJacobian σ η α β γ u 0).det < 0 := by
    rw [equilibriumJacobian_axial hax, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
    rcases hsaddle with hgt | hlt
    · have h1 : 1 / 2 < u := (le_max_right _ _).trans_lt hgt
      have h2 : α / (γ - 1) < u := (le_max_left _ _).trans_lt hgt
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hσ hu) (by linarith))
        (by rw [sub_pos, one_lt_div hden]; linarith [(div_lt_iff₀ hγ1).mp h2])
    · have h1 : u < 1 / 2 := hlt.trans_le (min_le_right _ _)
      have h2 : u < α / (γ - 1) := hlt.trans_le (min_le_left _ _)
      exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hσ hu) (by linarith))
        (by rw [sub_neg, div_lt_one hden]; linarith [(lt_div_iff₀ hγ1).mp h2])
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg (temporalField_axial_eq_zero hax)
    ((contDiffAt_temporalField (by simpa using hden.ne')).of_le le_top)
    (hasFDerivAt_temporalField (by simpa using hden.ne')) hdet

private def toFinTwoCLM : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin 2 ↦
    if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma toFinTwoCLM_apply_zero (p : ℝ × ℝ) : toFinTwoCLM p 0 = p.1 := rfl
private lemma toFinTwoCLM_apply_one (p : ℝ × ℝ) : toFinTwoCLM p 1 = p.2 := rfl

private lemma not_isLyapunovStable_of_contDiffAt_trace_pos_det_pos {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ} (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hf' : HasFDerivAt f (ODE.prodMatrixCLM M) x₀) (htr : 0 < M.trace) (hdet : 0 < M.det) :
    ¬ ODE.IsLyapunovStable f x₀ := by
  intro hstab
  let Q := ODE.planarHurwitzLyapunov M
  let C : ℝ := M.det + (Mᵀ * M).trace
  have hC : 0 < C := by
    have : 0 ≤ (Mᵀ * M).trace := by rw [ODE.trace_transpose_mul_self_finTwo]; positivity
    linarith
  let γ : ℝ := M.trace * M.det
  have hγ : 0 < γ := mul_pos htr hdet
  let B : ℝ := |Q 0 0| + |Q 0 1| + |Q 1 0| + |Q 1 1| + 1
  have hB : 0 < B := by positivity
  let η : ℝ := γ / (2 * B)
  let μ : ℝ := γ / C
  have hμ : 0 < μ := div_pos hγ hC
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hf'.isLittleO) (div_pos hγ (by positivity) : 0 < η))
  obtain ⟨K, U, hU, hK⟩ := hf_c1.exists_lipschitzOnWith
  obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := min (ρ / 2) (R / 2)
  have hε : 0 < ε := lt_min (half_pos hρ) (half_pos hR)
  have hε_ρ : ε < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 ε hε
  let s : ℝ := min (δ / 2) (ε / 2)
  have hs : 0 < s := lt_min (half_pos hδ) (half_pos hε)
  let y₀ : ℝ × ℝ := (x₀.1 + s, x₀.2)
  have hy₀_norm : ‖y₀ - x₀‖ = s := by
    rw [show y₀ - x₀ = (s, 0) by ext <;> simp [y₀]]
    change max |s| |(0 : ℝ)| = s; rw [abs_of_pos hs, abs_zero, max_eq_left hs.le]
  obtain ⟨x, hx_sol, hx_ball⟩ := ODE.exists_globalForwardODESol_of_compact_trap
    isOpen_ball (fun z hz ↦ ⟨K, ball x₀ R, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz),
      hK.mono hR_sub⟩) (isCompact_closedBall x₀ ε)
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hR)))
    (by rw [mem_closedBall, dist_eq_norm, hy₀_norm]
        exact (min_le_right _ _).trans (half_le_self hε.le))
    (fun T hT y hy t ht ↦ by
      have hlt := hδ_stab T hT y (by rw [hy.apply_zero]; exact hy.mono_domain (subset_univ _))
        (by rw [hy.apply_zero, hy₀_norm]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)) t ht
      rw [mem_closedBall, dist_eq_norm]; exact hlt.le)
  let V : ℝ → ℝ := fun t ↦ toFinTwoCLM (x t - x₀) ⬝ᵥ (Q *ᵥ toFinTwoCLM (x t - x₀))
  have hV_cont : ContinuousOn (fun t ↦ -V t) (Ici 0) := by
    have hc : Continuous fun p : ℝ × ℝ ↦ toFinTwoCLM (p - x₀) ⬝ᵥ (Q *ᵥ toFinTwoCLM (p - x₀)) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, toFinTwoCLM_apply_zero,
        toFinTwoCLM_apply_one]; fun_prop
    exact (hc.comp_continuousOn hx_sol.continuousOn).neg
  let V' : ℝ → ℝ := fun t ↦ 2 * M.trace * M.det * ((x t - x₀).1 ^ 2 + (x t - x₀).2 ^ 2) +
    2 * (toFinTwoCLM (f (x t) - ODE.prodMatrixCLM M (x t - x₀)) ⬝ᵥ (Q *ᵥ toFinTwoCLM (x t - x₀)))
  have hV_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt (fun r ↦ -V r) (-V' t) (Ici t) t := fun t ht ↦ by
    have hw : HasDerivWithinAt (fun r ↦ toFinTwoCLM (x r - x₀)) (toFinTwoCLM (f (x t)))
        (Ici t) t := by
      simpa only [Function.comp_def] using toFinTwoCLM.hasFDerivAt.comp_hasDerivWithinAt t
        ((hx_sol.hasDerivWithinAt_Ici ht).sub_const x₀)
    refine ((ODE.hasDerivWithinAt_dotProduct_mulVec_finTwo Q hw).congr_deriv ?_).neg
    let w := toFinTwoCLM (x t - x₀)
    let e := toFinTwoCLM (f (x t) - ODE.prodMatrixCLM M (x t - x₀))
    have hsplit : toFinTwoCLM (f (x t)) = M *ᵥ w + e := by
      ext i; fin_cases i <;> simp [w, e, toFinTwoCLM_apply_zero, toFinTwoCLM_apply_one,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hlin : (M *ᵥ w) ⬝ᵥ (Q *ᵥ w) + w ⬝ᵥ (Q *ᵥ (M *ᵥ w)) =
        2 * M.trace * M.det * ((x t - x₀).1 ^ 2 + (x t - x₀).2 ^ 2) := by
      rw [show (M *ᵥ w) ⬝ᵥ (Q *ᵥ w) + w ⬝ᵥ (Q *ᵥ (M *ᵥ w)) = w ⬝ᵥ ((Q * M + Mᵀ * Q) *ᵥ w) by
        simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]; ring,
        ODE.planarHurwitzLyapunov_mul_add_transpose_mul]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, w, toFinTwoCLM_apply_zero,
        toFinTwoCLM_apply_one]; ring
    have hsym : w ⬝ᵥ (Q *ᵥ e) = e ⬝ᵥ (Q *ᵥ w) := by
      have h01 : Q 0 1 = Q 1 0 := by
        simpa using congrFun (congrFun (ODE.planarHurwitzLyapunov_transpose M) 1) 0
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01]; ring
    change (toFinTwoCLM (f (x t))) ⬝ᵥ (Q *ᵥ w) + w ⬝ᵥ (Q *ᵥ toFinTwoCLM (f (x t))) =
      2 * M.trace * M.det * ((x t - x₀).1 ^ 2 + (x t - x₀).2 ^ 2) + 2 * (e ⬝ᵥ (Q *ᵥ w))
    rw [hsplit, add_dotProduct, Matrix.mulVec_add, dotProduct_add, hsym]; linarith
  have hV_ineq : ∀ t ∈ Ici 0, -V' t ≤ -(-μ) * (-V t) := fun t ht ↦ by
    let p := x t - x₀; let q := f (x t) - ODE.prodMatrixCLM M p
    have hp_norm : ‖p‖ ≤ ε := by simpa [p, mem_closedBall, dist_eq_norm] using hx_ball t ht
    have hrem : ‖q‖ ≤ η * ‖p‖ := by
      simpa only [q, p, hf0, sub_zero] using
        hρ_ball (y := x t) (by rw [dist_eq_norm]; exact hp_norm.trans_lt hε_ρ)
    have ht_bd (a b c : ℝ) (ha : |a| ≤ ‖q‖) (hc : |c| ≤ ‖p‖) : |a * (b * c)| ≤ |b| * ‖q‖ * ‖p‖ := by
      rw [abs_mul, abs_mul]
      nlinarith [mul_le_mul ha hc (abs_nonneg c) (norm_nonneg q), abs_nonneg b]
    have hdot_abs : |toFinTwoCLM q ⬝ᵥ (Q *ᵥ toFinTwoCLM p)| ≤ B * ‖q‖ * ‖p‖ := by
      rw [show toFinTwoCLM q ⬝ᵥ (Q *ᵥ toFinTwoCLM p) =
          q.1 * (Q 0 0 * p.1) + q.1 * (Q 0 1 * p.2) + q.2 * (Q 1 0 * p.1) + q.2 * (Q 1 1 * p.2) by
        simp [toFinTwoCLM_apply_zero, toFinTwoCLM_apply_one, dotProduct, Matrix.mulVec,
          Fin.sum_univ_two]; ring]
      dsimp [B]
      nlinarith [ht_bd q.1 (Q 0 0) p.1 (le_max_left _ _) (le_max_left _ _),
        ht_bd q.1 (Q 0 1) p.2 (le_max_left _ _) (le_max_right _ _),
        ht_bd q.2 (Q 1 0) p.1 (le_max_right _ _) (le_max_left _ _),
        ht_bd q.2 (Q 1 1) p.2 (le_max_right _ _) (le_max_right _ _),
        abs_add_le (q.1 * (Q 0 0 * p.1) + q.1 * (Q 0 1 * p.2) + q.2 * (Q 1 0 * p.1))
          (q.2 * (Q 1 1 * p.2)),
        abs_add_le (q.1 * (Q 0 0 * p.1) + q.1 * (Q 0 1 * p.2)) (q.2 * (Q 1 0 * p.1)),
        abs_add_le (q.1 * (Q 0 0 * p.1)) (q.1 * (Q 0 1 * p.2)), norm_nonneg q, norm_nonneg p]
    have hdot_low := (abs_le.mp hdot_abs).1
    have hrem2 : B * ‖q‖ * ‖p‖ ≤ (γ / 2) * ‖p‖ ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrem hB.le) (norm_nonneg p)
      have h2 : B * (η * ‖p‖) * ‖p‖ = (γ / 2) * ‖p‖ ^ 2 := by dsimp [η]; field_simp [hB.ne']
      linarith
    have hnorm_sq : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
      change (max |p.1| |p.2|) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2
      rcases max_cases |p.1| |p.2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs] <;>
        nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have hup : V t / C ≤ p.1 ^ 2 + p.2 ^ 2 := (div_le_iff₀ hC).mpr (by
      rw [mul_comm]; simpa [V, p, toFinTwoCLM_apply_zero, toFinTwoCLM_apply_one] using
        ODE.planarHurwitzLyapunov_quadForm_upper M (toFinTwoCLM p))
    have h5 : μ * V t ≤ γ * (p.1 ^ 2 + p.2 ^ 2) := by
      simpa [show γ * (V t / C) = μ * V t by dsimp [μ]; ring] using
        mul_le_mul_of_nonneg_left hup hγ.le
    change -(2 * M.trace * M.det * (p.1 ^ 2 + p.2 ^ 2) +
      2 * (toFinTwoCLM q ⬝ᵥ (Q *ᵥ toFinTwoCLM p))) ≤ -(-μ) * (-V t)
    nlinarith [mul_le_mul_of_nonneg_left hnorm_sq hγ.le,
      show 2 * M.trace * M.det = 2 * γ by dsimp [γ]; ring]
  have hV0 : M.det * s ^ 2 ≤ V 0 := by
    have hsub : x 0 - x₀ = (s, 0) := by rw [hx_sol.apply_zero]; ext <;> simp [y₀]
    have hlow := ODE.planarHurwitzLyapunov_quadForm_lower M (toFinTwoCLM (s, 0))
    simp only [toFinTwoCLM_apply_zero, toFinTwoCLM_apply_one] at hlow
    dsimp only [V]; rw [hsub]; linarith
  have hV0_pos : 0 < V 0 := (mul_pos hdet (sq_pos_of_pos hs)).trans_le hV0
  let T : ℝ := (2 * C * ε ^ 2 / V 0) / μ
  have hT : 0 ≤ T := by positivity
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_ineq hT
  rw [sub_zero, neg_neg] at hgron
  have hVT_up : V T ≤ 2 * C * ε ^ 2 := by
    have hpT : ‖x T - x₀‖ ≤ ε := by simpa [mem_closedBall, dist_eq_norm] using hx_ball T hT
    have h1 : |(x T - x₀).1| ≤ ‖x T - x₀‖ := le_max_left _ _
    have h2 : |(x T - x₀).2| ≤ ‖x T - x₀‖ := le_max_right _ _
    have hsum : (x T - x₀).1 ^ 2 + (x T - x₀).2 ^ 2 ≤ 2 * ε ^ 2 := by
      nlinarith [sq_abs (x T - x₀).1, sq_abs (x T - x₀).2, abs_nonneg (x T - x₀).1,
        abs_nonneg (x T - x₀).2, norm_nonneg (x T - x₀)]
    have hu := ODE.planarHurwitzLyapunov_quadForm_upper M (toFinTwoCLM (x T - x₀))
    simp only [toFinTwoCLM_apply_zero, toFinTwoCLM_apply_one] at hu
    exact hu.trans ((mul_le_mul_of_nonneg_left hsum hC.le).trans_eq (by ring))
  have hexp : V 0 + 2 * C * ε ^ 2 ≤ V 0 * Real.exp (μ * T) := by
    rw [show V 0 + 2 * C * ε ^ 2 = V 0 * (1 + μ * T) by dsimp [T]; field_simp [hμ.ne', hV0_pos.ne']]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (μ * T)]) hV0_pos.le
  linarith

/-- Nonlinear source instability `¬ IsLyapunovStable` of an axial equilibrium `(u_j, 0)` when
`1 < γ` and `α / (γ - 1) < u_j < 1 / 2`. -/
theorem not_isLyapunovStable_axial_source {σ η α β γ u : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hγ : 1 < γ) (hax : axialPoly σ η u = 0) (hu_tc : α / (γ - 1) < u) (hu_half : u < 1 / 2) :
    ¬ ODE.IsLyapunovStable (temporalField σ η α β γ) (u, 0) := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hu : 0 < u := (div_pos hα hγ1).trans hu_tc
  have hden : 0 < α + u := by linarith
  have hlam1 : 0 < σ * u * (1 - 2 * u) := mul_pos (mul_pos hσ hu) (by linarith)
  have hlam2 : 0 < γ * u / (α + u) - 1 := by
    rw [sub_pos, one_lt_div hden]; linarith [(div_lt_iff₀ hγ1).mp hu_tc]
  refine not_isLyapunovStable_of_contDiffAt_trace_pos_det_pos (temporalField_axial_eq_zero hax)
    ((contDiffAt_temporalField (by simpa using hden.ne')).of_le le_top)
    (hasFDerivAt_temporalField (by simpa using hden.ne')) ?_ ?_
  · rw [equilibriumJacobian_axial hax, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  · rw [equilibriumJacobian_axial hax, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
    exact mul_pos hlam1 hlam2

/-- Nonlinear local asymptotic stability of an interior coexistence equilibrium `(u_*, v_*)` under
the Hurwitz condition on `equilibriumJacobian`. -/
theorem isLocallyAsymptoticallyStable_coexistence_true {σ η α β γ uStar vStar : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar))
    (htr : (equilibriumJacobian σ η α β γ uStar vStar).trace < 0)
    (hdet : 0 < (equilibriumJacobian σ η α β γ uStar vStar).det) :
    ODE.IsLocallyAsymptoticallyStable (temporalField σ η α β γ) (uStar, vStar) := by
  obtain ⟨hu, hv, hF0⟩ := (isInteriorEquilibrium_iff σ η α β γ (uStar, vStar)).mp hE
  have hden : 0 < α + uStar + β * vStar := by nlinarith
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hF0
    (hasFDerivAt_temporalField hden.ne') htr hdet

/-- Nonlinear local asymptotic stability of an interior coexistence equilibrium `(u_*, v_*)`
whenever `coexistenceTrace < 0` and `0 < coexistenceDet` (`α, β, γ, σ, η > 0`). -/
theorem isLocallyAsymptoticallyStable_coexistence {σ η α β γ uStar vStar : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hσ : 0 < σ) (hη : 0 < η)
    (hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar))
    (htr : coexistenceTrace σ α β uStar vStar < 0)
    (hdet : 0 < coexistenceDet σ α β γ uStar vStar) :
    ODE.IsLocallyAsymptoticallyStable (temporalField σ η α β γ) (uStar, vStar) :=
  isLocallyAsymptoticallyStable_coexistence_true hα.le hβ.le hE
    ((equilibriumJacobian_coexistence_trace_lt hα hβ hγ hσ hη hE).trans htr)
    (hdet.trans (equilibriumJacobian_coexistence_det_gt hα hβ hγ hσ hη hE))

/-- Nonlinear saddle instability of an interior coexistence equilibrium `(u_*, v_*)` when
`(equilibriumJacobian σ η α β γ u_* v_*).det < 0`. -/
theorem not_isLyapunovStable_coexistence_of_det_neg {σ η α β γ uStar vStar : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar))
    (hdet : (equilibriumJacobian σ η α β γ uStar vStar).det < 0) :
    ¬ ODE.IsLyapunovStable (temporalField σ η α β γ) (uStar, vStar) := by
  obtain ⟨hu, hv, hF0⟩ := (isInteriorEquilibrium_iff σ η α β γ (uStar, vStar)).mp hE
  have hden : 0 < α + uStar + β * vStar := by nlinarith
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg hF0
    ((contDiffAt_temporalField hden.ne').of_le le_top)
    (hasFDerivAt_temporalField hden.ne') hdet

/-- Nonlinear source instability of an interior coexistence equilibrium `(u_*, v_*)` when
`0 < (equilibriumJacobian σ η α β γ u_* v_*).trace` and
`0 < (equilibriumJacobian σ η α β γ u_* v_*).det`. -/
theorem not_isLyapunovStable_coexistence_of_trace_pos {σ η α β γ uStar vStar : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar))
    (htr : 0 < (equilibriumJacobian σ η α β γ uStar vStar).trace)
    (hdet : 0 < (equilibriumJacobian σ η α β γ uStar vStar).det) :
    ¬ ODE.IsLyapunovStable (temporalField σ η α β γ) (uStar, vStar) := by
  obtain ⟨hu, hv, hF0⟩ := (isInteriorEquilibrium_iff σ η α β γ (uStar, vStar)).mp hE
  have hden : 0 < α + uStar + β * vStar := by nlinarith
  exact not_isLyapunovStable_of_contDiffAt_trace_pos_det_pos hF0
    ((contDiffAt_temporalField hden.ne').of_le le_top)
    (hasFDerivAt_temporalField hden.ne') htr hdet

/-! ### 6. Appendix C Functional-Response Reductions (`α = 0` and `β = 0`) -/

/-- **Ratio-dependent (`α = 0`) interior coexistence characterization** (`main.tex`, Appendix C,
line 1134): for `0 < β` and `0 < γ`, `(u_*, v_*)` is an interior coexistence equilibrium at
`α = 0` if and only if `1 < γ`, `0 < u_*`, `v_* = ((γ - 1) / β) * u_*`, and `u_*` solves the
quadratic saddle-node equation `σ * u_* ^ 2 - σ * u_* + (η + (γ - 1) / (β * γ)) = 0`. -/
theorem isInteriorEquilibrium_zero_alpha_iff {σ η β γ uStar vStar : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) :
    IsInteriorEquilibrium σ η 0 β γ (uStar, vStar) ↔
      1 < γ ∧ 0 < uStar ∧ vStar = (γ - 1) / β * uStar ∧
        σ * uStar ^ 2 - σ * uStar + (η + (γ - 1) / (β * γ)) = 0 := by
  rw [isInteriorEquilibrium_iff, temporalField_apply, Prod.mk.injEq,
    reactionF₁_eq_mul_preyNullcline, reactionF₂_eq_mul_predatorNullcline]
  constructor
  · rintro ⟨hu, hv, hF1, hF2⟩
    have hf1 : preyNullcline σ η 0 β uStar vStar = 0 := (mul_eq_zero.mp hF1).resolve_left hu.ne'
    have hf2 : predatorNullcline 0 β γ uStar vStar = 0 := (mul_eq_zero.mp hF2).resolve_left hv.ne'
    have hden : 0 < uStar + β * vStar := by nlinarith
    rw [predatorNullcline_apply, zero_add] at hf2
    field_simp [hden.ne'] at hf2
    have hbv : β * vStar = (γ - 1) * uStar := by linarith
    have hγ1 : 1 < γ := by
      have hpos : 0 < (γ - 1) * uStar := by linarith [mul_pos hβ hv]
      nlinarith
    have hv_eq : vStar = (γ - 1) / β * uStar := by field_simp [hβ.ne']; linarith
    have hden_eq : uStar + β * vStar = γ * uStar := by linarith
    rw [preyNullcline_apply, zero_add, hden_eq] at hf1
    have hdiv : vStar / (γ * uStar) = (γ - 1) / (β * γ) := by
      rw [hv_eq]; field_simp [hβ.ne', hγ.ne', hu.ne']
    rw [hdiv] at hf1
    exact ⟨hγ1, hu, hv_eq, by linarith⟩
  · rintro ⟨hγ1, hu, rfl, hquad⟩
    have hv : 0 < (γ - 1) / β * uStar := mul_pos (div_pos (sub_pos.mpr hγ1) hβ) hu
    have hden_eq : 0 + uStar + β * ((γ - 1) / β * uStar) = γ * uStar := by
      field_simp [hβ.ne']; ring
    have hgu : γ * uStar ≠ 0 := mul_ne_zero hγ.ne' hu.ne'
    refine ⟨hu, hv, ?_, ?_⟩
    · rw [preyNullcline_apply, hden_eq]
      have hdiv : (γ - 1) / β * uStar / (γ * uStar) = (γ - 1) / (β * γ) := by
        field_simp [hβ.ne', hγ.ne', hu.ne']
      rw [hdiv]; exact mul_eq_zero_of_right _ (by linarith)
    · rw [predatorNullcline_apply, hden_eq, div_self hgu, sub_self, mul_zero]

private lemma interior_zero_beta_coords {σ η α γ u v : ℝ} (hα : 0 < α) (hγ : 1 < γ)
    (hE : IsInteriorEquilibrium σ η α 0 γ (u, v)) :
    u = α / (γ - 1) ∧ v = γ * u * (σ * u * (1 - u) - η) := by
  obtain ⟨hu, hv, hF⟩ := (isInteriorEquilibrium_iff σ η α 0 γ (u, v)).mp hE
  have hF1 : reactionF₁ σ η α 0 u v = 0 := by simpa using congrArg Prod.fst hF
  have hF2 : reactionF₂ α 0 γ u v = 0 := by simpa using congrArg Prod.snd hF
  rw [reactionF₁_eq_mul_preyNullcline, mul_eq_zero] at hF1
  rw [reactionF₂_eq_mul_predatorNullcline, mul_eq_zero] at hF2
  have hf1 := hF1.resolve_left hu.ne'
  have hf2 := hF2.resolve_left hv.ne'
  have hden : α + u ≠ 0 := (add_pos hα hu).ne'
  rw [predatorNullcline_apply, zero_mul, add_zero] at hf2
  field_simp [hden] at hf2
  have hγ_sub : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hu_eq : u = α / (γ - 1) := by field_simp [hγ_sub]; linarith
  have hgu_eq : α + u = γ * u := by linarith
  have hgu : γ * u ≠ 0 := (mul_pos (zero_lt_one.trans hγ) hu).ne'
  rw [preyNullcline_apply, zero_mul, add_zero, hgu_eq] at hf1
  field_simp [hgu] at hf1
  exact ⟨hu_eq, by linarith⟩

/-- At `β = 0` (Holling type-II, `main.tex` Appendix C, line 1136), there is at most one interior
coexistence equilibrium. -/
theorem isInteriorEquilibrium_zero_beta_subsingleton {σ η α γ : ℝ} (hα : 0 < α) (hγ : 1 < γ)
    {E₁ E₂ : ℝ × ℝ} (h1 : IsInteriorEquilibrium σ η α 0 γ E₁)
    (h2 : IsInteriorEquilibrium σ η α 0 γ E₂) : E₁ = E₂ := by
  obtain ⟨hu1, hv1⟩ := interior_zero_beta_coords hα hγ h1
  obtain ⟨hu2, hv2⟩ := interior_zero_beta_coords hα hγ h2
  ext
  · exact hu1.trans hu2.symm
  · rw [hv1, hv2, hu1, hu2]

/-- **Holling type-II (`β = 0`) interior coexistence characterization** (`main.tex`, Appendix C,
line 1136): for `0 < α`, `1 < γ`, `0 < σ`, and `0 < η`, `(u_*, v_*)` is an interior coexistence
equilibrium at `β = 0` if and only if `α + 1 < γ`, `transcriticalThreshold α γ η < σ`,
`u_* = α / (γ - 1)`, and `v_* = γ * u_* * (σ * u_* * (1 - u_*) - η)`. -/
theorem isInteriorEquilibrium_zero_beta_iff {σ η α γ uStar vStar : ℝ}
    (hα : 0 < α) (hγ : 1 < γ) (hσ : 0 < σ) (hη : 0 < η) :
    IsInteriorEquilibrium σ η α 0 γ (uStar, vStar) ↔
      α + 1 < γ ∧ transcriticalThreshold α γ η < σ ∧
        uStar = α / (γ - 1) ∧ vStar = γ * uStar * (σ * uStar * (1 - uStar) - η) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ_sub : 0 < γ - 1 := sub_pos.mpr hγ
  constructor
  · intro hE
    obtain ⟨hu_eq, hv_eq⟩ := interior_zero_beta_coords hα hγ hE
    obtain ⟨hu, hv, _⟩ := (isInteriorEquilibrium_iff σ η α 0 γ (uStar, vStar)).mp hE
    have hax_pos : 0 < σ * uStar * (1 - uStar) - η := by
      nlinarith [hv_eq, hv, mul_pos hγ0 hu]
    have h1_pos : 0 < 1 - uStar := by nlinarith [mul_pos hσ hu]
    have hga : α + 1 < γ := by
      rw [hu_eq, sub_pos, div_lt_one hγ_sub] at h1_pos; linarith
    have hprod : uStar * (1 - uStar) = α * (γ - α - 1) / (γ - 1) ^ 2 := by
      rw [hu_eq]; field_simp [hγ_sub.ne']; ring
    have hprod_pos : 0 < α * (γ - α - 1) := mul_pos hα (by linarith)
    have htc : transcriticalThreshold α γ η < σ := by
      rw [transcriticalThreshold_apply, div_lt_iff₀ hprod_pos]
      have hax2 : 0 < σ * (uStar * (1 - uStar)) - η := by linarith
      rw [hprod] at hax2
      field_simp [hγ_sub.ne'] at hax2
      linarith
    exact ⟨hga, htc, hu_eq, hv_eq⟩
  · rintro ⟨hga, htc, rfl, rfl⟩
    set u := α / (γ - 1)
    have hu : 0 < u := div_pos hα hγ_sub
    have hprod : u * (1 - u) = α * (γ - α - 1) / (γ - 1) ^ 2 := by
      dsimp [u]; field_simp [hγ_sub.ne']; ring
    have hprod_pos : 0 < α * (γ - α - 1) := mul_pos hα (by linarith)
    rw [transcriticalThreshold_apply, div_lt_iff₀ hprod_pos] at htc
    have hax_pos : 0 < σ * u * (1 - u) - η := by
      have h1 : 0 < σ * (u * (1 - u)) - η := by
        rw [hprod]; field_simp [hγ_sub.ne']; linarith
      linarith
    have hv : 0 < γ * u * (σ * u * (1 - u) - η) := by positivity
    rw [isInteriorEquilibrium_iff]
    refine ⟨hu, hv, ?_⟩
    have hden_ne : α + u ≠ 0 := (add_pos hα hu).ne'
    ext <;>
      (simp only [temporalField_apply, reactionF₁_apply, reactionF₂_apply, zero_mul, add_zero]
       dsimp [u]; field_simp [hγ_sub.ne', hden_ne]; ring)

/-- Exact Jacobian entry `(1, 1)`, trace, and determinant at any Holling type-II (`β = 0`) interior
coexistence equilibrium (`0 < α`, `1 < γ`). -/
theorem equilibriumJacobian_zero_beta_trace_det {σ η α γ uStar vStar : ℝ}
    (hα : 0 < α) (hγ : 1 < γ) (hE : IsInteriorEquilibrium σ η α 0 γ (uStar, vStar)) :
    equilibriumJacobian σ η α 0 γ uStar vStar 1 1 = 0 ∧
      (equilibriumJacobian σ η α 0 γ uStar vStar).trace =
        (σ * uStar * (γ + 1 - (2 * γ + 1) * uStar) - η) / γ ∧
      (equilibriumJacobian σ η α 0 γ uStar vStar).det =
        α * vStar / (γ ^ 2 * uStar ^ 2) := by
  obtain ⟨hu_eq, hv_eq⟩ := interior_zero_beta_coords hα hγ hE
  obtain ⟨hu, _, _⟩ := (isInteriorEquilibrium_iff σ η α 0 γ (uStar, vStar)).mp hE
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ_sub : 0 < γ - 1 := sub_pos.mpr hγ
  have hgu_eq : α + uStar = γ * uStar := by
    rw [hu_eq]; field_simp [hγ_sub.ne']; ring
  have h11 : equilibriumJacobian σ η α 0 γ uStar vStar 1 1 = 0 := by
    rw [equilibriumJacobian_def]
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, mul_zero,
      add_zero, zero_div, sub_zero, hgu_eq]
    field_simp [hγ0.ne', hu.ne']; ring
  refine ⟨h11, ?_, ?_⟩
  · rw [Matrix.trace_fin_two, h11, add_zero, equilibriumJacobian_def]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, zero_mul, add_zero, hgu_eq, hv_eq]
    field_simp [hγ0.ne', hu.ne']; ring
  · rw [Matrix.det_fin_two, h11, mul_zero, zero_sub, equilibriumJacobian_def]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero,
      hgu_eq]
    field_simp [hγ0.ne', hu.ne']

/-- **Counterexample to Appendix C's `σ`-independent Holling type-II stability claim** (`main.tex`,
line 1136; `README.md#formalization-notes` §10): at the Appendix C parameters `α = 7 / 100`,
`β = 0`, `γ = 111 / 100`,
`η = 1 / 10`, the unique interior equilibrium `(7 / 11, v_*(σ))` is locally asymptotically stable
at `σ = 2` yet Lyapunov unstable at `σ = 3`. -/
theorem hollingTypeII_stability_sigma_dependent_counterexample :
    let α : ℝ := 7 / 100; let γ : ℝ := 111 / 100; let η : ℝ := 1 / 10
    let uStar : ℝ := 7 / 11
    let v₁ : ℝ := γ * uStar * (2 * uStar * (1 - uStar) - η)
    let v₂ : ℝ := γ * uStar * (3 * uStar * (1 - uStar) - η)
    (∀ E : ℝ × ℝ, IsInteriorEquilibrium 2 η α 0 γ E ↔ E = (uStar, v₁)) ∧
      ODE.IsLocallyAsymptoticallyStable (temporalField 2 η α 0 γ) (uStar, v₁) ∧
      (∀ E : ℝ × ℝ, IsInteriorEquilibrium 3 η α 0 γ E ↔ E = (uStar, v₂)) ∧
      ¬ ODE.IsLyapunovStable (temporalField 3 η α 0 γ) (uStar, v₂) := by
  intro α γ η uStar v₁ v₂
  have hα : 0 < α := by dsimp [α]; norm_num
  have hγ : 1 < γ := by dsimp [γ]; norm_num
  have hη : 0 < η := by dsimp [η]; norm_num
  have hE1 : IsInteriorEquilibrium 2 η α 0 γ (uStar, v₁) := by
    rw [isInteriorEquilibrium_zero_beta_iff hα hγ two_pos hη, transcriticalThreshold_apply]
    dsimp [α, γ, η, uStar, v₁]; refine ⟨by norm_num, by norm_num, by norm_num, rfl⟩
  have hE2 : IsInteriorEquilibrium 3 η α 0 γ (uStar, v₂) := by
    rw [isInteriorEquilibrium_zero_beta_iff hα hγ (by norm_num) hη, transcriticalThreshold_apply]
    dsimp [α, γ, η, uStar, v₂]; refine ⟨by norm_num, by norm_num, by norm_num, rfl⟩
  obtain ⟨_, htr1, hdet1⟩ := equilibriumJacobian_zero_beta_trace_det hα hγ hE1
  obtain ⟨_, htr2, hdet2⟩ := equilibriumJacobian_zero_beta_trace_det hα hγ hE2
  refine ⟨fun E ↦ ⟨fun h ↦ isInteriorEquilibrium_zero_beta_subsingleton hα hγ h hE1,
      fun h ↦ h ▸ hE1⟩,
    isLocallyAsymptoticallyStable_coexistence_true hα.le le_rfl hE1
      (by rw [htr1]; dsimp [γ, η, uStar]; norm_num)
      (by rw [hdet1]; dsimp [α, γ, η, uStar, v₁]; norm_num),
    fun E ↦ ⟨fun h ↦ isInteriorEquilibrium_zero_beta_subsingleton hα hγ h hE2,
      fun h ↦ h ▸ hE2⟩,
    not_isLyapunovStable_coexistence_of_trace_pos hα.le le_rfl hE2
      (by rw [htr2]; dsimp [γ, η, uStar]; norm_num)
      (by rw [hdet2]; dsimp [α, γ, η, uStar, v₂]; norm_num)⟩

/-- **Repaired Appendix C Holling type-II (`β = 0`) unconditional stability theorem**: whenever
`(γ + 1) / (2 * γ + 1) ≤ α / (γ - 1)` (`0 < α`, `1 < γ`, `0 < σ`, `0 < η`), any interior
coexistence equilibrium `(u_*, v_*)` at `β = 0` is Hurwitz stable and locally asymptotically stable
for every `σ` (`σ > transcriticalThreshold α γ η`). -/
theorem isHurwitzStable_zero_beta_forall_sigma {σ η α γ uStar vStar : ℝ}
    (hα : 0 < α) (hγ : 1 < γ) (hσ : 0 < σ) (hη : 0 < η)
    (hu_ge : (γ + 1) / (2 * γ + 1) ≤ α / (γ - 1))
    (hE : IsInteriorEquilibrium σ η α 0 γ (uStar, vStar)) :
    (equilibriumJacobian σ η α 0 γ uStar vStar).IsHurwitzStable ∧
      ODE.IsLocallyAsymptoticallyStable (temporalField σ η α 0 γ) (uStar, vStar) := by
  obtain ⟨hu_eq, _⟩ := interior_zero_beta_coords hα hγ hE
  obtain ⟨hu, hv, _⟩ := (isInteriorEquilibrium_iff σ η α 0 γ (uStar, vStar)).mp hE
  obtain ⟨_, htr_eq, hdet_eq⟩ := equilibriumJacobian_zero_beta_trace_det hα hγ hE
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have h2γ1 : 0 < 2 * γ + 1 := by linarith
  have hcoeff_nonpos : γ + 1 - (2 * γ + 1) * uStar ≤ 0 := by
    rw [hu_eq]
    have h1 : γ + 1 ≤ (2 * γ + 1) * (α / (γ - 1)) := by
      rwa [div_le_iff₀' h2γ1] at hu_ge
    linarith
  have htr_neg : (equilibriumJacobian σ η α 0 γ uStar vStar).trace < 0 := by
    rw [htr_eq]
    exact div_neg_of_neg_of_pos (by nlinarith [mul_pos hσ hu]) hγ0
  have hdet_pos : 0 < (equilibriumJacobian σ η α 0 γ uStar vStar).det := by
    rw [hdet_eq]; positivity
  exact ⟨(Matrix.isHurwitzStable_fin_two_iff _).mpr ⟨htr_neg, hdet_pos⟩,
    isLocallyAsymptoticallyStable_coexistence_true hα.le le_rfl hE htr_neg hdet_pos⟩

end Papers.arxiv_2302_02582
