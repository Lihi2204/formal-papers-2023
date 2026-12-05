module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afaf Ahmima, Abdelfeteh Fareh, "On the time
   behavior of a porous thermoelastic system with only thermal dissipation given by
   Gurtin–Pipkin law", arXiv:2307.04697, https://arxiv.org/abs/2307.04697, DOI:
   https://doi.org/10.1007/s40687-025-00549-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04697.MultiplierF3

/-!
# Multiplier Differential Inequalities and Lyapunov Energy Equivalence

Differential inequalities (`Lemma \ref{25}`, `Lemma \ref{30}`, `Lemma \ref{32a}`/`\ref{35}`,
`Lemma \ref{40}`) along classical solutions and upper/lower energy equivalence bounds for the
Lyapunov functional $\mathscr{L} = N E + \mathscr{K}$ for Ahmima and Fareh (`arXiv:2307.04697`,
Section 4), formalized under standard Lean axioms.

## Main declarations

* Multiplier differential inequalities: `exists_functionalF1_deriv_le` (`Lemma \ref{25}`),
  `exists_functionalF2_deriv_le` (`Lemma \ref{30}`), `exists_functionalF3_deriv_le`
  (`Lemma \ref{32a}` / `\ref{35}`), `exists_functionalF4_deriv_le` (`Lemma \ref{40}`).
* Lyapunov equivalence bounds: `abs_lyapunovPerturbation_le_energy`,
  `lyapunovFunctional_lower_bound`, `lyapunovFunctional_upper_bound`.

## Source correspondence

`Stability_of_a_porous_thermoelastic_system_with_G-P_law.tex`:
* Section 4, Lemma `\ref{25}` (`\eqref{25}`): `exists_functionalF1_deriv_le`.
* Section 4, Lemma `\ref{30}` (`\eqref{30}`): `exists_functionalF2_deriv_le`.
* Section 4, Lemma `\ref{32a}` / `\ref{35}` (`\eqref{35}`): `exists_functionalF3_deriv_le`.
* Section 4, Lemma `\ref{40}` (`\eqref{40}`): `exists_functionalF4_deriv_le`.
* Section 4 (Lyapunov equivalence): `abs_lyapunovPerturbation_le_energy`,
  `lyapunovFunctional_lower_bound`, `lyapunovFunctional_upper_bound`.

## Formalization Notes

* In Section 4 (`\eqref{30}`), the statement prints equality `=` instead of inequality `\le` and
  prints `\sqrt{a}` instead of `\sqrt{\mu}` (and similarly `a` for `\mu` in `\eqref{28}`,
  `\eqref{29a}`, `\eqref{35}`, and Lemma `\ref{40}`); `exists_functionalF2_deriv_le` proves the
  inequality `\le` with `\sqrt{\mu}`.
* In Section 4, the Lyapunov upper bound display prints `(N - C) E(t)` on both sides instead of
  `(N + C) E(t)` on the right; `lyapunovFunctional_upper_bound` proves the sharp bound `(N + C) E`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04697

open Filter MeasureTheory Set TopologicalSpace IntervalSobolev WeightedHistory TauCeti
open TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal Real Topology

/-! ### Section 1: Multiplier Differential Inequalities (`Lemmas \ref{25}`, `\ref{30}`, `\ref{35}`,
`\ref{40}`) -/

section MultiplierEstimates

variable (P : PorousMedium) (K : MemoryKernel)

private lemma norm_psi_coe_sq {P : PorousMedium} {K : MemoryKernel} (U : EnergySpace P K) :
    ‖(U.psi : L2ZeroPi)‖ ^ 2 = ‖U.psi‖ ^ 2 := rfl

private lemma young_inner_bound_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x y : E) {B : ℝ} (C : ℝ) (hy : ‖y‖ ^ 2 ≤ B)
    (hC : (a ^ 2 / (4 * ε)) * B ≤ C) :
    a * ⟪x, y⟫_ℝ ≤ ε * ‖x‖ ^ 2 + C := by
  have hcs : |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
  have hprod : a * ⟪x, y⟫_ℝ ≤ |a| * (‖x‖ * ‖y‖) :=
    (le_abs_self _).trans ((abs_mul a _).trans_le (mul_le_mul_of_nonneg_left hcs (abs_nonneg a)))
  have hmul : 4 * ε * (a * ⟪x, y⟫_ℝ) ≤ 4 * ε * (ε * ‖x‖ ^ 2 + (a ^ 2 / (4 * ε)) * ‖y‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 4 * ε)
    have h2 : 4 * ε * (ε * ‖x‖ ^ 2 + (a ^ 2 / (4 * ε)) * ‖y‖ ^ 2) =
        4 * ε ^ 2 * ‖x‖ ^ 2 + a ^ 2 * ‖y‖ ^ 2 := by field_simp [hε.ne']
    rw [h2]; nlinarith [sq_nonneg (2 * ε * ‖x‖ - |a| * ‖y‖), sq_abs a]
  have hyoung := le_of_mul_le_mul_left hmul (by positivity : 0 < 4 * ε)
  have hnn : 0 ≤ a ^ 2 / (4 * ε) := div_nonneg (sq_nonneg a) (by positivity)
  linarith [mul_le_mul_of_nonneg_left hy hnn]

private lemma young_inner_bound_right_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x y : E) {B : ℝ} (C : ℝ) (hx : ‖x‖ ^ 2 ≤ B)
    (hC : (a ^ 2 / (4 * ε)) * B ≤ C) :
    a * ⟪x, y⟫_ℝ ≤ C + ε * ‖y‖ ^ 2 := by
  rw [real_inner_comm]
  linarith [young_inner_bound_le a hε y x C hx hC]

private lemma neg_integral_κ'_eq (η : (historyShiftOp K).domain) :
    ∫ s in Ioi 0, (-K.κ' s) * ‖DirichletH1.gradientL ((η : HistorySpace K) s)‖ ^ 2 =
      -∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((η : HistorySpace K) s)‖ ^ 2 := by
  have heq : (fun s ↦ (-K.κ' s) * ‖DirichletH1.gradientL ((η : HistorySpace K) s)‖ ^ 2) =
      fun s ↦ -(K.κ' s * ‖DirichletH1.gradientL ((η : HistorySpace K) s)‖ ^ 2) :=
    funext fun s ↦ neg_mul (K.κ' s) _
  rw [heq, integral_neg]

private lemma dissipation_nonneg (η : (historyShiftOp K).domain) :
    0 ≤ -∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((η : HistorySpace K) s)‖ ^ 2 :=
  (mul_nonneg K.hδ.le (sq_nonneg _)).trans (historyShiftOp_coercive K η)

private lemma norm_historyIntegral_grad_sq_le_dissipation (η : (historyShiftOp K).domain) :
    ‖DirichletH1.gradientL (historyIntegralL K (η : HistorySpace K))‖ ^ 2 ≤
      (K.gZero / K.δ) *
        (-∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((η : HistorySpace K) s)‖ ^ 2) := by
  rw [← DirichletH1.norm_sq_eq]
  have h1 := norm_historyIntegralL_sq_le K (η : HistorySpace K)
  have h2 : ‖(η : HistorySpace K)‖ ^ 2 ≤
      (1 / K.δ) *
        (-∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((η : HistorySpace K) s)‖ ^ 2) :=
    ((le_div_iff₀' K.hδ).2 (historyShiftOp_coercive K η)).trans_eq (by ring)
  calc ‖historyIntegralL K (η : HistorySpace K)‖ ^ 2
      ≤ K.gZero * ‖(η : HistorySpace K)‖ ^ 2 := h1
    _ ≤ K.gZero * ((1 / K.δ) *
          (-∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((η : HistorySpace K) s)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 K.gZero_pos.le
    _ = (K.gZero / K.δ) *
          (-∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((η : HistorySpace K) s)‖ ^ 2) := by ring

/-- **Lemma `\ref{25}` (`\eqref{25}`):** differential inequality for `functionalF1` along classical
solutions. -/
theorem exists_functionalF1_deriv_le :
    ∃ M > 0, ∀ ε₁ > 0, ∀ U₀ ∈ (systemOperator P K).domain, ∀ t ≥ 0,
      let U := fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀
      ∃ dF₁, HasDerivWithinAt (fun τ ↦ functionalF1 P K (U τ)) dF₁ (Ici 0) t ∧
        dF₁ ≤ -P.c * ‖(U t).theta‖ ^ 2 - ‖(U t).eta‖ ^ 2 + ε₁ * ‖(U t).psi‖ ^ 2 -
          M * (1 + 1 / ε₁) *
            ∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((U t).eta s)‖ ^ 2 := by
  let c₁ := P.c * Real.pi ^ 2 * K.κ 0 / K.gZero ^ 2 + 3 / K.δ
  let c₂ := P.β ^ 2 / (K.gZero * K.δ)
  refine ⟨max c₁ c₂ + 1, ?_, fun ε₁ hε₁ U₀ hU₀ t ht ↦ ?_⟩
  · linarith [le_max_right c₁ c₂,
      show 0 ≤ c₂ from div_nonneg (sq_nonneg _) (mul_pos K.gZero_pos K.hδ).le]
  · intro U
    let ηd := domEta P K (solutionDomainElem P K hU₀ t)
    have hη_coe : (ηd : HistorySpace K) = (U t).eta := by rw [domEta_coe, coe_solutionDomainElem]
    let D := -∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((U t).eta s)‖ ^ 2
    have hD_nn : 0 ≤ D := by
      have h := dissipation_nonneg K ηd; rwa [hη_coe] at h
    refine ⟨_, hasDerivWithinAt_functionalF1 P K hU₀ ht, ?_⟩
    have hw : ‖DirichletH1.gradientL (historyIntegralL K (U t).eta)‖ ^ 2 ≤
        (K.gZero / K.δ) * D := by
      have h := norm_historyIntegral_grad_sq_le_dissipation K ηd; rwa [hη_coe] at h
    have hb1 : -(2 * P.β / K.gZero) *
        ⟪((U t).psi : L2ZeroPi), DirichletH1.gradientL (historyIntegralL K (U t).eta)⟫_ℝ ≤
        ε₁ * ‖(U t).psi‖ ^ 2 + (c₂ / ε₁) * D := by
      have hy := young_inner_bound_le (-(2 * P.β / K.gZero)) hε₁ ((U t).psi : L2ZeroPi)
        (DirichletH1.gradientL (historyIntegralL K (U t).eta)) ((c₂ / ε₁) * D) hw
        (le_of_eq (by dsimp [c₂]; field_simp [K.gZero_pos.ne', K.hδ.ne', hε₁.ne']; ring))
      rwa [norm_psi_coe_sq (U t)] at hy
    have hb2 : (2 / K.gZero) * ‖DirichletH1.gradientL (historyIntegralL K (U t).eta)‖ ^ 2 ≤
        -‖(U t).eta‖ ^ 2 + (3 / K.δ) * D := by
      have hw0 : ‖DirichletH1.gradientL (historyIntegralL K (U t).eta)‖ ^ 2 ≤
          K.gZero * ‖(U t).eta‖ ^ 2 := by
        rw [← DirichletH1.norm_sq_eq]; exact norm_historyIntegralL_sq_le K (U t).eta
      have hw' : (2 / K.gZero) * ‖DirichletH1.gradientL (historyIntegralL K (U t).eta)‖ ^ 2 ≤
          2 * ‖(U t).eta‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left hw0 (div_pos two_pos K.gZero_pos).le).trans_eq
          (by field_simp [K.gZero_pos.ne'])
      have hcoerc := historyShiftOp_coercive K ηd; rw [hη_coe] at hcoerc
      have h3 : 3 * ‖(U t).eta‖ ^ 2 ≤ (3 / K.δ) * D := by
        have hm := (le_div_iff₀' K.hδ).2 hcoerc
        linarith [mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 3),
          show 3 * (D / K.δ) = (3 / K.δ) * D by ring]
      linarith
    have hb4 : -(2 * P.c / K.gZero) *
        ⟪(U t).theta, ∫ s in Ioi 0, K.κ' s • DirichletH1.valueL ((U t).eta s)⟫_ℝ ≤
        P.c * ‖(U t).theta‖ ^ 2 + (P.c * Real.pi ^ 2 * K.κ 0 / K.gZero ^ 2) * D := by
      have hv := norm_value_integral_κ'_sq_le K ηd
      rw [neg_integral_κ'_eq K ηd, hη_coe] at hv
      exact young_inner_bound_le (-(2 * P.c / K.gZero)) P.hc (U t).theta _
        ((P.c * Real.pi ^ 2 * K.κ 0 / K.gZero ^ 2) * D) hv
        (le_of_eq (by field_simp [P.hc.ne', K.gZero_pos.ne']; ring))
    have hM1 : c₁ ≤ max c₁ c₂ + 1 := by linarith [le_max_left c₁ c₂]
    have hM2 : c₂ ≤ max c₁ c₂ + 1 := by linarith [le_max_right c₁ c₂]
    have hsumD : c₁ * D + (c₂ / ε₁) * D ≤ (max c₁ c₂ + 1) * (1 + 1 / ε₁) * D := by
      have hdiv : c₂ / ε₁ ≤ (max c₁ c₂ + 1) * (1 / ε₁) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right hM2 (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hdiv hD_nn]
    have hId : -(max c₁ c₂ + 1) * (1 + 1 / ε₁) *
        (∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((U t).eta s)‖ ^ 2) =
        (max c₁ c₂ + 1) * (1 + 1 / ε₁) * D := by dsimp [D]; ring
    dsimp [c₁] at hsumD; linarith

/-- **Lemma `\ref{30}` (`\eqref{30}`, inequality and $\sqrt{\mu}$-repaired):** differential
inequality for `functionalF2` along classical solutions. -/
theorem exists_functionalF2_deriv_le :
    ∃ M > 0, ∀ ε₂ > 0, ∀ U₀ ∈ (systemOperator P K).domain, ∀ t ≥ 0,
      let U := fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀
      ∃ dF₂, HasDerivWithinAt (fun τ ↦ functionalF2 P K (U τ)) dF₂ (Ici 0) t ∧
        dF₂ ≤ -(P.J / 2) * ‖(U t).psi‖ ^ 2 -
          M * (∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((U t).eta s)‖ ^ 2) +
          M * (1 + 1 / ε₂) * ‖(U t).theta‖ ^ 2 +
          ε₂ * ‖Real.sqrt P.μ • DirichletH1.gradientL (U t).u +
            (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL (U t).phi‖ ^ 2 +
          ε₂ * ‖H1ZeroMean.valueL (U t).phi‖ ^ 2 +
          ε₂ * ‖H1ZeroMean.gradientL (U t).phi‖ ^ 2 := by
  let cD := P.J * K.gZero / (2 * P.β ^ 2 * K.δ)
  let cθ := (P.c * P.α / P.β) ^ 2 / 4 +
    (P.c * (P.ξ - P.b ^ 2 / P.μ) / P.β) ^ 2 * Real.pi ^ 2 / 4 +
    (P.c * P.b / (P.β * Real.sqrt P.μ)) ^ 2 * Real.pi ^ 2 / 4
  let M := max (max cD P.c) cθ + 1
  refine ⟨M, by dsimp [M]; linarith [P.hc, le_max_right cD P.c, le_max_left (max cD P.c) cθ],
    fun ε₂ hε₂ U₀ hU₀ t ht ↦ ?_⟩
  intro U
  let ηd := domEta P K (solutionDomainElem P K hU₀ t)
  have hη_coe : (ηd : HistorySpace K) = (U t).eta := by rw [domEta_coe, coe_solutionDomainElem]
  let D := -∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((U t).eta s)‖ ^ 2
  have hD_nn : 0 ≤ D := by have h := dissipation_nonneg K ηd; rwa [hη_coe] at h
  refine ⟨_, hasDerivWithinAt_functionalF2 P K hU₀ ht, ?_⟩
  let pv : L2ZeroPi := H1ZeroMean.valueL (U t).phi
  let pg : L2ZeroPi := H1ZeroMean.gradientL (U t).phi
  let ux : L2ZeroPi := DirichletH1.gradientL (U t).u
  let Pφ := zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL (U t).phi)
  have hw : ‖DirichletH1.gradientL (historyIntegralL K (U t).eta)‖ ^ 2 ≤ (K.gZero / K.δ) * D := by
    have h := norm_historyIntegral_grad_sq_le_dissipation K ηd; rwa [hη_coe] at h
  have hb1 : (P.J / P.β) *
      ⟪DirichletH1.gradientL (historyIntegralL K (U t).eta), ((U t).psi : L2ZeroPi)⟫_ℝ ≤
      cD * D + (P.J / 2) * ‖(U t).psi‖ ^ 2 := by
    have hy := young_inner_bound_right_le (P.J / P.β) (half_pos P.hJ)
      (DirichletH1.gradientL (historyIntegralL K (U t).eta)) ((U t).psi : L2ZeroPi) (cD * D) hw
      (le_of_eq (by dsimp [cD]; field_simp [P.hJ.ne', P.hβ, K.hδ.ne']; ring))
    rwa [norm_psi_coe_sq (U t)] at hy
  have hb2 : -(P.c * P.α / P.β) * ⟪(U t).theta, pg⟫_ℝ ≤
      (((P.c * P.α / P.β) ^ 2 / 4) / ε₂) * ‖(U t).theta‖ ^ 2 + ε₂ * ‖pg‖ ^ 2 :=
    young_inner_bound_right_le (-(P.c * P.α / P.β)) hε₂ (U t).theta pg
      ((((P.c * P.α / P.β) ^ 2 / 4) / ε₂) * ‖(U t).theta‖ ^ 2) le_rfl (le_of_eq (by ring))
  have hεpi : 0 < ε₂ / Real.pi ^ 2 := div_pos hε₂ (sq_pos_of_pos Real.pi_pos)
  have hb3 : (P.c * (P.ξ - P.b ^ 2 / P.μ) / P.β) * ⟪(U t).theta, DirichletH1.valueL Pφ⟫_ℝ ≤
      (((P.c * (P.ξ - P.b ^ 2 / P.μ) / P.β) ^ 2 * Real.pi ^ 2 / 4) / ε₂) * ‖(U t).theta‖ ^ 2 +
        ε₂ * ‖pv‖ ^ 2 := by
    have hp0 := norm_valueL_zeroMeanPrimitiveL_le (H1ZeroMean.valueZeroMeanL (U t).phi)
    rw [H1ZeroMean.coe_valueZeroMeanL] at hp0
    have hp : ‖DirichletH1.valueL Pφ‖ ^ 2 ≤ Real.pi ^ 2 * ‖pv‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hp0 2; rwa [mul_pow] at hsq
    have hy := young_inner_bound_right_le (P.c * (P.ξ - P.b ^ 2 / P.μ) / P.β) hεpi (U t).theta
      (DirichletH1.valueL Pφ)
      ((((P.c * (P.ξ - P.b ^ 2 / P.μ) / P.β) ^ 2 * Real.pi ^ 2 / 4) / ε₂) * ‖(U t).theta‖ ^ 2)
      le_rfl (le_of_eq (by field_simp [hε₂.ne', Real.pi_pos.ne']))
    have hmul : (ε₂ / Real.pi ^ 2) * ‖DirichletH1.valueL Pφ‖ ^ 2 ≤ ε₂ * ‖pv‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hp hεpi.le).trans_eq (by field_simp [Real.pi_pos.ne'])
    linarith
  have hb4 : (P.c * P.b / (P.β * Real.sqrt P.μ)) *
      ⟪(U t).theta, Real.sqrt P.μ • DirichletH1.valueL (U t).u +
        (P.b / Real.sqrt P.μ) • DirichletH1.valueL Pφ⟫_ℝ ≤
      (((P.c * P.b / (P.β * Real.sqrt P.μ)) ^ 2 * Real.pi ^ 2 / 4) / ε₂) * ‖(U t).theta‖ ^ 2 +
        ε₂ * ‖Real.sqrt P.μ • ux + (P.b / Real.sqrt P.μ) • pv‖ ^ 2 := by
    let W : DirichletH1 := Real.sqrt P.μ • (U t).u + (P.b / Real.sqrt P.μ) • Pφ
    have hW_val : DirichletH1.valueL W = Real.sqrt P.μ • DirichletH1.valueL (U t).u +
        (P.b / Real.sqrt P.μ) • DirichletH1.valueL Pφ := by
      dsimp [W]; rw [map_add, map_smul, map_smul]
    have hW_grad : DirichletH1.gradientL W = Real.sqrt P.μ • ux + (P.b / Real.sqrt P.μ) • pv := by
      dsimp [W, Pφ]; rw [map_add, map_smul, map_smul, gradientL_zeroMeanPrimitiveL_phi]
    have hW_poinc : ‖DirichletH1.valueL W‖ ^ 2 ≤
        Real.pi ^ 2 * ‖Real.sqrt P.μ • ux + (P.b / Real.sqrt P.μ) • pv‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (DirichletH1.norm_value_le W) 2
      rwa [mul_pow, DirichletH1.norm_sq_eq, hW_grad] at hsq
    rw [← hW_val]
    have hy := young_inner_bound_right_le (P.c * P.b / (P.β * Real.sqrt P.μ)) hεpi (U t).theta
      (DirichletH1.valueL W)
      ((((P.c * P.b / (P.β * Real.sqrt P.μ)) ^ 2 * Real.pi ^ 2 / 4) / ε₂) * ‖(U t).theta‖ ^ 2)
      le_rfl (le_of_eq (by field_simp [hε₂.ne', Real.pi_pos.ne']))
    have hmul : (ε₂ / Real.pi ^ 2) * ‖DirichletH1.valueL W‖ ^ 2 ≤
        ε₂ * ‖Real.sqrt P.μ • ux + (P.b / Real.sqrt P.μ) • pv‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hW_poinc hεpi.le).trans_eq (by field_simp [Real.pi_pos.ne'])
    linarith
  have hM_cD : cD ≤ M := by dsimp [M]; linarith [le_max_left cD P.c, le_max_left (max cD P.c) cθ]
  have hM_c : P.c ≤ M := by dsimp [M]; linarith [le_max_right cD P.c, le_max_left (max cD P.c) cθ]
  have hM_cθ : cθ ≤ M := by dsimp [M]; linarith [le_max_right (max cD P.c) cθ]
  have hθ_sum : (P.c + (((P.c * P.α / P.β) ^ 2 / 4) / ε₂ +
      ((P.c * (P.ξ - P.b ^ 2 / P.μ) / P.β) ^ 2 * Real.pi ^ 2 / 4) / ε₂ +
      ((P.c * P.b / (P.β * Real.sqrt P.μ)) ^ 2 * Real.pi ^ 2 / 4) / ε₂)) * ‖(U t).theta‖ ^ 2 ≤
      M * (1 + 1 / ε₂) * ‖(U t).theta‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hsplit : ((P.c * P.α / P.β) ^ 2 / 4) / ε₂ +
        ((P.c * (P.ξ - P.b ^ 2 / P.μ) / P.β) ^ 2 * Real.pi ^ 2 / 4) / ε₂ +
        ((P.c * P.b / (P.β * Real.sqrt P.μ)) ^ 2 * Real.pi ^ 2 / 4) / ε₂ = cθ * (1 / ε₂) := by
      dsimp [cθ]; ring
    rw [hsplit]; linarith [mul_le_mul_of_nonneg_right hM_cθ (by positivity : (0 : ℝ) ≤ 1 / ε₂)]
  have hD_bound : cD * D ≤
      -M * (∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((U t).eta s)‖ ^ 2) := by
    have hid : -M * (∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((U t).eta s)‖ ^ 2) = M * D := by
      dsimp [D]; ring
    rw [hid]; exact mul_le_mul_of_nonneg_right hM_cD hD_nn
  dsimp only [pv, pg, ux, Pφ] at hb2 hb3 hb4; linarith

/-- **Lemma `\ref{32a}` / `\ref{35}` (`\eqref{35}`):** differential inequality for `functionalF3`
along classical solutions when $\gamma_g \neq 0$ and $\chi_g = 0$. -/
theorem exists_functionalF3_deriv_le (hγ : gammaG P K ≠ 0) (hχ : chiG P K = 0) :
    ∃ M > 0, ∀ ε₃ > 0, ∀ U₀ ∈ (systemOperator P K).domain, ∀ t ≥ 0,
      let U := fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀
      ∃ dF₃, HasDerivWithinAt (fun τ ↦ functionalF3 P K (U τ)) dF₃ (Ici 0) t ∧
        dF₃ ≤ -(1 / 2) * ‖Real.sqrt P.μ • DirichletH1.gradientL (U t).u +
              (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL (U t).phi‖ ^ 2 -
          (P.ξ - P.b ^ 2 / P.μ) * ‖H1ZeroMean.valueL (U t).phi‖ ^ 2 -
          (P.α / 2) * ‖H1ZeroMean.gradientL (U t).phi‖ ^ 2 +
          M * (1 + 1 / ε₃) * ‖(U t).psi‖ ^ 2 +
          ε₃ * ‖(U t).v‖ ^ 2 + M * ‖(U t).theta‖ ^ 2 -
          M * (1 + ε₃) * ∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((U t).eta s)‖ ^ 2 := by
  let c_psi := max (2 * P.J) ((P.ρ * P.ξ / P.b) ^ 2 * Real.pi ^ 2 / 4 + 1)
  let c_th := P.β ^ 2 / (2 * P.α)
  let c_D := max ((P.ρ * P.β * Real.sqrt P.μ / (P.b * gammaG P K)) ^ 2 / 2 * K.κ 0)
    ((P.ρ * P.β / gammaG P K) ^ 2 / 4 * (K.gZero / K.δ))
  let M := max (max c_psi c_th) c_D + 1
  refine ⟨M, ?_, fun ε₃ hε₃ U₀ hU₀ t ht ↦ ?_⟩
  · dsimp [M, c_th]
    have h2α : 0 < 2 * P.α := mul_pos two_pos P.hα
    linarith [le_max_right c_psi (P.β ^ 2 / (2 * P.α)),
      le_max_left (max c_psi (P.β ^ 2 / (2 * P.α))) c_D, div_nonneg (sq_nonneg P.β) h2α.le]
  · intro U
    let ηd := domEta P K (solutionDomainElem P K hU₀ t)
    have hη_coe : (ηd : HistorySpace K) = (U t).eta := by rw [domEta_coe, coe_solutionDomainElem]
    let D := -∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((U t).eta s)‖ ^ 2
    have hD_nn : 0 ≤ D := by have h := dissipation_nonneg K ηd; rwa [hη_coe] at h
    refine ⟨_, hasDerivWithinAt_functionalF3 P K hγ hχ hU₀ ht, ?_⟩
    let ux : L2ZeroPi := DirichletH1.gradientL (U t).u
    let pv : L2ZeroPi := H1ZeroMean.valueL (U t).phi
    let pg : L2ZeroPi := H1ZeroMean.gradientL (U t).phi
    let S : L2ZeroPi := Real.sqrt P.μ • ux + (P.b / Real.sqrt P.μ) • pv
    have hp : ‖DirichletH1.valueL (zeroMeanPrimitiveL (U t).psi)‖ ^ 2 ≤
        Real.pi ^ 2 * ‖(U t).psi‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_valueL_zeroMeanPrimitiveL_le (U t).psi) 2
      rwa [mul_pow, norm_psi_coe_sq (U t)] at hsq
    have hb_v : -(P.ρ * P.ξ / P.b) *
        ⟪(U t).v, DirichletH1.valueL (zeroMeanPrimitiveL (U t).psi)⟫_ℝ ≤
        ε₃ * ‖(U t).v‖ ^ 2 +
          (((P.ρ * P.ξ / P.b) ^ 2 * Real.pi ^ 2 / 4) / ε₃) * ‖(U t).psi‖ ^ 2 :=
      young_inner_bound_le (-(P.ρ * P.ξ / P.b)) hε₃ (U t).v
        (DirichletH1.valueL (zeroMeanPrimitiveL (U t).psi))
        ((((P.ρ * P.ξ / P.b) ^ 2 * Real.pi ^ 2 / 4) / ε₃) * ‖(U t).psi‖ ^ 2) hp
        (le_of_eq (by field_simp [hε₃.ne']))
    have hb_S : -(P.ρ * P.β * Real.sqrt P.μ / (P.b * gammaG P K)) *
        ⟪∫ s in Ioi 0, K.κ' s • DirichletH1.gradientL ((U t).eta s), S⟫_ℝ ≤
        ((P.ρ * P.β * Real.sqrt P.μ / (P.b * gammaG P K)) ^ 2 / 2 * K.κ 0) * D +
          (1 / 2) * ‖S‖ ^ 2 := by
      have hg := norm_gradient_integral_κ'_sq_le K ηd
      rw [neg_integral_κ'_eq K ηd, hη_coe] at hg
      exact young_inner_bound_right_le (-(P.ρ * P.β * Real.sqrt P.μ / (P.b * gammaG P K)))
        (by norm_num : (0 : ℝ) < 1 / 2)
        (∫ s in Ioi 0, K.κ' s • DirichletH1.gradientL ((U t).eta s)) S
        (((P.ρ * P.β * Real.sqrt P.μ / (P.b * gammaG P K)) ^ 2 / 2 * K.κ 0) * D) hg
        (le_of_eq (by ring))
    have hb_th : P.β * ⟪(U t).theta, pg⟫_ℝ ≤ c_th * ‖(U t).theta‖ ^ 2 + (P.α / 2) * ‖pg‖ ^ 2 :=
      young_inner_bound_right_le P.β (half_pos P.hα) (U t).theta pg (c_th * ‖(U t).theta‖ ^ 2)
        le_rfl (le_of_eq (by dsimp [c_th]; field_simp [P.hα.ne']; ring))
    have hb_W : -(P.ρ * P.β / gammaG P K) *
        ⟪DirichletH1.gradientL (historyIntegralL K (U t).eta), ((U t).psi : L2ZeroPi)⟫_ℝ ≤
        (((P.ρ * P.β / gammaG P K) ^ 2 / 4 * (K.gZero / K.δ)) * ε₃) * D +
          (1 / ε₃) * ‖(U t).psi‖ ^ 2 := by
      have hw : ‖DirichletH1.gradientL (historyIntegralL K (U t).eta)‖ ^ 2 ≤
          (K.gZero / K.δ) * D := by
        have h := norm_historyIntegral_grad_sq_le_dissipation K ηd; rwa [hη_coe] at h
      have hy := young_inner_bound_right_le (-(P.ρ * P.β / gammaG P K)) (div_pos one_pos hε₃)
        (DirichletH1.gradientL (historyIntegralL K (U t).eta)) ((U t).psi : L2ZeroPi)
        ((((P.ρ * P.β / gammaG P K) ^ 2 / 4 * (K.gZero / K.δ)) * ε₃) * D) hw
        (le_of_eq (by field_simp [hε₃.ne']))
      rwa [norm_psi_coe_sq (U t)] at hy
    have hM_psi : c_psi ≤ M := by
      dsimp [M]; linarith [le_max_left c_psi c_th, le_max_left (max c_psi c_th) c_D]
    have hM_th : c_th ≤ M := by
      dsimp [M]; linarith [le_max_right c_psi c_th, le_max_left (max c_psi c_th) c_D]
    have hM_D : c_D ≤ M := by dsimp [M]; linarith [le_max_right (max c_psi c_th) c_D]
    have hpsi_bound : (2 * P.J + ((P.ρ * P.ξ / P.b) ^ 2 * Real.pi ^ 2 / 4) / ε₃ + 1 / ε₃) *
        ‖(U t).psi‖ ^ 2 ≤ M * (1 + 1 / ε₃) * ‖(U t).psi‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h1 : 2 * P.J ≤ M := le_trans (le_max_left _ _) hM_psi
      have h2 : ((P.ρ * P.ξ / P.b) ^ 2 * Real.pi ^ 2 / 4 + 1) * (1 / ε₃) ≤ M * (1 / ε₃) :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) hM_psi) (by positivity)
      linarith [show ((P.ρ * P.ξ / P.b) ^ 2 * Real.pi ^ 2 / 4) / ε₃ + 1 / ε₃ =
        ((P.ρ * P.ξ / P.b) ^ 2 * Real.pi ^ 2 / 4 + 1) * (1 / ε₃) by ring]
    have hth_bound : c_th * ‖(U t).theta‖ ^ 2 ≤ M * ‖(U t).theta‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hM_th (sq_nonneg _)
    have hD_bound : ((P.ρ * P.β * Real.sqrt P.μ / (P.b * gammaG P K)) ^ 2 / 2 * K.κ 0 +
        ((P.ρ * P.β / gammaG P K) ^ 2 / 4 * (K.gZero / K.δ)) * ε₃) * D ≤
        -M * (1 + ε₃) * ∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((U t).eta s)‖ ^ 2 := by
      have hid : -M * (1 + ε₃) *
          (∫ s in Ioi 0, K.κ' s * ‖DirichletH1.gradientL ((U t).eta s)‖ ^ 2) =
          M * (1 + ε₃) * D := by dsimp [D]; ring
      rw [hid]; refine mul_le_mul_of_nonneg_right ?_ hD_nn
      linarith [le_trans (le_max_left _ _) hM_D,
        mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) hM_D) hε₃.le]
    dsimp only [ux, pv, pg, S] at hb_S hb_th; linarith

/-- **Lemma `\ref{40}` (`\eqref{40}`):** differential inequality for `functionalF4` along classical
solutions. -/
theorem exists_functionalF4_deriv_le :
    ∃ M > 0, ∀ U₀ ∈ (systemOperator P K).domain, ∀ t ≥ 0,
      let U := fun τ ↦ (solutionSemigroup P K).toStronglyContinuousSemigroup.realOperator τ U₀
      ∃ dF₄, HasDerivWithinAt (fun τ ↦ functionalF4 P K (U τ)) dF₄ (Ici 0) t ∧
        dF₄ ≤ -(P.ρ / 2) * ‖(U t).v‖ ^ 2 +
          ‖Real.sqrt P.μ • DirichletH1.gradientL (U t).u +
            (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL (U t).phi‖ ^ 2 +
          M * ‖(U t).psi‖ ^ 2 := by
  let M := (P.b * P.ρ / P.μ) ^ 2 * Real.pi ^ 2 / (2 * P.ρ) + 1
  have h2ρ : 0 < 2 * P.ρ := mul_pos two_pos P.hρ
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos
    (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) h2ρ.le) one_pos
  refine ⟨M, hM_pos, fun U₀ hU₀ t ht ↦ ?_⟩
  intro U
  refine ⟨_, hasDerivWithinAt_functionalF4 P K hU₀ ht, ?_⟩
  have hp : ‖DirichletH1.valueL (zeroMeanPrimitiveL (U t).psi)‖ ^ 2 ≤
      Real.pi ^ 2 * ‖(U t).psi‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_valueL_zeroMeanPrimitiveL_le (U t).psi) 2
    rwa [mul_pow, norm_psi_coe_sq (U t)] at hsq
  have hC : (-(P.b * P.ρ / P.μ)) ^ 2 / (4 * (P.ρ / 2)) * (Real.pi ^ 2 * ‖(U t).psi‖ ^ 2) ≤
      M * ‖(U t).psi‖ ^ 2 := by
    have heq : (-(P.b * P.ρ / P.μ)) ^ 2 / (4 * (P.ρ / 2)) * (Real.pi ^ 2 * ‖(U t).psi‖ ^ 2) =
        ((P.b * P.ρ / P.μ) ^ 2 * Real.pi ^ 2 / (2 * P.ρ)) * ‖(U t).psi‖ ^ 2 := by
      field_simp [P.hρ.ne']; ring
    rw [heq]; exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (sq_nonneg _)
  have hy := young_inner_bound_le (-(P.b * P.ρ / P.μ)) (half_pos P.hρ) (U t).v
    (DirichletH1.valueL (zeroMeanPrimitiveL (U t).psi)) (M * ‖(U t).psi‖ ^ 2) hp hC
  linarith

end MultiplierEstimates

/-! ### Section 2: Lyapunov Perturbation and Equivalence Bounds -/

section LyapunovBounds

variable (P : PorousMedium) (K : MemoryKernel)

private lemma abs_mul_inner_le_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℝ) (x y : E) {Bx By Nsq : ℝ} (hx : ‖x‖ ^ 2 ≤ Bx * Nsq) (hy : ‖y‖ ^ 2 ≤ By * Nsq) :
    |a * ⟪x, y⟫_ℝ| ≤ |a| * ((Bx + By) / 2) * Nsq := by
  have hin : |⟪x, y⟫_ℝ| ≤ (Bx + By) / 2 * Nsq := by
    have hcs := abs_real_inner_le_norm x y
    have h2 : 2 * (‖x‖ * ‖y‖) ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    linarith
  calc |a * ⟪x, y⟫_ℝ| = |a| * |⟪x, y⟫_ℝ| := abs_mul a _
    _ ≤ |a| * ((Bx + By) / 2 * Nsq) := mul_le_mul_of_nonneg_left hin (abs_nonneg a)
    _ = |a| * ((Bx + By) / 2) * Nsq := by ring

private lemma mul_two_le_two_add_one {a c e : ℝ} (he : 0 ≤ e) (h1 : a ≤ c * (2 * e)) :
    a ≤ (2 * c + 1) * e := by
  nlinarith

private lemma exists_abs_functional_bounds :
    ∃ C > 0, ∀ U : EnergySpace P K,
      |functionalF1 P K U| ≤ C * energy U ∧ |functionalF2 P K U| ≤ C * energy U ∧
      |functionalI1 P K U| ≤ C * energy U ∧ |functionalI2 P K U| ≤ C * energy U ∧
      |functionalI3 P K U| ≤ C * energy U ∧ |functionalF4 P K U| ≤ C * energy U := by
  let b_v := P.ρ⁻¹
  let b_ux := (P.μ - P.b ^ 2 / P.ξ)⁻¹
  let b_u := Real.pi ^ 2 * b_ux
  let b_pv := (P.ξ - P.b ^ 2 / P.μ)⁻¹
  let b_pg := P.α⁻¹
  let b_psi := P.J⁻¹
  let b_th := P.c⁻¹
  let b_Ppsi := Real.pi ^ 2 * b_psi
  let b_Pphi := Real.pi ^ 2 * b_pv
  let b_Wv := Real.pi ^ 2 * K.gZero
  let b_Wg := K.gZero
  let cF1 := |-(2 * P.c / K.gZero)| * ((b_th + b_Wv) / 2)
  let cF2 := |-(P.c * P.J / P.β)| * ((b_th + b_Ppsi) / 2)
  let cI1 := |P.α * P.ρ / P.b| * ((b_pg + b_v) / 2) +
    |P.J * P.μ / P.b| * ((b_psi + b_ux) / 2) +
    |2 * P.J| * ((b_pv + b_psi) / 2) + |P.ρ * P.ξ / P.b| * ((b_v + b_Pphi) / 2)
  let cI2 := |-(1 / Real.sqrt P.μ)| * ((b_Wg + 1) / 2)
  let cI3 := |-(P.β * P.ρ / P.b)| * ((b_th + b_v) / 2)
  let cF4 := |-P.ρ| * ((b_v + b_u) / 2) + |P.b * P.ρ / P.μ| * ((b_v + b_Pphi) / 2)
  let C₀ := max (max (max cF1 cF2) (max cI1 cI2)) (max cI3 cF4)
  refine ⟨2 * C₀ + 1, ?_, fun U ↦ ?_⟩
  · have hb_th_nn : 0 ≤ b_th := inv_nonneg.2 P.hc.le
    have hb_Wv_nn : 0 ≤ b_Wv := mul_nonneg (sq_nonneg _) K.gZero_pos.le
    have hcF1 : 0 ≤ cF1 := mul_nonneg (abs_nonneg _) (div_nonneg (add_nonneg hb_th_nn hb_Wv_nn)
      zero_le_two)
    have hC₀ : 0 ≤ C₀ := le_trans hcF1 (le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_max_left _ _)))
    linarith
  · have hN_eq : ‖U‖ ^ 2 = 2 * energy U := by rw [energy_def]; ring
    have hv : ‖U.v‖ ^ 2 ≤ b_v * ‖U‖ ^ 2 := EnergySpace.norm_v_sq_le_norm_sq U
    have hux : ‖DirichletH1.gradientL U.u‖ ^ 2 ≤ b_ux * ‖U‖ ^ 2 := by
      rw [← DirichletH1.norm_sq_eq]; exact EnergySpace.norm_u_sq_le_norm_sq U
    have hu : ‖DirichletH1.valueL U.u‖ ^ 2 ≤ b_u * ‖U‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (DirichletH1.norm_value_le U.u) 2
      rw [mul_pow, DirichletH1.norm_sq_eq] at hsq
      exact hsq.trans ((mul_le_mul_of_nonneg_left hux (sq_nonneg _)).trans_eq
        (by dsimp [b_u]; ring))
    have hpv : ‖H1ZeroMean.valueL U.phi‖ ^ 2 ≤ b_pv * ‖U‖ ^ 2 :=
      EnergySpace.norm_phi_value_sq_le_norm_sq U
    have hpg : ‖H1ZeroMean.gradientL U.phi‖ ^ 2 ≤ b_pg * ‖U‖ ^ 2 :=
      EnergySpace.norm_phi_grad_sq_le_norm_sq U
    have hpsi : ‖(U.psi : L2ZeroPi)‖ ^ 2 ≤ b_psi * ‖U‖ ^ 2 :=
      (norm_psi_coe_sq U).trans_le (EnergySpace.norm_psi_sq_le_norm_sq U)
    have hth : ‖U.theta‖ ^ 2 ≤ b_th * ‖U‖ ^ 2 := EnergySpace.norm_theta_sq_le_norm_sq U
    have heta : ‖U.eta‖ ^ 2 ≤ ‖U‖ ^ 2 := EnergySpace.norm_eta_sq_le_norm_sq U
    have hPpsi : ‖DirichletH1.valueL (zeroMeanPrimitiveL U.psi)‖ ^ 2 ≤ b_Ppsi * ‖U‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_valueL_zeroMeanPrimitiveL_le U.psi) 2
      rw [mul_pow] at hsq
      exact hsq.trans ((mul_le_mul_of_nonneg_left hpsi (sq_nonneg _)).trans_eq
        (by dsimp [b_Ppsi]; ring))
    have hPphi : ‖DirichletH1.valueL (zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL U.phi))‖ ^ 2 ≤
        b_Pphi * ‖U‖ ^ 2 := by
      have hp0 := norm_valueL_zeroMeanPrimitiveL_le (H1ZeroMean.valueZeroMeanL U.phi)
      rw [H1ZeroMean.coe_valueZeroMeanL] at hp0
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hp0 2
      rw [mul_pow] at hsq
      exact hsq.trans ((mul_le_mul_of_nonneg_left hpv (sq_nonneg _)).trans_eq
        (by dsimp [b_Pphi]; ring))
    have hWg : ‖DirichletH1.gradientL (historyIntegralL K U.eta)‖ ^ 2 ≤ b_Wg * ‖U‖ ^ 2 := by
      rw [← DirichletH1.norm_sq_eq]
      exact (norm_historyIntegralL_sq_le K U.eta).trans
        (mul_le_mul_of_nonneg_left heta K.gZero_pos.le)
    have hWv : ‖DirichletH1.valueL (historyIntegralL K U.eta)‖ ^ 2 ≤ b_Wv * ‖U‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        (DirichletH1.norm_value_le (historyIntegralL K U.eta)) 2
      rw [mul_pow, DirichletH1.norm_sq_eq] at hsq
      exact hsq.trans ((mul_le_mul_of_nonneg_left hWg (sq_nonneg _)).trans_eq
        (by dsimp [b_Wv, b_Wg]; ring))
    have hS : ‖Real.sqrt P.μ • DirichletH1.gradientL U.u +
        (P.b / Real.sqrt P.μ) • H1ZeroMean.valueL U.phi‖ ^ 2 ≤ 1 * ‖U‖ ^ 2 := by
      have hm := mechanical_energy_identity P (DirichletH1.gradientL U.u) (H1ZeroMean.valueL U.phi)
      have hns := EnergySpace.norm_sq_eq U
      have hxi_nn : 0 ≤ (P.ξ - P.b ^ 2 / P.μ) * ‖H1ZeroMean.valueL U.phi‖ ^ 2 :=
        mul_nonneg P.xi_sub_sq_div_mu_pos.le (sq_nonneg _)
      linarith [mul_nonneg P.hρ.le (sq_nonneg ‖U.v‖),
        mul_nonneg P.hα.le (sq_nonneg ‖H1ZeroMean.gradientL U.phi‖),
        mul_nonneg P.hJ.le (sq_nonneg ‖(U.psi : L2ZeroPi)‖),
        mul_nonneg P.hc.le (sq_nonneg ‖U.theta‖), sq_nonneg ‖U.eta‖]
    have hE_nn : 0 ≤ energy U := energy_nonneg U
    have hbF1 : |functionalF1 P K U| ≤ (2 * C₀ + 1) * energy U := by
      have h1 : |functionalF1 P K U| ≤ cF1 * ‖U‖ ^ 2 := by
        rw [functionalF1_def]; exact abs_mul_inner_le_energy _ _ _ hth hWv
      have hc : cF1 ≤ C₀ := le_trans (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_max_left _ _))
      exact mul_two_le_two_add_one hE_nn (h1.trans (hN_eq ▸ mul_le_mul_of_nonneg_right hc
        (by positivity)))
    have hbF2 : |functionalF2 P K U| ≤ (2 * C₀ + 1) * energy U := by
      have h1 : |functionalF2 P K U| ≤ cF2 * ‖U‖ ^ 2 := by
        rw [functionalF2_def]; exact abs_mul_inner_le_energy _ _ _ hth hPpsi
      have hc : cF2 ≤ C₀ := le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_max_left _ _))
      exact mul_two_le_two_add_one hE_nn (h1.trans (hN_eq ▸ mul_le_mul_of_nonneg_right hc
        (by positivity)))
    have hbI1 : |functionalI1 P K U| ≤ (2 * C₀ + 1) * energy U := by
      have h1 : |functionalI1 P K U| ≤ cI1 * ‖U‖ ^ 2 := by
        rw [functionalI1_def]
        have t1 := abs_mul_inner_le_energy (P.α * P.ρ / P.b) _ _ hpg hv
        have t2 := abs_mul_inner_le_energy (P.J * P.μ / P.b) _ _ hpsi hux
        have t3 := abs_mul_inner_le_energy (2 * P.J) _ _ hpv hpsi
        have t4 := abs_mul_inner_le_energy (P.ρ * P.ξ / P.b) _ _ hv hPphi
        have htri1 := abs_sub
          ((P.α * P.ρ / P.b) * ⟪H1ZeroMean.gradientL U.phi, U.v⟫_ℝ +
            (P.J * P.μ / P.b) * ⟪(U.psi : L2ZeroPi), DirichletH1.gradientL U.u⟫_ℝ +
            2 * P.J * ⟪H1ZeroMean.valueL U.phi, (U.psi : L2ZeroPi)⟫_ℝ)
          ((P.ρ * P.ξ / P.b) *
            ⟪U.v, DirichletH1.valueL (zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL U.phi))⟫_ℝ)
        have htri2 := abs_add_le
          ((P.α * P.ρ / P.b) * ⟪H1ZeroMean.gradientL U.phi, U.v⟫_ℝ +
            (P.J * P.μ / P.b) * ⟪(U.psi : L2ZeroPi), DirichletH1.gradientL U.u⟫_ℝ)
          (2 * P.J * ⟪H1ZeroMean.valueL U.phi, (U.psi : L2ZeroPi)⟫_ℝ)
        have htri3 := abs_add_le ((P.α * P.ρ / P.b) * ⟪H1ZeroMean.gradientL U.phi, U.v⟫_ℝ)
          ((P.J * P.μ / P.b) * ⟪(U.psi : L2ZeroPi), DirichletH1.gradientL U.u⟫_ℝ)
        have h2j : (2 * P.J) * ⟪H1ZeroMean.valueL U.phi, (U.psi : L2ZeroPi)⟫_ℝ =
            2 * P.J * ⟪H1ZeroMean.valueL U.phi, (U.psi : L2ZeroPi)⟫_ℝ := rfl
        rw [h2j] at t3
        exact htri1.trans (add_le_add (htri2.trans (add_le_add (htri3.trans (add_le_add t1 t2))
          t3)) t4) |>.trans_eq (by dsimp [cI1]; ring)
      have hc : cI1 ≤ C₀ := le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_max_left _ _))
      exact mul_two_le_two_add_one hE_nn (h1.trans (hN_eq ▸ mul_le_mul_of_nonneg_right hc
        (by positivity)))
    have hbI2 : |functionalI2 P K U| ≤ (2 * C₀ + 1) * energy U := by
      have h1 : |functionalI2 P K U| ≤ cI2 * ‖U‖ ^ 2 := by
        rw [functionalI2_def]; exact abs_mul_inner_le_energy _ _ _ hWg hS
      have hc : cI2 ≤ C₀ := le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_left _ _))
      exact mul_two_le_two_add_one hE_nn (h1.trans (hN_eq ▸ mul_le_mul_of_nonneg_right hc
        (by positivity)))
    have hbI3 : |functionalI3 P K U| ≤ (2 * C₀ + 1) * energy U := by
      have h1 : |functionalI3 P K U| ≤ cI3 * ‖U‖ ^ 2 := by
        rw [functionalI3_def]; exact abs_mul_inner_le_energy _ _ _ hth hv
      have hc : cI3 ≤ C₀ := le_trans (le_max_left _ _) (le_max_right _ _)
      exact mul_two_le_two_add_one hE_nn (h1.trans (hN_eq ▸ mul_le_mul_of_nonneg_right hc
        (by positivity)))
    have hbF4 : |functionalF4 P K U| ≤ (2 * C₀ + 1) * energy U := by
      have h1 : |functionalF4 P K U| ≤ cF4 * ‖U‖ ^ 2 := by
        rw [functionalF4_def]
        have t1 := abs_mul_inner_le_energy (-P.ρ) _ _ hv hu
        have t2 := abs_mul_inner_le_energy (P.b * P.ρ / P.μ) _ _ hv hPphi
        have htri := abs_sub (-P.ρ * ⟪U.v, DirichletH1.valueL U.u⟫_ℝ)
          ((P.b * P.ρ / P.μ) *
            ⟪U.v, DirichletH1.valueL (zeroMeanPrimitiveL (H1ZeroMean.valueZeroMeanL U.phi))⟫_ℝ)
        exact (htri.trans (add_le_add t1 t2)).trans_eq (by dsimp [cF4]; ring)
      have hc : cF4 ≤ C₀ := le_trans (le_max_right _ _) (le_max_right _ _)
      exact mul_two_le_two_add_one hE_nn (h1.trans (hN_eq ▸ mul_le_mul_of_nonneg_right hc
        (by positivity)))
    exact ⟨hbF1, hbF2, hbI1, hbI2, hbI3, hbF4⟩

/-- Equivalence bound $|\mathscr{K}(U)| = |\mathscr{L}(U) - N E(U)| \le C E(U)$ on `EnergySpace P K`
for fixed Lyapunov weights $(N_1, \varepsilon_2, \varepsilon_3)$. -/
theorem abs_lyapunovPerturbation_le_energy (N₁ ε₂ ε₃ : ℝ) :
    ∃ C > 0, ∀ U : EnergySpace P K, |lyapunovPerturbation P K N₁ ε₂ ε₃ U| ≤ C * energy U := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_functional_bounds P K
  let w₃ := 1 + |P.ρ * P.β * P.μ / (P.b * gammaG P K)| + |P.μ * P.c / gammaG P K|
  let W := |N₁| + |1 / ε₂| + |P.ρ / (4 * ε₃)| * w₃ + 1
  have hw₃_nn : 0 ≤ w₃ := by dsimp [w₃]; positivity
  have hW_pos : 0 < W := by dsimp [W]; positivity
  refine ⟨W * C₀, mul_pos hW_pos hC₀_pos, fun U ↦ ?_⟩
  obtain ⟨h1, h2, hI1, hI2, hI3, h4⟩ := hC₀ U
  have h3 : |functionalF3 P K U| ≤ w₃ * (C₀ * energy U) := by
    rw [functionalF3_def]
    have t1 := abs_add_le
      (functionalI1 P K U + (P.ρ * P.β * P.μ / (P.b * gammaG P K)) * functionalI2 P K U)
      ((P.μ * P.c / gammaG P K) * functionalI3 P K U)
    have t2 := abs_add_le (functionalI1 P K U)
      ((P.ρ * P.β * P.μ / (P.b * gammaG P K)) * functionalI2 P K U)
    rw [abs_mul] at t1 t2
    have m2 := mul_le_mul_of_nonneg_left hI2 (abs_nonneg (P.ρ * P.β * P.μ / (P.b * gammaG P K)))
    have m3 := mul_le_mul_of_nonneg_left hI3 (abs_nonneg (P.μ * P.c / gammaG P K))
    dsimp [w₃]; linarith
  rw [lyapunovPerturbation_def]
  have s1 := abs_add_le
    (N₁ * functionalF1 P K U + (1 / ε₂) * functionalF2 P K U +
      (P.ρ / (4 * ε₃)) * functionalF3 P K U)
    (functionalF4 P K U)
  have s2 := abs_add_le (N₁ * functionalF1 P K U + (1 / ε₂) * functionalF2 P K U)
    ((P.ρ / (4 * ε₃)) * functionalF3 P K U)
  have s3 := abs_add_le (N₁ * functionalF1 P K U) ((1 / ε₂) * functionalF2 P K U)
  rw [abs_mul] at s2; rw [abs_mul, abs_mul] at s3
  have m1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg N₁)
  have m2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (1 / ε₂))
  have m3 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (P.ρ / (4 * ε₃)))
  dsimp [W]; linarith

/-- Lower Lyapunov equivalence bound $(N - C) E(U) \le \mathscr{L}(U)$. -/
theorem lyapunovFunctional_lower_bound {N N₁ ε₂ ε₃ C : ℝ}
    (hC : ∀ U : EnergySpace P K, |lyapunovPerturbation P K N₁ ε₂ ε₃ U| ≤ C * energy U)
    (U : EnergySpace P K) :
    (N - C) * energy U ≤ lyapunovFunctional P K N N₁ ε₂ ε₃ U := by
  rw [lyapunovFunctional_def]
  linarith [(abs_le.mp (hC U)).1]

/-- Sharp upper Lyapunov equivalence bound $\mathscr{L}(U) \le (N + C) E(U)$ (correcting the typo
`(N - C) E(t)` on the right-hand side of the display in Section 4). -/
theorem lyapunovFunctional_upper_bound {N N₁ ε₂ ε₃ C : ℝ}
    (hC : ∀ U : EnergySpace P K, |lyapunovPerturbation P K N₁ ε₂ ε₃ U| ≤ C * energy U)
    (U : EnergySpace P K) :
    lyapunovFunctional P K N N₁ ε₂ ε₃ U ≤ (N + C) * energy U := by
  rw [lyapunovFunctional_def]
  linarith [(abs_le.mp (hC U)).2]

end LyapunovBounds

end Papers.arxiv_2307_04697

end
