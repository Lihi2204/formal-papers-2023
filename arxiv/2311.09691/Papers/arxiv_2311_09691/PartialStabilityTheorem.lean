module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Kalosha, Yevgeniia Yevgenieva,
   Alexander Zuyev, "Partial Stabilization of an Orbiting Satellite Model with a Flexible
   Attachment", arXiv:2311.09691, https://arxiv.org/abs/2311.09691v1, DOI:
   https://doi.org/10.1007/s10958-025-07875-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09691.StateSpaceOperator

/-!
# Partial Stability Theorem for the Closed-Loop Flexible Satellite System

Formalization of Section 5 (`Theorem 1`) of Kalosha, Yevgenieva, and Zuyev (`arXiv:2311.09691v1`):
the partial-state output functional $y(\bm{\xi}) = \|w_1\|_{H^2(0, \ell)} + \|w_2\|_{H^2(0, \ell)} +
\|v_1\|_{L^2(0, \ell)} + \|v_2\|_{L^2(0, \ell)}$, the two-sided quadratic sandwich inequality
$\alpha_1 y^2(\bm{\xi}) \le \mathcal{V}(\bm{\xi}) \le \alpha_2 \|\bm{\xi} - \hat{\bm{\xi}}\|_X^2$
derived via Wirtinger's inequality on $H^2_{\mathrm{cl}}(0, \ell)$, Fréchet differentiability of
$\mathcal{V}$ on $X$ with dissipation $\mathcal{V}'(\bm{\xi})(F\bm{\xi}) = -\nu_1\gamma_1^2 -
\nu_2\gamma_2^2 - \nu_3\gamma_3^2 \le 0$ on $D(F)$, and Theorem 1 establishing stability of the
orbital equilibrium $\hat{\bm{\xi}}$ with respect to $y(\bm{\xi})$ in classical, generalized, and
evolution-semiflow senses (under Assumption A1), together with a concrete non-equilibrium
cantilever-beam witness verifying joint consistency of all hypotheses.

## Main declarations

* `Papers.arxiv_2311_09691.partialOutputFunctional`: nonnegative functional
  $y(\bm{\xi}) = \|w_1\|_{H^2(0, \ell)} + \|w_2\|_{H^2(0, \ell)} + \|v_1\|_{L^2(0, \ell)} +
  \|v_2\|_{L^2(0, \ell)}$ (`\eqref{y_fun}`).
* `Papers.arxiv_2311_09691.stateLyapunov`: energy-like Lyapunov functional
  $\mathcal{V} : X \to \mathbb{R}$.
* `Papers.arxiv_2311_09691.clampedH2WirtingerConst`,
  `Papers.arxiv_2311_09691.lyapunovLowerConst`,
  `Papers.arxiv_2311_09691.lyapunovUpperConst`,
  `Papers.arxiv_2311_09691.lyapunovLowerConst_mul_partialOutputFunctional_sq_le`,
  `Papers.arxiv_2311_09691.stateLyapunov_le_lyapunovUpperConst_mul_norm_sq`:
  explicit positive constants $\alpha_1, \alpha_2 > 0$ and quadratic bounds
  $\alpha_1 y^2(\bm{\xi}) \le \mathcal{V}(\bm{\xi}) \le \alpha_2 \|\bm{\xi} - \hat{\bm{\xi}}\|_X^2$.
* `Papers.arxiv_2311_09691.stateLyapunovFDeriv`,
  `Papers.arxiv_2311_09691.hasFDerivAt_stateLyapunov`,
  `Papers.arxiv_2311_09691.stateLyapunovFDeriv_closedLoopOp_eq`,
  `Papers.arxiv_2311_09691.stateLyapunovFDeriv_closedLoopOp_nonpos`:
  Fréchet derivative of $\mathcal{V}$ on $X$ and closed-loop dissipation inequality on $D(F)$.
* `Papers.arxiv_2311_09691.theorem_1_classical`,
  `Papers.arxiv_2311_09691.theorem_1_closedLoopClassical`,
  `Papers.arxiv_2311_09691.theorem_1_generalized`,
  `Papers.arxiv_2311_09691.theorem_1_semiflow`,
  `Papers.arxiv_2311_09691.theorem_1_of_wellPosed`:
  Main Result (`Theorem 1`) in classical, generalized, and semiflow formulations.
* `Papers.arxiv_2311_09691.joint_nonvacuity_witness`: concrete non-degenerate triaxial satellite
  with nonzero quartic cantilever deflection verifying joint satisfiability of all hypotheses.

## Source correspondence

* `satellite.tex` (`arXiv:2311.09691v1`):
  * Section `\ref{sec_thm}`, output functional , Assumption A1, partial stability
    definition, and `Theorem 1` (lines 320–358):
    `Papers.arxiv_2311_09691.partialOutputFunctional`,
    `Papers.arxiv_2311_09691.stateLyapunov`,
    `Papers.arxiv_2311_09691.lyapunovLowerConst_mul_partialOutputFunctional_sq_le`,
    `Papers.arxiv_2311_09691.stateLyapunov_le_lyapunovUpperConst_mul_norm_sq`,
    `Papers.arxiv_2311_09691.theorem_1_classical`,
    `Papers.arxiv_2311_09691.theorem_1_closedLoopClassical`,
    `Papers.arxiv_2311_09691.theorem_1_generalized`,
    `Papers.arxiv_2311_09691.theorem_1_semiflow`,
    `Papers.arxiv_2311_09691.theorem_1_of_wellPosed`.

## Formalization Notes

* `satellite.tex` (`arXiv:2311.09691v1`, line 350,
  proof of Theorem 1): the displayed formula for $\mathcal{V}(\bm{\xi})$ prints
  `v_1^2(\zeta) + v_1^2(\zeta)` in place of `v_1^2(\zeta) + v_2^2(\zeta)` (as defined in
  `\eqref{eq:E}` on line 232). See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Sobolev TauCeti TopologicalSpace
open scoped InnerProductSpace

namespace Papers.arxiv_2311_09691

private lemma value_two_zero (a b : ℝ) :
    (Wkp.value 2 (0 : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)) = 0 := by
  let z0 : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := 0
  have hpyth := norm_sq_h2_eq_pythagorean a b z0
  have hz : ‖z0‖ ^ 2 = 0 := by simp [z0]
  have hsq0 : ‖Wkp.value 2 z0‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖Wkp.value 2 z0‖,
      sq_nonneg ‖W1p.gradient (Wkp.lowerOrder 1 z0)‖,
      sq_nonneg ‖secondDerivLp a b 2 z0‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

private lemma secondDerivLp_zero (a b : ℝ) :
    secondDerivLp a b 2 (0 : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) = 0 := by
  rw [← secondDerivLpL_apply]
  exact map_zero (secondDerivLpL a b 2)

private lemma norm_secondDerivLp_smul (a b c : ℝ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    ‖secondDerivLp a b 2 (c • u)‖ = |c| * ‖secondDerivLp a b 2 u‖ := by
  rw [← secondDerivLpL_apply, ← secondDerivLpL_apply,
    (secondDerivLpL a b 2).map_smul, norm_smul, Real.norm_eq_abs]

private lemma inner_secondDerivLp_smul_left (a b c : ℝ)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    inner ℝ (secondDerivLp a b 2 (c • u)) (secondDerivLp a b 2 v) =
      c * inner ℝ (secondDerivLp a b 2 u) (secondDerivLp a b 2 v) := by
  rw [← secondDerivLpL_apply (u := c • u), (secondDerivLpL a b 2).map_smul,
    secondDerivLpL_apply, inner_smul_left, RCLike.conj_to_real]

private lemma inner_secondDerivLp_smul_right (a b c : ℝ)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    inner ℝ (secondDerivLp a b 2 u) (secondDerivLp a b 2 (c • v)) =
      c * inner ℝ (secondDerivLp a b 2 u) (secondDerivLp a b 2 v) := by
  rw [← secondDerivLpL_apply (u := c • v), (secondDerivLpL a b 2).map_smul,
    secondDerivLpL_apply, inner_smul_right]

private lemma inner_secondDerivLp_smul_clampedH2 {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ)
    (w₁ w₂ : clampedH2Submodule hℓ) :
    inner ℝ (secondDerivLp 0 ℓ 2 (c • w₁.1)) (secondDerivLp 0 ℓ 2 (c • w₂.1)) =
      c * (c * inner ℝ (secondDerivLp 0 ℓ 2 w₁.1) (secondDerivLp 0 ℓ 2 w₂.1)) := by
  rw [inner_secondDerivLp_smul_left, inner_secondDerivLp_smul_right]

/-! ### 1. Partial-state output functional `y(ξ)` and Lyapunov functional `V(ξ)` -/

/-- Partial-state output functional (`\eqref{y_fun}`, Section 5):
`y(ξ) = ‖w₁‖_{H^2(0, ℓ)} + ‖w₂‖_{H^2(0, ℓ)} + ‖v₁‖_{L^2(0, ℓ)} + ‖v₂‖_{L^2(0, ℓ)}`. -/
def partialOutputFunctional {P : SatelliteParams} {hP : P.IsPhysical}
    (ξ : SatelliteState P hP) : ℝ :=
  ‖ξ.w₁.1‖ + ‖ξ.w₂.1‖ + ‖ξ.v₁‖ + ‖ξ.v₂‖

/-- `partialOutputFunctional ξ ≥ 0` for every state `ξ ∈ X`. -/
theorem partialOutputFunctional_nonneg {P : SatelliteParams} {hP : P.IsPhysical}
    (ξ : SatelliteState P hP) : 0 ≤ partialOutputFunctional ξ := by
  dsimp [partialOutputFunctional]
  positivity

/-- The output functional vanishes at the orbital equilibrium `ξ̂`. -/
@[simp]
theorem partialOutputFunctional_equilibrium (P : SatelliteParams) (hP : P.IsPhysical) :
    partialOutputFunctional (equilibriumState P hP) = 0 := by
  dsimp [partialOutputFunctional]
  simp [value_two_zero]

/-- Lyapunov functional `V : X → ℝ` lifted to the state Hilbert space `X`. -/
def stateLyapunov {P : SatelliteParams} {hP : P.IsPhysical}
    (ξ : SatelliteState P hP) : ℝ :=
  beamLyapunov P hP.ℓ_pos ξ.w₁.1 ξ.w₂.1 ξ.v₁ ξ.v₂

/-- Explicit norm expansion of `stateLyapunov`. -/
theorem stateLyapunov_eq {P : SatelliteParams} {hP : P.IsPhysical}
    (ξ : SatelliteState P hP) :
    stateLyapunov ξ =
      (1 / 2) * (‖ξ.v₁‖ ^ 2 + ‖ξ.v₂‖ ^ 2 +
        (P.EI / P.ρA) * (‖secondDerivLp 0 P.ℓ 2 ξ.w₁.1‖ ^ 2 +
          ‖secondDerivLp 0 P.ℓ 2 ξ.w₂.1‖ ^ 2)) := by
  exact beamLyapunov_def P hP.ℓ_pos ξ.w₁.1 ξ.w₂.1 ξ.v₁ ξ.v₂

/-- `stateLyapunov ξ ≥ 0` for every physical satellite and state `ξ ∈ X`. -/
theorem stateLyapunov_nonneg {P : SatelliteParams} {hP : P.IsPhysical}
    (ξ : SatelliteState P hP) : 0 ≤ stateLyapunov ξ := by
  rw [stateLyapunov_eq]
  have h1 : 0 ≤ P.EI / P.ρA := div_nonneg hP.EI_pos.le hP.ρA_pos.le
  positivity

/-- `stateLyapunov` vanishes at the orbital equilibrium `ξ̂`. -/
@[simp]
theorem stateLyapunov_equilibrium (P : SatelliteParams) (hP : P.IsPhysical) :
    stateLyapunov (equilibriumState P hP) = 0 := by
  rw [stateLyapunov_eq]
  simp [value_two_zero, secondDerivLp_zero]

/-! ### 2. Quadratic sandwich inequalities `α₁ y²(ξ) ≤ V(ξ) ≤ α₂ ‖ξ - ξ̂‖_X²` -/

/-- Wirtinger--Poincaré constant `1 + 4 ℓ² / π² + 16 ℓ⁴ / π⁴` bounding `‖w‖_{H^2(0, ℓ)}²` in
terms of `‖w''‖_{L^2(0, ℓ)}²` on `H^2_cl(0, ℓ)`. -/
def clampedH2WirtingerConst (ℓ : ℝ) : ℝ :=
  1 + 4 * ℓ ^ 2 / Real.pi ^ 2 + 16 * ℓ ^ 4 / Real.pi ^ 4

/-- The Wirtinger--Poincaré constant `clampedH2WirtingerConst ℓ` is at least `1`. -/
theorem one_le_clampedH2WirtingerConst (ℓ : ℝ) : 1 ≤ clampedH2WirtingerConst ℓ := by
  dsimp [clampedH2WirtingerConst]
  have h1 : 0 ≤ 4 * ℓ ^ 2 / Real.pi ^ 2 := by positivity
  have h2 : 0 ≤ 16 * ℓ ^ 4 / Real.pi ^ 4 := by positivity
  linarith

/-- Positivity of `clampedH2WirtingerConst ℓ` for every `ℓ : ℝ`. -/
theorem clampedH2WirtingerConst_pos (ℓ : ℝ) : 0 < clampedH2WirtingerConst ℓ :=
  lt_of_lt_of_le zero_lt_one (one_le_clampedH2WirtingerConst ℓ)

/-- Lower quadratic comparison constant `α₁ = (1 / 8) * min 1 ((E I / (ρ A)) / C_W(ℓ)) > 0`. -/
def lyapunovLowerConst (P : SatelliteParams) : ℝ :=
  (1 / 8) * min 1 ((P.EI / P.ρA) / clampedH2WirtingerConst P.ℓ)

/-- Upper quadratic comparison constant `α₂ = 1 / (2 ρ A) > 0`. -/
def lyapunovUpperConst (P : SatelliteParams) : ℝ :=
  1 / (2 * P.ρA)

/-- Positivity of the lower quadratic comparison constant `α₁ = lyapunovLowerConst P`. -/
theorem lyapunovLowerConst_pos {P : SatelliteParams} (hP : P.IsPhysical) :
    0 < lyapunovLowerConst P := by
  dsimp [lyapunovLowerConst]
  have hratio : 0 < (P.EI / P.ρA) / clampedH2WirtingerConst P.ℓ :=
    div_pos (div_pos hP.EI_pos hP.ρA_pos) (clampedH2WirtingerConst_pos P.ℓ)
  have hmin : 0 < min 1 ((P.EI / P.ρA) / clampedH2WirtingerConst P.ℓ) :=
    lt_min zero_lt_one hratio
  linarith

/-- Positivity of the upper quadratic comparison constant `α₂ = lyapunovUpperConst P`. -/
theorem lyapunovUpperConst_pos {P : SatelliteParams} (hP : P.IsPhysical) :
    0 < lyapunovUpperConst P := by
  dsimp [lyapunovUpperConst]
  have := hP.ρA_pos
  positivity

private lemma four_sum_sq_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

/-- **Lower quadratic coercivity bound (`\alpha_1 y^2(\bm{\xi}) \le \mathcal{V}(\bm{\xi})`,
Section 5):** deduced from Wirtinger's inequality on `H^2_cl(0, ℓ)`. -/
theorem lyapunovLowerConst_mul_partialOutputFunctional_sq_le {P : SatelliteParams}
    (hP : P.IsPhysical) (ξ : SatelliteState P hP) :
    lyapunovLowerConst P * partialOutputFunctional ξ ^ 2 ≤ stateLyapunov ξ := by
  set M : ℝ := clampedH2WirtingerConst P.ℓ
  have hM : 0 < M := clampedH2WirtingerConst_pos P.ℓ
  have hw₁ : ‖ξ.w₁.1‖ ^ 2 ≤ M * ‖secondDerivLp 0 P.ℓ 2 ξ.w₁.1‖ ^ 2 := by
    simpa [M, clampedH2WirtingerConst] using norm_sq_le_clampedH2 hP.ℓ_pos ξ.w₁
  have hw₂ : ‖ξ.w₂.1‖ ^ 2 ≤ M * ‖secondDerivLp 0 P.ℓ 2 ξ.w₂.1‖ ^ 2 := by
    simpa [M, clampedH2WirtingerConst] using norm_sq_le_clampedH2 hP.ℓ_pos ξ.w₂
  set c : ℝ := min 1 ((P.EI / P.ρA) / M)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc2 : c ≤ (P.EI / P.ρA) / M := min_le_right _ _
  have h1 : c * (‖ξ.v₁‖ ^ 2 + ‖ξ.v₂‖ ^ 2) ≤ 1 * (‖ξ.v₁‖ ^ 2 + ‖ξ.v₂‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hc1 (by positivity)
  have h2 : c * (‖ξ.w₁.1‖ ^ 2 + ‖ξ.w₂.1‖ ^ 2) ≤
      ((P.EI / P.ρA) / M) * (‖ξ.w₁.1‖ ^ 2 + ‖ξ.w₂.1‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hc2 (by positivity)
  have h3 : ((P.EI / P.ρA) / M) * (‖ξ.w₁.1‖ ^ 2 + ‖ξ.w₂.1‖ ^ 2) ≤
      (P.EI / P.ρA) * (‖secondDerivLp 0 P.ℓ 2 ξ.w₁.1‖ ^ 2 +
        ‖secondDerivLp 0 P.ℓ 2 ξ.w₂.1‖ ^ 2) := by
    have hsum : ‖ξ.w₁.1‖ ^ 2 + ‖ξ.w₂.1‖ ^ 2 ≤
        M * (‖secondDerivLp 0 P.ℓ 2 ξ.w₁.1‖ ^ 2 +
          ‖secondDerivLp 0 P.ℓ 2 ξ.w₂.1‖ ^ 2) := by linarith
    have hdiv : (‖ξ.w₁.1‖ ^ 2 + ‖ξ.w₂.1‖ ^ 2) / M ≤
        ‖secondDerivLp 0 P.ℓ 2 ξ.w₁.1‖ ^ 2 +
          ‖secondDerivLp 0 P.ℓ 2 ξ.w₂.1‖ ^ 2 :=
      (div_le_iff₀ hM).mpr (by simpa [mul_comm] using hsum)
    calc
      ((P.EI / P.ρA) / M) * (‖ξ.w₁.1‖ ^ 2 + ‖ξ.w₂.1‖ ^ 2)
          = (P.EI / P.ρA) * ((‖ξ.w₁.1‖ ^ 2 + ‖ξ.w₂.1‖ ^ 2) / M) := by ring
      _ ≤ (P.EI / P.ρA) * (‖secondDerivLp 0 P.ℓ 2 ξ.w₁.1‖ ^ 2 +
            ‖secondDerivLp 0 P.ℓ 2 ξ.w₂.1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv (div_nonneg hP.EI_pos.le hP.ρA_pos.le)
  have hamqm : partialOutputFunctional ξ ^ 2 ≤
      4 * (‖ξ.w₁.1‖ ^ 2 + ‖ξ.w₂.1‖ ^ 2 + ‖ξ.v₁‖ ^ 2 + ‖ξ.v₂‖ ^ 2) :=
    four_sum_sq_le _ _ _ _
  have hc_nonneg : 0 ≤ c :=
    le_min zero_le_one (div_nonneg (div_nonneg hP.EI_pos.le hP.ρA_pos.le) hM.le)
  calc
    lyapunovLowerConst P * partialOutputFunctional ξ ^ 2
        = ((1 / 8) * c) * partialOutputFunctional ξ ^ 2 := by rfl
    _ ≤ ((1 / 8) * c) * (4 * (‖ξ.w₁.1‖ ^ 2 + ‖ξ.w₂.1‖ ^ 2 + ‖ξ.v₁‖ ^ 2 + ‖ξ.v₂‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hamqm (by positivity)
    _ = (1 / 2) * (c * (‖ξ.v₁‖ ^ 2 + ‖ξ.v₂‖ ^ 2) + c * (‖ξ.w₁.1‖ ^ 2 + ‖ξ.w₂.1‖ ^ 2)) := by ring
    _ ≤ (1 / 2) * (1 * (‖ξ.v₁‖ ^ 2 + ‖ξ.v₂‖ ^ 2) +
          (P.EI / P.ρA) * (‖secondDerivLp 0 P.ℓ 2 ξ.w₁.1‖ ^ 2 +
            ‖secondDerivLp 0 P.ℓ 2 ξ.w₂.1‖ ^ 2)) := by linarith
    _ = stateLyapunov ξ := by rw [stateLyapunov_eq]; ring

/-- **Upper quadratic bound (`\mathcal{V}(\bm{\xi}) \le \alpha_2 \|\bm{\xi} - \hat{\bm{\xi}}\|_X^2`,
Section 5):** holds for all `ξ ∈ X` with `α₂ = 1 / (2 ρ A) > 0`. -/
theorem stateLyapunov_le_lyapunovUpperConst_mul_norm_sq {P : SatelliteParams}
    (hP : P.IsPhysical) (ξ : SatelliteState P hP) :
    stateLyapunov ξ ≤ lyapunovUpperConst P * ‖ξ - equilibriumState P hP‖ ^ 2 := by
  have hnorm := SatelliteState.norm_sq_eq (ξ - equilibriumState P hP)
  have hw₁ : (ξ - equilibriumState P hP).w₁ = ξ.w₁ := by simp
  have hw₂ : (ξ - equilibriumState P hP).w₂ = ξ.w₂ := by simp
  have hv₁ : (ξ - equilibriumState P hP).v₁ = ξ.v₁ := by simp [value_two_zero]
  have hv₂ : (ξ - equilibriumState P hP).v₂ = ξ.v₂ := by simp [value_two_zero]
  rw [hw₁, hw₂, hv₁, hv₂] at hnorm
  have hrest : 0 ≤ (P.I₁ * (ξ - equilibriumState P hP).omega 0 ^ 2 +
      P.I₂ * (ξ - equilibriumState P hP).omega 1 ^ 2 +
      P.I₃ * (ξ - equilibriumState P hP).omega 2 ^ 2) +
      P.κ * ((ξ - equilibriumState P hP).q 0 ^ 2 + (ξ - equilibriumState P hP).q 1 ^ 2 +
        (ξ - equilibriumState P hP).q 2 ^ 2 + (ξ - equilibriumState P hP).q4 ^ 2) := by
    have := hP.I₁_pos; have := hP.I₂_pos; have := hP.I₃_pos; have := hP.κ_pos
    positivity
  have hsub : P.ρA * (‖ξ.v₁‖ ^ 2 + ‖ξ.v₂‖ ^ 2) +
      P.EI * (‖secondDerivLp 0 P.ℓ 2 ξ.w₁.1‖ ^ 2 + ‖secondDerivLp 0 P.ℓ 2 ξ.w₂.1‖ ^ 2) ≤
      ‖ξ - equilibriumState P hP‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsub (lyapunovUpperConst_pos hP).le
  have hρA : P.ρA ≠ 0 := hP.ρA_ne_zero
  calc
    stateLyapunov ξ
        = lyapunovUpperConst P * (P.ρA * (‖ξ.v₁‖ ^ 2 + ‖ξ.v₂‖ ^ 2) +
            P.EI * (‖secondDerivLp 0 P.ℓ 2 ξ.w₁.1‖ ^ 2 +
              ‖secondDerivLp 0 P.ℓ 2 ξ.w₂.1‖ ^ 2)) := by
          rw [stateLyapunov_eq]; dsimp [lyapunovUpperConst]; field_simp [hρA]
    _ ≤ lyapunovUpperConst P * ‖ξ - equilibriumState P hP‖ ^ 2 := hmul

/-! ### 3. Fréchet derivative of `stateLyapunov` and closed-loop dissipation on `D(F)` -/

/-- Bounded linear operator on `SatelliteState P hP` projecting onto the beam components and
rescaling by `1 / √(ρ A)`, so that `stateLyapunov ξ = (1 / 2) * ‖lyapunovBeamOp P hP ξ‖ ^ 2`. -/
def lyapunovBeamOp (P : SatelliteParams) (hP : P.IsPhysical) :
    SatelliteState P hP →L[ℝ] SatelliteState P hP :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦
        { w₁ := (Real.sqrt P.ρA)⁻¹ • ξ.w₁
          v₁ := (Real.sqrt P.ρA)⁻¹ • ξ.v₁
          w₂ := (Real.sqrt P.ρA)⁻¹ • ξ.w₂
          v₂ := (Real.sqrt P.ρA)⁻¹ • ξ.v₂
          omega := 0
          q := 0
          q4 := 0 }
      map_add' := fun ξ η ↦ by ext <;> simp [smul_add]
      map_smul' := fun c ξ ↦ by ext <;> simp [smul_smul, mul_comm] }
    (Real.sqrt P.ρA)⁻¹
    (fun ξ ↦ by
      let y : SatelliteState P hP :=
        { w₁ := (Real.sqrt P.ρA)⁻¹ • ξ.w₁
          v₁ := (Real.sqrt P.ρA)⁻¹ • ξ.v₁
          w₂ := (Real.sqrt P.ρA)⁻¹ • ξ.w₂
          v₂ := (Real.sqrt P.ρA)⁻¹ • ξ.v₂
          omega := 0
          q := 0
          q4 := 0 }
      change ‖y‖ ≤ (Real.sqrt P.ρA)⁻¹ * ‖ξ‖
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        SatelliteState.norm_sq_eq y, SatelliteState.norm_sq_eq ξ]
      dsimp [y]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      rw [norm_secondDerivLp_smul, norm_secondDerivLp_smul]
      simp only [norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (Real.sqrt_pos.mpr hP.ρA_pos), mul_pow]
      have hrest : 0 ≤ (P.I₁ * ξ.omega 0 ^ 2 + P.I₂ * ξ.omega 1 ^ 2 + P.I₃ * ξ.omega 2 ^ 2) +
          P.κ * (ξ.q 0 ^ 2 + ξ.q 1 ^ 2 + ξ.q 2 ^ 2 + ξ.q4 ^ 2) := by
        have := hP.I₁_pos; have := hP.I₂_pos; have := hP.I₃_pos; have := hP.κ_pos
        positivity
      nlinarith [sq_nonneg (Real.sqrt P.ρA)⁻¹])

/-- Componentwise action of `lyapunovBeamOp`. -/
@[simp] theorem lyapunovBeamOp_apply {P : SatelliteParams} (hP : P.IsPhysical)
    (ξ : SatelliteState P hP) :
    lyapunovBeamOp P hP ξ =
      { w₁ := (Real.sqrt P.ρA)⁻¹ • ξ.w₁
        v₁ := (Real.sqrt P.ρA)⁻¹ • ξ.v₁
        w₂ := (Real.sqrt P.ρA)⁻¹ • ξ.w₂
        v₂ := (Real.sqrt P.ρA)⁻¹ • ξ.v₂
        omega := 0
        q := 0
        q4 := 0 } := by
  rfl

attribute [local irreducible] lyapunovBeamOp

/-- Exact representation `stateLyapunov ξ = (1 / 2) * ‖lyapunovBeamOp P hP ξ‖ ^ 2`. -/
theorem stateLyapunov_eq_half_norm_sq {P : SatelliteParams} {hP : P.IsPhysical}
    (ξ : SatelliteState P hP) :
    stateLyapunov ξ = (1 / 2) * ‖lyapunovBeamOp P hP ξ‖ ^ 2 := by
  rw [stateLyapunov_eq, SatelliteState.norm_sq_eq]
  simp only [lyapunovBeamOp_apply, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero, Submodule.coe_smul]
  rw [norm_secondDerivLp_smul, norm_secondDerivLp_smul]
  simp only [norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (Real.sqrt_pos.mpr hP.ρA_pos), mul_pow]
  have hsq : (Real.sqrt P.ρA)⁻¹ ^ 2 = P.ρA⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hP.ρA_pos.le]
  have hρA : P.ρA ≠ 0 := hP.ρA_ne_zero
  rw [hsq]
  field_simp [hρA]

/-- Continuity of `stateLyapunov` on the Hilbert space `X`. -/
theorem continuous_stateLyapunov {P : SatelliteParams} (hP : P.IsPhysical) :
    Continuous (stateLyapunov (P := P) (hP := hP)) := by
  have hfun : (stateLyapunov (P := P) (hP := hP)) =
      fun ξ ↦ (1 / 2) * ‖lyapunovBeamOp P hP ξ‖ ^ 2 :=
    funext stateLyapunov_eq_half_norm_sq
  rw [hfun]
  fun_prop

/-- Fréchet derivative `V'(ξ) ∈ X*` of `stateLyapunov` at `ξ ∈ X`. -/
def stateLyapunovFDeriv (P : SatelliteParams) (hP : P.IsPhysical)
    (ξ : SatelliteState P hP) : SatelliteState P hP →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((innerSL ℝ (lyapunovBeamOp P hP ξ)).comp (lyapunovBeamOp P hP) +
    (innerSL ℝ (lyapunovBeamOp P hP ξ)).comp (lyapunovBeamOp P hP))

/-- Explicit bilinear formula for `stateLyapunovFDeriv P hP ξ η`. -/
theorem stateLyapunovFDeriv_apply {P : SatelliteParams} {hP : P.IsPhysical}
    (ξ η : SatelliteState P hP) :
    stateLyapunovFDeriv P hP ξ η =
      inner ℝ ξ.v₁ η.v₁ + inner ℝ ξ.v₂ η.v₂ +
        (P.EI / P.ρA) *
          (inner ℝ (secondDerivLp 0 P.ℓ 2 ξ.w₁.1) (secondDerivLp 0 P.ℓ 2 η.w₁.1) +
            inner ℝ (secondDerivLp 0 P.ℓ 2 ξ.w₂.1) (secondDerivLp 0 P.ℓ 2 η.w₂.1)) := by
  rw [stateLyapunovFDeriv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, lyapunovBeamOp_apply]
  rw [SatelliteState.inner_eq]
  simp only [PiLp.zero_apply, mul_zero, add_zero, Submodule.coe_smul,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [inner_secondDerivLp_smul_clampedH2 hP.ℓ_pos, inner_secondDerivLp_smul_clampedH2 hP.ℓ_pos]
  have hsq : (Real.sqrt P.ρA)⁻¹ * (Real.sqrt P.ρA)⁻¹ = P.ρA⁻¹ := by
    rw [← sq, inv_pow, Real.sq_sqrt hP.ρA_pos.le]
  have hρA : P.ρA ≠ 0 := hP.ρA_ne_zero
  calc
    (1 / 2) * (P.ρA * ((Real.sqrt P.ρA)⁻¹ * ((Real.sqrt P.ρA)⁻¹ * inner ℝ ξ.v₁ η.v₁) +
          (Real.sqrt P.ρA)⁻¹ * ((Real.sqrt P.ρA)⁻¹ * inner ℝ ξ.v₂ η.v₂)) +
        P.EI * ((Real.sqrt P.ρA)⁻¹ * ((Real.sqrt P.ρA)⁻¹ *
            inner ℝ (secondDerivLp 0 P.ℓ 2 ξ.w₁.1) (secondDerivLp 0 P.ℓ 2 η.w₁.1)) +
          (Real.sqrt P.ρA)⁻¹ * ((Real.sqrt P.ρA)⁻¹ *
            inner ℝ (secondDerivLp 0 P.ℓ 2 ξ.w₂.1) (secondDerivLp 0 P.ℓ 2 η.w₂.1))) +
      (P.ρA * ((Real.sqrt P.ρA)⁻¹ * ((Real.sqrt P.ρA)⁻¹ * inner ℝ ξ.v₁ η.v₁) +
          (Real.sqrt P.ρA)⁻¹ * ((Real.sqrt P.ρA)⁻¹ * inner ℝ ξ.v₂ η.v₂)) +
        P.EI * ((Real.sqrt P.ρA)⁻¹ * ((Real.sqrt P.ρA)⁻¹ *
            inner ℝ (secondDerivLp 0 P.ℓ 2 ξ.w₁.1) (secondDerivLp 0 P.ℓ 2 η.w₁.1)) +
          (Real.sqrt P.ρA)⁻¹ * ((Real.sqrt P.ρA)⁻¹ *
            inner ℝ (secondDerivLp 0 P.ℓ 2 ξ.w₂.1) (secondDerivLp 0 P.ℓ 2 η.w₂.1)))))
      = (P.ρA * ((Real.sqrt P.ρA)⁻¹ * (Real.sqrt P.ρA)⁻¹)) *
          (inner ℝ ξ.v₁ η.v₁ + inner ℝ ξ.v₂ η.v₂) +
        (P.EI * ((Real.sqrt P.ρA)⁻¹ * (Real.sqrt P.ρA)⁻¹)) *
          (inner ℝ (secondDerivLp 0 P.ℓ 2 ξ.w₁.1) (secondDerivLp 0 P.ℓ 2 η.w₁.1) +
            inner ℝ (secondDerivLp 0 P.ℓ 2 ξ.w₂.1) (secondDerivLp 0 P.ℓ 2 η.w₂.1)) := by
          ring
    _ = _ := by rw [hsq]; field_simp [hρA]

private lemma stateLyapunov_sub_sub_fderiv {P : SatelliteParams} {hP : P.IsPhysical}
    (ξ η : SatelliteState P hP) :
    stateLyapunov η - stateLyapunov ξ - stateLyapunovFDeriv P hP ξ (η - ξ) =
      stateLyapunov (η - ξ) := by
  rw [stateLyapunov_eq, stateLyapunov_eq, stateLyapunov_eq, stateLyapunovFDeriv_apply]
  have hv₁ : (η - ξ).v₁ = η.v₁ - ξ.v₁ := by simp
  have hv₂ : (η - ξ).v₂ = η.v₂ - ξ.v₂ := by simp
  have hw₁ : secondDerivLp 0 P.ℓ 2 (η - ξ).w₁.1 =
      secondDerivLp 0 P.ℓ 2 η.w₁.1 - secondDerivLp 0 P.ℓ 2 ξ.w₁.1 := by
    simp only [SatelliteState.sub_w₁, Submodule.coe_sub, ← secondDerivLpL_apply, map_sub]
  have hw₂ : secondDerivLp 0 P.ℓ 2 (η - ξ).w₂.1 =
      secondDerivLp 0 P.ℓ 2 η.w₂.1 - secondDerivLp 0 P.ℓ 2 ξ.w₂.1 := by
    simp only [SatelliteState.sub_w₂, Submodule.coe_sub, ← secondDerivLpL_apply, map_sub]
  rw [hv₁, hv₂, hw₁, hw₂,
    ← real_inner_self_eq_norm_sq η.v₁, ← real_inner_self_eq_norm_sq η.v₂,
    ← real_inner_self_eq_norm_sq ξ.v₁, ← real_inner_self_eq_norm_sq ξ.v₂,
    ← real_inner_self_eq_norm_sq (η.v₁ - ξ.v₁), ← real_inner_self_eq_norm_sq (η.v₂ - ξ.v₂),
    ← real_inner_self_eq_norm_sq (secondDerivLp 0 P.ℓ 2 η.w₁.1),
    ← real_inner_self_eq_norm_sq (secondDerivLp 0 P.ℓ 2 η.w₂.1),
    ← real_inner_self_eq_norm_sq (secondDerivLp 0 P.ℓ 2 ξ.w₁.1),
    ← real_inner_self_eq_norm_sq (secondDerivLp 0 P.ℓ 2 ξ.w₂.1),
    ← real_inner_self_eq_norm_sq (secondDerivLp 0 P.ℓ 2 η.w₁.1 -
      secondDerivLp 0 P.ℓ 2 ξ.w₁.1),
    ← real_inner_self_eq_norm_sq (secondDerivLp 0 P.ℓ 2 η.w₂.1 -
      secondDerivLp 0 P.ℓ 2 ξ.w₂.1)]
  simp only [inner_sub_left, inner_sub_right]
  rw [real_inner_comm ξ.v₁ η.v₁, real_inner_comm ξ.v₂ η.v₂,
    real_inner_comm (secondDerivLp 0 P.ℓ 2 ξ.w₁.1) (secondDerivLp 0 P.ℓ 2 η.w₁.1),
    real_inner_comm (secondDerivLp 0 P.ℓ 2 ξ.w₂.1) (secondDerivLp 0 P.ℓ 2 η.w₂.1)]
  ring

private lemma stateLyapunov_le_lyapunovUpperConst_mul_norm_sq_self {P : SatelliteParams}
    (hP : P.IsPhysical) (ζ : SatelliteState P hP) :
    stateLyapunov ζ ≤ lyapunovUpperConst P * ‖ζ‖ ^ 2 := by
  have hnorm := SatelliteState.norm_sq_eq ζ
  have hrest : 0 ≤ (P.I₁ * ζ.omega 0 ^ 2 + P.I₂ * ζ.omega 1 ^ 2 + P.I₃ * ζ.omega 2 ^ 2) +
      P.κ * (ζ.q 0 ^ 2 + ζ.q 1 ^ 2 + ζ.q 2 ^ 2 + ζ.q4 ^ 2) := by
    have := hP.I₁_pos; have := hP.I₂_pos; have := hP.I₃_pos; have := hP.κ_pos
    positivity
  have hsub : P.ρA * (‖ζ.v₁‖ ^ 2 + ‖ζ.v₂‖ ^ 2) +
      P.EI * (‖secondDerivLp 0 P.ℓ 2 ζ.w₁.1‖ ^ 2 + ‖secondDerivLp 0 P.ℓ 2 ζ.w₂.1‖ ^ 2) ≤
      ‖ζ‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsub (lyapunovUpperConst_pos hP).le
  have hρA : P.ρA ≠ 0 := hP.ρA_ne_zero
  calc
    stateLyapunov ζ
        = lyapunovUpperConst P * (P.ρA * (‖ζ.v₁‖ ^ 2 + ‖ζ.v₂‖ ^ 2) +
            P.EI * (‖secondDerivLp 0 P.ℓ 2 ζ.w₁.1‖ ^ 2 +
              ‖secondDerivLp 0 P.ℓ 2 ζ.w₂.1‖ ^ 2)) := by
          rw [stateLyapunov_eq]; dsimp [lyapunovUpperConst]; field_simp [hρA]
    _ ≤ lyapunovUpperConst P * ‖ζ‖ ^ 2 := hmul

/-- `stateLyapunov` is Fréchet differentiable everywhere on `X` with derivative
`stateLyapunovFDeriv P hP ξ`. -/
theorem hasFDerivAt_stateLyapunov {P : SatelliteParams} (hP : P.IsPhysical)
    (ξ : SatelliteState P hP) :
    HasFDerivAt (stateLyapunov (P := P) (hP := hP)) (stateLyapunovFDeriv P hP ξ) ξ := by
  rw [hasFDerivAt_iff_tendsto]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ : SatelliteState P hP ↦ (0 : ℝ))
    (h := fun η ↦ lyapunovUpperConst P * ‖η - ξ‖)
    tendsto_const_nhds ?_ (fun η ↦ by positivity) (fun η ↦ ?_)
  · have hcont : Continuous (fun η : SatelliteState P hP ↦ lyapunovUpperConst P * ‖η - ξ‖) :=
      continuous_const.mul (continuous_id.sub continuous_const).norm
    simpa using hcont.tendsto ξ
  · rw [stateLyapunov_sub_sub_fderiv, Real.norm_of_nonneg (stateLyapunov_nonneg _)]
    calc
      ‖η - ξ‖⁻¹ * stateLyapunov (η - ξ)
          ≤ ‖η - ξ‖⁻¹ * (lyapunovUpperConst P * ‖η - ξ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (stateLyapunov_le_lyapunovUpperConst_mul_norm_sq_self hP (η - ξ))
              (inv_nonneg.mpr (norm_nonneg _))
      _ = lyapunovUpperConst P * (‖η - ξ‖⁻¹ * ‖η - ξ‖ ^ 2) := by ring
      _ ≤ lyapunovUpperConst P * ‖η - ξ‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (lyapunovUpperConst_pos hP).le
            by_cases h0 : ‖η - ξ‖ = 0
            · simp [h0]
            · rw [sq, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]

/-- Along `d ∈ D(F)`, `V'(d)(F d) = -ν₁ γ₁² - ν₂ γ₂² - ν₃ γ₃²` (`\eqref{eq:dotE_ctrl}`). -/
theorem stateLyapunovFDeriv_closedLoopOp_eq {P : SatelliteParams} (hP : P.IsPhysical)
    (G : FeedbackGains) (d : DomainFElement P hP) :
    stateLyapunovFDeriv P hP d.toState (closedLoopOp P G hP d) =
      -G.ν₁ * (gamma1 P hP.ℓ_pos (Wkp.value 2 d.v₂.1)) ^ 2 -
        G.ν₂ * (gamma2 P hP.ℓ_pos (Wkp.value 2 d.v₁.1)) ^ 2 -
        G.ν₃ * (gamma3 hP.ℓ_pos (cantileverToClampedH2L hP.ℓ_pos d.w₁).1
          (cantileverToClampedH2L hP.ℓ_pos d.w₂).1
          (Wkp.value 2 d.v₁.1) (Wkp.value 2 d.v₂.1)) ^ 2 := by
  have heq : stateLyapunovFDeriv P hP d.toState (closedLoopOp P G hP d) =
      beamLyapunovDeriv P hP.ℓ_pos d.omega
        (eulerSysRHS P d.omega d.q d.q4
          (feedbackControl P G hP.ℓ_pos
            (cantileverToClampedH2L hP.ℓ_pos d.w₁).1
            (cantileverToClampedH2L hP.ℓ_pos d.w₂).1
            (Wkp.value 2 d.v₁.1) (Wkp.value 2 d.v₂.1) d.omega d.q d.q4))
        d.w₁ d.w₂ d.v₁ d.v₂ (Wkp.value 2 d.v₁.1) (Wkp.value 2 d.v₂.1) := by
    rw [stateLyapunovFDeriv_apply, beamLyapunovDeriv_def,
      DomainFElement.toState_v₁, DomainFElement.toState_v₂,
      DomainFElement.toState_w₁, DomainFElement.toState_w₂,
      closedLoopOp_w₁, closedLoopOp_w₂,
      closedLoopOp_v₁_eq_truncatedBeamAccRHS₁, closedLoopOp_v₂_eq_truncatedBeamAccRHS₂]
  rw [heq, closedLoop_beamLyapunovDeriv_eq hP G hP.ℓ_pos d.omega d.q d.q4 d.w₁ d.w₂ d.v₁ d.v₂
    rfl rfl]

/-- **Dissipation inequality on `D(F)` (`V'(d)(F d) ≤ 0`):** holds for all `d ∈ D(F)` whenever
`P.IsPhysical` and `G.IsPositive`. -/
theorem stateLyapunovFDeriv_closedLoopOp_nonpos {P : SatelliteParams} (hP : P.IsPhysical)
    {G : FeedbackGains} (hG : G.IsPositive) (d : DomainFElement P hP) :
    stateLyapunovFDeriv P hP d.toState (closedLoopOp P G hP d) ≤ 0 := by
  rw [stateLyapunovFDeriv_closedLoopOp_eq hP G d]
  have h1 : 0 ≤ G.ν₁ * (gamma1 P hP.ℓ_pos (Wkp.value 2 d.v₂.1)) ^ 2 :=
    mul_nonneg hG.ν₁_pos.le (sq_nonneg _)
  have h2 : 0 ≤ G.ν₂ * (gamma2 P hP.ℓ_pos (Wkp.value 2 d.v₁.1)) ^ 2 :=
    mul_nonneg hG.ν₂_pos.le (sq_nonneg _)
  have h3 : 0 ≤ G.ν₃ * (gamma3 hP.ℓ_pos (cantileverToClampedH2L hP.ℓ_pos d.w₁).1
      (cantileverToClampedH2L hP.ℓ_pos d.w₂).1
      (Wkp.value 2 d.v₁.1) (Wkp.value 2 d.v₂.1)) ^ 2 :=
    mul_nonneg hG.ν₃_pos.le (sq_nonneg _)
  linarith

/-! ### 4. Main Result: Theorem 1 (Partial Stability of the Orbital Equilibrium `ξ̂`) -/

private lemma stateLyapunovFDeriv_domain_nonpos {P : SatelliteParams} (hP : P.IsPhysical)
    {G : FeedbackGains} (hG : G.IsPositive)
    (u : {ξ : SatelliteState P hP | InDomainF ξ}) :
    stateLyapunovFDeriv P hP u.1 (closedLoopVectorField P G hP u.1) ≤ 0 := by
  obtain ⟨d, hd⟩ := (inDomainF_iff u.1).mp u.2
  rw [← hd, closedLoopVectorField_toState]
  exact stateLyapunovFDeriv_closedLoopOp_nonpos hP hG d

/-- **Theorem 1 (`arXiv:2311.09691v1`, Section 5 — classical trajectories):**
for any physical satellite parameters `P` and positive feedback gains `G` (`ν₁, ν₂, ν₃ > 0`), the
orbital equilibrium `ξ̂ = equilibriumState P hP` of `ξ̇ = F ξ` is partially stable with respect to
`y(ξ) = ‖w₁‖_{H^2} + ‖w₂‖_{H^2} + ‖v₁‖_{L^2} + ‖v₂‖_{L^2}` along all classical forward
trajectories in `D(F)`. -/
theorem theorem_1_classical {P : SatelliteParams} (hP : P.IsPhysical)
    {G : FeedbackGains} (hG : G.IsPositive) :
    ODE.IsClassicallyPartiallyStable {ξ : SatelliteState P hP | InDomainF ξ}
      (fun u : {ξ : SatelliteState P hP | InDomainF ξ} ↦
        closedLoopVectorField P G hP u.1)
      (equilibriumState P hP) partialOutputFunctional :=
  ODE.isClassicallyPartiallyStable_of_quadratic_lyapunov
    (lyapunovLowerConst_pos hP) (lyapunovUpperConst_pos hP)
    (lyapunovLowerConst_mul_partialOutputFunctional_sq_le hP)
    (stateLyapunov_le_lyapunovUpperConst_mul_norm_sq hP)
    (fun u ↦ hasFDerivAt_stateLyapunov hP u.1)
    (stateLyapunovFDeriv_domain_nonpos hP hG)

/-- Quantitative classical trajectory formulation of **Theorem 1**: with explicit Movchan--Zuyev
radius `δ(ε) = √(α₁ / α₂) ε > 0`, every global classical forward trajectory `ξ` of `ξ̇ = F ξ`
satisfying `‖ξ 0 - ξ̂‖_X < δ(ε)` obeys `y(ξ(t)) < ε` for all `t ≥ 0`. -/
theorem theorem_1_closedLoopClassical {P : SatelliteParams} (hP : P.IsPhysical)
    {G : FeedbackGains} (hG : G.IsPositive) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ξ : ℝ → SatelliteState P hP,
      IsClosedLoopClassicalTrajectory P G hP (Ici 0) ξ →
      ‖ξ 0 - equilibriumState P hP‖ < δ →
      ∀ t ∈ Ici (0 : ℝ), partialOutputFunctional (ξ t) < ε := by
  obtain ⟨δ, hδ, hstab⟩ := theorem_1_classical hP hG ε hε
  exact ⟨δ, hδ, fun ξ hξ h0 t ht ↦ hstab ξ hξ.toODEClassicalTrajectory h0 t ht⟩

/-- **Theorem 1 (`arXiv:2311.09691v1`, Section 5 — generalized trajectories):**
partial stability of `ξ̂` with respect to `y(ξ)` along all generalized forward trajectories
(pointwise limits on `[0, +∞)` of classical trajectories in `D(F)`). -/
theorem theorem_1_generalized {P : SatelliteParams} (hP : P.IsPhysical)
    {G : FeedbackGains} (hG : G.IsPositive) :
    ODE.IsGeneralizedPartiallyStable {ξ : SatelliteState P hP | InDomainF ξ}
      (fun u : {ξ : SatelliteState P hP | InDomainF ξ} ↦
        closedLoopVectorField P G hP u.1)
      (equilibriumState P hP) partialOutputFunctional :=
  ODE.isGeneralizedPartiallyStable_of_quadratic_lyapunov
    (lyapunovLowerConst_pos hP) (lyapunovUpperConst_pos hP)
    (lyapunovLowerConst_mul_partialOutputFunctional_sq_le hP)
    (stateLyapunov_le_lyapunovUpperConst_mul_norm_sq hP)
    (continuous_stateLyapunov hP)
    (fun u ↦ hasFDerivAt_stateLyapunov hP u.1)
    (stateLyapunovFDeriv_domain_nonpos hP hG)

/-- **Theorem 1 (`arXiv:2311.09691v1`, Section 5 — Assumption A1 evolution semiflow):**
given any global evolution semiflow `S` generated by `(D(F), F)` on `X` (Assumption A1), the
orbital equilibrium `ξ̂` is stable with respect to `y(ξ)`. -/
theorem theorem_1_semiflow {P : SatelliteParams} (hP : P.IsPhysical)
    {G : FeedbackGains} (hG : G.IsPositive)
    {S : ℝ → SatelliteState P hP → SatelliteState P hP}
    (hS : ODE.IsGlobalEvolutionSemiflow {ξ : SatelliteState P hP | InDomainF ξ}
      (fun u : {ξ : SatelliteState P hP | InDomainF ξ} ↦
        closedLoopVectorField P G hP u.1) S) :
    ODE.IsSemiflowPartiallyStable S (equilibriumState P hP) partialOutputFunctional :=
  ODE.isSemiflowPartiallyStable_of_quadratic_lyapunov hS (dense_inDomainF P hP)
    (lyapunovLowerConst_pos hP) (lyapunovUpperConst_pos hP)
    (lyapunovLowerConst_mul_partialOutputFunctional_sq_le hP)
    (stateLyapunov_le_lyapunovUpperConst_mul_norm_sq hP)
    (continuous_stateLyapunov hP)
    (fun u ↦ hasFDerivAt_stateLyapunov hP u.1)
    (stateLyapunovFDeriv_domain_nonpos hP hG)

/-- **Theorem 1 (`arXiv:2311.09691v1`, Section 5 — packaged under Assumption A1):**
if Assumption A1 (`IsClosedLoopWellPosed P G hP`) holds for positive feedback gains `G`, then
there exists a global evolution semiflow `S` of `ξ̇ = F ξ` on `X` for which `ξ̂` is stable with
respect to `y(ξ)`. -/
theorem theorem_1_of_wellPosed {P : SatelliteParams} (hP : P.IsPhysical)
    {G : FeedbackGains} (hG : G.IsPositive)
    (hA1 : IsClosedLoopWellPosed P G hP) :
    ∃ S : ℝ → SatelliteState P hP → SatelliteState P hP,
      ODE.IsGlobalEvolutionSemiflow {ξ : SatelliteState P hP | InDomainF ξ}
        (fun u : {ξ : SatelliteState P hP | InDomainF ξ} ↦
          closedLoopVectorField P G hP u.1) S ∧
      ODE.IsSemiflowPartiallyStable S (equilibriumState P hP) partialOutputFunctional := by
  obtain ⟨S, hS⟩ := hA1
  exact ⟨S, hS, theorem_1_semiflow hP hG hS⟩

/-! ### 5. Intended-domain joint non-vacuity witness and errata counterexamples -/

/-- Joint non-vacuity theorem on a concrete triaxial satellite (`sampleSatelliteParams`) with
positive feedback gains (`sampleFeedbackGains`) and a non-equilibrium uniform-load quartic
cantilever beam deflection `w₁ ∈ H^4_cant(0, ℓ)` (`Sobolev.exists_cantilever_quartic`), confirming
that `D(F)` is non-trivially inhabited away from `ξ̂`, `0 < y(ξ)`, `0 < V(ξ)`, `F(ξ̂) = 0`, and
all hypotheses of Theorem 1 hold simultaneously. -/
theorem joint_nonvacuity_witness :
    ∃ d : DomainFElement sampleSatelliteParams isPhysical_sampleSatelliteParams.1,
      d.toState ≠ equilibriumState sampleSatelliteParams isPhysical_sampleSatelliteParams.1 ∧
      0 < partialOutputFunctional d.toState ∧
      0 < stateLyapunov d.toState ∧
      closedLoopOp sampleSatelliteParams sampleFeedbackGains
        isPhysical_sampleSatelliteParams.1
        (equilibriumDomainF sampleSatelliteParams isPhysical_sampleSatelliteParams.1) = 0 ∧
      ODE.IsClassicallyPartiallyStable
        {ξ : SatelliteState sampleSatelliteParams isPhysical_sampleSatelliteParams.1 |
          InDomainF ξ}
        (fun u ↦ closedLoopVectorField sampleSatelliteParams sampleFeedbackGains
          isPhysical_sampleSatelliteParams.1 u.1)
        (equilibriumState sampleSatelliteParams isPhysical_sampleSatelliteParams.1)
        partialOutputFunctional := by
  let hP₀ : sampleSatelliteParams.IsPhysical := isPhysical_sampleSatelliteParams.1
  obtain ⟨w₁, hw₁_ne, _, _⟩ := exists_cantilever_quartic hP₀.ℓ_pos
  let d : DomainFElement sampleSatelliteParams hP₀ :=
    { w₁ := w₁
      v₁ := 0
      w₂ := 0
      v₂ := 0
      omega := -sampleSatelliteParams.ω₀ • EuclideanSpace.single 0 1
      q := 0
      q4 := 1 }
  have hw₁_val_ne :
      (cantileverToClampedH2L hP₀.ℓ_pos w₁).1 ≠ 0 := by
    intro h0
    apply hw₁_ne
    apply cantileverToClampedH2L_injective hP₀.ℓ_pos
    have hzero : (cantileverToClampedH2L hP₀.ℓ_pos 0).1 =
        (0 : clampedH2Submodule hP₀.ℓ_pos).1 :=
      congrArg Subtype.val (map_zero (cantileverToClampedH2L hP₀.ℓ_pos))
    exact Subtype.ext (h0.trans hzero.symm)
  have hd_ne : d.toState ≠ equilibriumState sampleSatelliteParams hP₀ := by
    intro heq
    apply hw₁_val_ne
    have h1 := congrArg (fun ξ ↦ ξ.w₁.1) heq
    simpa [d, DomainFElement.toState_w₁, equilibriumState_w₁] using h1
  have hy_pos : 0 < partialOutputFunctional d.toState := by
    have hnorm_pos :
        0 < ‖(cantileverToClampedH2L hP₀.ℓ_pos w₁).1‖ :=
      norm_pos_iff.mpr hw₁_val_ne
    dsimp [partialOutputFunctional]
    simp only [d, DomainFElement.toState_w₁, DomainFElement.toState_w₂,
      DomainFElement.toState_v₁, DomainFElement.toState_v₂, Submodule.coe_zero]
    have h2 : 0 ≤ ‖(cantileverToClampedH2L hP₀.ℓ_pos 0).1‖ := norm_nonneg _
    have h3 : 0 ≤ ‖Wkp.value 2
        (0 : Wkp volume ⟨Ioo 0 sampleSatelliteParams.ℓ, isOpen_Ioo⟩ 2 2)‖ := norm_nonneg _
    linarith
  have hV_pos : 0 < stateLyapunov d.toState := by
    have hlow := lyapunovLowerConst_mul_partialOutputFunctional_sq_le hP₀ d.toState
    have hα₁ := lyapunovLowerConst_pos hP₀
    have hsq :
        0 < lyapunovLowerConst sampleSatelliteParams * partialOutputFunctional d.toState ^ 2 :=
      mul_pos hα₁ (sq_pos_of_pos hy_pos)
    linarith
  exact ⟨d, hd_ne, hy_pos, hV_pos,
    closedLoopOp_equilibrium sampleSatelliteParams sampleFeedbackGains hP₀,
    theorem_1_classical hP₀ isPositive_sampleFeedbackGains⟩

/-- Counterexample witnessing Erratum 1 (`arXiv:2311.09691v1`, Section 2, line 182,
`\eqref{eq:ext_forces2}`): for `P = sampleSatelliteParams` (`P.IsPhysical`),
`ω = (1, 1, 0)^T`, `ω̇ = 0`, `w₁ = 1`, `w₂ = 0`, `v₁ = v₂ = 0`, `ζ = 0`, the printed formula
`-(ω̇₃ - ω₁ ω₂) w₁ + ...` evaluates to `1`, whereas the actual second transverse inertial force
per unit mass (`totalInertialForcePerMass_apply_one`) evaluates to `-1`. -/
theorem erratum_ext_forces2_counterexample :
    ∃ (ω ωDot : EuclideanSpace ℝ (Fin 3)) (w₁ w₂ v₁ v₂ ζ : ℝ),
      (-(ωDot 2 - ω 0 * ω 1) * w₁ + (ω 0 ^ 2 + ω 2 ^ 2) * w₂ +
        (ωDot 0 - ω 1 * ω 2) * (ζ + sampleSatelliteParams.ℓ₀) - 2 * ω 2 * v₁) ≠
      totalInertialForcePerMass ω ωDot
        (boomPosVec sampleSatelliteParams w₁ w₂ ζ) (boomVelVec v₁ v₂) 1 := by
  refine ⟨WithLp.toLp 2 ![1, 1, 0], 0, 1, 0, 0, 0, 0, ?_⟩
  rw [totalInertialForcePerMass_apply_one]
  simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one]
  norm_num

/-- Counterexample witnessing Erratum 2 (`arXiv:2311.09691v1`, Section 5, line 350): on
`P = sampleSatelliteParams` (`P.IsPhysical`), for every `α₁ > 0`, choosing `w₁ = w₂ = 0`,
`v₁ = 0`, and a nonzero transverse velocity `v₂ ∈ L^2(0, ℓ)` gives `0 < α₁ y^2(ξ)`, whereas the
duplicate-subscript display `(1 / 2) ∫₀^ℓ (v₁² + v₁² + (E I / (ρ A))((w₁'')² + (w₂'')²)) dζ`
vanishes. -/
theorem erratum_lyapunov_display_counterexample :
    ∀ α₁ : ℝ, 0 < α₁ →
      ∃ ξ : SatelliteState sampleSatelliteParams isPhysical_sampleSatelliteParams.1,
        (1 / 2) * (‖ξ.v₁‖ ^ 2 + ‖ξ.v₁‖ ^ 2 +
          (sampleSatelliteParams.EI / sampleSatelliteParams.ρA) *
            (‖secondDerivLp 0 sampleSatelliteParams.ℓ 2 ξ.w₁.1‖ ^ 2 +
              ‖secondDerivLp 0 sampleSatelliteParams.ℓ 2 ξ.w₂.1‖ ^ 2)) <
        α₁ * partialOutputFunctional ξ ^ 2 := by
  intro α₁ hα₁
  let hP₀ : sampleSatelliteParams.IsPhysical := isPhysical_sampleSatelliteParams.1
  obtain ⟨w₁, hw₁_ne, _, _⟩ := exists_cantilever_quartic hP₀.ℓ_pos
  let v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 sampleSatelliteParams.ℓ)) :=
    clampedH2EquivLp hP₀.ℓ_pos (cantileverToClampedH2L hP₀.ℓ_pos w₁)
  have hv₂_ne : v₂ ≠ 0 := by
    intro h0
    apply hw₁_ne
    apply cantileverToClampedH2L_injective hP₀.ℓ_pos
    apply (clampedH2EquivLp hP₀.ℓ_pos).injective
    have hzero :
        (clampedH2EquivLp hP₀.ℓ_pos) (cantileverToClampedH2L hP₀.ℓ_pos 0) = 0 :=
      (congrArg (clampedH2EquivLp hP₀.ℓ_pos)
        (map_zero (cantileverToClampedH2L hP₀.ℓ_pos))).trans
        (map_zero (clampedH2EquivLp hP₀.ℓ_pos))
    exact h0.trans hzero.symm
  let ξ : SatelliteState sampleSatelliteParams hP₀ :=
    { w₁ := 0
      v₁ := 0
      w₂ := 0
      v₂ := v₂
      omega := -sampleSatelliteParams.ω₀ • EuclideanSpace.single 0 1
      q := 0
      q4 := 1 }
  have hy_pos : 0 < partialOutputFunctional ξ := by
    have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂_ne
    dsimp [partialOutputFunctional, ξ]
    simp only [norm_zero, zero_add]
    exact hv₂_pos
  have hrhs_pos : 0 < α₁ * partialOutputFunctional ξ ^ 2 :=
    mul_pos hα₁ (sq_pos_of_pos hy_pos)
  have hv1 : ξ.v₁ = 0 := rfl
  have hw1 : ξ.w₁.1 = 0 := rfl
  have hsec0 : secondDerivLp 0 sampleSatelliteParams.ℓ 2 0 = 0 :=
    secondDerivLp_zero 0 sampleSatelliteParams.ℓ
  have hlhs_zero :
      (1 / 2) * (‖ξ.v₁‖ ^ 2 + ‖ξ.v₁‖ ^ 2 +
        (sampleSatelliteParams.EI / sampleSatelliteParams.ρA) *
          (‖secondDerivLp 0 sampleSatelliteParams.ℓ 2 ξ.w₁.1‖ ^ 2 +
            ‖secondDerivLp 0 sampleSatelliteParams.ℓ 2 ξ.w₂.1‖ ^ 2)) = 0 := by
    rw [hv1, hw1, hsec0]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_zero]
  refine ⟨ξ, ?_⟩
  rw [hlhs_zero]
  exact hrhs_pos

end Papers.arxiv_2311_09691
