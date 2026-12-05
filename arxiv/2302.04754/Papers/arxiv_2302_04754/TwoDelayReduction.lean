module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhargav R. Karamched, Christopher E. Miles,
   "Stochastic switching of delayed feedback suppresses oscillations in genetic regulatory
   systems", arXiv:2302.04754 (v2), https://arxiv.org/abs/2302.04754v2, DOI:
   https://doi.org/10.1098/rsif.2023.0059. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04754.FastSwitching
public import Papers.arxiv_2302_04754.TwoDelayStabilization

/-!
# Two-State Effective Delay Reduction and Non-Reducibility

This module formalizes Section 4 (`main.tex:286-320`) and the non-reducibility conclusion of
Section 5 (`main.tex:354`) of Bhargav R. Karamched and Christopher E. Miles, *"Stochastic switching
of delayed feedback suppresses oscillations in genetic regulatory systems"* (`arXiv:2302.04754v2`),
verified under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2302_04754.twoStateRateMatrix`,
  `Papers.arxiv_2302_04754.twoStateStationary`: rate matrix $\mathbf{A}$ and stationary vector
  $|\phi\rangle = \frac{1}{\alpha + \beta} (\beta, \alpha)^T$ (`main.tex:289-302`).
- `Papers.arxiv_2302_04754.twoStateSmoluchowskiRHS`,
  `Papers.arxiv_2302_04754.effectiveTwoDelayDrift`,
  `Papers.arxiv_2302_04754.IsEffectiveTwoDelaySolution`: two-state Smoluchowski equation for
  $q(x, \pmb{\chi}, t)$ with $\chi_1, \chi_2$ (`main.tex:289-294, 303-307`) and `\eqref{effective}`
  (`main.tex:309-312`).

## Main results

- `Papers.arxiv_2302_04754.isNormalizedStationaryVec_twoStateStationary`,
  `Papers.arxiv_2302_04754.ker_twoStateRateMatrix_eq_span`,
  `Papers.arxiv_2302_04754.twoState_leadingOrder_orthogonalComponent_eq_zero`,
  `Papers.arxiv_2302_04754.twoStateStationary_smul_inv`: kernel, orthogonality, and rescaling
  invariance (`main.tex:169, 214, 289-302`).
- `Papers.arxiv_2302_04754.smoluchowskiEffectiveRHS_twoState_eq`,
  `Papers.arxiv_2302_04754.twoStateSmoluchowskiRHS_eq_effectiveFlux`,
  `Papers.arxiv_2302_04754.exists_isEffectiveTwoDelaySolution_fig4_witness`,
  `Papers.arxiv_2302_04754.not_exists_single_effective_delay`,
  `Papers.arxiv_2302_04754.not_exists_single_effective_delay_hillFunction`: flux reduction
  (`main.tex:289-294, 303-312`), witness, and single-delay non-reducibility
  (`main.tex:74, 92, 283, 313, 354`).
- `Papers.arxiv_2302_04754.effectiveTwoDelayDrift_const_eq_zero_iff_isDNFEquilibrium`,
  `Papers.arxiv_2302_04754.isEffectiveTwoDelaySolution_const_iff_isDNFEquilibrium`,
  `Papers.arxiv_2302_04754.hasDerivAt_effectiveTwoDelayDrift_linearization`: equilibrium
  invariance (`main.tex:316`) and first-order linearization (`main.tex:317-320`).

## Source correspondence

- `main.tex:169, 214, 289-302` ↔ `twoStateRateMatrix`, `twoStateStationary`,
  `isNormalizedStationaryVec_twoStateStationary`, `ker_twoStateRateMatrix_eq_span`,
  `twoState_leadingOrder_orthogonalComponent_eq_zero`, `twoStateStationary_smul_inv`
- `main.tex:289-294, 303-307` ↔ `twoStateSmoluchowskiRHS`, `smoluchowskiEffectiveRHS_twoState_eq`,
  `twoStateSmoluchowskiRHS_eq_effectiveFlux`
- `\eqref{effective}` (`main.tex:74, 92, 283, 309-313, 354`) ↔ `effectiveTwoDelayDrift`,
  `IsEffectiveTwoDelaySolution`, `exists_isEffectiveTwoDelaySolution_fig4_witness`,
  `not_exists_single_effective_delay`, `not_exists_single_effective_delay_hillFunction`
- `main.tex:316-320` ↔ `effectiveTwoDelayDrift_const_eq_zero_iff_isDNFEquilibrium`,
  `isEffectiveTwoDelaySolution_const_iff_isDNFEquilibrium`,
  `hasDerivAt_effectiveTwoDelayDrift_linearization`

## References

- Bhargav R. Karamched and Christopher E. Miles, *Stochastic switching of delayed feedback
  suppresses oscillations in genetic regulatory systems*, `arXiv:2302.04754v2`, *Journal of the
  Royal Society Interface*, 20:20230059, 2023, `https://doi.org/10.1098/rsif.2023.0059`.
-/

public section

namespace Papers.arxiv_2302_04754

open Matrix

/-! ### Section 4: Two-State Switching Matrix, Stationary Kernel, and Effective Delay Equation
(`\eqref{effective}`) -/

/-- The $2 \times 2$ Markov switching rate matrix
$\mathbf{A} = \begin{pmatrix} -\alpha & \beta \\ \alpha & -\beta \end{pmatrix}$ for the two-state
delay process (`main.tex:289-302`). -/
def twoStateRateMatrix (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  switchingRateMatrix (twoStatePropensity α β)

theorem twoStateRateMatrix_def (α β : ℝ) :
    twoStateRateMatrix α β = switchingRateMatrix (twoStatePropensity α β) := by
  rfl

@[simp]
theorem twoStateRateMatrix_zero_zero (α β : ℝ) :
    twoStateRateMatrix α β 0 0 = -α := by
  rw [twoStateRateMatrix_def, switchingRateMatrix_diag]
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  rw [herase, Finset.sum_singleton, twoStatePropensity_zero_one]

@[simp]
theorem twoStateRateMatrix_zero_one (α β : ℝ) :
    twoStateRateMatrix α β 0 1 = β := by
  rw [twoStateRateMatrix_def, switchingRateMatrix_of_ne _ (by decide)]
  exact twoStatePropensity_one_zero α β

@[simp]
theorem twoStateRateMatrix_one_zero (α β : ℝ) :
    twoStateRateMatrix α β 1 0 = α := by
  rw [twoStateRateMatrix_def, switchingRateMatrix_of_ne _ (by decide)]
  exact twoStatePropensity_zero_one α β

@[simp]
theorem twoStateRateMatrix_one_one (α β : ℝ) :
    twoStateRateMatrix α β 1 1 = -β := by
  rw [twoStateRateMatrix_def, switchingRateMatrix_diag]
  have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [herase, Finset.sum_singleton, twoStatePropensity_one_zero]

/-- Stationary kernel vector
$|\phi\rangle = \frac{1}{\alpha + \beta} \begin{pmatrix} \beta \\ \alpha \end{pmatrix}$ of the
two-state switching rate matrix $\mathbf{A}$ (`main.tex:289-302`). -/
noncomputable def twoStateStationary (α β : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then β / (α + β) else α / (α + β)

theorem twoStateStationary_def (α β : ℝ) (i : Fin 2) :
    twoStateStationary α β i = if i = 0 then β / (α + β) else α / (α + β) := by
  rfl

@[simp]
theorem twoStateStationary_zero (α β : ℝ) :
    twoStateStationary α β 0 = β / (α + β) := by
  rw [twoStateStationary_def]
  simp

@[simp]
theorem twoStateStationary_one (α β : ℝ) :
    twoStateStationary α β 1 = α / (α + β) := by
  rw [twoStateStationary_def]
  simp

/-- For $\alpha + \beta \neq 0$, the stationary vector
$|\phi\rangle = \frac{1}{\alpha + \beta} (\beta, \alpha)^T$ satisfies $\mathbf{A} |\phi\rangle = 0$
and $\langle \psi | \phi \rangle = 1$ (`main.tex:289-302`). -/
theorem isNormalizedStationaryVec_twoStateStationary {α β : ℝ} (hαβ : α + β ≠ 0) :
    IsNormalizedStationaryVec (twoStateRateMatrix α β) (twoStateStationary α β) := by
  rw [isNormalizedStationaryVec_iff]
  constructor
  · ext i
    rw [Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i
    · simp only [Fin.zero_eta, twoStateRateMatrix_zero_zero, twoStateStationary_zero,
        twoStateRateMatrix_zero_one, twoStateStationary_one]
      ring
    · simp only [Fin.mk_one, twoStateRateMatrix_one_zero, twoStateStationary_zero,
        twoStateRateMatrix_one_one, twoStateStationary_one]
      ring
  · rw [cokernelOnes_dotProduct, Fin.sum_univ_two, twoStateStationary_zero,
      twoStateStationary_one]
    field_simp [hαβ]
    ring

/-- For $\alpha + \beta \neq 0$, the right kernel of the two-state rate matrix
$\mathbf{A} = \begin{pmatrix} -\alpha & \beta \\ \alpha & -\beta \end{pmatrix}$ is spanned by
$|\phi\rangle = \frac{1}{\alpha + \beta} (\beta, \alpha)^T$ (`main.tex:254, 289-302`). -/
theorem ker_twoStateRateMatrix_eq_span {α β : ℝ} (hαβ : α + β ≠ 0)
    (v : Fin 2 → ℝ) (hv : twoStateRateMatrix α β *ᵥ v = 0) :
    ∃ c : ℝ, v = c • twoStateStationary α β := by
  have hv0 : (twoStateRateMatrix α β *ᵥ v) 0 = 0 := by rw [hv, Pi.zero_apply]
  rw [mulVec, dotProduct, Fin.sum_univ_two, twoStateRateMatrix_zero_zero,
    twoStateRateMatrix_zero_one] at hv0
  refine ⟨v 0 + v 1, ?_⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Pi.smul_apply, twoStateStationary_zero, smul_eq_mul]
    rw [← mul_div_assoc, eq_div_iff hαβ]
    linarith
  · simp only [Fin.mk_one, Pi.smul_apply, twoStateStationary_one, smul_eq_mul]
    rw [← mul_div_assoc, eq_div_iff hαβ]
    linarith

/-- In the two-state system with $\alpha + \beta \neq 0$, any leading-order fluctuation vector
$|w_0\rangle$ satisfying $\mathbf{A} |w_0\rangle = 0$ and $\langle \psi | w_0 \rangle = 0$ vanishes
identically (`main.tex:270, 289-302`). -/
theorem twoState_leadingOrder_orthogonalComponent_eq_zero {α β : ℝ} (hαβ : α + β ≠ 0)
    {w₀ : Fin 2 → ℝ} (hw₀_ker : twoStateRateMatrix α β *ᵥ w₀ = 0)
    (hw₀_orth : cokernelOnes 2 ⬝ᵥ w₀ = 0) :
    w₀ = 0 :=
  leadingOrder_orthogonalComponent_eq_zero
    (isNormalizedStationaryVec_twoStateStationary hαβ)
    (ker_twoStateRateMatrix_eq_span hαβ) hw₀_ker hw₀_orth

/-- Invariance of the two-state stationary vector $|\phi\rangle$ under the fast-switching
propensity rescaling $\alpha \mapsto \alpha / \varepsilon, \beta \mapsto \beta / \varepsilon$
for $\varepsilon \neq 0$ (`main.tex:169, 214, 298-302`). -/
theorem twoStateStationary_smul_inv {α β ε : ℝ} (hε : ε ≠ 0) :
    twoStateStationary (α / ε) (β / ε) = twoStateStationary α β := by
  ext i
  simp only [twoStateStationary_def, ← add_div, div_div_div_cancel_right₀ hε]

/-- Right-hand side of the two-state Smoluchowski equation (`main.tex:289-294, 303-307`) with
certainty-equivalent delayed variables $\chi_1, \chi_2$ (`xDel1`, `xDel2`) and density
$q(x, \pmb{\chi}, t)$:
$-\frac{\beta}{\beta + \alpha}
\frac{\partial}{\partial x}((I - \gamma x - w f(\chi_1)) q(x, \pmb{\chi}, t))
- \frac{\alpha}{\beta + \alpha}
\frac{\partial}{\partial x}((I - \gamma x - w f(\chi_2)) q(x, \pmb{\chi}, t))$. -/
noncomputable def twoStateSmoluchowskiRHS (I γ w K α β : ℝ) (n : ℕ)
    (xDel1 xDel2 : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(β / (β + α)) *
      deriv (fun y : ℝ ↦ dnfDrift I γ w (hillFunction K n) y xDel1 * q y) x -
    (α / (β + α)) *
      deriv (fun y : ℝ ↦ dnfDrift I γ w (hillFunction K n) y xDel2 * q y) x

theorem twoStateSmoluchowskiRHS_def (I γ w K α β : ℝ) (n : ℕ)
    (xDel1 xDel2 : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    twoStateSmoluchowskiRHS I γ w K α β n xDel1 xDel2 q x =
      -(β / (β + α)) *
          deriv (fun y : ℝ ↦ dnfDrift I γ w (hillFunction K n) y xDel1 * q y) x -
        (α / (β + α)) *
          deriv (fun y : ℝ ↦ dnfDrift I γ w (hillFunction K n) y xDel2 * q y) x := by
  rfl

/-- Applying the general leading-order Smoluchowski equation `\eqref{smoluchowski1}`
(`main.tex:273-276`) at $\pmb{\chi} = (\chi_1, \chi_2)$ (`xDel1`, `xDel2`) to the two-state
switching process yields the explicit two-state Smoluchowski equation for $q(x, \pmb{\chi}, t)$
(`main.tex:289-294, 303-307`). -/
theorem smoluchowskiEffectiveRHS_twoState_eq (I γ w K α β : ℝ) (n : ℕ)
    (xDel1 xDel2 : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    smoluchowskiEffectiveRHS I γ w (hillFunction K n)
      (fun i : Fin 2 ↦ if i = 0 then xDel1 else xDel2)
      (twoStateStationary α β) q x =
    twoStateSmoluchowskiRHS I γ w K α β n xDel1 xDel2 q x := by
  rw [smoluchowskiEffectiveRHS_eq_sum, Fin.sum_univ_two, twoStateSmoluchowskiRHS_def]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [twoStateStationary_zero, twoStateStationary_one, ↓reduceIte, h10,
    smoluchowskiFluxOp_apply]
  have hden : α + β = β + α := add_comm α β
  rw [hden]
  ring

/-- Drift of the effective deterministic two-delay differential equation `\eqref{effective}`
(`main.tex:309-312`):
$I - \gamma y_{\mathrm{eff}} - \frac{\beta}{\beta + \alpha} w f(y_{\mathrm{eff}}(t - \tau_1))
- \frac{\alpha}{\beta + \alpha} w f(y_{\mathrm{eff}}(t - \tau_2))$. -/
noncomputable def effectiveTwoDelayDrift (I γ w α β : ℝ) (f : ℝ → ℝ)
    (yNow yDel1 yDel2 : ℝ) : ℝ :=
  I - γ * yNow - (β / (β + α)) * (w * f yDel1) - (α / (β + α)) * (w * f yDel2)

theorem effectiveTwoDelayDrift_def (I γ w α β : ℝ) (f : ℝ → ℝ)
    (yNow yDel1 yDel2 : ℝ) :
    effectiveTwoDelayDrift I γ w α β f yNow yDel1 yDel2 =
      I - γ * yNow - (β / (β + α)) * (w * f yDel1) - (α / (β + α)) * (w * f yDel2) := by
  rfl

@[simp]
theorem effectiveTwoDelayDrift_apply (I γ w α β : ℝ) (f : ℝ → ℝ)
    (yNow yDel1 yDel2 : ℝ) :
    effectiveTwoDelayDrift I γ w α β f yNow yDel1 yDel2 =
      I - γ * yNow - (β / (β + α)) * (w * f yDel1) - (α / (β + α)) * (w * f yDel2) := by
  rw [effectiveTwoDelayDrift_def]

/-- For $\alpha + \beta \neq 0$ and a differentiable density $q(\cdot, \pmb{\chi}, t)$ with
certainty-equivalent delayed variables $\chi_1, \chi_2$ (`xDel1`, `xDel2`), the two-state
Smoluchowski equation (`main.tex:289-294, 303-307`) is the continuity equation
$\frac{\partial q}{\partial t} =
-\frac{\partial}{\partial x}(\mathrm{effectiveTwoDelayDrift} \cdot q)$
governing the mean kinetic equation `\eqref{effective}` (`main.tex:309-312`). -/
theorem twoStateSmoluchowskiRHS_eq_effectiveFlux (I γ w K α β : ℝ) (n : ℕ)
    (xDel1 xDel2 : ℝ) {q : ℝ → ℝ} {x : ℝ} (hαβ : α + β ≠ 0)
    (hq : DifferentiableAt ℝ q x) :
    twoStateSmoluchowskiRHS I γ w K α β n xDel1 xDel2 q x =
      -deriv (fun y : ℝ ↦
        effectiveTwoDelayDrift I γ w α β (hillFunction K n) y xDel1 xDel2 * q y) x := by
  rw [← smoluchowskiEffectiveRHS_twoState_eq]
  have hnorm : cokernelOnes 2 ⬝ᵥ twoStateStationary α β = 1 :=
    (isNormalizedStationaryVec_iff.mp (isNormalizedStationaryVec_twoStateStationary hαβ)).2
  rw [smoluchowskiEffectiveRHS_eq_flux I γ w (hillFunction K n) _ hnorm hq]
  congr 2
  ext y
  rw [Fin.sum_univ_two, effectiveTwoDelayDrift_apply]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [twoStateStationary_zero, twoStateStationary_one, ↓reduceIte, h10]
  have hden : α + β = β + α := add_comm α β
  rw [hden]
  ring

/-- Predicate that $y_{\mathrm{eff}} : \mathbb{R} \to \mathbb{R}$ solves the effective two-delay
differential equation `\eqref{effective}` (`main.tex:309-312`). -/
def IsEffectiveTwoDelaySolution (I γ w α β τ₁ τ₂ : ℝ) (f : ℝ → ℝ)
    (yEff : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt yEff
    (effectiveTwoDelayDrift I γ w α β f (yEff t) (yEff (t - τ₁)) (yEff (t - τ₂))) t

theorem isEffectiveTwoDelaySolution_def (I γ w α β τ₁ τ₂ : ℝ) (f : ℝ → ℝ)
    (yEff : ℝ → ℝ) :
    IsEffectiveTwoDelaySolution I γ w α β τ₁ τ₂ f yEff =
      (∀ t : ℝ, HasDerivAt yEff
        (effectiveTwoDelayDrift I γ w α β f (yEff t) (yEff (t - τ₁)) (yEff (t - τ₂))) t) := by
  rfl

@[simp]
theorem isEffectiveTwoDelaySolution_iff {I γ w α β τ₁ τ₂ : ℝ} {f : ℝ → ℝ}
    {yEff : ℝ → ℝ} :
    IsEffectiveTwoDelaySolution I γ w α β τ₁ τ₂ f yEff ↔
      ∀ t : ℝ, HasDerivAt yEff
        (effectiveTwoDelayDrift I γ w α β f (yEff t) (yEff (t - τ₁)) (yEff (t - τ₂))) t := by
  rw [isEffectiveTwoDelaySolution_def]

private noncomputable def c1Bump (t : ℝ) : ℝ :=
  if |t| < 1 then (1 - t ^ 2) ^ 2 else 0

private theorem c1Bump_zero : c1Bump 0 = 1 := by
  simp [c1Bump]

private theorem c1Bump_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) : c1Bump t = 0 := by
  have hnot : ¬ |t| < 1 := not_lt.mpr ht
  simp [c1Bump, hnot]

private theorem c1Bump_nonneg (t : ℝ) : 0 ≤ c1Bump t := by
  dsimp [c1Bump]
  split_ifs <;> positivity

private theorem c1Bump_le_one (t : ℝ) : c1Bump t ≤ 1 := by
  dsimp [c1Bump]
  split_ifs with h
  · have ht2 : t ^ 2 < 1 := by
      have h1 : |t| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ h (abs_nonneg t) (by decide)
      simpa [sq_abs] using h1
    have h0 : 0 ≤ 1 - t ^ 2 := by linarith
    have hle : 1 - t ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · norm_num

private theorem c1Bump_le_poly (t : ℝ) : c1Bump t ≤ (1 - t ^ 2) ^ 2 := by
  dsimp [c1Bump]
  split_ifs
  · exact le_rfl
  · positivity

private theorem differentiable_c1Bump : Differentiable ℝ c1Bump := by
  intro t
  rcases lt_trichotomy |t| 1 with hlt | heq | hgt
  · have hopen : IsOpen {x : ℝ | |x| < 1} := isOpen_lt continuous_abs continuous_const
    have hmem : {x : ℝ | |x| < 1} ∈ nhds t := hopen.mem_nhds hlt
    have hev : c1Bump =ᶠ[nhds t] fun x : ℝ ↦ (1 - x ^ 2) ^ 2 := by
      filter_upwards [hmem] with x hx
      simp [c1Bump, hx]
    have hdiff : DifferentiableAt ℝ (fun x : ℝ ↦ (1 - x ^ 2) ^ 2) t :=
      ((differentiableAt_const (1 : ℝ)).sub (differentiableAt_id.pow 2)).pow 2
    exact hdiff.congr_of_eventuallyEq hev
  · have hbt : c1Bump t = 0 := c1Bump_eq_zero_of_one_le heq.ge
    have ht2 : t ^ 2 = 1 := by
      have : |t| ^ 2 = 1 := by rw [heq]; norm_num
      simpa [sq_abs] using this
    suffices hderiv : HasDerivAt c1Bump 0 t from hderiv.differentiableAt
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ᶠ h : ℝ in nhdsWithin (0 : ℝ) {0}ᶜ,
        ‖h⁻¹ • (c1Bump (t + h) - c1Bump t)‖ ≤ |h| * (2 * t + h) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh0 : h ≠ 0 := hh
      rw [hbt, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_nonneg (c1Bump_nonneg (t + h))]
      have hpoly : c1Bump (t + h) ≤ h ^ 2 * (2 * t + h) ^ 2 := by
        calc
          c1Bump (t + h) ≤ (1 - (t + h) ^ 2) ^ 2 := c1Bump_le_poly (t + h)
          _ = h ^ 2 * (2 * t + h) ^ 2 := by
            have hsub : 1 - (t + h) ^ 2 = -h * (2 * t + h) := by linarith
            rw [hsub]
            ring
      have hdiv : |h|⁻¹ * c1Bump (t + h) ≤ |h|⁻¹ * (h ^ 2 * (2 * t + h) ^ 2) :=
        mul_le_mul_of_nonneg_left hpoly (inv_nonneg.mpr (abs_nonneg h))
      have hsimp : |h|⁻¹ * (h ^ 2 * (2 * t + h) ^ 2) = |h| * (2 * t + h) ^ 2 := by
        rw [← sq_abs h]
        have habs : |h| ≠ 0 := abs_ne_zero.mpr hh0
        field_simp [habs]
      linarith
    have hlim : Filter.Tendsto (fun h : ℝ ↦ |h| * (2 * t + h) ^ 2)
        (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds 0) := by
      have hcont : Continuous (fun h : ℝ ↦ |h| * (2 * t + h) ^ 2) :=
        continuous_abs.mul ((continuous_const.add continuous_id).pow 2)
      have h0 : Filter.Tendsto (fun h : ℝ ↦ |h| * (2 * t + h) ^ 2) (nhds (0 : ℝ)) (nhds 0) := by
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hbound hlim
  · have hopen : IsOpen {x : ℝ | 1 < |x|} := isOpen_lt continuous_const continuous_abs
    have hmem : {x : ℝ | 1 < |x|} ∈ nhds t := hopen.mem_nhds hgt
    have hev : c1Bump =ᶠ[nhds t] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [hmem] with x hx
      exact c1Bump_eq_zero_of_one_le hx.le
    exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev

/-- The effective two-delay drift `\eqref{effective}` cannot be replaced by any single-delay drift
$I - \gamma y(t) - w f(y(t - \tau_{\mathrm{eff}}))$ even on globally differentiable nonnegative
histories $y : \mathbb{R} \to \mathbb{R}$, when $\alpha > 0$, $\beta > 0$, $w \neq 0$,
$\tau_1 \neq \tau_2$, and $f$ takes at least two distinct values on nonnegative states
(`main.tex:74, 92, 283, 313, 354`). -/
theorem not_exists_single_effective_delay {I γ w α β τ₁ τ₂ : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hw : w ≠ 0) (hτ : τ₁ ≠ τ₂)
    {y₀ y₁ : ℝ} (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁) (hf_ne : f y₀ ≠ f y₁) :
    ¬ ∃ τEff : ℝ, ∀ y : ℝ → ℝ, Differentiable ℝ y → (∀ s : ℝ, 0 ≤ y s) →
      effectiveTwoDelayDrift I γ w α β f (y 0) (y (-τ₁)) (y (-τ₂)) =
        dnfDrift I γ w f (y 0) (y (-τEff)) := by
  rintro ⟨τEff, hEff⟩
  have hαβ : 0 < β + α := add_pos hβ hα
  have hmk : ∀ δ > 0,
      ∃ y : ℝ → ℝ, Differentiable ℝ y ∧ (∀ s : ℝ, 0 ≤ y s) ∧ y (-τ₁) = y₀ ∧
        ∀ τ' : ℝ, δ ≤ |τ₁ - τ'| → y (-τ') = y₁ := by
    intro δ hδ
    refine ⟨fun s ↦ y₁ + (y₀ - y₁) * c1Bump ((s + τ₁) / δ), ?_, ?_, ?_, ?_⟩
    · have hlin : Differentiable ℝ (fun s : ℝ ↦ (s + τ₁) / δ) :=
        (differentiable_id.add (differentiable_const τ₁)).div_const δ
      exact (differentiable_const y₁).add
        ((differentiable_const (y₀ - y₁)).mul (differentiable_c1Bump.comp hlin))
    · intro s
      dsimp only
      have hb0 := c1Bump_nonneg ((s + τ₁) / δ)
      have hb1 := c1Bump_le_one ((s + τ₁) / δ)
      have hconv : y₁ + (y₀ - y₁) * c1Bump ((s + τ₁) / δ) =
          (1 - c1Bump ((s + τ₁) / δ)) * y₁ + c1Bump ((s + τ₁) / δ) * y₀ := by
        ring
      rw [hconv]
      have h1 : 0 ≤ (1 - c1Bump ((s + τ₁) / δ)) * y₁ := mul_nonneg (by linarith) hy₁
      have h2 : 0 ≤ c1Bump ((s + τ₁) / δ) * y₀ := mul_nonneg hb0 hy₀
      linarith
    · simp [c1Bump_zero]
    · intro τ' hτ'
      have hone : 1 ≤ |(-τ' + τ₁) / δ| := by
        rw [abs_div, abs_of_pos hδ, one_le_div hδ]
        have heq : -τ' + τ₁ = τ₁ - τ' := by ring
        rwa [heq]
      simp [c1Bump_eq_zero_of_one_le hone]
  by_cases h1 : τEff = τ₁
  · subst τEff
    have hδ : 0 < |τ₁ - τ₂| := abs_pos.mpr (sub_ne_zero.mpr hτ)
    obtain ⟨y, hy_diff, hy_nonneg, hy_t1, hy_far⟩ := hmk |τ₁ - τ₂| hδ
    have hy_t2 := hy_far τ₂ le_rfl
    have hEq := hEff y hy_diff hy_nonneg
    rw [effectiveTwoDelayDrift_apply, dnfDrift_apply, hy_t1, hy_t2] at hEq
    have hsub : (1 - β / (β + α)) * (w * f y₀) = (α / (β + α)) * (w * f y₁) := by
      linarith
    have hweight : 1 - β / (β + α) = α / (β + α) := by
      field_simp [hαβ.ne']
      ring
    rw [hweight] at hsub
    have hpos_w : α / (β + α) ≠ 0 := (div_pos hα hαβ).ne'
    have hwf := mul_left_cancel₀ hpos_w hsub
    exact hf_ne (mul_left_cancel₀ hw hwf)
  · let δ : ℝ := min |τ₁ - τ₂| |τ₁ - τEff|
    have hδ : 0 < δ :=
      lt_min (abs_pos.mpr (sub_ne_zero.mpr hτ)) (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h1)))
    obtain ⟨y, hy_diff, hy_nonneg, hy_t1, hy_far⟩ := hmk δ hδ
    have hy_t2 := hy_far τ₂ (min_le_left _ _)
    have hy_te := hy_far τEff (min_le_right _ _)
    have hEq := hEff y hy_diff hy_nonneg
    rw [effectiveTwoDelayDrift_apply, dnfDrift_apply, hy_t1, hy_t2, hy_te] at hEq
    have hsub : (β / (β + α)) * (w * f y₀) = (1 - α / (β + α)) * (w * f y₁) := by
      linarith
    have hweight : 1 - α / (β + α) = β / (β + α) := by
      field_simp [hαβ.ne']
      ring
    rw [hweight] at hsub
    have hpos_w : β / (β + α) ≠ 0 := (div_pos hβ hαβ).ne'
    have hwf := mul_left_cancel₀ hpos_w hsub
    exact hf_ne (mul_left_cancel₀ hw hwf)

/-- Concrete specialization of `not_exists_single_effective_delay` to the Hill function
$f(y) = \frac{y^n}{K^n + y^n}$ (`main.tex:74, 92, 110, 283, 309-313, 354`): for $K > 0$, $n \ge 1$,
$\alpha > 0$, $\beta > 0$, $w \neq 0$, and distinct delays $\tau_1 \neq \tau_2$, the effective
two-delay Hill feedback equation `\eqref{effective}` cannot be reduced to a single effective
delay even on globally differentiable nonnegative histories. -/
theorem not_exists_single_effective_delay_hillFunction {I γ w K α β τ₁ τ₂ : ℝ} {n : ℕ}
    (hK : 0 < K) (hn : 1 ≤ n) (hα : 0 < α) (hβ : 0 < β) (hw : w ≠ 0) (hτ : τ₁ ≠ τ₂) :
    ¬ ∃ τEff : ℝ, ∀ y : ℝ → ℝ, Differentiable ℝ y → (∀ s : ℝ, 0 ≤ y s) →
      effectiveTwoDelayDrift I γ w α β (hillFunction K n) (y 0) (y (-τ₁)) (y (-τ₂)) =
        dnfDrift I γ w (hillFunction K n) (y 0) (y (-τEff)) := by
  have hlt := strictMonoOn_hillFunction hK hn (le_refl (0 : ℝ)) hK.le hK
  exact not_exists_single_effective_delay hα hβ hw hτ le_rfl hK.le hlt.ne

/-! ### Subsection 4.1: Equilibrium Invariance and Linearization of `\eqref{effective}` -/

/-- Setting the time derivative to zero in `\eqref{effective}` yields the exact same equilibrium
solution $y^*$ as the single-delay equation `\eqref{equilibrium}` whenever $\alpha + \beta \neq 0$
(`main.tex:316`). -/
theorem effectiveTwoDelayDrift_const_eq_zero_iff_isDNFEquilibrium
    {I γ w α β : ℝ} (hαβ : α + β ≠ 0) (f : ℝ → ℝ) (yStar : ℝ) :
    effectiveTwoDelayDrift I γ w α β f yStar yStar yStar = 0 ↔
      IsDNFEquilibrium I γ w f yStar := by
  rw [effectiveTwoDelayDrift_apply, isDNFEquilibrium_iff]
  have hβa : β + α ≠ 0 := by rwa [add_comm]
  have hsum : β / (β + α) + α / (β + α) = 1 := by
    rw [← add_div, div_self hβa]
  have hcomb : I - γ * yStar - (β / (β + α)) * (w * f yStar) - (α / (β + α)) * (w * f yStar) =
      I - γ * yStar - (β / (β + α) + α / (β + α)) * (w * f yStar) := by
    ring
  rw [hcomb, hsum, one_mul]
  constructor <;> intro h <;> linarith

/-- A constant trajectory $y_{\mathrm{eff}}(t) \equiv y^*$ solves `\eqref{effective}` if and only
if $y^*$ is an equilibrium of the single-delay equation `\eqref{equilibrium}` (`main.tex:316`). -/
theorem isEffectiveTwoDelaySolution_const_iff_isDNFEquilibrium
    {I γ w α β τ₁ τ₂ : ℝ} (hαβ : α + β ≠ 0) (f : ℝ → ℝ) (yStar : ℝ) :
    IsEffectiveTwoDelaySolution I γ w α β τ₁ τ₂ f (fun _ ↦ yStar) ↔
      IsDNFEquilibrium I γ w f yStar := by
  rw [isEffectiveTwoDelaySolution_iff,
    ← effectiveTwoDelayDrift_const_eq_zero_iff_isDNFEquilibrium hαβ]
  constructor
  · intro h
    have h0 := (h 0).unique (hasDerivAt_const (0 : ℝ) yStar)
    exact h0
  · intro h0 t
    rw [h0]
    exact hasDerivAt_const t yStar

/-- First-order linearization of the effective two-delay drift `\eqref{effective}` around an
equilibrium $y^*$ (`main.tex:316-320`). -/
theorem hasDerivAt_effectiveTwoDelayDrift_linearization
    {I γ w α β yStar fp uNow uDel1 uDel2 : ℝ} {f : ℝ → ℝ}
    (hαβ : α + β ≠ 0) (heq : IsDNFEquilibrium I γ w f yStar) (hf : HasDerivAt f fp yStar) :
    effectiveTwoDelayDrift I γ w α β f yStar yStar yStar = 0 ∧
      HasDerivAt
        (fun ε : ℝ ↦ effectiveTwoDelayDrift I γ w α β f
          (yStar + ε * uNow) (yStar + ε * uDel1) (yStar + ε * uDel2))
        (linearizedTwoDelayDrift γ w α β fp uNow uDel1 uDel2) 0 := by
  refine ⟨(effectiveTwoDelayDrift_const_eq_zero_iff_isDNFEquilibrium hαβ f yStar).mpr heq, ?_⟩
  have h0 : HasDerivAt (fun ε : ℝ ↦ yStar + ε * uNow) uNow 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const uNow).const_add yStar
  have h1 : HasDerivAt (fun ε : ℝ ↦ yStar + ε * uDel1) uDel1 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const uDel1).const_add yStar
  have h2 : HasDerivAt (fun ε : ℝ ↦ yStar + ε * uDel2) uDel2 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const uDel2).const_add yStar
  have hf1 : HasDerivAt (fun ε : ℝ ↦ f (yStar + ε * uDel1)) (fp * uDel1) 0 := by
    have hy0 : yStar + (0 : ℝ) * uDel1 = yStar := by ring
    have hf' : HasDerivAt f fp (yStar + (0 : ℝ) * uDel1) := by rw [hy0]; exact hf
    exact hf'.comp (0 : ℝ) h1
  have hf2 : HasDerivAt (fun ε : ℝ ↦ f (yStar + ε * uDel2)) (fp * uDel2) 0 := by
    have hy0 : yStar + (0 : ℝ) * uDel2 = yStar := by ring
    have hf' : HasDerivAt f fp (yStar + (0 : ℝ) * uDel2) := by rw [hy0]; exact hf
    exact hf'.comp (0 : ℝ) h2
  have htotal : HasDerivAt
      (fun ε : ℝ ↦ I - γ * (yStar + ε * uNow) -
        (β / (β + α)) * (w * f (yStar + ε * uDel1)) -
        (α / (β + α)) * (w * f (yStar + ε * uDel2)))
      (0 - γ * uNow - (β / (β + α)) * (w * (fp * uDel1)) -
        (α / (β + α)) * (w * (fp * uDel2))) 0 :=
    HasDerivAt.sub
      (HasDerivAt.sub (HasDerivAt.sub (hasDerivAt_const (0 : ℝ) I) (h0.const_mul γ))
        ((hf1.const_mul w).const_mul (β / (β + α))))
      ((hf2.const_mul w).const_mul (α / (β + α)))
  refine htotal.congr_deriv ?_
  rw [linearizedTwoDelayDrift_def]
  have hden : β + α = α + β := add_comm β α
  rw [hden]
  ring

/-- Non-degenerate positive constant-trajectory witness for `IsEffectiveTwoDelaySolution` at the
Figure 4 parameters ($I = 10, \gamma = 1, w = 19/2, \alpha = \beta = 1, \tau_1 = 1, \tau_2 = 3,
K = 2, n = 4$; `main.tex:309-312, 316, 321-326`). -/
theorem exists_isEffectiveTwoDelaySolution_fig4_witness :
    ∃ yStar : ℝ, 0 < yStar ∧
      IsEffectiveTwoDelaySolution 10 1 (19 / 2) 1 1 1 3 (hillFunction 2 4) (fun _ ↦ yStar) := by
  obtain ⟨yStar, ⟨hy0, heq⟩, _⟩ :=
    existsUnique_isDNFEquilibrium_hillFunction
      (I := 10) (γ := 1) (w := 19 / 2) (K := 2) (n := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hy_ne : yStar ≠ 0 := by
    intro h0
    have heq' := isDNFEquilibrium_iff.mp heq
    rw [h0, mul_zero, zero_add, hillFunction_zero (by decide), mul_zero] at heq'
    norm_num at heq'
  refine ⟨yStar, lt_of_le_of_ne hy0 hy_ne.symm, ?_⟩
  rw [isEffectiveTwoDelaySolution_const_iff_isDNFEquilibrium (by norm_num)]
  exact heq

end Papers.arxiv_2302_04754

end
