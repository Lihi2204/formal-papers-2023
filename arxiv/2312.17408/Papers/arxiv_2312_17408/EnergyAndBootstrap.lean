module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Angelopoulos, "Supersonic flow past
   an airfoil", arXiv:2312.17408, https://arxiv.org/abs/2312.17408. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17408.AcousticMetricAndNullFrame
public import Papers.arxiv_2312_17408.AcousticWaveSystem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Renormalized Wave System and Multiplier Energy Identity

Formalization of Section 5 (`Definition`, `supersonic.tex:416-419`) and Section 6 (`\label{eq:Psi}`,
Subsection 6.3, lines 693–755) of Yannis Angelopoulos, *Supersonic flow past an airfoil*
(`arXiv:2312.17408`, `supersonic.tex`):

1. **Renormalized variables around $(0, K)$ and classical lifespan $T^*_U$**
   (`Definition`, lines 416–419; `\eqref{eq:Psi}`, lines 584–609):
   `renormalizePsi`, `unrenormalizePhi`, acoustic metric preservation under $\Phi_2 = \Psi_2 + K$,
   and the classical lifespan `classicalLifespan` $T^*_U$ on $[0, T) \times (-\infty, U]$ with its
   basic API (`classicalLifespan_def`, `le_classicalLifespan`, `classicalLifespan_nonneg`,
   `isC2SolOn_of_lt_classicalLifespan`).
2. **Energy-momentum tensor, multiplier $V$, deformation tensor, and rectangle energy identity**
   (Subsection 6.3, `\eqref{eq:div}`–`\eqref{eq:enestPsi1}`, lines 693–755; lines 549–551):
   `waveEnergyMomentum`, `energyCurrent`, `multiplierV`, derivation of `nullEnergyDensity` and
   the null boundary flux `(1 + μ)(L ψ)^2` from `dynMetric`/`dynInvMetric`, derivation of
   `\eqref{eq:deformation}` from `dynLieDerivV` / `dynDeformationTensor`, pointwise divergence and
   finite-rectangle integral identities (`dynEnergy_divergence_identity`,
   `dynEnergy_rectangle_identity`), coercivity/upper bounds, 1D fundamental-theorem difference bound
   `abs_sub_le_integral_abs_deriv`, characteristic strip energy `dynStripEnergy`, null flux
   `dynNullFlux`, and algebraic absorption step `energy_absorption_closure`.

Near-infinity energy absorption (`dynEnergy_near_infinity_absorption_step`,
`dynEnergy_bootstrap_closure_bound`) and wired bootstrap bounds (`nullBracket_*`,
`omega1True_abs_le`, `omega2True_abs_le`, `riccatiMu_bootstrap_bound`,
`waveNonlinearity*_bootstrap_bound`, `waveNonlinearity2_near_infinity_repaired_bound`) live in
`NearInfinityEnergy.lean` and `BootstrapBounds.lean`.

## Main declarations

- `Papers.arxiv_2312_17408.renormalizePsi`, `unrenormalizePhi`,
  `renormalizePsi_unrenormalizePhi`, `unrenormalizePhi_renormalizePsi`,
  `acousticInvMetric_unrenormalizePhi`, `acousticMetric_unrenormalizePhi`, `classicalLifespan`,
  `classicalLifespan_def`, `le_classicalLifespan`, `classicalLifespan_nonneg`,
  `isC2SolOn_of_lt_classicalLifespan`.
- `Papers.arxiv_2312_17408.waveEnergyMomentum`, `waveEnergyMomentum_symm`, `energyCurrent`,
  `multiplierV`, `multiplierV_eq_XCheck`, `nullEnergyDensity`, `nullEnergyDensity_lower_bound`,
  `nullEnergyDensity_upper_bound`, `deformationContraction`, `abs_deformationContraction_le`,
  `schematicEnergyDensity_ge_three_fourths`, `abs_sub_le_integral_abs_deriv`.
- `Papers.arxiv_2312_17408.dynUnitNormal`, `dynMultiplierV`, `dynMultiplierV_eq_multiplierV`,
  `dynEnergyFluxT_eq_nullEnergyDensity`, `dynEnergyFluxU_eq`, `dynLieDerivV`,
  `dynLieDerivV_eq_lieDeriv`, `dynDeformationTensor`,
  `mu_mul_waveEnergyMomentum_contract_dynDeformationTensor`, `dynEnergy_divergence_identity`,
  `contDiffAt_partialX_two`, `contDiffAt_partialY_two`, `continuousAt_partialX_one`,
  `continuousAt_partialY_one`, `rect_intervalIntegrable_fst`, `rect_intervalIntegrable_snd`,
  `rect_integrableOn_prod`, `rect_intervalIntegrable_outer`, `dynEnergy_rectangle_identity`,
  `dynStripEnergy`, `dynStripEnergy_def`, `dynNullFlux`, `dynNullFlux_def`,
  `energy_absorption_closure`.

## Source correspondence

- Section 5 (`Definition`, lines 416–419): `classicalLifespan`, `classicalLifespan_def`,
  `le_classicalLifespan`, `classicalLifespan_nonneg`, `isC2SolOn_of_lt_classicalLifespan`.
- Section 6 preamble (lines 584–609, `\eqref{eq:Psi}`): `renormalizePsi`, `unrenormalizePhi`,
  `renormalizePsi_unrenormalizePhi`, `unrenormalizePhi_renormalizePsi`,
  `acousticInvMetric_unrenormalizePhi`, `acousticMetric_unrenormalizePhi`.
- Subsection 6.3 (lines 693–755, `\eqref{eq:div}`–`\eqref{eq:enestPsi1}`, and lines 549–551):
  `waveEnergyMomentum`, `waveEnergyMomentum_symm`, `energyCurrent`, `multiplierV`,
  `multiplierV_eq_XCheck`, `dynUnitNormal`, `dynMultiplierV`, `dynMultiplierV_eq_multiplierV`,
  `dynEnergyFluxT_eq_nullEnergyDensity`, `dynEnergyFluxU_eq`, `dynLieDerivV`,
  `dynLieDerivV_eq_lieDeriv`, `dynDeformationTensor`,
  `mu_mul_waveEnergyMomentum_contract_dynDeformationTensor`, `dynEnergy_divergence_identity`,
  `contDiffAt_partialX_two`, `contDiffAt_partialY_two`, `continuousAt_partialX_one`,
  `continuousAt_partialY_one`, `rect_intervalIntegrable_fst`, `rect_intervalIntegrable_snd`,
  `rect_integrableOn_prod`, `rect_intervalIntegrable_outer`, `dynEnergy_rectangle_identity`,
  `dynStripEnergy`, `dynStripEnergy_def`, `dynNullFlux`, `dynNullFlux_def`,
  `energy_absorption_closure`, `nullEnergyDensity`, `nullEnergyDensity_lower_bound`,
  `nullEnergyDensity_upper_bound`, `deformationContraction`, `abs_deformationContraction_le`,
  `schematicEnergyDensity_ge_three_fourths`, `abs_sub_le_integral_abs_deriv`.

## Formalization Notes

- In `supersonic.tex` lines 597–598, $\mathbf{g}^{-1}(\Psi)$ prints `-` instead of `+` on the
  off-diagonal entries (contrary to lines 279–280; see `README.md`, `## Formalization Notes`).
- In `supersonic.tex` line 602, $\mathbf{c}(\Psi) = c(\Psi_1^2 + (\Psi_2 + q_{cr})^2)$ prints
  $q_{cr}$ instead of $K$ (matching $\Phi_2 = \Psi_2 + K$ on line 585) and omits $\sqrt{\cdot}$
  (see `README.md`, `## Formalization Notes`).
- In `supersonic.tex` lines 716, 720, 726, 737, 741, the paper prints $\check{X}$ where
  $X = \mu\check{X}$ is required (`V = (1 + 2\mu)L + 2X`, `Q_\mu(L\psi, X\psi)`; see
  `README.md`, `## Formalization Notes`).
- In `supersonic.tex` line 737, `\eqref{eq:enestPsi1}` drops the cross term
  $2\mu(L\Psi)(X\Psi)$ on the left-hand side without reducing the diagonal coefficients from
  $\frac{1}{2}(1 + 2\mu)\mu(L\Psi)^2 + 2(X\Psi)^2$ to $\frac{1}{2}\mu(L\Psi)^2 + (X\Psi)^2$
  (repaired in `nullEnergyDensity_lower_bound`; see `ErrataCounterexamples.lean` and `README.md`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2312_17408

open Filter MeasureTheory Set

/-! ### 1. Renormalized Variables Around $(0, K)$ and Classical Lifespan -/

section RenormalizedSystem

/-- Renormalized perturbation variables $(\Psi_1, \Psi_2) = (\Phi_1, \Phi_2 - K)$ around the
constant asymptotic supersonic state $(0, K)$ (`\eqref{eq:Psi}`, line 585). -/
def renormalizePsi (K Φ₁ Φ₂ : ℝ) : ℝ × ℝ :=
  (Φ₁, Φ₂ - K)

/-- Inverse renormalization $(\Phi_1, \Phi_2) = (\Psi_1, \Psi_2 + K)$. -/
def unrenormalizePhi (K Ψ₁ Ψ₂ : ℝ) : ℝ × ℝ :=
  (Ψ₁, Ψ₂ + K)

@[simp, grind =]
theorem renormalizePsi_unrenormalizePhi (K Ψ₁ Ψ₂ : ℝ) :
    renormalizePsi K (unrenormalizePhi K Ψ₁ Ψ₂).1 (unrenormalizePhi K Ψ₁ Ψ₂).2 = (Ψ₁, Ψ₂) := by
  simp [renormalizePsi, unrenormalizePhi]

@[simp, grind =]
theorem unrenormalizePhi_renormalizePsi (K Φ₁ Φ₂ : ℝ) :
    unrenormalizePhi K (renormalizePsi K Φ₁ Φ₂).1 (renormalizePsi K Φ₁ Φ₂).2 = (Φ₁, Φ₂) := by
  simp [renormalizePsi, unrenormalizePhi]

/-- Under $\Phi = (\Psi_1, \Psi_2 + K)$, the inverse acoustic metric $g^{-1}(\Phi)$ evaluates at
$(\Psi_1, \Psi_2 + K)$ (`\eqref{eq:Psi}`, lines 595–599; note that `supersonic.tex` lines 597–598
print `-` instead of `+` on the off-diagonal entries; see `README.md`). -/
theorem acousticInvMetric_unrenormalizePhi (c K Ψ₁ Ψ₂ : ℝ) :
    acousticInvMetric c (unrenormalizePhi K Ψ₁ Ψ₂).1 (unrenormalizePhi K Ψ₁ Ψ₂).2 =
      acousticInvMetric c Ψ₁ (Ψ₂ + K) := rfl

/-- Under $\Phi = (\Psi_1, \Psi_2 + K)$, the renormalized metric $\mathbf{g}(\Psi)$ equals
$g(\Phi)$. -/
theorem acousticMetric_unrenormalizePhi (c K Ψ₁ Ψ₂ : ℝ) :
    acousticMetric c (unrenormalizePhi K Ψ₁ Ψ₂).1 (unrenormalizePhi K Ψ₁ Ψ₂).2 =
      acousticMetric c Ψ₁ (Ψ₂ + K) := rfl

/-- Classical lifespan $T^*_U$ of a solution on $\mathcal{R}_{T, U} = [0, T) \times (-\infty, U]$
(Section 5, `Definition`, `supersonic.tex` lines 416–419): the supremum of all $T > 0$ such
that the solution remains $C^2 \times C^2$ on $[0, T) \times (-\infty, U]$. -/
def classicalLifespan (isC2SolOn : ℝ → ℝ → Prop) (U : ℝ) : ℝ :=
  sSup {T : ℝ | 0 < T ∧ ∀ t ∈ Set.Ico 0 T, isC2SolOn t U}

theorem classicalLifespan_def (isC2SolOn : ℝ → ℝ → Prop) (U : ℝ) :
    classicalLifespan isC2SolOn U =
      sSup {T : ℝ | 0 < T ∧ ∀ t ∈ Set.Ico 0 T, isC2SolOn t U} := rfl

/-- Lower bound on `classicalLifespan`: if $T > 0$ and the solution remains $C^2$ up to time $T$
on $(-\infty, U]$ (with the lifespan set bounded above), then $T \le T^*_U$. -/
theorem le_classicalLifespan {isC2SolOn : ℝ → ℝ → Prop} {U T : ℝ}
    (hBdd : BddAbove {T' : ℝ | 0 < T' ∧ ∀ t ∈ Set.Ico 0 T', isC2SolOn t U})
    (hT : 0 < T) (hsol : ∀ t ∈ Set.Ico 0 T, isC2SolOn t U) :
    T ≤ classicalLifespan isC2SolOn U :=
  le_csSup hBdd ⟨hT, hsol⟩

/-- Nonnegativity $0 \le T^*_U$ of the classical lifespan. -/
@[simp]
theorem classicalLifespan_nonneg (isC2SolOn : ℝ → ℝ → Prop) (U : ℝ) :
    0 ≤ classicalLifespan isC2SolOn U :=
  Real.sSup_nonneg fun _ hT ↦ hT.1.le

/-- Any time $t \in [0, T^*_U)$ lies inside a $C^2$ existence strip $[0, T) \times (-\infty, U]$
and hence satisfies `isC2SolOn t U`. -/
theorem isC2SolOn_of_lt_classicalLifespan {isC2SolOn : ℝ → ℝ → Prop} {U t : ℝ}
    (ht0 : 0 ≤ t) (ht : t < classicalLifespan isC2SolOn U) :
    isC2SolOn t U := by
  have hne : {T : ℝ | 0 < T ∧ ∀ s ∈ Set.Ico 0 T, isC2SolOn s U}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hzero : classicalLifespan isC2SolOn U = 0 := by
      rw [classicalLifespan_def, hempty, Real.sSup_empty]
    linarith
  obtain ⟨T, hT, htT⟩ := exists_lt_of_lt_csSup hne ht
  exact hT.2 t ⟨ht0, htT⟩

end RenormalizedSystem

/-! ### 2. Wave Energy-Momentum Tensor, Multiplier $V$, and Coercivity Bounds -/

section EnergyEstimates

/-- Wave energy-momentum tensor
$\mathbb{T}_{\alpha\beta}[\psi] = \partial_\alpha\psi\,\partial_\beta\psi -
\frac{1}{2} g_{\alpha\beta} g^{\sigma\tau} \partial_\sigma\psi\,\partial_\tau\psi$
(line 694). -/
def waveEnergyMomentum (g gInv : Matrix (Fin 2) (Fin 2) ℝ) (dψ : Fin 2 → ℝ)
    (α β : Fin 2) : ℝ :=
  dψ α * dψ β -
    (1 / 2) * g α β * (∑ σ : Fin 2, ∑ τ : Fin 2, gInv σ τ * dψ σ * dψ τ)

/-- Symmetry $\mathbb{T}_{\alpha\beta}[\psi] = \mathbb{T}_{\beta\alpha}[\psi]$ when $g$ is
symmetric. -/
theorem waveEnergyMomentum_symm {g gInv : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : g.transpose = g) (dψ : Fin 2 → ℝ) (α β : Fin 2) :
    waveEnergyMomentum g gInv dψ α β = waveEnergyMomentum g gInv dψ β α := by
  dsimp only [waveEnergyMomentum]
  have hgab : g α β = g β α := by
    have h := congrFun (congrFun hg β) α
    simpa using h
  rw [hgab]
  ring

/-- Energy current $\mathbb{J}^V_\alpha[\psi] = \mathbb{T}_{\alpha\beta}[\psi] V^\beta$
associated to a multiplier vector field $V$ (line 698). -/
def energyCurrent (g gInv : Matrix (Fin 2) (Fin 2) ℝ) (dψ V : Fin 2 → ℝ)
    (α : Fin 2) : ℝ :=
  ∑ β : Fin 2, waveEnergyMomentum g gInv dψ α β * V β

/-- Multiplier vector field $V = (1 + \mu) L + \underline{\check{L}}$ used in the energy
identity `\eqref{eq:enest}` (line 716). -/
def multiplierV (μ : ℝ) (L LBarCheck : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (1 + μ) • L + LBarCheck

/-- Algebraic identity $V = (1 + \mu) L + \underline{\check{L}} = (1 + 2\mu) L + 2\mu \check{X}$
when $\underline{\check{L}} = \mu \underline{L}$ and $\check{X} = \frac{\underline{L} - L}{2}$
(line 716). -/
theorem multiplierV_eq_XCheck (μ : ℝ) (L LBar : Fin 2 → ℝ) :
    multiplierV μ L (nullLBarCheck μ LBar) =
      (1 + 2 * μ) • L + (2 * μ) • radialXCheck LBar L := by
  ext i
  rw [nullLBarCheck_def, radialXCheck_def]
  dsimp only [multiplierV]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- Null-frame boundary energy density quadratic form on $\Sigma_T$:
$$Q_\mu(L\psi, X\psi) = \frac{1}{2}(1 + 2\mu)\mu (L\psi)^2 +
2\mu (L\psi)(X\psi) + 2 (X\psi)^2$$
(`\eqref{eq:enest}`, line 720, where `supersonic.tex` prints $\check{X}$ in place of
$X = \mu\check{X}$; see `README.md`). -/
def nullEnergyDensity (μ Lψ Xψ : ℝ) : ℝ :=
  (1 / 2) * (1 + 2 * μ) * μ * Lψ ^ 2 + 2 * μ * Lψ * Xψ + 2 * Xψ ^ 2

/-- **Exact sum-of-squares coercivity lower bound** for `nullEnergyDensity` (repaired from
`\eqref{eq:enestPsi1}`, line 737; see `README.md`): for every $\mu, L\psi, X\psi \in \mathbb{R}$,
$\frac{1}{2}\mu (L\psi)^2 + (X\psi)^2 \le \mathrm{nullEnergyDensity}(\mu, L\psi, X\psi)$, with
remainder equal to the exact square $(\mu L\psi + X\psi)^2 \ge 0$. -/
theorem nullEnergyDensity_lower_bound (μ Lψ Xψ : ℝ) :
    (1 / 2) * μ * Lψ ^ 2 + Xψ ^ 2 ≤ nullEnergyDensity μ Lψ Xψ := by
  dsimp only [nullEnergyDensity]
  have hsq : 0 ≤ (μ * Lψ + Xψ) ^ 2 := sq_nonneg _
  linarith

/-- **Upper Cauchy-Schwarz bound** for `nullEnergyDensity` (`\eqref{eq:enestPsi1}`, line 737,
with $X\psi$ replacing the printed $\check{X}\psi$): for every $\mu \ge 0$ and
$L\psi, X\psi \in \mathbb{R}$,
$$\mathrm{nullEnergyDensity}(\mu, L\psi, X\psi) \le
2(1 + 2\mu)\mu (L\psi)^2 + 4(X\psi)^2.$$ -/
theorem nullEnergyDensity_upper_bound {μ : ℝ} (hμ : 0 ≤ μ) (Lψ Xψ : ℝ) :
    nullEnergyDensity μ Lψ Xψ ≤
      2 * (1 + 2 * μ) * μ * Lψ ^ 2 + 4 * Xψ ^ 2 := by
  dsimp only [nullEnergyDensity]
  have hcs : 2 * μ * Lψ * Xψ ≤ μ ^ 2 * Lψ ^ 2 + Xψ ^ 2 := by
    have hsq : 0 ≤ (μ * Lψ - Xψ) ^ 2 := sq_nonneg _
    linarith
  have hμ2 : μ ^ 2 * Lψ ^ 2 ≤ (3 / 2) * (1 + 2 * μ) * μ * Lψ ^ 2 := by
    have h1 : μ ^ 2 ≤ (3 / 2) * (1 + 2 * μ) * μ := by nlinarith [sq_nonneg μ]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg Lψ)
  linarith [sq_nonneg Xψ]

/-- Spacetime bulk deformation contraction $\mu \mathbb{T}_{\alpha\beta}[\psi]\pi_V^{\alpha\beta} =
(L\psi)^2 \bigl(-\frac{1}{2}(L\mu) + \mu(\check{X}\mu)\bigr)$ (`\eqref{eq:deformation}`,
line 731). -/
def deformationContraction (μ Lμ XCheckμ Lψ : ℝ) : ℝ :=
  Lψ ^ 2 * (-(1 / 2) * Lμ + μ * XCheckμ)

/-- Pointwise bound on `deformationContraction` used to absorb bulk error terms $I$ and $III$
(line 747):
$|\mu \mathbb{T}_{\alpha\beta}[\psi]\pi_V^{\alpha\beta}| \le
(|L\mu| + |\mu| |\check{X}\mu|) (L\psi)^2$. -/
theorem abs_deformationContraction_le (μ Lμ XCheckμ Lψ : ℝ) :
    |deformationContraction μ Lμ XCheckμ Lψ| ≤
      (|Lμ| + |μ| * |XCheckμ|) * Lψ ^ 2 := by
  dsimp only [deformationContraction]
  rw [abs_mul, abs_of_nonneg (sq_nonneg Lψ), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg Lψ)
  calc |-(1 / 2) * Lμ + μ * XCheckμ|
      ≤ |-(1 / 2) * Lμ| + |μ * XCheckμ| := abs_add_le _ _
    _ = (1 / 2) * |Lμ| + |μ| * |XCheckμ| := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul]
    _ ≤ |Lμ| + |μ| * |XCheckμ| := by linarith [abs_nonneg Lμ]

/-- Pointwise coercivity of the integrand $(1+\mu)\mu(L\psi)^2 + \mu(L\psi)(X\psi) +
(X\psi)^2 \ge \frac{3}{4}(X\psi)^2$ for $\mu \ge 0$ (lines 549–551, where `supersonic.tex`
prints $\check{X}\psi$). -/
theorem schematicEnergyDensity_ge_three_fourths {μ : ℝ} (hμ : 0 ≤ μ) (Lψ Xψ : ℝ) :
    (3 / 4) * Xψ ^ 2 ≤
      (1 + μ) * μ * Lψ ^ 2 + μ * Lψ * Xψ + Xψ ^ 2 := by
  have hsq : 0 ≤ (μ * Lψ + (1 / 2) * Xψ) ^ 2 := sq_nonneg _
  have hμ2 : 0 ≤ μ * Lψ ^ 2 := mul_nonneg hμ (sq_nonneg Lψ)
  linarith

/-- **1D fundamental-theorem pointwise difference bound** on $[a, b]$:
if $\psi$ has derivative $\psi'$ on $[a, b]$ with $\psi'$ interval integrable, then
$|\psi(b) - \psi(a)| \le \int_a^b |\psi'(s)|\,ds$. -/
theorem abs_sub_le_integral_abs_deriv {ψ ψ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Icc a b, HasDerivAt ψ (ψ' x) x)
    (hint : IntervalIntegrable ψ' volume a b) :
    |ψ b - ψ a| ≤ ∫ s in a..b, |ψ' s| := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by rwa [uIcc_of_le hab]) hint
  rw [← hftc]
  exact intervalIntegral.abs_integral_le_integral_abs hab

end EnergyEstimates

/-! ### 3. Exact Flux, Deformation Tensor, and Divergence / Rectangle Energy Identities -/

section DynamicalEnergyIdentity

private lemma dynMetric_eq (μ : ℝ) : dynMetric μ = mat2 0 (-μ) (-μ) (μ ^ 2) := rfl

private lemma dynInvMetric_eq (μ : ℝ) :
    dynInvMetric μ = mat2 (-1) (-(1 / μ)) (-(1 / μ)) 0 := rfl

/-- Future-directed unit normal $n_{\Sigma_t}^\alpha = -g_{\mathrm{dyn}}^{\alpha 0} = (1, 1/\mu)$
to constant-$t$ hypersurfaces $\Sigma_t$ in dynamical coordinates $(t, u)$ (`\eqref{eq:div}`,
line 708). -/
def dynUnitNormal (μ : ℝ) : Fin 2 → ℝ :=
  fun α ↦ if α = 0 then 1 else 1 / μ

/-- Multiplier vector field $V = (1 + 2\mu)\partial_t + 2\partial_u$ in dynamical coordinates
$(t, u)$ (`\eqref{eq:enest}`, line 716). -/
def dynMultiplierV (μ : ℝ) : Fin 2 → ℝ :=
  fun α ↦ if α = 0 then 1 + 2 * μ else 2

/-- In dynamical coordinates where $L = (1, 0)$ and $\underline{\check{L}} = (\mu, 2)$,
`dynMultiplierV μ` equals `multiplierV μ L LBarCheck`. -/
theorem dynMultiplierV_eq_multiplierV (μ : ℝ) :
    dynMultiplierV μ =
      multiplierV μ (fun i ↦ if i = 0 then 1 else 0) (fun i ↦ if i = 0 then μ else 2) := by
  ext i; fin_cases i <;> simp [dynMultiplierV, multiplierV]; ring

/-- **Derivation of the $\Sigma_t$ boundary energy density** (`\eqref{eq:div}` to
`\eqref{eq:enest}`, lines 708–720): for $\mu \ne 0$, the flux
$\mu\,\mathbb{J}^V_\alpha[\psi]\,n_{\Sigma_t}^\alpha$ computed from `waveEnergyMomentum`,
`energyCurrent`, `dynMetric`, and `dynInvMetric` equals `nullEnergyDensity μ (dψ 0) (dψ 1)`. -/
theorem dynEnergyFluxT_eq_nullEnergyDensity {μ : ℝ} (hμ : μ ≠ 0) (dψ : Fin 2 → ℝ) :
    μ * ∑ α : Fin 2,
      energyCurrent (dynMetric μ) (dynInvMetric μ) dψ (dynMultiplierV μ) α * dynUnitNormal μ α =
      nullEnergyDensity μ (dψ 0) (dψ 1) := by
  rw [dynMetric_eq, dynInvMetric_eq]
  simp only [Fin.sum_univ_two, energyCurrent, waveEnergyMomentum, dynMultiplierV, dynUnitNormal,
    nullEnergyDensity, mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one,
    Fin.reduceEq, ↓reduceIte]
  field_simp [hμ]; ring

/-- **Derivation of the $\mathcal{N}_u$ null boundary flux** (`\eqref{eq:div}` to
`\eqref{eq:enest}`, lines 708–720): for $\mu \ne 0$, the null-hypersurface flux
$\mathbb{J}^V_\alpha[\psi]\,L^\alpha$ equals $(1 + \mu)(L\psi)^2$. -/
theorem dynEnergyFluxU_eq {μ : ℝ} (hμ : μ ≠ 0) (dψ : Fin 2 → ℝ) :
    ∑ α : Fin 2,
      energyCurrent (dynMetric μ) (dynInvMetric μ) dψ (dynMultiplierV μ) α *
        (fun i : Fin 2 ↦ if i = 0 then 1 else 0) α =
      (1 + μ) * dψ 0 ^ 2 := by
  rw [dynMetric_eq, dynInvMetric_eq]
  simp only [Fin.sum_univ_two, energyCurrent, waveEnergyMomentum, dynMultiplierV,
    mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one, Fin.reduceEq, ↓reduceIte]
  field_simp [hμ]; ring

/-- Exact Lie derivative $(\mathcal{L}_V g_{\mathrm{dyn}})_{\alpha\beta} =
V^\gamma\partial_\gamma (g_{\mathrm{dyn}})_{\alpha\beta} +
(g_{\mathrm{dyn}})_{\gamma\beta}\partial_\alpha V^\gamma +
(g_{\mathrm{dyn}})_{\alpha\gamma}\partial_\beta V^\gamma$ of `dynMetric μ` along
$V = (1 + 2\mu, 2)$ in dynamical coordinates $(t, u)$, with $L\mu = \partial_t\mu$ and
$X\mu = \partial_u\mu$. -/
def dynLieDerivV (μ Lμ Xμ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 (-(1 + 4 * μ) * Lμ - 2 * Xμ) (-(1 + 4 * μ) * Lμ - 2 * Xμ) (2 * μ * (1 + 2 * μ) * Lμ)

/-- Entrywise verification that `dynLieDerivV μ Lμ Xμ` equals the coordinate Lie derivative
$V^\gamma\partial_\gamma g_{\alpha\beta} + g_{\gamma\beta}\partial_\alpha V^\gamma +
g_{\alpha\gamma}\partial_\beta V^\gamma$ for $g = \mathrm{dynMetric}\,\mu$ and
$V = \mathrm{dynMultiplierV}\,\mu$. -/
theorem dynLieDerivV_eq_lieDeriv (μ Lμ Xμ : ℝ) (α β : Fin 2) :
    let dg : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun γ ↦
      if γ = 0 then mat2 0 (-Lμ) (-Lμ) (2 * μ * Lμ) else mat2 0 (-Xμ) (-Xμ) (2 * μ * Xμ)
    let dV : Fin 2 → Fin 2 → ℝ := fun a c ↦
      if c = 0 then (if a = 0 then 2 * Lμ else 2 * Xμ) else 0
    dynLieDerivV μ Lμ Xμ α β =
      (∑ γ : Fin 2, dynMultiplierV μ γ * dg γ α β) +
      (∑ γ : Fin 2, dynMetric μ γ β * dV α γ) +
      (∑ γ : Fin 2, dynMetric μ α γ * dV β γ) := by
  dsimp only; rw [dynMetric_eq]
  fin_cases α <;> fin_cases β <;>
    simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, dynLieDerivV, dynMultiplierV,
      mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one, Fin.reduceEq, ↓reduceIte] <;>
    ring

/-- Contravariant deformation tensor
$\pi_V^{\alpha\beta} = \frac{1}{2} g_{\mathrm{dyn}}^{\alpha\sigma}
(\mathcal{L}_V g_{\mathrm{dyn}})_{\sigma\tau} g_{\mathrm{dyn}}^{\tau\beta}$
for the multiplier $V = (1 + 2\mu, 2)$ in dynamical coordinates $(t, u)$ (line 703). -/
def dynDeformationTensor (μ Lμ Xμ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (dynInvMetric μ * dynLieDerivV μ Lμ Xμ * dynInvMetric μ)

/-- **Exact derivation of `\eqref{eq:deformation}`** (line 731): for $\mu \ne 0$, contracting
`waveEnergyMomentum` against `dynDeformationTensor` yields
$\mu\,\mathbb{T}_{\alpha\beta}[\psi]\,\pi_V^{\alpha\beta} =
-\mathrm{deformationContraction}\,\mu\,(L\mu)\,(X\mu / \mu)\,(L\psi)$. -/
theorem mu_mul_waveEnergyMomentum_contract_dynDeformationTensor {μ : ℝ} (hμ : μ ≠ 0)
    (Lμ Xμ : ℝ) (dψ : Fin 2 → ℝ) :
    μ * ∑ α : Fin 2, ∑ β : Fin 2,
      waveEnergyMomentum (dynMetric μ) (dynInvMetric μ) dψ α β *
        dynDeformationTensor μ Lμ Xμ α β =
      -deformationContraction μ Lμ (Xμ / μ) (dψ 0) := by
  dsimp only [dynDeformationTensor]; rw [dynMetric_eq, dynInvMetric_eq]
  simp only [Fin.sum_univ_two, waveEnergyMomentum, dynLieDerivV, deformationContraction,
    Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, mat2_zero_zero, mat2_zero_one,
    mat2_one_zero, mat2_one_one]
  field_simp [hμ]; ring

/-- **Exact pointwise multiplier divergence identity** (differential form of `\eqref{eq:div}` /
`\eqref{eq:enest}`, lines 706–732): for $\mu$ differentiable at $p = (t, u)$ with $\mu(p) \ne 0$
and $C^2$ function $\psi$ at $p$,
$$\partial_t\bigl(Q_\mu(L\psi, X\psi)\bigr) + \partial_u\bigl((1 + \mu)(L\psi)^2\bigr) =
-\mu(\Box_g\psi)\bigl((1 + 2\mu)L\psi + 2X\psi\bigr) +
(L\psi)^2\Bigl(-\frac{1}{2}L\mu + X\mu\Bigr).$$ -/
theorem dynEnergy_divergence_identity {μ ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hμne : μ p ≠ 0) (hμ : DifferentiableAt ℝ μ p) (hψ : ContDiffAt ℝ 2 ψ p) :
    partialX (fun q ↦ nullEnergyDensity (μ q) (dynL ψ q) (dynX ψ q)) p +
      partialY (fun q ↦ (1 + μ q) * dynL ψ q ^ 2) p =
      -μ p * dynWaveOp μ ψ p * ((1 + 2 * μ p) * dynL ψ p + 2 * dynX ψ p) +
        deformationContraction (μ p) (dynL μ p) (dynX μ p / μ p) (dynL ψ p) := by
  have hdμx := hasDerivAt_partialX_of_differentiableAt hμ
  have hdμy := hasDerivAt_partialY_of_differentiableAt hμ
  have hdLx := hasDerivAt_partialX_x hψ
  have hdLy := hasDerivAt_partialX_y hψ
  have hdXx := hasDerivAt_partialY_x hψ
  have hE1 : HasDerivAt
      (fun t ↦ (1 / 2) * (1 + 2 * μ (t, p.2)) * μ (t, p.2) * partialX ψ (t, p.2) ^ 2) _ p.1 :=
    ((((hdμx.const_mul 2).const_add 1).const_mul (1 / 2 : ℝ)).mul hdμx).mul (hdLx.pow 2)
  have hE2 : HasDerivAt
      (fun t ↦ 2 * μ (t, p.2) * partialX ψ (t, p.2) * partialY ψ (t, p.2)) _ p.1 :=
    ((hdμx.const_mul 2).mul hdLx).mul hdXx
  have hE3 : HasDerivAt (fun t ↦ 2 * partialY ψ (t, p.2) ^ 2) _ p.1 := (hdXx.pow 2).const_mul 2
  have hE : HasDerivAt
      (fun t ↦ nullEnergyDensity (μ (t, p.2)) (dynL ψ (t, p.2)) (dynX ψ (t, p.2))) _ p.1 :=
    (hE1.add hE2).add hE3
  have hF : HasDerivAt (fun u ↦ (1 + μ (p.1, u)) * dynL ψ (p.1, u) ^ 2)
      (partialY μ p * partialX ψ p ^ 2 + 2 * (1 + μ p) * partialX ψ p * partialYX ψ p) p.2 :=
    ((hdμy.const_add 1).mul (hdLy.pow 2)).congr_deriv (by simp only [Pi.pow_apply]; ring)
  have hneg_wave : -μ p * dynWaveOp μ ψ p = dynLBarCheck μ (dynL ψ) p + dynL μ p * dynL ψ p := by
    rw [neg_mul, (mu_mul_dynWaveOp_eq_neg_dynL_dynLBarCheck hμne hμ hψ).2, neg_neg]
  rw [partialX_def (fun q ↦ nullEnergyDensity (μ q) (dynL ψ q) (dynX ψ q)), hE.deriv,
    partialY_def (fun q ↦ (1 + μ q) * dynL ψ q ^ 2), hF.deriv, hneg_wave]
  change _ = (μ p * partialXX ψ p + 2 * partialYX ψ p + partialX μ p * partialX ψ p) *
      ((1 + 2 * μ p) * partialX ψ p + 2 * partialY ψ p) +
    partialX ψ p ^ 2 * (-(1 / 2) * partialX μ p + μ p * (partialY μ p / μ p))
  simp only [Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [show partialYX ψ p = partialXY ψ p from partialYX_eq_partialXY hψ]; field_simp [hμne]; ring

/-- First-order differentiability of `partialX f` at `p` for $C^2$ `f`. -/
theorem contDiffAt_partialX_two {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    ContDiffAt ℝ 1 (partialX f) p :=
  (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt).comp p
    (hf.fderiv_right (m := 1) (by norm_num))).congr_of_eventuallyEq <| by
    filter_upwards [hf.eventually (by simp)] with q hq
    simpa [partialX_def, Function.comp_def] using
      ((hq.differentiableAt (by norm_num)).hasFDerivAt.comp q.1
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)).hasDerivAt.deriv

/-- First-order differentiability of `partialY f` at `p` for $C^2$ `f`. -/
theorem contDiffAt_partialY_two {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    ContDiffAt ℝ 1 (partialY f) p :=
  (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt).comp p
    (hf.fderiv_right (m := 1) (by norm_num))).congr_of_eventuallyEq <| by
    filter_upwards [hf.eventually (by simp)] with q hq
    simpa [partialY_def, Function.comp_def] using
      ((hq.differentiableAt (by norm_num)).hasFDerivAt.comp q.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).hasDerivAt.deriv

/-- Continuity of `partialX f` at `p` for $C^1$ `f`. -/
theorem continuousAt_partialX_one {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 1 f p) :
    ContinuousAt (partialX f) p :=
  (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.continuousAt).comp
    (hf.fderiv_right (m := 0) (by norm_num)).continuousAt).congr <| by
    filter_upwards [hf.eventually (by simp)] with q hq
    simpa [partialX_def, Function.comp_def] using
      ((hq.differentiableAt one_ne_zero).hasFDerivAt.comp q.1
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)).hasDerivAt.deriv.symm

/-- Continuity of `partialY f` at `p` for $C^1$ `f`. -/
theorem continuousAt_partialY_one {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 1 f p) :
    ContinuousAt (partialY f) p :=
  (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.continuousAt).comp
    (hf.fderiv_right (m := 0) (by norm_num)).continuousAt).congr <| by
    filter_upwards [hf.eventually (by simp)] with q hq
    simpa [partialY_def, Function.comp_def] using
      ((hq.differentiableAt one_ne_zero).hasFDerivAt.comp q.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).hasDerivAt.deriv.symm

/-- Horizontal slice interval integrability for continuous functions on `[a, b] × [c, d]`. -/
theorem rect_intervalIntegrable_fst {g : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) {u : ℝ} (hu : u ∈ Icc c d) :
    IntervalIntegrable (fun t ↦ g (t, u)) volume a b :=
  (uIcc_of_le hab ▸ hg.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ ht ↦ ⟨ht, hu⟩).intervalIntegrable

/-- Vertical slice interval integrability for continuous functions on `[a, b] × [c, d]`. -/
theorem rect_intervalIntegrable_snd {g : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hcd : c ≤ d) (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) {t : ℝ} (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun u ↦ g (t, u)) volume c d :=
  (uIcc_of_le hcd ▸ hg.comp (continuousOn_const.prodMk continuousOn_id)
    fun _ hu ↦ ⟨ht, hu⟩).intervalIntegrable

/-- Product integrability on `uIoc a b ×ˢ uIoc c d` from continuity on `[a, b] × [c, d]`. -/
theorem rect_integrableOn_prod {g : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) :
    IntegrableOn g (uIoc a b ×ˢ uIoc c d) := by
  rw [uIoc_of_le hab, uIoc_of_le hcd]
  exact (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- Outer interval integrability of the horizontal integral on `[a, b] × [c, d]`. -/
theorem rect_intervalIntegrable_outer {g : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hg : IntegrableOn g (uIoc a b ×ˢ uIoc c d)) :
    IntervalIntegrable (fun u ↦ ∫ t in a..b, g (t, u)) volume c d := by
  have hprod : Integrable g ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rwa [uIoc_of_le hab, uIoc_of_le hcd, IntegrableOn, Measure.volume_eq_prod,
      ← Measure.prod_restrict] at hg
  rw [show (fun u ↦ ∫ t in a..b, g (t, u)) = fun u ↦ ∫ t in Ioc a b, g (t, u) from
    funext fun _ ↦ intervalIntegral.integral_of_le hab,
    intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
  exact hprod.integral_prod_right

/-- **Finite-rectangle multiplier energy identity** (`\eqref{eq:enest}`, lines 718–722):
integrating `dynEnergy_divergence_identity` over $[0, T] \times [U_1, U_0]$ for $C^1$ nonvanishing
$\mu$ and $C^2$ function $\psi$ yields the exact balance between boundary fluxes on $\Sigma_T$,
$\Sigma_0$, $\mathcal{N}_{U_0}$, $\mathcal{N}_{U_1}$ and the bulk spacetime integral of the wave
source and deformation contraction. -/
theorem dynEnergy_rectangle_identity {μ ψ : ℝ × ℝ → ℝ} {T U₁ U₀ : ℝ}
    (hT : 0 ≤ T) (hU : U₁ ≤ U₀)
    (hμne : ∀ p ∈ Icc 0 T ×ˢ Icc U₁ U₀, μ p ≠ 0)
    (hμ : ∀ p ∈ Icc 0 T ×ˢ Icc U₁ U₀, ContDiffAt ℝ 1 μ p)
    (hψ : ∀ p ∈ Icc 0 T ×ˢ Icc U₁ U₀, ContDiffAt ℝ 2 ψ p) :
    (∫ u in U₁..U₀, nullEnergyDensity (μ (T, u)) (dynL ψ (T, u)) (dynX ψ (T, u))) +
      (∫ t in (0 : ℝ)..T, (1 + μ (t, U₀)) * dynL ψ (t, U₀) ^ 2) =
    (∫ u in U₁..U₀, nullEnergyDensity (μ (0, u)) (dynL ψ (0, u)) (dynX ψ (0, u))) +
      (∫ t in (0 : ℝ)..T, (1 + μ (t, U₁)) * dynL ψ (t, U₁) ^ 2) +
      ∫ u in U₁..U₀, ∫ t in (0 : ℝ)..T,
        (-μ (t, u) * dynWaveOp μ ψ (t, u) *
            ((1 + 2 * μ (t, u)) * dynL ψ (t, u) + 2 * dynX ψ (t, u)) +
          deformationContraction (μ (t, u)) (dynL μ (t, u)) (dynX μ (t, u) / μ (t, u))
            (dynL ψ (t, u))) := by
  let R : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc U₁ U₀
  let E : ℝ × ℝ → ℝ := fun q ↦ nullEnergyDensity (μ q) (dynL ψ q) (dynX ψ q)
  let F : ℝ × ℝ → ℝ := fun q ↦ (1 + μ q) * dynL ψ q ^ 2
  let S : ℝ × ℝ → ℝ := fun q ↦
    -μ q * dynWaveOp μ ψ q * ((1 + 2 * μ q) * dynL ψ q + 2 * dynX ψ q) +
      deformationContraction (μ q) (dynL μ q) (dynX μ q / μ q) (dynL ψ q)
  have hE_c1 : ∀ p ∈ R, ContDiffAt ℝ 1 E p := fun p hp ↦ by
    have := hμ p hp
    have : ContDiffAt ℝ 1 (dynL ψ) p := contDiffAt_partialX_two (hψ p hp)
    have : ContDiffAt ℝ 1 (dynX ψ) p := contDiffAt_partialY_two (hψ p hp)
    dsimp only [E, nullEnergyDensity]; fun_prop
  have hF_c1 : ∀ p ∈ R, ContDiffAt ℝ 1 F p := fun p hp ↦ by
    have := hμ p hp
    have : ContDiffAt ℝ 1 (dynL ψ) p := contDiffAt_partialX_two (hψ p hp)
    dsimp only [F]; fun_prop
  have hE_cont : ContinuousOn E R := fun p hp ↦ (hE_c1 p hp).continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn F R := fun p hp ↦ (hF_c1 p hp).continuousAt.continuousWithinAt
  have hdE_cont : ContinuousOn (partialX E) R :=
    fun p hp ↦ (continuousAt_partialX_one (hE_c1 p hp)).continuousWithinAt
  have hdF_cont : ContinuousOn (partialY F) R :=
    fun p hp ↦ (continuousAt_partialY_one (hF_c1 p hp)).continuousWithinAt
  have hftc_E : ∀ u ∈ Icc U₁ U₀, ∫ t in (0 : ℝ)..T, partialX E (t, u) = E (T, u) - E (0, u) :=
    fun u hu ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ E (t, u))
      (fun t ht ↦ hasDerivAt_partialX_of_differentiableAt
        ((hE_c1 (t, u) ⟨uIcc_of_le hT ▸ ht, hu⟩).differentiableAt one_ne_zero))
      (rect_intervalIntegrable_fst hT hdE_cont hu)
  have hftc_F : ∀ t ∈ Icc 0 T, ∫ u in U₁..U₀, partialY F (t, u) = F (t, U₀) - F (t, U₁) :=
    fun t ht ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ F (t, u))
      (fun u hu ↦ hasDerivAt_partialY_of_differentiableAt
        ((hF_c1 (t, u) ⟨ht, uIcc_of_le hU ▸ hu⟩).differentiableAt one_ne_zero))
      (rect_intervalIntegrable_snd hU hdF_cont ht)
  have hdF_int_R := rect_integrableOn_prod hT hU hdF_cont
  have hdF_u_int := rect_intervalIntegrable_outer hT hU hdF_int_R
  have h_outer :
      (∫ u in U₁..U₀, ∫ t in (0 : ℝ)..T, S (t, u)) =
        ((∫ u in U₁..U₀, E (T, u)) - ∫ u in U₁..U₀, E (0, u)) +
          ((∫ t in (0 : ℝ)..T, F (t, U₀)) - ∫ t in (0 : ℝ)..T, F (t, U₁)) := by
    have h1 : (∫ u in U₁..U₀, ∫ t in (0 : ℝ)..T, S (t, u)) =
        ∫ u in U₁..U₀, ((E (T, u) - E (0, u)) + ∫ t in (0 : ℝ)..T, partialY F (t, u)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hU] at hu
      rw [intervalIntegral.integral_congr fun t ht ↦
            (dynEnergy_divergence_identity (hμne (t, u) ⟨uIcc_of_le hT ▸ ht, hu⟩)
              ((hμ (t, u) ⟨uIcc_of_le hT ▸ ht, hu⟩).differentiableAt one_ne_zero)
              (hψ (t, u) ⟨uIcc_of_le hT ▸ ht, hu⟩)).symm,
        intervalIntegral.integral_add (rect_intervalIntegrable_fst hT hdE_cont hu)
          (rect_intervalIntegrable_fst hT hdF_cont hu),
        hftc_E u hu]
    have hET := rect_intervalIntegrable_snd hU hE_cont (right_mem_Icc.mpr hT)
    have hE0 := rect_intervalIntegrable_snd hU hE_cont (left_mem_Icc.mpr hT)
    rw [h1, intervalIntegral.integral_add (hET.sub hE0) hdF_u_int,
      intervalIntegral.integral_sub hET hE0,
      ← MeasureTheory.intervalIntegral_intervalIntegral_swap (F := fun t u ↦ partialY F (t, u))
        hdF_int_R,
      intervalIntegral.integral_congr fun t ht ↦ hftc_F t (uIcc_of_le hT ▸ ht),
      intervalIntegral.integral_sub (rect_intervalIntegrable_fst hT hF_cont (right_mem_Icc.mpr hU))
        (rect_intervalIntegrable_fst hT hF_cont (left_mem_Icc.mpr hU))]
  change (∫ u in U₁..U₀, E (T, u)) + (∫ t in (0 : ℝ)..T, F (t, U₀)) =
    (∫ u in U₁..U₀, E (0, u)) + (∫ t in (0 : ℝ)..T, F (t, U₁)) +
      ∫ u in U₁..U₀, ∫ t in (0 : ℝ)..T, S (t, u)
  linarith

/-- Coercive null-frame energy of $(\Psi_1, \Psi_2)$ on the characteristic slice
$\{t\} \times [U_1, U_0]$ (`supersonic.tex` line 737, via `nullEnergyDensity_lower_bound`). -/
def dynStripEnergy (μ Ψ₁ Ψ₂ : ℝ × ℝ → ℝ) (U₁ U₀ t : ℝ) : ℝ :=
  ∫ u in U₁..U₀,
    ((1 / 2) * μ (t, u) * dynL Ψ₁ (t, u) ^ 2 + dynX Ψ₁ (t, u) ^ 2 +
      ((1 / 2) * μ (t, u) * dynL Ψ₂ (t, u) ^ 2 + dynX Ψ₂ (t, u) ^ 2))

theorem dynStripEnergy_def (μ Ψ₁ Ψ₂ : ℝ × ℝ → ℝ) (U₁ U₀ t : ℝ) :
    dynStripEnergy μ Ψ₁ Ψ₂ U₁ U₀ t =
      ∫ u in U₁..U₀,
        ((1 / 2) * μ (t, u) * dynL Ψ₁ (t, u) ^ 2 + dynX Ψ₁ (t, u) ^ 2 +
          ((1 / 2) * μ (t, u) * dynL Ψ₂ (t, u) ^ 2 + dynX Ψ₂ (t, u) ^ 2)) := rfl

/-- Null-hypersurface energy flux of $(\Psi_1, \Psi_2)$ along $[0, T] \times \{u\}$
(`supersonic.tex` line 737). -/
def dynNullFlux (μ Ψ₁ Ψ₂ : ℝ × ℝ → ℝ) (T u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (1 + μ (t, u)) * (dynL Ψ₁ (t, u) ^ 2 + dynL Ψ₂ (t, u) ^ 2)

theorem dynNullFlux_def (μ Ψ₁ Ψ₂ : ℝ × ℝ → ℝ) (T u : ℝ) :
    dynNullFlux μ Ψ₁ Ψ₂ T u =
      ∫ t in (0 : ℝ)..T, (1 + μ (t, u)) * (dynL Ψ₁ (t, u) ^ 2 + dynL Ψ₂ (t, u) ^ 2) := rfl

/-- Pure algebraic bootstrap closure step: if $0 \le E$, $E \le E_0 + F + \alpha E$, and
$\alpha \le 1 / 2$, then $E \le 2 E_0 + 2 F$. -/
theorem energy_absorption_closure {E E₀ F α : ℝ}
    (hE : 0 ≤ E) (hineq : E ≤ E₀ + F + α * E) (hα : α ≤ 1 / 2) :
    E ≤ 2 * E₀ + 2 * F := by
  have hhalf : α * E ≤ (1 / 2) * E := mul_le_mul_of_nonneg_right hα hE
  linarith

end DynamicalEnergyIdentity

end Papers.arxiv_2312_17408
