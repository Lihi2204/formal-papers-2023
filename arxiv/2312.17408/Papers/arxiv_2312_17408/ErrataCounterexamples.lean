module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Angelopoulos, "Supersonic flow past
   an airfoil", arXiv:2312.17408, https://arxiv.org/abs/2312.17408. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17408.FirstOrderSystem
public import Papers.arxiv_2312_17408.ShockAndSonicBlowup

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Source Discrepancy Counterexamples and Refutations for `arXiv:2312.17408`

Machine-checked counterexamples and refutations on genuine carriers (`airBernoulliEOS`,
`AirfoilProfile`, `parabolicAirfoil`, supersonic potential flows, acoustic metrics, $L^2$ half-line
integrals, and $2 \times 2$ hyperbolic systems) witnessing the mathematical observations in
`Papers/arxiv_2312_17408/README.md` (`## Formalization Notes`):

1. **Steady 2D Euler momentum pressure-gradient sign** (`supersonic.tex`, Section 2,
   `\eqref{eq:euler}`, line 176).
2. **Coordinate frame expansion in terms of $(L, \underline{\check{L}})$** (`supersonic.tex`,
   Section 4.3, line 363 vs. `\eqref{xytotu}`, line 356).
3. **Sonic-line formation rate factor ($2\delta_2$ vs. $4\delta_2$)** (`supersonic.tex`,
   Section 5 `\eqref{vanishing}` line 457 & Section 7.1.2 line 839 vs. line 452 & line 831).
4. **Off-diagonal sign in the acoustic metric $g(\Phi)$** (`supersonic.tex`, Subsection 4.1,
   lines 292–293).
5. **Corner stagnation obstruction on the airfoil boundary** (`supersonic.tex`, Section 3,
   lines 132–139, 228–241): every $C^1$ potential satisfying `SatisfiesAirfoilSlipBC P φ` for a
   smooth concave symmetric airfoil profile $P$ has vanishing gradient $\nabla\varphi(\pm 1, 0) =
   (0, 0)$ at both corners, contradicting supersonic initial data on $\Sigma$; paired with a
   nontrivial $C^\infty$ slip-BC witness on `parabolicAirfoil`.
6. **Half-line Poincaré coercivity refutation** (`supersonic.tex`, lines 549–551): for any
   $U_0, K \in \mathbb{R}$ and $C > 0$, exponential profiles $\Phi_1(u) = e^{\alpha(u - U_0)}$,
   $\Phi_2 \equiv K$, $\mu \equiv 1$ violate the unweighted $L^2((-\infty, U_0])$ Poincaré bound.
7. **Literal $L^2((-\infty, U_c])$ contradiction in `\eqref{data3}` + `\eqref{data4}`**
   (`supersonic.tex`, lines 432–435): any $\Phi_2$ with $|\Phi_2(u)| \ge K - \varepsilon > 0$ on
   $(-\infty, U_c]$ cannot belong to $L^2((-\infty, U_c])$.
8. **Kong `Theorem \ref{thm:kong}` sign condition counterexample** (`supersonic.tex`, lines
   861–872): a globally $C^1$, strictly hyperbolic, genuinely nonlinear $2 \times 2$
   Riemann-invariant system with $\partial_x v_1(0, 0) < 0$ whose jointly $C^1$ solution on
   $[0, \infty) \times \mathbb{R}$ exists for all $t \ge 0$ with $|\partial_x v_1(t, x)| \le 1$
   (no finite-time shock formation because $\partial_{v_1}\lambda_1 < 0$).
9. **Null-frame connection coefficients $\omega_1, \omega_2$ index-contraction counterexample**
   (`supersonic.tex`, Subsection 4.3, `\eqref{def:omega1}` line 377 & `\eqref{def:omega2}` line
   381): on `airBernoulliEOS` at the supersonic state $\Phi = (0, 2)$ with exact null generator
   $L = (1, 3)$, the printed `omega1` and `omega2` disagree with the true Christodoulou–Speck
   coefficients `omega1True` and `omega2True` on explicit derivative vectors $X\Phi = (1, 0)$ and
   $L\Phi = (0, 1)$.
10. **Near-infinity nonlinearity scaling `\eqref{boot:non4}`** (`supersonic.tex`, Subsection 6.2,
    lines 664–667): on `airBernoulliEOS` around the supersonic asymptotic state $(0, K)$ with
    $K = 2$, the smooth quadratic potential
    $\varphi_\varepsilon(x, y) = 2x + \varepsilon(\frac{1}{2}x^2 + \frac{9}{2}y^2)$ solves
    `\eqref{eq:phi}` at $(0, 0)$ with $\Phi(0, 0) = (0, 2)$ and $O(\varepsilon)$ first
    derivatives, yet `waveNonlinearity2 airBernoulliEOS φ_ε (0, 0) = 30 ε^2`, refuting the
    claimed $O(\varepsilon^2 |L\Psi|) = O(\varepsilon^3)$ scaling for every $C > 0$ and
    $0 < \varepsilon < 30 / C$.
11. **Unreduced left-hand side of `\eqref{eq:enestPsi1}`** (`supersonic.tex`, Subsection 6.3,
    line 737): at $\mu = 1, L\psi = 1, X\psi = -1$, `nullEnergyDensity 1 1 (-1) = 3 / 2` lies
    strictly below the unreduced diagonal sum $7 / 2$.
12. **Off-diagonal sign in renormalized $\mathbf{g}^{-1}(\Psi)$** (`supersonic.tex`, Section 6,
    lines 597–598): at $c = 1, K = 2, \Psi_1 = 1 / 2, \Psi_2 = 0$, the printed minus-sign
    off-diagonal matrix has $(0, 1)$ entry $-4 / 3 \ne 4 / 3$ and fails to invert
    `acousticMetric c Ψ₁ (Ψ₂ + K)`.

## Main declarations

- `Papers.arxiv_2312_17408.erratum_euler_momentum_minus_sign_counterexample`
- `Papers.arxiv_2312_17408.erratum_frame_partialY_counterexample`
- `Papers.arxiv_2312_17408.erratum_sonic_time_factor_counterexample`
- `Papers.arxiv_2312_17408.erratum_acousticMetric_offdiag_sign_counterexample`
- `Papers.arxiv_2312_17408.refutation_airfoil_slipBC_supersonic_initial_data`
- `Papers.arxiv_2312_17408.airfoil_slipBC_nontrivial_witness`
- `Papers.arxiv_2312_17408.refutation_halfLine_poincare_coercivity`
- `Papers.arxiv_2312_17408.erratum_data3_data4_L2_contradiction`
- `Papers.arxiv_2312_17408.erratum_kong_sign_condition_counterexample`
- `Papers.arxiv_2312_17408.refutation_thm_kong_sign_omitted`
- `Papers.arxiv_2312_17408.erratum_omega1_omega2_index_counterexample`
- `Papers.arxiv_2312_17408.erratum_boot_non4_scaling_counterexample`
- `Papers.arxiv_2312_17408.erratum_enestPsi1_unreduced_lhs_counterexample`
- `Papers.arxiv_2312_17408.erratum_renormalized_gInv_offdiag_sign_counterexample`

## Source correspondence

Corresponds to `Papers/arxiv_2312_17408/README.md` (`## Formalization Notes`) and
`supersonic.tex` (`arXiv:2312.17408v1`, lines 132–139, 176, 228–241,
292–293, 363, 377, 381, 432–435, 457, 549–551, 597–598, 665, 737, 839, and 861–872).

## Formalization notes

See `Papers/arxiv_2312_17408/README.md` (`## Formalization Notes`). All proofs use standard Lean
axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_17408

/-- **Erratum 1 counterexample (`supersonic.tex`, line 176)**:
on `airBernoulliEOS` ($q_{\mathrm{cr}} = 1$, $q_{\max} = \sqrt{6}$), the $C^\infty$ supersonic
potential $\varphi(x, y) = 2x + \frac{1}{2}x^2 + \frac{9}{2}y^2$ has speed
$q(0, 0) = 2 \in (q_{\mathrm{cr}}, q_{\max})$, Mach number $M(0, 0) > 1$, solves
`steadyPotentialOp airBernoulliEOS φ (0, 0) = 0`, satisfies both steady Euler mass conservation
and `+ (1/ρ) ∂P = 0` momentum conservation at `(0, 0)`, whereas the minus-sign expression
`u₁ ∂_x u₁ + u₂ ∂_y u₁ - (1/ρ) ∂_x P` equals `4 ≠ 0`. -/
theorem erratum_euler_momentum_minus_sign_counterexample :
    let φ : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 + (1 / 2) * p.1 ^ 2 + (9 / 2) * p.2 ^ 2
    let p0 : ℝ × ℝ := (0, 0)
    let u₁ := partialX φ
    let u₂ := partialY φ
    let ρ := airBernoulliEOS.density ∘ potentialSpeed φ
    let P := airBernoulliEOS.pressureOfSpeed ∘ potentialSpeed φ
    ContDiff ℝ ⊤ φ ∧
      potentialSpeed φ p0 = 2 ∧
      potentialSpeed φ p0 ∈ Set.Ioo airBernoulliEOS.qCr airBernoulliEOS.qMax ∧
      1 < machNumber airBernoulliEOS φ p0 ∧
      steadyPotentialOp airBernoulliEOS φ p0 = 0 ∧
      steadyEuler2DMassResidual ρ u₁ u₂ p0 = 0 ∧
      steadyEuler2DMomentumResidual ρ u₁ u₂ P p0 = 0 ∧
      (steadyEuler2DMomentumResidual ρ u₁ u₂ P p0).1 = 0 ∧
      u₁ p0 * partialX u₁ p0 + u₂ p0 * partialY u₁ p0 - (1 / ρ p0) * partialX P p0 = 4 := by
  intro φ p0 u₁ u₂ ρ P
  have hφ : ContDiff ℝ ⊤ φ := by
    have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ 2 * p.1) := contDiff_const.mul contDiff_fst
    have h2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 ^ 2) :=
      contDiff_const.mul (contDiff_fst.pow 2)
    have h3 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (9 / 2 : ℝ) * p.2 ^ 2) :=
      contDiff_const.mul (contDiff_snd.pow 2)
    exact (h1.add h2).add h3
  have hux : ∀ p : ℝ × ℝ, partialX φ p = 2 + p.1 := by
    intro p
    have hd : HasDerivAt (fun x ↦ 2 * x + (1 / 2) * x ^ 2 + (9 / 2) * p.2 ^ 2) (2 + p.1) p.1 := by
      have d1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 p.1 := by
        simpa using (hasDerivAt_id p.1).const_mul 2
      have d2 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) p.1 p.1 := by
        simpa [one_div] using ((hasDerivAt_pow 2 p.1).const_mul (1 / 2 : ℝ))
      exact ((d1.add d2).add_const _).congr_deriv (by ring)
    exact hd.deriv
  have huy : ∀ p : ℝ × ℝ, partialY φ p = 9 * p.2 := by
    intro p
    have hd : HasDerivAt (fun y ↦ 2 * p.1 + (1 / 2) * p.1 ^ 2 + (9 / 2) * y ^ 2) (9 * p.2) p.2 := by
      have d3 : HasDerivAt (fun y : ℝ ↦ (9 / 2 : ℝ) * y ^ 2) (9 * p.2) p.2 :=
        ((hasDerivAt_pow 2 p.2).const_mul (9 / 2 : ℝ)).congr_deriv (by norm_num; ring)
      exact (d3.const_add _).congr_deriv (by ring)
    exact hd.deriv
  have huxx : partialXX φ p0 = 1 := by
    rw [partialXX_def]
    have heq : partialX φ = fun p : ℝ × ℝ ↦ 1 * p.1 + 0 * p.2 + 2 := by
      ext p; rw [hux p]; ring
    have hd : HasDerivAt (fun x : ℝ ↦ 1 * x + 0 * p0.2 + 2) 1 p0.1 := by
      simpa using (((hasDerivAt_id p0.1).const_mul 1).add_const (0 * p0.2)).add_const 2
    rw [heq]; exact hd.deriv
  have huxy : partialXY φ p0 = 0 := by
    rw [partialXY_def]
    have heq : partialY φ = fun p : ℝ × ℝ ↦ 0 * p.1 + 9 * p.2 := by
      ext p; rw [huy p]; ring
    rw [heq]; exact partialX_linear 0 9 p0
  have huyx : partialYX φ p0 = 0 := by
    rw [partialYX_def]
    have heq : partialX φ = fun p : ℝ × ℝ ↦ 1 * p.1 + 0 * p.2 + 2 := by
      ext p; rw [hux p]; ring
    have hd : HasDerivAt (fun y : ℝ ↦ 1 * p0.1 + 0 * y + 2) 0 p0.2 := by
      simpa using (((hasDerivAt_id p0.2).const_mul 0).const_add (1 * p0.1)).add_const 2
    rw [heq]; exact hd.deriv
  have huyy : partialYY φ p0 = 9 := by
    rw [partialYY_def]
    have heq : partialY φ = fun p : ℝ × ℝ ↦ 0 * p.1 + 9 * p.2 := by
      ext p; rw [huy p]; ring
    rw [heq]; exact partialY_linear 0 9 p0
  have hspd : potentialSpeed φ p0 = 2 := by
    rw [potentialSpeed_def, flowSpeed_def, hux p0, huy p0]
    simp [p0, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hIoo : potentialSpeed φ p0 ∈ Set.Ioo 0 airBernoulliEOS.qMax := by
    rw [hspd, airBernoulliEOS_qMax]
    exact ⟨by norm_num, Real.lt_sqrt_of_sq_lt (by norm_num)⟩
  have hIoo_sup : potentialSpeed φ p0 ∈ Set.Ioo airBernoulliEOS.qCr airBernoulliEOS.qMax := by
    rw [hspd, airBernoulliEOS_qCr, airBernoulliEOS_qMax]
    exact ⟨by norm_num, Real.lt_sqrt_of_sq_lt (by norm_num)⟩
  have hM : 1 < machNumber airBernoulliEOS φ p0 := by
    rw [machNumber_def, hspd]
    exact (airBernoulliEOS.supersonic_iff 2 (by rw [← hspd]; exact hIoo)).mpr
      (by rw [airBernoulliEOS_qCr]; norm_num)
  have hc_sq : airBernoulliEOS.soundSpeed (potentialSpeed φ p0) ^ 2 = 2 / 5 := by
    rw [hspd]
    have hform := polytropicBernoulliEOS_soundSpeed_eq
      (C := 1) (γ := 7 / 5) (H₀ := 3) zero_lt_one (by norm_num) (by norm_num)
      (q := 2) (by rw [← hspd]; exact hIoo)
    have hpos : 0 ≤ ((7 / 5 : ℝ) - 1) * (3 - 2 ^ 2 / 2) := by norm_num
    change (polytropicBernoulliEOS 1 (7 / 5) 3 zero_lt_one (by norm_num)
      (by norm_num)).soundSpeed 2 ^ 2 = 2 / 5
    rw [hform, Real.sq_sqrt hpos]
    norm_num
  have hop : steadyPotentialOp airBernoulliEOS φ p0 = 0 := by
    rw [steadyPotentialOp_def, hux p0, huy p0, huxx, huxy, huyy, hc_sq]
    simp [p0]; norm_num
  have hφ2 : ContDiffOn ℝ 2 φ Set.univ :=
    (hφ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffOn
  have hmass : steadyEuler2DMassResidual ρ u₁ u₂ p0 = 0 :=
    (steadyEuler2DMassResidual_eq_zero_iff_steadyPotentialOp isOpen_univ (Set.mem_univ p0)
      hφ2 hIoo).mpr hop
  have hmom := steadyEuler2DMomentumResidual_potential_eq_zero isOpen_univ (Set.mem_univ p0)
    hφ2 hIoo
  have hmom1 : (steadyEuler2DMomentumResidual ρ u₁ u₂ P p0).1 = 0 := by
    simpa [u₁, u₂, ρ, P] using congrArg Prod.fst hmom
  have hconv : u₁ p0 * partialX u₁ p0 + u₂ p0 * partialY u₁ p0 = 2 := by
    change partialX φ p0 * partialXX φ p0 + partialY φ p0 * partialYX φ p0 = 2
    rw [hux p0, huy p0, huxx, huyx]
    simp [p0]
  have hminus :
      u₁ p0 * partialX u₁ p0 + u₂ p0 * partialY u₁ p0 - (1 / ρ p0) * partialX P p0 = 4 := by
    have hplus : u₁ p0 * partialX u₁ p0 + u₂ p0 * partialY u₁ p0 + (1 / ρ p0) * partialX P p0 = 0 :=
      hmom1
    linarith
  exact ⟨hφ, hspd, hIoo_sup, hM, hop, hmass, hmom, hmom1, hminus⟩

/-- **Erratum 2 counterexample (`supersonic.tex`, line 363 vs. line 356)**:
for any frame with $L^1 \ne 0$ and $X^1 \ne 0$, applying `\eqref{xytotu}` (line 356) to
$\psi(y, x) = x$ (where $\partial_t \psi = L\psi = L^1$ and $\partial_u \psi = X\psi = X^1$)
yields $\partial_y \psi = 0$, whereas line 363's $\partial_y \psi = L\psi$ evaluates to
$L^1 \ne 0$. -/
theorem erratum_frame_partialY_counterexample {μ L1 X1 : ℝ} (hL : L1 ≠ 0) (hX : X1 ≠ 0) :
    let dψ_t := L1
    let dψ_u := X1
    let dψ_L := dψ_t
    let dψ_LBarCheck := 2 * dψ_u + μ * dψ_L
    (1 + μ * L1 / (2 * X1)) * dψ_L - (L1 / (2 * X1)) * dψ_LBarCheck = 0 ∧
      dψ_L ≠ 0 := by
  intro dψ_t dψ_u dψ_L dψ_LBarCheck
  refine ⟨?_, hL⟩
  dsimp only [dψ_LBarCheck, dψ_L, dψ_t, dψ_u]
  field_simp [hX]; ring

/-- **Erratum 3 counterexample (`supersonic.tex`, line 457 & line 839 vs. line 452 & line 831)**:
for any equation of state `eos : BernoulliEOS` and $q^2(t) = q_0^2 - 2\delta_2 t$ with
$q_0^2 > q_{\mathrm{cr}}^2$ and $\delta_2 > 0$, at the half-time
$t_{1/4} = \frac{q_0^2 - q_{\mathrm{cr}}^2}{4\delta_2}$ printed in `\eqref{vanishing}`,
$q^2(t_{1/4}) = \frac{1}{2}(q_0^2 + q_{\mathrm{cr}}^2) > q_{\mathrm{cr}}^2$ (strictly supersonic),
whereas $q^2(t)$ reaches $q_{\mathrm{cr}}^2$ at
$t_{1/2} = \frac{q_0^2 - q_{\mathrm{cr}}^2}{2\delta_2}$. -/
theorem erratum_sonic_time_factor_counterexample (eos : BernoulliEOS) {q₀Sq δ₂ : ℝ}
    (hq : eos.qCr ^ 2 < q₀Sq) (hδ : 0 < δ₂) :
    let qSq : ℝ → ℝ := fun t ↦ q₀Sq - 2 * δ₂ * t
    let tQuarter := (q₀Sq - eos.qCr ^ 2) / (4 * δ₂)
    let tHalf := (q₀Sq - eos.qCr ^ 2) / (2 * δ₂)
    eos.qCr ^ 2 < qSq tQuarter ∧ qSq tHalf = eos.qCr ^ 2 := by
  intro qSq tQuarter tHalf
  dsimp only [qSq, tQuarter, tHalf]
  have h2 : (2 * δ₂) ≠ 0 := by positivity
  have h4 : (4 * δ₂) ≠ 0 := by positivity
  constructor
  · have heq : q₀Sq - 2 * δ₂ * ((q₀Sq - eos.qCr ^ 2) / (4 * δ₂)) = (q₀Sq + eos.qCr ^ 2) / 2 := by
      field_simp [h4]; ring
    linarith
  · field_simp [h2]; ring

/-- **Erratum 4 counterexample (`supersonic.tex`, lines 292–293)**:
for a supersonic state $(\Phi_1, \Phi_2) = (1 / 2, 2)$ with sound speed $c = 1$ (so
$q = \sqrt{17}/2 > c = 1$ and $c^2 - \Phi_1^2 = 3 / 4 \ne 0$), the matrix
$g_{\mathrm{paper}}(\Phi)$ with positive off-diagonal entries
$+\frac{(c^2 - \Phi_1^2)\Phi_1\Phi_2}{c^2(c^2 - \Phi_1^2 - \Phi_2^2)}$ fails to invert
$g^{-1}(\Phi)$ (its $(0, 1)$ product entry equals $-24 / 13 \ne 0$), whereas
`acousticMetric c Φ₁ Φ₂ * acousticInvMetric c Φ₁ Φ₂ = 1`. -/
theorem erratum_acousticMetric_offdiag_sign_counterexample :
    let c : ℝ := 1
    let Φ₁ : ℝ := 1 / 2
    let Φ₂ : ℝ := 2
    let gPaper := mat2
      (-(c ^ 2 - Φ₁ ^ 2) * (c ^ 2 - Φ₂ ^ 2) / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)))
      ((c ^ 2 - Φ₁ ^ 2) * Φ₁ * Φ₂ / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)))
      ((c ^ 2 - Φ₁ ^ 2) * Φ₁ * Φ₂ / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)))
      (-(c ^ 2 - Φ₁ ^ 2) ^ 2 / (c ^ 2 * (c ^ 2 - Φ₁ ^ 2 - Φ₂ ^ 2)))
    (gPaper * acousticInvMetric c Φ₁ Φ₂) 0 1 = -24 / 13 ∧
      acousticMetric c Φ₁ Φ₂ * acousticInvMetric c Φ₁ Φ₂ = 1 := by
  intro c Φ₁ Φ₂ gPaper
  refine ⟨?_, acousticMetric_mul_acousticInvMetric
    (by intro h; dsimp only [c] at h; norm_num at h)
    (by intro h; dsimp only [c, Φ₁] at h; norm_num at h)
    (by intro h; dsimp only [c, Φ₁, Φ₂] at h; norm_num at h)⟩
  rw [acousticInvMetric_def]
  dsimp only [gPaper, c, Φ₁, Φ₂]
  simp only [Matrix.mul_apply, Fin.sum_univ_two,
    mat2_zero_zero, mat2_zero_one, mat2_one_one]
  norm_num

/-! ### 5. Corner Stagnation Obstruction on the Airfoil Boundary -/

section CornerStagnation

open Filter Set
open scoped Topology

private lemma airfoilProfile_deriv_one_lt_zero (P : AirfoilProfile) : deriv P.f 1 < 0 := by
  have hf_diff : Differentiable ℝ P.f := P.smooth.differentiable (by simp)
  have hslope_tendsto : Tendsto (slope P.f 1) (𝓝[<] (1 : ℝ)) (𝓝 (deriv P.f 1)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hf_diff 1).hasDerivAt).mono_left (nhdsLT_le_nhdsNE 1)
  have hslope_le : ∀ᶠ x in 𝓝[<] (1 : ℝ), slope P.f 1 x ≤ -P.f 0 := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
    have hconc := P.concave.2 (by norm_num : (0 : ℝ) ∈ Icc (-1) 1)
      (by norm_num : (1 : ℝ) ∈ Icc (-1) 1) (by linarith [hx.2] : 0 ≤ 1 - x)
      (le_of_lt hx.1) (by ring : (1 - x) + x = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, P.eval_one] at hconc
    rw [slope_def_field, P.eval_one, sub_zero, div_le_iff_of_neg (by linarith [hx.2])]
    nlinarith
  linarith [le_of_tendsto hslope_tendsto hslope_le, P.pos_on_Ioo 0 (by norm_num)]

/-- **Corner stagnation obstruction on the airfoil boundary (`supersonic.tex`, Section 3,
`Theorem \ref{thm:mainrough}`, lines 132–139, 228–241)**:
for any barotropic equation of state `eos : BernoulliEOS` and any smooth concave symmetric airfoil
profile `P : AirfoilProfile`, every $C^1$ potential $\varphi : \mathbb{R}^2 \to \mathbb{R}$
satisfying the slip boundary condition `SatisfiesAirfoilSlipBC P φ` has vanishing gradient
$\nabla\varphi(\pm 1, 0) = (0, 0)$ at both airfoil corners, hence strictly subsonic speed
$q(\pm 1, 0) = 0 < q_{\mathrm{cr}}$. -/
theorem refutation_airfoil_slipBC_supersonic_initial_data
    (eos : BernoulliEOS) (P : AirfoilProfile) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hbc : SatisfiesAirfoilSlipBC P φ) :
    potentialGrad φ (1, 0) = (0, 0) ∧
      potentialGrad φ (-1, 0) = (0, 0) ∧
      potentialSpeed φ (1, 0) < eos.qCr ∧
      potentialSpeed φ (-1, 0) < eos.qCr := by
  have hy1 : partialY φ (1, 0) = 0 := by
    simpa [airfoilSurfacePoint_def, airfoilUnitNormal_def] using hbc 1
  have hym1 : partialY φ (-1, 0) = 0 := by
    simpa [airfoilSurfacePoint_def, airfoilUnitNormal_def] using hbc (-1)
  have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hpx_cont : Continuous (partialX φ) := by
    have heq : partialX φ = fun p ↦ fderiv ℝ φ p (1, 0) := by
      ext p
      have hd := (hφ.differentiable one_ne_zero).differentiableAt (x := p)
      simpa [partialX_def, Function.comp_def] using
        (hd.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt.deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hfd
  have hpy_cont : Continuous (partialY φ) := by
    have heq : partialY φ = fun p ↦ fderiv ℝ φ p (0, 1) := by
      ext p
      have hd := (hφ.differentiable one_ne_zero).differentiableAt (x := p)
      simpa [partialY_def, Function.comp_def] using
        (hd.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt.deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp hfd
  let g : ℝ → ℝ := fun x ↦ partialX φ (x, P.f x) * (-deriv P.f x) + partialY φ (x, P.f x)
  have hg_cont : Continuous g :=
    ((hpx_cont.comp (continuous_id.prodMk P.smooth.continuous)).mul
      (P.smooth.continuous_deriv (by simp)).neg).add
      (hpy_cont.comp (continuous_id.prodMk P.smooth.continuous))
  have hg_zero : ∀ x ∈ Ioo (-1 : ℝ) 1, g x = 0 := by
    intro x hx
    have h := hbc x
    simp only [airfoilSurfacePoint_def, airfoilUnitNormal_def, abs_lt.mpr hx, ↓reduceIte,
      potentialGrad_fst, potentialGrad_snd] at h
    have hne : Real.sqrt (1 + deriv P.f x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hmul := congrArg (· * Real.sqrt (1 + deriv P.f x ^ 2)) h
    dsimp only [g]; field_simp [hne] at hmul; linarith
  have hg1 : g 1 = 0 := tendsto_nhds_unique
    (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with x hx
      exact (hg_zero x hx).symm))
  have hgm1 : g (-1) = 0 := tendsto_nhds_unique
    (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with x hx
      exact (hg_zero x hx).symm))
  have hd1_lt : deriv P.f 1 < 0 := airfoilProfile_deriv_one_lt_zero P
  have hdm1_pos : 0 < deriv P.f (-1) := by
    have hcomp : HasDerivAt (fun x : ℝ ↦ P.f (-x)) (deriv P.f (-1) * (-1)) 1 :=
      ((P.smooth.differentiable (by simp)) (-1)).hasDerivAt.comp 1 (hasDerivAt_neg 1)
    rw [show (fun x : ℝ ↦ P.f (-x)) = P.f from funext P.even] at hcomp
    linarith [hcomp.deriv]
  have hx1 : partialX φ (1, 0) = 0 := by
    dsimp only [g] at hg1; rw [P.eval_one, hy1, add_zero] at hg1
    exact (mul_eq_zero.mp hg1).resolve_right (by linarith)
  have hxm1 : partialX φ (-1, 0) = 0 := by
    dsimp only [g] at hgm1; rw [P.eval_neg_one, hym1, add_zero] at hgm1
    exact (mul_eq_zero.mp hgm1).resolve_right (by linarith)
  refine ⟨by rw [potentialGrad_def, hx1, hy1], by rw [potentialGrad_def, hxm1, hym1], ?_, ?_⟩
  · rw [potentialSpeed_def, flowSpeed_def, hx1, hy1]; simpa using eos.qCr_pos
  · rw [potentialSpeed_def, flowSpeed_def, hxm1, hym1]; simpa using eos.qCr_pos

/-- **Non-vacuity witness for `SatisfiesAirfoilSlipBC`**: the $C^\infty$ potential
$\varphi(x, y) = \bigl(y (y - (1 - x^2))\bigr)^2$ satisfies `SatisfiesAirfoilSlipBC` for
`parabolicAirfoil` while having nonzero gradient $\nabla\varphi(0, 2) = (0, 12) \ne (0, 0)$ in the
upper domain. -/
theorem airfoil_slipBC_nontrivial_witness :
    ∃ φ : ℝ × ℝ → ℝ,
      ContDiff ℝ ⊤ φ ∧
      SatisfiesAirfoilSlipBC parabolicAirfoil φ ∧
      potentialGrad φ (0, 2) ≠ (0, 0) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ p.2 * (p.2 - (1 - p.1 ^ 2))
  let φ : ℝ × ℝ → ℝ := fun p ↦ g p ^ 2
  refine ⟨φ, (contDiff_snd.mul
    (contDiff_snd.sub (contDiff_const.sub (contDiff_fst.pow 2)))).pow 2, ?_, ?_⟩
  · intro x
    have hgx : ∀ p : ℝ × ℝ, g p = 0 → partialX φ p = 0 ∧ partialY φ p = 0 := by
      intro p hp
      have h1x : HasDerivAt (fun t : ℝ ↦ g (t, p.2)) (2 * p.1 * p.2) p.1 := by
        have ha : HasDerivAt (fun t : ℝ ↦ p.2 - (1 - t ^ 2)) (2 * p.1) p.1 :=
          (((hasDerivAt_pow 2 p.1).const_sub (1 : ℝ)).const_sub p.2).congr_deriv (by ring)
        exact (ha.const_mul p.2).congr_deriv (by ring)
      have h1y : HasDerivAt (fun s : ℝ ↦ g (p.1, s)) (2 * p.2 - (1 - p.1 ^ 2)) p.2 :=
        ((hasDerivAt_id' p.2).mul
          ((hasDerivAt_id' p.2).sub_const (1 - p.1 ^ 2))).congr_deriv (by ring)
      have hdx : HasDerivAt (fun t : ℝ ↦ φ (t, p.2)) (2 * g p ^ 1 * (2 * p.1 * p.2)) p.1 :=
        h1x.pow 2
      have hdy : HasDerivAt (fun s : ℝ ↦ φ (p.1, s))
          (2 * g p ^ 1 * (2 * p.2 - (1 - p.1 ^ 2))) p.2 := h1y.pow 2
      rw [partialX_def, partialY_def, hdx.deriv, hdy.deriv, hp]; exact ⟨by ring, by ring⟩
    have hg0 : g (airfoilSurfacePoint parabolicAirfoil x) = 0 := by
      have hpf : parabolicAirfoil.f x = 1 - x ^ 2 := rfl
      rw [airfoilSurfacePoint_def]; split_ifs
      · dsimp only [g]; rw [hpf]; ring
      · dsimp only [g]; ring
    obtain ⟨hx0, hy0⟩ := hgx _ hg0
    simp only [potentialGrad_fst, potentialGrad_snd, hx0, hy0, zero_mul, add_zero]
  · intro hgrad
    have hy0 : partialY φ (0, 2) = 0 := by
      simpa [potentialGrad_def] using congrArg Prod.snd hgrad
    have h1 : HasDerivAt (fun s : ℝ ↦ g (0, s)) 3 2 :=
      ((hasDerivAt_id' (2 : ℝ)).mul
        ((hasDerivAt_id' (2 : ℝ)).sub_const (1 - (0 : ℝ) ^ 2))).congr_deriv (by norm_num)
    have hdy : HasDerivAt (fun s : ℝ ↦ φ (0, s)) 12 2 :=
      (h1.pow 2).congr_deriv (by dsimp only [g]; norm_num)
    rw [partialY_def, hdy.deriv] at hy0; norm_num at hy0

end CornerStagnation

/-! ### 6. Half-Line Poincaré Coercivity Refutation and $L^2$ Data Contradiction -/

section HalfLineIntegrals

open Filter MeasureTheory Set
open scoped Topology

/-- **Refutation of half-line Poincaré coercivity (`supersonic.tex`, lines 549–551)**:
for any $U_0, K \in \mathbb{R}$ and any constant $C > 0$, the smooth exponential profiles
$\Phi_1(u) = e^{\alpha(u - U_0)}$ (with $\alpha = (\sqrt{C} + 1)^{-1} > 0$), $\Phi_2 \equiv K$,
and $\mu \equiv 1$ have finite $H^1((-\infty, U_0])$ energy yet violate the unweighted Poincaré
bound $C \int_{-\infty}^{U_0} ((\Phi_1')^2 + ((\Phi_2 - K)')^2) \,du \ge
\int_{-\infty}^{U_0} (\Phi_1^2 + (\Phi_2 - K)^2)\,du$. -/
theorem refutation_halfLine_poincare_coercivity (U₀ K C : ℝ) (hC : 0 < C) :
    ∃ (Φ₁ Φ₂ μ : ℝ → ℝ),
      ContDiff ℝ ⊤ Φ₁ ∧
      ContDiff ℝ ⊤ Φ₂ ∧
      (∀ u, μ u = 1) ∧
      IntegrableOn (fun u ↦ Φ₁ u ^ 2 + (Φ₂ u - K) ^ 2) (Set.Iic U₀) volume ∧
      IntegrableOn (fun u ↦ (deriv Φ₁ u) ^ 2 + (deriv (fun s ↦ Φ₂ s - K) u) ^ 2)
        (Set.Iic U₀) volume ∧
      C * (∫ u in Set.Iic U₀, ((deriv Φ₁ u) ^ 2 + (deriv (fun s ↦ Φ₂ s - K) u) ^ 2)) <
        ∫ u in Set.Iic U₀, (Φ₁ u ^ 2 + (Φ₂ u - K) ^ 2) := by
  let α : ℝ := 1 / (Real.sqrt C + 1)
  have hα_pos : 0 < α := by have := Real.sqrt_nonneg C; dsimp only [α]; positivity
  have hCα : C * α ^ 2 < 1 := by
    have h2 : C < (Real.sqrt C + 1) ^ 2 := by
      have hsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC.le
      nlinarith [Real.sqrt_nonneg C]
    dsimp only [α]
    rw [div_pow, one_pow, mul_div_assoc', div_lt_one (by positivity)]
    linarith
  let Φ₁ : ℝ → ℝ := fun u ↦ Real.exp (α * (u - U₀))
  let Φ₂ : ℝ → ℝ := fun _ ↦ K
  let μ : ℝ → ℝ := fun _ ↦ 1
  have hdΦ₁ : ∀ u, deriv Φ₁ u = α * Real.exp (α * (u - U₀)) := fun u ↦
    ((((hasDerivAt_id' u).sub_const U₀).const_mul α).exp.congr_deriv (by ring)).deriv
  have hdΦ₂ : ∀ u, deriv (fun s ↦ Φ₂ s - K) u = 0 := fun u ↦ by
    rw [show (fun s : ℝ ↦ Φ₂ s - K) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ sub_self K,
      deriv_const]
  let f : ℝ → ℝ := fun u ↦ Real.exp (2 * α * (u - U₀))
  let F : ℝ → ℝ := fun u ↦ Real.exp (2 * α * (u - U₀)) / (2 * α)
  have hF_deriv : ∀ u, HasDerivAt F (f u) u := fun u ↦ by
    have hne : (2 * α) ≠ 0 := by positivity
    refine (((((hasDerivAt_id' u).sub_const U₀).const_mul (2 * α)).exp).div_const
      (2 * α)).congr_deriv ?_
    dsimp only [f]; field_simp [hne]
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hf_int : IntegrableOn f (Set.Iic U₀) volume := by
    refine integrableOn_Iic_of_intervalIntegral_norm_bounded (1 / (2 * α)) U₀
      (fun a ↦ hf_cont.integrableOn_Ioc) tendsto_id ?_
    filter_upwards [eventually_le_atBot U₀] with a _
    dsimp only [id_eq]
    simp_rw [show ∀ u, ‖f u‖ = f u from fun u ↦ Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF_deriv u)
      (hf_cont.intervalIntegrable a U₀)]
    have hFa : 0 < F a := div_pos (Real.exp_pos _) (by positivity)
    have hFU₀ : F U₀ = 1 / (2 * α) := by simp [F]
    linarith
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    have hlin : Tendsto (fun u : ℝ ↦ 2 * α * (u - U₀)) atBot atBot :=
      Tendsto.const_mul_atBot (by positivity)
        (tendsto_id.atBot_add (tendsto_const_nhds (x := -U₀)))
    simpa [F] using (Real.tendsto_exp_atBot.comp hlin).div_const (2 * α)
  have hf_val : ∫ u in Set.Iic U₀, f u = 1 / (2 * α) := by
    simpa [F] using integral_Iic_of_hasDerivAt_of_tendsto' (fun u _ ↦ hF_deriv u) hf_int hF_bot
  have heq1 : (fun u ↦ Φ₁ u ^ 2 + (Φ₂ u - K) ^ 2) = f := funext fun u ↦ by
    dsimp only [Φ₁, Φ₂, f]
    rw [sub_self, zero_pow two_ne_zero, add_zero, sq, ← Real.exp_add]; congr 1; ring
  have heq2 : (fun u ↦ (deriv Φ₁ u) ^ 2 + (deriv (fun s ↦ Φ₂ s - K) u) ^ 2) =
      fun u ↦ α ^ 2 * f u := funext fun u ↦ by
    rw [hdΦ₁ u, hdΦ₂ u]; dsimp only [f]
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf
  refine ⟨Φ₁, Φ₂, μ, Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)),
    contDiff_const, fun _ ↦ rfl, by rw [heq1]; exact hf_int,
    by rw [heq2]; exact hf_int.const_mul (α ^ 2), ?_⟩
  rw [heq1, heq2, integral_const_mul, hf_val]
  have hIpos : 0 < 1 / (2 * α) := by positivity
  nlinarith

/-- **Literal $L^2((-\infty, U_c])$ contradiction in `\eqref{data3}` + `\eqref{data4}`
(`supersonic.tex`, lines 432–435)**:
if $\varepsilon < K$ and $|\Phi_2(u)| \ge K - \varepsilon$ for all $u \le U_c$, then
$\Phi_2^2$ is not Lebesgue-integrable on $(-\infty, U_c]$. -/
theorem erratum_data3_data4_L2_contradiction {Φ₂ : ℝ → ℝ} {K ε U_c : ℝ}
    (hK : ε < K) (hinf : ∀ u ≤ U_c, K - ε ≤ |Φ₂ u|) :
    ¬ IntegrableOn (fun u ↦ Φ₂ u ^ 2) (Set.Iic U_c) volume := by
  intro hint
  have hc_pos : 0 < (K - ε) ^ 2 := sq_pos_of_pos (by linarith)
  have hc_int : IntegrableOn (fun _ : ℝ ↦ (K - ε) ^ 2) (Set.Iic U_c) volume := by
    refine hint.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    rw [Real.norm_of_nonneg hc_pos.le]
    calc (K - ε) ^ 2 ≤ |Φ₂ u| ^ 2 := by nlinarith [hinf u hu]
      _ = Φ₂ u ^ 2 := sq_abs (Φ₂ u)
  rw [integrableOn_const_iff] at hc_int
  rcases hc_int with hzero | hfin
  · exact hc_pos.ne' (by simpa [eNorm_eq_zero] using hzero)
  · rw [Real.volume_Iic] at hfin; exact lt_irrefl ⊤ hfin

end HalfLineIntegrals

/-! ### 7. Kong `Theorem \ref{thm:kong}` Sign Condition Counterexample -/

section KongSignCounterexample

open Filter Set
open scoped Topology

private def kongCharMap (s ξ : ℝ) : ℝ := ξ + s * (Real.arctan ξ - 2)

private lemma kongCharMap_hasDerivAt (s ξ : ℝ) :
    HasDerivAt (kongCharMap s) (1 + s / (1 + ξ ^ 2)) ξ :=
  ((hasDerivAt_id ξ).add (((Real.hasDerivAt_arctan ξ).sub_const 2).const_mul s)).congr_deriv
    (by ring)

private lemma kongCharMap_deriv_ge_half {s : ℝ} (hs : -(1 / 2 : ℝ) < s) (ξ : ℝ) :
    1 / 2 ≤ 1 + s / (1 + ξ ^ 2) := by
  have hden : 1 ≤ 1 + ξ ^ 2 := by nlinarith
  have hden_pos : 0 < 1 + ξ ^ 2 := by positivity
  by_cases hs0 : 0 ≤ s
  · linarith [div_nonneg hs0 hden_pos.le]
  · push Not at hs0
    have hle : s ≤ s / (1 + ξ ^ 2) := by rw [le_div_iff₀ hden_pos]; nlinarith
    linarith

private lemma kongCharMap_sub_ge {s : ℝ} (hs : -(1 / 2 : ℝ) < s) {a b : ℝ} (hab : a ≤ b) :
    (1 / 2) * (b - a) ≤ kongCharMap s b - kongCharMap s a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn (kongCharMap s) (Icc a b) :=
      fun z _ ↦ (kongCharMap_hasDerivAt s z).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope (kongCharMap s) (fun z ↦ 1 + s / (1 + z ^ 2))
        hlt hcont (fun z _ ↦ kongCharMap_hasDerivAt s z) with ⟨c, _, hslope⟩
    rw [(div_eq_iff (sub_pos.mpr hlt).ne').mp hslope.symm]
    nlinarith [kongCharMap_deriv_ge_half hs c]

private lemma kongCharMap_lip_lower {s : ℝ} (hs : -(1 / 2 : ℝ) < s) (a b : ℝ) :
    (1 / 2) * |a - b| ≤ |kongCharMap s a - kongCharMap s b| := by
  rcases le_total a b with hab | hba
  · have hge := kongCharMap_sub_ge hs hab
    rw [abs_sub_comm a b, abs_sub_comm (kongCharMap s a),
      abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (by linarith)]; exact hge
  · have hge := kongCharMap_sub_ge hs hba
    rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (by linarith)]; exact hge

private lemma kongCharMap_surj {s : ℝ} (hs : -(1 / 2 : ℝ) < s) (x : ℝ) :
    ∃ ξ : ℝ, kongCharMap s ξ = x := by
  let R : ℝ := 2 * |x - kongCharMap s 0|
  have hR : 0 ≤ R := by positivity
  have ha : kongCharMap s (-R) ≤ x := by
    have hge := kongCharMap_sub_ge hs (by linarith : -R ≤ 0)
    have habs : kongCharMap s 0 - x ≤ |x - kongCharMap s 0| := by
      rw [abs_sub_comm]; exact le_abs_self _
    dsimp only [R] at hge; linarith
  have hb : x ≤ kongCharMap s R := by
    have hge := kongCharMap_sub_ge hs hR
    have habs : x - kongCharMap s 0 ≤ |x - kongCharMap s 0| := le_abs_self _
    dsimp only [R] at hge; linarith
  obtain ⟨ξ, _, hξ⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
    (fun z _ ↦ (kongCharMap_hasDerivAt s z).continuousAt.continuousWithinAt) ⟨ha, hb⟩
  exact ⟨ξ, hξ⟩

private noncomputable def kongXi (s x : ℝ) : ℝ :=
  if h : -(1 / 2 : ℝ) < s then (kongCharMap_surj h x).choose else 0

private lemma kongCharMap_kongXi {s : ℝ} (hs : -(1 / 2 : ℝ) < s) (x : ℝ) :
    kongCharMap s (kongXi s x) = x := by
  dsimp only [kongXi]; split_ifs with h
  · exact (kongCharMap_surj h x).choose_spec
  · exact absurd hs h

private lemma kongXi_hasDerivAt_x {s : ℝ} (hs : -(1 / 2 : ℝ) < s) (x : ℝ) :
    HasDerivAt (kongXi s) (1 + s / (1 + kongXi s x ^ 2))⁻¹ x := by
  have hcont : ContinuousAt (kongXi s) x := Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε / 2, by positivity, fun y hy ↦ by
      rw [Real.dist_eq] at hy ⊢
      have h := kongCharMap_lip_lower hs (kongXi s y) (kongXi s x)
      rw [kongCharMap_kongXi hs y, kongCharMap_kongXi hs x] at h; linarith⟩
  exact (kongCharMap_hasDerivAt s (kongXi s x)).of_local_left_inverse hcont
    (by linarith [kongCharMap_deriv_ge_half hs (kongXi s x)])
    (Filter.Eventually.of_forall (fun y ↦ kongCharMap_kongXi hs y))

private lemma kongXi_hasDerivAt_t {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun s ↦ kongXi s x)
      (-(Real.arctan (kongXi t x) - 2) / (1 + t / (1 + kongXi t x ^ 2))) t := by
  have ht' : -(1 / 2 : ℝ) < t := by linarith
  have harc_neg : ∀ z : ℝ, Real.arctan z - 2 < 0 := fun z ↦ by
    linarith [Real.arctan_lt_pi_div_two z, Real.pi_lt_four]
  set ξ₀ := kongXi t x
  have h_id : ∀ s, -(1 / 2 : ℝ) < s →
      kongCharMap t (kongXi s x) - kongCharMap t ξ₀ =
        -(s - t) * (Real.arctan (kongXi s x) - 2) := fun s hs ↦ by
    have h1 := kongCharMap_kongXi hs x; have h2 := kongCharMap_kongXi ht' x
    dsimp only [kongCharMap] at h1 h2 ⊢; linarith
  have h_tendsto : Tendsto (fun s ↦ kongXi s x) (𝓝 t) (𝓝 ξ₀) :=
    Metric.tendsto_nhds_nhds.mpr fun ε hε ↦ ⟨min (1 / 4) (ε / 8), by positivity, fun s hs ↦ by
      rw [Real.dist_eq] at hs ⊢
      have hs' : -(1 / 2 : ℝ) < s := by
        linarith [(abs_lt.mp (lt_of_lt_of_le hs (min_le_left _ _))).1]
      have hlip := kongCharMap_lip_lower ht' (kongXi s x) ξ₀
      rw [h_id s hs', abs_mul, abs_neg] at hlip
      have h4 : |Real.arctan (kongXi s x) - 2| ≤ 4 := abs_le.mpr
        ⟨by linarith [Real.neg_pi_div_two_lt_arctan (kongXi s x), Real.pi_lt_four],
         by linarith [Real.arctan_lt_pi_div_two (kongXi s x), Real.pi_lt_four]⟩
      have h2 : |s - t| < ε / 8 := lt_of_lt_of_le hs (min_le_right _ _)
      nlinarith [abs_nonneg (s - t)]⟩
  have h_ne : ∀ s, -(1 / 2 : ℝ) < s → s ≠ t → kongXi s x ≠ ξ₀ := fun s hs hne heq ↦ by
    have h0 := h_id s hs; rw [heq, sub_self] at h0
    exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hne)) (harc_neg ξ₀).ne h0.symm
  have h_tendsto_ne : Tendsto (fun s ↦ kongXi s x) (𝓝[≠] t) (𝓝[≠] ξ₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (h_tendsto.mono_left nhdsWithin_le_nhds) (by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht'), self_mem_nhdsWithin] with s hs hne
        exact h_ne s hs hne)
  have h_num : Tendsto (fun s ↦ -(Real.arctan (kongXi s x) - 2)) (𝓝[≠] t)
      (𝓝 (-(Real.arctan ξ₀ - 2))) :=
    ((Real.continuous_arctan.sub continuous_const).neg.continuousAt.tendsto).comp
      (h_tendsto.mono_left nhdsWithin_le_nhds)
  have h_den : Tendsto (fun s ↦ slope (kongCharMap t) ξ₀ (kongXi s x)) (𝓝[≠] t)
      (𝓝 (1 + t / (1 + ξ₀ ^ 2))) :=
    (hasDerivAt_iff_tendsto_slope.mp (kongCharMap_hasDerivAt t ξ₀)).comp h_tendsto_ne
  rw [hasDerivAt_iff_tendsto_slope]
  refine (h_num.div h_den (by linarith [kongCharMap_deriv_ge_half ht' ξ₀])).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht'), self_mem_nhdsWithin] with s hs hne
  dsimp only [Pi.div_apply]; rw [slope_def_field, slope_def_field, h_id s hs]
  have hst : s - t ≠ 0 := sub_ne_zero.mpr hne
  have hsub : kongXi s x - ξ₀ ≠ 0 := sub_ne_zero.mpr (h_ne s hs hne)
  have harc : Real.arctan (kongXi s x) - 2 ≠ 0 := (harc_neg _).ne
  field_simp [hst, hsub, harc]; rfl

private lemma kongCharMap_inj {s : ℝ} (hs : -(1 / 2 : ℝ) < s) {a b : ℝ}
    (h : kongCharMap s a = kongCharMap s b) : a = b := by
  have hlip := kongCharMap_lip_lower hs a b
  rw [h, sub_self, abs_zero] at hlip
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _)))

private def kongCharMap2D (q : ℝ × ℝ) : ℝ × ℝ := (q.1, kongCharMap q.1 q.2)

private def kongCharDerivEquiv (a b : ℝ) (hb : b ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun v := (v.1, a * v.1 + b * v.2)
  invFun w := (w.1, (w.2 - a * w.1) / b)
  map_add' _ _ := Prod.ext rfl (by dsimp; ring)
  map_smul' _ _ := Prod.ext rfl (by dsimp; ring)
  left_inv _ := Prod.ext rfl (by dsimp; field_simp [hb]; ring)
  right_inv _ := Prod.ext rfl (by dsimp; field_simp [hb]; ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma hasFDerivAt_kongCharMap2D (q : ℝ × ℝ) (hb : 1 + q.1 / (1 + q.2 ^ 2) ≠ 0) :
    HasFDerivAt kongCharMap2D
      (kongCharDerivEquiv (Real.arctan q.2 - 2) (1 + q.1 / (1 + q.2 ^ 2)) hb :
        (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q := by
  have harc : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.arctan p.2 - 2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (1 / (1 + q.2 ^ 2))).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    ((Real.hasDerivAt_arctan q.2).sub_const 2).hasFDerivAt.comp q hasFDerivAt_snd
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ kongCharMap p.1 p.2) _ q :=
    hasFDerivAt_snd.add (hasFDerivAt_fst.mul harc)
  change HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1, kongCharMap p.1 p.2)) _ q
  convert hasFDerivAt_fst.prodMk h2 using 1
  exact ContinuousLinearMap.ext fun ⟨ds, dξ⟩ ↦
    Prod.ext rfl (by simp [kongCharDerivEquiv]; ring)

private lemma kongXi_contDiffAt {p : ℝ × ℝ} (hp : -(1 / 2 : ℝ) < p.1) :
    ContDiffAt ℝ 1 (fun r : ℝ × ℝ ↦ kongXi r.1 r.2) p := by
  set q₀ : ℝ × ℝ := (p.1, kongXi p.1 p.2)
  have hF_q0 : kongCharMap2D q₀ = p := Prod.ext rfl (kongCharMap_kongXi hp p.2)
  have hb : 1 + q₀.1 / (1 + q₀.2 ^ 2) ≠ 0 :=
    (by linarith [kongCharMap_deriv_ge_half hp q₀.2] : 0 < 1 + q₀.1 / (1 + q₀.2 ^ 2)).ne'
  set L := kongCharDerivEquiv (Real.arctan q₀.2 - 2) (1 + q₀.1 / (1 + q₀.2 ^ 2)) hb
  have hF_cd : ContDiffAt ℝ 1 kongCharMap2D q₀ :=
    (contDiff_fst.prodMk (contDiff_snd.add
      (contDiff_fst.mul ((Real.contDiff_arctan.comp contDiff_snd).sub contDiff_const)))).contDiffAt
  have hF_fd : HasFDerivAt kongCharMap2D (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q₀ :=
    hasFDerivAt_kongCharMap2D q₀ hb
  have hs := hF_cd.hasStrictFDerivAt hF_fd (by norm_num)
  set g_loc := hF_cd.localInverse hF_fd (by norm_num)
  have h_eq : g_loc =ᶠ[𝓝 p] fun r : ℝ × ℝ ↦ (r.1, kongXi r.1 r.2) := by
    have hri : ∀ᶠ r in 𝓝 p, kongCharMap2D (g_loc r) = r := hF_q0 ▸ hs.eventually_right_inverse
    filter_upwards [hri, continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hp)]
      with r hr hrI
    have hr1 : (g_loc r).1 = r.1 := by simpa [kongCharMap2D] using congr_arg Prod.fst hr
    have hr2 : kongCharMap r.1 (g_loc r).2 = r.2 := by
      simpa [kongCharMap2D, hr1] using congr_arg Prod.snd hr
    exact Prod.ext hr1 (kongCharMap_inj hrI (hr2.trans (kongCharMap_kongXi hrI r.2).symm))
  have hcd_G : ContDiffAt ℝ 1 (fun r : ℝ × ℝ ↦ (r.1, kongXi r.1 r.2)) p :=
    (hF_q0 ▸ hF_cd.to_localInverse hF_fd (by norm_num)).congr_of_eventuallyEq h_eq.symm
  exact contDiff_snd.contDiffAt.comp p hcd_G

/-- **Kong `Theorem \ref{thm:kong}` sign condition counterexample (`supersonic.tex`, lines
861–872)**:
with $C^1$ eigenvalues $\lambda_1(w_1, w_2) = -\arctan w_1 - 2$ and
$\lambda_2(w_1, w_2) = \arctan w_2 + 2$, the $2 \times 2$ Riemann-invariant system
`\eqref{eq:system2x2rm}` is globally strictly hyperbolic ($\lambda_1 < 0 < \lambda_2$) and
genuinely nonlinear ($\partial_{v_1}\lambda_1 < 0 < \partial_{v_2}\lambda_2$). Yet the jointly
$C^1$ rarefaction wave $(v_1(t, x), v_2(t, x)) = (-\xi(t, x), 0)$ on $[0, \infty) \times
\mathbb{R}$ solving $\xi + t(\arctan \xi - 2) = x$ with $v_1(0, x) = -x$ has
$\partial_x v_1(0, 0) = -1 < 0$, is spatially differentiable everywhere, solves
`\eqref{eq:system2x2rm}` globally for all $t \ge 0$, and satisfies $|\partial_x v_1(t, x)| \le 1$
and $\partial_x v_2(t, x) = 0$ for all $t \ge 0$ and $x \in \mathbb{R}$ (no finite-time shock
formation because $\partial_{v_1}\lambda_1 < 0$). -/
theorem erratum_kong_sign_condition_counterexample :
    ∃ (lam₁ lam₂ : ℝ × ℝ → ℝ) (v₁ v₂ : ℝ → ℝ → ℝ),
      ContDiff ℝ 1 lam₁ ∧
      ContDiff ℝ 1 lam₂ ∧
      IsStrictlyHyperbolic2x2 lam₁ lam₂ ∧
      IsGenuinelyNonlinear2x2 lam₁ lam₂ ∧
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (v₁ p.1 p.2, v₂ p.1 p.2)) (Set.Ici 0 ×ˢ Set.univ) ∧
      (∀ t ≥ 0, ∀ x : ℝ, DifferentiableAt ℝ (v₁ t) x ∧ DifferentiableAt ℝ (v₂ t) x) ∧
      deriv (fun x ↦ v₁ 0 x) 0 < 0 ∧
      (∀ t ≥ 0, ∀ x : ℝ,
        HasDerivAt (fun s ↦ v₁ s x) (-lam₁ (v₁ t x, v₂ t x) * deriv (fun y ↦ v₁ t y) x) t ∧
        HasDerivAt (fun s ↦ v₂ s x) (-lam₂ (v₁ t x, v₂ t x) * deriv (fun y ↦ v₂ t y) x) t) ∧
      (∀ t ≥ 0, ∀ x : ℝ, |deriv (fun y ↦ v₁ t y) x| ≤ 1 ∧ deriv (fun y ↦ v₂ t y) x = 0) := by
  let lam₁ : ℝ × ℝ → ℝ := fun w ↦ -Real.arctan w.1 - 2
  let lam₂ : ℝ × ℝ → ℝ := fun w ↦ Real.arctan w.2 + 2
  let v₁ : ℝ → ℝ → ℝ := fun t x ↦ -kongXi t x
  let v₂ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  refine ⟨lam₁, lam₂, v₁, v₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Real.contDiff_arctan.comp contDiff_fst).neg.sub contDiff_const
  · exact (Real.contDiff_arctan.comp contDiff_snd).add contDiff_const
  · intro w; dsimp only [lam₁, lam₂]
    linarith [Real.neg_pi_div_two_lt_arctan w.1, Real.neg_pi_div_two_lt_arctan w.2,
      Real.pi_lt_four]
  · intro w
    refine ⟨?_, ?_⟩
    · have hd : HasDerivAt (fun z : ℝ ↦ lam₁ (z, w.2)) (-(1 / (1 + w.1 ^ 2))) w.1 :=
        (Real.hasDerivAt_arctan w.1).neg.sub_const 2
      rw [partialX_def, hd.deriv]
      have hpos : 0 < 1 / (1 + w.1 ^ 2) := by positivity
      linarith
    · have hd : HasDerivAt (fun z : ℝ ↦ lam₂ (w.1, z)) (1 / (1 + w.2 ^ 2)) w.2 :=
        (Real.hasDerivAt_arctan w.2).add_const 2
      rw [partialY_def, hd.deriv]; positivity
  · intro p hp
    have hp1 : -(1 / 2 : ℝ) < p.1 := by linarith [Set.mem_Ici.mp hp.1]
    exact ((kongXi_contDiffAt hp1).neg.prodMk contDiffAt_const).contDiffWithinAt
  · intro t ht x
    exact ⟨((kongXi_hasDerivAt_x (by linarith) x).neg).differentiableAt,
      differentiableAt_const (0 : ℝ)⟩
  · have h0 : (fun x : ℝ ↦ v₁ 0 x) = fun x ↦ -x := funext fun x ↦ by
      have heq := kongCharMap_kongXi (by norm_num : -(1 / 2 : ℝ) < 0) x
      simp only [kongCharMap, zero_mul, add_zero] at heq
      dsimp only [v₁]; rw [heq]
    rw [h0, (hasDerivAt_neg (0 : ℝ)).deriv]; norm_num
  · intro t ht x
    have hdx : HasDerivAt (fun y ↦ v₁ t y) (-(1 + t / (1 + kongXi t x ^ 2))⁻¹) x :=
      (kongXi_hasDerivAt_x (by linarith) x).neg
    have hdt : HasDerivAt (fun s ↦ v₁ s x)
        ((Real.arctan (kongXi t x) - 2) / (1 + t / (1 + kongXi t x ^ 2))) t :=
      (kongXi_hasDerivAt_t ht x).neg.congr_deriv (by ring)
    refine ⟨hdt.congr_deriv ?_, ?_⟩
    · rw [hdx.deriv]; dsimp only [lam₁, v₁]; rw [Real.arctan_neg]; ring
    · rw [deriv_const x 0, mul_zero]; exact hasDerivAt_const t (0 : ℝ)
  · intro t ht x
    have hdx : HasDerivAt (fun y ↦ v₁ t y) (-(1 + t / (1 + kongXi t x ^ 2))⁻¹) x :=
      (kongXi_hasDerivAt_x (by linarith) x).neg
    refine ⟨?_, deriv_const x 0⟩
    rw [hdx.deriv, abs_neg]
    have hge1 : 1 ≤ 1 + t / (1 + kongXi t x ^ 2) := by
      linarith [div_nonneg ht (by positivity : (0 : ℝ) ≤ 1 + kongXi t x ^ 2)]
    rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ hge1

/-- **Literal refutation of sign-omitted `Theorem \ref{thm:kong}` (`supersonic.tex`, lines
861–872)**: $C^1$ regularity, strict hyperbolicity, two-sided genuine nonlinearity, joint $C^1$
regularity and spatial differentiability of $(v_1, v_2)$ on $[0, \infty) \times \mathbb{R}$, and
$\partial_x v_1(0, 0) < 0$ do not imply finite-time gradient blowup of a global $C^1$ solution of
`\eqref{eq:system2x2rm}`. -/
theorem refutation_thm_kong_sign_omitted :
    ¬ (∀ (lam₁ lam₂ : ℝ × ℝ → ℝ) (v₁ v₂ : ℝ → ℝ → ℝ),
      ContDiff ℝ 1 lam₁ →
      ContDiff ℝ 1 lam₂ →
      IsStrictlyHyperbolic2x2 lam₁ lam₂ →
      IsGenuinelyNonlinear2x2 lam₁ lam₂ →
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (v₁ p.1 p.2, v₂ p.1 p.2)) (Set.Ici 0 ×ˢ Set.univ) →
      (∀ t ≥ 0, ∀ x : ℝ, DifferentiableAt ℝ (v₁ t) x ∧ DifferentiableAt ℝ (v₂ t) x) →
      deriv (fun x ↦ v₁ 0 x) 0 < 0 →
      (∀ t ≥ 0, ∀ x : ℝ,
        HasDerivAt (fun s ↦ v₁ s x) (-lam₁ (v₁ t x, v₂ t x) * deriv (fun y ↦ v₁ t y) x) t ∧
        HasDerivAt (fun s ↦ v₂ s x) (-lam₂ (v₁ t x, v₂ t x) * deriv (fun y ↦ v₂ t y) x) t) →
      ∃ t ≥ 0, ∃ x : ℝ,
        1 < |deriv (fun y ↦ v₁ t y) x| + |deriv (fun y ↦ v₂ t y) x|) := by
  intro h
  obtain ⟨lam₁, lam₂, v₁, v₂, hlam₁, hlam₂, hsh, hgn, hcd, hdiff, hneg, hpde, hbd⟩ :=
    erratum_kong_sign_condition_counterexample
  obtain ⟨t, ht, x, hgt⟩ := h lam₁ lam₂ v₁ v₂ hlam₁ hlam₂ hsh hgn hcd hdiff hneg hpde
  obtain ⟨h1, h2⟩ := hbd t ht x
  rw [h2, abs_zero, add_zero] at hgt
  linarith

end KongSignCounterexample

/-! ### 8. Null-Frame Coefficients $\omega_1, \omega_2$ Index-Contraction Counterexample -/

section Omega1Omega2IndexCounterexample

open Filter Set
open scoped Topology

private lemma airBernoulliEOS_soundSpeed_sq {u₁ u₂ : ℝ} (hpos : 0 < u₁ ^ 2 + u₂ ^ 2)
    (hlt : u₁ ^ 2 + u₂ ^ 2 < 6) :
    airBernoulliEOS.soundSpeed (flowSpeed u₁ u₂) ^ 2 = (6 - u₁ ^ 2 - u₂ ^ 2) / 5 := by
  have hq_mem : flowSpeed u₁ u₂ ∈ Set.Ioo 0 airBernoulliEOS.qMax := by
    rw [airBernoulliEOS_qMax, flowSpeed_def]
    exact ⟨Real.sqrt_pos.mpr hpos, Real.sqrt_lt_sqrt hpos.le hlt⟩
  have hform := polytropicBernoulliEOS_soundSpeed_eq
    (C := 1) (γ := 7 / 5) (H₀ := 3) zero_lt_one (by norm_num) (by norm_num)
    (q := flowSpeed u₁ u₂) hq_mem
  have hnn : 0 ≤ ((7 / 5 : ℝ) - 1) * (3 - flowSpeed u₁ u₂ ^ 2 / 2) := by
    rw [flowSpeed_sq]; linarith
  change (polytropicBernoulliEOS 1 (7 / 5) 3 zero_lt_one (by norm_num)
    (by norm_num)).soundSpeed (flowSpeed u₁ u₂) ^ 2 = (6 - u₁ ^ 2 - u₂ ^ 2) / 5
  rw [hform, Real.sq_sqrt hnn, flowSpeed_sq]
  ring

private lemma hasDerivAt_quad_zero (a b : ℝ) :
    HasDerivAt (fun x : ℝ ↦ a + b * x ^ 2) 0 0 :=
  (((hasDerivAt_pow 2 (0 : ℝ)).const_mul b).const_add a).congr_deriv (by norm_num)

private lemma acousticMetricDeriv_air_0_2 :
    let H := acousticMetricDeriv airBernoulliEOS (0, 2)
    H 0 0 0 = 0 ∧ H 0 0 1 = 5 / 9 ∧ H 0 1 0 = 5 / 9 ∧ H 0 1 1 = 0 ∧
      H 1 0 0 = 0 ∧ H 1 0 1 = 0 ∧ H 1 1 0 = 0 ∧ H 1 1 1 = -10 / 27 := by
  intro H
  let dX : ℝ → ℝ := fun x ↦ (2 / 5 + (-1 / 5) * x ^ 2) * (-18 / 5 + (-6 / 5) * x ^ 2)
  have hdX : HasDerivAt dX 0 0 :=
    ((hasDerivAt_quad_zero (2 / 5) (-1 / 5)).mul
      (hasDerivAt_quad_zero (-18 / 5) (-6 / 5))).congr_deriv (by norm_num)
  have hdX0 : dX 0 ≠ 0 := by dsimp only [dX]; norm_num
  have hcsq_x : ∀ x ∈ Ioo (-1 : ℝ) 1,
      airBernoulliEOS.soundSpeed (flowSpeed x 2) ^ 2 = 2 / 5 + (-1 / 5) * x ^ 2 := by
    intro x hx
    have hlt : x ^ 2 + 2 ^ 2 < 6 := by nlinarith [hx.1, hx.2]
    rw [airBernoulliEOS_soundSpeed_sq (by positivity) hlt]; ring
  have h000 : H 0 0 0 = 0 := by
    let num : ℝ → ℝ := fun x ↦ -(2 / 5 + (-6 / 5) * x ^ 2) * (-18 / 5 + (-1 / 5) * x ^ 2)
    have hnum : HasDerivAt num 0 0 :=
      ((hasDerivAt_quad_zero (2 / 5) (-6 / 5)).neg.mul
        (hasDerivAt_quad_zero (-18 / 5) (-1 / 5))).congr_deriv (by norm_num)
    have hdiv : HasDerivAt (fun x ↦ num x / dX x) 0 0 :=
      (hnum.div hdX hdX0).congr_deriv (by norm_num)
    have hev : (fun x ↦ acousticMetricOfPhi airBernoulliEOS (x, 2) 0 0) =ᶠ[𝓝 (0 : ℝ)]
        fun x ↦ num x / dX x := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
        with x hx
      rw [acousticMetricOfPhi_def, acousticMetric_def, mat2_zero_zero, hcsq_x x hx]
      dsimp only [num, dX]; ring
    rw [show H 0 0 0 = partialX (fun w ↦ acousticMetricOfPhi airBernoulliEOS w 0 0) (0, 2) by
      simp [H, acousticMetricDeriv_def], partialX_def]
    exact (hdiv.congr_of_eventuallyEq hev).deriv
  have h001_fn : HasDerivAt (fun x ↦ acousticMetricOfPhi airBernoulliEOS (x, 2) 0 1) (5 / 9) 0 := by
    let num : ℝ → ℝ := fun x ↦ -(2 / 5 + (-6 / 5) * x ^ 2) * x * 2
    have hnum : HasDerivAt num (-4 / 5) 0 :=
      (((hasDerivAt_quad_zero (2 / 5) (-6 / 5)).neg.mul (hasDerivAt_id 0)).mul_const
        2).congr_deriv (by norm_num)
    have hdiv : HasDerivAt (fun x ↦ num x / dX x) (5 / 9) 0 :=
      (hnum.div hdX hdX0).congr_deriv (by dsimp only [num, dX]; norm_num)
    refine hdiv.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with x hx
    rw [acousticMetricOfPhi_def, acousticMetric_def, mat2_zero_one, hcsq_x x hx]
    dsimp only [num, dX]; ring
  have h001 : H 0 0 1 = 5 / 9 := by
    rw [show H 0 0 1 = partialX (fun w ↦ acousticMetricOfPhi airBernoulliEOS w 0 1) (0, 2) by
      simp [H, acousticMetricDeriv_def], partialX_def]
    exact h001_fn.deriv
  have h010 : H 0 1 0 = 5 / 9 := by
    have hsymm : (fun x ↦ acousticMetricOfPhi airBernoulliEOS (x, 2) 1 0) =
        fun x ↦ acousticMetricOfPhi airBernoulliEOS (x, 2) 0 1 := funext fun x ↦ by
      rw [acousticMetricOfPhi_def, acousticMetric_def, mat2_one_zero, mat2_zero_one]
    rw [show H 0 1 0 = partialX (fun w ↦ acousticMetricOfPhi airBernoulliEOS w 1 0) (0, 2) by
      simp [H, acousticMetricDeriv_def], partialX_def, hsymm]
    exact h001_fn.deriv
  have h011 : H 0 1 1 = 0 := by
    let num : ℝ → ℝ := fun x ↦ -(2 / 5 + (-6 / 5) * x ^ 2) ^ 2
    have hnum : HasDerivAt num 0 0 :=
      ((hasDerivAt_quad_zero (2 / 5) (-6 / 5)).pow 2).neg.congr_deriv (by norm_num)
    have hdiv : HasDerivAt (fun x ↦ num x / dX x) 0 0 :=
      (hnum.div hdX hdX0).congr_deriv (by norm_num)
    have hev : (fun x ↦ acousticMetricOfPhi airBernoulliEOS (x, 2) 1 1) =ᶠ[𝓝 (0 : ℝ)]
        fun x ↦ num x / dX x := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
        with x hx
      rw [acousticMetricOfPhi_def, acousticMetric_def, mat2_one_one, hcsq_x x hx]
      dsimp only [num, dX]; ring
    rw [show H 0 1 1 = partialX (fun w ↦ acousticMetricOfPhi airBernoulliEOS w 1 1) (0, 2) by
      simp [H, acousticMetricDeriv_def], partialX_def]
    exact (hdiv.congr_of_eventuallyEq hev).deriv
  have hcsq_y : ∀ y ∈ Ioo (3 / 2 : ℝ) (9 / 4),
      airBernoulliEOS.soundSpeed (flowSpeed 0 y) ^ 2 = (6 - y ^ 2) / 5 := by
    intro y hy
    have hpos : 0 < (0 : ℝ) ^ 2 + y ^ 2 := by nlinarith [hy.1]
    have hlt : (0 : ℝ) ^ 2 + y ^ 2 < 6 := by nlinarith [hy.1, hy.2]
    rw [airBernoulliEOS_soundSpeed_sq hpos hlt]; ring
  have h100 : H 1 0 0 = 0 := by
    have hev : (fun y ↦ acousticMetricOfPhi airBernoulliEOS (0, y) 0 0) =ᶠ[𝓝 (2 : ℝ)]
        fun _ ↦ (-1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (3 / 2 : ℝ) < 2) (by norm_num : (2 : ℝ) < 9 / 4)]
        with y hy
      rw [acousticMetricOfPhi_def, acousticMetric_def, mat2_zero_zero, hcsq_y y hy]
      have h1 : (6 - y ^ 2) / 5 ≠ 0 := by nlinarith [hy.1, hy.2]
      have h2 : (6 - y ^ 2) / 5 - 0 ^ 2 - y ^ 2 ≠ 0 := by nlinarith [hy.1]
      rw [div_eq_iff (mul_ne_zero h1 h2)]; ring
    rw [show H 1 0 0 = partialY (fun w ↦ acousticMetricOfPhi airBernoulliEOS w 0 0) (0, 2) by
      simp [H, acousticMetricDeriv_def], partialY_def]
    exact ((hasDerivAt_const (2 : ℝ) (-1 : ℝ)).congr_of_eventuallyEq hev).deriv
  have h101 : H 1 0 1 = 0 := by
    have hzero : (fun y ↦ acousticMetricOfPhi airBernoulliEOS (0, y) 0 1) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ by rw [acousticMetricOfPhi_def, acousticMetric_def, mat2_zero_one]; simp
    rw [show H 1 0 1 = partialY (fun w ↦ acousticMetricOfPhi airBernoulliEOS w 0 1) (0, 2) by
      simp [H, acousticMetricDeriv_def], partialY_def, hzero, deriv_const]
  have h110 : H 1 1 0 = 0 := by
    have hzero : (fun y ↦ acousticMetricOfPhi airBernoulliEOS (0, y) 1 0) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ by rw [acousticMetricOfPhi_def, acousticMetric_def, mat2_one_zero]; simp
    rw [show H 1 1 0 = partialY (fun w ↦ acousticMetricOfPhi airBernoulliEOS w 1 0) (0, 2) by
      simp [H, acousticMetricDeriv_def], partialY_def, hzero, deriv_const]
  have h111 : H 1 1 1 = -10 / 27 := by
    have hnum : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 6) 4 2 :=
      ((hasDerivAt_pow 2 (2 : ℝ)).sub_const 6).congr_deriv (by norm_num)
    have hden : HasDerivAt (fun y : ℝ ↦ 6 - 6 * y ^ 2) (-24) 2 :=
      (((hasDerivAt_pow 2 (2 : ℝ)).const_mul 6).const_sub 6).congr_deriv (by norm_num)
    have hdiv : HasDerivAt (fun y : ℝ ↦ (y ^ 2 - 6) / (6 - 6 * y ^ 2)) (-10 / 27) 2 :=
      (hnum.div hden (by norm_num)).congr_deriv (by norm_num)
    have hev : (fun y ↦ acousticMetricOfPhi airBernoulliEOS (0, y) 1 1) =ᶠ[𝓝 (2 : ℝ)]
        fun y ↦ (y ^ 2 - 6) / (6 - 6 * y ^ 2) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (3 / 2 : ℝ) < 2) (by norm_num : (2 : ℝ) < 9 / 4)]
        with y hy
      rw [acousticMetricOfPhi_def, acousticMetric_def, mat2_one_one, hcsq_y y hy]
      have h1 : (6 - y ^ 2) / 5 ≠ 0 := by nlinarith [hy.1, hy.2]
      have h2 : (6 - y ^ 2) / 5 - 0 ^ 2 - y ^ 2 ≠ 0 := by nlinarith [hy.1]
      have h3 : 6 - 6 * y ^ 2 ≠ 0 := by nlinarith [hy.1]
      rw [div_eq_div_iff (mul_ne_zero h1 h2) h3]; ring
    rw [show H 1 1 1 = partialY (fun w ↦ acousticMetricOfPhi airBernoulliEOS w 1 1) (0, 2) by
      simp [H, acousticMetricDeriv_def], partialY_def]
    exact (hdiv.congr_of_eventuallyEq hev).deriv
  exact ⟨h000, h001, h010, h011, h100, h101, h110, h111⟩

/-- **Erratum 9 counterexample (`supersonic.tex`, Subsection 4.3, `\eqref{def:omega1}` line 377 &
`\eqref{def:omega2}` line 381)**:
on `airBernoulliEOS` at the supersonic state $\Phi = (0, 2)$ ($q = 2 \in (1, \sqrt{6})$,
$c^2 = 2/5$, $g = \mathrm{diag}(-1, 1/9)$) with exact null generator $L = (1, 3)$ and radial
vector $\check{X} = X_{\mathrm{raw}} = (0, -3)$, the printed contractions `omega1` and `omega2`
disagree with the Christodoulou–Speck connection coefficients `omega1True` and `omega2True`
evaluated on the genuine derivative tensor `H = acousticMetricDeriv airBernoulliEOS Φ`:
for $X\Phi = (1, 0)$, `omega1 = 0 ≠ 5 / 3 = omega1True`, and for $L\Phi = (0, 1)$,
`omega2 = -5 ≠ -5 / 3 = omega2True`. -/
theorem erratum_omega1_omega2_index_counterexample :
    let Φ : ℝ × ℝ := (0, 2)
    let q := flowSpeed Φ.1 Φ.2
    let c := airBernoulliEOS.soundSpeed q
    let g := acousticMetricOfPhi airBernoulliEOS Φ
    let gInv := acousticInvMetric c Φ.1 Φ.2
    let H := acousticMetricDeriv airBernoulliEOS Φ
    let L : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3
    let XRaw := radialXRaw gInv L
    let XΦ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let LΦ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    q ∈ Set.Ioo airBernoulliEOS.qCr airBernoulliEOS.qMax ∧
      c ^ 2 - Φ.1 ^ 2 ≠ 0 ∧
      L 0 = 1 ∧
      lorentzInner g L L = 0 ∧
      omega1 g H L XRaw XΦ ≠ omega1True H L XΦ ∧
      omega2 g H L XRaw LΦ ≠ omega2True H L XRaw LΦ := by
  intro Φ q c g gInv H L XRaw XΦ LΦ
  have hq_val : q = 2 := by
    dsimp only [q, Φ]; rw [flowSpeed_def]
    simp [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hq_mem : q ∈ Set.Ioo airBernoulliEOS.qCr airBernoulliEOS.qMax := by
    rw [hq_val, airBernoulliEOS_qCr, airBernoulliEOS_qMax]
    exact ⟨by norm_num, Real.lt_sqrt_of_sq_lt (by norm_num)⟩
  have hcsq : c ^ 2 = 2 / 5 := by
    dsimp only [c, q, Φ]
    rw [airBernoulliEOS_soundSpeed_sq (by norm_num) (by norm_num)]
    norm_num
  have hc1 : c ^ 2 - Φ.1 ^ 2 ≠ 0 := by rw [hcsq]; dsimp only [Φ]; norm_num
  have hg00 : g 0 0 = -1 := by
    dsimp only [g, Φ]; rw [acousticMetricOfPhi_def, acousticMetric_def, mat2_zero_zero]
    change -(c ^ 2 - 0 ^ 2) * (c ^ 2 - 2 ^ 2) / (c ^ 2 * (c ^ 2 - 0 ^ 2 - 2 ^ 2)) = -1
    rw [hcsq]; norm_num
  have hg01 : g 0 1 = 0 := by
    dsimp only [g, Φ]; rw [acousticMetricOfPhi_def, acousticMetric_def, mat2_zero_one]; simp
  have hg10 : g 1 0 = 0 := by
    dsimp only [g, Φ]; rw [acousticMetricOfPhi_def, acousticMetric_def, mat2_one_zero]; simp
  have hg11 : g 1 1 = 1 / 9 := by
    dsimp only [g, Φ]; rw [acousticMetricOfPhi_def, acousticMetric_def, mat2_one_one]
    change -(c ^ 2 - 0 ^ 2) ^ 2 / (c ^ 2 * (c ^ 2 - 0 ^ 2 - 2 ^ 2)) = 1 / 9
    rw [hcsq]; norm_num
  have hgInv00 : gInv 0 0 = -1 := by
    dsimp only [gInv]; rw [acousticInvMetric_def, mat2_zero_zero]
  have hgInv01 : gInv 0 1 = 0 := by
    dsimp only [gInv, Φ]; rw [acousticInvMetric_def, mat2_zero_one]; simp
  have hnull : lorentzInner g L L = 0 := by
    rw [lorentzInner_def, hg00, hg01, hg10, hg11]
    dsimp only [L]; norm_num
  have hX0 : XRaw 0 = 0 := by
    dsimp only [XRaw]; rw [radialXRaw_def]; dsimp only [L]; rw [hgInv00]; norm_num
  have hX1 : XRaw 1 = -3 := by
    dsimp only [XRaw]; rw [radialXRaw_def]; dsimp only [L]; rw [hgInv01]; norm_num
  have hlowL0 : lowerIndex g L 0 = -1 := by
    rw [lowerIndex_def, Fin.sum_univ_two, hg00, hg01]; dsimp only [L]; norm_num
  have hlowL1 : lowerIndex g L 1 = 1 / 3 := by
    rw [lowerIndex_def, Fin.sum_univ_two, hg10, hg11]; dsimp only [L]; norm_num
  have hlowX0 : lowerIndex g XRaw 0 = 0 := by
    rw [lowerIndex_def, Fin.sum_univ_two, hg00, hg01, hX0, hX1]; norm_num
  have hlowX1 : lowerIndex g XRaw 1 = -1 / 3 := by
    rw [lowerIndex_def, Fin.sum_univ_two, hg10, hg11, hX0, hX1]; norm_num
  obtain ⟨h000, h001, h010, h011, h100, h101, h110, h111⟩ :
      H 0 0 0 = 0 ∧ H 0 0 1 = 5 / 9 ∧ H 0 1 0 = 5 / 9 ∧ H 0 1 1 = 0 ∧
        H 1 0 0 = 0 ∧ H 1 0 1 = 0 ∧ H 1 1 0 = 0 ∧ H 1 1 1 = -10 / 27 :=
    acousticMetricDeriv_air_0_2
  have hom1 : omega1 g H L XRaw XΦ = 0 := by
    rw [omega1_def]
    simp only [Fin.sum_univ_two, hX0, hX1, XΦ, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_mul, add_zero]
  have hom1T : omega1True H L XΦ = 5 / 3 := by
    rw [omega1True_def]
    simp only [Fin.sum_univ_two, h000, h001, h010, h011, L, XΦ, Fin.reduceEq, ↓reduceIte]
    norm_num
  have hom2 : omega2 g H L XRaw LΦ = -5 := by
    rw [omega2_def]
    simp only [Fin.sum_univ_two, h000, h001, h010, h011, h100, h101, h110, h111,
      hlowL0, hlowL1, hlowX0, hlowX1, hX0, hX1, L, LΦ, Fin.reduceEq, ↓reduceIte]
    norm_num
  have hom2T : omega2True H L XRaw LΦ = -5 / 3 := by
    rw [omega2True_def]
    simp only [Fin.sum_univ_two, h100, h101, h110, h111, hX0, hX1, L, LΦ,
      Fin.reduceEq, ↓reduceIte]
    norm_num
  refine ⟨hq_mem, hc1, rfl, hnull, ?_, ?_⟩
  · rw [hom1, hom1T]; norm_num
  · rw [hom2, hom2T]; norm_num

end Omega1Omega2IndexCounterexample

/-! ### 9. Section 6 Scaling, Coercivity, and Renormalized Metric Counterexamples -/

section Section6Counterexamples

open Filter Set
open scoped Topology

/-- **Erratum counterexample for `\eqref{boot:non4}` scaling (`supersonic.tex`, Subsection 6.2,
lines 664–667)**:
on `airBernoulliEOS` ($C = 1$, $\gamma = 7/5$, $H_0 = 3$, $q_{\mathrm{cr}} = 1$,
$q_{\max} = \sqrt{6}$) around the supersonic asymptotic state $(0, K) = (0, 2)$, for every
$C > 0$ and every $\varepsilon \in (0, 30 / C)$, the smooth quadratic potential
$\varphi_\varepsilon(x, y) = 2x + \varepsilon\bigl(\frac{1}{2}x^2 + \frac{9}{2}y^2\bigr)$ has
$\Phi(0, 0) = (0, 2)$ ($\Psi(0, 0) = (0, 0)$), solves `steadyPotentialOp airBernoulliEOS φ (0, 0)
= 0`, and has $O(\varepsilon)$ second derivatives $\partial_{xx}\varphi = \varepsilon$,
$\partial_{xy}\varphi = \partial_{yx}\varphi = 0$, $\partial_{yy}\varphi = 9\varepsilon$, yet
`waveNonlinearity2 airBernoulliEOS φ (0, 0) = 30 * ε ^ 2`, which strictly exceeds $C \varepsilon^3$
and refutes the claimed $O(\varepsilon^2 |L\Psi|) = O(\varepsilon^3)$ scaling around $K \ne 0$. -/
theorem erratum_boot_non4_scaling_counterexample {C : ℝ} (hC : 0 < C) :
    ∀ ε ∈ Set.Ioo (0 : ℝ) (30 / C),
      let φ : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 + ε * ((1 / 2) * p.1 ^ 2 + (9 / 2) * p.2 ^ 2)
      let p0 : ℝ × ℝ := (0, 0)
      ContDiff ℝ ⊤ φ ∧
        partialY φ p0 = 0 ∧
        partialX φ p0 = 2 ∧
        potentialSpeed φ p0 = 2 ∧
        potentialSpeed φ p0 ∈ Set.Ioo airBernoulliEOS.qCr airBernoulliEOS.qMax ∧
        steadyPotentialOp airBernoulliEOS φ p0 = 0 ∧
        partialXX φ p0 = ε ∧
        partialXY φ p0 = 0 ∧
        partialYX φ p0 = 0 ∧
        partialYY φ p0 = 9 * ε ∧
        waveNonlinearity2 airBernoulliEOS φ p0 = 30 * ε ^ 2 ∧
        C * ε ^ 3 < |waveNonlinearity2 airBernoulliEOS φ p0| := by
  intro ε hε φ p0
  have hε_pos : 0 < ε := hε.1
  have hφ_cd : ContDiff ℝ ⊤ φ :=
    (contDiff_const.mul contDiff_fst).add (contDiff_const.mul
      ((contDiff_const.mul (contDiff_fst.pow 2)).add (contDiff_const.mul (contDiff_snd.pow 2))))
  have hux : ∀ p : ℝ × ℝ, partialX φ p = 2 + ε * p.1 := fun p ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ 2 * x + ε * ((1 / 2) * x ^ 2 + (9 / 2) * p.2 ^ 2))
        (2 + ε * p.1) p.1 := by
      have d1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 p.1 := by
        simpa using (hasDerivAt_id p.1).const_mul (2 : ℝ)
      have d2 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) p.1 p.1 :=
        ((hasDerivAt_pow 2 p.1).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      exact (d1.add ((d2.add_const _).const_mul ε)).congr_deriv (by ring)
    rw [partialX_def]; exact hd.deriv
  have huy : ∀ p : ℝ × ℝ, partialY φ p = 9 * ε * p.2 := fun p ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ 2 * p.1 + ε * ((1 / 2) * p.1 ^ 2 + (9 / 2) * y ^ 2))
        (9 * ε * p.2) p.2 := by
      have d3 : HasDerivAt (fun y : ℝ ↦ (9 / 2 : ℝ) * y ^ 2) (9 * p.2) p.2 :=
        ((hasDerivAt_pow 2 p.2).const_mul (9 / 2 : ℝ)).congr_deriv (by ring)
      exact (((d3.const_add _).const_mul ε).const_add _).congr_deriv (by ring)
    rw [partialY_def]; exact hd.deriv
  have hux0 : partialX φ p0 = 2 := by rw [hux p0]; simp [p0]
  have huy0 : partialY φ p0 = 0 := by rw [huy p0]; simp [p0]
  have huxx : partialXX φ p0 = ε := by
    rw [partialXX_def, partialX_def]
    have heq : (fun x : ℝ ↦ partialX φ (x, p0.2)) = fun x ↦ 2 + ε * x :=
      funext fun x ↦ hux (x, p0.2)
    rw [heq]
    exact ((((hasDerivAt_id p0.1).const_mul ε).const_add 2).congr_deriv (by ring)).deriv
  have huxy : partialXY φ p0 = 0 := by
    rw [partialXY_def, partialX_def]
    have heq : (fun x : ℝ ↦ partialY φ (x, p0.2)) = fun _ ↦ (0 : ℝ) :=
      funext fun x ↦ by rw [huy (x, p0.2)]; simp [p0]
    rw [heq, deriv_const]
  have huyx : partialYX φ p0 = 0 := by
    rw [partialYX_def, partialY_def]
    have heq : (fun y : ℝ ↦ partialX φ (p0.1, y)) = fun _ ↦ (2 : ℝ) :=
      funext fun y ↦ by rw [hux (p0.1, y)]; simp [p0]
    rw [heq, deriv_const]
  have huyy : partialYY φ p0 = 9 * ε := by
    rw [partialYY_def, partialY_def]
    have heq : (fun y : ℝ ↦ partialY φ (p0.1, y)) = fun y ↦ 9 * ε * y :=
      funext fun y ↦ huy (p0.1, y)
    rw [heq]
    exact (((hasDerivAt_id p0.2).const_mul (9 * ε)).congr_deriv (by ring)).deriv
  have hspd0 : potentialSpeed φ p0 = 2 := by
    rw [potentialSpeed_def, flowSpeed_def, hux0, huy0]
    simp [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hmem : potentialSpeed φ p0 ∈ Set.Ioo airBernoulliEOS.qCr airBernoulliEOS.qMax := by
    rw [hspd0, airBernoulliEOS_qCr, airBernoulliEOS_qMax]
    exact ⟨by norm_num, Real.lt_sqrt_of_sq_lt (by norm_num)⟩
  have hcsq0 : airBernoulliEOS.soundSpeed (potentialSpeed φ p0) ^ 2 = 2 / 5 := by
    rw [potentialSpeed_def, hux0, huy0,
      airBernoulliEOS_soundSpeed_sq (by norm_num) (by norm_num)]
    norm_num
  have hop : steadyPotentialOp airBernoulliEOS φ p0 = 0 := by
    rw [steadyPotentialOp_def, hux0, huy0, huxx, huxy, huyy, hcsq0]; ring
  have ha_y :
      partialY (fun q ↦ partialY φ q * partialX φ q /
        (airBernoulliEOS.soundSpeed (potentialSpeed φ q) ^ 2 - partialY φ q ^ 2)) p0 =
      45 * ε := by
    let δy : ℝ := 1 / (18 * ε + 1)
    have hδy : 0 < δy := by dsimp only [δy]; positivity
    have hnum : HasDerivAt (fun y : ℝ ↦ 90 * ε * y) (90 * ε) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul (90 * ε)).congr_deriv (by ring)
    have hden : HasDerivAt (fun y : ℝ ↦ 2 + (-486 * ε ^ 2) * y ^ 2) 0 0 :=
      hasDerivAt_quad_zero 2 (-486 * ε ^ 2)
    have hdiv : HasDerivAt (fun y : ℝ ↦ (90 * ε * y) / (2 + (-486 * ε ^ 2) * y ^ 2))
        (45 * ε) 0 := (hnum.div hden (by norm_num)).congr_deriv (by ring)
    have hev : (fun y : ℝ ↦ partialY φ (0, y) * partialX φ (0, y) /
          (airBernoulliEOS.soundSpeed (potentialSpeed φ (0, y)) ^ 2 - partialY φ (0, y) ^ 2))
        =ᶠ[𝓝 (0 : ℝ)]
        fun y : ℝ ↦ (90 * ε * y) / (2 + (-486 * ε ^ 2) * y ^ 2) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδy) hδy] with y hy
      have h9y : |9 * ε * y| < 1 / 2 := by
        have hy_abs : |y| < δy := abs_lt.mpr hy
        have h9_nonneg : 0 ≤ 9 * ε := by positivity
        calc |9 * ε * y| = (9 * ε) * |y| := by rw [abs_mul, abs_of_nonneg h9_nonneg]
          _ < (9 * ε) * δy := mul_lt_mul_of_pos_left hy_abs (by positivity)
          _ < 1 / 2 := by
            dsimp only [δy]
            rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 18 * ε + 1)]
            linarith
      have hsq : (9 * ε * y) ^ 2 < 1 / 4 := by
        have := sq_lt_sq' (by linarith [abs_lt.mp h9y]) (abs_lt.mp h9y).2
        linarith
      have hcsq_y :
          airBernoulliEOS.soundSpeed (potentialSpeed φ (0, y)) ^ 2 =
            (2 - 81 * ε ^ 2 * y ^ 2) / 5 := by
        rw [potentialSpeed_def, hux (0, y), huy (0, y)]
        simp only [mul_zero, add_zero]
        rw [airBernoulliEOS_soundSpeed_sq (by positivity) (by nlinarith)]
        ring
      rw [hux (0, y), huy (0, y), hcsq_y]
      have hd1 : (2 - 81 * ε ^ 2 * y ^ 2) / 5 - (9 * ε * y) ^ 2 ≠ 0 := by nlinarith
      have hd2 : 2 + (-486 * ε ^ 2) * y ^ 2 ≠ 0 := by nlinarith
      rw [div_eq_div_iff hd1 hd2]; ring
    rw [partialY_def]
    exact (hdiv.congr_of_eventuallyEq hev).deriv
  have hV0 : acousticVolFactor airBernoulliEOS φ p0 = 1 / 3 := by
    rw [acousticVolFactor_def, Matrix.det_fin_two, acousticMetric_def, hux0, huy0, hcsq0]
    simp only [mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one]
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hVx : partialX (acousticVolFactor airBernoulliEOS φ) p0 = -(5 / 9) * ε := by
    let δx : ℝ := 1 / (4 * ε + 1)
    have hδx : 0 < δx := by dsimp only [δx]; positivity
    let f : ℝ → ℝ := fun x ↦ (6 - (2 + ε * x) ^ 2) / (6 * (2 + ε * x) ^ 2 - 6)
    have hdu : HasDerivAt (fun x : ℝ ↦ 2 + ε * x) ε 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul ε).const_add 2).congr_deriv (by ring)
    have hdu2 : HasDerivAt (fun x : ℝ ↦ (2 + ε * x) ^ 2) (4 * ε) 0 :=
      (hdu.pow 2).congr_deriv (by ring)
    have hnum : HasDerivAt (fun x : ℝ ↦ 6 - (2 + ε * x) ^ 2) (-4 * ε) 0 :=
      (hdu2.const_sub 6).congr_deriv (by ring)
    have hden : HasDerivAt (fun x : ℝ ↦ 6 * (2 + ε * x) ^ 2 - 6) (24 * ε) 0 :=
      ((hdu2.const_mul 6).sub_const 6).congr_deriv (by ring)
    have hf : HasDerivAt f (-(10 / 27) * ε) 0 :=
      (hnum.div hden (by norm_num)).congr_deriv (by ring)
    have hf0 : f 0 = (1 / 3) ^ 2 := by dsimp only [f]; norm_num
    have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (f x)) (-(5 / 9) * ε) 0 := by
      refine (hf.sqrt (by rw [hf0]; norm_num)).congr_deriv ?_
      rw [hf0, Real.sqrt_sq (by norm_num)]; ring
    have hev : (fun x : ℝ ↦ acousticVolFactor airBernoulliEOS φ (x, 0)) =ᶠ[𝓝 (0 : ℝ)]
        fun x : ℝ ↦ Real.sqrt (f x) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδx) hδx] with x hx
      have hεx : |ε * x| < 1 / 4 := by
        have hx_abs : |x| < δx := abs_lt.mpr hx
        calc |ε * x| = ε * |x| := by rw [abs_mul, abs_of_pos hε_pos]
          _ < ε * δx := mul_lt_mul_of_pos_left hx_abs hε_pos
          _ < 1 / 4 := by
            dsimp only [δx]
            rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ε + 1)]
            linarith
      set u : ℝ := 2 + ε * x
      have hu_lo : 7 / 4 < u := by linarith [(abs_lt.mp hεx).1]
      have hu_hi : u < 9 / 4 := by linarith [(abs_lt.mp hεx).2]
      have hcsq_x :
          airBernoulliEOS.soundSpeed (potentialSpeed φ (x, 0)) ^ 2 = (6 - u ^ 2) / 5 := by
        rw [potentialSpeed_def, hux (x, 0), huy (x, 0)]
        simp only [mul_zero]
        rw [airBernoulliEOS_soundSpeed_sq (by nlinarith) (by nlinarith)]
        ring
      rw [acousticVolFactor_def, Matrix.det_fin_two, acousticMetric_def, hux (x, 0), huy (x, 0)]
      simp only [mul_zero, mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one]
      rw [hcsq_x]
      congr 1
      dsimp only [f]
      have hu : 2 + ε * x = u := rfl
      simp only [hu, zero_mul, zero_div, sub_zero]
      have h1 : (6 - u ^ 2) / 5 ≠ 0 := by nlinarith
      have h2 : (6 - u ^ 2) / 5 - 0 ^ 2 - u ^ 2 ≠ 0 := by nlinarith
      have h12 : (6 - u ^ 2) / 5 * ((6 - u ^ 2) / 5 - 0 ^ 2 - u ^ 2) ≠ 0 := mul_ne_zero h1 h2
      have h3 : 6 * u ^ 2 - 6 ≠ 0 := by nlinarith
      rw [div_mul_div_comm, ← neg_div, div_eq_div_iff (mul_ne_zero h12 h12) h3]
      ring
    rw [partialX_def]
    exact (hsqrt.congr_of_eventuallyEq hev).deriv
  have hN2 : waveNonlinearity2 airBernoulliEOS φ p0 = 30 * ε ^ 2 := by
    rw [waveNonlinearity2_def]
    have hpxx : partialX (partialX φ) p0 = ε := by rw [← partialXX_def]; exact huxx
    have hpyx : partialY (partialX φ) p0 = 0 := by rw [← partialYX_def]; exact huyx
    dsimp only []
    rw [ha_y, hpxx, hpyx, hV0, hVx, acousticInvMetric_def, hux0, huy0, hcsq0]
    simp only [mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one]
    ring
  have hgt : C * ε ^ 3 < |waveNonlinearity2 airBernoulliEOS φ p0| := by
    rw [hN2, abs_of_pos (by positivity)]
    have hCε : C * ε < 30 := (lt_div_iff₀' hC).mp hε.2
    nlinarith [sq_pos_of_pos hε_pos]
  exact ⟨hφ_cd, huy0, hux0, hspd0, hmem, hop, huxx, huxy, huyx, huyy, hN2, hgt⟩

/-- **Erratum counterexample for the unreduced left-hand side of `\eqref{eq:enestPsi1}`
(`supersonic.tex`, Subsection 6.3, line 737)**:
at $\mu = 1$, $L\psi = 1$, $X\psi = -1$, `nullEnergyDensity 1 1 (-1) = 3 / 2`, whereas the
unreduced diagonal sum $\frac{1}{2}(1 + 2\mu)\mu(L\psi)^2 + 2(X\psi)^2$ equals $7 / 2 > 3 / 2$,
showing that dropping the cross term $2\mu(L\psi)(X\psi)$ without reducing the diagonal
coefficients fails pointwise. -/
theorem erratum_enestPsi1_unreduced_lhs_counterexample :
    nullEnergyDensity 1 1 (-1) = 3 / 2 ∧
      (1 / 2 : ℝ) * (1 + 2 * 1) * 1 * 1 ^ 2 + 2 * (-1) ^ 2 = 7 / 2 ∧
      nullEnergyDensity 1 1 (-1) <
        (1 / 2 : ℝ) * (1 + 2 * 1) * 1 * 1 ^ 2 + 2 * (-1) ^ 2 := by
  have hQ : nullEnergyDensity 1 1 (-1) = 3 / 2 := by
    change (1 / 2 : ℝ) * (1 + 2 * 1) * 1 * 1 ^ 2 + 2 * 1 * 1 * (-1) + 2 * (-1) ^ 2 = 3 / 2
    norm_num
  have hU : (1 / 2 : ℝ) * (1 + 2 * 1) * 1 * 1 ^ 2 + 2 * (-1) ^ 2 = 7 / 2 := by norm_num
  exact ⟨hQ, hU, by linarith⟩

/-- **Erratum counterexample for the off-diagonal sign in renormalized $\mathbf{g}^{-1}(\Psi)$
(`supersonic.tex`, Section 6, lines 597–598)**:
at $c = 1$, $K = 2$, $\Psi_1 = 1 / 2$, $\Psi_2 = 0$ (supersonic state $\Phi = (1 / 2, 2)$),
the matrix `gInvPrinted` with printed minus-sign off-diagonal entries
$-\frac{\Psi_1(\Psi_2 + K)}{c^2 - \Psi_1^2}$ evaluates to $-4 / 3 \ne 4 / 3 =
g^{-1}(1, \Psi_1, \Psi_2 + K)_{01}$ and fails to invert `acousticMetric c Ψ₁ (Ψ₂ + K)`
(its $(0, 1)$ product entry equals $24 / 13 \ne 0$), whereas
`acousticMetric c Ψ₁ (Ψ₂ + K) * acousticInvMetric c Ψ₁ (Ψ₂ + K) = 1`. -/
theorem erratum_renormalized_gInv_offdiag_sign_counterexample :
    let c : ℝ := 1
    let K : ℝ := 2
    let Ψ₁ : ℝ := 1 / 2
    let Ψ₂ : ℝ := 0
    let gInvPrinted := mat2 (-1)
      (-(Ψ₁ * (Ψ₂ + K)) / (c ^ 2 - Ψ₁ ^ 2))
      (-(Ψ₁ * (Ψ₂ + K)) / (c ^ 2 - Ψ₁ ^ 2))
      (-(c ^ 2 - (Ψ₂ + K) ^ 2) / (c ^ 2 - Ψ₁ ^ 2))
    gInvPrinted 0 1 = -4 / 3 ∧
      acousticInvMetric c Ψ₁ (Ψ₂ + K) 0 1 = 4 / 3 ∧
      gInvPrinted 0 1 ≠ acousticInvMetric c Ψ₁ (Ψ₂ + K) 0 1 ∧
      (acousticMetric c Ψ₁ (Ψ₂ + K) * gInvPrinted) 0 1 ≠ 0 ∧
      acousticMetric c Ψ₁ (Ψ₂ + K) * acousticInvMetric c Ψ₁ (Ψ₂ + K) = 1 := by
  intro c K Ψ₁ Ψ₂ gInvPrinted
  have hp : gInvPrinted 0 1 = -4 / 3 := by
    dsimp only [gInvPrinted, c, K, Ψ₁, Ψ₂]; rw [mat2_zero_one]; norm_num
  have ht : acousticInvMetric c Ψ₁ (Ψ₂ + K) 0 1 = 4 / 3 := by
    rw [acousticInvMetric_def, mat2_zero_one]; dsimp only [c, K, Ψ₁, Ψ₂]; norm_num
  have hprod : (acousticMetric c Ψ₁ (Ψ₂ + K) * gInvPrinted) 0 1 = 24 / 13 := by
    rw [acousticMetric_def]
    dsimp only [gInvPrinted, c, K, Ψ₁, Ψ₂]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2_zero_zero, mat2_zero_one, mat2_one_one]
    norm_num
  refine ⟨hp, ht, by rw [hp, ht]; norm_num, by rw [hprod]; norm_num,
    acousticMetric_mul_acousticInvMetric
      (by intro h; dsimp only [c] at h; norm_num at h)
      (by intro h; dsimp only [c, Ψ₁] at h; norm_num at h)
      (by intro h; dsimp only [c, K, Ψ₁, Ψ₂] at h; norm_num at h)⟩

end Section6Counterexamples

end Papers.arxiv_2312_17408
