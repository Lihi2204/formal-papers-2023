module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingyang Chen, Yuncong Li, Miaowen Wen,
   Duoying Zhang, Bingli Jiao, Zhiguo Ding, Theodoros A. Tsiftsis, H. Vincent Poor,
   "Next-Generation Full Duplex Networking System Empowered by Reconfigurable Intelligent
   Surfaces", arXiv:2305.01341 (v1), https://arxiv.org/abs/2305.01341v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01341.Wmmse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Order.IntermediateValue

/-!
# Deployment Channel Model, Reflected-Link Path-Loss Analysis, and Joint Non-Vacuity Witness

Large-scale distance-dependent path loss, uniform linear array (ULA) steering vectors, rank-one
line-of-sight (LoS) channel matrices, and Rician small-scale fading; analytical characterization
and corrected local-extremum analysis of the cell-1 reflected-link path loss as the RIS moves
along the cell axis; and an explicit non-degenerate multi-cell, multi-user, multi-antenna,
multi-stream RIS network instance certifying joint satisfiability and strictly positive achievable
sum rate under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_01341.pathLossDb`, `Papers.arxiv_2305_01341.pathLossDb_strictAntiOn`,
  `Papers.arxiv_2305_01341.pathLossDb_antitone`: large-scale path loss in dB and its strict
  monotonicity in Euclidean distance.
* `Papers.arxiv_2305_01341.ulaSteeringVec`, `Papers.arxiv_2305_01341.ulaSteeringVec_norm_entry`,
  `Papers.arxiv_2305_01341.ulaSteeringVec_norm_sq_sum`,
  `Papers.arxiv_2305_01341.ulaSteeringVec_halfWavelength`: ULA array response vectors, unit
  entry modulus, squared norm sum, and half-wavelength specialization.
* `Papers.arxiv_2305_01341.losChannelMatrix`,
  `Papers.arxiv_2305_01341.re_trace_losChannelMatrix_mul_conjTranspose`,
  `Papers.arxiv_2305_01341.ricianChannel`,
  `Papers.arxiv_2305_01341.ricianChannel_power_weights`,
  `Papers.arxiv_2305_01341.ricianChannel_zero`: rank-one LoS outer-product channel matrix,
  Frobenius energy $D_r D_t$, Rician fading combination, power normalization, and Rayleigh limit.
* `Papers.arxiv_2305_01341.bsRisDist`, `Papers.arxiv_2305_01341.risUserDist`,
  `Papers.arxiv_2305_01341.risUserDistLiteral`, `Papers.arxiv_2305_01341.directBs1DlCenterDist`,
  `Papers.arxiv_2305_01341.directBs1DlCenterPathLoss_approx`,
  `Papers.arxiv_2305_01341.reflectedPathLossDb`,
  `Papers.arxiv_2305_01341.reflectedPathLossDb_at_350_alpha_22_approx`,
  `Papers.arxiv_2305_01341.reflectedPathLossDb_at_350_alpha_28_approx`,
  `Papers.arxiv_2305_01341.reflectedPathLossDb_at_350_lt_direct`,
  `Papers.arxiv_2305_01341.distProdSq`, `Papers.arxiv_2305_01341.distProdSqDeriv`,
  `Papers.arxiv_2305_01341.hasDerivAt_distProdSq`: 3D BS-RIS, RIS-user, and BS1-to-user
  distances, certified numerical path-loss bounds at `(350, 0, 15)`, squared distance product,
  and its exact cubic derivative.
* `Papers.arxiv_2305_01341.risUserDistLiteral_ne_true_at_150`,
  `Papers.arxiv_2305_01341.risUserDistLiteral_ne_true_at_50`,
  `Papers.arxiv_2305_01341.distProdSqDeriv_pos_on_50_100`,
  `Papers.arxiv_2305_01341.distProdSqDeriv_neg_on_200_250`,
  `Papers.arxiv_2305_01341.exists_local_max_distProdSq_near_158`,
  `Papers.arxiv_2305_01341.exists_local_min_distProdSq_near_290`,
  `Papers.arxiv_2305_01341.reflectedPathLossDb_158_lt_290`,
  `Papers.arxiv_2305_01341.reflectedPathLossDb_290_lt_50`,
  `Papers.arxiv_2305_01341.reflectedPathLossDb_350_lt_158`,
  `Papers.arxiv_2305_01341.reflectedPathLossDb_piecewise_mono_on_50_350`,
  `Papers.arxiv_2305_01341.reflectedPathLossDb_global_extrema_on_50_350`: counterexamples to
  the literal printed RIS-user distance formula and inverted extremum claims, together with the
  complete stationary-point, piecewise-monotonicity, and global extremum characterization of
  `reflectedPathLossDb` on `[50, 350]`.
* `Papers.arxiv_2305_01341.dlRate_pos_of_mul_ne_zero`,
  `Papers.arxiv_2305_01341.ulRate_pos_of_mul_ne_zero`,
  `Papers.arxiv_2305_01341.witnessDims`, `Papers.arxiv_2305_01341.witnessChannels`,
  `Papers.arxiv_2305_01341.witnessNoiseAndSic`, `Papers.arxiv_2305_01341.witnessPrecoder`,
  `Papers.arxiv_2305_01341.witnessPhase`, `Papers.arxiv_2305_01341.witness_joint_nonvacuity`:
  strict positivity of MIMO link rates for non-zero effective signal matrices and explicit
  `L = 2`, `K_d = K_u = 2`, `2 × 2` MIMO, `M = 2` RIS joint non-vacuity witness.

## Source correspondence

Formalized from `arXiv:2305.01341v1` (`TWC.tex`):

* Section V-A (`TWC.tex`, lines 732–748, equations (52)–(54)): `pathLossDb`, `pathLossDb_antitone`,
  `ulaSteeringVec`, `ulaSteeringVec_halfWavelength`, `losChannelMatrix`, `ricianChannel`,
  `ricianChannel_power_weights`, `ricianChannel_zero`.
* Section V-B (`TWC.tex`, line 823): `directBs1DlCenterDist`, `directBs1DlCenterPathLoss_approx`,
  `reflectedPathLossDb_at_350_alpha_22_approx`, `reflectedPathLossDb_at_350_alpha_28_approx`,
  `reflectedPathLossDb_at_350_lt_direct`.
* Section V-B (`TWC.tex`, line 855): `bsRisDist`, `risUserDist`, `risUserDistLiteral`,
  `reflectedPathLossDb`, `distProdSq`, `distProdSqDeriv`, `hasDerivAt_distProdSq`,
  `distProdSqDeriv_pos_on_50_100`, `distProdSqDeriv_neg_on_200_250`,
  `exists_local_max_distProdSq_near_158`, `exists_local_min_distProdSq_near_290`,
  `reflectedPathLossDb_158_lt_290`, `reflectedPathLossDb_290_lt_50`,
  `reflectedPathLossDb_350_lt_158`, `reflectedPathLossDb_piecewise_mono_on_50_350`,
  `reflectedPathLossDb_global_extrema_on_50_350`.
* Sections II & V intended-domain non-vacuity: `witnessDims`, `witnessChannels`,
  `witnessNoiseAndSic`, `witnessPrecoder`, `witnessPhase`, `witness_joint_nonvacuity`.

## Formalization notes

* In `TWC.tex` line 855 (`arXiv:2305.01341v1`), the RIS-to-user Euclidean distance is printed as
  $d_{R, U} = \sqrt{(x_{\mathrm{RIS}} - 300) + (15 - 1.5)^2 + 50^2}$, omitting the square on
  $(x_{\mathrm{RIS}} - 300)$; `risUserDistLiteral_ne_true_at_150` and
  `risUserDistLiteral_ne_true_at_50` certify that this literal expression disagrees with the 3D
  Euclidean distance `risUserDist`.
* In `TWC.tex` line 855 (`arXiv:2305.01341v1`), using the true 3D Euclidean distances, the text
  states that $PL_{\mathrm{RIS}} = 2 \rho_0 - 10 \alpha_R \log_{10}(d_{B, R} d_{R, U})$ achieves
  its maximum at $x_{\mathrm{RIS}} = 158.7888\text{ m}$ and minimum at
  $x_{\mathrm{RIS}} = 290.4796\text{ m}$. Because $-\log_{10}$ reverses orientation for
  $\alpha_R > 0$, the stationary point $x_1 \in (158.788, 158.789)$ of `distProdSq` is a strict
  local **minimum** of `reflectedPathLossDb` (`exists_local_max_distProdSq_near_158`), whereas
  $x_2 \in (290.479, 290.480)$ is a strict local **maximum** of `reflectedPathLossDb`
  (`exists_local_min_distProdSq_near_290`), with
  `reflectedPathLossDb rho0 alphaR 350 < reflectedPathLossDb rho0 alphaR 158.7888 <
  reflectedPathLossDb rho0 alphaR 290.4796 < reflectedPathLossDb rho0 alphaR 50`
  (`reflectedPathLossDb_350_lt_158`, `reflectedPathLossDb_158_lt_290`,
  `reflectedPathLossDb_290_lt_50`). Moreover, `distProdSqDeriv_pos_on_50_100` and
  `distProdSqDeriv_neg_on_200_250` establish that $x_1$ and $x_2$ are the unique stationary points
  on $[50, 350]$, that `reflectedPathLossDb rho0 alphaR` is strictly decreasing on $[50, x_1]$,
  strictly increasing on $[x_1, x_2]$, and strictly decreasing on $[x_2, 350]$
  (`reflectedPathLossDb_piecewise_mono_on_50_350`), and that on $[50, 350]$ neither interior point
  is a global extremum: $x = 50$ is the strict global maximum and $x = 350$ is the strict global
  minimum (`reflectedPathLossDb_global_extrema_on_50_350`).
* In `TWC.tex` line 823 (`arXiv:2305.01341v1`), at RIS coordinate `(350, 0, 15)`,
  `directBs1DlCenterPathLoss_approx`, `reflectedPathLossDb_at_350_alpha_22_approx`,
  `reflectedPathLossDb_at_350_alpha_28_approx`, and `reflectedPathLossDb_at_350_lt_direct` certify
  the reported direct path loss ($\approx -123.19\text{ dB}$) and reflected double-fading path
  losses ($\approx -156.84\text{ dB}$ at $\alpha_R = 2.2$ and $\approx -183.25\text{ dB}$ at
  $\alpha_R = 2.8$). See `Papers/arxiv_2305_01341/README.md` (`## Formalization Notes`).
-/

public section

open scoped Matrix ComplexOrder BigOperators

namespace Papers.arxiv_2305_01341

/-! ### 1. Simulation Channel Model: Path Loss, ULA Steering Vectors, and Rician Fading -/

section ChannelModel

/-- Large-scale path loss in dB at Euclidean distance `dist` relative to reference distance `d0`,
reference gain `rho0`, and path-loss exponent `alpha`:
$\mathrm{PL}(d) = \rho_0 - 10 \alpha \log_{10}(d / d_0)$. -/
noncomputable def pathLossDb (rho0 alpha d0 dist : ℝ) : ℝ :=
  rho0 - 10 * alpha * Real.logb 10 (dist / d0)

theorem pathLossDb_def (rho0 alpha d0 dist : ℝ) :
    pathLossDb rho0 alpha d0 dist = rho0 - 10 * alpha * Real.logb 10 (dist / d0) := by rfl

/-- At the reference distance `dist = d0 > 0`, `pathLossDb` equals `rho0`. -/
@[simp]
theorem pathLossDb_self (rho0 alpha : ℝ) {d0 : ℝ} (hd0 : d0 ≠ 0) :
    pathLossDb rho0 alpha d0 d0 = rho0 := by
  rw [pathLossDb_def, div_self hd0, Real.logb_one, mul_zero, sub_zero]

/-- Strict decrease of `pathLossDb` with respect to distance on `(0, ∞)` when `alpha > 0` and
`d0 > 0`. -/
theorem pathLossDb_strictAntiOn (rho0 : ℝ) {alpha d0 : ℝ} (halpha : 0 < alpha) (hd0 : 0 < d0) :
    StrictAntiOn (pathLossDb rho0 alpha d0) (Set.Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  rw [Set.mem_Ioi] at hd₁ hd₂
  rw [pathLossDb_def, pathLossDb_def]
  have hdiv_pos : 0 < d₁ / d0 := div_pos hd₁ hd0
  have hdiv_lt : d₁ / d0 < d₂ / d0 := div_lt_div_of_pos_right hlt hd0
  have hlog : Real.logb 10 (d₁ / d0) < Real.logb 10 (d₂ / d0) :=
    (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 10)) hdiv_pos (div_pos hd₂ hd0) hdiv_lt
  have hmul : 10 * alpha * Real.logb 10 (d₁ / d0) < 10 * alpha * Real.logb 10 (d₂ / d0) :=
    mul_lt_mul_of_pos_left hlog (by positivity)
  linarith

/-- Antitonicity of `pathLossDb` with respect to distance on `(0, ∞)` when `alpha > 0` and
`d0 > 0`. -/
theorem pathLossDb_antitone (rho0 : ℝ) {alpha d0 : ℝ} (halpha : 0 < alpha) (hd0 : 0 < d0) :
    AntitoneOn (pathLossDb rho0 alpha d0) (Set.Ioi 0) :=
  (pathLossDb_strictAntiOn rho0 halpha hd0).antitoneOn

/-- Uniform linear array (ULA) steering vector $\mathbf{a}_D(\vartheta) \in \mathbb{C}^D$ with
wavelength `lam`, inter-element spacing `da`, and angle `angle`:
$[\mathbf{a}_D(\vartheta)]_k = \exp(j \frac{2\pi}{\lambda} k d_a \sin \vartheta)$. -/
noncomputable def ulaSteeringVec (D : ℕ) (lam da angle : ℝ) : Fin D → ℂ :=
  fun k : Fin D ↦ Complex.exp
    (((2 * Real.pi / lam * ((k : ℕ) : ℝ) * da * Real.sin angle : ℝ) : ℂ) * Complex.I)

theorem ulaSteeringVec_def (D : ℕ) (lam da angle : ℝ) :
    ulaSteeringVec D lam da angle = fun k : Fin D ↦
      Complex.exp (((2 * Real.pi / lam * ((k : ℕ) : ℝ) * da * Real.sin angle : ℝ) : ℂ) *
        Complex.I) := by
  rfl

@[simp, grind =]
theorem ulaSteeringVec_apply (D : ℕ) (lam da angle : ℝ) (k : Fin D) :
    ulaSteeringVec D lam da angle k =
      Complex.exp (((2 * Real.pi / lam * ((k : ℕ) : ℝ) * da * Real.sin angle : ℝ) : ℂ) *
        Complex.I) := by
  rfl

/-- Initial reference antenna element (`k = 0`) of any ULA steering vector has unit phase `1`. -/
theorem ulaSteeringVec_zero (D : ℕ) (lam da angle : ℝ) :
    ulaSteeringVec (D + 1) lam da angle 0 = 1 := by
  simp [ulaSteeringVec_apply]

/-- Every entry of `ulaSteeringVec` has unit modulus. -/
theorem ulaSteeringVec_norm_entry (D : ℕ) (lam da angle : ℝ) (k : Fin D) :
    ‖ulaSteeringVec D lam da angle k‖ = 1 := by
  rw [ulaSteeringVec_apply]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Every ULA steering vector satisfies `IsUnitModulusPhase`. -/
theorem isUnitModulusPhase_ulaSteeringVec (D : ℕ) (lam da angle : ℝ) :
    IsUnitModulusPhase (ulaSteeringVec D lam da angle) :=
  (isUnitModulusPhase_iff _).mpr fun k ↦ ulaSteeringVec_norm_entry D lam da angle k

/-- Sum of squared entry norms of a `D`-element ULA steering vector equals `D`. -/
theorem ulaSteeringVec_norm_sq_sum (D : ℕ) (lam da angle : ℝ) :
    ∑ k : Fin D, ‖ulaSteeringVec D lam da angle k‖ ^ 2 = (D : ℝ) := by
  simp only [ulaSteeringVec_norm_entry, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Under half-wavelength antenna spacing `da = lam / 2` with `lam ≠ 0`, the ULA steering phase
reduces to $\exp(j \pi k \sin \vartheta)$. -/
theorem ulaSteeringVec_halfWavelength (D : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (angle : ℝ)
    (k : Fin D) :
    ulaSteeringVec D lam (lam / 2) angle k =
      Complex.exp (((Real.pi * ((k : ℕ) : ℝ) * Real.sin angle : ℝ) : ℂ) * Complex.I) := by
  rw [ulaSteeringVec_apply]
  congr 2
  push_cast
  field_simp [hlam]

/-- Deterministic rank-one line-of-sight (LoS) MIMO channel matrix
$\tilde{\mathbf{H}}^{\mathrm{LoS}} = \mathbf{a}_{D_r}(\vartheta) \mathbf{a}_{D_t}^H(\psi)$. -/
noncomputable def losChannelMatrix (Dr Dt : ℕ) (lam da aoa aod : ℝ) :
    Matrix (Fin Dr) (Fin Dt) ℂ :=
  Matrix.vecMulVec (ulaSteeringVec Dr lam da aoa) (star (ulaSteeringVec Dt lam da aod))

theorem losChannelMatrix_def (Dr Dt : ℕ) (lam da aoa aod : ℝ) :
    losChannelMatrix Dr Dt lam da aoa aod =
      Matrix.vecMulVec (ulaSteeringVec Dr lam da aoa) (star (ulaSteeringVec Dt lam da aod)) := by
  rfl

@[simp, grind =]
theorem losChannelMatrix_apply (Dr Dt : ℕ) (lam da aoa aod : ℝ) (r : Fin Dr) (t : Fin Dt) :
    losChannelMatrix Dr Dt lam da aoa aod r t =
      ulaSteeringVec Dr lam da aoa r * star (ulaSteeringVec Dt lam da aod t) := by
  rfl

/-- Every entry of `losChannelMatrix` has unit modulus. -/
theorem norm_losChannelMatrix_entry (Dr Dt : ℕ) (lam da aoa aod : ℝ) (r : Fin Dr) (t : Fin Dt) :
    ‖losChannelMatrix Dr Dt lam da aoa aod r t‖ = 1 := by
  rw [losChannelMatrix_apply, norm_mul, norm_star, ulaSteeringVec_norm_entry,
    ulaSteeringVec_norm_entry, mul_one]

/-- Squared Frobenius norm $\mathrm{Re}\,\mathrm{Tr}(\mathbf{H} \mathbf{H}^H)$ of the
`Dr × Dt` LoS channel matrix equals `Dr * Dt`. -/
theorem re_trace_losChannelMatrix_mul_conjTranspose (Dr Dt : ℕ) (lam da aoa aod : ℝ) :
    Complex.re (losChannelMatrix Dr Dt lam da aoa aod *
      (losChannelMatrix Dr Dt lam da aoa aod)ᴴ).trace = (Dr : ℝ) * (Dt : ℝ) := by
  rw [re_trace_mul_conjTranspose_eq_sum_norm_sq]
  simp only [norm_losChannelMatrix_entry, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Small-scale Rician fading channel matrix combining deterministic LoS component `hLos` and
Rayleigh NLoS component `hNlos` with Rician factor `κ`:
$\tilde{\mathbf{H}} = \sqrt{\frac{\kappa}{\kappa + 1}}\,\tilde{\mathbf{H}}^{\mathrm{LoS}} +
\sqrt{\frac{1}{\kappa + 1}}\,\tilde{\mathbf{H}}^{\mathrm{NLoS}}$. -/
noncomputable def ricianChannel {Dr Dt : ℕ} (κ : ℝ)
    (hLos hNlos : Matrix (Fin Dr) (Fin Dt) ℂ) : Matrix (Fin Dr) (Fin Dt) ℂ :=
  ((Real.sqrt (κ / (κ + 1)) : ℝ) : ℂ) • hLos + ((Real.sqrt (1 / (κ + 1)) : ℝ) : ℂ) • hNlos

theorem ricianChannel_def {Dr Dt : ℕ} (κ : ℝ) (hLos hNlos : Matrix (Fin Dr) (Fin Dt) ℂ) :
    ricianChannel κ hLos hNlos =
      ((Real.sqrt (κ / (κ + 1)) : ℝ) : ℂ) • hLos +
        ((Real.sqrt (1 / (κ + 1)) : ℝ) : ℂ) • hNlos := by rfl

@[simp, grind =]
theorem ricianChannel_apply {Dr Dt : ℕ} (κ : ℝ) (hLos hNlos : Matrix (Fin Dr) (Fin Dt) ℂ)
    (r : Fin Dr) (t : Fin Dt) :
    ricianChannel κ hLos hNlos r t =
      ((Real.sqrt (κ / (κ + 1)) : ℝ) : ℂ) * hLos r t +
        ((Real.sqrt (1 / (κ + 1)) : ℝ) : ℂ) * hNlos r t := by rfl

/-- Unit total power normalization of the Rician LoS and NLoS amplitude weights for `κ ≥ 0`. -/
theorem ricianChannel_power_weights {κ : ℝ} (hκ : 0 ≤ κ) :
    Real.sqrt (κ / (κ + 1)) ^ 2 + Real.sqrt (1 / (κ + 1)) ^ 2 = 1 := by
  have hden : 0 < κ + 1 := by linarith
  rw [Real.sq_sqrt (div_nonneg hκ hden.le), Real.sq_sqrt (div_nonneg zero_le_one hden.le),
    ← add_div, div_self hden.ne']

/-- When the Rician factor is `κ = 0`, `ricianChannel` reduces to pure Rayleigh NLoS fading. -/
@[simp]
theorem ricianChannel_zero {Dr Dt : ℕ} (hLos hNlos : Matrix (Fin Dr) (Fin Dt) ℂ) :
    ricianChannel 0 hLos hNlos = hNlos := by
  rw [ricianChannel_def]
  simp

end ChannelModel

/-! ### 2. Reflected-Link Path-Loss Analysis and Extremum Characterization -/

section ReflectedLinkAnalysis

/-- 3D Euclidean distance $d_{B, R}(x) = \sqrt{x^2 + (30 - 15)^2}$ between BS 1 at `(0, 0, 30)`
and the RIS at `(x, 0, 15)`. -/
noncomputable def bsRisDist (x : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + (30 - 15) ^ 2)

theorem bsRisDist_def (x : ℝ) :
    bsRisDist x = Real.sqrt (x ^ 2 + (30 - 15) ^ 2) := by rfl

theorem bsRisDist_pos (x : ℝ) : 0 < bsRisDist x := by
  rw [bsRisDist_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- True 3D Euclidean distance $d_{R, U}(x) = \sqrt{(x - 300)^2 + (15 - 1.5)^2 + 50^2}$ between
the RIS at `(x, 0, 15)` and the cell-1 user cluster center at `(300, 50, 1.5)`. -/
noncomputable def risUserDist (x : ℝ) : ℝ :=
  Real.sqrt ((x - 300) ^ 2 + (15 - 1.5) ^ 2 + 50 ^ 2)

theorem risUserDist_def (x : ℝ) :
    risUserDist x = Real.sqrt ((x - 300) ^ 2 + (15 - 1.5) ^ 2 + 50 ^ 2) := by rfl

theorem risUserDist_pos (x : ℝ) : 0 < risUserDist x := by
  rw [risUserDist_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Literal printed RIS-to-user expression $\sqrt{(x - 300) + (15 - 1.5)^2 + 50^2}$ omitting the
square on $(x - 300)$. -/
noncomputable def risUserDistLiteral (x : ℝ) : ℝ :=
  Real.sqrt ((x - 300) + (15 - 1.5) ^ 2 + 50 ^ 2)

theorem risUserDistLiteral_def (x : ℝ) :
    risUserDistLiteral x = Real.sqrt ((x - 300) + (15 - 1.5) ^ 2 + 50 ^ 2) := by rfl

/-- At `x = 150`, the literal un-squared expression `risUserDistLiteral` disagrees with the true
3D Euclidean distance `risUserDist`. -/
theorem risUserDistLiteral_ne_true_at_150 :
    risUserDistLiteral 150 ≠ risUserDist 150 := by
  rw [risUserDistLiteral_def, risUserDist_def]
  intro h
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- At `x = 50`, the literal un-squared expression `risUserDistLiteral` disagrees with the true
3D Euclidean distance `risUserDist`. -/
theorem risUserDistLiteral_ne_true_at_50 :
    risUserDistLiteral 50 ≠ risUserDist 50 := by
  rw [risUserDistLiteral_def, risUserDist_def]
  intro h
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Large-scale channel gain (in dB) of the cascaded BS-RIS-user reflected link:
$\mathrm{PL}_{\mathrm{RIS}}(x) = 2 \rho_0 - 10 \alpha_R \log_{10}(d_{B, R}(x)\,d_{R, U}(x))$. -/
noncomputable def reflectedPathLossDb (rho0 alphaR x : ℝ) : ℝ :=
  2 * rho0 - 10 * alphaR * Real.logb 10 (bsRisDist x * risUserDist x)

theorem reflectedPathLossDb_def (rho0 alphaR x : ℝ) :
    reflectedPathLossDb rho0 alphaR x =
      2 * rho0 - 10 * alphaR * Real.logb 10 (bsRisDist x * risUserDist x) := by rfl

/-- `reflectedPathLossDb` equals the sum of the unit-reference BS-RIS and RIS-user path losses in
dB. -/
theorem reflectedPathLossDb_eq_add_pathLossDb (rho0 alphaR x : ℝ) :
    reflectedPathLossDb rho0 alphaR x =
      pathLossDb rho0 alphaR 1 (bsRisDist x) + pathLossDb rho0 alphaR 1 (risUserDist x) := by
  rw [reflectedPathLossDb_def, pathLossDb_def, pathLossDb_def, div_one, div_one,
    Real.logb_mul (bsRisDist_pos x).ne' (risUserDist_pos x).ne']
  ring

/-- Exact squared distance product
$g(x) = d_{B, R}(x)^2 d_{R, U}(x)^2 = (x^2 + 225)((x - 300)^2 + \frac{10729}{4})$. -/
noncomputable def distProdSq (x : ℝ) : ℝ :=
  (x ^ 2 + 225) * ((x - 300) ^ 2 + 10729 / 4)

theorem distProdSq_def (x : ℝ) :
    distProdSq x = (x ^ 2 + 225) * ((x - 300) ^ 2 + 10729 / 4) := by rfl

theorem distProdSq_pos (x : ℝ) : 0 < distProdSq x := by
  rw [distProdSq_def]
  positivity

/-- The distance product $d_{B, R}(x)\,d_{R, U}(x)$ equals $\sqrt{g(x)}$. -/
theorem bsRisDist_mul_risUserDist_eq_sqrt_distProdSq (x : ℝ) :
    bsRisDist x * risUserDist x = Real.sqrt (distProdSq x) := by
  rw [bsRisDist_def, risUserDist_def, distProdSq_def, ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- Exact representation $\mathrm{PL}_{\mathrm{RIS}}(x) = 2 \rho_0 - 5 \alpha_R \log_{10} g(x)$. -/
theorem reflectedPathLossDb_eq_of_distProdSq (rho0 alphaR x : ℝ) :
    reflectedPathLossDb rho0 alphaR x =
      2 * rho0 - 5 * alphaR * Real.logb 10 (distProdSq x) := by
  rw [reflectedPathLossDb_def, bsRisDist_mul_risUserDist_eq_sqrt_distProdSq]
  have hlog : Real.logb 10 (distProdSq x) = 2 * Real.logb 10 (Real.sqrt (distProdSq x)) := by
    conv_lhs => rw [← Real.sq_sqrt (distProdSq_pos x).le]
    rw [Real.logb_pow]
    norm_num
  rw [hlog]
  ring

/-- Order-reversing equivalence between `reflectedPathLossDb` and `distProdSq` for `alphaR > 0`:
$\mathrm{PL}_{\mathrm{RIS}}(x) < \mathrm{PL}_{\mathrm{RIS}}(y) \iff g(y) < g(x)$. -/
theorem reflectedPathLossDb_lt_iff (rho0 : ℝ) {alphaR : ℝ} (halpha : 0 < alphaR) (x y : ℝ) :
    reflectedPathLossDb rho0 alphaR x < reflectedPathLossDb rho0 alphaR y ↔
      distProdSq y < distProdSq x := by
  rw [reflectedPathLossDb_eq_of_distProdSq, reflectedPathLossDb_eq_of_distProdSq]
  have hmono := Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 10)
  have hlog : Real.logb 10 (distProdSq y) < Real.logb 10 (distProdSq x) ↔
      distProdSq y < distProdSq x :=
    ⟨fun h ↦ by
      by_contra hle
      push Not at hle
      rcases hle.eq_or_lt with heq | hlt
      · rw [heq] at h; exact lt_irrefl _ h
      · exact lt_asymm h (hmono (distProdSq_pos x) (distProdSq_pos y) hlt),
     fun h ↦ hmono (distProdSq_pos y) (distProdSq_pos x) h⟩
  constructor
  · intro h
    have hmul : 5 * alphaR * Real.logb 10 (distProdSq y) <
        5 * alphaR * Real.logb 10 (distProdSq x) := by linarith
    exact hlog.mp (lt_of_mul_lt_mul_left hmul (by positivity))
  · intro h
    have hmul : 5 * alphaR * Real.logb 10 (distProdSq y) <
        5 * alphaR * Real.logb 10 (distProdSq x) :=
      mul_lt_mul_of_pos_left (hlog.mpr h) (by positivity)
    linarith

/-- Exact cubic derivative $g'(x) = 4 x^3 - 1800 x^2 + 185814.5 x - 135000$ of `distProdSq`. -/
noncomputable def distProdSqDeriv (x : ℝ) : ℝ :=
  4 * x ^ 3 - 1800 * x ^ 2 + 185814.5 * x - 135000

theorem distProdSqDeriv_def (x : ℝ) :
    distProdSqDeriv x = 4 * x ^ 3 - 1800 * x ^ 2 + 185814.5 * x - 135000 := by rfl

/-- `distProdSq` has exact derivative `distProdSqDeriv x` at every `x : ℝ`. -/
theorem hasDerivAt_distProdSq (x : ℝ) : HasDerivAt distProdSq (distProdSqDeriv x) x := by
  have hpoly : distProdSq = fun t : ℝ ↦
      t ^ 4 - 600 * t ^ 3 + (371629 / 4 : ℝ) * t ^ 2 - 135000 * t + 83414025 / 4 := by
    funext t
    rw [distProdSq_def]
    ring
  rw [hpoly, distProdSqDeriv_def]
  have hd : HasDerivAt (fun t : ℝ ↦
      t ^ 4 - 600 * t ^ 3 + (371629 / 4 : ℝ) * t ^ 2 - 135000 * t + 83414025 / 4)
      (4 * x ^ (4 - 1) - 600 * (3 * x ^ (3 - 1)) +
        (371629 / 4 : ℝ) * (2 * x ^ (2 - 1)) - 135000 * 1 + 0) x := by
    refine (((((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 3 x).const_mul 600)).add
      ((hasDerivAt_pow 2 x).const_mul (371629 / 4 : ℝ))).sub
      ((hasDerivAt_id x).const_mul 135000)).add (hasDerivAt_const x (83414025 / 4 : ℝ)))
  convert hd using 1
  ring

private lemma hasDerivAt_distProdSqDeriv (x : ℝ) :
    HasDerivAt distProdSqDeriv (12 * (x - 150) ^ 2 - 168371 / 2) x := by
  have hpoly : distProdSqDeriv = fun t : ℝ ↦
      4 * t ^ 3 - 1800 * t ^ 2 + (371629 / 2 : ℝ) * t - 135000 := by
    funext t
    rw [distProdSqDeriv_def]
    ring
  rw [hpoly]
  have hd : HasDerivAt (fun t : ℝ ↦
      4 * t ^ 3 - 1800 * t ^ 2 + (371629 / 2 : ℝ) * t - 135000)
      (4 * (3 * x ^ (3 - 1)) - 1800 * (2 * x ^ (2 - 1)) +
        (371629 / 2 : ℝ) * 1 - 0) x := by
    refine ((((hasDerivAt_pow 3 x).const_mul 4).sub
      ((hasDerivAt_pow 2 x).const_mul 1800)).add
      ((hasDerivAt_id x).const_mul (371629 / 2 : ℝ))).sub (hasDerivAt_const x 135000)
  convert hd using 1
  ring

private lemma strictAntiOn_distProdSqDeriv_Icc_100_200 :
    StrictAntiOn distProdSqDeriv (Set.Icc 100 200) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 100 200) ?_ fun x hx ↦ ?_
  · exact fun x _ ↦ (hasDerivAt_distProdSqDeriv x).continuousAt.continuousWithinAt
  · rw [interior_Icc] at hx
    rw [(hasDerivAt_distProdSqDeriv x).deriv]
    have hsq : (x - 150) ^ 2 < 2500 := by nlinarith [hx.1, hx.2]
    linarith

private lemma strictMonoOn_distProdSqDeriv_Icc_250_350 :
    StrictMonoOn distProdSqDeriv (Set.Icc 250 350) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 250 350) ?_ fun x hx ↦ ?_
  · exact fun x _ ↦ (hasDerivAt_distProdSqDeriv x).continuousAt.continuousWithinAt
  · rw [interior_Icc] at hx
    rw [(hasDerivAt_distProdSqDeriv x).deriv]
    have hsq : (10000 : ℝ) < (x - 150) ^ 2 := by nlinarith [hx.1, hx.2]
    linarith

/-- Unique stationary point $x_1 \in (158.788, 158.789)$ of `distProdSq` on `[100, 200]`:
`distProdSq` attains a strict local **maximum** at $x_1$, so for `alphaR > 0`,
`reflectedPathLossDb rho0 alphaR` attains a strict local **minimum** at $x_1$. -/
theorem exists_local_max_distProdSq_near_158 :
    ∃ x₁ ∈ Set.Ioo (158.788 : ℝ) 158.789,
      distProdSqDeriv x₁ = 0 ∧
      (∀ y ∈ Set.Icc (100 : ℝ) 200, distProdSqDeriv y = 0 → y = x₁) ∧
      IsLocalMax distProdSq x₁ ∧
      (∀ y ∈ Set.Ioo (100 : ℝ) 200, y ≠ x₁ → distProdSq y < distProdSq x₁) ∧
      ∀ rho0 {alphaR : ℝ}, 0 < alphaR →
        IsLocalMin (reflectedPathLossDb rho0 alphaR) x₁ ∧
        ∀ y ∈ Set.Ioo (100 : ℝ) 200, y ≠ x₁ →
          reflectedPathLossDb rho0 alphaR x₁ < reflectedPathLossDb rho0 alphaR y := by
  have ha_pos : 0 < distProdSqDeriv 158.788 := by
    rw [distProdSqDeriv_def]; norm_num
  have hb_neg : distProdSqDeriv 158.789 < 0 := by
    rw [distProdSqDeriv_def]; norm_num
  have hcont : ContinuousOn distProdSqDeriv (Set.Icc 158.788 158.789) :=
    fun x _ ↦ (hasDerivAt_distProdSqDeriv x).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (distProdSqDeriv 158.789) (distProdSqDeriv 158.788) :=
    ⟨hb_neg.le, ha_pos.le⟩
  obtain ⟨x₁, hx₁_Icc, hx₁_zero⟩ :=
    intermediate_value_Icc' (by norm_num : (158.788 : ℝ) ≤ 158.789) hcont h0_mem
  have hx₁_Ioo : x₁ ∈ Set.Ioo (158.788 : ℝ) 158.789 := by
    refine ⟨lt_of_le_of_ne hx₁_Icc.1 ?_, lt_of_le_of_ne hx₁_Icc.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  have hx₁_big : x₁ ∈ Set.Icc (100 : ℝ) 200 :=
    ⟨by linarith [hx₁_Ioo.1], by linarith [hx₁_Ioo.2]⟩
  have huniq : ∀ y ∈ Set.Icc (100 : ℝ) 200, distProdSqDeriv y = 0 → y = x₁ := by
    intro y hy hy0
    rcases lt_trichotomy y x₁ with hlt | rfl | hgt
    · have := strictAntiOn_distProdSqDeriv_Icc_100_200 hy hx₁_big hlt
      linarith
    · rfl
    · have := strictAntiOn_distProdSqDeriv_Icc_100_200 hx₁_big hy hgt
      linarith
  have hleft : StrictMonoOn distProdSq (Set.Icc 100 x₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 100 x₁)
      (fun x _ ↦ (hasDerivAt_distProdSq x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_distProdSq x).deriv, ← hx₁_zero]
    exact strictAntiOn_distProdSqDeriv_Icc_100_200
      ⟨hx.1.le, le_trans hx.2.le hx₁_big.2⟩ hx₁_big hx.2
  have hright : StrictAntiOn distProdSq (Set.Icc x₁ 200) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc x₁ 200)
      (fun x _ ↦ (hasDerivAt_distProdSq x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_distProdSq x).deriv, ← hx₁_zero]
    exact strictAntiOn_distProdSqDeriv_Icc_100_200 hx₁_big
      ⟨le_trans hx₁_big.1 hx.1.le, hx.2.le⟩ hx.1
  have hdom : ∀ y ∈ Set.Ioo (100 : ℝ) 200, y ≠ x₁ → distProdSq y < distProdSq x₁ := by
    intro y hy hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hleft ⟨hy.1.le, hlt.le⟩ ⟨by linarith [hx₁_Ioo.1], le_rfl⟩ hlt
    · exact hright ⟨le_rfl, by linarith [hx₁_Ioo.2]⟩ ⟨hgt.le, hy.2.le⟩ hgt
  have hnhds : Set.Ioo (100 : ℝ) 200 ∈ nhds x₁ :=
    Ioo_mem_nhds (by linarith [hx₁_Ioo.1]) (by linarith [hx₁_Ioo.2])
  have hmax : IsLocalMax distProdSq x₁ := by
    refine Filter.Eventually.mono hnhds fun y hy ↦ ?_
    rcases eq_or_ne y x₁ with rfl | hne
    · exact le_rfl
    · exact (hdom y hy hne).le
  refine ⟨x₁, hx₁_Ioo, hx₁_zero, huniq, hmax, hdom, fun rho0 alphaR halpha ↦ ⟨?_, ?_⟩⟩
  · refine Filter.Eventually.mono hnhds fun y hy ↦ ?_
    rcases eq_or_ne y x₁ with rfl | hne
    · exact le_rfl
    · exact ((reflectedPathLossDb_lt_iff rho0 halpha x₁ y).mpr (hdom y hy hne)).le
  · intro y hy hne
    exact (reflectedPathLossDb_lt_iff rho0 halpha x₁ y).mpr (hdom y hy hne)

/-- Unique stationary point $x_2 \in (290.479, 290.480)$ of `distProdSq` on `[250, 350]`:
`distProdSq` attains a strict local **minimum** at $x_2$, so for `alphaR > 0`,
`reflectedPathLossDb rho0 alphaR` attains a strict local **maximum** at $x_2$. -/
theorem exists_local_min_distProdSq_near_290 :
    ∃ x₂ ∈ Set.Ioo (290.479 : ℝ) 290.480,
      distProdSqDeriv x₂ = 0 ∧
      (∀ y ∈ Set.Icc (250 : ℝ) 350, distProdSqDeriv y = 0 → y = x₂) ∧
      IsLocalMin distProdSq x₂ ∧
      (∀ y ∈ Set.Ioo (250 : ℝ) 350, y ≠ x₂ → distProdSq x₂ < distProdSq y) ∧
      ∀ rho0 {alphaR : ℝ}, 0 < alphaR →
        IsLocalMax (reflectedPathLossDb rho0 alphaR) x₂ ∧
        ∀ y ∈ Set.Ioo (250 : ℝ) 350, y ≠ x₂ →
          reflectedPathLossDb rho0 alphaR y < reflectedPathLossDb rho0 alphaR x₂ := by
  have ha_neg : distProdSqDeriv 290.479 < 0 := by
    rw [distProdSqDeriv_def]; norm_num
  have hb_pos : 0 < distProdSqDeriv 290.480 := by
    rw [distProdSqDeriv_def]; norm_num
  have hcont : ContinuousOn distProdSqDeriv (Set.Icc 290.479 290.480) :=
    fun x _ ↦ (hasDerivAt_distProdSqDeriv x).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (distProdSqDeriv 290.479) (distProdSqDeriv 290.480) :=
    ⟨ha_neg.le, hb_pos.le⟩
  obtain ⟨x₂, hx₂_Icc, hx₂_zero⟩ :=
    intermediate_value_Icc (by norm_num : (290.479 : ℝ) ≤ 290.480) hcont h0_mem
  have hx₂_Ioo : x₂ ∈ Set.Ioo (290.479 : ℝ) 290.480 := by
    refine ⟨lt_of_le_of_ne hx₂_Icc.1 ?_, lt_of_le_of_ne hx₂_Icc.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  have hx₂_big : x₂ ∈ Set.Icc (250 : ℝ) 350 :=
    ⟨by linarith [hx₂_Ioo.1], by linarith [hx₂_Ioo.2]⟩
  have huniq : ∀ y ∈ Set.Icc (250 : ℝ) 350, distProdSqDeriv y = 0 → y = x₂ := by
    intro y hy hy0
    rcases lt_trichotomy y x₂ with hlt | rfl | hgt
    · have := strictMonoOn_distProdSqDeriv_Icc_250_350 hy hx₂_big hlt
      linarith
    · rfl
    · have := strictMonoOn_distProdSqDeriv_Icc_250_350 hx₂_big hy hgt
      linarith
  have hleft : StrictAntiOn distProdSq (Set.Icc 250 x₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 250 x₂)
      (fun x _ ↦ (hasDerivAt_distProdSq x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_distProdSq x).deriv, ← hx₂_zero]
    exact strictMonoOn_distProdSqDeriv_Icc_250_350
      ⟨hx.1.le, le_trans hx.2.le hx₂_big.2⟩ hx₂_big hx.2
  have hright : StrictMonoOn distProdSq (Set.Icc x₂ 350) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x₂ 350)
      (fun x _ ↦ (hasDerivAt_distProdSq x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_distProdSq x).deriv, ← hx₂_zero]
    exact strictMonoOn_distProdSqDeriv_Icc_250_350 hx₂_big
      ⟨le_trans hx₂_big.1 hx.1.le, hx.2.le⟩ hx.1
  have hdom : ∀ y ∈ Set.Ioo (250 : ℝ) 350, y ≠ x₂ → distProdSq x₂ < distProdSq y := by
    intro y hy hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hleft ⟨hy.1.le, hlt.le⟩ ⟨by linarith [hx₂_Ioo.1], le_rfl⟩ hlt
    · exact hright ⟨le_rfl, by linarith [hx₂_Ioo.2]⟩ ⟨hgt.le, hy.2.le⟩ hgt
  have hnhds : Set.Ioo (250 : ℝ) 350 ∈ nhds x₂ :=
    Ioo_mem_nhds (by linarith [hx₂_Ioo.1]) (by linarith [hx₂_Ioo.2])
  have hmin : IsLocalMin distProdSq x₂ := by
    refine Filter.Eventually.mono hnhds fun y hy ↦ ?_
    rcases eq_or_ne y x₂ with rfl | hne
    · exact le_rfl
    · exact (hdom y hy hne).le
  refine ⟨x₂, hx₂_Ioo, hx₂_zero, huniq, hmin, hdom, fun rho0 alphaR halpha ↦ ⟨?_, ?_⟩⟩
  · refine Filter.Eventually.mono hnhds fun y hy ↦ ?_
    rcases eq_or_ne y x₂ with rfl | hne
    · exact le_rfl
    · exact ((reflectedPathLossDb_lt_iff rho0 halpha y x₂).mpr (hdom y hy hne)).le
  · intro y hy hne
    exact (reflectedPathLossDb_lt_iff rho0 halpha y x₂).mpr (hdom y hy hne)

/-- Direct counterexample refuting the claim that `reflectedPathLossDb` is maximized at
`158.7888` and minimized at `290.4796`: for every `alphaR > 0`,
`reflectedPathLossDb rho0 alphaR 158.7888 < reflectedPathLossDb rho0 alphaR 290.4796`. -/
theorem reflectedPathLossDb_158_lt_290 (rho0 : ℝ) {alphaR : ℝ} (halpha : 0 < alphaR) :
    reflectedPathLossDb rho0 alphaR 158.7888 < reflectedPathLossDb rho0 alphaR 290.4796 := by
  rw [reflectedPathLossDb_lt_iff rho0 halpha]
  rw [distProdSq_def, distProdSq_def]
  norm_num

/-- At the left boundary `x = 50` of `[50, 350]`, `reflectedPathLossDb` strictly exceeds its
interior local maximum near `290.4796`, demonstrating that the interior stationary points are
local rather than global extrema on `[50, 350]`. -/
theorem reflectedPathLossDb_290_lt_50 (rho0 : ℝ) {alphaR : ℝ} (halpha : 0 < alphaR) :
    reflectedPathLossDb rho0 alphaR 290.4796 < reflectedPathLossDb rho0 alphaR 50 := by
  rw [reflectedPathLossDb_lt_iff rho0 halpha]
  rw [distProdSq_def, distProdSq_def]
  norm_num

/-- `distProdSqDeriv` is strictly positive throughout `[50, 100]`. -/
theorem distProdSqDeriv_pos_on_50_100 :
    ∀ x ∈ Set.Icc (50 : ℝ) 100, 0 < distProdSqDeriv x := by
  intro x hx
  rw [distProdSqDeriv_def]
  have h0 : 0 ≤ x - 50 := by linarith [hx.1]
  have h1 : x - 50 ≤ 50 := by linarith [hx.2]
  have hid : 4 * x ^ 3 - 1800 * x ^ 2 + 185814.5 * x - 135000 =
      4 * (x - 50) ^ 3 - 1200 * (x - 50) ^ 2 + 35814.5 * (x - 50) + 5155725 := by ring
  rw [hid]
  have hsq : (x - 50) ^ 2 ≤ 2500 := by nlinarith
  have hcube : 0 ≤ (x - 50) ^ 3 := pow_nonneg h0 3
  linarith

/-- `distProdSqDeriv` is strictly negative throughout `[200, 250]`. -/
theorem distProdSqDeriv_neg_on_200_250 :
    ∀ x ∈ Set.Icc (200 : ℝ) 250, distProdSqDeriv x < 0 := by
  intro x hx
  rw [distProdSqDeriv_def]
  have h0 : 0 ≤ x - 200 := by linarith [hx.1]
  have h1 : x - 200 ≤ 50 := by linarith [hx.2]
  have hid : 4 * x ^ 3 - 1800 * x ^ 2 + 185814.5 * x - 135000 =
      4 * (x - 200) ^ 3 + 600 * (x - 200) ^ 2 - 54185.5 * (x - 200) - 2972100 := by ring
  rw [hid]
  have hsq : (x - 200) ^ 2 ≤ 2500 := by nlinarith
  have hcube : (x - 200) ^ 3 ≤ 125000 := by
    calc (x - 200) ^ 3 = (x - 200) * (x - 200) ^ 2 := by ring
    _ ≤ 50 * 2500 := mul_le_mul h1 hsq (sq_nonneg _) (by norm_num)
    _ = 125000 := by norm_num
  linarith

/-- At the right boundary `x = 350` of `[50, 350]`, `reflectedPathLossDb` lies strictly below its
value at `158.7888`. -/
theorem reflectedPathLossDb_350_lt_158 (rho0 : ℝ) {alphaR : ℝ} (halpha : 0 < alphaR) :
    reflectedPathLossDb rho0 alphaR 350 < reflectedPathLossDb rho0 alphaR 158.7888 := by
  rw [reflectedPathLossDb_lt_iff rho0 halpha]
  rw [distProdSq_def, distProdSq_def]
  norm_num

/-- On `[50, 350]`, `x₁ ∈ (158.788, 158.789)` and `x₂ ∈ (290.479, 290.480)` are the unique
stationary points of `distProdSq`, and `reflectedPathLossDb rho0 alphaR` is strictly decreasing
on `[50, x₁]`, strictly increasing on `[x₁, x₂]`, and strictly decreasing on `[x₂, 350]` for
`alphaR > 0`. -/
theorem reflectedPathLossDb_piecewise_mono_on_50_350 :
    ∃ x₁ ∈ Set.Ioo (158.788 : ℝ) 158.789,
    ∃ x₂ ∈ Set.Ioo (290.479 : ℝ) 290.480,
      (∀ y ∈ Set.Icc (50 : ℝ) 350, distProdSqDeriv y = 0 ↔ y = x₁ ∨ y = x₂) ∧
      StrictMonoOn distProdSq (Set.Icc 50 x₁) ∧
      StrictAntiOn distProdSq (Set.Icc x₁ x₂) ∧
      StrictMonoOn distProdSq (Set.Icc x₂ 350) ∧
      ∀ rho0 {alphaR : ℝ}, 0 < alphaR →
        StrictAntiOn (reflectedPathLossDb rho0 alphaR) (Set.Icc 50 x₁) ∧
        StrictMonoOn (reflectedPathLossDb rho0 alphaR) (Set.Icc x₁ x₂) ∧
        StrictAntiOn (reflectedPathLossDb rho0 alphaR) (Set.Icc x₂ 350) := by
  obtain ⟨x₁, hx₁_Ioo, hx₁_zero, hx₁_uniq, _, _, _⟩ := exists_local_max_distProdSq_near_158
  obtain ⟨x₂, hx₂_Ioo, hx₂_zero, hx₂_uniq, _, _, _⟩ := exists_local_min_distProdSq_near_290
  have hx₁_big : x₁ ∈ Set.Icc (100 : ℝ) 200 := ⟨by linarith [hx₁_Ioo.1], by linarith [hx₁_Ioo.2]⟩
  have hx₂_big : x₂ ∈ Set.Icc (250 : ℝ) 350 := ⟨by linarith [hx₂_Ioo.1], by linarith [hx₂_Ioo.2]⟩
  have hstat : ∀ y ∈ Set.Icc (50 : ℝ) 350, distProdSqDeriv y = 0 ↔ y = x₁ ∨ y = x₂ := by
    intro y hy
    constructor
    · intro hy0
      rcases le_or_gt y 100 with hy100 | hy100
      · exfalso
        exact (distProdSqDeriv_pos_on_50_100 y ⟨hy.1, hy100⟩).ne' hy0
      · rcases le_or_gt y 200 with hy200 | hy200
        · exact Or.inl (hx₁_uniq y ⟨hy100.le, hy200⟩ hy0)
        · rcases le_or_gt y 250 with hy250 | hy250
          · exfalso
            exact (distProdSqDeriv_neg_on_200_250 y ⟨hy200.le, hy250⟩).ne hy0
          · exact Or.inr (hx₂_uniq y ⟨hy250.le, hy.2⟩ hy0)
    · rintro (rfl | rfl)
      · exact hx₁_zero
      · exact hx₂_zero
  have hmono1 : StrictMonoOn distProdSq (Set.Icc 50 x₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 50 x₁)
      (fun x _ ↦ (hasDerivAt_distProdSq x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_distProdSq x).deriv]
    rcases le_or_gt x 100 with hx100 | hx100
    · exact distProdSqDeriv_pos_on_50_100 x ⟨hx.1.le, hx100⟩
    · rw [← hx₁_zero]
      exact strictAntiOn_distProdSqDeriv_Icc_100_200
        ⟨hx100.le, le_trans hx.2.le hx₁_big.2⟩ hx₁_big hx.2
  have hanti : StrictAntiOn distProdSq (Set.Icc x₁ x₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc x₁ x₂)
      (fun x _ ↦ (hasDerivAt_distProdSq x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_distProdSq x).deriv]
    rcases le_or_gt x 200 with hx200 | hx200
    · rw [← hx₁_zero]
      exact strictAntiOn_distProdSqDeriv_Icc_100_200 hx₁_big
        ⟨le_trans hx₁_big.1 hx.1.le, hx200⟩ hx.1
    · rcases le_or_gt x 250 with hx250 | hx250
      · exact distProdSqDeriv_neg_on_200_250 x ⟨hx200.le, hx250⟩
      · rw [← hx₂_zero]
        exact strictMonoOn_distProdSqDeriv_Icc_250_350
          ⟨hx250.le, le_trans hx.2.le hx₂_big.2⟩ hx₂_big hx.2
  have hmono2 : StrictMonoOn distProdSq (Set.Icc x₂ 350) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x₂ 350)
      (fun x _ ↦ (hasDerivAt_distProdSq x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_distProdSq x).deriv, ← hx₂_zero]
    exact strictMonoOn_distProdSqDeriv_Icc_250_350 hx₂_big
      ⟨le_trans hx₂_big.1 hx.1.le, hx.2.le⟩ hx.1
  refine ⟨x₁, hx₁_Ioo, x₂, hx₂_Ioo, hstat, hmono1, hanti, hmono2,
    fun rho0 alphaR halpha ↦ ⟨?_, ?_, ?_⟩⟩
  · intro a ha b hb hab
    exact (reflectedPathLossDb_lt_iff rho0 halpha b a).mpr (hmono1 ha hb hab)
  · intro a ha b hb hab
    exact (reflectedPathLossDb_lt_iff rho0 halpha a b).mpr (hanti ha hb hab)
  · intro a ha b hb hab
    exact (reflectedPathLossDb_lt_iff rho0 halpha b a).mpr (hmono2 ha hb hab)

/-- Global extrema of `reflectedPathLossDb` on `[50, 350]` for `alphaR > 0`: `x = 50` is the
strict global maximum and `x = 350` is the strict global minimum. -/
theorem reflectedPathLossDb_global_extrema_on_50_350 (rho0 : ℝ) {alphaR : ℝ}
    (halpha : 0 < alphaR) :
    (∀ x ∈ Set.Icc (50 : ℝ) 350, x ≠ 50 →
      reflectedPathLossDb rho0 alphaR x < reflectedPathLossDb rho0 alphaR 50) ∧
    (∀ x ∈ Set.Icc (50 : ℝ) 350, x ≠ 350 →
      reflectedPathLossDb rho0 alphaR 350 < reflectedPathLossDb rho0 alphaR x) := by
  obtain ⟨x₁, hx₁_Ioo, x₂, hx₂_Ioo, _, hmono1, hanti, hmono2, _⟩ :=
    reflectedPathLossDb_piecewise_mono_on_50_350
  have hg50_lt_x₂ : distProdSq 50 < distProdSq x₂ := by
    have h1 : (290.479 : ℝ) ^ 2 + 225 < x₂ ^ 2 + 225 := by nlinarith [hx₂_Ioo.1]
    have h2 : (300 - 290.480 : ℝ) ^ 2 + 10729 / 4 < (x₂ - 300) ^ 2 + 10729 / 4 := by
      nlinarith [hx₂_Ioo.2]
    have hlb : ((290.479 : ℝ) ^ 2 + 225) * ((300 - 290.480 : ℝ) ^ 2 + 10729 / 4) <
        distProdSq x₂ := by
      rw [distProdSq_def]
      nlinarith
    have h50 : distProdSq 50 <
        ((290.479 : ℝ) ^ 2 + 225) * ((300 - 290.480 : ℝ) ^ 2 + 10729 / 4) := by
      rw [distProdSq_def]; norm_num
    linarith
  have hgx₁_lt_350 : distProdSq x₁ < distProdSq 350 := by
    have h1 : x₁ ^ 2 + 225 < (158.789 : ℝ) ^ 2 + 225 := by
      nlinarith [hx₁_Ioo.1, hx₁_Ioo.2]
    have h2 : (x₁ - 300) ^ 2 + 10729 / 4 < (158.788 - 300 : ℝ) ^ 2 + 10729 / 4 := by
      nlinarith [hx₁_Ioo.1, hx₁_Ioo.2]
    have hub : distProdSq x₁ <
        ((158.789 : ℝ) ^ 2 + 225) * ((158.788 - 300 : ℝ) ^ 2 + 10729 / 4) := by
      rw [distProdSq_def]
      have hp1 : 0 ≤ x₁ ^ 2 + 225 := by positivity
      have hp2 : 0 ≤ (158.788 - 300 : ℝ) ^ 2 + 10729 / 4 := by positivity
      nlinarith
    have h350 : ((158.789 : ℝ) ^ 2 + 225) * ((158.788 - 300 : ℝ) ^ 2 + 10729 / 4) <
        distProdSq 350 := by
      rw [distProdSq_def]; norm_num
    linarith
  have hx₁_Icc : x₁ ∈ Set.Icc (50 : ℝ) 350 := ⟨by linarith [hx₁_Ioo.1], by linarith [hx₁_Ioo.2]⟩
  have hx₂_Icc : x₂ ∈ Set.Icc (50 : ℝ) 350 := ⟨by linarith [hx₂_Ioo.1], by linarith [hx₂_Ioo.2]⟩
  have hx₁₂ : x₁ ≤ x₂ := by linarith [hx₁_Ioo.2, hx₂_Ioo.1]
  constructor
  · intro x hx hne
    rw [reflectedPathLossDb_lt_iff rho0 halpha]
    have h50_lt : 50 < x := lt_of_le_of_ne hx.1 hne.symm
    rcases le_or_gt x x₁ with hle₁ | hgt₁
    · exact hmono1 ⟨le_rfl, hx₁_Icc.1⟩ ⟨hx.1, hle₁⟩ h50_lt
    · rcases le_or_gt x x₂ with hle₂ | hgt₂
      · exact lt_of_lt_of_le hg50_lt_x₂
          (hanti.antitoneOn ⟨hgt₁.le, hle₂⟩ ⟨hx₁₂, le_rfl⟩ hle₂)
      · exact lt_trans hg50_lt_x₂ (hmono2 ⟨le_rfl, hx₂_Icc.2⟩ ⟨hgt₂.le, hx.2⟩ hgt₂)
  · intro x hx hne
    rw [reflectedPathLossDb_lt_iff rho0 halpha]
    have hlt_350 : x < 350 := lt_of_le_of_ne hx.2 hne
    rcases le_or_gt x x₁ with hle₁ | hgt₁
    · exact lt_of_le_of_lt (hmono1.monotoneOn ⟨hx.1, hle₁⟩ ⟨hx₁_Icc.1, le_rfl⟩ hle₁) hgx₁_lt_350
    · rcases le_or_gt x x₂ with hle₂ | hgt₂
      · exact lt_trans (hanti ⟨le_rfl, hx₁₂⟩ ⟨hgt₁.le, hle₂⟩ hgt₁) hgx₁_lt_350
      · exact hmono2 ⟨hgt₂.le, hx.2⟩ ⟨hx₂_Icc.2, le_rfl⟩ hlt_350

private lemma shift_div_nat_lt_logb_ten_iff (x : ℝ) (hx : 0 < x) (k r q : ℕ) (hq : 0 < q) :
    (k : ℝ) - (r : ℝ) / (q : ℝ) < Real.logb 10 x ↔
      ((10 : ℝ) ^ k) ^ q < (10 : ℝ) ^ r * x ^ q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlog_pow : Real.logb 10 ((10 : ℝ) ^ r * x ^ q) =
      (r : ℝ) + (q : ℝ) * Real.logb 10 x := by
    rw [Real.logb_mul (by positivity) (pow_pos hx q).ne', ← Real.rpow_natCast (10 : ℝ) r,
      Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow]
  have hlt : (k : ℝ) - (r : ℝ) / (q : ℝ) < Real.logb 10 x ↔
      ((k * q : ℕ) : ℝ) < Real.logb 10 ((10 : ℝ) ^ r * x ^ q) := by
    rw [hlog_pow, Nat.cast_mul]
    have hmul : (q : ℝ) * ((k : ℝ) - (r : ℝ) / (q : ℝ)) = (k : ℝ) * (q : ℝ) - (r : ℝ) := by
      field_simp [hq_pos.ne']
    constructor
    · intro h
      have h' := mul_lt_mul_of_pos_left h hq_pos
      linarith
    · intro h
      have h' : (q : ℝ) * ((k : ℝ) - (r : ℝ) / (q : ℝ)) < (q : ℝ) * Real.logb 10 x := by
        linarith
      exact lt_of_mul_lt_mul_left h' hq_pos.le
  rw [hlt, Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 10) (by positivity),
    Real.rpow_natCast, pow_mul]

private lemma logb_ten_lt_shift_div_nat_iff (x : ℝ) (hx : 0 < x) (k r q : ℕ) (hq : 0 < q) :
    Real.logb 10 x < (k : ℝ) - (r : ℝ) / (q : ℝ) ↔
      (10 : ℝ) ^ r * x ^ q < ((10 : ℝ) ^ k) ^ q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlog_pow : Real.logb 10 ((10 : ℝ) ^ r * x ^ q) =
      (r : ℝ) + (q : ℝ) * Real.logb 10 x := by
    rw [Real.logb_mul (by positivity) (pow_pos hx q).ne', ← Real.rpow_natCast (10 : ℝ) r,
      Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow]
  have hlt : Real.logb 10 x < (k : ℝ) - (r : ℝ) / (q : ℝ) ↔
      Real.logb 10 ((10 : ℝ) ^ r * x ^ q) < ((k * q : ℕ) : ℝ) := by
    rw [hlog_pow, Nat.cast_mul]
    have hmul : (q : ℝ) * ((k : ℝ) - (r : ℝ) / (q : ℝ)) = (k : ℝ) * (q : ℝ) - (r : ℝ) := by
      field_simp [hq_pos.ne']
    constructor
    · intro h
      have h' := mul_lt_mul_of_pos_left h hq_pos
      linarith
    · intro h
      have h' : (q : ℝ) * Real.logb 10 x < (q : ℝ) * ((k : ℝ) - (r : ℝ) / (q : ℝ)) := by
        linarith
      exact lt_of_mul_lt_mul_left h' hq_pos.le
  rw [hlt, Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 10) (by positivity),
    Real.rpow_natCast, pow_mul]

/-- 3D Euclidean distance from BS 1 at `(0, 0, 30)` to the cell-1 downlink user cluster center
at `(300, 50, 1.5)`: $\sqrt{300^2 + 50^2 + (30 - 1.5)^2}$. -/
noncomputable def directBs1DlCenterDist : ℝ :=
  Real.sqrt (300 ^ 2 + 50 ^ 2 + (30 - 1.5) ^ 2)

theorem directBs1DlCenterDist_def :
    directBs1DlCenterDist = Real.sqrt (300 ^ 2 + 50 ^ 2 + (30 - 1.5) ^ 2) := by rfl

/-- Exact rational radicand form `directBs1DlCenterDist = Real.sqrt (373249 / 4)`. -/
theorem directBs1DlCenterDist_eq_sqrt :
    directBs1DlCenterDist = Real.sqrt (373249 / 4) := by
  rw [directBs1DlCenterDist_def]
  congr 1
  norm_num

/-- Certified path-loss bound for the direct BS1-to-cell-1 downlink user center link
($\approx -123.19\text{ dB}$). -/
theorem directBs1DlCenterPathLoss_approx :
    pathLossDb (-30) 3.75 1 directBs1DlCenterDist ∈ Set.Ioo (-123.19) (-123.185) := by
  have hlog_sq : Real.logb 10 (373249 / 4) = 2 * Real.logb 10 directBs1DlCenterDist := by
    have hsq : (373249 / 4 : ℝ) = directBs1DlCenterDist ^ (2 : ℕ) := by
      rw [directBs1DlCenterDist_eq_sqrt, Real.sq_sqrt (by norm_num)]
    rw [hsq, Real.logb_pow]
    norm_num
  have hpl : pathLossDb (-30) 3.75 1 directBs1DlCenterDist =
      -30 - (75 / 4 : ℝ) * Real.logb 10 (373249 / 4) := by
    rw [pathLossDb_def, div_one, hlog_sq]
    ring
  have hlo : (661 : ℝ) / 133 < Real.logb 10 (373249 / 4) := by
    have h := (shift_div_nat_lt_logb_ten_iff (373249 / 4) (by norm_num) 5 4 133
      (by norm_num)).mpr (by norm_num)
    linarith
  have hhi : Real.logb 10 (373249 / 4) < (497 : ℝ) / 100 := by
    have h := (logb_ten_lt_shift_div_nat_iff (373249 / 4) (by norm_num) 5 3 100
      (by norm_num)).mpr (by norm_num)
    linarith
  rw [hpl, Set.mem_Ioo]
  exact ⟨by linarith, by linarith⟩

private lemma logb_distProdSq_350_bounds :
    (537 : ℝ) / 61 < Real.logb 10 (distProdSq 350) ∧
    Real.logb 10 (distProdSq 350) < (449 : ℝ) / 51 := by
  have hg : distProdSq 350 = 2543966525 / 4 := by
    rw [distProdSq_def]
    norm_num
  rw [hg]
  have hlo : (537 : ℝ) / 61 < Real.logb 10 (2543966525 / 4) := by
    have h := (shift_div_nat_lt_logb_ten_iff (2543966525 / 4) (by norm_num) 9 12 61
      (by norm_num)).mpr (by norm_num)
    linarith
  have hhi : Real.logb 10 (2543966525 / 4) < (449 : ℝ) / 51 := by
    have h := (logb_ten_lt_shift_div_nat_iff (2543966525 / 4) (by norm_num) 9 10 51
      (by norm_num)).mpr (by norm_num)
    linarith
  exact ⟨hlo, hhi⟩

/-- Certified reflected-link path-loss bound at RIS coordinate `(350, 0, 15)` for `α_R = 2.2`
($\approx -156.84\text{ dB}$). -/
theorem reflectedPathLossDb_at_350_alpha_22_approx :
    reflectedPathLossDb (-30) 2.2 350 ∈ Set.Ioo (-156.845) (-156.835) := by
  have ⟨hlo, hhi⟩ := logb_distProdSq_350_bounds
  rw [reflectedPathLossDb_eq_of_distProdSq, Set.mem_Ioo]
  exact ⟨by linarith, by linarith⟩

/-- Certified reflected-link path-loss bound at RIS coordinate `(350, 0, 15)` for `α_R = 2.8`
($\approx -183.25\text{ dB}$). -/
theorem reflectedPathLossDb_at_350_alpha_28_approx :
    reflectedPathLossDb (-30) 2.8 350 ∈ Set.Ioo (-183.255) (-183.245) := by
  have ⟨hlo, hhi⟩ := logb_distProdSq_350_bounds
  rw [reflectedPathLossDb_eq_of_distProdSq, Set.mem_Ioo]
  exact ⟨by linarith, by linarith⟩

/-- At RIS coordinate `(350, 0, 15)`, double fading places the reflected-link gain for `α_R = 2.8`
strictly below that for `α_R = 2.2`, which in turn lies strictly below the direct BS1-to-user
path-loss gain. -/
theorem reflectedPathLossDb_at_350_lt_direct :
    reflectedPathLossDb (-30) 2.8 350 < reflectedPathLossDb (-30) 2.2 350 ∧
    reflectedPathLossDb (-30) 2.2 350 < pathLossDb (-30) 3.75 1 directBs1DlCenterDist := by
  have h28 := reflectedPathLossDb_at_350_alpha_28_approx
  have h22 := reflectedPathLossDb_at_350_alpha_22_approx
  have hdir := directBs1DlCenterPathLoss_approx
  rw [Set.mem_Ioo] at h28 h22 hdir
  exact ⟨by linarith, by linarith⟩

end ReflectedLinkAnalysis

/-! ### 3. Strict Positivity of MIMO Rates and Non-Degenerate Multi-Cell RIS Witness -/

section NonVacuityWitness

private lemma one_lt_re_det_one_add_mul_conjTranspose_mul_inv_of_ne_zero
    {m b : Type*} [Fintype m] [DecidableEq m] [Fintype b]
    {X : Matrix m b ℂ} (hX : X ≠ 0) {V : Matrix m m ℂ} (hV : V.PosDef) :
    1 < Complex.re (1 + X * Xᴴ * V⁻¹).det := by
  classical
  have hsylv : (1 + X * Xᴴ * V⁻¹).det = (1 + Xᴴ * V⁻¹ * X).det := by
    rw [Matrix.mul_assoc X Xᴴ V⁻¹, Matrix.det_one_add_mul_comm]
  have hN : (1 + Xᴴ * V⁻¹ * X).PosDef :=
    Matrix.PosDef.one.add_posSemidef (hV.inv.posSemidef.conjTranspose_mul_mul_same X)
  have heig : ∀ i : b, 1 ≤ hN.1.eigenvalues i := by
    intro i
    have hnorm : (star (hN.1.eigenvectorBasis i : b → ℂ)) ⬝ᵥ
        (hN.1.eigenvectorBasis i : b → ℂ) = 1 := by
      have hn : inner ℂ (hN.1.eigenvectorBasis i) (hN.1.eigenvectorBasis i) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hN.1.eigenvectorBasis.orthonormal.1 i]
        norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hn
      exact hn
    have hmul : (1 + Xᴴ * V⁻¹ * X) *ᵥ (hN.1.eigenvectorBasis i : b → ℂ) =
        ((hN.1.eigenvalues i : ℝ) : ℂ) • (hN.1.eigenvectorBasis i : b → ℂ) := by
      simpa [RCLike.real_smul_eq_coe_smul] using hN.1.mulVec_eigenvectorBasis i
    have hquad : ((hN.1.eigenvalues i : ℝ) : ℂ) =
        1 + (star (hN.1.eigenvectorBasis i : b → ℂ)) ⬝ᵥ
          ((Xᴴ * V⁻¹ * X) *ᵥ (hN.1.eigenvectorBasis i : b → ℂ)) := by
      have h1 : (star (hN.1.eigenvectorBasis i : b → ℂ)) ⬝ᵥ
          ((1 + Xᴴ * V⁻¹ * X) *ᵥ (hN.1.eigenvectorBasis i : b → ℂ)) =
          ((hN.1.eigenvalues i : ℝ) : ℂ) := by
        rw [hmul, dotProduct_smul, hnorm, smul_eq_mul, mul_one]
      rw [← h1, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hnorm]
    have hpsd : (Xᴴ * V⁻¹ * X).PosSemidef := hV.inv.posSemidef.conjTranspose_mul_mul_same X
    have hre := congrArg Complex.re hquad
    simp only [Complex.ofReal_re, Complex.add_re, Complex.one_re] at hre
    have hq_nonneg : 0 ≤ Complex.re ((star (hN.1.eigenvectorBasis i : b → ℂ)) ⬝ᵥ
        ((Xᴴ * V⁻¹ * X) *ᵥ (hN.1.eigenvectorBasis i : b → ℂ))) :=
      (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg _)).1
    linarith
  obtain ⟨r₀, j₀, hrj⟩ : ∃ r₀ j₀, X r₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hX (Matrix.ext hall)
  have hcol_ne : (fun r : m ↦ X r j₀) ≠ 0 := fun h0 ↦ hrj (congrFun h0 r₀)
  have hdiag_eq : ∀ j : b, (Xᴴ * V⁻¹ * X) j j =
      star (fun r : m ↦ X r j) ⬝ᵥ (V⁻¹ *ᵥ fun r : m ↦ X r j) := by
    intro j
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply]
  have htr_pos : 0 < Complex.re (Xᴴ * V⁻¹ * X).trace := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · simp only [Matrix.diag, hdiag_eq]
      exact (Complex.nonneg_iff.mp (hV.inv.posSemidef.dotProduct_mulVec_nonneg _)).1
    · simp only [Matrix.diag, hdiag_eq]
      exact (Complex.pos_iff.mp (hV.inv.dotProduct_mulVec_pos hcol_ne)).1
  have hsum_eig : (Fintype.card b : ℝ) < ∑ i : b, hN.1.eigenvalues i := by
    have htr : (1 + Xᴴ * V⁻¹ * X).trace = ∑ i : b, ((hN.1.eigenvalues i : ℝ) : ℂ) :=
      hN.1.trace_eq_sum_eigenvalues
    have htrN : Complex.re (1 + Xᴴ * V⁻¹ * X).trace = ∑ i : b, hN.1.eigenvalues i := by
      rw [htr, ← Complex.ofReal_sum, Complex.ofReal_re]
    rw [← htrN, Matrix.trace_add, Matrix.trace_one, Complex.add_re, Complex.natCast_re]
    linarith
  obtain ⟨i₀, _, hi₀⟩ : ∃ i₀ ∈ (Finset.univ : Finset b), 1 < hN.1.eigenvalues i₀ := by
    by_contra hall
    push Not at hall
    have hle : ∑ i : b, hN.1.eigenvalues i ≤ ∑ _i : b, (1 : ℝ) :=
      Finset.sum_le_sum hall
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hle
    linarith
  have hdet : (1 + Xᴴ * V⁻¹ * X).det = ∏ i : b, ((hN.1.eigenvalues i : ℝ) : ℂ) :=
    hN.1.det_eq_prod_eigenvalues
  rw [hsylv, hdet, ← Complex.ofReal_prod, Complex.ofReal_re,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hrest : 1 ≤ ∏ i ∈ Finset.univ.erase i₀, hN.1.eigenvalues i :=
    Finset.one_le_prod₀ fun i _ ↦ heig i
  nlinarith

/-- Strict positivity of the achievable downlink rate `dlRate` whenever the effective signal
matrix $\overline{\mathbf{H}}_{k_l^d, l} \mathbf{F}_{k_l^d}$ is non-zero. -/
theorem dlRate_pos_of_mul_ne_zero {d : NetworkDimensions} (ch : NetworkChannels d)
    {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l))
    (hne : effChanDlBs ch φ l k l * F.dlTpc l k ≠ 0) :
    0 < dlRate ch p F φ l k := by
  rw [dlRate_def]
  exact Real.log_pos (one_lt_re_det_one_add_mul_conjTranspose_mul_inv_of_ne_zero hne
    (dlInterferenceCov_posDef ch hp F φ l k))

/-- Strict positivity of the achievable uplink rate `ulRate` whenever the effective signal
matrix $\overline{\mathbf{H}}_{l, k_l^u} \mathbf{F}_{k_l^u}$ is non-zero. -/
theorem ulRate_pos_of_mul_ne_zero {d : NetworkDimensions} (ch : NetworkChannels d)
    {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l))
    (hne : effChanBsUl ch φ l l k * F.ulTpc l k ≠ 0) :
    0 < ulRate ch p F φ l k := by
  rw [ulRate_def]
  exact Real.log_pos (one_lt_re_det_one_add_mul_conjTranspose_mul_inv_of_ne_zero hne
    (ulInterferenceCov_posDef ch hp F φ l k))

/-- Non-degenerate multi-cell, multi-user, multi-antenna, multi-stream RIS dimensions:
`L = 2` cells, `K_d = K_u = 2` users/cell, `M_B^t = M_B^r = M_U^t = M_U^r = 2` antennas,
`b_d = b_u = 2` data streams, and `M = 2` RIS reflecting elements. -/
abbrev witnessDims : NetworkDimensions where
  numCells := 2
  dlUsers := fun _ ↦ 2
  ulUsers := fun _ ↦ 2
  bsTxAntennas := 2
  bsRxAntennas := 2
  userTxAntennas := 2
  userRxAntennas := 2
  dlStreams := 2
  ulStreams := 2
  risElements := 2

/-- Explicit non-zero `2 × 2` complex channel matrices across all direct and RIS-reflected links
of `witnessDims`. -/
noncomputable def witnessChannels : NetworkChannels witnessDims where
  hDlBs := fun l k j ↦
    if j = l then !![1, (k.1 : ℂ) * Complex.I; 0, 1] else !![(1 / 4 : ℂ), 0; 0, (1 / 4 : ℂ)]
  hBsBs := fun l j ↦
    if j = l then !![(1 / 2 : ℂ), Complex.I / 4; 0, (1 / 2 : ℂ)]
    else !![(1 / 5 : ℂ), 0; 0, (1 / 5 : ℂ)]
  hBsUl := fun l j i ↦
    if j = l then !![1, 0; (i.1 : ℂ) * Complex.I, 1] else !![(1 / 4 : ℂ), 0; 0, (1 / 4 : ℂ)]
  hDlUl := fun _ _ _ _ ↦ !![(1 / 5 : ℂ), Complex.I / 10; 0, (1 / 5 : ℂ)]
  gBsRis := fun _ ↦ !![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)]
  gDlRis := fun _ _ ↦ !![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)]
  gRisBs := fun _ ↦ !![1, 0; 0, 1]
  gRisUl := fun _ _ ↦ !![1, 0; 0, 1]

/-- Physical SIC and noise/power parameters for `witnessDims` with `ρ_{l, l} = 10 > 1`,
`σ_B^2 = σ_U^2 = 1`, and `P_B = P_U = 1`. -/
def witnessNoiseAndSic : NetworkNoiseAndSic witnessDims where
  sicCoeff := fun _ ↦ 10
  bsNoiseVar := 1
  userNoiseVar := 1
  bsPowerBudget := 1
  userPowerBudget := 1

/-- Explicit non-zero full-rank transmit precoders for all DL and UL users in both cells. -/
noncomputable def witnessPrecoder : PrecoderMatrices witnessDims where
  dlTpc := fun _ _ ↦ !![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)]
  ulTpc := fun _ _ ↦ !![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)]

/-- Non-trivial complex unit-modulus RIS phase-shift vector `φ₀ = ![1, i]`. -/
def witnessPhase : Fin witnessDims.risElements → ℂ :=
  ![1, Complex.I]

/-- Explicit coordinate form of `witnessPhase`. -/
theorem witnessPhase_eq : witnessPhase = ![1, Complex.I] := by rfl

/-- Explicit diagonal direct BS-to-DL channel matrix on `witnessDims`. -/
theorem witnessChannels_hDlBs_self (l k : Fin 2) :
    witnessChannels.hDlBs l k l = !![1, (k.1 : ℂ) * Complex.I; 0, 1] := by
  fin_cases l <;> rfl

/-- Explicit diagonal direct UL-to-BS channel matrix on `witnessDims`. -/
theorem witnessChannels_hBsUl_self (l k : Fin 2) :
    witnessChannels.hBsUl l l k = !![1, 0; (k.1 : ℂ) * Complex.I, 1] := by
  fin_cases l <;> rfl

/-- Explicit RIS-to-BS channel matrix on `witnessDims`. -/
theorem witnessChannels_gBsRis (l : Fin 2) :
    witnessChannels.gBsRis l = !![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)] := by rfl

/-- Explicit RIS-to-DL-user channel matrix on `witnessDims`. -/
theorem witnessChannels_gDlRis (l k : Fin 2) :
    witnessChannels.gDlRis l k = !![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)] := by rfl

/-- Explicit BS-to-RIS channel matrix on `witnessDims`. -/
theorem witnessChannels_gRisBs (l : Fin 2) :
    witnessChannels.gRisBs l = !![(1 : ℂ), 0; 0, 1] := by rfl

/-- Explicit UL-user-to-RIS channel matrix on `witnessDims`. -/
theorem witnessChannels_gRisUl (l k : Fin 2) :
    witnessChannels.gRisUl l k = !![(1 : ℂ), 0; 0, 1] := by rfl

/-- Explicit downlink transmit precoder matrix on `witnessDims`. -/
theorem witnessPrecoder_dlTpc (l k : Fin 2) :
    witnessPrecoder.dlTpc l k = !![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)] := by rfl

/-- Explicit uplink transmit precoder matrix on `witnessDims`. -/
theorem witnessPrecoder_ulTpc (l k : Fin 2) :
    witnessPrecoder.ulTpc l k = !![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)] := by rfl

theorem isPhysicalNoiseAndSic_witness : IsPhysicalNoiseAndSic witnessNoiseAndSic := by
  rw [isPhysicalNoiseAndSic_iff]
  refine ⟨fun _ ↦ ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [witnessNoiseAndSic]

theorem isFeasiblePrecoder_witness :
    IsFeasiblePrecoder witnessNoiseAndSic witnessPrecoder := by
  rw [isFeasiblePrecoder_iff]
  have htr : Complex.re
      ((!![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) *
        (!![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).trace = 1 / 2 := by
    rw [re_trace_mul_conjTranspose_eq_sum_norm_sq, Fin.sum_univ_two]
    simp [Fin.sum_univ_two]
    norm_num
  refine ⟨fun l k ↦ ?_, fun l ↦ ?_⟩
  · change Complex.re
        ((!![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) *
          (!![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).trace ≤ 1
    linarith
  · change (∑ _k : Fin 2, Complex.re
        ((!![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) *
          (!![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).trace) ≤ 1
    rw [Fin.sum_univ_two, htr]
    norm_num

theorem isUnitModulusPhase_witness : IsUnitModulusPhase witnessPhase := by
  rw [isUnitModulusPhase_iff]
  intro m
  fin_cases m <;> simp [witnessPhase]

theorem sumRate_witness_pos :
    0 < sumRate witnessChannels witnessNoiseAndSic witnessPrecoder witnessPhase := by
  have hp := isPhysicalNoiseAndSic_witness
  have hdl00 :
      0 < dlRate witnessChannels witnessNoiseAndSic witnessPrecoder witnessPhase 0 0 := by
    refine dlRate_pos_of_mul_ne_zero witnessChannels hp witnessPrecoder witnessPhase 0 0 ?_
    intro hzero
    rw [effChanDlBs_def, risPhaseMatrix_def] at hzero
    have h00 := congrFun (congrFun hzero 0) 0
    have hval : (1 : ℂ) + 2⁻¹ = 0 := by
      simpa [witnessChannels, witnessPrecoder, witnessPhase,
        Matrix.mul_apply, Matrix.vecHead, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h00
    have hre := congrArg Complex.re hval
    norm_num at hre
  rw [sumRate_def]
  have hdl_sum : 0 < ∑ l : Fin witnessDims.numCells, ∑ k : Fin (witnessDims.dlUsers l),
      dlRate witnessChannels witnessNoiseAndSic witnessPrecoder witnessPhase l k := by
    refine Finset.sum_pos' (fun l _ ↦ Finset.sum_nonneg fun k _ ↦
      dlRate_nonneg witnessChannels hp witnessPrecoder witnessPhase l k)
      ⟨0, Finset.mem_univ 0, ?_⟩
    exact Finset.sum_pos'
      (fun k _ ↦ dlRate_nonneg witnessChannels hp witnessPrecoder witnessPhase 0 k)
      ⟨0, Finset.mem_univ 0, hdl00⟩
  have hul_sum : 0 ≤ ∑ l : Fin witnessDims.numCells, ∑ k : Fin (witnessDims.ulUsers l),
      ulRate witnessChannels witnessNoiseAndSic witnessPrecoder witnessPhase l k :=
    Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦
      ulRate_nonneg witnessChannels hp witnessPrecoder witnessPhase l k
  linarith

/-- Joint non-vacuity and global optimum attainment on the non-degenerate `L = 2`, `K_d = K_u = 2`,
`2 × 2` MIMO, `M = 2` RIS network instance `witnessDims`: physical admissibility, transmit power
feasibility, unit-modulus phase feasibility, strictly positive achievable sum rate, exact WMMSE
tightness, and simultaneous global attainment of `IsOptimalSumRate` and `IsOptimalWmmse`. -/
theorem witness_joint_nonvacuity :
    IsPhysicalNoiseAndSic witnessNoiseAndSic ∧
    IsFeasiblePrecoder witnessNoiseAndSic witnessPrecoder ∧
    IsUnitModulusPhase witnessPhase ∧
    0 < sumRate witnessChannels witnessNoiseAndSic witnessPrecoder witnessPhase ∧
    wmmseObjective witnessChannels witnessNoiseAndSic witnessPrecoder witnessPhase
      (optDecoders witnessChannels witnessNoiseAndSic witnessPrecoder witnessPhase)
      (optWeights witnessChannels witnessNoiseAndSic witnessPrecoder witnessPhase
        (optDecoders witnessChannels witnessNoiseAndSic witnessPrecoder witnessPhase)) =
      sumRate witnessChannels witnessNoiseAndSic witnessPrecoder witnessPhase ∧
    ∃ F φ U W,
      IsOptimalSumRate witnessChannels witnessNoiseAndSic F φ ∧
      IsOptimalWmmse witnessChannels witnessNoiseAndSic F φ U W := by
  have hp := isPhysicalNoiseAndSic_witness
  obtain ⟨F, φ, hOptSr⟩ := exists_isOptimalSumRate witnessChannels hp
  obtain ⟨U, W, hOptWmmse⟩ :=
    (isOptimalSumRate_iff_isOptimalWmmse witnessChannels hp F φ).mp hOptSr
  exact ⟨hp, isFeasiblePrecoder_witness, isUnitModulusPhase_witness, sumRate_witness_pos,
    wmmseObjective_opt_eq_sumRate witnessChannels hp witnessPrecoder witnessPhase,
    ⟨F, φ, U, W, hOptSr, hOptWmmse⟩⟩

end NonVacuityWitness

end Papers.arxiv_2305_01341
