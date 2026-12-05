module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Luiz P. de Lima, Andrew K. Harter,
   Michael J. Martin, Anatoly Zlotnik, "Optimal Ensemble Control of Matter-Wave Splitting in
   Bose-Einstein Condensates", arXiv:2309.08807, https://arxiv.org/abs/2309.08807. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andre Luiz P. de Lima, Andrew K. Harter,
Michael J. Martin, and Anatoly Zlotnik, "Optimal Ensemble Control of Matter-Wave Splitting in
Bose-Einstein Condensates", arXiv:2309.08807 (v1), https://arxiv.org/abs/2309.08807.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See Papers/arxiv_2309_08807/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Ensemble System for Matter-Wave Splitting in Bose-Einstein Condensates

This module formalizes Section II of Andre Luiz P. de Lima, Andrew K. Harter, Michael J. Martin,
and Anatoly Zlotnik, *"Optimal Ensemble Control of Matter-Wave Splitting in Bose-Einstein
Condensates"*, `arXiv:2309.08807v1`, in Lean 4 under standard Lean axioms.

Starting from the one-dimensional single-atom Schrödinger equation in an optical standing-wave
potential subject to laser-intensity inhomogeneity $\varepsilon \in [1 - \delta, 1 + \delta]$, we
formalize the Bloch-basis expansion into the infinite-dimensional coupled Raman-Nath ordinary
differential equations, the decomposition at zero quasimomentum ($k = 0$) into decoupled symmetric
and antisymmetric standing-wave diffraction modes, the finite-level truncation on $\{0, \dots,
N^+\}$ governed by the symmetric real Hamiltonian matrix $A(\varepsilon, \Omega)$, quantum $L^2$
norm conservation, and the interleaved realification into $\mathbb{R}^{2(N^+ + 1)}$.

## Main declarations

- `Papers.arxiv_2309_08807.ensembleInterval`, `Papers.arxiv_2309_08807.affineEnsembleParam`,
  `Papers.arxiv_2309_08807.recoilFreq`: the compact inhomogeneity interval
  $[1 - \delta, 1 + \delta]$, its affine reparameterization $1 + \delta \varepsilon^*$ on
  $[-1, 1]$,
  and the photon recoil frequency $\omega_r = \hbar k_0^2 / (2m)$.
- `Papers.arxiv_2309_08807.standingWavePotential`,
  `Papers.arxiv_2309_08807.schrodingerSpatialOp`,
  `Papers.arxiv_2309_08807.SatisfiesSchrodingerPDE`: the optical standing-wave potential and 1D
  time-dependent Schrödinger equation.
- `Papers.arxiv_2309_08807.blochMode`, `Papers.arxiv_2309_08807.ramanNathRHS`,
  `Papers.arxiv_2309_08807.blochWave`,
  `Papers.arxiv_2309_08807.satisfiesSchrodingerPDE_blochWave_of_ramanNath`,
  `Papers.arxiv_2309_08807.satisfiesSchrodingerPDE_blochWave_iff_ramanNath`: Bloch modes,
  Fourier orthogonality on $[0, \pi / k_0]$, and equivalence between the Schrödinger equation and
  the coupled Raman-Nath system on finite-support superpositions.
- `Papers.arxiv_2309_08807.becDriftMatrix`, `Papers.arxiv_2309_08807.becCouplingMatrix`,
  `Papers.arxiv_2309_08807.becMatrix`,
  `Papers.arxiv_2309_08807.becMatrix_affineEnsembleParam`,
  `Papers.arxiv_2309_08807.becComplexRHS`: the $(N^+ + 1)$-level real symmetric matrix
  $A(\varepsilon, \Omega)$, its affine decomposition with respect to $\varepsilon = 1 + \delta
  \varepsilon^*$, and the skew-Hermitian vector field $-i \omega_r A(\varepsilon, \Omega) \psi$.
- `Papers.arxiv_2309_08807.symMode`, `Papers.arxiv_2309_08807.antisymMode`,
  `Papers.arxiv_2309_08807.norm_sq_symMode_add_sum_antisymMode_eq`,
  `Papers.arxiv_2309_08807.hasDerivAt_antisymMode_of_ramanNath_zero`,
  `Papers.arxiv_2309_08807.hasDerivAt_symMode_eq_becComplexRHS`: symmetric and antisymmetric
  diffraction superpositions, the Parseval identity on $[-N^+, N^+]$, decoupling of antisymmetric
  modes at $k = 0$, and reduction of the truncated symmetric sector to the $(N^+ + 1)$-level BEC
  system.
- `Papers.arxiv_2309_08807.norm_eq_of_becComplexODE`, `Papers.arxiv_2309_08807.becRestState`:
  conservation of the Euclidean $L^2$ norm along solutions and the stationary initial state
  $[1, 0, \dots, 0]^T$.
- `Papers.arxiv_2309_08807.symplecticJ`, `Papers.arxiv_2309_08807.realifyState`,
  `Papers.arxiv_2309_08807.flattenRealState`, `Papers.arxiv_2309_08807.conjComplexState`,
  `Papers.arxiv_2309_08807.paperRealMatrix`, `Papers.arxiv_2309_08807.trueRealMatrix`: the
  $2 \times 2$ skew-symmetric block $J$, interleaved real isometries onto
  $\mathbb{R}^{(N^+ + 1) \times 2}$ and $\mathbb{R}^{2(N^+ + 1)}$, coordinatewise complex
  conjugation, and the Kronecker realified generators.
- `Papers.arxiv_2309_08807.hasDerivAt_realifyState_iff_trueRealRHS`,
  `Papers.arxiv_2309_08807.hasDerivAt_realifyState_conj_iff_paperRealRHS`,
  `Papers.arxiv_2309_08807.norm_coord_eq_of_conjComplexState`,
  `Papers.arxiv_2309_08807.paperRealRHS_disagrees_at_restState`,
  `Papers.arxiv_2309_08807.exists_becEnsemble_realification_counterexample`: exact realification
  with $-J$, conjugation equivalence with $+J$ preserving all diffraction-level moduli, and
  explicit smooth-trajectory counterexamples to direct realification with $+J$.

## Source correspondence

Corresponds to Section II of `arXiv:2309.08807v1`:
- Ensemble interval $K = [1 - \delta, 1 + \delta]$, affine parameter $\varepsilon = 1 + \delta
  \varepsilon^*$, and photon recoil frequency $\omega_r = \hbar k_0^2 / (2m)$:
  `ensembleInterval`, `affineEnsembleParam`, `recoilFreq`, `cutoff_energy_eq_mul_recoilFreq`.
- Standing-wave Schrödinger equation (`\eqref{eq:schrodinger}`) and coupled Raman-Nath ODEs
  (`\eqref{eq:Raman-Nath}`): `standingWavePotential`, `schrodingerSpatialOp`,
  `SatisfiesSchrodingerPDE`, `blochMode`, `ramanNathRHS`, `blochWave`,
  `satisfiesSchrodingerPDE_blochWave_iff_ramanNath`.
- Finite-level symmetric BEC ensemble (`\eqref{eq:BEC_ensemble}`–`\eqref{eq:BEC_ensemble_A}`):
  `becDriftMatrix`, `becCouplingMatrix`, `becMatrix`, `becComplexRHS`, `symMode`, `antisymMode`,
  `hasDerivAt_symMode_eq_becComplexRHS`, `norm_eq_of_becComplexODE`, `becRestState`.
- Interleaved realified state-space system (`\eqref{eq:BEC_ensemble_Real}`): `symplecticJ`,
  `realifyState`, `flattenRealState`, `paperRealMatrix`, `paperRealRHS`, `trueRealMatrix`,
  `trueRealRHS`, `hasDerivAt_realifyState_iff_trueRealRHS`,
  `hasDerivAt_realifyState_conj_iff_paperRealRHS`.

## Formalization Notes

In `arXiv:2309.08807v1`, Section II, multiplying a complex state coordinate $z = u + i v$ by
$-i \omega_r a$ (for $a, \omega_r \in \mathbb{R}$) gives $\dot{u} + i \dot{v} = \omega_r a v - i
\omega_r a u$, whose $2 \times 2$ block action on $[u, v]^T$ is $\omega_r a (-J)$ where
$J = \begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}$. Consequently, direct interleaved
realification of Equation (3) (`\eqref{eq:BEC_ensemble}`) yields generator
$\omega_r (A(\varepsilon, \Omega(t)) \otimes (-J))$ (`trueRealMatrix`), whereas Equation (5)
(`\eqref{eq:BEC_ensemble_Real}`) writes $\omega_r (A(\varepsilon, \Omega(t)) \otimes J)$
(`paperRealMatrix`), which differs by an overall sign (`trueRealMatrix_eq_neg_paperRealMatrix`).
For every truncation order $N^+ \ge 1$, $\omega_r > 0$, $\varepsilon \ne 0$, and constant nonzero
control $\Omega_0 \ne 0$, the smooth solution of Equation (3) starting at the stationary rest
state $[1, 0, \dots, 0]^T$ does not satisfy Equation (5) at $t = 0$
(`paperRealRHS_disagrees_at_restState`, `exists_becEnsemble_realification_counterexample`). At the
same time, coordinatewise complex conjugation $z \mapsto \bar{z}$ intertwines Equation (3) with
Equation (5) (`hasDerivAt_realifyState_conj_iff_paperRealRHS`), fixes the real rest state
$[1, 0, \dots, 0]^T$, and preserves the Euclidean modulus of every diffraction level
(`norm_coord_eq_of_conjComplexState`).
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2309_08807

noncomputable section

/-! ### 1. Ensemble parameter interval and photon recoil frequency -/

/-- The compact inhomogeneity parameter interval $K = [1 - \delta, 1 + \delta]$ scaling the
standing-wave control amplitude across atoms in the condensate. -/
def ensembleInterval (δ : ℝ) : Set ℝ := Set.Icc (1 - δ) (1 + δ)
theorem ensembleInterval_def (δ : ℝ) : ensembleInterval δ = Set.Icc (1 - δ) (1 + δ) := rfl
@[simp, grind =]
theorem mem_ensembleInterval_iff {δ ε : ℝ} :
    ε ∈ ensembleInterval δ ↔ 1 - δ ≤ ε ∧ ε ≤ 1 + δ := Set.mem_Icc

/-- For $\delta \ge 0$, the nominal inhomogeneity parameter $\varepsilon = 1$ belongs to
`ensembleInterval δ`. -/
theorem one_mem_ensembleInterval {δ : ℝ} (hδ : 0 ≤ δ) : (1 : ℝ) ∈ ensembleInterval δ := by
  rw [mem_ensembleInterval_iff]; constructor <;> linarith

/-- For $\delta \ge 0$, the inhomogeneity interval `ensembleInterval δ` is nonempty. -/
theorem nonempty_ensembleInterval {δ : ℝ} (hδ : 0 ≤ δ) : (ensembleInterval δ).Nonempty :=
  ⟨1, one_mem_ensembleInterval hδ⟩

/-- `ensembleInterval δ` is compact for every $\delta \in \mathbb{R}$. -/
theorem isCompact_ensembleInterval (δ : ℝ) : IsCompact (ensembleInterval δ) := isCompact_Icc

/-- The affine reparameterization $\varepsilon(\varepsilon^*) = 1 + \delta \varepsilon^*$ mapping
the reference Legendre domain $[-1, 1]$ to $[1 - \delta, 1 + \delta]$. -/
def affineEnsembleParam (δ εStar : ℝ) : ℝ := 1 + δ * εStar
theorem affineEnsembleParam_def (δ εStar : ℝ) : affineEnsembleParam δ εStar = 1 + δ * εStar := rfl
@[simp, grind =] theorem affineEnsembleParam_zero (δ : ℝ) : affineEnsembleParam δ 0 = 1 := by
  simp [affineEnsembleParam_def]
@[simp, grind =] theorem affineEnsembleParam_one (δ : ℝ) : affineEnsembleParam δ 1 = 1 + δ := by
  simp [affineEnsembleParam_def]
@[simp, grind =] theorem affineEnsembleParam_neg_one (δ : ℝ) :
    affineEnsembleParam δ (-1) = 1 - δ := by rw [affineEnsembleParam_def]; ring

/-- For $\delta > 0$, `affineEnsembleParam δ εStar` lies in `ensembleInterval δ` if and only if
$\varepsilon^* \in [-1, 1]$. -/
theorem affineEnsembleParam_mem_ensembleInterval_iff {δ εStar : ℝ} (hδ : 0 < δ) :
    affineEnsembleParam δ εStar ∈ ensembleInterval δ ↔ εStar ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [mem_ensembleInterval_iff, Set.mem_Icc, affineEnsembleParam_def]
  constructor <;> intro h <;> constructor <;> nlinarith

/-- For $\delta \ge 0$, `affineEnsembleParam δ` maps $[-1, 1]$ surjectively onto
`ensembleInterval δ`. -/
theorem image_affineEnsembleParam_Icc {δ : ℝ} (hδ : 0 ≤ δ) :
    affineEnsembleParam δ '' Set.Icc (-1 : ℝ) 1 = ensembleInterval δ := by
  ext ε
  simp only [Set.mem_image, Set.mem_Icc, mem_ensembleInterval_iff, affineEnsembleParam_def]
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · exact ⟨fun ⟨_, _, h⟩ ↦ by simp [← h], fun hε ↦ ⟨0, ⟨by norm_num, by norm_num⟩, by linarith⟩⟩
  · refine ⟨fun ⟨s, ⟨h1, h2⟩, h⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    exact ⟨(ε - 1) / δ, ⟨(le_div_iff₀ hδ_pos).mpr (by linarith),
      (div_le_iff₀ hδ_pos).mpr (by linarith)⟩, by field_simp; ring⟩

/-- The single-photon recoil frequency $\omega_r = \hbar k_0^2 / (2m)$. -/
def recoilFreq (ℏ m k₀ : ℝ) : ℝ := ℏ * k₀ ^ 2 / (2 * m)
theorem recoilFreq_def (ℏ m k₀ : ℝ) : recoilFreq ℏ m k₀ = ℏ * k₀ ^ 2 / (2 * m) := rfl

/-- The photon recoil frequency is strictly positive for $\hbar > 0$, $m > 0$, and $k_0 \ne 0$. -/
theorem recoilFreq_pos {ℏ m k₀ : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) (hk₀ : k₀ ≠ 0) :
    0 < recoilFreq ℏ m k₀ := by
  rw [recoilFreq_def]; have hk₀_sq : 0 < k₀ ^ 2 := sq_pos_of_ne_zero hk₀; positivity

/-- The photon recoil frequency is nonnegative when $\hbar \ge 0$ and $m \ge 0$. -/
theorem recoilFreq_nonneg {ℏ m : ℝ} (hℏ : 0 ≤ ℏ) (hm : 0 ≤ m) (k₀ : ℝ) :
    0 ≤ recoilFreq ℏ m k₀ := by rw [recoilFreq_def]; positivity

/-- The kinetic cutoff frequency $(2 N^+)^2 \hbar k_0^2 / (2m)$ equals $(2 N^+)^2 \omega_r$. -/
theorem cutoff_energy_eq_mul_recoilFreq (Nplus : ℕ) (ℏ m k₀ : ℝ) :
    (2 * (Nplus : ℝ)) ^ 2 * (ℏ * k₀ ^ 2 / (2 * m)) =
      (2 * (Nplus : ℝ)) ^ 2 * recoilFreq ℏ m k₀ := rfl

/-- For any integer diffraction index $n$, the free-particle kinetic frequency
$(\hbar / (2m)) (2 n k_0)^2$ equals $(2n)^2 \omega_r$. -/
theorem kinetic_freq_eq_mul_recoilFreq (n : ℤ) (ℏ m k₀ : ℝ) :
    (ℏ / (2 * m)) * (2 * (n : ℝ) * k₀) ^ 2 = (2 * (n : ℝ)) ^ 2 * recoilFreq ℏ m k₀ := by
  rw [recoilFreq_def]; ring

/-! ### 2. Standing-wave Schrödinger PDE and coupled Raman-Nath ODEs -/

/-- The spatial optical standing-wave light-shift potential $\varepsilon \Omega \cos(2 k_0 x)$. -/
def standingWavePotential (ε Ω k₀ x : ℝ) : ℝ := ε * Ω * Real.cos (2 * k₀ * x)
theorem standingWavePotential_def (ε Ω k₀ x : ℝ) :
    standingWavePotential ε Ω k₀ x = ε * Ω * Real.cos (2 * k₀ * x) := rfl
@[simp, grind =] theorem standingWavePotential_zero_eps (Ω k₀ x : ℝ) :
    standingWavePotential 0 Ω k₀ x = 0 := by simp [standingWavePotential_def]
@[simp, grind =] theorem standingWavePotential_zero_control (ε k₀ x : ℝ) :
    standingWavePotential ε 0 k₀ x = 0 := by simp [standingWavePotential_def]
@[simp, grind =] theorem standingWavePotential_zero_pos (ε Ω k₀ : ℝ) :
    standingWavePotential ε Ω k₀ 0 = ε * Ω := by simp [standingWavePotential_def]
@[simp]
theorem standingWavePotential_neg_pos (ε Ω k₀ x : ℝ) :
    standingWavePotential ε Ω k₀ (-x) = standingWavePotential ε Ω k₀ x := by
  simp [standingWavePotential_def, mul_neg, Real.cos_neg]

/-- The 1D spatial Schrödinger Hamiltonian operator
$(-\frac{\hbar}{2m} \frac{d^2}{dx^2} + \varepsilon \Omega \cos(2 k_0 x)) \varphi(x)$. -/
def schrodingerSpatialOp (ℏ m ε Ω k₀ : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((ℏ / (2 * m) : ℝ) : ℂ) * deriv (deriv φ) x + (standingWavePotential ε Ω k₀ x : ℂ) * φ x
theorem schrodingerSpatialOp_def (ℏ m ε Ω k₀ : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    schrodingerSpatialOp ℏ m ε Ω k₀ φ x =
      -((ℏ / (2 * m) : ℝ) : ℂ) * deriv (deriv φ) x +
        (standingWavePotential ε Ω k₀ x : ℂ) * φ x := rfl

/-- Pointwise satisfaction of the 1D standing-wave Schrödinger equation
$i \partial_t \psi(x, t) = (-\frac{\hbar}{2m} \partial_x^2 + \varepsilon \Omega(t) \cos(2 k_0 x))
\psi(x, t)$ for all $(x, t) \in \mathbb{R}^2$. -/
def SatisfiesSchrodingerPDE (ℏ m k₀ ε : ℝ) (Ω : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, HasDerivAt (fun s ↦ ψ x s)
    (-Complex.I * schrodingerSpatialOp ℏ m ε (Ω t) k₀ (fun y ↦ ψ y t) x) t
theorem satisfiesSchrodingerPDE_def (ℏ m k₀ ε : ℝ) (Ω : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) :
    SatisfiesSchrodingerPDE ℏ m k₀ ε Ω ψ =
      ∀ x t : ℝ, HasDerivAt (fun s ↦ ψ x s)
        (-Complex.I * schrodingerSpatialOp ℏ m ε (Ω t) k₀ (fun y ↦ ψ y t) x) t := rfl
@[simp, grind =]
theorem satisfiesSchrodingerPDE_iff {ℏ m k₀ ε : ℝ} {Ω : ℝ → ℝ} {ψ : ℝ → ℝ → ℂ} :
    SatisfiesSchrodingerPDE ℏ m k₀ ε Ω ψ ↔
      ∀ x t : ℝ, HasDerivAt (fun s ↦ ψ x s)
        (-Complex.I * schrodingerSpatialOp ℏ m ε (Ω t) k₀ (fun y ↦ ψ y t) x) t := Iff.rfl

/-- Characterization of `SatisfiesSchrodingerPDE` directly in the $i \dot{\psi} = H \psi$ form via
existence of a time derivative `dψ` satisfying `Complex.I * dψ = schrodingerSpatialOp ...`. -/
theorem satisfiesSchrodingerPDE_iff_exists_mul_I_eq {ℏ m k₀ ε : ℝ} {Ω : ℝ → ℝ}
    {ψ : ℝ → ℝ → ℂ} :
    SatisfiesSchrodingerPDE ℏ m k₀ ε Ω ψ ↔
      ∀ x t : ℝ, ∃ dψ : ℂ, HasDerivAt (fun s ↦ ψ x s) dψ t ∧
        Complex.I * dψ = schrodingerSpatialOp ℏ m ε (Ω t) k₀ (fun y ↦ ψ y t) x := by
  rw [satisfiesSchrodingerPDE_iff]
  refine ⟨fun h x t ↦ ⟨_, h x t, by rw [← mul_assoc]; simp⟩, fun h x t ↦ ?_⟩
  rcases h x t with ⟨dψ, hdψ, hEq⟩
  have hdψ_eq : dψ = -Complex.I * schrodingerSpatialOp ℏ m ε (Ω t) k₀ (fun y ↦ ψ y t) x := by
    rw [← hEq, ← mul_assoc]; simp
  exact hdψ_eq ▸ hdψ

/-- Characterization of `SatisfiesSchrodingerPDE` in terms of `deriv`: at every $(x, t)$, the map
$s \mapsto \psi(x, s)$ is differentiable at $t$ and satisfies
$i \partial_t \psi(x, t) = (-\frac{\hbar}{2m} \partial_x^2 + \varepsilon \Omega(t) \cos(2 k_0 x))
\psi(x, t)$. -/
theorem satisfiesSchrodingerPDE_iff_mul_I_deriv_eq {ℏ m k₀ ε : ℝ} {Ω : ℝ → ℝ}
    {ψ : ℝ → ℝ → ℂ} :
    SatisfiesSchrodingerPDE ℏ m k₀ ε Ω ψ ↔
      ∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ ψ x s) t ∧
        Complex.I * deriv (fun s ↦ ψ x s) t =
          schrodingerSpatialOp ℏ m ε (Ω t) k₀ (fun y ↦ ψ y t) x := by
  rw [satisfiesSchrodingerPDE_iff_exists_mul_I_eq]
  exact ⟨fun h x t ↦ let ⟨dψ, hd, hEq⟩ := h x t; ⟨hd.differentiableAt, hd.deriv.symm ▸ hEq⟩,
    fun h x t ↦ ⟨_, (h x t).1.hasDerivAt, (h x t).2⟩⟩

/-- The $n$-th Bloch plane-wave mode $\exp(i (2 n k_0 + k) x)$ at quasimomentum $k$ and optical
wave number $k_0$. -/
def blochMode (k₀ k : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((2 * (n : ℝ) * k₀ + k) * x : ℝ) : ℂ))
theorem blochMode_def (k₀ k : ℝ) (n : ℤ) (x : ℝ) :
    blochMode k₀ k n x = Complex.exp (Complex.I * (((2 * (n : ℝ) * k₀ + k) * x : ℝ) : ℂ)) := rfl
@[simp, grind =]
theorem blochMode_zero_pos (k₀ k : ℝ) (n : ℤ) : blochMode k₀ k n 0 = 1 := by simp [blochMode_def]
@[simp]
theorem norm_blochMode (k₀ k : ℝ) (n : ℤ) (x : ℝ) : ‖blochMode k₀ k n x‖ = 1 := by
  rw [blochMode_def, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

/-- Spatial derivative of `blochMode`: $\frac{d}{dx} e^{i (2 n k_0 + k) x} =
i (2 n k_0 + k) e^{i (2 n k_0 + k) x}$. -/
theorem hasDerivAt_blochMode (k₀ k : ℝ) (n : ℤ) (x : ℝ) :
    HasDerivAt (blochMode k₀ k n)
      (Complex.I * ((2 * (n : ℝ) * k₀ + k : ℝ) : ℂ) * blochMode k₀ k n x) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ (2 * (n : ℝ) * k₀ + k) * y) (2 * (n : ℝ) * k₀ + k) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * (n : ℝ) * k₀ + k)
  have hc : HasDerivAt (fun y : ℝ ↦ Complex.I * (((2 * (n : ℝ) * k₀ + k) * y : ℝ) : ℂ))
      (Complex.I * ((2 * (n : ℝ) * k₀ + k : ℝ) : ℂ)) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hlin).const_mul Complex.I
  unfold blochMode; exact hc.cexp.congr_deriv (by ring)

/-- Every `blochMode` is differentiable on $\mathbb{R}$. -/
theorem differentiable_blochMode (k₀ k : ℝ) (n : ℤ) : Differentiable ℝ (blochMode k₀ k n) :=
  fun x ↦ (hasDerivAt_blochMode k₀ k n x).differentiableAt
@[simp]
theorem deriv_blochMode (k₀ k : ℝ) (n : ℤ) (x : ℝ) :
    deriv (blochMode k₀ k n) x =
      Complex.I * ((2 * (n : ℝ) * k₀ + k : ℝ) : ℂ) * blochMode k₀ k n x :=
  (hasDerivAt_blochMode k₀ k n x).deriv

/-- Second spatial derivative of `blochMode`:
$\frac{d^2}{dx^2} e^{i (2 n k_0 + k) x} = -(2 n k_0 + k)^2 e^{i (2 n k_0 + k) x}$. -/
@[simp]
theorem deriv_deriv_blochMode (k₀ k : ℝ) (n : ℤ) (x : ℝ) :
    deriv (deriv (blochMode k₀ k n)) x =
      -(((2 * (n : ℝ) * k₀ + k) ^ 2 : ℝ) : ℂ) * blochMode k₀ k n x := by
  rw [funext (deriv_blochMode k₀ k n), ((hasDerivAt_blochMode k₀ k n x).const_mul _).deriv]
  push_cast
  calc
    Complex.I * (2 * (n : ℂ) * k₀ + k) * (Complex.I * (2 * (n : ℂ) * k₀ + k) * blochMode k₀ k n x)
      = (Complex.I * Complex.I) * (2 * (n : ℂ) * k₀ + k) ^ 2 * blochMode k₀ k n x := by ring
    _ = -(2 * (n : ℂ) * k₀ + k) ^ 2 * blochMode k₀ k n x := by rw [Complex.I_mul_I]; ring

/-- Standing-wave cosine ladder identity on Bloch modes:
$\cos(2 k_0 x) e^{i (2 n k_0 + k) x} = \frac{1}{2} (e^{i (2(n - 1) k_0 + k) x} +
e^{i (2(n + 1) k_0 + k) x})$. -/
theorem cos_two_mul_blochMode (k₀ k : ℝ) (n : ℤ) (x : ℝ) :
    (Real.cos (2 * k₀ * x) : ℂ) * blochMode k₀ k n x =
      (blochMode k₀ k (n - 1) x + blochMode k₀ k (n + 1) x) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos, blochMode_def, blochMode_def, blochMode_def]
  calc
    (Complex.exp (((2 * k₀ * x : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-((2 * k₀ * x : ℝ) : ℂ) * Complex.I)) / 2 *
        Complex.exp (Complex.I * (((2 * (n : ℝ) * k₀ + k) * x : ℝ) : ℂ))
      = (Complex.exp (-((2 * k₀ * x : ℝ) : ℂ) * Complex.I) *
          Complex.exp (Complex.I * (((2 * (n : ℝ) * k₀ + k) * x : ℝ) : ℂ)) +
        Complex.exp (((2 * k₀ * x : ℝ) : ℂ) * Complex.I) *
          Complex.exp (Complex.I * (((2 * (n : ℝ) * k₀ + k) * x : ℝ) : ℂ))) / 2 := by ring
    _ = (Complex.exp (-((2 * k₀ * x : ℝ) : ℂ) * Complex.I +
          Complex.I * (((2 * (n : ℝ) * k₀ + k) * x : ℝ) : ℂ)) +
        Complex.exp (((2 * k₀ * x : ℝ) : ℂ) * Complex.I +
          Complex.I * (((2 * (n : ℝ) * k₀ + k) * x : ℝ) : ℂ))) / 2 := by
          rw [← Complex.exp_add, ← Complex.exp_add]
    _ = _ := by congr 2 <;> congr 1 <;> push_cast <;> ring

/-- Fourier orthogonality of `blochMode` over one optical lattice period $[0, \pi / k_0]$ for
$k_0 > 0$. -/
theorem integral_conj_blochMode_mul {k₀ : ℝ} (hk₀ : 0 < k₀) (k : ℝ) (m n : ℤ) :
    (∫ x in (0 : ℝ)..(Real.pi / k₀),
      starRingEnd ℂ (blochMode k₀ k m x) * blochMode k₀ k n x) =
      if m = n then ((Real.pi / k₀ : ℝ) : ℂ) else 0 := by
  have hprod : ∀ x : ℝ, starRingEnd ℂ (blochMode k₀ k m x) * blochMode k₀ k n x =
      Complex.exp ((Complex.I * ((2 * ((n : ℝ) - (m : ℝ)) * k₀ : ℝ) : ℂ)) * (x : ℂ)) := fun x ↦ by
    rw [blochMode_def, blochMode_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  simp_rw [hprod]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp only [hmn, ↓reduceIte]
    set c : ℂ := Complex.I * ((2 * ((n : ℝ) - (m : ℝ)) * k₀ : ℝ) : ℂ)
    have hsub_ne : (n : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne (Ne.symm hmn))
    have hc_ne : c ≠ 0 := mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hsub_ne) hk₀.ne'))
    have hperiod : c * ((Real.pi / k₀ : ℝ) : ℂ) =
        (((n - m : ℤ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have hk₀_c : (k₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk₀.ne'
      dsimp [c]; push_cast; field_simp [hk₀_c]
    rw [integral_exp_mul_complex hc_ne, hperiod, Complex.exp_int_mul_two_pi_mul_I,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

/-- The right-hand side of the $n$-th Raman-Nath equation (prior to the $-i$ factor):
$\frac{\hbar}{2m} (2 n k_0 + k)^2 C_n + \frac{\varepsilon \Omega}{2} (C_{n - 1} + C_{n + 1})$. -/
def ramanNathRHS (ℏ m k₀ k ε Ω : ℝ) (C : ℤ → ℂ) (n : ℤ) : ℂ :=
  (((ℏ / (2 * m)) * (2 * (n : ℝ) * k₀ + k) ^ 2 : ℝ) : ℂ) * C n +
    ((ε * Ω / 2 : ℝ) : ℂ) * (C (n - 1) + C (n + 1))
theorem ramanNathRHS_def (ℏ m k₀ k ε Ω : ℝ) (C : ℤ → ℂ) (n : ℤ) :
    ramanNathRHS ℏ m k₀ k ε Ω C n =
      (((ℏ / (2 * m)) * (2 * (n : ℝ) * k₀ + k) ^ 2 : ℝ) : ℂ) * C n +
        ((ε * Ω / 2 : ℝ) : ℂ) * (C (n - 1) + C (n + 1)) := rfl

/-- Finite-support Bloch wave packet $\psi(x, t) = \sum_{n \in S} C_n(t) e^{i (2 n k_0 + k) x}$. -/
def blochWave (k₀ k : ℝ) (S : Finset ℤ) (C : ℤ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  ∑ n ∈ S, C n t * blochMode k₀ k n x
theorem blochWave_def (k₀ k : ℝ) (S : Finset ℤ) (C : ℤ → ℝ → ℂ) (x t : ℝ) :
    blochWave k₀ k S C x t = ∑ n ∈ S, C n t * blochMode k₀ k n x := rfl
private lemma subset_expanded_left (S : Finset ℤ) :
    S ⊆ S ∪ S.image (· - 1) ∪ S.image (· + 1) :=
  fun _ hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hx)
private lemma ramanNathRHS_eq_zero_of_not_mem_expanded {S : Finset ℤ} {C : ℤ → ℂ}
    (hC : ∀ n ∉ S, C n = 0) {ℏ m k₀ k ε Ω : ℝ} {r : ℤ}
    (hr : r ∉ S ∪ S.image (· - 1) ∪ S.image (· + 1)) :
    ramanNathRHS ℏ m k₀ k ε Ω C r = 0 := by
  have hrS : r ∉ S := fun h ↦ hr (subset_expanded_left S h)
  have hr_add : r + 1 ∉ S := fun h ↦ hr <| Finset.mem_union_left _ <|
    Finset.mem_union_right _ <| Finset.mem_image.mpr ⟨r + 1, h, by omega⟩
  have hr_sub : r - 1 ∉ S := fun h ↦ hr <| Finset.mem_union_right _ <|
    Finset.mem_image.mpr ⟨r - 1, h, by omega⟩
  rw [ramanNathRHS_def, hC r hrS, hC (r - 1) hr_sub, hC (r + 1) hr_add]; ring
private lemma blochWave_eq_sum_expanded (k₀ k : ℝ) {S : Finset ℤ} {C : ℤ → ℝ → ℂ}
    (hC : ∀ n ∉ S, ∀ t, C n t = 0) (x t : ℝ) :
    blochWave k₀ k S C x t =
      ∑ r ∈ S ∪ S.image (· - 1) ∪ S.image (· + 1), C r t * blochMode k₀ k r x := by
  rw [blochWave_def, ← Finset.sum_subset (subset_expanded_left S)]
  intro r _ hrS; simp [hC r hrS t]

/-- Action of `schrodingerSpatialOp` on a finite-support `blochWave`: the resulting wave function
is a Bloch superposition over $S \cup (S - 1) \cup (S + 1)$ with coefficients given by
`ramanNathRHS`. -/
theorem schrodingerSpatialOp_blochWave (ℏ m ε Ω k₀ k : ℝ) (S : Finset ℤ)
    (C : ℤ → ℝ → ℂ) (hC : ∀ n ∉ S, ∀ t, C n t = 0) (x t : ℝ) :
    schrodingerSpatialOp ℏ m ε Ω k₀ (fun y ↦ blochWave k₀ k S C y t) x =
      ∑ r ∈ S ∪ S.image (· - 1) ∪ S.image (· + 1),
        ramanNathRHS ℏ m k₀ k ε Ω (fun j ↦ C j t) r * blochMode k₀ k r x := by
  set S' := S ∪ S.image (· - 1) ∪ S.image (· + 1)
  have hd1 : ∀ y : ℝ, deriv (fun z ↦ ∑ n ∈ S, C n t * blochMode k₀ k n z) y =
      ∑ n ∈ S, C n t * deriv (blochMode k₀ k n) y := fun y ↦ by
    refine (HasDerivAt.fun_sum fun n _ ↦ ?_).deriv
    rw [deriv_blochMode]; exact (hasDerivAt_blochMode k₀ k n y).const_mul (C n t)
  have hd2 : deriv (deriv (fun z ↦ ∑ n ∈ S, C n t * blochMode k₀ k n z)) x =
      ∑ n ∈ S, C n t * deriv (deriv (blochMode k₀ k n)) x := by
    rw [funext hd1]; refine (HasDerivAt.fun_sum fun n _ ↦ ?_).deriv
    have hdd : DifferentiableAt ℝ (deriv (blochMode k₀ k n)) x := by
      rw [funext (deriv_blochMode k₀ k n)]; exact (differentiable_blochMode k₀ k n x).const_mul _
    exact hdd.hasDerivAt.const_mul (C n t)
  rw [schrodingerSpatialOp_def]
  change -((ℏ / (2 * m) : ℝ) : ℂ) * deriv (deriv (fun z ↦ ∑ n ∈ S, C n t * blochMode k₀ k n z)) x +
      (standingWavePotential ε Ω k₀ x : ℂ) * (∑ n ∈ S, C n t * blochMode k₀ k n x) = _
  rw [hd2, standingWavePotential_def]; simp_rw [deriv_deriv_blochMode, Finset.mul_sum]
  have hpot : ∑ n ∈ S, (((ε * Ω * Real.cos (2 * k₀ * x) : ℝ) : ℂ) * (C n t * blochMode k₀ k n x)) =
      (∑ n ∈ S, ((ε * Ω / 2 : ℝ) : ℂ) * C n t * blochMode k₀ k (n - 1) x) +
        ∑ n ∈ S, ((ε * Ω / 2 : ℝ) : ℂ) * C n t * blochMode k₀ k (n + 1) x := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show ((ε * Ω * Real.cos (2 * k₀ * x) : ℝ) : ℂ) =
        ((ε * Ω : ℝ) : ℂ) * (Real.cos (2 * k₀ * x) : ℂ) by push_cast; ring]
    calc
      ((ε * Ω : ℝ) : ℂ) * (Real.cos (2 * k₀ * x) : ℂ) * (C n t * blochMode k₀ k n x)
        = ((ε * Ω : ℝ) : ℂ) * C n t * ((Real.cos (2 * k₀ * x) : ℂ) * blochMode k₀ k n x) := by ring
      _ = ((ε * Ω : ℝ) : ℂ) * C n t *
            ((blochMode k₀ k (n - 1) x + blochMode k₀ k (n + 1) x) / 2) := by
            rw [cos_two_mul_blochMode]
      _ = ((ε * Ω / 2 : ℝ) : ℂ) * C n t * blochMode k₀ k (n - 1) x +
            ((ε * Ω / 2 : ℝ) : ℂ) * C n t * blochMode k₀ k (n + 1) x := by push_cast; ring
  have hkin_ext :
      ∑ n ∈ S, -((ℏ / (2 * m) : ℝ) : ℂ) *
          (C n t * (-(((2 * (n : ℝ) * k₀ + k) ^ 2 : ℝ) : ℂ) * blochMode k₀ k n x)) =
        ∑ r ∈ S', (((ℏ / (2 * m)) * (2 * (r : ℝ) * k₀ + k) ^ 2 : ℝ) : ℂ) *
          C r t * blochMode k₀ k r x := by
    rw [← Finset.sum_subset (subset_expanded_left S)]
    · exact Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
    · intro r _ hrS; rw [hC r hrS t]; ring
  have hshift_sub :
      ∑ n ∈ S, ((ε * Ω / 2 : ℝ) : ℂ) * C n t * blochMode k₀ k (n - 1) x =
        ∑ r ∈ S', ((ε * Ω / 2 : ℝ) : ℂ) * C (r + 1) t * blochMode k₀ k r x := by
    have himg : S.image (· - 1) ⊆ S' := fun r hr ↦
      Finset.mem_union_left _ (Finset.mem_union_right _ hr)
    rw [← Finset.sum_subset himg, Finset.sum_image (by intro a _ b _ hab; dsimp at hab; omega)]
    · exact Finset.sum_congr rfl fun n _ ↦ by rw [show n - 1 + 1 = n by omega]
    · intro r _ hr_img
      rw [hC (r + 1) (fun h ↦ hr_img (Finset.mem_image.mpr ⟨r + 1, h, by omega⟩)) t]; ring
  have hshift_add :
      ∑ n ∈ S, ((ε * Ω / 2 : ℝ) : ℂ) * C n t * blochMode k₀ k (n + 1) x =
        ∑ r ∈ S', ((ε * Ω / 2 : ℝ) : ℂ) * C (r - 1) t * blochMode k₀ k r x := by
    rw [← Finset.sum_subset Finset.subset_union_right,
      Finset.sum_image (by intro a _ b _ hab; dsimp at hab; omega)]
    · exact Finset.sum_congr rfl fun n _ ↦ by rw [show n + 1 - 1 = n by omega]
    · intro r _ hr_img
      rw [hC (r - 1) (fun h ↦ hr_img (Finset.mem_image.mpr ⟨r - 1, h, by omega⟩)) t]; ring
  rw [hpot, hkin_ext, hshift_sub, hshift_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [ramanNathRHS_def]; ring

/-- Forward Bloch-to-Raman-Nath implication: if a finite-support coefficient family $C_n(t)$
vanishes outside $S$ and satisfies the coupled Raman-Nath ODE for every integer mode $n \in
\mathbb{Z}$, then `blochWave k₀ k S C` satisfies the 1D standing-wave Schrödinger equation. -/
theorem satisfiesSchrodingerPDE_blochWave_of_ramanNath {ℏ m k₀ k ε : ℝ} {Ω : ℝ → ℝ}
    {S : Finset ℤ} {C : ℤ → ℝ → ℂ} (hC_supp : ∀ n ∉ S, ∀ t, C n t = 0)
    (hRN : ∀ (n : ℤ) (t : ℝ),
      HasDerivAt (C n) (-Complex.I * ramanNathRHS ℏ m k₀ k ε (Ω t) (fun j ↦ C j t) n) t) :
    SatisfiesSchrodingerPDE ℏ m k₀ ε Ω (blochWave k₀ k S C) := by
  intro x t
  rw [funext (blochWave_eq_sum_expanded k₀ k hC_supp x),
    schrodingerSpatialOp_blochWave ℏ m ε (Ω t) k₀ k S C hC_supp x t, Finset.mul_sum]
  refine (HasDerivAt.fun_sum fun r _ ↦ (hRN r t).mul_const (blochMode k₀ k r x)).congr_deriv ?_
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Bloch-to-Raman-Nath equivalence theorem: for $k_0 > 0$ and a coefficient family $C_n(t)$
supported in a finite set $S \subset \mathbb{Z}$ with differentiable active modes, the Bloch
superposition `blochWave k₀ k S C` satisfies the 1D standing-wave Schrödinger equation if and only
if every mode $n \in \mathbb{Z}$ satisfies the coupled Raman-Nath ODE. -/
theorem satisfiesSchrodingerPDE_blochWave_iff_ramanNath {ℏ m k₀ k ε : ℝ} (hk₀ : 0 < k₀)
    {Ω : ℝ → ℝ} {S : Finset ℤ} {C : ℤ → ℝ → ℂ} (hC_supp : ∀ n ∉ S, ∀ t, C n t = 0)
    (hC_diff : ∀ n ∈ S, Differentiable ℝ (C n)) :
    SatisfiesSchrodingerPDE ℏ m k₀ ε Ω (blochWave k₀ k S C) ↔
      ∀ (n : ℤ) (t : ℝ),
        HasDerivAt (C n) (-Complex.I * ramanNathRHS ℏ m k₀ k ε (Ω t) (fun j ↦ C j t) n) t := by
  refine ⟨fun hPDE n t ↦ ?_, satisfiesSchrodingerPDE_blochWave_of_ramanNath hC_supp⟩
  set S' := S ∪ S.image (· - 1) ∪ S.image (· + 1)
  have hdiff_all : ∀ r : ℤ, Differentiable ℝ (C r) := fun r ↦ by
    by_cases hr : r ∈ S
    · exact hC_diff r hr
    · rw [show C r = fun _ ↦ 0 from funext (hC_supp r hr)]; exact differentiable_const 0
  have hpde_sum : ∀ y : ℝ, ∑ r ∈ S', deriv (C r) t * blochMode k₀ k r y =
      ∑ r ∈ S', (-Complex.I * ramanNathRHS ℏ m k₀ k ε (Ω t) (fun j ↦ C j t) r) *
        blochMode k₀ k r y := fun y ↦ by
    have hd1 : HasDerivAt (fun s ↦ blochWave k₀ k S C y s)
        (∑ r ∈ S', deriv (C r) t * blochMode k₀ k r y) t := by
      rw [funext (blochWave_eq_sum_expanded k₀ k hC_supp y)]
      exact HasDerivAt.fun_sum fun r _ ↦
        ((hdiff_all r t).hasDerivAt).mul_const (blochMode k₀ k r y)
    have hd2 : HasDerivAt (fun s ↦ blochWave k₀ k S C y s)
        (∑ r ∈ S', (-Complex.I * ramanNathRHS ℏ m k₀ k ε (Ω t) (fun j ↦ C j t) r) *
          blochMode k₀ k r y) t := by
      refine (hPDE y t).congr_deriv ?_
      rw [schrodingerSpatialOp_blochWave ℏ m ε (Ω t) k₀ k S C hC_supp y t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    exact hd1.unique hd2
  by_cases hnS' : n ∈ S'
  · have eval_proj : ∀ coeff : ℤ → ℂ,
        (∫ x in (0 : ℝ)..(Real.pi / k₀),
          starRingEnd ℂ (blochMode k₀ k n x) * ∑ r ∈ S', coeff r * blochMode k₀ k r x) =
          coeff n * ((Real.pi / k₀ : ℝ) : ℂ) := fun coeff ↦ by
      have hrew : (fun x ↦ starRingEnd ℂ (blochMode k₀ k n x) *
          ∑ r ∈ S', coeff r * blochMode k₀ k r x) =
          fun x ↦ ∑ r ∈ S', coeff r *
            (starRingEnd ℂ (blochMode k₀ k n x) * blochMode k₀ k r x) := by
        ext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hrew, intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul, integral_conj_blochMode_mul hk₀ k n]
        rw [Finset.sum_eq_single n]
        · simp
        · intro r _ hrn; simp [Ne.symm hrn]
        · intro habs; exact absurd hnS' habs
      · intro r _; refine Continuous.intervalIntegrable ?_ _ _; unfold blochMode; fun_prop
    have hint_eq :
        (∫ x in (0 : ℝ)..(Real.pi / k₀),
          starRingEnd ℂ (blochMode k₀ k n x) * ∑ r ∈ S', deriv (C r) t * blochMode k₀ k r x) =
        ∫ x in (0 : ℝ)..(Real.pi / k₀),
          starRingEnd ℂ (blochMode k₀ k n x) *
            ∑ r ∈ S', (-Complex.I * ramanNathRHS ℏ m k₀ k ε (Ω t) (fun j ↦ C j t) r) *
              blochMode k₀ k r x := by congr 1; ext x; rw [hpde_sum x]
    rw [eval_proj, eval_proj] at hint_eq
    have hpi_ne : ((Real.pi / k₀ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_ne_zero Real.pi_ne_zero hk₀.ne')
    exact (mul_right_cancel₀ hpi_ne hint_eq) ▸ (hdiff_all n t).hasDerivAt
  · have hnS : n ∉ S := fun h ↦ hnS' (subset_expanded_left S h)
    rw [show C n = fun _ ↦ 0 from funext (hC_supp n hnS),
      ramanNathRHS_eq_zero_of_not_mem_expanded (fun r hr ↦ hC_supp r hr t) hnS', mul_zero]
    exact hasDerivAt_const t (0 : ℂ)

/-! ### 3. Symmetric/antisymmetric modes and the truncated $(N^+ + 1)$-level BEC ensemble -/

/-- The $(N^+ + 1) \times (N^+ + 1)$ diagonal kinetic drift matrix
$\mathrm{diag}(0, 4, 16, \dots, (2 N^+)^2)$. -/
def becDriftMatrix (Nplus : ℕ) : Matrix (Fin (Nplus + 1)) (Fin (Nplus + 1)) ℝ :=
  Matrix.diagonal fun j ↦ (2 * (j.1 : ℝ)) ^ 2
theorem becDriftMatrix_def (Nplus : ℕ) :
    becDriftMatrix Nplus = Matrix.diagonal fun j ↦ (2 * (j.1 : ℝ)) ^ 2 := rfl
theorem becDriftMatrix_apply (Nplus : ℕ) (i j : Fin (Nplus + 1)) :
    becDriftMatrix Nplus i j = if i = j then (2 * (i.1 : ℝ)) ^ 2 else 0 :=
  Matrix.diagonal_apply _ i j
@[simp, grind =] theorem becDriftMatrix_apply_same (Nplus : ℕ) (i : Fin (Nplus + 1)) :
    becDriftMatrix Nplus i i = (2 * (i.1 : ℝ)) ^ 2 := Matrix.diagonal_apply_eq _ i
theorem becDriftMatrix_apply_of_ne {Nplus : ℕ} {i j : Fin (Nplus + 1)} (h : i ≠ j) :
    becDriftMatrix Nplus i j = 0 := Matrix.diagonal_apply_ne _ h

/-- `becDriftMatrix Nplus` is symmetric. -/
theorem isSymm_becDriftMatrix (Nplus : ℕ) : (becDriftMatrix Nplus).IsSymm :=
  Matrix.isSymm_diagonal _

/-- The $(N^+ + 1) \times (N^+ + 1)$ tridiagonal optical coupling matrix with $\sqrt{2}$ on
entries $(0, 1)$ and $(1, 0)$ and $1$ on adjacent higher diffraction levels. -/
def becCouplingMatrix (Nplus : ℕ) : Matrix (Fin (Nplus + 1)) (Fin (Nplus + 1)) ℝ :=
  Matrix.of fun i j ↦
    if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then Real.sqrt 2
    else if (1 ≤ i.1 ∧ j.1 = i.1 + 1) ∨ (1 ≤ j.1 ∧ i.1 = j.1 + 1) then 1 else 0
theorem becCouplingMatrix_def (Nplus : ℕ) :
    becCouplingMatrix Nplus = Matrix.of fun i j ↦
      if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then Real.sqrt 2
      else if (1 ≤ i.1 ∧ j.1 = i.1 + 1) ∨ (1 ≤ j.1 ∧ i.1 = j.1 + 1) then 1 else 0 := rfl
theorem becCouplingMatrix_apply (Nplus : ℕ) (i j : Fin (Nplus + 1)) :
    becCouplingMatrix Nplus i j =
      if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then Real.sqrt 2
      else if (1 ≤ i.1 ∧ j.1 = i.1 + 1) ∨ (1 ≤ j.1 ∧ i.1 = j.1 + 1) then 1 else 0 := rfl
@[simp, grind =] theorem becCouplingMatrix_diag (Nplus : ℕ) (i : Fin (Nplus + 1)) :
    becCouplingMatrix Nplus i i = 0 := by
  have h1 : ¬((i.1 = 0 ∧ i.1 = 1) ∨ (i.1 = 1 ∧ i.1 = 0)) := by omega
  have h2 : ¬((1 ≤ i.1 ∧ i.1 = i.1 + 1) ∨ (1 ≤ i.1 ∧ i.1 = i.1 + 1)) := by omega
  rw [becCouplingMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
@[simp] theorem becCouplingMatrix_zero_one {Nplus : ℕ} (h : 1 ≤ Nplus) :
    becCouplingMatrix Nplus 0 ⟨1, by omega⟩ = Real.sqrt 2 := by
  simp [becCouplingMatrix_apply]
@[simp] theorem becCouplingMatrix_one_zero {Nplus : ℕ} (h : 1 ≤ Nplus) :
    becCouplingMatrix Nplus ⟨1, by omega⟩ 0 = Real.sqrt 2 := by
  simp [becCouplingMatrix_apply]
@[simp] theorem becCouplingMatrix_succ {Nplus k : ℕ} (hk : 1 ≤ k) (hkN : k + 1 < Nplus + 1) :
    becCouplingMatrix Nplus ⟨k, by omega⟩ ⟨k + 1, hkN⟩ = 1 := by
  have h1 : ¬((k = 0 ∧ k + 1 = 1) ∨ (k = 1 ∧ k + 1 = 0)) := by omega
  have h2 : (1 ≤ k ∧ k + 1 = k + 1) ∨ (1 ≤ k + 1 ∧ k = k + 1 + 1) := Or.inl ⟨hk, rfl⟩
  rw [becCouplingMatrix_apply]; dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
@[simp] theorem becCouplingMatrix_succ_symm {Nplus k : ℕ} (hk : 1 ≤ k) (hkN : k + 1 < Nplus + 1) :
    becCouplingMatrix Nplus ⟨k + 1, hkN⟩ ⟨k, by omega⟩ = 1 := by
  have h1 : ¬((k + 1 = 0 ∧ k = 1) ∨ (k + 1 = 1 ∧ k = 0)) := by omega
  have h2 : (1 ≤ k + 1 ∧ k = k + 1 + 1) ∨ (1 ≤ k ∧ k + 1 = k + 1) := Or.inr ⟨hk, rfl⟩
  rw [becCouplingMatrix_apply]; dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]

/-- `becCouplingMatrix Nplus` is symmetric. -/
theorem isSymm_becCouplingMatrix (Nplus : ℕ) : (becCouplingMatrix Nplus).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, becCouplingMatrix_apply]
  have h1 : ((j.1 = 0 ∧ i.1 = 1) ∨ (j.1 = 1 ∧ i.1 = 0)) ↔
      ((i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0)) := by tauto
  have h2 : ((1 ≤ j.1 ∧ i.1 = j.1 + 1) ∨ (1 ≤ i.1 ∧ j.1 = i.1 + 1)) ↔
      ((1 ≤ i.1 ∧ j.1 = i.1 + 1) ∨ (1 ≤ j.1 ∧ i.1 = j.1 + 1)) := by tauto
  simp only [h1, h2]

/-- The real $(N^+ + 1) \times (N^+ + 1)$ symmetric BEC system matrix
$A(\varepsilon, \Omega) = A_{\mathrm{drift}} + \frac{\varepsilon \Omega}{2 \omega_r}
A_{\mathrm{couple}}$. -/
def becMatrix (Nplus : ℕ) (ωr ε Ω : ℝ) : Matrix (Fin (Nplus + 1)) (Fin (Nplus + 1)) ℝ :=
  becDriftMatrix Nplus + (ε * Ω / (2 * ωr)) • becCouplingMatrix Nplus
theorem becMatrix_def (Nplus : ℕ) (ωr ε Ω : ℝ) :
    becMatrix Nplus ωr ε Ω =
      becDriftMatrix Nplus + (ε * Ω / (2 * ωr)) • becCouplingMatrix Nplus := rfl
theorem becMatrix_apply (Nplus : ℕ) (ωr ε Ω : ℝ) (i j : Fin (Nplus + 1)) :
    becMatrix Nplus ωr ε Ω i j =
      becDriftMatrix Nplus i j + (ε * Ω / (2 * ωr)) * becCouplingMatrix Nplus i j := rfl

/-- `becMatrix Nplus ωr ε Ω` is symmetric for all parameters $\omega_r, \varepsilon, \Omega$. -/
theorem isSymm_becMatrix (Nplus : ℕ) (ωr ε Ω : ℝ) : (becMatrix Nplus ωr ε Ω).IsSymm :=
  (isSymm_becDriftMatrix Nplus).add ((isSymm_becCouplingMatrix Nplus).smul _)
@[simp, grind =] theorem becMatrix_zero_control (Nplus : ℕ) (ωr ε : ℝ) :
    becMatrix Nplus ωr ε 0 = becDriftMatrix Nplus := by simp [becMatrix_def]

/-- Subtracting the zero-control drift $A(\delta, 0)$ isolates the scaled optical coupling matrix
$\frac{\delta \Omega}{2 \omega_r} A_{\mathrm{couple}}$. -/
theorem becMatrix_sub_zero_control (Nplus : ℕ) (ωr δ Ω : ℝ) :
    becMatrix Nplus ωr δ Ω - becMatrix Nplus ωr δ 0 =
      (δ * Ω / (2 * ωr)) • becCouplingMatrix Nplus := by
  rw [becMatrix_zero_control, becMatrix_def, add_sub_cancel_left]

/-- Affine ensemble decomposition of $A(\varepsilon, \Omega)$: under
$\varepsilon = 1 + \delta \varepsilon^*$, $A(1 + \delta \varepsilon^*, \Omega) = A(1, \Omega) +
\varepsilon^* (A(\delta, \Omega) - A(\delta, 0))$. -/
theorem becMatrix_affineEnsembleParam (Nplus : ℕ) (ωr δ εStar Ω : ℝ) :
    becMatrix Nplus ωr (affineEnsembleParam δ εStar) Ω =
      becMatrix Nplus ωr 1 Ω + εStar • (becMatrix Nplus ωr δ Ω - becMatrix Nplus ωr δ 0) := by
  ext i j; rw [becMatrix_sub_zero_control]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, becMatrix_apply,
    affineEnsembleParam_def]; ring

/-- The complex $(N^+ + 1)$-level BEC vector field $-i \omega_r A(\varepsilon, \Omega) \psi$ on
`EuclideanSpace ℂ (Fin (Nplus + 1))`. -/
def becComplexRHS (Nplus : ℕ) (ωr ε Ω : ℝ)
    (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) : EuclideanSpace ℂ (Fin (Nplus + 1)) :=
  WithLp.toLp 2 ((-Complex.I * (ωr : ℂ)) • ((becMatrix Nplus ωr ε Ω).map Complex.ofReal *ᵥ ψ.ofLp))
theorem becComplexRHS_def (Nplus : ℕ) (ωr ε Ω : ℝ) (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    becComplexRHS Nplus ωr ε Ω ψ =
      WithLp.toLp 2
        ((-Complex.I * (ωr : ℂ)) • ((becMatrix Nplus ωr ε Ω).map Complex.ofReal *ᵥ ψ.ofLp)) := rfl
theorem becComplexRHS_apply (Nplus : ℕ) (ωr ε Ω : ℝ)
    (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) (i : Fin (Nplus + 1)) :
    becComplexRHS Nplus ωr ε Ω ψ i = (-Complex.I * (ωr : ℂ)) *
      ∑ j : Fin (Nplus + 1), ((becMatrix Nplus ωr ε Ω i j : ℝ) : ℂ) * ψ j := by
  simp [becComplexRHS_def, Matrix.mulVec, dotProduct]
@[simp] theorem becComplexRHS_zero (Nplus : ℕ) (ωr ε Ω : ℝ) :
    becComplexRHS Nplus ωr ε Ω 0 = 0 := by
  ext i; simp [becComplexRHS_apply]
theorem becComplexRHS_add (Nplus : ℕ) (ωr ε Ω : ℝ) (ψ φ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    becComplexRHS Nplus ωr ε Ω (ψ + φ) =
      becComplexRHS Nplus ωr ε Ω ψ + becComplexRHS Nplus ωr ε Ω φ := by
  ext i; simp [becComplexRHS_apply, mul_add, Finset.sum_add_distrib]
theorem becComplexRHS_smul (Nplus : ℕ) (ωr ε Ω : ℝ) (c : ℂ)
    (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    becComplexRHS Nplus ωr ε Ω (c • ψ) = c • becComplexRHS Nplus ωr ε Ω ψ := by
  ext i; simp only [becComplexRHS_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `becComplexRHS` bundled as a continuous $\mathbb{R}$-linear endomorphism of
`EuclideanSpace ℂ (Fin (Nplus + 1))`. -/
def becComplexCLM (Nplus : ℕ) (ωr ε Ω : ℝ) :
    EuclideanSpace ℂ (Fin (Nplus + 1)) →L[ℝ] EuclideanSpace ℂ (Fin (Nplus + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := becComplexRHS Nplus ωr ε Ω
      map_add' := becComplexRHS_add Nplus ωr ε Ω
      map_smul' := fun c ψ ↦ becComplexRHS_smul Nplus ωr ε Ω (c : ℂ) ψ }
@[simp, grind =] theorem becComplexCLM_apply (Nplus : ℕ) (ωr ε Ω : ℝ)
    (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    becComplexCLM Nplus ωr ε Ω ψ = becComplexRHS Nplus ωr ε Ω ψ := rfl

/-- Skew-Hermitian inner-product identity: $\mathrm{Re}\,\langle \psi, -i \omega_r A(\varepsilon,
\Omega) \psi \rangle = 0$ for every $\psi \in \mathbb{C}^{N^+ + 1}$. -/
theorem re_inner_becComplexRHS_self (Nplus : ℕ) (ωr ε Ω : ℝ)
    (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    (inner ℂ ψ (becComplexRHS Nplus ωr ε Ω ψ)).re = 0 := by
  rw [PiLp.inner_apply]
  set q : ℂ := ∑ i : Fin (Nplus + 1), ∑ j : Fin (Nplus + 1),
    ((becMatrix Nplus ωr ε Ω i j : ℝ) : ℂ) * (starRingEnd ℂ (ψ i) * ψ j)
  have hinner : (∑ i : Fin (Nplus + 1), inner ℂ (ψ i) (becComplexRHS Nplus ωr ε Ω ψ i)) =
      (-Complex.I * (ωr : ℂ)) * q := by
    have hterm : ∀ i : Fin (Nplus + 1), inner ℂ (ψ i) (becComplexRHS Nplus ωr ε Ω ψ i) =
        (-Complex.I * (ωr : ℂ)) * ∑ j : Fin (Nplus + 1),
          ((becMatrix Nplus ωr ε Ω i j : ℝ) : ℂ) * (starRingEnd ℂ (ψ i) * ψ j) := fun i ↦ by
      have hin : inner ℂ (ψ i) (becComplexRHS Nplus ωr ε Ω ψ i) =
          becComplexRHS Nplus ωr ε Ω ψ i * starRingEnd ℂ (ψ i) := RCLike.inner_apply _ _
      rw [hin, becComplexRHS_apply, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm]
    exact (Finset.mul_sum _ _ _).symm
  have hconj_q : starRingEnd ℂ q = q := by
    have hq_swap : starRingEnd ℂ q = ∑ i : Fin (Nplus + 1), ∑ j : Fin (Nplus + 1),
        ((becMatrix Nplus ωr ε Ω j i : ℝ) : ℂ) * (ψ j * starRingEnd ℂ (ψ i)) := by
      dsimp [q]
      simp only [map_sum, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      exact Finset.sum_comm
    rw [hq_swap]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : becMatrix Nplus ωr ε Ω j i = becMatrix Nplus ωr ε Ω i j :=
      congr_fun (congr_fun (isSymm_becMatrix Nplus ωr ε Ω) i) j
    rw [hsym]; ring
  rw [hinner]; simp [Complex.mul_re, Complex.conj_eq_iff_im.mp hconj_q]

/-- Symmetric standing-wave superposition $C^+$: $C^+_0 = C_0$ and
$C^+_{2j} = (C_j + C_{-j}) / \sqrt{2}$ for $1 \le j \le N^+$. -/
def symMode (Nplus : ℕ) (C : ℤ → ℂ) (j : Fin (Nplus + 1)) : ℂ :=
  if j.1 = 0 then C 0 else (C (j.1 : ℤ) + C (-(j.1 : ℤ))) / (Real.sqrt 2 : ℂ)
theorem symMode_def (Nplus : ℕ) (C : ℤ → ℂ) (j : Fin (Nplus + 1)) :
    symMode Nplus C j =
      if j.1 = 0 then C 0 else (C (j.1 : ℤ) + C (-(j.1 : ℤ))) / (Real.sqrt 2 : ℂ) := rfl
@[simp, grind =] theorem symMode_zero (Nplus : ℕ) (C : ℤ → ℂ) : symMode Nplus C 0 = C 0 := rfl
theorem symMode_of_ne_zero {Nplus : ℕ} (C : ℤ → ℂ) {j : Fin (Nplus + 1)} (hj : j.1 ≠ 0) :
    symMode Nplus C j = (C (j.1 : ℤ) + C (-(j.1 : ℤ))) / (Real.sqrt 2 : ℂ) := by
  simp [symMode_def, hj]

/-- Antisymmetric standing-wave superposition $C^-_{2n} = (C_n - C_{-n}) / \sqrt{2}$. -/
def antisymMode (C : ℤ → ℂ) (n : ℕ) : ℂ := (C (n : ℤ) - C (-(n : ℤ))) / (Real.sqrt 2 : ℂ)
theorem antisymMode_def (C : ℤ → ℂ) (n : ℕ) :
    antisymMode C n = (C (n : ℤ) - C (-(n : ℤ))) / (Real.sqrt 2 : ℂ) := rfl
@[simp, grind =]
theorem antisymMode_zero (C : ℤ → ℂ) : antisymMode C 0 = 0 := by simp [antisymMode_def]

/-- Parseval identity on $[-N^+, N^+]$: the squared $L^2$ norm of `symMode` plus the squared $L^2$
norm of `antisymMode` over $1 \le n \le N^+$ equals $\sum_{m = -N^+}^{N^+} \lVert C_m \rVert^2$. -/
theorem norm_sq_symMode_add_sum_antisymMode_eq (Nplus : ℕ) (C : ℤ → ℂ) :
    ‖WithLp.toLp 2 (symMode Nplus C)‖ ^ 2 +
        ∑ n ∈ Finset.Icc 1 Nplus, ‖antisymMode C n‖ ^ 2 =
      ∑ m ∈ Finset.Icc (-(Nplus : ℤ)) (Nplus : ℤ), ‖C m‖ ^ 2 := by
  have hint_split : ∀ k : ℕ, (∑ m ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), ‖C m‖ ^ 2) =
      ‖C 0‖ ^ 2 + ∑ n ∈ Finset.Icc 1 k, (‖C (n : ℤ)‖ ^ 2 + ‖C (-(n : ℤ))‖ ^ 2) := fun k ↦ by
    induction k with
    | zero => simp
    | succ r ih =>
      have hIcc_int : Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ) =
          insert (-((r + 1 : ℕ) : ℤ))
            (insert ((r + 1 : ℕ) : ℤ) (Finset.Icc (-(r : ℤ)) (r : ℤ))) := by
        ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hIcc_nat : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hmem1 :
          -((r + 1 : ℕ) : ℤ) ∉ insert ((r + 1 : ℕ) : ℤ) (Finset.Icc (-(r : ℤ)) (r : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hmem2 : ((r + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(r : ℤ)) (r : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      have hmem3 : r + 1 ∉ Finset.Icc 1 r := by simp only [Finset.mem_Icc]; omega
      rw [hIcc_int, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih, hIcc_nat,
        Finset.sum_insert hmem3]
      ring
  have hnorm : ‖WithLp.toLp 2 (symMode Nplus C)‖ ^ 2 =
      ∑ j : Fin (Nplus + 1), ‖symMode Nplus C j‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 _ _
  rw [hnorm, Fin.sum_univ_succ, symMode_zero, hint_split Nplus]
  have hbij : (∑ i : Fin Nplus, ‖symMode Nplus C i.succ‖ ^ 2) =
      ∑ n ∈ Finset.Icc 1 Nplus, ‖(C (n : ℤ) + C (-(n : ℤ))) / (Real.sqrt 2 : ℂ)‖ ^ 2 := by
    refine Finset.sum_bij (fun (i : Fin Nplus) _ ↦ i.1 + 1) ?_ ?_ ?_ ?_
    · intro i _; rw [Finset.mem_Icc]; exact ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ h; ext; omega
    · intro b hb; rw [Finset.mem_Icc] at hb
      exact ⟨⟨b - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
    · intro i _; rw [symMode_of_ne_zero C (by simp [Fin.val_succ])]; simp [Fin.val_succ]
  rw [hbij, add_assoc, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsqrt_norm : ‖(Real.sqrt 2 : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]
  rw [antisymMode_def, norm_div, norm_div, div_pow, div_pow, hsqrt_norm]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; ring

/-- Exact decoupling of `antisymMode` at $k = 0$: if $C$ satisfies the $k = 0$ Raman-Nath ODE at
modes $\pm n$ ($n \ge 1$), then `antisymMode` evolves purely in terms of adjacent antisymmetric
modes `antisymMode ... (n - 1)` and `antisymMode ... (n + 1)`, with zero coupling to `symMode`. -/
theorem hasDerivAt_antisymMode_of_ramanNath_zero {ℏ m k₀ ε : ℝ} {Ω : ℝ → ℝ}
    {C : ℤ → ℝ → ℂ} {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (hpos : HasDerivAt (C (n : ℤ))
      (-Complex.I * ramanNathRHS ℏ m k₀ 0 ε (Ω t) (fun r ↦ C r t) (n : ℤ)) t)
    (hneg : HasDerivAt (C (-(n : ℤ)))
      (-Complex.I * ramanNathRHS ℏ m k₀ 0 ε (Ω t) (fun r ↦ C r t) (-(n : ℤ))) t) :
    HasDerivAt (fun s ↦ antisymMode (fun r ↦ C r s) n)
      (-Complex.I *
        ((((ℏ / (2 * m)) * (2 * (n : ℝ) * k₀) ^ 2 : ℝ) : ℂ) *
          antisymMode (fun r ↦ C r t) n +
          ((ε * Ω t / 2 : ℝ) : ℂ) *
            (antisymMode (fun r ↦ C r t) (n - 1) +
              antisymMode (fun r ↦ C r t) (n + 1)))) t := by
  refine ((hpos.sub hneg).div_const (Real.sqrt 2 : ℂ)).congr_deriv ?_
  rw [ramanNathRHS_def, ramanNathRHS_def, antisymMode_def, antisymMode_def, antisymMode_def,
    show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega, Nat.cast_add_one,
    show -((n : ℤ) - 1) = -(n : ℤ) + 1 by omega, show -((n : ℤ) + 1) = -(n : ℤ) - 1 by omega]
  push_cast; ring
private lemma becCouplingMatrix_eq_zero_of_dist {Nplus : ℕ} {i j : Fin (Nplus + 1)}
    (h1 : ¬((i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0)))
    (h2 : ¬((1 ≤ i.1 ∧ j.1 = i.1 + 1) ∨ (1 ≤ j.1 ∧ i.1 = j.1 + 1))) :
    becCouplingMatrix Nplus i j = 0 := by
  rw [becCouplingMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
private lemma sum_becCouplingMatrix_mul_symMode {Nplus : ℕ} {C : ℤ → ℂ}
    (hTrunc : ∀ n : ℤ, Nplus < n.natAbs → C n = 0) (j : Fin (Nplus + 1)) :
    (∑ idx : Fin (Nplus + 1), ((becCouplingMatrix Nplus j idx : ℝ) : ℂ) * symMode Nplus C idx) =
      if j.1 = 0 then C 1 + C (-1)
      else ((C ((j.1 : ℤ) - 1) + C (-(j.1 : ℤ) + 1)) +
        (C ((j.1 : ℤ) + 1) + C (-(j.1 : ℤ) - 1))) / (Real.sqrt 2 : ℂ) := by
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceIte]
    have hj_eq : j = 0 := Fin.ext hj0
    subst hj_eq
    rcases Nat.eq_zero_or_pos Nplus with rfl | hNpos
    · rw [Fin.sum_univ_one, hTrunc 1 (by decide), hTrunc (-1) (by decide)]; simp
    · let idx₁ : Fin (Nplus + 1) := ⟨1, by omega⟩
      have hidx₁_ne : idx₁.1 ≠ 0 := by dsimp [idx₁]; omega
      rw [Finset.sum_eq_single idx₁]
      · rw [becCouplingMatrix_zero_one hNpos, symMode_of_ne_zero C hidx₁_ne]
        exact mul_div_cancel₀ _ hsqrt2_ne
      · intro idx _ hne
        have hv : idx.1 ≠ 1 := fun h ↦ hne (Fin.ext h)
        rw [becCouplingMatrix_eq_zero_of_dist (by omega) (by omega)]; simp
      · intro habs; exact absurd (Finset.mem_univ _) habs
  · simp only [hj0, ↓reduceIte]
    let jm1 : Fin (Nplus + 1) := ⟨j.1 - 1, by omega⟩
    have hlow : ((becCouplingMatrix Nplus j jm1 : ℝ) : ℂ) * symMode Nplus C jm1 =
        (C ((j.1 : ℤ) - 1) + C (-(j.1 : ℤ) + 1)) / (Real.sqrt 2 : ℂ) := by
      by_cases hj1 : j.1 = 1
      · have hN1 : 1 ≤ Nplus := by omega
        have hjm1_0 : jm1 = 0 := Fin.ext (by dsimp [jm1]; omega)
        have hj_1 : j = ⟨1, by omega⟩ := Fin.ext hj1
        have hsym0 : symMode Nplus C 0 = C 0 := rfl
        rw [hj1, hjm1_0, hj_1, becCouplingMatrix_one_zero hN1, hsym0]
        apply mul_right_cancel₀ hsqrt2_ne
        rw [div_mul_cancel₀ _ hsqrt2_ne]
        calc
          (Real.sqrt 2 : ℂ) * C 0 * (Real.sqrt 2 : ℂ)
            = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * C 0 := by ring
          _ = 2 * C 0 := by rw [hsqrt2_sq]
          _ = C (((1 : ℕ) : ℤ) - 1) + C (-((1 : ℕ) : ℤ) + 1) := by norm_num; ring
      · have hj_succ : j = ⟨jm1.1 + 1, by dsimp [jm1]; omega⟩ := Fin.ext (by dsimp [jm1]; omega)
        have hcoup : becCouplingMatrix Nplus j jm1 = 1 := by
          rw [hj_succ]; exact becCouplingMatrix_succ_symm (by dsimp [jm1]; omega) _
        rw [hcoup, Complex.ofReal_one, one_mul, symMode_of_ne_zero C (by dsimp [jm1]; omega),
          show (jm1.1 : ℤ) = (j.1 : ℤ) - 1 by dsimp [jm1]; omega,
          show -((j.1 : ℤ) - 1) = -(j.1 : ℤ) + 1 by omega]
    by_cases hjN : j.1 + 1 < Nplus + 1
    · let jp1 : Fin (Nplus + 1) := ⟨j.1 + 1, hjN⟩
      have hjm1_ne : jm1 ≠ jp1 := Fin.ne_of_val_ne (by dsimp [jm1, jp1]; omega)
      have hup : ((becCouplingMatrix Nplus j jp1 : ℝ) : ℂ) * symMode Nplus C jp1 =
          (C ((j.1 : ℤ) + 1) + C (-(j.1 : ℤ) - 1)) / (Real.sqrt 2 : ℂ) := by
        have hcoup : becCouplingMatrix Nplus j jp1 = 1 :=
          becCouplingMatrix_succ (Nat.one_le_iff_ne_zero.mpr hj0) hjN
        have hjp1_ne : jp1.1 ≠ 0 := by dsimp [jp1]; omega
        have hcast : (jp1.1 : ℤ) = (j.1 : ℤ) + 1 := Nat.cast_add_one j.1
        rw [hcoup, Complex.ofReal_one, one_mul, symMode_of_ne_zero C hjp1_ne, hcast,
          show -((j.1 : ℤ) + 1) = -(j.1 : ℤ) - 1 by omega]
      rw [← Finset.sum_subset (Finset.subset_univ ({jm1, jp1} : Finset (Fin (Nplus + 1))))]
      · rw [Finset.sum_pair hjm1_ne, hlow, hup, ← add_div]
      · intro idx _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hv1 : idx.1 ≠ j.1 - 1 := fun h ↦ hnot.1 (Fin.ext (by dsimp [jm1]; omega))
        have hv2 : idx.1 ≠ j.1 + 1 := fun h ↦ hnot.2 (Fin.ext (by dsimp [jp1]; omega))
        rw [becCouplingMatrix_eq_zero_of_dist (by omega) (by omega)]; simp
    · rw [Finset.sum_eq_single jm1]
      · rw [hlow, hTrunc ((j.1 : ℤ) + 1) (by omega), hTrunc (-(j.1 : ℤ) - 1) (by omega)]; ring
      · intro idx _ hne
        have hv1 : idx.1 ≠ j.1 - 1 := fun h ↦ hne (Fin.ext (by dsimp [jm1]; omega))
        have hv_lt : idx.1 < Nplus + 1 := idx.2
        rw [becCouplingMatrix_eq_zero_of_dist (by omega) (by omega)]; simp
      · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Exact reduction from the $k = 0$ Raman-Nath system truncated above $N^+$ to the $(N^+ +
1)$-level symmetric BEC ensemble ODE (`\eqref{eq:BEC_ensemble}`–`\eqref{eq:BEC_ensemble_A}`) when
$\omega_r = \mathrm{recoilFreq}\,\hbar\,m\,k_0 \ne 0$. -/
theorem hasDerivAt_symMode_eq_becComplexRHS {Nplus : ℕ} {ℏ m k₀ ε : ℝ}
    (hωr : recoilFreq ℏ m k₀ ≠ 0) {Ω : ℝ → ℝ} {C : ℤ → ℝ → ℂ}
    (hTrunc : ∀ n : ℤ, Nplus < n.natAbs → ∀ s, C n s = 0) {t : ℝ}
    (hRN : ∀ n : ℤ, n.natAbs ≤ Nplus →
      HasDerivAt (C n)
        (-Complex.I * ramanNathRHS ℏ m k₀ 0 ε (Ω t) (fun r ↦ C r t) n) t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 (symMode Nplus (fun r ↦ C r s)))
      (becComplexRHS Nplus (recoilFreq ℏ m k₀) ε (Ω t)
        (WithLp.toLp 2 (symMode Nplus (fun r ↦ C r t)))) t := by
  set ωr := recoilFreq ℏ m k₀
  have hωr_c : (ωr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωr
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  let rhs := becComplexRHS Nplus ωr ε (Ω t) (WithLp.toLp 2 (symMode Nplus (fun r ↦ C r t)))
  suffices hcoord : ∀ j : Fin (Nplus + 1),
      HasDerivAt (fun s ↦ symMode Nplus (fun r ↦ C r s) j) (rhs.ofLp j) t by
    exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2
      (symMode Nplus (fun r ↦ C r t))).comp_hasDerivAt t (hasDerivAt_pi.mpr hcoord)
  intro j
  change HasDerivAt (fun s ↦ symMode Nplus (fun r ↦ C r s) j)
    (becComplexRHS Nplus ωr ε (Ω t) (WithLp.toLp 2 (symMode Nplus (fun r ↦ C r t))) j) t
  rw [becComplexRHS_apply]
  have hsplit_sum :
      (∑ idx : Fin (Nplus + 1),
        ((becMatrix Nplus ωr ε (Ω t) j idx : ℝ) : ℂ) * symMode Nplus (fun r ↦ C r t) idx) =
      (((2 * (j.1 : ℝ)) ^ 2 : ℝ) : ℂ) * symMode Nplus (fun r ↦ C r t) j +
        ((ε * Ω t / (2 * ωr) : ℝ) : ℂ) *
          ∑ idx : Fin (Nplus + 1),
            ((becCouplingMatrix Nplus j idx : ℝ) : ℂ) * symMode Nplus (fun r ↦ C r t) idx := by
    simp_rw [becMatrix_apply]
    push_cast
    simp_rw [add_mul, mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_eq_single j]
    · simp
    · intro idx _ hne; rw [becDriftMatrix_apply_of_ne (Ne.symm hne)]; simp
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hsplit_sum, sum_becCouplingMatrix_mul_symMode (fun n hn ↦ hTrunc n hn t) j]
  by_cases hj0 : j.1 = 0
  · have hj_eq : j = 0 := Fin.ext hj0
    subst hj_eq
    refine (hRN 0 (by simp)).congr_deriv ?_
    simp only [Fin.val_zero, ↓reduceIte, ramanNathRHS_def]
    push_cast; field_simp [hωr_c]; ring
  · simp only [hj0, ↓reduceIte]
    have hfun : (fun s ↦ symMode Nplus (fun r ↦ C r s) j) =
        fun s ↦ (C (j.1 : ℤ) s + C (-(j.1 : ℤ)) s) / (Real.sqrt 2 : ℂ) :=
      funext fun s ↦ symMode_of_ne_zero _ hj0
    rw [hfun]
    refine (((hRN (j.1 : ℤ) (by omega)).add
      (hRN (-(j.1 : ℤ)) (by simp; omega))).div_const (Real.sqrt 2 : ℂ)).congr_deriv ?_
    have hkin_j : (ℏ / (2 * m)) * (2 * ((j.1 : ℤ) : ℝ) * k₀ + 0) ^ 2 =
        ωr * (2 * (j.1 : ℝ)) ^ 2 := by
      simpa [ωr, mul_comm] using kinetic_freq_eq_mul_recoilFreq (j.1 : ℤ) ℏ m k₀
    have hkin_nj : (ℏ / (2 * m)) * (2 * ((-(j.1 : ℤ) : ℤ) : ℝ) * k₀ + 0) ^ 2 =
        ωr * (2 * (j.1 : ℝ)) ^ 2 := by
      have h := kinetic_freq_eq_mul_recoilFreq (-(j.1 : ℤ)) ℏ m k₀
      push_cast at h ⊢; linarith
    rw [symMode_of_ne_zero _ hj0, ramanNathRHS_def, ramanNathRHS_def, hkin_j, hkin_nj]
    push_cast; field_simp [hωr_c, hsqrt2_ne]; ring

/-- Quantum $L^2$ norm conservation along solutions of the $(N^+ + 1)$-level BEC ODE on any
compact interval $[t_0, t_1]$ with $t_0 \le t_1$. -/
theorem norm_eq_of_becComplexODE {Nplus : ℕ} {ωr ε : ℝ} {Ω : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht₀₁ : t₀ ≤ t₁) {ψ : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))}
    (hODE : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt ψ (becComplexRHS Nplus ωr ε (Ω t) (ψ t)) t) :
    ∀ t ∈ Set.Icc t₀ t₁, ‖ψ t‖ = ‖ψ t₀‖ := by
  intro t ht
  rcases ht₀₁.eq_or_lt with rfl | htlt
  · rw [Set.Icc_self, Set.mem_singleton_iff] at ht; rw [ht]
  · have hderiv_sq : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt (fun r ↦ ‖ψ r‖ ^ 2) 0 s := fun s hs ↦ by
      have hfun : (fun r ↦ ‖ψ r‖ ^ 2) = fun r ↦ Complex.reCLM (inner ℂ (ψ r) (ψ r)) :=
        funext fun r ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (ψ r)).symm
      rw [hfun]
      refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
        (HasDerivAt.inner ℂ (hODE s hs) (hODE s hs))).congr_deriv ?_
      change (inner ℂ (ψ s) (becComplexRHS Nplus ωr ε (Ω s) (ψ s)) +
          inner ℂ (becComplexRHS Nplus ωr ε (Ω s) (ψ s)) (ψ s)).re = 0
      have hconj : (inner ℂ (becComplexRHS Nplus ωr ε (Ω s) (ψ s)) (ψ s)).re =
          (inner ℂ (ψ s) (becComplexRHS Nplus ωr ε (Ω s) (ψ s))).re := by
        rw [← inner_conj_symm (𝕜 := ℂ) (becComplexRHS Nplus ωr ε (Ω s) (ψ s)) (ψ s)]
        exact Complex.conj_re _
      rw [Complex.add_re, hconj, re_inner_becComplexRHS_self, add_zero]
    have hdiff_on : DifferentiableOn ℝ (fun r ↦ ‖ψ r‖ ^ 2) (Set.Icc t₀ t₁) :=
      fun s hs ↦ (hderiv_sq s hs).differentiableAt.differentiableWithinAt
    have hfderiv_zero : ∀ s ∈ Set.Icc t₀ t₁,
        fderivWithin ℝ (fun r ↦ ‖ψ r‖ ^ 2) (Set.Icc t₀ t₁) s = 0 := fun s hs ↦ by
      rw [(hderiv_sq s hs).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Icc htlt s hs)]
      ext; simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <|
      (convex_Icc t₀ t₁).is_const_of_fderivWithin_eq_zero hdiff_on hfderiv_zero
        ht (Set.left_mem_Icc.mpr ht₀₁)

/-- The stationary BEC rest state $[1, 0, \dots, 0]^T \in \mathbb{C}^{N^+ + 1}$ with unit
population in $C_0$ and zero population in all higher diffraction levels. -/
def becRestState (Nplus : ℕ) : EuclideanSpace ℂ (Fin (Nplus + 1)) := EuclideanSpace.single 0 1
theorem becRestState_def (Nplus : ℕ) : becRestState Nplus = EuclideanSpace.single 0 1 := rfl
theorem becRestState_apply (Nplus : ℕ) (k : Fin (Nplus + 1)) :
    becRestState Nplus k = if k = 0 then 1 else 0 := by simp [becRestState_def, PiLp.single_apply]
@[simp, grind =]
theorem becRestState_apply_zero (Nplus : ℕ) : becRestState Nplus 0 = 1 := by
  simp [becRestState_apply]
theorem becRestState_apply_of_ne {Nplus : ℕ} {k : Fin (Nplus + 1)} (hk : k ≠ 0) :
    becRestState Nplus k = 0 := by simp [becRestState_apply, hk]
@[simp]
theorem norm_becRestState (Nplus : ℕ) : ‖becRestState Nplus‖ = 1 := by simp [becRestState_def]

/-! ### 4. Realification, the sign discrepancy, and conjugation invariance -/

/-- The standard $2 \times 2$ skew-symmetric real matrix
$J = \begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}$ appearing in Equation (5)
(`\eqref{eq:BEC_ensemble_Real}`). -/
def symplecticJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r s ↦ if r = 0 ∧ s = 1 then -1 else if r = 1 ∧ s = 0 then 1 else 0
theorem symplecticJ_def :
    symplecticJ =
      Matrix.of fun r s ↦ if r = 0 ∧ s = 1 then -1 else if r = 1 ∧ s = 0 then 1 else 0 := rfl
theorem symplecticJ_apply (r s : Fin 2) :
    symplecticJ r s = if r = 0 ∧ s = 1 then -1 else if r = 1 ∧ s = 0 then 1 else 0 := rfl
@[simp, grind =] theorem symplecticJ_zero_zero : symplecticJ 0 0 = 0 := by simp [symplecticJ_apply]
@[simp, grind =] theorem symplecticJ_zero_one : symplecticJ 0 1 = -1 := by simp [symplecticJ_apply]
@[simp, grind =] theorem symplecticJ_one_zero : symplecticJ 1 0 = 1 := by simp [symplecticJ_apply]
@[simp, grind =] theorem symplecticJ_one_one : symplecticJ 1 1 = 0 := by simp [symplecticJ_apply]

/-- `symplecticJ` is skew-symmetric: $J^T = -J$. -/
theorem transpose_symplecticJ : symplecticJᵀ = -symplecticJ := by
  ext r s; fin_cases r <;> fin_cases s <;> simp

/-- `symplecticJ` squares to $-I_2$: $J^2 = -1$. -/
theorem symplecticJ_mul_symplecticJ : symplecticJ * symplecticJ = -1 := by
  ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Interleaved $\mathbb{R}$-linear isometric equivalence from $\mathbb{C}^{N^+ + 1}$ onto
$\mathbb{R}^{(N^+ + 1) \times 2}$ sending $\psi$ to $(k, 0) \mapsto \mathrm{Re}(\psi_k)$ and
$(k, 1) \mapsto \mathrm{Im}(\psi_k)$. -/
def realifyState (Nplus : ℕ) :
    EuclideanSpace ℂ (Fin (Nplus + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2) where
  toFun ψ := WithLp.toLp 2 (fun p ↦ if p.2 = 0 then (ψ p.1).re else (ψ p.1).im)
  invFun x := WithLp.toLp 2 (fun k ↦ ⟨x (k, 0), x (k, 1)⟩)
  map_add' ψ φ := by ext ⟨k, r⟩; fin_cases r <;> simp
  map_smul' c ψ := by ext ⟨k, r⟩; fin_cases r <;> simp
  left_inv ψ := by ext k; exact Complex.eta (ψ k)
  right_inv x := by ext ⟨k, r⟩; fin_cases r <;> simp
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2
        (fun p : Fin (Nplus + 1) × Fin 2 ↦ if p.2 = 0 then (ψ p.1).re else (ψ p.1).im)‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
@[simp, grind =]
theorem realifyState_apply_zero (Nplus : ℕ) (ψ : EuclideanSpace ℂ (Fin (Nplus + 1)))
    (k : Fin (Nplus + 1)) : realifyState Nplus ψ (k, 0) = (ψ k).re := rfl
@[simp, grind =]
theorem realifyState_apply_one (Nplus : ℕ) (ψ : EuclideanSpace ℂ (Fin (Nplus + 1)))
    (k : Fin (Nplus + 1)) : realifyState Nplus ψ (k, 1) = (ψ k).im := rfl
@[simp, grind =]
theorem realifyState_symm_apply (Nplus : ℕ) (x : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2))
    (k : Fin (Nplus + 1)) :
    (realifyState Nplus).symm x k = (x (k, 0) : ℂ) + (x (k, 1) : ℂ) * Complex.I := by
  have heq : (realifyState Nplus).symm x =
      WithLp.toLp 2 (fun j ↦ (x (j, 0) : ℂ) + (x (j, 1) : ℂ) * Complex.I) := by
    apply (realifyState Nplus).injective
    rw [LinearIsometryEquiv.apply_symm_apply]; ext ⟨j, r⟩; fin_cases r <;> simp
  exact congr_arg (fun v ↦ v k) heq

/-- `realifyState Nplus` preserves the Euclidean `L²` norm. -/
theorem norm_realifyState (Nplus : ℕ) (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    ‖realifyState Nplus ψ‖ = ‖ψ‖ := (realifyState Nplus).norm_map ψ

/-- Realification of the rest state `becRestState Nplus` equals the unit vector
`EuclideanSpace.single (0, 0) 1`. -/
theorem realifyState_becRestState (Nplus : ℕ) :
    realifyState Nplus (becRestState Nplus) = EuclideanSpace.single (0, 0) 1 := by
  ext ⟨k, r⟩; fin_cases r
  · by_cases hk : k = 0
    · subst hk; simp
    · simp [becRestState_apply_of_ne hk, hk]
  · by_cases hk : k = 0
    · subst hk; simp
    · simp [becRestState_apply_of_ne hk]

/-- Row-major bijection $(k, r) \mapsto 2k + r$ between `Fin (Nplus + 1) × Fin 2` and
`Fin (2 * (Nplus + 1))`. -/
def realStateIndexEquiv (Nplus : ℕ) :
    Fin (Nplus + 1) × Fin 2 ≃ Fin (2 * (Nplus + 1)) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun idx := (⟨idx.1 / 2, by omega⟩, ⟨idx.1 % 2, by omega⟩)
  left_inv := fun ⟨k, r⟩ ↦ by ext <;> simp <;> omega
  right_inv idx := by ext; simp; omega

/-- Isometric flattening from $\mathbb{R}^{(N^+ + 1) \times 2}$ onto $\mathbb{R}^{2(N^+ + 1)}$
realizing the flat vector ordering $[C_{0,\mathrm{Re}}, C_{0,\mathrm{Im}}, \dots,
C^+_{2 N^+,\mathrm{Re}}, C^+_{2 N^+,\mathrm{Im}}]$ via index $2k + r$. -/
def flattenRealState (Nplus : ℕ) :
    EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * (Nplus + 1))) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (realStateIndexEquiv Nplus)
theorem flattenRealState_def (Nplus : ℕ) :
    flattenRealState Nplus =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (realStateIndexEquiv Nplus) := rfl
@[simp]
theorem flattenRealState_apply_even (Nplus : ℕ) (x : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2))
    (k : Fin (Nplus + 1)) : flattenRealState Nplus x ⟨2 * k.1, by omega⟩ = x (k, 0) := by
  change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (realStateIndexEquiv Nplus)) x
    (realStateIndexEquiv Nplus (k, 0)) = x (k, 0); simp
@[simp]
theorem flattenRealState_apply_odd (Nplus : ℕ) (x : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2))
    (k : Fin (Nplus + 1)) : flattenRealState Nplus x ⟨2 * k.1 + 1, by omega⟩ = x (k, 1) := by
  change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (realStateIndexEquiv Nplus)) x
    (realStateIndexEquiv Nplus (k, 1)) = x (k, 1); simp

/-- `flattenRealState Nplus` preserves the Euclidean `L²` norm. -/
theorem norm_flattenRealState (Nplus : ℕ) (x : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) :
    ‖flattenRealState Nplus x‖ = ‖x‖ := (flattenRealState Nplus).norm_map x

/-- Coordinatewise complex conjugation $\psi \mapsto \bar{\psi}$ on
`EuclideanSpace ℂ (Fin (Nplus + 1))`. -/
def conjComplexState (Nplus : ℕ) (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    EuclideanSpace ℂ (Fin (Nplus + 1)) :=
  WithLp.toLp 2 (fun k ↦ starRingEnd ℂ (ψ k))
theorem conjComplexState_def (Nplus : ℕ) (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    conjComplexState Nplus ψ = WithLp.toLp 2 (fun k ↦ starRingEnd ℂ (ψ k)) := rfl
@[simp, grind =]
theorem conjComplexState_apply (Nplus : ℕ) (ψ : EuclideanSpace ℂ (Fin (Nplus + 1)))
    (k : Fin (Nplus + 1)) : conjComplexState Nplus ψ k = starRingEnd ℂ (ψ k) := rfl
@[simp]
theorem conjComplexState_conjComplexState (Nplus : ℕ) (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    conjComplexState Nplus (conjComplexState Nplus ψ) = ψ := by ext k; simp
@[simp]
theorem norm_conjComplexState (Nplus : ℕ) (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    ‖conjComplexState Nplus ψ‖ = ‖ψ‖ := by
  have hsq : ‖conjComplexState Nplus ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by simp [PiLp.norm_sq_eq_of_L2]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
@[simp]
theorem conjComplexState_becRestState (Nplus : ℕ) :
    conjComplexState Nplus (becRestState Nplus) = becRestState Nplus := by
  ext k; by_cases hk : k = 0
  · subst hk; simp
  · simp [becRestState_apply_of_ne hk]

/-- The realified generator matrix $\omega_r (A(\varepsilon, \Omega) \otimes J)$ written in
Equation (5) (`\eqref{eq:BEC_ensemble_Real}`). -/
def paperRealMatrix (Nplus : ℕ) (ωr ε Ω : ℝ) :
    Matrix (Fin (Nplus + 1) × Fin 2) (Fin (Nplus + 1) × Fin 2) ℝ :=
  ωr • (becMatrix Nplus ωr ε Ω ⊗ₖ symplecticJ)
theorem paperRealMatrix_def (Nplus : ℕ) (ωr ε Ω : ℝ) :
    paperRealMatrix Nplus ωr ε Ω = ωr • (becMatrix Nplus ωr ε Ω ⊗ₖ symplecticJ) := rfl
theorem paperRealMatrix_apply (Nplus : ℕ) (ωr ε Ω : ℝ) (p q : Fin (Nplus + 1) × Fin 2) :
    paperRealMatrix Nplus ωr ε Ω p q =
      ωr * (becMatrix Nplus ωr ε Ω p.1 q.1 * symplecticJ p.2 q.2) := rfl

/-- Vector field on `EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)` defined by `paperRealMatrix`. -/
def paperRealRHS (Nplus : ℕ) (ωr ε Ω : ℝ) (x : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) :
    EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2) :=
  WithLp.toLp 2 (paperRealMatrix Nplus ωr ε Ω *ᵥ x.ofLp)
theorem paperRealRHS_def (Nplus : ℕ) (ωr ε Ω : ℝ)
    (x : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) :
    paperRealRHS Nplus ωr ε Ω x = WithLp.toLp 2 (paperRealMatrix Nplus ωr ε Ω *ᵥ x.ofLp) := rfl
theorem paperRealRHS_apply (Nplus : ℕ) (ωr ε Ω : ℝ)
    (x : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) (p : Fin (Nplus + 1) × Fin 2) :
    paperRealRHS Nplus ωr ε Ω x p =
      ∑ q : Fin (Nplus + 1) × Fin 2, paperRealMatrix Nplus ωr ε Ω p q * x q := rfl

/-- The exact repaired realified generator matrix $\omega_r (A(\varepsilon, \Omega) \otimes (-J))$
corresponding to direct interleaved realification of Equation (3) (`\eqref{eq:BEC_ensemble}`). -/
def trueRealMatrix (Nplus : ℕ) (ωr ε Ω : ℝ) :
    Matrix (Fin (Nplus + 1) × Fin 2) (Fin (Nplus + 1) × Fin 2) ℝ :=
  ωr • (becMatrix Nplus ωr ε Ω ⊗ₖ (-symplecticJ))
theorem trueRealMatrix_def (Nplus : ℕ) (ωr ε Ω : ℝ) :
    trueRealMatrix Nplus ωr ε Ω = ωr • (becMatrix Nplus ωr ε Ω ⊗ₖ (-symplecticJ)) := rfl
theorem trueRealMatrix_apply (Nplus : ℕ) (ωr ε Ω : ℝ) (p q : Fin (Nplus + 1) × Fin 2) :
    trueRealMatrix Nplus ωr ε Ω p q =
      ωr * (becMatrix Nplus ωr ε Ω p.1 q.1 * (-symplecticJ p.2 q.2)) := rfl

/-- Vector field on `EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)` defined by `trueRealMatrix`. -/
def trueRealRHS (Nplus : ℕ) (ωr ε Ω : ℝ) (x : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) :
    EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2) :=
  WithLp.toLp 2 (trueRealMatrix Nplus ωr ε Ω *ᵥ x.ofLp)
theorem trueRealRHS_def (Nplus : ℕ) (ωr ε Ω : ℝ) (x : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) :
    trueRealRHS Nplus ωr ε Ω x = WithLp.toLp 2 (trueRealMatrix Nplus ωr ε Ω *ᵥ x.ofLp) := rfl
theorem trueRealRHS_apply (Nplus : ℕ) (ωr ε Ω : ℝ)
    (x : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) (p : Fin (Nplus + 1) × Fin 2) :
    trueRealRHS Nplus ωr ε Ω x p =
      ∑ q : Fin (Nplus + 1) × Fin 2, trueRealMatrix Nplus ωr ε Ω p q * x q := rfl

/-- `trueRealMatrix` and `paperRealMatrix` differ by an overall minus sign. -/
theorem trueRealMatrix_eq_neg_paperRealMatrix (Nplus : ℕ) (ωr ε Ω : ℝ) :
    trueRealMatrix Nplus ωr ε Ω = -paperRealMatrix Nplus ωr ε Ω := by
  ext p q; simp [trueRealMatrix_apply, paperRealMatrix_apply]

/-- `trueRealRHS` and `paperRealRHS` differ by an overall minus sign. -/
theorem trueRealRHS_eq_neg_paperRealRHS (Nplus : ℕ) (ωr ε Ω : ℝ)
    (x : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)) :
    trueRealRHS Nplus ωr ε Ω x = -paperRealRHS Nplus ωr ε Ω x := by
  ext p
  simp [trueRealRHS_apply, paperRealRHS_apply, trueRealMatrix_eq_neg_paperRealMatrix,
    Finset.sum_neg_distrib]

/-- `paperRealMatrix` is skew-symmetric: $(A \otimes J)^T = A^T \otimes J^T = -(A \otimes J)$. -/
theorem transpose_paperRealMatrix (Nplus : ℕ) (ωr ε Ω : ℝ) :
    (paperRealMatrix Nplus ωr ε Ω)ᵀ = -paperRealMatrix Nplus ωr ε Ω := by
  rw [paperRealMatrix_def, Matrix.transpose_smul, ← Matrix.kroneckerMap_transpose]
  change ωr • (becMatrix Nplus ωr ε Ω)ᵀ ⊗ₖ symplecticJᵀ = _
  rw [(isSymm_becMatrix Nplus ωr ε Ω).eq, transpose_symplecticJ]
  ext p q; simp [Matrix.kroneckerMap_apply]

/-- `trueRealMatrix` is skew-symmetric. -/
theorem transpose_trueRealMatrix (Nplus : ℕ) (ωr ε Ω : ℝ) :
    (trueRealMatrix Nplus ωr ε Ω)ᵀ = -trueRealMatrix Nplus ωr ε Ω := by
  rw [trueRealMatrix_eq_neg_paperRealMatrix, Matrix.transpose_neg, transpose_paperRealMatrix,
    neg_neg]

/-- Algebraic intertwining of `becComplexRHS` with `trueRealRHS` under `realifyState`. -/
theorem realifyState_becComplexRHS (Nplus : ℕ) (ωr ε Ω : ℝ)
    (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    realifyState Nplus (becComplexRHS Nplus ωr ε Ω ψ) =
      trueRealRHS Nplus ωr ε Ω (realifyState Nplus ψ) := by
  ext ⟨k, r⟩; rw [trueRealRHS_apply, Fintype.sum_prod_type]; fin_cases r
  · simp only [Fin.zero_eta, realifyState_apply_zero, becComplexRHS_apply]
    have hre : ((-Complex.I * (ωr : ℂ)) *
        ∑ j : Fin (Nplus + 1), ((becMatrix Nplus ωr ε Ω k j : ℝ) : ℂ) * ψ j).re =
        ωr * ∑ j : Fin (Nplus + 1), becMatrix Nplus ωr ε Ω k j * (ψ j).im := by
      simp [Complex.mul_re, Finset.mul_sum]
    rw [hre, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]; simp [trueRealMatrix_apply]; ring
  · simp only [Fin.mk_one, realifyState_apply_one, becComplexRHS_apply]
    have him : ((-Complex.I * (ωr : ℂ)) *
        ∑ j : Fin (Nplus + 1), ((becMatrix Nplus ωr ε Ω k j : ℝ) : ℂ) * ψ j).im =
        -(ωr * ∑ j : Fin (Nplus + 1), becMatrix Nplus ωr ε Ω k j * (ψ j).re) := by
      simp [Complex.mul_im, Finset.mul_sum]
    rw [him, Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]; simp [trueRealMatrix_apply]; ring

/-- Algebraic intertwining of `becComplexRHS` with `paperRealRHS` under coordinatewise complex
conjugation followed by `realifyState`. -/
theorem realifyState_conjComplexState_becComplexRHS (Nplus : ℕ) (ωr ε Ω : ℝ)
    (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    realifyState Nplus (conjComplexState Nplus (becComplexRHS Nplus ωr ε Ω ψ)) =
      paperRealRHS Nplus ωr ε Ω (realifyState Nplus (conjComplexState Nplus ψ)) := by
  ext ⟨k, r⟩
  have htrue := congr_arg (fun v ↦ v (k, r)) (realifyState_becComplexRHS Nplus ωr ε Ω ψ)
  rw [paperRealRHS_apply, Fintype.sum_prod_type]; fin_cases r
  · simp only [Fin.zero_eta, realifyState_apply_zero, conjComplexState_apply, Complex.conj_re]
    rw [Fin.zero_eta, realifyState_apply_zero] at htrue
    rw [htrue, trueRealRHS_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [trueRealMatrix_apply, paperRealMatrix_apply]
  · simp only [Fin.mk_one, realifyState_apply_one, conjComplexState_apply, Complex.conj_im]
    rw [Fin.mk_one, realifyState_apply_one] at htrue
    rw [htrue, trueRealRHS_apply, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [trueRealMatrix_apply, paperRealMatrix_apply]

/-- Repaired realification theorem: a trajectory $\psi : \mathbb{R} \to \mathbb{C}^{N^+ + 1}$
satisfies Equation (3) (`\eqref{eq:BEC_ensemble}`) at time $t$ if and only if its realification
`realifyState Nplus (ψ ·)` satisfies the repaired realified ODE governed by `trueRealRHS`
($\omega_r (A(\varepsilon, \Omega) \otimes (-J))$). -/
theorem hasDerivAt_realifyState_iff_trueRealRHS (Nplus : ℕ) (ωr ε Ω : ℝ)
    (ψ : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))) (t : ℝ) :
    HasDerivAt ψ (becComplexRHS Nplus ωr ε Ω (ψ t)) t ↔
      HasDerivAt (fun s ↦ realifyState Nplus (ψ s))
        (trueRealRHS Nplus ωr ε Ω (realifyState Nplus (ψ t))) t := by
  rw [← realifyState_becComplexRHS]
  let L := (realifyState Nplus).toContinuousLinearEquiv
  refine ⟨fun h ↦ L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h, fun h ↦ ?_⟩
  have hb := (L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h).congr_deriv
    (L.symm_apply_apply _)
  have hf : (L.symm.toContinuousLinearMap ∘ fun s ↦ realifyState Nplus (ψ s)) = ψ :=
    funext fun s ↦ L.symm_apply_apply _
  rwa [hf] at hb

private def conjComplexLinearIsometryEquiv (Nplus : ℕ) :
    EuclideanSpace ℂ (Fin (Nplus + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (Nplus + 1)) where
  toFun := conjComplexState Nplus
  invFun := conjComplexState Nplus
  map_add' ψ φ := by ext k; simp
  map_smul' c ψ := by ext k; simp
  left_inv := conjComplexState_conjComplexState Nplus
  right_inv := conjComplexState_conjComplexState Nplus
  norm_map' := norm_conjComplexState Nplus

/-- Conjugation bridge between Equation (3) and Equation (5): $\psi$ satisfies Equation (3)
(`becComplexRHS`) at time $t$ if and only if the realified complex conjugate
`realifyState Nplus (conjComplexState Nplus (ψ ·))` satisfies Equation (5) (`paperRealRHS`,
governed by $\omega_r (A(\varepsilon, \Omega) \otimes J)$). -/
theorem hasDerivAt_realifyState_conj_iff_paperRealRHS (Nplus : ℕ) (ωr ε Ω : ℝ)
    (ψ : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))) (t : ℝ) :
    HasDerivAt ψ (becComplexRHS Nplus ωr ε Ω (ψ t)) t ↔
      HasDerivAt (fun s ↦ realifyState Nplus (conjComplexState Nplus (ψ s)))
        (paperRealRHS Nplus ωr ε Ω
          (realifyState Nplus (conjComplexState Nplus (ψ t)))) t := by
  rw [← realifyState_conjComplexState_becComplexRHS]
  let E := ((conjComplexLinearIsometryEquiv Nplus).trans
    (realifyState Nplus)).toContinuousLinearEquiv
  refine ⟨fun h ↦ E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h, fun h ↦ ?_⟩
  have hb := (E.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h).congr_deriv
    (E.symm_apply_apply (becComplexRHS Nplus ωr ε Ω (ψ t)))
  have hf : (E.symm.toContinuousLinearMap ∘
      fun s ↦ realifyState Nplus (conjComplexState Nplus (ψ s))) = ψ :=
    funext fun s ↦ E.symm_apply_apply (ψ s)
  rwa [hf] at hb

/-- Coordinatewise modulus invariance under `conjComplexState` and `realifyState`: for
$x = \mathrm{realifyState}(\bar{\psi})$ and every diffraction level $k$, both the reconstructed
complex coordinate and $\sqrt{x_{(k,0)}^2 + x_{(k,1)}^2}$ equal $\lVert \psi_k \rVert$. -/
theorem norm_coord_eq_of_conjComplexState (Nplus : ℕ)
    (ψ : EuclideanSpace ℂ (Fin (Nplus + 1)))
    {x : EuclideanSpace ℝ (Fin (Nplus + 1) × Fin 2)}
    (hx : x = realifyState Nplus (conjComplexState Nplus ψ)) (k : Fin (Nplus + 1)) :
    ‖(realifyState Nplus).symm x k‖ = ‖ψ k‖ ∧
      Real.sqrt (x (k, 0) ^ 2 + x (k, 1) ^ 2) = ‖ψ k‖ := by
  subst hx
  rw [LinearIsometryEquiv.symm_apply_apply]
  refine ⟨by simp, ?_⟩
  simp only [realifyState_apply_zero, realifyState_apply_one, conjComplexState_apply,
    Complex.conj_re, Complex.conj_im, even_two.neg_pow]
  rw [sq, sq, ← Complex.normSq_apply (ψ k), Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg (ψ k))]

/-- Pointwise disagreement at the stationary rest state: for every $N^+ \ge 1$, $\omega_r \ne 0$,
$\varepsilon \ne 0$, and $\Omega_0 \ne 0$, the written generator `paperRealRHS` and the repaired
generator `trueRealRHS` take nonzero opposite values on the realified rest state. -/
theorem paperRealRHS_disagrees_at_restState {Nplus : ℕ} (hN : 1 ≤ Nplus)
    {ωr ε Ω₀ : ℝ} (hωr : ωr ≠ 0) (hε : ε ≠ 0) (hΩ₀ : Ω₀ ≠ 0) :
    paperRealRHS Nplus ωr ε Ω₀ (realifyState Nplus (becRestState Nplus)) ≠
      trueRealRHS Nplus ωr ε Ω₀ (realifyState Nplus (becRestState Nplus)) := by
  intro hEq
  let j₁ : Fin (Nplus + 1) := ⟨1, by omega⟩
  let p₁ : Fin (Nplus + 1) × Fin 2 := (j₁, 1)
  have hj₁_ne : j₁ ≠ 0 := Fin.ne_of_val_ne (by dsimp [j₁]; omega)
  have hp := congr_arg (fun v ↦ v p₁) hEq
  have hval : paperRealRHS Nplus ωr ε Ω₀ (realifyState Nplus (becRestState Nplus)) p₁ =
      ε * Ω₀ * Real.sqrt 2 / 2 := by
    rw [realifyState_becRestState, paperRealRHS_apply,
      Finset.sum_eq_single ((0 : Fin (Nplus + 1)), (0 : Fin 2))]
    · have hmat : paperRealMatrix Nplus ωr ε Ω₀ p₁ (0, 0) = ε * Ω₀ * Real.sqrt 2 / 2 := by
        rw [paperRealMatrix_apply]
        have hc : becCouplingMatrix Nplus j₁ 0 = Real.sqrt 2 := becCouplingMatrix_one_zero hN
        rw [show p₁.2 = 1 from rfl, symplecticJ_one_zero, mul_one,
          show p₁.1 = j₁ from rfl, becMatrix_apply,
          becDriftMatrix_apply_of_ne hj₁_ne, hc, zero_add]
        field_simp [hωr]
      rw [hmat]; simp
    · intro q _ hq; simp [hq]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [trueRealRHS_eq_neg_paperRealRHS, PiLp.neg_apply, hval] at hp
  set v : ℝ := ε * Ω₀ * Real.sqrt 2 / 2
  have hv_zero : v = 0 := by linarith
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hε hΩ₀) hsqrt_ne) two_ne_zero hv_zero

/-- Global smooth trajectory $\psi(t) = \exp(t \, L(\omega_r, \varepsilon, \Omega_0)) \psi_0$
solving the $(N^+ + 1)$-level BEC ensemble ODE under constant control $\Omega_0$. -/
def becConstControlTrajectory (Nplus : ℕ) (ωr ε Ω₀ : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) (t : ℝ) :
    EuclideanSpace ℂ (Fin (Nplus + 1)) :=
  NormedSpace.exp (t • becComplexCLM Nplus ωr ε Ω₀) ψ₀
theorem becConstControlTrajectory_def (Nplus : ℕ) (ωr ε Ω₀ : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) (t : ℝ) :
    becConstControlTrajectory Nplus ωr ε Ω₀ ψ₀ t =
      NormedSpace.exp (t • becComplexCLM Nplus ωr ε Ω₀) ψ₀ := rfl
@[simp, grind =]
theorem becConstControlTrajectory_zero (Nplus : ℕ) (ωr ε Ω₀ : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    becConstControlTrajectory Nplus ωr ε Ω₀ ψ₀ 0 = ψ₀ := by simp [becConstControlTrajectory_def]

/-- `becConstControlTrajectory` is $C^\infty$-smooth on all of $\mathbb{R}$. -/
theorem contDiff_becConstControlTrajectory (Nplus : ℕ) (ωr ε Ω₀ : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    ContDiff ℝ ⊤ (becConstControlTrajectory Nplus ωr ε Ω₀ ψ₀) := by
  let E := EuclideanSpace ℂ (Fin (Nplus + 1))
  let L : E →L[ℝ] E := becComplexCLM Nplus ωr ε Ω₀
  have hexp : AnalyticOnNhd ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) Set.univ :=
    fun A _ ↦ NormedSpace.analyticAt_exp_of_mem_ball A
      ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
  exact (ContinuousLinearMap.apply ℝ E ψ₀).contDiff.comp
    (hexp.contDiff.comp (contDiff_id.smul contDiff_const))

/-- `becConstControlTrajectory` solves the $(N^+ + 1)$-level BEC ensemble ODE (`becComplexRHS`) at
every time $t \in \mathbb{R}$. -/
theorem hasDerivAt_becConstControlTrajectory (Nplus : ℕ) (ωr ε Ω₀ : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) (t : ℝ) :
    HasDerivAt (becConstControlTrajectory Nplus ωr ε Ω₀ ψ₀)
      (becComplexRHS Nplus ωr ε Ω₀ (becConstControlTrajectory Nplus ωr ε Ω₀ ψ₀ t)) t := by
  let L := becComplexCLM Nplus ωr ε Ω₀
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L)) (L * NormedSpace.exp (t • L)) t :=
    hasDerivAt_exp_smul_const' L t
  unfold becConstControlTrajectory
  exact (hexp.clm_apply (hasDerivAt_const t ψ₀)).congr_deriv (by simp [L])

/-- `becConstControlTrajectory` preserves the Euclidean $L^2$ norm for all $t \in \mathbb{R}$. -/
@[simp]
theorem norm_becConstControlTrajectory (Nplus : ℕ) (ωr ε Ω₀ : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) (t : ℝ) :
    ‖becConstControlTrajectory Nplus ωr ε Ω₀ ψ₀ t‖ = ‖ψ₀‖ := by
  rcases le_total 0 t with ht | ht
  · simpa using norm_eq_of_becComplexODE (Ω := fun _ ↦ Ω₀) ht
      (fun s _ ↦ hasDerivAt_becConstControlTrajectory Nplus ωr ε Ω₀ ψ₀ s)
      t (Set.right_mem_Icc.mpr ht)
  · simpa using (norm_eq_of_becComplexODE (Ω := fun _ ↦ Ω₀) ht
      (fun s _ ↦ hasDerivAt_becConstControlTrajectory Nplus ωr ε Ω₀ ψ₀ s)
      0 (Set.right_mem_Icc.mpr ht)).symm

/-- Global smooth-trajectory counterexample to direct realification in Equation (5)
(`\eqref{eq:BEC_ensemble_Real}`): for every $N^+ \ge 1$, $\omega_r > 0$, $\varepsilon \ne 0$, and
$\Omega_0 \ne 0$, there exists a global $C^\infty$ unit-norm trajectory $\psi$ starting at
`becRestState Nplus` that solves Equation (3) (`\eqref{eq:BEC_ensemble}`) for all $t \in
\mathbb{R}$, yet whose interleaved realification fails to satisfy Equation (5) (`paperRealRHS`) at
$t = 0$. -/
theorem exists_becEnsemble_realification_counterexample {Nplus : ℕ} (hN : 1 ≤ Nplus)
    {ωr ε Ω₀ : ℝ} (hωr : 0 < ωr) (hε : ε ≠ 0) (hΩ₀ : Ω₀ ≠ 0) :
    ∃ ψ : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1)),
      ContDiff ℝ ⊤ ψ ∧ ψ 0 = becRestState Nplus ∧ (∀ t : ℝ, ‖ψ t‖ = 1) ∧
      (∀ t : ℝ, HasDerivAt ψ (becComplexRHS Nplus ωr ε Ω₀ (ψ t)) t) ∧
      ¬ HasDerivAt (fun s ↦ realifyState Nplus (ψ s))
          (paperRealRHS Nplus ωr ε Ω₀ (realifyState Nplus (ψ 0))) 0 := by
  refine ⟨becConstControlTrajectory Nplus ωr ε Ω₀ (becRestState Nplus),
    contDiff_becConstControlTrajectory Nplus ωr ε Ω₀ (becRestState Nplus),
    becConstControlTrajectory_zero Nplus ωr ε Ω₀ (becRestState Nplus), fun t ↦ by simp,
    hasDerivAt_becConstControlTrajectory Nplus ωr ε Ω₀ (becRestState Nplus), fun hPaper ↦ ?_⟩
  have hTrue := (hasDerivAt_realifyState_iff_trueRealRHS Nplus ωr ε Ω₀ _ 0).mp
    (hasDerivAt_becConstControlTrajectory Nplus ωr ε Ω₀ (becRestState Nplus) 0)
  have hEq := hPaper.unique hTrue
  rw [becConstControlTrajectory_zero] at hEq
  exact paperRealRHS_disagrees_at_restState hN hωr.ne' hε hΩ₀ hEq

/-- Specialization of `exists_becEnsemble_realification_counterexample` to the benchmark synthesis
parameters $N^+ = 9$, $\delta = 1 / 10$, and nominal inhomogeneity $\varepsilon = 1 \in
[1 - \delta, 1 + \delta]$ of Section V of `arXiv:2309.08807v1`. -/
theorem exists_becEnsemble_realification_counterexample_nine {ωr Ω₀ : ℝ}
    (hωr : 0 < ωr) (hΩ₀ : Ω₀ ≠ 0) :
    (1 : ℝ) ∈ ensembleInterval (1 / 10) ∧
    ∃ ψ : ℝ → EuclideanSpace ℂ (Fin (9 + 1)),
      ContDiff ℝ ⊤ ψ ∧ ψ 0 = becRestState 9 ∧ (∀ t : ℝ, ‖ψ t‖ = 1) ∧
      (∀ t : ℝ, HasDerivAt ψ (becComplexRHS 9 ωr 1 Ω₀ (ψ t)) t) ∧
      ¬ HasDerivAt (fun s ↦ realifyState 9 (ψ s))
          (paperRealRHS 9 ωr 1 Ω₀ (realifyState 9 (ψ 0))) 0 :=
  ⟨one_mem_ensembleInterval (by norm_num),
    exists_becEnsemble_realification_counterexample (by decide) hωr one_ne_zero hΩ₀⟩

end

end Papers.arxiv_2309_08807

end
