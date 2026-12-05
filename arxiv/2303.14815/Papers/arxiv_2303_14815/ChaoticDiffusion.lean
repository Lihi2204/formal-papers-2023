module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Henrik Nevermann, Claudius Gros,
   "Mapping dynamical systems with distributed time delays to sets of ordinary differential
   equations", arXiv:2303.14815 (v2), https://arxiv.org/abs/2303.14815, DOI:
   https://doi.org/10.1088/1751-8121/acea06. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DistributedDelay.CharacteristicStability
public import PaperLib.Dynamics.DistributedDelay.ErlangChain
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2303_14815.HopfAsymptotics
public import Papers.arxiv_2303_14815.KernelSeries

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sinusoidal Delay Flow and Chaotic Diffusion (`arXiv:2303.14815v2`)

Formalization of Section 5 of Nevermann and Gros, *Mapping dynamical systems with distributed time
delays to sets of ordinary differential equations* (`paper.tex:1076–1195`, `arXiv:2303.14815v2`):

1. **Sinusoidal DDE (Eq. (24)) and Kernel-Series ODE Mapping**:
   defines `Papers.arxiv_2303_14815.IsSinusoidalDDESolution`,
   `Papers.arxiv_2303_14815.sinusoidalVectorField`, and
   `Papers.arxiv_2303_14815.IsSinusoidalKernelODESolution`, establishes the exact bidirectional
   kernel-series equivalence (`isSinusoidalKernelODESolution_iff_distributedMemory`), quantitative
   $O(1/N)$ residual bound (`norm_sinusoidalRHS_sub_le`), exact $1/N$ residual asymptotic
   (`tendsto_mul_sinusoidalRHS_sub`), parameter elimination by rescaling $x$ and $t$
   (`isSinusoidalDDESolution_rescale`), and exact $2\pi$-shift invariance
   (`isSinusoidalDDESolution_add_two_pi_mul`, `isSinusoidalKernelODESolution_add_two_pi_mul`).
2. **Equilibria $x^* = k \pi$, Parity Linearization, and Even/Odd Stability**:
   classifies constant equilibria `x* = k * π` (`k : ℤ`) for both the single-delay DDE and the
   $(N + 1)$-dimensional ODE (`isSinusoidalDDESolution_const_iff`,
   `sinusoidalVectorField_eq_zero_iff`), computes the exact Fréchet Jacobian at every equilibrium
   (`hasFDerivAt_sinusoidalVectorField_pi_mul`), disproves the universal stability/Hopf claim at
   even equilibria `k = 2m` (`exists_pos_root_sinusoidalEvenEquilibrium_dde`,
   `exists_pos_eigenvalue_sinusoidalEvenEquilibrium_ode`), and proves the sharp Hopf theory at odd
   equilibria (`a = 1, b = c = 0`): critical delay $T_{\mathrm{Hopf}} = \pi / 2$, subcritical
   stability, transversal Hopf crossing, supercritical instability for all $T > \pi / 2$ via
   `Dynamics.hasPosRealRoot_exp_neg_of_pi_div_two_lt`, $N = 1$ ODE stability, finite-$N$ Hopf
   delay ($T_{\mathrm{Hopf}}^{(2)} = 4$), and exact $1/N$ shift $\pi^3 / 16$.
3. **1D Brownian Diffusion and Gaussian Variance-Time Scaling**:
   models 1D Brownian diffusion `brownianDiffusionProcess D W t ω = √(2 * D) * W t ω` via
   `ProbabilityTheory.IsPreBrownianReal` and `ProbabilityTheory.gaussianReal`, proving the Gaussian
   law $\mathcal{N}(0, 2 D t)$, zero mean, linear variance growth $\sigma^2 = 2 D t$, and strict
   monotonicity in the diffusion coefficient $D$.
4. **Joint Non-Vacuity Witness**: `Papers.arxiv_2303_14815.chaoticDiffusion_nonvacuity_witness`.

## Source correspondence

`paper.tex` (`arXiv:2303.14815v2`), Section 5 (lines 1076–1195):
- Eq. (24) and rescaling (lines 1115–1121): `IsSinusoidalDDESolution`,
  `sinusoidalVectorField`, `IsSinusoidalKernelODESolution`,
  `isSinusoidalKernelODESolution_iff_distributedMemory`, `norm_sinusoidalRHS_sub_le`,
  `tendsto_mul_sinusoidalRHS_sub`, `isSinusoidalDDESolution_rescale`.
- Equilibria $x^* = k\pi$, linearization, Hopf threshold, $1/N$ shift (lines 1124–1145):
  `isSinusoidalDDESolution_const_iff`, `sinusoidalVectorField_eq_zero_iff`,
  `hasFDerivAt_sinusoidalVectorField_pi_mul`, parity split below, and
  `tendsto_mul_sinusoidalOddEquilibrium_hopfKernelDelay_sub`.
- Chaotic diffusion, $2\pi$-shifts, 1D Brownian statistics, and Figure 7 (lines 1079–1107,
  1147–1195): `isSinusoidalDDESolution_add_two_pi_mul`,
  `isSinusoidalKernelODESolution_add_two_pi_mul`, `brownianDiffusionProcess`,
  `hasLaw_brownianDiffusionProcess`, `integral_brownianDiffusionProcess`,
  `variance_brownianDiffusionProcess`, `variance_brownianDiffusionProcess_strictMono_diffusion`.

## Formalization notes

- **Equilibrium parity note (`paper.tex:1124–1137`, `arXiv:2303.14815v2`, Section 5)**: the text
  states that the fixpoints $x^* = k\pi$ ($k \in \mathbb{N}$) lose stability in a Hopf bifurcation
  and linearize Eq. (24) to Eq. (12) with $a = 1$ and $b = c = 0$. In fact,
  $\cos(k\pi) = (-1)^k$, so linearizing around $x^* = k\pi$ gives $a = -(-1)^k$ and $b = c = 0$
  (`hasFDerivAt_sinusoidalVectorField_pi_mul`). For even $k$ (including $k = 0 \in \mathbb{N}$),
  $a = -1$ and both the DDE and the $(N+1)$-ODE system admit a positive real characteristic root
  for every $T > 0$ (`exists_pos_root_sinusoidalEvenEquilibrium_dde`,
  `exists_pos_eigenvalue_sinusoidalEvenEquilibrium_ode`), so even equilibria are unconditionally
  unstable rather than stabilized before a Hopf bifurcation. Restricting to odd $k$ gives $a = 1$,
  $b = c = 0$ (`hasFDerivAt_sinusoidalVectorField_odd_pi_mul`), cleanly recovering the paper's
  Hopf bifurcation and $1/N$ scaling results.
-/

public section

namespace Papers.arxiv_2303_14815

open Dynamics Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

/-! ### 1. Sinusoidal DDE (Eq. (24)) and Kernel-Series ODE Mapping -/

/-- A trajectory $x : \mathbb{R} \to \mathbb{R}$ is a global classical solution of the sinusoidal
single-delay differential equation $\dot{x}(t) = \sin(x(t - T))$. -/
def IsSinusoidalDDESolution (T : ℝ) (x : ℝ → ℝ) : Prop :=
  IsSingleDelayDDESolution (fun _ _ h ↦ Real.sin h) T x

theorem isSinusoidalDDESolution_def (T : ℝ) (x : ℝ → ℝ) :
    IsSinusoidalDDESolution T x =
      IsSingleDelayDDESolution (fun _ _ h ↦ Real.sin h) T x := by
  rfl

@[simp, grind =]
theorem isSinusoidalDDESolution_iff {T : ℝ} {x : ℝ → ℝ} :
    IsSinusoidalDDESolution T x ↔ ∀ t : ℝ, HasDerivAt x (Real.sin (x (t - T))) t := by
  rw [isSinusoidalDDESolution_def, isSingleDelayDDESolution_iff]

/-- Vector field of the $(N + 1)$-dimensional kernel-series ODE approximation to the sinusoidal
delay equation on $\mathbb{R}^{N + 1}$, coupling $\dot{y}_0 = \sin(y_N)$ with auxiliary chain
stages $\dot{y}_{m + 1} = (T / N)^{-1} (y_m - y_{m + 1})$. -/
noncomputable def sinusoidalVectorField (N : ℕ) (T : ℝ) (y : Fin (N + 1) → ℝ) :
    Fin (N + 1) → ℝ :=
  kernelSeriesVectorField N T (fun _ _ h ↦ Real.sin h) 0 y

theorem sinusoidalVectorField_def (N : ℕ) (T : ℝ) (y : Fin (N + 1) → ℝ) :
    sinusoidalVectorField N T y =
      kernelSeriesVectorField N T (fun _ _ h ↦ Real.sin h) 0 y := by
  rfl

@[simp, grind =]
theorem sinusoidalVectorField_zero (N : ℕ) (T : ℝ) (y : Fin (N + 1) → ℝ) :
    sinusoidalVectorField N T y 0 = Real.sin (y (Fin.last N)) := by
  rw [sinusoidalVectorField_def, kernelSeriesVectorField_zero]

@[simp, grind =]
theorem sinusoidalVectorField_succ (N : ℕ) (T : ℝ) (y : Fin (N + 1) → ℝ) (m : Fin N) :
    sinusoidalVectorField N T y m.succ = (T / (N : ℝ))⁻¹ * (y m.castSucc - y m.succ) := by
  rw [sinusoidalVectorField_def, kernelSeriesVectorField_succ, smul_eq_mul]

private lemma kernelSeriesVectorField_sin_eq (N : ℕ) (T t : ℝ) (y : Fin (N + 1) → ℝ) :
    kernelSeriesVectorField N T (fun _ _ h ↦ Real.sin h) t y =
      sinusoidalVectorField N T y := by
  ext j
  refine Fin.cases ?_ (fun m ↦ ?_) j
  · rw [kernelSeriesVectorField_zero, sinusoidalVectorField_zero]
  · rw [kernelSeriesVectorField_succ, sinusoidalVectorField_succ, smul_eq_mul]

/-- A family of trajectories $y : \mathrm{Fin}\,(N + 1) \to \mathbb{R} \to \mathbb{R}$ is a global
classical solution of the $(N + 1)$-dimensional sinusoidal kernel-series ODE system. -/
def IsSinusoidalKernelODESolution (N : ℕ) (T : ℝ) (y : Fin (N + 1) → ℝ → ℝ) : Prop :=
  IsKernelSeriesODESolution N T (fun _ _ h ↦ Real.sin h) y

theorem isSinusoidalKernelODESolution_def (N : ℕ) (T : ℝ) (y : Fin (N + 1) → ℝ → ℝ) :
    IsSinusoidalKernelODESolution N T y =
      IsKernelSeriesODESolution N T (fun _ _ h ↦ Real.sin h) y := by
  rfl

@[simp, grind =]
theorem isSinusoidalKernelODESolution_iff {N : ℕ} {T : ℝ} {y : Fin (N + 1) → ℝ → ℝ} :
    IsSinusoidalKernelODESolution N T y ↔
      ∀ j : Fin (N + 1), ∀ t : ℝ,
        HasDerivAt (y j) (sinusoidalVectorField N T (fun k ↦ y k t) j) t := by
  rw [isSinusoidalKernelODESolution_def, isKernelSeriesODESolution_iff_hasDerivAt]
  simp_rw [kernelSeriesVectorField_sin_eq]

/-- Exact bidirectional equivalence (linear chain trick) between past-bounded solutions of the
$(N + 1)$-dimensional sinusoidal kernel-series ODE system and past-bounded solutions of the
Erlang distributed-delay sinusoidal equation with kernel $K_N^{(N, T)}$. -/
theorem isSinusoidalKernelODESolution_iff_distributedMemory
    {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T) {y : Fin (N + 1) → ℝ → ℝ}
    (hy_bdd : ∀ j : Fin (N + 1), IsBoundedOnPast (y j)) :
    IsSinusoidalKernelODESolution N T y ↔
      IsDistributedDelayDDESolution (fun _ _ h ↦ Real.sin h) (erlangKernel N T N) (y 0) ∧
        y = erlangKernelChain N T (y 0) :=
  isKernelSeriesODESolution_iff hN hT hy_bdd

/-- Quantitative $O(1/N)$ residual bound between the $N$th-order kernel-series feedback
$\sin(x_N(t))$ and the single-delay feedback $\sin(x(t - T))$ for $C^2$ trajectories with second
derivative bounded by $M$ on $(-\infty, t]$. -/
theorem norm_sinusoidalRHS_sub_le {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T)
    {x : ℝ → ℝ} {t M : ℝ} (hx_diff : ContDiff ℝ 2 x) (hx_bdd : ∃ C, ∀ s ≤ t, |x s| ≤ C)
    (hM_nonneg : 0 ≤ M) (hM : ∀ s ≤ t, |deriv (deriv x) s| ≤ M) :
    |Real.sin (erlangKernelChain N T x (Fin.last N) t) - Real.sin (x (t - T))| ≤
      M * T ^ 2 / (2 * (N : ℝ)) := by
  have hbound := norm_kernelSeriesRHS_sub_le (E := ℝ) hN hT (F := fun _ _ h ↦ Real.sin h)
    hx_diff hx_bdd hM_nonneg hM (L := 1) Real.lipschitzWith_sin
  simpa only [Real.norm_eq_abs, NNReal.coe_one, one_mul] using hbound

/-- Exact leading $1/N$ asymptotic of the sinusoidal kernel-series right-hand side residual:
$N (\sin(x_N(t)) - \sin(x(t - T))) \to \cos(x(t - T)) \cdot \frac{T^2}{2} x''(t - T)$ as
$N \to \infty$. -/
theorem tendsto_mul_sinusoidalRHS_sub {T : ℝ} (hT : 0 < T) {x : ℝ → ℝ} {t M : ℝ}
    (hx_diff : ContDiff ℝ 2 x) (hx_bdd : ∃ C, ∀ s ≤ t, |x s| ≤ C)
    (hM_nonneg : 0 ≤ M) (hM : ∀ s ≤ t, |deriv (deriv x) s| ≤ M) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (N : ℝ) * (Real.sin (erlangKernelChain N T x (Fin.last N) t) - Real.sin (x (t - T))))
      Filter.atTop (nhds (Real.cos (x (t - T)) * (T ^ 2 / 2 * deriv (deriv x) (t - T)))) :=
  tendsto_mul_kernelSeriesRHS_sub hT (F := fun _ _ h ↦ Real.sin h) hx_diff hx_bdd hM_nonneg hM
    (Real.hasDerivAt_sin (x (t - T)))

/-- Elimination of overall amplitude and frequency parameters by state-time rescaling: if
$\dot{u}(s) = \alpha \sin(\omega u(s - \tilde{T}))$ for nonzero $\alpha, \omega \in \mathbb{R}$,
then $x(t) = \omega u(t / (\alpha \omega))$ solves $\dot{x}(t) = \sin(x(t - \alpha \omega
\tilde{T}))$. -/
theorem isSinusoidalDDESolution_rescale {α ω Ttilde : ℝ} (hα : α ≠ 0) (hω : ω ≠ 0)
    {u : ℝ → ℝ} (hu : ∀ s : ℝ, HasDerivAt u (α * Real.sin (ω * u (s - Ttilde))) s) :
    IsSinusoidalDDESolution (α * ω * Ttilde) (fun t ↦ ω * u (t / (α * ω))) := by
  rw [isSinusoidalDDESolution_iff]
  intro t
  have hlin : HasDerivAt (fun s : ℝ ↦ s / (α * ω)) (α * ω)⁻¹ t := by
    simpa using (hasDerivAt_id' t).div_const (α * ω)
  have hcomp : HasDerivAt (fun s : ℝ ↦ ω * u (s / (α * ω)))
      (ω * (α * Real.sin (ω * u (t / (α * ω) - Ttilde)) * (α * ω)⁻¹)) t :=
    ((hu (t / (α * ω))).comp t hlin).const_mul ω
  refine hcomp.congr_deriv ?_
  have harg : t / (α * ω) - Ttilde = (t - α * ω * Ttilde) / (α * ω) := by
    field_simp [hα, hω]
  rw [harg]
  field_simp [hα, hω]

/-- Exact $2\pi$-shift invariance of the sinusoidal single-delay equation: translating any global
solution $x$ by $2 \pi k$ ($k \in \mathbb{Z}$) yields another global solution. -/
theorem isSinusoidalDDESolution_add_two_pi_mul {T : ℝ} {x : ℝ → ℝ} (k : ℤ)
    (hx : IsSinusoidalDDESolution T x) :
    IsSinusoidalDDESolution T (fun t ↦ x t + 2 * Real.pi * (k : ℝ)) := by
  rw [isSinusoidalDDESolution_iff] at hx ⊢
  intro t
  have hsin : Real.sin (x (t - T) + 2 * Real.pi * (k : ℝ)) = Real.sin (x (t - T)) := by
    rw [show x (t - T) + 2 * Real.pi * (k : ℝ) = x (t - T) + (k : ℝ) * (2 * Real.pi) by ring]
    exact Real.sin_add_int_mul_two_pi (x (t - T)) k
  rw [hsin]
  exact (hx t).add_const (2 * Real.pi * (k : ℝ))

/-- Exact $2\pi$-shift invariance of the $(N + 1)$-dimensional sinusoidal kernel-series ODE
system: uniformly shifting every component $y_j$ by $2 \pi k$ ($k \in \mathbb{Z}$) preserves
solutions. -/
theorem isSinusoidalKernelODESolution_add_two_pi_mul {N : ℕ} {T : ℝ} {y : Fin (N + 1) → ℝ → ℝ}
    (k : ℤ) (hy : IsSinusoidalKernelODESolution N T y) :
    IsSinusoidalKernelODESolution N T (fun j t ↦ y j t + 2 * Real.pi * (k : ℝ)) := by
  rw [isSinusoidalKernelODESolution_iff] at hy ⊢
  refine fun j t ↦ Fin.cases ?_ (fun m ↦ ?_) j
  · have h0 := hy 0 t
    rw [sinusoidalVectorField_zero] at h0 ⊢
    have hsin :
        Real.sin (y (Fin.last N) t + 2 * Real.pi * (k : ℝ)) = Real.sin (y (Fin.last N) t) := by
      rw [show y (Fin.last N) t + 2 * Real.pi * (k : ℝ) =
        y (Fin.last N) t + (k : ℝ) * (2 * Real.pi) by ring]
      exact Real.sin_add_int_mul_two_pi (y (Fin.last N) t) k
    rw [hsin]
    exact h0.add_const (2 * Real.pi * (k : ℝ))
  · have hm := hy m.succ t
    rw [sinusoidalVectorField_succ] at hm ⊢
    have hsub : (y m.castSucc t + 2 * Real.pi * (k : ℝ)) -
        (y m.succ t + 2 * Real.pi * (k : ℝ)) = y m.castSucc t - y m.succ t := by
      ring
    rw [hsub]
    exact hm.add_const (2 * Real.pi * (k : ℝ))

/-! ### 2. Equilibria $x^* = k \pi$, Parity Linearization, and Even/Odd Stability -/

/-- Constant equilibrium classification for the sinusoidal single-delay DDE: a constant trajectory
$t \mapsto x^*$ is a solution if and only if $x^* = k \pi$ for some $k \in \mathbb{Z}$. -/
theorem isSinusoidalDDESolution_const_iff (T xStar : ℝ) :
    IsSinusoidalDDESolution T (fun _ ↦ xStar) ↔ ∃ k : ℤ, xStar = (k : ℝ) * Real.pi := by
  rw [isSinusoidalDDESolution_iff]
  constructor
  · intro h
    have h0 : 0 = Real.sin xStar := (hasDerivAt_const (0 : ℝ) xStar).unique (h 0)
    simpa only [eq_comm] using Real.sin_eq_zero_iff.mp h0.symm
  · rintro ⟨k, rfl⟩ t
    rw [Real.sin_int_mul_pi]
    exact hasDerivAt_const t ((k : ℝ) * Real.pi)

/-- Constant equilibrium classification for the $(N + 1)$-dimensional sinusoidal kernel-series
vector field ($N \ge 1$, $T \ne 0$): `sinusoidalVectorField N T y = 0` if and only if
$y_j = k \pi$ for all $j$ and some $k \in \mathbb{Z}$. -/
theorem sinusoidalVectorField_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : T ≠ 0)
    (y : Fin (N + 1) → ℝ) :
    sinusoidalVectorField N T y = 0 ↔ ∃ k : ℤ, y = fun _ ↦ (k : ℝ) * Real.pi := by
  have hτ_ne : (T / (N : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (div_ne_zero hT (Nat.cast_pos.mpr hN).ne')
  constructor
  · intro hz
    have hconst : ∀ j : Fin (N + 1), y j = y 0 := fun j ↦ by
      induction j using Fin.induction with
      | zero => rfl
      | succ m ih =>
        have hm := congrFun hz m.succ
        simp only [sinusoidalVectorField_succ, Pi.zero_apply, mul_eq_zero] at hm
        linarith [hm.resolve_left hτ_ne]
    have h0 := congrFun hz 0
    simp only [sinusoidalVectorField_zero, Pi.zero_apply, hconst (Fin.last N)] at h0
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
    exact ⟨k, funext fun j ↦ by rw [hconst j, ← hk]⟩
  · rintro ⟨k, rfl⟩
    ext j
    refine Fin.cases ?_ (fun _ ↦ by simp) j
    simp [Real.sin_int_mul_pi]

/-- Exact Fréchet derivative of `sinusoidalVectorField N T` at any constant equilibrium
$(k \pi, \dots, k \pi) \in \mathbb{R}^{N + 1}$ ($N \ge 1$, $k \in \mathbb{Z}$): its Jacobian is
`linearDelayJacobian N T (-(-1 : ℝ) ^ k) 0`. -/
theorem hasFDerivAt_sinusoidalVectorField_pi_mul {N : ℕ} (hN : 1 ≤ N) (k : ℤ) (T : ℝ) :
    HasFDerivAt (sinusoidalVectorField N T)
      (Matrix.toLin' (linearDelayJacobian N T (-(-1 : ℝ) ^ k) 0)).toContinuousLinearMap
      (fun _ ↦ (k : ℝ) * Real.pi) := by
  let pr : Fin (N + 1) → (Fin (N + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  have h0_ne_last : (0 : Fin (N + 1)) ≠ Fin.last N := ne_of_apply_ne Fin.val (by simp; omega)
  rw [hasFDerivAt_pi']
  refine fun i ↦ Fin.cases ?_ (fun m ↦ ?_) i
  · simp_rw [sinusoidalVectorField_zero]
    have hsin : HasDerivAt Real.sin ((-1 : ℝ) ^ k) ((k : ℝ) * Real.pi) := by
      simpa [Real.cos_int_mul_pi] using Real.hasDerivAt_sin ((k : ℝ) * Real.pi)
    have hcomp : HasFDerivAt (fun z : Fin (N + 1) → ℝ ↦ Real.sin (z (Fin.last N)))
        (((-1 : ℝ) ^ k) • pr (Fin.last N)) (fun _ ↦ (k : ℝ) * Real.pi) :=
      hsin.comp_hasFDerivAt_of_eq (fun _ ↦ (k : ℝ) * Real.pi)
        (pr (Fin.last N)).hasFDerivAt rfl
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [pr, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct]
    rw [Fintype.sum_eq_add 0 (Fin.last N) h0_ne_last fun j ⟨hj0, hjl⟩ ↦ by
      simp [linearDelayJacobian_zero_apply, hj0, hjl]]
    rw [linearDelayJacobian_zero_zero hN, linearDelayJacobian_zero_last hN]
    ring
  · simp_rw [sinusoidalVectorField_succ]
    let L : (Fin (N + 1) → ℝ) →L[ℝ] ℝ := (T / (N : ℝ))⁻¹ • (pr m.castSucc - pr m.succ)
    refine L.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have hne : m.castSucc ≠ m.succ := ne_of_apply_ne Fin.val (by simp)
    simp only [L, pr, smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct]
    rw [Fintype.sum_eq_add m.castSucc m.succ hne fun j ⟨hjc, hjs⟩ ↦ by
      simp [linearDelayJacobian_succ_apply, hjc, hjs]]
    rw [linearDelayJacobian_succ_castSucc, linearDelayJacobian_succ_succ]
    ring

/-- Even-equilibrium linearization: at every even equilibrium $x^* = k \pi$ (`Even k`,
including $k = 0$), the Jacobian of `sinusoidalVectorField N T` is `linearDelayJacobian N T (-1) 0`
($a = -1$, $b = 0$) rather than $a = 1$. -/
theorem hasFDerivAt_sinusoidalVectorField_even_pi_mul {N : ℕ} (hN : 1 ≤ N)
    {k : ℤ} (hk : Even k) (T : ℝ) :
    HasFDerivAt (sinusoidalVectorField N T)
      (Matrix.toLin' (linearDelayJacobian N T (-1) 0)).toContinuousLinearMap
      (fun _ ↦ (k : ℝ) * Real.pi) := by
  simpa [hk.neg_one_zpow] using hasFDerivAt_sinusoidalVectorField_pi_mul hN k T

/-- Unconditional instability at even equilibria (DDE): at every even equilibrium $x^* = 2m\pi$
($a = -1, b = 0$), the single-delay characteristic function `linearDDECharFun (-1) 0 T` admits a
strictly positive real root $\mu \in (0, 1]$ for every delay $T \ge 0$. -/
theorem exists_pos_root_sinusoidalEvenEquilibrium_dde {T : ℝ} (hT : 0 ≤ T) :
    ∃ μ : ℝ, 0 < μ ∧ linearDDECharFun (-1) 0 T (μ : ℂ) = 0 := by
  let g : ℝ → ℝ := fun μ ↦ μ - Real.exp (-μ * T)
  have hg_cont : Continuous g := by fun_prop
  have hg0 : g 0 < 0 := by simp [g]
  have hg1 : 0 ≤ g 1 := by
    dsimp only [g]
    linarith [Real.exp_le_one_iff.mpr (by linarith : (-1 : ℝ) * T ≤ 0)]
  obtain ⟨μ, hμ_Icc, hμ_eq⟩ :=
    intermediate_value_Icc zero_le_one hg_cont.continuousOn ⟨hg0.le, hg1⟩
  have hμ_pos : 0 < μ :=
    lt_of_le_of_ne hμ_Icc.1 fun h0 ↦ by rw [← h0] at hμ_eq; linarith
  refine ⟨μ, hμ_pos, Complex.ext ?_ ?_⟩
  · rw [linearDDECharFun_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, Real.cos_zero, mul_one, add_zero,
      Complex.zero_re]
    dsimp only [g] at hμ_eq
    linarith
  · rw [linearDDECharFun_im]
    simp

/-- Unconditional instability at even equilibria (kernel-series ODE): at every even equilibrium
$x^* = 2m\pi$ ($a = -1, b = 0$), for every order $N \ge 1$ and every delay $T > 0$, the Jacobian
`linearDelayJacobian N T (-1) 0` admits a strictly positive real eigenvalue $\mu > 0$ and a nonzero
real eigenvector $v \in \mathbb{R}^{N + 1}$. -/
theorem exists_pos_eigenvalue_sinusoidalEvenEquilibrium_ode {N : ℕ} (hN : 1 ≤ N)
    {T : ℝ} (hT : 0 < T) :
    ∃ μ : ℝ, 0 < μ ∧ odeCharPolyFun N T (-1) 0 (μ : ℂ) = 0 ∧
      ∃ v : Fin (N + 1) → ℝ, v ≠ 0 ∧ (linearDelayJacobian N T (-1) 0).mulVec v = μ • v := by
  have hτ_pos : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr hN)
  let p : ℝ → ℝ := fun μ ↦ μ * (1 + (T / (N : ℝ)) * μ) ^ N - 1
  have hp_cont : Continuous p := by fun_prop
  have hp0 : p 0 < 0 := by simp [p]
  have hp1 : 0 ≤ p 1 := by
    dsimp only [p]
    have hpow : 1 ≤ (1 + (T / (N : ℝ)) * 1) ^ N := one_le_pow₀ (by linarith)
    linarith
  obtain ⟨μ, hμ_Icc, hμ_eq⟩ :=
    intermediate_value_Icc zero_le_one hp_cont.continuousOn ⟨hp0.le, hp1⟩
  have hμ_pos : 0 < μ :=
    lt_of_le_of_ne hμ_Icc.1 fun h0 ↦ by rw [← h0] at hμ_eq; linarith
  have hroot : odeCharPolyFun N T (-1) 0 (μ : ℂ) = 0 := by
    rw [odeCharPolyFun_def]
    have hcast : ((0 : ℝ) + (μ : ℂ)) * (1 + ((T / (N : ℝ) : ℝ) : ℂ) * (μ : ℂ)) ^ N +
        ((-1 : ℝ) : ℂ) = ((p μ : ℝ) : ℂ) := by
      dsimp only [p]
      push_cast
      ring
    simpa [hμ_eq] using hcast
  obtain ⟨w, hw_ne, hw_eig⟩ :=
    (exists_mulVec_linearDelayJacobian_eq_smul_iff hN hT (-1) 0 (μ : ℂ)).mpr hroot
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw_ne
  have hre_or_im : (w j₀).re ≠ 0 ∨ (w j₀).im ≠ 0 := by
    by_contra! hboth
    exact hj₀ (Complex.ext hboth.1 hboth.2)
  refine ⟨μ, hμ_pos, hroot, ?_⟩
  rcases hre_or_im with hre_ne | him_ne
  · refine ⟨fun k ↦ (w k).re, fun hzero ↦ hre_ne (congrFun hzero j₀), funext fun i ↦ ?_⟩
    simpa [Matrix.mulVec, dotProduct] using congrArg Complex.re (congrFun hw_eig i)
  · refine ⟨fun k ↦ (w k).im, fun hzero ↦ him_ne (congrFun hzero j₀), funext fun i ↦ ?_⟩
    simpa [Matrix.mulVec, dotProduct] using congrArg Complex.im (congrFun hw_eig i)

/-- Odd-equilibrium linearization: at every odd equilibrium $x^* = (2m + 1)\pi$ (`Odd k`), the
Jacobian of `sinusoidalVectorField N T` is `linearDelayJacobian N T 1 0` ($a = 1, b = c = 0$). -/
theorem hasFDerivAt_sinusoidalVectorField_odd_pi_mul {N : ℕ} (hN : 1 ≤ N)
    {k : ℤ} (hk : Odd k) (T : ℝ) :
    HasFDerivAt (sinusoidalVectorField N T)
      (Matrix.toLin' (linearDelayJacobian N T 1 0)).toContinuousLinearMap
      (fun _ ↦ (k : ℝ) * Real.pi) := by
  simpa [hk.neg_one_zpow] using hasFDerivAt_sinusoidalVectorField_pi_mul hN k T

/-- Critical Hopf angular frequency $q = 1$ at odd equilibria ($a = 1, b = 0$). -/
@[simp, grind =]
theorem sinusoidal_hopfCriticalFreq : hopfCriticalFreq 1 0 = 1 :=
  hopfCriticalFreq_zero_right zero_le_one

/-- Critical Hopf delay $T_{\mathrm{Hopf}} = \pi / 2$ at odd equilibria ($a = 1, b = 0$). -/
@[simp, grind =]
theorem sinusoidal_hopfCriticalDelay : hopfCriticalDelay 1 0 = Real.pi / 2 := by
  rw [hopfCriticalDelay_zero_right one_pos, mul_one]

/-- Subcritical Hurwitz stability at odd equilibria for the sinusoidal DDE: for
$0 \le T < \pi / 2$, every characteristic root has strictly negative real part. -/
theorem re_neg_sinusoidalOddEquilibrium_dde_of_lt {T : ℝ} (hT₀ : 0 ≤ T) (hT : T < Real.pi / 2)
    {z : ℂ} (hz : linearDDECharFun 1 0 T z = 0) : z.re < 0 :=
  re_neg_of_linearDDECharFun_eq_zero_of_lt_hopfCriticalDelay le_rfl one_pos hT₀
    (sinusoidal_hopfCriticalDelay ▸ hT) hz

/-- Transversal Hopf crossing at odd equilibria for the sinusoidal DDE at $T = \pi / 2$ with
critical frequency $q = 1$: `linearDDECharFun 1 0 (π / 2) I = 0` and
$0 < \mathrm{Re}(d\lambda / dT)$. -/
theorem hopfCrossing_sinusoidalOddEquilibrium_dde :
    linearDDECharFun 1 0 (Real.pi / 2) Complex.I = 0 ∧ 0 < (hopfCrossingVelocity 1 0).re := by
  have hroot := linearDDECharFun_hopfCriticalDelay (a := 1) (b := 0) le_rfl one_pos
  rw [sinusoidal_hopfCriticalDelay, sinusoidal_hopfCriticalFreq] at hroot
  have hroot' : linearDDECharFun 1 0 (Real.pi / 2) Complex.I = 0 := by
    simpa only [Complex.ofReal_one, mul_one] using hroot
  exact ⟨hroot', hopfCrossingVelocity_re_pos le_rfl one_pos⟩

/-- Supercritical instability at odd equilibria for the sinusoidal DDE: for every $T > \pi / 2$,
`linearDDECharFun 1 0 T` admits an open right-half-plane root $\mathrm{Re}(z) > 0$. -/
theorem exists_pos_re_root_sinusoidalOddEquilibrium_dde_of_gt {T : ℝ} (hT : Real.pi / 2 < T) :
    ∃ z : ℂ, 0 < z.re ∧ linearDDECharFun 1 0 T z = 0 := by
  have hT_pos : 0 < T := Real.pi_div_two_pos.trans hT
  obtain ⟨w, hw_pos, hw_root⟩ := hasPosRealRoot_exp_neg_of_pi_div_two_lt T hT
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT_pos.ne'
  refine ⟨w / (T : ℂ), ?_, ?_⟩
  · have hre : (w / (T : ℂ)).re = w.re / T := by
      rw [Complex.div_ofReal_re]
    rw [hre]
    exact div_pos hw_pos hT_pos
  · have hscale : (T : ℂ) * linearDDECharFun 1 0 T (w / (T : ℂ)) =
        delayCharFun 0 1 T (fun u ↦ Complex.exp (-u)) w := by
      rw [linearDDECharFun_def, delayCharFun_apply]
      have hexp_arg : -(w / (T : ℂ)) * (T : ℂ) = -w := by
        field_simp [hTc]
      rw [hexp_arg]
      push_cast
      field_simp [hTc]
    rw [hw_root] at hscale
    exact (mul_eq_zero.mp hscale).resolve_left hTc

/-- Exponentially distributed kernel ($N = 1$) unconditional stability at odd equilibria: for every
delay $T > 0$, all eigenvalues of `linearDelayJacobian 1 T 1 0` satisfy $\mathrm{Re}(z) < 0$. -/
theorem re_neg_sinusoidalOddEquilibrium_ode_one {T : ℝ} (hT : 0 < T)
    {z : ℂ} (hz : odeCharPolyFun 1 T 1 0 z = 0) : z.re < 0 :=
  re_neg_of_odeCharPolyFun_one_eq_zero one_pos le_rfl hT hz

/-- Finite-$N$ Hopf stability and crossing at odd equilibria for every $N \ge 2$: Hurwitz stability
on $(0, T_{\mathrm{Hopf}}^{(N)})$ and exact imaginary root $i q_N$ at
$T_{\mathrm{Hopf}}^{(N)}$. -/
theorem re_neg_sinusoidalOddEquilibrium_ode_of_lt {N : ℕ} (hN : 2 ≤ N) :
    (∀ T : ℝ, 0 < T → T < hopfKernelDelay N 1 0 → ∀ z : ℂ,
      odeCharPolyFun N T 1 0 z = 0 → z.re < 0) ∧
    odeCharPolyFun N (hopfKernelDelay N 1 0) 1 0 (Complex.I * (hopfKernelFreq N 1 0 : ℂ)) = 0 := by
  have hcos_nn : 0 ≤ Real.cos (Real.pi / ((N : ℝ) + 1)) := by
    apply Real.cos_nonneg_of_mem_Icc
    have h2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ N + 1)
    have hle : Real.pi / ((N : ℝ) + 1) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2
    have hpos : 0 ≤ Real.pi / ((N : ℝ) + 1) := by positivity
    exact ⟨by linarith [Real.pi_pos], hle⟩
  have hle : (0 : ℝ) / 1 ≤ (Real.cos (Real.pi / ((N : ℝ) + 1))) ^ (N + 1) := by
    rw [zero_div]
    exact pow_nonneg hcos_nn _
  exact ⟨fun T hT₀ hT z hz ↦
      re_neg_of_odeCharPolyFun_eq_zero_of_lt_hopfKernelDelay hN le_rfl one_pos hle hT₀ hT hz,
    odeCharPolyFun_hopfKernelDelay hN le_rfl one_pos hle⟩

/-- Exact $N = 2$ Hopf critical delay at odd equilibria: $T_{\mathrm{Hopf}}^{(2)}(1, 0) = 4$. -/
@[simp, grind =]
theorem sinusoidalOddEquilibrium_hopfKernelDelay_two : hopfKernelDelay 2 1 0 = 4 :=
  hopfKernelDelay_two_one_zero

/-- Exact $1/N$ critical-delay asymptotic at odd equilibria:
$N (T_{\mathrm{Hopf}}^{(N)}(1, 0) - \pi / 2) \to \pi^3 / 16$ as $N \to \infty$. -/
theorem tendsto_mul_sinusoidalOddEquilibrium_hopfKernelDelay_sub :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * (hopfKernelDelay N 1 0 - Real.pi / 2))
      Filter.atTop (nhds (Real.pi ^ 3 / 16)) := by
  have hlim := tendsto_mul_hopfKernelDelay_sub (a := 1) (b := 0) le_rfl one_pos
  rwa [sinusoidal_hopfCriticalDelay, hopfFirstOrderCoeff_zero_right one_pos, mul_one] at hlim

/-! ### 3. 1D Brownian Diffusion and Gaussian Variance-Time Scaling -/

/-- Scaled 1D Brownian diffusion process $X_t(\omega) = \sqrt{2 D}\, W_t(\omega)$ with diffusion
coefficient $D \ge 0$ driven by a standard pre-Brownian motion $W$. -/
noncomputable def brownianDiffusionProcess {Ω : Type*} (D : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.sqrt (2 * D) * W t ω

@[simp, grind =]
theorem brownianDiffusionProcess_def {Ω : Type*} (D : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    brownianDiffusionProcess D W t ω = Real.sqrt (2 * D) * W t ω := by
  rfl

/-- At sampling time $t \ge 0$ and diffusion coefficient $D \ge 0$, the diffusion variable
`brownianDiffusionProcess D W t` is normally distributed with mean $0$ and variance $2 D t$. -/
theorem hasLaw_brownianDiffusionProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) :
    HasLaw (brownianDiffusionProcess D W t)
      (gaussianReal 0 ⟨2 * D * (t : ℝ), by positivity⟩) P := by
  have hmul := gaussianReal_const_mul (hW.hasLaw_eval t) (Real.sqrt (2 * D))
  have hvar : (NNReal.mk ((Real.sqrt (2 * D)) ^ 2) (sq_nonneg _) * t : ℝ≥0) =
      (⟨2 * D * (t : ℝ), by positivity⟩ : ℝ≥0) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt (by positivity : 0 ≤ 2 * D)]
    rfl
  have hfun : (fun ω ↦ Real.sqrt (2 * D) * W t ω) = brownianDiffusionProcess D W t := rfl
  rw [hfun, mul_zero, hvar] at hmul
  exact hmul

/-- Mean position $\mu = 0$ of the 1D Brownian diffusion process at every sampling time $t \ge 0$.
-/
theorem integral_brownianDiffusionProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (D : ℝ) (t : ℝ≥0) :
    ∫ ω, brownianDiffusionProcess D W t ω ∂P = 0 := by
  change ∫ ω, Real.sqrt (2 * D) * W t ω ∂P = 0
  rw [integral_const_mul, hW.integral_eval t, mul_zero]

/-- Linear variance-time growth $\sigma^2 = 2 D t$ of the 1D Brownian diffusion process. -/
theorem variance_brownianDiffusionProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {D : ℝ} (hD : 0 ≤ D) (t : ℝ≥0) :
    variance (brownianDiffusionProcess D W t) P = 2 * D * (t : ℝ) := by
  have hv := (hasLaw_brownianDiffusionProcess hW hD t).variance_eq
  exact hv.trans variance_id_gaussianReal

/-- Enhanced diffusion ordering: at any positive sampling time $t > 0$, a strictly larger diffusion
coefficient $D_1 < D_2$ yields strictly larger variance $\sigma_1^2 < \sigma_2^2$. -/
theorem variance_brownianDiffusionProcess_strictMono_diffusion
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) {t : ℝ≥0} (ht : 0 < t)
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₁₂ : D₁ < D₂) :
    variance (brownianDiffusionProcess D₁ W t) P <
      variance (brownianDiffusionProcess D₂ W t) P := by
  rw [variance_brownianDiffusionProcess hW hD₁ t,
    variance_brownianDiffusionProcess hW (hD₁.trans hD₁₂.le) t]
  have ht_pos : (0 : ℝ) < (t : ℝ) := ht
  nlinarith

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness for Section 5: simultaneously verifies the even
equilibrium $x^* = 0$ and its unconditional DDE/ODE positive real roots at $T = 2$, the odd
equilibrium $x^* = \pi$ with $N = 2$ critical delay $4$ and supercritical DDE instability at
$T = 2 > \pi / 2$, exact $2\pi$-shift invariance, and a nontrivial pre-Brownian diffusion process
exhibiting Gaussian law $\mathcal{N}(0, 4)$, zero mean, linear variance $\sigma^2 = 4$, and
strict variance monotonicity $D_1 = 1/2 < D_2 = 1$. -/
theorem chaoticDiffusion_nonvacuity_witness :
    IsSinusoidalDDESolution 2 (fun _ ↦ (0 : ℝ)) ∧
    (∃ μ : ℝ, 0 < μ ∧ linearDDECharFun (-1) 0 2 (μ : ℂ) = 0) ∧
    (∃ μ : ℝ, 0 < μ ∧ odeCharPolyFun 2 2 (-1) 0 (μ : ℂ) = 0) ∧
    IsSinusoidalDDESolution 2 (fun _ ↦ Real.pi) ∧
    IsSinusoidalDDESolution 2 (fun t ↦ (fun _ ↦ Real.pi) t + 2 * Real.pi * ((1 : ℤ) : ℝ)) ∧
    hopfKernelDelay 2 1 0 = 4 ∧
    (Real.pi / 2 < (2 : ℝ) ∧ ∃ z : ℂ, 0 < z.re ∧ linearDDECharFun 1 0 2 z = 0) ∧
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (W : ℝ≥0 → Ω → ℝ),
      IsPreBrownianReal W P ∧
      HasLaw (brownianDiffusionProcess (1 / 2) W 4) (gaussianReal 0 ⟨4, by norm_num⟩) P ∧
      (∫ ω, brownianDiffusionProcess (1 / 2) W 4 ω ∂P) = 0 ∧
      variance (brownianDiffusionProcess (1 / 2) W 4) P = 4 ∧
      variance (brownianDiffusionProcess (1 / 2) W 4) P <
        variance (brownianDiffusionProcess 1 W 4) P := by
  have hEvenSol : IsSinusoidalDDESolution 2 (fun _ ↦ (0 : ℝ)) :=
    (isSinusoidalDDESolution_const_iff 2 0).mpr ⟨0, by simp⟩
  have hOddSol : IsSinusoidalDDESolution 2 (fun _ ↦ Real.pi) :=
    (isSinusoidalDDESolution_const_iff 2 Real.pi).mpr ⟨1, by simp⟩
  have hShiftSol :
      IsSinusoidalDDESolution 2 (fun t ↦ (fun _ ↦ Real.pi) t + 2 * Real.pi * ((1 : ℤ) : ℝ)) :=
    isSinusoidalDDESolution_add_two_pi_mul 1 hOddSol
  have hPiHalf : Real.pi / 2 < (2 : ℝ) := by linarith [Real.pi_lt_four]
  obtain ⟨μ₁, hμ₁_pos, hμ₁_root⟩ :=
    exists_pos_root_sinusoidalEvenEquilibrium_dde (T := 2) (by norm_num)
  obtain ⟨μ₂, hμ₂_pos, hμ₂_root, _⟩ :=
    exists_pos_eigenvalue_sinusoidalEvenEquilibrium_ode (N := 2) (by decide) (T := 2) (by norm_num)
  obtain ⟨Ω, hNontriv, mΩ, P, hP, W, _, hW, _⟩ := BrownianReal.exists_nontrivial_isPreBrownianReal
  have hLaw : HasLaw (brownianDiffusionProcess (1 / 2) W 4)
      (gaussianReal 0 ⟨4, by norm_num⟩) P := by
    have h0 := hasLaw_brownianDiffusionProcess hW (D := 1 / 2) (by norm_num) 4
    have hv : (⟨2 * (1 / 2 : ℝ) * ((4 : ℝ≥0) : ℝ), by positivity⟩ : ℝ≥0) =
        ⟨4, by norm_num⟩ := by
      ext
      norm_num
    simpa only [hv] using h0
  have hVar4 : variance (brownianDiffusionProcess (1 / 2) W 4) P = 4 := by
    rw [variance_brownianDiffusionProcess hW (D := 1 / 2) (by norm_num) 4]
    norm_num
  refine ⟨hEvenSol, ⟨μ₁, hμ₁_pos, hμ₁_root⟩, ⟨μ₂, hμ₂_pos, hμ₂_root⟩, hOddSol, hShiftSol,
    sinusoidalOddEquilibrium_hopfKernelDelay_two,
    ⟨hPiHalf, exists_pos_re_root_sinusoidalOddEquilibrium_dde_of_gt hPiHalf⟩,
    Ω, hNontriv, mΩ, P, hP, W, hW, hLaw,
    integral_brownianDiffusionProcess hW (1 / 2) 4, hVar4,
    variance_brownianDiffusionProcess_strictMono_diffusion hW (by norm_num) (by norm_num)
      (by norm_num)⟩

end Papers.arxiv_2303_14815
