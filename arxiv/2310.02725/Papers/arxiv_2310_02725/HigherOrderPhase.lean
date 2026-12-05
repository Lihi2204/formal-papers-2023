module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Nicks, Robert Allen, Stephen
   Coombes, "Insights into oscillator network dynamics using a phase-isostable framework",
   arXiv:2310.02725v1, https://arxiv.org/abs/2310.02725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2310_02725.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Higher-Order Phase Reduction and Global-Coupling Stability

Third-order phase reduction via slaved isostable coordinates, rotating-frame first-order period
averaging, and linear stability theory for globally coupled synchronous and splay states in
Nicks, Allen, and Coombes, *Insights into oscillator network dynamics using a phase-isostable
framework* (`arXiv:2310.02725v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.02725».HigherOrder.q1`–`q3`, `p1`, `p2`, `q1_of_shiftInvariant`–
  `q3_of_shiftInvariant`, `hasDerivAt_integratingFactor_const`, `integral_integratingFactor_eq`,
  `hasDerivAt_integratingFactor`, `hasDerivAt_q1`, `hasDerivAt_q2`, `hasDerivAt_q3`,
  `hasDerivAt_p1`, `hasDerivAt_p2`, `hasDerivAt_p1_of_periodic`, `hasDerivAt_p2_of_periodic`,
  `hasDerivAt_p1_of_shiftInvariant`, `hasDerivAt_p2_of_shiftInvariant`: slaved-isostable
  integrating-factor kernels, coordinates, general and periodic Laplace-convolution hierarchy
  ODEs, and shift-invariant evaluations.
- `Papers.«arxiv-2310.02725».HigherOrder.hbar1`–`hbar8`, `unaveragedHigherOrderPhaseRHS`,
  `slaved_phase_expansion_eq`, `Hbar1`–`Hbar8`, `higherOrderPhaseRHS`,
  `periodAverage_unaveragedHigherOrderPhaseRHS`: unaveraged and averaged third-order multi-body
  phase reduction and rotating-frame period averaging.
- `Papers.«arxiv-2310.02725».HigherOrder.pairPartialSum`, `triplePartialSum`,
  `syncStabilityCoeff`, `graphLaplacian_mulVec_const`,
  `graphLaplacian_globalCoupling_mulVec_of_sum_eq_zero`,
  `finrank_ker_graphLaplacian_globalCoupling_sub_one`, `sync_transverse_decay_iff`,
  `hasFDerivAt_higherOrderPhaseRHS_sync`, `splayJacobian`, `splayEigenvalue`,
  `splayJacobian_eq_rowCirculant`, `splayEigenvalue_zero`, `splayJacobian_mulVec_fourier`,
  `splayCoeff`, `hasFDerivAt_higherOrderPhaseRHS_splay`: global-coupling synchrony and splay
  linearizations and spectra.

## Source correspondence

Corresponds to `PINetworks.tex` (`arXiv:2310.02725v1`):
- Appendix C (`\label{sec:AppendixC}`, lines 1015–1066): `q1`–`q3`, `p1`, `p2`,
  `integral_integratingFactor_eq`, `hasDerivAt_integratingFactor`, `hasDerivAt_q1`,
  `hasDerivAt_q2`, `hasDerivAt_q3`, `hasDerivAt_p1`, `hasDerivAt_p2`,
  `hasDerivAt_p1_of_periodic`, `hasDerivAt_p2_of_periodic`,
  `hasDerivAt_p1_of_shiftInvariant`, `hasDerivAt_p2_of_shiftInvariant`,
  `\label{eq:higerorderphase}` (`unaveragedHigherOrderPhaseRHS`, `slaved_phase_expansion_eq`),
  `\label{eq:hbar1}`–`\label{eq:hbar8}` (`hbar1`–`hbar8`), `Hbar1`–`Hbar8`,
  `periodAverage_unaveragedHigherOrderPhaseRHS`.
- Section 4 (`\label{sec:compare}`, `\label{eq:avhigherorderphase}`, lines 545–558, 623–651):
  `higherOrderPhaseRHS`, `syncStabilityCoeff`, `hasFDerivAt_higherOrderPhaseRHS_sync`,
  `sync_transverse_decay_iff`, `splayJacobian`, `splayEigenvalue`,
  `splayJacobian_mulVec_fourier`, `splayCoeff`, `hasFDerivAt_higherOrderPhaseRHS_splay`.
-/

@[expose] public section

namespace Papers.arxiv_2310_02725.HigherOrder

open Dynamics MeasureTheory Set
open scoped BigOperators Matrix

/-! ### Slaved isostable expansion and integrating-factor kernels -/

section SlavedIsostable

/-- First-order integrating-factor kernel $q^{(1)}(\theta_i, \theta_k)$. -/
noncomputable def q1 (κ ω : ℝ) (h₄ : ℝ → ℝ → ℝ) (θᵢ θₖ : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), Real.exp (κ * s) * h₄ (θᵢ - ω * s) (θₖ - ω * s)

/-- Second-order self integrating-factor kernel $q^{(2)}(\theta_i, \theta_k, \theta_l)$. -/
noncomputable def q2 (κ ω : ℝ) (h₄ h₅ : ℝ → ℝ → ℝ) (θᵢ θₖ θₗ : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), Real.exp (κ * s) *
    q1 κ ω h₄ (θᵢ - ω * s) (θₗ - ω * s) * h₅ (θᵢ - ω * s) (θₖ - ω * s)

/-- Second-order cross integrating-factor kernel $q^{(3)}(\theta_i, \theta_k, \theta_l)$. -/
noncomputable def q3 (κ ω : ℝ) (h₄ h₆ : ℝ → ℝ → ℝ) (θᵢ θₖ θₗ : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), Real.exp (κ * s) *
    q1 κ ω h₄ (θₖ - ω * s) (θₗ - ω * s) * h₆ (θᵢ - ω * s) (θₖ - ω * s)

/-- First-order slaved isostable coordinate $p_i^{(1)}$. -/
noncomputable def p1 {N : ℕ} (κ ω : ℝ) (w : Matrix (Fin N) (Fin N) ℝ) (h₄ : ℝ → ℝ → ℝ)
    (θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ k : Fin N, w i k * q1 κ ω h₄ (θ i) (θ k)

/-- Second-order slaved isostable coordinate $p_i^{(2)}$. -/
noncomputable def p2 {N : ℕ} (κ ω : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (h₄ h₅ h₆ : ℝ → ℝ → ℝ) (θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ k : Fin N, ∑ l : Fin N, (w i k * w i l * q2 κ ω h₄ h₅ (θ i) (θ k) (θ l) +
    w i k * w k l * q3 κ ω h₄ h₆ (θ i) (θ k) (θ l))

theorem q1_def (κ ω : ℝ) (h₄ : ℝ → ℝ → ℝ) (θᵢ θₖ : ℝ) :
    q1 κ ω h₄ θᵢ θₖ = ∫ s in Ioi (0 : ℝ), Real.exp (κ * s) * h₄ (θᵢ - ω * s) (θₖ - ω * s) := rfl
theorem q2_def (κ ω : ℝ) (h₄ h₅ : ℝ → ℝ → ℝ) (θᵢ θₖ θₗ : ℝ) :
    q2 κ ω h₄ h₅ θᵢ θₖ θₗ = ∫ s in Ioi (0 : ℝ), Real.exp (κ * s) *
      q1 κ ω h₄ (θᵢ - ω * s) (θₗ - ω * s) * h₅ (θᵢ - ω * s) (θₖ - ω * s) := rfl
theorem q3_def (κ ω : ℝ) (h₄ h₆ : ℝ → ℝ → ℝ) (θᵢ θₖ θₗ : ℝ) :
    q3 κ ω h₄ h₆ θᵢ θₖ θₗ = ∫ s in Ioi (0 : ℝ), Real.exp (κ * s) *
      q1 κ ω h₄ (θₖ - ω * s) (θₗ - ω * s) * h₆ (θᵢ - ω * s) (θₖ - ω * s) := rfl
theorem p1_def {N : ℕ} (κ ω : ℝ) (w : Matrix (Fin N) (Fin N) ℝ) (h₄ : ℝ → ℝ → ℝ)
    (θ : Fin N → ℝ) (i : Fin N) :
    p1 κ ω w h₄ θ i = ∑ k : Fin N, w i k * q1 κ ω h₄ (θ i) (θ k) := rfl
theorem p2_def {N : ℕ} (κ ω : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (h₄ h₅ h₆ : ℝ → ℝ → ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    p2 κ ω w h₄ h₅ h₆ θ i = ∑ k : Fin N, ∑ l : Fin N,
      (w i k * w i l * q2 κ ω h₄ h₅ (θ i) (θ k) (θ l) +
        w i k * w k l * q3 κ ω h₄ h₆ (θ i) (θ k) (θ l)) := rfl

private lemma integral_exp_mul_const_Ioi {κ : ℝ} (hκ : κ < 0) (c : ℝ) :
    ∫ s in Ioi (0 : ℝ), Real.exp (κ * s) * c = -c / κ := by
  rw [integral_mul_const, integral_exp_mul_Ioi hκ 0, mul_zero, Real.exp_zero]; ring

/-- Shift-invariant evaluation $q^{(1)}(\theta_i, \theta_k) = -h_4(\theta_i, \theta_k) / \kappa$
for $\kappa < 0$. -/
theorem q1_of_shiftInvariant {κ : ℝ} (hκ : κ < 0) (ω : ℝ) {h₄ : ℝ → ℝ → ℝ}
    (hh₄ : ∀ u v s, h₄ (u - s) (v - s) = h₄ u v) (θᵢ θₖ : ℝ) :
    q1 κ ω h₄ θᵢ θₖ = -h₄ θᵢ θₖ / κ := by
  rw [q1_def]; simp_rw [hh₄]; exact integral_exp_mul_const_Ioi hκ (h₄ θᵢ θₖ)

/-- Shift-invariant evaluation
$q^{(2)}(\theta_i, \theta_k, \theta_l) = h_4(\theta_i, \theta_l) h_5(\theta_i, \theta_k) / \kappa^2$
for $\kappa < 0$. -/
theorem q2_of_shiftInvariant {κ : ℝ} (hκ : κ < 0) (ω : ℝ) {h₄ h₅ : ℝ → ℝ → ℝ}
    (hh₄ : ∀ u v s, h₄ (u - s) (v - s) = h₄ u v) (hh₅ : ∀ u v s, h₅ (u - s) (v - s) = h₅ u v)
    (θᵢ θₖ θₗ : ℝ) : q2 κ ω h₄ h₅ θᵢ θₖ θₗ = h₄ θᵢ θₗ * h₅ θᵢ θₖ / κ ^ 2 := by
  rw [q2_def, show (fun s : ℝ ↦ Real.exp (κ * s) * q1 κ ω h₄ (θᵢ - ω * s) (θₗ - ω * s) *
        h₅ (θᵢ - ω * s) (θₖ - ω * s)) =
      fun s : ℝ ↦ Real.exp (κ * s) * ((-h₄ θᵢ θₗ / κ) * h₅ θᵢ θₖ) from
    funext fun s ↦ by rw [q1_of_shiftInvariant hκ ω hh₄, hh₄, hh₅, mul_assoc],
    integral_exp_mul_const_Ioi hκ]; field_simp [hκ.ne]

/-- Shift-invariant evaluation
$q^{(3)}(\theta_i, \theta_k, \theta_l) = h_4(\theta_k, \theta_l) h_6(\theta_i, \theta_k) / \kappa^2$
for $\kappa < 0$. -/
theorem q3_of_shiftInvariant {κ : ℝ} (hκ : κ < 0) (ω : ℝ) {h₄ h₆ : ℝ → ℝ → ℝ}
    (hh₄ : ∀ u v s, h₄ (u - s) (v - s) = h₄ u v) (hh₆ : ∀ u v s, h₆ (u - s) (v - s) = h₆ u v)
    (θᵢ θₖ θₗ : ℝ) : q3 κ ω h₄ h₆ θᵢ θₖ θₗ = h₄ θₖ θₗ * h₆ θᵢ θₖ / κ ^ 2 := by
  rw [q3_def, show (fun s : ℝ ↦ Real.exp (κ * s) * q1 κ ω h₄ (θₖ - ω * s) (θₗ - ω * s) *
        h₆ (θᵢ - ω * s) (θₖ - ω * s)) =
      fun s : ℝ ↦ Real.exp (κ * s) * ((-h₄ θₖ θₗ / κ) * h₆ θᵢ θₖ) from
    funext fun s ↦ by rw [q1_of_shiftInvariant hκ ω hh₄, hh₄, hh₆, mul_assoc],
    integral_exp_mul_const_Ioi hκ]; field_simp [hκ.ne]

/-- Integrating-factor equilibrium solution for constant forcing: when $\kappa < 0$, the constant
function $t \mapsto \int_0^\infty e^{\kappa s} c\,\mathrm{d}s$ solves $\dot{p} = \kappa p + c$. -/
theorem hasDerivAt_integratingFactor_const {κ : ℝ} (hκ : κ < 0) (c t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (κ * s) * c)
      (κ * (∫ s in Ioi (0 : ℝ), Real.exp (κ * s) * c) + c) t := by
  rw [integral_exp_mul_const_Ioi hκ c, show κ * (-c / κ) + c = 0 by field_simp [hκ.ne]; ring]
  exact hasDerivAt_const t (-c / κ)

private lemma shiftInvariant_add {h : ℝ → ℝ → ℝ}
    (hh : ∀ u v s, h (u - s) (v - s) = h u v) (u v s : ℝ) : h (u + s) (v + s) = h u v := by
  simpa [add_sub_cancel_right] using (hh (u + s) (v + s) s).symm

/-- Along $\theta_j(t) = \phi_j + \omega t$, when $h_4$ is shift-invariant and $\kappa < 0$,
$p_i^{(1)}$ solves $\dot{p}_i^{(1)} = \kappa p_i^{(1)} + \sum_j w_{ij} h_4(\theta_i, \theta_j)$. -/
theorem hasDerivAt_p1_of_shiftInvariant {N : ℕ} {κ : ℝ} (hκ : κ < 0) (ω : ℝ)
    (w : Matrix (Fin N) (Fin N) ℝ) {h₄ : ℝ → ℝ → ℝ}
    (hh₄ : ∀ u v s, h₄ (u - s) (v - s) = h₄ u v) (φ : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun τ ↦ p1 κ ω w h₄ (fun j ↦ φ j + ω * τ) i)
      (κ * p1 κ ω w h₄ (fun j ↦ φ j + ω * t) i +
        ∑ j : Fin N, w i j * h₄ (φ i + ω * t) (φ j + ω * t)) t := by
  have hp1 (τ : ℝ) : p1 κ ω w h₄ (fun j ↦ φ j + ω * τ) i =
      ∑ j : Fin N, w i j * (-h₄ (φ i) (φ j) / κ) := by
    rw [p1_def]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [q1_of_shiftInvariant hκ ω hh₄, shiftInvariant_add hh₄]
  rw [funext hp1, hp1 t]; refine (hasDerivAt_const t _).congr_deriv ?_
  symm; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [shiftInvariant_add hh₄]; field_simp [hκ.ne]; ring

/-- Along $\theta_j(t) = \phi_j + \omega t$, when $h_4, h_5, h_6$ are shift-invariant and
$\kappa < 0$, $p_i^{(2)}$ solves $\dot{p}_i^{(2)} = \kappa p_i^{(2)} +
  \sum_j w_{ij} [p_i^{(1)} h_5(\theta_i, \theta_j) + p_j^{(1)} h_6(\theta_i, \theta_j)]$. -/
theorem hasDerivAt_p2_of_shiftInvariant {N : ℕ} {κ : ℝ} (hκ : κ < 0) (ω : ℝ)
    (w : Matrix (Fin N) (Fin N) ℝ) {h₄ h₅ h₆ : ℝ → ℝ → ℝ}
    (hh₄ : ∀ u v s, h₄ (u - s) (v - s) = h₄ u v) (hh₅ : ∀ u v s, h₅ (u - s) (v - s) = h₅ u v)
    (hh₆ : ∀ u v s, h₆ (u - s) (v - s) = h₆ u v) (φ : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun τ ↦ p2 κ ω w h₄ h₅ h₆ (fun j ↦ φ j + ω * τ) i)
      (κ * p2 κ ω w h₄ h₅ h₆ (fun j ↦ φ j + ω * t) i +
        ∑ j : Fin N, w i j *
          (p1 κ ω w h₄ (fun m ↦ φ m + ω * t) i * h₅ (φ i + ω * t) (φ j + ω * t) +
            p1 κ ω w h₄ (fun m ↦ φ m + ω * t) j * h₆ (φ i + ω * t) (φ j + ω * t))) t := by
  have hp2 (τ : ℝ) : p2 κ ω w h₄ h₅ h₆ (fun j ↦ φ j + ω * τ) i =
      ∑ k : Fin N, ∑ l : Fin N, (w i k * w i l * (h₄ (φ i) (φ l) * h₅ (φ i) (φ k) / κ ^ 2) +
        w i k * w k l * (h₄ (φ k) (φ l) * h₆ (φ i) (φ k) / κ ^ 2)) := by
    rw [p2_def]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [q2_of_shiftInvariant hκ ω hh₄ hh₅, q3_of_shiftInvariant hκ ω hh₄ hh₆,
      shiftInvariant_add hh₄, shiftInvariant_add hh₅, shiftInvariant_add hh₄,
      shiftInvariant_add hh₆]
  have hp1 (r : Fin N) : p1 κ ω w h₄ (fun m ↦ φ m + ω * t) r =
      ∑ l : Fin N, w r l * (-h₄ (φ r) (φ l) / κ) := by
    rw [p1_def]; exact Finset.sum_congr rfl fun l _ ↦ by
      rw [q1_of_shiftInvariant hκ ω hh₄, shiftInvariant_add hh₄]
  rw [funext hp2, hp2 t]; refine (hasDerivAt_const t _).congr_deriv ?_
  symm; rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [hp1 i, hp1 k, shiftInvariant_add hh₅, shiftInvariant_add hh₆,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun l _ ↦ by field_simp [hκ.ne]; ring

private lemma integrableOn_exp_mul_Ioi_of_bdd {κ : ℝ} (hκ : κ < 0) {g : ℝ → ℝ}
    (hg : Continuous g) {C : ℝ} (hC : ∀ s, |g s| ≤ C) (c : ℝ) :
    IntegrableOn (fun s ↦ Real.exp (κ * s) * g s) (Ioi c) := by
  refine ((integrableOn_exp_mul_Ioi hκ c).mul_const (max C 0)).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      hg).aestronglyMeasurable) (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left ((hC s).trans (le_max_left C 0)) (Real.exp_pos _).le

private lemma abs_integral_integratingFactor_le {κ : ℝ} (hκ : κ < 0) {f : ℝ → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ u, |f u| ≤ C) (τ : ℝ) :
    |∫ s in Ioi (0 : ℝ), Real.exp (κ * s) * f (τ - s)| ≤ max C 0 / (-κ) := by
  have hint := integrableOn_exp_mul_Ioi_of_bdd hκ (hf.comp (continuous_const.sub continuous_id))
    (fun s ↦ hC (τ - s)) 0
  have hle : ∫ s in Ioi (0 : ℝ), ‖Real.exp (κ * s) * f (τ - s)‖ ≤
      ∫ s in Ioi (0 : ℝ), Real.exp (κ * s) * max C 0 := by
    refine integral_mono_ae hint.norm ((integrableOn_exp_mul_Ioi hκ 0).mul_const (max C 0))
      (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((hC (τ - s)).trans (le_max_left C 0)) (Real.exp_pos _).le
  rw [← Real.norm_eq_abs, div_neg, ← neg_div, ← integral_exp_mul_const_Ioi hκ]
  exact (norm_integral_le_integral_norm _).trans hle

private lemma preimage_add_Ioi_zero (τ : ℝ) : (fun r : ℝ ↦ r + τ) ⁻¹' Ioi (0 : ℝ) = Ioi (-τ) := by
  ext r; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith

private lemma shift_integrand (κ τ r : ℝ) (f : ℝ → ℝ) : Real.exp (κ * (r + τ)) * f (τ - (r + τ)) =
    Real.exp (κ * τ) * (Real.exp (κ * r) * f (-r)) := by
  rw [show κ * (r + τ) = κ * τ + κ * r by ring, Real.exp_add, show τ - (r + τ) = -r by ring]; ring

/-- Variation-of-constants identity for the integrating-factor convolution when $\kappa < 0$
and $f : \mathbb{R} \to \mathbb{R}$ is continuous and bounded. -/
theorem integral_integratingFactor_eq {κ : ℝ} (hκ : κ < 0) {f : ℝ → ℝ}
    (hf : Continuous f) (hf_bdd : ∃ C, ∀ u, |f u| ≤ C) (τ : ℝ) :
    ∫ s in Ioi (0 : ℝ), Real.exp (κ * s) * f (τ - s) =
      Real.exp (κ * τ) * ((∫ r in Ioi (0 : ℝ), Real.exp (κ * r) * f (-r)) +
        ∫ u in (0 : ℝ)..τ, Real.exp (-κ * u) * f u) := by
  obtain ⟨C, hC⟩ := hf_bdd
  let G : ℝ → ℝ := fun r ↦ Real.exp (κ * r) * f (-r)
  have hG_int (c : ℝ) : IntegrableOn G (Ioi c) :=
    integrableOn_exp_mul_Ioi_of_bdd hκ (hf.comp continuous_neg) (fun r ↦ hC (-r)) c
  have hemb : MeasurableEmbedding (fun r : ℝ ↦ r + τ) :=
    (Homeomorph.addRight τ).isClosedEmbedding.measurableEmbedding
  have hmap := hemb.setIntegral_map (μ := volume) (fun s ↦ Real.exp (κ * s) * f (τ - s)) (Ioi 0)
  rw [map_add_right_eq_self, preimage_add_Ioi_zero] at hmap
  have hshift : ∫ s in Ioi (0 : ℝ), Real.exp (κ * s) * f (τ - s) =
      Real.exp (κ * τ) * ∫ r in Ioi (-τ), G r := by
    rw [hmap, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ shift_integrand κ τ r f
  have hsplit : ∫ r in Ioi (-τ), G r =
      (∫ r in Ioi (0 : ℝ), G r) + ∫ r in (-τ)..(0 : ℝ), G r := by
    rcases le_total (-τ) 0 with ha | ha
    · rw [← Set.Ioc_union_Ioi_eq_Ioi ha,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          ((hG_int (-τ)).mono_set Set.Ioc_subset_Ioi_self) (hG_int 0),
        ← intervalIntegral.integral_of_le ha, add_comm]
    · have h0 : ∫ r in Ioi (0 : ℝ), G r =
          (∫ r in (0 : ℝ)..(-τ), G r) + ∫ r in Ioi (-τ), G r := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi ha,
          setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            ((hG_int 0).mono_set Set.Ioc_subset_Ioi_self) (hG_int (-τ)),
          ← intervalIntegral.integral_of_le ha]
      rw [h0, intervalIntegral.integral_symm 0 (-τ)]; abel
  have hneg : ∫ u in (0 : ℝ)..τ, Real.exp (-κ * u) * f u = ∫ r in (-τ)..(0 : ℝ), G r := by
    rw [show (fun u : ℝ ↦ Real.exp (-κ * u) * f u) = fun u ↦ G (-u) from
      funext fun u ↦ by dsimp only [G]; rw [neg_neg, show κ * -u = -κ * u by ring],
      intervalIntegral.integral_comp_neg, neg_zero]
  rw [hshift, hsplit, ← hneg]

private lemma integratingFactor_deriv_alg (κ e₁ e₂ a b : ℝ) (he : e₁ * e₂ = 1) :
    e₁ * (κ * 1) * a + e₁ * (e₂ * b) = κ * (e₁ * a) + b := by linear_combination b * he

/-- Integrating-factor ODE solution for continuous bounded forcing: when $\kappa < 0$ and
$f : \mathbb{R} \to \mathbb{R}$ is continuous and bounded, $P(\tau) = \int_0^\infty e^{\kappa s}
f(\tau - s)\,\mathrm{d}s$ satisfies $P'(t) = \kappa P(t) + f(t)$ for every $t \in \mathbb{R}$. -/
theorem hasDerivAt_integratingFactor {κ : ℝ} (hκ : κ < 0) {f : ℝ → ℝ}
    (hf : Continuous f) (hf_bdd : ∃ C, ∀ u, |f u| ≤ C) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (κ * s) * f (τ - s))
      (κ * (∫ s in Ioi (0 : ℝ), Real.exp (κ * s) * f (t - s)) + f t) t := by
  let I₀ : ℝ := ∫ r in Ioi (0 : ℝ), Real.exp (κ * r) * f (-r)
  let g : ℝ → ℝ := fun u ↦ Real.exp (-κ * u) * f u
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf
  have hFTC : HasDerivAt (fun τ ↦ I₀ + ∫ u in (0 : ℝ)..τ, g u) (g t) t :=
    ((hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add I₀
  have hexp : HasDerivAt (fun τ ↦ Real.exp (κ * τ)) (Real.exp (κ * t) * (κ * 1)) t :=
    ((hasDerivAt_id t).const_mul κ).exp
  rw [show (fun τ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (κ * s) * f (τ - s)) =
      fun τ ↦ Real.exp (κ * τ) * (I₀ + ∫ u in (0 : ℝ)..τ, g u) from
      funext fun τ ↦ integral_integratingFactor_eq hκ hf hf_bdd τ]
  refine (hexp.mul hFTC).congr_deriv ?_
  rw [integral_integratingFactor_eq hκ hf hf_bdd t]
  exact integratingFactor_deriv_alg κ (Real.exp (κ * t)) (Real.exp (-κ * t)) _ (f t)
    (by rw [← Real.exp_add, show κ * t + -κ * t = 0 by ring, Real.exp_zero])

private lemma continuous_integratingFactor {κ : ℝ} (hκ : κ < 0) {f : ℝ → ℝ}
    (hf : Continuous f) (hf_bdd : ∃ C, ∀ u, |f u| ≤ C) :
    Continuous (fun τ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (κ * s) * f (τ - s)) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_integratingFactor hκ hf hf_bdd t).continuousAt

private lemma q1_ray_eq (κ ω : ℝ) (h₄ : ℝ → ℝ → ℝ) (a b τ : ℝ) :
    q1 κ ω h₄ (a + ω * τ) (b + ω * τ) =
      ∫ s in Ioi (0 : ℝ), Real.exp (κ * s) * h₄ (a + ω * (τ - s)) (b + ω * (τ - s)) := by
  rw [q1_def]; refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [show a + ω * τ - ω * s = a + ω * (τ - s) by ring,
    show b + ω * τ - ω * s = b + ω * (τ - s) by ring]

private lemma continuous_ray2 {h : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry h))
    (ω a b : ℝ) : Continuous (fun u ↦ h (a + ω * u) (b + ω * u)) :=
  hc.comp ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
    (continuous_const.add (continuous_const.mul continuous_id)))

/-- Along $\theta_r(\tau) = \phi_r + \omega \tau$, when $\kappa < 0$ and $h_4$ is jointly
continuous and bounded along the ray, $q^{(1)}$ solves $\dot{q}^{(1)} = \kappa q^{(1)} + h_4$. -/
theorem hasDerivAt_q1 {κ : ℝ} (hκ : κ < 0) (ω : ℝ) {h₄ : ℝ → ℝ → ℝ}
    (hc₄ : Continuous (Function.uncurry h₄)) (ϕᵢ ϕₖ : ℝ)
    (hb₄ : ∃ C, ∀ τ, |h₄ (ϕᵢ + ω * τ) (ϕₖ + ω * τ)| ≤ C) (t : ℝ) :
    HasDerivAt (fun τ ↦ q1 κ ω h₄ (ϕᵢ + ω * τ) (ϕₖ + ω * τ))
      (κ * q1 κ ω h₄ (ϕᵢ + ω * t) (ϕₖ + ω * t) + h₄ (ϕᵢ + ω * t) (ϕₖ + ω * t)) t := by
  rw [show (fun τ ↦ q1 κ ω h₄ (ϕᵢ + ω * τ) (ϕₖ + ω * τ)) =
      fun τ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (κ * s) * h₄ (ϕᵢ + ω * (τ - s)) (ϕₖ + ω * (τ - s)) from
      funext fun τ ↦ q1_ray_eq κ ω h₄ ϕᵢ ϕₖ τ, q1_ray_eq κ ω h₄ ϕᵢ ϕₖ t]
  exact hasDerivAt_integratingFactor hκ (continuous_ray2 hc₄ ω ϕᵢ ϕₖ) hb₄ t

private lemma hasDerivAt_q1_mul_kernel {κ : ℝ} (hκ : κ < 0) (ω : ℝ) {h₄ h : ℝ → ℝ → ℝ}
    (hc₄ : Continuous (Function.uncurry h₄)) (hc : Continuous (Function.uncurry h))
    (a b c d : ℝ) (hb₄ : ∃ C, ∀ τ, |h₄ (a + ω * τ) (b + ω * τ)| ≤ C)
    (hb : ∃ C, ∀ τ, |h (c + ω * τ) (d + ω * τ)| ≤ C) (t : ℝ) :
    HasDerivAt
      (fun τ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (κ * s) *
        q1 κ ω h₄ (a + ω * τ - ω * s) (b + ω * τ - ω * s) *
        h (c + ω * τ - ω * s) (d + ω * τ - ω * s))
      (κ * (∫ s in Ioi (0 : ℝ), Real.exp (κ * s) *
          q1 κ ω h₄ (a + ω * t - ω * s) (b + ω * t - ω * s) *
          h (c + ω * t - ω * s) (d + ω * t - ω * s)) +
        q1 κ ω h₄ (a + ω * t) (b + ω * t) * h (c + ω * t) (d + ω * t)) t := by
  obtain ⟨C₄, hC₄⟩ := hb₄; obtain ⟨C, hC⟩ := hb
  let g : ℝ → ℝ := fun u ↦ q1 κ ω h₄ (a + ω * u) (b + ω * u) * h (c + ω * u) (d + ω * u)
  have hq1_cont : Continuous (fun u ↦ q1 κ ω h₄ (a + ω * u) (b + ω * u)) := by
    rw [show (fun u ↦ q1 κ ω h₄ (a + ω * u) (b + ω * u)) =
      fun u ↦ ∫ s in Ioi (0 : ℝ), Real.exp (κ * s) * h₄ (a + ω * (u - s)) (b + ω * (u - s)) from
      funext fun u ↦ q1_ray_eq κ ω h₄ a b u]
    exact continuous_integratingFactor hκ (continuous_ray2 hc₄ ω a b) ⟨C₄, hC₄⟩
  have hg_bdd : ∃ B, ∀ u, |g u| ≤ B := ⟨(max C₄ 0 / (-κ)) * max C 0, fun u ↦ by
    dsimp only [g]; rw [abs_mul, q1_ray_eq]
    exact mul_le_mul (abs_integral_integratingFactor_le hκ (continuous_ray2 hc₄ ω a b) hC₄ u)
      ((hC u).trans (le_max_left C 0)) (abs_nonneg _)
      (div_nonneg (le_max_right C₄ 0) (neg_nonneg.mpr hκ.le))⟩
  have hrew (τ : ℝ) : (∫ s in Ioi (0 : ℝ), Real.exp (κ * s) *
      q1 κ ω h₄ (a + ω * τ - ω * s) (b + ω * τ - ω * s) *
      h (c + ω * τ - ω * s) (d + ω * τ - ω * s)) =
      ∫ s in Ioi (0 : ℝ), Real.exp (κ * s) * g (τ - s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp only [g]
    rw [show a + ω * τ - ω * s = a + ω * (τ - s) by ring,
      show b + ω * τ - ω * s = b + ω * (τ - s) by ring,
      show c + ω * τ - ω * s = c + ω * (τ - s) by ring,
      show d + ω * τ - ω * s = d + ω * (τ - s) by ring, mul_assoc]
  rw [funext hrew, hrew t]
  exact hasDerivAt_integratingFactor hκ (hq1_cont.mul (continuous_ray2 hc ω c d)) hg_bdd t

/-- Along $\theta_r(\tau) = \phi_r + \omega \tau$, when $\kappa < 0$ and $h_4, h_5$ are jointly
continuous and bounded along the rays, $q^{(2)}$ solves
$\dot{q}^{(2)} = \kappa q^{(2)} + q^{(1)}(\theta_i, \theta_l) h_5(\theta_i, \theta_k)$. -/
theorem hasDerivAt_q2 {κ : ℝ} (hκ : κ < 0) (ω : ℝ) {h₄ h₅ : ℝ → ℝ → ℝ}
    (hc₄ : Continuous (Function.uncurry h₄)) (hc₅ : Continuous (Function.uncurry h₅))
    (ϕᵢ ϕₖ ϕₗ : ℝ) (hb₄ : ∃ C, ∀ τ, |h₄ (ϕᵢ + ω * τ) (ϕₗ + ω * τ)| ≤ C)
    (hb₅ : ∃ C, ∀ τ, |h₅ (ϕᵢ + ω * τ) (ϕₖ + ω * τ)| ≤ C) (t : ℝ) :
    HasDerivAt (fun τ ↦ q2 κ ω h₄ h₅ (ϕᵢ + ω * τ) (ϕₖ + ω * τ) (ϕₗ + ω * τ))
      (κ * q2 κ ω h₄ h₅ (ϕᵢ + ω * t) (ϕₖ + ω * t) (ϕₗ + ω * t) +
        q1 κ ω h₄ (ϕᵢ + ω * t) (ϕₗ + ω * t) * h₅ (ϕᵢ + ω * t) (ϕₖ + ω * t)) t :=
  hasDerivAt_q1_mul_kernel hκ ω hc₄ hc₅ ϕᵢ ϕₗ ϕᵢ ϕₖ hb₄ hb₅ t

/-- Along $\theta_r(\tau) = \phi_r + \omega \tau$, when $\kappa < 0$ and $h_4, h_6$ are jointly
continuous and bounded along the rays, $q^{(3)}$ solves
$\dot{q}^{(3)} = \kappa q^{(3)} + q^{(1)}(\theta_k, \theta_l) h_6(\theta_i, \theta_k)$. -/
theorem hasDerivAt_q3 {κ : ℝ} (hκ : κ < 0) (ω : ℝ) {h₄ h₆ : ℝ → ℝ → ℝ}
    (hc₄ : Continuous (Function.uncurry h₄)) (hc₆ : Continuous (Function.uncurry h₆))
    (ϕᵢ ϕₖ ϕₗ : ℝ) (hb₄ : ∃ C, ∀ τ, |h₄ (ϕₖ + ω * τ) (ϕₗ + ω * τ)| ≤ C)
    (hb₆ : ∃ C, ∀ τ, |h₆ (ϕᵢ + ω * τ) (ϕₖ + ω * τ)| ≤ C) (t : ℝ) :
    HasDerivAt (fun τ ↦ q3 κ ω h₄ h₆ (ϕᵢ + ω * τ) (ϕₖ + ω * τ) (ϕₗ + ω * τ))
      (κ * q3 κ ω h₄ h₆ (ϕᵢ + ω * t) (ϕₖ + ω * t) (ϕₗ + ω * t) +
        q1 κ ω h₄ (ϕₖ + ω * t) (ϕₗ + ω * t) * h₆ (ϕᵢ + ω * t) (ϕₖ + ω * t)) t :=
  hasDerivAt_q1_mul_kernel hκ ω hc₄ hc₆ ϕₖ ϕₗ ϕᵢ ϕₖ hb₄ hb₆ t

private lemma p1_deriv_alg (κ w₁ Q₁ H₄ : ℝ) :
    w₁ * (κ * Q₁ + H₄) = κ * (w₁ * Q₁) + w₁ * H₄ := by ring

/-- Along $\theta_j(\tau) = \phi_j + \omega \tau$, for $\kappa < 0$ and jointly continuous $h_4$
bounded along each ray $(\phi_i + \omega \tau, \phi_k + \omega \tau)$, $p_i^{(1)}$ solves
$\dot{p}_i^{(1)} = \kappa p_i^{(1)} + \sum_k w_{ik} h_4(\theta_i, \theta_k)$. -/
theorem hasDerivAt_p1 {N : ℕ} {κ : ℝ} (hκ : κ < 0) (ω : ℝ)
    (w : Matrix (Fin N) (Fin N) ℝ) {h₄ : ℝ → ℝ → ℝ}
    (hc₄ : Continuous (Function.uncurry h₄)) (ϕ : Fin N → ℝ) (i : Fin N)
    (hb₄ : ∀ k, ∃ C, ∀ τ, |h₄ (ϕ i + ω * τ) (ϕ k + ω * τ)| ≤ C) (t : ℝ) :
    HasDerivAt (fun τ ↦ p1 κ ω w h₄ (fun j ↦ ϕ j + ω * τ) i)
      (κ * p1 κ ω w h₄ (fun j ↦ ϕ j + ω * t) i +
        ∑ k : Fin N, w i k * h₄ (ϕ i + ω * t) (ϕ k + ω * t)) t := by
  refine (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
    (hasDerivAt_q1 hκ ω hc₄ (ϕ i) (ϕ k) (hb₄ k) t).const_mul (w i k)).congr_deriv ?_
  rw [p1_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ p1_deriv_alg κ _ _ _

private lemma p2_deriv_alg (κ w₁ w₂ w₃ Q₂ Q₃ Q₁i Q₁k H₅ H₆ : ℝ) :
    w₁ * w₂ * (κ * Q₂ + Q₁i * H₅) + w₁ * w₃ * (κ * Q₃ + Q₁k * H₆) =
      κ * (w₁ * w₂ * Q₂ + w₁ * w₃ * Q₃) + w₁ * (w₂ * Q₁i * H₅ + w₃ * Q₁k * H₆) := by ring

/-- Along $\theta_j(\tau) = \phi_j + \omega \tau$, for $\kappa < 0$ and jointly continuous
$h_4, h_5, h_6$ bounded along the rays, $p_i^{(2)}$ solves $\dot{p}_i^{(2)} = \kappa p_i^{(2)} +
\sum_k w_{ik}[p_i^{(1)} h_5(\theta_i, \theta_k) + p_k^{(1)} h_6(\theta_i, \theta_k)]$. -/
theorem hasDerivAt_p2 {N : ℕ} {κ : ℝ} (hκ : κ < 0) (ω : ℝ)
    (w : Matrix (Fin N) (Fin N) ℝ) {h₄ h₅ h₆ : ℝ → ℝ → ℝ}
    (hc₄ : Continuous (Function.uncurry h₄)) (hc₅ : Continuous (Function.uncurry h₅))
    (hc₆ : Continuous (Function.uncurry h₆)) (ϕ : Fin N → ℝ) (i : Fin N)
    (hb₄ : ∀ k l, ∃ C, ∀ τ, |h₄ (ϕ k + ω * τ) (ϕ l + ω * τ)| ≤ C)
    (hb₅ : ∀ k, ∃ C, ∀ τ, |h₅ (ϕ i + ω * τ) (ϕ k + ω * τ)| ≤ C)
    (hb₆ : ∀ k, ∃ C, ∀ τ, |h₆ (ϕ i + ω * τ) (ϕ k + ω * τ)| ≤ C) (t : ℝ) :
    HasDerivAt (fun τ ↦ p2 κ ω w h₄ h₅ h₆ (fun j ↦ ϕ j + ω * τ) i)
      (κ * p2 κ ω w h₄ h₅ h₆ (fun j ↦ ϕ j + ω * t) i +
        ∑ k : Fin N, w i k *
          (p1 κ ω w h₄ (fun j ↦ ϕ j + ω * t) i * h₅ (ϕ i + ω * t) (ϕ k + ω * t) +
            p1 κ ω w h₄ (fun j ↦ ϕ j + ω * t) k * h₆ (ϕ i + ω * t) (ϕ k + ω * t))) t := by
  refine (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
    HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
      ((hasDerivAt_q2 hκ ω hc₄ hc₅ (ϕ i) (ϕ k) (ϕ l) (hb₄ i l) (hb₅ k) t).const_mul
        (w i k * w i l)).add
      ((hasDerivAt_q3 hκ ω hc₄ hc₆ (ϕ i) (ϕ k) (ϕ l) (hb₄ k l) (hb₆ k) t).const_mul
        (w i k * w k l))).congr_deriv ?_
  rw [p2_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [p1_def, p1_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ p2_deriv_alg κ _ _ _ _ _ _ _ _ _

private lemma exists_bound_ray_of_diag_periodic {h : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry h))
    (hp : ∀ u v, h (u + 2 * Real.pi) (v + 2 * Real.pi) = h u v) (ω a b : ℝ) :
    ∃ C, ∀ τ, |h (a + ω * τ) (b + ω * τ)| ≤ C := by
  let T : ℝ := 2 * Real.pi
  let G : ℝ → ℝ := fun u ↦ h u (u + (b - a))
  have hG_cont : Continuous G :=
    hc.comp (continuous_id.prodMk (continuous_id.add continuous_const))
  have hG_per : Function.Periodic G T := fun u ↦ by
    dsimp only [G, T]; rw [add_right_comm u (2 * Real.pi) (b - a), hp]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont.continuousOn
  refine ⟨C, fun τ ↦ ?_⟩
  let x : ℝ := a + ω * τ; let y : ℝ := Int.fract (x / T) * T
  have hy : y ∈ Icc 0 T :=
    Ico_subset_Icc_self (Int.fract_div_mul_self_mem_Ico T x Real.two_pi_pos)
  have hxy : y + ⌊x / T⌋ • T = x := Int.fract_div_mul_self_add_zsmul_eq T x Real.two_pi_pos.ne'
  have hval : h (a + ω * τ) (b + ω * τ) = G y := by
    calc h (a + ω * τ) (b + ω * τ)
        = G x := by dsimp only [G, x]; rw [show a + ω * τ + (b - a) = b + ω * τ by ring]
      _ = G (y + ⌊x / T⌋ • T) := by rw [hxy]
      _ = G y := (hG_per.zsmul ⌊x / T⌋) y
  rw [hval, ← Real.norm_eq_abs]; exact hC y hy

/-- Along $\theta_j(\tau) = \phi_j + \omega \tau$, when $\kappa < 0$ and $h_4$ is jointly
continuous and diagonally $2\pi$-periodic, $p_i^{(1)}$ solves
$\dot{p}_i^{(1)} = \kappa p_i^{(1)} + \sum_k w_{ik} h_4(\theta_i, \theta_k)$. -/
theorem hasDerivAt_p1_of_periodic {N : ℕ} {κ : ℝ} (hκ : κ < 0) (ω : ℝ)
    (w : Matrix (Fin N) (Fin N) ℝ) {h₄ : ℝ → ℝ → ℝ}
    (hc₄ : Continuous (Function.uncurry h₄))
    (hp₄ : ∀ u v, h₄ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₄ u v)
    (ϕ : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun τ ↦ p1 κ ω w h₄ (fun j ↦ ϕ j + ω * τ) i)
      (κ * p1 κ ω w h₄ (fun j ↦ ϕ j + ω * t) i +
        ∑ k : Fin N, w i k * h₄ (ϕ i + ω * t) (ϕ k + ω * t)) t :=
  hasDerivAt_p1 hκ ω w hc₄ ϕ i
    (fun k ↦ exists_bound_ray_of_diag_periodic hc₄ hp₄ ω (ϕ i) (ϕ k)) t

/-- Along $\theta_j(\tau) = \phi_j + \omega \tau$, when $\kappa < 0$ and $h_4, h_5, h_6$ are
jointly continuous and diagonally $2\pi$-periodic, $p_i^{(2)}$ solves
$\dot{p}_i^{(2)} = \kappa p_i^{(2)} + \sum_k w_{ik}[p_i^{(1)} h_5(\theta_i, \theta_k) +
p_k^{(1)} h_6(\theta_i, \theta_k)]$. -/
theorem hasDerivAt_p2_of_periodic {N : ℕ} {κ : ℝ} (hκ : κ < 0) (ω : ℝ)
    (w : Matrix (Fin N) (Fin N) ℝ) {h₄ h₅ h₆ : ℝ → ℝ → ℝ}
    (hc₄ : Continuous (Function.uncurry h₄)) (hc₅ : Continuous (Function.uncurry h₅))
    (hc₆ : Continuous (Function.uncurry h₆))
    (hp₄ : ∀ u v, h₄ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₄ u v)
    (hp₅ : ∀ u v, h₅ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₅ u v)
    (hp₆ : ∀ u v, h₆ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₆ u v)
    (ϕ : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun τ ↦ p2 κ ω w h₄ h₅ h₆ (fun j ↦ ϕ j + ω * τ) i)
      (κ * p2 κ ω w h₄ h₅ h₆ (fun j ↦ ϕ j + ω * t) i +
        ∑ k : Fin N, w i k *
          (p1 κ ω w h₄ (fun j ↦ ϕ j + ω * t) i * h₅ (ϕ i + ω * t) (ϕ k + ω * t) +
            p1 κ ω w h₄ (fun j ↦ ϕ j + ω * t) k * h₆ (ϕ i + ω * t) (ϕ k + ω * t))) t :=
  hasDerivAt_p2 hκ ω w hc₄ hc₅ hc₆ ϕ i
    (fun k l ↦ exists_bound_ray_of_diag_periodic hc₄ hp₄ ω (ϕ k) (ϕ l))
    (fun k ↦ exists_bound_ray_of_diag_periodic hc₅ hp₅ ω (ϕ i) (ϕ k))
    (fun k ↦ exists_bound_ray_of_diag_periodic hc₆ hp₆ ω (ϕ i) (ϕ k)) t

end SlavedIsostable

/-! ### Higher-order phase reduction and rotating-frame period averaging -/

section HigherOrderReduction

/-- Unaveraged $O(\varepsilon)$ phase interaction $\overline{h}_1 = h_1$. -/
def hbar1 (h₁ : ℝ → ℝ → ℝ) (θᵢ θⱼ : ℝ) : ℝ := h₁ θᵢ θⱼ
/-- Unaveraged $O(\varepsilon^2)$ interaction $\overline{h}_2(\theta_i, \theta_j, \theta_k)$. -/
noncomputable def hbar2 (κ ω : ℝ) (h₂ h₄ : ℝ → ℝ → ℝ) (θᵢ θⱼ θₖ : ℝ) : ℝ :=
  q1 κ ω h₄ θᵢ θₖ * h₂ θᵢ θⱼ
/-- Unaveraged $O(\varepsilon^2)$ interaction $\overline{h}_3(\theta_i, \theta_j, \theta_k)$. -/
noncomputable def hbar3 (κ ω : ℝ) (h₃ h₄ : ℝ → ℝ → ℝ) (θᵢ θⱼ θₖ : ℝ) : ℝ :=
  q1 κ ω h₄ θⱼ θₖ * h₃ θᵢ θⱼ
/-- Unaveraged $O(\varepsilon^3)$ interaction $\overline{h}_4$. -/
noncomputable def hbar4 (κ ω : ℝ) (h₂ h₄ h₅ h₇ : ℝ → ℝ → ℝ) (θᵢ θⱼ θₖ θₗ : ℝ) : ℝ :=
  q2 κ ω h₄ h₅ θᵢ θₖ θₗ * h₂ θᵢ θⱼ + q1 κ ω h₄ θᵢ θₖ * q1 κ ω h₄ θᵢ θₗ * h₇ θᵢ θⱼ
/-- Unaveraged $O(\varepsilon^3)$ interaction $\overline{h}_5$. -/
noncomputable def hbar5 (κ ω : ℝ) (h₂ h₄ h₆ : ℝ → ℝ → ℝ) (θᵢ θⱼ θₖ θₗ : ℝ) : ℝ :=
  q3 κ ω h₄ h₆ θᵢ θₖ θₗ * h₂ θᵢ θⱼ
/-- Unaveraged $O(\varepsilon^3)$ interaction $\overline{h}_6$. -/
noncomputable def hbar6 (κ ω : ℝ) (h₃ h₄ h₅ h₈ : ℝ → ℝ → ℝ) (θᵢ θⱼ θₖ θₗ : ℝ) : ℝ :=
  q2 κ ω h₄ h₅ θⱼ θₖ θₗ * h₃ θᵢ θⱼ + q1 κ ω h₄ θⱼ θₖ * q1 κ ω h₄ θⱼ θₗ * h₈ θᵢ θⱼ
/-- Unaveraged $O(\varepsilon^3)$ interaction $\overline{h}_7$. -/
noncomputable def hbar7 (κ ω : ℝ) (h₃ h₄ h₆ : ℝ → ℝ → ℝ) (θᵢ θⱼ θₖ θₗ : ℝ) : ℝ :=
  q3 κ ω h₄ h₆ θⱼ θₖ θₗ * h₃ θᵢ θⱼ
/-- Unaveraged $O(\varepsilon^3)$ interaction $\overline{h}_8$. -/
noncomputable def hbar8 (κ ω : ℝ) (h₄ h₉ : ℝ → ℝ → ℝ) (θᵢ θⱼ θₖ θₗ : ℝ) : ℝ :=
  q1 κ ω h₄ θᵢ θₖ * q1 κ ω h₄ θⱼ θₗ * h₉ θᵢ θⱼ

theorem hbar1_def (h₁ : ℝ → ℝ → ℝ) (θᵢ θⱼ : ℝ) : hbar1 h₁ θᵢ θⱼ = h₁ θᵢ θⱼ := rfl
theorem hbar2_def (κ ω : ℝ) (h₂ h₄ : ℝ → ℝ → ℝ) (θᵢ θⱼ θₖ : ℝ) :
    hbar2 κ ω h₂ h₄ θᵢ θⱼ θₖ = q1 κ ω h₄ θᵢ θₖ * h₂ θᵢ θⱼ := rfl
theorem hbar3_def (κ ω : ℝ) (h₃ h₄ : ℝ → ℝ → ℝ) (θᵢ θⱼ θₖ : ℝ) :
    hbar3 κ ω h₃ h₄ θᵢ θⱼ θₖ = q1 κ ω h₄ θⱼ θₖ * h₃ θᵢ θⱼ := rfl
theorem hbar4_def (κ ω : ℝ) (h₂ h₄ h₅ h₇ : ℝ → ℝ → ℝ) (θᵢ θⱼ θₖ θₗ : ℝ) :
    hbar4 κ ω h₂ h₄ h₅ h₇ θᵢ θⱼ θₖ θₗ =
      q2 κ ω h₄ h₅ θᵢ θₖ θₗ * h₂ θᵢ θⱼ + q1 κ ω h₄ θᵢ θₖ * q1 κ ω h₄ θᵢ θₗ * h₇ θᵢ θⱼ := rfl
theorem hbar5_def (κ ω : ℝ) (h₂ h₄ h₆ : ℝ → ℝ → ℝ) (θᵢ θⱼ θₖ θₗ : ℝ) :
    hbar5 κ ω h₂ h₄ h₆ θᵢ θⱼ θₖ θₗ = q3 κ ω h₄ h₆ θᵢ θₖ θₗ * h₂ θᵢ θⱼ := rfl
theorem hbar6_def (κ ω : ℝ) (h₃ h₄ h₅ h₈ : ℝ → ℝ → ℝ) (θᵢ θⱼ θₖ θₗ : ℝ) :
    hbar6 κ ω h₃ h₄ h₅ h₈ θᵢ θⱼ θₖ θₗ =
      q2 κ ω h₄ h₅ θⱼ θₖ θₗ * h₃ θᵢ θⱼ + q1 κ ω h₄ θⱼ θₖ * q1 κ ω h₄ θⱼ θₗ * h₈ θᵢ θⱼ := rfl
theorem hbar7_def (κ ω : ℝ) (h₃ h₄ h₆ : ℝ → ℝ → ℝ) (θᵢ θⱼ θₖ θₗ : ℝ) :
    hbar7 κ ω h₃ h₄ h₆ θᵢ θⱼ θₖ θₗ = q3 κ ω h₄ h₆ θⱼ θₖ θₗ * h₃ θᵢ θⱼ := rfl
theorem hbar8_def (κ ω : ℝ) (h₄ h₉ : ℝ → ℝ → ℝ) (θᵢ θⱼ θₖ θₗ : ℝ) :
    hbar8 κ ω h₄ h₉ θᵢ θⱼ θₖ θₗ = q1 κ ω h₄ θᵢ θₖ * q1 κ ω h₄ θⱼ θₗ * h₉ θᵢ θⱼ := rfl

/-- Unaveraged third-order phase-reduced network vector field retaining pairwise ($O(\varepsilon)$),
three-body ($O(\varepsilon^2)$), and four-body ($O(\varepsilon^3)$) interactions. -/
def unaveragedHigherOrderPhaseRHS {N : ℕ} (ω ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (hb₁ : ℝ → ℝ → ℝ) (hb₂ hb₃ : ℝ → ℝ → ℝ → ℝ)
    (hb₄ hb₅ hb₆ hb₇ hb₈ : ℝ → ℝ → ℝ → ℝ → ℝ) (θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ω + ε * ∑ j : Fin N, w i j * hb₁ (θ i) (θ j) +
  ε ^ 2 * ∑ j : Fin N, ∑ k : Fin N,
    (w i j * w i k * hb₂ (θ i) (θ j) (θ k) + w i j * w j k * hb₃ (θ i) (θ j) (θ k)) +
  ε ^ 3 * ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
    (w i j * w i k * w i l * hb₄ (θ i) (θ j) (θ k) (θ l) +
      w i j * w i k * w k l * hb₅ (θ i) (θ j) (θ k) (θ l) +
      w i j * w j k * w j l * hb₆ (θ i) (θ j) (θ k) (θ l) +
      w i j * w j k * w k l * hb₇ (θ i) (θ j) (θ k) (θ l) +
      w i j * w i k * w j l * hb₈ (θ i) (θ j) (θ k) (θ l))

theorem unaveragedHigherOrderPhaseRHS_def {N : ℕ} (ω ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (hb₁ : ℝ → ℝ → ℝ) (hb₂ hb₃ : ℝ → ℝ → ℝ → ℝ)
    (hb₄ hb₅ hb₆ hb₇ hb₈ : ℝ → ℝ → ℝ → ℝ → ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    unaveragedHigherOrderPhaseRHS ω ε w hb₁ hb₂ hb₃ hb₄ hb₅ hb₆ hb₇ hb₈ θ i =
      ω + ε * ∑ j : Fin N, w i j * hb₁ (θ i) (θ j) +
      ε ^ 2 * ∑ j : Fin N, ∑ k : Fin N,
        (w i j * w i k * hb₂ (θ i) (θ j) (θ k) + w i j * w j k * hb₃ (θ i) (θ j) (θ k)) +
      ε ^ 3 * ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (w i j * w i k * w i l * hb₄ (θ i) (θ j) (θ k) (θ l) +
          w i j * w i k * w k l * hb₅ (θ i) (θ j) (θ k) (θ l) +
          w i j * w j k * w j l * hb₆ (θ i) (θ j) (θ k) (θ l) +
          w i j * w j k * w k l * hb₇ (θ i) (θ j) (θ k) (θ l) +
          w i j * w i k * w j l * hb₈ (θ i) (θ j) (θ k) (θ l)) := rfl

/-- Exact algebraic reduction of the quadratic-in-isostable phase equation upon substituting
$\psi_r = \varepsilon p_r^{(1)} + \varepsilon^2 p_r^{(2)}$, recovering
`unaveragedHigherOrderPhaseRHS` up to $O(\varepsilon^3)$ plus explicit $O(\varepsilon^4)$ and
$O(\varepsilon^5)$ remainders. -/
theorem slaved_phase_expansion_eq {N : ℕ} (κ ω ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ : ℝ → ℝ → ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    let P₁ := p1 κ ω w h₄ θ
    let P₂ := p2 κ ω w h₄ h₅ h₆ θ
    let ψ : Fin N → ℝ := fun r ↦ ε * P₁ r + ε ^ 2 * P₂ r
    ω + ε * ∑ j : Fin N, w i j *
        (h₁ (θ i) (θ j) + ψ i * h₂ (θ i) (θ j) + ψ j * h₃ (θ i) (θ j) +
          ψ i ^ 2 * h₇ (θ i) (θ j) + ψ j ^ 2 * h₈ (θ i) (θ j) + ψ i * ψ j * h₉ (θ i) (θ j)) =
      unaveragedHigherOrderPhaseRHS ω ε w (hbar1 h₁) (hbar2 κ ω h₂ h₄) (hbar3 κ ω h₃ h₄)
        (hbar4 κ ω h₂ h₄ h₅ h₇) (hbar5 κ ω h₂ h₄ h₆)
        (hbar6 κ ω h₃ h₄ h₅ h₈) (hbar7 κ ω h₃ h₄ h₆) (hbar8 κ ω h₄ h₉) θ i +
      ε ^ 4 * ∑ j : Fin N, w i j *
        (2 * P₁ i * P₂ i * h₇ (θ i) (θ j) + 2 * P₁ j * P₂ j * h₈ (θ i) (θ j) +
          (P₁ i * P₂ j + P₂ i * P₁ j) * h₉ (θ i) (θ j)) +
      ε ^ 5 * ∑ j : Fin N, w i j *
        (P₂ i ^ 2 * h₇ (θ i) (θ j) + P₂ j ^ 2 * h₈ (θ i) (θ j) + P₂ i * P₂ j * h₉ (θ i) (θ j)) := by
  intro P₁ P₂ ψ
  have hpair (r s : Fin N) (c : ℝ) : P₁ r * P₁ s * c =
      ∑ k : Fin N, ∑ l : Fin N, w r k * w s l * (q1 κ ω h₄ (θ r) (θ k) *
        q1 κ ω h₄ (θ s) (θ l) * c) := by
    dsimp only [P₁]; rw [p1_def, p1_def, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hexp : ∑ j : Fin N, w i j *
      (h₁ (θ i) (θ j) + ψ i * h₂ (θ i) (θ j) + ψ j * h₃ (θ i) (θ j) +
        ψ i ^ 2 * h₇ (θ i) (θ j) + ψ j ^ 2 * h₈ (θ i) (θ j) + ψ i * ψ j * h₉ (θ i) (θ j)) =
      (∑ j : Fin N, w i j * hbar1 h₁ (θ i) (θ j)) +
      ε * (∑ j : Fin N, w i j * (P₁ i * h₂ (θ i) (θ j) + P₁ j * h₃ (θ i) (θ j))) +
      ε ^ 2 * (∑ j : Fin N, w i j * (P₂ i * h₂ (θ i) (θ j) + P₂ j * h₃ (θ i) (θ j) +
        P₁ i ^ 2 * h₇ (θ i) (θ j) + P₁ j ^ 2 * h₈ (θ i) (θ j) + P₁ i * P₁ j * h₉ (θ i) (θ j))) +
      ε ^ 3 * (∑ j : Fin N, w i j * (2 * P₁ i * P₂ i * h₇ (θ i) (θ j) +
        2 * P₁ j * P₂ j * h₈ (θ i) (θ j) + (P₁ i * P₂ j + P₂ i * P₁ j) * h₉ (θ i) (θ j))) +
      ε ^ 4 * (∑ j : Fin N, w i j * (P₂ i ^ 2 * h₇ (θ i) (θ j) + P₂ j ^ 2 * h₈ (θ i) (θ j) +
        P₂ i * P₂ j * h₉ (θ i) (θ j))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [ψ, hbar1]; ring
  have hlin (j : Fin N) : w i j * (P₁ i * h₂ (θ i) (θ j) + P₁ j * h₃ (θ i) (θ j)) =
      ∑ k : Fin N, (w i j * w i k * hbar2 κ ω h₂ h₄ (θ i) (θ j) (θ k) +
        w i j * w j k * hbar3 κ ω h₃ h₄ (θ i) (θ j) (θ k)) := by
    dsimp only [P₁]; rw [p1_def, p1_def, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [hbar2, hbar3]; ring
  have hcub (j : Fin N) : w i j * (P₂ i * h₂ (θ i) (θ j) + P₂ j * h₃ (θ i) (θ j) +
      P₁ i ^ 2 * h₇ (θ i) (θ j) + P₁ j ^ 2 * h₈ (θ i) (θ j) + P₁ i * P₁ j * h₉ (θ i) (θ j)) =
      ∑ k : Fin N, ∑ l : Fin N,
        (w i j * w i k * w i l * hbar4 κ ω h₂ h₄ h₅ h₇ (θ i) (θ j) (θ k) (θ l) +
          w i j * w i k * w k l * hbar5 κ ω h₂ h₄ h₆ (θ i) (θ j) (θ k) (θ l) +
          w i j * w j k * w j l * hbar6 κ ω h₃ h₄ h₅ h₈ (θ i) (θ j) (θ k) (θ l) +
          w i j * w j k * w k l * hbar7 κ ω h₃ h₄ h₆ (θ i) (θ j) (θ k) (θ l) +
          w i j * w i k * w j l * hbar8 κ ω h₄ h₉ (θ i) (θ j) (θ k) (θ l)) := by
    rw [sq (P₁ i), sq (P₁ j), hpair i i, hpair j j, hpair i j]; dsimp only [P₂]
    rw [p2_def, p2_def]; simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [hbar4, hbar5, hbar6, hbar7, hbar8]; ring
  rw [hexp, Finset.sum_congr rfl fun j _ ↦ hlin j, Finset.sum_congr rfl fun j _ ↦ hcub j,
    unaveragedHigherOrderPhaseRHS_def]; ring

/-- First-order averaged interaction $\overline{H}_1(\chi)$. -/
noncomputable def Hbar1 (h₁ : ℝ → ℝ → ℝ) (χ : ℝ) : ℝ := phaseAverage fun u ↦ hbar1 h₁ u (u + χ)
/-- Second-order averaged interaction $\overline{H}_2(\chi, \eta)$. -/
noncomputable def Hbar2 (κ ω : ℝ) (h₂ h₄ : ℝ → ℝ → ℝ) (χ η : ℝ) : ℝ :=
  phaseAverage fun u ↦ hbar2 κ ω h₂ h₄ u (u + χ) (u + η)
/-- Second-order averaged interaction $\overline{H}_3(\chi, \eta)$. -/
noncomputable def Hbar3 (κ ω : ℝ) (h₃ h₄ : ℝ → ℝ → ℝ) (χ η : ℝ) : ℝ :=
  phaseAverage fun u ↦ hbar3 κ ω h₃ h₄ u (u + χ) (u + η)
/-- Third-order averaged interaction $\overline{H}_4(\chi, \eta, \zeta)$. -/
noncomputable def Hbar4 (κ ω : ℝ) (h₂ h₄ h₅ h₇ : ℝ → ℝ → ℝ) (χ η ζ : ℝ) : ℝ :=
  phaseAverage fun u ↦ hbar4 κ ω h₂ h₄ h₅ h₇ u (u + χ) (u + η) (u + ζ)
/-- Third-order averaged interaction $\overline{H}_5(\chi, \eta, \zeta)$. -/
noncomputable def Hbar5 (κ ω : ℝ) (h₂ h₄ h₆ : ℝ → ℝ → ℝ) (χ η ζ : ℝ) : ℝ :=
  phaseAverage fun u ↦ hbar5 κ ω h₂ h₄ h₆ u (u + χ) (u + η) (u + ζ)
/-- Third-order averaged interaction $\overline{H}_6(\chi, \eta, \zeta)$. -/
noncomputable def Hbar6 (κ ω : ℝ) (h₃ h₄ h₅ h₈ : ℝ → ℝ → ℝ) (χ η ζ : ℝ) : ℝ :=
  phaseAverage fun u ↦ hbar6 κ ω h₃ h₄ h₅ h₈ u (u + χ) (u + η) (u + ζ)
/-- Third-order averaged interaction $\overline{H}_7(\chi, \eta, \zeta)$. -/
noncomputable def Hbar7 (κ ω : ℝ) (h₃ h₄ h₆ : ℝ → ℝ → ℝ) (χ η ζ : ℝ) : ℝ :=
  phaseAverage fun u ↦ hbar7 κ ω h₃ h₄ h₆ u (u + χ) (u + η) (u + ζ)
/-- Third-order averaged interaction $\overline{H}_8(\chi, \eta, \zeta)$. -/
noncomputable def Hbar8 (κ ω : ℝ) (h₄ h₉ : ℝ → ℝ → ℝ) (χ η ζ : ℝ) : ℝ :=
  phaseAverage fun u ↦ hbar8 κ ω h₄ h₉ u (u + χ) (u + η) (u + ζ)

theorem Hbar1_def (h₁ : ℝ → ℝ → ℝ) (χ : ℝ) :
    Hbar1 h₁ χ = phaseAverage fun u ↦ hbar1 h₁ u (u + χ) := rfl
theorem Hbar2_def (κ ω : ℝ) (h₂ h₄ : ℝ → ℝ → ℝ) (χ η : ℝ) :
    Hbar2 κ ω h₂ h₄ χ η = phaseAverage fun u ↦ hbar2 κ ω h₂ h₄ u (u + χ) (u + η) := rfl
theorem Hbar3_def (κ ω : ℝ) (h₃ h₄ : ℝ → ℝ → ℝ) (χ η : ℝ) :
    Hbar3 κ ω h₃ h₄ χ η = phaseAverage fun u ↦ hbar3 κ ω h₃ h₄ u (u + χ) (u + η) := rfl
theorem Hbar4_def (κ ω : ℝ) (h₂ h₄ h₅ h₇ : ℝ → ℝ → ℝ) (χ η ζ : ℝ) :
    Hbar4 κ ω h₂ h₄ h₅ h₇ χ η ζ =
      phaseAverage fun u ↦ hbar4 κ ω h₂ h₄ h₅ h₇ u (u + χ) (u + η) (u + ζ) := rfl
theorem Hbar5_def (κ ω : ℝ) (h₂ h₄ h₆ : ℝ → ℝ → ℝ) (χ η ζ : ℝ) :
    Hbar5 κ ω h₂ h₄ h₆ χ η ζ =
      phaseAverage fun u ↦ hbar5 κ ω h₂ h₄ h₆ u (u + χ) (u + η) (u + ζ) := rfl
theorem Hbar6_def (κ ω : ℝ) (h₃ h₄ h₅ h₈ : ℝ → ℝ → ℝ) (χ η ζ : ℝ) :
    Hbar6 κ ω h₃ h₄ h₅ h₈ χ η ζ =
      phaseAverage fun u ↦ hbar6 κ ω h₃ h₄ h₅ h₈ u (u + χ) (u + η) (u + ζ) := rfl
theorem Hbar7_def (κ ω : ℝ) (h₃ h₄ h₆ : ℝ → ℝ → ℝ) (χ η ζ : ℝ) :
    Hbar7 κ ω h₃ h₄ h₆ χ η ζ =
      phaseAverage fun u ↦ hbar7 κ ω h₃ h₄ h₆ u (u + χ) (u + η) (u + ζ) := rfl
theorem Hbar8_def (κ ω : ℝ) (h₄ h₉ : ℝ → ℝ → ℝ) (χ η ζ : ℝ) :
    Hbar8 κ ω h₄ h₉ χ η ζ =
      phaseAverage fun u ↦ hbar8 κ ω h₄ h₉ u (u + χ) (u + η) (u + ζ) := rfl

/-- Averaged third-order phase-reduced network vector field with pairwise ($O(\varepsilon)$),
three-body ($O(\varepsilon^2)$), and four-body ($O(\varepsilon^3)$) interactions. -/
def higherOrderPhaseRHS {N : ℕ} (ω ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ : ℝ → ℝ) (H₂ H₃ : ℝ → ℝ → ℝ) (H₄ H₅ H₆ H₇ H₈ : ℝ → ℝ → ℝ → ℝ)
    (θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ω + ε * ∑ j : Fin N, w i j * H₁ (θ j - θ i) +
  ε ^ 2 * ∑ j : Fin N, ∑ k : Fin N,
    (w i j * w i k * H₂ (θ j - θ i) (θ k - θ i) + w i j * w j k * H₃ (θ j - θ i) (θ k - θ i)) +
  ε ^ 3 * ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
    (w i j * w i k * w i l * H₄ (θ j - θ i) (θ k - θ i) (θ l - θ i) +
      w i j * w i k * w k l * H₅ (θ j - θ i) (θ k - θ i) (θ l - θ i) +
      w i j * w j k * w j l * H₆ (θ j - θ i) (θ k - θ i) (θ l - θ i) +
      w i j * w j k * w k l * H₇ (θ j - θ i) (θ k - θ i) (θ l - θ i) +
      w i j * w i k * w j l * H₈ (θ j - θ i) (θ k - θ i) (θ l - θ i))

theorem higherOrderPhaseRHS_def {N : ℕ} (ω ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ : ℝ → ℝ) (H₂ H₃ : ℝ → ℝ → ℝ) (H₄ H₅ H₆ H₇ H₈ : ℝ → ℝ → ℝ → ℝ)
    (θ : Fin N → ℝ) (i : Fin N) :
    higherOrderPhaseRHS ω ε w H₁ H₂ H₃ H₄ H₅ H₆ H₇ H₈ θ i =
      ω + ε * ∑ j : Fin N, w i j * H₁ (θ j - θ i) +
      ε ^ 2 * ∑ j : Fin N, ∑ k : Fin N,
        (w i j * w i k * H₂ (θ j - θ i) (θ k - θ i) +
          w i j * w j k * H₃ (θ j - θ i) (θ k - θ i)) +
      ε ^ 3 * ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (w i j * w i k * w i l * H₄ (θ j - θ i) (θ k - θ i) (θ l - θ i) +
          w i j * w i k * w k l * H₅ (θ j - θ i) (θ k - θ i) (θ l - θ i) +
          w i j * w j k * w j l * H₆ (θ j - θ i) (θ k - θ i) (θ l - θ i) +
          w i j * w j k * w k l * H₇ (θ j - θ i) (θ k - θ i) (θ l - θ i) +
          w i j * w i k * w j l * H₈ (θ j - θ i) (θ k - θ i) (θ l - θ i)) := rfl

/-- Uniform phase translation leaves `higherOrderPhaseRHS` invariant. -/
@[simp]
theorem higherOrderPhaseRHS_add_const {N : ℕ} (ω ε : ℝ) (w : Matrix (Fin N) (Fin N) ℝ)
    (H₁ : ℝ → ℝ) (H₂ H₃ : ℝ → ℝ → ℝ) (H₄ H₅ H₆ H₇ H₈ : ℝ → ℝ → ℝ → ℝ)
    (θ : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    higherOrderPhaseRHS ω ε w H₁ H₂ H₃ H₄ H₅ H₆ H₇ H₈ (fun j ↦ θ j + c) i =
      higherOrderPhaseRHS ω ε w H₁ H₂ H₃ H₄ H₅ H₆ H₇ H₈ θ i := by
  simp only [higherOrderPhaseRHS_def, add_sub_add_right_eq_sub]

private lemma q1_diag_periodic {κ ω : ℝ} {h₄ : ℝ → ℝ → ℝ}
    (hp₄ : ∀ u v, h₄ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₄ u v) (u v : ℝ) :
    q1 κ ω h₄ (u + 2 * Real.pi) (v + 2 * Real.pi) = q1 κ ω h₄ u v := by
  rw [q1_def, q1_def]; congr 1; funext s; rw [add_sub_right_comm u, add_sub_right_comm v, hp₄]

private lemma q2_diag_periodic {κ ω : ℝ} {h₄ h₅ : ℝ → ℝ → ℝ}
    (hp₄ : ∀ u v, h₄ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₄ u v)
    (hp₅ : ∀ u v, h₅ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₅ u v) (u v z : ℝ) :
    q2 κ ω h₄ h₅ (u + 2 * Real.pi) (v + 2 * Real.pi) (z + 2 * Real.pi) = q2 κ ω h₄ h₅ u v z := by
  rw [q2_def, q2_def]; congr 1; funext s
  rw [add_sub_right_comm u, add_sub_right_comm v, add_sub_right_comm z,
    q1_diag_periodic hp₄, hp₅]

private lemma q3_diag_periodic {κ ω : ℝ} {h₄ h₆ : ℝ → ℝ → ℝ}
    (hp₄ : ∀ u v, h₄ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₄ u v)
    (hp₆ : ∀ u v, h₆ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₆ u v) (u v z : ℝ) :
    q3 κ ω h₄ h₆ (u + 2 * Real.pi) (v + 2 * Real.pi) (z + 2 * Real.pi) = q3 κ ω h₄ h₆ u v z := by
  rw [q3_def, q3_def]; congr 1; funext s
  rw [add_sub_right_comm u, add_sub_right_comm v, add_sub_right_comm z,
    q1_diag_periodic hp₄, hp₆]

private lemma periodAverage_rot3 {T ω : ℝ} (hω : 0 < ω) (hT : T = 2 * Real.pi / ω)
    {g : ℝ → ℝ → ℝ → ℝ}
    (hg : ∀ u v z, g (u + 2 * Real.pi) (v + 2 * Real.pi) (z + 2 * Real.pi) = g u v z)
    (ϕ₁ ϕ₂ ϕ₃ : ℝ) :
    periodAverage T (fun t ↦ g (ω * t + ϕ₁) (ω * t + ϕ₂) (ω * t + ϕ₃)) =
      phaseAverage (fun u ↦ g u (u + (ϕ₂ - ϕ₁)) (u + (ϕ₃ - ϕ₁))) := by
  let G : ℝ → ℝ := fun u ↦ g u (u + (ϕ₂ - ϕ₁)) (u + (ϕ₃ - ϕ₁))
  have hper : Function.Periodic G (2 * Real.pi) := fun u ↦ by
    dsimp only [G]; rw [add_right_comm u (2 * Real.pi), add_right_comm u (2 * Real.pi), hg]
  have hadd (a b c : ℝ) : a + b + (c - b) = a + c := by ring
  rw [show (fun t ↦ g (ω * t + ϕ₁) (ω * t + ϕ₂) (ω * t + ϕ₃)) = fun t ↦ G (ω * t + ϕ₁) from
      funext fun t ↦ by dsimp only [G]; rw [hadd, hadd],
    periodAverage_comp_mul_eq_phaseAverage hω hT (fun u ↦ G (u + ϕ₁)), hper.phaseAverage_add_right]

private lemma periodAverage_rot4 {T ω : ℝ} (hω : 0 < ω) (hT : T = 2 * Real.pi / ω)
    {g : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hg : ∀ u v z r,
      g (u + 2 * Real.pi) (v + 2 * Real.pi) (z + 2 * Real.pi) (r + 2 * Real.pi) = g u v z r)
    (ϕ₁ ϕ₂ ϕ₃ ϕ₄ : ℝ) :
    periodAverage T (fun t ↦ g (ω * t + ϕ₁) (ω * t + ϕ₂) (ω * t + ϕ₃) (ω * t + ϕ₄)) =
      phaseAverage (fun u ↦ g u (u + (ϕ₂ - ϕ₁)) (u + (ϕ₃ - ϕ₁)) (u + (ϕ₄ - ϕ₁))) := by
  let G : ℝ → ℝ := fun u ↦ g u (u + (ϕ₂ - ϕ₁)) (u + (ϕ₃ - ϕ₁)) (u + (ϕ₄ - ϕ₁))
  have hper : Function.Periodic G (2 * Real.pi) := fun u ↦ by
    dsimp only [G]; rw [add_right_comm u (2 * Real.pi) (ϕ₂ - ϕ₁),
      add_right_comm u (2 * Real.pi) (ϕ₃ - ϕ₁), add_right_comm u (2 * Real.pi) (ϕ₄ - ϕ₁), hg]
  have hadd (a b c : ℝ) : a + b + (c - b) = a + c := by ring
  rw [show (fun t ↦ g (ω * t + ϕ₁) (ω * t + ϕ₂) (ω * t + ϕ₃) (ω * t + ϕ₄)) =
        fun t ↦ G (ω * t + ϕ₁) from funext fun t ↦ by dsimp only [G]; rw [hadd, hadd, hadd],
    periodAverage_comp_mul_eq_phaseAverage hω hT (fun u ↦ G (u + ϕ₁)), hper.phaseAverage_add_right]

private lemma periodAverage_lin5 {T c₁ c₂ c₃ c₄ c₅ : ℝ} {f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ}
    (h₁ : IntervalIntegrable f₁ volume 0 T) (h₂ : IntervalIntegrable f₂ volume 0 T)
    (h₃ : IntervalIntegrable f₃ volume 0 T) (h₄ : IntervalIntegrable f₄ volume 0 T)
    (h₅ : IntervalIntegrable f₅ volume 0 T) :
    periodAverage T (fun t ↦ c₁ * f₁ t + c₂ * f₂ t + c₃ * f₃ t + c₄ * f₄ t + c₅ * f₅ t) =
      c₁ * periodAverage T f₁ + c₂ * periodAverage T f₂ + c₃ * periodAverage T f₃ +
        c₄ * periodAverage T f₄ + c₅ * periodAverage T f₅ := by
  have i1 := h₁.const_mul c₁; have i2 := h₂.const_mul c₂; have i3 := h₃.const_mul c₃
  have i4 := h₄.const_mul c₄; have i5 := h₅.const_mul c₅
  rw [periodAverage_add (((i1.add i2).add i3).add i4) i5,
    periodAverage_add ((i1.add i2).add i3) i4, periodAverage_add (i1.add i2) i3,
    periodAverage_add i1 i2, periodAverage_smul, periodAverage_smul, periodAverage_smul,
    periodAverage_smul, periodAverage_smul]

private lemma intervalIntegrable_fin_sum {N : ℕ} {T : ℝ} {f : Fin N → ℝ → ℝ}
    (hf : ∀ j, IntervalIntegrable (f j) volume 0 T) :
    IntervalIntegrable (fun t ↦ ∑ j : Fin N, f j t) volume 0 T := by
  rw [show (fun t ↦ ∑ j : Fin N, f j t) = ∑ j : Fin N, f j from
    funext fun t ↦ (Finset.sum_apply t Finset.univ f).symm]
  exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hf j

/-- Rotating-frame first-order period averaging for the third-order phase reduction: for
$\omega > 0$, $T = 2\pi / \omega$, and diagonally $2\pi$-periodic interaction kernels
$h_1, \ldots, h_9$, averaging `unaveragedHigherOrderPhaseRHS` along
$\theta_m(t) = \omega t + \phi_m$ yields `higherOrderPhaseRHS` with `Hbar1`..`Hbar8`. -/
theorem periodAverage_unaveragedHigherOrderPhaseRHS {T κ ω ε : ℝ} {N : ℕ}
    (hω : 0 < ω) (hT : T = 2 * Real.pi / ω) (w : Matrix (Fin N) (Fin N) ℝ)
    {h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ : ℝ → ℝ → ℝ}
    (hp₁ : ∀ u v, h₁ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₁ u v)
    (hp₂ : ∀ u v, h₂ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₂ u v)
    (hp₃ : ∀ u v, h₃ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₃ u v)
    (hp₄ : ∀ u v, h₄ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₄ u v)
    (hp₅ : ∀ u v, h₅ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₅ u v)
    (hp₆ : ∀ u v, h₆ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₆ u v)
    (hp₇ : ∀ u v, h₇ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₇ u v)
    (hp₈ : ∀ u v, h₈ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₈ u v)
    (hp₉ : ∀ u v, h₉ (u + 2 * Real.pi) (v + 2 * Real.pi) = h₉ u v)
    (ϕ : Fin N → ℝ) (i : Fin N)
    (hi₁ : ∀ j, IntervalIntegrable (fun t ↦ hbar1 h₁ (ω * t + ϕ i) (ω * t + ϕ j)) volume 0 T)
    (hi₂ : ∀ j k, IntervalIntegrable
      (fun t ↦ hbar2 κ ω h₂ h₄ (ω * t + ϕ i) (ω * t + ϕ j) (ω * t + ϕ k)) volume 0 T)
    (hi₃ : ∀ j k, IntervalIntegrable
      (fun t ↦ hbar3 κ ω h₃ h₄ (ω * t + ϕ i) (ω * t + ϕ j) (ω * t + ϕ k)) volume 0 T)
    (hi₄ : ∀ j k l, IntervalIntegrable
      (fun t ↦ hbar4 κ ω h₂ h₄ h₅ h₇ (ω * t + ϕ i) (ω * t + ϕ j) (ω * t + ϕ k) (ω * t + ϕ l))
      volume 0 T)
    (hi₅ : ∀ j k l, IntervalIntegrable
      (fun t ↦ hbar5 κ ω h₂ h₄ h₆ (ω * t + ϕ i) (ω * t + ϕ j) (ω * t + ϕ k) (ω * t + ϕ l))
      volume 0 T)
    (hi₆ : ∀ j k l, IntervalIntegrable
      (fun t ↦ hbar6 κ ω h₃ h₄ h₅ h₈ (ω * t + ϕ i) (ω * t + ϕ j) (ω * t + ϕ k) (ω * t + ϕ l))
      volume 0 T)
    (hi₇ : ∀ j k l, IntervalIntegrable
      (fun t ↦ hbar7 κ ω h₃ h₄ h₆ (ω * t + ϕ i) (ω * t + ϕ j) (ω * t + ϕ k) (ω * t + ϕ l))
      volume 0 T)
    (hi₈ : ∀ j k l, IntervalIntegrable
      (fun t ↦ hbar8 κ ω h₄ h₉ (ω * t + ϕ i) (ω * t + ϕ j) (ω * t + ϕ k) (ω * t + ϕ l))
      volume 0 T) :
    periodAverage T
        (fun t ↦ unaveragedHigherOrderPhaseRHS ω ε w (hbar1 h₁) (hbar2 κ ω h₂ h₄) (hbar3 κ ω h₃ h₄)
          (hbar4 κ ω h₂ h₄ h₅ h₇) (hbar5 κ ω h₂ h₄ h₆) (hbar6 κ ω h₃ h₄ h₅ h₈)
          (hbar7 κ ω h₃ h₄ h₆) (hbar8 κ ω h₄ h₉) (fun j ↦ ω * t + ϕ j) i) =
      higherOrderPhaseRHS ω ε w (Hbar1 h₁) (Hbar2 κ ω h₂ h₄) (Hbar3 κ ω h₃ h₄)
        (Hbar4 κ ω h₂ h₄ h₅ h₇) (Hbar5 κ ω h₂ h₄ h₆) (Hbar6 κ ω h₃ h₄ h₅ h₈)
        (Hbar7 κ ω h₃ h₄ h₆) (Hbar8 κ ω h₄ h₉) ϕ i := by
  have hTne : T ≠ 0 := hT ▸ div_ne_zero Real.two_pi_pos.ne' hω.ne'
  have hint2_t (j k : Fin N) :=
    ((hi₂ j k).const_mul (w i j * w i k)).add ((hi₃ j k).const_mul (w i j * w j k))
  have hint3_t (j k l : Fin N) :=
    (((((hi₄ j k l).const_mul (w i j * w i k * w i l)).add
      ((hi₅ j k l).const_mul (w i j * w i k * w k l))).add
      ((hi₆ j k l).const_mul (w i j * w j k * w j l))).add
      ((hi₇ j k l).const_mul (w i j * w j k * w k l))).add
      ((hi₈ j k l).const_mul (w i j * w i k * w j l))
  have hint1 := (intervalIntegrable_fin_sum fun j ↦ (hi₁ j).const_mul (w i j)).const_mul ε
  have hint2 := (intervalIntegrable_fin_sum fun j ↦
    intervalIntegrable_fin_sum fun k ↦ hint2_t j k).const_mul (ε ^ 2)
  have hint3 := (intervalIntegrable_fin_sum fun j ↦ intervalIntegrable_fin_sum fun k ↦
    intervalIntegrable_fin_sum fun l ↦ hint3_t j k l).const_mul (ε ^ 3)
  simp only [unaveragedHigherOrderPhaseRHS_def, higherOrderPhaseRHS_def]
  rw [periodAverage_add ((intervalIntegrable_const.add hint1).add hint2) hint3,
    periodAverage_add (intervalIntegrable_const.add hint1) hint2,
    periodAverage_add intervalIntegrable_const hint1,
    periodAverage_const hTne, periodAverage_smul, periodAverage_smul, periodAverage_smul]
  congr 1
  · congr 1
    · congr 2; rw [periodAverage_sum fun j _ ↦ (hi₁ j).const_mul (w i j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [periodAverage_smul]; dsimp only [hbar1, Hbar1]
      rw [periodAverage_comp_mul_eq_phaseAverage hω hT (fun u ↦ h₁ (u + ϕ i) (u + ϕ j)),
        phaseAverage_shift_eq_averagedKernel hp₁ (ϕ i) (ϕ j)]; rfl
    · congr 1
      rw [periodAverage_sum fun j _ ↦ intervalIntegrable_fin_sum fun k ↦ hint2_t j k]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [periodAverage_sum fun k _ ↦ hint2_t j k]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [periodAverage_add ((hi₂ j k).const_mul _) ((hi₃ j k).const_mul _),
        periodAverage_smul, periodAverage_smul,
        periodAverage_rot3 hω hT
          (fun u v z ↦ by simp only [hbar2, q1_diag_periodic hp₄, hp₂]) (ϕ i) (ϕ j) (ϕ k),
        periodAverage_rot3 hω hT
          (fun u v z ↦ by simp only [hbar3, q1_diag_periodic hp₄, hp₃]) (ϕ i) (ϕ j) (ϕ k)]; rfl
  · congr 1
    rw [periodAverage_sum fun j _ ↦ intervalIntegrable_fin_sum fun k ↦
      intervalIntegrable_fin_sum fun l ↦ hint3_t j k l]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [periodAverage_sum fun k _ ↦ intervalIntegrable_fin_sum fun l ↦ hint3_t j k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [periodAverage_sum fun l _ ↦ hint3_t j k l]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [periodAverage_lin5 (hi₄ j k l) (hi₅ j k l) (hi₆ j k l) (hi₇ j k l) (hi₈ j k l),
      periodAverage_rot4 hω hT (fun u v z r ↦ by
        simp only [hbar4, q2_diag_periodic hp₄ hp₅, q1_diag_periodic hp₄, hp₂, hp₇])
        (ϕ i) (ϕ j) (ϕ k) (ϕ l),
      periodAverage_rot4 hω hT (fun u v z r ↦ by
        simp only [hbar5, q3_diag_periodic hp₄ hp₆, hp₂]) (ϕ i) (ϕ j) (ϕ k) (ϕ l),
      periodAverage_rot4 hω hT (fun u v z r ↦ by
        simp only [hbar6, q2_diag_periodic hp₄ hp₅, q1_diag_periodic hp₄, hp₃, hp₈])
        (ϕ i) (ϕ j) (ϕ k) (ϕ l),
      periodAverage_rot4 hω hT (fun u v z r ↦ by
        simp only [hbar7, q3_diag_periodic hp₄ hp₆, hp₃]) (ϕ i) (ϕ j) (ϕ k) (ϕ l),
      periodAverage_rot4 hω hT (fun u v z r ↦ by
        simp only [hbar8, q1_diag_periodic hp₄, hp₉]) (ϕ i) (ϕ j) (ϕ k) (ϕ l)]; rfl

end HigherOrderReduction

/-! ### Global-coupling stability of synchrony and the splay state -/

section GlobalCouplingStability

/-- Sum of partial derivatives $\partial_1 G(t, a) + \partial_2 G(a, t)$. -/
noncomputable def pairPartialSum (G : ℝ → ℝ → ℝ) (a t : ℝ) : ℝ :=
  deriv (fun χ ↦ G χ a) t + deriv (fun η ↦ G a η) t

/-- Sum of partial derivatives $\partial_1 G(t, a, b) + \partial_2 G(a, t, b) +
\partial_3 G(a, b, t)$. -/
noncomputable def triplePartialSum (G : ℝ → ℝ → ℝ → ℝ) (a b t : ℝ) : ℝ :=
  deriv (fun χ ↦ G χ a b) t + deriv (fun η ↦ G a η b) t + deriv (fun ζ ↦ G a b ζ) t

theorem pairPartialSum_def (G : ℝ → ℝ → ℝ) (a t : ℝ) :
    pairPartialSum G a t = deriv (fun χ ↦ G χ a) t + deriv (fun η ↦ G a η) t := rfl
theorem triplePartialSum_def (G : ℝ → ℝ → ℝ → ℝ) (a b t : ℝ) :
    triplePartialSum G a b t =
      deriv (fun χ ↦ G χ a b) t + deriv (fun η ↦ G a η b) t + deriv (fun ζ ↦ G a b ζ) t := rfl

/-- Synchrony linear stability coefficient $\xi$ for `higherOrderPhaseRHS` under global coupling. -/
noncomputable def syncStabilityCoeff (ε : ℝ) (H₁ : ℝ → ℝ) (H₂ H₃ : ℝ → ℝ → ℝ)
    (H₄ H₅ H₆ H₇ H₈ : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ε * deriv H₁ 0 + ε ^ 2 * (pairPartialSum H₂ 0 0 + pairPartialSum H₃ 0 0) +
  ε ^ 3 * (triplePartialSum H₄ 0 0 0 + triplePartialSum H₅ 0 0 0 + triplePartialSum H₆ 0 0 0 +
    triplePartialSum H₇ 0 0 0 + triplePartialSum H₈ 0 0 0)

theorem syncStabilityCoeff_def (ε : ℝ) (H₁ : ℝ → ℝ) (H₂ H₃ : ℝ → ℝ → ℝ)
    (H₄ H₅ H₆ H₇ H₈ : ℝ → ℝ → ℝ → ℝ) :
    syncStabilityCoeff ε H₁ H₂ H₃ H₄ H₅ H₆ H₇ H₈ =
      ε * deriv H₁ 0 + ε ^ 2 * (pairPartialSum H₂ 0 0 + pairPartialSum H₃ 0 0) +
      ε ^ 3 * (triplePartialSum H₄ 0 0 0 + triplePartialSum H₅ 0 0 0 +
        triplePartialSum H₆ 0 0 0 + triplePartialSum H₇ 0 0 0 + triplePartialSum H₈ 0 0 0) := rfl

/-- Constant vectors lie in the kernel of `graphLaplacian w` for every connectivity matrix $w$. -/
theorem graphLaplacian_mulVec_const {N : ℕ} (w : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) :
    graphLaplacian w *ᵥ (fun _ : Fin N ↦ c) = 0 := by
  ext i; simp only [Matrix.mulVec, dotProduct, graphLaplacian_apply, rowSum_apply, Pi.zero_apply,
    add_mul, neg_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, neg_add_cancel]

/-- Every zero-sum vector $\sum_j v_j = 0$ is an eigenvector of
`graphLaplacian (globalCoupling N)` with eigenvalue $+1$. -/
theorem graphLaplacian_globalCoupling_mulVec_of_sum_eq_zero {N : ℕ} [NeZero N] {v : Fin N → ℝ}
    (hv : ∑ j : Fin N, v j = 0) :
    graphLaplacian (globalCoupling N) *ᵥ v = v := by
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  ext i; simp only [Matrix.mulVec, dotProduct, graphLaplacian_globalCoupling_apply hN1, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, ← Finset.mul_sum, hv, mul_zero, sub_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The $+1$-eigenspace of `graphLaplacian (globalCoupling N)` equals the zero-sum hyperplane and
has dimension $N - 1$. -/
theorem finrank_ker_graphLaplacian_globalCoupling_sub_one {N : ℕ} [NeZero N] :
    Module.finrank ℝ (LinearMap.ker ((graphLaplacian (globalCoupling N) - 1).mulVecLin)) =
      N - 1 := by
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let σ : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ j : Fin N, v j, map_add' := fun _ _ ↦ Finset.sum_add_distrib,
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  have hker : LinearMap.ker ((graphLaplacian (globalCoupling N) - 1).mulVecLin) =
      LinearMap.ker σ := by
    ext v; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]; constructor
    · intro hv; rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hv; have h0 := congrFun hv 0
      simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
        graphLaplacian_globalCoupling_apply hN1, sub_mul, Finset.sum_sub_distrib, ite_mul,
        one_mul, zero_mul, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
      exact (mul_eq_zero.mp (show (1 : ℝ) / N * ∑ j : Fin N, v j = 0 by linarith)).resolve_left
        (one_div_ne_zero hN)
    · intro hv; rw [Matrix.sub_mulVec, Matrix.one_mulVec,
        graphLaplacian_globalCoupling_mulVec_of_sum_eq_zero hv, sub_self]
  have hsurj : Function.Surjective σ := fun r ↦
    ⟨fun _ ↦ (N : ℝ)⁻¹ * r, by change ∑ _ : Fin N, (N : ℝ)⁻¹ * r = r; simp [hN]⟩
  have hrang : Module.finrank ℝ (LinearMap.range σ) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker σ
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hrang] at hrn; rw [hker]; omega

/-- Transverse perturbation modes ($\sum_j v_j = 0$, $v \ne 0$) decay strictly under
$-\xi \mathcal{L}$ for global coupling if and only if $\xi > 0$. -/
theorem sync_transverse_decay_iff {N : ℕ} (hN : 2 ≤ N) (ξ : ℝ) :
    (∀ v : Fin N → ℝ, ∑ j : Fin N, v j = 0 → v ≠ 0 →
      dotProduct v ((-ξ • graphLaplacian (globalCoupling N)) *ᵥ v) < 0) ↔ 0 < ξ := by
  have : NeZero N := ⟨by omega⟩
  have hsmul (v : Fin N → ℝ) : dotProduct v ((-ξ) • v) = -ξ * dotProduct v v := by
    simp [dotProduct, Finset.mul_sum, mul_left_comm]
  constructor
  · intro h
    let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨1, by omega⟩
    have hi : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    let v : Fin N → ℝ := Pi.single i₀ 1 - Pi.single i₁ 1
    have hv_sum : ∑ j : Fin N, v j = 0 := by simp [v, Finset.sum_sub_distrib]
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have := congrFun h0 i₀; simp [v, Pi.single_eq_of_ne hi] at this
    have hneg := h v hv_sum hv_ne
    rw [Matrix.smul_mulVec, graphLaplacian_globalCoupling_mulVec_of_sum_eq_zero hv_sum,
      hsmul] at hneg
    have hvv : dotProduct v v = 2 := by
      simp only [v, sub_eq_add_neg, dotProduct_add, dotProduct_neg, dotProduct_single]
      simp [hi, hi.symm]; norm_num
    rw [hvv] at hneg; linarith
  · intro hξ v hv_sum hv_ne
    rw [Matrix.smul_mulVec, graphLaplacian_globalCoupling_mulVec_of_sum_eq_zero hv_sum, hsmul]
    obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv_ne
    have hpos : 0 < dotProduct v v := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
      ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩
    nlinarith

/-- Bundled continuous linear map associated to a real matrix `M : Matrix (Fin N) (Fin N) ℝ`. -/
noncomputable def matrixCLM {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  LinearMap.toContinuousLinearMap M.mulVecLin

@[simp]
theorem matrixCLM_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    matrixCLM M v = M *ᵥ v := rfl

private noncomputable def coordProj {N : ℕ} (j : Fin N) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j

@[simp]
private lemma coordProj_apply {N : ℕ} (j : Fin N) (v : Fin N → ℝ) : coordProj j v = v j := rfl

private lemma hasFDerivAt_diff_slot {N : ℕ} (θ : Fin N → ℝ) (j i : Fin N) :
    HasFDerivAt (fun x : Fin N → ℝ ↦ x j - x i) (coordProj j - coordProj i) θ :=
  (coordProj j).hasFDerivAt.sub (coordProj i).hasFDerivAt

private noncomputable def pairDiffCLM {N : ℕ} (G : ℝ → ℝ → ℝ) (θ : Fin N → ℝ)
    (i j k : Fin N) : (Fin N → ℝ) →L[ℝ] ℝ :=
  deriv (fun χ ↦ G χ (θ k - θ i)) (θ j - θ i) • (coordProj j - coordProj i) +
    deriv (fun η ↦ G (θ j - θ i) η) (θ k - θ i) • (coordProj k - coordProj i)

private noncomputable def tripleDiffCLM {N : ℕ} (G : ℝ → ℝ → ℝ → ℝ) (θ : Fin N → ℝ)
    (i j k l : Fin N) : (Fin N → ℝ) →L[ℝ] ℝ :=
  deriv (fun χ ↦ G χ (θ k - θ i) (θ l - θ i)) (θ j - θ i) • (coordProj j - coordProj i) +
    deriv (fun η ↦ G (θ j - θ i) η (θ l - θ i)) (θ k - θ i) • (coordProj k - coordProj i) +
    deriv (fun ζ ↦ G (θ j - θ i) (θ k - θ i) ζ) (θ l - θ i) • (coordProj l - coordProj i)

private lemma hasFDerivAt_pair_diff {N : ℕ} (G : ℝ → ℝ → ℝ) (θ : Fin N → ℝ) (i j k : Fin N)
    (hG : DifferentiableAt ℝ (Function.uncurry G) (θ j - θ i, θ k - θ i)) :
    HasFDerivAt (fun x : Fin N → ℝ ↦ G (x j - x i) (x k - x i)) (pairDiffCLM G θ i j k) θ := by
  let a := θ j - θ i; let b := θ k - θ i; let idR := ContinuousLinearMap.id ℝ ℝ
  have h1 : HasFDerivAt (fun x : ℝ ↦ (x, b)) (idR.prod 0) a :=
    (hasFDerivAt_id a).prodMk (hasFDerivAt_const b a)
  have h2 : HasFDerivAt (fun y : ℝ ↦ (a, y)) ((0 : ℝ →L[ℝ] ℝ).prod idR) b :=
    (hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)
  have d1 : HasDerivAt (fun x ↦ G x b) (fderiv ℝ (Function.uncurry G) (a, b) (1, 0)) a := by
    simpa [Function.comp_def, idR] using (hG.hasFDerivAt.comp a h1).hasDerivAt
  have d2 : HasDerivAt (fun y ↦ G a y) (fderiv ℝ (Function.uncurry G) (a, b) (0, 1)) b := by
    simpa [Function.comp_def, idR] using (hG.hasFDerivAt.comp b h2).hasDerivAt
  refine (hG.hasFDerivAt.comp θ
    ((hasFDerivAt_diff_slot θ j i).prodMk (hasFDerivAt_diff_slot θ k i))).congr_fderiv ?_
  ext v; simp only [pairDiffCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    add_apply, smul_apply, sub_apply, coordProj_apply, smul_eq_mul]
  change fderiv ℝ (Function.uncurry G) (a, b) (v j - v i, v k - v i) =
    deriv (fun χ ↦ G χ b) a * (v j - v i) + deriv (fun η ↦ G a η) b * (v k - v i)
  rw [d1.deriv, d2.deriv, show ((v j - v i, v k - v i) : ℝ × ℝ) =
      (v j - v i) • (1, 0) + (v k - v i) • (0, 1) by ext <;> simp,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

private lemma hasFDerivAt_triple_diff {N : ℕ} (G : ℝ → ℝ → ℝ → ℝ) (θ : Fin N → ℝ)
    (i j k l : Fin N) (hG : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2)
      (θ j - θ i, θ k - θ i, θ l - θ i)) :
    HasFDerivAt (fun x : Fin N → ℝ ↦ G (x j - x i) (x k - x i) (x l - x i))
      (tripleDiffCLM G θ i j k l) θ := by
  let a := θ j - θ i; let b := θ k - θ i; let c := θ l - θ i
  let zR : ℝ →L[ℝ] ℝ := 0; let idR := ContinuousLinearMap.id ℝ ℝ
  let U : ℝ × ℝ × ℝ → ℝ := fun p ↦ G p.1 p.2.1 p.2.2
  have h1 : HasFDerivAt (fun x : ℝ ↦ (x, b, c)) (idR.prod (zR.prod zR)) a :=
    (hasFDerivAt_id a).prodMk ((hasFDerivAt_const b a).prodMk (hasFDerivAt_const c a))
  have h2 : HasFDerivAt (fun y : ℝ ↦ (a, y, c)) (zR.prod (idR.prod zR)) b :=
    (hasFDerivAt_const a b).prodMk ((hasFDerivAt_id b).prodMk (hasFDerivAt_const c b))
  have h3 : HasFDerivAt (fun z : ℝ ↦ (a, b, z)) (zR.prod (zR.prod idR)) c :=
    (hasFDerivAt_const a c).prodMk ((hasFDerivAt_const b c).prodMk (hasFDerivAt_id c))
  have d1 : HasDerivAt (fun x ↦ G x b c) (fderiv ℝ U (a, b, c) (1, 0, 0)) a := by
    simpa [Function.comp_def, zR, idR, U] using (hG.hasFDerivAt.comp a h1).hasDerivAt
  have d2 : HasDerivAt (fun y ↦ G a y c) (fderiv ℝ U (a, b, c) (0, 1, 0)) b := by
    simpa [Function.comp_def, zR, idR, U] using (hG.hasFDerivAt.comp b h2).hasDerivAt
  have d3 : HasDerivAt (fun z ↦ G a b z) (fderiv ℝ U (a, b, c) (0, 0, 1)) c := by
    simpa [Function.comp_def, zR, idR, U] using (hG.hasFDerivAt.comp c h3).hasDerivAt
  refine (hG.hasFDerivAt.comp θ ((hasFDerivAt_diff_slot θ j i).prodMk
    ((hasFDerivAt_diff_slot θ k i).prodMk (hasFDerivAt_diff_slot θ l i)))).congr_fderiv ?_
  ext v; simp only [tripleDiffCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    add_apply, smul_apply, sub_apply, coordProj_apply, smul_eq_mul]
  change fderiv ℝ U (a, b, c) (v j - v i, v k - v i, v l - v i) =
    deriv (fun χ ↦ G χ b c) a * (v j - v i) + deriv (fun η ↦ G a η c) b * (v k - v i) +
      deriv (fun ζ ↦ G a b ζ) c * (v l - v i)
  rw [d1.deriv, d2.deriv, d3.deriv, show ((v j - v i, v k - v i, v l - v i) : ℝ × ℝ × ℝ) =
      (v j - v i) • (1, (0, 0)) + ((v k - v i) • (0, (1, 0)) + (v l - v i) • (0, (0, 1))) by
      ext <;> simp,
    map_add, map_add, map_smul, map_smul, map_smul]; simp only [smul_eq_mul]; ring

private abbrev uncurry3 (G : ℝ → ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ := G p.1 p.2.1 p.2.2

private lemma hasFDerivAt_higherOrderPhaseRHS_coord {N : ℕ} (ω ε : ℝ)
    {H₁ : ℝ → ℝ} {H₂ H₃ : ℝ → ℝ → ℝ} {H₄ H₅ H₆ H₇ H₈ : ℝ → ℝ → ℝ → ℝ}
    (θ : Fin N → ℝ) (i : Fin N) (hH₁ : ∀ j, DifferentiableAt ℝ H₁ (θ j - θ i))
    (hH₂ : ∀ j k, DifferentiableAt ℝ (Function.uncurry H₂) (θ j - θ i, θ k - θ i))
    (hH₃ : ∀ j k, DifferentiableAt ℝ (Function.uncurry H₃) (θ j - θ i, θ k - θ i))
    (hH₄ : ∀ j k l, DifferentiableAt ℝ (uncurry3 H₄) (θ j - θ i, θ k - θ i, θ l - θ i))
    (hH₅ : ∀ j k l, DifferentiableAt ℝ (uncurry3 H₅) (θ j - θ i, θ k - θ i, θ l - θ i))
    (hH₆ : ∀ j k l, DifferentiableAt ℝ (uncurry3 H₆) (θ j - θ i, θ k - θ i, θ l - θ i))
    (hH₇ : ∀ j k l, DifferentiableAt ℝ (uncurry3 H₇) (θ j - θ i, θ k - θ i, θ l - θ i))
    (hH₈ : ∀ j k l, DifferentiableAt ℝ (uncurry3 H₈) (θ j - θ i, θ k - θ i, θ l - θ i)) :
    let c : ℝ := (1 : ℝ) / N
    HasFDerivAt
      (fun x ↦ higherOrderPhaseRHS ω ε (globalCoupling N) H₁ H₂ H₃ H₄ H₅ H₆ H₇ H₈ x i)
      (0 + ε • ∑ j, c • (deriv H₁ (θ j - θ i) • (coordProj j - coordProj i)) +
        (ε ^ 2) • ∑ j, ∑ k, (c * c) • (pairDiffCLM H₂ θ i j k + pairDiffCLM H₃ θ i j k) +
        (ε ^ 3) • ∑ j, ∑ k, ∑ l, (c * c * c) •
          (tripleDiffCLM H₄ θ i j k l + tripleDiffCLM H₅ θ i j k l +
            tripleDiffCLM H₆ θ i j k l + tripleDiffCLM H₇ θ i j k l +
            tripleDiffCLM H₈ θ i j k l)) θ := by
  intro c
  have hd1 (j : Fin N) :=
    ((hH₁ j).hasDerivAt.comp_hasFDerivAt θ (hasFDerivAt_diff_slot θ j i)).const_mul c
  have hd2 (j k : Fin N) := ((hasFDerivAt_pair_diff H₂ θ i j k (hH₂ j k)).add
    (hasFDerivAt_pair_diff H₃ θ i j k (hH₃ j k))).const_mul (c * c)
  have hd3 (j k l : Fin N) := (((((hasFDerivAt_triple_diff H₄ θ i j k l (hH₄ j k l)).add
    (hasFDerivAt_triple_diff H₅ θ i j k l (hH₅ j k l))).add
    (hasFDerivAt_triple_diff H₆ θ i j k l (hH₆ j k l))).add
    (hasFDerivAt_triple_diff H₇ θ i j k l (hH₇ j k l))).add
    (hasFDerivAt_triple_diff H₈ θ i j k l (hH₈ j k l))).const_mul (c * c * c)
  refine (((((hasFDerivAt_const ω θ).add
    ((HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hd1 j).const_mul ε)).add
    ((HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
      HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hd2 j k).const_mul (ε ^ 2))).add
    ((HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
      HasFDerivAt.sum fun l (_ : l ∈ Finset.univ) ↦ hd3 j k l).const_mul
      (ε ^ 3))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_))
  simp only [higherOrderPhaseRHS_def, globalCoupling_apply, Function.comp_apply, Pi.add_apply,
    Finset.sum_apply, mul_add, c]

/-- The Fréchet derivative of `higherOrderPhaseRHS` under global coupling `globalCoupling N` at
any synchronous state $\theta_i = \theta_0$ equals
`matrixCLM (-syncStabilityCoeff ... • graphLaplacian (globalCoupling N))`. -/
theorem hasFDerivAt_higherOrderPhaseRHS_sync {N : ℕ} [NeZero N] (ω ε θ₀ : ℝ)
    {H₁ : ℝ → ℝ} {H₂ H₃ : ℝ → ℝ → ℝ} {H₄ H₅ H₆ H₇ H₈ : ℝ → ℝ → ℝ → ℝ}
    (hH₁ : DifferentiableAt ℝ H₁ 0) (hH₂ : DifferentiableAt ℝ (Function.uncurry H₂) (0, 0))
    (hH₃ : DifferentiableAt ℝ (Function.uncurry H₃) (0, 0))
    (hH₄ : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ H₄ p.1 p.2.1 p.2.2) (0, 0, 0))
    (hH₅ : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ H₅ p.1 p.2.1 p.2.2) (0, 0, 0))
    (hH₆ : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ H₆ p.1 p.2.1 p.2.2) (0, 0, 0))
    (hH₇ : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ H₇ p.1 p.2.1 p.2.2) (0, 0, 0))
    (hH₈ : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ H₈ p.1 p.2.1 p.2.2) (0, 0, 0)) :
    HasFDerivAt (higherOrderPhaseRHS ω ε (globalCoupling N) H₁ H₂ H₃ H₄ H₅ H₆ H₇ H₈)
      (matrixCLM (-syncStabilityCoeff ε H₁ H₂ H₃ H₄ H₅ H₆ H₇ H₈ •
        graphLaplacian (globalCoupling N))) (fun _ : Fin N ↦ θ₀) := by
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let syncPt : Fin N → ℝ := fun _ ↦ θ₀
  rw [hasFDerivAt_pi']; intro i
  convert hasFDerivAt_higherOrderPhaseRHS_coord ω ε syncPt i
    (fun _ ↦ by simpa [syncPt] using hH₁) (fun _ _ ↦ by simpa [syncPt] using hH₂)
    (fun _ _ ↦ by simpa [syncPt] using hH₃) (fun _ _ _ ↦ by simpa [syncPt] using hH₄)
    (fun _ _ _ ↦ by simpa [syncPt] using hH₅) (fun _ _ _ ↦ by simpa [syncPt] using hH₆)
    (fun _ _ _ ↦ by simpa [syncPt] using hH₇) (fun _ _ _ ↦ by simpa [syncPt] using hH₈) using 1
  ext v; simp only [ContinuousLinearMap.comp_apply, matrixCLM_apply,
    ContinuousLinearMap.proj_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, neg_mul,
    Matrix.mulVec, dotProduct, graphLaplacian_globalCoupling_apply hN1, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, syncPt, sub_self, pairDiffCLM, tripleDiffCLM, add_apply, smul_apply, sum_apply,
    sub_apply, coordProj_apply, zero_add]
  have havg1 : ∑ x : Fin N, (v x - v i) = (∑ x : Fin N, v x) - (N : ℝ) * v i := by
    simp [Finset.sum_sub_distrib]
  rw [syncStabilityCoeff_def]; dsimp only [pairPartialSum, triplePartialSum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, havg1]; field_simp [hN]; ring

/-- Splay-state Jacobian matrix $\mathcal{J}_{ij} = A_{j - i} - \delta_{ij} \sum_k A_k$. -/
def splayJacobian {N : ℕ} (A : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ A (j - i) - if i = j then ∑ k : Fin N, A k else 0

@[simp, grind =]
theorem splayJacobian_apply {N : ℕ} (A : Fin N → ℝ) (i j : Fin N) :
    splayJacobian A i j = A (j - i) - if i = j then ∑ k : Fin N, A k else 0 := rfl

/-- Splay-state complex eigenvalue $\lambda_p = \sum_{j=0}^{N-1} A_j (e^{2\pi i j p / N} - 1)$. -/
noncomputable def splayEigenvalue {N : ℕ} (A : Fin N → ℝ) (p : Fin N) : ℂ :=
  ∑ j : Fin N, (A j : ℂ) *
    (Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (p : ℕ) / (N : ℂ)) - 1)

theorem splayEigenvalue_def {N : ℕ} (A : Fin N → ℝ) (p : Fin N) :
    splayEigenvalue A p = ∑ j : Fin N, (A j : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (p : ℕ) / (N : ℂ)) - 1) := rfl

/-- `splayJacobian A` is the row-circulant matrix with first row
$a_j = A_j - \delta_{j,0} \sum_k A_k$. -/
theorem splayJacobian_eq_rowCirculant {N : ℕ} [NeZero N] (A : Fin N → ℝ) :
    splayJacobian A =
      Matrix.rowCirculant (fun j : Fin N ↦ A j - if j = 0 then ∑ k : Fin N, A k else 0) := by
  ext i j; by_cases h : i = j
  · subst h; simp [splayJacobian_apply, Matrix.rowCirculant_apply]
  · simp [splayJacobian_apply, Matrix.rowCirculant_apply, h, sub_ne_zero.mpr (Ne.symm h)]

/-- Rotational symmetry mode: $\lambda_0 = 0$. -/
@[simp]
theorem splayEigenvalue_zero {N : ℕ} [NeZero N] (A : Fin N → ℝ) :
    splayEigenvalue A 0 = 0 := by simp [splayEigenvalue_def]

/-- Every discrete Fourier mode $v_k = e^{2\pi i k p / N}$ ($p \in \mathrm{Fin}\,N$) is a complex
eigenvector of `splayJacobian A` with eigenvalue `splayEigenvalue A p`. -/
theorem splayJacobian_mulVec_fourier {N : ℕ} [NeZero N] (A : Fin N → ℝ) (p : Fin N) :
    (splayJacobian A).map Complex.ofReal *ᵥ
        (fun k : Fin N ↦ Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) / (N : ℂ)) ^ (k : ℕ)) =
      splayEigenvalue A p •
        (fun k : Fin N ↦ Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) / (N : ℂ)) ^ (k : ℕ)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let r : ℂ := Complex.exp (2 * Real.pi * Complex.I * (p : ℕ) / (N : ℂ))
  have hr : r ^ N = 1 := by
    dsimp only [r]; rw [← Complex.exp_nat_mul]
    rw [show (N : ℂ) * (2 * Real.pi * Complex.I * (p : ℕ) / (N : ℂ)) =
      ((p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hN],
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  change (splayJacobian A).map Complex.ofReal *ᵥ (fun k : Fin N ↦ r ^ (k : ℕ)) =
    splayEigenvalue A p • (fun k : Fin N ↦ r ^ (k : ℕ))
  rw [splayJacobian_eq_rowCirculant, Matrix.map_rowCirculant, Matrix.rowCirculant_mulVec_pow hr]
  congr 1; rw [Matrix.eval_circulantPoly, splayEigenvalue_def]
  have hsplit : ∑ j : Fin N,
      Complex.ofReal (A j - if j = 0 then ∑ k : Fin N, A k else 0) * r ^ (j : ℕ) =
      (∑ j : Fin N, (A j : ℂ) * r ^ (j : ℕ)) - ∑ k : Fin N, (A k : ℂ) := by
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]; congr 1
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsplit]; simp only [mul_sub, mul_one, Finset.sum_sub_distrib]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; dsimp only [r]; rw [← Complex.exp_nat_mul]; congr 1; ring

/-- Splay-state circulant coefficient $A_j$ for `higherOrderPhaseRHS` under global coupling. -/
noncomputable def splayCoeff {N : ℕ} (ε : ℝ) (H₁ : ℝ → ℝ) (H₂ H₃ : ℝ → ℝ → ℝ)
    (H₄ H₅ H₆ H₇ H₈ : ℝ → ℝ → ℝ → ℝ) (j : Fin N) : ℝ :=
  let θ := splayPhase N
  (ε / (N : ℝ)) * deriv H₁ (θ j) +
  (ε ^ 2 / (N : ℝ) ^ 2) * ∑ k : Fin N,
    (pairPartialSum H₂ (θ k) (θ j) + pairPartialSum H₃ (θ k) (θ j)) +
  (ε ^ 3 / (N : ℝ) ^ 3) * ∑ k : Fin N, ∑ l : Fin N,
    (triplePartialSum H₄ (θ k) (θ l) (θ j) + triplePartialSum H₅ (θ k) (θ l) (θ j) +
      triplePartialSum H₆ (θ k) (θ l) (θ j) + triplePartialSum H₇ (θ k) (θ l) (θ j) +
      triplePartialSum H₈ (θ k) (θ l) (θ j))

theorem splayCoeff_def {N : ℕ} (ε : ℝ) (H₁ : ℝ → ℝ) (H₂ H₃ : ℝ → ℝ → ℝ)
    (H₄ H₅ H₆ H₇ H₈ : ℝ → ℝ → ℝ → ℝ) (j : Fin N) :
    splayCoeff ε H₁ H₂ H₃ H₄ H₅ H₆ H₇ H₈ j =
      let θ := splayPhase N
      (ε / (N : ℝ)) * deriv H₁ (θ j) +
      (ε ^ 2 / (N : ℝ) ^ 2) * ∑ k : Fin N,
        (pairPartialSum H₂ (θ k) (θ j) + pairPartialSum H₃ (θ k) (θ j)) +
      (ε ^ 3 / (N : ℝ) ^ 3) * ∑ k : Fin N, ∑ l : Fin N,
        (triplePartialSum H₄ (θ k) (θ l) (θ j) + triplePartialSum H₅ (θ k) (θ l) (θ j) +
          triplePartialSum H₆ (θ k) (θ l) (θ j) + triplePartialSum H₇ (θ k) (θ l) (θ j) +
          triplePartialSum H₈ (θ k) (θ l) (θ j)) := rfl

private lemma splayPhase_sub_eq_or_sub_two_pi {N : ℕ} [NeZero N] (j i : Fin N) :
    splayPhase N j - splayPhase N i = splayPhase N (j - i) ∨
      splayPhase N j - splayPhase N i = splayPhase N (j - i) - 2 * Real.pi := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · left; rw [splayPhase_apply, splayPhase_apply, splayPhase_apply, Fin.sub_val_of_le hij,
      Nat.cast_sub hij]; ring
  · right; push Not at hij
    have hval : ((j - i : Fin N) : ℕ) = N - (i : ℕ) + (j : ℕ) := by
      rw [Fin.sub_def]; exact Nat.mod_eq_of_lt (by omega)
    rw [splayPhase_apply, splayPhase_apply, splayPhase_apply, hval, Nat.cast_add,
      Nat.cast_sub i.isLt.le]; field_simp [hN]; ring

private lemma periodic_splayPhase_sub {N : ℕ} [NeZero N] {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (j i : Fin N) :
    f (splayPhase N j - splayPhase N i) = f (splayPhase N (j - i)) := by
  rcases splayPhase_sub_eq_or_sub_two_pi j i with h | h
  · rw [h]
  · rw [h, hper.sub_eq]

private lemma periodic2_splay_sub {N : ℕ} [NeZero N] {f : ℝ → ℝ → ℝ}
    (h1 : ∀ x y, f (x + 2 * Real.pi) y = f x y) (h2 : ∀ x y, f x (y + 2 * Real.pi) = f x y)
    (j k i : Fin N) :
    f (splayPhase N j - splayPhase N i) (splayPhase N k - splayPhase N i) =
      f (splayPhase N (j - i)) (splayPhase N (k - i)) :=
  (periodic_splayPhase_sub (f := fun y ↦ f (splayPhase N j - splayPhase N i) y)
    (fun y ↦ h2 _ y) k i).trans
    (periodic_splayPhase_sub (f := fun x ↦ f x (splayPhase N (k - i))) (fun x ↦ h1 x _) j i)

private lemma deriv_periodic_splay_sub {N : ℕ} [NeZero N] {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (j i : Fin N) :
    deriv f (splayPhase N j - splayPhase N i) = deriv f (splayPhase N (j - i)) := by
  rcases splayPhase_sub_eq_or_sub_two_pi j i with h | h
  · rw [h]
  · rw [h, ← deriv_comp_sub_const f (2 * Real.pi) (splayPhase N (j - i)),
      show (fun x ↦ f (x - 2 * Real.pi)) = f from funext hper.sub_eq]

private lemma splayJacobian_mulVec_apply {N : ℕ} [NeZero N] (A v : Fin N → ℝ) (i : Fin N) :
    (splayJacobian A *ᵥ v) i = ∑ j : Fin N, A j * (v (j + i) - v i) := by
  simp only [Matrix.mulVec, dotProduct, splayJacobian_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_sub, ← Finset.sum_mul]
  congr 1; exact Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ by simp

private lemma pairDiffCLM_splay_sum {N : ℕ} [NeZero N] {G : ℝ → ℝ → ℝ}
    (hper : ∀ x y, G (x + 2 * Real.pi) y = G x y ∧ G x (y + 2 * Real.pi) = G x y)
    (i : Fin N) (v : Fin N → ℝ) :
    ∑ j : Fin N, ∑ k : Fin N, pairDiffCLM G (splayPhase N) i j k v =
      ∑ j : Fin N, (∑ k : Fin N, pairPartialSum G (splayPhase N k) (splayPhase N j)) *
        (v (j + i) - v i) := by
  let d1 (a b : Fin N) : ℝ := deriv (fun χ ↦ G χ (splayPhase N b)) (splayPhase N a)
  let d2 (a b : Fin N) : ℝ := deriv (fun η ↦ G (splayPhase N a) η) (splayPhase N b)
  have hslot (j k : Fin N) : pairDiffCLM G (splayPhase N) i j k v =
      d1 (j - i) (k - i) * (v j - v i) + d2 (j - i) (k - i) * (v k - v i) := by
    simp only [pairDiffCLM, add_apply, smul_apply, sub_apply, coordProj_apply, smul_eq_mul, d1, d2]
    rw [show (fun χ ↦ G χ (splayPhase N k - splayPhase N i)) =
          fun χ ↦ G χ (splayPhase N (k - i)) from
        funext fun χ ↦ periodic_splayPhase_sub (f := fun y ↦ G χ y) (fun y ↦ (hper χ y).2) k i,
      show (fun η ↦ G (splayPhase N j - splayPhase N i) η) =
          fun η ↦ G (splayPhase N (j - i)) η from
        funext fun η ↦ periodic_splayPhase_sub (f := fun x ↦ G x η) (fun x ↦ (hper x η).1) j i,
      deriv_periodic_splay_sub (fun x ↦ (hper x _).1),
      deriv_periodic_splay_sub (fun y ↦ (hper _ y).2)]
  rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ hslot j k,
    show ∑ j : Fin N, ∑ k : Fin N,
        (d1 (j - i) (k - i) * (v j - v i) + d2 (j - i) (k - i) * (v k - v i)) =
      ∑ j : Fin N, ∑ k : Fin N, (d1 j k * (v (j + i) - v i) + d2 j k * (v (k + i) - v i)) from
      Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦
        Fintype.sum_equiv (Equiv.subRight i) _ _ fun k ↦ by simp]
  simp only [Finset.sum_add_distrib]
  rw [show ∑ j : Fin N, ∑ k : Fin N, d2 j k * (v (k + i) - v i) =
      ∑ j : Fin N, ∑ k : Fin N, d2 k j * (v (j + i) - v i) from Finset.sum_comm]
  simp only [pairPartialSum_def, d1, d2, add_mul, Finset.sum_add_distrib, Finset.sum_mul]

private lemma tripleDiffCLM_splay_sum {N : ℕ} [NeZero N] {G : ℝ → ℝ → ℝ → ℝ}
    (hper : ∀ x y z, G (x + 2 * Real.pi) y z = G x y z ∧
      G x (y + 2 * Real.pi) z = G x y z ∧ G x y (z + 2 * Real.pi) = G x y z)
    (i : Fin N) (v : Fin N → ℝ) :
    ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, tripleDiffCLM G (splayPhase N) i j k l v =
      ∑ j : Fin N, (∑ k : Fin N, ∑ l : Fin N,
        triplePartialSum G (splayPhase N k) (splayPhase N l) (splayPhase N j)) *
        (v (j + i) - v i) := by
  let d1 (a b c : Fin N) := deriv (fun χ ↦ G χ (splayPhase N b) (splayPhase N c)) (splayPhase N a)
  let d2 (a b c : Fin N) := deriv (fun η ↦ G (splayPhase N a) η (splayPhase N c)) (splayPhase N b)
  let d3 (a b c : Fin N) := deriv (fun ζ ↦ G (splayPhase N a) (splayPhase N b) ζ) (splayPhase N c)
  have hslot (j k l : Fin N) : tripleDiffCLM G (splayPhase N) i j k l v =
      d1 (j - i) (k - i) (l - i) * (v j - v i) + d2 (j - i) (k - i) (l - i) * (v k - v i) +
        d3 (j - i) (k - i) (l - i) * (v l - v i) := by
    simp only [tripleDiffCLM, add_apply, smul_apply, sub_apply, coordProj_apply, smul_eq_mul,
      d1, d2, d3]
    rw [show (fun χ ↦ G χ (splayPhase N k - splayPhase N i) (splayPhase N l - splayPhase N i)) =
          fun χ ↦ G χ (splayPhase N (k - i)) (splayPhase N (l - i)) from funext fun χ ↦
        periodic2_splay_sub (f := fun y z ↦ G χ y z)
          (fun y z ↦ (hper χ y z).2.1) (fun y z ↦ (hper χ y z).2.2) k l i,
      show (fun η ↦ G (splayPhase N j - splayPhase N i) η (splayPhase N l - splayPhase N i)) =
          fun η ↦ G (splayPhase N (j - i)) η (splayPhase N (l - i)) from funext fun η ↦
        periodic2_splay_sub (f := fun x z ↦ G x η z)
          (fun x z ↦ (hper x η z).1) (fun x z ↦ (hper x η z).2.2) j l i,
      show (fun ζ ↦ G (splayPhase N j - splayPhase N i) (splayPhase N k - splayPhase N i) ζ) =
          fun ζ ↦ G (splayPhase N (j - i)) (splayPhase N (k - i)) ζ from funext fun ζ ↦
        periodic2_splay_sub (f := fun x y ↦ G x y ζ)
          (fun x y ↦ (hper x y ζ).1) (fun x y ↦ (hper x y ζ).2.1) j k i,
      deriv_periodic_splay_sub (fun x ↦ (hper x _ _).1),
      deriv_periodic_splay_sub (fun y ↦ (hper _ y _).2.1),
      deriv_periodic_splay_sub (fun z ↦ (hper _ _ z).2.2)]
  rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ hslot j k l,
    show ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (d1 (j - i) (k - i) (l - i) * (v j - v i) + d2 (j - i) (k - i) (l - i) * (v k - v i) +
          d3 (j - i) (k - i) (l - i) * (v l - v i)) =
      ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (d1 j k l * (v (j + i) - v i) + d2 j k l * (v (k + i) - v i) +
          d3 j k l * (v (l + i) - v i)) from
      Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦
        Fintype.sum_equiv (Equiv.subRight i) _ _ fun k ↦
          Fintype.sum_equiv (Equiv.subRight i) _ _ fun l ↦ by simp]
  simp only [Finset.sum_add_distrib]
  rw [show ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, d2 j k l * (v (k + i) - v i) =
      ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, d2 k j l * (v (j + i) - v i) from Finset.sum_comm,
    show ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, d3 j k l * (v (l + i) - v i) =
      ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, d3 k l j * (v (j + i) - v i) from
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
  simp only [triplePartialSum_def, d1, d2, d3, add_mul, Finset.sum_add_distrib, Finset.sum_mul]

/-- For differentiable $2\pi$-periodic averaged interaction functions
$\overline{H}_1, \ldots, \overline{H}_8$, the Fréchet derivative of `higherOrderPhaseRHS` under
global coupling `globalCoupling N` at `splayPhase N` equals `splayJacobian (splayCoeff ...)`. -/
theorem hasFDerivAt_higherOrderPhaseRHS_splay {N : ℕ} [NeZero N] (ω ε : ℝ)
    {H₁ : ℝ → ℝ} {H₂ H₃ : ℝ → ℝ → ℝ} {H₄ H₅ H₆ H₇ H₈ : ℝ → ℝ → ℝ → ℝ}
    (hH₁ : Differentiable ℝ H₁) (hH₂ : Differentiable ℝ (Function.uncurry H₂))
    (hH₃ : Differentiable ℝ (Function.uncurry H₃))
    (hH₄ : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ H₄ p.1 p.2.1 p.2.2))
    (hH₅ : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ H₅ p.1 p.2.1 p.2.2))
    (hH₆ : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ H₆ p.1 p.2.1 p.2.2))
    (hH₇ : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ H₇ p.1 p.2.1 p.2.2))
    (hH₈ : Differentiable ℝ (fun p : ℝ × ℝ × ℝ ↦ H₈ p.1 p.2.1 p.2.2))
    (hper₁ : Function.Periodic H₁ (2 * Real.pi))
    (hper₂ : ∀ x y, H₂ (x + 2 * Real.pi) y = H₂ x y ∧ H₂ x (y + 2 * Real.pi) = H₂ x y)
    (hper₃ : ∀ x y, H₃ (x + 2 * Real.pi) y = H₃ x y ∧ H₃ x (y + 2 * Real.pi) = H₃ x y)
    (hper₄ : ∀ x y z, H₄ (x + 2 * Real.pi) y z = H₄ x y z ∧
      H₄ x (y + 2 * Real.pi) z = H₄ x y z ∧ H₄ x y (z + 2 * Real.pi) = H₄ x y z)
    (hper₅ : ∀ x y z, H₅ (x + 2 * Real.pi) y z = H₅ x y z ∧
      H₅ x (y + 2 * Real.pi) z = H₅ x y z ∧ H₅ x y (z + 2 * Real.pi) = H₅ x y z)
    (hper₆ : ∀ x y z, H₆ (x + 2 * Real.pi) y z = H₆ x y z ∧
      H₆ x (y + 2 * Real.pi) z = H₆ x y z ∧ H₆ x y (z + 2 * Real.pi) = H₆ x y z)
    (hper₇ : ∀ x y z, H₇ (x + 2 * Real.pi) y z = H₇ x y z ∧
      H₇ x (y + 2 * Real.pi) z = H₇ x y z ∧ H₇ x y (z + 2 * Real.pi) = H₇ x y z)
    (hper₈ : ∀ x y z, H₈ (x + 2 * Real.pi) y z = H₈ x y z ∧
      H₈ x (y + 2 * Real.pi) z = H₈ x y z ∧ H₈ x y (z + 2 * Real.pi) = H₈ x y z) :
    HasFDerivAt (higherOrderPhaseRHS ω ε (globalCoupling N) H₁ H₂ H₃ H₄ H₅ H₆ H₇ H₈)
      (matrixCLM (splayJacobian (splayCoeff ε H₁ H₂ H₃ H₄ H₅ H₆ H₇ H₈))) (splayPhase N) := by
  rw [hasFDerivAt_pi']; intro i
  convert hasFDerivAt_higherOrderPhaseRHS_coord ω ε (splayPhase N) i
    (fun _ ↦ hH₁ _) (fun _ _ ↦ hH₂ _) (fun _ _ ↦ hH₃ _) (fun _ _ _ ↦ hH₄ _)
    (fun _ _ _ ↦ hH₅ _) (fun _ _ _ ↦ hH₆ _) (fun _ _ _ ↦ hH₇ _) (fun _ _ _ ↦ hH₈ _) using 1
  ext v; simp only [ContinuousLinearMap.comp_apply, matrixCLM_apply,
    ContinuousLinearMap.proj_apply, splayJacobian_mulVec_apply, add_apply, smul_apply, sum_apply,
    zero_add, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hterm1 : ∑ j : Fin N, deriv H₁ (splayPhase N j - splayPhase N i) *
      (coordProj j - coordProj i) v =
      ∑ j : Fin N, deriv H₁ (splayPhase N j) * (v (j + i) - v i) := by
    simp only [sub_apply, coordProj_apply, deriv_periodic_splay_sub hper₁]
    exact Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ by simp
  rw [hterm1, pairDiffCLM_splay_sum hper₂, pairDiffCLM_splay_sum hper₃,
    tripleDiffCLM_splay_sum hper₄, tripleDiffCLM_splay_sum hper₅,
    tripleDiffCLM_splay_sum hper₆, tripleDiffCLM_splay_sum hper₇,
    tripleDiffCLM_splay_sum hper₈]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [splayCoeff_def]; dsimp only; simp only [Finset.sum_add_distrib]; ring

end GlobalCouplingStability

end Papers.arxiv_2310_02725.HigherOrder
