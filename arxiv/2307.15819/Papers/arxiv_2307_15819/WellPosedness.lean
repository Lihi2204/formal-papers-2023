module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Duca, Eugenio Pozzoli,
   "Small-Time Controllability for the Nonlinear Schrödinger Equation on \(\mathbb{R}^N\) via
   Bilinear Electromagnetic Fields", arXiv:2307.15819v2, https://arxiv.org/abs/2307.15819v2, DOI:
   https://doi.org/10.1137/23m1590305. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15819.ControlPropagator

import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall

/-!
# Local Well-Posedness, Stability, and Control Concatenation for Bilinear NLS

This module establishes local-in-time existence, uniqueness, initial-data Lipschitz stability,
and right-continuous control concatenation for mild solutions of `(NLS)` (Proposition 2.1 of
`arXiv:2307.15819`).

## Main declarations

* `Papers.«arxiv-2307.15819».nlsRhs`,
  `Papers.«arxiv-2307.15819».norm_nlsRhs_le`,
  `Papers.«arxiv-2307.15819».norm_nlsRhs_sub_le`: Duhamel integrand and local Lipschitz bounds.
* `Papers.«arxiv-2307.15819».IsNlsMildSolution`,
  `Papers.«arxiv-2307.15819».isNlsMildSolution_lipschitz_of_bound`,
  `Papers.«arxiv-2307.15819».isNlsMildSolution_unique`,
  `Papers.«arxiv-2307.15819».exists_isNlsMildSolution`,
  `Papers.«arxiv-2307.15819».isNlsMildSolution_concat`: Proposition 2.1 (`prop:well`) and
  control concatenation (Section 6).

## Source correspondence

* Section 2 (`prop:well`, eq. (2.4)): local well-posedness, Duhamel mild formulation, and
  Lipschitz dependence on initial data.
* Section 6 (`sec:proof`): control concatenation law `\mathcal{R}(T_1+t, \psi_0, v*u) =
  \mathcal{R}(t, \mathcal{R}(T_1, \psi_0, u), v)`.

## Formalization notes

* In `prop:well` (eq. (2.4)), the Duhamel integral kernel writes `\int_0^{t-\tau} u(s)\,ds`
  instead of `\int_\tau^t u(s)\,ds`; the two agree for constant controls, and `controlPropagator`
  uses the exact evolution integral `\int_\tau^t u(r)\,dr`.
* In `prop:well`, Lipschitz stability w.r.t. initial data is stated on the half-open maximal
  existence interval `[0, T)` with a constant independent of the solution norms; on every compact
  subinterval `[0, T_0]` where both mild solutions exist, Grönwall's inequality gives an explicit
  Lipschitz constant depending on
  `\sup_{t \in [0, T_0]} \max(\|\psi(t)\|_{H^s}, \|\tilde{\psi}(t)\|_{H^s})`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped SchwartzMap FourierTransform BesselPotentialSpace ENNReal NNReal Topology

namespace Papers.arxiv_2307_15819

/-! ### Duhamel Mild Solutions, Local Well-Posedness, Stability, and Concatenation -/

/-- Duhamel integrand `-i U(t, \tau) (u_0(\tau) h_{\vec{0}} \psi + \kappa |\psi|^{2p}\psi)`
for the bilinearly controlled nonlinear Schrödinger equation `(NLS)`. -/
@[expose] def nlsRhs (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s) (κ : ℝ) (p : ℕ)
    (ctrl : ControlLaw N) (t τ : ℝ) (ψ : StateSpace N s) : StateSpace N s :=
  (-Complex.I) • controlPropagator N s ctrl t τ
    ((ctrl τ).1 • potentialMulOp N s ψ + nlsNonlin N hs κ p ψ)

theorem nlsRhs_def (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s) (κ : ℝ) (p : ℕ)
    (ctrl : ControlLaw N) (t τ : ℝ) (ψ : StateSpace N s) :
    nlsRhs N hs κ p ctrl t τ ψ =
      (-Complex.I) • controlPropagator N s ctrl t τ
        ((ctrl τ).1 • potentialMulOp N s ψ + nlsNonlin N hs κ p ψ) :=
  rfl

theorem norm_nlsRhs_le (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s) (κ : ℝ) (p : ℕ)
    (ctrl : ControlLaw N) (t τ : ℝ) (ψ : StateSpace N s) :
    ‖nlsRhs N hs κ p ctrl t τ ψ‖ ≤
      |(ctrl τ).1| * ‖potentialMulOp N s‖ * ‖ψ‖ +
        |κ| * algebraConst N hs ^ (2 * p) * ‖ψ‖ ^ (2 * p + 1) := by
  rw [nlsRhs, norm_smul, norm_neg, Complex.norm_I, one_mul, norm_controlPropagator_apply]
  calc ‖(ctrl τ).1 • potentialMulOp N s ψ + nlsNonlin N hs κ p ψ‖
      ≤ ‖(ctrl τ).1 • potentialMulOp N s ψ‖ + ‖nlsNonlin N hs κ p ψ‖ := norm_add_le _ _
    _ ≤ |(ctrl τ).1| * ‖potentialMulOp N s‖ * ‖ψ‖ +
          |κ| * algebraConst N hs ^ (2 * p) * ‖ψ‖ ^ (2 * p + 1) := by
        change ‖((ctrl τ).1 : ℂ) • potentialMulOp N s ψ‖ + ‖nlsNonlin N hs κ p ψ‖ ≤ _
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        gcongr
        · exact (potentialMulOp N s).le_opNorm ψ
        · exact norm_nlsNonlin_le hs κ p ψ

theorem norm_nlsRhs_sub_le (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s) (κ : ℝ) (p : ℕ)
    (ctrl : ControlLaw N) (t τ : ℝ) (ψ φ : StateSpace N s) :
    ‖nlsRhs N hs κ p ctrl t τ ψ - nlsRhs N hs κ p ctrl t τ φ‖ ≤
      (|(ctrl τ).1| * ‖potentialMulOp N s‖ +
        |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) *
          (max ‖ψ‖ ‖φ‖) ^ (2 * p)) * ‖ψ - φ‖ := by
  rw [nlsRhs, nlsRhs, ← smul_sub, ← map_sub, norm_smul, norm_neg, Complex.norm_I, one_mul,
    norm_controlPropagator_apply]
  have hsplit : ((ctrl τ).1 • potentialMulOp N s ψ + nlsNonlin N hs κ p ψ) -
      ((ctrl τ).1 • potentialMulOp N s φ + nlsNonlin N hs κ p φ) =
      (ctrl τ).1 • potentialMulOp N s (ψ - φ) +
        (nlsNonlin N hs κ p ψ - nlsNonlin N hs κ p φ) := by
    change ((ctrl τ).1 : ℂ) • potentialMulOp N s ψ + nlsNonlin N hs κ p ψ -
        (((ctrl τ).1 : ℂ) • potentialMulOp N s φ + nlsNonlin N hs κ p φ) =
        ((ctrl τ).1 : ℂ) • potentialMulOp N s (ψ - φ) +
          (nlsNonlin N hs κ p ψ - nlsNonlin N hs κ p φ)
    rw [map_sub, smul_sub]
    abel
  rw [hsplit]
  calc ‖(ctrl τ).1 • potentialMulOp N s (ψ - φ) + (nlsNonlin N hs κ p ψ - nlsNonlin N hs κ p φ)‖
      ≤ ‖(ctrl τ).1 • potentialMulOp N s (ψ - φ)‖ +
          ‖nlsNonlin N hs κ p ψ - nlsNonlin N hs κ p φ‖ := norm_add_le _ _
    _ ≤ |(ctrl τ).1| * ‖potentialMulOp N s‖ * ‖ψ - φ‖ +
          |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) *
            (max ‖ψ‖ ‖φ‖) ^ (2 * p) * ‖ψ - φ‖ := by
        change ‖((ctrl τ).1 : ℂ) • potentialMulOp N s (ψ - φ)‖ +
            ‖nlsNonlin N hs κ p ψ - nlsNonlin N hs κ p φ‖ ≤ _
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        gcongr
        · exact (potentialMulOp N s).le_opNorm _
        · exact norm_nlsNonlin_sub_le hs κ p ψ φ
    _ = _ := by ring

/-- Mild solution of the bilinearly controlled nonlinear Schrödinger equation `(NLS)` on `[0, T]`
with initial datum `\psi_0 \in H^s(\mathbb{R}^N, \mathbb{C})` (`s > N/2`) and control law `ctrl`
(Proposition 2.1, eq. (2.4)). -/
@[expose] def IsNlsMildSolution (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s) (κ : ℝ) (p : ℕ)
    (ctrl : ControlLaw N) (ψ₀ : StateSpace N s) (T : ℝ) (ψ : ℝ → StateSpace N s) : Prop :=
  0 ≤ T ∧ ContinuousOn ψ (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T,
      ψ t = controlPropagator N s ctrl t 0 ψ₀ +
        ∫ τ in (0 : ℝ)..t, nlsRhs N hs κ p ctrl t τ (ψ τ)

theorem isNlsMildSolution_iff {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 < s} {κ : ℝ} {p : ℕ}
    {ctrl : ControlLaw N} {ψ₀ : StateSpace N s} {T : ℝ} {ψ : ℝ → StateSpace N s} :
    IsNlsMildSolution N hs κ p ctrl ψ₀ T ψ ↔
      0 ≤ T ∧ ContinuousOn ψ (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          ψ t = controlPropagator N s ctrl t 0 ψ₀ +
            ∫ τ in (0 : ℝ)..t, nlsRhs N hs κ p ctrl t τ (ψ τ) :=
  Iff.rfl

theorem IsNlsMildSolution.nonneg {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 < s} {κ : ℝ} {p : ℕ}
    {ctrl : ControlLaw N} {ψ₀ : StateSpace N s} {T : ℝ} {ψ : ℝ → StateSpace N s}
    (hψ : IsNlsMildSolution N hs κ p ctrl ψ₀ T ψ) :
    0 ≤ T :=
  hψ.1

theorem IsNlsMildSolution.continuousOn {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 < s} {κ : ℝ} {p : ℕ}
    {ctrl : ControlLaw N} {ψ₀ : StateSpace N s} {T : ℝ} {ψ : ℝ → StateSpace N s}
    (hψ : IsNlsMildSolution N hs κ p ctrl ψ₀ T ψ) :
    ContinuousOn ψ (Icc 0 T) :=
  hψ.2.1

theorem IsNlsMildSolution.duhamel {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 < s} {κ : ℝ} {p : ℕ}
    {ctrl : ControlLaw N} {ψ₀ : StateSpace N s} {T : ℝ} {ψ : ℝ → StateSpace N s}
    (hψ : IsNlsMildSolution N hs κ p ctrl ψ₀ T ψ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ψ t = controlPropagator N s ctrl t 0 ψ₀ +
      ∫ τ in (0 : ℝ)..t, nlsRhs N hs κ p ctrl t τ (ψ τ) :=
  hψ.2.2 t ht

theorem IsNlsMildSolution.apply_zero {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 < s} {κ : ℝ} {p : ℕ}
    {ctrl : ControlLaw N} {ψ₀ : StateSpace N s} {T : ℝ} {ψ : ℝ → StateSpace N s}
    (hψ : IsNlsMildSolution N hs κ p ctrl ψ₀ T ψ) :
    ψ 0 = ψ₀ := by
  have h0 := hψ.2.2 0 ⟨le_rfl, hψ.1⟩
  simpa using h0

theorem intervalIntegrable_nlsRhs {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (κ : ℝ) (p : ℕ)
    {ctrl : ControlLaw N} {T : ℝ} (hT : 0 ≤ T)
    (hctrl₁ : IntervalIntegrable (fun r ↦ (ctrl r).1) volume 0 T)
    (hctrl₂ : ∀ j : Fin N, IntervalIntegrable (fun r ↦ (ctrl r).2 j) volume 0 T)
    {ψ : ℝ → StateSpace N s} (hψ : ContinuousOn ψ (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun τ ↦ nlsRhs N hs κ p ctrl t τ (ψ τ)) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hcomp_cont : ContinuousOn (fun τ ↦
      controlPropagator N s ctrl t τ (potentialMulOp N s (ψ τ))) (Icc 0 T) := by
    intro τ₀ hτ₀
    have hU_path : Tendsto (fun τ ↦ controlPropagator N s ctrl t τ (potentialMulOp N s (ψ τ₀)))
        (𝓝[Icc 0 T] τ₀) (𝓝 (controlPropagator N s ctrl t τ₀ (potentialMulOp N s (ψ τ₀)))) :=
      (((continuousOn_controlPropagator_apply N s ctrl hT hctrl₂ (potentialMulOp N s (ψ τ₀))).comp
        (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨ht, hτ⟩) τ₀ hτ₀).tendsto
    have hψ_path : Tendsto (fun τ ↦ potentialMulOp N s (ψ τ))
        (𝓝[Icc 0 T] τ₀) (𝓝 (potentialMulOp N s (ψ τ₀))) :=
      (potentialMulOp N s).continuous.continuousAt.tendsto.comp (hψ τ₀ hτ₀)
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ τ : ℝ,
        ‖controlPropagator N s ctrl t τ (potentialMulOp N s (ψ τ)) -
          controlPropagator N s ctrl t τ₀ (potentialMulOp N s (ψ τ₀))‖ ≤
          ‖potentialMulOp N s (ψ τ) - potentialMulOp N s (ψ τ₀)‖ +
          ‖controlPropagator N s ctrl t τ (potentialMulOp N s (ψ τ₀)) -
            controlPropagator N s ctrl t τ₀ (potentialMulOp N s (ψ τ₀))‖ := by
      intro τ
      have htri : controlPropagator N s ctrl t τ (potentialMulOp N s (ψ τ)) -
          controlPropagator N s ctrl t τ₀ (potentialMulOp N s (ψ τ₀)) =
          controlPropagator N s ctrl t τ (potentialMulOp N s (ψ τ) - potentialMulOp N s (ψ τ₀)) +
          (controlPropagator N s ctrl t τ (potentialMulOp N s (ψ τ₀)) -
            controlPropagator N s ctrl t τ₀ (potentialMulOp N s (ψ τ₀))) := by
        rw [map_sub]
        abel
      rw [htri]
      exact (norm_add_le _ _).trans_eq (by rw [norm_controlPropagator_apply])
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hψ_path).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hU_path)
  have hnonlin_cont : ContinuousOn (fun τ ↦
      controlPropagator N s ctrl t τ (nlsNonlin N hs κ p (ψ τ))) (Icc 0 T) := by
    intro τ₀ hτ₀
    have hU_path : Tendsto (fun τ ↦ controlPropagator N s ctrl t τ (nlsNonlin N hs κ p (ψ τ₀)))
        (𝓝[Icc 0 T] τ₀) (𝓝 (controlPropagator N s ctrl t τ₀ (nlsNonlin N hs κ p (ψ τ₀)))) :=
      (((continuousOn_controlPropagator_apply N s ctrl hT hctrl₂ (nlsNonlin N hs κ p (ψ τ₀))).comp
        (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨ht, hτ⟩) τ₀ hτ₀).tendsto
    have hnl_lim : Tendsto (fun τ ↦ nlsNonlin N hs κ p (ψ τ))
        (𝓝[Icc 0 T] τ₀) (𝓝 (nlsNonlin N hs κ p (ψ τ₀))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hψ_lim := hψ τ₀ hτ₀
      obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ᶠ τ in 𝓝[Icc 0 T] τ₀, max ‖ψ τ‖ ‖ψ τ₀‖ ≤ M := by
        have hn : Tendsto (fun τ ↦ ‖ψ τ‖) (𝓝[Icc 0 T] τ₀) (𝓝 ‖ψ τ₀‖) :=
          continuous_norm.continuousAt.tendsto.comp hψ_lim
        refine ⟨‖ψ τ₀‖ + 1, ?_⟩
        filter_upwards [(tendsto_order.mp hn).2 (‖ψ τ₀‖ + 1) (by linarith)] with τ hτ
        exact max_le hτ.le (by linarith)
      have hbound : ∀ᶠ τ in 𝓝[Icc 0 T] τ₀,
          ‖nlsNonlin N hs κ p (ψ τ) - nlsNonlin N hs κ p (ψ τ₀)‖ ≤
            |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) * M ^ (2 * p) *
              ‖ψ τ - ψ τ₀‖ := by
        filter_upwards [hM] with τ hτM
        refine (norm_nlsNonlin_sub_le hs κ p (ψ τ) (ψ τ₀)).trans ?_
        have hM0 : 0 ≤ M := le_trans (le_max_of_le_right (norm_nonneg _)) hτM
        have ha := (pos_algebraConst N hs).le
        have hp2 : (0 : ℝ) ≤ 2 * (p : ℝ) + 1 := by positivity
        gcongr
      refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hbound ?_
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hψ_lim).const_mul _
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ τ : ℝ,
        ‖controlPropagator N s ctrl t τ (nlsNonlin N hs κ p (ψ τ)) -
          controlPropagator N s ctrl t τ₀ (nlsNonlin N hs κ p (ψ τ₀))‖ ≤
          ‖nlsNonlin N hs κ p (ψ τ) - nlsNonlin N hs κ p (ψ τ₀)‖ +
          ‖controlPropagator N s ctrl t τ (nlsNonlin N hs κ p (ψ τ₀)) -
            controlPropagator N s ctrl t τ₀ (nlsNonlin N hs κ p (ψ τ₀))‖ := by
      intro τ
      have htri : controlPropagator N s ctrl t τ (nlsNonlin N hs κ p (ψ τ)) -
          controlPropagator N s ctrl t τ₀ (nlsNonlin N hs κ p (ψ τ₀)) =
          controlPropagator N s ctrl t τ (nlsNonlin N hs κ p (ψ τ) - nlsNonlin N hs κ p (ψ τ₀)) +
          (controlPropagator N s ctrl t τ (nlsNonlin N hs κ p (ψ τ₀)) -
            controlPropagator N s ctrl t τ₀ (nlsNonlin N hs κ p (ψ τ₀))) := by
        rw [map_sub]
        abel
      rw [htri]
      exact (norm_add_le _ _).trans_eq (by rw [norm_controlPropagator_apply])
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hnl_lim).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hU_path)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Icc 0 T,
      ‖controlPropagator N s ctrl t τ (potentialMulOp N s (ψ τ))‖ ≤ B ∧
      ‖controlPropagator N s ctrl t τ (nlsNonlin N hs κ p (ψ τ))‖ ≤ B := by
    have hcomp_c : IsCompact (Icc (0 : ℝ) T) := isCompact_Icc
    obtain ⟨B₁, hB₁⟩ := hcomp_c.exists_bound_of_continuousOn hcomp_cont
    obtain ⟨B₂, hB₂⟩ := hcomp_c.exists_bound_of_continuousOn hnonlin_cont
    refine ⟨max 0 (max B₁ B₂), le_max_left _ _, fun τ hτ ↦ ⟨?_, ?_⟩⟩
    · exact (hB₁ τ hτ).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hB₂ τ hτ).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h1_int : IntegrableOn (fun τ ↦
      (-Complex.I) • ((ctrl τ).1 • controlPropagator N s ctrl t τ (potentialMulOp N s (ψ τ))))
      (Ioc 0 t) := by
    have haes : AEStronglyMeasurable (fun τ ↦
        (-Complex.I) • ((ctrl τ).1 • controlPropagator N s ctrl t τ (potentialMulOp N s (ψ τ))))
        (volume.restrict (Ioc 0 t)) := by
      have haes_c : AEStronglyMeasurable (fun τ ↦
          (-Complex.I) • (((ctrl τ).1 : ℂ) •
            controlPropagator N s ctrl t τ (potentialMulOp N s (ψ τ))))
          (volume.restrict (Ioc 0 t)) := by
        refine AEStronglyMeasurable.const_smul ?_ (-Complex.I)
        have hfst : AEStronglyMeasurable (fun τ ↦ ((ctrl τ).1 : ℂ)) (volume.restrict (Ioc 0 t)) :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable
            (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
              hctrl₁).aestronglyMeasurable.mono_set (Ioc_subset_Ioc_right ht.2))
        exact hfst.smul ((hcomp_cont.mono hsub).aestronglyMeasurable measurableSet_Ioc)
      exact haes_c
    have hnorm_T : IntegrableOn (fun τ ↦ ‖(ctrl τ).1‖) (Ioc 0 T) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hctrl₁).norm
    have hdom : IntegrableOn (fun τ ↦ |(ctrl τ).1| * B) (Ioc 0 t) :=
      (hnorm_T.mono_set (Ioc_subset_Ioc_right ht.2)).mul_const B
    refine hdom.mono' haes (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_)
    change ‖(-Complex.I) • (((ctrl τ).1 : ℂ) •
        controlPropagator N s ctrl t τ (potentialMulOp N s (ψ τ)))‖ ≤ _
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, norm_smul,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB.2 τ (hsub hτ)).1 (abs_nonneg _)
  have h2_int : IntegrableOn (fun τ ↦
      (-Complex.I) • controlPropagator N s ctrl t τ (nlsNonlin N hs κ p (ψ τ))) (Ioc 0 t) :=
    Integrable.smul (-Complex.I)
      (IntegrableOn.mono_set (hnonlin_cont.integrableOn_Icc (μ := volume))
        ((Ioc_subset_Ioc_right ht.2).trans Ioc_subset_Icc_self))
  refine (h1_int.add h2_int).congr_fun (fun τ _ ↦ ?_) measurableSet_Ioc
  rw [Pi.add_apply, nlsRhs_def, map_add, smul_add]
  congr 1
  change (-Complex.I) • (((ctrl τ).1 : ℂ) •
      controlPropagator N s ctrl t τ (potentialMulOp N s (ψ τ))) =
    (-Complex.I) • controlPropagator N s ctrl t τ (((ctrl τ).1 : ℂ) • potentialMulOp N s (ψ τ))
  rw [map_smul]

/-- **Lipschitz stability w.r.t. initial data (Proposition 2.1, `prop:well`).**
If `\psi, \tilde{\psi}` are mild solutions of `(NLS)` on `[0, T]` with initial data `\psi_0,
\tilde{\psi}_0`, uniform norm bound `M`, and `|(ctrl \tau)_0| \le M_0`, then
`\|\psi(t) - \tilde{\psi}(t)\|_{H^s} \le \exp((M_0 \|h_{\vec{0}}\| + L) T)
\|\psi_0 - \tilde{\psi}_0\|_{H^s}` for all `t \in [0, T]`. -/
theorem isNlsMildSolution_lipschitz_of_bound {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 < s} {κ : ℝ}
    {p : ℕ} {ctrl : ControlLaw N} {ψ₀ φ₀ : StateSpace N s} {T : ℝ}
    (hctrl₁ : IntervalIntegrable (fun r ↦ (ctrl r).1) volume 0 T)
    (hctrl₂ : ∀ j : Fin N, IntervalIntegrable (fun r ↦ (ctrl r).2 j) volume 0 T)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hctrl_bd : ∀ τ ∈ Icc 0 T, |(ctrl τ).1| ≤ M₀)
    {ψ φ : ℝ → StateSpace N s}
    (hψ : IsNlsMildSolution N hs κ p ctrl ψ₀ T ψ)
    (hφ : IsNlsMildSolution N hs κ p ctrl φ₀ T φ)
    {M : ℝ} (hM : ∀ t ∈ Icc 0 T, max ‖ψ t‖ ‖φ t‖ ≤ M) :
    ∀ t ∈ Icc 0 T,
      ‖ψ t - φ t‖ ≤
        Real.exp ((M₀ * ‖potentialMulOp N s‖ +
          |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) * (max 0 M) ^ (2 * p)) * t) *
          ‖ψ₀ - φ₀‖ := by
  have hT := hψ.1
  let L : ℝ := |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) * (max 0 M) ^ (2 * p)
  let K : ℝ := M₀ * ‖potentialMulOp N s‖ + L
  have hK0 : 0 ≤ K := by
    dsimp only [K, L]
    have ha := (pos_algebraConst N hs).le
    have hp2 : (0 : ℝ) ≤ 2 * (p : ℝ) + 1 := by positivity
    positivity
  have hdiff_cont : ContinuousOn (fun t ↦ ‖ψ t - φ t‖) (Icc 0 T) :=
    continuous_norm.comp_continuousOn (hψ.2.1.sub hφ.2.1)
  have hint_bound : ∀ t ∈ Icc 0 T,
      ‖ψ t - φ t‖ ≤ ‖ψ₀ - φ₀‖ + K * ∫ τ in (0 : ℝ)..t, ‖ψ τ - φ τ‖ := by
    intro t ht
    rw [hψ.2.2 t ht, hφ.2.2 t ht]
    have h1 := intervalIntegrable_nlsRhs hs κ p hT hctrl₁ hctrl₂ hψ.2.1 ht
    have h2 := intervalIntegrable_nlsRhs hs κ p hT hctrl₁ hctrl₂ hφ.2.1 ht
    have hsplit : (controlPropagator N s ctrl t 0 ψ₀ +
        ∫ τ in (0 : ℝ)..t, nlsRhs N hs κ p ctrl t τ (ψ τ)) -
        (controlPropagator N s ctrl t 0 φ₀ +
        ∫ τ in (0 : ℝ)..t, nlsRhs N hs κ p ctrl t τ (φ τ)) =
        controlPropagator N s ctrl t 0 (ψ₀ - φ₀) +
        ∫ τ in (0 : ℝ)..t, (nlsRhs N hs κ p ctrl t τ (ψ τ) - nlsRhs N hs κ p ctrl t τ (φ τ)) := by
      rw [add_sub_add_comm, ← map_sub (controlPropagator N s ctrl t 0) ψ₀ φ₀,
        ← intervalIntegral.integral_sub h1 h2]
    rw [hsplit]
    calc ‖controlPropagator N s ctrl t 0 (ψ₀ - φ₀) +
            ∫ τ in (0 : ℝ)..t, (nlsRhs N hs κ p ctrl t τ (ψ τ) - nlsRhs N hs κ p ctrl t τ (φ τ))‖
        ≤ ‖controlPropagator N s ctrl t 0 (ψ₀ - φ₀)‖ +
            ‖∫ τ in (0 : ℝ)..t,
              (nlsRhs N hs κ p ctrl t τ (ψ τ) - nlsRhs N hs κ p ctrl t τ (φ τ))‖ :=
          norm_add_le _ _
      _ ≤ ‖ψ₀ - φ₀‖ +
            ∫ τ in (0 : ℝ)..t,
              ‖nlsRhs N hs κ p ctrl t τ (ψ τ) - nlsRhs N hs κ p ctrl t τ (φ τ)‖ := by
          rw [norm_controlPropagator_apply]
          gcongr
          exact intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ‖ψ₀ - φ₀‖ + ∫ τ in (0 : ℝ)..t, K * ‖ψ τ - φ τ‖ := by
          gcongr
          refine intervalIntegral.integral_mono_on ht.1 (h1.sub h2).norm
            (((hdiff_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
              ht.1).const_mul K)
            fun τ hτ ↦ ?_
          have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
          refine (norm_nlsRhs_sub_le N hs κ p ctrl t τ (ψ τ) (φ τ)).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hbd := hctrl_bd τ hτT
          have hm := (hM τ hτT).trans (le_max_right 0 M)
          have hm0 : 0 ≤ max ‖ψ τ‖ ‖φ τ‖ := le_max_of_le_left (norm_nonneg _)
          have ha := (pos_algebraConst N hs).le
          have hp2 : (0 : ℝ) ≤ 2 * (p : ℝ) + 1 := by positivity
          dsimp only [K, L]
          gcongr
      _ = ‖ψ₀ - φ₀‖ + K * ∫ τ in (0 : ℝ)..t, ‖ψ τ - φ τ‖ := by
          rw [intervalIntegral.integral_const_mul]
  intro t ht
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hdiff_cont hK0 hint_bound t ht
  simpa only [sub_zero, mul_comm ‖ψ₀ - φ₀‖] using hgr

/-- **Uniqueness of mild solutions (Proposition 2.1, `prop:well`).**
Any two mild solutions of `(NLS)` on `[0, T]` with the same initial datum `\psi_0` and
interval-integrable control law `ctrl` coincide on `[0, T]`. -/
theorem isNlsMildSolution_unique {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 < s} {κ : ℝ} {p : ℕ}
    {ctrl : ControlLaw N} {ψ₀ : StateSpace N s} {T : ℝ}
    (hctrl₁ : IntervalIntegrable (fun r ↦ (ctrl r).1) volume 0 T)
    (hctrl₂ : ∀ j : Fin N, IntervalIntegrable (fun r ↦ (ctrl r).2 j) volume 0 T)
    {ψ φ : ℝ → StateSpace N s}
    (hψ : IsNlsMildSolution N hs κ p ctrl ψ₀ T ψ)
    (hφ : IsNlsMildSolution N hs κ p ctrl ψ₀ T φ) :
    EqOn ψ φ (Icc 0 T) := by
  have hT := hψ.1
  have hdiff_cont : ContinuousOn (fun t ↦ ‖ψ t - φ t‖) (Icc 0 T) :=
    continuous_norm.comp_continuousOn (hψ.2.1.sub hφ.2.1)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, max ‖ψ t‖ ‖φ t‖ ≤ M := by
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.2.1
    obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.2.1
    refine ⟨max 0 (max B₁ B₂), le_max_left _ _, fun t ht ↦ max_le ?_ ?_⟩
    · exact (hB₁ t ht).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hB₂ t ht).trans ((le_max_right _ _).trans (le_max_right _ _))
  let L : ℝ := |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) * M ^ (2 * p)
  have hL0 : 0 ≤ L := by
    dsimp only [L]
    have ha := (pos_algebraConst N hs).le
    have hp2 : (0 : ℝ) ≤ 2 * (p : ℝ) + 1 := by positivity
    have hM0 := hM.1
    positivity
  by_contra hnot
  simp only [EqOn, not_forall] at hnot
  obtain ⟨t_bad, ht_bad, hne_bad⟩ := hnot
  let S_bad : Set ℝ := {t ∈ Icc 0 T | ψ t ≠ φ t}
  have hS_ne : S_bad.Nonempty := ⟨t_bad, ht_bad, hne_bad⟩
  let t₀ := sInf S_bad
  have hS_bdd : BddBelow S_bad := ⟨(0 : ℝ), fun x (hx : x ∈ Icc 0 T ∧ ψ x ≠ φ x) ↦ hx.1.1⟩
  have ht₀_le_T : t₀ ≤ T :=
    (csInf_le hS_bdd (show t_bad ∈ S_bad from ⟨ht_bad, hne_bad⟩)).trans ht_bad.2
  have h0_le_t₀ : (0 : ℝ) ≤ t₀ := le_csInf (a := (0 : ℝ)) hS_ne fun x hx ↦ hx.1.1
  have heq_before : ∀ r ∈ Ico 0 t₀, ψ r = φ r := by
    intro r hr
    by_contra hne
    have hle : t₀ ≤ r := csInf_le hS_bdd ⟨⟨hr.1, hr.2.le.trans ht₀_le_T⟩, hne⟩
    linarith [hr.2]
  have heq_t₀ : ψ t₀ = φ t₀ := by
    rcases eq_or_lt_of_le h0_le_t₀ with h0 | hpos
    · rw [← h0, hψ.apply_zero, hφ.apply_zero]
    · have hsub_ioo : Ioo 0 t₀ ⊆ Icc 0 T :=
        Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht₀_le_T)
      have hlim1 : Tendsto ψ (𝓝[<] t₀) (𝓝 (ψ t₀)) := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT hpos]
        exact (hψ.2.1 t₀ ⟨h0_le_t₀, ht₀_le_T⟩).tendsto.mono_left (nhdsWithin_mono _ hsub_ioo)
      have hlim2 : Tendsto φ (𝓝[<] t₀) (𝓝 (φ t₀)) := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT hpos]
        exact (hφ.2.1 t₀ ⟨h0_le_t₀, ht₀_le_T⟩).tendsto.mono_left (nhdsWithin_mono _ hsub_ioo)
      have hev : ψ =ᶠ[𝓝[<] t₀] φ := by
        filter_upwards [Ioo_mem_nhdsLT hpos] with r hr
        exact heq_before r ⟨hr.1.le, hr.2⟩
      exact tendsto_nhds_unique hlim1 (hlim2.congr' hev.symm)
  have ht₀_lt_T : t₀ < T := by
    rcases eq_or_lt_of_le ht₀_le_T with heqT | hlt
    · exfalso
      obtain ⟨r, hr, hne⟩ := hS_ne
      rw [heqT] at heq_before heq_t₀
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · exact hne heq_t₀
      · exact hne (heq_before r ⟨hr.1, hlt⟩)
    · exact hlt
  let w : ℝ → ℝ := fun τ ↦ |(ctrl τ).1| * ‖potentialMulOp N s‖ + L
  have hw_int : IntervalIntegrable w volume 0 T :=
    (hctrl₁.norm.mul_const _).add intervalIntegrable_const
  have hprim_cont : ContinuousOn (fun t ↦ ∫ τ in t₀..t, w τ) (Icc t₀ T) := by
    have hw_sub : IntervalIntegrable w volume t₀ T :=
      hw_int.mono_set
        (by rw [uIcc_of_le hT, uIcc_of_le ht₀_le_T]; exact Icc_subset_Icc_left h0_le_t₀)
    have hw_icc : IntegrableOn w (Icc t₀ T) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀_le_T).mp hw_sub).congr_set_ae
        Ioc_ae_eq_Icc.symm
    have hp := intervalIntegral.continuousOn_primitive_interval (f := w) (μ := volume)
      (a := t₀) (b := T) (by rwa [uIcc_of_le ht₀_le_T])
    rwa [uIcc_of_le ht₀_le_T] at hp
  have hprim0 : (fun t ↦ ∫ τ in t₀..t, w τ) t₀ = 0 := intervalIntegral.integral_same
  have hnhds := (tendsto_order.mp (hprim_cont t₀ ⟨le_rfl, ht₀_le_T⟩).tendsto).2 (1 / 2 : ℝ)
    (by norm_num [hprim0])
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hnhds
  let t₁ := min T (t₀ + δ / 2)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt_T (by linarith)
  have ht₁_le_T : t₁ ≤ T := min_le_left _ _
  have hw_half : ∫ τ in t₀..t₁, w τ ≤ 1 / 2 := by
    have hmem : t₁ ∈ Icc t₀ T := ⟨ht₀_lt_t₁.le, ht₁_le_T⟩
    have hdist : dist t₁ t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₀_lt_t₁)]
      linarith [min_le_right T (t₀ + δ / 2)]
    exact (hδ_prop ⟨Metric.mem_ball.mpr hdist, hmem⟩).le
  obtain ⟨t_max, ht_max, hB_eq⟩ := isCompact_Icc.exists_isMaxOn
    ⟨t₀, le_rfl, ht₀_lt_t₁.le⟩ (hdiff_cont.mono (Icc_subset_Icc h0_le_t₀ ht₁_le_T))
  let B₀ := ‖ψ t_max - φ t_max‖
  have hB₀ : 0 ≤ B₀ := norm_nonneg _
  have hstep : ∀ t ∈ Icc t₀ t₁, ‖ψ t - φ t‖ ≤ (1 / 2 : ℝ) * B₀ := by
    intro t ht
    have htT : t ∈ Icc 0 T := ⟨h0_le_t₀.trans ht.1, ht.2.trans ht₁_le_T⟩
    rw [hψ.2.2 t htT, hφ.2.2 t htT]
    have h1 := intervalIntegrable_nlsRhs hs κ p hT hctrl₁ hctrl₂ hψ.2.1 htT
    have h2 := intervalIntegrable_nlsRhs hs κ p hT hctrl₁ hctrl₂ hφ.2.1 htT
    have hsplit : (controlPropagator N s ctrl t 0 ψ₀ +
        ∫ τ in (0 : ℝ)..t, nlsRhs N hs κ p ctrl t τ (ψ τ)) -
        (controlPropagator N s ctrl t 0 ψ₀ +
        ∫ τ in (0 : ℝ)..t, nlsRhs N hs κ p ctrl t τ (φ τ)) =
        ∫ τ in (0 : ℝ)..t, (nlsRhs N hs κ p ctrl t τ (ψ τ) - nlsRhs N hs κ p ctrl t τ (φ τ)) := by
      rw [add_sub_add_comm, sub_self, zero_add, ← intervalIntegral.integral_sub h1 h2]
    rw [hsplit]
    have hsub1 : IntervalIntegrable
        (fun τ ↦ nlsRhs N hs κ p ctrl t τ (ψ τ) - nlsRhs N hs κ p ctrl t τ (φ τ)) volume 0 t₀ :=
      (h1.sub h2).mono_set
        (by rw [uIcc_of_le htT.1, uIcc_of_le h0_le_t₀]; exact Icc_subset_Icc_right ht.1)
    have hsub2 : IntervalIntegrable
        (fun τ ↦ nlsRhs N hs κ p ctrl t τ (ψ τ) - nlsRhs N hs κ p ctrl t τ (φ τ)) volume t₀ t :=
      (h1.sub h2).mono_set
        (by rw [uIcc_of_le htT.1, uIcc_of_le ht.1]; exact Icc_subset_Icc_left h0_le_t₀)
    have hzero : ∫ τ in (0 : ℝ)..t₀,
        (nlsRhs N hs κ p ctrl t τ (ψ τ) - nlsRhs N hs κ p ctrl t τ (φ τ)) = 0 := by
      rw [intervalIntegral.integral_of_le h0_le_t₀]
      refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
      have heqτ : ψ τ = φ τ := by
        rcases eq_or_lt_of_le hτ.2 with rfl | hlt
        · exact heq_t₀
        · exact heq_before τ ⟨hτ.1.le, hlt⟩
      simp [heqτ]
    rw [← intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2, hzero, zero_add]
    have hw_sub : IntervalIntegrable w volume t₀ t :=
      hw_int.mono_set (by rw [uIcc_of_le hT, uIcc_of_le ht.1]; exact Icc_subset_Icc h0_le_t₀ htT.2)
    calc ‖∫ τ in t₀..t, (nlsRhs N hs κ p ctrl t τ (ψ τ) - nlsRhs N hs κ p ctrl t τ (φ τ))‖
        ≤ ∫ τ in t₀..t,
            ‖nlsRhs N hs κ p ctrl t τ (ψ τ) - nlsRhs N hs κ p ctrl t τ (φ τ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ τ in t₀..t, w τ * B₀ := by
          refine intervalIntegral.integral_mono_on ht.1 hsub2.norm (hw_sub.mul_const B₀)
            fun τ hτ ↦ ?_
          have hτT : τ ∈ Icc 0 T := ⟨h0_le_t₀.trans hτ.1, hτ.2.trans htT.2⟩
          refine (norm_nlsRhs_sub_le N hs κ p ctrl t τ (ψ τ) (φ τ)).trans ?_
          have ha := (pos_algebraConst N hs).le
          have hp2 : (0 : ℝ) ≤ 2 * (p : ℝ) + 1 := by positivity
          have hm := hM.2 τ hτT
          have hm0 : 0 ≤ max ‖ψ τ‖ ‖φ τ‖ := le_max_of_le_left (norm_nonneg _)
          have hτB : ‖ψ τ - φ τ‖ ≤ B₀ := hB_eq ⟨hτ.1, hτ.2.trans ht.2⟩
          dsimp only [w, L]
          gcongr
      _ = (∫ τ in t₀..t, w τ) * B₀ := intervalIntegral.integral_mul_const _ _
      _ ≤ (∫ τ in t₀..t₁, w τ) * B₀ := by
          refine mul_le_mul_of_nonneg_right ?_ hB₀
          have hw_tt1 : IntervalIntegrable w volume t t₁ :=
            hw_int.mono_set
              (by rw [uIcc_of_le hT, uIcc_of_le ht.2]; exact Icc_subset_Icc htT.1 ht₁_le_T)
          have hnn : 0 ≤ ∫ τ in t..t₁, w τ := by
            refine intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ ?_
            dsimp only [w]
            positivity
          linarith [intervalIntegral.integral_add_adjacent_intervals hw_sub hw_tt1]
      _ ≤ (1 / 2 : ℝ) * B₀ := mul_le_mul_of_nonneg_right hw_half hB₀
  have hB_le : B₀ ≤ (1 / 2 : ℝ) * B₀ := hstep t_max ht_max
  have hB₀_zero : B₀ = 0 := by linarith
  have heq_t₀t₁ : ∀ t ∈ Icc t₀ t₁, ψ t = φ t := by
    intro t ht
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    exact (hB_eq ht).trans_eq hB₀_zero
  have ht₁_le_sInf : t₁ ≤ t₀ := by
    refine le_csInf hS_ne fun r hr ↦ ?_
    by_contra hr_lt
    push Not at hr_lt
    rcases lt_or_ge r t₀ with hlt | hge
    · exact hr.2 (heq_before r ⟨hr.1.1, hlt⟩)
    · exact hr.2 (heq_t₀t₁ r ⟨hge, hr_lt.le⟩)
  linarith

/-- **Local-in-time existence of mild solutions (Proposition 2.1, `prop:well`).**
For any `\psi_0 \in H^s(\mathbb{R}^N, \mathbb{C})` (`s > N/2`) and interval-integrable control
`ctrl` on `[0, T_{\max}]` (`T_{\max} > 0`), there exists `T \in (0, T_{\max}]` and a mild
solution `\psi` on `[0, T]`. -/
theorem exists_isNlsMildSolution {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (κ : ℝ) (p : ℕ)
    {ctrl : ControlLaw N} {T_max : ℝ} (hT_max : 0 < T_max)
    (hctrl₁ : IntervalIntegrable (fun r ↦ (ctrl r).1) volume 0 T_max)
    (hctrl₂ : ∀ j : Fin N, IntervalIntegrable (fun r ↦ (ctrl r).2 j) volume 0 T_max)
    (ψ₀ : StateSpace N s) :
    ∃ T : ℝ, 0 < T ∧ T ≤ T_max ∧ ∃ ψ : ℝ → StateSpace N s,
      IsNlsMildSolution N hs κ p ctrl ψ₀ T ψ := by
  let R : ℝ := ‖ψ₀‖ + 1
  have hR1 : 1 ≤ R := by linarith [norm_nonneg ψ₀]
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  let L : ℝ := |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) * R ^ (2 * p)
  let Bnl : ℝ := |κ| * algebraConst N hs ^ (2 * p) * R ^ (2 * p + 1)
  let w : ℝ → ℝ := fun τ ↦ |(ctrl τ).1| * ‖potentialMulOp N s‖ + max L Bnl
  have hw_nonneg : ∀ τ, 0 ≤ w τ := fun τ ↦ by
    have ha := (pos_algebraConst N hs).le
    have hp2 : (0 : ℝ) ≤ 2 * (p : ℝ) + 1 := by positivity
    have hL : 0 ≤ L := by
      dsimp only [L]
      positivity
    have hB : 0 ≤ Bnl := by
      dsimp only [Bnl]
      positivity
    have h1 : 0 ≤ |(ctrl τ).1| * ‖potentialMulOp N s‖ := by positivity
    have h2 : 0 ≤ max L Bnl := le_max_of_le_left hL
    dsimp only [w]
    linarith
  have hw_int : IntervalIntegrable w volume 0 T_max :=
    (hctrl₁.norm.mul_const _).add intervalIntegrable_const
  have hprim_cont : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, w τ) (Icc 0 T_max) := by
    have hw_icc : IntegrableOn w (Icc 0 T_max) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT_max.le).mp hw_int).congr_set_ae
        Ioc_ae_eq_Icc.symm
    have hp := intervalIntegral.continuousOn_primitive_interval (f := w) (μ := volume)
      (a := 0) (b := T_max) (by rwa [uIcc_of_le hT_max.le])
    rwa [uIcc_of_le hT_max.le] at hp
  have hprim0 : (fun t ↦ ∫ τ in (0 : ℝ)..t, w τ) 0 = 0 := intervalIntegral.integral_same
  have hnhds := (tendsto_order.mp (hprim_cont 0 ⟨le_rfl, hT_max.le⟩).tendsto).2 (1 / (2 * R) : ℝ)
    (by simp only [intervalIntegral.integral_same]; positivity)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hnhds
  let T := min T_max (δ / 2)
  have hT_pos : 0 < T := lt_min hT_max (half_pos hδ)
  have hT_le : T ≤ T_max := min_le_left _ _
  have hw_half : ∫ τ in (0 : ℝ)..T, w τ ≤ 1 / (2 * R) := by
    have hmem : T ∈ Icc 0 T_max := ⟨hT_pos.le, hT_le⟩
    have hdist : dist T 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hT_pos]
      linarith [min_le_right T_max (δ / 2)]
    exact (hδ_prop ⟨Metric.mem_ball.mpr hdist, hmem⟩).le
  have hw_half_le : ∫ τ in (0 : ℝ)..T, w τ ≤ 1 / 2 :=
    hw_half.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hctrl₁_T : IntervalIntegrable (fun r ↦ (ctrl r).1) volume 0 T :=
    hctrl₁.mono_set
      (by rw [uIcc_of_le hT_max.le, uIcc_of_le hT_pos.le]; exact Icc_subset_Icc_right hT_le)
  have hctrl₂_T : ∀ j : Fin N, IntervalIntegrable (fun r ↦ (ctrl r).2 j) volume 0 T := fun j ↦
    (hctrl₂ j).mono_set
      (by rw [uIcc_of_le hT_max.le, uIcc_of_le hT_pos.le]; exact Icc_subset_Icc_right hT_le)
  have hw_int_T : IntervalIntegrable w volume 0 T :=
    hw_int.mono_set
      (by rw [uIcc_of_le hT_max.le, uIcc_of_le hT_pos.le]; exact Icc_subset_Icc_right hT_le)
  -- Closed ball of radius `R` in `C(Icc 0 T, StateSpace N s)`.
  let Ball : Set C(Icc 0 T, StateSpace N s) := {f | ∀ t : Icc 0 T, ‖f t‖ ≤ R}
  have hBall_closed : IsClosed Ball := by
    simp only [Ball, Set.ofPred_forall]
    exact isClosed_iInter fun t ↦
      isClosed_le (continuous_norm.comp (continuous_eval_const t)) continuous_const
  have hBall_complete : CompleteSpace Ball := hBall_closed.completeSpace_coe
  let f₀ : C(Icc 0 T, StateSpace N s) := ContinuousMap.const (Icc 0 T) ψ₀
  have hf₀_mem : f₀ ∈ Ball := fun _ ↦ by simp [f₀, R]
  -- Extend any `f : C(Icc 0 T, StateSpace N s)` to `ℝ → StateSpace N s` by clamping to `[0, T]`.
  let clamp : ℝ → Icc 0 T := fun r ↦
    ⟨max 0 (min T r), le_max_left _ _, max_le hT_pos.le (min_le_left _ _)⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hclamp_mem : ∀ {r : ℝ} (hr : r ∈ Icc 0 T), clamp r = ⟨r, hr⟩ := fun hr ↦ by
    ext
    simp [clamp, min_eq_right hr.2, max_eq_right hr.1]
  let extFn : C(Icc 0 T, StateSpace N s) → ℝ → StateSpace N s := fun f r ↦ f (clamp r)
  have hext_cont : ∀ f : C(Icc 0 T, StateSpace N s), ContinuousOn (extFn f) (Icc 0 T) := fun f ↦
    (f.continuous.comp hclamp_cont).continuousOn
  have hext_norm : ∀ (f : Ball) (r : ℝ), ‖extFn f.1 r‖ ≤ R := fun f r ↦ f.2 (clamp r)
  -- Define the Picard map on `C(Icc 0 T, StateSpace N s)`.
  let picardRaw : C(Icc 0 T, StateSpace N s) → ℝ → StateSpace N s := fun f t ↦
    controlPropagator N s ctrl t 0 ψ₀ +
      ∫ τ in (0 : ℝ)..t, nlsRhs N hs κ p ctrl t τ (extFn f τ)
  -- Key evolution-integral splitting identity for `picardRaw`.
  have hsplit_ev : ∀ (f : C(Icc 0 T, StateSpace N s)) {t₁ t₂ : ℝ},
      t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T → t₁ ≤ t₂ →
      picardRaw f t₂ = controlPropagator N s ctrl t₂ t₁ (picardRaw f t₁) +
        ∫ τ in t₁..t₂, nlsRhs N hs κ p ctrl t₂ τ (extFn f τ) := by
    intro f t₁ t₂ ht₁ ht₂ h12
    dsimp only [picardRaw]
    have hint_f := intervalIntegrable_nlsRhs hs κ p hT_pos.le hctrl₁_T hctrl₂_T (hext_cont f) ht₂
    have hint_01 :
        IntervalIntegrable (fun τ ↦ nlsRhs N hs κ p ctrl t₂ τ (extFn f τ)) volume 0 t₁ :=
      hint_f.mono_set (by rw [uIcc_of_le ht₂.1, uIcc_of_le ht₁.1]; exact Icc_subset_Icc_right h12)
    have hint_12 :
        IntervalIntegrable (fun τ ↦ nlsRhs N hs κ p ctrl t₂ τ (extFn f τ)) volume t₁ t₂ :=
      hint_f.mono_set (by rw [uIcc_of_le ht₂.1, uIcc_of_le h12]; exact Icc_subset_Icc_left ht₁.1)
    have hint_f1 := intervalIntegrable_nlsRhs hs κ p hT_pos.le hctrl₁_T hctrl₂_T (hext_cont f) ht₁
    have hcomp0 : controlPropagator N s ctrl t₂ t₁ (controlPropagator N s ctrl t₁ 0 ψ₀) =
        controlPropagator N s ctrl t₂ 0 ψ₀ := by
      rw [← ContinuousLinearMap.comp_apply, controlPropagator_comp]
      intro j
      refine (hctrl₂_T j).mono_set ?_
      rw [uIcc_of_le hT_pos.le,
        min_eq_right (le_min ht₂.1 ht₁.1), uIcc_of_le (le_max_right _ _)]
      exact Icc_subset_Icc_right (max_le (max_le ht₂.2 ht₁.2) hT_pos.le)
    have hcomp_int :
        controlPropagator N s ctrl t₂ t₁
            (∫ τ in (0 : ℝ)..t₁, nlsRhs N hs κ p ctrl t₁ τ (extFn f τ)) =
          ∫ τ in (0 : ℝ)..t₁, nlsRhs N hs κ p ctrl t₂ τ (extFn f τ) := by
      rw [← (controlPropagator N s ctrl t₂ t₁).intervalIntegral_comp_comm hint_f1]
      refine intervalIntegral.integral_congr_ae (.of_forall fun τ hτ ↦ ?_)
      rw [uIoc_of_le ht₁.1] at hτ
      dsimp only [nlsRhs]
      rw [map_smul, ← ContinuousLinearMap.comp_apply, controlPropagator_comp]
      intro j
      refine (hctrl₂_T j).mono_set ?_
      have hmin : min (min t₂ t₁) τ = τ :=
        min_eq_right (le_min (hτ.2.trans h12) hτ.2)
      have hmax : max (max t₂ t₁) τ = t₂ := by
        simp only [max_eq_left h12, max_eq_left (hτ.2.trans h12)]
      rw [hmin, hmax, uIcc_of_le hT_pos.le, uIcc_of_le (hτ.2.trans h12)]
      exact Icc_subset_Icc hτ.1.le ht₂.2
    rw [map_add, hcomp0, hcomp_int,
      ← intervalIntegral.integral_add_adjacent_intervals hint_01 hint_12]
    abel
  -- Continuity of `picardRaw f` on `Icc 0 T` for `f : Ball`.
  have hpicard_cont : ∀ f : Ball, ContinuousOn (picardRaw f.1) (Icc 0 T) := by
    intro f t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨B_f, hBf⟩ : ∃ B_f : ℝ, ∀ t ∈ Icc 0 T, ‖picardRaw f.1 t‖ ≤ B_f := by
      refine ⟨R, fun t ht ↦ ?_⟩
      dsimp only [picardRaw]
      have hint_f := intervalIntegrable_nlsRhs hs κ p hT_pos.le hctrl₁_T hctrl₂_T (hext_cont f.1) ht
      have hw_0t : IntervalIntegrable w volume 0 t :=
        hw_int_T.mono_set
          (by rw [uIcc_of_le hT_pos.le, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
      have hR_half : ‖ψ₀‖ + (1 / (2 * R)) * R ≤ R := by
        have hRne : R ≠ 0 := hR0.ne'
        dsimp only [R] at hRne ⊢
        field_simp
        linarith
      calc ‖controlPropagator N s ctrl t 0 ψ₀ +
              ∫ τ in (0 : ℝ)..t, nlsRhs N hs κ p ctrl t τ (extFn f.1 τ)‖
          ≤ ‖controlPropagator N s ctrl t 0 ψ₀‖ +
              ‖∫ τ in (0 : ℝ)..t, nlsRhs N hs κ p ctrl t τ (extFn f.1 τ)‖ := norm_add_le _ _
        _ ≤ ‖ψ₀‖ + ∫ τ in (0 : ℝ)..t, ‖nlsRhs N hs κ p ctrl t τ (extFn f.1 τ)‖ := by
            rw [norm_controlPropagator_apply]
            gcongr
            exact intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ‖ψ₀‖ + ∫ τ in (0 : ℝ)..t, w τ * R := by
            gcongr
            refine intervalIntegral.integral_mono_on ht.1 hint_f.norm (hw_0t.mul_const R)
              fun τ _ ↦ ?_
            refine (norm_nlsRhs_le N hs κ p ctrl t τ (extFn f.1 τ)).trans ?_
            have hfn := hext_norm f τ
            have ha := (pos_algebraConst N hs).le
            have hpow : 0 ≤ |κ| * algebraConst N hs ^ (2 * p) := by positivity
            have hBnl_le : |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1) ≤
                max L Bnl * R := by
              calc |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1)
                  ≤ Bnl := mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (norm_nonneg _) hfn _) hpow
                _ ≤ Bnl * R := le_mul_of_one_le_right (by dsimp only [Bnl]; positivity) hR1
                _ ≤ max L Bnl * R := mul_le_mul_of_nonneg_right (le_max_right _ _) hR0.le
            calc |(ctrl τ).1| * ‖potentialMulOp N s‖ * ‖extFn f.1 τ‖ +
                    |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1)
                ≤ |(ctrl τ).1| * ‖potentialMulOp N s‖ * R + max L Bnl * R := by gcongr
              _ = w τ * R := by dsimp only [w]; ring
        _ = ‖ψ₀‖ + (∫ τ in (0 : ℝ)..t, w τ) * R := by
            rw [intervalIntegral.integral_mul_const]
        _ ≤ ‖ψ₀‖ + (∫ τ in (0 : ℝ)..T, w τ) * R := by
            gcongr
            have hw_tT : IntervalIntegrable w volume t T :=
              hw_int_T.mono_set
                (by rw [uIcc_of_le hT_pos.le, uIcc_of_le ht.2]; exact Icc_subset_Icc_left ht.1)
            have hnn : 0 ≤ ∫ τ in t..T, w τ :=
              intervalIntegral.integral_nonneg ht.2 fun τ _ ↦ hw_nonneg τ
            linarith [intervalIntegral.integral_add_adjacent_intervals hw_0t hw_tT]
        _ ≤ ‖ψ₀‖ + (1 / (2 * R)) * R := by gcongr
        _ ≤ R := hR_half
    have hU_cont : ContinuousOn (fun t ↦ controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀))
        (Icc 0 T) := by
      have hU := continuousOn_controlPropagator_apply N s ctrl hT_pos.le hctrl₂_T (picardRaw f.1 t₀)
      exact hU.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, ht₀⟩
    have hprim_w : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, w τ) (Icc 0 T) := by
      have hw_icc : IntegrableOn w (Icc 0 T) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mp hw_int_T).congr_set_ae
          Ioc_ae_eq_Icc.symm
      have hp := intervalIntegral.continuousOn_primitive_interval (f := w) (μ := volume)
        (a := 0) (b := T) (by rwa [uIcc_of_le hT_pos.le])
      rwa [uIcc_of_le hT_pos.le] at hp
    have hnh1 := Metric.continuousWithinAt_iff.mp (hU_cont t₀ ht₀) (ε / 2) (half_pos hε)
    have hnh2 := Metric.continuousWithinAt_iff.mp (hprim_w t₀ ht₀) (ε / (2 * R))
      (div_pos hε (by positivity))
    obtain ⟨δ₁, hδ₁, hprop₁⟩ := hnh1
    obtain ⟨δ₂, hδ₂, hprop₂⟩ := hnh2
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
    have hd₁ : dist t t₀ < δ₁ := hdist.trans_le (min_le_left _ _)
    have hd₂ : dist t t₀ < δ₂ := hdist.trans_le (min_le_right _ _)
    rcases le_total t₀ t with hle | hge
    · rw [hsplit_ev f.1 ht₀ ht hle, dist_eq_norm]
      have htri : (controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) +
          ∫ τ in t₀..t, nlsRhs N hs κ p ctrl t τ (extFn f.1 τ)) - picardRaw f.1 t₀ =
          (controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) -
            controlPropagator N s ctrl t₀ t₀ (picardRaw f.1 t₀)) +
          ∫ τ in t₀..t, nlsRhs N hs κ p ctrl t τ (extFn f.1 τ) := by
        rw [controlPropagator_self, ContinuousLinearMap.id_apply]
        abel
      rw [htri]
      have hint_f := intervalIntegrable_nlsRhs hs κ p hT_pos.le hctrl₁_T hctrl₂_T (hext_cont f.1) ht
      have hint_0t :
          IntervalIntegrable (fun τ ↦ nlsRhs N hs κ p ctrl t τ (extFn f.1 τ)) volume t₀ t :=
        hint_f.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hle]; exact Icc_subset_Icc_left ht₀.1)
      have hw_0t : IntervalIntegrable w volume t₀ t :=
        hw_int_T.mono_set
          (by rw [uIcc_of_le hT_pos.le, uIcc_of_le hle]; exact Icc_subset_Icc ht₀.1 ht.2)
      have hw_diff : ∫ τ in t₀..t, w τ < ε / (2 * R) := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ))
          (hw_int_T.mono_set
            (by rw [uIcc_of_le hT_pos.le, uIcc_of_le ht₀.1]; exact Icc_subset_Icc_right ht₀.2))
          hw_0t
        have h1 := hprop₂ ht hd₂
        rw [Real.dist_eq] at h1
        have hsub_eq :
            (∫ τ in (0 : ℝ)..t, w τ) - ∫ τ in (0 : ℝ)..t₀, w τ = ∫ τ in t₀..t, w τ := by
          linarith
        rw [hsub_eq,
          abs_of_nonneg (intervalIntegral.integral_nonneg hle fun τ _ ↦ hw_nonneg τ)] at h1
        exact h1
      calc ‖(controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) -
              controlPropagator N s ctrl t₀ t₀ (picardRaw f.1 t₀)) +
            ∫ τ in t₀..t, nlsRhs N hs κ p ctrl t τ (extFn f.1 τ)‖
          ≤ ‖controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) -
              controlPropagator N s ctrl t₀ t₀ (picardRaw f.1 t₀)‖ +
            ‖∫ τ in t₀..t, nlsRhs N hs κ p ctrl t τ (extFn f.1 τ)‖ := norm_add_le _ _
        _ < ε / 2 + (∫ τ in t₀..t, w τ) * R := by
            refine add_lt_add_of_lt_of_le (by simpa [dist_eq_norm] using hprop₁ ht hd₁) ?_
            refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
            rw [← intervalIntegral.integral_mul_const]
            refine intervalIntegral.integral_mono_on hle hint_0t.norm (hw_0t.mul_const R)
              fun τ _ ↦ ?_
            refine (norm_nlsRhs_le N hs κ p ctrl t τ (extFn f.1 τ)).trans ?_
            have hfn := hext_norm f τ
            have ha := (pos_algebraConst N hs).le
            have hpow : 0 ≤ |κ| * algebraConst N hs ^ (2 * p) := by positivity
            have hBnl_le : |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1) ≤
                max L Bnl * R := by
              calc |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1)
                  ≤ Bnl := mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (norm_nonneg _) hfn _) hpow
                _ ≤ Bnl * R := le_mul_of_one_le_right (by dsimp only [Bnl]; positivity) hR1
                _ ≤ max L Bnl * R := mul_le_mul_of_nonneg_right (le_max_right _ _) hR0.le
            calc |(ctrl τ).1| * ‖potentialMulOp N s‖ * ‖extFn f.1 τ‖ +
                    |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1)
                ≤ |(ctrl τ).1| * ‖potentialMulOp N s‖ * R + max L Bnl * R := by gcongr
              _ = w τ * R := by dsimp only [w]; ring
        _ < ε / 2 + (ε / (2 * R)) * R := by gcongr
        _ = ε := by field_simp; ring
    · have hpt₀ := hsplit_ev f.1 ht ht₀ hge
      have hU_pt₀ : controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) =
          picardRaw f.1 t +
            controlPropagator N s ctrl t t₀
              (∫ τ in t..t₀, nlsRhs N hs κ p ctrl t₀ τ (extFn f.1 τ)) := by
        rw [hpt₀, map_add, ← ContinuousLinearMap.comp_apply, controlPropagator_comp,
          controlPropagator_self, ContinuousLinearMap.id_apply]
        intro j
        refine (hctrl₂_T j).mono_set ?_
        rw [uIcc_of_le hT_pos.le,
          uIcc_of_le (le_trans (min_le_right _ _) (le_max_right _ _))]
        exact Icc_subset_Icc (le_min (le_min ht.1 ht₀.1) ht.1)
          (max_le (max_le ht.2 ht₀.2) ht.2)
      have hdiff_eq : picardRaw f.1 t - picardRaw f.1 t₀ =
          (controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) -
            controlPropagator N s ctrl t₀ t₀ (picardRaw f.1 t₀)) -
          controlPropagator N s ctrl t t₀
            (∫ τ in t..t₀, nlsRhs N hs κ p ctrl t₀ τ (extFn f.1 τ)) := by
        rw [hU_pt₀, controlPropagator_self, ContinuousLinearMap.id_apply]
        abel
      rw [dist_eq_norm, hdiff_eq]
      have hint_f₀ :=
        intervalIntegrable_nlsRhs hs κ p hT_pos.le hctrl₁_T hctrl₂_T (hext_cont f.1) ht₀
      have hint_t0 :
          IntervalIntegrable (fun τ ↦ nlsRhs N hs κ p ctrl t₀ τ (extFn f.1 τ)) volume t t₀ :=
        hint_f₀.mono_set (by rw [uIcc_of_le ht₀.1, uIcc_of_le hge]; exact Icc_subset_Icc_left ht.1)
      have hw_t0 : IntervalIntegrable w volume t t₀ :=
        hw_int_T.mono_set
          (by rw [uIcc_of_le hT_pos.le, uIcc_of_le hge]; exact Icc_subset_Icc ht.1 ht₀.2)
      have hw_diff : ∫ τ in t..t₀, w τ < ε / (2 * R) := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ))
          (hw_int_T.mono_set
            (by rw [uIcc_of_le hT_pos.le, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))
          hw_t0
        have h1 := hprop₂ ht hd₂
        rw [Real.dist_eq] at h1
        have hsub_eq :
            (∫ τ in (0 : ℝ)..t, w τ) - ∫ τ in (0 : ℝ)..t₀, w τ = -(∫ τ in t..t₀, w τ) := by
          linarith
        rw [hsub_eq, abs_neg,
          abs_of_nonneg (intervalIntegral.integral_nonneg hge fun τ _ ↦ hw_nonneg τ)] at h1
        exact h1
      calc ‖(controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) -
              controlPropagator N s ctrl t₀ t₀ (picardRaw f.1 t₀)) -
            controlPropagator N s ctrl t t₀
              (∫ τ in t..t₀, nlsRhs N hs κ p ctrl t₀ τ (extFn f.1 τ))‖
          ≤ ‖controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) -
              controlPropagator N s ctrl t₀ t₀ (picardRaw f.1 t₀)‖ +
            ‖controlPropagator N s ctrl t t₀
              (∫ τ in t..t₀, nlsRhs N hs κ p ctrl t₀ τ (extFn f.1 τ))‖ := norm_sub_le _ _
        _ = ‖controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) -
              controlPropagator N s ctrl t₀ t₀ (picardRaw f.1 t₀)‖ +
            ‖∫ τ in t..t₀, nlsRhs N hs κ p ctrl t₀ τ (extFn f.1 τ)‖ := by
            rw [norm_controlPropagator_apply]
        _ < ε / 2 + (∫ τ in t..t₀, w τ) * R := by
            refine add_lt_add_of_lt_of_le (by simpa [dist_eq_norm] using hprop₁ ht hd₁) ?_
            refine (intervalIntegral.norm_integral_le_integral_norm hge).trans ?_
            rw [← intervalIntegral.integral_mul_const]
            refine intervalIntegral.integral_mono_on hge hint_t0.norm (hw_t0.mul_const R)
              fun τ _ ↦ ?_
            refine (norm_nlsRhs_le N hs κ p ctrl t₀ τ (extFn f.1 τ)).trans ?_
            have hfn := hext_norm f τ
            have ha := (pos_algebraConst N hs).le
            have hpow : 0 ≤ |κ| * algebraConst N hs ^ (2 * p) := by positivity
            have hBnl_le : |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1) ≤
                max L Bnl * R := by
              calc |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1)
                  ≤ Bnl := mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (norm_nonneg _) hfn _) hpow
                _ ≤ Bnl * R := le_mul_of_one_le_right (by dsimp only [Bnl]; positivity) hR1
                _ ≤ max L Bnl * R := mul_le_mul_of_nonneg_right (le_max_right _ _) hR0.le
            calc |(ctrl τ).1| * ‖potentialMulOp N s‖ * ‖extFn f.1 τ‖ +
                    |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1)
                ≤ |(ctrl τ).1| * ‖potentialMulOp N s‖ * R + max L Bnl * R := by gcongr
              _ = w τ * R := by dsimp only [w]; ring
        _ < ε / 2 + (ε / (2 * R)) * R := by gcongr
        _ = ε := by field_simp; ring
  -- Bundled self-map `Φ : Ball → Ball` and contraction bound with Lipschitz constant `1 / 2`.
  let Φ : Ball → Ball := fun f ↦
    ⟨⟨fun t : Icc 0 T ↦ picardRaw f.1 t.1,
        continuousOn_iff_continuous_domRestrict.mp (hpicard_cont f)⟩,
      fun t ↦ by
        dsimp only [ContinuousMap.coe_mk, picardRaw]
        have hint_f := intervalIntegrable_nlsRhs hs κ p hT_pos.le hctrl₁_T hctrl₂_T
          (hext_cont f.1) t.2
        have hw_0t : IntervalIntegrable w volume 0 t.1 :=
          hw_int_T.mono_set
            (by rw [uIcc_of_le hT_pos.le, uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2)
        have hR_half : ‖ψ₀‖ + (1 / (2 * R)) * R ≤ R := by
          have hRne : R ≠ 0 := hR0.ne'
          dsimp only [R] at hRne ⊢
          field_simp
          linarith
        calc ‖controlPropagator N s ctrl t.1 0 ψ₀ +
                ∫ τ in (0 : ℝ)..t.1, nlsRhs N hs κ p ctrl t.1 τ (extFn f.1 τ)‖
            ≤ ‖controlPropagator N s ctrl t.1 0 ψ₀‖ +
                ‖∫ τ in (0 : ℝ)..t.1, nlsRhs N hs κ p ctrl t.1 τ (extFn f.1 τ)‖ := norm_add_le _ _
          _ ≤ ‖ψ₀‖ + ∫ τ in (0 : ℝ)..t.1, ‖nlsRhs N hs κ p ctrl t.1 τ (extFn f.1 τ)‖ := by
              rw [norm_controlPropagator_apply]
              gcongr
              exact intervalIntegral.norm_integral_le_integral_norm t.2.1
          _ ≤ ‖ψ₀‖ + ∫ τ in (0 : ℝ)..t.1, w τ * R := by
              gcongr
              refine intervalIntegral.integral_mono_on t.2.1 hint_f.norm (hw_0t.mul_const R)
                fun τ _ ↦ ?_
              refine (norm_nlsRhs_le N hs κ p ctrl t.1 τ (extFn f.1 τ)).trans ?_
              have hfn := hext_norm f τ
              have ha := (pos_algebraConst N hs).le
              have hpow : 0 ≤ |κ| * algebraConst N hs ^ (2 * p) := by positivity
              have hBnl_le : |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1) ≤
                  max L Bnl * R := by
                calc |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1)
                    ≤ Bnl := mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (norm_nonneg _) hfn _) hpow
                  _ ≤ Bnl * R := le_mul_of_one_le_right (by dsimp only [Bnl]; positivity) hR1
                  _ ≤ max L Bnl * R := mul_le_mul_of_nonneg_right (le_max_right _ _) hR0.le
              calc |(ctrl τ).1| * ‖potentialMulOp N s‖ * ‖extFn f.1 τ‖ +
                      |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1)
                  ≤ |(ctrl τ).1| * ‖potentialMulOp N s‖ * R + max L Bnl * R := by gcongr
                _ = w τ * R := by dsimp only [w]; ring
          _ = ‖ψ₀‖ + (∫ τ in (0 : ℝ)..t.1, w τ) * R := by rw [intervalIntegral.integral_mul_const]
          _ ≤ ‖ψ₀‖ + (∫ τ in (0 : ℝ)..T, w τ) * R := by
              gcongr
              have hw_tT : IntervalIntegrable w volume t.1 T :=
                hw_int_T.mono_set
                  (by rw [uIcc_of_le hT_pos.le, uIcc_of_le t.2.2]; exact Icc_subset_Icc_left t.2.1)
              have hnn : 0 ≤ ∫ τ in t.1..T, w τ :=
                intervalIntegral.integral_nonneg t.2.2 fun τ _ ↦ hw_nonneg τ
              linarith [intervalIntegral.integral_add_adjacent_intervals hw_0t hw_tT]
          _ ≤ ‖ψ₀‖ + (1 / (2 * R)) * R := by gcongr
          _ ≤ R := hR_half⟩
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
    rw [Subtype.dist_eq, ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
    intro t
    rw [dist_eq_norm]
    change ‖picardRaw f.1 t.1 - picardRaw g.1 t.1‖ ≤ _
    dsimp only [picardRaw]
    have h1 := intervalIntegrable_nlsRhs hs κ p hT_pos.le hctrl₁_T hctrl₂_T (hext_cont f.1) t.2
    have h2 := intervalIntegrable_nlsRhs hs κ p hT_pos.le hctrl₁_T hctrl₂_T (hext_cont g.1) t.2
    have hsub : (controlPropagator N s ctrl t.1 0 ψ₀ +
        ∫ τ in (0 : ℝ)..t.1, nlsRhs N hs κ p ctrl t.1 τ (extFn f.1 τ)) -
        (controlPropagator N s ctrl t.1 0 ψ₀ +
        ∫ τ in (0 : ℝ)..t.1, nlsRhs N hs κ p ctrl t.1 τ (extFn g.1 τ)) =
        ∫ τ in (0 : ℝ)..t.1,
          (nlsRhs N hs κ p ctrl t.1 τ (extFn f.1 τ) -
            nlsRhs N hs κ p ctrl t.1 τ (extFn g.1 τ)) := by
      rw [add_sub_add_comm, sub_self, zero_add, ← intervalIntegral.integral_sub h1 h2]
    rw [hsub]
    have hw_0t : IntervalIntegrable w volume 0 t.1 :=
      hw_int_T.mono_set
        (by rw [uIcc_of_le hT_pos.le, uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2)
    calc ‖∫ τ in (0 : ℝ)..t.1,
            (nlsRhs N hs κ p ctrl t.1 τ (extFn f.1 τ) -
              nlsRhs N hs κ p ctrl t.1 τ (extFn g.1 τ))‖
        ≤ ∫ τ in (0 : ℝ)..t.1,
            ‖nlsRhs N hs κ p ctrl t.1 τ (extFn f.1 τ) - nlsRhs N hs κ p ctrl t.1 τ (extFn g.1 τ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm t.2.1
      _ ≤ ∫ τ in (0 : ℝ)..t.1, w τ * dist f.1 g.1 := by
          refine intervalIntegral.integral_mono_on t.2.1 (h1.sub h2).norm
            (hw_0t.mul_const (dist f.1 g.1)) fun τ _ ↦ ?_
          refine (norm_nlsRhs_sub_le N hs κ p ctrl t.1 τ (extFn f.1 τ) (extFn g.1 τ)).trans ?_
          have hm : max ‖extFn f.1 τ‖ ‖extFn g.1 τ‖ ≤ R := max_le (hext_norm f τ) (hext_norm g τ)
          have hm0 : 0 ≤ max ‖extFn f.1 τ‖ ‖extFn g.1 τ‖ := le_max_of_le_left (norm_nonneg _)
          have hdist_pt : ‖extFn f.1 τ - extFn g.1 τ‖ ≤ dist f.1 g.1 := by
            rw [← dist_eq_norm]
            exact ContinuousMap.dist_apply_le_dist (clamp τ)
          have ha := (pos_algebraConst N hs).le
          have hp2 : (0 : ℝ) ≤ 2 * (p : ℝ) + 1 := by positivity
          have hL_le : |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) *
              (max ‖extFn f.1 τ‖ ‖extFn g.1 τ‖) ^ (2 * p) ≤ max L Bnl := by
            refine (le_trans ?_ (le_max_left L Bnl))
            dsimp only [L]
            gcongr
          exact mul_le_mul (add_le_add le_rfl hL_le) hdist_pt (norm_nonneg _) (hw_nonneg τ)
      _ = (∫ τ in (0 : ℝ)..t.1, w τ) * dist f.1 g.1 := intervalIntegral.integral_mul_const _ _
      _ ≤ (∫ τ in (0 : ℝ)..T, w τ) * dist f.1 g.1 := by
          refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
          have hw_tT : IntervalIntegrable w volume t.1 T :=
            hw_int_T.mono_set
              (by rw [uIcc_of_le hT_pos.le, uIcc_of_le t.2.2]; exact Icc_subset_Icc_left t.2.1)
          have hnn : 0 ≤ ∫ τ in t.1..T, w τ :=
            intervalIntegral.integral_nonneg t.2.2 fun τ _ ↦ hw_nonneg τ
          linarith [intervalIntegral.integral_add_adjacent_intervals hw_0t hw_tT]
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist f g := by
          rw [Subtype.dist_eq]
          exact mul_le_mul_of_nonneg_right hw_half_le dist_nonneg
  obtain ⟨f_star, hf_fix, -⟩ := hcontr.exists_fixedPoint ⟨f₀, hf₀_mem⟩ (edist_ne_top _ _)
  refine ⟨T, hT_pos, hT_le, extFn f_star.1, hT_pos.le, hext_cont f_star.1, fun t ht ↦ ?_⟩
  have hfix_t := congrArg (fun g : Ball ↦ g.1 ⟨t, ht⟩) hf_fix
  change picardRaw f_star.1 t = f_star.1 ⟨t, ht⟩ at hfix_t
  have heq_t : extFn f_star.1 t = f_star.1 ⟨t, ht⟩ := by
    dsimp only [extFn]
    rw [hclamp_mem ht]
  rw [heq_t, ← hfix_t]

/-- **Concatenation of mild solutions (Section 6, `sec:proof`).**
If `\psi_1` solves `(NLS)` on `[0, T_1]` with control `u` from initial state `\psi_0`, and
`\psi_2` solves `(NLS)` on `[0, T_2]` with control `v` from initial state `\psi_1(T_1)`, then
the concatenated trajectory `\psi(t) = \psi_1(t)` (`t \le T_1`), `\psi_2(t - T_1)` (`t > T_1`)
solves `(NLS)` on `[0, T_1 + T_2]` with concatenated control `concatControlHalfOpen N T₁ u v`. -/
theorem isNlsMildSolution_concat {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 < s} {κ : ℝ} {p : ℕ}
    {u v : ControlLaw N} {T₁ T₂ : ℝ}
    (hu₁ : IntervalIntegrable (fun r ↦ (u r).1) volume 0 T₁)
    (hu₂ : ∀ j : Fin N, IntervalIntegrable (fun r ↦ (u r).2 j) volume 0 T₁)
    (hv₁ : IntervalIntegrable (fun r ↦ (v r).1) volume 0 T₂)
    (hv₂ : ∀ j : Fin N, IntervalIntegrable (fun r ↦ (v r).2 j) volume 0 T₂)
    {ψ₀ : StateSpace N s} {ψ₁ ψ₂ : ℝ → StateSpace N s}
    (hψ₁ : IsNlsMildSolution N hs κ p u ψ₀ T₁ ψ₁)
    (hψ₂ : IsNlsMildSolution N hs κ p v (ψ₁ T₁) T₂ ψ₂) :
    IsNlsMildSolution N hs κ p (concatControlHalfOpen N T₁ u v) ψ₀ (T₁ + T₂)
      (fun t ↦ if t ≤ T₁ then ψ₁ t else ψ₂ (t - T₁)) := by
  have hT₁ := hψ₁.1
  have hT₂ := hψ₂.1
  let w := concatControlHalfOpen N T₁ u v
  let ψ : ℝ → StateSpace N s := fun t ↦ if t ≤ T₁ then ψ₁ t else ψ₂ (t - T₁)
  have hint_congr_Ioo : ∀ {a b : ℝ} {f g : ℝ → StateSpace N s}, a ≤ b →
      (∀ x ∈ Ioo a b, f x = g x) → (∫ x in a..b, f x) = ∫ x in a..b, g x := by
    intro a b f g hab hfg
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo hfg
  have hint_congr_Ioo_real : ∀ {a b : ℝ} {f g : ℝ → ℝ}, a ≤ b →
      (∀ x ∈ Ioo a b, f x = g x) → (∫ x in a..b, f x) = ∫ x in a..b, g x := by
    intro a b f g hab hfg
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo hfg
  have hi_congr_Ioo_real : ∀ {a b : ℝ} {f g : ℝ → ℝ}, a ≤ b →
      IntervalIntegrable f volume a b → (∀ x ∈ Ioo a b, f x = g x) →
      IntervalIntegrable g volume a b := by
    intro a b f g hab hf hfg
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hf ⊢
    exact hf.congr_fun hfg measurableSet_Ioo
  have hU_congr : ∀ (c₁ c₂ : ControlLaw N) (t₀ τ₀ : ℝ),
      controlMomentumIntegral N c₁ τ₀ t₀ = controlMomentumIntegral N c₂ τ₀ t₀ →
      controlPropagator N s c₁ t₀ τ₀ = controlPropagator N s c₂ t₀ τ₀ := by
    intro c₁ c₂ t₀ τ₀ hm
    rw [controlPropagator_def, controlPropagator_def, hm]
  have hψ_cont : ContinuousOn ψ (Icc 0 (T₁ + T₂)) := by
    have h1 : ContinuousOn ψ (Icc 0 T₁) :=
      hψ₁.2.1.congr fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
    have h2 : ContinuousOn ψ (Icc T₁ (T₁ + T₂)) := by
      have hcomp : ContinuousOn (fun t ↦ ψ₂ (t - T₁)) (Icc T₁ (T₁ + T₂)) :=
        hψ₂.2.1.comp (continuous_id.sub continuous_const).continuousOn
          fun t ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
      refine hcomp.congr fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · simp [ψ, hψ₂.apply_zero]
      · simp [ψ, not_le.mpr hgt]
    have hunion : Icc (0 : ℝ) (T₁ + T₂) = Icc 0 T₁ ∪ Icc T₁ (T₁ + T₂) :=
      (Icc_union_Icc_eq_Icc hT₁ (le_add_of_nonneg_right hT₂)).symm
    rw [hunion]
    exact ContinuousOn.union_of_isClosed h1 h2 isClosed_Icc isClosed_Icc
  have hw_mom_lt : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T₁ →
      controlMomentumIntegral N w a b = controlMomentumIntegral N u a b := by
    intro a b _ha hab hb
    ext j
    simp only [controlMomentumIntegral_def]
    refine hint_congr_Ioo_real hab fun r hr ↦ ?_
    simp only [w]
    rw [concatControlHalfOpen_apply_of_lt (hr.2.trans_le hb)]
  have hw_mom_ge : ∀ {a b : ℝ}, T₁ ≤ a → a ≤ b →
      controlMomentumIntegral N w a b = controlMomentumIntegral N v (a - T₁) (b - T₁) := by
    intro a b ha hab
    ext j
    simp only [controlMomentumIntegral_def]
    have hshift := intervalIntegral.integral_comp_sub_right (fun r ↦ (v r).2 j) T₁ (a := a) (b := b)
    rw [← hshift]
    refine hint_congr_Ioo_real hab fun r hr ↦ ?_
    simp only [w]
    rw [concatControlHalfOpen_apply_of_ge (ha.trans hr.1.le)]
  have hw_int₂ : ∀ j : Fin N, IntervalIntegrable (fun r ↦ (w r).2 j) volume 0 (T₁ + T₂) := by
    intro j
    have h1 : IntervalIntegrable (fun r ↦ (w r).2 j) volume 0 T₁ :=
      hi_congr_Ioo_real hT₁ (hu₂ j) fun r hr ↦ by
        simp only [w]
        rw [concatControlHalfOpen_apply_of_lt hr.2]
    have h2 : IntervalIntegrable (fun r ↦ (w r).2 j) volume T₁ (T₁ + T₂) := by
      have hv_shift : IntervalIntegrable (fun r ↦ (v (r - T₁)).2 j) volume T₁ (T₁ + T₂) := by
        simpa only [zero_add, add_comm T₂ T₁] using (hv₂ j).comp_sub_right T₁
      exact hi_congr_Ioo_real (le_add_of_nonneg_right hT₂) hv_shift fun r hr ↦ by
        simp only [w]
        rw [concatControlHalfOpen_apply_of_ge hr.1.le]
    exact h1.trans h2
  have hw_int₁ : IntervalIntegrable (fun r ↦ (w r).1) volume 0 (T₁ + T₂) := by
    have h1 : IntervalIntegrable (fun r ↦ (w r).1) volume 0 T₁ :=
      hi_congr_Ioo_real hT₁ hu₁ fun r hr ↦ by
        simp only [w]
        rw [concatControlHalfOpen_apply_of_lt hr.2]
    have h2 : IntervalIntegrable (fun r ↦ (w r).1) volume T₁ (T₁ + T₂) := by
      have hv_shift : IntervalIntegrable (fun r ↦ (v (r - T₁)).1) volume T₁ (T₁ + T₂) := by
        simpa only [zero_add, add_comm T₂ T₁] using hv₁.comp_sub_right T₁
      exact hi_congr_Ioo_real (le_add_of_nonneg_right hT₂) hv_shift fun r hr ↦ by
        simp only [w]
        rw [concatControlHalfOpen_apply_of_ge hr.1.le]
    exact h1.trans h2
  refine ⟨add_nonneg hT₁ hT₂, hψ_cont, fun t ht ↦ ?_⟩
  by_cases ht1 : t ≤ T₁
  · dsimp only [ψ]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht1 h), hψ₁.2.2 t ⟨ht.1, ht1⟩]
    rw [hU_congr w u t 0 (hw_mom_lt le_rfl ht.1 ht1)]
    congr 1
    refine hint_congr_Ioo ht.1 fun τ hτ ↦ ?_
    have hτ_lt : τ < T₁ := hτ.2.trans_le ht1
    simp only [nlsRhs]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hτ_lt.le h), concatControlHalfOpen_apply_of_lt hτ_lt,
      hU_congr (concatControlHalfOpen N T₁ u v) u t τ (hw_mom_lt hτ.1.le hτ.2.le ht1)]
  · push Not at ht1
    let r := t - T₁
    have hr_mem : r ∈ Icc 0 T₂ := ⟨sub_nonneg.mpr ht1.le, sub_le_iff_le_add'.mpr ht.2⟩
    have ht_eq : t = T₁ + r := (add_sub_cancel T₁ t).symm
    dsimp only [ψ]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht1))]
    change ψ₂ r = _
    rw [hψ₂.2.2 r hr_mem, hψ₁.2.2 T₁ ⟨hT₁, le_rfl⟩]
    have hint_u : IntervalIntegrable (fun τ ↦ nlsRhs N hs κ p u T₁ τ (ψ₁ τ)) volume 0 T₁ :=
      intervalIntegrable_nlsRhs hs κ p hT₁ hu₁ hu₂ hψ₁.2.1 ⟨hT₁, le_rfl⟩
    have hint_v : IntervalIntegrable (fun σ ↦ nlsRhs N hs κ p v r σ (ψ₂ σ)) volume 0 r :=
      intervalIntegrable_nlsRhs hs κ p hT₂ hv₁ hv₂ hψ₂.2.1 hr_mem
    have hint_w := intervalIntegrable_nlsRhs hs κ p (add_nonneg hT₁ hT₂) hw_int₁ hw_int₂ hψ_cont ht
    have hint_w1 : IntervalIntegrable (fun τ ↦ nlsRhs N hs κ p w t τ (ψ τ)) volume 0 T₁ :=
      hint_w.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT₁]; exact Icc_subset_Icc_right ht1.le)
    have hint_w2 : IntervalIntegrable (fun τ ↦ nlsRhs N hs κ p w t τ (ψ τ)) volume T₁ t :=
      hint_w.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le ht1.le]; exact Icc_subset_Icc_left hT₁)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_w1 hint_w2]
    have hv_eq_w : controlPropagator N s v r 0 = controlPropagator N s w t T₁ := by
      rw [controlPropagator_def, controlPropagator_def]
      congr 1
      · dsimp only [r]
        ring
      · have hmom := hw_mom_ge (a := T₁) (b := t) le_rfl ht1.le
        simp only [r] at hmom ⊢
        rw [sub_self] at hmom
        exact hmom.symm
    have hU0 : controlPropagator N s w t T₁ (controlPropagator N s u T₁ 0 ψ₀) =
        controlPropagator N s w t 0 ψ₀ := by
      rw [hU_congr u w T₁ 0 (hw_mom_lt le_rfl hT₁ le_rfl).symm,
        ← ContinuousLinearMap.comp_apply, controlPropagator_comp]
      intro j
      refine (hw_int₂ j).mono_set ?_
      rw [uIcc_of_le (add_nonneg hT₁ hT₂),
        uIcc_of_le (le_trans (min_le_right _ _) (le_max_right _ _))]
      exact Icc_subset_Icc (le_min (le_min ht.1 hT₁) le_rfl)
        (max_le (max_le ht.2 (le_add_of_nonneg_right hT₂)) (add_nonneg hT₁ hT₂))
    have hI1 : controlPropagator N s w t T₁ (∫ τ in (0 : ℝ)..T₁, nlsRhs N hs κ p u T₁ τ (ψ₁ τ)) =
        ∫ τ in (0 : ℝ)..T₁, nlsRhs N hs κ p w t τ (ψ τ) := by
      rw [← (controlPropagator N s w t T₁).intervalIntegral_comp_comm hint_u]
      refine hint_congr_Ioo hT₁ fun τ hτ ↦ ?_
      simp only [nlsRhs, ψ, w]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hτ.2.le h), concatControlHalfOpen_apply_of_lt hτ.2,
        map_smul, ← ContinuousLinearMap.comp_apply,
        hU_congr u (concatControlHalfOpen N T₁ u v) T₁ τ (hw_mom_lt hτ.1.le hτ.2.le le_rfl).symm,
        controlPropagator_comp]
      intro j
      refine (hw_int₂ j).mono_set ?_
      rw [uIcc_of_le (add_nonneg hT₁ hT₂),
        uIcc_of_le (le_trans (min_le_right _ _) (le_max_right _ _))]
      exact Icc_subset_Icc (le_min (le_min ht.1 hT₁) hτ.1.le)
        (max_le (max_le ht.2 (le_add_of_nonneg_right hT₂))
          (hτ.2.le.trans (le_add_of_nonneg_right hT₂)))
    have hI2 : (∫ σ in (0 : ℝ)..r, nlsRhs N hs κ p v r σ (ψ₂ σ)) =
        ∫ τ in T₁..t, nlsRhs N hs κ p w t τ (ψ τ) := by
      have hshift := intervalIntegral.integral_comp_sub_right
        (fun σ ↦ nlsRhs N hs κ p v r σ (ψ₂ σ)) T₁ (a := T₁) (b := t)
      simp only [sub_self] at hshift
      rw [← hshift]
      refine hint_congr_Ioo ht1.le fun τ hτ ↦ ?_
      simp only [nlsRhs, ψ, w]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hτ.1)),
        concatControlHalfOpen_apply_of_ge hτ.1.le]
      congr 2
      rw [controlPropagator_def, controlPropagator_def]
      congr 1
      · dsimp only [r]
        ring
      · have hmom := hw_mom_ge (a := τ) (b := t) hτ.1.le hτ.2.le
        simp only [w, r] at hmom ⊢
        exact hmom.symm
    rw [map_add, hv_eq_w, hU0, hI1, hI2]
    abel

end Papers.arxiv_2307_15819
