module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Andrew He, Daniel Margolis,
   "DeepMartNet: A Martingale-Based Deep Neural Network Learning Method for Dirichlet BVPs and
   Eigenvalue Problems of Elliptic PDEs in \(\mathbb{R}\)\(^{d}\)", arXiv:2311.09456v2,
   https://arxiv.org/abs/2311.09456v2, DOI: https://doi.org/10.1137/24m1630773. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.EuclideanExit
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2311_09456.DeepMartNet
public import Papers.arxiv_2311_09456.EllipticOperators
public import Papers.arxiv_2311_09456.MartingaleFormulation
public import Papers.arxiv_2311_09456.ReflectedIto
public import Papers.arxiv_2311_09456.RobinMartingale
public import Papers.arxiv_2311_09456.StieltjesLocalTime

import PaperLib.Probability.BrownianMotion.EuclideanHarmonicExit
import PaperLib.Probability.BrownianMotion.Planar.Correlated
import PaperLib.Probability.BrownianMotion.ReflectionHitting.SignChanges
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Martingale.Local.Dominated
import TauCeti.Probability.Process.Stopping

/-!
# Dirichlet Boundary Value Problem Martingale Formulation and Local-Time Onset

This module formalizes the probabilistic Dirichlet martingale formulation and local-time onset
identity from Section 3 of `arXiv:2311.09456v2` (`DeepMartDirichlet.tex`, eqs. (3.13)--(3.16)):

1. **Local-time onset time, pre-exit Skorohod vanishing, and eq. (3.15)**:
   defines `localTimeOnsetTime L ω = sInf {t : WithTop ℝ≥0 | ∃ r : ℝ≥0, t = r ∧ 0 < L r ω}` and
   proves that for any Skorohod oblique reflection `(Xref, L)` on an open domain `D`, `L t ω = 0`
   and `Xref t ω = X t ω` for all `(t : WithTop ℝ≥0) ≤ firstExitTime X D ω`, giving
   `firstExitTime X D ω ≤ localTimeOnsetTime L ω` and
   `firstExitTime Xref D ω = firstExitTime X D ω`.
   On the half-space model `halfSpaceDomain d`, proves the exact `P`-a.s. equality
   `firstExitTime X (halfSpaceDomain d) ω = localTimeOnsetTime (halfSpaceLocalTime X) ω`
   (eq. (3.15)).
2. **Stopped Dirichlet martingale `dirichletMartingaleProcess` (eq. (3.16))**:
   $$M^u_{t \wedge \tau_D} = u(\mathbf{X}_{t \wedge \tau_D}) - u(\mathbf{X}_0) -
   \int_0^{t \wedge \tau_D} \bigl(f(\mathbf{X}_s, u(\mathbf{X}_s)) -
   v(\mathbf{X}_s)\bigr)\,ds,$$
   proving exact coincidence with `stoppedProcess (robinMartingaleProcess V f c g u Xref L) τ` up to
   `firstExitTime X D`, stochastic integral representation against the stopped Itô integral, the
   native local martingale property `locally_martingale_dirichletMartingaleProcess`, and the global
   `Martingale` property `martingale_dirichletMartingaleProcess` with zero expectation on bounded
   open domains (`Bornology.IsBounded D`), alongside a bounded-$C^\infty$-ball stopped
   counterexample `erratum_eq310_brownian_index_ball_counterexample` to the row-indexed $dB_i$
   expression (with the general-diffusion Dirichlet Feynman--Kac representation formalized in
   `Papers.arxiv_2311_09456.DirichletFeynmanKac`).

## Main declarations

* `Papers.arxiv_2311_09456.localTimeOnsetTime`,
  `Papers.arxiv_2311_09456.IsSkorohodReflectionSolution.localTime_eq_zero_of_le_firstExitTime`,
  `Papers.arxiv_2311_09456.IsSkorohodReflectionSolution.reflected_eq_free_of_le_firstExitTime`,
  `Papers.arxiv_2311_09456.IsSkorohodReflectionSolution.firstExitTime_le_localTimeOnsetTime`,
  `Papers.arxiv_2311_09456.ae_firstExitTime_eq_localTimeOnsetTime_halfSpace`.
* `Papers.arxiv_2311_09456.dirichletMartingaleProcess`,
  `Papers.arxiv_2311_09456.stoppedProcess_robinMartingaleProcess_eq_dirichletMartingaleProcess`,
  `Papers.arxiv_2311_09456.dirichletMartingaleProcess_eq_ae_stopped_multiLocalItoIntegral`,
  `Papers.arxiv_2311_09456.locally_martingale_dirichletMartingaleProcess`,
  `Papers.arxiv_2311_09456.martingale_dirichletMartingaleProcess`,
  `Papers.arxiv_2311_09456.integral_dirichletMartingaleProcess_eq_zero`,
  `Papers.arxiv_2311_09456.martingale_dirichletMartingaleProcess_of_brownianIntegrable`,
  `Papers.arxiv_2311_09456.integral_dirichletMartingaleProcess_eq_zero_of_brownianIntegrable`,
  `Papers.arxiv_2311_09456.erratum_eq310_brownian_index_ball_counterexample`.

## Source correspondence

Corresponds to `DeepMartDirichlet.tex` (`arXiv:2311.09456v2`):
* Section 3, eqs. (3.13)--(3.16): `localTimeOnsetTime`,
  `ae_firstExitTime_eq_localTimeOnsetTime_halfSpace`, `dirichletMartingaleProcess`,
  `stoppedProcess_robinMartingaleProcess_eq_dirichletMartingaleProcess`,
  `locally_martingale_dirichletMartingaleProcess`, `martingale_dirichletMartingaleProcess`.
* Section 3, eqs. (3.10)--(3.12) & (3.16): `erratum_eq310_brownian_index_ball_counterexample`.

## Formalization Notes

* Section 3, eqs. (3.10)--(3.12) (`DeepMartDirichlet.tex`, lines 404--423, `arXiv:2311.09456v2`):
  `erratum_eq310_brownian_index_ball_counterexample` establishes on the bounded $C^\infty$ domain
  $D = B(0, 1) \subset \mathbb{R}^2$ (`ballGaussGreenBundle 2 0 1`, unit outward normal) that the
  stopped Dirichlet martingale $M^u_{t \wedge \tau_D}$ has strictly positive $L^2$ discrepancy at
  $t = 1$ from the stopped row-indexed expression `paperEq310BrownianSum`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_09456

open Bornology Filter InnerProductSpace Matrix _root_.MeasureTheory Metric
  PaperLib.MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Topology
open TauCeti TauCeti.Probability

/-! ### Section 1: Local-Time Onset Time, Pre-Exit Skorohod Vanishing, and Eq. (3.15) -/

section LocalTimeOnset

/-- First positive-increase onset time $\inf\{t > 0 \mid L(t, \omega) > 0\}$ of a boundary local
time process `L` in `WithTop ℝ≥0`. -/
def localTimeOnsetTime {Ω : Type*} (L : ℝ≥0 → Ω → ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {(t : WithTop ℝ≥0) | ∃ r : ℝ≥0, t = r ∧ 0 < L r ω}

/-- Function-level unfolding of `localTimeOnsetTime`. -/
theorem localTimeOnsetTime_def {Ω : Type*} (L : ℝ≥0 → Ω → ℝ) :
    localTimeOnsetTime L = fun ω ↦ sInf {(t : WithTop ℝ≥0) | ∃ r : ℝ≥0, t = r ∧ 0 < L r ω} :=
  rfl

/-- Pointwise evaluation of `localTimeOnsetTime`. -/
@[simp, grind =]
theorem localTimeOnsetTime_apply {Ω : Type*} (L : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    localTimeOnsetTime L ω = sInf {(t : WithTop ℝ≥0) | ∃ r : ℝ≥0, t = r ∧ 0 < L r ω} :=
  rfl

private lemma stieltjesProcessIntegral_eq_zero_of_left_eq_zero {Ω : Type*}
    (Y : ℝ≥0 → Ω → ℝ) {L : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hL : ∀ s ≤ t, L s ω = 0) :
    stieltjesProcessIntegral Y L t ω = 0 := by
  rw [stieltjesProcessIntegral_congr_on_Ioc (Y₂ := Y) (A₂ := 0) (fun _ _ ↦ rfl)
    (fun s hs ↦ hL s hs.2), stieltjesProcessIntegral_zero_right]

private lemma nhdsWithin_Iio_neBot_nnreal {s₀ : ℝ≥0} (hs₀ : 0 < s₀) : (𝓝[<] s₀).NeBot :=
  Filter.neBot_iff.mpr fun hbot ↦ by
    have hmem : (∅ : Set ℝ≥0) ∈ 𝓝[<] s₀ := by rw [hbot]; exact Filter.mem_bot
    rw [Metric.mem_nhdsWithin_iff] at hmem
    obtain ⟨ε, hε, hsub⟩ := hmem
    let δ : ℝ≥0 := min (s₀ / 2) ⟨ε / 2, by positivity⟩
    have hδ_pos : 0 < δ := lt_min (half_pos hs₀) (Subtype.mk_lt_mk.mpr (half_pos hε))
    have hδ_le : δ ≤ s₀ := (min_le_left _ _).trans (half_le_self zero_le)
    have hx_lt : s₀ - δ < s₀ := tsub_lt_self hs₀ hδ_pos
    have hx_ball : s₀ - δ ∈ Metric.ball s₀ ε := by
      rw [Metric.mem_ball, NNReal.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hx_lt.le)),
        neg_sub, NNReal.coe_sub hδ_le, sub_sub_cancel]
      exact (NNReal.coe_le_coe.mpr (min_le_right _ _)).trans_lt (half_lt_self hε)
    exact Set.notMem_empty (s₀ - δ) (hsub ⟨hx_ball, hx_lt⟩)

/-- **Pre-exit vanishing of local time and Skorohod reflection**: if `(Xref, L)` solves the
Skorohod reflection problem on an open domain `D`, then `L t ω = 0` and `Xref t ω = X t ω` for
all `(t : WithTop ℝ≥0) ≤ firstExitTime X D ω`. -/
theorem IsSkorohodReflectionSolution.localTime_and_reflected_eq_of_le_firstExitTime
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hSk : IsSkorohodReflectionSolution ℱ D γ X Xref L)
    (hXc : ∀ ω, Continuous (fun t ↦ X t ω))
    (hD : IsOpen D) {ω : Ω} {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ firstExitTime X D ω) :
    L t ω = 0 ∧ ∀ s ≤ t, Xref s ω = X s ω := by
  let S : Set ℝ≥0 := {s : ℝ≥0 | s ≤ t ∧ Xref s ω ≠ X s ω}
  have h0_eq : Xref 0 ω = X 0 ω := by
    ext i
    rw [hSk.reflection_eq 0 ω i, stieltjesProcessIntegral_zero_time, sub_zero]
  have hS_empty : S = ∅ := by
    by_contra hne
    have hne' : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    let s₀ : ℝ≥0 := sInf S
    have hs₀_le_t : s₀ ≤ t :=
      (csInf_le (⟨0, fun _ _ ↦ zero_le⟩ : BddBelow S) hne'.some_mem).trans hne'.some_mem.1
    have hlt_s₀ : ∀ r < s₀, Xref r ω = X r ω := fun r hr ↦ by
      by_contra hneq
      exact not_lt_of_ge
        (csInf_le (⟨0, fun _ _ ↦ zero_le⟩ : BddBelow S) ⟨hr.le.trans hs₀_le_t, hneq⟩) hr
    have hs₀_eq : Xref s₀ ω = X s₀ ω := by
      rcases eq_or_lt_of_le (zero_le (a := s₀)) with hs₀_0 | hs₀_pos
      · rw [← hs₀_0]; exact h0_eq
      · have hlim : Tendsto (fun r : ℝ≥0 ↦ Xref r ω - X r ω) (𝓝[<] s₀) (𝓝 (Xref s₀ ω - X s₀ ω)) :=
          ((hSk.continuous_Xref ω).sub (hXc ω)).continuousAt.continuousWithinAt
        have hlim0 : Tendsto (fun r : ℝ≥0 ↦ Xref r ω - X r ω) (𝓝[<] s₀) (𝓝 0) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ by
            simp [hlt_s₀ r hr])
        have : (𝓝[<] s₀).NeBot := nhdsWithin_Iio_neBot_nnreal hs₀_pos
        exact sub_eq_zero.mp (tendsto_nhds_unique hlim hlim0)
    rcases eq_or_lt_of_le hs₀_le_t with hs₀_eq_t | hs₀_lt_t
    · have hS_sub : S ⊆ {s₀} :=
        fun r hr ↦ le_antisymm (hr.1.trans hs₀_eq_t.symm.le)
          (csInf_le (⟨0, fun _ _ ↦ zero_le⟩ : BddBelow S) hr)
      obtain ⟨r, hr⟩ := hne'
      exact hr.2 (mem_singleton_iff.mp (hS_sub hr) ▸ hs₀_eq)
    · have hXs₀_mem : X s₀ ω ∈ D :=
        mem_of_lt_firstExitTime ((WithTop.coe_lt_coe.mpr hs₀_lt_t).trans_le ht)
      have hXrefs₀_mem : Xref s₀ ω ∈ D := hs₀_eq ▸ hXs₀_mem
      have hnhds : ∀ᶠ r in 𝓝 s₀, Xref r ω ∈ D :=
        (hSk.continuous_Xref ω).continuousAt.preimage_mem_nhds (hD.mem_nhds hXrefs₀_mem)
      rw [Metric.nhds_basis_ball.eventually_iff] at hnhds
      obtain ⟨ε, hε_pos, hball⟩ := hnhds
      let δ : ℝ≥0 := ⟨ε / 2, by positivity⟩
      have hinD : ∀ r ≤ s₀ + δ, Xref r ω ∈ D := fun r hr ↦ by
        rcases lt_or_ge r s₀ with hlt | hge
        · rw [hlt_s₀ r hlt]
          exact mem_of_lt_firstExitTime
            ((WithTop.coe_lt_coe.mpr (hlt.trans hs₀_lt_t)).trans_le ht)
        · refine hball ?_
          rw [Metric.mem_ball, NNReal.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hge))]
          have hle : (r : ℝ) ≤ (s₀ : ℝ) + ε / 2 := by exact_mod_cast hr
          change (r : ℝ) - (s₀ : ℝ) < ε
          linarith
      have hL_zero_up : ∀ r ≤ s₀ + δ, L r ω = 0 := fun r hr ↦ by
        rw [← hSk.localTime_on_frontier r ω]
        refine stieltjesProcessIntegral_eq_zero_of_eqOn_zero fun u hu ↦ ?_
        have huD : Xref u ω ∈ D := hinD u (hu.2.trans hr)
        exact Set.indicator_of_notMem
          (fun (hfr : Xref u ω ∈ frontier D) ↦ hfr.2 (hD.interior_eq.symm ▸ huD)) _
      have hXref_eq_up : ∀ r ≤ s₀ + δ, Xref r ω = X r ω := fun r hr ↦ by
        ext i
        rw [hSk.reflection_eq r ω i,
          stieltjesProcessIntegral_eq_zero_of_left_eq_zero _ fun u hu ↦ hL_zero_up u (hu.trans hr),
          sub_zero]
      have hlb : s₀ + δ ≤ s₀ := le_csInf hne' fun r hr ↦ by
        by_contra hlt
        exact hr.2 (hXref_eq_up r (not_le.mp hlt).le)
      have hgt' : (s₀ : ℝ) + ε / 2 ≤ (s₀ : ℝ) := by exact_mod_cast hlb
      linarith
  have hXref_all : ∀ s ≤ t, Xref s ω = X s ω := fun s hs ↦ by
    by_contra hneq
    have : s ∈ S := ⟨hs, hneq⟩
    rw [hS_empty] at this
    exact this
  refine ⟨?_, hXref_all⟩
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht_pos
  · exact hSk.L_zero ω
  · have hL_lt : ∀ u < t, L u ω = 0 := fun u hu ↦ by
      rw [← hSk.localTime_on_frontier u ω]
      refine stieltjesProcessIntegral_eq_zero_of_eqOn_zero fun r hr ↦ ?_
      have hr_lt_t : r < t := hr.2.trans_lt hu
      have hrD : Xref r ω ∈ D := by
        rw [hXref_all r hr_lt_t.le]
        exact mem_of_lt_firstExitTime ((WithTop.coe_lt_coe.mpr hr_lt_t).trans_le ht)
      exact Set.indicator_of_notMem
        (fun (hfr : Xref r ω ∈ frontier D) ↦ hfr.2 (hD.interior_eq.symm ▸ hrD)) _
    have hlim : Tendsto (fun u : ℝ≥0 ↦ L u ω) (𝓝[<] t) (𝓝 (L t ω)) :=
      (hSk.continuous_L ω).continuousAt.continuousWithinAt
    have hlim0 : Tendsto (fun u : ℝ≥0 ↦ L u ω) (𝓝[<] t) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ (hL_lt u hu).symm)
    have : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot_nnreal ht_pos
    exact tendsto_nhds_unique hlim hlim0

/-- Local time `L t ω` vanishes for all `(t : WithTop ℝ≥0) ≤ firstExitTime X D ω`. -/
theorem IsSkorohodReflectionSolution.localTime_eq_zero_of_le_firstExitTime
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hSk : IsSkorohodReflectionSolution ℱ D γ X Xref L)
    (hXc : ∀ ω, Continuous (fun t ↦ X t ω))
    (hD : IsOpen D) {ω : Ω} {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ firstExitTime X D ω) :
    L t ω = 0 :=
  (hSk.localTime_and_reflected_eq_of_le_firstExitTime hXc hD ht).1

/-- Reflected process `Xref s ω` coincides with `X s ω` for all `s ≤ t` whenever
`(t : WithTop ℝ≥0) ≤ firstExitTime X D ω`. -/
theorem IsSkorohodReflectionSolution.reflected_eq_free_of_le_firstExitTime
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hSk : IsSkorohodReflectionSolution ℱ D γ X Xref L)
    (hXc : ∀ ω, Continuous (fun t ↦ X t ω))
    (hD : IsOpen D) {ω : Ω} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : WithTop ℝ≥0) ≤ firstExitTime X D ω) :
    Xref s ω = X s ω :=
  (hSk.localTime_and_reflected_eq_of_le_firstExitTime hXc hD ht).2 s hst

/-- General lower bound `firstExitTime X D ω ≤ localTimeOnsetTime L ω` for Skorohod reflection on
an open domain `D`. -/
theorem IsSkorohodReflectionSolution.firstExitTime_le_localTimeOnsetTime
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hSk : IsSkorohodReflectionSolution ℱ D γ X Xref L)
    (hXc : ∀ ω, Continuous (fun t ↦ X t ω))
    (hD : IsOpen D) (ω : Ω) :
    firstExitTime X D ω ≤ localTimeOnsetTime L ω := by
  refine le_sInf ?_
  rintro t ⟨r, rfl, hLr⟩
  by_contra hlt
  have hle : (r : WithTop ℝ≥0) ≤ firstExitTime X D ω := (not_le.mp hlt).le
  linarith [hSk.localTime_eq_zero_of_le_firstExitTime hXc hD hle]

/-- Equality of first exit times from `D` for `Xref` and `X`. -/
theorem IsSkorohodReflectionSolution.firstExitTime_reflected_eq_free
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hSk : IsSkorohodReflectionSolution ℱ D γ X Xref L)
    (hXc : ∀ ω, Continuous (fun t ↦ X t ω))
    (hD : IsOpen D) (ω : Ω) :
    firstExitTime Xref D ω = firstExitTime X D ω := by
  apply le_antisymm
  · by_contra hgt
    have hlt : firstExitTime X D ω < firstExitTime Xref D ω := not_le.mp hgt
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (hlt.trans_le le_top).ne
    have hr_eq : firstExitTime X D ω = r := hr.symm
    obtain ⟨s, hsr, hs_not⟩ :=
      (firstExitTime_le_iff_of_isOpen hD (hXc ω) r).mp hr_eq.le
    have hXref_eq : Xref s ω = X s ω :=
      hSk.reflected_eq_free_of_le_firstExitTime hXc hD hsr (hr_eq ▸ le_rfl)
    have href_le : firstExitTime Xref D ω ≤ (s : WithTop ℝ≥0) :=
      firstExitTime_le_of_notMem (hXref_eq ▸ hs_not)
    exact not_lt_of_ge (href_le.trans ((WithTop.coe_le_coe.mpr hsr).trans hr_eq.symm.le)) hlt
  · by_contra hgt
    have hlt : firstExitTime Xref D ω < firstExitTime X D ω := not_le.mp hgt
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (hlt.trans_le le_top).ne
    have hr_eq : firstExitTime Xref D ω = r := hr.symm
    obtain ⟨s, hsr, hs_not⟩ :=
      (firstExitTime_le_iff_of_isOpen hD (hSk.continuous_Xref ω) r).mp hr_eq.le
    have hs_lt : (s : WithTop ℝ≥0) < firstExitTime X D ω :=
      ((WithTop.coe_le_coe.mpr hsr).trans hr_eq.symm.le).trans_lt hlt
    have hXref_eq : Xref s ω = X s ω :=
      hSk.reflected_eq_free_of_le_firstExitTime hXc hD le_rfl hs_lt.le
    exact hs_not (hXref_eq ▸ mem_of_lt_firstExitTime hs_lt)

/-- **Half-space exit-time and local-time onset identity**: for Brownian motion started in
`halfSpaceDomain d` (`d > 0`), the first exit time $\tau_D$ agrees $P$-a.s. with the local-time
onset time $\inf\{t > 0 \mid L(t) > 0\}$. -/
theorem ae_firstExitTime_eq_localTimeOnsetTime_halfSpace
    {d : ℕ} [NeZero d] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k : Fin d, ∀ ω, Continuous (fun t ↦ B k t ω))
    (hB0 : ∀ ω, B 0 0 ω = 0)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hx₀ : x₀ ∈ halfSpaceDomain d) :
    let X := constCoeffDiffusion B x₀ 0 1
    ∀ᵐ ω ∂P, firstExitTime X (halfSpaceDomain d) ω =
      localTimeOnsetTime (halfSpaceLocalTime X) ω := by
  let X := constCoeffDiffusion B x₀ 0 1
  let D := halfSpaceDomain d
  let L := halfSpaceLocalTime X
  let i₀ : Fin d := 0
  have hX_coord : ∀ (t : ℝ≥0) (ω : Ω) (i : Fin d), (X t ω).ofLp i = x₀.ofLp i + B i t ω := by
    intro t ω i
    simp [X, constCoeffDiffusion_apply, Matrix.one_apply]
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦ by
    have h1 : Continuous (fun t ↦ WithLp.ofLp (X t ω)) := continuous_pi fun i ↦ by
      have hci : Continuous (fun t ↦ x₀.ofLp i + B i t ω) := continuous_const.add (hcB i ω)
      exact hci.congr fun t ↦ (hX_coord t ω i).symm
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp h1).congr fun t ↦ rfl
  have hX_sa : StronglyAdapted ℱ X := fun t ↦ by
    let _ : MeasurableSpace Ω := ℱ t
    have h1 : Measurable[ℱ t] (fun ω ↦ WithLp.ofLp (X t ω)) := measurable_pi_iff.mpr fun i ↦ by
      have hmi : Measurable[ℱ t] (fun ω ↦ x₀.ofLp i + B i t ω) :=
        measurable_const.add (hB.2.2.1 i t)
      rwa [show (fun ω ↦ x₀.ofLp i + B i t ω) = fun ω ↦ (X t ω).ofLp i from
        funext fun ω ↦ (hX_coord t ω i).symm] at hmi
    have hm : Measurable[ℱ t] (X t) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp h1
    exact hm.stronglyMeasurable
  have hX0 : ∀ ω, 0 ≤ X 0 ω 0 := fun ω ↦ by
    have hx₀_pos : 0 < x₀.ofLp 0 := (mem_halfSpaceDomain d x₀).mp hx₀
    change 0 ≤ (X 0 ω).ofLp 0
    rw [hX_coord, hB0 ω, add_zero]
    exact hx₀_pos.le
  have hD_open : IsOpen D := isOpen_halfSpaceDomain d
  have hSk : IsSkorohodReflectionSolution ℱ D
      (conormalVector (fun _ ↦ 1) (fun _ ↦ -EuclideanSpace.single 0 1))
      X (halfSpaceReflectedProcess X) L :=
    isSkorohodReflectionSolution_halfSpace d ℱ hX_sa hX_cont hX0
  have hτ_st : IsStoppingTime ℱ (firstExitTime X D) :=
    hX_sa.adapted.isStoppingTime_firstExitTime hX_cont hD_open
  have hosc := ae_all_iff.mpr fun N : ℕ ↦
    (hB.coord_isFilteredPreBrownianReal i₀).ae_forall_infinite_signChanges_after_stoppingTime
      (Eventually.of_forall (hcB i₀)) (hτ_st.min (isStoppingTime_const ℱ (N : ℝ≥0)))
      (Eventually.of_forall fun ω ↦ ((min_le_right _ _).trans_lt (WithTop.coe_lt_top _)).ne)
  filter_upwards [hosc] with ω hosc_ω
  apply le_antisymm (hSk.firstExitTime_le_localTimeOnsetTime hX_cont hD_open ω)
  cases hτ : firstExitTime X D ω using WithTop.recTopCoe with
  | top => exact le_top
  | coe r =>
    have hX0_mem : X 0 ω ∈ D := by
      rw [mem_halfSpaceDomain, hX_coord, hB0 ω, add_zero]
      exact (mem_halfSpaceDomain d x₀).mp hx₀
    have hfront : X r ω ∈ frontier D := by
      have hf := mem_frontier_of_firstExitTime_lt_top hD_open (hX_cont ω) hX0_mem
        (by rw [hτ]; exact WithTop.coe_lt_top r)
      rwa [hτ, WithTop.untopD_coe] at hf
    have hXr0 : (X r ω).ofLp 0 = 0 := by
      rwa [frontier_halfSpaceDomain] at hfront
    have hBr : x₀.ofLp 0 + B i₀ r ω = 0 := by
      simpa only [hX_coord, i₀] using hXr0
    obtain ⟨N, hrN⟩ := exists_nat_gt (r : ℝ)
    have hrN' : (r : WithTop ℝ≥0) < (N : ℝ≥0) :=
      WithTop.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hrN)
    have hmin_eq : min (firstExitTime X D ω) (N : ℝ≥0) = (r : WithTop ℝ≥0) := by
      rw [hτ]; exact min_eq_left hrN'.le
    have hle_all : ∀ ε : ℝ≥0, 0 < ε →
        localTimeOnsetTime L ω ≤ ((r + ε : ℝ≥0) : WithTop ℝ≥0) := by
      intro ε hε
      obtain ⟨_, hneg, _⟩ := hosc_ω N ε hε
      obtain ⟨δ, hδ_mem, hδ_lt⟩ := hneg.nonempty
      rw [hmin_eq, WithTop.untopD_coe] at hδ_lt
      have hX_neg : (X (δ + r) ω).ofLp 0 < 0 := by
        have : (X (δ + r) ω).ofLp 0 = x₀.ofLp 0 + B i₀ (δ + r) ω := hX_coord (δ + r) ω 0
        linarith
      have hL_pos : 0 < L (r + ε) ω := by
        have hδr_le : δ + r ≤ r + ε := by
          rw [add_comm]
          exact add_le_add_right hδ_mem.2 r
        have hc0 : Continuous (fun s : ℝ≥0 ↦ (X s ω).ofLp 0) :=
          (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp
            (hX_cont ω))
        have hf_cont : Continuous (fun s : ℝ≥0 ↦ max (0 : ℝ) (-(X s ω 0))) :=
          continuous_const.max hc0.neg
        have hbdd : BddAbove ((fun s : ℝ≥0 ↦ max 0 (-(X s ω 0))) '' Icc 0 (r + ε)) :=
          (isCompact_Icc.image hf_cont).bddAbove
        have hle_sup : -(X (δ + r) ω 0) ≤
            sSup ((fun s : ℝ≥0 ↦ max 0 (-(X s ω 0))) '' Icc 0 (r + ε)) :=
          (le_max_right 0 _).trans (le_csSup hbdd ⟨δ + r, ⟨zero_le, hδr_le⟩, rfl⟩)
        have hX_neg' : (X (δ + r) ω 0) < 0 := hX_neg
        rw [show L (r + ε) ω = halfSpaceLocalTime X (r + ε) ω from rfl, halfSpaceLocalTime_def]
        linarith
      exact csInf_le ⟨0, fun _ _ ↦ zero_le⟩ ⟨r + ε, rfl, hL_pos⟩
    cases hlt_case : localTimeOnsetTime L ω using WithTop.recTopCoe with
    | top =>
      exfalso
      have h1 := hle_all 1 zero_lt_one
      rw [hlt_case] at h1
      exact not_le_of_gt (WithTop.coe_lt_top (r + 1)) h1
    | coe t₀ =>
      rw [WithTop.coe_le_coe]
      refine NNReal.coe_le_coe.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      have h1 := hle_all ⟨ε, hε.le⟩ (Subtype.mk_lt_mk.mpr hε)
      rw [hlt_case, WithTop.coe_le_coe] at h1
      exact NNReal.coe_le_coe.mp h1

end LocalTimeOnset

/-! ### Section 2: Stopped Dirichlet Martingale Process (Eq. (3.16)) -/

section DirichletMartingaleDefs

variable {d : ℕ} {Ω : Type*}

/-- Stopped Dirichlet boundary value problem martingale process $M^u_{t \wedge \tau_D}$:
$$M^u_{t \wedge \tau_D}(\omega) = u(\mathbf{X}_{t \wedge \tau_D}(\omega)) -
u(\mathbf{X}_0(\omega)) - \int_0^{t \wedge \tau_D} \bigl(f(\mathbf{X}_s(\omega),
u(\mathbf{X}_s(\omega))) - v(\mathbf{X}_s(\omega))\bigr)\,ds.$$ -/
def dirichletMartingaleProcess
    (V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (τ : Ω → WithTop ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  let tτ : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ ω)).untopD 0
  u (X tτ ω) - u (X 0 ω) -
    ∫ s in (0 : ℝ)..(tτ : ℝ),
      (f (X s.toNNReal ω) (u (X s.toNNReal ω)) -
        potentialShorthand V u (X s.toNNReal ω))

/-- Function-level unfolding of `dirichletMartingaleProcess`. -/
theorem dirichletMartingaleProcess_def
    (V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (τ : Ω → WithTop ℝ≥0) :
    dirichletMartingaleProcess V f u X τ = fun (t : ℝ≥0) ω ↦
      let tτ : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ ω)).untopD 0
      u (X tτ ω) - u (X 0 ω) -
        ∫ s in (0 : ℝ)..(tτ : ℝ),
          (f (X s.toNNReal ω) (u (X s.toNNReal ω)) -
            potentialShorthand V u (X s.toNNReal ω)) :=
  rfl

/-- Pointwise evaluation of `dirichletMartingaleProcess`. -/
@[simp, grind =]
theorem dirichletMartingaleProcess_apply
    (V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (τ : Ω → WithTop ℝ≥0)
    (t : ℝ≥0) (ω : Ω) :
    dirichletMartingaleProcess V f u X τ t ω =
      let tτ : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ ω)).untopD 0
      u (X tτ ω) - u (X 0 ω) -
        ∫ s in (0 : ℝ)..(tτ : ℝ),
          (f (X s.toNNReal ω) (u (X s.toNNReal ω)) -
            potentialShorthand V u (X s.toNNReal ω)) :=
  rfl

/-- At `t = 0`, `dirichletMartingaleProcess` vanishes identically. -/
theorem dirichletMartingaleProcess_zero
    (V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    dirichletMartingaleProcess V f u X τ 0 ω = 0 := by
  simp [dirichletMartingaleProcess_apply]

/-- Relation to `stoppedProcess`: `dirichletMartingaleProcess V f u X τ` is the stopped process of
the unreflected Dynkin martingale `robinMartingaleProcess V f 0 0 u X (fun _ _ ↦ 0)` at `τ`. -/
theorem dirichletMartingaleProcess_eq_stoppedProcess_unreflected
    (V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (τ : Ω → WithTop ℝ≥0)
    (t : ℝ≥0) (ω : Ω) :
    dirichletMartingaleProcess V f u X τ t ω =
      stoppedProcess (robinMartingaleProcess V f 0 0 u X (fun _ _ ↦ 0)) τ t ω := by
  have hmin_lt : min (t : WithTop ℝ≥0) (τ ω) < ⊤ :=
    (min_le_left _ _).trans_lt (WithTop.coe_lt_top t)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hmin_lt.ne
  have hst : stieltjesProcessIntegral
      (fun s ω' ↦ (0 : ℝ) - 0 * u (X s ω')) (fun _ _ ↦ (0 : ℝ)) r ω = 0 := by
    have h0 : (fun (s : ℝ≥0) (ω' : Ω) ↦ (0 : ℝ) - 0 * u (X s ω')) = 0 := by ext; simp
    rw [h0]
    exact stieltjesProcessIntegral_zero_left (fun _ _ ↦ (0 : ℝ)) r ω
  simp only [dirichletMartingaleProcess_apply, stoppedProcess, robinMartingaleProcess_apply, ← hr,
    WithTop.untopD_coe, Pi.zero_apply]
  change u (X r ω) - u (X 0 ω) -
    (∫ s in (0 : ℝ)..(r : ℝ),
      (f (X s.toNNReal ω) (u (X s.toNNReal ω)) - potentialShorthand V u (X s.toNNReal ω))) =
    u (X r ω) - u (X 0 ω) -
      (∫ s in (0 : ℝ)..(r : ℝ),
        (f (X s.toNNReal ω) (u (X s.toNNReal ω)) - potentialShorthand V u (X s.toNNReal ω))) +
      stieltjesProcessIntegral (fun s ω' ↦ (0 : ℝ) - 0 * u (X s ω')) (fun _ _ ↦ (0 : ℝ)) r ω
  rw [hst, add_zero]

end DirichletMartingaleDefs

section DirichletMartingaleTheorems

private lemma riemannSum_tendsto_intervalIntegral_nnreal {g : ℝ → ℝ} (hg : Continuous g)
    (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ((t : ℝ) / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1),
      g ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), g s)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have huc : UniformContinuousOn g (Icc (0 : ℝ) (t : ℝ)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc
    (ε / ((t : ℝ) + 1)) (div_pos hε (by positivity))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((t : ℝ) / δ)
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hstep_nn : 0 ≤ (t : ℝ) / ((n : ℝ) + 1) := div_nonneg t.coe_nonneg hn1_pos.le
  have hstep_lt : (t : ℝ) / ((n : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hn1_pos]
    have h1 : (t : ℝ) < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN₀
    have h2 : (N₀ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hn
    nlinarith
  let pts : ℕ → ℝ := fun k ↦ (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
  have hpts_mono : Monotone pts := fun a b hab ↦
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) t.coe_nonneg) hn1_pos.le
  have hpts0 : pts 0 = 0 := by simp [pts]
  have hptsn : pts (n + 1) = (t : ℝ) := by
    dsimp only [pts]; push_cast; field_simp [hn1_pos.ne']
  have hsum_int : (∫ s in (0 : ℝ)..(t : ℝ), g s) =
      ∑ k ∈ Finset.range (n + 1), ∫ s in pts k..pts (k + 1), g s := by
    rw [← hpts0, ← hptsn]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hg.intervalIntegrable _ _)).symm
  have hsum_riem : ((t : ℝ) / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1), g (pts k) =
      ∑ k ∈ Finset.range (n + 1), ∫ _s in pts k..pts (k + 1), g (pts k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    congr 1; dsimp only [pts]; push_cast; ring
  rw [Real.dist_eq, hsum_int, hsum_riem, ← Finset.sum_sub_distrib]
  have hterm_le (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      |∫ s in pts k..pts (k + 1), (g (pts k) - g s)| ≤
        (ε / ((t : ℝ) + 1)) * (pts (k + 1) - pts k) := by
    have hk_le : k + 1 ≤ n + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hsub_lt : pts (k + 1) - pts k < δ := by
      have hdiff : pts (k + 1) - pts k = (t : ℝ) / ((n : ℝ) + 1) := by
        dsimp only [pts]; push_cast; ring
      rw [hdiff]; exact hstep_lt
    have hint_diff : (∫ s in pts k..pts (k + 1), g (pts k)) -
        (∫ s in pts k..pts (k + 1), g s) =
        ∫ s in pts k..pts (k + 1), (g (pts k) - g s) :=
      (intervalIntegral.integral_sub intervalIntegrable_const
        (hg.intervalIntegrable _ _)).symm
    have hle_ab : pts k ≤ pts (k + 1) := hpts_mono (Nat.le_succ k)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := pts k) (b := pts (k + 1))
      (C := ε / ((t : ℝ) + 1)) (f := fun s ↦ g (pts k) - g s) fun s hs ↦ by
        rw [Set.uIoc_of_le hle_ab] at hs
        have hpk_mem : pts k ∈ Icc (0 : ℝ) (t : ℝ) :=
          ⟨hpts0 ▸ hpts_mono (Nat.zero_le k),
           hptsn ▸ hpts_mono (Finset.mem_range.mp hk).le⟩
        have hs_mem : s ∈ Icc (0 : ℝ) (t : ℝ) :=
          ⟨(hpts0 ▸ hpts_mono (Nat.zero_le k)).trans hs.1.le,
           hs.2.trans (hptsn ▸ hpts_mono hk_le)⟩
        have hd_s : |pts k - s| < δ := by
          rw [abs_of_nonpos (sub_nonpos.mpr hs.1.le), neg_sub]
          linarith [hs.2]
        simpa only [Real.norm_eq_abs, ← Real.dist_eq] using
          (hδ (pts k) hpk_mem s hs_mem hd_s).le
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_ab)] using hb
  calc |∑ k ∈ Finset.range (n + 1), ((∫ s in pts k..pts (k + 1), g (pts k)) -
          ∫ s in pts k..pts (k + 1), g s)|
      ≤ ∑ k ∈ Finset.range (n + 1),
          |(∫ s in pts k..pts (k + 1), g (pts k)) - ∫ s in pts k..pts (k + 1), g s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), (ε / ((t : ℝ) + 1)) * (pts (k + 1) - pts k) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [← intervalIntegral.integral_sub intervalIntegrable_const
          (hg.intervalIntegrable _ _)]
        exact hterm_le k hk
    _ = (ε / ((t : ℝ) + 1)) * ((t : ℝ) - 0) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub pts (n + 1), hptsn, hpts0]
    _ < ε := by
        rw [sub_zero, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [t.coe_nonneg]

private lemma continuous_unreflected_robinMartingaleProcess {d : ℕ} {Ω : Type*}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hu : Continuous u)
    (hrhs : Continuous (fun x ↦ f x (u x) - potentialShorthand V u x))
    (hXc : ∀ ω, Continuous (fun t ↦ X t ω)) (ω : Ω) :
    Continuous (fun t ↦ robinMartingaleProcess V f 0 0 u X (fun _ _ ↦ 0) t ω) := by
  have hint : Continuous (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ),
      (f (X s.toNNReal ω) (u (X s.toNNReal ω)) -
        potentialShorthand V u (X s.toNNReal ω))) := by
    have hcont_s : Continuous (fun s : ℝ ↦
        f (X s.toNNReal ω) (u (X s.toNNReal ω)) -
          potentialShorthand V u (X s.toNNReal ω)) :=
      hrhs.comp ((hXc ω).comp continuous_real_toNNReal)
    exact (intervalIntegral.continuous_primitive
      (fun a b ↦ hcont_s.intervalIntegrable a b) 0).comp NNReal.continuous_coe
  have hst (t : ℝ≥0) : stieltjesProcessIntegral
      (fun s ω' ↦ (0 : ℝ) - 0 * u (X s ω')) (fun _ _ ↦ (0 : ℝ)) t ω = 0 := by
    have h0 : (fun (s : ℝ≥0) (ω' : Ω) ↦ (0 : ℝ) - 0 * u (X s ω')) = 0 := by ext; simp
    rw [h0]
    exact stieltjesProcessIntegral_zero_left (fun _ _ ↦ (0 : ℝ)) t ω
  have heq : (fun t ↦ robinMartingaleProcess V f 0 0 u X (fun _ _ ↦ 0) t ω) =
      fun t ↦ u (X t ω) - u (X 0 ω) -
        (∫ s in (0 : ℝ)..(t : ℝ),
          (f (X s.toNNReal ω) (u (X s.toNNReal ω)) -
            potentialShorthand V u (X s.toNNReal ω))) + 0 := funext fun t ↦ by
    simp only [robinMartingaleProcess_apply, Pi.zero_apply]
    rw [hst t]
  rw [heq]
  exact (((hu.comp (hXc ω)).sub continuous_const).sub hint).add continuous_const

private lemma stronglyAdapted_unreflected_robinMartingaleProcess {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_sa : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous (fun t ↦ X t ω))
    (hu : Continuous u)
    (hrhs : Continuous (fun x ↦ f x (u x) - potentialShorthand V u x)) :
    StronglyAdapted ℱ (robinMartingaleProcess V f 0 0 u X (fun _ _ ↦ 0)) := fun t ↦ by
  let _ : MeasurableSpace Ω := ℱ t
  have hu_at (s : ℝ≥0) (hs : s ≤ t) : StronglyMeasurable[ℱ t] (fun ω ↦ u (X s ω)) :=
    (hu.measurable.comp ((hX_sa s).mono (ℱ.mono hs)).measurable).stronglyMeasurable
  have hr_at (s : ℝ≥0) (hs : s ≤ t) : StronglyMeasurable[ℱ t]
      (fun ω ↦ f (X s ω) (u (X s ω)) - potentialShorthand V u (X s ω)) :=
    (hrhs.measurable.comp ((hX_sa s).mono (ℱ.mono hs)).measurable).stronglyMeasurable
  have hint_sm : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ),
      (f (X s.toNNReal ω) (u (X s.toNNReal ω)) -
        potentialShorthand V u (X s.toNNReal ω))) := by
    let rsum (n : ℕ) (ω : Ω) : ℝ :=
      ((t : ℝ) / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1),
        (f (X (((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal) ω)
            (u (X (((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal) ω)) -
          potentialShorthand V u (X (((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal) ω))
    have hrsum_sm (n : ℕ) : StronglyMeasurable[ℱ t] (rsum n) := by
      refine stronglyMeasurable_const.mul
        (Finset.stronglyMeasurable_fun_sum (Finset.range (n + 1)) fun k hk ↦ ?_)
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hs_le : ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal ≤ t := by
        rw [Real.toNNReal_le_iff_le_coe, div_le_iff₀ (by positivity)]
        have h1 : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hk_le
        nlinarith [t.coe_nonneg]
      exact hr_at _ hs_le
    refine stronglyMeasurable_of_tendsto atTop hrsum_sm (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    have hcont_s : Continuous (fun s : ℝ ↦
        f (X s.toNNReal ω) (u (X s.toNNReal ω)) -
          potentialShorthand V u (X s.toNNReal ω)) :=
      hrhs.comp ((hXc ω).comp continuous_real_toNNReal)
    exact (riemannSum_tendsto_intervalIntegral_nnreal hcont_s t).congr fun n ↦ by
      simp only [rsum]
  have hst (ω : Ω) : stieltjesProcessIntegral
      (fun s ω' ↦ (0 : ℝ) - 0 * u (X s ω')) (fun _ _ ↦ (0 : ℝ)) t ω = 0 := by
    have h0 : (fun (s : ℝ≥0) (ω' : Ω) ↦ (0 : ℝ) - 0 * u (X s ω')) = 0 := by ext; simp
    rw [h0]
    exact stieltjesProcessIntegral_zero_left (fun _ _ ↦ (0 : ℝ)) t ω
  have heq : robinMartingaleProcess V f 0 0 u X (fun _ _ ↦ 0) t =
      fun ω ↦ u (X t ω) - u (X 0 ω) -
        (∫ s in (0 : ℝ)..(t : ℝ),
          (f (X s.toNNReal ω) (u (X s.toNNReal ω)) -
            potentialShorthand V u (X s.toNNReal ω))) + 0 := funext fun ω ↦ by
    simp only [robinMartingaleProcess_apply, Pi.zero_apply]
    rw [hst ω]
  rw [heq]
  exact (((hu_at t le_rfl).sub (hu_at 0 zero_le)).sub hint_sm).add stronglyMeasurable_const

private lemma locallyBrownianIntegrable_finset_sum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {ι : Type*} (s : Finset ι)
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (H i)) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, H i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change LocallyBrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ))
    have h0 : (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = fun _ ω ↦ (0 : Ω → ℝ) ω := rfl
    rw [h0]
    exact (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P) (ξ := 0)).mpr
      stronglyMeasurable_const
  | @insert a s ha ih =>
    have heq : (fun t ω ↦ ∑ i ∈ insert a s, H i t ω) =
        fun t ω ↦ H a t ω + ∑ i ∈ s, H i t ω := by
      ext t ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hH a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))

/-- Pathwise continuity of `dirichletMartingaleProcess V f u X τ` when `u`,
`x ↦ f x (u x) - potentialShorthand V u x`, and `X` are continuous. -/
theorem continuous_dirichletMartingaleProcess {d : ℕ} {Ω : Type*}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (τ : Ω → WithTop ℝ≥0)
    (hu : Continuous u)
    (hrhs : Continuous (fun x ↦ f x (u x) - potentialShorthand V u x))
    (hXc : ∀ ω, Continuous (fun t ↦ X t ω)) (ω : Ω) :
    Continuous (fun t ↦ dirichletMartingaleProcess V f u X τ t ω) := by
  have heq : (fun t ↦ dirichletMartingaleProcess V f u X τ t ω) =
      fun t ↦ stoppedProcess (robinMartingaleProcess V f 0 0 u X (fun _ _ ↦ 0)) τ t ω :=
    funext fun t ↦ dirichletMartingaleProcess_eq_stoppedProcess_unreflected V f u X τ t ω
  rw [heq]
  set Y := robinMartingaleProcess V f 0 0 u X (fun _ _ ↦ 0)
  have hY : Continuous (fun t ↦ Y t ω) :=
    continuous_unreflected_robinMartingaleProcess hu hrhs hXc ω
  cases hτ : τ ω with
  | top =>
    have htop : (fun t ↦ stoppedProcess Y τ t ω) = fun t ↦ Y t ω := funext fun t ↦ by
      simp only [stoppedProcess, hτ, min_top_right]
      rfl
    rw [htop]
    exact hY
  | coe r =>
    have hcoe : (fun t ↦ stoppedProcess Y τ t ω) = fun t ↦ Y (min t r) ω := funext fun t ↦ by
      simp only [stoppedProcess, hτ]
      rw [← WithTop.coe_min]
      rfl
    rw [hcoe]
    exact hY.comp (continuous_id.min continuous_const)

/-- Strong adaptedness of `dirichletMartingaleProcess V f u X τ` with respect to `ℱ` for any
`ℱ`-stopping time `τ`. -/
theorem stronglyAdapted_dirichletMartingaleProcess {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {τ : Ω → WithTop ℝ≥0}
    (hX_sa : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous (fun t ↦ X t ω))
    (hτ : IsStoppingTime ℱ τ) (hu : Continuous u)
    (hrhs : Continuous (fun x ↦ f x (u x) - potentialShorthand V u x)) :
    StronglyAdapted ℱ (dirichletMartingaleProcess V f u X τ) := by
  have heq : dirichletMartingaleProcess V f u X τ =
      stoppedProcess (robinMartingaleProcess V f 0 0 u X (fun _ _ ↦ 0)) τ :=
    funext fun t ↦ funext fun ω ↦
      dirichletMartingaleProcess_eq_stoppedProcess_unreflected V f u X τ t ω
  rw [heq]
  have hprog := (stronglyAdapted_unreflected_robinMartingaleProcess hX_sa hXc hu hrhs
    ).isStronglyProgressive_of_continuous
      (continuous_unreflected_robinMartingaleProcess hu hrhs hXc)
  exact hprog.stronglyAdapted_stoppedProcess hτ

/-- **Exact pre-exit reduction from Robin to Dirichlet martingale**: for any
Skorohod reflection solution `(Xref, L)` on an open domain `D` and any stopping level
`τ ω ≤ firstExitTime X D ω`, the stopped Robin martingale
`stoppedProcess (robinMartingaleProcess V f c g u Xref L) τ` coincides pathwise with
`dirichletMartingaleProcess V f u X τ` (the local-time boundary integral vanishes identically). -/
theorem stoppedProcess_robinMartingaleProcess_eq_dirichletMartingaleProcess
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hSk : IsSkorohodReflectionSolution ℱ D γ X Xref L)
    (hXc : ∀ ω, Continuous (fun t ↦ X t ω)) (hD : IsOpen D)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (c g : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) {τ : Ω → WithTop ℝ≥0}
    (hτ : ∀ ω, τ ω ≤ firstExitTime X D ω) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess (robinMartingaleProcess V f c g u Xref L) τ t ω =
      dirichletMartingaleProcess V f u X τ t ω := by
  have hmin_lt : min (t : WithTop ℝ≥0) (τ ω) < ⊤ :=
    (min_le_left _ _).trans_lt (WithTop.coe_lt_top t)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hmin_lt.ne
  have hr_le : (r : WithTop ℝ≥0) ≤ firstExitTime X D ω :=
    hr ▸ (min_le_right _ _).trans (hτ ω)
  obtain ⟨hL0, hXref_eq⟩ := hSk.localTime_and_reflected_eq_of_le_firstExitTime hXc hD hr_le
  have hL_le : ∀ s ≤ r, L s ω = 0 := fun s hs ↦
    le_antisymm (hL0 ▸ hSk.monotone_L ω hs) (hSk.L_zero ω ▸ hSk.monotone_L ω zero_le)
  have hint_eq :
      (∫ s in (0 : ℝ)..(r : ℝ),
        (f (Xref s.toNNReal ω) (u (Xref s.toNNReal ω)) -
          potentialShorthand V u (Xref s.toNNReal ω))) =
      ∫ s in (0 : ℝ)..(r : ℝ),
        (f (X s.toNNReal ω) (u (X s.toNNReal ω)) -
          potentialShorthand V u (X s.toNNReal ω)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le r.coe_nonneg] at hs
    have hs_le : s.toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.mpr hs.2
    rw [hXref_eq s.toNNReal hs_le]
  simp only [stoppedProcess, robinMartingaleProcess_apply, dirichletMartingaleProcess_apply, ← hr,
    WithTop.untopD_coe]
  change u (Xref r ω) - u (Xref 0 ω) -
    (∫ s in (0 : ℝ)..(r : ℝ),
      (f (Xref s.toNNReal ω) (u (Xref s.toNNReal ω)) -
        potentialShorthand V u (Xref s.toNNReal ω))) +
    stieltjesProcessIntegral (fun s ω' ↦ g (Xref s ω') - c (Xref s ω') * u (Xref s ω')) L r ω =
    u (X r ω) - u (X 0 ω) -
      (∫ s in (0 : ℝ)..(r : ℝ),
        (f (X s.toNNReal ω) (u (X s.toNNReal ω)) - potentialShorthand V u (X s.toNNReal ω)))
  rw [hXref_eq r le_rfl, hXref_eq 0 zero_le, hint_eq,
    stieltjesProcessIntegral_eq_zero_of_left_eq_zero _ hL_le, add_zero]

/-- **Stochastic integral representation of the stopped Dirichlet martingale**: for a
$C^2$ solution `u` of $\mathcal{L} u + V(x, u, \nabla u) = f(x, u)$ on `D`,
`dirichletMartingaleProcess V f u X (firstExitTime X D)` equals the stopped Itô stochastic integral
`P`-a.s. -/
theorem dirichletMartingaleProcess_eq_ae_stopped_multiLocalItoIntegral
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsEllipticItoDiffusion hB μ σ X) (hXc : ∀ ω, Continuous (fun t ↦ X t ω))
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x ∈ D, ellipticGenerator μ σ u x + V x (u x) (gradient u x) = f x (u x)) :
    let τ := firstExitTime X D
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      dirichletMartingaleProcess V f u X τ t ω =
        stoppedProcess (multiLocalItoIntegral hB
          (fun j s ω' ↦ ∑ i : Fin d,
            fderiv ℝ u (X s ω') (EuclideanSpace.single i 1) * σ (X s ω') i j)) τ t ω := by
  let τ := firstExitTime X D
  filter_upwards [ae_all_iff.mpr fun N : ℕ ↦
    ito_formula_elliptic_diffusion_of_continuous hX hXc hu (N : ℝ≥0)] with ω hito t
  have hmin_lt : min (t : WithTop ℝ≥0) (τ ω) < ⊤ :=
    (min_le_left _ _).trans_lt (WithTop.coe_lt_top t)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hmin_lt.ne
  obtain ⟨N, hr_le_N⟩ := exists_nat_ge (r : ℝ)
  have hr_le_τ : (r : WithTop ℝ≥0) ≤ τ ω := hr ▸ min_le_right _ _
  have hint_eq :
      (∫ s in (0 : ℝ)..(r : ℝ),
        (f (X s.toNNReal ω) (u (X s.toNNReal ω)) -
          potentialShorthand V u (X s.toNNReal ω))) =
      ∫ s in (0 : ℝ)..(r : ℝ), ellipticGenerator μ σ u (X s.toNNReal ω) := by
    rw [intervalIntegral.integral_of_le r.coe_nonneg,
      intervalIntegral.integral_of_le r.coe_nonneg,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs_lt_r : s.toNNReal < r := (Real.toNNReal_lt_iff_lt_coe hs.1.le).mpr hs.2
    have hsD : X s.toNNReal ω ∈ D :=
      mem_of_lt_firstExitTime ((WithTop.coe_lt_coe.mpr hs_lt_r).trans_le hr_le_τ)
    have hp := hpde (X s.toNNReal ω) hsD
    simp only [potentialShorthand_apply]
    linarith
  have hlhs : dirichletMartingaleProcess V f u X τ t ω =
      u (X r ω) - u (X 0 ω) -
        ∫ s in (0 : ℝ)..(r : ℝ),
          (f (X s.toNNReal ω) (u (X s.toNNReal ω)) -
            potentialShorthand V u (X s.toNNReal ω)) := by
    simp only [dirichletMartingaleProcess_apply, ← hr]
    rfl
  have hrhs : stoppedProcess (multiLocalItoIntegral hB
      (fun j s ω' ↦ ∑ i : Fin d,
        fderiv ℝ u (X s ω') (EuclideanSpace.single i 1) * σ (X s ω') i j)) τ t ω =
      multiLocalItoIntegral hB
        (fun j s ω' ↦ ∑ i : Fin d,
          fderiv ℝ u (X s ω') (EuclideanSpace.single i 1) * σ (X s ω') i j) r ω := by
    simp only [stoppedProcess, ← hr]
    rfl
  rw [hlhs, hrhs, hint_eq, hito N r (NNReal.coe_le_coe.mp hr_le_N), add_sub_cancel_left]

/-- **Native local martingale property of `dirichletMartingaleProcess`**: on any raw
filtration `ℱ` (without right-continuity or null-completion hypotheses), for an elliptic Itô
diffusion `X` and any $u \in C^2(\mathbb{R}^d)$ solving $\mathcal{L}u + V(x, u, \nabla u) = f(x, u)$
on an open domain `D`, `dirichletMartingaleProcess V f u X (firstExitTime X D)` is a native
`(ℱ, P)`-local martingale. -/
theorem locally_martingale_dirichletMartingaleProcess
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsEllipticItoDiffusion hB μ σ X) (hXc : ∀ ω, Continuous (fun t ↦ X t ω))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hrhs : Continuous (fun x ↦ f x (u x) - potentialShorthand V u x))
    (hpde : ∀ x ∈ D, ellipticGenerator μ σ u x + V x (u x) (gradient u x) = f x (u x)) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ
      (dirichletMartingaleProcess V f u X (firstExitTime X D)) P := by
  let τ := firstExitTime X D
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  let Hu : Fin d → ℝ≥0 → Ω → ℝ := fun j s ω' ↦
    ∑ i : Fin d, fderiv ℝ u (X s ω') (e i) * σ (X s ω') i j
  have hHu_lbi (j : Fin d) : LocallyBrownianIntegrable ℱ P (Hu j) := by
    refine locallyBrownianIntegrable_finset_sum Finset.univ fun i _ ↦ ?_
    have hGc : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ u z (e i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp
        ((hu.fderiv_right (m := 1) le_rfl).continuous)
    have hG_sa : StronglyAdapted ℱ (fun s ω' ↦ fderiv ℝ u (X s ω') (e i)) := fun s ↦ by
      let _ : MeasurableSpace Ω := ℱ s
      exact (hGc.measurable.comp (hX.stronglyAdapted_X s).measurable).stronglyMeasurable
    exact (hX.locallyBrownianIntegrable_diff i j).mul_continuous_adapted hG_sa
      (fun ω ↦ hGc.comp (hXc ω))
  have hτ_st : IsStoppingTime ℱ τ :=
    hX.stronglyAdapted_X.adapted.isStoppingTime_firstExitTime hXc hD
  have hHu_stop_lbi (j : Fin d) :
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then Hu j s ω else 0) :=
    (hHu_lbi j).ite_le hτ_st
  have hloc := hB.locally_martingale_multiLocalItoIntegral hX.ae_continuous_B hHu_stop_lbi
  have hind1 :
      multiLocalItoIntegral hB (fun j s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then Hu j s ω else 0) ≡ᵐ[P]
        stoppedProcess (multiLocalItoIntegral hB Hu) τ :=
    (hB.stoppedProcess_multiLocalItoIntegral_indist hX.ae_continuous_B hHu_lbi hτ_st).symm
  have hind2 :
      stoppedProcess (multiLocalItoIntegral hB Hu) τ ≡ᵐ[P]
        dirichletMartingaleProcess V f u X τ :=
    (dirichletMartingaleProcess_eq_ae_stopped_multiLocalItoIntegral hX hXc hu hpde).mono
      fun ω hω t ↦ (hω t).symm
  have hM_prog : IsStronglyProgressive ℱ (dirichletMartingaleProcess V f u X τ) :=
    (stronglyAdapted_dirichletMartingaleProcess hX.stronglyAdapted_X hXc hτ_st hu.continuous
      hrhs).isStronglyProgressive_of_continuous
      (continuous_dirichletMartingaleProcess τ hu.continuous hrhs hXc)
  exact hM_prog.locally_martingale_of_indist hloc (hind1.trans hind2)

/-- **Unbounded-domain global `Martingale` property of `dirichletMartingaleProcess`**: when each
stopped diffusion-gradient coordinate is `BrownianIntegrable ℱ P`,
`dirichletMartingaleProcess V f u X (firstExitTime X D)` is a true `(ℱ, P)`-martingale. -/
theorem martingale_dirichletMartingaleProcess_of_brownianIntegrable
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsEllipticItoDiffusion hB μ σ X) (hXc : ∀ ω, Continuous (fun t ↦ X t ω))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hrhs : Continuous (fun x ↦ f x (u x) - potentialShorthand V u x))
    (hpde : ∀ x ∈ D, ellipticGenerator μ σ u x + V x (u x) (gradient u x) = f x (u x))
    (hbi : ∀ j : Fin d, BrownianIntegrable ℱ P (fun s ω' ↦
      if (s : WithTop ℝ≥0) ≤ firstExitTime X D ω' then
        ∑ i : Fin d, fderiv ℝ u (X s ω') (EuclideanSpace.single i 1) * σ (X s ω') i j
      else 0)) :
    Martingale (dirichletMartingaleProcess V f u X (firstExitTime X D)) ℱ P := by
  let τ := firstExitTime X D
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  let Hu : Fin d → ℝ≥0 → Ω → ℝ := fun j s ω' ↦
    ∑ i : Fin d, fderiv ℝ u (X s ω') (e i) * σ (X s ω') i j
  let Hu_stop : Fin d → ℝ≥0 → Ω → ℝ := fun j s ω' ↦
    if (s : WithTop ℝ≥0) ≤ τ ω' then Hu j s ω' else 0
  have hHu_lbi (j : Fin d) : LocallyBrownianIntegrable ℱ P (Hu j) := by
    refine locallyBrownianIntegrable_finset_sum Finset.univ fun i _ ↦ ?_
    have hGc : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ u z (e i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp
        ((hu.fderiv_right (m := 1) le_rfl).continuous)
    have hG_sa : StronglyAdapted ℱ (fun s ω' ↦ fderiv ℝ u (X s ω') (e i)) := fun s ↦ by
      let _ : MeasurableSpace Ω := ℱ s
      exact (hGc.measurable.comp (hX.stronglyAdapted_X s).measurable).stronglyMeasurable
    exact (hX.locallyBrownianIntegrable_diff i j).mul_continuous_adapted hG_sa
      (fun ω ↦ hGc.comp (hXc ω))
  have hτ_st : IsStoppingTime ℱ τ :=
    hX.stronglyAdapted_X.adapted.isStoppingTime_firstExitTime hXc hD
  have hmart_indep : Martingale (indepMultiIto hB Hu_stop) ℱ P :=
    hB.martingale_indepMultiIto hX.ae_continuous_B hbi
  have hind_all : indepMultiIto hB Hu_stop ≡ᵐ[P] dirichletMartingaleProcess V f u X τ := by
    have h1 := (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hX.ae_continuous_B hbi).symm
    have h2 :=
      (hB.stoppedProcess_multiLocalItoIntegral_indist hX.ae_continuous_B hHu_lbi hτ_st).symm
    have h3 := (dirichletMartingaleProcess_eq_ae_stopped_multiLocalItoIntegral hX hXc hu hpde
      ).mono fun ω hω t ↦ (hω t).symm
    exact h1.trans (h2.trans h3)
  have hM_sa := stronglyAdapted_dirichletMartingaleProcess hX.stronglyAdapted_X hXc hτ_st
    hu.continuous hrhs
  refine hmart_indep.congr hM_sa fun t ↦ ?_
  filter_upwards [hind_all] with ω hω
  exact hω t

/-- Unbounded-domain zero expectation of `dirichletMartingaleProcess` under
`BrownianIntegrable`. -/
theorem integral_dirichletMartingaleProcess_eq_zero_of_brownianIntegrable
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsEllipticItoDiffusion hB μ σ X) (hXc : ∀ ω, Continuous (fun t ↦ X t ω))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hrhs : Continuous (fun x ↦ f x (u x) - potentialShorthand V u x))
    (hpde : ∀ x ∈ D, ellipticGenerator μ σ u x + V x (u x) (gradient u x) = f x (u x))
    (hbi : ∀ j : Fin d, BrownianIntegrable ℱ P (fun s ω' ↦
      if (s : WithTop ℝ≥0) ≤ firstExitTime X D ω' then
        ∑ i : Fin d, fderiv ℝ u (X s ω') (EuclideanSpace.single i 1) * σ (X s ω') i j
      else 0))
    (t : ℝ≥0) :
    ∫ ω, dirichletMartingaleProcess V f u X (firstExitTime X D) t ω ∂P = 0 := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hmart :=
    martingale_dirichletMartingaleProcess_of_brownianIntegrable hX hXc hD hu hrhs hpde hbi
  have hset := hmart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  simp only [setIntegral_univ, dirichletMartingaleProcess_zero, integral_zero] at hset
  exact hset.symm

/-- **Global `Martingale` property of `dirichletMartingaleProcess` on bounded domains**: for any
bounded open domain `D ⊆ ℝ^d` (`Bornology.IsBounded D`), an elliptic Itô diffusion `X` started in
`closure D` almost surely, and any $u \in C^2(\mathbb{R}^d)$ solving
$\mathcal{L}u + V(x, u, \nabla u) = f(x, u)$ on `D`, `dirichletMartingaleProcess V f u X
(firstExitTime X D)` is a true `(ℱ, P)`-martingale. -/
theorem martingale_dirichletMartingaleProcess
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsEllipticItoDiffusion hB μ σ X) (hXc : ∀ ω, Continuous (fun t ↦ X t ω))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω ∈ closure D)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hrhs : Continuous (fun x ↦ f x (u x) - potentialShorthand V u x))
    (hpde : ∀ x ∈ D, ellipticGenerator μ σ u x + V x (u x) (gradient u x) = f x (u x)) :
    Martingale (dirichletMartingaleProcess V f u X (firstExitTime X D)) ℱ P := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let τ := firstExitTime X D
  have hτ_st : IsStoppingTime ℱ τ :=
    hX.stronglyAdapted_X.adapted.isStoppingTime_firstExitTime hXc hD
  have hM_sa := stronglyAdapted_dirichletMartingaleProcess hX.stronglyAdapted_X hXc hτ_st
    hu.continuous hrhs
  have hM_loc := locally_martingale_dirichletMartingaleProcess hX hXc hD hu hrhs hpde
  obtain ⟨Mu, hMu⟩ := hD_bdd.isCompact_closure.exists_bound_of_continuousOn
    hu.continuous.continuousOn
  obtain ⟨Mr, hMr⟩ := hD_bdd.isCompact_closure.exists_bound_of_continuousOn hrhs.continuousOn
  refine hM_sa.martingale_of_locally_martingale_of_bounded hM_loc fun K ↦
    ⟨2 * max 0 Mu + (K : ℝ) * max 0 Mr, ?_⟩
  filter_upwards [hX0] with ω hω0 s hs
  have hMu_nn : 0 ≤ max 0 Mu := le_max_left 0 Mu
  have hMr_nn : 0 ≤ max 0 Mr := le_max_left 0 Mr
  have hmin_lt : min (s : WithTop ℝ≥0) (τ ω) < ⊤ :=
    (min_le_left _ _).trans_lt (WithTop.coe_lt_top s)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hmin_lt.ne
  have hr_le_τ : (r : WithTop ℝ≥0) ≤ τ ω := hr ▸ min_le_right _ _
  have hr_le_K : r ≤ K := (WithTop.coe_le_coe.mp (hr ▸ min_le_left _ _)).trans hs
  have hXr_cl : X r ω ∈ closure D :=
    mem_closure_of_le_firstExitTime (hXc ω) hω0 hr_le_τ
  have hM_eq : dirichletMartingaleProcess V f u X τ s ω =
      u (X r ω) - u (X 0 ω) -
        ∫ u' in (0 : ℝ)..(r : ℝ),
          (f (X u'.toNNReal ω) (u (X u'.toNNReal ω)) -
            potentialShorthand V u (X u'.toNNReal ω)) := by
    simp only [dirichletMartingaleProcess_apply, ← hr]; rfl
  have hint_le : |∫ u' in (0 : ℝ)..(r : ℝ),
      (f (X u'.toNNReal ω) (u (X u'.toNNReal ω)) -
        potentialShorthand V u (X u'.toNNReal ω))| ≤ (K : ℝ) * max 0 Mr := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (r : ℝ))
      (C := max 0 Mr)
      (f := fun u' ↦ f (X u'.toNNReal ω) (u (X u'.toNNReal ω)) -
        potentialShorthand V u (X u'.toNNReal ω)) fun u' hu' ↦ by
        rw [Set.uIoc_of_le r.coe_nonneg] at hu'
        have hu'_le : u'.toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.mpr hu'.2
        have hXu'_cl : X u'.toNNReal ω ∈ closure D :=
          mem_closure_of_le_firstExitTime (hXc ω) hω0
            ((WithTop.coe_le_coe.mpr hu'_le).trans hr_le_τ)
        exact (hMr _ hXu'_cl).trans (le_max_right 0 Mr)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg r.coe_nonneg] at hb
    exact hb.trans (by
      rw [mul_comm (K : ℝ) (max 0 Mr)]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hr_le_K) hMr_nn)
  rw [Real.norm_eq_abs, hM_eq]
  have hu1 : |u (X r ω)| ≤ max 0 Mu :=
    (Real.norm_eq_abs _ ▸ hMu _ hXr_cl).trans (le_max_right 0 Mu)
  have hu0 : |u (X 0 ω)| ≤ max 0 Mu :=
    (Real.norm_eq_abs _ ▸ hMu _ hω0).trans (le_max_right 0 Mu)
  calc |u (X r ω) - u (X 0 ω) - ∫ u' in (0 : ℝ)..(r : ℝ),
          (f (X u'.toNNReal ω) (u (X u'.toNNReal ω)) -
            potentialShorthand V u (X u'.toNNReal ω))|
      ≤ |u (X r ω) - u (X 0 ω)| + |∫ u' in (0 : ℝ)..(r : ℝ),
          (f (X u'.toNNReal ω) (u (X u'.toNNReal ω)) -
            potentialShorthand V u (X u'.toNNReal ω))| := abs_sub _ _
    _ ≤ (|u (X r ω)| + |u (X 0 ω)|) + (K : ℝ) * max 0 Mr :=
        add_le_add (abs_sub _ _) hint_le
    _ ≤ 2 * max 0 Mu + (K : ℝ) * max 0 Mr := by linarith

/-- Zero expectation of `dirichletMartingaleProcess V f u X (firstExitTime X D)` on bounded open
domains at every time `t`. -/
theorem integral_dirichletMartingaleProcess_eq_zero
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsEllipticItoDiffusion hB μ σ X) (hXc : ∀ ω, Continuous (fun t ↦ X t ω))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω ∈ closure D)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hrhs : Continuous (fun x ↦ f x (u x) - potentialShorthand V u x))
    (hpde : ∀ x ∈ D, ellipticGenerator μ σ u x + V x (u x) (gradient u x) = f x (u x))
    (t : ℝ≥0) :
    ∫ ω, dirichletMartingaleProcess V f u X (firstExitTime X D) t ω ∂P = 0 := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hmart := martingale_dirichletMartingaleProcess hX hXc hD hD_bdd hX0 hu hrhs hpde
  have hset := hmart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  simp only [setIntegral_univ, dirichletMartingaleProcess_zero, integral_zero] at hset
  exact hset.symm

/-- **Bounded-$C^\infty$-ball stopped counterexample to row-indexed Brownian differentials
$dB_i(t)$**: on the bounded smooth unit ball $D = B(0, 1) \subset \mathbb{R}^2$
(`ballGaussGreenBundle 2 0 1`, unit outward normal) over canonical 2D Wiener space with $\mu = 0$,
uniformly positive-definite diffusion $A = \sigma_0 \sigma_0^{\top}$ for
$\sigma_0 = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, and harmonic linear solution
$u(x) = x_0 - 2 x_1$ stopped at $\tau_D = \mathrm{firstExitTime}\;X\;D$, the stopped Dirichlet
martingale $M^u_{t \wedge \tau_D}$ is a true `Martingale` with zero expectation, whereas its $L^2$
discrepancy at $t = 1$ from `stoppedProcess (paperEq310BrownianSum hB σ u X) τ 1` is strictly
positive. -/
theorem erratum_eq310_brownian_index_ball_counterexample :
    let d := 2
    let P := piGluedWienerMeasure (Fin d)
    let B := piGluedWienerProcess (Fin d)
    let ℱ := Filtration.natural (fun u ω (i : Fin d) ↦ B i u ω) fun u ↦
      (Measurable.of_eval fun i ↦
        (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
    let hB := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin d)
    let G := ballGaussGreenBundle d 0 1
    let D := G.interiorSet
    let σ₀ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j : Fin d ↦
      if i = 0 then (1 : ℝ) else if j = 1 then (1 : ℝ) else (0 : ℝ)
    let σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun _ ↦ σ₀
    let X := constCoeffDiffusion B 0 0 σ₀
    let τ := firstExitTime X D
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ x 0 - 2 * x 1
    IsOpen D ∧ Bornology.IsBounded D ∧
      (∀ x ∈ G.boundarySet, ‖G.outwardNormal x‖ = 1) ∧
      Matrix.PosDef (diffusionMatrix σ₀) ∧
      (∀ x ∈ closure D, ellipticGenerator (fun _ ↦ 0) σ u x = 0) ∧
      Martingale (dirichletMartingaleProcess (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) u X τ) ℱ P ∧
      (∀ t : ℝ≥0,
        ∫ ω, dirichletMartingaleProcess (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) u X τ t ω ∂P = 0) ∧
      0 < ∫ ω, (dirichletMartingaleProcess (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) u X τ 1 ω -
        stoppedProcess (paperEq310BrownianSum hB σ u X) τ 1 ω) ^ 2 ∂P := by
  intro d P B ℱ hB G D σ₀ σ X τ u
  have hP : IsProbabilityMeasure P := inferInstance
  have hD_eq : D = Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ballGaussGreenBundle_interiorSet d 0 1
  have hD_open : IsOpen D := hD_eq ▸ isOpen_ball
  have hD_bdd : Bornology.IsBounded D := hD_eq ▸ isBounded_ball
  have hn_unit : ∀ x ∈ G.boundarySet, ‖G.outwardNormal x‖ = 1 := fun x hx ↦ by
    have hfront : x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      simpa [G, ballGaussGreenBundle_boundarySet] using hx
    have hx' : ‖x‖ = 1 := by
      rw [frontier_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero,
        Metric.mem_sphere, dist_zero_right] at hfront
      exact hfront
    simp only [G, ballGaussGreenBundle_outwardNormal, sub_zero, hx', inv_one, one_smul]
  have hposDef : Matrix.PosDef (diffusionMatrix σ₀) := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isSymm_diffusionMatrix σ₀, fun v hv ↦ ?_⟩
    dsimp only [d] at v hv
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      refine hv (funext fun i ↦ ?_)
      fin_cases i
      · exact h.1
      · exact h.2
    have hexpand : dotProduct (star v) (Matrix.mulVec (diffusionMatrix σ₀) v) =
        (v 0) ^ 2 + (v 0 + v 1) ^ 2 := by
      simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec, diffusionMatrix_apply, σ₀]
      ring
    rw [hexpand]
    rcases hv01 with hv0 | hv1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv0) (sq_nonneg _)
    · have hv01' : v 0 + v 1 ≠ 0 ∨ v 0 ≠ 0 := by
        by_cases hv0' : v 0 = 0
        · left; rw [hv0', zero_add]; exact hv1
        · right; exact hv0'
      rcases hv01' with hsum | hv0'
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hsum)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv0') (sq_nonneg _)
  have hcB : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω) := fun k ↦
    .of_forall fun ω ↦ continuous_gluedWienerProcess (ω k)
  have hdiff := isEllipticItoDiffusion_constCoeff d 0 0 σ₀
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦ by
    have hc : Continuous (fun t ↦ fun i : Fin d ↦ X t ω i) := continuous_pi fun i ↦ by
      simp_rw [X, constCoeffDiffusion_apply]
      exact (continuous_const.add (NNReal.continuous_coe.mul continuous_const)).add
        (continuous_finsetSum Finset.univ fun k _ ↦
          continuous_const.mul (continuous_gluedWienerProcess (ω k)))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp hc
  have hX0_zero : ∀ ω, X 0 ω = 0 := fun ω ↦ by
    ext i
    have hB0 (k : Fin d) : B k 0 ω = 0 := by simp [B, piGluedWienerProcess_apply]
    simp [X, constCoeffDiffusion_apply, hB0]
  have hX0_mem : ∀ ω, X 0 ω ∈ D := fun ω ↦ by
    rw [hX0_zero ω, hD_eq]
    exact Metric.mem_ball_self one_pos
  have hu_cd : ContDiff ℝ 2 u :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).contDiff).sub
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin d)).contDiff)
  have hfd_u (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
      fderiv ℝ u x (EuclideanSpace.single i 1) = if i = 0 then (1 : ℝ) else -2 := by
    have hproj (k : Fin d) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y k)
        (EuclideanSpace.proj (𝕜 := ℝ) k) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    have hu_hd : HasFDerivAt u
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)) -
          (2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin d))) x :=
      (hproj 0).sub ((hproj 1).const_mul 2)
    rw [hu_hd.fderiv]
    fin_cases i <;> simp
  have hpde : ∀ x ∈ closure D, ellipticGenerator (fun _ ↦ 0) σ u x = 0 := fun x _ ↦ by
    have hfd2 : fderiv ℝ (fderiv ℝ u) x = 0 := by
      have hfd_const : fderiv ℝ u = fun _ ↦
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)) -
            (2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin d)) := funext fun y ↦ by
        have hproj (k : Fin d) : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z k)
            (EuclideanSpace.proj (𝕜 := ℝ) k) y :=
          (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
        exact ((hproj 0).sub ((hproj 1).const_mul 2)).fderiv
      rw [hfd_const, fderiv_const_apply]
    rw [ellipticGenerator_apply, ellipticGeneratorWithMatrix_apply, hfd2]
    simp
  have hrhs0 : Continuous (fun x ↦ (0 : ℝ) - potentialShorthand (fun _ _ _ ↦ 0) u x) := by
    simpa [potentialShorthand_apply] using continuous_const
  have hmart := martingale_dirichletMartingaleProcess (V := fun _ _ _ ↦ 0) (f := fun _ _ ↦ 0)
    hdiff hX_cont hD_open hD_bdd (.of_forall fun ω ↦ subset_closure (hX0_mem ω))
    hu_cd hrhs0 (fun x hx ↦ by rw [hpde x (subset_closure hx)]; simp)
  have hint0 := integral_dirichletMartingaleProcess_eq_zero (V := fun _ _ _ ↦ 0)
    (f := fun _ _ ↦ 0) hdiff hX_cont hD_open hD_bdd
    (.of_forall fun ω ↦ subset_closure (hX0_mem ω))
    hu_cd hrhs0 (fun x hx ↦ by rw [hpde x (subset_closure hx)]; simp)
  have hτ_st : IsStoppingTime ℱ τ :=
    hdiff.stronglyAdapted_X.adapted.isStoppingTime_firstExitTime hX_cont hD_open
  let H_true : Fin d → ℝ≥0 → (Fin d → ℕ → C(unitInterval, ℝ)) → ℝ := fun j _ _ ↦
    if j = 0 then (1 : ℝ) else -1
  let H_paper : Fin d → ℝ≥0 → (Fin d → ℕ → C(unitInterval, ℝ)) → ℝ := fun i _ _ ↦
    if i = 0 then (2 : ℝ) else -2
  let H_const : Fin d → ℝ≥0 → (Fin d → ℕ → C(unitInterval, ℝ)) → ℝ := fun k _ _ ↦
    if k = 0 then (-1 : ℝ) else 1
  let H_diff : Fin d → ℝ≥0 → (Fin d → ℕ → C(unitInterval, ℝ)) → ℝ := fun k s ω ↦
    if (s : WithTop ℝ≥0) ≤ τ ω then H_const k s ω else 0
  have hH_true_eq : (fun j s ω' ↦ ∑ i : Fin d,
      fderiv ℝ u (X s ω') (EuclideanSpace.single i 1) * σ (X s ω') i j) = H_true := by
    ext j s ω'
    simp_rw [hfd_u]
    dsimp only [d] at j ⊢
    fin_cases j <;> simp [Fin.sum_univ_two, H_true, σ, σ₀]; norm_num
  have hH_paper_eq : (fun i s ω' ↦ ∑ j : Fin d,
      σ (X s ω') i j * fderiv ℝ u (X s ω') (EuclideanSpace.single i 1)) = H_paper := by
    ext i s ω'
    simp_rw [hfd_u]
    dsimp only [d] at i ⊢
    fin_cases i <;> simp [H_paper, σ, σ₀]
  have hconst_lbi (c : ℝ) : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ c) :=
    (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P) (ξ := fun _ ↦ c)).mpr
      stronglyMeasurable_const
  have hstop_bi (c : ℝ) : BrownianIntegrable ℱ P
      (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then c else 0) := by
    have hpred : IsStronglyPredictable ℱ
        (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then c else 0) :=
      ((hconst_lbi c).ite_le hτ_st).isStronglyPredictable
    exact brownianIntegrable_of_isStronglyPredictable_bdd hpred |c| fun s ω ↦ by
      split_ifs <;> simp [Real.norm_eq_abs]
  have hH_const_lbi (k : Fin d) : LocallyBrownianIntegrable ℱ P (H_const k) :=
    hconst_lbi (if k = 0 then (-1 : ℝ) else 1)
  have hH_diff_bi (k : Fin d) : BrownianIntegrable ℱ P (H_diff k) :=
    hstop_bi (if k = 0 then (-1 : ℝ) else 1)
  have hrep := dirichletMartingaleProcess_eq_ae_stopped_multiLocalItoIntegral
    (V := fun _ _ _ ↦ 0) (f := fun _ _ ↦ 0) hdiff hX_cont hu_cd
    (fun x hx ↦ by rw [hpde x (subset_closure hx)]; simp)
  have hdiff_ae : ∀ᵐ ω ∂P,
      dirichletMartingaleProcess (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) u X τ 1 ω -
        stoppedProcess (paperEq310BrownianSum hB σ u X) τ 1 ω =
      indepMultiIto hB H_diff 1 ω := by
    have h1_stop := (hB.stoppedProcess_multiLocalItoIntegral_indist hcB
      (fun j ↦ hconst_lbi (if j = 0 then (1 : ℝ) else -1)) hτ_st).ae_eq_eval 1
    have h2_stop := (hB.stoppedProcess_multiLocalItoIntegral_indist hcB
      (fun i ↦ hconst_lbi (if i = 0 then (2 : ℝ) else -2)) hτ_st).ae_eq_eval 1
    have h1_ind := (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB
      (fun j ↦ hstop_bi (if j = 0 then (1 : ℝ) else -1))).ae_eq_eval 1
    have h2_ind := (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB
      (fun i ↦ hstop_bi (if i = 0 then (2 : ℝ) else -2))).ae_eq_eval 1
    have hcmul (k : Fin d) (c : ℝ) :
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then c else 0) 1 =ᵐ[P]
          fun ω ↦ c * (hB.coord_isFilteredPreBrownianReal k).itoIntegral
            (fun (s : ℝ≥0) ω' ↦ if (s : WithTop ℝ≥0) ≤ τ ω' then (1 : ℝ) else 0) 1 ω := by
      have h := ((hB.coord_isFilteredPreBrownianReal k).itoIntegral_const_mul_indist
        (hcB k) (hstop_bi 1) c).ae_eq_eval 1
      have hfn : (fun (s : ℝ≥0) (ω : Fin d → ℕ → C(unitInterval, ℝ)) ↦
          c * (if (s : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0)) =
          fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then c else 0 := by
        ext s ω; split_ifs <;> ring
      rwa [hfn] at h
    filter_upwards [hrep, h1_stop, h2_stop, h1_ind, h2_ind,
      hcmul 0 1, hcmul 0 2, hcmul 0 (-1), hcmul 1 (-1), hcmul 1 (-2)] with
      ω hω hs1 hs2 hi1 hi2 hc01 hc02 hc0m1 hc1m1 hc1m2
    have hpap : stoppedProcess (paperEq310BrownianSum hB σ u X) τ 1 ω =
        stoppedProcess (multiLocalItoIntegral hB H_paper) τ 1 ω := by
      rw [paperEq310BrownianSum_def, hH_paper_eq]
    rw [hω 1, hH_true_eq, hpap, hs1, hs2, hi1, hi2]
    have hsum2 : ∀ g : Fin d → ℝ, ∑ k : Fin d, g k = g 0 + g 1 := by
      intro g; dsimp only [d] at g; exact Fin.sum_univ_two g
    rw [indepMultiIto_apply, indepMultiIto_apply, indepMultiIto_apply, hsum2, hsum2, hsum2]
    change ((hB.coord_isFilteredPreBrownianReal 0).itoIntegral
          (fun (s : ℝ≥0) ω' ↦ if (s : WithTop ℝ≥0) ≤ τ ω' then (1 : ℝ) else 0) 1 ω +
        (hB.coord_isFilteredPreBrownianReal 1).itoIntegral
          (fun (s : ℝ≥0) ω' ↦ if (s : WithTop ℝ≥0) ≤ τ ω' then (-1 : ℝ) else 0) 1 ω) -
        ((hB.coord_isFilteredPreBrownianReal 0).itoIntegral
          (fun (s : ℝ≥0) ω' ↦ if (s : WithTop ℝ≥0) ≤ τ ω' then (2 : ℝ) else 0) 1 ω +
        (hB.coord_isFilteredPreBrownianReal 1).itoIntegral
          (fun (s : ℝ≥0) ω' ↦ if (s : WithTop ℝ≥0) ≤ τ ω' then (-2 : ℝ) else 0) 1 ω) =
        (hB.coord_isFilteredPreBrownianReal 0).itoIntegral
          (fun (s : ℝ≥0) ω' ↦ if (s : WithTop ℝ≥0) ≤ τ ω' then (-1 : ℝ) else 0) 1 ω +
        (hB.coord_isFilteredPreBrownianReal 1).itoIntegral
          (fun (s : ℝ≥0) ω' ↦ if (s : WithTop ℝ≥0) ≤ τ ω' then (1 : ℝ) else 0) 1 ω
    linear_combination hc01 - hc02 - hc0m1 + hc1m1 - hc1m2
  have hsq_pos : 0 < ∫ ω, (dirichletMartingaleProcess (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) u X τ 1 ω -
      stoppedProcess (paperEq310BrownianSum hB σ u X) τ 1 ω) ^ 2 ∂P := by
    rw [integral_congr_ae (hdiff_ae.mono fun ω hω ↦ by rw [hω]),
      hB.integral_sq_indepMultiIto hcB hH_diff_bi 1]
    have hqv_stop := (stoppedProcess_multiItoQuadVar_indist hH_const_lbi τ).ae_eq_eval 1
    have hqv_const : ∀ t ω, multiItoQuadVar H_const t ω = 2 * (t : ℝ) := fun t ω ↦ by
      have hvol : nnvolume.real (Ioc (0 : ℝ≥0) t) = (t : ℝ) := by
        have h := intervalIntegral_toNNReal_eq_nnvolume (f := fun _ ↦ (1 : ℝ)) t
        simp only [integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const, sub_zero]
          at h
        rw [Measure.real_def, Measure.restrict_apply_univ] at h
        exact h.symm
      dsimp only [d]
      simp [multiItoQuadVar_apply, itoQuadVar_apply, H_const, hvol]
    have hpos_ae : ∀ᵐ ω ∂P, 0 < multiItoQuadVar H_diff 1 ω := by
      filter_upwards [hqv_stop] with ω hω
      rw [← hω]
      simp only [stoppedProcess]
      have hmin_lt : min ((1 : ℝ≥0) : WithTop ℝ≥0) (τ ω) < ⊤ :=
        (min_le_left _ _).trans_lt (WithTop.coe_lt_top (1 : ℝ≥0))
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hmin_lt.ne
      have hr_pos : 0 < r := by
        have hτ_pos : 0 < τ ω := firstExitTime_pos_of_mem hD_open (hX_cont ω) (hX0_mem ω)
        have hmin_pos : (0 : WithTop ℝ≥0) < min ((1 : ℝ≥0) : WithTop ℝ≥0) (τ ω) :=
          lt_min (WithTop.coe_lt_coe.mpr zero_lt_one) hτ_pos
        exact WithTop.coe_lt_coe.mp (hr ▸ hmin_pos)
      have huntop : (min ((1 : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA = r := by rw [← hr]; rfl
      rw [huntop, hqv_const r ω]
      have hr_real_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr_pos
      linarith
    refine (integral_pos_iff_support_of_nonneg_ae
      (.of_forall fun ω ↦ multiItoQuadVar_nonneg H_diff 1 ω)
      (hB.integrable_multiItoQuadVar hcB hH_diff_bi 1)).mpr ?_
    rw [pos_iff_ne_zero]
    intro h0
    have hsub :
        {ω | 0 < multiItoQuadVar H_diff 1 ω} ⊆ Function.support (multiItoQuadVar H_diff 1) :=
      fun ω hω ↦ hω.ne'
    have hmeas1 : P {ω | 0 < multiItoQuadVar H_diff 1 ω} = 0 :=
      measure_mono_null hsub h0
    have hmeas0 : P {ω | ¬ 0 < multiItoQuadVar H_diff 1 ω} = 0 := ae_iff.mp hpos_ae
    have huniv : P univ = 0 := by
      have hu_eq : (univ : Set (Fin d → ℕ → C(unitInterval, ℝ))) =
          {ω | 0 < multiItoQuadVar H_diff 1 ω} ∪ {ω | ¬ 0 < multiItoQuadVar H_diff 1 ω} := by
        ext ω
        simp only [mem_univ, mem_union, mem_ofPred_eq, true_iff]
        exact em _
      rw [hu_eq]
      exact measure_union_null hmeas1 hmeas0
    have hone : P univ = 1 := measure_univ
    exact one_ne_zero (hone.symm.trans huniv)
  exact ⟨hD_open, hD_bdd, hn_unit, hposDef, hpde, hmart, hint0, hsq_pos⟩

end DirichletMartingaleTheorems

end Papers.arxiv_2311_09456

end
