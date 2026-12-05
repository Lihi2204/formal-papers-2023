module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ali Jadbabaie, Suvrit Sra,
   "How to escape sharp minima with random perturbations", arXiv:2305.15659 (v1),
   https://arxiv.org/abs/2305.15659v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2305_15659.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Markov Iterate Measurability, Expectation Telescoping, and Uniform Output Selection

This module develops reusable measurability, conditional-expectation splitting, and potential
telescoping lemmas for i.i.d. stochastic optimization iterates that remain deterministically
inside an open neighborhood `U` (such as `Metric.thickening ζ XStar`), together with the uniform
random output high-probability guarantee used in both Randomly Smoothed Perturbation and
Sharpness-Aware Perturbation.

## Main declarations

- `Papers.arxiv_2305_15659.measurable_piecewise_of_continuousOn_open`: Borel measurability of
  `U.piecewise g (fun _ ↦ y₀)` when `g` is continuous on an open set `U`.
- `Papers.arxiv_2305_15659.measurable_projPerp`: joint Borel measurability of `projPerp` on a
  finite-dimensional real inner product space.
- `Papers.arxiv_2305_15659.markovIterate_congr_prefix` and
  `Papers.arxiv_2305_15659.markovIterate_measurable`: prefix dependence and Borel measurability
  of `T`-step Markov iterates remaining inside an open set `U`.
- `Papers.arxiv_2305_15659.markovIterate_step_integral_eq`: single-step expectation identity
  splitting `𝔼[ψ(x_{t+1})]` into `𝔼_ω[𝔼_ξ[ψ(step(x_t(ω), ξ))]]` via
  `TauCeti.measurePreserving_update_prod_pi`.
- `Papers.arxiv_2305_15659.markov_escape_high_prob`: high-probability guarantee (`≥ 1 - 2 δ`)
  for uniformly sampling an iterate from `{x₁, ..., x_T}` under expected potential descent outside
  a target set `Good`.

## Source correspondence

- Uniformly sampled iterate and expected trace-descent telescoping: `main_ICML.tex` (Appendix B,
  lines 977--1002, and Appendix C, lines 1086--1106, `arXiv:2305.15659v1`).

## Formalization Notes

None.
-/

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped Gradient RealInnerProductSpace

noncomputable section

public section

namespace Papers.arxiv_2305_15659

section MeasurabilityHelpers

/-- Extending a function `g` that is continuous on an open set `U` by a constant outside `U`
yields a Borel-measurable function on the ambient space. -/
theorem measurable_piecewise_of_continuousOn_open
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {U : Set X} [DecidablePred (· ∈ U)] (hU : IsOpen U)
    {g : X → Y} (hg : ContinuousOn g U) (y0 : Y) :
    Measurable (U.piecewise g fun _ ↦ y0) := by
  rw [BorelSpace.measurable_eq (α := Y)]
  refine measurable_generateFrom fun V hV ↦ ?_
  have hopen_V : IsOpen V := hV
  rw [Set.piecewise_preimage, Set.ite, Set.inter_comm]
  have h1 : MeasurableSet (U ∩ g ⁻¹' V) := (hg.isOpen_inter_preimage hU hopen_V).measurableSet
  have h2 : MeasurableSet ((fun _ : X ↦ y0) ⁻¹' V \ U) :=
    (measurable_const hopen_V.measurableSet).diff hU.measurableSet
  exact h1.union h2

/-- Joint Borel measurability of `(u, v) ↦ projPerp u v` on a finite-dimensional real inner
product space. -/
theorem measurable_projPerp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    Measurable fun p : E × E ↦ projPerp p.1 p.2 := by
  have heq : (fun p : E × E ↦ projPerp p.1 p.2) =
      fun p : E × E ↦ p.2 - (⟪p.1, p.2⟫ / ‖p.1‖ ^ 2) • p.1 :=
    funext fun p ↦ projPerp_eq_sub p.1 p.2
  rw [heq]
  have hinner : Measurable fun p : E × E ↦ ⟪p.1, p.2⟫ :=
    (continuous_fst.inner continuous_snd).measurable
  have hnorm_sq : Measurable fun p : E × E ↦ ‖p.1‖ ^ 2 :=
    ((continuous_fst.norm).pow 2).measurable
  have hcoeff : Measurable fun p : E × E ↦ ⟪p.1, p.2⟫ / ‖p.1‖ ^ 2 :=
    hinner.div hnorm_sq
  have hsmul : Measurable fun p : E × E ↦ (⟪p.1, p.2⟫ / ‖p.1‖ ^ 2) • p.1 :=
    continuous_smul.measurable.comp (hcoeff.prodMk measurable_fst)
  exact measurable_snd.sub hsmul

end MeasurabilityHelpers

section MarkovTelescope

/-- An iterate sequence driven by `step` at coordinates `0, ..., t - 1` depends only on the prefix
`j < t` of the sample path `ω : Fin T → Ω₁`. -/
theorem markovIterate_congr_prefix
    {Ω₁ E : Type*} {step : E → Ω₁ → E} {x0 : E} {T : ℕ}
    {iter : (Fin T → Ω₁) → (t : ℕ) → t ≤ T → E}
    (h0 : ∀ ω h, iter ω 0 h = x0)
    (hsucc : ∀ ω t ht,
      iter ω (t + 1) ht =
        step (iter ω t (Nat.le_of_succ_le ht)) (ω ⟨t, Nat.lt_of_succ_le ht⟩)) :
    ∀ {t : ℕ} (ht : t ≤ T) {ω₁ ω₂ : Fin T → Ω₁},
      (∀ j : Fin T, j.val < t → ω₁ j = ω₂ j) →
      iter ω₁ t ht = iter ω₂ t ht
  | 0, ht, _, _, _ => (h0 _ ht).trans (h0 _ ht).symm
  | t + 1, ht, ω₁, ω₂, hpre => by
      rw [hsucc ω₁ t ht, hsucc ω₂ t ht]
      have hrec := markovIterate_congr_prefix h0 hsucc (Nat.le_of_succ_le ht)
        (ω₁ := ω₁) (ω₂ := ω₂) fun j hj ↦ hpre j (Nat.lt_succ_of_lt hj)
      rw [hrec, hpre ⟨t, Nat.lt_of_succ_le ht⟩ (Nat.lt_succ_self t)]

/-- If `iter` remains deterministically inside `U` and `step` agrees on `U` with a jointly
measurable surrogate `mstep`, then each iterate `ω ↦ iter ω t ht` is measurable. -/
theorem markovIterate_measurable
    {Ω₁ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace E]
    {step mstep : E → Ω₁ → E} {U : Set E} {x0 : E} {T : ℕ}
    {iter : (Fin T → Ω₁) → (t : ℕ) → t ≤ T → E}
    (h0 : ∀ ω h, iter ω 0 h = x0)
    (hsucc : ∀ ω t ht,
      iter ω (t + 1) ht =
        step (iter ω t (Nat.le_of_succ_le ht)) (ω ⟨t, Nat.lt_of_succ_le ht⟩))
    (hmstep : Measurable (Function.uncurry mstep))
    (hagree : ∀ x ∈ U, ∀ ξ : Ω₁, step x ξ = mstep x ξ)
    (hmem : ∀ (ω : Fin T → Ω₁) (t : ℕ) (ht : t ≤ T), iter ω t ht ∈ U) :
    ∀ (t : ℕ) (ht : t ≤ T), Measurable fun ω : Fin T → Ω₁ ↦ iter ω t ht
  | 0, ht => by
      have heq : (fun ω : Fin T → Ω₁ ↦ iter ω 0 ht) = fun _ ↦ x0 := funext fun ω ↦ h0 ω ht
      rw [heq]
      exact measurable_const
  | t + 1, ht => by
      have ih := markovIterate_measurable h0 hsucc hmstep hagree hmem t (Nat.le_of_succ_le ht)
      have heq : (fun ω : Fin T → Ω₁ ↦ iter ω (t + 1) ht) =
          fun ω ↦ mstep (iter ω t (Nat.le_of_succ_le ht)) (ω ⟨t, Nat.lt_of_succ_le ht⟩) := by
        ext ω
        rw [hsucc ω t ht, hagree _ (hmem ω t (Nat.le_of_succ_le ht))]
      rw [heq]
      exact hmstep.comp (ih.prodMk (measurable_pi_apply ⟨t, Nat.lt_of_succ_le ht⟩))

private lemma integrable_comp_of_mem_open
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {U : Set E} (hU : IsOpen U) {ψ : E → ℝ} (hψ_cont : ContinuousOn ψ U)
    {B : ℝ} (hψ_bdd : ∀ x ∈ U, |ψ x| ≤ B)
    {g : Ω → E} (hg_meas : Measurable g) (hg_mem : ∀ ω, g ω ∈ U) :
    Measurable (fun ω ↦ ψ (g ω)) ∧ Integrable (fun ω ↦ ψ (g ω)) μ := by
  classical
  have hpiece_meas : Measurable (U.piecewise ψ fun _ ↦ (0 : ℝ)) :=
    measurable_piecewise_of_continuousOn_open hU hψ_cont 0
  have heq : (fun ω ↦ ψ (g ω)) = fun ω ↦ U.piecewise ψ (fun _ ↦ (0 : ℝ)) (g ω) := by
    ext ω
    exact (Set.piecewise_eq_of_mem U ψ (fun _ ↦ (0 : ℝ)) (hg_mem ω)).symm
  have hmeas : Measurable fun ω ↦ ψ (g ω) := by
    rw [heq]
    exact hpiece_meas.comp hg_meas
  refine ⟨hmeas, Integrable.of_bound hmeas.aestronglyMeasurable B (Eventually.of_forall fun ω ↦ ?_)⟩
  simpa only [Real.norm_eq_abs] using hψ_bdd (g ω) (hg_mem ω)

/-- Single-step Markov expectation splitting: under product measure
`Measure.pi (fun _ : Fin T ↦ ν)`, `𝔼_ω[ψ(iter ω (t + 1))] = 𝔼_ω[𝔼_ξ[ψ(step (iter ω t) ξ)]]`. -/
theorem markovIterate_step_integral_eq
    {Ω₁ E : Type*} [MeasurableSpace Ω₁] (ν : Measure Ω₁) [IsProbabilityMeasure ν]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {step mstep : E → Ω₁ → E} {U : Set E} (hU : IsOpen U)
    {x0 : E} {T : ℕ} {iter : (Fin T → Ω₁) → (t : ℕ) → t ≤ T → E}
    (h0 : ∀ ω h, iter ω 0 h = x0)
    (hsucc : ∀ ω t ht,
      iter ω (t + 1) ht =
        step (iter ω t (Nat.le_of_succ_le ht)) (ω ⟨t, Nat.lt_of_succ_le ht⟩))
    (hmstep : Measurable (Function.uncurry mstep))
    (hagree : ∀ x ∈ U, ∀ ξ : Ω₁, step x ξ = mstep x ξ)
    (hmem : ∀ (ω : Fin T → Ω₁) (t : ℕ) (ht : t ≤ T), iter ω t ht ∈ U)
    {ψ : E → ℝ} (hψ_cont : ContinuousOn ψ U)
    {B : ℝ} (hψ_bdd : ∀ x ∈ U, |ψ x| ≤ B)
    (t : ℕ) (ht : t + 1 ≤ T) :
    ∫ ω : Fin T → Ω₁, ψ (iter ω (t + 1) ht) ∂Measure.pi (fun _ : Fin T ↦ ν) =
      ∫ ω : Fin T → Ω₁,
        (∫ ξ : Ω₁, ψ (step (iter ω t (Nat.le_of_succ_le ht)) ξ) ∂ν)
        ∂Measure.pi (fun _ : Fin T ↦ ν) := by
  classical
  let μ_pi : Measure (Fin T → Ω₁) := Measure.pi fun _ : Fin T ↦ ν
  let i₀ : Fin T := ⟨t, Nat.lt_of_succ_le ht⟩
  have hmp := TauCeti.measurePreserving_update_prod_pi (fun _ : Fin T ↦ ν) i₀
  have hiter_meas := markovIterate_measurable h0 hsucc hmstep hagree hmem (t + 1) ht
  obtain ⟨hF_meas, _⟩ := integrable_comp_of_mem_open (μ := μ_pi) hU hψ_cont hψ_bdd
    hiter_meas (fun ω ↦ hmem ω (t + 1) ht)
  have hupd_eq : ∀ (ω : Fin T → Ω₁) (ξ : Ω₁),
      iter (Function.update ω i₀ ξ) (t + 1) ht =
        step (iter ω t (Nat.le_of_succ_le ht)) ξ := by
    intro ω ξ
    rw [hsucc (Function.update ω i₀ ξ) t ht, Function.update_self]
    have hpre : iter (Function.update ω i₀ ξ) t (Nat.le_of_succ_le ht) =
        iter ω t (Nat.le_of_succ_le ht) := by
      refine markovIterate_congr_prefix h0 hsucc (Nat.le_of_succ_le ht) fun j hj ↦ ?_
      have hj_ne : j ≠ i₀ := fun h ↦ (ne_of_lt hj) (congrArg Fin.val h)
      exact Function.update_of_ne hj_ne ξ ω
    rw [hpre]
  have hψ_abs : ∀ x ∈ U, |ψ x| ≤ B := hψ_bdd
  obtain ⟨_, hcomp_int⟩ := integrable_comp_of_mem_open (μ := μ_pi.prod ν) hU hψ_cont hψ_abs
    (hiter_meas.comp hmp.measurable) (fun q ↦ hmem _ (t + 1) ht)
  let updMap : (Fin T → Ω₁) × Ω₁ → Fin T → Ω₁ := fun q ↦ Function.update q.1 i₀ q.2
  calc
    ∫ ω : Fin T → Ω₁, ψ (iter ω (t + 1) ht) ∂μ_pi
        = ∫ ω : Fin T → Ω₁, ψ (iter ω (t + 1) ht) ∂Measure.map updMap (μ_pi.prod ν) := by
          rw [hmp.map_eq]
    _ = ∫ q : (Fin T → Ω₁) × Ω₁, ψ (iter (updMap q) (t + 1) ht) ∂(μ_pi.prod ν) :=
        integral_map hmp.measurable.aemeasurable hF_meas.aestronglyMeasurable
    _ = ∫ ω : Fin T → Ω₁,
          (∫ ξ : Ω₁, ψ (iter (Function.update ω i₀ ξ) (t + 1) ht) ∂ν) ∂μ_pi :=
        integral_prod _ hcomp_int
    _ = ∫ ω : Fin T → Ω₁,
          (∫ ξ : Ω₁, ψ (step (iter ω t (Nat.le_of_succ_le ht)) ξ) ∂ν) ∂μ_pi := by
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [hupd_eq ω ξ]

/-- General Markov telescoping and uniform random iterate selection bound: suppose iterates
`iter ω t ht` stay deterministically inside an open set `U` on which potential `ψ` satisfies
`0 ≤ ψ ≤ B`, at most `K_else` steps after warm-up `T0` land in `ElseSet`, and every non-`ElseSet`
point decreases `ψ` in expectation by at least `Δ` outside `Good` while increasing `ψ` in
expectation by at most `δ * Δ` inside `Good`. When `T0 ≤ (δ / 2) * T` and
`B + (B + Δ) * K_else ≤ (δ / 2) * T * Δ`, the uniformly sampled iterate in `{1, ..., T}` belongs
to `Good` with probability at least `1 - 2 * δ`. -/
theorem markov_escape_high_prob
    {Ω₁ E : Type*} [MeasurableSpace Ω₁] (ν : Measure Ω₁) [IsProbabilityMeasure ν]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {step mstep : E → Ω₁ → E} {U : Set E} (hU : IsOpen U)
    {x0 : E} {T : ℕ} (hT : 0 < T)
    {iter : (Fin T → Ω₁) → (t : ℕ) → t ≤ T → E}
    (h0 : ∀ ω h, iter ω 0 h = x0)
    (hsucc : ∀ ω t ht,
      iter ω (t + 1) ht =
        step (iter ω t (Nat.le_of_succ_le ht)) (ω ⟨t, Nat.lt_of_succ_le ht⟩))
    (hmstep : Measurable (Function.uncurry mstep))
    (hagree : ∀ x ∈ U, ∀ ξ : Ω₁, step x ξ = mstep x ξ)
    (hmem : ∀ (ω : Fin T → Ω₁) (t : ℕ) (ht : t ≤ T), iter ω t ht ∈ U)
    (hmem_T : ∀ (ω : Fin T → Ω₁) (ξ : Ω₁), step (iter ω T le_rfl) ξ ∈ U)
    {ψ : E → ℝ} (hψ_cont : ContinuousOn ψ U)
    {B : ℝ} (hB_pos : 0 < B) (hψ_range : ∀ x ∈ U, 0 ≤ ψ x ∧ ψ x ≤ B)
    {Good ElseSet : Set E}
    (hGood_meas : MeasurableSet (U ∩ Good))
    (hElse_meas : MeasurableSet (U ∩ ElseSet))
    {T0 K_else : ℕ} {Δ δ : ℝ}
    (hΔ_pos : 0 < Δ) (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (helse_count : ∀ ω : Fin T → Ω₁,
      ∃ S : Finset (Fin T), S.card ≤ K_else ∧
        ∀ k : Fin T, T0 ≤ k.val →
          iter ω (k.val + 1) (Nat.succ_le_of_lt k.isLt) ∈ ElseSet → k ∈ S)
    (hdescent : ∀ x ∈ U, x ∉ Good → x ∉ ElseSet →
      (∫ ξ : Ω₁, ψ (step x ξ) ∂ν) - ψ x ≤ -Δ)
    (hdrift : ∀ x ∈ U, x ∈ Good → x ∉ ElseSet →
      (∫ ξ : Ω₁, ψ (step x ξ) ∂ν) - ψ x ≤ δ * Δ)
    (hT0_le : (T0 : ℝ) ≤ (δ / 2) * (T : ℝ))
    (hK_le : B + (B + Δ) * (K_else : ℝ) ≤ (δ / 2) * (T : ℝ) * Δ) :
    let μ_out :=
      (Measure.pi fun _ : Fin T ↦ ν).prod
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin T)))
    1 - 2 * δ ≤
      μ_out.real {ω : (Fin T → Ω₁) × Fin T |
        iter ω.1 (ω.2.val + 1) (Nat.succ_le_of_lt ω.2.isLt) ∈ Good} := by
  classical
  intro μ_out
  have : NeZero T := ⟨hT.ne'⟩
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  let μ_pi : Measure (Fin T → Ω₁) := Measure.pi fun _ : Fin T ↦ ν
  let μ_unif : Measure (Fin T) := Measure.uniformOfFinset (Finset.univ : Finset (Fin T))
  have hT_pos_real : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hψ_abs : ∀ x ∈ U, |ψ x| ≤ B := fun x hx ↦
    abs_le.mpr ⟨by linarith [(hψ_range x hx).1], (hψ_range x hx).2⟩
  have hiter_meas : ∀ (t : ℕ) (ht : t ≤ T), Measurable fun ω : Fin T → Ω₁ ↦ iter ω t ht :=
    markovIterate_measurable h0 hsucc hmstep hagree hmem
  -- Step 1: Express uniform-output probability as average of per-iterate probabilities
  let out : (Fin T → Ω₁) × Fin T → E :=
    fun ω ↦ iter ω.1 (ω.2.val + 1) (Nat.succ_le_of_lt ω.2.isLt)
  have hout_meas : Measurable out := by
    refine fun s hs ↦ ?_
    have hdecomp : out ⁻¹' s =
        ⋃ k : Fin T,
          ({ω₁ : Fin T → Ω₁ | iter ω₁ (k.val + 1) (Nat.succ_le_of_lt k.isLt) ∈ s}) ×ˢ
            ({k} : Set (Fin T)) := by
      ext ⟨ω₁, k⟩
      simp [out]
    rw [hdecomp]
    refine MeasurableSet.iUnion fun k ↦ ?_
    exact (hiter_meas (k.val + 1) (Nat.succ_le_of_lt k.isLt) hs).prod (MeasurableSet.singleton k)
  have hevent_eq : {ω : (Fin T → Ω₁) × Fin T | out ω ∈ Good} = out ⁻¹' (U ∩ Good) := by
    ext ω
    simp [out, hmem ω.1 (ω.2.val + 1) (Nat.succ_le_of_lt ω.2.isLt)]
  have hevent_meas : MeasurableSet {ω : (Fin T → Ω₁) × Fin T | out ω ∈ Good} := by
    rw [hevent_eq]
    exact hout_meas hGood_meas
  let goodSet (k : Fin T) : Set (Fin T → Ω₁) :=
    {ω₁ | iter ω₁ (k.val + 1) (Nat.succ_le_of_lt k.isLt) ∈ U ∩ Good}
  let badSet (k : Fin T) : Set (Fin T → Ω₁) :=
    {ω₁ | iter ω₁ (k.val + 1) (Nat.succ_le_of_lt k.isLt) ∉ Good}
  have hgood_meas_k : ∀ k : Fin T, MeasurableSet (goodSet k) := fun k ↦
    hiter_meas (k.val + 1) (Nat.succ_le_of_lt k.isLt) hGood_meas
  have hbad_eq_compl : ∀ k : Fin T, badSet k = (goodSet k)ᶜ := by
    intro k
    ext ω₁
    simp [goodSet, badSet, hmem ω₁ (k.val + 1) (Nat.succ_le_of_lt k.isLt)]
  have hbad_meas_k : ∀ k : Fin T, MeasurableSet (badSet k) := fun k ↦ by
    rw [hbad_eq_compl k]
    exact (hgood_meas_k k).compl
  have hout_prob_eq :
      μ_out.real {ω | out ω ∈ Good} =
        1 - (T : ℝ)⁻¹ * ∑ k : Fin T, μ_pi.real (badSet k) := by
    let ind : (Fin T → Ω₁) × Fin T → ℝ :=
      {ω | out ω ∈ Good}.indicator fun _ ↦ (1 : ℝ)
    have hind_int : Integrable ind (μ_pi.prod μ_unif) :=
      (integrable_const (1 : ℝ)).indicator hevent_meas
    have h1 : μ_out.real {ω | out ω ∈ Good} = ∫ ω, ind ω ∂(μ_pi.prod μ_unif) := by
      dsimp only [μ_out, ind]
      rw [integral_indicator_const _ hevent_meas, smul_eq_mul, mul_one]
    have h2 : ∫ ω, ind ω ∂(μ_pi.prod μ_unif) =
        ∫ k : Fin T, (∫ ω₁ : Fin T → Ω₁, ind (ω₁, k) ∂μ_pi) ∂μ_unif :=
      integral_prod_symm ind hind_int
    have hinner_k : ∀ k : Fin T,
        ∫ ω₁ : Fin T → Ω₁, ind (ω₁, k) ∂μ_pi = 1 - μ_pi.real (badSet k) := by
      intro k
      have hind_k_eq : (fun ω₁ : Fin T → Ω₁ ↦ ind (ω₁, k)) =
          (goodSet k).indicator fun _ ↦ (1 : ℝ) := by
        ext ω₁
        by_cases hg : iter ω₁ (k.val + 1) (Nat.succ_le_of_lt k.isLt) ∈ Good <;>
          simp [ind, out, goodSet, hg, hmem ω₁ (k.val + 1) (Nat.succ_le_of_lt k.isLt)]
      have hsum_prob : μ_pi.real (goodSet k) + μ_pi.real (badSet k) = 1 := by
        rw [hbad_eq_compl k, ← measureReal_union disjoint_compl_right (hgood_meas_k k).compl,
          Set.union_compl_self]
        simp
      rw [hind_k_eq, integral_indicator_const _ (hgood_meas_k k), smul_eq_mul, mul_one]
      linarith
    have hunif_eq : μ_unif = uniformOn (Set.univ : Set (Fin T)) := by
      have h1 :=
        (Finset.uniformOn_coe_finset_eq_uniformOfFinset (Finset.univ : Finset (Fin T))).symm
      simpa only [Finset.coe_univ] using h1
    rw [h1, h2]
    simp_rw [hinner_k]
    rw [hunif_eq, TauCeti.Probability.integral_uniformOn_univ]
    simp only [Fintype.card_fin, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [mul_sub, inv_mul_cancel₀ hT_pos_real.ne']
  -- Step 2: Telescope potential expectations across k with T0 ≤ k.val
  have hT0_lt_T : T0 < T := by
    by_contra hnot
    have hle : (T : ℝ) ≤ (T0 : ℝ) := Nat.cast_le.mpr (not_lt.mp hnot)
    linarith [mul_lt_mul_of_pos_right (by linarith : δ / 2 < 1) hT_pos_real]
  have hstep_mem_U : ∀ (s : ℕ) (hs : s ≤ T) (ω₁ : Fin T → Ω₁) (ξ : Ω₁),
      step (iter ω₁ s hs) ξ ∈ U := by
    intro s hs ω₁ ξ
    by_cases hlt : s < T
    · have hupd : step (iter ω₁ s hs) ξ =
          iter (Function.update ω₁ ⟨s, hlt⟩ ξ) (s + 1) (Nat.succ_le_of_lt hlt) := by
        rw [hsucc (Function.update ω₁ ⟨s, hlt⟩ ξ) s (Nat.succ_le_of_lt hlt),
          Function.update_self]
        congr 1
        refine (markovIterate_congr_prefix h0 hsucc hs fun j hj ↦ ?_).symm
        have hj_ne : j ≠ ⟨s, hlt⟩ := fun h ↦ (ne_of_lt hj) (congrArg Fin.val h)
        exact Function.update_of_ne hj_ne ξ ω₁
      rw [hupd]
      exact hmem _ (s + 1) (Nat.succ_le_of_lt hlt)
    · have hs_eq : s = T := Nat.le_antisymm hs (not_lt.mp hlt)
      subst hs_eq
      exact hmem_T ω₁ ξ
  have hstep_prod_int : ∀ (s : ℕ) (hs : s ≤ T),
      Integrable (fun q : (Fin T → Ω₁) × Ω₁ ↦ ψ (step (iter q.1 s hs) q.2)) (μ_pi.prod ν) := by
    intro s hs
    have hstep_meas : Measurable fun q : (Fin T → Ω₁) × Ω₁ ↦ step (iter q.1 s hs) q.2 := by
      have heq : (fun q : (Fin T → Ω₁) × Ω₁ ↦ step (iter q.1 s hs) q.2) =
          fun q ↦ mstep (iter q.1 s hs) q.2 :=
        funext fun ⟨ω₁, ξ⟩ ↦ hagree _ (hmem ω₁ s hs) ξ
      rw [heq]
      exact hmstep.comp ((hiter_meas s hs).comp measurable_fst |>.prodMk measurable_snd)
    exact (integrable_comp_of_mem_open (μ := μ_pi.prod ν) hU hψ_cont hψ_abs
      hstep_meas fun ⟨ω₁, ξ⟩ ↦ hstep_mem_U s hs ω₁ ξ).2
  let m : ℕ → ℝ := fun s ↦
    if hs : s ≤ T then
      ∫ ω₁ : Fin T → Ω₁, ψ (iter ω₁ s hs) ∂μ_pi
    else
      ∫ ω₁ : Fin T → Ω₁, (∫ ξ : Ω₁, ψ (step (iter ω₁ T le_rfl) ξ) ∂ν) ∂μ_pi
  have hm_nonneg_end : 0 ≤ m (T + 1) := by
    have hnot : ¬ (T + 1 ≤ T) := Nat.not_succ_le_self T
    simp only [m, hnot, ↓reduceDIte]
    refine integral_nonneg fun ω₁ ↦ integral_nonneg fun ξ ↦ ?_
    exact (hψ_range _ (hmem_T ω₁ ξ)).1
  have hm_le_start : m (T0 + 1) ≤ B := by
    have hle : T0 + 1 ≤ T := Nat.succ_le_of_lt hT0_lt_T
    simp only [m, hle, ↓reduceDIte]
    obtain ⟨_, hint⟩ := integrable_comp_of_mem_open (μ := μ_pi) hU hψ_cont hψ_abs
      (hiter_meas (T0 + 1) hle) (fun ω₁ ↦ hmem ω₁ (T0 + 1) hle)
    calc
      ∫ ω₁ : Fin T → Ω₁, ψ (iter ω₁ (T0 + 1) hle) ∂μ_pi
          ≤ ∫ _ω₁ : Fin T → Ω₁, B ∂μ_pi :=
            integral_mono hint (integrable_const B) fun ω₁ ↦
              (hψ_range _ (hmem ω₁ (T0 + 1) hle)).2
      _ = B := by simp
  have hstep_m_eq : ∀ (s : ℕ) (hs_pos : 0 < s) (hs : s ≤ T),
      m (s + 1) - m s =
        ∫ ω₁ : Fin T → Ω₁,
          ((∫ ξ : Ω₁, ψ (step (iter ω₁ s hs) ξ) ∂ν) - ψ (iter ω₁ s hs)) ∂μ_pi := by
    intro s _ hs
    have hm_s : m s = ∫ ω₁ : Fin T → Ω₁, ψ (iter ω₁ s hs) ∂μ_pi := by
      simp only [m, hs, ↓reduceDIte]
    have hm_next : m (s + 1) =
        ∫ ω₁ : Fin T → Ω₁, (∫ ξ : Ω₁, ψ (step (iter ω₁ s hs) ξ) ∂ν) ∂μ_pi := by
      by_cases hsucc_le : s + 1 ≤ T
      · simp only [m, hsucc_le, ↓reduceDIte]
        exact markovIterate_step_integral_eq ν hU h0 hsucc hmstep hagree hmem hψ_cont hψ_abs
          s hsucc_le
      · have hs_eq : s = T := Nat.le_antisymm hs (Nat.le_of_lt_succ (not_le.mp hsucc_le))
        subst hs_eq
        simp only [m, hsucc_le, ↓reduceDIte]
    have hnext_int : Integrable
        (fun ω₁ : Fin T → Ω₁ ↦ ∫ ξ : Ω₁, ψ (step (iter ω₁ s hs) ξ) ∂ν) μ_pi :=
      (hstep_prod_int s hs).integral_prod_left
    obtain ⟨_, hcur_int⟩ := integrable_comp_of_mem_open (μ := μ_pi) hU hψ_cont hψ_abs
      (hiter_meas s hs) (fun ω₁ ↦ hmem ω₁ s hs)
    rw [hm_next, hm_s, ← integral_sub hnext_int hcur_int]
  -- Pointwise one-step bound for every k : Fin T
  let elseSet (k : Fin T) : Set (Fin T → Ω₁) :=
    {ω₁ | iter ω₁ (k.val + 1) (Nat.succ_le_of_lt k.isLt) ∈ U ∩ ElseSet}
  have helse_meas_k : ∀ k : Fin T, MeasurableSet (elseSet k) := fun k ↦
    hiter_meas (k.val + 1) (Nat.succ_le_of_lt k.isLt) hElse_meas
  have hstep_bound_k : ∀ k : Fin T,
      m (k.val + 2) - m (k.val + 1) ≤
        -Δ * μ_pi.real (badSet k) + δ * Δ + (B + Δ) * μ_pi.real (elseSet k) := by
    intro k
    let t := k.val + 1
    have ht : t ≤ T := Nat.succ_le_of_lt k.isLt
    rw [show k.val + 2 = t + 1 from rfl, hstep_m_eq t (Nat.succ_pos _) ht]
    let dFn : (Fin T → Ω₁) → ℝ := fun ω₁ ↦
      (∫ ξ : Ω₁, ψ (step (iter ω₁ t ht) ξ) ∂ν) - ψ (iter ω₁ t ht)
    let rhsFn : (Fin T → Ω₁) → ℝ := fun ω₁ ↦
      -Δ * (badSet k).indicator (fun _ ↦ (1 : ℝ)) ω₁ + δ * Δ +
        (B + Δ) * (elseSet k).indicator (fun _ ↦ (1 : ℝ)) ω₁
    have hdFn_int : Integrable dFn μ_pi := by
      obtain ⟨_, hc_int⟩ := integrable_comp_of_mem_open (μ := μ_pi) hU hψ_cont hψ_abs
        (hiter_meas t ht) (fun ω₁ ↦ hmem ω₁ t ht)
      exact (hstep_prod_int t ht).integral_prod_left.sub hc_int
    have hrhs_int : Integrable rhsFn μ_pi :=
      ((((integrable_const (1 : ℝ)).indicator (hbad_meas_k k)).const_mul (-Δ)).add
        (integrable_const (δ * Δ))).add
        (((integrable_const (1 : ℝ)).indicator (helse_meas_k k)).const_mul (B + Δ))
    have hpt : ∀ ω₁ : Fin T → Ω₁, dFn ω₁ ≤ rhsFn ω₁ := by
      intro ω₁
      let x := iter ω₁ t ht
      have hxU : x ∈ U := hmem ω₁ t ht
      have hstep_le_B : (∫ ξ : Ω₁, ψ (step x ξ) ∂ν) - ψ x ≤ B := by
        have hxi_meas : Measurable fun ξ : Ω₁ ↦ step x ξ := by
          have heq : (fun ξ : Ω₁ ↦ step x ξ) = fun ξ ↦ mstep x ξ := funext (hagree x hxU)
          rw [heq]
          exact hmstep.comp (measurable_const.prodMk measurable_id)
        obtain ⟨_, hxi_int⟩ := integrable_comp_of_mem_open (μ := ν) hU hψ_cont hψ_abs
          hxi_meas (hstep_mem_U t ht ω₁)
        have hint_le : ∫ ξ : Ω₁, ψ (step x ξ) ∂ν ≤ B := by
          calc
            ∫ ξ : Ω₁, ψ (step x ξ) ∂ν ≤ ∫ _ξ : Ω₁, B ∂ν :=
              integral_mono hxi_int (integrable_const B) fun ξ ↦
                (hψ_range _ (hstep_mem_U t ht ω₁ ξ)).2
            _ = B := by simp
        linarith [(hψ_range x hxU).1]
      by_cases hxElse : x ∈ ElseSet
      · have h_ind_else : (elseSet k).indicator (fun _ ↦ (1 : ℝ)) ω₁ = 1 :=
          Set.indicator_of_mem (show ω₁ ∈ elseSet k from ⟨hxU, hxElse⟩) _
        by_cases hxGood : x ∈ Good
        · have h_ind_bad : (badSet k).indicator (fun _ ↦ (1 : ℝ)) ω₁ = 0 :=
            Set.indicator_of_notMem (fun (hm : ω₁ ∈ badSet k) ↦ hm hxGood) _
          dsimp only [dFn, rhsFn]
          rw [h_ind_else, h_ind_bad]
          linarith [mul_pos hδ_pos hΔ_pos]
        · have h_ind_bad : (badSet k).indicator (fun _ ↦ (1 : ℝ)) ω₁ = 1 :=
            Set.indicator_of_mem (show ω₁ ∈ badSet k from hxGood) _
          dsimp only [dFn, rhsFn]
          rw [h_ind_else, h_ind_bad]
          linarith [mul_pos hδ_pos hΔ_pos]
      · have h_ind_else : (elseSet k).indicator (fun _ ↦ (1 : ℝ)) ω₁ = 0 :=
          Set.indicator_of_notMem (fun (hm : ω₁ ∈ elseSet k) ↦ hxElse hm.2) _
        by_cases hxGood : x ∈ Good
        · have h_ind_bad : (badSet k).indicator (fun _ ↦ (1 : ℝ)) ω₁ = 0 :=
            Set.indicator_of_notMem (fun (hm : ω₁ ∈ badSet k) ↦ hm hxGood) _
          have hdr := hdrift x hxU hxGood hxElse
          dsimp only [dFn, rhsFn]
          rw [h_ind_else, h_ind_bad]
          linarith
        · have h_ind_bad : (badSet k).indicator (fun _ ↦ (1 : ℝ)) ω₁ = 1 :=
            Set.indicator_of_mem (show ω₁ ∈ badSet k from hxGood) _
          have hdesc := hdescent x hxU hxGood hxElse
          dsimp only [dFn, rhsFn]
          rw [h_ind_else, h_ind_bad]
          linarith [mul_pos hδ_pos hΔ_pos]
    let f1 : (Fin T → Ω₁) → ℝ :=
      fun ω₁ ↦ -Δ * (badSet k).indicator (fun _ ↦ (1 : ℝ)) ω₁
    let f2 : (Fin T → Ω₁) → ℝ := fun _ ↦ δ * Δ
    let f3 : (Fin T → Ω₁) → ℝ :=
      fun ω₁ ↦ (B + Δ) * (elseSet k).indicator (fun _ ↦ (1 : ℝ)) ω₁
    have hf1_int : Integrable f1 μ_pi :=
      ((integrable_const (1 : ℝ)).indicator (hbad_meas_k k)).const_mul (-Δ)
    have hf2_int : Integrable f2 μ_pi := integrable_const (δ * Δ)
    have hf3_int : Integrable f3 μ_pi :=
      ((integrable_const (1 : ℝ)).indicator (helse_meas_k k)).const_mul (B + Δ)
    have hsplit_rhs : ∫ ω₁ : Fin T → Ω₁, rhsFn ω₁ ∂μ_pi =
        ∫ ω₁ : Fin T → Ω₁, f1 ω₁ ∂μ_pi + ∫ ω₁ : Fin T → Ω₁, f2 ω₁ ∂μ_pi +
          ∫ ω₁ : Fin T → Ω₁, f3 ω₁ ∂μ_pi := by
      have h123 : ∫ ω₁ : Fin T → Ω₁, rhsFn ω₁ ∂μ_pi =
          ∫ ω₁ : Fin T → Ω₁, ((f1 + f2) ω₁ + f3 ω₁) ∂μ_pi := rfl
      rw [h123, integral_add (hf1_int.add hf2_int) hf3_int]
      congr 1
      change ∫ ω₁ : Fin T → Ω₁, (f1 ω₁ + f2 ω₁) ∂μ_pi = _
      exact integral_add hf1_int hf2_int
    calc
      ∫ ω₁ : Fin T → Ω₁, dFn ω₁ ∂μ_pi ≤ ∫ ω₁ : Fin T → Ω₁, rhsFn ω₁ ∂μ_pi :=
        integral_mono hdFn_int hrhs_int hpt
      _ = -Δ * μ_pi.real (badSet k) + δ * Δ + (B + Δ) * μ_pi.real (elseSet k) := by
        rw [hsplit_rhs]
        dsimp only [f1, f2, f3]
        rw [integral_const_mul (-Δ), integral_const (δ * Δ), integral_const_mul (B + Δ),
          integral_indicator_const _ (hbad_meas_k k),
          integral_indicator_const _ (helse_meas_k k)]
        simp [smul_eq_mul]
  -- Sum over k ∈ tailFinset := {k : Fin T | T0 ≤ k.val}
  let tailFinset : Finset (Fin T) := Finset.univ.filter fun k : Fin T ↦ T0 ≤ k.val
  have hint_sum_ind : ∀ s : Finset (Fin T),
      Integrable (fun ω₁ : Fin T → Ω₁ ↦
        ∑ k ∈ s, (elseSet k).indicator (fun _ ↦ (1 : ℝ)) ω₁) μ_pi ∧
      ∫ ω₁ : Fin T → Ω₁,
          (∑ k ∈ s, (elseSet k).indicator (fun _ ↦ (1 : ℝ)) ω₁) ∂μ_pi =
        ∑ k ∈ s, μ_pi.real (elseSet k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
    | @insert a s ha ih =>
        have ha_int : Integrable (fun ω₁ : Fin T → Ω₁ ↦
            (elseSet a).indicator (fun _ ↦ (1 : ℝ)) ω₁) μ_pi :=
          (integrable_const (1 : ℝ)).indicator (helse_meas_k a)
        simp_rw [Finset.sum_insert ha]
        refine ⟨ha_int.add ih.1, ?_⟩
        rw [integral_add ha_int ih.1, ih.2,
          integral_indicator_const _ (helse_meas_k a), smul_eq_mul, mul_one]
  have hsum_else_le : ∑ k ∈ tailFinset, μ_pi.real (elseSet k) ≤ (K_else : ℝ) := by
    have hsum_pt : ∀ ω₁ : Fin T → Ω₁,
        ∑ k ∈ tailFinset, (elseSet k).indicator (fun _ ↦ (1 : ℝ)) ω₁ ≤ (K_else : ℝ) := by
      intro ω₁
      have hcard_eq :
          ∑ k ∈ tailFinset, (elseSet k).indicator (fun _ ↦ (1 : ℝ)) ω₁ =
            (((Finset.univ : Finset (Fin T)).filter fun k ↦
              T0 ≤ k.val ∧ iter ω₁ (k.val + 1) (Nat.succ_le_of_lt k.isLt) ∈ ElseSet).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        dsimp only [tailFinset]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk0 : T0 ≤ k.val
        · by_cases hke : iter ω₁ (k.val + 1) (Nat.succ_le_of_lt k.isLt) ∈ ElseSet
          · have hm_else : ω₁ ∈ elseSet k :=
              ⟨hmem ω₁ (k.val + 1) (Nat.succ_le_of_lt k.isLt), hke⟩
            simp [hk0, hke, Set.indicator_of_mem hm_else]
          · have hnm_else : ω₁ ∉ elseSet k := fun hm ↦ hke hm.2
            simp [hk0, hke, Set.indicator_of_notMem hnm_else]
        · simp [hk0]
      rw [hcard_eq]
      obtain ⟨S, hScard, hSmem⟩ := helse_count ω₁
      have hsub : ((Finset.univ : Finset (Fin T)).filter fun k ↦
          T0 ≤ k.val ∧ iter ω₁ (k.val + 1) (Nat.succ_le_of_lt k.isLt) ∈ ElseSet) ⊆ S := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact hSmem k hk.1 hk.2
      exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans hScard)
    rw [← (hint_sum_ind tailFinset).2]
    calc
      ∫ ω₁ : Fin T → Ω₁,
          (∑ k ∈ tailFinset, (elseSet k).indicator (fun _ ↦ (1 : ℝ)) ω₁) ∂μ_pi
          ≤ ∫ _ω₁ : Fin T → Ω₁, (K_else : ℝ) ∂μ_pi :=
            integral_mono (hint_sum_ind tailFinset).1 (integrable_const (K_else : ℝ)) hsum_pt
      _ = (K_else : ℝ) := by simp
  -- Telescope m across j ∈ range (T - T0) via embedding j ↦ ⟨T0 + j, ...⟩
  have htail_sum_m :
      ∑ k ∈ tailFinset, (m (k.val + 2) - m (k.val + 1)) = m (T + 1) - m (T0 + 1) := by
    let emb : ℕ → Fin T := fun j ↦
      if hj : T0 + j < T then ⟨T0 + j, hj⟩ else ⟨0, hT⟩
    have hreindex : ∑ k ∈ tailFinset, (m (k.val + 2) - m (k.val + 1)) =
        ∑ j ∈ Finset.range (T - T0), (m (T0 + 1 + (j + 1)) - m (T0 + 1 + j)) := by
      symm
      refine Finset.sum_bij (fun j _ ↦ emb j) ?_ ?_ ?_ ?_
      · intro j hj
        have hj_lt : T0 + j < T := by
          rw [Finset.mem_range] at hj
          omega
        simp [emb, hj_lt, tailFinset]
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_range] at hj₁ hj₂
        have h1 : T0 + j₁ < T := by omega
        have h2 : T0 + j₂ < T := by omega
        simp only [emb, h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
        omega
      · intro k hk
        simp only [tailFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨k.val - T0, Finset.mem_range.mpr (by omega), ?_⟩
        have hlt : T0 + (k.val - T0) < T := by omega
        ext
        simp only [emb, hlt, ↓reduceDIte]
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        have hlt : T0 + j < T := by omega
        simp only [emb, hlt, ↓reduceDIte]
        congr 2 <;> omega
    rw [hreindex, Finset.sum_range_sub (fun j ↦ m (T0 + 1 + j)),
      Nat.add_zero, show T0 + 1 + (T - T0) = T + 1 by omega]
  have htail_card_le : (tailFinset.card : ℝ) ≤ (T : ℝ) := by
    have hcard_nat : tailFinset.card ≤ T :=
      (Finset.card_filter_le (Finset.univ : Finset (Fin T)) _).trans_eq (by simp)
    exact Nat.cast_le.mpr hcard_nat
  have htail_bad_bound :
      Δ * ∑ k ∈ tailFinset, μ_pi.real (badSet k) ≤
        B + δ * Δ * (T : ℝ) + (B + Δ) * (K_else : ℝ) := by
    have hsum_ineq := Finset.sum_le_sum fun k (_ : k ∈ tailFinset) ↦ hstep_bound_k k
    rw [htail_sum_m] at hsum_ineq
    have hsum_rhs :
        ∑ k ∈ tailFinset,
            (-Δ * μ_pi.real (badSet k) + δ * Δ + (B + Δ) * μ_pi.real (elseSet k)) =
          -Δ * (∑ k ∈ tailFinset, μ_pi.real (badSet k)) +
            (tailFinset.card : ℝ) * (δ * Δ) +
            (B + Δ) * (∑ k ∈ tailFinset, μ_pi.real (elseSet k)) := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_rhs] at hsum_ineq
    have hm_lower : -B ≤ m (T + 1) - m (T0 + 1) := by linarith
    have h1 : (tailFinset.card : ℝ) * (δ * Δ) ≤ (T : ℝ) * (δ * Δ) :=
      mul_le_mul_of_nonneg_right htail_card_le (by positivity)
    have h2 : (B + Δ) * (∑ k ∈ tailFinset, μ_pi.real (elseSet k)) ≤ (B + Δ) * (K_else : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_else_le (by positivity)
    linarith
  have htail_bad_le :
      ∑ k ∈ tailFinset, μ_pi.real (badSet k) ≤ (3 / 2) * δ * (T : ℝ) := by
    have hmul_le : Δ * ∑ k ∈ tailFinset, μ_pi.real (badSet k) ≤ Δ * ((3 / 2) * δ * (T : ℝ)) := by
      linarith [htail_bad_bound, hK_le]
    exact le_of_mul_le_mul_left hmul_le hΔ_pos
  -- Bound head k with k.val < T0
  let headFinset : Finset (Fin T) := Finset.univ.filter fun k : Fin T ↦ ¬ (T0 ≤ k.val)
  have hhead_card_le : (headFinset.card : ℝ) ≤ (T0 : ℝ) := by
    have hsub : Finset.image Fin.val headFinset ⊆ Finset.range T0 := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      simp only [headFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
      exact Finset.mem_range.mpr hk
    have hcard_nat : headFinset.card ≤ T0 := by
      calc
        headFinset.card = (Finset.image Fin.val headFinset).card :=
          (Finset.card_image_of_injective headFinset Fin.val_injective).symm
        _ ≤ (Finset.range T0).card := Finset.card_le_card hsub
        _ = T0 := Finset.card_range T0
    exact Nat.cast_le.mpr hcard_nat
  have hhead_bad_le : ∑ k ∈ headFinset, μ_pi.real (badSet k) ≤ (δ / 2) * (T : ℝ) := by
    calc
      ∑ k ∈ headFinset, μ_pi.real (badSet k)
          ≤ ∑ _k ∈ headFinset, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            calc
              μ_pi.real (badSet k) ≤ μ_pi.real Set.univ :=
                measureReal_mono (Set.subset_univ _)
              _ = 1 := by simp
      _ = (headFinset.card : ℝ) := by simp
      _ ≤ (T0 : ℝ) := hhead_card_le
      _ ≤ (δ / 2) * (T : ℝ) := hT0_le
  have htotal_bad_le : ∑ k : Fin T, μ_pi.real (badSet k) ≤ 2 * δ * (T : ℝ) := by
    have hsplit : ∑ k : Fin T, μ_pi.real (badSet k) =
        ∑ k ∈ tailFinset, μ_pi.real (badSet k) + ∑ k ∈ headFinset, μ_pi.real (badSet k) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin T ↦ T0 ≤ k.val) _).symm
    linarith [hsplit, htail_bad_le, hhead_bad_le]
  rw [hout_prob_eq]
  have hdiv_le : (T : ℝ)⁻¹ * ∑ k : Fin T, μ_pi.real (badSet k) ≤ 2 * δ := by
    calc
      (T : ℝ)⁻¹ * ∑ k : Fin T, μ_pi.real (badSet k)
          ≤ (T : ℝ)⁻¹ * (2 * δ * (T : ℝ)) :=
            mul_le_mul_of_nonneg_left htotal_bad_le (inv_nonneg.mpr hT_pos_real.le)
      _ = 2 * δ := by field_simp [hT_pos_real.ne']
  linarith

end MarkovTelescope

end Papers.arxiv_2305_15659
