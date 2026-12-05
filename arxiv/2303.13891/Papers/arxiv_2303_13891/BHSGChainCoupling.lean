module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Berger, Diana Conache, Anders
   Johannson, Anders Öberg, "Doeblin measures: uniqueness and mixing properties",
   arXiv:2303.13891, https://arxiv.org/abs/2303.13891. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13891.BHSXStep

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Finite-Horizon `M`-Step Dobrushin Coupling for BHS `g`-Chains

Formalization of the finite-horizon sequential `x`-coupling on a shared fair-Bernoulli `y`-sequence
from Appendix A (`main.tex:1207-1244`) of `arXiv:2303.13891` (*Doeblin measures: uniqueness and
mixing properties*, Berger–Conache–Johansson–Öberg), using the one-step conditional `x`-step kernel
from `Papers/arxiv_2303_13891/BHSXStep.lean`:

* Sequential `M`-step `dobrushinCoupling` Markov kernel constructing
  `coupledHorizonLaw hrule μ_1 μ_2 M` on `(ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet)`.
* Coordinate-swap symmetry `swap_coupledHorizonBase` and `swap_coupledHorizonLaw`.
* Exact marginals: `y`-marginal is `bernoulliHomMeasure ℤ fairCoinParam`
  (`map_y_coupledHorizonLaw`), `(w_i, y)` marginals match `twoSidedGChainLaw`
  (`map_w1_y_coupledHorizonLaw`, `map_w2_y_coupledHorizonLaw`), and `w_i` marginals equal `μ_i`
  (`map_w1_coupledHorizonLaw`, `map_w2_coupledHorizonLaw`).
* Causal agreement (`ae_causal_agreement_coupledHorizonLaw`): almost surely on `(-M, 0]`, equal
  `majoritySign` on `bhsDependencySet S y j` forces `xOfBackward w_1 j = xOfBackward w_2 j`.

## Source correspondence

* `main.tex` (Appendix A, `main.tex:1207-1244`):
  * Sequential maximal coupling on `(-M, 0]`: `coupledHorizonLaw`, `map_y_coupledHorizonLaw`,
    `map_w1_coupledHorizonLaw`, `map_w2_coupledHorizonLaw`, `map_w1_y_coupledHorizonLaw`,
    `map_w2_y_coupledHorizonLaw`, `ae_causal_agreement_coupledHorizonLaw`.

## Formalization Notes

None (constructive finite-horizon coupling kernel supporting the repaired Appendix A proof in
`Papers/arxiv_2303_13891/UniqueExtremals.lean`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2303_13891

open SymbolicDynamics.FullShift

/-! ### Finite-Horizon `M`-Step Coupled Process (`coupledHorizonBase` and `coupledHorizonLaw`) -/

section FiniteHorizonCoupling

private lemma isProbabilityMeasure_map_of_meas {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma ae_fst_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν] {P : α → Prop}
    (h : ∀ᵐ a ∂μ, P a) :
    ∀ᵐ p ∂(μ.prod ν), P p.1 := by
  have h' : ∀ᵐ a ∂((μ.prod ν).map Prod.fst), P a := by
    change ∀ᵐ a ∂(μ.prod ν).fst, P a
    rw [Measure.fst_prod]
    exact h
  exact ae_of_ae_map measurable_fst.aemeasurable h'

private lemma isProbabilityMeasure_dualTransferOp_iterate {A : Type*} [Fintype A]
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g) (k : ℕ) (ν : Measure (ℕ → A))
    [IsProbabilityMeasure ν] :
    IsProbabilityMeasure ((dualTransferOp g hg)^[k] ν) := by
  induction k generalizing ν with
  | zero => simpa using ‹IsProbabilityMeasure ν›
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := ih ν
    exact isProbabilityMeasure_dualTransferOp g hg _

private lemma piCongrLeft_bool_apply {α β : Type*} (e' : α ≃ β) (f : α → Bool) (b : β) :
    MeasurableEquiv.piCongrLeft (fun _ : β ↦ Bool) e' f b = f (e'.symm b) := by
  conv_lhs =>
    rw [MeasurableEquiv.coe_piCongrLeft, ← e'.apply_symm_apply b,
      Equiv.piCongrLeft_apply_apply (fun _ : β ↦ Bool) e' f (e'.symm b)]

private abbrev HorizonBaseState (M : ℕ) :=
  (ℕ → Bool) × (Fin M → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet)

private def swapHorizonState {M : ℕ} (s : HorizonBaseState M) : HorizonBaseState M :=
  (s.1, s.2.1, s.2.2.2, s.2.2.1)

private lemma measurable_swapHorizonState {M : ℕ} :
    Measurable (swapHorizonState (M := M)) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))))

private def stepHorizonState (M k : ℕ) (s : HorizonBaseState M) (bb : Bool × Bool) :
    HorizonBaseState M :=
  if hk : k < M then
    (s.1, s.2.1,
      prependSymbol (s.2.1 ⟨k, hk⟩, bb.1) s.2.2.1,
      prependSymbol (s.2.1 ⟨k, hk⟩, bb.2) s.2.2.2)
  else s

private lemma stepHorizonState_swapHorizonState (M k : ℕ) (s : HorizonBaseState M)
    (bb : Bool × Bool) :
    swapHorizonState (stepHorizonState M k s bb) =
      stepHorizonState M k (swapHorizonState s) (Prod.swap bb) := by
  by_cases hk : k < M <;> simp [stepHorizonState, swapHorizonState, hk]

private lemma measurable_stepHorizonState (M k : ℕ) :
    Measurable (fun p : HorizonBaseState M × (Bool × Bool) ↦
      stepHorizonState M k p.1 p.2) := by
  by_cases hk : k < M
  · have heq : (fun p : HorizonBaseState M × (Bool × Bool) ↦ stepHorizonState M k p.1 p.2) =
        fun p ↦ (p.1.1, p.1.2.1,
          prependSymbol (p.1.2.1 ⟨k, hk⟩, p.2.1) p.1.2.2.1,
          prependSymbol (p.1.2.1 ⟨k, hk⟩, p.2.2) p.1.2.2.2) := by
      ext p <;> simp [stepHorizonState, hk]
    rw [heq]
    refine (measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk ?_)
    have hy : Measurable (fun p : HorizonBaseState M × (Bool × Bool) ↦ p.1.2.1 ⟨k, hk⟩) :=
      (measurable_pi_apply (⟨k, hk⟩ : Fin M)).comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst))
    exact (measurable_prependSymbol_pair.comp
        ((hy.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))).prodMk
      (measurable_prependSymbol_pair.comp ((hy.prodMk (measurable_snd.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
  · have heq : (fun p : HorizonBaseState M × (Bool × Bool) ↦ stepHorizonState M k p.1 p.2) =
        Prod.fst := by
      ext p <;> simp [stepHorizonState, hk]
    rw [heq]
    exact measurable_fst

private lemma measurable_horizonStepCoord (M k : ℕ) :
    Measurable (fun s : HorizonBaseState M ↦ if hk : k < M then s.2.1 ⟨k, hk⟩ else false) := by
  by_cases hk : k < M
  · have heq : (fun s : HorizonBaseState M ↦
        if hk' : k < M then s.2.1 ⟨k, hk'⟩ else false) =
        fun s ↦ s.2.1 ⟨k, hk⟩ := funext fun s ↦ dite_eq_left hk
    rw [heq]
    exact (measurable_pi_apply (⟨k, hk⟩ : Fin M)).comp (measurable_fst.comp measurable_snd)
  · have heq : (fun s : HorizonBaseState M ↦
        if hk' : k < M then s.2.1 ⟨k, hk'⟩ else false) =
        fun _ ↦ false := funext fun s ↦ dite_eq_right hk
    rw [heq]
    exact measurable_const

private noncomputable def horizonStepKernel {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) (M k : ℕ) :
    Kernel (HorizonBaseState M) (Bool × Bool) :=
  (dobrushinStepKernel hrule).comap
    (fun s : HorizonBaseState M ↦
      (if hk : k < M then s.2.1 ⟨k, hk⟩ else false, s.2.2.1, s.2.2.2))
    ((measurable_horizonStepCoord M k).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))

private lemma isMarkovKernel_horizonStepKernel {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ) (M k : ℕ) :
    IsMarkovKernel (horizonStepKernel hrule M k) := by
  have := isMarkovKernel_dobrushinStepKernel hrule
  dsimp only [horizonStepKernel]
  infer_instance

private lemma swap_horizonStepKernel {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) (M k : ℕ) (s : HorizonBaseState M) :
    (horizonStepKernel hrule M k s).map Prod.swap =
      horizonStepKernel hrule M k (swapHorizonState s) := by
  rw [horizonStepKernel, Kernel.comap_apply, Kernel.comap_apply]
  exact swap_dobrushinStepKernel hrule _

private noncomputable def coupledHorizonBase {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) (μ₁ μ₂ : Measure (ℕ → BHSAlphabet)) (M : ℕ) :
    ℕ → Measure (HorizonBaseState M)
  | 0 =>
    let ν₁ := μ₁.map ((TauCeti.Probability.shift BHSAlphabet)^[M])
    let ν₂ := μ₂.map ((TauCeti.Probability.shift BHSAlphabet)^[M])
    let _ := Classical.propDecidable (IsFiniteMeasure ν₁ ∧ IsFiniteMeasure ν₂)
    if hν : IsFiniteMeasure ν₁ ∧ IsFiniteMeasure ν₂ then
      let _ := hν.1
      let _ := hν.2
      let _ := isMarkovKernel_bhsPastCondKernel ν₁
      let _ := isMarkovKernel_bhsPastCondKernel ν₂
      let Q₀ := (bernoulliHomMeasure ℕ fairCoinParam).prod
        (bernoulliHomMeasure (Fin M) fairCoinParam)
      let K₀ : Kernel ((ℕ → Bool) × (Fin M → Bool)) ((ℕ → BHSAlphabet) × (ℕ → BHSAlphabet)) :=
        (bhsPastCondKernel ν₁ ×ₖ bhsPastCondKernel ν₂).comap Prod.fst measurable_fst
      (Q₀ ⊗ₘ K₀).map fun p ↦ (p.1.1, p.1.2, p.2.1, p.2.2)
    else 0
  | k + 1 =>
    let _ := isMarkovKernel_horizonStepKernel hrule M k
    (coupledHorizonBase hrule μ₁ μ₂ M k ⊗ₘ horizonStepKernel hrule M k).map
      (fun p : HorizonBaseState M × (Bool × Bool) ↦ stepHorizonState M k p.1 p.2)

private lemma isProbabilityMeasure_map_shift_iterate {A : Type*} [MeasurableSpace A]
    (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] (M : ℕ) :
    IsProbabilityMeasure (μ.map ((TauCeti.Probability.shift A)^[M])) :=
  isProbabilityMeasure_map_of_meas (TauCeti.Probability.measurable_shift.iterate M)

private def horizonPair0 {M : ℕ}
    (p : ((ℕ → Bool) × (Fin M → Bool)) × ((ℕ → BHSAlphabet) × (ℕ → BHSAlphabet))) :
    HorizonBaseState M :=
  (p.1.1, p.1.2, p.2.1, p.2.2)

private lemma measurable_horizonPair0 {M : ℕ} : Measurable (horizonPair0 (M := M)) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

private lemma coupledHorizonBase_zero {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) (μ₁ μ₂ : Measure (ℕ → BHSAlphabet)) (M : ℕ)
    [IsFiniteMeasure (μ₁.map ((TauCeti.Probability.shift BHSAlphabet)^[M]))]
    [IsFiniteMeasure (μ₂.map ((TauCeti.Probability.shift BHSAlphabet)^[M]))] :
    coupledHorizonBase hrule μ₁ μ₂ M 0 =
      (((bernoulliHomMeasure ℕ fairCoinParam).prod
          (bernoulliHomMeasure (Fin M) fairCoinParam)) ⊗ₘ
        ((bhsPastCondKernel (μ₁.map ((TauCeti.Probability.shift BHSAlphabet)^[M])) ×ₖ
            bhsPastCondKernel (μ₂.map ((TauCeti.Probability.shift BHSAlphabet)^[M]))).comap
          Prod.fst measurable_fst)).map (horizonPair0 (M := M)) := by
  dsimp only [coupledHorizonBase]
  exact dite_eq_left ⟨inferInstance, inferInstance⟩

private lemma isProbabilityMeasure_coupledHorizonBase {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ) {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (M k : ℕ) :
    IsProbabilityMeasure (coupledHorizonBase hrule μ₁ μ₂ M k) := by
  induction k with
  | zero =>
    have := isProbabilityMeasure_map_shift_iterate μ₁ M
    have := isProbabilityMeasure_map_shift_iterate μ₂ M
    have := isMarkovKernel_bhsPastCondKernel (μ₁.map ((TauCeti.Probability.shift BHSAlphabet)^[M]))
    have := isMarkovKernel_bhsPastCondKernel (μ₂.map ((TauCeti.Probability.shift BHSAlphabet)^[M]))
    rw [coupledHorizonBase_zero hrule μ₁ μ₂ M]
    exact isProbabilityMeasure_map_of_meas measurable_horizonPair0
  | succ k ih =>
    have := ih
    have := isMarkovKernel_horizonStepKernel hrule M k
    dsimp only [coupledHorizonBase]
    exact isProbabilityMeasure_map_of_meas (measurable_stepHorizonState M k)

private lemma swap_coupledHorizonBase {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (M k : ℕ) :
    (coupledHorizonBase hrule μ₁ μ₂ M k).map swapHorizonState =
      coupledHorizonBase hrule μ₂ μ₁ M k := by
  induction k with
  | zero =>
    let ν₁ := μ₁.map ((TauCeti.Probability.shift BHSAlphabet)^[M])
    let ν₂ := μ₂.map ((TauCeti.Probability.shift BHSAlphabet)^[M])
    have := isProbabilityMeasure_map_shift_iterate μ₁ M
    have := isProbabilityMeasure_map_shift_iterate μ₂ M
    have := isMarkovKernel_bhsPastCondKernel ν₁
    have := isMarkovKernel_bhsPastCondKernel ν₂
    rw [coupledHorizonBase_zero hrule μ₁ μ₂ M, coupledHorizonBase_zero hrule μ₂ μ₁ M,
      Measure.map_map measurable_swapHorizonState measurable_horizonPair0]
    have hcomp : swapHorizonState ∘ (horizonPair0 (M := M)) =
        (horizonPair0 (M := M)) ∘ Prod.map id Prod.swap := rfl
    rw [hcomp, ← Measure.map_map measurable_horizonPair0 (measurable_id.prodMap measurable_swap)]
    congr 1
    ext T hT
    rw [Measure.map_apply (measurable_id.prodMap measurable_swap) hT,
      Measure.compProd_apply (hT.preimage (measurable_id.prodMap measurable_swap)),
      Measure.compProd_apply hT]
    refine lintegral_congr fun q ↦ ?_
    have hpre : Prod.mk q ⁻¹' (Prod.map id Prod.swap ⁻¹' T) = Prod.swap ⁻¹' (Prod.mk q ⁻¹' T) :=
      rfl
    rw [hpre, Kernel.comap_apply, Kernel.comap_apply, Kernel.prod_apply,
      Kernel.prod_apply, ← Measure.map_apply measurable_swap (measurable_prodMk_left hT),
      Measure.prod_swap]
  | succ k ih =>
    have := isProbabilityMeasure_coupledHorizonBase hrule (μ₁ := μ₁) (μ₂ := μ₂) M k
    have := isProbabilityMeasure_coupledHorizonBase hrule (μ₁ := μ₂) (μ₂ := μ₁) M k
    have := isMarkovKernel_horizonStepKernel hrule M k
    dsimp only [coupledHorizonBase]
    rw [Measure.map_map measurable_swapHorizonState (measurable_stepHorizonState M k)]
    have hcomp : swapHorizonState ∘
        (fun p : HorizonBaseState M × (Bool × Bool) ↦ stepHorizonState M k p.1 p.2) =
        (fun p : HorizonBaseState M × (Bool × Bool) ↦ stepHorizonState M k p.1 p.2) ∘
          Prod.map swapHorizonState Prod.swap :=
      funext fun p ↦ stepHorizonState_swapHorizonState M k p.1 p.2
    rw [hcomp, ← Measure.map_map (measurable_stepHorizonState M k)
        (measurable_swapHorizonState.prodMap measurable_swap)]
    congr 1
    ext T hT
    rw [Measure.map_apply (measurable_swapHorizonState.prodMap measurable_swap) hT,
      Measure.compProd_apply (hT.preimage (measurable_swapHorizonState.prodMap measurable_swap)),
      Measure.compProd_apply hT]
    have hfib : ∀ s : HorizonBaseState M,
        horizonStepKernel hrule M k s
          (Prod.mk s ⁻¹' (Prod.map swapHorizonState Prod.swap ⁻¹' T)) =
        horizonStepKernel hrule M k (swapHorizonState s)
          (Prod.mk (swapHorizonState s) ⁻¹' T) := by
      intro s
      have hpre : Prod.mk s ⁻¹' (Prod.map swapHorizonState Prod.swap ⁻¹' T) =
          Prod.swap ⁻¹' (Prod.mk (swapHorizonState s) ⁻¹' T) := rfl
      rw [hpre, ← Measure.map_apply measurable_swap (measurable_prodMk_left hT),
        swap_horizonStepKernel hrule M k s]
    simp_rw [hfib]
    rw [← lintegral_map (μ := coupledHorizonBase hrule μ₁ μ₂ M k)
        ((horizonStepKernel hrule M k).measurable_kernel_prodMk_left hT)
        measurable_swapHorizonState,
      ih]

private lemma map_y_coupledHorizonBase {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (M k : ℕ) :
    (coupledHorizonBase hrule μ₁ μ₂ M k).map (fun s ↦ (s.1, s.2.1)) =
      (bernoulliHomMeasure ℕ fairCoinParam).prod (bernoulliHomMeasure (Fin M) fairCoinParam) := by
  have hm_y : Measurable (fun s : HorizonBaseState M ↦ (s.1, s.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  induction k with
  | zero =>
    have := isProbabilityMeasure_map_shift_iterate μ₁ M
    have := isProbabilityMeasure_map_shift_iterate μ₂ M
    have := isMarkovKernel_bhsPastCondKernel (μ₁.map ((TauCeti.Probability.shift BHSAlphabet)^[M]))
    have := isMarkovKernel_bhsPastCondKernel (μ₂.map ((TauCeti.Probability.shift BHSAlphabet)^[M]))
    rw [coupledHorizonBase_zero hrule μ₁ μ₂ M, Measure.map_map hm_y measurable_horizonPair0]
    have hcomp : (fun s : HorizonBaseState M ↦ (s.1, s.2.1)) ∘ (horizonPair0 (M := M)) =
        Prod.fst := rfl
    rw [hcomp]
    exact Measure.fst_compProd _ _
  | succ k ih =>
    have := isProbabilityMeasure_coupledHorizonBase hrule (μ₁ := μ₁) (μ₂ := μ₂) M k
    have := isMarkovKernel_horizonStepKernel hrule M k
    dsimp only [coupledHorizonBase]
    rw [Measure.map_map hm_y (measurable_stepHorizonState M k)]
    have hcomp : ((fun s : HorizonBaseState M ↦ (s.1, s.2.1)) ∘
        fun p : HorizonBaseState M × (Bool × Bool) ↦ stepHorizonState M k p.1 p.2) =
        (fun s : HorizonBaseState M ↦ (s.1, s.2.1)) ∘ Prod.fst := by
      ext p <;> simp [stepHorizonState] <;> split_ifs <;> rfl
    rw [hcomp, ← Measure.map_map hm_y measurable_fst]
    change ((coupledHorizonBase hrule μ₁ μ₂ M k ⊗ₘ horizonStepKernel hrule M k).fst).map
        (fun s ↦ (s.1, s.2.1)) = _
    rw [Measure.fst_compProd, ih]

private def horizonTailY (M k : ℕ) (ym : Fin M → Bool) (i : Fin (M - k)) : Bool :=
  if h : k + i.1 < M then ym ⟨k + i.1, h⟩ else false

private lemma map_w1_tailY_coupledHorizonBase {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    (hμ₁ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₁)
    [IsProbabilityMeasure μ₂] (M k : ℕ) (hk : k ≤ M) :
    (coupledHorizonBase hrule μ₁ μ₂ M k).map (fun s ↦ (s.2.2.1, horizonTailY M k s.2.1)) =
      ((dualTransferOp (bhsTransitionFun S ξ) hrule.isDoeblinFunction)^[k]
          (μ₁.map ((TauCeti.Probability.shift BHSAlphabet)^[M]))).prod
        (bernoulliHomMeasure (Fin (M - k)) fairCoinParam) := by
  have := hμ₁.1
  let g := bhsTransitionFun S ξ
  let hg := hrule.isDoeblinFunction
  let ν₁ := μ₁.map ((TauCeti.Probability.shift BHSAlphabet)^[M])
  let ν₂ := μ₂.map ((TauCeti.Probability.shift BHSAlphabet)^[M])
  have hν₁_prob := isProbabilityMeasure_map_shift_iterate μ₁ M
  have hν₂_prob := isProbabilityMeasure_map_shift_iterate μ₂ M
  induction k with
  | zero =>
    have := isMarkovKernel_bhsPastCondKernel ν₁
    have := isMarkovKernel_bhsPastCondKernel ν₂
    let wt0 : HorizonBaseState M → (ℕ → BHSAlphabet) × (Fin M → Bool) :=
      fun s ↦ (s.2.2.1, horizonTailY M 0 s.2.1)
    have hm_wt : Measurable wt0 :=
      (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        ((Measurable.of_discrete (f := horizonTailY M 0)).comp
          (measurable_fst.comp measurable_snd))
    rw [coupledHorizonBase_zero hrule μ₁ μ₂ M, Measure.map_map hm_wt measurable_horizonPair0]
    refine Measure.ext_prod fun {E F} hE hF ↦ ?_
    rw [Measure.map_apply (hm_wt.comp measurable_horizonPair0) (hE.prod hF),
      Measure.compProd_apply ((hE.prod hF).preimage (hm_wt.comp measurable_horizonPair0)),
      Measure.prod_prod]
    let K₀ : Kernel ((ℕ → Bool) × (Fin M → Bool)) ((ℕ → BHSAlphabet) × (ℕ → BHSAlphabet)) :=
      (bhsPastCondKernel ν₁ ×ₖ bhsPastCondKernel ν₂).comap Prod.fst measurable_fst
    have hfib : ∀ q : (ℕ → Bool) × (Fin M → Bool),
        K₀ q (Prod.mk q ⁻¹' ((wt0 ∘ (horizonPair0 (M := M))) ⁻¹' (E ×ˢ F))) =
          F.indicator (fun _ ↦ bhsPastCondKernel ν₁ q.1 E) q.2 := by
      intro ⟨yp, ym⟩
      have htail0 : horizonTailY M 0 ym = ym := by
        ext ⟨i, hi⟩
        simp only [horizonTailY, Nat.zero_add]
        rw [dite_eq_left (by omega : i < M)]
      by_cases hym : ym ∈ F
      · rw [Set.indicator_of_mem hym]
        have hpre : Prod.mk (yp, ym) ⁻¹'
            ((wt0 ∘ (horizonPair0 (M := M))) ⁻¹' (E ×ˢ F)) =
            E ×ˢ Set.univ := by
          ext ⟨w₁, w₂⟩; simp [wt0, horizonPair0, htail0, hym]
        dsimp only [K₀]
        rw [hpre, Kernel.comap_apply, Kernel.prod_apply_prod, measure_univ, mul_one]
      · rw [Set.indicator_of_notMem hym]
        have hpre : Prod.mk (yp, ym) ⁻¹'
            ((wt0 ∘ (horizonPair0 (M := M))) ⁻¹' (E ×ˢ F)) = ∅ := by
          ext ⟨w₁, w₂⟩; simp [wt0, horizonPair0, htail0, hym]
        rw [hpre, measure_empty]
    change ∫⁻ q, K₀ q (Prod.mk q ⁻¹' ((wt0 ∘ (horizonPair0 (M := M))) ⁻¹' (E ×ˢ F)))
      ∂((bernoulliHomMeasure ℕ fairCoinParam).prod (bernoulliHomMeasure (Fin M) fairCoinParam)) = _
    simp_rw [hfib]
    have hmeas_ind_eq : (fun q : (ℕ → Bool) × (Fin M → Bool) ↦
          F.indicator (fun _ ↦ bhsPastCondKernel ν₁ q.1 E) q.2) =
        (Prod.snd ⁻¹' F).indicator (fun q ↦ bhsPastCondKernel ν₁ q.1 E) := by
      ext ⟨yp, ym⟩; by_cases hym : ym ∈ F <;> simp [hym]
    have hmeas_ind : AEMeasurable (fun q : (ℕ → Bool) × (Fin M → Bool) ↦
        F.indicator (fun _ ↦ bhsPastCondKernel ν₁ q.1 E) q.2)
        ((bernoulliHomMeasure ℕ fairCoinParam).prod
          (bernoulliHomMeasure (Fin M) fairCoinParam)) := by
      rw [hmeas_ind_eq]
      exact (((Kernel.measurable_coe _ hE).comp measurable_fst).indicator
        (hF.preimage measurable_snd)).aemeasurable
    rw [lintegral_prod _ hmeas_ind]
    have hinner : ∀ yp : ℕ → Bool,
        ∫⁻ ym : Fin M → Bool, F.indicator (fun _ ↦ bhsPastCondKernel ν₁ yp E) ym
          ∂(bernoulliHomMeasure (Fin M) fairCoinParam) =
        bhsPastCondKernel ν₁ yp E * bernoulliHomMeasure (Fin M) fairCoinParam F := by
      intro yp
      rw [lintegral_indicator hF, setLIntegral_const]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (Kernel.measurable_coe _ hE),
      lintegral_bhsPastCondKernel_eq hrule hμ₁ M hE, Function.iterate_zero_apply]
    rfl
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hk)
    have := isProbabilityMeasure_coupledHorizonBase hrule (μ₁ := μ₁) (μ₂ := μ₂) M k
    have := isMarkovKernel_horizonStepKernel hrule M k
    let ρ₁ := (dualTransferOp g hg)^[k] ν₁
    have hρ₁_prob : IsProbabilityMeasure ρ₁ :=
      isProbabilityMeasure_dualTransferOp_iterate hg k ν₁
    let wtk1 : HorizonBaseState M → (ℕ → BHSAlphabet) × (Fin (M - (k + 1)) → Bool) :=
      fun s ↦ (s.2.2.1, horizonTailY M (k + 1) s.2.1)
    have hm_wt : Measurable wtk1 :=
      (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        ((Measurable.of_discrete (f := horizonTailY M (k + 1))).comp
          (measurable_fst.comp measurable_snd))
    have hm_wtk : Measurable (fun s : HorizonBaseState M ↦
        (s.2.2.1, horizonTailY M k s.2.1)) :=
      (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        ((Measurable.of_discrete (f := horizonTailY M k)).comp
          (measurable_fst.comp measurable_snd))
    have := isProbabilityMeasure_coupledHorizonBase hrule (μ₁ := μ₁) (μ₂ := μ₂) M (k + 1)
    have := isProbabilityMeasure_map_of_meas (μ := coupledHorizonBase hrule μ₁ μ₂ M (k + 1)) hm_wt
    refine Measure.ext_prod fun {E F} hE hF ↦ ?_
    dsimp only [coupledHorizonBase]
    rw [Measure.map_map hm_wt (measurable_stepHorizonState M k),
      Measure.map_apply (hm_wt.comp (measurable_stepHorizonState M k)) (hE.prod hF),
      Measure.compProd_apply ((hE.prod hF).preimage (hm_wt.comp (measurable_stepHorizonState M k)))]
    have hfib : ∀ s : HorizonBaseState M,
        (horizonStepKernel hrule M k s) (Prod.mk s ⁻¹'
          ((wtk1 ∘ fun p : HorizonBaseState M × (Bool × Bool) ↦ stepHorizonState M k p.1 p.2) ⁻¹'
            (E ×ˢ F))) =
        F.indicator (fun _ ↦ ((bhsXStepMeasure S ξ (s.2.1 ⟨k, hk⟩) s.2.2.1).map
          (fun x₀ ↦ prependSymbol (s.2.1 ⟨k, hk⟩, x₀) s.2.2.1)) E)
          (horizonTailY M (k + 1) s.2.1) := by
      intro s
      by_cases hF_mem : horizonTailY M (k + 1) s.2.1 ∈ F
      · rw [Set.indicator_of_mem hF_mem]
        let G : Set Bool := {x₀ : Bool | prependSymbol (s.2.1 ⟨k, hk⟩, x₀) s.2.2.1 ∈ E}
        have hpre : Prod.mk s ⁻¹'
            ((wtk1 ∘ fun p : HorizonBaseState M × (Bool × Bool) ↦
              stepHorizonState M k p.1 p.2) ⁻¹' (E ×ˢ F)) =
            G ×ˢ Set.univ := by
          ext ⟨b₁, b₂⟩
          simp only [mem_preimage, mem_prod, mem_ofPred_eq, Function.comp_apply, stepHorizonState,
            dite_eq_left (Nat.lt_of_succ_le hk), wtk1, hF_mem, G, mem_univ, and_true]
        rw [hpre, horizonStepKernel, Kernel.comap_apply, dite_eq_left (Nat.lt_of_succ_le hk)]
        have hfst : (dobrushinStepKernel hrule (s.2.1 ⟨k, hk⟩, s.2.2.1, s.2.2.2))
            (G ×ˢ Set.univ) = bhsXStepMeasure S ξ (s.2.1 ⟨k, hk⟩) s.2.2.1 G := by
          rw [Set.prod_univ, ← Measure.map_apply measurable_fst MeasurableSet.of_discrete]
          change (dobrushinStepKernel hrule (s.2.1 ⟨k, hk⟩, s.2.2.1, s.2.2.2)).fst G = _
          rw [fst_dobrushinStepKernel]
        rw [hfst, Measure.map_apply Measurable.of_discrete hE]
        rfl
      · rw [Set.indicator_of_notMem hF_mem]
        have hpre : Prod.mk s ⁻¹'
            ((wtk1 ∘ fun p : HorizonBaseState M × (Bool × Bool) ↦
              stepHorizonState M k p.1 p.2) ⁻¹' (E ×ˢ F)) = ∅ := by
          ext ⟨b₁, b₂⟩
          simp only [mem_preimage, mem_prod, Function.comp_apply, stepHorizonState,
            dite_eq_left (Nat.lt_of_succ_le hk), wtk1, hF_mem, and_false, mem_empty_iff_false]
        rw [hpre, measure_empty]
    simp_rw [hfib]
    let splitV : (Fin (M - k) → Bool) → Bool × (Fin (M - (k + 1)) → Bool) := fun v ↦
      (v ⟨0, by omega⟩, fun i ↦ v ⟨i.1 + 1, by omega⟩)
    have hsplit_eq : (fun s : HorizonBaseState M ↦
        (s.2.2.1, (s.2.1 ⟨k, hk⟩, horizonTailY M (k + 1) s.2.1))) =
        (Prod.map id splitV) ∘ (fun s ↦ (s.2.2.1, horizonTailY M k s.2.1)) := by
      funext s
      refine Prod.ext rfl (Prod.ext ?_ (funext fun i ↦ ?_))
      · simp only [Function.comp_apply, Prod.map_apply, splitV, horizonTailY]
        rw [dite_eq_left (by omega : k + 0 < M)]
        rfl
      · simp only [Function.comp_apply, Prod.map_apply, splitV, horizonTailY]
        rw [dite_eq_left (by omega : k + 1 + i.1 < M),
          dite_eq_left (by omega : k + (i.1 + 1) < M)]
        exact congrArg s.2.1 (Fin.ext (by change k + 1 + i.1 = k + (i.1 + 1); omega))
    have hlaw_triple :
        (coupledHorizonBase hrule μ₁ μ₂ M k).map
          (fun s ↦ (s.2.2.1, (s.2.1 ⟨k, hk⟩, horizonTailY M (k + 1) s.2.1))) =
        ρ₁.prod ((ProbabilityTheory.bernoulliMeasure true false fairCoinParam).prod
          (bernoulliHomMeasure (Fin (M - (k + 1))) fairCoinParam)) := by
      rw [hsplit_eq,
        ← Measure.map_map (measurable_id.prodMap (Measurable.of_discrete (f := splitV))) hm_wtk,
        ih', ← Measure.map_prod_map ρ₁ _ measurable_id (Measurable.of_discrete (f := splitV)),
        Measure.map_id, map_splitZero_sub_bernoulliHomMeasure M k hk]
    let Φ : ((ℕ → BHSAlphabet) × Bool × (Fin (M - (k + 1)) → Bool)) → ℝ≥0∞ :=
      fun p ↦ F.indicator (fun _ ↦ ((bhsXStepMeasure S ξ p.2.1 p.1).map
        (fun x₀ ↦ prependSymbol (p.2.1, x₀) p.1)) E) p.2.2
    have hΦ_meas : Measurable Φ := by
      have h1 : Measurable (fun p : (ℕ → BHSAlphabet) × Bool × (Fin (M - (k + 1)) → Bool) ↦
          ((bhsXStepMeasure S ξ p.2.1 p.1).map
            (fun x₀ ↦ prependSymbol (p.2.1, x₀) p.1)) E) :=
        (measurable_map_bhsXStepMeasure_apply hrule hE).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have hΦ_eq : Φ = ((fun p : (ℕ → BHSAlphabet) × Bool × (Fin (M - (k + 1)) → Bool) ↦
          p.2.2) ⁻¹' F).indicator (fun p ↦ ((bhsXStepMeasure S ξ p.2.1 p.1).map
            (fun x₀ ↦ prependSymbol (p.2.1, x₀) p.1)) E) := by
        ext p; by_cases hp : p.2.2 ∈ F <;> simp [Φ, hp]
      rw [hΦ_eq]
      exact h1.indicator (hF.preimage (measurable_snd.comp measurable_snd))
    have hm_trip : Measurable (fun s : HorizonBaseState M ↦
        (s.2.2.1, (s.2.1 ⟨k, hk⟩, horizonTailY M (k + 1) s.2.1))) :=
      (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (((measurable_pi_apply (⟨k, hk⟩ : Fin M)).comp (measurable_fst.comp measurable_snd)).prodMk
          ((Measurable.of_discrete (f := horizonTailY M (k + 1))).comp
            (measurable_fst.comp measurable_snd)))
    have hlint := lintegral_map (μ := coupledHorizonBase hrule μ₁ μ₂ M k) hΦ_meas hm_trip
    rw [hlaw_triple] at hlint
    change ∫⁻ s, Φ (s.2.2.1, s.2.1 ⟨k, hk⟩, horizonTailY M (k + 1) s.2.1)
        ∂(coupledHorizonBase hrule μ₁ μ₂ M k) = _
    rw [← hlint, lintegral_prod Φ hΦ_meas.aemeasurable]
    have hinner : ∀ w : ℕ → BHSAlphabet,
        ∫⁻ q : Bool × (Fin (M - (k + 1)) → Bool), Φ (w, q)
          ∂((ProbabilityTheory.bernoulliMeasure true false fairCoinParam).prod
            (bernoulliHomMeasure (Fin (M - (k + 1))) fairCoinParam)) =
        transferKernel g hg w E * bernoulliHomMeasure (Fin (M - (k + 1))) fairCoinParam F := by
      intro w
      have hm_q : Measurable (fun q : Bool × (Fin (M - (k + 1)) → Bool) ↦ Φ (w, q)) :=
        hΦ_meas.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod_symm _ hm_q.aemeasurable]
      have hconst_y : ∀ t : Fin (M - (k + 1)) → Bool,
          ∫⁻ y₀ : Bool, Φ (w, y₀, t)
            ∂(ProbabilityTheory.bernoulliMeasure true false fairCoinParam) =
          F.indicator (fun _ ↦ transferKernel g hg w E) t := by
        intro t
        by_cases ht : t ∈ F
        · simp only [Φ, Set.indicator_of_mem ht]
          rw [← bind_bhsXStepMeasure_eq_transferKernel hrule w,
            Measure.bind_apply hE Measurable.of_discrete.aemeasurable]
        · simp [Φ, ht]
      simp_rw [hconst_y]
      rw [lintegral_indicator hF, setLIntegral_const]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (Kernel.measurable_coe _ hE),
      Measure.prod_prod, Function.iterate_succ_apply']
    have hdual : ∫⁻ w, transferKernel g hg w E ∂ρ₁ = dualTransferOp g hg ρ₁ E := by
      rw [dualTransferOp_def, Measure.bind_apply hE (Kernel.measurable _).aemeasurable]
    rw [hdual]

private lemma ae_y1_consistent_coupledHorizonBase {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ) {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    (hμ₁ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₁)
    [IsProbabilityMeasure μ₂] (M k : ℕ) (hk : k ≤ M) :
    ∀ᵐ s ∂coupledHorizonBase hrule μ₁ μ₂ M k, ∀ d : ℕ,
      (s.2.2.1 d).1 = (if h : d < k then s.2.1 ⟨k - 1 - d, by omega⟩ else s.1 (d - k)) := by
  have := hμ₁.1
  let ν₁ := μ₁.map ((TauCeti.Probability.shift BHSAlphabet)^[M])
  let ν₂ := μ₂.map ((TauCeti.Probability.shift BHSAlphabet)^[M])
  have hν₁_prob := isProbabilityMeasure_map_shift_iterate μ₁ M
  have hν₂_prob := isProbabilityMeasure_map_shift_iterate μ₂ M
  induction k with
  | zero =>
    have := isMarkovKernel_bhsPastCondKernel ν₁
    have := isMarkovKernel_bhsPastCondKernel ν₂
    rw [coupledHorizonBase_zero hrule μ₁ μ₂ M]
    let Q₀ := (bernoulliHomMeasure ℕ fairCoinParam).prod
      (bernoulliHomMeasure (Fin M) fairCoinParam)
    let K₀ : Kernel ((ℕ → Bool) × (Fin M → Bool)) ((ℕ → BHSAlphabet) × (ℕ → BHSAlphabet)) :=
      (bhsPastCondKernel ν₁ ×ₖ bhsPastCondKernel ν₂).comap Prod.fst measurable_fst
    let proj1 : ((ℕ → Bool) × (Fin M → Bool)) × ((ℕ → BHSAlphabet) × (ℕ → BHSAlphabet)) →
        (ℕ → Bool) × (ℕ → BHSAlphabet) := fun p ↦ (p.1.1, p.2.1)
    have hm1 : Measurable proj1 :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
    have hpair1 : (Q₀ ⊗ₘ K₀).map proj1 = ν₁.map (fun w ↦ ((fun d ↦ (w d).1), w)) := by
      rw [← bhsPastCondKernel_comp_eq hrule hμ₁ M]
      ext T hT
      rw [Measure.map_apply hm1 hT, Measure.compProd_apply (hT.preimage hm1),
        Measure.compProd_apply hT]
      have hfib : ∀ q : (ℕ → Bool) × (Fin M → Bool),
          K₀ q (Prod.mk q ⁻¹' (proj1 ⁻¹' T)) = bhsPastCondKernel ν₁ q.1 (Prod.mk q.1 ⁻¹' T) := by
        intro q
        have hpre : Prod.mk q ⁻¹' (proj1 ⁻¹' T) = Prod.fst ⁻¹' (Prod.mk q.1 ⁻¹' T) := rfl
        rw [hpre, Kernel.comap_apply, Kernel.prod_apply,
          ← Measure.map_apply measurable_fst (measurable_prodMk_left hT)]
        change ((bhsPastCondKernel ν₁ q.1).prod (bhsPastCondKernel ν₂ q.1)).fst
          (Prod.mk q.1 ⁻¹' T) = _
        rw [Measure.fst_prod]
      simp_rw [hfib]
      dsimp only [Q₀]
      have hmeas_q : Measurable (fun q : (ℕ → Bool) × (Fin M → Bool) ↦
          bhsPastCondKernel ν₁ q.1 (Prod.mk q.1 ⁻¹' T)) :=
        ((bhsPastCondKernel ν₁).measurable_kernel_prodMk_left hT).comp measurable_fst
      rw [lintegral_prod _ hmeas_q.aemeasurable]
      refine lintegral_congr fun yp ↦ ?_
      dsimp only
      rw [lintegral_const, measure_univ, mul_one]
    have hae1 : ∀ᵐ p ∂(Q₀ ⊗ₘ K₀), p.1.1 = fun d ↦ (p.2.1 d).1 := by
      have hm_bw : Measurable (fun w : ℕ → BHSAlphabet ↦ ((fun d ↦ (w d).1), w)) :=
        measurable_pi_y_bhs.prodMk measurable_id
      have hm_snd_y :
          Measurable (fun q : (ℕ → Bool) × (ℕ → BHSAlphabet) ↦ fun d : ℕ ↦ (q.2 d).1) :=
        measurable_pi_y_bhs.comp measurable_snd
      have hae_ν : ∀ᵐ q ∂(ν₁.map (fun w ↦ ((fun d ↦ (w d).1), w))),
          q.1 = fun d ↦ (q.2 d).1 := by
        rw [ae_map_iff hm_bw.aemeasurable (measurableSet_eq_fun measurable_fst hm_snd_y)]
        exact ae_of_all _ fun _ ↦ rfl
      rw [← hpair1] at hae_ν
      exact ae_of_ae_map hm1.aemeasurable hae_ν
    have hmeas_zero : MeasurableSet {s : HorizonBaseState M | ∀ d : ℕ,
        (s.2.2.1 d).1 =
          (if h : d < 0 then s.2.1 ⟨0 - 1 - d, by omega⟩ else s.1 (d - 0))} := by
      simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun (d : ℕ) ↦
        measurableSet_eq_fun
          (measurable_fst.comp ((measurable_pi_apply d).comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd))))
          ((measurable_pi_apply d).comp measurable_fst)
    rw [ae_map_iff (measurable_horizonPair0 (M := M)).aemeasurable hmeas_zero]
    refine hae1.mono fun p h1 d ↦ ?_
    rw [dite_eq_right (Nat.not_lt_zero d), Nat.sub_zero]
    exact (congrFun h1 d).symm
  | succ k ih =>
    have := isProbabilityMeasure_coupledHorizonBase hrule (μ₁ := μ₁) (μ₂ := μ₂) M k
    have := isMarkovKernel_horizonStepKernel hrule M k
    have hae_k := ih (Nat.le_of_succ_le hk)
    dsimp only [coupledHorizonBase]
    have hae_fst' :
        ∀ᵐ s ∂((coupledHorizonBase hrule μ₁ μ₂ M k ⊗ₘ horizonStepKernel hrule M k).fst),
          ∀ d : ℕ,
            (s.2.2.1 d).1 = (if h : d < k then s.2.1 ⟨k - 1 - d, by omega⟩ else s.1 (d - k)) := by
      rw [Measure.fst_compProd]
      exact hae_k
    have hae_fst := ae_of_ae_map measurable_fst.aemeasurable hae_fst'
    have hmeas_post : MeasurableSet {s : HorizonBaseState M | ∀ d : ℕ,
        (s.2.2.1 d).1 =
          (if h : d < k + 1 then s.2.1 ⟨k + 1 - 1 - d, by omega⟩ else s.1 (d - (k + 1)))} := by
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun (d : ℕ) ↦ ?_
      by_cases hd : d < k + 1
      · have heq : {s : HorizonBaseState M | (s.2.2.1 d).1 =
            if h : d < k + 1 then s.2.1 ⟨k + 1 - 1 - d, by omega⟩ else s.1 (d - (k + 1))} =
            {s : HorizonBaseState M | (s.2.2.1 d).1 = s.2.1 ⟨k + 1 - 1 - d, by omega⟩} := by
          ext s; simp [hd]
        rw [heq]
        exact measurableSet_eq_fun
          (measurable_fst.comp ((measurable_pi_apply d).comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd))))
          ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
      · have heq : {s : HorizonBaseState M | (s.2.2.1 d).1 =
            if h : d < k + 1 then s.2.1 ⟨k + 1 - 1 - d, by omega⟩ else s.1 (d - (k + 1))} =
            {s : HorizonBaseState M | (s.2.2.1 d).1 = s.1 (d - (k + 1))} := by
          ext s; simp [hd]
        rw [heq]
        exact measurableSet_eq_fun
          (measurable_fst.comp ((measurable_pi_apply d).comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd))))
          ((measurable_pi_apply _).comp measurable_fst)
    rw [ae_map_iff (measurable_stepHorizonState M k).aemeasurable hmeas_post]
    refine hae_fst.mono fun p hp d ↦ ?_
    dsimp only [stepHorizonState]
    rw [dite_eq_left (Nat.lt_of_succ_le hk)]
    dsimp only
    cases d with
    | zero =>
      rw [dite_eq_left (Nat.zero_lt_succ k), prependSymbol_zero]
      dsimp only
      congr 1
    | succ d' =>
      have h1 := hp d'
      rw [prependSymbol_succ]
      by_cases hd' : d' < k
      · rw [dite_eq_left (Nat.succ_lt_succ hd')]
        rw [dite_eq_left hd'] at h1
        have hfin : (⟨k + 1 - 1 - (d' + 1), by omega⟩ : Fin M) =
            ⟨k - 1 - d', by omega⟩ := Fin.ext (by simp; omega)
        rw [hfin]
        exact h1
      · rw [dite_eq_right (by omega : ¬ d' + 1 < k + 1), Nat.succ_sub_succ_eq_sub]
        rw [dite_eq_right hd'] at h1
        exact h1

private lemma ae_y2_consistent_coupledHorizonBase {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ) {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    [IsProbabilityMeasure μ₁] (hμ₂ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₂)
    (M k : ℕ) (hk : k ≤ M) :
    ∀ᵐ s ∂coupledHorizonBase hrule μ₁ μ₂ M k, ∀ d : ℕ,
      (s.2.2.2 d).1 = (if h : d < k then s.2.1 ⟨k - 1 - d, by omega⟩ else s.1 (d - k)) := by
  have := hμ₂.1
  have hae := ae_y1_consistent_coupledHorizonBase hrule (μ₁ := μ₂) (μ₂ := μ₁) hμ₂ M k hk
  rw [← swap_coupledHorizonBase hrule M k] at hae
  exact ae_of_ae_map measurable_swapHorizonState.aemeasurable hae

private def shiftHorizonState {M : ℕ} (s : HorizonBaseState M) : HorizonBaseState M :=
  (s.1, s.2.1, TauCeti.Probability.shift BHSAlphabet s.2.2.1,
    TauCeti.Probability.shift BHSAlphabet s.2.2.2)

private lemma measurable_shiftHorizonState {M : ℕ} :
    Measurable (shiftHorizonState (M := M)) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((TauCeti.Probability.measurable_shift.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
      (TauCeti.Probability.measurable_shift.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

private lemma map_shiftHorizonState_coupledHorizonBase {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ) {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (M k : ℕ) (hk : k < M) :
    (coupledHorizonBase hrule μ₁ μ₂ M (k + 1)).map shiftHorizonState =
      coupledHorizonBase hrule μ₁ μ₂ M k := by
  have := isProbabilityMeasure_coupledHorizonBase hrule (μ₁ := μ₁) (μ₂ := μ₂) M k
  have := isMarkovKernel_horizonStepKernel hrule M k
  dsimp only [coupledHorizonBase]
  rw [Measure.map_map measurable_shiftHorizonState (measurable_stepHorizonState M k)]
  have hcomp : (shiftHorizonState (M := M) ∘
      fun p : HorizonBaseState M × (Bool × Bool) ↦ stepHorizonState M k p.1 p.2) = Prod.fst := by
    funext p
    simp [shiftHorizonState, stepHorizonState, hk, shift_prependSymbol]
  rw [hcomp]
  exact Measure.fst_compProd _ _

private lemma map_shiftHorizonState_iterate_coupledHorizonBase {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ) {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (M k : ℕ) (hk : k ≤ M) :
    (coupledHorizonBase hrule μ₁ μ₂ M M).map ((shiftHorizonState (M := M))^[M - k]) =
      coupledHorizonBase hrule μ₁ μ₂ M k := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
  have hr_eq : M - k = r := by omega
  rw [hr_eq]
  induction r generalizing k with
  | zero => simp [hr]
  | succ r ih =>
    have hk1 : k + 1 ≤ M := by omega
    have hM_k1 : M - (k + 1) = r := by omega
    have ih1 := ih (k + 1) hk1 (by omega) hM_k1
    rw [Function.iterate_succ',
      ← Measure.map_map measurable_shiftHorizonState (measurable_shiftHorizonState.iterate r),
      ih1, map_shiftHorizonState_coupledHorizonBase hrule M k (by omega)]

private lemma measurableSet_bhsXStepMeasure_imp {α : Type*} [MeasurableSpace α]
    {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ)
    {y : α → Bool} {w₁ w₂ : α → (ℕ → BHSAlphabet)}
    (hy : Measurable y) (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    {P : α → Prop} (hP : MeasurableSet {a : α | P a}) :
    MeasurableSet {a : α | bhsXStepMeasure S ξ (y a) (w₁ a) =
      bhsXStepMeasure S ξ (y a) (w₂ a) → P a} := by
  let f₁ : Bool → α → ℝ≥0∞ := fun u a ↦ bhsXStepMeasure S ξ (y a) (w₁ a) {u}
  let f₂ : Bool → α → ℝ≥0∞ := fun u a ↦ bhsXStepMeasure S ξ (y a) (w₂ a) {u}
  have hf₁ : ∀ u : Bool, Measurable (f₁ u) := fun u ↦
    (measurable_bhsXStepMeasure_singleton hrule u).comp (hy.prodMk hw₁)
  have hf₂ : ∀ u : Bool, Measurable (f₂ u) := fun u ↦
    (measurable_bhsXStepMeasure_singleton hrule u).comp (hy.prodMk hw₂)
  have heq : {a : α | bhsXStepMeasure S ξ (y a) (w₁ a) =
      bhsXStepMeasure S ξ (y a) (w₂ a) → P a} =
      (⋂ u : Bool, {a : α | f₁ u a = f₂ u a})ᶜ ∪ {a : α | P a} := by
    ext a
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_iInter, f₁, f₂]
    constructor
    · intro h
      by_cases heq_m : bhsXStepMeasure S ξ (y a) (w₁ a) = bhsXStepMeasure S ξ (y a) (w₂ a)
      · exact Or.inr (h heq_m)
      · exact Or.inl fun hall ↦ heq_m (Measure.ext_of_singleton hall)
    · rintro (hne | hPa) heq_m
      · exact False.elim (hne fun u ↦ by rw [heq_m])
      · exact hPa
  rw [heq]
  exact ((MeasurableSet.iInter fun u ↦ measurableSet_eq_fun (hf₁ u) (hf₂ u)).compl).union hP

private lemma ae_dobrushin_step_agreement {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (M k : ℕ) (hk : k < M) :
    ∀ᵐ s ∂coupledHorizonBase hrule μ₁ μ₂ M (k + 1),
      bhsXStepMeasure S ξ (s.2.1 ⟨k, hk⟩) (TauCeti.Probability.shift BHSAlphabet s.2.2.1) =
        bhsXStepMeasure S ξ (s.2.1 ⟨k, hk⟩) (TauCeti.Probability.shift BHSAlphabet s.2.2.2) →
      (s.2.2.1 0).2 = (s.2.2.2 0).2 := by
  have := isProbabilityMeasure_coupledHorizonBase hrule (μ₁ := μ₁) (μ₂ := μ₂) M k
  have := isMarkovKernel_horizonStepKernel hrule M k
  have hm_yk : Measurable (fun s : HorizonBaseState M ↦ s.2.1 ⟨k, hk⟩) :=
    (measurable_pi_apply (⟨k, hk⟩ : Fin M)).comp (measurable_fst.comp measurable_snd)
  have hm_w1 : Measurable (fun s : HorizonBaseState M ↦ s.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hm_w2 : Measurable (fun s : HorizonBaseState M ↦ s.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hcomp_ae :
      ∀ᵐ p ∂(coupledHorizonBase hrule μ₁ μ₂ M k ⊗ₘ horizonStepKernel hrule M k),
        bhsXStepMeasure S ξ (p.1.2.1 ⟨k, hk⟩) p.1.2.2.1 =
          bhsXStepMeasure S ξ (p.1.2.1 ⟨k, hk⟩) p.1.2.2.2 →
        p.2.1 = p.2.2 := by
    have hmeas_set : MeasurableSet {p : HorizonBaseState M × (Bool × Bool) |
        bhsXStepMeasure S ξ (p.1.2.1 ⟨k, hk⟩) p.1.2.2.1 =
          bhsXStepMeasure S ξ (p.1.2.1 ⟨k, hk⟩) p.1.2.2.2 → p.2.1 = p.2.2} :=
      measurableSet_bhsXStepMeasure_imp hrule (hm_yk.comp measurable_fst)
        (hm_w1.comp measurable_fst) (hm_w2.comp measurable_fst)
        (measurableSet_eq_fun
          (measurable_fst.comp (measurable_snd :
            Measurable (fun p : HorizonBaseState M × (Bool × Bool) ↦ p.2)))
          (measurable_snd.comp (measurable_snd :
            Measurable (fun p : HorizonBaseState M × (Bool × Bool) ↦ p.2))))
    rw [Measure.ae_compProd_iff hmeas_set]
    refine ae_of_all _ fun s ↦ ?_
    by_cases heq : bhsXStepMeasure S ξ (s.2.1 ⟨k, hk⟩) s.2.2.1 =
        bhsXStepMeasure S ξ (s.2.1 ⟨k, hk⟩) s.2.2.2
    · have hk_eq : horizonStepKernel hrule M k s =
          (bhsXStepMeasure S ξ (s.2.1 ⟨k, hk⟩) s.2.2.1).diagonalCoupling := by
        rw [horizonStepKernel, Kernel.comap_apply, dite_eq_left hk, dobrushinStepKernel_apply,
          heq, dobrushinCoupling_self]
      rw [hk_eq, ← (bhsXStepMeasure S ξ (s.2.1 ⟨k, hk⟩) s.2.2.1).measurePreserving_diagonal.map_eq]
      have hae_diag : ∀ᵐ bb ∂((bhsXStepMeasure S ξ (s.2.1 ⟨k, hk⟩) s.2.2.1).map
          fun x ↦ (x, x)), bb.1 = bb.2 := by
        rw [ae_map_iff Measurable.of_discrete.aemeasurable MeasurableSet.of_discrete]
        exact ae_of_all _ fun _ ↦ rfl
      exact hae_diag.mono fun _ h _ ↦ h
    · exact ae_of_all _ fun _ h ↦ absurd h heq
  dsimp only [coupledHorizonBase]
  have hm_sw1 : Measurable (fun s : HorizonBaseState M ↦
      TauCeti.Probability.shift BHSAlphabet s.2.2.1) :=
    TauCeti.Probability.measurable_shift.comp hm_w1
  have hm_sw2 : Measurable (fun s : HorizonBaseState M ↦
      TauCeti.Probability.shift BHSAlphabet s.2.2.2) :=
    TauCeti.Probability.measurable_shift.comp hm_w2
  have hm_x1 : Measurable (fun s : HorizonBaseState M ↦ (s.2.2.1 0).2) :=
    measurable_snd.comp ((measurable_pi_apply 0).comp hm_w1)
  have hm_x2 : Measurable (fun s : HorizonBaseState M ↦ (s.2.2.2 0).2) :=
    measurable_snd.comp ((measurable_pi_apply 0).comp hm_w2)
  have hmeas_post := measurableSet_bhsXStepMeasure_imp hrule hm_yk hm_sw1 hm_sw2
    (measurableSet_eq_fun hm_x1 hm_x2)
  rw [ae_map_iff (measurable_stepHorizonState M k).aemeasurable hmeas_post]
  refine hcomp_ae.mono fun p hp ↦ ?_
  simpa [stepHorizonState, hk, shift_prependSymbol] using hp

private def joinY (M : ℕ) (yp : ℕ → Bool) (ym : Fin M → Bool) (yf : ℕ → Bool) (j : ℤ) : Bool :=
  if h1 : j ≤ -(M : ℤ) then yp ((-(M : ℤ) - j).toNat)
  else if h2 : j ≤ 0 then ym ⟨(j + (M : ℤ) - 1).toNat, by omega⟩
  else yf (j - 1).toNat

private lemma joinY_eq_spliceY (M : ℕ) (yp : ℕ → Bool) (ym : Fin M → Bool) (yf : ℕ → Bool)
    (w : ℕ → BHSAlphabet)
    (hw : ∀ d : ℕ, (w d).1 = if h : d < M then ym ⟨M - 1 - d, by omega⟩ else yp (d - M)) :
    joinY M yp ym yf = spliceY w yf := by
  ext j
  by_cases hj1 : j ≤ -(M : ℤ)
  · let d : ℕ := (-j).toNat
    have hd : -(d : ℤ) = j := by omega
    have hd_ge : ¬ d < M := by omega
    have hidx : d - M = (-(M : ℤ) - j).toNat := by omega
    rw [joinY, dite_eq_left hj1, ← hidx]
    conv_rhs => rw [← hd, spliceY_neg_nat, hw d, dite_eq_right hd_ge]
  · by_cases hj2 : j ≤ 0
    · let d : ℕ := (-j).toNat
      have hd : -(d : ℤ) = j := by omega
      have hd_lt : d < M := by omega
      conv_rhs => rw [← hd, spliceY_neg_nat, hw d, dite_eq_left hd_lt]
      rw [joinY, dite_eq_right hj1, dite_eq_left hj2]
      congr 1; ext; dsimp only; omega
    · let m : ℕ := (j - 1).toNat
      have hm : (m : ℤ) + 1 = j := by omega
      rw [joinY, dite_eq_right hj1, dite_eq_right hj2]
      conv_rhs => rw [← hm, spliceY_succ]

private lemma measurable_joinY (M : ℕ) :
    Measurable (fun p : HorizonBaseState M × (ℕ → Bool) ↦ joinY M p.1.1 p.1.2.1 p.2) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hj1 : j ≤ -(M : ℤ)
  · simp only [joinY, dite_eq_left hj1]
    exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
  · by_cases hj2 : j ≤ 0
    · simp only [joinY, dite_eq_right hj1, dite_eq_left hj2]
      exact (measurable_pi_apply _).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
    · simp only [joinY, dite_eq_right hj1, dite_eq_right hj2]
      exact (measurable_pi_apply _).comp measurable_snd

/-- Deterministic finite-horizon `M`-step Dobrushin coupling of two BHS `g`-chains `μ₁, μ₂` on
`((ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet))`. -/
noncomputable def coupledHorizonLaw {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) (μ₁ μ₂ : Measure (ℕ → BHSAlphabet)) (M : ℕ) :
    Measure ((ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet)) :=
  ((coupledHorizonBase hrule μ₁ μ₂ M M).prod (bernoulliHomMeasure ℕ fairCoinParam)).map
    fun p ↦ (joinY M p.1.1 p.1.2.1 p.2, p.1.2.2.1, p.1.2.2.2)

/-- `coupledHorizonLaw hrule μ₁ μ₂ M` is a probability measure whenever `μ₁, μ₂` are probability
measures. -/
theorem isProbabilityMeasure_coupledHorizonLaw {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) (μ₁ μ₂ : Measure (ℕ → BHSAlphabet))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (M : ℕ) :
    IsProbabilityMeasure (coupledHorizonLaw hrule μ₁ μ₂ M) := by
  have := isProbabilityMeasure_coupledHorizonBase hrule (μ₁ := μ₁) (μ₂ := μ₂) M M
  have hm : Measurable (fun p : HorizonBaseState M × (ℕ → Bool) ↦
      (joinY M p.1.1 p.1.2.1 p.2, p.1.2.2.1, p.1.2.2.2)) :=
    (measurable_joinY M).prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst))
  exact isProbabilityMeasure_map_of_meas hm

private def swapLawState
    (t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet)) :
    (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) :=
  (t.1, t.2.2, t.2.1)

private lemma measurable_swapLawState : Measurable swapLawState :=
  measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk
    (measurable_fst.comp measurable_snd))

private lemma swap_coupledHorizonLaw {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (M : ℕ) :
    (coupledHorizonLaw hrule μ₁ μ₂ M).map swapLawState = coupledHorizonLaw hrule μ₂ μ₁ M := by
  have := isProbabilityMeasure_coupledHorizonBase hrule (μ₁ := μ₁) (μ₂ := μ₂) M M
  have := isProbabilityMeasure_coupledHorizonBase hrule (μ₁ := μ₂) (μ₂ := μ₁) M M
  have hm_map : Measurable (fun p : HorizonBaseState M × (ℕ → Bool) ↦
      (joinY M p.1.1 p.1.2.1 p.2, p.1.2.2.1, p.1.2.2.2)) :=
    (measurable_joinY M).prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst))
  rw [coupledHorizonLaw, coupledHorizonLaw, Measure.map_map measurable_swapLawState hm_map]
  have hcomp : swapLawState ∘ (fun p : HorizonBaseState M × (ℕ → Bool) ↦
      (joinY M p.1.1 p.1.2.1 p.2, p.1.2.2.1, p.1.2.2.2)) =
      (fun p : HorizonBaseState M × (ℕ → Bool) ↦
        (joinY M p.1.1 p.1.2.1 p.2, p.1.2.2.1, p.1.2.2.2)) ∘
        Prod.map swapHorizonState id := rfl
  rw [hcomp, ← Measure.map_map hm_map (measurable_swapHorizonState.prodMap measurable_id),
    ← Measure.map_prod_map (coupledHorizonBase hrule μ₁ μ₂ M M)
      (bernoulliHomMeasure ℕ fairCoinParam) measurable_swapHorizonState measurable_id,
    Measure.map_id, swap_coupledHorizonBase hrule M M]

/-- The two-sided `y`-marginal of `coupledHorizonLaw` is `bernoulliHomMeasure ℤ fairCoinParam`. -/
theorem map_y_coupledHorizonLaw {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) (μ₁ μ₂ : Measure (ℕ → BHSAlphabet))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (M : ℕ) :
    (coupledHorizonLaw hrule μ₁ μ₂ M).map Prod.fst = bernoulliHomMeasure ℤ fairCoinParam := by
  have := isProbabilityMeasure_coupledHorizonBase hrule (μ₁ := μ₁) (μ₂ := μ₂) M M
  have hm_map : Measurable (fun p : HorizonBaseState M × (ℕ → Bool) ↦
      (joinY M p.1.1 p.1.2.1 p.2, p.1.2.2.1, p.1.2.2.2)) :=
    (measurable_joinY M).prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst))
  rw [coupledHorizonLaw, Measure.map_map measurable_fst hm_map]
  let φ : ((ℕ → Bool) × (Fin M → Bool)) × (ℕ → Bool) → (ℤ → Bool) :=
    fun p ↦ joinY M p.1.1 p.1.2 p.2
  have hcomp_y : (Prod.fst ∘ fun p : HorizonBaseState M × (ℕ → Bool) ↦
      (joinY M p.1.1 p.1.2.1 p.2, p.1.2.2.1, p.1.2.2.2)) =
      φ ∘ Prod.map (fun s : HorizonBaseState M ↦ (s.1, s.2.1)) id := rfl
  have hm_φ : Measurable φ := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases hj1 : j ≤ -(M : ℤ)
    · simp only [φ, joinY, dite_eq_left hj1]
      exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
    · by_cases hj2 : j ≤ 0
      · simp only [φ, joinY, dite_eq_right hj1, dite_eq_left hj2]
        exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
      · simp only [φ, joinY, dite_eq_right hj1, dite_eq_right hj2]
        exact (measurable_pi_apply _).comp measurable_snd
  have hm_proj : Measurable (fun s : HorizonBaseState M ↦ (s.1, s.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  rw [hcomp_y, ← Measure.map_map hm_φ (hm_proj.prodMap measurable_id),
    ← Measure.map_prod_map (coupledHorizonBase hrule μ₁ μ₂ M M)
      (bernoulliHomMeasure ℕ fairCoinParam) hm_proj measurable_id,
    Measure.map_id, map_y_coupledHorizonBase hrule M M]
  let S₀ : Set ℤ := {j : ℤ | j ≤ 0}
  let S₁ : Set S₀ := {j : S₀ | j.1 ≤ -(M : ℤ)}
  let eR : ℕ ≃ (S₀ᶜ : Set ℤ) :=
    { toFun := fun m ↦ ⟨(m : ℤ) + 1, by simp only [S₀, mem_compl_iff, mem_ofPred_eq]; omega⟩
      invFun := fun j ↦ (j.1 - 1).toNat
      left_inv := fun m ↦ by simp
      right_inv := fun ⟨j, hj⟩ ↦ by
        refine Subtype.ext ?_
        have hj' : ¬ j ≤ 0 := by simpa [S₀] using hj
        change ((j - 1).toNat : ℤ) + 1 = j
        omega }
  let eL : ℕ ≃ S₁ :=
    { toFun := fun d ↦ ⟨⟨-(M : ℤ) - (d : ℤ), by change -(M : ℤ) - (d : ℤ) ≤ 0; omega⟩,
        by change -(M : ℤ) - (d : ℤ) ≤ -(M : ℤ); omega⟩
      invFun := fun j ↦ (-(M : ℤ) - j.1.1).toNat
      left_inv := fun d ↦ by simp
      right_inv := fun ⟨⟨j, hj0⟩, hj1⟩ ↦ by
        refine Subtype.ext (Subtype.ext ?_)
        have hj1' : j ≤ -(M : ℤ) := hj1
        change -(M : ℤ) - ((-(M : ℤ) - j).toNat : ℤ) = j
        omega }
  let eM : Fin M ≃ (S₁ᶜ : Set S₀) :=
    { toFun := fun k ↦
        ⟨⟨-(M : ℤ) + 1 + (k.1 : ℤ), by change -(M : ℤ) + 1 + (k.1 : ℤ) ≤ 0; omega⟩,
          by simp only [S₁, mem_compl_iff, mem_ofPred_eq]; omega⟩
      invFun := fun j ↦ ⟨(j.1.1 + (M : ℤ) - 1).toNat, by
        have h0 : j.1.1 ≤ 0 := j.1.2
        have h1 : ¬ j.1.1 ≤ -(M : ℤ) := j.2
        omega⟩
      left_inv := fun ⟨k, hk⟩ ↦ by ext; simp; omega
      right_inv := fun ⟨⟨j, hj0⟩, hj1⟩ ↦ by
        refine Subtype.ext (Subtype.ext ?_)
        have hj0' : j ≤ 0 := hj0
        have hj1' : ¬ j ≤ -(M : ℤ) := hj1
        change -(M : ℤ) + 1 + ((j + (M : ℤ) - 1).toNat : ℤ) = j
        omega }
  let ψ : ((ℕ → Bool) × (Fin M → Bool)) → (S₀ → Bool) :=
    (splitSetMeasurableEquiv S₁).symm ∘
      Prod.map (MeasurableEquiv.piCongrLeft (fun _ : S₁ ↦ Bool) eL)
        (MeasurableEquiv.piCongrLeft (fun _ : (S₁ᶜ : Set S₀) ↦ Bool) eM)
  have hcomp_φ : φ = (splitSetMeasurableEquiv S₀).symm ∘
      Prod.map ψ (MeasurableEquiv.piCongrLeft (fun _ : (S₀ᶜ : Set ℤ) ↦ Bool) eR) := by
    funext ⟨⟨yp, ym⟩, yf⟩ j
    by_cases hj0 : j ∈ S₀
    · rw [Function.comp_apply, splitSetMeasurableEquiv_symm_apply_of_mem S₀ _ hj0]
      simp only [Prod.map_apply, ψ, Function.comp_apply]
      have hj0' : j ≤ 0 := hj0
      by_cases hj1 : (⟨j, hj0⟩ : S₀) ∈ S₁
      · rw [splitSetMeasurableEquiv_symm_apply_of_mem S₁ _ hj1]
        dsimp only
        rw [piCongrLeft_bool_apply]
        have hj1' : j ≤ -(M : ℤ) := hj1
        simp only [φ, joinY, dite_eq_left hj1', eL, Equiv.coe_fn_symm_mk]
      · rw [splitSetMeasurableEquiv_symm_apply_of_notMem S₁ _ hj1]
        dsimp only
        rw [piCongrLeft_bool_apply]
        have hj1' : ¬ j ≤ -(M : ℤ) := hj1
        simp only [φ, joinY, dite_eq_right hj1', dite_eq_left hj0', eM, Equiv.coe_fn_symm_mk]
    · rw [Function.comp_apply, splitSetMeasurableEquiv_symm_apply_of_notMem S₀ _ hj0,
        Prod.map_apply]
      dsimp only
      rw [piCongrLeft_bool_apply]
      have hj0' : ¬ j ≤ 0 := hj0
      have hj1' : ¬ j ≤ -(M : ℤ) := fun h ↦ hj0' (h.trans (by omega))
      simp only [φ, joinY, dite_eq_right hj1', dite_eq_right hj0', eR, Equiv.coe_fn_symm_mk]
  have hm_ψ : Measurable ψ := (splitSetMeasurableEquiv S₁).symm.measurable.comp
    ((MeasurableEquiv.measurable _).prodMap (MeasurableEquiv.measurable _))
  have hψ_law : ((bernoulliHomMeasure ℕ fairCoinParam).prod
      (bernoulliHomMeasure (Fin M) fairCoinParam)).map ψ =
      bernoulliProdMeasure (fun _ : S₀ ↦ fairCoinParam) := by
    rw [← Measure.map_map (splitSetMeasurableEquiv S₁).symm.measurable
        ((MeasurableEquiv.measurable _).prodMap (MeasurableEquiv.measurable _)),
      ← Measure.map_prod_map (bernoulliHomMeasure ℕ fairCoinParam)
        (bernoulliHomMeasure (Fin M) fairCoinParam)
        (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _),
      bernoulliHomMeasure_def, bernoulliHomMeasure_def,
      map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ fairCoinParam) eL,
      map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ fairCoinParam) eM,
      (measurePreserving_splitSetMeasurableEquiv (fun _ ↦ fairCoinParam) S₁).symm.map_eq]
  rw [hcomp_φ, ← Measure.map_map (splitSetMeasurableEquiv S₀).symm.measurable
      (hm_ψ.prodMap (MeasurableEquiv.measurable _)),
    ← Measure.map_prod_map _ (bernoulliHomMeasure ℕ fairCoinParam) hm_ψ
      (MeasurableEquiv.measurable _),
    hψ_law, bernoulliHomMeasure_def,
    map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ fairCoinParam) eR,
    (measurePreserving_splitSetMeasurableEquiv (fun _ ↦ fairCoinParam) S₀).symm.map_eq,
    ← bernoulliHomMeasure_def]

/-- Marginal law of `w₁` under `coupledHorizonLaw hrule μ₁ μ₂ M` equals `μ₁`. -/
theorem map_w1_coupledHorizonLaw {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    (hμ₁ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₁)
    [IsProbabilityMeasure μ₂] (M : ℕ) :
    (coupledHorizonLaw hrule μ₁ μ₂ M).map (fun t ↦ t.2.1) = μ₁ := by
  have := hμ₁.1
  have := isProbabilityMeasure_coupledHorizonBase hrule (μ₁ := μ₁) (μ₂ := μ₂) M M
  have hm_map : Measurable (fun p : HorizonBaseState M × (ℕ → Bool) ↦
      (joinY M p.1.1 p.1.2.1 p.2, p.1.2.2.1, p.1.2.2.2)) :=
    (measurable_joinY M).prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hm_w1 : Measurable (fun t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) ↦ t.2.1) :=
    measurable_fst.comp measurable_snd
  rw [coupledHorizonLaw, Measure.map_map hm_w1 hm_map]
  have hcomp : (fun t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) ↦ t.2.1) ∘
      (fun p : HorizonBaseState M × (ℕ → Bool) ↦
        (joinY M p.1.1 p.1.2.1 p.2, p.1.2.2.1, p.1.2.2.2)) =
      (Prod.fst ∘
        (fun s : HorizonBaseState M ↦ (s.2.2.1, horizonTailY M M s.2.1))) ∘ Prod.fst := rfl
  have hm_wt : Measurable (fun s : HorizonBaseState M ↦ (s.2.2.1, horizonTailY M M s.2.1)) :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      ((Measurable.of_discrete (f := horizonTailY M M)).comp (measurable_fst.comp measurable_snd))
  rw [hcomp, ← Measure.map_map (measurable_fst.comp hm_wt) measurable_fst]
  change Measure.map (Prod.fst ∘ (fun s : HorizonBaseState M ↦ (s.2.2.1, horizonTailY M M s.2.1)))
      (((coupledHorizonBase hrule μ₁ μ₂ M M).prod (bernoulliHomMeasure ℕ fairCoinParam)).fst) = μ₁
  rw [Measure.fst_prod, ← Measure.map_map measurable_fst hm_wt,
    map_w1_tailY_coupledHorizonBase hrule hμ₁ M M le_rfl]
  change (((dualTransferOp (bhsTransitionFun S ξ) hrule.isDoeblinFunction)^[M]
      (μ₁.map ((TauCeti.Probability.shift BHSAlphabet)^[M]))).prod
        (bernoulliHomMeasure (Fin (M - M)) fairCoinParam)).fst = μ₁
  rw [Measure.fst_prod]
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · exact (hμ₁.2 M (Nat.pos_of_ne_zero hM)).2

/-- Marginal law of `w₂` under `coupledHorizonLaw hrule μ₁ μ₂ M` equals `μ₂`. -/
theorem map_w2_coupledHorizonLaw {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    [IsProbabilityMeasure μ₁] (hμ₂ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₂)
    (M : ℕ) :
    (coupledHorizonLaw hrule μ₁ μ₂ M).map (fun t ↦ t.2.2) = μ₂ := by
  have := hμ₂.1
  have hm1 : Measurable (fun t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) ↦ t.2.1) :=
    measurable_fst.comp measurable_snd
  have heq : (fun t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) ↦ t.2.2) =
      (fun t ↦ t.2.1) ∘ swapLawState := rfl
  rw [heq, ← Measure.map_map hm1 measurable_swapLawState, swap_coupledHorizonLaw hrule M]
  exact map_w1_coupledHorizonLaw hrule hμ₂ M

/-- Joint law of `(w₁, y)` under `coupledHorizonLaw hrule μ₁ μ₂ M` matches `twoSidedGChainLaw`
for `μ₁`. -/
theorem map_w1_y_coupledHorizonLaw {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    (hμ₁ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₁)
    [IsProbabilityMeasure μ₂] (M : ℕ) :
    (coupledHorizonLaw hrule μ₁ μ₂ M).map (fun t ↦ (t.2.1, t.1)) =
      (twoSidedGChainLaw (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₁).map
        (fun z ↦ (twoSidedBackwardProj z, fun j ↦ (z j).1)) := by
  have := hμ₁.1
  have := isProbabilityMeasure_coupledHorizonBase hrule (μ₁ := μ₁) (μ₂ := μ₂) M M
  have hm_map : Measurable (fun p : HorizonBaseState M × (ℕ → Bool) ↦
      (joinY M p.1.1 p.1.2.1 p.2, p.1.2.2.1, p.1.2.2.2)) :=
    (measurable_joinY M).prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hm_proj : Measurable (fun t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) ↦
      (t.2.1, t.1)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  rw [twoSidedGChainLaw_map_backward_and_y hrule μ₁, coupledHorizonLaw,
    Measure.map_map hm_proj hm_map]
  have hae_base := ae_y1_consistent_coupledHorizonBase hrule (μ₂ := μ₂) hμ₁ M M le_rfl
  have hae_prod :
      ∀ᵐ p ∂((coupledHorizonBase hrule μ₁ μ₂ M M).prod (bernoulliHomMeasure ℕ fairCoinParam)),
        (p.1.2.2.1, joinY M p.1.1 p.1.2.1 p.2) = (p.1.2.2.1, spliceY p.1.2.2.1 p.2) :=
    (ae_fst_prod hae_base).mono fun p hp ↦
      Prod.ext rfl (joinY_eq_spliceY M p.1.1 p.1.2.1 p.2 p.1.2.2.1 hp)
  have hcomp1 : (fun t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) ↦ (t.2.1, t.1)) ∘
      (fun p : HorizonBaseState M × (ℕ → Bool) ↦
        (joinY M p.1.1 p.1.2.1 p.2, p.1.2.2.1, p.1.2.2.2)) =
      fun p : HorizonBaseState M × (ℕ → Bool) ↦ (p.1.2.2.1, joinY M p.1.1 p.1.2.1 p.2) := rfl
  rw [hcomp1, Measure.map_congr hae_prod]
  have hcomp2 :
      (fun p : HorizonBaseState M × (ℕ → Bool) ↦ (p.1.2.2.1, spliceY p.1.2.2.1 p.2)) =
      (fun q : (ℕ → BHSAlphabet) × (ℕ → Bool) ↦ (q.1, spliceY q.1 q.2)) ∘
        Prod.map (fun s : HorizonBaseState M ↦ s.2.2.1) id := rfl
  have hm_w1s : Measurable (fun s : HorizonBaseState M ↦ s.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hm_wt : Measurable (fun s : HorizonBaseState M ↦ (s.2.2.1, horizonTailY M M s.2.1)) :=
    hm_w1s.prodMk ((Measurable.of_discrete (f := horizonTailY M M)).comp
      (measurable_fst.comp measurable_snd))
  have hw1_law : (coupledHorizonBase hrule μ₁ μ₂ M M).map (fun s ↦ s.2.2.1) = μ₁ := by
    have hcomp_wt : (fun s : HorizonBaseState M ↦ s.2.2.1) =
        Prod.fst ∘ (fun s ↦ (s.2.2.1, horizonTailY M M s.2.1)) := rfl
    rw [hcomp_wt, ← Measure.map_map measurable_fst hm_wt,
      map_w1_tailY_coupledHorizonBase hrule hμ₁ M M le_rfl]
    change (((dualTransferOp (bhsTransitionFun S ξ) hrule.isDoeblinFunction)^[M]
        (μ₁.map ((TauCeti.Probability.shift BHSAlphabet)^[M]))).prod
          (bernoulliHomMeasure (Fin (M - M)) fairCoinParam)).fst = μ₁
    rw [Measure.fst_prod]
    rcases eq_or_ne M 0 with rfl | hM
    · simp
    · exact (hμ₁.2 M (Nat.pos_of_ne_zero hM)).2
  rw [hcomp2, ← Measure.map_map (measurable_fst.prodMk measurable_spliceY)
      (hm_w1s.prodMap measurable_id),
    ← Measure.map_prod_map (coupledHorizonBase hrule μ₁ μ₂ M M)
      (bernoulliHomMeasure ℕ fairCoinParam) hm_w1s measurable_id,
    Measure.map_id, hw1_law]

/-- Joint law of `(w₂, y)` under `coupledHorizonLaw hrule μ₁ μ₂ M` matches `twoSidedGChainLaw`
for `μ₂`. -/
theorem map_w2_y_coupledHorizonLaw {S : (ℕ → Bool) → Finset ℕ} {ξ : (ℕ → Bool) → ℝ}
    (hrule : IsBHSRule S ξ) {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    [IsProbabilityMeasure μ₁] (hμ₂ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₂)
    (M : ℕ) :
    (coupledHorizonLaw hrule μ₁ μ₂ M).map (fun t ↦ (t.2.2, t.1)) =
      (twoSidedGChainLaw (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₂).map
        (fun z ↦ (twoSidedBackwardProj z, fun j ↦ (z j).1)) := by
  have := hμ₂.1
  have hm1 : Measurable (fun t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) ↦
      (t.2.1, t.1)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  have heq : (fun t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) ↦ (t.2.2, t.1)) =
      (fun t ↦ (t.2.1, t.1)) ∘ swapLawState := rfl
  rw [heq, ← Measure.map_map hm1 measurable_swapLawState, swap_coupledHorizonLaw hrule M]
  exact map_w1_y_coupledHorizonLaw hrule hμ₂ M

private lemma ae_horizonCore {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ) {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    (hμ₁ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₁)
    (hμ₂ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₂) (M : ℕ) :
    ∀ᵐ t ∂coupledHorizonLaw hrule μ₁ μ₂ M,
      (∀ d : ℕ, (t.2.1 d).1 = t.1 (-(d : ℤ)) ∧ (t.2.2 d).1 = t.1 (-(d : ℤ))) ∧
      ∀ k : ℕ, (hk : k < M) →
        bhsXStepMeasure S ξ (t.1 (-((M - 1 - k : ℕ) : ℤ)))
            ((TauCeti.Probability.shift BHSAlphabet)^[M - k] t.2.1) =
          bhsXStepMeasure S ξ (t.1 (-((M - 1 - k : ℕ) : ℤ)))
            ((TauCeti.Probability.shift BHSAlphabet)^[M - k] t.2.2) →
        (t.2.1 (M - 1 - k)).2 = (t.2.2 (M - 1 - k)).2 := by
  have := hμ₁.1
  have := hμ₂.1
  have := isProbabilityMeasure_coupledHorizonBase hrule (μ₁ := μ₁) (μ₂ := μ₂) M M
  let Q : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) → Prop := fun t ↦
    (∀ d : ℕ, (t.2.1 d).1 = t.1 (-(d : ℤ)) ∧ (t.2.2 d).1 = t.1 (-(d : ℤ))) ∧
    ∀ k : ℕ, (hk : k < M) →
      bhsXStepMeasure S ξ (t.1 (-((M - 1 - k : ℕ) : ℤ)))
          ((TauCeti.Probability.shift BHSAlphabet)^[M - k] t.2.1) =
        bhsXStepMeasure S ξ (t.1 (-((M - 1 - k : ℕ) : ℤ)))
          ((TauCeti.Probability.shift BHSAlphabet)^[M - k] t.2.2) →
      (t.2.1 (M - 1 - k)).2 = (t.2.2 (M - 1 - k)).2
  have hQ_meas : MeasurableSet {t | Q t} := by
    have h1_eq : {t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) |
        ∀ d : ℕ, (t.2.1 d).1 = t.1 (-(d : ℤ)) ∧ (t.2.2 d).1 = t.1 (-(d : ℤ))} =
        ⋂ d : ℕ, ({t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) |
            (t.2.1 d).1 = t.1 (-(d : ℤ))} ∩
          {t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) |
            (t.2.2 d).1 = t.1 (-(d : ℤ))}) := by
      ext t; simp
    have h1 : MeasurableSet {t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) |
        ∀ d : ℕ, (t.2.1 d).1 = t.1 (-(d : ℤ)) ∧ (t.2.2 d).1 = t.1 (-(d : ℤ))} := by
      rw [h1_eq]
      exact MeasurableSet.iInter fun (d : ℕ) ↦
        (measurableSet_eq_fun
          (measurable_fst.comp ((measurable_pi_apply d).comp (measurable_fst.comp measurable_snd)))
          ((measurable_pi_apply (-(d : ℤ))).comp measurable_fst)).inter
        (measurableSet_eq_fun
          (measurable_fst.comp ((measurable_pi_apply d).comp (measurable_snd.comp measurable_snd)))
          ((measurable_pi_apply (-(d : ℤ))).comp measurable_fst))
    have h2 : MeasurableSet {t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) |
        ∀ k : ℕ, k < M →
          bhsXStepMeasure S ξ (t.1 (-((M - 1 - k : ℕ) : ℤ)))
              ((TauCeti.Probability.shift BHSAlphabet)^[M - k] t.2.1) =
            bhsXStepMeasure S ξ (t.1 (-((M - 1 - k : ℕ) : ℤ)))
              ((TauCeti.Probability.shift BHSAlphabet)^[M - k] t.2.2) →
          (t.2.1 (M - 1 - k)).2 = (t.2.2 (M - 1 - k)).2} := by
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun (k : ℕ) ↦ ?_
      by_cases hk : k < M
      · have heq : {t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) |
            k < M → bhsXStepMeasure S ξ (t.1 (-((M - 1 - k : ℕ) : ℤ)))
                ((TauCeti.Probability.shift BHSAlphabet)^[M - k] t.2.1) =
              bhsXStepMeasure S ξ (t.1 (-((M - 1 - k : ℕ) : ℤ)))
                ((TauCeti.Probability.shift BHSAlphabet)^[M - k] t.2.2) →
              (t.2.1 (M - 1 - k)).2 = (t.2.2 (M - 1 - k)).2} =
            {t | bhsXStepMeasure S ξ (t.1 (-((M - 1 - k : ℕ) : ℤ)))
                ((TauCeti.Probability.shift BHSAlphabet)^[M - k] t.2.1) =
              bhsXStepMeasure S ξ (t.1 (-((M - 1 - k : ℕ) : ℤ)))
                ((TauCeti.Probability.shift BHSAlphabet)^[M - k] t.2.2) →
              (t.2.1 (M - 1 - k)).2 = (t.2.2 (M - 1 - k)).2} := by
          ext t; simp [hk]
        rw [heq]
        exact measurableSet_bhsXStepMeasure_imp hrule
          ((measurable_pi_apply (-((M - 1 - k : ℕ) : ℤ))).comp measurable_fst)
          ((TauCeti.Probability.measurable_shift.iterate (M - k)).comp
            (measurable_fst.comp measurable_snd))
          ((TauCeti.Probability.measurable_shift.iterate (M - k)).comp
            (measurable_snd.comp measurable_snd))
          (measurableSet_eq_fun
            (measurable_snd.comp ((measurable_pi_apply (M - 1 - k)).comp
              (measurable_fst.comp measurable_snd)))
            (measurable_snd.comp ((measurable_pi_apply (M - 1 - k)).comp
              (measurable_snd.comp measurable_snd))))
      · have heq : {t : (ℤ → Bool) × (ℕ → BHSAlphabet) × (ℕ → BHSAlphabet) |
            k < M → bhsXStepMeasure S ξ (t.1 (-((M - 1 - k : ℕ) : ℤ)))
                ((TauCeti.Probability.shift BHSAlphabet)^[M - k] t.2.1) =
              bhsXStepMeasure S ξ (t.1 (-((M - 1 - k : ℕ) : ℤ)))
                ((TauCeti.Probability.shift BHSAlphabet)^[M - k] t.2.2) →
              (t.2.1 (M - 1 - k)).2 = (t.2.2 (M - 1 - k)).2} = Set.univ := by
          ext t; simp [hk]
        rw [heq]; exact MeasurableSet.univ
    exact h1.inter h2
  have hae_y1 := ae_y1_consistent_coupledHorizonBase hrule (μ₂ := μ₂) hμ₁ M M le_rfl
  have hae_y2 := ae_y2_consistent_coupledHorizonBase hrule (μ₁ := μ₁) hμ₂ M M le_rfl
  have hae_steps : ∀ k : ℕ, (hk : k < M) →
      ∀ᵐ s ∂coupledHorizonBase hrule μ₁ μ₂ M M,
        bhsXStepMeasure S ξ (s.2.1 ⟨k, hk⟩)
            ((TauCeti.Probability.shift BHSAlphabet)^[M - k] s.2.2.1) =
          bhsXStepMeasure S ξ (s.2.1 ⟨k, hk⟩)
            ((TauCeti.Probability.shift BHSAlphabet)^[M - k] s.2.2.2) →
        (s.2.2.1 (M - 1 - k)).2 = (s.2.2.2 (M - 1 - k)).2 := by
    intro k hk
    have hae_k := ae_dobrushin_step_agreement hrule (μ₁ := μ₁) (μ₂ := μ₂) M k hk
    rw [← map_shiftHorizonState_iterate_coupledHorizonBase hrule M (k + 1) hk] at hae_k
    have hae_lift := ae_of_ae_map (measurable_shiftHorizonState.iterate (M - (k + 1))).aemeasurable
      hae_k
    refine hae_lift.mono fun s hs hstep ↦ ?_
    have hshift_eq : ∀ w : ℕ → BHSAlphabet,
        TauCeti.Probability.shift BHSAlphabet
          ((TauCeti.Probability.shift BHSAlphabet)^[M - (k + 1)] w) =
          (TauCeti.Probability.shift BHSAlphabet)^[M - k] w := fun w ↦ by
      have hmk : M - k = (M - (k + 1)) + 1 := by omega
      rw [hmk, Function.iterate_succ_apply']
    have hyk : ∀ r (s' : HorizonBaseState M),
        ((shiftHorizonState^[r]) s').2.1 = s'.2.1 := fun r ↦ by
      induction r with
      | zero => intro _; rfl
      | succ r ih => intro s'; rw [Function.iterate_succ_apply']; exact ih s'
    have hw1 : ∀ r (s' : HorizonBaseState M),
        ((shiftHorizonState^[r]) s').2.2.1 =
          (TauCeti.Probability.shift BHSAlphabet)^[r] s'.2.2.1 := fun r ↦ by
      induction r with
      | zero => intro _; rfl
      | succ r ih =>
        intro s'
        rw [Function.iterate_succ_apply']
        change TauCeti.Probability.shift BHSAlphabet ((shiftHorizonState^[r] s').2.2.1) = _
        rw [ih]
        exact (Function.iterate_succ_apply' (TauCeti.Probability.shift BHSAlphabet) r _).symm
    have hw2 : ∀ r (s' : HorizonBaseState M),
        ((shiftHorizonState^[r]) s').2.2.2 =
          (TauCeti.Probability.shift BHSAlphabet)^[r] s'.2.2.2 := fun r ↦ by
      induction r with
      | zero => intro _; rfl
      | succ r ih =>
        intro s'
        rw [Function.iterate_succ_apply']
        change TauCeti.Probability.shift BHSAlphabet ((shiftHorizonState^[r] s').2.2.2) = _
        rw [ih]
        exact (Function.iterate_succ_apply' (TauCeti.Probability.shift BHSAlphabet) r _).symm
    rw [hyk, hw1, hw2, hshift_eq, hshift_eq] at hs
    have hs' := hs hstep
    simp only [shift_iterate_apply, zero_add] at hs'
    have hidx : M - (k + 1) = M - 1 - k := by omega
    rwa [hidx] at hs'
  have hae_base_all :
      ∀ᵐ s ∂coupledHorizonBase hrule μ₁ μ₂ M M,
        (∀ d : ℕ, (s.2.2.1 d).1 =
          (if h : d < M then s.2.1 ⟨M - 1 - d, by omega⟩ else s.1 (d - M))) ∧
        (∀ d : ℕ, (s.2.2.2 d).1 =
          (if h : d < M then s.2.1 ⟨M - 1 - d, by omega⟩ else s.1 (d - M))) ∧
        (∀ k : ℕ, (hk : k < M) →
          bhsXStepMeasure S ξ (s.2.1 ⟨k, hk⟩)
              ((TauCeti.Probability.shift BHSAlphabet)^[M - k] s.2.2.1) =
            bhsXStepMeasure S ξ (s.2.1 ⟨k, hk⟩)
              ((TauCeti.Probability.shift BHSAlphabet)^[M - k] s.2.2.2) →
          (s.2.2.1 (M - 1 - k)).2 = (s.2.2.2 (M - 1 - k)).2) := by
    have hae_fin : ∀ᵐ s ∂coupledHorizonBase hrule μ₁ μ₂ M M,
        ∀ k : ℕ, (hk : k < M) →
          bhsXStepMeasure S ξ (s.2.1 ⟨k, hk⟩)
              ((TauCeti.Probability.shift BHSAlphabet)^[M - k] s.2.2.1) =
            bhsXStepMeasure S ξ (s.2.1 ⟨k, hk⟩)
              ((TauCeti.Probability.shift BHSAlphabet)^[M - k] s.2.2.2) →
          (s.2.2.1 (M - 1 - k)).2 = (s.2.2.2 (M - 1 - k)).2 := by
      rw [ae_all_iff]
      intro k
      by_cases hk : k < M
      · exact (hae_steps k hk).mono fun s hs _ ↦ hs
      · exact ae_of_all _ fun s h ↦ absurd h hk
    exact (hae_y1.and (hae_y2.and hae_fin))
  have hm_map : Measurable (fun p : HorizonBaseState M × (ℕ → Bool) ↦
      (joinY M p.1.1 p.1.2.1 p.2, p.1.2.2.1, p.1.2.2.2)) :=
    (measurable_joinY M).prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst))
  change ∀ᵐ t ∂coupledHorizonLaw hrule μ₁ μ₂ M, Q t
  rw [coupledHorizonLaw, ae_map_iff hm_map.aemeasurable hQ_meas]
  refine (ae_fst_prod hae_base_all).mono fun ⟨s, yf⟩ ⟨hy1, hy2, hst⟩ ↦ ?_
  dsimp only [Q] at hy1 hy2 hst ⊢
  refine ⟨fun d ↦ ?_, fun k hk ↦ ?_⟩
  · have hj_eq : joinY M s.1 s.2.1 yf (-(d : ℤ)) =
        if h : d < M then s.2.1 ⟨M - 1 - d, by omega⟩ else s.1 (d - M) := by
      rw [joinY_eq_spliceY M s.1 s.2.1 yf s.2.2.1 hy1, spliceY_neg_nat, hy1 d]
    rw [hj_eq]
    exact ⟨hy1 d, hy2 d⟩
  · have hj_site : joinY M s.1 s.2.1 yf (-((M - 1 - k : ℕ) : ℤ)) = s.2.1 ⟨k, hk⟩ := by
      rw [joinY_eq_spliceY M s.1 s.2.1 yf s.2.2.1 hy1, spliceY_neg_nat, hy1 (M - 1 - k)]
      have hfin : (⟨M - 1 - (M - 1 - k), by omega⟩ : Fin M) = ⟨k, hk⟩ :=
        Fin.ext (by simp; omega)
      rw [dite_eq_left (by omega : M - 1 - k < M), hfin]
    rw [hj_site]
    exact hst k hk

/-- Under `coupledHorizonLaw hrule μ₁ μ₂ M`, both backward sequences `w₁, w₂` have their
`y`-coordinates synchronized almost surely with `t.1 (-(d : ℤ))`. -/
theorem ae_y_eq_backward_coupledHorizonLaw {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ) {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    (hμ₁ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₁)
    (hμ₂ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₂) (M : ℕ) :
    ∀ᵐ t ∂coupledHorizonLaw hrule μ₁ μ₂ M,
      ∀ d : ℕ, (t.2.1 d).1 = t.1 (-(d : ℤ)) ∧ (t.2.2 d).1 = t.1 (-(d : ℤ)) :=
  (ae_horizonCore hrule hμ₁ hμ₂ M).mono fun _ h ↦ h.1

/-- Under `coupledHorizonLaw hrule μ₁ μ₂ M`, equal `majoritySign` on `bhsDependencySet S y j`
forces causal step agreement `xOfBackward w₁ j = xOfBackward w₂ j` almost surely on
`j ∈ (-M, 0]`. -/
theorem ae_causal_agreement_coupledHorizonLaw {S : (ℕ → Bool) → Finset ℕ}
    {ξ : (ℕ → Bool) → ℝ} (hrule : IsBHSRule S ξ) {μ₁ μ₂ : Measure (ℕ → BHSAlphabet)}
    (hμ₁ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₁)
    (hμ₂ : isGChain (bhsTransitionFun S ξ) hrule.isDoeblinFunction μ₂) (M : ℕ) :
    ∀ᵐ t ∂coupledHorizonLaw hrule μ₁ μ₂ M,
      ∀ j : ℤ, -(M : ℤ) < j → j ≤ 0 →
        majoritySign (xOfBackward t.2.1) (bhsDependencySet S t.1 j) =
          majoritySign (xOfBackward t.2.2) (bhsDependencySet S t.1 j) →
        xOfBackward t.2.1 j = xOfBackward t.2.2 j := by
  refine (ae_horizonCore hrule hμ₁ hμ₂ M).mono fun ⟨y, w₁, w₂⟩ ⟨hy_all, hsteps⟩ j hjM hj0 hmaj ↦ ?_
  let d : ℕ := (-j).toNat
  have hd_eq : -(d : ℤ) = j := by omega
  have hd_lt : d < M := by omega
  let k : ℕ := M - 1 - d
  have hk_lt : k < M := by omega
  have hM1k : M - 1 - k = d := by omega
  have hMk : M - k = d + 1 := by omega
  let w₁' := (TauCeti.Probability.shift BHSAlphabet)^[M - k] w₁
  let w₂' := (TauCeti.Probability.shift BHSAlphabet)^[M - k] w₂
  have hy1' : ∀ m : ℕ, (w₁' m).1 = y (j - 1 - (m : ℤ)) := fun m ↦ by
    have hidx : -((m + (M - k) : ℕ) : ℤ) = j - 1 - (m : ℤ) := by omega
    have hy := (hy_all (m + (M - k))).1
    rw [hidx] at hy
    simpa [w₁', shift_iterate_apply] using hy
  have hy2' : ∀ m : ℕ, (w₂' m).1 = y (j - 1 - (m : ℤ)) := fun m ↦ by
    have hidx : -((m + (M - k) : ℕ) : ℤ) = j - 1 - (m : ℤ) := by omega
    have hy := (hy_all (m + (M - k))).2
    rw [hidx] at hy
    simpa [w₂', shift_iterate_apply] using hy
  have hmaj_step :
      majoritySign (fun u : ℤ ↦ if u < j then (w₁' (j - 1 - u).toNat).2 else false)
          (bhsDependencySet S y j) =
        majoritySign (fun u : ℤ ↦ if u < j then (w₂' (j - 1 - u).toNat).2 else false)
          (bhsDependencySet S y j) := by
    have hcongr : ∀ w : ℕ → BHSAlphabet,
        majoritySign (fun u : ℤ ↦
            if u < j then (((TauCeti.Probability.shift BHSAlphabet)^[M - k] w)
              (j - 1 - u).toNat).2 else false) (bhsDependencySet S y j) =
          majoritySign (xOfBackward w) (bhsDependencySet S y j) := fun w ↦ by
      refine majoritySign_congr fun u hu ↦ ?_
      have hu_lt : u < j := lt_of_mem_bhsDependencySet hrule.1 hu
      have hu_le : u ≤ 0 := hu_lt.le.trans hj0
      have hidx : (j - 1 - u).toNat + (M - k) = (-u).toNat := by omega
      simp [ite_eq_left_iff.mpr fun h ↦ absurd hu_lt h, shift_iterate_apply, hidx,
        xOfBackward_of_nonpos hu_le]
    rw [hcongr w₁, hcongr w₂, hmaj]
  have hstep_eq := bhsXStepMeasure_eq_of_majoritySign hrule (y j) hy1' hy2' hmaj_step
  have hk_site : -((M - 1 - k : ℕ) : ℤ) = j := by rw [hM1k, hd_eq]
  have hk_eq := hsteps k hk_lt
  rw [hk_site] at hk_eq
  have hx_eq := hk_eq hstep_eq
  rw [xOfBackward_of_nonpos hj0, xOfBackward_of_nonpos hj0]
  simpa [d, hM1k] using hx_eq

end FiniteHorizonCoupling

end Papers.arxiv_2303_13891
