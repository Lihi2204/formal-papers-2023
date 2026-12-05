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

public import PaperLib.Dynamics.SymbolicDynamics.DoeblinMeasure
public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.MutuallySingular

import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.Dynamics.Ergodic.RadonNikodym
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Non-Mixing Unique Doeblin Measures via Involution Symmetry

Formalization of Section 3 and Appendix Lemma 3 of
`arXiv:2303.13891` (*Doeblin measures: uniqueness and mixing properties*,
Berger–Conache–Johansson–Öberg):

* Twisted Doeblin function `\tilde{g}(x) = g(F x)` and pushforward measures
  `\tilde{\nu}_\pm = \nu_\pm \circ F^{-1}` associated with commuting involutions `M, F` satisfying
  `g ∘ M = g`, `M ∘ T = T ∘ M`, and `F ∘ T = M ∘ T ∘ F`.
* Involution symmetry Lemma 2 (`lem_commute`): `\tilde{g}` admits a unique
  Doeblin measure `\tilde{\mu} = \frac{1}{2}(\tilde{\nu}_+ + \tilde{\nu}_-)`, while the space of
  `\tilde{g}`-chains is the full segment `\mathrm{conv}\{\tilde{\nu}_+, \tilde{\nu}_-\}`.
* Section 3 consequences from any BHS involution-symmetric system (`BHSSystem`):
  * Strict inclusion `\mathcal{M}_{\tilde{g}} \subsetneq \mathcal{K}_{\tilde{g}}`
    (`counterexample_of_bhs_system`).
  * Failure of pointwise convergence of transfer-operator iterates `(L_{\tilde{g}}^n f)(x)`
    (`not_pointwise_convergent_transferOp_of_bhs_system`).
  * Failure of weak mixing of `\tilde{\mu}` when `\nu_+` and `\nu_-` are `T`-ergodic
    (`not_weaklyMixing_of_bhs_system`).
* Inductive majority-agreement lemma (`majority_agreement_induction`) over
  `BHSAlphabet`, `bhsInvM`, `bhsInvF`, and `bhsTransitionFun` from
  `PaperLib.Dynamics.SymbolicDynamics.DoeblinMeasure`.

## Source correspondence

* `main.tex`:
  * Involution symmetry conditions `\eqref{gM}`, `\eqref{FTcomm}`, `\eqref{sole}`: `gTilde`,
    `νTildePos`, `νTildePos_def`, `νTildeNeg`, `νTildeNeg_def`, `BHSSystem`.
  * Lemma 2: `isDoeblinFunction_gTilde`, `map_F_isGChain_iff`,
    `map_shift_νTildePos`, `map_shift_νTildeNeg`, `lem_commute`.
  * Theorem: `counterexample_of_bhs_system`.
  * Corollary: `not_pointwise_convergent_transferOp_of_bhs_system`.
  * Theorem: `not_weaklyMixing_of_bhs_system`.
* `main.tex` (Appendix):
  * Majority-agreement induction: `majority_agreement_induction`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2303_13891

open SymbolicDynamics.FullShift

/-! ### Involution Symmetry and Twisted Doeblin Functions (Lemma 2) -/

section InvolutionSymmetry

variable {A : Type*} [TopologicalSpace A]

/-- Twisted function `\tilde{g}(x) = g(F x)` obtained by precomposing `g` with `F`. -/
@[expose] def gTilde (g : (ℕ → A) → ℝ) (F : (ℕ → A) ≃ₜ (ℕ → A)) (x : ℕ → A) : ℝ :=
  g (F x)

theorem gTilde_def (g : (ℕ → A) → ℝ) (F : (ℕ → A) ≃ₜ (ℕ → A)) :
    gTilde g F = fun x ↦ g (F x) := rfl

@[simp]
theorem gTilde_apply (g : (ℕ → A) → ℝ) (F : (ℕ → A) ≃ₜ (ℕ → A)) (x : ℕ → A) :
    gTilde g F x = g (F x) := rfl

/-- Pushforward `\tilde{\nu}_+ = \nu_+ \circ F^{-1}`. -/
@[expose] noncomputable def νTildePos [MeasurableSpace A] (νPos : Measure (ℕ → A))
    (F : (ℕ → A) ≃ₜ (ℕ → A)) : Measure (ℕ → A) :=
  νPos.map F

theorem νTildePos_def [MeasurableSpace A] (νPos : Measure (ℕ → A))
    (F : (ℕ → A) ≃ₜ (ℕ → A)) :
    νTildePos νPos F = νPos.map F := rfl

/-- Pushforward `\tilde{\nu}_- = \nu_- \circ F^{-1}`. -/
@[expose] noncomputable def νTildeNeg [MeasurableSpace A] (νNeg : Measure (ℕ → A))
    (F : (ℕ → A) ≃ₜ (ℕ → A)) : Measure (ℕ → A) :=
  νNeg.map F

theorem νTildeNeg_def [MeasurableSpace A] (νNeg : Measure (ℕ → A))
    (F : (ℕ → A) ≃ₜ (ℕ → A)) :
    νTildeNeg νNeg F = νNeg.map F := rfl

private lemma homeomorph_measurable [Countable A] [DiscreteTopology A] [MeasurableSpace A]
    [BorelSpace A] (H : (ℕ → A) ≃ₜ (ℕ → A)) : Measurable H :=
  H.continuous.measurable

private lemma isProbabilityMeasure_map_homeomorph
    [Countable A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (H : (ℕ → A) ≃ₜ (ℕ → A)) (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map H) := by
  have hH : Measurable (H : (ℕ → A) → (ℕ → A)) := homeomorph_measurable H
  exact ⟨by rw [Measure.map_apply hH MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma invol_iterate_invol {α : Type*} {H : α → α} (hH2 : H ∘ H = id) (n : ℕ) (x : α) :
    H^[n] (H^[n] x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih (H x)]
    exact congrFun hH2 x

private lemma shift_comp_F_eq {M F : (ℕ → A) ≃ₜ (ℕ → A)}
    (hM2 : (M : (ℕ → A) → (ℕ → A)) ∘ M = id)
    (hMF : (M : (ℕ → A) → (ℕ → A)) ∘ F = F ∘ M)
    (hFT : (F : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A =
      M ∘ TauCeti.Probability.shift A ∘ F)
    (y : ℕ → A) :
    TauCeti.Probability.shift A (F y) = F (M (TauCeti.Probability.shift A y)) := by
  have h1 : F (TauCeti.Probability.shift A y) = M (TauCeti.Probability.shift A (F y)) :=
    congrFun hFT y
  have h2 : M (F (TauCeti.Probability.shift A y)) = TauCeti.Probability.shift A (F y) := by
    rw [h1]
    exact congrFun hM2 (TauCeti.Probability.shift A (F y))
  exact h2.symm.trans (congrFun hMF (TauCeti.Probability.shift A y))

private lemma shift_iterate_comp_F_eq {M F : (ℕ → A) ≃ₜ (ℕ → A)}
    (hMT : (M : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A =
      TauCeti.Probability.shift A ∘ M)
    (hM2 : (M : (ℕ → A) → (ℕ → A)) ∘ M = id)
    (hMF : (M : (ℕ → A) → (ℕ → A)) ∘ F = F ∘ M)
    (hFT : (F : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A =
      M ∘ TauCeti.Probability.shift A ∘ F)
    (n : ℕ) (y : ℕ → A) :
    (TauCeti.Probability.shift A)^[n] (F y) =
      F (M^[n] ((TauCeti.Probability.shift A)^[n] y)) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      shift_comp_F_eq hM2 hMF hFT]
    have hcomm :
        TauCeti.Probability.shift A (M^[n] ((TauCeti.Probability.shift A)^[n] y)) =
          M^[n] (TauCeti.Probability.shift A ((TauCeti.Probability.shift A)^[n] y)) :=
      (Function.Commute.iterate_right (fun z ↦ (congrFun hMT z).symm) n)
        ((TauCeti.Probability.shift A)^[n] y)
    rw [hcomm, ← Function.iterate_succ_apply' (TauCeti.Probability.shift A)]

private noncomputable def twistedPrependEquiv [Fintype A]
    {M F : (ℕ → A) ≃ₜ (ℕ → A)}
    (hM2 : (M : (ℕ → A) → (ℕ → A)) ∘ M = id)
    (hMF : (M : (ℕ → A) → (ℕ → A)) ∘ F = F ∘ M)
    (hFT : (F : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A =
      M ∘ TauCeti.Probability.shift A ∘ F)
    (x : ℕ → A) : A ≃ A :=
  Equiv.ofBijective (fun a : A ↦ (F (prependSymbol a x)) 0) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab ↦ ?_, rfl⟩
    dsimp only at hab
    have hshift_a : TauCeti.Probability.shift A (F (prependSymbol a x)) = F (M x) := by
      rw [shift_comp_F_eq hM2 hMF hFT, shift_prependSymbol]
    have hshift_b : TauCeti.Probability.shift A (F (prependSymbol b x)) = F (M x) := by
      rw [shift_comp_F_eq hM2 hMF hFT, shift_prependSymbol]
    have hF_eq : F (prependSymbol a x) = F (prependSymbol b x) := by
      calc F (prependSymbol a x)
          = prependSymbol ((F (prependSymbol a x)) 0)
              (TauCeti.Probability.shift A (F (prependSymbol a x))) :=
              (prependSymbol_head_shift _).symm
        _ = prependSymbol ((F (prependSymbol b x)) 0)
              (TauCeti.Probability.shift A (F (prependSymbol b x))) := by
              rw [hab, hshift_a, hshift_b]
        _ = F (prependSymbol b x) := prependSymbol_head_shift _
    exact prependSymbol_injective x (F.injective hF_eq)

private lemma F_prependSymbol_eq [Fintype A]
    {M F : (ℕ → A) ≃ₜ (ℕ → A)}
    (hM2 : (M : (ℕ → A) → (ℕ → A)) ∘ M = id)
    (hMF : (M : (ℕ → A) → (ℕ → A)) ∘ F = F ∘ M)
    (hFT : (F : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A =
      M ∘ TauCeti.Probability.shift A ∘ F)
    (x : ℕ → A) (a : A) :
    F (prependSymbol a x) = prependSymbol (twistedPrependEquiv hM2 hMF hFT x a) (F (M x)) := by
  calc F (prependSymbol a x)
      = prependSymbol ((F (prependSymbol a x)) 0)
          (TauCeti.Probability.shift A (F (prependSymbol a x))) :=
          (prependSymbol_head_shift _).symm
    _ = prependSymbol (twistedPrependEquiv hM2 hMF hFT x a) (F (M x)) := by
          rw [shift_comp_F_eq hM2 hMF hFT, shift_prependSymbol]; rfl

/-- If `g` is a Doeblin function and `M, F` satisfy the commutation relations `\eqref{FTcomm}`,
then `\tilde{g}(x) = g(F x)` is also a Doeblin function. -/
theorem isDoeblinFunction_gTilde [Fintype A]
    {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g)
    {M F : (ℕ → A) ≃ₜ (ℕ → A)}
    (hM2 : (M : (ℕ → A) → (ℕ → A)) ∘ M = id)
    (hMF : (M : (ℕ → A) → (ℕ → A)) ∘ F = F ∘ M)
    (hFT : (F : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A =
      M ∘ TauCeti.Probability.shift A ∘ F) :
    IsDoeblinFunction (gTilde g F) := by
  refine ⟨hg.continuous.comp F.continuous, fun x ↦ hg.nonneg (F x), fun x ↦ ?_⟩
  simp only [gTilde_apply]
  have hrew : ∀ a : A, g (F (prependSymbol a x)) =
      g (prependSymbol (twistedPrependEquiv hM2 hMF hFT x a) (F (M x))) :=
    fun a ↦ congrArg g (F_prependSymbol_eq hM2 hMF hFT x a)
  simp_rw [hrew]
  rw [Equiv.sum_comp (twistedPrependEquiv hM2 hMF hFT x) (fun b ↦ g (prependSymbol b (F (M x))))]
  exact hg.sum_prependSymbol (F (M x))

/-- If `g` is a regular Doeblin function, then `\tilde{g}(x) = g(F x)` is also regular. -/
theorem isRegularDoeblinFunction_gTilde [Fintype A]
    {g : (ℕ → A) → ℝ} (hg : IsRegularDoeblinFunction g)
    {M F : (ℕ → A) ≃ₜ (ℕ → A)}
    (hM2 : (M : (ℕ → A) → (ℕ → A)) ∘ M = id)
    (hMF : (M : (ℕ → A) → (ℕ → A)) ∘ F = F ∘ M)
    (hFT : (F : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A =
      M ∘ TauCeti.Probability.shift A ∘ F) :
    IsRegularDoeblinFunction (gTilde g F) :=
  ⟨isDoeblinFunction_gTilde hg.isDoeblinFunction hM2 hMF hFT, fun x ↦ hg.pos (F x)⟩

section PushforwardDuality

variable [Fintype A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]

private lemma dualTransferOp_gTilde_map_F
    {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g)
    {M F : (ℕ → A) ≃ₜ (ℕ → A)}
    (hM2 : (M : (ℕ → A) → (ℕ → A)) ∘ M = id)
    (hF2 : (F : (ℕ → A) → (ℕ → A)) ∘ F = id)
    (hMF : (M : (ℕ → A) → (ℕ → A)) ∘ F = F ∘ M)
    (hFT : (F : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A =
      M ∘ TauCeti.Probability.shift A ∘ F)
    (hgTilde : IsDoeblinFunction (gTilde g F))
    (μ : Measure (ℕ → A)) :
    dualTransferOp (gTilde g F) hgTilde (μ.map F) =
      (dualTransferOp g hg (μ.map M)).map F := by
  have hF_meas : Measurable (F : (ℕ → A) → (ℕ → A)) := homeomorph_measurable F
  have hM_meas : Measurable (M : (ℕ → A) → (ℕ → A)) := homeomorph_measurable M
  ext s hs
  rw [Measure.map_apply hF_meas hs, ← lintegral_indicator_one hs,
    ← lintegral_indicator_one (hF_meas hs)]
  rw [lintegral_dualTransferOp (gTilde g F) hgTilde (μ.map F)
      (measurable_one.indicator hs),
    lintegral_dualTransferOp g hg (μ.map M)
      (measurable_one.indicator (hF_meas hs)),
    lintegral_map _ hF_meas, lintegral_map _ hM_meas]
  · refine lintegral_congr fun x ↦ ?_
    let e := twistedPrependEquiv hM2 hMF hFT (F x)
    have hrew : ∀ a : A,
        ENNReal.ofReal (gTilde g F (prependSymbol a (F x))) *
          s.indicator 1 (prependSymbol a (F x)) =
        ENNReal.ofReal (g (prependSymbol (e a) (M x))) *
          (F ⁻¹' s).indicator 1 (prependSymbol (e a) (M x)) := by
      intro a
      have hMFx : M (F x) = F (M x) := congrFun hMF x
      have hFFMx : F (F (M x)) = M x := congrFun hF2 (M x)
      have h1 : F (prependSymbol a (F x)) = prependSymbol (e a) (M x) := by
        rw [F_prependSymbol_eq hM2 hMF hFT (F x) a, hMFx, hFFMx]
      have h2 : prependSymbol a (F x) = F (prependSymbol (e a) (M x)) := by
        rw [← h1]
        exact (congrFun hF2 (prependSymbol a (F x))).symm
      simp only [gTilde_apply, h1]
      congr 1
      rw [h2]
      rfl
    simp_rw [hrew]
    exact Equiv.sum_comp e fun b ↦
      ENNReal.ofReal (g (prependSymbol b (M x))) *
        (F ⁻¹' s).indicator 1 (prependSymbol b (M x))
  · exact Finset.measurable_sum _ fun a _ ↦
      (ENNReal.measurable_ofReal.comp
        (hg.continuous.measurable.comp (measurable_prependSymbol a))).mul
        ((measurable_one.indicator (hF_meas hs)).comp (measurable_prependSymbol a))
  · exact Finset.measurable_sum _ fun a _ ↦
      (ENNReal.measurable_ofReal.comp
        (hgTilde.continuous.measurable.comp (measurable_prependSymbol a))).mul
        ((measurable_one.indicator hs).comp (measurable_prependSymbol a))

private lemma dualTransferOp_map_M
    {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g)
    {M : (ℕ → A) ≃ₜ (ℕ → A)}
    (hgM : ∀ x, g (M x) = g x)
    (hMT : (M : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A =
      TauCeti.Probability.shift A ∘ M)
    (hM2 : (M : (ℕ → A) → (ℕ → A)) ∘ M = id)
    (μ : Measure (ℕ → A)) :
    dualTransferOp g hg (μ.map M) = (dualTransferOp g hg μ).map M := by
  let I : (ℕ → A) ≃ₜ (ℕ → A) := Homeomorph.refl (ℕ → A)
  have hI2 : (I : (ℕ → A) → (ℕ → A)) ∘ I = id := rfl
  have hIM : (I : (ℕ → A) → (ℕ → A)) ∘ M = M ∘ I := rfl
  have hMT' : (M : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A =
      I ∘ TauCeti.Probability.shift A ∘ M := hMT
  have hg_eq : gTilde g M = g := funext hgM
  have hgM_doeblin : IsDoeblinFunction (gTilde g M) := hg_eq.symm ▸ hg
  have h := dualTransferOp_gTilde_map_F hg hI2 hM2 hIM hMT' hgM_doeblin μ
  have hmap_id : μ.map (I : (ℕ → A) → (ℕ → A)) = μ := Measure.map_id
  rw [hmap_id] at h
  simpa only [hg_eq] using h

omit [DiscreteTopology A] in
private lemma isProbabilityMeasure_dualTransferOp_iterate
    {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g)
    (n : ℕ) (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure ((dualTransferOp g hg)^[n] μ) := by
  induction n with
  | zero => assumption
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact isProbabilityMeasure_dualTransferOp g hg ((dualTransferOp g hg)^[n] μ)

private lemma dualTransferOp_gTilde_iterate_map_F
    {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g)
    {M F : (ℕ → A) ≃ₜ (ℕ → A)}
    (hgM : ∀ x, g (M x) = g x)
    (hMT : (M : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A =
      TauCeti.Probability.shift A ∘ M)
    (hM2 : (M : (ℕ → A) → (ℕ → A)) ∘ M = id)
    (hF2 : (F : (ℕ → A) → (ℕ → A)) ∘ F = id)
    (hMF : (M : (ℕ → A) → (ℕ → A)) ∘ F = F ∘ M)
    (hFT : (F : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A =
      M ∘ TauCeti.Probability.shift A ∘ F)
    (hgTilde : IsDoeblinFunction (gTilde g F))
    (n : ℕ) (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] :
    (dualTransferOp (gTilde g F) hgTilde)^[n] (μ.map F) =
      ((dualTransferOp g hg)^[n] (μ.map (M^[n]))).map F := by
  have hM_meas : Measurable (M : (ℕ → A) → (ℕ → A)) := homeomorph_measurable M
  induction n generalizing μ with
  | zero => simp
  | succ n ih =>
    have hprob_Mn : IsProbabilityMeasure (μ.map (M^[n])) := by
      have hMn : Measurable ((M : (ℕ → A) → (ℕ → A))^[n]) := hM_meas.iterate n
      exact ⟨by rw [Measure.map_apply hMn MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hprob_iter : IsProbabilityMeasure ((dualTransferOp g hg)^[n] (μ.map (M^[n]))) :=
      isProbabilityMeasure_dualTransferOp_iterate hg n (μ.map (M^[n]))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      dualTransferOp_gTilde_map_F hg hM2 hF2 hMF hFT hgTilde]
    congr 1
    rw [dualTransferOp_map_M hg hgM hMT hM2]
    have hiter : ∀ (k : ℕ) (ν : Measure (ℕ → A)) [IsProbabilityMeasure ν],
        ((dualTransferOp g hg)^[k] ν).map M = (dualTransferOp g hg)^[k] (ν.map M) := by
      intro k
      induction k with
      | zero => intro ν _; rfl
      | succ k ihk =>
        intro ν _
        have hprob_k := isProbabilityMeasure_dualTransferOp_iterate hg k ν
        rw [Function.iterate_succ_apply', ← dualTransferOp_map_M hg hgM hMT hM2,
          ihk, Function.iterate_succ_apply']
    have hiter_n1 :
        ((dualTransferOp g hg)^[n + 1] (μ.map (M^[n]))).map M =
          (dualTransferOp g hg)^[n + 1] ((μ.map (M^[n])).map M) :=
      hiter (n + 1) (μ.map (M^[n]))
    rw [Function.iterate_succ_apply'] at hiter_n1
    rw [hiter_n1, Function.iterate_succ_apply', Measure.map_map hM_meas (hM_meas.iterate n),
      ← Function.iterate_succ']

private lemma dualTransferOp_gTilde_age_map_F
    {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g)
    {M F : (ℕ → A) ≃ₜ (ℕ → A)}
    (hgM : ∀ x, g (M x) = g x)
    (hMT : (M : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A =
      TauCeti.Probability.shift A ∘ M)
    (hM2 : (M : (ℕ → A) → (ℕ → A)) ∘ M = id)
    (hF2 : (F : (ℕ → A) → (ℕ → A)) ∘ F = id)
    (hMF : (M : (ℕ → A) → (ℕ → A)) ∘ F = F ∘ M)
    (hFT : (F : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A =
      M ∘ TauCeti.Probability.shift A ∘ F)
    (hgTilde : IsDoeblinFunction (gTilde g F))
    (n : ℕ) (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] :
    (dualTransferOp (gTilde g F) hgTilde)^[n]
        ((μ.map F).map ((TauCeti.Probability.shift A)^[n])) =
      ((dualTransferOp g hg)^[n] (μ.map ((TauCeti.Probability.shift A)^[n]))).map F := by
  have hF_meas : Measurable (F : (ℕ → A) → (ℕ → A)) := homeomorph_measurable F
  have hM_meas : Measurable (M : (ℕ → A) → (ℕ → A)) := homeomorph_measurable M
  have hS_meas : Measurable (TauCeti.Probability.shift A) := TauCeti.Probability.measurable_shift
  have hshift_F :
      ((μ.map F).map ((TauCeti.Probability.shift A)^[n])) =
        ((μ.map ((TauCeti.Probability.shift A)^[n])).map (M^[n])).map F := by
    have h1 : (μ.map F).map ((TauCeti.Probability.shift A)^[n]) =
        μ.map ((TauCeti.Probability.shift A)^[n] ∘ F) :=
      Measure.map_map (hS_meas.iterate n) hF_meas
    have h2 : ((μ.map ((TauCeti.Probability.shift A)^[n])).map (M^[n])).map F =
        μ.map (F ∘ M^[n] ∘ (TauCeti.Probability.shift A)^[n]) := by
      rw [Measure.map_map hF_meas (hM_meas.iterate n)]
      exact Measure.map_map (hF_meas.comp (hM_meas.iterate n)) (hS_meas.iterate n)
    rw [h1, h2]
    congr 1
    exact funext (shift_iterate_comp_F_eq hMT hM2 hMF hFT n)
  rw [hshift_F, dualTransferOp_gTilde_iterate_map_F hg hgM hMT hM2 hF2 hMF hFT hgTilde]
  congr 2
  rw [Measure.map_map (hM_meas.iterate n) (hM_meas.iterate n)]
  have hcancel : (M : (ℕ → A) → (ℕ → A))^[n] ∘ M^[n] = id :=
    funext (invol_iterate_invol hM2 n)
  rw [hcancel, Measure.map_id]

omit [Fintype A] in
private lemma map_F_invol [Countable A]
    {F : (ℕ → A) ≃ₜ (ℕ → A)} (hF2 : (F : (ℕ → A) → (ℕ → A)) ∘ F = id)
    (μ : Measure (ℕ → A)) :
    (μ.map F).map F = μ := by
  have hF_meas : Measurable (F : (ℕ → A) → (ℕ → A)) := homeomorph_measurable F
  rw [Measure.map_map hF_meas hF_meas, hF2, Measure.map_id]

/-- Pushforward by `F` sends `g`-chains bijectively to `\tilde{g}`-chains (`main.tex:923-939`). -/
theorem map_F_isGChain_iff
    {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g)
    {M F : (ℕ → A) ≃ₜ (ℕ → A)}
    (hgM : ∀ x, g (M x) = g x)
    (hMT : (M : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A =
      TauCeti.Probability.shift A ∘ M)
    (hM2 : (M : (ℕ → A) → (ℕ → A)) ∘ M = id)
    (hF2 : (F : (ℕ → A) → (ℕ → A)) ∘ F = id)
    (hMF : (M : (ℕ → A) → (ℕ → A)) ∘ F = F ∘ M)
    (hFT : (F : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A =
      M ∘ TauCeti.Probability.shift A ∘ F)
    (hgTilde : IsDoeblinFunction (gTilde g F))
    (μ : Measure (ℕ → A)) :
    isGChain g hg μ ↔ isGChain (gTilde g F) hgTilde (μ.map F) := by
  constructor
  · rintro ⟨hprob, hchain⟩
    have hprobF : IsProbabilityMeasure (μ.map F) := isProbabilityMeasure_map_homeomorph F μ
    refine ⟨hprobF, fun n hn ↦ ⟨hprobF, ?_⟩⟩
    rw [dualTransferOp_gTilde_age_map_F hg hgM hMT hM2 hF2 hMF hFT hgTilde n μ,
      (hchain n hn).2]
  · rintro ⟨hprobF, hchainF⟩
    have hprob : IsProbabilityMeasure μ := by
      rw [← map_F_invol hF2 μ]
      exact isProbabilityMeasure_map_homeomorph F (μ.map F)
    refine ⟨hprob, fun n hn ↦ ⟨hprob, ?_⟩⟩
    have hage := (hchainF n hn).2
    rw [dualTransferOp_gTilde_age_map_F hg hgM hMT hM2 hF2 hMF hFT hgTilde n μ] at hage
    have hageF := congrArg (fun ν : Measure (ℕ → A) ↦ ν.map F) hage
    simpa only [map_F_invol hF2] using hageF

omit [Fintype A] in
/-- `\tilde{\nu}_+ \circ T^{-1} = \tilde{\nu}_-` (`main.tex:943`). -/
theorem map_shift_νTildePos [Countable A]
    {M F : (ℕ → A) ≃ₜ (ℕ → A)}
    (hM2 : (M : (ℕ → A) → (ℕ → A)) ∘ M = id)
    (hMF : (M : (ℕ → A) → (ℕ → A)) ∘ F = F ∘ M)
    (hFT : (F : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A =
      M ∘ TauCeti.Probability.shift A ∘ F)
    {νPos νNeg : Measure (ℕ → A)}
    (hmp : MeasurePreserving (TauCeti.Probability.shift A) νPos νPos)
    (hν_neg : νNeg = νPos.map M) :
    (νTildePos νPos F).map (TauCeti.Probability.shift A) = νTildeNeg νNeg F := by
  have hF_meas : Measurable (F : (ℕ → A) → (ℕ → A)) := homeomorph_measurable F
  have hM_meas : Measurable (M : (ℕ → A) → (ℕ → A)) := homeomorph_measurable M
  have hS_meas : Measurable (TauCeti.Probability.shift A) := TauCeti.Probability.measurable_shift
  rw [νTildePos_def, νTildeNeg_def, hν_neg,
    Measure.map_map hS_meas hF_meas,
    Measure.map_map hF_meas hM_meas]
  have hcomp : TauCeti.Probability.shift A ∘ F = (F ∘ M) ∘ TauCeti.Probability.shift A :=
    funext (shift_comp_F_eq hM2 hMF hFT)
  rw [hcomp, ← Measure.map_map (hF_meas.comp hM_meas) hS_meas, hmp.map_eq]

omit [Fintype A] in
/-- `\tilde{\nu}_- \circ T^{-1} = \tilde{\nu}_+` (`main.tex:943`). -/
theorem map_shift_νTildeNeg [Countable A]
    {M F : (ℕ → A) ≃ₜ (ℕ → A)}
    (hM2 : (M : (ℕ → A) → (ℕ → A)) ∘ M = id)
    (hMF : (M : (ℕ → A) → (ℕ → A)) ∘ F = F ∘ M)
    (hFT : (F : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A =
      M ∘ TauCeti.Probability.shift A ∘ F)
    {νPos νNeg : Measure (ℕ → A)}
    (hmp_neg : MeasurePreserving (TauCeti.Probability.shift A) νNeg νNeg)
    (hν_neg : νNeg = νPos.map M) :
    (νTildeNeg νNeg F).map (TauCeti.Probability.shift A) = νTildePos νPos F := by
  have hF_meas : Measurable (F : (ℕ → A) → (ℕ → A)) := homeomorph_measurable F
  have hM_meas : Measurable (M : (ℕ → A) → (ℕ → A)) := homeomorph_measurable M
  have hS_meas : Measurable (TauCeti.Probability.shift A) := TauCeti.Probability.measurable_shift
  rw [νTildeNeg_def, νTildePos_def, Measure.map_map hS_meas hF_meas]
  have hcomp : TauCeti.Probability.shift A ∘ F = (F ∘ M) ∘ TauCeti.Probability.shift A :=
    funext (shift_comp_F_eq hM2 hMF hFT)
  rw [hcomp, ← Measure.map_map (hF_meas.comp hM_meas) hS_meas, hmp_neg.map_eq,
    ← Measure.map_map hF_meas hM_meas, hν_neg, Measure.map_map hM_meas hM_meas, hM2, Measure.map_id]

end PushforwardDuality

end InvolutionSymmetry

/-- Involution-symmetric Doeblin system satisfying `\eqref{gM}`, `\eqref{FTcomm}`, and
`\eqref{sole}` (`main.tex:890-902`). -/
structure BHSSystem (A : Type*) [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] where
  /-- Base regular Doeblin function `g : (ℕ → A) → ℝ`. -/
  g : (ℕ → A) → ℝ
  hg : IsRegularDoeblinFunction g
  /-- Shift-commuting symmetry involution `M` preserving `g`. -/
  M : (ℕ → A) ≃ₜ (ℕ → A)
  /-- Twisting involution `F` commuting with `M` and satisfying `F ∘ T = M ∘ T ∘ F`. -/
  F : (ℕ → A) ≃ₜ (ℕ → A)
  /-- First extremal Doeblin measure `\nu_+`. -/
  νPos : Measure (ℕ → A)
  /-- Conjugate extremal Doeblin measure `\nu_- = \nu_+ \circ M^{-1}`. -/
  νNeg : Measure (ℕ → A)
  hgM : ∀ x, g (M x) = g x
  hMT : (M : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A = TauCeti.Probability.shift A ∘ M
  hM2 : (M : (ℕ → A) → (ℕ → A)) ∘ M = id
  hν_neg : νNeg = νPos.map M
  hν_ne : νPos ≠ νNeg
  hF2 : (F : (ℕ → A) → (ℕ → A)) ∘ F = id
  hFM_ne : F ≠ M
  hMF : (M : (ℕ → A) → (ℕ → A)) ∘ F = F ∘ M
  hFT : (F : (ℕ → A) → (ℕ → A)) ∘ TauCeti.Probability.shift A =
    M ∘ TauCeti.Probability.shift A ∘ F
  hsole_eq : ∀ μ, isGChain g hg.isDoeblinFunction μ ↔ IsDoeblinMeasure g hg.isDoeblinFunction μ
  hsole_conv : ∀ μ, IsDoeblinMeasure g hg.isDoeblinFunction μ ↔
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ μ = ENNReal.ofReal t • νPos + ENNReal.ofReal (1 - t) • νNeg

section LemmaTwo

variable {A : Type*} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A]

omit [Nonempty A] [DiscreteTopology A] in
private lemma bhs_isDoeblinMeasure_νPos (sys : BHSSystem A) :
    IsDoeblinMeasure sys.g sys.hg.isDoeblinFunction sys.νPos := by
  rw [sys.hsole_conv]
  refine ⟨1, zero_le_one, le_rfl, ?_⟩
  simp

omit [Nonempty A] [DiscreteTopology A] in
private lemma bhs_isDoeblinMeasure_νNeg (sys : BHSSystem A) :
    IsDoeblinMeasure sys.g sys.hg.isDoeblinFunction sys.νNeg := by
  rw [sys.hsole_conv]
  refine ⟨0, le_rfl, zero_le_one, ?_⟩
  simp

omit [Nonempty A] in
private lemma bhs_νTilde_ne (sys : BHSSystem A) :
    νTildePos sys.νPos sys.F ≠ νTildeNeg sys.νNeg sys.F := by
  intro heq
  apply sys.hν_ne
  have h1 := congrArg (fun μ : Measure (ℕ → A) ↦ μ.map sys.F) heq
  simpa only [νTildePos_def, νTildeNeg_def, map_F_invol sys.hF2] using h1

omit [Nonempty A] in
private lemma bhs_νTildePos_prob (sys : BHSSystem A) :
    IsProbabilityMeasure (νTildePos sys.νPos sys.F) := by
  have : IsProbabilityMeasure sys.νPos := (bhs_isDoeblinMeasure_νPos sys).1
  rw [νTildePos_def]
  exact isProbabilityMeasure_map_homeomorph sys.F sys.νPos

omit [Nonempty A] in
private lemma bhs_νTildeNeg_prob (sys : BHSSystem A) :
    IsProbabilityMeasure (νTildeNeg sys.νNeg sys.F) := by
  have : IsProbabilityMeasure sys.νNeg := (bhs_isDoeblinMeasure_νNeg sys).1
  rw [νTildeNeg_def]
  exact isProbabilityMeasure_map_homeomorph sys.F sys.νNeg

omit [Nonempty A] in
/-- **Lemma 2 (`\label{lem:commute}`, `main.tex:913-920`)**: for `\tilde{g}(x) = g(F x)`,
`\mathcal{M}_{\tilde{g}} = \{\frac{1}{2}(\tilde{\nu}_+ + \tilde{\nu}_-)\}` and
`\mathcal{K}_{\tilde{g}} = \mathrm{conv}\{\tilde{\nu}_+, \tilde{\nu}_-\}`. -/
theorem lem_commute (sys : BHSSystem A)
    (hgTilde : IsDoeblinFunction (gTilde sys.g sys.F)) :
    (∀ μ, IsDoeblinMeasure (gTilde sys.g sys.F) hgTilde μ ↔
      μ = (1 / 2 : ℝ≥0∞) • νTildePos sys.νPos sys.F +
        (1 / 2 : ℝ≥0∞) • νTildeNeg sys.νNeg sys.F) ∧
    (∀ μ, isGChain (gTilde sys.g sys.F) hgTilde μ ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        μ = ENNReal.ofReal t • νTildePos sys.νPos sys.F +
          ENNReal.ofReal (1 - t) • νTildeNeg sys.νNeg sys.F) := by
  have hF_meas : Measurable (sys.F : (ℕ → A) → (ℕ → A)) := homeomorph_measurable sys.F
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hconv : ∀ μ, isGChain (gTilde sys.g sys.F) hgTilde μ ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        μ = ENNReal.ofReal t • νTildePos sys.νPos sys.F +
          ENNReal.ofReal (1 - t) • νTildeNeg sys.νNeg sys.F := by
    intro μ
    have hμF : μ = (μ.map sys.F).map sys.F := (map_F_invol sys.hF2 μ).symm
    conv_lhs => rw [hμF]
    rw [← map_F_isGChain_iff sys.hg.isDoeblinFunction sys.hgM sys.hMT sys.hM2 sys.hF2
      sys.hMF sys.hFT hgTilde (μ.map sys.F), sys.hsole_eq, sys.hsole_conv]
    constructor
    · rintro ⟨t, ht0, ht1, heq⟩
      refine ⟨t, ht0, ht1, ?_⟩
      have hmap := congrArg (fun ν : Measure (ℕ → A) ↦ ν.map sys.F) heq
      rw [map_F_invol sys.hF2, Measure.map_add _ _ hF_meas,
        Measure.map_smul _ _, Measure.map_smul _ _] at hmap
      · exact hmap
      · exact hF_meas.aemeasurable
      · exact hF_meas.aemeasurable
    · rintro ⟨t, ht0, ht1, heq⟩
      refine ⟨t, ht0, ht1, ?_⟩
      have hmap := congrArg (fun ν : Measure (ℕ → A) ↦ ν.map sys.F) heq
      rw [Measure.map_add _ _ hF_meas,
        Measure.map_smul _ _, Measure.map_smul _ _,
        νTildePos_def, νTildeNeg_def, map_F_invol sys.hF2, map_F_invol sys.hF2] at hmap
      · exact hmap
      · exact hF_meas.aemeasurable
      · exact hF_meas.aemeasurable
  have hshift_pos := map_shift_νTildePos sys.hM2 sys.hMF sys.hFT
    (bhs_isDoeblinMeasure_νPos sys).measurePreserving_shift sys.hν_neg
  have hshift_neg := map_shift_νTildeNeg sys.hM2 sys.hMF sys.hFT
    (bhs_isDoeblinMeasure_νNeg sys).measurePreserving_shift sys.hν_neg
  have hS_meas : Measurable (TauCeti.Probability.shift A) := TauCeti.Probability.measurable_shift
  refine ⟨fun μ ↦ ?_, hconv⟩
  constructor
  · intro hμ
    obtain ⟨t, ht0, ht1, hμ_eq⟩ := (hconv μ).mp hμ.isGChain
    have hshift_eq : μ.map (TauCeti.Probability.shift A) = μ :=
      hμ.measurePreserving_shift.map_eq
    have hμ_shift : μ =
        ENNReal.ofReal t • νTildeNeg sys.νNeg sys.F +
          ENNReal.ofReal (1 - t) • νTildePos sys.νPos sys.F := by
      calc μ = μ.map (TauCeti.Probability.shift A) := hshift_eq.symm
        _ = (ENNReal.ofReal t • νTildePos sys.νPos sys.F +
              ENNReal.ofReal (1 - t) • νTildeNeg sys.νNeg sys.F).map
                (TauCeti.Probability.shift A) := by
            rw [← hμ_eq]
        _ = ENNReal.ofReal t • νTildeNeg sys.νNeg sys.F +
              ENNReal.ofReal (1 - t) • νTildePos sys.νPos sys.F := by
            rw [Measure.map_add _ _ hS_meas,
              Measure.map_smul _ _, Measure.map_smul _ _, hshift_pos, hshift_neg]
            · exact hS_meas.aemeasurable
            · exact hS_meas.aemeasurable
    have hex_set : ∃ E : Set (ℕ → A), MeasurableSet E ∧
        νTildePos sys.νPos sys.F E ≠ νTildeNeg sys.νNeg sys.F E := by
      by_contra hall
      push Not at hall
      exact bhs_νTilde_ne sys (Measure.ext hall)
    obtain ⟨E, hE, hE_ne⟩ := hex_set
    have h1 := congrArg (fun ν : Measure (ℕ → A) ↦ ν E) hμ_eq
    rw [hμ_shift] at h1
    simp only [add_apply, smul_apply, smul_eq_mul] at h1
    have hp_prob := bhs_νTildePos_prob sys
    have hn_prob := bhs_νTildeNeg_prob sys
    have hp_fin : νTildePos sys.νPos sys.F E ≠ ⊤ := measure_ne_top _ E
    have hn_fin : νTildeNeg sys.νNeg sys.F E ≠ ⊤ := measure_ne_top _ E
    have h1_real := congrArg ENNReal.toReal h1
    simp only [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn_fin)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp_fin),
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp_fin)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn_fin),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ht0,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)] at h1_real
    have hp_ne_hn : (νTildePos sys.νPos sys.F E).toReal ≠ (νTildeNeg sys.νNeg sys.F E).toReal :=
      fun h ↦ hE_ne ((ENNReal.toReal_eq_toReal_iff' hp_fin hn_fin).mp h)
    have ht_half : t = 1 / 2 := by
      have hfac : (2 * t - 1) *
          ((νTildePos sys.νPos sys.F E).toReal - (νTildeNeg sys.νNeg sys.F E).toReal) = 0 := by
        linarith
      rcases mul_eq_zero.mp hfac with h0 | h0
      · linarith
      · exact False.elim (hp_ne_hn (sub_eq_zero.mp h0))
    have hsub_half : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hμ_eq, ht_half, hsub_half, ← hhalf]
  · rintro rfl
    have hchain_mid : isGChain (gTilde sys.g sys.F) hgTilde
        ((1 / 2 : ℝ≥0∞) • νTildePos sys.νPos sys.F +
          (1 / 2 : ℝ≥0∞) • νTildeNeg sys.νNeg sys.F) := by
      rw [hconv]
      refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hsub, ← hhalf]
    rw [isDoeblinMeasure_iff_measurePreserving_and_isGChainOfAge_one]
    refine ⟨⟨hS_meas, ?_⟩, hchain_mid.2 1 le_rfl⟩
    rw [Measure.map_add _ _ hS_meas,
      Measure.map_smul _ _, Measure.map_smul _ _, hshift_pos, hshift_neg, add_comm]
    · exact hS_meas.aemeasurable
    · exact hS_meas.aemeasurable

end LemmaTwo

/-! ### Section 3 Consequences from Any BHS System -/

section SectionThreeConsequences

variable {A : Type*} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A]

omit [Nonempty A] in
/-- **Theorem (`\label{thm:counter}`, `main.tex:867-870`)**: for any BHS system, `\tilde{g}` is a
regular Doeblin function with a unique Doeblin measure, whereas `\mathcal{M}_{\tilde{g}}
\subsetneq \mathcal{K}_{\tilde{g}}`. -/
theorem counterexample_of_bhs_system (sys : BHSSystem A) :
    let hgTilde := isRegularDoeblinFunction_gTilde sys.hg sys.hM2 sys.hMF sys.hFT
    (∃! μ, IsDoeblinMeasure (gTilde sys.g sys.F) hgTilde.isDoeblinFunction μ) ∧
    (∃ ν, isGChain (gTilde sys.g sys.F) hgTilde.isDoeblinFunction ν ∧
      ¬ IsDoeblinMeasure (gTilde sys.g sys.F) hgTilde.isDoeblinFunction ν) := by
  intro hgTilde
  obtain ⟨hM, hK⟩ := lem_commute sys hgTilde.isDoeblinFunction
  refine ⟨⟨(1 / 2 : ℝ≥0∞) • νTildePos sys.νPos sys.F +
      (1 / 2 : ℝ≥0∞) • νTildeNeg sys.νNeg sys.F,
      (hM _).mpr rfl, fun μ hμ ↦ (hM μ).mp hμ⟩, ?_⟩
  refine ⟨νTildePos sys.νPos sys.F, ?_, ?_⟩
  · rw [hK]
    refine ⟨1, zero_le_one, le_rfl, ?_⟩
    simp
  · intro hdoeb
    rw [hM] at hdoeb
    apply bhs_νTilde_ne sys
    have hp_prob := bhs_νTildePos_prob sys
    have hn_prob := bhs_νTildeNeg_prob sys
    have hhalf_ne_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    ext E hE
    have h1 := congrArg (fun ν : Measure (ℕ → A) ↦ ν E) hdoeb
    simp only [add_apply, smul_apply, smul_eq_mul] at h1
    have hp_fin : νTildePos sys.νPos sys.F E ≠ ⊤ := measure_ne_top _ E
    have hn_fin : νTildeNeg sys.νNeg sys.F E ≠ ⊤ := measure_ne_top _ E
    have h1_real := congrArg ENNReal.toReal h1
    have hhalf_toReal : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top hhalf_ne_top hp_fin)
        (ENNReal.mul_ne_top hhalf_ne_top hn_fin),
      ENNReal.toReal_mul, ENNReal.toReal_mul, hhalf_toReal] at h1_real
    exact (ENNReal.toReal_eq_toReal_iff' hp_fin hn_fin).mp (by linarith)

omit [Nonempty A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] in
private lemma transferOp_iterate_bounds {g f : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (n : ℕ) (x : ℕ → A) :
    0 ≤ (transferOp g)^[n] f x ∧ (transferOp g)^[n] f x ≤ 1 := by
  induction n generalizing x with
  | zero => exact ⟨hf0 x, hf1 x⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', transferOp_apply]
    refine ⟨Finset.sum_nonneg fun a _ ↦ mul_nonneg (hg.nonneg _) (ih _).1, ?_⟩
    calc ∑ a : A, g (prependSymbol a x) * (transferOp g)^[n] f (prependSymbol a x)
        ≤ ∑ a : A, g (prependSymbol a x) * 1 :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (ih _).2 (hg.nonneg _)
      _ = 1 := by simpa only [mul_one] using hg.sum_prependSymbol x

omit [Nonempty A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] in
private lemma continuous_transferOp_iterate {g f : (ℕ → A) → ℝ}
    (hg : Continuous g) (hf : Continuous f) (n : ℕ) :
    Continuous ((transferOp g)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact continuous_transferOp hg ih

omit [Nonempty A] [DiscreteTopology A] in
private lemma integral_transferOp_iterate {g : (ℕ → A) → ℝ} (hg : IsDoeblinFunction g)
    (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] {f : (ℕ → A) → ℝ} (hf : Continuous f)
    (n : ℕ) :
    ∫ x, (transferOp g)^[n] f x ∂μ = ∫ x, f x ∂((dualTransferOp g hg)^[n] μ) := by
  induction n generalizing μ with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      ← ih (dualTransferOp g hg μ),
      integral_dualTransferOp g hg μ (continuous_transferOp_iterate hg.continuous hf n)]

/-- **Corollary (`\label{thm:noptwise}`, `main.tex:874-877`)**: for any BHS system, there exist a
continuous observable `f` and a point `x` at which `(L_{\tilde{g}}^n f)(x)` fails to converge. -/
theorem not_pointwise_convergent_transferOp_of_bhs_system (sys : BHSSystem A) :
    ∃ (f : C(ℕ → A, ℝ)) (x : ℕ → A),
      ¬ ∃ L : ℝ, Filter.Tendsto
        (fun n : ℕ ↦ (transferOp (gTilde sys.g sys.F))^[n] f x) Filter.atTop (nhds L) := by
  let hgTilde := isDoeblinFunction_gTilde sys.hg.isDoeblinFunction sys.hM2 sys.hMF sys.hFT
  have hp_prob := bhs_νTildePos_prob sys
  have hn_prob := bhs_νTildeNeg_prob sys
  obtain ⟨n₀, p₀, hp₀⟩ :=
    exists_prefixProj_ne (by rw [measure_univ, measure_univ]) (bhs_νTilde_ne sys)
  let x₀ : ℕ → A := prependWord p₀ fun _ ↦ Classical.arbitrary A
  let S₀ : Set (ℕ → A) := cylinder (Finset.range n₀) x₀
  have hS₀_eq : S₀ = {x | TauCeti.Probability.prefixProj A n₀ x = p₀} :=
    cylinder_range_prependWord p₀ _
  have hS₀_open : IsOpen S₀ := isOpen_cylinder (Finset.range n₀) x₀
  have hS₀_closed : IsClosed S₀ := isClosed_cylinder (Finset.range n₀) x₀
  have hS₀_meas : MeasurableSet S₀ := hS₀_open.measurableSet
  let f : C(ℕ → A, ℝ) := ⟨S₀.indicator 1, by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ S₀
    · exact ContinuousAt.congr continuousAt_const
        (Filter.eventuallyEq_of_mem (hS₀_open.mem_nhds hx) fun y hy ↦
          (indicator_of_mem hy (1 : (ℕ → A) → ℝ)).symm)
    · exact ContinuousAt.congr continuousAt_const
        (Filter.eventuallyEq_of_mem (hS₀_closed.isOpen_compl.mem_nhds hx) fun y hy ↦
          (indicator_of_notMem hy (1 : (ℕ → A) → ℝ)).symm)⟩
  have hint_ne : ∫ x, f x ∂(νTildePos sys.νPos sys.F) ≠ ∫ x, f x ∂(νTildeNeg sys.νNeg sys.F) := by
    have h1 : ∫ x, f x ∂(νTildePos sys.νPos sys.F) = (νTildePos sys.νPos sys.F).real S₀ :=
      integral_indicator_one hS₀_meas
    have h2 : ∫ x, f x ∂(νTildeNeg sys.νNeg sys.F) = (νTildeNeg sys.νNeg sys.F).real S₀ :=
      integral_indicator_one hS₀_meas
    rw [h1, h2, Measure.real, Measure.real, hS₀_eq]
    intro heq
    apply hp₀
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq
  by_contra hconv_all
  push Not at hconv_all
  choose L hL using hconv_all f
  have hbnd : ∀ n : ℕ, ∀ᵐ x ∂(νTildePos sys.νPos sys.F),
      ‖(transferOp (gTilde sys.g sys.F))^[n] f x‖ ≤ 1 := by
    intro n
    refine ae_of_all _ fun x ↦ ?_
    have hf0 : ∀ y : ℕ → A, 0 ≤ f y := fun y ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) y
    have hf1 : ∀ y : ℕ → A, f y ≤ 1 := fun y ↦ by
      by_cases hy : y ∈ S₀
      · simp [f, hy]
      · simp [f, hy]
    have h01 := transferOp_iterate_bounds hgTilde hf0 hf1 n x
    rw [Real.norm_eq_abs, abs_of_nonneg h01.1]
    exact h01.2
  have hdct : Tendsto (fun n : ℕ ↦ ∫ x, (transferOp (gTilde sys.g sys.F))^[n] f x
      ∂(νTildePos sys.νPos sys.F)) atTop (nhds (∫ x, L x ∂(νTildePos sys.νPos sys.F))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦
        (continuous_transferOp_iterate hgTilde.continuous f.continuous n).aestronglyMeasurable)
      (integrable_const (1 : ℝ)) hbnd (ae_of_all _ hL)
  obtain ⟨_, hK⟩ := lem_commute sys hgTilde
  have hchain_pos : isGChain (gTilde sys.g sys.F) hgTilde (νTildePos sys.νPos sys.F) :=
    (hK _).mpr ⟨1, zero_le_one, le_rfl, by simp⟩
  have hchain_neg : isGChain (gTilde sys.g sys.F) hgTilde (νTildeNeg sys.νNeg sys.F) :=
    (hK _).mpr ⟨0, le_rfl, zero_le_one, by simp⟩
  have hshift_pos := map_shift_νTildePos sys.hM2 sys.hMF sys.hFT
    (bhs_isDoeblinMeasure_νPos sys).measurePreserving_shift sys.hν_neg
  have hshift_neg := map_shift_νTildeNeg sys.hM2 sys.hMF sys.hFT
    (bhs_isDoeblinMeasure_νNeg sys).measurePreserving_shift sys.hν_neg
  have hT_meas : Measurable (TauCeti.Probability.shift A) := TauCeti.Probability.measurable_shift
  have hshift_parity : ∀ k : ℕ,
      (νTildePos sys.νPos sys.F).map ((TauCeti.Probability.shift A)^[2 * k]) =
        νTildePos sys.νPos sys.F ∧
      (νTildeNeg sys.νNeg sys.F).map ((TauCeti.Probability.shift A)^[2 * k + 1]) =
        νTildePos sys.νPos sys.F := by
    intro k
    induction k with
    | zero => simp [hshift_neg]
    | succ k ih =>
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have h2k1 : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := by omega
      have hpos_step :
          (νTildePos sys.νPos sys.F).map ((TauCeti.Probability.shift A)^[2 * k + 1]) =
            νTildeNeg sys.νNeg sys.F := by
        rw [Function.iterate_succ',
          ← Measure.map_map hT_meas (hT_meas.iterate (2 * k)), ih.1, hshift_pos]
      have hp2 :
          (νTildePos sys.νPos sys.F).map ((TauCeti.Probability.shift A)^[2 * (k + 1)]) =
            νTildePos sys.νPos sys.F := by
        rw [h2k, Function.iterate_succ',
          ← Measure.map_map hT_meas (hT_meas.iterate (2 * k + 1)), hpos_step, hshift_neg]
      have hn2 :
          (νTildeNeg sys.νNeg sys.F).map ((TauCeti.Probability.shift A)^[2 * (k + 1)]) =
            νTildeNeg sys.νNeg sys.F := by
        rw [h2k, Function.iterate_succ',
          ← Measure.map_map hT_meas (hT_meas.iterate (2 * k + 1)), ih.2, hshift_pos]
      refine ⟨hp2, ?_⟩
      rw [h2k1, Function.iterate_succ',
        ← Measure.map_map hT_meas (hT_meas.iterate (2 * (k + 1))), hn2, hshift_neg]
  have heven_int : ∀ k : ℕ,
      ∫ x, (transferOp (gTilde sys.g sys.F))^[2 * k] f x ∂(νTildePos sys.νPos sys.F) =
        ∫ x, f x ∂(νTildePos sys.νPos sys.F) := by
    intro k
    rw [integral_transferOp_iterate hgTilde _ f.continuous (2 * k)]
    rcases eq_or_ne k 0 with rfl | hk
    · rfl
    · have hage := (hchain_pos.2 (2 * k) (by omega)).2
      rw [(hshift_parity k).1] at hage
      rw [hage]
  have hodd_int : ∀ k : ℕ,
      ∫ x, (transferOp (gTilde sys.g sys.F))^[2 * k + 1] f x ∂(νTildePos sys.νPos sys.F) =
        ∫ x, f x ∂(νTildeNeg sys.νNeg sys.F) := by
    intro k
    rw [integral_transferOp_iterate hgTilde _ f.continuous (2 * k + 1)]
    have hage := (hchain_neg.2 (2 * k + 1) (by omega)).2
    rw [(hshift_parity k).2] at hage
    rw [hage]
  have heven_sub : Tendsto (fun k : ℕ ↦ ∫ x, (transferOp (gTilde sys.g sys.F))^[2 * k] f x
      ∂(νTildePos sys.νPos sys.F)) atTop (nhds (∫ x, L x ∂(νTildePos sys.νPos sys.F))) :=
    hdct.comp (tendsto_atTop_atTop_of_monotone
      (fun a b hab ↦ by omega) (fun b ↦ ⟨b, by omega⟩))
  have hodd_sub : Tendsto (fun k : ℕ ↦ ∫ x, (transferOp (gTilde sys.g sys.F))^[2 * k + 1] f x
      ∂(νTildePos sys.νPos sys.F)) atTop (nhds (∫ x, L x ∂(νTildePos sys.νPos sys.F))) :=
    hdct.comp (tendsto_atTop_atTop_of_monotone
      (fun a b hab ↦ by omega) (fun b ↦ ⟨b, by omega⟩))
  rw [funext heven_int] at heven_sub
  rw [funext hodd_int] at hodd_sub
  have heven_lim : ∫ x, L x ∂(νTildePos sys.νPos sys.F) =
      ∫ x, f x ∂(νTildePos sys.νPos sys.F) :=
    tendsto_nhds_unique heven_sub tendsto_const_nhds
  have hodd_lim : ∫ x, L x ∂(νTildePos sys.νPos sys.F) =
      ∫ x, f x ∂(νTildeNeg sys.νNeg sys.F) :=
    tendsto_nhds_unique hodd_sub tendsto_const_nhds
  exact hint_ne (heven_lim.symm.trans hodd_lim)

private lemma ergodic_mutuallySingular_of_ne {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Ergodic T μ) (hν : Ergodic T ν) (hne : μ ≠ ν) : μ ⟂ₘ ν := by
  have hle : ν.withDensity (μ.rnDeriv ν) ≤ μ := Measure.withDensity_rnDeriv_le μ ν
  have : IsFiniteMeasure (ν.withDensity (μ.rnDeriv ν)) := isFiniteMeasure_of_le μ hle
  have hmp_ac : MeasurePreserving T (ν.withDensity (μ.rnDeriv ν))
      (ν.withDensity (μ.rnDeriv ν)) :=
    hμ.toMeasurePreserving.withDensity_rnDeriv hν.toMeasurePreserving
  obtain ⟨c, hc⟩ :=
    hν.eq_smul_of_absolutelyContinuous hmp_ac (withDensity_absolutelyContinuous ν _)
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [zero_smul] at hc
    have hsing : μ.singularPart ν = μ := by
      simpa only [hc, zero_add] using Measure.rnDeriv_add_singularPart μ ν
    rw [← hsing]
    exact μ.mutuallySingular_singularPart ν
  · exfalso
    have hνμ : ν ≪ μ := by
      refine Measure.AbsolutelyContinuous.mk fun s _ hμs ↦ ?_
      have hcs : (c • ν) s = 0 :=
        le_antisymm ((hc ▸ hle s).trans_eq hμs) zero_le
      rw [smul_apply, smul_eq_mul, mul_eq_zero] at hcs
      exact hcs.resolve_left hc0
    exact hne (hμ.eq_of_absolutelyContinuous hν.toMeasurePreserving hνμ).symm

omit [Nonempty A] in
/-- **Theorem (`\label{thm:main2}`, `main.tex:999-1018`)**: if `\nu_+` and `\nu_-` are
`T`-ergodic, then the unique Doeblin measure `\tilde{\mu} = \frac{1}{2}(\tilde{\nu}_+ +
\tilde{\nu}_-)` is not weakly mixing. -/
theorem not_weaklyMixing_of_bhs_system (sys : BHSSystem A)
    (hErgPos : Ergodic (TauCeti.Probability.shift A) sys.νPos)
    (hErgNeg : Ergodic (TauCeti.Probability.shift A) sys.νNeg) :
    ¬ MeasureTheory.IsWeaklyMixing (TauCeti.Probability.shift A)
      ((1 / 2 : ℝ≥0∞) • νTildePos sys.νPos sys.F +
        (1 / 2 : ℝ≥0∞) • νTildeNeg sys.νNeg sys.F) := by
  have hpos0 := (bhs_isDoeblinMeasure_νPos sys).1
  have hneg0 := (bhs_isDoeblinMeasure_νNeg sys).1
  have hp_prob := bhs_νTildePos_prob sys
  have hn_prob := bhs_νTildeNeg_prob sys
  have hhalf_ne_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hsing : sys.νPos ⟂ₘ sys.νNeg := ergodic_mutuallySingular_of_ne hErgPos hErgNeg sys.hν_ne
  obtain ⟨s₀, hs₀, hpos_s₀, hneg_s₀c⟩ := hsing
  have hF_meas : Measurable (sys.F : (ℕ → A) → (ℕ → A)) := homeomorph_measurable sys.F
  have hT_meas : Measurable (TauCeti.Probability.shift A) := TauCeti.Probability.measurable_shift
  let S : Set (ℕ → A) := (sys.F ⁻¹' s₀)ᶜ
  have hS_meas : MeasurableSet S := (hF_meas hs₀).compl
  have hpos_S : νTildePos sys.νPos sys.F S = 1 := by
    have hSc : νTildePos sys.νPos sys.F Sᶜ = 0 := by
      rw [compl_compl, νTildePos_def, Measure.map_apply hF_meas (hF_meas hs₀)]
      have hpre : sys.F ⁻¹' (sys.F ⁻¹' s₀) = s₀ := by
        ext x
        simp only [mem_preimage]
        have hFF : sys.F (sys.F x) = x := congrFun sys.hF2 x
        rw [hFF]
      rw [hpre]
      exact hpos_s₀
    have huniv : νTildePos sys.νPos sys.F S + νTildePos sys.νPos sys.F Sᶜ = 1 := by
      rw [measure_add_measure_compl hS_meas, measure_univ]
    rw [hSc, add_zero] at huniv
    exact huniv
  have hneg_S : νTildeNeg sys.νNeg sys.F S = 0 := by
    rw [νTildeNeg_def, Measure.map_apply hF_meas hS_meas]
    have hpre : sys.F ⁻¹' S = s₀ᶜ := by
      ext x
      simp only [S, mem_preimage, mem_compl_iff]
      have hFF : sys.F (sys.F x) = x := congrFun sys.hF2 x
      rw [hFF]
    rw [hpre]
    exact hneg_s₀c
  let μTilde := (1 / 2 : ℝ≥0∞) • νTildePos sys.νPos sys.F +
    (1 / 2 : ℝ≥0∞) • νTildeNeg sys.νNeg sys.F
  have hhalf_toReal : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  have hμTilde_real : ∀ E : Set (ℕ → A),
      μTilde.real E = (1 / 2) * (νTildePos sys.νPos sys.F).real E +
        (1 / 2) * (νTildeNeg sys.νNeg sys.F).real E := by
    intro E
    simp only [μTilde, Measure.real, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top hhalf_ne_top (measure_ne_top _ E))
        (ENNReal.mul_ne_top hhalf_ne_top (measure_ne_top _ E)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, hhalf_toReal]
  have hμS : μTilde.real S = 1 / 2 := by
    rw [hμTilde_real S, Measure.real, Measure.real, hpos_S, hneg_S]
    norm_num
  have hshift_pos := map_shift_νTildePos sys.hM2 sys.hMF sys.hFT
    (bhs_isDoeblinMeasure_νPos sys).measurePreserving_shift sys.hν_neg
  have hshift_neg := map_shift_νTildeNeg sys.hM2 sys.hMF sys.hFT
    (bhs_isDoeblinMeasure_νNeg sys).measurePreserving_shift sys.hν_neg
  have hshift_k : ∀ k : ℕ,
      (νTildePos sys.νPos sys.F).map ((TauCeti.Probability.shift A)^[k]) =
        if Even k then νTildePos sys.νPos sys.F else νTildeNeg sys.νNeg sys.F := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ',
        ← Measure.map_map hT_meas (hT_meas.iterate k), ih]
      by_cases hk : Even k
      · have hodd : ¬ Even (k + 1) := by
          rw [Nat.even_add_one]; exact not_not.mpr hk
        simp [hk, hodd, hshift_pos]
      · have heven : Even (k + 1) := Nat.even_add_one.mpr hk
        simp [hk, heven, hshift_neg]
  have hterm : ∀ k : ℕ,
      |μTilde.real ((TauCeti.Probability.shift A)^[k] ⁻¹' S ∩ S) -
        μTilde.real S * μTilde.real S| = 1 / 4 := by
    intro k
    have hneg_inter :
        (νTildeNeg sys.νNeg sys.F).real ((TauCeti.Probability.shift A)^[k] ⁻¹' S ∩ S) = 0 := by
      have h0 :
          νTildeNeg sys.νNeg sys.F ((TauCeti.Probability.shift A)^[k] ⁻¹' S ∩ S) = 0 :=
        measure_mono_null inter_subset_right hneg_S
      simp [Measure.real, h0]
    have hpos_Sc : νTildePos sys.νPos sys.F Sᶜ = 0 := by
      rw [prob_compl_eq_one_sub hS_meas, hpos_S, tsub_self]
    have hpos_inter :
        (νTildePos sys.νPos sys.F).real ((TauCeti.Probability.shift A)^[k] ⁻¹' S ∩ S) =
          ((νTildePos sys.νPos sys.F).map ((TauCeti.Probability.shift A)^[k])).real S := by
      have hdiff :
          νTildePos sys.νPos sys.F ((TauCeti.Probability.shift A)^[k] ⁻¹' S \ S) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hpos_Sc
      have hunion : (TauCeti.Probability.shift A)^[k] ⁻¹' S =
          ((TauCeti.Probability.shift A)^[k] ⁻¹' S ∩ S) ∪
            ((TauCeti.Probability.shift A)^[k] ⁻¹' S \ S) :=
        (inter_union_sdiff _ _).symm
      have heq_meas :
          νTildePos sys.νPos sys.F ((TauCeti.Probability.shift A)^[k] ⁻¹' S ∩ S) =
            νTildePos sys.νPos sys.F ((TauCeti.Probability.shift A)^[k] ⁻¹' S) := by
        conv_rhs => rw [hunion]
        rw [measure_union disjoint_inf_sdiff
          ((hS_meas.preimage (hT_meas.iterate k)).diff hS_meas), hdiff, add_zero]
      rw [Measure.real, heq_meas, Measure.real,
        Measure.map_apply (hT_meas.iterate k) hS_meas]
    rw [hμTilde_real, hpos_inter, hneg_inter, hshift_k, hμS]
    by_cases hk : Even k
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk)), Measure.real, hpos_S,
        ENNReal.toReal_one]
      norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h)), Measure.real, hneg_S,
        ENNReal.toReal_zero]
      norm_num
  intro hwm
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      |μTilde.real ((TauCeti.Probability.shift A)^[k] ⁻¹' S ∩ S) * μTilde.real Set.univ -
        μTilde.real S * μTilde.real S|) atTop (nhds 0) :=
    hwm.tendsto_cesaro_abs_sub hS_meas hS_meas
  have huniv_real : μTilde.real Set.univ = 1 := by
    rw [hμTilde_real, Measure.real, Measure.real, measure_univ, measure_univ, ENNReal.toReal_one]
    norm_num
  simp_rw [huniv_real, mul_one, hterm] at htend
  have hcesaro : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, (1 / 4 : ℝ) = 1 / 4 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have htend_quarter : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, (1 / 4 : ℝ))
      atTop (nhds (1 / 4)) :=
    tendsto_const_nhds.congr' (hcesaro.mono fun _ h ↦ h.symm)
  have hzero : (1 / 4 : ℝ) = 0 := tendsto_nhds_unique htend_quarter htend
  norm_num at hzero

end SectionThreeConsequences

/-! ### Appendix Lemma 3 (Inductive Majority Agreement) -/

section AppendixLemmaThree

/-- **Appendix Lemma 3 (`\label{lem:inint}`, `main.tex:1245-1258`)**: inductive majority agreement
above `j_0 = \max(O_{k_0})`. If `x^{(1)}` and `x^{(2)}` have equal majority sign on `C_{k_0}` and
for every `j > j_0`, either `S_j = C_{k_0}` or `S_j \subseteq [j_0 + 1, j - 1]`, and `x^{(1)}_j =
x^{(2)}_j` whenever `S_j` has equal majority sign, then `x^{(1)}_j = x^{(2)}_j` for all
`j > j_0`. -/
theorem majority_agreement_induction (j₀ : ℤ) (C₀ : Finset ℤ) (S : ℤ → Finset ℤ)
    (x₁ x₂ : ℤ → Bool)
    (hC₀ : majoritySign x₁ C₀ = majoritySign x₂ C₀)
    (hS : ∀ j : ℤ, j₀ < j → S j = C₀ ∨ ∀ k ∈ S j, j₀ + 1 ≤ k ∧ k < j)
    (hstep : ∀ j : ℤ, j₀ < j → majoritySign x₁ (S j) = majoritySign x₂ (S j) → x₁ j = x₂ j) :
    ∀ j : ℤ, j₀ < j → x₁ j = x₂ j := by
  suffices hmain : ∀ (d : ℕ) (j : ℤ), j₀ < j → (j - (j₀ + 1)).toNat ≤ d → x₁ j = x₂ j from
    fun j hj ↦ hmain (j - (j₀ + 1)).toNat j hj le_rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro j hj hd
    refine hstep j hj ?_
    rcases hS j hj with hCj | hsub
    · rw [hCj]
      exact hC₀
    · refine majoritySign_congr fun k hk ↦ ?_
      obtain ⟨hk_lo, hk_hi⟩ := hsub k hk
      have hk_gt : j₀ < k := by omega
      have hlt : (k - (j₀ + 1)).toNat < d := by omega
      exact ih (k - (j₀ + 1)).toNat hlt k hk_gt le_rfl

end AppendixLemmaThree

end Papers.arxiv_2303_13891
