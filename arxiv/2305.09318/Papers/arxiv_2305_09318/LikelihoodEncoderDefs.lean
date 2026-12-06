module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyan Niu, Deniz Gündüz, Bo Bai, Wei Han,
   "Conditional Rate-Distortion-Perception Trade-Off", arXiv:2305.09318 (v1),
   https://arxiv.org/abs/2305.09318. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2305_09318.ChannelSynthesis
public import Papers.arxiv_2305_09318.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Likelihood Encoder, Random Codebook Ensemble, and Auxiliary System Definitions

Single-letter Bayes conditioning, conditional mutual information bridges, random codebook
ensemble $\mathcal{C}^{(n)}$, likelihood encoder $\mathbf{F}_{M \mid X^n Z^n K}$, stochastic
decoder $\mathbf{G}_{Y^n \mid Z^n M K}$, and auxiliary distribution $\mathbf{Q}_{X^n Y^n Z^n M K}$
from Niu–Gündüz–Bai–Han (`arXiv:2305.09318v1`, Section IV, lines 371–450).

## Main declarations

- `Papers.arxiv_2305_09318.condSourceGivenZ`, `Papers.arxiv_2305_09318.condAuxPrior`,
  `Papers.arxiv_2305_09318.backwardSourceChannel`,
  `Papers.arxiv_2305_09318.forwardOutputChannel`,
  `Papers.arxiv_2305_09318.bayes_backwardSourceChannel`,
  `Papers.arxiv_2305_09318.toReal_bayes_backwardSourceChannel`,
  `Papers.arxiv_2305_09318.channelOutputPMF_condAuxPrior_backwardSourceChannel`,
  `Papers.arxiv_2305_09318.avgCondMutualInfo_backwardSourceChannel`,
  `Papers.arxiv_2305_09318.avgCondMutualInfo_forwardOutputChannel`.
- `Papers.arxiv_2305_09318.LocalCodebook`, `Papers.arxiv_2305_09318.CondCodebook`,
  `Papers.arxiv_2305_09318.flattenLocalCodebookEquiv`,
  `Papers.arxiv_2305_09318.biLocalCodebookEnsemble`,
  `Papers.arxiv_2305_09318.codebookEnsemble`,
  `Papers.arxiv_2305_09318.expectCodebookEnsemble`,
  `Papers.arxiv_2305_09318.likelihoodEncoder`, `Papers.arxiv_2305_09318.likelihoodDecoder`,
  `Papers.arxiv_2305_09318.likelihoodCode`, `Papers.arxiv_2305_09318.auxiliarySystemPMF`,
  `Papers.arxiv_2305_09318.auxiliarySourceOutputPMF`,
  `Papers.arxiv_2305_09318.auxiliaryOutputSideInfoPMF`,
  `Papers.arxiv_2305_09318.targetOutputSideInfoPMF`,
  `Papers.arxiv_2305_09318.singleLetterSourceOutputPMF`.

## Source correspondence

In `main.tex` (Section IV,
lines 371–450):
- Single-letter reverse/forward channel factorization (lines 375–389): `condSourceGivenZ` through
  `avgCondMutualInfo_forwardOutputChannel`.
- Likelihood encoder, decoder, and auxiliary distribution $\mathbf{Q}$ (lines 390–446):
  `LocalCodebook` through `singleLetterSourceOutputPMF`.

## Formalization Notes

None.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2305_09318
/-! ### Single-letter Bayes conditioning and conditional mutual information bridges -/

section BayesConditioning
variable {X Z U Y : Type*}

private lemma map_equiv_apply' {α β : Type*} (e : α ≃ β) (p : PMF α) (b : β) :
    p.map e b = p (e.symm b) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    have hne : b ≠ e a := fun h ↦ ha ((e.symm_apply_eq.mpr h).symm)
    simp [hne]

private lemma sum_mul_const_sum {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (a : ℝ) (g : α → β → ℝ) :
    (∑ x : α, f x * (a * ∑ y : β, g x y)) = a * ∑ y : β, ∑ x : α, f x * g x y := by
  calc ∑ x : α, f x * (a * ∑ y : β, g x y)
      = ∑ x : α, ∑ y : β, a * (f x * g x y) := Finset.sum_congr rfl fun x _ ↦ by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ y : β, ∑ x : α, a * (f x * g x y) := Finset.sum_comm
    _ = a * ∑ y : β, ∑ x : α, f x * g x y := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm

private lemma sum_mul_sum_comm {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (g : α → β → ℝ) :
    (∑ x : α, f x * ∑ y : β, g x y) = ∑ y : β, ∑ x : α, f x * g x y := by
  simpa using sum_mul_const_sum f 1 g

private lemma piSplit_toReal_general' {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (μ : ∀ j, PMF (α j)) (i : ι) (a : α i) (rest : ∀ k : {k // k ≠ i}, α k.1) :
    (PMF.pi μ ((Equiv.piSplitAt i α).symm (a, rest))).toReal =
      (μ i a).toReal * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal := by
  let eqv := (Equiv.piSplitAt i α).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change (μ k.1 (eqv (a, rest) k.1)).toReal = (μ k.1 (rest k)).toReal; rw [hk]

private lemma sum_pi_eval_mul_general' {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ j, Fintype (α j)] (μ : ∀ j, PMF (α j)) (i : ι) (g : α i → ℝ) :
    (∑ z : ∀ j, α j, (PMF.pi μ z).toReal * g (z i)) = ∑ a : α i, (μ i a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i α).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α i) (rest : ∀ k : {k // k ≠ i}, α k.1),
      (PMF.pi μ (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ i a).toReal * g a) * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal :=
    fun a rest ↦ by
      have hi : eqv (a, rest) i = a := by simp [eqv]
      rw [hi, piSplit_toReal_general' μ i a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1)).sum_toReal_eq_one, mul_one]

private lemma pmfShannonEntropyReal_map_equiv' {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : PMF α) :
    pmfShannonEntropyReal (p.map e) = pmfShannonEntropyReal p := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  let em : α ≃ᵐ β := ⟨e, Measurable.of_discrete, Measurable.of_discrete⟩
  rw [← shannonEntropyReal_toMeasure (p.map e), ← shannonEntropyReal_toMeasure p]
  change shannonEntropyReal ((p.map em).toMeasure) = _
  rw [← PMF.toMeasure_map _ _ em.measurable, shannonEntropyReal_map_equiv em]

private lemma map_uz_apply' [Fintype X]
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (u : U) (z : Z) :
    ((channelJointPMF P_XZ W_U).map (fun xzu ↦ (xzu.2, xzu.1.2))) (u, z) =
      ∑ x : X, P_XZ (x, z) * W_U (x, z) u := by
  let e : (X × Z) × U ≃ X × (U × Z) :=
    { toFun := fun xzu ↦ (xzu.1.1, (xzu.2, xzu.1.2))
      invFun := fun w ↦ ((w.1, w.2.2), w.2.1)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hcomp : (channelJointPMF P_XZ W_U).map (fun xzu ↦ (xzu.2, xzu.1.2)) =
      ((channelJointPMF P_XZ W_U).map e).map Prod.snd := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, PMF.map_snd_apply_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_equiv_apply' e, show e.symm (x, (u, z)) = ((x, z), u) from rfl, channelJointPMF_apply]

/-- Conditional source distribution $P_{X \mid Z}(\cdot \mid z)$ given side-information symbol
`z : Z` (defaulting to a point mass when $P_Z(z) = 0$). -/
@[nolint defsWithUnderscore]
def condSourceGivenZ [Fintype X] [Nonempty X] (P_XZ : PMF (X × Z)) (z : Z) :
    PMF X := by
  classical
  exact if hz : P_XZ.map Prod.snd z ≠ 0 then
    PMF.ofFintype (fun x ↦ P_XZ (x, z) * (P_XZ.map Prod.snd z)⁻¹) (by
      rw [← Finset.sum_mul, ← P_XZ.map_snd_apply_fintype z]
      exact ENNReal.mul_inv_cancel hz ((P_XZ.map Prod.snd).apply_ne_top z))
  else PMF.pure (Classical.arbitrary X)

/-- Unconditional Bayes product identity $P_Z(z) P_{X \mid Z}(x \mid z) = P_{XZ}(x, z)$. -/
@[grind =]
theorem map_snd_mul_condSourceGivenZ_apply [Fintype X] [Nonempty X]
    (P_XZ : PMF (X × Z)) (x : X) (z : Z) :
    P_XZ.map Prod.snd z * condSourceGivenZ P_XZ z x = P_XZ (x, z) := by
  classical
  rw [condSourceGivenZ]
  split_ifs with hz
  · rw [PMF.ofFintype_apply, mul_comm (P_XZ (x, z)), ← mul_assoc,
      ENNReal.mul_inv_cancel hz ((P_XZ.map Prod.snd).apply_ne_top z), one_mul]
  · rw [not_ne_iff] at hz
    have hsum : ∑ x' : X, P_XZ (x', z) = 0 := by rw [← P_XZ.map_snd_apply_fintype z, hz]
    rw [hz, zero_mul, Finset.sum_eq_zero_iff.mp hsum x (Finset.mem_univ x)]

/-- Conditioned auxiliary prior $\bar{P}_{U \mid Z}(\cdot \mid z)$ induced by source distribution
`P_XZ` and auxiliary test channel `W_U : X × Z → PMF U` (Section IV, line 392). -/
@[nolint defsWithUnderscore]
def condAuxPrior [Fintype X] [Fintype U] [Nonempty U]
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (z : Z) : PMF U := by
  classical
  exact if hz : P_XZ.map Prod.snd z ≠ 0 then
    PMF.ofFintype (fun u ↦ (∑ x : X, P_XZ (x, z) * W_U (x, z) u) * (P_XZ.map Prod.snd z)⁻¹) (by
      rw [← Finset.sum_mul, Finset.sum_comm]
      have hrow : ∀ x : X, (∑ u : U, P_XZ (x, z) * W_U (x, z) u) = P_XZ (x, z) := fun x ↦ by
        have hsum_u : ∑ u : U, W_U (x, z) u = 1 :=
          (tsum_fintype fun u ↦ W_U (x, z) u).symm.trans (W_U (x, z)).tsum_coe
        rw [← Finset.mul_sum, hsum_u, mul_one]
      simp_rw [hrow, ← P_XZ.map_snd_apply_fintype z]
      exact ENNReal.mul_inv_cancel hz ((P_XZ.map Prod.snd).apply_ne_top z))
  else PMF.pure (Classical.arbitrary U)

/-- Unconditional marginal identity
$P_Z(z) \bar{P}_{U \mid Z}(u \mid z) = \sum_{x \in X} P_{XZ}(x, z) W_U(u \mid x, z)$. -/
@[grind =]
theorem map_snd_mul_condAuxPrior_apply [Fintype X] [Fintype U] [Nonempty U]
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (z : Z) (u : U) :
    P_XZ.map Prod.snd z * condAuxPrior P_XZ W_U z u = ∑ x : X, P_XZ (x, z) * W_U (x, z) u := by
  classical
  rw [condAuxPrior]
  split_ifs with hz
  · rw [PMF.ofFintype_apply, mul_comm (∑ x : X, _), ← mul_assoc,
      ENNReal.mul_inv_cancel hz ((P_XZ.map Prod.snd).apply_ne_top z), one_mul]
  · rw [not_ne_iff] at hz
    have hsum : ∑ x : X, P_XZ (x, z) = 0 := by rw [← P_XZ.map_snd_apply_fintype z, hz]
    rw [hz, zero_mul]
    symm
    exact Finset.sum_eq_zero fun x _ ↦ by
      rw [Finset.sum_eq_zero_iff.mp hsum x (Finset.mem_univ x), zero_mul]

/-- Conditioned backward source channel $\bar{P}_{X \mid Z U}(\cdot \mid z, u)$ (Section IV,
lines 397–401 & 434). -/
@[nolint defsWithUnderscore]
def backwardSourceChannel [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (z : Z) : DiscreteChannel U X := by
  classical
  exact fun u ↦
    if hzu : P_XZ.map Prod.snd z * condAuxPrior P_XZ W_U z u ≠ 0 then
      PMF.ofFintype
        (fun x ↦ (P_XZ (x, z) * W_U (x, z) u) *
          (P_XZ.map Prod.snd z * condAuxPrior P_XZ W_U z u)⁻¹)
        (by
          rw [← Finset.sum_mul, ← map_snd_mul_condAuxPrior_apply]
          exact ENNReal.mul_inv_cancel hzu
            (ENNReal.mul_ne_top ((P_XZ.map Prod.snd).apply_ne_top z)
              ((condAuxPrior P_XZ W_U z).apply_ne_top u)))
    else PMF.pure (Classical.arbitrary X)

/-- Conditioned forward output channel
$\bar{P}_{Y \mid Z U}(\cdot \mid z, u) = W_Y(\cdot \mid u, z)$ (Section IV, lines 409–410 & 434). -/
@[nolint defsWithUnderscore]
def forwardOutputChannel (W_Y : U × Z → PMF Y) (z : Z) : DiscreteChannel U Y :=
  fun u ↦ W_Y (u, z)

/-- Definitional unfolding of `forwardOutputChannel`. -/
lemma forwardOutputChannel_def (W_Y : U × Z → PMF Y) (z : Z) :
    forwardOutputChannel W_Y z = fun u ↦ W_Y (u, z) := by rfl

/-- Exact `ℝ≥0∞`-valued Bayes factorization:
$P_Z(z) \bar{P}_{U \mid Z}(u \mid z) \bar{P}_{X \mid Z U}(x \mid z, u) =
  P_{XZ}(x, z) W_U(u \mid x, z)$. -/
@[grind =]
theorem bayes_backwardSourceChannel [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (x : X) (z : Z) (u : U) :
    P_XZ.map Prod.snd z * condAuxPrior P_XZ W_U z u * backwardSourceChannel P_XZ W_U z u x =
      P_XZ (x, z) * W_U (x, z) u := by
  classical
  rw [backwardSourceChannel]
  split_ifs with hzu
  · rw [PMF.ofFintype_apply, mul_comm (P_XZ (x, z) * W_U (x, z) u), ← mul_assoc,
      ENNReal.mul_inv_cancel hzu
        (ENNReal.mul_ne_top ((P_XZ.map Prod.snd).apply_ne_top z)
          ((condAuxPrior P_XZ W_U z).apply_ne_top u)),
      one_mul]
  · rw [not_ne_iff] at hzu
    have hsum : ∑ x' : X, P_XZ (x', z) * W_U (x', z) u = 0 := by
      rw [← map_snd_mul_condAuxPrior_apply P_XZ W_U z u, hzu]
    rw [hzu, zero_mul, Finset.sum_eq_zero_iff.mp hsum x (Finset.mem_univ x)]

/-- Exact real-valued Bayes factorization:
$P_Z(z) \bar{P}_{U \mid Z}(u \mid z) \bar{P}_{X \mid Z U}(x \mid z, u) =
  P_{XZ}(x, z) W_U(u \mid x, z)$. -/
theorem toReal_bayes_backwardSourceChannel [Fintype X] [Fintype U]
    [Nonempty X] [Nonempty U] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (x : X) (z : Z) (u : U) :
    (P_XZ.map Prod.snd z).toReal * (condAuxPrior P_XZ W_U z u).toReal *
      (backwardSourceChannel P_XZ W_U z u x).toReal =
      (P_XZ (x, z)).toReal * (W_U (x, z) u).toReal := by
  simp_rw [← ENNReal.toReal_mul, bayes_backwardSourceChannel]

/-- Passing `condAuxPrior P_XZ W_U z` through `backwardSourceChannel P_XZ W_U z` recovers the
conditioned source distribution `condSourceGivenZ P_XZ z` for every `z : Z`. -/
@[simp, grind =]
theorem channelOutputPMF_condAuxPrior_backwardSourceChannel [Fintype X] [Fintype U]
    [Nonempty X] [Nonempty U] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (z : Z) :
    channelOutputPMF (condAuxPrior P_XZ W_U z) (backwardSourceChannel P_XZ W_U z) =
      condSourceGivenZ P_XZ z := by
  classical
  by_cases hz : P_XZ.map Prod.snd z ≠ 0
  · ext x
    rw [channelOutputPMF_apply_fintype, condSourceGivenZ, dite_eq_left hz, PMF.ofFintype_apply]
    have hmul : P_XZ.map Prod.snd z *
        (∑ u : U, condAuxPrior P_XZ W_U z u * backwardSourceChannel P_XZ W_U z u x) =
        P_XZ (x, z) := by
      rw [Finset.mul_sum]
      have hterm : ∀ u : U,
          P_XZ.map Prod.snd z *
            (condAuxPrior P_XZ W_U z u * backwardSourceChannel P_XZ W_U z u x) =
            P_XZ (x, z) * W_U (x, z) u := fun u ↦ by
        rw [← mul_assoc, bayes_backwardSourceChannel]
      have hsum_u : ∑ u : U, W_U (x, z) u = 1 :=
        (tsum_fintype fun u ↦ W_U (x, z) u).symm.trans (W_U (x, z)).tsum_coe
      simp_rw [hterm, ← Finset.mul_sum, hsum_u, mul_one]
    rw [← hmul, mul_comm (P_XZ.map Prod.snd z), mul_assoc,
      ENNReal.mul_inv_cancel hz ((P_XZ.map Prod.snd).apply_ne_top z), mul_one]
  · have hz0 : P_XZ.map Prod.snd z = 0 := not_ne_iff.mp hz
    have hchan : backwardSourceChannel P_XZ W_U z =
        fun _ : U ↦ PMF.pure (Classical.arbitrary X) := by
      funext u
      rw [backwardSourceChannel, dite_eq_right (by simp [hz0])]
    rw [condSourceGivenZ, dite_eq_right hz, hchan, channelOutputPMF_def, PMF.bind_const]

private lemma avgCondMutualInfo_eq_entropies [Fintype Z] [Fintype U] [Fintype Y]
    (P_Z : PMF Z) (P_U : Z → PMF U) (W_V : Z → DiscreteChannel U Y) :
    avgCondMutualInfo P_Z P_U W_V =
      (pmfShannonEntropyReal (channelJointPMF P_Z P_U) +
        pmfShannonEntropyReal (channelJointPMF P_Z (fun z ↦ channelOutputPMF (P_U z) (W_V z))) -
        pmfShannonEntropyReal P_Z -
        pmfShannonEntropyReal
          (channelJointPMF P_Z (fun z ↦ channelJointPMF (P_U z) (W_V z)))) /
        Real.log 2 := by
  rw [avgCondMutualInfo_def]
  have hpt : ∀ z : Z, (P_Z z).toReal * channelMutualInfo (P_U z) (W_V z) =
      ((P_Z z).toReal * pmfShannonEntropyReal (P_U z) +
        (P_Z z).toReal * pmfShannonEntropyReal (channelOutputPMF (P_U z) (W_V z)) -
        (P_Z z).toReal * pmfShannonEntropyReal (channelJointPMF (P_U z) (W_V z))) /
        Real.log 2 := fun z ↦ by
    rw [channelMutualInfo_def, pmfShannonEntropyReal_channelJointPMF (P_U z) (W_V z)]; ring
  simp_rw [hpt, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 1
  have h1 := pmfShannonEntropyReal_channelJointPMF P_Z P_U
  have h2 := pmfShannonEntropyReal_channelJointPMF P_Z (fun z ↦ channelOutputPMF (P_U z) (W_V z))
  have h3 := pmfShannonEntropyReal_channelJointPMF P_Z (fun z ↦ channelJointPMF (P_U z) (W_V z))
  linarith

/-- Bridge between `avgCondMutualInfo` of the backward source channel and
`singleLetterCondMutualInfo P_XZ W_U` ($I(X; U \mid Z)$). -/
theorem avgCondMutualInfo_backwardSourceChannel [Fintype X] [Fintype Z] [Fintype U]
    [Nonempty X] [Nonempty U] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) :
    avgCondMutualInfo (P_XZ.map Prod.snd) (condAuxPrior P_XZ W_U)
      (backwardSourceChannel P_XZ W_U) = singleLetterCondMutualInfo P_XZ W_U := by
  rw [avgCondMutualInfo_eq_entropies]
  simp_rw [channelOutputPMF_condAuxPrior_backwardSourceChannel]
  have h1 : pmfShannonEntropyReal (channelJointPMF (P_XZ.map Prod.snd) (condAuxPrior P_XZ W_U)) =
      pmfShannonEntropyReal ((channelJointPMF P_XZ W_U).map (fun xzu ↦ (xzu.2, xzu.1.2))) := by
    have heq : channelJointPMF (P_XZ.map Prod.snd) (condAuxPrior P_XZ W_U) =
        ((channelJointPMF P_XZ W_U).map (fun xzu ↦ (xzu.2, xzu.1.2))).map (Equiv.prodComm U Z) := by
      ext ⟨z, u⟩
      rw [channelJointPMF_apply, map_snd_mul_condAuxPrior_apply,
        map_equiv_apply' (Equiv.prodComm U Z),
        show (Equiv.prodComm U Z).symm (z, u) = (u, z) from rfl, map_uz_apply']
    rw [heq, pmfShannonEntropyReal_map_equiv' (Equiv.prodComm U Z)]
  have h2 : pmfShannonEntropyReal (channelJointPMF (P_XZ.map Prod.snd) (condSourceGivenZ P_XZ)) =
      pmfShannonEntropyReal P_XZ := by
    have heq : channelJointPMF (P_XZ.map Prod.snd) (condSourceGivenZ P_XZ) =
        P_XZ.map (Equiv.prodComm X Z) := by
      ext ⟨z, x⟩
      rw [channelJointPMF_apply, map_snd_mul_condSourceGivenZ_apply,
        map_equiv_apply' (Equiv.prodComm X Z)]; rfl
    rw [heq, pmfShannonEntropyReal_map_equiv' (Equiv.prodComm X Z)]
  have h3 : pmfShannonEntropyReal
      (channelJointPMF (P_XZ.map Prod.snd)
        (fun z ↦ channelJointPMF (condAuxPrior P_XZ W_U z) (backwardSourceChannel P_XZ W_U z))) =
      pmfShannonEntropyReal (channelJointPMF P_XZ W_U) := by
    let e : (X × Z) × U ≃ Z × (U × X) :=
      { toFun := fun w ↦ (w.1.2, (w.2, w.1.1))
        invFun := fun w ↦ ((w.2.2, w.1), w.2.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have heq : channelJointPMF (P_XZ.map Prod.snd)
        (fun z ↦ channelJointPMF (condAuxPrior P_XZ W_U z) (backwardSourceChannel P_XZ W_U z)) =
        (channelJointPMF P_XZ W_U).map e := by
      ext ⟨z, ⟨u, x⟩⟩
      rw [channelJointPMF_apply, channelJointPMF_apply, ← mul_assoc, bayes_backwardSourceChannel,
        map_equiv_apply' e, show e.symm (z, (u, x)) = ((x, z), u) from rfl, channelJointPMF_apply]
    rw [heq, pmfShannonEntropyReal_map_equiv' e]
  rw [h1, h2, h3, singleLetterCondMutualInfo_def]
  simp only [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def]; ring

/-- Bridge between `avgCondMutualInfo` of the forward output channel and
`auxOutputCondMutualInfo P_XZ W_U W_Y` ($I(Y; U \mid Z)$). -/
theorem avgCondMutualInfo_forwardOutputChannel [Fintype X] [Fintype Z] [Fintype U] [Fintype Y]
    [Nonempty U] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (W_Y : U × Z → PMF Y) :
    avgCondMutualInfo (P_XZ.map Prod.snd) (condAuxPrior P_XZ W_U)
      (forwardOutputChannel W_Y) = auxOutputCondMutualInfo P_XZ W_U W_Y := by
  set P_UZ : PMF (U × Z) := (channelJointPMF P_XZ W_U).map (fun xzu ↦ (xzu.2, xzu.1.2))
  have hPUZ_apply : ∀ u z, P_UZ (u, z) = P_XZ.map Prod.snd z * condAuxPrior P_XZ W_U z u :=
    fun u z ↦ (map_uz_apply' P_XZ W_U u z).trans (map_snd_mul_condAuxPrior_apply P_XZ W_U z u).symm
  have hPUZ_snd : P_UZ.map Prod.snd = P_XZ.map Prod.snd := by
    dsimp [P_UZ]
    rw [PMF.map_comp,
      show (Prod.snd ∘ fun xzu : (X × Z) × U ↦ (xzu.2, xzu.1.2)) = Prod.snd ∘ Prod.fst from rfl,
      ← PMF.map_comp, map_fst_channelJointPMF]
  rw [avgCondMutualInfo_eq_entropies]
  have h1 : pmfShannonEntropyReal (channelJointPMF (P_XZ.map Prod.snd) (condAuxPrior P_XZ W_U)) =
      pmfShannonEntropyReal P_UZ := by
    have heq : channelJointPMF (P_XZ.map Prod.snd) (condAuxPrior P_XZ W_U) =
        P_UZ.map (Equiv.prodComm U Z) := by
      ext ⟨z, u⟩
      rw [channelJointPMF_apply, ← hPUZ_apply, map_equiv_apply' (Equiv.prodComm U Z)]; rfl
    rw [heq, pmfShannonEntropyReal_map_equiv' (Equiv.prodComm U Z)]
  have h2 : pmfShannonEntropyReal
      (channelJointPMF (P_XZ.map Prod.snd)
        (fun z ↦ channelOutputPMF (condAuxPrior P_XZ W_U z) (forwardOutputChannel W_Y z))) =
      pmfShannonEntropyReal ((channelJointPMF P_UZ W_Y).map (fun uzy ↦ (uzy.2, uzy.1.2))) := by
    have heq : channelJointPMF (P_XZ.map Prod.snd)
        (fun z ↦ channelOutputPMF (condAuxPrior P_XZ W_U z) (forwardOutputChannel W_Y z)) =
        ((channelJointPMF P_UZ W_Y).map (fun uzy ↦ (uzy.2, uzy.1.2))).map (Equiv.prodComm Y Z) := by
      ext ⟨z, y⟩
      rw [channelJointPMF_apply, channelOutputPMF_apply_fintype, Finset.mul_sum,
        map_equiv_apply' (Equiv.prodComm Y Z),
        show (Equiv.prodComm Y Z).symm (z, y) = (y, z) from rfl, map_uz_apply']
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← mul_assoc, ← hPUZ_apply, forwardOutputChannel_def]
    rw [heq, pmfShannonEntropyReal_map_equiv' (Equiv.prodComm Y Z)]
  have h3 : pmfShannonEntropyReal
      (channelJointPMF (P_XZ.map Prod.snd)
        (fun z ↦ channelJointPMF (condAuxPrior P_XZ W_U z) (forwardOutputChannel W_Y z))) =
      pmfShannonEntropyReal (channelJointPMF P_UZ W_Y) := by
    let e : (U × Z) × Y ≃ Z × (U × Y) :=
      { toFun := fun w ↦ (w.1.2, (w.1.1, w.2))
        invFun := fun w ↦ ((w.2.1, w.1), w.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have heq : channelJointPMF (P_XZ.map Prod.snd)
        (fun z ↦ channelJointPMF (condAuxPrior P_XZ W_U z) (forwardOutputChannel W_Y z)) =
        (channelJointPMF P_UZ W_Y).map e := by
      ext ⟨z, ⟨u, y⟩⟩
      rw [channelJointPMF_apply, channelJointPMF_apply, ← mul_assoc, ← hPUZ_apply,
        forwardOutputChannel_def, map_equiv_apply' e,
        show e.symm (z, (u, y)) = ((u, z), y) from rfl, channelJointPMF_apply]
    rw [heq, pmfShannonEntropyReal_map_equiv' e]
  rw [h1, h2, h3, auxOutputCondMutualInfo_def, singleLetterCondMutualInfo_def]
  change (pmfShannonEntropyReal P_UZ +
      pmfShannonEntropyReal ((channelJointPMF P_UZ W_Y).map fun uzy ↦ (uzy.2, uzy.1.2)) -
      pmfShannonEntropyReal (P_XZ.map Prod.snd) -
      pmfShannonEntropyReal (channelJointPMF P_UZ W_Y)) / Real.log 2 =
    pmfEntropyBase 2 P_UZ +
      pmfEntropyBase 2 ((channelJointPMF P_UZ W_Y).map fun xzy ↦ (xzy.2, xzy.1.2)) -
      pmfEntropyBase 2 (P_UZ.map Prod.snd) -
      pmfEntropyBase 2 (channelJointPMF P_UZ W_Y)
  rw [hPUZ_snd]
  simp only [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def]; ring

end BayesConditioning

/-! ### Section IV likelihood encoder, auxiliary distribution $\mathbf{Q}$, and TV bounds -/

section LikelihoodEncoderAndAuxiliarySystem
variable {X Z U Y : Type*}

/-- Local codebook `Fin M₀ → Fin M → (Fin n → U)` at a fixed side-information sequence
`z : Fin n → Z`, indexed by common randomness `k : Fin M₀` and message `m : Fin M`. -/
@[nolint defsWithUnderscore]
abbrev LocalCodebook (U : Type*) (n M M₀ : ℕ) : Type _ :=
  Fin M₀ → Fin M → (Fin n → U)

/-- Conditional codebook `(Fin n → Z) → Fin M₀ → Fin M → (Fin n → U)` specifying codewords
$u^n(z^n, k, m)$ across all side-information sequences $z^n \in Z^n$ (Section IV, line 392). -/
@[nolint defsWithUnderscore]
abbrev CondCodebook (Z U : Type*) (n M M₀ : ℕ) : Type _ :=
  (Fin n → Z) → LocalCodebook U n M M₀

/-- Canonical equivalence flattening a `LocalCodebook U n M M₀` into `Fin (M * M₀) → (Fin n → U)`.
-/
@[nolint defsWithUnderscore]
def flattenLocalCodebookEquiv (U : Type*) (n M M₀ : ℕ) :
    LocalCodebook U n M M₀ ≃ (Fin (M * M₀) → (Fin n → U)) :=
  (Equiv.curry (Fin M₀) (Fin M) (Fin n → U)).symm.trans
    (((Equiv.prodComm (Fin M₀) (Fin M)).trans finProdFinEquiv).arrowCongr (Equiv.refl _))

/-- Local random codebook ensemble on `LocalCodebook U n M M₀` at side-information sequence
`z : Fin n → Z`, drawing $M_0$ independent sub-codebooks from `localCodebookEnsemble P_U z`. -/
@[nolint defsWithUnderscore]
def biLocalCodebookEnsemble {n M M₀ : ℕ} (P_U : Z → PMF U) (z : Fin n → Z) :
    PMF (LocalCodebook U n M M₀) :=
  PMF.pi fun _ : Fin M₀ ↦ localCodebookEnsemble (M := M) P_U z

/-- Definitional unfolding of `biLocalCodebookEnsemble`. -/
lemma biLocalCodebookEnsemble_def {n M M₀ : ℕ} (P_U : Z → PMF U) (z : Fin n → Z) :
    biLocalCodebookEnsemble (M := M) (M₀ := M₀) P_U z =
      PMF.pi fun _ : Fin M₀ ↦ localCodebookEnsemble (M := M) P_U z := by rfl

/-- Full random codebook ensemble $\mathcal{C}^{(n)}$ drawing independent local codebooks
`biLocalCodebookEnsemble P_U z` across all $z \in Z^n$ (Section IV, line 392). -/
@[nolint defsWithUnderscore]
def codebookEnsemble [Fintype Z] {n M M₀ : ℕ} (P_U : Z → PMF U) :
    PMF (CondCodebook Z U n M M₀) :=
  PMF.pi fun z : Fin n → Z ↦ biLocalCodebookEnsemble (M := M) (M₀ := M₀) P_U z

/-- Definitional unfolding of `codebookEnsemble`. -/
lemma codebookEnsemble_def [Fintype Z] {n M M₀ : ℕ} (P_U : Z → PMF U) :
    codebookEnsemble (M := M) (M₀ := M₀) P_U =
      PMF.pi fun z : Fin n → Z ↦ biLocalCodebookEnsemble (M := M) (M₀ := M₀) P_U z := by rfl

/-- Expectation $\mathbb{E}_{\mathrm{cb} \sim \mathcal{C}^{(n)}}[f(\mathrm{cb})]$ over the
Section IV random codebook ensemble. -/
@[nolint defsWithUnderscore]
def expectCodebookEnsemble [Fintype Z] {n M M₀ : ℕ}
    (P_U : Z → PMF U) (f : CondCodebook Z U n M M₀ → ℝ) : ℝ :=
  ∑' cb : CondCodebook Z U n M M₀,
    (codebookEnsemble (n := n) (M := M) (M₀ := M₀) P_U cb).toReal * f cb

/-- Finite-sum formula for `expectCodebookEnsemble`. -/
lemma expectCodebookEnsemble_def [Fintype Z] [DecidableEq Z] [Fintype U] {n M M₀ : ℕ}
    (P_U : Z → PMF U) (f : CondCodebook Z U n M M₀ → ℝ) :
    expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) P_U f =
      ∑ cb : CondCodebook Z U n M M₀,
        (codebookEnsemble (n := n) (M := M) (M₀ := M₀) P_U cb).toReal * f cb := by
  rw [expectCodebookEnsemble, tsum_fintype]

/-- Nonnegativity of `expectCodebookEnsemble` for nonnegative integrands. -/
theorem expectCodebookEnsemble_nonneg [Fintype Z] [Finite U] {n M M₀ : ℕ}
    (P_U : Z → PMF U) {f : CondCodebook Z U n M M₀ → ℝ} (hf : ∀ cb, 0 ≤ f cb) :
    0 ≤ expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) P_U f := by
  classical
  let _ := Fintype.ofFinite U
  rw [expectCodebookEnsemble_def]
  exact Finset.sum_nonneg fun cb _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf cb)

/-- Monotonicity of `expectCodebookEnsemble`. -/
theorem expectCodebookEnsemble_mono [Fintype Z] [Finite U] {n M M₀ : ℕ}
    (P_U : Z → PMF U) {f g : CondCodebook Z U n M M₀ → ℝ} (hfg : ∀ cb, f cb ≤ g cb) :
    expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) P_U f ≤
      expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) P_U g := by
  classical
  let _ := Fintype.ofFinite U
  rw [expectCodebookEnsemble_def, expectCodebookEnsemble_def]
  exact Finset.sum_le_sum fun cb _ ↦ mul_le_mul_of_nonneg_left (hfg cb) ENNReal.toReal_nonneg

/-- Fiberwise reduction of `expectCodebookEnsemble` for a sum over $z \in Z^n$ of local codebook
functionals. -/
theorem expectCodebookEnsemble_sum_z [Fintype Z] [Fintype U] {n M M₀ : ℕ}
    (P_U : Z → PMF U) (w : (Fin n → Z) → ℝ)
    (Φ : (Fin n → Z) → LocalCodebook U n M M₀ → ℝ) :
    expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) P_U
      (fun cb ↦ ∑ z : Fin n → Z, w z * Φ z (cb z)) =
    ∑ z : Fin n → Z, w z *
      ∑ c : LocalCodebook U n M M₀,
        (biLocalCodebookEnsemble (M := M) (M₀ := M₀) P_U z c).toReal * Φ z c := by
  classical
  rw [expectCodebookEnsemble_def]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp_rw [← mul_left_comm (w z), ← Finset.mul_sum]; congr 1; rw [codebookEnsemble_def]
  exact sum_pi_eval_mul_general'
    (fun z' : Fin n → Z ↦ biLocalCodebookEnsemble (M := M) (M₀ := M₀) P_U z') z (Φ z)

/-- Existence of a deterministic codebook achieving at most the ensemble expectation
`expectCodebookEnsemble P_U f`. -/
theorem exists_le_expectCodebookEnsemble [Fintype Z] [Finite U] [Nonempty U]
    {n M M₀ : ℕ} (P_U : Z → PMF U) (f : CondCodebook Z U n M M₀ → ℝ) :
    ∃ cb : CondCodebook Z U n M M₀,
      f cb ≤ expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) P_U f := by
  classical
  let _ := Fintype.ofFinite U
  obtain ⟨cb₀, _, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨cb₀, ?_⟩
  rw [expectCodebookEnsemble_def,
    ← one_mul (f cb₀),
    ← (codebookEnsemble (n := n) (M := M) (M₀ := M₀) P_U).sum_toReal_eq_one,
    Finset.sum_mul]
  exact Finset.sum_le_sum fun cb hcb ↦ mul_le_mul_of_nonneg_left (hmin cb hcb) ENNReal.toReal_nonneg

/-- Flattening a local codebook preserves the codebook ensemble point mass:
`localCodebookEnsemble (M := M * M₀) P_U z (flattenLocalCodebookEquiv U n M M₀ c) =
  biLocalCodebookEnsemble P_U z c`. -/
theorem localCodebookEnsemble_flattenLocalCodebookEquiv {n M M₀ : ℕ} (P_U : Z → PMF U)
    (z : Fin n → Z) (c : LocalCodebook U n M M₀) :
    localCodebookEnsemble (M := M * M₀) P_U z (flattenLocalCodebookEquiv U n M M₀ c) =
      biLocalCodebookEnsemble P_U z c := by
  let eIdx : Fin M₀ × Fin M ≃ Fin (M * M₀) :=
    (Equiv.prodComm (Fin M₀) (Fin M)).trans finProdFinEquiv
  rw [localCodebookEnsemble_apply, biLocalCodebookEnsemble_def, PMF.pi_apply]
  simp_rw [localCodebookEnsemble_apply]
  rw [← eIdx.prod_comp, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun m _ ↦ by
    simp [flattenLocalCodebookEquiv, eIdx]

/-- Real-valued synthesized output probability under `flattenLocalCodebookEquiv` as the double
average over `k : Fin M₀` and `m : Fin M`. -/
theorem toReal_localSynthesizedOutputPMF_flattenLocalCodebookEquiv {n M M₀ : ℕ}
    [NeZero M] [NeZero M₀] (W_V : Z → DiscreteChannel U Y) (z : Fin n → Z)
    (c : LocalCodebook U n M M₀) (y : Fin n → Y) :
    (localSynthesizedOutputPMF W_V z (flattenLocalCodebookEquiv U n M M₀ c) y).toReal =
      (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ *
        ∑ k : Fin M₀, ∑ m : Fin M, (localBlockChannel W_V z (c k m) y).toReal := by
  let eIdx : Fin M₀ × Fin M ≃ Fin (M * M₀) :=
    (Equiv.prodComm (Fin M₀) (Fin M)).trans finProdFinEquiv
  rw [toReal_localSynthesizedOutputPMF_apply, Nat.cast_mul, mul_inv, mul_comm (M : ℝ)⁻¹]
  congr 1
  rw [← eIdx.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by
    simp [flattenLocalCodebookEquiv, eIdx]

/-- Section IV likelihood encoder $\mathbf{F}_{M \mid X^n Z^n K}(m \mid x^n, z^n, k)$
(lines 396–402), selecting message `m : Fin M` with probability proportional to
$\bar{P}_{X^n \mid Z^n U^n}(x^n \mid z^n, \mathrm{cb}(z^n, k, m))$ (and uniformly if all codewords
assign zero likelihood). -/
@[nolint defsWithUnderscore]
def likelihoodEncoder [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (cb : CondCodebook Z U n M M₀) (x : Fin n → X) (z : Fin n → Z) (k : Fin M₀) :
    PMF (Fin M) := by
  classical
  let L : Fin M → ℝ≥0∞ := fun m ↦
    localBlockChannel (backwardSourceChannel P_XZ W_U) z (cb z k m) x
  exact if hS : ∑ m' : Fin M, L m' ≠ 0 then
    PMF.ofFintype (fun m ↦ L m * (∑ m' : Fin M, L m')⁻¹) (by
      rw [← Finset.sum_mul]
      exact ENNReal.mul_inv_cancel hS
        (ENNReal.sum_ne_top.mpr fun m' _ ↦
          (localBlockChannel (backwardSourceChannel P_XZ W_U) z (cb z k m')).apply_ne_top x))
  else PMF.uniformFintype (Fin M)

/-- Unconditional Bayes identity for the likelihood encoder (Section IV, line 443):
$\mathbf{Q}_{X^n \mid Z^n = z^n, K = k}(x^n)
  \mathbf{F}_{M \mid X^n Z^n K}(m \mid x^n, z^n, k) =
  \frac{1}{M} \bar{P}_{X^n \mid Z^n U^n}(x^n \mid z^n, \mathrm{cb}(z^n, k, m))$. -/
theorem localSynthesizedOutputPMF_mul_likelihoodEncoder
    [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (cb : CondCodebook Z U n M M₀) (x : Fin n → X) (z : Fin n → Z)
    (k : Fin M₀) (m : Fin M) :
    localSynthesizedOutputPMF (backwardSourceChannel P_XZ W_U) z (cb z k) x *
      likelihoodEncoder P_XZ W_U cb x z k m =
    PMF.uniformFintype (Fin M) m *
      localBlockChannel (backwardSourceChannel P_XZ W_U) z (cb z k m) x := by
  classical
  let L : Fin M → ℝ≥0∞ := fun m' ↦
    localBlockChannel (backwardSourceChannel P_XZ W_U) z (cb z k m') x
  have hQ : localSynthesizedOutputPMF (backwardSourceChannel P_XZ W_U) z (cb z k) x =
      (M : ℝ≥0∞)⁻¹ * ∑ m' : Fin M, L m' := by
    rw [localSynthesizedOutputPMF_def, PMF.bind_apply, tsum_fintype]
    simp_rw [PMF.uniformFintype_apply, Fintype.card_fin, ← Finset.mul_sum]; rfl
  rw [hQ, PMF.uniformFintype_apply, Fintype.card_fin, likelihoodEncoder]
  dsimp only
  split_ifs with hS
  · have htop : ∑ m' : Fin M, L m' ≠ ⊤ := ENNReal.sum_ne_top.mpr fun m' _ ↦
      (localBlockChannel (backwardSourceChannel P_XZ W_U) z (cb z k m')).apply_ne_top x
    change ((M : ℝ≥0∞)⁻¹ * ∑ m' : Fin M, L m') * (L m * (∑ m' : Fin M, L m')⁻¹) =
      (M : ℝ≥0∞)⁻¹ * L m
    rw [mul_assoc (M : ℝ≥0∞)⁻¹, mul_left_comm (∑ m' : Fin M, L m'),
      ENNReal.mul_inv_cancel hS htop, mul_one]
  · rw [not_ne_iff] at hS
    have hm0 : L m = 0 := Finset.sum_eq_zero_iff.mp hS m (Finset.mem_univ m)
    change ((M : ℝ≥0∞)⁻¹ * ∑ m' : Fin M, L m') * _ = (M : ℝ≥0∞)⁻¹ * L m
    rw [hS, hm0, mul_zero, zero_mul]

/-- Section IV stochastic decoder $\mathbf{G}_{Y^n \mid Z^n M K}(y^n \mid z^n, m, k) =
\bar{P}_{Y^n \mid Z^n U^n}(y^n \mid z^n, \mathrm{cb}(z^n, k, m))$ (lines 407–411). -/
@[nolint defsWithUnderscore]
def likelihoodDecoder {n M M₀ : ℕ} (W_Y : U × Z → PMF X)
    (cb : CondCodebook Z U n M M₀) (m : Fin M) (z : Fin n → Z) (k : Fin M₀) :
    PMF (Fin n → X) :=
  localBlockChannel (forwardOutputChannel W_Y) z (cb z k m)

/-- Definitional unfolding of `likelihoodDecoder`. -/
lemma likelihoodDecoder_def {n M M₀ : ℕ} (W_Y : U × Z → PMF X)
    (cb : CondCodebook Z U n M M₀) (m : Fin M) (z : Fin n → Z) (k : Fin M₀) :
    likelihoodDecoder W_Y cb m z k =
      localBlockChannel (forwardOutputChannel W_Y) z (cb z k m) := by rfl

/-- The $(n, M, M_0)$ stochastic code $(\mathbf{F}_{M \mid X^n Z^n K},
\mathbf{G}_{Y^n \mid Z^n M K})$ induced by codebook `cb` (Section IV, lines 396–416). -/
@[nolint defsWithUnderscore]
def likelihoodCode [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) (cb : CondCodebook Z U n M M₀) : CondRDPCode X Z n M M₀ where
  enc := likelihoodEncoder P_XZ W_U cb
  dec := likelihoodDecoder W_Y cb

/-- Definitional unfolding of `likelihoodCode`. -/
lemma likelihoodCode_def [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) (cb : CondCodebook Z U n M M₀) :
    likelihoodCode P_XZ W_U W_Y cb =
      ⟨likelihoodEncoder P_XZ W_U cb, likelihoodDecoder W_Y cb⟩ := by rfl

/-- Auxiliary 5-tuple distribution $\mathbf{Q}_{X^n, Z^n, K, M, Y^n}$ on
`(Fin n → X) × (Fin n → Z) × Fin M₀ × Fin M × (Fin n → X)` (Section IV, lines 422–435). -/
@[nolint defsWithUnderscore]
def auxiliarySystemPMF [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) (cb : CondCodebook Z U n M M₀) :
    PMF ((Fin n → X) × (Fin n → Z) × Fin M₀ × Fin M × (Fin n → X)) :=
  (PMF.pi fun _ : Fin n ↦ P_XZ.map Prod.snd).bind fun z ↦
    (PMF.uniformFintype (Fin M₀)).bind fun k ↦
      (PMF.uniformFintype (Fin M)).bind fun m ↦
        (localBlockChannel (backwardSourceChannel P_XZ W_U) z (cb z k m)).bind fun x ↦
          (localBlockChannel (forwardOutputChannel W_Y) z (cb z k m)).map fun y ↦
            (x, z, k, m, y)

/-- Definitional unfolding of `auxiliarySystemPMF`. -/
lemma auxiliarySystemPMF_def [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) (cb : CondCodebook Z U n M M₀) :
    auxiliarySystemPMF P_XZ W_U W_Y cb =
      (PMF.pi fun _ : Fin n ↦ P_XZ.map Prod.snd).bind fun z ↦
        (PMF.uniformFintype (Fin M₀)).bind fun k ↦
          (PMF.uniformFintype (Fin M)).bind fun m ↦
            (localBlockChannel (backwardSourceChannel P_XZ W_U) z (cb z k m)).bind fun x ↦
              (localBlockChannel (forwardOutputChannel W_Y) z (cb z k m)).map fun y ↦
                (x, z, k, m, y) := by rfl

/-- Auxiliary source-reconstruction marginal $\mathbf{Q}_{X^n, Y^n}$ (Section IV, line 477). -/
@[nolint defsWithUnderscore]
def auxiliarySourceOutputPMF [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) (cb : CondCodebook Z U n M M₀) :
    PMF ((Fin n → X) × (Fin n → X)) :=
  (auxiliarySystemPMF P_XZ W_U W_Y cb).map (fun w ↦ (w.1, w.2.2.2.2))

/-- Definitional unfolding of `auxiliarySourceOutputPMF`. -/
lemma auxiliarySourceOutputPMF_def [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) (cb : CondCodebook Z U n M M₀) :
    auxiliarySourceOutputPMF P_XZ W_U W_Y cb =
      (auxiliarySystemPMF P_XZ W_U W_Y cb).map (fun w ↦ (w.1, w.2.2.2.2)) := by rfl

/-- Auxiliary reconstruction and side-information marginal $\mathbf{Q}_{Y^n, Z^n}$ (Section IV,
line 459). -/
@[nolint defsWithUnderscore]
def auxiliaryOutputSideInfoPMF [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) (cb : CondCodebook Z U n M M₀) :
    PMF ((Fin n → X) × (Fin n → Z)) :=
  (auxiliarySystemPMF P_XZ W_U W_Y cb).map (fun w ↦ (w.2.2.2.2, w.2.1))

/-- Definitional unfolding of `auxiliaryOutputSideInfoPMF`. -/
lemma auxiliaryOutputSideInfoPMF_def [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) (cb : CondCodebook Z U n M M₀) :
    auxiliaryOutputSideInfoPMF P_XZ W_U W_Y cb =
      (auxiliarySystemPMF P_XZ W_U W_Y cb).map (fun w ↦ (w.2.2.2.2, w.2.1)) := by rfl

/-- Target product output and side-information distribution $\bar{P}_{Y^n, Z^n}$ (Section IV,
line 459). -/
@[nolint defsWithUnderscore]
def targetOutputSideInfoPMF [Fintype X] [Fintype U] [Nonempty U] {n : ℕ}
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (W_Y : U × Z → PMF X) :
    PMF ((Fin n → X) × (Fin n → Z)) :=
  (PMF.pi fun _ : Fin n ↦ P_XZ.map Prod.snd).bind fun z ↦
    (localBlockTargetPMF (condAuxPrior P_XZ W_U) (forwardOutputChannel W_Y) z).map
      fun y ↦ (y, z)

/-- Definitional unfolding of `targetOutputSideInfoPMF`. -/
lemma targetOutputSideInfoPMF_def [Fintype X] [Fintype U] [Nonempty U] {n : ℕ}
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (W_Y : U × Z → PMF X) :
    targetOutputSideInfoPMF P_XZ W_U W_Y =
      (PMF.pi fun _ : Fin n ↦ P_XZ.map Prod.snd).bind fun z ↦
        (localBlockTargetPMF (condAuxPrior P_XZ W_U) (forwardOutputChannel W_Y) z).map
          fun y ↦ (y, z) := by rfl

/-- Single-letter source-output distribution $\bar{P}_{X, Y}$ induced by `P_XZ` and channel
`W : X × Z → PMF Y`. -/
@[nolint defsWithUnderscore]
def singleLetterSourceOutputPMF (P_XZ : PMF (X × Z)) (W : X × Z → PMF Y) : PMF (X × Y) :=
  (channelJointPMF P_XZ W).map (fun xzy ↦ (xzy.1.1, xzy.2))

/-- Definitional unfolding of `singleLetterSourceOutputPMF`. -/
lemma singleLetterSourceOutputPMF_def (P_XZ : PMF (X × Z)) (W : X × Z → PMF Y) :
    singleLetterSourceOutputPMF P_XZ W =
      (channelJointPMF P_XZ W).map (fun xzy ↦ (xzy.1.1, xzy.2)) := by rfl

/-- First marginal of `singleLetterSourceOutputPMF P_XZ W` is `P_XZ.map Prod.fst`. -/
@[simp, grind =]
theorem map_fst_singleLetterSourceOutputPMF (P_XZ : PMF (X × Z)) (W : X × Z → PMF Y) :
    (singleLetterSourceOutputPMF P_XZ W).map Prod.fst = P_XZ.map Prod.fst := by
  rw [singleLetterSourceOutputPMF_def, PMF.map_comp,
    show (Prod.fst ∘ fun xzy : (X × Z) × Y ↦ (xzy.1.1, xzy.2)) = Prod.fst ∘ Prod.fst from rfl,
    ← PMF.map_comp, map_fst_channelJointPMF]

/-- Second marginal of `singleLetterSourceOutputPMF P_XZ W` is `singleLetterOutputPMF P_XZ W`. -/
@[simp, grind =]
theorem map_snd_singleLetterSourceOutputPMF (P_XZ : PMF (X × Z)) (W : X × Z → PMF Y) :
    (singleLetterSourceOutputPMF P_XZ W).map Prod.snd = singleLetterOutputPMF P_XZ W := by
  rw [singleLetterSourceOutputPMF_def, PMF.map_comp,
    show (Prod.snd ∘ fun xzy : (X × Z) × Y ↦ (xzy.1.1, xzy.2)) = Prod.snd from rfl,
    map_snd_channelJointPMF, singleLetterOutputPMF_def]


end LikelihoodEncoderAndAuxiliarySystem

end Papers.arxiv_2305_09318
end
