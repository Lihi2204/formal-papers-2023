module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gecia Bravo-Hermsdorff, Róbert Busa-Fekete,
   Mohammad Ghavamzadeh, Andres Muñoz Medina, Umar Syed, "Private and Communication-Efficient
   Algorithms for Entropy Estimation", arXiv:2305.07751 (v1), https://arxiv.org/abs/2305.07751.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.Probability.GraphicalModel.BayesianNetwork
public import PaperLib.Probability.GraphicalModel.BeliefPropagation
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Data.Finset.Basic

/-!
# Private and Communication-Efficient Entropy Estimation: Foundations

Formalization of the foundational definitions, entropy identities, distributed local differential
privacy protocols, and tree-, chain-, and star-structured graphical model characterizations from
Sections 1–5 of Bravo-Hermsdorff, Busa-Fekete, Ghavamzadeh, Muñoz Medina, and Syed,
*Private and Communication-Efficient Algorithms for Entropy Estimation* (`arXiv:2305.07751v1`).

## Main declarations

- **Entropy & mutual information**: `giniEntropy`, `giniEntropy_eq_one_sub_sum_sq`,
  `collisionEntropy`, `collisionEntropy_eq_neg_log_sum_sq`,
  `collisionEntropy_eq_neg_log_one_sub_giniEntropy`, `tendsto_tsallisEntropy_one'`,
  `tendsto_renyiEntropy_one`, `tendsto_toReal_pmfRenyiEntropy_one`,
  `giniEntropy_eq_one_sub_collisionProb`, `collisionEntropy_eq_neg_log_collisionProb`,
  `giniEntropy_eq_one_sub_collisionProb_pi`, `collisionEntropy_eq_neg_log_collisionProb_pi`,
  `mutualInfo_eq_add_sub_joint`, `condMutualInfo_eq_joint`.
- **Protocols & local DP**: `NonInteractiveProtocol`, `SeqInteractiveProtocol`,
  `SeqInteractiveProtocol.transcriptPMF`, `IsLocalDP`, `isLocalDP_iff_isPureDP`,
  `IsLocalDP.sum_finset_le`, `IsLocalDP.measureReal_le`,
  `SeqInteractiveProtocol.isPureDP_transcriptPMF`, `HasCommBits`, `randomizedResponseKernel`,
  `isLocalDP_randomizedResponseKernel`.
- **Graphical models**: `IsTreeStructured`, `isTreeStructured_iff_treeProjection`,
  `isTreeStructured_iff_isGlobalMarkov`, `isTreeStructured_iff_isDirectedLocalMarkov`,
  `IsTreeStructured.condMutualInfo_eq_zero_of_mem_uniquePath`,
  `IsTreeStructured.shannonEntropy_eq_sum_sub_sum_edgeMutualInfo`, `IsChainGraph`,
  `IsChainGraph.isTree`, `isChainGraph_iff_nonempty_iso_pathGraph`, `IsStarGraph`,
  `IsStarGraph.isTree`, `isStarGraph_iff_eq_starGraph`, and `Fin 3 → Bool` / `Fin 4` witnesses.

## Source correspondence

In `arxiv.tex` (`arXiv:2305.07751v1`):
- Section 3: `\eqref{eq:Shannon-def}`–`\eqref{eq:Renyi-def}` (`giniEntropy`,
  `collisionEntropy`, `tendsto_tsallisEntropy_one'`, `tendsto_renyiEntropy_one`), collision
  identities (`giniEntropy_eq_one_sub_collisionProb`, `collisionEntropy_eq_neg_log_collisionProb`),
  `\eqref{eq:mut1}`–`\eqref{eq:mut2}` (`mutualInfo_eq_add_sub_joint`, `condMutualInfo_eq_joint`).
- Section 4 & Section 6 (`\label{alg:ginicollision}`, Line 6): `NonInteractiveProtocol`,
  `SeqInteractiveProtocol`, `HasCommBits`, `IsLocalDP`, `isLocalDP_iff_isPureDP`,
  `randomizedResponseKernel`, `isLocalDP_randomizedResponseKernel`.
- Section 5: `IsTreeStructured`,
  `isTreeStructured_iff_treeProjection`, `isTreeStructured_iff_isGlobalMarkov`,
  `isTreeStructured_iff_isDirectedLocalMarkov`, Chow–Liu `\eqref{eq:clmain}`
  (`IsTreeStructured.shannonEntropy_eq_sum_sub_sum_edgeMutualInfo`), Verma–Pearl
  `\label{lemma:condint_treedecomp_succ}`
  (`IsTreeStructured.condMutualInfo_eq_zero_of_mem_uniquePath`), `IsChainGraph`, `IsStarGraph`.

## Formalization Notes

In `arxiv.tex` (`arXiv:2305.07751v1`), Section 5 (p. 4, line 220)
defines tree-structuredness on a rooted tree $T$ by
$\Pr[X_i \mid X_{-i}] = \Pr[X_i \mid X_{\mathrm{pa}_T(i)}]$ for all $i \in [d]$ and equates this
with a Markov random field on $T$. Conditioning on all $X_{-i}$ forces mutual independence rather
than the tree Markov property: on `pathGraph 3` rooted at $0$, `markovChainBoolThree` satisfies
`IsTreeStructured` and `IsGlobalMarkov` yet fails `configCondIndep _ {0} {1, 2} ∅` and
`configCondIndep _ {1} {2} {0}` (`erratum_witness_markovChainBoolThree`). Conditioning instead on
non-descendants $X_{\mathrm{nd}_T(i)}$ (directed local Markov) or outside the neighborhood
$X_{N_T(i)}$ (undirected local/global Markov) yields exact equivalences
(`isTreeStructured_iff_isDirectedLocalMarkov`, `isTreeStructured_iff_isGlobalMarkov`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2305_07751

/-! ### 1. Entropy Measures, Limits, Collision Probability, and Mutual Information -/

section EntropyMeasures

variable {X Y Z Ω : Type*}

/-- Gini entropy $G(p) = T_2(p)$ of a discrete probability mass function on a finite type `X`,
defined as the order-$2$ Tsallis entropy. -/
def giniEntropy [Fintype X] (p : PMF X) : ℝ := tsallisEntropy 2 (fun x ↦ (p x).toReal)

/-- Definitional unfolding of `giniEntropy`. -/
lemma giniEntropy_def [Fintype X] (p : PMF X) :
    giniEntropy p = tsallisEntropy 2 (fun x ↦ (p x).toReal) := rfl

/-- Explicit sum-of-squares formula $G(p) = 1 - \sum_{x \in X} p(x)^2$ for Gini entropy. -/
@[simp, grind =]
theorem giniEntropy_eq_one_sub_sum_sq [Fintype X] (p : PMF X) :
    giniEntropy p = 1 - ∑ x : X, (p x).toReal ^ 2 := by
  rw [giniEntropy_def, tsallisEntropy_of_ne_one (by norm_num)]; norm_num [Real.rpow_two]

/-- Gini entropy of any discrete distribution on a finite type is nonnegative. -/
theorem giniEntropy_nonneg [Fintype X] (p : PMF X) : 0 ≤ giniEntropy p :=
  tsallisEntropy_nonneg (by norm_num) p.isProbDist_toProbDist

/-- Gini entropy of any discrete distribution on a finite type is at most `1`. -/
theorem giniEntropy_le_one [Fintype X] (p : PMF X) : giniEntropy p ≤ 1 := by
  rw [giniEntropy_eq_one_sub_sum_sq]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun x _ ↦ sq_nonneg (p x).toReal]

/-- Collision entropy $C(p) = R_2(p)$ of a discrete probability mass function, defined as the
real-valued order-$2$ Rényi entropy. -/
def collisionEntropy (p : PMF X) : ℝ := (pmfRenyiEntropy 2 p).toReal

/-- Definitional unfolding of `collisionEntropy`. -/
lemma collisionEntropy_def (p : PMF X) : collisionEntropy p = (pmfRenyiEntropy 2 p).toReal := rfl

private lemma sum_sq_toReal_pos [Fintype X] (p : PMF X) : 0 < ∑ x : X, (p x).toReal ^ 2 := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  have ha_pos := ENNReal.toReal_pos ((p.mem_support_iff a).mp ha) (p.apply_ne_top a)
  exact (sq_pos_of_pos ha_pos).trans_le
    (Finset.single_le_sum (fun x _ ↦ sq_nonneg (p x).toReal) (Finset.mem_univ a))

private lemma sum_sq_toReal_le_one [Fintype X] (p : PMF X) : ∑ x : X, (p x).toReal ^ 2 ≤ 1 :=
  (Finset.sum_le_sum fun x _ ↦ show (p x).toReal ^ 2 ≤ (p x).toReal by
    have h0 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
    have h1 : (p x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
    nlinarith).trans_eq p.sum_toReal_eq_one

/-- Explicit formula $C(p) = -\log\bigl(\sum_{x \in X} p(x)^2\bigr)$ for collision entropy. -/
@[simp, grind =]
theorem collisionEntropy_eq_neg_log_sum_sq [Fintype X] (p : PMF X) :
    collisionEntropy p = -Real.log (∑ x : X, (p x).toReal ^ 2) := by
  rw [collisionEntropy_def, pmfRenyiEntropy_fintype (by norm_num) (by norm_num) (by simp)]
  have hlog_nonpos := Real.log_nonpos (sum_sq_toReal_pos p).le (sum_sq_toReal_le_one p)
  norm_num [ENNReal.toReal_ofReal (neg_nonneg.mpr hlog_nonpos)]

/-- Relationship $C(p) = -\log(1 - G(p))$ between collision entropy and Gini entropy. -/
theorem collisionEntropy_eq_neg_log_one_sub_giniEntropy [Fintype X] (p : PMF X) :
    collisionEntropy p = -Real.log (1 - giniEntropy p) := by
  rw [collisionEntropy_eq_neg_log_sum_sq, giniEntropy_eq_one_sub_sum_sq, sub_sub_cancel]

/-- Collision entropy of any discrete distribution is nonnegative. -/
theorem collisionEntropy_nonneg (p : PMF X) : 0 ≤ collisionEntropy p := ENNReal.toReal_nonneg

private lemma hasDerivAt_rpow_one_nonneg {a : ℝ} (ha : 0 ≤ a) :
    HasDerivAt (fun γ : ℝ ↦ a ^ γ) (a * Real.log a) 1 := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simpa using (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun _ hγ ↦ Real.zero_rpow (ne_of_gt hγ))
  · simpa [Real.rpow_one] using (Real.hasStrictDerivAt_const_rpow hpos 1).hasDerivAt

/-- Shannon limit of Tsallis entropy: $\lim_{\gamma \to 1} T_\gamma(p) = H(p)$. -/
theorem tendsto_tsallisEntropy_one' [Fintype X] (p : PMF X) :
    Tendsto (fun γ : ℝ ↦ tsallisEntropy γ (fun x ↦ (p x).toReal))
      (𝓝 1) (𝓝 (pmfShannonEntropyReal p)) :=
  PMF.finiteShannonEntropy_toProbDist p ▸ tendsto_tsallisEntropy_one p.isProbDist_toProbDist

/-- Shannon limit of Rényi entropy in explicit ratio form:
$\lim_{\gamma \to 1} \frac{1}{1 - \gamma} \log\bigl(\sum_{x \in X} p(x)^\gamma\bigr) = H(p)$. -/
theorem tendsto_renyiEntropy_one [Fintype X] (p : PMF X) :
    Tendsto (fun γ : ℝ ↦ (1 - γ)⁻¹ * Real.log (∑ x : X, (p x).toReal ^ γ))
      (𝓝[≠] (1 : ℝ)) (𝓝 (pmfShannonEntropyReal p)) := by
  let S : ℝ → ℝ := fun γ ↦ ∑ x : X, (p x).toReal ^ γ
  have hS_deriv : HasDerivAt S (∑ x : X, (p x).toReal * Real.log (p x).toReal) 1 :=
    HasDerivAt.fun_sum fun x _ ↦ hasDerivAt_rpow_one_nonneg ENNReal.toReal_nonneg
  have hS_one : S 1 = 1 := by simp [S]
  have hlog_deriv := (hS_deriv.log (by rw [hS_one]; exact one_ne_zero)).tendsto_slope.neg
  have hlim_eq : -(∑ x : X, (p x).toReal * Real.log (p x).toReal) = pmfShannonEntropyReal p := by
    rw [pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.negMulLog]; ring
  rw [hS_one, div_one, hlim_eq] at hlog_deriv
  refine hlog_deriv.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun γ hγ ↦ ?_)
  have hne1 : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  rw [slope_def_field, hS_one, Real.log_one, sub_zero, show γ - 1 = -(1 - γ) by ring]
  dsimp [S]; field_simp

/-- Full-neighborhood Shannon limit of real-valued Rényi entropy
$\gamma \mapsto (H_\gamma(p))_{\mathbb{R}}$ at $\gamma = 1$. -/
theorem tendsto_toReal_pmfRenyiEntropy_one [Fintype X] (p : PMF X) :
    Tendsto (fun γ : ℝ ↦ (pmfRenyiEntropy (ENNReal.ofReal γ) p).toReal)
      (𝓝 (1 : ℝ)) (𝓝 (pmfShannonEntropyReal p)) := by
  have hwithin :
      Tendsto (fun γ : ℝ ↦ (pmfRenyiEntropy (ENNReal.ofReal γ) p).toReal)
        (𝓝[≠] (1 : ℝ)) (𝓝 (pmfShannonEntropyReal p)) := by
    refine (tendsto_renyiEntropy_one p).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds zero_lt_one one_lt_two),
      self_mem_nhdsWithin] with γ hγ hne
    rw [pmfRenyiEntropy_fintype (ENNReal.ofReal_pos.mpr hγ.1).ne'
      (fun h ↦ hne ((ENNReal.ofReal_eq_one).mp h)) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hγ.1.le]
    obtain ⟨a, ha⟩ := p.support_nonempty
    have hpos : 0 < ∑ x : X, (p x).toReal ^ γ :=
      (Real.rpow_pos_of_pos (ENNReal.toReal_pos ((p.mem_support_iff a).mp ha)
        (p.apply_ne_top a)) γ).trans_le
        (Finset.single_le_sum (fun x _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg γ)
          (Finset.mem_univ a))
    have hrpow_le : ∀ {α₁ α₂ : ℝ}, 0 < α₁ → α₁ ≤ α₂ →
        ∑ x : X, (p x).toReal ^ α₂ ≤ ∑ x : X, (p x).toReal ^ α₁ := fun h1 h12 ↦
      Finset.sum_le_sum fun x _ ↦ by
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (p x).toReal) with h0 | hpx
        · simp [← h0, Real.zero_rpow h1.ne', Real.zero_rpow (h1.trans_le h12).ne']
        · exact Real.rpow_le_rpow_of_exponent_ge hpx
            (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)) h12
    have hnn : 0 ≤ (1 - γ)⁻¹ * Real.log (∑ x : X, (p x).toReal ^ γ) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hlt.le)) (Real.log_nonneg ?_)
        simpa [p.sum_toReal_eq_one] using hrpow_le hγ.1 hlt.le
      · refine mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hgt.le))
          (Real.log_nonpos hpos.le ?_)
        simpa [p.sum_toReal_eq_one] using hrpow_le zero_lt_one hgt.le
    rw [ENNReal.toReal_ofReal hnn]
  have hcwa : ContinuousWithinAt
      (fun γ : ℝ ↦ (pmfRenyiEntropy (ENNReal.ofReal γ) p).toReal) {1}ᶜ 1 := by
    simpa [ContinuousWithinAt, ENNReal.ofReal_one, pmfRenyiEntropy_one,
      toReal_pmfShannonEntropy] using hwithin
  simpa [ENNReal.ofReal_one, pmfRenyiEntropy_one, toReal_pmfShannonEntropy] using
    (continuousWithinAt_compl_self.mp hcwa).tendsto

/-- Collision probability $\Pr[X = X'] = \sum_x p(x)^2$ for i.i.d. $(X, X') \sim p \otimes p$. -/
theorem collisionProb_eq_sum_sq [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) :
    ((p.prod p).toMeasure).real {z : X × X | z.1 = z.2} = ∑ x : X, (p x).toReal ^ 2 := by
  rw [measureReal_eq_sum_singleton, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ (Finset.sum_eq_single x
    (fun y _ hyx ↦ by simp [hyx.symm]) (fun hx ↦ (hx (Finset.mem_univ x)).elim)).trans ?_
  simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.prod_apply, sq]

/-- Gini entropy identity $G(p) = 1 - \Pr[X = X']$ for i.i.d. $X, X' \sim p$. -/
theorem giniEntropy_eq_one_sub_collisionProb [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) :
    giniEntropy p = 1 - ((p.prod p).toMeasure).real {z : X × X | z.1 = z.2} :=
  giniEntropy_eq_one_sub_sum_sq p ▸ collisionProb_eq_sum_sq p ▸ rfl

/-- Collision entropy identity $C(p) = -\log \Pr[X = X']$ for i.i.d. $X, X' \sim p$. -/
theorem collisionEntropy_eq_neg_log_collisionProb [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) :
    collisionEntropy p = -Real.log (((p.prod p).toMeasure).real {z : X × X | z.1 = z.2}) := by
  let _ := Fintype.ofFinite X; rw [collisionEntropy_eq_neg_log_sum_sq, collisionProb_eq_sum_sq]

/-- Collision probability $\Pr[X_0 = X_1] = \sum_x p(x)^2$ on the two-sample product measure
`Measure.pi (fun _ : Fin 2 ↦ p.toMeasure)`. -/
theorem collisionProb_pi_eq_sum_sq [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) :
    (Measure.pi (fun _ : Fin 2 ↦ p.toMeasure)).real {ω : Fin 2 → X | ω 0 = ω 1} =
      ∑ x : X, (p x).toReal ^ 2 := by
  rw [measureReal_eq_sum_singleton]
  let e : X × X ≃ (Fin 2 → X) :=
    ⟨fun z i ↦ if i = 0 then z.1 else z.2, fun ω ↦ (ω 0, ω 1),
      fun ⟨_, _⟩ ↦ rfl, fun ω ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
  rw [← e.sum_comp (fun ω ↦ ({ω : Fin 2 → X | ω 0 = ω 1}).indicator
    (fun y ↦ (Measure.pi fun _ : Fin 2 ↦ p.toMeasure).real {y}) ω), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ (Finset.sum_eq_single x
    (fun y _ hyx ↦ Set.indicator_of_notMem (by simp [e, hyx.symm]) _)
    (fun hx ↦ (hx (Finset.mem_univ x)).elim)).trans ?_
  rw [Set.indicator_of_mem (by simp [e]), Measure.real, Measure.pi_singleton, Fin.prod_univ_two]
  simp [e, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), sq]

/-- Gini entropy identity $G(p) = 1 - \Pr[X_0 = X_1]$ on `Measure.pi (fun _ : Fin 2 ↦ p.toMeasure)`.
-/
theorem giniEntropy_eq_one_sub_collisionProb_pi [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) :
    giniEntropy p =
      1 - (Measure.pi (fun _ : Fin 2 ↦ p.toMeasure)).real {ω : Fin 2 → X | ω 0 = ω 1} :=
  giniEntropy_eq_one_sub_sum_sq p ▸ collisionProb_pi_eq_sum_sq p ▸ rfl

/-- Collision entropy identity $C(p) = -\log \Pr[X_0 = X_1]$ on
`Measure.pi (fun _ : Fin 2 ↦ p.toMeasure)`. -/
theorem collisionEntropy_eq_neg_log_collisionProb_pi [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) :
    collisionEntropy p =
      -Real.log ((Measure.pi (fun _ : Fin 2 ↦ p.toMeasure)).real {ω : Fin 2 → X | ω 0 = ω 1}) := by
  let _ := Fintype.ofFinite X; rw [collisionEntropy_eq_neg_log_sum_sq, collisionProb_pi_eq_sum_sq]

/-- Mutual information identity $I(U; V) = H(U) + H(V) - H(U, V)$. -/
theorem mutualInfo_eq_add_sub_joint [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    (mutualInfoRV U V P).toReal = shannonEntropyRVReal U P + shannonEntropyRVReal V P -
      shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) P :=
  toReal_mutualInfoRV_eq_add_sub_joint hU hV

/-- Conditional mutual information identity
$I(U; V \mid W) = H(U, W) + H(V, W) - H(U, V, W) - H(W)$. -/
theorem condMutualInfo_eq_joint [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal U V W P =
      shannonEntropyRVReal (fun ω ↦ (U ω, W ω)) P +
        shannonEntropyRVReal (fun ω ↦ (V ω, W ω)) P -
        shannonEntropyRVReal (fun ω ↦ (U ω, V ω, W ω)) P - shannonEntropyRVReal W P := by
  rw [condMutualInfoRVReal_eq_joint hU hV hW,
    ← shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodAssoc ((hU.prodMk hV).prodMk hW)]
  rfl

end EntropyMeasures

/-! ### 2. Distributed Protocols, Communication Complexity, and Local Differential Privacy -/

section DistributedProtocolsAndLDP

/-- A non-interactive distributed estimation protocol over $n$ users with sample space `X` and
per-user message alphabets `O : Fin n → Type*`. Each user applies a randomized local channel
`channel i : X → PMF (O i)` concurrently in a single round, and the server outputs `estimator`. -/
structure NonInteractiveProtocol {n : ℕ} (X : Type*) (O : Fin n → Type*) where
  /-- Randomized local channel applied by user `i` to sample `x : X`. -/
  channel : ∀ i : Fin n, X → PMF (O i)
  /-- Server estimator mapping all users' messages to a real estimate. -/
  estimator : (∀ i : Fin n, O i) → ℝ

/-- Real-valued discrete Markov transition kernel induced by user `i`'s channel in a
non-interactive protocol. -/
def NonInteractiveProtocol.kernel {n : ℕ} {X : Type*} {O : Fin n → Type*}
    (P : NonInteractiveProtocol X O) (i : Fin n) (x : X) (y : O i) : ℝ := (P.channel i x y).toReal

/-- Each user's channel in a `NonInteractiveProtocol` induces a valid discrete Markov kernel. -/
lemma NonInteractiveProtocol.isDiscreteMarkovKernel {n : ℕ} {X : Type*} {O : Fin n → Type*}
    [∀ i, Fintype (O i)] (P : NonInteractiveProtocol X O) (i : Fin n) :
    IsDiscreteMarkovKernel (P.kernel i) := fun x ↦ (P.channel i x).isProbDist_toProbDist

/-- Joint product distribution of messages transmitted to the server in a `NonInteractiveProtocol`
given user samples `x : Fin n → X`. -/
def NonInteractiveProtocol.outputPMF {n : ℕ} {X : Type*} {O : Fin n → Type*}
    [∀ i, Fintype (O i)] (P : NonInteractiveProtocol X O) (x : Fin n → X) :
    PMF (∀ i : Fin n, O i) := prodPMF fun i ↦ P.channel i (x i)

/-- Prefix of a transcript `o : Fin n → O` up to round `t : Fin n`. -/
def transcriptPrefix {O : Type*} {n : ℕ} (o : Fin n → O) (t : Fin n) : Fin t → O :=
  fun s ↦ o ⟨s.1, s.2.trans t.2⟩

/-- Pointwise evaluation of `transcriptPrefix`. -/
@[simp, grind =]
lemma transcriptPrefix_apply {O : Type*} {n : ℕ} (o : Fin n → O) (t : Fin n) (s : Fin t) :
    transcriptPrefix o t s = o ⟨s.1, s.2.trans t.2⟩ := rfl

/-- A sequentially interactive distributed estimation protocol over $n$ users with sample space
`X` and message alphabet `O`. At each round `t : Fin n`, given past messages `Fin t → O`, the
server selects a user `queryUser t` (visiting each user at most once along any transcript) and an
adaptive local channel `(Fin t → O) → X → PMF O`, and outputs `estimator` on the full transcript. -/
structure SeqInteractiveProtocol (X : Type*) (O : Type*) (n : ℕ) where
  /-- User index queried at round `t` given past transcript `Fin t → O`. -/
  queryUser : ∀ t : Fin n, (Fin t → O) → Fin n
  /-- No user is contacted more than once along any transcript. -/
  distinct_users : ∀ o : Fin n → O,
    Function.Injective (fun t : Fin n ↦ queryUser t (transcriptPrefix o t))
  /-- Adaptive local channel sent to the queried user at round `t`. -/
  channel : ∀ t : Fin n, (Fin t → O) → X → PMF O
  /-- Server estimator mapping the full transcript `Fin n → O` to a real estimate. -/
  estimator : (Fin n → O) → ℝ

/-- Normalization of adaptive sequential channel products over transcripts `Fin n → O`. -/
lemma sum_prod_adaptivePMF {O : Type*} [Fintype O] :
    ∀ (n : ℕ) (K : ∀ t : Fin n, (Fin t → O) → PMF O),
      ∑ o : Fin n → O, ∏ t : Fin n, K t (transcriptPrefix o t) (o t) = 1
  | 0, _ => by simp
  | m + 1, K => by
    let e : (Fin (m + 1) → O) ≃ O × (Fin m → O) :=
      (Fin.snocEquiv fun _ : Fin (m + 1) ↦ O).symm
    rw [← e.symm.sum_comp (fun o ↦ ∏ t : Fin (m + 1), K t (transcriptPrefix o t) (o t)),
      Fintype.sum_prod_type]
    have hterm : ∀ (a : O) (o' : Fin m → O),
        (∏ t : Fin (m + 1), K t (transcriptPrefix (e.symm (a, o')) t) (e.symm (a, o') t)) =
          (∏ j : Fin m, K j.castSucc (transcriptPrefix o' j) (o' j)) *
            K (Fin.last m) o' a := fun a o' ↦ by
      rw [Fin.prod_univ_castSucc]
      refine congrArg₂ _ (Finset.prod_congr rfl fun j _ ↦ ?_) ?_
      · have hs1 : transcriptPrefix (e.symm (a, o')) j.castSucc = transcriptPrefix o' j := by
          ext s; dsimp [e, transcriptPrefix, Fin.snoc]; rw [dite_eq_left (s.2.trans j.isLt)]
        rw [hs1]; exact congrArg (K j.castSucc (transcriptPrefix o' j))
          (Fin.snoc_castSucc (α := fun _ ↦ O) a o' j)
      · have hs2 : transcriptPrefix (e.symm (a, o')) (Fin.last m) = o' := by
          ext s; dsimp [e, transcriptPrefix, Fin.snoc]; exact dite_eq_left s.isLt
        rw [hs2]; exact congrArg (K (Fin.last m) o') (Fin.snoc_last (α := fun _ ↦ O) a o')
    have htsum : ∀ o' : Fin m → O, (∑ a : O, (K (Fin.last m) o') a) = 1 :=
      fun o' ↦ (tsum_fintype fun a ↦ (K (Fin.last m) o') a).symm.trans (K (Fin.last m) o').tsum_coe
    simp_rw [hterm]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, htsum, mul_one]
    exact sum_prod_adaptivePMF m fun j h ↦ K j.castSucc h

/-- Joint transcript probability mass function induced by a sequentially interactive protocol `P`
on user sample profile `x : Fin n → X`. -/
def SeqInteractiveProtocol.transcriptPMF {X O : Type*} [Fintype O] {n : ℕ}
    (P : SeqInteractiveProtocol X O n) (x : Fin n → X) : PMF (Fin n → O) :=
  PMF.ofFintype
    (fun o ↦ ∏ t : Fin n, P.channel t (transcriptPrefix o t)
      (x (P.queryUser t (transcriptPrefix o t))) (o t))
    (sum_prod_adaptivePMF n fun t h ↦ P.channel t h (x (P.queryUser t h)))

/-- Pointwise evaluation of `SeqInteractiveProtocol.transcriptPMF`. -/
@[simp, grind =]
lemma SeqInteractiveProtocol.transcriptPMF_apply {X O : Type*} [Fintype O] {n : ℕ}
    (P : SeqInteractiveProtocol X O n) (x : Fin n → X) (o : Fin n → O) :
    P.transcriptPMF x o = ∏ t : Fin n, P.channel t (transcriptPrefix o t)
      (x (P.queryUser t (transcriptPrefix o t))) (o t) := rfl

/-- Embed a non-interactive protocol with uniform message alphabet `O` into a sequentially
interactive protocol querying users in natural order `0, 1, ..., n - 1`. -/
def NonInteractiveProtocol.toSeqInteractive {n : ℕ} {X O : Type*}
    (P : NonInteractiveProtocol X (fun _ : Fin n ↦ O)) : SeqInteractiveProtocol X O n where
  queryUser t _ := t
  distinct_users _ := Function.injective_id
  channel t _ := P.channel t
  estimator := P.estimator

/-- A randomized mechanism `Q : X → Y → ℝ` into a finite output alphabet `Y` satisfies
$\alpha$-local differential privacy (`IsLocalDP α Q`) if `Q` is a discrete Markov kernel and
$Q(x, y) \le e^\alpha Q(x', y)$ for all inputs $x, x' \in X$ and outputs $y \in Y$. -/
def IsLocalDP (α : ℝ) {X Y : Type*} [Fintype Y] (Q : X → Y → ℝ) : Prop :=
  IsDiscreteMarkovKernel Q ∧ ∀ x x' : X, ∀ y : Y, Q x y ≤ Real.exp α * Q x' y

/-- Definitional unfolding of `IsLocalDP`. -/
lemma isLocalDP_def (α : ℝ) {X Y : Type*} [Fintype Y] (Q : X → Y → ℝ) :
    IsLocalDP α Q =
      (IsDiscreteMarkovKernel Q ∧ ∀ x x' : X, ∀ y : Y, Q x y ≤ Real.exp α * Q x' y) := rfl

/-- Pointwise and Markov-kernel characterization of `IsLocalDP`. -/
@[simp, grind =]
lemma isLocalDP_iff {α : ℝ} {X Y : Type*} [Fintype Y] {Q : X → Y → ℝ} :
    IsLocalDP α Q ↔
      IsDiscreteMarkovKernel Q ∧ ∀ x x' : X, ∀ y : Y, Q x y ≤ Real.exp α * Q x' y := Iff.rfl

/-- Underlying discrete Markov kernel property of an $\alpha$-locally differentially private
mechanism. -/
lemma IsLocalDP.isDiscreteMarkovKernel {α : ℝ} {X Y : Type*} [Fintype Y] {Q : X → Y → ℝ}
    (hQ : IsLocalDP α Q) : IsDiscreteMarkovKernel Q := hQ.1

/-- Pointwise likelihood-ratio bound $Q(x, y) \le e^\alpha Q(x', y)$ of an $\alpha$-locally
differentially private mechanism. -/
lemma IsLocalDP.pointwise {α : ℝ} {X Y : Type*} [Fintype Y] {Q : X → Y → ℝ}
    (hQ : IsLocalDP α Q) (x x' : X) (y : Y) : Q x y ≤ Real.exp α * Q x' y := hQ.2 x x' y

/-- Event-level likelihood-ratio bound $\sum_{y \in S} Q(x, y) \le e^\alpha \sum_{y \in S} Q(x', y)$
for every finite event `S : Finset Y`. -/
theorem IsLocalDP.sum_finset_le {α : ℝ} {X Y : Type*} [Fintype Y] {Q : X → Y → ℝ}
    (hQ : IsLocalDP α Q) (x x' : X) (S : Finset Y) :
    ∑ y ∈ S, Q x y ≤ Real.exp α * ∑ y ∈ S, Q x' y := by
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun y _ ↦ hQ.pointwise x x' y

/-- Measure-level event bound
$\Pr[o_i \in O \mid x_i = x] \le e^\alpha \Pr[o_i \in O \mid x_i = x']$
for any event `O : Set Y` under the Markov kernel measure `hQ.isDiscreteMarkovKernel.toMeasure`. -/
theorem IsLocalDP.measureReal_le {α : ℝ} {X Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {Q : X → Y → ℝ} (hQ : IsLocalDP α Q)
    (x x' : X) (O : Set Y) :
    (hQ.isDiscreteMarkovKernel.toMeasure x).real O ≤
      Real.exp α * (hQ.isDiscreteMarkovKernel.toMeasure x').real O := by
  classical
  rw [hQ.isDiscreteMarkovKernel.measureReal_toMeasure_eq_sum,
    hQ.isDiscreteMarkovKernel.measureReal_toMeasure_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy : y ∈ O <;> simp [hy, hQ.pointwise x x' y]

/-- Equivalence between $\alpha$-local differential privacy and $\alpha$-pure differential privacy
(`InformationTheory.IsPureDP`) with respect to universal input adjacency on `X`. -/
theorem isLocalDP_iff_isPureDP {α : ℝ} {X Y : Type*} [Fintype Y] {Q : X → Y → ℝ} :
    IsLocalDP α Q ↔ IsDiscreteMarkovKernel Q ∧ IsPureDP (fun _ _ : X ↦ True) Q α := by
  rw [isLocalDP_iff, isPureDP_iff_pointwise]
  exact and_congr_right fun _ ↦ ⟨fun h x x' _ y ↦ h x x' y, fun h x x' y ↦ h trivial y⟩

/-- For nonnegative privacy budget $\alpha \ge 0$, `IsLocalDP α Q` is equivalent to
`IsDiscreteMarkovKernel Q ∧ IsPureDP (· ≠ ·) Q α`. -/
theorem isLocalDP_iff_isPureDP_ne {α : ℝ} (hα : 0 ≤ α) {X Y : Type*} [Fintype Y]
    {Q : X → Y → ℝ} :
    IsLocalDP α Q ↔ IsDiscreteMarkovKernel Q ∧ IsPureDP (· ≠ ·) Q α := by
  rw [isLocalDP_iff, isPureDP_iff_pointwise]
  refine and_congr_right fun hM ↦ ⟨fun h x x' _ y ↦ h x x' y, fun h x x' y ↦ ?_⟩
  rcases eq_or_ne x x' with rfl | hne
  · exact le_mul_of_one_le_left (hM.nonneg x y) (Real.one_le_exp hα)
  · exact h hne y

/-- Single-user replacement adjacency on $n$-user datasets `Fin n → X`: `x` and `x'` differ in at
most one user's sample. -/
def SingleUserAdj {X : Type*} {n : ℕ} (x x' : Fin n → X) : Prop :=
  ∃ i₀ : Fin n, ∀ i : Fin n, i ≠ i₀ → x i = x' i

/-- Every adaptive local channel of a sequentially interactive protocol `P` satisfies
$\alpha$-local differential privacy. -/
def SeqInteractiveProtocol.IsLocalDP {X O : Type*} [Fintype O] {n : ℕ}
    (P : SeqInteractiveProtocol X O n) (α : ℝ) : Prop :=
  ∀ t : Fin n, ∀ h : Fin t → O,
    Papers.arxiv_2305_07751.IsLocalDP α (fun x y ↦ (P.channel t h x y).toReal)

/-- Any sequentially interactive protocol whose adaptive channels satisfy $\alpha$-local
differential privacy ($\alpha \ge 0$) and which queries each user at most once satisfies
$\alpha$-pure differential privacy on the full $n$-user transcript distribution. -/
theorem SeqInteractiveProtocol.isPureDP_transcriptPMF {X O : Type*} [Fintype O] {n : ℕ}
    {P : SeqInteractiveProtocol X O n} {α : ℝ} (hα : 0 ≤ α) (hP : P.IsLocalDP α) :
    IsPureDP (SingleUserAdj (X := X) (n := n))
      (fun x o ↦ (P.transcriptPMF x o).toReal) α := by
  rw [isPureDP_iff_pointwise]
  rintro x x' ⟨i₀, hi₀⟩ o
  simp only [SeqInteractiveProtocol.transcriptPMF_apply, ENNReal.toReal_prod]
  by_cases hex : ∃ t₀ : Fin n, P.queryUser t₀ (transcriptPrefix o t₀) = i₀
  · obtain ⟨t₀, ht₀⟩ := hex
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀), ← mul_assoc,
      Finset.prod_congr rfl fun t ht ↦ by
        rw [hi₀ _ (ht₀ ▸ (P.distinct_users o).ne (Finset.mem_erase.mp ht).1)]]
    exact mul_le_mul_of_nonneg_right ((hP t₀ (transcriptPrefix o t₀)).pointwise _ _ (o t₀))
      (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  · push Not at hex
    rw [Finset.prod_congr rfl fun t _ ↦ by rw [hi₀ _ (hex t)]]
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
      (Real.one_le_exp hα)

/-- Communication complexity predicate: a finite message alphabet `Y` uses at most `b` bits per
message when $|Y| \le 2^b$. -/
def HasCommBits {Y : Type*} [Fintype Y] (b : ℕ) : Prop := Fintype.card Y ≤ 2 ^ b

/-- Definitional unfolding of `HasCommBits`. -/
lemma hasCommBits_def {Y : Type*} [Fintype Y] (b : ℕ) :
    HasCommBits (Y := Y) b = (Fintype.card Y ≤ 2 ^ b) := rfl

/-- Cardinality characterization of `HasCommBits`. -/
@[simp, grind =]
lemma hasCommBits_iff {Y : Type*} [Fintype Y] (b : ℕ) :
    HasCommBits (Y := Y) b ↔ Fintype.card Y ≤ 2 ^ b := Iff.rfl

/-- Canonical $b$-bit alphabet `Fin (2 ^ b)` satisfies `HasCommBits b`. -/
lemma hasCommBits_fin_pow (b : ℕ) : HasCommBits (Y := Fin (2 ^ b)) b := by simp

/-- Boolean message alphabet `Bool` satisfies `HasCommBits 1` ($1$-bit communication). -/
lemma hasCommBits_bool : HasCommBits (Y := Bool) 1 := by simp

/-- $b$-bit randomized response transition kernel on `Fin (2 ^ b)` with privacy parameter `α`,
preserving the input with probability $\lambda + (1 - \lambda) / 2^b$ and resampling uniformly with
probability $(1 - \lambda) / 2^b$ where $\lambda = \frac{e^\alpha - 1}{2^b + e^\alpha - 1}$. -/
def randomizedResponseKernel (b : ℕ) (α : ℝ) (v v' : Fin (2 ^ b)) : ℝ :=
  let K : ℝ := (2 ^ b : ℝ); let lam : ℝ := (Real.exp α - 1) / (K + Real.exp α - 1)
  if v = v' then lam + (1 - lam) / K else (1 - lam) / K

/-- Pointwise evaluation of `randomizedResponseKernel`. -/
@[simp, grind =]
lemma randomizedResponseKernel_apply (b : ℕ) (α : ℝ) (v v' : Fin (2 ^ b)) :
    randomizedResponseKernel b α v v' =
      let K : ℝ := (2 ^ b : ℝ); let lam : ℝ := (Real.exp α - 1) / (K + Real.exp α - 1)
      if v = v' then lam + (1 - lam) / K else (1 - lam) / K := rfl

/-- For any `b : ℕ` and `α ≥ 0`, `randomizedResponseKernel b α` satisfies $\alpha$-local
differential privacy. -/
theorem isLocalDP_randomizedResponseKernel (b : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    IsLocalDP α (randomizedResponseKernel b α) := by
  set K : ℝ := (2 ^ b : ℝ)
  have hK_pos : 0 < K := by positivity
  have hexp_ge1 : 1 ≤ Real.exp α := Real.one_le_exp hα
  have hden_pos : 0 < K + Real.exp α - 1 := by linarith
  set lam : ℝ := (Real.exp α - 1) / (K + Real.exp α - 1)
  have hlam_nn : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hexp_ge1) hden_pos.le
  have h1mlam_eq : 1 - lam = K / (K + Real.exp α - 1) := by
    dsimp [lam]; field_simp [hden_pos.ne']; ring
  have h1mlam_nn : 0 ≤ 1 - lam := by rw [h1mlam_eq]; positivity
  have hoff_pos : 0 < (1 - lam) / K := by rw [h1mlam_eq]; positivity
  have hratio : lam + (1 - lam) / K = Real.exp α * ((1 - lam) / K) := by
    rw [h1mlam_eq]; dsimp [lam]; field_simp [hden_pos.ne', hK_pos.ne']; ring
  rw [isLocalDP_iff, isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨⟨fun v v' ↦ ?_, fun v ↦ ?_⟩, fun v v' y ↦ ?_⟩
  · rw [randomizedResponseKernel_apply]; split_ifs
    · exact add_nonneg hlam_nn (div_nonneg h1mlam_nn hK_pos.le)
    · exact div_nonneg h1mlam_nn hK_pos.le
  · have hsum : (∑ v' : Fin (2 ^ b), randomizedResponseKernel b α v v') =
        (lam + (1 - lam) / K) + (((2 ^ b : ℕ) : ℝ) - 1) * ((1 - lam) / K) := by
      simp only [randomizedResponseKernel_apply]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v), ite_eq_left rfl,
        Finset.sum_congr rfl fun v' hv' ↦ ite_eq_right (Finset.mem_erase.mp hv').1.symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_two_pow (n := b)), Nat.cast_one]
    have hK_eq : ((2 ^ b : ℕ) : ℝ) = K := by push_cast; rfl
    rw [hsum, hK_eq]; field_simp [hK_pos.ne']; ring
  · by_cases hvy : v = y <;> by_cases hv'y : v' = y <;>
      simp only [randomizedResponseKernel_apply, hvy, hv'y, ite_true, ite_false]
    · exact le_mul_of_one_le_left (add_nonneg hlam_nn (div_nonneg h1mlam_nn hK_pos.le)) hexp_ge1
    · exact hratio.le
    · calc (1 - lam) / K ≤ Real.exp α * ((1 - lam) / K) :=
            le_mul_of_one_le_left hoff_pos.le hexp_ge1
        _ ≤ Real.exp α * (lam + (1 - lam) / K) := by gcongr; linarith
    · exact le_mul_of_one_le_left hoff_pos.le hexp_ge1

end DistributedProtocolsAndLDP

/-! ### 3. Tree-Structured, Chain-Structured, and Star-Structured Distributions -/

section TreeChainStarDistributions

/-- A discrete probability distribution `p : (Fin d → α) → ℝ` is tree-structured with respect to a
tree `T : SimpleGraph (Fin d)` (`hT : T.IsTree`) and root `root : Fin d` if `IsProbDist p` and
$p(x) = q_{\{\mathrm{root}\}}(x_{\mathrm{root}}) \prod_{v \neq \mathrm{root}}
q_{\{v, \mathrm{pa}(v)\}}(x_v, x_{\mathrm{pa}(v)}) / q_{\{\mathrm{pa}(v)\}}(x_{\mathrm{pa}(v)})$,
guarded so that when a parent marginal is `0`, the corresponding factor (and $p(x)$) is `0`. -/
def IsTreeStructured {d : ℕ} {α : Type*} [Fintype α] (p : (Fin d → α) → ℝ)
    (T : SimpleGraph (Fin d)) (hT : T.IsTree) (root : Fin d) : Prop :=
  IsProbDist p ∧
    ∀ x : Fin d → α,
      p x = nodeMarginal p root (x root) *
        ∏ v ∈ Finset.univ.erase root,
          if nodeMarginal p (hT.treeParent root v) (x (hT.treeParent root v)) = 0 then 0
          else pairMarginal p v (hT.treeParent root v) (x v) (x (hT.treeParent root v)) /
            nodeMarginal p (hT.treeParent root v) (x (hT.treeParent root v))

/-- Definitional unfolding of `IsTreeStructured`. -/
lemma isTreeStructured_def {d : ℕ} {α : Type*} [Fintype α] (p : (Fin d → α) → ℝ)
    (T : SimpleGraph (Fin d)) (hT : T.IsTree) (root : Fin d) :
    IsTreeStructured p T hT root =
      (IsProbDist p ∧ ∀ x : Fin d → α, p x = nodeMarginal p root (x root) *
        ∏ v ∈ Finset.univ.erase root,
          if nodeMarginal p (hT.treeParent root v) (x (hT.treeParent root v)) = 0 then 0
          else pairMarginal p v (hT.treeParent root v) (x v) (x (hT.treeParent root v)) /
            nodeMarginal p (hT.treeParent root v) (x (hT.treeParent root v))) := rfl

/-- Characterization of `IsTreeStructured`. -/
@[simp, grind =]
lemma isTreeStructured_iff {d : ℕ} {α : Type*} [Fintype α] {p : (Fin d → α) → ℝ}
    {T : SimpleGraph (Fin d)} {hT : T.IsTree} {root : Fin d} :
    IsTreeStructured p T hT root ↔
      IsProbDist p ∧ ∀ x : Fin d → α, p x = nodeMarginal p root (x root) *
        ∏ v ∈ Finset.univ.erase root,
          if nodeMarginal p (hT.treeParent root v) (x (hT.treeParent root v)) = 0 then 0
          else pairMarginal p v (hT.treeParent root v) (x v) (x (hT.treeParent root v)) /
            nodeMarginal p (hT.treeParent root v) (x (hT.treeParent root v)) := Iff.rfl

private lemma pairMarginal_le_nodeMarginal_right {d : ℕ} {α : Type*} [Fintype α]
    {p : (Fin d → α) → ℝ} (hp : IsProbDist p) (u v : Fin d) (a b : α) :
    pairMarginal p u v a b ≤ nodeMarginal p v b := by
  rw [← sum_pairMarginal_left p u v b]
  exact Finset.single_le_sum (fun a' _ ↦ pairMarginal_nonneg hp.nonneg u v a' b) (Finset.mem_univ a)

private lemma pairMarginal_le_nodeMarginal_left {d : ℕ} {α : Type*} [Fintype α]
    {p : (Fin d → α) → ℝ} (hp : IsProbDist p) (u v : Fin d) (a b : α) :
    pairMarginal p u v a b ≤ nodeMarginal p u a := by
  rw [← sum_pairMarginal_right p u v a]
  exact Finset.single_le_sum (fun b' _ ↦ pairMarginal_nonneg hp.nonneg u v a b') (Finset.mem_univ b)

/-- Under `IsProbDist p`, the guarded conditional ratio in `IsTreeStructured` coincides with raw
real division (via Lean's `0 / 0 = 0` convention). -/
theorem isTreeStructured_iff_div {d : ℕ} {α : Type*} [Fintype α] {p : (Fin d → α) → ℝ}
    {T : SimpleGraph (Fin d)} {hT : T.IsTree} {root : Fin d} :
    IsTreeStructured p T hT root ↔
      IsProbDist p ∧
        ∀ x : Fin d → α,
          p x = nodeMarginal p root (x root) *
            ∏ v ∈ Finset.univ.erase root,
              pairMarginal p v (hT.treeParent root v) (x v) (x (hT.treeParent root v)) /
                nodeMarginal p (hT.treeParent root v) (x (hT.treeParent root v)) := by
  rw [isTreeStructured_iff]
  refine and_congr_right fun hp ↦ forall_congr' fun x ↦ iff_of_eq <|
    congrArg (fun z ↦ p x = nodeMarginal p root (x root) * z) (Finset.prod_congr rfl fun v _ ↦ ?_)
  by_cases h0 : nodeMarginal p (hT.treeParent root v) (x (hT.treeParent root v)) = 0
  · have hnum : pairMarginal p v (hT.treeParent root v) (x v) (x (hT.treeParent root v)) = 0 :=
      le_antisymm
        ((pairMarginal_le_nodeMarginal_right hp v (hT.treeParent root v) _ _).trans_eq h0)
        (pairMarginal_nonneg hp.nonneg _ _ _ _)
    simp [h0, hnum]
  · simp [h0]

/-- When any parent marginal vanishes at `x`, a tree-structured distribution assigns `p x = 0`. -/
theorem IsTreeStructured.eq_zero_of_parentMarginal_eq_zero {d : ℕ} {α : Type*} [Fintype α]
    {p : (Fin d → α) → ℝ} {T : SimpleGraph (Fin d)} {hT : T.IsTree} {root : Fin d}
    (hTS : IsTreeStructured p T hT root) {x : Fin d → α} {v : Fin d} (hv : v ≠ root)
    (h0 : nodeMarginal p (hT.treeParent root v) (x (hT.treeParent root v)) = 0) :
    p x = 0 := by
  rw [hTS.2 x, ← Finset.mul_prod_erase (Finset.univ.erase root) _
    (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩), ite_eq_left h0, zero_mul, mul_zero]

private lemma prod_edgeFinset_eq_prod_erase_root {V M : Type*} [CommMonoid M] [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (root : V)
    (f : Sym2 V → M) :
    (∏ e ∈ T.edgeFinset, f e) =
      ∏ v ∈ Finset.univ.erase root, f s(v, hT.treeParent root v) := by
  refine (Finset.prod_bij (fun v _ ↦ s(v, hT.treeParent root v))
    (fun v hv ↦ T.mem_edgeFinset.mpr (hT.adj_treeParent (Finset.mem_erase.mp hv).1).symm)
    ?_ ?_ fun _ _ ↦ rfl).symm
  · intro v₁ hv₁ v₂ hv₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · have hc1 := (hT.isChild_treeParent (Finset.mem_erase.mp hv₁).1).vertexLength_eq
      have hc2 := (hT.isChild_treeParent (Finset.mem_erase.mp hv₂).1).vertexLength_eq
      rw [h2] at hc1; rw [h1] at hc1; omega
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rcases (hT.adj_iff_isChild_or_isChild (o := root)).mp (T.mem_edgeFinset.mp he) with
        hab | hba
      · exact ⟨b, Finset.mem_erase.mpr ⟨hab.ne_root, Finset.mem_univ _⟩,
          by rw [hT.isAncestor_treeParent_of_isChild hab, Sym2.eq_swap]⟩
      · exact ⟨a, Finset.mem_erase.mpr ⟨hba.ne_root, Finset.mem_univ _⟩,
          by rw [hT.isAncestor_treeParent_of_isChild hba]⟩

private lemma sum_edgeFinset_eq_sum_erase_root {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (root : V) (f : Sym2 V → ℝ) :
    (∑ e ∈ T.edgeFinset, f e) = ∑ v ∈ Finset.univ.erase root, f s(v, hT.treeParent root v) :=
  Multiplicative.ofAdd.injective (by
    simpa [ofAdd_sum] using prod_edgeFinset_eq_prod_erase_root (M := Multiplicative ℝ) hT root
      (fun e ↦ Multiplicative.ofAdd (f e)))

/-- For any strictly positive probability distribution `p` on `Fin d → α` and rooted tree
`(T, root)`, `p` is tree-structured if and only if `p = treeProjection T p`. -/
theorem isTreeStructured_iff_treeProjection {d : ℕ} {α : Type*} [Fintype α]
    {p : (Fin d → α) → ℝ} (hp : IsProbDist p) (hpos : ∀ x : Fin d → α, 0 < p x)
    (T : SimpleGraph (Fin d)) (hT : T.IsTree) (root : Fin d) :
    IsTreeStructured p T hT root ↔ p = treeProjection T p := by
  classical
  have _ : Nonempty α := ⟨hp.nonempty.some root⟩
  have hproj_eq : ∀ x : Fin d → α,
      treeProjection T p x =
        nodeMarginal p root (x root) *
          ∏ v ∈ Finset.univ.erase root,
            pairMarginal p v (hT.treeParent root v) (x v) (x (hT.treeParent root v)) /
              nodeMarginal p (hT.treeParent root v) (x (hT.treeParent root v)) := fun x ↦ by
    rw [treeProjection_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ root),
      mul_assoc, prod_edgeFinset_eq_prod_erase_root hT root (edgeRatio p x),
      ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun v _ ↦ ?_)
    rw [edgeRatio_mk, ← mul_div_assoc]
    exact mul_div_mul_left _ _ (nodeMarginal_pos hpos v (x v)).ne'
  rw [isTreeStructured_iff_div]
  exact ⟨fun ⟨_, hfor⟩ ↦ funext fun x ↦ (hfor x).trans (hproj_eq x).symm,
    fun heq ↦ ⟨hp, fun x ↦ (congrFun heq x).trans (hproj_eq x)⟩⟩

/-- Root-directed orientation of a rooted tree `(T, root)`, directing each tree edge away from
`root` (`u → v` iff `hT.IsChild root u v`). -/
def rootedTreeDigraph {d : ℕ} (T : SimpleGraph (Fin d)) (hT : T.IsTree) (root : Fin d) :
    Digraph (Fin d) where Adj u v := hT.IsChild root u v

/-- Adjacency characterization in `rootedTreeDigraph`. -/
@[simp, grind =]
lemma rootedTreeDigraph_adj {d : ℕ} (T : SimpleGraph (Fin d)) (hT : T.IsTree) (root u v : Fin d) :
    (rootedTreeDigraph T hT root).Adj u v ↔ hT.IsChild root u v := Iff.rfl

/-- The root-directed orientation `rootedTreeDigraph T hT root` is acyclic. -/
theorem isAcyclic_rootedTreeDigraph {d : ℕ} (T : SimpleGraph (Fin d)) (hT : T.IsTree)
    (root : Fin d) : (rootedTreeDigraph T hT root).IsAcyclic := by
  have hlt : ∀ {u v : Fin d},
      Relation.TransGen (rootedTreeDigraph T hT root).Adj u v →
        T.vertexLength root u < T.vertexLength root v := fun huv ↦ by
    induction huv with
    | single h => rw [h.vertexLength_eq]; omega
    | tail _ hxy ih => exact ih.trans (by rw [hxy.vertexLength_eq]; omega)
  exact fun v hvv ↦ Nat.lt_irrefl _ (hlt hvv)

private lemma separates_sdiff_sector_treeParent {d : ℕ} {T : SimpleGraph (Fin d)} (hT : T.IsTree)
    (root : Fin d) {v : Fin d} (hv : v ≠ root) {S : Set (Fin d)}
    (hS : S ⊆ (hT.sector root v)ᶜ) :
    T.SetSeparates {v} (S \ {hT.treeParent root v}) {hT.treeParent root v} := by
  rw [SimpleGraph.setSeparates_iff]
  rintro a ha b ⟨hbS, _⟩ q; rw [Set.mem_singleton_iff] at ha; subst ha
  obtain ⟨dart, hdart, hfst, hsnd⟩ :=
    q.exists_boundary_dart (hT.sector root a) (hT.self_mem_sector root a) (hS hbS)
  rcases (hT.adj_iff_isChild_or_isChild (o := root)).mp dart.adj with hchild | hpar
  · exact (hsnd (hT.isAncestor_trans hfst hchild.isAncestor)).elim
  · by_cases hfv : dart.fst = a
    · exact ⟨dart.snd, q.dart_snd_mem_support_of_mem_darts hdart,
        (hT.isAncestor_treeParent_of_isChild (hfv ▸ hpar)).symm⟩
    · have hfst_ne_root : dart.fst ≠ root := fun h ↦ hv (hT.isAncestor_root_iff.mp (h ▸ hfst))
      exact (hsnd ((hT.isAncestor_treeParent_of_isChild hpar) ▸
        ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hfst_ne_root).mp hfst).resolve_left
          (Ne.symm hfv))).elim

private lemma cylinderMarginal_pair {d : ℕ} {α : Type*} [Fintype α] (p : (Fin d → α) → ℝ)
    {u v : Fin d} (_huv : u ≠ v) (x : Fin d → α) :
    cylinderMarginal p ({u, v} : Set (Fin d)) x = pairMarginal p u v (x u) (x v) := by
  classical
  rw [cylinderMarginal_eq_sum, pairMarginal_apply]
  exact Finset.sum_congr rfl fun y _ ↦ by simp [forall_eq_or_imp]

private lemma cylinderMarginal_singleton {d : ℕ} {α : Type*} [Fintype α] (p : (Fin d → α) → ℝ)
    (v : Fin d) (x : Fin d → α) :
    cylinderMarginal p ({v} : Set (Fin d)) x = nodeMarginal p v (x v) := by
  classical
  rw [cylinderMarginal_eq_sum, nodeMarginal_apply]; exact Finset.sum_congr rfl fun y _ ↦ by simp

private def IsTreeAncestralFinset {d : ℕ} {T : SimpleGraph (Fin d)} (hT : T.IsTree)
    (root : Fin d) (U : Finset (Fin d)) : Prop :=
  ∀ w ∈ U, w ≠ root → hT.treeParent root w ∈ U

private lemma mem_root_of_isTreeAncestralFinset {d : ℕ} {T : SimpleGraph (Fin d)}
    (hT : T.IsTree) (root : Fin d) {U : Finset (Fin d)}
    (hU : IsTreeAncestralFinset hT root U) (hne : U.Nonempty) : root ∈ U := by
  obtain ⟨w₀, hw₀⟩ := hne; obtain ⟨k, hk⟩ : ∃ k, T.vertexLength root w₀ = k := ⟨_, rfl⟩
  induction k generalizing w₀ with
  | zero => exact (hT.vertexLength_eq_zero_iff.mp hk) ▸ hw₀
  | succ m ih =>
    have hne_r : w₀ ≠ root := fun h ↦ by subst h; rw [vertexLength_self] at hk; omega
    exact ih (hT.treeParent root w₀) (hU w₀ hw₀ hne_r)
      (by have := hT.vertexLength_treeParent_add_one hne_r; omega)

private lemma cylinderMarginal_eq_of_isTreeAncestralFinset {d : ℕ} {α : Type*} [Fintype α]
    {p : (Fin d → α) → ℝ} (hp : IsProbDist p) {T : SimpleGraph (Fin d)} (hT : T.IsTree)
    (root : Fin d) (hGM : IsGlobalMarkov T (configCondIndep hp)) :
    ∀ (m : ℕ) (U : Finset (Fin d)), U.card = m → IsTreeAncestralFinset hT root U →
      ∀ x : Fin d → α,
        cylinderMarginal p (U : Set (Fin d)) x =
          (if root ∈ U then nodeMarginal p root (x root) else 1) *
            ∏ w ∈ U.erase root,
              if nodeMarginal p (hT.treeParent root w) (x (hT.treeParent root w)) = 0 then 0
              else pairMarginal p w (hT.treeParent root w) (x w) (x (hT.treeParent root w)) /
                nodeMarginal p (hT.treeParent root w) (x (hT.treeParent root w))
  | 0, U, hcard, _, x => by
    rw [Finset.card_eq_zero] at hcard; subst hcard; simp [hp.sum_eq_one]
  | m + 1, U, hcard, hU, x => by
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvU, hvmax⟩ := U.exists_max_image (T.vertexLength root) hne
    have hrootU : root ∈ U := mem_root_of_isTreeAncestralFinset hT root hU hne
    rcases eq_or_ne v root with rfl | hvr
    · have hU_eq : U = {v} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hvU, fun w hwU ↦
        hT.vertexLength_eq_zero_iff.mp
          (by have := hvmax w hwU; rw [vertexLength_self] at this; omega)⟩
      subst hU_eq; simp [cylinderMarginal_singleton]
    · set pa : Fin d := hT.treeParent root v
      let U' : Finset (Fin d) := U.erase v
      have hU'_anc : IsTreeAncestralFinset hT root U' := fun w hw hwr ↦ by
        rw [Finset.mem_erase] at hw ⊢
        refine ⟨fun hpa ↦ ?_, hU w hw.2 hwr⟩
        have h1 := hT.vertexLength_treeParent_add_one hwr; have hle := hvmax w hw.2
        rw [hpa] at h1; omega
      have ih := cylinderMarginal_eq_of_isTreeAncestralFinset hp hT root hGM m U'
        (Nat.succ.inj ((Finset.card_erase_add_one hvU).trans hcard)) hU'_anc x
      have hrootU' : root ∈ U' := Finset.mem_erase.mpr ⟨hvr.symm, hrootU⟩
      have hv_not_erase : v ∉ U'.erase root := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have herase_eq : U.erase root = insert v (U'.erase root) := by
        ext w; simp only [U', Finset.mem_erase, Finset.mem_insert]
        by_cases hw : w = v <;> simp [hw, hvr, hvU]
      rw [herase_eq, Finset.prod_insert hv_not_erase, ite_eq_left hrootU]
      rw [ite_eq_left hrootU'] at ih
      have hU'_sub_compl : (U' : Set (Fin d)) ⊆ (hT.sector root v)ᶜ := fun w hwU' hwsec ↦ by
        rw [Finset.mem_coe, Finset.mem_erase] at hwU'
        have hlt := hT.vertexLength_lt_of_isAncestor_ne hwsec hwU'.1.symm
        have hle := hvmax w hwU'.2; omega
      have hv_ne_pa : v ≠ pa := (hT.isChild_treeParent hvr).ne.symm
      have hpaU' : pa ∈ U' := Finset.mem_erase.mpr ⟨hv_ne_pa.symm, hU v hvU hvr⟩
      have hdisj1 : Disjoint ({v} : Set (Fin d)) ((U' : Set (Fin d)) \ {pa}) :=
        Set.disjoint_singleton_left.mpr fun h ↦ by simp [U'] at h
      have hmarg := (configCondIndep_iff_cylinderMarginal_of_disjoint hp hdisj1).mp
        (hGM hdisj1 (Set.disjoint_singleton.mpr hv_ne_pa) Set.disjoint_sdiff_left
          (separates_sdiff_sector_treeParent hT root hvr hU'_sub_compl)) x
      have hU'_eq : ((U' : Set (Fin d)) \ {pa}) ∪ {pa} = (U' : Set (Fin d)) :=
        Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hpaU')
      have hunion2 : ({v} : Set (Fin d)) ∪ ((U' : Set (Fin d)) \ {pa}) ∪ {pa} =
          (U : Set (Fin d)) := by
        rw [Set.union_assoc, hU'_eq, Set.singleton_union]
        ext w; simp only [U', Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase]
        by_cases hw : w = v <;> simp [hw, hvU]
      rw [hunion2, show ({v} : Set (Fin d)) ∪ {pa} = {v, pa} from rfl,
        cylinderMarginal_pair p hv_ne_pa, cylinderMarginal_singleton, hU'_eq] at hmarg
      by_cases hpa0 : nodeMarginal p pa (x pa) = 0
      · rw [ite_eq_left hpa0, zero_mul, mul_zero]
        exact le_antisymm ((cylinderMarginal_mono_subset hp.nonneg
          (Set.singleton_subset_iff.mpr (Finset.mem_erase.mp hpaU').2) x).trans_eq
          (by rw [cylinderMarginal_singleton, hpa0])) (cylinderMarginal_nonneg hp.nonneg _ _)
      · rw [ite_eq_right hpa0]
        by_cases hU'0 : cylinderMarginal p (U' : Set (Fin d)) x = 0
        · rw [mul_left_comm, ← ih, hU'0, mul_zero]
          exact le_antisymm ((cylinderMarginal_mono_subset hp.nonneg
            (Finset.coe_subset.mpr (Finset.erase_subset v U)) x).trans_eq hU'0)
            (cylinderMarginal_nonneg hp.nonneg _ _)
        · rw [mul_left_comm, ← ih, div_mul_eq_mul_div]; exact eq_div_of_mul_eq hpa0 hmarg

private lemma moralGraph_rootedTreeDigraph {d : ℕ} (T : SimpleGraph (Fin d)) (hT : T.IsTree)
    (root : Fin d) : (rootedTreeDigraph T hT root).moralGraph = T := by
  ext u v; rw [Digraph.moralGraph_adj]; simp only [rootedTreeDigraph_adj]
  refine ⟨?_, fun hadj ↦ ⟨hadj.ne, ?_⟩⟩
  · rintro ⟨huv, h | h | ⟨w, huw, hvw⟩⟩ <;>
      first | exact h.adj | exact h.adj.symm | exact (huv (huw.unique_parent hvw)).elim
  · rcases (hT.adj_iff_isChild_or_isChild (o := root)).mp hadj with h | h <;>
      [exact Or.inl h; exact Or.inr (Or.inl h)]

private lemma isTreeStructured_of_isGlobalMarkov {d : ℕ} {α : Type*} [Fintype α]
    {p : (Fin d → α) → ℝ} (hp : IsProbDist p) {T : SimpleGraph (Fin d)} (hT : T.IsTree)
    (root : Fin d) (hGM : IsGlobalMarkov T (configCondIndep hp)) :
    IsTreeStructured p T hT root := ⟨hp, fun x ↦ by
  have hfull := cylinderMarginal_eq_of_isTreeAncestralFinset hp hT root hGM
    (Finset.univ : Finset (Fin d)).card Finset.univ rfl (fun _ _ _ ↦ Finset.mem_univ _) x
  rwa [Finset.coe_univ, cylinderMarginal_univ, ite_eq_left (Finset.mem_univ root)] at hfull⟩

/-- Equivalence between tree-structured distributions on `(T, root)` and distributions having a
Bayesian network factorization over the root-directed orientation `rootedTreeDigraph T hT root`
(valid for arbitrary distributions, including those with zero entries). -/
theorem isTreeStructured_iff_hasBayesianFactorization {d : ℕ} {α : Type*} [Fintype α]
    {p : (Fin d → α) → ℝ} (hp : IsProbDist p) (T : SimpleGraph (Fin d)) (hT : T.IsTree)
    (root : Fin d) :
    IsTreeStructured p T hT root ↔
      HasBayesianFactorization (rootedTreeDigraph T hT root) p := by
  classical
  let D := rootedTreeDigraph T hT root
  have _ : Nonempty α := ⟨hp.nonempty.some root⟩
  constructor
  · intro hTS
    let K : ∀ v : Fin d, (D.inNeighborSet v → α) → α → ℝ := fun v u a ↦
      if hv : v = root then nodeMarginal p root a
      else
        let pa := hT.treeParent root v
        let b := u ⟨pa, hT.isChild_treeParent hv⟩
        if nodeMarginal p pa b = 0 then (1 : ℝ) / Fintype.card α
        else pairMarginal p v pa a b / nodeMarginal p pa b
    have hK : IsCondProbTableFamily D (α := fun _ ↦ α) K := fun v u ↦ by
      dsimp only [K]; split_ifs with hv h0
      · exact isProbDist_nodeMarginal hp root
      · exact isProbDist_iff.mpr ⟨fun _ ↦ by positivity, by
          simp [(Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card α).ne']⟩
      · have hpos_pa := lt_of_le_of_ne (nodeMarginal_nonneg hp.nonneg _ _) (Ne.symm h0)
        have hsum : (∑ a : α, pairMarginal p v (hT.treeParent root v) a
            (u ⟨hT.treeParent root v, hT.isChild_treeParent hv⟩)) =
            nodeMarginal p (hT.treeParent root v)
              (u ⟨hT.treeParent root v, hT.isChild_treeParent hv⟩) :=
          sum_pairMarginal_left p v _ _
        exact isProbDist_iff.mpr
          ⟨fun a ↦ div_nonneg (pairMarginal_nonneg hp.nonneg _ _ _ _) hpos_pa.le,
            by rw [← Finset.sum_div, hsum, div_self h0]⟩
    refine ⟨K, hK, funext fun x ↦ ?_⟩
    by_cases hall : ∀ u : Fin d, nodeMarginal p u (x u) ≠ 0
    · rw [hTS.2 x, bayesianJointDist_apply,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ root)]
      refine congrArg₂ _ (by simp [K]) (Finset.prod_congr rfl fun v hv ↦ ?_)
      dsimp only [K]
      rw [dite_eq_right (Finset.mem_erase.mp hv).1, ite_eq_right (hall _), ite_eq_right (hall _)]
    · push Not at hall; obtain ⟨u₀, hu₀⟩ := hall
      have hle : p x ≤ nodeMarginal p u₀ (x u₀) := by
        rw [nodeMarginal_apply]
        exact (ite_eq_left (rfl : x u₀ = x u₀) (e := (0 : ℝ))).symm.trans_le
          (Finset.single_le_sum (f := fun y : Fin d → α ↦ if y u₀ = x u₀ then p y else 0)
            (fun y _ ↦ by
              by_cases hy : y u₀ = x u₀
              · rw [ite_eq_left hy]; exact hp.nonneg y
              · rw [ite_eq_right hy])
            (Finset.mem_univ x))
      rw [le_antisymm (hle.trans_eq hu₀) (hp.nonneg x)]
      symm; by_contra hne; rw [bayesianJointDist_apply] at hne
      have hK_nz : ∀ v : Fin d, K v (fun u ↦ x u.1) (x v) ≠ 0 :=
        fun v hv0 ↦ hne (Finset.prod_eq_zero (Finset.mem_univ v) hv0)
      have hnode_nz : ∀ k : ℕ, ∀ w : Fin d, T.vertexLength root w = k →
          nodeMarginal p w (x w) ≠ 0 := fun k ↦ by
        induction k with
        | zero =>
          intro w hw; obtain rfl := (hT.vertexLength_eq_zero_iff.mp hw).symm
          simpa [K] using hK_nz root
        | succ m ih =>
          intro w hw
          have hwr : w ≠ root := fun h ↦ by subst h; rw [vertexLength_self] at hw; omega
          have hpa_nz := ih (hT.treeParent root w)
            (by have := hT.vertexLength_treeParent_add_one hwr; omega)
          have hw_fac := hK_nz w
          dsimp only [K] at hw_fac; rw [dite_eq_right hwr, ite_eq_right hpa_nz] at hw_fac
          exact fun hnw0 ↦ left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at hw_fac)
            (le_antisymm ((pairMarginal_le_nodeMarginal_left hp w
              (hT.treeParent root w) (x w) (x (hT.treeParent root w))).trans_eq hnw0)
              (pairMarginal_nonneg hp.nonneg _ _ _ _))
      exact absurd hu₀ (hnode_nz (T.vertexLength root u₀) u₀ rfl)
  · rintro ⟨K, hK, rfl⟩
    have hGM := (hasNonnegCliqueFactorization_moralGraph_bayesianJointDist D hK).isGlobalMarkov hp
    rw [moralGraph_rootedTreeDigraph T hT root] at hGM
    exact isTreeStructured_of_isGlobalMarkov hp hT root hGM

/-- **Conditional independence characterization (undirected global Markov)**: for any discrete
probability distribution `p`, `p` is tree-structured on `(T, root)` if and only if `p` satisfies the
global Markov property with respect to `T`. -/
theorem isTreeStructured_iff_isGlobalMarkov {d : ℕ} {α : Type*} [Fintype α]
    {p : (Fin d → α) → ℝ} (hp : IsProbDist p) (T : SimpleGraph (Fin d)) (hT : T.IsTree)
    (root : Fin d) : IsTreeStructured p T hT root ↔ IsGlobalMarkov T (configCondIndep hp) :=
  ⟨fun hTS ↦ by
    obtain ⟨K, hK, rfl⟩ := (isTreeStructured_iff_hasBayesianFactorization hp T hT root).mp hTS
    have hGM := (hasNonnegCliqueFactorization_moralGraph_bayesianJointDist
      (rootedTreeDigraph T hT root) hK).isGlobalMarkov hp
    rwa [moralGraph_rootedTreeDigraph T hT root] at hGM,
  isTreeStructured_of_isGlobalMarkov hp hT root⟩

/-- **Conditional independence characterization (directed local Markov)**: `p` is tree-structured
on `(T, root)` if and only if each variable `X_v` is conditionally independent of its
non-descendants given its parent `hT.treeParent root v` (or `∅` at `root`). -/
theorem isTreeStructured_iff_isDirectedLocalMarkov {d : ℕ} {α : Type*} [Fintype α]
    {p : (Fin d → α) → ℝ} (hp : IsProbDist p) (T : SimpleGraph (Fin d)) (hT : T.IsTree)
    (root : Fin d) :
    IsTreeStructured p T hT root ↔
      IsDirectedLocalMarkov (rootedTreeDigraph T hT root) (configCondIndep hp) :=
  (isTreeStructured_iff_hasBayesianFactorization hp T hT root).trans
    (hasBayesianFactorization_iff_isDirectedLocalMarkov hp (isAcyclic_rootedTreeDigraph T hT root))

/-- Root-choice invariance: for any distribution `p`, `IsTreeStructured p T hT root` is independent
of the choice of `root : Fin d`. -/
theorem isTreeStructured_root_comm {d : ℕ} {α : Type*} [Fintype α] {p : (Fin d → α) → ℝ}
    (T : SimpleGraph (Fin d)) (hT : T.IsTree) (root₁ root₂ : Fin d) :
    IsTreeStructured p T hT root₁ ↔ IsTreeStructured p T hT root₂ := by
  by_cases hp : IsProbDist p
  · exact (isTreeStructured_iff_isGlobalMarkov hp T hT root₁).trans
      (isTreeStructured_iff_isGlobalMarkov hp T hT root₂).symm
  · simp only [isTreeStructured_iff, hp, false_and]

/-- Six-way equivalence for strictly positive distributions on a tree `T`: tree-structuredness,
equality with `treeProjection T p`, global/local/pairwise undirected Markov properties, and positive
clique factorization over `T`. -/
theorem tfae_isTreeStructured_of_pos {d : ℕ} {α : Type*} [Fintype α] {p : (Fin d → α) → ℝ}
    (hp : IsProbDist p) (hpos : ∀ x : Fin d → α, 0 < p x) (T : SimpleGraph (Fin d))
    (hT : T.IsTree) (root : Fin d) :
    List.TFAE [IsTreeStructured p T hT root, p = treeProjection T p,
      IsGlobalMarkov T (configCondIndep hp), IsLocalMarkov T (configCondIndep hp),
      IsPairwiseMarkov T (configCondIndep hp), HasPosCliqueFactorization T p] := by
  have h12 := isTreeStructured_iff_treeProjection hp hpos T hT root
  have h13 := isTreeStructured_iff_isGlobalMarkov hp T hT root
  have hHC := tfae_hammersley_clifford T hp hpos
  tfae_have 1 → 2 := h12.mp; tfae_have 2 → 3 := fun h ↦ h13.mp (h12.mpr h)
  tfae_have 3 → 4 := (hHC.out 2 3).mp; tfae_have 4 → 5 := (hHC.out 3 4).mp
  tfae_have 5 → 6 := (hHC.out 4 1).mp; tfae_have 6 → 3 := (hHC.out 1 2).mp
  tfae_have 3 → 1 := h13.mpr; tfae_finish

/-- Graph vertex separation soundness for tree-structured distributions. -/
theorem IsTreeStructured.condIndep_of_separates {d : ℕ} {α : Type*} [Fintype α]
    {p : (Fin d → α) → ℝ} {T : SimpleGraph (Fin d)} {hT : T.IsTree} {root : Fin d}
    (hTS : IsTreeStructured p T hT root) {A B C : Set (Fin d)} (hsep : T.SetSeparates A B C) :
    configCondIndep hTS.1 A B C :=
  (isGlobalMarkov_configCondIndep_iff_forall_separates hTS.1 T).mp
    ((isTreeStructured_iff_isGlobalMarkov hTS.1 T hT root).mp hTS) hsep

private lemma sum_indicator_eq_cylinderMarginal {d : ℕ} {α : Type*} [Fintype α]
    (p : (Fin d → α) → ℝ) (E : Set (Fin d → α)) (S : Set (Fin d)) (x₀ : Fin d → α)
    (hiff : ∀ y : Fin d → α, y ∈ E ↔ ∀ v ∈ S, y v = x₀ v) :
    (∑ y : Fin d → α, E.indicator p y) = cylinderMarginal p S x₀ := by
  classical
  rw [cylinderMarginal_eq_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : ∀ v ∈ S, y v = x₀ v
  · rw [Set.indicator_of_mem ((hiff y).mpr hy), ite_eq_left hy]
  · rw [Set.indicator_of_notMem (mt (hiff y).mp hy), ite_eq_right hy]

private lemma sum_inter3_indicator_eq_zero {d : ℕ} {α : Type*} [Fintype α]
    (p : (Fin d → α) → ℝ) (f g h : (Fin d → α) → α) {a b c : α}
    (hne : ∀ y : Fin d → α, ¬ (f y = a ∧ g y = b ∧ h y = c)) :
    (∑ y : Fin d → α, (f ⁻¹' {a} ∩ (g ⁻¹' {b} ∩ h ⁻¹' {c})).indicator p y) = 0 :=
  Finset.sum_eq_zero fun y _ ↦
    Set.indicator_of_notMem (by rintro ⟨h1, h2, h3⟩; exact hne y ⟨h1, h2, h3⟩) p

private lemma sum_inter2_indicator_eq_zero {d : ℕ} {α : Type*} [Fintype α]
    (p : (Fin d → α) → ℝ) (f g : (Fin d → α) → α) {a b : α}
    (hne : ∀ y : Fin d → α, ¬ (f y = a ∧ g y = b)) :
    (∑ y : Fin d → α, (f ⁻¹' {a} ∩ g ⁻¹' {b}).indicator p y) = 0 :=
  Finset.sum_eq_zero fun y _ ↦
    Set.indicator_of_notMem (by rintro ⟨h1, h2⟩; exact hne y ⟨h1, h2⟩) p

/-- **Verma–Pearl conditional independence on trees**: if `p` is tree-structured with respect to
`T` and vertex `k` lies on the unique simple path in `T` between `i` and `j`, then
$I(X_i; X_j \mid X_k) = 0$. -/
theorem IsTreeStructured.condMutualInfo_eq_zero_of_mem_uniquePath {d : ℕ} {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : (Fin d → α) → ℝ} {T : SimpleGraph (Fin d)} {hT : T.IsTree} {root : Fin d}
    (hTS : IsTreeStructured p T hT root) {i j k : Fin d}
    (hk : k ∈ (hT.uniquePath i j).support) :
    condMutualInfoRVReal (fun x : Fin d → α ↦ x i) (fun x : Fin d → α ↦ x j)
      (fun x : Fin d → α ↦ x k) hTS.1.toPMF.toMeasure = 0 := by
  classical
  have hsep : T.SetSeparates {i} {j} {k} := fun a ha b hb q ↦ by
    rcases Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb with ⟨rfl, rfl⟩
    exact ⟨k, q.support_toPath_subset_support
      ((hT.uniquePath_eq_of_isPath q.toPath.2) ▸ hk), rfl⟩
  have hmarg := (configCondIndep_iff_cylinderMarginal hTS.1 hsep.disjoint_sdiff).mp
    (hTS.condIndep_of_separates hsep)
  rw [condMutualInfoRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  intro a b c
  simp only [hTS.1.measureReal_toMeasure_toPMF_eq_sum]
  by_cases hvalid : (i = k → a = c) ∧ (j = k → b = c)
  · have hik_of_eq : i = j → i = k := fun hij ↦ by
      subst hij; rcases @hsep i rfl i rfl Walk.nil with ⟨w, hw, rfl⟩; simpa [eq_comm] using hw
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin d → α, x₀ i = a ∧ x₀ j = b ∧ x₀ k = c := by
      refine ⟨fun v ↦ if v = k then c else if v = i then a else b, ?_, ?_, by simp⟩
      · by_cases hik : i = k <;> simp [hik, hvalid.1]
      · by_cases hjk : j = k
        · simp [hjk, hvalid.2]
        · by_cases hji : j = i
          · exact absurd (hji.trans (hik_of_eq hji.symm)) hjk
          · simp [hjk, hji]
    have hx := hmarg x₀
    rw [show (({i} \ {k} ∪ ({j} \ {k}) ∪ {k} : Set (Fin d))) = {i, j, k} by ext; simp; tauto,
      show (({i} \ {k} ∪ {k} : Set (Fin d))) = {i, k} by ext; simp; tauto,
      show (({j} \ {k} ∪ {k} : Set (Fin d))) = {j, k} by ext; simp; tauto] at hx
    rw [sum_indicator_eq_cylinderMarginal p _ {i, j, k} x₀
        (fun y ↦ by simp [hx₀.1, hx₀.2.1, hx₀.2.2]),
      sum_indicator_eq_cylinderMarginal p _ {k} x₀ (fun y ↦ by simp [hx₀.2.2]),
      sum_indicator_eq_cylinderMarginal p _ {i, k} x₀ (fun y ↦ by simp [hx₀.1, hx₀.2.2]),
      sum_indicator_eq_cylinderMarginal p _ {j, k} x₀ (fun y ↦ by simp [hx₀.2.1, hx₀.2.2])]
    exact hx
  · rw [not_and_or] at hvalid
    rcases hvalid with hik | hjk
    · push Not at hik; obtain ⟨rfl, hac⟩ := hik
      rw [sum_inter3_indicator_eq_zero p (fun x ↦ x i) (fun x ↦ x j) (fun x ↦ x i)
          fun _ ⟨h1, _, h3⟩ ↦ hac (h1.symm.trans h3),
        sum_inter2_indicator_eq_zero p (fun x ↦ x i) (fun x ↦ x i)
          fun _ ⟨h1, h2⟩ ↦ hac (h1.symm.trans h2)]; ring
    · push Not at hjk; obtain ⟨rfl, hbc⟩ := hjk
      rw [sum_inter3_indicator_eq_zero p (fun x ↦ x i) (fun x ↦ x j) (fun x ↦ x j)
          fun _ ⟨_, h2, h3⟩ ↦ hbc (h2.symm.trans h3),
        sum_inter2_indicator_eq_zero p (fun x ↦ x j) (fun x ↦ x j)
          fun _ ⟨h1, h2⟩ ↦ hbc (h1.symm.trans h2)]; ring

private lemma nodeMarginal_pos' {d : ℕ} {α : Type*} [Fintype α]
    {p : (Fin d → α) → ℝ} (hpos : ∀ x, 0 < p x) (v : Fin d) (a : α) :
    0 < nodeMarginal p v a := by
  classical
  rw [nodeMarginal_apply]
  exact Finset.sum_pos' (fun x _ ↦ by split_ifs; exacts [(hpos x).le, le_rfl])
    ⟨fun _ ↦ a, Finset.mem_univ _, by simp [hpos]⟩

/-- Bridge identifying the coordinate mutual information
`(mutualInfoRV (fun x ↦ x i) (fun x ↦ x j) hp.toPMF.toMeasure).toReal` with
`edgeMutualInfo p s(i, j)`. -/
theorem toReal_mutualInfoRV_eq_edgeMutualInfo {d : ℕ} {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {p : (Fin d → α) → ℝ}
    (hp : IsProbDist p) (hpos : ∀ x : Fin d → α, 0 < p x) (i j : Fin d) :
    (mutualInfoRV (fun x : Fin d → α ↦ x i) (fun x : Fin d → α ↦ x j)
      hp.toPMF.toMeasure).toReal = edgeMutualInfo p s(i, j) := by
  classical
  let P := hp.toPMF.toMeasure
  have hP_eq : ∀ E : Set (Fin d → α), P.real E = ∑ x : Fin d → α, E.indicator p x :=
    hp.measureReal_toMeasure_toPMF_eq_sum
  have hH_single : ∀ v : Fin d,
      shannonEntropyRVReal (fun x : Fin d → α ↦ x v) P =
        finiteShannonEntropy (nodeMarginal p v) := fun v ↦ by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def, finiteShannonEntropy_eq_sum_negMulLog]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg Real.negMulLog ?_
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton a),
      ← Measure.real, hP_eq, nodeMarginal_apply]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x v = a <;> simp [hx]
  have hH_pair : shannonEntropyRVReal (fun x : Fin d → α ↦ (x i, x j)) P =
      ∑ a : α, ∑ b : α, Real.negMulLog (pairMarginal p i j a b) := by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ congrArg Real.negMulLog ?_
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton (a, b)),
      ← Measure.real, hP_eq, pairMarginal_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have heq : (x ∈ (fun x : Fin d → α ↦ (x i, x j)) ⁻¹' ({(a, b)} : Set (α × α))) ↔
        x i = a ∧ x j = b := by simp [Prod.ext_iff]
    by_cases hx : x i = a ∧ x j = b
    · rw [Set.indicator_of_mem (heq.mpr hx), ite_eq_left hx]
    · rw [Set.indicator_of_notMem (mt heq.mp hx), ite_eq_right hx]
  rw [toReal_mutualInfoRV_eq_add_sub_joint Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable, hH_single i, hH_single j, hH_pair, edgeMutualInfo_mk]
  have hsum_i : finiteShannonEntropy (nodeMarginal p i) =
      ∑ a : α, ∑ b : α, pairMarginal p i j a b * (-Real.log (nodeMarginal p i a)) := by
    rw [finiteShannonEntropy_eq_sum_negMulLog]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [← Finset.sum_mul, sum_pairMarginal_right p i j a, Real.negMulLog]; ring
  have hsum_j : finiteShannonEntropy (nodeMarginal p j) =
      ∑ a : α, ∑ b : α, pairMarginal p i j a b * (-Real.log (nodeMarginal p j b)) := by
    rw [finiteShannonEntropy_eq_sum_negMulLog, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [← Finset.sum_mul, sum_pairMarginal_left p i j b, Real.negMulLog]; ring
  rw [hsum_i, hsum_j, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hni := @nodeMarginal_pos' d α _ p hpos i a
  have hnj := @nodeMarginal_pos' d α _ p hpos j b
  by_cases hpab : pairMarginal p i j a b = 0
  · rw [hpab]; simp
  · rw [Real.negMulLog, Real.log_div hpab (mul_pos hni hnj).ne', Real.log_mul hni.ne' hnj.ne']; ring

private lemma discreteMultiInfo_eq_sum_erase_root {d : ℕ} {α : Type*} [Fintype α]
    {p : (Fin d → α) → ℝ} {T : SimpleGraph (Fin d)} {hT : T.IsTree}
    {root : Fin d} (hTS : IsTreeStructured p T hT root) (hpos : ∀ x : Fin d → α, 0 < p x) :
    discreteMultiInfo p =
      ∑ v ∈ Finset.univ.erase root, edgeMutualInfo p s(v, hT.treeParent root v) := by
  classical
  have _ : Nonempty α := ⟨hTS.1.nonempty.some root⟩
  have hKL := discreteKLDiv_treeProjection T hpos
  rw [← (isTreeStructured_iff_treeProjection hTS.1 hpos T hT root).mp hTS,
    discreteKLDiv_self] at hKL
  rw [← sum_edgeFinset_eq_sum_erase_root hT root (edgeMutualInfo p)]; linarith

/-- **Chow–Liu entropy decomposition**: for any strictly positive tree-structured distribution `p`
on `(T, root)`,
$H(p) = \sum_{v} H(p_{\{v\}}) - \sum_{v \neq \mathrm{root}} I(X_v; X_{\mathrm{pa}_T(v)})$. -/
theorem IsTreeStructured.shannonEntropy_eq_sum_sub_sum_edgeMutualInfo {d : ℕ} {α : Type*}
    [Fintype α] {p : (Fin d → α) → ℝ} {T : SimpleGraph (Fin d)} {hT : T.IsTree}
    {root : Fin d} (hTS : IsTreeStructured p T hT root) (hpos : ∀ x : Fin d → α, 0 < p x) :
    finiteShannonEntropy p =
      (∑ v : Fin d, finiteShannonEntropy (nodeMarginal p v)) -
        ∑ v ∈ Finset.univ.erase root,
          edgeMutualInfo p s(v, hT.treeParent root v) := by
  classical
  have hnode_pos : ∀ v : Fin d, ∀ a : α, 0 < nodeMarginal p v a :=
    @nodeMarginal_pos' d α _ p hpos
  have h1 : (∑ x : Fin d → α, p x * Real.log (p x / ∏ v : Fin d, nodeMarginal p v (x v))) =
      -finiteShannonEntropy p - ∑ x : Fin d → α, ∑ v : Fin d,
        p x * Real.log (nodeMarginal p v (x v)) := by
    have hpt : ∀ x : Fin d → α, p x * Real.log (p x / ∏ v : Fin d, nodeMarginal p v (x v)) =
        p x * Real.log (p x) - ∑ v : Fin d, p x * Real.log (nodeMarginal p v (x v)) := fun x ↦ by
      rw [Real.log_div (hpos x).ne' (Finset.prod_pos fun v _ ↦ hnode_pos v (x v)).ne',
        Real.log_prod (s := Finset.univ) fun v _ ↦ (hnode_pos v (x v)).ne',
        mul_sub, Finset.mul_sum]
    simp_rw [hpt, Finset.sum_sub_distrib, finiteShannonEntropy_eq_sum_negMulLog,
      ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.negMulLog]; ring
  have h2 : ∀ v : Fin d, (∑ x : Fin d → α, p x * Real.log (nodeMarginal p v (x v))) =
      -finiteShannonEntropy (nodeMarginal p v) := fun v ↦ by
    rw [finiteShannonEntropy_eq_sum_negMulLog, ← Finset.sum_neg_distrib]
    have hpt : ∀ x : Fin d → α, p x * Real.log (nodeMarginal p v (x v)) =
        ∑ a : α, (if x v = a then p x else 0) * Real.log (nodeMarginal p v a) := fun x ↦ by
      rw [Finset.sum_eq_single (x v) (fun b _ hb ↦ by rw [ite_eq_right hb.symm, zero_mul])
        (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
    simp_rw [hpt]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [← Finset.sum_mul, ← nodeMarginal_apply, Real.negMulLog]; ring
  have h3 := discreteMultiInfo_eq_sum_erase_root hTS hpos
  rw [discreteMultiInfo_def, h1, Finset.sum_comm] at h3
  simp_rw [h2, Finset.sum_neg_distrib] at h3; linarith

/-- Optimality of the underlying tree in Chow–Liu's identity: for any other tree `T'` on `Fin d`,
the total edge mutual information of `T'` is at most that of `T`. -/
theorem IsTreeStructured.sum_edgeMutualInfo_le {d : ℕ} {α : Type*} [Fintype α]
    {p : (Fin d → α) → ℝ} {T : SimpleGraph (Fin d)} {hT : T.IsTree} {root : Fin d}
    (hTS : IsTreeStructured p T hT root) (hpos : ∀ x : Fin d → α, 0 < p x)
    (T' : SimpleGraph (Fin d)) [DecidableRel T'.Adj] (hT' : T'.IsTree) :
    (∑ e ∈ T'.edgeFinset, edgeMutualInfo p e) ≤
      ∑ v ∈ Finset.univ.erase root, edgeMutualInfo p s(v, hT.treeParent root v) := by
  classical
  have _ : Nonempty α := ⟨hTS.1.nonempty.some root⟩
  exact (sum_edgeMutualInfo_le_discreteMultiInfo hT' hTS.1 hpos).trans_eq
    (discreteMultiInfo_eq_sum_erase_root hTS hpos)

/-- A simple graph `T : SimpleGraph (Fin d)` is a chain graph (path graph) if it is a tree in
which every vertex has degree at most `2`. -/
def IsChainGraph {d : ℕ} (T : SimpleGraph (Fin d)) : Prop :=
  T.IsTree ∧ ∀ v : Fin d, (T.neighborSet v).ncard ≤ 2

/-- Definitional unfolding of `IsChainGraph`. -/
lemma isChainGraph_def {d : ℕ} (T : SimpleGraph (Fin d)) :
    IsChainGraph T = (T.IsTree ∧ ∀ v : Fin d, (T.neighborSet v).ncard ≤ 2) := rfl

/-- Characterization of `IsChainGraph`. -/
@[simp, grind =]
lemma isChainGraph_iff {d : ℕ} {T : SimpleGraph (Fin d)} :
    IsChainGraph T ↔ T.IsTree ∧ ∀ v : Fin d, (T.neighborSet v).ncard ≤ 2 := Iff.rfl

/-- Every chain graph is a tree (`T.IsTree`). -/
theorem IsChainGraph.isTree {d : ℕ} {T : SimpleGraph (Fin d)} (h : IsChainGraph T) : T.IsTree := h.1

/-- Equivalence between `IsChainGraph T` and `T.IsTree ∧ ∀ v, T.degree v ≤ 2` given
`[DecidableRel T.Adj]`. -/
theorem isChainGraph_iff_degree_le_two {d : ℕ} (T : SimpleGraph (Fin d)) [DecidableRel T.Adj] :
    IsChainGraph T ↔ T.IsTree ∧ ∀ v : Fin d, T.degree v ≤ 2 := by
  simp [isChainGraph_iff, SimpleGraph.ncard_neighborSet]

/-- The canonical path graph `SimpleGraph.pathGraph d` is a tree whenever `d ≠ 0`. -/
theorem isTree_pathGraph (d : ℕ) [NeZero d] : (SimpleGraph.pathGraph d).IsTree :=
  ⟨connected_pathGraph.mpr (NeZero.ne d), isAcyclic_hasse_of_linearOrder (Fin d)⟩

private lemma degree_pathGraph_le_two (d : ℕ) (v : Fin d) :
    (SimpleGraph.pathGraph d).degree v ≤ 2 := by
  have hd : 0 < d := Fin.pos v
  refine (Finset.card_le_card (s := (SimpleGraph.pathGraph d).neighborFinset v)
    (t := {⟨v.1 - 1, by omega⟩, ⟨min (v.1 + 1) (d - 1), by omega⟩}) fun w hw ↦ ?_).trans
    ((Finset.card_insert_le _ _).trans (by simp))
  rw [mem_neighborFinset, pathGraph_adj] at hw
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  rcases hw with h | h <;> have hwd := w.isLt <;> omega

/-- Every canonical path graph `SimpleGraph.pathGraph d` (`d ≠ 0`) is a chain graph. -/
theorem isChainGraph_pathGraph (d : ℕ) [NeZero d] : IsChainGraph (SimpleGraph.pathGraph d) :=
  (isChainGraph_iff_degree_le_two _).mpr ⟨isTree_pathGraph d, degree_pathGraph_le_two d⟩

/-- Path-isomorphism characterization: `IsChainGraph T` holds if and only if `Nonempty (Fin d)` and
`T` is isomorphic to `SimpleGraph.pathGraph d`. -/
theorem isChainGraph_iff_nonempty_iso_pathGraph {d : ℕ} (T : SimpleGraph (Fin d)) :
    IsChainGraph T ↔ Nonempty (Fin d) ∧ Nonempty (T ≃g SimpleGraph.pathGraph d) := by
  classical
  constructor
  · intro hT
    obtain ⟨e⟩ := hT.1.nonempty_iso_pathGraph_of_degree_le_two
      ((isChainGraph_iff_degree_le_two T).mp hT).2
    exact ⟨hT.1.connected.nonempty, ⟨e.trans
      { toEquiv := finCongr (Fintype.card_fin d), map_rel_iff' := by simp [pathGraph_adj] }⟩⟩
  · rintro ⟨⟨v₀⟩, ⟨e⟩⟩
    have _ : NeZero d := ⟨Nat.ne_of_gt (Fin.pos v₀)⟩
    have hpath := isChainGraph_pathGraph d; rw [isChainGraph_iff_degree_le_two]
    refine ⟨⟨⟨fun u v ↦ ⟨(hpath.1.connected (e u) (e v)).some.map e.symm.toHom |>.copy
        (e.symm_apply_apply u) (e.symm_apply_apply v)⟩⟩,
      hpath.1.isAcyclic.comap e.toHom e.injective⟩, fun v ↦ ?_⟩
    rw [← card_neighborFinset_eq_degree, ← Fintype.card_coe]
    exact (Fintype.card_le_of_injective
      (fun w : T.neighborFinset v ↦ (⟨e w.1, (mem_neighborFinset _ _ _).mpr
        (e.map_adj_iff.mpr ((mem_neighborFinset _ _ _).mp w.2))⟩ :
          (SimpleGraph.pathGraph d).neighborFinset (e v)))
      (fun _ _ h ↦ Subtype.ext (e.injective (Subtype.ext_iff.mp h)))).trans
      (by simp only [Fintype.card_coe, card_neighborFinset_eq_degree]
          exact degree_pathGraph_le_two d (e v))

/-- A simple graph `T : SimpleGraph (Fin d)` is a star graph centered at `center : Fin d` if
`u` and `v` are adjacent in `T` if and only if one is `center` and the other is distinct from
`center`. -/
def IsStarGraph {d : ℕ} (T : SimpleGraph (Fin d)) (center : Fin d) : Prop :=
  ∀ u v : Fin d, T.Adj u v ↔ (u = center ∧ v ≠ center) ∨ (v = center ∧ u ≠ center)

/-- Definitional unfolding of `IsStarGraph`. -/
lemma isStarGraph_def {d : ℕ} (T : SimpleGraph (Fin d)) (center : Fin d) : IsStarGraph T center =
    (∀ u v : Fin d, T.Adj u v ↔ (u = center ∧ v ≠ center) ∨ (v = center ∧ u ≠ center)) := rfl

/-- Adjacency characterization of `IsStarGraph`. -/
@[simp, grind =]
lemma isStarGraph_iff {d : ℕ} {T : SimpleGraph (Fin d)} {center : Fin d} : IsStarGraph T center ↔
    ∀ u v : Fin d, T.Adj u v ↔ (u = center ∧ v ≠ center) ∨ (v = center ∧ u ≠ center) := Iff.rfl

/-- Equivalence between `IsStarGraph T center` and `T = SimpleGraph.starGraph center`. -/
theorem isStarGraph_iff_eq_starGraph {d : ℕ} (T : SimpleGraph (Fin d)) (center : Fin d) :
    IsStarGraph T center ↔ T = SimpleGraph.starGraph center := by
  simp only [isStarGraph_iff, SimpleGraph.ext_iff, funext_iff, eq_iff_iff,
    SimpleGraph.starGraph_adj]
  refine forall₂_congr fun u v ↦ iff_congr Iff.rfl ?_
  by_cases hu : u = center <;> by_cases hv : v = center
  · simp only [hu, hv, ne_eq, not_true_eq_false, and_false, and_true, or_self]
  · simp only [hu, hv, ne_eq, not_false_eq_true, and_true, false_and, or_false]
    exact (iff_true_intro (ne_comm.mp hv)).symm
  · simp only [hu, hv, ne_eq, not_false_eq_true, and_true, false_and, false_or]
  · simp only [hu, hv, ne_eq, not_false_eq_true, and_false, false_and, or_self]

/-- Every star graph is a tree (`T.IsTree`). -/
theorem IsStarGraph.isTree {d : ℕ} {T : SimpleGraph (Fin d)} {center : Fin d}
    (h : IsStarGraph T center) : T.IsTree :=
  (isStarGraph_iff_eq_starGraph T center).mp h ▸ SimpleGraph.isTree_starGraph center

/-- Mathlib's `SimpleGraph.starGraph center` satisfies `IsStarGraph`. -/
theorem isStarGraph_starGraph {d : ℕ} (center : Fin d) :
    IsStarGraph (SimpleGraph.starGraph center) center :=
  (isStarGraph_iff_eq_starGraph _ center).mpr rfl

/-! ### 4. Concrete Non-Vacuity Witnesses and Separation Examples -/

/-- Symmetric three-variable binary Markov chain $X_0 \to X_1 \to X_2$ on `Fin 3 → Bool` with
uniform initial bit and step persistence probability $3 / 4$. -/
def markovChainBoolThree (x : Fin 3 → Bool) : ℝ :=
  (1 / 2 : ℝ) * (if x 0 = x 1 then 3 / 4 else 1 / 4) * (if x 1 = x 2 then 3 / 4 else 1 / 4)

/-- Pointwise evaluation of `markovChainBoolThree`. -/
@[simp, grind =]
lemma markovChainBoolThree_apply (x : Fin 3 → Bool) : markovChainBoolThree x =
    (1 / 2 : ℝ) * (if x 0 = x 1 then 3 / 4 else 1 / 4) * (if x 1 = x 2 then 3 / 4 else 1 / 4) := rfl

private lemma cylinderMarginal_markovChainBoolThree (S : Set (Fin 3)) [DecidablePred (· ∈ S)]
    (x : Fin 3 → Bool) : cylinderMarginal markovChainBoolThree S x =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        if ((0 : Fin 3) ∈ S → a = x 0) ∧ ((1 : Fin 3) ∈ S → b = x 1) ∧
            ((2 : Fin 3) ∈ S → c = x 2)
        then (1 / 2 : ℝ) * (if a = b then 3 / 4 else 1 / 4) * (if b = c then 3 / 4 else 1 / 4)
        else 0 := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    ⟨fun t i ↦ match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2, fun y ↦ (y 0, y 1, y 2),
      fun ⟨_, _, _⟩ ↦ rfl, fun y ↦ by funext i; fin_cases i <;> rfl⟩
  rw [cylinderMarginal_eq_sum, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ (Fintype.sum_prod_type _).trans <|
    Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
      ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
  simp [Fin.forall_fin_succ, e]

/-- `markovChainBoolThree` is strictly positive everywhere on `Fin 3 → Bool`. -/
theorem markovChainBoolThree_pos (x : Fin 3 → Bool) : 0 < markovChainBoolThree x := by
  rw [markovChainBoolThree_apply]; split_ifs <;> norm_num

/-- `markovChainBoolThree` is a valid probability distribution on `Fin 3 → Bool`. -/
theorem isProbDist_markovChainBoolThree : IsProbDist markovChainBoolThree := by
  have h1 := cylinderMarginal_markovChainBoolThree ∅ (fun _ ↦ true)
  rw [cylinderMarginal_empty] at h1
  simp only [Fintype.sum_bool, Set.mem_empty_iff_false, IsEmpty.forall_iff,
    and_self, ite_true] at h1
  exact isProbDist_iff.mpr ⟨fun x ↦ (markovChainBoolThree_pos x).le, h1.trans (by norm_num)⟩

/-- `SimpleGraph.pathGraph 3` is both a chain graph and a star graph centered at `1`. -/
theorem isChainGraph_and_isStarGraph_pathGraph_three :
    IsChainGraph (SimpleGraph.pathGraph 3) ∧ IsStarGraph (SimpleGraph.pathGraph 3) (1 : Fin 3) :=
  ⟨isChainGraph_pathGraph 3,
    fun u v ↦ by rw [pathGraph_adj]; fin_cases u <;> fin_cases v <;> decide⟩

/-- Positive non-degenerate witness on `Fin 3 → Bool`: `markovChainBoolThree` is tree-structured
on `pathGraph 3` rooted at `0` (and equals `treeProjection (pathGraph 3) markovChainBoolThree`). -/
theorem isTreeStructured_markovChainBoolThree :
    IsTreeStructured markovChainBoolThree (SimpleGraph.pathGraph 3) (isTree_pathGraph 3) 0 ∧
      markovChainBoolThree = treeProjection (SimpleGraph.pathGraph 3) markovChainBoolThree := by
  have hTS : IsTreeStructured markovChainBoolThree _ (isTree_pathGraph 3) 0 := by
    have hPM : IsPairwiseMarkov (SimpleGraph.pathGraph 3)
        (configCondIndep isProbDist_markovChainBoolThree) := by
      rw [isPairwiseMarkov_iff]; intro u v huv hnadj
      have hpair02 : (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
        fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]
      have hCI02 : configCondIndep isProbDist_markovChainBoolThree {0} {2} {1} := by
        rw [configCondIndep_iff_cylinderMarginal_of_disjoint
          isProbDist_markovChainBoolThree (by simp)]
        intro x
        rw [show (({0} ∪ {2} ∪ {1} : Set (Fin 3))) = Set.univ by ext i; revert i; decide,
          show (({0} ∪ {1} : Set (Fin 3))) = {0, 1} by ext i; revert i; decide,
          show (({2} ∪ {1} : Set (Fin 3))) = {1, 2} by ext i; revert i; decide,
          cylinderMarginal_univ]
        simp only [cylinderMarginal_markovChainBoolThree, Fintype.sum_bool, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        rcases h0 : x 0 with _ | _ <;> rcases h1 : x 1 with _ | _ <;>
          rcases h2 : x 2 with _ | _ <;> simp [h0, h1, h2] <;> norm_num
      rcases hpair02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [show (Set.univ \ {0, 2} : Set (Fin 3)) = {1} by ext i; revert i; decide]; exact hCI02
      · rw [show (Set.univ \ {2, 0} : Set (Fin 3)) = {1} by ext i; revert i; decide]
        exact (isSemiGraphoid_configCondIndep isProbDist_markovChainBoolThree).symm hCI02
    rw [isTreeStructured_iff_isGlobalMarkov isProbDist_markovChainBoolThree _ _ 0]
    exact ((tfae_hammersley_clifford (SimpleGraph.pathGraph 3) isProbDist_markovChainBoolThree
      markovChainBoolThree_pos).out 2 4).mpr hPM
  exact ⟨hTS, (isTreeStructured_iff_treeProjection isProbDist_markovChainBoolThree
    markovChainBoolThree_pos (SimpleGraph.pathGraph 3) (isTree_pathGraph 3) 0).mp hTS⟩

/-- Verma–Pearl conditional independence witness on `Fin 3 → Bool`: for `markovChainBoolThree`,
`1` lies on the unique path between `0` and `2`, so $I(X_0; X_2 \mid X_1) = 0$. -/
theorem condMutualInfo_markovChainBoolThree_eq_zero :
    condMutualInfoRVReal (fun x : Fin 3 → Bool ↦ x 0) (fun x : Fin 3 → Bool ↦ x 2)
      (fun x : Fin 3 → Bool ↦ x 1) isProbDist_markovChainBoolThree.toPMF.toMeasure = 0 := by
  refine isTreeStructured_markovChainBoolThree.1.condMutualInfo_eq_zero_of_mem_uniquePath ?_
  let q : (SimpleGraph.pathGraph 3).Walk 0 2 := .cons (v := 1) (by decide) (.cons (by decide) .nil)
  rw [← (isTree_pathGraph 3).uniquePath_eq_of_isPath (p := q) (Walk.IsPath.mk' (by simp [q]))]
  simp [q]

private lemma not_condIndep_markovChainBoolThree {A B C AC BC : Set (Fin 3)}
    (hdisj : Disjoint A B) (hU : A ∪ B ∪ C = Set.univ) (hAC : A ∪ C = AC) (hBC : B ∪ C = BC)
    (hne : markovChainBoolThree (fun _ ↦ true) *
        cylinderMarginal markovChainBoolThree C (fun _ ↦ true) ≠
      cylinderMarginal markovChainBoolThree AC (fun _ ↦ true) *
        cylinderMarginal markovChainBoolThree BC (fun _ ↦ true)) :
    ¬ configCondIndep isProbDist_markovChainBoolThree A B C := fun h ↦ by
  classical
  have hm := (configCondIndep_iff_cylinderMarginal_of_disjoint
    isProbDist_markovChainBoolThree hdisj).mp h (fun _ ↦ true)
  rw [hU, hAC, hBC, cylinderMarginal_univ] at hm; exact hne hm

/-- Erratum witness on `Fin 3 → Bool`: `markovChainBoolThree` is tree-structured on `pathGraph 3`
rooted at `0`, yet fails $\Pr[X_0 \mid X_1, X_2] = \Pr[X_0]$ and
$\Pr[X_1 \mid X_0, X_2] = \Pr[X_1 \mid X_0]$. -/
theorem erratum_witness_markovChainBoolThree :
    ¬ configCondIndep isProbDist_markovChainBoolThree {0} {1, 2} ∅ ∧
      ¬ configCondIndep isProbDist_markovChainBoolThree {1} {2} {0} := by
  refine ⟨not_condIndep_markovChainBoolThree (AC := {0}) (BC := {1, 2}) (by simp)
      (by ext i; revert i; decide) (by simp) (by simp) ?_,
    not_condIndep_markovChainBoolThree (AC := {0, 1}) (BC := {0, 2}) (by simp)
      (by ext i; revert i; decide) (by ext i; revert i; decide) (by ext i; revert i; decide) ?_⟩ <;>
    · simp only [cylinderMarginal_markovChainBoolThree, markovChainBoolThree_apply,
        Fintype.sum_bool, Set.mem_insert_iff, Set.mem_singleton_iff]; norm_num

/-- Negative witness on `Fin 3 → Bool`: Bernstein's noisy XOR distribution
`noisyXorTripleDist (1 / 2)` is strictly positive and valid, yet is not tree-structured on
`pathGraph 3`. -/
theorem not_isTreeStructured_noisyXorTripleDist :
    ¬ IsTreeStructured (noisyXorTripleDist (1 / 2)) (SimpleGraph.pathGraph 3)
      (isTree_pathGraph 3) 0 := by
  intro hTS; have hp := isProbDist_noisyXorTripleDist (ε := 1 / 2) (by norm_num)
  have hPM : IsPairwiseMarkov (SimpleGraph.pathGraph 3) (configCondIndep hp) :=
    ((tfae_isTreeStructured_of_pos hp (noisyXorTripleDist_pos (ε := 1 / 2) (by norm_num))
      (SimpleGraph.pathGraph 3) (isTree_pathGraph 3) 0).out 1 5).mp hTS
  have h02 := hPM (by decide : (0 : Fin 3) ≠ 2) (by decide)
  rw [show (Set.univ \ {0, 2} : Set (Fin 3)) = {1} by ext i; revert i; decide] at h02
  have hm := (configCondIndep_iff_cylinderMarginal_of_disjoint hp (by simp)).mp h02 (fun _ ↦ false)
  rw [show (({0} ∪ {2} ∪ {1} : Set (Fin 3))) = Set.univ by ext i; revert i; decide,
    show (({0} ∪ {1} : Set (Fin 3))) = {0, 1} by ext i; revert i; decide,
    show (({2} ∪ {1} : Set (Fin 3))) = {1, 2} by ext i; revert i; decide, cylinderMarginal_univ]
    at hm
  simp only [cylinderMarginal_fin_three_set, Fintype.sum_bool, Set.mem_insert_iff,
    Set.mem_singleton_iff, noisyXorTripleDist_apply, boolParitySign_apply] at hm; norm_num at hm

/-- Separation of chain graphs and star graphs on `Fin 4`: `pathGraph 4` is a chain graph with no
star center, whereas `starGraph (0 : Fin 4)` is a star graph that is not a chain graph. -/
theorem exists_fin_four_chain_not_star_and_star_not_chain :
    (IsChainGraph (SimpleGraph.pathGraph 4) ∧
        ∀ c : Fin 4, ¬ IsStarGraph (SimpleGraph.pathGraph 4) c) ∧
      (IsStarGraph (SimpleGraph.starGraph (0 : Fin 4)) 0 ∧
        ¬ IsChainGraph (SimpleGraph.starGraph (0 : Fin 4))) := by
  refine ⟨⟨isChainGraph_pathGraph 4, fun c hc ↦ ?_⟩, ⟨isStarGraph_starGraph 0, fun hch ↦ ?_⟩⟩
  · fin_cases c <;> first | exact absurd ((hc 0 1).mp (by decide)) (by decide)
                          | exact absurd ((hc 2 3).mp (by decide)) (by decide)
  · have hdeg := ((isChainGraph_iff_degree_le_two (SimpleGraph.starGraph (0 : Fin 4))).mp hch).2 0
    rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin] at hdeg; omega

end TreeChainStarDistributions
end Papers.arxiv_2305_07751
end
