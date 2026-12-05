module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Li, Tianjiao Feng, Xiudeng Zheng,
   Sabin Lessard, Yi Tao, "Noise-induced stochastic Nash equilibrium", arXiv:2310.16501 (v1),
   https://arxiv.org/abs/2310.16501v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16501.WeakEquilibrium

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stochastic Nash Equilibrium: Strong Equilibria and Best-Reply Continuity

Analysis of Case 2 in `arXiv:2310.16501v1`: characterization of strong stochastic Nash equilibria
(strong SNE) via the first-order condition on $F(v, v) = \partial Q(u, v)/\partial u|_{u=v}$
(Eq. (8), (A18)), equivalence of SNE, SES, and strong SNE under strict concavity, and definition,
variational characterization, and continuity of the unique best-reply function $\phi(v)$ away
from a weak SNE.

## Main declarations

- `isStrongSNE_iff_dQdu_cond`: first-order characterization (Eq. 8, Eq. A18) of a strong SNE $x^*$
  when $\mathbb{P}((\mathbf{A}\mathbf{x}^*)_1 = (\mathbf{A}\mathbf{x}^*)_2) < 1$.
- `isSNE_iff_isStrongSNE_of_prob_lt_one`, `isSES_iff_isStrongSNE_of_prob_lt_one`: in Case 2
  ($\mathbb{P}((\mathbf{A}\mathbf{v})_1 = (\mathbf{A}\mathbf{v})_2) < 1$), SNE, SES, and strong
  SNE coincide (lines 512–531).
- `bestReplyPhi`: unique maximizer $\phi(v) \in [0, 1]$ of $u \mapsto Q(u, v)$ (Eq. A16).
- `bestReplyPhi_isMaxOn`, `bestReplyPhi_eq_iff`, `bestReplyPhi_eq_zero_iff`,
  `bestReplyPhi_eq_one_iff`, `bestReplyPhi_fixed_iff_isStrongSNE`: variational
  characterization of $\phi(v)$ and fixed points $\phi(v^*) = v^*$.
- `continuousOn_bestReplyPhi_of_ne`: continuity of $\phi$ on any subinterval of $[0, 1]$
  avoiding weak SNE.

## Source correspondence

- `Li_etal_Stochastic_Nash_arXiv.tex`, `arXiv:2310.16501v1`:
  - Eq. (8), lines 213–224: strong SNE characterization.
  - Case 2, lines 499–560: $\phi(v)$ (Eq. A16), Eq. (A17)–(A18), fixed-point equivalence
    $v = \phi(v)$, and continuity of $\phi$ on $[0, 1]$ or $[0, \hat{v}) \cup (\hat{v}, 1]$.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the monotonicity slip in
lines 578–581 and 640–642 (handled in `BifurcationExistence.lean`).
-/

public section

namespace Papers.arxiv_2310_16501

open MeasureTheory

section StrongEquilibriumCharacterization

variable {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
  {A : Ω → PayoffMatrix2} {lo hi : ℝ}

private lemma continuousOn_expectedLogPayoff_left (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun u ↦ expectedLogPayoff ℙ A u v) (Set.Icc (0 : ℝ) 1) := by
  intro u hu
  exact (hasDerivAt_expectedLogPayoff_left ℙ hAm hAb hu hv).continuousAt.continuousWithinAt

private lemma exists_deriv_eq_slope_left (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {v x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hxy : x < y) :
    ∃ c ∈ Set.Ioo x y,
      expectedLogPayoff ℙ A y v - expectedLogPayoff ℙ A x v = (y - x) * dQdu ℙ A c v := by
  have hcont : ContinuousOn (fun u ↦ expectedLogPayoff ℙ A u v) (Set.Icc x y) :=
    (continuousOn_expectedLogPayoff_left ℙ hAm hAb hv).mono (Set.Icc_subset_Icc hx.1 hy.2)
  have hdiff : DifferentiableOn ℝ (fun u ↦ expectedLogPayoff ℙ A u v) (Set.Ioo x y) := by
    intro u hu
    have hu' : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans hx.1 (le_of_lt hu.1), le_trans (le_of_lt hu.2) hy.2⟩
    exact (hasDerivAt_expectedLogPayoff_left ℙ hAm hAb hu' hv).differentiableAt
      |>.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_deriv_eq_slope (fun u ↦ expectedLogPayoff ℙ A u v) hxy hcont hdiff
  have hc' : c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans hx.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hy.2⟩
  rw [(hasDerivAt_expectedLogPayoff_left ℙ hAm hAb hc' hv).deriv] at hslope
  refine ⟨c, hc, ?_⟩
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hxy)
  rw [mul_comm]
  exact (div_eq_iff hyx).mp hslope.symm

lemma expectedLogPayoff_lt_of_dQdu_nonpos_gt (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {u v x : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hprob : ℙ {ω | strategyDiff (A ω) v = 0} < 1)
    (hd : dQdu ℙ A u v ≤ 0) (hux : u < x) :
    expectedLogPayoff ℙ A x v < expectedLogPayoff ℙ A u v := by
  obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope_left ℙ hAm hAb hu hx hv hux
  have hc' : c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans hu.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hx.2⟩
  have hdc : dQdu ℙ A c v < dQdu ℙ A u v := strictAntiOn_dQdu ℙ hAm hAb hv hprob hu hc' hc.1
  have hneg : dQdu ℙ A c v < 0 := lt_of_lt_of_le hdc hd
  nlinarith [sub_pos.mpr hux]

lemma expectedLogPayoff_lt_of_dQdu_nonneg_lt (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {u v x : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hprob : ℙ {ω | strategyDiff (A ω) v = 0} < 1)
    (hd : 0 ≤ dQdu ℙ A u v) (hxu : x < u) :
    expectedLogPayoff ℙ A x v < expectedLogPayoff ℙ A u v := by
  obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope_left ℙ hAm hAb hx hu hv hxu
  have hc' : c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans hx.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hu.2⟩
  have hdc : dQdu ℙ A u v < dQdu ℙ A c v := strictAntiOn_dQdu ℙ hAm hAb hv hprob hc' hu hc.2
  have hpos : 0 < dQdu ℙ A c v := lt_of_le_of_lt hd hdc
  nlinarith [sub_pos.mpr hxu]

lemma isGlobalMax_expectedLogPayoff_iff (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hprob : ℙ {ω | strategyDiff (A ω) v = 0} < 1) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ u →
      expectedLogPayoff ℙ A x v < expectedLogPayoff ℙ A u v) ↔
    ((u = 0 ∧ dQdu ℙ A 0 v ≤ 0) ∨
      (u = 1 ∧ 0 ≤ dQdu ℙ A 1 v) ∨
      (u ∈ Set.Ioo (0 : ℝ) 1 ∧ dQdu ℙ A u v = 0)) := by
  constructor
  · intro hmax
    by_cases hu0 : u = 0
    · refine Or.inl ⟨hu0, ?_⟩
      subst hu0
      by_contra hgt
      push Not at hgt
      have hpos : 0 < dQdu ℙ A 0 v := hgt
      have hderiv := (hasDerivAt_expectedLogPayoff_left ℙ hAm hAb hu hv).tendsto_slope_zero_right
      have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          0 < t ∧ t ≤ 1 ∧ expectedLogPayoff ℙ A 0 v < expectedLogPayoff ℙ A t v := by
        have ht0 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < t :=
          eventually_nhdsWithin_of_forall fun t ht ↦ ht
        have ht1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ≤ 1 := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht
          exact le_of_lt ht
        have hslope := hderiv.eventually (Ioi_mem_nhds hpos)
        filter_upwards [ht0, ht1, hslope] with t ht0' ht1' hs
        rw [zero_add, smul_eq_mul, inv_mul_eq_div, div_pos_iff_of_pos_right ht0'] at hs
        exact ⟨ht0', ht1', by linarith⟩
      obtain ⟨t, ht0, ht1, hqt⟩ := hev.exists
      have hlt := hmax t ⟨le_of_lt ht0, ht1⟩ (ne_of_gt ht0)
      linarith
    · by_cases hu1 : u = 1
      · refine Or.inr (Or.inl ⟨hu1, ?_⟩)
        subst hu1
        by_contra hlt0
        push Not at hlt0
        have hneg : dQdu ℙ A 1 v < 0 := hlt0
        have hderiv := (hasDerivAt_expectedLogPayoff_left ℙ hAm hAb hu hv).tendsto_slope_zero_left
        have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0),
            -1 ≤ t ∧ t < 0 ∧ expectedLogPayoff ℙ A 1 v < expectedLogPayoff ℙ A (1 + t) v := by
          have ht0 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), t < (0 : ℝ) :=
            eventually_nhdsWithin_of_forall fun t ht ↦ ht
          have ht1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), -1 ≤ t := by
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))]
              with t ht
            exact le_of_lt ht
          have hslope := hderiv.eventually (Iio_mem_nhds hneg)
          filter_upwards [ht0, ht1, hslope] with t ht0' ht1' hs
          rw [smul_eq_mul, inv_mul_eq_div, div_lt_iff_of_neg ht0'] at hs
          exact ⟨ht1', ht0', by linarith⟩
        obtain ⟨t, ht1, ht0, hqt⟩ := hev.exists
        have hlt := hmax (1 + t) ⟨by linarith, by linarith⟩ (by linarith)
        linarith
      · have huoo : u ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩
        refine Or.inr (Or.inr ⟨huoo, ?_⟩)
        have hismax : IsLocalMax (fun x ↦ expectedLogPayoff ℙ A x v) u := by
          have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhds u := isOpen_Ioo.mem_nhds huoo
          refine Filter.eventually_of_mem hmem fun x hx ↦ ?_
          by_cases hxu : x = u
          · subst hxu; exact le_rfl
          · exact le_of_lt (hmax x ⟨le_of_lt hx.1, le_of_lt hx.2⟩ hxu)
        have h0 := hismax.hasDerivAt_eq_zero (hasDerivAt_expectedLogPayoff_left ℙ hAm hAb hu hv)
        exact h0
  · intro hcond x hx hne
    rcases hcond with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨huoo, hd⟩
    · have h0x : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hne)
      exact expectedLogPayoff_lt_of_dQdu_nonpos_gt ℙ hAm hAb ⟨le_rfl, zero_le_one⟩ hv hx hprob
        hd h0x
    · have hx1 : x < 1 := lt_of_le_of_ne hx.2 hne
      exact expectedLogPayoff_lt_of_dQdu_nonneg_lt ℙ hAm hAb ⟨zero_le_one, le_rfl⟩ hv hx hprob
        hd hx1
    · rcases lt_or_gt_of_ne hne with hxu | hux
      · exact expectedLogPayoff_lt_of_dQdu_nonneg_lt ℙ hAm hAb hu hv hx hprob (le_of_eq hd.symm)
          hxu
      · exact expectedLogPayoff_lt_of_dQdu_nonpos_gt ℙ hAm hAb hu hv hx hprob (le_of_eq hd) hux

/-- Characterization of a strong SNE (Eq. 8 and Eq. A18): if
$\mathbb{P}((\mathbf{A}\mathbf{x}^*)_1 = (\mathbf{A}\mathbf{x}^*)_2) < 1$ and $x^* \in [0, 1]$,
then $x^*$ is a strong SNE if and only if $F(x^*, x^*) \le 0$ for $x^* = 0$, $F(x^*, x^*) \ge 0$
for $x^* = 1$, and $F(x^*, x^*) = 0$ for $x^* \in (0, 1)$. -/
theorem isStrongSNE_iff_dQdu_cond (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {xStar : ℝ} (hx : xStar ∈ Set.Icc (0 : ℝ) 1)
    (hprob : ℙ {ω | strategyDiff (A ω) xStar = 0} < 1) :
    IsStrongSNE ℙ A xStar ↔
      ((xStar = 0 ∧ dQdu ℙ A 0 xStar ≤ 0) ∨
        (xStar = 1 ∧ 0 ≤ dQdu ℙ A 1 xStar) ∨
        (xStar ∈ Set.Ioo (0 : ℝ) 1 ∧ dQdu ℙ A xStar xStar = 0)) := by
  rw [isStrongSNE_iff_expectedLogPayoff]
  refine ⟨fun h ↦ (isGlobalMax_expectedLogPayoff_iff ℙ hAm hAb hx hx hprob).mp h.2,
    fun h ↦ ⟨hx, (isGlobalMax_expectedLogPayoff_iff ℙ hAm hAb hx hx hprob).mpr h⟩⟩

/-- In Case 2 ($\mathbb{P}((\mathbf{A}\mathbf{v})_1 = (\mathbf{A}\mathbf{v})_2) < 1$),
strict concavity of $u \mapsto Q(u, v)$ implies that $v$ is a SNE if and only if $v$ is a
strong SNE (lines 516–531). -/
theorem isSNE_iff_isStrongSNE_of_prob_lt_one (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hprob : ℙ {ω | strategyDiff (A ω) v = 0} < 1) :
    IsSNE ℙ A v ↔ IsStrongSNE ℙ A v := by
  refine ⟨fun hsne ↦ ?_, fun hstrong ↦ hstrong.isSNE⟩
  rw [isSNE_iff_expectedLogPayoff] at hsne
  rw [isStrongSNE_iff_expectedLogPayoff]
  refine ⟨hv, fun x hx hne ↦ ?_⟩
  by_contra hge
  push Not at hge
  have hconc := strictConcaveOn_expectedLogPayoff ℙ hAm hAb hv hprob
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hab : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hstrict := hconc.2 hx hv hne ha hb hab
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • v ∈ Set.Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1) hx hv ha.le hb.le hab
  have hqmid := hsne.2 _ hmid
  simp only [smul_eq_mul] at hstrict hqmid
  linarith

/-- In Case 2 ($\mathbb{P}((\mathbf{A}\mathbf{v})_1 = (\mathbf{A}\mathbf{v})_2) < 1$),
a strategy $v$ is SES if and only if it is a strong SNE (lines 512–531). -/
theorem isSES_iff_isStrongSNE_of_prob_lt_one (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hprob : ℙ {ω | strategyDiff (A ω) v = 0} < 1) :
    IsSES ℙ A v ↔ IsStrongSNE ℙ A v :=
  ⟨fun hses ↦ (isSNE_iff_isStrongSNE_of_prob_lt_one ℙ hAm hAb hv hprob).mp hses.isSNE,
    fun hstrong ↦ hstrong.isSES⟩

end StrongEquilibriumCharacterization

section BestReplyPhi

/-- Unique best-reply strategy $\phi(v) = \mathrm{argmax}_{u \in [0, 1]} Q(u, v)$ (Eq. A16).
When $u \mapsto Q(u, v)$ is not uniquely maximized (i.e. at a weak SNE), this defaults to
`Classical.epsilon`; all theorems on $\phi(v)$ assume $\mathbb{P}((\mathbf{A}\mathbf{v})_1 =
(\mathbf{A}\mathbf{v})_2) < 1$. -/
noncomputable def bestReplyPhi {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) (v : ℝ) : ℝ :=
  Classical.epsilon fun u ↦ u ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, expectedLogPayoff ℙ A x v ≤ expectedLogPayoff ℙ A u v

variable {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
  {A : Ω → PayoffMatrix2} {lo hi : ℝ}

lemma exists_unique_bestReplyPhi (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hprob : ℙ {ω | strategyDiff (A ω) v = 0} < 1) :
    ∃! u ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ Set.Icc (0 : ℝ) 1, expectedLogPayoff ℙ A x v ≤ expectedLogPayoff ℙ A u v := by
  have hcont : ContinuousOn (fun u ↦ expectedLogPayoff ℙ A u v) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_expectedLogPayoff_left ℙ hAm hAb hv
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) hcont
  refine ⟨u₀, ⟨hu₀, fun x hx ↦ hmax hx⟩, ?_⟩
  rintro u₁ ⟨hu₁, hmax₁⟩
  by_contra hne
  have hconc := strictConcaveOn_expectedLogPayoff ℙ hAm hAb hv hprob
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hab : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hstrict := hconc.2 hu₁ hu₀ hne ha hb hab
  have hmid : (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₀ ∈ Set.Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1) hu₁ hu₀ ha.le hb.le hab
  have hq1 : expectedLogPayoff ℙ A u₁ v ≤ expectedLogPayoff ℙ A u₀ v := hmax hu₁
  have hq2 := hmax₁ u₀ hu₀
  have hqmid : expectedLogPayoff ℙ A ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₀) v ≤
      expectedLogPayoff ℙ A u₀ v := hmax hmid
  simp only [smul_eq_mul] at hstrict hqmid
  linarith

lemma bestReplyPhi_mem_Icc (hAm : MeasurablePayoff A) (hAb : IsUniformlyBoundedPos A lo hi)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hprob : ℙ {ω | strategyDiff (A ω) v = 0} < 1) :
    bestReplyPhi ℙ A v ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨u, hu, _⟩ := exists_unique_bestReplyPhi ℙ hAm hAb hv hprob
  let P : ℝ → Prop := fun x ↦ x ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ y ∈ Set.Icc (0 : ℝ) 1, expectedLogPayoff ℙ A y v ≤ expectedLogPayoff ℙ A x v
  exact (Classical.epsilon_spec (p := P) ⟨u, hu⟩).1

lemma bestReplyPhi_isMaxOn (hAm : MeasurablePayoff A) (hAb : IsUniformlyBoundedPos A lo hi)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hprob : ℙ {ω | strategyDiff (A ω) v = 0} < 1) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      expectedLogPayoff ℙ A x v ≤ expectedLogPayoff ℙ A (bestReplyPhi ℙ A v) v := by
  obtain ⟨u, hu, _⟩ := exists_unique_bestReplyPhi ℙ hAm hAb hv hprob
  let P : ℝ → Prop := fun x ↦ x ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ y ∈ Set.Icc (0 : ℝ) 1, expectedLogPayoff ℙ A y v ≤ expectedLogPayoff ℙ A x v
  exact (Classical.epsilon_spec (p := P) ⟨u, hu⟩).2

lemma bestReplyPhi_eq_iff (hAm : MeasurablePayoff A) (hAb : IsUniformlyBoundedPos A lo hi)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hprob : ℙ {ω | strategyDiff (A ω) v = 0} < 1) :
    bestReplyPhi ℙ A v = u ↔
      ((u = 0 ∧ dQdu ℙ A 0 v ≤ 0) ∨
        (u = 1 ∧ 0 ≤ dQdu ℙ A 1 v) ∨
        (u ∈ Set.Ioo (0 : ℝ) 1 ∧ dQdu ℙ A u v = 0)) := by
  obtain ⟨u₀, hu₀, huniq⟩ := exists_unique_bestReplyPhi ℙ hAm hAb hv hprob
  let P : ℝ → Prop := fun x ↦ x ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ y ∈ Set.Icc (0 : ℝ) 1, expectedLogPayoff ℙ A y v ≤ expectedLogPayoff ℙ A x v
  have hspec : bestReplyPhi ℙ A v ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        expectedLogPayoff ℙ A x v ≤ expectedLogPayoff ℙ A (bestReplyPhi ℙ A v) v :=
    Classical.epsilon_spec (p := P) ⟨u₀, hu₀⟩
  rw [← isGlobalMax_expectedLogPayoff_iff ℙ hAm hAb hu hv hprob]
  constructor
  · rintro rfl x hx hne
    by_contra hle
    push Not at hle
    have hlt : expectedLogPayoff ℙ A (bestReplyPhi ℙ A v) v ≤ expectedLogPayoff ℙ A x v := hle
    have hconc := strictConcaveOn_expectedLogPayoff ℙ hAm hAb hv hprob
    have ha : (0 : ℝ) < 1 / 2 := by norm_num
    have hb : (0 : ℝ) < 1 / 2 := by norm_num
    have hab : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hstrict := hconc.2 hx hspec.1 hne ha hb hab
    have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • bestReplyPhi ℙ A v ∈ Set.Icc (0 : ℝ) 1 :=
      (convex_Icc (0 : ℝ) 1) hx hspec.1 ha.le hb.le hab
    have hqmid := hspec.2 _ hmid
    simp only [smul_eq_mul] at hstrict hqmid
    linarith
  · intro hstrict
    have hmax : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        expectedLogPayoff ℙ A x v ≤ expectedLogPayoff ℙ A u v := by
      intro x hx
      by_cases hne : x = u
      · subst hne; exact le_rfl
      · exact le_of_lt (hstrict x hx hne)
    rw [huniq (bestReplyPhi ℙ A v) hspec, huniq u ⟨hu, hmax⟩]

lemma bestReplyPhi_eq_zero_iff (hAm : MeasurablePayoff A) (hAb : IsUniformlyBoundedPos A lo hi)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (hprob : ℙ {ω | strategyDiff (A ω) v = 0} < 1) :
    bestReplyPhi ℙ A v = 0 ↔ dQdu ℙ A 0 v ≤ 0 := by
  rw [bestReplyPhi_eq_iff ℙ hAm hAb ⟨le_rfl, zero_le_one⟩ hv hprob]
  constructor
  · rintro (⟨_, h⟩ | ⟨h01, _⟩ | ⟨h0, _⟩)
    · exact h
    · norm_num at h01
    · linarith [h0.1]
  · intro h
    exact Or.inl ⟨rfl, h⟩

lemma bestReplyPhi_eq_one_iff (hAm : MeasurablePayoff A) (hAb : IsUniformlyBoundedPos A lo hi)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (hprob : ℙ {ω | strategyDiff (A ω) v = 0} < 1) :
    bestReplyPhi ℙ A v = 1 ↔ 0 ≤ dQdu ℙ A 1 v := by
  rw [bestReplyPhi_eq_iff ℙ hAm hAb ⟨zero_le_one, le_rfl⟩ hv hprob]
  constructor
  · rintro (⟨h10, _⟩ | ⟨_, h⟩ | ⟨h1, _⟩)
    · norm_num at h10
    · exact h
    · linarith [h1.2]
  · intro h
    exact Or.inr (Or.inl ⟨rfl, h⟩)

lemma bestReplyPhi_fixed_iff_isStrongSNE (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hprob : ℙ {ω | strategyDiff (A ω) v = 0} < 1) :
    bestReplyPhi ℙ A v = v ↔ IsStrongSNE ℙ A v := by
  rw [bestReplyPhi_eq_iff ℙ hAm hAb hv hv hprob,
    isStrongSNE_iff_dQdu_cond ℙ hAm hAb hv hprob]

lemma dQdu_eq_zero_at_bestReplyPhi_of_lt (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {v u₀ : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1)
    (hprob : ℙ {ω | strategyDiff (A ω) v = 0} < 1)
    (hlt : bestReplyPhi ℙ A v < u₀) :
    dQdu ℙ A u₀ v < 0 := by
  have hphi := bestReplyPhi_mem_Icc ℙ hAm hAb hv hprob
  have hcond := (bestReplyPhi_eq_iff ℙ hAm hAb hphi hv hprob).mp rfl
  have hle : dQdu ℙ A (bestReplyPhi ℙ A v) v ≤ 0 := by
    rcases hcond with ⟨heq, hd⟩ | ⟨heq, _⟩ | ⟨_, hd⟩
    · rw [heq]; exact hd
    · linarith [hu₀.2]
    · exact le_of_eq hd
  have hanti := strictAntiOn_dQdu ℙ hAm hAb hv hprob hphi hu₀ hlt
  linarith

lemma dQdu_gt_zero_at_bestReplyPhi_of_gt (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {v u₀ : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1)
    (hprob : ℙ {ω | strategyDiff (A ω) v = 0} < 1)
    (hgt : u₀ < bestReplyPhi ℙ A v) :
    0 < dQdu ℙ A u₀ v := by
  have hphi := bestReplyPhi_mem_Icc ℙ hAm hAb hv hprob
  have hcond := (bestReplyPhi_eq_iff ℙ hAm hAb hphi hv hprob).mp rfl
  have hge : 0 ≤ dQdu ℙ A (bestReplyPhi ℙ A v) v := by
    rcases hcond with ⟨heq, _⟩ | ⟨heq, hd⟩ | ⟨_, hd⟩
    · linarith [hu₀.1]
    · rw [heq]; exact hd
    · exact le_of_eq hd.symm
  have hanti := strictAntiOn_dQdu ℙ hAm hAb hv hprob hu₀ hphi hgt
  linarith

/-- Continuity of $\phi(v)$ on any set $S \subseteq [0, 1]$ on which
$\mathbb{P}((\mathbf{A}\mathbf{v})_1 = (\mathbf{A}\mathbf{v})_2) < 1$ holds pointwise. -/
theorem continuousOn_bestReplyPhi_of_ne (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {S : Set ℝ}
    (hS : S ⊆ Set.Icc (0 : ℝ) 1)
    (hprob : ∀ v ∈ S, ℙ {ω | strategyDiff (A ω) v = 0} < 1) :
    ContinuousOn (bestReplyPhi ℙ A) S := by
  intro v₀ hv₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hv₀_icc : v₀ ∈ Set.Icc (0 : ℝ) 1 := hS hv₀
  have hp₀ := hprob v₀ hv₀
  have hphi₀ := bestReplyPhi_mem_Icc ℙ hAm hAb hv₀_icc hp₀
  have hupper : ∃ δ₁ > 0, ∀ v ∈ S, dist v v₀ < δ₁ →
      bestReplyPhi ℙ A v < bestReplyPhi ℙ A v₀ + ε := by
    by_cases htop : 1 < bestReplyPhi ℙ A v₀ + ε
    · refine ⟨1, zero_lt_one, fun v hv _ ↦ ?_⟩
      have hphi := bestReplyPhi_mem_Icc ℙ hAm hAb (hS hv) (hprob v hv)
      exact lt_of_le_of_lt hphi.2 htop
    · push Not at htop
      let u₁ := bestReplyPhi ℙ A v₀ + ε / 2
      have hu₁_icc : u₁ ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp [u₁]
        exact ⟨by linarith [hphi₀.1], by linarith⟩
      have hlt₁ : bestReplyPhi ℙ A v₀ < u₁ := by dsimp [u₁]; linarith
      have hd₁ : dQdu ℙ A u₁ v₀ < 0 :=
        dQdu_eq_zero_at_bestReplyPhi_of_lt ℙ hAm hAb hv₀_icc hu₁_icc hp₀ hlt₁
      have hcont := continuousOn_dQdu_right ℙ hAm hAb hu₁_icc v₀ hv₀_icc
      rw [Metric.continuousWithinAt_iff] at hcont
      obtain ⟨δ₁, hδ₁, hball⟩ := hcont (-dQdu ℙ A u₁ v₀ / 2) (by linarith)
      refine ⟨δ₁, hδ₁, fun v hv hdist ↦ ?_⟩
      have hv_icc := hS hv
      have hdv : dist (dQdu ℙ A u₁ v) (dQdu ℙ A u₁ v₀) < -dQdu ℙ A u₁ v₀ / 2 :=
        hball hv_icc hdist
      have hneg : dQdu ℙ A u₁ v < 0 := by
        rw [Real.dist_eq] at hdv
        linarith [(abs_lt.mp hdv).2]
      by_contra hge
      push Not at hge
      have hgt : u₁ < bestReplyPhi ℙ A v := by dsimp [u₁]; linarith
      have hpos : 0 < dQdu ℙ A u₁ v :=
        dQdu_gt_zero_at_bestReplyPhi_of_gt ℙ hAm hAb hv_icc hu₁_icc (hprob v hv) hgt
      linarith
  have hlower : ∃ δ₂ > 0, ∀ v ∈ S, dist v v₀ < δ₂ →
      bestReplyPhi ℙ A v₀ - ε < bestReplyPhi ℙ A v := by
    by_cases hbot : bestReplyPhi ℙ A v₀ - ε < 0
    · refine ⟨1, zero_lt_one, fun v hv _ ↦ ?_⟩
      have hphi := bestReplyPhi_mem_Icc ℙ hAm hAb (hS hv) (hprob v hv)
      exact lt_of_lt_of_le hbot hphi.1
    · push Not at hbot
      let u₂ := bestReplyPhi ℙ A v₀ - ε / 2
      have hu₂_icc : u₂ ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp [u₂]
        exact ⟨by linarith, by linarith [hphi₀.2]⟩
      have hgt₂ : u₂ < bestReplyPhi ℙ A v₀ := by dsimp [u₂]; linarith
      have hd₂ : 0 < dQdu ℙ A u₂ v₀ :=
        dQdu_gt_zero_at_bestReplyPhi_of_gt ℙ hAm hAb hv₀_icc hu₂_icc hp₀ hgt₂
      have hcont := continuousOn_dQdu_right ℙ hAm hAb hu₂_icc v₀ hv₀_icc
      rw [Metric.continuousWithinAt_iff] at hcont
      obtain ⟨δ₂, hδ₂, hball⟩ := hcont (dQdu ℙ A u₂ v₀ / 2) (by linarith)
      refine ⟨δ₂, hδ₂, fun v hv hdist ↦ ?_⟩
      have hv_icc := hS hv
      have hdv : dist (dQdu ℙ A u₂ v) (dQdu ℙ A u₂ v₀) < dQdu ℙ A u₂ v₀ / 2 :=
        hball hv_icc hdist
      have hpos : 0 < dQdu ℙ A u₂ v := by
        rw [Real.dist_eq] at hdv
        linarith [(abs_lt.mp hdv).1]
      by_contra hle
      push Not at hle
      have hlt : bestReplyPhi ℙ A v < u₂ := by dsimp [u₂]; linarith
      have hneg : dQdu ℙ A u₂ v < 0 :=
        dQdu_eq_zero_at_bestReplyPhi_of_lt ℙ hAm hAb hv_icc hu₂_icc (hprob v hv) hlt
      linarith
  obtain ⟨δ₁, hδ₁, hu⟩ := hupper
  obtain ⟨δ₂, hδ₂, hl⟩ := hlower
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hl v hv (lt_of_lt_of_le hdist (min_le_right _ _))],
    by linarith [hu v hv (lt_of_lt_of_le hdist (min_le_left _ _))]⟩

end BestReplyPhi


end Papers.arxiv_2310_16501

end
