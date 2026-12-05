module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Sewell, "Methods of self-assessment
   of confidence for secondary school maths students, and the benefits or otherwise of using
   such methods", arXiv:2309.15822 (v1), https://arxiv.org/abs/2309.15822. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.ProperScoring
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2309_15822.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Asymmetric Scoring Rules, Combined Score, and Random Self-Marking

Formalizes Sections 2.4 (`\ref{Q3}`) and 2.5 (`\ref{Q4}`) of `arXiv:2309.15822v1`:
1. Characterization of continuously differentiable asymmetric pairs `(f, g)` on `unitIoo = (0, 1)`
   whose expected score `h(p, q) = p * f q + (1 - p) * g q` satisfies Conditions `(a)` and `(b)`
   on `(0, 1)` (`IsSharpAsymDeriv`, `asym_conditionC1_iff`, `asym_diag_hasDerivAt`,
   `asym_conditionC2_of_gt`, `question3_characterization_sharp`,
   `question3_sufficiency_positive`, `question3_shift_iff`), together with the quadratic
   examples `quadAsymF`, `quadAsymG` and their rescalings `quadAsymF₂`, `quadAsymG₂`.
2. Analysis of the combined correctness-plus-SAC binary logarithmic rule (`combinedBinaryScore`),
   including its diagonal representation, negativity on `(0, 1/5]` (incentivizing deliberate
   failure when subjective confidence is below `0.2`), its zero right-hand limit at `(0, 0)`,
   its equivalence to the expected log-probability of random self-marking matching truth
   (`shannonBinaryScore_eq_selfMarkMatchLogProb`), and strict propriety on finite multi-choice
   probability simplices (`multichoice_logScore_le_self`, `multichoice_logScore_eq_self_iff`).

## Main declarations
* `Papers.arxiv_2309_15822.IsSharpAsymDeriv`: sharp derivative characterization for asymmetric
  scoring pairs `(f, g)` on `(0, 1)`.
* `Papers.arxiv_2309_15822.asym_conditionC1_iff`: exact equivalence between Condition `(a)` for
  `asymExpectedScore f g` and `IsSharpAsymDeriv f g`.
* `Papers.arxiv_2309_15822.asym_diag_hasDerivAt`: derivative formula
  `d/dp h(p, p) = f(p) - g(p)` when `g'(q) = -(q / (1 - q)) f'(q)`.
* `Papers.arxiv_2309_15822.question3_characterization_sharp`,
  `Papers.arxiv_2309_15822.question3_sufficiency_positive`: full characterization and positive-
  derivative sufficiency for Question 3 (`\ref{Q3}`).
* `Papers.arxiv_2309_15822.question3_shift_iff`: constant-shift realizability of `g p < f p + C`
  iff `g - f` is bounded above on `(0, 1)`.
* `Papers.arxiv_2309_15822.quadAsymF`, `Papers.arxiv_2309_15822.quadAsymG`,
  `Papers.arxiv_2309_15822.quadAsymF₂`, `Papers.arxiv_2309_15822.quadAsymG₂`: concrete
  quadratic asymmetric scoring pairs and verification of Conditions `(a)` and `(b)`.
* `Papers.arxiv_2309_15822.combinedBinaryScore_lt_zero_of_le_one_fifth`: proof that
  `combinedBinaryScore p p < 0` for `0 < p ≤ 1/5`.
* `Papers.arxiv_2309_15822.shannonBinaryScore_eq_selfMarkMatchLogProb`: identity connecting
  symmetric Shannon SAC expected score to random self-marking log-probability.
* `Papers.arxiv_2309_15822.multichoice_logScore_le_self`,
  `Papers.arxiv_2309_15822.multichoice_logScore_eq_self_iff`: strict propriety of the
  logarithmic scoring rule on `Fin K` probability simplices.

## Source correspondence
* `ms.tex`: Section 2.4 (`\ref{Q3}`, `ms.tex:284-339`) and
  Section 2.5 (`\ref{Q4}`, `ms.tex:340-404`).
-/

public section

namespace Papers.arxiv_2309_15822

open scoped Topology

section Section24Asymmetric

/-- Sharp derivative predicate for a $C^1$ asymmetric scoring pair `(f, g)` on `unitIoo = (0, 1)`:
`g'(q) = -(q / (1 - q)) * f'(q)` on `(0, 1)`, `f'(q) ≥ 0` on `(0, 1)`, and `f'` is strictly
positive on at least one point of every nonempty open subinterval `(a, b) ⊆ (0, 1)`. -/
@[expose] def IsSharpAsymDeriv (f g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 f unitIoo ∧
  ContDiffOn ℝ 1 g unitIoo ∧
  (∀ q ∈ unitIoo, deriv g q = -(q / (1 - q)) * deriv f q) ∧
  (∀ q ∈ unitIoo, 0 ≤ deriv f q) ∧
  (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ x ∈ Set.Ioo a b, 0 < deriv f x)

/-- Unfolding lemma for `IsSharpAsymDeriv`. -/
lemma isSharpAsymDeriv_def (f g : ℝ → ℝ) :
    IsSharpAsymDeriv f g ↔
      ContDiffOn ℝ 1 f unitIoo ∧
      ContDiffOn ℝ 1 g unitIoo ∧
      (∀ q ∈ unitIoo, deriv g q = -(q / (1 - q)) * deriv f q) ∧
      (∀ q ∈ unitIoo, 0 ≤ deriv f q) ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ x ∈ Set.Ioo a b, 0 < deriv f x) :=
  Iff.rfl

private lemma contDiffOn_one_differentiableAt {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f unitIoo) {q : ℝ} (hq : q ∈ unitIoo) :
    DifferentiableAt ℝ f q :=
  (hf.differentiableOn one_ne_zero).differentiableAt (isOpen_unitIoo.mem_nhds hq)

private lemma contDiffOn_one_continuousOn_deriv {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f unitIoo) :
    ContinuousOn (deriv f) unitIoo := by
  have h0 : ContDiffOn ℝ 0 (deriv f) unitIoo :=
    (contDiffOn_succ_iff_deriv_of_isOpen isOpen_unitIoo).mp hf |>.2.2
  exact h0.continuousOn

private lemma const_on_convex_of_deriv_eq_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hdiff : DifferentiableOn ℝ f s)
    (hzero : ∀ x ∈ interior s, deriv f x = 0) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y := by
  have hmono : MonotoneOn f s :=
    monotoneOn_of_deriv_nonneg hs hdiff.continuousOn (hdiff.mono interior_subset)
      fun z hz ↦ (hzero z hz).ge
  have hanti : AntitoneOn f s :=
    antitoneOn_of_deriv_nonpos hs hdiff.continuousOn (hdiff.mono interior_subset)
      fun z hz ↦ (hzero z hz).le
  rcases le_total x y with hxy | hyx
  · exact le_antisymm (hmono hx hy hxy) (hanti hx hy hxy)
  · exact le_antisymm (hanti hy hx hyx) (hmono hy hx hyx)

private lemma asym_hasDerivAt_q {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f unitIoo) (hg : ContDiffOn ℝ 1 g unitIoo)
    (p : ℝ) {q : ℝ} (hq : q ∈ unitIoo) :
    HasDerivAt (asymExpectedScore f g p) (p * deriv f q + (1 - p) * deriv g q) q := by
  have hdf := (contDiffOn_one_differentiableAt hf hq).hasDerivAt
  have hdg := (contDiffOn_one_differentiableAt hg hq).hasDerivAt
  exact ((hdf.const_mul p).fun_add (hdg.const_mul (1 - p))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma asym_deriv_q_eq {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f unitIoo) (hg : ContDiffOn ℝ 1 g unitIoo)
    (hrel : ∀ q ∈ unitIoo, deriv g q = -(q / (1 - q)) * deriv f q)
    (p : ℝ) {q : ℝ} (hq : q ∈ unitIoo) :
    deriv (asymExpectedScore f g p) q = ((p - q) / (1 - q)) * deriv f q := by
  rw [(asym_hasDerivAt_q hf hg p hq).deriv, hrel q hq]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.2.ne'
  field_simp [h1q]
  ring

private lemma asym_strictMonoOn_left {f g : ℝ → ℝ} (hs : IsSharpAsymDeriv f g)
    {p : ℝ} (hp : p ∈ unitIoo) :
    StrictMonoOn (asymExpectedScore f g p) (Set.Ioc 0 p) := by
  rcases hs with ⟨hf, hg, hrel, hf_nonneg, hdense⟩
  intro q₁ hq₁ q₂ hq₂ hlt
  have hsub : Set.Icc q₁ q₂ ⊆ unitIoo := fun x hx ↦
    ⟨lt_of_lt_of_le hq₁.1 hx.1, lt_of_le_of_lt (hx.2.trans hq₂.2) hp.2⟩
  have hdiff : DifferentiableOn ℝ (asymExpectedScore f g p) (Set.Icc q₁ q₂) := fun x hx ↦
    (asym_hasDerivAt_q hf hg p (hsub hx)).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Icc q₁ q₂), 0 ≤ deriv (asymExpectedScore f g p) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hxI : x ∈ unitIoo := hsub ⟨hx.1.le, hx.2.le⟩
    rw [asym_deriv_q_eq hf hg hrel p hxI]
    have hpx : 0 ≤ p - x := by linarith [hx.2, hq₂.2]
    have h1x : 0 < 1 - x := sub_pos.mpr hxI.2
    exact mul_nonneg (div_nonneg hpx h1x.le) (hf_nonneg x hxI)
  have hmono : MonotoneOn (asymExpectedScore f g p) (Set.Icc q₁ q₂) :=
    monotoneOn_of_deriv_nonneg (convex_Icc q₁ q₂) hdiff.continuousOn
      (hdiff.mono interior_subset) hnonneg
  have hle : asymExpectedScore f g p q₁ ≤ asymExpectedScore f g p q₂ :=
    hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨x, hx, hfx⟩ := hdense q₁ q₂ (le_of_lt hq₁.1) hlt (le_trans hq₂.2 (le_of_lt hp.2))
  have hxI : x ∈ unitIoo := hsub ⟨hx.1.le, hx.2.le⟩
  have hconst : Set.EqOn (asymExpectedScore f g p) (fun _ ↦ asymExpectedScore f g p q₁)
      (Set.Ioo q₁ q₂) := by
    intro y hy
    have h1 := hmono ⟨le_rfl, hlt.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1.le
    have h2 := hmono ⟨hy.1.le, hy.2.le⟩ ⟨hlt.le, le_rfl⟩ hy.2.le
    linarith
  have hd0 : deriv (asymExpectedScore f g p) x = 0 := by
    have hd_within : HasDerivWithinAt (asymExpectedScore f g p) 0 (Set.Ioo q₁ q₂) x :=
      (hasDerivWithinAt_const x (Set.Ioo q₁ q₂) (asymExpectedScore f g p q₁)).congr
        hconst (hconst hx)
    exact (hd_within.hasDerivAt (isOpen_Ioo.mem_nhds hx)).deriv
  rw [asym_deriv_q_eq hf hg hrel p hxI] at hd0
  have hpos : 0 < ((p - x) / (1 - x)) * deriv f x := by
    refine mul_pos (div_pos ?_ (sub_pos.mpr hxI.2)) hfx
    linarith [hx.2, hq₂.2]
  linarith

private lemma asym_strictAntiOn_right {f g : ℝ → ℝ} (hs : IsSharpAsymDeriv f g)
    {p : ℝ} (hp : p ∈ unitIoo) :
    StrictAntiOn (asymExpectedScore f g p) (Set.Ico p 1) := by
  rcases hs with ⟨hf, hg, hrel, hf_nonneg, hdense⟩
  intro q₁ hq₁ q₂ hq₂ hlt
  have hsub : Set.Icc q₁ q₂ ⊆ unitIoo := fun x hx ↦
    ⟨lt_of_lt_of_le hp.1 (hq₁.1.trans hx.1), lt_of_le_of_lt hx.2 hq₂.2⟩
  have hdiff : DifferentiableOn ℝ (asymExpectedScore f g p) (Set.Icc q₁ q₂) := fun x hx ↦
    (asym_hasDerivAt_q hf hg p (hsub hx)).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ x ∈ interior (Set.Icc q₁ q₂), deriv (asymExpectedScore f g p) x ≤ 0 := by
    intro x hx
    rw [interior_Icc] at hx
    have hxI : x ∈ unitIoo := hsub ⟨hx.1.le, hx.2.le⟩
    rw [asym_deriv_q_eq hf hg hrel p hxI]
    have hpx : p - x ≤ 0 := by linarith [hq₁.1, hx.1]
    have h1x : 0 < 1 - x := sub_pos.mpr hxI.2
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hpx h1x.le)
      (hf_nonneg x hxI)
  have hanti : AntitoneOn (asymExpectedScore f g p) (Set.Icc q₁ q₂) :=
    antitoneOn_of_deriv_nonpos (convex_Icc q₁ q₂) hdiff.continuousOn
      (hdiff.mono interior_subset) hnonpos
  have hle : asymExpectedScore f g p q₂ ≤ asymExpectedScore f g p q₁ :=
    hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨x, hx, hfx⟩ := hdense q₁ q₂ (le_of_lt (lt_of_lt_of_le hp.1 hq₁.1)) hlt (le_of_lt hq₂.2)
  have hxI : x ∈ unitIoo := hsub ⟨hx.1.le, hx.2.le⟩
  have hconst : Set.EqOn (asymExpectedScore f g p) (fun _ ↦ asymExpectedScore f g p q₁)
      (Set.Ioo q₁ q₂) := by
    intro y hy
    have h1 := hanti ⟨le_rfl, hlt.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1.le
    have h2 := hanti ⟨hy.1.le, hy.2.le⟩ ⟨hlt.le, le_rfl⟩ hy.2.le
    linarith
  have hd0 : deriv (asymExpectedScore f g p) x = 0 := by
    have hd_within : HasDerivWithinAt (asymExpectedScore f g p) 0 (Set.Ioo q₁ q₂) x :=
      (hasDerivWithinAt_const x (Set.Ioo q₁ q₂) (asymExpectedScore f g p q₁)).congr
        hconst (hconst hx)
    exact (hd_within.hasDerivAt (isOpen_Ioo.mem_nhds hx)).deriv
  rw [asym_deriv_q_eq hf hg hrel p hxI] at hd0
  have hneg : ((p - x) / (1 - x)) * deriv f x < 0 := by
    refine mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos ?_ (sub_pos.mpr hxI.2)) hfx
    linarith [hq₁.1, hx.1]
  linarith

private lemma asym_lt_self_of_isSharpAsymDeriv {f g : ℝ → ℝ} (hs : IsSharpAsymDeriv f g)
    {p q : ℝ} (hp : p ∈ unitIoo) (hq : q ∈ unitIoo) (hqp : q ≠ p) :
    asymExpectedScore f g p q < asymExpectedScore f g p p := by
  rcases lt_trichotomy q p with hlt | rfl | hgt
  · exact asym_strictMonoOn_left hs hp ⟨hq.1, hlt.le⟩ ⟨hp.1, le_rfl⟩ hlt
  · exact absurd rfl hqp
  · exact asym_strictAntiOn_right hs hp ⟨le_rfl, hp.2⟩ ⟨hgt.le, hq.2⟩ hgt

/-- **Characterization of Condition `(a)` for asymmetric scoring rules (`\ref{Q3}`,
`ms.tex:291-298`)**: for `C^1` functions `f, g` on `unitIoo = (0, 1)`, `asymExpectedScore f g`
satisfies Condition `(a)` (`SatisfiesConditionC1`) if and only if `IsSharpAsymDeriv f g` holds. -/
theorem asym_conditionC1_iff {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f unitIoo) (hg : ContDiffOn ℝ 1 g unitIoo) :
    SatisfiesConditionC1 (asymExpectedScore f g) ↔ IsSharpAsymDeriv f g := by
  constructor
  · intro hc1
    have hrel : ∀ q ∈ unitIoo, deriv g q = -(q / (1 - q)) * deriv f q := by
      intro q hq
      have hloc : IsLocalMax (asymExpectedScore f g q) q := by
        filter_upwards [(hc1 q hq).1] with r hr
        by_cases hrq : r = q
        · simp [hrq]
        · exact (hr hrq).le
      have hd0 : q * deriv f q + (1 - q) * deriv g q = 0 :=
        hloc.hasDerivAt_eq_zero (asym_hasDerivAt_q hf hg q hq)
      have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.2.ne'
      calc
        deriv g q = -(q * deriv f q) / (1 - q) := eq_div_of_mul_eq h1q (by linarith)
        _ = -(q / (1 - q)) * deriv f q := by ring
    have hf_nonneg : ∀ p ∈ unitIoo, 0 ≤ deriv f p := by
      intro p hp
      by_contra hlt
      push Not at hlt
      have hcont : ContinuousAt (deriv f) p :=
        (contDiffOn_one_continuousOn_deriv hf).continuousAt (isOpen_unitIoo.mem_nhds hp)
      have hev_neg : ∀ᶠ q in 𝓝 p, deriv f q < 0 := hcont.eventually (gt_mem_nhds hlt)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev_neg
      set r := min (p + δ / 2) ((p + 1) / 2)
      have hpr : p < r := lt_min (by linarith) (by linarith [hp.2])
      have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith [hp.2])
      have hsub : Set.Icc p r ⊆ unitIoo := fun x hx ↦
        ⟨lt_of_lt_of_le hp.1 hx.1, lt_of_le_of_lt hx.2 hr1⟩
      have hdiff : DifferentiableOn ℝ (asymExpectedScore f g p) (Set.Icc p r) := fun x hx ↦
        (asym_hasDerivAt_q hf hg p (hsub hx)).differentiableAt.differentiableWithinAt
      have hpos_deriv : ∀ x ∈ interior (Set.Icc p r), 0 ≤ deriv (asymExpectedScore f g p) x := by
        intro x hx
        rw [interior_Icc] at hx
        have hxI : x ∈ unitIoo := hsub ⟨hx.1.le, hx.2.le⟩
        have hx_dist : dist x p < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
          have hxr : x < p + δ / 2 := lt_of_lt_of_le hx.2 (min_le_left _ _)
          linarith
        have hfx_neg : deriv f x < 0 := hball hx_dist
        rw [asym_deriv_q_eq hf hg hrel p hxI]
        exact mul_nonneg_of_nonpos_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) (sub_pos.mpr hxI.2).le)
          hfx_neg.le
      have hmono : MonotoneOn (asymExpectedScore f g p) (Set.Icc p r) :=
        monotoneOn_of_deriv_nonneg (convex_Icc p r) hdiff.continuousOn
          (hdiff.mono interior_subset) hpos_deriv
      have hev_lt : ∀ᶠ q in 𝓝 p, q ≠ p → asymExpectedScore f g p q < asymExpectedScore f g p p :=
        (hc1 p hp).1
      obtain ⟨ε, hε, hball_lt⟩ := Metric.eventually_nhds_iff.mp hev_lt
      set q := p + min (ε / 2) ((r - p) / 2)
      have hpq : p < q := by linarith [lt_min (half_pos hε) (half_pos (sub_pos.mpr hpr))]
      have hqr : q < r := by linarith [min_le_right (ε / 2) ((r - p) / 2)]
      have hq_dist : dist q p < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hpq)]
        linarith [min_le_left (ε / 2) ((r - p) / 2)]
      have hlt_pp := hball_lt hq_dist hpq.ne'
      have hle_pp := hmono ⟨le_rfl, hpr.le⟩ ⟨hpq.le, hqr.le⟩ hpq.le
      linarith
    refine ⟨hf, hg, hrel, hf_nonneg, fun a b ha hab hb ↦ ?_⟩
    by_contra hno
    push Not at hno
    have hf_zero : ∀ x ∈ Set.Ioo a b, deriv f x = 0 := fun x hx ↦
      le_antisymm (hno x hx) (hf_nonneg x ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩)
    set p := (a + b) / 2
    have hp_ab : p ∈ Set.Ioo a b := by
      dsimp only [p]
      exact ⟨by linarith, by linarith⟩
    have hp : p ∈ unitIoo := ⟨lt_of_le_of_lt ha hp_ab.1, lt_of_lt_of_le hp_ab.2 hb⟩
    have hdiff : DifferentiableOn ℝ (asymExpectedScore f g p) (Set.Ioo a b) := fun x hx ↦
      (asym_hasDerivAt_q hf hg p ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩).differentiableAt
        |>.differentiableWithinAt
    have hd_zero : ∀ x ∈ interior (Set.Ioo a b), deriv (asymExpectedScore f g p) x = 0 := by
      intro x hx
      rw [interior_Ioo] at hx
      rw [asym_deriv_q_eq hf hg hrel p ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩,
        hf_zero x hx, mul_zero]
    obtain ⟨ε, hε, hball_lt⟩ := Metric.eventually_nhds_iff.mp (hc1 p hp).1
    set q := p + min (ε / 2) ((b - p) / 2)
    have hpq : p < q := by
      linarith [lt_min (half_pos hε) (half_pos (show 0 < b - p by linarith [hp_ab.2]))]
    have hqb : q < b := by linarith [min_le_right (ε / 2) ((b - p) / 2)]
    have hq_ab : q ∈ Set.Ioo a b := ⟨lt_trans hp_ab.1 hpq, hqb⟩
    have hq_dist : dist q p < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hpq)]
      linarith [min_le_left (ε / 2) ((b - p) / 2)]
    have hlt_pp := hball_lt hq_dist hpq.ne'
    have heq_pp := const_on_convex_of_deriv_eq_zero (convex_Ioo a b) hdiff hd_zero hq_ab hp_ab
    linarith
  · intro hs p hp
    refine ⟨?_, ?_⟩
    · filter_upwards [isOpen_unitIoo.mem_nhds hp] with q hq hqp
      exact asym_lt_self_of_isSharpAsymDeriv hs hp hq hqp
    · intro q' hq' hmax
      by_contra hne
      have hev_le : ∀ᶠ r in 𝓝[unitIoo] q',
          asymExpectedScore f g p r ≤ asymExpectedScore f g p q' := hmax
      rw [nhdsWithin_eq_nhds.mpr (isOpen_unitIoo.mem_nhds hq')] at hev_le
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev_le
      rcases lt_trichotomy q' p with hlt | rfl | hgt
      · set r := q' + min (δ / 2) ((p - q') / 2)
        have hq'r : q' < r := by linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hlt))]
        have hrp : r < p := by linarith [min_le_right (δ / 2) ((p - q') / 2)]
        have hr_dist : dist r q' < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq'r)]
          linarith [min_le_left (δ / 2) ((p - q') / 2)]
        have hle := hball hr_dist
        have hlt_r := asym_strictMonoOn_left hs hp ⟨hq'.1, hlt.le⟩
          ⟨lt_trans hq'.1 hq'r, hrp.le⟩ hq'r
        linarith
      · exact hne rfl
      · set r := q' - min (δ / 2) ((q' - p) / 2)
        have hrq' : r < q' := by linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hgt))]
        have hpr : p < r := by linarith [min_le_right (δ / 2) ((q' - p) / 2)]
        have hr_dist : dist r q' < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hrq'), neg_sub]
          linarith [min_le_left (δ / 2) ((q' - p) / 2)]
        have hle := hball hr_dist
        have hlt_r := asym_strictAntiOn_right hs hp ⟨hpr.le, lt_trans hrq' hq'.2⟩
          ⟨hgt.le, hq'.2⟩ hrq'
        linarith

/-- **Diagonal derivative formula (`ms.tex:298`)**: when `g'(q) = -(q / (1 - q)) * f'(q)` on
`unitIoo = (0, 1)`, the truthful-reporting score `p ↦ asymExpectedScore f g p p` has derivative
`f(p) - g(p)` at every `p ∈ unitIoo`. -/
theorem asym_diag_hasDerivAt {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f unitIoo) (hg : ContDiffOn ℝ 1 g unitIoo)
    (hrel : ∀ q ∈ unitIoo, deriv g q = -(q / (1 - q)) * deriv f q)
    {p : ℝ} (hp : p ∈ unitIoo) :
    HasDerivAt (fun x ↦ asymExpectedScore f g x x) (f p - g p) p := by
  have hdf := (contDiffOn_one_differentiableAt hf hp).hasDerivAt
  have hdg := (contDiffOn_one_differentiableAt hg hp).hasDerivAt
  have h1 : HasDerivAt (fun x ↦ x * f x) (1 * f p + p * deriv f p) p :=
    (hasDerivAt_id p).fun_mul hdf
  have h1x : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) p :=
    (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
  have h2 : HasDerivAt (fun x ↦ (1 - x) * g x) ((0 - 1) * g p + (1 - p) * deriv g p) p :=
    h1x.fun_mul hdg
  have hsum : HasDerivAt (fun x ↦ asymExpectedScore f g x x)
      ((1 * f p + p * deriv f p) + ((0 - 1) * g p + (1 - p) * deriv g p)) p := by
    simpa [asymExpectedScore_apply] using h1.fun_add h2
  have hval : (1 * f p + p * deriv f p) + ((0 - 1) * g p + (1 - p) * deriv g p) = f p - g p := by
    rw [hrel p hp]
    have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.2.ne'
    field_simp [h1p]
    ring
  rwa [hval] at hsum

/-- **Sufficiency for Condition `(b)` on `(0, 1)` (`ms.tex:298-301`)**: if `g(p) < f(p)` for all
`p ∈ unitIoo`, then `p ↦ asymExpectedScore f g p p` is strictly increasing on `unitIoo`. -/
theorem asym_conditionC2_of_gt {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f unitIoo) (hg : ContDiffOn ℝ 1 g unitIoo)
    (hrel : ∀ q ∈ unitIoo, deriv g q = -(q / (1 - q)) * deriv f q)
    (hfg : ∀ p ∈ unitIoo, g p < f p) :
    SatisfiesConditionC2 (asymExpectedScore f g) unitIoo := by
  refine strictMonoOn_of_deriv_pos convex_unitIoo ?_ ?_
  · intro x hx
    exact (asym_diag_hasDerivAt hf hg hrel hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [unitIoo_def, interior_Ioo] at hx
    rw [(asym_diag_hasDerivAt hf hg hrel hx).deriv]
    exact sub_pos.mpr (hfg x hx)

/-- **Necessity of `g(p) < f(p)` under `IsSharpAsymDeriv` (`ms.tex:298-301`)**: when
`IsSharpAsymDeriv f g` holds and `asymExpectedScore f g` satisfies Condition `(b)` on `unitIoo`,
we have `g(p) < f(p)` for every `p ∈ unitIoo`. -/
theorem asym_gt_of_conditionC2 {f g : ℝ → ℝ}
    (hs : IsSharpAsymDeriv f g)
    (hc2 : SatisfiesConditionC2 (asymExpectedScore f g) unitIoo)
    {p : ℝ} (hp : p ∈ unitIoo) :
    g p < f p := by
  rcases hs with ⟨hf, hg, hrel, hf_nonneg, _⟩
  have hdiff_fg : DifferentiableOn ℝ (fun x ↦ f x - g x) unitIoo := fun x hx ↦
    ((contDiffOn_one_differentiableAt hf hx).sub
      (contDiffOn_one_differentiableAt hg hx)).differentiableWithinAt
  have hderiv_fg_nonneg : ∀ x ∈ interior unitIoo, 0 ≤ deriv (fun y ↦ f y - g y) x := by
    intro x hx
    rw [unitIoo_def, interior_Ioo] at hx
    have hdf := (contDiffOn_one_differentiableAt hf hx).hasDerivAt
    have hdg := (contDiffOn_one_differentiableAt hg hx).hasDerivAt
    rw [(hdf.fun_sub hdg).deriv, hrel x hx]
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
    have hident : deriv f x - -(x / (1 - x)) * deriv f x = deriv f x / (1 - x) := by
      field_simp [h1x]
      ring
    rw [hident]
    exact div_nonneg (hf_nonneg x hx) (sub_pos.mpr hx.2).le
  have hmono_fg : MonotoneOn (fun x ↦ f x - g x) unitIoo :=
    monotoneOn_of_deriv_nonneg convex_unitIoo hdiff_fg.continuousOn
      (hdiff_fg.mono interior_subset) hderiv_fg_nonneg
  have hnonneg_fg : ∀ x ∈ unitIoo, 0 ≤ f x - g x := by
    intro x hx
    by_contra hneg
    push Not at hneg
    have hcont : ContinuousAt (fun y ↦ f y - g y) x :=
      hdiff_fg.continuousOn.continuousAt (isOpen_unitIoo.mem_nhds hx)
    have hev_neg : ∀ᶠ y in 𝓝 x, f y - g y < 0 := hcont.eventually (gt_mem_nhds hneg)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev_neg
    set r := x + min (δ / 2) ((1 - x) / 2)
    have hxr : x < r := by
      linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hx.2))]
    have hr1 : r < 1 := by linarith [min_le_right (δ / 2) ((1 - x) / 2)]
    have hsub : Set.Icc x r ⊆ unitIoo := fun y hy ↦
      ⟨lt_of_lt_of_le hx.1 hy.1, lt_of_le_of_lt hy.2 hr1⟩
    have hdiff_diag : DifferentiableOn ℝ (fun y ↦ asymExpectedScore f g y y) (Set.Icc x r) :=
      fun y hy ↦ (asym_diag_hasDerivAt hf hg hrel (hsub hy)).differentiableAt.differentiableWithinAt
    have hanti : AntitoneOn (fun y ↦ asymExpectedScore f g y y) (Set.Icc x r) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x r) hdiff_diag.continuousOn
        (hdiff_diag.mono interior_subset) ?_
      intro y hy
      rw [interior_Icc] at hy
      rw [(asym_diag_hasDerivAt hf hg hrel (hsub ⟨hy.1.le, hy.2.le⟩)).deriv]
      have hy_dist : dist y x < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
        linarith [min_le_left (δ / 2) ((1 - x) / 2), hy.2]
      exact (hball hy_dist).le
    have hle := hanti ⟨le_rfl, hxr.le⟩ ⟨hxr.le, le_rfl⟩ hxr.le
    have hlt := hc2 hx ⟨lt_trans hx.1 hxr, hr1⟩ hxr
    linarith
  by_contra hle
  push Not at hle
  have hp0 : f p - g p = 0 := le_antisymm (sub_nonpos.mpr hle) (hnonneg_fg p hp)
  set a := p / 2
  have ha : a ∈ unitIoo := by
    dsimp only [a]
    exact ⟨half_pos hp.1, by linarith [hp.2]⟩
  have hap : a < p := half_lt_self hp.1
  have hsub : Set.Icc a p ⊆ unitIoo := fun y hy ↦
    ⟨lt_of_lt_of_le ha.1 hy.1, lt_of_le_of_lt hy.2 hp.2⟩
  have hdiff_diag : DifferentiableOn ℝ (fun y ↦ asymExpectedScore f g y y) (Set.Icc a p) :=
    fun y hy ↦ (asym_diag_hasDerivAt hf hg hrel (hsub hy)).differentiableAt.differentiableWithinAt
  have hd_zero : ∀ y ∈ interior (Set.Icc a p),
      deriv (fun z ↦ asymExpectedScore f g z z) y = 0 := by
    intro y hy
    rw [interior_Icc] at hy
    have hyI : y ∈ unitIoo := hsub ⟨hy.1.le, hy.2.le⟩
    rw [(asym_diag_hasDerivAt hf hg hrel hyI).deriv]
    exact le_antisymm ((hmono_fg hyI hp hy.2.le).trans hp0.le) (hnonneg_fg y hyI)
  have heq := const_on_convex_of_deriv_eq_zero (convex_Icc a p) hdiff_diag hd_zero
    ⟨hap.le, le_rfl⟩ ⟨le_rfl, hap.le⟩
  have hlt := hc2 ha hp hap
  linarith

/-- **Complete characterization for Question 3 (`\ref{Q3}`, `ms.tex:310-314`)**: a pair `(f, g)`
of `C^1` functions on `unitIoo = (0, 1)` satisfies both Conditions `(a)` and `(b)` on `(0, 1)`
if and only if `IsSharpAsymDeriv f g` holds and `g(p) < f(p)` for all `p ∈ (0, 1)`. -/
theorem question3_characterization_sharp (f g : ℝ → ℝ) :
    (ContDiffOn ℝ 1 f unitIoo ∧ ContDiffOn ℝ 1 g unitIoo ∧
      SatisfiesConditionC1 (asymExpectedScore f g) ∧
      SatisfiesConditionC2 (asymExpectedScore f g) unitIoo) ↔
    (IsSharpAsymDeriv f g ∧ ∀ p ∈ unitIoo, g p < f p) := by
  constructor
  · rintro ⟨hf, hg, hc1, hc2⟩
    have hs := (asym_conditionC1_iff hf hg).mp hc1
    exact ⟨hs, fun p hp ↦ asym_gt_of_conditionC2 hs hc2 hp⟩
  · rintro ⟨hs, hfg⟩
    refine ⟨hs.1, hs.2.1, (asym_conditionC1_iff hs.1 hs.2.1).mpr hs, ?_⟩
    exact asym_conditionC2_of_gt hs.1 hs.2.1 hs.2.2.1 hfg

/-- **Positive-derivative sufficiency for Question 3 (`\ref{Q3}`, `ms.tex:297-301`)**: if `f, g`
are `C^1` on `(0, 1)` with `g'(q) = -(q / (1 - q)) f'(q)`, `f'(q) > 0`, and `g(q) < f(q)` for all
`q ∈ (0, 1)`, then `asymExpectedScore f g` satisfies both Conditions `(a)` and `(b)` on `(0, 1)`. -/
theorem question3_sufficiency_positive {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f unitIoo) (hg : ContDiffOn ℝ 1 g unitIoo)
    (hrel : ∀ q ∈ unitIoo, deriv g q = -(q / (1 - q)) * deriv f q)
    (hf_pos : ∀ q ∈ unitIoo, 0 < deriv f q)
    (hfg : ∀ p ∈ unitIoo, g p < f p) :
    SatisfiesConditionC1 (asymExpectedScore f g) ∧
    SatisfiesConditionC2 (asymExpectedScore f g) unitIoo := by
  have hs : IsSharpAsymDeriv f g := by
    refine ⟨hf, hg, hrel, fun q hq ↦ (hf_pos q hq).le, fun a b ha hab hb ↦ ?_⟩
    refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    exact hf_pos _ ⟨by linarith, by linarith⟩
  have hres := (question3_characterization_sharp f g).mpr ⟨hs, hfg⟩
  exact ⟨hres.2.2.1, hres.2.2.2⟩

/-- **Constant-shift realizability (`ms.tex:301-303`)**: there exists a constant `C : ℝ` such that
`g(p) < f(p) + C` for all `p ∈ unitIoo` if and only if `g - f` is bounded above on `unitIoo`. -/
theorem question3_shift_iff (f g : ℝ → ℝ) :
    (∃ C : ℝ, ∀ p ∈ unitIoo, g p < f p + C) ↔
      BddAbove ((fun p ↦ g p - f p) '' unitIoo) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro y ⟨p, hp, rfl⟩
    linarith [hC p hp]
  · rintro ⟨M, hM⟩
    refine ⟨M + 1, fun p hp ↦ ?_⟩
    have hle : g p - f p ≤ M := hM ⟨p, hp, rfl⟩
    linarith

/-- If `g` is bounded above and `f` is bounded below on `unitIoo = (0, 1)`, then adding a suitable
constant `C` to `f` achieves `g(p) < f(p) + C` for all `p ∈ unitIoo` (`ms.tex:301-303`). -/
theorem exists_shift_of_bddAbove_bddBelow {f g : ℝ → ℝ}
    (hg : BddAbove (g '' unitIoo)) (hf : BddBelow (f '' unitIoo)) :
    ∃ C : ℝ, ∀ p ∈ unitIoo, g p < f p + C := by
  rcases hg with ⟨M, hM⟩
  rcases hf with ⟨m, hm⟩
  refine (question3_shift_iff f g).mpr ⟨M - m, ?_⟩
  rintro y ⟨p, hp, rfl⟩
  have hgp : g p ≤ M := hM ⟨p, hp, rfl⟩
  have hfp : m ≤ f p := hm ⟨p, hp, rfl⟩
  linarith

/-- Quadratic asymmetric score for a correct answer: `f(q) = 1 - (1 - q)^2` (`ms.tex:306`). -/
@[expose] def quadAsymF (q : ℝ) : ℝ :=
  1 - (1 - q) ^ 2

/-- Unfolding lemma for `quadAsymF`. -/
lemma quadAsymF_def (q : ℝ) : quadAsymF q = 1 - (1 - q) ^ 2 :=
  rfl

/-- Evaluation lemma for `quadAsymF`. -/
@[simp] lemma quadAsymF_apply (q : ℝ) : quadAsymF q = 1 - (1 - q) ^ 2 :=
  rfl

/-- Quadratic asymmetric score for a wrong answer: `g(q) = -q^2` (`ms.tex:306`). -/
@[expose] def quadAsymG (q : ℝ) : ℝ :=
  -(q ^ 2)

/-- Unfolding lemma for `quadAsymG`. -/
lemma quadAsymG_def (q : ℝ) : quadAsymG q = -(q ^ 2) :=
  rfl

/-- Evaluation lemma for `quadAsymG`. -/
@[simp] lemma quadAsymG_apply (q : ℝ) : quadAsymG q = -(q ^ 2) :=
  rfl

/-- Explicit polynomial expansion `h(p, q) = p(2q - q^2) + (1 - p)(-q^2)` (`ms.tex:306-307`). -/
theorem quadAsym_expectedScore_eq (p q : ℝ) :
    asymExpectedScore quadAsymF quadAsymG p q = p * (2 * q - q ^ 2) + (1 - p) * (-q ^ 2) := by
  simp only [asymExpectedScore_apply, quadAsymF_apply, quadAsymG_apply]
  ring

private lemma quadAsymF_hasDerivAt (q : ℝ) : HasDerivAt quadAsymF (2 * (1 - q)) q := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) q :=
    (hasDerivAt_const q (1 : ℝ)).fun_sub (hasDerivAt_id q)
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - (1 - x) ^ 2)
      (0 - (2 : ℕ) * (1 - q) ^ (2 - 1) * (0 - 1)) q :=
    (hasDerivAt_const q (1 : ℝ)).fun_sub (h1.pow 2)
  have h3 : HasDerivAt quadAsymF (0 - (2 : ℕ) * (1 - q) ^ (2 - 1) * (0 - 1)) q :=
    h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  convert h3 using 1
  ring

private lemma quadAsymG_hasDerivAt (q : ℝ) : HasDerivAt quadAsymG (-2 * q) q := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (-((2 : ℕ) * q ^ (2 - 1) * 1)) q :=
    ((hasDerivAt_id q).pow 2).fun_neg
  have h2 : HasDerivAt quadAsymG (-((2 : ℕ) * q ^ (2 - 1) * 1)) q :=
    h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  convert h2 using 1
  ring

/-- The quadratic asymmetric pair `(quadAsymF, quadAsymG)` satisfies both Conditions `(a)` and
`(b)` on `unitIoo = (0, 1)` (`ms.tex:305-307`, `\ref{fig3}`). -/
theorem quadAsym_satisfies_C1_C2 :
    SatisfiesConditionC1 (asymExpectedScore quadAsymF quadAsymG) ∧
    SatisfiesConditionC2 (asymExpectedScore quadAsymF quadAsymG) unitIoo := by
  have hf : ContDiffOn ℝ 1 quadAsymF unitIoo := by
    have h : ContDiff ℝ 1 (fun x : ℝ ↦ 1 - (1 - x) ^ 2) :=
      contDiff_const.sub ((contDiff_const.sub contDiff_id).pow 2)
    exact h.contDiffOn
  have hg : ContDiffOn ℝ 1 quadAsymG unitIoo := by
    have h : ContDiff ℝ 1 (fun x : ℝ ↦ -(x ^ 2)) := (contDiff_id.pow 2).neg
    exact h.contDiffOn
  refine question3_sufficiency_positive hf hg ?_ ?_ ?_
  · intro q hq
    rw [(quadAsymG_hasDerivAt q).deriv, (quadAsymF_hasDerivAt q).deriv]
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.2.ne'
    field_simp [h1q]
  · intro q hq
    rw [(quadAsymF_hasDerivAt q).deriv]
    linarith [hq.2]
  · intro p hp
    simp only [quadAsymG_apply, quadAsymF_apply]
    nlinarith [hp.1]

/-- Rescaled quadratic asymmetric score for a correct answer: `2 * quadAsymF(q) - 1`
(`ms.tex:308`, `\ref{fig4}`). -/
@[expose] def quadAsymF₂ (q : ℝ) : ℝ :=
  2 * quadAsymF q - 1

/-- Unfolding lemma for `quadAsymF₂`. -/
lemma quadAsymF₂_def (q : ℝ) : quadAsymF₂ q = 2 * quadAsymF q - 1 :=
  rfl

/-- Evaluation lemma for `quadAsymF₂`. -/
@[simp] lemma quadAsymF₂_apply (q : ℝ) : quadAsymF₂ q = 2 * quadAsymF q - 1 :=
  rfl

/-- Rescaled quadratic asymmetric score for a wrong answer: `2 * quadAsymG(q) - 1`
(`ms.tex:308`, `\ref{fig4}`). -/
@[expose] def quadAsymG₂ (q : ℝ) : ℝ :=
  2 * quadAsymG q - 1

/-- Unfolding lemma for `quadAsymG₂`. -/
lemma quadAsymG₂_def (q : ℝ) : quadAsymG₂ q = 2 * quadAsymG q - 1 :=
  rfl

/-- Evaluation lemma for `quadAsymG₂`. -/
@[simp] lemma quadAsymG₂_apply (q : ℝ) : quadAsymG₂ q = 2 * quadAsymG q - 1 :=
  rfl

/-- Explicit polynomial forms `2(2q - q^2) - 1` and `-2q^2 - 1` (`ms.tex:331-332`). -/
theorem quadAsym₂_formulas (q : ℝ) :
    quadAsymF₂ q = 2 * (2 * q - q ^ 2) - 1 ∧ quadAsymG₂ q = -2 * q ^ 2 - 1 := by
  simp only [quadAsymF₂_apply, quadAsymG₂_apply, quadAsymF_apply, quadAsymG_apply]
  constructor <;> ring

/-- The rescaled quadratic pair `(quadAsymF₂, quadAsymG₂)` satisfies both Conditions `(a)` and
`(b)` on `unitIoo = (0, 1)` (`ms.tex:308`, `\ref{fig4}`). -/
theorem quadAsym₂_satisfies_C1_C2 :
    SatisfiesConditionC1 (asymExpectedScore quadAsymF₂ quadAsymG₂) ∧
    SatisfiesConditionC2 (asymExpectedScore quadAsymF₂ quadAsymG₂) unitIoo := by
  have hscale : ∀ p q : ℝ,
      asymExpectedScore quadAsymF₂ quadAsymG₂ p q =
        2 * asymExpectedScore quadAsymF quadAsymG p q - 1 := by
    intro p q
    simp only [asymExpectedScore_apply, quadAsymF₂_apply, quadAsymG₂_apply]
    ring
  obtain ⟨hc1, hc2⟩ := quadAsym_satisfies_C1_C2
  refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · filter_upwards [(hc1 p hp).1] with q hq hqp
      rw [hscale, hscale]
      linarith [hq hqp]
    · intro q' hq' hmax
      refine (hc1 p hp).2 q' hq' ?_
      filter_upwards [hmax] with r hr
      rw [hscale, hscale] at hr
      linarith
  · dsimp only
    rw [hscale, hscale]
    linarith [hc2 hp hq hpq]

end Section24Asymmetric

section Section25CombinedAndSelfMark

/-- **Diagonal formula for the combined score (`ms.tex:351-362`)**: for `p ∈ unitIoo = (0, 1)`,
`combinedBinaryScore p p = 2 p + (p log p + (1 - p) log(1 - p)) / log 2`. -/
theorem combinedBinaryScore_diag_eq {p : ℝ} (hp : p ∈ unitIoo) :
    combinedBinaryScore p p =
      2 * p + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 := by
  have hp0 : p ≠ 0 := hp.1.ne'
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [combinedBinaryScore_def, shannonBinaryScore_def, shannonBinaryScore_def,
    Real.log_mul two_ne_zero hp0, Real.log_mul two_ne_zero h1p0]
  field_simp [hlog2]
  ring

private noncomputable def scaledCombinedDiag (p : ℝ) : ℝ :=
  2 * p * Real.log 2 - Real.negMulLog p - Real.negMulLog (1 - p)

private lemma scaledCombinedDiag_zero : scaledCombinedDiag 0 = 0 := by
  simp [scaledCombinedDiag]

private lemma scaledCombinedDiag_eq_mul_log2 {p : ℝ} (hp : p ∈ unitIoo) :
    scaledCombinedDiag p = Real.log 2 * combinedBinaryScore p p := by
  rw [combinedBinaryScore_diag_eq hp]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp only [scaledCombinedDiag, Real.negMulLog]
  field_simp [hlog2]
  ring

private lemma scaledCombinedDiag_hasDerivAt {p : ℝ} (hp : p ∈ unitIoo) :
    HasDerivAt scaledCombinedDiag (2 * Real.log 2 + Real.log p - Real.log (1 - p)) p := by
  have hp0 : p ≠ 0 := hp.1.ne'
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x * Real.log 2) (2 * Real.log 2) p := by
    have hmul : HasDerivAt (fun x : ℝ ↦ (2 * Real.log 2) * x) (2 * Real.log 2) p := by
      simpa using (hasDerivAt_id p).const_mul (2 * Real.log 2)
    have heq : (fun x : ℝ ↦ (2 * Real.log 2) * x) = fun x : ℝ ↦ 2 * x * Real.log 2 := by
      ext x
      ring
    rwa [heq] at hmul
  have h2 : HasDerivAt Real.negMulLog (-Real.log p - 1) p := Real.hasDerivAt_negMulLog hp0
  have h1x : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) p :=
    (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
  have h3 : HasDerivAt (fun x : ℝ ↦ Real.negMulLog (1 - x))
      ((-Real.log (1 - p) - 1) * (0 - 1)) p :=
    (Real.hasDerivAt_negMulLog h1p0).comp p h1x
  have h4 : HasDerivAt scaledCombinedDiag
      (2 * Real.log 2 - (-Real.log p - 1) - (-Real.log (1 - p) - 1) * (0 - 1)) p :=
    ((h1.fun_sub h2).fun_sub h3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  convert h4 using 1
  ring

/-- **Sub-`0.2` negative expected score (`ms.tex:370-373`)**: whenever a student's true
probability `p` of answering correctly satisfies `0 < p ≤ 1 / 5`, truthful reporting yields a
strictly negative expected total score `combinedBinaryScore p p < 0` (so changing the answer to
ensure it is wrong and reporting `q → 0⁺` yields a strictly higher expected score `0`). -/
theorem combinedBinaryScore_lt_zero_of_le_one_fifth {p : ℝ} (hp0 : 0 < p) (hp5 : p ≤ 1 / 5) :
    combinedBinaryScore p p < 0 := by
  have hpI : p ∈ unitIoo := ⟨hp0, by linarith⟩
  have hcont : ContinuousOn scaledCombinedDiag (Set.Icc 0 (1 / 5)) := by
    refine Continuous.continuousOn ?_
    unfold scaledCombinedDiag
    fun_prop
  have hanti : StrictAntiOn scaledCombinedDiag (Set.Icc 0 (1 / 5)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 5)) hcont ?_
    intro x hx
    rw [interior_Icc] at hx
    have hxI : x ∈ unitIoo := ⟨hx.1, by linarith [hx.2]⟩
    rw [(scaledCombinedDiag_hasDerivAt hxI).deriv]
    have h1x : 0 < 1 - x := sub_pos.mpr hxI.2
    have hratio : x / (1 - x) < 1 / 4 := by
      rw [div_lt_div_iff₀ h1x (by norm_num : (0 : ℝ) < 4)]
      linarith [hx.2]
    have hlog_lt : Real.log x - Real.log (1 - x) < Real.log (1 / 4) := by
      rw [← Real.log_div hx.1.ne' h1x.ne']
      exact Real.log_lt_log (div_pos hx.1 h1x) hratio
    have hlog_quarter : Real.log (1 / 4) = -(2 * Real.log 2) := by
      have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) := by norm_num
      rw [h4, Real.log_zpow]
      push_cast
      ring
    linarith
  have hlt0 : scaledCombinedDiag p < scaledCombinedDiag 0 :=
    hanti ⟨le_rfl, by norm_num⟩ ⟨hp0.le, hp5⟩ hp0
  rw [scaledCombinedDiag_zero, scaledCombinedDiag_eq_mul_log2 hpI] at hlt0
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

/-- **Right-hand limit when forcing a wrong answer (`ms.tex:371-373`)**: when the answer is
wrong (`p = 0`) and reported confidence `q → 0⁺`, the combined score approaches `0`. -/
theorem tendsto_combinedBinaryScore_wrong_zero_right :
    Filter.Tendsto (fun q ↦ combinedBinaryScore 0 q)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have heq : (fun q ↦ combinedBinaryScore 0 q) =
      fun q ↦ -1 + Real.log (2 * (1 - q)) / Real.log 2 := by
    ext q
    simp [combinedBinaryScore_def, shannonBinaryScore_def]
  rw [heq]
  have hcont : ContinuousAt (fun q : ℝ ↦ -1 + Real.log (2 * (1 - q)) / Real.log 2) 0 := by
    refine continuousAt_const.add (ContinuousAt.div_const ?_ _)
    refine Real.continuousAt_log (by norm_num) |>.comp ?_
    fun_prop
  have hval : -1 + Real.log (2 * (1 - (0 : ℝ))) / Real.log 2 = 0 := by
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    simp [div_self hlog2]
  convert hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)) using 2
  exact hval.symm

/-- **Random self-marking expected log-probability identity (`ms.tex:379-383`)**: for every
`q ∈ unitIoo = (0, 1)`, the symmetric Shannon SAC expected score equals
`1 + selfMarkMatchLogProb p q / Real.log 2`. -/
theorem shannonBinaryScore_eq_selfMarkMatchLogProb (p : ℝ) {q : ℝ} (hq : q ∈ unitIoo) :
    symExpectedScore shannonBinaryScore p q =
      1 + selfMarkMatchLogProb p q / Real.log 2 := by
  have hq0 : q ≠ 0 := hq.1.ne'
  have h1q0 : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [symExpectedScore_def, shannonBinaryScore_def, shannonBinaryScore_def,
    selfMarkMatchLogProb_def, Real.log_mul two_ne_zero hq0, Real.log_mul two_ne_zero h1q0]
  field_simp [hlog2]
  ring

/-- **Strict propriety of the symmetric binary Shannon SAC score (`ms.tex:379-383`)**: for
`p ∈ [0, 1]` and `q ∈ unitIoo = (0, 1)`, truthful reporting `q = p` uniquely maximizes
`symExpectedScore shannonBinaryScore p q`. -/
theorem symExpectedScore_shannonBinaryScore_lt_self {p q : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq : q ∈ unitIoo) (hqp : q ≠ p) :
    symExpectedScore shannonBinaryScore p q < symExpectedScore shannonBinaryScore p p := by
  rcases eq_or_lt_of_le hp₀ with rfl | hp_pos
  · rw [shannonBinaryScore_eq_selfMarkMatchLogProb 0 hq, symExpectedScore_def,
      shannonBinaryScore_def, shannonBinaryScore_def, selfMarkMatchLogProb_def]
    have hlog1q : Real.log (1 - q) < 0 := Real.log_neg (sub_pos.mpr hq.2) (by linarith [hq.1])
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
    simp only [zero_mul, zero_add, sub_zero, mul_zero, one_mul]
    have hdiv_neg : Real.log (1 - q) / Real.log 2 < 0 := div_neg_of_neg_of_pos hlog1q hlog2_pos
    have hself : Real.log (2 * 1) / Real.log 2 = 1 := by simp [div_self hlog2_ne]
    linarith
  rcases eq_or_lt_of_le hp₁ with rfl | hp_lt1
  · rw [shannonBinaryScore_eq_selfMarkMatchLogProb 1 hq, symExpectedScore_def,
      shannonBinaryScore_def, shannonBinaryScore_def, selfMarkMatchLogProb_def]
    have hlogq : Real.log q < 0 := Real.log_neg hq.1 hq.2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
    simp only [one_mul, sub_self, zero_mul, add_zero, mul_zero]
    have hdiv_neg : Real.log q / Real.log 2 < 0 := div_neg_of_neg_of_pos hlogq hlog2_pos
    have hself : Real.log (2 * 1) / Real.log 2 = 1 := by simp [div_self hlog2_ne]
    linarith
  have hpI : p ∈ unitIoo := ⟨hp_pos, hp_lt1⟩
  rw [shannonBinaryScore_eq_selfMarkMatchLogProb p hq,
    shannonBinaryScore_eq_selfMarkMatchLogProb p hpI]
  have hlt := InformationTheory.binaryLogScoreExpected_lt_self hp₀ hp₁ hq.1 hq.2 hqp
  rw [InformationTheory.binaryLogScoreExpected_def, InformationTheory.binaryLogScoreExpected_def,
    ← selfMarkMatchLogProb_def, ← selfMarkMatchLogProb_def] at hlt
  exact add_lt_add_right (div_lt_div_of_pos_right hlt (Real.log_pos one_lt_two)) 1

/-- **Multi-choice logarithmic scoring rule (`ms.tex:394-403`)**: for `K` choices and any
subjective probability distribution `p : Fin K → ℝ` on the simplex, reporting a strictly positive
distribution `q : Fin K → ℝ` on the simplex yields expected logarithmic score at most that of
truthful reporting `q = p`. -/
theorem multichoice_logScore_le_self {K : ℕ} {p q : Fin K → ℝ}
    (hp₀ : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 < q k)
    (hp₁ : ∑ k, p k = 1) (hq₁ : ∑ k, q k = 1) :
    InformationTheory.logScoreExpected p q ≤ InformationTheory.logScoreExpected p p :=
  InformationTheory.logScoreExpected_le_self hp₀ hq hp₁ hq₁

/-- **Unique optimality on multi-choice probability simplices (`ms.tex:394-403`)**: expected
logarithmic score equality holds if and only if `q = p`. -/
theorem multichoice_logScore_eq_self_iff {K : ℕ} {p q : Fin K → ℝ}
    (hp₀ : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 < q k)
    (hp₁ : ∑ k, p k = 1) (hq₁ : ∑ k, q k = 1) :
    InformationTheory.logScoreExpected p q = InformationTheory.logScoreExpected p p ↔ q = p :=
  InformationTheory.logScoreExpected_eq_self_iff hp₀ hq hp₁ hq₁

end Section25CombinedAndSelfMark

end Papers.arxiv_2309_15822

end
