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

public import Papers.arxiv_2309_15822.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.InformationTheory.Entropy.ProperScoring
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Symmetric Self-Assessment of Confidence Scoring Rules

Formalizes Sections 1, 2.2, and 2.3 of `arXiv:2309.15822v1` under standard Lean axioms:
1. Foster's linear scoring rule $E(s) = p q + (1 - p)(-q)$ is maximized at boundary reports
   $q = 1$ for $p > 1/2$ and $q = 0$ for $p < 1/2$, hence is not incentive-compatible.
2. Question 1 (`\ref{Q1}`): no symmetric scoring rule $h(p, q) = p f(q) + (1 - p) f(1 - q)$
   satisfies Conditions `(a)` and `(b)` simultaneously on $J = (0, 1)$, because
   $h(p, p) = h(1 - p, 1 - p)$ prevents strict monotonicity on $(0, 1)$. Moreover, Condition `(a)`
   forces $f(p) = f(1/2) + \int_{1/2}^p \frac{m(t)}{t}\,dt$ for a sharp symmetric weight $m$.
3. Question 2 (`\ref{Q2}`): on $J = (1/2, 1)$, continuously differentiable symmetric scoring
   rules satisfying Conditions `(a)` and `(b)` are characterized by the integral representation
   with sharp symmetric weights $m$, exemplified by the binary Shannon information rule
   $s(q) = \log_2(2 q)$ and the quadratic Brier-type rule $s(q) = 2 q - q^2$.

## Main declarations
* `Papers.arxiv_2309_15822.foster_opt_of_gt_half`,
  `Papers.arxiv_2309_15822.foster_opt_of_lt_half`,
  `Papers.arxiv_2309_15822.foster_not_truthful_of_ne_boundary`: boundary optimality and lack of
  truthfulness for Foster's linear scoring rule.
* `Papers.arxiv_2309_15822.symExpectedScore_symm_diag`,
  `Papers.arxiv_2309_15822.not_satisfiesConditionC2_sym_unitIoo`,
  `Papers.arxiv_2309_15822.question1_no_solution`: impossibility of Question 1 on $(0, 1)$.
* `Papers.arxiv_2309_15822.sym_conditionC1_necessity`: necessity of the symmetric weight
  integral representation under Condition `(a)`.
* `Papers.arxiv_2309_15822.sym_conditionC1_sufficiency_of_sharp`,
  `Papers.arxiv_2309_15822.sym_conditionC1_sufficiency`,
  `Papers.arxiv_2309_15822.sym_diag_hasDerivAt_and_pos`,
  `Papers.arxiv_2309_15822.question2_characterization_sharp`,
  `Papers.arxiv_2309_15822.question2_sufficiency_positive`: complete classification for
  Question 2 on $J = (1/2, 1)$.
* `Papers.arxiv_2309_15822.shannonBinaryScore_satisfiesConditionC1`,
  `Papers.arxiv_2309_15822.shannonBinaryScore_satisfiesConditionC2_upperHalfIoo`,
  `Papers.arxiv_2309_15822.quadSymScore`,
  `Papers.arxiv_2309_15822.quadSymScore_satisfiesConditionC1`,
  `Papers.arxiv_2309_15822.quadSymScore_satisfiesConditionC2_upperHalfIoo`: verification of the
  binary Shannon and quadratic symmetric scoring rules.

## Source correspondence
* `ms.tex`: Section 1 (`ms.tex:120-129`), Section 2.2
  (`\ref{Q1}`, `ms.tex:196-240`), Section 2.3 (`\ref{Q2}`, `ms.tex:241-283`).
-/

public section

namespace Papers.arxiv_2309_15822

open scoped Topology Interval
open MeasureTheory Set

section FosterLinearRule

/-- Algebraic simplification of Foster's expected score $E(s) = p q + (1 - p)(-q) = (2 p - 1) q$
(`ms.tex:126`). -/
theorem fosterExpectedScore_eq (p q : ℝ) :
    fosterExpectedScore p q = (2 * p - 1) * q := by
  simp only [fosterExpectedScore_apply]
  ring

/-- For true confidence $p > 1/2$, Foster's expected score is strictly maximized on $[0, 1]$ by
reporting $q = 1$ (`ms.tex:123-129`). -/
theorem foster_opt_of_gt_half {p q : ℝ} (hp : 1 / 2 < p)
    (hq : q ∈ Icc (0 : ℝ) 1) (hq1 : q ≠ 1) :
    fosterExpectedScore p q < fosterExpectedScore p 1 := by
  rw [fosterExpectedScore_eq, fosterExpectedScore_eq]
  have h1 : 0 < 2 * p - 1 := by linarith
  have h2 : 0 < 1 - q := lt_of_le_of_ne (sub_nonneg.mpr hq.2) (sub_ne_zero.mpr hq1.symm).symm
  have hmul : 0 < (2 * p - 1) * (1 - q) := mul_pos h1 h2
  linarith

/-- For true confidence $p < 1/2$, Foster's expected score is strictly maximized on $[0, 1]$ by
reporting $q = 0$ (`ms.tex:125-129`). -/
theorem foster_opt_of_lt_half {p q : ℝ} (hp : p < 1 / 2)
    (hq : q ∈ Icc (0 : ℝ) 1) (hq0 : q ≠ 0) :
    fosterExpectedScore p q < fosterExpectedScore p 0 := by
  rw [fosterExpectedScore_eq, fosterExpectedScore_eq]
  have h1 : 0 < 1 - 2 * p := by linarith
  have h2 : 0 < q := lt_of_le_of_ne hq.1 hq0.symm
  have hmul : 0 < (1 - 2 * p) * q := mul_pos h1 h2
  linarith

/-- At $p = 1/2$, Foster's expected score is identically $0$ for every reported confidence $q$
(`ms.tex:128`). -/
theorem foster_const_of_eq_half (q : ℝ) :
    fosterExpectedScore (1 / 2) q = 0 := by
  rw [fosterExpectedScore_eq]
  ring

/-- For every interior true confidence $p \in (0, 1)$ with $p \neq 1/2$, truthful reporting $q = p$
is strictly suboptimal under Foster's linear scoring rule (`ms.tex:120-129`). -/
theorem foster_not_truthful_of_ne_boundary {p : ℝ} (hp : p ∈ unitIoo) (hp_half : p ≠ 1 / 2) :
    ∃ q ∈ Icc (0 : ℝ) 1, fosterExpectedScore p p < fosterExpectedScore p q := by
  have hp_icc : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  rcases lt_or_gt_of_ne hp_half with hlt | hgt
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, foster_opt_of_lt_half hlt hp_icc hp.1.ne'⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, foster_opt_of_gt_half hgt hp_icc hp.2.ne⟩

end FosterLinearRule

section Question1Impossibility

/-- Diagonal reflection symmetry $h(p, p) = h(1 - p, 1 - p)$ of any symmetric scoring rule
$h(p, q) = p f(q) + (1 - p) f(1 - q)$ (`ms.tex:237`). -/
theorem symExpectedScore_symm_diag (f : ℝ → ℝ) (p : ℝ) :
    symExpectedScore f p p = symExpectedScore f (1 - p) (1 - p) := by
  simp only [symExpectedScore_apply, sub_sub_cancel]
  ring

/-- No symmetric scoring rule can satisfy Condition `(b)` (`SatisfiesConditionC2`) on $J = (0, 1)$,
since $1/3 < 2/3$ yet $h(1/3, 1/3) = h(2/3, 2/3)$ (`ms.tex:237-239`). -/
theorem not_satisfiesConditionC2_sym_unitIoo (f : ℝ → ℝ) :
    ¬ SatisfiesConditionC2 (symExpectedScore f) unitIoo := by
  intro hC2
  have h13 : (1 / 3 : ℝ) ∈ unitIoo := ⟨by norm_num, by norm_num⟩
  have h23 : (2 / 3 : ℝ) ∈ unitIoo := ⟨by norm_num, by norm_num⟩
  have hlt : symExpectedScore f (1 / 3) (1 / 3) < symExpectedScore f (2 / 3) (2 / 3) :=
    hC2 h13 h23 (by norm_num)
  have heq : symExpectedScore f (1 / 3) (1 / 3) = symExpectedScore f (2 / 3) (2 / 3) := by
    rw [symExpectedScore_symm_diag]
    norm_num
  exact lt_irrefl _ (heq ▸ hlt)

/-- **Impossibility for Question 1 (`\ref{Q1}`, `ms.tex:237-239`)**: there is no function
$f : \mathbb{R} \to \mathbb{R}$ for which $h(p, q) = p f(q) + (1 - p) f(1 - q)$ satisfies both
Conditions `(a)` and `(b)` on $J = (0, 1)$. -/
theorem question1_no_solution :
    ¬ ∃ f : ℝ → ℝ,
      SatisfiesConditionC1 (symExpectedScore f) ∧
      SatisfiesConditionC2 (symExpectedScore f) unitIoo := by
  rintro ⟨f, _, hC2⟩
  exact not_satisfiesConditionC2_sym_unitIoo f hC2

private lemma hasDerivAt_one_sub (q : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) q := by
  have h := (hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)
  rw [show ((fun _ : ℝ ↦ (1 : ℝ)) - id) = fun x : ℝ ↦ 1 - x by ext x; rfl] at h
  convert h using 1
  ring

private lemma hasDerivAt_symExpectedScore {f : ℝ → ℝ} {d₁ d₂ p q : ℝ}
    (hf₁ : HasDerivAt f d₁ q) (hf₂ : HasDerivAt f d₂ (1 - q)) :
    HasDerivAt (symExpectedScore f p) (p * d₁ - (1 - p) * d₂) q := by
  have hcomp : HasDerivAt (fun x : ℝ ↦ f (1 - x)) (d₂ * (-1)) q :=
    hf₂.comp q (hasDerivAt_one_sub q)
  have h1 : HasDerivAt (fun x : ℝ ↦ p * f x) (p * d₁) q :=
    hf₁.const_mul p
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - p) * f (1 - x)) ((1 - p) * (d₂ * (-1))) q :=
    hcomp.const_mul (1 - p)
  have hsum := h1.add h2
  rw [show ((fun x : ℝ ↦ p * f x) + fun x : ℝ ↦ (1 - p) * f (1 - x)) =
      symExpectedScore f p by ext x; simp] at hsum
  convert hsum using 1
  ring

private lemma symExpectedScore_deriv_formula {m : ℝ → ℝ} (hm_sym : ∀ x ∈ unitIoo, m x = m (1 - x))
    {p q : ℝ} (hq : q ∈ unitIoo) :
    p * (m q / q) - (1 - p) * (m (1 - q) / (1 - q)) =
      m q * ((p - q) / (q * (1 - q))) := by
  have hq0 : q ≠ 0 := hq.1.ne'
  have hq1 : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
  rw [← hm_sym q hq]
  field_simp [hq0, hq1]
  ring

/-- **Necessity of the symmetric weight representation under Condition `(a)` (`ms.tex:210-235`)**:
if $f$ is $C^1$ on $(0, 1)$ and $q \mapsto p f(q) + (1 - p) f(1 - q)$ satisfies Condition `(a)`,
then $m(x) = x f'(x)$ is a sharp symmetric weight (`IsSharpSymWeight m`) and
$f(p) = f(1/2) + \int_{1/2}^p \frac{m(t)}{t}\,dt$ for all $p \in (0, 1)$. -/
theorem sym_conditionC1_necessity {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f unitIoo)
    (hC1 : SatisfiesConditionC1 (symExpectedScore f)) :
    let m : ℝ → ℝ := fun x ↦ x * deriv f x
    IsSharpSymWeight m ∧ ∀ p ∈ unitIoo, f p = f (1 / 2) + ∫ t in (1 / 2)..p, m t / t := by
  intro m
  have hf_diff : ∀ x ∈ unitIoo, DifferentiableAt ℝ f x := fun x hx ↦
    (hf.contDiffAt (isOpen_unitIoo.mem_nhds hx)).differentiableAt one_ne_zero
  have hf_deriv_cont : ContinuousOn (deriv f) unitIoo :=
    hf.continuousOn_deriv_of_isOpen isOpen_unitIoo le_rfl
  have hm_cont : ContinuousOn m unitIoo := continuousOn_id.mul hf_deriv_cont
  have hderiv_q : ∀ p ∈ unitIoo, ∀ q ∈ unitIoo,
      HasDerivAt (symExpectedScore f p) (p * deriv f q - (1 - p) * deriv f (1 - q)) q :=
    fun p _ q hq ↦
      hasDerivAt_symExpectedScore (p := p) (hf_diff q hq).hasDerivAt
        (hf_diff (1 - q) (one_sub_mem_unitIoo hq)).hasDerivAt
  have hm_sym : ∀ x ∈ unitIoo, m x = m (1 - x) := by
    intro x hx
    have hloc : IsLocalMax (symExpectedScore f x) x := by
      filter_upwards [(hC1 x hx).1] with q hq
      by_cases hqx : q = x
      · simp [hqx]
      · exact (hq hqx).le
    have hd0 := hloc.hasDerivAt_eq_zero (hderiv_q x hx x hx)
    dsimp only [m]
    linarith
  have hm_formula : ∀ p ∈ unitIoo, ∀ q ∈ unitIoo,
      HasDerivAt (symExpectedScore f p) (m q * ((p - q) / (q * (1 - q)))) q := by
    intro p hp q hq
    have hq0 : q ≠ 0 := hq.1.ne'
    have hq1 : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
    have hd1 : deriv f q = m q / q := by
      dsimp only [m]
      field_simp [hq0]
    have hd2 : deriv f (1 - q) = m (1 - q) / (1 - q) := by
      dsimp only [m]
      field_simp [hq1]
    have hd := hderiv_q p hp q hq
    rw [hd1, hd2, symExpectedScore_deriv_formula hm_sym hq] at hd
    exact hd
  have hm_nonneg : ∀ x ∈ unitIoo, 0 ≤ m x := by
    intro x hx
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ q in 𝓝 x,
        (q ≠ x → symExpectedScore f x q < symExpectedScore f x x) ∧ m q < 0 ∧ q ∈ unitIoo :=
      (hC1 x hx).1.and ((hm_cont.continuousAt (isOpen_unitIoo.mem_nhds hx)).eventually_lt
        continuousAt_const hlt |>.and (isOpen_unitIoo.mem_nhds hx))
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp hev
    set q := x + δ / 2 with hq_def
    have hxq : x < q := by linarith
    have hq_ball : q ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    have hcont_on : ContinuousOn (symExpectedScore f x) (Icc x q) := by
      intro t ht
      have ht_ball : t ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2]
      exact (hm_formula x hx t (hball ht_ball).2.2).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (symExpectedScore f x)
      (fun t ↦ m t * ((x - t) / (t * (1 - t)))) hxq hcont_on fun t ht ↦ by
      have ht_ball : t ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
        linarith [ht.2]
      exact hm_formula x hx t (hball ht_ball).2.2
    have hc_ball : c ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
      linarith [hc.2]
    have hc_data := hball hc_ball
    have hratio_neg : (x - c) / (c * (1 - c)) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hc.1)
        (mul_pos hc_data.2.2.1 (sub_pos.mpr hc_data.2.2.2))
    have hd_pos : 0 < m c * ((x - c) / (c * (1 - c))) :=
      mul_pos_of_neg_of_neg hc_data.2.1 hratio_neg
    rw [hslope] at hd_pos
    have hval_lt : symExpectedScore f x x < symExpectedScore f x q := by
      have hmul := mul_pos hd_pos (sub_pos.mpr hxq)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hxq.ne')] at hmul
      linarith
    exact not_lt_of_gt hval_lt ((hball hq_ball).1 hxq.ne')
  have hm_pos_sub : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ x ∈ Ioo a b, 0 < m x := by
    intro a b ha hab hb
    by_contra hno
    push Not at hno
    have hm_zero : ∀ x ∈ Ioo a b, m x = 0 := fun x hx ↦
      le_antisymm (hno x hx) (hm_nonneg x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    set p := (a + b) / 2 with hp_def
    have hp_ab : p ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hp : p ∈ unitIoo := ⟨by linarith [hp_ab.1], by linarith [hp_ab.2]⟩
    have hconst : ∀ y ∈ Ioo a b, symExpectedScore f p y = symExpectedScore f p p := by
      have hcont : ContinuousOn (symExpectedScore f p) (Ioo a b) := fun z hz ↦
        (hm_formula p hp z ⟨by linarith [hz.1], by linarith [hz.2]⟩).continuousAt.continuousWithinAt
      have hderiv0 : ∀ z ∈ interior (Ioo a b),
          HasDerivWithinAt (symExpectedScore f p) ((fun _ : ℝ ↦ (0 : ℝ)) z)
            (interior (Ioo a b)) z := by
        intro z hz
        rw [interior_Ioo] at hz
        have hd := (hm_formula p hp z ⟨by linarith [hz.1], by linarith [hz.2]⟩).hasDerivWithinAt
          (s := interior (Ioo a b))
        rwa [hm_zero z hz, zero_mul] at hd
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b) hcont hderiv0
        (fun _ _ ↦ le_rfl)
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo a b) hcont hderiv0
        (fun _ _ ↦ le_rfl)
      intro y hy
      rcases le_total y p with hyp | hpy
      · exact le_antisymm (hmono hy hp_ab hyp) (hanti hy hp_ab hyp)
      · exact le_antisymm (hanti hp_ab hy hpy) (hmono hp_ab hy hpy)
    set q' := (p + b) / 2 with hq'_def
    have hq'_ab : q' ∈ Ioo a b := ⟨by linarith [hp_ab.1], by linarith [hp_ab.2]⟩
    have hq'_u : q' ∈ unitIoo := ⟨by linarith [hq'_ab.1], by linarith [hq'_ab.2]⟩
    have hq'_lmax : IsLocalMaxOn (symExpectedScore f p) unitIoo q' := by
      have hloc : IsLocalMax (symExpectedScore f p) q' := by
        filter_upwards [(isOpen_Ioo (a := a) (b := b)).mem_nhds hq'_ab] with y hy
        rw [hconst y hy, hconst q' hq'_ab]
      exact hloc.isLocalMaxOn unitIoo
    have hq'_eq : q' = p := (hC1 p hp).2 q' hq'_u hq'_lmax
    linarith [hp_ab.2]
  refine ⟨⟨hm_cont, hm_sym, hm_nonneg, hm_pos_sub⟩, fun p hp ↦ ?_⟩
  have hhalf : (1 / 2 : ℝ) ∈ unitIoo := ⟨by norm_num, by norm_num⟩
  have huIcc : uIcc (1 / 2) p ⊆ unitIoo := convex_unitIoo.ordConnected.uIcc_subset hhalf hp
  have hint_eq : ∫ t in (1 / 2)..p, m t / t = f p - f (1 / 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) ?_
    · have ht_u : t ∈ unitIoo := huIcc ht
      have ht0 : t ≠ 0 := ht_u.1.ne'
      have hmt : m t / t = deriv f t := by
        dsimp only [m]
        field_simp [ht0]
      rw [hmt]
      exact (hf_diff t ht_u).hasDerivAt
    · exact (hm_cont.div continuousOn_id fun t ht ↦ ht.1.ne').mono huIcc |>.intervalIntegrable
  linarith

end Question1Impossibility

section Question2Classification

private lemma hasDerivAt_integral_div {m : ℝ → ℝ} (hm_cont : ContinuousOn m unitIoo) (c : ℝ)
    {x : ℝ} (hx : x ∈ unitIoo) :
    HasDerivAt (fun p ↦ c + ∫ t in (1 / 2)..p, m t / t) (m x / x) x := by
  have hhalf : (1 / 2 : ℝ) ∈ unitIoo := ⟨by norm_num, by norm_num⟩
  have hg_cont : ContinuousOn (fun t ↦ m t / t) unitIoo :=
    hm_cont.div continuousOn_id fun t ht ↦ ht.1.ne'
  have huIcc : uIcc (1 / 2) x ⊆ unitIoo := convex_unitIoo.ordConnected.uIcc_subset hhalf hx
  have hg_at : ContinuousAt (fun t ↦ m t / t) x :=
    hg_cont.continuousAt (isOpen_unitIoo.mem_nhds hx)
  have hg_meas : StronglyMeasurableAtFilter (fun t ↦ m t / t) (𝓝 x) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_unitIoo
      (fun y hy ↦ hg_cont.continuousAt (isOpen_unitIoo.mem_nhds hy)) x hx
  have hint := intervalIntegral.integral_hasDerivAt_right
    ((hg_cont.mono huIcc).intervalIntegrable) hg_meas hg_at
  simpa using hint.const_add c

private lemma symExpectedScore_strictMono_Ioc {f m : ℝ → ℝ} (hm : IsSharpSymWeight m)
    (hf : ∀ x ∈ unitIoo, HasDerivAt f (m x / x) x) {p : ℝ} (hp : p ∈ unitIoo) :
    StrictMonoOn (symExpectedScore f p) (Ioc 0 p) := by
  have hd : ∀ q ∈ unitIoo,
      HasDerivAt (symExpectedScore f p) (m q * ((p - q) / (q * (1 - q)))) q := by
    intro q hq
    have h := hasDerivAt_symExpectedScore (p := p) (hf q hq) (hf (1 - q) (one_sub_mem_unitIoo hq))
    rwa [symExpectedScore_deriv_formula hm.2.1 hq] at h
  intro a ha b hb hab
  have ha_u : a ∈ unitIoo := ⟨ha.1, lt_of_le_of_lt ha.2 hp.2⟩
  have hb_u : b ∈ unitIoo := ⟨hb.1, lt_of_le_of_lt hb.2 hp.2⟩
  have hsub_u : Icc a b ⊆ unitIoo := convex_unitIoo.ordConnected.out ha_u hb_u
  have hmono : MonotoneOn (symExpectedScore f p) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (f' := fun t ↦ m t * ((p - t) / (t * (1 - t)))) ?_ ?_ ?_
    · exact fun t ht ↦ (hd t (hsub_u ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t (hsub_u ⟨ht.1.le, ht.2.le⟩)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_u : t ∈ unitIoo := hsub_u ⟨ht.1.le, ht.2.le⟩
      exact mul_nonneg (hm.2.2.1 t ht_u)
        (div_nonneg (sub_nonneg.mpr (ht.2.le.trans hb.2)) (mul_pos ht_u.1 (sub_pos.mpr ht_u.2)).le)
  have hle : symExpectedScore f p a ≤ symExpectedScore f p b :=
    hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨c, hc, hmc_pos⟩ := hm.2.2.2 a b ha.1.le hab (hb.2.trans hp.2.le)
  have hc_u : c ∈ unitIoo := ⟨by linarith [ha.1, hc.1], by linarith [hb.2, hp.2, hc.2]⟩
  have hconst : ∀ t ∈ Icc a b, symExpectedScore f p t = symExpectedScore f p a := by
    intro t ht
    exact le_antisymm (heq ▸ hmono ht ⟨hab.le, le_rfl⟩ ht.2) (hmono ⟨le_rfl, hab.le⟩ ht ht.1)
  have hev_eq : symExpectedScore f p =ᶠ[𝓝 c] fun _ ↦ symExpectedScore f p a := by
    filter_upwards [(isOpen_Ioo (a := a) (b := b)).mem_nhds hc] with t ht
    exact hconst t ⟨ht.1.le, ht.2.le⟩
  have hd0 : deriv (symExpectedScore f p) c = 0 := by
    rw [hev_eq.deriv_eq, deriv_const]
  have hdc : deriv (symExpectedScore f p) c = m c * ((p - c) / (c * (1 - c))) :=
    (hd c hc_u).deriv
  have hpos : 0 < m c * ((p - c) / (c * (1 - c))) :=
    mul_pos hmc_pos
      (div_pos (sub_pos.mpr (lt_of_lt_of_le hc.2 hb.2)) (mul_pos hc_u.1 (sub_pos.mpr hc_u.2)))
  linarith

private lemma symExpectedScore_strictAnti_Ico {f m : ℝ → ℝ} (hm : IsSharpSymWeight m)
    (hf : ∀ x ∈ unitIoo, HasDerivAt f (m x / x) x) {p : ℝ} (hp : p ∈ unitIoo) :
    StrictAntiOn (symExpectedScore f p) (Ico p 1) := by
  have hd : ∀ q ∈ unitIoo,
      HasDerivAt (symExpectedScore f p) (m q * ((p - q) / (q * (1 - q)))) q := by
    intro q hq
    have h := hasDerivAt_symExpectedScore (p := p) (hf q hq) (hf (1 - q) (one_sub_mem_unitIoo hq))
    rwa [symExpectedScore_deriv_formula hm.2.1 hq] at h
  intro a ha b hb hab
  have ha_u : a ∈ unitIoo := ⟨lt_of_lt_of_le hp.1 ha.1, ha.2⟩
  have hb_u : b ∈ unitIoo := ⟨lt_of_lt_of_le hp.1 hb.1, hb.2⟩
  have hsub_u : Icc a b ⊆ unitIoo := convex_unitIoo.ordConnected.out ha_u hb_u
  have hanti : AntitoneOn (symExpectedScore f p) (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (f' := fun t ↦ m t * ((p - t) / (t * (1 - t)))) ?_ ?_ ?_
    · exact fun t ht ↦ (hd t (hsub_u ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t (hsub_u ⟨ht.1.le, ht.2.le⟩)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_u : t ∈ unitIoo := hsub_u ⟨ht.1.le, ht.2.le⟩
      exact mul_nonpos_of_nonneg_of_nonpos (hm.2.2.1 t ht_u)
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha.1.trans ht.1.le))
          (mul_pos ht_u.1 (sub_pos.mpr ht_u.2)).le)
  have hle : symExpectedScore f p b ≤ symExpectedScore f p a :=
    hanti ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨c, hc, hmc_pos⟩ := hm.2.2.2 a b (hp.1.le.trans ha.1) hab hb.2.le
  have hc_u : c ∈ unitIoo := ⟨by linarith [hp.1, ha.1, hc.1], by linarith [hb.2, hc.2]⟩
  have hconst : ∀ t ∈ Icc a b, symExpectedScore f p t = symExpectedScore f p a := by
    intro t ht
    exact le_antisymm (hanti ⟨le_rfl, hab.le⟩ ht ht.1) (heq ▸ hanti ht ⟨hab.le, le_rfl⟩ ht.2)
  have hev_eq : symExpectedScore f p =ᶠ[𝓝 c] fun _ ↦ symExpectedScore f p a := by
    filter_upwards [(isOpen_Ioo (a := a) (b := b)).mem_nhds hc] with t ht
    exact hconst t ⟨ht.1.le, ht.2.le⟩
  have hd0 : deriv (symExpectedScore f p) c = 0 := by
    rw [hev_eq.deriv_eq, deriv_const]
  have hdc : deriv (symExpectedScore f p) c = m c * ((p - c) / (c * (1 - c))) :=
    (hd c hc_u).deriv
  have hneg : m c * ((p - c) / (c * (1 - c))) < 0 :=
    mul_neg_of_pos_of_neg hmc_pos
      (div_neg_of_neg_of_pos (sub_neg.mpr (lt_of_le_of_lt ha.1 hc.1))
        (mul_pos hc_u.1 (sub_pos.mpr hc_u.2)))
  linarith

/-- **Sufficiency of sharp symmetric weights for Condition `(a)` (`ms.tex:232-235`,
`ms.tex:278-282`)**: for any `IsSharpSymWeight m` and constant `c : ℝ`, the function
$f(p) = c + \int_{1/2}^p \frac{m(t)}{t}\,dt$ is $C^1$ on $(0, 1)$ and satisfies
Condition `(a)` (`SatisfiesConditionC1`). -/
theorem sym_conditionC1_sufficiency_of_sharp {m : ℝ → ℝ} (hm : IsSharpSymWeight m) (c : ℝ) :
    let f : ℝ → ℝ := fun p ↦ c + ∫ t in (1 / 2)..p, m t / t
    ContDiffOn ℝ 1 f unitIoo ∧ SatisfiesConditionC1 (symExpectedScore f) := by
  intro f
  have hf_deriv : ∀ x ∈ unitIoo, HasDerivAt f (m x / x) x :=
    fun x hx ↦ hasDerivAt_integral_div hm.1 c hx
  have hf_c1 : ContDiffOn ℝ 1 f unitIoo := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_unitIoo]
    refine ⟨fun x hx ↦ (hf_deriv x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by norm_num), ?_⟩
    exact (contDiffOn_zero (𝕜 := ℝ)).mpr
      ((hm.1.div continuousOn_id (fun t ht ↦ ht.1.ne')).congr fun x hx ↦ (hf_deriv x hx).deriv)
  refine ⟨hf_c1, fun p hp ↦ ⟨?_, ?_⟩⟩
  · filter_upwards [isOpen_unitIoo.mem_nhds hp] with q hq hqp
    rcases lt_or_gt_of_ne hqp with hlt | hgt
    · exact symExpectedScore_strictMono_Ioc hm hf_deriv hp ⟨hq.1, hlt.le⟩ ⟨hp.1, le_rfl⟩ hlt
    · exact symExpectedScore_strictAnti_Ico hm hf_deriv hp ⟨le_rfl, hp.2⟩ ⟨hgt.le, hq.2⟩ hgt
  · intro q' hq' hmax
    by_contra hne
    have hmax' : ∀ᶠ y in 𝓝 q', symExpectedScore f p y ≤ symExpectedScore f p q' := by
      rwa [IsLocalMaxOn, nhdsWithin_eq_nhds.mpr (isOpen_unitIoo.mem_nhds hq')] at hmax
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨δ, hδ_pos, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp hmax'
      set y := min ((q' + p) / 2) (q' + δ / 2)
      have hq'y : q' < y := lt_min (by linarith) (by linarith)
      have hyp : y < p := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hy_ball : y ∈ Metric.ball q' δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq'y)]
        linarith [min_le_right ((q' + p) / 2) (q' + δ / 2)]
      have hstrict := symExpectedScore_strictMono_Ioc hm hf_deriv hp
        ⟨hq'.1, hlt.le⟩ ⟨hq'.1.trans hq'y, hyp.le⟩ hq'y
      exact not_lt_of_ge (hball hy_ball) hstrict
    · obtain ⟨δ, hδ_pos, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp hmax'
      set y := max ((p + q') / 2) (q' - δ / 2)
      have hyq' : y < q' := max_lt (by linarith) (by linarith)
      have hpy : p < y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hy_ball : y ∈ Metric.ball q' δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hyq')]
        linarith [le_max_right ((p + q') / 2) (q' - δ / 2)]
      have hstrict := symExpectedScore_strictAnti_Ico hm hf_deriv hp
        ⟨hpy.le, hyq'.trans hq'.2⟩ ⟨hgt.le, hq'.2⟩ hyq'
      exact not_lt_of_ge (hball hy_ball) hstrict

/-- **Sufficiency of positive symmetric weights for Condition `(a)` (`ms.tex:232-235`,
`ms.tex:278-282`)**: corollary of `sym_conditionC1_sufficiency_of_sharp` for `IsValidSymWeight`. -/
theorem sym_conditionC1_sufficiency {m : ℝ → ℝ} (hm : IsValidSymWeight m) (c : ℝ) :
    let f : ℝ → ℝ := fun p ↦ c + ∫ t in (1 / 2)..p, m t / t
    ContDiffOn ℝ 1 f unitIoo ∧ SatisfiesConditionC1 (symExpectedScore f) :=
  sym_conditionC1_sufficiency_of_sharp hm.isSharpSymWeight c

/-- **Diagonal derivative and strict monotonicity on $J = (1/2, 1)$ (`ms.tex:263-276`)**:
for any `IsSharpSymWeight m` and $f(p) = c + \int_{1/2}^p \frac{m(t)}{t}\,dt$, the diagonal score
$p \mapsto h(p, p)$ has derivative $f(p) - f(1 - p) = \int_{1 - p}^p \frac{m(t)}{t}\,dt > 0$ at
every $p \in (1/2, 1)$, hence satisfies Condition `(b)` on $J = (1/2, 1)$. -/
theorem sym_diag_hasDerivAt_and_pos {m : ℝ → ℝ} (hm : IsSharpSymWeight m) (c : ℝ) :
    let f : ℝ → ℝ := fun p ↦ c + ∫ t in (1 / 2)..p, m t / t
    (∀ p ∈ upperHalfIoo,
      HasDerivAt (fun x ↦ symExpectedScore f x x) (f p - f (1 - p)) p ∧
      f p - f (1 - p) = ∫ t in (1 - p)..p, m t / t ∧
      0 < f p - f (1 - p)) ∧
    SatisfiesConditionC2 (symExpectedScore f) upperHalfIoo := by
  intro f
  have hf_deriv : ∀ x ∈ unitIoo, HasDerivAt f (m x / x) x :=
    fun x hx ↦ hasDerivAt_integral_div hm.1 c hx
  have hg_cont : ContinuousOn (fun t ↦ m t / t) unitIoo :=
    hm.1.div continuousOn_id fun t ht ↦ ht.1.ne'
  have hdiag : ∀ p ∈ upperHalfIoo,
      HasDerivAt (fun x ↦ symExpectedScore f x x) (f p - f (1 - p)) p ∧
      f p - f (1 - p) = ∫ t in (1 - p)..p, m t / t ∧
      0 < f p - f (1 - p) := by
    intro p hp
    have hp_u : p ∈ unitIoo := ⟨by linarith [hp.1], hp.2⟩
    have h1p_u : 1 - p ∈ unitIoo := one_sub_mem_unitIoo hp_u
    have hp0 : p ≠ 0 := hp_u.1.ne'
    have h1p0 : 1 - p ≠ 0 := h1p_u.1.ne'
    have hd1 : HasDerivAt (fun x : ℝ ↦ x * f x) (1 * f p + p * (m p / p)) p :=
      (hasDerivAt_id p).mul (hf_deriv p hp_u)
    have hsub := hasDerivAt_one_sub p
    have hcomp : HasDerivAt (fun x : ℝ ↦ f (1 - x)) ((m (1 - p) / (1 - p)) * (-1)) p :=
      (hf_deriv (1 - p) h1p_u).comp p hsub
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x) * f (1 - x))
        ((-1) * f (1 - p) + (1 - p) * ((m (1 - p) / (1 - p)) * (-1))) p :=
      hsub.mul hcomp
    have hd_sum : HasDerivAt (fun x ↦ symExpectedScore f x x) (f p - f (1 - p)) p := by
      have hadd := hd1.add hd2
      rw [show ((fun x : ℝ ↦ x * f x) + fun x : ℝ ↦ (1 - x) * f (1 - x)) =
          fun x ↦ symExpectedScore f x x by ext x; simp] at hadd
      convert hadd using 1
      rw [← hm.2.1 p hp_u]
      have hmp : p * (m p / p) = m p := mul_div_cancel₀ _ hp0
      have hm1p : (1 - p) * (m p / (1 - p) * -1) = -m p := by
        field_simp [h1p0]
      linarith
    have hhalf : (1 / 2 : ℝ) ∈ unitIoo := ⟨by norm_num, by norm_num⟩
    have h_int1 : IntervalIntegrable (fun t ↦ m t / t) volume (1 - p) (1 / 2) :=
      (hg_cont.mono (convex_unitIoo.ordConnected.uIcc_subset h1p_u hhalf)).intervalIntegrable
    have h_int2 : IntervalIntegrable (fun t ↦ m t / t) volume (1 / 2) p :=
      (hg_cont.mono (convex_unitIoo.ordConnected.uIcc_subset hhalf hp_u)).intervalIntegrable
    have hdiff_int : f p - f (1 - p) = ∫ t in (1 - p)..p, m t / t := by
      dsimp only [f]
      have hsymm : ∫ t in (1 - p)..(1 / 2), m t / t = -∫ t in (1 / 2)..(1 - p), m t / t :=
        intervalIntegral.integral_symm _ _
      linarith [intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2]
    have h1p_lt_p : 1 - p < p := by linarith [hp.1]
    have hIcc_u : Icc (1 - p) p ⊆ unitIoo := convex_unitIoo.ordConnected.out h1p_u hp_u
    have hpos : 0 < f p - f (1 - p) := by
      rw [hdiff_int]
      refine intervalIntegral.integral_pos h1p_lt_p (hg_cont.mono hIcc_u)
        (fun t ht ↦ div_nonneg (hm.2.2.1 t (hIcc_u (Ioc_subset_Icc_self ht)))
          (hIcc_u (Ioc_subset_Icc_self ht)).1.le) ?_
      obtain ⟨t₀, ht₀, hm_pos⟩ := hm.2.2.2 (1 - p) p h1p_u.1.le h1p_lt_p hp.2.le
      exact ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩, div_pos hm_pos (hIcc_u ⟨ht₀.1.le, ht₀.2.le⟩).1⟩
    exact ⟨hd_sum, hdiff_int, hpos⟩
  refine ⟨hdiag, ?_⟩
  refine strictMonoOn_of_hasDerivWithinAt_pos convex_upperHalfIoo
    (f' := fun x ↦ f x - f (1 - x)) ?_ ?_ ?_
  · exact fun p hp ↦ (hdiag p hp).1.continuousAt.continuousWithinAt
  · intro p hp
    rw [isOpen_upperHalfIoo.interior_eq] at hp
    exact (hdiag p hp).1.hasDerivWithinAt
  · intro p hp
    rw [isOpen_upperHalfIoo.interior_eq] at hp
    exact (hdiag p hp).2.2

/-- **Complete sharp characterization for Question 2 (`\ref{Q2}`, `ms.tex:241-283`)**:
a function $f : \mathbb{R} \to \mathbb{R}$ is $C^1$ on $(0, 1)$ and makes
$h(p, q) = p f(q) + (1 - p) f(1 - q)$ satisfy Condition `(a)` on $(0, 1)$ and Condition `(b)` on
$J = (1/2, 1)$ if and only if $f(p) = c + \int_{1/2}^p \frac{m(t)}{t}\,dt$ on $(0, 1)$ for some
sharp symmetric weight $m$ (`IsSharpSymWeight m`) and constant $c \in \mathbb{R}$. -/
theorem question2_characterization_sharp (f : ℝ → ℝ) :
    (ContDiffOn ℝ 1 f unitIoo ∧
      SatisfiesConditionC1 (symExpectedScore f) ∧
      SatisfiesConditionC2 (symExpectedScore f) upperHalfIoo) ↔
    ∃ (m : ℝ → ℝ) (c : ℝ),
      IsSharpSymWeight m ∧
      ∀ p ∈ unitIoo, f p = c + ∫ t in (1 / 2)..p, m t / t := by
  constructor
  · rintro ⟨hf, hC1, _⟩
    obtain ⟨hm, hrepr⟩ := sym_conditionC1_necessity hf hC1
    exact ⟨fun x ↦ x * deriv f x, f (1 / 2), hm, hrepr⟩
  · rintro ⟨m, c, hm, hrepr⟩
    set f₀ : ℝ → ℝ := fun p ↦ c + ∫ t in (1 / 2)..p, m t / t
    obtain ⟨hf₀_c1, hf₀_C1⟩ := sym_conditionC1_sufficiency_of_sharp hm c
    have hf₀_C2 : SatisfiesConditionC2 (symExpectedScore f₀) upperHalfIoo :=
      (sym_diag_hasDerivAt_and_pos hm c).2
    have hscore_eq : ∀ p ∈ unitIoo, ∀ q ∈ unitIoo,
        symExpectedScore f p q = symExpectedScore f₀ p q := by
      intro p _ q hq
      simp only [symExpectedScore_apply, hrepr q hq, hrepr (1 - q) (one_sub_mem_unitIoo hq), f₀]
    refine ⟨hf₀_c1.congr hrepr, fun p hp ↦ ⟨?_, ?_⟩, ?_⟩
    · filter_upwards [isOpen_unitIoo.mem_nhds hp, (hf₀_C1 p hp).1] with q hq hlt hqp
      rw [hscore_eq p hp q hq, hscore_eq p hp p hp]
      exact hlt hqp
    · intro q' hq' hmax
      refine (hf₀_C1 p hp).2 q' hq' ?_
      have hmax' : ∀ᶠ y in 𝓝 q', symExpectedScore f p y ≤ symExpectedScore f p q' := by
        rwa [IsLocalMaxOn, nhdsWithin_eq_nhds.mpr (isOpen_unitIoo.mem_nhds hq')] at hmax
      rw [IsLocalMaxOn, nhdsWithin_eq_nhds.mpr (isOpen_unitIoo.mem_nhds hq')]
      filter_upwards [isOpen_unitIoo.mem_nhds hq', hmax'] with y hy hle
      rwa [← hscore_eq p hp y hy, ← hscore_eq p hp q' hq']
    · intro a ha b hb hab
      dsimp only
      have ha_u : a ∈ unitIoo := ⟨by linarith [ha.1], ha.2⟩
      have hb_u : b ∈ unitIoo := ⟨by linarith [hb.1], hb.2⟩
      rw [hscore_eq a ha_u a ha_u, hscore_eq b hb_u b hb_u]
      exact hf₀_C2 ha hb hab

/-- **Sufficiency for Question 2 under positive weights (`ms.tex:278-282`)**:
for any `IsValidSymWeight m` and constant `c : ℝ`, $f(p) = c + \int_{1/2}^p \frac{m(t)}{t}\,dt$
is $C^1$ on $(0, 1)$ and satisfies Conditions `(a)` on $(0, 1)$ and `(b)` on $J = (1/2, 1)$. -/
theorem question2_sufficiency_positive {m : ℝ → ℝ} (hm : IsValidSymWeight m) (c : ℝ) :
    let f : ℝ → ℝ := fun p ↦ c + ∫ t in (1 / 2)..p, m t / t
    ContDiffOn ℝ 1 f unitIoo ∧
      SatisfiesConditionC1 (symExpectedScore f) ∧
      SatisfiesConditionC2 (symExpectedScore f) upperHalfIoo :=
  ⟨(sym_conditionC1_sufficiency hm c).1, (sym_conditionC1_sufficiency hm c).2,
    (sym_diag_hasDerivAt_and_pos hm.isSharpSymWeight c).2⟩

end Question2Classification

section Examples

/-- Closed-form expected score for the binary Shannon information scoring rule
$s(q) = \log_2(2 q)$ (`ms.tex:215-216`, `ms.tex:246-247`):
$$h(p, q) = \frac{p \log q + (1 - p) \log(1 - q) + \log 2}{\log 2}$$
for $q \in (0, 1)$. -/
theorem symExpectedScore_shannonBinaryScore (p : ℝ) {q : ℝ} (hq : q ∈ unitIoo) :
    symExpectedScore shannonBinaryScore p q =
      (p * Real.log q + (1 - p) * Real.log (1 - q) + Real.log 2) / Real.log 2 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  simp only [symExpectedScore_apply, shannonBinaryScore_def]
  rw [Real.log_mul two_ne_zero hq.1.ne', Real.log_mul two_ne_zero h1q.ne']
  ring

private lemma isValidSymWeight_const_inv_log2 :
    IsValidSymWeight (fun _ : ℝ ↦ 1 / Real.log 2) :=
  ⟨continuousOn_const, fun _ _ ↦ rfl, fun _ _ ↦ one_div_pos.mpr (Real.log_pos one_lt_two)⟩

private lemma shannonBinaryScore_eq_integral {p : ℝ} (hp : p ∈ unitIoo) :
    shannonBinaryScore p = 0 + ∫ t in (1 / 2)..p, (1 / Real.log 2) / t := by
  have hhalf : (1 / 2 : ℝ) ∈ unitIoo := ⟨by norm_num, by norm_num⟩
  have huIcc : uIcc (1 / 2) p ⊆ unitIoo := convex_unitIoo.ordConnected.uIcc_subset hhalf hp
  have hint : ∫ t in (1 / 2)..p, (1 / Real.log 2) / t =
      shannonBinaryScore p - shannonBinaryScore (1 / 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) ?_
    · have ht_u : t ∈ unitIoo := huIcc ht
      have h2t : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (2 * x)) ((2 * t)⁻¹ * 2) t :=
        (Real.hasDerivAt_log (mul_pos two_pos ht_u.1).ne').comp t h2t
      have hdiv : HasDerivAt shannonBinaryScore (((2 * t)⁻¹ * 2) / Real.log 2) t := by
        have hfun : (fun x : ℝ ↦ Real.log (2 * x) / Real.log 2) = shannonBinaryScore := by
          ext x
          simp [shannonBinaryScore_def]
        rw [← hfun]
        exact hlog.div_const (Real.log 2)
      convert hdiv using 1
      have ht0 : t ≠ 0 := ht_u.1.ne'
      field_simp [ht0]
    · exact (continuousOn_const.div continuousOn_id fun t (ht : t ∈ unitIoo) ↦ ht.1.ne').mono
        huIcc |>.intervalIntegrable
  have hhalf_val : shannonBinaryScore (1 / 2) = 0 := by
    simp [shannonBinaryScore_def]
  linarith

/-- Smoothness (`ContDiffOn ℝ 1`) of `shannonBinaryScore` on $(0, 1)$. -/
theorem shannonBinaryScore_contDiffOn :
    ContDiffOn ℝ 1 shannonBinaryScore unitIoo :=
  ((question2_characterization_sharp shannonBinaryScore).mpr
    ⟨_, 0, isValidSymWeight_const_inv_log2.isSharpSymWeight,
      fun _ hp ↦ shannonBinaryScore_eq_integral hp⟩).1

/-- Example 1 (`ms.tex:215-216`, `ms.tex:245-248`): the binary Shannon information scoring rule
$s(q) = \log_2(2 q)$ satisfies Condition `(a)` (`SatisfiesConditionC1`). -/
theorem shannonBinaryScore_satisfiesConditionC1 :
    SatisfiesConditionC1 (symExpectedScore shannonBinaryScore) :=
  ((question2_characterization_sharp shannonBinaryScore).mpr
    ⟨_, 0, isValidSymWeight_const_inv_log2.isSharpSymWeight,
      fun _ hp ↦ shannonBinaryScore_eq_integral hp⟩).2.1

/-- Example 1 (`ms.tex:245-248`): the binary Shannon information scoring rule $s(q) = \log_2(2 q)$
satisfies Condition `(b)` (`SatisfiesConditionC2`) on $J = (1/2, 1)$. -/
theorem shannonBinaryScore_satisfiesConditionC2_upperHalfIoo :
    SatisfiesConditionC2 (symExpectedScore shannonBinaryScore) upperHalfIoo :=
  ((question2_characterization_sharp shannonBinaryScore).mpr
    ⟨_, 0, isValidSymWeight_const_inv_log2.isSharpSymWeight,
      fun _ hp ↦ shannonBinaryScore_eq_integral hp⟩).2.2

/-- Quadratic symmetric scoring function $s(q) = 2 q - q^2$ arising from the symmetric weight
$m(q) = 2 q (1 - q)$ (`ms.tex:248-257`). -/
@[expose] def quadSymScore (q : ℝ) : ℝ :=
  2 * q - q ^ 2

/-- Unfolding lemma for `quadSymScore`. -/
lemma quadSymScore_def (q : ℝ) :
    quadSymScore q = 2 * q - q ^ 2 :=
  rfl

/-- Evaluation lemma for `quadSymScore`. -/
@[simp] lemma quadSymScore_apply (q : ℝ) :
    quadSymScore q = 2 * q - q ^ 2 :=
  rfl

/-- Closed-form expected score for the quadratic symmetric scoring rule $s(q) = 2 q - q^2$
(`ms.tex:248-249`):
$$h(p, q) = -p (1 - q)^2 - (1 - p) q^2 + 1.$$ -/
theorem symExpectedScore_quadSymScore (p q : ℝ) :
    symExpectedScore quadSymScore p q = -p * (1 - q) ^ 2 - (1 - p) * q ^ 2 + 1 := by
  simp only [symExpectedScore_apply, quadSymScore_apply]
  ring

private lemma isValidSymWeight_quad :
    IsValidSymWeight (fun q : ℝ ↦ 2 * q * (1 - q)) := by
  refine ⟨by fun_prop, fun x _ ↦ by ring, fun x hx ↦ ?_⟩
  exact mul_pos (mul_pos two_pos hx.1) (sub_pos.mpr hx.2)

private lemma quadSymScore_eq_integral {p : ℝ} (hp : p ∈ unitIoo) :
    quadSymScore p = (3 / 4 : ℝ) + ∫ t in (1 / 2)..p, (2 * t * (1 - t)) / t := by
  have hhalf : (1 / 2 : ℝ) ∈ unitIoo := ⟨by norm_num, by norm_num⟩
  have huIcc : uIcc (1 / 2) p ⊆ unitIoo := convex_unitIoo.ordConnected.uIcc_subset hhalf hp
  have hint : ∫ t in (1 / 2)..p, (2 * t * (1 - t)) / t =
      quadSymScore p - quadSymScore (1 / 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) ?_
    · have ht_u : t ∈ unitIoo := huIcc ht
      have ht0 : t ≠ 0 := ht_u.1.ne'
      have hd : HasDerivAt quadSymScore (2 - 2 * t) t := by
        have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
          simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
        have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        have hsub := h1.sub h2
        rw [show ((fun x : ℝ ↦ 2 * x) - fun x : ℝ ↦ x ^ 2) = quadSymScore by ext x; simp] at hsub
        convert hsub using 1
      convert hd using 1
      field_simp [ht0]
    · exact ((by fun_prop : ContinuousOn (fun t : ℝ ↦ 2 * t * (1 - t)) unitIoo).div
        continuousOn_id fun t (ht : t ∈ unitIoo) ↦ ht.1.ne').mono huIcc |>.intervalIntegrable
  have hhalf_val : quadSymScore (1 / 2) = 3 / 4 := by
    simp [quadSymScore_apply]
    norm_num
  linarith

/-- Smoothness (`ContDiffOn ℝ 1`) of `quadSymScore` on $(0, 1)$. -/
theorem quadSymScore_contDiffOn :
    ContDiffOn ℝ 1 quadSymScore unitIoo :=
  ((question2_characterization_sharp quadSymScore).mpr
    ⟨_, 3 / 4, isValidSymWeight_quad.isSharpSymWeight,
      fun _ hp ↦ quadSymScore_eq_integral hp⟩).1

/-- Example 2 (`ms.tex:248-250`): the quadratic symmetric scoring rule $s(q) = 2 q - q^2$
satisfies Condition `(a)` (`SatisfiesConditionC1`). -/
theorem quadSymScore_satisfiesConditionC1 :
    SatisfiesConditionC1 (symExpectedScore quadSymScore) :=
  ((question2_characterization_sharp quadSymScore).mpr
    ⟨_, 3 / 4, isValidSymWeight_quad.isSharpSymWeight,
      fun _ hp ↦ quadSymScore_eq_integral hp⟩).2.1

/-- Example 2 (`ms.tex:248-250`): the quadratic symmetric scoring rule $s(q) = 2 q - q^2$
satisfies Condition `(b)` (`SatisfiesConditionC2`) on $J = (1/2, 1)$. -/
theorem quadSymScore_satisfiesConditionC2_upperHalfIoo :
    SatisfiesConditionC2 (symExpectedScore quadSymScore) upperHalfIoo :=
  ((question2_characterization_sharp quadSymScore).mpr
    ⟨_, 3 / 4, isValidSymWeight_quad.isSharpSymWeight,
      fun _ hp ↦ quadSymScore_eq_integral hp⟩).2.2

end Examples

end Papers.arxiv_2309_15822

end
