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

public import Papers.arxiv_2310_16501.MainExample

/-!
# Stochastic Nash Equilibrium: Appendix Example A1 and Regime Witnesses

Exact formalization of Appendix Example A1 (Eq. A26–A30) in `arXiv:2310.16501v1`, including the
unique weak SNE $\hat{v} = 1 / (1 + r)$, the exact stability index $D$ (with the $(r + 1)^2$
factor), explicit formulas for $F(u, v)$ and $\phi(v)$, the $D = 0$ degenerate line, and
explicit non-vacuity witnesses for all four regimes depicted in Figure A1(a)–(d).
-/

namespace Papers.arxiv_2310_16501

open MeasureTheory ProbabilityTheory Set

public section

section ExampleA1

/-- Random payoff matrix of Example A1 (Eq. A26):
$\mathbf{A}(t) = \begin{pmatrix} c + r\eta_t & b \\ c & b + \eta_t \end{pmatrix}$. -/
noncomputable def exA1Payoff (b c r s : ℝ) (ω : Bool) : PayoffMatrix2 :=
  let η : ℝ := cond ω s (-s)
  Matrix.of ![![c + r * η, b], ![c, b + η]]

@[simp]
lemma exA1Payoff_apply (b c r s : ℝ) (ω : Bool) :
    exA1Payoff b c r s ω 0 0 = c + r * cond ω s (-s) ∧
      exA1Payoff b c r s ω 0 1 = b ∧
      exA1Payoff b c r s ω 1 0 = c ∧
      exA1Payoff b c r s ω 1 1 = b + cond ω s (-s) := by
  simp [exA1Payoff]

lemma exA1_measurable (b c r s : ℝ) : MeasurablePayoff (exA1Payoff b c r s) := by
  rw [measurablePayoff_iff]
  intro i j
  exact measurable_of_countable _

lemma exA1_bounded {b c r s : ℝ} (hb : 0 < b) (hc : 0 < c) (hr : 0 < r)
    (hs0 : 0 < s) (hsb : s < b) (hsc : s < c / r) :
    IsUniformlyBoundedPos (exA1Payoff b c r s)
      (min (min (c - r * s) c) (min b (b - s)))
      (max (max (c + r * s) c) (max b (b + s))) := by
  have hrs : r * s < c := (lt_div_iff₀' hr).mp hsc
  have hlo : 0 < min (min (c - r * s) c) (min b (b - s)) := by
    refine lt_min (lt_min (by linarith) hc) (lt_min hb (by linarith))
  rw [isUniformlyBoundedPos_iff]
  refine ⟨hlo, fun ω i j ↦ ?_⟩
  have h0 : min (min (c - r * s) c) (min b (b - s)) ≤ c - r * s :=
    (min_le_left _ _).trans (min_le_left _ _)
  have h1 : min (min (c - r * s) c) (min b (b - s)) ≤ c :=
    (min_le_left _ _).trans (min_le_right _ _)
  have h2 : min (min (c - r * s) c) (min b (b - s)) ≤ b :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h3 : min (min (c - r * s) c) (min b (b - s)) ≤ b - s :=
    (min_le_right _ _).trans (min_le_right _ _)
  have g0 : c + r * s ≤ max (max (c + r * s) c) (max b (b + s)) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have g1 : c ≤ max (max (c + r * s) c) (max b (b + s)) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have g2 : b ≤ max (max (c + r * s) c) (max b (b + s)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have g3 : b + s ≤ max (max (c + r * s) c) (max b (b + s)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  cases ω <;> fin_cases i <;> fin_cases j <;>
    simp only [exA1Payoff, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Bool.cond_true, Bool.cond_false, mul_neg] <;>
    constructor <;>
    linarith [mul_nonneg (le_of_lt hr) (le_of_lt hs0)]

lemma exA1_strategyDiff (b c r s v : ℝ) (ω : Bool) :
    strategyDiff (exA1Payoff b c r s ω) v = ((r + 1) * v - 1) * cond ω s (-s) := by
  cases ω <;> simp [strategyDiff_eq, exA1Payoff_apply] <;> ring

lemma exA1_nondeg {b c r s : ℝ} (hs0 : 0 < s) (p : Set.Icc (0 : ℝ) 1) :
    boolBernoulliMeasure p
      {ω : Bool | exA1Payoff b c r s ω 0 0 = exA1Payoff b c r s ω 1 0 ∧
        exA1Payoff b c r s ω 1 1 = exA1Payoff b c r s ω 0 1} < 1 := by
  have hempty :
      {ω : Bool | exA1Payoff b c r s ω 0 0 = exA1Payoff b c r s ω 1 0 ∧
        exA1Payoff b c r s ω 1 1 = exA1Payoff b c r s ω 0 1} = ∅ := by
    ext ω
    cases ω <;> simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, exA1Payoff_apply,
      Bool.cond_true, Bool.cond_false] <;> intro h <;> linarith [h.1, h.2]
  rw [hempty, measure_empty]
  exact zero_lt_one

lemma exA1_prob_lt_one_of_ne (b c : ℝ) {r s v : ℝ} (hs0 : 0 < s) (p : Set.Icc (0 : ℝ) 1)
    (hne : v ≠ 1 / (1 + r)) (hr : 0 < r) :
    boolBernoulliMeasure p {ω : Bool | strategyDiff (exA1Payoff b c r s ω) v = 0} < 1 := by
  have hrv : (r + 1) * v - 1 ≠ 0 := by
    intro h0
    apply hne
    have h1r : 1 + r ≠ 0 := by linarith
    field_simp
    linarith
  have hempty : {ω : Bool | strategyDiff (exA1Payoff b c r s ω) v = 0} = ∅ := by
    ext ω
    rw [Set.mem_ofPred_eq, exA1_strategyDiff, mul_eq_zero]
    cases ω <;> simp [hrv, hs0.ne']
  rw [hempty, measure_empty]
  exact zero_lt_one

/-- Unique weak SNE $\hat{v} = 1 / (1 + r) \in (0, 1)$ in Example A1. -/
theorem exA1_weakSNE {b c r s : ℝ} (hb : 0 < b) (hc : 0 < c) (hr : 0 < r)
    (hs0 : 0 < s) (hsb : s < b) (hsc : s < c / r) (p : Set.Icc (0 : ℝ) 1) :
    1 / (1 + r) ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsWeakSNE (boolBernoulliMeasure p) (exA1Payoff b c r s) (1 / (1 + r)) ∧
      ∀ v, IsWeakSNE (boolBernoulliMeasure p) (exA1Payoff b c r s) v → v = 1 / (1 + r) := by
  let _ : IsProbabilityMeasure (boolBernoulliMeasure p) := boolBernoulli_isProb p
  have hv_mem : 1 / (1 + r) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  have h1r : 1 + r ≠ 0 := by linarith
  have hprob : boolBernoulliMeasure p
      {ω : Bool | strategyDiff (exA1Payoff b c r s ω) (1 / (1 + r)) = 0} = 1 := by
    have huniv : {ω : Bool | strategyDiff (exA1Payoff b c r s ω) (1 / (1 + r)) = 0} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, exA1_strategyDiff]
      have h0 : (r + 1) * (1 / (1 + r)) - 1 = 0 := by field_simp; ring
      rw [h0, zero_mul]
    rw [huniv, measure_univ]
  have hw : IsWeakSNE (boolBernoulliMeasure p) (exA1Payoff b c r s) (1 / (1 + r)) :=
    (isWeakSNE_iff_ae_strategyDiff_eq_zero (boolBernoulliMeasure p) (exA1_measurable b c r s)
      (exA1_bounded hb hc hr hs0 hsb hsc) ⟨le_of_lt hv_mem.1, le_of_lt hv_mem.2⟩).mpr hprob
  refine ⟨hv_mem, hw, fun v hv ↦ ?_⟩
  exact weakSNE_unique (boolBernoulliMeasure p) (exA1_measurable b c r s)
    (exA1_bounded hb hc hr hs0 hsb hsc) (exA1_nondeg hs0 p) hv hw

/-- Exact stability index $D$ in Example A1 (note the $(r + 1)^2$ factor from `contrastPayoff`;
see `README.md#formalization-notes` for Eq. (A28)):
$D = (r + 1)^2 s \frac{(2p - 1)(c + rb) - rs}{(c + rb)^2 - r^2 s^2}$. -/
theorem exA1_stabilityIndexD {b c r s : ℝ} (hr : 0 < r)
    (hs0 : 0 < s) (hsc : s < c / r) (p : Set.Icc (0 : ℝ) 1) (hb : 0 < b) :
    stabilityIndexD (boolBernoulliMeasure p) (exA1Payoff b c r s) =
      (r + 1) ^ 2 * s * ((2 * p.1 - 1) * (c + r * b) - r * s) /
        ((c + r * b) ^ 2 - r ^ 2 * s ^ 2) := by
  have hrs : r * s < c := (lt_div_iff₀' hr).mp hsc
  have hden1 : c + r * b + r * s ≠ 0 := by nlinarith
  have hden2 : c + r * b - r * s ≠ 0 := by nlinarith
  have hden3 : (c + r * b) ^ 2 - r ^ 2 * s ^ 2 ≠ 0 := by
    have hfact : (c + r * b) ^ 2 - r ^ 2 * s ^ 2 = (c + r * b + r * s) * (c + r * b - r * s) := by
      ring
    rw [hfact]
    exact mul_ne_zero hden1 hden2
  rw [stabilityIndexD_def, integral_boolBernoulli]
  have ht :
      (contrastPayoff (exA1Payoff b c r s true)) ^ 2 / (exA1Payoff b c r s true).det =
        (r + 1) ^ 2 * s / (c + r * b + r * s) := by
    simp only [contrastPayoff_def, exA1Payoff_apply, Bool.cond_true, Matrix.det_fin_two]
    have hdet : (c + r * s) * (b + s) - b * c = s * (c + r * b + r * s) := by ring
    have hs_ne : s ≠ 0 := ne_of_gt hs0
    rw [hdet]
    field_simp
    ring
  have hf :
      (contrastPayoff (exA1Payoff b c r s false)) ^ 2 / (exA1Payoff b c r s false).det =
        -((r + 1) ^ 2 * s / (c + r * b - r * s)) := by
    simp only [contrastPayoff_def, exA1Payoff_apply, Bool.cond_false, Matrix.det_fin_two]
    have hdet : (c + r * (-s)) * (b + (-s)) - b * c = (-s) * (c + r * b - r * s) := by ring
    have hs_ne : s ≠ 0 := ne_of_gt hs0
    rw [hdet]
    field_simp
    ring
  rw [ht, hf]
  field_simp
  ring

/-- Sign equivalence for $D$ in Example A1:
$D > 0 \iff (2p - 1)(c/r + b) - s > 0$, $D < 0 \iff (2p - 1)(c/r + b) - s < 0$,
and $D = 0 \iff (2p - 1)(c/r + b) - s = 0$. -/
theorem exA1_stabilityIndexD_sign {b c r s : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hs0 : 0 < s) (hsc : s < c / r) (p : Set.Icc (0 : ℝ) 1) :
    (0 < stabilityIndexD (boolBernoulliMeasure p) (exA1Payoff b c r s) ↔
      0 < (2 * p.1 - 1) * (c / r + b) - s) ∧
    (stabilityIndexD (boolBernoulliMeasure p) (exA1Payoff b c r s) < 0 ↔
      (2 * p.1 - 1) * (c / r + b) - s < 0) ∧
    (stabilityIndexD (boolBernoulliMeasure p) (exA1Payoff b c r s) = 0 ↔
      (2 * p.1 - 1) * (c / r + b) - s = 0) := by
  rw [exA1_stabilityIndexD hr hs0 hsc p hb]
  have hrs : r * s < c := (lt_div_iff₀' hr).mp hsc
  have hden_pos : 0 < (c + r * b) ^ 2 - r ^ 2 * s ^ 2 := by
    have hfact : (c + r * b) ^ 2 - r ^ 2 * s ^ 2 = (c + r * b + r * s) * (c + r * b - r * s) := by
      ring
    rw [hfact]
    exact mul_pos (by nlinarith) (by nlinarith)
  have hfac_pos : 0 < (r + 1) ^ 2 * s := by positivity
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have heq : (2 * p.1 - 1) * (c + r * b) - r * s = r * ((2 * p.1 - 1) * (c / r + b) - s) := by
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pos_iff_of_pos_right hden_pos, mul_pos_iff_of_pos_left hfac_pos, heq,
      mul_pos_iff_of_pos_left hr]
  · rw [div_neg_iff]
    constructor
    · rintro (⟨_, hden_neg⟩ | ⟨hnum, _⟩)
      · linarith
      · have hm : (2 * p.1 - 1) * (c + r * b) - r * s < 0 := by nlinarith
        rw [heq] at hm
        nlinarith
    · intro hlt
      refine Or.inr ⟨?_, hden_pos⟩
      rw [heq]
      exact mul_neg_of_pos_of_neg hfac_pos (mul_neg_of_pos_of_neg hr hlt)
  · rw [div_eq_zero_iff, mul_eq_zero]
    constructor
    · rintro ((h0 | hlin) | hd)
      · linarith
      · rw [heq, mul_eq_zero] at hlin
        exact hlin.resolve_left hr_ne
      · linarith
    · intro h0
      refine Or.inl (Or.inr ?_)
      rw [heq, h0, mul_zero]

/-- Explicit formula (Eq. A29) for $F(u, v) = \partial Q(u, v)/\partial u$ in Example A1. -/
theorem exA1_dQdu_eq {b c r s : ℝ} (hr : r ≠ -1) (p : Set.Icc (0 : ℝ) 1) (u v : ℝ) :
    dQdu (boolBernoulliMeasure p) (exA1Payoff b c r s) u v =
      (r + 1) * (v - 1 / (1 + r)) *
        (p.1 * (s / ((v * c + (1 - v) * b) + (u * v * r + (1 - u) * (1 - v)) * s)) +
          (1 - p.1) * ((-s) / ((v * c + (1 - v) * b) +
            (u * v * r + (1 - u) * (1 - v)) * (-s)))) := by
  rw [dQdu_def, integral_boolBernoulli]
  have h1r : 1 + r ≠ 0 := by
    intro h0
    apply hr
    linarith
  have hfac : (r + 1) * (v - 1 / (1 + r)) = (r + 1) * v - 1 := by
    field_simp
    ring
  have hpay_t :
      strategyPayoff (exA1Payoff b c r s true) u v =
        (v * c + (1 - v) * b) + (u * v * r + (1 - u) * (1 - v)) * s := by
    simp only [exA1Payoff_apply, Bool.cond_true, strategyPayoff_eq]
    ring
  have hpay_f :
      strategyPayoff (exA1Payoff b c r s false) u v =
        (v * c + (1 - v) * b) + (u * v * r + (1 - u) * (1 - v)) * (-s) := by
    simp only [exA1Payoff_apply, Bool.cond_false, strategyPayoff_eq]
    ring
  rw [exA1_strategyDiff, exA1_strategyDiff, Bool.cond_true, Bool.cond_false, hpay_t, hpay_f, hfac]
  ring

/-- Piecewise closed-form formula (Eq. A30) for the best-reply map $\phi(v)$ at $v \neq \hat{v}$
in Example A1. -/
theorem exA1_bestReplyPhi_eq {b c r s : ℝ} (hb : 0 < b) (hc : 0 < c) (hr : 0 < r)
    (hs0 : 0 < s) (hsb : s < b) (hsc : s < c / r) (p : Set.Icc (0 : ℝ) 1)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (hne : v ≠ 1 / (1 + r)) :
    bestReplyPhi (boolBernoulliMeasure p) (exA1Payoff b c r s) v =
      min 1 (max 0 ((((2 * p.1 - 1) * (c - b) + s) * v + (2 * p.1 - 1) * b - s) /
        (s * (r + 1) * v - s))) := by
  let _ : IsProbabilityMeasure (boolBernoulliMeasure p) := boolBernoulli_isProb p
  have hm := exA1_measurable b c r s
  have hbd := exA1_bounded hb hc hr hs0 hsb hsc
  have hprob := exA1_prob_lt_one_of_ne b c hs0 p hne hr
  have hrv : (r + 1) * v - 1 ≠ 0 := by
    intro h0
    apply hne
    have h1r : 1 + r ≠ 0 := by linarith
    field_simp
    linarith
  have hd_ne : s * (r + 1) * v - s ≠ 0 := by
    have hfac : s * (r + 1) * v - s = s * ((r + 1) * v - 1) := by ring
    rw [hfac]
    exact mul_ne_zero hs0.ne' hrv
  let N : ℝ := ((2 * p.1 - 1) * (c - b) + s) * v + (2 * p.1 - 1) * b - s
  let Dden : ℝ := s * (r + 1) * v - s
  have hsign : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (dQdu (boolBernoulliMeasure p) (exA1Payoff b c r s) u v =
        (((s * ((r + 1) * v - 1)) ^ 2) /
          (strategyPayoff (exA1Payoff b c r s true) u v *
            strategyPayoff (exA1Payoff b c r s false) u v)) * (N / Dden - u)) := by
    intro u hu
    have hpt_eq : strategyPayoff (exA1Payoff b c r s true) u v =
        (v * c + (1 - v) * b) + (u * v * r + (1 - u) * (1 - v)) * s := by
      simp only [exA1Payoff_apply, Bool.cond_true, strategyPayoff_eq]
      ring
    have hpf_eq : strategyPayoff (exA1Payoff b c r s false) u v =
        (v * c + (1 - v) * b) + (u * v * r + (1 - u) * (1 - v)) * (-s) := by
      simp only [exA1Payoff_apply, Bool.cond_false, strategyPayoff_eq]
      ring
    rw [exA1_dQdu_eq (by linarith : r ≠ -1) p u v, hpt_eq, hpf_eq]
    have h1r : 1 + r ≠ 0 := by linarith
    let Pt : ℝ := (v * c + (1 - v) * b) + (u * v * r + (1 - u) * (1 - v)) * s
    let Pf : ℝ := (v * c + (1 - v) * b) + (u * v * r + (1 - u) * (1 - v)) * (-s)
    have hne_pt : Pt ≠ 0 := by
      rw [show Pt = strategyPayoff (exA1Payoff b c r s true) u v from hpt_eq.symm]
      exact ne_of_gt (hbd.strategyPayoff_pos true hu hv)
    have hne_pf : Pf ≠ 0 := by
      rw [show Pf = strategyPayoff (exA1Payoff b c r s false) u v from hpf_eq.symm]
      exact ne_of_gt (hbd.strategyPayoff_pos false hu hv)
    have hcomb : p.1 * (s / Pt) + (1 - p.1) * ((-s) / Pf) =
        s * (N - u * Dden) / (Pt * Pf) := by
      have hPtPf_eq :
          p.1 * s * Pf + (1 - p.1) * (-s) * Pt = s * (N - u * Dden) := by
        dsimp [Pt, Pf, N, Dden]
        ring
      rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ hne_pt hne_pf,
        div_eq_div_iff (mul_ne_zero hne_pt hne_pf) (mul_ne_zero hne_pt hne_pf)]
      linear_combination (Pt * Pf) * hPtPf_eq
    have hfac_v : (r + 1) * (v - 1 / (1 + r)) = (r + 1) * v - 1 := by
      field_simp
      ring
    rw [hcomb, hfac_v]
    have hnum_eq :
        ((r + 1) * v - 1) * (s * (N - u * Dden)) * Dden =
          (s * ((r + 1) * v - 1)) ^ 2 * (N - u * Dden) := by
      dsimp [Dden]
      ring
    calc ((r + 1) * v - 1) * (s * (N - u * Dden) / (Pt * Pf))
      _ = (((r + 1) * v - 1) * (s * (N - u * Dden)) * Dden) /
            ((Pt * Pf) * Dden) := by
          rw [mul_div_assoc', mul_div_mul_right _ _ hd_ne]
      _ = ((s * ((r + 1) * v - 1)) ^ 2 * (N - u * Dden)) / ((Pt * Pf) * Dden) := by
          rw [hnum_eq]
      _ = ((s * ((r + 1) * v - 1)) ^ 2 / (Pt * Pf)) * (N / Dden - u) := by
          have hcomm : u * Dden = (s * (r + 1) * v - s) * u := by
            dsimp [Dden]
            ring
          rw [hcomm, div_sub' hd_ne, div_mul_div_comm]
  have hfac_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      0 < (((s * ((r + 1) * v - 1)) ^ 2) /
        (strategyPayoff (exA1Payoff b c r s true) u v *
          strategyPayoff (exA1Payoff b c r s false) u v)) := by
    intro u hu
    exact div_pos (sq_pos_of_ne_zero (mul_ne_zero hs0.ne' hrv))
      (mul_pos (hbd.strategyPayoff_pos true hu hv) (hbd.strategyPayoff_pos false hu hv))
  let q : ℝ := N / Dden
  by_cases hq0 : q ≤ 0
  · have hmin : min 1 (max 0 q) = 0 := by simp [max_eq_left hq0]
    rw [hmin]
    rw [bestReplyPhi_eq_zero_iff (boolBernoulliMeasure p) hm hbd hv hprob]
    rw [hsign 0 ⟨le_rfl, zero_le_one⟩]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hfac_pos 0 ⟨le_rfl, zero_le_one⟩))
      (by linarith)
  · push Not at hq0
    by_cases hq1 : 1 ≤ q
    · have hmin : min 1 (max 0 q) = 1 := by
        rw [max_eq_right (le_of_lt hq0)]
        exact min_eq_left hq1
      rw [hmin]
      rw [bestReplyPhi_eq_one_iff (boolBernoulliMeasure p) hm hbd hv hprob]
      rw [hsign 1 ⟨zero_le_one, le_rfl⟩]
      exact mul_nonneg (le_of_lt (hfac_pos 1 ⟨zero_le_one, le_rfl⟩)) (by linarith)
    · push Not at hq1
      have hq_oo : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq0, hq1⟩
      have hq_icc : q ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hq0, le_of_lt hq1⟩
      have hmin : min 1 (max 0 q) = q := by
        rw [max_eq_right (le_of_lt hq0), min_eq_right (le_of_lt hq1)]
      rw [hmin]
      rw [bestReplyPhi_eq_iff (boolBernoulliMeasure p) hm hbd hq_icc hv hprob]
      refine Or.inr (Or.inr ⟨hq_oo, ?_⟩)
      rw [hsign q hq_icc, sub_self, mul_zero]

/-- In Example A1, when $D = 0$ (i.e. $s = (2p - 1)(c/r + b)$), the best-reply map is constant:
$\phi(v) = \hat{u} = \frac{c}{c + rb} \in (0, 1)$ for all $v \neq \hat{v}$, yielding the unique
strong SNE $\hat{u}$ when $b \neq c$, and no strong SNE (unique SNE $\hat{v}$) when $b = c$
(Fig. A1d). -/
theorem exA1_D_zero_eq {b c r s : ℝ} (hb : 0 < b) (hc : 0 < c) (hr : 0 < r)
    (hs0 : 0 < s) (hsb : s < b) (hsc : s < c / r) (p : Set.Icc (0 : ℝ) 1)
    (hD : stabilityIndexD (boolBernoulliMeasure p) (exA1Payoff b c r s) = 0) :
    c / (c + r * b) ∈ Set.Ioo (0 : ℝ) 1 ∧
      criticalThresholdU (boolBernoulliMeasure p) (exA1Payoff b c r s) = c / (c + r * b) ∧
      (∀ v ∈ Set.Icc (0 : ℝ) 1, v ≠ 1 / (1 + r) →
        bestReplyPhi (boolBernoulliMeasure p) (exA1Payoff b c r s) v = c / (c + r * b)) ∧
      (b ≠ c → IsStrongSNE (boolBernoulliMeasure p) (exA1Payoff b c r s) (c / (c + r * b))) ∧
      (b = c → ∀ v, IsSNE (boolBernoulliMeasure p) (exA1Payoff b c r s) v → v = 1 / (1 + r)) ∧
      (b = c → ∀ v ∈ Set.Icc (0 : ℝ) 1,
        ¬ IsStrongSNE (boolBernoulliMeasure p) (exA1Payoff b c r s) v) := by
  let _ : IsProbabilityMeasure (boolBernoulliMeasure p) := boolBernoulli_isProb p
  have hm := exA1_measurable b c r s
  have hbd := exA1_bounded hb hc hr hs0 hsb hsc
  have hs_eq : s = (2 * p.1 - 1) * (c / r + b) := by
    have h0 := (exA1_stabilityIndexD_sign hb hr hs0 hsc p).2.2.mp hD
    linarith
  have hu_mem : c / (c + r * b) ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos hc (by positivity), (div_lt_one (by positivity)).mpr ?_⟩
    nlinarith
  have hconst : ∀ v ∈ Set.Icc (0 : ℝ) 1, v ≠ 1 / (1 + r) →
      bestReplyPhi (boolBernoulliMeasure p) (exA1Payoff b c r s) v = c / (c + r * b) := by
    intro v hv hne
    rw [exA1_bestReplyPhi_eq hb hc hr hs0 hsb hsc p hv hne]
    have hrv : (r + 1) * v - 1 ≠ 0 := by
      intro h0
      apply hne
      have h1r : 1 + r ≠ 0 := by linarith
      field_simp
      linarith
    have hp_ne : 2 * p.1 - 1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hs_eq
      linarith
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hcrb_ne : c + r * b ≠ 0 := by positivity
    have hrat :
        (((2 * p.1 - 1) * (c - b) + s) * v + (2 * p.1 - 1) * b - s) /
          (s * (r + 1) * v - s) = c / (c + r * b) := by
      rw [hs_eq]
      have hsub_ne : (r + 1) * v - 1 ≠ 0 := hrv
      have hnum_fact :
          ((2 * p.1 - 1) * (c - b) + (2 * p.1 - 1) * (c / r + b)) * v +
            (2 * p.1 - 1) * b - (2 * p.1 - 1) * (c / r + b) =
          (2 * p.1 - 1) * (c / r) * ((r + 1) * v - 1) := by
        field_simp
        ring
      have hden_fact :
          (2 * p.1 - 1) * (c / r + b) * (r + 1) * v - (2 * p.1 - 1) * (c / r + b) =
          (2 * p.1 - 1) * ((c / r + b) * ((r + 1) * v - 1)) := by ring
      rw [hnum_fact, hden_fact]
      field_simp
    rw [hrat, max_eq_right (le_of_lt hu_mem.1), min_eq_right (le_of_lt hu_mem.2)]
  have huHat_eq :
      criticalThresholdU (boolBernoulliMeasure p) (exA1Payoff b c r s) = c / (c + r * b) := by
    obtain ⟨hv_mem, hw, _⟩ := exA1_weakSNE hb hc hr hs0 hsb hsc p
    obtain ⟨limPhi, _, hlim_eq, hlim⟩ := bestReplyPhi_near_weakSNE_of_D_zero
      (boolBernoulliMeasure p) hm hbd (exA1_nondeg hs0 p) hw hD
    have hconst_lim : Filter.Tendsto (bestReplyPhi (boolBernoulliMeasure p) (exA1Payoff b c r s))
        (nhdsWithin (1 / (1 + r)) (Set.Icc (0 : ℝ) 1 \ {1 / (1 + r)}))
        (nhds (c / (c + r * b))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (hconst v hv.1 hv.2).symm
    have hneBot : (nhdsWithin (1 / (1 + r)) (Set.Icc (0 : ℝ) 1 \ {1 / (1 + r)})).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
      intro ε hε
      set δ := min (ε / 2) (1 / (1 + r))
      have hδ_pos : 0 < δ := lt_min (half_pos hε) hv_mem.1
      refine ⟨1 / (1 + r) - δ, ⟨⟨by linarith [min_le_right (ε / 2) (1 / (1 + r))],
        by linarith [hv_mem.2]⟩, fun h ↦ by simp only [Set.mem_singleton_iff] at h; linarith⟩, ?_⟩
      rw [Real.dist_eq, show 1 / (1 + r) - (1 / (1 + r) - δ) = δ by ring, abs_of_pos hδ_pos]
      linarith [min_le_left (ε / 2) (1 / (1 + r))]
    have heq_lim : limPhi = c / (c + r * b) := tendsto_nhds_unique hlim hconst_lim
    rcases hlim_eq with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, hu⟩
    · linarith [hu_mem.1]
    · linarith [hu_mem.2]
    · linarith
  have hno_strong : b = c → ∀ v ∈ Set.Icc (0 : ℝ) 1,
      ¬ IsStrongSNE (boolBernoulliMeasure p) (exA1Payoff b c r s) v := by
    intro hbc v hv hvs
    subst hbc
    by_cases hne : v = 1 / (1 + r)
    · subst hne
      exact ((exA1_weakSNE hb hc hr hs0 hsb hsc p).2.1).not_isStrongSNE hvs
    · have hprob := exA1_prob_lt_one_of_ne b b hs0 p hne hr
      have hfix := (bestReplyPhi_fixed_iff_isStrongSNE (boolBernoulliMeasure p) hm hbd hv hprob).mpr
        hvs
      rw [hconst v hv hne] at hfix
      have heq_u : b / (b + r * b) = 1 / (1 + r) := by
        have hpos : b + r * b ≠ 0 := by positivity
        have h1r : 1 + r ≠ 0 := by linarith
        field_simp
      rw [heq_u] at hfix
      exact hne hfix.symm
  refine ⟨hu_mem, huHat_eq, hconst, ?_, ?_, hno_strong⟩
  · intro hbc
    have hne : c / (c + r * b) ≠ 1 / (1 + r) := by
      intro heq
      apply hbc
      have h1r : 1 + r ≠ 0 := by linarith
      have hcrb : c + r * b ≠ 0 := by positivity
      have hmul : c * (1 + r) = 1 * (c + r * b) := (div_eq_div_iff hcrb h1r).mp heq
      nlinarith
    have hu_icc : c / (c + r * b) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_of_lt hu_mem.1, le_of_lt hu_mem.2⟩
    have hprob := exA1_prob_lt_one_of_ne b c hs0 p hne hr
    rw [← bestReplyPhi_fixed_iff_isStrongSNE (boolBernoulliMeasure p) hm hbd hu_icc hprob]
    exact hconst (c / (c + r * b)) hu_icc hne
  · intro hbc v hv
    by_contra hne
    have hprob := exA1_prob_lt_one_of_ne b c hs0 p hne hr
    have hstrong := (isSNE_iff_isStrongSNE_of_prob_lt_one (boolBernoulliMeasure p) hm hbd
      hv.mem_Icc hprob).mp hv
    exact hno_strong hbc v hv.mem_Icc hstrong

/-- Concrete witness for Conclusion item (iii) and Fig. A1(a): Example A1 with
$b = 1, c = 1, r = 1, s = 7/10, p = 7/10$ has a completely mixed weak SNE $\hat{v} = 1/2$
which is not SES ($D > 0$) and coexists with at least two strong SNE $v_1^* < 1/2 < v_2^*$. -/
theorem exA1_coexistence_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (A : Bool → PayoffMatrix2)
      (lo hi : ℝ), MeasurablePayoff A ∧ IsUniformlyBoundedPos A lo hi ∧
      ∃ vHat ∈ Set.Ioo (0 : ℝ) 1, IsWeakSNE P A vHat ∧ ¬ IsSES P A vHat ∧
        ∃ v₁ ∈ Set.Ico (0 : ℝ) vHat, ∃ v₂ ∈ Set.Ioc vHat 1,
          IsStrongSNE P A v₁ ∧ IsSES P A v₁ ∧ IsStrongSNE P A v₂ ∧ IsSES P A v₂ := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨7 / 10, by norm_num⟩
  let P := boolBernoulliMeasure p
  let A := exA1Payoff 1 1 1 (7 / 10)
  let _ : IsProbabilityMeasure P := boolBernoulli_isProb p
  have hb : (0 : ℝ) < 1 := by norm_num
  have hc : (0 : ℝ) < 1 := by norm_num
  have hr : (0 : ℝ) < 1 := by norm_num
  have hs0 : (0 : ℝ) < 7 / 10 := by norm_num
  have hsb : (7 / 10 : ℝ) < 1 := by norm_num
  have hsc : (7 / 10 : ℝ) < 1 / 1 := by norm_num
  have hm := exA1_measurable 1 1 1 (7 / 10)
  have hbd := exA1_bounded hb hc hr hs0 hsb hsc
  have hnd := exA1_nondeg (b := 1) (c := 1) (r := 1) hs0 p
  obtain ⟨hv_mem, hw, _⟩ := exA1_weakSNE hb hc hr hs0 hsb hsc p
  have hD : 0 < stabilityIndexD P A := by
    rw [(exA1_stabilityIndexD_sign hb hr hs0 hsc p).1]
    norm_num [p]
  obtain ⟨hnses, v₁, hv₁, v₂, hv₂, _, _, hs₁, hses₁, hs₂, hses₂⟩ :=
    exists_two_isStrongSNE_of_D_pos P hm hbd hnd hw hv_mem hD
  exact ⟨P, boolBernoulli_isProb p, A, _, _, hm, hbd, 1 / (1 + 1), hv_mem, hw, hnses,
    v₁, hv₁, v₂, hv₂, hs₁, hses₁, hs₂, hses₂⟩

/-- Concrete witness for Fig. A1(b) (and lines 595–596): Example A1 with
$b = 1, c = 1, r = 1, s = 6/10, p = 6/10$ has a weak SNE $\hat{v} = 1/2$ that is SES ($D < 0$),
has no strong SNE, and is the unique SNE in the system. -/
theorem exA1_ses_unique_witness :
    IsWeakSNE (boolBernoulliMeasure ⟨6 / 10, by norm_num⟩) (exA1Payoff 1 1 1 (6 / 10)) (1 / 2) ∧
      IsSES (boolBernoulliMeasure ⟨6 / 10, by norm_num⟩) (exA1Payoff 1 1 1 (6 / 10)) (1 / 2) ∧
      (∀ v, IsSNE (boolBernoulliMeasure ⟨6 / 10, by norm_num⟩)
        (exA1Payoff 1 1 1 (6 / 10)) v → v = 1 / 2) ∧
      ∀ v ∈ Set.Icc (0 : ℝ) 1,
        ¬ IsStrongSNE (boolBernoulliMeasure ⟨6 / 10, by norm_num⟩)
          (exA1Payoff 1 1 1 (6 / 10)) v := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨6 / 10, by norm_num⟩
  let P := boolBernoulliMeasure p
  let A := exA1Payoff 1 1 1 (6 / 10)
  let _ : IsProbabilityMeasure P := boolBernoulli_isProb p
  have hb : (0 : ℝ) < 1 := by norm_num
  have hc : (0 : ℝ) < 1 := by norm_num
  have hr : (0 : ℝ) < 1 := by norm_num
  have hs0 : (0 : ℝ) < 6 / 10 := by norm_num
  have hsb : (6 / 10 : ℝ) < 1 := by norm_num
  have hsc : (6 / 10 : ℝ) < 1 / 1 := by norm_num
  have hm := exA1_measurable 1 1 1 (6 / 10)
  have hbd := exA1_bounded hb hc hr hs0 hsb hsc
  obtain ⟨_, hw, _⟩ := exA1_weakSNE hb hc hr hs0 hsb hsc p
  have hw' : IsWeakSNE P A (1 / 2) := by
    simpa [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] using hw
  have hD : stabilityIndexD P A < 0 := by
    rw [(exA1_stabilityIndexD_sign hb hr hs0 hsc p).2.1]
    norm_num [p]
  have hses : IsSES P A (1 / 2) := (isSES_of_isWeakSNE_iff_D_neg P hm hbd hw').mpr hD
  have hno_strong : ∀ v ∈ Set.Icc (0 : ℝ) 1, ¬ IsStrongSNE P A v := by
    intro v hv hvs
    by_cases hv2 : v = 1 / 2
    · subst hv2; exact hw'.not_isStrongSNE hvs
    · have hne : v ≠ 1 / (1 + 1) := by
        simpa [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] using hv2
      have hprob := exA1_prob_lt_one_of_ne 1 1 hs0 p hne hr
      have hfix := (bestReplyPhi_fixed_iff_isStrongSNE P hm hbd hv hprob).mpr hvs
      rw [exA1_bestReplyPhi_eq hb hc hr hs0 hsb hsc p hv hne] at hfix
      rcases lt_or_gt_of_ne hne with hvlt | hvgt
      · have hden_neg : (6 / 10 : ℝ) * (1 + 1) * v - 6 / 10 < 0 := by linarith
        have hgt_v :
            v < (((2 * p.1 - 1) * (1 - 1) + 6 / 10) * v + (2 * p.1 - 1) * 1 - 6 / 10) /
              ((6 / 10 : ℝ) * (1 + 1) * v - 6 / 10) := by
          rw [lt_div_iff_of_neg hden_neg]
          have hquad : 0 < 12 * (v - 1 / 2) ^ 2 + 1 := by positivity
          dsimp [p]
          linarith
        have hmax_pos : 0 <
            (((2 * p.1 - 1) * (1 - 1) + 6 / 10) * v + (2 * p.1 - 1) * 1 - 6 / 10) /
              ((6 / 10 : ℝ) * (1 + 1) * v - 6 / 10) := lt_of_le_of_lt hv.1 hgt_v
        rw [max_eq_right (le_of_lt hmax_pos)] at hfix
        by_cases h1 :
            1 ≤ (((2 * p.1 - 1) * (1 - 1) + 6 / 10) * v + (2 * p.1 - 1) * 1 - 6 / 10) /
              ((6 / 10 : ℝ) * (1 + 1) * v - 6 / 10)
        · rw [min_eq_left h1] at hfix
          linarith
        · rw [min_eq_right (le_of_not_ge h1)] at hfix
          linarith
      · have hden_pos : 0 < (6 / 10 : ℝ) * (1 + 1) * v - 6 / 10 := by linarith
        have hlt_v :
            (((2 * p.1 - 1) * (1 - 1) + 6 / 10) * v + (2 * p.1 - 1) * 1 - 6 / 10) /
              ((6 / 10 : ℝ) * (1 + 1) * v - 6 / 10) < v := by
          rw [div_lt_iff₀ hden_pos]
          have hquad : 0 < 12 * (v - 1 / 2) ^ 2 + 1 := by positivity
          dsimp [p]
          linarith
        have hmin_eq : min 1 (max 0
            ((((2 * p.1 - 1) * (1 - 1) + 6 / 10) * v + (2 * p.1 - 1) * 1 - 6 / 10) /
              ((6 / 10 : ℝ) * (1 + 1) * v - 6 / 10))) =
            max 0
              ((((2 * p.1 - 1) * (1 - 1) + 6 / 10) * v + (2 * p.1 - 1) * 1 - 6 / 10) /
                ((6 / 10 : ℝ) * (1 + 1) * v - 6 / 10)) :=
          min_eq_right (max_le zero_le_one (le_trans (le_of_lt hlt_v) hv.2))
        rw [hmin_eq] at hfix
        by_cases h0 :
            (((2 * p.1 - 1) * (1 - 1) + 6 / 10) * v + (2 * p.1 - 1) * 1 - 6 / 10) /
              ((6 / 10 : ℝ) * (1 + 1) * v - 6 / 10) ≤ 0
        · rw [max_eq_left h0] at hfix
          linarith
        · rw [max_eq_right (le_of_not_ge h0)] at hfix
          linarith
  refine ⟨hw', hses, fun v hv ↦ ?_, hno_strong⟩
  by_contra hne
  have hne' : v ≠ 1 / (1 + 1) := by simpa [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] using hne
  have hprob := exA1_prob_lt_one_of_ne 1 1 hs0 p hne' hr
  exact hno_strong v hv.mem_Icc
    ((isSNE_iff_isStrongSNE_of_prob_lt_one P hm hbd hv.mem_Icc hprob).mp hv)

/-- Concrete witness for the parameter set printed in Fig. A1(c): Example A1 with
$b = 195/100, c = 1, r = 1, s = 6/10, p = 6/10$ has an SES weak SNE $\hat{v} = 1/2$ ($D < 0$)
coexisting with two interior strong SNE $v_1^* = 3/8$ and $v_2^* = 7/15$. -/
theorem exA1_ses_twoStrong_witness :
    IsWeakSNE (boolBernoulliMeasure ⟨6 / 10, by norm_num⟩)
        (exA1Payoff (195 / 100) 1 1 (6 / 10)) (1 / 2) ∧
      IsSES (boolBernoulliMeasure ⟨6 / 10, by norm_num⟩)
        (exA1Payoff (195 / 100) 1 1 (6 / 10)) (1 / 2) ∧
      IsStrongSNE (boolBernoulliMeasure ⟨6 / 10, by norm_num⟩)
        (exA1Payoff (195 / 100) 1 1 (6 / 10)) (3 / 8) ∧
      IsStrongSNE (boolBernoulliMeasure ⟨6 / 10, by norm_num⟩)
        (exA1Payoff (195 / 100) 1 1 (6 / 10)) (7 / 15) := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨6 / 10, by norm_num⟩
  let P := boolBernoulliMeasure p
  let A := exA1Payoff (195 / 100) 1 1 (6 / 10)
  let _ : IsProbabilityMeasure P := boolBernoulli_isProb p
  have hb : (0 : ℝ) < 195 / 100 := by norm_num
  have hc : (0 : ℝ) < 1 := by norm_num
  have hr : (0 : ℝ) < 1 := by norm_num
  have hs0 : (0 : ℝ) < 6 / 10 := by norm_num
  have hsb : (6 / 10 : ℝ) < 195 / 100 := by norm_num
  have hsc : (6 / 10 : ℝ) < 1 / 1 := by norm_num
  have hm := exA1_measurable (195 / 100) 1 1 (6 / 10)
  have hbd := exA1_bounded hb hc hr hs0 hsb hsc
  obtain ⟨_, hw, _⟩ := exA1_weakSNE hb hc hr hs0 hsb hsc p
  have hw' : IsWeakSNE P A (1 / 2) := by
    simpa [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] using hw
  have hD : stabilityIndexD P A < 0 := by
    rw [(exA1_stabilityIndexD_sign hb hr hs0 hsc p).2.1]
    norm_num [p]
  have hses : IsSES P A (1 / 2) := (isSES_of_isWeakSNE_iff_D_neg P hm hbd hw').mpr hD
  have h38 : IsStrongSNE P A (3 / 8) := by
    have hprob := exA1_prob_lt_one_of_ne (195 / 100) 1 hs0 p
      (show (3 / 8 : ℝ) ≠ 1 / (1 + 1) by norm_num) hr
    rw [← bestReplyPhi_fixed_iff_isStrongSNE P hm hbd (by constructor <;> norm_num) hprob,
      exA1_bestReplyPhi_eq hb hc hr hs0 hsb hsc p (by constructor <;> norm_num) (by norm_num)]
    norm_num [p]
  have h715 : IsStrongSNE P A (7 / 15) := by
    have hprob := exA1_prob_lt_one_of_ne (195 / 100) 1 hs0 p
      (show (7 / 15 : ℝ) ≠ 1 / (1 + 1) by norm_num) hr
    rw [← bestReplyPhi_fixed_iff_isStrongSNE P hm hbd (by constructor <;> norm_num) hprob,
      exA1_bestReplyPhi_eq hb hc hr hs0 hsb hsc p (by constructor <;> norm_num) (by norm_num)]
    norm_num [p]
  exact ⟨hw', hses, h38, h715⟩

/-- Concrete witness for the printed label of Fig. A1(d) ($D = 0$): Example A1 with
$b = 2, c = 1, r = 1, s = 6/10, p = 6/10$ satisfies $D = 0$, $\phi(v) = 1/3$ for all
$v \neq 1/2$, and has unique strong SNE $1/3$. -/
theorem exA1_D_zero_witness :
    stabilityIndexD (boolBernoulliMeasure ⟨6 / 10, by norm_num⟩) (exA1Payoff 2 1 1 (6 / 10)) = 0 ∧
      IsWeakSNE (boolBernoulliMeasure ⟨6 / 10, by norm_num⟩) (exA1Payoff 2 1 1 (6 / 10)) (1 / 2) ∧
      ¬ IsSES (boolBernoulliMeasure ⟨6 / 10, by norm_num⟩) (exA1Payoff 2 1 1 (6 / 10)) (1 / 2) ∧
      IsStrongSNE (boolBernoulliMeasure ⟨6 / 10, by norm_num⟩)
        (exA1Payoff 2 1 1 (6 / 10)) (1 / 3) := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨6 / 10, by norm_num⟩
  let P := boolBernoulliMeasure p
  let A := exA1Payoff 2 1 1 (6 / 10)
  let _ : IsProbabilityMeasure P := boolBernoulli_isProb p
  have hb : (0 : ℝ) < 2 := by norm_num
  have hc : (0 : ℝ) < 1 := by norm_num
  have hr : (0 : ℝ) < 1 := by norm_num
  have hs0 : (0 : ℝ) < 6 / 10 := by norm_num
  have hsb : (6 / 10 : ℝ) < 2 := by norm_num
  have hsc : (6 / 10 : ℝ) < 1 / 1 := by norm_num
  have hm := exA1_measurable 2 1 1 (6 / 10)
  have hbd := exA1_bounded hb hc hr hs0 hsb hsc
  obtain ⟨_, hw, _⟩ := exA1_weakSNE hb hc hr hs0 hsb hsc p
  have hw' : IsWeakSNE P A (1 / 2) := by
    simpa [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] using hw
  have hD : stabilityIndexD P A = 0 := by
    rw [(exA1_stabilityIndexD_sign hb hr hs0 hsc p).2.2]
    norm_num [p]
  have hnses : ¬ IsSES P A (1 / 2) := by
    rw [isSES_of_isWeakSNE_iff_D_neg P hm hbd hw', hD]
    exact lt_irrefl 0
  obtain ⟨_, _, _, hs, _, _⟩ := exA1_D_zero_eq hb hc hr hs0 hsb hsc p hD
  have hs' : IsStrongSNE P A (1 / 3) := by
    have h0 : (2 : ℝ) ≠ 1 := by norm_num
    have h := hs h0
    rwa [show (1 : ℝ) / (1 + 1 * 2) = 1 / 3 by norm_num] at h
  exact ⟨hD, hw', hnses, hs'⟩

/-- Witness matching the curves plotted in `FigureA1.pdf`(c) and (d), where $(b, c)$ are swapped
relative to the panel text labels ($b = 1, c = 195/100$ gives interior strong SNE $8/15$ and
$5/8$, while $b = 1, c = 2$ gives $D = 0$ with constant $\phi(v) = 2/3$ for $v \neq 1/2$). -/
theorem exA1_figA1_cd_swapped_witness :
    IsStrongSNE (boolBernoulliMeasure ⟨6 / 10, by norm_num⟩)
        (exA1Payoff 1 (195 / 100) 1 (6 / 10)) (8 / 15) ∧
      IsStrongSNE (boolBernoulliMeasure ⟨6 / 10, by norm_num⟩)
        (exA1Payoff 1 (195 / 100) 1 (6 / 10)) (5 / 8) ∧
      stabilityIndexD (boolBernoulliMeasure ⟨6 / 10, by norm_num⟩)
        (exA1Payoff 1 2 1 (6 / 10)) = 0 ∧
      IsStrongSNE (boolBernoulliMeasure ⟨6 / 10, by norm_num⟩)
        (exA1Payoff 1 2 1 (6 / 10)) (2 / 3) := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨6 / 10, by norm_num⟩
  let P := boolBernoulliMeasure p
  let _ : IsProbabilityMeasure P := boolBernoulli_isProb p
  have hs0 : (0 : ℝ) < 6 / 10 := by norm_num
  have hr : (0 : ℝ) < 1 := by norm_num
  have hmc := exA1_measurable 1 (195 / 100) 1 (6 / 10)
  have hbdc := exA1_bounded (b := 1) (c := 195 / 100) (r := 1) (s := 6 / 10)
    (by norm_num) (by norm_num) hr hs0 (by norm_num) (by norm_num)
  have h815 : IsStrongSNE P (exA1Payoff 1 (195 / 100) 1 (6 / 10)) (8 / 15) := by
    have hprob := exA1_prob_lt_one_of_ne 1 (195 / 100) hs0 p
      (show (8 / 15 : ℝ) ≠ 1 / (1 + 1) by norm_num) hr
    rw [← bestReplyPhi_fixed_iff_isStrongSNE P hmc hbdc (by constructor <;> norm_num) hprob,
      exA1_bestReplyPhi_eq (by norm_num) (by norm_num) hr hs0 (by norm_num) (by norm_num)
        p (by constructor <;> norm_num) (by norm_num)]
    norm_num [p]
  have h58 : IsStrongSNE P (exA1Payoff 1 (195 / 100) 1 (6 / 10)) (5 / 8) := by
    have hprob := exA1_prob_lt_one_of_ne 1 (195 / 100) hs0 p
      (show (5 / 8 : ℝ) ≠ 1 / (1 + 1) by norm_num) hr
    rw [← bestReplyPhi_fixed_iff_isStrongSNE P hmc hbdc (by constructor <;> norm_num) hprob,
      exA1_bestReplyPhi_eq (by norm_num) (by norm_num) hr hs0 (by norm_num) (by norm_num)
        p (by constructor <;> norm_num) (by norm_num)]
    norm_num [p]
  have hDd : stabilityIndexD P (exA1Payoff 1 2 1 (6 / 10)) = 0 := by
    rw [(exA1_stabilityIndexD_sign (by norm_num) hr hs0 (by norm_num) p).2.2]
    norm_num [p]
  obtain ⟨_, _, _, hsd, _, _⟩ := exA1_D_zero_eq (by norm_num) (by norm_num) hr hs0
    (by norm_num) (by norm_num) p hDd
  have h23 : IsStrongSNE P (exA1Payoff 1 2 1 (6 / 10)) (2 / 3) := by
    have h := hsd (by norm_num)
    rwa [show (2 : ℝ) / (2 + 1 * 1) = 2 / 3 by norm_num] at h
  exact ⟨h815, h58, hDd, h23⟩

end ExampleA1

end

end Papers.arxiv_2310_16501
