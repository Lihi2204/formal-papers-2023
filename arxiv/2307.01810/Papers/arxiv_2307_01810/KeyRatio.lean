module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac M. Sonin, "Symmetric Case of Locks,
   Bombs and Testing Model", arXiv:2307.01810 (v1), https://arxiv.org/abs/2307.01810. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2307_01810.SymLemma1
public import Papers.arxiv_2307_01810.SymMarginals

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric LBT Model: Key Ratio, Polynomial Representation, and Lemma 2(a–c)

This module formalizes the key ratio $r_{n,k}(x) = p^-(x) / p^+(x)$ and parts (a)–(c) of Lemma 2
of Isaac M. Sonin (`arXiv:2307.01810v1`, Sections 3.2 and 6.2):

- **Testing quality and probability ratios**: `testQuality a b` ($c = \frac{a}{1-a}\frac{b}{1-b}$),
  `equivThreshold c` ($\theta = \sqrt{c}/(1 + \sqrt{c})$), `pMinus`, `pPlus` (`\ref{PC1}`), and
  `keyRatio` (`\ref{rkx}`), matched to conditional unlocked probabilities under `symJointPMF`.
- **Polynomial representation (`\ref{li1}`, `\ref{li2}`) and Lemma 2(c)**: `keyPoly`, dependence of
  $r_{n,k}(x)$ on $(a, b)$ solely through $c$, $a \leftrightarrow b$ and $(\theta, \theta)$
  symmetries, and $r_{n,k}(x) > 1$ (resp. $< 1$) when $a + b > 1$ (resp. $< 1$) for $1 \le k < n$.

## Main declarations

- `Papers.arxiv_2307_01810.testQuality`, `Papers.arxiv_2307_01810.equivThreshold`.
- `Papers.arxiv_2307_01810.pMinus`, `Papers.arxiv_2307_01810.pPlus`,
  `Papers.arxiv_2307_01810.keyRatio`, `Papers.arxiv_2307_01810.keyPoly`.
- `Papers.arxiv_2307_01810.lem2_pMinus_eq_cond`, `Papers.arxiv_2307_01810.lem2_pPlus_eq_cond`,
  `Papers.arxiv_2307_01810.lem2_keyRatio_eq_div`,
  `Papers.arxiv_2307_01810.lem2_keyRatio_depends_only_on_c`,
  `Papers.arxiv_2307_01810.lem2_keyRatio_gt_one_of_add_gt_one`,
  `Papers.arxiv_2307_01810.lem2_keyRatio_lt_one_of_add_lt_one`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.01810v1`):

- Lemma 2(a–c):
  `pMinus`, `pPlus`, `keyRatio`, `keyPoly`, `lem2_*`.

## Formalization Notes

In `(\ref{li1})` (`main.tex:1298`), the prefactor $(1 - b)^{n - k - x}$ is written with natural
exponent subtraction, which is well-defined only for $x \le n - k$; the exact polynomial form
`lem2_poissonBinomProb_eq_keyPoly` writes $(b / (1 - b))^x (1 - b)^{n - k}$ and holds for all
$0 \le x \le n$.
-/

public section

open scoped BigOperators ENNReal ProbabilityTheory

open Polynomial

namespace Papers.arxiv_2307_01810

section TestQualityAndThresholds

/-- Combined testing quality $c = \frac{a}{1 - a} \frac{b}{1 - b}$. -/
noncomputable def testQuality (a b : ℝ) : ℝ := (a / (1 - a)) * (b / (1 - b))

lemma testQuality_def (a b : ℝ) : testQuality a b = (a / (1 - a)) * (b / (1 - b)) := by
  rw [testQuality]

lemma testQuality_symm (a b : ℝ) : testQuality a b = testQuality b a := by
  rw [testQuality_def, testQuality_def, mul_comm]

lemma testQuality_pos {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    0 < testQuality a b := by
  rw [testQuality_def]
  exact mul_pos (div_pos ha.1 (sub_pos.mpr ha.2)) (div_pos hb.1 (sub_pos.mpr hb.2))

lemma testQuality_sub_one {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    testQuality a b - 1 = (a + b - 1) / ((1 - a) * (1 - b)) := by
  have ha' : 1 - a ≠ 0 := (sub_pos.mpr ha.2).ne'
  have hb' : 1 - b ≠ 0 := (sub_pos.mpr hb.2).ne'
  rw [testQuality_def]
  field_simp
  ring

lemma testQuality_gt_one_iff {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    1 < testQuality a b ↔ 1 < a + b := by
  have hden : 0 < (1 - a) * (1 - b) := mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)
  rw [← sub_pos, testQuality_sub_one ha hb, div_pos_iff_of_pos_right hden, sub_pos]

lemma testQuality_lt_one_iff {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    testQuality a b < 1 ↔ a + b < 1 := by
  have hden : 0 < (1 - a) * (1 - b) := mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)
  rw [← sub_neg, testQuality_sub_one ha hb, div_neg_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · linarith
    · linarith
  · intro h; exact Or.inr ⟨by linarith, hden⟩

lemma testQuality_eq_one_iff {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    testQuality a b = 1 ↔ a + b = 1 := by
  have hden : (1 - a) * (1 - b) ≠ 0 := (mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)).ne'
  rw [← sub_eq_zero, testQuality_sub_one ha hb, div_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (by linarith)⟩
  rcases h with h | h
  · linarith
  · exact absurd h hden

/-- Symmetric parameter $\theta = \frac{\sqrt{c}}{1 + \sqrt{c}}$ satisfying
$\mathrm{testQuality}(\theta, \theta) = c$. -/
noncomputable def equivThreshold (c : ℝ) : ℝ := Real.sqrt c / (1 + Real.sqrt c)

lemma equivThreshold_def (c : ℝ) : equivThreshold c = Real.sqrt c / (1 + Real.sqrt c) := by
  rw [equivThreshold]

lemma equivThreshold_mem_Ioo {c : ℝ} (hc : 0 < c) : equivThreshold c ∈ Set.Ioo 0 1 := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  rw [equivThreshold_def]
  exact ⟨div_pos hs (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

lemma testQuality_equivThreshold {c : ℝ} (hc : 0 < c) :
    testQuality (equivThreshold c) (equivThreshold c) = c := by
  have hs_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have h1s : (1 + Real.sqrt c) ≠ 0 := by linarith
  have hsub : 1 - equivThreshold c = 1 / (1 + Real.sqrt c) := by
    rw [equivThreshold_def]; field_simp; ring
  have hrat : equivThreshold c / (1 - equivThreshold c) = Real.sqrt c := by
    rw [hsub, equivThreshold_def]; field_simp
  rw [testQuality_def, hrat, Real.mul_self_sqrt hc.le]

end TestQualityAndThresholds

section RatiosAndLemma2AB

/-- Conditional unlocked probability given a minus signal at a site and total minus count $x$:
$p^-(x) = \frac{n - k}{x} b \frac{g_{n-1,k}(x - 1)}{g_{n,k}(x)}$ (`\ref{PC1}`). -/
noncomputable def pMinus (n k : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  ((n - k : ℕ) : ℝ) / x * b * poissonBinomProb (n - 1) k a b (x - 1) /
    poissonBinomProb n k a b x

lemma pMinus_def (n k : ℕ) (a b : ℝ) (x : ℕ) :
    pMinus n k a b x =
      ((n - k : ℕ) : ℝ) / x * b * poissonBinomProb (n - 1) k a b (x - 1) /
        poissonBinomProb n k a b x := by
  rw [pMinus]

/-- Conditional unlocked probability given a plus signal at a site and total minus count $x$:
$p^+(x) = \frac{n - k}{n - x} (1 - b) \frac{g_{n-1,k}(x)}{g_{n,k}(x)}$ (`\ref{PC1}`). -/
noncomputable def pPlus (n k : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  ((n - k : ℕ) : ℝ) / ((n - x : ℕ) : ℝ) * (1 - b) * poissonBinomProb (n - 1) k a b x /
    poissonBinomProb n k a b x

lemma pPlus_def (n k : ℕ) (a b : ℝ) (x : ℕ) :
    pPlus n k a b x =
      ((n - k : ℕ) : ℝ) / ((n - x : ℕ) : ℝ) * (1 - b) * poissonBinomProb (n - 1) k a b x /
        poissonBinomProb n k a b x := by
  rw [pPlus]

/-- Key likelihood ratio $r_{n,k}(x) = \frac{b}{1 - b} \frac{n - x}{x}
\frac{g_{n-1,k}(x - 1)}{g_{n-1,k}(x)}$ (`\ref{rkx}`). -/
noncomputable def keyRatio (n k : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  b / (1 - b) * (((n - x : ℕ) : ℝ) / x) *
    poissonBinomProb (n - 1) k a b (x - 1) / poissonBinomProb (n - 1) k a b x

lemma keyRatio_def (n k : ℕ) (a b : ℝ) (x : ℕ) :
    keyRatio n k a b x =
      b / (1 - b) * (((n - x : ℕ) : ℝ) / x) *
        poissonBinomProb (n - 1) k a b (x - 1) / poissonBinomProb (n - 1) k a b x := by
  rw [keyRatio]

lemma pMinus_nonneg (n k : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (x : ℕ) :
    0 ≤ pMinus n k a b x := by
  rw [pMinus_def]
  exact div_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    hb.1) (poissonBinomProb_nonneg (n - 1) k ha hb (x - 1)))
    (poissonBinomProb_nonneg n k ha hb x)

lemma pPlus_nonneg (n k : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (x : ℕ) :
    0 ≤ pPlus n k a b x := by
  rw [pPlus_def]
  exact div_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (by linarith [hb.2])) (poissonBinomProb_nonneg (n - 1) k ha hb x))
    (poissonBinomProb_nonneg n k ha hb x)

lemma pMinus_pos {n k x : ℕ} (hk : k < n) (hx0 : 0 < x) (hxn : x < n) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) : 0 < pMinus n k a b x := by
  rw [pMinus_def]
  have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx0
  have hg1 : 0 < poissonBinomProb (n - 1) k a b (x - 1) :=
    poissonBinomProb_pos (by omega : k ≤ n - 1) (by omega : x - 1 ≤ n - 1) ha hb
  have hg : 0 < poissonBinomProb n k a b x :=
    poissonBinomProb_pos hk.le hxn.le ha hb
  exact div_pos (mul_pos (mul_pos (div_pos hnk hxR) hb.1) hg1) hg

lemma pPlus_pos {n k x : ℕ} (hk : k < n) (_hx0 : 0 < x) (hxn : x < n) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) : 0 < pPlus n k a b x := by
  rw [pPlus_def]
  have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have hnx : (0 : ℝ) < ((n - x : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - x)
  have hg1 : 0 < poissonBinomProb (n - 1) k a b x :=
    poissonBinomProb_pos (by omega : k ≤ n - 1) (by omega : x ≤ n - 1) ha hb
  have hg : 0 < poissonBinomProb n k a b x :=
    poissonBinomProb_pos hk.le hxn.le ha hb
  exact div_pos (mul_pos (mul_pos (div_pos hnk hnx) (sub_pos.mpr hb.2)) hg1) hg

lemma keyRatio_pos {n k x : ℕ} (hk : k < n) (hx0 : 0 < x) (hxn : x < n) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) : 0 < keyRatio n k a b x := by
  rw [keyRatio_def]
  have hnx : (0 : ℝ) < ((n - x : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - x)
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx0
  have hg1 : 0 < poissonBinomProb (n - 1) k a b (x - 1) :=
    poissonBinomProb_pos (by omega : k ≤ n - 1) (by omega : x - 1 ≤ n - 1) ha hb
  have hg0 : 0 < poissonBinomProb (n - 1) k a b x :=
    poissonBinomProb_pos (by omega : k ≤ n - 1) (by omega : x ≤ n - 1) ha hb
  exact div_pos (mul_pos (mul_pos (div_pos hb.1 (sub_pos.mpr hb.2)) (div_pos hnx hxR)) hg1) hg0

private lemma cond_inter_eq_div_KR {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ : MeasureTheory.Measure α) (E A : Set α) :
    (μ[|E]).real A = μ.real (E ∩ A) / μ.real E := by
  have heq : (μ[|E]).real A = (μ[|E]).real (E ∩ A) := by
    rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def,
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
      ProbabilityTheory.cond_apply MeasurableSet.of_discrete, ← Set.inter_assoc, Set.inter_self]
  rw [heq, ProbabilityTheory.cond_real_of_subset MeasurableSet.of_discrete Set.inter_subset_left]

/-- **Lemma 2(b), minus case** (`\label{Lem2}`, `\ref{PC1}`):
$P(T_i = 0 \mid S_i = 0, N = x) = p^-(x)$ for $0 < x \le n$. -/
theorem lem2_pMinus_eq_cond {n k x : ℕ} (hk : k ≤ n) (hx0 : 0 < x) (hxn : x ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) :
    ((symJointPMF hk a b ha hb).toMeasure)[|{ω | signalInd i ω = false ∧ minusCount ω.2 = x}].real
        {ω | lockInd i ω = false} = pMinus n k a b x := by
  rw [cond_inter_eq_div_KR]
  have hinter : ({ω : LockConfig n k × Signal n | signalInd i ω = false ∧ minusCount ω.2 = x} ∩
        {ω | lockInd i ω = false}) =
      {ω | lockInd i ω = false ∧ signalInd i ω = false ∧ minusCount ω.2 = x} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [hinter, symJoint_lockFalse_signalFalse_minusCount, symJoint_signalCoord_minusCount_false,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.succ_le_of_lt hx0) h), pMinus_def]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx_ne : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx0.ne'
  by_cases hg : poissonBinomProb n k a b x = 0
  · simp [hg]
  · field_simp

/-- **Lemma 2(b), plus case** (`\label{Lem2}`, `\ref{PC1}`):
$P(T_i = 0 \mid S_i = 1, N = x) = p^+(x)$ for $0 \le x < n$. -/
theorem lem2_pPlus_eq_cond {n k x : ℕ} (hk : k ≤ n) (hxn : x < n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) :
    ((symJointPMF hk a b ha hb).toMeasure)[|{ω | signalInd i ω = true ∧ minusCount ω.2 = x}].real
        {ω | lockInd i ω = false} = pPlus n k a b x := by
  rw [cond_inter_eq_div_KR]
  have hinter : ({ω : LockConfig n k × Signal n | signalInd i ω = true ∧ minusCount ω.2 = x} ∩
        {ω | lockInd i ω = false}) =
      {ω | lockInd i ω = false ∧ signalInd i ω = true ∧ minusCount ω.2 = x} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [hinter, symJoint_lockFalse_signalTrue_minusCount, symJoint_signalCoord_minusCount_true,
    ite_eq_left_iff.mpr (fun h ↦ absurd hxn h), pPlus_def]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnx_ne : ((n - x : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hg : poissonBinomProb n k a b x = 0
  · simp [hg]
  · field_simp

/-- Link between `posteriorUnlocked` and `pMinus` when $s_i = 0$. -/
theorem lem2_pMinus_eq_posteriorUnlocked {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) (s : Signal n)
    (hs : s i = false) :
    posteriorUnlocked (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) i s =
      pMinus n k a b (minusCount s) := by
  rw [lem1_posteriorUnlocked_false hk a b ha hb i s hs, pMinus_def]

/-- Link between `posteriorUnlocked` and `pPlus` when $s_i = 1$. -/
theorem lem2_pPlus_eq_posteriorUnlocked {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (i : Fin n) (s : Signal n)
    (hs : s i = true) :
    posteriorUnlocked (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) i s =
      pPlus n k a b (minusCount s) := by
  rw [lem1_posteriorUnlocked_true hk a b ha hb i s hs, pPlus_def]

/-- **Lemma 2(a)** (`\label{Lem2}`, `\ref{rkx}`): $p^-(x) / p^+(x) = r_{n,k}(x)$ for
$k < n$, $0 < x < n$, and $a, b \in (0, 1)$. -/
theorem lem2_keyRatio_eq_div {n k x : ℕ} (hk : k < n) (hx0 : 0 < x) (hxn : x < n) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    pMinus n k a b x / pPlus n k a b x = keyRatio n k a b x := by
  rw [pMinus_def, pPlus_def, keyRatio_def]
  have hnk : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx_ne : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx0.ne'
  have hnx_ne : ((n - x : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb1 : 1 - b ≠ 0 := (sub_pos.mpr hb.2).ne'
  have hg : poissonBinomProb n k a b x ≠ 0 := (poissonBinomProb_pos hk.le hxn.le ha hb).ne'
  have hg1 : poissonBinomProb (n - 1) k a b x ≠ 0 :=
    (poissonBinomProb_pos (by omega : k ≤ n - 1) (by omega : x ≤ n - 1) ha hb).ne'
  field_simp

/-- Multiplicative form $p^-(x) = r_{n,k}(x) p^+(x)$. -/
theorem lem2_pMinus_eq_keyRatio_mul_pPlus {n k x : ℕ} (hk : k < n) (hx0 : 0 < x) (hxn : x < n)
    {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    pMinus n k a b x = keyRatio n k a b x * pPlus n k a b x := by
  have hp_pos : 0 < pPlus n k a b x := pPlus_pos hk hx0 hxn ha hb
  rw [← lem2_keyRatio_eq_div hk hx0 hxn ha hb, div_mul_cancel₀ _ hp_pos.ne']

end RatiosAndLemma2AB

section PolynomialRepresentationAndLemma2C

/-- Generating polynomial $P_{k,m}(Z; d) = (d Z + 1)^k (Z + 1)^m$. -/
noncomputable def keyPoly (k m : ℕ) (d : ℝ) : ℝ[X] :=
  (C d * X + 1) ^ k * (X + 1) ^ m

lemma keyPoly_def (k m : ℕ) (d : ℝ) : keyPoly k m d = (C d * X + 1) ^ k * (X + 1) ^ m := by
  rw [keyPoly]

lemma coeff_linear_pow (d : ℝ) (k i : ℕ) :
    ((C d * X + 1 : ℝ[X]) ^ k).coeff i = (k.choose i : ℝ) * d ^ i := by
  rw [add_pow]
  have hlin : (∑ x ∈ Finset.range (k + 1),
      (C d * X) ^ x * 1 ^ (k - x) * (k.choose x : ℝ[X])).coeff i =
      ∑ x ∈ Finset.range (k + 1),
        ((C d * X) ^ x * 1 ^ (k - x) * (k.choose x : ℝ[X])).coeff i :=
    map_sum (Polynomial.lcoeff ℝ i) _ _
  rw [hlin]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ((C d * X) ^ j * 1 ^ (k - j) * (k.choose j : ℝ[X])).coeff i =
        if j = i then (k.choose j : ℝ) * d ^ j else 0 := by
    intro j _
    rw [one_pow, mul_one, mul_pow, ← C_pow, ← C_eq_natCast, mul_right_comm, ← C_mul,
      coeff_C_mul_X_pow]
    by_cases hji : j = i
    · subst hji; simp [mul_comm]
    · simp [hji, Ne.symm hji]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  split_ifs with hik
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge (by omega)), Nat.cast_zero, zero_mul]

/-- Explicit Cauchy-product coefficient formula for `keyPoly k m d`. -/
theorem keyPoly_coeff_eq_sum (k m : ℕ) (d : ℝ) (x : ℕ) :
    (keyPoly k m d).coeff x =
      ∑ i ∈ Finset.range (x + 1), (k.choose i : ℝ) * (m.choose (x - i) : ℝ) * d ^ i := by
  rw [keyPoly_def, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ ((C d * X + 1 : ℝ[X]) ^ k).coeff i * ((X + 1 : ℝ[X]) ^ m).coeff j) x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_linear_pow, coeff_X_add_one_pow]
  ring

lemma keyPoly_coeff_nonneg (k m : ℕ) {d : ℝ} (hd : 0 ≤ d) (x : ℕ) :
    0 ≤ (keyPoly k m d).coeff x := by
  rw [keyPoly_coeff_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hd i)

lemma keyPoly_coeff_pos {k m x : ℕ} {d : ℝ} (hd : 0 < d) (hx : x ≤ k + m) :
    0 < (keyPoly k m d).coeff x := by
  rw [keyPoly_coeff_eq_sum]
  let i0 := min x k
  have hi0_mem : i0 ∈ Finset.range (x + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))
  have hi0_pos : 0 < (k.choose i0 : ℝ) * (m.choose (x - i0) : ℝ) * d ^ i0 :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (min_le_right _ _)))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))) (pow_pos hd i0)
  exact Finset.sum_pos' (fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hd.le i))
    ⟨i0, hi0_mem, hi0_pos⟩

/-- Formula `(\ref{li1})` via `keyPoly`: for $k \le m$, $x \le m$, and $a, b \in (0, 1)$,
$g_{m,k}(x) = a^k (b / (1 - b))^x (1 - b)^{m - k} [Z^x] P_{k, m - k}(Z; c^{-1})$. -/
theorem lem2_poissonBinomProb_eq_keyPoly {m k x : ℕ} (_hk : k ≤ m) (_hx : x ≤ m) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    poissonBinomProb m k a b x =
      a ^ k * (b / (1 - b)) ^ x * (1 - b) ^ (m - k) *
        (keyPoly k (m - k) (testQuality a b)⁻¹).coeff x := by
  rw [poissonBinomProb_def, keyPoly_coeff_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hix : i ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [jointN1NProb_of_le a b hix, binomProb_def, binomProb_def]
  have ha0 : a ≠ 0 := ha.1.ne'
  have hb0 : b ≠ 0 := hb.1.ne'
  have hb1 : 1 - b ≠ 0 := (sub_pos.mpr hb.2).ne'
  by_cases hik : i ≤ k
  · by_cases hsub : x - i ≤ m - k
    · have hpow_a : a ^ k * a⁻¹ ^ i = a ^ (k - i) := by
        rw [inv_pow, ← pow_sub₀ a ha0 hik]
      have hpow_b : b ^ x * b⁻¹ ^ i = b ^ (x - i) := by
        rw [inv_pow, ← pow_sub₀ b hb0 hix]
      have hpow_b1 : (1 - b) ^ (m - k) * (1 - b)⁻¹ ^ x * (1 - b) ^ i =
          (1 - b) ^ (m - k - (x - i)) := by
        rw [pow_sub₀ (1 - b) hb1 hsub, pow_sub₀ (1 - b) hb1 hix, inv_pow, mul_inv, inv_inv]
        ring
      have hc : (testQuality a b)⁻¹ ^ i =
          ((1 - a) ^ i * a⁻¹ ^ i) * ((1 - b) ^ i * b⁻¹ ^ i) := by
        rw [testQuality_def]
        simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_pow]
        ring
      rw [sub_sub_cancel]
      calc ((k.choose i : ℝ) * (1 - a) ^ i * a ^ (k - i)) *
            (((m - k).choose (x - i) : ℝ) * b ^ (x - i) * (1 - b) ^ (m - k - (x - i)))
          = (k.choose i : ℝ) * ((m - k).choose (x - i) : ℝ) *
              ((1 - a) ^ i * a ^ (k - i) * b ^ (x - i) * (1 - b) ^ (m - k - (x - i))) := by
              ring
        _ = (k.choose i : ℝ) * ((m - k).choose (x - i) : ℝ) *
              ((1 - a) ^ i * (a ^ k * a⁻¹ ^ i) * (b ^ x * b⁻¹ ^ i) *
                ((1 - b) ^ (m - k) * (1 - b)⁻¹ ^ x * (1 - b) ^ i)) := by
              rw [hpow_a, hpow_b, hpow_b1]
        _ = a ^ k * (b / (1 - b)) ^ x * (1 - b) ^ (m - k) *
              ((k.choose i : ℝ) * ((m - k).choose (x - i) : ℝ) * (testQuality a b)⁻¹ ^ i) := by
              rw [hc, div_pow, div_eq_mul_inv, inv_pow]; ring
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hsub), Nat.cast_zero]; ring
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hik), Nat.cast_zero]; ring

/-- Formula `(\ref{li1})` in explicit binomial-sum form. -/
theorem lem2_poissonBinomProb_eq_sum {m k x : ℕ} (hk : k ≤ m) (hx : x ≤ m) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    poissonBinomProb m k a b x =
      a ^ k * (b / (1 - b)) ^ x * (1 - b) ^ (m - k) *
        ∑ i ∈ Finset.range (x + 1),
          (k.choose i : ℝ) * ((m - k).choose (x - i) : ℝ) * (testQuality a b)⁻¹ ^ i := by
  rw [lem2_poissonBinomProb_eq_keyPoly hk hx ha hb, keyPoly_coeff_eq_sum]

/-- Formula `(\ref{li2})`: $r_{n,k}(x) = \frac{n - x}{x}
\frac{[Z^{x - 1}] P_{k, n - 1 - k}(Z; c^{-1})}{[Z^x] P_{k, n - 1 - k}(Z; c^{-1})}$. -/
theorem lem2_keyRatio_eq_keyPoly_div {n k x : ℕ} (hk : k < n) (hx0 : 0 < x) (hxn : x < n)
    {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    keyRatio n k a b x =
      ((n - x : ℕ) : ℝ) / x *
        ((keyPoly k (n - 1 - k) (testQuality a b)⁻¹).coeff (x - 1) /
          (keyPoly k (n - 1 - k) (testQuality a b)⁻¹).coeff x) := by
  have hkm : k ≤ n - 1 := Nat.le_pred_of_lt hk
  have hx1m : x - 1 ≤ n - 1 := by omega
  have hxm : x ≤ n - 1 := Nat.le_pred_of_lt hxn
  rw [keyRatio_def, lem2_poissonBinomProb_eq_keyPoly hkm hx1m ha hb,
    lem2_poissonBinomProb_eq_keyPoly hkm hxm ha hb]
  have ha0 : a ≠ 0 := ha.1.ne'
  have hb0 : b ≠ 0 := hb.1.ne'
  have hb1 : 1 - b ≠ 0 := (sub_pos.mpr hb.2).ne'
  have hc_pos : 0 < (testQuality a b)⁻¹ := inv_pos.mpr (testQuality_pos ha hb)
  have hq0 : (keyPoly k (n - 1 - k) (testQuality a b)⁻¹).coeff x ≠ 0 :=
    (keyPoly_coeff_pos hc_pos (by omega : x ≤ k + (n - 1 - k))).ne'
  have hx_ne : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx0.ne'
  have hpow_x : (b / (1 - b)) ^ x = (b / (1 - b)) ^ (x - 1) * (b / (1 - b)) := by
    conv_lhs => rw [show x = (x - 1) + 1 by omega, pow_succ]
  have hpow_bx : (b / (1 - b)) ^ (x - 1) ≠ 0 := pow_ne_zero _ (div_ne_zero hb0 hb1)
  have hpow_a : a ^ k ≠ 0 := pow_ne_zero _ ha0
  have hpow_1b : (1 - b) ^ (n - 1 - k) ≠ 0 := pow_ne_zero _ hb1
  rw [hpow_x]
  field_simp

/-- **Lemma 2(c), parameter dependence**: $r_{n,k}(x \mid a, b)$ depends on
$(a, b)$ only through $c = \frac{a}{1 - a}\frac{b}{1 - b}$. -/
theorem lem2_keyRatio_depends_only_on_c {n k x : ℕ} (hk : k < n) (hx0 : 0 < x) (hxn : x < n)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ∈ Set.Ioo 0 1) (hb₁ : b₁ ∈ Set.Ioo 0 1)
    (ha₂ : a₂ ∈ Set.Ioo 0 1) (hb₂ : b₂ ∈ Set.Ioo 0 1)
    (hc : testQuality a₁ b₁ = testQuality a₂ b₂) :
    keyRatio n k a₁ b₁ x = keyRatio n k a₂ b₂ x := by
  rw [lem2_keyRatio_eq_keyPoly_div hk hx0 hxn ha₁ hb₁,
    lem2_keyRatio_eq_keyPoly_div hk hx0 hxn ha₂ hb₂, hc]

/-- **Lemma 2(c), symmetry**: $r_{n,k}(x \mid a, b) = r_{n,k}(x \mid b, a)$. -/
theorem lem2_keyRatio_swap {n k x : ℕ} (hk : k < n) (hx0 : 0 < x) (hxn : x < n) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    keyRatio n k a b x = keyRatio n k b a x :=
  lem2_keyRatio_depends_only_on_c hk hx0 hxn ha hb hb ha (testQuality_symm a b)

/-- **Lemma 2(c), equal-parameter reduction**:
$r_{n,k}(x \mid a, b) = r_{n,k}(x \mid \theta, \theta)$ for $\theta = \sqrt{c} / (1 + \sqrt{c})$. -/
theorem lem2_keyRatio_equivThreshold {n k x : ℕ} (hk : k < n) (hx0 : 0 < x) (hxn : x < n)
    {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    keyRatio n k a b x =
      keyRatio n k (equivThreshold (testQuality a b)) (equivThreshold (testQuality a b)) x := by
  have hc := testQuality_pos ha hb
  have hth := equivThreshold_mem_Ioo hc
  exact lem2_keyRatio_depends_only_on_c hk hx0 hxn ha hb hth hth
    (testQuality_equivThreshold hc).symm

/-- Polynomial derivative identity $(k + m) P_{k, m}(Z; d) - (Z + 1) P'_{k, m}(Z; d) =
k (1 - d) P_{k - 1, m}(Z; d)$ for $k \ge 1$. -/
theorem keyPoly_deriv_identity {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (d : ℝ) :
    C ((k + m : ℕ) : ℝ) * keyPoly k m d - (X + 1) * (keyPoly k m d).derivative =
      C ((k : ℝ) * (1 - d)) * keyPoly (k - 1) m d := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  rw [keyPoly_def, keyPoly_def, derivative_mul, derivative_pow, derivative_pow]
  have hdl : ((C d * X + 1 : ℝ[X])).derivative = C d := by simp
  have hdr : ((X + 1 : ℝ[X])).derivative = 1 := by simp
  rw [hdl, hdr]
  conv_lhs =>
    enter [1, 2, 1]
    rw [hk_eq, pow_succ]
  cases m with
  | zero =>
    simp only [pow_zero, mul_one, mul_zero, add_zero, Nat.cast_zero, C_0, zero_mul]
    rw [C_mul, C_sub, C_1]
    ring
  | succ m' =>
    conv_lhs =>
      enter [2, 2, 1, 2]
      rw [pow_succ (X + 1 : ℝ[X]) m']
    conv_lhs =>
      enter [2, 2, 2, 1]
      rw [hk_eq, pow_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [C_add, C_mul, C_sub, C_1]
    ring

/-- Coefficient difference identity:
$(k + m + 1 - x) p_{x - 1}^{(k)} - x p_x^{(k)} = k (1 - d) p_{x - 1}^{(k - 1)}$
for $k \ge 1$ and $1 \le x \le k + m$. -/
theorem keyPoly_coeff_diff_identity {k m x : ℕ} (hk : 1 ≤ k) (_hx1 : 1 ≤ x) (_hx : x ≤ k + m)
    (d : ℝ) :
    ((k + m + 1 - x : ℕ) : ℝ) * (keyPoly k m d).coeff (x - 1) -
        (x : ℝ) * (keyPoly k m d).coeff x =
      (k : ℝ) * (1 - d) * (keyPoly (k - 1) m d).coeff (x - 1) := by
  have hid := congrArg (fun q : ℝ[X] ↦ q.coeff (x - 1)) (keyPoly_deriv_identity hk m d)
  simp only [coeff_sub, coeff_C_mul, add_mul, one_mul, coeff_add] at hid
  cases x with
  | zero => omega
  | succ x' =>
    rcases x' with _ | x''
    · simp only [Nat.sub_self, coeff_X_mul_zero, zero_add, coeff_derivative,
        Nat.cast_zero, mul_one] at hid
      have hkm : ((k + m + 1 - 1 : ℕ) : ℝ) = ((k + m : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + m + 1 - 1 = k + m)
      rw [hkm, Nat.sub_self, Nat.cast_one, one_mul]
      exact hid
    · rw [Nat.add_sub_cancel, coeff_X_mul, coeff_derivative, coeff_derivative] at hid
      rw [Nat.add_sub_cancel]
      rw [show x'' + 1 + 1 = x'' + 2 by omega] at hid ⊢
      have hc2 : ((k + m + 1 - (x'' + 2) : ℕ) : ℝ) =
          ((k + m : ℕ) : ℝ) - ((x'' + 1 : ℕ) : ℝ) := by
        have hnat : (k + m + 1 - (x'' + 2)) + (x'' + 1) = k + m := by omega
        have hR : ((k + m + 1 - (x'' + 2) : ℕ) : ℝ) + ((x'' + 1 : ℕ) : ℝ) =
            ((k + m : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      rw [hc2]
      push_cast at hid ⊢
      linarith [hid]

/-- Degenerate zero-lock case: $r_{n,0}(x) = 1$ for $0 < x < n$. -/
theorem lem2_keyRatio_zero_locks {n x : ℕ} (hx0 : 0 < x) (hxn : x < n) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) : keyRatio n 0 a b x = 1 := by
  rw [lem2_keyRatio_eq_keyPoly_div (by omega : 0 < n) hx0 hxn ha hb]
  simp only [keyPoly_def, pow_zero, one_mul, coeff_X_add_one_pow, Nat.sub_zero]
  have h1 : (n - x) * (n - 1).choose (x - 1) = x * (n - 1).choose x := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (x - 1)
    have h' := Nat.choose_mul_succ_eq (n - 1) x
    have h1n : (n - 1) + 1 = n := by omega
    have hx1 : (x - 1) + 1 = x := by omega
    rw [h1n, hx1] at h
    rw [h1n] at h'
    nlinarith [Nat.choose_pos (by omega : x ≤ n)]
  have hxR : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx0.ne'
  have hch_ne : ((n - 1).choose x : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : x ≤ n - 1)).ne'
  have hR : ((n - x : ℕ) : ℝ) * ((n - 1).choose (x - 1) : ℝ) =
      (x : ℝ) * ((n - 1).choose x : ℝ) := by exact_mod_cast h1
  field_simp; linarith

/-- **Lemma 2(c), $r > 1$**: for $1 \le k < n$, $0 < x < n$, and
$a, b \in (0, 1)$, if $a + b > 1$ then $r_{n,k}(x) > 1$. -/
theorem lem2_keyRatio_gt_one_of_add_gt_one {n k x : ℕ} (hk1 : 1 ≤ k) (hk : k < n)
    (hx0 : 0 < x) (hxn : x < n) {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1)
    (hab : 1 < a + b) : 1 < keyRatio n k a b x := by
  rw [lem2_keyRatio_eq_keyPoly_div hk hx0 hxn ha hb]
  have hc_gt : 1 < testQuality a b := (testQuality_gt_one_iff ha hb).mpr hab
  have hd_pos : 0 < (testQuality a b)⁻¹ := inv_pos.mpr (by linarith)
  have hd_lt : (testQuality a b)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc_gt
  have hden_pos : 0 < (keyPoly k (n - 1 - k) (testQuality a b)⁻¹).coeff x :=
    keyPoly_coeff_pos hd_pos (by omega)
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr hx0
  have hdiff := keyPoly_coeff_diff_identity hk1 hx0 (by omega : x ≤ k + (n - 1 - k))
    (testQuality a b)⁻¹
  rw [show k + (n - 1 - k) + 1 - x = n - x by omega] at hdiff
  have hrhs_pos : 0 < (k : ℝ) * (1 - (testQuality a b)⁻¹) *
      (keyPoly (k - 1) (n - 1 - k) (testQuality a b)⁻¹).coeff (x - 1) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hk1) (sub_pos.mpr hd_lt))
      (keyPoly_coeff_pos hd_pos (by omega : x - 1 ≤ (k - 1) + (n - 1 - k)))
  have hgt : (x : ℝ) * (keyPoly k (n - 1 - k) (testQuality a b)⁻¹).coeff x <
      ((n - x : ℕ) : ℝ) * (keyPoly k (n - 1 - k) (testQuality a b)⁻¹).coeff (x - 1) := by linarith
  rw [div_mul_div_comm, one_lt_div (mul_pos hx_pos hden_pos)]
  exact hgt

/-- **Lemma 2(c), $r < 1$**: for $1 \le k < n$, $0 < x < n$, and
$a, b \in (0, 1)$, if $a + b < 1$ then $r_{n,k}(x) < 1$. -/
theorem lem2_keyRatio_lt_one_of_add_lt_one {n k x : ℕ} (hk1 : 1 ≤ k) (hk : k < n)
    (hx0 : 0 < x) (hxn : x < n) {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1)
    (hab : a + b < 1) : keyRatio n k a b x < 1 := by
  rw [lem2_keyRatio_eq_keyPoly_div hk hx0 hxn ha hb]
  have hc_lt : testQuality a b < 1 := (testQuality_lt_one_iff ha hb).mpr hab
  have hc_pos : 0 < testQuality a b := testQuality_pos ha hb
  have hd_gt : 1 < (testQuality a b)⁻¹ := one_lt_inv₀ hc_pos |>.mpr hc_lt
  have hden_pos : 0 < (keyPoly k (n - 1 - k) (testQuality a b)⁻¹).coeff x :=
    keyPoly_coeff_pos (by linarith) (by omega)
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr hx0
  have hdiff := keyPoly_coeff_diff_identity hk1 hx0 (by omega : x ≤ k + (n - 1 - k))
    (testQuality a b)⁻¹
  rw [show k + (n - 1 - k) + 1 - x = n - x by omega] at hdiff
  have hrhs_neg : (k : ℝ) * (1 - (testQuality a b)⁻¹) *
      (keyPoly (k - 1) (n - 1 - k) (testQuality a b)⁻¹).coeff (x - 1) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hk1) (sub_neg.mpr hd_gt))
      (keyPoly_coeff_pos (by linarith) (by omega : x - 1 ≤ (k - 1) + (n - 1 - k)))
  have hlt : ((n - x : ℕ) : ℝ) * (keyPoly k (n - 1 - k) (testQuality a b)⁻¹).coeff (x - 1) <
      (x : ℝ) * (keyPoly k (n - 1 - k) (testQuality a b)⁻¹).coeff x := by linarith
  rw [div_mul_div_comm, div_lt_one (mul_pos hx_pos hden_pos)]
  exact hlt

/-- Boundary case $a + b = 1$: $r_{n,k}(x) = 1$ for $k < n$ and $0 < x < n$. -/
theorem lem2_keyRatio_eq_one_of_add_eq_one {n k x : ℕ} (hk : k < n) (hx0 : 0 < x) (hxn : x < n)
    {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hab : a + b = 1) :
    keyRatio n k a b x = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact lem2_keyRatio_zero_locks hx0 hxn ha hb
  · rw [lem2_keyRatio_eq_keyPoly_div hk hx0 hxn ha hb]
    have hc_eq : testQuality a b = 1 := (testQuality_eq_one_iff ha hb).mpr hab
    have hd_eq : (testQuality a b)⁻¹ = 1 := by rw [hc_eq, inv_one]
    have hden_pos : 0 < (keyPoly k (n - 1 - k) (testQuality a b)⁻¹).coeff x :=
      keyPoly_coeff_pos (by rw [hd_eq]; exact zero_lt_one) (by omega)
    have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr hx0
    have hdiff := keyPoly_coeff_diff_identity hk1 hx0 (by omega : x ≤ k + (n - 1 - k))
      (testQuality a b)⁻¹
    rw [show k + (n - 1 - k) + 1 - x = n - x by omega, hd_eq, sub_self, mul_zero, zero_mul,
      sub_eq_zero] at hdiff
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_pos hx_pos hden_pos).ne', hd_eq]
    exact hdiff

end PolynomialRepresentationAndLemma2C

end Papers.arxiv_2307_01810

