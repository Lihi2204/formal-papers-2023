module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borzoo Rassouli, Deniz Gündüz,
   "Information-Theoretic Privacy-Preserving Schemes Based On Perfect Privacy", arXiv:2301.11754
   (v1), https://arxiv.org/abs/2301.11754. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PaperLib.InformationTheory.Entropy.Conditional

import Mathlib.Analysis.Convex.Caratheodory
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity

/-!
# Base-2 Information Measures, Markov Chains, and Upper Concave Envelopes

Foundational base-2 information-theoretic quantities on finite probability mass functions (PMFs),
conditional channels, Markov chains, data processing inequalities, chain rules, channel-mixture
convexity, and the upper concave envelope operator `upperConcaveEnvelope` (`Definition 1`) for
`arXiv:2301.11754v1`.

## Main declarations

- `Papers.arxiv_2301_11754.log2`, `Papers.arxiv_2301_11754.posPart`,
  `Papers.arxiv_2301_11754.binEntropy2`, `Papers.arxiv_2301_11754.pmfReal`: base-2 logarithm,
  positive part $(x)^+ = \max\{0, x\}$, base-2 binary entropy $H_b(p)$, and real-valued PMF mass.
- `Papers.arxiv_2301_11754.entropy2`, `Papers.arxiv_2301_11754.condEntropy2`,
  `Papers.arxiv_2301_11754.mutualInfo2`, `Papers.arxiv_2301_11754.condMutualInfo2`: base-2
  Shannon entropy $H(X)$, conditional entropy $H(X \mid Y)$, mutual information $I(X; Y)$, and
  conditional mutual information $I(X; Y \mid Z)$ on finite alphabets.
- `Papers.arxiv_2301_11754.channelJoint`, `Papers.arxiv_2301_11754.channelMix`,
  `Papers.arxiv_2301_11754.mutualInfo2_channelJoint_mix_le`: joint PMF $p_X \cdot p_{Y|X}$ and
  convexity of $I(X; Y)$ in $p_{Y|X}$ for fixed $p_X$.
- `Papers.arxiv_2301_11754.IsMarkovChain`,
  `Papers.arxiv_2301_11754.mutualInfo2_data_processing`,
  `Papers.arxiv_2301_11754.mutualInfo2_chain_rule`: Markov chain characterization $X - Y - Z$,
  data processing inequalities, and mutual information chain rules.
- `Papers.arxiv_2301_11754.upperConcaveEnvelope`,
  `Papers.arxiv_2301_11754.lowerConvexEnvelope`: upper concave envelope
  $\mathrm{uce}_{[\mathcal{P}]}(x)$ and lower convex envelope $\mathrm{lce}_{[\mathcal{P}]}(x)$ of
  a finite point set $\mathcal{P} \subset \mathbb{R}^2$, with concavity/convexity, point domination,
  least-concave-majorant optimality, and convex-hull membership.

## Source correspondence

- Section I (`Notations`, `arXiv:2301.11754v1`): base-2 logarithm, binary entropy $H_b(t)$,
  positive part $(x)^+$, support $\mathrm{supp}(X, Y)$, and discrete Shannon/conditional/mutual
  information quantities.
- Section II (`Definition 1`, and `Footnote 4`): `upperConcaveEnvelope`,
  `lowerConvexEnvelope`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_11754

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-! ### Base-2 Logarithm, Positive Part, and Binary Entropy -/

section RealPrimitives

/-- Base-2 logarithm $\log_2 x = \ln x / \ln 2$ (totalized to $0$ for $x \le 0$). -/
@[nolint defsWithUnderscore] def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

/-- Definitional unfolding of `log2`. -/
lemma log2_def (x : ℝ) : log2 x = Real.log x / Real.log 2 := by unfold log2; rfl

/-- $\log_2 1 = 0$. -/
@[simp, grind =] lemma log2_one : log2 1 = 0 := by simp [log2_def]

/-- $\log_2 2 = 1$. -/
@[simp, grind =] lemma log2_two : log2 2 = 1 := by
  rw [log2_def, div_self log_two_pos.ne']

/-- Positivity of $\log_2 x$ for $x > 1$. -/
lemma log2_pos {x : ℝ} (hx : 1 < x) : 0 < log2 x :=
  div_pos (Real.log_pos hx) log_two_pos

/-- Nonnegativity of $\log_2 x$ for $x \ge 1$. -/
lemma log2_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ log2 x :=
  div_nonneg (Real.log_nonneg hx) log_two_pos.le

/-- Monotonicity of $\log_2$ on $(0, \infty)$. -/
lemma log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) log_two_pos.le

/-- Strict monotonicity of $\log_2$ on $(0, \infty)$. -/
lemma log2_lt_log2 {x y : ℝ} (hx : 0 < x) (hxy : x < y) : log2 x < log2 y :=
  div_lt_div_of_pos_right (Real.log_lt_log hx hxy) log_two_pos

/-- Product law $\log_2(xy) = \log_2 x + \log_2 y$ for $x, y \ne 0$. -/
lemma log2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : log2 (x * y) = log2 x + log2 y := by
  rw [log2_def, Real.log_mul hx hy, add_div, ← log2_def, ← log2_def]

/-- Quotient law $\log_2(x / y) = \log_2 x - \log_2 y$ for $x, y \ne 0$. -/
lemma log2_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : log2 (x / y) = log2 x - log2 y := by
  rw [log2_def, Real.log_div hx hy, sub_div, ← log2_def, ← log2_def]

/-- Positive part $(x)^+ = \max\{0, x\}$. -/
@[nolint defsWithUnderscore] def posPart (x : ℝ) : ℝ := max 0 x

/-- Definitional unfolding of `posPart`. -/
lemma posPart_def (x : ℝ) : posPart x = max 0 x := by unfold posPart; rfl

/-- Nonnegativity of `posPart x`. -/
@[simp] lemma posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_left 0 x

/-- Self-inequality `x ≤ posPart x`. -/
lemma le_posPart (x : ℝ) : x ≤ posPart x := le_max_right 0 x

/-- When $0 \le x$, $(x)^+ = x$. -/
@[simp, grind =] lemma posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x :=
  max_eq_right hx

/-- When $x \le 0$, $(x)^+ = 0$. -/
@[simp, grind =] lemma posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 :=
  max_eq_left hx

/-- Monotonicity of `posPart`. -/
lemma posPart_le_posPart {x y : ℝ} (hxy : x ≤ y) : posPart x ≤ posPart y :=
  max_le_max_left 0 hxy

/-- Base-2 binary entropy function $H_b(p) = (-p \ln p - (1 - p) \ln(1 - p)) / \ln 2$. -/
@[nolint defsWithUnderscore] def binEntropy2 (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

/-- Definitional unfolding of `binEntropy2`. -/
lemma binEntropy2_def (p : ℝ) : binEntropy2 p = Real.binEntropy p / Real.log 2 := by
  unfold binEntropy2; rfl

/-- $H_b(0) = 0$. -/
@[simp, grind =] lemma binEntropy2_zero : binEntropy2 0 = 0 := by
  simp [binEntropy2_def]

/-- $H_b(1) = 0$. -/
@[simp, grind =] lemma binEntropy2_one : binEntropy2 1 = 0 := by
  simp [binEntropy2_def]

/-- $H_b(1/2) = 1$ bit. -/
@[simp, grind =] lemma binEntropy2_half : binEntropy2 2⁻¹ = 1 := by
  rw [binEntropy2_def, Real.binEntropy_two_inv, div_self log_two_pos.ne']

/-- Symmetry $H_b(1 - p) = H_b(p)$. -/
@[simp, grind =] lemma binEntropy2_one_sub (p : ℝ) : binEntropy2 (1 - p) = binEntropy2 p := by
  rw [binEntropy2_def, Real.binEntropy_one_sub, ← binEntropy2_def]

/-- Nonnegativity of $H_b(p)$ on $[0, 1]$. -/
lemma binEntropy2_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropy2 p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) log_two_pos.le

/-- Positivity of $H_b(p)$ on $(0, 1)$. -/
lemma binEntropy2_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < binEntropy2 p :=
  div_pos (Real.binEntropy_pos hp0 hp1) log_two_pos

/-- Upper bound $H_b(p) \le 1$ bit for all $p \in \mathbb{R}$. -/
lemma binEntropy2_le_one (p : ℝ) : binEntropy2 p ≤ 1 := by
  rw [binEntropy2_def, div_le_one log_two_pos]
  exact Real.binEntropy_le_log_two

/-- Strict inequality $H_b(p) < 1$ when $p \ne 1/2$. -/
lemma binEntropy2_lt_one_iff {p : ℝ} : binEntropy2 p < 1 ↔ p ≠ 2⁻¹ := by
  rw [binEntropy2_def, div_lt_one log_two_pos, Real.binEntropy_lt_log_two]

/-- Strict monotonicity of $H_b$ on $[0, 1/2]$. -/
lemma binEntropy2_strictMonoOn : StrictMonoOn binEntropy2 (Icc 0 2⁻¹) := fun _ hx _ hy hxy ↦
  div_lt_div_of_pos_right (Real.binEntropy_strictMonoOn hx hy hxy) log_two_pos

/-- Strict antitonicity of $H_b$ on $[1/2, 1]$. -/
lemma binEntropy2_strictAntiOn : StrictAntiOn binEntropy2 (Icc 2⁻¹ 1) := fun _ hx _ hy hxy ↦
  div_lt_div_of_pos_right (Real.binEntropy_strictAntiOn hx hy hxy) log_two_pos

/-- Monotonicity of $H_b$ on $[0, 1/2]$. -/
lemma binEntropy2_monoOn : MonotoneOn binEntropy2 (Icc 0 2⁻¹) :=
  binEntropy2_strictMonoOn.monotoneOn

/-- Antitonicity of $H_b$ on $[1/2, 1]$. -/
lemma binEntropy2_antiOn : AntitoneOn binEntropy2 (Icc 2⁻¹ 1) :=
  binEntropy2_strictAntiOn.antitoneOn

/-- Strict concavity of $H_b$ on $[0, 1]$. -/
lemma strictConcaveOn_binEntropy2 : StrictConcaveOn ℝ (Icc 0 1) binEntropy2 := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := Real.strictConcave_binEntropy.2 hx hy hxy ha hb hab
  simp only [binEntropy2_def, smul_eq_mul]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_lt_div_of_pos_right h log_two_pos

/-- Concavity of $H_b$ on $[0, 1]$. -/
lemma concaveOn_binEntropy2 : ConcaveOn ℝ (Icc 0 1) binEntropy2 :=
  strictConcaveOn_binEntropy2.concaveOn

/-- Subadditivity of $H_b$: for $a, b \ge 0$ with $a + b \le 1$,
$H_b(a + b) \le H_b(a) + H_b(b)$. -/
lemma binEntropy2_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    binEntropy2 (a + b) ≤ binEntropy2 a + binEntropy2 b := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hs0 | hs_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · set s := a + b
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs_pos.le, hab⟩
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have ha_eq : (a / s) • s + (b / s) • (0 : ℝ) = a := by
      rw [smul_eq_mul, smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ a hs_pos.ne']
    have hb_eq : (b / s) • s + (a / s) • (0 : ℝ) = b := by
      rw [smul_eq_mul, smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ b hs_pos.ne']
    have h1 := concaveOn_binEntropy2.2 hs_mem h0_mem (div_nonneg ha hs_pos.le)
      (div_nonneg hb hs_pos.le) (by rw [← add_div, div_self hs_pos.ne'])
    have h2 := concaveOn_binEntropy2.2 hs_mem h0_mem (div_nonneg hb hs_pos.le)
      (div_nonneg ha hs_pos.le) (by rw [← add_div, add_comm b a, div_self hs_pos.ne'])
    rw [ha_eq] at h1
    rw [hb_eq] at h2
    simp only [smul_eq_mul, binEntropy2_zero, mul_zero, add_zero] at h1 h2
    have hsum : (a / s) * binEntropy2 s + (b / s) * binEntropy2 s = binEntropy2 s := by
      rw [← add_mul, ← add_div, div_self hs_pos.ne', one_mul]
    linarith

/-- Continuity of $H_b$. -/
@[fun_prop] lemma continuous_binEntropy2 : Continuous binEntropy2 :=
  Real.binEntropy_continuous.div_const _

/-- Expansion $H_b(p) = (\mathrm{negMulLog}(p) + \mathrm{negMulLog}(1 - p)) / \ln 2$. -/
lemma binEntropy2_eq_negMulLog (p : ℝ) :
    binEntropy2 p = (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2 := by
  rw [binEntropy2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

end RealPrimitives

/-! ### Finite-Alphabet PMF Real Masses and Base-2 Shannon Measures -/

section PMFEntropyAndMutualInfo

variable {X Y Z U : Type*}

/-- Real-valued probability mass $p(x) \in [0, 1]$ of a PMF `p` at `x`. -/
@[nolint defsWithUnderscore] def pmfReal (p : PMF X) (x : X) : ℝ := (p x).toReal

/-- Definitional unfolding of `pmfReal`. -/
lemma pmfReal_def (p : PMF X) (x : X) : pmfReal p x = (p x).toReal := by unfold pmfReal; rfl

/-- Nonnegativity of `pmfReal p x`. -/
@[simp] lemma pmfReal_nonneg (p : PMF X) (x : X) : 0 ≤ pmfReal p x := ENNReal.toReal_nonneg

/-- Upper bound `pmfReal p x ≤ 1`. -/
@[simp] lemma pmfReal_le_one (p : PMF X) (x : X) : pmfReal p x ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)

/-- Positivity characterization `0 < pmfReal p x ↔ p x ≠ 0`. -/
lemma pmfReal_pos_iff (p : PMF X) (x : X) : 0 < pmfReal p x ↔ p x ≠ 0 :=
  ENNReal.toReal_pos_iff.trans
    ⟨fun h ↦ h.1.ne', fun h ↦ ⟨pos_iff_ne_zero.mpr h, (p.apply_ne_top x).lt_top⟩⟩

/-- Vanishing characterization `pmfReal p x = 0 ↔ p x = 0`. -/
lemma pmfReal_eq_zero_iff (p : PMF X) (x : X) : pmfReal p x = 0 ↔ p x = 0 := by
  rw [pmfReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (p.apply_ne_top x)]

/-- Extensionality of PMFs via `pmfReal`. -/
lemma pmf_ext_real {p q : PMF X} (h : ∀ x, pmfReal p x = pmfReal q x) : p = q :=
  PMF.ext fun x ↦ (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (q.apply_ne_top x)).1 (h x)

/-- Sum of `pmfReal p x` over a finite alphabet equals $1$. -/
@[simp] lemma sum_pmfReal_eq_one [Fintype X] (p : PMF X) : ∑ x : X, pmfReal p x = 1 := by
  simp_rw [pmfReal_def]
  rw [← ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x),
    ← tsum_eq_sum (s := Finset.univ) (L := SummationFilter.unconditional X)
      fun x hx ↦ False.elim (hx (Finset.mem_univ x)),
    p.tsum_coe, ENNReal.toReal_one]

private lemma pmfReal_map_fiber {α β : Type*} (f : α → β) (p : PMF α)
    (s : Finset α) (b : β) (hs : ∀ a, f a = b ↔ a ∈ s) :
    pmfReal (p.map f) b = ∑ a ∈ s, pmfReal p a := by
  classical
  rw [pmfReal_def, PMF.map_apply, tsum_eq_sum (s := s) fun a ha ↦
    ite_eq_right fun h ↦ ha ((hs a).1 h.symm)]
  rw [ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [p.apply_ne_top])]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [ite_eq_left ((hs a).2 ha).symm, pmfReal_def]

/-- Pointwise real mass of `p.map e` under an equivalence `e : α ≃ β`. -/
@[simp, grind =] lemma pmfReal_map_equiv {α β : Type*} (e : α ≃ β) (p : PMF α) (b : β) :
    pmfReal (p.map e) b = pmfReal p (e.symm b) := by
  rw [pmfReal_def, PMF.map_apply, tsum_eq_single (e.symm b) fun a ha ↦ by
    split_ifs with h
    · exact False.elim (ha (e.injective (h.symm.trans (e.apply_symm_apply b).symm)))
    · rfl]
  simp [pmfReal_def]

/-- Pointwise real mass of a two-component mixture `p.mix hab q`. -/
@[simp, grind =] lemma pmfReal_mix {α : Type*} {a b : ℝ≥0} (hab : a + b = 1)
    (p q : PMF α) (x : α) :
    pmfReal (p.mix hab q) x = (a : ℝ) * pmfReal p x + (b : ℝ) * pmfReal q x := by
  rw [pmfReal_def, PMF.mix_apply, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (q.apply_ne_top x)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    pmfReal_def, pmfReal_def]

private lemma shannonEntropyRVReal_pmf {α β : Type*} [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) {f : α → β} (hf : Measurable f) :
    shannonEntropyRVReal f p.toMeasure = pmfShannonEntropyReal (p.map f) := by
  rw [shannonEntropyRVReal_def, PMF.toMeasure_map f p hf, shannonEntropyReal_toMeasure]

private lemma shannonEntropyRVReal_id_pmf {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α) :
    shannonEntropyRVReal id p.toMeasure = pmfShannonEntropyReal p := by
  rw [shannonEntropyRVReal_def, Measure.map_id, shannonEntropyReal_toMeasure]

/-- Base-2 discrete Shannon entropy
$H(X) = \sum_{x} \mathrm{negMulLog}(p(x)) / \ln 2$ of `p : PMF X`. -/
def entropy2 [Fintype X] (p : PMF X) : ℝ := pmfShannonEntropyReal p / Real.log 2

/-- Definitional unfolding of `entropy2`. -/
lemma entropy2_def [Fintype X] (p : PMF X) :
    entropy2 p = (∑ x : X, Real.negMulLog (pmfReal p x)) / Real.log 2 := by
  unfold entropy2 pmfReal; rfl

/-- Nonnegativity of `entropy2 p`. -/
@[simp] lemma entropy2_nonneg [Fintype X] (p : PMF X) : 0 ≤ entropy2 p :=
  div_nonneg (pmfShannonEntropyReal_nonneg p) log_two_pos.le

/-- Cardinality upper bound $H(X) \le \log_2 |\mathcal{X}|$. -/
lemma entropy2_le_log2_card [Fintype X] (p : PMF X) :
    entropy2 p ≤ log2 (Fintype.card X : ℝ) :=
  div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card p) log_two_pos.le

/-- Entropy of a point mass `PMF.pure a` vanishes. -/
@[simp, grind =] lemma entropy2_pure [Fintype X] (a : X) : entropy2 (PMF.pure a) = 0 := by
  simp [entropy2, pmfShannonEntropyReal_pure]

/-- Invariance of `entropy2` under an equivalence `e : α ≃ β`. -/
lemma entropy2_map_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : PMF α) :
    entropy2 (p.map e) = entropy2 p := by
  rw [entropy2_def, entropy2_def]
  congr 1
  exact Fintype.sum_equiv e.symm _ _ fun b ↦ by simp [pmfReal_map_equiv]

/-- Concavity of `entropy2`: $a H(p) + b H(q) \le H(a p + b q)$. -/
lemma entropy2_mix_le [Fintype X] {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF X) :
    (a : ℝ) * entropy2 p + (b : ℝ) * entropy2 q ≤ entropy2 (p.mix hab q) := by
  have h := add_mul_pmfShannonEntropyReal_le_mix hab p q
  rw [entropy2, entropy2, entropy2, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h log_two_pos.le

/-- Strict concavity of `entropy2`: for $a, b > 0$ with $a + b = 1$ and $p \ne q$,
$a H(p) + b H(q) < H(a p + b q)$. -/
lemma entropy2_mix_lt_of_ne [Fintype X] {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) {p q : PMF X} (hne : p ≠ q) :
    (a : ℝ) * entropy2 p + (b : ℝ) * entropy2 q < entropy2 (p.mix hab q) := by
  have hle := entropy2_mix_le hab p q
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  rw [entropy2, entropy2, entropy2, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
    div_eq_div_iff log_two_pos.ne' log_two_pos.ne', mul_left_inj' log_two_pos.ne'] at heq
  exact (add_mul_pmfShannonEntropyReal_eq_mix_iff ha hb hab p q).1 heq

/-- Entropy of a binary PMF `p : PMF Bool` equals $H_b(p(\mathrm{true}))$. -/
lemma entropy2_bool (p : PMF Bool) : entropy2 p = binEntropy2 (pmfReal p true) := by
  rw [entropy2_def, Fintype.sum_bool, binEntropy2_eq_negMulLog]
  have hsum : pmfReal p true + pmfReal p false = 1 := by
    rw [← Fintype.sum_bool]; exact sum_pmfReal_eq_one p
  rw [show pmfReal p false = 1 - pmfReal p true by linarith]

/-- Entropy of a two-element `PMF (Fin 2)` equals $H_b(p(0))$. -/
lemma entropy2_fin2 (p : PMF (Fin 2)) : entropy2 p = binEntropy2 (pmfReal p 0) := by
  rw [entropy2_def, Fin.sum_univ_two, binEntropy2_eq_negMulLog]
  have hsum : pmfReal p 0 + pmfReal p 1 = 1 := by
    rw [← Fin.sum_univ_two]; exact sum_pmfReal_eq_one p
  rw [show pmfReal p 1 = 1 - pmfReal p 0 by linarith]

/-- Deterministic pushforward contraction $H(f(X)) \le H(X)$. -/
lemma entropy2_map_le [Fintype X] [Fintype Y] (p : PMF X) (f : X → Y) :
    entropy2 (p.map f) ≤ entropy2 p :=
  div_le_div_of_nonneg_right (pmfShannonEntropyReal_map_le p f) log_two_pos.le

/-- Support-restricted cardinality bound: if $p$ is supported on `s`, then
$H(X) \le \log_2 |s|$. -/
lemma entropy2_le_log2_card_of_support_subset [Fintype X] (p : PMF X) (s : Finset X)
    (hsub : p.support ⊆ (s : Set X)) : entropy2 p ≤ log2 (s.card : ℝ) := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  let q : PMF s := PMF.ofFintype (fun z ↦ p z.1) (by
    rw [← p.tsum_coe,
      tsum_eq_sum (s := Finset.univ) (L := SummationFilter.unconditional X)
        fun x hx ↦ False.elim (hx (Finset.mem_univ x)),
      Finset.sum_coe_sort s p]
    exact Finset.sum_subset (Finset.subset_univ s) fun x _ hxs ↦
      (p.apply_eq_zero_iff x).2 fun hxp ↦ hxs (hsub hxp))
  have hent : entropy2 p = entropy2 q := by
    rw [entropy2_def, entropy2_def]
    congr 1
    rw [show (∑ z : s, Real.negMulLog (pmfReal q z)) =
        ∑ x ∈ s, Real.negMulLog (pmfReal p x) from
      Finset.sum_coe_sort s fun x ↦ Real.negMulLog (pmfReal p x)]
    exact (Finset.sum_subset (Finset.subset_univ s) fun x _ hxs ↦ by
      have hp0 : pmfReal p x = 0 := (pmfReal_eq_zero_iff p x).2
        ((p.apply_eq_zero_iff x).2 fun hxp ↦ hxs (hsub hxp))
      simp [hp0]).symm
  rw [hent]
  simpa [Fintype.card_coe] using entropy2_le_log2_card q

/-- First marginal of a joint PMF on `X × Y`. -/
@[nolint defsWithUnderscore] def jointFst (pXY : PMF (X × Y)) : PMF X := pXY.map Prod.fst

/-- Second marginal of a joint PMF on `X × Y`. -/
@[expose] def jointSnd (pXY : PMF (X × Y)) : PMF Y := pXY.map Prod.snd

/-- Definitional unfolding of `jointFst`. -/
lemma jointFst_def (pXY : PMF (X × Y)) : jointFst pXY = pXY.map Prod.fst := by unfold jointFst; rfl

/-- Definitional unfolding of `jointSnd`. -/
lemma jointSnd_def (pXY : PMF (X × Y)) : jointSnd pXY = pXY.map Prod.snd := by unfold jointSnd; rfl

/-- Pointwise real mass of `jointFst pXY`. -/
@[simp, grind =] lemma pmfReal_jointFst [Fintype Y] (pXY : PMF (X × Y)) (x : X) :
    pmfReal (jointFst pXY) x = ∑ y : Y, pmfReal pXY (x, y) := by
  rw [jointFst_def, pmfReal_map_fiber Prod.fst pXY
    ((Finset.univ : Finset Y).map ⟨fun y ↦ (x, y), fun y₁ y₂ h ↦ (Prod.mk.inj h).2⟩) x
    (fun ⟨a, b⟩ ↦ ⟨fun h ↦ by cases h; exact Finset.mem_map.2 ⟨b, Finset.mem_univ b, rfl⟩,
      fun h ↦ by obtain ⟨y, _, hy⟩ := Finset.mem_map.1 h; cases hy; rfl⟩),
    Finset.sum_map]
  rfl

/-- Pointwise real mass of `jointSnd pXY`. -/
@[simp, grind =] lemma pmfReal_jointSnd [Fintype X] (pXY : PMF (X × Y)) (y : Y) :
    pmfReal (jointSnd pXY) y = ∑ x : X, pmfReal pXY (x, y) := by
  rw [jointSnd_def, pmfReal_map_fiber Prod.snd pXY
    ((Finset.univ : Finset X).map ⟨fun x ↦ (x, y), fun x₁ x₂ h ↦ (Prod.mk.inj h).1⟩) y
    (fun ⟨a, b⟩ ↦ ⟨fun h ↦ by cases h; exact Finset.mem_map.2 ⟨a, Finset.mem_univ a, rfl⟩,
      fun h ↦ by obtain ⟨x, _, hx⟩ := Finset.mem_map.1 h; cases hx; rfl⟩),
    Finset.sum_map]
  rfl

private lemma condEntropy2_aux [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (pXY : PMF (X × Y)) :
    condEntropyRVReal Prod.fst Prod.snd pXY.toMeasure / Real.log 2 =
      entropy2 pXY - entropy2 (jointSnd pXY) := by
  have hprod := shannonEntropyRVReal_prod_eq_right
    (U := Prod.fst) (V := Prod.snd) (P := pXY.toMeasure)
    measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hid : shannonEntropyRVReal (fun z : X × Y ↦ (z.1, z.2)) pXY.toMeasure =
      pmfShannonEntropyReal pXY :=
    shannonEntropyRVReal_id_pmf pXY
  have hsnd : shannonEntropyRVReal Prod.snd pXY.toMeasure =
      pmfShannonEntropyReal (jointSnd pXY) :=
    shannonEntropyRVReal_pmf pXY measurable_snd
  rw [hid, hsnd] at hprod
  rw [entropy2, entropy2, ← sub_div, show pmfShannonEntropyReal pXY -
    pmfShannonEntropyReal (jointSnd pXY) = condEntropyRVReal Prod.fst Prod.snd pXY.toMeasure
    by linarith]

/-- Base-2 conditional Shannon entropy $H(X \mid Y) = H(X, Y) - H(Y)$ for a joint PMF `pXY`. -/
@[nolint defsWithUnderscore] def condEntropy2 [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) : ℝ :=
  entropy2 pXY - entropy2 (jointSnd pXY)

/-- Definitional unfolding of `condEntropy2`. -/
lemma condEntropy2_def [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    condEntropy2 pXY = entropy2 pXY - entropy2 (jointSnd pXY) := by unfold condEntropy2; rfl

/-- Chain rule $H(X, Y) = H(Y) + H(X \mid Y)$. -/
lemma entropy2_eq_add_condEntropy2 [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    entropy2 pXY = entropy2 (jointSnd pXY) + condEntropy2 pXY := by
  rw [condEntropy2_def]; ring

/-- Nonnegativity of conditional entropy $H(X \mid Y) \ge 0$. -/
@[simp] lemma condEntropy2_nonneg [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    0 ≤ condEntropy2 pXY := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [condEntropy2_def, ← condEntropy2_aux]
  exact div_nonneg (condEntropyRVReal_nonneg Prod.fst Prod.snd pXY.toMeasure) log_two_pos.le

/-- Conditioning reduces entropy: $H(X \mid Y) \le H(X)$. -/
lemma condEntropy2_le_entropy [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    condEntropy2 pXY ≤ entropy2 (jointFst pXY) := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [condEntropy2_def, ← condEntropy2_aux]
  have hle := condEntropyRVReal_le_shannonEntropyRVReal
    (U := Prod.fst) (V := Prod.snd) (P := pXY.toMeasure)
    measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hfst : shannonEntropyRVReal Prod.fst pXY.toMeasure =
      pmfShannonEntropyReal (jointFst pXY) :=
    shannonEntropyRVReal_pmf pXY measurable_fst
  rw [hfst] at hle
  exact div_le_div_of_nonneg_right hle log_two_pos.le

/-- Cardinality upper bound $H(X \mid Y) \le \log_2 |\mathcal{X}|$. -/
lemma condEntropy2_le_log2_card [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    condEntropy2 pXY ≤ log2 (Fintype.card X : ℝ) :=
  (condEntropy2_le_entropy pXY).trans (entropy2_le_log2_card _)

/-- Conditional PMF $p_{X|Y}(\cdot \mid y)$ when $p_Y(y) > 0$. -/
def condPMF (pXY : PMF (X × Y)) (y : Y) (hy : jointSnd pXY y ≠ 0) : PMF X :=
  (pXY.fiberCond Prod.snd y hy).map Prod.fst

/-- Definitional unfolding of `condPMF`. -/
lemma condPMF_def (pXY : PMF (X × Y)) (y : Y) (hy : jointSnd pXY y ≠ 0) :
    condPMF pXY y hy = (pXY.fiberCond Prod.snd y hy).map Prod.fst := by unfold condPMF; rfl

/-- Pointwise real mass of `condPMF pXY y hy`. -/
@[simp, grind =] lemma pmfReal_condPMF (pXY : PMF (X × Y)) (y : Y)
    (hy : jointSnd pXY y ≠ 0) (x : X) :
    pmfReal (condPMF pXY y hy) x = pmfReal pXY (x, y) / pmfReal (jointSnd pXY) y := by
  classical
  have hfc : ∀ z : X × Y, (pXY.fiberCond Prod.snd y hy) z =
      if Prod.snd z = y then pXY z * (jointSnd pXY y)⁻¹ else 0 := fun z ↦ by
    rw [PMF.fiberCond_apply pXY Prod.snd y hy z]
    by_cases hz : Prod.snd z = y
    · simp [hz, jointSnd_def]
    · simp [hz]
  dsimp only [condPMF]
  rw [pmfReal_def, PMF.map_apply,
    tsum_eq_single (x, y) (fun ⟨x', y'⟩ hne ↦ by
      split_ifs with h
      · cases h
        have hy' : y' ≠ y := fun heq ↦ hne (Prod.ext rfl heq)
        have h0 : (pXY.fiberCond Prod.snd y hy) (x', y') = 0 := by
          rw [hfc]
          exact ite_eq_right fun hmem ↦ hy' hmem
        exact h0
      · rfl)]
  rw [ite_eq_left rfl, hfc]
  simp [pmfReal_def, div_eq_mul_inv]

/-- Fiber expansion of conditional entropy:
$H(X \mid Y) = \sum_{y : p_Y(y) > 0} p_Y(y) H(X \mid Y = y)$. -/
lemma condEntropy2_eq_sum [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    condEntropy2 pXY = ∑ y : Y, if hy : jointSnd pXY y ≠ 0 then
      pmfReal (jointSnd pXY) y * entropy2 (condPMF pXY y hy) else 0 := by
  rw [condEntropy2_def, entropy2_def, entropy2_def, ← sub_div,
    Fintype.sum_prod_type, Finset.sum_comm]
  have hrhs : (∑ y : Y, if hy : jointSnd pXY y ≠ 0 then
      pmfReal (jointSnd pXY) y * entropy2 (condPMF pXY y hy) else 0) =
      (∑ y : Y, if hy : jointSnd pXY y ≠ 0 then
        pmfReal (jointSnd pXY) y * ∑ x : X, Real.negMulLog (pmfReal (condPMF pXY y hy) x)
      else 0) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hy
    · simp only [entropy2_def]; ring
    · simp
  rw [hrhs]; congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : jointSnd pXY y = 0
  · have hyr : pmfReal (jointSnd pXY) y = 0 := (pmfReal_eq_zero_iff _ _).2 hy
    have hxy : ∀ x : X, pmfReal pXY (x, y) = 0 := fun x ↦ by
      have hle : pmfReal pXY (x, y) ≤ ∑ x' : X, pmfReal pXY (x', y) :=
        Finset.single_le_sum (f := fun x' ↦ pmfReal pXY (x', y))
          (fun _ _ ↦ pmfReal_nonneg _ _) (Finset.mem_univ x)
      rw [← pmfReal_jointSnd pXY y, hyr] at hle
      exact le_antisymm hle (pmfReal_nonneg _ _)
    simp [hy, hyr, hxy]
  · rw [dite_eq_left hy, Finset.mul_sum]
    have hy_pos : 0 < pmfReal (jointSnd pXY) y := (pmfReal_pos_iff _ _).2 hy
    have hterm : ∀ x : X,
        pmfReal (jointSnd pXY) y * Real.negMulLog (pmfReal (condPMF pXY y hy) x) =
          Real.negMulLog (pmfReal pXY (x, y)) -
            pmfReal pXY (x, y) * (-Real.log (pmfReal (jointSnd pXY) y)) := fun x ↦ by
      rw [pmfReal_condPMF]
      by_cases hxy : pmfReal pXY (x, y) = 0
      · simp [hxy]
      · rw [Real.negMulLog, Real.negMulLog, Real.log_div hxy hy_pos.ne']
        field_simp; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← pmfReal_jointSnd pXY y,
      Real.negMulLog]
    ring

/-- Fiber-support bound on conditional entropy: if every conditional distribution
$p_{X \mid Y}(\cdot \mid y)$ has at most $k$ nonzero entries ($k \ge 1$), then
$H(X \mid Y) \le \log_2 k$. -/
lemma condEntropy2_le_log2_card_of_fiber_support [Fintype X] [Fintype Y] (pXY : PMF (X × Y))
    {k : ℕ} (hk : 0 < k)
    (hsupp : ∀ y : Y, jointSnd pXY y ≠ 0 →
      (Finset.univ.filter fun x : X ↦ pXY (x, y) ≠ 0).card ≤ k) :
    condEntropy2 pXY ≤ log2 (k : ℝ) := by
  classical
  rw [condEntropy2_eq_sum]
  have hk_nn : 0 ≤ log2 (k : ℝ) := log2_nonneg (by exact_mod_cast hk)
  calc ∑ y : Y, (if hy : jointSnd pXY y ≠ 0 then
          pmfReal (jointSnd pXY) y * entropy2 (condPMF pXY y hy) else 0)
      ≤ ∑ y : Y, pmfReal (jointSnd pXY) y * log2 (k : ℝ) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        split_ifs with hy
        · refine mul_le_mul_of_nonneg_left ?_ (pmfReal_nonneg _ _)
          let s : Finset X := Finset.univ.filter fun x : X ↦ pXY (x, y) ≠ 0
          have hsub : (condPMF pXY y hy).support ⊆ (s : Set X) := by
            intro x hx
            rw [PMF.mem_support_iff, ← pmfReal_pos_iff, pmfReal_condPMF,
              div_pos_iff_of_pos_right ((pmfReal_pos_iff _ _).2 hy), pmfReal_pos_iff] at hx
            exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩)
          have hs_pos : (0 : ℝ) < s.card := by
            obtain ⟨x₀, hx₀⟩ := (condPMF pXY y hy).support_nonempty
            exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x₀, Finset.mem_coe.1 (hsub hx₀)⟩)
          exact (entropy2_le_log2_card_of_support_subset _ s hsub).trans
            (log2_le_log2 hs_pos (by exact_mod_cast hsupp y hy))
        · exact mul_nonneg (pmfReal_nonneg _ _) hk_nn
    _ = log2 (k : ℝ) := by rw [← Finset.sum_mul, sum_pmfReal_eq_one, one_mul]

/-- Vanishing of conditional entropy $H(X \mid Y) = 0$ iff $X$ is a deterministic function of $Y$
on $\mathrm{supp}(Y)$. -/
lemma condEntropy2_eq_zero_iff [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    condEntropy2 pXY = 0 ↔
      ∀ y : Y, jointSnd pXY y ≠ 0 → ∃ x : X, pXY (x, y) = jointSnd pXY y := by
  rw [condEntropy2_eq_sum]
  have hnn : ∀ y ∈ (Finset.univ : Finset Y),
      0 ≤ (if hy : jointSnd pXY y ≠ 0 then
        pmfReal (jointSnd pXY) y * entropy2 (condPMF pXY y hy) else 0) := fun y _ ↦ by
    split_ifs with hy
    · exact mul_nonneg (pmfReal_nonneg _ _) (entropy2_nonneg _)
    · exact le_rfl
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun h y hy ↦ ?_, fun h y _ ↦ ?_⟩
  · have h0 := h y (Finset.mem_univ y)
    rw [dite_eq_left hy, mul_eq_zero] at h0
    have hy_pos : 0 < pmfReal (jointSnd pXY) y := (pmfReal_pos_iff _ _).2 hy
    have hent0 : entropy2 (condPMF pXY y hy) = 0 := h0.resolve_left hy_pos.ne'
    rw [entropy2_def, div_eq_zero_iff, or_iff_left log_two_pos.ne'] at hent0
    obtain ⟨x, hx⟩ := (pmfShannonEntropyReal_eq_zero_iff (condPMF pXY y hy)).1 hent0
    refine ⟨x, ?_⟩
    have hrx : pmfReal (condPMF pXY y hy) x = 1 := by simp [hx, pmfReal_def]
    rw [pmfReal_condPMF, div_eq_one_iff_eq hy_pos.ne'] at hrx
    exact (ENNReal.toReal_eq_toReal_iff' (pXY.apply_ne_top (x, y))
      ((jointSnd pXY).apply_ne_top y)).1 hrx
  · split_ifs with hy
    · obtain ⟨x, hx⟩ := h y hy
      have hy_pos : 0 < pmfReal (jointSnd pXY) y := (pmfReal_pos_iff _ _).2 hy
      have hpure : condPMF pXY y hy = PMF.pure x := by
        refine pmf_ext_real fun x' ↦ ?_
        rw [pmfReal_condPMF]
        by_cases hx' : x' = x
        · subst hx'
          rw [pmfReal_def, hx, ← pmfReal_def, div_self hy_pos.ne', pmfReal_def, PMF.pure_apply,
            ite_eq_left rfl, ENNReal.toReal_one]
        · have h0 : pmfReal pXY (x', y) = 0 := by
            have hsum : pmfReal pXY (x', y) + pmfReal pXY (x, y) ≤
                ∑ a : X, pmfReal pXY (a, y) :=
              Finset.add_le_sum (f := fun a ↦ pmfReal pXY (a, y))
                (fun _ _ ↦ pmfReal_nonneg _ _) (Finset.mem_univ x') (Finset.mem_univ x) hx'
            have hxy_eq : pmfReal pXY (x, y) = pmfReal (jointSnd pXY) y := by
              simp only [pmfReal_def, hx]
            rw [← pmfReal_jointSnd pXY y, hxy_eq] at hsum
            linarith [pmfReal_nonneg pXY (x', y)]
          simp [h0, hx', pmfReal_def]
      rw [hpure, entropy2_pure, mul_zero]
    · rfl

/-- Base-2 mutual information $I(X; Y) = H(X) + H(Y) - H(X, Y)$ for a joint PMF `pXY`. -/
@[nolint defsWithUnderscore] def mutualInfo2 [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) : ℝ :=
  entropy2 (jointFst pXY) + entropy2 (jointSnd pXY) - entropy2 pXY

/-- Definitional unfolding of `mutualInfo2`. -/
lemma mutualInfo2_def [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    mutualInfo2 pXY = entropy2 (jointFst pXY) + entropy2 (jointSnd pXY) - entropy2 pXY := by
  unfold mutualInfo2; rfl

/-- Identity $I(X; Y) = H(X) - H(X \mid Y)$. -/
lemma mutualInfo2_eq_entropy_sub_condEntropy [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    mutualInfo2 pXY = entropy2 (jointFst pXY) - condEntropy2 pXY := by
  rw [mutualInfo2_def, condEntropy2_def]; ring

/-- Nonnegativity of mutual information $I(X; Y) \ge 0$. -/
@[simp] lemma mutualInfo2_nonneg [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    0 ≤ mutualInfo2 pXY := by
  rw [mutualInfo2_eq_entropy_sub_condEntropy]
  exact sub_nonneg.mpr (condEntropy2_le_entropy pXY)

/-- Symmetry $I(Y; X) = I(X; Y)$. -/
lemma mutualInfo2_swap [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    mutualInfo2 (pXY.map Prod.swap) = mutualInfo2 pXY := by
  have hfst : jointFst (pXY.map Prod.swap) = jointSnd pXY := by
    rw [jointFst_def, jointSnd_def, PMF.map_comp]; rfl
  have hsnd : jointSnd (pXY.map Prod.swap) = jointFst pXY := by
    rw [jointSnd_def, jointFst_def, PMF.map_comp]; rfl
  have hent : entropy2 (pXY.map Prod.swap) = entropy2 pXY :=
    entropy2_map_equiv (Equiv.prodComm (α := X) (β := Y)) pXY
  rw [mutualInfo2_def, hfst, hsnd, hent, mutualInfo2_def, add_comm]

/-- Invariance of `mutualInfo2` under coordinate equivalences `eX : X₁ ≃ X₂` and
`eY : Y₁ ≃ Y₂`. -/
lemma mutualInfo2_map_prodCongr {X₁ X₂ Y₁ Y₂ : Type*} [Fintype X₁] [Fintype X₂]
    [Fintype Y₁] [Fintype Y₂] (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂) (pXY : PMF (X₁ × Y₁)) :
    mutualInfo2 (pXY.map (Equiv.prodCongr eX eY)) = mutualInfo2 pXY := by
  have hfst : jointFst (pXY.map (Equiv.prodCongr eX eY)) = (jointFst pXY).map eX := by
    rw [jointFst_def, jointFst_def, PMF.map_comp, PMF.map_comp]; rfl
  have hsnd : jointSnd (pXY.map (Equiv.prodCongr eX eY)) = (jointSnd pXY).map eY := by
    rw [jointSnd_def, jointSnd_def, PMF.map_comp, PMF.map_comp]; rfl
  rw [mutualInfo2_def, hfst, hsnd, entropy2_map_equiv eX, entropy2_map_equiv eY,
    entropy2_map_equiv (Equiv.prodCongr eX eY), mutualInfo2_def]

/-- Symmetric identity $I(X; Y) = H(Y) - H(Y \mid X)$. -/
lemma mutualInfo2_eq_snd_sub_condEntropy_swap [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    mutualInfo2 pXY = entropy2 (jointSnd pXY) - condEntropy2 (pXY.map Prod.swap) := by
  rw [← mutualInfo2_swap, mutualInfo2_eq_entropy_sub_condEntropy, jointFst_def, PMF.map_comp]
  rfl

/-- Upper bound $I(X; Y) \le H(X)$. -/
lemma mutualInfo2_le_entropy_left [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    mutualInfo2 pXY ≤ entropy2 (jointFst pXY) := by
  rw [mutualInfo2_eq_entropy_sub_condEntropy]
  linarith [condEntropy2_nonneg pXY]

/-- Upper bound $I(X; Y) \le H(Y)$. -/
lemma mutualInfo2_le_entropy_right [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    mutualInfo2 pXY ≤ entropy2 (jointSnd pXY) := by
  rw [mutualInfo2_eq_snd_sub_condEntropy_swap]
  linarith [condEntropy2_nonneg (pXY.map Prod.swap)]

/-- Cardinality upper bound $I(X; Y) \le \log_2 |\mathcal{X}|$. -/
lemma mutualInfo2_le_log2_card_left [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    mutualInfo2 pXY ≤ log2 (Fintype.card X : ℝ) :=
  (mutualInfo2_le_entropy_left pXY).trans (entropy2_le_log2_card _)

/-- Cardinality upper bound $I(X; Y) \le \log_2 |\mathcal{Y}|$. -/
lemma mutualInfo2_le_log2_card_right [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    mutualInfo2 pXY ≤ log2 (Fintype.card Y : ℝ) :=
  (mutualInfo2_le_entropy_right pXY).trans (entropy2_le_log2_card _)

private lemma mutualInfo2_eq_toReal_mutualInfo [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (pXY : PMF (X × Y)) :
    mutualInfo2 pXY = (mutualInfo pXY.toMeasure).toReal / Real.log 2 := by
  rw [mutualInfo2_def, toReal_mutualInfo_eq pXY.toMeasure, entropy2, entropy2, entropy2]
  have hfst : shannonEntropyReal pXY.toMeasure.fst = pmfShannonEntropyReal (jointFst pXY) :=
    shannonEntropyRVReal_pmf pXY measurable_fst
  have hsnd : shannonEntropyReal pXY.toMeasure.snd = pmfShannonEntropyReal (jointSnd pXY) :=
    shannonEntropyRVReal_pmf pXY measurable_snd
  have htot : shannonEntropyReal pXY.toMeasure = pmfShannonEntropyReal pXY :=
    shannonEntropyReal_toMeasure pXY
  rw [hfst, hsnd, htot]; ring

/-- Independence characterization:
$I(X; Y) = 0 \iff p_{XY}(x, y) = p_X(x) p_Y(y)$ for all $x, y$. -/
lemma mutualInfo2_eq_zero_iff [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    mutualInfo2 pXY = 0 ↔
      ∀ x y, pmfReal pXY (x, y) = pmfReal (jointFst pXY) x * pmfReal (jointSnd pXY) y := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have hfst : pXY.toMeasure.fst = (jointFst pXY).toMeasure := by
    rw [Measure.fst, jointFst_def, PMF.toMeasure_map Prod.fst pXY measurable_fst]
  have hsnd : pXY.toMeasure.snd = (jointSnd pXY).toMeasure := by
    rw [Measure.snd, jointSnd_def, PMF.toMeasure_map Prod.snd pXY measurable_snd]
  rw [mutualInfo2_eq_toReal_mutualInfo pXY, div_eq_zero_iff, or_iff_left log_two_pos.ne',
    ENNReal.toReal_eq_zero_iff, or_iff_left (mutualInfo_ne_top_of_fintype pXY.toMeasure),
    mutualInfo_eq_zero_iff, hfst, hsnd]
  constructor
  · intro h x y
    have hxy := congrArg (fun m : Measure (X × Y) ↦ m.real {(x, y)}) h
    simp_rw [Measure.real] at hxy
    rw [pXY.toMeasure_apply_singleton (x, y) (measurableSet_singleton _),
      ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
      (jointFst pXY).toMeasure_apply_singleton x (measurableSet_singleton x),
      (jointSnd pXY).toMeasure_apply_singleton y (measurableSet_singleton y)] at hxy
    exact hxy
  · intro h
    have hpmf : pXY = ((jointFst pXY).toMeasure.prod (jointSnd pXY).toMeasure).toPMF := by
      refine pmf_ext_real fun ⟨x, y⟩ ↦ ?_
      rw [h x y, pmfReal_def (Measure.toPMF _), Measure.toPMF_apply, ← Set.singleton_prod_singleton,
        Measure.prod_prod, ENNReal.toReal_mul,
        (jointFst pXY).toMeasure_apply_singleton x (measurableSet_singleton x),
        (jointSnd pXY).toMeasure_apply_singleton y (measurableSet_singleton y),
        pmfReal_def, pmfReal_def]
    have hm : pXY.toMeasure = (jointFst pXY).toMeasure.prod (jointSnd pXY).toMeasure := by
      have := congrArg PMF.toMeasure hpmf
      rwa [Measure.toPMF_toMeasure] at this
    exact hm

/-- Joint PMF $p_X \cdot W$ formed by an input PMF `pX : PMF X` and channel `W : X → PMF Y`. -/
@[nolint defsWithUnderscore] def channelJoint (pX : PMF X) (W : X → PMF Y) : PMF (X × Y) :=
  pX.bind fun x ↦ (W x).map fun y ↦ (x, y)

/-- Definitional unfolding of `channelJoint`. -/
lemma channelJoint_def (pX : PMF X) (W : X → PMF Y) :
    channelJoint pX W = pX.bind fun x ↦ (W x).map fun y ↦ (x, y) := by
  unfold channelJoint; rfl

/-- Pointwise real mass of `channelJoint pX W`. -/
@[simp, grind =] lemma pmfReal_channelJoint (pX : PMF X) (W : X → PMF Y) (x : X) (y : Y) :
    pmfReal (channelJoint pX W) (x, y) = pmfReal pX x * pmfReal (W x) y := by
  rw [pmfReal_def, channelJoint, PMF.bind_apply, tsum_eq_single x fun x' hx' ↦ by
    rw [PMF.map_apply, tsum_eq_sum (s := (∅ : Finset Y)) fun y' _ ↦
      ite_eq_right fun h ↦ hx' (Prod.mk.inj h).1.symm, Finset.sum_empty, mul_zero]]
  rw [PMF.map_apply, tsum_eq_single y fun y' hy' ↦
    ite_eq_right fun h ↦ hy' (Prod.mk.inj h).2.symm, ite_eq_left rfl, ENNReal.toReal_mul,
    pmfReal_def, pmfReal_def]

/-- First marginal of `channelJoint pX W` equals `pX`. -/
@[simp] lemma jointFst_channelJoint (pX : PMF X) (W : X → PMF Y) :
    jointFst (channelJoint pX W) = pX := by
  rw [jointFst_def, channelJoint, PMF.map_bind]
  simp_rw [PMF.map_comp]
  change (pX.bind fun a ↦ (W a).map (Function.const Y a)) = pX
  simp only [PMF.map_const, PMF.bind_pure]

/-- Convex mixture of two channels `W₁, W₂ : X → PMF Y`. -/
@[expose] def channelMix (a b : ℝ≥0) (hab : a + b = 1) (W₁ W₂ : X → PMF Y) : X → PMF Y :=
  fun x ↦ (W₁ x).mix hab (W₂ x)

/-- Convexity of mutual information $I(X; Y)$ in the conditional distribution $p_{Y|X}$
for fixed input distribution $p_X$. -/
lemma mutualInfo2_channelJoint_mix_le [Fintype X] [Fintype Y] (pX : PMF X)
    {a b : ℝ≥0} (hab : a + b = 1) (W₁ W₂ : X → PMF Y) :
    mutualInfo2 (channelJoint pX (channelMix a b hab W₁ W₂)) ≤
      (a : ℝ) * mutualInfo2 (channelJoint pX W₁) + (b : ℝ) * mutualInfo2 (channelJoint pX W₂) := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  set p := channelJoint pX (channelMix a b hab W₁ W₂)
  set p₁ := channelJoint pX W₁
  set p₂ := channelJoint pX W₂
  have hp_mix : p = p₁.mix hab p₂ := by
    refine pmf_ext_real fun ⟨x, y⟩ ↦ ?_
    simp only [p, p₁, p₂, pmfReal_channelJoint, pmfReal_mix, channelMix]
    ring
  set ρ₁ := p₁.toMeasure
  set ρ₂ := p₂.toMeasure
  set ρ := p.toMeasure
  have hρ : ρ = a • ρ₁ + b • ρ₂ := by rw [show ρ = p.toMeasure from rfl, hp_mix, PMF.toMeasure_mix]
  have hfst₁ : ρ₁.fst = pX.toMeasure := by
    dsimp only [ρ₁]
    rw [Measure.fst, PMF.toMeasure_map Prod.fst p₁ measurable_fst, ← jointFst_def,
      jointFst_channelJoint]
  have hfst₂ : ρ₂.fst = pX.toMeasure := by
    dsimp only [ρ₂]
    rw [Measure.fst, PMF.toMeasure_map Prod.fst p₂ measurable_fst, ← jointFst_def,
      jointFst_channelJoint]
  have hfst : ρ.fst = pX.toMeasure := by
    dsimp only [ρ]
    rw [Measure.fst, PMF.toMeasure_map Prod.fst p measurable_fst, ← jointFst_def,
      jointFst_channelJoint]
  have hsnd : ρ.snd = a • ρ₁.snd + b • ρ₂.snd := by
    rw [Measure.snd, hρ, Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable]
    rfl
  have hprod : ρ.fst.prod ρ.snd = a • (ρ₁.fst.prod ρ₁.snd) + b • (ρ₂.fst.prod ρ₂.snd) := by
    rw [hfst, hsnd, hfst₁, hfst₂, Measure.prod_add, Measure.prod_smul_right,
      Measure.prod_smul_right]
  have hkl :=
    klDiv_smul_add_smul_le_add (μ₁ := ρ₁) (μ₂ := ρ₂)
      (ν₁ := ρ₁.fst.prod ρ₁.snd) (ν₂ := ρ₂.fst.prod ρ₂.snd) hab
  rw [← hρ, ← hprod, ← mutualInfo_def, ← mutualInfo_def, ← mutualInfo_def] at hkl
  rw [mutualInfo2_eq_toReal_mutualInfo p, mutualInfo2_eq_toReal_mutualInfo p₁,
    mutualInfo2_eq_toReal_mutualInfo p₂, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ log_two_pos.le
  have htr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (mutualInfo_ne_top_of_fintype ρ₁),
      ENNReal.mul_ne_top ENNReal.coe_ne_top (mutualInfo_ne_top_of_fintype ρ₂)⟩) hkl
  rwa [ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (mutualInfo_ne_top_of_fintype ρ₁))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (mutualInfo_ne_top_of_fintype ρ₂)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal] at htr

end PMFEntropyAndMutualInfo

/-! ### Conditional Mutual Information, Markov Chains, and Data Processing -/

section MarkovAndChainRules

variable {X Y Z U : Type*}

/-- Marginal `(X, Y)` of a triple joint PMF `pXYZ : PMF (X × Y × Z)`. -/
def tripleXY (pXYZ : PMF (X × Y × Z)) : PMF (X × Y) := pXYZ.map fun t ↦ (t.1, t.2.1)
lemma tripleXY_def (pXYZ : PMF (X × Y × Z)) : tripleXY pXYZ = pXYZ.map fun t ↦ (t.1, t.2.1) := by
  unfold tripleXY; rfl

/-- Marginal `(X, Z)` of a triple joint PMF `pXYZ : PMF (X × Y × Z)`. -/
def tripleXZ (pXYZ : PMF (X × Y × Z)) : PMF (X × Z) := pXYZ.map fun t ↦ (t.1, t.2.2)
lemma tripleXZ_def (pXYZ : PMF (X × Y × Z)) : tripleXZ pXYZ = pXYZ.map fun t ↦ (t.1, t.2.2) := by
  unfold tripleXZ; rfl

/-- Marginal `(Y, Z)` of a triple joint PMF `pXYZ : PMF (X × Y × Z)`. -/
def tripleYZ (pXYZ : PMF (X × Y × Z)) : PMF (Y × Z) := pXYZ.map fun t ↦ (t.2.1, t.2.2)
lemma tripleYZ_def (pXYZ : PMF (X × Y × Z)) : tripleYZ pXYZ = pXYZ.map fun t ↦ (t.2.1, t.2.2) := by
  unfold tripleYZ; rfl

/-- Marginal `X` of a triple joint PMF `pXYZ : PMF (X × Y × Z)`. -/
@[nolint defsWithUnderscore] def tripleX (pXYZ : PMF (X × Y × Z)) : PMF X := pXYZ.map Prod.fst
lemma tripleX_def (pXYZ : PMF (X × Y × Z)) : tripleX pXYZ = pXYZ.map Prod.fst := by
  unfold tripleX; rfl

/-- Marginal `Y` of a triple joint PMF `pXYZ : PMF (X × Y × Z)`. -/
@[nolint defsWithUnderscore] def tripleY (pXYZ : PMF (X × Y × Z)) : PMF Y := pXYZ.map fun t ↦ t.2.1
lemma tripleY_def (pXYZ : PMF (X × Y × Z)) : tripleY pXYZ = pXYZ.map fun t ↦ t.2.1 := by
  unfold tripleY; rfl

/-- Marginal `Z` of a triple joint PMF `pXYZ : PMF (X × Y × Z)`. -/
@[nolint defsWithUnderscore] def tripleZ (pXYZ : PMF (X × Y × Z)) : PMF Z := pXYZ.map fun t ↦ t.2.2
lemma tripleZ_def (pXYZ : PMF (X × Y × Z)) : tripleZ pXYZ = pXYZ.map fun t ↦ t.2.2 := by
  unfold tripleZ; rfl

/-- Pointwise real mass of `tripleXY pXYZ`. -/
@[simp, grind =] lemma pmfReal_tripleXY [Fintype Z] (pXYZ : PMF (X × Y × Z)) (x : X) (y : Y) :
    pmfReal (tripleXY pXYZ) (x, y) = ∑ z : Z, pmfReal pXYZ (x, y, z) := by
  rw [tripleXY, pmfReal_map_fiber (fun t : X × Y × Z ↦ (t.1, t.2.1)) pXYZ
    ((Finset.univ : Finset Z).map ⟨fun z ↦ (x, y, z),
      fun z₁ z₂ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2⟩) (x, y)
    (fun ⟨a, b, c⟩ ↦ ⟨fun h ↦ by cases h; exact Finset.mem_map.2 ⟨c, Finset.mem_univ c, rfl⟩,
      fun h ↦ by obtain ⟨z, _, hz⟩ := Finset.mem_map.1 h; cases hz; rfl⟩),
    Finset.sum_map]
  rfl

/-- Pointwise real mass of `tripleXZ pXYZ`. -/
@[simp, grind =] lemma pmfReal_tripleXZ [Fintype Y] (pXYZ : PMF (X × Y × Z)) (x : X) (z : Z) :
    pmfReal (tripleXZ pXYZ) (x, z) = ∑ y : Y, pmfReal pXYZ (x, y, z) := by
  rw [tripleXZ, pmfReal_map_fiber (fun t : X × Y × Z ↦ (t.1, t.2.2)) pXYZ
    ((Finset.univ : Finset Y).map ⟨fun y ↦ (x, y, z),
      fun y₁ y₂ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1⟩) (x, z)
    (fun ⟨a, b, c⟩ ↦ ⟨fun h ↦ by cases h; exact Finset.mem_map.2 ⟨b, Finset.mem_univ b, rfl⟩,
      fun h ↦ by obtain ⟨y, _, hy⟩ := Finset.mem_map.1 h; cases hy; rfl⟩),
    Finset.sum_map]
  rfl

/-- Pointwise real mass of `tripleYZ pXYZ`. -/
@[simp, grind =] lemma pmfReal_tripleYZ [Fintype X] (pXYZ : PMF (X × Y × Z)) (y : Y) (z : Z) :
    pmfReal (tripleYZ pXYZ) (y, z) = ∑ x : X, pmfReal pXYZ (x, y, z) := by
  rw [tripleYZ, pmfReal_map_fiber (fun t : X × Y × Z ↦ (t.2.1, t.2.2)) pXYZ
    ((Finset.univ : Finset X).map ⟨fun x ↦ (x, y, z),
      fun x₁ x₂ h ↦ (Prod.mk.inj h).1⟩) (y, z)
    (fun ⟨a, b, c⟩ ↦ ⟨fun h ↦ by cases h; exact Finset.mem_map.2 ⟨a, Finset.mem_univ a, rfl⟩,
      fun h ↦ by obtain ⟨x, _, hx⟩ := Finset.mem_map.1 h; cases hx; rfl⟩),
    Finset.sum_map]
  rfl

/-- Pointwise real mass of `tripleX pXYZ`. -/
@[simp, grind =] lemma pmfReal_tripleX [Fintype Y] [Fintype Z] (pXYZ : PMF (X × Y × Z)) (x : X) :
    pmfReal (tripleX pXYZ) x = ∑ y : Y, ∑ z : Z, pmfReal pXYZ (x, y, z) := by
  have h : tripleX pXYZ = jointFst (tripleXY pXYZ) := by
    rw [tripleX, jointFst_def, tripleXY, PMF.map_comp]; rfl
  rw [h, pmfReal_jointFst]
  exact Finset.sum_congr rfl fun y _ ↦ pmfReal_tripleXY pXYZ x y

/-- Pointwise real mass of `tripleY pXYZ`. -/
@[simp, grind =] lemma pmfReal_tripleY [Fintype X] [Fintype Z] (pXYZ : PMF (X × Y × Z)) (y : Y) :
    pmfReal (tripleY pXYZ) y = ∑ x : X, ∑ z : Z, pmfReal pXYZ (x, y, z) := by
  have h : tripleY pXYZ = jointSnd (tripleXY pXYZ) := by
    rw [tripleY, jointSnd_def, tripleXY, PMF.map_comp]; rfl
  rw [h, pmfReal_jointSnd]
  exact Finset.sum_congr rfl fun x _ ↦ pmfReal_tripleXY pXYZ x y

/-- Pointwise real mass of `tripleZ pXYZ`. -/
@[simp, grind =] lemma pmfReal_tripleZ [Fintype X] [Fintype Y] (pXYZ : PMF (X × Y × Z)) (z : Z) :
    pmfReal (tripleZ pXYZ) z = ∑ x : X, ∑ y : Y, pmfReal pXYZ (x, y, z) := by
  have h : tripleZ pXYZ = jointSnd (tripleXZ pXYZ) := by
    rw [tripleZ, jointSnd_def, tripleXZ, PMF.map_comp]; rfl
  rw [h, pmfReal_jointSnd]
  exact Finset.sum_congr rfl fun x _ ↦ pmfReal_tripleXZ pXYZ x z

/-- Base-2 conditional mutual information
$I(X; Y \mid Z) = H(X, Z) + H(Y, Z) - H(X, Y, Z) - H(Z)$. -/
def condMutualInfo2 [Fintype X] [Fintype Y] [Fintype Z] (pXYZ : PMF (X × Y × Z)) : ℝ :=
  entropy2 (tripleXZ pXYZ) + entropy2 (tripleYZ pXYZ) - entropy2 pXYZ - entropy2 (tripleZ pXYZ)

/-- Definitional unfolding of `condMutualInfo2`. -/
lemma condMutualInfo2_def [Fintype X] [Fintype Y] [Fintype Z] (pXYZ : PMF (X × Y × Z)) :
    condMutualInfo2 pXYZ =
      entropy2 (tripleXZ pXYZ) + entropy2 (tripleYZ pXYZ) - entropy2 pXYZ -
        entropy2 (tripleZ pXYZ) := by
  unfold condMutualInfo2; rfl

/-- Strong subadditivity: $I(X; Y \mid Z) \ge 0$. -/
@[simp] lemma condMutualInfo2_nonneg [Fintype X] [Fintype Y] [Fintype Z]
    (pXYZ : PMF (X × Y × Z)) :
    0 ≤ condMutualInfo2 pXYZ := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤; let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  let U : X × Y × Z → X := Prod.fst
  let V : X × Y × Z → Y := fun t ↦ t.2.1; let W : X × Y × Z → Z := fun t ↦ t.2.2
  have hcm := condMutualInfoRVReal_nonneg (U := U) (V := V) (W := W) (P := pXYZ.toMeasure)
    measurable_fst.aemeasurable measurable_snd.fst.aemeasurable measurable_snd.snd.aemeasurable
  rw [condMutualInfoRVReal_eq_joint measurable_fst.aemeasurable measurable_snd.fst.aemeasurable
    measurable_snd.snd.aemeasurable] at hcm
  have hXZ : shannonEntropyRVReal (fun t ↦ (U t, W t)) pXYZ.toMeasure =
      pmfShannonEntropyReal (tripleXZ pXYZ) :=
    shannonEntropyRVReal_pmf pXYZ Measurable.of_discrete
  have hYZ : shannonEntropyRVReal (fun t ↦ (V t, W t)) pXYZ.toMeasure =
      pmfShannonEntropyReal (tripleYZ pXYZ) :=
    shannonEntropyRVReal_pmf pXYZ Measurable.of_discrete
  have hW : shannonEntropyRVReal W pXYZ.toMeasure = pmfShannonEntropyReal (tripleZ pXYZ) :=
    shannonEntropyRVReal_pmf pXYZ Measurable.of_discrete
  have hTot : shannonEntropyRVReal (fun t ↦ ((U t, V t), W t)) pXYZ.toMeasure =
      pmfShannonEntropyReal pXYZ := by
    let e : (X × Y) × Z ≃ᵐ X × Y × Z := MeasurableEquiv.prodAssoc
    have hmap : (pXYZ.toMeasure.map fun t ↦ ((U t, V t), W t)) = pXYZ.toMeasure.map e.symm := rfl
    rw [shannonEntropyRVReal_def, hmap, shannonEntropyReal_map_equiv e.symm,
      shannonEntropyReal_toMeasure]
  rw [hXZ, hYZ, hW, hTot] at hcm
  rw [condMutualInfo2_def, entropy2, entropy2, entropy2, entropy2]
  have hdiv : (pmfShannonEntropyReal (tripleXZ pXYZ) + pmfShannonEntropyReal (tripleYZ pXYZ) -
      pmfShannonEntropyReal pXYZ - pmfShannonEntropyReal (tripleZ pXYZ)) / Real.log 2 =
      pmfShannonEntropyReal (tripleXZ pXYZ) / Real.log 2 +
        pmfShannonEntropyReal (tripleYZ pXYZ) / Real.log 2 -
        pmfShannonEntropyReal pXYZ / Real.log 2 -
        pmfShannonEntropyReal (tripleZ pXYZ) / Real.log 2 := by ring
  rw [← hdiv]
  exact div_nonneg hcm log_two_pos.le

/-- Markov chain predicate $X - Y - Z$ on a joint PMF `pXYZ : PMF (X × Y × Z)`:
$p(x, y, z) p(y) = p(x, y) p(y, z)$ for all $(x, y, z) \in \mathcal{X} \times \mathcal{Y} \times
\mathcal{Z}$. -/
@[nolint defsWithUnderscore] def IsMarkovChain (pXYZ : PMF (X × Y × Z)) : Prop :=
  ∀ x y z, pmfReal pXYZ (x, y, z) * pmfReal (tripleY pXYZ) y =
    pmfReal (tripleXY pXYZ) (x, y) * pmfReal (tripleYZ pXYZ) (y, z)

/-- Definitional unfolding of `IsMarkovChain`. -/
lemma isMarkovChain_def (pXYZ : PMF (X × Y × Z)) :
    IsMarkovChain pXYZ ↔ ∀ x y z, pmfReal pXYZ (x, y, z) * pmfReal (tripleY pXYZ) y =
      pmfReal (tripleXY pXYZ) (x, y) * pmfReal (tripleYZ pXYZ) (y, z) := by
  unfold IsMarkovChain; rfl

/-- Equivalence between the Markov chain $X - Y - Z$ and vanishing conditional mutual information
$I(X; Z \mid Y) = 0$. -/
lemma isMarkovChain_iff_condMutualInfo2_eq_zero [Fintype X] [Fintype Y] [Fintype Z]
    (pXYZ : PMF (X × Y × Z)) :
    IsMarkovChain pXYZ ↔ condMutualInfo2 (pXYZ.map fun t ↦ (t.1, t.2.2, t.2.1)) = 0 := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤; let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  set q := pXYZ.map fun t ↦ (t.1, t.2.2, t.2.1) with hq
  have hcm : condMutualInfo2 q =
      condMutualInfoRVReal (fun t : X × Y × Z ↦ t.1) (fun t ↦ t.2.2) (fun t ↦ t.2.1)
        pXYZ.toMeasure / Real.log 2 := by
    rw [condMutualInfoRVReal_eq_joint measurable_fst.aemeasurable measurable_snd.snd.aemeasurable
      measurable_snd.fst.aemeasurable]
    have h1 : shannonEntropyRVReal (fun t : X × Y × Z ↦ (t.1, t.2.1)) pXYZ.toMeasure =
        pmfShannonEntropyReal (tripleXZ q) := by
      have hmap : (pXYZ.map fun t : X × Y × Z ↦ (t.1, t.2.1)) = tripleXZ q := by
        rw [tripleXZ, hq, PMF.map_comp]; rfl
      rw [← hmap]; exact shannonEntropyRVReal_pmf pXYZ Measurable.of_discrete
    have h2 : shannonEntropyRVReal (fun t : X × Y × Z ↦ (t.2.2, t.2.1)) pXYZ.toMeasure =
        pmfShannonEntropyReal (tripleYZ q) := by
      have hmap : (pXYZ.map fun t : X × Y × Z ↦ (t.2.2, t.2.1)) = tripleYZ q := by
        rw [tripleYZ, hq, PMF.map_comp]; rfl
      rw [← hmap]; exact shannonEntropyRVReal_pmf pXYZ Measurable.of_discrete
    have h3 : shannonEntropyRVReal (fun t : X × Y × Z ↦ t.2.1) pXYZ.toMeasure =
        pmfShannonEntropyReal (tripleZ q) := by
      have hmap : (pXYZ.map fun t : X × Y × Z ↦ t.2.1) = tripleZ q := by
        rw [tripleZ, hq, PMF.map_comp]; rfl
      rw [← hmap]; exact shannonEntropyRVReal_pmf pXYZ Measurable.of_discrete
    have h4 : shannonEntropyRVReal (fun t : X × Y × Z ↦ ((t.1, t.2.2), t.2.1)) pXYZ.toMeasure =
        pmfShannonEntropyReal q := by
      let e : (X × Z) × Y ≃ᵐ X × Z × Y := MeasurableEquiv.prodAssoc
      have hmap : (pXYZ.toMeasure.map fun t : X × Y × Z ↦ ((t.1, t.2.2), t.2.1)) =
          q.toMeasure.map e.symm := by
        rw [hq, ← PMF.toMeasure_map (fun t : X × Y × Z ↦ (t.1, t.2.2, t.2.1)) pXYZ
          Measurable.of_discrete, Measure.map_map e.symm.measurable Measurable.of_discrete]
        rfl
      rw [shannonEntropyRVReal_def, hmap, shannonEntropyReal_map_equiv e.symm,
        shannonEntropyReal_toMeasure]
    rw [h1, h2, h3, h4, condMutualInfo2_def, entropy2, entropy2, entropy2, entropy2]
    ring
  rw [hcm, div_eq_zero_iff, or_iff_left log_two_pos.ne',
    condMutualInfoRVReal_eq_zero_iff measurable_fst.aemeasurable measurable_snd.snd.aemeasurable
      measurable_snd.fst.aemeasurable]
  simp_rw [Measure.real]
  have hy_eq : ∀ y : Y, (pXYZ.toMeasure ((fun a : X × Y × Z ↦ a.2.1) ⁻¹' {y})).toReal =
      pmfReal (tripleY pXYZ) y := fun y ↦ by
    rw [pmfReal_def, ← PMF.toMeasure_apply_singleton (tripleY pXYZ) y (measurableSet_singleton y),
      tripleY, ← PMF.toMeasure_map (fun t : X × Y × Z ↦ t.2.1) pXYZ Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton y)]
  have hxy_eq : ∀ x : X, ∀ y : Y,
      (pXYZ.toMeasure (Prod.fst ⁻¹' {x} ∩ (fun a : X × Y × Z ↦ a.2.1) ⁻¹' {y})).toReal =
        pmfReal (tripleXY pXYZ) (x, y) := fun x y ↦ by
    rw [pmfReal_def,
      ← PMF.toMeasure_apply_singleton (tripleXY pXYZ) (x, y) (measurableSet_singleton (x, y)),
      tripleXY, ← PMF.toMeasure_map (fun t : X × Y × Z ↦ (t.1, t.2.1)) pXYZ Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton (x, y))]
    congr 2; ext t; simp [Prod.ext_iff]
  have hyz_eq : ∀ y : Y, ∀ z : Z,
      (pXYZ.toMeasure ((fun a : X × Y × Z ↦ a.2.2) ⁻¹' {z} ∩
        (fun a : X × Y × Z ↦ a.2.1) ⁻¹' {y})).toReal =
        pmfReal (tripleYZ pXYZ) (y, z) := fun y z ↦ by
    rw [pmfReal_def,
      ← PMF.toMeasure_apply_singleton (tripleYZ pXYZ) (y, z) (measurableSet_singleton (y, z)),
      tripleYZ, ← PMF.toMeasure_map (fun t : X × Y × Z ↦ (t.2.1, t.2.2)) pXYZ
        Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton (y, z))]
    congr 2; ext t; simp [Prod.ext_iff, and_comm]
  have hxyz_eq : ∀ x : X, ∀ y : Y, ∀ z : Z,
      (pXYZ.toMeasure
        (Prod.fst ⁻¹' {x} ∩ ((fun a ↦ a.2.2) ⁻¹' {z} ∩ (fun a ↦ a.2.1) ⁻¹' {y}))).toReal =
        pmfReal pXYZ (x, y, z) := fun x y z ↦ by
    rw [pmfReal_def, ← pXYZ.toMeasure_apply_singleton (x, y, z) (measurableSet_singleton (x, y, z))]
    congr 2; ext t; simp [Prod.ext_iff, and_comm]
  refine ⟨fun h x z y ↦ ?_, fun h x y z ↦ ?_⟩
  · rw [hxyz_eq x y z, hy_eq y, hxy_eq x y, hyz_eq y z]
    exact h x y z
  · rw [← hxyz_eq x y z, ← hy_eq y, ← hxy_eq x y, ← hyz_eq y z]
    exact h x z y

/-- **Chain rule for mutual information**: $I(X, Y; Z) = I(Y; Z) + I(X; Z \mid Y)$. -/
lemma mutualInfo2_chain_rule [Fintype X] [Fintype Y] [Fintype Z] (pXYZ : PMF (X × Y × Z)) :
    mutualInfo2 (pXYZ.map fun t ↦ ((t.1, t.2.1), t.2.2)) =
      mutualInfo2 (tripleYZ pXYZ) + condMutualInfo2 (pXYZ.map fun t ↦ (t.1, t.2.2, t.2.1)) := by
  set q := pXYZ.map fun t ↦ (t.1, t.2.2, t.2.1) with hq
  have h1 : jointFst (pXYZ.map fun t ↦ ((t.1, t.2.1), t.2.2)) = tripleXY pXYZ := by
    rw [jointFst_def, tripleXY, PMF.map_comp]; rfl
  have h2 : jointSnd (pXYZ.map fun t ↦ ((t.1, t.2.1), t.2.2)) = tripleZ pXYZ := by
    rw [jointSnd_def, tripleZ, PMF.map_comp]; rfl
  have h3 : jointFst (tripleYZ pXYZ) = tripleY pXYZ := by
    rw [jointFst_def, tripleYZ, tripleY, PMF.map_comp]; rfl
  have h4 : jointSnd (tripleYZ pXYZ) = tripleZ pXYZ := by
    rw [jointSnd_def, tripleYZ, tripleZ, PMF.map_comp]; rfl
  have h5 : tripleXZ q = tripleXY pXYZ := by
    rw [tripleXZ, hq, tripleXY, PMF.map_comp]; rfl
  have h6 : entropy2 (tripleYZ q) = entropy2 (tripleYZ pXYZ) := by
    have hmap : tripleYZ q = (tripleYZ pXYZ).map (Equiv.prodComm (α := Y) (β := Z)) := by
      rw [tripleYZ, hq, tripleYZ, PMF.map_comp, PMF.map_comp]; congr 1
    rw [hmap, entropy2_map_equiv]
  have h7 : tripleZ q = tripleY pXYZ := by
    rw [tripleZ, hq, tripleY, PMF.map_comp]; rfl
  have h8 : entropy2 (pXYZ.map fun t ↦ ((t.1, t.2.1), t.2.2)) = entropy2 pXYZ := by
    have hmap : (pXYZ.map fun t ↦ ((t.1, t.2.1), t.2.2)) =
        pXYZ.map (Equiv.prodAssoc X Y Z).symm := rfl
    rw [hmap, entropy2_map_equiv]
  have h9 : entropy2 q = entropy2 pXYZ := by
    let e : X × Y × Z ≃ X × Z × Y :=
      ⟨fun t ↦ (t.1, t.2.2, t.2.1), fun t ↦ (t.1, t.2.2, t.2.1),
        fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
    have hmap : q = pXYZ.map e := hq
    rw [hmap, entropy2_map_equiv]
  rw [mutualInfo2_def, mutualInfo2_def, condMutualInfo2_def, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  ring

/-- **Data processing inequality**: if $X - Y - Z$ forms a Markov chain, then
$I(X; Z) \le I(X; Y)$ and $I(X; Z) \le I(Y; Z)$. -/
lemma mutualInfo2_data_processing [Fintype X] [Fintype Y] [Fintype Z]
    {pXYZ : PMF (X × Y × Z)} (hmc : IsMarkovChain pXYZ) :
    mutualInfo2 (tripleXZ pXYZ) ≤ mutualInfo2 (tripleXY pXYZ) ∧
      mutualInfo2 (tripleXZ pXYZ) ≤ mutualInfo2 (tripleYZ pXYZ) := by
  have hcm0 : condMutualInfo2 (pXYZ.map fun t ↦ (t.1, t.2.2, t.2.1)) = 0 :=
    (isMarkovChain_iff_condMutualInfo2_eq_zero pXYZ).1 hmc
  have hchain1 := mutualInfo2_chain_rule pXYZ
  rw [hcm0, add_zero] at hchain1
  set pYXZ : PMF (Y × X × Z) := pXYZ.map fun t ↦ (t.2.1, t.1, t.2.2) with hpYXZ
  have hchain2 := mutualInfo2_chain_rule pYXZ
  have hsame : (pYXZ.map fun t ↦ ((t.1, t.2.1), t.2.2)) =
      (pXYZ.map fun t ↦ ((t.1, t.2.1), t.2.2)).map
        (Equiv.prodCongr (Equiv.prodComm (α := X) (β := Y)) (Equiv.refl Z)) := by
    rw [hpYXZ, PMF.map_comp, PMF.map_comp]; rfl
  have hent_eq : mutualInfo2 (pYXZ.map fun t ↦ ((t.1, t.2.1), t.2.2)) =
      mutualInfo2 (pXYZ.map fun t ↦ ((t.1, t.2.1), t.2.2)) := by
    rw [hsame, mutualInfo2_map_prodCongr]
  have hyz : tripleYZ pYXZ = tripleXZ pXYZ := by
    rw [tripleYZ, hpYXZ, tripleXZ, PMF.map_comp]; rfl
  rw [hent_eq, hyz] at hchain2
  have h2 : mutualInfo2 (tripleXZ pXYZ) ≤ mutualInfo2 (tripleYZ pXYZ) := by
    linarith [condMutualInfo2_nonneg (pYXZ.map fun t ↦ (t.1, t.2.2, t.2.1))]
  set pZYX : PMF (Z × Y × X) := pXYZ.map fun t ↦ (t.2.2, t.2.1, t.1) with hpZYX
  have hmc_rev : IsMarkovChain pZYX := by
    intro z y x
    have h1 : tripleY pZYX = tripleY pXYZ := by rw [tripleY, hpZYX, PMF.map_comp]; rfl
    have h2' : tripleXY pZYX = (tripleYZ pXYZ).map (Equiv.prodComm (α := Y) (β := Z)) := by
      rw [tripleXY, hpZYX, tripleYZ, PMF.map_comp, PMF.map_comp]; congr 1
    have h3 : tripleYZ pZYX = (tripleXY pXYZ).map (Equiv.prodComm (α := X) (β := Y)) := by
      rw [tripleYZ, hpZYX, tripleXY, PMF.map_comp, PMF.map_comp]; congr 1
    have hp0 : pmfReal pZYX (z, y, x) = pmfReal pXYZ (x, y, z) := by
      let e : X × Y × Z ≃ Z × Y × X :=
        ⟨fun t ↦ (t.2.2, t.2.1, t.1), fun t ↦ (t.2.2, t.2.1, t.1),
          fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
      exact pmfReal_map_equiv e pXYZ (z, y, x)
    rw [hp0, h1, h2', h3, pmfReal_map_equiv, pmfReal_map_equiv]
    simp only [Equiv.prodComm_symm, Equiv.coe_prodComm, Prod.swap_prod_mk]
    rw [mul_comm (pmfReal (tripleYZ pXYZ) (y, z))]
    exact hmc x y z
  have hcm_rev : condMutualInfo2 (pZYX.map fun t ↦ (t.1, t.2.2, t.2.1)) = 0 :=
    (isMarkovChain_iff_condMutualInfo2_eq_zero pZYX).1 hmc_rev
  set pYZX : PMF (Y × Z × X) := pZYX.map fun t ↦ (t.2.1, t.1, t.2.2) with hpYZX
  have hchain_rev := mutualInfo2_chain_rule pYZX
  have htot_rev : (pYZX.map fun t ↦ ((t.1, t.2.1), t.2.2)) =
      (pZYX.map fun t ↦ ((t.1, t.2.1), t.2.2)).map
        (Equiv.prodCongr (Equiv.prodComm (α := Z) (β := Y)) (Equiv.refl X)) := by
    rw [hpYZX, PMF.map_comp]; symm; rw [PMF.map_comp]; congr 1
  have hchain_zyx := mutualInfo2_chain_rule pZYX
  rw [hcm_rev, add_zero] at hchain_zyx
  have hxy_rev : tripleYZ pZYX = (tripleXY pXYZ).map Prod.swap := by
    rw [tripleYZ, hpZYX, tripleXY, PMF.map_comp, PMF.map_comp]; rfl
  rw [hxy_rev, mutualInfo2_swap] at hchain_zyx
  have h1_le : mutualInfo2 (tripleXZ pXYZ) ≤ mutualInfo2 (tripleXY pXYZ) := by
    rw [← mutualInfo2_swap (tripleXZ pXYZ)]
    have hzx : (tripleXZ pXYZ).map Prod.swap = tripleXZ pZYX := by
      rw [tripleXZ, hpZYX, tripleXZ, PMF.map_comp, PMF.map_comp]; rfl
    rw [hzx]
    have hcm_y : 0 ≤ condMutualInfo2 (pYZX.map fun t ↦ (t.1, t.2.2, t.2.1)) :=
      condMutualInfo2_nonneg _
    have hyz_zyx : tripleYZ pYZX = tripleXZ pZYX := by
      rw [tripleYZ, hpYZX, tripleXZ, PMF.map_comp]; rfl
    have hent_zyx : mutualInfo2 (pYZX.map fun t ↦ ((t.1, t.2.1), t.2.2)) =
        mutualInfo2 (pZYX.map fun t ↦ ((t.1, t.2.1), t.2.2)) := by
      rw [htot_rev, mutualInfo2_map_prodCongr]
    rw [hyz_zyx, hent_zyx, hchain_zyx] at hchain_rev
    linarith
  exact ⟨h1_le, h2⟩

/-- Deterministic post-processing inequality: $I(X; f(Y)) \le I(X; Y)$. -/
lemma mutualInfo2_data_processing_func [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : PMF (X × Y)) (f : Y → Z) :
    mutualInfo2 (pXY.map fun z ↦ (z.1, f z.2)) ≤ mutualInfo2 pXY := by
  classical
  let pXYZ : PMF (X × Y × Z) := pXY.map fun z ↦ (z.1, z.2, f z.2)
  have hxy : tripleXY pXYZ = pXY := by
    rw [tripleXY, PMF.map_comp]; exact PMF.map_id pXY
  have hxz : tripleXZ pXYZ = pXY.map fun z ↦ (z.1, f z.2) := by
    rw [tripleXZ, PMF.map_comp]; rfl
  have hmc : IsMarkovChain pXYZ := by
    intro x y z
    have hp : ∀ x', pmfReal pXYZ (x', y, z) = if f y = z then pmfReal pXY (x', y) else 0 := by
      intro x'
      rw [pmfReal_def, PMF.map_apply, tsum_eq_single (x', y) fun ⟨a, b⟩ hne ↦ by
        split_ifs with h
        · cases h; exact False.elim (hne rfl)
        · rfl]
      by_cases hfz : f y = z
      · subst hfz
        rw [ite_eq_left rfl, ite_eq_left rfl, pmfReal_def]
      · rw [ite_eq_right fun h ↦ hfz (Prod.mk.inj (Prod.mk.inj h).2).2.symm,
          ite_eq_right hfz, ENNReal.toReal_zero]
    have hy : pmfReal (tripleY pXYZ) y = pmfReal (jointSnd pXY) y := by
      have hmap : tripleY pXYZ = jointSnd pXY := by
        rw [tripleY, jointSnd_def, PMF.map_comp]; rfl
      rw [hmap]
    have hyz : pmfReal (tripleYZ pXYZ) (y, z) =
        if f y = z then pmfReal (jointSnd pXY) y else 0 := by
      rw [pmfReal_tripleYZ]
      simp_rw [hp]
      split_ifs with hfz
      · rw [← pmfReal_jointSnd]
      · simp
    rw [hp x, hxy, hy, hyz]
    split_ifs <;> ring
  have hdp := (mutualInfo2_data_processing hmc).1
  rwa [hxy, hxz] at hdp

end MarkovAndChainRules

/-! ### Upper Concave Envelope (`Definition 1`) -/

section UpperConcaveEnvelope

/-- Upper concave envelope of a finite point set $\mathcal{P} \subset \mathbb{R}^2$:
$$\mathrm{uce}_{[\mathcal{P}]}(x) \triangleq \inf \{ f(x) \mid
\mathrm{dom}(f) = [\min_i x_i, \max_i x_i],\, f \text{ concave},\,
f(x_i) \ge y_i\ \forall (x_i, y_i) \in \mathcal{P} \}.$$
Totalized to $0$ when $\mathcal{P} = \emptyset$. -/
@[nolint defsWithUnderscore] def upperConcaveEnvelope (P : Finset (ℝ × ℝ)) (x : ℝ) : ℝ :=
  if hP : P.Nonempty then
    let xmin := (P.image Prod.fst).min' (hP.image Prod.fst)
    let xmax := (P.image Prod.fst).max' (hP.image Prod.fst)
    sInf { v : ℝ | ∃ f : ℝ → ℝ, ConcaveOn ℝ (Icc xmin xmax) f ∧
      (∀ p ∈ P, p.2 ≤ f p.1) ∧ v = f x }
  else 0

/-- Definitional unfolding of `upperConcaveEnvelope` on a nonempty point set. -/
lemma upperConcaveEnvelope_def {P : Finset (ℝ × ℝ)} (hP : P.Nonempty) (x : ℝ) :
    upperConcaveEnvelope P x =
      sInf { v : ℝ | ∃ f : ℝ → ℝ,
        ConcaveOn ℝ (Icc ((P.image Prod.fst).min' (hP.image Prod.fst))
          ((P.image Prod.fst).max' (hP.image Prod.fst))) f ∧
        (∀ p ∈ P, p.2 ≤ f p.1) ∧ v = f x } :=
  dite_eq_left hP

/-- On an empty point set, `upperConcaveEnvelope ∅ x = 0`. -/
@[simp] lemma upperConcaveEnvelope_empty (x : ℝ) : upperConcaveEnvelope ∅ x = 0 :=
  dite_eq_right Finset.not_nonempty_empty

private lemma bddBelow_upperConcaveEnvelope {P : Finset (ℝ × ℝ)} (hP : P.Nonempty) {x : ℝ}
    (hx : x ∈ Icc ((P.image Prod.fst).min' (hP.image Prod.fst))
      ((P.image Prod.fst).max' (hP.image Prod.fst))) :
    BddBelow { v : ℝ | ∃ f : ℝ → ℝ,
      ConcaveOn ℝ (Icc ((P.image Prod.fst).min' (hP.image Prod.fst))
        ((P.image Prod.fst).max' (hP.image Prod.fst))) f ∧
      (∀ p ∈ P, p.2 ≤ f p.1) ∧ v = f x } := by
  let xmin := (P.image Prod.fst).min' (hP.image Prod.fst)
  let xmax := (P.image Prod.fst).max' (hP.image Prod.fst)
  let ymin := (P.image Prod.snd).min' (hP.image Prod.snd)
  refine ⟨ymin, ?_⟩
  rintro v ⟨f, hf, hdom, rfl⟩
  rcases eq_or_lt_of_le (Finset.min'_le_max' (P.image Prod.fst) (hP.image Prod.fst)) with heq | hlt
  · obtain ⟨p, hp⟩ := hP
    have hpx : p.1 = x := by
      have h1 : xmin ≤ p.1 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
      have h2 : p.1 ≤ xmax := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)
      linarith [hx.1, hx.2, heq]
    have hy : ymin ≤ p.2 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
    have hdom' := hdom p hp
    rw [hpx] at hdom'
    linarith
  · obtain ⟨p₁, hp₁, hp₁_eq⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (P.image Prod.fst) (hP.image Prod.fst))
    obtain ⟨p₂, hp₂, hp₂_eq⟩ :=
      Finset.mem_image.mp (Finset.max'_mem (P.image Prod.fst) (hP.image Prod.fst))
    have hp₁_mem : p₁.1 ∈ Icc xmin xmax := ⟨le_of_eq hp₁_eq.symm, hp₁_eq ▸ hlt.le⟩
    have hp₂_mem : p₂.1 ∈ Icc xmin xmax := ⟨hp₂_eq.symm ▸ hlt.le, le_of_eq hp₂_eq⟩
    have hdenom : 0 < xmax - xmin := sub_pos.mpr hlt
    let t := (x - xmin) / (xmax - xmin)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hdenom.le
    have ht1 : t ≤ 1 := (div_le_one hdenom).mpr (sub_le_sub_right hx.2 xmin)
    have hcomb : (1 - t) • p₁.1 + t • p₂.1 = x := by
      dsimp [t]; rw [hp₁_eq, hp₂_eq]; field_simp; ring
    have hconc := hf.2 hp₁_mem hp₂_mem (sub_nonneg.mpr ht1) ht0 (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
    have hy₁ : ymin ≤ f p₁.1 :=
      (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp₁)).trans (hdom p₁ hp₁)
    have hy₂ : ymin ≤ f p₂.1 :=
      (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp₂)).trans (hdom p₂ hp₂)
    nlinarith

/-- Least-concave-majorant property: if `g` is concave on `[xmin, xmax]` and dominates every
point of `P`, then `upperConcaveEnvelope P x ≤ g x` on `[xmin, xmax]`. -/
lemma upperConcaveEnvelope_le_of_concaveOn {P : Finset (ℝ × ℝ)} (hP : P.Nonempty) {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Icc ((P.image Prod.fst).min' (hP.image Prod.fst))
      ((P.image Prod.fst).max' (hP.image Prod.fst))) g)
    (hdom : ∀ p ∈ P, p.2 ≤ g p.1) {x : ℝ}
    (hx : x ∈ Icc ((P.image Prod.fst).min' (hP.image Prod.fst))
      ((P.image Prod.fst).max' (hP.image Prod.fst))) :
    upperConcaveEnvelope P x ≤ g x := by
  rw [upperConcaveEnvelope_def hP]
  exact csInf_le (bddBelow_upperConcaveEnvelope hP hx) ⟨g, hg, hdom, rfl⟩

/-- Every point $(x_i, y_i) \in \mathcal{P}$ lies below `upperConcaveEnvelope P`:
$y_i \le \mathrm{uce}_{[\mathcal{P}]}(x_i)$. -/
lemma le_upperConcaveEnvelope_of_mem {P : Finset (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ P) :
    p.2 ≤ upperConcaveEnvelope P p.1 := by
  have hP : P.Nonempty := ⟨p, hp⟩
  let xmin := (P.image Prod.fst).min' (hP.image Prod.fst)
  let xmax := (P.image Prod.fst).max' (hP.image Prod.fst)
  have hpx : p.1 ∈ Icc xmin xmax :=
    ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp),
     Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)⟩
  rw [upperConcaveEnvelope_def hP]
  refine le_csInf ?_ ?_
  · let ymax := (P.image Prod.snd).max' (hP.image Prod.snd)
    exact ⟨ymax, fun _ ↦ ymax, concaveOn_const ymax (convex_Icc xmin xmax),
      fun q hq ↦ Finset.le_max' _ _ (Finset.mem_image_of_mem _ hq), rfl⟩
  · rintro v ⟨f, _, hdom, rfl⟩
    exact hdom p hp

/-- The upper concave envelope $\mathrm{uce}_{[\mathcal{P}]}$ is concave on
$[\min_{(x,y) \in \mathcal{P}} x, \max_{(x,y) \in \mathcal{P}} x]$. -/
lemma concaveOn_upperConcaveEnvelope {P : Finset (ℝ × ℝ)} (hP : P.Nonempty) :
    ConcaveOn ℝ (Icc ((P.image Prod.fst).min' (hP.image Prod.fst))
      ((P.image Prod.fst).max' (hP.image Prod.fst))) (upperConcaveEnvelope P) := by
  let xmin := (P.image Prod.fst).min' (hP.image Prod.fst)
  let xmax := (P.image Prod.fst).max' (hP.image Prod.fst)
  let S := Icc xmin xmax
  refine ⟨convex_Icc xmin xmax, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [upperConcaveEnvelope_def hP (a • x + b • y)]
  let ymax := (P.image Prod.snd).max' (hP.image Prod.snd)
  have hne : { v : ℝ | ∃ f : ℝ → ℝ, ConcaveOn ℝ S f ∧ (∀ p ∈ P, p.2 ≤ f p.1) ∧
      v = f (a • x + b • y) }.Nonempty :=
    ⟨ymax, fun _ ↦ ymax, concaveOn_const ymax (convex_Icc xmin xmax),
      fun q hq ↦ Finset.le_max' _ _ (Finset.mem_image_of_mem _ hq), rfl⟩
  refine le_csInf hne ?_
  rintro v ⟨f, hf, hdom, rfl⟩
  have hconc := hf.2 hx hy ha hb hab
  have hfx : upperConcaveEnvelope P x ≤ f x := upperConcaveEnvelope_le_of_concaveOn hP hf hdom hx
  have hfy : upperConcaveEnvelope P y ≤ f y := upperConcaveEnvelope_le_of_concaveOn hP hf hdom hy
  simp only [smul_eq_mul] at hconc ⊢
  nlinarith

/-- Any point $(x, \mathrm{uce}_{[\mathcal{P}]}(x))$ with $x \in [\min p.1, \max p.1]$ belongs to
the convex hull of $\mathcal{P}$ in $\mathbb{R}^2$. -/
lemma mem_convexHull_upperConcaveEnvelope {P : Finset (ℝ × ℝ)} (hP : P.Nonempty) {x : ℝ}
    (hx : x ∈ Icc ((P.image Prod.fst).min' (hP.image Prod.fst))
      ((P.image Prod.fst).max' (hP.image Prod.fst))) :
    (x, upperConcaveEnvelope P x) ∈ convexHull ℝ (P : Set (ℝ × ℝ)) := by
  classical
  let xmin := (P.image Prod.fst).min' (hP.image Prod.fst)
  let xmax := (P.image Prod.fst).max' (hP.image Prod.fst)
  let C : Set (ℝ × ℝ) := convexHull ℝ (P : Set (ℝ × ℝ))
  have hC_compact : IsCompact C := P.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  let slice : ℝ → Set ℝ := fun z ↦ { y : ℝ | (z, y) ∈ C }
  have hslice_compact : ∀ z : ℝ, IsCompact (slice z) := fun z ↦
    IsCompact.of_isClosed_subset (hC_compact.image continuous_snd)
      (IsClosed.preimage (Continuous.prodMk_right z) hC_compact.isClosed)
      fun y hy ↦ ⟨(z, y), hy, rfl⟩
  have hslice_ne : ∀ z ∈ Icc xmin xmax, (slice z).Nonempty := by
    intro z hz
    rcases eq_or_lt_of_le (Finset.min'_le_max' (P.image Prod.fst) (hP.image Prod.fst))
      with heq | hlt
    · obtain ⟨p, hp⟩ := hP
      have hp1 : p.1 = z := by
        have h1 : xmin ≤ p.1 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
        have h2 : p.1 ≤ xmax := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)
        linarith [hz.1, hz.2, heq]
      exact ⟨p.2, subset_convexHull ℝ (P : Set (ℝ × ℝ)) (hp1 ▸ hp)⟩
    · obtain ⟨p₁, hp₁, hp₁_eq⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (P.image Prod.fst) (hP.image Prod.fst))
      obtain ⟨p₂, hp₂, hp₂_eq⟩ :=
        Finset.mem_image.mp (Finset.max'_mem (P.image Prod.fst) (hP.image Prod.fst))
      have hdenom : 0 < xmax - xmin := sub_pos.mpr hlt
      let t := (z - xmin) / (xmax - xmin)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz.1) hdenom.le
      have ht1 : t ≤ 1 := (div_le_one hdenom).mpr (sub_le_sub_right hz.2 xmin)
      have hmem := (convex_convexHull (𝕜 := ℝ) (P : Set (ℝ × ℝ)))
        (subset_convexHull ℝ (P : Set (ℝ × ℝ)) hp₁)
        (subset_convexHull ℝ (P : Set (ℝ × ℝ)) hp₂) (sub_nonneg.mpr ht1) ht0 (by ring)
      have hcomb : (1 - t) • p₁ + t • p₂ = (z, (1 - t) * p₁.2 + t * p₂.2) := by
        ext
        · dsimp [t]; rw [hp₁_eq, hp₂_eq]; field_simp; ring
        · rfl
      rw [hcomb] at hmem
      exact ⟨(1 - t) * p₁.2 + t * p₂.2, hmem⟩
  let g : ℝ → ℝ := fun z ↦ sSup (slice z)
  have hg_mem : ∀ z ∈ Icc xmin xmax, (z, g z) ∈ C := fun z hz ↦
    (hslice_compact z).isClosed.csSup_mem (hslice_ne z hz) (hslice_compact z).bddAbove
  have hg_conc : ConcaveOn ℝ (Icc xmin xmax) g := by
    refine ⟨convex_Icc xmin xmax, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
    have hmem := (convex_convexHull (𝕜 := ℝ) (P : Set (ℝ × ℝ)))
      (hg_mem x₁ hx₁) (hg_mem x₂ hx₂) ha hb hab
    have hcomb : a • (x₁, g x₁) + b • (x₂, g x₂) = (a • x₁ + b • x₂, a * g x₁ + b * g x₂) := by
      ext <;> rfl
    rw [hcomb] at hmem
    exact le_csSup (hslice_compact (a • x₁ + b • x₂)).bddAbove hmem
  have hg_dom : ∀ p ∈ P, p.2 ≤ g p.1 := fun p hp ↦ by
    exact le_csSup (hslice_compact p.1).bddAbove (subset_convexHull ℝ (P : Set (ℝ × ℝ)) hp)
  have hle : upperConcaveEnvelope P x ≤ g x :=
    upperConcaveEnvelope_le_of_concaveOn hP hg_conc hg_dom hx
  have hge : g x ≤ upperConcaveEnvelope P x := by
    have hmem := hg_mem x hx
    rw [Finset.mem_convexHull] at hmem
    obtain ⟨w, hw0, hw1, hw_eq⟩ := hmem
    have hx_eq : ∑ p ∈ P, w p * p.1 = x := by
      have := congrArg Prod.fst hw_eq
      simpa [Finset.centerMass, hw1, Prod.fst_sum] using this
    have hy_eq : ∑ p ∈ P, w p * p.2 = g x := by
      have := congrArg Prod.snd hw_eq
      simpa [Finset.centerMass, hw1, Prod.snd_sum] using this
    have hconc_uce := (concaveOn_upperConcaveEnvelope hP).le_map_sum hw0 hw1 fun p hp ↦
      ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp),
       Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)⟩
    simp only [smul_eq_mul, hx_eq] at hconc_uce
    have hsum_le : ∑ p ∈ P, w p * p.2 ≤ ∑ p ∈ P, w p * upperConcaveEnvelope P p.1 :=
      Finset.sum_le_sum fun p hp ↦
        mul_le_mul_of_nonneg_left (le_upperConcaveEnvelope_of_mem hp) (hw0 p hp)
    linarith
  have heq : upperConcaveEnvelope P x = g x := le_antisymm hle hge
  rw [heq]
  exact hg_mem x hx

/-- Lower convex envelope of a finite point set $\mathcal{P} \subset \mathbb{R}^2$, defined as
$-\mathrm{uce}_{[\mathcal{P}^-]}(x)$ where $\mathcal{P}^- = \{(x_i, -y_i) \mid (x_i, y_i) \in
\mathcal{P}\}$. -/
@[nolint defsWithUnderscore] def lowerConvexEnvelope (P : Finset (ℝ × ℝ)) (x : ℝ) : ℝ :=
  -upperConcaveEnvelope (P.image fun p ↦ (p.1, -p.2)) x

lemma lowerConvexEnvelope_def (P : Finset (ℝ × ℝ)) (x : ℝ) :
    lowerConvexEnvelope P x = -upperConcaveEnvelope (P.image fun p ↦ (p.1, -p.2)) x := by
  unfold lowerConvexEnvelope; rfl

/-- Every point $(x_i, y_i) \in \mathcal{P}$ lies on or above `lowerConvexEnvelope P`. -/
lemma lowerConvexEnvelope_le_of_mem {P : Finset (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ P) :
    lowerConvexEnvelope P p.1 ≤ p.2 := by
  have hmem : (p.1, -p.2) ∈ P.image fun q : ℝ × ℝ ↦ (q.1, -q.2) :=
    Finset.mem_image_of_mem _ hp
  linarith [le_upperConcaveEnvelope_of_mem hmem, lowerConvexEnvelope_def P p.1]

/-- Convexity of $\mathrm{lce}_{[\mathcal{P}]}$ on $[\min_i x_i, \max_i x_i]$. -/
lemma convexOn_lowerConvexEnvelope {P : Finset (ℝ × ℝ)} (hP : P.Nonempty) :
    ConvexOn ℝ (Icc ((P.image Prod.fst).min' (hP.image Prod.fst))
      ((P.image Prod.fst).max' (hP.image Prod.fst))) (lowerConvexEnvelope P) := by
  have himg : ((P.image fun p : ℝ × ℝ ↦ (p.1, -p.2)).image Prod.fst) = P.image Prod.fst := by
    rw [Finset.image_image]; rfl
  have hconc := concaveOn_upperConcaveEnvelope (hP.image fun p : ℝ × ℝ ↦ (p.1, -p.2))
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hconc.2 (by simpa [himg] using hx) (by simpa [himg] using hy) ha hb hab
  simp only [lowerConvexEnvelope_def, smul_eq_mul] at h ⊢
  linarith
attribute [nolint defsWithUnderscore]
  entropy2 jointSnd condPMF channelMix tripleXY tripleXZ tripleYZ condMutualInfo2
end UpperConcaveEnvelope
end Papers.arxiv_2301_11754
