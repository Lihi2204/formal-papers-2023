module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Yu. Glazyrina, Yu. S. Goryacheva, Sz.
   Gy. Révész, "The growth order of the optimal constants in Tur\'{a}n-Er\H{o}d type
   inequalities in $L^q(K,\mu)$", arXiv:2306.14315, https://arxiv.org/abs/2306.14315. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14315.Defs
public import Papers.arxiv_2306_14315.PolynomialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Small-Width Upper Estimate for Turán–Erőd Constants (`arXiv:2306.14315`)

Upper estimates for $M_{n,q}(K, \mu)$ in the normalized small-width regime
$w \le (1 - \delta) / m$, where $m = 5 + \sqrt{e^2 - 1}$, $K \subset [-1, 1] \times [-iw, iw]$
contains $\pm 1$, and a vertical strip of width $w$ inside $[-\delta, \delta]$ carries measure at
least $\frac{1}{2} w \theta \mu(K)$.

## Main declarations

- `mConst`, `mConst_gt_seven`, `mConst_lt_eight`, `five_lt_mConst`,
  `sqrt_exp_two_sub_one_add_two_eq`: the width threshold constant $m = 5 + \sqrt{e^2 - 1}$.
- `smallWidthIdx`: index $k = \lfloor (1 - A - w) n / 2 \rfloor$ selecting $p_{n,k}$.
- `smallWidth_normalized_posA_fixedPoly`: uniform finite-$q$ derivative-to-polynomial ratio bound
  for the single $q$-independent polynomial $p_{n,k}$ when $0 < A \le \delta$.
- `smallWidth_normalized_posA_sharp`, `smallWidth_normalized_posA`: normalized small-width upper
  bound for $0 < A \le \delta$ and all $0 < q \le \infty$.
- `smallWidth_normalized`: normalized small-width upper bound handling both $0 < A \le \delta$
  and $-\delta \le A - w < 0$ via reflection $z \mapsto -z$.

## Source correspondence

Formalizes Section 3 and Section 4 (lines 616–950) of
`main.tex` (`arXiv:2306.14315`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Polynomial Topology

namespace Papers.arxiv_2306_14315

/-! ### 1. The width-threshold constant `mConst` -/

/-- The small-width threshold constant $m = 5 + \sqrt{e^2 - 1}$. -/
noncomputable def mConst : ℝ :=
  5 + Real.sqrt (Real.exp 2 - 1)

/-- Definitional unfolding of `mConst`. -/
theorem mConst_def : mConst = 5 + Real.sqrt (Real.exp 2 - 1) := by rfl

private lemma five_lt_exp_two : (5 : ℝ) < Real.exp 2 := by
  have he_half : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  rw [show Real.exp 2 = (Real.exp (1 / 2)) ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
  have hpow := pow_lt_pow_left₀ he_half (by norm_num) (by norm_num : 4 ≠ 0)
  linarith [show (5 : ℝ) < (3 / 2 : ℝ) ^ 4 by norm_num]

private lemma exp_quarter_lt : Real.exp (1 / 4) < 4 / 3 := by
  have h : (3 / 4 : ℝ) < Real.exp (-1 / 4) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 4 : ℝ) ≠ 0)]
  rw [show (1 / 4 : ℝ) = -(-1 / 4) by ring, Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  rw [show Real.exp 1 = (Real.exp (1 / 4)) ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
  have hpow := pow_lt_pow_left₀ exp_quarter_lt (Real.exp_pos _).le (by norm_num : 4 ≠ 0)
  linarith [show (4 / 3 : ℝ) ^ 4 < 4 by norm_num]

private lemma exp_two_lt_ten : Real.exp 2 < 10 := by
  rw [show Real.exp 2 = (Real.exp (1 / 4)) ^ 8 by rw [← Real.exp_nat_mul]; norm_num]
  have hpow := pow_lt_pow_left₀ exp_quarter_lt (Real.exp_pos _).le (by norm_num : 8 ≠ 0)
  linarith [show (4 / 3 : ℝ) ^ 8 < 10 by norm_num]

/-- Lower bound `7 < mConst`. -/
theorem mConst_gt_seven : 7 < mConst := by
  rw [mConst_def]
  have hsqrt : (2 : ℝ) < Real.sqrt (Real.exp 2 - 1) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [five_lt_exp_two]
  linarith

/-- Upper bound `mConst < 8`. -/
theorem mConst_lt_eight : mConst < 8 := by
  rw [mConst_def]
  have hsqrt : Real.sqrt (Real.exp 2 - 1) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [exp_two_lt_ten]
  linarith

/-- Strict lower bound `5 < mConst`. -/
theorem five_lt_mConst : 5 < mConst := by linarith [mConst_gt_seven]

/-- Exact relation $\sqrt{e^2 - 1} + 2 = m - 3$. -/
theorem sqrt_exp_two_sub_one_add_two_eq :
    Real.sqrt (Real.exp 2 - 1) + 2 = mConst - 3 := by
  rw [mConst_def]; ring

private lemma one_sub_five_div_mConst_pos : 0 < 1 - 5 / mConst := by
  have hm := mConst_gt_seven
  have h5m : 5 / mConst < 5 / 7 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith

private lemma three_sub_five_div_mConst_sub_four_bounds :
    4 / 3 < 3 - 5 / (mConst - 4) ∧ 3 - 5 / (mConst - 4) < 7 / 4 := by
  have hm7 := mConst_gt_seven; have hm8 := mConst_lt_eight
  have hlo : 5 / 4 < 5 / (mConst - 4) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hhi : 5 / (mConst - 4) < 5 / 3 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  exact ⟨by linarith, by linarith⟩

private lemma two_div_three_sub_bounds :
    12 / 11 < 2 / (3 - 5 / (mConst - 4)) ∧ 2 / (3 - 5 / (mConst - 4)) < 3 / 2 := by
  obtain ⟨hlo, hhi⟩ := three_sub_five_div_mConst_sub_four_bounds
  have hS_pos : 0 < 3 - 5 / (mConst - 4) := by linarith
  exact ⟨by rw [div_lt_div_iff₀ (by norm_num) hS_pos]; linarith,
    by rw [div_lt_div_iff₀ hS_pos (by norm_num)]; linarith⟩

private lemma four_sqrt_seventeen_div_le :
    4 * Real.sqrt 17 / (1 - 5 / mConst) ≤ 121 := by
  have h17 : Real.sqrt 17 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hden : 2 / 7 < 1 - 5 / mConst := by
    have h5m : 5 / mConst < 5 / 7 := by
      rw [div_lt_div_iff₀ (by linarith [mConst_gt_seven]) (by norm_num)]
      linarith [mConst_gt_seven]
    linarith
  rw [div_le_iff₀ one_sub_five_div_mConst_pos]; nlinarith

private lemma one_lt_log_inv_w {δ w : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hw_pos : 0 < w)
    (hw_small : w ≤ (1 - δ) / mConst) : 1 < Real.log (1 / w) := by
  have hm7 := mConst_gt_seven
  have h1 : (1 - δ) / mConst ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith [hδ.1]
  have h7_le : 7 ≤ 1 / w := (le_div_iff₀ hw_pos).mpr (by nlinarith [hw_small.trans h1])
  have hlog := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le exp_one_lt_four (by linarith))
  rwa [Real.log_exp] at hlog

/-! ### 2. Index selection and parameter bounds -/

/-- Index $k = \lfloor (1 - A - w) n / 2 \rfloor$ selecting the extremal polynomial $p_{n,k}$
in the small-width regime so that $M_{n,k} \in [A + w, A + \frac{3}{2} w]$. -/
noncomputable def smallWidthIdx (n : ℕ) (A w : ℝ) : ℕ :=
  Nat.floor ((1 - A - w) * (n : ℝ) / 2)

/-- Definitional unfolding of `smallWidthIdx`. -/
theorem smallWidthIdx_def (n : ℕ) (A w : ℝ) :
    smallWidthIdx n A w = Nat.floor ((1 - A - w) * (n : ℝ) / 2) := by rfl

private lemma smallWidth_param_bounds {δ w A : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hw_pos : 0 < w)
    (hw_small : w ≤ (1 - δ) / mConst) (hA_pos : 0 < A) (hA_le : A ≤ δ) :
    w ∈ Set.Ioo 0 1 ∧ A ∈ Set.Ioo 0 1 ∧ A + 3 * w < 1 ∧
      (1 - δ) * (1 - 5 / mConst) ≤ 1 - (A + 5 * w) ∧
      0 < (1 - δ) * (1 - 5 / mConst) ∧
      w ≤ (1 - (A + 3 * w)) / (Real.sqrt (Real.exp 2 - 1) + 2) := by
  have hm7 := mConst_gt_seven
  have hm0 : 0 < mConst := by linarith
  have hmw : mConst * w ≤ 1 - δ := by linarith [(le_div_iff₀ hm0).mp hw_small]
  have h7w : 7 * w ≤ 1 - δ := by nlinarith
  have h5_eq : 1 - δ - 5 * ((1 - δ) / mConst) = (1 - δ) * (1 - 5 / mConst) := by
    field_simp [hm0.ne']
  have hw_le_sqrt : w ≤ (1 - (A + 3 * w)) / (Real.sqrt (Real.exp 2 - 1) + 2) := by
    rw [sqrt_exp_two_sub_one_add_two_eq, le_div_iff₀ (by linarith)]; linarith
  exact ⟨⟨hw_pos, by linarith [hδ.1]⟩, ⟨hA_pos, lt_of_le_of_lt hA_le hδ.2⟩, by linarith,
    by linarith, mul_pos (sub_pos.mpr hδ.2) one_sub_five_div_mConst_pos, hw_le_sqrt⟩

private lemma smallWidthIdx_props {δ w A : ℝ} {n : ℕ} (hw_pos : 0 < w)
    (hw_small : w ≤ (1 - δ) / mConst) (hA_pos : 0 < A) (hA_le : A ≤ δ) (hn : 4 / w ≤ n) :
    let k := smallWidthIdx n A w
    0 < k ∧ 2 * k < n - 1 ∧ A + w ≤ mNK n k ∧ mNK n k ≤ A + 3 / 2 * w := by
  have hm7 := mConst_gt_seven
  have hmw : mConst * w ≤ 1 - δ := by linarith [(le_div_iff₀ (by linarith)).mp hw_small]
  have h7w : 7 * w ≤ 1 - δ := by nlinarith
  have hw_lt : w < 1 / 7 := by linarith
  have h4w : 4 ≤ (n : ℝ) * w := by linarith [(div_le_iff₀ hw_pos).mp hn]
  have hn_gt28 : (28 : ℝ) < n := by nlinarith [hw_lt]
  have hn_nat : 28 < n := by exact_mod_cast hn_gt28
  have hn_pos : (0 : ℝ) < n := by linarith
  have hk_ge1 : (1 : ℝ) ≤ (1 - A - w) * (n : ℝ) / 2 := by
    have : 6 * w ≤ 1 - A - w := by linarith
    nlinarith
  set k := smallWidthIdx n A w
  have hk_pos : 0 < k := Nat.floor_pos.mpr hk_ge1
  have hk_le : (k : ℝ) ≤ (1 - A - w) * (n : ℝ) / 2 := Nat.floor_le (by linarith)
  have hk_lt : (1 - A - w) * (n : ℝ) / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2k_lt : (2 * k : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; nlinarith
  have h2kn1 : 2 * k < n - 1 := by exact_mod_cast h2k_lt
  have hM_lo : A + w ≤ mNK n k := by
    rw [mNK_def]
    have : 2 * (k : ℝ) / (n : ℝ) ≤ 1 - A - w := (div_le_iff₀ hn_pos).mpr (by linarith)
    linarith
  have hM_hi : mNK n k ≤ A + 3 / 2 * w := by
    rw [mNK_def]
    have h1nw : 1 ≤ (n : ℝ) * w / 4 := by linarith
    have hlo : (1 - A - 3 / 2 * w) * (n : ℝ) / 2 < (k : ℝ) := by linarith
    have hdiv : 1 - A - 3 / 2 * w < 2 * (k : ℝ) / (n : ℝ) :=
      (lt_div_iff₀ hn_pos).mpr (by linarith)
    linarith
  exact ⟨hk_pos, h2kn1, hM_lo, hM_hi⟩

/-! ### 3. Lower bound on `J_Q` and nonzero norms -/

private lemma smallWidth_mem_polyZerosIn {K : Set ℂ} (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K)
    {n k : ℕ} (hk : k ≤ n) : pNK n k ∈ polyZerosIn n K := by
  rw [mem_polyZerosIn]
  refine ⟨pNK_ne_zero n k, pNK_natDegree hk, fun z hz ↦ ?_⟩
  rcases pNK_rootSet_subset n k hz with rfl | rfl
  exacts [hneg, hpos]

private lemma smallWidth_pNKReal_lower {n k : ℕ} (hk0 : 0 < k) (h2kn : 2 * k < n - 1)
    {w A : ℝ} (hw_pos : 0 < w) (hA_pos : 0 < A) (hA5w : A + 5 * w < 1)
    (hM_lo : A + w ≤ mNK n k) (hM_hi : mNK n k ≤ A + 3 / 2 * w) :
    0 < pNKReal n k (A + 4 * w) ∧ pNKReal n k (A + 4 * w) ≤ pNKReal n k (A - w) ∧
      ∀ z : ℂ, z.re ∈ Set.Icc (A - w) A → pNKReal n k (A - w) ≤ ‖(pNK n k).eval z‖ := by
  have h2kn' : 2 * k < n := by omega
  have hAw_mem : A - w ∈ Set.Ioo (-1) 1 := ⟨by linarith, by linarith⟩
  have hBw_mem : A + 4 * w ∈ Set.Ioo (-1) 1 := ⟨by linarith, by linarith⟩
  have hBw_pos : 0 < pNKReal n k (A + 4 * w) := pNKReal_pos n k hBw_mem
  have hM := mNK_mem_Ioo hk0 h2kn'
  set M := mNK n k
  have hx_mem : M - (A - w) ∈ Set.Icc 0 (1 - M) := ⟨by linarith, by linarith [hBw_mem.2]⟩
  have hsymm := pNKReal_symm_le hk0 h2kn' hx_mem
  rw [show M - (M - (A - w)) = A - w by ring] at hsymm
  have hAnti : pNKReal n k (A + 4 * w) ≤ pNKReal n k (M + (M - (A - w))) :=
    (pNKReal_strictAntiOn hk0 h2kn').antitoneOn ⟨by linarith, by linarith [hBw_mem.2]⟩
      ⟨by linarith, hBw_mem.2.le⟩ (by linarith)
  have hpt : ∀ z : ℂ, z.re ∈ Set.Icc (A - w) A →
      pNKReal n k (A - w) ≤ ‖(pNK n k).eval z‖ := fun z hz ↦
    ((pNKReal_strictMonoOn hk0 h2kn').monotoneOn ⟨hAw_mem.1.le, by linarith⟩
      ⟨by linarith [hz.1, hAw_mem.1], by linarith [hz.2]⟩ hz.1).trans
      (pNKReal_le_norm_pNK_eval n k z)
  exact ⟨hBw_pos, hAnti.trans hsymm, hpt⟩

private lemma smallWidth_linfNorm_ne_zero {K : Set ℂ} (hK : IsCompact K) {μ : Measure ℂ}
    (hμ0 : 0 < μ K) (hμtop : μ K ≠ ⊤) {θ w A : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hw_pos : 0 < w)
    (hA_pos : 0 < A) (hA5w : A + 5 * w < 1) {n k : ℕ} (hk0 : 0 < k) (h2kn : 2 * k < n - 1)
    (hM_lo : A + w ≤ mNK n k) (hM_hi : mNK n k ≤ A + 3 / 2 * w)
    (hQstar : w / 2 * θ * (μ K).toReal ≤ (μ {z ∈ K | z.re ∈ Set.Icc (A - w) A}).toReal) :
    linfNorm K μ (pNK n k) ≠ 0 := by
  set Qstar : Set ℂ := {z ∈ K | z.re ∈ Set.Icc (A - w) A}
  have hμK_pos : 0 < (μ K).toReal := ENNReal.toReal_pos hμ0.ne' hμtop
  have hQstar_real_pos : 0 < (μ Qstar).toReal := by
    have : 0 < w / 2 * θ * (μ K).toReal := mul_pos (mul_pos (half_pos hw_pos) hθ.1) hμK_pos
    linarith
  have hQstar_pos : 0 < μ Qstar := by
    by_contra hle
    rw [nonpos_iff_eq_zero.mp (not_lt.mp hle), ENNReal.toReal_zero] at hQstar_real_pos
    exact lt_irrefl 0 hQstar_real_pos
  have hν_pos : 0 < (μ.restrict K) Qstar := by
    rw [Measure.restrict_apply₀' hK.isClosed.measurableSet.nullMeasurableSet,
      Set.inter_eq_left.mpr (fun _ (hz : _ ∈ Qstar) ↦ hz.1)]
    exact hQstar_pos
  have hne : (Qstar ∩ (μ.restrict K).support).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : Qstar ⊆ (μ.restrict K).supportᶜ := fun z hz hmem ↦ by
      have : z ∈ Qstar ∩ (μ.restrict K).support := ⟨hz, hmem⟩
      rw [hempty] at this; exact this
    exact hν_pos.ne' (measure_mono_null hsub
      (ae_iff.mp (Measure.support_mem_ae (μ := μ.restrict K))))
  obtain ⟨z, hzQ, hz_supp⟩ := hne
  obtain ⟨hBw_pos, hBw_le, hpt⟩ :=
    smallWidth_pNKReal_lower hk0 h2kn hw_pos hA_pos hA5w hM_lo hM_hi
  exact (lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le hBw_pos hBw_le) (hpt z hzQ.2))
    (le_linfNorm_of_mem_support hK.isBounded hz_supp)).ne'

private lemma smallWidth_JQ_lower {K : Set ℂ} (hK : IsCompact K) {μ : Measure ℂ}
    (hμtop : μ K ≠ ⊤) {θ w A : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hw_pos : 0 < w)
    (hA_pos : 0 < A) (hA5w : A + 5 * w < 1) {n k : ℕ} (hk0 : 0 < k) (h2kn : 2 * k < n - 1)
    (hM_lo : A + w ≤ mNK n k) (hM_hi : mNK n k ≤ A + 3 / 2 * w)
    (hQstar : w / 2 * θ * (μ K).toReal ≤ (μ {z ∈ K | z.re ∈ Set.Icc (A - w) A}).toReal)
    {q : ℝ} (hq : 0 < q) :
    pNKReal n k (A - w) ^ q * (w / 2 * θ * (μ K).toReal) ≤
      ∫ z in {z ∈ K | z.re ∈ Set.Icc (A - 2 * w) (A + 5 * w)}, ‖(pNK n k).eval z‖ ^ q ∂μ ∧
    pNKReal n k (A + 4 * w) ^ q * (w / 2 * θ * (μ K).toReal) ≤
      ∫ z in {z ∈ K | z.re ∈ Set.Icc (A - 2 * w) (A + 5 * w)}, ‖(pNK n k).eval z‖ ^ q ∂μ := by
  set Qstar : Set ℂ := {z ∈ K | z.re ∈ Set.Icc (A - w) A}
  set Q : Set ℂ := {z ∈ K | z.re ∈ Set.Icc (A - 2 * w) (A + 5 * w)}
  have hQstar_sub : Qstar ⊆ Q := fun _ ⟨hzK, h1, h2⟩ ↦ ⟨hzK, by linarith, by linarith⟩
  have hQ_sub : Q ⊆ K := fun _ hz ↦ hz.1
  have hint_Q : IntegrableOn (fun z : ℂ ↦ ‖(pNK n k).eval z‖ ^ q) Q μ :=
    (integrableOn_norm_rpow_of_isCompact hK hμtop hq.le (pNK n k)).mono_set hQ_sub
  have hQstar_meas : MeasurableSet Qstar :=
    (hK.isClosed.inter (isClosed_Icc.preimage Complex.continuous_re)).measurableSet
  have hQstar_top : μ Qstar ≠ ⊤ :=
    ((measure_mono (hQstar_sub.trans hQ_sub)).trans_lt hμtop.lt_top).ne
  obtain ⟨hBw_pos, hBw_le, hpt⟩ :=
    smallWidth_pNKReal_lower hk0 h2kn hw_pos hA_pos hA5w hM_lo hM_hi
  have hAw_pos : 0 < pNKReal n k (A - w) := lt_of_lt_of_le hBw_pos hBw_le
  have hconst_int : ∫ _ in Qstar, pNKReal n k (A - w) ^ q ∂μ =
      (μ.real Qstar) * pNKReal n k (A - w) ^ q := by rw [setIntegral_const, smul_eq_mul]
  have hmono1 : ∫ _ in Qstar, pNKReal n k (A - w) ^ q ∂μ ≤
      ∫ z in Qstar, ‖(pNK n k).eval z‖ ^ q ∂μ :=
    setIntegral_mono_on (integrableOn_const hQstar_top) (hint_Q.mono_set hQstar_sub)
      hQstar_meas fun z hz ↦ Real.rpow_le_rpow hAw_pos.le (hpt z hz.2) hq.le
  have hmono2 : ∫ z in Qstar, ‖(pNK n k).eval z‖ ^ q ∂μ ≤
      ∫ z in Q, ‖(pNK n k).eval z‖ ^ q ∂μ :=
    setIntegral_mono_set hint_Q
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q) hQstar_sub.eventuallySubset
  have hlow : pNKReal n k (A - w) ^ q * (w / 2 * θ * (μ K).toReal) ≤
      ∫ z in Q, ‖(pNK n k).eval z‖ ^ q ∂μ := by
    have hmul : pNKReal n k (A - w) ^ q * (w / 2 * θ * (μ K).toReal) ≤
        (μ.real Qstar) * pNKReal n k (A - w) ^ q := by
      change _ ≤ (μ Qstar).toReal * _; rw [mul_comm (μ Qstar).toReal]
      exact mul_le_mul_of_nonneg_left hQstar (Real.rpow_nonneg hAw_pos.le q)
    linarith
  have hnn : 0 ≤ w / 2 * θ * (μ K).toReal :=
    mul_nonneg (mul_nonneg (half_pos hw_pos).le hθ.1.le) ENNReal.toReal_nonneg
  exact ⟨hlow, le_trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hBw_pos.le hBw_le hq.le) hnn) hlow⟩

/-! ### 4. Pointwise bounds on `Q`, `K_A`, and `K_B` -/

private lemma smallWidth_pointwise_Q {w A δ : ℝ} (hw_pos : 0 < w)
    (hA_pos : 0 < A) (hden5 : (1 - δ) * (1 - 5 / mConst) ≤ 1 - (A + 5 * w))
    (hden_pos : 0 < (1 - δ) * (1 - 5 / mConst)) {n k : ℕ} (hk0 : 0 < k) (h2kn : 2 * k < n - 1)
    (hM_lo : A + w ≤ mNK n k) (hM_hi : mNK n k ≤ A + 3 / 2 * w) {z : ℂ}
    (hz_re : z.re ∈ Set.Icc (A - 2 * w) (A + 5 * w)) (hz_im : |z.im| ≤ w) :
    ‖(pNK n k).derivative.eval z‖ / (n : ℝ) ≤
      (Real.sqrt 17 / ((1 - δ) * (1 - 5 / mConst))) * w * ‖(pNK n k).eval z‖ := by
  have hkn : k < n := by omega
  have hnk : 1 ≤ n - k := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hderiv_norm :
      ‖(pNK n k).derivative.eval z‖ =
        (n : ℝ) * ‖1 + z‖ ^ (n - k - 1) * ‖1 - z‖ ^ (k - 1) * ‖(mNK n k : ℂ) - z‖ := by
    rw [congrArg (Polynomial.eval z) (pNK_derivative hk0 hkn)]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, norm_mul, norm_pow,
      Complex.norm_natCast]
  have hp_norm :
      ‖(pNK n k).eval z‖ =
        ‖1 + z‖ * ‖1 - z‖ * (‖1 + z‖ ^ (n - k - 1) * ‖1 - z‖ ^ (k - 1)) := by
    rw [pNK_eval, norm_mul, norm_pow, norm_pow,
      show ‖1 + z‖ ^ (n - k) = ‖1 + z‖ * ‖1 + z‖ ^ (n - k - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hnk],
      show ‖1 - z‖ ^ k = ‖1 - z‖ * ‖1 - z‖ ^ (k - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hk0]]
    ring
  have hnorm_id : ‖1 + z‖ * ‖1 - z‖ * ‖(pNK n k).derivative.eval z‖ =
      (n : ℝ) * ‖(pNK n k).eval z‖ * ‖(mNK n k : ℂ) - z‖ := by rw [hderiv_norm, hp_norm]; ring
  have hMz_sq : ‖(mNK n k : ℂ) - z‖ ^ 2 ≤ (Real.sqrt 17 * w) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre_diff : |mNK n k - z.re| ≤ 4 * w := abs_le.mpr ⟨by linarith [hz_re.2],
      by linarith [hz_re.1]⟩
    have hre_sq : (mNK n k - z.re) ^ 2 ≤ (4 * w) ^ 2 := by
      rw [← sq_abs (mNK n k - z.re)]; exact pow_le_pow_left₀ (abs_nonneg _) hre_diff 2
    have him_sq : (-z.im) ^ 2 ≤ w ^ 2 := by
      rw [neg_sq, ← sq_abs z.im]; exact pow_le_pow_left₀ (abs_nonneg _) hz_im 2
    have h17 : (Real.sqrt 17 * w) ^ 2 = 17 * w ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
    linarith
  have hMz_le : ‖(mNK n k : ℂ) - z‖ ≤ Real.sqrt 17 * w := by
    nlinarith [norm_nonneg ((mNK n k : ℂ) - z), mul_nonneg (Real.sqrt_nonneg 17) hw_pos.le]
  have hz_abs : |z.re| ≤ A + 5 * w := abs_le.mpr ⟨by linarith [hz_re.1], hz_re.2⟩
  have hA5w_lt : A + 5 * w < 1 := by linarith
  have hz1_pos : 0 < 1 - z.re := by linarith [(abs_le.mp hz_abs).2]
  have hden_le_prod : (1 - δ) * (1 - 5 / mConst) ≤ ‖1 + z‖ * ‖1 - z‖ := by
    have hsq : z.re ^ 2 ≤ (A + 5 * w) ^ 2 := by
      rw [← sq_abs z.re]; exact pow_le_pow_left₀ (abs_nonneg _) hz_abs 2
    have hprod_ge : (1 - δ) * (1 - 5 / mConst) ≤ (1 + z.re) * (1 - z.re) := by
      have h1 : (1 - (A + 5 * w)) * 1 ≤ (1 - (A + 5 * w)) * (1 + (A + 5 * w)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    have hre1 : 1 + z.re ≤ ‖1 + z‖ := by simpa using Complex.re_le_norm (1 + z)
    have hre2 : 1 - z.re ≤ ‖1 - z‖ := by simpa using Complex.re_le_norm (1 - z)
    exact hprod_ge.trans (mul_le_mul hre1 hre2 hz1_pos.le (norm_nonneg _))
  have hprod_mul : (1 - δ) * (1 - 5 / mConst) * ‖(pNK n k).derivative.eval z‖ ≤
      (n : ℝ) * ‖(pNK n k).eval z‖ * (Real.sqrt 17 * w) :=
    (mul_le_mul_of_nonneg_right hden_le_prod (norm_nonneg _)).trans
      (hnorm_id.symm ▸ mul_le_mul_of_nonneg_left hMz_le (mul_nonneg hn_pos.le (norm_nonneg _)))
  rw [div_le_iff₀ hn_pos]
  calc ‖(pNK n k).derivative.eval z‖
      ≤ (n : ℝ) * ‖(pNK n k).eval z‖ * (Real.sqrt 17 * w) / ((1 - δ) * (1 - 5 / mConst)) :=
        (le_div_iff₀ hden_pos).mpr (by linarith)
    _ = Real.sqrt 17 / ((1 - δ) * (1 - 5 / mConst)) * w * ‖(pNK n k).eval z‖ * n := by ring

private lemma smallWidth_pointwise_KA {δ w A : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hw_pos : 0 < w)
    (hw_small : w ≤ (1 - δ) / mConst) (hA_pos : 0 < A) (hA_le : A ≤ δ) {n k : ℕ}
    (hk0 : 0 < k) (h2kn : 2 * k < n - 1) (hn_4w : 4 / w ≤ n)
    (hM_lo : A + w ≤ mNK n k) (hM_hi : mNK n k ≤ A + 3 / 2 * w)
    {z : ℂ} (hz_re : z.re ∈ Set.Icc (-1) (A - 2 * w)) (hz_im : |z.im| ≤ w) :
    ‖(pNK n k).derivative.eval z‖ / (n : ℝ) ≤
      ‖(pNK n k).eval (((A - 2 * w : ℝ) : ℂ) + (w : ℂ) * Complex.I)‖ /
        ((1 - δ) * (1 - 5 / mConst)) := by
  obtain ⟨hw_mem, hA_mem, hB_lt, _, hden_pos, hw_le⟩ :=
    smallWidth_param_bounds hδ hw_pos hw_small hA_pos hA_le
  have hkn : k < n := by omega
  have hnk : n - 1 - k = n - k - 1 := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hM := mNK_mem_Ioo hk0 (by omega : 2 * k < n)
  have hMz_le : ‖(mNK n k : ℂ) - z‖ ≤ ‖1 - z‖ := by
    have hsq : ‖(mNK n k : ℂ) - z‖ ^ 2 ≤ ‖1 - z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      have hpos : 0 ≤ (1 - mNK n k) * (1 + mNK n k - 2 * z.re) :=
        mul_nonneg (sub_pos.mpr hM.2).le (by linarith [hz_re.2])
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.sub_im,
        Complex.ofReal_im, Complex.one_im, zero_sub]
      linarith
    nlinarith [norm_nonneg ((mNK n k : ℂ) - z), norm_nonneg (1 - z)]
  have hderiv_le : ‖(pNK n k).derivative.eval z‖ / (n : ℝ) ≤ ‖(pNK (n - 1) k).eval z‖ := by
    rw [congrArg (Polynomial.eval z) (pNK_derivative hk0 hkn), pNK_eval, hnk]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, norm_mul, norm_pow,
      Complex.norm_natCast]
    rw [mul_assoc (n : ℝ), mul_assoc (n : ℝ), mul_div_cancel_left₀ _ hn_pos.ne', mul_assoc]
    have hk_pow : ‖1 - z‖ ^ (k - 1) * ‖1 - z‖ = ‖1 - z‖ ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk0]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMz_le (by positivity))
      (by positivity)).trans_eq (by rw [hk_pow])
  have hf_le := fNK_sub_one_le_left hw_mem hA_mem hB_lt hk0 h2kn hn_4w hM_lo hM_hi hw_le hz_re
  set zA : ℂ := ((A - 2 * w : ℝ) : ℂ) + (w : ℂ) * Complex.I
  have hf_eq : Real.sqrt (fNK (n - 1) k w (A - 2 * w)) = ‖(pNK (n - 1) k).eval zA‖ := by
    rw [fNK_eq_norm_pNK_eval_sq, Real.sqrt_sq (norm_nonneg _)]
  have hfac : ‖(pNK n k).eval zA‖ = ‖1 + zA‖ * ‖(pNK (n - 1) k).eval zA‖ := by
    rw [pNK_eval, pNK_eval, hnk]; simp only [norm_mul, norm_pow]
    rw [show ‖1 + zA‖ ^ (n - k) = ‖1 + zA‖ * ‖1 + zA‖ ^ (n - k - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n - k)]]
    ring
  have hden_le : (1 - δ) * (1 - 5 / mConst) ≤ ‖1 + zA‖ := by
    have hre : (1 + zA).re = 1 + (A - 2 * w) := by simp [zA]
    exact (show (1 - δ) * (1 - 5 / mConst) ≤ 1 + (A - 2 * w) by linarith).trans
      (hre ▸ Complex.re_le_norm (1 + zA))
  calc ‖(pNK n k).derivative.eval z‖ / (n : ℝ)
      ≤ ‖(pNK (n - 1) k).eval z‖ := hderiv_le
    _ ≤ Real.sqrt (fNK (n - 1) k w z.re) := norm_pNK_eval_le_sqrt_fNK hz_im
    _ ≤ Real.sqrt (fNK (n - 1) k w (A - 2 * w)) := Real.sqrt_le_sqrt hf_le
    _ = ‖(pNK (n - 1) k).eval zA‖ := hf_eq
    _ ≤ ‖(pNK n k).eval zA‖ / ((1 - δ) * (1 - 5 / mConst)) := by
        rw [le_div_iff₀ hden_pos, mul_comm, hfac]
        exact mul_le_mul_of_nonneg_right hden_le (norm_nonneg _)

private lemma smallWidth_pointwise_KB {δ w A : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hw_pos : 0 < w)
    (hw_small : w ≤ (1 - δ) / mConst) (hA_pos : 0 < A) (hA_le : A ≤ δ) {n k : ℕ}
    (hk0 : 0 < k) (h2kn : 2 * k < n - 1) (hn_4w : 4 / w ≤ n)
    (hM_lo : A + w ≤ mNK n k) (hM_hi : mNK n k ≤ A + 3 / 2 * w)
    {z : ℂ} (hz_re : z.re ∈ Set.Icc (A + 5 * w) 1) (hz_im : |z.im| ≤ w) :
    ‖(pNK n k).derivative.eval z‖ / (n : ℝ) ≤
      ‖(pNK n k).eval (((A + 5 * w : ℝ) : ℂ) + (w : ℂ) * Complex.I)‖ /
        ((1 - δ) * (1 - 5 / mConst)) := by
  obtain ⟨hw_mem, _, hB_lt, hden5, hden_pos, hw_le⟩ :=
    smallWidth_param_bounds hδ hw_pos hw_small hA_pos hA_le
  have hkn : k < n := by omega
  have hnk : n - 1 - (k - 1) = n - k := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hM := mNK_mem_Ioo hk0 (by omega : 2 * k < n)
  have hMz_le : ‖(mNK n k : ℂ) - z‖ ≤ ‖1 + z‖ := by
    have hsq : ‖(mNK n k : ℂ) - z‖ ^ 2 ≤ ‖1 + z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      have hpos : 0 ≤ (1 + mNK n k) * (1 - mNK n k + 2 * z.re) :=
        mul_nonneg (by linarith [hM.1]) (by linarith [hz_re.1])
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.one_re,
        Complex.sub_im, Complex.ofReal_im, Complex.add_im, Complex.one_im, zero_sub, zero_add]
      linarith
    nlinarith [norm_nonneg ((mNK n k : ℂ) - z), norm_nonneg (1 + z)]
  have hderiv_le :
      ‖(pNK n k).derivative.eval z‖ / (n : ℝ) ≤ ‖(pNK (n - 1) (k - 1)).eval z‖ := by
    rw [congrArg (Polynomial.eval z) (pNK_derivative hk0 hkn), pNK_eval, hnk]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, norm_mul, norm_pow,
      Complex.norm_natCast]
    rw [mul_assoc (n : ℝ), mul_assoc (n : ℝ), mul_div_cancel_left₀ _ hn_pos.ne', mul_assoc]
    have hk_pow : ‖1 + z‖ ^ (n - k - 1) * ‖1 + z‖ = ‖1 + z‖ ^ (n - k) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n - k)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMz_le (by positivity))
      (by positivity)).trans_eq (by rw [← hk_pow]; ring)
  have hf_le := fNK_sub_one_sub_one_le_right hw_mem hB_lt hk0 h2kn hn_4w hM_lo hM_hi hw_le
    (by simpa only [show A + 3 * w + 2 * w = A + 5 * w by ring] using hz_re)
  set zB : ℂ := ((A + 5 * w : ℝ) : ℂ) + (w : ℂ) * Complex.I
  have hf_eq : Real.sqrt (fNK (n - 1) (k - 1) w (A + 5 * w)) =
      ‖(pNK (n - 1) (k - 1)).eval zB‖ := by
    rw [fNK_eq_norm_pNK_eval_sq, Real.sqrt_sq (norm_nonneg _)]
  have hfac : ‖(pNK n k).eval zB‖ = ‖1 - zB‖ * ‖(pNK (n - 1) (k - 1)).eval zB‖ := by
    rw [pNK_eval, pNK_eval, hnk]; simp only [norm_mul, norm_pow]
    rw [show ‖1 - zB‖ ^ k = ‖1 - zB‖ * ‖1 - zB‖ ^ (k - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hk0]]
    ring
  have hden_le : (1 - δ) * (1 - 5 / mConst) ≤ ‖1 - zB‖ := by
    have hre : (1 - zB).re = 1 - (A + 5 * w) := by simp [zB]
    exact hden5.trans (hre ▸ Complex.re_le_norm (1 - zB))
  calc ‖(pNK n k).derivative.eval z‖ / (n : ℝ)
      ≤ ‖(pNK (n - 1) (k - 1)).eval z‖ := hderiv_le
    _ ≤ Real.sqrt (fNK (n - 1) (k - 1) w z.re) := norm_pNK_eval_le_sqrt_fNK hz_im
    _ ≤ Real.sqrt (fNK (n - 1) (k - 1) w (A + 5 * w)) :=
        Real.sqrt_le_sqrt (by simpa only [show A + 3 * w + 2 * w = A + 5 * w by ring] using hf_le)
    _ = ‖(pNK (n - 1) (k - 1)).eval zB‖ := hf_eq
    _ ≤ ‖(pNK n k).eval zB‖ / ((1 - δ) * (1 - 5 / mConst)) := by
        rw [le_div_iff₀ hden_pos, mul_comm, hfac]
        exact mul_le_mul_of_nonneg_right hden_le (norm_nonneg _)

/-! ### 5. Endpoint logarithmic estimates -/

private lemma log_ratio_pNK {n k : ℕ} (hk0 : 0 < k) (h2kn : 2 * k < n - 1) {x dw w : ℝ}
    (hw_pos : 0 < w) (hx : x ∈ Set.Ioo (-1) 1) :
    let a := ((1 + x + dw) ^ 2 + w ^ 2) / (1 + x) ^ 2
    let b := ((1 - x - dw) ^ 2 + w ^ 2) / (1 - x) ^ 2
    0 < a ∧ 0 < b ∧
    Real.log (‖(pNK n k).eval (((x + dw : ℝ) : ℂ) + (w : ℂ) * Complex.I)‖ / pNKReal n k x) =
      (n : ℝ) / 4 * ((1 + mNK n k) * Real.log a + (1 - mNK n k) * Real.log b) := by
  intro a b
  have h1px : 0 < 1 + x := by linarith [hx.1]
  have h1mx : 0 < 1 - x := by linarith [hx.2]
  have ha_pos : 0 < a := div_pos (by positivity) (sq_pos_of_ne_zero h1px.ne')
  have hb_pos : 0 < b := div_pos (by positivity) (sq_pos_of_ne_zero h1mx.ne')
  set z : ℂ := ((x + dw : ℝ) : ℂ) + (w : ℂ) * Complex.I
  have hzr : z.re = x + dw := by simp [z]
  have hzi : z.im = w := by simp [z]
  have hp_pos : 0 < pNKReal n k x := pNKReal_pos n k hx
  have hz_pos : 0 < ‖(pNK n k).eval z‖ := by
    have hf : ‖(pNK n k).eval z‖ ^ 2 = fNK n k w (x + dw) := by
      rw [norm_pNK_eval_sq_eq_fNK, hzr, hzi]
    nlinarith [norm_nonneg ((pNK n k).eval z), fNK_pos n k hw_pos.ne' (x + dw)]
  have hratio_sq : (‖(pNK n k).eval z‖ / pNKReal n k x) ^ 2 = a ^ (n - k) * b ^ k := by
    rw [div_pow, norm_pNK_eval, hzr, hzi, pNKReal_def, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm (n - k) 2, mul_comm k 2, pow_mul, pow_mul, mul_div_mul_comm, ← div_pow, ← div_pow]
    congr 2 <;> ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) * ((1 + mNK n k) / 2) := by
    rw [Nat.cast_sub (by omega : k ≤ n), mNK_def]; field_simp [hn_pos.ne']; ring
  have hk_cast : (k : ℝ) = (n : ℝ) * ((1 - mNK n k) / 2) := by
    rw [mNK_def]; field_simp [hn_pos.ne']; ring
  have h2 : 2 * Real.log (‖(pNK n k).eval z‖ / pNKReal n k x) =
      Real.log (a ^ (n - k) * b ^ k) := by rw [← hratio_sq, Real.log_pow]; norm_num
  rw [Real.log_mul (pow_ne_zero _ ha_pos.ne') (pow_ne_zero _ hb_pos.ne'),
    Real.log_pow, Real.log_pow, hnk_cast, hk_cast] at h2
  exact ⟨ha_pos, hb_pos, by linarith⟩

private lemma smallWidth_endpoint_left {δ w A q : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hw_pos : 0 < w)
    (hw_small : w ≤ (1 - δ) / mConst) (hA_pos : 0 < A) (hA_le : A ≤ δ) {n k : ℕ}
    (hk0 : 0 < k) (h2kn : 2 * k < n - 1) (hM_lo : A + w ≤ mNK n k) (hq : 0 < q)
    (hn_q : (2 / (3 - 5 / (mConst - 4))) * (1 + 1 / q) * Real.log (1 / w) / w ^ 2 ≤ n) :
    ‖(pNK n k).eval (((A - 2 * w : ℝ) : ℂ) + (w : ℂ) * Complex.I)‖ / pNKReal n k (A - w) ≤
      w ^ (1 + 1 / q) := by
  have hm7 := mConst_gt_seven
  have hmw : mConst * w ≤ 1 - δ := by linarith [(le_div_iff₀ (by linarith)).mp hw_small]
  have h7w : 7 * w ≤ 1 - δ := by nlinarith
  have hw_le7 : w ≤ 1 / 7 := by linarith [hδ.1]
  set A' : ℝ := A - w
  set M : ℝ := mNK n k
  have hA'_mem : A' ∈ Set.Ioo (-1) 1 := ⟨by linarith, by linarith [hδ.2]⟩
  have h1pA' : 0 < 1 + A' := by linarith [hA'_mem.1]
  have h1mA' : 0 < 1 - A' := by linarith [hA'_mem.2]
  have h1mA'2 : 0 < 1 - A' ^ 2 := by nlinarith
  have hA'2_le1 : 1 - A' ^ 2 ≤ 1 := by nlinarith [sq_nonneg A']
  obtain ⟨ha_pos, hb_pos, hlog_eq⟩ := log_ratio_pNK hk0 h2kn hw_pos hA'_mem (dw := -w)
  set a := ((1 + A' + -w) ^ 2 + w ^ 2) / (1 + A') ^ 2
  set b := ((1 - A' - -w) ^ 2 + w ^ 2) / (1 - A') ^ 2
  set zA : ℂ := ((A - 2 * w : ℝ) : ℂ) + (w : ℂ) * Complex.I
  have hzA_eq : zA = ((A' + -w : ℝ) : ℂ) + (w : ℂ) * Complex.I := by
    simp [zA, A']; ring_nf
  rw [← hzA_eq] at hlog_eq
  have hM_mem := mNK_mem_Ioo hk0 (by omega : 2 * k < n)
  have hmid : -(M - A') + w - 2 * A' * (M - A') * w / (1 - A' ^ 2) ≤ -(11 / 12) * w := by
    have hMA' : 2 * w ≤ M - A' := by dsimp [A']; linarith
    have hfrac_le : -2 * A' * w / (1 - A' ^ 2) ≤ 1 / 24 := by
      rcases le_or_gt 0 A' with hA0 | hAneg
      · have : 0 ≤ 2 * A' * w / (1 - A' ^ 2) := div_nonneg (by positivity) h1mA'2.le
        rw [show -2 * A' * w / (1 - A' ^ 2) = -(2 * A' * w / (1 - A' ^ 2)) by ring]; linarith
      · have hnum : -2 * A' * w ≤ 2 * w ^ 2 := by nlinarith [show -w < A' by dsimp [A']; linarith]
        have hw2 : w ^ 2 ≤ 1 / 49 := by nlinarith
        have hA'2 : A' ^ 2 ≤ w ^ 2 := by nlinarith [show -w < A' by dsimp [A']; linarith]
        have hden : (48 / 49 : ℝ) ≤ 1 - A' ^ 2 := by linarith
        rw [div_le_iff₀ h1mA'2]; linarith
    have hstep := (mul_le_mul_of_nonneg_left (by linarith : -1 + (-2 * A' * w / (1 - A' ^ 2)) ≤
      -(23 / 24)) (by linarith : 0 ≤ M - A')).trans (mul_le_mul_of_nonpos_right hMA'
      (by norm_num : -(23 / 24 : ℝ) ≤ 0))
    linarith [show -(M - A') - 2 * A' * (M - A') * w / (1 - A' ^ 2) =
      (M - A') * (-1 + (-2 * A' * w / (1 - A' ^ 2))) by ring]
  have hcomb : (1 + M) * Real.log a + (1 - M) * Real.log b ≤ -(11 / 3) * w ^ 2 := by
    have h_lin : (1 + M) * (a - 1) + (1 - M) * (b - 1) =
        4 * w / (1 - A' ^ 2) * (-(M - A') + w - 2 * A' * (M - A') * w / (1 - A' ^ 2)) := by
      dsimp [a, b]
      have h1 : 1 - A' ^ 2 = (1 + A') * (1 - A') := by ring
      field_simp [h1pA'.ne', h1mA'.ne', h1mA'2.ne']; ring
    have h3 : (1 + M) * Real.log a + (1 - M) * Real.log b ≤
        (1 + M) * (a - 1) + (1 - M) * (b - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ha_pos)
        (by linarith [hM_mem.1])) (mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos hb_pos) (by linarith [hM_mem.2]))
    have h4 : 4 * w ≤ 4 * w / (1 - A' ^ 2) :=
      (le_div_iff₀ h1mA'2).mpr (mul_le_of_le_one_right (by linarith) hA'2_le1)
    calc (1 + M) * Real.log a + (1 - M) * Real.log b
        ≤ (1 + M) * (a - 1) + (1 - M) * (b - 1) := h3
      _ = 4 * w / (1 - A' ^ 2) *
            (-(M - A') + w - 2 * A' * (M - A') * w / (1 - A' ^ 2)) := h_lin
      _ ≤ 4 * w / (1 - A' ^ 2) * (-(11 / 12) * w) :=
          mul_le_mul_of_nonneg_left hmid (div_nonneg (by linarith) h1mA'2.le)
      _ ≤ 4 * w * (-(11 / 12) * w) := mul_le_mul_of_nonpos_right h4 (by linarith)
      _ = -(11 / 3) * w ^ 2 := by ring
  have hlog_w : 0 < Real.log (1 / w) := by linarith [one_lt_log_inv_w hδ hw_pos hw_small]
  have hn_1211 : (12 / 11 : ℝ) * (1 + 1 / q) * Real.log (1 / w) / w ^ 2 ≤ n := by
    have hcmp := mul_le_mul_of_nonneg_right two_div_three_sub_bounds.1.le
      (by positivity : 0 ≤ (1 + 1 / q) * Real.log (1 / w) / w ^ 2)
    have h1 : (12 / 11 : ℝ) * (1 + 1 / q) * Real.log (1 / w) / w ^ 2 =
        12 / 11 * ((1 + 1 / q) * Real.log (1 / w) / w ^ 2) := by ring
    have h2 : 2 / (3 - 5 / (mConst - 4)) * ((1 + 1 / q) * Real.log (1 / w) / w ^ 2) =
        2 / (3 - 5 / (mConst - 4)) * (1 + 1 / q) * Real.log (1 / w) / w ^ 2 := by ring
    linarith
  have hn_mul : (12 / 11 : ℝ) * (1 + 1 / q) * Real.log (1 / w) ≤ (n : ℝ) * w ^ 2 :=
    (div_le_iff₀ (sq_pos_of_ne_zero hw_pos.ne')).mp hn_1211
  have hneg_log : -(1 + 1 / q) * Real.log (1 / w) = (1 + 1 / q) * Real.log w := by
    rw [one_div w, Real.log_inv]; ring
  have hlog_le : Real.log (‖(pNK n k).eval zA‖ / pNKReal n k A') ≤
      Real.log (w ^ (1 + 1 / q)) := by
    rw [Real.log_rpow hw_pos]
    calc Real.log (‖(pNK n k).eval zA‖ / pNKReal n k A')
        = (n : ℝ) / 4 * ((1 + M) * Real.log a + (1 - M) * Real.log b) := hlog_eq
      _ ≤ (n : ℝ) / 4 * (-(11 / 3) * w ^ 2) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ (n : ℝ) / 4)
      _ = -(11 / 12) * ((n : ℝ) * w ^ 2) := by ring
      _ ≤ -(11 / 12) * ((12 / 11) * (1 + 1 / q) * Real.log (1 / w)) :=
          mul_le_mul_of_nonpos_left hn_mul (by norm_num)
      _ = (1 + 1 / q) * Real.log w := by rw [← hneg_log]; ring
  have hzA_pos : 0 < ‖(pNK n k).eval zA‖ := by
    have hf : ‖(pNK n k).eval zA‖ ^ 2 = fNK n k w (A' - w) := by
      rw [norm_pNK_eval_sq_eq_fNK]; simp [zA, A']; ring_nf
    nlinarith [norm_nonneg ((pNK n k).eval zA), fNK_pos n k hw_pos.ne' (A' - w)]
  exact (Real.log_le_log_iff (div_pos hzA_pos (pNKReal_pos n k hA'_mem))
    (Real.rpow_pos_of_pos hw_pos _)).mp hlog_le

private lemma smallWidth_endpoint_right {δ w A q : ℝ} (hw_pos : 0 < w)
    (hw_small : w ≤ (1 - δ) / mConst) (hA_pos : 0 < A) (hA_le : A ≤ δ) {n k : ℕ}
    (hk0 : 0 < k) (h2kn : 2 * k < n - 1) (hM_hi : mNK n k ≤ A + 3 / 2 * w) (hq : 0 < q)
    (hn_q : (2 / (3 - 5 / (mConst - 4))) * (1 + 1 / q) * Real.log (1 / w) / w ^ 2 ≤ n) :
    ‖(pNK n k).eval (((A + 5 * w : ℝ) : ℂ) + (w : ℂ) * Complex.I)‖ / pNKReal n k (A + 4 * w) ≤
      w ^ (1 + 1 / q) := by
  have hm7 := mConst_gt_seven
  have hmw : mConst * w ≤ 1 - δ := by linarith [(le_div_iff₀ (by linarith)).mp hw_small]
  set B' : ℝ := A + 4 * w
  set M : ℝ := mNK n k
  have h7_4 : 3 * w ≤ (mConst - 4) * w := by nlinarith
  have h1mB' : (mConst - 4) * w ≤ 1 - B' := by dsimp [B']; linarith
  have hB'_mem : B' ∈ Set.Ioo (-1) 1 := ⟨by dsimp [B']; linarith, by linarith⟩
  have h1pB'_pos : 0 < 1 + B' := by linarith [hB'_mem.1]
  have h1mB'_pos : 0 < 1 - B' := by linarith [hB'_mem.2]
  have h1mB'2 : 0 < 1 - B' ^ 2 := by nlinarith
  have hB'2_le1 : 1 - B' ^ 2 ≤ 1 := by nlinarith [sq_nonneg B']
  obtain ⟨ha₁_pos, hb₁_pos, hlog_eq⟩ := log_ratio_pNK hk0 h2kn hw_pos hB'_mem (dw := w)
  set a₁ := ((1 + B' + w) ^ 2 + w ^ 2) / (1 + B') ^ 2
  set b₁ := ((1 - B' - w) ^ 2 + w ^ 2) / (1 - B') ^ 2
  set zB : ℂ := ((A + 5 * w : ℝ) : ℂ) + (w : ℂ) * Complex.I
  rw [show ((B' + w : ℝ) : ℂ) + (w : ℂ) * Complex.I = zB by simp [zB, B']; ring_nf] at hlog_eq
  have hM_mem := mNK_mem_Ioo hk0 (by omega : 2 * k < n)
  have hB'M : 5 / 2 * w ≤ B' - M := by dsimp [B']; linarith
  have hmid : -(B' - M) + w + 2 * B' * (B' - M) * w / (1 - B' ^ 2) ≤
      -(w / 2) * (3 - 5 / (mConst - 4)) := by
    have h1_ratio : 2 * B' / (1 - B' ^ 2) ≤ 1 / (1 - B') := by
      have hfac : 1 - B' ^ 2 = (1 + B') * (1 - B') := by ring
      rw [hfac, div_le_div_iff₀ (mul_pos h1pB'_pos h1mB'_pos) h1mB'_pos]
      nlinarith [show 0 < B' by dsimp [B']; linarith]
    have h2_ratio : w / (1 - B') ≤ 1 / (mConst - 4) := by
      rw [div_le_div_iff₀ h1mB'_pos (by linarith)]; linarith
    have hstep1 : 2 * B' * (B' - M) * w / (1 - B' ^ 2) ≤ (B' - M) / (mConst - 4) := by
      have hA_le := mul_le_mul_of_nonneg_left h1_ratio
        (mul_nonneg (by linarith : 0 ≤ B' - M) hw_pos.le)
      have hB_le := mul_le_mul_of_nonneg_left h2_ratio (by linarith : 0 ≤ B' - M)
      linarith [show (B' - M) * w * (2 * B' / (1 - B' ^ 2)) =
          2 * B' * (B' - M) * w / (1 - B' ^ 2) by ring,
        show (B' - M) * w * (1 / (1 - B')) = (B' - M) * (w / (1 - B')) by ring,
        show (B' - M) * (1 / (mConst - 4)) = (B' - M) / (mConst - 4) by ring]
    have hpos_m : 0 < 1 - 1 / (mConst - 4) := by
      have : 1 / (mConst - 4) < 1 / 3 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hstep3 := mul_le_mul_of_nonneg_right hB'M hpos_m.le
    linarith [show -(B' - M) + (B' - M) / (mConst - 4) + w =
        -((B' - M) * (1 - 1 / (mConst - 4))) + w by ring,
      show -((5 / 2 * w) * (1 - 1 / (mConst - 4))) + w =
        -(w / 2) * (3 - 5 / (mConst - 4)) by ring]
  have hS_pos : 0 < 3 - 5 / (mConst - 4) := by
    linarith [three_sub_five_div_mConst_sub_four_bounds.1]
  have hcomb : (1 + M) * Real.log a₁ + (1 - M) * Real.log b₁ ≤
      -2 * w ^ 2 * (3 - 5 / (mConst - 4)) := by
    have h_lin : (1 + M) * (a₁ - 1) + (1 - M) * (b₁ - 1) =
        4 * w / (1 - B' ^ 2) * (-(B' - M) + w + 2 * B' * (B' - M) * w / (1 - B' ^ 2)) := by
      dsimp [a₁, b₁]
      have h1 : 1 - B' ^ 2 = (1 + B') * (1 - B') := by ring
      field_simp [h1pB'_pos.ne', h1mB'_pos.ne', h1mB'2.ne']; ring
    have h3 : (1 + M) * Real.log a₁ + (1 - M) * Real.log b₁ ≤
        (1 + M) * (a₁ - 1) + (1 - M) * (b₁ - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ha₁_pos)
        (by linarith [hM_mem.1])) (mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos hb₁_pos) (by linarith [hM_mem.2]))
    have h4 : 4 * w ≤ 4 * w / (1 - B' ^ 2) :=
      (le_div_iff₀ h1mB'2).mpr (mul_le_of_le_one_right (by linarith) hB'2_le1)
    have hneg : -(w / 2) * (3 - 5 / (mConst - 4)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hS_pos.le
    calc (1 + M) * Real.log a₁ + (1 - M) * Real.log b₁
        ≤ (1 + M) * (a₁ - 1) + (1 - M) * (b₁ - 1) := h3
      _ = 4 * w / (1 - B' ^ 2) *
            (-(B' - M) + w + 2 * B' * (B' - M) * w / (1 - B' ^ 2)) := h_lin
      _ ≤ 4 * w / (1 - B' ^ 2) * (-(w / 2) * (3 - 5 / (mConst - 4))) :=
          mul_le_mul_of_nonneg_left hmid (div_nonneg (by linarith) h1mB'2.le)
      _ ≤ 4 * w * (-(w / 2) * (3 - 5 / (mConst - 4))) := mul_le_mul_of_nonpos_right h4 hneg
      _ = -2 * w ^ 2 * (3 - 5 / (mConst - 4)) := by ring
  have hn_mul : 2 / (3 - 5 / (mConst - 4)) * (1 + 1 / q) * Real.log (1 / w) ≤
      (n : ℝ) * w ^ 2 := (div_le_iff₀ (sq_pos_of_ne_zero hw_pos.ne')).mp hn_q
  have hmul_S : (1 + 1 / q) * Real.log (1 / w) ≤
      (n : ℝ) * w ^ 2 * (3 - 5 / (mConst - 4)) / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hn_mul hS_pos.le
    have h2 : 2 / (3 - 5 / (mConst - 4)) * (1 + 1 / q) * Real.log (1 / w) *
        (3 - 5 / (mConst - 4)) = 2 * ((1 + 1 / q) * Real.log (1 / w)) := by
      field_simp [hS_pos.ne']
    linarith
  have hneg_log : -(1 + 1 / q) * Real.log (1 / w) = (1 + 1 / q) * Real.log w := by
    rw [one_div w, Real.log_inv]; ring
  have hlog_le : Real.log (‖(pNK n k).eval zB‖ / pNKReal n k B') ≤
      Real.log (w ^ (1 + 1 / q)) := by
    rw [Real.log_rpow hw_pos]
    calc Real.log (‖(pNK n k).eval zB‖ / pNKReal n k B')
        = (n : ℝ) / 4 * ((1 + M) * Real.log a₁ + (1 - M) * Real.log b₁) := hlog_eq
      _ ≤ (n : ℝ) / 4 * (-2 * w ^ 2 * (3 - 5 / (mConst - 4))) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ (n : ℝ) / 4)
      _ = -((n : ℝ) * w ^ 2 * (3 - 5 / (mConst - 4)) / 2) := by ring
      _ ≤ -((1 + 1 / q) * Real.log (1 / w)) := neg_le_neg hmul_S
      _ = (1 + 1 / q) * Real.log w := by rw [← hneg_log]; ring
  have hzB_pos : 0 < ‖(pNK n k).eval zB‖ := by
    have hf : ‖(pNK n k).eval zB‖ ^ 2 = fNK n k w (B' + w) := by
      rw [norm_pNK_eval_sq_eq_fNK]; simp [zB, B']; ring_nf
    nlinarith [norm_nonneg ((pNK n k).eval zB), fNK_pos n k hw_pos.ne' (B' + w)]
  exact (Real.log_le_log_iff (div_pos hzB_pos (pNKReal_pos n k hB'_mem))
    (Real.rpow_pos_of_pos hw_pos _)).mp hlog_le

/-! ### 6. Main small-width estimates -/

private lemma smallWidth_posA_norm_ne {n k : ℕ} {K : Set ℂ} {μ : Measure ℂ}
    {θ w A : ℝ} (hK : IsCompact K) (hμ0 : 0 < μ K) (hμtop : μ K ≠ ⊤)
    (hθ : θ ∈ Set.Ioo 0 1) (hw_pos : 0 < w) (hA_pos : 0 < A) (hA5w : A + 5 * w < 1)
    (hk0 : 0 < k) (h2kn : 2 * k < n - 1) (hM_lo : A + w ≤ mNK n k)
    (hM_hi : mNK n k ≤ A + 3 / 2 * w)
    (hQstar : w / 2 * θ * (μ K).toReal ≤ (μ {z ∈ K | z.re ∈ Set.Icc (A - w) A}).toReal) :
    linfNorm K μ (pNK n k) ≠ 0 ∧ ∀ q : ℝ, 0 < q → lqNorm K μ q (pNK n k) ≠ 0 := by
  have hlinf_ne : linfNorm K μ (pNK n k) ≠ 0 :=
    smallWidth_linfNorm_ne_zero hK hμ0 hμtop hθ hw_pos hA_pos hA5w hk0 h2kn hM_lo hM_hi hQstar
  set Q : Set ℂ := {z ∈ K | z.re ∈ Set.Icc (A - 2 * w) (A + 5 * w)}
  have hQ_sub : Q ⊆ K := fun _ hz ↦ hz.1
  have hμK_pos : 0 < (μ K).toReal := ENNReal.toReal_pos hμ0.ne' hμtop
  have hθ_pos : 0 < θ := hθ.1
  refine ⟨hlinf_ne, fun q hq ↦ ?_⟩
  obtain ⟨hJ_A, _⟩ :=
    smallWidth_JQ_lower hK hμtop hθ hw_pos hA_pos hA5w hk0 h2kn hM_lo hM_hi hQstar hq
  obtain ⟨hBw_pos, hBw_le, _⟩ :=
    smallWidth_pNKReal_lower hk0 h2kn hw_pos hA_pos hA5w hM_lo hM_hi
  have hAw_pos : 0 < pNKReal n k (A - w) := lt_of_lt_of_le hBw_pos hBw_le
  have hJ_pos : 0 < ∫ z in Q, ‖(pNK n k).eval z‖ ^ q ∂μ := by
    have : 0 < pNKReal n k (A - w) ^ q * (w / 2 * θ * (μ K).toReal) := by positivity
    linarith
  have hJ_le_K : ∫ z in Q, ‖(pNK n k).eval z‖ ^ q ∂μ ≤ ∫ z in K, ‖(pNK n k).eval z‖ ^ q ∂μ :=
    setIntegral_mono_set (integrableOn_norm_rpow_of_isCompact hK hμtop hq.le (pNK n k))
      (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg _) q) hQ_sub.eventuallySubset
  rw [lqNorm_def, ne_eq, eq_comm]
  exact (Real.rpow_pos_of_pos (lt_of_lt_of_le hJ_pos hJ_le_K) _).ne

private lemma smallWidth_posA_JQ_est {n k : ℕ} {K : Set ℂ} {μ : Measure ℂ}
    {δ w A q : ℝ} (hK : IsCompact K) (hrect : ∀ z ∈ K, z.re ∈ Set.Icc (-1) 1 ∧ |z.im| ≤ w)
    (hμtop : μ K ≠ ⊤) (hw_pos : 0 < w) (hA_pos : 0 < A)
    (hden5 : (1 - δ) * (1 - 5 / mConst) ≤ 1 - (A + 5 * w))
    (hden_pos : 0 < (1 - δ) * (1 - 5 / mConst))
    (hk0 : 0 < k) (h2kn : 2 * k < n - 1)
    (hM_lo : A + w ≤ mNK n k) (hM_hi : mNK n k ≤ A + 3 / 2 * w) (hq : 0 < q)
    (hint_scaled_K : IntegrableOn (fun z : ℂ ↦ (‖(pNK n k).derivative.eval z‖ / (n : ℝ)) ^ q)
      K μ) :
    ∫ z in {z ∈ K | z.re ∈ Set.Icc (A - 2 * w) (A + 5 * w)},
        (‖(pNK n k).derivative.eval z‖ / (n : ℝ)) ^ q ∂μ ≤
      (Real.sqrt 17 / ((1 - δ) * (1 - 5 / mConst)) * w) ^ q *
        ∫ z in {z ∈ K | z.re ∈ Set.Icc (A - 2 * w) (A + 5 * w)}, ‖(pNK n k).eval z‖ ^ q ∂μ := by
  set p := pNK n k
  set den : ℝ := (1 - δ) * (1 - 5 / mConst)
  set Q : Set ℂ := {z ∈ K | z.re ∈ Set.Icc (A - 2 * w) (A + 5 * w)}
  have hQ_sub : Q ⊆ K := fun _ hz ↦ hz.1
  have hQ_meas : MeasurableSet Q :=
    (hK.isClosed.inter (isClosed_Icc.preimage Complex.continuous_re)).measurableSet
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hint_K : IntegrableOn (fun z : ℂ ↦ ‖p.eval z‖ ^ q) K μ :=
    integrableOn_norm_rpow_of_isCompact hK hμtop hq.le p
  have hrhs_eq : (Real.sqrt 17 / den * w) ^ q * ∫ z in Q, ‖p.eval z‖ ^ q ∂μ =
      ∫ z in Q, (Real.sqrt 17 / den * w) ^ q * ‖p.eval z‖ ^ q ∂μ := by
    rw [← integral_const_mul]
  rw [hrhs_eq]
  refine setIntegral_mono_on (hint_scaled_K.mono_set hQ_sub)
    ((hint_K.mono_set hQ_sub).const_mul _) hQ_meas fun z hz ↦ ?_
  have hz_pt := smallWidth_pointwise_Q hw_pos hA_pos hden5 hden_pos hk0 h2kn hM_lo hM_hi
    hz.2 (hrect z hz.1).2
  have hpow := Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hn_pos.le) hz_pt hq.le
  rwa [Real.mul_rpow (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hden_pos.le) hw_pos.le)
    (norm_nonneg _)] at hpow

private lemma smallWidth_posA_endpoint_J {n k : ℕ} {K : Set ℂ} {μ : Measure ℂ}
    {δ θ w A q : ℝ} (hK : IsCompact K) (hμtop : μ K ≠ ⊤) (hδ : δ ∈ Set.Ioo 0 1)
    (hθ : θ ∈ Set.Ioo 0 1) (hw_pos : 0 < w) (hw_small : w ≤ (1 - δ) / mConst)
    (hA_pos : 0 < A) (hA_le : A ≤ δ) (hA5w : A + 5 * w < 1)
    (hk0 : 0 < k) (h2kn : 2 * k < n - 1) (hM_lo : A + w ≤ mNK n k)
    (hM_hi : mNK n k ≤ A + 3 / 2 * w)
    (hQstar : w / 2 * θ * (μ K).toReal ≤ (μ {z ∈ K | z.re ∈ Set.Icc (A - w) A}).toReal)
    (hq : 0 < q)
    (hn_q : (2 / (3 - 5 / (mConst - 4))) * (1 + 1 / q) * Real.log (1 / w) / w ^ 2 ≤ n) :
    let JQ := ∫ z in {z ∈ K | z.re ∈ Set.Icc (A - 2 * w) (A + 5 * w)}, ‖(pNK n k).eval z‖ ^ q ∂μ
    ‖(pNK n k).eval (((A - 2 * w : ℝ) : ℂ) + (w : ℂ) * Complex.I)‖ ^ q * (μ K).toReal ≤
        (2 / θ) * w ^ q * JQ ∧
      ‖(pNK n k).eval (((A + 5 * w : ℝ) : ℂ) + (w : ℂ) * Complex.I)‖ ^ q * (μ K).toReal ≤
        (2 / θ) * w ^ q * JQ := by
  dsimp only
  set p := pNK n k
  have hθ_pos : 0 < θ := hθ.1
  obtain ⟨hJ_A, hJ_B⟩ :=
    smallWidth_JQ_lower hK hμtop hθ hw_pos hA_pos hA5w hk0 h2kn hM_lo hM_hi hQstar hq
  have hEndA := smallWidth_endpoint_left hδ hw_pos hw_small hA_pos hA_le hk0 h2kn hM_lo hq hn_q
  have hEndB := smallWidth_endpoint_right hw_pos hw_small hA_pos hA_le hk0 h2kn hM_hi hq hn_q
  have hw_rpow_q : (w ^ (1 + 1 / q)) ^ q = w ^ q * w := by
    rw [← Real.rpow_mul hw_pos.le, add_mul, one_mul, one_div_mul_cancel hq.ne',
      Real.rpow_add hw_pos, Real.rpow_one]
  obtain ⟨hBw_pos, hBw_le, _⟩ :=
    smallWidth_pNKReal_lower hk0 h2kn hw_pos hA_pos hA5w hM_lo hM_hi
  have hAw_pos : 0 < pNKReal n k (A - w) := lt_of_lt_of_le hBw_pos hBw_le
  set zA : ℂ := ((A - 2 * w : ℝ) : ℂ) + (w : ℂ) * Complex.I
  set zB : ℂ := ((A + 5 * w : ℝ) : ℂ) + (w : ℂ) * Complex.I
  set JQ : ℝ := ∫ z in {z ∈ K | z.re ∈ Set.Icc (A - 2 * w) (A + 5 * w)}, ‖p.eval z‖ ^ q ∂μ
  have hA_J : ‖p.eval zA‖ ^ q * (μ K).toReal ≤ (2 / θ) * w ^ q * JQ := by
    have hpowA := Real.rpow_le_rpow (norm_nonneg _) ((div_le_iff₀ hAw_pos).mp hEndA) hq.le
    rw [Real.mul_rpow (Real.rpow_nonneg hw_pos.le _) hAw_pos.le, hw_rpow_q] at hpowA
    calc ‖p.eval zA‖ ^ q * (μ K).toReal
        ≤ (w ^ q * w * pNKReal n k (A - w) ^ q) * (μ K).toReal :=
          mul_le_mul_of_nonneg_right hpowA ENNReal.toReal_nonneg
      _ = (2 / θ) * w ^ q * (pNKReal n k (A - w) ^ q * (w / 2 * θ * (μ K).toReal)) := by
          field_simp [hθ_pos.ne']
      _ ≤ (2 / θ) * w ^ q * JQ :=
          mul_le_mul_of_nonneg_left hJ_A (mul_nonneg (div_nonneg zero_le_two hθ_pos.le)
            (Real.rpow_nonneg hw_pos.le q))
  have hB_J : ‖p.eval zB‖ ^ q * (μ K).toReal ≤ (2 / θ) * w ^ q * JQ := by
    have hpowB := Real.rpow_le_rpow (norm_nonneg _) ((div_le_iff₀ hBw_pos).mp hEndB) hq.le
    rw [Real.mul_rpow (Real.rpow_nonneg hw_pos.le _) hBw_pos.le, hw_rpow_q] at hpowB
    calc ‖p.eval zB‖ ^ q * (μ K).toReal
        ≤ (w ^ q * w * pNKReal n k (A + 4 * w) ^ q) * (μ K).toReal :=
          mul_le_mul_of_nonneg_right hpowB ENNReal.toReal_nonneg
      _ = (2 / θ) * w ^ q * (pNKReal n k (A + 4 * w) ^ q * (w / 2 * θ * (μ K).toReal)) := by
          field_simp [hθ_pos.ne']
      _ ≤ (2 / θ) * w ^ q * JQ :=
          mul_le_mul_of_nonneg_left hJ_B (mul_nonneg (div_nonneg zero_le_two hθ_pos.le)
            (Real.rpow_nonneg hw_pos.le q))
  exact ⟨hA_J, hB_J⟩

private lemma smallWidth_posA_JKQ_est {n k : ℕ} {K : Set ℂ} {μ : Measure ℂ}
    {δ θ w A q : ℝ} (hK : IsCompact K) (hrect : ∀ z ∈ K, z.re ∈ Set.Icc (-1) 1 ∧ |z.im| ≤ w)
    (hμtop : μ K ≠ ⊤) (hδ : δ ∈ Set.Ioo 0 1) (hθ : θ ∈ Set.Ioo 0 1)
    (hw_pos : 0 < w) (hw_small : w ≤ (1 - δ) / mConst) (hA_pos : 0 < A) (hA_le : A ≤ δ)
    (hA5w : A + 5 * w < 1) (hden_pos : 0 < (1 - δ) * (1 - 5 / mConst))
    (hk0 : 0 < k) (h2kn : 2 * k < n - 1) (hn_4w : 4 / w ≤ n)
    (hM_lo : A + w ≤ mNK n k) (hM_hi : mNK n k ≤ A + 3 / 2 * w)
    (hQstar : w / 2 * θ * (μ K).toReal ≤ (μ {z ∈ K | z.re ∈ Set.Icc (A - w) A}).toReal)
    (hq : 0 < q)
    (hn_q : (2 / (3 - 5 / (mConst - 4))) * (1 + 1 / q) * Real.log (1 / w) / w ^ 2 ≤ n)
    (hint_scaled_K : IntegrableOn (fun z : ℂ ↦ (‖(pNK n k).derivative.eval z‖ / (n : ℝ)) ^ q)
      K μ) :
    ∫ z in K \ {z ∈ K | z.re ∈ Set.Icc (A - 2 * w) (A + 5 * w)},
        (‖(pNK n k).derivative.eval z‖ / (n : ℝ)) ^ q ∂μ ≤
      (2 / θ) * (Real.sqrt 17 / ((1 - δ) * (1 - 5 / mConst))) ^ q * w ^ q *
        ∫ z in {z ∈ K | z.re ∈ Set.Icc (A - 2 * w) (A + 5 * w)}, ‖(pNK n k).eval z‖ ^ q ∂μ := by
  set p := pNK n k
  set den : ℝ := (1 - δ) * (1 - 5 / mConst)
  set Q : Set ℂ := {z ∈ K | z.re ∈ Set.Icc (A - 2 * w) (A + 5 * w)}
  set KA : Set ℂ := {z ∈ K | z.re ∈ Set.Icc (-1) (A - 2 * w)}
  set KB : Set ℂ := {z ∈ K | z.re ∈ Set.Icc (A + 5 * w) 1}
  set JQ : ℝ := ∫ z in Q, ‖p.eval z‖ ^ q ∂μ
  have hθ_pos : 0 < θ := hθ.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hKA_sub : KA ⊆ K := fun _ hz ↦ hz.1
  have hKB_sub : KB ⊆ K := fun _ hz ↦ hz.1
  have hKA_meas : MeasurableSet KA :=
    (hK.isClosed.inter (isClosed_Icc.preimage Complex.continuous_re)).measurableSet
  have hKB_meas : MeasurableSet KB :=
    (hK.isClosed.inter (isClosed_Icc.preimage Complex.continuous_re)).measurableSet
  have hdisj : Disjoint KA KB := Set.disjoint_left.mpr fun _ hzA hzB ↦ by
    linarith [hzA.2.2, hzB.2.1]
  have hKQ_sub : K \ Q ⊆ KA ∪ KB := by
    intro z ⟨hzK, hzQ⟩
    have hz1 := (hrect z hzK).1
    have hnot : ¬ (A - 2 * w ≤ z.re ∧ z.re ≤ A + 5 * w) := fun h ↦ hzQ ⟨hzK, h⟩
    rcases lt_or_ge z.re (A - 2 * w) with hlt | hge
    · exact Or.inl ⟨hzK, hz1.1, hlt.le⟩
    · exact Or.inr ⟨hzK, (lt_of_not_ge fun hle ↦ hnot ⟨hge, hle⟩).le, hz1.2⟩
  set zA : ℂ := ((A - 2 * w : ℝ) : ℂ) + (w : ℂ) * Complex.I
  set zB : ℂ := ((A + 5 * w : ℝ) : ℂ) + (w : ℂ) * Complex.I
  have hKA_top : μ KA ≠ ⊤ := ((measure_mono hKA_sub).trans_lt hμtop.lt_top).ne
  have hKB_top : μ KB ≠ ⊤ := ((measure_mono hKB_sub).trans_lt hμtop.lt_top).ne
  have hJKA_est : ∫ z in KA, (‖p.derivative.eval z‖ / (n : ℝ)) ^ q ∂μ ≤
      (‖p.eval zA‖ / den) ^ q * μ.real KA := by
    rw [show (‖p.eval zA‖ / den) ^ q * μ.real KA = ∫ _ in KA, (‖p.eval zA‖ / den) ^ q ∂μ by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    refine setIntegral_mono_on (hint_scaled_K.mono_set hKA_sub) (integrableOn_const hKA_top)
      hKA_meas fun z hz ↦ Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hn_pos.le)
      (smallWidth_pointwise_KA hδ hw_pos hw_small hA_pos hA_le hk0 h2kn hn_4w hM_lo hM_hi
        hz.2 (hrect z hz.1).2) hq.le
  have hJKB_est : ∫ z in KB, (‖p.derivative.eval z‖ / (n : ℝ)) ^ q ∂μ ≤
      (‖p.eval zB‖ / den) ^ q * μ.real KB := by
    rw [show (‖p.eval zB‖ / den) ^ q * μ.real KB = ∫ _ in KB, (‖p.eval zB‖ / den) ^ q ∂μ by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    refine setIntegral_mono_on (hint_scaled_K.mono_set hKB_sub) (integrableOn_const hKB_top)
      hKB_meas fun z hz ↦ Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hn_pos.le)
      (smallWidth_pointwise_KB hδ hw_pos hw_small hA_pos hA_le hk0 h2kn hn_4w hM_lo hM_hi
        hz.2 (hrect z hz.1).2) hq.le
  obtain ⟨hA_J, hB_J⟩ := smallWidth_posA_endpoint_J hK hμtop hδ hθ hw_pos hw_small hA_pos hA_le
    hA5w hk0 h2kn hM_lo hM_hi hQstar hq hn_q
  have hμAB : μ.real KA + μ.real KB ≤ (μ K).toReal := by
    have hsum : μ KA + μ KB = μ (KA ∪ KB) := (measure_union hdisj hKB_meas).symm
    have htoReal := ENNReal.toReal_mono hμtop
      (hsum.trans_le (measure_mono (Set.union_subset hKA_sub hKB_sub)))
    rwa [ENNReal.toReal_add hKA_top hKB_top] at htoReal
  have hsub_le := setIntegral_mono_set (hint_scaled_K.mono_set (Set.union_subset hKA_sub hKB_sub))
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (div_nonneg (norm_nonneg _) hn_pos.le) q)
    hKQ_sub.eventuallySubset
  have hunion_eq := setIntegral_union hdisj hKB_meas (hint_scaled_K.mono_set hKA_sub)
    (hint_scaled_K.mono_set hKB_sub)
  set Mpow : ℝ := max (‖p.eval zA‖ ^ q) (‖p.eval zB‖ ^ q)
  have hMpow_J : Mpow * (μ K).toReal ≤ (2 / θ) * w ^ q * JQ := by
    rw [max_mul_of_nonneg _ _ ENNReal.toReal_nonneg]; exact max_le hA_J hB_J
  have hden_pow : (1 / den) ^ q ≤ (Real.sqrt 17 / den) ^ q := by
    refine Real.rpow_le_rpow (one_div_nonneg.mpr hden_pos.le) ?_ hq.le
    rw [div_le_div_iff₀ hden_pos hden_pos]
    have h17 : 1 ≤ Real.sqrt 17 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith
  have hdivA : (‖p.eval zA‖ / den) ^ q = (1 / den) ^ q * ‖p.eval zA‖ ^ q := by
    rw [div_eq_mul_inv, mul_comm, ← one_div, Real.mul_rpow (one_div_nonneg.mpr hden_pos.le)
      (norm_nonneg _)]
  have hdivB : (‖p.eval zB‖ / den) ^ q = (1 / den) ^ q * ‖p.eval zB‖ ^ q := by
    rw [div_eq_mul_inv, mul_comm, ← one_div, Real.mul_rpow (one_div_nonneg.mpr hden_pos.le)
      (norm_nonneg _)]
  calc ∫ z in K \ Q, (‖p.derivative.eval z‖ / (n : ℝ)) ^ q ∂μ
      ≤ (∫ z in KA, (‖p.derivative.eval z‖ / (n : ℝ)) ^ q ∂μ) +
          ∫ z in KB, (‖p.derivative.eval z‖ / (n : ℝ)) ^ q ∂μ := hsub_le.trans_eq hunion_eq
    _ ≤ (1 / den) ^ q * (‖p.eval zA‖ ^ q * μ.real KA + ‖p.eval zB‖ ^ q * μ.real KB) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← hdivA, ← hdivB]
        exact add_le_add hJKA_est hJKB_est
    _ ≤ (1 / den) ^ q * (Mpow * (μ.real KA + μ.real KB)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (one_div_nonneg.mpr hden_pos.le) q)
        have h1 := mul_le_mul_of_nonneg_right (le_max_left (‖p.eval zA‖ ^ q) (‖p.eval zB‖ ^ q))
          (ENNReal.toReal_nonneg : 0 ≤ μ.real KA)
        have h2 := mul_le_mul_of_nonneg_right (le_max_right (‖p.eval zA‖ ^ q) (‖p.eval zB‖ ^ q))
          (ENNReal.toReal_nonneg : 0 ≤ μ.real KB)
        exact (add_le_add h1 h2).trans_eq (by dsimp [Mpow]; simp only [Measure.real_def]; ring)
    _ ≤ (1 / den) ^ q * (Mpow * (μ K).toReal) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμAB
          (le_max_of_le_left (Real.rpow_nonneg (norm_nonneg _) q)))
          (Real.rpow_nonneg (one_div_nonneg.mpr hden_pos.le) q)
    _ ≤ (1 / den) ^ q * ((2 / θ) * w ^ q * JQ) :=
        mul_le_mul_of_nonneg_left hMpow_J (Real.rpow_nonneg (one_div_nonneg.mpr hden_pos.le) q)
    _ ≤ (Real.sqrt 17 / den) ^ q * ((2 / θ) * w ^ q * JQ) := by
        refine mul_le_mul_of_nonneg_right hden_pow ?_
        have hJQ_nn : 0 ≤ JQ :=
          MeasureTheory.integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) q
        exact mul_nonneg (mul_nonneg (div_nonneg zero_le_two hθ_pos.le)
          (Real.rpow_nonneg hw_pos.le q)) hJQ_nn
    _ = (2 / θ) * (Real.sqrt 17 / den) ^ q * w ^ q * JQ := by ring

private lemma smallWidth_posA_lq_combine {n k : ℕ} {K : Set ℂ} {μ : Measure ℂ}
    {δ θ w A q : ℝ} (hK : IsCompact K) (hw_pos : 0 < w)
    (hden_pos : 0 < (1 - δ) * (1 - 5 / mConst)) (hθ_pos : 0 < θ) (hn_pos : (0 : ℝ) < n)
    (hq : 0 < q)
    (hint_K : IntegrableOn (fun z : ℂ ↦ ‖(pNK n k).eval z‖ ^ q) K μ)
    (hint_scaled_K : IntegrableOn (fun z : ℂ ↦ (‖(pNK n k).derivative.eval z‖ / (n : ℝ)) ^ q)
      K μ)
    (hJQ_est : ∫ z in {z ∈ K | z.re ∈ Set.Icc (A - 2 * w) (A + 5 * w)},
        (‖(pNK n k).derivative.eval z‖ / (n : ℝ)) ^ q ∂μ ≤
      (Real.sqrt 17 / ((1 - δ) * (1 - 5 / mConst)) * w) ^ q *
        ∫ z in {z ∈ K | z.re ∈ Set.Icc (A - 2 * w) (A + 5 * w)}, ‖(pNK n k).eval z‖ ^ q ∂μ)
    (hJKQ_est : ∫ z in K \ {z ∈ K | z.re ∈ Set.Icc (A - 2 * w) (A + 5 * w)},
        (‖(pNK n k).derivative.eval z‖ / (n : ℝ)) ^ q ∂μ ≤
      (2 / θ) * (Real.sqrt 17 / ((1 - δ) * (1 - 5 / mConst))) ^ q * w ^ q *
        ∫ z in {z ∈ K | z.re ∈ Set.Icc (A - 2 * w) (A + 5 * w)}, ‖(pNK n k).eval z‖ ^ q ∂μ) :
    lqNorm K μ q (pNK n k).derivative ≤
      (1 + 2 / θ) ^ (1 / q) * (Real.sqrt 17 / ((1 - δ) * (1 - 5 / mConst)) * w * n) *
        lqNorm K μ q (pNK n k) := by
  set p := pNK n k
  set den : ℝ := (1 - δ) * (1 - 5 / mConst)
  set Q : Set ℂ := {z ∈ K | z.re ∈ Set.Icc (A - 2 * w) (A + 5 * w)}
  set JQ : ℝ := ∫ z in Q, ‖p.eval z‖ ^ q ∂μ
  have hQ_sub : Q ⊆ K := fun _ hz ↦ hz.1
  have hQ_meas : MeasurableSet Q :=
    (hK.isClosed.inter (isClosed_Icc.preimage Complex.continuous_re)).measurableSet
  have hsplit : ∫ z in K, (‖p.derivative.eval z‖ / (n : ℝ)) ^ q ∂μ =
      (∫ z in Q, (‖p.derivative.eval z‖ / (n : ℝ)) ^ q ∂μ) +
        ∫ z in K \ Q, (‖p.derivative.eval z‖ / (n : ℝ)) ^ q ∂μ := by
    let ν : Measure ℂ := μ.restrict K
    have h_add := (integral_add_compl hQ_meas (hint_scaled_K : Integrable _ ν)).symm
    have h1 : ∫ z in Q, (‖p.derivative.eval z‖ / (n : ℝ)) ^ q ∂ν =
        ∫ z in Q, (‖p.derivative.eval z‖ / (n : ℝ)) ^ q ∂μ := by
      rw [Measure.restrict_restrict hQ_meas, Set.inter_eq_left.mpr hQ_sub]
    have h2 : ∫ z in Qᶜ, (‖p.derivative.eval z‖ / (n : ℝ)) ^ q ∂ν =
        ∫ z in K \ Q, (‖p.derivative.eval z‖ / (n : ℝ)) ^ q ∂μ := by
      rw [Measure.restrict_restrict hQ_meas.compl, Set.inter_comm, ← Set.sdiff_eq]
    rw [← h1, ← h2]; exact h_add
  have hJQ_le_K : JQ ≤ ∫ z in K, ‖p.eval z‖ ^ q ∂μ :=
    setIntegral_mono_set hint_K (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
      hQ_sub.eventuallySubset
  have hmul_w : (Real.sqrt 17 / den * w) ^ q = (Real.sqrt 17 / den) ^ q * w ^ q :=
    Real.mul_rpow (div_nonneg (Real.sqrt_nonneg _) hden_pos.le) hw_pos.le
  have hcoef_nn : 0 ≤ (1 + 2 / θ) * (Real.sqrt 17 / den * w) ^ q :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (div_nonneg (Real.sqrt_nonneg _)
      hden_pos.le) hw_pos.le) q)
  have hJK_scaled_le : ∫ z in K, (‖p.derivative.eval z‖ / (n : ℝ)) ^ q ∂μ ≤
      (1 + 2 / θ) * (Real.sqrt 17 / den * w) ^ q * ∫ z in K, ‖p.eval z‖ ^ q ∂μ := by
    calc ∫ z in K, (‖p.derivative.eval z‖ / (n : ℝ)) ^ q ∂μ
        = (∫ z in Q, (‖p.derivative.eval z‖ / (n : ℝ)) ^ q ∂μ) +
            ∫ z in K \ Q, (‖p.derivative.eval z‖ / (n : ℝ)) ^ q ∂μ := hsplit
      _ ≤ (Real.sqrt 17 / den * w) ^ q * JQ +
            (2 / θ) * (Real.sqrt 17 / den) ^ q * w ^ q * JQ := add_le_add hJQ_est hJKQ_est
      _ = (1 + 2 / θ) * (Real.sqrt 17 / den * w) ^ q * JQ := by rw [hmul_w]; ring
      _ ≤ (1 + 2 / θ) * (Real.sqrt 17 / den * w) ^ q * ∫ z in K, ‖p.eval z‖ ^ q ∂μ :=
          mul_le_mul_of_nonneg_left hJQ_le_K hcoef_nn
  have hJK_deriv_le : ∫ z in K, ‖p.derivative.eval z‖ ^ q ∂μ ≤
      (1 + 2 / θ) * (Real.sqrt 17 / den * w * n) ^ q * ∫ z in K, ‖p.eval z‖ ^ q ∂μ := by
    have hmul_eq : ∫ z in K, ‖p.derivative.eval z‖ ^ q ∂μ =
        (n : ℝ) ^ q * ∫ z in K, (‖p.derivative.eval z‖ / (n : ℝ)) ^ q ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hK.isClosed.measurableSet fun z _ ↦ ?_
      rw [← Real.mul_rpow hn_pos.le (div_nonneg (norm_nonneg _) hn_pos.le),
        mul_div_cancel₀ _ hn_pos.ne']
    rw [hmul_eq, Real.mul_rpow (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hden_pos.le) hw_pos.le)
      hn_pos.le]
    calc (n : ℝ) ^ q * ∫ z in K, (‖p.derivative.eval z‖ / (n : ℝ)) ^ q ∂μ
        ≤ (n : ℝ) ^ q * ((1 + 2 / θ) * (Real.sqrt 17 / den * w) ^ q *
            ∫ z in K, ‖p.eval z‖ ^ q ∂μ) :=
          mul_le_mul_of_nonneg_left hJK_scaled_le (Real.rpow_nonneg hn_pos.le q)
      _ = (1 + 2 / θ) * ((Real.sqrt 17 / den * w) ^ q * (n : ℝ) ^ q) *
            ∫ z in K, ‖p.eval z‖ ^ q ∂μ := by ring
  rw [lqNorm_def, lqNorm_def]
  have hpow := Real.rpow_le_rpow
    (MeasureTheory.integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) q)
    hJK_deriv_le (one_div_nonneg.mpr hq.le)
  have hc_nn : 0 ≤ Real.sqrt 17 / den * w * n :=
    mul_nonneg (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hden_pos.le) hw_pos.le) hn_pos.le
  have hint_nn : 0 ≤ ∫ z in K, ‖p.eval z‖ ^ q ∂μ :=
    MeasureTheory.integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) q
  have h1t_nn : 0 ≤ 1 + 2 / θ := by positivity
  rw [Real.mul_rpow (mul_nonneg h1t_nn (Real.rpow_nonneg hc_nn q)) hint_nn,
    Real.mul_rpow h1t_nn (Real.rpow_nonneg hc_nn q),
    ← Real.rpow_mul hc_nn, mul_one_div_cancel hq.ne', Real.rpow_one] at hpow
  exact hpow

/-- For a fixed normalized set $K$ with $0 < A \le \delta$ and $4 / w \le n$, the single
$q$-independent polynomial $p_{n,k}$ with $k = \mathrm{smallWidthIdx}(n, A, w)$ belongs to
$\mathcal{P}_n(K)$, has non-vanishing $L^q$ and $L^\infty$ norms, and satisfies the small-width
ratio bound for every $q > 0$ meeting the degree condition. -/
theorem smallWidth_normalized_posA_fixedPoly {n : ℕ} {K : Set ℂ} {μ : Measure ℂ}
    {δ θ w A : ℝ} (hK : IsCompact K) (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K)
    (hrect : ∀ z ∈ K, z.re ∈ Set.Icc (-1) 1 ∧ |z.im| ≤ w)
    (hμ0 : 0 < μ K) (hμtop : μ K ≠ ⊤) (hδ : δ ∈ Set.Ioo 0 1) (hθ : θ ∈ Set.Ioo 0 1)
    (hw_pos : 0 < w) (hw_small : w ≤ (1 - δ) / mConst) (hA_pos : 0 < A) (hA_le : A ≤ δ)
    (hQstar : w / 2 * θ * (μ K).toReal ≤ (μ {z ∈ K | z.re ∈ Set.Icc (A - w) A}).toReal)
    (hn_4w : 4 / w ≤ n) :
    let p := pNK n (smallWidthIdx n A w)
    p ∈ polyZerosIn n K ∧
      linfNorm K μ p ≠ 0 ∧
      (∀ q : ℝ, 0 < q → lqNorm K μ q p ≠ 0) ∧
      (∀ q : ℝ, 0 < q →
        (2 / (3 - 5 / (mConst - 4))) * (1 + 1 / q) * Real.log (1 / w) / w ^ 2 ≤ n →
        lqNorm K μ q p.derivative / lqNorm K μ q p ≤
          theorem1Const (ENNReal.ofReal q) δ θ * (w / 4) * n) := by
  dsimp only
  set k := smallWidthIdx n A w
  set p := pNK n k
  have hθ_pos : 0 < θ := hθ.1
  have hδ_pos : 0 < 1 - δ := sub_pos.mpr hδ.2
  obtain ⟨_, _, _, hden5, hden_pos, _⟩ :=
    smallWidth_param_bounds hδ hw_pos hw_small hA_pos hA_le
  have hA5w : A + 5 * w < 1 := by linarith
  obtain ⟨hk0, h2kn, hM_lo, hM_hi⟩ :=
    smallWidthIdx_props hw_pos hw_small hA_pos hA_le hn_4w
  have hp_mem : p ∈ polyZerosIn n K := smallWidth_mem_polyZerosIn hneg hpos (by omega)
  obtain ⟨hlinf_ne, hq_ne⟩ := smallWidth_posA_norm_ne hK hμ0 hμtop hθ hw_pos hA_pos hA5w
    hk0 h2kn hM_lo hM_hi hQstar
  refine ⟨hp_mem, hlinf_ne, hq_ne, fun q hq hn_q ↦ ?_⟩
  set den : ℝ := (1 - δ) * (1 - 5 / mConst)
  have hnorm_ne : lqNorm K μ q p ≠ 0 := hq_ne q hq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hint_K : IntegrableOn (fun z : ℂ ↦ ‖p.eval z‖ ^ q) K μ :=
    integrableOn_norm_rpow_of_isCompact hK hμtop hq.le p
  have hint_deriv_K : IntegrableOn (fun z : ℂ ↦ ‖p.derivative.eval z‖ ^ q) K μ :=
    integrableOn_norm_rpow_of_isCompact hK hμtop hq.le p.derivative
  have hint_scaled_K : IntegrableOn (fun z : ℂ ↦ (‖p.derivative.eval z‖ / (n : ℝ)) ^ q) K μ := by
    have hsc : (fun z : ℂ ↦ (‖p.derivative.eval z‖ / (n : ℝ)) ^ q) =
        fun z : ℂ ↦ (1 / (n : ℝ)) ^ q * ‖p.derivative.eval z‖ ^ q := by
      ext z; rw [div_eq_mul_inv, mul_comm, ← one_div,
        Real.mul_rpow (one_div_nonneg.mpr hn_pos.le) (norm_nonneg _)]
    rw [hsc]; exact hint_deriv_K.const_mul _
  have hJQ_est := smallWidth_posA_JQ_est hK hrect hμtop hw_pos hA_pos hden5 hden_pos hk0 h2kn
    hM_lo hM_hi hq hint_scaled_K
  have hJKQ_est := smallWidth_posA_JKQ_est hK hrect hμtop hδ hθ hw_pos hw_small hA_pos hA_le
    hA5w hden_pos hk0 h2kn hn_4w hM_lo hM_hi hQstar hq hn_q hint_scaled_K
  have hlq_le := smallWidth_posA_lq_combine hK hw_pos hden_pos hθ_pos hn_pos hq hint_K
    hint_scaled_K hJQ_est hJKQ_est
  have hlq_pos : 0 < lqNorm K μ q p := lt_of_le_of_ne (lqNorm_nonneg K μ q p) hnorm_ne.symm
  rw [div_le_iff₀ hlq_pos, theorem1Const_ofReal hq]
  have h121 : (Real.sqrt 17 / den * w * n) * (1 + 2 / θ) ^ (1 / q) ≤
      121 / (1 - δ) * (1 + 2 / θ) ^ (1 / q) * (w / 4) * n := by
    have hcoef : 4 * Real.sqrt 17 / (1 - 5 / mConst) / (1 - δ) ≤ 121 / (1 - δ) :=
      div_le_div_of_nonneg_right four_sqrt_seventeen_div_le hδ_pos.le
    have hnn : 0 ≤ (w / 4) * n * (1 + 2 / θ) ^ (1 / q) :=
      mul_nonneg (mul_nonneg (by linarith) hn_pos.le) (Real.rpow_nonneg (by positivity) _)
    calc (Real.sqrt 17 / den * w * n) * (1 + 2 / θ) ^ (1 / q)
        = (4 * Real.sqrt 17 / (1 - 5 / mConst) / (1 - δ)) *
            ((w / 4) * n * (1 + 2 / θ) ^ (1 / q)) := by
          dsimp [den]; field_simp [hδ_pos.ne', one_sub_five_div_mConst_pos.ne']
      _ ≤ (121 / (1 - δ)) * ((w / 4) * n * (1 + 2 / θ) ^ (1 / q)) :=
          mul_le_mul_of_nonneg_right hcoef hnn
      _ = 121 / (1 - δ) * (1 + 2 / θ) ^ (1 / q) * (w / 4) * n := by ring
  calc lqNorm K μ q p.derivative
      ≤ (1 + 2 / θ) ^ (1 / q) * (Real.sqrt 17 / den * w * n) * lqNorm K μ q p := hlq_le
    _ = ((Real.sqrt 17 / den * w * n) * (1 + 2 / θ) ^ (1 / q)) * lqNorm K μ q p := by ring
    _ ≤ (121 / (1 - δ) * (1 + 2 / θ) ^ (1 / q) * (w / 4) * n) * lqNorm K μ q p :=
        mul_le_mul_of_nonneg_right h121 hlq_pos.le

private lemma sharp_implies_4w {δ w q : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hw_pos : 0 < w)
    (hw_small : w ≤ (1 - δ) / mConst) (hq : 0 < q) {n : ℕ}
    (hn : 3 / 2 * (1 + 1 / q) * Real.log (1 / w) / w ^ 2 ≤ n) : 4 / w ≤ n := by
  have hm7 := mConst_gt_seven
  have hmw : mConst * w ≤ 1 - δ := by linarith [(le_div_iff₀ (by linarith)).mp hw_small]
  have h7w : 7 * w ≤ 1 - δ := by nlinarith
  have hw_le7 : 7 * w ≤ 1 := by linarith [hδ.1]
  have hlog := one_lt_log_inv_w hδ hw_pos hw_small
  have h1q : 1 ≤ 1 + 1 / q := by linarith [one_div_pos.mpr hq]
  have h4w : 4 / w ≤ 7 / w := div_le_div_of_nonneg_right (by norm_num) hw_pos.le
  have h7w' : 7 / w ≤ 1 / w ^ 2 := by
    rw [div_le_div_iff₀ hw_pos (sq_pos_of_ne_zero hw_pos.ne')]; nlinarith
  have hw2 : 1 / w ^ 2 ≤ 3 / 2 * (1 + 1 / q) * Real.log (1 / w) / w ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg w)
  exact h4w.trans (h7w'.trans (hw2.trans hn))

private lemma top_sharp_implies_4w {δ w : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hw_pos : 0 < w)
    (hw_small : w ≤ (1 - δ) / mConst) {n : ℕ} (hn : 2 * Real.log (1 / w) / w ^ 2 ≤ n) :
    4 / w ≤ n := by
  have hm7 := mConst_gt_seven
  have hmw : mConst * w ≤ 1 - δ := by linarith [(le_div_iff₀ (by linarith)).mp hw_small]
  have h7w : 7 * w ≤ 1 - δ := by nlinarith
  have hw_le7 : 7 * w ≤ 1 := by linarith [hδ.1]
  have hlog := one_lt_log_inv_w hδ hw_pos hw_small
  have h4w : 4 / w ≤ 7 / w := div_le_div_of_nonneg_right (by norm_num) hw_pos.le
  have h7w' : 7 / w ≤ 1 / w ^ 2 := by
    rw [div_le_div_iff₀ hw_pos (sq_pos_of_ne_zero hw_pos.ne')]; nlinarith
  have hw2 : 1 / w ^ 2 ≤ 2 * Real.log (1 / w) / w ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg w)
  exact h4w.trans (h7w'.trans (hw2.trans hn))

/-- Sharp normalized small-width upper bound for $0 < A \le \delta$ under the sharpened
degree threshold ($1.5(1 + 1/q) w^{-2} \ln(1/w) \le n$ for finite $q$, and
$2 w^{-2} \ln(1/w) \le n$ for $q = \infty$). -/
theorem smallWidth_normalized_posA_sharp {n : ℕ} {q : ℝ≥0∞} {K : Set ℂ} {μ : Measure ℂ}
    {δ θ w A : ℝ} (hK : IsCompact K) (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K)
    (hrect : ∀ z ∈ K, z.re ∈ Set.Icc (-1) 1 ∧ |z.im| ≤ w)
    (hμ0 : 0 < μ K) (hμtop : μ K ≠ ⊤) (hδ : δ ∈ Set.Ioo 0 1) (hθ : θ ∈ Set.Ioo 0 1)
    (hw_pos : 0 < w) (hw_small : w ≤ (1 - δ) / mConst) (hA_pos : 0 < A) (hA_le : A ≤ δ)
    (hQstar : w / 2 * θ * (μ K).toReal ≤ (μ {z ∈ K | z.re ∈ Set.Icc (A - w) A}).toReal)
    (hq0 : q ≠ 0)
    (hn : (if q = ⊤ then 2 * Real.log (1 / w) / w ^ 2
      else 3 / 2 * (1 + q⁻¹.toReal) * Real.log (1 / w) / w ^ 2) ≤ (n : ℝ)) :
    turanErodConst n q K μ ≤ theorem1Const q δ θ * (w / 4) * n := by
  by_cases htop : q = ⊤
  · subst htop; simp only [↓reduceIte] at hn
    have hn_4w := top_sharp_implies_4w hδ hw_pos hw_small hn
    obtain ⟨hp_mem, hlinf_ne, _, hq_est⟩ :=
      smallWidth_normalized_posA_fixedPoly hK hneg hpos hrect hμ0 hμtop hδ hθ hw_pos hw_small
        hA_pos hA_le hQstar hn_4w
    have hlog_nn : 0 ≤ Real.log (1 / w) := by linarith [one_lt_log_inv_w hδ hw_pos hw_small]
    have h_ev : ∀ᶠ q₀ : ℝ in Filter.atTop,
        lqNorm K μ q₀ (pNK n (smallWidthIdx n A w)).derivative /
          lqNorm K μ q₀ (pNK n (smallWidthIdx n A w)) ≤
          theorem1Const (ENNReal.ofReal q₀) δ θ * (w / 4) * n := by
      refine Filter.eventually_atTop.mpr ⟨4, fun q₀ hq₀ ↦ ?_⟩
      have h1q : 1 + 1 / q₀ ≤ 5 / 4 := by
        linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hq₀]
      have hC : 2 / (3 - 5 / (mConst - 4)) * (1 + 1 / q₀) ≤ 2 := by
        have hlt := two_div_three_sub_bounds.2
        have hS_pos : 0 < 2 / (3 - 5 / (mConst - 4)) := by linarith [two_div_three_sub_bounds.1]
        nlinarith
      exact hq_est q₀ (by linarith) ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC hlog_nn) (sq_nonneg w)).trans hn)
    exact turanErodConst_le_of_tendsto_lq hK hμ0 hμtop hp_mem hlinf_ne h_ev
      (((tendsto_theorem1Const δ hθ.1).mul_const (w / 4)).mul_const (n : ℝ))
  · simp only [htop, ↓reduceIte] at hn
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 htop
    have hq_eq : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal htop
    have hinv_eq : q⁻¹.toReal = 1 / q.toReal := by
      conv_lhs => rw [← hq_eq]
      rw [← ENNReal.ofReal_inv_of_pos hq_pos, ENNReal.toReal_ofReal (inv_nonneg.mpr hq_pos.le),
        one_div]
    rw [hinv_eq] at hn
    have hn_4w := sharp_implies_4w hδ hw_pos hw_small hq_pos hn
    obtain ⟨hp_mem, _, hq_ne, hq_est⟩ :=
      smallWidth_normalized_posA_fixedPoly hK hneg hpos hrect hμ0 hμtop hδ hθ hw_pos hw_small
        hA_pos hA_le hQstar hn_4w
    have hlog_nn : 0 ≤ Real.log (1 / w) := by linarith [one_lt_log_inv_w hδ hw_pos hw_small]
    have hC := mul_le_mul_of_nonneg_right two_div_three_sub_bounds.2.le
      (by positivity : 0 ≤ 1 + 1 / q.toReal)
    have hn_q := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hlog_nn)
      (sq_nonneg w)).trans hn
    have hbound := hq_est q.toReal hq_pos hn_q
    rw [hq_eq] at hbound
    refine turanErodConst_le_of_mem hp_mem ?_ ?_
    · rw [lpNorm_eq_lqNorm _ _ htop]; exact hq_ne q.toReal hq_pos
    · rw [lpNorm_eq_lqNorm _ _ htop, lpNorm_eq_lqNorm _ _ htop]; exact hbound

/-- Normalized small-width upper bound for $0 < A \le \delta$ under `theorem1Threshold q 2 w ≤ n`,
covering all $0 < q \le \infty$. -/
theorem smallWidth_normalized_posA {n : ℕ} {q : ℝ≥0∞} {K : Set ℂ} {μ : Measure ℂ}
    {δ θ w A : ℝ} (hK : IsCompact K) (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K)
    (hrect : ∀ z ∈ K, z.re ∈ Set.Icc (-1) 1 ∧ |z.im| ≤ w)
    (hμ0 : 0 < μ K) (hμtop : μ K ≠ ⊤) (hδ : δ ∈ Set.Ioo 0 1) (hθ : θ ∈ Set.Ioo 0 1)
    (hw_pos : 0 < w) (hw_small : w ≤ (1 - δ) / mConst) (hA_pos : 0 < A) (hA_le : A ≤ δ)
    (hQstar : w / 2 * θ * (μ K).toReal ≤ (μ {z ∈ K | z.re ∈ Set.Icc (A - w) A}).toReal)
    (hq0 : q ≠ 0) (hn : theorem1Threshold q 2 w ≤ n) :
    turanErodConst n q K μ ≤ theorem1Const q δ θ * (w / 4) * n := by
  have hlog_nn : 0 ≤ Real.log (1 / w) := by linarith [one_lt_log_inv_w hδ hw_pos hw_small]
  have hlog_le : Real.log (1 / w) ≤ Real.log (2 / w) :=
    Real.log_le_log (one_div_pos.mpr hw_pos) (div_le_div_of_nonneg_right (by norm_num) hw_pos.le)
  refine smallWidth_normalized_posA_sharp hK hneg hpos hrect hμ0 hμtop hδ hθ hw_pos hw_small
    hA_pos hA_le hQstar hq0 ?_
  by_cases htop : q = ⊤
  · subst htop; simp only [↓reduceIte]; rw [theorem1Threshold_top] at hn
    calc 2 * Real.log (1 / w) / w ^ 2
        ≤ 8 * Real.log (2 / w) / w ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg w)
      _ = 2 * (2 ^ 2 / w ^ 2) * Real.log (2 / w) := by ring
      _ ≤ n := hn
  · simp only [htop, ↓reduceIte]; rw [theorem1Threshold_def] at hn
    have hq_nn : 0 ≤ 1 + q⁻¹.toReal := by positivity
    have h1 : 3 / 2 * (1 + q⁻¹.toReal) * Real.log (1 / w) ≤
        8 * (1 + q⁻¹.toReal) * Real.log (2 / w) := by
      nlinarith [mul_le_mul_of_nonneg_left hlog_le hq_nn]
    exact ((div_le_div_of_nonneg_right h1 (sq_nonneg w)).trans_eq (by ring)).trans hn

/-- Normalized small-width upper bound for $K \subset [-1, 1] \times [-iw, iw]$ containing $\pm 1$,
covering both $0 < A \le \delta$ and $-\delta \le A - w < 0$ (via reflection $z \mapsto -z$) and
all $0 < q \le \infty$. -/
theorem smallWidth_normalized {n : ℕ} {q : ℝ≥0∞} {K : Set ℂ} {μ : Measure ℂ} {δ θ w A : ℝ}
    (hK : IsCompact K) (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K)
    (hrect : ∀ z ∈ K, z.re ∈ Set.Icc (-1) 1 ∧ |z.im| ≤ w)
    (hμ0 : 0 < μ K) (hμtop : μ K ≠ ⊤) (hδ : δ ∈ Set.Ioo 0 1) (hθ : θ ∈ Set.Ioo 0 1)
    (hw_pos : 0 < w) (hw_small : w ≤ (1 - δ) / mConst)
    (hA_strip : (0 < A ∧ A ≤ δ ∨ -δ ≤ A - w ∧ A - w < 0) ∧
      w / 2 * θ * (μ K).toReal ≤ (μ {z ∈ K | z.re ∈ Set.Icc (A - w) A}).toReal)
    (hq0 : q ≠ 0) (hn : theorem1Threshold q 2 w ≤ n) :
    turanErodConst n q K μ ≤ theorem1Const q δ θ * (w / 4) * n := by
  rcases hA_strip.1 with ⟨hA_pos, hA_le⟩ | ⟨hA_lo, hA_hi⟩
  · exact smallWidth_normalized_posA hK hneg hpos hrect hμ0 hμtop hδ hθ hw_pos hw_small hA_pos
      hA_le hA_strip.2 hq0 hn
  · set K' : Set ℂ := affineMap (-1) 0 '' K
    set μ' : Measure ℂ := μ.map (affineMap (-1) 0)
    set A' : ℝ := w - A
    have hκ : (-1 : ℂ) ≠ 0 := by norm_num
    have hcont : Continuous (affineMap (-1) 0) := by
      rw [affineMap_def]; exact continuous_const.mul (continuous_id.sub continuous_const)
    have hK' : IsCompact K' := hK.image hcont
    have hneg' : (-1 : ℂ) ∈ K' := ⟨1, hpos, by simp⟩
    have hpos' : (1 : ℂ) ∈ K' := ⟨-1, hneg, by simp⟩
    have hrect' : ∀ z' ∈ K', z'.re ∈ Set.Icc (-1) 1 ∧ |z'.im| ≤ w := by
      rintro _ ⟨z, hz, rfl⟩
      have hzr := hrect z hz
      simp only [affineMap_apply, sub_zero, neg_one_mul, Complex.neg_re, Complex.neg_im, abs_neg]
      exact ⟨⟨by linarith [hzr.1.2], by linarith [hzr.1.1]⟩, hzr.2⟩
    have hμ'K' : μ' K' = μ K := by
      rw [Measure.map_apply hcont.measurable hK'.isClosed.measurableSet,
        (affineMap_injective hκ 0).preimage_image K]
    have hstrip_eq :
        affineMap (-1) 0 ⁻¹' {z' ∈ K' | z'.re ∈ Set.Icc (A' - w) A'} =
          {z ∈ K | z.re ∈ Set.Icc (A - w) A} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_sep_iff, Set.mem_Icc, affineMap_apply, sub_zero,
        neg_one_mul, Complex.neg_re, A']
      have hinj : -z ∈ K' ↔ z ∈ K := by
        constructor
        · rintro ⟨w', hw', hweq⟩
          simp only [affineMap_apply, sub_zero, neg_one_mul] at hweq
          exact (neg_inj.mp hweq) ▸ hw'
        · intro hz; exact ⟨z, hz, by simp⟩
      exact ⟨fun ⟨hz, h1, h2⟩ ↦ ⟨hinj.mp hz, by linarith, by linarith⟩,
        fun ⟨hz, h1, h2⟩ ↦ ⟨hinj.mpr hz, by linarith, by linarith⟩⟩
    have hstrip_meas : MeasurableSet {z' ∈ K' | z'.re ∈ Set.Icc (A' - w) A'} :=
      (hK'.isClosed.inter (isClosed_Icc.preimage Complex.continuous_re)).measurableSet
    have hμ'strip : μ' {z' ∈ K' | z'.re ∈ Set.Icc (A' - w) A'} =
        μ {z ∈ K | z.re ∈ Set.Icc (A - w) A} := by
      rw [Measure.map_apply hcont.measurable hstrip_meas, hstrip_eq]
    have hQstar' : w / 2 * θ * (μ' K').toReal ≤
        (μ' {z' ∈ K' | z'.re ∈ Set.Icc (A' - w) A'}).toReal := by
      rw [hμ'K', hμ'strip]; exact hA_strip.2
    have hbound := smallWidth_normalized_posA hK' hneg' hpos' hrect'
      (hμ'K'.symm ▸ hμ0) (hμ'K'.symm ▸ hμtop) hδ hθ hw_pos hw_small
      (by dsimp [A']; linarith) (by dsimp [A']; linarith) hQstar' hq0 hn
    have haff := turanErodConst_affineMap hκ 0 n hq0 K μ
    rw [norm_neg, norm_one, one_mul] at haff
    exact haff.le.trans hbound

end Papers.arxiv_2306_14315
