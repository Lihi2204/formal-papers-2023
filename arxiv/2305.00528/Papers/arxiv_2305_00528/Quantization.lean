module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathima Zarin Faizal, Adway Girish, Manjesh
   Kumar Hanawal, Nikhil Karamchandani, "ICQ: A Quantization Scheme for Best-Arm Identification
   Over Bit-Constrained Channels", arXiv:2305.00528 (v1), https://arxiv.org/abs/2305.00528v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00528.Algorithms
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Quantizer Guarantees and Confidence-Inflation Concentration

Formalizes the uniform midpoint quantizer bounds, recursive confidence-inflation event inclusion
(Remarks 1–2 and Lemma 2), and subgaussian concentration of empirical and quantized learner means
(Lemma 3) from `arXiv:2305.00528v1` (Sections 4 and 5 and the Appendix).

## Main declarations

* `Papers.arxiv_2305_00528.abs_icqDec_icqEnc_le_binMidpoint`,
  `Papers.arxiv_2305_00528.abs_icqDec_icqEnc_le`: global nearest-midpoint optimality and
  $(\beta - \alpha) / (2 \cdot 2^B)$ quantization error bound on $[\alpha, \beta]$.
* `Papers.arxiv_2305_00528.icq_deviation_subset_init_union_empirical`,
  `Papers.arxiv_2305_00528.icq_badEvent_arm_subset_empirical`: general confidence-inflation
  event inclusion and per-arm quantized-to-empirical bad-event reduction.
* `Papers.arxiv_2305_00528.empiricalBadEvent`, `Papers.arxiv_2305_00528.icqBadEvent`,
  `Papers.arxiv_2305_00528.measureReal_empiricalBadEvent_le`,
  `Papers.arxiv_2305_00528.measureReal_icqBadEvent_le`: agent and learner union bad events and
  their $\le \delta$ probability bounds.

## Source correspondence

* `sections/algo.tex` (`\label{fig: quant_scheme}`, `\eqref{eqn: p_less_delta}`,
  `\eqref{eqn: triangle}`, `pics/quantscheme.tex`): nearest-midpoint encoder/decoder bounds,
  triangle inequality decomposition, and empirical subgaussian union bound.
* `sections/analysis.tex` & `sections/appendix.tex` (`\label{lem: equivalence}`,
  `\eqref{eqn: U_0_defn}`): inductive reduction of learner confidence violations to empirical
  confidence violations and learner union concentration bound.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2305_00528

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u

/-! ### Uniform midpoint quantizer properties -/

/-- Every bin midpoint of the $B$-bit uniform quantizer on $[\alpha, \beta]$ lies in
$[\alpha, \beta]$ whenever $\alpha \le \beta$. -/
theorem binMidpoint_mem_Icc {B : ℕ} {α β : ℝ} (hαβ : α ≤ β) (k : Fin (2 ^ B)) :
    binMidpoint B α β k ∈ Set.Icc α β := by
  rw [binMidpoint_def]
  have hpow : (0 : ℝ) < (2 ^ B : ℝ) := by positivity
  have hw : 0 ≤ (β - α) / (2 ^ B : ℝ) := div_nonneg (sub_nonneg.mpr hαβ) hpow.le
  have hk_lt : (k.val : ℝ) + 1 ≤ (2 ^ B : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
  refine ⟨?_, ?_⟩
  · have h0 : 0 ≤ ((k.val : ℝ) + 1 / 2) * ((β - α) / (2 ^ B : ℝ)) := by positivity
    linarith
  · have hmul : ((k.val : ℝ) + 1 / 2) * ((β - α) / (2 ^ B : ℝ)) ≤
        (2 ^ B : ℝ) * ((β - α) / (2 ^ B : ℝ)) := by gcongr; linarith
    linarith [mul_div_cancel₀ (β - α) hpow.ne']

/-- For every $B$-bit codeword `s`, $\mathsf{dec}(s, B, [\alpha, \beta]) \in [\alpha, \beta]$
whenever $\alpha \le \beta$. -/
theorem icqDec_mem_Icc {B : ℕ} (s : BitWord B) {α β : ℝ} (hαβ : α ≤ β) :
    icqDec B s α β ∈ Set.Icc α β := by
  rw [icqDec_def]; exact binMidpoint_mem_Icc hαβ (bitWordToIndex B s)

/-- For every $x \in \mathbb{R}$ (including inputs outside $[\alpha, \beta]$), the decoded codeword
$\mathsf{dec}(\mathsf{enc}(x, B, [\alpha, \beta]), B, [\alpha, \beta])$ minimizes distance to $x$
among all $2^B$ bin midpoints on $[\alpha, \beta]$. -/
theorem abs_icqDec_icqEnc_le_binMidpoint (x : ℝ) (B : ℕ) {α β : ℝ} (hαβ : α ≤ β)
    (k : Fin (2 ^ B)) :
    |icqDec B (icqEnc x B α β) α β - x| ≤ |binMidpoint B α β k - x| := by
  rw [icqDec_icqEnc]
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · simp [binMidpoint_def]
  · let w : ℝ := (β - α) / (2 ^ B : ℝ)
    have hpow : (0 : ℝ) < (2 ^ B : ℝ) := by positivity
    have hw : 0 < w := div_pos (sub_pos.mpr hlt) hpow
    let u : ℝ := (x - α) / w
    have hmid : ∀ j : Fin (2 ^ B),
        |binMidpoint B α β j - x| = w * |((j.val : ℝ) + 1 / 2) - u| := fun j ↦ by
      have heq : binMidpoint B α β j - x = w * (((j.val : ℝ) + 1 / 2) - u) := by
        rw [binMidpoint_def]; linarith [mul_div_cancel₀ (x - α) hw.ne']
      rw [heq, abs_mul, abs_of_pos hw]
    rw [hmid, hmid]; refine mul_le_mul_of_nonneg_left ?_ hw.le
    rw [icqBinIndex_def]; simp only [hlt, ↓reduceIte]
    let raw : ℤ := ⌊u⌋
    let c : ℤ := min (max raw 0) ((2 ^ B : ℤ) - 1)
    have h2B_pos : (1 : ℤ) ≤ (2 ^ B : ℤ) := one_le_pow₀ (by norm_num)
    have hc_nn : 0 ≤ c := le_min (le_max_right _ _) (by omega)
    have hc_val : ((c.toNat : ℕ) : ℝ) = (c : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hc_nn
    change |(((c.toNat : ℕ) : ℝ) + 1 / 2) - u| ≤ |((k.val : ℝ) + 1 / 2) - u|
    rw [hc_val]
    have hraw_le : (raw : ℝ) ≤ u := Int.floor_le u
    have hu_lt : u < (raw : ℝ) + 1 := Int.lt_floor_add_one u
    have hk_nn : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
    have hk_lt_z : (k.val : ℤ) < (2 ^ B : ℤ) := by exact_mod_cast k.isLt
    have hk_ub : (k.val : ℝ) ≤ (2 ^ B : ℝ) - 1 := by
      exact_mod_cast (by omega : (k.val : ℤ) ≤ (2 ^ B : ℤ) - 1)
    by_cases hneg : raw < 0
    · have hc0 : c = 0 := by simp [c, max_eq_right (by omega : raw ≤ 0)]; omega
      have hraw_ub : (raw : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      rw [hc0, Int.cast_zero, zero_add, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · by_cases hhi : (2 ^ B : ℤ) ≤ raw
      · have hc_top : c = (2 ^ B : ℤ) - 1 := by
          simp [c, max_eq_left (by omega : 0 ≤ raw)]; omega
        have h2B_le : (2 ^ B : ℝ) ≤ (raw : ℝ) := by exact_mod_cast hhi
        have hc_real : (c : ℝ) = (2 ^ B : ℝ) - 1 := by rw [hc_top]; push_cast; ring
        rw [hc_real, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · have hc_eq : c = raw := by simp [c, max_eq_left (by omega : 0 ≤ raw)]; omega
        rw [hc_eq]
        have hlhs : |((raw : ℝ) + 1 / 2) - u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        rcases lt_trichotomy (k.val : ℤ) raw with hlt_k | heq_k | hgt_k
        · have hk_le : (k.val : ℝ) ≤ (raw : ℝ) - 1 := by
            exact_mod_cast Int.le_sub_one_of_lt hlt_k
          exact hlhs.trans (by rw [abs_of_nonpos (by linarith)]; linarith)
        · have hk_eq : (k.val : ℝ) = (raw : ℝ) := by exact_mod_cast heq_k
          rw [hk_eq]
        · have hk_ge : (raw : ℝ) + 1 ≤ (k.val : ℝ) := by
            exact_mod_cast Int.add_one_le_of_lt hgt_k
          exact hlhs.trans (by rw [abs_of_nonneg (by linarith)]; linarith)

/-- For every $x \in [\alpha, \beta]$, the uniform midpoint quantization error is at most
$(\beta - \alpha) / (2 \cdot 2^B)$. -/
theorem abs_icqDec_icqEnc_le {x : ℝ} (B : ℕ) {α β : ℝ} (hx : x ∈ Set.Icc α β) :
    |icqDec B (icqEnc x B α β) α β - x| ≤ (β - α) / (2 * (2 ^ B : ℝ)) := by
  have hαβ : α ≤ β := hx.1.trans hx.2
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · obtain rfl : x = α := le_antisymm hx.2 hx.1
    have hdec := icqDec_mem_Icc (icqEnc x B x x) (le_refl x)
    simp [le_antisymm hdec.2 hdec.1]
  · have hpow_pos : (0 : ℝ) < (2 ^ B : ℝ) := by positivity
    let w : ℝ := (β - α) / (2 ^ B : ℝ)
    have hw : 0 < w := div_pos (sub_pos.mpr hlt) hpow_pos
    rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · let k_last : Fin (2 ^ B) := ⟨2 ^ B - 1, Nat.sub_lt (Nat.two_pow_pos B) zero_lt_one⟩
      refine (abs_icqDec_icqEnc_le_binMidpoint x B hαβ k_last).trans ?_
      have hk_val : (k_last.val : ℝ) = (2 ^ B : ℝ) - 1 := by simp [k_last, Nat.one_le_two_pow]
      have hdiff : binMidpoint B α x k_last - x = -(w / 2) := by
        rw [binMidpoint_def, hk_val]; linarith [mul_div_cancel₀ (x - α) hpow_pos.ne']
      rw [hdiff, abs_neg, abs_of_pos (half_pos hw)]; exact le_of_eq (by dsimp [w]; ring)
    · let u : ℝ := (x - α) / w
      have hfl_nn : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr hx.1) hw.le)
      have hu_lt : u < (2 ^ B : ℝ) := by
        rw [div_lt_iff₀ hw]; linarith [mul_div_cancel₀ (β - α) hpow_pos.ne']
      have hfl_lt : ⌊u⌋ < (2 ^ B : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hu_lt)
      have hnat_lt : ⌊u⌋.toNat < 2 ^ B := by
        have h1 : (⌊u⌋.toNat : ℤ) = ⌊u⌋ := Int.toNat_of_nonneg hfl_nn
        exact_mod_cast h1.trans_lt hfl_lt
      let k₀ : Fin (2 ^ B) := ⟨⌊u⌋.toNat, hnat_lt⟩
      refine (abs_icqDec_icqEnc_le_binMidpoint x B hαβ k₀).trans ?_
      have hk₀ : (k₀.val : ℝ) = (⌊u⌋ : ℝ) := by
        dsimp [k₀]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
      have hdiff : binMidpoint B α β k₀ - x = w * (((⌊u⌋ : ℝ) + 1 / 2) - u) := by
        rw [binMidpoint_def, hk₀]; linarith [mul_div_cancel₀ (x - α) hw.ne']
      rw [hdiff, abs_mul, abs_of_pos hw]
      have habs : |((⌊u⌋ : ℝ) + 1 / 2) - u| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [Int.lt_floor_add_one u], by linarith [Int.floor_le u]⟩
      exact (mul_le_mul_of_nonneg_left habs hw.le).trans_eq (by dsimp [w]; ring)

/-- Equivalent $(1 / 2^{B + 1})$-scaled form of the uniform midpoint quantization error bound on
$[\alpha, \beta]$. -/
theorem abs_icqDec_icqEnc_le_two_pow_succ {x : ℝ} (B : ℕ) {α β : ℝ} (hx : x ∈ Set.Icc α β) :
    |icqDec B (icqEnc x B α β) α β - x| ≤ (β - α) / (2 ^ (B + 1) : ℝ) := by
  rw [pow_succ']; exact abs_icqDec_icqEnc_le B hx

/-! ### Confidence-inflation meta-lemma and per-arm bad-event reduction -/

section Inflation

variable {Ω : Type u} {K : ℕ}

/-- Triangle-inequality decomposition of the learner estimation error into quantization error and
empirical estimation error. -/
theorem abs_icqDecodedMean_sub_le (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (j : Fin K) (i : ℕ) (ω : Ω) (μ : ℝ) :
    |icqDecodedMean reward initGuess a b B σ batch δ j i ω - μ| ≤
      |icqDecodedMean reward initGuess a b B σ batch δ j i ω - empiricalMean reward batch j i ω| +
      |empiricalMean reward batch j i ω - μ| :=
  abs_sub_le _ _ _

/-- General confidence-inflation inclusion: a violation of the recursive learner confidence width
$U(i, \delta)$ at any round $i \ge 0$ forces either $|\tilde{\mu}_{j, 0} - \mu| > b - a$ or
$|\hat{\mu}_{j, k} - \mu| > U'(k, \delta)$ at some round $k \ge 1$. -/
theorem icq_deviation_subset_init_union_empirical
    (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (j : Fin K) (μ : ℝ) :
    (⋃ i : ℕ, {ω | learnerConfWidth a b B σ K batch i δ <
        |icqDecodedMean reward initGuess a b B σ batch δ j i ω - μ|}) ⊆
      {ω | b - a < |initGuess j ω - μ|} ∪
        ⋃ i ∈ Set.Ici 1, {ω | agentConfWidth σ K batch i δ <
          |empiricalMean reward batch j i ω - μ|} := by
  refine Set.iUnion_subset fun i ↦ ?_
  induction i with
  | zero =>
    intro ω hω; rw [Set.mem_ofPred_eq, learnerConfWidth_zero, icqDecodedMean_zero] at hω
    exact Or.inl hω
  | succ i ih =>
    intro ω hω; rw [Set.mem_ofPred_eq] at hω
    by_cases hprev : learnerConfWidth a b B σ K batch i δ <
        |icqDecodedMean reward initGuess a b B σ batch δ j i ω - μ|
    · exact ih hprev
    · by_cases hemp : agentConfWidth σ K batch (i + 1) δ <
          |empiricalMean reward batch j (i + 1) ω - μ|
      · exact Or.inr (Set.mem_biUnion (Nat.le_add_left 1 i) hemp)
      · exfalso
        have hprev_b := abs_le.mp (not_lt.mp hprev)
        have hemp_b := abs_le.mp (not_lt.mp hemp)
        let lo := icqQuantLower reward initGuess a b B σ batch δ j i ω
        let hi := icqQuantUpper reward initGuess a b B σ batch δ j i ω
        have hlo : lo = icqDecodedMean reward initGuess a b B σ batch δ j i ω -
            learnerConfWidth a b B σ K batch i δ - agentConfWidth σ K batch (i + 1) δ := by
          simp [lo, icqQuantLower_def]
        have nhi : hi = icqDecodedMean reward initGuess a b B σ batch δ j i ω +
            learnerConfWidth a b B σ K batch i δ + agentConfWidth σ K batch (i + 1) δ := by
          simp [hi, icqQuantUpper_def]
        have hemp_mem : empiricalMean reward batch j (i + 1) ω ∈ Set.Icc lo hi := by
          rw [hlo, nhi]
          exact ⟨by linarith [hprev_b.1, hemp_b.1], by linarith [hprev_b.2, hemp_b.2]⟩
        have hquant : |icqDecodedMean reward initGuess a b B σ batch δ j (i + 1) ω -
            empiricalMean reward batch j (i + 1) ω| ≤ (hi - lo) / (2 * (2 ^ B : ℝ)) := by
          rw [icqDecodedMean_succ, icqAgentMsg_def]; exact abs_icqDec_icqEnc_le B hemp_mem
        have hwidth : (hi - lo) / (2 * (2 ^ B : ℝ)) = (1 / (2 ^ B : ℝ)) *
            (agentConfWidth σ K batch (i + 1) δ + learnerConfWidth a b B σ K batch i δ) := by
          rw [hlo, nhi]; ring
        have htri := abs_icqDecodedMean_sub_le reward initGuess a b B σ batch δ j (i + 1) ω μ
        rw [learnerConfWidth_succ] at hω; linarith [not_lt.mp hemp]

/-- When both $\tilde{\mu}_{j, 0}$ and $\mu$ lie in $[a, b]$, the round-$0$ deviation event
$\{|\tilde{\mu}_{j, 0} - \mu| > b - a\}$ is empty. -/
theorem init_deviation_eq_empty {initGuess : Fin K → Ω → ℝ} {a b μ : ℝ} {j : Fin K}
    (hinit : ∀ ω, initGuess j ω ∈ Set.Icc a b) (hμ : μ ∈ Set.Icc a b) :
    {ω : Ω | b - a < |initGuess j ω - μ|} = ∅ := by
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, abs_le]
  exact ⟨by linarith [(hinit ω).1, hμ.2], by linarith [(hinit ω).2, hμ.1]⟩

/-- For every arm $j$ of an $[a, b]$-bounded stochastic bandit and any $[a, b]$-valued initial
guesses, the union over rounds $i \ge 1$ of learner confidence violations is contained in the union
over rounds $i \ge 1$ of empirical confidence violations. -/
theorem icq_badEvent_arm_subset_empirical [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b σ : ℝ} (M : StochasticBandit Ω P K a b σ)
    {initGuess : Fin K → Ω → ℝ} (hinit : ∀ j ω, initGuess j ω ∈ Set.Icc a b)
    (B : ℕ) (batch : ℕ → ℕ) (j : Fin K) (δ : ℝ) :
    (⋃ i ∈ Set.Ici 1, {ω | learnerConfWidth a b B σ K batch i δ <
        |icqDecodedMean M.reward initGuess a b B σ batch δ j i ω - M.armMean j|}) ⊆
      ⋃ i ∈ Set.Ici 1, {ω | agentConfWidth σ K batch i δ <
        |empiricalMean M.reward batch j i ω - M.armMean j|} := by
  intro ω hω; rcases Set.mem_iUnion₂.mp hω with ⟨i, _, hi⟩
  have hmem := icq_deviation_subset_init_union_empirical M.reward initGuess a b B σ batch δ j
    (M.armMean j) (Set.mem_iUnion.mpr ⟨i, hi⟩)
  rwa [init_deviation_eq_empty (hinit j) (M.armMean_mem_Icc j), Set.empty_union] at hmem

end Inflation

/-! ### Bad events, measurability, and subgaussian concentration -/

section Concentration

variable {Ω : Type u} {K : ℕ}

/-- Agent-side union bad event $\bigcup_{j=1}^K \bigcup_{i=1}^\infty \{|\hat{\mu}_{j, i} - \mu_j| >
U'(i, \delta)\}$. -/
def empiricalBadEvent (reward : Fin K → ℕ → Ω → ℝ) (μ : Fin K → ℝ)
    (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) : Set Ω :=
  ⋃ (j : Fin K), ⋃ i ∈ Set.Ici 1,
    {ω | agentConfWidth σ K batch i δ < |empiricalMean reward batch j i ω - μ j|}

lemma empiricalBadEvent_def (reward : Fin K → ℕ → Ω → ℝ) (μ : Fin K → ℝ)
    (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) :
    empiricalBadEvent reward μ σ batch δ = ⋃ (j : Fin K), ⋃ i ∈ Set.Ici 1,
      {ω | agentConfWidth σ K batch i δ < |empiricalMean reward batch j i ω - μ j|} := by rfl

@[simp]
lemma mem_empiricalBadEvent_iff {reward : Fin K → ℕ → Ω → ℝ} {μ : Fin K → ℝ}
    {σ : ℝ} {batch : ℕ → ℕ} {δ : ℝ} {ω : Ω} :
    ω ∈ empiricalBadEvent reward μ σ batch δ ↔ ∃ (j : Fin K), ∃ i ≥ 1,
      agentConfWidth σ K batch i δ < |empiricalMean reward batch j i ω - μ j| := by
  simp [empiricalBadEvent]

/-- Learner-side union bad event $\mathcal{E} = \bigcup_{j=1}^K \bigcup_{i=1}^\infty
\{|\tilde{\mu}_{j, i} - \mu_j| > U(i, \delta)\}$. -/
def icqBadEvent (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ) (μ : Fin K → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) : Set Ω :=
  ⋃ (j : Fin K), ⋃ i ∈ Set.Ici 1,
    {ω | learnerConfWidth a b B σ K batch i δ <
      |icqDecodedMean reward initGuess a b B σ batch δ j i ω - μ j|}

lemma icqBadEvent_def (reward : Fin K → ℕ → Ω → ℝ) (initGuess : Fin K → Ω → ℝ) (μ : Fin K → ℝ)
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) :
    icqBadEvent reward initGuess μ a b B σ batch δ = ⋃ (j : Fin K), ⋃ i ∈ Set.Ici 1,
      {ω | learnerConfWidth a b B σ K batch i δ <
        |icqDecodedMean reward initGuess a b B σ batch δ j i ω - μ j|} := by rfl

@[simp]
lemma mem_icqBadEvent_iff {reward : Fin K → ℕ → Ω → ℝ} {initGuess : Fin K → Ω → ℝ}
    {μ : Fin K → ℝ} {a b : ℝ} {B : ℕ} {σ : ℝ} {batch : ℕ → ℕ} {δ : ℝ} {ω : Ω} :
    ω ∈ icqBadEvent reward initGuess μ a b B σ batch δ ↔ ∃ (j : Fin K), ∃ i ≥ 1,
      learnerConfWidth a b B σ K batch i δ <
        |icqDecodedMean reward initGuess a b B σ batch δ j i ω - μ j| := by
  simp [icqBadEvent]

/-- Inclusion $\mathcal{E} \subseteq \bigcup_{j=1}^K \bigcup_{i=1}^\infty \{|\hat{\mu}_{j, i} -
\mu_j| > U'(i, \delta)\}$ across all arms simultaneously. -/
theorem icqBadEvent_subset_empiricalBadEvent [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b σ : ℝ} (M : StochasticBandit Ω P K a b σ)
    {initGuess : Fin K → Ω → ℝ} (hinit : ∀ j ω, initGuess j ω ∈ Set.Icc a b)
    (B : ℕ) (batch : ℕ → ℕ) (δ : ℝ) :
    icqBadEvent M.reward initGuess M.armMean a b B σ batch δ ⊆
      empiricalBadEvent M.reward M.armMean σ batch δ :=
  Set.iUnion_mono fun j ↦ icq_badEvent_arm_subset_empirical M hinit B batch j δ

/-- Joint measurability of `(x, α, β) ↦ icqBinIndex x B α β`. -/
theorem measurable_icqBinIndex (B : ℕ) :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ icqBinIndex p.1 B p.2.1 p.2.2) := by
  let clampIdx : ℤ → Fin (2 ^ B) := fun raw ↦
    let clamped : ℤ := min (max raw 0) ((2 ^ B : ℤ) - 1)
    ⟨clamped.toNat, by
      have hpos : (0 : ℤ) < (2 ^ B : ℤ) := by positivity
      have hle : clamped ≤ (2 ^ B : ℤ) - 1 := min_le_right _ _
      have hnn : 0 ≤ clamped := le_min (le_max_right _ _) (by omega)
      zify [hnn]; omega⟩
  rw [show (fun p : ℝ × ℝ × ℝ ↦ icqBinIndex p.1 B p.2.1 p.2.2) = fun p ↦
      if p.2.1 < p.2.2 then clampIdx ⌊(p.1 - p.2.1) / ((p.2.2 - p.2.1) / (2 ^ B : ℝ))⌋
      else ⟨0, Nat.two_pow_pos B⟩ from funext fun p ↦ icqBinIndex_def p.1 B p.2.1 p.2.2]
  exact Measurable.ite (measurableSet_lt measurable_snd.fst measurable_snd.snd)
    ((measurable_of_countable clampIdx).comp
      (((measurable_fst.sub measurable_snd.fst).div
        ((measurable_snd.snd.sub measurable_snd.fst).div measurable_const)).floor))
    measurable_const

/-- Joint measurability of `(x, α, β) ↦ icqEnc x B α β`. -/
theorem measurable_icqEnc (B : ℕ) :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ icqEnc p.1 B p.2.1 p.2.2) := by
  rw [show (fun p : ℝ × ℝ × ℝ ↦ icqEnc p.1 B p.2.1 p.2.2) =
      (indexToBitWord B) ∘ (fun p : ℝ × ℝ × ℝ ↦ icqBinIndex p.1 B p.2.1 p.2.2) from
    funext fun p ↦ icqEnc_def p.1 B p.2.1 p.2.2]
  exact (measurable_of_countable _).comp (measurable_icqBinIndex B)

/-- Joint measurability of `(s, α, β) ↦ icqDec B s α β`. -/
theorem measurable_icqDec (B : ℕ) :
    Measurable (fun p : BitWord B × ℝ × ℝ ↦ icqDec B p.1 p.2.1 p.2.2) := by
  rw [show (fun p : BitWord B × ℝ × ℝ ↦ icqDec B p.1 p.2.1 p.2.2) = fun p ↦
      p.2.1 + (((bitWordToIndex B p.1).val : ℝ) + 1 / 2) * ((p.2.2 - p.2.1) / (2 ^ B : ℝ)) from
    funext fun p ↦ by rw [icqDec_def, binMidpoint_def]]
  exact measurable_snd.fst.add ((((measurable_of_countable
    (fun s : BitWord B ↦ ((bitWordToIndex B s).val : ℝ))).comp measurable_fst).add
    measurable_const).mul ((measurable_snd.snd.sub measurable_snd.fst).div measurable_const))

/-- Measurability of the cumulative empirical mean $\hat{\mu}_{j, i}$. -/
theorem measurable_empiricalMean [MeasurableSpace Ω] {reward : Fin K → ℕ → Ω → ℝ} {j : Fin K}
    (hrew : ∀ k, Measurable (reward j k)) (batch : ℕ → ℕ) (i : ℕ) :
    Measurable (empiricalMean reward batch j i) := by
  rw [funext (empiricalMean_def reward batch j i)]
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ hrew k)

/-- Measurability of the recursively quantized learner mean estimate $\tilde{\mu}_{j, i}$. -/
theorem measurable_icqDecodedMean [MeasurableSpace Ω]
    {reward : Fin K → ℕ → Ω → ℝ} {initGuess : Fin K → Ω → ℝ} {j : Fin K}
    (hrew : ∀ k, Measurable (reward j k)) (hinit : Measurable (initGuess j))
    (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) (i : ℕ) :
    Measurable (icqDecodedMean reward initGuess a b B σ batch δ j i) := by
  induction i with
  | zero => simpa [funext (icqDecodedMean_zero reward initGuess a b B σ batch δ j)] using hinit
  | succ i ih =>
    rw [show icqDecodedMean reward initGuess a b B σ batch δ j (i + 1) = fun ω ↦
        icqDec B (icqEnc (empiricalMean reward batch j (i + 1) ω) B
            (icqQuantLower reward initGuess a b B σ batch δ j i ω)
            (icqQuantUpper reward initGuess a b B σ batch δ j i ω))
          (icqQuantLower reward initGuess a b B σ batch δ j i ω)
          (icqQuantUpper reward initGuess a b B σ batch δ j i ω) from
      funext fun ω ↦ by rw [icqDecodedMean_succ, icqAgentMsg_def]]
    have hlo : Measurable (icqQuantLower reward initGuess a b B σ batch δ j i) := by
      rw [show icqQuantLower reward initGuess a b B σ batch δ j i =
          (icqDecodedMean reward initGuess a b B σ batch δ j i -
            fun _ ↦ learnerConfWidth a b B σ K batch i δ) -
            fun _ ↦ agentConfWidth σ K batch (i + 1) δ by ext; simp [icqQuantLower_def]]
      exact (ih.sub measurable_const).sub measurable_const
    have nhi : Measurable (icqQuantUpper reward initGuess a b B σ batch δ j i) := by
      rw [show icqQuantUpper reward initGuess a b B σ batch δ j i =
          (icqDecodedMean reward initGuess a b B σ batch δ j i +
            fun _ ↦ learnerConfWidth a b B σ K batch i δ) +
            fun _ ↦ agentConfWidth σ K batch (i + 1) δ by ext; simp [icqQuantUpper_def]]
      exact (ih.add measurable_const).add measurable_const
    have hemp := measurable_empiricalMean hrew batch (i + 1)
    exact (measurable_icqDec B).comp
      (((measurable_icqEnc B).comp (hemp.prodMk (hlo.prodMk nhi))).prodMk (hlo.prodMk nhi))

/-- Measurability of the agent-side union bad event `empiricalBadEvent`. -/
theorem measurableSet_empiricalBadEvent [MeasurableSpace Ω] {reward : Fin K → ℕ → Ω → ℝ}
    (hrew : ∀ j k, Measurable (reward j k)) (μ : Fin K → ℝ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) :
    MeasurableSet (empiricalBadEvent reward μ σ batch δ) := by
  rw [empiricalBadEvent_def]
  refine MeasurableSet.iUnion fun j ↦ MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ ?_
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((measurable_empiricalMean (hrew j) batch i).sub
      measurable_const))

/-- Measurability of the learner-side union bad event `icqBadEvent`. -/
theorem measurableSet_icqBadEvent [MeasurableSpace Ω]
    {reward : Fin K → ℕ → Ω → ℝ} {initGuess : Fin K → Ω → ℝ}
    (hrew : ∀ j k, Measurable (reward j k)) (hinit : ∀ j, Measurable (initGuess j))
    (μ : Fin K → ℝ) (a b : ℝ) (B : ℕ) (σ : ℝ) (batch : ℕ → ℕ) (δ : ℝ) :
    MeasurableSet (icqBadEvent reward initGuess μ a b B σ batch δ) := by
  rw [icqBadEvent_def]
  refine MeasurableSet.iUnion fun j ↦ MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ ?_
  exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
    ((measurable_icqDecodedMean (hrew j) (hinit j) a b B σ batch δ i).sub measurable_const))

/-- Non-negativity of the agent confidence width $U'(i, \delta)$ whenever $\sigma \ge 0$. -/
theorem agentConfWidth_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (K : ℕ) (batch : ℕ → ℕ) (i : ℕ) (δ : ℝ) :
    0 ≤ agentConfWidth σ K batch i δ := by
  rw [agentConfWidth_def]; exact mul_nonneg hσ (Real.sqrt_nonneg _)

private lemma sum_range_inv_succ_sq_le_two (N : ℕ) :
    ∑ m ∈ Finset.range N, (1 / ((m + 1 : ℝ) ^ 2)) ≤ 2 := by
  rcases eq_zero_or_pos N with rfl | hN
  · simp
  · suffices h : ∀ k : ℕ, 1 ≤ k →
        ∑ m ∈ Finset.range k, (1 / ((m + 1 : ℝ) ^ 2)) ≤ 2 - 1 / (k : ℝ) by
      linarith [h N hN, (by positivity : 0 ≤ 1 / (N : ℝ))]
    intro k hk; induction k with
    | zero => omega
    | succ n ih =>
      rcases eq_zero_or_pos n with rfl | hn
      · norm_num
      · rw [Finset.sum_range_succ]
        have ihn := ih hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hstep : 1 / (((n : ℝ) + 1) ^ 2) ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
          rw [div_sub_div _ _ hn_pos.ne' hn1_pos.ne', one_mul, mul_one,
            (by ring : (n : ℝ) + 1 - (n : ℝ) = 1)]
          gcongr; nlinarith
        push_cast at ihn ⊢; linarith

/-- Subgaussian union concentration bound across all arms $j$ and rounds $i \ge 1$:
$\mathbb{P}\!\left(\bigcup_{j=1}^K \bigcup_{i=1}^\infty \{|\hat{\mu}_{j, i} - \mu_j| >
U'(i, \delta)\}\right) \le \delta$. -/
theorem measureReal_empiricalBadEvent_le [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b σ : ℝ}
    (M : StochasticBandit Ω P K a b σ) (hσ : 0 ≤ σ)
    {batch : ℕ → ℕ} (hb : ∀ m, 1 ≤ m → 1 ≤ batch m) {δ : ℝ} (hδ : 0 < δ) :
    P.real (empiricalBadEvent M.reward M.armMean σ batch δ) ≤ δ := by
  by_cases hδ1 : 1 ≤ δ
  · exact (measureReal_mono (Set.subset_univ _)).trans (by simp [hδ1])
  · push Not at hδ1
    rcases eq_zero_or_pos K with rfl | hK
    · have hempty : empiricalBadEvent M.reward M.armMean σ batch δ = ∅ := by ext; simp
      rw [hempty, measureReal_empty]; exact hδ.le
    · let E : Fin K → ℕ → Set Ω := fun j i ↦
        {ω | agentConfWidth σ K batch i δ < |empiricalMean M.reward batch j i ω - M.armMean j|}
      have hsingle : ∀ (j : Fin K) (m : ℕ),
          P.real (E j (m + 1)) ≤ δ / (2 * (K : ℝ) * ((m + 1 : ℝ) ^ 2)) := fun j m ↦ by
        let i := m + 1
        let n := cumPulls batch i
        have h_le_n : i ≤ n := le_cumPulls_of_pos hb i
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        let X : ℕ → Ω → ℝ := fun k ω ↦ M.reward j k ω - M.armMean j
        have hindep : iIndepFun X P := (M.iIndepFun_arm j).comp (fun _ r ↦ r - M.armMean j)
          (fun _ ↦ measurable_id.sub measurable_const)
        have hemp_diff : ∀ ω, empiricalMean M.reward batch j i ω - M.armMean j =
            (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω := fun ω ↦ by
          rw [empiricalMean_def]
          have hsum : ∑ k ∈ Finset.range n, X k ω =
              (∑ k ∈ Finset.range n, M.reward j k ω) - (n : ℝ) * M.armMean j := by
            simp [X, Finset.sum_sub_distrib]
          change (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, M.reward j k ω - M.armMean j = _
          rw [hsum]; field_simp [hn_pos.ne']
        rcases eq_or_lt_of_le hσ with rfl | hσ_pos
        · have hsub0 : ∀ k ∈ Finset.range n, HasSubgaussianMGF (X k) 0 P := fun k _ ↦ by
            simpa using M.hasSubgaussianMGF_reward j k
          have hsum0 : HasSubgaussianMGF (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) 0 P := by
            simpa using HasSubgaussianMGF.sum_of_iIndepFun hindep hsub0
          have hnull : P (E j i) = 0 := measure_mono_null (fun ω hω ↦ by
            rw [Set.mem_ofPred_eq] at hω ⊢; intro hzero
            change ∑ k ∈ Finset.range n, X k ω = 0 at hzero
            rw [hemp_diff ω, agentConfWidth_def, zero_mul, hzero, mul_zero, abs_zero] at hω
            exact lt_irrefl 0 hω) hsum0.ae_eq_zero_of_hasSubgaussianMGF_zero
          rw [Measure.real, hnull, ENNReal.toReal_zero]; positivity
        · let u := agentConfWidth σ K batch i δ
          have hlog_pos : 0 < Real.log (4 * (K : ℝ) * (n : ℝ) ^ 2 / δ) := by
            refine Real.log_pos ((one_lt_div hδ).mpr ?_)
            have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
            nlinarith
          let ε := (n : ℝ) * u
          have hε_nn : 0 ≤ ε := mul_nonneg hn_pos.le (agentConfWidth_nonneg hσ_pos.le K batch i δ)
          have hincl : E j i ⊆ {ω | ε ≤ |∑ k ∈ Finset.range n, X k ω|} := fun ω hω ↦ by
            rw [Set.mem_ofPred_eq] at hω ⊢
            rw [hemp_diff ω, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)] at hω
            exact (by simpa [hn_pos.ne'] using mul_lt_mul_of_pos_left hω hn_pos :
              (n : ℝ) * u < _).le
          let c : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
          have hsub_sum := HasSubgaussianMGF.sum_of_iIndepFun hindep
            (s := Finset.range n) (c := fun _ ↦ c) fun k _ ↦ M.hasSubgaussianMGF_reward j k
          have htail : P.real (E j i) ≤ 2 * Real.exp (-ε ^ 2 / (2 * (n : ℝ) * σ ^ 2)) := by
            have hsum_c : ((∑ _ ∈ Finset.range n, c : ℝ≥0) : ℝ) = (n : ℝ) * σ ^ 2 := by simp [c]
            have hpos_t := hsub_sum.measure_ge_le hε_nn
            have hneg_t := hsub_sum.neg.measure_ge_le hε_nn
            rw [hsum_c, ← mul_assoc] at hpos_t hneg_t
            refine (measureReal_mono hincl).trans ((TauCeti.measureReal_le_abs_le_add
              (f := fun ω ↦ ∑ k ∈ Finset.range n, X k ω)).trans ?_)
            linarith [add_le_add hpos_t (by simpa using hneg_t)]
          have hexp_eq : 2 * Real.exp (-ε ^ 2 / (2 * (n : ℝ) * σ ^ 2)) =
              δ / (2 * (K : ℝ) * (n : ℝ) ^ 2) := by
            have hsq : ε ^ 2 =
                2 * (n : ℝ) * σ ^ 2 * Real.log (4 * (K : ℝ) * (n : ℝ) ^ 2 / δ) := by
              change ((n : ℝ) * agentConfWidth σ K batch i δ) ^ 2 = _
              rw [agentConfWidth_def, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
              change (n : ℝ) ^ 2 * (σ ^ 2 * (2 * Real.log (4 * (K : ℝ) * (n : ℝ) ^ 2 / δ) /
                (n : ℝ))) = _
              field_simp [hn_pos.ne']
            have hden : 2 * (n : ℝ) * σ ^ 2 ≠ 0 := by positivity
            have hquot : -ε ^ 2 / (2 * (n : ℝ) * σ ^ 2) =
                -Real.log (4 * (K : ℝ) * (n : ℝ) ^ 2 / δ) := by rw [hsq]; field_simp [hden]
            rw [hquot, Real.exp_neg, Real.exp_log (by positivity)]
            field_simp [hδ.ne', hn_pos.ne', (Nat.cast_pos.mpr hK).ne']; ring
          have hni : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h_le_n
          refine (htail.trans_eq hexp_eq).trans ?_; push_cast at hni; gcongr
      have harm : ∀ j : Fin K, P.real (⋃ i ∈ Set.Ici 1, E j i) ≤ δ / (K : ℝ) := fun j ↦ by
        have hrewr : (⋃ i ∈ Set.Ici 1, E j i) = ⋃ m : ℕ, E j (m + 1) := by
          ext ω; simp only [Set.mem_iUnion, Set.mem_Ici]
          exact ⟨fun ⟨i, hi, hω⟩ ↦ ⟨i - 1, by rwa [Nat.sub_add_cancel hi]⟩,
            fun ⟨m, hω⟩ ↦ ⟨m + 1, Nat.le_add_left 1 m, hω⟩⟩
        rw [hrewr]
        let bTerm : ℕ → ℝ := fun m ↦ δ / (2 * (K : ℝ) * ((m + 1 : ℝ) ^ 2))
        have hP_le : P (⋃ m : ℕ, E j (m + 1)) ≤ ENNReal.ofReal (δ / (K : ℝ)) := by
          refine (measure_iUnion_le _).trans (ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_)
          refine (Finset.sum_le_sum (g := fun m ↦ ENNReal.ofReal (bTerm m)) fun m _ ↦ ?_).trans ?_
          · rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (hsingle j m)
          · rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ by dsimp [bTerm]; positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hfac : ∑ m ∈ Finset.range N, bTerm m =
                (δ / (2 * (K : ℝ))) * ∑ m ∈ Finset.range N, (1 / ((m + 1 : ℝ) ^ 2)) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by dsimp [bTerm]; field_simp
            rw [hfac]
            exact (mul_le_mul_of_nonneg_left (sum_range_inv_succ_sq_le_two N)
              (by positivity)).trans_eq (by ring)
        simpa [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ δ / (K : ℝ))] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le
      rw [empiricalBadEvent_def]
      refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun j _ ↦ harm j).trans ?_)
      simp [mul_div_cancel₀ δ (Nat.cast_pos.mpr hK).ne']

/-- Learner union concentration bound: for any $\delta > 0$, $\sigma \ge 0$, active batch schedule
$b_m \ge 1$, and $[a, b]$-valued initial guesses, $\mathbb{P}(\mathcal{E}) \le \delta$. -/
theorem measureReal_icqBadEvent_le [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b σ : ℝ}
    (M : StochasticBandit Ω P K a b σ) (hσ : 0 ≤ σ)
    {initGuess : Fin K → Ω → ℝ} (hinit : ∀ j ω, initGuess j ω ∈ Set.Icc a b)
    (B : ℕ) {batch : ℕ → ℕ} (hb : ∀ m, 1 ≤ m → 1 ≤ batch m) {δ : ℝ} (hδ : 0 < δ) :
    P.real (icqBadEvent M.reward initGuess M.armMean a b B σ batch δ) ≤ δ :=
  (measureReal_mono (icqBadEvent_subset_empiricalBadEvent M hinit B batch δ)).trans
    (measureReal_empiricalBadEvent_le M hσ hb hδ)

end Concentration

end Papers.arxiv_2305_00528
