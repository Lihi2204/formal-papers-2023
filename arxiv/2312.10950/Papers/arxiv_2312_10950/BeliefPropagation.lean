module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Yao, Waleed Abu Laban, Christian
   Häger, Alexandre Graell i Amat, Henry D. Pfister, "Belief Propagation Decoding of Quantum
   LDPC Codes with Guided Decimation", arXiv:2312.10950 (v2), https://arxiv.org/abs/2312.10950v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10950.StabilizerCodes
public import PaperLib.InformationTheory.Coding.TannerGraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import TauCeti.Analysis.SpecialFunctions.Artanh

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-!
# Belief Propagation Decoding for Bit-Flip Errors and the Steane Code Tanner Graph

This module formalizes Section 3.1 (`\label{subsec:syndrome_bp}`, Figure 1 `\label{fig:Steane}`,
and Eqs. (17)–(28)) of Yao, Abu Laban, Häger, Graell i Amat, and Pfister, *Belief Propagation
Decoding of Quantum LDPC Codes with Guided Decimation* (`arXiv:2312.10950v2`), under standard Lean
axioms on canonical `CodingTheory.TannerGraph`, `QuantumCode`, and `Real.artanh` carriers.

## Main declarations

* **Figure 1 — $[[7, 1, 3]]$ Steane Code & Tanner Graph**: `steaneH1`, `steaneH1_isCSSPair`,
  `steaneH1_rank`, `steaneLogicalX`, `steane_finrank_codespace`, `steane_minDist`,
  `steane_stabilizerMinDist`, `vnNeighbors_steaneH1_zero`, `vnNeighbors_steaneH1_one`,
  `vnNeighbors_steaneH1_two`, `card_edgeFinset_steaneH1`.
* **Channel LLR & Repaired Sum-Product BP (Eqs. 17–28)**: `channelLLR`,
  `channelLLR_pos_of_lt_half`, `tanh_half_channelLLR`, `bpInitVarToCheck`, `bpCheckToVar`,
  `bpVarToCheck`, `bpPosteriorLLR`, `bpReliability`, `bpHardDecision`, `saturateLLR`,
  `abs_saturateLLR_le`, `bpStep`, `bpStepSaturated`, `BPResult`, `bpRunFrom`, `bpRun`,
  `bpRunFrom_some_syndrome`, `bpRunFrom_itersUsed_le`, `bpRun_some_syndrome`,
  `bpRun_itersUsed_le`.
* **Star-Tree Exactness & Eq. (21) Erratum Witness**: `starCheckMatrix`,
  `bpPosteriorLLR_starCheckMatrix_eq_exact`, `bpCheckToVarLiteralEq21`,
  `eq21_literal_counterexample`.

## Source correspondence

* Section 3.1 (`main.tex:461–633`, Figure 1, Eqs. (17)–(28)): all declarations above.

## Formalization notes

* Eq. (21) (`\label{eq:check_node_update}`, `main.tex:544–551`) prints
  $(-1)^{s_{x,j}} \tanh^{-1}(\tanh \prod_{v_k \in \partial c_j \setminus v_i} m_{v_k \to c_j})$.
  The canonical sum-product update `bpCheckToVar` restores the factor $2$, the halving inside
  $\tanh$, and moves $\tanh$ inside the product; `bpPosteriorLLR_starCheckMatrix_eq_exact` proves
  exactness on star trees ($n \ge 2$), while `eq21_literal_counterexample` refutes the literal
  formula on `starCheckMatrix 3` at $p = 1/4$, $s = 0$, $i = 0$.
-/

public section
noncomputable section

open CodingTheory Finset Function Matrix PaperLib PaperLib.QuantumCode QuantumCode Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2312_10950

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
private lemma zmod2_val_one' : (1 : ZMod 2).val = 1 := rfl
private lemma zmod2_one_add_one' : (1 + 1 : ZMod 2) = 0 := rfl

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [zmod2_val_one', zmod2_one_add_one']

private lemma neg_one_pow_zmod2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℝ) ^ (∑ k ∈ s, f k).val = ∏ k ∈ s, (-1 : ℝ) ^ (f k).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, neg_one_pow_zmod2_add, ih]

/-! ### 1. The $[[7, 1, 3]]$ Steane Code and Its Tanner Graph -/

section SteaneCode

/-- The $3 \times 7$ parity-check matrix $H_1$ of the $[[7, 1, 3]]$ Steane code. -/
def steaneH1 : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  ![![1, 1, 1, 0, 1, 0, 0], ![0, 1, 1, 1, 0, 1, 0], ![0, 0, 1, 0, 1, 1, 1]]

theorem steaneH1_def :
    steaneH1 = ![![1, 1, 1, 0, 1, 0, 0], ![0, 1, 1, 1, 0, 1, 0], ![0, 0, 1, 0, 1, 1, 1]] := by rfl

/-- Self-orthogonality $H_1 H_1^T = 0$ of the Steane parity-check matrix. -/
theorem steaneH1_mul_transpose_eq_zero : steaneH1 * steaneH1ᵀ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- The pair $(H_1, H_1)$ forms a valid CSS parity-check pair for the Steane code. -/
theorem steaneH1_isCSSPair : QuantumCode.IsCSSPair steaneH1 steaneH1 :=
  QuantumCode.isCSSPair_iff.mpr steaneH1_mul_transpose_eq_zero

/-- The three rows of `steaneH1` are linearly independent over $\mathbb{F}_2$. -/
theorem linearIndependent_steaneH1_row : LinearIndependent (ZMod 2) steaneH1.row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : c 0 = 0 := by simpa [Fin.sum_univ_three, Matrix.row, steaneH1] using congr_fun hc 0
  have h3 : c 1 = 0 := by simpa [Fin.sum_univ_three, Matrix.row, steaneH1] using congr_fun hc 3
  have h6 : c 2 = 0 := by simpa [Fin.sum_univ_three, Matrix.row, steaneH1] using congr_fun hc 6
  intro i; fin_cases i
  · exact h0
  · exact h3
  · exact h6

/-- The Steane parity-check matrix `steaneH1` has $\mathbb{F}_2$-rank $3$. -/
theorem steaneH1_rank : steaneH1.rank = 3 := by
  rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_eq_span_rows,
    finrank_span_eq_card linearIndependent_steaneH1_row, Fintype.card_fin]

/-- Weight-$3$ logical-$X$ operator witness $(1, 1, 0, 1, 0, 0, 0)$ for the Steane code. -/
def steaneLogicalX : Fin 7 → ZMod 2 := ![1, 1, 0, 1, 0, 0, 0]

theorem steaneLogicalX_def : steaneLogicalX = ![1, 1, 0, 1, 0, 0, 0] := by rfl

/-- `steaneLogicalX` lies in the parity-check kernel `steaneH1.checkedBy`. -/
theorem steaneLogicalX_mem_checkedBy : steaneLogicalX ∈ steaneH1.checkedBy := by
  rw [Matrix.mem_checkedBy_iff]; ext i; fin_cases i <;> decide

/-- `steaneLogicalX` is not in the row space `steaneH1.generatedBy`. -/
theorem steaneLogicalX_notMem_generatedBy : steaneLogicalX ∉ steaneH1.generatedBy := by
  rw [Matrix.mem_generatedBy_iff]
  rintro ⟨c, hc⟩
  have h0 : c 0 = 1 := by
    simpa [steaneH1, steaneLogicalX, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      using congr_fun hc 0
  have h6 : c 2 = 0 := by
    simpa [steaneH1, steaneLogicalX, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      using congr_fun hc 6
  have h4 : c 0 + c 2 = 0 := by
    simpa [steaneH1, steaneLogicalX, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      using congr_fun hc 4
  rw [h0, h6] at h4; exact absurd h4 (by decide)

/-- The logical-$X$ witness `steaneLogicalX` has Hamming weight $3$. -/
theorem hammingNorm_steaneLogicalX : hammingNorm steaneLogicalX = 3 := by
  simp only [hammingNorm, steaneLogicalX]; decide

private lemma steaneH1_col_ne_zero (j : Fin 7) : ∃ i : Fin 3, steaneH1 i j ≠ 0 := by
  fin_cases j <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

private lemma steaneH1_col_ne (j₁ j₂ : Fin 7) (hne : j₁ ≠ j₂) :
    ∃ i : Fin 3, steaneH1 i j₁ ≠ steaneH1 i j₂ := by
  fin_cases j₁ <;> fin_cases j₂ <;> first
    | exact absurd rfl hne | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

private lemma steaneH1_three_le_hammingNorm {x : Fin 7 → ZMod 2}
    (hx : x ∈ steaneH1.checkedBy) (hx0 : x ≠ 0) : 3 ≤ hammingNorm x := by
  rw [Matrix.mem_checkedBy_iff] at hx
  by_contra hlt
  set S : Finset (Fin 7) := Finset.univ.filter fun j ↦ x j ≠ 0
  have hmul : ∀ i : Fin 3, ∑ j ∈ S, steaneH1 i j = 0 := fun i ↦ by
    have hi := congr_fun hx i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    rw [← hi]; symm; rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases zmod2_eq_zero_or_one (x j) with h | h
      · exact absurd h (Finset.mem_filter.mp hj).2
      · simp [h]
    · intro j _ hjS
      have hxj : x j = 0 := by
        by_contra hne; exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [hxj]
  have hScard_le : S.card ≤ 2 := by change hammingNorm x ≤ 2; omega
  interval_cases hSc : S.card
  · apply hx0; ext j
    have hSempty : S = ∅ := Finset.card_eq_zero.mp hSc
    by_contra hne
    have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    rw [hSempty] at hmem; exact Finset.notMem_empty j hmem
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hSc
    obtain ⟨i, hi⟩ := steaneH1_col_ne_zero j
    have h0 := hmul i; rw [hj, Finset.sum_singleton] at h0; exact hi h0
  · obtain ⟨j₁, j₂, hne, hj⟩ := Finset.card_eq_two.mp hSc
    obtain ⟨i, hi⟩ := steaneH1_col_ne j₁ j₂ hne
    have h0 := hmul i; rw [hj, Finset.sum_pair hne] at h0
    rcases zmod2_eq_zero_or_one (steaneH1 i j₁) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (steaneH1 i j₂) with h2 | h2 <;> simp_all

/-- The $[[7, 1, 3]]$ Steane CSS code encodes $k = 1$ logical qubit (codespace dimension $2$). -/
theorem steane_finrank_codespace :
    Module.finrank ℂ
      (QuantumCode.stabilizerCodespace
        (QuantumCode.cssStabilizerSubgroup steaneH1 steaneH1)) = 2 := by
  have hne : ∃ x : Fin 7 → ZMod 2, x ∈ steaneH1.checkedBy ∧ x ∉ steaneH1.generatedBy :=
    ⟨steaneLogicalX, steaneLogicalX_mem_checkedBy, steaneLogicalX_notMem_generatedBy⟩
  have h := (cssStabilizerSubgroup_finrank_and_dist steaneH1_isCSSPair hne hne).1
  rw [steaneH1_rank] at h; simpa using h

/-- The CSS minimum distance of the $[[7, 1, 3]]$ Steane code equals $3$. -/
theorem steane_minDist : QuantumCode.cssMinDist steaneH1 steaneH1 = 3 := by
  have hne : ∃ x : Fin 7 → ZMod 2, x ∈ steaneH1.checkedBy ∧ x ∉ steaneH1.generatedBy :=
    ⟨steaneLogicalX, steaneLogicalX_mem_checkedBy, steaneLogicalX_notMem_generatedBy⟩
  have hge : ∀ x : Fin 7 → ZMod 2, x ∈ steaneH1.checkedBy → x ∉ steaneH1.generatedBy →
      3 ≤ hammingNorm x := fun x hxC hxG ↦
    steaneH1_three_le_hammingNorm hxC fun h0 ↦ hxG (h0 ▸ Submodule.zero_mem _)
  have hdX : QuantumCode.cssDistX steaneH1 steaneH1 = 3 := le_antisymm
    (calc QuantumCode.cssDistX steaneH1 steaneH1 ≤ hammingNorm steaneLogicalX :=
            QuantumCode.cssDistX_le steaneLogicalX_mem_checkedBy steaneLogicalX_notMem_generatedBy
      _ = 3 := hammingNorm_steaneLogicalX)
    ((QuantumCode.le_cssDistX_iff hne).mpr hge)
  have hdZ : QuantumCode.cssDistZ steaneH1 steaneH1 = 3 := le_antisymm
    (calc QuantumCode.cssDistZ steaneH1 steaneH1 ≤ hammingNorm steaneLogicalX :=
            QuantumCode.cssDistZ_le steaneLogicalX_mem_checkedBy steaneLogicalX_notMem_generatedBy
      _ = 3 := hammingNorm_steaneLogicalX)
    ((QuantumCode.le_cssDistZ_iff hne).mpr hge)
  rw [QuantumCode.cssMinDist_def, hdX, hdZ, min_self]

/-- The stabilizer minimum distance of the $[[7, 1, 3]]$ Steane code equals $3$. -/
theorem steane_stabilizerMinDist :
    QuantumCode.stabilizerMinDist
      (QuantumCode.cssStabilizerSubgroup steaneH1 steaneH1) = 3 := by
  have hne : ∃ x : Fin 7 → ZMod 2, x ∈ steaneH1.checkedBy ∧ x ∉ steaneH1.generatedBy :=
    ⟨steaneLogicalX, steaneLogicalX_mem_checkedBy, steaneLogicalX_notMem_generatedBy⟩
  rw [(cssStabilizerSubgroup_finrank_and_dist steaneH1_isCSSPair hne hne).2, steane_minDist]

/-- Check node `0` of `steaneH1` is adjacent to variable nodes $\{0, 1, 2, 4\}$. -/
theorem vnNeighbors_steaneH1_zero :
    (TannerGraph.ofMatrix steaneH1).vnNeighbors 0 = {0, 1, 2, 4} := by
  ext i; rw [TannerGraph.mem_vnNeighbors, TannerGraph.ofMatrix_adj]; fin_cases i <;> decide

/-- Check node `1` of `steaneH1` is adjacent to variable nodes $\{1, 2, 3, 5\}$. -/
theorem vnNeighbors_steaneH1_one :
    (TannerGraph.ofMatrix steaneH1).vnNeighbors 1 = {1, 2, 3, 5} := by
  ext i; rw [TannerGraph.mem_vnNeighbors, TannerGraph.ofMatrix_adj]; fin_cases i <;> decide

/-- Check node `2` of `steaneH1` is adjacent to variable nodes $\{2, 4, 5, 6\}$. -/
theorem vnNeighbors_steaneH1_two :
    (TannerGraph.ofMatrix steaneH1).vnNeighbors 2 = {2, 4, 5, 6} := by
  ext i; rw [TannerGraph.mem_vnNeighbors, TannerGraph.ofMatrix_adj]; fin_cases i <;> decide

/-- The Steane code Tanner graph has exactly $12$ edges ($4 + 4 + 4$). -/
theorem card_edgeFinset_steaneH1 :
    (TannerGraph.ofMatrix steaneH1).edgeFinset.card = 12 := by
  rw [← TannerGraph.sum_checkDegree_eq_card_edgeFinset, Fin.sum_univ_three]
  simp only [TannerGraph.checkDegree_def, vnNeighbors_steaneH1_zero,
    vnNeighbors_steaneH1_one, vnNeighbors_steaneH1_two]
  decide

end SteaneCode

/-! ### 2. Channel LLR and Repaired Sum-Product Belief Propagation (Eqs. 17–28) -/

section SumProductBP

variable {m n : ℕ}
variable (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (sx : Fin m → ZMod 2) (μ : Fin n → ℝ)

/-- Channel log-likelihood ratio $\mu = \log\frac{1 - p}{p}$ for bit-flip probability $p$. -/
def channelLLR (p : ℝ) : ℝ := Real.log ((1 - p) / p)

theorem channelLLR_def (p : ℝ) : channelLLR p = Real.log ((1 - p) / p) := by rfl

/-- For any bit-flip probability $0 < p < 1/2$, the channel LLR is strictly positive. -/
theorem channelLLR_pos_of_lt_half {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    0 < channelLLR p :=
  Real.log_pos ((one_lt_div hp0).mpr (by linarith))

/-- At $p = 1/2$, the channel LLR vanishes. -/
theorem channelLLR_half : channelLLR (1 / 2) = 0 := by rw [channelLLR_def]; norm_num

/-- Fundamental channel LLR identity $\tanh(\mu / 2) = 1 - 2p$ for $0 < p < 1$. -/
theorem tanh_half_channelLLR {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Real.tanh (channelLLR p / 2) = 1 - 2 * p := by
  have hmem : 1 - 2 * p ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlog : Real.artanh (1 - 2 * p) = channelLLR p / 2 := by
    rw [Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hmem), channelLLR_def]
    have hfrac : (1 + (1 - 2 * p)) / (1 - (1 - 2 * p)) = (1 - p) / p := by
      field_simp [hp0.ne']; ring
    rw [hfrac]; ring
  rw [← hlog, Real.tanh_artanh hmem]

/-- Initial variable-to-check messages $m^{(0)}_{v_i \to c_j} = \mu_{v_i}$. -/
def bpInitVarToCheck : Fin n → Fin m → ℝ := fun i _ ↦ μ i

theorem bpInitVarToCheck_def : bpInitVarToCheck (m := m) μ = fun i _ ↦ μ i := by rfl

@[simp, grind =]
theorem bpInitVarToCheck_apply (i : Fin n) (j : Fin m) :
    bpInitVarToCheck μ i j = μ i := by rfl

/-- Repaired sum-product check-to-variable update:
$m_{c_j \to v_i} = (-1)^{s_{x,j}} \cdot 2\,\mathrm{artanh}\!\left(\prod_{k \in
\partial c_j \setminus \{i\}} \tanh(m_{v_k \to c_j} / 2)\right)$. -/
def bpCheckToVar (mV2C : Fin n → Fin m → ℝ) (j : Fin m) (i : Fin n) : ℝ :=
  (-1 : ℝ) ^ (sx j).val *
    (2 * Real.artanh
      (∏ k ∈ (TannerGraph.ofMatrix H1).vnNeighbors j \ {i}, Real.tanh (mV2C k j / 2)))

theorem bpCheckToVar_def (mV2C : Fin n → Fin m → ℝ) :
    bpCheckToVar H1 sx mV2C = fun j i ↦
      (-1 : ℝ) ^ (sx j).val *
        (2 * Real.artanh
          (∏ k ∈ (TannerGraph.ofMatrix H1).vnNeighbors j \ {i},
            Real.tanh (mV2C k j / 2))) := by rfl

@[simp, grind =]
theorem bpCheckToVar_apply (mV2C : Fin n → Fin m → ℝ) (j : Fin m) (i : Fin n) :
    bpCheckToVar H1 sx mV2C j i =
      (-1 : ℝ) ^ (sx j).val *
        (2 * Real.artanh
          (∏ k ∈ (TannerGraph.ofMatrix H1).vnNeighbors j \ {i},
            Real.tanh (mV2C k j / 2))) := by rfl

/-- Sum-product variable-to-check update:
$m_{v_i \to c_j} = \mu_{v_i} + \sum_{j' \in \partial v_i \setminus \{j\}} m_{c_{j'} \to v_i}$. -/
def bpVarToCheck (mC2V : Fin m → Fin n → ℝ) (i : Fin n) (j : Fin m) : ℝ :=
  μ i + ∑ j' ∈ (TannerGraph.ofMatrix H1).checkNeighbors i \ {j}, mC2V j' i

theorem bpVarToCheck_def (mC2V : Fin m → Fin n → ℝ) :
    bpVarToCheck H1 μ mC2V = fun i j ↦
      μ i + ∑ j' ∈ (TannerGraph.ofMatrix H1).checkNeighbors i \ {j}, mC2V j' i := by rfl

@[simp, grind =]
theorem bpVarToCheck_apply (mC2V : Fin m → Fin n → ℝ) (i : Fin n) (j : Fin m) :
    bpVarToCheck H1 μ mC2V i j =
      μ i + ∑ j' ∈ (TannerGraph.ofMatrix H1).checkNeighbors i \ {j}, mC2V j' i := by rfl

/-- Variable-node posterior LLR / bias:
$m_{v_i} = \mu_{v_i} + \sum_{j \in \partial v_i} m_{c_j \to v_i}$. -/
def bpPosteriorLLR (mC2V : Fin m → Fin n → ℝ) (i : Fin n) : ℝ :=
  μ i + ∑ j ∈ (TannerGraph.ofMatrix H1).checkNeighbors i, mC2V j i

theorem bpPosteriorLLR_def (mC2V : Fin m → Fin n → ℝ) :
    bpPosteriorLLR H1 μ mC2V = fun i ↦
      μ i + ∑ j ∈ (TannerGraph.ofMatrix H1).checkNeighbors i, mC2V j i := by rfl

@[simp, grind =]
theorem bpPosteriorLLR_apply (mC2V : Fin m → Fin n → ℝ) (i : Fin n) :
    bpPosteriorLLR H1 μ mC2V i =
      μ i + ∑ j ∈ (TannerGraph.ofMatrix H1).checkNeighbors i, mC2V j i := by rfl

/-- For $j \in \partial v_i$, the posterior LLR splits into extrinsic V2C message plus
$m_{c_j \to v_i}$. -/
theorem bpPosteriorLLR_eq_bpVarToCheck_add (mC2V : Fin m → Fin n → ℝ) (i : Fin n) {j : Fin m}
    (hj : j ∈ (TannerGraph.ofMatrix H1).checkNeighbors i) :
    bpPosteriorLLR H1 μ mC2V i = bpVarToCheck H1 μ mC2V i j + mC2V j i := by
  rw [bpPosteriorLLR_apply, bpVarToCheck_apply, add_assoc,
    ← Finset.erase_eq, Finset.sum_erase_add _ _ hj]

/-- Variable-node reliability $\gamma(v_i) = |m_{v_i}|$. -/
def bpReliability (post : Fin n → ℝ) (i : Fin n) : ℝ := |post i|

theorem bpReliability_def (post : Fin n → ℝ) : bpReliability post = fun i ↦ |post i| := by rfl

@[simp, grind =]
theorem bpReliability_apply (post : Fin n → ℝ) (i : Fin n) :
    bpReliability post i = |post i| := by rfl

theorem bpReliability_nonneg (post : Fin n → ℝ) (i : Fin n) :
    0 ≤ bpReliability post i := abs_nonneg (post i)

/-- Hard decision vector $\widehat{x} \in \mathbb{F}_2^n$:
$\widehat{x}_i = 0$ if $m_{v_i} > 0$, and $\widehat{x}_i = 1$ if $m_{v_i} \le 0$. -/
def bpHardDecision (post : Fin n → ℝ) : Fin n → ZMod 2 := fun i ↦ if 0 < post i then 0 else 1

theorem bpHardDecision_def (post : Fin n → ℝ) :
    bpHardDecision post = fun i ↦ if 0 < post i then 0 else 1 := by rfl

@[simp, grind =]
theorem bpHardDecision_apply (post : Fin n → ℝ) (i : Fin n) :
    bpHardDecision post i = if 0 < post i then 0 else 1 := by rfl

theorem bpHardDecision_eq_zero_iff (post : Fin n → ℝ) (i : Fin n) :
    bpHardDecision post i = 0 ↔ 0 < post i := by
  rw [bpHardDecision_apply]; split_ifs with h <;> simp [h]

theorem bpHardDecision_eq_one_iff (post : Fin n → ℝ) (i : Fin n) :
    bpHardDecision post i = 1 ↔ post i ≤ 0 := by
  rw [bpHardDecision_apply]; split_ifs with h
  · simp [not_le.mpr h]
  · simp [not_lt.mp h]

/-- Message saturation clipping to $[-K, K]$: $\max(-K, \min(K, x))$. -/
def saturateLLR (K x : ℝ) : ℝ := max (-K) (min K x)

theorem saturateLLR_def (K x : ℝ) : saturateLLR K x = max (-K) (min K x) := by rfl

@[simp, grind =]
theorem saturateLLR_apply (K x : ℝ) : saturateLLR K x = max (-K) (min K x) := by rfl

/-- Saturation bounds the absolute value by $K$ whenever $K \ge 0$. -/
theorem abs_saturateLLR_le {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : |saturateLLR K x| ≤ K :=
  abs_le.mpr ⟨le_max_left (-K) (min K x), max_le (by linarith) (min_le_left K x)⟩

/-- Saturation leaves messages inside $[-K, K]$ unchanged. -/
theorem saturateLLR_eq_self_of_abs_le {K x : ℝ} (hx : |x| ≤ K) : saturateLLR K x = x := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  rw [saturateLLR_apply, min_eq_right hhi, max_eq_right hlo]

/-- One unsaturated sum-product BP iteration returning updated V2C messages and posterior LLRs. -/
def bpStep (mV2C : Fin n → Fin m → ℝ) : (Fin n → Fin m → ℝ) × (Fin n → ℝ) :=
  let mC2V := bpCheckToVar H1 sx mV2C
  (bpVarToCheck H1 μ mC2V, bpPosteriorLLR H1 μ mC2V)

theorem bpStep_def (mV2C : Fin n → Fin m → ℝ) :
    bpStep H1 sx μ mV2C =
      (bpVarToCheck H1 μ (bpCheckToVar H1 sx mV2C),
       bpPosteriorLLR H1 μ (bpCheckToVar H1 sx mV2C)) := by rfl

@[simp, grind =]
theorem bpStep_fst (mV2C : Fin n → Fin m → ℝ) :
    (bpStep H1 sx μ mV2C).1 = bpVarToCheck H1 μ (bpCheckToVar H1 sx mV2C) := by rfl

@[simp, grind =]
theorem bpStep_snd (mV2C : Fin n → Fin m → ℝ) :
    (bpStep H1 sx μ mV2C).2 = bpPosteriorLLR H1 μ (bpCheckToVar H1 sx mV2C) := by rfl

/-- One saturated sum-product BP iteration clipping each updated V2C message to $[-K, K]$. -/
def bpStepSaturated (K : ℝ) (mV2C : Fin n → Fin m → ℝ) : (Fin n → Fin m → ℝ) × (Fin n → ℝ) :=
  let mC2V := bpCheckToVar H1 sx mV2C
  (fun i j ↦ saturateLLR K (bpVarToCheck H1 μ mC2V i j), bpPosteriorLLR H1 μ mC2V)

theorem bpStepSaturated_def (K : ℝ) (mV2C : Fin n → Fin m → ℝ) :
    bpStepSaturated H1 sx μ K mV2C =
      (fun i j ↦ saturateLLR K (bpVarToCheck H1 μ (bpCheckToVar H1 sx mV2C) i j),
       bpPosteriorLLR H1 μ (bpCheckToVar H1 sx mV2C)) := by rfl

@[simp, grind =]
theorem bpStepSaturated_fst (K : ℝ) (mV2C : Fin n → Fin m → ℝ) (i : Fin n) (j : Fin m) :
    (bpStepSaturated H1 sx μ K mV2C).1 i j =
      saturateLLR K (bpVarToCheck H1 μ (bpCheckToVar H1 sx mV2C) i j) := by rfl

@[simp, grind =]
theorem bpStepSaturated_snd (K : ℝ) (mV2C : Fin n → Fin m → ℝ) :
    (bpStepSaturated H1 sx μ K mV2C).2 = bpPosteriorLLR H1 μ (bpCheckToVar H1 sx mV2C) := by rfl

/-- Variable-to-check messages from `bpStepSaturated` lie in $[-K, K]$ whenever $K \ge 0$. -/
theorem abs_bpStepSaturated_fst_le {K : ℝ} (hK : 0 ≤ K) (mV2C : Fin n → Fin m → ℝ)
    (i : Fin n) (j : Fin m) : |(bpStepSaturated H1 sx μ K mV2C).1 i j| ≤ K :=
  abs_saturateLLR_le hK _

/-- Output state of an iterative belief propagation run on an $m \times n$ parity-check matrix. -/
structure BPResult (m n : ℕ) where
  /-- Hard-decision error estimate on syndrome convergence, or `none` on non-convergence. -/
  estimate : Option (Fin n → ZMod 2)
  /-- Final variable-to-check message table. -/
  mV2C : Fin n → Fin m → ℝ
  /-- Final variable-node posterior LLR (bias) vector. -/
  posterior : Fin n → ℝ
  /-- Number of BP iterations executed before termination. -/
  itersUsed : ℕ

/-- Runs up to `T` iterations of sum-product BP (unsaturated when `K = none`, or saturated to
$[-k, k]$ when `K = some k`) from `mV2C`, stopping early when `classicalSyndrome H1 xHat = sx`.
For `T ≥ 1`, the returned `posterior` is the final executed iteration's BP bias $m_{v_i}^{(t)}$
(rather than the raw channel prior `μ`). -/
def bpRunFrom (K : Option ℝ) : ℕ → (Fin n → Fin m → ℝ) → BPResult m n
  | 0, mV2C => ⟨none, mV2C, μ, 0⟩
  | 1, mV2C =>
    let step := match K with
      | none => bpStep H1 sx μ mV2C
      | some k => bpStepSaturated H1 sx μ k mV2C
    let xHat := bpHardDecision step.2
    if classicalSyndrome H1 xHat = sx then
      ⟨some xHat, step.1, step.2, 1⟩
    else
      ⟨none, step.1, step.2, 1⟩
  | T + 2, mV2C =>
    let step := match K with
      | none => bpStep H1 sx μ mV2C
      | some k => bpStepSaturated H1 sx μ k mV2C
    let xHat := bpHardDecision step.2
    if classicalSyndrome H1 xHat = sx then
      ⟨some xHat, step.1, step.2, 1⟩
    else
      let res := bpRunFrom K (T + 1) step.1
      ⟨res.estimate, res.mV2C, res.posterior, res.itersUsed + 1⟩

theorem bpRunFrom_zero_eq (K : Option ℝ) (mV2C : Fin n → Fin m → ℝ) :
    bpRunFrom H1 sx μ K 0 mV2C = ⟨none, mV2C, μ, 0⟩ := by rfl

@[simp]
theorem bpRunFrom_zero (K : Option ℝ) (mV2C : Fin n → Fin m → ℝ) :
    (bpRunFrom H1 sx μ K 0 mV2C).estimate = none := by rfl

theorem bpRunFrom_one (K : Option ℝ) (mV2C : Fin n → Fin m → ℝ) :
    bpRunFrom H1 sx μ K 1 mV2C =
      let step := match K with
        | none => bpStep H1 sx μ mV2C
        | some k => bpStepSaturated H1 sx μ k mV2C
      let xHat := bpHardDecision step.2
      if classicalSyndrome H1 xHat = sx then
        ⟨some xHat, step.1, step.2, 1⟩
      else
        ⟨none, step.1, step.2, 1⟩ := by rfl

/-- After a single BP iteration (`T = 1`), `bpRunFrom` always returns that iteration's computed BP
posterior bias (whether or not the hard decision matches the syndrome). -/
theorem bpRunFrom_one_posterior (K : Option ℝ) (mV2C : Fin n → Fin m → ℝ) :
    (bpRunFrom H1 sx μ K 1 mV2C).posterior =
      (match K with
        | none => bpStep H1 sx μ mV2C
        | some k => bpStepSaturated H1 sx μ k mV2C).2 := by
  rw [bpRunFrom_one]; dsimp only; split_ifs <;> rfl

theorem bpRunFrom_succ_succ (K : Option ℝ) (T : ℕ) (mV2C : Fin n → Fin m → ℝ) :
    bpRunFrom H1 sx μ K (T + 2) mV2C =
      let step := match K with
        | none => bpStep H1 sx μ mV2C
        | some k => bpStepSaturated H1 sx μ k mV2C
      let xHat := bpHardDecision step.2
      if classicalSyndrome H1 xHat = sx then
        ⟨some xHat, step.1, step.2, 1⟩
      else
        let res := bpRunFrom H1 sx μ K (T + 1) step.1
        ⟨res.estimate, res.mV2C, res.posterior, res.itersUsed + 1⟩ := by rfl

/-- Whenever the first BP iteration of a positive budget `T + 1` matches the syndrome, `bpRunFrom`
stops immediately after 1 iteration with that step's estimate, messages, and posterior. -/
theorem bpRunFrom_succ_of_syndrome (K : Option ℝ) (T : ℕ) (mV2C : Fin n → Fin m → ℝ)
    (hsyn : classicalSyndrome H1
      (bpHardDecision (match K with
        | none => bpStep H1 sx μ mV2C
        | some k => bpStepSaturated H1 sx μ k mV2C).2) = sx) :
    bpRunFrom H1 sx μ K (T + 1) mV2C =
      let step := match K with
        | none => bpStep H1 sx μ mV2C
        | some k => bpStepSaturated H1 sx μ k mV2C
      ⟨some (bpHardDecision step.2), step.1, step.2, 1⟩ := by
  cases T with
  | zero => rw [bpRunFrom_one]; dsimp only; simp only [hsyn, ↓reduceIte]
  | succ T' => rw [bpRunFrom_succ_succ]; dsimp only; simp only [hsyn, ↓reduceIte]

/-- Whenever `bpRunFrom` converges to `some xHat`, `classicalSyndrome H1 xHat = sx`. -/
theorem bpRunFrom_some_syndrome (K : Option ℝ) (T : ℕ) (mV2C : Fin n → Fin m → ℝ)
    {xHat : Fin n → ZMod 2} (h : (bpRunFrom H1 sx μ K T mV2C).estimate = some xHat) :
    classicalSyndrome H1 xHat = sx := by
  induction T generalizing mV2C with
  | zero => simp [bpRunFrom_zero] at h
  | succ T ih =>
    cases T with
    | zero =>
      rw [bpRunFrom_one] at h; dsimp only at h
      split_ifs at h with hsyn
      cases h; exact hsyn
    | succ T' =>
      rw [bpRunFrom_succ_succ] at h; dsimp only at h
      split_ifs at h with hsyn
      · cases h; exact hsyn
      · exact ih _ h

/-- Whenever `bpRunFrom` converges to `some xHat`, `xHat = bpHardDecision res.posterior`. -/
theorem bpRunFrom_some_eq_bpHardDecision (K : Option ℝ) (T : ℕ) (mV2C : Fin n → Fin m → ℝ)
    {xHat : Fin n → ZMod 2} (h : (bpRunFrom H1 sx μ K T mV2C).estimate = some xHat) :
    xHat = bpHardDecision (bpRunFrom H1 sx μ K T mV2C).posterior := by
  induction T generalizing mV2C with
  | zero => simp [bpRunFrom_zero] at h
  | succ T ih =>
    cases T with
    | zero =>
      rw [bpRunFrom_one] at h ⊢; dsimp only at h ⊢
      split_ifs at h ⊢ with hsyn
      cases h; rfl
    | succ T' =>
      rw [bpRunFrom_succ_succ] at h ⊢; dsimp only at h ⊢
      split_ifs at h ⊢ with hsyn
      · cases h; rfl
      · exact ih _ h

/-- The iteration count of `bpRunFrom` never exceeds the budget `T`. -/
theorem bpRunFrom_itersUsed_le (K : Option ℝ) (T : ℕ) (mV2C : Fin n → Fin m → ℝ) :
    (bpRunFrom H1 sx μ K T mV2C).itersUsed ≤ T := by
  induction T generalizing mV2C with
  | zero => simp [bpRunFrom_zero_eq]
  | succ T ih =>
    cases T with
    | zero => rw [bpRunFrom_one]; dsimp only; split_ifs <;> exact le_rfl
    | succ T' =>
      rw [bpRunFrom_succ_succ]; dsimp only
      split_ifs with hsyn
      · exact Nat.succ_le_succ (Nat.zero_le _)
      · exact Nat.succ_le_succ (ih _)

/-- Runs up to `T` iterations of sum-product BP from `bpInitVarToCheck μ`. -/
def bpRun (K : Option ℝ) (T : ℕ) : BPResult m n :=
  bpRunFrom H1 sx μ K T (bpInitVarToCheck μ)

theorem bpRun_def (K : Option ℝ) (T : ℕ) :
    bpRun H1 sx μ K T = bpRunFrom H1 sx μ K T (bpInitVarToCheck μ) := by rfl

/-- Syndrome soundness of `bpRun`: every converged output satisfies
`classicalSyndrome H1 xHat = sx`. -/
theorem bpRun_some_syndrome (K : Option ℝ) (T : ℕ) {xHat : Fin n → ZMod 2}
    (h : (bpRun H1 sx μ K T).estimate = some xHat) :
    classicalSyndrome H1 xHat = sx :=
  bpRunFrom_some_syndrome H1 sx μ K T (bpInitVarToCheck μ) h

/-- The iteration count of `bpRun` never exceeds the budget `T`. -/
theorem bpRun_itersUsed_le (K : Option ℝ) (T : ℕ) :
    (bpRun H1 sx μ K T).itersUsed ≤ T :=
  bpRunFrom_itersUsed_le H1 sx μ K T (bpInitVarToCheck μ)

end SumProductBP

/-! ### 3. Star-Tree Exactness Theorem and Eq. (21) Literal-Formula Counterexample -/

section StarTreeExactness

/-- Single-check parity matrix $H_{\mathrm{star}} = [1, \dots, 1] \in \mathbb{F}_2^{1 \times n}$,
whose Tanner graph is a star tree with one check node connected to all $n$ variable nodes. -/
def starCheckMatrix (n : ℕ) : Matrix (Fin 1) (Fin n) (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

theorem starCheckMatrix_def (n : ℕ) :
    starCheckMatrix n = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp, grind =]
theorem starCheckMatrix_apply (n : ℕ) (j : Fin 1) (i : Fin n) :
    starCheckMatrix n j i = 1 := by rfl

/-- In `starCheckMatrix n`, check node `0` is adjacent to all variable nodes. -/
theorem vnNeighbors_starCheckMatrix (n : ℕ) :
    (TannerGraph.ofMatrix (starCheckMatrix n)).vnNeighbors 0 = Finset.univ := by
  ext i; simp [TannerGraph.mem_vnNeighbors, TannerGraph.ofMatrix_adj]

/-- In `starCheckMatrix n`, every variable node is adjacent only to check node `0`. -/
theorem checkNeighbors_starCheckMatrix (n : ℕ) (i : Fin n) :
    (TannerGraph.ofMatrix (starCheckMatrix n)).checkNeighbors i = {0} := by
  ext j; fin_cases j; simp [TannerGraph.mem_checkNeighbors, TannerGraph.ofMatrix_adj]

/-- The single syndrome bit of `starCheckMatrix n` is the mod-2 sum of all coordinates. -/
theorem classicalSyndrome_starCheckMatrix_zero {n : ℕ} (x : Fin n → ZMod 2) :
    classicalSyndrome (starCheckMatrix n) x 0 = ∑ k : Fin n, x k := by
  simp [classicalSyndrome_apply, dotProduct]

private lemma sum_zmod2_bitFlip (p : ℝ) :
    ∑ b : ZMod 2, (if b = 1 then p else 1 - p) = 1 := by
  rw [(by decide : (Finset.univ : Finset (ZMod 2)) = {0, 1}),
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp

private lemma sum_zmod2_signed_bitFlip (p : ℝ) :
    ∑ b : ZMod 2, (-1 : ℝ) ^ b.val * (if b = 1 then p else 1 - p) = 1 - 2 * p := by
  rw [(by decide : (Finset.univ : Finset (ZMod 2)) = {0, 1}),
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp [zmod2_val_one']; ring

private lemma bitFlip_parity_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (c : ZMod 2) :
    ∑ y ∈ Finset.univ.filter (fun y : ι → ZMod 2 ↦ ∑ k : ι, y k = c),
        ∏ k : ι, (if y k = 1 then p else 1 - p) =
      (1 + (-1 : ℝ) ^ c.val * (1 - 2 * p) ^ Fintype.card ι) / 2 := by
  let w : (ι → ZMod 2) → ℝ := fun y ↦ ∏ k : ι, (if y k = 1 then p else 1 - p)
  have htot : ∑ y : ι → ZMod 2, w y = 1 := by
    calc ∑ y : ι → ZMod 2, w y
        = ∏ _k : ι, ∑ b : ZMod 2, (if b = 1 then p else 1 - p) :=
          (Fintype.prod_sum (fun (_ : ι) (b : ZMod 2) ↦ if b = 1 then p else 1 - p)).symm
      _ = 1 := by simp [sum_zmod2_bitFlip]
  have hsgn : ∑ y : ι → ZMod 2, (-1 : ℝ) ^ (∑ k : ι, y k).val * w y =
      (1 - 2 * p) ^ Fintype.card ι := by
    calc ∑ y : ι → ZMod 2, (-1 : ℝ) ^ (∑ k : ι, y k).val * w y
        = ∑ y : ι → ZMod 2, ∏ k : ι,
            ((-1 : ℝ) ^ (y k).val * (if y k = 1 then p else 1 - p)) :=
          Finset.sum_congr rfl fun y _ ↦ by rw [neg_one_pow_zmod2_sum, ← Finset.prod_mul_distrib]
      _ = ∏ _k : ι, ∑ b : ZMod 2, ((-1 : ℝ) ^ b.val * (if b = 1 then p else 1 - p)) :=
          (Fintype.prod_sum (fun (_ : ι) (b : ZMod 2) ↦
            (-1 : ℝ) ^ b.val * (if b = 1 then p else 1 - p))).symm
      _ = (1 - 2 * p) ^ Fintype.card ι := by
          simp only [sum_zmod2_signed_bitFlip, Finset.prod_const, Finset.card_univ]
  let E0 := Finset.univ.filter (fun y : ι → ZMod 2 ↦ ∑ k : ι, y k = 0)
  let E1 := Finset.univ.filter (fun y : ι → ZMod 2 ↦ ∑ k : ι, y k = 1)
  have hdisj : Disjoint E0 E1 := Finset.disjoint_filter.mpr fun y _ h0 h1 ↦
    absurd (h0.symm.trans h1) (by decide)
  have hunion : E0 ∪ E1 = Finset.univ := by
    ext y; simp only [E0, E1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact zmod2_eq_zero_or_one _
  have hsum01 : ∑ y ∈ E0, w y + ∑ y ∈ E1, w y = 1 := by
    rw [← Finset.sum_union hdisj, hunion, htot]
  have hdiff01 : ∑ y ∈ E0, w y - ∑ y ∈ E1, w y = (1 - 2 * p) ^ Fintype.card ι := by
    rw [← hsgn, ← hunion, Finset.sum_union hdisj]
    have hs0 : ∑ y ∈ E0, (-1 : ℝ) ^ (∑ k : ι, y k).val * w y = ∑ y ∈ E0, w y :=
      Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2, zmod2_val_zero]; simp
    have hs1 : ∑ y ∈ E1, (-1 : ℝ) ^ (∑ k : ι, y k).val * w y = -(∑ y ∈ E1, w y) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y hy ↦ by
        rw [(Finset.mem_filter.mp hy).2, zmod2_val_one']; simp
    rw [hs0, hs1]; ring
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp only [zmod2_val_zero, pow_zero, one_mul]; change ∑ y ∈ E0, w y = _; linarith
  · simp only [zmod2_val_one', pow_one]; change ∑ y ∈ E1, w y = _; linarith

private lemma starCheckMatrix_slice_sum {n : ℕ} (p : ℝ) (s b : ZMod 2) (i : Fin n) :
    ∑ x ∈ Finset.univ.filter
        (fun x : Fin n → ZMod 2 ↦ classicalSyndrome (starCheckMatrix n) x 0 = s ∧ x i = b),
        ∏ k : Fin n, (if x k = 1 then p else 1 - p) =
      (if b = 1 then p else 1 - p) *
        ((1 + (-1 : ℝ) ^ (s + b).val * (1 - 2 * p) ^ (n - 1)) / 2) := by
  let rest := {k : Fin n // k ≠ i}
  have hcard : Fintype.card rest = n - 1 := by simp [rest, Fintype.card_subtype_compl]
  rw [← hcard, ← bitFlip_parity_sum (ι := rest) p (s + b), Finset.mul_sum]
  have hsum_sub : ∀ f : Fin n → ZMod 2, ∑ k ∈ Finset.univ.erase i, f k = ∑ k : rest, f k.1 :=
    fun f ↦ Finset.sum_subtype (Finset.univ.erase i) (p := fun k ↦ k ≠ i) (fun k ↦ by simp) f
  have hprod_sub : ∀ f : Fin n → ℝ, ∏ k ∈ Finset.univ.erase i, f k = ∏ k : rest, f k.1 :=
    fun f ↦ Finset.prod_subtype (Finset.univ.erase i) (p := fun k ↦ k ≠ i) (fun k ↦ by simp) f
  refine Finset.sum_bij (fun x _ ↦ fun k : rest ↦ x k.1)
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨_, hsyn, hxi⟩ := Finset.mem_filter.mp hx
    rw [classicalSyndrome_starCheckMatrix_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      hxi, hsum_sub] at hsyn
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one (∑ k : rest, x k.1) with h | h <;> rw [h] at hsyn ⊢ <;>
      cases hsyn <;> decide
  · obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hx₂
    ext k; by_cases hk : k = i
    · rw [hk, h1, h2]
    · exact congr_fun hEq ⟨k, hk⟩
  · obtain ⟨_, hySum⟩ := Finset.mem_filter.mp hy
    let x : Fin n → ZMod 2 := fun k ↦ if hk : k = i then b else y ⟨k, hk⟩
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp [x]⟩,
      funext fun k ↦ by simp [x, k.2]⟩
    rw [classicalSyndrome_starCheckMatrix_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      hsum_sub]
    have hrest : ∑ k : rest, x k.1 = ∑ k : rest, y k :=
      Finset.sum_congr rfl fun k _ ↦ by simp [x, k.2]
    rw [hrest, hySum]; simp only [x, dite_true]
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one s with rfl | rfl <;> decide
  · obtain ⟨_, _, hxi⟩ := Finset.mem_filter.mp hx
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hxi, hprod_sub]

/-- Star-tree exactness of repaired sum-product BP: for any $n \ge 2$, bit-flip probability
$0 < p < 1$, syndrome bit $s \in \mathbb{F}_2$, and coordinate $i \in \mathrm{Fin}\,n$, one
iteration of `bpCheckToVar` followed by `bpPosteriorLLR` from uniform channel LLRs
$\mu_k = \log\frac{1-p}{p}$ yields the exact bit-flip posterior LLR. -/
theorem bpPosteriorLLR_starCheckMatrix_eq_exact {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (s : ZMod 2) (i : Fin n) :
    let H := starCheckMatrix n
    let sx : Fin 1 → ZMod 2 := fun _ ↦ s
    let μ : Fin n → ℝ := fun _ ↦ channelLLR p
    let mC2V := bpCheckToVar H sx (bpInitVarToCheck μ)
    bpPosteriorLLR H μ mC2V i =
      Real.log
        ((∑ x ∈ Finset.univ.filter
            (fun x : Fin n → ZMod 2 ↦ classicalSyndrome H x 0 = s ∧ x i = 0),
            ∏ k : Fin n, if x k = 1 then p else 1 - p) /
         (∑ x ∈ Finset.univ.filter
            (fun x : Fin n → ZMod 2 ↦ classicalSyndrome H x 0 = s ∧ x i = 1),
            ∏ k : Fin n, if x k = 1 then p else 1 - p)) := by
  dsimp only
  rw [bpPosteriorLLR_apply, checkNeighbors_starCheckMatrix, Finset.sum_singleton,
    bpCheckToVar_apply, vnNeighbors_starCheckMatrix]
  have hcard : (Finset.univ \ ({i} : Finset (Fin n))).card = n - 1 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  have hprod : ∏ k ∈ Finset.univ \ ({i} : Finset (Fin n)),
      Real.tanh (bpInitVarToCheck (m := 1) (fun _ ↦ channelLLR p) k 0 / 2) =
      (1 - 2 * p) ^ (n - 1) := by
    simp only [bpInitVarToCheck_apply, tanh_half_channelLLR hp0 hp1, Finset.prod_const, hcard]
  rw [hprod, starCheckMatrix_slice_sum (n := n) p s 0 i,
    starCheckMatrix_slice_sum (n := n) p s 1 i]
  set r : ℝ := (1 - 2 * p) ^ (n - 1)
  have hr_abs : |r| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) (abs_lt.mpr ⟨by linarith, by linarith⟩) (by omega)
  have hr_Ioo : r ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hr_abs
  have h1pr : 0 < 1 + r := by linarith [hr_Ioo.1]
  have h1mr : 0 < 1 - r := by linarith [hr_Ioo.2]
  have h1p : 0 < 1 - p := by linarith
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  simp only [h01, ↓reduceIte, add_zero, Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hr_Ioo)]
  rcases zmod2_eq_zero_or_one s with rfl | rfl
  · simp only [zmod2_val_zero, zmod2_val_one', pow_zero, pow_one, one_mul, zero_add, neg_mul]
    rw [← sub_eq_add_neg 1 r]
    have hratio : (1 - p) * ((1 + r) / 2) / (p * ((1 - r) / 2)) =
        ((1 - p) / p) * ((1 + r) / (1 - r)) := by field_simp [hp0.ne', h1mr.ne']
    rw [hratio, Real.log_mul (div_pos h1p hp0).ne' (div_pos h1pr h1mr).ne', channelLLR_def]; ring
  · simp only [zmod2_val_one', zmod2_one_add_one', zmod2_val_zero, pow_one, pow_zero,
      one_mul, neg_mul]
    rw [← sub_eq_add_neg 1 r]
    have hratio : (1 - p) * ((1 - r) / 2) / (p * ((1 + r) / 2)) =
        ((1 - p) / p) * ((1 - r) / (1 + r)) := by field_simp [hp0.ne', h1pr.ne']
    rw [hratio, Real.log_mul (div_pos h1p hp0).ne' (div_pos h1mr h1pr).ne', channelLLR_def]
    have hinv : Real.log ((1 - r) / (1 + r)) = -Real.log ((1 + r) / (1 - r)) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]; ring

/-- Literal printed check-to-variable update
$(-1)^{s_{x,j}} \tanh^{-1}\!\left(\tanh \prod_{k \in \partial c_j \setminus \{i\}}
m_{v_k \to c_j}\right)$. -/
def bpCheckToVarLiteralEq21 {m n : ℕ} (H1 : Matrix (Fin m) (Fin n) (ZMod 2))
    (sx : Fin m → ZMod 2) (mV2C : Fin n → Fin m → ℝ) (j : Fin m) (i : Fin n) : ℝ :=
  (-1 : ℝ) ^ (sx j).val *
    Real.artanh (Real.tanh (∏ k ∈ (TannerGraph.ofMatrix H1).vnNeighbors j \ {i}, mV2C k j))

theorem bpCheckToVarLiteralEq21_def {m n : ℕ} (H1 : Matrix (Fin m) (Fin n) (ZMod 2))
    (sx : Fin m → ZMod 2) (mV2C : Fin n → Fin m → ℝ) :
    bpCheckToVarLiteralEq21 H1 sx mV2C = fun j i ↦ (-1 : ℝ) ^ (sx j).val *
      Real.artanh (Real.tanh (∏ k ∈ (TannerGraph.ofMatrix H1).vnNeighbors j \ {i}, mV2C k j)) :=
  by rfl

@[simp, grind =]
theorem bpCheckToVarLiteralEq21_apply {m n : ℕ} (H1 : Matrix (Fin m) (Fin n) (ZMod 2))
    (sx : Fin m → ZMod 2) (mV2C : Fin n → Fin m → ℝ) (j : Fin m) (i : Fin n) :
    bpCheckToVarLiteralEq21 H1 sx mV2C j i = (-1 : ℝ) ^ (sx j).val *
      Real.artanh (Real.tanh (∏ k ∈ (TannerGraph.ofMatrix H1).vnNeighbors j \ {i}, mV2C k j)) :=
  by rfl

/-- Counterexample for the literal printed check-to-variable formula: on `starCheckMatrix 3` at
$p = 1/4$, $s_x = 0$, $i = 0$, the repaired update `bpCheckToVar` yields the exact posterior LLR
$\log 5$, whereas `bpCheckToVarLiteralEq21` yields $\log 3 + (\log 3)^2 \neq \log 5$. -/
theorem eq21_literal_counterexample :
    let H := starCheckMatrix 3
    let sx : Fin 1 → ZMod 2 := 0
    let μ : Fin 3 → ℝ := fun _ ↦ channelLLR (1 / 4)
    let m0 := bpInitVarToCheck (m := 1) μ
    bpPosteriorLLR H μ (bpCheckToVar H sx m0) 0 = Real.log 5 ∧
      bpPosteriorLLR H μ (bpCheckToVar H sx m0) 0 =
        Real.log
          ((∑ x ∈ Finset.univ.filter
              (fun x : Fin 3 → ZMod 2 ↦ classicalSyndrome H x 0 = 0 ∧ x 0 = 0),
              ∏ k : Fin 3, if x k = 1 then (1 / 4 : ℝ) else 1 - 1 / 4) /
           (∑ x ∈ Finset.univ.filter
              (fun x : Fin 3 → ZMod 2 ↦ classicalSyndrome H x 0 = 0 ∧ x 0 = 1),
              ∏ k : Fin 3, if x k = 1 then (1 / 4 : ℝ) else 1 - 1 / 4)) ∧
      bpPosteriorLLR H μ (bpCheckToVarLiteralEq21 H sx m0) 0 =
        Real.log 3 + (Real.log 3) ^ 2 ∧
      bpPosteriorLLR H μ (bpCheckToVarLiteralEq21 H sx m0) 0 ≠ Real.log 5 := by
  dsimp only
  have hμ : channelLLR (1 / 4) = Real.log 3 := by rw [channelLLR_def]; norm_num
  have hcard : (Finset.univ \ ({0} : Finset (Fin 3))).card = 2 := by decide
  have hrepaired : bpPosteriorLLR (starCheckMatrix 3) (fun _ ↦ channelLLR (1 / 4))
      (bpCheckToVar (starCheckMatrix 3) 0
        (bpInitVarToCheck (m := 1) (fun _ ↦ channelLLR (1 / 4)))) 0 = Real.log 5 := by
    rw [bpPosteriorLLR_apply, checkNeighbors_starCheckMatrix, Finset.sum_singleton,
      bpCheckToVar_apply, vnNeighbors_starCheckMatrix]
    have htanh : Real.tanh (channelLLR (1 / 4) / 2) = 1 / 2 := by
      rw [tanh_half_channelLLR (by norm_num) (by norm_num)]; norm_num
    simp only [Pi.zero_apply, zmod2_val_zero, pow_zero, one_mul, bpInitVarToCheck_apply,
      htanh, Finset.prod_const, hcard]
    rw [hμ, Real.artanh_eq_half_log (by norm_num : ((1 / 2 : ℝ) ^ 2) ∈ Set.Icc (-1 : ℝ) 1),
      (by norm_num : (1 + (1 / 2 : ℝ) ^ 2) / (1 - (1 / 2 : ℝ) ^ 2) = 5 / 3)]
    calc Real.log 3 + 2 * (1 / 2 * Real.log (5 / 3))
        = Real.log 3 + Real.log (5 / 3) := by ring
      _ = Real.log (3 * (5 / 3)) := (Real.log_mul (by norm_num) (by norm_num)).symm
      _ = Real.log 5 := by norm_num
  have hexact := bpPosteriorLLR_starCheckMatrix_eq_exact (n := 3) (by decide)
    (p := 1 / 4) (by norm_num) (by norm_num) 0 0
  have hliteral : bpPosteriorLLR (starCheckMatrix 3) (fun _ ↦ channelLLR (1 / 4))
      (bpCheckToVarLiteralEq21 (starCheckMatrix 3) 0
        (bpInitVarToCheck (m := 1) (fun _ ↦ channelLLR (1 / 4)))) 0 =
      Real.log 3 + (Real.log 3) ^ 2 := by
    rw [bpPosteriorLLR_apply, checkNeighbors_starCheckMatrix, Finset.sum_singleton,
      bpCheckToVarLiteralEq21_apply, vnNeighbors_starCheckMatrix]
    simp only [Pi.zero_apply, zmod2_val_zero, pow_zero, one_mul, bpInitVarToCheck_apply,
      hμ, Finset.prod_const, hcard, Real.artanh_tanh]
  have hne : Real.log 3 + (Real.log 3) ^ 2 ≠ Real.log 5 := by
    have hlog3_gt : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
    have hlog53_lt : Real.log (5 / 3) < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog5 : Real.log 5 = Real.log 3 + Real.log (5 / 3) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hsq : 1 < (Real.log 3) ^ 2 := by nlinarith
    linarith
  exact ⟨hrepaired, hexact, hliteral, hliteral.symm ▸ hne⟩

end StarTreeExactness

end Papers.arxiv_2312_10950
