module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethungshan Shitiri, Ho-Shin Cho, "An
   $M$-ary Concentration Shift Keying with Common Detection Thresholds For Multitransmitter
   Molecular Communication", arXiv:2310.13991 (v1), https://arxiv.org/abs/2310.13991v1, DOI:
   https://doi.org/10.1109/JIOT.2024.3359999. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Symbol Detection Regions, Threshold Decoding, and Error Probability for CSK-CT

This module formalizes Section V-B (threshold detection regions, maximum-likelihood threshold
decoding rule, closed-form Gaussian symbol error probabilities, per-transmitter error probability,
and network-wide average error probability) of Shitiri and Cho (`arXiv:2310.13991v1`) under
standard Lean axioms.

For any ordered threshold vector $\tau_0 \le \tau_1 \le \dots \le \tau_{M-2}$, the $M$ symbol
detection regions partition $\mathbb{R}$ into pairwise disjoint measurable intervals
$(-\infty, \tau_0)$, $[\tau_{j-1}, \tau_j)$ ($1 \le j \le M - 2$), and $[\tau_{M-2}, \infty)$.
Under the Gaussian received signal law $\mathcal{N}(\mu, \sigma^2)$, the probability of falling
outside the $j$-th detection region equals the closed-form complementary error function formula
$P_{e, k}(S_j)$, yielding the per-transmitter and network-wide average error probabilities
$P_{e, k}$ and $P_e$.

## Main declarations

* `Papers.arxiv_2310_13991.detectionRegion`,
  `Papers.arxiv_2310_13991.disjoint_detectionRegion`,
  `Papers.arxiv_2310_13991.iUnion_detectionRegion_eq_univ`: Symbol detection intervals and
  measurability/partition theorems on $\mathbb{R}$.
* `Papers.arxiv_2310_13991.decodeSymbol`,
  `Papers.arxiv_2310_13991.decodeSymbol_eq_iff_mem_detectionRegion`,
  `Papers.arxiv_2310_13991.decodeSymbol_ne_iff_mem_compl_detectionRegion`: Threshold symbol
  decoder and exact equivalence between decoding errors and detection-region complements.
* `Papers.arxiv_2310_13991.gaussianTailError`,
  `Papers.arxiv_2310_13991.gaussianTailError_eq_gaussianQ`,
  `Papers.arxiv_2310_13991.symbolErrorProb`,
  `Papers.arxiv_2310_13991.gaussianReal_compl_detectionRegion_eq_symbolErrorProb`: Gaussian tail
  error, `ProbabilityTheory.gaussianQ` bridge, symbol error probability, and `gaussianReal`
  measure-theoretic equivalence.
* `Papers.arxiv_2310_13991.transmitterErrorProb`,
  `Papers.arxiv_2310_13991.totalErrorProb`: Per-transmitter and network-wide average symbol
  error probabilities with strict $(0, 1)$ bounds.

## Source correspondence

* Section V-B, Eq. (26):
  `detectionRegion`, `disjoint_detectionRegion`, `iUnion_detectionRegion_eq_univ`,
  `decodeSymbol`, `decodeSymbol_eq_iff_mem_detectionRegion`,
  `decodeSymbol_ne_iff_mem_compl_detectionRegion`.
* Section V-B, Eq. (27):
  `gaussianTailError`, `gaussianTailError_eq_gaussianQ`, `symbolErrorProb`,
  `gaussianReal_compl_detectionRegion_eq_symbolErrorProb`, `symbolErrorProb_pos`,
  `symbolErrorProb_lt_one`.
* Section V-B, Eqs. (28)–(29): `transmitterErrorProb`, `totalErrorProb`,
  `transmitterErrorProb_pos`, `transmitterErrorProb_lt_one`, `totalErrorProb_pos`,
  `totalErrorProb_lt_one`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology NNReal

namespace Papers.arxiv_2310_13991

/-! ### Symbol detection regions and maximum-likelihood threshold decoding rule -/

/-- Detection region in $\mathbb{R}$ for the $j$-th symbol $S_j$ in $M$-ary CSK with threshold
sequence $\tau_0, \ldots, \tau_{M-2}$: $(-\infty, \tau_0)$ for $j = 0$ ($M \ge 2$, or $\mathbb{R}$
for $M \le 1$), $[\tau_{j-1}, \tau_j)$ for $1 \le j \le M - 2$, $[\tau_{M-2}, \infty)$ for
$j = M - 1$ ($M \ge 2$), and $\emptyset$ for $j \ge M$. -/
def detectionRegion (M : ℕ) (tau : ℕ → ℝ) (j : ℕ) : Set ℝ :=
  if j = 0 then if M ≤ 1 then Set.univ else Set.Iio (tau 0)
  else if j + 1 < M then Set.Ico (tau (j - 1)) (tau j)
  else if j + 1 = M then Set.Ici (tau (M - 2))
  else ∅

/-- Defining formula for `detectionRegion`. -/
theorem detectionRegion_def (M : ℕ) (tau : ℕ → ℝ) (j : ℕ) :
    detectionRegion M tau j =
      if j = 0 then if M ≤ 1 then Set.univ else Set.Iio (tau 0)
      else if j + 1 < M then Set.Ico (tau (j - 1)) (tau j)
      else if j + 1 = M then Set.Ici (tau (M - 2))
      else ∅ := by rfl

/-- For $M \le 1$, the $0$-th detection region is the entire real line $\mathbb{R}$. -/
theorem detectionRegion_zero_of_le_one {M : ℕ} (hM : M ≤ 1) (tau : ℕ → ℝ) :
    detectionRegion M tau 0 = Set.univ := by
  rw [detectionRegion_def]; simp [hM]

/-- For $M \ge 2$, the detection region of the lowest symbol $S_0$ is $(-\infty, \tau_0)$. -/
theorem detectionRegion_zero {M : ℕ} (hM : 2 ≤ M) (tau : ℕ → ℝ) :
    detectionRegion M tau 0 = Set.Iio (tau 0) := by
  rw [detectionRegion_def]; simp [show ¬ M ≤ 1 by omega]

/-- For an interior symbol $1 \le j \le M - 2$, the detection region of $S_j$ is
$[\tau_{j-1}, \tau_j)$. -/
theorem detectionRegion_interior {M j : ℕ} (hj0 : 1 ≤ j) (hjM : j + 1 < M) (tau : ℕ → ℝ) :
    detectionRegion M tau j = Set.Ico (tau (j - 1)) (tau j) := by
  rw [detectionRegion_def]; simp [show j ≠ 0 by omega, hjM]

/-- For $M \ge 2$, the detection region of $S_{M-1}$ is $[\tau_{M-2}, \infty)$. -/
theorem detectionRegion_last {M : ℕ} (hM : 2 ≤ M) (tau : ℕ → ℝ) :
    detectionRegion M tau (M - 1) = Set.Ici (tau (M - 2)) := by
  rw [detectionRegion_def]; simp [show M - 1 ≠ 0 by omega, show M - 1 + 1 = M by omega]

/-- For $M \ge 1$ and $j \ge M$, the detection region is empty. -/
theorem detectionRegion_of_ge {M j : ℕ} (hM : 1 ≤ M) (hj : M ≤ j) (tau : ℕ → ℝ) :
    detectionRegion M tau j = ∅ := by
  rw [detectionRegion_def]
  simp [show j ≠ 0 by omega, show ¬ (j + 1 < M) by omega, show j + 1 ≠ M by omega]

/-- Every symbol detection region is a measurable subset of $\mathbb{R}$. -/
theorem measurableSet_detectionRegion (M : ℕ) (tau : ℕ → ℝ) (j : ℕ) :
    MeasurableSet (detectionRegion M tau j) := by
  rw [detectionRegion_def]
  split_ifs <;> first
    | exact MeasurableSet.univ | exact measurableSet_Iio | exact measurableSet_Ico
    | exact measurableSet_Ici | exact MeasurableSet.empty

/-- For $M \ge 2$, the complement of the $0$-th detection region is $[\tau_0, \infty)$. -/
theorem compl_detectionRegion_zero {M : ℕ} (hM : 2 ≤ M) (tau : ℕ → ℝ) :
    (detectionRegion M tau 0)ᶜ = Set.Ici (tau 0) := by
  rw [detectionRegion_zero hM, Set.compl_Iio]

/-- For an interior symbol $1 \le j \le M - 2$, the complement of the $j$-th detection region is
$(-\infty, \tau_{j-1}) \cup [\tau_j, \infty)$. -/
theorem compl_detectionRegion_interior {M j : ℕ} (hj0 : 1 ≤ j) (hjM : j + 1 < M)
    (tau : ℕ → ℝ) :
    (detectionRegion M tau j)ᶜ = Set.Iio (tau (j - 1)) ∪ Set.Ici (tau j) := by
  rw [detectionRegion_interior hj0 hjM]; ext x
  simp only [Set.mem_compl_iff, Set.mem_Ico, Set.mem_union, Set.mem_Iio, Set.mem_Ici,
    not_and_or, not_le, not_lt]

/-- For $M \ge 2$, the complement of the last detection region is $(-\infty, \tau_{M-2})$. -/
theorem compl_detectionRegion_last {M : ℕ} (hM : 2 ≤ M) (tau : ℕ → ℝ) :
    (detectionRegion M tau (M - 1))ᶜ = Set.Iio (tau (M - 2)) := by
  rw [detectionRegion_last hM, Set.compl_Ici]

private theorem tau_le_tau_of_le {M : ℕ} {tau : ℕ → ℝ}
    (htau : ∀ i, i + 2 < M → tau i ≤ tau (i + 1)) {a b : ℕ} (hab : a ≤ b) (hb : b + 1 < M) :
    tau a ≤ tau b := by
  induction b with
  | zero => have ha := Nat.eq_zero_of_le_zero hab; subst ha; exact le_rfl
  | succ b ih =>
    rcases Nat.of_le_succ hab with hle | rfl
    · exact (ih hle (by omega)).trans (htau b hb)
    · exact le_rfl

private theorem lt_tau_of_mem_detectionRegion {M j : ℕ} {tau : ℕ → ℝ} {x : ℝ} (hM : 2 ≤ M)
    (hj : j + 1 < M) (hx : x ∈ detectionRegion M tau j) : x < tau j := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rwa [detectionRegion_zero hM] at hx
  · rw [detectionRegion_interior hjpos hj] at hx; exact hx.2

private theorem tau_le_of_mem_detectionRegion {M j : ℕ} {tau : ℕ → ℝ} {x : ℝ} (hM : 2 ≤ M)
    (hj0 : 1 ≤ j) (hjM : j < M) (hx : x ∈ detectionRegion M tau j) : tau (j - 1) ≤ x := by
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hjM) with hjlt | hjeq
  · rw [detectionRegion_interior hj0 hjlt] at hx; exact hx.1
  · have hj_eq : j = M - 1 := by omega
    subst hj_eq; rw [detectionRegion_last hM] at hx
    rwa [show M - 1 - 1 = M - 2 by omega]

private theorem disjoint_detectionRegion_of_lt {M j₁ j₂ : ℕ} (hM : 2 ≤ M) (tau : ℕ → ℝ)
    (htau : ∀ i, i + 2 < M → tau i ≤ tau (i + 1)) (hlt : j₁ < j₂) :
    Disjoint (detectionRegion M tau j₁) (detectionRegion M tau j₂) := by
  by_cases hj₂ : M ≤ j₂
  · rw [detectionRegion_of_ge (by omega) hj₂]; exact disjoint_bot_right
  · push Not at hj₂; rw [Set.disjoint_left]; intro x hx₁ hx₂
    have h1 : x < tau j₁ := lt_tau_of_mem_detectionRegion hM (by omega) hx₁
    have h2 : tau (j₂ - 1) ≤ x := tau_le_of_mem_detectionRegion hM (by omega) hj₂ hx₂
    have h3 : tau j₁ ≤ tau (j₂ - 1) := tau_le_tau_of_le htau (by omega) (by omega)
    linarith

/-- For $M \ge 2$ and ordered thresholds $\tau_0 \le \tau_1 \le \dots \le \tau_{M-2}$, the symbol
detection regions are pairwise disjoint. -/
theorem disjoint_detectionRegion {M j₁ j₂ : ℕ} (hM : 2 ≤ M) (tau : ℕ → ℝ)
    (htau : ∀ i, i + 2 < M → tau i ≤ tau (i + 1)) (hne : j₁ ≠ j₂) :
    Disjoint (detectionRegion M tau j₁) (detectionRegion M tau j₂) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact disjoint_detectionRegion_of_lt hM tau htau hlt
  · exact (disjoint_detectionRegion_of_lt hM tau htau hgt).symm

private theorem biUnion_detectionRegion_lt_eq_Iio {M k : ℕ} (hM : 2 ≤ M) (tau : ℕ → ℝ)
    (htau : ∀ i, i + 2 < M → tau i ≤ tau (i + 1)) (hk1 : 1 ≤ k) (hkM : k < M) :
    (⋃ j < k, detectionRegion M tau j) = Set.Iio (tau (k - 1)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · ext x; simp [detectionRegion_zero hM]
    · have hunion : (⋃ j < k + 1, detectionRegion M tau j) =
          (⋃ j < k, detectionRegion M tau j) ∪ detectionRegion M tau k := by
        ext x; simp only [Set.mem_iUnion, Set.mem_union, Nat.lt_succ_iff_lt_or_eq]
        exact ⟨fun ⟨j, h, hx⟩ ↦
            h.elim (fun hlt ↦ Or.inl ⟨j, hlt, hx⟩) (fun he ↦ Or.inr (he ▸ hx)),
          fun h ↦ h.elim (fun ⟨j, hlt, hx⟩ ↦ ⟨j, Or.inl hlt, hx⟩) (fun hx ↦ ⟨k, Or.inr rfl, hx⟩)⟩
      rw [hunion, ih hkpos (by omega), detectionRegion_interior hkpos hkM]
      have hle : tau (k - 1) ≤ tau k := by
        have h := htau (k - 1) (by omega); rwa [show k - 1 + 1 = k by omega] at h
      simpa using Set.Iio_union_Ico_eq_Iio hle

/-- For $M \ge 2$ and ordered thresholds $\tau_0 \le \tau_1 \le \dots \le \tau_{M-2}$, the $M$
symbol detection regions partition the entire real line $\mathbb{R}$. -/
theorem iUnion_detectionRegion_eq_univ {M : ℕ} (hM : 2 ≤ M) (tau : ℕ → ℝ)
    (htau : ∀ i, i + 2 < M → tau i ≤ tau (i + 1)) :
    (⋃ j < M, detectionRegion M tau j) = Set.univ := by
  have hunion : (⋃ j < M, detectionRegion M tau j) =
      (⋃ j < M - 1, detectionRegion M tau j) ∪ detectionRegion M tau (M - 1) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨j, hj, hxj⟩
      exact (Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hj)).elim
        (fun hlt ↦ Or.inl ⟨j, hlt, hxj⟩) (fun he ↦ Or.inr (he ▸ hxj))
    · exact fun h ↦ h.elim (fun ⟨j, hj, hx⟩ ↦ ⟨j, by omega, hx⟩) (fun hx ↦ ⟨M - 1, by omega, hx⟩)
  rw [hunion, biUnion_detectionRegion_lt_eq_Iio hM tau htau (by omega) (by omega),
    detectionRegion_last hM, show M - 1 - 1 = M - 2 by omega, Set.Iio_union_Ici]

/-- Threshold symbol decoder mapping $e_{\mathrm{tot}}$ to the decoded symbol index
$\hat{j} \in \{0, \ldots, M - 1\}$ by counting the thresholds $\tau_i$ ($0 \le i < M - 1$)
crossed by $e_{\mathrm{tot}}$. -/
def decodeSymbol (M : ℕ) (tau : ℕ → ℝ) (eTot : ℝ) : ℕ :=
  ∑ i ∈ Finset.range (M - 1), if tau i ≤ eTot then 1 else 0

/-- Defining formula for `decodeSymbol`. -/
theorem decodeSymbol_def (M : ℕ) (tau : ℕ → ℝ) (eTot : ℝ) :
    decodeSymbol M tau eTot =
      ∑ i ∈ Finset.range (M - 1), if tau i ≤ eTot then 1 else 0 := by rfl

/-- The decoded symbol index is always at most $M - 1$. -/
theorem decodeSymbol_le_sub_one (M : ℕ) (tau : ℕ → ℝ) (eTot : ℝ) :
    decodeSymbol M tau eTot ≤ M - 1 := by
  rw [decodeSymbol_def]
  calc
    (∑ i ∈ Finset.range (M - 1), if tau i ≤ eTot then 1 else 0)
      ≤ ∑ _ ∈ Finset.range (M - 1), 1 := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
    _ = M - 1 := by simp

/-- For $M \ge 1$, the decoded symbol index lies strictly below $M$. -/
theorem decodeSymbol_lt {M : ℕ} (hM : 1 ≤ M) (tau : ℕ → ℝ) (eTot : ℝ) :
    decodeSymbol M tau eTot < M :=
  (decodeSymbol_le_sub_one M tau eTot).trans_lt (by omega)

private theorem sum_range_ite_lt {n j : ℕ} (hj : j ≤ n) :
    (∑ i ∈ Finset.range n, if i < j then 1 else 0) = j := by
  induction n with
  | zero => have hj0 := Nat.eq_zero_of_le_zero hj; subst hj0; simp
  | succ n ih =>
    rcases Nat.of_le_succ hj with hle | rfl
    · rw [Finset.sum_range_succ, ih hle, ite_eq_right (not_lt.2 hle), add_zero]
    · rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_range.1 hi)]; simp

/-- If $e_{\mathrm{tot}}$ belongs to the $j$-th detection region ($j < M$) under ordered
thresholds, then `decodeSymbol` decodes $e_{\mathrm{tot}}$ to $j$. -/
theorem decodeSymbol_eq_of_mem_detectionRegion {M j : ℕ} (hM : 2 ≤ M) (hj : j < M)
    (tau : ℕ → ℝ) (htau : ∀ i, i + 2 < M → tau i ≤ tau (i + 1)) {eTot : ℝ}
    (he : eTot ∈ detectionRegion M tau j) : decodeSymbol M tau eTot = j := by
  rw [decodeSymbol_def]
  have hcongr : (∑ i ∈ Finset.range (M - 1), if tau i ≤ eTot then 1 else 0) =
      ∑ i ∈ Finset.range (M - 1), if i < j then 1 else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiM : i + 1 < M := by have := Finset.mem_range.1 hi; omega
    have hiff : tau i ≤ eTot ↔ i < j := by
      refine ⟨fun hle ↦ by_contra fun hnotlt ↦ ?_, fun hilt ↦ ?_⟩
      · have hlt := lt_tau_of_mem_detectionRegion hM (by omega) he
        have hle' := tau_le_tau_of_le htau (Nat.le_of_not_lt hnotlt) hiM
        linarith
      · exact (tau_le_tau_of_le htau (by omega) (by omega)).trans
          (tau_le_of_mem_detectionRegion hM (by omega) hj he)
    by_cases hij : i < j
    · rw [ite_eq_left (hiff.2 hij), ite_eq_left hij]
    · rw [ite_eq_right (fun h ↦ hij (hiff.1 h)), ite_eq_right hij]
  rw [hcongr, sum_range_ite_lt (by omega)]

/-- For $M \ge 2$ and ordered thresholds, $e_{\mathrm{tot}}$ always belongs to the detection
region of its decoded symbol. -/
theorem mem_detectionRegion_decodeSymbol {M : ℕ} (hM : 2 ≤ M) (tau : ℕ → ℝ)
    (htau : ∀ i, i + 2 < M → tau i ≤ tau (i + 1)) (eTot : ℝ) :
    eTot ∈ detectionRegion M tau (decodeSymbol M tau eTot) := by
  have huniv : eTot ∈ ⋃ j < M, detectionRegion M tau j :=
    (iUnion_detectionRegion_eq_univ hM tau htau).symm ▸ Set.mem_univ eTot
  rcases Set.mem_iUnion₂.1 huniv with ⟨j, hj, he⟩
  rwa [decodeSymbol_eq_of_mem_detectionRegion hM hj tau htau he]

/-- Exact characterization of threshold decoding: for $M \ge 2$, ordered thresholds, and
$j < M$, `decodeSymbol` outputs $j$ iff $e_{\mathrm{tot}}$ lies in the $j$-th detection
region. -/
theorem decodeSymbol_eq_iff_mem_detectionRegion {M j : ℕ} (hM : 2 ≤ M) (hj : j < M)
    (tau : ℕ → ℝ) (htau : ∀ i, i + 2 < M → tau i ≤ tau (i + 1)) (eTot : ℝ) :
    decodeSymbol M tau eTot = j ↔ eTot ∈ detectionRegion M tau j :=
  ⟨fun h ↦ h ▸ mem_detectionRegion_decodeSymbol hM tau htau eTot,
    decodeSymbol_eq_of_mem_detectionRegion hM hj tau htau⟩

/-- For $M \ge 2$ and ordered thresholds, a symbol decoding error occurs for transmitted symbol
$S_j$ ($j < M$) iff $e_{\mathrm{tot}}$ falls in the complement of the $j$-th detection
region. -/
theorem decodeSymbol_ne_iff_mem_compl_detectionRegion {M j : ℕ} (hM : 2 ≤ M) (hj : j < M)
    (tau : ℕ → ℝ) (htau : ∀ i, i + 2 < M → tau i ≤ tau (i + 1)) (eTot : ℝ) :
    decodeSymbol M tau eTot ≠ j ↔ eTot ∈ (detectionRegion M tau j)ᶜ :=
  (decodeSymbol_eq_iff_mem_detectionRegion hM hj tau htau eTot).not

/-- Threshold characterization for decoding $S_0$: `decodeSymbol M tau eTot = 0 ↔ eTot < tau 0`
when $M \ge 2$ and thresholds are ordered. -/
theorem decodeSymbol_eq_zero_iff {M : ℕ} (hM : 2 ≤ M) (tau : ℕ → ℝ)
    (htau : ∀ i, i + 2 < M → tau i ≤ tau (i + 1)) (eTot : ℝ) :
    decodeSymbol M tau eTot = 0 ↔ eTot < tau 0 := by
  rw [decodeSymbol_eq_iff_mem_detectionRegion hM (by omega) tau htau, detectionRegion_zero hM,
    Set.mem_Iio]

/-- Threshold characterization for decoding an interior symbol $S_j$ ($1 \le j \le M - 2$):
`decodeSymbol M tau eTot = j ↔ tau (j - 1) ≤ eTot ∧ eTot < tau j`. -/
theorem decodeSymbol_eq_interior_iff {M j : ℕ} (hM : 2 ≤ M) (hj0 : 1 ≤ j) (hjM : j + 1 < M)
    (tau : ℕ → ℝ) (htau : ∀ i, i + 2 < M → tau i ≤ tau (i + 1)) (eTot : ℝ) :
    decodeSymbol M tau eTot = j ↔ tau (j - 1) ≤ eTot ∧ eTot < tau j := by
  rw [decodeSymbol_eq_iff_mem_detectionRegion hM (by omega) tau htau,
    detectionRegion_interior hj0 hjM, Set.mem_Ico]

/-- Threshold characterization for decoding $S_{M-1}$: when $M \ge 2$ and thresholds are ordered,
`decodeSymbol M tau eTot = M - 1 ↔ tau (M - 2) ≤ eTot`. -/
theorem decodeSymbol_eq_last_iff {M : ℕ} (hM : 2 ≤ M) (tau : ℕ → ℝ)
    (htau : ∀ i, i + 2 < M → tau i ≤ tau (i + 1)) (eTot : ℝ) :
    decodeSymbol M tau eTot = M - 1 ↔ tau (M - 2) ≤ eTot := by
  rw [decodeSymbol_eq_iff_mem_detectionRegion hM (by omega) tau htau, detectionRegion_last hM,
    Set.mem_Ici]

/-! ### Closed-form Gaussian tail error, `gaussianQ` bridge, and symbol error probability -/

/-- One-sided Gaussian tail error probability $0.5\,\mathrm{erfc}(\delta / (\sqrt{2}\,\sigma))$
for threshold margin $\delta$ and noise standard deviation $\sigma$. -/
def gaussianTailError (margin stdDev : ℝ) : ℝ :=
  0.5 * TauCeti.Real.erfc (margin / (Real.sqrt 2 * stdDev))

/-- Defining formula for `gaussianTailError`. -/
theorem gaussianTailError_def (margin stdDev : ℝ) :
    gaussianTailError margin stdDev =
      0.5 * TauCeti.Real.erfc (margin / (Real.sqrt 2 * stdDev)) := by rfl

/-- At zero threshold margin ($\delta = 0$), the one-sided Gaussian tail error equals $0.5$. -/
@[simp, grind =]
theorem gaussianTailError_zero (stdDev : ℝ) : gaussianTailError 0 stdDev = 0.5 := by
  simp [gaussianTailError_def]

/-- The one-sided Gaussian tail error is strictly positive for all real parameters. -/
theorem gaussianTailError_pos (margin stdDev : ℝ) : 0 < gaussianTailError margin stdDev := by
  rw [gaussianTailError_def]; linarith [TauCeti.Real.erfc_pos (margin / (Real.sqrt 2 * stdDev))]

/-- The one-sided Gaussian tail error is strictly less than $1$ for all real parameters. -/
theorem gaussianTailError_lt_one (margin stdDev : ℝ) : gaussianTailError margin stdDev < 1 := by
  rw [gaussianTailError_def]
  linarith [TauCeti.Real.erfc_lt_two (margin / (Real.sqrt 2 * stdDev))]

/-- For $\delta > 0$ and $\sigma > 0$, the one-sided Gaussian tail error is strictly less than
$0.5$. -/
theorem gaussianTailError_lt_half {margin stdDev : ℝ} (hmargin : 0 < margin) (hstd : 0 < stdDev) :
    gaussianTailError margin stdDev < 0.5 := by
  rw [gaussianTailError_def]
  have harg : 0 < margin / (Real.sqrt 2 * stdDev) := by positivity
  have herfc : TauCeti.Real.erfc (margin / (Real.sqrt 2 * stdDev)) < 1 := by
    simpa [TauCeti.Real.erfc_zero] using TauCeti.Real.strictAnti_erfc harg
  linarith

/-- For fixed $\sigma > 0$, the one-sided Gaussian tail error is strictly decreasing in
$\delta$. -/
theorem strictAnti_gaussianTailError_margin {stdDev : ℝ} (hstd : 0 < stdDev) :
    StrictAnti (fun margin ↦ gaussianTailError margin stdDev) := by
  intro d₁ d₂ hlt; simp_rw [gaussianTailError_def]
  have hdenom : 0 < Real.sqrt 2 * stdDev := by positivity
  linarith [TauCeti.Real.strictAnti_erfc (div_lt_div_of_pos_right hlt hdenom)]

/-- For fixed $\delta > 0$, the one-sided Gaussian tail error is strictly increasing in $\sigma$
on $(0, \infty)$. -/
theorem strictMonoOn_gaussianTailError_stdDev {margin : ℝ} (hmargin : 0 < margin) :
    StrictMonoOn (gaussianTailError margin) (Set.Ioi 0) := by
  intro s₁ (hs₁ : 0 < s₁) s₂ (hs₂ : 0 < s₂) hlt
  rw [gaussianTailError_def, gaussianTailError_def]
  have hmul : Real.sqrt 2 * s₁ < Real.sqrt 2 * s₂ :=
    mul_lt_mul_of_pos_left hlt (Real.sqrt_pos.2 zero_lt_two)
  linarith [TauCeti.Real.strictAnti_erfc (div_lt_div_of_pos_left hmargin (by positivity) hmul)]

/-- For $\sigma > 0$, the one-sided Gaussian tail error equals the standard normal $Q$-function
$Q(\delta / \sigma)$. -/
theorem gaussianTailError_eq_gaussianQ {margin stdDev : ℝ} (hstd : 0 < stdDev) :
    gaussianTailError margin stdDev = ProbabilityTheory.gaussianQ (margin / stdDev) := by
  rw [gaussianTailError_def,
    show (0.5 : ℝ) * TauCeti.Real.erfc (margin / (Real.sqrt 2 * stdDev)) =
      TauCeti.Real.erfc (margin / (Real.sqrt 2 * stdDev)) / 2 by ring,
    TauCeti.Real.erfc_div_two_eq_gaussianQ]
  congr 1; field_simp

/-- Closed-form symbol error probability $P_{e, k}(S_j)$ for conditional received signal mean
$\mu$ and standard deviation $\sigma$ against thresholds $\tau_0, \ldots, \tau_{M-2}$:
$0.5\,\mathrm{erfc}((\tau_0 - \mu) / (\sqrt{2}\,\sigma))$ for $j = 0$, the two-sided sum for
$1 \le j \le M - 2$, $0.5\,\mathrm{erfc}((\mu - \tau_{M-2}) / (\sqrt{2}\,\sigma))$ for
$j = M - 1$, and $0$ for $j \ge M$. -/
def symbolErrorProb (M : ℕ) (tau : ℕ → ℝ) (mean stdDev : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0.5 * TauCeti.Real.erfc ((tau 0 - mean) / (Real.sqrt 2 * stdDev))
  else if j + 1 < M then
    0.5 * TauCeti.Real.erfc ((mean - tau (j - 1)) / (Real.sqrt 2 * stdDev)) +
      0.5 * TauCeti.Real.erfc ((tau j - mean) / (Real.sqrt 2 * stdDev))
  else if j + 1 = M then 0.5 * TauCeti.Real.erfc ((mean - tau (M - 2)) / (Real.sqrt 2 * stdDev))
  else 0

/-- Defining formula for `symbolErrorProb`. -/
theorem symbolErrorProb_def (M : ℕ) (tau : ℕ → ℝ) (mean stdDev : ℝ) (j : ℕ) :
    symbolErrorProb M tau mean stdDev j =
      if j = 0 then 0.5 * TauCeti.Real.erfc ((tau 0 - mean) / (Real.sqrt 2 * stdDev))
      else if j + 1 < M then
        0.5 * TauCeti.Real.erfc ((mean - tau (j - 1)) / (Real.sqrt 2 * stdDev)) +
          0.5 * TauCeti.Real.erfc ((tau j - mean) / (Real.sqrt 2 * stdDev))
      else if j + 1 = M then
        0.5 * TauCeti.Real.erfc ((mean - tau (M - 2)) / (Real.sqrt 2 * stdDev))
      else 0 := by rfl

/-- Closed-form symbol error probability for the lowest symbol $S_0$ ($j = 0$). -/
@[simp, grind =]
theorem symbolErrorProb_zero (M : ℕ) (tau : ℕ → ℝ) (mean stdDev : ℝ) :
    symbolErrorProb M tau mean stdDev 0 =
      0.5 * TauCeti.Real.erfc ((tau 0 - mean) / (Real.sqrt 2 * stdDev)) := by rfl

/-- Closed-form symbol error probability for an interior symbol $S_j$ ($1 \le j \le M - 2$). -/
theorem symbolErrorProb_interior {M j : ℕ} (hj0 : 1 ≤ j) (hjM : j + 1 < M) (tau : ℕ → ℝ)
    (mean stdDev : ℝ) :
    symbolErrorProb M tau mean stdDev j =
      0.5 * TauCeti.Real.erfc ((mean - tau (j - 1)) / (Real.sqrt 2 * stdDev)) +
        0.5 * TauCeti.Real.erfc ((tau j - mean) / (Real.sqrt 2 * stdDev)) := by
  rw [symbolErrorProb_def]; simp [show j ≠ 0 by omega, hjM]

/-- Closed-form symbol error probability for the highest symbol $S_{M-1}$ ($M \ge 2$). -/
theorem symbolErrorProb_last {M : ℕ} (hM : 2 ≤ M) (tau : ℕ → ℝ) (mean stdDev : ℝ) :
    symbolErrorProb M tau mean stdDev (M - 1) =
      0.5 * TauCeti.Real.erfc ((mean - tau (M - 2)) / (Real.sqrt 2 * stdDev)) := by
  rw [symbolErrorProb_def]; simp [show M - 1 ≠ 0 by omega, show M - 1 + 1 = M by omega]

/-- For $j \ge M$ and $M \ge 1$, `symbolErrorProb` evaluates to $0$. -/
theorem symbolErrorProb_of_ge {M j : ℕ} (hM : 1 ≤ M) (hj : M ≤ j) (tau : ℕ → ℝ)
    (mean stdDev : ℝ) : symbolErrorProb M tau mean stdDev j = 0 := by
  rw [symbolErrorProb_def]
  simp [show j ≠ 0 by omega, show ¬ (j + 1 < M) by omega, show j + 1 ≠ M by omega]

/-- Expression of `symbolErrorProb` at $j = 0$ in terms of `gaussianTailError`. -/
theorem symbolErrorProb_zero_eq_gaussianTailError (M : ℕ) (tau : ℕ → ℝ) (mean stdDev : ℝ) :
    symbolErrorProb M tau mean stdDev 0 = gaussianTailError (tau 0 - mean) stdDev := by
  rw [symbolErrorProb_zero, gaussianTailError_def]

/-- Expression of `symbolErrorProb` for interior $1 \le j \le M - 2$ as the sum of lower and
upper `gaussianTailError` terms. -/
theorem symbolErrorProb_interior_eq_add_gaussianTailError {M j : ℕ} (hj0 : 1 ≤ j)
    (hjM : j + 1 < M) (tau : ℕ → ℝ) (mean stdDev : ℝ) :
    symbolErrorProb M tau mean stdDev j =
      gaussianTailError (mean - tau (j - 1)) stdDev +
        gaussianTailError (tau j - mean) stdDev := by
  rw [symbolErrorProb_interior hj0 hjM, gaussianTailError_def, gaussianTailError_def]

/-- Expression of `symbolErrorProb` at $j = M - 1$ ($M \ge 2$) in terms of `gaussianTailError`. -/
theorem symbolErrorProb_last_eq_gaussianTailError {M : ℕ} (hM : 2 ≤ M) (tau : ℕ → ℝ)
    (mean stdDev : ℝ) :
    symbolErrorProb M tau mean stdDev (M - 1) =
      gaussianTailError (mean - tau (M - 2)) stdDev := by
  rw [symbolErrorProb_last hM, gaussianTailError_def]

private theorem measureReal_gaussianReal_Ici {mean : ℝ} {v : ℝ} (hv : 0 < v) (x : ℝ) :
    (gaussianReal mean (Real.toNNReal v)).real (Set.Ici x) =
      0.5 * TauCeti.Real.erfc ((x - mean) / (Real.sqrt 2 * Real.sqrt v)) := by
  set vNN : ℝ≥0 := Real.toNNReal v
  have hvNN : vNN ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
  have hnull : NullSingletonClass (gaussianReal mean vNN) :=
    nullSingletonClass_gaussianReal (μ := mean) hvNN
  have hunion : Set.Ici x = Set.Ioi x ∪ {x} := by ext y; simp [le_iff_lt_or_eq]
  have hdisj : Disjoint (Set.Ioi x) {x} := Set.disjoint_singleton_right.2 (lt_irrefl x)
  have hsing : (gaussianReal mean vNN).real {x} = 0 := by simp [Measure.real]
  rw [hunion, measureReal_union hdisj (measurableSet_singleton x), hsing, add_zero,
    TauCeti.Probability.measureReal_Ioi_gaussianReal mean hvNN x, Real.coe_toNNReal v hv.le,
    Real.sqrt_mul zero_le_two]
  ring

private theorem measureReal_gaussianReal_Iio {mean : ℝ} {v : ℝ} (hv : 0 < v) (x : ℝ) :
    (gaussianReal mean (Real.toNNReal v)).real (Set.Iio x) =
      0.5 * TauCeti.Real.erfc ((mean - x) / (Real.sqrt 2 * Real.sqrt v)) := by
  set vNN : ℝ≥0 := Real.toNNReal v
  have hvNN : vNN ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
  have hnull : NullSingletonClass (gaussianReal mean vNN) :=
    nullSingletonClass_gaussianReal (μ := mean) hvNN
  have hdisj : Disjoint (Set.Iio x) {x} := Set.disjoint_singleton_right.2 (lt_irrefl x)
  have hsing : (gaussianReal mean vNN).real {x} = 0 := by simp [Measure.real]
  have hcdf : (gaussianReal mean vNN).real (Set.Iic x) = cdf (gaussianReal mean vNN) x :=
    (cdf_eq_real (gaussianReal mean vNN) x).symm
  rw [Set.Iio_union_right.symm, measureReal_union hdisj (measurableSet_singleton x),
    hsing, add_zero] at hcdf
  rw [hcdf, TauCeti.Probability.cdf_gaussianReal_eq mean hvNN x, Real.coe_toNNReal v hv.le,
    Real.sqrt_mul zero_le_two, show (mean - x) / (Real.sqrt 2 * Real.sqrt v) =
      -((x - mean) / (Real.sqrt 2 * Real.sqrt v)) by ring,
    TauCeti.Real.erfc_def, TauCeti.Real.erf_neg]
  ring

/-- Fundamental Gaussian measure bridge: for $M \ge 2$, ordered thresholds, mean $\mu$, variance
$v > 0$, and $j < M$, the probability under $\mathcal{N}(\mu, v)$ outside the $j$-th detection
region equals `symbolErrorProb M tau μ (Real.sqrt v) j`. -/
theorem gaussianReal_compl_detectionRegion_eq_symbolErrorProb {M j : ℕ} (hM : 2 ≤ M) (hj : j < M)
    (tau : ℕ → ℝ) (htau : ∀ i, i + 2 < M → tau i ≤ tau (i + 1)) (mean : ℝ) {v : ℝ}
    (hv : 0 < v) :
    (gaussianReal mean (Real.toNNReal v)).real (detectionRegion M tau j)ᶜ =
      symbolErrorProb M tau mean (Real.sqrt v) j := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [compl_detectionRegion_zero hM, symbolErrorProb_zero, measureReal_gaussianReal_Ici hv]
  · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hjlt | hjeq
    · rw [compl_detectionRegion_interior hjpos hjlt, symbolErrorProb_interior hjpos hjlt]
      have hle : tau (j - 1) ≤ tau j := by
        have h := htau (j - 1) (by omega); rwa [show j - 1 + 1 = j by omega] at h
      have hdisj : Disjoint (Set.Iio (tau (j - 1))) (Set.Ici (tau j)) :=
        Set.disjoint_left.2 fun x (hx1 : x < tau (j - 1)) (hx2 : tau j ≤ x) ↦ by linarith
      rw [measureReal_union hdisj measurableSet_Ici, measureReal_gaussianReal_Iio hv,
        measureReal_gaussianReal_Ici hv]
    · have hj_eq : j = M - 1 := by omega
      subst hj_eq
      rw [compl_detectionRegion_last hM, symbolErrorProb_last hM, measureReal_gaussianReal_Iio hv]

/-- Decoding-error probability bridge: for $M \ge 2$, ordered thresholds, mean $\mu$, variance
$v > 0$, and $j < M$, the Gaussian measure of `{eTot | decodeSymbol M tau eTot ≠ j}` equals
`symbolErrorProb M tau μ (Real.sqrt v) j`. -/
theorem gaussianReal_decodeSymbol_ne_eq_symbolErrorProb {M j : ℕ} (hM : 2 ≤ M) (hj : j < M)
    (tau : ℕ → ℝ) (htau : ∀ i, i + 2 < M → tau i ≤ tau (i + 1)) (mean : ℝ) {v : ℝ}
    (hv : 0 < v) :
    (gaussianReal mean (Real.toNNReal v)).real {eTot : ℝ | decodeSymbol M tau eTot ≠ j} =
      symbolErrorProb M tau mean (Real.sqrt v) j := by
  have hset : {eTot : ℝ | decodeSymbol M tau eTot ≠ j} = (detectionRegion M tau j)ᶜ := by
    ext eTot; exact decodeSymbol_ne_iff_mem_compl_detectionRegion hM hj tau htau eTot
  rw [hset, gaussianReal_compl_detectionRegion_eq_symbolErrorProb hM hj tau htau mean hv]

/-- For $M \ge 2$ and $j < M$, the symbol error probability is strictly positive. -/
theorem symbolErrorProb_pos {M j : ℕ} (hM : 2 ≤ M) (hj : j < M) (tau : ℕ → ℝ)
    (mean stdDev : ℝ) : 0 < symbolErrorProb M tau mean stdDev j := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [symbolErrorProb_zero_eq_gaussianTailError]; exact gaussianTailError_pos _ _
  · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hjlt | hjeq
    · rw [symbolErrorProb_interior_eq_add_gaussianTailError hjpos hjlt]
      exact add_pos (gaussianTailError_pos _ _) (gaussianTailError_pos _ _)
    · have hj_eq : j = M - 1 := by omega
      subst hj_eq
      rw [symbolErrorProb_last_eq_gaussianTailError hM]; exact gaussianTailError_pos _ _

/-- For $M \ge 2$, strictly ordered thresholds $\tau_0 < \dots < \tau_{M-2}$, $\sigma > 0$, and
$j < M$, the symbol error probability is strictly less than $1$. -/
theorem symbolErrorProb_lt_one {M j : ℕ} (hM : 2 ≤ M) (hj : j < M) (tau : ℕ → ℝ)
    (htau : ∀ i, i + 2 < M → tau i < tau (i + 1)) (mean : ℝ) {stdDev : ℝ} (hstd : 0 < stdDev) :
    symbolErrorProb M tau mean stdDev j < 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [symbolErrorProb_zero_eq_gaussianTailError]; exact gaussianTailError_lt_one _ _
  · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hjlt | hjeq
    · rw [symbolErrorProb_interior hjpos hjlt]
      have hlt_tau : tau (j - 1) < tau j := by
        have h := htau (j - 1) (by omega); rwa [show j - 1 + 1 = j by omega] at h
      have hdenom : 0 < Real.sqrt 2 * stdDev := by positivity
      have harg_lt : -((tau j - mean) / (Real.sqrt 2 * stdDev)) <
          (mean - tau (j - 1)) / (Real.sqrt 2 * stdDev) := by
        rw [← neg_div]; exact div_lt_div_of_pos_right (by linarith) hdenom
      have herfc_lt := TauCeti.Real.strictAnti_erfc harg_lt
      rw [TauCeti.Real.erfc_neg] at herfc_lt; linarith
    · have hj_eq : j = M - 1 := by omega
      subst hj_eq
      rw [symbolErrorProb_last_eq_gaussianTailError hM]; exact gaussianTailError_lt_one _ _

/-! ### Per-transmitter and network-wide average symbol error probabilities -/

/-- Average symbol error probability $P_{e, k} = \frac{1}{M} \sum_{j=0}^{M-1} P_{e, k}(S_j)$ for a
transmitter with symbol-conditioned means `mean j` and standard deviations `stdDev j`. -/
def transmitterErrorProb (M : ℕ) (tau : ℕ → ℝ) (mean stdDev : ℕ → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ j ∈ Finset.range M, symbolErrorProb M tau (mean j) (stdDev j) j

/-- Defining formula for `transmitterErrorProb`. -/
theorem transmitterErrorProb_def (M : ℕ) (tau : ℕ → ℝ) (mean stdDev : ℕ → ℝ) :
    transmitterErrorProb M tau mean stdDev =
      (1 / (M : ℝ)) * ∑ j ∈ Finset.range M, symbolErrorProb M tau (mean j) (stdDev j) j := by rfl

/-- For modulation order $M \ge 2$, the per-transmitter symbol error probability is strictly
positive. -/
theorem transmitterErrorProb_pos {M : ℕ} (hM : 2 ≤ M) (tau : ℕ → ℝ) (mean stdDev : ℕ → ℝ) :
    0 < transmitterErrorProb M tau mean stdDev := by
  rw [transmitterErrorProb_def]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  refine mul_pos (one_div_pos.2 hM_pos)
    (Finset.sum_pos (fun j hj ↦ ?_) (Finset.nonempty_range_iff.2 (by omega)))
  exact symbolErrorProb_pos hM (Finset.mem_range.1 hj) tau (mean j) (stdDev j)

/-- For $M \ge 2$, strictly ordered thresholds, and positive noise standard deviations, the
per-transmitter symbol error probability is strictly less than $1$. -/
theorem transmitterErrorProb_lt_one {M : ℕ} (hM : 2 ≤ M) (tau : ℕ → ℝ)
    (htau : ∀ i, i + 2 < M → tau i < tau (i + 1)) (mean : ℕ → ℝ) {stdDev : ℕ → ℝ}
    (hstd : ∀ j < M, 0 < stdDev j) : transmitterErrorProb M tau mean stdDev < 1 := by
  rw [transmitterErrorProb_def]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsum_lt : (∑ j ∈ Finset.range M, symbolErrorProb M tau (mean j) (stdDev j) j) <
      ∑ _ ∈ Finset.range M, (1 : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (by omega)) fun j hj ↦ ?_
    have hjM : j < M := Finset.mem_range.1 hj
    exact symbolErrorProb_lt_one hM hjM tau htau (mean j) (hstd j hjM)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum_lt
  calc
    (1 / (M : ℝ)) * ∑ j ∈ Finset.range M, symbolErrorProb M tau (mean j) (stdDev j) j
      < (1 / (M : ℝ)) * (M : ℝ) := mul_lt_mul_of_pos_left hsum_lt (one_div_pos.2 hM_pos)
    _ = 1 := one_div_mul_cancel hM_pos.ne'

/-- Network-wide average symbol error probability $P_e = \frac{1}{K} \sum_{k=1}^{K} P_{e, k}$
across $K$ transmitters. -/
def totalErrorProb (K M : ℕ) (tau : ℕ → ℝ) (mean stdDev : ℕ → ℕ → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, transmitterErrorProb M tau (mean k) (stdDev k)

/-- Defining formula for `totalErrorProb`. -/
theorem totalErrorProb_def (K M : ℕ) (tau : ℕ → ℝ) (mean stdDev : ℕ → ℕ → ℝ) :
    totalErrorProb K M tau mean stdDev =
      (1 / (K : ℝ)) *
        ∑ k ∈ Finset.Icc 1 K, transmitterErrorProb M tau (mean k) (stdDev k) := by rfl

/-- For a single-transmitter network ($K = 1$), the total error probability equals the first
transmitter's error probability. -/
@[simp, grind =]
theorem totalErrorProb_one (M : ℕ) (tau : ℕ → ℝ) (mean stdDev : ℕ → ℕ → ℝ) :
    totalErrorProb 1 M tau mean stdDev = transmitterErrorProb M tau (mean 1) (stdDev 1) := by
  simp [totalErrorProb_def]

/-- For $K \ge 1$ transmitters and $M \ge 2$, the network-wide total error probability is strictly
positive. -/
theorem totalErrorProb_pos {K M : ℕ} (hK : 1 ≤ K) (hM : 2 ≤ M) (tau : ℕ → ℝ)
    (mean stdDev : ℕ → ℕ → ℝ) : 0 < totalErrorProb K M tau mean stdDev := by
  rw [totalErrorProb_def]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  exact mul_pos (one_div_pos.2 hK_pos)
    (Finset.sum_pos (fun k _ ↦ transmitterErrorProb_pos hM tau (mean k) (stdDev k))
      (Finset.nonempty_Icc.2 hK))

/-- For $K \ge 1$ transmitters, $M \ge 2$, strictly ordered thresholds, and positive noise
standard deviations across all transmitters and symbols, the network-wide total error probability
is strictly less than $1$. -/
theorem totalErrorProb_lt_one {K M : ℕ} (hK : 1 ≤ K) (hM : 2 ≤ M) (tau : ℕ → ℝ)
    (htau : ∀ i, i + 2 < M → tau i < tau (i + 1)) (mean : ℕ → ℕ → ℝ) {stdDev : ℕ → ℕ → ℝ}
    (hstd : ∀ k ∈ Finset.Icc 1 K, ∀ j < M, 0 < stdDev k j) :
    totalErrorProb K M tau mean stdDev < 1 := by
  rw [totalErrorProb_def]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hsum_lt : (∑ k ∈ Finset.Icc 1 K, transmitterErrorProb M tau (mean k) (stdDev k)) <
      ∑ _ ∈ Finset.Icc 1 K, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.2 hK) fun k hk ↦
      transmitterErrorProb_lt_one hM tau htau (mean k) (hstd k hk)
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at hsum_lt
  calc
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, transmitterErrorProb M tau (mean k) (stdDev k)
      < (1 / (K : ℝ)) * (K : ℝ) := mul_lt_mul_of_pos_left hsum_lt (one_div_pos.2 hK_pos)
    _ = 1 := one_div_mul_cancel hK_pos.ne'

end Papers.arxiv_2310_13991

end
