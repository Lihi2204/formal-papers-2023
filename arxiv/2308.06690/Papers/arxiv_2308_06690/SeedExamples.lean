module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibsankar Das, Adrish Banerjee, Udaya
   Parampalli, "Two-Dimensional Z-Complementary Array Quads with Low Column Sequence PMEPRs",
   arXiv:2308.06690 (v1), https://arxiv.org/abs/2308.06690. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06690.ColumnPMEPR

/-!
# Table I, Examples 2 and 3, Figures 2–5, and Concrete Seed ZCP Witnesses

This module completes the formalization of Shibsankar Das, Adrish Banerjee, and Udaya Parampalli,
*"Two-Dimensional $Z$-Complementary Array Quads with Low Column Sequence PMEPRs"*
(`arXiv:2308.06690v1`), covering Table I, Example 2
(`\label{example2:2d:zcaq}` and Figs. 2–3), Example 3 (`\label{example3:2d:pmepr}` and Figs. 4–5),
and a concrete $(14, 8)$-ZCP witness for Proposition 3 (`IsXieSunZCP 0`), all on canonical
`InformationTheory.GolayComplementary` and `InformationTheory.IsZComplementaryPair` carriers with
arbitrary `(f₀ df : ℝ)`.

## Main declarations

- `Papers.arxiv_2308_06690.intCastSeq1D`, `Papers.arxiv_2308_06690.aperiodicAutoCorrInt1D`,
  `Papers.arxiv_2308_06690.aperiodicAutoCorr_intCastSeq1D`,
  `Papers.arxiv_2308_06690.isGolayComplementaryPair_intCastSeq1D_of_int`,
  `Papers.arxiv_2308_06690.isZComplementaryPair_intCastSeq1D_of_int`: decidable integer 1D
  aperiodic autocorrelation bridge into $\mathbb{C}^N$ for certifying binary 1D-GCPs and 1D-ZCPs.
- `Papers.arxiv_2308_06690.table1_proposed_binary_gcp`,
  `Papers.arxiv_2308_06690.table1_proposed_complex_gcp`: Table I proposed parameter families of
  $q$-phase 2D-ZCAQs of set size $4$, array size $L \times N$, and 2D-ZCZ width $Z \times N$.
- `Papers.arxiv_2308_06690.example2A`, `Papers.arxiv_2308_06690.example2B`,
  `Papers.arxiv_2308_06690.example2X`, `Papers.arxiv_2308_06690.example2Y`,
  `Papers.arxiv_2308_06690.isLiuParampalliGuanZCP_example2AB`,
  `Papers.arxiv_2308_06690.isGolayComplementaryPair_example2XY`,
  `Papers.arxiv_2308_06690.is2DZCAQ_example2`,
  `Papers.arxiv_2308_06690.example2_sum_aperiodicAutoCorr2D_profile`,
  `Papers.arxiv_2308_06690.example2_column_pmepr_bound`: Example 2
  and Figs. 2–3 ($24 \times 32$ binary 2D-ZCAQ with $16 \times 32$ ZCZ width and column PMEPR
  $\le 2 + 4/3$).
- `Papers.arxiv_2308_06690.example3A`, `Papers.arxiv_2308_06690.example3B`,
  `Papers.arxiv_2308_06690.example3X`, `Papers.arxiv_2308_06690.example3Y`,
  `Papers.arxiv_2308_06690.isAdhikaryEtAlZCP_example3AB`,
  `Papers.arxiv_2308_06690.isGolayComplementaryPair_example3XY`,
  `Papers.arxiv_2308_06690.is2DZCAQ_example3`,
  `Papers.arxiv_2308_06690.example3_sum_aperiodicAutoCorr2D_outOfZone`,
  `Papers.arxiv_2308_06690.example3_column_pmepr_bound`: Example 3
  and Figs. 4–5 ($18 \times 26$ binary 2D-ZCAQ with $13 \times 26$ ZCZ width and column PMEPR
  $< 4$).
- `Papers.arxiv_2308_06690.xieSun0A`, `Papers.arxiv_2308_06690.xieSun0B`,
  `Papers.arxiv_2308_06690.isXieSunZCP_zero`,
  `Papers.arxiv_2308_06690.xieSun0_2DZCAQ_and_column_pmepr_bound`: concrete binary $(14, 8)$-ZCP
  witness for Proposition 3 (`IsXieSunZCP 0`) and its $14 \times 32$ binary 2D-ZCAQ with column
  sequence PMEPR $\le 2 + 12/7$.

## Source correspondence

- `2D-ZCAQ.tex`:
  - Table I (`\label{table:comparison:2D:ZCAQs}`, lines 236–268): `table1_proposed_binary_gcp`,
    `table1_proposed_complex_gcp`.
  - Example 2 (`\label{example2:2d:zcaq}`, lines 355–361) and Figures 2–3
    (`\label{fig:2D-AACF:sum:2d:zcaq:exxam2}`,
    lines 341–354): `isLiuParampalliGuanZCP_example2AB`, `isGolayComplementaryPair_example2XY`,
    `is2DZCAQ_example2`, `example2_sum_aperiodicAutoCorr2D_profile`, `example2_column_pmepr_bound`.
  - Example 3 (`\label{example3:2d:pmepr}`, lines 384–390) and Figures 4–5
    (`\label{fig:2D-AACF:sum:2d:exxam3}`, lines 411–424):
    `isAdhikaryEtAlZCP_example3AB`, `isGolayComplementaryPair_example3XY`, `is2DZCAQ_example3`,
    `example3_sum_aperiodicAutoCorr2D_outOfZone`, `example3_column_pmepr_bound`.
  - Proposition 3 witness (lines 392–410): `isXieSunZCP_zero`,
    `xieSun0_2DZCAQ_and_column_pmepr_bound`.

## Formalization Notes

See `README.md#formalization-notes`. Note that the plotted numerical maxima cited in Examples 2
and 3 (`3.197`/`2.851` and `2.797`/`2.706`) are discrete-grid MATLAB plot samples rather than exact
continuous-time suprema, while the analytical upper bounds proved in Propositions 1–3 (`2 + 4/3`,
`< 4`, `2 + 12/7`) hold unconditionally for all `(f₀, df)`.
-/

public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2308_06690

/-! ### Integer Sequence Correlation Bridge for Binary Sequences -/

section IntCorrelationBridge

/-- Embed an integer-valued 1D sequence $x \in \mathbb{Z}^N$ into $\mathbb{C}^N$. -/
def intCastSeq1D {N : ℕ} (x : Fin N → ℤ) : Fin N → ℂ :=
  fun j ↦ (x j : ℂ)

/-- Simp lemma for `intCastSeq1D`. -/
@[simp]
theorem intCastSeq1D_apply {N : ℕ} (x : Fin N → ℤ) (j : Fin N) :
    intCastSeq1D x j = (x j : ℂ) := by rfl

/-- Computable integer 1D aperiodic autocorrelation for an integer sequence $x \in \mathbb{Z}^N$. -/
def aperiodicAutoCorrInt1D {N : ℕ} (x : Fin N → ℤ) (τ : ℤ) : ℤ :=
  if 0 ≤ τ then
    ∑ j : Fin N,
      if h : j.val + τ.natAbs < N then x j * x ⟨j.val + τ.natAbs, h⟩ else 0
  else
    ∑ j : Fin N,
      if h : j.val + τ.natAbs < N then x ⟨j.val + τ.natAbs, h⟩ * x j else 0

/-- The complex 1D aperiodic autocorrelation of `intCastSeq1D x` is the integer cast of
`aperiodicAutoCorrInt1D x`. -/
theorem aperiodicAutoCorr_intCastSeq1D {N : ℕ} (x : Fin N → ℤ) (τ : ℤ) :
    aperiodicAutoCorr (intCastSeq1D x) τ = (aperiodicAutoCorrInt1D x τ : ℂ) := by
  rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_sum_ite, aperiodicAutoCorrInt1D]
  split_ifs with hτ
  · push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hna : (τ.natAbs : ℤ) = τ := Int.natAbs_of_nonneg hτ
    by_cases hlt : j.val + τ.natAbs < N
    · simp only [hlt, ↓reduceDIte, Int.cast_mul]
      rw [Finset.sum_eq_single ⟨j.val + τ.natAbs, hlt⟩]
      · have heq : ((⟨j.val + τ.natAbs, hlt⟩ : Fin N).val : ℤ) - (j.val : ℤ) = τ := by
          dsimp
          omega
        rw [ite_eq_left heq, intCastSeq1D_apply, intCastSeq1D_apply, star_intCast]
      · intro k _ hne
        have hne' : ¬ ((k.val : ℤ) - (j.val : ℤ) = τ) := by
          intro h; apply hne; ext; dsimp; omega
        exact ite_eq_right hne'
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hlt, ↓reduceDIte, Int.cast_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne' : ¬ ((k.val : ℤ) - (j.val : ℤ) = τ) := by omega
      exact ite_eq_right hne'
  · push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hna : (τ.natAbs : ℤ) = -τ := Int.ofNat_natAbs_of_nonpos (by omega)
    by_cases hlt : j.val + τ.natAbs < N
    · simp only [hlt, ↓reduceDIte, Int.cast_mul]
      rw [Finset.sum_eq_single ⟨j.val + τ.natAbs, hlt⟩]
      · have heq : (j.val : ℤ) - ((⟨j.val + τ.natAbs, hlt⟩ : Fin N).val : ℤ) = τ := by
          dsimp
          omega
        rw [ite_eq_left heq, intCastSeq1D_apply, intCastSeq1D_apply, star_intCast]
      · intro k _ hne
        have hne' : ¬ ((j.val : ℤ) - (k.val : ℤ) = τ) := by
          intro h; apply hne; ext; dsimp; omega
        exact ite_eq_right hne'
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hlt, ↓reduceDIte, Int.cast_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne' : ¬ ((j.val : ℤ) - (k.val : ℤ) = τ) := by omega
      exact ite_eq_right hne'

/-- The sum of complex 1D-AACFs of two integer-cast sequences is the integer cast of the sum of
their integer 1D-AACFs. -/
theorem aperiodicAutoCorr_add_intCastSeq1D {N : ℕ} (a b : Fin N → ℤ) (τ : ℤ) :
    aperiodicAutoCorr (intCastSeq1D a) τ + aperiodicAutoCorr (intCastSeq1D b) τ =
      ((aperiodicAutoCorrInt1D a τ + aperiodicAutoCorrInt1D b τ : ℤ) : ℂ) := by
  rw [aperiodicAutoCorr_intCastSeq1D, aperiodicAutoCorr_intCastSeq1D, Int.cast_add]

/-- Helper transferring an integer 1D-AACF sum equality to $\mathbb{C}$. -/
theorem aperiodicAutoCorr_add_intCastSeq1D_eq {N : ℕ} (a b : Fin N → ℤ) (τ c : ℤ)
    (h : aperiodicAutoCorrInt1D a τ + aperiodicAutoCorrInt1D b τ = c) :
    aperiodicAutoCorr (intCastSeq1D a) τ + aperiodicAutoCorr (intCastSeq1D b) τ =
      (c : ℂ) := by
  rw [aperiodicAutoCorr_add_intCastSeq1D, h]

/-- Helper transferring a vanishing integer 1D-AACF sum to $\mathbb{C}$. -/
theorem aperiodicAutoCorr_add_intCastSeq1D_eq_zero {N : ℕ} (a b : Fin N → ℤ) (τ : ℤ)
    (h : aperiodicAutoCorrInt1D a τ + aperiodicAutoCorrInt1D b τ = 0) :
    aperiodicAutoCorr (intCastSeq1D a) τ + aperiodicAutoCorr (intCastSeq1D b) τ = 0 := by
  rw [aperiodicAutoCorr_add_intCastSeq1D, h, Int.cast_zero]

/-- Every $\pm 1$-valued integer sequence embeds as a binary ($2$-phase) complex sequence. -/
theorem isQarySequence_two_intCastSeq1D {N : ℕ} (x : Fin N → ℤ)
    (hx : ∀ j : Fin N, x j = 1 ∨ x j = -1) :
    IsQarySequence 2 N (intCastSeq1D x) := by
  rw [isQarySequence_iff_pow_eq_one (by omega)]
  intro j
  rcases hx j with h | h <;> simp [intCastSeq1D_apply, h]

/-- Every $\pm 1$-valued integer sequence embeds as a unimodular complex sequence. -/
theorem isConstantUnitNorm_intCastSeq1D {N : ℕ} (x : Fin N → ℤ)
    (hx : ∀ j : Fin N, x j = 1 ∨ x j = -1) :
    IsConstantUnitNorm (intCastSeq1D x) :=
  (isQarySequence_two_intCastSeq1D x hx).isConstantUnitNorm

/-- Decidable integer criterion for a pair of $\pm 1$ sequences to form a 1D-GCP. -/
theorem isGolayComplementaryPair_intCastSeq1D_of_int {N : ℕ} (x y : Fin N → ℤ)
    (hcorr : ∀ τ ∈ Finset.Ico (1 : ℤ) (N : ℤ),
      aperiodicAutoCorrInt1D x τ + aperiodicAutoCorrInt1D y τ = 0) :
    IsGolayComplementaryPair (intCastSeq1D x) (intCastSeq1D y) := by
  rw [isGolayComplementaryPair_iff_pos]
  intro τ h0 hlt
  have hmem : (τ : ℤ) ∈ Finset.Ico (1 : ℤ) (N : ℤ) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  exact aperiodicAutoCorr_add_intCastSeq1D_eq_zero x y (τ : ℤ) (hcorr (τ : ℤ) hmem)

/-- Decidable integer criterion for a pair of $\pm 1$ sequences to form a 1D $(L, Z)$-ZCP. -/
theorem isZComplementaryPair_intCastSeq1D_of_int {L Z : ℕ} (a b : Fin L → ℤ)
    (hcorr : ∀ τ ∈ Finset.Ico (1 : ℤ) (Z : ℤ),
      aperiodicAutoCorrInt1D a τ + aperiodicAutoCorrInt1D b τ = 0) :
    InformationTheory.IsZComplementaryPair L Z (intCastSeq1D a) (intCastSeq1D b) := by
  refine isZComplementaryPair_of_pos_golay fun τ h0 hlt ↦ ?_
  have hmem : τ ∈ Finset.Ico (1 : ℤ) (Z : ℤ) := Finset.mem_Ico.mpr ⟨by omega, hlt⟩
  exact aperiodicAutoCorr_add_intCastSeq1D_eq_zero a b τ (hcorr τ hmem)

end IntCorrelationBridge

/-! ### Table I: Proposed Parameter Families -/

section TableI

/-- **Table I, Proposed Family 1**:
Using a binary ($2$-phase) 1D-GCP $(\mathbf{x}, \mathbf{y})$ of admissible binary Golay length
$N = 2^\alpha 10^\beta 26^\gamma \ge 2$ (`IsBinaryGolayLength N`, hence also an admissible complex
Golay length) and a $q_1$-phase $(L, Z)$-ZCP $(\mathbf{a}, \mathbf{b})$ with $q_1 \ge 2$ and
$Z \le L$, the construction of Theorem 1 produces a $4$-array $q$-phase 2D-ZCAQ of size
$L \times N$ and 2D-ZCZ width $Z \times N$ with $q = \mathrm{lcm}(2, q_1) \ge 2$. -/
theorem table1_proposed_binary_gcp {L N Z q₁ : ℕ}
    (x y : Fin N → ℂ) (a b : Fin L → ℂ)
    (hN : IsBinaryGolayLength N) (hq₁ : 2 ≤ q₁) (hZL : Z ≤ L)
    (hxy : IsGolayComplementaryPair x y)
    (hab : InformationTheory.IsZComplementaryPair L Z a b)
    (hx : IsQarySequence 2 N x) (hy : IsQarySequence 2 N y)
    (ha : IsQarySequence q₁ L a) (hb : IsQarySequence q₁ L b) :
    IsComplexGolayLength N ∧ 2 ≤ Nat.lcm 2 q₁ ∧
    Is2DZCAQ L N Z N
      (constructedArray1 a x) (constructedArray2 b y)
      (constructedArray3 a y) (constructedArray4 b x) ∧
    IsQaryArray (Nat.lcm 2 q₁) L N (constructedArray1 a x) ∧
    IsQaryArray (Nat.lcm 2 q₁) L N (constructedArray2 b y) ∧
    IsQaryArray (Nat.lcm 2 q₁) L N (constructedArray3 a y) ∧
    IsQaryArray (Nat.lcm 2 q₁) L N (constructedArray4 b x) := by
  have hlcm2 : 2 ≤ Nat.lcm 2 q₁ :=
    Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) (Nat.dvd_lcm_left 2 q₁)
  exact ⟨hN.isComplexGolayLength, hlcm2,
    theore_2_2D_ZCAQ hZL hx.isConstantUnitNorm hy.isConstantUnitNorm
      ha.isConstantUnitNorm hb.isConstantUnitNorm hxy hab,
    isQaryArray_constructedArrays_lcm (by omega) (by omega) hN.two_le hx hy ha hb hxy⟩

/-- **Table I, Proposed Family 2**:
Using a $q_0$-phase 1D-GCP $(\mathbf{x}, \mathbf{y})$ of length $N \ge 2$ ($q_0 \ge 1$) and a
$q_1$-phase $(L, Z)$-ZCP $(\mathbf{a}, \mathbf{b})$ ($q_1 \ge 1$, $Z \le L$), the construction of
Theorem 1 produces a $4$-array $q$-phase 2D-ZCAQ of size $L \times N$ and 2D-ZCZ width
$Z \times N$ with $q = \mathrm{lcm}(q_0, q_1) \ge 2$ (evenness of $q$ holds automatically from the
seed 1D-GCP). -/
theorem table1_proposed_complex_gcp {L N Z q₀ q₁ : ℕ}
    (x y : Fin N → ℂ) (a b : Fin L → ℂ)
    (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) (hN : 2 ≤ N) (hZL : Z ≤ L)
    (hxy : IsGolayComplementaryPair x y)
    (hab : InformationTheory.IsZComplementaryPair L Z a b)
    (hx : IsQarySequence q₀ N x) (hy : IsQarySequence q₀ N y)
    (ha : IsQarySequence q₁ L a) (hb : IsQarySequence q₁ L b) :
    2 ≤ Nat.lcm q₀ q₁ ∧
    Is2DZCAQ L N Z N
      (constructedArray1 a x) (constructedArray2 b y)
      (constructedArray3 a y) (constructedArray4 b x) ∧
    IsQaryArray (Nat.lcm q₀ q₁) L N (constructedArray1 a x) ∧
    IsQaryArray (Nat.lcm q₀ q₁) L N (constructedArray2 b y) ∧
    IsQaryArray (Nat.lcm q₀ q₁) L N (constructedArray3 a y) ∧
    IsQaryArray (Nat.lcm q₀ q₁) L N (constructedArray4 b x) := by
  have heven0 : Even q₀ := even_of_isGolayComplementaryPair_isQarySequence hq₀ hN hx hy hxy
  have h2dvd : 2 ∣ Nat.lcm q₀ q₁ := dvd_trans (even_iff_two_dvd.mp heven0) (Nat.dvd_lcm_left q₀ q₁)
  have hlcm2 : 2 ≤ Nat.lcm q₀ q₁ := Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) h2dvd
  exact ⟨hlcm2,
    theore_2_2D_ZCAQ hZL hx.isConstantUnitNorm hy.isConstantUnitNorm
      ha.isConstantUnitNorm hb.isConstantUnitNorm hxy hab,
    isQaryArray_constructedArrays_lcm hq₀ hq₁ hN hx hy ha hb hxy⟩

end TableI

/-! ### Example 2 (`\label{example2:2d:zcaq}`, $24 \times 32$ Binary 2D-ZCAQ and Figures 2–3) -/

section Example2

/-- Integer representation of the binary $(24, 16)$-ZCP sequence
$\mathbf{a} = [+-+-++-------++-+-+-++--]$ from Example 2. -/
def example2AInt : Fin 24 → ℤ :=
  ![1, -1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1]

/-- Integer representation of the binary $(24, 16)$-ZCP sequence
$\mathbf{b} = [-++-----++--+-+--++-----]$ from Example 2. -/
def example2BInt : Fin 24 → ℤ :=
  ![-1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1]

/-- Integer representation of the length-$32$ binary GCP sequence
$\mathbf{x} = [+++++-+---+++--+++--+--+----+-+-]$ from Example 2. -/
def example2XInt : Fin 32 → ℤ :=
  ![1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1,
    1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1]

/-- Integer representation of the length-$32$ binary GCP sequence
$\mathbf{y} = [-----+-+++---++-++--+--+----+-+-]$ from Example 2. -/
def example2YInt : Fin 32 → ℤ :=
  ![-1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1,
    1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1]

/-- Complex $(24, 16)$-ZCP sequence $\mathbf{a} \in \mathbb{C}^{24}$ from Example 2. -/
def example2A : Fin 24 → ℂ := intCastSeq1D example2AInt

/-- Complex $(24, 16)$-ZCP sequence $\mathbf{b} \in \mathbb{C}^{24}$ from Example 2. -/
def example2B : Fin 24 → ℂ := intCastSeq1D example2BInt

/-- Complex length-$32$ GCP sequence $\mathbf{x} \in \mathbb{C}^{32}$ from Example 2. -/
def example2X : Fin 32 → ℂ := intCastSeq1D example2XInt

/-- Complex length-$32$ GCP sequence $\mathbf{y} \in \mathbb{C}^{32}$ from Example 2. -/
def example2Y : Fin 32 → ℂ := intCastSeq1D example2YInt

/-- $N = 32 = 2^5$ is an admissible binary Golay sequence length. -/
theorem isBinaryGolayLength_32 : IsBinaryGolayLength 32 := by
  rw [isBinaryGolayLength_iff]
  exact ⟨5, 0, 0, by omega, by norm_num⟩

/-- Example 2 sequence $\mathbf{a}$ is a binary ($2$-phase) sequence. -/
theorem isQarySequence_example2A : IsQarySequence 2 24 example2A :=
  isQarySequence_two_intCastSeq1D example2AInt (by decide)

/-- Example 2 sequence $\mathbf{b}$ is a binary ($2$-phase) sequence. -/
theorem isQarySequence_example2B : IsQarySequence 2 24 example2B :=
  isQarySequence_two_intCastSeq1D example2BInt (by decide)

/-- Example 2 sequence $\mathbf{x}$ is a binary ($2$-phase) sequence. -/
theorem isQarySequence_example2X : IsQarySequence 2 32 example2X :=
  isQarySequence_two_intCastSeq1D example2XInt (by decide)

/-- Example 2 sequence $\mathbf{y}$ is a binary ($2$-phase) sequence. -/
theorem isQarySequence_example2Y : IsQarySequence 2 32 example2Y :=
  isQarySequence_two_intCastSeq1D example2YInt (by decide)

/-- Verification that $(\mathbf{x}, \mathbf{y})$ in Example 2 is a length-$32$ Golay complementary
pair. -/
theorem isGolayComplementaryPair_example2XY :
    IsGolayComplementaryPair example2X example2Y :=
  isGolayComplementaryPair_intCastSeq1D_of_int example2XInt example2YInt (by decide)

/-- Out-of-zone 1D-AACF sum of $(\mathbf{a}, \mathbf{b})$ at shifts $\tau = \pm 16$ in Example 2:
$\rho_{\mathbf{a}}(16) + \rho_{\mathbf{b}}(16) = 16$ and
$\rho_{\mathbf{a}}(-16) + \rho_{\mathbf{b}}(-16) = 16$. -/
theorem example2AB_aperiodicAutoCorr_add_16 :
    (aperiodicAutoCorr example2A 16 + aperiodicAutoCorr example2B 16 = 16) ∧
      (aperiodicAutoCorr example2A (-16) + aperiodicAutoCorr example2B (-16) = 16) := by
  refine ⟨?_, ?_⟩
  · simpa [example2A, example2B] using
      aperiodicAutoCorr_add_intCastSeq1D_eq example2AInt example2BInt 16 16 (by decide)
  · simpa [example2A, example2B] using
      aperiodicAutoCorr_add_intCastSeq1D_eq example2AInt example2BInt (-16) 16 (by decide)

/-- Complete 1D-AACF sum profile of $(\mathbf{a}, \mathbf{b})$ in Example 2 across all nonzero
shifts: $\rho_{\mathbf{a}}(\tau) + \rho_{\mathbf{b}}(\tau) = 0$ for every $\tau \ne 0$ with
$|\tau| \ne 16$. -/
theorem example2AB_aperiodicAutoCorr_add_eq_zero {τ : ℤ} (h0 : τ ≠ 0) (h16 : |τ| ≠ 16) :
    aperiodicAutoCorr example2A τ + aperiodicAutoCorr example2B τ = 0 := by
  by_cases hlt : |τ| < 24
  · have hbounds : -23 ≤ τ ∧ τ ≤ 23 := by
      rw [abs_lt] at hlt
      omega
    have hne16 : τ ≠ 16 ∧ τ ≠ -16 := by
      constructor <;> · rintro rfl; norm_num at h16
    have hmem : τ ∈ (((Finset.Icc (-23 : ℤ) 23).erase 0).erase 16).erase (-16) := by
      simp only [Finset.mem_erase, Finset.mem_Icc]
      exact ⟨hne16.2, hne16.1, h0, hbounds.1, hbounds.2⟩
    have hdec : ∀ s ∈ (((Finset.Icc (-23 : ℤ) 23).erase 0).erase 16).erase (-16),
        aperiodicAutoCorrInt1D example2AInt s + aperiodicAutoCorrInt1D example2BInt s = 0 := by
      decide
    exact aperiodicAutoCorr_add_intCastSeq1D_eq_zero example2AInt example2BInt τ (hdec τ hmem)
  · have hge : (24 : ℤ) ≤ |τ| := by omega
    rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
      aperiodicCrossCorr_eq_zero_of_abs_le _ _ hge,
      aperiodicCrossCorr_eq_zero_of_abs_le _ _ hge, add_zero]

/-- Verification that $(\mathbf{a}, \mathbf{b})$ in Example 2 satisfies `IsLiuParampalliGuanZCP 3`
($L = 3 \cdot 2^3 = 24$, $Z = 2^4 = 16$, eq. (21) of `arXiv:2308.06690v1`). -/
theorem isLiuParampalliGuanZCP_example2AB :
    IsLiuParampalliGuanZCP 3 example2A example2B := by
  rw [isLiuParampalliGuanZCP_iff]
  refine ⟨isQarySequence_example2A.isConstantUnitNorm,
    isQarySequence_example2B.isConstantUnitNorm, ?_, ?_, ?_⟩
  · simpa [example2A, example2B] using
      aperiodicAutoCorr_add_intCastSeq1D_eq example2AInt example2BInt 0 48 (by decide)
  · intro τ hτ
    have h16 : |τ| = 16 := by simpa using hτ
    have hcases : τ = 16 ∨ τ = -16 := abs_eq (by norm_num) |>.mp h16
    left
    rcases hcases with rfl | rfl
    · simpa using example2AB_aperiodicAutoCorr_add_16.1
    · simpa using example2AB_aperiodicAutoCorr_add_16.2
  · intro τ h0 h16
    exact example2AB_aperiodicAutoCorr_add_eq_zero h0 (by simpa using h16)

/-- Verification that $(\mathbf{a}, \mathbf{b})$ in Example 2 is a binary $(24, 16)$-ZCP. -/
theorem isZComplementaryPair_example2AB :
    InformationTheory.IsZComplementaryPair 24 16 example2A example2B :=
  isLiuParampalliGuanZCP_example2AB.isZCP

/-- The four $24 \times 32$ binary arrays $\mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3, \mathbf{X}_4$
constructed in Example 2. -/
def example2Array1 : Matrix (Fin 24) (Fin 32) ℂ := constructedArray1 example2A example2X

/-- Array $\mathbf{X}_2 = \mathbf{b}^T \cdot \mathbf{y}$ from Example 2. -/
def example2Array2 : Matrix (Fin 24) (Fin 32) ℂ := constructedArray2 example2B example2Y

/-- Array $\mathbf{X}_3 = -\mathbf{a}^T \cdot \tilde{\mathbf{y}}$ from Example 2. -/
def example2Array3 : Matrix (Fin 24) (Fin 32) ℂ := constructedArray3 example2A example2Y

/-- Array $\mathbf{X}_4 = \mathbf{b}^T \cdot \tilde{\mathbf{x}}$ from Example 2. -/
def example2Array4 : Matrix (Fin 24) (Fin 32) ℂ := constructedArray4 example2B example2X

/-- The four $24 \times 32$ arrays of Example 2 form a binary ($2$-phase) 2D-ZCAQ with 2D-ZCZ width
$16 \times 32$. -/
theorem is2DZCAQ_example2 :
    Is2DZCAQ 24 32 16 32 example2Array1 example2Array2 example2Array3 example2Array4 :=
  theore_2_2D_ZCAQ (by omega)
    isQarySequence_example2X.isConstantUnitNorm isQarySequence_example2Y.isConstantUnitNorm
    isQarySequence_example2A.isConstantUnitNorm isQarySequence_example2B.isConstantUnitNorm
    isGolayComplementaryPair_example2XY isZComplementaryPair_example2AB

/-- All four arrays in Example 2 are binary ($2$-phase) arrays ($\mathrm{lcm}(2, 2) = 2$). -/
theorem isQaryArray_example2Arrays :
    IsQaryArray 2 24 32 example2Array1 ∧ IsQaryArray 2 24 32 example2Array2 ∧
      IsQaryArray 2 24 32 example2Array3 ∧ IsQaryArray 2 24 32 example2Array4 :=
  isQaryArray_constructedArrays_lcm (by omega) (by omega) (by omega)
    isQarySequence_example2X isQarySequence_example2Y
    isQarySequence_example2A isQarySequence_example2B
    isGolayComplementaryPair_example2XY

/-- **Figure 2**: Complete 2D-AACF sum profile of the
$24 \times 32$ 2D-ZCAQ in Example 2 across all shifts $(\tau_1, \tau_2)$:
- $3072$ at $(\tau_1, \tau_2) = (0, 0)$,
- $1024$ at $(\tau_1, \tau_2) = (\pm 16, 0)$, and
- $0$ at every other shift $(\tau_1, \tau_2) \in \mathbb{Z}^2$. -/
theorem example2_sum_aperiodicAutoCorr2D_profile (τ₁ τ₂ : ℤ) :
    aperiodicAutoCorr2D example2Array1 τ₁ τ₂ +
      aperiodicAutoCorr2D example2Array2 τ₁ τ₂ +
      aperiodicAutoCorr2D example2Array3 τ₁ τ₂ +
      aperiodicAutoCorr2D example2Array4 τ₁ τ₂ =
    if τ₂ = 0 then
      if τ₁ = 0 then 3072
      else if τ₁ = 16 ∨ τ₁ = -16 then 1024
      else 0
    else 0 := by
  have hx := isQarySequence_example2X.isConstantUnitNorm
  have hy := isQarySequence_example2Y.isConstantUnitNorm
  have ha := isQarySequence_example2A.isConstantUnitNorm
  have hb := isQarySequence_example2B.isConstantUnitNorm
  rw [example2Array1, example2Array2, example2Array3, example2Array4,
    sum_aperiodicAutoCorr2D_constructedArrays]
  by_cases hτ2 : τ₂ = 0
  · subst hτ2
    simp only [↓reduceIte, hx.aperiodicAutoCorr_zero, hy.aperiodicAutoCorr_zero]
    by_cases hτ1 : τ₁ = 0
    · subst hτ1
      simp only [↓reduceIte, ha.aperiodicAutoCorr_zero, hb.aperiodicAutoCorr_zero]
      norm_num
    · simp only [hτ1, ↓reduceIte]
      by_cases h16 : τ₁ = 16 ∨ τ₁ = -16
      · simp only [h16, ↓reduceIte]
        rcases h16 with rfl | rfl
        · rw [example2AB_aperiodicAutoCorr_add_16.1]
          norm_num
        · rw [example2AB_aperiodicAutoCorr_add_16.2]
          norm_num
      · simp only [h16, ↓reduceIte]
        have habs16 : |τ₁| ≠ 16 := by
          intro h
          exact h16 (abs_eq (by norm_num) |>.mp h)
        rw [example2AB_aperiodicAutoCorr_add_eq_zero hτ1 habs16, zero_mul]
  · simp only [hτ2, ↓reduceIte]
    rw [isGolayComplementaryPair_example2XY τ₂ hτ2, mul_zero]

/-- **Figure 3 and Proposition 1 instantiated on Example 2**:
Every column sequence of $\mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3, \mathbf{X}_4$ in Example 2 has
column PMEPR bounded above by $2 + 4/3 = 10/3$ for arbitrary $(f_0, \Delta f)$. -/
theorem example2_column_pmepr_bound (f₀ df : ℝ) (j : Fin 32) :
    pmepr f₀ df (colSeq example2Array1 j) ≤ 2 + 4 / 3 ∧
      pmepr f₀ df (colSeq example2Array2 j) ≤ 2 + 4 / 3 ∧
      pmepr f₀ df (colSeq example2Array3 j) ≤ 2 + 4 / 3 ∧
      pmepr f₀ df (colSeq example2Array4 j) ≤ 2 + 4 / 3 :=
  prop_pmepr_3_33 f₀ df
    isQarySequence_example2X.isConstantUnitNorm isQarySequence_example2Y.isConstantUnitNorm
    isLiuParampalliGuanZCP_example2AB j

end Example2

/-! ### Example 3 (`\label{example3:2d:pmepr}`, $18 \times 26$ Binary 2D-ZCAQ and Figures 4–5) -/

section Example3

/-- Integer representation of the binary $(18, 13)$-ZCP sequence
$\mathbf{a} = [-+++-++-+-+---+++-]$ from Example 3. -/
def example3AInt : Fin 18 → ℤ :=
  ![-1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1]

/-- Integer representation of the binary $(18, 13)$-ZCP sequence
$\mathbf{b} = [++++---+--+--+----]$ from Example 3. -/
def example3BInt : Fin 18 → ℤ :=
  ![1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1]

/-- Integer representation of the length-$26$ binary GCP sequence
$\mathbf{x} = [++++-++--+-+-+--+-+++--+++]$ from Example 3. -/
def example3XInt : Fin 26 → ℤ :=
  ![1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1]

/-- Integer representation of the length-$26$ binary GCP sequence
$\mathbf{y} = [++++-++--+-+++++-+---++---]$ from Example 3. -/
def example3YInt : Fin 26 → ℤ :=
  ![1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, -1, -1]

/-- Complex $(18, 13)$-ZCP sequence $\mathbf{a} \in \mathbb{C}^{18}$ from Example 3. -/
def example3A : Fin 18 → ℂ := intCastSeq1D example3AInt

/-- Complex $(18, 13)$-ZCP sequence $\mathbf{b} \in \mathbb{C}^{18}$ from Example 3. -/
def example3B : Fin 18 → ℂ := intCastSeq1D example3BInt

/-- Complex length-$26$ GCP sequence $\mathbf{x} \in \mathbb{C}^{26}$ from Example 3. -/
def example3X : Fin 26 → ℂ := intCastSeq1D example3XInt

/-- Complex length-$26$ GCP sequence $\mathbf{y} \in \mathbb{C}^{26}$ from Example 3. -/
def example3Y : Fin 26 → ℂ := intCastSeq1D example3YInt

/-- $N = 26 = 2^0 \cdot 10^0 \cdot 26^1$ is an admissible binary Golay sequence length. -/
theorem isBinaryGolayLength_26 : IsBinaryGolayLength 26 := by
  rw [isBinaryGolayLength_iff]
  exact ⟨0, 0, 1, by omega, by norm_num⟩

/-- Example 3 sequence $\mathbf{a}$ is a binary ($2$-phase) sequence. -/
theorem isQarySequence_example3A : IsQarySequence 2 18 example3A :=
  isQarySequence_two_intCastSeq1D example3AInt (by decide)

/-- Example 3 sequence $\mathbf{b}$ is a binary ($2$-phase) sequence. -/
theorem isQarySequence_example3B : IsQarySequence 2 18 example3B :=
  isQarySequence_two_intCastSeq1D example3BInt (by decide)

/-- Example 3 sequence $\mathbf{x}$ is a binary ($2$-phase) sequence. -/
theorem isQarySequence_example3X : IsQarySequence 2 26 example3X :=
  isQarySequence_two_intCastSeq1D example3XInt (by decide)

/-- Example 3 sequence $\mathbf{y}$ is a binary ($2$-phase) sequence. -/
theorem isQarySequence_example3Y : IsQarySequence 2 26 example3Y :=
  isQarySequence_two_intCastSeq1D example3YInt (by decide)

/-- Verification that $(\mathbf{x}, \mathbf{y})$ in Example 3 is a length-$26$ Golay complementary
pair. -/
theorem isGolayComplementaryPair_example3XY :
    IsGolayComplementaryPair example3X example3Y :=
  isGolayComplementaryPair_intCastSeq1D_of_int example3XInt example3YInt (by decide)

/-- Out-of-zone 1D-AACF sums of $(\mathbf{a}, \mathbf{b})$ in Example 3 at shifts
$\tau = 13, 14, 15, 16, 17$:
$\rho_{\mathbf{a}}(13) + \rho_{\mathbf{b}}(13) = 4$,
$\rho_{\mathbf{a}}(\tau) + \rho_{\mathbf{b}}(\tau) = -4$ for $\tau \in \{14, 15, 16\}$, and
$\rho_{\mathbf{a}}(17) + \rho_{\mathbf{b}}(17) = 0$. -/
theorem example3AB_aperiodicAutoCorr_outOfZone :
    (aperiodicAutoCorr example3A 13 + aperiodicAutoCorr example3B 13 = 4) ∧
      (aperiodicAutoCorr example3A 14 + aperiodicAutoCorr example3B 14 = -4) ∧
      (aperiodicAutoCorr example3A 15 + aperiodicAutoCorr example3B 15 = -4) ∧
      (aperiodicAutoCorr example3A 16 + aperiodicAutoCorr example3B 16 = -4) ∧
      (aperiodicAutoCorr example3A 17 + aperiodicAutoCorr example3B 17 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [example3A, example3B] using
      aperiodicAutoCorr_add_intCastSeq1D_eq example3AInt example3BInt 13 4 (by decide)
  · simpa [example3A, example3B] using
      aperiodicAutoCorr_add_intCastSeq1D_eq example3AInt example3BInt 14 (-4) (by decide)
  · simpa [example3A, example3B] using
      aperiodicAutoCorr_add_intCastSeq1D_eq example3AInt example3BInt 15 (-4) (by decide)
  · simpa [example3A, example3B] using
      aperiodicAutoCorr_add_intCastSeq1D_eq example3AInt example3BInt 16 (-4) (by decide)
  · exact aperiodicAutoCorr_add_intCastSeq1D_eq_zero example3AInt example3BInt 17 (by decide)

/-- Verification that $(\mathbf{a}, \mathbf{b})$ in Example 3 satisfies `IsAdhikaryEtAlZCP 4`
($M = 4$, $N_0 = 8$, $L = 2 N_0 + 2 = 18$, $Z = 3 N_0 / 2 + 1 = 13$, eq. (24) of
`arXiv:2308.06690v1`). -/
theorem isAdhikaryEtAlZCP_example3AB :
    IsAdhikaryEtAlZCP 4 example3A example3B := by
  rw [isAdhikaryEtAlZCP_iff]
  refine ⟨isQarySequence_example3A.isConstantUnitNorm,
    isQarySequence_example3B.isConstantUnitNorm, ?_, ?_, ?_⟩
  · intro τ h0 hle
    have hmem : τ ∈ Finset.Icc (1 : ℤ) 12 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hdec : ∀ s ∈ Finset.Icc (1 : ℤ) 12,
        aperiodicAutoCorrInt1D example3AInt s + aperiodicAutoCorrInt1D example3BInt s = 0 := by
      decide
    exact aperiodicAutoCorr_add_intCastSeq1D_eq_zero example3AInt example3BInt τ (hdec τ hmem)
  · intro τ hgt hle
    have hcases : τ = 13 ∨ τ = 14 ∨ τ = 15 ∨ τ = 16 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · left; exact example3AB_aperiodicAutoCorr_outOfZone.1
    · right; exact example3AB_aperiodicAutoCorr_outOfZone.2.1
    · right; exact example3AB_aperiodicAutoCorr_outOfZone.2.2.1
    · right; exact example3AB_aperiodicAutoCorr_outOfZone.2.2.2.1
  · simpa using example3AB_aperiodicAutoCorr_outOfZone.2.2.2.2

/-- Verification that $(\mathbf{a}, \mathbf{b})$ in Example 3 is a binary $(18, 13)$-ZCP. -/
theorem isZComplementaryPair_example3AB :
    InformationTheory.IsZComplementaryPair 18 13 example3A example3B :=
  isAdhikaryEtAlZCP_example3AB.isZCP

/-- Array $\mathbf{X}_1 = \mathbf{a}^T \cdot \mathbf{x}$ ($18 \times 26$) from Example 3. -/
def example3Array1 : Matrix (Fin 18) (Fin 26) ℂ := constructedArray1 example3A example3X

/-- Array $\mathbf{X}_2 = \mathbf{b}^T \cdot \mathbf{y}$ ($18 \times 26$) from Example 3. -/
def example3Array2 : Matrix (Fin 18) (Fin 26) ℂ := constructedArray2 example3B example3Y

/-- Array $\mathbf{X}_3 = -\mathbf{a}^T \cdot \tilde{\mathbf{y}}$ ($18 \times 26$) from
Example 3. -/
def example3Array3 : Matrix (Fin 18) (Fin 26) ℂ := constructedArray3 example3A example3Y

/-- Array $\mathbf{X}_4 = \mathbf{b}^T \cdot \tilde{\mathbf{x}}$ ($18 \times 26$) from
Example 3. -/
def example3Array4 : Matrix (Fin 18) (Fin 26) ℂ := constructedArray4 example3B example3X

/-- The four $18 \times 26$ arrays of Example 3 form a binary ($2$-phase) 2D-ZCAQ with 2D-ZCZ width
$13 \times 26$. -/
theorem is2DZCAQ_example3 :
    Is2DZCAQ 18 26 13 26 example3Array1 example3Array2 example3Array3 example3Array4 :=
  theore_2_2D_ZCAQ (by omega)
    isQarySequence_example3X.isConstantUnitNorm isQarySequence_example3Y.isConstantUnitNorm
    isQarySequence_example3A.isConstantUnitNorm isQarySequence_example3B.isConstantUnitNorm
    isGolayComplementaryPair_example3XY isZComplementaryPair_example3AB

/-- All four arrays in Example 3 are binary ($2$-phase) arrays ($\mathrm{lcm}(2, 2) = 2$). -/
theorem isQaryArray_example3Arrays :
    IsQaryArray 2 18 26 example3Array1 ∧ IsQaryArray 2 18 26 example3Array2 ∧
      IsQaryArray 2 18 26 example3Array3 ∧ IsQaryArray 2 18 26 example3Array4 :=
  isQaryArray_constructedArrays_lcm (by omega) (by omega) (by omega)
    isQarySequence_example3X isQarySequence_example3Y
    isQarySequence_example3A isQarySequence_example3B
    isGolayComplementaryPair_example3XY

/-- **Figure 4**: Out-of-zone 2D-AACF sum values of the
$18 \times 26$ 2D-ZCAQ in Example 3 at $(\tau_1, 0)$ for $\tau_1 \in \{13, 14, 15, 16, 17\}$:
$208$ at $(13, 0)$, $-208$ at $(14, 0), (15, 0), (16, 0)$ (all with magnitude $208$), and $0$ at
$(17, 0)$. -/
theorem example3_sum_aperiodicAutoCorr2D_outOfZone :
    (aperiodicAutoCorr2D example3Array1 13 0 + aperiodicAutoCorr2D example3Array2 13 0 +
      aperiodicAutoCorr2D example3Array3 13 0 + aperiodicAutoCorr2D example3Array4 13 0 = 208) ∧
    (aperiodicAutoCorr2D example3Array1 14 0 + aperiodicAutoCorr2D example3Array2 14 0 +
      aperiodicAutoCorr2D example3Array3 14 0 + aperiodicAutoCorr2D example3Array4 14 0 = -208) ∧
    (aperiodicAutoCorr2D example3Array1 15 0 + aperiodicAutoCorr2D example3Array2 15 0 +
      aperiodicAutoCorr2D example3Array3 15 0 + aperiodicAutoCorr2D example3Array4 15 0 = -208) ∧
    (aperiodicAutoCorr2D example3Array1 16 0 + aperiodicAutoCorr2D example3Array2 16 0 +
      aperiodicAutoCorr2D example3Array3 16 0 + aperiodicAutoCorr2D example3Array4 16 0 = -208) ∧
    (aperiodicAutoCorr2D example3Array1 17 0 + aperiodicAutoCorr2D example3Array2 17 0 +
      aperiodicAutoCorr2D example3Array3 17 0 + aperiodicAutoCorr2D example3Array4 17 0 = 0) := by
  have hx := isQarySequence_example3X.isConstantUnitNorm
  have hy := isQarySequence_example3Y.isConstantUnitNorm
  have h13 := example3AB_aperiodicAutoCorr_outOfZone.1
  have h14 := example3AB_aperiodicAutoCorr_outOfZone.2.1
  have h15 := example3AB_aperiodicAutoCorr_outOfZone.2.2.1
  have h16 := example3AB_aperiodicAutoCorr_outOfZone.2.2.2.1
  have h17 := example3AB_aperiodicAutoCorr_outOfZone.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [example3Array1, example3Array2, example3Array3, example3Array4,
      sum_aperiodicAutoCorr2D_constructedArrays, h13, hx.aperiodicAutoCorr_zero,
      hy.aperiodicAutoCorr_zero]
    norm_num
  · rw [example3Array1, example3Array2, example3Array3, example3Array4,
      sum_aperiodicAutoCorr2D_constructedArrays, h14, hx.aperiodicAutoCorr_zero,
      hy.aperiodicAutoCorr_zero]
    norm_num
  · rw [example3Array1, example3Array2, example3Array3, example3Array4,
      sum_aperiodicAutoCorr2D_constructedArrays, h15, hx.aperiodicAutoCorr_zero,
      hy.aperiodicAutoCorr_zero]
    norm_num
  · rw [example3Array1, example3Array2, example3Array3, example3Array4,
      sum_aperiodicAutoCorr2D_constructedArrays, h16, hx.aperiodicAutoCorr_zero,
      hy.aperiodicAutoCorr_zero]
    norm_num
  · rw [example3Array1, example3Array2, example3Array3, example3Array4,
      sum_aperiodicAutoCorr2D_constructedArrays, h17, hx.aperiodicAutoCorr_zero,
      hy.aperiodicAutoCorr_zero]
    norm_num

/-- **Figure 5 and Proposition 2 instantiated on Example 3**:
Every column sequence of $\mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3, \mathbf{X}_4$ in Example 3 has
column PMEPR strictly less than $4$ for arbitrary $(f_0, \Delta f)$. -/
theorem example3_column_pmepr_bound (f₀ df : ℝ) (j : Fin 26) :
    pmepr f₀ df (colSeq example3Array1 j) < 4 ∧
      pmepr f₀ df (colSeq example3Array2 j) < 4 ∧
      pmepr f₀ df (colSeq example3Array3 j) < 4 ∧
      pmepr f₀ df (colSeq example3Array4 j) < 4 :=
  prop_pmepr_4 f₀ df
    isQarySequence_example3X.isConstantUnitNorm isQarySequence_example3Y.isConstantUnitNorm
    isAdhikaryEtAlZCP_example3AB j

end Example3

/-! ### Concrete Witness for Proposition 3 (`IsXieSunZCP 0`, $14 \times 32$ Binary 2D-ZCAQ) -/

section XieSunWitness

/-- Integer representation of the binary $(14, 8)$-ZCP sequence $\mathbf{a}$ for $n = 0$
($L = 2^3 + 2^2 + 2^1 = 14$, $Z = 2^3 = 8$) constructed via Xie–Sun [13, Th. 1] by interleaving the
binary $(7, 4)$-ZCP of Example 1. -/
def xieSun0AInt : Fin 14 → ℤ :=
  ![1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1]

/-- Integer representation of the binary $(14, 8)$-ZCP sequence $\mathbf{b}$ for $n = 0$
($L = 14$, $Z = 8$) from Xie–Sun [13, Th. 1]. -/
def xieSun0BInt : Fin 14 → ℤ :=
  ![1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1]

/-- Complex binary $(14, 8)$-ZCP sequence $\mathbf{a} \in \mathbb{C}^{14}$ for Proposition 3
($n = 0$). -/
def xieSun0A : Fin 14 → ℂ := intCastSeq1D xieSun0AInt

/-- Complex binary $(14, 8)$-ZCP sequence $\mathbf{b} \in \mathbb{C}^{14}$ for Proposition 3
($n = 0$). -/
def xieSun0B : Fin 14 → ℂ := intCastSeq1D xieSun0BInt

/-- `xieSun0A` is a binary ($2$-phase) sequence. -/
theorem isQarySequence_xieSun0A : IsQarySequence 2 14 xieSun0A :=
  isQarySequence_two_intCastSeq1D xieSun0AInt (by decide)

/-- `xieSun0B` is a binary ($2$-phase) sequence. -/
theorem isQarySequence_xieSun0B : IsQarySequence 2 14 xieSun0B :=
  isQarySequence_two_intCastSeq1D xieSun0BInt (by decide)

/-- Out-of-zone 1D-AACF sums of `(xieSun0A, xieSun0B)` at shifts $\tau = \pm 8, \pm 10, \pm 12$:
$\rho_{\mathbf{a}}(\pm 8) + \rho_{\mathbf{b}}(\pm 8) = -4 = -2^{0+2}$,
$\rho_{\mathbf{a}}(\pm 10) + \rho_{\mathbf{b}}(\pm 10) = 4 = 2^{0+2}$, and
$\rho_{\mathbf{a}}(\pm 12) + \rho_{\mathbf{b}}(\pm 12) = 4 = 2^{0+2}$. -/
theorem xieSun0AB_aperiodicAutoCorr_outOfZone :
    (aperiodicAutoCorr xieSun0A 8 + aperiodicAutoCorr xieSun0B 8 = -4) ∧
      (aperiodicAutoCorr xieSun0A (-8) + aperiodicAutoCorr xieSun0B (-8) = -4) ∧
      (aperiodicAutoCorr xieSun0A 10 + aperiodicAutoCorr xieSun0B 10 = 4) ∧
      (aperiodicAutoCorr xieSun0A (-10) + aperiodicAutoCorr xieSun0B (-10) = 4) ∧
      (aperiodicAutoCorr xieSun0A 12 + aperiodicAutoCorr xieSun0B 12 = 4) ∧
      (aperiodicAutoCorr xieSun0A (-12) + aperiodicAutoCorr xieSun0B (-12) = 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [xieSun0A, xieSun0B] using
      aperiodicAutoCorr_add_intCastSeq1D_eq xieSun0AInt xieSun0BInt 8 (-4) (by decide)
  · simpa [xieSun0A, xieSun0B] using
      aperiodicAutoCorr_add_intCastSeq1D_eq xieSun0AInt xieSun0BInt (-8) (-4) (by decide)
  · simpa [xieSun0A, xieSun0B] using
      aperiodicAutoCorr_add_intCastSeq1D_eq xieSun0AInt xieSun0BInt 10 4 (by decide)
  · simpa [xieSun0A, xieSun0B] using
      aperiodicAutoCorr_add_intCastSeq1D_eq xieSun0AInt xieSun0BInt (-10) 4 (by decide)
  · simpa [xieSun0A, xieSun0B] using
      aperiodicAutoCorr_add_intCastSeq1D_eq xieSun0AInt xieSun0BInt 12 4 (by decide)
  · simpa [xieSun0A, xieSun0B] using
      aperiodicAutoCorr_add_intCastSeq1D_eq xieSun0AInt xieSun0BInt (-12) 4 (by decide)

/-- Verification that `(xieSun0A, xieSun0B)` satisfies `IsXieSunZCP 0` (eq. (27) of
`arXiv:2308.06690v1` for $n = 0$, $L = 14$, $Z = 8$). -/
theorem isXieSunZCP_zero : IsXieSunZCP 0 xieSun0A xieSun0B := by
  rw [isXieSunZCP_iff]
  refine ⟨isQarySequence_xieSun0A.isConstantUnitNorm,
    isQarySequence_xieSun0B.isConstantUnitNorm, ?_, ?_, ?_⟩
  · simpa [xieSun0A, xieSun0B] using
      aperiodicAutoCorr_add_intCastSeq1D_eq xieSun0AInt xieSun0BInt 0 28 (by decide)
  · intro τ hτ
    have hor : |τ| = 8 ∨ |τ| = 10 ∨ |τ| = 12 := by simpa using hτ
    rcases hor with h8 | h10 | h12
    · right
      rcases abs_eq (by norm_num) |>.mp h8 with rfl | rfl
      · simpa using xieSun0AB_aperiodicAutoCorr_outOfZone.1
      · simpa using xieSun0AB_aperiodicAutoCorr_outOfZone.2.1
    · left
      rcases abs_eq (by norm_num) |>.mp h10 with rfl | rfl
      · simpa using xieSun0AB_aperiodicAutoCorr_outOfZone.2.2.1
      · simpa using xieSun0AB_aperiodicAutoCorr_outOfZone.2.2.2.1
    · left
      rcases abs_eq (by norm_num) |>.mp h12 with rfl | rfl
      · simpa using xieSun0AB_aperiodicAutoCorr_outOfZone.2.2.2.2.1
      · simpa using xieSun0AB_aperiodicAutoCorr_outOfZone.2.2.2.2.2
  · intro τ h0 h8 h10 h12
    have h8' : |τ| ≠ 8 := by simpa using h8
    have h10' : |τ| ≠ 10 := by simpa using h10
    have h12' : |τ| ≠ 12 := by simpa using h12
    by_cases hlt : |τ| < 14
    · have hbounds : -13 ≤ τ ∧ τ ≤ 13 := by
        rw [abs_lt] at hlt
        omega
      have hne8 : τ ≠ 8 ∧ τ ≠ -8 := by
        constructor <;> · rintro rfl; norm_num at h8'
      have hne10 : τ ≠ 10 ∧ τ ≠ -10 := by
        constructor <;> · rintro rfl; norm_num at h10'
      have hne12 : τ ≠ 12 ∧ τ ≠ -12 := by
        constructor <;> · rintro rfl; norm_num at h12'
      let S : Finset ℤ :=
        (((((((Finset.Icc (-13 : ℤ) 13).erase 0).erase 8).erase (-8)).erase 10).erase
          (-10)).erase 12).erase (-12)
      have hmem : τ ∈ S := by
        simp only [S, Finset.mem_erase, Finset.mem_Icc]
        exact ⟨hne12.2, hne12.1, hne10.2, hne10.1, hne8.2, hne8.1, h0, hbounds.1, hbounds.2⟩
      have hdec : ∀ s ∈ S,
          aperiodicAutoCorrInt1D xieSun0AInt s + aperiodicAutoCorrInt1D xieSun0BInt s = 0 := by
        decide
      exact aperiodicAutoCorr_add_intCastSeq1D_eq_zero xieSun0AInt xieSun0BInt τ (hdec τ hmem)
    · have hge : (14 : ℤ) ≤ |τ| := by omega
      rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
        aperiodicCrossCorr_eq_zero_of_abs_le _ _ hge,
        aperiodicCrossCorr_eq_zero_of_abs_le _ _ hge, add_zero]

/-- Concrete instantiation of Proposition 3 (`prop_pmepr_3_714`) on `(xieSun0A, xieSun0B)` paired
with the length-$32$ binary GCP `(example2X, example2Y)`: the constructed $14 \times 32$ binary
2D-ZCAQ has 2D-ZCZ width $8 \times 32$ and column sequence PMEPR bounded above by
$2 + 12/7 = 26/7$ for arbitrary $(f_0, \Delta f)$. -/
theorem xieSun0_2DZCAQ_and_column_pmepr_bound (f₀ df : ℝ) (j : Fin 32) :
    Is2DZCAQ 14 32 8 32
      (constructedArray1 xieSun0A example2X) (constructedArray2 xieSun0B example2Y)
      (constructedArray3 xieSun0A example2Y) (constructedArray4 xieSun0B example2X) ∧
    (pmepr f₀ df (colSeq (constructedArray1 xieSun0A example2X) j) ≤ 2 + 12 / 7 ∧
      pmepr f₀ df (colSeq (constructedArray2 xieSun0B example2Y) j) ≤ 2 + 12 / 7 ∧
      pmepr f₀ df (colSeq (constructedArray3 xieSun0A example2Y) j) ≤ 2 + 12 / 7 ∧
      pmepr f₀ df (colSeq (constructedArray4 xieSun0B example2X) j) ≤ 2 + 12 / 7) :=
  ⟨theore_2_2D_ZCAQ (by omega)
      isQarySequence_example2X.isConstantUnitNorm isQarySequence_example2Y.isConstantUnitNorm
      isQarySequence_xieSun0A.isConstantUnitNorm isQarySequence_xieSun0B.isConstantUnitNorm
      isGolayComplementaryPair_example2XY isXieSunZCP_zero.isZCP,
    prop_pmepr_3_714 f₀ df
      isQarySequence_example2X.isConstantUnitNorm isQarySequence_example2Y.isConstantUnitNorm
      isXieSunZCP_zero j⟩

end XieSunWitness

end Papers.arxiv_2308_06690
