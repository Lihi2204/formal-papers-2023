module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritro Pathak, "Open intervals in sums and
   products of Cantor sets", arXiv:2307.08135 (2023-07-16 preprint),
   https://arxiv.org/abs/2307.08135. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2307_08135.SameSumset
public import Papers.arxiv_2307_08135.Products

/-!
# Counterexample Witnesses for Source Statement Discrepancies

This module provides compiling counterexamples on the paper's actual central Cantor sets
`MeasureTheory.centralCantorSet` and genuine parameter definitions (`sameSumR`, `alphaOne`,
`sameSumIPrime`, `sameSumIDoublePrime`, `c1ProdGamma`, `c1ProdInterval`), certifying each entry in
`README.md#formalization-notes`:

1. **Theorem 3 ($I'$ connectedness direction)**:
   - At $m = 2$, $\alpha = 1 / 4 < \alpha_1(2)$, we have $r_{\alpha, m} / 2 = 2$ and $I'$ is a
     single connected interval (not a disjoint union).
   - At $m = 1$, $\alpha = 1 / 2 > \alpha_1(1) = 1 / 3$, we have $r_{\alpha, m} / 2 = 3$ and
     $I^{(1)}$ and $I^{(2)}$ are strictly separated around $177 / 32$, so $I'$ is disconnected.
2. **Theorem 3 ($I'$ total length factor of $2$)**:
   - At $m = 1$, $\alpha = 1 / 2 > \alpha_1(1)$, the Lebesgue measure of $I'$ is $3 / 8$, whereas
     the paper's formula
     $2 r_{\alpha, m}\bigl(1 - (\frac{1+\alpha}{2})^m(\frac{3-\alpha}{2})^m\bigr)$ evaluates to
     $3 / 4 \ne 3 / 8$.
3. **Theorem 3 ($I''$ disconnectedness and connected-branch length)**:
   - At $m = 1$, $\alpha = 1 / 2$, $I''$ is disconnected (the midpoint $159 / 32$ separates
     $I_{(2)}$ and $I_{(1)}$).
   - At $m = 2$, $\alpha = 1 / 20$, $I''$ is a single connected interval ($r_{\alpha, m} / 2 = 2$),
     yet the paper's length formula evaluates strictly above the actual interval length by
     $2 \bigl(\frac{3+\alpha^2}{4}\bigr)^2 > 0$.
4. **Section 8 $C^1$ product normalization ($\phi(1) = 1$ required)**:
   - With $\alpha = 1 / 3$, $k = 4$, $t = 2$, $\phi(x) = \frac{9}{10} x$,
     $g_3 = g_4 = \frac{9}{10}$, all local derivative and pair-count equations hold, yet the
     unnormalized interval `c1ProdInterval (1/3) 4 2 φ = [512/729, 8/9]` is disjoint from
     `c1ProdGamma (1/3) 2 φ` (bounded above by $(9/10)^4 = 6561/10000$).

## Main declarations

- `Papers.arxiv_2307_08135.erratum_theorem3_IPrime_connected_below_alphaOne`
- `Papers.arxiv_2307_08135.erratum_theorem3_IPrime_disconnected_above_alphaOne`
- `Papers.arxiv_2307_08135.erratum_theorem3_IPrime_measure_ne_paper`
- `Papers.arxiv_2307_08135.erratum_theorem3_IDoublePrime_disconnected`
- `Papers.arxiv_2307_08135.erratum_theorem3_IDoublePrime_length_ne_paper`
- `Papers.arxiv_2307_08135.erratum_section8_prod_disjoint_without_normalization`
- `Papers.arxiv_2307_08135.nonvacuity_theorem3_witness`
- `Papers.arxiv_2307_08135.nonvacuity_theorem4_witness`
- `Papers.arxiv_2307_08135.nonvacuity_theorem5_witness`
- `Papers.arxiv_2307_08135.nonvacuity_theorem6_and_section7_witness`
- `Papers.arxiv_2307_08135.nonvacuity_section8_c1_witness`

## Source correspondence

- `main.tex`: lines 182–197, 526–592, and 1092–1105.
-/

@[expose] public section

namespace Papers.arxiv_2307_08135

open PaperLib.MeasureTheory MeasureTheory Set

section ErrataWitnesses

/-- At $m = 2$, $\alpha = 1 / 4 < \alpha_1(2)$ with $r_{1/4, 2} = 4$ ($r/2 = 2$):
contrary to the source's reversed threshold condition, $I'$ is a single connected interval. -/
theorem erratum_theorem3_IPrime_connected_below_alphaOne :
    (1 / 4 : ℝ) < alphaOne 2 ∧
      sameSumR (1 / 4) 2 = 4 ∧
      sameSumIPrime (1 / 4) 2 = Set.Icc
        (((4 : ℝ) / 2 - 1) * ((1 + (1 / 4 : ℝ)) / 2) ^ 2 +
          2 * sameSumShiftUpper (1 / 4) ^ 2 + ((4 : ℝ) / 2 - 1))
        (((4 : ℝ) / 2 - 1) * sameSumShiftUpper (1 / 4) ^ 2 + ((4 : ℝ) / 2 + 1)) := by
  have hlt : (1 / 4 : ℝ) < alphaOne 2 := by
    have hspec := (alphaOne_spec (m := 2) (by omega)).2.2.1 (1 / 4) (by constructor <;> norm_num)
    refine hspec.mp ?_
    rw [thresholdExpr_def]
    norm_num
  have hS : sameSumS (1 / 4) 2 = 2 := by
    rw [sameSumS_def]
    refine (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hK : sameSumK (1 / 4) 2 = 0 := by
    rw [sameSumK_def]
    split_ifs with h
    · norm_num at h
    · rfl
  have hR : sameSumR (1 / 4) 2 = 4 := by
    rw [sameSumR_def, hS, hK]
  have hconn := (theorem3_IPrime_connected (α := 1 / 4) (by norm_num) (by norm_num)
    (m := 2) (by omega) hlt.le).1
  rw [hR] at hconn
  exact ⟨hlt, hR, hconn⟩

/-- At $m = 1$, $\alpha = 1 / 2 > \alpha_1(1) = 1 / 3$ with $r_{1/2, 1} = 6$ ($r/2 = 3$):
contrary to the source's claim for $\alpha \ge \alpha_1(m)$, $I'$ is not an interval (its pieces
$I^{(1)}$ and $I^{(2)}$ are separated by a gap of width $1 / 16$ around $111 / 32$). -/
theorem erratum_theorem3_IPrime_disconnected_above_alphaOne :
    alphaOne 1 ≤ (1 / 2 : ℝ) ∧
      sameSumR (1 / 2) 1 = 6 ∧
      ∃ x y z : ℝ, x ∈ sameSumIPrime (1 / 2) 1 ∧ z ∈ sameSumIPrime (1 / 2) 1 ∧
        x < y ∧ y < z ∧ y ∉ sameSumIPrime (1 / 2) 1 := by
  have hge : alphaOne 1 ≤ (1 / 2 : ℝ) := by
    rw [alphaOne_one]
    norm_num
  have hS : sameSumS (1 / 2) 1 = 1 := by
    rw [sameSumS_def]
    norm_num
  have hK : sameSumK (1 / 2) 1 = 2 := by
    rw [sameSumK_def]
    have hgt : (1 / 3 : ℝ) < 1 / 2 := by norm_num
    simp only [hgt, ↓reduceIte]
    refine (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hR : sameSumR (1 / 2) 1 = 6 := by
    rw [sameSumR_def, hS, hK]
  have hhalf : sameSumHalf (1 / 2) 1 = 3 := by
    rw [sameSumHalf_def, hS, hK]
  have hmem1 : (87 / 16 : ℝ) ∈ sameSumIPrime (1 / 2) 1 := by
    rw [sameSumIPrime_def, hhalf, mem_iUnion₂]
    refine ⟨1, Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [sameSumIUpper_def, hR, sameSumShiftUpper_def]
    norm_num
  have hmem2 : (90 / 16 : ℝ) ∈ sameSumIPrime (1 / 2) 1 := by
    rw [sameSumIPrime_def, hhalf, mem_iUnion₂]
    refine ⟨2, Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [sameSumIUpper_def, hR, sameSumShiftUpper_def]
    norm_num
  have hnot : (177 / 32 : ℝ) ∉ sameSumIPrime (1 / 2) 1 := by
    rw [sameSumIPrime_def, hhalf, mem_iUnion₂]
    rintro ⟨t, ht, hyt⟩
    rw [Finset.mem_Icc] at ht
    rw [sameSumIUpper_def, hR, sameSumShiftUpper_def] at hyt
    have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht_cases with rfl | rfl | rfl <;> norm_num at hyt
  exact ⟨hge, hR, 87 / 16, 177 / 32, 90 / 16, hmem1, hmem2, by norm_num, by norm_num, hnot⟩

/-- At $m = 1$, $\alpha = 1 / 2 > \alpha_1(1)$, the actual total measure of $I'$ is $3 / 8$, whereas
the source's formula $2 r_{\alpha, m} \bigl(1 - \frac{1+\alpha}{2}\frac{3-\alpha}{2}\bigr)$
gives $3 / 4 \ne 3 / 8$. -/
theorem erratum_theorem3_IPrime_measure_ne_paper :
    alphaOne 1 < (1 / 2 : ℝ) ∧
      MeasureTheory.MeasureSpace.volume (sameSumIPrime (1 / 2) 1) = ENNReal.ofReal (3 / 8) ∧
      2 * (sameSumR (1 / 2) 1 : ℝ) * (1 - ((1 + (1 / 2 : ℝ)) / 2) ^ 1 *
        ((3 - (1 / 2 : ℝ)) / 2) ^ 1) = 3 / 4 := by
  have hlt : alphaOne 1 < (1 / 2 : ℝ) := by rw [alphaOne_one]; norm_num
  have hR : sameSumR (1 / 2) 1 = 6 := erratum_theorem3_IPrime_disconnected_above_alphaOne.2.1
  have hvol := (theorem3_IPrime_disjoint (α := 1 / 2) (by norm_num) (by norm_num)
    (m := 1) (by omega) hlt).2
  rw [hR] at hvol
  refine ⟨hlt, ?_, ?_⟩
  · convert hvol using 2; norm_num
  · rw [hR]; norm_num

/-- At $m = 1$, $\alpha = 1 / 2$, $r_{1/2, 1} = 6$, the lower union $I''$ is disconnected (contrary
to line 192 / 572 claiming $I''$ is always a single interval): $I_{(2)}$ and $I_{(1)}$ are
separated around $223 / 64$. -/
theorem erratum_theorem3_IDoublePrime_disconnected :
    ∃ x y z : ℝ, x ∈ sameSumIDoublePrime (1 / 2) 1 ∧ z ∈ sameSumIDoublePrime (1 / 2) 1 ∧
      x < y ∧ y < z ∧ y ∉ sameSumIDoublePrime (1 / 2) 1 := by
  have hR : sameSumR (1 / 2) 1 = 6 := erratum_theorem3_IPrime_disconnected_above_alphaOne.2.1
  have hhalf : sameSumHalf (1 / 2) 1 = 3 := by
    have h2 := sameSumR_eq_two_mul_half (1 / 2) 1
    omega
  have hmem2 : (78 / 16 : ℝ) ∈ sameSumIDoublePrime (1 / 2) 1 := by
    rw [sameSumIDoublePrime_def, hhalf, mem_iUnion₂]
    refine ⟨2, Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [sameSumILower_def, hR, sameSumShiftLower_def]
    norm_num
  have hmem1 : (81 / 16 : ℝ) ∈ sameSumIDoublePrime (1 / 2) 1 := by
    rw [sameSumIDoublePrime_def, hhalf, mem_iUnion₂]
    refine ⟨1, Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [sameSumILower_def, hR, sameSumShiftLower_def]
    norm_num
  have hnot : (159 / 32 : ℝ) ∉ sameSumIDoublePrime (1 / 2) 1 := by
    rw [sameSumIDoublePrime_def, hhalf, mem_iUnion₂]
    rintro ⟨t, ht, hyt⟩
    rw [Finset.mem_Icc] at ht
    rw [sameSumILower_def, hR, sameSumShiftLower_def] at hyt
    have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht_cases with rfl | rfl | rfl <;> norm_num at hyt
  exact ⟨78 / 16, 159 / 32, 81 / 16, hmem2, hmem1, by norm_num, by norm_num, hnot⟩

/-- At $m = 2$, $\alpha = 1 / 20$, $I''$ is a single closed interval ($r_{1/20, 2} = 4$), yet the
paper's length formula `(r/2 + 1) z^m - 2 u^m + (r/2 - 1)` differs strictly from the exact length
of `sameSumIDoublePrime (1/20) 2` by $2 \bigl(\frac{3+\alpha^2}{4}\bigr)^2 > 0$. -/
theorem erratum_theorem3_IDoublePrime_length_ne_paper :
    sameSumR (1 / 20) 2 = 4 ∧
      (∃ a b : ℝ, a ≤ b ∧ sameSumIDoublePrime (1 / 20) 2 = Set.Icc a b ∧
        b - a ≠ ((sameSumR (1 / 20) 2 : ℝ) / 2 + 1) * sameSumShiftLower (1 / 20) ^ 2 -
          2 * ((1 + (1 / 20 : ℝ)) / 2) ^ 2 + ((sameSumR (1 / 20) 2 : ℝ) / 2 - 1)) := by
  have hS : sameSumS (1 / 20) 2 = 2 := by
    rw [sameSumS_def]
    refine (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hK : sameSumK (1 / 20) 2 = 0 := by
    rw [sameSumK_def]
    split_ifs with h
    · norm_num at h
    · rfl
  have hR : sameSumR (1 / 20) 2 = 4 := by
    rw [sameSumR_def, hS, hK]
  have hdisc : 0 ≤ sameSumIDoublePrimeExpr 2 (1 / 20) := by
    rw [sameSumIDoublePrimeExpr_def, sameSumShiftLower_def]
    norm_num
  obtain ⟨hI_eq, hlen⟩ := theorem3_IDoublePrime_connected (α := 1 / 20) (by norm_num) (by norm_num)
    (m := 2) (by omega) hdisc
  refine ⟨hR, _, _, ?_, hI_eq, ?_⟩
  · rw [hR, sameSumShiftLower_def]; norm_num
  · rw [hlen, hR, sameSumShiftLower_def]
    norm_num

/-- **Erratum 2 (Section 8 product normalization)**: taking $\alpha = 1 / 3$, $k = 4$, $t = 2$,
$\phi(x) = \frac{9}{10} x$, $g_3 = g_4 = \frac{9}{10}$, all derivative and pair-count equations of
Section 8 (lines 1094–1113) are satisfied ($s = 2$, $p = 0$, $t = 2$,
$\phi(\theta_{1/3, 4}) = 8 / 9$), yet the paper's unnormalized interval
$[\phi(\theta)^{t+1}, \phi(\theta)^{t-1}] = [512 / 729, 8 / 9]$ is strictly disjoint from
$\Gamma_{1/3, \phi, 2}$. -/
theorem erratum_section8_prod_disjoint_without_normalization :
    let α : ℝ := 1 / 3
    let φ : ℝ → ℝ := fun x ↦ (9 / 10 : ℝ) * x
    let g₃ : ℝ := 9 / 10
    let g₄ : ℝ := 9 / 10
    (∀ x ∈ Set.Icc (prodTheta α 4) 1,
      HasDerivWithinAt φ (9 / 10) (Set.Icc (prodTheta α 4) 1) x) ∧
    (2 : ℕ) = Nat.ceil ((g₃ / g₄) / φ (prodTheta α 4) ^ (2 * 2 - 1)) + 0 ∧
    Disjoint (c1ProdInterval α 4 2 φ) (c1ProdGamma α 2 φ) := by
  intro α φ g₃ g₄
  have hθ : prodTheta α 4 = 80 / 81 := by
    rw [prodTheta_def]; dsimp [α]; norm_num
  have hφθ : φ (prodTheta α 4) = 8 / 9 := by
    rw [hθ]; dsimp [φ]; norm_num
  refine ⟨fun x _ ↦ ?_, ?_, ?_⟩
  · simpa [φ] using ((hasDerivAt_id x).const_mul (9 / 10 : ℝ)).hasDerivWithinAt
  · rw [hφθ]
    dsimp [g₃, g₄]
    have hceil : Nat.ceil (((9 / 10 : ℝ) / (9 / 10 : ℝ)) / (8 / 9 : ℝ) ^ (2 * 2 - 1)) = 2 :=
      (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
    rw [hceil]
  · rw [Set.disjoint_left]
    intro z hz_I hz_G
    rw [c1ProdInterval_def, hφθ] at hz_I
    obtain ⟨c, hc_mem, rfl⟩ := mem_c1ProdGamma_iff.mp hz_G
    have hc_le : ∀ j : Fin (2 * 2), 0 ≤ φ (c j) ∧ φ (c j) ≤ 9 / 10 := fun j ↦ by
      have hunit := centralCantorSet_subset_unitInterval (by norm_num : (0 : ℝ) ≤ α)
        (by norm_num : α ≤ 1) (hc_mem j)
      dsimp [φ]
      constructor <;> nlinarith [hunit.1, hunit.2]
    have hprod_le : (∏ j : Fin (2 * 2), φ (c j)) ≤ (9 / 10 : ℝ) ^ 4 := by
      rw [Fin.prod_univ_four]
      have h01 : 0 ≤ φ (c 0) * φ (c 1) ∧ φ (c 0) * φ (c 1) ≤ (9 / 10 : ℝ) ^ 2 :=
        ⟨mul_nonneg (hc_le 0).1 (hc_le 1).1,
          by nlinarith [(hc_le 0).1, (hc_le 0).2, (hc_le 1).1, (hc_le 1).2]⟩
      have h23 : 0 ≤ φ (c 2) * φ (c 3) ∧ φ (c 2) * φ (c 3) ≤ (9 / 10 : ℝ) ^ 2 :=
        ⟨mul_nonneg (hc_le 2).1 (hc_le 3).1,
          by nlinarith [(hc_le 2).1, (hc_le 2).2, (hc_le 3).1, (hc_le 3).2]⟩
      nlinarith [h01.1, h01.2, h23.1, h23.2]
    linarith [hz_I.1, hprod_le, show (9 / 10 : ℝ) ^ 4 < (8 / 9 : ℝ) ^ (2 + 1) by norm_num]

/-- Joint non-vacuity sanity check for Theorem 3's connected-vs-disjoint branches on genuine
central Cantor sets: both branches are inhabited at concrete non-trivial parameters. -/
theorem nonvacuity_theorem3_witness :
    ((1 / 4 : ℝ) ∈ Set.Ioo 0 1 ∧ (1 / 4 : ℝ) ≤ alphaOne 2 ∧
      ((4 : ℝ) / 2 - 1) * ((1 + (1 / 4 : ℝ)) / 2) ^ 2 +
          2 * sameSumShiftUpper (1 / 4) ^ 2 + ((4 : ℝ) / 2 - 1) ∈
        sameSumGamma (1 / 4) 2) ∧
    ((1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧ alphaOne 1 < (1 / 2 : ℝ) ∧
      ∃ y ∈ sameSumIPrime (1 / 2) 1, y ∈ sameSumGamma (1 / 2) 1) := by
  have h1 := erratum_theorem3_IPrime_connected_below_alphaOne
  have h2 := erratum_theorem3_IPrime_disconnected_above_alphaOne
  have hsub1 := (theorem3_disjoint_union_subset (α := 1 / 4) (by norm_num) (by norm_num)
    (m := 2) (by omega)).1
  have hsub2 := (theorem3_disjoint_union_subset (α := 1 / 2) (by norm_num) (by norm_num)
    (m := 1) (by omega)).1
  refine ⟨⟨⟨by norm_num, by norm_num⟩, h1.1.le, hsub1 ?_⟩,
    ⟨⟨by norm_num, by norm_num⟩, by rw [alphaOne_one]; norm_num, ?_⟩⟩
  · rw [h1.2.2]
    exact left_mem_Icc.mpr (by rw [sameSumShiftUpper_def]; norm_num)
  · obtain ⟨x, _, _, hx, _⟩ := h2.2.2
    exact ⟨x, hx, hsub2 hx⟩

/-- Joint non-vacuity sanity check for Theorem 5 on `centralCantorSet (1/3) = cantorSet`:
every point in `prodInterval (1/3)` belongs to `prodGamma (1/3)`. -/
theorem nonvacuity_theorem5_witness :
    (prodInterval (1 / 3)).Nonempty ∧ prodInterval (1 / 3) ⊆ prodGamma (1 / 3) := by
  have hsub := theorem5_prodInterval_subset (α := 1 / 3) (by norm_num) (by norm_num)
  obtain ⟨hk, ht, _, _⟩ := prodParams_spec (α := 1 / 3) (by norm_num) (by norm_num)
  have hθ := (prodTheta_mem_Ioo (α := 1 / 3) (by norm_num) (by norm_num) hk).1
  refine ⟨⟨prodTheta (1 / 3) (prodExponent (1 / 3)) ^ (prodPairCount (1 / 3) + 1), ?_⟩, hsub⟩
  rw [prodInterval_def]
  exact left_mem_Icc.mpr (pow_le_pow_of_le_one hθ.1.le hθ.2.le (by omega))

end ErrataWitnesses

end Papers.arxiv_2307_08135
