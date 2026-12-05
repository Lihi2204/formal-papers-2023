module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kel Levick, Ilan Shomorony, "Fundamental
   Limits of Multiple Sequence Reconstruction from Substrings", arXiv:2305.05820 (v1),
   https://arxiv.org/abs/2305.05820v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05820.Achievability
public import Papers.arxiv_2305_05820.DoubleMatch

/-!
# Section V — Second Converse Regime ($\beta < \alpha + 3/2$) and Main Theorem 1

This module formalizes the second-moment argument and asymptotic converse thresholds in Section V
(`\label{sec:converse}`, lines 799–833) together with Main Theorem 1 (`\label{thm:main}`, lines
365–371) of Kel Levick and Ilan Shomorony, *Fundamental Limits of Multiple Sequence Reconstruction
from Substrings* (`arXiv:2305.05820v1`), building on `Papers.arxiv_2305_05820.DoubleMatch` and
`Papers.arxiv_2305_05820.Achievability`:

1. **Second moments of $U$ and $U^\circ$** (`main.tex` Eq. (14), lines 800–808):
   - Overlap filter decomposition across independent triples, single-row-overlap triples, and
     joint-overlap triples (`integral_sq_doubleMatchCount_le`,
     `integral_sq_flankedDoubleMatchCount_le`).
2. **Second converse regime and Main Theorem 1** (`main.tex` lines 365–371, 818–833):
   - Paley–Zygmund lower bound on `errorEvent` via `flankedDoubleMatchCount` yielding
     $\beta < \alpha + 3/2 \implies (\alpha, \beta) \notin \mathcal{F}$
     (`not_isFeasiblePair_of_lt_add_three_halves`).
   - Combined outer bound $\beta < \max(2\alpha + 1, \alpha + 3/2)$ (`not_isFeasiblePair_of_lt_max`,
     `not_mem_feasibilityRegion_of_lt_max`) and Main Theorem 1 (`theorem_main`).

## Main declarations

- `Papers.arxiv_2305_05820.integral_sq_doubleMatchCount_le`,
  `Papers.arxiv_2305_05820.integral_sq_flankedDoubleMatchCount_le`
- `Papers.arxiv_2305_05820.not_isFeasiblePair_of_lt_add_three_halves`
- `Papers.arxiv_2305_05820.not_isFeasiblePair_of_lt_max`,
  `Papers.arxiv_2305_05820.not_mem_feasibilityRegion_of_lt_max`
- `Papers.arxiv_2305_05820.theorem_main`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.05820v1`), Theorem 1
(`\label{thm:main}`, lines 365–371) and Section V (lines 799–833, Eq. (14)).

## Formalization Notes

Because unseparated or unflanked double matches do not force non-reconstructibility
(`README.md#formalization-notes`
§4), `not_isFeasiblePair_of_lt_add_three_halves` applies Paley–Zygmund to the flanked double-match
count `flankedDoubleMatchCount` ($U^\circ \le U$) defined in `DoubleMatch.lean`.
-/

public section

namespace Papers.arxiv_2305_05820

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Second moment of $U$ and $U^\circ$ and second converse ($\beta < \alpha + 3/2$) -/

/-- Window-overlap filter of indices $b < n'$ overlapping a length-$k$ window starting at $a_0$.
-/
private def ovFinset (n' k a₀ : ℕ) : Finset (Fin n') :=
  Finset.univ.filter fun b : Fin n' ↦ a₀ < b.val + k ∧ b.val < a₀ + k

/-- Overlap filter cardinality bound `|(ovFinset n' k a₀)| ≤ 2 * k`. -/
private lemma card_ovFinset_le (n' k a₀ : ℕ) : (ovFinset n' k a₀).card ≤ 2 * k :=
  card_filter_overlap_le_two_mul n' k a₀

/-- Row-$j$ overlap filter for third coordinate $b_3$ relative to `a.2.2` and `fourthWindow a`. -/
private def rowJOverlapFinset (n k : ℕ)
    (a : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)) (d₀ : ℕ) :
    Finset (Fin (n + 1 - k)) :=
  ((ovFinset (n + 1 - k) k a.2.2.val ∪ ovFinset (n + 1 - k) k (fourthWindow a).val) ∪
    (Finset.univ.filter fun b₃ ↦ a.2.2.val < b₃.val + d₀ + k ∧ b₃.val + d₀ < a.2.2.val + k)) ∪
    (Finset.univ.filter fun b₃ ↦
      (fourthWindow a).val < b₃.val + d₀ + k ∧ b₃.val + d₀ < (fourthWindow a).val + k)

/-- Row-$j$ overlap filter cardinality bound `|(rowJOverlapFinset n k a d₀)| ≤ 8 * k`. -/
private lemma card_rowJOverlapFinset_le (n k : ℕ)
    (a : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)) (d₀ : ℕ) :
    (rowJOverlapFinset n k a d₀).card ≤ 8 * k := by
  dsimp only [rowJOverlapFinset]
  have h1 := card_ovFinset_le (n + 1 - k) k a.2.2.val
  have h2 := card_ovFinset_le (n + 1 - k) k (fourthWindow a).val
  have h3 := card_filter_shift_overlap_le_two_mul (n + 1 - k) k a.2.2.val d₀
  have h4 := card_filter_shift_overlap_le_two_mul (n + 1 - k) k (fourthWindow a).val d₀
  have u1 := Finset.card_union_le (ovFinset (n + 1 - k) k a.2.2.val)
    (ovFinset (n + 1 - k) k (fourthWindow a).val)
  have u2 := Finset.card_union_le
    (ovFinset (n + 1 - k) k a.2.2.val ∪ ovFinset (n + 1 - k) k (fourthWindow a).val)
    (Finset.univ.filter fun b₃ ↦ a.2.2.val < b₃.val + d₀ + k ∧ b₃.val + d₀ < a.2.2.val + k)
  have u3 := Finset.card_union_le
    ((ovFinset (n + 1 - k) k a.2.2.val ∪ ovFinset (n + 1 - k) k (fourthWindow a).val) ∪
      (Finset.univ.filter fun b₃ ↦ a.2.2.val < b₃.val + d₀ + k ∧ b₃.val + d₀ < a.2.2.val + k))
    (Finset.univ.filter fun b₃ ↦
      (fourthWindow a).val < b₃.val + d₀ + k ∧ b₃.val + d₀ < (fourthWindow a).val + k)
  omega

/-- Joint double-match probability bound $2^{-4k}$ for distinct sequence pairs `p ≠ q`. -/
private lemma sourceProb_two_double_match_of_ne {m n k : ℕ} {p q : Fin m × Fin m}
    (hp : p ∈ samePosPairs m) (hq : q ∈ samePosPairs m) (hne : p ≠ q)
    {a b : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)}
    (ha : a ∈ doubleMatchBox n k) (hb : b ∈ doubleMatchBox n k) :
    sourceProb m n {X | doubleMatchEvent k p.1 p.2 a X ∧ doubleMatchEvent k q.1 q.2 b X} ≤
      ((2 : ℝ) ^ (4 * k))⁻¹ := by
  obtain ⟨u₁, v₁, u₂, v₂, hp_or, hq_or, hu₁₂, hv₁u₁, hv₁u₂, hv₂u₁, hv₂u₂⟩ :=
    exists_disjoint_orientation_of_samePosPairs_ne hp hq hne
  obtain ⟨S₁, ψ₁, hS₁, hX₁⟩ := exists_oriented_double_support hp_or ha
  obtain ⟨S₂, ψ₂, hS₂, hX₂⟩ := exists_oriented_double_support hq_or hb
  rw [← show S₁.card + S₂.card = 4 * k by rw [hS₁, hS₂]; ring]
  exact sourceProb_le_two_pow_of_two_row_constraints hu₁₂ hv₁u₁ hv₁u₂ hv₂u₁ hv₂u₂ S₁ S₂ ψ₁ ψ₂
    fun X ⟨h1, h2⟩ ↦ ⟨hX₁ X h1, hX₂ X h2⟩

/-- Baseline joint double-match probability bound $2^{-2k}$ on the same sequence pair. -/
private lemma sourceProb_two_double_match_self_le_two {m n k : ℕ} {i j : Fin m} (hij : i ≠ j)
    {a b : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)} (ha : a ∈ doubleMatchBox n k) :
    sourceProb m n {X | doubleMatchEvent k i j a X ∧ doubleMatchEvent k i j b X} ≤
      ((2 : ℝ) ^ (2 * k))⁻¹ := by
  have hsub : {X | doubleMatchEvent k i j a X ∧ doubleMatchEvent k i j b X} ⊆
      {X | kmerAt k (X i) a.1 = kmerAt k (X j) a.2.2 ∧
        kmerAt k (X i) a.2.1 = kmerAt k (X j) (fourthWindow a)} :=
    fun X h ↦ (doubleMatchEvent_iff k i j a X).mp h.1
  exact (sourceProb_mono hsub).trans (sourceProb_double_match hij ha).le

/-- Joint double-match probability bound $2^{-3k}$ when `b.1` is disjoint from `a.1`. -/
private lemma sourceProb_two_double_match_self_le_three_left {m n k : ℕ} {i j : Fin m}
    (hij : i ≠ j) {a b : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)}
    (ha : a ∈ doubleMatchBox n k) (hb : b ∈ doubleMatchBox n k)
    (hno1 : b.1 ∉ ovFinset (n + 1 - k) k a.1.val) :
    sourceProb m n {X | doubleMatchEvent k i j a X ∧ doubleMatchEvent k i j b X} ≤
      ((2 : ℝ) ^ (3 * k))⁻¹ := by
  have ha' := mem_doubleMatchBox.mp ha; have hb' := mem_doubleMatchBox.mp hb
  exact sourceProb_three_kmerAt_eq_le hij a.1 b.1 a.2.1 a.2.2 b.2.2 (fourthWindow a)
    (disjoint_kmerSupport_of_not_overlap (by simpa [ovFinset] using hno1))
    (disjoint_kmerSupport_of_not_overlap (by omega))
    (disjoint_kmerSupport_of_not_overlap (by omega))
    (fun _ h ↦ by simp only [doubleMatchEvent_iff] at h; exact ⟨h.1.1, h.2.1, h.1.2⟩)

/-- Joint double-match probability bound $2^{-3k}$ when `b.2.1` is disjoint from `a.2.1`. -/
private lemma sourceProb_two_double_match_self_le_three_right {m n k : ℕ} {i j : Fin m}
    (hij : i ≠ j) {a b : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)}
    (ha : a ∈ doubleMatchBox n k) (hb : b ∈ doubleMatchBox n k)
    (hno2 : b.2.1 ∉ ovFinset (n + 1 - k) k a.2.1.val) :
    sourceProb m n {X | doubleMatchEvent k i j a X ∧ doubleMatchEvent k i j b X} ≤
      ((2 : ℝ) ^ (3 * k))⁻¹ := by
  have ha' := mem_doubleMatchBox.mp ha; have hb' := mem_doubleMatchBox.mp hb
  exact sourceProb_three_kmerAt_eq_le hij a.1 a.2.1 b.2.1 a.2.2 (fourthWindow a) (fourthWindow b)
    (disjoint_kmerSupport_of_not_overlap (by omega))
    (disjoint_kmerSupport_of_not_overlap (by omega))
    (disjoint_kmerSupport_of_not_overlap (by simpa [ovFinset] using hno2))
    (fun _ h ↦ by simp only [doubleMatchEvent_iff] at h; exact ⟨h.1.1, h.1.2, h.2.2⟩)

/-- Joint double-match probability bound $2^{-4k}$ when both `b.1` and `b.2.1` are disjoint
from `a.1` and `a.2.1` on row `i`. -/
private lemma sourceProb_two_double_match_self_le_four_of_rowI {m n k : ℕ} {i j : Fin m}
    (hij : i ≠ j) {a b : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)}
    (ha : a ∈ doubleMatchBox n k) (hb : b ∈ doubleMatchBox n k)
    (hno1 : b.1 ∉ ovFinset (n + 1 - k) k a.1.val)
    (hno2 : b.2.1 ∉ ovFinset (n + 1 - k) k a.2.1.val) :
    sourceProb m n {X | doubleMatchEvent k i j a X ∧ doubleMatchEvent k i j b X} ≤
      ((2 : ℝ) ^ (4 * k))⁻¹ := by
  have ha' := mem_doubleMatchBox.mp ha; have hb' := mem_doubleMatchBox.mp hb
  exact sourceProb_four_kmerAt_eq_le hij a.1 b.1 a.2.1 b.2.1 a.2.2 b.2.2 (fourthWindow a)
    (fourthWindow b) (disjoint_kmerSupport_of_not_overlap (by simpa [ovFinset] using hno1))
    (disjoint_kmerSupport_of_not_overlap (by simpa [ovFinset] using hno2))
    (disjoint_kmerSupport_of_not_overlap (by omega))
    (disjoint_kmerSupport_of_not_overlap (by omega))
    (disjoint_kmerSupport_of_not_overlap (by omega))
    (disjoint_kmerSupport_of_not_overlap (by omega))
    (fun _ h ↦ by simp only [doubleMatchEvent_iff] at h; exact ⟨h.1.1, h.2.1, h.1.2, h.2.2⟩)

/-- Joint double-match probability bound $2^{-4k}$ when `b.2.2` avoids `rowJOverlapFinset`. -/
private lemma sourceProb_two_double_match_self_le_four_of_rowJ {m n k : ℕ} {i j : Fin m}
    (hij : i ≠ j) {a b : Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)}
    (ha : a ∈ doubleMatchBox n k) (hb : b ∈ doubleMatchBox n k)
    (hnoJ : b.2.2 ∉ rowJOverlapFinset n k a (b.2.1.val - b.1.val)) :
    sourceProb m n {X | doubleMatchEvent k i j a X ∧ doubleMatchEvent k i j b X} ≤
      ((2 : ℝ) ^ (4 * k))⁻¹ := by
  have ha' := mem_doubleMatchBox.mp ha; have hb' := mem_doubleMatchBox.mp hb
  have hfw_a := fourthWindow_val_of_mem_doubleMatchBox ha
  have hfw_b := fourthWindow_val_of_mem_doubleMatchBox hb
  simp only [rowJOverlapFinset, ovFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, not_or] at hnoJ; rcases hnoJ with ⟨⟨⟨h33, h43⟩, h34⟩, h44⟩
  exact sourceProb_four_kmerAt_eq_le (Ne.symm hij) a.2.2 (fourthWindow a) b.2.2 (fourthWindow b)
    a.1 a.2.1 b.1 b.2.1 (disjoint_kmerSupport_of_not_overlap (by omega))
    (disjoint_kmerSupport_of_not_overlap (by omega)) (disjoint_kmerSupport_of_not_overlap h33)
    (disjoint_kmerSupport_of_not_overlap (by rw [hfw_b]; exact h34))
    (disjoint_kmerSupport_of_not_overlap h43)
    (disjoint_kmerSupport_of_not_overlap (by rw [hfw_b]; exact h44))
    (fun _ h ↦ by
      simp only [doubleMatchEvent_iff] at h
      exact ⟨h.1.1.symm, h.1.2.symm, h.2.1.symm, h.2.2.symm⟩)

/-- Cardinality upper bound for a finite set covered by a three-level `biUnion`/`image`. -/
private lemma card_le_of_biUnion_image {α β γ δ : Type*}
    {F : Finset α} (A : Finset β) (B : β → Finset γ) (C : β → γ → Finset δ)
    (g : β → γ → δ → α) {bB bC : ℕ}
    (hsub : ∀ x ∈ F, ∃ a ∈ A, ∃ b ∈ B a, ∃ c ∈ C a b, g a b c = x)
    (hB : ∀ a, (B a).card ≤ bB) (hC : ∀ a b, (C a b).card ≤ bC) :
    F.card ≤ A.card * (bB * bC) := by
  classical
  have hle : F ⊆ A.biUnion fun a ↦ (B a).biUnion fun b ↦ (C a b).image (g a b) := fun x hx ↦ by
    rcases hsub x hx with ⟨a, ha, b, hb, c, hc, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨a, ha,
      Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩⟩
  calc F.card ≤ _ := Finset.card_le_card hle
    _ ≤ ∑ a ∈ A, (bB * bC) := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ ↦
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun b _ ↦
          Finset.card_image_le.trans (hC a b))).trans
          (by simp only [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right bC (hB a)))
    _ = A.card * (bB * bC) := by simp

/-- AM–GM absorption of the single-coordinate-overlap terms $2 m^2 n^4 k^2 2^{-3k}$ into the
independent and full-overlap bounds. -/
private lemma partial_overlap_bound {m n k : ℕ} (hkn : k ≤ n) :
    2 * (m : ℝ) ^ 2 * (n : ℝ) ^ 4 * (k : ℝ) ^ 2 * ((2 : ℝ) ^ (3 * k))⁻¹ ≤
      (1 / 2 : ℝ) * ((m : ℝ) ^ 4 * (n : ℝ) ^ 6 * ((2 : ℝ) ^ (4 * k))⁻¹) +
        4 * (m : ℝ) ^ 2 * (n : ℝ) ^ 3 * (k : ℝ) ^ 3 * ((2 : ℝ) ^ (2 * k))⁻¹ := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
    have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    let A : ℝ := (m : ℝ) ^ 2 * (n : ℝ) ^ 3 * ((2 : ℝ) ^ (2 * k))⁻¹
    let B : ℝ := (m : ℝ) * (n : ℝ) * (k : ℝ) ^ 2 * ((2 : ℝ) ^ k)⁻¹
    have hA2 : A ^ 2 = (m : ℝ) ^ 4 * (n : ℝ) ^ 6 * ((2 : ℝ) ^ (4 * k))⁻¹ := by
      dsimp [A]; rw [show 4 * k = 2 * k + 2 * k by ring, pow_add, mul_inv]; ring
    have hB2 : B ^ 2 ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ 3 * (k : ℝ) ^ 3 * ((2 : ℝ) ^ (2 * k))⁻¹ := by
      have hB2_eq : B ^ 2 = (m : ℝ) ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 3 * (k : ℝ) *
          ((2 : ℝ) ^ (2 * k))⁻¹ := by
        dsimp [B]; rw [show 2 * k = k + k by ring, pow_add, mul_inv]; ring
      rw [hB2_eq]
      have hfactor :
          (m : ℝ) ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 3 * (k : ℝ) * ((2 : ℝ) ^ (2 * k))⁻¹ ≤
            (m : ℝ) ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 3 * (n : ℝ) * ((2 : ℝ) ^ (2 * k))⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hknR (by positivity)) (by positivity)
      linarith [show (m : ℝ) ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 3 * (n : ℝ) *
          ((2 : ℝ) ^ (2 * k))⁻¹ =
        (m : ℝ) ^ 2 * (n : ℝ) ^ 3 * (k : ℝ) ^ 3 * ((2 : ℝ) ^ (2 * k))⁻¹ by ring]
    have hAB : 2 * (m : ℝ) ^ 2 * (n : ℝ) ^ 4 * (k : ℝ) ^ 2 * ((2 : ℝ) ^ (3 * k))⁻¹ ≤
        2 * A * B := by
      have hAB_eq : 2 * A * B = (m : ℝ) *
          (2 * (m : ℝ) ^ 2 * (n : ℝ) ^ 4 * (k : ℝ) ^ 2 * ((2 : ℝ) ^ (3 * k))⁻¹) := by
        dsimp [A, B]; rw [show 3 * k = 2 * k + k by ring, pow_add, mul_inv]; ring
      rw [hAB_eq]
      exact le_mul_of_one_le_left (by positivity) hm1
    have hsq : 0 ≤ ((1 / 2 : ℝ) * A - 2 * B) ^ 2 := sq_nonneg _
    have hA2_nonneg : 0 ≤ A ^ 2 := sq_nonneg A
    nlinarith

/-- Second moment upper bound for $U$ (`\label{eq:u2}`, `main.tex` lines 804–807):
for $1 \le k \le n$,
$$\mathbb{E}[U^2] \le m^4 n^6 2^{-4k} + 8 m^2 n^3 k^3 2^{-2k}.$$ -/
theorem integral_sq_doubleMatchCount_le {m n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∫ X, (doubleMatchCount k X) ^ 2 ∂(sourceMeasure m n) ≤
      (m : ℝ) ^ 4 * (n : ℝ) ^ 6 * ((2 : ℝ) ^ (4 * k))⁻¹ +
        8 * (m : ℝ) ^ 2 * (n : ℝ) ^ 3 * (k : ℝ) ^ 3 * ((2 : ℝ) ^ (2 * k))⁻¹ := by
  classical
  let Box := doubleMatchBox n k
  let Idx := (Fin m × Fin m) × (Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k))
  let S : Finset Idx := samePosPairs m ×ˢ Box
  have hsum_eq : ∀ X : SeqEnsemble m n, (doubleMatchCount k X) ^ 2 =
      ∑ q ∈ S ×ˢ S, doubleMatchIndicator k q.1.1.1 q.1.1.2 q.1.2 X *
        doubleMatchIndicator k q.2.1.1 q.2.1.2 q.2.2 X := fun X ↦ by
    rw [show doubleMatchCount k X = ∑ q ∈ S, doubleMatchIndicator k q.1.1 q.1.2 q.2 X by
      rw [doubleMatchCount_def, ← Finset.sum_product'], sq, Finset.sum_mul_sum,
      ← Finset.sum_product']
  simp_rw [hsum_eq]; rw [integral_finset_sum_sourceMeasure]
  let f : Idx × Idx → ℝ := fun q ↦ sourceProb m n
    {X | doubleMatchEvent k q.1.1.1 q.1.1.2 q.1.2 X ∧ doubleMatchEvent k q.2.1.1 q.2.1.2 q.2.2 X}
  have hterm : ∀ q : Idx × Idx,
      ∫ X, doubleMatchIndicator k q.1.1.1 q.1.1.2 q.1.2 X *
          doubleMatchIndicator k q.2.1.1 q.2.1.2 q.2.2 X ∂(sourceMeasure m n) = f q := fun q ↦ by
    have hprod : ∀ X : SeqEnsemble m n, doubleMatchIndicator k q.1.1.1 q.1.1.2 q.1.2 X *
          doubleMatchIndicator k q.2.1.1 q.2.1.2 q.2.2 X =
        if doubleMatchEvent k q.1.1.1 q.1.1.2 q.1.2 X ∧
          doubleMatchEvent k q.2.1.1 q.2.1.2 q.2.2 X then 1 else 0 := by
      intro X; rw [doubleMatchIndicator_def, doubleMatchIndicator_def,
        doubleMatchEvent_iff, doubleMatchEvent_iff]
      split_ifs <;> simp_all
    simp_rw [hprod]; exact integral_indicator_eq_sourceProb _
  simp_rw [hterm]
  let C₁a : Idx × Idx → Prop := fun q ↦
    q.1.1 = q.2.1 ∧ q.2.2.1 ∈ ovFinset (n + 1 - k) k q.1.2.1.val ∧
      q.2.2.2.1 ∉ ovFinset (n + 1 - k) k q.1.2.2.1.val ∧
      q.2.2.2.2 ∈ rowJOverlapFinset n k q.1.2 (q.2.2.2.1.val - q.2.2.1.val)
  let C₁b : Idx × Idx → Prop := fun q ↦
    q.1.1 = q.2.1 ∧ q.2.2.1 ∉ ovFinset (n + 1 - k) k q.1.2.1.val ∧
      q.2.2.2.1 ∈ ovFinset (n + 1 - k) k q.1.2.2.1.val ∧
      q.2.2.2.2 ∈ rowJOverlapFinset n k q.1.2 (q.2.2.2.1.val - q.2.2.1.val)
  let C₂ : Idx × Idx → Prop := fun q ↦
    q.1.1 = q.2.1 ∧ q.2.2.1 ∈ ovFinset (n + 1 - k) k q.1.2.1.val ∧
      q.2.2.2.1 ∈ ovFinset (n + 1 - k) k q.1.2.2.1.val ∧
      q.2.2.2.2 ∈ rowJOverlapFinset n k q.1.2 (q.2.2.2.1.val - q.2.2.1.val)
  let C₀ : Idx × Idx → Prop := fun q ↦ ¬ C₁a q ∧ ¬ C₁b q ∧ ¬ C₂ q
  have hpoint : ∀ q ∈ S ×ˢ S,
      f q ≤ (if C₀ q then ((2 : ℝ) ^ (4 * k))⁻¹ else 0) +
        (if C₁a q then ((2 : ℝ) ^ (3 * k))⁻¹ else 0) +
        (if C₁b q then ((2 : ℝ) ^ (3 * k))⁻¹ else 0) +
        (if C₂ q then ((2 : ℝ) ^ (2 * k))⁻¹ else 0) := by
    intro q hq; rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    rcases Finset.mem_product.mp hq1 with ⟨hp1, ha⟩; rcases Finset.mem_product.mp hq2 with ⟨hp2, hb⟩
    have hij : q.1.1.1 ≠ q.1.1.2 := ne_of_lt (mem_samePosPairs.mp hp1)
    by_cases hC1a : C₁a q
    · have hle : f q ≤ ((2 : ℝ) ^ (3 * k))⁻¹ := by
        dsimp [f]; rw [← hC1a.1]
        exact sourceProb_two_double_match_self_le_three_right hij ha hb hC1a.2.2.1
      have : ¬ C₀ q := fun h ↦ h.1 hC1a
      split_ifs <;> linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ (4 * k))⁻¹ by positivity,
        show (0 : ℝ) ≤ ((2 : ℝ) ^ (3 * k))⁻¹ by positivity,
        show (0 : ℝ) ≤ ((2 : ℝ) ^ (2 * k))⁻¹ by positivity]
    · by_cases hC1b : C₁b q
      · have hle : f q ≤ ((2 : ℝ) ^ (3 * k))⁻¹ := by
          dsimp [f]; rw [← hC1b.1]
          exact sourceProb_two_double_match_self_le_three_left hij ha hb hC1b.2.1
        have : ¬ C₀ q := fun h ↦ h.2.1 hC1b
        split_ifs <;> linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ (4 * k))⁻¹ by positivity,
          show (0 : ℝ) ≤ ((2 : ℝ) ^ (3 * k))⁻¹ by positivity,
          show (0 : ℝ) ≤ ((2 : ℝ) ^ (2 * k))⁻¹ by positivity]
      · by_cases hC2 : C₂ q
        · have hle : f q ≤ ((2 : ℝ) ^ (2 * k))⁻¹ := by
            dsimp [f]; rw [← hC2.1]; exact sourceProb_two_double_match_self_le_two hij ha
          have : ¬ C₀ q := fun h ↦ h.2.2 hC2; split_ifs; linarith
        · have hC0 : C₀ q := ⟨hC1a, hC1b, hC2⟩
          have hle : f q ≤ ((2 : ℝ) ^ (4 * k))⁻¹ := by
            by_cases hpq : q.1.1 = q.2.1
            · dsimp [f]; rw [← hpq]
              by_cases hJ : q.2.2.2.2 ∈ rowJOverlapFinset n k q.1.2 (q.2.2.2.1.val - q.2.2.1.val)
              · have hno1 : q.2.2.1 ∉ ovFinset (n + 1 - k) k q.1.2.1.val := fun hov1 ↦ by
                  by_cases hov2 : q.2.2.2.1 ∈ ovFinset (n + 1 - k) k q.1.2.2.1.val <;>
                    [exact hC2 ⟨hpq, hov1, hov2, hJ⟩; exact hC1a ⟨hpq, hov1, hov2, hJ⟩]
                exact sourceProb_two_double_match_self_le_four_of_rowI hij ha hb hno1
                  (fun hov2 ↦ hC1b ⟨hpq, hno1, hov2, hJ⟩)
              · exact sourceProb_two_double_match_self_le_four_of_rowJ hij ha hb hJ
            · exact sourceProb_two_double_match_of_ne hp1 hp2 hpq ha hb
          simp [hC0, hC1a, hC1b, hC2, hle]
  have hsum_le := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
    mul_zero, add_zero] at hsum_le
  have hpm : (samePosPairs m).card ≤ m ^ 2 := by
    simpa [Fintype.card_prod, Fintype.card_fin, sq] using Finset.card_le_univ (samePosPairs m)
  have h16box : 16 * Box.card ≤ n ^ 3 := card_doubleMatchBox_mul_sixteen_le hk
  have hbox_le : Box.card ≤ n ^ 3 := by omega
  have hScard16 : 16 * S.card ≤ m ^ 2 * n ^ 3 := by
    rw [Finset.card_product]
    calc 16 * ((samePosPairs m).card * Box.card)
        = (samePosPairs m).card * (16 * Box.card) := by ring
      _ ≤ m ^ 2 * n ^ 3 := Nat.mul_le_mul hpm h16box
  have hScard : S.card ≤ m ^ 2 * n ^ 3 := by
    rw [Finset.card_product]; exact Nat.mul_le_mul hpm hbox_le
  have h0_card : (((S ×ˢ S).filter C₀).card : ℝ) ≤ (1 / 2 : ℝ) * (m : ℝ) ^ 4 * (n : ℝ) ^ 6 := by
    have hnat : 16 * ((S ×ˢ S).filter C₀).card ≤ m ^ 4 * n ^ 6 :=
      (Nat.mul_le_mul_left 16 (Finset.card_filter_le _ _)).trans
        (by rw [Finset.card_product, ← mul_assoc]; exact
          (Nat.mul_le_mul hScard16 hScard).trans_eq (by ring))
    have h2 : 2 * ((S ×ˢ S).filter C₀).card ≤ m ^ 4 * n ^ 6 := by omega
    have hcast : ((2 * ((S ×ˢ S).filter C₀).card : ℕ) : ℝ) ≤ ((m ^ 4 * n ^ 6 : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at hcast; linarith
  have h1a_card :
      (((S ×ˢ S).filter C₁a).card : ℝ) ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ 4 * (k : ℝ) ^ 2 := by
    have h1 := card_le_of_biUnion_image (F := (S ×ˢ S).filter C₁a) (S ×ˢ doubleMatchBox2 n k)
      (fun x ↦ ovFinset (n + 1 - k) k x.1.2.1.val)
      (fun x b₁ ↦ rowJOverlapFinset n k x.1.2 (x.2.val - b₁.val))
      (fun x b₁ b₃ ↦ (x.1, (x.1.1, (b₁, x.2, b₃))))
      (fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqS, hpeq, hov1, _, hJ⟩
        rcases Finset.mem_product.mp hqS with ⟨hq1, hq2⟩
        have hbox2 := (Finset.mem_product.mp hq2).2
        dsimp only [Box] at hbox2; rw [doubleMatchBox_def] at hbox2
        exact ⟨(q.1, q.2.2.2.1), Finset.mem_product.mpr ⟨hq1,
          (Finset.mem_product.mp (Finset.mem_product.mp hbox2).2).1⟩,
          q.2.2.1, hov1, q.2.2.2.2, hJ, by ext <;> simp [hpeq]⟩)
      (fun _ ↦ card_ovFinset_le _ _ _) (fun x _ ↦ card_rowJOverlapFinset_le n k x.1.2 _)
    have hnat : ((S ×ˢ S).filter C₁a).card ≤ m ^ 2 * n ^ 4 * k ^ 2 :=
      (h1.trans_eq (by dsimp [S]; rw [Finset.card_product, Finset.card_product]; ring)).trans
        ((Nat.mul_le_mul_right (k ^ 2) (Nat.mul_le_mul (Nat.mul_le_mul hpm h16box)
          (card_doubleMatchBox2_le hk))).trans_eq (by ring))
    exact_mod_cast hnat
  have h1b_card :
      (((S ×ˢ S).filter C₁b).card : ℝ) ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ 4 * (k : ℝ) ^ 2 := by
    have hb1_le : (doubleMatchBox1 n k).card ≤ n := by
      have := card_doubleMatchBox1_mul_four_le (n := n) hk; omega
    have h1 := card_le_of_biUnion_image (F := (S ×ˢ S).filter C₁b) (S ×ˢ doubleMatchBox1 n k)
      (fun x ↦ ovFinset (n + 1 - k) k x.1.2.2.1.val)
      (fun x b₂ ↦ rowJOverlapFinset n k x.1.2 (b₂.val - x.2.val))
      (fun x b₂ b₃ ↦ (x.1, (x.1.1, (x.2, b₂, b₃))))
      (fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqS, hpeq, _, hov2, hJ⟩
        rcases Finset.mem_product.mp hqS with ⟨hq1, hq2⟩
        have hbox2 := (Finset.mem_product.mp hq2).2
        dsimp only [Box] at hbox2; rw [doubleMatchBox_def] at hbox2
        exact ⟨(q.1, q.2.2.1), Finset.mem_product.mpr ⟨hq1,
          (Finset.mem_product.mp hbox2).1⟩,
          q.2.2.2.1, hov2, q.2.2.2.2, hJ, by ext <;> simp [hpeq]⟩)
      (fun _ ↦ card_ovFinset_le _ _ _) (fun x _ ↦ card_rowJOverlapFinset_le n k x.1.2 _)
    have hnat : ((S ×ˢ S).filter C₁b).card ≤ m ^ 2 * n ^ 4 * k ^ 2 :=
      (h1.trans_eq (by dsimp [S]; rw [Finset.card_product, Finset.card_product]; ring)).trans
        ((Nat.mul_le_mul_right (k ^ 2)
          (Nat.mul_le_mul (Nat.mul_le_mul hpm h16box) hb1_le)).trans_eq (by ring))
    exact_mod_cast hnat
  have h2_card :
      (((S ×ˢ S).filter C₂).card : ℝ) ≤ 2 * (m : ℝ) ^ 2 * (n : ℝ) ^ 3 * (k : ℝ) ^ 3 := by
    have h1 := card_le_of_biUnion_image (F := (S ×ˢ S).filter C₂) S
      (fun q₁ ↦ ovFinset (n + 1 - k) k q₁.2.1.val ×ˢ ovFinset (n + 1 - k) k q₁.2.2.1.val)
      (fun q₁ b ↦ rowJOverlapFinset n k q₁.2 (b.2.val - b.1.val))
      (fun q₁ b b₃ ↦ (q₁, (q₁.1, (b.1, b.2, b₃))))
      (fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqS, hpeq, hov1, hov2, hJ⟩
        exact ⟨q.1, (Finset.mem_product.mp hqS).1, (q.2.2.1, q.2.2.2.1),
          Finset.mem_product.mpr ⟨hov1, hov2⟩, q.2.2.2.2, hJ, by ext <;> simp [hpeq]⟩)
      (fun _ ↦ by
        rw [Finset.card_product]; exact Nat.mul_le_mul (card_ovFinset_le _ _ _)
          (card_ovFinset_le _ _ _))
      (fun q₁ _ ↦ card_rowJOverlapFinset_le n k q₁.2 _)
    have hnat : ((S ×ˢ S).filter C₂).card ≤ 2 * m ^ 2 * n ^ 3 * k ^ 3 :=
      (h1.trans_eq (by dsimp [S]; rw [Finset.card_product]; ring)).trans
        ((Nat.mul_le_mul_right (2 * k ^ 3) (Nat.mul_le_mul hpm h16box)).trans_eq (by ring))
    exact_mod_cast hnat
  have hmid := partial_overlap_bound (m := m) hkn
  have h2k_pos : (0 : ℝ) ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ 3 * (k : ℝ) ^ 3 * ((2 : ℝ) ^ (2 * k))⁻¹ := by
    positivity
  calc ∑ q ∈ S ×ˢ S, f q
      ≤ (((S ×ˢ S).filter C₀).card : ℝ) * ((2 : ℝ) ^ (4 * k))⁻¹ +
        (((S ×ˢ S).filter C₁a).card : ℝ) * ((2 : ℝ) ^ (3 * k))⁻¹ +
        (((S ×ˢ S).filter C₁b).card : ℝ) * ((2 : ℝ) ^ (3 * k))⁻¹ +
        (((S ×ˢ S).filter C₂).card : ℝ) * ((2 : ℝ) ^ (2 * k))⁻¹ := hsum_le
    _ ≤ ((1 / 2 : ℝ) * (m : ℝ) ^ 4 * (n : ℝ) ^ 6) * ((2 : ℝ) ^ (4 * k))⁻¹ +
        ((m : ℝ) ^ 2 * (n : ℝ) ^ 4 * (k : ℝ) ^ 2) * ((2 : ℝ) ^ (3 * k))⁻¹ +
        ((m : ℝ) ^ 2 * (n : ℝ) ^ 4 * (k : ℝ) ^ 2) * ((2 : ℝ) ^ (3 * k))⁻¹ +
        (2 * (m : ℝ) ^ 2 * (n : ℝ) ^ 3 * (k : ℝ) ^ 3) * ((2 : ℝ) ^ (2 * k))⁻¹ := by gcongr
    _ ≤ (m : ℝ) ^ 4 * (n : ℝ) ^ 6 * ((2 : ℝ) ^ (4 * k))⁻¹ +
        8 * (m : ℝ) ^ 2 * (n : ℝ) ^ 3 * (k : ℝ) ^ 3 * ((2 : ℝ) ^ (2 * k))⁻¹ := by linarith

/-- Second moment upper bound for `flankedDoubleMatchCount` ($U^\circ \le U$). -/
theorem integral_sq_flankedDoubleMatchCount_le {m n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∫ X, (flankedDoubleMatchCount k X) ^ 2 ∂(sourceMeasure m n) ≤
      (m : ℝ) ^ 4 * (n : ℝ) ^ 6 * ((2 : ℝ) ^ (4 * k))⁻¹ +
        8 * (m : ℝ) ^ 2 * (n : ℝ) ^ 3 * (k : ℝ) ^ 3 * ((2 : ℝ) ^ (2 * k))⁻¹ :=
  (integral_mono_sourceMeasure fun X ↦ pow_le_pow_left₀ (flankedDoubleMatchCount_nonneg X)
    (flankedDoubleMatchCount_le_doubleMatchCount X) 2).trans
    (integral_sq_doubleMatchCount_le hk hkn)

/-- **Second Converse Regime** (`main.tex` lines 783–833): If $\alpha > 0$, $\beta > 0$, and
$\beta < \alpha + 3/2$, then $(\alpha, \beta)$ is not feasible ($(\alpha, \beta) \notin
\mathcal{F}$). -/
theorem not_isFeasiblePair_of_lt_add_three_halves {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ : β < α + 3 / 2) : ¬ IsFeasiblePair α β := by
  rw [isFeasiblePair_iff]; rintro ⟨_, _, hrec⟩
  have herr := (tendsto_reconstructs_one_iff_tendsto_errorEvent_zero α β).mp hrec
  have hev_dom2 := eventually_mul_kSeq_pow_two_pow_le (C := 8) hα hβ0 3 2 3
    (by push_cast; linarith)
  have hev_lb : ∀ᶠ n : ℕ in atTop, (1 / 8192 : ℝ) ^ 2 / 2 ≤
      sourceProb (mSeq α n) n (errorEvent (mSeq α n) n (kSeq β n)) := by
    filter_upwards [eventually_two_le_mSeq_and_half_rpow_le hα,
      eventually_two_le_kSeq_and_lt hβ0, eventually_mul_kSeq_add_two_le hβ0 16,
      hev_dom2] with n ⟨hm2, _⟩ ⟨hk2, _⟩ hkn16 hdom2
    let m := mSeq α n; let k := kSeq β n; have hkn12 : 12 * (k + 2) ≤ n := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hchoose := quarter_mul_sq_le_choose_two hm2
    have hbox_lb : (1 / 8 : ℝ) * (n : ℝ) ≤ (((n - k + 1) / 4 - k - 1 : ℕ) : ℝ) := by
      have hcast : (n : ℝ) ≤ ((8 * ((n - k + 1) / 4 - k - 1) : ℕ) : ℝ) :=
        by exact_mod_cast (by omega : n ≤ _)
      push_cast at hcast; linarith
    let M : ℝ := (m : ℝ) ^ 2 * (n : ℝ) ^ 3 * ((2 : ℝ) ^ (2 * k))⁻¹
    have hEU_ge : (1 / 8192 : ℝ) * M ≤ ∫ X, flankedDoubleMatchCount k X ∂(sourceMeasure m n) := by
      refine le_trans ?_ (integral_flankedDoubleMatchCount_ge hkn12)
      have hcube : ((1 / 8 : ℝ) * (n : ℝ)) ^ 3 ≤ (((n - k + 1) / 4 - k - 1 : ℕ) : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hbox_lb 3
      calc (1 / 8192 : ℝ) * M
          = (1 / 4 : ℝ) * ((1 / 4 : ℝ) * (m : ℝ) ^ 2) * (((1 / 8 : ℝ) * (n : ℝ)) ^ 3) *
              ((2 : ℝ) ^ (2 * k))⁻¹ := by dsimp [M]; ring
        _ ≤ (1 / 4 : ℝ) * (Nat.choose m 2 : ℝ) * (((n - k + 1) / 4 - k - 1 : ℕ) : ℝ) ^ 3 *
              ((2 : ℝ) ^ (2 * k))⁻¹ := by gcongr
    have hEU2_le : ∫ X, (flankedDoubleMatchCount k X) ^ 2 ∂(sourceMeasure m n) ≤ 2 * M ^ 2 := by
      have h1 := integral_sq_flankedDoubleMatchCount_le (m := m) (n := n) (k := k)
        (by omega) (by omega)
      have h3 := mul_pow_two_pow_inv_le (c := 3) (d := 2) hdom2
      have hM2 : M ^ 2 = (m : ℝ) ^ 4 * (n : ℝ) ^ 6 * ((2 : ℝ) ^ (4 * k))⁻¹ := by
        dsimp [M]; rw [show 4 * k = 2 * k + 2 * k by ring, pow_add, mul_inv]; ring
      norm_num at h3; linarith
    exact sourceProb_errorEvent_ge_of_moments (flankedDoubleMatchCount k)
      (setOf_flankedDoubleMatchCount_pos_subset_errorEvent m n k) (by norm_num) (by positivity)
      hEU_ge hEU2_le
  have hev_lt := herr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < (1 / 8192 : ℝ) ^ 2 / 2))
  rcases (hev_lb.and hev_lt).exists with ⟨n, hge, hlt⟩; linarith

/-- **Combined Outer Bound** (`\label{thm:main}`, `main.tex` lines 369, 831–832):
If $\alpha > 0$, $\beta > 0$, and $\beta < \max(2\alpha + 1, \alpha + 3/2)$, then
$(\alpha, \beta)$ is not feasible. -/
theorem not_isFeasiblePair_of_lt_max {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ : β < max (2 * α + 1) (α + 3 / 2)) : ¬ IsFeasiblePair α β := by
  rcases lt_max_iff.mp hβ with h1 | h2
  · exact not_isFeasiblePair_of_lt_two_mul_add_one hα hβ0 h1
  · exact not_isFeasiblePair_of_lt_add_three_halves hα hβ0 h2

/-- **Outer Bound** on `feasibilityRegion` ($\mathcal{F}$) (`\label{thm:main}`, `main.tex`
line 369): if $\alpha > 0$, $\beta > 0$, and $\beta < \max(2\alpha + 1, \alpha + 3/2)$, then
$(\alpha, \beta) \notin \mathcal{F}$. -/
theorem not_mem_feasibilityRegion_of_lt_max {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ : β < max (2 * α + 1) (α + 3 / 2)) : (α, β) ∉ feasibilityRegion := by
  rw [mem_feasibilityRegion]; exact not_isFeasiblePair_of_lt_max hα hβ0 hβ

/-- Main characterization of the feasibility region $\mathcal{F}$ (`\label{thm:main}`, `main.tex`
lines 365–371): for any $\alpha > 0$ and $\beta > 0$, `feasibilityRegion` satisfies:
1. $(\alpha, \beta) \in \mathcal{F}$ if $\beta > \max(2\alpha + 1, \alpha + 2)$;
2. $(\alpha, \beta) \notin \mathcal{F}$ if $\beta < \max(2\alpha + 1, \alpha + 3/2)$. -/
theorem theorem_main {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (max (2 * α + 1) (α + 2) < β → (α, β) ∈ feasibilityRegion) ∧
    (β < max (2 * α + 1) (α + 3 / 2) → (α, β) ∉ feasibilityRegion) :=
  ⟨mem_feasibilityRegion_of_max_lt hα, not_mem_feasibilityRegion_of_lt_max hα hβ⟩

end Papers.arxiv_2305_05820
