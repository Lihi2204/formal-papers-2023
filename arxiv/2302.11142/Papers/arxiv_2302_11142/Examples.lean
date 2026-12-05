module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Mondal and Nesar Hossain, "Rough
   Statistical Convergence of Double Sequences in Probabilistic Normed Spaces", arXiv:2302.11142
   (2023-02-21), https://arxiv.org/abs/2302.11142. Original paper copyright (c) 2023 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability). Modifications: mathematical statements and
   proofs translated and formalized in Lean 4; no endorsement by the original authors or licensors
   is implied. See README.md.
-/

public import Papers.arxiv_2302_11142.Defs

/-!
# Worked Examples and Remarks for Rough Double Statistical Convergence

Concrete examples and remark witnesses for Mondal–Hossain, *Rough statistical convergence of
double sequences in probabilistic normed spaces* (`arXiv:2302.11142`, Sections 2–3):

1. Continuous triangular norms (`TNorm.godel`, `TNorm.product`, `TNorm.lukasiewicz`) and the
   canonical normed probabilistic norm `normProbNorm X` with single-sequence convergence
   equivalence.
2. Non-uniqueness of rough double limits and rough statistical double limits under
   `heavisideProbNorm ℝ`.
3. Limit set evaluations for `ex31Seq`, `ex32Seq`, and `ex32Subseq` under `heavisideProbNorm ℝ`
   and `normProbNorm ℝ`, together with strict inclusion of rough double limits inside rough
   statistical double limits and failure of arbitrary subsequence inheritance.

## Main declarations (`namespace Papers.arxiv_2302_11142`)

- `example21_continuous_tnorms`, `example22_normProbNorm_equiv`,
  `exists_pnsRoughDoubleTendsto_not_unique`, `instDecidableExistsEqSq`.
- `ex31Seq`, `ex31Seq_def`, `ex31Seq_apply`, `pnsRoughDoubleLimSet_ex31Seq_empty`,
  `pnsRoughDoubleLimSet_normProbNorm_ex31Seq_empty`,
  `pnsRoughDoubleLimSet_heaviside_ex31Seq_empty`, `pnsRoughStatDoubleLimSet_heaviside_ex31Seq_eq`,
  `pnsRoughDoubleLimSet_ssubset_pnsRoughStatDoubleLimSet_ex31Seq`,
  `exists_pnsRoughStatDoubleLimSet_nonempty_and_pnsRoughDoubleLimSet_empty`,
  `pnsRoughStatDoubleLimSet_normProbNorm_ex31Seq_empty`,
  `not_pnsRoughStatDoubleLimSet_normProbNorm_ex31Seq_eq_Icc`.
- `ex32Seq`, `ex32Seq_def`, `ex32Seq_apply`, `ex32Subseq`, `ex32Subseq_def`, `ex32Subseq_apply`,
  `pnsRoughStatDoubleLimSet_heaviside_ex32Seq_eq`, `exists_pnsRoughStatDoubleTendsto_not_unique`,
  `pnsRoughStatDoubleLimSet_heaviside_ex32Subseq_empty`,
  `pnsRoughStatDoubleLimSet_normProbNorm_ex32Seq_eq`,
  `not_pnsRoughStatDoubleLimSet_normProbNorm_ex32Seq_eq_Icc`,
  `pnsRoughStatDoubleLimSet_normProbNorm_ex32Subseq_empty`,
  `not_forall_subseq_subset_pnsRoughStatDoubleLimSet`.

## Source correspondence

From `main.tex` (`arXiv:2302.11142`):

- Section 2 Examples 2.1–2.2 (`main.tex` lines 78–85, 101–103) and Section 3 Remarks `(b)`, `(d)`
  (`main.tex` lines 156, 158): `example21_continuous_tnorms`, `example22_normProbNorm_equiv`,
  `exists_pnsRoughDoubleTendsto_not_unique`, `exists_pnsRoughStatDoubleTendsto_not_unique`.
- , , and following Remarks (`main.tex` lines 163–186):
  `ex31Seq`, `pnsRoughDoubleLimSet_ex31Seq_empty`,
  `pnsRoughDoubleLimSet_normProbNorm_ex31Seq_empty`,
  `pnsRoughDoubleLimSet_heaviside_ex31Seq_empty`, `pnsRoughStatDoubleLimSet_heaviside_ex31Seq_eq`,
  `pnsRoughDoubleLimSet_ssubset_pnsRoughStatDoubleLimSet_ex31Seq`,
  `exists_pnsRoughStatDoubleLimSet_nonempty_and_pnsRoughDoubleLimSet_empty`,
  `pnsRoughStatDoubleLimSet_normProbNorm_ex31Seq_empty`,
  `not_pnsRoughStatDoubleLimSet_normProbNorm_ex31Seq_eq_Icc`, `ex32Seq`, `ex32Subseq`,
  `pnsRoughStatDoubleLimSet_heaviside_ex32Seq_eq`,
  `pnsRoughStatDoubleLimSet_heaviside_ex32Subseq_empty`,
  `pnsRoughStatDoubleLimSet_normProbNorm_ex32Seq_eq`,
  `not_pnsRoughStatDoubleLimSet_normProbNorm_ex32Seq_eq_Icc`,
  `pnsRoughStatDoubleLimSet_normProbNorm_ex32Subseq_empty`,
  `not_forall_subseq_subset_pnsRoughStatDoubleLimSet`.

## Formalization notes

- ** and  (`main.tex` lines 163–182)**: under `normProbNorm ℝ`,
  quantifying over all `λ ∈ (0, 1)` forces `‖x - β‖ < λ (r + ε) / (1 - λ)` as `λ → 0⁺`, giving
  `pnsRoughStatDoubleLimSet (normProbNorm ℝ) ex31Seq r = ∅` and
  `pnsRoughStatDoubleLimSet (normProbNorm ℝ) ex32Seq r = {0}` (`r ≥ 0`); the interval formulas
  `[1 - r, r - 1]` and `[-r, r]` hold under `heavisideProbNorm ℝ`.
-/

public section

namespace Papers.arxiv_2302_11142

open Filter Set PaperLib
open scoped Topology
open ProbabilisticNorm

/-- Constructive decidability of whether `m : ℕ` is a perfect square `∃ i : ℕ, m = i ^ 2`. -/
scoped instance instDecidableExistsEqSq (m : ℕ) : Decidable (∃ i : ℕ, m = i ^ 2) :=
  decidable_of_iff (∃ i ∈ Finset.Iic m, m = i ^ 2)
    ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_Iic.mpr (hi ▸ Nat.le_self_pow two_ne_zero i), hi⟩⟩

/-! ### Private Density, Threshold, and Coercivity Helpers -/

private lemma not_hasDoubleDensity_zero_of_subset_pos {S K : Set (ℕ × ℕ)} {d : ℝ}
    (hS : DoubleSequence.HasDoubleDensity S d) (hd : 0 < d) (hsub : S ⊆ K) :
    ¬ DoubleSequence.HasDoubleDensity K 0 :=
  fun hK ↦ by linarith [hS.mono_le hsub hK]

private lemma normProbNorm_thresh_div {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    c / (t + c) ∈ Set.Ioo (0 : ℝ) 1 ∧ (c / (t + c)) * t / (1 - c / (t + c)) = c := by
  have hden : 0 < t + c := add_pos ht hc
  refine ⟨⟨div_pos hc hden, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩
  have h1 : 1 - c / (t + c) = t / (t + c) := by rw [one_sub_div hden.ne']; ring
  have h2 : c / (t + c) * t = c * (t / (t + c)) := by ring
  rw [h1, h2, mul_div_cancel_right₀ c (div_pos ht hden).ne']

private lemma hasDoubleDensity_even_sdiff_sqOrSq :
    DoubleSequence.HasDoubleDensity
      ({p : ℕ × ℕ | Even (p.1 + p.2)} ∩
        {p : ℕ × ℕ | (∃ i : ℕ, p.1 = i ^ 2) ∨ (∃ i : ℕ, p.2 = i ^ 2)}ᶜ) (1 / 2) :=
  DoubleSequence.hasDoubleDensity_even_add_even.inter_compl_zero
    DoubleSequence.hasDoubleDensity_square_or_square_zero

private lemma hasDoubleDensity_odd_sdiff_sqOrSq :
    DoubleSequence.HasDoubleDensity
      ({p : ℕ × ℕ | Odd (p.1 + p.2)} ∩
        {p : ℕ × ℕ | (∃ i : ℕ, p.1 = i ^ 2) ∨ (∃ i : ℕ, p.2 = i ^ 2)}ᶜ) (1 / 2) :=
  DoubleSequence.hasDoubleDensity_odd_add_odd.inter_compl_zero
    DoubleSequence.hasDoubleDensity_square_or_square_zero

private lemma pnsRoughDoubleTendsto_heaviside_const_of_norm_le {X : Type*}
    [SeminormedAddCommGroup X] (c β : X) {r : ℝ} (hle : ‖c - β‖ ≤ r) :
    PnsRoughDoubleTendsto (heavisideProbNorm X) (fun _ _ ↦ c) r β := by
  rw [pnsRoughDoubleTendsto_iff]
  refine fun ε hε lam hlam ↦ ⟨0, fun _ _ _ _ ↦ ?_⟩
  rw [heavisideProbNorm_of_lt (lt_of_le_of_lt hle (by linarith))]; linarith [hlam.1]

private lemma pnsRoughStatDoubleLimSet_normProbNorm_empty_of_parity {x : ℕ → ℕ → ℝ}
    {S₁ S₂ : Set (ℕ × ℕ)} {d₁ d₂ : ℝ} (hS₁ : DoubleSequence.HasDoubleDensity S₁ d₁)
    (hd₁ : 0 < d₁) (hx₁ : ∀ p ∈ S₁, x p.1 p.2 = 1)
    (hS₂ : DoubleSequence.HasDoubleDensity S₂ d₂) (hd₂ : 0 < d₂)
    (hx₂ : ∀ p ∈ S₂, x p.1 p.2 = -1) (r : ℝ) :
    pnsRoughStatDoubleLimSet (normProbNorm ℝ) x r = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro β hβ
  rw [mem_pnsRoughStatDoubleLimSet_iff, pnsRoughStatDoubleTendsto_iff] at hβ
  by_cases hr0 : r < 0
  · refine not_hasDoubleDensity_zero_of_subset_pos DoubleSequence.hasDoubleDensity_univ zero_lt_one
      (fun p _ ↦ ?_) (hβ (-r / 2) (by linarith) (1 / 2) ⟨by norm_num, by norm_num⟩)
    rw [Set.mem_ofPred_eq, normProbNorm_of_nonpos _ (by linarith)]; norm_num
  · obtain ⟨hlam, hthresh⟩ := normProbNorm_thresh_div (t := r + 1) (c := 1) (by linarith) one_pos
    have hd := hβ 1 one_pos _ hlam
    by_cases hβ0 : 0 ≤ β
    · refine not_hasDoubleDensity_zero_of_subset_pos hS₂ hd₂ (fun p hp ↦ ?_) hd
      rw [Set.mem_ofPred_eq, normProbNorm_le_one_sub_iff (by linarith) hlam.2, hthresh, hx₂ p hp,
        Real.norm_eq_abs, show (-1 : ℝ) - β = -(β + 1) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith
    · refine not_hasDoubleDensity_zero_of_subset_pos hS₁ hd₁ (fun p hp ↦ ?_) hd
      rw [Set.mem_ofPred_eq, normProbNorm_le_one_sub_iff (by linarith) hlam.2, hthresh, hx₁ p hp,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith

private lemma mul_atTop_of_ge_id {f : ℕ → ℕ} (hf : ∀ k, k ≤ f k) (B : ℝ) :
    ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → B ≤ (f m : ℝ) * (f n : ℝ) := by
  rcases exists_nat_gt B with ⟨N₀, hN₀⟩
  refine ⟨N₀ + 1, fun m n hm hn ↦ ?_⟩
  have hmR : ((N₀ + 1 : ℕ) : ℝ) ≤ (f m : ℝ) := Nat.cast_le.mpr (hm.trans (hf m))
  have hnR : (1 : ℝ) ≤ (f n : ℝ) :=
    (Nat.one_le_cast (α := ℝ)).mpr ((by omega : 1 ≤ N₀ + 1).trans (hn.trans (hf n)))
  have hBN : B < ((N₀ + 1 : ℕ) : ℝ) := hN₀.trans (by push_cast; linarith)
  nlinarith [Nat.cast_nonneg (α := ℝ) (N₀ + 1)]

private lemma pnsRoughStatClusterSet_eq_empty_of_atTop {ϑ : ℝ → ℝ → ℝ} {T : TNorm}
    (hϑ : IsProbabilisticNorm ϑ T) {x : ℕ → ℕ → ℝ}
    (hx : ∀ B : ℝ, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → B ≤ x m n) (r : ℝ) :
    pnsRoughStatClusterSet ϑ x r = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro ξ hξ
  rw [mem_pnsRoughStatClusterSet_iff] at hξ
  by_cases hr1 : r + 1 ≤ 0
  · refine hξ 1 one_pos (1 / 2) ⟨by norm_num, by norm_num⟩
      (DoubleSequence.hasDoubleDensity_empty.zero_of_subset fun p hp ↦ ?_)
    rw [Set.mem_ofPred_eq, hϑ.eq_zero_of_nonpos _ hr1] at hp; linarith
  · have hr_pos : 0 < r + 1 := lt_of_not_ge hr1
    rcases hϑ.exists_lt_one_of_ne_zero (one_ne_zero : (1 : ℝ) ≠ 0) with ⟨t₀, ht₀, ht₀_lt⟩
    have hnonneg : 0 ≤ ϑ 1 t₀ := hϑ.nonneg 1 t₀
    set lam : ℝ := (1 - ϑ 1 t₀) / 2
    have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [lam]; linarith, by dsimp [lam]; linarith⟩
    have hlt_lam : ϑ 1 t₀ < 1 - lam := by dsimp [lam]; linarith
    rcases hx (ξ + (r + 1) / t₀ + 1) with ⟨N, hN⟩
    refine hξ 1 one_pos lam hlam
      ((DoubleSequence.hasDoubleDensity_fst_lt_or_snd_lt_zero N).zero_of_subset fun p hp ↦ ?_)
    rw [Set.mem_ofPred_eq] at hp ⊢
    by_contra! hge
    have hbound : (r + 1) / t₀ + 1 ≤ x p.1 p.2 - ξ := by linarith [hN p.1 p.2 hge.1 hge.2]
    have hd_pos : 0 < x p.1 p.2 - ξ := lt_of_lt_of_le (by positivity) hbound
    have hrad_le : (r + 1) / |x p.1 p.2 - ξ| ≤ t₀ := by
      rw [abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      have hmul : (r + 1) / t₀ * t₀ = r + 1 := div_mul_cancel₀ (r + 1) ht₀.ne'
      nlinarith
    have hval : ϑ (x p.1 p.2 - ξ) (r + 1) ≤ ϑ 1 t₀ := by
      rw [show x p.1 p.2 - ξ = (x p.1 p.2 - ξ) • (1 : ℝ) by simp,
        hϑ.smul_apply (x p.1 p.2 - ξ) hd_pos.ne' 1 hr_pos]
      exact hϑ.monotone 1 hrad_le
    linarith

/-! ### Preliminaries Examples and Non-Uniqueness of Rough Double Limits -/

/-- The Gödel (minimum), product, and Łukasiewicz triangular norms are jointly continuous on
`[0, 1] × [0, 1]`. -/
theorem example21_continuous_tnorms :
    TNorm.godel.IsContinuous ∧ TNorm.product.IsContinuous ∧ TNorm.lukasiewicz.IsContinuous :=
  ⟨TNorm.isContinuous_godel, TNorm.isContinuous_product, TNorm.isContinuous_lukasiewicz⟩

/-- Every real normed vector space `X` equipped with `normProbNorm X` is a probabilistic normed
space under `TNorm.godel`, and single-sequence `PnsTendsto` in `normProbNorm X` is equivalent to
convergence in the norm topology of `X`. -/
theorem example22_normProbNorm_equiv (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsProbabilisticNorm (normProbNorm X) TNorm.godel ∧
      ∀ (x : ℕ → X) (ξ : X),
        PnsTendsto (normProbNorm X) x ξ ↔ Filter.Tendsto x Filter.atTop (𝓝 ξ) := by
  refine ⟨instIsProbabilisticNormNormProbNormGodel X, fun x ξ ↦ ?_⟩
  rw [pnsTendsto_iff_tendsto (instIsProbabilisticNormNormProbNormGodel X),
    pnsTopology_normProbNorm_eq X]

/-- For every `r > 0`, rough double limits under `heavisideProbNorm ℝ` need not be unique: the
constant zero double sequence rough-converges to both `-r` and `r`. -/
theorem exists_pnsRoughDoubleTendsto_not_unique {r : ℝ} (hr : 0 < r) :
    ∃ (x : ℕ → ℕ → ℝ) (β₁ β₂ : ℝ), β₁ ≠ β₂ ∧
      PnsRoughDoubleTendsto (heavisideProbNorm ℝ) x r β₁ ∧
      PnsRoughDoubleTendsto (heavisideProbNorm ℝ) x r β₂ :=
  ⟨fun _ _ ↦ 0, -r, r, by linarith,
    pnsRoughDoubleTendsto_heaviside_const_of_norm_le 0 (-r)
      (by simp [Real.norm_eq_abs, abs_of_pos hr]),
    pnsRoughDoubleTendsto_heaviside_const_of_norm_le 0 r
      (by simp [Real.norm_eq_abs, abs_of_pos hr])⟩

/-! ### Parity-and-Squares Double Sequence (`ex31Seq`) -/

/-- The double sequence taking value `m * n` when `m` or `n` is a perfect square, and
`(-1)^(m + n)` otherwise. -/
@[expose] noncomputable def ex31Seq (m n : ℕ) : ℝ :=
  if (∃ i : ℕ, m = i ^ 2) ∨ (∃ i : ℕ, n = i ^ 2) then (m : ℝ) * (n : ℝ) else (-1 : ℝ) ^ (m + n)

/-- Definitional unfolding of `ex31Seq`. -/
theorem ex31Seq_def (m n : ℕ) :
    ex31Seq m n =
      if (∃ i : ℕ, m = i ^ 2) ∨ (∃ i : ℕ, n = i ^ 2) then (m : ℝ) * (n : ℝ)
      else (-1 : ℝ) ^ (m + n) := rfl

/-- Pointwise evaluation formula for `ex31Seq`. -/
@[simp, grind =]
lemma ex31Seq_apply (m n : ℕ) :
    ex31Seq m n =
      if (∃ i : ℕ, m = i ^ 2) ∨ (∃ i : ℕ, n = i ^ 2) then (m : ℝ) * (n : ℝ)
      else (-1 : ℝ) ^ (m + n) := rfl

private lemma ex31Seq_of_not_mem {p : ℕ × ℕ}
    (h : p ∉ {q : ℕ × ℕ | (∃ i : ℕ, q.1 = i ^ 2) ∨ (∃ i : ℕ, q.2 = i ^ 2)}) :
    ex31Seq p.1 p.2 = (-1 : ℝ) ^ (p.1 + p.2) :=
  ite_eq_right (by simpa only [Set.mem_ofPred_eq] using h)

/-- In any probabilistic normed space on `ℝ`, the rough double limit set of `ex31Seq` is empty for
every real parameter `r` because `ex31Seq` is unbounded along square rows. -/
theorem pnsRoughDoubleLimSet_ex31Seq_empty {ϑ : ℝ → ℝ → ℝ} {T : TNorm}
    (hϑ : IsProbabilisticNorm ϑ T) (r : ℝ) :
    pnsRoughDoubleLimSet ϑ ex31Seq r = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro β hβ
  rw [mem_pnsRoughDoubleLimSet_iff, pnsRoughDoubleTendsto_iff] at hβ
  by_cases hr1 : r + 1 ≤ 0
  · rcases hβ 1 one_pos (1 / 2) ⟨by norm_num, by norm_num⟩ with ⟨n₀, hn₀⟩
    have hlt := hn₀ n₀ n₀ le_rfl le_rfl
    rw [hϑ.eq_zero_of_nonpos _ hr1] at hlt; linarith
  · have hr_pos : 0 < r + 1 := lt_of_not_ge hr1
    rcases hϑ.exists_lt_one_of_ne_zero (one_ne_zero : (1 : ℝ) ≠ 0) with ⟨t₀, ht₀, ht₀_lt⟩
    have hnonneg : 0 ≤ ϑ 1 t₀ := hϑ.nonneg 1 t₀
    set lam : ℝ := (1 - ϑ 1 t₀) / 2
    have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [lam]; linarith, by dsimp [lam]; linarith⟩
    have hlt_lam : ϑ 1 t₀ < 1 - lam := by dsimp [lam]; linarith
    rcases hβ 1 one_pos lam hlam with ⟨n₀, hn₀⟩
    let k : ℕ := max n₀ 1
    have hkn₀ : n₀ ≤ k ^ 2 := (le_max_left n₀ 1).trans (Nat.le_self_pow two_ne_zero k)
    rcases exists_nat_gt (|β| + (r + 1) / t₀ + 1 + n₀) with ⟨n, hn⟩
    have hnn₀ : n₀ ≤ n :=
      (Nat.cast_lt.mp (show (n₀ : ℝ) < (n : ℝ) by linarith [abs_nonneg β, div_pos hr_pos ht₀])).le
    have hsq_cond : (∃ i : ℕ, k ^ 2 = i ^ 2) ∨ (∃ i : ℕ, n = i ^ 2) := Or.inl ⟨k, rfl⟩
    have hex : ex31Seq (k ^ 2) n = ((k ^ 2 : ℕ) : ℝ) * (n : ℝ) := by
      rw [ex31Seq_apply, ite_eq_left hsq_cond]
    have hk_cast : (1 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) :=
      (Nat.one_le_cast (α := ℝ)).mpr ((le_max_right n₀ 1).trans (Nat.le_self_pow two_ne_zero k))
    have hd_gt : (r + 1) / t₀ + 1 < ex31Seq (k ^ 2) n - β := by
      rw [hex]; nlinarith [le_abs_self β, Nat.cast_nonneg (α := ℝ) n₀, Nat.cast_nonneg (α := ℝ) n]
    have hd_pos : 0 < ex31Seq (k ^ 2) n - β := lt_of_lt_of_le (by positivity) hd_gt.le
    have hrad_le : (r + 1) / |ex31Seq (k ^ 2) n - β| ≤ t₀ := by
      rw [abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      have hmul : (r + 1) / t₀ * t₀ = r + 1 := div_mul_cancel₀ (r + 1) ht₀.ne'
      nlinarith
    have hval : ϑ (ex31Seq (k ^ 2) n - β) (r + 1) ≤ ϑ 1 t₀ := by
      rw [show ex31Seq (k ^ 2) n - β = (ex31Seq (k ^ 2) n - β) • (1 : ℝ) by simp,
        hϑ.smul_apply (ex31Seq (k ^ 2) n - β) hd_pos.ne' 1 hr_pos]
      exact hϑ.monotone 1 hrad_le
    linarith [hn₀ (k ^ 2) n hkn₀ hnn₀]

/-- Under `normProbNorm ℝ`, the rough double limit set of `ex31Seq` is empty for every `r`. -/
theorem pnsRoughDoubleLimSet_normProbNorm_ex31Seq_empty (r : ℝ) :
    pnsRoughDoubleLimSet (normProbNorm ℝ) ex31Seq r = ∅ :=
  pnsRoughDoubleLimSet_ex31Seq_empty isProbabilisticNorm_normProbNorm_real r

/-- Under `heavisideProbNorm ℝ`, the rough double limit set of `ex31Seq` is empty for every `r`. -/
theorem pnsRoughDoubleLimSet_heaviside_ex31Seq_empty (r : ℝ) :
    pnsRoughDoubleLimSet (heavisideProbNorm ℝ) ex31Seq r = ∅ :=
  pnsRoughDoubleLimSet_ex31Seq_empty isProbabilisticNorm_heavisideProbNorm_real r

/-- Under `heavisideProbNorm ℝ`, the rough statistical double limit set of `ex31Seq` is empty when
`r < 1` and equals `[1 - r, r - 1]` when `1 ≤ r`. -/
theorem pnsRoughStatDoubleLimSet_heaviside_ex31Seq_eq (r : ℝ) :
    pnsRoughStatDoubleLimSet (heavisideProbNorm ℝ) ex31Seq r =
      if r < 1 then ∅ else Set.Icc (1 - r) (r - 1) := by
  have heq_Icc : pnsRoughStatDoubleLimSet (heavisideProbNorm ℝ) ex31Seq r =
      Set.Icc (1 - r) (r - 1) := by
    ext β
    rw [mem_pnsRoughStatDoubleLimSet_iff, pnsRoughStatDoubleTendsto_iff, Set.mem_Icc]
    constructor
    · intro h
      have hbd : ∀ (v : ℝ) (S : Set (ℕ × ℕ)), DoubleSequence.HasDoubleDensity S (1 / 2) →
          (∀ p ∈ S, ex31Seq p.1 p.2 = v) → |v - β| ≤ r := fun v S hS hv ↦ by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        by_contra! hgt
        refine not_hasDoubleDensity_zero_of_subset_pos hS (by norm_num) (fun p hp ↦ ?_)
          (h ε hε (1 / 2) ⟨by norm_num, by norm_num⟩)
        have hle : r + ε ≤ ‖ex31Seq p.1 p.2 - β‖ := by rw [hv p hp, Real.norm_eq_abs]; exact hgt.le
        rw [Set.mem_ofPred_eq, heavisideProbNorm_of_le hle]; norm_num
      have h1 := hbd 1 _ hasDoubleDensity_even_sdiff_sqOrSq fun p ⟨he, hns⟩ ↦ by
        rw [ex31Seq_of_not_mem hns, he.neg_one_pow]
      have h2 := hbd (-1) _ hasDoubleDensity_odd_sdiff_sqOrSq fun p ⟨ho, hns⟩ ↦ by
        rw [ex31Seq_of_not_mem hns, ho.neg_one_pow]
      exact ⟨by linarith [(abs_le.mp h1).2], by linarith [(abs_le.mp h2).1]⟩
    · rintro ⟨h1, h2⟩ ε hε lam hlam
      refine DoubleSequence.hasDoubleDensity_square_or_square_zero.zero_of_subset fun p hp ↦ ?_
      by_contra hnsq
      rw [Set.mem_ofPred_eq] at hp
      have hlt : ‖ex31Seq p.1 p.2 - β‖ < r + ε := by
        rw [ex31Seq_of_not_mem hnsq, Real.norm_eq_abs]
        rcases Nat.even_or_odd (p.1 + p.2) with heven | hodd
        · rw [heven.neg_one_pow, abs_lt]; exact ⟨by linarith, by linarith⟩
        · rw [hodd.neg_one_pow, abs_lt]; exact ⟨by linarith, by linarith⟩
      rw [heavisideProbNorm_of_lt hlt] at hp; linarith [hlam.1]
  rw [heq_Icc]
  split_ifs with hr
  · exact Set.Icc_eq_empty (by linarith)
  · rfl

/-- For every `r ≥ 1`, the rough double limit set of `ex31Seq` under `heavisideProbNorm ℝ` is
strictly contained in its rough statistical double limit set. -/
theorem pnsRoughDoubleLimSet_ssubset_pnsRoughStatDoubleLimSet_ex31Seq {r : ℝ} (hr : 1 ≤ r) :
    pnsRoughDoubleLimSet (heavisideProbNorm ℝ) ex31Seq r ⊂
      pnsRoughStatDoubleLimSet (heavisideProbNorm ℝ) ex31Seq r := by
  rw [pnsRoughDoubleLimSet_heaviside_ex31Seq_empty r,
    pnsRoughStatDoubleLimSet_heaviside_ex31Seq_eq r, ite_eq_right (not_lt.mpr hr),
    Set.empty_ssubset]
  exact ⟨0, by linarith, by linarith⟩

/-- For every `r ≥ 1`, under `heavisideProbNorm ℝ`, `ex31Seq` has a nonempty rough statistical
double limit set while its rough double limit set is empty. -/
theorem exists_pnsRoughStatDoubleLimSet_nonempty_and_pnsRoughDoubleLimSet_empty
    {r : ℝ} (hr : 1 ≤ r) :
    ∃ x : ℕ → ℕ → ℝ,
      (pnsRoughStatDoubleLimSet (heavisideProbNorm ℝ) x r).Nonempty ∧
      pnsRoughDoubleLimSet (heavisideProbNorm ℝ) x r = ∅ := by
  refine ⟨ex31Seq, ⟨0, ?_⟩, pnsRoughDoubleLimSet_heaviside_ex31Seq_empty r⟩
  rw [pnsRoughStatDoubleLimSet_heaviside_ex31Seq_eq r, ite_eq_right (not_lt.mpr hr)]
  exact ⟨by linarith, by linarith⟩

/-- Under `normProbNorm ℝ`, the rough statistical double limit set of `ex31Seq` is empty for every
real parameter `r`. -/
theorem pnsRoughStatDoubleLimSet_normProbNorm_ex31Seq_empty (r : ℝ) :
    pnsRoughStatDoubleLimSet (normProbNorm ℝ) ex31Seq r = ∅ :=
  pnsRoughStatDoubleLimSet_normProbNorm_empty_of_parity
    hasDoubleDensity_even_sdiff_sqOrSq (by norm_num)
    (fun p ⟨heven, hnsq⟩ ↦ by rw [ex31Seq_of_not_mem hnsq, heven.neg_one_pow])
    hasDoubleDensity_odd_sdiff_sqOrSq (by norm_num)
    (fun p ⟨hodd, hnsq⟩ ↦ by rw [ex31Seq_of_not_mem hnsq, hodd.neg_one_pow]) r

/-- Under `normProbNorm ℝ`, the rough statistical double limit set of `ex31Seq` does not equal
`[1 - r, r - 1]` for any `r ≥ 1` (since it is empty while `0 ∈ [1 - r, r - 1]`). -/
theorem not_pnsRoughStatDoubleLimSet_normProbNorm_ex31Seq_eq_Icc {r : ℝ} (hr : 1 ≤ r) :
    pnsRoughStatDoubleLimSet (normProbNorm ℝ) ex31Seq r ≠ Set.Icc (1 - r) (r - 1) := by
  rw [pnsRoughStatDoubleLimSet_normProbNorm_ex31Seq_empty]
  intro h
  have h0 : (0 : ℝ) ∈ (∅ : Set ℝ) := h ▸ ⟨by linarith, by linarith⟩
  exact h0

/-! ### Square-Lattice Double Sequence (`ex32Seq`) and Square Subsequence (`ex32Subseq`) -/

/-- The double sequence taking value `m * n` when both `m` and `n` are perfect squares, and `0`
otherwise. -/
@[expose] noncomputable def ex32Seq (m n : ℕ) : ℝ :=
  if (∃ i : ℕ, m = i ^ 2) ∧ (∃ i : ℕ, n = i ^ 2) then (m : ℝ) * (n : ℝ) else 0

/-- Definitional unfolding of `ex32Seq`. -/
theorem ex32Seq_def (m n : ℕ) :
    ex32Seq m n =
      if (∃ i : ℕ, m = i ^ 2) ∧ (∃ i : ℕ, n = i ^ 2) then (m : ℝ) * (n : ℝ) else 0 := rfl

/-- Pointwise evaluation formula for `ex32Seq`. -/
@[simp, grind =]
lemma ex32Seq_apply (m n : ℕ) :
    ex32Seq m n =
      if (∃ i : ℕ, m = i ^ 2) ∧ (∃ i : ℕ, n = i ^ 2) then (m : ℝ) * (n : ℝ) else 0 := rfl

private lemma ex32Seq_of_not_mem {p : ℕ × ℕ}
    (h : p ∉ {q : ℕ × ℕ | (∃ i : ℕ, q.1 = i ^ 2) ∧ (∃ i : ℕ, q.2 = i ^ 2)}) :
    ex32Seq p.1 p.2 = 0 :=
  ite_eq_right (by simpa only [Set.mem_ofPred_eq] using h)

/-- The square-indexed double subsequence `(p, q) ↦ ex32Seq (p ^ 2) (q ^ 2)` of `ex32Seq`. -/
@[expose] noncomputable def ex32Subseq (p q : ℕ) : ℝ := ex32Seq (p ^ 2) (q ^ 2)

/-- Definitional unfolding of `ex32Subseq`. -/
theorem ex32Subseq_def (p q : ℕ) : ex32Subseq p q = ex32Seq (p ^ 2) (q ^ 2) := rfl

/-- Pointwise evaluation formula for `ex32Subseq`. -/
@[simp, grind =]
lemma ex32Subseq_apply (p q : ℕ) :
    ex32Subseq p q = ((p ^ 2 : ℕ) : ℝ) * ((q ^ 2 : ℕ) : ℝ) :=
  ite_eq_left ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩

/-- Under `heavisideProbNorm ℝ`, the rough statistical double limit set of `ex32Seq` equals
`[-r, r]`. -/
theorem pnsRoughStatDoubleLimSet_heaviside_ex32Seq_eq (r : ℝ) :
    pnsRoughStatDoubleLimSet (heavisideProbNorm ℝ) ex32Seq r = Set.Icc (-r) r := by
  ext β
  rw [mem_pnsRoughStatDoubleLimSet_iff, pnsRoughStatDoubleTendsto_iff, Set.mem_Icc]
  constructor
  · intro h
    refine abs_le.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨p, hpK, hpSq⟩ :=
      (h ε hε (1 / 2) ⟨by norm_num, by norm_num⟩).exists_not_mem_and_not_mem_of_zero
        DoubleSequence.hasDoubleDensity_square_and_square_zero
    rw [Set.mem_ofPred_eq, not_le] at hpK
    have hlt : ‖ex32Seq p.1 p.2 - β‖ < r + ε :=
      (one_sub_lt_heavisideProbNorm_iff (lam := 1 / 2) ⟨by norm_num, by norm_num⟩).mp (by linarith)
    rw [ex32Seq_of_not_mem hpSq, zero_sub, norm_neg, Real.norm_eq_abs] at hlt
    exact hlt.le
  · rintro ⟨h1, h2⟩ ε hε lam hlam
    refine DoubleSequence.hasDoubleDensity_square_and_square_zero.zero_of_subset fun p hp ↦ ?_
    by_contra hpSq
    rw [Set.mem_ofPred_eq] at hp
    have hlt : ‖ex32Seq p.1 p.2 - β‖ < r + ε := by
      rw [ex32Seq_of_not_mem hpSq, zero_sub, norm_neg, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith, by linarith⟩
    rw [heavisideProbNorm_of_lt hlt] at hp; linarith [hlam.1]

/-- For every `r > 0`, rough statistical double limits under `heavisideProbNorm ℝ` need not be
unique: `ex32Seq` rough-statistically converges to both `-r` and `r`. -/
theorem exists_pnsRoughStatDoubleTendsto_not_unique {r : ℝ} (hr : 0 < r) :
    ∃ (x : ℕ → ℕ → ℝ) (β₁ β₂ : ℝ),
      β₁ ≠ β₂ ∧
      PnsRoughStatDoubleTendsto (heavisideProbNorm ℝ) x r β₁ ∧
      PnsRoughStatDoubleTendsto (heavisideProbNorm ℝ) x r β₂ := by
  refine ⟨ex32Seq, -r, r, by linarith, ?_, ?_⟩ <;>
    rw [← mem_pnsRoughStatDoubleLimSet_iff, pnsRoughStatDoubleLimSet_heaviside_ex32Seq_eq]
  · exact ⟨le_rfl, by linarith⟩
  · exact ⟨by linarith, le_rfl⟩

private lemma ex32Subseq_atTop (B : ℝ) :
    ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → B ≤ ex32Subseq m n := by
  simpa only [ex32Subseq_apply] using
    mul_atTop_of_ge_id (fun k ↦ Nat.le_self_pow two_ne_zero k) B

/-- Under `heavisideProbNorm ℝ`, the rough statistical double limit set of `ex32Subseq` is empty
for every `r`. -/
theorem pnsRoughStatDoubleLimSet_heaviside_ex32Subseq_empty (r : ℝ) :
    pnsRoughStatDoubleLimSet (heavisideProbNorm ℝ) ex32Subseq r = ∅ :=
  Set.eq_empty_of_subset
    (pnsRoughStatDoubleLimSet_subset_pnsRoughStatClusterSet (heavisideProbNorm ℝ) ex32Subseq r)
    (pnsRoughStatClusterSet_eq_empty_of_atTop isProbabilisticNorm_heavisideProbNorm_real
      ex32Subseq_atTop r)

/-- Under `normProbNorm ℝ`, for every `r ≥ 0`, the rough statistical double limit set of `ex32Seq`
reduces to the singleton `{0}`. -/
theorem pnsRoughStatDoubleLimSet_normProbNorm_ex32Seq_eq {r : ℝ} (hr : 0 ≤ r) :
    pnsRoughStatDoubleLimSet (normProbNorm ℝ) ex32Seq r = {0} := by
  ext β
  rw [mem_pnsRoughStatDoubleLimSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hβ
    by_contra hne
    obtain ⟨hlam, hthresh⟩ :=
      normProbNorm_thresh_div (t := r + 1) (by linarith) (abs_pos.mpr hne)
    refine not_hasDoubleDensity_zero_of_subset_pos
      DoubleSequence.hasDoubleDensity_square_and_square_zero.compl (by norm_num) (fun p hpSq ↦ ?_)
      ((pnsRoughStatDoubleTendsto_iff.mp hβ) 1 one_pos _ hlam)
    rw [Set.mem_ofPred_eq, normProbNorm_le_one_sub_iff (by linarith) hlam.2, hthresh,
      ex32Seq_of_not_mem hpSq, zero_sub, norm_neg, Real.norm_eq_abs]
  · rintro rfl
    rw [pnsRoughStatDoubleTendsto_iff]
    intro ε hε lam hlam
    refine DoubleSequence.hasDoubleDensity_square_and_square_zero.zero_of_subset fun p hp ↦ ?_
    by_contra hpSq
    rw [Set.mem_ofPred_eq, ex32Seq_of_not_mem hpSq, sub_zero,
      isProbabilisticNorm_normProbNorm_real.zero_apply_pos (by linarith)] at hp
    linarith [hlam.1]

/-- Under `normProbNorm ℝ`, the rough statistical double limit set of `ex32Seq` does not equal
`[-r, r]` for any `r > 0` (since it equals `{0}` while `r ∈ [-r, r]`). -/
theorem not_pnsRoughStatDoubleLimSet_normProbNorm_ex32Seq_eq_Icc {r : ℝ} (hr : 0 < r) :
    pnsRoughStatDoubleLimSet (normProbNorm ℝ) ex32Seq r ≠ Set.Icc (-r) r := by
  rw [pnsRoughStatDoubleLimSet_normProbNorm_ex32Seq_eq hr.le]
  intro h
  have hr_mem : r ∈ ({0} : Set ℝ) := h ▸ ⟨by linarith, le_rfl⟩
  exact hr.ne' (Set.mem_singleton_iff.mp hr_mem)

/-- Under `normProbNorm ℝ`, the rough statistical double limit set of `ex32Subseq` is empty for
every `r`. -/
theorem pnsRoughStatDoubleLimSet_normProbNorm_ex32Subseq_empty (r : ℝ) :
    pnsRoughStatDoubleLimSet (normProbNorm ℝ) ex32Subseq r = ∅ :=
  Set.eq_empty_of_subset
    (pnsRoughStatDoubleLimSet_subset_pnsRoughStatClusterSet (normProbNorm ℝ) ex32Subseq r)
    (pnsRoughStatClusterSet_eq_empty_of_atTop isProbabilisticNorm_normProbNorm_real
      ex32Subseq_atTop r)

/-- Passing to a strictly increasing double subsequence need not preserve rough statistical double
limits: for every `r ≥ 0`, `ex32Seq` has `0` as an `r`-rough statistical double limit under
`heavisideProbNorm ℝ`, while its strictly increasing square subsequence `ex32Subseq` has none. -/
theorem not_forall_subseq_subset_pnsRoughStatDoubleLimSet {r : ℝ} (hr : 0 ≤ r) :
    ¬ ∀ (x : ℕ → ℕ → ℝ) (j k : ℕ → ℕ), StrictMono j → StrictMono k →
      pnsRoughStatDoubleLimSet (heavisideProbNorm ℝ) x r ⊆
        pnsRoughStatDoubleLimSet (heavisideProbNorm ℝ) (fun p q ↦ x (j p) (k q)) r := by
  intro hall
  have hsq : StrictMono (fun p : ℕ ↦ p ^ 2) := fun _ _ hab ↦ Nat.pow_lt_pow_left hab two_ne_zero
  have h0_mem : (0 : ℝ) ∈ pnsRoughStatDoubleLimSet (heavisideProbNorm ℝ) ex32Seq r := by
    rw [pnsRoughStatDoubleLimSet_heaviside_ex32Seq_eq]; exact ⟨by linarith, hr⟩
  have h0_sub : (0 : ℝ) ∈ pnsRoughStatDoubleLimSet (heavisideProbNorm ℝ) ex32Subseq r :=
    hall ex32Seq (fun p ↦ p ^ 2) (fun q ↦ q ^ 2) hsq hsq h0_mem
  rw [pnsRoughStatDoubleLimSet_heaviside_ex32Subseq_empty] at h0_sub
  exact h0_sub

end Papers.arxiv_2302_11142
