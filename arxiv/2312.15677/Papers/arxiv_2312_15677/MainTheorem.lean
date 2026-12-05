module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yalçın Can Kılıç, "A New Series for
   Rogers-Ramanujan-Gordon Identities when k = 3", arXiv:2312.15677,
   https://arxiv.org/abs/2312.15677. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15677.Moves2
public import Papers.arxiv_2312_15677.Moves3
public import Papers.arxiv_2312_15677.Series

/-!
# Main Generating Series Theorems for $k = 3$ Rogers–Ramanujan–Gordon Partitions

This module combines the move bijections from `Moves3.lean` ($a \in \{1, 3\}$) and `Moves2.lean`
($a = 2$) with the formal $q$-Pochhammer generating series bridge from `Series.lean` to prove
all headline theorems of Yalçın Can Kılıç, *A New Series for Rogers-Ramanujan-Gordon Identities
when $k = 3$* (`arXiv:2312.15677v1`):

1. **Cardinality formulas for `validPSFinset`** (`card_validPSFinset_three_or_one`,
   `card_validPSFinset_two`): exact count of valid $rrg_{3, a}$ pair–singleton configurations
   with $m$ pairs, $n$ singletons, and total weight $N$.
2. **Theorem 3.1** (`\label{thm:main}`, `arxiv.tex:371-376`):
   `theorem_main`, `theorem_main_hasSum`, `theorem_main_tsum` ($a = 3$).
3. **Remark 3.3** (`arxiv.tex:454-456`): `remark_a_eq_one` ($a = 1$).
4. **Remark 3.4** (`arxiv.tex:458-497`): `remark_a_eq_two` ($a = 2$).
5. **Theorem 1.6** (`\label{thm:yck}`, `arxiv.tex:224-234`):
   `theorem_yck`, `theorem_yck_tsum` (combining $T_1(x)$, $T_2(x)$, $T_3(x)$), plus the
   $x = 1$ specialization `eval_one_kilicSeries_eq_gordonASeries` and
   `eval_one_kilicSeries_eq_andrewsGordonSum`.
6. **Verified source-errata counterexamples**:
   - `erratum_rrg_modulus_vs_difference_counterexample` (`arxiv.tex:207`),
   - `erratum_base_partition_singletons_counterexample` (`arxiv.tex:406, 455`).
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2312_15677

/-! ### Part 1: Bijective Cardinality of `validPSFinset` for $a \in \{1, 2, 3\}$ -/

private lemma baseSum_eq_baseWeight3 (m n : ℕ) :
    2 * (∑ i ∈ Finset.range m, (1 + 2 * i)) + ∑ j ∈ Finset.range n, (2 * m + 1 + j) =
      baseWeight 3 m n := by
  have h1 : (∑ i ∈ Finset.range m, (1 + 2 * i)) = ∑ b ∈ basePairs3 m, b := by
    rw [basePairs3_def, Finset.sum_image (fun x _ y _ h ↦ by omega)]
    exact Finset.sum_congr rfl fun i _ ↦ by omega
  have h2 : (∑ j ∈ Finset.range n, (2 * m + 1 + j)) = ∑ c ∈ baseSingletons3 m n, c := by
    rw [baseSingletons3_def, Finset.sum_image (fun x _ y _ h ↦ by omega)]
  rw [h1, h2, ← weightOfPairSingleton_def, weightOfPairSingleton_base3, baseWeight_three]

private lemma baseSum_eq_baseWeight1 (m n : ℕ) :
    2 * (∑ i ∈ Finset.range m, (2 + 2 * i)) + ∑ j ∈ Finset.range n, (2 * m + 2 + j) =
      baseWeight 1 m n := by
  have h1 : (∑ i ∈ Finset.range m, (2 + 2 * i)) = ∑ b ∈ basePairs1 m, b := by
    rw [basePairs1_def, Finset.sum_image (fun x _ y _ h ↦ by omega)]
    exact Finset.sum_congr rfl fun i _ ↦ by omega
  have h2 : (∑ j ∈ Finset.range n, (2 * m + 2 + j)) = ∑ c ∈ baseSingletons1 m n, c := by
    rw [baseSingletons1_def, Finset.sum_image (fun x _ y _ h ↦ by omega)]
  rw [h1, h2, ← weightOfPairSingleton_def, weightOfPairSingleton_base1, baseWeight_one]

private lemma baseSum_eq_baseWeight2 (m n : ℕ) :
    2 * (∑ i ∈ Finset.range m, (n + 2 + 2 * i)) + ∑ j ∈ Finset.range n, (1 + j) =
      baseWeight 2 m n := by
  have h1 : (∑ i ∈ Finset.range m, (n + 2 + 2 * i)) = ∑ b ∈ basePairs2 m n, b := by
    rw [basePairs2_def, Finset.sum_image (fun x _ y _ h ↦ by omega)]
    exact Finset.sum_congr rfl fun i _ ↦ by omega
  have h2 : (∑ j ∈ Finset.range n, (1 + j)) = ∑ c ∈ baseSingletons2 n, c := by
    rw [baseSingletons2_def, Finset.sum_image (fun x _ y _ h ↦ by omega)]
    exact Finset.sum_congr rfl fun j _ ↦ by omega
  rw [h1, h2, ← weightOfPairSingleton_def, weightOfPairSingleton_base2, baseWeight_two]

/-- For $a \in \{1, 3\}$, the reduced-coordinate map `(redPairSet3, redSingletonSet3)` gives a
weight- and cardinality-preserving bijection between `validPSFinset a m n N` and reduced
pair–singleton targets, yielding the exact move-tuple count formula. -/
theorem card_validPSFinset_three_or_one {a : ℕ} (ha : a = 1 ∨ a = 3) (m n N : ℕ) :
    (validPSFinset a m n N).card =
      if baseWeight a m n ≤ N then
        ∑ ab ∈ Finset.antidiagonal (N - baseWeight a m n),
          (if 2 ∣ ab.1 then monoTupleCount m (ab.1 / 2) else 0) * monoTupleCount n ab.2
      else 0 := by
  set L := if a = 1 then 2 else 1
  set T := ((Finset.range (N + 1)).powersetCard m ×ˢ (Finset.range (N + 1)).powersetCard n).filter
    fun rPS ↦
      (∀ x ∈ rPS.1, L ≤ x) ∧
      (∀ x ∈ rPS.1, ∀ y ∈ rPS.1, x < y → x + 2 ≤ y) ∧
      (∀ y ∈ rPS.2, 2 * m + L ≤ y) ∧
      weightOfPairSingleton rPS.1 rPS.2 = N
  have hbij : (validPSFinset a m n N).card = T.card := by
    refine Finset.card_bij (fun PS _ ↦ (redPairSet3 PS.1 PS.2, redSingletonSet3 PS.1 PS.2))
      ?_ ?_ ?_
    · intro PS hPS
      rw [mem_validPSFinset] at hPS
      rcases hPS with ⟨hm, hn, hval, hw⟩
      have hred := isValidRed3_of_isValidPairSingleton ha hval
      rcases (isValidRed3_iff L _ _).mp hred with ⟨hLP, hgap, hLS⟩
      have hcardP : (redPairSet3 PS.1 PS.2).card = m := (card_redPairSet3 hval).trans hm
      have hcardS : (redSingletonSet3 PS.1 PS.2).card = n := (card_redSingletonSet3 hval).trans hn
      have hw' : weightOfPairSingleton (redPairSet3 PS.1 PS.2) (redSingletonSet3 PS.1 PS.2) = N :=
        (weightOfPairSingleton_red3 hval).trans hw
      rw [hcardP] at hLS
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
      refine ⟨⟨⟨fun x hx ↦ Finset.mem_range.mpr ?_, hcardP⟩,
        ⟨fun y hy ↦ Finset.mem_range.mpr ?_, hcardS⟩⟩, hLP, hgap, hLS, hw'⟩
      · have hle : x ≤ ∑ z ∈ redPairSet3 PS.1 PS.2, z :=
          Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx
        rw [weightOfPairSingleton_def] at hw'; omega
      · have hle : y ≤ ∑ z ∈ redSingletonSet3 PS.1 PS.2, z :=
          Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hy
        rw [weightOfPairSingleton_def] at hw'; omega
    · intro PS₁ hPS₁ PS₂ hPS₂ heq
      rw [mem_validPSFinset] at hPS₁ hPS₂
      have hred := isValidRed3_of_isValidPairSingleton ha hPS₁.2.2.1
      obtain ⟨_, _, huniq⟩ := existsUnique_of_isValidRed3 ha
        (redPairSet3 PS₁.1 PS₁.2) (redSingletonSet3 PS₁.1 PS₁.2) hred
      have h1 := huniq PS₁ ⟨hPS₁.2.2.1, rfl, rfl⟩
      have h2 := huniq PS₂ ⟨hPS₂.2.2.1, (congrArg Prod.fst heq).symm,
        (congrArg Prod.snd heq).symm⟩
      exact h1.trans h2.symm
    · intro rPS hrPS
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hrPS
      rcases hrPS with ⟨⟨⟨_, hm⟩, ⟨_, hn⟩⟩, hLP, hgap, hLS, hw⟩
      have hred : IsValidRed3 L rPS.1 rPS.2 := by
        rw [isValidRed3_iff, hm]
        exact ⟨hLP, hgap, hLS⟩
      obtain ⟨PS, ⟨hval, hPeq, hSeq⟩, _⟩ := existsUnique_of_isValidRed3 ha rPS.1 rPS.2 hred
      refine ⟨PS, ?_, Prod.ext hPeq hSeq⟩
      rw [mem_validPSFinset]
      refine ⟨?_, ?_, hval, ?_⟩
      · rw [← card_redPairSet3 hval, hPeq, hm]
      · rw [← card_redSingletonSet3 hval, hSeq, hn]
      · rw [← weightOfPairSingleton_red3 hval, hPeq, hSeq, hw]
  rw [hbij]
  have hT := card_gapSets_pair_singleton L (2 * m + L) m n N
  dsimp only at hT
  rw [hT]
  have hB : 2 * (∑ i ∈ Finset.range m, (L + 2 * i)) + ∑ j ∈ Finset.range n, (2 * m + L + j) =
      baseWeight a m n := by
    rcases ha with rfl | rfl
    · simp only [L, ↓reduceIte]; exact baseSum_eq_baseWeight1 m n
    · simp only [L, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact baseSum_eq_baseWeight3 m n
  rw [hB]

/-- For $a = 2$, the dual reduced-coordinate map `(redPairSet2, redSingletonSet2)` gives a
weight- and cardinality-preserving bijection between `validPSFinset 2 m n N` and reduced
pair–singleton targets, yielding the exact move-tuple count formula. -/
theorem card_validPSFinset_two (m n N : ℕ) :
    (validPSFinset 2 m n N).card =
      if baseWeight 2 m n ≤ N then
        ∑ ab ∈ Finset.antidiagonal (N - baseWeight 2 m n),
          (if 2 ∣ ab.1 then monoTupleCount m (ab.1 / 2) else 0) * monoTupleCount n ab.2
      else 0 := by
  set T := ((Finset.range (N + 1)).powersetCard m ×ˢ (Finset.range (N + 1)).powersetCard n).filter
    fun rPS ↦
      (∀ x ∈ rPS.1, n + 2 ≤ x) ∧
      (∀ x ∈ rPS.1, ∀ y ∈ rPS.1, x < y → x + 2 ≤ y) ∧
      (∀ y ∈ rPS.2, 1 ≤ y) ∧
      weightOfPairSingleton rPS.1 rPS.2 = N
  have hbij : (validPSFinset 2 m n N).card = T.card := by
    refine Finset.card_bij (fun PS _ ↦ (redPairSet2 PS.1 PS.2, redSingletonSet2 PS.1 PS.2))
      ?_ ?_ ?_
    · intro PS hPS
      rw [mem_validPSFinset] at hPS
      rcases hPS with ⟨hm, hn, hval, hw⟩
      have h1P : 1 ∉ PS.1 := by
        have h1a := ((isValidPairSingleton_iff 2 PS.1 PS.2).mp hval).2.2.2.2
        by_contra hmem; simp [hmem] at h1a; omega
      have hred := isValidRed2_of_isValidPairSingleton hval
      rcases (isValidRed2_iff _ _).mp hred with ⟨hLS, hLP, hgap⟩
      have hcardP : (redPairSet2 PS.1 PS.2).card = m := (card_redPairSet2 hval).trans hm
      have hcardS : (redSingletonSet2 PS.1 PS.2).card = n :=
        (card_redSingletonSet2 hval h1P).trans hn
      have hw' : weightOfPairSingleton (redPairSet2 PS.1 PS.2) (redSingletonSet2 PS.1 PS.2) = N :=
        (weightOfPairSingleton_red2 hval h1P).trans hw
      rw [hcardS] at hLP
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
      refine ⟨⟨⟨fun x hx ↦ Finset.mem_range.mpr ?_, hcardP⟩,
        ⟨fun y hy ↦ Finset.mem_range.mpr ?_, hcardS⟩⟩, hLP, hgap, hLS, hw'⟩
      · have hle : x ≤ ∑ z ∈ redPairSet2 PS.1 PS.2, z :=
          Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx
        rw [weightOfPairSingleton_def] at hw'; omega
      · have hle : y ≤ ∑ z ∈ redSingletonSet2 PS.1 PS.2, z :=
          Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hy
        rw [weightOfPairSingleton_def] at hw'; omega
    · intro PS₁ hPS₁ PS₂ hPS₂ heq
      rw [mem_validPSFinset] at hPS₁ hPS₂
      have hred := isValidRed2_of_isValidPairSingleton hPS₁.2.2.1
      obtain ⟨_, _, huniq⟩ := existsUnique_of_isValidRed2
        (redPairSet2 PS₁.1 PS₁.2) (redSingletonSet2 PS₁.1 PS₁.2) hred
      have h1 := huniq PS₁ ⟨hPS₁.2.2.1, rfl, rfl⟩
      have h2 := huniq PS₂ ⟨hPS₂.2.2.1, (congrArg Prod.fst heq).symm,
        (congrArg Prod.snd heq).symm⟩
      exact h1.trans h2.symm
    · intro rPS hrPS
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hrPS
      rcases hrPS with ⟨⟨⟨_, hm⟩, ⟨_, hn⟩⟩, hLP, hgap, hLS, hw⟩
      have hred : IsValidRed2 rPS.1 rPS.2 := by
        rw [isValidRed2_iff, hn]
        exact ⟨hLS, hLP, hgap⟩
      obtain ⟨PS, ⟨hval, hPeq, hSeq⟩, _⟩ := existsUnique_of_isValidRed2 rPS.1 rPS.2 hred
      have h1P : 1 ∉ PS.1 := by
        have h1a := ((isValidPairSingleton_iff 2 PS.1 PS.2).mp hval).2.2.2.2
        by_contra hmem; simp [hmem] at h1a; omega
      refine ⟨PS, ?_, Prod.ext hPeq hSeq⟩
      rw [mem_validPSFinset]
      refine ⟨?_, ?_, hval, ?_⟩
      · rw [← card_redPairSet2 hval, hPeq, hm]
      · rw [← card_redSingletonSet2 hval h1P, hSeq, hn]
      · rw [← weightOfPairSingleton_red2 hval h1P, hPeq, hSeq, hw]
  rw [hbij]
  have hT := card_gapSets_pair_singleton (n + 2) 1 m n N
  dsimp only at hT
  rw [hT, baseSum_eq_baseWeight2]

/-! ### Part 2: Main Theorems (Theorem 3.1, Remarks 3.3 & 3.4, Theorem 1.6) -/

/-- Unified formal bivariate generating series identity for all $1 \le a \le 3$:
`TSeries R a = kilicSeries R a`. -/
theorem TSeries_eq_kilicSeries (R : Type*) [CommRing R] {a : ℕ} (ha1 : 1 ≤ a) (ha3 : a ≤ 3) :
    TSeries R a = kilicSeries R a := by
  ext N k
  rw [coeff_coeff_TSeries, coeff_coeff_kilicSeries, rrgCount_eq_sum_validPSFinset]
  have hcard : ∀ m n : ℕ, (validPSFinset a m n N).card =
      if baseWeight a m n ≤ N then
        ∑ ab ∈ Finset.antidiagonal (N - baseWeight a m n),
          (if 2 ∣ ab.1 then monoTupleCount m (ab.1 / 2) else 0) * monoTupleCount n ab.2
      else 0 := by
    intro m n
    have ha : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases ha with rfl | rfl | rfl
    · exact card_validPSFinset_three_or_one (Or.inl rfl) m n N
    · exact card_validPSFinset_two m n N
    · exact card_validPSFinset_three_or_one (Or.inr rfl) m n N
  simp_rw [hcard]
  rw [← Finset.sum_filter, Finset.filter_filter]
  push_cast
  rfl

/-- **Theorem 3.1** (`\label{thm:main}`, `arxiv.tex:371-376`):
for any commutative ring $R$, the bivariate generating function of $rrg_{3, 3}(m, n)$ equals
$$T_3(x) = \sum_{m, n \ge 0} \frac{q^{4 \binom{m + 1}{2} + 2 m n + \binom{n + 1}{2} - 2 m}
  x^{2 m + n}}{(q^2; q^2)_m (q; q)_n}.$$ -/
theorem theorem_main (R : Type*) [CommRing R] :
    TSeries R 3 = kilicSeries R 3 :=
  TSeries_eq_kilicSeries R (by decide) (by decide)

/-- `HasSum` form of **Theorem 3.1** (`\label{thm:main}`, `arxiv.tex:371-376`) in the formal
power series topology. -/
theorem theorem_main_hasSum (R : Type*) [CommRing R] [TopologicalSpace (Polynomial R)] :
    HasSum (fun p : ℕ × ℕ ↦ kilicTerm R 3 p.1 p.2) (TSeries R 3) := by
  rw [theorem_main R]
  exact hasSum_kilicSeries R (by decide) (by decide)

/-- `tsum` form of **Theorem 3.1** (`\label{thm:main}`, `arxiv.tex:371-376`). -/
theorem theorem_main_tsum (R : Type*) [CommRing R] [TopologicalSpace (Polynomial R)]
    [T2Space (Polynomial R)] :
    TSeries R 3 = ∑' p : ℕ × ℕ, kilicTerm R 3 p.1 p.2 :=
  (theorem_main_hasSum R).tsum_eq.symm

/-- **Remark 3.3** (`arxiv.tex:454-456`): the $a = 1$ bivariate generating function identity
$$T_1(x) = \sum_{m, n \ge 0} \frac{q^{4 \binom{m + 1}{2} + 2 m n + \binom{n + 1}{2} + n}
  x^{2 m + n}}{(q^2; q^2)_m (q; q)_n}.$$ -/
theorem remark_a_eq_one (R : Type*) [CommRing R] :
    TSeries R 1 = kilicSeries R 1 :=
  TSeries_eq_kilicSeries R (by decide) (by decide)

/-- **Remark 3.4** (`arxiv.tex:458-497`): the $a = 2$ bivariate generating function identity
$$T_2(x) = \sum_{m, n \ge 0} \frac{q^{4 \binom{m + 1}{2} + 2 m n + \binom{n + 1}{2}}
  x^{2 m + n}}{(q^2; q^2)_m (q; q)_n}.$$ -/
theorem remark_a_eq_two (R : Type*) [CommRing R] :
    TSeries R 2 = kilicSeries R 2 :=
  TSeries_eq_kilicSeries R (by decide) (by decide)

/-- **Theorem 1.6** (`\label{thm:yck}`, `arxiv.tex:224-234`): simultaneous formal bivariate
generating series identities for $T_1(x)$, $T_2(x)$, and $T_3(x)$. -/
theorem theorem_yck (R : Type*) [CommRing R] :
    TSeries R 1 = kilicSeries R 1 ∧
      TSeries R 2 = kilicSeries R 2 ∧
      TSeries R 3 = kilicSeries R 3 :=
  ⟨remark_a_eq_one R, remark_a_eq_two R, theorem_main R⟩

/-- Explicit `tsum` form of **Theorem 1.6** (`\label{thm:yck}`, `arxiv.tex:224-234`) displaying
the exact $q$-exponents and $q$-Pochhammer denominators for $a = 1, 2, 3$. -/
theorem theorem_yck_tsum (R : Type*) [CommRing R] [TopologicalSpace (Polynomial R)]
    [T2Space (Polynomial R)] :
    TSeries R 1 =
      (∑' p : ℕ × ℕ,
        (PowerSeries.X : (Polynomial R)⟦X⟧) ^
            (4 * Nat.choose (p.1 + 1) 2 + 2 * p.1 * p.2 + Nat.choose (p.2 + 1) 2 + p.2) *
          PowerSeries.C (Polynomial.X ^ (2 * p.1 + p.2)) *
          PowerSeries.invOfUnit
            (QAnalogue.qPochhammer ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ 2)
              ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ 2) p.1) 1 *
          PowerSeries.invOfUnit
            (QAnalogue.qPochhammer (PowerSeries.X : (Polynomial R)⟦X⟧)
              (PowerSeries.X : (Polynomial R)⟦X⟧) p.2) 1) ∧
    TSeries R 2 =
      (∑' p : ℕ × ℕ,
        (PowerSeries.X : (Polynomial R)⟦X⟧) ^
            (4 * Nat.choose (p.1 + 1) 2 + 2 * p.1 * p.2 + Nat.choose (p.2 + 1) 2) *
          PowerSeries.C (Polynomial.X ^ (2 * p.1 + p.2)) *
          PowerSeries.invOfUnit
            (QAnalogue.qPochhammer ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ 2)
              ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ 2) p.1) 1 *
          PowerSeries.invOfUnit
            (QAnalogue.qPochhammer (PowerSeries.X : (Polynomial R)⟦X⟧)
              (PowerSeries.X : (Polynomial R)⟦X⟧) p.2) 1) ∧
    TSeries R 3 =
      (∑' p : ℕ × ℕ,
        (PowerSeries.X : (Polynomial R)⟦X⟧) ^
            (4 * Nat.choose (p.1 + 1) 2 + 2 * p.1 * p.2 + Nat.choose (p.2 + 1) 2 - 2 * p.1) *
          PowerSeries.C (Polynomial.X ^ (2 * p.1 + p.2)) *
          PowerSeries.invOfUnit
            (QAnalogue.qPochhammer ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ 2)
              ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ 2) p.1) 1 *
          PowerSeries.invOfUnit
            (QAnalogue.qPochhammer (PowerSeries.X : (Polynomial R)⟦X⟧)
              (PowerSeries.X : (Polynomial R)⟦X⟧) p.2) 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [remark_a_eq_one R, kilicSeries_eq_tsum R (by decide) (by decide)]
    refine tsum_congr fun p ↦ ?_
    rw [kilicTerm_def, baseWeight_one, baseWeight1_def]
  · rw [remark_a_eq_two R, kilicSeries_eq_tsum R (by decide) (by decide)]
    refine tsum_congr fun p ↦ ?_
    rw [kilicTerm_def, baseWeight_two, baseWeight2_def]
  · rw [theorem_main R, kilicSeries_eq_tsum R (by decide) (by decide)]
    refine tsum_congr fun p ↦ ?_
    rw [kilicTerm_def, baseWeight_three, baseWeight3_def]

/-! ### Part 3: Specialization at $x = 1$ to Andrews–Gordon and Gordon Modulus Series -/

/-- Setting $x = 1$ in `kilicSeries R a` (for $1 \le a \le 3$) recovers the $k = 3$
Rogers–Ramanujan–Gordon modulus generating series `Nat.Partition.gordonASeries R 3 a`. -/
theorem eval_one_kilicSeries_eq_gordonASeries (R : Type*) [CommRing R]
    {a : ℕ} (ha1 : 1 ≤ a) (ha3 : a ≤ 3) :
    PowerSeries.map (Polynomial.evalRingHom (1 : R)) (kilicSeries R a) =
      Nat.Partition.gordonASeries R 3 a := by
  rw [← TSeries_eq_kilicSeries R ha1 ha3, TSeries_def,
    Nat.Partition.map_eval_one_gordonBSeriesBiv,
    Nat.Partition.gordonBSeries_eq_andrewsGordonSum R (by decide) ha1 ha3,
    andrews_gordon_formal R (by decide) ha1 ha3]

/-- Setting $x = 1$ in `kilicSeries R a` (for $1 \le a \le 3$) recovers Andrews's analytic
Rogers–Ramanujan–Gordon multisum `PowerSeries.andrewsGordonSum R 3 a`. -/
theorem eval_one_kilicSeries_eq_andrewsGordonSum (R : Type*) [CommRing R]
    {a : ℕ} (ha1 : 1 ≤ a) (ha3 : a ≤ 3) :
    PowerSeries.map (Polynomial.evalRingHom (1 : R)) (kilicSeries R a) =
      PowerSeries.andrewsGordonSum R 3 a := by
  rw [eval_one_kilicSeries_eq_gordonASeries R ha1 ha3,
    andrews_gordon_formal R (by decide) ha1 ha3]

/-! ### Part 4: Verified Counterexamples to Minor Source Prose Typos -/

/-- Counterexample to the notation slip in `arxiv.tex:207` ("modulus condition side of \ref{RRG}"
for $rrg_{k, a}(m, n)$): at $k = 3$, $a = 3$, $n = 3$, $m = 1$, there are $0$ partitions of $3$
into $1$ part satisfying the modulus condition ($\not\equiv 0, \pm 3 \pmod 7$), whereas the
difference-condition count is $rrg_{3, 3}(1, 3) = 1$, matching the coefficient of $x^1 q^3$ in
`kilicSeries ℤ 3`. -/
theorem erratum_rrg_modulus_vs_difference_counterexample :
    ((Nat.Partition.gordonAPartitions 3 3 3).filter (fun p ↦ p.parts.card = 1)).card = 0 ∧
      rrgCount 3 1 3 = 1 ∧
      (PowerSeries.coeff 3 (kilicSeries ℤ 3)).coeff 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hcard
    rw [Nat.Partition.mem_gordonAPartitions, Nat.Partition.isGordonA_iff] at hp
    have hparts : p.parts = {3} := by
      rcases Multiset.card_eq_one.mp hcard with ⟨x, hx⟩
      have hsum := p.parts_sum
      rw [hx, Multiset.sum_singleton] at hsum
      rw [hx, hsum]
    have h3 : 3 ∈ p.parts := by rw [hparts]; exact Multiset.mem_singleton_self 3
    have hcond := hp 3 h3
    rw [PowerSeries.gordonModCond_iff] at hcond
    have hmod : 3 ≡ 3 [MOD 2 * 3 + 1] := rfl
    exact hcond ⟨by decide, Or.inr (Or.inl hmod)⟩
  · rw [← card_rrgPartitions]
    have huniq : rrgPartitions 3 1 3 = {Nat.Partition.indiscrete 3} := by
      ext p
      rw [mem_rrgPartitions, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hcard⟩
        apply Nat.Partition.ext
        rcases Multiset.card_eq_one.mp hcard with ⟨x, hx⟩
        have hsum := p.parts_sum
        rw [hx, Multiset.sum_singleton] at hsum
        rw [hx, hsum, Nat.Partition.indiscrete_parts (by decide : 3 ≠ 0)]
      · rintro rfl
        refine ⟨?_, ?_⟩
        · rw [Nat.Partition.isGordonB_iff]
          rw [Nat.Partition.indiscrete_parts (by decide : 3 ≠ 0)]
          refine ⟨by decide, fun ℓ _ ↦ ?_⟩
          have hc1 : Multiset.count ℓ ({3} : Multiset ℕ) ≤ 1 := by
            rw [Multiset.count_singleton]; split_ifs <;> omega
          have hc2 : Multiset.count (ℓ + 1) ({3} : Multiset ℕ) ≤ 1 := by
            rw [Multiset.count_singleton]; split_ifs <;> omega
          omega
        · rw [Nat.Partition.indiscrete_parts (by decide : 3 ≠ 0), Multiset.card_singleton]
    rw [huniq, Finset.card_singleton]
  · rw [← theorem_main ℤ, coeff_coeff_TSeries]
    have h1 : rrgCount 3 1 3 = 1 := by
      rw [← card_rrgPartitions]
      have huniq : rrgPartitions 3 1 3 = {Nat.Partition.indiscrete 3} := by
        ext p
        rw [mem_rrgPartitions, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hcard⟩
          apply Nat.Partition.ext
          rcases Multiset.card_eq_one.mp hcard with ⟨x, hx⟩
          have hsum := p.parts_sum
          rw [hx, Multiset.sum_singleton] at hsum
          rw [hx, hsum, Nat.Partition.indiscrete_parts (by decide : 3 ≠ 0)]
        · rintro rfl
          refine ⟨?_, ?_⟩
          · rw [Nat.Partition.isGordonB_iff, Nat.Partition.indiscrete_parts (by decide : 3 ≠ 0)]
            refine ⟨by decide, fun ℓ _ ↦ ?_⟩
            have hc1 : Multiset.count ℓ ({3} : Multiset ℕ) ≤ 1 := by
              rw [Multiset.count_singleton]; split_ifs <;> omega
            have hc2 : Multiset.count (ℓ + 1) ({3} : Multiset ℕ) ≤ 1 := by
              rw [Multiset.count_singleton]; split_ifs <;> omega
            omega
          · rw [Nat.Partition.indiscrete_parts (by decide : 3 ≠ 0), Multiset.card_singleton]
      rw [huniq, Finset.card_singleton]
    exact_mod_cast h1

/-- Counterexample to the off-by-one singleton lower bound in the prose base-partition displays of
`arxiv.tex:406` (for $a = 3$) and `arxiv.tex:455` (for $a = 1$ and $a = 3$):
1. At $a = 3$, $n_1 = 1$, $n_2 = 1$, $(2) + [1, 1]$ (`P = {1}`, `S = {2}`) fails
   `IsValidPairSingleton 3` and has weight $4 \neq 5 = \mathrm{baseWeight3}(1, 1)$, whereas
   Lemma 3.2 (`arxiv.tex:382`) gives `(3) + [1, 1]` (`basePairs3 1 = {1}`,
   `baseSingletons3 1 1 = {3}`), which is valid of weight $5$.
2. At $a = 1$, $n_1 = 1$, $n_2 = 1$, $(3) + [2, 2]$ (`P = {2}`, `S = {3}`) fails
   `IsValidPairSingleton 1` and has weight $7 \neq 8 = \mathrm{baseWeight1}(1, 1)$, whereas the
   repaired base partition `(4) + [2, 2]` (`basePairs1 1 = {2}`, `baseSingletons1 1 1 = {4}`) is
   valid of weight $8$. -/
theorem erratum_base_partition_singletons_counterexample :
    (¬ IsValidPairSingleton 3 {1} {2} ∧ weightOfPairSingleton {1} {2} ≠ baseWeight3 1 1) ∧
      (¬ IsValidPairSingleton 1 {2} {3} ∧ weightOfPairSingleton {2} {3} ≠ baseWeight1 1 1) ∧
      (IsValidPairSingleton 3 (basePairs3 1) (baseSingletons3 1 1) ∧
        weightOfPairSingleton (basePairs3 1) (baseSingletons3 1 1) = baseWeight3 1 1) ∧
      (IsValidPairSingleton 1 (basePairs1 1) (baseSingletons1 1 1) ∧
        weightOfPairSingleton (basePairs1 1) (baseSingletons1 1 1) = baseWeight1 1 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨isValidPairSingleton_base3 1 1, weightOfPairSingleton_base3 1 1⟩,
    ⟨isValidPairSingleton_base1 1 1, weightOfPairSingleton_base1 1 1⟩⟩
  · rw [isValidPairSingleton_iff]; decide
  · rw [weightOfPairSingleton_def, baseWeight3_def]; decide
  · rw [isValidPairSingleton_iff]; decide
  · rw [weightOfPairSingleton_def, baseWeight1_def]; decide

end Papers.arxiv_2312_15677
