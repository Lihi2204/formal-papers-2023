module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ecem Acar, Sevilay Kirci Serenbay, Saleem
   Yaseen Majeed Al Khalidy, "Note on approximation of truncated Baskakov operators by Fuzzy
   numbers", arXiv:2312.00247 (v1), https://arxiv.org/abs/2312.00247v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00247.Weights

/-!
# Source Discrepancy Counterexamples for Truncated Max-Product Baskakov Operators

Concrete, non-vacuous counterexamples on canonical carriers (`ℝ`, `Set.Icc`,
`Metric.modulusOfContinuityOn`, `ConcaveOn`, `MonotoneOn`, `AntitoneOn`, `IsFuzzyNumber`,
`fuzzySupp`, `fuzzyCore`) disproving five flawed claims in Ecem Acar, Sevilay K\i rc\i\ Serenbay,
and Saleem Yaseen Majeed Al Khalidy, *Note on approximation of truncated Baskakov operators by
Fuzzy numbers* (`arXiv:2312.00247v1`), proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. `erratum_lemma13_counterexample`: disproves the claimed unshifted interior node lower bound
   `U_n^{(M)}(f; [a, b])(a + j(b - a)/(n - 1)) ≥ f(a + j(b - a)/(n - 1))` (`Lemma 13`,
   `main.tex:735-765`) at `n = 3`, `j = 1`, `x = 1 / 2`.
2. `erratum_theorem2_ii_counterexample`: disproves the claimed boundary error bound
   `|U_n^{(M)}(f; [a, b])(x) - f(x)| ≤ 2 ω(f, (b - a)/n)` for nonnegative concave functions
   (`Theorem 2 (ii)` and `Theorem 6 (ii)`, `main.tex:422-428, 548-555`) at `n = 10`, `x = 1`,
   `f(x) = 1 - x`.
3. `erratum_theorem3_counterexample`: disproves the claimed split-point proximity bound
   `|c - c'| ≤ (b - a)/(n + 1)` in shape-preserving quasiconcave approximation (`Theorem 3`
   `\label{t3}` and `Theorem 7` `\label{t7}`, `main.tex:431-440, 602-612`) at `n = 2`,
   `f(x) = min(2x, 1)`.
4. `erratum_theorem14_ii_counterexample`: disproves the claimed core Hausdorff distance bound
   `D(core(\widetilde{U}_n^{(M)}(u)), core(u)) ≤ (b - a)/n` (`Theorem 14 (ii)`,
   `main.tex:778-782, 910-914`) at `n = 3` for a trapezoidal fuzzy number with core `[2 / 5, 1]`.
5. `erratum_baskakov_finite_sum_lt_one`: disproves the claimed finite partition of unity
   `∑_{k=0}^n b_{n,k}(x) = 1` (`main.tex:398`) at `n = 2`, `x = 1`.

## Main declarations
- `Papers.arxiv_2312_00247.erratum_lemma13_counterexample`
- `Papers.arxiv_2312_00247.erratum_theorem2_ii_counterexample`
- `Papers.arxiv_2312_00247.erratum_theorem3_counterexample`
- `Papers.arxiv_2312_00247.erratum_theorem14_ii_counterexample`
- `Papers.arxiv_2312_00247.erratum_baskakov_finite_sum_lt_one`

## Source correspondence
- `Lemma 13` (`\label{lemma13}`, `main.tex:735-765`),
  `Theorem 2 (ii)` & `Theorem 6 (ii)` (`main.tex:422-428, 548-555`),
  `Theorem 3` & `Theorem 7` (`\label{t7}`, `main.tex:431-440, 602-612`),
  `Theorem 14 (ii)` (`\label{teo14}`, `main.tex:778-782, 910-914`),
  Section 3 finite basis sum (`main.tex:398`).
-/

public section

namespace Papers.arxiv_2312_00247

open Set Finset

private lemma finset_sup'_range_four (g : ℕ → ℝ) :
    (Finset.range 4).sup' Finset.nonempty_range_add_one g =
      max (max (max (g 0) (g 1)) (g 2)) (g 3) := by
  have h1 : Finset.range 4 = insert 3 (insert 2 (insert 1 ({0} : Finset ℕ))) := by decide
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    rw [h1] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [le_max_iff]
  · refine max_le (max_le (max_le ?_ ?_) ?_) ?_ <;>
      exact Finset.le_sup' g (Finset.mem_range.mpr (by omega))

private lemma finset_sup'_range_three (g : ℕ → ℝ) :
    (Finset.range 3).sup' Finset.nonempty_range_add_one g =
      max (max (g 0) (g 1)) (g 2) := by
  have h1 : Finset.range 3 = insert 2 (insert 1 ({0} : Finset ℕ)) := by decide
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    rw [h1] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> simp [le_max_iff]
  · refine max_le (max_le ?_ ?_) ?_ <;>
      exact Finset.le_sup' g (Finset.mem_range.mpr (by omega))

/-- Counterexample to `Lemma 13` (`\label{lemma13}`, `main.tex:735-765`): for the nonnegative
continuous function `f x = max 0 (1 / 2 - 2 * |x - 1 / 2|)` on `[0, 1]` and `n = 3`, `j = 1`,
`U_3^{(M)}(f; [0, 1])(1 / 2) = 1 / 6 < 1 / 2 = f (1 / 2)`. -/
theorem erratum_lemma13_counterexample :
    let f : ℝ → ℝ := fun x ↦ max 0 (1 / 2 - 2 * |x - 1 / 2|)
    ContinuousOn f (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) ∧
      truncatedBaskakovMaxProd f 0 1 3 (0 + (1 - 0) * ((1 : ℝ) / (3 - 1))) <
        f (0 + (1 - 0) * ((1 : ℝ) / (3 - 1))) := by
  intro f
  refine ⟨?_, fun x _ ↦ le_max_left 0 _, ?_⟩
  · exact (continuous_const.max
      (continuous_const.sub
        (continuous_const.mul (continuous_id.sub continuous_const).abs))).continuousOn
  · have hx : (0 : ℝ) + (1 - 0) * ((1 : ℝ) / (3 - 1)) = 1 / 2 := by norm_num
    have hc42 : Nat.choose 4 2 = 6 := by decide
    have hc53 : Nat.choose 5 3 = 10 := by decide
    rw [hx, truncatedBaskakovMaxProd_def, finset_sup'_range_four, finset_sup'_range_four]
    simp only [f, baskakovWeight_unit, Nat.add_zero, Nat.choose_zero_right,
      Nat.reduceAdd, Nat.reduceSub, Nat.choose_one_right, hc42, hc53]
    norm_num

/-- Counterexample to `Theorem 2 (ii)` and `Theorem 6 (ii)` (`main.tex:422-428, 548-555`): for the
nonnegative concave function `f x = 1 - x` on `[0, 1]` and `n = 10`, at `x = 1` the error
`|U_{10}^{(M)}(f; [0, 1])(1) - f(1)| = 28 / 85` exceeds `2 * ω(f, 1 / 10) = 1 / 5`. -/
theorem erratum_theorem2_ii_counterexample :
    let f : ℝ → ℝ := fun x ↦ 1 - x
    ConcaveOn ℝ (Set.Icc 0 1) f ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) ∧
      2 * Metric.modulusOfContinuityOn f (Set.Icc 0 1) (1 / (10 : ℝ)) <
        |truncatedBaskakovMaxProd f 0 1 10 1 - f 1| := by
  intro f
  refine ⟨⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab ↦ by
      simp only [f, smul_eq_mul]
      nlinarith⟩,
    fun x hx ↦ sub_nonneg.mpr hx.2, ?_⟩
  have hmod : Metric.modulusOfContinuityOn f (Set.Icc 0 1) (1 / (10 : ℝ)) ≤ 1 / 10 := by
    have hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        ‖f x - f y‖ ≤ 1 * dist x y ^ (1 : ℝ) := by
      intro x _ y _
      rw [Real.rpow_one, one_mul, Real.norm_eq_abs, Real.dist_eq]
      dsimp only [f]
      rw [show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg]
    exact (Metric.modulusOfContinuityOn_le_of_holder_nonneg zero_le_one zero_le_one hlip
      (by norm_num : (0 : ℝ) ≤ 1 / 10)).trans (by norm_num)
  have hden : ((Finset.range 11).sup' Finset.nonempty_range_add_one fun k ↦
      baskakovWeight 0 1 10 k 1) = baskakovWeight 0 1 10 8 1 :=
    sup'_baskakovWeight_eq zero_lt_one (by norm_num : 2 ≤ 10) (by norm_num : 8 ≤ 10 - 2)
      (by norm_num) (by norm_num)
  have hnum : baskakovWeight 0 1 10 5 1 * f (0 + (1 - 0) * ((5 : ℝ) / 10)) ≤
      (Finset.range 11).sup' Finset.nonempty_range_add_one fun k ↦
        baskakovWeight 0 1 10 k 1 * f (0 + (1 - 0) * ((k : ℝ) / 10)) :=
    Finset.le_sup' (fun k ↦ baskakovWeight 0 1 10 k 1 * f (0 + (1 - 0) * ((k : ℝ) / 10)))
      (Finset.mem_range.mpr (by norm_num))
  have hop : (28 : ℝ) / 85 ≤ truncatedBaskakovMaxProd f 0 1 10 1 := by
    rw [truncatedBaskakovMaxProd_def, hden]
    have hc14 : Nat.choose 14 5 = 2002 := by decide
    have hc17 : Nat.choose 17 8 = 24310 := by decide
    have hval5 : baskakovWeight 0 1 10 5 1 * f (0 + (1 - 0) * ((5 : ℝ) / 10)) = 2002 / 65536 := by
      simp only [f, baskakovWeight_unit, Nat.reduceAdd, Nat.reduceSub, hc14]; norm_num
    have hval8 : baskakovWeight 0 1 10 8 1 = 24310 / 262144 := by
      simp only [baskakovWeight_unit, Nat.reduceAdd, Nat.reduceSub, hc17]; norm_num
    rw [hval8, le_div_iff₀ (by norm_num)]
    linarith [hnum, hval5]
  have hf1 : f 1 = 0 := by simp [f]
  rw [hf1, sub_zero, abs_of_nonneg (by linarith)]
  linarith

/-- Counterexample to `Theorem 3` and `Theorem 7` (`\label{t7}`,
`main.tex:431-440, 602-612`): for the nonnegative continuous quasiconcave function
`f x = min (2 * x) 1` on `[0, 1]` increasing on `[0, 1 / 2]` and decreasing on `[1 / 2, 1]`,
`U_2^{(M)}(f; [0, 1])` is strictly less than `1 = U_2^{(M)}(f; [0, 1])(1)` on `[0, 1)`, forcing
any split point `c' ∈ [0, 1]` to equal `1`, so `1 / (2 + 1) < |1 / 2 - c'|`. -/
theorem erratum_theorem3_counterexample :
    let f : ℝ → ℝ := fun x ↦ min (2 * x) 1
    ContinuousOn f (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) ∧
      MonotoneOn f (Set.Icc 0 (1 / 2)) ∧
      AntitoneOn f (Set.Icc (1 / 2) 1) ∧
      ∀ c' ∈ Set.Icc (0 : ℝ) 1,
        MonotoneOn (truncatedBaskakovMaxProd f 0 1 2) (Set.Icc 0 c') →
        AntitoneOn (truncatedBaskakovMaxProd f 0 1 2) (Set.Icc c' 1) →
        1 / ((2 : ℝ) + 1) < |1 / 2 - c'| := by
  intro f
  refine ⟨((continuous_const.mul continuous_id).min continuous_const).continuousOn,
    fun x hx ↦ le_min (by linarith [hx.1]) zero_le_one,
    fun x _ y _ hxy ↦ min_le_min_right 1 (by linarith),
    fun x hx y hy _ ↦ ?_,
    fun c' hc' _ hant ↦ ?_⟩
  · have hfx : f x = 1 := min_eq_right (by linarith [hx.1])
    have hfy : f y = 1 := min_eq_right (by linarith [hy.1])
    rw [hfx, hfy]
  · have hg1 : truncatedBaskakovMaxProd f 0 1 2 1 = 1 := by
      have hc32 : Nat.choose 3 2 = 3 := by decide
      rw [truncatedBaskakovMaxProd_def, finset_sup'_range_three, finset_sup'_range_three]
      simp only [f, baskakovWeight_unit, Nat.add_zero, Nat.choose_zero_right,
        Nat.reduceAdd, Nat.reduceSub, Nat.choose_one_right, hc32]
      norm_num
    have hlt_one : ∀ x ∈ Set.Ico (0 : ℝ) 1, truncatedBaskakovMaxProd f 0 1 2 x < 1 := by
      intro x hx
      rw [truncatedBaskakovMaxProd_def]
      have hden_pos : 0 < (Finset.range 3).sup' Finset.nonempty_range_add_one fun k ↦
          baskakovWeight 0 1 2 k x :=
        sup'_baskakovWeight_pos zero_lt_one 2 ⟨hx.1, hx.2.le⟩
      rw [div_lt_one hden_pos, finset_sup'_range_three, finset_sup'_range_three]
      have hf0 : f (0 + (1 - 0) * (((0 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))) = 0 := by norm_num [f]
      have hf1' : f (0 + (1 - 0) * (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))) = 1 := by norm_num [f]
      have hf2 : f (0 + (1 - 0) * (((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))) = 1 := by norm_num [f]
      rw [hf0, hf1', hf2, mul_zero, mul_one, mul_one]
      have h1x : 0 < 1 + x := by linarith [hx.1]
      have hw0_pos : 0 < baskakovWeight 0 1 2 0 x :=
        baskakovWeight_zero_pos zero_lt_one 2 ⟨hx.1, hx.2.le⟩
      have hw1_lt : baskakovWeight 0 1 2 1 x < baskakovWeight 0 1 2 0 x := by
        rw [baskakovWeight_unit, baskakovWeight_unit]
        simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
          pow_zero, Nat.reduceAdd, Nat.reduceSub, Nat.choose_one_right, Nat.cast_ofNat, pow_one]
        refine lt_of_mul_lt_mul_right ?_ (pow_nonneg h1x.le 3)
        have hL : 2 * x * ((1 + x) ^ 3)⁻¹ * (1 + x) ^ 3 = 2 * x := by
          rw [mul_assoc, inv_mul_cancel₀ (pow_pos h1x 3).ne', mul_one]
        have hR : ((1 + x) ^ 2)⁻¹ * (1 + x) ^ 3 = 1 + x := by
          rw [show (1 + x) ^ 3 = (1 + x) ^ 2 * (1 + x) by ring, ← mul_assoc,
            inv_mul_cancel₀ (pow_pos h1x 2).ne', one_mul]
        linarith [hx.2]
      have hw2_lt : baskakovWeight 0 1 2 2 x < baskakovWeight 0 1 2 0 x := by
        rw [baskakovWeight_unit, baskakovWeight_unit]
        simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
          pow_zero, Nat.reduceAdd, Nat.reduceSub, show Nat.choose 3 2 = 3 by decide,
          Nat.cast_ofNat]
        refine lt_of_mul_lt_mul_right ?_ (pow_nonneg h1x.le 4)
        have hL : 3 * x ^ 2 * ((1 + x) ^ 4)⁻¹ * (1 + x) ^ 4 = 3 * x ^ 2 := by
          rw [mul_assoc, inv_mul_cancel₀ (pow_pos h1x 4).ne', mul_one]
        have hR : ((1 + x) ^ 2)⁻¹ * (1 + x) ^ 4 = (1 + x) ^ 2 := by
          rw [show (1 + x) ^ 4 = (1 + x) ^ 2 * (1 + x) ^ 2 by ring, ← mul_assoc,
            inv_mul_cancel₀ (pow_pos h1x 2).ne', one_mul]
        nlinarith [hx.1, hx.2]
      refine max_lt (max_lt ?_ ?_) ?_
      · exact lt_max_of_lt_left (lt_max_of_lt_left hw0_pos)
      · exact lt_max_of_lt_left (lt_max_of_lt_left hw1_lt)
      · exact lt_max_of_lt_left (lt_max_of_lt_left hw2_lt)
    have hc1 : c' = 1 := by
      by_contra hne
      have hlt : c' < 1 := lt_of_le_of_ne hc'.2 hne
      have hle := hant ⟨le_rfl, hc'.2⟩ ⟨hc'.2, le_rfl⟩ hc'.2
      linarith [hg1, hlt_one c' ⟨hc'.1, hlt⟩]
    subst hc1
    norm_num

private lemma fuzzyCounterexample_isFuzzyNumber :
    IsFuzzyNumber (fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then min (5 * x / 2) 1 else 0) where
  mem_Icc x _ := by
    split_ifs with hx
    · exact ⟨le_min (by linarith [hx.1]) zero_le_one, min_le_right _ 1⟩
    · exact ⟨le_rfl, zero_le_one⟩
  normal := ⟨1, by norm_num⟩
  fuzzy_convex x _ y _ t ht0 ht1 := by
    have hnonneg : ∀ z : ℝ,
        0 ≤ if z ∈ Set.Icc (0 : ℝ) 1 then min (5 * z / 2) 1 else 0 := fun z ↦ by
      split_ifs with hz
      · exact le_min (by linarith [hz.1]) zero_le_one
      · exact le_rfl
    change min (if x ∈ Set.Icc (0 : ℝ) 1 then min (5 * x / 2) 1 else 0)
        (if y ∈ Set.Icc (0 : ℝ) 1 then min (5 * y / 2) 1 else 0) ≤
      if t * x + (1 - t) * y ∈ Set.Icc (0 : ℝ) 1 then min (5 * (t * x + (1 - t) * y) / 2) 1 else 0
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
      · have hxy : t * x + (1 - t) * y ∈ Set.Icc (0 : ℝ) 1 := by
          have hc := convex_Icc (0 : ℝ) 1 hx hy ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
          simpa only [smul_eq_mul] using hc
        simp only [hx, hy, hxy, ↓reduceIte, le_min_iff]
        refine ⟨?_, min_le_of_left_le (min_le_right _ 1)⟩
        have h1 : min (5 * x / 2) 1 ≤ 5 * x / 2 := min_le_left _ 1
        have h2 : min (5 * y / 2) 1 ≤ 5 * y / 2 := min_le_left _ 1
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        have hmin1 : min (min (5 * x / 2) 1) (min (5 * y / 2) 1) ≤ 5 * x / 2 :=
          (min_le_left _ _).trans h1
        have hmin2 : min (min (5 * x / 2) 1) (min (5 * y / 2) 1) ≤ 5 * y / 2 :=
          (min_le_right _ _).trans h2
        nlinarith
      · simp only [hy, ↓reduceIte]
        exact (min_le_right _ 0).trans (hnonneg _)
    · simp only [hx, ↓reduceIte]
      exact (min_le_left 0 _).trans (hnonneg _)
  upper_semicontinuous := by
    rw [upperSemicontinuous_iff_isClosed_preimage]
    intro r
    by_cases hr : r ≤ 0
    · have hpre : (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then min (5 * x / 2) 1 else 0) ⁻¹'
          Set.Ici r = Set.univ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
        split_ifs with hx
        · exact hr.trans (le_min (by linarith [hx.1]) zero_le_one)
        · exact hr
      rw [hpre]
      exact isClosed_univ
    · have hr_pos : 0 < r := not_le.mp hr
      have hpre : (fun x : ℝ ↦ if x ∈ Set.Icc (0 : ℝ) 1 then min (5 * x / 2) 1 else 0) ⁻¹'
          Set.Ici r = Set.Icc 0 1 ∩ {x : ℝ | r ≤ min (5 * x / 2) 1} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_inter_iff, Set.mem_ofPred_eq]
        split_ifs with hx
        · simp [hx]
        · simp [hx, not_le.mpr hr_pos]
      rw [hpre]
      exact isClosed_Icc.inter (isClosed_le continuous_const
        (((continuous_const.mul continuous_id).div_const 2).min continuous_const))
  compact_support := by
    have hsupp : FuzzySet.alphaCut
        (fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then min (5 * x / 2) 1 else 0) Set.univ 0 =
        Set.Icc 0 1 := by
      have hcrisp : FuzzySet.fuzzySupport
          (fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then min (5 * x / 2) 1 else 0) Set.univ =
          Set.Ioc 0 1 := by
        ext x
        simp only [FuzzySet.mem_fuzzySupport, Set.mem_univ, true_and, Set.mem_Ioc]
        split_ifs with hx
        · simp only [lt_min_iff, zero_lt_one, and_true]
          exact ⟨fun h ↦ ⟨by linarith, hx.2⟩, fun h ↦ by linarith⟩
        · simp only [lt_self_iff_false, false_iff, not_and_or, not_lt, not_le]
          by_cases hx0 : x ≤ 0
          · exact Or.inl hx0
          · exact Or.inr (lt_of_not_ge fun hx1 ↦ hx ⟨le_of_not_ge hx0, hx1⟩)
      rw [FuzzySet.alphaCut_zero, hcrisp, closure_Ioc zero_ne_one]
    rw [hsupp]
    exact isCompact_Icc

/-- Counterexample to `Theorem 14 (ii)` (`\label{teo14}`, `main.tex:778-782, 910-914`): for the
trapezoidal fuzzy number `u` supported on `[0, 1]` with `core(u) = [2 / 5, 1]`, the `n = 3`
extended max-product truncated Baskakov operator has `core(\widetilde{U}_3^{(M)}(u)) = {1}`, so
the Hausdorff distance `|2 / 5 - 1| = 3 / 5` exceeds `(1 - 0) / 3 = 1 / 3`. -/
theorem erratum_theorem14_ii_counterexample :
    let u : ℝ → ℝ := fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then min (5 * x / 2) 1 else 0
    IsFuzzyNumber u ∧
      fuzzySupp u = Set.Icc 0 1 ∧
      fuzzyCore u = Set.Icc (2 / 5) 1 ∧
      fuzzyCore (extendedTruncatedBaskakovMaxProd u 0 1 3) = Set.Icc 1 1 ∧
      (1 - 0) / (3 : ℝ) < |2 / 5 - 1| := by
  intro u
  have hu : IsFuzzyNumber u := fuzzyCounterexample_isFuzzyNumber
  refine ⟨hu, ?_, ?_, ?_, by norm_num⟩
  · have hcrisp : FuzzySet.fuzzySupport u Set.univ = Set.Ioc 0 1 := by
      ext x
      simp only [u, FuzzySet.mem_fuzzySupport, Set.mem_univ, true_and, Set.mem_Ioc]
      split_ifs with hx
      · simp only [lt_min_iff, zero_lt_one, and_true]
        exact ⟨fun h ↦ ⟨by linarith, hx.2⟩, fun h ↦ by linarith⟩
      · simp only [lt_self_iff_false, false_iff, not_and_or, not_lt, not_le]
        by_cases hx0 : x ≤ 0
        · exact Or.inl hx0
        · exact Or.inr (lt_of_not_ge fun hx1 ↦ hx ⟨le_of_not_ge hx0, hx1⟩)
    rw [fuzzySupp_def, FuzzySet.alphaCut_zero, hcrisp, closure_Ioc zero_ne_one]
  · ext x
    simp only [u, mem_fuzzyCore, Set.mem_Icc]
    split_ifs with hx
    · simp only [le_min_iff, le_rfl, and_true]
      exact ⟨fun h ↦ ⟨by linarith, hx.2⟩, fun h ↦ by linarith⟩
    · exact ⟨fun h ↦ by linarith, fun h ↦ absurd ⟨by linarith [h.1], h.2⟩ hx⟩
  · ext x
    rw [mem_fuzzyCore]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [extendedTruncatedBaskakovMaxProd_of_mem 3 hx]
      rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · have hc42 : Nat.choose 4 2 = 6 := by decide
        have hc53 : Nat.choose 5 3 = 10 := by decide
        have hval1 : truncatedBaskakovMaxProd u 0 1 3 1 = 1 := by
          rw [truncatedBaskakovMaxProd_def, finset_sup'_range_four, finset_sup'_range_four]
          simp only [u, baskakovWeight_unit, Nat.add_zero, Nat.choose_zero_right,
            Nat.reduceAdd, Nat.reduceSub, Nat.choose_one_right, hc42, hc53]
          norm_num
        rw [hval1]
        exact ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ le_rfl⟩
      · suffices hlt : truncatedBaskakovMaxProd u 0 1 3 x < 1 by
          simp [not_le.mpr hlt, hx_lt.ne]
        rw [truncatedBaskakovMaxProd_def]
        have hden_pos : 0 < (Finset.range 4).sup' Finset.nonempty_range_add_one fun k ↦
            baskakovWeight 0 1 3 k x :=
          sup'_baskakovWeight_pos zero_lt_one 3 hx
        rw [div_lt_one hden_pos, finset_sup'_range_four, finset_sup'_range_four]
        have hu0 : u (0 + (1 - 0) * (((0 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))) = 0 := by norm_num [u]
        have hu1 : u (0 + (1 - 0) * (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))) = 5 / 6 := by norm_num [u]
        have hu2 : u (0 + (1 - 0) * (((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))) = 1 := by norm_num [u]
        have hu3 : u (0 + (1 - 0) * (((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))) = 1 := by norm_num [u]
        rw [hu0, hu1, hu2, hu3, mul_zero, mul_one, mul_one]
        have h1x : 0 < 1 + x := by linarith [hx.1]
        have hw0_pos : 0 < baskakovWeight 0 1 3 0 x :=
          baskakovWeight_zero_pos zero_lt_one 3 hx
        have hw1_nn : 0 ≤ baskakovWeight 0 1 3 1 x :=
          baskakovWeight_unit_nonneg 3 1 hx.1
        have hw2_lt : baskakovWeight 0 1 3 2 x <
            max (baskakovWeight 0 1 3 0 x) (baskakovWeight 0 1 3 1 x) := by
          rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
          · have hz : baskakovWeight 0 1 3 2 0 = 0 := by simp [baskakovWeight_unit]
            rw [hz]
            exact lt_max_of_lt_left hw0_pos
          · refine lt_max_of_lt_right ?_
            rw [baskakovWeight_unit, baskakovWeight_unit]
            simp only [Nat.reduceAdd, Nat.reduceSub, Nat.choose_one_right, Nat.cast_ofNat,
              pow_one, show Nat.choose 4 2 = 6 by decide]
            refine lt_of_mul_lt_mul_right ?_ (pow_nonneg h1x.le 5)
            have hL : 6 * x ^ 2 * ((1 + x) ^ 5)⁻¹ * (1 + x) ^ 5 = 6 * x ^ 2 := by
              rw [mul_assoc, inv_mul_cancel₀ (pow_pos h1x 5).ne', mul_one]
            have hR : 3 * x * ((1 + x) ^ 4)⁻¹ * (1 + x) ^ 5 = 3 * x * (1 + x) := by
              rw [show (1 + x) ^ 5 = (1 + x) ^ 4 * (1 + x) by ring, ← mul_assoc,
                mul_assoc (3 * x), inv_mul_cancel₀ (pow_pos h1x 4).ne', mul_one]
            nlinarith [hx_pos, hx_lt]
        have hw3_lt : baskakovWeight 0 1 3 3 x <
            max (baskakovWeight 0 1 3 0 x) (baskakovWeight 0 1 3 1 x) := by
          rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
          · have hz : baskakovWeight 0 1 3 3 0 = 0 := by simp [baskakovWeight_unit]
            rw [hz]
            exact lt_max_of_lt_left hw0_pos
          · refine lt_trans ?_ hw2_lt
            rw [baskakovWeight_unit, baskakovWeight_unit]
            simp only [Nat.reduceAdd, Nat.reduceSub, show Nat.choose 4 2 = 6 by decide,
              show Nat.choose 5 3 = 10 by decide, Nat.cast_ofNat]
            refine lt_of_mul_lt_mul_right ?_ (pow_nonneg h1x.le 6)
            have hL : 10 * x ^ 3 * ((1 + x) ^ 6)⁻¹ * (1 + x) ^ 6 = 10 * x ^ 3 := by
              rw [mul_assoc, inv_mul_cancel₀ (pow_pos h1x 6).ne', mul_one]
            have hR : 6 * x ^ 2 * ((1 + x) ^ 5)⁻¹ * (1 + x) ^ 6 = 6 * x ^ 2 * (1 + x) := by
              rw [show (1 + x) ^ 6 = (1 + x) ^ 5 * (1 + x) by ring, ← mul_assoc,
                mul_assoc (6 * x ^ 2), inv_mul_cancel₀ (pow_pos h1x 5).ne', mul_one]
            nlinarith [hx_pos, hx_lt, sq_nonneg x]
        have hw1_lt : baskakovWeight 0 1 3 1 x * (5 / 6) <
            max (baskakovWeight 0 1 3 0 x) (baskakovWeight 0 1 3 1 x) := by
          rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
          · have hz : baskakovWeight 0 1 3 1 0 = 0 := by simp [baskakovWeight_unit]
            rw [hz, zero_mul]
            exact lt_max_of_lt_left hw0_pos
          · refine lt_max_of_lt_right ?_
            have hw1_pos : 0 < baskakovWeight 0 1 3 1 x :=
              baskakovWeight_pos_of_lt zero_lt_one (by norm_num) 1 hx_pos
            linarith
        have hden_ge : max (baskakovWeight 0 1 3 0 x) (baskakovWeight 0 1 3 1 x) ≤
            max (max (max (baskakovWeight 0 1 3 0 x) (baskakovWeight 0 1 3 1 x))
              (baskakovWeight 0 1 3 2 x)) (baskakovWeight 0 1 3 3 x) :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        refine max_lt (max_lt (max_lt ?_ ?_) ?_) ?_
        · exact lt_of_lt_of_le (lt_max_of_lt_left hw0_pos) hden_ge
        · exact lt_of_lt_of_le hw1_lt hden_ge
        · exact lt_of_lt_of_le hw2_lt hden_ge
        · exact lt_of_lt_of_le hw3_lt hden_ge
    · rw [extendedTruncatedBaskakovMaxProd_of_not_mem 3 hx]
      simp only [Set.mem_Icc]
      constructor
      · intro h
        linarith
      · rintro ⟨h1, h2⟩
        exact absurd ⟨by linarith, h2⟩ hx

/-- Counterexample to the finite partition-of-unity claim in Section 3 (`main.tex:398`): for
`n = 2` and `x = 1`, the truncated Baskakov basis sum `∑ k ∈ range 3, b_{2,k}(1) = 11 / 16`
is strictly less than `1`. -/
theorem erratum_baskakov_finite_sum_lt_one :
    ∑ k ∈ Finset.range (2 + 1), baskakovWeight 0 1 2 k 1 < 1 := by
  have hc32 : Nat.choose 3 2 = 3 := by decide
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [baskakovWeight_unit, Nat.add_zero, Nat.choose_zero_right,
    Nat.reduceAdd, Nat.reduceSub, Nat.choose_one_right, hc32]
  norm_num

end Papers.arxiv_2312_00247
