/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Generalized Fourier
   quasicrystals and almost periodic sets", arXiv:2308.07585v1,
   https://arxiv.org/abs/2308.07585. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2308_07585.EntireAP
public import Papers.arxiv_2308_07585.FavorovLemmas
public import Papers.arxiv_2308_07585.MeasureAP

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Spectral Criterion for Zero Sets of Almost Periodic Entire Functions of Exponential Type

Formalization of Theorem 3 and Corollary 2 from Section 3 of S. Yu. Favorov,
*"Generalized Fourier quasicrystals and almost periodic sets"* (`arXiv:2308.07585v1`):

1. **Circle lower bound on the canonical product (`canonicalProduct_exists_circle_lower_bound`)**:
   using uniform unit-interval counting bounds and spacing on `[R, R + 1]`, `‖canonicalProduct a z‖`
   satisfies `Real.exp (-c * r) ≤ ‖canonicalProduct a z‖` on a circle `‖z‖ = r` in every radial
   interval `[R, R + 1]` (`R ≥ R₀`).
2. **Theorem 3 (`main.tex:526-529`, `theorem3_canonicalProduct_isEntireAP`,
   `theorem3_entireAP_exp_type_iff`)**:
   under the standing Fourier-quasicrystal hypotheses (`0 ∉ A`), `A` is the zero set (with
   multiplicities) of an entire almost periodic function of exponential type if and only if the
   small-frequency exponential `smallFreqExponent Γ b` is uniformly bounded on `ℝ`; when this holds
   for a monotone enumeration `a`, `canonicalProduct a` itself is an almost periodic entire function
   of exponential type.
3. **Corollary 2 (`main.tex:555-557`, `corollary2_canonicalProduct_isEntireAP`,
   `corollary2_entireAP_exp_type_of_summable`)**:
   if `∑_{γ ∈ Γ ∩ (0, 1)} ‖b γ‖ / γ < ∞`, then `smallFreqExponent Γ b` is uniformly bounded on `ℝ`
   and `A` is the zero set of an almost periodic entire function of exponential type.

## Main declarations

* `Papers.arxiv_2308_07585.theorem3_canonicalProduct_isEntireAP`,
  `Papers.arxiv_2308_07585.theorem3_entireAP_exp_type_iff`,
  `Papers.arxiv_2308_07585.corollary2_canonicalProduct_isEntireAP`,
  `Papers.arxiv_2308_07585.corollary2_entireAP_exp_type_of_summable`.

## Source correspondence

* `main.tex` (`arXiv:2308.07585v1`, `main.tex:526-529,555-557`):
  Theorem 3 and Corollary 2.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2308_07585

/-! ### Section 1: Pigeonhole Spacing and Local Counting Helpers -/

private lemma exists_mem_Icc_forall_dist_ge {u v : ℝ} (huv : u < v) (S : Finset ℝ) :
    ∃ r ∈ Icc u v, ∀ s ∈ S, (v - u) / (2 * ((S.card : ℝ) + 1)) ≤ |r - s| := by
  classical
  let M : ℕ := S.card + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
  let h : ℝ := (v - u) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.2 huv) hM_pos
  let f : ℝ → ℕ := fun s ↦ ⌊(s - u) / h⌋₊
  have hcard_lt : (S.image f).card < (Finset.range M).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt Finset.card_image_le (Nat.lt_succ_self S.card)
  obtain ⟨i, hi_range, hi_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hi_lt : i < M := Finset.mem_range.1 hi_range
  let r : ℝ := u + ((i : ℝ) + 1 / 2) * h
  have hMh : (M : ℝ) * h = v - u := mul_div_cancel₀ _ hM_pos.ne'
  have hi_le : (i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hi_lt
  have hM_cast : (M : ℝ) = (S.card : ℝ) + 1 := by simp [M]
  have hdiv : h / 2 = (v - u) / (2 * ((S.card : ℝ) + 1)) := by
    dsimp only [h]; rw [hM_cast]; field_simp
  refine ⟨r, ⟨?_, ?_⟩, fun s hs ↦ ?_⟩
  · dsimp only [r]
    have : 0 ≤ ((i : ℝ) + 1 / 2) * h := by positivity
    linarith
  · dsimp only [r]
    nlinarith
  · have hfs : f s ≠ i := fun h_eq ↦ hi_not (Finset.mem_image.2 ⟨s, hs, h_eq⟩)
    rw [le_abs]
    rcases lt_or_ge s (u + (i : ℝ) * h) with hsl | hsr
    · left
      dsimp only [r]
      linarith
    · right
      have hs_ge_next : u + ((i : ℝ) + 1) * h ≤ s := by
        by_contra hlt
        push Not at hlt
        apply hfs
        dsimp only [f]
        have hsu : 0 ≤ (s - u) / h := div_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
          hh_pos.le
        rw [Nat.floor_eq_iff hsu]
        refine ⟨(le_div_iff₀ hh_pos).2 (by linarith), (div_lt_iff₀ hh_pos).2 ?_⟩
        linarith
      dsimp only [r]
      linarith

private lemma exists_finset_image_Icc_card_le {a : ℤ → ℝ} (ha : IsLocallyFiniteSeq a)
    {u v : ℝ} {K : ℕ} (hcount : multisetCount a (Icc u v) ≤ K) :
    ∃ S : Finset ℝ, S.card ≤ K ∧ ∀ n : ℤ, a n ∈ Icc u v → a n ∈ S := by
  classical
  let F : Finset ℤ := (ha u v).toFinset
  have hF_card : F.card ≤ K := by
    have heq : F.card = multisetCount a (Icc u v) := by
      rw [multisetCount_def, Set.ncard_eq_toFinset_card _ (ha u v)]
    omega
  refine ⟨F.image a, Finset.card_image_le.trans hF_card, fun n hn ↦ ?_⟩
  exact Finset.mem_image.2 ⟨n, (Set.Finite.mem_toFinset (ha u v)).2 hn, rfl⟩

private lemma multisetCount_Icc_two_le {a : ℤ → ℝ} (ha : IsLocallyFiniteSeq a) {k₁ : ℕ}
    (hunit : ∀ x : ℝ, multisetCount a (Icc x (x + 1)) ≤ k₁) (x : ℝ) :
    multisetCount a (Icc x (x + 2)) ≤ 2 * k₁ := by
  have hunion : {n : ℤ | a n ∈ Icc x (x + 2)} ⊆
      {n : ℤ | a n ∈ Icc x (x + 1)} ∪ {n : ℤ | a n ∈ Icc (x + 1) (x + 2)} := by
    intro n hn
    rcases le_total (a n) (x + 1) with hle | hge
    · exact Or.inl ⟨hn.1, hle⟩
    · exact Or.inr ⟨hge, hn.2⟩
  have hfin : ({n : ℤ | a n ∈ Icc x (x + 1)} ∪ {n : ℤ | a n ∈ Icc (x + 1) (x + 2)}).Finite :=
    (ha x (x + 1)).union (ha (x + 1) (x + 2))
  have hx12 : Icc (x + 1) (x + 2) = Icc (x + 1) ((x + 1) + 1) := by ring_nf
  calc multisetCount a (Icc x (x + 2))
      ≤ ({n : ℤ | a n ∈ Icc x (x + 1)} ∪ {n : ℤ | a n ∈ Icc (x + 1) (x + 2)}).ncard :=
        Set.ncard_le_ncard hunion hfin
    _ ≤ multisetCount a (Icc x (x + 1)) + multisetCount a (Icc (x + 1) (x + 2)) :=
        Set.ncard_union_le _ _
    _ ≤ k₁ + k₁ := Nat.add_le_add (hunit x) (hx12 ▸ hunit (x + 1))
    _ = 2 * k₁ := by omega

private lemma multisetCount_Icc_three_le {a : ℤ → ℝ} (ha : IsLocallyFiniteSeq a) {k₁ : ℕ}
    (hunit : ∀ x : ℝ, multisetCount a (Icc x (x + 1)) ≤ k₁) (x : ℝ) :
    multisetCount a (Icc x (x + 3)) ≤ 3 * k₁ := by
  have hunion : {n : ℤ | a n ∈ Icc x (x + 3)} ⊆
      {n : ℤ | a n ∈ Icc x (x + 2)} ∪ {n : ℤ | a n ∈ Icc (x + 2) (x + 3)} := by
    intro n hn
    rcases le_total (a n) (x + 2) with hle | hge
    · exact Or.inl ⟨hn.1, hle⟩
    · exact Or.inr ⟨hge, hn.2⟩
  have hfin : ({n : ℤ | a n ∈ Icc x (x + 2)} ∪ {n : ℤ | a n ∈ Icc (x + 2) (x + 3)}).Finite :=
    (ha x (x + 2)).union (ha (x + 2) (x + 3))
  have hx23 : Icc (x + 2) (x + 3) = Icc (x + 2) ((x + 2) + 1) := by ring_nf
  calc multisetCount a (Icc x (x + 3))
      ≤ ({n : ℤ | a n ∈ Icc x (x + 2)} ∪ {n : ℤ | a n ∈ Icc (x + 2) (x + 3)}).ncard :=
        Set.ncard_le_ncard hunion hfin
    _ ≤ multisetCount a (Icc x (x + 2)) + multisetCount a (Icc (x + 2) (x + 3)) :=
        Set.ncard_union_le _ _
    _ ≤ 2 * k₁ + k₁ := Nat.add_le_add (multisetCount_Icc_two_le ha hunit x) (hx23 ▸ hunit (x + 2))
    _ = 3 * k₁ := by omega

/-! ### Section 2: Circle Lower Bound on the Canonical Product -/

private lemma canonicalProductTerm_sub_one_bound {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0) :
    ∃ (d M : ℝ), 0 < d ∧ 0 ≤ M ∧
      ∀ (n : ℕ) (z : ℂ), 2 * d * (M + 1) ≤ ((n + 1 : ℕ) : ℝ) →
        ‖canonicalProductTerm a z n - 1‖ ≤
          4 * d ^ 2 * (‖z‖ ^ 2 + 2 * M * ‖z‖) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  let d : ℝ := multisetDensity a
  have hd : 0 < d := multisetDensity_pos ha
  obtain ⟨M, hM0, hM⟩ := theorem1_bounded_perturbation ha hmono
  refine ⟨d, M, hd, hM0, fun n z hk ↦ ?_⟩
  let φ : ℤ → ℝ := fun m ↦ a m - (m : ℝ) / d
  let k : ℝ := ((n + 1 : ℕ) : ℝ)
  have hkpos : 0 < k := by positivity
  have hkd : M + 1 ≤ k / (2 * d) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hk_half : k / (2 * d) + k / (2 * d) = k / d := by field_simp [hd.ne']; ring
  have hφ1 := abs_le.1 (hM ((n : ℤ) + 1))
  have hφ2 := abs_le.1 (hM (-((n : ℤ) + 1)))
  have ha1_eq : a ((n : ℤ) + 1) = k / d + φ ((n : ℤ) + 1) := by dsimp [φ, k]; push_cast; ring
  have ha2_eq : a (-((n : ℤ) + 1)) = -(k / d) + φ (-((n : ℤ) + 1)) := by
    dsimp [φ, k]; push_cast; ring
  have ha1_low : k / (2 * d) ≤ |a ((n : ℤ) + 1)| :=
    (by linarith : k / (2 * d) ≤ a ((n : ℤ) + 1)).trans (le_abs_self _)
  have ha2_low : k / (2 * d) ≤ |a (-((n : ℤ) + 1))| := by
    have : a (-((n : ℤ) + 1)) ≤ -(k / (2 * d)) := by linarith
    linarith [neg_le_abs (a (-((n : ℤ) + 1)))]
  have hsum_φ : a ((n : ℤ) + 1) + a (-((n : ℤ) + 1)) =
      φ ((n : ℤ) + 1) + φ (-((n : ℤ) + 1)) := by linarith
  have h1 : (a ((n : ℤ) + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hzero _)
  have h2 : (a (-((n : ℤ) + 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hzero _)
  have hterm_eq : canonicalProductTerm a z n - 1 =
      (z ^ 2 - z * (((φ ((n : ℤ) + 1) + φ (-((n : ℤ) + 1)) : ℝ) : ℂ))) /
        ((a ((n : ℤ) + 1) : ℂ) * (a (-((n : ℤ) + 1)) : ℂ)) := by
    rw [← hsum_φ]
    simp only [canonicalProductTerm_def]
    push_cast
    field_simp [h1, h2]
    ring
  have hnum_le : ‖z ^ 2 - z * (((φ ((n : ℤ) + 1) + φ (-((n : ℤ) + 1)) : ℝ) : ℂ))‖ ≤
      ‖z‖ ^ 2 + 2 * M * ‖z‖ := by
    calc ‖z ^ 2 - z * (((φ ((n : ℤ) + 1) + φ (-((n : ℤ) + 1)) : ℝ) : ℂ))‖
        ≤ ‖z ^ 2‖ + ‖z * (((φ ((n : ℤ) + 1) + φ (-((n : ℤ) + 1)) : ℝ) : ℂ))‖ :=
          norm_sub_le _ _
      _ = ‖z‖ ^ 2 + ‖z‖ * |φ ((n : ℤ) + 1) + φ (-((n : ℤ) + 1))| := by
          rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖z‖ ^ 2 + ‖z‖ * (|φ ((n : ℤ) + 1)| + |φ (-((n : ℤ) + 1))|) := by
          gcongr; exact abs_add_le _ _
      _ ≤ ‖z‖ ^ 2 + ‖z‖ * (M + M) := by
          gcongr
          · exact hM _
          · exact hM _
      _ = ‖z‖ ^ 2 + 2 * M * ‖z‖ := by ring
  have hden_ge : k ^ 2 / (4 * d ^ 2) ≤
      ‖(a ((n : ℤ) + 1) : ℂ) * (a (-((n : ℤ) + 1)) : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    calc k ^ 2 / (4 * d ^ 2) = (k / (2 * d)) * (k / (2 * d)) := by ring
      _ ≤ |a ((n : ℤ) + 1)| * |a (-((n : ℤ) + 1))| :=
          mul_le_mul ha1_low ha2_low (by positivity) (abs_nonneg _)
  rw [hterm_eq, norm_div]
  calc ‖z ^ 2 - z * (((φ ((n : ℤ) + 1) + φ (-((n : ℤ) + 1)) : ℝ) : ℂ))‖ /
        ‖(a ((n : ℤ) + 1) : ℂ) * (a (-((n : ℤ) + 1)) : ℂ)‖
      ≤ (‖z‖ ^ 2 + 2 * M * ‖z‖) / (k ^ 2 / (4 * d ^ 2)) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = 4 * d ^ 2 * (‖z‖ ^ 2 + 2 * M * ‖z‖) / k ^ 2 := by field_simp [hd.ne', hkpos.ne']

private lemma tsum_inv_sq_shift_le (N : ℕ) (hN : 1 ≤ N) :
    (∑' n : ℕ, (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  have hsumm : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ 2) := by
    have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.2 one_lt_two
    refine ((summable_nat_add_iff (N + 1)).2 hbase).congr fun n ↦ ?_
    congr 2
  refine hsumm.tsum_le_of_sum_le fun s ↦ ?_
  let M : ℕ := s.sup id + 1
  have hs_sub : s ⊆ Finset.range M := fun n hn ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  calc ∑ n ∈ s, (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ 2
      ≤ ∑ n ∈ Finset.range M, (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ by positivity
    _ ≤ ∑ n ∈ Finset.range M, (1 / ((n + N : ℕ) : ℝ) - 1 / ((n + N + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hnN : (0 : ℝ) < ((n + N : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
        have hnN1 : (0 : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by positivity
        have hdiff : 1 / ((n + N : ℕ) : ℝ) - 1 / ((n + N + 1 : ℕ) : ℝ) =
            1 / (((n + N : ℕ) : ℝ) * ((n + N + 1 : ℕ) : ℝ)) := by
          field_simp [hnN.ne', hnN1.ne']; push_cast; ring
        rw [hdiff]
        refine one_div_le_one_div_of_le (mul_pos hnN hnN1) ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (n + N)) hnN1.le
    _ = 1 / (N : ℝ) - 1 / ((M + N : ℕ) : ℝ) := by
        induction M with
        | zero => simp
        | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    _ ≤ 1 / (N : ℝ) := sub_le_self _ (by positivity)

private lemma real_exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have hpos : 0 < 1 - t := by linarith
  have hinv_le : (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
    have h1 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith
    exact h1.trans (by simpa [add_comm] using Real.add_one_le_exp (2 * t))
  calc Real.exp (-2 * t) = (Real.exp (2 * t))⁻¹ := by rw [← Real.exp_neg]; ring_nf
    _ ≤ (1 - t)⁻¹⁻¹ := inv_anti₀ (inv_pos.2 hpos) hinv_le
    _ = 1 - t := inv_inv _

private lemma norm_tprod_one_add_ge_exp {u : ℕ → ℂ} (hsmall : ∀ n : ℕ, ‖u n‖ ≤ 1 / 2)
    (hsum : Summable (fun n : ℕ ↦ ‖u n‖)) :
    Real.exp (-2 * ∑' n : ℕ, ‖u n‖) ≤ ‖∏' n : ℕ, (1 + u n)‖ := by
  have hm : Multipliable (fun n : ℕ ↦ 1 + u n) := multipliable_one_add_of_summable hsum
  have htend_prod : Tendsto (fun s : Finset ℕ ↦ ∏ n ∈ s, ‖1 + u n‖) atTop
      (𝓝 ‖∏' n : ℕ, (1 + u n)‖) := by
    refine hm.hasProd.norm.congr fun s ↦ ?_
    simp only [norm_prod]
  have htend_exp : Tendsto (fun s : Finset ℕ ↦ Real.exp (-2 * ∑ n ∈ s, ‖u n‖)) atTop
      (𝓝 (Real.exp (-2 * ∑' n : ℕ, ‖u n‖))) :=
    (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hsum.hasSum)
  refine le_of_tendsto_of_tendsto' htend_exp htend_prod fun s ↦ ?_
  calc Real.exp (-2 * ∑ n ∈ s, ‖u n‖)
      = Real.exp (∑ n ∈ s, (-2 * ‖u n‖)) := by rw [Finset.mul_sum]
    _ = ∏ n ∈ s, Real.exp (-2 * ‖u n‖) := Real.exp_sum s _
    _ ≤ ∏ n ∈ s, ‖1 + u n‖ := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun n _ ↦ ?_
        have htri : 1 - ‖u n‖ ≤ ‖1 + u n‖ := by
          have h := norm_sub_norm_le (1 : ℂ) (-u n)
          simpa [sub_neg_eq_add] using h
        exact (real_exp_neg_two_mul_le_one_sub (norm_nonneg _) (hsmall n)).trans htri

private lemma prefix_prod_eq_Icc_criterion (a : ℤ → ℝ) (z : ℂ) (N : ℕ) :
    (1 - z / (a 0 : ℂ)) * ∏ n ∈ Finset.range N, canonicalProductTerm a z n =
      ∏ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - z / (a k : ℂ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N : ℤ) + 1) (insert (-((N : ℤ) + 1)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : ((N : ℤ) + 1) ∉ insert (-((N : ℤ) + 1)) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : (-((N : ℤ) + 1)) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [Finset.prod_range_succ, ← mul_assoc, ih, hsplit, Finset.prod_insert hnot1,
      Finset.prod_insert hnot2, canonicalProductTerm_def]
    ring

private lemma multipliable_canonicalProductTerm_shift_criterion {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (z : ℂ) (K : ℕ) :
    Multipliable (fun n : ℕ ↦ canonicalProductTerm a z (n + K)) := by
  obtain ⟨d, M, _, _, hbound⟩ := canonicalProductTerm_sub_one_bound ha hmono hzero
  let N₀ : ℕ := ⌈2 * d * (M + 1)⌉₊
  let C : ℝ := 4 * d ^ 2 * (‖z‖ ^ 2 + 2 * M * ‖z‖)
  have hbase : Summable (fun n : ℕ ↦ C / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.2 one_lt_two
    simpa only [mul_one_div] using ((summable_nat_add_iff 1).2 h1).mul_left C
  have hsum : Summable (fun n : ℕ ↦ ‖canonicalProductTerm a z (n + K) - 1‖) := by
    refine Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦ C / ((n + K + 1 : ℕ) : ℝ) ^ 2)
      ((summable_nat_add_iff K).2 hbase) ?_
    rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hk : 2 * d * (M + 1) ≤ ((n + K + 1 : ℕ) : ℝ) := by
      have hfl := Nat.le_ceil (2 * d * (M + 1))
      have hle : (N₀ : ℝ) ≤ (n + K : ℝ) := by exact_mod_cast (by omega : N₀ ≤ n + K)
      push_cast; linarith
    simpa only [Real.norm_eq_abs, abs_norm] using hbound (n + K) z hk
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum

private lemma tprod_canonicalProductTerm_split_criterion {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (z : ℂ) (N : ℕ) :
    (∏' n : ℕ, canonicalProductTerm a z n) =
      (∏ n ∈ Finset.range N, canonicalProductTerm a z n) *
        ∏' n : ℕ, canonicalProductTerm a z (n + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmN1 : Multipliable (fun n : ℕ ↦ canonicalProductTerm a z (n + 1 + N)) := by
      convert multipliable_canonicalProductTerm_shift_criterion ha hmono hzero z (N + 1) using 3
      ring
    rw [ih, Finset.prod_range_succ, mul_assoc]
    congr 1
    simpa only [zero_add, add_assoc, add_comm 1 N] using
      tprod_eq_zero_mul' (f := fun n : ℕ ↦ canonicalProductTerm a z (n + N)) hmN1

private lemma head_prod_lower_bound {a : ℤ → ℝ} (ha : IsLocallyFiniteSeq a)
    (hzero : ∀ n : ℤ, a n ≠ 0) {k₁ : ℕ}
    (hunit : ∀ x : ℝ, multisetCount a (Icc x (x + 1)) ≤ k₁)
    {C_N δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1)
    {r : ℝ} (hr : 2 ≤ r) {z : ℂ} (hz : ‖z‖ = r)
    (hsep : ∀ k : ℤ, δ₀ ≤ abs (r - |a k|))
    {N : ℕ} (hN_le : (N : ℝ) ≤ C_N * r) :
    Real.exp (-((2 * C_N + 1) * Real.log 2 + 4 * (k₁ : ℝ) * (2 / δ₀) +
        4 * (k₁ : ℝ) * (Real.log 4 + 1)) * r) ≤
      ∏ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖1 - z / (a k : ℂ)‖ := by
  classical
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let S_far : Finset ℤ := S.filter (fun k ↦ 2 * r < |a k|)
  let S_in : Finset ℤ := S.filter (fun k ↦ |a k| ≤ 2 * r)
  let S_near : Finset ℤ := S_in.filter (fun k ↦ abs (r - |a k|) < 1)
  let S_mid : Finset ℤ := S_in.filter (fun k ↦ 1 ≤ abs (r - |a k|))
  have hS_split : (∏ k ∈ S, ‖1 - z / (a k : ℂ)‖) =
      (∏ k ∈ S_far, ‖1 - z / (a k : ℂ)‖) *
        ((∏ k ∈ S_near, ‖1 - z / (a k : ℂ)‖) * (∏ k ∈ S_mid, ‖1 - z / (a k : ℂ)‖)) := by
    have h1 := Finset.prod_filter_mul_prod_filter_not S (fun k ↦ 2 * r < |a k|)
      (fun k ↦ ‖1 - z / (a k : ℂ)‖)
    have h2 := Finset.prod_filter_mul_prod_filter_not S_in (fun k ↦ abs (r - |a k|) < 1)
      (fun k ↦ ‖1 - z / (a k : ℂ)‖)
    have hSin_eq : S.filter (fun k ↦ ¬ 2 * r < |a k|) = S_in := by
      ext k; simp [S_in, not_lt]
    have hSmid_eq : S_in.filter (fun k ↦ ¬ abs (r - |a k|) < 1) = S_mid := by
      ext k; simp [S_mid, not_lt]
    rw [← h1, hSin_eq, ← h2, hSmid_eq]
  have hfar_ge : Real.exp (-((2 * C_N + 1) * Real.log 2) * r) ≤
      ∏ k ∈ S_far, ‖1 - z / (a k : ℂ)‖ := by
    have hfac : ∀ k ∈ S_far, 1 / 2 ≤ ‖1 - z / (a k : ℂ)‖ := by
      intro k hk
      have hgt : 2 * r < |a k| := (Finset.mem_filter.1 hk).2
      have hpos : 0 < |a k| := by linarith
      have htri : 1 - r / |a k| ≤ ‖1 - z / (a k : ℂ)‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (z / (a k : ℂ))
        simpa [norm_div, Complex.norm_real, Real.norm_eq_abs, hz] using h
      have hdiv : r / |a k| ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hpos zero_lt_two]; linarith
      linarith
    have hcard_le : (S_far.card : ℝ) ≤ (2 * C_N + 1) * r := by
      have h1 : S_far.card ≤ S.card := Finset.card_filter_le _ _
      have hScard : S.card = 2 * N + 1 := by simp [S]; omega
      have h2 : (S_far.card : ℝ) ≤ 2 * (N : ℝ) + 1 := by exact_mod_cast h1.trans_eq hScard
      linarith
    have hpow : (1 / 2 : ℝ) ^ S_far.card = Real.exp (-(Real.log 2 * (S_far.card : ℝ))) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, ← Real.exp_neg]
    calc Real.exp (-((2 * C_N + 1) * Real.log 2) * r)
        ≤ Real.exp (-(Real.log 2 * (S_far.card : ℝ))) := by
          refine Real.exp_le_exp.2 ?_
          have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
          nlinarith
      _ = (1 / 2 : ℝ) ^ S_far.card := hpow.symm
      _ = ∏ _k ∈ S_far, (1 / 2 : ℝ) := by simp
      _ ≤ ∏ k ∈ S_far, ‖1 - z / (a k : ℂ)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac
  have hfactor_common : ∀ k : ℤ, |a k| ≤ 2 * r →
      abs (r - |a k|) / (2 * r) ≤ ‖1 - z / (a k : ℂ)‖ := by
    intro k hak
    have hak_pos : 0 < |a k| := abs_pos.2 (hzero k)
    have hak_c : (a k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hzero k)
    have heq : ‖1 - z / (a k : ℂ)‖ = ‖z - (a k : ℂ)‖ / |a k| := by
      have hid : 1 - z / (a k : ℂ) = ((a k : ℂ) - z) / (a k : ℂ) := by field_simp [hak_c]
      rw [hid, norm_div, norm_sub_rev, Complex.norm_real, Real.norm_eq_abs]
    have hdist : abs (r - |a k|) ≤ ‖z - (a k : ℂ)‖ := by
      have h := abs_norm_sub_norm_le z (a k : ℂ)
      simpa [hz, Complex.norm_real, Real.norm_eq_abs] using h
    rw [heq]
    calc abs (r - |a k|) / (2 * r)
        ≤ abs (r - |a k|) / |a k| :=
          div_le_div_of_nonneg_left (abs_nonneg _) hak_pos hak
      _ ≤ ‖z - (a k : ℂ)‖ / |a k| :=
          div_le_div_of_nonneg_right hdist hak_pos.le
  have hnear_ge : Real.exp (-(4 * (k₁ : ℝ) * (2 / δ₀)) * r) ≤
      ∏ k ∈ S_near, ‖1 - z / (a k : ℂ)‖ := by
    have hfac : ∀ k ∈ S_near, δ₀ / (2 * r) ≤ ‖1 - z / (a k : ℂ)‖ := by
      intro k hk
      have hak := (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).2
      exact (div_le_div_of_nonneg_right (hsep k) (by positivity)).trans (hfactor_common k hak)
    have hnear_sub : (S_near : Set ℤ) ⊆
        {k : ℤ | a k ∈ Icc (r - 1) (r + 1)} ∪ {k : ℤ | a k ∈ Icc (-r - 1) (-r + 1)} := by
      intro k hk
      have hlt : abs (r - |a k|) < 1 := (Finset.mem_filter.1 hk).2
      rw [abs_lt] at hlt
      rcases le_total 0 (a k) with hnonneg | hneg
      · rw [abs_of_nonneg hnonneg] at hlt
        exact Or.inl ⟨by linarith, by linarith⟩
      · rw [abs_of_nonpos hneg] at hlt
        exact Or.inr ⟨by linarith, by linarith⟩
    have hnear_card : S_near.card ≤ 4 * k₁ := by
      have hfin1 : {k : ℤ | a k ∈ Icc (r - 1) (r + 1)}.Finite := ha (r - 1) (r + 1)
      have hfin2 : {k : ℤ | a k ∈ Icc (-r - 1) (-r + 1)}.Finite := ha (-r - 1) (-r + 1)
      rw [← Set.ncard_coe_finset]
      calc (S_near : Set ℤ).ncard
          ≤ ({k : ℤ | a k ∈ Icc (r - 1) (r + 1)} ∪
              {k : ℤ | a k ∈ Icc (-r - 1) (-r + 1)}).ncard :=
            Set.ncard_le_ncard hnear_sub (hfin1.union hfin2)
        _ ≤ multisetCount a (Icc (r - 1) (r + 1)) +
              multisetCount a (Icc (-r - 1) (-r + 1)) := Set.ncard_union_le _ _
        _ ≤ 2 * k₁ + 2 * k₁ := by
            have h1 : Icc (r - 1) (r + 1) = Icc (r - 1) ((r - 1) + 2) := by ring_nf
            have h2 : Icc (-r - 1) (-r + 1) = Icc (-r - 1) ((-r - 1) + 2) := by ring_nf
            rw [h1, h2]
            exact Nat.add_le_add (multisetCount_Icc_two_le ha hunit _)
              (multisetCount_Icc_two_le ha hunit _)
        _ = 4 * k₁ := by omega
    have hbase_le : δ₀ / (2 * r) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have hbase_pos : 0 < δ₀ / (2 * r) := by positivity
    have hlog_le : Real.log (2 * r / δ₀) ≤ (2 / δ₀) * r := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < 2 * r) hδ₀_pos)
      have heq : 2 * r / δ₀ = (2 / δ₀) * r := by ring
      linarith
    have hpow_eq : (δ₀ / (2 * r)) ^ (4 * k₁) =
        Real.exp (-((4 * k₁ : ℕ) : ℝ) * Real.log (2 * r / δ₀)) := by
      have hinv : δ₀ / (2 * r) = (2 * r / δ₀)⁻¹ := (inv_div (2 * r) δ₀).symm
      rw [hinv, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity),
        ← Real.exp_neg]
      congr 1; ring
    calc Real.exp (-(4 * (k₁ : ℝ) * (2 / δ₀)) * r)
        ≤ Real.exp (-((4 * k₁ : ℕ) : ℝ) * Real.log (2 * r / δ₀)) := by
          refine Real.exp_le_exp.2 ?_
          push_cast
          nlinarith
      _ = (δ₀ / (2 * r)) ^ (4 * k₁) := hpow_eq.symm
      _ ≤ (δ₀ / (2 * r)) ^ S_near.card := pow_le_pow_of_le_one hbase_pos.le hbase_le hnear_card
      _ = ∏ _k ∈ S_near, (δ₀ / (2 * r)) := by simp only [Finset.prod_const]
      _ ≤ ∏ k ∈ S_near, ‖1 - z / (a k : ℂ)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hbase_pos.le) hfac
  let M_r : ℕ := ⌊r⌋₊
  have hMr_pos : 1 ≤ M_r := (Nat.le_floor_iff (by positivity)).2 (by norm_num; linarith)
  have hMr_ge : r / 2 ≤ (M_r : ℝ) := by
    have hfl : r < (M_r : ℝ) + 1 := Nat.lt_floor_add_one r
    have h1 : (1 : ℝ) ≤ (M_r : ℝ) := by exact_mod_cast hMr_pos
    linarith
  have hMr_le : (M_r : ℝ) ≤ r := Nat.floor_le (by positivity)
  have hmid_ge : Real.exp (-(4 * (k₁ : ℝ) * (Real.log 4 + 1)) * r) ≤
      ∏ k ∈ S_mid, ‖1 - z / (a k : ℂ)‖ := by
    let bin : ℤ → ℕ := fun k ↦ ⌊abs (r - |a k|)⌋₊
    have hmaps : ∀ k ∈ S_mid, bin k ∈ Finset.Icc 1 M_r := by
      intro k hk
      have hak := (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).2
      have hge1 : 1 ≤ abs (r - |a k|) := (Finset.mem_filter.1 hk).2
      have hle_r : abs (r - |a k|) ≤ r := abs_le.2 ⟨by linarith, by linarith [abs_nonneg (a k)]⟩
      refine Finset.mem_Icc.2 ⟨(Nat.le_floor_iff (abs_nonneg _)).2 (by exact_mod_cast hge1), ?_⟩
      exact Nat.floor_mono hle_r
    have hbin_ge : ∀ j ∈ Finset.Icc 1 M_r,
        ((j : ℝ) / (2 * r)) ^ (4 * k₁) ≤
          ∏ k ∈ S_mid.filter (fun k ↦ bin k = j), ‖1 - z / (a k : ℂ)‖ := by
      intro j hj
      obtain ⟨hj1, hjMr⟩ := Finset.mem_Icc.1 hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 (by omega)
      have hj_le_r : (j : ℝ) ≤ r := (Nat.cast_le.2 hjMr).trans hMr_le
      have hbase_le1 : (j : ℝ) / (2 * r) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      have hfac : ∀ k ∈ S_mid.filter (fun k ↦ bin k = j),
          (j : ℝ) / (2 * r) ≤ ‖1 - z / (a k : ℂ)‖ := by
        intro k hk
        obtain ⟨hk_mid, hk_bin⟩ := Finset.mem_filter.1 hk
        have hak := (Finset.mem_filter.1 (Finset.mem_filter.1 hk_mid).1).2
        have hj_le : (j : ℝ) ≤ abs (r - |a k|) := by
          rw [← hk_bin]; exact Nat.floor_le (abs_nonneg _)
        exact (div_le_div_of_nonneg_right hj_le (by positivity)).trans (hfactor_common k hak)
      have hsub_u : ((S_mid.filter (fun k ↦ bin k = j) : Finset ℤ) : Set ℤ) ⊆
          ({k : ℤ | a k ∈ Icc (r + (j : ℝ)) (r + (j : ℝ) + 1)} ∪
            {k : ℤ | a k ∈ Icc (r - (j : ℝ) - 1) (r - (j : ℝ))}) ∪
          ({k : ℤ | a k ∈ Icc (-r - (j : ℝ) - 1) (-r - (j : ℝ))} ∪
            {k : ℤ | a k ∈ Icc (-r + (j : ℝ)) (-r + (j : ℝ) + 1)}) := by
        intro k hk
        have hk_bin : ⌊abs (r - |a k|)⌋₊ = j := (Finset.mem_filter.1 hk).2
        have hlo : (j : ℝ) ≤ abs (r - |a k|) := by rw [← hk_bin]; exact Nat.floor_le (abs_nonneg _)
        have hhi : abs (r - |a k|) ≤ (j : ℝ) + 1 := by
          have := Nat.lt_floor_add_one (abs (r - |a k|))
          rw [hk_bin] at this
          linarith
        rcases le_total 0 (r - |a k|) with hpos_d | hneg_d
        · rw [abs_of_nonneg hpos_d] at hlo hhi
          rcases le_total 0 (a k) with ha_pos | ha_neg
          · rw [abs_of_nonneg ha_pos] at hlo hhi
            exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
          · rw [abs_of_nonpos ha_neg] at hlo hhi
            exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
        · rw [abs_of_nonpos hneg_d] at hlo hhi
          rcases le_total 0 (a k) with ha_pos | ha_neg
          · rw [abs_of_nonneg ha_pos] at hlo hhi
            exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
          · rw [abs_of_nonpos ha_neg] at hlo hhi
            exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      have hcard_le : (S_mid.filter (fun k ↦ bin k = j)).card ≤ 4 * k₁ := by
        let U1 := {k : ℤ | a k ∈ Icc (r + (j : ℝ)) (r + (j : ℝ) + 1)}
        let U2 := {k : ℤ | a k ∈ Icc (r - (j : ℝ) - 1) (r - (j : ℝ))}
        let U3 := {k : ℤ | a k ∈ Icc (-r - (j : ℝ) - 1) (-r - (j : ℝ))}
        let U4 := {k : ℤ | a k ∈ Icc (-r + (j : ℝ)) (-r + (j : ℝ) + 1)}
        have hfin : ((U1 ∪ U2) ∪ (U3 ∪ U4)).Finite :=
          ((ha _ _).union (ha _ _)).union ((ha _ _).union (ha _ _))
        rw [← Set.ncard_coe_finset]
        calc ((S_mid.filter (fun k ↦ bin k = j) : Finset ℤ) : Set ℤ).ncard
            ≤ ((U1 ∪ U2) ∪ (U3 ∪ U4)).ncard := Set.ncard_le_ncard hsub_u hfin
          _ ≤ (U1 ∪ U2).ncard + (U3 ∪ U4).ncard := Set.ncard_union_le _ _
          _ ≤ (U1.ncard + U2.ncard) + (U3.ncard + U4.ncard) :=
              Nat.add_le_add (Set.ncard_union_le _ _) (Set.ncard_union_le _ _)
          _ ≤ (k₁ + k₁) + (k₁ + k₁) := by
              have hc1 : U1.ncard ≤ k₁ := hunit (r + (j : ℝ))
              have hc2 : U2.ncard ≤ k₁ := by
                have heq : U2 = {k : ℤ | a k ∈ Icc (r - (j : ℝ) - 1) ((r - (j : ℝ) - 1) + 1)} := by
                  ext k; simp only [Set.mem_ofPred_eq, mem_Icc, U2]
                  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
                rw [heq]; exact hunit _
              have hc3 : U3.ncard ≤ k₁ := by
                have heq : U3 =
                    {k : ℤ | a k ∈ Icc (-r - (j : ℝ) - 1) ((-r - (j : ℝ) - 1) + 1)} := by
                  ext k; simp only [Set.mem_ofPred_eq, mem_Icc, U3]
                  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
                rw [heq]; exact hunit _
              have hc4 : U4.ncard ≤ k₁ := hunit (-r + (j : ℝ))
              omega
          _ = 4 * k₁ := by omega
      calc ((j : ℝ) / (2 * r)) ^ (4 * k₁)
          ≤ ((j : ℝ) / (2 * r)) ^ (S_mid.filter (fun k ↦ bin k = j)).card :=
            pow_le_pow_of_le_one (by positivity) hbase_le1 hcard_le
        _ = ∏ _k ∈ S_mid.filter (fun k ↦ bin k = j), ((j : ℝ) / (2 * r)) := by
            simp only [Finset.prod_const]
        _ ≤ ∏ k ∈ S_mid.filter (fun k ↦ bin k = j), ‖1 - z / (a k : ℂ)‖ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac
    have hprod_id : (∏ j ∈ Finset.Icc 1 M_r, ((j : ℝ) / (2 * r))) =
        (M_r.factorial : ℝ) / (2 * r) ^ M_r := by
      have hcard : (Finset.Icc 1 M_r).card = M_r := by simp
      rw [Finset.prod_div_distrib, Finset.prod_const, hcard]
      congr 1
      clear hmaps hbin_ge
      induction M_r with
      | zero => simp
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), ih, Nat.factorial_succ]
        push_cast
        ring
    have hfac_ge : Real.exp (-(Real.log 4 + 1) * r) ≤ (M_r.factorial : ℝ) / (2 * r) ^ M_r := by
      have hpow_fac := Real.pow_div_factorial_le_exp (M_r : ℝ) (Nat.cast_nonneg M_r) M_r
      have hfac_pos : (0 : ℝ) < (M_r.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos M_r)
      have hratio_ge : (1 / 4 : ℝ) ≤ (M_r : ℝ) / (2 * r) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      have h14_eq : (1 / 4 : ℝ) ^ M_r = Real.exp (-(Real.log 4 * (M_r : ℝ))) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
          ← Real.exp_neg]
      have h1 : ((M_r : ℝ) / (2 * r)) ^ M_r * Real.exp (-(M_r : ℝ)) ≤
          (M_r.factorial : ℝ) / (2 * r) ^ M_r := by
        rw [div_pow, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hle1 : (M_r : ℝ) ^ M_r ≤ Real.exp (M_r : ℝ) * (M_r.factorial : ℝ) :=
          (div_le_iff₀ hfac_pos).1 hpow_fac
        have hle2 := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos (-(M_r : ℝ))).le
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hle2
        rw [mul_comm]
        exact hle2
      calc Real.exp (-(Real.log 4 + 1) * r)
          ≤ Real.exp (-((Real.log 4 + 1) * (M_r : ℝ))) := by
            refine Real.exp_le_exp.2 ?_
            have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            nlinarith
        _ = Real.exp (-(Real.log 4 * (M_r : ℝ))) * Real.exp (-(M_r : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = (1 / 4 : ℝ) ^ M_r * Real.exp (-(M_r : ℝ)) := by rw [h14_eq]
        _ ≤ ((M_r : ℝ) / (2 * r)) ^ M_r * Real.exp (-(M_r : ℝ)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio_ge M_r)
              (Real.exp_pos _).le
        _ ≤ (M_r.factorial : ℝ) / (2 * r) ^ M_r := h1
    have hpow_prod : (∏ j ∈ Finset.Icc 1 M_r, ((j : ℝ) / (2 * r))) ^ (4 * k₁) =
        ∏ j ∈ Finset.Icc 1 M_r, ((j : ℝ) / (2 * r)) ^ (4 * k₁) := by
      simp only [Finset.prod_pow]
    calc Real.exp (-(4 * (k₁ : ℝ) * (Real.log 4 + 1)) * r)
        = (Real.exp (-(Real.log 4 + 1) * r)) ^ (4 * k₁) := by
          rw [← Real.rpow_natCast, ← Real.exp_mul]
          congr 1; push_cast; ring
      _ ≤ ((M_r.factorial : ℝ) / (2 * r) ^ M_r) ^ (4 * k₁) :=
          pow_le_pow_left₀ (Real.exp_pos _).le hfac_ge (4 * k₁)
      _ = ∏ j ∈ Finset.Icc 1 M_r, ((j : ℝ) / (2 * r)) ^ (4 * k₁) := by
          rw [← hprod_id, hpow_prod]
      _ ≤ ∏ j ∈ Finset.Icc 1 M_r,
            ∏ k ∈ S_mid.filter (fun k ↦ bin k = j), ‖1 - z / (a k : ℂ)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hbin_ge
      _ = ∏ k ∈ S_mid, ‖1 - z / (a k : ℂ)‖ :=
          Finset.prod_fiberwise_of_maps_to hmaps fun k ↦ ‖1 - z / (a k : ℂ)‖
  rw [hS_split]
  calc Real.exp (-((2 * C_N + 1) * Real.log 2 + 4 * (k₁ : ℝ) * (2 / δ₀) +
          4 * (k₁ : ℝ) * (Real.log 4 + 1)) * r)
      = Real.exp (-((2 * C_N + 1) * Real.log 2) * r) *
          (Real.exp (-(4 * (k₁ : ℝ) * (2 / δ₀)) * r) *
            Real.exp (-(4 * (k₁ : ℝ) * (Real.log 4 + 1)) * r)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ (∏ k ∈ S_far, ‖1 - z / (a k : ℂ)‖) *
          ((∏ k ∈ S_near, ‖1 - z / (a k : ℂ)‖) * (∏ k ∈ S_mid, ‖1 - z / (a k : ℂ)‖)) :=
        mul_le_mul hfar_ge (mul_le_mul hnear_ge hmid_ge (Real.exp_pos _).le
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
          (by positivity) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

private lemma canonicalProduct_exists_circle_lower_bound {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0) :
    ∃ (c R₀ : ℝ), 0 < c ∧ 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∃ r : ℝ, R ≤ r ∧ r ≤ R + 1 ∧
        ∀ z : ℂ, ‖z‖ = r → Real.exp (-c * r) ≤ ‖canonicalProduct a z‖ := by
  classical
  obtain ⟨k₁, _, hunit⟩ := ha.exists_unit_bound
  obtain ⟨d, M, hd, hM0, hbound⟩ := canonicalProductTerm_sub_one_bound ha hmono hzero
  let δ₀ : ℝ := 1 / (2 * ((6 * k₁ : ℕ) + 1 : ℝ))
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le : δ₀ ≤ 1 := by
    dsimp only [δ₀]; rw [div_le_one (by positivity)]; norm_cast; omega
  let m₀ : ℕ := ⌈2 * d * (M + 1)⌉₊ + 1
  let K_coeff : ℝ := 8 * d ^ 2 * (1 + 2 * M) + 2
  have hK_coeff : 0 < K_coeff := by positivity
  let C_N : ℝ := K_coeff + 1 + (m₀ : ℝ)
  have hCN : 0 < C_N := by positivity
  let c_head : ℝ := (2 * C_N + 1) * Real.log 2 + 4 * (k₁ : ℝ) * (2 / δ₀) +
    4 * (k₁ : ℝ) * (Real.log 4 + 1)
  let c_tail : ℝ := 4 * d ^ 2 * (1 + 2 * M)
  let c : ℝ := c_head + c_tail + 1
  have hc_pos : 0 < c := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hch : 0 ≤ c_head := by dsimp [c_head]; positivity
    have hct : 0 ≤ c_tail := by positivity
    dsimp [c]; linarith
  refine ⟨c, 2, hc_pos, zero_lt_two, fun R hR ↦ ?_⟩
  obtain ⟨S_pos, hSpos_card, hSpos_mem⟩ := exists_finset_image_Icc_card_le ha.1
    (K := 3 * k₁) (by
      have heq : Icc (R - 1) (R + 2) = Icc (R - 1) ((R - 1) + 3) := by ring_nf
      rw [heq]; exact multisetCount_Icc_three_le ha.1 hunit _)
  obtain ⟨S_neg, hSneg_card, hSneg_mem⟩ := exists_finset_image_Icc_card_le ha.1
    (K := 3 * k₁) (by
      have heq : Icc (-R - 2) (-R + 1) = Icc (-R - 2) ((-R - 2) + 3) := by ring_nf
      rw [heq]; exact multisetCount_Icc_three_le ha.1 hunit _)
  let P : Finset ℝ := S_pos ∪ S_neg.image Neg.neg
  have hP_card : P.card ≤ 6 * k₁ := by
    calc P.card ≤ S_pos.card + (S_neg.image Neg.neg).card := Finset.card_union_le _ _
      _ ≤ S_pos.card + S_neg.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ 3 * k₁ + 3 * k₁ := Nat.add_le_add hSpos_card hSneg_card
      _ = 6 * k₁ := by omega
  obtain ⟨r, hr_mem, hr_avoid⟩ := exists_mem_Icc_forall_dist_ge (by linarith : R < R + 1) P
  have hr2 : 2 ≤ r := hR.trans hr_mem.1
  have hsep : ∀ k : ℤ, δ₀ ≤ abs (r - |a k|) := by
    intro k
    have hplus : δ₀ ≤ |r - a k| := by
      by_cases hmem : a k ∈ Icc (R - 1) (R + 2)
      · have hp : a k ∈ P := Finset.mem_union_left _ (hSpos_mem k hmem)
        have h1 := hr_avoid (a k) hp
        have hden : 2 * ((P.card : ℝ) + 1) ≤ 2 * ((6 * k₁ : ℕ) + 1 : ℝ) := by
          have : (P.card : ℝ) ≤ ((6 * k₁ : ℕ) : ℝ) := Nat.cast_le.2 hP_card
          linarith
        calc δ₀ = (R + 1 - R) / (2 * ((6 * k₁ : ℕ) + 1 : ℝ)) := by ring
          _ ≤ (R + 1 - R) / (2 * ((P.card : ℝ) + 1)) :=
              div_le_div_of_nonneg_left (by linarith) (by positivity) hden
          _ ≤ |r - a k| := h1
      · simp only [mem_Icc, not_and_or, not_le] at hmem
        rcases hmem with hlt | hgt
        · exact hδ₀_le.trans ((by linarith [hr_mem.1] : (1 : ℝ) ≤ r - a k).trans (le_abs_self _))
        · exact hδ₀_le.trans
            ((by linarith [hr_mem.2] : (1 : ℝ) ≤ -(r - a k)).trans (neg_le_abs _))
    have hminus : δ₀ ≤ |r + a k| := by
      by_cases hmem : a k ∈ Icc (-R - 2) (-R + 1)
      · have hp : -a k ∈ P :=
          Finset.mem_union_right _ (Finset.mem_image.2 ⟨a k, hSneg_mem k hmem, rfl⟩)
        have h1 := hr_avoid (-a k) hp
        have hden : 2 * ((P.card : ℝ) + 1) ≤ 2 * ((6 * k₁ : ℕ) + 1 : ℝ) := by
          have : (P.card : ℝ) ≤ ((6 * k₁ : ℕ) : ℝ) := Nat.cast_le.2 hP_card
          linarith
        have hsub_eq : |r - (-a k)| = |r + a k| := by ring_nf
        rw [hsub_eq] at h1
        calc δ₀ = (R + 1 - R) / (2 * ((6 * k₁ : ℕ) + 1 : ℝ)) := by ring
          _ ≤ (R + 1 - R) / (2 * ((P.card : ℝ) + 1)) :=
              div_le_div_of_nonneg_left (by linarith) (by positivity) hden
          _ ≤ |r + a k| := h1
      · simp only [mem_Icc, not_and_or, not_le] at hmem
        rcases hmem with hlt | hgt
        · exact hδ₀_le.trans
            ((by linarith [hr_mem.2] : (1 : ℝ) ≤ -(r + a k)).trans (neg_le_abs _))
        · exact hδ₀_le.trans ((by linarith [hr_mem.1] : (1 : ℝ) ≤ r + a k).trans (le_abs_self _))
    rcases le_total 0 (a k) with ha_pos | ha_neg
    · rwa [abs_of_nonneg ha_pos]
    · rwa [abs_of_nonpos ha_neg, sub_neg_eq_add]
  refine ⟨r, hr_mem.1, hr_mem.2, fun z hz ↦ ?_⟩
  let K_N : ℕ := ⌈K_coeff * r⌉₊
  let N : ℕ := K_N + m₀
  have hN1 : 1 ≤ N := by omega
  have hN_ge_m₀ : 2 * d * (M + 1) ≤ (N : ℝ) := by
    have hfl := Nat.le_ceil (2 * d * (M + 1))
    have h1 : ((m₀ : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 (Nat.le_add_left m₀ K_N)
    have hm₀_cast : (m₀ : ℝ) = (⌈2 * d * (M + 1)⌉₊ : ℝ) + 1 := by simp [m₀]
    linarith
  have hN_ge_K : K_coeff * r ≤ (N : ℝ) :=
    (Nat.le_ceil (K_coeff * r)).trans (Nat.cast_le.2 (Nat.le_add_right K_N m₀))
  have hN_le_CN : (N : ℝ) ≤ C_N * r := by
    have hK_lt : (K_N : ℝ) ≤ K_coeff * r + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hN_cast : (N : ℝ) = (K_N : ℝ) + (m₀ : ℝ) := by simp [N]
    dsimp only [C_N]
    nlinarith
  have hsplit : canonicalProduct a z =
      (∏ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - z / (a k : ℂ))) *
        ∏' n : ℕ, (1 + (canonicalProductTerm a z (n + N) - 1)) := by
    rw [canonicalProduct_def, tprod_canonicalProductTerm_split_criterion ha hmono hzero z N,
      ← mul_assoc, prefix_prod_eq_Icc_criterion]
    simp only [add_sub_cancel]
  let u : ℕ → ℂ := fun n ↦ canonicalProductTerm a z (n + N) - 1
  have hu_bound : ∀ n : ℕ,
      ‖u n‖ ≤ (4 * d ^ 2 * (1 + 2 * M) * r ^ 2) / ((n + N + 1 : ℕ) : ℝ) ^ 2 := by
    intro n
    have hk : 2 * d * (M + 1) ≤ ((n + N + 1 : ℕ) : ℝ) :=
      hN_ge_m₀.trans (Nat.cast_le.2 (by omega))
    have hb := hbound (n + N) z hk
    rw [hz] at hb
    have hr_sq : r ^ 2 + 2 * M * r ≤ (1 + 2 * M) * r ^ 2 := by
      have h1 : 2 * M * r ≤ 2 * M * r ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [hr2]) (by positivity)
      linarith
    have hmul_le : 4 * d ^ 2 * (r ^ 2 + 2 * M * r) ≤ 4 * d ^ 2 * (1 + 2 * M) * r ^ 2 := by
      have hd2 : 0 ≤ 4 * d ^ 2 := by positivity
      calc 4 * d ^ 2 * (r ^ 2 + 2 * M * r)
          ≤ 4 * d ^ 2 * ((1 + 2 * M) * r ^ 2) := mul_le_mul_of_nonneg_left hr_sq hd2
        _ = 4 * d ^ 2 * (1 + 2 * M) * r ^ 2 := by ring
    calc ‖u n‖ ≤ 4 * d ^ 2 * (r ^ 2 + 2 * M * r) / ((n + N + 1 : ℕ) : ℝ) ^ 2 := hb
      _ ≤ (4 * d ^ 2 * (1 + 2 * M) * r ^ 2) / ((n + N + 1 : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hmul_le (by positivity)
  have hN_ge_2r : 2 * r ≤ (N : ℝ) := by
    have hd2m : 0 ≤ 8 * d ^ 2 * (1 + 2 * M) * r := by positivity
    dsimp [K_coeff] at hN_ge_K
    nlinarith
  have hu_small : ∀ n : ℕ, ‖u n‖ ≤ 1 / 2 := by
    intro n
    have hden_ge : (N : ℝ) ≤ ((n + N + 1 : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
    have hN2 : 8 * d ^ 2 * (1 + 2 * M) * r ^ 2 ≤ (N : ℝ) ^ 2 := by
      have h1 : 8 * d ^ 2 * (1 + 2 * M) * r ≤ (N : ℝ) := by
        dsimp [K_coeff] at hN_ge_K; nlinarith
      nlinarith
    calc ‖u n‖ ≤ (4 * d ^ 2 * (1 + 2 * M) * r ^ 2) / ((n + N + 1 : ℕ) : ℝ) ^ 2 := hu_bound n
      _ ≤ (4 * d ^ 2 * (1 + 2 * M) * r ^ 2) / (N : ℝ) ^ 2 := by gcongr
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
  have hu_summable : Summable (fun n : ℕ ↦ ‖u n‖) := by
    have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.2 one_lt_two
    have hmaj : Summable (fun n : ℕ ↦
        (4 * d ^ 2 * (1 + 2 * M) * r ^ 2) / ((n + N + 1 : ℕ) : ℝ) ^ 2) := by
      refine (((summable_nat_add_iff (N + 1)).2 hbase).mul_left
        (4 * d ^ 2 * (1 + 2 * M) * r ^ 2)).congr fun n ↦ ?_
      rw [mul_one_div]; congr 2
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_bound hmaj
  have htsum_le : (∑' n : ℕ, ‖u n‖) ≤ (c_tail / 2) * r := by
    have hmaj : Summable (fun n : ℕ ↦
        (4 * d ^ 2 * (1 + 2 * M) * r ^ 2) / ((n + N + 1 : ℕ) : ℝ) ^ 2) := by
      have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.2 one_lt_two
      refine (((summable_nat_add_iff (N + 1)).2 hbase).mul_left
        (4 * d ^ 2 * (1 + 2 * M) * r ^ 2)).congr fun n ↦ ?_
      rw [mul_one_div]; congr 2
    calc ∑' n : ℕ, ‖u n‖
        ≤ ∑' n : ℕ, (4 * d ^ 2 * (1 + 2 * M) * r ^ 2) / ((n + N + 1 : ℕ) : ℝ) ^ 2 :=
          hu_summable.tsum_mono hmaj hu_bound
      _ = (4 * d ^ 2 * (1 + 2 * M) * r ^ 2) *
            ∑' n : ℕ, (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ 2 := by
          rw [← tsum_mul_left]; congr 1; ext n; ring
      _ ≤ (4 * d ^ 2 * (1 + 2 * M) * r ^ 2) * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_inv_sq_shift_le N hN1) (by positivity)
      _ ≤ (4 * d ^ 2 * (1 + 2 * M) * r ^ 2) * (1 / (2 * r)) := by gcongr
      _ = (c_tail / 2) * r := by dsimp only [c_tail]; field_simp [hr2]
  have htail_ge : Real.exp (-c_tail * r) ≤ ‖∏' n : ℕ, (1 + u n)‖ := by
    calc Real.exp (-c_tail * r)
        ≤ Real.exp (-2 * ∑' n : ℕ, ‖u n‖) := Real.exp_le_exp.2 (by linarith)
      _ ≤ ‖∏' n : ℕ, (1 + u n)‖ := norm_tprod_one_add_ge_exp hu_small hu_summable
  have hhead_ge :=
    head_prod_lower_bound ha.1 hzero hunit hδ₀_pos hδ₀_le hr2 hz hsep hN_le_CN
  rw [hsplit, norm_mul, norm_prod]
  calc Real.exp (-c * r)
      ≤ Real.exp (-(c_head + c_tail) * r) := Real.exp_le_exp.2 (by dsimp [c]; nlinarith)
    _ = Real.exp (-c_head * r) * Real.exp (-c_tail * r) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ (∏ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖1 - z / (a k : ℂ)‖) *
          ‖∏' n : ℕ, (1 + u n)‖ :=
        mul_le_mul hhead_ge htail_ge (Real.exp_pos _).le
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-! ### Section 3: Sufficiency of Uniform Boundedness of `g` on `ℝ` -/

private lemma isEntireAlmostPeriodic_exists_strip_bound_criterion {G : ℂ → ℂ}
    (hG : IsEntireAlmostPeriodic G) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, |z.im| ≤ R → ‖G z‖ ≤ B := by
  obtain ⟨L, _, hrel⟩ := isRelativelyDense_real_iff_Ioo.1
    (hG.2.2 (-R) R (EReal.bot_lt_coe (-R)) (EReal.coe_lt_top R) (by linarith) 1 zero_lt_one)
  let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hcomp : IsCompact ((G ∘ φ) '' (Icc (0 : ℝ) L ×ˢ Icc (-R) R)) :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := L)).prod (isCompact_Icc (a := -R) (b := R))).image
      (hG.1.continuous.comp (by fun_prop))
  obtain ⟨B₀, hB₀⟩ := hcomp.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨max B₀ 0 + 1, by linarith [le_max_right B₀ 0], fun z hz ↦ ?_⟩
  obtain ⟨τ, hτ, δ, hδ, hle⟩ := hrel (-z.re)
  have hy : z.im ∈ Icc (-R) R := abs_le.1 hz
  have hmem : (G ∘ φ) (z.re + τ, z.im) ∈ (G ∘ φ) '' (Icc (0 : ℝ) L ×ˢ Icc (-R) R) :=
    ⟨(z.re + τ, z.im), ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hy⟩, rfl⟩
  have hbd1 : ‖G (((z.re + τ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I)‖ ≤ B₀ := by
    simpa [φ, mem_closedBall, dist_zero_right] using hB₀ hmem
  have hzeq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  rw [hzeq]
  calc ‖G ((z.re : ℂ) + (z.im : ℂ) * Complex.I)‖
      = ‖G (((z.re + τ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) -
          (G (((z.re + τ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) -
            G ((z.re : ℂ) + (z.im : ℂ) * Complex.I))‖ := by ring_nf
    _ ≤ ‖G (((z.re + τ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I)‖ +
          ‖G (((z.re + τ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) -
            G ((z.re : ℂ) + (z.im : ℂ) * Complex.I)‖ := norm_sub_le _ _
    _ ≤ max B₀ 0 + 1 := add_le_add (hbd1.trans (le_max_left B₀ 0)) ((hle z.re z.im hy).trans hδ.le)

private lemma canonicalProduct_substrip_bound_of_real_bound {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b)
    {B : ℝ} (hg : ∀ x : ℝ, ‖smallFreqExponent Γ b (x : ℂ)‖ ≤ B)
    (α β : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ∀ y ∈ Icc α β,
      ‖canonicalProduct a ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M := by
  let R : ℝ := max |α| |β|
  have hR : 0 ≤ R := le_max_of_le_left (abs_nonneg α)
  obtain ⟨C, _, hC⟩ := smallFreqExponent_sub_real_bound hft hR
  obtain ⟨MF, hMF0, hMF⟩ := isEntireAlmostPeriodic_exists_strip_bound_criterion
    (theorem2_canonicalEntireAP hmono hzero hft).1 hR
  let B₀ : ℝ := max B 0
  refine ⟨Real.exp (B₀ + C) * MF, by positivity, fun x y hy ↦ ?_⟩
  have hy_abs : |y| ≤ R := by
    rw [abs_le]
    have h1 := abs_le.1 (le_max_left |α| |β|)
    have h2 := abs_le.1 (le_max_right |α| |β|)
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hg_norm : ‖smallFreqExponent Γ b ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B₀ + C := by
    calc ‖smallFreqExponent Γ b ((x : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ ‖smallFreqExponent Γ b (x : ℂ)‖ +
            ‖smallFreqExponent Γ b ((x : ℂ) + (y : ℂ) * Complex.I) -
              smallFreqExponent Γ b (x : ℂ)‖ := by
          simpa using norm_add_le (smallFreqExponent Γ b (x : ℂ))
            (smallFreqExponent Γ b ((x : ℂ) + (y : ℂ) * Complex.I) -
              smallFreqExponent Γ b (x : ℂ))
      _ ≤ B₀ + C := add_le_add ((hg x).trans (le_max_left B 0)) (hC x y hy_abs)
  have hfeq : canonicalProduct a ((x : ℂ) + (y : ℂ) * Complex.I) =
      Complex.exp (-smallFreqExponent Γ b ((x : ℂ) + (y : ℂ) * Complex.I)) *
        canonicalEntireAP a Γ b ((x : ℂ) + (y : ℂ) * Complex.I) := by
    rw [canonicalEntireAP_def, ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_mul]
  have him : (((x : ℂ) + (y : ℂ) * Complex.I).im) = y := by simp
  rw [hfeq, norm_mul, Complex.norm_exp, Complex.neg_re]
  have hre_le : -(smallFreqExponent Γ b ((x : ℂ) + (y : ℂ) * Complex.I)).re ≤ B₀ + C :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hg_norm)
  exact mul_le_mul (Real.exp_le_exp.2 hre_le) (hMF _ (by rwa [him])) (norm_nonneg _) (by positivity)

private lemma canonicalProduct_line_one_isBohrAlmostPeriodic_of_real_bound
    {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b)
    {B : ℝ} (hg : ∀ x : ℝ, ‖smallFreqExponent Γ b (x : ℂ)‖ ≤ B) :
    IsAlmostPeriodic (fun x : ℝ ↦
      canonicalProduct a ((x : ℂ) + (1 : ℂ) * Complex.I)) := by
  obtain ⟨B₁, _, hB₁⟩ := smallFreqExponent_add_horizLogIntegral_upper_bound hmono hzero hft
    zero_lt_one le_rfl
  obtain ⟨C₁, _, hC₁⟩ := smallFreqExponent_sub_real_bound hft zero_le_one
  let Φ : ℝ → ℂ := fun x ↦ horizLogIntegral a 1 x + Real.pi * Complex.I * b 0 * (x : ℂ)
  have hΦ_bd : ∃ M : ℝ, ∀ x : ℝ, ‖Φ x‖ ≤ M := by
    refine ⟨B₁ + max B 0 + C₁, fun x ↦ ?_⟩
    have hg1 : ‖smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I)‖ ≤ max B 0 + C₁ := by
      calc ‖smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I)‖
          ≤ ‖smallFreqExponent Γ b (x : ℂ)‖ +
              ‖smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I) -
                smallFreqExponent Γ b (x : ℂ)‖ := by
            simpa using norm_add_le (smallFreqExponent Γ b (x : ℂ))
              (smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I) -
                smallFreqExponent Γ b (x : ℂ))
        _ ≤ max B 0 + C₁ := add_le_add ((hg x).trans (le_max_left B 0))
            (hC₁ x 1 (by simp))
    have hsum1 : ‖smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I) + Φ x‖ ≤ B₁ := by
      have hraw := hB₁ x 1 (left_mem_Icc.2 le_rfl)
      simp only [Complex.ofReal_one] at hraw
      have heq : smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I) + Φ x =
          smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I) +
            horizLogIntegral a 1 x + Real.pi * Complex.I * b 0 * (x : ℂ) := by
        dsimp only [Φ]; ring
      rwa [heq]
    have hsub : ‖smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I) + Φ x‖ -
        ‖smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I)‖ ≤ ‖Φ x‖ := by
      have h := norm_sub_norm_le
        (smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I) + Φ x)
        (smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I))
      simpa only [add_sub_cancel_left] using h
    have hsub2 : ‖smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I)‖ -
        ‖smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I) + Φ x‖ ≤ ‖Φ x‖ := by
      have h := norm_sub_norm_le
        (smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I))
        (smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I) + Φ x)
      simpa only [sub_add_cancel_left, norm_neg] using h
    have htri : ‖Φ x‖ ≤ ‖smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I) + Φ x‖ +
        ‖smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I)‖ := by
      calc ‖Φ x‖ = ‖(smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I) + Φ x) -
            smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I)‖ := by ring_nf
        _ ≤ ‖smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I) + Φ x‖ +
            ‖smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I)‖ := norm_sub_le _ _
    linarith
  have hf_diff := differentiable_canonicalProduct ha hmono hzero
  have hf_ne : ∀ t : ℝ, canonicalProduct a ((t : ℂ) + (1 : ℂ) * Complex.I) ≠ 0 := fun t ↦
    canonicalProduct_ne_zero_of_not_mem ha hmono hzero fun n h ↦ by
      have him := congrArg Complex.im h; simp at him
  let ld : ℝ → ℂ := fun t ↦
    deriv (canonicalProduct a) ((t : ℂ) + (1 : ℂ) * Complex.I) /
      canonicalProduct a ((t : ℂ) + (1 : ℂ) * Complex.I)
  have hld_cont : Continuous ld := by
    have hline : Continuous (fun t : ℝ ↦ (t : ℂ) + (1 : ℂ) * Complex.I) := by fun_prop
    exact ((hf_diff.contDiff (n := 2)).continuous_deriv (by norm_num) |>.comp hline).div
      (hf_diff.continuous.comp hline) hf_ne
  have hΦ_deriv : ∀ x : ℝ, HasDerivAt Φ (ld x + Real.pi * Complex.I * b 0) x := by
    intro x
    have h1 : HasDerivAt (horizLogIntegral a 1) (ld x) x :=
      intervalIntegral.integral_hasDerivAt_right (hld_cont.intervalIntegrable _ _)
        (hld_cont.stronglyMeasurableAtFilter _ _) hld_cont.continuousAt
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.pi * Complex.I * b 0 * (t : ℂ))
        (Real.pi * Complex.I * b 0) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Real.pi * Complex.I * b 0)
    exact h1.add h2
  have hΦ_ap : IsAlmostPeriodic Φ := by
    refine isBohrAlmostPeriodic_complex_of_bounded_deriv
      (fun x ↦ (hΦ_deriv x).differentiableAt) hΦ_bd ?_
    rw [funext fun x ↦ (hΦ_deriv x).deriv]
    exact isAlmostPeriodic_add (prop4_logDeriv_isBohrAlmostPeriodic hmono hzero hft one_ne_zero)
      (isAlmostPeriodic_const _)
  have hphase_ap : IsAlmostPeriodic
      (fun x : ℝ ↦ Complex.exp (-Real.pi * Complex.I * b 0 * (x : ℂ))) := by
    refine isAlmostPeriodic_congr (isBohrAlmostPeriodic_exp_I_mul (-Real.pi * (b 0).re))
      fun x ↦ ?_
    congr 1; rw [b_zero_ofReal hft]
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_re]; ring
  have hprod_ap := isAlmostPeriodic_smul
    (isAlmostPeriodic_mul hphase_ap (isBohrAlmostPeriodic_cexp hΦ_ap))
    (canonicalProduct a ((1 : ℂ) * Complex.I))
  refine isAlmostPeriodic_congr hprod_ap fun x ↦ ?_
  dsimp only [Φ]
  have h1eq := canonicalProduct_eq_mul_cexp_horizLogIntegral ha hmono hzero one_ne_zero x
  simp only [Complex.ofReal_one] at h1eq
  rw [smul_eq_mul, h1eq, ← Complex.exp_add]
  congr 2; ring

/-! ### Section 4: Necessity of Uniform Boundedness of `g` on `ℝ` -/

private lemma quotient_strip_bound {a : ℤ → ℝ} (ha : IsAlmostPeriodicMultiset a)
    {H₁ H₂ R : ℂ → ℂ} (hH₁ : IsEntireAlmostPeriodic H₁) (hH₂ : IsEntireAlmostPeriodic H₂)
    (hne₂ : ∃ z₀ : ℂ, H₂ z₀ ≠ 0) (hzeros₂ : ∀ w : ℂ, H₂ w = 0 → ∃ n : ℤ, w = (a n : ℂ))
    (hR_diff : Differentiable ℂ R) (hprod : ∀ z : ℂ, R z * H₂ z = H₁ z) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, |z.im| ≤ M → ‖R z‖ ≤ B := by
  classical
  obtain ⟨k₁, _, hunit⟩ := ha.exists_unit_bound
  let ε₀ : ℝ := 1 / (8 * ((2 * k₁ : ℕ) + 1 : ℝ))
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_le : ε₀ ≤ 1 / 4 := by
    dsimp only [ε₀]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; norm_cast; omega
  let M' : ℝ := max M 1
  have hM'_pos : 0 ≤ M' := le_max_of_le_right zero_le_one
  obtain ⟨m, hm_pos, hm_low⟩ := levin_zero_avoidance_lower_bound hH₂ hne₂ hε₀_pos hM'_pos
  obtain ⟨B₁, _, hB₁⟩ := isEntireAlmostPeriodic_exists_strip_bound_criterion hH₁ hM'_pos
  refine ⟨B₁ / m, by positivity, fun z₀ hz₀ ↦ ?_⟩
  have hbound_of_avoid : ∀ w : ℂ, |w.im| ≤ M' →
      (∀ n : ℤ, ε₀ ≤ ‖w - (a n : ℂ)‖) → ‖R w‖ ≤ B₁ / m := by
    intro w hw_im hw_av
    have hH₂_ge : m ≤ ‖H₂ w‖ := hm_low w hw_im fun u hu ↦ by
      obtain ⟨n, rfl⟩ := hzeros₂ u hu
      exact hw_av n
    have hmul_le : ‖R w‖ * m ≤ B₁ := by
      calc ‖R w‖ * m ≤ ‖R w‖ * ‖H₂ w‖ := mul_le_mul_of_nonneg_left hH₂_ge (norm_nonneg _)
        _ = ‖R w * H₂ w‖ := (norm_mul _ _).symm
        _ = ‖H₁ w‖ := by rw [hprod w]
        _ ≤ B₁ := hB₁ w hw_im
    exact (le_div_iff₀ hm_pos).2 hmul_le
  rcases le_or_gt (1 / 4 : ℝ) |z₀.im| with him_ge | him_lt
  · refine hbound_of_avoid z₀ (hz₀.trans (le_max_left M 1)) fun n ↦ ?_
    have him_eq : (z₀ - (a n : ℂ)).im = z₀.im := by simp
    calc ε₀ ≤ 1 / 4 := hε₀_le
      _ ≤ |z₀.im| := him_ge
      _ = |(z₀ - (a n : ℂ)).im| := by rw [him_eq]
      _ ≤ ‖z₀ - (a n : ℂ)‖ := Complex.abs_im_le_norm _
  · let x₀ : ℝ := z₀.re
    obtain ⟨S, hScard, hSmem⟩ := exists_finset_image_Icc_card_le ha.1 (K := 2 * k₁) (by
      have heq : Icc (x₀ - 1) (x₀ + 1) = Icc (x₀ - 1) ((x₀ - 1) + 2) := by ring_nf
      rw [heq]; exact multisetCount_Icc_two_le ha.1 hunit _)
    let S' : Finset ℝ := S.image (fun t ↦ |t - x₀|)
    have hS'card : S'.card ≤ 2 * k₁ := Finset.card_image_le.trans hScard
    obtain ⟨r, hr_mem, hr_av⟩ :=
      exists_mem_Icc_forall_dist_ge (by norm_num : (1 / 2 : ℝ) < 3 / 4) S'
    have hz₀_cl : z₀ ∈ closure (Metric.ball (x₀ : ℂ) r) := by
      rw [closure_ball (x₀ : ℂ) (by linarith [hr_mem.1] : r ≠ 0), Metric.mem_closedBall,
        dist_eq_norm]
      have hsub : z₀ - (x₀ : ℂ) = (z₀.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [x₀]
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      linarith [hr_mem.1]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hR_diff.diffContOnCl (fun w hw ↦ ?_) hz₀_cl
    rw [frontier_ball (x₀ : ℂ) (by linarith [hr_mem.1] : r ≠ 0), Metric.mem_sphere,
      dist_eq_norm] at hw
    have hw_im : |w.im| ≤ M' := by
      have him_eq : (w - (x₀ : ℂ)).im = w.im := by simp
      calc |w.im| = |(w - (x₀ : ℂ)).im| := by rw [him_eq]
        _ ≤ ‖w - (x₀ : ℂ)‖ := Complex.abs_im_le_norm _
        _ = r := hw
        _ ≤ 3 / 4 := hr_mem.2
        _ ≤ 1 := by norm_num
        _ ≤ M' := le_max_right M 1
    refine hbound_of_avoid w hw_im fun n ↦ ?_
    have hdist_tri : abs (r - |a n - x₀|) ≤ ‖w - (a n : ℂ)‖ := by
      have h1 := abs_norm_sub_norm_le (w - (x₀ : ℂ)) (((a n - x₀ : ℝ) : ℂ))
      have heq : (w - (x₀ : ℂ)) - ((a n - x₀ : ℝ) : ℂ) = w - (a n : ℂ) := by push_cast; ring
      have hrn : ‖((a n - x₀ : ℝ) : ℂ)‖ = |a n - x₀| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rwa [hw, heq, hrn] at h1
    refine le_trans ?_ hdist_tri
    by_cases hmem : a n ∈ Icc (x₀ - 1) (x₀ + 1)
    · have hs : |a n - x₀| ∈ S' := Finset.mem_image.2 ⟨a n, hSmem n hmem, rfl⟩
      have hden : 8 * ((S'.card : ℝ) + 1) ≤ 8 * ((2 * k₁ : ℕ) + 1 : ℝ) := by
        have : (S'.card : ℝ) ≤ ((2 * k₁ : ℕ) : ℝ) := Nat.cast_le.2 hS'card
        linarith
      calc ε₀ = 1 / (8 * ((2 * k₁ : ℕ) + 1 : ℝ)) := rfl
        _ ≤ 1 / (8 * ((S'.card : ℝ) + 1)) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) hden
        _ = (3 / 4 - 1 / 2) / (2 * ((S'.card : ℝ) + 1)) := by
            have hne : (S'.card : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]; ring
        _ ≤ abs (r - |a n - x₀|) := hr_av _ hs
    · simp only [mem_Icc, not_and_or, not_le] at hmem
      have hgt1 : 1 < |a n - x₀| := by
        rcases hmem with hlt | hgt
        · exact (by linarith : (1 : ℝ) < -(a n - x₀)).trans_le (neg_le_abs _)
        · exact (by linarith : (1 : ℝ) < a n - x₀).trans_le (le_abs_self _)
      have hε_le : ε₀ ≤ 1 / 4 := hε₀_le
      have hr1 : r ≤ 3 / 4 := hr_mem.2
      calc ε₀ ≤ 1 / 4 := hε_le
        _ ≤ |a n - x₀| - r := by linarith
        _ = -(r - |a n - x₀|) := by ring
        _ ≤ abs (r - |a n - x₀|) := neg_le_abs _

private lemma continuous_const_of_cexp_eq_const {ψ : ℝ → ℂ} (hcont : Continuous ψ)
    (hexp : ∀ x : ℝ, Complex.exp (ψ x) = Complex.exp (ψ 0)) (x : ℝ) :
    ψ x = ψ 0 := by
  let g : ℝ → ℝ := fun t ↦ ((ψ t - ψ 0) / (2 * Real.pi * Complex.I)).re
  have hg_cont : Continuous g := by fun_prop
  have hg_int : ∀ t : ℝ, ∃ n : ℤ, g t = (n : ℝ) := by
    intro t
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp t)
    refine ⟨n, ?_⟩
    have hsub : ψ t - ψ 0 = (n : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hn
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    dsimp only [g]
    rw [hsub, mul_div_cancel_right₀ _ h2pi, Complex.intCast_re]
  have hg_loc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    obtain ⟨n₀, hn₀⟩ := hg_int t₀
    have hev : ∀ᶠ t in 𝓝 t₀, |g t - g t₀| < 1 / 2 := by
      have h1 : ContinuousAt (fun t : ℝ ↦ |g t - g t₀|) t₀ := by fun_prop
      have h2 := h1.tendsto
      rw [sub_self, abs_zero] at h2
      exact h2 (gt_mem_nhds (by norm_num))
    filter_upwards [hev] with t ht
    obtain ⟨n, hn⟩ := hg_int t
    have hdiff : |(n - n₀ : ℤ)| < 1 := by
      have h1 : ((|(n - n₀ : ℤ)| : ℤ) : ℝ) < (1 : ℝ) := by
        rw [Int.cast_abs, Int.cast_sub, ← hn, ← hn₀]
        linarith
      exact_mod_cast h1
    have hzero_int : n - n₀ = 0 := abs_lt.1 hdiff |> fun ⟨h1, h2⟩ ↦ by omega
    rw [hn, hn₀]
    exact congrArg Int.cast (sub_eq_zero.1 hzero_int)
  have hg_eq : g x = g 0 := hg_loc.apply_eq_of_isPreconnected isPreconnected_univ
    (Set.mem_univ x) (Set.mem_univ 0)
  have hg0 : g 0 = 0 := by simp [g]
  obtain ⟨n, hn⟩ := hg_int x
  have hn0 : (n : ℝ) = 0 := by rw [← hn, hg_eq, hg0]
  have hn_int : n = 0 := Int.cast_eq_zero.1 hn0
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp x)
  have hm_eq : m = n := by
    have hsub : ψ x - ψ 0 = (m : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hm
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hre : g x = (m : ℝ) := by
      dsimp only [g]
      rw [hsub, mul_div_cancel_right₀ _ h2pi, Complex.intCast_re]
    exact Int.cast_injective (hre.symm.trans hn)
  rw [hm, hm_eq, hn_int, Int.cast_zero, zero_mul, add_zero]

private lemma smallFreqExponent_real_bound_of_entireAP {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b)
    {G : ℂ → ℂ} (hG_ap : IsEntireAlmostPeriodic G)
    (hG_exp : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ z : ℂ, ‖G z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖))
    (hG_zeros : ∀ z : ℂ, G z = 0 ↔ ∃ n : ℤ, z = (a n : ℂ))
    (hG_ord : ∀ x : ℝ, analyticOrderAt G (x : ℂ) = (multisetCount a {x} : ℕ∞)) :
    ∃ B : ℝ, ∀ x : ℝ, ‖smallFreqExponent Γ b (x : ℂ)‖ ≤ B := by
  have hf_diff := differentiable_canonicalProduct ha hmono hzero
  have hf0 : canonicalProduct a 0 ≠ 0 :=
    canonicalProduct_ne_zero_of_not_mem ha hmono hzero fun n h ↦
      hzero n (Complex.ofReal_injective h.symm)
  have hzeros_Gf : ∀ z : ℂ, G z = 0 ↔ canonicalProduct a z = 0 := fun z ↦
    (hG_zeros z).trans (canonicalProduct_eq_zero_iff ha hmono hzero z).symm
  have hord_Gf : ∀ z : ℂ, G z = 0 →
      analyticOrderAt G z = analyticOrderAt (canonicalProduct a) z := by
    intro z hz
    obtain ⟨n, rfl⟩ := (hG_zeros z).1 hz
    rw [hG_ord (a n), canonicalProduct_analyticOrderAt ha hmono hzero (a n)]
  obtain ⟨K₁, K₂, hK₁, hG_eq⟩ := hadamard_order_one_quotient hG_ap.1 hG_exp hf_diff hf0
    hzeros_Gf hord_Gf (canonicalProduct_exists_circle_lower_bound ha hmono hzero)
  let F : ℂ → ℂ := canonicalEntireAP a Γ b
  have hF_ap : IsEntireAlmostPeriodic F := (theorem2_canonicalEntireAP hmono hzero hft).1
  have hF0 : F 0 ≠ 0 := by
    dsimp only [F]; rw [canonicalEntireAP_def]
    exact mul_ne_zero (Complex.exp_ne_zero _) hf0
  have hG0 : G 0 ≠ 0 := fun h0 ↦ hf0 ((hzeros_Gf 0).1 h0)
  let Q : ℂ → ℂ := fun z ↦ K₁⁻¹ * Complex.exp (-K₂ * z) * Complex.exp (smallFreqExponent Γ b z)
  let Q_inv : ℂ → ℂ := fun z ↦ K₁ * Complex.exp (K₂ * z) * Complex.exp (-smallFreqExponent Γ b z)
  have hQ_diff : Differentiable ℂ Q :=
    ((differentiable_id.const_mul (-K₂)).cexp.const_mul K₁⁻¹).mul
      (differentiable_smallFreqExponent hft).cexp
  have hQinv_diff : Differentiable ℂ Q_inv :=
    ((differentiable_id.const_mul K₂).cexp.const_mul K₁).mul
      (differentiable_smallFreqExponent hft).neg.cexp
  have hQ_G : ∀ z : ℂ, Q z * G z = F z := by
    intro z
    dsimp only [Q, F]
    rw [hG_eq z, canonicalEntireAP_def]
    calc K₁⁻¹ * Complex.exp (-K₂ * z) * Complex.exp (smallFreqExponent Γ b z) *
          (K₁ * Complex.exp (K₂ * z) * canonicalProduct a z)
        = (K₁⁻¹ * K₁) * (Complex.exp (-K₂ * z) * Complex.exp (K₂ * z)) *
            (Complex.exp (smallFreqExponent Γ b z) * canonicalProduct a z) := by ring
      _ = Complex.exp (smallFreqExponent Γ b z) * canonicalProduct a z := by
          rw [inv_mul_cancel₀ hK₁, ← Complex.exp_add, show -K₂ * z + K₂ * z = 0 by ring,
            Complex.exp_zero, one_mul, one_mul]
  have hQinv_F : ∀ z : ℂ, Q_inv z * F z = G z := by
    intro z
    dsimp only [Q_inv, F]
    rw [hG_eq z, canonicalEntireAP_def]
    calc K₁ * Complex.exp (K₂ * z) * Complex.exp (-smallFreqExponent Γ b z) *
          (Complex.exp (smallFreqExponent Γ b z) * canonicalProduct a z)
        = K₁ * Complex.exp (K₂ * z) *
            (Complex.exp (-smallFreqExponent Γ b z) * Complex.exp (smallFreqExponent Γ b z)) *
            canonicalProduct a z := by ring
      _ = K₁ * Complex.exp (K₂ * z) * canonicalProduct a z := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hQ_line1 : IsAlmostPeriodic
      (fun x : ℝ ↦ Q ((x : ℂ) + (1 : ℂ) * Complex.I)) := by
    obtain ⟨m₁, hm₁, hG_low1⟩ := levin_zero_avoidance_lower_bound hG_ap ⟨0, hG0⟩
      zero_lt_one zero_le_one
    have hG_bd1 : ∀ x : ℝ, m₁ ≤ ‖G ((x : ℂ) + (1 : ℂ) * Complex.I)‖ := by
      intro x
      refine hG_low1 _ (by simp) fun w hw ↦ ?_
      obtain ⟨n, rfl⟩ := (hG_zeros w).1 hw
      have him_eq : (((x : ℂ) + (1 : ℂ) * Complex.I) - (a n : ℂ)).im = 1 := by simp
      calc (1 : ℝ) = |(((x : ℂ) + (1 : ℂ) * Complex.I) - (a n : ℂ)).im| := by simp
        _ ≤ ‖((x : ℂ) + (1 : ℂ) * Complex.I) - (a n : ℂ)‖ := Complex.abs_im_le_norm _
    have hdiv_eq : (fun x : ℝ ↦ Q ((x : ℂ) + (1 : ℂ) * Complex.I)) =
        fun x : ℝ ↦ F ((x : ℂ) + (1 : ℂ) * Complex.I) / G ((x : ℂ) + (1 : ℂ) * Complex.I) := by
      ext x
      have hne : G ((x : ℂ) + (1 : ℂ) * Complex.I) ≠ 0 :=
        norm_pos_iff.1 (hm₁.trans_le (hG_bd1 x))
      exact eq_div_of_mul_eq hne (hQ_G _)
    rw [hdiv_eq]
    exact isBohrAlmostPeriodic_div (hF_ap.isBohrAlmostPeriodic_horizontal 1)
      (hG_ap.isBohrAlmostPeriodic_horizontal 1) hm₁ hG_bd1
  have hQ_ap : IsEntireAlmostPeriodic Q := by
    refine ⟨hQ_diff, isStripAlmostPeriodic_of_bounded_and_line hQ_diff.differentiableOn
      (fun α β _ _ _ ↦ ?_) (EReal.bot_lt_coe 1) (EReal.coe_lt_top 1) hQ_line1⟩
    let M : ℝ := max |α| |β|
    obtain ⟨B, hB0, hB⟩ := quotient_strip_bound ha hF_ap hG_ap ⟨0, hG0⟩
      (fun w hw ↦ (hG_zeros w).1 hw) hQ_diff hQ_G M
    refine ⟨B, hB0, fun x y hy ↦ hB _ ?_⟩
    have hy_abs : |y| ≤ M := by
      rw [abs_le]
      have h1 := abs_le.1 (le_max_left |α| |β|)
      have h2 := abs_le.1 (le_max_right |α| |β|)
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simpa using hy_abs
  have hQ_real_ap : IsAlmostPeriodic (fun x : ℝ ↦ Q (x : ℂ)) := by
    simpa using hQ_ap.isBohrAlmostPeriodic_horizontal 0
  have hQ_real_low : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, c ≤ ‖Q (x : ℂ)‖ := by
    obtain ⟨Binv, hBinv0, hBinv⟩ := quotient_strip_bound ha hG_ap hF_ap ⟨0, hF0⟩
      (fun w hw ↦ (theorem2_canonicalEntireAP hmono hzero hft).2.1 w |>.1 hw)
      hQinv_diff hQinv_F 0
    refine ⟨1 / (Binv + 1), by positivity, fun x ↦ ?_⟩
    have h1 : ‖Q (x : ℂ)‖ * ‖Q_inv (x : ℂ)‖ = 1 := by
      rw [← norm_mul]
      have hmul1 : Q (x : ℂ) * Q_inv (x : ℂ) = 1 := by
        dsimp only [Q, Q_inv]
        calc K₁⁻¹ * Complex.exp (-K₂ * (x : ℂ)) * Complex.exp (smallFreqExponent Γ b (x : ℂ)) *
              (K₁ * Complex.exp (K₂ * (x : ℂ)) * Complex.exp (-smallFreqExponent Γ b (x : ℂ)))
            = (K₁⁻¹ * K₁) * (Complex.exp (-K₂ * (x : ℂ)) * Complex.exp (K₂ * (x : ℂ))) *
                (Complex.exp (smallFreqExponent Γ b (x : ℂ)) *
                  Complex.exp (-smallFreqExponent Γ b (x : ℂ))) := by ring
          _ = 1 := by
              rw [inv_mul_cancel₀ hK₁, ← Complex.exp_add,
                show -K₂ * (x : ℂ) + K₂ * (x : ℂ) = 0 by ring, Complex.exp_zero,
                ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one, mul_one]
      rw [hmul1, norm_one]
    have h2 : ‖Q_inv (x : ℂ)‖ ≤ Binv + 1 := by
      have := hBinv (x : ℂ) (by simp)
      linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (Q (x : ℂ)), norm_nonneg (Q_inv (x : ℂ))]
  obtain ⟨ω, h, hh_ap, hQ_exp⟩ := bohr_exp_representation hQ_real_ap hQ_real_low
  let ψ : ℝ → ℂ := fun x ↦
    smallFreqExponent Γ b (x : ℂ) - K₂ * (x : ℂ) - Complex.I * (ω : ℂ) * (x : ℂ) - h x
  have hψ_cont : Continuous ψ := by
    have hg_cont := (differentiable_smallFreqExponent hft).continuous.comp Complex.continuous_ofReal
    exact ((hg_cont.sub (by fun_prop)).sub (by fun_prop)).sub hh_ap.1
  have hexp_ψ : ∀ x : ℝ, Complex.exp (ψ x) = Complex.exp (ψ 0) := by
    have hval : ∀ x : ℝ, Complex.exp (ψ x) = K₁ := by
      intro x
      have h1 : Q (x : ℂ) * (K₁ * Complex.exp (K₂ * (x : ℂ))) =
          Complex.exp (smallFreqExponent Γ b (x : ℂ)) := by
        dsimp only [Q]
        calc K₁⁻¹ * Complex.exp (-K₂ * (x : ℂ)) * Complex.exp (smallFreqExponent Γ b (x : ℂ)) *
              (K₁ * Complex.exp (K₂ * (x : ℂ)))
            = (K₁⁻¹ * K₁) * (Complex.exp (-K₂ * (x : ℂ)) * Complex.exp (K₂ * (x : ℂ))) *
                Complex.exp (smallFreqExponent Γ b (x : ℂ)) := by ring
          _ = Complex.exp (smallFreqExponent Γ b (x : ℂ)) := by
              rw [inv_mul_cancel₀ hK₁, ← Complex.exp_add,
                show -K₂ * (x : ℂ) + K₂ * (x : ℂ) = 0 by ring, Complex.exp_zero,
                one_mul, one_mul]
      rw [hQ_exp x] at h1
      dsimp only [ψ]
      have hdecomp : smallFreqExponent Γ b (x : ℂ) - K₂ * (x : ℂ) -
          Complex.I * (ω : ℂ) * (x : ℂ) - h x =
          smallFreqExponent Γ b (x : ℂ) +
            (-(h x + Complex.I * (ω : ℂ) * (x : ℂ)) + (-K₂ * (x : ℂ))) := by ring
      rw [hdecomp, Complex.exp_add, ← h1]
      have hexp_split :
          Complex.exp (-(h x + Complex.I * (ω : ℂ) * (x : ℂ)) + -K₂ * (x : ℂ)) =
            Complex.exp (-(h x + Complex.I * (ω : ℂ) * (x : ℂ))) *
              Complex.exp (-K₂ * (x : ℂ)) := Complex.exp_add _ _
      rw [hexp_split]
      calc Complex.exp (h x + Complex.I * (ω : ℂ) * (x : ℂ)) *
            (K₁ * Complex.exp (K₂ * (x : ℂ))) *
            (Complex.exp (-(h x + Complex.I * (ω : ℂ) * (x : ℂ))) *
              Complex.exp (-K₂ * (x : ℂ)))
          = K₁ * (Complex.exp (h x + Complex.I * (ω : ℂ) * (x : ℂ)) *
              Complex.exp (-(h x + Complex.I * (ω : ℂ) * (x : ℂ)))) *
              (Complex.exp (K₂ * (x : ℂ)) * Complex.exp (-K₂ * (x : ℂ))) := by ring
        _ = K₁ := by
            rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
              ← Complex.exp_add, show K₂ * (x : ℂ) + -K₂ * (x : ℂ) = 0 by ring,
              Complex.exp_zero, mul_one, mul_one]
    intro x
    rw [hval x, hval 0]
  have hψ_const : ∀ x : ℝ, ψ x = ψ 0 := continuous_const_of_cexp_eq_const hψ_cont hexp_ψ
  obtain ⟨L_h, _, hrel_h⟩ := isRelativelyDense_real_iff_Ioo.1 (hh_ap.2 1 zero_lt_one)
  have hcomp_h : IsCompact (h '' Icc (0 : ℝ) L_h) :=
    (isCompact_Icc (a := (0 : ℝ)) (b := L_h)).image hh_ap.1
  obtain ⟨Mh₀, hMh₀⟩ := hcomp_h.isBounded.subset_closedBall (0 : ℂ)
  let Mh : ℝ := max Mh₀ 0 + 1
  have hh_bd : ∀ x : ℝ, ‖h x‖ ≤ Mh := by
    intro x
    obtain ⟨τ, hτ, hle⟩ := hrel_h (-x)
    have hxτ : x + τ ∈ Icc (0 : ℝ) L_h := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have h1 : ‖h (x + τ)‖ ≤ Mh₀ := by
      simpa [mem_closedBall, dist_zero_right] using hMh₀ ⟨x + τ, hxτ, rfl⟩
    calc ‖h x‖ = ‖h (x + τ) - (h (x + τ) - h x)‖ := by ring_nf
      _ ≤ ‖h (x + τ)‖ + ‖h (x + τ) - h x‖ := norm_sub_le _ _
      _ ≤ Mh := add_le_add (h1.trans (le_max_left Mh₀ 0)) (by rw [← dist_eq_norm]; exact hle x)
  let α : ℂ := K₂ + Complex.I * (ω : ℂ)
  have hα_zero : α = 0 := by
    by_contra hne
    have hα_pos : 0 < ‖α‖ := norm_pos_iff.2 hne
    obtain ⟨K_η, _, hsublin⟩ := smallFreqExponent_real_sublinear hft (half_pos hα_pos)
    let C₀ : ℝ := K_η + Mh + ‖ψ 0‖
    have hC₀ : 0 ≤ C₀ := by
      have : 0 ≤ Mh := by dsimp [Mh]; linarith [le_max_right Mh₀ 0]
      positivity
    let x : ℝ := (2 * C₀ + 1) / ‖α‖
    have hx_pos : 0 < x := by positivity
    have hlin_id : α * (x : ℂ) = smallFreqExponent Γ b (x : ℂ) - (h x + ψ 0) := by
      have h1 := hψ_const x
      dsimp only [ψ, α] at h1 ⊢
      linear_combination -h1
    have h1 : ‖α‖ * x ≤ C₀ + (‖α‖ / 2) * x := by
      calc ‖α‖ * x = ‖α‖ * |x| := by rw [abs_of_pos hx_pos]
        _ = ‖α * (x : ℂ)‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ = ‖smallFreqExponent Γ b (x : ℂ) - (h x + ψ 0)‖ := by rw [hlin_id]
        _ ≤ ‖smallFreqExponent Γ b (x : ℂ)‖ + ‖h x + ψ 0‖ := norm_sub_le _ _
        _ ≤ (K_η + (‖α‖ / 2) * |x|) + (‖h x‖ + ‖ψ 0‖) :=
            add_le_add (hsublin x) (norm_add_le _ _)
        _ ≤ C₀ + (‖α‖ / 2) * x := by
            rw [abs_of_pos hx_pos]
            dsimp only [C₀]
            linarith [hh_bd x]
    have h2 : ‖α‖ * x = 2 * C₀ + 1 := mul_div_cancel₀ _ hα_pos.ne'
    linarith
  refine ⟨Mh + ‖ψ 0‖, fun x ↦ ?_⟩
  have h1 := hψ_const x
  have hg_eq : smallFreqExponent Γ b (x : ℂ) = h x + ψ 0 := by
    have hsub : smallFreqExponent Γ b (x : ℂ) - α * (x : ℂ) - h x = ψ 0 := by
      dsimp only [ψ, α] at h1 ⊢
      linear_combination h1
    rw [hα_zero, zero_mul, sub_zero] at hsub
    linear_combination hsub
  rw [hg_eq]
  calc ‖h x + ψ 0‖ ≤ ‖h x‖ + ‖ψ 0‖ := norm_add_le _ _
    _ ≤ Mh + ‖ψ 0‖ := by linarith [hh_bd x]

/-! ### Section 5: Main Theorems -/

public section

/-- If `a : ℤ → ℝ` (`0 ∉ A`) is monotone with pure-point tempered distributional Fourier transform
`∑_{γ ∈ Γ} b_γ δ_γ` and `smallFreqExponent Γ b` is uniformly bounded on `ℝ`, then the canonical
product `canonicalProduct a` is an entire almost periodic function of exponential type whose zeros
are precisely `{a_n : n ∈ ℤ}` with exact analytic vanishing multiplicities `multisetCount a {x}`. -/
theorem theorem3_canonicalProduct_isEntireAP {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b)
    (hg : ∃ B : ℝ, ∀ x : ℝ, ‖smallFreqExponent Γ b (x : ℂ)‖ ≤ B) :
    IsEntireAlmostPeriodic (canonicalProduct a) ∧
      (∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        ∀ z : ℂ, ‖canonicalProduct a z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖)) ∧
      (∀ z : ℂ, canonicalProduct a z = 0 ↔ ∃ n : ℤ, z = (a n : ℂ)) ∧
      (∀ x : ℝ, analyticOrderAt (canonicalProduct a) (x : ℂ) = (multisetCount a {x} : ℕ∞)) := by
  obtain ⟨B, hB⟩ := hg
  have ha : IsAlmostPeriodicMultiset a := favorov2019_lemma1 hft
  have hf_diff : Differentiable ℂ (canonicalProduct a) :=
    differentiable_canonicalProduct ha hmono hzero
  refine ⟨⟨hf_diff, isStripAlmostPeriodic_of_bounded_and_line hf_diff.differentiableOn
      (fun α β _ _ _ ↦
        canonicalProduct_substrip_bound_of_real_bound hmono hzero hft hB α β)
      (EReal.bot_lt_coe 1) (EReal.coe_lt_top 1)
      (canonicalProduct_line_one_isBohrAlmostPeriodic_of_real_bound ha hmono hzero hft hB)⟩,
    canonicalProduct_exponential_type ha hmono hzero,
    canonicalProduct_eq_zero_iff ha hmono hzero,
    canonicalProduct_analyticOrderAt ha hmono hzero⟩

/-- **Spectral criterion for zero sets of entire almost periodic functions of exponential type**:
for any multiset `a : ℤ → ℝ` (`0 ∉ A`) whose counting measure `μ_A` has pure-point tempered
distributional Fourier transform `∑_{γ ∈ Γ} b_γ δ_γ`, `A` is the zero set (with exact analytic
multiplicities) of some entire almost periodic function of exponential type if and only if
`smallFreqExponent Γ b` is uniformly bounded on `ℝ`. -/
theorem theorem3_entireAP_exp_type_iff {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b) :
    (∃ G : ℂ → ℂ, IsEntireAlmostPeriodic G ∧
        (∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ z : ℂ, ‖G z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖)) ∧
        (∀ z : ℂ, G z = 0 ↔ ∃ n : ℤ, z = (a n : ℂ)) ∧
        (∀ x : ℝ, analyticOrderAt G (x : ℂ) = (multisetCount a {x} : ℕ∞))) ↔
      (∃ B : ℝ, ∀ x : ℝ, ‖smallFreqExponent Γ b (x : ℂ)‖ ≤ B) := by
  have ha : IsAlmostPeriodicMultiset a := favorov2019_lemma1 hft
  obtain ⟨π, hmono⟩ := ha.exists_perm_monotone
  have hzero' : ∀ n : ℤ, (a ∘ π) n ≠ 0 := fun n ↦ hzero (π n)
  have hft' : IsPurePointTemperedFourier (a ∘ π) Γ b :=
    (isPurePointTemperedFourier_comp_perm π).2 hft
  constructor
  · rintro ⟨G, hG_ap, hG_exp, hG_zeros, hG_ord⟩
    refine smallFreqExponent_real_bound_of_entireAP (favorov2019_lemma1 hft') hmono hzero' hft'
      hG_ap hG_exp (fun z ↦ ?_) (fun x ↦ ?_)
    · rw [hG_zeros]; exact ⟨fun ⟨n, hn⟩ ↦ ⟨π.symm n, by simp [hn]⟩, fun ⟨n, hn⟩ ↦ ⟨π n, hn⟩⟩
    · rw [hG_ord, multisetCount_comp_perm]
  · intro hg
    obtain ⟨hGap, hGexp, hGz, hGord⟩ :=
      theorem3_canonicalProduct_isEntireAP hmono hzero' hft' hg
    refine ⟨canonicalProduct (a ∘ π), hGap, hGexp, fun z ↦ ?_, fun x ↦ ?_⟩
    · rw [hGz]; exact ⟨fun ⟨n, hn⟩ ↦ ⟨π n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨π.symm n, by simp [hn]⟩⟩
    · rw [hGord, multisetCount_comp_perm]

/-- If `∑_{γ ∈ Γ ∩ (0, 1)} ‖b γ‖ / γ < ∞` for a monotone multiset `a : ℤ → ℝ` (`0 ∉ A`) with
pure-point tempered distributional Fourier transform `∑_{γ ∈ Γ} b_γ δ_γ`, then the canonical
product `canonicalProduct a` is an entire almost periodic function of exponential type with zero
set `{a_n : n ∈ ℤ}` and exact analytic vanishing multiplicities `multisetCount a {x}`. -/
theorem corollary2_canonicalProduct_isEntireAP {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b)
    (hsum : Summable fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ↦ ‖b γ.1‖ / γ.1) :
    IsEntireAlmostPeriodic (canonicalProduct a) ∧
      (∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        ∀ z : ℂ, ‖canonicalProduct a z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖)) ∧
      (∀ z : ℂ, canonicalProduct a z = 0 ↔ ∃ n : ℤ, z = (a n : ℂ)) ∧
      (∀ x : ℝ, analyticOrderAt (canonicalProduct a) (x : ℂ) = (multisetCount a {x} : ℕ∞)) := by
  refine theorem3_canonicalProduct_isEntireAP hmono hzero hft
    ⟨2 * ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖b γ.1‖ / γ.1, fun x ↦ ?_⟩
  have hterm : ∀ γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1},
      ‖b γ.1 * ((Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ)) - 1) / (γ.1 : ℂ))‖ ≤
        2 * (‖b γ.1‖ / γ.1) := by
    intro γ
    have hγpos : 0 < γ.1 := γ.2.2.1
    have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ))‖ = 1 := by
      have heq : 2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ) =
          ((2 * Real.pi * γ.1 * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    have hsub : ‖Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ)) - 1‖ ≤ 2 := by
      calc ‖Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ)) - 1‖
          ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ))‖ + ‖(1 : ℂ)‖ :=
            norm_sub_le _ _
        _ = 2 := by rw [hexp1, norm_one]; norm_num
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hγpos.le]
    calc ‖b γ.1‖ * (‖Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ)) - 1‖ / γ.1)
        ≤ ‖b γ.1‖ * (2 / γ.1) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub hγpos.le) (norm_nonneg _)
      _ = 2 * (‖b γ.1‖ / γ.1) := by ring
  have hs : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ↦
      b γ.1 * ((Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ)) - 1) / (γ.1 : ℂ))) :=
    Summable.of_norm_bounded (hsum.mul_left 2) hterm
  rw [smallFreqExponent_def]
  calc ‖∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, _‖
      ≤ ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖_‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, 2 * (‖b γ.1‖ / γ.1) :=
        hs.norm.tsum_mono (hsum.mul_left 2) hterm
    _ = 2 * ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖b γ.1‖ / γ.1 := tsum_mul_left

/-- **Sufficient summability criterion for almost periodic zero sets**: if
`∑_{γ ∈ Γ ∩ (0, 1)} ‖b γ‖ / γ < ∞` for a multiset `a : ℤ → ℝ` (`0 ∉ A`) with pure-point
tempered distributional Fourier transform `∑_{γ ∈ Γ} b_γ δ_γ`, then `A` is the zero set (with
exact analytic multiplicities) of an entire almost periodic function of exponential type. -/
theorem corollary2_entireAP_exp_type_of_summable {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b)
    (hsum : Summable fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ↦ ‖b γ.1‖ / γ.1) :
    ∃ G : ℂ → ℂ, IsEntireAlmostPeriodic G ∧
      (∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ z : ℂ, ‖G z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖)) ∧
      (∀ z : ℂ, G z = 0 ↔ ∃ n : ℤ, z = (a n : ℂ)) ∧
      (∀ x : ℝ, analyticOrderAt G (x : ℂ) = (multisetCount a {x} : ℕ∞)) := by
  have ha : IsAlmostPeriodicMultiset a := favorov2019_lemma1 hft
  obtain ⟨π, hmono⟩ := ha.exists_perm_monotone
  have hzero' : ∀ n : ℤ, (a ∘ π) n ≠ 0 := fun n ↦ hzero (π n)
  have hft' : IsPurePointTemperedFourier (a ∘ π) Γ b :=
    (isPurePointTemperedFourier_comp_perm π).2 hft
  obtain ⟨hGap, hGexp, hGz, hGord⟩ :=
    corollary2_canonicalProduct_isEntireAP hmono hzero' hft' hsum
  refine ⟨canonicalProduct (a ∘ π), hGap, hGexp, ?_, ?_⟩
  · intro z
    rw [hGz]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨π n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨π.symm n, by simp [hn]⟩⟩
  · intro x
    rw [hGord, multisetCount_comp_perm]

end

end Papers.arxiv_2308_07585
