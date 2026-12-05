module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Xue Peng, Renming Song, Yuan
   Tan, "The asymptotic behavior of rarely visited edges of the simple random walk",
   arXiv:2310.16657 (v2), https://arxiv.org/abs/2310.16657. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2310_16657.ExcursionDecomposition

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.Bounds
/-!
# Moments of Rarely Visited Edge Subsets

This module establishes the exact excursion decomposition, independent block factorization,
reindexed convolution bounds, and asymptotic moment estimates (`Lemma 3.1`) for the number
`α⁺_k(n)` and `α_k(n)` of `k`-element subsets of rarely visited edges of a one-dimensional simple
symmetric random walk when `k ~ a log n`, formalizing Section 3.1 of
Ze-Chun Hu, Xue Peng, Renming Song, and Yuan Tan, *The asymptotic behavior of rarely visited edges
of the simple random walk* (`arXiv:2310.16657v2`).

## Main declarations

- `Papers.arxiv_2310_16657.lemma_main_pos`: asymptotic two-sided moment bounds
  `(1 / 2) * ((1 / 2 - ε) * log n) ^ k < 𝔼[α⁺_k(n)] < (1 / 2) * ((1 / 2 + ε) * log n) ^ k`
  when `k(n) / (a * log n) → 1`.
- `Papers.arxiv_2310_16657.lemma_main`: asymptotic two-sided moment bounds
  `((1 / 2 - ε) * log n) ^ k < 𝔼[α_k(n)] < ((1 / 2 + ε) * log n) ^ k` when
  `k(n) / (a * log n) → 1`.

## Source correspondence

`Rarely-visited-edges_2026-1-19.tex` (`arXiv:2310.16657v2`):
- Section 3.1, Lemma 3.1 (lines 421–428 and 513–648): `lemma_main_pos` and `lemma_main`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2310_16657

/-! ### Square-root kernel bounds and harmonic sum asymptotics -/

section AnalyticBounds

private lemma inv_sqrt_le_two_sub_prev {j : ℕ} (hj : 1 ≤ j) :
    1 / Real.sqrt (j : ℝ) ≤ 2 * (Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ)) := by
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqpos : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr hjpos
  have hdiff : (Real.sqrt (j : ℝ) + Real.sqrt ((j - 1 : ℕ) : ℝ)) *
      (Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ)) = 1 := by
    rw [← sq_sub_sq, Real.sq_sqrt hjpos.le, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub hj]; ring
  have hle := Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le j 1))
  rw [div_le_iff₀ hsqpos]; nlinarith

private lemma two_succ_sub_le_inv_sqrt {j : ℕ} (hj : 1 ≤ j) :
    2 * (Real.sqrt ((j + 1 : ℕ) : ℝ) - Real.sqrt (j : ℝ)) ≤ 1 / Real.sqrt (j : ℝ) := by
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqpos : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr hjpos
  have hdiff : (Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ)) *
      (Real.sqrt ((j + 1 : ℕ) : ℝ) - Real.sqrt (j : ℝ)) = 1 := by
    rw [← sq_sub_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hjpos.le, Nat.cast_add,
      Nat.cast_one]; ring
  have hle : Real.sqrt (j : ℝ) ≤ Real.sqrt ((j + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ j))
  rw [le_div_iff₀ hsqpos]; nlinarith

private lemma sum_Icc_inv_sqrt_le (h : ℕ) :
    ∑ j ∈ Finset.Icc 1 h, 1 / Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt (h : ℝ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos h)]
    have hstep := inv_sqrt_le_two_sub_prev (Nat.succ_pos h)
    rw [show h.succ - 1 = h by omega] at hstep
    linarith

private lemma sum_Icc_inv_sqrt_ge {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    2 * (Real.sqrt ((b + 1 : ℕ) : ℝ) - Real.sqrt (a : ℝ)) ≤
      ∑ j ∈ Finset.Icc a b, 1 / Real.sqrt (j : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
    exact two_succ_sub_le_inv_sqrt ha
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega)]
    have h1 := ih (by omega)
    have h2 := two_succ_sub_le_inv_sqrt (by omega : 1 ≤ a + d + 1)
    linarith

private lemma sum_inv_sqrt_mul_sub_le_four (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 (m - 1), 1 / Real.sqrt ((j : ℝ) * (m - j : ℝ)) ≤ 4 := by
  by_cases hm2 : m ≤ 1
  · rw [Finset.Icc_eq_empty (by omega)]; simp
  push Not at hm2
  set h := m / 2
  have hpart : Finset.Icc 1 (m - 1) = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (m - 1) := by
    ext j; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (m - 1)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by simp only [mem_Icc] at hx1 hx2; omega
  rw [hpart, Finset.sum_union hdisj]
  have hhalf_pos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  have hfirst : ∑ j ∈ Finset.Icc 1 h, 1 / Real.sqrt ((j : ℝ) * (m - j : ℝ)) ≤ 2 := by
    have hterm : ∀ j ∈ Finset.Icc 1 h,
        1 / Real.sqrt ((j : ℝ) * (m - j : ℝ)) ≤
          (1 / Real.sqrt ((m : ℝ) / 2)) * (1 / Real.sqrt (j : ℝ)) := by
      intro j hj
      rcases mem_Icc.mp hj with ⟨hj1, hjh⟩
      have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmj : (m : ℝ) / 2 ≤ (m : ℝ) - (j : ℝ) := by
        have : 2 * (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ m)
        linarith
      have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmj hjpos.le)
      rw [Real.sqrt_mul hjpos.le, mul_comm (Real.sqrt (j : ℝ))] at hsq
      exact (one_div_le_one_div_of_le
        (mul_pos (Real.sqrt_pos.mpr hhalf_pos) (Real.sqrt_pos.mpr hjpos)) hsq).trans_eq
        (one_div_mul_one_div _ _).symm
    calc ∑ j ∈ Finset.Icc 1 h, 1 / Real.sqrt ((j : ℝ) * (m - j : ℝ))
      _ ≤ ∑ j ∈ Finset.Icc 1 h, (1 / Real.sqrt ((m : ℝ) / 2)) * (1 / Real.sqrt (j : ℝ)) :=
        sum_le_sum hterm
      _ = (1 / Real.sqrt ((m : ℝ) / 2)) * ∑ j ∈ Finset.Icc 1 h, 1 / Real.sqrt (j : ℝ) := by
        rw [← Finset.mul_sum]
      _ ≤ (1 / Real.sqrt ((m : ℝ) / 2)) * (2 * Real.sqrt (h : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_le h) (by positivity)
      _ ≤ (1 / Real.sqrt ((m : ℝ) / 2)) * (2 * Real.sqrt ((m : ℝ) / 2)) := by
        gcongr; have : 2 * (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * h ≤ m)
        linarith
      _ = 2 := by have hne := (Real.sqrt_pos.mpr hhalf_pos).ne'; field_simp [hne]
  have hsecond : ∑ j ∈ Finset.Icc (h + 1) (m - 1), 1 / Real.sqrt ((j : ℝ) * (m - j : ℝ)) ≤ 2 := by
    have hbij : ∑ j ∈ Finset.Icc (h + 1) (m - 1), 1 / Real.sqrt ((j : ℝ) * (m - j : ℝ)) =
        ∑ i ∈ Finset.Icc 1 (m - 1 - h), 1 / Real.sqrt ((i : ℝ) * (m - i : ℝ)) := by
      refine sum_bij (fun j _ ↦ m - j)
        (fun j hj ↦ by rcases mem_Icc.mp hj with ⟨_, _⟩; exact mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ h1 _ h2 heq ↦ by
          have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).2; omega)
        (fun i hi ↦ by
          rcases mem_Icc.mp hi with ⟨_, _⟩
          exact ⟨m - i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun j hj ↦ by
          have hjm : j ≤ m := by have := (mem_Icc.mp hj).2; omega
          rw [Nat.cast_sub hjm]; congr 2; ring)
    rw [hbij]
    exact (sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
      fun _ _ _ ↦ by positivity).trans hfirst
  linarith

private lemma exists_upper_of_tendsto_nhds {f : ℕ → ℝ} {L : ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds L)) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℕ, f t ≤ B := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hf.eventually (Iio_mem_nhds (lt_add_one L)))
  let B₀ : ℝ := (Finset.range (N + 1)).sup' nonempty_range_add_one f
  refine ⟨max (max L 0) B₀ + 1, by positivity, fun t ↦ ?_⟩
  by_cases ht : t ≤ N
  · have hle : f t ≤ B₀ := Finset.le_sup' f (mem_range.mpr (by omega))
    linarith [le_max_right (max L 0) B₀]
  · have hlt := hN t (by omega)
    linarith [le_max_left L 0, le_max_left (max L 0) B₀]

private lemma exists_prob_D1_D2_sum_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] :
    ∃ C : ℝ, 0 < C ∧ ∀ n r : ℕ, 1 ≤ r → r < n →
      ∑ j ∈ Finset.Iic (n - 1 - r),
        P.real (eventD1 S j) * P.real (eventD2 S 0 (n - j - r)) ≤ C := by
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_upper_of_tendsto_nhds
    (tendsto_sqrt_mul_prob_eventD1 (P := P) (S := S))
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_upper_of_tendsto_nhds
    (tendsto_sqrt_mul_prob_eventD2_zero (P := P) (S := S))
  refine ⟨1 + 4 * B₁ * B₂, by positivity, fun n r hr hrn ↦ ?_⟩
  set m := n - r
  have hm1 : 1 ≤ m := by omega
  have hpart : Finset.Iic (n - 1 - r) = insert 0 (Finset.Icc 1 (m - 1)) := by
    ext j; simp only [mem_Iic, mem_insert, mem_Icc]; omega
  rw [hpart, Finset.sum_insert (by simp)]
  have hp1 : P.real (eventD1 S 0) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hp2 : P.real (eventD2 S 0 (n - 0 - r)) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have h0 : P.real (eventD1 S 0) * P.real (eventD2 S 0 (n - 0 - r)) ≤ 1 :=
    (mul_le_mul hp1 hp2 measureReal_nonneg zero_le_one).trans_eq (mul_one 1)
  have hrest : ∑ j ∈ Finset.Icc 1 (m - 1),
      P.real (eventD1 S j) * P.real (eventD2 S 0 (n - j - r)) ≤ 4 * B₁ * B₂ := by
    have hterm : ∀ j ∈ Finset.Icc 1 (m - 1),
        P.real (eventD1 S j) * P.real (eventD2 S 0 (n - j - r)) ≤
          (B₁ * B₂) * (1 / Real.sqrt ((j : ℝ) * (m - j : ℝ))) := by
      intro j hj
      rcases mem_Icc.mp hj with ⟨hj1, hjm⟩
      have hjpos : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hmjpos : 0 < Real.sqrt ((m - j : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hb1 : P.real (eventD1 S j) ≤ B₁ / Real.sqrt (j : ℝ) := by
        rw [le_div_iff₀ hjpos, mul_comm]; exact hB₁ j
      have hb2 : P.real (eventD2 S 0 (n - j - r)) ≤ B₂ / Real.sqrt ((m - j : ℕ) : ℝ) := by
        rw [show n - j - r = m - j by omega, le_div_iff₀ hmjpos, mul_comm]; exact hB₂ (m - j)
      calc P.real (eventD1 S j) * P.real (eventD2 S 0 (n - j - r))
        _ ≤ (B₁ / Real.sqrt (j : ℝ)) * (B₂ / Real.sqrt ((m - j : ℕ) : ℝ)) :=
          mul_le_mul hb1 hb2 measureReal_nonneg (by positivity)
        _ = (B₁ * B₂) * (1 / Real.sqrt ((j : ℝ) * (m - j : ℝ))) := by
          rw [Nat.cast_sub (by omega : j ≤ m), Real.sqrt_mul (Nat.cast_nonneg j)]; ring
    calc ∑ j ∈ Finset.Icc 1 (m - 1), P.real (eventD1 S j) * P.real (eventD2 S 0 (n - j - r))
      _ ≤ ∑ j ∈ Finset.Icc 1 (m - 1), (B₁ * B₂) * (1 / Real.sqrt ((j : ℝ) * (m - j : ℝ))) :=
        sum_le_sum hterm
      _ = (B₁ * B₂) * ∑ j ∈ Finset.Icc 1 (m - 1), 1 / Real.sqrt ((j : ℝ) * (m - j : ℝ)) := by
        rw [← Finset.mul_sum]
      _ ≤ (B₁ * B₂) * 4 :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_mul_sub_le_four m) (by positivity)
      _ = 4 * B₁ * B₂ := by ring
  linarith

private lemma exists_prob_D1_D2_sum_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ r ∈ Finset.Icc 1 (n / 3),
      C' ≤ ∑ j ∈ Finset.Iic (n / 3), P.real (eventD1 S j) * P.real (eventD2 S 0 (n - j - r)) := by
  set c₁ := Real.sqrt (2 / Real.pi) / 2
  set c₂ := (1 / Real.sqrt (2 * Real.pi)) / 2
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_sqrt_mul_prob_eventD1 (P := P) (S := S)).eventually (Ioi_mem_nhds
      (show c₁ < Real.sqrt (2 / Real.pi) by
        dsimp only [c₁]
        have : 0 < Real.sqrt (2 / Real.pi) := by positivity
        linarith)))
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_sqrt_mul_prob_eventD2_zero (P := P) (S := S)).eventually (Ioi_mem_nhds
      (show c₂ < 1 / Real.sqrt (2 * Real.pi) by
        dsimp only [c₂]
        have : 0 < 1 / Real.sqrt (2 * Real.pi) := by positivity
        linarith)))
  let J₁ := max J₀ 1
  let M₁ := max M₀ 1
  refine ⟨c₁ * c₂ / 2, by positivity, 3 * M₁ + 16 * J₁ + 3, fun n hn r hr ↦ ?_⟩
  have hle_sum : ∑ j ∈ Finset.Icc J₁ (n / 3),
      P.real (eventD1 S j) * P.real (eventD2 S 0 (n - j - r)) ≤
      ∑ j ∈ Finset.Iic (n / 3), P.real (eventD1 S j) * P.real (eventD2 S 0 (n - j - r)) :=
    sum_le_sum_of_subset_of_nonneg Finset.Icc_subset_Iic_self
      fun _ _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg
  have hr2 := (mem_Icc.mp hr).2
  have hn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hterm : ∀ j ∈ Finset.Icc J₁ (n / 3),
      (c₁ * c₂ / Real.sqrt (n : ℝ)) * (1 / Real.sqrt (j : ℝ)) ≤
        P.real (eventD1 S j) * P.real (eventD2 S 0 (n - j - r)) := by
    intro j hj
    rcases mem_Icc.mp hj with ⟨hjJ, hjn3⟩
    have hjpos : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hd1 : c₁ / Real.sqrt (j : ℝ) ≤ P.real (eventD1 S j) := by
      rw [div_le_iff₀ hjpos, mul_comm]; exact le_of_lt (hJ₀ j (le_trans (le_max_left J₀ 1) hjJ))
    have hmpos : 0 < Real.sqrt ((n - j - r : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hd2 : c₂ / Real.sqrt (n : ℝ) ≤ P.real (eventD2 S 0 (n - j - r)) := by
      calc c₂ / Real.sqrt (n : ℝ) ≤ c₂ / Real.sqrt ((n - j - r : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left hc₂.le hmpos (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega)))
        _ ≤ P.real (eventD2 S 0 (n - j - r)) := by
          rw [div_le_iff₀ hmpos, mul_comm]; exact le_of_lt (hM₀ (n - j - r) (by omega))
    calc (c₁ * c₂ / Real.sqrt (n : ℝ)) * (1 / Real.sqrt (j : ℝ))
      _ = (c₁ / Real.sqrt (j : ℝ)) * (c₂ / Real.sqrt (n : ℝ)) := by ring
      _ ≤ P.real (eventD1 S j) * P.real (eventD2 S 0 (n - j - r)) :=
        mul_le_mul hd1 hd2 (by positivity) measureReal_nonneg
  have hsum_ge : Real.sqrt (n : ℝ) / 2 ≤ ∑ j ∈ Finset.Icc J₁ (n / 3), 1 / Real.sqrt (j : ℝ) := by
    have h1 := sum_Icc_inv_sqrt_ge (le_max_right J₀ 1) (by omega : J₁ ≤ n / 3)
    have hsq1 : Real.sqrt (n : ℝ) / 2 ≤ Real.sqrt ((n / 3 + 1 : ℕ) : ℝ) := by
      have hcast1 : (n : ℝ) ≤ 4 * ((n / 3 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ 4 * (n / 3 + 1))
      calc Real.sqrt (n : ℝ) / 2 = Real.sqrt ((n : ℝ) / 4) := by
            rw [Real.sqrt_div (Nat.cast_nonneg n), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt ((n / 3 + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hsq2 : Real.sqrt (J₁ : ℝ) ≤ Real.sqrt (n : ℝ) / 4 := by
      have hcast2 : 16 * (J₁ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : 16 * J₁ ≤ n)
      calc Real.sqrt (J₁ : ℝ) ≤ Real.sqrt ((n : ℝ) / 16) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt (n : ℝ) / 4 := by
          rw [Real.sqrt_div (Nat.cast_nonneg n), show (16 : ℝ) = 4 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    linarith
  calc c₁ * c₂ / 2
    _ = (c₁ * c₂ / Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) / 2) := by
      have hne := hn_pos.ne'; field_simp [hne]
    _ ≤ (c₁ * c₂ / Real.sqrt (n : ℝ)) * ∑ j ∈ Finset.Icc J₁ (n / 3), 1 / Real.sqrt (j : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    _ = ∑ j ∈ Finset.Icc J₁ (n / 3), (c₁ * c₂ / Real.sqrt (n : ℝ)) * (1 / Real.sqrt (j : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.Icc J₁ (n / 3), P.real (eventD1 S j) * P.real (eventD2 S 0 (n - j - r)) :=
      sum_le_sum hterm
    _ ≤ _ := hle_sum

private lemma tendsto_sum_div_log_of_tendsto_mul {f : ℕ → ℝ}
    (hf : Filter.Tendsto (fun y : ℕ ↦ (y : ℝ) * f y) Filter.atTop (nhds (1 / 2))) :
    Filter.Tendsto (fun m : ℕ ↦ (∑ y ∈ Finset.Icc 1 m, f y) / Real.log m)
      Filter.atTop (nhds (1 / 2)) := by
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  set δ := min (ε / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  obtain ⟨Y₀, hY₀⟩ := hf δ hδ
  let Y₁ := max Y₀ 1
  have h1Y₁ : 1 ≤ Y₁ := le_max_right Y₀ 1
  let S₀ : ℝ := ∑ y ∈ Finset.Icc 1 (Y₁ - 1), f y
  let H₀ : ℝ := ∑ y ∈ Finset.Icc 1 (Y₁ - 1), (1 / (y : ℝ))
  have hlog_tendsto : Filter.Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (hlog_tendsto.eventually
    (Filter.eventually_gt_atTop ((|S₀| + (1 / 2 + δ) + (1 / 2 - δ) * H₀ + 1) / (ε / 2))))
  refine ⟨max (max Y₁ 2) M₁, fun m hm ↦ ?_⟩
  have hmY : Y₁ ≤ m := le_trans (le_trans (le_max_left Y₁ 2) (le_max_left _ M₁)) hm
  have hm2 : 2 ≤ m := le_trans (le_trans (le_max_right Y₁ 2) (le_max_left _ M₁)) hm
  have hmM : M₁ ≤ m := le_trans (le_max_right _ M₁) hm
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < m))
  have hpart : Finset.Icc 1 m = Finset.Icc 1 (Y₁ - 1) ∪ Finset.Icc Y₁ m := by
    ext y; simp only [mem_Icc, mem_union]; have := h1Y₁; have := hmY; omega
  have hdisj : Disjoint (Finset.Icc 1 (Y₁ - 1)) (Finset.Icc Y₁ m) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [mem_Icc] at hx1 hx2; have := h1Y₁; have := hmY; omega
  have hharm_eq : (harmonic m : ℝ) = ∑ y ∈ Finset.Icc 1 m, (1 / (y : ℝ)) := by
    simp [harmonic_eq_sum_Icc, one_div]
  have hup_tail : ∑ y ∈ Finset.Icc Y₁ m, f y ≤ (1 / 2 + δ) * (1 + Real.log (m : ℝ)) := by
    have h1 : ∑ y ∈ Finset.Icc Y₁ m, f y ≤ ∑ y ∈ Finset.Icc Y₁ m, (1 / 2 + δ) * (1 / (y : ℝ)) := by
      refine sum_le_sum fun y hy ↦ ?_
      have hy1 : 1 ≤ y := le_trans h1Y₁ (mem_Icc.mp hy).1
      have hyY : Y₀ ≤ y := le_trans (le_max_left Y₀ 1) (mem_Icc.mp hy).1
      have hypos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
      have habs := abs_lt.mp (hY₀ y hyY)
      rw [mul_one_div, le_div_iff₀ hypos, mul_comm]; linarith [habs.2]
    have h2 : ∑ y ∈ Finset.Icc Y₁ m, (1 / (y : ℝ)) ≤ (harmonic m : ℝ) := by
      rw [hharm_eq]
      exact sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left h1Y₁)
        fun _ _ _ ↦ by positivity
    rw [← Finset.mul_sum] at h1
    have h3 : (harmonic m : ℝ) ≤ 1 + Real.log (m : ℝ) := harmonic_le_one_add_log m
    have hpos_coef : 0 ≤ 1 / 2 + δ := by linarith
    nlinarith
  have hlow_tail : (1 / 2 - δ) * (Real.log (m : ℝ) - H₀) ≤ ∑ y ∈ Finset.Icc Y₁ m, f y := by
    have h1 : ∑ y ∈ Finset.Icc Y₁ m, (1 / 2 - δ) * (1 / (y : ℝ)) ≤ ∑ y ∈ Finset.Icc Y₁ m, f y := by
      refine sum_le_sum fun y hy ↦ ?_
      have hy1 : 1 ≤ y := le_trans h1Y₁ (mem_Icc.mp hy).1
      have hyY : Y₀ ≤ y := le_trans (le_max_left Y₀ 1) (mem_Icc.mp hy).1
      have hypos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
      have habs := abs_lt.mp (hY₀ y hyY)
      rw [mul_one_div, div_le_iff₀ hypos, mul_comm]; linarith [habs.1]
    have h2 : (harmonic m : ℝ) - H₀ ≤ ∑ y ∈ Finset.Icc Y₁ m, (1 / (y : ℝ)) := by
      have hhs := hharm_eq; rw [hpart, Finset.sum_union hdisj] at hhs; dsimp [H₀]; linarith
    have h3 : Real.log (m : ℝ) ≤ (harmonic m : ℝ) :=
      (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < m))
        (by exact_mod_cast Nat.le_succ m)).trans (log_add_one_le_harmonic m)
    rw [← Finset.mul_sum] at h1
    have hpos_coef : 0 ≤ 1 / 2 - δ := by have : δ ≤ 1 / 4 := min_le_right _ _; linarith
    nlinarith
  have hsum_split : ∑ y ∈ Finset.Icc 1 m, f y = S₀ + ∑ y ∈ Finset.Icc Y₁ m, f y := by
    rw [hpart, Finset.sum_union hdisj]
  have hdiv_err : |S₀| + (1 / 2 + δ) + (1 / 2 - δ) * H₀ + 1 < (ε / 2) * Real.log (m : ℝ) := by
    have hbig := hM₁ m hmM
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 2)] at hbig; linarith
  rw [Real.dist_eq, abs_lt, hsum_split]
  have hδ_le : δ ≤ ε / 2 := min_le_left _ _
  have hδ_log : δ * Real.log (m : ℝ) ≤ (ε / 2) * Real.log (m : ℝ) :=
    mul_le_mul_of_nonneg_right hδ_le hlog_pos.le
  have hup_exp : (1 / 2 + δ) * (1 + Real.log (m : ℝ)) =
      (1 / 2 + δ) + (1 / 2) * Real.log (m : ℝ) + δ * Real.log (m : ℝ) := by ring
  have hlow_exp : (1 / 2 - δ) * (Real.log (m : ℝ) - H₀) =
      (1 / 2) * Real.log (m : ℝ) - δ * Real.log (m : ℝ) - (1 / 2 - δ) * H₀ := by ring
  have hε_sub : (-ε + 1 / 2) * Real.log (m : ℝ) =
      (1 / 2) * Real.log (m : ℝ) - ε * Real.log (m : ℝ) := by ring
  have hε_add : (ε + 1 / 2) * Real.log (m : ℝ) =
      (1 / 2) * Real.log (m : ℝ) + ε * Real.log (m : ℝ) := by ring
  have hH₀ : 0 ≤ H₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hδ_12 : 0 ≤ 1 / 2 - δ := by have : δ ≤ 1 / 4 := min_le_right _ _; linarith
  have hH₀_mul : 0 ≤ (1 / 2 - δ) * H₀ := mul_nonneg hδ_12 hH₀
  have hS₀_abs := abs_le.mp (le_refl |S₀|)
  refine ⟨?_, ?_⟩
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hlog_pos]; linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hlog_pos]; linarith

private lemma eventually_mul_log_le_nat {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, c * Real.log (n : ℝ) ≤ (n : ℝ) := by
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  simp only [Function.comp_def, pow_one, one_mul, add_zero] at h1
  filter_upwards [h1.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / c)),
    Filter.eventually_ge_atTop 2] with n hn1 hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_lt_iff₀ hnpos, one_div_mul_eq_div, lt_div_iff₀ hc] at hn1; linarith

private lemma tendsto_log_sub_one_div_log :
    Filter.Tendsto (fun n : ℕ ↦ Real.log ((n - 1 : ℕ) : ℝ) / Real.log (n : ℝ))
      Filter.atTop (nhds 1) := by
  have hsub : Filter.Tendsto (fun n : ℕ ↦ Real.log (1 - 1 / (n : ℝ))) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h0
  have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 + Real.log (1 - 1 / (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add
      (hsub.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_pos : 0 < 1 - 1 / (n : ℝ) := by
    rw [sub_pos, div_lt_one hnpos]; exact Nat.one_lt_cast.mpr (by omega : 1 < n)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    show (n : ℝ) - 1 = (n : ℝ) * (1 - 1 / (n : ℝ)) by field_simp [hnpos.ne'],
    Real.log_mul hnpos.ne' hsub_pos.ne']
  have hlog_ne := (Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < n))).ne'
  field_simp [hlog_ne]

private lemma tendsto_log_div_three_mul_div_log {a : ℝ} (ha : 0 < a) {k : ℕ → ℕ}
    (hk : Filter.Tendsto (fun n : ℕ ↦ (k n : ℝ) / (a * Real.log n)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log ((n / (3 * k n) : ℕ) : ℝ) / Real.log (n : ℝ))
      Filter.atTop (nhds 1) := by
  have hk_ev : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ k n ∧ (k n : ℝ) ≤ 2 * a * Real.log (n : ℝ) := by
    filter_upwards [hk.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hk.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)), Filter.eventually_ge_atTop 2,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_gt_atTop (2 / a))] with n hn1 hn2 _ hlog
    dsimp [Function.comp_def] at hlog
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_trans (by positivity) hlog
    have halog_pos : 0 < a * Real.log (n : ℝ) := mul_pos ha hlog_pos
    rw [lt_div_iff₀ halog_pos] at hn1; rw [div_lt_iff₀ halog_pos] at hn2
    have h2a : 2 < a * Real.log (n : ℝ) := by rw [div_lt_iff₀ ha] at hlog; linarith
    exact ⟨by exact_mod_cast le_of_lt (by linarith : (1 : ℝ) < (k n : ℝ)), by linarith⟩
  have hloglog : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h0
    exact h0.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlow : Filter.Tendsto
      (fun n : ℕ ↦ 1 - (Real.log (12 * a) + Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ))
      Filter.atTop (nhds 1) := by
    have hconst := (tendsto_const_nhds (x := Real.log (12 * a))).div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [add_div] using tendsto_const_nhds.sub (hconst.add hloglog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hk_ev, eventually_mul_log_le_nat (by positivity : 0 < 12 * a),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_ge_atTop (2 : ℝ)), Filter.eventually_ge_atTop 2] with
      n ⟨hk1, hk2⟩ hnbig hlog2 hn
    dsimp [Function.comp_def] at hlog2
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hden_pos : 0 < 12 * a * Real.log (n : ℝ) := by positivity
    have hk_pos : (0 : ℝ) < 3 * (k n : ℝ) := by exact_mod_cast (by omega : 0 < 3 * k n)
    have hfloor_ge : (n : ℝ) / (3 * (k n : ℝ)) - 1 < ((n / (3 * k n) : ℕ) : ℝ) := by
      have hdiv_mod := Nat.div_add_mod n (3 * k n)
      have hmod_lt := Nat.mod_lt n (by omega : 0 < 3 * k n)
      have hnat : n < 3 * k n * (n / (3 * k n) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      have hlt : (n : ℝ) < (3 * (k n : ℝ)) * (((n / (3 * k n) : ℕ) : ℝ) + 1) := by
        exact_mod_cast hnat
      rw [div_sub_one hk_pos.ne', div_lt_iff₀ hk_pos]; linarith
    have hle_div := div_le_div_of_nonneg_left (Nat.cast_nonneg n) hk_pos (by linarith :
      3 * (k n : ℝ) ≤ 6 * a * Real.log (n : ℝ))
    have hge_12 : (n : ℝ) / (12 * a * Real.log (n : ℝ)) ≤ ((n / (3 * k n) : ℕ) : ℝ) := by
      have h1 : 1 ≤ (n : ℝ) / (12 * a * Real.log (n : ℝ)) := (one_le_div hden_pos).mpr hnbig
      have h2 : (n : ℝ) / (6 * a * Real.log (n : ℝ)) =
          2 * ((n : ℝ) / (12 * a * Real.log (n : ℝ))) := by field_simp [hden_pos.ne']; ring
      linarith
    have hlog_le := Real.log_le_log (div_pos (by linarith) hden_pos) hge_12
    rw [Real.log_div (by linarith) hden_pos.ne',
      Real.log_mul (by positivity) hlog_pos.ne'] at hlog_le
    rw [le_div_iff₀ hlog_pos]
    have hlog_ne := hlog_pos.ne'
    calc (1 - (Real.log (12 * a) + Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ)) *
          Real.log (n : ℝ)
      _ = Real.log (n : ℝ) - (Real.log (12 * a) + Real.log (Real.log (n : ℝ))) := by
        field_simp [hlog_ne]
      _ ≤ Real.log ((n / (3 * k n) : ℕ) : ℝ) := hlog_le
  · filter_upwards [hk_ev, eventually_mul_log_le_nat (by positivity : 0 < 6 * a),
      Filter.eventually_ge_atTop 2] with n ⟨hk1, hk2⟩ hbig hn
    have hlog_pos := Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < n))
    have hle : ((n / (3 * k n) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n (3 * k n)
    have hpos : (0 : ℝ) < ((n / (3 * k n) : ℕ) : ℝ) := by
      have h3k : 3 * k n ≤ n := by exact_mod_cast (by linarith : 3 * (k n : ℝ) ≤ (n : ℝ))
      have : 1 ≤ n / (3 * k n) := Nat.div_pos h3k (by omega)
      exact_mod_cast (by omega : 0 < n / (3 * k n))
    exact (div_le_one hlog_pos).mpr (Real.log_le_log hpos hle)

end AnalyticBounds

/-! ### Main asymptotic moment theorems (Lemma 3.1) -/

section MainTheorems

/-- Asymptotic two-sided moment bounds for the number `α⁺_k(n)` of `k`-element subsets of
positive-half-axis rarely visited edges when `k(n) ~ a log n` (Lemma 3.1, equations `(3.9)`,
`(3.13)`, and `(3.14)` of `arXiv:2310.16657v2`). -/
theorem lemma_main_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    {a : ℝ} (ha : 0 < a) {k : ℕ → ℕ}
    (hk : Filter.Tendsto (fun n : ℕ ↦ (k n : ℝ) / (a * Real.log n)) Filter.atTop (nhds 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (1 / 2) * ((1 / 2 - ε) * Real.log n) ^ k n <
        ∫ ω, (posRarelyVisitedEdgeSubsets S (k n) n ω : ℝ) ∂P ∧
      ∫ ω, (posRarelyVisitedEdgeSubsets S (k n) n ω : ℝ) ∂P <
        (1 / 2) * ((1 / 2 + ε) * Real.log n) ^ k n := by
  obtain ⟨C, hC0, hC⟩ := exists_prob_D1_D2_sum_upper (P := P) (S := S)
  obtain ⟨C', hC'0, N₀, hC'⟩ := exists_prob_D1_D2_sum_lower (P := P) (S := S)
  have hbase_tendsto := tendsto_sum_div_log_of_tendsto_mul
    (tendsto_mul_prob_eventC2 (P := P) (S := S))
  have hup_ratio : Filter.Tendsto
      (fun n : ℕ ↦ (∑ y ∈ Finset.Icc 1 (n - 1), P.real (eventC2 S y)) / Real.log n)
      Filter.atTop (nhds (1 / 2)) := by
    have hsub1 : Filter.Tendsto (fun n : ℕ ↦ n - 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
    have hprod := (hbase_tendsto.comp hsub1).mul tendsto_log_sub_one_div_log
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hne := (Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < n - 1))).ne'
    dsimp [Function.comp_def]; field_simp [hne]
  have hk_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (a / 2) * Real.log (n : ℝ) ≤ (k n : ℝ) ∧ (k n : ℝ) ≤ 2 * a * Real.log (n : ℝ) := by
    filter_upwards [hk.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hk.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)), Filter.eventually_ge_atTop 2] with
      n hn1 hn2 hn
    have halog_pos := mul_pos ha (Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < n)))
    rw [lt_div_iff₀ halog_pos] at hn1; rw [div_lt_iff₀ halog_pos] at hn2
    exact ⟨by linarith, by linarith⟩
  have hM_tendsto : Filter.Tendsto (fun n : ℕ ↦ n / (3 * k n)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [hk_ev, eventually_mul_log_le_nat (by positivity : 0 < 6 * a * ((b : ℝ) + 1)),
      Filter.eventually_ge_atTop 2] with n ⟨hk1, hk2⟩ hbig hn
    have hlog_pos := Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < n))
    have hk_pos : 1 ≤ k n := Nat.succ_le_of_lt (Nat.cast_pos.mp
      (lt_of_lt_of_le (mul_pos (by positivity) hlog_pos) hk1))
    have hb0 : (0 : ℝ) ≤ (b : ℝ) + 1 := by positivity
    have hnat : 3 * k n * (b + 1) ≤ n := by exact_mod_cast (by nlinarith :
      (3 * (k n : ℝ)) * ((b : ℝ) + 1) ≤ (n : ℝ))
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hlow_ratio : Filter.Tendsto
      (fun n : ℕ ↦ (∑ y ∈ Finset.Icc 1 (n / (3 * k n)), P.real (eventC2 S y)) / Real.log n)
      Filter.atTop (nhds (1 / 2)) := by
    have hprod := (hbase_tendsto.comp hM_tendsto).mul (tendsto_log_div_three_mul_div_log ha hk)
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hM_tendsto.eventually (Filter.eventually_ge_atTop 2)] with n hM2
    have hne := (Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < n / (3 * k n)))).ne'
    dsimp [Function.comp_def]; field_simp [hne]
  have hlog_inf : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hup_ev : ∀ᶠ n : ℕ in Filter.atTop,
      ∫ ω, (posRarelyVisitedEdgeSubsets S (k n) n ω : ℝ) ∂P <
        (1 / 2) * ((1 / 2 + ε) * Real.log n) ^ k n := by
    filter_upwards [hup_ratio.eventually (Iio_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 / 2 + ε / 2)),
      hk_ev, eventually_mul_log_le_nat (by positivity : 0 < 2 * a),
      hlog_inf.eventually (Filter.eventually_gt_atTop (2 * C / (1 / 2 + ε))),
      hlog_inf.eventually (Filter.eventually_gt_atTop (4 / a + 1)),
      Filter.eventually_ge_atTop 3] with n hsum_lt ⟨_, hk2⟩ h2a hlogC hloga hn
    have h4a_pos : 0 < 4 / a := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hk_ge2 : 2 ≤ k n := by
      have : 4 / a < Real.log (n : ℝ) := by linarith
      rw [div_lt_iff₀ ha] at this; exact_mod_cast le_of_lt (by linarith : (2 : ℝ) < (k n : ℝ))
    have hk_le_n : k n ≤ n := by exact_mod_cast le_trans hk2 h2a
    have hsum_le : ∑ y ∈ Finset.Icc 1 (n - 1), P.real (eventC2 S y) ≤
        (1 / 2 + ε) * Real.log (n : ℝ) := by rw [div_lt_iff₀ hlog_pos] at hsum_lt; nlinarith
    have hpow_le := pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ measureReal_nonneg) hsum_le (k n - 1)
    have hC_lt : C < (1 / 2) * ((1 / 2 + ε) * Real.log (n : ℝ)) := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 1 / 2 + ε)] at hlogC; linarith
    have hpow_pos : 0 < ((1 / 2 + ε) * Real.log (n : ℝ)) ^ (k n - 1) := by positivity
    calc ∫ ω, (posRarelyVisitedEdgeSubsets S (k n) n ω : ℝ) ∂P
      _ ≤ C * (∑ y ∈ Finset.Icc 1 (n - 1), P.real (eventC2 S y)) ^ (k n - 1) :=
        integral_posRarelyVisitedEdgeSubsets_le hk_ge2 hk_le_n hC0.le fun r hr ↦
          hC n r (mem_Icc.mp hr).1 (by have := (mem_Icc.mp hr).2; omega)
      _ ≤ C * ((1 / 2 + ε) * Real.log (n : ℝ)) ^ (k n - 1) :=
        mul_le_mul_of_nonneg_left hpow_le hC0.le
      _ < ((1 / 2) * ((1 / 2 + ε) * Real.log (n : ℝ))) *
            ((1 / 2 + ε) * Real.log (n : ℝ)) ^ (k n - 1) :=
        mul_lt_mul_of_pos_right hC_lt hpow_pos
      _ = (1 / 2) * ((1 / 2 + ε) * Real.log (n : ℝ)) ^ k n := by
        conv_rhs => rw [← show (k n - 1) + 1 = k n by omega, pow_succ']
        ring
  set r := (1 / 2 - ε / 2) / (1 / 2 - ε)
  have hr_gt1 : 1 < r := by rw [one_lt_div (by linarith : (0 : ℝ) < 1 / 2 - ε)]; linarith
  set δ := r - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hr_gt1
  set c := a / 6
  have hc_pos : 0 < c := by positivity
  have hlow_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 2) * ((1 / 2 - ε) * Real.log n) ^ k n <
        ∫ ω, (posRarelyVisitedEdgeSubsets S (k n) n ω : ℝ) ∂P := by
    filter_upwards [hlow_ratio.eventually (Ioi_mem_nhds (by linarith : 1 / 2 - ε / 2 < 1 / 2)),
      hk_ev, Filter.eventually_ge_atTop (max N₀ 3),
      hlog_inf.eventually (Filter.eventually_gt_atTop (12 / a + 1)),
      hlog_inf.eventually (Filter.eventually_gt_atTop
        ((1 / 2 - ε) / (2 * C' * (c * δ) ^ 2) + 1))] with
      n hsum_gt ⟨hk1, _⟩ hnN hloga hlog_big
    have h12a_pos : 0 < 12 / a := by positivity
    have hnN₀ : N₀ ≤ n := le_trans (le_max_left N₀ 3) hnN
    have hn3 : 3 ≤ n := le_trans (le_max_right N₀ 3) hnN
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hk_ge2 : 2 ≤ k n := by
      have : 12 / a < Real.log (n : ℝ) := by linarith
      rw [div_lt_iff₀ ha] at this; exact_mod_cast le_of_lt (by linarith : (2 : ℝ) < (k n : ℝ))
    have hMk : (k n - 1) * (n / (3 * k n)) ≤ n / 3 := by
      have hmul_le : 3 * (k n * (n / (3 * k n))) ≤ n := by
        rw [← Nat.mul_assoc]; exact Nat.mul_div_le n (3 * k n)
      have h1 := Nat.mul_le_mul_right (n / (3 * k n)) (Nat.sub_le (k n) 1); omega
    have hsum_ge : (1 / 2 - ε / 2) * Real.log (n : ℝ) ≤
        ∑ y ∈ Finset.Icc 1 (n / (3 * k n)), P.real (eventC2 S y) := by
      rw [lt_div_iff₀ hlog_pos] at hsum_gt; exact le_of_lt hsum_gt
    have hbase_pos : 0 < (1 / 2 - ε / 2) * Real.log (n : ℝ) := by
      have : 0 < 1 / 2 - ε / 2 := by linarith
      positivity
    have hpow_ge := pow_le_pow_left₀ hbase_pos.le hsum_ge (k n - 1)
    set m := k n - 1; set m₁ := m / 2; set m₂ := m - m₁
    have hm_ge : c * Real.log (n : ℝ) ≤ (m₁ : ℝ) ∧ c * Real.log (n : ℝ) ≤ (m₂ : ℝ) := by
      have hm_cast : (m : ℝ) = (k n : ℝ) - 1 := by simp [m, Nat.cast_sub (by omega : 1 ≤ k n)]
      have h12 : 12 / a < Real.log (n : ℝ) := by linarith
      rw [div_lt_iff₀ ha] at h12
      have hm₁_ge : (m : ℝ) ≤ 2 * (m₁ : ℝ) + 1 := by exact_mod_cast (by omega : m ≤ 2 * m₁ + 1)
      have hm₂_ge : (m : ℝ) ≤ 2 * (m₂ : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * m₂)
      dsimp only [c]; exact ⟨by linarith, by linarith⟩
    have hr_pow_ge : (c * δ) ^ 2 * (Real.log (n : ℝ)) ^ 2 ≤ r ^ m := by
      have hr1 : (c * δ) * Real.log (n : ℝ) ≤ r ^ m₁ := by
        calc (c * δ) * Real.log (n : ℝ) ≤ 1 + (m₁ : ℝ) * δ := by nlinarith [hm_ge.1]
          _ ≤ (1 + δ) ^ m₁ := one_add_mul_le_pow (by linarith) m₁
          _ = r ^ m₁ := by simp [δ]
      have hr2 : (c * δ) * Real.log (n : ℝ) ≤ r ^ m₂ := by
        calc (c * δ) * Real.log (n : ℝ) ≤ 1 + (m₂ : ℝ) * δ := by nlinarith [hm_ge.2]
          _ ≤ (1 + δ) ^ m₂ := one_add_mul_le_pow (by linarith) m₂
          _ = r ^ m₂ := by simp [δ]
      calc (c * δ) ^ 2 * (Real.log (n : ℝ)) ^ 2 =
            ((c * δ) * Real.log (n : ℝ)) * ((c * δ) * Real.log (n : ℝ)) := by ring
        _ ≤ r ^ m₁ * r ^ m₂ := mul_le_mul hr1 hr2 (by positivity) (by positivity)
        _ = r ^ m := by rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self m 2)]
    have hcoef_gt : 1 / 2 < (C' * r ^ m) / ((1 / 2 - ε) * Real.log (n : ℝ)) := by
      have hden_pos : 0 < (1 / 2 - ε) * Real.log (n : ℝ) := by
        have : 0 < 1 / 2 - ε := by linarith
        positivity
      rw [lt_div_iff₀ hden_pos]
      have hbig : (1 / 2 - ε) / (2 * C' * (c * δ) ^ 2) < Real.log (n : ℝ) := by linarith
      rw [div_lt_iff₀ (by positivity)] at hbig; nlinarith
    have hlow_pos : 0 < ((1 / 2 - ε) * Real.log (n : ℝ)) ^ k n := by
      have : 0 < 1 / 2 - ε := by linarith
      positivity
    have hfactor : C' * ((1 / 2 - ε / 2) * Real.log (n : ℝ)) ^ m =
        ((C' * r ^ m) / ((1 / 2 - ε) * Real.log (n : ℝ))) *
          ((1 / 2 - ε) * Real.log (n : ℝ)) ^ k n := by
      have hne : (1 / 2 - ε : ℝ) ≠ 0 := by linarith
      have hX : ((1 / 2 - ε) * Real.log (n : ℝ)) ≠ 0 := mul_ne_zero hne hlog_pos.ne'
      have h1 : (1 / 2 - ε / 2) * Real.log (n : ℝ) = r * ((1 / 2 - ε) * Real.log (n : ℝ)) := by
        dsimp [r]; rw [← mul_assoc, div_mul_cancel₀ _ hne]
      calc C' * ((1 / 2 - ε / 2) * Real.log (n : ℝ)) ^ m
        _ = C' * (r * ((1 / 2 - ε) * Real.log (n : ℝ))) ^ m := by rw [h1]
        _ = (C' * r ^ m) * ((1 / 2 - ε) * Real.log (n : ℝ)) ^ m := by rw [mul_pow]; ring
        _ = ((C' * r ^ m) / ((1 / 2 - ε) * Real.log (n : ℝ))) *
              (((1 / 2 - ε) * Real.log (n : ℝ)) ^ m * ((1 / 2 - ε) * Real.log (n : ℝ))) := by
          rw [div_mul_eq_mul_div, eq_div_iff hX]; ring
        _ = ((C' * r ^ m) / ((1 / 2 - ε) * Real.log (n : ℝ))) *
              ((1 / 2 - ε) * Real.log (n : ℝ)) ^ k n := by
          rw [← pow_succ, show m + 1 = k n by omega]
    calc (1 / 2) * ((1 / 2 - ε) * Real.log (n : ℝ)) ^ k n
      _ < ((C' * r ^ m) / ((1 / 2 - ε) * Real.log (n : ℝ))) *
            ((1 / 2 - ε) * Real.log (n : ℝ)) ^ k n := mul_lt_mul_of_pos_right hcoef_gt hlow_pos
      _ = C' * ((1 / 2 - ε / 2) * Real.log (n : ℝ)) ^ (k n - 1) := hfactor.symm
      _ ≤ C' * (∑ y ∈ Finset.Icc 1 (n / (3 * k n)), P.real (eventC2 S y)) ^ (k n - 1) :=
        mul_le_mul_of_nonneg_left hpow_ge hC'0.le
      _ ≤ ∫ ω, (posRarelyVisitedEdgeSubsets S (k n) n ω : ℝ) ∂P :=
        integral_posRarelyVisitedEdgeSubsets_ge hk_ge2 (by omega) hMk (hC' n hnN₀)
  exact Filter.eventually_atTop.mp (hlow_ev.and hup_ev)

/-- Asymptotic two-sided moment bounds for the total number `α_k(n)` of `k`-element subsets of
rarely visited edges when `k(n) ~ a log n` (Lemma 3.1, `\label{lem: main lem}` of
`arXiv:2310.16657v2`). -/
theorem lemma_main {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    {a : ℝ} (ha : 0 < a) {k : ℕ → ℕ}
    (hk : Filter.Tendsto (fun n : ℕ ↦ (k n : ℝ) / (a * Real.log n)) Filter.atTop (nhds 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ((1 / 2 - ε) * Real.log n) ^ k n <
        ∫ ω, (rarelyVisitedEdgeSubsets S (k n) n ω : ℝ) ∂P ∧
      ∫ ω, (rarelyVisitedEdgeSubsets S (k n) n ω : ℝ) ∂P <
        ((1 / 2 + ε) * Real.log n) ^ k n := by
  obtain ⟨n₁, hn₁⟩ := lemma_main_pos (P := P) (S := S) ha hk hε0 hε1
  have hk_ge1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ k n := by
    filter_upwards [hk.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_gt_atTop (2 / a)), Filter.eventually_ge_atTop 2] with n hn1 hl hn
    dsimp [Function.comp_def] at hl
    have hlog_pos := Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < n))
    rw [lt_div_iff₀ (mul_pos ha hlog_pos)] at hn1; rw [div_lt_iff₀ ha] at hl
    exact_mod_cast le_of_lt (by linarith : (1 : ℝ) < (k n : ℝ))
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp hk_ge1
  have hmeas := IsSimpleSymmRandomWalkAt.measurable_step (P := P) (S := S) (x := 0)
  refine ⟨max n₁ n₂, fun n hn ↦ ?_⟩
  have hpos_bounds := hn₁ n (le_trans (le_max_left n₁ n₂) hn)
  have hk1 : 1 ≤ k n := hn₂ n (le_trans (le_max_right n₁ n₂) hn)
  have hae : (fun ω ↦ (rarelyVisitedEdgeSubsets S (k n) n ω : ℝ)) =ᶠ[ae P]
      fun ω ↦ (posRarelyVisitedEdgeSubsets S (k n) n ω : ℝ) +
        (negRarelyVisitedEdgeSubsets S (k n) n ω : ℝ) := by
    filter_upwards [ae_unit_steps (P := P) (S := S) (x := 0)] with ω hω
    exact_mod_cast rarelyVisitedEdgeSubsets_eq_pos_add_neg hω hk1 n
  have hint_eq : ∫ ω, (rarelyVisitedEdgeSubsets S (k n) n ω : ℝ) ∂P =
      2 * ∫ ω, (posRarelyVisitedEdgeSubsets S (k n) n ω : ℝ) ∂P := by
    rw [integral_congr_ae hae,
      integral_add (integrable_posRarelyVisitedEdgeSubsets hmeas (k n) n)
        (integrable_negRarelyVisitedEdgeSubsets hmeas (k n) n),
      integral_negRarelyVisitedEdgeSubsets_eq_pos]; ring
  rw [hint_eq]
  exact ⟨by linarith [hpos_bounds.1], by linarith [hpos_bounds.2]⟩

end MainTheorems

end Papers.arxiv_2310_16657
