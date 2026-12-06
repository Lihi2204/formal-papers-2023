/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Lalin, Anwesh Ray, "On the
   distribution of eigenvalues in families of Cayley graphs", arXiv:2303.11822v2,
   https://arxiv.org/abs/2303.11822, DOI: https://doi.org/10.1007/s40879-024-00763-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11822.LatticeGeometry

import PaperLib.NumberTheory.ArithmeticFunction.DivisorTotientBound
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Bad-Slice Cardinality Bounds and Geometric Interval Correspondence

This module formalizes Lemmas 4.1, 4.2, and 4.4 of `main.tex`:
polynomial-constant bounds for individual bad spectral slices `S''(n, k, m)`, divisor/totient
and power-saving upper bounds for the union `S''(n, k)`, and the equivalence between
`τ_m(a) ∈ I` and `P(a, σ, m, n) ∈ Ω_{n₁}'(I)` on `S'(n, k, m)` (together with its positive
refinement `Ω_{n₁}'^+(I)` on `S'^+(n, k, m)`).

## Main declarations

* `badSliceConstPoly`, `badSliceConstPoly_eval_pos`, `card_sliceBad_lt`: polynomial-constant
  bound `#S''(n, k, m) < (2 * k ^ 2 + 2) * n ^ k / n₁`.
* `card_allSlicesBad_lt_sum_totient_lt_card_divisors`, `card_allSlicesBad_le_rpow`,
  `choose_sub_one_div_two_ge`, `card_allSlicesBad_div_card_allSlices_le_rpow`: Pillai/totient
  and `O_{k, ε}(n ^ (k + ε))` / `O_{k, ε}(n ^ (-1 + ε))` bounds for `#S''(n, k)`.
* `geomPoint_mem_omegaDistinctSet_and_interval_iff`: interval correspondence for `P(a, σ, m, n)`
  on `S'(n, k, m)`.
* `geomPoint_mem_omegaPosDistinctSet_and_interval_iff`: positive-coordinate interval
  correspondence on `S'^+(n, k, m)`.

## Source correspondence

Corresponds to `main.tex` Section 4:
* Lemma 4.1 (`main.tex:372-376`): `card_sliceBad_lt`, `badSliceConstPoly`.
* Lemma 4.2 (`main.tex:389-395`): `card_allSlicesBad_lt_sum_totient_lt_card_divisors`,
  `card_allSlicesBad_le_rpow`, `card_allSlicesBad_div_card_allSlices_le_rpow`.
* Lemma 4.4 (`main.tex:415-421`): `geomPoint_mem_omegaDistinctSet_and_interval_iff` (generalized by
  dropping the redundant `m < n` restriction and allowing arbitrary `I : Set ℝ`).

## Formalization Notes

None.
-/

public section

open Finset Function
open scoped BigOperators Polynomial

namespace Papers.arxiv_2303_11822

/-! ### 1. Bad-Slice Cardinality Bounds (Lemmas 4.1 and 4.2) -/

section BadSliceBounds

/-- Polynomial `C(k) = 2 * k ^ 2 + 2` bounding bad-slice cardinalities. -/
@[expose, nolint defsWithUnderscore] noncomputable def badSliceConstPoly : ℝ[X] :=
  Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2

/-- `badSliceConstPoly.eval (k : ℝ)` is strictly positive for all `k : ℕ`. -/
theorem badSliceConstPoly_eval_pos (k : ℕ) : 0 < badSliceConstPoly.eval (k : ℝ) := by
  simp only [badSliceConstPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  positivity

private noncomputable def badSlicePair (n₁ r : ℕ) (a : Fin (r + 1) → ℕ) :
    Fin (r + 1) × Fin (r + 1) := by
  classical
  exact if h : ∃ q : Fin (r + 1) × Fin (r + 1), q.1 < q.2 ∧
      ((a q.1 : ZMod n₁) = (a q.2 : ZMod n₁) ∨ (a q.1 : ZMod n₁) = -(a q.2 : ZMod n₁)) then
    Classical.choose h
  else (0, 0)

private lemma badSlicePair_spec {n m r : ℕ} (hm0 : m ≠ 0) {a : Fin (r + 1) → ℕ}
    (ha : a ∈ sliceBad n (r + 1) m) :
    let n₁ := n / Nat.gcd m n
    let q := badSlicePair n₁ r a
    q.1 < q.2 ∧ ((a q.1 : ZMod n₁) = (a q.2 : ZMod n₁) ∨
      (a q.1 : ZMod n₁) = -(a q.2 : ZMod n₁)) := by
  classical
  let n₁ := n / Nat.gcd m n
  rw [mem_sliceBad_iff, mem_sliceGood_iff] at ha
  have hex : ∃ q : Fin (r + 1) × Fin (r + 1), q.1 < q.2 ∧
      ((a q.1 : ZMod n₁) = (a q.2 : ZMod n₁) ∨ (a q.1 : ZMod n₁) = -(a q.2 : ZMod n₁)) := by
    by_contra hnone
    push Not at hnone
    exact ha.2 ⟨hm0, ha.1, fun i j hij ↦ hnone (i, j) hij⟩
  simp only [badSlicePair, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private noncomputable def badSliceInjMap (n₁ r : ℕ) (a : Fin (r + 1) → ℕ) :
    (Fin (r + 1) × Fin (r + 1)) × Bool × ℕ × (Fin r → ℕ) :=
  let q := badSlicePair n₁ r a
  if (a q.1 : ZMod n₁) = (a q.2 : ZMod n₁) then
    (q, true, (a q.2 - a q.1) / n₁, fun t ↦ a (q.2.succAbove t))
  else
    (q, false, (a q.2 + a q.1) / n₁, fun t ↦ a (q.2.succAbove t))

private lemma badSliceInjMap_mem {n m r : ℕ} (hn : 1 ≤ n) (hm0 : m ≠ 0) {a : Fin (r + 1) → ℕ}
    (ha : a ∈ sliceBad n (r + 1) m) :
    let d := Nat.gcd m n
    let n₁ := n / d
    let pairs := (Finset.univ : Finset (Fin (r + 1) × Fin (r + 1))).filter fun q ↦ q.1 < q.2
    badSliceInjMap n₁ r a ∈
      pairs ×ˢ (Finset.univ : Finset Bool) ×ˢ Finset.range d ×ˢ orderedTuples n r := by
  let d := Nat.gcd m n
  let n₁ := n / d
  have hdn : d ∣ n := Nat.gcd_dvd_right m n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right m hn
  have hn1_pos : 0 < n₁ := Nat.div_pos (Nat.le_of_dvd hn hdn) hd_pos
  have hdn_eq : d * n₁ = n := Nat.mul_div_cancel' hdn
  have ha_ord : a ∈ orderedTuples n (r + 1) := ((mem_sliceBad_iff n (r + 1) m a).mp ha).1
  have ha_mem := (mem_orderedTuples_iff n (r + 1) a).mp ha_ord
  have hspec := badSlicePair_spec hm0 ha
  let p := badSlicePair n₁ r a
  have hlt_ij : a p.1 < a p.2 := ha_mem.1 hspec.1
  have haj_le : a p.2 ≤ (n - 1) / 2 := (ha_mem.2 p.2).2
  have hai_le : a p.1 ≤ (n - 1) / 2 := (ha_mem.2 p.1).2
  have hrest_ord : (fun t : Fin r ↦ a (p.2.succAbove t)) ∈ orderedTuples n r := by
    rw [mem_orderedTuples_iff]
    refine ⟨fun t₁ t₂ ht ↦ ha_mem.1 (Fin.succAbove_lt_succAbove_iff.mpr ht),
      fun t ↦ ha_mem.2 (p.2.succAbove t)⟩
  dsimp only [badSliceInjMap]
  split_ifs
  · refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1⟩,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      hrest_ord⟩⟩⟩
    have hdiff_lt : a p.2 - a p.1 < n := by omega
    refine (Nat.div_lt_iff_lt_mul hn1_pos).mpr ?_
    calc a p.2 - a p.1 < n := hdiff_lt
      _ = d * n₁ := hdn_eq.symm
  · refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1⟩,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      hrest_ord⟩⟩⟩
    have hsum_lt : a p.2 + a p.1 < n := by omega
    refine (Nat.div_lt_iff_lt_mul hn1_pos).mpr ?_
    calc a p.2 + a p.1 < n := hsum_lt
      _ = d * n₁ := hdn_eq.symm

private lemma badSliceInjMap_injOn {n m r : ℕ} (hm0 : m ≠ 0) :
    Set.InjOn (badSliceInjMap (n / Nat.gcd m n) r)
      (sliceBad n (r + 1) m : Set (Fin (r + 1) → ℕ)) := by
  let n₁ := n / Nat.gcd m n
  intro a₁ ha₁ a₂ ha₂ heq
  rw [Finset.mem_coe] at ha₁ ha₂
  have ha₁_ord := (mem_orderedTuples_iff n (r + 1) a₁).mp
    ((mem_sliceBad_iff n (r + 1) m a₁).mp ha₁).1
  have ha₂_ord := (mem_orderedTuples_iff n (r + 1) a₂).mp
    ((mem_sliceBad_iff n (r + 1) m a₂).mp ha₂).1
  have hsp₁ := badSlicePair_spec hm0 ha₁
  have hsp₂ := badSlicePair_spec hm0 ha₂
  let p := badSlicePair n₁ r
  change badSliceInjMap n₁ r a₁ = badSliceInjMap n₁ r a₂ at heq
  dsimp only [badSliceInjMap] at heq
  have hq_eq : p a₁ = p a₂ := by
    dsimp only [p]
    split_ifs at heq <;> exact congrArg Prod.fst heq
  have hi_eq : (p a₁).1 = (p a₂).1 := congrArg Prod.fst hq_eq
  have hj_eq : (p a₁).2 = (p a₂).2 := congrArg Prod.snd hq_eq
  have hrest : (fun t : Fin r ↦ a₁ ((p a₁).2.succAbove t)) =
      fun t : Fin r ↦ a₂ ((p a₂).2.succAbove t) := by
    dsimp only [p]
    split_ifs at heq <;> exact congrArg (fun x ↦ x.2.2.2) heq
  obtain ⟨ti, hti⟩ := Fin.exists_succAbove_eq hsp₁.1.ne
  have hai_eq : a₁ (p a₁).1 = a₂ (p a₁).1 := by
    have hti' := congrFun hrest ti
    rwa [← hj_eq, hti] at hti'
  have hai_eq' : a₁ (p a₁).1 = a₂ (p a₂).1 := hi_eq ▸ hai_eq
  have hlt₁ : a₁ (p a₁).1 ≤ a₁ (p a₁).2 := (ha₁_ord.1 hsp₁.1).le
  have hlt₂ : a₂ (p a₂).1 ≤ a₂ (p a₂).2 := (ha₂_ord.1 hsp₂.1).le
  have haj_eq : a₁ (p a₁).2 = a₂ (p a₁).2 := by
    have hj_val : a₁ (p a₁).2 = a₂ (p a₂).2 := by
      dsimp only [p] at hsp₁ hsp₂ hai_eq' hlt₁ hlt₂ ⊢
      by_cases hpos₁ : (a₁ (badSlicePair n₁ r a₁).1 : ZMod n₁) =
          (a₁ (badSlicePair n₁ r a₁).2 : ZMod n₁) <;>
        by_cases hpos₂ : (a₂ (badSlicePair n₁ r a₂).1 : ZMod n₁) =
          (a₂ (badSlicePair n₁ r a₂).2 : ZMod n₁) <;>
        simp only [hpos₁, hpos₂, ↓reduceIte] at heq
      · have hq : (a₁ (badSlicePair n₁ r a₁).2 - a₁ (badSlicePair n₁ r a₁).1) / n₁ =
            (a₂ (badSlicePair n₁ r a₂).2 - a₂ (badSlicePair n₁ r a₂).1) / n₁ :=
          congrArg (fun x ↦ x.2.2.1) heq
        have hdvd₁ : n₁ ∣ a₁ (badSlicePair n₁ r a₁).2 - a₁ (badSlicePair n₁ r a₁).1 := by
          have hz : ((a₁ (badSlicePair n₁ r a₁).2 - a₁ (badSlicePair n₁ r a₁).1 : ℕ) :
              ZMod n₁) = 0 := by
            rw [Nat.cast_sub hlt₁, hpos₁, sub_self]
          exact (ZMod.natCast_eq_zero_iff _ n₁).mp hz
        have hdvd₂ : n₁ ∣ a₂ (badSlicePair n₁ r a₂).2 - a₂ (badSlicePair n₁ r a₂).1 := by
          have hz : ((a₂ (badSlicePair n₁ r a₂).2 - a₂ (badSlicePair n₁ r a₂).1 : ℕ) :
              ZMod n₁) = 0 := by
            rw [Nat.cast_sub hlt₂, hpos₂, sub_self]
          exact (ZMod.natCast_eq_zero_iff _ n₁).mp hz
        have hsub_eq : a₁ (badSlicePair n₁ r a₁).2 - a₁ (badSlicePair n₁ r a₁).1 =
            a₂ (badSlicePair n₁ r a₂).2 - a₂ (badSlicePair n₁ r a₂).1 := by
          calc a₁ (badSlicePair n₁ r a₁).2 - a₁ (badSlicePair n₁ r a₁).1
              = ((a₁ (badSlicePair n₁ r a₁).2 - a₁ (badSlicePair n₁ r a₁).1) / n₁) * n₁ :=
                  (Nat.div_mul_cancel hdvd₁).symm
            _ = ((a₂ (badSlicePair n₁ r a₂).2 - a₂ (badSlicePair n₁ r a₂).1) / n₁) * n₁ := by
                  rw [hq]
            _ = a₂ (badSlicePair n₁ r a₂).2 - a₂ (badSlicePair n₁ r a₂).1 :=
                  Nat.div_mul_cancel hdvd₂
        omega
      · exact absurd (congrArg (fun x ↦ x.2.1) heq) Bool.noConfusion
      · exact absurd (congrArg (fun x ↦ x.2.1) heq) Bool.noConfusion
      · have hneg₁ : (a₁ (badSlicePair n₁ r a₁).1 : ZMod n₁) =
            -(a₁ (badSlicePair n₁ r a₁).2 : ZMod n₁) := hsp₁.2.resolve_left hpos₁
        have hneg₂ : (a₂ (badSlicePair n₁ r a₂).1 : ZMod n₁) =
            -(a₂ (badSlicePair n₁ r a₂).2 : ZMod n₁) := hsp₂.2.resolve_left hpos₂
        have hq : (a₁ (badSlicePair n₁ r a₁).2 + a₁ (badSlicePair n₁ r a₁).1) / n₁ =
            (a₂ (badSlicePair n₁ r a₂).2 + a₂ (badSlicePair n₁ r a₂).1) / n₁ :=
          congrArg (fun x ↦ x.2.2.1) heq
        have hdvd₁ : n₁ ∣ a₁ (badSlicePair n₁ r a₁).2 + a₁ (badSlicePair n₁ r a₁).1 := by
          have hz : ((a₁ (badSlicePair n₁ r a₁).2 + a₁ (badSlicePair n₁ r a₁).1 : ℕ) :
              ZMod n₁) = 0 := by
            push_cast; rw [add_comm]; exact add_eq_zero_iff_eq_neg.mpr hneg₁
          exact (ZMod.natCast_eq_zero_iff _ n₁).mp hz
        have hdvd₂ : n₁ ∣ a₂ (badSlicePair n₁ r a₂).2 + a₂ (badSlicePair n₁ r a₂).1 := by
          have hz : ((a₂ (badSlicePair n₁ r a₂).2 + a₂ (badSlicePair n₁ r a₂).1 : ℕ) :
              ZMod n₁) = 0 := by
            push_cast; rw [add_comm]; exact add_eq_zero_iff_eq_neg.mpr hneg₂
          exact (ZMod.natCast_eq_zero_iff _ n₁).mp hz
        have hsum_eq : a₁ (badSlicePair n₁ r a₁).2 + a₁ (badSlicePair n₁ r a₁).1 =
            a₂ (badSlicePair n₁ r a₂).2 + a₂ (badSlicePair n₁ r a₂).1 := by
          calc a₁ (badSlicePair n₁ r a₁).2 + a₁ (badSlicePair n₁ r a₁).1
              = ((a₁ (badSlicePair n₁ r a₁).2 + a₁ (badSlicePair n₁ r a₁).1) / n₁) * n₁ :=
                  (Nat.div_mul_cancel hdvd₁).symm
            _ = ((a₂ (badSlicePair n₁ r a₂).2 + a₂ (badSlicePair n₁ r a₂).1) / n₁) * n₁ := by
                  rw [hq]
            _ = a₂ (badSlicePair n₁ r a₂).2 + a₂ (badSlicePair n₁ r a₂).1 :=
                  Nat.div_mul_cancel hdvd₂
        omega
    exact hj_eq ▸ hj_val
  ext s
  rcases eq_or_ne s (p a₁).2 with rfl | hs
  · exact haj_eq
  · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hs
    have hts := congrFun hrest t
    rw [← ht]
    simpa [← hj_eq] using hts

/-- For every `k : ℕ`, `1 ≤ n`, and `m < n`,
`#S''(n, k, m) < badSliceConstPoly.eval k * n^k / (n / gcd m n)`. -/
theorem card_sliceBad_lt {k n m : ℕ} (hn : 1 ≤ n) (hmn : m < n) :
    ((sliceBad n k m).card : ℝ) <
      badSliceConstPoly.eval (k : ℝ) * (n : ℝ) ^ k / ((n / Nat.gcd m n : ℕ) : ℝ) := by
  have hC : badSliceConstPoly.eval (k : ℝ) = 2 * (k : ℝ) ^ 2 + 2 := by
    simp [badSliceConstPoly]
  rw [hC]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdn : Nat.gcd m n ∣ n := Nat.gcd_dvd_right m n
  have hd_pos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_right m hn
  have hn1_pos : 0 < n / Nat.gcd m n := Nat.div_pos (Nat.le_of_dvd hn hdn) hd_pos
  have hn1_real_pos : (0 : ℝ) < ((n / Nat.gcd m n : ℕ) : ℝ) := Nat.cast_pos.mpr hn1_pos
  rcases eq_or_ne m 0 with rfl | hm0
  · have hgcd : Nat.gcd 0 n = n := Nat.gcd_zero_left n
    rw [sliceBad_zero, card_orderedTuples, hgcd, Nat.div_self hn]
    have hchoose : (((n - 1) / 2).choose k : ℝ) ≤ (n : ℝ) ^ k := by
      have hnat : ((n - 1) / 2).choose k ≤ n ^ k := by
        calc ((n - 1) / 2).choose k
            ≤ ((n - 1) / 2) ^ k := Nat.choose_le_pow _ _
          _ ≤ n ^ k := Nat.pow_le_pow_left (by omega) k
      exact_mod_cast hnat
    have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
    have hcoeff : (1 : ℝ) < 2 * (k : ℝ) ^ 2 + 2 := by nlinarith
    simp only [Nat.cast_one, div_one]
    nlinarith
  · by_cases hk2 : k < 2
    · have hemp : sliceBad n k m = ∅ := by
        ext a
        rw [mem_sliceBad_iff, mem_sliceGood_iff]
        exact ⟨fun ⟨ha, hnot⟩ ↦ False.elim (hnot ⟨hm0, ha, fun i j hij ↦ by omega⟩),
          fun h ↦ absurd h (Finset.notMem_empty _)⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      have hnum_pos : (0 : ℝ) < (2 * (k : ℝ) ^ 2 + 2) * (n : ℝ) ^ k := by positivity
      exact div_pos hnum_pos hn1_real_pos
    · rcases k with _ | r
      · omega
      let d := Nat.gcd m n
      let n₁ := n / d
      have hdn_eq : d * n₁ = n := Nat.mul_div_cancel' hdn
      let pairs := (Finset.univ : Finset (Fin (r + 1) × Fin (r + 1))).filter fun q ↦ q.1 < q.2
      let dom := pairs ×ˢ (Finset.univ : Finset Bool) ×ˢ Finset.range d ×ˢ orderedTuples n r
      have hinj_map : (sliceBad n (r + 1) m).card ≤ dom.card :=
        Finset.card_le_card_of_injOn (badSliceInjMap n₁ r)
          (fun _ ha ↦ Finset.mem_coe.mpr (badSliceInjMap_mem hn hm0 (Finset.mem_coe.mp ha)))
          (badSliceInjMap_injOn hm0)
      have hdom_card : dom.card ≤ (r + 1) ^ 2 * 2 * d * n ^ r := by
        simp only [dom, Finset.card_product, Finset.card_univ, Fintype.card_bool,
          Finset.card_range, card_orderedTuples]
        have hpairs : pairs.card ≤ (r + 1) ^ 2 := by
          calc pairs.card ≤ (Finset.univ : Finset (Fin (r + 1) × Fin (r + 1))).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = (r + 1) * (r + 1) := by simp
            _ = (r + 1) ^ 2 := by ring
        have hch : ((n - 1) / 2).choose r ≤ n ^ r := by
          calc ((n - 1) / 2).choose r ≤ ((n - 1) / 2) ^ r := Nat.choose_le_pow _ _
            _ ≤ n ^ r := Nat.pow_le_pow_left (by omega) _
        calc pairs.card * (2 * (d * ((n - 1) / 2).choose r))
            ≤ (r + 1) ^ 2 * (2 * (d * n ^ r)) := by gcongr
          _ = (r + 1) ^ 2 * 2 * d * n ^ r := by ring
      have hreal : ((sliceBad n (r + 1) m).card : ℝ) ≤
          2 * ((r + 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) ^ (r + 1) / (n₁ : ℝ)) := by
        have hnat_bound : (sliceBad n (r + 1) m).card ≤ 2 * (r + 1) ^ 2 * d * n ^ r :=
          hinj_map.trans (hdom_card.trans_eq (by ring))
        have hcast : ((sliceBad n (r + 1) m).card : ℝ) ≤
            2 * ((r + 1 : ℕ) : ℝ) ^ 2 * (d : ℝ) * (n : ℝ) ^ r := by exact_mod_cast hnat_bound
        have hd_eq : (d : ℝ) = (n : ℝ) / (n₁ : ℝ) :=
          eq_div_of_mul_eq hn1_real_pos.ne' (by exact_mod_cast hdn_eq)
        have hnk : (n : ℝ) ^ (r + 1) = (n : ℝ) * (n : ℝ) ^ r := pow_succ' (n : ℝ) r
        calc ((sliceBad n (r + 1) m).card : ℝ)
            ≤ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 * (d : ℝ) * (n : ℝ) ^ r := hcast
          _ = 2 * ((r + 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) / (n₁ : ℝ)) * (n : ℝ) ^ r := by rw [hd_eq]
          _ = 2 * ((r + 1 : ℕ) : ℝ) ^ 2 * (((n : ℝ) * (n : ℝ) ^ r) / (n₁ : ℝ)) := by ring
          _ = 2 * ((r + 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) ^ (r + 1) / (n₁ : ℝ)) := by rw [← hnk]
      have hpos_term : (0 : ℝ) < 2 * (n : ℝ) ^ (r + 1) / (n₁ : ℝ) := by positivity
      calc ((sliceBad n (r + 1) m).card : ℝ)
          ≤ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) ^ (r + 1) / (n₁ : ℝ)) := hreal
        _ < 2 * ((r + 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) ^ (r + 1) / (n₁ : ℝ)) +
              2 * (n : ℝ) ^ (r + 1) / (n₁ : ℝ) := lt_add_of_pos_right _ hpos_term
        _ = (2 * ((r + 1 : ℕ) : ℝ) ^ 2 + 2) * (n : ℝ) ^ (r + 1) / (n₁ : ℝ) := by ring

/-- For `1 ≤ k` and `2 ≤ n`, there is `C_k > 0` independent of `n` such that
`#S''(n, k) < C_k * n^k * (∑ d ∣ n, φ(d)/d) < C_k * d(n) * n^k`. -/
theorem card_allSlicesBad_lt_sum_totient_lt_card_divisors (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ((allSlicesBad n k).card : ℝ) <
        C * (n : ℝ) ^ k * ∑ d ∈ n.divisors, (d.totient : ℝ) / (d : ℝ) ∧
      C * (n : ℝ) ^ k * (∑ d ∈ n.divisors, (d.totient : ℝ) / (d : ℝ)) <
        C * (n.divisors.card : ℝ) * (n : ℝ) ^ k := by
  let c0 : ℝ := badSliceConstPoly.eval (k : ℝ)
  have hc0 : c0 = 2 * (k : ℝ) ^ 2 + 2 := by simp [c0, badSliceConstPoly]
  have hc0_pos : 0 < c0 := by rw [hc0]; positivity
  refine ⟨c0 + 1, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
  have h1_mem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hsum_ge_one : (1 : ℝ) ≤ ∑ d ∈ n.divisors, (d.totient : ℝ) / (d : ℝ) := by
    calc (1 : ℝ) = ((1 : ℕ).totient : ℝ) / ((1 : ℕ) : ℝ) := by simp
      _ ≤ ∑ d ∈ n.divisors, (d.totient : ℝ) / (d : ℝ) :=
          Finset.single_le_sum (fun (d : ℕ) _ ↦ show (0 : ℝ) ≤ (d.totient : ℝ) / (d : ℝ) by
            positivity) h1_mem
  have hsplit : (allSlicesBad n k).card =
      (sliceBad n k 0).card + ∑ m ∈ Finset.Ico 1 n, (sliceBad n k m).card := by
    rw [card_allSlicesBad_eq_sum]
    have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)]
  have hzero : ((sliceBad n k 0).card : ℝ) ≤ (n : ℝ) ^ k := by
    rw [sliceBad_zero, card_orderedTuples]
    have hnat : ((n - 1) / 2).choose k ≤ n ^ k :=
      (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) k)
    exact_mod_cast hnat
  have hsum_Ico :
      ∑ m ∈ Finset.Ico 1 n, ((sliceBad n k m).card : ℝ) <
        c0 * (n : ℝ) ^ (k - 1) * ∑ m ∈ Finset.Ico 1 n, (Nat.gcd m n : ℝ) := by
    have hne : (Finset.Ico 1 n).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    calc ∑ m ∈ Finset.Ico 1 n, ((sliceBad n k m).card : ℝ)
        < ∑ m ∈ Finset.Ico 1 n, c0 * (n : ℝ) ^ k / ((n / Nat.gcd m n : ℕ) : ℝ) := by
          refine Finset.sum_lt_sum_of_nonempty hne fun m hm ↦ ?_
          exact card_sliceBad_lt (by omega) (Finset.mem_Ico.mp hm).2
      _ = ∑ m ∈ Finset.Ico 1 n, c0 * (n : ℝ) ^ (k - 1) * (Nat.gcd m n : ℝ) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hdn : Nat.gcd m n ∣ n := Nat.gcd_dvd_right m n
          have hd_pos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_right m (by omega)
          have hn1_pos : 0 < n / Nat.gcd m n := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd_pos
          have hn1_ne : ((n / Nat.gcd m n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn1_pos.ne'
          have hmul_eq : (Nat.gcd m n : ℝ) * ((n / Nat.gcd m n : ℕ) : ℝ) = (n : ℝ) := by
            exact_mod_cast Nat.mul_div_cancel' hdn
          have hnk : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          rw [hnk, ← hmul_eq]
          field_simp [hn1_ne]
      _ = c0 * (n : ℝ) ^ (k - 1) * ∑ m ∈ Finset.Ico 1 n, (Nat.gcd m n : ℝ) := by
          rw [Finset.mul_sum]
  have hgcd_sum :
      ∑ m ∈ Finset.Ico 1 n, (Nat.gcd m n : ℝ) ≤
        (n : ℝ) * ∑ d ∈ n.divisors, (d.totient : ℝ) / (d : ℝ) := by
    have hle_Icc : ∑ m ∈ Finset.Ico 1 n, (Nat.gcd m n : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 n, (Nat.gcd m n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Icc_self)
        fun _ _ _ ↦ Nat.cast_nonneg _
    have hpow1 := Nat.sum_Icc_gcd_pow_eq_sum_divisors_real n 1 (by omega)
    simp only [pow_one] at hpow1
    have hswap : ∑ d ∈ n.divisors, (d : ℝ) * ((n / d).totient : ℝ) =
        ∑ d ∈ n.divisors, (n : ℝ) * ((d.totient : ℝ) / (d : ℝ)) := by
      rw [← Nat.sum_div_divisors n (fun d : ℕ ↦ (d : ℝ) * ((n / d).totient : ℝ))]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      rw [Nat.div_div_self hd_dvd (by omega), Nat.cast_div hd_dvd hd_ne]
      ring
    rw [hpow1, hswap, ← Finset.mul_sum] at hle_Icc
    exact hle_Icc
  have hnk : (n : ℝ) ^ (k - 1) * (n : ℝ) = (n : ℝ) ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hlt1 : ((allSlicesBad n k).card : ℝ) <
      (c0 + 1) * (n : ℝ) ^ k * ∑ d ∈ n.divisors, (d.totient : ℝ) / (d : ℝ) := by
    calc ((allSlicesBad n k).card : ℝ)
        = ((sliceBad n k 0).card : ℝ) + ∑ m ∈ Finset.Ico 1 n, ((sliceBad n k m).card : ℝ) := by
          rw [hsplit]; push_cast; rfl
      _ < (n : ℝ) ^ k + c0 * (n : ℝ) ^ (k - 1) * ∑ m ∈ Finset.Ico 1 n, (Nat.gcd m n : ℝ) :=
          add_lt_add_of_le_of_lt hzero hsum_Ico
      _ ≤ (n : ℝ) ^ k * ∑ d ∈ n.divisors, (d.totient : ℝ) / (d : ℝ) +
            c0 * (n : ℝ) ^ (k - 1) * ((n : ℝ) * ∑ d ∈ n.divisors, (d.totient : ℝ) / (d : ℝ)) := by
          gcongr
          exact le_mul_of_one_le_right hnk_pos.le hsum_ge_one
      _ = (c0 + 1) * (n : ℝ) ^ k * ∑ d ∈ n.divisors, (d.totient : ℝ) / (d : ℝ) := by
          rw [mul_assoc (c0 : ℝ) _ ((n : ℝ) * _), ← mul_assoc ((n : ℝ) ^ (k - 1)), hnk]
          ring
  have htot_lt_div : ∑ d ∈ n.divisors, (d.totient : ℝ) / (d : ℝ) < (n.divisors.card : ℝ) := by
    have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have hlt_n : (n.totient : ℝ) / (n : ℝ) < 1 := by
      rw [div_lt_one hn_pos]
      have htot_le : n.totient ≤ n - 1 := by
        have := Nat.totient_lt n (by omega)
        omega
      exact_mod_cast Nat.lt_of_le_of_lt htot_le (Nat.sub_lt (by omega) Nat.zero_lt_one)
    have hle_all : ∀ d ∈ n.divisors, (d.totient : ℝ) / (d : ℝ) ≤ 1 := fun d hd ↦ by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
      rw [div_le_one hd_pos]
      exact_mod_cast Nat.totient_le d
    calc ∑ d ∈ n.divisors, (d.totient : ℝ) / (d : ℝ)
        < ∑ _d ∈ n.divisors, (1 : ℝ) :=
          Finset.sum_lt_sum hle_all ⟨n, hn_mem, hlt_n⟩
      _ = (n.divisors.card : ℝ) := by simp
  have hlt2 :
      (c0 + 1) * (n : ℝ) ^ k * ∑ d ∈ n.divisors, (d.totient : ℝ) / (d : ℝ) <
        (c0 + 1) * (n.divisors.card : ℝ) * (n : ℝ) ^ k := by
    have hmul := mul_lt_mul_of_pos_left htot_lt_div (mul_pos (by positivity : 0 < c0 + 1) hnk_pos)
    linarith
  exact ⟨hlt1, hlt2⟩

/-- For every `1 ≤ k` and `0 < ε`, `#S''(n, k) ≤ C * n ^ (k + ε)` uniformly in `1 ≤ n`. -/
theorem card_allSlicesBad_le_rpow (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ((allSlicesBad n k).card : ℝ) ≤ C * (n : ℝ) ^ ((k : ℝ) + ε) := by
  obtain ⟨C1, hC1_pos, h1⟩ := card_allSlicesBad_lt_sum_totient_lt_card_divisors k hk
  obtain ⟨C2, hC2_pos, h2⟩ := TauCeti.exists_pos_card_divisors_le_rpow hε
  refine ⟨max 1 (C1 * C2), by positivity, fun n hn ↦ ?_⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · have hbad : (allSlicesBad 1 k).card = 0 := by
      have hemp : orderedTuples 1 k = ∅ := by
        ext a
        simp only [mem_orderedTuples_iff, Finset.notMem_empty, iff_false]
        intro h
        have ⟨i⟩ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
        have := h.2 i
        omega
      simp [allSlicesBad_def, allSlices_def, hemp]
    rw [hbad, Nat.cast_zero]
    positivity
  · have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlt := (h1 n hn2).1.trans (h1 n hn2).2
    calc ((allSlicesBad n k).card : ℝ)
        ≤ C1 * (n.divisors.card : ℝ) * (n : ℝ) ^ k := hlt.le
      _ ≤ C1 * (C2 * (n : ℝ) ^ ε) * (n : ℝ) ^ k := by
          gcongr
          exact h2 n
      _ = (C1 * C2) * ((n : ℝ) ^ (k : ℝ) * (n : ℝ) ^ ε) := by
          rw [Real.rpow_natCast]; ring
      _ = (C1 * C2) * (n : ℝ) ^ ((k : ℝ) + ε) := by
          rw [← Real.rpow_add hn_pos]
      _ ≤ max 1 (C1 * C2) * (n : ℝ) ^ ((k : ℝ) + ε) := by
          gcongr
          exact le_max_right 1 _

/-- Lower bound `n^k / ((3 * k)^k * k!) ≤ ((n - 1) / 2).choose k` for `1 ≤ k`, odd `n ≥ 2k + 1`. -/
theorem choose_sub_one_div_two_ge {k n : ℕ} (hk : 1 ≤ k) (hodd : Odd n) (hn : 2 * k + 1 ≤ n) :
    (n : ℝ) ^ k / ((3 * (k : ℝ)) ^ k * (k.factorial : ℝ)) ≤
      (((n - 1) / 2).choose k : ℝ) := by
  let m := (n - 1) / 2
  have hm_ge : k ≤ m := by omega
  have h3m_ge : n ≤ 3 * m := by obtain ⟨t, rfl⟩ := hodd; omega
  have hterm : ∀ i ∈ Finset.range k, n ≤ 3 * k * (m - i) := fun i hi ↦ by
    have hi_lt : i < k := Finset.mem_range.mp hi
    have hmi_ge : m - (k - 1) ≤ m - i := by omega
    have hkm : k * (m - (k - 1)) = m + (k - 1) * (m - k) := by
      rcases k with _ | k'
      · omega
      · simp only [Nat.add_sub_cancel]
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm_ge
        rw [hr]
        have h1 : k' + 1 + r - k' = r + 1 := by omega
        have h2 : k' + 1 + r - (k' + 1) = r := by omega
        rw [h1, h2]
        ring
    have hm_le_km : m ≤ k * (m - i) := by
      calc m ≤ m + (k - 1) * (m - k) := Nat.le_add_right _ _
        _ = k * (m - (k - 1)) := hkm.symm
        _ ≤ k * (m - i) := Nat.mul_le_mul_left k hmi_ge
    calc n ≤ 3 * m := h3m_ge
      _ ≤ 3 * (k * (m - i)) := Nat.mul_le_mul_left 3 hm_le_km
      _ = 3 * k * (m - i) := by ring
  have hprod : n ^ k ≤ (3 * k) ^ k * m.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    conv_lhs => rw [← Finset.card_range k, ← Finset.prod_const]
    have hpow3k : (3 * k) ^ k = ∏ _i ∈ Finset.range k, (3 * k) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow3k, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod hterm
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hprod
  have hmul_prod : n ^ k ≤ (3 * k) ^ k * k.factorial * m.choose k := by
    simpa [mul_assoc] using hprod
  have hcast : (n : ℝ) ^ k ≤ ((3 * (k : ℝ)) ^ k * (k.factorial : ℝ)) * (m.choose k : ℝ) := by
    exact_mod_cast hmul_prod
  have hden_pos : (0 : ℝ) < (3 * (k : ℝ)) ^ k * (k.factorial : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hfact : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity
  exact (div_le_iff₀ hden_pos).mpr (by linarith)

/-- For `1 ≤ k` and `0 < ε`, `#S''(n, k) / #S(n, k) ≤ C * n ^ (-1 + ε)` uniformly over
odd `n ≥ 2k + 1`. -/
theorem card_allSlicesBad_div_card_allSlices_le_rpow (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → 2 * k + 1 ≤ n →
      ((allSlicesBad n k).card : ℝ) / ((allSlices n k).card : ℝ) ≤
        C * (n : ℝ) ^ (-1 + ε) := by
  obtain ⟨C1, hC1_pos, h1⟩ := card_allSlicesBad_le_rpow k hk hε
  let D : ℝ := (3 * (k : ℝ)) ^ k * (k.factorial : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hD_pos : 0 < D := by
    have hfact : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    dsimp only [D]
    positivity
  refine ⟨C1 * D, mul_pos hC1_pos hD_pos, fun n hodd hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hodd.pos
  have hch := choose_sub_one_div_two_ge hk hodd hn
  have hden : (n : ℝ) ^ (k + 1) / D ≤ ((allSlices n k).card : ℝ) := by
    rw [card_allSlices, Nat.cast_mul, pow_succ', mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hch hn_pos.le
  have hnum := h1 n (by omega)
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ (k + 1) / D := by positivity
  calc ((allSlicesBad n k).card : ℝ) / ((allSlices n k).card : ℝ)
      ≤ (C1 * (n : ℝ) ^ ((k : ℝ) + ε)) / ((n : ℝ) ^ (k + 1) / D) :=
        div_le_div₀ (by positivity) hnum hden_pos hden
    _ = (C1 * D) * ((n : ℝ) ^ ((k : ℝ) + ε) * ((n : ℝ) ^ ((k + 1 : ℕ) : ℝ))⁻¹) := by
        rw [Real.rpow_natCast, div_div_eq_mul_div, div_eq_mul_inv]
        ring
    _ = (C1 * D) * (n : ℝ) ^ (-1 + ε) := by
        rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
        congr 2
        push_cast
        ring

end BadSliceBounds

/-! ### 2. Geometric Interval Correspondence (Lemma 4.4) -/

section GeometricInterval

/-- For odd `n`, `σ ∈ S_k`, and `a ∈ S'(n, k, m)`, `P(a, σ, m, n) ∈ Ω_{n₁}'` and
`τ_m(a) ∈ I ↔ P(a, σ, m, n) ∈ Ω_{n₁}'(I)` where `n₁ = n / gcd m n`. -/
theorem geomPoint_mem_omegaDistinctSet_and_interval_iff {n k m : ℕ} (hodd : Odd n)
    (σ : Equiv.Perm (Fin k)) {a : Fin k → ℕ} (ha : a ∈ sliceGood n k m) (I : Set ℝ) :
    geomPoint n k m a σ ∈ omegaDistinctSet (n / Nat.gcd m n) k ∧
      (tauSum n k m a ∈ I ↔
        geomPoint n k m a σ ∈ omegaDistinctIntervalSet (n / Nat.gcd m n) k I) := by
  let d := Nat.gcd m n
  let n₁ := n / d
  let m₁ := m / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right m hodd.pos
  have hodd_n₁ : Odd n₁ := odd_div_gcd hodd m
  have hcop : Nat.Coprime m₁ n₁ := Nat.coprime_div_gcd_div_gcd hd_pos
  have hmem_om : geomPoint n k m a σ ∈ omegaSet n₁ k := geomPoint_mem_omegaSet hodd a σ
  have hga := (mem_sliceGood_iff n k m a).mp ha
  have hinj : Function.Injective (geomPoint n k m a σ) := by
    intro i j hij
    rcases eq_or_ne i j with rfl | hne
    · rfl
    · have hij' : kappa ((m₁ : ℝ) * (a (σ i) : ℝ) / (n₁ : ℝ)) =
          kappa ((m₁ : ℝ) * (a (σ j) : ℝ) / (n₁ : ℝ)) := by
        have hred := hij
        rw [geomPoint_eq_reduced hodd.pos, geomPoint_def, geomPoint_def] at hred
        exact hred
      rw [← Nat.cast_mul, ← Nat.cast_mul, kappa_div_eq_kappaInt_div hodd_n₁.pos,
        kappa_div_eq_kappaInt_div hodd_n₁.pos] at hij'
      have hn1_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hodd_n₁.pos
      have hk_eq : kappaInt n₁ (m₁ * a (σ i)) = kappaInt n₁ (m₁ * a (σ j)) :=
        Nat.cast_injective ((div_left_inj₀ hn1_pos.ne').mp hij')
      rw [kappaInt_eq_iff_zmod hodd_n₁.pos] at hk_eq
      have hunit : IsUnit (m₁ : ZMod n₁) := (ZMod.isUnit_iff_coprime m₁ n₁).mpr hcop
      have hcong : (a (σ i) : ZMod n₁) = (a (σ j) : ZMod n₁) ∨
          (a (σ i) : ZMod n₁) = -(a (σ j) : ZMod n₁) := by
        rcases hk_eq with hz | hz
        · left
          push_cast at hz
          exact hunit.mul_left_cancel hz
        · right
          push_cast at hz
          rw [← mul_neg] at hz
          exact hunit.mul_left_cancel hz
      have hne_sig : σ i ≠ σ j := fun h ↦ hne (σ.injective h)
      rcases lt_trichotomy (σ i) (σ j) with hlt | heq | hgt
      · have hbad := hga.2.2 (σ i) (σ j) hlt
        rcases hcong with h1 | h2
        · exact absurd h1 hbad.1
        · exact absurd h2 hbad.2
      · exact absurd heq hne_sig
      · have hbad := hga.2.2 (σ j) (σ i) hgt
        rcases hcong with h1 | h2
        · exact absurd h1.symm hbad.1
        · exact absurd (neg_eq_iff_eq_neg.mp h2.symm) hbad.2
  have hmem_dist : geomPoint n k m a σ ∈ omegaDistinctSet n₁ k :=
    (mem_omegaDistinctSet_iff n₁ k _).mpr ⟨hmem_om, hinj⟩
  have hsum_eq :
      ∑ i : Fin k, Real.cos (2 * Real.pi * geomPoint n k m a σ i) = tauSum n k m a := by
    calc ∑ i : Fin k, Real.cos (2 * Real.pi * geomPoint n k m a σ i)
        = ∑ i : Fin k, Real.cos (2 * Real.pi * ((m : ℝ) * (a (σ i) : ℝ) / (n : ℝ))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [geomPoint_def, cos_two_pi_kappa]
      _ = ∑ i : Fin k, Real.cos (2 * Real.pi * (m : ℝ) * (a (σ i) : ℝ) / (n : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ by ring_nf
      _ = ∑ j : Fin k, Real.cos (2 * Real.pi * (m : ℝ) * (a j : ℝ) / (n : ℝ)) :=
          Fintype.sum_equiv σ _ _ fun _ ↦ rfl
      _ = tauSum n k m a := (tauSum_def n k m a).symm
  refine ⟨hmem_dist, ?_⟩
  rw [mem_omegaDistinctIntervalSet_iff, hsum_eq]
  exact ⟨fun ht ↦ ⟨hmem_dist, ht⟩, fun h ↦ h.2⟩

/-- For odd `n`, `σ ∈ S_k`, and `a ∈ S'^+(n, k, m)`, `P(a, σ, m, n) ∈ Ω_{n₁}'^+` and
`τ_m(a) ∈ I ↔ P(a, σ, m, n) ∈ Ω_{n₁}'^+(I)` where `n₁ = n / gcd m n`. -/
theorem geomPoint_mem_omegaPosDistinctSet_and_interval_iff {n k m : ℕ} (hodd : Odd n)
    (σ : Equiv.Perm (Fin k)) {a : Fin k → ℕ} (ha : a ∈ slicePosGood n k m) (I : Set ℝ) :
    geomPoint n k m a σ ∈ omegaPosDistinctSet (n / Nat.gcd m n) k ∧
      (tauSum n k m a ∈ I ↔
        geomPoint n k m a σ ∈ omegaPosDistinctIntervalSet (n / Nat.gcd m n) k I) := by
  let d := Nat.gcd m n
  let n₁ := n / d
  let m₁ := m / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right m hodd.pos
  have hodd_n₁ : Odd n₁ := odd_div_gcd hodd m
  have hcop : Nat.Coprime m₁ n₁ := Nat.coprime_div_gcd_div_gcd hd_pos
  obtain ⟨ha_good, ha_ndvd⟩ := (mem_slicePosGood_iff n k m a).mp ha
  obtain ⟨hmem_dist, hiff⟩ := geomPoint_mem_omegaDistinctSet_and_interval_iff hodd σ ha_good I
  have hpos_coord : ∀ i : Fin k, 0 < geomPoint n k m a σ i := fun i ↦ by
    rw [geomPoint_eq_reduced hodd.pos, geomPoint_def, ← Nat.cast_mul,
      kappa_div_eq_kappaInt_div hodd_n₁.pos]
    have hn1_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hodd_n₁.pos
    refine div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ ?_)) hn1_pos
    have hdvd : n₁ ∣ m₁ * a (σ i) := by
      have hk0 : kappa (((m₁ * a (σ i) : ℕ) : ℝ) / (n₁ : ℝ)) = 0 := by
        rw [kappa_div_eq_kappaInt_div hodd_n₁.pos, h0, Nat.cast_zero, zero_div]
      rwa [kappa_div_eq_zero_iff hodd_n₁.pos] at hk0
    exact ha_ndvd (σ i) (hcop.symm.dvd_of_dvd_mul_left hdvd)
  have hmem_pos : geomPoint n k m a σ ∈ omegaPosDistinctSet n₁ k :=
    (mem_omegaPosDistinctSet_iff n₁ k _).mpr ⟨hmem_dist, hpos_coord⟩
  refine ⟨hmem_pos, ?_⟩
  rw [hiff, mem_omegaDistinctIntervalSet_iff, mem_omegaPosDistinctIntervalSet_iff,
    mem_omegaPosDistinctSet_iff]
  exact ⟨fun ⟨_, hsum⟩ ↦ ⟨⟨hmem_dist, hpos_coord⟩, hsum⟩, fun ⟨⟨hdst, _⟩, hsum⟩ ↦ ⟨hdst, hsum⟩⟩

end GeometricInterval

end Papers.arxiv_2303_11822
