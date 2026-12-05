module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dheer Noal Desai, "Spectral Turán problems
   for intersecting even cycles", arXiv:2303.15635, https://arxiv.org/abs/2303.15635, DOI:
   https://doi.org/10.1016/j.laa.2023.11.018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NonnegMatrixBounds
public import Papers.arxiv_2303_15635.Definitions

import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
import PaperLib.Combinatorics.SimpleGraph.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Properties of `F_{n,1}` and Core `C_4`-Free Structural Identities (`arXiv:2303.15635`)

This module establishes the spectral lower bounds for `fnkGraph n 1` (`3 ≤ n`) and proves the
core structural, Moore-impossibility, and matching-embedding lemmas for `C_4`-free graphs used by
`Papers.arxiv_2303_15635.FourCycleSpex`, under standard Lean axioms.

## Main declarations

- `sqrt_lt_adjSpectralRadius_fnkGraph_one`
- `adjSpectralRadius_sq_sub_adjSpectralRadius_fnkGraph_one`
- `adjSpectralRadius_fnkGraph_one_eq_of_moore`
- `card_inter_neighborFinset_le_one_of_free_c4`
- `card_inter_neighborFinset_distLayer_two_eq_one_of_free_c4`
- `adjSpectralRadius_sq_le_two_mul_card_sub_one_of_free_c4`
- `c4_free_eigenvector_sq_sub_eq`
- `c4_free_layer_deficit_le`
- `no_k_regular_moore_c4_free`
- `exists_iso_fnkGraph_one_of_degree_eq_card_sub_one`

## Source correspondence

Supports the `t = 1, k_1 = 2` (`C_4`) case of `\label{bounds on lambda}` and `\label{lemma:LM}`
in `main.tex` (`lines 359–361, 410`).

## Formalization Notes

None in this module; source statement notes are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_15635

open Finset SimpleGraph
open scoped Matrix InnerProductSpace

/-! ### 1. Spectral Properties of `fnkGraph n 1` (`3 ≤ n`) -/

section FnkOneSpectrum

private def isMatchedIn (m : ℕ) (b : Fin m) : Prop :=
  (b.1 % 2 = 0 ∧ b.1 + 1 < m) ∨ b.1 % 2 = 1

private instance instDecidableIsMatchedIn (m : ℕ) (b : Fin m) : Decidable (isMatchedIn m b) :=
  inferInstanceAs (Decidable ((b.1 % 2 = 0 ∧ b.1 + 1 < m) ∨ b.1 % 2 = 1))

private lemma neighborFinset_maxMatchingGraph_of_isMatched {m : ℕ} {b : Fin m}
    (hb : isMatchedIn m b) :
    ∃ b' : Fin m, isMatchedIn m b' ∧ (maxMatchingGraph m).neighborFinset b = {b'} := by
  have hb'_lt : (if b.1 % 2 = 0 then b.1 + 1 else b.1 - 1) < m := by
    rcases hb with ⟨_, hlt⟩ | h1 <;> split_ifs <;> omega
  let b' : Fin m := ⟨if b.1 % 2 = 0 then b.1 + 1 else b.1 - 1, hb'_lt⟩
  have hb'_match : isMatchedIn m b' := by
    dsimp [isMatchedIn, b']
    rcases hb with ⟨h0, hlt⟩ | h1
    · right; simp [h0]; omega
    · left; have := b.2; simp [h1]; omega
  refine ⟨b', hb'_match, ?_⟩
  ext x
  simp only [mem_neighborFinset, maxMatchingGraph_adj, Finset.mem_singleton, Fin.ext_iff, b']
  have hx := x.2
  rcases hb with ⟨h0, hlt⟩ | h1 <;> split_ifs <;> omega

private lemma neighborFinset_maxMatchingGraph_of_not_isMatched {m : ℕ} {b : Fin m}
    (hb : ¬ isMatchedIn m b) :
    (maxMatchingGraph m).neighborFinset b = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_neighborFinset, maxMatchingGraph_adj, ne_eq, Fin.ext_iff] at hx
  dsimp [isMatchedIn] at hb
  have hxlt := x.2
  omega

private lemma fnkGraph_one_test_vector {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : 1 < t) :
    let v : Fin 1 ⊕ Fin (n - 1) → ℝ := fun
      | .inl _ => 1
      | .inr b => if isMatchedIn (n - 1) b then 1 / (t - 1) else 1 / t
    (∀ i, 0 < v i) ∧
    (∀ b : Fin (n - 1),
      ((fnkGraph n 1).adjMatrix ℝ *ᵥ v) (.inr b) = t * v (.inr b)) ∧
    ((fnkGraph n 1).adjMatrix ℝ *ᵥ v) (.inl 0) =
      if Even (n - 1) then ((n - 1 : ℕ) : ℝ) / (t - 1)
      else ((n - 2 : ℕ) : ℝ) / (t - 1) + 1 / t := by
  intro v
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rcases i with _ | b
    · exact zero_lt_one
    · dsimp [v]; split_ifs <;> positivity
  · intro b
    rw [adjMatrix_mulVec_apply]
    have hset : (fnkGraph n 1).neighborFinset (.inr b) =
        insert (.inl 0) (((maxMatchingGraph (n - 1)).neighborFinset b).image Sum.inr) := by
      ext x; rcases x with a | b'
      · have ha0 : a = 0 := Subsingleton.elim a 0
        simp [ha0]
      · simp [mem_neighborFinset]
    have hnot : (Sum.inl 0 : Fin 1 ⊕ Fin (n - 1)) ∉
        ((maxMatchingGraph (n - 1)).neighborFinset b).image Sum.inr := by simp
    rw [hset, Finset.sum_insert hnot]
    by_cases hb : isMatchedIn (n - 1) b
    · obtain ⟨b', hb', hnb⟩ := neighborFinset_maxMatchingGraph_of_isMatched hb
      rw [hnb, Finset.image_singleton, Finset.sum_singleton]
      simp only [v, hb, hb', ↓reduceIte]
      field_simp [ht1.ne']
      ring
    · rw [neighborFinset_maxMatchingGraph_of_not_isMatched hb, Finset.image_empty,
        Finset.sum_empty, add_zero]
      simp only [v, hb, ↓reduceIte]
      field_simp [ht0.ne']
  · rw [adjMatrix_mulVec_apply]
    have hset : (fnkGraph n 1).neighborFinset (.inl 0) =
        (Finset.univ : Finset (Fin (n - 1))).image Sum.inr := by
      ext x; rcases x with a | b
      · have ha0 : a = 0 := Subsingleton.elim a 0
        simp [ha0]
      · simp [mem_neighborFinset]
    rw [hset, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    have hterm : ∀ b : Fin (n - 1), v (.inr b) =
        if isMatchedIn (n - 1) b then 1 / (t - 1) else 1 / t := fun _ ↦ rfl
    simp_rw [hterm]
    split_ifs with hev
    · have hall : ∀ b : Fin (n - 1), isMatchedIn (n - 1) b := fun b ↦ by
        obtain ⟨q, hq⟩ := hev
        have hb_lt : b.1 < n - 1 := b.2
        dsimp [isMatchedIn]
        omega
      rw [Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> [rfl; exact absurd (hall b) ‹_›],
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    · have hex_one : (Finset.univ.filter fun b : Fin (n - 1) ↦ ¬ isMatchedIn (n - 1) b) =
          {⟨n - 2, by omega⟩} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        have hb_lt : b.1 < n - 1 := b.2
        have hodd : (n - 1) % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hev)
        dsimp [isMatchedIn]
        omega
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n - 1)))
        (fun b ↦ isMatchedIn (n - 1) b)
        (fun b ↦ if isMatchedIn (n - 1) b then 1 / (t - 1) else 1 / t)
      have hnot_sum : ∑ b ∈ Finset.univ.filter (fun b : Fin (n - 1) ↦ ¬ isMatchedIn (n - 1) b),
          (if isMatchedIn (n - 1) b then 1 / (t - 1) else 1 / t) = 1 / t := by
        have hmem : (⟨n - 2, by omega⟩ : Fin (n - 1)) ∈
            Finset.univ.filter (fun b : Fin (n - 1) ↦ ¬ isMatchedIn (n - 1) b) := by
          rw [hex_one]; exact Finset.mem_singleton_self _
        rw [hex_one, Finset.sum_singleton]
        split_ifs with h
        · exact absurd h (Finset.mem_filter.mp hmem).2
        · rfl
      have hyes_card : #(Finset.univ.filter (fun b : Fin (n - 1) ↦ isMatchedIn (n - 1) b)) =
          n - 2 := by
        have hc := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (n - 1))))
          (p := fun b : Fin (n - 1) ↦ isMatchedIn (n - 1) b)
        rw [hex_one, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
        omega
      have hyes_sum : ∑ b ∈ Finset.univ.filter (fun b : Fin (n - 1) ↦ isMatchedIn (n - 1) b),
          (if isMatchedIn (n - 1) b then 1 / (t - 1) else 1 / t) =
          ((n - 2 : ℕ) : ℝ) / (t - 1) := by
        have hcongr : ∀ b ∈ Finset.univ.filter (fun b : Fin (n - 1) ↦ isMatchedIn (n - 1) b),
            (if isMatchedIn (n - 1) b then 1 / (t - 1) else 1 / t) = 1 / (t - 1) :=
          fun b hb ↦ by split_ifs <;> [rfl; exact absurd (Finset.mem_filter.mp hb).2 ‹_›]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hyes_card, nsmul_eq_mul, mul_one_div]
      rw [← hpart, hyes_sum, hnot_sum]

/-- For `3 ≤ n`, `Real.sqrt n < (fnkGraph n 1).adjSpectralRadius`. -/
theorem sqrt_lt_adjSpectralRadius_fnkGraph_one {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (n : ℝ) < (fnkGraph n 1).adjSpectralRadius := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1_lt : 1 < Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < n))
  let G := fnkGraph n 1
  let s := Real.sqrt (n : ℝ)
  let v : Fin 1 ⊕ Fin (n - 1) → ℝ := fun
    | .inl _ => 1
    | .inr b => if isMatchedIn (n - 1) b then 1 / (s - 1) else 1 / s
  obtain ⟨hv_pos, hv_inr, hv_inl⟩ := fnkGraph_one_test_vector hn h1_lt
  obtain ⟨w, hw_pos, _, hw_eig⟩ :=
    (connected_fnkGraph (n := n) (le_refl 1)).exists_pos_unit_eigenvector_adjSpectralRadius
  have hdot_pos : 0 < w ⬝ᵥ v := by
    rw [dotProduct]
    exact Finset.sum_pos (fun i _ ↦ mul_pos (hw_pos i) (hv_pos i)) ⟨.inl 0, Finset.mem_univ _⟩
  have hdiff : (G.adjSpectralRadius - s) * (w ⬝ᵥ v) =
      w (.inl 0) * ((G.adjMatrix ℝ *ᵥ v) (.inl 0) - s) := by
    have hsym : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = G.adjSpectralRadius * (w ⬝ᵥ v) := by
      rw [(G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm, hw_eig, dotProduct_smul,
        smul_eq_mul, dotProduct_comm]
    rw [sub_mul, ← hsym]
    have hsum_diff : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) - s * (w ⬝ᵥ v) =
        ∑ i : Fin 1 ⊕ Fin (n - 1), w i * ((G.adjMatrix ℝ *ᵥ v) i - s * v i) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_diff, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    have hzero : ∑ b : Fin (n - 1),
        w (.inr b) * ((G.adjMatrix ℝ *ᵥ v) (.inr b) - s * v (.inr b)) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by rw [hv_inr b, sub_self, mul_zero]
    rw [hzero, add_zero]
    simp [v]
  have hpos_inl : 0 < (G.adjMatrix ℝ *ᵥ v) (.inl 0) - s := by
    rw [hv_inl]
    have hs_sq : s * s = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hs1 : 0 < s - 1 := by linarith
    split_ifs with hev
    · have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      have hid : ((n : ℝ) - 1) / (s - 1) - s = 1 := by
        field_simp [hs1.ne']; linarith [hs_sq]
      linarith
    · have hn4 : 4 ≤ n := by
        by_contra hlt
        have hn3 : n = 3 := by omega
        subst hn3
        exact hev (by decide)
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hcast]
      have hs0 : 0 < s := by linarith
      have hid : ((n : ℝ) - 2) / (s - 1) + 1 / s - s =
          ((n : ℝ) - s - 1) / (s * (s - 1)) := by
        field_simp [hs0.ne', hs1.ne']
        nlinarith [hs_sq]
      rw [hid]
      refine div_pos ?_ (mul_pos hs0 hs1)
      have hlt_sq : s < (n : ℝ) - 1 := by
        have hsq_lt : s ^ 2 < ((n : ℝ) - 1) ^ 2 := by
          rw [sq, hs_sq]
          have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
          nlinarith
        have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        nlinarith [hs0]
      linarith
  have hmul_pos : 0 < (G.adjSpectralRadius - s) * (w ⬝ᵥ v) := by
    rw [hdiff]; exact mul_pos (hw_pos (.inl 0)) hpos_inl
  linarith [pos_of_mul_pos_left hmul_pos hdot_pos.le]

/-- For `3 ≤ n`, `λ₀ := (fnkGraph n 1).adjSpectralRadius` satisfies
`n - 1 - 1 / λ₀ ≤ λ₀ ^ 2 - λ₀`. -/
theorem adjSpectralRadius_sq_sub_adjSpectralRadius_fnkGraph_one {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) - 1 - 1 / (fnkGraph n 1).adjSpectralRadius ≤
      (fnkGraph n 1).adjSpectralRadius ^ 2 - (fnkGraph n 1).adjSpectralRadius := by
  have h1_lt : 1 < Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < n))
  let G := fnkGraph n 1
  let lam := G.adjSpectralRadius
  have hlam_gt : 1 < lam := h1_lt.trans (sqrt_lt_adjSpectralRadius_fnkGraph_one hn)
  have hlam0 : 0 < lam := by linarith
  have hlam1 : 0 < lam - 1 := by linarith
  let v : Fin 1 ⊕ Fin (n - 1) → ℝ := fun
    | .inl _ => 1
    | .inr b => if isMatchedIn (n - 1) b then 1 / (lam - 1) else 1 / lam
  obtain ⟨_, hv_inr, hv_inl⟩ := fnkGraph_one_test_vector hn hlam_gt
  obtain ⟨w, hw_pos, _, hw_eig⟩ :=
    (connected_fnkGraph (n := n) (le_refl 1)).exists_pos_unit_eigenvector_adjSpectralRadius
  have hsym : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = lam * (w ⬝ᵥ v) := by
    rw [(G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm, hw_eig, dotProduct_smul,
      smul_eq_mul, dotProduct_comm]
  have hdiff0 : w (.inl 0) * ((G.adjMatrix ℝ *ᵥ v) (.inl 0) - lam) = 0 := by
    have hsum : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) - lam * (w ⬝ᵥ v) =
        ∑ i : Fin 1 ⊕ Fin (n - 1), w i * ((G.adjMatrix ℝ *ᵥ v) i - lam * v i) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsym, sub_self, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at hsum
    have hzero : ∑ b : Fin (n - 1),
        w (.inr b) * ((G.adjMatrix ℝ *ᵥ v) (.inr b) - lam * v (.inr b)) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by rw [hv_inr b, sub_self, mul_zero]
    rw [hzero, add_zero] at hsum
    simpa [v] using hsum.symm
  have heq_inl : (G.adjMatrix ℝ *ᵥ v) (.inl 0) = lam := by
    have hsub := (mul_eq_zero.mp hdiff0).resolve_left (hw_pos (.inl 0)).ne'
    linarith
  rw [hv_inl] at heq_inl
  split_ifs at heq_inl with hev
  · have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast] at heq_inl
    have heq : (n : ℝ) - 1 = lam ^ 2 - lam := by
      have := (div_eq_iff hlam1.ne').mp heq_inl
      linarith
    have hinv : 0 < 1 / lam := by positivity
    linarith
  · have hn4 : 4 ≤ n := by
      by_contra hlt
      have hn3 : n = 3 := by omega
      subst hn3
      exact hev (by decide)
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hcast] at heq_inl
    have heq : lam ^ 2 - lam = (n : ℝ) - 1 - 1 / lam := by
      have hmul := congrArg (· * (lam * (lam - 1))) heq_inl
      have h1 : (((n : ℝ) - 2) / (lam - 1) + 1 / lam) * (lam * (lam - 1)) =
          ((n : ℝ) - 2) * lam + (lam - 1) := by
        field_simp [hlam0.ne', hlam1.ne']
      rw [h1] at hmul
      field_simp [hlam0.ne']
      nlinarith
    linarith

/-- For `3 ≤ k` and `n = k^2 - k + 1`, `(fnkGraph n 1).adjSpectralRadius = k`. -/
theorem adjSpectralRadius_fnkGraph_one_eq_of_moore {n k : ℕ} (hk : 3 ≤ k)
    (hn : n = k ^ 2 - k + 1) :
    (fnkGraph n 1).adjSpectralRadius = (k : ℝ) := by
  have hk_sq : k ≤ k ^ 2 := by nlinarith
  have hn3 : 3 ≤ n := by
    have : 7 ≤ k ^ 2 - k + 1 := by zify [hk, hk_sq]; nlinarith
    omega
  have hk1 : 1 ≤ k := by omega
  have hn1 : n - 1 = k * (k - 1) := by
    rw [hn, Nat.add_sub_cancel]; zify [hk1, hk_sq]; ring
  have heven : Even (n - 1) := by
    rw [hn1]
    rcases Nat.even_or_odd k with hk_ev | hk_odd
    · exact hk_ev.mul_right (k - 1)
    · exact (Nat.Odd.sub_odd hk_odd odd_one).mul_left k
  let H := fnkGraph n 1
  let lam := H.adjSpectralRadius
  have h1_lt : 1 < lam := by
    have h1 : 1 < Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < n))
    exact h1.trans (sqrt_lt_adjSpectralRadius_fnkGraph_one hn3)
  let v : Fin 1 ⊕ Fin (n - 1) → ℝ := fun
    | .inl _ => 1
    | .inr b => if isMatchedIn (n - 1) b then 1 / (lam - 1) else 1 / lam
  obtain ⟨_, hv_inr, hv_inl⟩ := fnkGraph_one_test_vector hn3 h1_lt
  obtain ⟨w, hw_pos, _, hw_eig⟩ :=
    (connected_fnkGraph (n := n) (le_refl 1)).exists_pos_unit_eigenvector_adjSpectralRadius
  have hsym : w ⬝ᵥ (H.adjMatrix ℝ *ᵥ v) = lam * (w ⬝ᵥ v) := by
    rw [(H.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm, hw_eig, dotProduct_smul,
      smul_eq_mul, dotProduct_comm]
  have hdiff0 : w (.inl 0) * ((H.adjMatrix ℝ *ᵥ v) (.inl 0) - lam) = 0 := by
    have hsum : w ⬝ᵥ (H.adjMatrix ℝ *ᵥ v) - lam * (w ⬝ᵥ v) =
        ∑ i : Fin 1 ⊕ Fin (n - 1), w i * ((H.adjMatrix ℝ *ᵥ v) i - lam * v i) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsym, sub_self, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at hsum
    have hzero : ∑ b : Fin (n - 1),
        w (.inr b) * ((H.adjMatrix ℝ *ᵥ v) (.inr b) - lam * v (.inr b)) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by rw [hv_inr b, sub_self, mul_zero]
    rw [hzero, add_zero] at hsum
    simpa [v] using hsum.symm
  have heq_inl : (H.adjMatrix ℝ *ᵥ v) (.inl 0) = lam := by
    have hsub := (mul_eq_zero.mp hdiff0).resolve_left (hw_pos (.inl 0)).ne'
    linarith
  rw [hv_inl] at heq_inl
  split_ifs at heq_inl
  have hlam1 : 0 < lam - 1 := by linarith
  have hmul : ((n - 1 : ℕ) : ℝ) = lam * (lam - 1) := by
    have := (div_eq_iff hlam1.ne').mp heq_inl; linarith
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    rw [hn1, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hfac : (lam - (k : ℝ)) * (lam + ((k : ℝ) - 1)) = 0 := by linarith
  have hpos_fac : 0 < lam + ((k : ℝ) - 1) := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos_fac.ne')

end FnkOneSpectrum

/-! ### 2. `C_4`-Free Structural Identities, Moore Impossibility, and Matching Embeddings -/

section C4FreeCore

/-- Common-neighbor bound `#(N(u) ∩ N(v)) ≤ 1` for distinct vertices in a `C_4`-free graph. -/
theorem card_inter_neighborFinset_le_one_of_free_c4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (cycleGraph 4).Free G) {u v : V}
    (huv : u ≠ v) :
    #(G.neighborFinset u ∩ G.neighborFinset v) ≤ 1 :=
  free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp hfree huv

/-- Every vertex at distance `2` from `y` in a `C_4`-free graph has a unique common neighbor with
`y`. -/
theorem card_inter_neighborFinset_distLayer_two_eq_one_of_free_c4 {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (cycleGraph 4).Free G)
    {y w : V} (hw : w ∈ distLayer G y 2) :
    #(G.neighborFinset y ∩ G.neighborFinset w) = 1 := by
  rw [mem_distLayer] at hw
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe (k := 2) (by simpa using hw)
  have hyw : y ≠ w := by intro h; subst h; simp at hw
  have hle := card_inter_neighborFinset_le_one_of_free_c4 hfree hyw
  have hge : 1 ≤ #(G.neighborFinset y ∩ G.neighborFinset w) := by
    cases p with
    | nil => simp at hp
    | @cons _ u _ hyu p' =>
      cases p' with
      | nil => simp at hp
      | @cons _ z _ huz p'' =>
        cases p'' with
        | nil =>
          exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset y u).mpr hyu, (G.mem_neighborFinset w u).mpr huz.symm⟩⟩
        | cons _ _ => simp at hp
  omega

/-- Spectral radius upper bound `λ(G)^2 ≤ 2 * (n - 1)` for every nonempty finite `C_4`-free
graph `G`. -/
theorem adjSpectralRadius_sq_le_two_mul_card_sub_one_of_free_c4 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (cycleGraph 4).Free G)
    (hn : 1 ≤ Fintype.card V) :
    G.adjSpectralRadius ^ 2 ≤ 2 * ((Fintype.card V : ℝ) - 1) := by
  classical
  have hdeg : ∀ y : V, ∑ u ∈ G.neighborFinset y, G.degree u ≤ 2 * (Fintype.card V - 1) := by
    intro y
    let N₁ := G.neighborFinset y
    let N₂ := distLayer G y 2
    have hdisj : Disjoint N₁ N₂ := by
      dsimp only [N₁, N₂]
      rw [← distLayer_one_eq_neighborFinset]
      exact pairwise_disjoint_distLayer G y (by decide : 1 ≠ 2)
    have hsub_deg : ∀ u ∈ N₁, G.degree u - 1 = degIn G N₁ u + degIn G N₂ u := by
      intro u hu
      have hyu : G.Adj y u := (G.mem_neighborFinset y u).mp hu
      have hsplit : G.neighborFinset u =
          insert y ((N₁ ∩ G.neighborFinset u) ∪ (N₂ ∩ G.neighborFinset u)) := by
        ext w
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, G.mem_neighborFinset,
          N₁, N₂, mem_distLayer]
        constructor
        · intro huw
          by_cases hwy : w = y
          · exact Or.inl hwy
          · by_cases hyw : G.Adj y w
            · exact Or.inr (Or.inl ⟨hyw, huw⟩)
            · refine Or.inr (Or.inr ⟨?_, huw⟩)
              have hle : G.edist y w ≤ 2 := by
                have := (Walk.cons hyu (Walk.cons huw .nil)).edist_le; simpa using this
              have h0 : G.edist y w ≠ 0 := by rwa [ne_eq, edist_eq_zero_iff, eq_comm]
              have h1 : G.edist y w ≠ 1 := by rwa [ne_eq, edist_eq_one_iff_adj]
              cases hed : G.edist y w with
              | top => rw [hed] at hle; simp at hle
              | coe d =>
                have hd : d ≤ 2 := by simpa [hed] using hle
                have hd0 : d ≠ 0 := fun h ↦ h0 (by simp [hed, h])
                have hd1 : d ≠ 1 := fun h ↦ h1 (by simp [hed, h])
                exact congrArg Nat.cast (by omega : d = 2)
        · rintro (rfl | ⟨_, huw⟩ | ⟨_, huw⟩) <;> [exact hyu.symm; exact huw; exact huw]
      have hyN₁ : y ∉ N₁ := by simp [N₁]
      have hyN₂ : y ∉ N₂ := by simp [N₂]
      rw [← G.card_neighborFinset_eq_degree u, hsplit,
        Finset.card_insert_of_notMem (by simp [hyN₁, hyN₂]),
        Finset.card_union_of_disjoint
          (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj),
        Nat.add_sub_cancel, degIn_def, degIn_def]
    have hsum_sub : ∑ u ∈ N₁, (G.degree u - 1) ≤ #N₁ + #N₂ := by
      rw [Finset.sum_congr rfl hsub_deg, Finset.sum_add_distrib]
      have h1 : ∑ u ∈ N₁, degIn G N₁ u ≤ #N₁ := by
        refine (Finset.sum_le_sum fun u hu ↦ ?_).trans
          (by rw [Finset.sum_const, smul_eq_mul, mul_one])
        rw [degIn_def]
        exact card_inter_neighborFinset_le_one_of_free_c4 hfree
          (G.ne_of_adj ((G.mem_neighborFinset y u).mp hu))
      have h2 : ∑ u ∈ N₁, degIn G N₂ u = #N₂ := by
        simp only [degIn_def]
        have hswap : ∑ u ∈ N₁, #(N₂ ∩ G.neighborFinset u) =
            ∑ w ∈ N₂, #(N₁ ∩ G.neighborFinset w) := by
          simp_rw [Finset.card_eq_sum_ones]
          have hL : ∀ u ∈ N₁, ∑ _x ∈ N₂ ∩ G.neighborFinset u, 1 =
              ∑ w ∈ N₂, if G.Adj u w then 1 else 0 := fun u _ ↦ by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext w; simp [G.mem_neighborFinset]) fun _ _ ↦ rfl
          have hR : ∀ w ∈ N₂, ∑ _x ∈ N₁ ∩ G.neighborFinset w, 1 =
              ∑ u ∈ N₁, if G.Adj u w then 1 else 0 := fun w _ ↦ by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr
              (by ext u; simp [G.mem_neighborFinset, G.adj_comm]) fun _ _ ↦ rfl
          rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
        rw [hswap]
        calc ∑ w ∈ N₂, #(N₁ ∩ G.neighborFinset w)
            = ∑ _w ∈ N₂, 1 := Finset.sum_congr rfl fun w hw ↦
                card_inter_neighborFinset_distLayer_two_eq_one_of_free_c4 hfree hw
          _ = #N₂ := by simp
      omega
    have hcard_le : #N₁ + #N₂ ≤ Fintype.card V - 1 := by
      have hyN₁ : y ∉ N₁ := by simp [N₁]
      have hyN₂ : y ∉ N₂ := by simp [N₂]
      have hsub : N₁ ∪ N₂ ⊆ Finset.univ.erase y := fun x hx ↦ by
        rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ _⟩
        rintro rfl
        rcases Finset.mem_union.mp hx with h | h
        · exact hyN₁ h
        · exact hyN₂ h
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ y),
        Finset.card_univ] at this
      exact this
    have hpos_sum : ∑ u ∈ N₁, G.degree u = (∑ u ∈ N₁, (G.degree u - 1)) + #N₁ := by
      have hpos : ∀ u ∈ N₁, G.degree u = (G.degree u - 1) + 1 := fun u hu ↦ by
        have := (G.degree_pos_iff_exists_adj u).mpr ⟨y, ((G.mem_neighborFinset y u).mp hu).symm⟩
        omega
      rw [Finset.sum_congr rfl hpos, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hN1_eq : #N₁ = G.degree y := G.card_neighborFinset_eq_degree y
    dsimp only [N₁] at hpos_sum hsum_sub
    rw [hN1_eq] at hpos_sum hsum_sub
    omega
  have hreal : G.adjSpectralRadius ^ 2 ≤ ((2 * (Fintype.card V - 1) : ℕ) : ℝ) :=
    G.adjSpectralRadius_sq_le_of_sum_degree_neighborFinset_le_nat hdeg
  rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn, Nat.cast_one] at hreal

/-- Exact eigenvector identity for `(λ^2 - λ) * x y` in a `C_4`-free graph. -/
theorem c4_free_eigenvector_sq_sub_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (cycleGraph 4).Free G)
    {x : V → ℝ} (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (y : V) :
    let N₁ := G.neighborFinset y
    let N₁_iso := N₁.filter fun u ↦ #(N₁ ∩ G.neighborFinset u) = 0
    let N₂ := distLayer G y 2
    (G.adjSpectralRadius ^ 2 - G.adjSpectralRadius) * x y =
      (G.degree y : ℝ) * x y - ∑ u ∈ N₁_iso, x u + ∑ w ∈ N₂, x w := by
  intro N₁ N₁_iso N₂
  set lam := G.adjSpectralRadius
  have hrow : ∀ v : V, lam * x v = ∑ u ∈ G.neighborFinset v, x u := fun v ↦
    adjSpectralRadius_mul_apply_eq_sum_neighborFinset hx_eig v
  have hlam2 : lam ^ 2 * x y = ∑ u ∈ N₁, ∑ w ∈ G.neighborFinset u, x w := by
    rw [sq, mul_assoc, hrow y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ hrow u
  have hdisj : Disjoint N₁ N₂ := by
    dsimp only [N₁, N₂]
    rw [← distLayer_one_eq_neighborFinset]
    exact pairwise_disjoint_distLayer G y (by decide : 1 ≠ 2)
  have hsplit_u : ∀ u ∈ N₁, ∑ w ∈ G.neighborFinset u, x w =
      x y + ∑ w ∈ N₁ ∩ G.neighborFinset u, x w + ∑ w ∈ N₂ ∩ G.neighborFinset u, x w := by
    intro u hu
    have hyu : G.Adj y u := (G.mem_neighborFinset y u).mp hu
    have hsplit : G.neighborFinset u =
        insert y ((N₁ ∩ G.neighborFinset u) ∪ (N₂ ∩ G.neighborFinset u)) := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, G.mem_neighborFinset,
        N₁, N₂, mem_distLayer]
      constructor
      · intro huw
        by_cases hwy : w = y
        · exact Or.inl hwy
        · by_cases hyw : G.Adj y w
          · exact Or.inr (Or.inl ⟨hyw, huw⟩)
          · refine Or.inr (Or.inr ⟨?_, huw⟩)
            have hle : G.edist y w ≤ 2 := by
              have := (Walk.cons hyu (Walk.cons huw .nil)).edist_le; simpa using this
            have h0 : G.edist y w ≠ 0 := by rwa [ne_eq, edist_eq_zero_iff, eq_comm]
            have h1 : G.edist y w ≠ 1 := by rwa [ne_eq, edist_eq_one_iff_adj]
            cases hed : G.edist y w with
            | top => rw [hed] at hle; simp at hle
            | coe d =>
              have hd : d ≤ 2 := by simpa [hed] using hle
              have hd0 : d ≠ 0 := fun h ↦ h0 (by simp [hed, h])
              have hd1 : d ≠ 1 := fun h ↦ h1 (by simp [hed, h])
              exact congrArg Nat.cast (by omega : d = 2)
      · rintro (rfl | ⟨_, huw⟩ | ⟨_, huw⟩) <;> [exact hyu.symm; exact huw; exact huw]
    have hyN₁ : y ∉ N₁ := by simp [N₁]
    have hyN₂ : y ∉ N₂ := by simp [N₂]
    conv_lhs => rw [hsplit]
    rw [Finset.sum_insert (by simp [hyN₁, hyN₂]),
      Finset.sum_union (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj),
      add_assoc]
  rw [Finset.sum_congr rfl hsplit_u, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, G.card_neighborFinset_eq_degree y, nsmul_eq_mul] at hlam2
  have hN1_sum : ∑ u ∈ N₁, ∑ w ∈ N₁ ∩ G.neighborFinset u, x w =
      ∑ u ∈ N₁ \ N₁_iso, x u := by
    have hL : ∀ u ∈ N₁, ∑ w ∈ N₁ ∩ G.neighborFinset u, x w =
        ∑ w ∈ N₁, if G.Adj u w then x w else 0 := fun u _ ↦ by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext w; simp [G.mem_neighborFinset]) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    have hR : ∀ w ∈ N₁, (∑ u ∈ N₁, if G.Adj u w then x w else 0) =
        (#(N₁ ∩ G.neighborFinset w) : ℝ) * x w := fun w _ ↦ by
      calc ∑ u ∈ N₁, (if G.Adj u w then x w else 0)
          = ∑ u ∈ N₁, (if u ∈ G.neighborFinset w then x w else 0) :=
            Finset.sum_congr rfl fun u _ ↦ by simp only [G.mem_neighborFinset, G.adj_comm]
        _ = ∑ _u ∈ N₁ ∩ G.neighborFinset w, x w := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
        _ = (#(N₁ ∩ G.neighborFinset w) : ℝ) * x w := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hR]
    have hsplit_iso : ∑ w ∈ N₁, (#(N₁ ∩ G.neighborFinset w) : ℝ) * x w =
        ∑ w ∈ N₁_iso, (#(N₁ ∩ G.neighborFinset w) : ℝ) * x w +
          ∑ w ∈ N₁ \ N₁_iso, (#(N₁ ∩ G.neighborFinset w) : ℝ) * x w := by
      rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ N₁)]
    rw [hsplit_iso]
    have h0 : ∑ w ∈ N₁_iso, (#(N₁ ∩ G.neighborFinset w) : ℝ) * x w = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by simp [(Finset.mem_filter.mp hw).2]
    have h1 : ∑ w ∈ N₁ \ N₁_iso, (#(N₁ ∩ G.neighborFinset w) : ℝ) * x w =
        ∑ w ∈ N₁ \ N₁_iso, x w := Finset.sum_congr rfl fun w hw ↦ by
      have hne0 : #(N₁ ∩ G.neighborFinset w) ≠ 0 := fun h0' ↦
        (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, h0'⟩)
      have hle1 : #(N₁ ∩ G.neighborFinset w) ≤ 1 :=
        card_inter_neighborFinset_le_one_of_free_c4 hfree
          (G.ne_of_adj ((G.mem_neighborFinset y w).mp (Finset.mem_sdiff.mp hw).1))
      have heq1 : #(N₁ ∩ G.neighborFinset w) = 1 := by omega
      simp [heq1]
    rw [h0, zero_add, h1]
  have hN2_sum : ∑ u ∈ N₁, ∑ w ∈ N₂ ∩ G.neighborFinset u, x w = ∑ w ∈ N₂, x w := by
    have hL : ∀ u ∈ N₁, ∑ w ∈ N₂ ∩ G.neighborFinset u, x w =
        ∑ w ∈ N₂, if G.Adj u w then x w else 0 := fun u _ ↦ by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext w; simp [G.mem_neighborFinset]) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    calc ∑ u ∈ N₁, (if G.Adj u w then x w else 0)
        = ∑ u ∈ N₁, (if u ∈ G.neighborFinset w then x w else 0) :=
          Finset.sum_congr rfl fun u _ ↦ by simp only [G.mem_neighborFinset, G.adj_comm]
      _ = ∑ _u ∈ N₁ ∩ G.neighborFinset w, x w := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
      _ = x w := by
          rw [Finset.sum_const, card_inter_neighborFinset_distLayer_two_eq_one_of_free_c4 hfree hw,
            nsmul_eq_mul, Nat.cast_one, one_mul]
  have hlam1 : lam * x y = ∑ u ∈ N₁_iso, x u + ∑ u ∈ N₁ \ N₁_iso, x u := by
    rw [hrow y, add_comm, Finset.sum_sdiff (Finset.filter_subset _ N₁)]
  rw [hN1_sum, hN2_sum] at hlam2
  linarith

/-- Layer-deficit bound in a `C_4`-free graph from `(n - 1) - E ≤ (λ^2 - λ) * x y`. -/
theorem c4_free_layer_deficit_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (cycleGraph 4).Free G)
    {x : V → ℝ} (hx_le : ∀ v, x v ≤ 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (y : V) {E : ℝ}
    (hE : (Fintype.card V : ℝ) - 1 - E ≤
      (G.adjSpectralRadius ^ 2 - G.adjSpectralRadius) * x y) :
    let N₁ := G.neighborFinset y
    let N₁_iso := N₁.filter fun u ↦ #(N₁ ∩ G.neighborFinset u) = 0
    let N₂ := distLayer G y 2
    let N₃ := Finset.univ \ (insert y (N₁ ∪ N₂))
    (#N₃ : ℝ) + (∑ u ∈ N₁_iso, x u) + ∑ w ∈ N₂, (1 - x w) ≤ E := by
  intro N₁ N₁_iso N₂ N₃
  have hid := c4_free_eigenvector_sq_sub_eq hfree hx_eig y
  have hdeg_le : (G.degree y : ℝ) * x y ≤ (G.degree y : ℝ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) (hx_le y)
  have hdisj : Disjoint N₁ N₂ := by
    dsimp only [N₁, N₂]
    rw [← distLayer_one_eq_neighborFinset]
    exact pairwise_disjoint_distLayer G y (by decide : 1 ≠ 2)
  have hy_not : y ∉ N₁ ∪ N₂ := by
    have hy1 : y ∉ N₁ := by simp [N₁]
    have hy2 : y ∉ N₂ := by simp [N₂]
    simp [hy1, hy2]
  have hcard_part : Fintype.card V = 1 + G.degree y + #N₂ + #N₃ := by
    have hsub : insert y (N₁ ∪ N₂) ⊆ Finset.univ := Finset.subset_univ _
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_univ, Finset.card_insert_of_notMem hy_not,
      Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree y] at h1
    change #N₃ + (G.degree y + #N₂ + 1) = Fintype.card V at h1
    omega
  have hcardR : (Fintype.card V : ℝ) - 1 = (G.degree y : ℝ) + (#N₂ : ℝ) + (#N₃ : ℝ) := by
    have : Fintype.card V - 1 = G.degree y + #N₂ + #N₃ := by omega
    have hV1 : 1 ≤ Fintype.card V := by omega
    have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [Nat.cast_sub hV1, Nat.cast_one]
    rw [← hcast]
    exact_mod_cast this
  have hsum_one : ∑ w ∈ N₂, (1 - x w) = (#N₂ : ℝ) - ∑ w ∈ N₂, x w := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- No `k`-regular `C_4`-free graph on `k^2 - k + 1` vertices exists for `3 ≤ k`
(Friendship / Moore impossibility). -/
theorem no_k_regular_moore_c4_free {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (cycleGraph 4).Free G)
    {k : ℕ} (hk3 : 3 ≤ k) (hreg : G.IsRegularOfDegree k)
    (hcard : Fintype.card V = k ^ 2 - k + 1) : False := by
  classical
  let A := G.adjMatrix ℝ
  have hA2_off : ∀ u v : V, u ≠ v → (A * A) u v ≤ 1 := fun u v huv ↦ by
    have heq : (A * A) u v = (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) := by
      rw [Matrix.mul_apply]
      have hterm : ∀ w : V, A u w * A w v =
          if w ∈ G.neighborFinset u ∩ G.neighborFinset v then 1 else 0 := fun w ↦ by
        simp only [A, adjMatrix_apply, Finset.mem_inter, G.mem_neighborFinset]
        by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w <;>
          simp [h1, h2, G.adj_comm w v]
      simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [heq]
    exact_mod_cast card_inter_neighborFinset_le_one_of_free_c4 hfree huv
  have hA2_diag : ∀ u : V, (A * A) u u = (k : ℝ) := fun u ↦ by
    rw [Matrix.mul_apply]
    have hterm : ∀ w : V, A u w * A w u = if w ∈ G.neighborFinset u then 1 else 0 := fun w ↦ by
      simp only [A, adjMatrix_apply, G.mem_neighborFinset]
      by_cases h1 : G.Adj u w <;> simp [h1, G.adj_comm w u]
    simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      G.card_neighborFinset_eq_degree, hreg u]
  have hA2_row : ∀ u : V, ∑ v : V, (A * A) u v = (k : ℝ) ^ 2 := fun u ↦ by
    have h1 : A *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ (k : ℝ) := by
      ext w
      rw [adjMatrix_mulVec_apply, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
        mul_one, hreg w]
    have h2 : ∑ v : V, (A * A) u v = ((A * A) *ᵥ (fun _ ↦ (1 : ℝ))) u := by
      simp [Matrix.mulVec, dotProduct]
    rw [h2, ← Matrix.mulVec_mulVec, h1, adjMatrix_mulVec_apply, Finset.sum_const,
      G.card_neighborFinset_eq_degree, nsmul_eq_mul, hreg u, sq]
  have hA2_eq_one : ∀ u v : V, u ≠ v → (A * A) u v = 1 := fun u v huv ↦ by
    have hsum_er : ∑ w ∈ Finset.univ.erase u, (A * A) u w =
        ((k ^ 2 - k : ℕ) : ℝ) := by
      have hadd := Finset.add_sum_erase Finset.univ (fun w ↦ (A * A) u w) (Finset.mem_univ u)
      rw [hA2_diag u, hA2_row u] at hadd
      have hkk : k ≤ k ^ 2 := by nlinarith
      rw [Nat.cast_sub hkk]; push_cast; linarith
    have hcard_er : (#(Finset.univ.erase u) : ℝ) = ((k ^ 2 - k : ℕ) : ℝ) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
      exact_mod_cast (by omega : k ^ 2 - k + 1 - 1 = k ^ 2 - k)
    have hdiff_zero : ∑ w ∈ Finset.univ.erase u, (1 - (A * A) u w) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_er, hsum_er,
        sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun w hw ↦
      sub_nonneg.mpr (hA2_off u w (Finset.mem_erase.mp hw).1.symm)).mp hdiff_zero
      v (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
    linarith
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  let b := hH.eigenvectorBasis
  let μ := hH.eigenvalues
  let j : V → ℝ := fun _ ↦ 1
  let jE : EuclideanSpace ℝ V := WithLp.toLp 2 j
  let S : V → ℝ := fun i ↦ ∑ v : V, b i v
  have hS_inner : ∀ i : V, S i = inner ℝ jE (b i) := fun i ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun v _ ↦ by simp [jE, j]
  have hS_sq_sum : ∑ i : V, S i ^ 2 = (Fintype.card V : ℝ) := by
    have hp := OrthonormalBasis.sum_inner_mul_inner b jE jE
    have hinner_j : inner ℝ jE jE = (Fintype.card V : ℝ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      simp [jE, j]
    rw [hinner_j] at hp
    rw [← hp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hS_inner i, real_inner_comm (b i) jE, sq]
  have hAb : ∀ i : V, A *ᵥ ⇑(b i) = μ i • ⇑(b i) := fun i ↦ hH.mulVec_eigenvectorBasis i
  have hA2b : ∀ i : V, (μ i ^ 2 - ((k : ℝ) - 1)) • ⇑(b i) = S i • j := fun i ↦ by
    ext u
    have hlhs : ((A * A) *ᵥ ⇑(b i)) u = μ i ^ 2 * b i u := by
      rw [← Matrix.mulVec_mulVec, hAb i, Matrix.mulVec_smul, hAb i, smul_smul, sq,
        Pi.smul_apply, smul_eq_mul]
    have hrhs : ((A * A) *ᵥ ⇑(b i)) u = ((k : ℝ) - 1) * b i u + S i := by
      rw [Matrix.mulVec, dotProduct]
      have hterm : ∀ v : V, (A * A) u v * b i v =
          (if v = u then ((k : ℝ) - 1) * b i v else 0) + b i v := fun v ↦ by
        by_cases hvu : v = u
        · rw [hvu]; simp only [ite_true]; rw [hA2_diag u]; ring
        · simp only [hvu, ite_false]; rw [hA2_eq_one u v (Ne.symm hvu)]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    change ((μ i ^ 2 - ((k : ℝ) - 1)) * b i u) = S i * j u
    simp only [j, mul_one]
    linarith
  have hSi_zero_eig : ∀ i : V, S i = 0 → μ i ^ 2 = (k : ℝ) - 1 := fun i hi ↦ by
    have h := hA2b i
    rw [hi, zero_smul] at h
    have hne : (⇑(b i) : V → ℝ) ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (b.orthonormal.ne_zero i)
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hne)
  have hSi_ne_eig : ∀ i : V, S i ≠ 0 → μ i = (k : ℝ) ∧ S i ^ 2 = (Fintype.card V : ℝ) := by
    intro i hi
    have hAj : A *ᵥ j = (k : ℝ) • j := by
      ext u; rw [adjMatrix_mulVec_apply]; simp [j, hreg u]
    have hdot_k : (k : ℝ) * S i = μ i * S i := by
      have hsym := (G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm (x := j) (y := ⇑(b i))
      rw [hAj, hAb i, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hsym
      have hjb : j ⬝ᵥ ⇑(b i) = S i := by simp [dotProduct, j, S]
      rw [hjb, dotProduct_comm, hjb] at hsym
      exact hsym.symm
    have hμk : μ i = (k : ℝ) := mul_right_cancel₀ hi hdot_k.symm
    have h := hA2b i
    rw [hμk] at h
    have hdot := congrArg (fun v : V → ℝ ↦ ⇑(b i) ⬝ᵥ v) h
    have hb1 : (⇑(b i) : V → ℝ) ⬝ᵥ ⇑(b i) = 1 := by
      have hnorm : inner ℝ (b i) (b i) = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hnorm
    have hbj : (⇑(b i) : V → ℝ) ⬝ᵥ j = S i := by simp [dotProduct, j, S]
    simp only [dotProduct_smul, smul_eq_mul, hb1, hbj, mul_one] at hdot
    have hk_le : k ≤ k ^ 2 := by nlinarith
    have hcast : (Fintype.card V : ℝ) = (k : ℝ) ^ 2 - ((k : ℝ) - 1) := by
      rw [hcard, Nat.cast_add, Nat.cast_sub hk_le, Nat.cast_pow, Nat.cast_one]
      ring
    exact ⟨hμk, by linarith⟩
  have h_exists_ne : ∃ i₀ : V, S i₀ ≠ 0 := by
    by_contra! hall
    have h0 : ∑ i : V, S i ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    rw [h0] at hS_sq_sum
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (by rw [hcard]; nlinarith : 0 < Fintype.card V)
    linarith
  obtain ⟨i₀, hi₀⟩ := h_exists_ne
  obtain ⟨hμ₀, hS₀_sq⟩ := hSi_ne_eig i₀ hi₀
  have h_uniq : ∀ i : V, i ≠ i₀ → S i = 0 := fun i hne ↦ by
    by_contra hi
    have hSi_sq := (hSi_ne_eig i hi).2
    have hle : S i₀ ^ 2 + S i ^ 2 ≤ ∑ j' : V, S j' ^ 2 := by
      have hpair : ({i₀, i} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j' : V ↦ S j' ^ 2) hpair
        fun _ _ _ ↦ sq_nonneg _
      rwa [Finset.sum_pair hne.symm] at hsum
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (by rw [hcard]; nlinarith : 0 < Fintype.card V)
    linarith
  have htr0 : ∑ i : V, μ i = 0 := by
    simpa [A, G.trace_adjMatrix ℝ] using hH.trace_eq_sum_eigenvalues.symm
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    linarith
  let r := Real.sqrt ((k : ℝ) - 1)
  let posSet := (Finset.univ.erase i₀).filter fun i ↦ μ i = r
  let negSet := (Finset.univ.erase i₀).filter fun i ↦ μ i = -r
  have hdisj_pn : Disjoint posSet negSet := by
    rw [Finset.disjoint_left]
    intro i hp hn
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hn).2
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hk1_pos
    linarith
  have hunion_pn : posSet ∪ negSet = Finset.univ.erase i₀ := by
    ext i; simp only [posSet, negSet, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hi
      have hsq : μ i ^ 2 = r ^ 2 := by
        rw [hSi_zero_eig i (h_uniq i hi.1), Real.sq_sqrt hk1_pos.le]
      rcases eq_or_eq_neg_of_sq_eq_sq (μ i) r hsq with h | h <;> [left; right] <;> exact ⟨hi, h⟩
  have hsum_er : ∑ i ∈ Finset.univ.erase i₀, μ i = ((#posSet : ℤ) - (#negSet : ℤ)) * r := by
    rw [← hunion_pn, Finset.sum_union hdisj_pn]
    have hp : ∑ i ∈ posSet, μ i = (#posSet : ℝ) * r := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        nsmul_eq_mul]
    have hn : ∑ i ∈ negSet, μ i = -((#negSet : ℝ) * r) := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        nsmul_eq_mul, mul_neg]
    rw [hp, hn]
    push_cast; ring
  have hsplit_tr := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ i₀)
  rw [hμ₀, hsum_er, htr0] at hsplit_tr
  have hsq_r : ((((#posSet : ℤ) - (#negSet : ℤ)) * r : ℝ)) ^ 2 = (-(k : ℝ)) ^ 2 := by
    have : (((#posSet : ℤ) - (#negSet : ℤ)) : ℝ) * r = -(k : ℝ) := by linarith
    rw [this]
  rw [mul_pow, Real.sq_sqrt hk1_pos.le, neg_sq] at hsq_r
  have hint : ((#posSet : ℤ) - (#negSet : ℤ)) ^ 2 * ((k : ℤ) - 1) = (k : ℤ) ^ 2 := by
    exact_mod_cast hsq_r
  have hdvd : ((k : ℤ) - 1) ∣ (k : ℤ) ^ 2 := ⟨((#posSet : ℤ) - (#negSet : ℤ)) ^ 2, by linarith⟩
  have hdvd1 : ((k : ℤ) - 1) ∣ 1 := by
    have hrem : (1 : ℤ) = (k : ℤ) ^ 2 - ((k : ℤ) - 1) * ((k : ℤ) + 1) := by ring
    conv_rhs => rw [hrem]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  have hk2 : (2 : ℤ) ≤ (k : ℤ) - 1 := by omega
  have hle1 : (k : ℤ) - 1 ≤ 1 := Int.le_of_dvd zero_lt_one hdvd1
  omega

private lemma exists_equiv_le_maxMatchingGraph_of_degree_le_one_aux {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (m : ℕ) (S : Finset V), #S = m →
      (∀ u ∈ S, #(S ∩ G.neighborFinset u) ≤ 1) →
      ∃ e : S ≃ Fin m, ∀ u v : S, G.Adj u.1 v.1 → (maxMatchingGraph m).Adj (e u) (e v) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro S hm hdeg
    by_cases hadj_ex : ∃ u ∈ S, ∃ v ∈ S, G.Adj u v
    · obtain ⟨u, huS, v, hvS, huv⟩ := hadj_ex
      have hne_uv : u ≠ v := G.ne_of_adj huv
      have hm2 : 2 ≤ m := by
        have hpair : ({u, v} : Finset V) ⊆ S := Finset.insert_subset huS
          (Finset.singleton_subset_iff.mpr hvS)
        have := Finset.card_le_card hpair
        rw [Finset.card_pair hne_uv, hm] at this
        exact this
      let S' := (S.erase u).erase v
      have hv_in_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨hne_uv.symm, hvS⟩
      have hS'_card : #S' = m - 2 := by
        rw [Finset.card_erase_of_mem hv_in_er, Finset.card_erase_of_mem huS, hm]
        omega
      have hS'_deg : ∀ w ∈ S', #(S' ∩ G.neighborFinset w) ≤ 1 := fun w hw ↦ by
        have hsub : S' ∩ G.neighborFinset w ⊆ S ∩ G.neighborFinset w :=
          Finset.inter_subset_inter_right
            ((Finset.erase_subset v (S.erase u)).trans (Finset.erase_subset u S))
        exact (Finset.card_le_card hsub).trans
          (hdeg w (Finset.erase_subset u S (Finset.erase_subset v (S.erase u) hw)))
      obtain ⟨e', he'⟩ := ih (m - 2) (by omega) S' hS'_card hS'_deg
      have hno_u : ∀ w ∈ S', ¬ G.Adj u w := fun w hw huw ↦ by
        have hwS : w ∈ S := Finset.erase_subset _ _ (Finset.erase_subset _ _ hw)
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hpair : ({v, w} : Finset V) ⊆ S ∩ G.neighborFinset u := by
          intro x hx; rcases Finset.mem_insert.mp hx with hxv | hx
          · rw [hxv]; exact Finset.mem_inter.mpr ⟨hvS, (G.mem_neighborFinset u v).mpr huv⟩
          · rw [Finset.mem_singleton.mp hx]
            exact Finset.mem_inter.mpr ⟨hwS, (G.mem_neighborFinset u w).mpr huw⟩
        have := (Finset.card_le_card hpair).trans (hdeg u huS)
        rw [Finset.card_pair hwv.symm] at this
        omega
      have hno_v : ∀ w ∈ S', ¬ G.Adj v w := fun w hw hvw ↦ by
        have hwS : w ∈ S := Finset.erase_subset _ _ (Finset.erase_subset _ _ hw)
        have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.erase_subset _ _ hw)).1
        have hpair : ({u, w} : Finset V) ⊆ S ∩ G.neighborFinset v := by
          intro x hx; rcases Finset.mem_insert.mp hx with hxu | hx
          · rw [hxu]; exact Finset.mem_inter.mpr ⟨huS, (G.mem_neighborFinset v u).mpr huv.symm⟩
          · rw [Finset.mem_singleton.mp hx]
            exact Finset.mem_inter.mpr ⟨hwS, (G.mem_neighborFinset v w).mpr hvw⟩
        have := (Finset.card_le_card hpair).trans (hdeg v hvS)
        rw [Finset.card_pair hwu.symm] at this
        omega
      let toF : S → Fin m := fun x ↦
        if hx_u : x.1 = u then ⟨0, by omega⟩
        else if hx_v : x.1 = v then ⟨1, by omega⟩
        else
          have hx' : x.1 ∈ S' := Finset.mem_erase.mpr ⟨hx_v, Finset.mem_erase.mpr ⟨hx_u, x.2⟩⟩
          ⟨(e' ⟨x.1, hx'⟩).1 + 2, by have := (e' ⟨x.1, hx'⟩).2; omega⟩
      let invF : Fin m → S := fun j ↦
        if hj0 : j.1 = 0 then ⟨u, huS⟩
        else if hj1 : j.1 = 1 then ⟨v, hvS⟩
        else
          let x := e'.symm ⟨j.1 - 2, by have := j.2; omega⟩
          ⟨x.1, Finset.erase_subset _ _ (Finset.erase_subset _ _ x.2)⟩
      have hto_u : ∀ x : S, x.1 = u → (toF x).1 = 0 := fun x hx ↦ by
        simp only [toF, hx, ↓reduceDIte]
      have hto_v : ∀ x : S, x.1 = v → (toF x).1 = 1 := fun x hx ↦ by
        simp only [toF, hx, hne_uv.symm, ↓reduceDIte]
      have hto_rest : ∀ (x : S) (h1 : x.1 ≠ u) (h2 : x.1 ≠ v) (hx' : x.1 ∈ S'),
          (toF x).1 = (e' ⟨x.1, hx'⟩).1 + 2 := fun x h1 h2 hx' ↦ by
        simp only [toF, h1, h2, ↓reduceDIte]
      have hinv_0 : ∀ j : Fin m, j.1 = 0 → (invF j).1 = u := fun j hj ↦ by
        simp only [invF, hj, ↓reduceDIte]
      have hinv_1 : ∀ j : Fin m, j.1 = 1 → (invF j).1 = v := fun j hj ↦ by
        simp only [invF, hj, one_ne_zero, ↓reduceDIte]
      have hinv_rest : ∀ (j : Fin m) (hj0 : j.1 ≠ 0) (hj1 : j.1 ≠ 1),
          (invF j).1 = (e'.symm ⟨j.1 - 2, by have := j.2; omega⟩).1 := fun j hj0 hj1 ↦ by
        simp only [invF, hj0, hj1, ↓reduceDIte]
      refine ⟨⟨toF, invF, fun x ↦ ?_, fun j ↦ ?_⟩, fun x y hxy ↦ ?_⟩
      · refine Subtype.ext ?_
        by_cases h1 : x.1 = u
        · rw [hinv_0 _ (hto_u x h1), h1]
        · by_cases h2 : x.1 = v
          · rw [hinv_1 _ (hto_v x h2), h2]
          · have hx' : x.1 ∈ S' := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, x.2⟩⟩
            have h0 : (toF x).1 ≠ 0 := by rw [hto_rest x h1 h2 hx']; omega
            have h1' : (toF x).1 ≠ 1 := by rw [hto_rest x h1 h2 hx']; omega
            rw [hinv_rest (toF x) h0 h1']
            have hfin : (⟨(toF x).1 - 2, by have := (toF x).2; omega⟩ : Fin (m - 2)) =
                e' ⟨x.1, hx'⟩ := Fin.ext (by dsimp only; rw [hto_rest x h1 h2 hx']; omega)
            rw [hfin]
            exact congrArg Subtype.val (e'.left_inv ⟨x.1, hx'⟩)
      · refine Fin.ext ?_
        by_cases hj0 : j.1 = 0
        · rw [hto_u _ (hinv_0 j hj0), hj0]
        · by_cases hj1 : j.1 = 1
          · rw [hto_v _ (hinv_1 j hj1), hj1]
          · let y := e'.symm ⟨j.1 - 2, by have := j.2; omega⟩
            have hy_u : y.1 ≠ u := (Finset.mem_erase.mp (Finset.erase_subset _ _ y.2)).1
            have hy_v : y.1 ≠ v := (Finset.mem_erase.mp y.2).1
            have h1' : (invF j).1 ≠ u := by rw [hinv_rest j hj0 hj1]; exact hy_u
            have h2' : (invF j).1 ≠ v := by rw [hinv_rest j hj0 hj1]; exact hy_v
            have hy' : (invF j).1 ∈ S' :=
              Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1', (invF j).2⟩⟩
            rw [hto_rest (invF j) h1' h2' hy']
            have hsub : (⟨(invF j).1, hy'⟩ : S') = y := Subtype.ext (hinv_rest j hj0 hj1)
            have hr : (e' y).1 = j.1 - 2 := congrArg Fin.val (e'.right_inv ⟨j.1 - 2, by
              have := j.2; omega⟩)
            rw [hsub, hr]; omega
      · have hx_u : x.1 = u → y.1 = v := fun hxu ↦ by
          by_contra hyv
          have hy_u : y.1 ≠ u := fun h ↦ G.ne_of_adj hxy (hxu.trans h.symm)
          exact hno_u y.1 (Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hy_u, y.2⟩⟩)
            (hxu ▸ hxy)
        have hy_u : y.1 = u → x.1 = v := fun hyu ↦ by
          by_contra hxv
          have hx_u : x.1 ≠ u := fun h ↦ G.ne_of_adj hxy (h.trans hyu.symm)
          exact hno_u x.1 (Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hx_u, x.2⟩⟩)
            (hyu ▸ hxy.symm)
        have hx_v : x.1 = v → y.1 = u := fun hxv ↦ by
          by_contra hyu
          have hy_v : y.1 ≠ v := fun h ↦ G.ne_of_adj hxy (hxv.trans h.symm)
          exact hno_v y.1 (Finset.mem_erase.mpr ⟨hy_v, Finset.mem_erase.mpr ⟨hyu, y.2⟩⟩)
            (hxv ▸ hxy)
        have hy_v : y.1 = v → x.1 = u := fun hyv ↦ by
          by_contra hxu
          have hx_v : x.1 ≠ v := fun h ↦ G.ne_of_adj hxy (h.trans hyv.symm)
          exact hno_v x.1 (Finset.mem_erase.mpr ⟨hx_v, Finset.mem_erase.mpr ⟨hxu, x.2⟩⟩)
            (hyv ▸ hxy.symm)
        rw [maxMatchingGraph_adj, ne_eq, Fin.ext_iff]
        change (toF x).1 / 2 = (toF y).1 / 2 ∧ ¬ (toF x).1 = (toF y).1
        by_cases hxu : x.1 = u
        · have hyv : y.1 = v := hx_u hxu
          rw [hto_u x hxu, hto_v y hyv]; omega
        · by_cases hxv : x.1 = v
          · have hyu : y.1 = u := hx_v hxv
            rw [hto_v x hxv, hto_u y hyu]; omega
          · have hyu : y.1 ≠ u := fun h ↦ hxv (hy_u h)
            have hyv : y.1 ≠ v := fun h ↦ hxu (hy_v h)
            have hx' : x.1 ∈ S' := Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, x.2⟩⟩
            have hy' : y.1 ∈ S' := Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hyu, y.2⟩⟩
            have hadj' := he' ⟨x.1, hx'⟩ ⟨y.1, hy'⟩ hxy
            rw [maxMatchingGraph_adj, ne_eq, Fin.ext_iff] at hadj'
            rw [hto_rest x hxu hxv hx', hto_rest y hyu hyv hy']; omega
    · push Not at hadj_ex
      let e := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hm])
      exact ⟨e, fun u v huv ↦ absurd huv (hadj_ex u.1 u.2 v.1 v.2)⟩

/-- If a `C_4`-free graph `G` has a dominating vertex `z` of degree `|V| - 1` and
`(fnkGraph |V| 1).adjSpectralRadius ≤ G.adjSpectralRadius`, then `G ≃g fnkGraph |V| 1`. -/
theorem exists_iso_fnkGraph_one_of_degree_eq_card_sub_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (cycleGraph 4).Free G) {z : V} (hz : G.degree z = Fintype.card V - 1)
    (hrho : (fnkGraph (Fintype.card V) 1).adjSpectralRadius ≤ G.adjSpectralRadius) :
    Nonempty (G ≃g fnkGraph (Fintype.card V) 1) := by
  classical
  let S := G.neighborFinset z
  have hS_card : #S = Fintype.card V - 1 := by rw [G.card_neighborFinset_eq_degree, hz]
  have hS_deg : ∀ u ∈ S, #(S ∩ G.neighborFinset u) ≤ 1 := fun u hu ↦
    card_inter_neighborFinset_le_one_of_free_c4 hfree
      (G.ne_of_adj ((G.mem_neighborFinset z u).mp hu))
  obtain ⟨eS, heS⟩ := exists_equiv_le_maxMatchingGraph_of_degree_le_one_aux G (Fintype.card V - 1) S
    hS_card hS_deg
  have hS_eq_er : S = Finset.univ.erase z := Finset.eq_of_subset_of_card_le
    (fun u hu ↦ Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset z u).mp hu)).symm,
      Finset.mem_univ _⟩)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hS_card])
  have hmemS : ∀ v : V, v ≠ z → v ∈ S := fun v hv ↦ by
    rw [hS_eq_er]; exact Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩
  let toF : V → Fin 1 ⊕ Fin (Fintype.card V - 1) := fun v ↦
    if hv : v = z then .inl 0 else .inr (eS ⟨v, hmemS v hv⟩)
  let invF : Fin 1 ⊕ Fin (Fintype.card V - 1) → V := fun
    | .inl _ => z
    | .inr b => (eS.symm b).1
  let eV : V ≃ Fin 1 ⊕ Fin (Fintype.card V - 1) :=
    { toFun := toF
      invFun := invF
      left_inv := fun v ↦ by
        dsimp only [toF, invF]
        by_cases hv : v = z
        · simp [hv]
        · simp only [hv, ↓reduceDIte]
          exact congrArg Subtype.val (eS.left_inv ⟨v, hmemS v hv⟩)
      right_inv := fun x ↦ by
        dsimp only [toF, invF]
        rcases x with a | b
        · have ha0 : a = 0 := Subsingleton.elim a 0
          simp [ha0]
        · have hnez : (eS.symm b).1 ≠ z := (G.ne_of_adj ((G.mem_neighborFinset z _).mp
            (eS.symm b).2)).symm
          simp only [hnez, ↓reduceDIte]
          exact congrArg Sum.inr (eS.right_inv b) }
  have hle : G.map eV.toEmbedding ≤ fnkGraph (Fintype.card V) 1 := by
    intro a b hab
    rw [map_adj] at hab
    obtain ⟨u, v, huv, rfl, rfl⟩ := hab
    change (fnkGraph (Fintype.card V) 1).Adj (toF u) (toF v)
    by_cases huz : u = z <;> by_cases hvz : v = z
    · rw [huz, hvz] at huv; exact absurd huv (G.loopless.irrefl z)
    · simp only [toF, huz, hvz, ↓reduceDIte]; trivial
    · simp only [toF, huz, hvz, ↓reduceDIte]; trivial
    · simp only [toF, huz, hvz, ↓reduceDIte, fnkGraph_adj_inr_inr]
      exact heS ⟨u, hmemS u huz⟩ ⟨v, hmemS v hvz⟩ huv
  have hiso := Iso.map eV G
  have heq_rho : (G.map eV.toEmbedding).adjSpectralRadius =
      (fnkGraph (Fintype.card V) 1).adjSpectralRadius :=
    le_antisymm (adjSpectralRadius_mono hle) (hiso.adjSpectralRadius_eq ▸ hrho)
  have heq_graph : G.map eV.toEmbedding = fnkGraph (Fintype.card V) 1 :=
    ((connected_fnkGraph (n := Fintype.card V) (le_refl 1)).adjSpectralRadius_eq_iff_eq_of_le_right
      hle).mp heq_rho
  have hiso2 : G.map eV.toEmbedding ≃g fnkGraph (Fintype.card V) 1 :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := @fun a b ↦ by
        change (fnkGraph (Fintype.card V) 1).Adj a b ↔ (G.map eV.toEmbedding).Adj a b
        rw [heq_graph] }
  exact ⟨hiso.trans hiso2⟩

end C4FreeCore

end Papers.arxiv_2303_15635
