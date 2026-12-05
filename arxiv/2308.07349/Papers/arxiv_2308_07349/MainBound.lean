module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peisheng Yu, "On a specific problem of
   partition of graph", arXiv:2308.07349 (v1, 2023-08-14), https://arxiv.org/abs/2308.07349.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2308_07349.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Cut Lower Bound via the Graph Laplacian (`arXiv:2308.07349`, Sections 1–2)

This module formalizes the proof of the main cut bound (Section 1 Eq. (1) and Section 2
Eq. (2)–(15)) from Peisheng Yu, *On a specific problem of partition of graph* (`arXiv:2308.07349`
`v1`, `main.tex`), stated on `SimpleGraph`,
`SimpleGraph.edgeCutCount`, and `TauCeti.inducedEdgeCount`.

## Main declarations

- `Papers.arxiv_2308_07349.cutTestVec`: the Fiedler-style test vector Eq. (2), assigning
  `q = |Sᶜ| / n` on `S` and `-p = -|S| / n` on `Sᶜ`.
- `Papers.arxiv_2308_07349.edgeCutCount_eq_lapMatrix_quadForm`: Eq. (3), `e(S, Sᶜ) = x^t L x`.
- `Papers.arxiv_2308_07349.lapMatrix_quadForm_eq_deg_sub_adj`: Eq. (4),
  `x^t L x = ∑ d_v x_v^2 - x^t A x`.
- `Papers.arxiv_2308_07349.dotProduct_mulVec_adjMatrix_le_of_twoPartition`: Eq. (5) (with
  explicit `blockDegree 𝒜 v ≤ G.degree v`).
- `Papers.arxiv_2308_07349.lapMatrix_quadForm_ge_of_twoPartition`: Eq. (6).
- `Papers.arxiv_2308_07349.cutTestVec_offDiag_sum` and
  `Papers.arxiv_2308_07349.cutTestVec_orderedPair_sum`: Eq. (7), `∑_{u ≠ v} x_u x_v = - p q n`
  and the ordered-pair form `∑_{i < j} x_i x_j = -(1/2) p q n`.
- `Papers.arxiv_2308_07349.sum_degree_mul_cutTestVec_sq`: Eq. (11),
  `∑ d_v x_v^2 = 2 q^2 e(S) + 2 p^2 e(Sᶜ) + (p^2 + q^2) e(S, Sᶜ)`.
- `Papers.arxiv_2308_07349.edgeCutCount_weighted_ineq`: Eq. (12)–(13), retaining `c p q n`.
- `Papers.arxiv_2308_07349.edgeCutCount_ge_ratio_min`: Eq. (14).
- `Papers.arxiv_2308_07349.edgeCutCount_ge_lambda_min` and
  `Papers.arxiv_2308_07349.edgeCutCount_ge_lambda_min_of_noIsolated`: the main bound Eq. (1) /
  Eq. (15), `e(S, Sᶜ) ≥ λ(c) * min(e(S), e(Sᶜ))` with `λ(c) = 2 * (1 - c) / (1 + c)`.

## Source correspondence

- `main.tex` Section 1, Eq. (1) (lines 37–40) and
  Section 2, Eq. (2)–(15) (lines 46–105).

## Formalization Notes

Eq. (1), Eq. (5), and Eq. (15) hold under the repaired hypotheses `0 < c < 1` and
`∀ v, blockDegree 𝒜 v ≤ G.degree v` (or `IsTwoPartition.NoIsolatedSubgraphs G 𝒜`).
See `Papers/arxiv_2308_07349/Errata.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_07349

open Finset Matrix SimpleGraph

section ProofSteps

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The test vector `x` of Eq. (2): `x v = q = |Sᶜ| / n` for `v ∈ S`, and `x v = -p = -|S| / n`
for `v ∉ S`, where `n = Fintype.card V`. Returns `0` when `n = 0`. -/
@[expose] noncomputable def cutTestVec (S : Finset V) (v : V) : ℝ :=
  if v ∈ S then ((#Sᶜ : ℝ) / Fintype.card V) else -((#S : ℝ) / Fintype.card V)

/-- Definitional unfolding of `cutTestVec`. -/
lemma cutTestVec_def (S : Finset V) (v : V) :
    cutTestVec S v =
      if v ∈ S then ((#Sᶜ : ℝ) / Fintype.card V) else -((#S : ℝ) / Fintype.card V) :=
  rfl

/-- Evaluation of `cutTestVec S` on `v ∈ S`. -/
lemma cutTestVec_mem {S : Finset V} {v : V} (hv : v ∈ S) :
    cutTestVec S v = (#Sᶜ : ℝ) / Fintype.card V :=
  ite_eq_left_iff.mpr fun h => False.elim (h hv)

/-- Evaluation of `cutTestVec S` on `v ∉ S`. -/
lemma cutTestVec_notMem {S : Finset V} {v : V} (hv : v ∉ S) :
    cutTestVec S v = -((#S : ℝ) / Fintype.card V) :=
  ite_eq_right_iff.mpr fun h => False.elim (hv h)

/-- For `v ∈ S` and `u ∉ S`, `(cutTestVec S v - cutTestVec S u)^2 = 1` when `V` is nonempty. -/
lemma cutTestVec_sub_sq_of_mem_notMem [Nonempty V] {S : Finset V} {v u : V}
    (hv : v ∈ S) (hu : u ∉ S) :
    (cutTestVec S v - cutTestVec S u) ^ 2 = 1 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard : (#S : ℝ) + (#Sᶜ : ℝ) = Fintype.card V := by
    exact_mod_cast Finset.card_add_card_compl S
  rw [cutTestVec_mem hv, cutTestVec_notMem hu, sub_neg_eq_add, ← add_div,
    add_comm (#Sᶜ : ℝ) (#S : ℝ), hcard, div_self hn, one_pow]

/-- Sum of `cutTestVec S` over `V` is `0`. -/
lemma sum_cutTestVec (S : Finset V) : ∑ v : V, cutTestVec S v = 0 := by
  have hsplit :
      (∑ v : V, cutTestVec S v) = ∑ v ∈ S, cutTestVec S v + ∑ v ∈ Sᶜ, cutTestVec S v :=
    (Finset.sum_add_sum_compl S (cutTestVec S)).symm
  rw [hsplit]
  have h1 : ∑ v ∈ S, cutTestVec S v = (#S : ℝ) * ((#Sᶜ : ℝ) / Fintype.card V) := by
    rw [Finset.sum_congr rfl fun v hv => cutTestVec_mem hv, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ v ∈ Sᶜ, cutTestVec S v = (#Sᶜ : ℝ) * (-((#S : ℝ) / Fintype.card V)) := by
    rw [Finset.sum_congr rfl fun v hv => cutTestVec_notMem (Finset.mem_compl.mp hv),
      Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2]
  ring

/-- Eq. (7) (ordered/double-sum version):
`∑_{u ≠ v} x_u x_v = - (|S| * |Sᶜ| / n) = - p * q * n`.
In Section 2 Eq. (7), the ordered-pair sum with `i < j` is half of this, namely `-(1/2) p q n`. -/
lemma cutTestVec_offDiag_sum [Nonempty V] (S : Finset V) :
    (∑ u : V, ∑ v : V, if u ≠ v then cutTestVec S u * cutTestVec S v else 0) =
      -((#S : ℝ) * (#Sᶜ : ℝ) / Fintype.card V) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htot : (∑ u : V, ∑ v : V, cutTestVec S u * cutTestVec S v) = 0 := by
    simp_rw [← Finset.mul_sum, sum_cutTestVec, mul_zero, Finset.sum_const_zero]
  have hsep :
      (∑ u : V, ∑ v : V, cutTestVec S u * cutTestVec S v) =
        (∑ u : V, cutTestVec S u ^ 2) +
          ∑ u : V, ∑ v : V, if u ≠ v then cutTestVec S u * cutTestVec S v else 0 := by
    have h1 : ∀ u : V,
        (∑ v : V, cutTestVec S u * cutTestVec S v) =
          cutTestVec S u ^ 2 +
            ∑ v : V, if u ≠ v then cutTestVec S u * cutTestVec S v else 0 := by
      intro u
      have hterm : ∀ v : V,
          cutTestVec S u * cutTestVec S v =
            (if u = v then cutTestVec S u * cutTestVec S v else 0) +
              (if u ≠ v then cutTestVec S u * cutTestVec S v else 0) := by
        intro v
        by_cases huv : u = v
        · subst huv
          rw [ite_eq_left_iff.mpr (fun h => False.elim (h rfl)),
            ite_eq_right_iff.mpr (fun h => False.elim (h rfl)), add_zero]
        · rw [ite_eq_right_iff.mpr (fun h => False.elim (huv h)), zero_add,
            ite_eq_left_iff.mpr (fun h => False.elim (h huv))]
      rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq Finset.univ u (fun v => cutTestVec S u * cutTestVec S v)]
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ u))), sq]
    simp_rw [h1, Finset.sum_add_distrib]
  have hsq :
      (∑ u : V, cutTestVec S u ^ 2) = (#S : ℝ) * (#Sᶜ : ℝ) / Fintype.card V := by
    rw [← Finset.sum_add_sum_compl S (fun u => cutTestVec S u ^ 2)]
    have hS :
        ∑ u ∈ S, cutTestVec S u ^ 2 = (#S : ℝ) * ((#Sᶜ : ℝ) / Fintype.card V) ^ 2 := by
      rw [Finset.sum_congr rfl fun u hu => by rw [cutTestVec_mem hu], Finset.sum_const,
        nsmul_eq_mul]
    have hSc :
        ∑ u ∈ Sᶜ, cutTestVec S u ^ 2 = (#Sᶜ : ℝ) * ((#S : ℝ) / Fintype.card V) ^ 2 := by
      rw [Finset.sum_congr rfl fun u hu => by
        rw [cutTestVec_notMem (Finset.mem_compl.mp hu), neg_sq],
        Finset.sum_const, nsmul_eq_mul]
    have hcard : (#S : ℝ) + (#Sᶜ : ℝ) = Fintype.card V := by
      exact_mod_cast Finset.card_add_card_compl S
    rw [hS, hSc]
    calc
      (#S : ℝ) * ((#Sᶜ : ℝ) / Fintype.card V) ^ 2 +
          (#Sᶜ : ℝ) * ((#S : ℝ) / Fintype.card V) ^ 2
          = ((#S : ℝ) * (#Sᶜ : ℝ) * ((#Sᶜ : ℝ) + (#S : ℝ))) / (Fintype.card V : ℝ) ^ 2 := by
              ring
      _ = ((#S : ℝ) * (#Sᶜ : ℝ) * Fintype.card V) / (Fintype.card V : ℝ) ^ 2 := by
              rw [add_comm (#Sᶜ : ℝ) (#S : ℝ), hcard]
      _ = (#S : ℝ) * (#Sᶜ : ℝ) / Fintype.card V := by
              field_simp [hn]
  linarith

/-- Eq. (7) (ordered-pair version matching `1 ≤ i < j ≤ n` in `main.tex` lines 72–75):
For `V = Fin n` (`[NeZero n]`), `∑_{i < j} x_i x_j = -(1 / 2) * (#S / n) * (#Sᶜ / n) * n`. -/
lemma cutTestVec_orderedPair_sum {n : ℕ} [NeZero n] (S : Finset (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then cutTestVec S i * cutTestVec S j else 0) =
      -(1 / 2 : ℝ) * ((#S : ℝ) / n) * ((#Sᶜ : ℝ) / n) * n := by
  have h1 :
      ∑ i : Fin n, ∑ j : Fin n, (if i < j then cutTestVec S i * cutTestVec S j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, (if j < i then cutTestVec S j * cutTestVec S i else 0) := by
    rw [Finset.sum_comm]
  have h2 :
      2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then cutTestVec S i * cutTestVec S j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then cutTestVec S i * cutTestVec S j else 0 := by
    calc
      2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then cutTestVec S i * cutTestVec S j else 0)
          = (∑ i : Fin n, ∑ j : Fin n, if i < j then cutTestVec S i * cutTestVec S j else 0) +
              (∑ i : Fin n, ∑ j : Fin n, if j < i then cutTestVec S i * cutTestVec S j else 0) := by
                rw [two_mul]
                congr 1
                rw [h1]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [mul_comm]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            ((if i < j then cutTestVec S i * cutTestVec S j else 0) +
              (if j < i then cutTestVec S i * cutTestVec S j else 0)) := by
            simp_rw [← Finset.sum_add_distrib]
      _ = ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then cutTestVec S i * cutTestVec S j else 0 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rcases lt_trichotomy i j with hij | rfl | hij
            · simp [hij, hij.ne, not_lt_of_gt hij]
            · simp
            · simp [hij, hij.ne', not_lt_of_gt hij]
  have hoff := cutTestVec_offDiag_sum S
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hcard : (Fintype.card (Fin n) : ℝ) = n := by simp
  rw [hcard] at hoff
  rw [hoff] at h2
  have hnorm :
      -(1 / 2 : ℝ) * ((#S : ℝ) / n) * ((#Sᶜ : ℝ) / n) * n =
        -((#S : ℝ) * (#Sᶜ : ℝ) / n) / 2 := by
    field_simp [hn]
  linarith

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Eq. (3): `e(S, Sᶜ) = (cutTestVec S) ⬝ᵥ (G.lapMatrix ℝ *ᵥ cutTestVec S)`. -/
theorem edgeCutCount_eq_lapMatrix_quadForm (S : Finset V) :
    (G.edgeCutCount S : ℝ) =
      cutTestVec S ⬝ᵥ (G.lapMatrix ℝ *ᵥ cutTestVec S) := by
  by_cases hV : IsEmpty V
  · have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    simp
  · rw [not_isEmpty_iff] at hV
    have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hL :
        cutTestVec S ⬝ᵥ (G.lapMatrix ℝ *ᵥ cutTestVec S) =
          (∑ i : V, ∑ j : V,
            if G.Adj i j then (cutTestVec S i - cutTestVec S j) ^ 2 else 0) / 2 := by
      simpa [Matrix.toLinearMap₂'_apply'] using G.lapMatrix_toLinearMap₂' ℝ (cutTestVec S)
    rw [hL]
    have hterm : ∀ i j : V,
        (if G.Adj i j then (cutTestVec S i - cutTestVec S j) ^ 2 else 0) =
          (if i ∈ S ∧ j ∈ Sᶜ ∧ G.Adj i j then (1 : ℝ) else 0) +
            (if i ∈ Sᶜ ∧ j ∈ S ∧ G.Adj i j then (1 : ℝ) else 0) := by
      intro i j
      by_cases hadj : G.Adj i j
      · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
        · have hi' : i ∉ Sᶜ := by simp [hi]
          have hj' : j ∉ Sᶜ := by simp [hj]
          rw [cutTestVec_mem hi, cutTestVec_mem hj]
          simp [hadj, hi, hj, hi', hj']
        · have hjc : j ∈ Sᶜ := Finset.mem_compl.mpr hj
          have hi' : i ∉ Sᶜ := by simp [hi]
          simp [hadj, hi, hj, hjc, hi', cutTestVec_sub_sq_of_mem_notMem hi hj]
        · have hic : i ∈ Sᶜ := Finset.mem_compl.mpr hi
          have hj' : j ∉ Sᶜ := by simp [hj]
          have hsq : (cutTestVec S i - cutTestVec S j) ^ 2 = 1 := by
            rw [← neg_sq (cutTestVec S i - cutTestVec S j), neg_sub]
            exact cutTestVec_sub_sq_of_mem_notMem hj hi
          simp [hadj, hi, hj, hic, hj', hsq]
        · have hic : i ∈ Sᶜ := Finset.mem_compl.mpr hi
          have hjc : j ∈ Sᶜ := Finset.mem_compl.mpr hj
          rw [cutTestVec_notMem hi, cutTestVec_notMem hj]
          simp [hadj, hi, hj, hic, hjc]
      · simp [hadj]
    have hsum1 :
        (∑ i : V, ∑ j : V, if i ∈ S ∧ j ∈ Sᶜ ∧ G.Adj i j then (1 : ℝ) else 0) =
          G.edgeCutCount S := by
      rw [edgeCutCount_eq_sum_boole, Nat.cast_sum]
      calc
        (∑ i : V, ∑ j : V, if i ∈ S ∧ j ∈ Sᶜ ∧ G.Adj i j then (1 : ℝ) else 0)
            = ∑ i : V, if i ∈ S then ∑ j : V, if j ∈ Sᶜ ∧ G.Adj i j then (1 : ℝ) else 0
                else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hi : i ∈ S <;> simp [hi]
        _ = ∑ i ∈ S, ∑ j : V, if j ∈ Sᶜ ∧ G.Adj i j then (1 : ℝ) else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ i ∈ S, (#{u ∈ Sᶜ | G.Adj i u} : ℝ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_filter (p := fun j => j ∈ Sᶜ ∧ G.Adj i j)]
              have hfil :
                  Finset.univ.filter (fun j => j ∈ Sᶜ ∧ G.Adj i j) =
                    {u ∈ Sᶜ | G.Adj i u} := by
                ext j; simp
              rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum2 :
        (∑ i : V, ∑ j : V, if i ∈ Sᶜ ∧ j ∈ S ∧ G.Adj i j then (1 : ℝ) else 0) =
          G.edgeCutCount S := by
      rw [← G.edgeCutCount_compl S, edgeCutCount_eq_sum_boole, Nat.cast_sum]
      calc
        (∑ i : V, ∑ j : V, if i ∈ Sᶜ ∧ j ∈ S ∧ G.Adj i j then (1 : ℝ) else 0)
            = ∑ i : V, if i ∈ Sᶜ then ∑ j : V, if j ∈ S ∧ G.Adj i j then (1 : ℝ) else 0
                else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hi : i ∈ Sᶜ <;> simp [hi]
        _ = ∑ i ∈ Sᶜ, ∑ j : V, if j ∈ S ∧ G.Adj i j then (1 : ℝ) else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ i ∈ Sᶜ, (#{u ∈ Sᶜᶜ | G.Adj i u} : ℝ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [compl_compl, ← Finset.sum_filter (p := fun j => j ∈ S ∧ G.Adj i j)]
              have hfil :
                  Finset.univ.filter (fun j => j ∈ S ∧ G.Adj i j) =
                    {u ∈ S | G.Adj i u} := by
                ext j; simp
              rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_one]
    have htot :
        (∑ i : V, ∑ j : V,
            if G.Adj i j then (cutTestVec S i - cutTestVec S j) ^ 2 else 0) =
          2 * (G.edgeCutCount S : ℝ) := by
      calc
        ∑ i : V, ∑ j : V, (if G.Adj i j then (cutTestVec S i - cutTestVec S j) ^ 2 else 0)
            = ∑ i : V, ∑ j : V,
                ((if i ∈ S ∧ j ∈ Sᶜ ∧ G.Adj i j then (1 : ℝ) else 0) +
                  (if i ∈ Sᶜ ∧ j ∈ S ∧ G.Adj i j then (1 : ℝ) else 0)) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
        _ = (∑ i : V, ∑ j : V, if i ∈ S ∧ j ∈ Sᶜ ∧ G.Adj i j then (1 : ℝ) else 0) +
              (∑ i : V, ∑ j : V, if i ∈ Sᶜ ∧ j ∈ S ∧ G.Adj i j then (1 : ℝ) else 0) := by
              simp_rw [Finset.sum_add_distrib]
        _ = (G.edgeCutCount S : ℝ) + G.edgeCutCount S := by rw [hsum1, hsum2]
        _ = 2 * G.edgeCutCount S := by ring
    rw [htot, mul_div_cancel_left₀ _ two_ne_zero]

/-- Eq. (4): `x^t L x = ∑ v, G.degree v * (x v)^2 - x^t A x`. -/
lemma lapMatrix_quadForm_eq_deg_sub_adj (x : V → ℝ) :
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
      ∑ v : V, (G.degree v : ℝ) * x v ^ 2 - x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  rw [lapMatrix, sub_mulVec, dotProduct_sub, dotProduct_mulVec_degMatrix]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

omit [DecidableEq V] in
/-- Decomposition of `x^t A x` across a `2`-partition `𝒜`:
since every edge `{u, v}` belongs to a unique block `A ∈ 𝒜`,
`x^t A x = ∑ A ∈ 𝒜, x^t A_{G[A]} x`. -/
lemma dotProduct_mulVec_adjMatrix_eq_sum_blocks {𝒜 : Finset (Finset V)} (h𝒜 : IsTwoPartition 𝒜)
    (x : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      ∑ A ∈ 𝒜, ∑ u ∈ A, ∑ v ∈ A, if G.Adj u v then x u * x v else 0 := by
  classical
  rw [dotProduct_mulVec_adjMatrix]
  calc
    (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0)
        = ∑ u : V, ∑ v : V, ∑ A ∈ 𝒜,
            if u ∈ A ∧ v ∈ A ∧ G.Adj u v then x u * x v else 0 := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            by_cases hadj : G.Adj u v
            · obtain ⟨A₀, ⟨hA₀, huA₀, hvA₀⟩, huniq⟩ := h𝒜.existsUnique_mem hadj.ne
              rw [ite_eq_left_iff.mpr (fun h => False.elim (h hadj)), eq_comm,
                Finset.sum_eq_single A₀]
              · simp [huA₀, hvA₀, hadj]
              · intro A hA hAne
                rw [ite_eq_right_iff]
                rintro ⟨huA, hvA, _⟩
                exact False.elim (hAne (huniq A ⟨hA, huA, hvA⟩))
              · intro hnot
                exact False.elim (hnot hA₀)
            · simp [hadj]
    _ = ∑ u : V, ∑ A ∈ 𝒜, ∑ v : V,
          if u ∈ A ∧ v ∈ A ∧ G.Adj u v then x u * x v else 0 :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ A ∈ 𝒜, ∑ u : V, ∑ v : V,
          if u ∈ A ∧ v ∈ A ∧ G.Adj u v then x u * x v else 0 := Finset.sum_comm
    _ = ∑ A ∈ 𝒜, ∑ u ∈ A, ∑ v ∈ A, if G.Adj u v then x u * x v else 0 := by
          refine Finset.sum_congr rfl fun A _ => ?_
          have hstep1 :
              (∑ u ∈ A, ∑ v ∈ A, if G.Adj u v then x u * x v else 0) =
                ∑ u : V, if u ∈ A then ∑ v ∈ A, if G.Adj u v then x u * x v else 0 else 0 := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
          rw [hstep1]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u ∈ A
          · simp only [hu, true_and, ↓reduceIte]
            have hstep2 :
                (∑ v ∈ A, if G.Adj u v then x u * x v else 0) =
                  ∑ v : V, if v ∈ A then (if G.Adj u v then x u * x v else 0) else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
            rw [hstep2]
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v ∈ A <;> simp [hv]
          · simp [hu]

/-- Eq. (5) (repaired with explicit `r(v) ≤ G.degree v`):
if `𝒜` is a `2`-partition whose induced subgraphs are `c`-small (`c > 0`) and
`blockDegree 𝒜 v ≤ G.degree v` for all `v`, then
`x^t A x ≤ c * ∑ v, d_v x_v^2 + c * ∑_{u ≠ v} x_u x_v`. -/
lemma dotProduct_mulVec_adjMatrix_le_of_twoPartition {𝒜 : Finset (Finset V)}
    (h𝒜 : IsTwoPartition 𝒜) {c : ℝ} (hc₀ : 0 < c)
    (hcSmall : ∀ A ∈ 𝒜, IsCSmall (G.induce (A : Set V)) c)
    (hrle : ∀ v : V, blockDegree 𝒜 v ≤ G.degree v) (x : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤
      c * ∑ v : V, (G.degree v : ℝ) * x v ^ 2 +
        c * ∑ u : V, ∑ v : V, if u ≠ v then x u * x v else 0 := by
  have hdecom := dotProduct_mulVec_adjMatrix_eq_sum_blocks G h𝒜 x
  have hc_sum :
      x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ c * ∑ A ∈ 𝒜, (∑ v ∈ A, x v) ^ 2 := by
    rw [hdecom, Finset.mul_sum]
    refine Finset.sum_le_sum fun A hA => ?_
    exact induced_isCSmall_quadForm G (hcSmall A hA) x
  have hblocks := sum_blocks_sq_eq h𝒜 x
  have hr_le_d :
      ∑ v : V, (blockDegree 𝒜 v : ℝ) * x v ^ 2 ≤
        ∑ v : V, (G.degree v : ℝ) * x v ^ 2 := by
    refine Finset.sum_le_sum fun v _ => ?_
    have hnat : (blockDegree 𝒜 v : ℝ) ≤ G.degree v := Nat.cast_le.mpr (hrle v)
    exact mul_le_mul_of_nonneg_right hnat (sq_nonneg _)
  calc
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)
        ≤ c * ∑ A ∈ 𝒜, (∑ v ∈ A, x v) ^ 2 := hc_sum
    _ = c * (∑ v : V, (blockDegree 𝒜 v : ℝ) * x v ^ 2 +
          ∑ u : V, ∑ v : V, if u ≠ v then x u * x v else 0) := by
          convert congrArg (c * ·) hblocks
    _ ≤ c * (∑ v : V, (G.degree v : ℝ) * x v ^ 2 +
          ∑ u : V, ∑ v : V, if u ≠ v then x u * x v else 0) := by
          gcongr
    _ = c * ∑ v : V, (G.degree v : ℝ) * x v ^ 2 +
          c * ∑ u : V, ∑ v : V, if u ≠ v then x u * x v else 0 := mul_add _ _ _

/-- Eq. (6) (repaired with explicit `r(v) ≤ G.degree v`):
`x^t L x ≥ (1 - c) * ∑ v, d_v x_v^2 - c * ∑_{u ≠ v} x_u x_v`. -/
lemma lapMatrix_quadForm_ge_of_twoPartition {𝒜 : Finset (Finset V)}
    (h𝒜 : IsTwoPartition 𝒜) {c : ℝ} (hc₀ : 0 < c)
    (hcSmall : ∀ A ∈ 𝒜, IsCSmall (G.induce (A : Set V)) c)
    (hrle : ∀ v : V, blockDegree 𝒜 v ≤ G.degree v) (x : V → ℝ) :
    (1 - c) * ∑ v : V, (G.degree v : ℝ) * x v ^ 2 -
        c * (∑ u : V, ∑ v : V, if u ≠ v then x u * x v else 0) ≤
      x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  rw [lapMatrix_quadForm_eq_deg_sub_adj]
  have hadj := dotProduct_mulVec_adjMatrix_le_of_twoPartition G h𝒜 hc₀ hcSmall hrle x
  linarith

/-- Eq. (11):
`∑ v, G.degree v * (cutTestVec S v)^2 = 2 q^2 e(S) + 2 p^2 e(Sᶜ) + (p^2 + q^2) e(S, Sᶜ)`. -/
lemma sum_degree_mul_cutTestVec_sq (S : Finset V) :
    ∑ v : V, (G.degree v : ℝ) * cutTestVec S v ^ 2 =
      2 * ((#Sᶜ : ℝ) / Fintype.card V) ^ 2 * TauCeti.inducedEdgeCount G S +
        2 * ((#S : ℝ) / Fintype.card V) ^ 2 * TauCeti.inducedEdgeCount G Sᶜ +
        (((#S : ℝ) / Fintype.card V) ^ 2 + ((#Sᶜ : ℝ) / Fintype.card V) ^ 2) *
          G.edgeCutCount S := by
  rw [← Finset.sum_add_sum_compl S (fun v => (G.degree v : ℝ) * cutTestVec S v ^ 2)]
  have hS :
      ∑ v ∈ S, (G.degree v : ℝ) * cutTestVec S v ^ 2 =
        ((#Sᶜ : ℝ) / Fintype.card V) ^ 2 *
          (2 * (TauCeti.inducedEdgeCount G S : ℝ) + G.edgeCutCount S) := by
    have hconst :
        ∑ v ∈ S, (G.degree v : ℝ) * cutTestVec S v ^ 2 =
          ((#Sᶜ : ℝ) / Fintype.card V) ^ 2 * ∑ v ∈ S, (G.degree v : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [cutTestVec_mem hv, mul_comm]
    have hdegS :
        ∑ v ∈ S, (G.degree v : ℝ) =
          2 * (TauCeti.inducedEdgeCount G S : ℝ) + G.edgeCutCount S := by
      exact_mod_cast sum_degree_eq_two_mul_inducedEdgeCount_add_edgeCutCount G S
    rw [hconst, hdegS]
  have hSc :
      ∑ u ∈ Sᶜ, (G.degree u : ℝ) * cutTestVec S u ^ 2 =
        ((#S : ℝ) / Fintype.card V) ^ 2 *
          (2 * (TauCeti.inducedEdgeCount G Sᶜ : ℝ) + G.edgeCutCount S) := by
    have hconst :
        ∑ u ∈ Sᶜ, (G.degree u : ℝ) * cutTestVec S u ^ 2 =
          ((#S : ℝ) / Fintype.card V) ^ 2 * ∑ u ∈ Sᶜ, (G.degree u : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [cutTestVec_notMem (Finset.mem_compl.mp hu), neg_sq, mul_comm]
    have hdegSc :
        ∑ u ∈ Sᶜ, (G.degree u : ℝ) =
          2 * (TauCeti.inducedEdgeCount G Sᶜ : ℝ) + G.edgeCutCount S := by
      exact_mod_cast sum_degree_compl_eq_two_mul_inducedEdgeCount_add_edgeCutCount G S
    rw [hconst, hdegSc]
  rw [hS, hSc]
  ring

end ProofSteps

/-! ### Main Cut Inequalities (Eq. (12)–(15) and Eq. (1)) -/

section MainTheorem

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Eq. (12)–(13) (repaired with explicit `r(v) ≤ G.degree v`):
if `𝒜` is a `2`-partition into `c`-small induced subgraphs (`c > 0`) with
`blockDegree 𝒜 v ≤ G.degree v`, then for any `S : Finset V` with `p = |S|/n`, `q = |Sᶜ|/n`:
`(1 - (1 - c) (p^2 + q^2)) e(S, Sᶜ) ≥ 2 (1 - c) (q^2 e(S) + p^2 e(Sᶜ)) + c p q n`. -/
theorem edgeCutCount_weighted_ineq {𝒜 : Finset (Finset V)} (h𝒜 : IsTwoPartition 𝒜)
    {c : ℝ} (hc₀ : 0 < c)
    (hcSmall : ∀ A ∈ 𝒜, IsCSmall (G.induce (A : Set V)) c)
    (hrle : ∀ v : V, blockDegree 𝒜 v ≤ G.degree v) (S : Finset V) :
    2 * (1 - c) *
        ((((#Sᶜ : ℝ) / Fintype.card V) ^ 2 * TauCeti.inducedEdgeCount G S) +
          ((#S : ℝ) / Fintype.card V) ^ 2 * TauCeti.inducedEdgeCount G Sᶜ) +
        c * ((#S : ℝ) / Fintype.card V) * ((#Sᶜ : ℝ) / Fintype.card V) * Fintype.card V ≤
      (1 - (1 - c) * (((#S : ℝ) / Fintype.card V) ^ 2 + ((#Sᶜ : ℝ) / Fintype.card V) ^ 2)) *
        G.edgeCutCount S := by
  by_cases hV : IsEmpty V
  · have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    simp
  · rw [not_isEmpty_iff] at hV
    have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcut := edgeCutCount_eq_lapMatrix_quadForm G S
    have hge := lapMatrix_quadForm_ge_of_twoPartition G h𝒜 hc₀ hcSmall hrle (cutTestVec S)
    have hdeg := sum_degree_mul_cutTestVec_sq G S
    have hoff := cutTestVec_offDiag_sum S
    rw [← hcut, hdeg, hoff] at hge
    have hpq :
        c * ((#S : ℝ) / Fintype.card V) * ((#Sᶜ : ℝ) / Fintype.card V) * Fintype.card V =
          c * ((#S : ℝ) * (#Sᶜ : ℝ) / Fintype.card V) := by
      field_simp [hn]
    linarith

private lemma one_sub_one_sub_c_mul_sq_add_sq_pos {c p q : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hpq : p + q = 1) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) :
    0 < 1 - (1 - c) * (p ^ 2 + q ^ 2) := by
  have hle1 : p ^ 2 + q ^ 2 ≤ 1 := by nlinarith
  have h1mc : 0 < 1 - c := sub_pos.mpr hc₁
  nlinarith

private lemma two_mul_sq_add_sq_div_ge_lambda {c p q : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hpq : p + q = 1) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) :
    lambdaFactor c ≤
      2 * (1 - c) * (p ^ 2 + q ^ 2) / (1 - (1 - c) * (p ^ 2 + q ^ 2)) := by
  have hden1 : 0 < 1 + c := by linarith
  have hden2 : 0 < 1 - (1 - c) * (p ^ 2 + q ^ 2) :=
    one_sub_one_sub_c_mul_sq_add_sq_pos hc₀ hc₁ hpq hp0 hq0
  have hhalf : (1 : ℝ) / 2 ≤ p ^ 2 + q ^ 2 := by
    nlinarith [sq_nonneg (p - q)]
  have h1mc : 0 < 1 - c := sub_pos.mpr hc₁
  rw [lambdaFactor_def, div_le_div_iff₀ hden1 hden2]
  nlinarith

/-- Eq. (14) (repaired with `0 < c < 1` and `r(v) ≤ G.degree v`):
`e(S, Sᶜ) ≥ (2(1-c)(p^2 + q^2) / (1 - (1-c)(p^2 + q^2))) * min(e(S), e(Sᶜ))`. -/
theorem edgeCutCount_ge_ratio_min [Nonempty V] {𝒜 : Finset (Finset V)} (h𝒜 : IsTwoPartition 𝒜)
    {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hcSmall : ∀ A ∈ 𝒜, IsCSmall (G.induce (A : Set V)) c)
    (hrle : ∀ v : V, blockDegree 𝒜 v ≤ G.degree v) (S : Finset V) :
    let p : ℝ := (#S : ℝ) / Fintype.card V
    let q : ℝ := (#Sᶜ : ℝ) / Fintype.card V
    (2 * (1 - c) * (p ^ 2 + q ^ 2) / (1 - (1 - c) * (p ^ 2 + q ^ 2))) *
        min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ) ≤
      G.edgeCutCount S := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  set p : ℝ := (#S : ℝ) / Fintype.card V
  set q : ℝ := (#Sᶜ : ℝ) / Fintype.card V
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hpq : p + q = 1 := by
    dsimp [p, q]
    rw [← add_div]
    have hcard : (#S : ℝ) + (#Sᶜ : ℝ) = Fintype.card V := by
      exact_mod_cast Finset.card_add_card_compl S
    rw [hcard, div_self hn_pos.ne']
  have hwt := edgeCutCount_weighted_ineq G h𝒜 hc₀ hcSmall hrle S
  have hcpqn : 0 ≤ c * p * q * Fintype.card V := by positivity
  have h1mc : 0 ≤ 1 - c := sub_nonneg.mpr hc₁.le
  have hmin_le :
      (p ^ 2 + q ^ 2) *
          min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ) ≤
        q ^ 2 * TauCeti.inducedEdgeCount G S + p ^ 2 * TauCeti.inducedEdgeCount G Sᶜ := by
    have h1 :
        min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ) ≤
          TauCeti.inducedEdgeCount G S := min_le_left _ _
    have h2 :
        min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ) ≤
          TauCeti.inducedEdgeCount G Sᶜ := min_le_right _ _
    nlinarith [sq_nonneg p, sq_nonneg q]
  have hineq1 :
      2 * (1 - c) * (p ^ 2 + q ^ 2) *
          min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ) ≤
        (1 - (1 - c) * (p ^ 2 + q ^ 2)) * G.edgeCutCount S := by
    calc
      2 * (1 - c) * (p ^ 2 + q ^ 2) *
            min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ)
          = 2 * (1 - c) *
              ((p ^ 2 + q ^ 2) *
                min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ)) := by
              ring
      _ ≤ 2 * (1 - c) *
            (q ^ 2 * TauCeti.inducedEdgeCount G S + p ^ 2 * TauCeti.inducedEdgeCount G Sᶜ) := by
              gcongr
      _ ≤ 2 * (1 - c) *
            (q ^ 2 * TauCeti.inducedEdgeCount G S + p ^ 2 * TauCeti.inducedEdgeCount G Sᶜ) +
            c * p * q * Fintype.card V := le_add_of_nonneg_right hcpqn
      _ ≤ (1 - (1 - c) * (p ^ 2 + q ^ 2)) * G.edgeCutCount S := hwt
  have hden_pos : 0 < 1 - (1 - c) * (p ^ 2 + q ^ 2) :=
    one_sub_one_sub_c_mul_sq_add_sq_pos hc₀ hc₁ hpq hp0 hq0
  dsimp only
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  simpa [mul_comm (G.edgeCutCount S : ℝ)] using hineq1

/-- **Main Cut Lower Bound (Eq. (1) and Eq. (15), repaired)**:
Given a graph `G` with a `2`-partition `𝒜` whose induced subgraphs `G[A]` (`A ∈ 𝒜`) are
`c`-small for `0 < c < 1`, assuming `blockDegree 𝒜 v ≤ G.degree v` for all `v`, for every subset
`S ⊆ V`:
`e(S, Sᶜ) ≥ λ(c) * min(e(S), e(Sᶜ))`, where `λ(c) = 2 * (1 - c) / (1 + c) > 0`. -/
theorem edgeCutCount_ge_lambda_min {𝒜 : Finset (Finset V)} (h𝒜 : IsTwoPartition 𝒜)
    {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hcSmall : ∀ A ∈ 𝒜, IsCSmall (G.induce (A : Set V)) c)
    (hrle : ∀ v : V, blockDegree 𝒜 v ≤ G.degree v) (S : Finset V) :
    lambdaFactor c *
        min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ) ≤
      G.edgeCutCount S := by
  by_cases hV : IsEmpty V
  · have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    have hSc : (∅ : Finset V)ᶜ = ∅ := Finset.eq_empty_of_isEmpty _
    simp [hSc]
  · rw [not_isEmpty_iff] at hV
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    set p : ℝ := (#S : ℝ) / Fintype.card V
    set q : ℝ := (#Sᶜ : ℝ) / Fintype.card V
    have hp0 : 0 ≤ p := by positivity
    have hq0 : 0 ≤ q := by positivity
    have hpq : p + q = 1 := by
      dsimp [p, q]
      rw [← add_div]
      have hcard : (#S : ℝ) + (#Sᶜ : ℝ) = Fintype.card V := by
        exact_mod_cast Finset.card_add_card_compl S
      rw [hcard, div_self hn_pos.ne']
    have hmin_nonneg :
        0 ≤ min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ) := by
      positivity
    have hratio := two_mul_sq_add_sq_div_ge_lambda hc₀ hc₁ hpq hp0 hq0
    have hineq2 := edgeCutCount_ge_ratio_min G h𝒜 hc₀ hc₁ hcSmall hrle S
    dsimp only at hineq2
    exact (mul_le_mul_of_nonneg_right hratio hmin_nonneg).trans hineq2

/-- Corollary of `edgeCutCount_ge_lambda_min` assuming no induced subgraph `G[A]` (`A ∈ 𝒜`) has
isolated vertices (which implies `blockDegree 𝒜 v ≤ G.degree v` via
`blockDegree_le_degree_of_noIsolated`). -/
theorem edgeCutCount_ge_lambda_min_of_noIsolated {𝒜 : Finset (Finset V)} (h𝒜 : IsTwoPartition 𝒜)
    (hnoiso : IsTwoPartition.NoIsolatedSubgraphs G 𝒜) {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hcSmall : ∀ A ∈ 𝒜, IsCSmall (G.induce (A : Set V)) c) (S : Finset V) :
    lambdaFactor c *
        min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ) ≤
      G.edgeCutCount S :=
  edgeCutCount_ge_lambda_min G h𝒜 hc₀ hc₁ hcSmall
    (blockDegree_le_degree_of_noIsolated G h𝒜 hnoiso) S

end MainTheorem

end Papers.arxiv_2308_07349
