module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Mantas Ališauskas, Giedrius
   Alkauskas, Valdas Dičiūnas, "Full Grid Lattice Polygons with Maximal Sum of Squares of
   Edge-Lengths", arXiv:2311.03011, https://arxiv.org/abs/2311.03011. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03011.ProperLowerBoundEdges
public import Mathlib.Order.LiminfLimsup

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proper $\theta = 1/2$ Comb Lower Bound for $a_0(n)$

Completes the Section 4 formalization (`full-grid.tex`,
lines 334–339): proves `isProperGridPolygon_properHalfPolygon` (`12 ≤ n`), establishes the
squared edge-length lower bound `properHalf_sqSum_ge`, and derives
`liminf_seqA0_div_pow_four_ge`.

## Main declarations

* `Papers.arxiv_2311_03011.isProperGridPolygon_properHalfPolygon`: `properHalfPolygon n` is a
  proper simple grid $n^2$-gon for all $12 \le n$.
* `Papers.arxiv_2311_03011.properHalf_sqSum_ge`:
  `(n - 10) * (2 * properHalfK n - 1) * (properHalfK n) ^ 2 ≤ cycleSqSum (properHalfVertices n)`.
* `Papers.arxiv_2311_03011.liminf_seqA0_div_pow_four_ge`:
  `(1 / 4 : ℝ) ≤ Filter.liminf (fun n : ℕ ↦ (seqA0 n : ℝ) / (n : ℝ) ^ 4) Filter.atTop`.

## Source correspondence

* `full-grid.tex` Section 4 (`\section{The second sequence}`,
  lines 334–339).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_03011

/-! ### Consecutive triples helpers -/

private def triplesL : List (ℤ × ℤ) → List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ))
  | a :: b :: c :: xs => (a, b, c) :: triplesL (b :: c :: xs)
  | _ => []

private lemma triplesL_append_two_two :
    ∀ (pre : List (ℤ × ℤ)) (a b c d : ℤ × ℤ),
      triplesL (pre ++ [a, b, c, d]) = triplesL (pre ++ [a, b]) ++ [(a, b, c), (b, c, d)]
  | [], a, b, c, d => by simp [triplesL]
  | [x], a, b, c, d => by simp [triplesL]
  | x :: y :: t, a, b, c, d => by
    have ih := triplesL_append_two_two (y :: t) a b c d
    cases t with
    | nil => simp [triplesL]
    | cons z t' => simpa [triplesL] using ih

private lemma triplesL_append_cons_cons (b₀ b₁ : ℤ × ℤ) (R : List (ℤ × ℤ)) :
    ∀ A : List (ℤ × ℤ),
      triplesL (A ++ b₀ :: b₁ :: R) = triplesL (A ++ [b₀, b₁]) ++ triplesL (b₀ :: b₁ :: R)
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | _ :: a₁ :: a₂ :: A' => by
    have ih := triplesL_append_cons_cons b₀ b₁ R (a₁ :: a₂ :: A')
    simpa [List.cons_append, triplesL] using ih

private lemma mem_triplesL_append_of_slice (A B C : List (ℤ × ℤ)) (hB : 2 ≤ B.length)
    {t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)} (ht : t ∈ triplesL (A ++ B ++ C)) :
    t ∈ triplesL (A ++ B) ∨ t ∈ triplesL (B ++ C) := by
  rcases B with _ | ⟨b₀, _ | ⟨b₁, B'⟩⟩
  · simp at hB
  · simp at hB
  · rw [List.append_assoc, List.cons_append, List.cons_append, triplesL_append_cons_cons] at ht
    rcases List.mem_append.mp ht with ht1 | ht2
    · left; rw [triplesL_append_cons_cons]; exact List.mem_append_left _ ht1
    · exact Or.inr ht2

private lemma triplesL_subset_append_left :
    ∀ (A B : List (ℤ × ℤ)) {t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)},
      t ∈ triplesL A → t ∈ triplesL (A ++ B)
  | [], _, _, ht => by simp [triplesL] at ht
  | [_], _, _, ht => by simp [triplesL] at ht
  | [_, _], _, _, ht => by simp [triplesL] at ht
  | a :: b :: c :: t, B, x, hx => by
    rw [triplesL, List.mem_cons] at hx
    rw [List.cons_append, List.cons_append, List.cons_append, triplesL, List.mem_cons]
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (triplesL_subset_append_left (b :: c :: t) B hx)

private lemma getElem_triplesL :
    ∀ (xs : List (ℤ × ℤ)) (i : ℕ) (hi : i + 2 < xs.length),
      (xs[i], xs[i + 1], xs[i + 2]) ∈ triplesL xs
  | a :: b :: c :: t, 0, _ => by simp [triplesL]
  | a :: b :: c :: t, i + 1, hi => by
    simp only [List.length_cons] at hi
    rw [triplesL, List.mem_cons]
    exact Or.inr (getElem_triplesL (b :: c :: t) i (by simp; omega))

private lemma mem_triplesL_iff_getElem :
    ∀ (xs : List (ℤ × ℤ)) {t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)},
      t ∈ triplesL xs → ∃ i, ∃ hi : i + 2 < xs.length, t = (xs[i], xs[i + 1], xs[i + 2])
  | [], _, ht => by simp [triplesL] at ht
  | [_], _, ht => by simp [triplesL] at ht
  | [_, _], _, ht => by simp [triplesL] at ht
  | a :: b :: c :: t, x, hx => by
    rw [triplesL, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, hit⟩ := mem_triplesL_iff_getElem (b :: c :: t) hx
      exact ⟨i + 1, by simpa using hi, hit⟩

private lemma mem_cycleTriples_imp_mem_triplesL {xs : List (ℤ × ℤ)} {N : ℕ} (hlen : xs.length = N)
    (hN : 3 ≤ N) {v₀ v₁ : ℤ × ℤ} (hv0 : v₀ = xs[0]'(by omega)) (hv1 : v₁ = xs[1]'(by omega))
    {t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)} (ht : t ∈ cycleTriples xs) :
    t ∈ triplesL (xs ++ [v₀, v₁]) := by
  rw [mem_cycleTriples_iff hlen (by omega)] at ht
  rcases ht with ⟨i, rfl⟩
  have h1 : (finRotate N i).1 = (i.1 + 1) % N := by
    rw [finRotate_apply, Fin.val_add]
    simp [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega : 1 < N)]
  have h2 : (finRotate N (finRotate N i)).1 = (i.1 + 2) % N := by
    have h1' : (finRotate N (finRotate N i)).1 = ((finRotate N i).1 + 1) % N := by
      rw [finRotate_apply, Fin.val_add]
      simp [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega : 1 < N)]
    rw [h1', h1, Nat.mod_add_mod]
  have hget : ∀ k (hk : k < N + 2), (xs ++ [v₀, v₁])[k]'(by simp [hlen]; omega) =
      xs[k % N]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) := fun k hk ↦ by
    by_cases hkN : k < N
    · rw [List.getElem_append_left (by omega)]
      simp only [Nat.mod_eq_of_lt hkN]
    · rw [List.getElem_append_right (by rw [hlen]; omega)]
      rcases eq_or_ne k N with rfl | hne
      · simp [hlen, hv0, Nat.mod_self]
      · have hk1 : k = N + 1 := by omega
        subst hk1; simp [hlen, hv1, Nat.mod_eq_of_lt (by omega : 1 < N)]
  have hi2 : i.1 + 2 < (xs ++ [v₀, v₁]).length := by simp [hlen, i.2]
  have hmem := getElem_triplesL (xs ++ [v₀, v₁]) i.1 hi2
  have heq0 := hget i.1 (by have := i.2; omega)
  have heq1 := hget (i.1 + 1) (by have := i.2; omega)
  have heq2 := hget (i.1 + 2) (by have := i.2; omega)
  simp only [Nat.mod_eq_of_lt i.2] at heq0
  simp only [← h1] at heq1
  simp only [← h2] at heq2
  simpa [listToCycle_def, heq0, heq1, heq2] using hmem

/-! ### Interior strip triples and endpoints -/

private lemma stripP_props (k y : ℕ) (hk : 1 ≤ k) :
    ∀ m : ℕ, 1 ≤ m → m ≤ k →
      (∃ pre, (List.range m).flatMap (fun j : ℕ ↦
          [((k : ℤ) - j, (y : ℤ)), ((2 * k : ℤ) - j, (y : ℤ) - 1)]) =
        pre ++ [((k : ℤ) - (m - 1 : ℕ), (y : ℤ)), ((2 * k : ℤ) - (m - 1 : ℕ), (y : ℤ) - 1)]) ∧
      (∀ t ∈ triplesL ((List.range m).flatMap (fun j : ℕ ↦
          [((k : ℤ) - j, (y : ℤ)), ((2 * k : ℤ) - j, (y : ℤ) - 1)])),
        latticeCross t.1 t.2.1 t.2.2 ≠ 0)
  | 0, hm1, _ => absurd hm1 (by omega)
  | 1, _, _ => ⟨⟨[], by simp⟩, fun t ht ↦ by simp [triplesL] at ht⟩
  | m + 2, _, hm => by
    obtain ⟨⟨pre, hpre⟩, htr⟩ := stripP_props k y hk (m + 1) (by omega) (by omega)
    have hEq : (List.range (m + 2)).flatMap (fun j : ℕ ↦
          [((k : ℤ) - j, (y : ℤ)), ((2 * k : ℤ) - j, (y : ℤ) - 1)]) =
        pre ++ [((k : ℤ) - (m : ℕ), (y : ℤ)), ((2 * k : ℤ) - (m : ℕ), (y : ℤ) - 1),
          ((k : ℤ) - (m + 1 : ℕ), (y : ℤ)), ((2 * k : ℤ) - (m + 1 : ℕ), (y : ℤ) - 1)] := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, hpre, List.append_assoc]
      simp
    refine ⟨⟨pre ++ [((k : ℤ) - (m : ℕ), (y : ℤ)), ((2 * k : ℤ) - (m : ℕ), (y : ℤ) - 1)], ?_⟩,
      fun t ht ↦ ?_⟩
    · simpa [List.append_assoc] using hEq
    · rw [hEq, triplesL_append_two_two, List.mem_append, List.mem_cons, List.mem_singleton] at ht
      rcases ht with ht | rfl | rfl
      · exact htr t (by simpa [hpre] using ht)
      · rw [latticeCross_def]; ring_nf; omega
      · rw [latticeCross_def]; ring_nf; omega

private lemma properHalfStrip_head2 {k y : ℕ} (hk : 1 ≤ k) :
    ∃ suf, properHalfStrip k y = ((k : ℤ), (y : ℤ)) :: ((2 * k : ℤ), (y : ℤ) - 1) :: suf := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [properHalfStrip_def, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp only [Nat.cast_zero, sub_zero, List.cons_append, List.nil_append]
  exact ⟨_, rfl⟩

private lemma properHalfStrip_last2 {k y : ℕ} (hk : 1 ≤ k) :
    ∃ pre, properHalfStrip k y = pre ++ [(1, (y : ℤ)), ((k : ℤ) + 1, (y : ℤ) - 1)] := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [properHalfStrip_def, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  refine ⟨_, congrArg (_ ++ ·) ?_⟩
  simp only [List.cons.injEq, Prod.mk.injEq, and_true]
  constructor <;> push_cast <;> ring

private lemma properHalfM_prefix_props {n : ℕ} (hn : 12 ≤ n) :
    ∀ m : ℕ, 1 ≤ m → m ≤ n - 10 →
      (∃ pre, (List.range m).flatMap (fun i : ℕ ↦ properHalfStrip (properHalfK n) (n - 4 - i)) =
        pre ++ [(1, ((n - 4 - (m - 1) : ℕ) : ℤ)),
          ((properHalfK n : ℤ) + 1, ((n - 4 - (m - 1) : ℕ) : ℤ) - 1)]) ∧
      (∀ t ∈ triplesL ((List.range m).flatMap
          (fun i : ℕ ↦ properHalfStrip (properHalfK n) (n - 4 - i))),
        latticeCross t.1 t.2.1 t.2.2 ≠ 0)
  | 0, hm1, _ => absurd hm1 (by omega)
  | 1, _, _ => by
    have hk := (properHalfK_spec hn).1
    obtain ⟨pre, hpre⟩ := properHalfStrip_last2 (k := properHalfK n) (y := n - 4) (by omega)
    refine ⟨⟨pre, by simpa using hpre⟩, fun t ht ↦ ?_⟩
    rw [List.range_one, List.flatMap_singleton, properHalfStrip_def] at ht
    exact (stripP_props (properHalfK n) (n - 4) (by omega) (properHalfK n) (by omega) le_rfl).2
      t ht
  | m + 2, _, hm => by
    have hk := (properHalfK_spec hn).1
    obtain ⟨⟨pre, hpre⟩, htr⟩ := properHalfM_prefix_props hn (m + 1) (by omega) (by omega)
    obtain ⟨suf, hsuf⟩ := properHalfStrip_head2 (k := properHalfK n) (y := n - 4 - (m + 1))
      (by omega)
    obtain ⟨pre2, hpre2⟩ := properHalfStrip_last2 (k := properHalfK n) (y := n - 4 - (m + 1))
      (by omega)
    have hsplit : (List.range (m + 2)).flatMap
          (fun i : ℕ ↦ properHalfStrip (properHalfK n) (n - 4 - i)) =
        (List.range (m + 1)).flatMap
          (fun i : ℕ ↦ properHalfStrip (properHalfK n) (n - 4 - i)) ++
          properHalfStrip (properHalfK n) (n - 4 - (m + 1)) := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨⟨_, by rw [hsplit, hpre2, ← List.append_assoc]; rfl⟩, fun t ht ↦ ?_⟩
    rw [hsplit, hpre, hsuf, triplesL_append_cons_cons, List.mem_append] at ht
    rcases ht with ht | ht
    · simp only [List.append_assoc, List.cons_append, List.nil_append] at ht
      rw [triplesL_append_two_two, List.mem_append, List.mem_cons, List.mem_singleton] at ht
      rcases ht with ht | rfl | rfl
      · exact htr t (by simpa [hpre] using ht)
      · have hy : ((n - 4 - (m + 1) : ℕ) : ℤ) = ((n - 4 - m : ℕ) : ℤ) - 1 := by omega
        rw [latticeCross_def, show m + 1 - 1 = m by omega, hy]; ring_nf; omega
      · have hy : ((n - 4 - (m + 1) : ℕ) : ℤ) = ((n - 4 - m : ℕ) : ℤ) - 1 := by omega
        rw [latticeCross_def, show m + 1 - 1 = m by omega, hy]; ring_nf; omega
    · rw [← hsuf, properHalfStrip_def] at ht
      exact (stripP_props (properHalfK n) _ (by omega) (properHalfK n) (by omega) le_rfl).2 t ht

private lemma properHalfM_triples {n : ℕ} (hn : 12 ≤ n) :
    ∀ t ∈ triplesL (properHalfM n), latticeCross t.1 t.2.1 t.2.2 ≠ 0 := by
  rw [properHalfM_def]
  exact (properHalfM_prefix_props hn (n - 10) (by omega) le_rfl).2

private lemma properHalfM_head2 {n : ℕ} (hn : 12 ≤ n) :
    ∃ suf, properHalfM n = ((properHalfK n : ℤ), (n : ℤ) - 4) ::
      (2 * (properHalfK n : ℤ), (n : ℤ) - 5) :: suf := by
  have hk := (properHalfK_spec hn).1
  rw [properHalfM_def, show n - 10 = (n - 11) + 1 by omega, List.range_succ_eq_map,
    List.flatMap_cons, List.flatMap_map, Nat.sub_zero]
  obtain ⟨suf0, hsuf0⟩ := properHalfStrip_head2 (k := properHalfK n) (y := n - 4) (by omega)
  rw [hsuf0, List.cons_append, List.cons_append,
    show ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 by omega,
    show (n : ℤ) - 4 - 1 = (n : ℤ) - 5 by ring]
  exact ⟨_, rfl⟩

private lemma properHalfM_last2 {n : ℕ} (hn : 12 ≤ n) :
    ∃ pre, properHalfM n = pre ++ [(1, 7), ((properHalfK n : ℤ) + 1, 6)] := by
  obtain ⟨pre, hpre⟩ := (properHalfM_prefix_props hn (n - 10) (by omega) le_rfl).1
  rw [properHalfM_def]
  exact ⟨pre, by simpa [show n - 4 - (n - 10 - 1) = 7 by omega] using hpre⟩

/-! ### Cycle edges, triples, properness, and asymptotic lower bound -/

private lemma head_eq_of_eq {α : Type*} {L₁ L₂ : List α} (h : L₁ = L₂) (h₁ : L₁ ≠ [])
    (h₂ : L₂ ≠ []) : L₁.head h₁ = L₂.head h₂ := by subst h; rfl

private lemma getLast_eq_of_eq {α : Type*} {L₁ L₂ : List α} (h : L₁ = L₂) (h₁ : L₁ ≠ [])
    (h₂ : L₂ ≠ []) : L₁.getLast h₁ = L₂.getLast h₂ := by subst h; rfl

private lemma mem_cycleEdges_properHalfVertices {n : ℕ} (hn : 12 ≤ n)
    {e : (ℤ × ℤ) × (ℤ × ℤ)} (he : e ∈ cycleEdges (properHalfVertices n)) :
    e ∈ chainEdges (properHalfM n) ∨
      e = (((properHalfK n : ℤ) + 1, 6), ((properHalfK n : ℤ), 6)) ∨
      e ∈ chainEdges (properHalfBoundary n ++ [((properHalfK n : ℤ), (n : ℤ) - 4)]) := by
  obtain ⟨sufM, hM⟩ := properHalfM_head2 hn
  obtain ⟨I, hB⟩ := properHalfBoundary_last2 n
  obtain ⟨R, hBhead⟩ := properHalfBoundary_head2 hn
  have hneM : properHalfM n ≠ [] := properHalfM_ne_nil hn
  have hneB : properHalfBoundary n ≠ [] := by rw [hB]; simp
  have hlastM : (properHalfM n).getLast hneM = ((properHalfK n : ℤ) + 1, 6) :=
    properHalfM_getLast hn hneM
  have hheadB : (properHalfBoundary n).head hneB = ((properHalfK n : ℤ), 6) :=
    head_eq_of_eq hBhead hneB (List.cons_ne_nil _ _)
  have hlastB : (properHalfBoundary n).getLast hneB = ((properHalfK n : ℤ), (n : ℤ) - 3) :=
    (getLast_eq_of_eq hB hneB (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))).trans
      (by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton])
  have hVcons : properHalfVertices n =
      ((properHalfK n : ℤ), (n : ℤ) - 4) ::
        ((2 * (properHalfK n : ℤ), (n : ℤ) - 5) :: sufM ++ properHalfBoundary n) := by
    rw [properHalfVertices_eq_M_append, hM]; rfl
  rw [hVcons, cycleEdges_eq_chainEdges_append] at he
  have hMB :
      ((properHalfK n : ℤ), (n : ℤ) - 4) ::
        ((2 * (properHalfK n : ℤ), (n : ℤ) - 5) :: sufM ++ properHalfBoundary n) =
      properHalfM n ++ properHalfBoundary n := by
    rw [← hVcons, properHalfVertices_eq_M_append]
  have hlastMB :
      (((properHalfK n : ℤ), (n : ℤ) - 4) ::
        ((2 * (properHalfK n : ℤ), (n : ℤ) - 5) :: sufM ++ properHalfBoundary n)).getLast
        (List.cons_ne_nil _ _) =
      ((properHalfK n : ℤ), (n : ℤ) - 3) :=
    (getLast_eq_of_eq hMB (List.cons_ne_nil _ _)
        (List.append_ne_nil_of_right_ne_nil _ hneB)).trans
      ((List.getLast_append_of_ne_nil _ hneB).trans hlastB)
  rw [hlastMB] at he
  nth_rw 1 [hMB] at he
  rw [chainEdges_append (properHalfM n) (properHalfBoundary n) hneM hneB,
    hlastM, hheadB] at he
  simp only [List.mem_append, List.mem_singleton] at he
  rcases he with ((h | rfl) | h) | rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl rfl)
  · right; right
    rw [chainEdges_append (properHalfBoundary n) [((properHalfK n : ℤ), (n : ℤ) - 4)] hneB
      (List.cons_ne_nil _ _)]
    exact List.mem_append_left _ (List.mem_append_left _ h)
  · right; right
    rw [chainEdges_append (properHalfBoundary n) [((properHalfK n : ℤ), (n : ℤ) - 4)] hneB
      (List.cons_ne_nil _ _), hlastB]
    simp

private lemma properHalfVertices_edges_primitive {n : ℕ} (hn : 12 ≤ n) :
    ∀ e ∈ cycleEdges (properHalfVertices n), IsPrimitiveStep e.1 e.2 := by
  intro e he
  rcases mem_cycleEdges_properHalfVertices hn he with hM | rfl | hB
  · exact (properHalfM_edges_spec hn hM).1
  · exact isPrimitiveStep_of_abs_dx_eq_one (by dsimp; omega)
  · exact properHalfBoundary_edges_primitive hn hB

private lemma properHalfVertices_edges_nocross {n : ℕ} (hn : 12 ≤ n) :
    ∀ e₁ ∈ cycleEdges (properHalfVertices n), ∀ e₂ ∈ cycleEdges (properHalfVertices n),
      e₁.1 ≠ e₂.1 → ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2 := by
  have hk := (properHalfK_spec hn).1
  have hM_B : ∀ {a b : (ℤ × ℤ) × (ℤ × ℤ)},
      a ∈ chainEdges (properHalfM n) →
      b ∈ chainEdges (properHalfBoundary n ++ [((properHalfK n : ℤ), (n : ℤ) - 4)]) →
      ¬ LatticeSegmentsCross a.1 a.2 b.1 b.2 := by
    intro a b ha hb
    have hspec := properHalfM_edges_spec hn ha
    rcases properHalfBoundary_edges_region hn hb with h | h | h
    · exact not_latticeSegmentsCross_of_y_ge (by omega)
    · exact not_latticeSegmentsCross_of_y_le (by omega)
    · exact not_latticeSegmentsCross_of_x_le (by omega)
  have hbr_M : ∀ {a : (ℤ × ℤ) × (ℤ × ℤ)}, a ∈ chainEdges (properHalfM n) →
      ¬ LatticeSegmentsCross ((properHalfK n : ℤ) + 1, 6) ((properHalfK n : ℤ), 6) a.1 a.2 := by
    intro a ha
    have hspec := properHalfM_edges_spec hn ha
    exact not_latticeSegmentsCross_of_y_le (by dsimp; omega)
  have hbr_B : ∀ {b : (ℤ × ℤ) × (ℤ × ℤ)},
      b ∈ chainEdges (properHalfBoundary n ++ [((properHalfK n : ℤ), (n : ℤ) - 4)]) →
      ¬ LatticeSegmentsCross ((properHalfK n : ℤ) + 1, 6) ((properHalfK n : ℤ), 6) b.1 b.2 := by
    intro b hb
    rcases properHalfBoundary_edges_region hn hb with h | h | h
    · exact not_latticeSegmentsCross_of_y_ge (by dsimp; omega)
    · exact not_latticeSegmentsCross_of_y_le (by dsimp; omega)
    · exact not_latticeSegmentsCross_of_x_le (by dsimp; omega)
  intro e₁ he₁ e₂ he₂ _
  rcases mem_cycleEdges_properHalfVertices hn he₁ with h1 | rfl | h1 <;>
    rcases mem_cycleEdges_properHalfVertices hn he₂ with h2 | rfl | h2
  · exact properHalfM_nocross hn h1 h2
  · exact fun hc ↦ hbr_M h1 (not_latticeSegmentsCross_symm hc)
  · exact hM_B h1 h2
  · exact hbr_M h2
  · exact not_latticeSegmentsCross_of_shared (Or.inl rfl)
  · exact hbr_B h2
  · exact fun hc ↦ hM_B h2 h1 (not_latticeSegmentsCross_symm hc)
  · exact fun hc ↦ hbr_B h1 (not_latticeSegmentsCross_symm hc)
  · exact properHalfBoundary_edges_nocross hn h1 h2

private lemma properHalfVertices_triples_proper {n : ℕ} (hn : 12 ≤ n) :
    ∀ t ∈ cycleTriples (properHalfVertices n), latticeCross t.1 t.2.1 t.2.2 ≠ 0 := by
  have hk := (properHalfK_spec hn).1
  obtain ⟨sufM, hM⟩ := properHalfM_head2 hn
  obtain ⟨preM, hMlast⟩ := properHalfM_last2 hn
  obtain ⟨R, hBhead⟩ := properHalfBoundary_head2 hn
  obtain ⟨I, hBlast⟩ := properHalfBoundary_last2 n
  have hVlen : (properHalfVertices n).length = n * n := properHalfVertices_length hn
  have hVcons : properHalfVertices n =
      ((properHalfK n : ℤ), (n : ℤ) - 4) ::
        (2 * (properHalfK n : ℤ), (n : ℤ) - 5) :: (sufM ++ properHalfBoundary n) := by
    rw [properHalfVertices_eq_M_append, hM]; rfl
  have hv0 : ((properHalfK n : ℤ), (n : ℤ) - 4) =
      (properHalfVertices n)[0]'(by rw [hVlen]; nlinarith) := by
    simp [hVcons]
  have hv1 : (2 * (properHalfK n : ℤ), (n : ℤ) - 5) =
      (properHalfVertices n)[1]'(by rw [hVlen]; nlinarith) := by
    simp [hVcons]
  intro t ht
  have htL := mem_cycleTriples_imp_mem_triplesL hVlen (by nlinarith) hv0 hv1 ht
  rw [properHalfVertices_eq_M_append, hBhead] at htL
  let B₀ : List (ℤ × ℤ) := [((properHalfK n : ℤ), 6), ((properHalfK n : ℤ), 5)]
  have hBsplit : ((properHalfK n : ℤ), 6) :: ((properHalfK n : ℤ), 5) :: R ++
      [((properHalfK n : ℤ), (n : ℤ) - 4), (2 * (properHalfK n : ℤ), (n : ℤ) - 5)] =
      B₀ ++ (R ++ [((properHalfK n : ℤ), (n : ℤ) - 4), (2 * (properHalfK n : ℤ), (n : ℤ) - 5)]) :=
    by simp [B₀]
  rw [List.append_assoc, hBsplit, ← List.append_assoc] at htL
  rcases mem_triplesL_append_of_slice (properHalfM n) B₀ _ (by simp [B₀]) htL with hMB | hBR
  · rw [hMlast] at hMB
    simp only [B₀, List.append_assoc, List.cons_append, List.nil_append] at hMB
    rw [triplesL_append_two_two, List.mem_append, List.mem_cons, List.mem_singleton] at hMB
    rcases hMB with h | rfl | rfl
    · exact properHalfM_triples hn t (by simpa [hMlast] using h)
    · rw [latticeCross_def]; ring_nf; omega
    · rw [latticeCross_def]; ring_nf; omega
  · have hBR' : t ∈ triplesL (properHalfBoundary n ++
        [((properHalfK n : ℤ), (n : ℤ) - 4), (2 * (properHalfK n : ℤ), (n : ℤ) - 5)]) := by
      simpa [B₀, hBhead] using hBR
    rw [hBlast, List.append_assoc, List.cons_append, List.cons_append, List.nil_append,
      triplesL_append_two_two, List.mem_append, List.mem_cons, List.mem_singleton] at hBR'
    rcases hBR' with h | rfl | rfl
    · have hmem : t ∈ triplesL (properHalfBoundary n ++ [((properHalfK n : ℤ), (n : ℤ) - 4)]) :=
        triplesL_subset_append_left _ _ (by simpa [hBlast] using h)
      obtain ⟨i, hi, rfl⟩ := mem_triplesL_iff_getElem _ hmem
      exact properHalfBoundary_triples_nonzero hn i hi
    · rw [latticeCross_def]; ring_nf; omega
    · rw [latticeCross_def]; ring_nf; omega

/-- For `12 ≤ n`, `properHalfPolygon n hlen` is a proper simple grid $n^2$-gon on
$\mathcal{A}_n$. -/
theorem isProperGridPolygon_properHalfPolygon {n : ℕ} (hn : 12 ≤ n)
    (hlen : (properHalfVertices n).length = n * n) :
    IsProperGridPolygon n (properHalfPolygon n hlen) := by
  rw [properHalfPolygon_def]
  exact isProperGridPolygon_listToCycle (by nlinarith) (properHalfVertices n) hlen
    (properHalfVertices_nodup hn) (properHalfVertices_mem_gridFinset hn)
    (properHalfVertices_edges_primitive hn) (properHalfVertices_edges_nocross hn)
    (properHalfVertices_triples_proper hn)

/-- The $\theta = 1/2$ polygon satisfies the squared edge-length lower bound
`(n - 10) * (2 * properHalfK n - 1) * (properHalfK n) ^ 2 ≤ cycleSqSum (properHalfVertices n)`
for all `12 ≤ n`. -/
theorem properHalf_sqSum_ge {n : ℕ} (hn : 12 ≤ n) :
    (n - 10) * (2 * properHalfK n - 1) * (properHalfK n) ^ 2 ≤
      cycleSqSum (properHalfVertices n) := by
  obtain ⟨suf, hM⟩ := properHalfM_head2 hn
  have hVcons : properHalfVertices n =
      ((properHalfK n : ℤ), (n : ℤ) - 4) ::
        ((2 * (properHalfK n : ℤ), (n : ℤ) - 5) :: suf ++ properHalfBoundary n) := by
    rw [properHalfVertices_eq_M_append, hM]; rfl
  have h1 : (n - 10) * (2 * properHalfK n - 1) * (properHalfK n) ^ 2 ≤
      chainSqSum (properHalfM n) := properHalfM_chainSqSum_ge hn
  have h2 : chainSqSum (properHalfM n) ≤ chainSqSum (properHalfVertices n) := by
    rw [properHalfVertices_eq_M_append]; exact chainSqSum_le_append_left _ _
  have h3 : chainSqSum (properHalfVertices n) ≤ cycleSqSum (properHalfVertices n) := by
    rw [hVcons, cycleSqSum_cons]; omega
  exact h1.trans (h2.trans h3)

/-- Asymptotic lower bound on $a_0(n) / n^4$: $\liminf_{n \to \infty} a_0(n) / n^4 \ge 1/4$. -/
theorem liminf_seqA0_div_pow_four_ge :
    (1 / 4 : ℝ) ≤ Filter.liminf (fun n : ℕ ↦ (seqA0 n : ℝ) / (n : ℝ) ^ 4) Filter.atTop := by
  let f : ℕ → ℝ := fun n ↦
    if 12 ≤ n then (1 - 10 / (n : ℝ)) * (1 - 4 / (n : ℝ)) * (1 - 3 / (n : ℝ)) ^ 2 / 4
    else 1 / 4
  have h10 : Filter.Tendsto (fun n : ℕ ↦ (10 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h4 : Filter.Tendsto (fun n : ℕ ↦ (4 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h3 : Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hraw : Filter.Tendsto
      (fun n : ℕ ↦ (1 - 10 / (n : ℝ)) * (1 - 4 / (n : ℝ)) * (1 - 3 / (n : ℝ)) ^ 2 / 4)
      Filter.atTop (nhds (1 / 4)) := by
    simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).sub h10).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h4)).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h3).pow 2)).div_const 4
  have hlim : Filter.Tendsto f Filter.atTop (nhds (1 / 4)) :=
    hraw.congr' (by filter_upwards [Filter.eventually_ge_atTop 12] with n hn; simp [f, hn])
  have h_le : ∀ᶠ n in Filter.atTop, f n ≤ (seqA0 n : ℝ) / (n : ℝ) ^ 4 := by
    filter_upwards [Filter.eventually_ge_atTop 12] with n hn
    have hk := properHalfK_spec hn
    have hpoly := properHalf_sqSum_ge hn
    have hseq : (n - 10) * (2 * properHalfK n - 1) * (properHalfK n) ^ 2 ≤ seqA0 n :=
      hpoly.trans (cycleSqSum_le_seqA0 (by nlinarith) (properHalfVertices n)
        (properHalfVertices_length hn) (properHalfVertices_nodup hn)
        (properHalfVertices_mem_gridFinset hn) (properHalfVertices_edges_primitive hn)
        (properHalfVertices_edges_nocross hn) (properHalfVertices_triples_proper hn))
    have hnat : (n - 10) * (n - 4) * (n - 3) ^ 2 ≤ 4 * seqA0 n := by
      have h2k : n - 3 ≤ 2 * properHalfK n := by omega
      have h2k1 : n - 4 ≤ 2 * properHalfK n - 1 := by omega
      calc (n - 10) * (n - 4) * (n - 3) ^ 2
          ≤ (n - 10) * (2 * properHalfK n - 1) * (2 * properHalfK n) ^ 2 := by gcongr
        _ = 4 * ((n - 10) * (2 * properHalfK n - 1) * (properHalfK n) ^ 2) := by ring
        _ ≤ 4 * seqA0 n := by gcongr
    have hZ : ((n : ℝ) - 10) * ((n : ℝ) - 4) * ((n : ℝ) - 3) ^ 2 ≤ 4 * (seqA0 n : ℝ) := by
      have hZ' : (((n - 10) * (n - 4) * (n - 3) ^ 2 : ℕ) : ℝ) ≤ (4 * seqA0 n : ℕ) := by
        exact_mod_cast hnat
      have hsub10 : ((n - 10 : ℕ) : ℝ) = (n : ℝ) - 10 := by
        rw [Nat.cast_sub (by omega : 10 ≤ n)]; norm_num
      have hsub4 : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by
        rw [Nat.cast_sub (by omega : 4 ≤ n)]; norm_num
      have hsub3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
      push_cast at hZ'; rwa [hsub10, hsub4, hsub3] at hZ'
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hf_eq : f n =
        ((n : ℝ) - 10) * ((n : ℝ) - 4) * ((n : ℝ) - 3) ^ 2 / (4 * (n : ℝ) ^ 4) := by
      simp only [f, hn, ↓reduceIte]; field_simp [hnpos.ne']
    rw [hf_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hZ (by positivity : 0 ≤ (n : ℝ) ^ 4)
    linarith
  have hbd_lower : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop f := by
    refine Filter.isBoundedUnder_of ⟨0, fun n ↦ ?_⟩
    by_cases hn : 12 ≤ n
    · simp only [f, hn, ↓reduceIte]
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 10 ≤ n)
      have h1 : 0 ≤ 1 - 10 / (n : ℝ) := sub_nonneg.mpr ((div_le_one hnpos).mpr hn10)
      have h2 : 0 ≤ 1 - 4 / (n : ℝ) := sub_nonneg.mpr ((div_le_one hnpos).mpr (by linarith))
      positivity
    · simp only [f, hn, ↓reduceIte]; norm_num
  have hseq_ub : ∀ n : ℕ, (seqA0 n : ℝ) / (n : ℝ) ^ 4 ≤ 2 := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have hA_le : seqA0 n ≤ 2 * (n * n) * (n * n) :=
        (seqA0_le_seqA n).trans <| seqA_le_of_forall fun L hL ↦ by
          obtain ⟨m, hm, hle⟩ := hL.exists_nat_sqEdgeSum_le; rw [← hm]; exact_mod_cast hle
      have hA_R : (seqA0 n : ℝ) ≤ 2 * (n : ℝ) ^ 4 := by
        have : ((seqA0 n : ℕ) : ℝ) ≤ ((2 * (n * n) * (n * n) : ℕ) : ℝ) := by exact_mod_cast hA_le
        push_cast at this; linarith [show 2 * ((n : ℝ) * n) * (n * n) = 2 * (n : ℝ) ^ 4 by ring]
      exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hn) 4)).mpr hA_R
  have hliminf := Filter.liminf_le_liminf h_le hbd_lower
    (Filter.isCoboundedUnder_ge_of_le Filter.atTop hseq_ub)
  rwa [hlim.liminf_eq] at hliminf

end Papers.arxiv_2311_03011
