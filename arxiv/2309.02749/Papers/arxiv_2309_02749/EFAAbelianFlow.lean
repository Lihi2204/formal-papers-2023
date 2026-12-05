module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2309_02749.Prelims
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 6a): Directed Multigraph Eulerian Trails and Small Nonnegative Integer Solutions

Combinatorial and linear-algebraic engine supporting the decidability theorem (`main.tex:437-439`)
for EFAs over finitely generated abelian groups in Section 4 of Victor Mitrana and Mihaela Păun,
*"On the Degree of Extension of Some Models Defining Non-Regular Languages"* (`arXiv:2309.02749`).

## Main definitions

* `Papers.arxiv_2309_02749.EdgeWalk`: indexed edge-sequence walk relation on a labeled digraph.
* `Papers.arxiv_2309_02749.edgeOutDeg`, `edgeInDeg`, `activeEdgePairs`: Kirchhoff degree sums
  and active-edge graph induced by an edge-multiplicity vector.
* `Papers.arxiv_2309_02749.linSysBound`: explicit constructive upper bound on a minimal
  nonnegative integer solution to `A *ᵥ y = b`.

## Main results

* `exists_edgeWalk_counts_iff`: directed multigraph Eulerian trail characterization via Kirchhoff
  balance and `listReachable` connectivity.
* `exists_bounded_nat_sol`: every solvable nonnegative integer linear system `A *ᵥ y = b` admits a
  solution bounded entrywise by `linSysBound m W B n`.
-/

public section

namespace Papers.arxiv_2309_02749

open Matrix

/-! ### Directed multigraph Eulerian trail theorem -/

/-- Walk on vertices `ℕ` using indexed edges from `edges : List (ℕ × ℕ × α)`. -/
inductive EdgeWalk {α : Type*} (edges : List (ℕ × ℕ × α)) :
    ℕ → ℕ → List (Fin edges.length) → Prop
  | nil (p : ℕ) : EdgeWalk edges p p []
  | cons {p q : ℕ} (i : Fin edges.length) {is : List (Fin edges.length)}
      (hsrc : (edges[i.val]'i.isLt).1 = p)
      (hrest : EdgeWalk edges (edges[i.val]'i.isLt).2.1 q is) :
      EdgeWalk edges p q (i :: is)

/-- Concatenation of `EdgeWalk`s. -/
theorem EdgeWalk.trans {α : Type*} {edges : List (ℕ × ℕ × α)} {p r q : ℕ}
    {is₁ is₂ : List (Fin edges.length)}
    (h₁ : EdgeWalk edges p r is₁) (h₂ : EdgeWalk edges r q is₂) :
    EdgeWalk edges p q (is₁ ++ is₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons i hsrc _ ih => exact EdgeWalk.cons i hsrc (ih h₂)

/-- Out-degree of vertex `v` under edge multiplicities `x`. -/
@[expose] def edgeOutDeg {α : Type*} (edges : List (ℕ × ℕ × α))
    (x : Fin edges.length → ℕ) (v : ℕ) : ℕ :=
  ∑ i : Fin edges.length, if (edges[i.val]'i.isLt).1 = v then x i else 0

/-- Sum formula for `edgeOutDeg`. -/
theorem edgeOutDeg_eq {α : Type*} (edges : List (ℕ × ℕ × α))
    (x : Fin edges.length → ℕ) (v : ℕ) :
    edgeOutDeg edges x v =
      ∑ i : Fin edges.length, if (edges[i.val]'i.isLt).1 = v then x i else 0 := rfl

/-- In-degree of vertex `v` under edge multiplicities `x`. -/
@[expose] def edgeInDeg {α : Type*} (edges : List (ℕ × ℕ × α))
    (x : Fin edges.length → ℕ) (v : ℕ) : ℕ :=
  ∑ i : Fin edges.length, if (edges[i.val]'i.isLt).2.1 = v then x i else 0

/-- Sum formula for `edgeInDeg`. -/
theorem edgeInDeg_eq {α : Type*} (edges : List (ℕ × ℕ × α))
    (x : Fin edges.length → ℕ) (v : ℕ) :
    edgeInDeg edges x v =
      ∑ i : Fin edges.length, if (edges[i.val]'i.isLt).2.1 = v then x i else 0 := rfl

/-- Active directed edge pairs `(u, v)` with strictly positive multiplicity `x i > 0`. -/
@[expose] def activeEdgePairs {α : Type*} (edges : List (ℕ × ℕ × α))
    (x : Fin edges.length → ℕ) : List (ℕ × ℕ) :=
  (List.finRange edges.length).filterMap fun i ↦
    if 0 < x i then some ((edges[i.val]'i.isLt).1, (edges[i.val]'i.isLt).2.1) else none

/-- FilterMap formula for `activeEdgePairs`. -/
theorem activeEdgePairs_eq {α : Type*} (edges : List (ℕ × ℕ × α))
    (x : Fin edges.length → ℕ) :
    activeEdgePairs edges x =
      (List.finRange edges.length).filterMap fun i ↦
        if 0 < x i then some ((edges[i.val]'i.isLt).1, (edges[i.val]'i.isLt).2.1) else none := rfl

private lemma edgeOutDeg_add {α : Type*} (edges : List (ℕ × ℕ × α))
    (x y : Fin edges.length → ℕ) (v : ℕ) :
    edgeOutDeg edges (fun i ↦ x i + y i) v = edgeOutDeg edges x v + edgeOutDeg edges y v := by
  simp only [edgeOutDeg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> rfl

private lemma edgeInDeg_add {α : Type*} (edges : List (ℕ × ℕ × α))
    (x y : Fin edges.length → ℕ) (v : ℕ) :
    edgeInDeg edges (fun i ↦ x i + y i) v = edgeInDeg edges x v + edgeInDeg edges y v := by
  simp only [edgeInDeg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> rfl

private lemma edgeOutDeg_cons {α : Type*} (edges : List (ℕ × ℕ × α))
    (i : Fin edges.length) (is : List (Fin edges.length)) (v : ℕ) :
    edgeOutDeg edges (fun j ↦ (i :: is).count j) v =
      (if (edges[i.val]'i.isLt).1 = v then 1 else 0) +
        edgeOutDeg edges (fun j ↦ is.count j) v := by
  have hcnt : ∀ j : Fin edges.length,
      (i :: is).count j = (if j = i then 1 else 0) + is.count j := by
    intro j; rw [List.count_cons]
    by_cases h : j = i
    · subst h; simp; omega
    · have hne : (i == j) = false := beq_false_of_ne (Ne.symm h)
      simp [h, hne]
  simp_rw [hcnt]
  rw [edgeOutDeg_add]
  congr 1
  simp only [edgeOutDeg]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma edgeInDeg_cons {α : Type*} (edges : List (ℕ × ℕ × α))
    (i : Fin edges.length) (is : List (Fin edges.length)) (v : ℕ) :
    edgeInDeg edges (fun j ↦ (i :: is).count j) v =
      (if (edges[i.val]'i.isLt).2.1 = v then 1 else 0) +
        edgeInDeg edges (fun j ↦ is.count j) v := by
  have hcnt : ∀ j : Fin edges.length,
      (i :: is).count j = (if j = i then 1 else 0) + is.count j := by
    intro j; rw [List.count_cons]
    by_cases h : j = i
    · subst h; simp; omega
    · have hne : (i == j) = false := beq_false_of_ne (Ne.symm h)
      simp [h, hne]
  simp_rw [hcnt]
  rw [edgeInDeg_add]
  congr 1
  simp only [edgeInDeg]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma edgeWalk_balance {α : Type*} {edges : List (ℕ × ℕ × α)} {s t : ℕ}
    {is : List (Fin edges.length)} (h : EdgeWalk edges s t is) (v : ℕ) :
    (edgeOutDeg edges (fun i ↦ is.count i) v : ℤ) -
      (edgeInDeg edges (fun i ↦ is.count i) v : ℤ) =
    (if v = s then (1 : ℤ) else 0) - (if v = t then (1 : ℤ) else 0) := by
  induction h with
  | nil p => simp [edgeOutDeg, edgeInDeg]
  | @cons p q i rest hsrc _ ih =>
    rw [edgeOutDeg_cons, edgeInDeg_cons]
    push_cast
    rw [show (if (edges[i.val]'i.isLt).1 = v then (1 : ℤ) else 0) +
        (edgeOutDeg edges (fun j ↦ rest.count j) v : ℤ) -
        ((if (edges[i.val]'i.isLt).2.1 = v then (1 : ℤ) else 0) +
          (edgeInDeg edges (fun j ↦ rest.count j) v : ℤ)) =
        ((if (edges[i.val]'i.isLt).1 = v then (1 : ℤ) else 0) -
          (if (edges[i.val]'i.isLt).2.1 = v then (1 : ℤ) else 0)) +
        ((edgeOutDeg edges (fun j ↦ rest.count j) v : ℤ) -
          (edgeInDeg edges (fun j ↦ rest.count j) v : ℤ)) by ring, ih, hsrc]
    have h1 : (p = v) ↔ (v = p) := eq_comm
    have h2 : ((edges[i.val]'i.isLt).2.1 = v) ↔ (v = (edges[i.val]'i.isLt).2.1) := eq_comm
    simp only [h1, h2]
    split_ifs <;> ring

private lemma edgeWalk_reachable_of_mem {α : Type*} {edges : List (ℕ × ℕ × α)}
    {V s t : ℕ} (hedges : ∀ e ∈ edges, e.1 < V ∧ e.2.1 < V) (hs : s < V)
    {is : List (Fin edges.length)} (hw : EdgeWalk edges s t is)
    {i : Fin edges.length} (hi : i ∈ is) :
    (edges[i.val]'i.isLt).1 ∈ listReachable (activeEdgePairs edges (fun j ↦ is.count j)) [s] V := by
  have hrt : ∀ {u w : ℕ} {js : List (Fin edges.length)},
      EdgeWalk edges u w js → (∀ j ∈ js, j ∈ is) →
      ∀ j ∈ js, Relation.ReflTransGen
        (fun a b ↦ (a, b) ∈ activeEdgePairs edges (fun k ↦ is.count k)) u
        (edges[j.val]'j.isLt).1 := by
    intro u w js hjs
    induction hjs with
    | nil _ => intro _ _ h; cases h
    | @cons p q e rest hsrc _ ih =>
      intro hsub j hj
      rcases List.mem_cons.mp hj with rfl | hj'
      · rw [hsrc]
      · have he_act : (p, (edges[e.val]'e.isLt).2.1) ∈
            activeEdgePairs edges (fun k ↦ is.count k) := by
          rw [← hsrc]
          simp only [activeEdgePairs, List.mem_filterMap]
          refine ⟨e, List.mem_finRange e, ?_⟩
          have hpos : 0 < is.count e := List.count_pos_iff.mpr (hsub e List.mem_cons_self)
          simp [hpos]
        exact Relation.ReflTransGen.head he_act
          (ih (fun k hk ↦ hsub k (List.mem_cons_of_mem _ hk)) j hj')
  have hbd_edges : ∀ e ∈ activeEdgePairs edges (fun k ↦ is.count k), e.1 < V ∧ e.2 < V := by
    intro e he
    simp only [activeEdgePairs, List.mem_filterMap] at he
    rcases he with ⟨j, _, hj⟩
    split_ifs at hj with hpos
    · simp only [Option.some.injEq] at hj; subst hj
      exact hedges (edges[j.val]'j.isLt) (List.getElem_mem j.isLt)
  exact mem_listReachable_bound _ [s] V (by simpa using hs) hbd_edges List.mem_cons_self
    (hrt hw (fun _ h ↦ h) i hi)

private lemma exists_walk_of_excess {α : Type*} (edges : List (ℕ × ℕ × α)) :
    ∀ (N : ℕ) (r : Fin edges.length → ℕ) (s t : ℕ),
      ∑ i, r i = N → s ≠ t →
      (∀ v, (edgeOutDeg edges r v : ℤ) - (edgeInDeg edges r v : ℤ) =
        (if v = s then 1 else 0) - (if v = t then 1 else 0)) →
      ∃ is : List (Fin edges.length), EdgeWalk edges s t is ∧ ∀ i, is.count i ≤ r i := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro r s t hsum hst hbal
    have hbal_s := hbal s
    simp only [↓reduceIte, hst, sub_zero] at hbal_s
    have hout_pos : 0 < edgeOutDeg edges r s := by omega
    have hex_i : ∃ i : Fin edges.length, (edges[i.val]'i.isLt).1 = s ∧ 0 < r i := by
      by_contra hno
      push Not at hno
      have h0 : edgeOutDeg edges r s = 0 := by
        apply Finset.sum_eq_zero; intro i _
        split_ifs with hsrc
        · exact Nat.eq_zero_of_le_zero (hno i hsrc)
        · rfl
      omega
    rcases hex_i with ⟨i₀, hi₀_src, hi₀_pos⟩
    let s' := (edges[i₀.val]'i₀.isLt).2.1
    by_cases hs't : s' = t
    · refine ⟨[i₀], EdgeWalk.cons i₀ hi₀_src
          (by rw [show (edges[i₀.val]'i₀.isLt).2.1 = t from hs't]; exact .nil t), fun j ↦ ?_⟩
      by_cases hji : j = i₀
      · subst hji; simp; omega
      · simp [Ne.symm hji]
    · let r' : Fin edges.length → ℕ := fun j ↦ if j = i₀ then r j - 1 else r j
      have hsum_r' : ∑ j, r' j < N := by
        rw [← hsum]
        have hlt : r' i₀ < r i₀ := by simp only [r', ↓reduceIte]; omega
        exact Finset.sum_lt_sum (fun j _ ↦ by dsimp only [r']; split_ifs <;> omega)
          ⟨i₀, Finset.mem_univ i₀, hlt⟩
      have hout_r' : ∀ v, edgeOutDeg edges r v =
          (if (edges[i₀.val]'i₀.isLt).1 = v then 1 else 0) + edgeOutDeg edges r' v := by
        intro v
        have hadd : r = fun j ↦ (if j = i₀ then 1 else 0) + r' j := by
          funext j; dsimp only [r']; split_ifs with h <;> [subst h; skip] <;> omega
        conv_lhs => rw [hadd]
        rw [edgeOutDeg_add]
        congr 1
        simp only [edgeOutDeg]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      have hin_r' : ∀ v, edgeInDeg edges r v =
          (if (edges[i₀.val]'i₀.isLt).2.1 = v then 1 else 0) + edgeInDeg edges r' v := by
        intro v
        have hadd : r = fun j ↦ (if j = i₀ then 1 else 0) + r' j := by
          funext j; dsimp only [r']; split_ifs with h <;> [subst h; skip] <;> omega
        conv_lhs => rw [hadd]
        rw [edgeInDeg_add]
        congr 1
        simp only [edgeInDeg]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      have hbal_r' : ∀ v, (edgeOutDeg edges r' v : ℤ) - (edgeInDeg edges r' v : ℤ) =
          (if v = s' then 1 else 0) - (if v = t then 1 else 0) := by
        intro v
        have hv := hbal v
        rw [hout_r' v, hin_r' v, hi₀_src] at hv
        push_cast at hv
        have h1 : (s = v) ↔ (v = s) := eq_comm
        have h2 : (s' = v) ↔ (v = s') := eq_comm
        simp only [s', h1, h2] at hv ⊢
        split_ifs at hv ⊢ <;> omega
      rcases ih (∑ j, r' j) hsum_r' r' s' t rfl hs't hbal_r' with ⟨rest, hrest_w, hrest_le⟩
      refine ⟨i₀ :: rest, EdgeWalk.cons i₀ hi₀_src hrest_w, fun j ↦ ?_⟩
      have hj := hrest_le j
      dsimp only [r'] at hj
      rw [List.count_cons]
      by_cases hji : j = i₀
      · subst hji; simp only [beq_self_eq_true, ↓reduceIte] at hj ⊢; omega
      · have hne : (i₀ == j) = false := beq_false_of_ne (Ne.symm hji)
        simp only [hji, hne, Bool.false_eq_true, ↓reduceIte] at hj ⊢; omega

private lemma exists_nonempty_closed_walk {α : Type*} (edges : List (ℕ × ℕ × α))
    (r : Fin edges.length → ℕ) (v : ℕ)
    (hbal : ∀ u, (edgeOutDeg edges r u : ℤ) - (edgeInDeg edges r u : ℤ) = 0)
    (hout : 0 < edgeOutDeg edges r v) :
    ∃ q : List (Fin edges.length), q ≠ [] ∧ EdgeWalk edges v v q ∧ ∀ i, q.count i ≤ r i := by
  have hex_i : ∃ i : Fin edges.length, (edges[i.val]'i.isLt).1 = v ∧ 0 < r i := by
    by_contra hno
    push Not at hno
    have h0 : edgeOutDeg edges r v = 0 := by
      apply Finset.sum_eq_zero; intro i _
      split_ifs with hsrc
      · exact Nat.eq_zero_of_le_zero (hno i hsrc)
      · rfl
    omega
  rcases hex_i with ⟨i₀, hi₀_src, hi₀_pos⟩
  let v' := (edges[i₀.val]'i₀.isLt).2.1
  by_cases hv'v : v' = v
  · refine ⟨[i₀], List.cons_ne_nil _ _, EdgeWalk.cons i₀ hi₀_src
        (by rw [show (edges[i₀.val]'i₀.isLt).2.1 = v from hv'v]; exact .nil v), fun j ↦ ?_⟩
    by_cases hji : j = i₀
    · subst hji; simp; omega
    · simp [Ne.symm hji]
  · let r' : Fin edges.length → ℕ := fun j ↦ if j = i₀ then r j - 1 else r j
    have hout_r' : ∀ u, edgeOutDeg edges r u =
        (if (edges[i₀.val]'i₀.isLt).1 = u then 1 else 0) + edgeOutDeg edges r' u := by
      intro u
      have hadd : r = fun j ↦ (if j = i₀ then 1 else 0) + r' j := by
        funext j; dsimp only [r']; split_ifs with h <;> [subst h; skip] <;> omega
      conv_lhs => rw [hadd]
      rw [edgeOutDeg_add]; congr 1; simp only [edgeOutDeg]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    have hin_r' : ∀ u, edgeInDeg edges r u =
        (if (edges[i₀.val]'i₀.isLt).2.1 = u then 1 else 0) + edgeInDeg edges r' u := by
      intro u
      have hadd : r = fun j ↦ (if j = i₀ then 1 else 0) + r' j := by
        funext j; dsimp only [r']; split_ifs with h <;> [subst h; skip] <;> omega
      conv_lhs => rw [hadd]
      rw [edgeInDeg_add]; congr 1; simp only [edgeInDeg]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    have hbal_r' : ∀ u, (edgeOutDeg edges r' u : ℤ) - (edgeInDeg edges r' u : ℤ) =
        (if u = v' then 1 else 0) - (if u = v then 1 else 0) := by
      intro u
      have hu := hbal u
      rw [hout_r' u, hin_r' u, hi₀_src] at hu
      push_cast at hu
      have h1 : (v = u) ↔ (u = v) := eq_comm
      have h2 : (v' = u) ↔ (u = v') := eq_comm
      simp only [v', h1, h2] at hu ⊢
      split_ifs at hu ⊢ <;> omega
    rcases exists_walk_of_excess edges (∑ j, r' j) r' v' v rfl hv'v hbal_r' with
      ⟨rest, hrest_w, hrest_le⟩
    refine ⟨i₀ :: rest, List.cons_ne_nil _ _, EdgeWalk.cons i₀ hi₀_src hrest_w, fun j ↦ ?_⟩
    have hj := hrest_le j; dsimp only [r'] at hj; rw [List.count_cons]
    by_cases hji : j = i₀
    · subst hji; simp only [beq_self_eq_true, ↓reduceIte] at hj ⊢; omega
    · have hne : (i₀ == j) = false := beq_false_of_ne (Ne.symm hji)
      simp only [hji, hne, Bool.false_eq_true, ↓reduceIte] at hj ⊢; omega

private def EdgeWalk.Visited {α : Type*} {edges : List (ℕ × ℕ × α)} {s t : ℕ}
    (is : List (Fin edges.length)) (v : ℕ) : Prop :=
  ∃ is₁ is₂, is = is₁ ++ is₂ ∧ EdgeWalk edges s v is₁ ∧ EdgeWalk edges v t is₂

private lemma edgeWalk_visited_mem_dst {α : Type*} {edges : List (ℕ × ℕ × α)} {s t : ℕ}
    {is : List (Fin edges.length)} (hw : EdgeWalk edges s t is)
    {i : Fin edges.length} (hi : i ∈ is) :
    EdgeWalk.Visited (s := s) (t := t) is (edges[i.val]'i.isLt).2.1 := by
  induction hw with
  | nil _ => cases hi
  | @cons p q e rest hsrc hrest ih =>
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact ⟨[i], rest, rfl, EdgeWalk.cons i hsrc (.nil _), hrest⟩
    · rcases ih hi' with ⟨is₁, is₂, rfl, h₁, h₂⟩
      exact ⟨e :: is₁, is₂, rfl, EdgeWalk.cons e hsrc h₁, h₂⟩

/-- Directed multigraph Eulerian trail characterization: there exists a walk from `s` to `t`
using each edge `i` exactly `x i` times iff Kirchhoff balance holds at every vertex and every
active edge's source is reachable from `s` along active edges. -/
theorem exists_edgeWalk_counts_iff {α : Type*} (edges : List (ℕ × ℕ × α))
    (V s t : ℕ) (hedges : ∀ e ∈ edges, e.1 < V ∧ e.2.1 < V) (hs : s < V)
    (x : Fin edges.length → ℕ) :
    (∃ is : List (Fin edges.length), EdgeWalk edges s t is ∧ ∀ i, is.count i = x i) ↔
      (∀ v, (edgeOutDeg edges x v : ℤ) - (edgeInDeg edges x v : ℤ) =
        (if v = s then 1 else 0) - (if v = t then 1 else 0)) ∧
      (∀ i : Fin edges.length, 0 < x i →
        (edges[i.val]'i.isLt).1 ∈ listReachable (activeEdgePairs edges x) [s] V) := by
  constructor
  · rintro ⟨is, hw, hcnt⟩
    have hxe : (fun i ↦ is.count i) = x := funext hcnt
    refine ⟨fun v ↦ ?_, fun i hi ↦ ?_⟩
    · rw [← hxe]; exact edgeWalk_balance hw v
    · rw [← hxe]
      exact edgeWalk_reachable_of_mem hedges hs hw (List.count_pos_iff.mp (hcnt i ▸ hi))
  · rintro ⟨hbal, hreach⟩
    have hinit : ∃ is : List (Fin edges.length),
        EdgeWalk edges s t is ∧ ∀ i, is.count i ≤ x i := by
      by_cases hst : s = t
      · subst hst; exact ⟨[], .nil s, fun _ ↦ Nat.zero_le _⟩
      · exact exists_walk_of_excess edges (∑ i, x i) x s t rfl hst hbal
    have hstep : ∀ (rem : ℕ) (is : List (Fin edges.length)),
        EdgeWalk edges s t is → (∀ i, is.count i ≤ x i) →
        ∑ i, (x i - is.count i) = rem →
        ∃ is' : List (Fin edges.length), EdgeWalk edges s t is' ∧ ∀ i, is'.count i = x i := by
      intro rem
      induction rem using Nat.strong_induction_on with
      | ind rem ih =>
        intro is hwis hle hrem
        by_cases hzero : rem = 0
        · refine ⟨is, hwis, fun i ↦ ?_⟩
          have h0 : x i - is.count i = 0 :=
            (Finset.sum_eq_zero_iff.mp (hrem.trans hzero)) i (Finset.mem_univ i)
          have := hle i; omega
        · let r : Fin edges.length → ℕ := fun i ↦ x i - is.count i
          have hex_pos : ∃ i₀ : Fin edges.length, 0 < r i₀ := by
            by_contra hno; push Not at hno
            have h0 : ∑ i, r i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hno i)
            exact hzero (hrem.symm.trans h0)
          rcases hex_pos with ⟨i₀, hi₀_pos⟩
          have hxi₀ : 0 < x i₀ := by dsimp only [r] at hi₀_pos; omega
          have hreach_i₀ := mem_listReachable_imp_reflTransGen _ [s] V _ (hreach i₀ hxi₀)
          rcases hreach_i₀ with ⟨u₀, hu₀, hrt⟩
          simp only [List.mem_singleton] at hu₀
          rw [hu₀] at hrt
          have hvis_s : EdgeWalk.Visited (s := s) (t := t) is s := ⟨[], is, rfl, .nil s, hwis⟩
          have hfind : ∀ {u w : ℕ},
              Relation.ReflTransGen (fun a b ↦ (a, b) ∈ activeEdgePairs edges x) u w →
              EdgeWalk.Visited (s := s) (t := t) is u →
              (0 < edgeOutDeg edges r w) →
              ∃ v, EdgeWalk.Visited (s := s) (t := t) is v ∧ 0 < edgeOutDeg edges r v := by
            intro u w hpath
            induction hpath using Relation.ReflTransGen.head_induction_on with
            | refl => intro hvis hout; exact ⟨w, hvis, hout⟩
            | @head a b hstep_ab _ ih_p =>
              intro hvis_a hout_w
              simp only [activeEdgePairs, List.mem_filterMap] at hstep_ab
              rcases hstep_ab with ⟨e, _, he_eq⟩
              split_ifs at he_eq with he_pos
              · simp only [Option.some.injEq, Prod.mk.injEq] at he_eq
                rcases he_eq with ⟨ha_eq, hb_eq⟩
                by_cases hre : 0 < r e
                · refine ⟨a, hvis_a, ?_⟩
                  have hle_sum : (if (edges[e.val]'e.isLt).1 = a then r e else 0) ≤
                      edgeOutDeg edges r a :=
                    Finset.single_le_sum
                      (f := fun j ↦ if (edges[j.val]'j.isLt).1 = a then r j else 0)
                      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
                  simp only [ha_eq, ↓reduceIte] at hle_sum; omega
                · have he_in_is : e ∈ is := by
                    rw [← List.count_pos_iff]; dsimp only [r] at hre; omega
                  have hvis_b : EdgeWalk.Visited (s := s) (t := t) is b :=
                    hb_eq ▸ edgeWalk_visited_mem_dst hwis he_in_is
                  exact ih_p hvis_b hout_w
          have hout_i₀ : 0 < edgeOutDeg edges r (edges[i₀.val]'i₀.isLt).1 := by
            let v₀ := (edges[i₀.val]'i₀.isLt).1
            have hle_sum : (if (edges[i₀.val]'i₀.isLt).1 = v₀ then r i₀ else 0) ≤
                edgeOutDeg edges r v₀ :=
              Finset.single_le_sum
                (f := fun j ↦ if (edges[j.val]'j.isLt).1 = v₀ then r j else 0)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
            simp only [v₀, ↓reduceIte] at hle_sum; omega
          rcases hfind hrt hvis_s hout_i₀ with ⟨v, ⟨is₁, is₂, rfl, hw₁, hw₂⟩, hout_v⟩
          have hr_bal : ∀ u, (edgeOutDeg edges r u : ℤ) - (edgeInDeg edges r u : ℤ) = 0 := by
            intro u
            have hsum_x : x = fun j ↦ (is₁ ++ is₂).count j + r j := by
              funext j; have := hle j; dsimp only [r]; omega
            have hbx := hbal u
            have hbw := edgeWalk_balance hwis u
            conv_lhs at hbx => rw [hsum_x]
            rw [edgeOutDeg_add, edgeInDeg_add] at hbx
            push_cast at hbx
            omega
          rcases exists_nonempty_closed_walk edges r v hr_bal hout_v with ⟨q, hq_ne, hqw, hq_le⟩
          let is' := is₁ ++ q ++ is₂
          have hwis' : EdgeWalk edges s t is' := (hw₁.trans hqw).trans hw₂
          have hcnt' : ∀ j, is'.count j = (is₁ ++ is₂).count j + q.count j := by
            intro j; simp only [is', List.count_append]; omega
          have hle' : ∀ j, is'.count j ≤ x j := by
            intro j; rw [hcnt' j]; have := hq_le j; have := hle j; dsimp only [r] at *; omega
          have hrem_lt : ∑ j, (x j - is'.count j) < rem := by
            rw [← hrem]
            cases q with
            | nil => exact absurd rfl hq_ne
            | cons e₀ qrest =>
              have hlt : x e₀ - is'.count e₀ < x e₀ - (is₁ ++ is₂).count e₀ := by
                rw [hcnt' e₀, List.count_cons_self]
                have := hq_le e₀; rw [List.count_cons_self] at this
                dsimp only [r] at this; have := hle e₀; omega
              exact Finset.sum_lt_sum (fun j _ ↦ by rw [hcnt' j]; omega)
                ⟨e₀, Finset.mem_univ e₀, hlt⟩
          exact ih _ hrem_lt is' hwis' hle' rfl
    rcases hinit with ⟨is₀, hwis₀, hle₀⟩
    exact hstep _ is₀ hwis₀ hle₀ rfl

/-! ### Small nonnegative integer solutions to `A *ᵥ y = b` -/

/-- Explicit constructive upper bound on entry values of a minimal nonnegative integer solution
to an `m × n` integer linear system `A *ᵥ y = b` with `|A i j| ≤ W` and `|b i| ≤ B`. -/
@[expose] def linSysBound (m W B n : ℕ) : ℕ :=
  (B + 1) * (2 * Nat.factorial (m + 1) * (W + 1) ^ (m + 2) + 2) ^ (n + 1)

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private lemma natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

private lemma sign_natAbs_eq_one (u : ℤˣ) : (u : ℤ).natAbs = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

private lemma det_natAbs_le {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (W : ℕ)
    (hM : ∀ i j, (M i j).natAbs ≤ W) :
    M.det.natAbs ≤ Nat.factorial k * W ^ k := by
  rw [Matrix.det_apply]
  have h1 : (∑ σ : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin k, M (σ i) i)).natAbs ≤
      ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin k, M (σ i) i).natAbs :=
    natAbs_sum_le _ _
  refine le_trans h1 ?_
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin k, M (σ i) i).natAbs ≤ W ^ k := by
    intro σ
    rw [Int.natAbs_mul, sign_natAbs_eq_one, one_mul, natAbs_prod]
    calc
      ∏ i : Fin k, (M (σ i) i).natAbs ≤ ∏ _ : Fin k, W :=
        Finset.prod_le_prod fun i _ ↦ hM (σ i) i
      _ = W ^ k := by simp
  calc
    ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin k, M (σ i) i).natAbs
        ≤ ∑ _ : Equiv.Perm (Fin k), W ^ k := Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = Fintype.card (Equiv.Perm (Fin k)) * W ^ k := by simp
    _ = Nat.factorial k * W ^ k := by simp [Fintype.card_perm]

private lemma adjugate_natAbs_le {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (W : ℕ)
    (hM : ∀ i j, (M i j).natAbs ≤ W) (i j : Fin k) :
    (M.adjugate i j).natAbs ≤ Nat.factorial k * (W + 1) ^ k := by
  rw [Matrix.adjugate_apply]
  refine det_natAbs_le (M.updateRow j (Pi.single i 1)) (W + 1) fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr
    rw [Matrix.updateRow_self]
    by_cases hc : c = i
    · subst hc; simp
    · simp [Pi.single_eq_of_ne hc]
  · rw [Matrix.updateRow_ne hr]
    exact le_trans (hM r c) (Nat.le_succ W)

private lemma exists_row_subset_det_ne_zero {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℚ)
    (hcol : LinearIndependent ℚ M.col) :
    ∃ f : Fin k → Fin m, (M.submatrix f id).det ≠ 0 := by
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hlin : ∑ j : Fin k, v j • M.col j = 0 := by
      ext i
      have hi := congrFun hv i
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
    have h0 := (Fintype.linearIndependent_iff.mp hcol) v hlin
    ext j; exact h0 j
  have hrankM : M.rank = k := by
    unfold Matrix.rank
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hrankMT : Mᵀ.rank = k := by rw [Matrix.rank_transpose, hrankM]
  have hrange : LinearMap.range Mᵀ.mulVecLin = Submodule.span ℚ (Set.range M.row) := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      have heq : Mᵀ.mulVecLin u = ∑ i : Fin m, u i • M.row i := by
        ext j; simp [Matrix.vecMul, dotProduct]
      rw [heq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      ext j
      simp
  have hspan_top : Submodule.span ℚ (Set.range M.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← hrange]
    simpa [Matrix.rank, Module.finrank_fin_fun] using hrankMT
  rcases exists_linearIndependent' ℚ M.row with ⟨κ, a, ha_inj, ha_span, ha_li⟩
  have : Finite κ := Finite.of_injective a ha_inj
  have : Fintype κ := Fintype.ofFinite κ
  rw [hspan_top] at ha_span
  let b : Module.Basis κ ℚ (Fin k → ℚ) := Module.Basis.mk ha_li (le_of_eq ha_span.symm)
  have hcard : Fintype.card κ = k := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin k ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hli_sub : LinearIndependent ℚ (M.submatrix (a ∘ e) id).row := by
    have hrow_eq : (M.submatrix (a ∘ e) id).row = (M.row ∘ a) ∘ e := by
      funext i j; rfl
    rw [hrow_eq]
    exact ha_li.comp e e.injective
  have hmul : Function.Injective (M.submatrix (a ∘ e) id)ᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hlin : ∑ i : Fin k, v i • (M.submatrix (a ∘ e) id).row i = 0 := by
      ext j
      have hj := congrFun hv j
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
    have h0 := (Fintype.linearIndependent_iff.mp hli_sub) v hlin
    ext i; exact h0 i
  have hbij : Function.Bijective (M.submatrix (a ∘ e) id)ᵀ.mulVecLin :=
    ⟨hmul, LinearMap.injective_iff_surjective.mp hmul⟩
  let eqv := LinearEquiv.ofBijective _ hbij
  let B : Matrix (Fin k) (Fin k) ℚ := LinearMap.toMatrix' eqv.symm.toLinearMap
  have hBN : B * (M.submatrix (a ∘ e) id)ᵀ = 1 := by
    have h2 : (M.submatrix (a ∘ e) id)ᵀ = LinearMap.toMatrix' eqv.toLinearMap := by
      change (M.submatrix (a ∘ e) id)ᵀ =
        LinearMap.toMatrix' (Matrix.toLin' (M.submatrix (a ∘ e) id)ᵀ)
      rw [LinearMap.toMatrix'_toLin']
    rw [h2, ← LinearMap.toMatrix'_comp]
    have hcomp : eqv.symm.toLinearMap.comp eqv.toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro x; exact eqv.symm_apply_apply x
    rw [hcomp, LinearMap.toMatrix'_id]
  have hdetT : ((M.submatrix (a ∘ e) id)ᵀ).det ≠ 0 :=
    Matrix.det_ne_zero_of_left_inverse hBN
  rwa [Matrix.det_transpose] at hdetT

private lemma exists_min_dep_finset {α : Type*} [DecidableEq α] {m : ℕ}
    (v : α → (Fin m → ℚ)) (S : Finset α)
    (hdep : ¬ LinearIndependent ℚ (fun j : S ↦ v j.val)) :
    ∃ T ⊆ S, T.Nonempty ∧ ¬ LinearIndependent ℚ (fun j : T ↦ v j.val) ∧
      ∀ j₀ ∈ T, LinearIndependent ℚ (fun j : T.erase j₀ ↦ v j.val) := by
  have hex : ∃ k : ℕ, ∃ T ⊆ S, T.card = k ∧ ¬ LinearIndependent ℚ (fun j : T ↦ v j.val) :=
    ⟨S.card, S, Finset.Subset.rfl, rfl, hdep⟩
  classical
  let k := Nat.find hex
  rcases Nat.find_spec hex with ⟨T, hTS, hTcard, hTdep⟩
  have hTne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact hTdep (linearIndependent_empty_type)
  refine ⟨T, hTS, hTne, hTdep, fun j₀ hj₀ ↦ ?_⟩
  by_contra hdep'
  have hlt : (T.erase j₀).card < k := by
    rw [Finset.card_erase_of_mem hj₀, hTcard]
    have : 0 < T.card := Finset.card_pos.mpr hTne
    omega
  exact Nat.find_min hex hlt ⟨T.erase j₀, (Finset.erase_subset j₀ T).trans hTS, rfl, hdep'⟩

private lemma exists_small_kernel_vec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (W : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ W) (S : Finset (Fin n))
    (hdep : ¬ LinearIndependent ℚ (fun j : S ↦ (fun i : Fin m ↦ (A i j.val : ℚ)))) :
    ∃ v : Fin n → ℤ,
      (∀ i, ∑ j, A i j * v j = 0) ∧
      (∀ j, j ∉ S → v j = 0) ∧
      (0 ≤ ∑ j, v j) ∧
      (∃ j₀ ∈ S, 0 < v j₀) ∧
      (∀ j, (v j).natAbs ≤ Nat.factorial (m + 1) * (W + 1) ^ (m + 1)) := by
  classical
  rcases exists_min_dep_finset (fun j : Fin n ↦ fun i : Fin m ↦ (A i j : ℚ)) S hdep with
    ⟨T, hTS, ⟨j₀, hj₀T⟩, hTdep, hTmin⟩
  let T' := T.erase j₀
  have hli' : LinearIndependent ℚ (fun j : T' ↦ (fun i : Fin m ↦ (A i j.val : ℚ))) :=
    hTmin j₀ hj₀T
  let k := T'.card
  let eT : Fin k ≃ T' := (Fintype.equivFinOfCardEq (Fintype.card_coe T')).symm
  let M : Matrix (Fin m) (Fin k) ℚ := Matrix.of fun i r ↦ (A i (eT r).val : ℚ)
  have hMcol : LinearIndependent ℚ M.col := by
    have hceq : M.col = (fun j : T' ↦ fun i : Fin m ↦ (A i j.val : ℚ)) ∘ eT := by
      funext r i; rfl
    rw [hceq]; exact hli'.comp eT eT.injective
  have hk_le_m : k ≤ m := by
    have := hMcol.fintype_card_le_finrank
    simpa [Module.finrank_fin_fun] using this
  rcases exists_row_subset_det_ne_zero M hMcol with ⟨f, hdetQ⟩
  let Asub : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun r c ↦ A (f r) (eT c).val
  have hAsub_map : (Int.castRingHom ℚ).mapMatrix Asub = M.submatrix f id := by
    ext r c; rfl
  have hD_ne : Asub.det ≠ 0 := by
    intro h0
    apply hdetQ
    rw [← hAsub_map, ← RingHom.map_det, h0, map_zero]
  let b0 : Fin k → ℤ := fun r ↦ A (f r) j₀
  let u : Fin k → ℤ := -(Asub.adjugate *ᵥ b0)
  have hspan_j0 : ∃ c : Fin k → ℚ,
      ∀ i : Fin m, (A i j₀ : ℚ) = ∑ r : Fin k, c r * (A i (eT r).val : ℚ) := by
    rw [Fintype.not_linearIndependent_iff] at hTdep
    rcases hTdep with ⟨g, hg0, j₁, hj₁_ne⟩
    have hg0_j0 : g ⟨j₀, hj₀T⟩ ≠ 0 := by
      intro hzero
      apply hj₁_ne
      by_cases h10 : j₁ = ⟨j₀, hj₀T⟩
      · subst h10; exact hzero
      · have hj₁' : j₁.val ∈ T' := Finset.mem_erase.mpr ⟨fun h ↦ h10 (Subtype.ext h), j₁.prop⟩
        let g' : T' → ℚ := fun x ↦ g ⟨x.val, Finset.mem_of_mem_erase x.prop⟩
        have hg'0 : ∑ x : T', g' x • (fun i : Fin m ↦ (A i x.val : ℚ)) = 0 := by
          ext i
          have hi := congrFun hg0 i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j₀, hj₀T⟩ : T)), hzero, zero_mul,
            zero_add] at hi
          rw [← hi]
          refine Finset.sum_bij (fun (x : T') _ ↦ ⟨x.val, Finset.mem_of_mem_erase x.prop⟩)
            (fun x _ ↦ Finset.mem_erase.mpr
              ⟨fun h ↦ (Finset.mem_erase.mp x.prop).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : T ↦ z.val) h))
            (fun y hy ↦ ⟨⟨y.val, Finset.mem_erase.mpr
              ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h), y.prop⟩⟩,
              Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        have h0' := Fintype.linearIndependent_iff.mp hli' g' hg'0 ⟨j₁.val, hj₁'⟩
        exact h0'
    refine ⟨fun r ↦ -(g ⟨(eT r).val, Finset.mem_of_mem_erase (eT r).prop⟩ / g ⟨j₀, hj₀T⟩), ?_⟩
    intro i
    have hi := congrFun hg0 i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j₀, hj₀T⟩ : T))] at hi
    have hsum_eq : ∑ x ∈ Finset.univ.erase (⟨j₀, hj₀T⟩ : T), g x * (A i x.val : ℚ) =
        ∑ r : Fin k,
          g ⟨(eT r).val, Finset.mem_of_mem_erase (eT r).prop⟩ * (A i (eT r).val : ℚ) := by
      refine Finset.sum_bij (fun x hx ↦ eT.symm ⟨x.val, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h), x.prop⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ h ↦ by
          have := eT.symm.injective h
          exact Subtype.ext (congrArg (fun z : T' ↦ z.val) this))
        (fun r _ ↦ ⟨⟨(eT r).val, Finset.mem_of_mem_erase (eT r).prop⟩,
          Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp (eT r).prop).1 (congrArg Subtype.val h),
              Finset.mem_univ _⟩,
          by simp⟩)
        (fun x hx ↦ by simp)
    rw [hsum_eq] at hi
    have hmul : g ⟨j₀, hj₀T⟩ * (A i j₀ : ℚ) =
        ∑ r : Fin k,
          -(g ⟨(eT r).val, Finset.mem_of_mem_erase (eT r).prop⟩ * (A i (eT r).val : ℚ)) := by
      rw [Finset.sum_neg_distrib]; linarith
    have hdiv : (A i j₀ : ℚ) =
        (∑ r : Fin k, -(g ⟨(eT r).val, Finset.mem_of_mem_erase (eT r).prop⟩ *
          (A i (eT r).val : ℚ))) / g ⟨j₀, hj₀T⟩ :=
      eq_div_of_mul_eq hg0_j0 (by linarith)
    rw [hdiv, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rcases hspan_j0 with ⟨c, hc⟩
  have hu_eq : ∀ r : Fin k, (u r : ℚ) = -(Asub.det : ℚ) * c r := by
    have hmul_u : (M.submatrix f id) *ᵥ (fun r ↦ (u r : ℚ)) =
        (M.submatrix f id) *ᵥ (fun r ↦ -(Asub.det : ℚ) * c r) := by
      have h1 : Asub *ᵥ u = -(Asub.det • b0) := by
        dsimp only [u]
        rw [Matrix.mulVec_neg, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_cramer]
      ext i
      have hi1 := congrArg (Int.cast (R := ℚ)) (congrFun h1 i)
      simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_sum, Int.cast_mul, Int.cast_neg] at hi1 ⊢
      have hlhs : ∑ x : Fin k, (M.submatrix f id) i x * (u x : ℚ) =
          -(Asub.det : ℚ) * (b0 i : ℚ) := by
        simpa [Asub, M] using hi1
      rw [hlhs]
      have hrhs : ∑ x : Fin k, (M.submatrix f id) i x * (-(Asub.det : ℚ) * c x) =
          -(Asub.det : ℚ) * ∑ x : Fin k, c x * (A (f i) (eT x).val : ℚ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; simp [M]; ring
      rw [hrhs, ← hc (f i)]
    have hdiff :
        (M.submatrix f id) *ᵥ ((fun r ↦ (u r : ℚ)) - (fun r ↦ -(Asub.det : ℚ) * c r)) = 0 := by
      rw [Matrix.mulVec_sub, hmul_u, sub_self]
    have hzero : (fun r ↦ (u r : ℚ)) - (fun r ↦ -(Asub.det : ℚ) * c r) = 0 := by
      by_contra hne
      rcases Function.ne_iff.mp hne with ⟨r₀, hr₀⟩
      exact hdetQ (Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hdiff
        (mem_nonZeroDivisors_of_ne_zero hr₀))
    intro r
    have hr := congrFun hzero r
    simp only [Pi.sub_apply, Pi.zero_apply] at hr
    linarith
  let v0 : Fin n → ℤ := fun j ↦
    if j = j₀ then Asub.det
    else if h : j ∈ T' then u (eT.symm ⟨j, h⟩)
    else 0
  have hv0_ker : ∀ i : Fin m, ∑ j : Fin n, A i j * v0 j = 0 := by
    intro i
    have hQ : ∑ j : Fin n, (A i j : ℚ) * (v0 j : ℚ) = 0 := by
      have hT'_sub : T' ⊆ Finset.univ.erase j₀ := fun x hx ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
      have hsplit : ∑ j : Fin n, (A i j : ℚ) * (v0 j : ℚ) =
          (A i j₀ : ℚ) * (Asub.det : ℚ) +
          ∑ r : Fin k, (A i (eT r).val : ℚ) * (u r : ℚ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        congr 1
        · simp [v0]
        · rw [← Finset.sum_subset hT'_sub]
          · refine Finset.sum_bij (fun j hj ↦ eT.symm ⟨j, hj⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val (eT.symm.injective h))
              (fun r _ ↦ ⟨(eT r).val, (eT r).prop, by simp⟩)
              (fun j hj ↦ ?_)
            have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            simp [v0, hne, hj]
          · intro j hj_er hjT'
            have hne : j ≠ j₀ := (Finset.mem_erase.mp hj_er).1
            simp [v0, hne, hjT']
      rw [hsplit]
      simp_rw [hu_eq]
      rw [hc i]
      simp only [Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro r _; ring
    have hZ : ((∑ j : Fin n, A i j * v0 j : ℤ) : ℚ) = 0 := by push_cast; exact hQ
    exact_mod_cast hZ
  have hv0_supp : ∀ j, j ∉ S → v0 j = 0 := by
    intro j hjS
    have hj0S : j₀ ∈ S := hTS hj₀T
    have hne : j ≠ j₀ := fun h ↦ hjS (h ▸ hj0S)
    have hjT' : j ∉ T' := fun h ↦ hjS (hTS (Finset.mem_of_mem_erase h))
    simp [v0, hne, hjT']
  have hv0_bd : ∀ j, (v0 j).natAbs ≤ Nat.factorial (m + 1) * (W + 1) ^ (m + 1) := by
    intro j
    have hfac : Nat.factorial k ≤ Nat.factorial (m + 1) := Nat.factorial_le (by omega)
    have hfac2 : k * Nat.factorial k ≤ Nat.factorial (m + 1) := by
      have h1 : k * Nat.factorial k ≤ (k + 1) * Nat.factorial k :=
        Nat.mul_le_mul_right _ (Nat.le_succ k)
      rw [← Nat.factorial_succ] at h1
      exact le_trans h1 (Nat.factorial_le (by omega))
    have hpow : (W + 1) ^ k ≤ (W + 1) ^ (m + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos W) (by omega)
    dsimp only [v0]
    split_ifs with h1 h2
    · have hd := det_natAbs_le Asub W fun r c ↦ hA (f r) (eT c).val
      have hpowW : W ^ k ≤ (W + 1) ^ (m + 1) :=
        le_trans (Nat.pow_le_pow_left (Nat.le_succ W) k) hpow
      exact le_trans hd (Nat.mul_le_mul hfac hpowW)
    · dsimp only [u]
      rw [Pi.neg_apply, Int.natAbs_neg]
      simp only [Matrix.mulVec, dotProduct]
      refine le_trans (natAbs_sum_le _ _) ?_
      have hterm : ∀ r : Fin k, (Asub.adjugate (eT.symm ⟨j, h2⟩) r * b0 r).natAbs ≤
          Nat.factorial k * (W + 1) ^ k * W := by
        intro r
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (adjugate_natAbs_le Asub W (fun a b ↦ hA (f a) (eT b).val) _ r)
          (hA (f r) j₀)
      calc
        ∑ r : Fin k, (Asub.adjugate (eT.symm ⟨j, h2⟩) r * b0 r).natAbs
            ≤ ∑ _ : Fin k, Nat.factorial k * (W + 1) ^ k * W :=
          Finset.sum_le_sum fun r _ ↦ hterm r
        _ = (k * Nat.factorial k) * ((W + 1) ^ k * W) := by simp; ring
        _ ≤ Nat.factorial (m + 1) * ((W + 1) ^ m * (W + 1)) := by
          apply Nat.mul_le_mul hfac2
          exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos W) hk_le_m) (Nat.le_succ W)
        _ = Nat.factorial (m + 1) * (W + 1) ^ (m + 1) := by rw [pow_succ]
    · simp
  have hv0_j0_ne : v0 j₀ ≠ 0 := by simp [v0, hD_ne]
  by_cases hsum_pos : 0 < ∑ j, v0 j
  · refine ⟨v0, hv0_ker, hv0_supp, le_of_lt hsum_pos, ?_, hv0_bd⟩
    by_contra hno; push Not at hno
    have hle0 : ∑ j, v0 j ≤ 0 := by
      apply Finset.sum_nonpos; intro j _
      by_cases hjS : j ∈ S
      · exact hno j hjS
      · rw [hv0_supp j hjS]
    omega
  · by_cases hsum_neg : ∑ j, v0 j < 0
    · refine ⟨fun j ↦ -v0 j, fun i ↦ by simp [hv0_ker i],
        fun j hj ↦ by simp [hv0_supp j hj], by simp; omega, ?_, fun j ↦ by simp [hv0_bd j]⟩
      by_contra hno; push Not at hno
      have hle0 : ∑ j, -v0 j ≤ 0 := by
        apply Finset.sum_nonpos; intro j _
        by_cases hjS : j ∈ S
        · exact hno j hjS
        · simp [hv0_supp j hjS]
      simp at hle0; omega
    · have hsum_eq : ∑ j, v0 j = 0 := by omega
      by_cases hj0_pos : 0 < v0 j₀
      · exact ⟨v0, hv0_ker, hv0_supp, by omega, ⟨j₀, hTS hj₀T, hj0_pos⟩, hv0_bd⟩
      · exact ⟨fun j ↦ -v0 j, fun i ↦ by simp [hv0_ker i],
          fun j hj ↦ by simp [hv0_supp j hj], by simp [hsum_eq],
          ⟨j₀, hTS hj₀T, by dsimp only; omega⟩, fun j ↦ by simp [hv0_bd j]⟩

/-- Every solvable nonnegative integer linear system `A *ᵥ y = b` with `|A i j| ≤ W` and
`|b i| ≤ B` admits a solution bounded entrywise by `linSysBound m W B n`. -/
theorem exists_bounded_nat_sol (m : ℕ) :
    ∀ (n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (W B : ℕ),
      (∀ i j, (A i j).natAbs ≤ W) → (∀ i, (b i).natAbs ≤ B) →
      (∃ y : Fin n → ℕ, ∀ i, ∑ j, A i j * (y j : ℤ) = b i) →
      ∃ y : Fin n → ℕ,
        (∀ i, ∑ j, A i j * (y j : ℤ) = b i) ∧ ∀ j, y j ≤ linSysBound m W B n := by
  intro n
  induction n with
  | zero =>
    rintro A b W B _ _ ⟨y, hy⟩
    exact ⟨y, hy, fun j ↦ Fin.elim0 j⟩
  | succ n ih =>
    intro A b W B hA hb hex
    classical
    let Δ := Nat.factorial (m + 1) * (W + 1) ^ (m + 1)
    let K := 2 * Nat.factorial (m + 1) * (W + 1) ^ (m + 2) + 2
    have hK_eq : K = 2 * Δ * (W + 1) + 2 := by
      dsimp only [K, Δ]; rw [pow_succ]; ring
    have hΔ_pos : 1 ≤ Δ := Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.succ_pos W) _)
    have hK_ge_2 : 2 ≤ K := by dsimp only [K]; omega
    have hΔ_le_K : Δ ≤ K := by
      have h1 : Δ ≤ Δ * (W + 1) := Nat.le_mul_of_pos_right Δ (Nat.succ_pos W)
      have h2 : Δ * (W + 1) ≤ 2 * (Δ * (W + 1)) := Nat.le_mul_of_pos_left _ (by decide)
      rw [hK_eq, Nat.mul_assoc]; omega
    have hK_pow_pos : ∀ r, 1 ≤ K ^ r := fun r ↦ Nat.one_le_pow r K (by omega)
    have hexS : ∃ s : ℕ, ∃ y : Fin (n + 1) → ℕ,
        (∀ i, ∑ j, A i j * (y j : ℤ) = b i) ∧ ∑ j, y j = s := by
      rcases hex with ⟨y, hy⟩; exact ⟨∑ j, y j, y, hy, rfl⟩
    let Smin := Nat.find hexS
    rcases Nat.find_spec hexS with ⟨y, hy_sol, hy_sum⟩
    let supp : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ 0 < y j
    by_cases hli : LinearIndependent ℚ (fun j : supp ↦ (fun i : Fin m ↦ (A i j.val : ℚ)))
    · refine ⟨y, hy_sol, fun j ↦ ?_⟩
      by_cases hj : j ∈ supp
      · let k := supp.card
        let eS : Fin k ≃ supp := (Fintype.equivFinOfCardEq (Fintype.card_coe supp)).symm
        let M : Matrix (Fin m) (Fin k) ℚ := Matrix.of fun i r ↦ (A i (eS r).val : ℚ)
        have hMcol : LinearIndependent ℚ M.col := by
          have hceq : M.col = (fun j : supp ↦ fun i : Fin m ↦ (A i j.val : ℚ)) ∘ eS := by
            funext r i; rfl
          rw [hceq]; exact hli.comp eS eS.injective
        have hk_le_m : k ≤ m := by
          have := hMcol.fintype_card_le_finrank
          simpa [Module.finrank_fin_fun] using this
        rcases exists_row_subset_det_ne_zero M hMcol with ⟨f, hdetQ⟩
        let Asub : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun r c ↦ A (f r) (eS c).val
        have hD_ne : Asub.det ≠ 0 := by
          intro h0; apply hdetQ
          have hmap : (Int.castRingHom ℚ).mapMatrix Asub = M.submatrix f id := by ext r c; rfl
          rw [← hmap, ← RingHom.map_det, h0, map_zero]
        let ysub : Fin k → ℤ := fun c ↦ (y (eS c).val : ℤ)
        let bsub : Fin k → ℤ := fun r ↦ b (f r)
        have hmul : Asub *ᵥ ysub = bsub := by
          ext r
          simp only [Matrix.mulVec, dotProduct, Asub, ysub, bsub, Matrix.of_apply]
          rw [← hy_sol (f r)]
          rw [← Finset.sum_subset (s₁ := supp) (Finset.subset_univ _)]
          · exact Finset.sum_bij (fun c _ ↦ (eS c).val) (fun c _ ↦ (eS c).prop)
              (fun _ _ _ _ h ↦ eS.injective (Subtype.ext h))
              (fun x hx ↦ ⟨eS.symm ⟨x, hx⟩, Finset.mem_univ _, by simp⟩)
              (fun _ _ ↦ rfl)
          · intro x _ hx
            have hx0 : y x = 0 := by
              simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
                Nat.le_zero] at hx
              exact hx
            simp [hx0]
        have hcram : Asub.det • ysub = Asub.adjugate *ᵥ bsub := by
          rw [← hmul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
            Matrix.one_mulVec]
        let r₀ : Fin k := eS.symm ⟨j, hj⟩
        have hr0 := congrArg Int.natAbs (congrFun hcram r₀)
        simp only [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, ysub, r₀, Equiv.apply_symm_apply,
          Int.natAbs_natCast] at hr0
        have hD_pos : 1 ≤ Asub.det.natAbs := Int.natAbs_pos.mpr hD_ne
        have hy_le : y j ≤ ((Asub.adjugate *ᵥ bsub) r₀).natAbs := by
          calc
            y j = 1 * y j := (one_mul _).symm
            _ ≤ Asub.det.natAbs * y j := Nat.mul_le_mul_right _ hD_pos
            _ = ((Asub.adjugate *ᵥ bsub) r₀).natAbs := hr0
        have hadj_bd : ((Asub.adjugate *ᵥ bsub) r₀).natAbs ≤ Δ * B := by
          simp only [Matrix.mulVec, dotProduct]
          refine le_trans (natAbs_sum_le _ _) ?_
          have hterm : ∀ r : Fin k, (Asub.adjugate r₀ r * bsub r).natAbs ≤
              Nat.factorial k * (W + 1) ^ k * B := fun r ↦ by
            rw [Int.natAbs_mul]
            exact Nat.mul_le_mul
              (adjugate_natAbs_le Asub W (fun a c ↦ hA (f a) (eS c).val) r₀ r) (hb (f r))
          have hfac2 : k * Nat.factorial k ≤ Nat.factorial (m + 1) := by
            have h1 : k * Nat.factorial k ≤ (k + 1) * Nat.factorial k :=
              Nat.mul_le_mul_right _ (Nat.le_succ k)
            rw [← Nat.factorial_succ] at h1
            exact le_trans h1 (Nat.factorial_le (by omega))
          calc
            ∑ r : Fin k, (Asub.adjugate r₀ r * bsub r).natAbs
                ≤ ∑ _ : Fin k, Nat.factorial k * (W + 1) ^ k * B :=
              Finset.sum_le_sum fun r _ ↦ hterm r
            _ = (k * Nat.factorial k) * (W + 1) ^ k * B := by simp; ring
            _ ≤ Nat.factorial (m + 1) * (W + 1) ^ (m + 1) * B :=
              Nat.mul_le_mul_right B (Nat.mul_le_mul hfac2
                (Nat.pow_le_pow_right (Nat.succ_pos W) (by omega)))
        have hΔB : Δ * B ≤ linSysBound m W B (n + 1) := by
          simp only [linSysBound]
          have hK_le_pow : K ≤ K ^ (n + 2) :=
            le_trans (by simp) (Nat.pow_le_pow_right (by omega : 0 < K) (by omega : 1 ≤ n + 2))
          calc
            Δ * B ≤ (B + 1) * Δ := by
              rw [Nat.mul_comm]; exact Nat.mul_le_mul_right Δ (Nat.le_succ B)
            _ ≤ (B + 1) * K := Nat.mul_le_mul_left (B + 1) hΔ_le_K
            _ ≤ (B + 1) * K ^ (n + 2) := Nat.mul_le_mul_left (B + 1) hK_le_pow
        exact le_trans hy_le (le_trans hadj_bd hΔB)
      · have hj0 : y j = 0 := by
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hj
          exact hj
        rw [hj0]; exact Nat.zero_le _
    · rcases exists_small_kernel_vec A W hA supp hli with
        ⟨w, hw_ker, hw_supp, hw_sum, ⟨j_pos, hj_pos_supp, hj_pos_w⟩, hw_bd⟩
      have hex_small : ∃ (y' : Fin (n + 1) → ℕ) (j₁ : Fin (n + 1)),
          (∀ i, ∑ j, A i j * (y' j : ℤ) = b i) ∧ y' j₁ < Δ := by
        by_cases hsum_pos : 0 < ∑ j, w j
        · by_contra hno
          push Not at hno
          have hge : ∀ j, w j ≤ (y j : ℤ) := by
            intro j
            by_cases hj : j ∈ supp
            · have h1 := hno y j hy_sol
              have h2 := hw_bd j
              have h3 : w j ≤ (w j).natAbs := Int.le_natAbs
              omega
            · rw [hw_supp j hj]; exact Int.natCast_nonneg _
          let y' : Fin (n + 1) → ℕ := fun j ↦ ((y j : ℤ) - w j).toNat
          have hy'_cast : ∀ j, (y' j : ℤ) = (y j : ℤ) - w j := fun j ↦
            Int.toNat_of_nonneg (by have := hge j; omega)
          have hy'_sol : ∀ i, ∑ j, A i j * (y' j : ℤ) = b i := by
            intro i
            simp_rw [hy'_cast, mul_sub, Finset.sum_sub_distrib, hy_sol i, hw_ker i, sub_zero]
          have hy'_sum_lt : ∑ j, y' j < Smin := by
            have hZ : ((∑ j, y' j : ℕ) : ℤ) < (Smin : ℤ) := by
              dsimp only [Smin]; rw [← hy_sum]; push_cast
              simp_rw [hy'_cast, Finset.sum_sub_distrib]; omega
            exact_mod_cast hZ
          exact Nat.find_min hexS hy'_sum_lt ⟨y', hy'_sol, rfl⟩
        · have hsum_zero : ∑ j, w j = 0 := by omega
          let good : Finset ℕ := (Finset.range (y j_pos + 1)).filter fun t ↦
            ∀ j, (t : ℤ) * w j ≤ (y j : ℤ)
          have h0_good : 0 ∈ good := by
            simp only [good, Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and]
            intro j; simp
          let t := good.max' ⟨0, h0_good⟩
          have ht_mem : t ∈ good := Finset.max'_mem good ⟨0, h0_good⟩
          have ht_le : ∀ j, (t : ℤ) * w j ≤ (y j : ℤ) := (Finset.mem_filter.mp ht_mem).2
          have ht1_not : ¬ ∀ j, ((t + 1 : ℕ) : ℤ) * w j ≤ (y j : ℤ) := by
            intro hall
            have ht1_lt : t + 1 < y j_pos + 1 := by
              have hjp := hall j_pos
              have : ((t + 1 : ℕ) : ℤ) * 1 ≤ ((t + 1 : ℕ) : ℤ) * w j_pos :=
                mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
              omega
            have ht1_mem : t + 1 ∈ good :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht1_lt, hall⟩
            have := Finset.le_max' good (t + 1) ht1_mem
            omega
          push Not at ht1_not
          rcases ht1_not with ⟨j₁, hj₁⟩
          let y' : Fin (n + 1) → ℕ := fun j ↦ ((y j : ℤ) - (t : ℤ) * w j).toNat
          have hy'_cast : ∀ j, (y' j : ℤ) = (y j : ℤ) - (t : ℤ) * w j := fun j ↦
            Int.toNat_of_nonneg (by have := ht_le j; omega)
          have hy'_sol : ∀ i, ∑ j, A i j * (y' j : ℤ) = b i := by
            intro i
            simp_rw [hy'_cast, mul_sub, Finset.sum_sub_distrib, hy_sol i]
            have htw : ∑ j, A i j * ((t : ℤ) * w j) = (t : ℤ) * ∑ j, A i j * w j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
            rw [htw, hw_ker i, mul_zero, sub_zero]
          have hy'j₁_lt : y' j₁ < Δ := by
            have h1 := hy'_cast j₁
            have h2 := hw_bd j₁
            have h3 : w j₁ ≤ (w j₁).natAbs := Int.le_natAbs
            push_cast at hj₁
            have h4 : (y' j₁ : ℤ) < w j₁ := by linarith
            omega
          exact ⟨y', j₁, hy'_sol, hy'j₁_lt⟩
      rcases hex_small with ⟨y', j₁, hy'_sol, hy'j₁_lt⟩
      let A' : Matrix (Fin m) (Fin n) ℤ := Matrix.of fun i j ↦ A i (j₁.succAbove j)
      let b' : Fin m → ℤ := fun i ↦ b i - A i j₁ * (y' j₁ : ℤ)
      have hA' : ∀ i j, (A' i j).natAbs ≤ W := fun i j ↦ hA i (j₁.succAbove j)
      have hb' : ∀ i, (b' i).natAbs ≤ B + W * Δ := by
        intro i
        dsimp only [b']
        have h1 : (b i - A i j₁ * (y' j₁ : ℤ)).natAbs ≤
            (b i).natAbs + (A i j₁ * (y' j₁ : ℤ)).natAbs := Int.natAbs_sub_le _ _
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
        have h2 : (A i j₁).natAbs * y' j₁ ≤ W * Δ := Nat.mul_le_mul (hA i j₁) (le_of_lt hy'j₁_lt)
        have h3 := hb i
        omega
      have hex' : ∃ z : Fin n → ℕ, ∀ i, ∑ j, A' i j * (z j : ℤ) = b' i := by
        refine ⟨fun j ↦ y' (j₁.succAbove j), fun i ↦ ?_⟩
        have hfull := hy'_sol i
        rw [Fin.sum_univ_succAbove _ j₁] at hfull
        dsimp only [A', b', Matrix.of_apply]
        linarith
      rcases ih A' b' W (B + W * Δ) hA' hb' hex' with ⟨z, hz_sol, hz_bd⟩
      refine ⟨j₁.insertNth (y' j₁) z, fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [Fin.sum_univ_succAbove _ j₁]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        have hzi := hz_sol i
        dsimp only [A', b', Matrix.of_apply] at hzi
        linarith
      · have hstep_bd : linSysBound m W (B + W * Δ) n ≤ linSysBound m W B (n + 1) := by
          simp only [linSysBound]
          have hmul_le : B + W * Δ + 1 ≤ (B + 1) * K := by
            have hWΔ : W * Δ ≤ Δ * (W + 1) := by
              rw [Nat.mul_comm]; exact Nat.mul_le_mul_left Δ (Nat.le_succ W)
            have h2Δ : Δ * (W + 1) ≤ 2 * (Δ * (W + 1)) := Nat.le_mul_of_pos_left _ (by decide)
            have hWΔK : W * Δ + 1 ≤ K := by rw [hK_eq, Nat.mul_assoc]; omega
            have h1 : (B + 1) * K = B * K + K := by ring
            have h2 : B ≤ B * K := Nat.le_mul_of_pos_right B (by omega)
            omega
          calc
            (B + W * Δ + 1) * K ^ (n + 1) ≤ ((B + 1) * K) * K ^ (n + 1) :=
              Nat.mul_le_mul_right _ hmul_le
            _ = (B + 1) * K ^ (n + 2) := by rw [pow_succ']; ring
        refine j₁.succAboveCases ?_ (fun k ↦ ?_) j
        · simp only [Fin.insertNth_apply_same, linSysBound]
          have hK_le_pow : K ≤ K ^ (n + 2) :=
            le_trans (by simp) (Nat.pow_le_pow_right (by omega : 0 < K) (by omega : 1 ≤ n + 2))
          have h1 : Δ ≤ (B + 1) * K ^ (n + 2) :=
            le_trans hΔ_le_K (le_trans hK_le_pow (Nat.le_mul_of_pos_left _ (Nat.succ_pos B)))
          exact le_trans (le_of_lt hy'j₁_lt) h1
        · simp only [Fin.insertNth_apply_succAbove]
          exact le_trans (hz_bd k) hstep_bd

end Papers.arxiv_2309_02749
