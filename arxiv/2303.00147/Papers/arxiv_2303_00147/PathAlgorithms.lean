module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry
public import Papers.arxiv_2303_00147.PathLower

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_00147.PathUpper

/-!
# Output-Polynomial Path Enumeration and Log-Counting Approximation (Section 2)

Formalizes the step-counted backtracking algorithms for listing non-crossing paths and non-crossing
Hamiltonian paths from David Eppstein's *"Non-crossing Hamiltonian Paths and Cycles in
Output-Polynomial Time"* (`arXiv:2303.00147`, Section 2, lines 100–146), together with the
polynomial-time exact computation of `offline S` and constant-factor logarithmic counting
approximation for `#path(S)` and `#ham(S)`.

## Main definitions

* `Timed`: computation result paired with an explicit elementary step count.
* `ptLexLt`, `ptLexLe`, `lexMin`, `ptEnum`: canonical lexicographic order and list enumeration
  without orphan typeclass instances.
* `listPathChildren` (`alg:list-path-children`), `dfsPathSeqs`, `listAllPaths` (`alg:all-paths`),
  `listHamPaths` (`alg:ham-paths`).
* `computeOffline`, `approxLogPaths`.

## Main results

* `listPathChildren_spec`, `listAllPaths_spec`, `listHamPaths_spec`.
* `exists_listHamPaths_steps_le_pow` (**Theorem `thm:path-alg`**) and
  `exists_listHamPaths_steps_le_pow_all`.
* `computeOffline_spec`, `exists_approxLogPaths_const_factor`.
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Step-Counted Computation Model and Canonical Lexicographic Order -/

/-- A computation result paired with an explicit elementary operation count. -/
@[ext]
structure Timed (α : Type*) where
  /-- The output value produced by the algorithm. -/
  val : α
  /-- The number of elementary steps charged by the algorithm. -/
  steps : ℕ

/-- Strict lexicographic order on `EuclideanSpace ℝ (Fin 2)` (plain predicate, no orphan
typeclass instances). -/
def ptLexLt (p q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1)

/-- Weak lexicographic order on `EuclideanSpace ℝ (Fin 2)`. -/
def ptLexLe (p q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ptLexLt p q ∨ p = q

private theorem ptLexLe_refl (p : EuclideanSpace ℝ (Fin 2)) : ptLexLe p p :=
  Or.inr rfl

private theorem ptLexLe_antisymm {p q : EuclideanSpace ℝ (Fin 2)}
    (h1 : ptLexLe p q) (h2 : ptLexLe q p) : p = q := by
  rcases h1 with (h1 | rfl)
  · rcases h2 with (h2 | rfl)
    · rcases h1 with h1x | ⟨h1x, h1y⟩ <;> rcases h2 with h2x | ⟨h2x, h2y⟩ <;> linarith
    · rfl
  · rfl

private theorem ptLexLe_total (p q : EuclideanSpace ℝ (Fin 2)) :
    ptLexLe p q ∨ ptLexLe q p := by
  rcases lt_trichotomy (p 0) (q 0) with hx | hx | hx
  · exact Or.inl (Or.inl (Or.inl hx))
  · rcases lt_trichotomy (p 1) (q 1) with hy | hy | hy
    · exact Or.inl (Or.inl (Or.inr ⟨hx, hy⟩))
    · exact Or.inl (Or.inr (eq_of_coord_eq hx hy))
    · exact Or.inr (Or.inl (Or.inr ⟨hx.symm, hy⟩))
  · exact Or.inr (Or.inl (Or.inl hx))

private theorem ptLexLe_trans {p q r : EuclideanSpace ℝ (Fin 2)}
    (h1 : ptLexLe p q) (h2 : ptLexLe q r) : ptLexLe p r := by
  rcases h1 with (h1 | rfl)
  · rcases h2 with (h2 | rfl)
    · left
      rcases h1 with h1x | ⟨h1x, h1y⟩
      · rcases h2 with h2x | ⟨h2x, _⟩
        · exact Or.inl (lt_trans h1x h2x)
        · exact Or.inl (h2x ▸ h1x)
      · rcases h2 with h2x | ⟨h2x, h2y⟩
        · exact Or.inl (h1x.symm ▸ h2x)
        · exact Or.inr ⟨h1x.trans h2x, lt_trans h1y h2y⟩
    · exact Or.inl h1
  · exact h2

private theorem exists_unique_lexMin (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hA : A.Nonempty) :
    ∃! v : EuclideanSpace ℝ (Fin 2), v ∈ A ∧ ∀ w ∈ A, ptLexLe v w := by
  classical
  induction A using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hA)
  | insert a s ha ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨v, ⟨hvA, hvle⟩, _⟩ := ih hs
        rcases ptLexLe_total a v with hav | hva
        · refine ⟨a, ⟨Finset.mem_insert_self a s, fun w hw ↦ ?_⟩, fun u ⟨huA, hule⟩ ↦ ?_⟩
          · rcases Finset.mem_insert.mp hw with rfl | hws
            · exact ptLexLe_refl w
            · exact ptLexLe_trans hav (hvle w hws)
          · exact ptLexLe_antisymm (hule a (Finset.mem_insert_self a s))
              (by
                rcases Finset.mem_insert.mp huA with rfl | hus
                · exact ptLexLe_refl u
                · exact ptLexLe_trans hav (hvle u hus))
        · refine ⟨v, ⟨Finset.mem_insert_of_mem hvA, fun w hw ↦ ?_⟩, fun u ⟨huA, hule⟩ ↦ ?_⟩
          · rcases Finset.mem_insert.mp hw with rfl | hws
            · exact hva
            · exact hvle w hws
          · exact ptLexLe_antisymm (hule v (Finset.mem_insert_of_mem hvA))
              (by
                rcases Finset.mem_insert.mp huA with rfl | hus
                · exact hva
                · exact hvle u hus)
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        refine ⟨a, ⟨Finset.mem_singleton_self a, fun w hw ↦ ?_⟩, fun u ⟨hu, _⟩ ↦ ?_⟩
        · rw [Finset.mem_singleton.mp hw]; exact ptLexLe_refl a
        · exact Finset.mem_singleton.mp hu

/-- Canonical lexicographically minimum element of a nonempty finite planar point set. -/
noncomputable def lexMin (A : Finset (EuclideanSpace ℝ (Fin 2))) (hA : A.Nonempty) :
    EuclideanSpace ℝ (Fin 2) :=
  (exists_unique_lexMin A hA).choose

/-- `lexMin A hA` belongs to `A`. -/
theorem lexMin_mem (A : Finset (EuclideanSpace ℝ (Fin 2))) (hA : A.Nonempty) :
    lexMin A hA ∈ A :=
  (exists_unique_lexMin A hA).choose_spec.1.1

/-- `lexMin A hA` lexicographically precedes every element of `A`. -/
theorem lexMin_le (A : Finset (EuclideanSpace ℝ (Fin 2))) (hA : A.Nonempty)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ A) : ptLexLe (lexMin A hA) w :=
  (exists_unique_lexMin A hA).choose_spec.1.2 w hw

private theorem exists_nodup_list_of_finset (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ L : List (EuclideanSpace ℝ (Fin 2)), L.Nodup ∧ ∀ x, x ∈ L ↔ x ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], List.nodup_nil, fun x ↦ by simp⟩
  | insert a s ha ih =>
      obtain ⟨L, hnd, hmem⟩ := ih
      refine ⟨a :: L, List.nodup_cons.mpr ⟨fun h ↦ ha ((hmem a).mp h), hnd⟩, fun x ↦ ?_⟩
      simp only [List.mem_cons, Finset.mem_insert, hmem]

/-- A canonical duplicate-free list enumeration of a finite planar point set `S`. -/
noncomputable def ptEnum (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    List (EuclideanSpace ℝ (Fin 2)) :=
  (exists_nodup_list_of_finset S).choose

/-- `ptEnum S` has no duplicate entries. -/
theorem ptEnum_nodup (S : Finset (EuclideanSpace ℝ (Fin 2))) : (ptEnum S).Nodup :=
  (exists_nodup_list_of_finset S).choose_spec.1

/-- Membership in `ptEnum S` matches membership in `S`. -/
theorem mem_ptEnum (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : x ∈ ptEnum S ↔ x ∈ S :=
  (exists_nodup_list_of_finset S).choose_spec.2 x

/-- The length of `ptEnum S` equals `S.card`. -/
theorem length_ptEnum (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (ptEnum S).length = S.card := by
  classical
  have htf : (ptEnum S).toFinset = S := by ext x; rw [List.mem_toFinset, mem_ptEnum]
  rw [← List.toFinset_card_of_nodup (ptEnum_nodup S), htf]

/-! ### 2. Backtracking Algorithms for Non-Crossing Paths and Hamiltonian Paths -/

private noncomputable def listPathChildrenAux (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (l : List (EuclideanSpace ℝ (Fin 2))) :
    List (EuclideanSpace ℝ (Fin 2)) → Timed (List (List (EuclideanSpace ℝ (Fin 2))))
  | [] => ⟨[], 1⟩
  | q :: qs =>
      let rest := listPathChildrenAux S l qs
      let stepCost := S.card + l.length + 1
      @ite _ (IsNoncrossingPathSeq S (l ++ [q])) (Classical.propDecidable _)
        ⟨(l ++ [q]) :: rest.val, rest.steps + stepCost⟩
        ⟨rest.val, rest.steps + stepCost⟩

/-- **Subroutine `alg:list-path-children`** (Section 2, L107–118): Lists all one-vertex child
extensions `l ++ [q]` of a non-crossing path sequence `l` in `S`, charging polynomial steps
per candidate point. -/
noncomputable def listPathChildren (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (l : List (EuclideanSpace ℝ (Fin 2))) :
    Timed (List (List (EuclideanSpace ℝ (Fin 2)))) :=
  listPathChildrenAux S l (ptEnum S)

private theorem listPathChildrenAux_spec (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (l : List (EuclideanSpace ℝ (Fin 2))) :
    ∀ xs : List (EuclideanSpace ℝ (Fin 2)), xs.Nodup →
      (listPathChildrenAux S l xs).val.Nodup ∧
      (∀ t, t ∈ (listPathChildrenAux S l xs).val ↔
        ∃ q ∈ xs, t = l ++ [q] ∧ IsNoncrossingPathSeq S (l ++ [q])) ∧
      (listPathChildrenAux S l xs).steps = xs.length * (S.card + l.length + 1) + 1 := by
  intro xs
  induction xs with
  | nil =>
      intro _
      refine ⟨List.nodup_nil, fun t ↦ by simp [listPathChildrenAux], by simp [listPathChildrenAux]⟩
  | cons q qs ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨hq_not, hqs_nd⟩
      obtain ⟨ih_nd, ih_mem, ih_steps⟩ := ih hqs_nd
      unfold listPathChildrenAux
      dsimp only
      split_ifs with hgood
      · refine ⟨List.nodup_cons.mpr ⟨?_, ih_nd⟩, fun t ↦ ?_, ?_⟩
        · intro hmem
          obtain ⟨q', hq'qs, hEq, _⟩ := (ih_mem _).mp hmem
          have hqq' : q = q' := (List.cons.inj (List.append_cancel_left hEq)).1
          exact hq_not (hqq' ▸ hq'qs)
        · simp only [List.mem_cons, ih_mem]
          constructor
          · rintro (rfl | ⟨q', hq'qs, rfl, hnc'⟩)
            · exact ⟨q, Or.inl rfl, rfl, hgood⟩
            · exact ⟨q', Or.inr hq'qs, rfl, hnc'⟩
          · rintro ⟨q', hq'm, rfl, hnc'⟩
            rcases hq'm with rfl | hq'qs
            · exact Or.inl rfl
            · exact Or.inr ⟨q', hq'qs, rfl, hnc'⟩
        · simp only [ih_steps, List.length_cons]; ring
      · refine ⟨ih_nd, fun t ↦ ?_, ?_⟩
        · simp only [ih_mem]
          constructor
          · rintro ⟨q', hq'qs, rfl, hnc'⟩
            exact ⟨q', List.mem_cons_of_mem q hq'qs, rfl, hnc'⟩
          · rintro ⟨q', hq'm, rfl, hnc'⟩
            rcases List.mem_cons.mp hq'm with rfl | hq'qs
            · exact False.elim (hgood hnc')
            · exact ⟨q', hq'qs, rfl, hnc'⟩
        · simp only [ih_steps, List.length_cons]; ring

/-- Specification of `listPathChildren`: outputs each valid one-vertex extension `l ++ [q]`
(`q ∈ S`) exactly once, in `S.card * (S.card + l.length + 1) + 1` steps. -/
theorem listPathChildren_spec (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (l : List (EuclideanSpace ℝ (Fin 2))) :
    (listPathChildren S l).val.Nodup ∧
    (∀ t, t ∈ (listPathChildren S l).val ↔
      ∃ q ∈ S, t = l ++ [q] ∧ IsNoncrossingPathSeq S (l ++ [q])) ∧
    (listPathChildren S l).steps = S.card * (S.card + l.length + 1) + 1 := by
  obtain ⟨hnd, hmem, hst⟩ := listPathChildrenAux_spec S l (ptEnum S) (ptEnum_nodup S)
  refine ⟨hnd, fun t ↦ ?_, by rw [listPathChildren, hst, length_ptEnum]⟩
  rw [listPathChildren, hmem]
  exact ⟨fun ⟨q, hq, h⟩ ↦ ⟨q, (mem_ptEnum S q).mp hq, h⟩,
    fun ⟨q, hq, h⟩ ↦ ⟨q, (mem_ptEnum S q).mpr hq, h⟩⟩

mutual
/-- Fuel-bounded depth-first traversal of the prefix tree of non-crossing path sequences rooted
at `l`. -/
noncomputable def dfsPathSeqs (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    ℕ → List (EuclideanSpace ℝ (Fin 2)) → Timed (List (List (EuclideanSpace ℝ (Fin 2))))
  | 0, l => ⟨[l], 1⟩
  | fuel + 1, l =>
      let ch := listPathChildren S l
      let sub := dfsPathSeqList S fuel ch.val
      ⟨l :: sub.val, ch.steps + sub.steps⟩

/-- Sequential DFS helper over a list of child path sequences. -/
noncomputable def dfsPathSeqList (S : Finset (EuclideanSpace ℝ (Fin 2))) (fuel : ℕ) :
    List (List (EuclideanSpace ℝ (Fin 2))) → Timed (List (List (EuclideanSpace ℝ (Fin 2))))
  | [] => ⟨[], 0⟩
  | c :: cs =>
      let r₁ := dfsPathSeqs S fuel c
      let r₂ := dfsPathSeqList S fuel cs
      ⟨r₁.val ++ r₂.val, r₁.steps + r₂.steps⟩
end

private theorem length_le_card_of_isNoncrossingPathSeq {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (hl : IsNoncrossingPathSeq S l) :
    l.length ≤ S.card := by
  classical
  rcases isNoncrossingPathSeq_iff.mp hl with ⟨hnd, hmem, _, _⟩
  have hsub : l.toFinset ⊆ S := fun x hx ↦ hmem x (List.mem_toFinset.mp hx)
  simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_card hsub

private theorem dfsPathSeqs_spec (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∀ (fuel : ℕ) (l : List (EuclideanSpace ℝ (Fin 2))),
      IsNoncrossingPathSeq S l → S.card ≤ l.length + fuel →
      (dfsPathSeqs S fuel l).val.Nodup ∧
      (∀ t, t ∈ (dfsPathSeqs S fuel l).val ↔ l <+: t ∧ IsNoncrossingPathSeq S t) ∧
      (dfsPathSeqs S fuel l).steps ≤
        (dfsPathSeqs S fuel l).val.length * (2 * S.card ^ 2 + S.card + 1) := by
  intro fuel
  induction fuel with
  | zero =>
      intro l hl hlen
      have hl_ge : S.card ≤ l.length := by omega
      refine ⟨by simp only [dfsPathSeqs]; exact List.nodup_singleton l, fun t ↦ ?_, ?_⟩
      · simp only [dfsPathSeqs, List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨List.prefix_refl t, hl⟩
        · rintro ⟨hpref, ht⟩
          have ht_le : t.length ≤ S.card := length_le_card_of_isNoncrossingPathSeq ht
          obtain ⟨r, rfl⟩ := hpref
          have hr0 : r.length = 0 := by simp only [List.length_append] at ht_le; omega
          have hrnil : r = [] := List.eq_nil_of_length_eq_zero hr0
          simp [hrnil]
      · simp only [dfsPathSeqs, List.length_singleton, one_mul]; omega
  | succ fuel ih =>
      intro l hl hlen
      obtain ⟨hch_nd, hch_mem, hch_steps⟩ := listPathChildren_spec S l
      have hl_le : l.length ≤ S.card := length_le_card_of_isNoncrossingPathSeq hl
      have hch_bound : (listPathChildren S l).steps ≤ 2 * S.card ^ 2 + S.card + 1 := by
        rw [hch_steps]
        have hmul : S.card * (S.card + l.length + 1) ≤ S.card * (S.card + S.card + 1) :=
          Nat.mul_le_mul_left S.card (by omega)
        have hsq : S.card * (S.card + S.card + 1) = 2 * S.card ^ 2 + S.card := by ring
        omega
      have hlist : ∀ cs : List (List (EuclideanSpace ℝ (Fin 2))),
          cs.Nodup → (∀ c ∈ cs, c ∈ (listPathChildren S l).val) →
          (dfsPathSeqList S fuel cs).val.Nodup ∧
          (∀ t, t ∈ (dfsPathSeqList S fuel cs).val ↔
            ∃ c ∈ cs, c <+: t ∧ IsNoncrossingPathSeq S t) ∧
          (dfsPathSeqList S fuel cs).steps ≤
            (dfsPathSeqList S fuel cs).val.length * (2 * S.card ^ 2 + S.card + 1) := by
        intro cs
        induction cs with
        | nil =>
            intro _ _
            exact ⟨by simp only [dfsPathSeqList]; exact List.nodup_nil,
              fun t ↦ by simp [dfsPathSeqList], by simp [dfsPathSeqList]⟩
        | cons c cs ihc =>
            intro hcs_nd hcs_sub
            rcases List.nodup_cons.mp hcs_nd with ⟨hc_not, hcs_nd'⟩
            obtain ⟨q, _, hc_eq, hc_nc⟩ := (hch_mem c).mp (hcs_sub c List.mem_cons_self)
            have hc_len : c.length = l.length + 1 := by rw [hc_eq]; simp
            obtain ⟨hr1_nd, hr1_mem, hr1_steps⟩ := ih c (hc_eq ▸ hc_nc) (by omega)
            obtain ⟨hr2_nd, hr2_mem, hr2_steps⟩ := ihc hcs_nd'
              (fun c' hc' ↦ hcs_sub c' (List.mem_cons_of_mem c hc'))
            refine ⟨?_, fun t ↦ ?_, ?_⟩
            · simp only [dfsPathSeqList, List.nodup_append]
              refine ⟨hr1_nd, hr2_nd, fun t₁ ht₁ t₂ ht₂ hEq ↦ ?_⟩
              subst hEq
              obtain ⟨hpref1, _⟩ := (hr1_mem t₁).mp ht₁
              obtain ⟨c₂, hc₂_cs, hpref2, _⟩ := (hr2_mem t₁).mp ht₂
              obtain ⟨q₂, _, hc₂_eq, _⟩ := (hch_mem c₂).mp
                (hcs_sub c₂ (List.mem_cons_of_mem c hc₂_cs))
              have hlen_c₂ : c₂.length = l.length + 1 := by rw [hc₂_eq]; simp
              have htake1 : t₁.take (l.length + 1) = c := by
                obtain ⟨r₁, rfl⟩ := hpref1
                rw [List.take_append_of_le_length hc_len.ge, List.take_of_length_le hc_len.le]
              have htake2 : t₁.take (l.length + 1) = c₂ := by
                obtain ⟨r₂, rfl⟩ := hpref2
                rw [List.take_append_of_le_length hlen_c₂.ge, List.take_of_length_le hlen_c₂.le]
              exact hc_not ((htake1.symm.trans htake2) ▸ hc₂_cs)
            · simp only [dfsPathSeqList, List.mem_append, hr1_mem, hr2_mem]
              constructor
              · rintro (⟨h1, h2⟩ | ⟨c', hc', h1, h2⟩)
                · exact ⟨c, List.mem_cons_self, h1, h2⟩
                · exact ⟨c', List.mem_cons_of_mem c hc', h1, h2⟩
              · rintro ⟨c', hc', h1, h2⟩
                rcases List.mem_cons.mp hc' with rfl | hc''
                · exact Or.inl ⟨h1, h2⟩
                · exact Or.inr ⟨c', hc'', h1, h2⟩
            · simp only [dfsPathSeqList, List.length_append, Nat.add_mul]
              exact Nat.add_le_add hr1_steps hr2_steps
      obtain ⟨hsub_nd, hsub_mem, hsub_steps⟩ := hlist _ hch_nd (fun _ h ↦ h)
      refine ⟨?_, fun t ↦ ?_, ?_⟩
      · simp only [dfsPathSeqs, List.nodup_cons]
        refine ⟨fun hl_in ↦ ?_, hsub_nd⟩
        obtain ⟨c, hc_ch, hpref, _⟩ := (hsub_mem l).mp hl_in
        obtain ⟨q, _, hc_eq, _⟩ := (hch_mem c).mp hc_ch
        have hle := hpref.length_le
        rw [hc_eq, List.length_append, List.length_singleton] at hle
        omega
      · simp only [dfsPathSeqs, List.mem_cons, hsub_mem]
        constructor
        · rintro (rfl | ⟨c, hc_ch, hpref, ht⟩)
          · exact ⟨List.prefix_refl t, hl⟩
          · obtain ⟨q, _, rfl, _⟩ := (hch_mem c).mp hc_ch
            exact ⟨(List.prefix_append l [q]).trans hpref, ht⟩
        · rintro ⟨hpref, ht⟩
          obtain ⟨r, rfl⟩ := hpref
          cases r with
          | nil => left; simp
          | cons q qs =>
              right
              have htake : (l ++ q :: qs).take (l.length + 1) = l ++ [q] := by
                rw [show l ++ q :: qs = (l ++ [q]) ++ qs by simp,
                  List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
              have hnc_q : IsNoncrossingPathSeq S (l ++ [q]) := by
                rw [← htake]; exact ht.take (l.length + 1)
              have hq_S : q ∈ S := (isNoncrossingPathSeq_iff.mp hnc_q).2.1 q (by simp)
              refine ⟨l ++ [q], (hch_mem _).mpr ⟨q, hq_S, rfl, hnc_q⟩, ?_, ht⟩
              exact ⟨qs, by simp⟩
      · simp only [dfsPathSeqs, List.length_cons, Nat.add_mul, one_mul]
        linarith

private noncomputable def filterCanonicalPaths (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    List (List (EuclideanSpace ℝ (Fin 2))) → List (NoncrossingPath S)
  | [] => []
  | l :: ls =>
      @dite _ (l ≠ [] ∧ IsNoncrossingPathSeq S l) (Classical.propDecidable _)
        (fun h ↦
          @ite _ (ptLexLe (l.head h.1) (l.getLast h.1)) (Classical.propDecidable _)
            (NoncrossingPath.mk l h.1 h.2 :: filterCanonicalPaths S ls)
            (filterCanonicalPaths S ls))
        (fun _ ↦ filterCanonicalPaths S ls)

/-- **Subroutine `alg:all-paths`** (Section 2, L120–123): Runs depth-first search on the tree of
non-crossing path sequences from `[]` and outputs each undirected `NoncrossingPath S` exactly once
(whenever its starting vertex lexicographically precedes its ending vertex). -/
noncomputable def listAllPaths (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Timed (List (NoncrossingPath S)) :=
  let dfs := dfsPathSeqs S S.card []
  ⟨filterCanonicalPaths S dfs.val, dfs.steps + dfs.val.length + 1⟩

private theorem filterCanonicalPaths_mem (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (ls : List (List (EuclideanSpace ℝ (Fin 2)))) (P : NoncrossingPath S) :
    P ∈ filterCanonicalPaths S ls ↔
      ∃ l ∈ ls, ∃ (hne : l ≠ []) (hl : IsNoncrossingPathSeq S l),
        ptLexLe (l.head hne) (l.getLast hne) ∧ NoncrossingPath.mk l hne hl = P := by
  induction ls with
  | nil => simp [filterCanonicalPaths]
  | cons l ls ih =>
      unfold filterCanonicalPaths
      split_ifs with h hlex
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨l', hl', hne', hnc', hle', hEq⟩)
          · exact ⟨l, Or.inl rfl, h.1, h.2, hlex, rfl⟩
          · exact ⟨l', Or.inr hl', hne', hnc', hle', hEq⟩
        · rintro ⟨l', hl', hne', hnc', hle', hEq⟩
          rcases hl' with rfl | hl''
          · exact Or.inl hEq.symm
          · exact Or.inr ⟨l', hl'', hne', hnc', hle', hEq⟩
      · simp only [ih]
        constructor
        · rintro ⟨l', hl', hne', hnc', hle', hEq⟩
          exact ⟨l', List.mem_cons_of_mem l hl', hne', hnc', hle', hEq⟩
        · rintro ⟨l', hl', hne', hnc', hle', hEq⟩
          rcases List.mem_cons.mp hl' with rfl | hl''
          · exact False.elim (hlex hle')
          · exact ⟨l', hl'', hne', hnc', hle', hEq⟩
      · simp only [ih]
        constructor
        · rintro ⟨l', hl', hne', hnc', hle', hEq⟩
          exact ⟨l', List.mem_cons_of_mem l hl', hne', hnc', hle', hEq⟩
        · rintro ⟨l', hl', hne', hnc', hle', hEq⟩
          rcases List.mem_cons.mp hl' with rfl | hl''
          · exact False.elim (h ⟨hne', hnc'⟩)
          · exact ⟨l', hl'', hne', hnc', hle', hEq⟩

private theorem filterCanonicalPaths_nodup (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (ls : List (List (EuclideanSpace ℝ (Fin 2)))) (hnd : ls.Nodup) :
    (filterCanonicalPaths S ls).Nodup := by
  induction ls with
  | nil => exact List.nodup_nil
  | cons l ls ih =>
      rcases List.nodup_cons.mp hnd with ⟨hl_not, hls_nd⟩
      unfold filterCanonicalPaths
      split_ifs with h hlex
      · refine List.nodup_cons.mpr ⟨?_, ih hls_nd⟩
        intro hmem
        obtain ⟨l', hl'm, hne', hnc', hle', hEq⟩ := (filterCanonicalPaths_mem S ls _).mp hmem
        rcases (NoncrossingPath.mk_eq_mk_iff hne' hnc' h.1 h.2).mp hEq with rfl | hrev
        · exact hl_not hl'm
        · have hhd : l'.head hne' = l.getLast h.1 := by
            subst hrev; exact List.head_reverse hne'
          have hlt : l'.getLast hne' = l.head h.1 := by
            subst hrev; exact List.getLast_reverse hne'
          rw [hhd, hlt] at hle'
          have hend_eq : l.head h.1 = l.getLast h.1 := ptLexLe_antisymm hlex hle'
          have hl_nd := (isNoncrossingPathSeq_iff.mp h.2).1
          rw [List.head_eq_getElem, List.getLast_eq_getElem] at hend_eq
          have h0 : 0 = l.length - 1 := (List.Nodup.getElem_inj_iff hl_nd).mp hend_eq
          have hlen1 : l.length = 1 := by have := List.length_pos_of_ne_nil h.1; omega
          obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen1
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append] at hrev
          exact hl_not (hrev ▸ hl'm)
      · exact ih hls_nd
      · exact ih hls_nd

private theorem dfsPathSeqs_length_le (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (dfsPathSeqs S S.card []).val.length ≤ 2 * numNoncrossingPaths S + 1 := by
  classical
  obtain ⟨hnd, hmem, _⟩ := dfsPathSeqs_spec S S.card [] (isNoncrossingPathSeq_nil S) (by simp)
  let L := (dfsPathSeqs S S.card []).val
  let Lne := L.filter (fun t ↦ decide (t ≠ []))
  have hL_le : L.length ≤ Lne.length + 1 := by
    have hsplit : L.length = Lne.length + (L.filter (fun t ↦ decide (t = []))).length := by
      have h1 := List.length_eq_length_filter_add (l := L) (f := fun t ↦ decide (t ≠ []))
      have h2 : (fun t : List (EuclideanSpace ℝ (Fin 2)) ↦ !decide (t ≠ [])) =
          (fun t ↦ decide (t = [])) := by funext t; simp
      rw [h2] at h1; exact h1
    have hnil_le : (L.filter (fun t ↦ decide (t = []))).length ≤ 1 := by
      have hsub : (L.filter (fun t ↦ decide (t = []))).toFinset ⊆ {[]} := by
        intro x hx; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
        exact Finset.mem_singleton.mpr hx.2
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup (hnd.filter _), Finset.card_singleton] at hcard
      exact hcard
    omega
  let allP : Finset (NoncrossingPath S) :=
    (Set.toFinite (Set.univ : Set (NoncrossingPath S))).toFinset
  have hP_card : allP.card = numNoncrossingPaths S := by
    rw [numNoncrossingPaths_eq, ← Set.ncard_univ,
      Set.ncard_eq_toFinset_card (Set.univ : Set (NoncrossingPath S))
        (Set.toFinite (Set.univ : Set (NoncrossingPath S)))]
  have hne_spec : ∀ t ∈ Lne, t ≠ [] ∧ IsNoncrossingPathSeq S t := fun t ht ↦ by
    obtain ⟨htL, htne⟩ := List.mem_filter.mp ht
    exact ⟨of_decide_eq_true htne, ((hmem t).mp htL).2⟩
  by_cases hLne : Lne = []
  · rw [hLne, List.length_nil] at hL_le; dsimp only [L] at hL_le; omega
  · have hS_ne : S.Nonempty := by
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil Lne hLne
      obtain ⟨htne, htnc⟩ := hne_spec t ht
      cases t with
      | nil => exact absurd rfl htne
      | cons x _ => exact ⟨x, (isNoncrossingPathSeq_iff.mp htnc).2.1 x List.mem_cons_self⟩
    let defP : NoncrossingPath S :=
      NoncrossingPath.mk [hS_ne.choose] (by simp) (isNoncrossingPathSeq_singleton hS_ne.choose_spec)
    let f : List (EuclideanSpace ℝ (Fin 2)) → NoncrossingPath S × Bool := fun t ↦
      if h : t ≠ [] ∧ IsNoncrossingPathSeq S t then
        (NoncrossingPath.mk t h.1 h.2, decide (ptLexLe (t.head h.1) (t.getLast h.1)))
      else (defP, false)
    have hf_le : Lne.toFinset.card ≤ (allP ×ˢ (Finset.univ : Finset Bool)).card := by
      refine Finset.card_le_card_of_injOn f (fun t _ ↦ by simp [allP])
        (fun t₁ h1 t₂ h2 heq ↦ ?_)
      have h1' := hne_spec t₁ (List.mem_toFinset.mp (Finset.mem_coe.mp h1))
      have h2' := hne_spec t₂ (List.mem_toFinset.mp (Finset.mem_coe.mp h2))
      dsimp only [f] at heq
      split_ifs at heq
      rw [Prod.mk.injEq] at heq
      rcases (NoncrossingPath.mk_eq_mk_iff h1'.1 h1'.2 h2'.1 h2'.2).mp heq.1 with h | hrev
      · exact h
      · by_cases hlen1 : t₂.length = 1
        · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen1
          simpa using hrev
        · have h2_nd := (isNoncrossingPathSeq_iff.mp h2'.2).1
          have hne_end : t₂.head h2'.1 ≠ t₂.getLast h2'.1 := by
            rw [List.head_eq_getElem, List.getLast_eq_getElem]
            intro hEq
            have := (List.Nodup.getElem_inj_iff h2_nd).mp hEq
            have := List.length_pos_of_ne_nil h2'.1; omega
          have hhd1 : t₁.head h1'.1 = t₂.getLast h2'.1 := by
            subst hrev; exact List.head_reverse h1'.1
          have hlt1 : t₁.getLast h1'.1 = t₂.head h2'.1 := by
            subst hrev; exact List.getLast_reverse h1'.1
          have hdec := heq.2
          rw [hhd1, hlt1] at hdec
          by_cases hle2 : ptLexLe (t₂.head h2'.1) (t₂.getLast h2'.1)
          · have hle1 : ptLexLe (t₂.getLast h2'.1) (t₂.head h2'.1) :=
              of_decide_eq_true (hdec.trans (decide_eq_true hle2))
            exact False.elim (hne_end (ptLexLe_antisymm hle2 hle1))
          · have hle1 : ptLexLe (t₂.getLast h2'.1) (t₂.head h2'.1) :=
              (ptLexLe_total _ _).resolve_left hle2
            have := (decide_eq_true hle1).symm.trans hdec
            exact False.elim (hle2 (of_decide_eq_true this.symm))
    rw [List.toFinset_card_of_nodup (hnd.filter _), Finset.card_product, hP_card,
      Finset.card_univ, Fintype.card_bool] at hf_le
    dsimp only [L, Lne] at hL_le
    omega

/-- Specification of `listAllPaths` (`alg:all-paths`): lists every undirected `NoncrossingPath S`
exactly once, with step count `O(|S|^2 · #path(S))`. -/
theorem listAllPaths_spec (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (listAllPaths S).val.Nodup ∧
    (∀ P : NoncrossingPath S, P ∈ (listAllPaths S).val) ∧
    (listAllPaths S).steps ≤
      (2 * numNoncrossingPaths S + 1) * (2 * S.card ^ 2 + S.card + 2) + 1 := by
  obtain ⟨hnd, hmem, hst⟩ := dfsPathSeqs_spec S S.card [] (isNoncrossingPathSeq_nil S) (by simp)
  have hlen := dfsPathSeqs_length_le S
  refine ⟨filterCanonicalPaths_nodup S _ hnd, fun P ↦ ?_, ?_⟩
  · obtain ⟨l, hne, hl, rfl⟩ := P.exists_rep
    rw [listAllPaths, filterCanonicalPaths_mem]
    rcases ptLexLe_total (l.head hne) (l.getLast hne) with hle | hge
    · exact ⟨l, (hmem l).mpr ⟨List.nil_prefix, hl⟩, hne, hl, hle, rfl⟩
    · have hne' : l.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
      refine ⟨l.reverse, (hmem l.reverse).mpr ⟨List.nil_prefix, hl.reverse⟩, hne', hl.reverse, ?_,
        (NoncrossingPath.mk_eq_mk_iff hne' hl.reverse hne hl).mpr (Or.inr rfl)⟩
      rw [List.head_reverse hne', List.getLast_reverse hne']; exact hge
  · dsimp only [listAllPaths]
    calc (dfsPathSeqs S S.card []).steps + (dfsPathSeqs S S.card []).val.length + 1
        ≤ (dfsPathSeqs S S.card []).val.length * (2 * S.card ^ 2 + S.card + 1) +
            (dfsPathSeqs S S.card []).val.length + 1 := by omega
      _ = (dfsPathSeqs S S.card []).val.length * (2 * S.card ^ 2 + S.card + 2) + 1 := by ring
      _ ≤ (2 * numNoncrossingPaths S + 1) * (2 * S.card ^ 2 + S.card + 2) + 1 := by
            have := Nat.mul_le_mul_right (2 * S.card ^ 2 + S.card + 2) hlen; omega

private noncomputable def filterHamPaths (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    List (NoncrossingPath S) → List (NoncrossingHamPath S)
  | [] => []
  | P :: Ps =>
      if h : P.length = S.card then
        ⟨P, h⟩ :: filterHamPaths S Ps
      else
        filterHamPaths S Ps

/-- **Algorithm `alg:ham-paths`** (Section 2, L127–134): Lists all non-crossing Hamiltonian paths
of `S` by running `listAllPaths S` and outputting every path that visits all `S.card` points. -/
noncomputable def listHamPaths (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Timed (List (NoncrossingHamPath S)) :=
  let all := listAllPaths S
  ⟨filterHamPaths S all.val, all.steps + all.val.length + 1⟩

private theorem filterHamPaths_mem (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (Ps : List (NoncrossingPath S)) (H : NoncrossingHamPath S) :
    H ∈ filterHamPaths S Ps ↔ H.1 ∈ Ps := by
  induction Ps with
  | nil => simp [filterHamPaths]
  | cons P Ps ih =>
      unfold filterHamPaths
      split_ifs with h
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | hm)
          · exact Or.inl rfl
          · exact Or.inr hm
        · rintro (hEq | hm)
          · exact Or.inl (Subtype.ext hEq)
          · exact Or.inr hm
      · simp only [List.mem_cons, ih]
        exact ⟨fun hm ↦ Or.inr hm, fun hm ↦ hm.resolve_left fun hEq ↦ h (hEq ▸ H.2)⟩

private theorem filterHamPaths_nodup (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (Ps : List (NoncrossingPath S)) (hnd : Ps.Nodup) :
    (filterHamPaths S Ps).Nodup := by
  induction Ps with
  | nil => exact List.nodup_nil
  | cons P Ps ih =>
      rcases List.nodup_cons.mp hnd with ⟨hP_not, hPs_nd⟩
      unfold filterHamPaths
      split_ifs with h
      · refine List.nodup_cons.mpr
          ⟨fun hm ↦ hP_not ((filterHamPaths_mem S Ps _).mp hm), ih hPs_nd⟩
      · exact ih hPs_nd

/-- Specification of `listHamPaths` (`alg:ham-paths`): lists every `NoncrossingHamPath S`
exactly once. -/
theorem listHamPaths_spec (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (listHamPaths S).val.Nodup ∧
    (∀ H : NoncrossingHamPath S, H ∈ (listHamPaths S).val) ∧
    (listHamPaths S).steps ≤
      (2 * numNoncrossingPaths S + 1) * (2 * S.card ^ 2 + S.card + 3) + 2 := by
  classical
  obtain ⟨hnd, hmem, hst⟩ := listAllPaths_spec S
  have hall_len : (listAllPaths S).val.length ≤ numNoncrossingPaths S := by
    let allP : Finset (NoncrossingPath S) :=
      (Set.toFinite (Set.univ : Set (NoncrossingPath S))).toFinset
    have hcard : allP.card = numNoncrossingPaths S := by
      rw [numNoncrossingPaths_eq, ← Set.ncard_univ,
        Set.ncard_eq_toFinset_card (Set.univ : Set (NoncrossingPath S))
          (Set.toFinite (Set.univ : Set (NoncrossingPath S)))]
    have hsub : (listAllPaths S).val.toFinset ⊆ allP := fun _ _ ↦ by simp [allP]
    simpa [List.toFinset_card_of_nodup hnd, hcard] using Finset.card_le_card hsub
  refine ⟨filterHamPaths_nodup S _ hnd, fun H ↦ (filterHamPaths_mem S _ H).mpr (hmem H.1), ?_⟩
  dsimp only [listHamPaths]
  have : (listAllPaths S).val.length ≤ 2 * numNoncrossingPaths S + 1 := by omega
  nlinarith

/-- **Theorem `thm:path-alg`** (Section 2, L136–145): There exists a universal exponent `C ≥ 1`
such that for every planar point set `S` with `2 ≤ S.card` (not assumed to be in general position),
`listHamPaths S` lists all non-crossing Hamiltonian paths in at most
`(|S| · #ham(S)) ^ C` steps. -/
theorem exists_listHamPaths_steps_le_pow :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ S.card →
      (listHamPaths S).steps ≤ (S.card * numNoncrossingHamPaths S) ^ C := by
  obtain ⟨C₀, hC₀1, hpath⟩ := exists_numNoncrossingPaths_le_pow
  refine ⟨C₀ + 7, by omega, fun S hS2 ↦ ?_⟩
  have hham1 : 1 ≤ numNoncrossingHamPaths S :=
    one_le_numNoncrossingHamPaths_of_nonempty (Finset.card_pos.mp (by omega))
  let B := S.card * numNoncrossingHamPaths S
  have hB2 : 2 ≤ B := by
    have : S.card * 1 ≤ S.card * numNoncrossingHamPaths S := Nat.mul_le_mul_left _ hham1
    omega
  have hS_le_B : S.card ≤ B := by
    have : S.card * 1 ≤ S.card * numNoncrossingHamPaths S := Nat.mul_le_mul_left _ hham1
    omega
  have hp_le : numNoncrossingPaths S ≤ B ^ C₀ := hpath S
  have hBC0 : 1 ≤ B ^ C₀ := Nat.one_le_pow C₀ B (by omega)
  have hstep := (listHamPaths_spec S).2.2
  have h1 : 2 * numNoncrossingPaths S + 1 ≤ 3 * B ^ C₀ := by omega
  have h2 : 2 * S.card ^ 2 + S.card + 3 ≤ 6 * B ^ 2 := by
    have hsq : S.card ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hS_le_B 2
    have hB_sq : B ≤ B ^ 2 := by nlinarith
    have h4 : 4 ≤ B ^ 2 := by nlinarith
    omega
  have h3 : (2 * numNoncrossingPaths S + 1) * (2 * S.card ^ 2 + S.card + 3) + 2 ≤
      32 * B ^ (C₀ + 2) := by
    have hmul : (2 * numNoncrossingPaths S + 1) * (2 * S.card ^ 2 + S.card + 3) ≤
        (3 * B ^ C₀) * (6 * B ^ 2) := Nat.mul_le_mul h1 h2
    have heq : (3 * B ^ C₀) * (6 * B ^ 2) = 18 * B ^ (C₀ + 2) := by rw [pow_add]; ring
    have hBC2 : 1 ≤ B ^ (C₀ + 2) := Nat.one_le_pow (C₀ + 2) B (by omega)
    omega
  have h32 : 32 ≤ B ^ 5 := by
    have : 2 ^ 5 ≤ B ^ 5 := Nat.pow_le_pow_left hB2 5
    omega
  calc (listHamPaths S).steps
      ≤ 32 * B ^ (C₀ + 2) := hstep.trans h3
    _ ≤ B ^ 5 * B ^ (C₀ + 2) := Nat.mul_le_mul_right _ h32
    _ = B ^ (C₀ + 7) := by rw [← pow_add]; congr 1; omega

/-- Universal variant of Theorem `thm:path-alg` covering all finite point sets `S` (including
`|S| ≤ 1`). -/
theorem exists_listHamPaths_steps_le_pow_all :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
      (listHamPaths S).steps ≤ ((S.card + 2) * (numNoncrossingHamPaths S + 1)) ^ C := by
  obtain ⟨C₀, hC₀1, hpath⟩ := exists_numNoncrossingPaths_le_pow
  refine ⟨C₀ + 7, by omega, fun S ↦ ?_⟩
  let B := (S.card + 2) * (numNoncrossingHamPaths S + 1)
  have hB2 : 2 ≤ B := by
    have : 2 * 1 ≤ (S.card + 2) * (numNoncrossingHamPaths S + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hS_le_B : S.card ≤ B := by
    have : S.card * 1 ≤ (S.card + 2) * (numNoncrossingHamPaths S + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmul_le : S.card * numNoncrossingHamPaths S ≤ B :=
    Nat.mul_le_mul (by omega) (by omega)
  have hp_le : numNoncrossingPaths S ≤ B ^ C₀ :=
    (hpath S).trans (Nat.pow_le_pow_left hmul_le C₀)
  have hBC0 : 1 ≤ B ^ C₀ := Nat.one_le_pow C₀ B (by omega)
  have hstep := (listHamPaths_spec S).2.2
  have h1 : 2 * numNoncrossingPaths S + 1 ≤ 3 * B ^ C₀ := by omega
  have h2 : 2 * S.card ^ 2 + S.card + 3 ≤ 6 * B ^ 2 := by
    have hsq : S.card ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hS_le_B 2
    have hB_sq : B ≤ B ^ 2 := by nlinarith
    have h4 : 4 ≤ B ^ 2 := by nlinarith
    omega
  have h3 : (2 * numNoncrossingPaths S + 1) * (2 * S.card ^ 2 + S.card + 3) + 2 ≤
      32 * B ^ (C₀ + 2) := by
    have hmul : (2 * numNoncrossingPaths S + 1) * (2 * S.card ^ 2 + S.card + 3) ≤
        (3 * B ^ C₀) * (6 * B ^ 2) := Nat.mul_le_mul h1 h2
    have heq : (3 * B ^ C₀) * (6 * B ^ 2) = 18 * B ^ (C₀ + 2) := by rw [pow_add]; ring
    have hBC2 : 1 ≤ B ^ (C₀ + 2) := Nat.one_le_pow (C₀ + 2) B (by omega)
    omega
  have h32 : 32 ≤ B ^ 5 := by
    have : 2 ^ 5 ≤ B ^ 5 := Nat.pow_le_pow_left hB2 5
    omega
  calc (listHamPaths S).steps
      ≤ 32 * B ^ (C₀ + 2) := hstep.trans h3
    _ ≤ B ^ 5 * B ^ (C₀ + 2) := Nat.mul_le_mul_right _ h32
    _ = B ^ (C₀ + 7) := by rw [← pow_add]; congr 1; omega

/-! ### 3. Polynomial-Time Exact `offline` Computation and Path Log-Counting Approximation -/

/-- Exact polynomial-time computation of `offline S` by checking all lines determined by pairs of
distinct points in `S` (`O(|S|^3)` steps). -/
noncomputable def computeOffline (S : Finset (EuclideanSpace ℝ (Fin 2))) : Timed ℕ := by
  classical
  let pairs := (ptEnum S).flatMap fun a ↦ (ptEnum S).map fun b ↦ (a, b)
  let counts := pairs.filterMap fun ab ↦
    if ab.1 ≠ ab.2 then
      some ((ptEnum S).countP fun x ↦ decide (orient2D ab.1 ab.2 x ≠ 0))
    else none
  exact ⟨if counts = [] then 0 else counts.foldr min S.card, S.card ^ 3 + 1⟩

private theorem foldr_min_le_of_mem {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    l.foldr min init ≤ x := by
  induction l with
  | nil => cases hx
  | cons a tl ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | htl
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih htl)

private theorem le_foldr_min {l : List ℕ} {init m : ℕ} (hinit : m ≤ init)
    (hl : ∀ x ∈ l, m ≤ x) : m ≤ l.foldr min init := by
  induction l with
  | nil => exact hinit
  | cons a tl ih =>
      simp only [List.foldr_cons]
      exact le_min (hl a List.mem_cons_self)
        (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

/-- `computeOffline S` computes `offline S` exactly in `S.card ^ 3 + 1` steps. -/
theorem computeOffline_spec (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (computeOffline S).val = offline S ∧ (computeOffline S).steps = S.card ^ 3 + 1 := by
  classical
  refine ⟨?_, rfl⟩
  unfold computeOffline
  dsimp only
  let pairs := (ptEnum S).flatMap fun a ↦ (ptEnum S).map fun b ↦ (a, b)
  let counts := pairs.filterMap fun ab ↦
    if ab.1 ≠ ab.2 then
      some ((ptEnum S).countP fun x ↦ decide (orient2D ab.1 ab.2 x ≠ 0))
    else none
  have hcount_eq : ∀ a b : EuclideanSpace ℝ (Fin 2),
      ((ptEnum S).countP fun x ↦ decide (orient2D a b x ≠ 0)) =
        (S.filter fun x ↦ orient2D a b x ≠ 0).card := by
    intro a b
    rw [List.countP_eq_length_filter]
    have htf : ((ptEnum S).filter fun x ↦ decide (orient2D a b x ≠ 0)).toFinset =
        S.filter fun x ↦ orient2D a b x ≠ 0 := by
      ext x; simp [List.mem_toFinset, mem_ptEnum]
    rw [← htf, List.toFinset_card_of_nodup ((ptEnum_nodup S).filter _)]
  have hmem_c : ∀ k, k ∈ counts ↔
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ k = (S.filter fun x ↦ orient2D a b x ≠ 0).card := by
    intro k
    simp only [counts, pairs, List.mem_filterMap, List.mem_flatMap, List.mem_map, mem_ptEnum]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨a', ha', b', hb', hEq⟩, hres⟩
      simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
      split_ifs at hres with hab
      rw [Option.some.injEq] at hres
      exact ⟨a', ha', b', hb', hab, hres.symm.trans (hcount_eq a' b')⟩
    · rintro ⟨a, ha, b, hb, hab, rfl⟩
      refine ⟨(a, b), ⟨a, ha, b, hb, rfl⟩, ?_⟩
      dsimp only
      split_ifs
      exact congrArg some (hcount_eq a b)
  change (if counts = [] then 0 else counts.foldr min S.card) = offline S
  split_ifs with hEmpty
  · have hS1 : S.card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
      have hmem := (hmem_c _).mpr ⟨a, ha, b, hb, hab, rfl⟩
      rw [hEmpty] at hmem; cases hmem
    have hcol : Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
      collinear_of_subsingleton (Finset.card_le_one.mp hS1)
    exact ((offline_eq_zero_iff S).mpr hcol).symm
  · apply le_antisymm
    · obtain ⟨K, hKS, hKcard, hKcol⟩ := exists_subset_card_offline S
      by_cases hrem : (S \ K).card ≤ 1
      · have hS2 : 2 ≤ S.card := by
          obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil counts hEmpty
          obtain ⟨a, ha, b, hb, hab, _⟩ := (hmem_c k).mp hk
          exact Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        have hmem := (hmem_c _).mpr ⟨a, ha, b, hb, hab, rfl⟩
        have hle := foldr_min_le_of_mem (init := S.card) hmem
        have ha_not : a ∉ S.filter (fun x ↦ orient2D a b x ≠ 0) := by
          simp [orient2D_self_outer]
        have hb_not : b ∉ S.filter (fun x ↦ orient2D a b x ≠ 0) := by
          simp [orient2D_self_right]
        have hsub : S.filter (fun x ↦ orient2D a b x ≠ 0) ⊆ S \ {a, b} := by
          intro x hx; obtain ⟨hxS, hne⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_sdiff.mpr ⟨hxS, fun hpair ↦ ?_⟩
          rcases Finset.mem_insert.mp hpair with rfl | hxb
          · exact ha_not hx
          · rw [Finset.mem_singleton.mp hxb] at hx; exact hb_not hx
        have hcard_ab : (S \ {a, b}).card = S.card - 2 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxb
            · exact ha
            · rw [Finset.mem_singleton.mp hxb]; exact hb), Finset.card_pair hab]
        have hcard_K : (S \ K).card = S.card - K.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKS]
        have hle2 := (Finset.card_le_card hsub).trans_eq hcard_ab
        omega
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (S \ K).card)
        have haS := (Finset.mem_sdiff.mp ha).1
        have hbS := (Finset.mem_sdiff.mp hb).1
        have hmem := (hmem_c _).mpr ⟨a, haS, b, hbS, hab, rfl⟩
        have hsub : S.filter (fun x ↦ orient2D a b x ≠ 0) ⊆ K := by
          intro x hx; obtain ⟨hxS, hne⟩ := Finset.mem_filter.mp hx
          by_contra hxK
          have hxSK : x ∈ S \ K := Finset.mem_sdiff.mpr ⟨hxS, hxK⟩
          have h0 : orient2D a b x = 0 := (collinear_triple_iff_orient2D_eq_zero a b x).mp
            (hKcol.subset fun y hy ↦ by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
              rcases hy with rfl | rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›)
          exact hne h0
        exact (foldr_min_le_of_mem hmem).trans ((Finset.card_le_card hsub).trans hKcard.le)
    · refine le_foldr_min (offline_le_card S) fun k hk ↦ ?_
      obtain ⟨a, ha, b, hb, hab, rfl⟩ := (hmem_c k).mp hk
      let K := S.filter fun x ↦ orient2D a b x ≠ 0
      refine offline_le_card_of_collinear (Finset.filter_subset _ _) ?_
      have hcol : ∀ x ∈ S \ K, orient2D a b x = 0 := fun x hx ↦ by
        by_contra hne
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hne⟩)
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨a, b - a, fun x hx ↦ ?_⟩
      have ht := (collinear_triple_iff_orient2D_eq_zero a b x).mpr (hcol x (Finset.mem_coe.mp hx))
      rw [collinear_iff_exists_forall_eq_smul_vadd] at ht
      obtain ⟨p₀, v, hv⟩ := ht
      obtain ⟨ra, hra⟩ := hv a (by simp)
      obtain ⟨rb, hrb⟩ := hv b (by simp)
      obtain ⟨rx, hrx⟩ := hv x (by simp)
      have hba : rb - ra ≠ 0 := fun h ↦ hab (by
        have h1 : rb = ra := by linarith
        rw [hra, hrb, h1])
      refine ⟨(rx - ra) / (rb - ra), ?_⟩
      rw [hrx, hra, hrb]
      simp only [vadd_eq_add]
      have hsub : rb • v + p₀ - (ra • v + p₀) = (rb - ra) • v := by rw [sub_smul]; abel
      rw [hsub, smul_smul, div_mul_cancel₀ _ hba, sub_smul]
      abel

/-- Polynomial-time constant-factor approximation to `log #path(S)` and
`log |S| + log #ham(S)` (Abstract L64, Section 1 L73): returns
`log |S| + k * (log (|S| / (k + 1)) + 1)` where `k = offline S`. -/
noncomputable def approxLogPaths (S : Finset (EuclideanSpace ℝ (Fin 2))) : Timed ℝ :=
  let k := computeOffline S
  ⟨Real.log (S.card : ℝ) + (k.val : ℝ) * (Real.log ((S.card : ℝ) / ((k.val : ℝ) + 1)) + 1),
    k.steps + 1⟩

/-- **Log-counting approximation for paths** (Abstract L64, Section 1 L73, Section 3):
`approxLogPaths S` runs in `|S|^3 + 2` steps and approximates both `log #path(S)` and
`log |S| + log #ham(S)` to within universal positive constant factors for all `|S| ≥ 2`. -/
theorem exists_approxLogPaths_const_factor :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧
      ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ S.card →
        (approxLogPaths S).steps ≤ S.card ^ 3 + 2 ∧
        c₁ * (approxLogPaths S).val ≤
          Real.log (S.card : ℝ) + Real.log (numNoncrossingHamPaths S : ℝ) ∧
        Real.log (numNoncrossingPaths S : ℝ) ≤ C₁ * (approxLogPaths S).val := by
  obtain ⟨C_up, hCup_pos, hCup⟩ := exists_log_numNoncrossingPaths_le
  obtain ⟨c_lo, hclo_pos, hclo⟩ := exists_log_numNoncrossingHamPaths_ge_add_one
  refine ⟨min 1 c_lo, C_up, lt_min zero_lt_one hclo_pos, hCup_pos, fun S hS2 ↦ ?_⟩
  obtain ⟨hk_val, hk_st⟩ := computeOffline_spec S
  have hval : (approxLogPaths S).val =
      Real.log (S.card : ℝ) +
        (offline S : ℝ) * (Real.log ((S.card : ℝ) / ((offline S : ℝ) + 1)) + 1) := by
    simp only [approxLogPaths, hk_val]
  have hlogn_nn : 0 ≤ Real.log (S.card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ S.card))
  have hk_term_nn :
      0 ≤ (offline S : ℝ) * (Real.log ((S.card : ℝ) / ((offline S : ℝ) + 1)) + 1) := by
    by_cases hk0 : offline S = 0
    · simp [hk0]
    · have hk_le : offline S + 1 ≤ S.card := by
        obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        have hsub : {p, q} ⊆ S := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxq
          · exact hp
          · rw [Finset.mem_singleton.mp hxq]; exact hq
        let T := S \ (S \ {p, q})
        have hT : T = {p, q} := Finset.sdiff_sdiff_eq_self hsub
        have hcol2 : Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) := by
          rw [hT, Finset.coe_pair]; exact collinear_pair ℝ p q
        have hle := offline_le_card_of_collinear (Finset.sdiff_subset (t := {p, q})) hcol2
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hpq] at hle
        omega
      have h1 : (1 : ℝ) ≤ (S.card : ℝ) / ((offline S : ℝ) + 1) :=
        (one_le_div (by positivity)).mpr (by exact_mod_cast hk_le)
      exact mul_nonneg (Nat.cast_nonneg _) (by linarith [Real.log_nonneg h1])
  refine ⟨by simp [approxLogPaths, hk_st], ?_, ?_⟩
  · rw [hval, mul_add]
    have h1 : min 1 c_lo * Real.log (S.card : ℝ) ≤ 1 * Real.log (S.card : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hlogn_nn
    have h2 : min 1 c_lo *
          ((offline S : ℝ) * (Real.log ((S.card : ℝ) / ((offline S : ℝ) + 1)) + 1)) ≤
        c_lo * ((offline S : ℝ) * (Real.log ((S.card : ℝ) / ((offline S : ℝ) + 1)) + 1)) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hk_term_nn
    linarith [hclo S hS2]
  · rw [hval]; exact hCup S hS2

end Papers.arxiv_2303_00147
