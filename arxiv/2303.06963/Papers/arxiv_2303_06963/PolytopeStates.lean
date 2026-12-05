module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Sara Ugolini, "Encoding
   de Finetti's coherence within Lukasiewicz logic and MV-algebras", arXiv:2303.06963,
   https://arxiv.org/abs/2303.06963. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06963.TwoLayerLogic
public import PaperLib.Geometry.Convex.RationalTriangulation

/-!
# Section 2.3 (cont.): Mundici Good Sequences and Image Polytope States

Develops Mundici's carry-normalized good sequences and linear inequality transfer for `GroupState`
on `FreeMVAlgebra (Fin n)` (`groupState_sum_le_of_evalCube_sum_le`), together with the rational
polytope realization `imagePolytope f` of finite tuples of McNaughton functions and its linear
inequality preservation (`groupState_evalGroup_polytope_le`), preparing the partial-embedding proof
in `arXiv:2303.06963`.

## Main declarations

- `Papers.arxiv_2303_06963.carrySum`, `Papers.arxiv_2303_06963.GoodList`
- `Papers.arxiv_2303_06963.groupState_sum_le_of_evalCube_sum_le`
- `Papers.arxiv_2303_06963.tupleEvalCube`, `Papers.arxiv_2303_06963.imagePolytope`
- `Papers.arxiv_2303_06963.isRationalPolytope_imagePolytope`
- `Papers.arxiv_2303_06963.groupState_evalGroup_polytope_le`

## Source correspondence

- Section 2.3 (`main.tex:302-346`, Definition 2.13  and Lemma 2.16
  ): Mundici good-sequence additivity and rational-polytope state bounds.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_06963

/-! ### Part 1: Mundici Carry-Normalization and Linear Inequality Transfer -/

section GoodSequences

private lemma list_getD_eq_getElem {α : Type*} :
    ∀ (l : List α) (d : α) (i : ℕ) (h : i < l.length), l.getD i d = l[i]'h
  | [], _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, _, 0, _ => rfl
  | _ :: l, d, i + 1, h => by
    simpa [List.getD] using list_getD_eq_getElem l d i (Nat.lt_of_succ_lt_succ h)

private lemma list_getD_eq_default {α : Type*} :
    ∀ (l : List α) (d : α) (i : ℕ) (_ : l.length ≤ i), l.getD i d = d
  | [], _, _, _ => rfl
  | _ :: _, _, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ :: l, d, i + 1, h => by
    simpa [List.getD] using list_getD_eq_default l d i (Nat.le_of_succ_le_succ h)

/-- Insert `b` into a list in an MV-algebra using base-1 carry addition `(a ⊕ b, a ⊙ b)`. -/
def addOne {A : Type*} [MVAlgebra A] (b : A) : List A → List A
  | [] => [b]
  | a :: l => MVAlgebra.mvAdd a b :: addOne (MVAlgebra.mvMul a b) l

/-- Canonical carry-normalized list (`good sequence`) representing the formal sum of `l`. -/
def carrySum {A : Type*} [MVAlgebra A] : List A → List A
  | [] => []
  | a :: l => addOne a (carrySum l)

private lemma length_addOne {A : Type*} [MVAlgebra A] (b : A) (l : List A) :
    (addOne b l).length = l.length + 1 := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp [addOne, ih]

private lemma length_carrySum {A : Type*} [MVAlgebra A] (l : List A) :
    (carrySum l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [carrySum, length_addOne, ih]

private lemma map_addOne {A B : Type*} [MVAlgebra A] [MVAlgebra B] (f : MVHom A B)
    (b : A) (l : List A) : (addOne b l).map f = addOne (f b) (l.map f) := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp [addOne, f.map_mvAdd, f.map_mvMul, ih]

private lemma map_carrySum {A B : Type*} [MVAlgebra A] [MVAlgebra B] (f : MVHom A B)
    (l : List A) : (carrySum l).map f = carrySum (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [carrySum, map_addOne, ih]

/-- Good-list predicate on `List unitInterval`: `1`s followed by at most one `< 1` entry,
then `0`s. -/
def GoodList : List unitInterval → Prop
  | [] => True
  | a :: l =>
    (a = MVAlgebra.mvOne → GoodList l) ∧
      (a ≠ MVAlgebra.mvOne → ∀ b ∈ l, b = MVAlgebra.mvZero)

private lemma goodList_of_forall_zero (l : List unitInterval)
    (hl0 : ∀ b ∈ l, b = MVAlgebra.mvZero) : GoodList l := by
  induction l with
  | nil => trivial
  | cons c lc ih =>
    refine ⟨fun hc ↦ ?_, fun _ d hd ↦ hl0 d (List.mem_cons_of_mem _ hd)⟩
    have hc0 := hl0 c List.mem_cons_self
    rw [hc] at hc0
    have hv := congrArg Subtype.val hc0
    rw [coe_mvOne_icc, coe_mvZero_icc] at hv
    exact False.elim (one_ne_zero hv)

private lemma goodList_append_replicate_zero (l : List unitInterval) (k : ℕ)
    (hl : GoodList l) : GoodList (l ++ List.replicate k MVAlgebra.mvZero) := by
  induction l with
  | nil =>
    cases k with
    | zero => trivial
    | succ m =>
      refine ⟨fun h ↦ False.elim ?_, fun _ b hb ↦ (List.mem_replicate.mp hb).2⟩
      have hv := congrArg Subtype.val h
      rw [coe_mvZero_icc, coe_mvOne_icc] at hv
      exact zero_ne_one hv
  | cons a l ih =>
    refine ⟨fun ha ↦ ih (hl.1 ha), fun hne b hb ↦ ?_⟩
    rcases List.mem_append.mp hb with hbl | hbr
    · exact hl.2 hne b hbl
    · exact (List.mem_replicate.mp hbr).2

private lemma addOne_mvZero_eq (l : List unitInterval) (hl : ∀ b ∈ l, b = MVAlgebra.mvZero) :
    addOne MVAlgebra.mvZero l = l ++ [MVAlgebra.mvZero] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : a = MVAlgebra.mvZero := hl a List.mem_cons_self
    subst ha
    simp [addOne, MVAlgebra.mvAdd_zero, MVAlgebra.mvMul_zero,
      ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)]

private lemma goodList_addOne (b : unitInterval) (l : List unitInterval) (hl : GoodList l) :
    GoodList (addOne b l) := by
  induction l generalizing b with
  | nil => exact ⟨fun _ ↦ trivial, fun _ _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons a l ih =>
    by_cases ha : a = MVAlgebra.mvOne
    · subst ha
      rw [addOne, MVAlgebra.mvOne_mvAdd, MVAlgebra.one_mvMul]
      exact ⟨fun _ ↦ ih b (hl.1 rfl), fun hne ↦ False.elim (hne rfl)⟩
    · have hl0 := hl.2 ha
      have ha_lt : (a : ℝ) < 1 :=
        lt_of_le_of_ne a.2.2 fun h ↦ ha (Subtype.ext (h.trans coe_mvOne_icc.symm))
      by_cases hsum : (a : ℝ) + (b : ℝ) ≤ 1
      · have hmul0 : MVAlgebra.mvMul a b = MVAlgebra.mvZero := by
          apply Subtype.ext; rw [coe_mvMul_icc, coe_mvZero_icc]; exact max_eq_right (by linarith)
        rw [addOne, hmul0, addOne_mvZero_eq l hl0]
        refine ⟨fun _ ↦ goodList_append_replicate_zero l 1 (goodList_of_forall_zero l hl0),
          fun _ c hc ↦ ?_⟩
        rcases List.mem_append.mp hc with hcl | hcr
        · exact hl0 c hcl
        · exact List.mem_singleton.mp hcr
      · have hgt : 1 < (a : ℝ) + (b : ℝ) := lt_of_not_ge hsum
        have hadd1 : MVAlgebra.mvAdd a b = MVAlgebra.mvOne := by
          apply Subtype.ext; rw [coe_mvAdd_icc, coe_mvOne_icc]; exact inf_eq_right.mpr hgt.le
        rw [addOne, hadd1]
        refine ⟨fun _ ↦ ih (MVAlgebra.mvMul a b) (goodList_of_forall_zero l hl0),
          fun hne ↦ False.elim (hne rfl)⟩

private lemma goodList_carrySum (l : List unitInterval) : GoodList (carrySum l) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact goodList_addOne a (carrySum l) ih

private lemma sum_unitInterval_addOne (b : unitInterval) (l : List unitInterval) :
    ((addOne b l).map (fun x : unitInterval ↦ (x : ℝ))).sum =
      (b : ℝ) + (l.map (fun x : unitInterval ↦ (x : ℝ))).sum := by
  induction l generalizing b with
  | nil => simp [addOne]
  | cons a l ih =>
    simp only [addOne, List.map_cons, List.sum_cons, ih]
    rw [coe_mvAdd_icc, coe_mvMul_icc]
    rcases le_total ((a : ℝ) + (b : ℝ)) 1 with h | h
    · rw [inf_eq_left.mpr h, max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [inf_eq_right.mpr h, max_eq_left (sub_nonneg.mpr h)]; ring

private lemma sum_unitInterval_carrySum (l : List unitInterval) :
    ((carrySum l).map (fun x : unitInterval ↦ (x : ℝ))).sum =
      (l.map (fun x : unitInterval ↦ (x : ℝ))).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [carrySum, sum_unitInterval_addOne, ih, List.map_cons, List.sum_cons]

private lemma goodList_pointwise_le : ∀ (xs ys : List unitInterval),
    xs.length = ys.length → GoodList xs → GoodList ys →
    (xs.map (fun x : unitInterval ↦ (x : ℝ))).sum ≤
      (ys.map (fun y : unitInterval ↦ (y : ℝ))).sum →
    ∀ i : ℕ, xs.getD i MVAlgebra.mvZero ≤ ys.getD i MVAlgebra.mvZero
  | [], [], _, _, _, _, _ => le_rfl
  | a :: xs, b :: ys, hlen, hx, hy, hsum, i => by
    have hlen' : xs.length = ys.length := Nat.succ.inj hlen
    by_cases hb : b = MVAlgebra.mvOne
    · subst hb
      cases i with
      | zero => exact Subtype.mk_le_mk.mpr (a.2.2.trans coe_mvOne_icc.symm.le)
      | succ k =>
        by_cases ha : a = MVAlgebra.mvOne
        · subst ha
          have hsum' : (xs.map (fun x : unitInterval ↦ (x : ℝ))).sum ≤
              (ys.map (fun y : unitInterval ↦ (y : ℝ))).sum := by
            simp only [List.map_cons, List.sum_cons] at hsum; linarith
          exact goodList_pointwise_le xs ys hlen' (hx.1 rfl) (hy.1 rfl) hsum' k
        · have hx0 := hx.2 ha
          have hmem : ∀ j, xs.getD j MVAlgebra.mvZero = MVAlgebra.mvZero := fun j ↦ by
            by_cases hj : j < xs.length
            · rw [list_getD_eq_getElem xs _ j hj]; exact hx0 _ (List.getElem_mem hj)
            · rw [list_getD_eq_default xs _ j (Nat.le_of_not_lt hj)]
          change xs.getD k MVAlgebra.mvZero ≤ ys.getD k MVAlgebra.mvZero
          rw [hmem k]
          exact (ys.getD k MVAlgebra.mvZero).2.1
    · have hy0 := hy.2 hb
      have hys_sum : (ys.map (fun y : unitInterval ↦ (y : ℝ))).sum = 0 := by
        clear hlen hlen' hy hx hsum
        induction ys with
        | nil => rfl
        | cons y ys ihy =>
          have hyz : y = MVAlgebra.mvZero := hy0 y List.mem_cons_self
          simp only [List.map_cons, List.sum_cons, hyz, coe_mvZero_icc, zero_add]
          exact ihy fun z hz ↦ hy0 z (List.mem_cons_of_mem _ hz)
      have hb_lt : (b : ℝ) < 1 :=
        lt_of_le_of_ne b.2.2 fun h ↦ hb (Subtype.ext (h.trans coe_mvOne_icc.symm))
      have hx_le : (a : ℝ) + (xs.map (fun x : unitInterval ↦ (x : ℝ))).sum ≤ (b : ℝ) := by
        simp only [List.map_cons, List.sum_cons, hys_sum, add_zero] at hsum; exact hsum
      have hx_nonneg : 0 ≤ (xs.map (fun x : unitInterval ↦ (x : ℝ))).sum := by
        clear hx hlen hlen' hsum hx_le
        induction xs with
        | nil => exact le_rfl
        | cons x xs ihx => simp only [List.map_cons, List.sum_cons]; exact add_nonneg x.2.1 ihx
      have ha_lt : (a : ℝ) < 1 := by linarith
      have ha_ne : a ≠ MVAlgebra.mvOne := fun h ↦ by
        rw [h, coe_mvOne_icc] at ha_lt; exact lt_irrefl 1 ha_lt
      have hx0 := hx.2 ha_ne
      cases i with
      | zero => exact Subtype.mk_le_mk.mpr (by linarith)
      | succ k =>
        have hmem : ∀ j, xs.getD j MVAlgebra.mvZero = MVAlgebra.mvZero := fun j ↦ by
          by_cases hj : j < xs.length
          · rw [list_getD_eq_getElem xs _ j hj]; exact hx0 _ (List.getElem_mem hj)
          · rw [list_getD_eq_default xs _ j (Nat.le_of_not_lt hj)]
        change xs.getD k MVAlgebra.mvZero ≤ ys.getD k MVAlgebra.mvZero
        rw [hmem k]; exact (ys.getD k MVAlgebra.mvZero).2.1

private lemma groupState_sum_addOne {A G : Type*} [MVAlgebra A] [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)] (s : GroupState A G u)
    (b : A) (l : List A) :
    ((addOne b l).map (fun x ↦ (s x : G))).sum =
      (s b : G) + (l.map (fun x ↦ (s x : G))).sum := by
  induction l generalizing b with
  | nil => simp [addOne]
  | cons a l ih =>
    simp only [addOne, List.map_cons, List.sum_cons, ih]
    have h4 := s.coe_map_mvAdd_add_coe_map_mvMul a b
    calc (s (MVAlgebra.mvAdd a b) : G) + ((s (MVAlgebra.mvMul a b) : G) + (l.map _).sum)
        = ((s (MVAlgebra.mvAdd a b) : G) + (s (MVAlgebra.mvMul a b) : G)) + (l.map _).sum := by
          abel
      _ = ((s a : G) + (s b : G)) + (l.map _).sum := by rw [h4]
      _ = (s b : G) + ((s a : G) + (l.map _).sum) := by abel

private lemma groupState_sum_carrySum {A G : Type*} [MVAlgebra A] [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)] (s : GroupState A G u) (l : List A) :
    ((carrySum l).map (fun x ↦ (s x : G))).sum =
      (l.map (fun x ↦ (s x : G))).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [carrySum, groupState_sum_addOne, ih]

/-- **Mundici sum-inequality transfer**: if `∑ a ∈ xs, a(x) ≤ ∑ b ∈ ys, b(x)` pointwise on
`[0, 1]^n`, then `∑ a ∈ xs, s(a) ≤ ∑ b ∈ ys, s(b)` for every `G`-valued state `s`. -/
theorem groupState_sum_le_of_evalCube_sum_le {n : ℕ} {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)]
    (s : GroupState (MVAlgebra.FreeMVAlgebra (Fin n)) G u)
    (xs ys : List (MVAlgebra.FreeMVAlgebra (Fin n)))
    (hle : ∀ x : Fin n → unitInterval,
      (xs.map (fun a ↦ ((MVAlgebra.FreeMVAlgebra.evalCube a x : unitInterval) : ℝ))).sum ≤
        (ys.map (fun b ↦ ((MVAlgebra.FreeMVAlgebra.evalCube b x : unitInterval) : ℝ))).sum) :
    (xs.map (fun a ↦ (s a : G))).sum ≤ (ys.map (fun b ↦ (s b : G))).sum := by
  let cx := carrySum xs
  let cy := carrySum ys
  let m := max cx.length cy.length
  let px := cx ++ List.replicate (m - cx.length) MVAlgebra.mvZero
  let py := cy ++ List.replicate (m - cy.length) MVAlgebra.mvZero
  have hpx_len : px.length = m := by
    simp only [px, List.length_append, List.length_replicate]; omega
  have hpy_len : py.length = m := by
    simp only [py, List.length_append, List.length_replicate]; omega
  have hpw (i : ℕ) :
      MVAlgebra.mvLe (px.getD i MVAlgebra.mvZero) (py.getD i MVAlgebra.mvZero) := by
    rw [MVAlgebra.FreeMVAlgebra.mvLe_iff_evalCube_le]
    intro x
    let ev := MVAlgebra.FreeMVAlgebra.lift x
    have hev_px :
        px.map ev = carrySum (xs.map ev) ++ List.replicate (m - cx.length) MVAlgebra.mvZero := by
      simp only [px, List.map_append, List.map_replicate, ev.map_mvZero, map_carrySum, cx]
    have hev_py :
        py.map ev = carrySum (ys.map ev) ++ List.replicate (m - cy.length) MVAlgebra.mvZero := by
      simp only [py, List.map_append, List.map_replicate, ev.map_mvZero, map_carrySum, cy]
    have hle_sum :
        ((px.map ev).map (fun r : unitInterval ↦ (r : ℝ))).sum ≤
          ((py.map ev).map (fun r : unitInterval ↦ (r : ℝ))).sum := by
      rw [hev_px, hev_py]
      have hzero (k : ℕ) :
          ((List.replicate k (MVAlgebra.mvZero : unitInterval)).map
            (fun r : unitInterval ↦ (r : ℝ))).sum = 0 := by
        simp [List.map_replicate, List.sum_replicate]
      simp only [List.map_append, List.sum_append, hzero, add_zero, sum_unitInterval_carrySum,
        List.map_map]
      simpa only [Function.comp_def, MVAlgebra.FreeMVAlgebra.evalCube_def,
        MVAlgebra.FreeMVAlgebra.eval_def, ev] using hle x
    have hgood_x : GoodList (px.map ev) := by
      rw [hev_px]; exact goodList_append_replicate_zero _ _ (goodList_carrySum _)
    have hgood_y : GoodList (py.map ev) := by
      rw [hev_py]; exact goodList_append_replicate_zero _ _ (goodList_carrySum _)
    have hpt := goodList_pointwise_le (px.map ev) (py.map ev)
      (by simp [hpx_len, hpy_len]) hgood_x hgood_y hle_sum i
    have hget (l : List (MVAlgebra.FreeMVAlgebra (Fin n))) :
        (l.map ev).getD i MVAlgebra.mvZero =
          MVAlgebra.FreeMVAlgebra.evalCube (l.getD i MVAlgebra.mvZero) x := by
      by_cases hi : i < l.length
      · rw [list_getD_eq_getElem (l.map ev) _ i (by simp [hi]),
          list_getD_eq_getElem l _ i hi, List.getElem_map]
        rfl
      · rw [list_getD_eq_default (l.map ev) _ i (by simp; omega),
          list_getD_eq_default l _ i (by omega), MVAlgebra.FreeMVAlgebra.evalCube_mvZero]
    simpa only [hget px, hget py] using hpt
  have hsum_step (l : List (MVAlgebra.FreeMVAlgebra (Fin n))) :
      (l.map (fun a ↦ (s a : G))).sum =
        ∑ i : Fin l.length, (s (l.getD i.1 MVAlgebra.mvZero) : G) := by
    induction l with
    | nil => simp
    | cons a l ihl =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
      simp [ihl]
  have hpx_s : (xs.map (fun a ↦ (s a : G))).sum =
      ∑ i : Fin m, (s (px.getD i.1 MVAlgebra.mvZero) : G) := by
    have hz : ((List.replicate (m - cx.length) (MVAlgebra.mvZero :
        MVAlgebra.FreeMVAlgebra (Fin n))).map (fun a ↦ (s a : G))).sum = 0 := by
      simp [List.map_replicate, List.sum_replicate]
    have hadd : (px.map (fun a ↦ (s a : G))).sum = (xs.map (fun a ↦ (s a : G))).sum := by
      dsimp only [px]
      rw [List.map_append, List.sum_append, hz, add_zero, groupState_sum_carrySum]
    rw [← hadd, hsum_step px]
    exact Fin.sum_congr' (fun j : Fin m ↦ (s (px.getD j.1 MVAlgebra.mvZero) : G)) hpx_len
  have hpy_s : (ys.map (fun b ↦ (s b : G))).sum =
      ∑ i : Fin m, (s (py.getD i.1 MVAlgebra.mvZero) : G) := by
    have hz : ((List.replicate (m - cy.length) (MVAlgebra.mvZero :
        MVAlgebra.FreeMVAlgebra (Fin n))).map (fun b ↦ (s b : G))).sum = 0 := by
      simp [List.map_replicate, List.sum_replicate]
    have hadd : (py.map (fun b ↦ (s b : G))).sum = (ys.map (fun b ↦ (s b : G))).sum := by
      dsimp only [py]
      rw [List.map_append, List.sum_append, hz, add_zero, groupState_sum_carrySum]
    rw [← hadd, hsum_step py]
    exact Fin.sum_congr' (fun j : Fin m ↦ (s (py.getD j.1 MVAlgebra.mvZero) : G)) hpy_len
  rw [hpx_s, hpy_s]
  exact Finset.sum_le_sum fun i _ ↦ Subtype.mk_le_mk.mp (s.map_mono (hpw i.1))

end GoodSequences

/-! ### Part 2: Rational Polytope Realization of Tuples of Events -/

section ImagePolytope

/-- Evaluation map `x ↦ (f_0(x), ..., f_{t-1}(x)) ∈ [0, 1]^t` for a finite tuple in `Free(n)`. -/
def tupleEvalCube {n t : ℕ} (f : Fin t → MVAlgebra.FreeMVAlgebra (Fin n))
    (x : Fin n → unitInterval) : Fin t → ℝ :=
  fun j ↦ ((MVAlgebra.FreeMVAlgebra.evalCube (f j) x : unitInterval) : ℝ)

/-- Coherent convex polytope `co { (f_0(x), ..., f_{t-1}(x)) | x ∈ [0, 1]^n } ⊆ [0, 1]^t`. -/
def imagePolytope {n t : ℕ} (f : Fin t → MVAlgebra.FreeMVAlgebra (Fin n)) : Set (Fin t → ℝ) :=
  convexHull ℝ (Set.range (tupleEvalCube f))

private lemma tupleEvalCube_mem_unitCube {n t : ℕ}
    (f : Fin t → MVAlgebra.FreeMVAlgebra (Fin n)) (x : Fin n → unitInterval) :
    tupleEvalCube f x ∈ McNaughton.unitCube t := fun j ↦
  (MVAlgebra.FreeMVAlgebra.evalCube (f j) x).2

private lemma imagePolytope_subset_unitCube {n t : ℕ}
    (f : Fin t → MVAlgebra.FreeMVAlgebra (Fin n)) :
    imagePolytope f ⊆ McNaughton.unitCube t :=
  convexHull_min (Set.range_subset_iff.mpr (tupleEvalCube_mem_unitCube f))
    (McNaughton.convex_unitCube t)

/-- `imagePolytope f` is a rational polytope in `[0, 1]^t`. -/
theorem isRationalPolytope_imagePolytope {n t : ℕ}
    (f : Fin t → MVAlgebra.FreeMVAlgebra (Fin n)) :
    McNaughton.IsRationalPolytope t (imagePolytope f) := by
  classical
  have hmc : ∀ j : Fin t, ∃ (τ : (Fin n → ℝ) → ℝ) (H : Finset (McNaughton.IntAffineForm n)),
      McNaughton.IsMcNaughtonWithConstituents H τ ∧
        ∀ x : Fin n → unitInterval,
          ((MVAlgebra.FreeMVAlgebra.evalCube (f j) x : unitInterval) : ℝ) =
            τ (fun i ↦ (x i : ℝ)) := fun j ↦ by
    obtain ⟨τ, ⟨H, hτ⟩, hfeq⟩ := (MVAlgebra.FreeMVAlgebra.toMcNaughtonFun n (f j)).isMcNaughton'
    exact ⟨τ, H, hτ, fun x ↦ by
      rw [← MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply,
        ← McNaughton.McNaughtonFun.toFun_eq_coe, hfeq x]⟩
  choose τ H hτ hτeq using hmc
  choose cells hcells_cov hcells_lin using
    fun j : Fin t ↦ (hτ j).exists_polyhedral_cover
  let ι := Σ j : Fin t, {S : Finset (McNaughton.IntAffineForm n) // S ∈ cells j}
  have : Finite ι := by infer_instance
  let S_map : ι → Finset (McNaughton.IntAffineForm n) := fun p ↦ p.2.1
  obtain ⟨K, hK_fin, hK_space, hK_rat, _, hK_compat⟩ :=
    McNaughton.exists_rat_subdivision_of_polyhedra S_map
  let Φ : (Fin n → ℝ) → (Fin t → ℝ) := fun y j ↦ τ j y
  have hΦ_range : Set.range (tupleEvalCube f) = Φ '' McNaughton.unitCube n := by
    ext z; simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨fun i ↦ (x i : ℝ), fun i ↦ (x i).2, funext fun j ↦ (hτeq j x).symm⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun i ↦ ⟨y i, (hy i).1, (hy i).2⟩, funext fun j ↦ hτeq j _⟩
  let Vpts : Finset (Fin n → ℝ) := hK_fin.toFinset.biUnion id
  have hVpts_sub : (Vpts : Set (Fin n → ℝ)) ⊆ McNaughton.unitCube n := fun v hv ↦ by
    rw [Finset.mem_coe, Finset.mem_biUnion] at hv
    obtain ⟨s, hs, hvs⟩ := hv
    have hs' := hK_fin.mem_toFinset.mp hs
    exact hK_space ▸ K.convexHull_subset_space hs' (subset_convexHull ℝ _ hvs)
  have hVpts_rat : ∀ v ∈ Vpts, v ∈ Set.range (McNaughton.ratToRealVec (n := n)) := fun v hv ↦ by
    rw [Finset.mem_biUnion] at hv
    obtain ⟨s, hs, hvs⟩ := hv
    exact hK_rat (K.down_closed (hK_fin.mem_toFinset.mp hs)
      (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty v))
  have hΦ_simplex : ∀ s ∈ K.faces,
      Φ '' convexHull ℝ (s : Set (Fin n → ℝ)) ⊆
        convexHull ℝ (Φ '' (Vpts : Set (Fin n → ℝ))) := by
    rintro s hs y ⟨z, hz, rfl⟩
    obtain ⟨c, hc_int⟩ :=
      (convexHull_nonempty_iff.mpr
        (Finset.coe_nonempty.mpr (K.nonempty_of_mem_faces hs))).intrinsicInterior
        (convex_convexHull ℝ _)
    have hc_cube : c ∈ McNaughton.unitCube n :=
      hK_space ▸ K.convexHull_subset_space hs (intrinsicInterior_subset hc_int)
    have hcell : ∀ j : Fin t, ∃ h : McNaughton.IntAffineForm n,
        ∀ w ∈ convexHull ℝ (s : Set (Fin n → ℝ)), τ j w = h.evalReal w := fun j ↦ by
      have hc_cov : c ∈ ⋃ S ∈ cells j, McNaughton.PolyhedronOfForms S :=
        (hcells_cov j).symm ▸ hc_cube
      obtain ⟨S, hS, hcS⟩ := Set.mem_iUnion₂.mp hc_cov
      have hsub := hK_compat s hs ⟨j, S, hS⟩ ⟨c, hc_int, hcS⟩
      obtain ⟨h, _, hh_lin⟩ := hcells_lin j S hS
      exact ⟨h, fun w hw ↦ hh_lin w (hsub hw)⟩
    choose h_s hh_s using hcell
    obtain ⟨w, hw0, hw1, hws⟩ := Finset.mem_convexHull'.mp hz
    have hΦ_eq : Φ z = ∑ v ∈ s, w v • Φ v := by
      ext j
      rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul, Φ]
      rw [hh_s j z hz, ← hws, McNaughton.IntAffineForm.evalReal_def]
      have hsum_vec (i : Fin n) : (∑ v ∈ s, w v • v) i = ∑ v ∈ s, w v * v i := by
        simp [Finset.sum_apply]
      simp_rw [hsum_vec]
      have hlin : (h_s j).const + ∑ i : Fin n, ((h_s j).coeffs i : ℝ) * ∑ v ∈ s, w v * v i =
          ∑ v ∈ s, w v * ((h_s j).const + ∑ i : Fin n, ((h_s j).coeffs i : ℝ) * v i) := by
        calc ((h_s j).const : ℝ) + ∑ i, ((h_s j).coeffs i : ℝ) * ∑ v ∈ s, w v * v i
            = (∑ v ∈ s, w v) * (h_s j).const +
                ∑ i, ∑ v ∈ s, w v * (((h_s j).coeffs i : ℝ) * v i) := by
              rw [hw1, one_mul]
              congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
          _ = ∑ v ∈ s, w v * (h_s j).const +
                ∑ v ∈ s, ∑ i, w v * (((h_s j).coeffs i : ℝ) * v i) := by
              rw [Finset.sum_mul, Finset.sum_comm]
          _ = ∑ v ∈ s, (w v * (h_s j).const +
                w v * ∑ i, ((h_s j).coeffs i : ℝ) * v i) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ ↦ by rw [Finset.mul_sum]
          _ = ∑ v ∈ s, w v * ((h_s j).const + ∑ i, ((h_s j).coeffs i : ℝ) * v i) := by
              refine Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hlin]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [← McNaughton.IntAffineForm.evalReal_def, hh_s j v (subset_convexHull ℝ _ hv)]
    rw [hΦ_eq]
    exact (convex_convexHull ℝ _).sum_mem hw0 hw1 fun v hv ↦
      subset_convexHull ℝ _ ⟨v, Finset.mem_biUnion.mpr ⟨s, hK_fin.mem_toFinset.mpr hs, hv⟩, rfl⟩
  have himg_eq : imagePolytope f = convexHull ℝ (Φ '' (Vpts : Set (Fin n → ℝ))) := by
    refine Set.Subset.antisymm ?_ ?_
    · refine convexHull_min ?_ (convex_convexHull ℝ _)
      rw [hΦ_range, ← hK_space]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨s, hs, hzs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hz
      exact hΦ_simplex s hs ⟨z, hzs, rfl⟩
    · refine convexHull_min (Set.image_subset_iff.mpr fun v hv ↦ ?_) (convex_convexHull ℝ _)
      exact subset_convexHull ℝ _ (hΦ_range ▸ ⟨v, hVpts_sub hv, rfl⟩)
  have hV_rat : ∀ v : Vpts, ∃ qv : Fin t → ℚ, Φ v.1 = McNaughton.ratCubePoint qv := fun ⟨v, hv⟩ ↦ by
    obtain ⟨qr, hqr⟩ := hVpts_rat v hv
    have hv_cube : v ∈ McNaughton.unitCube n := hVpts_sub hv
    have hq_j : ∀ j : Fin t, ∃ q : ℚ, τ j v = (q : ℝ) := fun j ↦ by
      obtain ⟨h, _, hvh⟩ := (hτ j).2.2 v hv_cube
      refine ⟨(McNaughton.RatAffineForm.ofInt h).evalRat qr, ?_⟩
      rw [hvh, ← McNaughton.RatAffineForm.ofInt_evalReal, ← hqr, McNaughton.evalReal_ratToRealVec]
    choose qv hqv using hq_j
    exact ⟨qv, funext hqv⟩
  choose qVec hqVec using hV_rat
  refine ⟨imagePolytope_subset_unitCube f, Vpts.attach.image qVec, ?_⟩
  rw [himg_eq, Finset.coe_image, Set.image_image]
  congr 1
  ext y; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨v, hv, hvy⟩ ↦ ⟨v, hv, (hqVec ⟨v, hv⟩).symm ▸ hvy⟩,
    fun ⟨v, hv, hvy⟩ ↦ ⟨v, hv, (hqVec ⟨v, hv⟩) ▸ hvy⟩⟩

private def posNat (z : ℤ) : ℕ := if 0 < z then z.natAbs else 0
private def negNat (z : ℤ) : ℕ := if z < 0 then z.natAbs else 0

private lemma coe_posNat_sub_negNat (z : ℤ) : (posNat z : ℤ) - (negNat z : ℤ) = z := by
  dsimp only [posNat, negNat]; split_ifs <;> omega

private lemma sum_replicate_map {α G : Type*} [AddCommMonoid G] (m : ℕ) (a : α) (φ : α → G) :
    ((List.replicate m a).map φ).sum = m • φ a := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, List.map_cons, List.sum_cons, ih, succ_nsmul']

private lemma sum_map_finRange {M : Type*} [AddCommMonoid M] :
    ∀ (t : ℕ) (ψ : Fin t → M), ((List.finRange t).map ψ).sum = ∑ j : Fin t, ψ j
  | 0, _ => rfl
  | t + 1, ψ => by
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (ψ 0 + ·) (sum_map_finRange t (fun j ↦ ψ j.succ))

private lemma sum_flatMap_replicate {n t : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin t → MVAlgebra.FreeMVAlgebra (Fin n)) (k : Fin t → ℕ)
    (g : MVAlgebra.FreeMVAlgebra (Fin n) → M) :
    (((List.finRange t).flatMap fun j ↦ List.replicate (k j) (f j)).map g).sum =
      ∑ j : Fin t, k j • g (f j) := by
  rw [List.map_flatMap]
  have haux : ∀ l : List (Fin t),
      (l.flatMap fun j ↦ (List.replicate (k j) (f j)).map g).sum =
        (l.map fun j ↦ k j • g (f j)).sum := fun l ↦ by
    induction l with
    | nil => simp
    | cons j l ihl =>
      rw [List.flatMap_cons, List.sum_append, sum_replicate_map, ihl, List.map_cons,
        List.sum_cons]
  rw [haux, sum_map_finRange]

/-- Any `GroupState` of `Free(n)` satisfies every integer linear inequality satisfied on
`imagePolytope f`. -/
theorem groupState_evalGroup_polytope_le {n t : ℕ} {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)]
    (s : GroupState (MVAlgebra.FreeMVAlgebra (Fin n)) G u)
    (f : Fin t → MVAlgebra.FreeMVAlgebra (Fin n)) (h : McNaughton.IntAffineForm t)
    (hh : ∀ y ∈ imagePolytope f, h.evalReal y ≤ 0) :
    h.evalGroup u (fun j ↦ (s (f j) : G)) ≤ 0 := by
  let lhs := List.replicate (posNat h.const) MVAlgebra.mvOne ++
    (List.finRange t).flatMap fun j ↦ List.replicate (posNat (h.coeffs j)) (f j)
  let rhs := List.replicate (negNat h.const) MVAlgebra.mvOne ++
    (List.finRange t).flatMap fun j ↦ List.replicate (negNat (h.coeffs j)) (f j)
  have hr_le (x : Fin n → unitInterval) :
      (lhs.map (fun a ↦ ((MVAlgebra.FreeMVAlgebra.evalCube a x : unitInterval) : ℝ))).sum ≤
        (rhs.map (fun b ↦ ((MVAlgebra.FreeMVAlgebra.evalCube b x : unitInterval) : ℝ))).sum := by
    have hx := hh (tupleEvalCube f x) (subset_convexHull ℝ _ ⟨x, rfl⟩)
    rw [McNaughton.IntAffineForm.evalReal_def] at hx
    let φ : MVAlgebra.FreeMVAlgebra (Fin n) → ℝ := fun a ↦
      ((MVAlgebra.FreeMVAlgebra.evalCube a x : unitInterval) : ℝ)
    have hlhs : (lhs.map φ).sum =
        (posNat h.const : ℝ) + ∑ j : Fin t, (posNat (h.coeffs j) : ℝ) * φ (f j) := by
      dsimp only [lhs]
      rw [List.map_append, List.sum_append, sum_replicate_map, sum_flatMap_replicate]
      simp only [φ, MVAlgebra.FreeMVAlgebra.evalCube_mvOne, coe_mvOne_icc, nsmul_eq_mul, mul_one]
    have hrhs : (rhs.map φ).sum =
        (negNat h.const : ℝ) + ∑ j : Fin t, (negNat (h.coeffs j) : ℝ) * φ (f j) := by
      dsimp only [rhs]
      rw [List.map_append, List.sum_append, sum_replicate_map, sum_flatMap_replicate]
      simp only [φ, MVAlgebra.FreeMVAlgebra.evalCube_mvOne, coe_mvOne_icc, nsmul_eq_mul, mul_one]
    change (lhs.map φ).sum ≤ (rhs.map φ).sum
    rw [hlhs, hrhs]
    have hc : (posNat h.const : ℝ) - (negNat h.const : ℝ) = (h.const : ℝ) := by
      exact_mod_cast coe_posNat_sub_negNat h.const
    have hj (j : Fin t) : (posNat (h.coeffs j) : ℝ) - (negNat (h.coeffs j) : ℝ) =
        (h.coeffs j : ℝ) := by exact_mod_cast coe_posNat_sub_negNat (h.coeffs j)
    have hsub : ((posNat h.const : ℝ) + ∑ j : Fin t, (posNat (h.coeffs j) : ℝ) * φ (f j)) -
        ((negNat h.const : ℝ) + ∑ j : Fin t, (negNat (h.coeffs j) : ℝ) * φ (f j)) ≤ 0 := by
      calc ((posNat h.const : ℝ) + ∑ j, (posNat (h.coeffs j) : ℝ) * φ (f j)) -
              ((negNat h.const : ℝ) + ∑ j, (negNat (h.coeffs j) : ℝ) * φ (f j))
          = ((posNat h.const : ℝ) - negNat h.const) +
              (∑ j, (posNat (h.coeffs j) : ℝ) * φ (f j) -
                ∑ j, (negNat (h.coeffs j) : ℝ) * φ (f j)) := by ring
        _ = (h.const : ℝ) + ∑ j, ((posNat (h.coeffs j) : ℝ) - negNat (h.coeffs j)) * φ (f j) := by
              rw [hc, ← Finset.sum_sub_distrib]
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (h.const : ℝ) + ∑ j, (h.coeffs j : ℝ) * φ (f j) := by
              congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hj j]
        _ ≤ 0 := hx
    exact sub_nonpos.mp hsub
  have hg := groupState_sum_le_of_evalCube_sum_le s lhs rhs hr_le
  have hlhs_g : (lhs.map (fun a ↦ (s a : G))).sum =
      posNat h.const • u + ∑ j : Fin t, posNat (h.coeffs j) • (s (f j) : G) := by
    dsimp only [lhs]
    rw [List.map_append, List.sum_append, sum_replicate_map, sum_flatMap_replicate, s.coe_map_mvOne]
  have hrhs_g : (rhs.map (fun b ↦ (s b : G))).sum =
      negNat h.const • u + ∑ j : Fin t, negNat (h.coeffs j) • (s (f j) : G) := by
    dsimp only [rhs]
    rw [List.map_append, List.sum_append, sum_replicate_map, sum_flatMap_replicate, s.coe_map_mvOne]
  rw [hlhs_g, hrhs_g] at hg
  have heval_eq : h.evalGroup u (fun j ↦ (s (f j) : G)) =
      (posNat h.const • u + ∑ j : Fin t, posNat (h.coeffs j) • (s (f j) : G)) -
      (negNat h.const • u + ∑ j : Fin t, negNat (h.coeffs j) • (s (f j) : G)) := by
    rw [McNaughton.IntAffineForm.evalGroup_def]
    have hc : h.const • u = (posNat h.const : ℤ) • u - (negNat h.const : ℤ) • u := by
      conv_lhs => rw [← coe_posNat_sub_negNat h.const, sub_zsmul]
      rw [← sub_eq_add_neg]
    have hj (j : Fin t) : h.coeffs j • (s (f j) : G) =
        (posNat (h.coeffs j) : ℤ) • (s (f j) : G) - (negNat (h.coeffs j) : ℤ) • (s (f j) : G) := by
      conv_lhs => rw [← coe_posNat_sub_negNat (h.coeffs j), sub_zsmul]
      rw [← sub_eq_add_neg]
    simp_rw [hc, hj, Finset.sum_sub_distrib, natCast_zsmul]; abel
  rw [heval_eq]
  exact sub_nonpos.mpr hg

end ImagePolytope

end Papers.arxiv_2303_06963
