module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danai Deligeorgaki, Daniel McGinnis, Andrés
   R. Vindas-Meléndez, "Ehrhart Bounds for Panhandle and Paving Matroids through Enumeration of
   Chain Forests", arXiv:2311.01640, https://arxiv.org/abs/2311.01640, DOI:
   https://doi.org/10.1137/25m1738103. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2311_01640.ValuedForests

import Mathlib.Data.Finset.Sort

/-!
# The Processing Algorithm on Valued Distinguished Chain Forests

Formalization of the value-to-weight processing algorithm on valued $A$-distinguished ordered
chain forests, the induced map $\phi$ and its explicit reverse iteration $\phi^{-1}$, worked
examples, and the step-by-step invariants (Lemmas 3.4, 3.5, and 3.6) from Section 3 of Danai
Deligeorgaki, Daniel McGinnis, and Andrés R. Vindas-Meléndez, *"Ehrhart Bounds for Panhandle and
Paving Matroids through Enumeration of Chain Forests"* (`arXiv:2311.01640v2`), proved under
standard Lean axioms.

## Main declarations

- **Algorithm, $\phi$, and $\phi^{-1}$**: `ltL`, `ltL_iff`, `instDecidableLtL`,
  `cyclicShiftFwd`, `cyclicShiftBwd`, `isActiveBlock`, `algActiveIdx`, `algStep`, `algIter`,
  `algRun`, `initOrderList`, `algInitState`, `phiMap`, `revWeightSum`, `sortedForestElems`,
  `algRevState`, `algRevStep`, `algRevIter`, `algRevRun`, `phiInvMap`, `IsValidAlgState`.
- **Block-length preservation and termination**: `algStep_map_length`, `algIter_map_length`,
  `algRun_map_length`, `phiMap_map_length`, `gamma_phiMap`, `hasLeaderAtPos_phiMap_iff`,
  `algStep_algRun`, `algRun_algStep`.
- **Invariants and monotonicity**: `algIter_leaders_ltL_and_min`, `algIter_processed_lt_next`,
  `algIter_orderList_eq`, `algIter_elements_processed`, `revWeightSum_strictMono`.
- **Worked examples**: `example_alg_empty`, `example_alg_68`, `example_reverse_iteration`.

## Source correspondence

Anchored to `SecondArxivSubmission.tex` (`arXiv:2311.01640v2`):

- Lines 908–938 (`\label{alg}`, map $\phi$; step (3) moves $a$ to the end of $L$ as
  `L.erase a ++ [a]`, matching Examples 3.2 and 3.3): `ltL`, `cyclicShiftFwd`, `isActiveBlock`,
  `algActiveIdx`, `algStep`, `algIter`, `algRun`, `initOrderList`, `algInitState`, `phiMap`.
- Lines 942–980 and 1094–1119 (Examples 3.2, 3.3 `\label{ex:68}`, and 3.8):
  `example_alg_empty`, `example_alg_68`, `example_reverse_iteration`.
- Lines 988–1072 (Lemmas 3.4 `\label{lem:BlockOrder}`, 3.5 `\label{lem:processedOrdering}`,
  3.6 `\label{lem:ElementsProcessed}`, and reverse-iteration definitions):
  `algIter_leaders_ltL_and_min`, `algIter_processed_lt_next`, `algIter_orderList_eq`,
  `algIter_elements_processed`, `revWeightSum`, `revWeightSum_strictMono`, `sortedForestElems`,
  `algRevState`, `algRevStep`, `algRevIter`, `algRevRun`, `phiInvMap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_01640

/-! ### Ordering `<_L`, cyclic shifts, and forward/reverse processing algorithms -/

/-- Strict ordering `<_L` induced by an ordering list `L`: `x` strictly precedes `y` in `L`. -/
def ltL (L : List ℕ) (x y : ℕ) : Prop := L.idxOf x < L.idxOf y

@[simp, grind =]
theorem ltL_iff (L : List ℕ) (x y : ℕ) : ltL L x y ↔ L.idxOf x < L.idxOf y := by rfl

instance instDecidableLtL (L : List ℕ) (x y : ℕ) : Decidable (ltL L x y) :=
  decidable_of_iff _ (ltL_iff L x y).symm

/-- Forward cyclic shift along `U`: maps `U[t]` to `U[(t + 1) % U.length]` and fixes `x ∉ U`. -/
def cyclicShiftFwd (U : List ℕ) (x : ℕ) : ℕ :=
  if x ∈ U then U.getD ((U.idxOf x + 1) % U.length) x else x

/-- Backward cyclic shift along `U`: maps `U[t]` to `U[(t + U.length - 1) % U.length]` and fixes
`x ∉ U`. -/
def cyclicShiftBwd (U : List ℕ) (x : ℕ) : ℕ :=
  if x ∈ U then U.getD ((U.idxOf x + U.length - 1) % U.length) x else x

/-- Boolean test for whether block `B` with value `β` contains an element outside `P` and `0 < β`.
-/
def isActiveBlock (P : Finset ℕ) (B : List ℕ) (β : ℕ) : Bool :=
  B.any (fun x ↦ decide (x ∉ P)) && decide (0 < β)

/-- Index of the leftmost active block in `(F₁, v₁)` with respect to `P`, or `none`. -/
def algActiveIdx (F₁ : List (List ℕ)) (v₁ : List ℕ) (P : Finset ℕ) : Option ℕ :=
  (List.range F₁.length).find? fun idx ↦ isActiveBlock P (F₁.getD idx []) (v₁.getD idx 0)

/-- One iterative step of the value-to-weight processing algorithm on state `(F₁, v₁, P, L)`. -/
def algStep (st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ) :
    List (List ℕ) × List ℕ × Finset ℕ × List ℕ :=
  match algActiveIdx st.1 st.2.1 st.2.2.1 with
  | none => st
  | some idx =>
      let a := leader (st.1.getD idx [])
      let U := st.2.2.2.filter fun x ↦ decide (x ∈ (st.1.drop idx).flatten)
      (st.1.take idx ++ (st.1.drop idx).map (List.map (cyclicShiftFwd U)),
        st.2.1.set idx (st.2.1.getD idx 0 - 1),
        insert a st.2.2.1, st.2.2.2.erase a ++ [a])

/-- `n`-step iteration of `algStep` from initial state `st`. -/
def algIter : ℕ → (List (List ℕ) × List ℕ × Finset ℕ × List ℕ) →
    (List (List ℕ) × List ℕ × Finset ℕ × List ℕ)
  | 0, st => st
  | n + 1, st => algStep (algIter n st)

@[simp] theorem algIter_zero (st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ) :
    algIter 0 st = st := by rfl

@[simp] theorem algIter_succ (n : ℕ) (st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ) :
    algIter (n + 1) st = algStep (algIter n st) := by rfl

/-- Full execution of the processing algorithm to termination (`st.2.1.sum` steps). -/
def algRun (st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ) :
    List (List ℕ) × List ℕ × Finset ℕ × List ℕ :=
  algIter st.2.1.sum st

/-- Naturally ordered list of elements in `[s] \ A`. -/
def initOrderList (s : ℕ) (A : Finset ℕ) : List ℕ :=
  (List.range' 1 s).filter fun x ↦ decide (x ∉ A)

/-- Initial state `(F₁, v₁, ∅, L₀)` extracted from `(F, v, A)` on `[s]`. -/
def algInitState (s : ℕ) (x : List (List ℕ) × List ℕ × Finset ℕ) :
    List (List ℕ) × List ℕ × Finset ℕ × List ℕ :=
  let F₁ := nonDistPart x.1 x.2.2
  (F₁, x.2.1.take F₁.length, ∅, initOrderList s x.2.2)

/-- The map $\phi$ on valued $A$-distinguished ordered chain forests of `[s]`: runs `algRun` on
the non-distinguished prefix `(F₁, v₁)` and reattaches the distinguished suffix `(F₂, v₂)`. -/
def phiMap (s : ℕ) (x : List (List ℕ) × List ℕ × Finset ℕ) :
    List (List ℕ) × List ℕ × Finset ℕ :=
  let r := (nonDistPart x.1 x.2.2).length
  let res := algRun (algInitState s x)
  (res.1 ++ distPart x.1 x.2.2, res.2.1 ++ x.2.1.drop r, x.2.2)

theorem phiMap_def (s : ℕ) (x : List (List ℕ) × List ℕ × Finset ℕ) :
    phiMap s x =
      let r := (nonDistPart x.1 x.2.2).length
      let res := algRun (algInitState s x)
      (res.1 ++ distPart x.1 x.2.2, res.2.1 ++ x.2.1.drop r, x.2.2) := by rfl

@[simp] theorem phiMap_snd_snd (s : ℕ) (x : List (List ℕ) × List ℕ × Finset ℕ) :
    (phiMap s x).2.2 = x.2.2 := by rfl

/-- Candidate non-distinguished weight when the last `j` blocks of `F₁` are all-processed. -/
def revWeightSum (F₁ : List (List ℕ)) (v₁ : List ℕ) (j : ℕ) : ℕ :=
  forestWeight (F₁.take (F₁.length - j)) +
    ((F₁.drop (F₁.length - j)).map List.length).sum + v₁.sum

/-- Sorted duplicate-free list of positive elements occurring in `F₁`. -/
def sortedForestElems (F₁ : List (List ℕ)) : List ℕ :=
  (List.range' 1 (F₁.flatten.foldr max 0)).filter fun x ↦ decide (x ∈ F₁.flatten)

/-- Reconstructed processed set `P` and ordering list `L` from `(F₁, v₁)` at weight `q₁`. -/
def algRevState (q₁ : ℕ) (F₁ : List (List ℕ)) (v₁ : List ℕ) : Finset ℕ × List ℕ :=
  let r := F₁.length
  let j := ((List.range (r + 1)).find? fun j ↦ decide (revWeightSum F₁ v₁ j = q₁)).getD 0
  let rawP := F₁.flatMap (fun B ↦ B.filter fun x ↦ decide (x < leader B)) ++
      (F₁.drop (r - j)).flatten
  let P := rawP.foldr insert (∅ : Finset ℕ)
  let base := sortedForestElems F₁
  (P, base.filter (fun x ↦ decide (x ∉ P)) ++ base.filter (fun x ↦ decide (x ∈ P)))

/-- One reverse step recovering the preceding `(F₁, v₁)` pair at target weight `q₁`. -/
def algRevStep (q₁ : ℕ) (fv : List (List ℕ) × List ℕ) : List (List ℕ) × List ℕ :=
  let PL := algRevState q₁ fv.1 fv.2
  match ((sortedForestElems fv.1).filter fun x ↦ decide (x ∈ PL.1)).getLast? with
  | none => fv
  | some p =>
      match (List.range fv.1.length).find? fun u ↦
          decide ((p < leader (fv.1.getD u []) ∧ leader (fv.1.getD u []) ∉ PL.1) ∨
            (leader (fv.1.getD u []) ≤ p ∧ leader (fv.1.getD u []) ∈ PL.1)) with
      | none => fv
      | some v =>
          let U := PL.2.filter fun x ↦ decide (x ∈ (fv.1.drop v).flatten)
          (fv.1.take v ++ (fv.1.drop v).map (List.map (cyclicShiftBwd U)),
            fv.2.set v (fv.2.getD v 0 + 1))

/-- `n`-step iteration of `algRevStep q₁`. -/
def algRevIter (q₁ : ℕ) : ℕ → (List (List ℕ) × List ℕ) → (List (List ℕ) × List ℕ)
  | 0, fv => fv
  | n + 1, fv => algRevStep q₁ (algRevIter q₁ n fv)

@[simp] theorem algRevIter_zero (q₁ : ℕ) (fv : List (List ℕ) × List ℕ) :
    algRevIter q₁ 0 fv = fv := by rfl

@[simp] theorem algRevIter_succ (q₁ n : ℕ) (fv : List (List ℕ) × List ℕ) :
    algRevIter q₁ (n + 1) fv = algRevStep q₁ (algRevIter q₁ n fv) := by rfl

/-- Full reverse execution recovering the initial non-distinguished pair `(F₁, v₁)` at weight
`q₁`. -/
def algRevRun (q₁ : ℕ) (fv : List (List ℕ) × List ℕ) : List (List ℕ) × List ℕ :=
  algRevIter q₁ (q₁ - fv.2.sum) fv

/-- Explicit inverse map $\phi^{-1}$ at total weight `q`. -/
def phiInvMap (q : ℕ) (x : List (List ℕ) × List ℕ × Finset ℕ) :
    List (List ℕ) × List ℕ × Finset ℕ :=
  let F₁ := nonDistPart x.1 x.2.2
  let r := F₁.length
  let F₂ := distPart x.1 x.2.2
  let v₂ := x.2.1.drop r
  let gw := algRevRun (q - x.2.2.card - v₂.sum) (F₁, x.2.1.take r)
  (gw.1 ++ F₂, gw.2 ++ v₂, x.2.2)

theorem phiInvMap_def (q : ℕ) (x : List (List ℕ) × List ℕ × Finset ℕ) :
    phiInvMap q x =
      let F₁ := nonDistPart x.1 x.2.2
      let r := F₁.length
      let F₂ := distPart x.1 x.2.2
      let v₂ := x.2.1.drop r
      let gw := algRevRun (q - x.2.2.card - v₂.sum) (F₁, x.2.1.take r)
      (gw.1 ++ F₂, gw.2 ++ v₂, x.2.2) := by rfl

@[simp] theorem phiInvMap_snd_snd (q : ℕ) (x : List (List ℕ) × List ℕ × Finset ℕ) :
    (phiInvMap q x).2.2 = x.2.2 := by rfl

@[simp] theorem isActiveBlock_apply (P : Finset ℕ) (B : List ℕ) (β : ℕ) :
    isActiveBlock P B β = (B.any (fun x ↦ decide (x ∉ P)) && decide (0 < β)) := by rfl

theorem algActiveIdx_def (F₁ : List (List ℕ)) (v₁ : List ℕ) (P : Finset ℕ) :
    algActiveIdx F₁ v₁ P =
      (List.range F₁.length).find? fun idx ↦
        isActiveBlock P (F₁.getD idx []) (v₁.getD idx 0) := by
  rfl

theorem algStep_def (st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ) :
    algStep st =
      match algActiveIdx st.1 st.2.1 st.2.2.1 with
      | none => st
      | some idx =>
          let a := leader (st.1.getD idx [])
          let U := st.2.2.2.filter fun x ↦ decide (x ∈ (st.1.drop idx).flatten)
          (st.1.take idx ++ (st.1.drop idx).map (List.map (cyclicShiftFwd U)),
            st.2.1.set idx (st.2.1.getD idx 0 - 1),
            insert a st.2.2.1, st.2.2.2.erase a ++ [a]) := by rfl

theorem algRun_def (st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ) :
    algRun st = algIter st.2.1.sum st := by rfl

theorem initOrderList_def (s : ℕ) (A : Finset ℕ) :
    initOrderList s A = (List.range' 1 s).filter fun x ↦ decide (x ∉ A) := by rfl

theorem algInitState_def (s : ℕ) (x : List (List ℕ) × List ℕ × Finset ℕ) :
    algInitState s x =
      let F₁ := nonDistPart x.1 x.2.2
      (F₁, x.2.1.take F₁.length, ∅, initOrderList s x.2.2) := by rfl

theorem revWeightSum_def (F₁ : List (List ℕ)) (v₁ : List ℕ) (j : ℕ) :
    revWeightSum F₁ v₁ j =
      forestWeight (F₁.take (F₁.length - j)) +
        ((F₁.drop (F₁.length - j)).map List.length).sum + v₁.sum := by rfl

theorem algRevState_def (q₁ : ℕ) (F₁ : List (List ℕ)) (v₁ : List ℕ) :
    algRevState q₁ F₁ v₁ =
      let r := F₁.length
      let j := ((List.range (r + 1)).find? fun j ↦ decide (revWeightSum F₁ v₁ j = q₁)).getD 0
      let rawP := F₁.flatMap (fun B ↦ B.filter fun x ↦ decide (x < leader B)) ++
          (F₁.drop (r - j)).flatten
      let P := rawP.foldr insert (∅ : Finset ℕ)
      let base := sortedForestElems F₁
      (P, base.filter (fun x ↦ decide (x ∉ P)) ++ base.filter (fun x ↦ decide (x ∈ P))) := by rfl

theorem algRevStep_def (q₁ : ℕ) (fv : List (List ℕ) × List ℕ) :
    algRevStep q₁ fv =
      let PL := algRevState q₁ fv.1 fv.2
      match ((sortedForestElems fv.1).filter fun x ↦ decide (x ∈ PL.1)).getLast? with
      | none => fv
      | some p =>
          match (List.range fv.1.length).find? fun u ↦
              decide ((p < leader (fv.1.getD u []) ∧ leader (fv.1.getD u []) ∉ PL.1) ∨
                (leader (fv.1.getD u []) ≤ p ∧ leader (fv.1.getD u []) ∈ PL.1)) with
          | none => fv
          | some v =>
              let U := PL.2.filter fun x ↦ decide (x ∈ (fv.1.drop v).flatten)
              (fv.1.take v ++ (fv.1.drop v).map (List.map (cyclicShiftBwd U)),
                fv.2.set v (fv.2.getD v 0 + 1)) := by rfl

theorem algRevRun_def (q₁ : ℕ) (fv : List (List ℕ) × List ℕ) :
    algRevRun q₁ fv = algRevIter q₁ (q₁ - fv.2.sum) fv := by rfl

/-! ### List, order, and cyclic-shift helpers -/

private lemma getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private lemma getD_eq_default {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]; rfl

lemma getLastD_eq_getLast {α : Type*} {l : List α} (d : α) (hl : l ≠ []) :
    l.getLastD d = l.getLast hl := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a as ih => cases as with | nil => rfl | cons b bs => exact ih (List.cons_ne_nil b bs)

lemma exists_concat_of_ne_nil {α : Type*} {l : List α} (hl : l ≠ []) :
    ∃ pref p, l = pref ++ [p] :=
  ⟨l.dropLast, l.getLast hl, (List.dropLast_append_getLast hl).symm⟩

lemma idxOf_lt_of_le_ne {L : List ℕ} {x y : ℕ} (hx : x ∈ L)
    (hle : L.idxOf x ≤ L.idxOf y) (hne : x ≠ y) : L.idxOf x < L.idxOf y :=
  lt_of_le_of_ne hle fun heq ↦ by
    have hi₁ := List.idxOf_lt_length_of_mem hx
    have h1 := List.getElem_idxOf hi₁; have h2 := List.getElem_idxOf (heq ▸ hi₁)
    exact hne (by rw [← h1, ← h2]; simp [heq])

lemma find?_range_eq_some_iff {n : ℕ} {f : ℕ → Bool} {idx : ℕ} :
    (List.range n).find? f = some idx ↔ idx < n ∧ f idx = true ∧ ∀ j < idx, f j = false := by
  induction n generalizing idx with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.find?_append]
    cases h : (List.range n).find? f with
    | some k =>
      rcases ih.mp h with ⟨hk, hfk, hmin⟩
      simp only [Option.some_or, Option.some.injEq]
      exact ⟨fun heq ↦ ⟨by omega, heq ▸ hfk, heq ▸ hmin⟩, fun ⟨_, hfi, hm⟩ ↦ by
        by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact Bool.false_ne_true ((hm k hlt).symm.trans hfk)
        · exact Bool.false_ne_true ((hmin idx hgt).symm.trans hfi)⟩
    | none =>
      have hnone : ∀ j < n, f j = false := fun j hj ↦
        Bool.eq_false_iff.mpr (List.find?_eq_none.mp h j (List.mem_range.mpr hj))
      simp only [Option.none_or, List.find?_singleton]
      by_cases hfn : f n = true
      · simp only [hfn, ↓reduceIte, Option.some.injEq]
        exact ⟨fun heq ↦ ⟨by omega, heq ▸ hfn, fun j hj ↦ hnone j (by omega)⟩,
          fun ⟨hlt, hfi, _⟩ ↦ by
            by_contra hne; exact Bool.false_ne_true ((hnone idx (by omega)).symm.trans hfi)⟩
      · simp only [hfn, ↓reduceIte, reduceCtorEq, false_iff, not_and]; intro hlt hfi _
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | rfl
        · exact Bool.false_ne_true ((hnone idx hlt').symm.trans hfi)
        · exact hfn hfi

lemma nodup_sublist_idxOf_lt {sub L : List ℕ} (hsub : sub.Sublist L) (hnd : L.Nodup)
    {x y : ℕ} (hx : x ∈ sub) (hy : y ∈ sub) :
    sub.idxOf x < sub.idxOf y ↔ L.idxOf x < L.idxOf y := by
  induction hsub with
  | slnil => cases hx
  | cons a hsub ih =>
    rcases List.nodup_cons.mp hnd with ⟨haL, hnd'⟩
    rw [List.idxOf_cons_ne _ (fun h ↦ haL (by rw [h]; exact hsub.subset hx)),
      List.idxOf_cons_ne _ (fun h ↦ haL (by rw [h]; exact hsub.subset hy)), Nat.succ_lt_succ_iff]
    exact ih hnd' hx hy
  | cons_cons a hsub ih =>
    rcases List.nodup_cons.mp hnd with ⟨haL, hnd'⟩
    have hasub : a ∉ _ := fun h ↦ haL (hsub.subset h)
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · simp
    · have hay : x ≠ y := fun h ↦ hasub (by rw [h]; exact hy')
      simp [List.idxOf_cons_ne _ hay]
    · have hax : y ≠ x := fun h ↦ hasub (by rw [h]; exact hx')
      simp [List.idxOf_cons_ne _ hax]
    · have hax : x ≠ a := fun h ↦ hasub (by rw [← h]; exact hx')
      have hay : y ≠ a := fun h ↦ hasub (by rw [← h]; exact hy')
      simp [List.idxOf_cons_ne _ hax.symm, List.idxOf_cons_ne _ hay.symm, ih hnd' hx' hy']

private lemma sublist_eq_of_mem_iff {L s₁ s₂ : List ℕ} (hnd : L.Nodup) (h₁ : s₁.Sublist L)
    (h₂ : s₂.Sublist L) (hm : ∀ z, z ∈ s₁ ↔ z ∈ s₂) : s₁ = s₂ := by
  induction L generalizing s₁ s₂ with
  | nil => rw [List.sublist_nil.mp h₁, List.sublist_nil.mp h₂]
  | cons a ls ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
    cases h₁ with
    | cons _ h₁' => cases h₂ with
      | cons _ h₂' => exact ih hnd' h₁' h₂' hm
      | cons_cons _ _ => exact absurd ((hm a).mpr List.mem_cons_self) fun h ↦ ha (h₁'.subset h)
    | cons_cons _ h₁' => cases h₂ with
      | cons _ h₂' => exact absurd ((hm a).mp List.mem_cons_self) fun h ↦ ha (h₂'.subset h)
      | cons_cons _ h₂' =>
        exact congrArg (a :: ·) (ih hnd' h₁' h₂' fun z ↦
          ⟨fun hz ↦ (List.mem_cons.mp ((hm z).mp (List.mem_cons_of_mem a hz))).resolve_left
            fun h ↦ ha (h ▸ h₁'.subset hz),
           fun hz ↦ (List.mem_cons.mp ((hm z).mpr (List.mem_cons_of_mem a hz))).resolve_left
            fun h ↦ ha (h ▸ h₂'.subset hz)⟩)

lemma pairwise_lt_idxOf_lt_iff {L : List ℕ} (hpw : L.Pairwise (· < ·)) {x y : ℕ}
    (hx : x ∈ L) (hy : y ∈ L) : L.idxOf x < L.idxOf y ↔ x < y := by
  have hix := List.idxOf_lt_length_of_mem hx; have hiy := List.idxOf_lt_length_of_mem hy
  have hgx := List.getElem_idxOf hix; have hgy := List.getElem_idxOf hiy
  refine ⟨fun hlt ↦ by simpa [hgx, hgy] using List.pairwise_iff_getElem.mp hpw _ _ hix hiy hlt,
    fun hlt ↦ ?_⟩
  by_contra hge; rcases Nat.eq_or_lt_of_not_lt hge with heq | hgt
  · exact absurd (by rw [← hgx, ← hgy]; simp [heq]) (ne_of_lt hlt)
  · have := List.pairwise_iff_getElem.mp hpw _ _ hiy hix hgt; rw [hgx, hgy] at this; omega

lemma splitFilter_perm {L₀ : List ℕ} (hnd : L₀.Nodup) (P : Finset ℕ) :
    (L₀.filter (fun x ↦ decide (x ∉ P)) ++ L₀.filter (fun x ↦ decide (x ∈ P))).Perm L₀ := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨hnd.filter _, hnd.filter _,
    fun x hx y hy hxy ↦ (of_decide_eq_true (List.mem_filter.mp hx).2)
      (hxy ▸ of_decide_eq_true (List.mem_filter.mp hy).2)⟩) hnd).mpr fun z ↦ ?_
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hz ↦ if hzP : z ∈ P then Or.inr ⟨hz, hzP⟩ else Or.inl ⟨hz, hzP⟩⟩

private lemma cyclicShiftFwd_cons_getElem {a : ℕ} {rest : List ℕ} (hnd : (a :: rest).Nodup)
    {i : ℕ} (hi : i < (a :: rest).length) :
    cyclicShiftFwd (a :: rest) ((a :: rest)[i]) = (rest ++ [a])[i]'(by simpa using hi) := by
  rw [cyclicShiftFwd, ite_eq_left_iff.mpr fun h ↦ absurd (List.getElem_mem hi) h,
    hnd.idxOf_getElem i hi]
  simp only [List.length_cons] at hi ⊢
  by_cases hlt : i < rest.length
  · rw [Nat.mod_eq_of_lt (by omega), getD_eq_getElem _ _ (by simp; omega)]
    simp [List.getElem_append_left hlt]
  · have hi_eq : i = rest.length := by omega
    subst hi_eq; simp

lemma cyclicShiftBwd_snoc_getElem {a : ℕ} {rest : List ℕ} (hnd : (a :: rest).Nodup)
    {i : ℕ} (hi : i < (rest ++ [a]).length) :
    cyclicShiftBwd (rest ++ [a]) ((rest ++ [a])[i]) = (a :: rest)[i]'(by simpa using hi) := by
  have hnd' : (rest ++ [a]).Nodup := (List.perm_append_singleton a rest).nodup_iff.mpr hnd
  rw [cyclicShiftBwd, ite_eq_left_iff.mpr fun h ↦ absurd (List.getElem_mem hi) h,
    hnd'.idxOf_getElem i hi]
  simp only [List.length_append, List.length_singleton] at hi ⊢
  by_cases hi0 : i = 0
  · subst hi0; rw [Nat.mod_eq_of_lt (by omega), getD_eq_getElem _ _ (by simp)]; simp
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hk : k < rest.length := by omega
    rw [show k + 1 + (rest.length + 1) - 1 = k + (rest.length + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), getD_eq_getElem _ _ (by simp; omega)]
    simp [List.getElem_append_left hk]

lemma map_cyclicShiftFwd_cons {a : ℕ} {rest : List ℕ} (hnd : (a :: rest).Nodup) :
    (a :: rest).map (cyclicShiftFwd (a :: rest)) = rest ++ [a] :=
  List.ext_getElem (by simp) fun i hi₁ _ ↦ by
    rw [List.getElem_map]; exact cyclicShiftFwd_cons_getElem hnd (by simpa using hi₁)

lemma map_cyclicShiftBwd_snoc {a : ℕ} {rest : List ℕ} (hnd : (a :: rest).Nodup) :
    (rest ++ [a]).map (cyclicShiftBwd (rest ++ [a])) = a :: rest :=
  List.ext_getElem (by simp) fun i hi₁ _ ↦ by
    rw [List.getElem_map]; exact cyclicShiftBwd_snoc_getElem hnd (by simpa using hi₁)

lemma cyclicShiftBwd_cyclicShiftFwd {a : ℕ} {rest : List ℕ} (hnd : (a :: rest).Nodup)
    (x : ℕ) : cyclicShiftBwd (rest ++ [a]) (cyclicShiftFwd (a :: rest) x) = x := by
  by_cases hx : x ∈ a :: rest
  · have hi := List.idxOf_lt_length_of_mem hx; conv_lhs => rw [← List.getElem_idxOf hi]
    rw [cyclicShiftFwd_cons_getElem hnd hi, cyclicShiftBwd_snoc_getElem hnd (by simpa using hi),
      List.getElem_idxOf hi]
  · simp [cyclicShiftFwd, cyclicShiftBwd, hx,
      show x ∉ rest ++ [a] from fun h ↦ hx ((List.perm_append_singleton a rest).subset h)]

lemma cyclicShiftFwd_cyclicShiftBwd {a : ℕ} {rest : List ℕ} (hnd : (a :: rest).Nodup)
    (x : ℕ) : cyclicShiftFwd (a :: rest) (cyclicShiftBwd (rest ++ [a]) x) = x := by
  by_cases hx : x ∈ rest ++ [a]
  · have hi := List.idxOf_lt_length_of_mem hx; conv_lhs => rw [← List.getElem_idxOf hi]
    rw [cyclicShiftBwd_snoc_getElem hnd hi, cyclicShiftFwd_cons_getElem hnd (by simpa using hi),
      List.getElem_idxOf hi]
  · simp [cyclicShiftFwd, cyclicShiftBwd, hx,
      show x ∉ a :: rest from fun h ↦ hx ((List.perm_append_singleton a rest).symm.subset h)]

private lemma idxOf_cyclicShiftFwd {a : ℕ} {rest : List ℕ} (hnd : (a :: rest).Nodup)
    {x : ℕ} (hx : x ∈ a :: rest) :
    (rest ++ [a]).idxOf (cyclicShiftFwd (a :: rest) x) = (a :: rest).idxOf x := by
  have hi := List.idxOf_lt_length_of_mem hx; conv_lhs => rw [← List.getElem_idxOf hi]
  rw [cyclicShiftFwd_cons_getElem hnd hi]
  exact ((List.perm_append_singleton a rest).nodup_iff.mpr hnd).idxOf_getElem _
    (by simpa using hi)

lemma idxOf_cyclicShiftBwd {a : ℕ} {rest : List ℕ} (hnd : (a :: rest).Nodup)
    {x : ℕ} (hx : x ∈ rest ++ [a]) :
    (a :: rest).idxOf (cyclicShiftBwd (rest ++ [a]) x) = (rest ++ [a]).idxOf x := by
  have hi := List.idxOf_lt_length_of_mem hx; conv_lhs => rw [← List.getElem_idxOf hi]
  rw [cyclicShiftBwd_snoc_getElem hnd hi]; exact hnd.idxOf_getElem _ (by simpa using hi)

private lemma sum_set_sub_one {v : List ℕ} {idx : ℕ} (hidx : idx < v.length) (hpos : 0 < v[idx]) :
    (v.set idx (v[idx] - 1)).sum + 1 = v.sum := by
  induction v generalizing idx with
  | nil => cases hidx
  | cons x xs ih => cases idx with
    | zero =>
      simp only [List.getElem_cons_zero, List.set_cons_zero, List.sum_cons] at hpos ⊢; omega
    | succ idx =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hidx
      simp only [List.getElem_cons_succ, List.set_cons_succ, List.sum_cons] at hpos ⊢
      have := ih hidx hpos; omega

lemma sum_set_add_one {v : List ℕ} {idx : ℕ} (hidx : idx < v.length) :
    (v.set idx (v[idx] + 1)).sum = v.sum + 1 := by
  induction v generalizing idx with
  | nil => cases hidx
  | cons x xs ih => cases idx with
    | zero => simp [Nat.add_right_comm]
    | succ idx =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hidx
      simp only [List.getElem_cons_succ, List.set_cons_succ, List.sum_cons, ih hidx]; omega

lemma flatten_map_map {G : List (List ℕ)} (f : ℕ → ℕ) :
    (G.map (List.map f)).flatten = G.flatten.map f := by
  induction G with
  | nil => rfl
  | cons B rest ih =>
    rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, ih]

lemma leader_map_of_ne_nil {B : List ℕ} (hB : B ≠ []) (f : ℕ → ℕ) :
    leader (B.map f) = f (leader B) := by
  cases B with | nil => exact absurd rfl hB | cons x xs => simp [leader_cons]

/-! ### Block-length preservation and termination -/

/-- Each step of the processing algorithm preserves the sequence of block lengths. -/
theorem algStep_map_length (st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ) :
    (algStep st).1.map List.length = st.1.map List.length := by
  unfold algStep; cases algActiveIdx st.1 st.2.1 st.2.2.1 with
  | none => rfl
  | some idx =>
    simp only [List.map_append, List.map_map, Function.comp_def, List.length_map]
    rw [← List.map_append, List.take_append_drop]

/-- Every `n`-step iterate of `algStep` preserves the sequence of block lengths. -/
theorem algIter_map_length (n : ℕ) (st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ) :
    (algIter n st).1.map List.length = st.1.map List.length := by
  induction n with | zero => rfl | succ n ih => rw [algIter_succ, algStep_map_length, ih]

/-- `algRun` preserves the sequence of block lengths. -/
theorem algRun_map_length (st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ) :
    (algRun st).1.map List.length = st.1.map List.length := algIter_map_length st.2.1.sum st

/-- `phiMap` preserves the sequence of block lengths of `x.1` whenever `x.1` splits into
`nonDistPart ++ distPart`. -/
theorem phiMap_map_length {s : ℕ} {x : List (List ℕ) × List ℕ × Finset ℕ}
    (hsplit : x.1 = nonDistPart x.1 x.2.2 ++ distPart x.1 x.2.2) :
    (phiMap s x).1.map List.length = x.1.map List.length := by
  rw [phiMap_def]; dsimp only
  rw [List.map_append, algRun_map_length, algInitState, ← List.map_append, ← hsplit]

/-- `phiMap` preserves `gamma x.1 l` whenever `x.1 = nonDistPart x.1 x.2.2 ++ distPart x.1 x.2.2`.
-/
theorem gamma_phiMap {s : ℕ} {x : List (List ℕ) × List ℕ × Finset ℕ}
    (hsplit : x.1 = nonDistPart x.1 x.2.2 ++ distPart x.1 x.2.2) (l : ℕ) :
    gamma (phiMap s x).1 l = gamma x.1 l := gamma_eq_of_map_length_eq (phiMap_map_length hsplit) l

/-- `phiMap` preserves `HasLeaderAtPos` whenever
`x.1 = nonDistPart x.1 x.2.2 ++ distPart x.1 x.2.2`. -/
theorem hasLeaderAtPos_phiMap_iff {s k m l : ℕ} {x : List (List ℕ) × List ℕ × Finset ℕ}
    (hsplit : x.1 = nonDistPart x.1 x.2.2 ++ distPart x.1 x.2.2) :
    HasLeaderAtPos (phiMap s x).1 k m l ↔ HasLeaderAtPos x.1 k m l := by
  simp only [hasLeaderAtPos_iff, List.map_take, phiMap_map_length hsplit]

lemma algIter_algStep (n : ℕ) (st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ) :
    algIter n (algStep st) = algIter (n + 1) st := by
  induction n with | zero => rfl | succ n ih => rw [algIter_succ, ih, ← algIter_succ]

lemma algStep_sum_sub_one {st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ} {idx : ℕ}
    (h : algActiveIdx st.1 st.2.1 st.2.2.1 = some idx) :
    (algStep st).2.1.sum + 1 = st.2.1.sum := by
  unfold algStep; rw [h]; dsimp only
  rcases find?_range_eq_some_iff.mp h with ⟨_, hact, _⟩
  simp only [isActiveBlock, Bool.and_eq_true, decide_eq_true_eq] at hact
  have hlt_v : idx < st.2.1.length := by
    by_contra hge; have := getD_eq_default st.2.1 0 (Nat.le_of_not_lt hge); omega
  rw [getD_eq_getElem st.2.1 0 hlt_v] at hact ⊢; exact sum_set_sub_one hlt_v hact.2

lemma algIter_eq_of_none {st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ}
    (h : algActiveIdx st.1 st.2.1 st.2.2.1 = none) (n : ℕ) : algIter n st = st := by
  induction n with | zero => rfl | succ n ih => rw [algIter_succ, ih, algStep, h]

private lemma algStep_algIter_of_sum_le :
    ∀ (n : ℕ) (st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ),
      st.2.1.sum ≤ n → algStep (algIter n st) = algIter n st
  | 0, st, hle => by
    have hnone : algActiveIdx st.1 st.2.1 st.2.2.1 = none := by
      rw [algActiveIdx, List.find?_eq_none]; intro idx _
      simp only [isActiveBlock, Bool.and_eq_true, not_and, decide_eq_true_eq]; intro _ hpos
      by_cases hlt : idx < st.2.1.length
      · rw [getD_eq_getElem st.2.1 0 hlt] at hpos
        have := List.le_sum_of_mem (List.getElem_mem hlt); omega
      · rw [getD_eq_default st.2.1 0 (Nat.le_of_not_lt hlt)] at hpos; omega
    rw [algIter_zero, algStep, hnone]
  | n + 1, st, hle => by
    rw [← algIter_algStep]; cases h : algActiveIdx st.1 st.2.1 st.2.2.1 with
    | none =>
      have hfix : algStep st = st := by rw [algStep, h]
      rw [hfix, algIter_eq_of_none h n, hfix]
    | some idx =>
      exact algStep_algIter_of_sum_le n (algStep st) (by have := algStep_sum_sub_one h; omega)

/-- `algRun st` is a fixed point of `algStep` (the processing algorithm has terminated). -/
theorem algStep_algRun (st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ) :
    algStep (algRun st) = algRun st := algStep_algIter_of_sum_le st.2.1.sum st le_rfl

/-- Running `algRun` after one step of `algStep` yields the same terminal state as `algRun st`. -/
theorem algRun_algStep (st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ) :
    algRun (algStep st) = algRun st := by
  cases h : algActiveIdx st.1 st.2.1 st.2.2.1 with
  | none => rw [show algStep st = st by rw [algStep, h]]
  | some idx =>
    rw [algRun, algRun, algIter_algStep,
      show (algStep st).2.1.sum + 1 = st.2.1.sum from algStep_sum_sub_one h]

/-! ### Shared structural helpers and forward invariants (Lemmas 3.4, 3.5, and 3.6) -/

/-- Forward invariant maintained by `algStep` and `algIter` on `(F₁, v₁, P, L)` relative to
initial order `L₀` and weight `q₁`. -/
def IsValidAlgState (L₀ : List ℕ) (q₁ : ℕ)
    (st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ) : Prop :=
  let F₁ := st.1; let v₁ := st.2.1; let P := st.2.2.1; let L := st.2.2.2
  (∀ B ∈ F₁, B ≠ []) ∧ F₁.flatten.Perm L₀ ∧ v₁.length = F₁.length ∧ (∀ p ∈ P, p ∈ L₀) ∧
    L = L₀.filter (fun x ↦ decide (x ∉ P)) ++ L₀.filter (fun x ↦ decide (x ∈ P)) ∧
    (F₁.map leader).Pairwise (ltL L) ∧ (∀ B ∈ F₁, ∀ x ∈ B, L.idxOf (leader B) ≤ L.idxOf x) ∧
    (∀ B ∈ F₁, (∃ z ∈ B, z ∉ P) → ∀ p ∈ B, p ∈ P → p < leader B) ∧ P.card + v₁.sum = q₁ ∧
    (∀ u < F₁.length, leader (F₁.getD u []) ∉ P →
      (∃ q ∈ P, leader (F₁.getD u []) < q) → v₁.getD u 0 = 0)

theorem isValidAlgState_iff (L₀ : List ℕ) (q₁ : ℕ)
    (st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ) :
    IsValidAlgState L₀ q₁ st ↔
      let F₁ := st.1; let v₁ := st.2.1; let P := st.2.2.1; let L := st.2.2.2
      (∀ B ∈ F₁, B ≠ []) ∧ F₁.flatten.Perm L₀ ∧ v₁.length = F₁.length ∧ (∀ p ∈ P, p ∈ L₀) ∧
        L = L₀.filter (fun x ↦ decide (x ∉ P)) ++ L₀.filter (fun x ↦ decide (x ∈ P)) ∧
        (F₁.map leader).Pairwise (ltL L) ∧ (∀ B ∈ F₁, ∀ x ∈ B, L.idxOf (leader B) ≤ L.idxOf x) ∧
        (∀ B ∈ F₁, (∃ z ∈ B, z ∉ P) → ∀ p ∈ B, p ∈ P → p < leader B) ∧ P.card + v₁.sum = q₁ ∧
        (∀ u < F₁.length, leader (F₁.getD u []) ∉ P →
          (∃ q ∈ P, leader (F₁.getD u []) < q) → v₁.getD u 0 = 0) := by rfl

lemma nonDistPart_flatten_perm {s : ℕ} {F : List (List ℕ)} {A : Finset ℕ}
    (hperm : F.flatten.Perm (List.range' 1 s)) (hsplit : F = nonDistPart F A ++ distPart F A) :
    (nonDistPart F A).flatten.Perm (initOrderList s A) := by
  have hp := List.Perm.filter (fun y ↦ decide (y ∉ A)) hperm
  rw [hsplit, List.flatten_append, List.filter_append] at hp
  have hf₁ : (nonDistPart F A).flatten.filter (fun y ↦ decide (y ∉ A)) =
      (nonDistPart F A).flatten := List.filter_eq_self.mpr fun y hy ↦ by
    rcases List.mem_flatten.mp hy with ⟨B, hB, hyB⟩; rw [nonDistPart_def] at hB
    exact decide_eq_true_eq.mpr (of_decide_eq_true (List.mem_filter.mp hB).2 y hyB)
  have hf₂ : (distPart F A).flatten.filter (fun y ↦ decide (y ∉ A)) = [] :=
    List.filter_eq_nil_iff.mpr fun y hy ↦ by
      rcases List.mem_flatten.mp hy with ⟨C, hC, hyC⟩; rw [distPart_def] at hC
      simp [of_decide_eq_true (List.mem_filter.mp hC).2 y hyC]
  rw [hf₁, hf₂, List.append_nil] at hp; exact hp

lemma nonDistPart_distPart_of_split {F₁ F₂ : List (List ℕ)} {A : Finset ℕ}
    (hne : ∀ B ∈ F₁ ++ F₂, B ≠ [])
    (hF₁ : ∀ B ∈ F₁, ∀ x ∈ B, x ∉ A) (hF₂ : ∀ C ∈ F₂, ∀ x ∈ C, x ∈ A) :
    nonDistPart (F₁ ++ F₂) A = F₁ ∧ distPart (F₁ ++ F₂) A = F₂ := by
  refine ⟨?_, ?_⟩
  · rw [nonDistPart_def, List.filter_append,
      List.filter_eq_self.mpr (fun B hB ↦ decide_eq_true_eq.mpr (hF₁ B hB)),
      List.filter_eq_nil_iff.mpr (fun C hC ↦ ?_), List.append_nil]
    cases hCnil : C with
    | nil => exact absurd hCnil (hne C (List.mem_append_right _ hC))
    | cons c cs =>
      simp only [decide_eq_true_eq, not_forall]
      exact ⟨c, List.mem_cons_self, not_not.mpr (hF₂ _ (hCnil ▸ hC) c List.mem_cons_self)⟩
  · rw [distPart_def, List.filter_append, List.filter_eq_nil_iff.mpr (fun B hB ↦ ?_),
      List.filter_eq_self.mpr (fun C hC ↦ decide_eq_true_eq.mpr (hF₂ C hC)), List.nil_append]
    cases hBnil : B with
    | nil => exact absurd hBnil (hne B (List.mem_append_left _ hB))
    | cons b bs =>
      simp only [decide_eq_true_eq, not_forall]
      exact ⟨b, List.mem_cons_self, hF₁ _ (hBnil ▸ hB) b List.mem_cons_self⟩

lemma splitFilter_idxOf_le_notMem {L₀ : List ℕ} (hpw : L₀.Pairwise (· < ·))
    {P : Finset ℕ} {x y : ℕ} (hx : x ∈ L₀) (hy : y ∈ L₀) (hyP : y ∉ P) :
    let L := L₀.filter (fun z ↦ decide (z ∉ P)) ++ L₀.filter (fun z ↦ decide (z ∈ P))
    L.idxOf x ≤ L.idxOf y → x ∉ P ∧ x ≤ y := by
  intro L hle; set L₁ := L₀.filter (fun z ↦ decide (z ∉ P))
  have hy₁ : y ∈ L₁ := List.mem_filter.mpr ⟨hy, decide_eq_true_eq.mpr hyP⟩
  have hiy : L.idxOf y = L₁.idxOf y := List.idxOf_append_of_mem hy₁
  have hiy_lt : L₁.idxOf y < L₁.length := List.idxOf_lt_length_of_mem hy₁
  have hxP : x ∉ P := fun hx_in ↦ by
    have hnot : x ∉ L₁ := by simp [L₁, hx_in]
    have hix_ge : L.idxOf x = L₁.length + (L₀.filter (fun z ↦ decide (z ∈ P))).idxOf x :=
      List.idxOf_append_of_notMem hnot
    omega
  have hx₁ : x ∈ L₁ := List.mem_filter.mpr ⟨hx, decide_eq_true_eq.mpr hxP⟩
  have hix : L.idxOf x = L₁.idxOf x := List.idxOf_append_of_mem hx₁
  refine ⟨hxP, ?_⟩; by_contra hgt
  have hlt_idx : L₁.idxOf y < L₁.idxOf x :=
    (pairwise_lt_idxOf_lt_iff (hpw.filter _) hy₁ hx₁).mpr (Nat.lt_of_not_ge hgt)
  omega

lemma splitFilter_ltL_iff_of_notMem {L₀ : List ℕ} (hpw : L₀.Pairwise (· < ·))
    {P : Finset ℕ} {x y : ℕ} (hx : x ∈ L₀) (hy : y ∈ L₀) (hxP : x ∉ P) (hyP : y ∉ P) :
    ltL (L₀.filter (fun z ↦ decide (z ∉ P)) ++ L₀.filter (fun z ↦ decide (z ∈ P))) x y ↔
      x < y := by
  set L₁ := L₀.filter (fun z ↦ decide (z ∉ P))
  have hx₁ : x ∈ L₁ := List.mem_filter.mpr ⟨hx, decide_eq_true_eq.mpr hxP⟩
  have hy₁ : y ∈ L₁ := List.mem_filter.mpr ⟨hy, decide_eq_true_eq.mpr hyP⟩
  rw [ltL_iff, List.idxOf_append_of_mem hx₁, List.idxOf_append_of_mem hy₁]
  exact pairwise_lt_idxOf_lt_iff (hpw.filter _) hx₁ hy₁

lemma splitFilter_ltL_iff_of_mem {L₀ : List ℕ} (hpw : L₀.Pairwise (· < ·))
    {P : Finset ℕ} {x y : ℕ} (hx : x ∈ L₀) (hy : y ∈ L₀) (hxP : x ∈ P) (hyP : y ∈ P) :
    ltL (L₀.filter (fun z ↦ decide (z ∉ P)) ++ L₀.filter (fun z ↦ decide (z ∈ P))) x y ↔
      x < y := by
  set L₁ := L₀.filter (fun z ↦ decide (z ∉ P)); set L₂ := L₀.filter (fun z ↦ decide (z ∈ P))
  rw [ltL_iff, List.idxOf_append_of_notMem (by simp [L₁, hxP]),
    List.idxOf_append_of_notMem (by simp [L₁, hyP]), Nat.add_lt_add_iff_left]
  exact pairwise_lt_idxOf_lt_iff (hpw.filter _)
    (List.mem_filter.mpr ⟨hx, decide_eq_true_eq.mpr hxP⟩)
    (List.mem_filter.mpr ⟨hy, decide_eq_true_eq.mpr hyP⟩)

lemma splitFilter_ltL_of_notMem_mem {L₀ : List ℕ} {P : Finset ℕ} {x y : ℕ}
    (hx : x ∈ L₀) (hxP : x ∉ P) (hyP : y ∈ P) :
    ltL (L₀.filter (fun z ↦ decide (z ∉ P)) ++ L₀.filter (fun z ↦ decide (z ∈ P))) x y := by
  set L₁ := L₀.filter (fun z ↦ decide (z ∉ P))
  have hx₁ : x ∈ L₁ := List.mem_filter.mpr ⟨hx, decide_eq_true_eq.mpr hxP⟩
  rw [ltL_iff, List.idxOf_append_of_mem hx₁, List.idxOf_append_of_notMem (by simp [L₁, hyP])]
  have := List.idxOf_lt_length_of_mem hx₁; omega

lemma splitFilter_insert_snoc {L₀ : List ℕ} (hpw : L₀.Pairwise (· < ·))
    {P : Finset ℕ} {a : ℕ} (haL₀ : a ∈ L₀) (haP : a ∉ P) (hgt : ∀ q ∈ P, q < a) :
    (L₀.filter (fun x ↦ decide (x ∉ P)) ++ L₀.filter (fun x ↦ decide (x ∈ P))).erase a ++ [a] =
      L₀.filter (fun x ↦ decide (x ∉ insert a P)) ++
        L₀.filter (fun x ↦ decide (x ∈ insert a P)) ∧
    L₀.filter (fun x ↦ decide (x ∈ insert a P)) =
      L₀.filter (fun x ↦ decide (x ∈ P)) ++ [a] := by
  have hnd : L₀.Nodup := hpw.imp ne_of_lt
  have haL₁ : a ∈ L₀.filter (fun x ↦ decide (x ∉ P)) :=
    List.mem_filter.mpr ⟨haL₀, decide_eq_true_eq.mpr haP⟩
  have her₁ : (L₀.filter (fun x ↦ decide (x ∉ P))).erase a =
      L₀.filter (fun x ↦ decide (x ∉ insert a P)) := by
    refine List.Pairwise.eq_of_mem_iff ((hpw.filter _).erase a) (hpw.filter _) fun z ↦ ?_
    rw [(hnd.filter _).mem_erase_iff]
    simp only [List.mem_filter, decide_eq_true_eq, Finset.mem_insert, not_or]; tauto
  have hp₂ : L₀.filter (fun x ↦ decide (x ∈ P)) ++ [a] =
      L₀.filter (fun x ↦ decide (x ∈ insert a P)) := by
    refine List.Pairwise.eq_of_mem_iff ?_ (hpw.filter _) fun z ↦ ?_
    · rw [List.pairwise_append]
      exact ⟨hpw.filter _, List.pairwise_singleton _ _, fun q hq z hz ↦
        List.mem_singleton.mp hz ▸ hgt q (of_decide_eq_true (List.mem_filter.mp hq).2)⟩
    · simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_singleton,
        Finset.mem_insert]
      exact ⟨fun h ↦ h.elim (fun ⟨hz, hzP⟩ ↦ ⟨hz, Or.inr hzP⟩)
        (fun hza ↦ ⟨hza ▸ haL₀, Or.inl hza⟩),
        fun ⟨hz, hp⟩ ↦ hp.elim Or.inr (fun hzP ↦ Or.inl ⟨hz, hzP⟩)⟩
  exact ⟨by rw [List.erase_append_left _ haL₁, List.append_assoc, her₁, hp₂], hp₂.symm⟩

lemma filter_erase_snoc_eq {L rest : List ℕ} {S : List ℕ} {a : ℕ}
    (hLnd : L.Nodup) (haS : a ∈ S) (hU : L.filter (fun x ↦ decide (x ∈ S)) = a :: rest) :
    (L.erase a ++ [a]).filter (fun x ↦ decide (x ∈ S)) = rest ++ [a] := by
  have hane : a ∉ rest := (List.nodup_cons.mp (hU ▸ hLnd.filter _)).1
  rw [List.filter_append, show [a].filter (fun x ↦ decide (x ∈ S)) = [a] by simp [haS]]
  refine congrArg (· ++ [a]) (sublist_eq_of_mem_iff hLnd
    (List.filter_sublist.trans List.erase_sublist)
    ((List.sublist_cons_self a rest).trans (hU ▸ List.filter_sublist)) fun z ↦ ?_)
  rw [List.mem_filter, hLnd.mem_erase_iff, decide_eq_true_eq]
  exact ⟨fun ⟨⟨hne, hzL⟩, hzS⟩ ↦
      (List.mem_cons.mp
        (hU ▸ List.mem_filter.mpr ⟨hzL, decide_eq_true_eq.mpr hzS⟩)).resolve_left hne,
    fun hzr ↦ by
      have hm := List.mem_filter.mp (hU ▸ List.mem_cons_of_mem a hzr)
      exact ⟨⟨fun hza ↦ hane (hza ▸ hzr), hm.1⟩, of_decide_eq_true hm.2⟩⟩

lemma drop_min_of_leaders_pairwise {F₁ : List (List ℕ)} {L : List ℕ} {k : ℕ}
    (hk : k < F₁.length) (hpwL : (F₁.map leader).Pairwise (ltL L))
    (hminL : ∀ B ∈ F₁, ∀ x ∈ B, L.idxOf (leader B) ≤ L.idxOf x) :
    ∀ x ∈ (F₁.drop k).flatten, L.idxOf (leader F₁[k]) ≤ L.idxOf x := fun x hxS ↦ by
  rcases List.mem_flatten.mp hxS with ⟨B, hBdrop, hxB⟩
  rcases List.mem_iff_getElem.mp hBdrop with ⟨t, ht, rfl⟩
  have ht' : k + t < F₁.length := by simp at ht; omega
  rw [List.getElem_drop] at hxB; have hle_x := hminL F₁[k + t] (List.getElem_mem ht') x hxB
  by_cases ht0 : t = 0
  · subst ht0; simpa using hle_x
  · have := List.pairwise_iff_getElem.mp hpwL k (k + t)
      (by simpa using hk) (by simpa using ht') (by omega)
    simp only [List.getElem_map, ltL_iff] at this; omega

lemma shift_preserves_order {F₁ : List (List ℕ)} {k : ℕ} {L L' U U' : List ℕ} {f : ℕ → ℕ}
    (hBne : ∀ B ∈ F₁, B ≠ []) (hLnd : L.Nodup) (hL'nd : L'.Nodup)
    (hpwL : (F₁.map leader).Pairwise (ltL L))
    (hminL : ∀ B ∈ F₁, ∀ x ∈ B, L.idxOf (leader B) ≤ L.idxOf x)
    (hUsub : U.Sublist L) (hU'sub : U'.Sublist L')
    (hdropU : ∀ x ∈ (F₁.drop k).flatten, x ∈ U)
    (hfU' : ∀ x ∈ U, f x ∈ U' ∧ U'.idxOf (f x) = U.idxOf x)
    (htake_lt : ∀ x ∈ (F₁.take k).flatten, ∀ y ∈ (F₁.take k).flatten,
      L.idxOf x < L.idxOf y → L'.idxOf x < L'.idxOf y)
    (htake_mem : ∀ x ∈ (F₁.take k).flatten, x ∈ L)
    (hcross : ∀ B₁ ∈ F₁.take k, ∀ B₂ ∈ F₁.drop k, ltL L' (leader B₁) (f (leader B₂))) :
    let F' := F₁.take k ++ (F₁.drop k).map (List.map f)
    (F'.map leader).Pairwise (ltL L') ∧
      (∀ B' ∈ F', ∀ x' ∈ B', L'.idxOf (leader B') ≤ L'.idxOf x') := by
  intro F'
  have hmap_split : F'.map leader = (F₁.take k).map leader ++ ((F₁.drop k).map leader).map f := by
    simp only [F', List.map_append, List.map_map, Function.comp_def]; congr 1
    exact List.map_congr_left fun B hB ↦
      leader_map_of_ne_nil (hBne B (List.drop_subset k F₁ hB)) f
  have hpw_app : ((F₁.take k).map leader ++ (F₁.drop k).map leader).Pairwise (ltL L) := by
    rw [← List.map_append, List.take_append_drop]; exact hpwL
  have hpw_split := List.pairwise_append.mp hpw_app
  refine ⟨by
    rw [hmap_split, List.pairwise_append]; refine ⟨?_, ?_, ?_⟩
    · refine List.Pairwise.imp_of_mem (fun {b₁ b₂} hb₁ hb₂ hlt ↦ ?_) hpw_split.1
      rcases List.mem_map.mp hb₁ with ⟨B₁, hB₁, rfl⟩
      rcases List.mem_map.mp hb₂ with ⟨B₂, hB₂, rfl⟩
      exact htake_lt _
        (List.mem_flatten.mpr ⟨B₁, hB₁, leader_mem (hBne _ (List.take_subset _ _ hB₁))⟩)
        _ (List.mem_flatten.mpr ⟨B₂, hB₂, leader_mem (hBne _ (List.take_subset _ _ hB₂))⟩) hlt
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {b₁ b₂} hb₁ hb₂ hlt ↦ ?_) hpw_split.2.1
      rcases List.mem_map.mp hb₁ with ⟨B₁, hB₁, rfl⟩
      rcases List.mem_map.mp hb₂ with ⟨B₂, hB₂, rfl⟩
      have hm₁ := hdropU _
        (List.mem_flatten.mpr ⟨B₁, hB₁, leader_mem (hBne _ (List.drop_subset _ _ hB₁))⟩)
      have hm₂ := hdropU _
        (List.mem_flatten.mpr ⟨B₂, hB₂, leader_mem (hBne _ (List.drop_subset _ _ hB₂))⟩)
      rw [ltL_iff, ← nodup_sublist_idxOf_lt hU'sub hL'nd (hfU' _ hm₁).1 (hfU' _ hm₂).1,
        (hfU' _ hm₁).2, (hfU' _ hm₂).2]
      exact (nodup_sublist_idxOf_lt hUsub hLnd hm₁ hm₂).mpr hlt
    · intro b₁ hb₁ b₂' hb₂'
      rcases List.mem_map.mp hb₁ with ⟨B₁, hB₁, rfl⟩
      rcases List.mem_map.mp hb₂' with ⟨_, hb₂, rfl⟩
      rcases List.mem_map.mp hb₂ with ⟨B₂, hB₂, rfl⟩; exact hcross B₁ hB₁ B₂ hB₂,
    fun B' hB' x' hx' ↦ ?_⟩
  rcases eq_or_ne (leader B') x' with rfl | hne
  · exact le_rfl
  · rcases List.mem_append.mp hB' with hBt | hBd
    · have hm₁ : leader B' ∈ (F₁.take k).flatten :=
        List.mem_flatten.mpr ⟨B', hBt, leader_mem (hBne _ (List.take_subset _ _ hBt))⟩
      exact le_of_lt (htake_lt _ hm₁ _ (List.mem_flatten.mpr ⟨B', hBt, hx'⟩)
        (idxOf_lt_of_le_ne (htake_mem _ hm₁) (hminL B' (List.take_subset _ _ hBt) x' hx') hne))
    · rcases List.mem_map.mp hBd with ⟨B, hB, rfl⟩; rcases List.mem_map.mp hx' with ⟨x, hxB, rfl⟩
      have hBne₀ := hBne B (List.drop_subset _ _ hB); rw [leader_map_of_ne_nil hBne₀ f] at hne ⊢
      have hm₁ := hdropU _ (List.mem_flatten.mpr ⟨B, hB, leader_mem hBne₀⟩)
      have hm₂ := hdropU _ (List.mem_flatten.mpr ⟨B, hB, hxB⟩)
      refine le_of_lt ((nodup_sublist_idxOf_lt hU'sub hL'nd (hfU' _ hm₁).1 (hfU' _ hm₂).1).mp ?_)
      rw [(hfU' _ hm₁).2, (hfU' _ hm₂).2]
      exact (nodup_sublist_idxOf_lt hUsub hLnd hm₁ hm₂).mpr
        (idxOf_lt_of_le_ne (hUsub.subset hm₁)
          (hminL B (List.drop_subset _ _ hB) x hxB) (fun h ↦ hne (h ▸ rfl)))

lemma isValidAlgState_algInitState {q s : ℕ} {x : List (List ℕ) × List ℕ × Finset ℕ}
    (hx : x ∈ dcfSet q s) :
    IsValidAlgState (initOrderList s x.2.2) (algInitState s x).2.1.sum (algInitState s x) := by
  rcases x with ⟨F, v, A⟩
  rw [mem_dcfSet_iff, isADistinguished_iff, isOrderedChainForest_iff] at hx
  rcases hx with ⟨⟨⟨hFne, hFperm⟩, _, hsplit, hwt0, hinc, _⟩, hvlen, _⟩
  dsimp only [IsValidAlgState, algInitState] at *
  set F₁ := nonDistPart F A; set L₀ := initOrderList s A
  have hL₀_pw : L₀.Pairwise (· < ·) := (List.pairwise_lt_range').filter _
  have hF₁ne : ∀ B ∈ F₁, B ≠ [] := fun B hB ↦ hFne B (hsplit ▸ List.mem_append_left _ hB)
  have hF₁perm : F₁.flatten.Perm L₀ := nonDistPart_flatten_perm hFperm hsplit
  have hr_le : F₁.length ≤ v.length := by rw [hvlen, hsplit, List.length_append]; omega
  refine ⟨hF₁ne, hF₁perm, by simp [hr_le], by simp, by simp [L₀], ?_, ?_,
    by simp, by simp, by simp⟩
  · rw [List.pairwise_iff_getElem] at hinc ⊢; intro i j hi hj hij
    have hlt := hinc i j hi hj hij; simp only [List.length_map, List.getElem_map] at hi hj hlt ⊢
    exact (pairwise_lt_idxOf_lt_iff hL₀_pw
      (hF₁perm.subset (List.mem_flatten.mpr
        ⟨_, List.getElem_mem hi, leader_mem (hF₁ne _ (List.getElem_mem hi))⟩))
      (hF₁perm.subset (List.mem_flatten.mpr
        ⟨_, List.getElem_mem hj, leader_mem (hF₁ne _ (List.getElem_mem hj))⟩))).mpr hlt
  · intro B hB y hy; have hBne := hF₁ne B hB
    rcases eq_or_lt_of_le ((blockWeight_eq_zero_iff_forall_le hBne).mp
      (hwt0 B (hsplit ▸ List.mem_append_left _ hB)) y hy) with rfl | hlt
    · exact le_rfl
    · exact le_of_lt ((pairwise_lt_idxOf_lt_iff hL₀_pw
        (hF₁perm.subset (List.mem_flatten.mpr ⟨B, hB, leader_mem hBne⟩))
        (hF₁perm.subset (List.mem_flatten.mpr ⟨B, hB, hy⟩))).mpr hlt)

lemma isValidAlgState_algStep {L₀ : List ℕ} (hL₀_pw : L₀.Pairwise (· < ·)) {q₁ : ℕ}
    {st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ} (hv : IsValidAlgState L₀ q₁ st) :
    IsValidAlgState L₀ q₁ (algStep st) ∧
      (∀ idx, algActiveIdx st.1 st.2.1 st.2.2.1 = some idx →
        leader (st.1.getD idx []) ∉ st.2.2.1 ∧
          ∀ p ∈ st.2.2.1, p < leader (st.1.getD idx [])) := by
  rcases st with ⟨F₁, v₁, P, L⟩; dsimp only [IsValidAlgState] at hv
  rcases hv with ⟨hBne, hFperm, hvlen, hPsub, hL, hpwL, hminL, hwtP, hsum, hzero⟩
  have hL₀_nd : L₀.Nodup := hL₀_pw.imp ne_of_lt
  have hFnd : F₁.flatten.Nodup := hFperm.nodup_iff.mpr hL₀_nd
  have hLperm : L.Perm L₀ := hL ▸ splitFilter_perm hL₀_nd P
  have hLnd : L.Nodup := hLperm.nodup_iff.mpr hL₀_nd
  have hcore : ∀ idx, algActiveIdx F₁ v₁ P = some idx →
      leader (F₁.getD idx []) ∉ P ∧ ∀ p ∈ P, p < leader (F₁.getD idx []) := fun idx hsome ↦ by
    rcases find?_range_eq_some_iff.mp hsome with ⟨hidx, hact, _⟩
    simp only [isActiveBlock, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hact
    rcases hact with ⟨⟨z, hzB, hzP⟩, hvpos⟩
    have hgd := getD_eq_getElem F₁ [] hidx; rw [hgd] at hzB ⊢
    have hB₀mem := List.getElem_mem hidx
    have ha_le_z := hminL F₁[idx] hB₀mem z hzB; rw [hL] at ha_le_z
    have haP := (splitFilter_idxOf_le_notMem hL₀_pw
      (hFperm.subset (List.mem_flatten.mpr ⟨_, hB₀mem, leader_mem (hBne _ hB₀mem)⟩))
      (hFperm.subset (List.mem_flatten.mpr ⟨_, hB₀mem, hzB⟩)) hzP ha_le_z).1
    refine ⟨haP, fun p hp ↦ ?_⟩; by_contra hge
    have hlt := lt_of_le_of_ne (Nat.le_of_not_lt hge) (fun heq ↦ haP (heq ▸ hp))
    have hv0 := hzero idx hidx (by rw [hgd]; exact haP) ⟨p, hp, by rw [hgd]; exact hlt⟩
    rw [getD_eq_getElem v₁ 0 (hvlen ▸ hidx)] at hvpos hv0; omega
  refine ⟨?_, hcore⟩; unfold algStep; dsimp only
  cases hact_opt : algActiveIdx F₁ v₁ P with
  | none => exact ⟨hBne, hFperm, hvlen, hPsub, hL, hpwL, hminL, hwtP, hsum, hzero⟩
  | some idx =>
    dsimp only; rcases find?_range_eq_some_iff.mp hact_opt with ⟨hidx, hact, hmin_idx⟩
    rcases hcore idx hact_opt with ⟨haP, ha_gt_P⟩
    simp only [isActiveBlock, Bool.and_eq_true, decide_eq_true_eq] at hact
    have hidx_v : idx < v₁.length := hvlen ▸ hidx
    rw [getD_eq_getElem F₁ [] hidx] at haP ha_gt_P ⊢; rw [getD_eq_getElem v₁ 0 hidx_v] at hact ⊢
    dsimp only [IsValidAlgState]
    set a := leader F₁[idx]; set S := (F₁.drop idx).flatten
    set U := L.filter fun x ↦ decide (x ∈ S); set f := cyclicShiftFwd U
    set F₁' := F₁.take idx ++ (F₁.drop idx).map (List.map f)
    set v₁' := v₁.set idx (v₁[idx] - 1); set P' := insert a P; set L' := L.erase a ++ [a]
    have hFsplit : F₁.flatten = (F₁.take idx).flatten ++ S := by
      rw [← List.flatten_append, List.take_append_drop]
    have hnd_split := List.nodup_append.mp (hFsplit ▸ hFnd)
    have hFidx_drop : F₁[idx] ∈ F₁.drop idx := by
      rw [List.drop_eq_getElem_cons hidx]; exact List.mem_cons_self
    have haS : a ∈ S := List.mem_flatten.mpr
      ⟨F₁[idx], hFidx_drop, leader_mem (hBne _ (List.getElem_mem hidx))⟩
    have haL₀ : a ∈ L₀ := hFperm.subset (hFsplit ▸ List.mem_append_right _ haS)
    have haL : a ∈ L := hLperm.symm.subset haL₀
    have hmemU : ∀ x, x ∈ U ↔ x ∈ S := fun x ↦ by
      simp only [U, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
      exact fun hxS ↦ hLperm.symm.subset (hFperm.subset (hFsplit ▸ List.mem_append_right _ hxS))
    have ha_min_S : ∀ x ∈ S, L.idxOf a ≤ L.idxOf x :=
      drop_min_of_leaders_pairwise hidx hpwL hminL
    obtain ⟨rest, hUeq⟩ : ∃ rest, U = a :: rest := by
      cases hU : U with
      | nil => exact absurd (hU ▸ (hmemU a).mpr haS) List.not_mem_nil
      | cons u₀ rest =>
        refine ⟨rest, congrArg (· :: rest) ?_⟩; by_contra hne
        have hlt_u : (u₀ :: rest).idxOf u₀ < (u₀ :: rest).idxOf a := by
          rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hne]; exact Nat.succ_pos _
        have := (nodup_sublist_idxOf_lt (hU ▸ List.filter_sublist) hLnd List.mem_cons_self
          (hU ▸ (hmemU a).mpr haS)).mp hlt_u
        have := ha_min_S u₀ ((hmemU u₀).mp (hU ▸ List.mem_cons_self)); omega
    have hnd_cons : (a :: rest).Nodup := hUeq ▸ hLnd.filter _
    have hL'_eq : L' =
        L₀.filter (fun x ↦ decide (x ∉ P')) ++ L₀.filter (fun x ↦ decide (x ∈ P')) := by
      dsimp only [L']; rw [hL]; exact (splitFilter_insert_snoc hL₀_pw haL₀ haP ha_gt_P).1
    have hL'nd : L'.Nodup := (hL'_eq ▸ splitFilter_perm hL₀_nd P').nodup_iff.mpr hL₀_nd
    have hU'_eq := filter_erase_snoc_eq hLnd haS hUeq
    have hlt_L'_of_ne : ∀ {x y : ℕ}, x ∈ L → y ∈ L → x ≠ a → y ≠ a →
        (L'.idxOf x < L'.idxOf y ↔ L.idxOf x < L.idxOf y) := by
      intro x y hxL hyL hxa hya
      have hx_er := hLnd.mem_erase_iff.mpr ⟨hxa, hxL⟩
      have hy_er := hLnd.mem_erase_iff.mpr ⟨hya, hyL⟩
      rw [← nodup_sublist_idxOf_lt (List.sublist_append_left _ [a]) hL'nd hx_er hy_er,
        nodup_sublist_idxOf_lt List.erase_sublist hLnd hx_er hy_er]
    have hF'ne : ∀ B ∈ F₁', B ≠ [] := fun B hB ↦ by
      rcases List.mem_append.mp hB with hBt | hBd
      · exact hBne B (List.take_subset idx F₁ hBt)
      · rcases List.mem_map.mp hBd with ⟨B₀, hB₀, rfl⟩
        exact mt List.map_eq_nil_iff.mp (hBne B₀ (List.drop_subset idx F₁ hB₀))
    have hS_perm_U : S.Perm (a :: rest) :=
      (List.perm_ext_iff_of_nodup hnd_split.2.1 hnd_cons).mpr fun z ↦ by rw [← hUeq, hmemU]
    have hSf_perm : (S.map f).Perm S := by
      have hp1 := hS_perm_U.map (cyclicShiftFwd (a :: rest))
      rw [map_cyclicShiftFwd_cons hnd_cons] at hp1
      simpa [f, hUeq] using hp1.trans ((List.perm_append_singleton a rest).trans hS_perm_U.symm)
    have hF'perm : F₁'.flatten.Perm L₀ := by
      have hfl : F₁'.flatten = (F₁.take idx).flatten ++ S.map f := by
        simp [F₁', List.flatten_append, S]
      rw [hfl]; exact ((hSf_perm.append_left _).trans (hFsplit ▸ List.Perm.refl _)).trans hFperm
    have ⟨hpwL', hminL'⟩ := shift_preserves_order (F₁ := F₁) (k := idx)
      (L := L) (L' := L') (U := a :: rest) (U' := rest ++ [a]) (f := f)
      hBne hLnd hL'nd hpwL hminL (hUeq ▸ List.filter_sublist) (hU'_eq ▸ List.filter_sublist)
      (fun x hxS ↦ hUeq ▸ (hmemU x).mpr hxS)
      (fun x hx ↦ by
        have hmem := List.mem_map_of_mem (f := cyclicShiftFwd (a :: rest)) hx
        rw [map_cyclicShiftFwd_cons hnd_cons] at hmem
        exact ⟨by simpa [f, hUeq] using hmem,
          by simpa [f, hUeq] using idxOf_cyclicShiftFwd hnd_cons hx⟩)
      (fun x hx y hy hlt ↦ (hlt_L'_of_ne
        (hLperm.symm.subset (hFperm.subset (hFsplit ▸ List.mem_append_left _ hx)))
        (hLperm.symm.subset (hFperm.subset (hFsplit ▸ List.mem_append_left _ hy)))
        (fun h ↦ hnd_split.2.2 _ hx _ haS h) (fun h ↦ hnd_split.2.2 _ hy _ haS h)).mpr hlt)
      (fun x hx ↦ hLperm.symm.subset (hFperm.subset (hFsplit ▸ List.mem_append_left _ hx)))
      (fun B₁ hB₁ B₂ hB₂ ↦ by
        have hpw_app :
            ((F₁.take idx).map leader ++ (F₁.drop idx).map leader).Pairwise (ltL L) := by
          rw [← List.map_append, List.take_append_drop]; exact hpwL
        have hb₁a : ltL L (leader B₁) a := (List.pairwise_append.mp hpw_app).2.2 _
          (List.mem_map_of_mem hB₁) a (List.mem_map_of_mem hFidx_drop)
        have hm₁ : leader B₁ ∈ (F₁.take idx).flatten :=
          List.mem_flatten.mpr ⟨B₁, hB₁, leader_mem (hBne _ (List.take_subset _ _ hB₁))⟩
        have hb₁_ne : leader B₁ ≠ a := fun h ↦ hnd_split.2.2 _ hm₁ _ haS h
        have hb₁L := hLperm.symm.subset (hFperm.subset (hFsplit ▸ List.mem_append_left _ hm₁))
        have hfb₂S : f (leader B₂) ∈ S := hSf_perm.subset (List.mem_map_of_mem
          (List.mem_flatten.mpr ⟨B₂, hB₂, leader_mem (hBne _ (List.drop_subset _ _ hB₂))⟩))
        by_cases hfa : f (leader B₂) = a
        · rw [hfa, ltL_iff]
          have hb₁_er : leader B₁ ∈ L.erase a := hLnd.mem_erase_iff.mpr ⟨hb₁_ne, hb₁L⟩
          dsimp only [L']; rw [List.idxOf_append_of_mem hb₁_er,
            List.idxOf_append_of_notMem (fun h ↦ (hLnd.mem_erase_iff.mp h).1 rfl),
            List.idxOf_cons_self]
          exact (List.idxOf_lt_length_of_mem hb₁_er).trans_le (Nat.le_add_right _ _)
        · rw [ltL_iff] at hb₁a ⊢
          exact (hlt_L'_of_ne hb₁L
            (hLperm.symm.subset (hFperm.subset (hFsplit ▸ List.mem_append_right _ hfb₂S)))
            hb₁_ne hfa).mpr (lt_of_lt_of_le hb₁a (ha_min_S _ hfb₂S)))
    refine ⟨hF'ne, hF'perm, ?_, fun p hp ↦ (Finset.mem_insert.mp hp).elim (· ▸ haL₀) (hPsub p),
      hL'_eq, hpwL', hminL', ?_, ?_, ?_⟩
    · simp only [F₁', v₁', List.length_set, List.length_append, List.length_map]
      rw [← List.length_append, List.take_append_drop, hvlen]
    · intro B' hB' ⟨z, hzB', hzP'⟩ p hpB' hpP'
      rcases List.mem_append.mp hB' with hBt | hBd
      · exact hwtP B' (List.take_subset _ _ hBt)
          ⟨z, hzB', fun hzP ↦ hzP' (Finset.mem_insert_of_mem hzP)⟩ p hpB'
          ((Finset.mem_insert.mp hpP').resolve_left
            fun h ↦ hnd_split.2.2 p (List.mem_flatten.mpr ⟨B', hBt, hpB'⟩) a haS h)
      · have hb'L₀ := hF'perm.subset (List.mem_flatten.mpr ⟨B', hB', leader_mem (hF'ne B' hB')⟩)
        have hb'_le_z := hminL' B' hB' z hzB'; rw [hL'_eq] at hb'_le_z
        have hb'P' := (splitFilter_idxOf_le_notMem hL₀_pw hb'L₀
          (hF'perm.subset (List.mem_flatten.mpr ⟨B', hB', hzB'⟩)) hzP' hb'_le_z).1
        rcases List.mem_map.mp hBd with ⟨B, hB, rfl⟩
        have hb'S : leader (B.map f) ∈ S := by
          rw [leader_map_of_ne_nil (hBne _ (List.drop_subset _ _ hB)) f]
          exact hSf_perm.subset (List.mem_map_of_mem
            (List.mem_flatten.mpr ⟨B, hB, leader_mem (hBne _ (List.drop_subset _ _ hB))⟩))
        have hlt_a_b' : ltL L a (leader (B.map f)) := idxOf_lt_of_le_ne haL (ha_min_S _ hb'S)
          (fun h ↦ hb'P' (h.symm ▸ Finset.mem_insert_self a P))
        rw [hL] at hlt_a_b'
        have ha_lt_b' := (splitFilter_ltL_iff_of_notMem hL₀_pw haL₀ hb'L₀ haP
          (fun h ↦ hb'P' (Finset.mem_insert_of_mem h))).mp hlt_a_b'
        exact (Finset.mem_insert.mp hpP').elim (· ▸ ha_lt_b')
          fun hpP ↦ (ha_gt_P p hpP).trans ha_lt_b'
    · rw [Finset.card_insert_of_notMem haP]; have := sum_set_sub_one hidx_v hact.2
      dsimp only [v₁']; omega
    · intro u hu hldr_notP' ⟨q, hqP', hldr_lt_q⟩
      have hlen_eq : F₁'.length = F₁.length := by
        simp only [F₁', List.length_append, List.length_map]
        rw [← List.length_append, List.take_append_drop]
      rw [hlen_eq] at hu
      have hldr_lt_a : leader (F₁'.getD u []) < a := lt_of_lt_of_le hldr_lt_q
        ((Finset.mem_insert.mp hqP').elim le_of_eq fun h ↦ le_of_lt (ha_gt_P q h))
      have hlen_t : (F₁.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
      have hu_lt_idx : u < idx := by
        by_contra hge
        have hmem_drop : F₁'[u]'(hlen_eq ▸ hu) ∈ (F₁.drop idx).map (List.map f) := by
          rw [List.getElem_append_right (by omega)]; exact List.getElem_mem _
        rw [getD_eq_getElem F₁' [] (hlen_eq ▸ hu)] at hldr_notP' hldr_lt_a
        rcases List.mem_map.mp hmem_drop with ⟨B, hB, hBeq⟩
        have hbS : leader (F₁'[u]'(hlen_eq ▸ hu)) ∈ S := by
          rw [← hBeq, leader_map_of_ne_nil (hBne _ (List.drop_subset _ _ hB)) f]
          exact hSf_perm.subset (List.mem_map_of_mem
            (List.mem_flatten.mpr ⟨B, hB, leader_mem (hBne _ (List.drop_subset _ _ hB))⟩))
        have hltL : ltL L a (leader (F₁'[u]'(hlen_eq ▸ hu))) := idxOf_lt_of_le_ne haL
          (ha_min_S _ hbS) (fun h ↦ hldr_notP' (h.symm ▸ Finset.mem_insert_self a P))
        rw [hL] at hltL
        have := (splitFilter_ltL_iff_of_notMem hL₀_pw haL₀
          (hFperm.subset (hFsplit ▸ List.mem_append_right _ hbS)) haP
          (fun h ↦ hldr_notP' (Finset.mem_insert_of_mem h))).mp hltL; omega
      have hF'u : F₁'.getD u [] = F₁[u] := by
        rw [getD_eq_getElem F₁' [] (hlen_eq ▸ hu), List.getElem_append_left (by omega),
          List.getElem_take]
      have hv'u : v₁'.getD u 0 = v₁[u] := by
        rw [getD_eq_getElem v₁' 0 (by simp [v₁', hvlen, hu]), List.getElem_set_ne (by omega)]
      have hinact := hmin_idx u hu_lt_idx
      rw [getD_eq_getElem F₁ [] hu, getD_eq_getElem v₁ 0 (hvlen ▸ hu)] at hinact
      simp only [isActiveBlock, Bool.and_eq_false_imp, List.any_eq_true, decide_eq_true_eq,
        decide_eq_false_iff_not, not_lt, Nat.le_zero] at hinact
      rw [hv'u]
      exact hinact ⟨leader F₁[u], leader_mem (hBne _ (List.getElem_mem hu)),
        fun h ↦ hldr_notP' (hF'u ▸ Finset.mem_insert_of_mem h)⟩

lemma isValidAlgState_algIter {q s : ℕ} {x : List (List ℕ) × List ℕ × Finset ℕ}
    (hx : x ∈ dcfSet q s) (i : ℕ) :
    IsValidAlgState (initOrderList s x.2.2) (algInitState s x).2.1.sum
      (algIter i (algInitState s x)) := by
  induction i with
  | zero => exact isValidAlgState_algInitState hx
  | succ i ih => exact (isValidAlgState_algStep ((List.pairwise_lt_range').filter _) ih).1

/-- **Lemma 3.4**: after any `i`-th iteration of the processing
algorithm on `(F, v, A) ∈ dcfSet q s`, the blocks of `F₁` are ordered strictly increasingly by
their leaders under `<_L`, and each block's leader is its `<_L`-minimum element. -/
theorem algIter_leaders_ltL_and_min {q s : ℕ} {x : List (List ℕ) × List ℕ × Finset ℕ}
    (hx : x ∈ dcfSet q s) (i : ℕ) :
    let st := algIter i (algInitState s x)
    (st.1.map leader).Pairwise (ltL st.2.2.2) ∧
      ∀ B ∈ st.1, ∀ y ∈ B, y = leader B ∨ ltL st.2.2.2 (leader B) y := by
  have hv := isValidAlgState_algIter hx i; dsimp only [IsValidAlgState] at hv
  rcases hv with ⟨hBne, hFperm, _, _, hL, hpwL, hminL, _, _, _⟩
  refine ⟨hpwL, fun B hB y hy ↦ ?_⟩
  rcases eq_or_ne y (leader B) with rfl | hne
  · exact Or.inl rfl
  · have hLperm := hL ▸ splitFilter_perm (((List.pairwise_lt_range').filter _).imp ne_of_lt)
      (algIter i (algInitState s x)).2.2.1
    exact Or.inr (idxOf_lt_of_le_ne
      (hLperm.symm.subset (hFperm.subset (List.mem_flatten.mpr ⟨B, hB, leader_mem (hBne B hB)⟩)))
      (hminL B hB y hy) hne.symm)

/-- **Lemma 3.5**: at every active step after the `i`-th
iteration on `(F, v, A) ∈ dcfSet q s`, the newly processed block leader was not previously
processed and is strictly larger than all previously processed elements. -/
theorem algIter_processed_lt_next {q s : ℕ} {x : List (List ℕ) × List ℕ × Finset ℕ}
    (hx : x ∈ dcfSet q s) (i idx : ℕ)
    (hact : algActiveIdx (algIter i (algInitState s x)).1
      (algIter i (algInitState s x)).2.1 (algIter i (algInitState s x)).2.2.1 = some idx) :
    let st := algIter i (algInitState s x)
    leader (st.1.getD idx []) ∉ st.2.2.1 ∧
      ∀ p ∈ st.2.2.1, p < leader (st.1.getD idx []) :=
  (isValidAlgState_algStep ((List.pairwise_lt_range').filter _) (isValidAlgState_algIter hx i)).2
    idx hact

/-- After the `i`-th iteration on `(F, v, A) ∈ dcfSet q s`, the ordering list `L` consists of the
unprocessed elements of `[s] \ A` in natural order followed by the processed elements in natural
order. -/
theorem algIter_orderList_eq {q s : ℕ} {x : List (List ℕ) × List ℕ × Finset ℕ}
    (hx : x ∈ dcfSet q s) (i : ℕ) :
    let st := algIter i (algInitState s x)
    st.2.2.2 = (initOrderList s x.2.2).filter (fun y ↦ decide (y ∉ st.2.2.1)) ++
      st.2.2.1.sort (· ≤ ·) := by
  have hv := isValidAlgState_algIter hx i; dsimp only [IsValidAlgState] at hv
  rcases hv with ⟨_, _, _, hPsub, hL, _, _, _, _, _⟩; dsimp only; rw [hL]; congr 1
  have hsort_pw : ((algIter i (algInitState s x)).2.2.1.sort (· ≤ ·)).Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort (algIter i (algInitState s x)).2.2.1 (· ≤ ·)
    have hne : ((algIter i (algInitState s x)).2.2.1.sort (· ≤ ·)).Pairwise (· ≠ ·) :=
      Finset.sort_nodup (algIter i (algInitState s x)).2.2.1 (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hle hne ⊢
    exact fun a b ha hb hab ↦ lt_of_le_of_ne (hle a b ha hb hab) (hne a b ha hb hab)
  refine List.Pairwise.eq_of_mem_iff (((List.pairwise_lt_range').filter _).filter _) hsort_pw
    fun z ↦ ?_
  simp only [List.mem_filter, decide_eq_true_eq, Finset.mem_sort]
  exact ⟨And.right, fun hz ↦ ⟨hPsub z hz, hz⟩⟩

/-- **Lemma 3.6**: after any `i`-th iteration on
`(F, v, A) ∈ dcfSet q s`, every element contributing weight to its block (`y < leader B`) is
processed, and conversely every processed element either contributes weight to its block or
belongs to a block consisting solely of processed elements. -/
theorem algIter_elements_processed {q s : ℕ} {x : List (List ℕ) × List ℕ × Finset ℕ}
    (hx : x ∈ dcfSet q s) (i : ℕ) :
    let st := algIter i (algInitState s x)
    (∀ B ∈ st.1, ∀ y ∈ B, y < leader B → y ∈ st.2.2.1) ∧
      (∀ p ∈ st.2.2.1, ∃ B ∈ st.1, p ∈ B ∧
        (p < leader B ∨ ∀ z ∈ B, z ∈ st.2.2.1)) := by
  have hv := isValidAlgState_algIter hx i; dsimp only [IsValidAlgState] at hv
  rcases hv with ⟨hBne, hFperm, _, hPsub, hL, _, hminL, hwtP, _, _⟩
  refine ⟨fun B hB y hy hlt ↦ ?_, fun p hp ↦ ?_⟩
  · by_contra hyP; have hle := hminL B hB y hy; rw [hL] at hle
    have := (splitFilter_idxOf_le_notMem ((List.pairwise_lt_range').filter _)
      (hFperm.subset (List.mem_flatten.mpr ⟨B, hB, leader_mem (hBne B hB)⟩))
      (hFperm.subset (List.mem_flatten.mpr ⟨B, hB, hy⟩)) hyP hle).2; omega
  · rcases List.mem_flatten.mp (hFperm.symm.subset (hPsub p hp)) with ⟨B, hB, hpB⟩
    refine ⟨B, hB, hpB, ?_⟩
    by_cases hall : ∀ z ∈ B, z ∈ (algIter i (algInitState s x)).2.2.1
    · exact Or.inr hall
    · push Not at hall; exact Or.inl (hwtP B hB hall p hpB hp)

/-! ### Strict monotonicity of `revWeightSum`, reverse iteration, and Lemma 3.7 -/

/-- Replacing block weights by block lengths on a larger suffix strictly increases `revWeightSum`
when all blocks are nonempty. -/
theorem revWeightSum_strictMono {F₁ : List (List ℕ)} (hBne : ∀ B ∈ F₁, B ≠ []) (v₁ : List ℕ)
    {j₁ j₂ : ℕ} (hj : j₁ < j₂) (hj₂ : j₂ ≤ F₁.length) :
    revWeightSum F₁ v₁ j₁ < revWeightSum F₁ v₁ j₂ := by
  have hstep : ∀ k < F₁.length, revWeightSum F₁ v₁ k < revWeightSum F₁ v₁ (k + 1) := fun k hk ↦ by
    set t := F₁.length - (k + 1) with ht_def
    have ht : t < F₁.length := by omega
    have htake : F₁.take (t + 1) = F₁.take t ++ [F₁[t]] :=
      List.take_add_one (l := F₁) (i := t) ▸ by simp [List.getElem?_eq_getElem ht]
    dsimp only [revWeightSum]
    rw [← ht_def, show F₁.length - k = t + 1 by omega, htake, forestWeight_append,
      forestWeight_cons, forestWeight_nil, Nat.add_zero, List.drop_eq_getElem_cons ht,
      List.map_cons, List.sum_cons]
    have := blockWeight_lt_length (hBne F₁[t] (List.getElem_mem ht)); omega
  induction j₂ with
  | zero => omega
  | succ j₂ ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · exact (ih hlt (by omega)).trans (hstep j₂ (by omega))
    · exact hstep j₁ (by omega)

lemma mem_foldr_insert_iff {l : List ℕ} {x : ℕ} :
    x ∈ l.foldr insert (∅ : Finset ℕ) ↔ x ∈ l := by
  induction l with | nil => simp | cons a as ih => simp [ih]

lemma sortedForestElems_eq {L₀ : List ℕ} (hL₀_pw : L₀.Pairwise (· < ·))
    (hpos : ∀ x ∈ L₀, 1 ≤ x) {F₁ : List (List ℕ)} (hperm : F₁.flatten.Perm L₀) :
    sortedForestElems F₁ = L₀ := by
  refine List.Pairwise.eq_of_mem_iff ((List.pairwise_lt_range').filter _) hL₀_pw fun z ↦ ?_
  simp only [sortedForestElems, List.mem_filter, List.mem_range', decide_eq_true_eq]
  refine ⟨fun ⟨_, hz⟩ ↦ hperm.subset hz, fun hz ↦ ?_⟩
  have hzf : z ∈ F₁.flatten := hperm.symm.subset hz
  have hle_max : ∀ (l : List ℕ), ∀ y ∈ l, y ≤ l.foldr max 0 := by
    intro l; induction l with
    | nil => intro y hy; cases hy
    | cons a as ih =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact le_max_left _ _
      · exact (ih y h).trans (le_max_right _ _)
  have := hpos z hz; have := hle_max F₁.flatten z hzf
  exact ⟨⟨z - 1, by omega, by omega⟩, hzf⟩

lemma blockWeight_eq_length_filter {B : List ℕ} :
    blockWeight B = (B.filter fun x ↦ decide (x < leader B)).length := by
  cases B with
  | nil => simp [blockWeight_nil]
  | cons a bs => simp [blockWeight_cons, leader_cons, List.countP_eq_length_filter]

lemma flatMap_filter_lt_spec (G : List (List ℕ)) :
    (G.flatMap (fun B ↦ B.filter fun x ↦ decide (x < leader B))).Sublist G.flatten ∧
      (G.flatMap (fun B ↦ B.filter fun x ↦ decide (x < leader B))).length = forestWeight G := by
  induction G with
  | nil => simp [forestWeight_nil]
  | cons B rest ih =>
    rw [List.flatMap_cons, List.flatten_cons, List.length_append, forestWeight_cons,
      blockWeight_eq_length_filter]
    exact ⟨List.filter_sublist.append ih.1, congrArg (_ + ·) ih.2⟩

lemma nodup_flatten_disjoint_idx : ∀ {G : List (List ℕ)}, G.flatten.Nodup →
    ∀ {a b : ℕ} (ha : a < G.length) (hb : b < G.length), a ≠ b → ∀ {y : ℕ}, y ∈ G[a] → y ∉ G[b]
  | [], _, a, _, ha, _, _, _, _ => by cases ha
  | C :: rest, _, 0, 0, _, _, hab, _, _ => absurd rfl hab
  | C :: rest, hnd, 0, b + 1, _, hb, _, y, hy => fun hy' ↦
      (List.nodup_append.mp (List.flatten_cons ▸ hnd)).2.2 y hy y
        (List.mem_flatten.mpr ⟨rest[b]'(Nat.lt_of_succ_lt_succ hb), List.getElem_mem _, hy'⟩) rfl
  | C :: rest, hnd, a + 1, 0, ha, _, _, y, hy => fun hy' ↦
      (List.nodup_append.mp (List.flatten_cons ▸ hnd)).2.2 y hy' y
        (List.mem_flatten.mpr ⟨rest[a]'(Nat.lt_of_succ_lt_succ ha), List.getElem_mem _, hy⟩) rfl
  | C :: rest, hnd, a + 1, b + 1, ha, hb, hab, y, hy =>
      nodup_flatten_disjoint_idx (List.nodup_append.mp (List.flatten_cons ▸ hnd)).2.1
        (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
        (fun h ↦ hab (congrArg Nat.succ h)) hy

lemma validState_suffix_and_revState {L₀ : List ℕ} (hL₀_pw : L₀.Pairwise (· < ·))
    (hL₀_pos : ∀ x ∈ L₀, 1 ≤ x) {q₁ : ℕ} {st : List (List ℕ) × List ℕ × Finset ℕ × List ℕ}
    (hv : IsValidAlgState L₀ q₁ st) :
    ∃ j ≤ st.1.length,
      (∀ u (hu : u < st.1.length), (∀ z ∈ st.1[u]'hu, z ∈ st.2.2.1) ↔ st.1.length - j ≤ u) ∧
      (∀ B ∈ st.1.drop (st.1.length - j), blockWeight B = 0) ∧
      revWeightSum st.1 st.2.1 j = q₁ ∧
      algRevState q₁ st.1 st.2.1 = (st.2.2.1, st.2.2.2) := by
  rcases st with ⟨F₁, v₁, P, L⟩; dsimp only [IsValidAlgState] at hv
  rcases hv with ⟨hBne, hFperm, hvlen, hPsub, hL, hpwL, hminL, hwtP, hsum, _⟩
  have hL₀_nd : L₀.Nodup := hL₀_pw.imp ne_of_lt
  have hFnd : F₁.flatten.Nodup := hFperm.nodup_iff.mpr hL₀_nd
  have hall_iff : ∀ u (hu : u < F₁.length), (∀ z ∈ F₁[u], z ∈ P) ↔ leader F₁[u] ∈ P :=
    fun u hu ↦ ⟨fun h ↦ h _ (leader_mem (hBne _ (List.getElem_mem hu))), fun hlP z hz ↦ by
      by_contra hzP; have hle := hminL F₁[u] (List.getElem_mem hu) z hz; rw [hL] at hle
      exact (splitFilter_idxOf_le_notMem hL₀_pw
        (hFperm.subset (List.mem_flatten.mpr
          ⟨_, List.getElem_mem hu, leader_mem (hBne _ (List.getElem_mem hu))⟩))
        (hFperm.subset (List.mem_flatten.mpr ⟨_, List.getElem_mem hu, hz⟩)) hzP hle).1 hlP⟩
  have hmono : ∀ u₁ u₂ (h₁ : u₁ < F₁.length) (h₂ : u₂ < F₁.length), u₁ < u₂ →
      leader F₁[u₁] ∈ P → leader F₁[u₂] ∈ P := fun u₁ u₂ h₁ h₂ hlt hl₁ ↦ by
    by_contra hl₂
    have hltL : L.idxOf (leader F₁[u₁]) < L.idxOf (leader F₁[u₂]) := by
      have h := List.pairwise_iff_getElem.mp hpwL u₁ u₂
        (by simpa using h₁) (by simpa using h₂) hlt
      simpa [List.getElem_map, ltL_iff] using h
    rw [hL] at hltL
    exact (splitFilter_idxOf_le_notMem hL₀_pw
      (hFperm.subset (List.mem_flatten.mpr
        ⟨_, List.getElem_mem h₁, leader_mem (hBne _ (List.getElem_mem h₁))⟩))
      (hFperm.subset (List.mem_flatten.mpr
        ⟨_, List.getElem_mem h₂, leader_mem (hBne _ (List.getElem_mem h₂))⟩))
      hl₂ (le_of_lt hltL)).1 hl₁
  set j := (F₁.filter fun B ↦ decide (leader B ∈ P)).length
  have hj_le : j ≤ F₁.length := List.length_filter_le _ _
  have hcut : ∀ u (hu : u < F₁.length), leader F₁[u] ∈ P ↔ F₁.length - j ≤ u := by
    have hpart : ∀ (G : List (List ℕ)),
        (∀ a b (ha : a < G.length) (hb : b < G.length), a < b →
          leader G[a] ∈ P → leader G[b] ∈ P) →
        ∀ u (hu : u < G.length),
          leader G[u] ∈ P ↔ G.length - (G.filter fun B ↦ decide (leader B ∈ P)).length ≤ u := by
      intro G; induction G with
      | nil => intro _ u hu; cases hu
      | cons B rest ih =>
        intro hm u hu; by_cases hB : leader B ∈ P
        · have hall_r : ∀ C ∈ rest, leader C ∈ P := fun C hC ↦ by
            rcases List.mem_iff_getElem.mp hC with ⟨k, hk, rfl⟩
            simpa using hm 0 (k + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hk) (Nat.succ_pos _) hB
          simp only [List.filter_cons, hB, decide_true, ↓reduceIte,
            List.filter_eq_self.mpr (fun C hC ↦ decide_eq_true_eq.mpr (hall_r C hC)),
            List.length_cons, Nat.sub_self, Nat.zero_le, iff_true]
          cases u with
          | zero => exact hB
          | succ u => exact hall_r _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hu))
        · simp only [List.filter_cons, hB, decide_false, Bool.false_eq_true, ↓reduceIte]
          have := List.length_filter_le (fun C ↦ decide (leader C ∈ P)) rest
          cases u with
          | zero => simp [hB]; omega
          | succ u =>
            have := ih (fun a b ha hb hab ↦ hm (a + 1) (b + 1)
              (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb) (Nat.succ_lt_succ hab)) u
              (Nat.lt_of_succ_lt_succ hu)
            simp only [List.getElem_cons_succ, List.length_cons]; rw [this]; omega
    exact hpart F₁ hmono
  have hall_cut : ∀ u (hu : u < F₁.length), (∀ z ∈ F₁[u], z ∈ P) ↔ F₁.length - j ≤ u :=
    fun u hu ↦ (hall_iff u hu).trans (hcut u hu)
  have hwt_mem : ∀ B ∈ F₁, ∀ y ∈ B, y < leader B → y ∈ P := fun B hB y hy hlt ↦ by
    by_contra hyP; have hle := hminL B hB y hy; rw [hL] at hle
    have := (splitFilter_idxOf_le_notMem hL₀_pw
      (hFperm.subset (List.mem_flatten.mpr ⟨B, hB, leader_mem (hBne B hB)⟩))
      (hFperm.subset (List.mem_flatten.mpr ⟨B, hB, hy⟩)) hyP hle).2; omega
  have hdrop_wt0 : ∀ B ∈ F₁.drop (F₁.length - j), blockWeight B = 0 := fun B hB ↦ by
    rcases List.mem_iff_getElem.mp hB with ⟨k, hk, rfl⟩
    have hk' : F₁.length - j + k < F₁.length := by simp at hk; omega
    have hBne₀ := hBne _ (List.getElem_mem hk')
    rw [List.getElem_drop, blockWeight_eq_zero_iff_forall_le hBne₀]; intro z hz
    rcases eq_or_ne (leader F₁[F₁.length - j + k]) z with heq | hne
    · exact le_of_eq heq
    · have hlL₀ :=
        hFperm.subset (List.mem_flatten.mpr ⟨_, List.getElem_mem hk', leader_mem hBne₀⟩)
      have hltL : ltL L (leader F₁[F₁.length - j + k]) z := idxOf_lt_of_le_ne
        ((hL ▸ splitFilter_perm hL₀_nd P).symm.subset hlL₀)
        (hminL _ (List.getElem_mem hk') z hz) hne
      rw [hL] at hltL
      exact le_of_lt ((splitFilter_ltL_iff_of_mem hL₀_pw hlL₀
        (hFperm.subset (List.mem_flatten.mpr ⟨_, List.getElem_mem hk', hz⟩))
        ((hcut _ hk').mpr (by omega)) ((hall_cut _ hk').mpr (by omega) z hz)).mp hltL)
  set rawPref :=
    (F₁.take (F₁.length - j)).flatMap (fun B ↦ B.filter fun x ↦ decide (x < leader B))
  set rawSuff := (F₁.drop (F₁.length - j)).flatten
  have hspec := flatMap_filter_lt_spec (F₁.take (F₁.length - j))
  have hFsplit_j : F₁.flatten = (F₁.take (F₁.length - j)).flatten ++ rawSuff := by
    rw [← List.flatten_append, List.take_append_drop]
  have hraw_sub : (rawPref ++ rawSuff).Sublist F₁.flatten :=
    hFsplit_j ▸ hspec.1.append (List.Sublist.refl rawSuff)
  have hraw_mem : ∀ x, x ∈ rawPref ++ rawSuff ↔ x ∈ P := fun x ↦ by
    simp only [List.mem_append, rawPref, rawSuff, List.mem_flatMap, List.mem_filter,
      decide_eq_true_eq, List.mem_flatten]
    refine ⟨fun h ↦ h.elim (fun ⟨B, hB, hxB, hlt⟩ ↦ hwt_mem B (List.take_subset _ _ hB) x hxB hlt)
      fun ⟨B, hB, hxB⟩ ↦ ?_, fun hxP ↦ ?_⟩
    · rcases List.mem_iff_getElem.mp hB with ⟨k, hk, rfl⟩
      have hk' : F₁.length - j + k < F₁.length := by simp at hk; omega
      rw [List.getElem_drop] at hxB; exact (hall_cut _ hk').mpr (by omega) x hxB
    · rcases List.mem_flatten.mp (hFperm.symm.subset (hPsub x hxP)) with ⟨B, hB, hxB⟩
      rcases List.mem_iff_getElem.mp hB with ⟨u, hu, rfl⟩
      by_cases hge : F₁.length - j ≤ u
      · refine Or.inr ⟨F₁[u], ?_, hxB⟩
        rw [show F₁[u] = (F₁.drop (F₁.length - j))[u - (F₁.length - j)]'(by simp; omega) by
          rw [List.getElem_drop]; congr 1; omega]; exact List.getElem_mem _
      · have hnotall : ∃ z ∈ F₁[u], z ∉ P := by
          by_contra hall; push Not at hall; have := (hall_cut u hu).mp hall; omega
        refine Or.inl ⟨F₁[u], ?_, hxB, hwtP _ (List.getElem_mem hu) hnotall x hxB hxP⟩
        rw [show F₁[u] = (F₁.take (F₁.length - j))[u]'(by simp; omega) by rw [List.getElem_take]]
        exact List.getElem_mem _
  have hPcard : P.card = (rawPref ++ rawSuff).length := by
    have hp := (List.perm_ext_iff_of_nodup (hraw_sub.nodup hFnd)
      (Finset.sort_nodup P (· ≤ ·))).mpr fun z ↦ by rw [hraw_mem, Finset.mem_sort]
    rw [hp.length_eq, Finset.length_sort]
  have hrev_eq : revWeightSum F₁ v₁ j = q₁ := by
    rw [revWeightSum, ← hspec.2, show ((F₁.drop (F₁.length - j)).map List.length).sum =
      rawSuff.length by simp [rawSuff, List.length_flatten], ← List.length_append, ← hPcard, hsum]
  have hfind_j : ((List.range (F₁.length + 1)).find? fun j' ↦
      decide (revWeightSum F₁ v₁ j' = q₁)) = some j :=
    find?_range_eq_some_iff.mpr ⟨by omega, decide_eq_true_eq.mpr hrev_eq, fun j' hj' ↦
      decide_eq_false_iff_not.mpr
        (ne_of_lt (hrev_eq ▸ revWeightSum_strictMono hBne v₁ hj' hj_le))⟩
  have hraw_all_eq : F₁.flatMap (fun B ↦ B.filter fun x ↦ decide (x < leader B)) ++ rawSuff =
      rawPref ++ rawSuff := by
    congr 1; conv_lhs => rw [← List.take_append_drop (F₁.length - j) F₁]
    have hnil : (F₁.drop (F₁.length - j)).flatMap
        (fun B ↦ B.filter fun x ↦ decide (x < leader B)) = [] :=
      List.flatMap_eq_nil_iff.mpr fun B hB ↦ by
        rw [← List.length_eq_zero_iff, ← blockWeight_eq_length_filter]; exact hdrop_wt0 B hB
    rw [List.flatMap_append, hnil, List.append_nil]
  have hP_eq : (F₁.flatMap (fun B ↦ B.filter fun x ↦ decide (x < leader B)) ++
      (F₁.drop (F₁.length - j)).flatten).foldr insert (∅ : Finset ℕ) = P := by
    ext z; rw [hraw_all_eq, mem_foldr_insert_iff, hraw_mem]
  refine ⟨j, hj_le, hall_cut, hdrop_wt0, hrev_eq, ?_⟩; dsimp only [algRevState]
  rw [hfind_j, Option.getD_some, hP_eq, sortedForestElems_eq hL₀_pw hL₀_pos hFperm, hL]

/-! ### Concrete verification of worked examples -/

/-- Step-by-step verification of the processing algorithm and $\phi$ on
`([[1, 6, 2], [3, 7, 5], [4]], [2, 1, 0], ∅)` for `s = 7` (Example 3.2). -/
theorem example_alg_empty :
    let x : List (List ℕ) × List ℕ × Finset ℕ := ([[1, 6, 2], [3, 7, 5], [4]], [2, 1, 0], ∅)
    let st₀ := algInitState 7 x
    algIter 0 st₀ = ([[1, 6, 2], [3, 7, 5], [4]], [2, 1, 0], ∅, [1, 2, 3, 4, 5, 6, 7]) ∧
      algIter 1 st₀ = ([[2, 7, 3], [4, 1, 6], [5]], [1, 1, 0], {1}, [2, 3, 4, 5, 6, 7, 1]) ∧
      algIter 2 st₀ = ([[3, 1, 4], [5, 2, 7], [6]], [0, 1, 0], {1, 2}, [3, 4, 5, 6, 7, 1, 2]) ∧
      algIter 3 st₀ =
        ([[3, 1, 4], [6, 5, 2], [7]], [0, 0, 0], {1, 2, 5}, [3, 4, 6, 7, 1, 2, 5]) ∧
      phiMap 7 x = ([[3, 1, 4], [6, 5, 2], [7]], [0, 0, 0], ∅) := by
  dsimp only
  have h0 : algInitState 7 ([[1, 6, 2], [3, 7, 5], [4]], [2, 1, 0], ∅) =
      ([[1, 6, 2], [3, 7, 5], [4]], [2, 1, 0], ∅, [1, 2, 3, 4, 5, 6, 7]) := by
    simp only [algInitState, initOrderList, nonDistPart_def]; decide
  have hd : distPart [[1, 6, 2], [3, 7, 5], [4]] ∅ = [] := by simp [distPart_def]
  have hr : (nonDistPart [[1, 6, 2], [3, 7, 5], [4]] ∅).length = 3 := by simp [nonDistPart_def]
  rw [phiMap_def, h0]
  simp only [hd, hr, algRun, List.sum_cons, List.sum_nil, Nat.add_zero, algIter_succ,
    algIter_zero, algStep, algActiveIdx, isActiveBlock, funext leader_def]
  decide

/-- Step-by-step verification of the processing algorithm and $\phi$ on
`([[1, 5, 3], [2], [4, 7], [8], [6]], [2, 2, 1, 0, 1], {6, 8})` for `s = 8`
(Example 3.3 `\label{ex:68}`). -/
theorem example_alg_68 :
    let x : List (List ℕ) × List ℕ × Finset ℕ :=
      ([[1, 5, 3], [2], [4, 7], [8], [6]], [2, 2, 1, 0, 1], {6, 8})
    let st₀ := algInitState 8 x
    algIter 0 st₀ = ([[1, 5, 3], [2], [4, 7]], [2, 2, 1], ∅, [1, 2, 3, 4, 5, 7]) ∧
      algIter 1 st₀ = ([[2, 7, 4], [3], [5, 1]], [1, 2, 1], {1}, [2, 3, 4, 5, 7, 1]) ∧
      algIter 2 st₀ = ([[3, 1, 5], [4], [7, 2]], [0, 2, 1], {1, 2}, [3, 4, 5, 7, 1, 2]) ∧
      algIter 3 st₀ = ([[3, 1, 5], [7], [2, 4]], [0, 1, 1], {1, 2, 4}, [3, 5, 7, 1, 2, 4]) ∧
      algIter 4 st₀ = ([[3, 1, 5], [2], [4, 7]], [0, 0, 1], {1, 2, 4, 7}, [3, 5, 1, 2, 4, 7]) ∧
      phiMap 8 x = ([[3, 1, 5], [2], [4, 7], [8], [6]], [0, 0, 1, 0, 1], {6, 8}) := by
  dsimp only
  have h0 : algInitState 8 ([[1, 5, 3], [2], [4, 7], [8], [6]], [2, 2, 1, 0, 1], {6, 8}) =
      ([[1, 5, 3], [2], [4, 7]], [2, 2, 1], ∅, [1, 2, 3, 4, 5, 7]) := by
    simp only [algInitState, initOrderList, nonDistPart_def]; decide
  have h1 : algStep ([[1, 5, 3], [2], [4, 7]], [2, 2, 1], ∅, [1, 2, 3, 4, 5, 7]) =
      ([[2, 7, 4], [3], [5, 1]], [1, 2, 1], {1}, [2, 3, 4, 5, 7, 1]) := by
    simp only [algStep, algActiveIdx, isActiveBlock, funext leader_def]; decide
  have h2 : algStep ([[2, 7, 4], [3], [5, 1]], [1, 2, 1], {1}, [2, 3, 4, 5, 7, 1]) =
      ([[3, 1, 5], [4], [7, 2]], [0, 2, 1], {1, 2}, [3, 4, 5, 7, 1, 2]) := by
    simp only [algStep, algActiveIdx, isActiveBlock, funext leader_def]; decide
  have h3 : algStep ([[3, 1, 5], [4], [7, 2]], [0, 2, 1], {1, 2}, [3, 4, 5, 7, 1, 2]) =
      ([[3, 1, 5], [7], [2, 4]], [0, 1, 1], {1, 2, 4}, [3, 5, 7, 1, 2, 4]) := by
    simp only [algStep, algActiveIdx, isActiveBlock, funext leader_def]; decide
  have h4 : algStep ([[3, 1, 5], [7], [2, 4]], [0, 1, 1], {1, 2, 4}, [3, 5, 7, 1, 2, 4]) =
      ([[3, 1, 5], [2], [4, 7]], [0, 0, 1], {1, 2, 4, 7}, [3, 5, 1, 2, 4, 7]) := by
    simp only [algStep, algActiveIdx, isActiveBlock, funext leader_def]; decide
  have h5 : algStep ([[3, 1, 5], [2], [4, 7]], [0, 0, 1], {1, 2, 4, 7}, [3, 5, 1, 2, 4, 7]) =
      ([[3, 1, 5], [2], [4, 7]], [0, 0, 1], {1, 2, 4, 7}, [3, 5, 1, 2, 4, 7]) := by
    simp only [algStep, algActiveIdx, isActiveBlock, funext leader_def]; decide
  have hd : distPart [[1, 5, 3], [2], [4, 7], [8], [6]] {6, 8} = [[8], [6]] := by
    simp only [distPart_def]; decide
  have hr : (nonDistPart [[1, 5, 3], [2], [4, 7], [8], [6]] {6, 8}).length = 3 := by
    simp only [nonDistPart_def]; decide
  rw [phiMap_def, h0]
  simp only [hd, hr, algRun, List.sum_cons, List.sum_nil, Nat.add_zero, algIter_succ,
    algIter_zero, h1, h2, h3, h4, h5]
  decide

/-- Step-by-step verification of the reverse iteration recovering
`([[1, 7, 2], [3, 8, 4], [5], [6]], [2, 0, 2, 1])` from
`([[3, 1, 4], [5, 2, 6], [7], [8]], [0, 0, 0, 1])` at weight `q₁ = 5` (Example 3.8). -/
theorem example_reverse_iteration :
    let fv₀ : List (List ℕ) × List ℕ := ([[3, 1, 4], [5, 2, 6], [7], [8]], [0, 0, 0, 1])
    let s₁ := algRevIter 5 1 fv₀; let s₂ := algRevIter 5 2 fv₀
    let s₃ := algRevIter 5 3 fv₀; let s₄ := algRevIter 5 4 fv₀
    algRevState 5 fv₀.1 fv₀.2 = ({1, 2, 7, 8}, [3, 4, 5, 6, 1, 2, 7, 8]) ∧
      s₁ = ([[3, 1, 4], [5, 2, 6], [8], [7]], [0, 0, 1, 1]) ∧
      algRevState 5 s₁.1 s₁.2 = ({1, 2, 7}, [3, 4, 5, 6, 8, 1, 2, 7]) ∧
      s₂ = ([[3, 1, 4], [5, 2, 6], [7], [8]], [0, 0, 2, 1]) ∧
      algRevState 5 s₂.1 s₂.2 = ({1, 2}, [3, 4, 5, 6, 7, 8, 1, 2]) ∧
      s₃ = ([[2, 8, 3], [4, 1, 5], [6], [7]], [1, 0, 2, 1]) ∧
      algRevState 5 s₃.1 s₃.2 = ({1}, [2, 3, 4, 5, 6, 7, 8, 1]) ∧
      s₄ = ([[1, 7, 2], [3, 8, 4], [5], [6]], [2, 0, 2, 1]) ∧
      algRevState 5 s₄.1 s₄.2 = (∅, [1, 2, 3, 4, 5, 6, 7, 8]) ∧
      algRevRun 5 fv₀ = ([[1, 7, 2], [3, 8, 4], [5], [6]], [2, 0, 2, 1]) := by
  dsimp only
  simp only [algRevRun, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add, Nat.reduceSub,
    algRevIter_succ, algRevIter_zero, algRevStep, algRevState, sortedForestElems,
    revWeightSum, funext leader_def, funext forestWeight_def, funext blockWeight_def]
  decide

end Papers.arxiv_2311_01640
