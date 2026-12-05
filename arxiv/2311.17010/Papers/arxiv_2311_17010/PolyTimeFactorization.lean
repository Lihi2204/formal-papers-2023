module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.Factorization
public import Papers.arxiv_2311_17010.PolyTimeBasic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Euler Circuits and `4`-Regular Graph Factorization

Certifies `Turing.MultiTapeTM.ComputableInPolyTime` for Hierholzer's Euler-circuit algorithm
(`Cslib.Algorithms.Lean.Euler.eulerCircuit`), sub-`4`-regular padding (`padTo4Regular`,
`Appendix~\ref{sec:deg4}`), multigraph `4`-regular factorization (`decompose4RegularList`), and
simple-graph `4`-regular factorization on adjacency tables
(**Corollary (`cor:4regularFactorization`)**, `main.tex:187-189`).

## Main definitions

* `Papers.arxiv_2311_17010.adjTableToEdgeList`, `edgeListToAdjTable`,
  `decompose4RegularAdjTable`: polynomial-time adjacency-matrix `4`-regular factorization.

## Main results

* `Papers.arxiv_2311_17010.computableInPolyTime_eulerCircuit`,
  `computableInPolyTime_decompose4RegularList`, `computableInPolyTime_padTo4Regular`.
* `Papers.arxiv_2311_17010.corollary_4regularFactorization_polyTime`:
  **Corollary (`cor:4regularFactorization`, `main.tex:187-189`)** with a verified
  `ComputableInPolyTime` certificate on adjacency tables.
-/

public section

namespace Papers.arxiv_2311_17010

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Algorithms.Lean.Euler

/-! ### Polynomial-Time Hierholzer Euler Circuit (`eulerCircuit`) -/

private def walkFromIterStep (st : List ℕ × List (ℕ × ℕ) × ℕ) :
    List ℕ × List (ℕ × ℕ) × ℕ :=
  let (revWalk, rem, u) := st
  match rem.find? (touches u) with
  | none => (revWalk, rem, u)
  | some e => (u :: revWalk, rem.erase e, other u e)

private lemma walkFromIterStep_eq (fuel : ℕ) (H : List (ℕ × ℕ)) (u : ℕ) (acc : List ℕ) :
    let r := walkFromIterStep^[fuel] (acc, H, u)
    (r.1.reverse ++ [r.2.2], r.2.1) =
      (acc.reverse ++ (walkFrom fuel H u).1, (walkFrom fuel H u).2) := by
  induction fuel generalizing H u acc with
  | zero => simp [walkFrom]
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    simp only [walkFromIterStep, walkFrom]
    cases hf : H.find? (touches u) with
    | none =>
      have hfix : ∀ k, walkFromIterStep^[k] (acc, H, u) = (acc, H, u) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply, walkFromIterStep, hf]; exact ihk
      rw [hfix fuel]
    | some e =>
      have ih' := ih (H.erase e) (other u e) (u :: acc)
      simpa [List.append_assoc] using ih'

private theorem computableInPolyTime_touches :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => touches p.1 p.2)
      (encPair encUnary encEdge) encBool := by
  unfold touches
  exact bool_or.comp
    ((unary_eq' (fst encUnary encEdge) ((fst encUnary encUnary).comp (snd encUnary encEdge))).prod
      (unary_eq' (fst encUnary encEdge) ((snd encUnary encUnary).comp (snd encUnary encEdge))))

private theorem computableInPolyTime_other :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => other p.1 p.2)
      (encPair encUnary encEdge) encUnary := by
  have h := ite
    (unary_eq' (fst encUnary encEdge) ((fst encUnary encUnary).comp (snd encUnary encEdge)))
    ((snd encUnary encUnary).comp (snd encUnary encEdge))
    ((fst encUnary encUnary).comp (snd encUnary encEdge))
  have hEq : (fun p : ℕ × ℕ × ℕ =>
      if decide (p.1 = p.2.1) = true then p.2.2 else p.2.1) = fun p => other p.1 p.2 := by
    funext p; simp [other]
  dsimp only [Function.comp_def] at h
  rwa [hEq] at h

/-- `walkFrom` from `Cslib.Algorithms.Lean.Euler.Circuit` is computable in polynomial time. -/
theorem computableInPolyTime_walkFrom :
    ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => walkFrom p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encEdgeList) encUnary)
      (encPair (encList encUnary) encEdgeList) := by
  let encIn := encPair (encPair encUnary encEdgeList) encUnary
  let encSt : List ℕ × List (ℕ × ℕ) × ℕ ↪ List Bool :=
    encPair (encList encUnary) (encPair encEdgeList encUnary)
  have hstep : ComputableInPolyTime walkFromIterStep encSt encSt := by
    have hrem : ComputableInPolyTime (fun st : List ℕ × List (ℕ × ℕ) × ℕ => st.2.1)
        encSt encEdgeList :=
      (fst encEdgeList encUnary).comp (snd (encList encUnary) (encPair encEdgeList encUnary))
    have hu : ComputableInPolyTime (fun st : List ℕ × List (ℕ × ℕ) × ℕ => st.2.2)
        encSt encUnary :=
      (snd encEdgeList encUnary).comp (snd (encList encUnary) (encPair encEdgeList encUnary))
    have hw : ComputableInPolyTime (fun st : List ℕ × List (ℕ × ℕ) × ℕ => st.1)
        encSt (encList encUnary) :=
      fst (encList encUnary) (encPair encEdgeList encUnary)
    have hfind : ComputableInPolyTime
        (fun st : List ℕ × List (ℕ × ℕ) × ℕ => st.2.1.find? (touches st.2.2))
        encSt (encOption encEdge) :=
      findWithInput hrem
        (computableInPolyTime_touches.comp ((hu.comp (fst encSt encEdge)).prod (snd encSt encEdge)))
    have hbody : ComputableInPolyTime
        (fun p : (List ℕ × List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
          (p.1.2.2 :: p.1.1, p.1.2.1.erase p.2, other p.1.2.2 p.2))
        (encPair encSt encEdge) encSt := by
      have hb := (cons' (hu.comp (fst encSt encEdge)) (hw.comp (fst encSt encEdge))).prod
        ((computableInPolyTime_listErase (hrem.comp (fst encSt encEdge)) (snd encSt encEdge)).prod
          (computableInPolyTime_other.comp
            ((hu.comp (fst encSt encEdge)).prod (snd encSt encEdge))))
      simpa only [Function.comp_def] using hb
    have h := optionElimWithInput
      (body := fun st e => (st.2.2 :: st.1, st.2.1.erase e, other st.2.2 e))
      hfind id' hbody
    have hEq : (fun st : List ℕ × List (ℕ × ℕ) × ℕ =>
        (st.2.1.find? (touches st.2.2)).elim st fun e =>
          (st.2.2 :: st.1, st.2.1.erase e, other st.2.2 e)) = walkFromIterStep := by
      funext ⟨rw0, rem, u⟩; unfold walkFromIterStep; dsimp only
      cases rem.find? (touches u) <;> rfl
    rwa [hEq] at h
  let inv : ((ℕ × List (ℕ × ℕ)) × ℕ) → ℕ → (List ℕ × List (ℕ × ℕ) × ℕ) → Prop :=
    fun p _ st =>
      st.1.length + st.2.1.length ≤ p.1.2.length ∧
      (∀ x ∈ st.1, x ≤ (encIn p).length) ∧
      (∀ e ∈ st.2.1, e.1 ≤ (encIn p).length ∧ e.2 ≤ (encIn p).length) ∧
      st.2.2 ≤ (encIn p).length
  have hB_in : ∀ p : (ℕ × List (ℕ × ℕ)) × ℕ,
      let L := (encIn p).length
      p.1.2.length ≤ L ∧ p.2 ≤ L ∧ ∀ e ∈ p.1.2, e.1 ≤ L ∧ e.2 ≤ L := by
    intro ⟨⟨fuel, H⟩, u⟩
    have hL1 : (encEdgeList H).length ≤ (encIn ((fuel, H), u)).length := by
      simp only [encIn, length_encPair]; omega
    have huL : u ≤ (encIn ((fuel, H), u)).length := by
      simp only [encIn, length_encPair, encUnary_apply, List.length_replicate]; omega
    refine ⟨(SizedListEncoding.length_le (encA := encEdge) H).trans hL1, huL, fun e he => ?_⟩
    have heL : (encEdge e).length ≤ (encEdgeList H).length :=
      SizedListEncoding.length_elem_le (encA := encEdge) H e he
    simp only [encEdge_apply, length_encPair, encUnary_apply, List.length_replicate] at heL
    omega
  have hcount : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1.1) encIn encUnary :=
    (fst encUnary encEdgeList).comp (fst (encPair encUnary encEdgeList) encUnary)
  have hinit : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => ([], p.1.2, p.2))
      encIn encSt :=
    (const []).prod (((snd encUnary encEdgeList).comp
      (fst (encPair encUnary encEdgeList) encUnary)).prod
      (snd (encPair encUnary encEdgeList) encUnary))
  have hiter := iterate_spec (encIn := encIn) (encState := encSt)
    (count := fun p => p.1.1) (init := fun p => ([], p.1.2, p.2))
    (step := walkFromIterStep) hcount hinit hstep inv
    (fun p => ⟨by simp, by simp, (hB_in p).2.2, (hB_in p).2.1⟩)
    (fun p _ st _ hst => by
      obtain ⟨hlen, hw, hrem, hu⟩ := hst
      simp only [walkFromIterStep]
      cases hf : st.2.1.find? (touches st.2.2) with
      | none => exact ⟨hlen, hw, hrem, hu⟩
      | some e =>
        dsimp only
        have he := List.mem_of_find?_eq_some hf
        have hlen_e := List.length_erase_of_mem he
        have hpos := List.length_pos_of_mem he
        refine ⟨by simp only [List.length_cons, hlen_e]; omega, fun x hx => ?_,
          fun f hf' => hrem f (List.mem_of_mem_erase hf'), ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hxt
          · exact hu
          · exact hw x hxt
        · unfold other; split_ifs <;> [exact (hrem e he).2; exact (hrem e he).1])
    (size := fun p =>
      let L := (encIn p).length
      2 * (L * (2 * L + 1)) + 1 + (2 * (L * (2 * (3 * L + 1) + 1)) + 1 + L))
    (by
      dsimp only
      refine PolyBounded.of_forall_le 30 3 fun p => ?_
      set L := (encIn p).length
      have hpow : (L + 1) ^ 3 = L ^ 3 + 3 * L ^ 2 + 3 * L + 1 := by ring
      nlinarith)
    (fun p _ st _ hst => by
      obtain ⟨hlen, hw, hrem, hu⟩ := hst
      have hHle := (hB_in p).1
      set L := (encIn p).length
      have h1 := length_encList_unary_le st.1 L L (by omega) hw
      have h2 := length_encEdgeList_le st.2.1 L L (by omega) hrem
      simp only [encSt, length_encPair, encUnary_apply, List.length_replicate]
      omega)
  have hfin : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
      let r := walkFromIterStep^[p.1.1] ([], p.1.2, p.2)
      (r.1.reverse ++ [r.2.2], r.2.1))
      encIn (encPair (encList encUnary) encEdgeList) := by
    have h1 := hiter.1
    have hfst : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
        (walkFromIterStep^[p.1.1] ([], p.1.2, p.2)).1) encIn (encList encUnary) :=
      (fst (encList encUnary) (encPair encEdgeList encUnary)).comp h1
    have hrem : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
        (walkFromIterStep^[p.1.1] ([], p.1.2, p.2)).2.1) encIn encEdgeList :=
      (fst encEdgeList encUnary).comp
        ((snd (encList encUnary) (encPair encEdgeList encUnary)).comp h1)
    have hu : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
        (walkFromIterStep^[p.1.1] ([], p.1.2, p.2)).2.2) encIn encUnary :=
      (snd encEdgeList encUnary).comp
        ((snd (encList encUnary) (encPair encEdgeList encUnary)).comp h1)
    exact (listAppend' (listReverseWithInput hfst) (cons' hu (const []))).prod hrem
  have hEq : (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
      let r := walkFromIterStep^[p.1.1] ([], p.1.2, p.2)
      (r.1.reverse ++ [r.2.2], r.2.1)) =
      fun p : (ℕ × List (ℕ × ℕ)) × ℕ => walkFrom p.1.1 p.1.2 p.2 := by
    funext ⟨⟨fuel, H⟩, u⟩
    simpa using walkFromIterStep_eq fuel H u []
  rwa [hEq] at hfin

/-- `splice` from `Cslib.Algorithms.Lean.Euler.Circuit` is computable in polynomial time. -/
theorem computableInPolyTime_splice :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => splice p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) (encList encUnary) := by
  let encIn := encPair (encPair encUnary (encList encUnary)) (encList encUnary)
  have hx : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.1) encIn encUnary :=
    (fst encUnary (encList encUnary)).comp
      (fst (encPair encUnary (encList encUnary)) (encList encUnary))
  have hc : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.2)
      encIn (encList encUnary) :=
    (snd encUnary (encList encUnary)).comp
      (fst (encPair encUnary (encList encUnary)) (encList encUnary))
  have hw : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.2)
      encIn (encList encUnary) :=
    snd (encPair encUnary (encList encUnary)) (encList encUnary)
  have hfind : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ =>
      p.2.zipIdx.find? fun q => q.1 == p.1.1)
      encIn (encOption (encPair encUnary encUnary)) :=
    findWithInput ((zipIdx encUnary).comp hw)
      (unary_beq ((fst encUnary encUnary).comp (snd encIn _)) (hx.comp (fst encIn _)))
  have helim : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ =>
      (p.2.zipIdx.find? fun q => q.1 == p.1.1).elim p.2 fun q =>
        p.2.take q.2 ++ p.1.2 ++ p.2.drop (q.2 + 1))
      encIn (encList encUnary) :=
    optionElimWithInput hfind hw
      (listAppend'
        (listAppend'
          (listTakeWithInput (hw.comp (fst encIn _)) ((snd encUnary encUnary).comp (snd encIn _)))
          (hc.comp (fst encIn _)))
        (listDropWithInput (hw.comp (fst encIn _))
          (unary_succ.comp ((snd encUnary encUnary).comp (snd encIn _)))))
  have hEq : (fun p : (ℕ × List ℕ) × List ℕ =>
      (p.2.zipIdx.find? fun q => q.1 == p.1.1).elim p.2 fun q =>
        p.2.take q.2 ++ p.1.2 ++ p.2.drop (q.2 + 1)) =
      fun p : (ℕ × List ℕ) × List ℕ => splice p.1.1 p.1.2 p.2 := by
    funext ⟨⟨x, c⟩, w⟩
    have haux : ∀ (l : List ℕ) (k : ℕ),
        ((l.zipIdx k).find? fun q => q.1 == x).elim l (fun q =>
          l.take (q.2 - k) ++ c ++ l.drop (q.2 - k + 1)) = splice x c l := by
      intro l
      induction l with
      | nil => intro k; simp [splice]
      | cons a t ih =>
        intro k
        simp only [List.zipIdx_cons, List.find?_cons, splice]
        by_cases hax : a = x
        · subst hax
          simp only [beq_self_eq_true, Option.elim_some, Nat.sub_self, List.take_zero,
            List.nil_append, List.drop_succ_cons, List.drop_zero, ↓reduceIte]
        · have hbeq : (a == x) = false := beq_false_of_ne hax
          simp only [hbeq, hax, ↓reduceIte]
          have ihk := ih (k + 1)
          cases hf : (t.zipIdx (k + 1)).find? (fun q => q.1 == x) with
          | none =>
            simp only [hf, Option.elim_none] at ihk ⊢
            exact congrArg (a :: ·) ihk
          | some q =>
            have hmem := List.mem_of_find?_eq_some hf
            have hge : k + 1 ≤ q.2 := by
              obtain ⟨i, hi, hq⟩ := List.getElem_of_mem hmem
              have hq2 := congrArg Prod.snd hq
              simp only [List.getElem_zipIdx] at hq2
              omega
            simp only [hf, Option.elim_some] at ihk ⊢
            have hsub : q.2 - k = (q.2 - (k + 1)) + 1 := by omega
            rw [hsub, List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.cons_append,
              ihk]
    simpa using haux w 0
  rwa [hEq] at helim

private def eulerLoopStep (st : List ℕ × List (ℕ × ℕ)) : List ℕ × List (ℕ × ℕ) :=
  let (w, R) := st
  match w.find? (fun x => R.any (touches x)) with
  | none => (w, R)
  | some x =>
    let r := walkFrom R.length R x
    (splice x r.1 w, r.2)

private lemma eulerLoopStep_iter_eq (fuel : ℕ) (w : List ℕ) (R : List (ℕ × ℕ)) :
    (eulerLoopStep^[fuel] (w, R)).1 = eulerLoop fuel w R := by
  induction fuel generalizing w R with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    simp only [eulerLoopStep, eulerLoop]
    cases hf : w.find? (fun x => R.any (touches x)) with
    | none =>
      have hfix : ∀ k, eulerLoopStep^[k] (w, R) = (w, R) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply, eulerLoopStep, hf]; exact ihk
      rw [hfix fuel]
    | some x => exact ih _ _

private lemma walkFrom_bounds (fuel : ℕ) (H : List (ℕ × ℕ)) (u B : ℕ)
    (hu : u ≤ B) (hH : ∀ e ∈ H, e.1 ≤ B ∧ e.2 ≤ B) :
    (walkFrom fuel H u).1.length + (walkFrom fuel H u).2.length ≤ H.length + 1 ∧
    (∀ x ∈ (walkFrom fuel H u).1, x ≤ B) ∧
    (∀ e ∈ (walkFrom fuel H u).2, e.1 ≤ B ∧ e.2 ≤ B) := by
  induction fuel generalizing H u with
  | zero =>
    refine ⟨by simp [walkFrom]; omega, fun x hx => ?_, hH⟩
    simp only [walkFrom, List.mem_singleton] at hx; rw [hx]; exact hu
  | succ fuel ih =>
    simp only [walkFrom]
    cases hf : H.find? (touches u) with
    | none =>
      dsimp only
      refine ⟨by simp; omega, fun x hx => ?_, hH⟩
      simp only [List.mem_singleton] at hx; rw [hx]; exact hu
    | some e =>
      dsimp only
      have he := List.mem_of_find?_eq_some hf
      have hoth : other u e ≤ B := by
        unfold other; split_ifs <;> [exact (hH e he).2; exact (hH e he).1]
      have ⟨h1, h2, h3⟩ := ih (H.erase e) (other u e) hoth
        (fun f hf' => hH f (List.mem_of_mem_erase hf'))
      have hlen_e := List.length_erase_of_mem he
      have hpos := List.length_pos_of_mem he
      refine ⟨by simp only [List.length_cons]; omega, fun x hx => ?_, h3⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hu
      · exact h2 x hxt

private lemma splice_bounds (x : ℕ) (c w : List ℕ) (B : ℕ)
    (hc : ∀ y ∈ c, y ≤ B) (hw : ∀ y ∈ w, y ≤ B) :
    (splice x c w).length ≤ w.length + c.length ∧ ∀ y ∈ splice x c w, y ≤ B := by
  induction w with
  | nil => simp [splice]
  | cons a t ih =>
    simp only [splice]
    split_ifs
    · refine ⟨by simp; omega, fun y hy => ?_⟩
      rcases List.mem_append.mp hy with h1 | h2
      · exact hc y h1
      · exact hw y (List.mem_cons_of_mem a h2)
    · have ⟨h1, h2⟩ := ih (fun y hy => hw y (List.mem_cons_of_mem a hy))
      refine ⟨by simp; omega, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | ht
      · exact hw y List.mem_cons_self
      · exact h2 y ht

/-- `eulerLoop` from `Cslib.Algorithms.Lean.Euler.Circuit` is computable in polynomial time. -/
theorem computableInPolyTime_eulerLoop :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List (ℕ × ℕ) => eulerLoop p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) encEdgeList) (encList encUnary) := by
  let encIn := encPair (encPair encUnary (encList encUnary)) encEdgeList
  let encSt : List ℕ × List (ℕ × ℕ) ↪ List Bool := encPair (encList encUnary) encEdgeList
  have hstep : ComputableInPolyTime eulerLoopStep encSt encSt := by
    have hw : ComputableInPolyTime (fun st : List ℕ × List (ℕ × ℕ) => st.1)
        encSt (encList encUnary) := fst (encList encUnary) encEdgeList
    have hR : ComputableInPolyTime (fun st : List ℕ × List (ℕ × ℕ) => st.2)
        encSt encEdgeList := snd (encList encUnary) encEdgeList
    have hfind : ComputableInPolyTime
        (fun st : List ℕ × List (ℕ × ℕ) => st.1.find? fun x => st.2.any (touches x))
        encSt (encOption encUnary) :=
      findWithInput hw
        (anyWithInput (hR.comp (fst encSt encUnary))
          (computableInPolyTime_touches.comp
            (((snd encSt encUnary).comp (fst (encPair encSt encUnary) encEdge)).prod
              (snd (encPair encSt encUnary) encEdge))))
    have hR' : ComputableInPolyTime (fun q : (List ℕ × List (ℕ × ℕ)) × ℕ => q.1.2)
        (encPair encSt encUnary) encEdgeList := hR.comp (fst encSt encUnary)
    have hw' : ComputableInPolyTime (fun q : (List ℕ × List (ℕ × ℕ)) × ℕ => q.1.1)
        (encPair encSt encUnary) (encList encUnary) := hw.comp (fst encSt encUnary)
    have hx' : ComputableInPolyTime (fun q : (List ℕ × List (ℕ × ℕ)) × ℕ => q.2)
        (encPair encSt encUnary) encUnary := snd encSt encUnary
    have hwf : ComputableInPolyTime
        (fun q : (List ℕ × List (ℕ × ℕ)) × ℕ => walkFrom q.1.2.length q.1.2 q.2)
        (encPair encSt encUnary) (encPair (encList encUnary) encEdgeList) :=
      computableInPolyTime_walkFrom.comp
        ((((length_list encEdge).comp hR').prod hR').prod hx')
    have hbody : ComputableInPolyTime
        (fun q : (List ℕ × List (ℕ × ℕ)) × ℕ =>
          (splice q.2 (walkFrom q.1.2.length q.1.2 q.2).1 q.1.1,
           (walkFrom q.1.2.length q.1.2 q.2).2))
        (encPair encSt encUnary) encSt := by
      have hb := (computableInPolyTime_splice.comp ((hx'.prod hwf.fst').prod hw')).prod hwf.snd'
      simpa only [Function.comp_def] using hb
    have h := optionElimWithInput
      (body := fun st x =>
        (splice x (walkFrom st.2.length st.2 x).1 st.1, (walkFrom st.2.length st.2 x).2))
      hfind id' hbody
    have hEq : (fun st : List ℕ × List (ℕ × ℕ) =>
        (st.1.find? fun x => st.2.any (touches x)).elim st fun x =>
          (splice x (walkFrom st.2.length st.2 x).1 st.1,
           (walkFrom st.2.length st.2 x).2)) = eulerLoopStep := by
      funext ⟨w, R⟩; unfold eulerLoopStep; dsimp only
      cases w.find? (fun x => R.any (touches x)) <;> rfl
    rwa [hEq] at h
  let inv : ((ℕ × List ℕ) × List (ℕ × ℕ)) → ℕ → (List ℕ × List (ℕ × ℕ)) → Prop :=
    fun p i st =>
      let L := (encIn p).length
      st.1.length + st.2.length ≤ p.1.2.length + p.2.length + i ∧
      (∀ x ∈ st.1, x ≤ L) ∧
      (∀ e ∈ st.2, e.1 ≤ L ∧ e.2 ≤ L)
  have hB_in : ∀ p : (ℕ × List ℕ) × List (ℕ × ℕ),
      let L := (encIn p).length
      p.1.1 ≤ L ∧ p.1.2.length ≤ L ∧ p.2.length ≤ L ∧
      (∀ x ∈ p.1.2, x ≤ L) ∧ (∀ e ∈ p.2, e.1 ≤ L ∧ e.2 ≤ L) := by
    intro ⟨⟨fuel, w⟩, R⟩
    have hfL : fuel ≤ (encIn ((fuel, w), R)).length := by
      simp only [encIn, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hwL : (encList encUnary w).length ≤ (encIn ((fuel, w), R)).length := by
      simp only [encIn, length_encPair]; omega
    have hRL : (encEdgeList R).length ≤ (encIn ((fuel, w), R)).length := by
      simp only [encIn, length_encPair]; omega
    refine ⟨hfL, (SizedListEncoding.length_le (encA := encUnary) w).trans hwL,
      (SizedListEncoding.length_le (encA := encEdge) R).trans hRL, fun x hx => ?_, fun e he => ?_⟩
    · have := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary) w x hx
      simp only [encUnary_apply, List.length_replicate] at this; omega
    · have := SizedListEncoding.length_elem_le (encA := encEdge) (encL := encEdgeList) R e he
      simp only [encEdge_apply, length_encPair, encUnary_apply, List.length_replicate] at this
      omega
  have hcount : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List (ℕ × ℕ) => p.1.1)
      encIn encUnary :=
    (fst encUnary (encList encUnary)).comp (fst (encPair encUnary (encList encUnary)) encEdgeList)
  have hinit : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List (ℕ × ℕ) => (p.1.2, p.2))
      encIn encSt :=
    ((snd encUnary (encList encUnary)).comp
      (fst (encPair encUnary (encList encUnary)) encEdgeList)).prod
      (snd (encPair encUnary (encList encUnary)) encEdgeList)
  have hiter := iterate_spec (encIn := encIn) (encState := encSt)
    (count := fun p => p.1.1) (init := fun p => (p.1.2, p.2))
    (step := eulerLoopStep) hcount hinit hstep inv
    (fun p => ⟨by simp, (hB_in p).2.2.2.1, (hB_in p).2.2.2.2⟩)
    (fun p i st _ hst => by
      obtain ⟨hlen, hw, hR⟩ := hst
      simp only [eulerLoopStep]
      cases hf : st.1.find? (fun x => st.2.any (touches x)) with
      | none => dsimp only; exact ⟨by dsimp only; omega, hw, hR⟩
      | some x =>
        dsimp only
        have hx := hw x (List.mem_of_find?_eq_some hf)
        have ⟨hwb1, hwb2, hwb3⟩ := walkFrom_bounds st.2.length st.2 x _ hx hR
        have ⟨hsp1, hsp2⟩ := splice_bounds x _ st.1 _ hwb2 hw
        exact ⟨by dsimp only; omega, hsp2, hwb3⟩)
    (size := fun p =>
      let L := (encIn p).length
      2 * ((3 * L) * (2 * L + 1)) + 1 + (3 * L) * (2 * (3 * L + 1) + 1))
    (by
      dsimp only
      refine PolyBounded.of_forall_le 40 3 fun p => ?_
      set L := (encIn p).length
      have hpow : (L + 1) ^ 3 = L ^ 3 + 3 * L ^ 2 + 3 * L + 1 := by ring
      nlinarith)
    (fun p i st hi hst => by
      obtain ⟨hlen, hw, hR⟩ := hst
      have ⟨hfL, hwL, hRL, _, _⟩ := hB_in p
      set L := (encIn p).length
      have h1 := length_encList_unary_le st.1 (3 * L) L (by omega) hw
      have h2 := length_encEdgeList_le st.2 (3 * L) L (by omega) hR
      simp only [encSt, length_encPair]
      omega)
  have hfin := hiter.1.fst'
  have hEq : (fun p : (ℕ × List ℕ) × List (ℕ × ℕ) => (eulerLoopStep^[p.1.1] (p.1.2, p.2)).1) =
      fun p : (ℕ × List ℕ) × List (ℕ × ℕ) => eulerLoop p.1.1 p.1.2 p.2 := by
    funext ⟨⟨fuel, w⟩, R⟩; exact eulerLoopStep_iter_eq fuel w R
  rwa [hEq] at hfin

/-- Hierholzer's algorithm `Cslib.Algorithms.Lean.Euler.eulerCircuit` is computable in polynomial
time on unary-indexed multigraph edge lists. -/
theorem computableInPolyTime_eulerCircuit :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => eulerCircuit p.1 p.2)
      (encPair encEdgeList encUnary) (encList encUnary) := by
  unfold eulerCircuit
  have hH : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => p.1)
      (encPair encEdgeList encUnary) encEdgeList := fst encEdgeList encUnary
  have hu : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => p.2)
      (encPair encEdgeList encUnary) encUnary := snd encEdgeList encUnary
  have hwf : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => walkFrom p.1.length p.1 p.2)
      (encPair encEdgeList encUnary) (encPair (encList encUnary) encEdgeList) :=
    computableInPolyTime_walkFrom.comp ((((length_list encEdge).comp hH).prod hH).prod hu)
  exact computableInPolyTime_eulerLoop.comp
    ((((length_list encEdge).comp hwf.snd').prod hwf.fst').prod hwf.snd')

/-! ### Polynomial-Time `4`-Regular Multigraph Factorization and Padding -/

/-- `reachableMask` is computable in polynomial time. -/
theorem computableInPolyTime_reachableMask :
    ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => reachableMask p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encEdgeList) encUnary) (encList encBool) := by
  let encIn := encPair (encPair encUnary encEdgeList) encUnary
  let encPar := encPair encUnary encEdgeList
  simp only [reachableMask_eq]
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => initReachMask p.1.1 p.2) encIn (encList encBool) := by
    simp only [initReachMask_eq]
    exact mapWithInput (unary_range' ((fst encUnary encEdgeList).comp (fst encPar encUnary)))
      (unary_eq' (snd encIn encUnary) ((snd encPar encUnary).comp (fst encIn encUnary)))
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × ℕ)) × List Bool => expandReachMask q.1.1 q.1.2 q.2)
      (encPair encPar (encList encBool)) (encList encBool) := by
    simp only [expandReachMask_eq]
    let encQ := encPair encPar (encList encBool)
    have hn : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × List Bool => q.1.1)
        encQ encUnary := (fst encUnary encEdgeList).comp (fst encPar (encList encBool))
    have hH : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × List Bool => q.1.2)
        encQ encEdgeList := (snd encUnary encEdgeList).comp (fst encPar (encList encBool))
    have hm : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × List Bool => q.2)
        encQ (encList encBool) := snd encPar (encList encBool)
    refine mapWithInput (unary_range' hn) ?_
    have hm' := hm.comp (fst encQ encUnary)
    have hv' := snd encQ encUnary
    have hH' := hH.comp (fst encQ encUnary)
    refine bool_or.comp ((listGetDWithInput hm' hv' false).prod (anyWithInput hH' ?_))
    have hm'' := hm'.comp (fst (encPair encQ encUnary) encEdge)
    have hv'' := hv'.comp (fst (encPair encQ encUnary) encEdge)
    have he1 := (fst encUnary encUnary).comp (snd (encPair encQ encUnary) encEdge)
    have he2 := (snd encUnary encUnary).comp (snd (encPair encQ encUnary) encEdge)
    exact bool_or.comp
      ((bool_and.comp ((unary_eq' he1 hv'').prod (listGetDWithInput hm'' he2 false))).prod
       (bool_and.comp ((unary_eq' he2 hv'').prod (listGetDWithInput hm'' he1 false))))
  exact iterateWith (encIn := encIn) (encPar := encPar) (encState := encList encBool)
    (par := Prod.fst) (count := fun p => p.1.1)
    (init := fun p => initReachMask p.1.1 p.2)
    (step := fun par m => expandReachMask par.1 par.2 m)
    (fst encPar encUnary) ((fst encUnary encEdgeList).comp (fst encPar encUnary))
    hinit hstep
    (bound := fun p => p.1.1 * 3)
    (by
      refine PolyBounded.of_forall_le 3 1 fun p => ?_
      have h1 : p.1.1 ≤ (encIn p).length := by
        simp only [encIn, length_encPair, encUnary_apply, List.length_replicate]; omega
      simp only [pow_one]; omega)
    (fun p i _ => by
      have hlen : ((expandReachMask p.1.1 p.1.2)^[i] (initReachMask p.1.1 p.2)).length =
          p.1.1 := by
        induction i with
        | zero => simp [initReachMask_eq]
        | succ i _ => rw [Function.iterate_succ_apply']; simp [expandReachMask_eq]
      exact (length_encList_le encBool _ (b := 1) fun b _ => by simp [encBool_apply]).trans
        (by rw [hlen]))

/-- `splitParity` is computable in polynomial time. -/
theorem computableInPolyTime_splitParity :
    ComputableInPolyTime (splitParity (α := ℕ × ℕ))
      encEdgeList (encPair encEdgeList encEdgeList) := by
  have hev : ComputableInPolyTime
      (fun l : List (ℕ × ℕ) => (l.zipIdx.filter fun p => p.2 % 2 == 0).map Prod.fst)
      encEdgeList encEdgeList :=
    mapWithInput
      (filterWithInput (zipIdx encEdge)
        (unary_beq
          (computableInPolyTime_unary_mod' ((snd encEdge encUnary).comp (snd encEdgeList _))
            (const 2))
          (const 0)))
      ((fst encEdge encUnary).comp (snd encEdgeList _))
  have hod : ComputableInPolyTime
      (fun l : List (ℕ × ℕ) => (l.zipIdx.filter fun p => p.2 % 2 == 1).map Prod.fst)
      encEdgeList encEdgeList :=
    mapWithInput
      (filterWithInput (zipIdx encEdge)
        (unary_beq
          (computableInPolyTime_unary_mod' ((snd encEdge encUnary).comp (snd encEdgeList _))
            (const 2))
          (const 1)))
      ((fst encEdge encUnary).comp (snd encEdgeList _))
  have h1 := hev.prod hod
  have hEq : (fun l : List (ℕ × ℕ) =>
      ((l.zipIdx.filter fun p => p.2 % 2 == 0).map Prod.fst,
       (l.zipIdx.filter fun p => p.2 % 2 == 1).map Prod.fst)) = splitParity := by
    funext l
    have haux : ∀ (m : List (ℕ × ℕ)) (k : ℕ),
        ((m.zipIdx k).filter fun p => p.2 % 2 == k % 2).map Prod.fst = (splitParity m).1 ∧
        ((m.zipIdx k).filter fun p => p.2 % 2 == (k + 1) % 2).map Prod.fst = (splitParity m).2 := by
      intro m
      induction m using splitParity.induct with
      | case1 => intro k; simp [splitParity_nil]
      | case2 a =>
        intro k
        have hne : k % 2 ≠ (k + 1) % 2 := by omega
        simp [splitParity_singleton, hne]
      | case3 a b rest ih =>
        intro k
        have ⟨ih1, ih2⟩ := ih (k + 2)
        have hne : k % 2 ≠ (k + 1) % 2 := by omega
        have h2 : (k + 2) % 2 = k % 2 := by omega
        have h3 : (k + 2 + 1) % 2 = (k + 1) % 2 := by omega
        rw [h2] at ih1; rw [h3] at ih2
        simp only [List.zipIdx_cons, List.filter_cons, beq_self_eq_true, ↓reduceIte,
          beq_false_of_ne hne, beq_false_of_ne hne.symm, Bool.false_eq_true,
          List.map_cons, splitParity_cons_cons]
        exact ⟨congrArg (a :: ·) ih1, congrArg (b :: ·) ih2⟩
    have h0 := haux l 0
    exact Prod.ext h0.1 h0.2
  rwa [hEq] at h1

/-- `decompose4RegularList` (`cor:4regularFactorization` on multigraphs) is computable in polynomial
time. -/
theorem computableInPolyTime_decompose4RegularList :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => decompose4RegularList p.1 p.2)
      (encPair encUnary encEdgeList) (encPair encEdgeList encEdgeList) := by
  let encAcc : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) ↪ List Bool :=
    encPair encEdgeList (encPair encEdgeList encEdgeList)
  let encStep := encPair (encPair encUnary encAcc) encUnary
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ =>
        decompose4Step q.1.1 q.1.2 q.2)
      encStep encAcc := by
    simp only [decompose4Step_eq]
    have hn : ComputableInPolyTime
        (fun q : (ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ => q.1.1)
        encStep encUnary :=
      (fst encUnary encAcc).comp (fst (encPair encUnary encAcc) encUnary)
    have hacc : ComputableInPolyTime
        (fun q : (ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ => q.1.2)
        encStep encAcc :=
      (snd encUnary encAcc).comp (fst (encPair encUnary encAcc) encUnary)
    have hrem : ComputableInPolyTime
        (fun q : (ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ => q.1.2.1)
        encStep encEdgeList :=
      (fst encEdgeList (encPair encEdgeList encEdgeList)).comp hacc
    have hh1 : ComputableInPolyTime
        (fun q : (ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ => q.1.2.2.1)
        encStep encEdgeList :=
      (fst encEdgeList encEdgeList).comp
        ((snd encEdgeList (encPair encEdgeList encEdgeList)).comp hacc)
    have hh2 : ComputableInPolyTime
        (fun q : (ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ => q.1.2.2.2)
        encStep encEdgeList :=
      (snd encEdgeList encEdgeList).comp
        ((snd encEdgeList (encPair encEdgeList encEdgeList)).comp hacc)
    have hu : ComputableInPolyTime
        (fun q : (ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ => q.2)
        encStep encUnary :=
      snd (encPair encUnary encAcc) encUnary
    have hcond : ComputableInPolyTime
        (fun q : (ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ =>
          q.1.2.1.any (touches q.2)) encStep encBool :=
      anyWithInput hrem
        (computableInPolyTime_touches.comp
          ((hu.comp (fst encStep encEdge)).prod (snd encStep encEdge)))
    refine ite hcond ?_ hacc
    have hmask : ComputableInPolyTime
        (fun q : (ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ =>
          reachableMask q.1.1 q.1.2.1 q.2) encStep (encList encBool) :=
      computableInPolyTime_reachableMask.comp ((hn.prod hrem).prod hu)
    have hcomp : ComputableInPolyTime
        (fun q : (ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ =>
          q.1.2.1.filter fun e => (reachableMask q.1.1 q.1.2.1 q.2).getD e.1 false)
        encStep encEdgeList :=
      filterWithInput hrem
        (listGetDWithInput (hmask.comp (fst encStep encEdge))
          ((fst encUnary encUnary).comp (snd encStep encEdge)) false)
    have hrest : ComputableInPolyTime
        (fun q : (ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ =>
          q.1.2.1.filter fun e => !((reachableMask q.1.1 q.1.2.1 q.2).getD e.1 false))
        encStep encEdgeList :=
      filterWithInput hrem
        (bool_not.comp (listGetDWithInput (hmask.comp (fst encStep encEdge))
          ((fst encUnary encUnary).comp (snd encStep encEdge)) false))
    have hw : ComputableInPolyTime
        (fun q : (ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ =>
          eulerCircuit
            (q.1.2.1.filter fun e => (reachableMask q.1.1 q.1.2.1 q.2).getD e.1 false) q.2)
        encStep (encList encUnary) :=
      computableInPolyTime_eulerCircuit.comp (hcomp.prod hu)
    have hp : ComputableInPolyTime
        (fun q : (ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ))) × ℕ =>
          splitParity (eulerCircuit
            (q.1.2.1.filter fun e => (reachableMask q.1.1 q.1.2.1 q.2).getD e.1 false)
            q.2).consecutivePairs)
        encStep (encPair encEdgeList encEdgeList) :=
      computableInPolyTime_splitParity.comp (computableInPolyTime_consecutivePairs hw)
    exact hrest.prod ((listAppend' hh1 hp.fst').prod (listAppend' hh2 hp.snd'))
  have hB_in : ∀ p : ℕ × List (ℕ × ℕ),
      let L := (encPair encUnary encEdgeList p).length
      p.1 ≤ L ∧ p.2.length ≤ L ∧ ∀ e ∈ p.2, e.1 ≤ L ∧ e.2 ≤ L := by
    intro ⟨n, H⟩
    have hnL : n ≤ (encPair encUnary encEdgeList (n, H)).length := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    have hHL : (encEdgeList H).length ≤ (encPair encUnary encEdgeList (n, H)).length := by
      simp only [length_encPair]; omega
    refine ⟨hnL, (SizedListEncoding.length_le (encA := encEdge) H).trans hHL, fun e he => ?_⟩
    have := SizedListEncoding.length_elem_le (encA := encEdge) (encL := encEdgeList) H e he
    simp only [encEdge_apply, length_encPair, encUnary_apply, List.length_replicate] at this
    omega
  have heuler_bounds : ∀ (H : List (ℕ × ℕ)) (u B : ℕ),
      u ≤ B → (∀ e ∈ H, e.1 ≤ B ∧ e.2 ≤ B) →
      (eulerCircuit H u).length ≤ 2 * H.length + 1 ∧ ∀ x ∈ eulerCircuit H u, x ≤ B := by
    intro H u B hu hH
    unfold eulerCircuit
    have ⟨hw1, hw2, hw3⟩ := walkFrom_bounds H.length H u B hu hH
    have hw_snd : (walkFrom H.length H u).2.length ≤ H.length :=
      length_walkFrom_snd_le H.length H u
    have hloop : ∀ (fuel : ℕ) (w : List ℕ) (R : List (ℕ × ℕ)),
        w.length + 2 * R.length ≤ 2 * H.length + 1 →
        (∀ x ∈ w, x ≤ B) → (∀ e ∈ R, e.1 ≤ B ∧ e.2 ≤ B) →
        (eulerLoop fuel w R).length ≤ 2 * H.length + 1 ∧ ∀ x ∈ eulerLoop fuel w R, x ≤ B := by
      intro fuel
      induction fuel with
      | zero => intro w R hlen hw _; simp only [eulerLoop]; exact ⟨by omega, hw⟩
      | succ fuel ih =>
        intro w R hlen hw hR
        simp only [eulerLoop]
        cases hf : w.find? (fun x => R.any (touches x)) with
        | none => dsimp only; exact ⟨by omega, hw⟩
        | some x =>
          dsimp only
          have hx := hw x (List.mem_of_find?_eq_some hf)
          have hfx := List.find?_some (p := fun y => R.any (touches y)) hf
          obtain ⟨e, he, hte⟩ := List.any_eq_true.mp hfx
          have hlt := length_walkFrom_snd_lt (List.length_pos_of_mem he) he hte
          have ⟨h1, h2, h3⟩ := walkFrom_bounds R.length R x B hx hR
          have ⟨hsp1, hsp2⟩ := splice_bounds x _ w B h2 hw
          exact ih _ _ (by omega) hsp2 h3
    exact hloop _ _ _ (by omega) hw2 hw3
  have hsp_bounds : ∀ (m : List (ℕ × ℕ)) (B : ℕ),
      (∀ e ∈ m, e.1 ≤ B ∧ e.2 ≤ B) →
      (splitParity m).1.length + (splitParity m).2.length = m.length ∧
      (∀ e ∈ (splitParity m).1, e.1 ≤ B ∧ e.2 ≤ B) ∧
      (∀ e ∈ (splitParity m).2, e.1 ≤ B ∧ e.2 ≤ B) := by
    intro m B hm
    induction m using splitParity.induct with
    | case1 => simp [splitParity_nil]
    | case2 a =>
      simp only [splitParity_singleton, List.length_cons, List.length_nil, List.mem_singleton,
        List.not_mem_nil, false_implies, implies_true, and_true, true_and, Nat.add_zero]
      exact fun e he => he ▸ hm a List.mem_cons_self
    | case3 a b rest ih =>
      have ⟨h1, h2, h3⟩ :=
        ih (fun e he => hm e (List.mem_cons_of_mem a (List.mem_cons_of_mem b he)))
      simp only [splitParity_cons_cons, List.length_cons]
      refine ⟨by omega, fun e he => ?_, fun e he => ?_⟩
      · rcases List.mem_cons.mp he with rfl | ht
        · exact hm e List.mem_cons_self
        · exact h2 e ht
      · rcases List.mem_cons.mp he with rfl | ht
        · exact hm e (List.mem_cons_of_mem a List.mem_cons_self)
        · exact h3 e ht
  let inv : (ℕ × List (ℕ × ℕ)) → List ℕ →
      (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) → Prop :=
    fun p consumed acc =>
      let L := (encPair encUnary encEdgeList p).length
      acc.1.length ≤ p.2.length ∧
      acc.2.1.length + acc.2.2.length ≤ consumed.length * (2 * p.2.length + 1) ∧
      (∀ e ∈ acc.1, e.1 ≤ L ∧ e.2 ≤ L) ∧
      (∀ e ∈ acc.2.1, e.1 ≤ L ∧ e.2 ≤ L) ∧
      (∀ e ∈ acc.2.2, e.1 ≤ L ∧ e.2 ≤ L)
  have hfold := foldlWith_spec (encIn := encPair encUnary encEdgeList)
    (encA := encUnary) (encB := encAcc) (encP := encUnary)
    (par := Prod.fst) (list := fun p => List.range p.1) (init := fun p => (p.2, [], []))
    (step := decompose4Step) (fst encUnary encEdgeList)
    (unary_range' (fst encUnary encEdgeList))
    ((snd encUnary encEdgeList).prod ((const []).prod (const [])))
    hstep inv
    (fun p => ⟨le_rfl, by simp, (hB_in p).2.2, by simp, by simp⟩)
    (fun p consumed acc u hpref hacc => by
      rcases acc with ⟨rem, h1, h2⟩
      obtain ⟨hrem_len, hsum_len, h3, h4, h5⟩ := hacc
      dsimp only at hrem_len hsum_len h3 h4 h5
      have hu_lt : u < p.1 := List.mem_range.mp (hpref.subset (by simp))
      have huL : u ≤ (encPair encUnary encEdgeList p).length :=
        le_trans (Nat.le_of_lt hu_lt) (hB_in p).1
      simp only [decompose4Step_eq]
      split_ifs
      · set mask := reachableMask p.1 rem u
        set comp := rem.filter fun e => mask.getD e.1 false
        set rest := rem.filter fun e => !(mask.getD e.1 false)
        have hcomp_len : comp.length ≤ p.2.length := (List.length_filter_le _ _).trans hrem_len
        have hrest_len : rest.length ≤ p.2.length := (List.length_filter_le _ _).trans hrem_len
        have hcomp_b : ∀ e ∈ comp, e.1 ≤ (encPair encUnary encEdgeList p).length ∧
            e.2 ≤ (encPair encUnary encEdgeList p).length :=
          fun e he => h3 e (List.mem_of_mem_filter he)
        have hrest_b : ∀ e ∈ rest, e.1 ≤ (encPair encUnary encEdgeList p).length ∧
            e.2 ≤ (encPair encUnary encEdgeList p).length :=
          fun e he => h3 e (List.mem_of_mem_filter he)
        have ⟨hew1, hew2⟩ := heuler_bounds comp u _ huL hcomp_b
        have hcp_len : (eulerCircuit comp u).consecutivePairs.length ≤
            (eulerCircuit comp u).length := by
          cases eulerCircuit comp u with
          | nil => simp
          | cons a t => simp [List.consecutivePairs]
        have hcp_b : ∀ e ∈ (eulerCircuit comp u).consecutivePairs,
            e.1 ≤ (encPair encUnary encEdgeList p).length ∧
            e.2 ≤ (encPair encUnary encEdgeList p).length := fun e he => by
          have ⟨hm1, hm2⟩ := mem_of_mem_consecutivePairs he
          exact ⟨hew2 _ hm1, hew2 _ hm2⟩
        have ⟨hsp1, hsp2, hsp3⟩ := hsp_bounds _ _ hcp_b
        refine ⟨hrest_len, ?_, hrest_b, fun e he => ?_, fun e he => ?_⟩
        · dsimp only
          simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
          omega
        · rcases List.mem_append.mp he with he1 | he2
          · exact h4 e he1
          · exact hsp2 e he2
        · rcases List.mem_append.mp he with he1 | he2
          · exact h5 e he1
          · exact hsp3 e he2
      · refine ⟨hrem_len, ?_, h3, h4, h5⟩
        dsimp only
        simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
        omega)
    (size := fun p =>
      let L := (encPair encUnary encEdgeList p).length
      let S := L * (2 * L + 1)
      let W := 2 * (3 * L + 1) + 1
      2 * (L * W) + 1 + (2 * (S * W) + 1 + S * W))
    (by
      dsimp only
      refine PolyBounded.of_forall_le 100 4 fun p => ?_
      set L := (encPair encUnary encEdgeList p).length
      have hpow : (L + 1) ^ 4 = L ^ 4 + 4 * L ^ 3 + 6 * L ^ 2 + 4 * L + 1 := by ring
      nlinarith)
    (fun p consumed acc hpref hacc => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hacc
      have ⟨hnL, hHL, _⟩ := hB_in p
      have hclen : consumed.length ≤ p.1 := by simpa using hpref.length_le
      set L := (encPair encUnary encEdgeList p).length
      have hle_s : acc.2.1.length + acc.2.2.length ≤ L * (2 * L + 1) := by nlinarith
      have he1 := length_encEdgeList_le acc.1 L L (by omega) h3
      have he2 := length_encEdgeList_le acc.2.1 (L * (2 * L + 1)) L (by omega) h4
      have he3 := length_encEdgeList_le acc.2.2 (L * (2 * L + 1)) L (by omega) h5
      simp only [encAcc, length_encPair]
      omega)
  exact hfold.1.snd'

/-- `pairUp` is computable in polynomial time. -/
theorem computableInPolyTime_pairUp :
    ComputableInPolyTime (pairUp (α := ℕ)) (encList encUnary) encEdgeList := by
  have hev : ComputableInPolyTime
      (fun l : List ℕ => (l.zipIdx.filter fun p => p.2 % 2 == 0).map Prod.fst)
      (encList encUnary) (encList encUnary) :=
    mapWithInput
      (filterWithInput (zipIdx encUnary)
        (unary_beq
          (computableInPolyTime_unary_mod' ((snd encUnary encUnary).comp (snd (encList encUnary) _))
            (const 2))
          (const 0)))
      ((fst encUnary encUnary).comp (snd (encList encUnary) _))
  have hod : ComputableInPolyTime
      (fun l : List ℕ => (l.zipIdx.filter fun p => p.2 % 2 == 1).map Prod.fst)
      (encList encUnary) (encList encUnary) :=
    mapWithInput
      (filterWithInput (zipIdx encUnary)
        (unary_beq
          (computableInPolyTime_unary_mod' ((snd encUnary encUnary).comp (snd (encList encUnary) _))
            (const 2))
          (const 1)))
      ((fst encUnary encUnary).comp (snd (encList encUnary) _))
  have h1 : ComputableInPolyTime (fun l : List ℕ =>
      ((l.zipIdx.filter fun p => p.2 % 2 == 0).map Prod.fst).zip
        ((l.zipIdx.filter fun p => p.2 % 2 == 1).map Prod.fst))
      (encList encUnary) encEdgeList :=
    (zip encUnary encUnary).comp (hev.prod hod)
  have hEq : (fun l : List ℕ =>
      ((l.zipIdx.filter fun p => p.2 % 2 == 0).map Prod.fst).zip
        ((l.zipIdx.filter fun p => p.2 % 2 == 1).map Prod.fst)) = pairUp := by
    funext l
    have haux : ∀ (m : List ℕ) (k : ℕ),
        (((m.zipIdx k).filter fun p => p.2 % 2 == k % 2).map Prod.fst).zip
          (((m.zipIdx k).filter fun p => p.2 % 2 == (k + 1) % 2).map Prod.fst) = pairUp m := by
      intro m
      induction m using pairUp.induct with
      | case1 a b rest ih =>
        intro k
        have hne : k % 2 ≠ (k + 1) % 2 := by omega
        have h2 : (k + 2) % 2 = k % 2 := by omega
        have h3 : (k + 2 + 1) % 2 = (k + 1) % 2 := by omega
        simp only [List.zipIdx_cons, List.filter_cons, beq_self_eq_true, ↓reduceIte,
          beq_false_of_ne hne, beq_false_of_ne hne.symm, Bool.false_eq_true,
          List.map_cons, List.zip_cons_cons, pairUp_cons_cons]
        congr 1
        have ihk := ih (k + 2)
        rwa [h2, h3] at ihk
      | case2 m hm =>
        intro k
        cases m with
        | nil => simp [pairUp_nil]
        | cons a rest =>
          cases rest with
          | nil =>
            have hne : k % 2 ≠ (k + 1) % 2 := by omega
            simp [pairUp_singleton, hne]
          | cons b rest' => exact absurd rfl (hm a b rest')
    simpa using haux l 0
  rwa [hEq] at h1

/-- `degree H v` is computable in polynomial time. -/
theorem computableInPolyTime_degree :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => degree p.1 p.2)
      (encPair encEdgeList encUnary) encUnary := by
  unfold degree
  let encIn := encPair encEdgeList encUnary
  refine computableInPolyTime_unary_sum.comp (mapWithInput (fst encEdgeList encUnary) ?_)
  have hv := (snd encEdgeList encUnary).comp (fst encIn encEdge)
  have he1 := (fst encUnary encUnary).comp (snd encIn encEdge)
  have he2 := (snd encUnary encUnary).comp (snd encIn encEdge)
  have h := unary_add'
    (ite (unary_eq' hv he1) (const 1) (const 0))
    (ite (unary_eq' hv he2) (const 1) (const 0))
  have hEq : (fun q : (List (ℕ × ℕ) × ℕ) × ℕ × ℕ =>
      (if decide (q.1.2 = q.2.1) = true then 1 else 0) +
      (if decide (q.1.2 = q.2.2) = true then 1 else 0)) =
      fun q => ends q.1.2 q.2 := by
    funext q; simp [ends]
  dsimp only [Function.comp_def] at h
  rwa [hEq] at h

/-- `pad4DummyEdges` (`Appendix~\ref{sec:deg4}`) is computable in polynomial time. -/
theorem computableInPolyTime_pad4DummyEdges :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => pad4DummyEdges p.1 p.2)
      (encPair encUnary encEdgeList) encEdgeList := by
  let encIn := encPair encUnary encEdgeList
  simp only [pad4DummyEdges_eq]
  refine computableInPolyTime_pairUp.comp
    (flatMapWithInput (unary_range' (fst encUnary encEdgeList)) ?_)
  have hH := (snd encUnary encEdgeList).comp (fst encIn encUnary)
  have hv := snd encIn encUnary
  exact replicate (unary_sub' (const 4) (computableInPolyTime_degree.comp (hH.prod hv))) hv

/-- `padTo4Regular` (`Appendix~\ref{sec:deg4}`) is computable in polynomial time. -/
theorem computableInPolyTime_padTo4Regular :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => padTo4Regular p.1 p.2)
      (encPair encUnary encEdgeList) encEdgeList := by
  simp only [padTo4Regular_eq]
  exact listAppend' (snd encUnary encEdgeList) computableInPolyTime_pad4DummyEdges

/-! ### Adjacency-Matrix `4`-Regular Factorization (`Corollary~\ref{cor:4regularFactorization}`) -/

/-- Extract the canonical list of undirected edges `(u, v)` (`u < v`) from a Boolean adjacency
table `a`. -/
@[expose] def adjTableToEdgeList (a : List (List Bool)) : List (ℕ × ℕ) :=
  let n := a.length
  (List.range n).flatMap fun u =>
    ((List.range n).filter fun v =>
      decide (u < v) && (adjAt a u v || adjAt a v u)).map fun v => (u, v)

/-- Build a symmetric `n × n` Boolean adjacency table from an undirected edge list `H`. -/
@[expose] def edgeListToAdjTable (n : ℕ) (H : List (ℕ × ℕ)) : List (List Bool) :=
  (List.range n).map fun u =>
    (List.range n).map fun v =>
      decide (u ≠ v) && H.any fun e =>
        (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

/-- Polynomial-time adjacency-table algorithm decomposing a `4`-regular simple graph into two
edge-disjoint `2`-regular spanning subgraphs (`Corollary~\ref{cor:4regularFactorization}`). -/
@[expose] def decompose4RegularAdjTable (a : List (List Bool)) :
    List (List Bool) × List (List Bool) :=
  let n := a.length
  let dec := decompose4RegularList n (adjTableToEdgeList a)
  (edgeListToAdjTable n dec.1, edgeListToAdjTable n dec.2)

/-- `adjTableToEdgeList` is computable in polynomial time. -/
theorem computableInPolyTime_adjTableToEdgeList :
    ComputableInPolyTime adjTableToEdgeList encAdjTable encEdgeList := by
  unfold adjTableToEdgeList
  refine flatMapWithInput (unary_range' (length_list (encList encBool))) ?_
  let encP := encPair encAdjTable encUnary
  have ha := fst encAdjTable encUnary
  have hu := snd encAdjTable encUnary
  refine mapWithInput
    (filterWithInput (unary_range' ((length_list (encList encBool)).comp ha)) ?_)
    ((hu.comp (fst encP encUnary)).prod (snd encP encUnary))
  have ha' := ha.comp (fst encP encUnary)
  have hu' := hu.comp (fst encP encUnary)
  have hv' := snd encP encUnary
  exact bool_and.comp ((unary_lt' hu' hv').prod
    (bool_or.comp ((computableInPolyTime_adjAt ha' hu' hv').prod
      (computableInPolyTime_adjAt ha' hv' hu'))))

/-- `edgeListToAdjTable` is computable in polynomial time. -/
theorem computableInPolyTime_edgeListToAdjTable :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => edgeListToAdjTable p.1 p.2)
      (encPair encUnary encEdgeList) encAdjTable := by
  let encIn := encPair encUnary encEdgeList
  unfold edgeListToAdjTable
  refine mapWithInput (unary_range' (fst encUnary encEdgeList)) ?_
  let encP := encPair encIn encUnary
  have hn := (fst encUnary encEdgeList).comp (fst encIn encUnary)
  have hH := (snd encUnary encEdgeList).comp (fst encIn encUnary)
  have hu := snd encIn encUnary
  refine mapWithInput (unary_range' hn) ?_
  let encQ := encPair encP encUnary
  have hH' := hH.comp (fst encP encUnary)
  have hu' := hu.comp (fst encP encUnary)
  have hv' := snd encP encUnary
  refine bool_and.comp ((bool_not.comp (unary_eq' hu' hv')).prod (anyWithInput hH' ?_))
  have hu'' := hu'.comp (fst encQ encEdge)
  have hv'' := hv'.comp (fst encQ encEdge)
  have he1 := (fst encUnary encUnary).comp (snd encQ encEdge)
  have he2 := (snd encUnary encUnary).comp (snd encQ encEdge)
  exact bool_or.comp
    ((bool_and.comp ((unary_beq he1 hu'').prod (unary_beq he2 hv''))).prod
     (bool_and.comp ((unary_beq he1 hv'').prod (unary_beq he2 hu''))))

/-- `decompose4RegularAdjTable` is computable in polynomial time. -/
theorem computableInPolyTime_decompose4RegularAdjTable :
    ComputableInPolyTime decompose4RegularAdjTable
      encAdjTable (encPair encAdjTable encAdjTable) := by
  have hlen : ComputableInPolyTime (fun a : List (List Bool) => a.length) encAdjTable encUnary :=
    length_list (encList encBool)
  have hdec := computableInPolyTime_decompose4RegularList.comp
    (hlen.prod computableInPolyTime_adjTableToEdgeList)
  have h1 := computableInPolyTime_edgeListToAdjTable.comp (hlen.prod hdec.fst')
  have h2 := computableInPolyTime_edgeListToAdjTable.comp (hlen.prod hdec.snd')
  exact h1.prod h2

private lemma adjTableToEdgeList_eq_simpleGraphToEdgeList (a : List (List Bool)) :
    adjTableToEdgeList a = simpleGraphToEdgeList (tableSimpleGraph a) := by
  unfold adjTableToEdgeList; simp only [simpleGraphToEdgeList_eq]
  congr 1; funext u; congr 1
  refine List.filter_congr fun v hv => ?_
  have hv_lt : v < a.length := List.mem_range.mp hv
  by_cases hu_lt : u < a.length
  · by_cases huv : u < v
    · have hne : (⟨u, hu_lt⟩ : Fin a.length) ≠ ⟨v, hv_lt⟩ := by intro h; cases h; omega
      simp [hv_lt, huv, tableSimpleGraph_adj, hne]
    · simp [huv]
  · have hnot : ¬(u < v) := by omega
    simp [hnot]

private lemma tableSimpleGraph_edgeListToAdjTable {n : ℕ} (H : List (ℕ × ℕ)) :
    let a' := edgeListToAdjTable n H
    ∃ hlen : a'.length = n,
      ∀ u v : Fin n, (tableSimpleGraph a').Adj (u.cast hlen.symm) (v.cast hlen.symm) ↔
        (edgeListToSimpleGraph n H).Adj u v := by
  refine ⟨by simp [edgeListToAdjTable], fun u v => ?_⟩
  have hadj : ∀ x y : Fin n,
      adjAt (edgeListToAdjTable n H) x.1 y.1 = true ↔
        x.1 ≠ y.1 ∧ s(x.1, y.1) ∈ H.map undirected := by
    intro x y
    simp only [adjAt_eq, edgeListToAdjTable, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range x.2, List.getElem?_range y.2, Option.map_some, Option.getD_some]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true,
      beq_iff_eq, List.mem_map, Prod.exists, undirected, Sym2.eq_iff]
  simp only [tableSimpleGraph_adj, edgeListToSimpleGraph_adj, Fin.val_cast, hadj]
  constructor
  · rintro ⟨hne, ⟨_, hm⟩ | ⟨_, hm⟩⟩
    · exact ⟨fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)), hm⟩
    · exact ⟨fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)), by rwa [Sym2.eq_swap]⟩
  · rintro ⟨hne, hm⟩
    refine ⟨fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)),
      Or.inl ⟨Fin.val_ne_of_ne hne, hm⟩⟩

private lemma mem_simpleGraphToEdgeList_iff' {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (a b : ℕ) :
    (a, b) ∈ simpleGraphToEdgeList G ↔
      ∃ (ha : a < n) (hb : b < n), a < b ∧ G.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp only [simpleGraphToEdgeList_eq, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hcond⟩, rfl, rfl⟩
    split_ifs at hcond with h
    · exact ⟨hi, hj, h.1, of_decide_eq_true hcond⟩
  · rintro ⟨ha, hb, hab, hadj⟩
    refine ⟨a, ha, b, ⟨hb, ?_⟩, rfl, rfl⟩
    simp [hab, hb, hadj]

private lemma nodup_undirected_simpleGraphToEdgeList' {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ((simpleGraphToEdgeList G).map undirected).Nodup := by
  have h1 : (simpleGraphToEdgeList G).Nodup := by
    rw [simpleGraphToEdgeList_eq]
    refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
    · exact (List.nodup_range.filter _).map fun j₁ j₂ h => (Prod.mk.inj h).2
    · exact List.nodup_range.imp_of_mem fun {i₁ i₂} _ _ hne e he1 he2 => by
        simp only [List.mem_map, List.mem_filter, List.mem_range] at he1 he2
        obtain ⟨_, _, rfl⟩ := he1; obtain ⟨_, _, heq⟩ := he2
        exact hne (Prod.mk.inj heq).1.symm
  rw [List.nodup_map_iff_inj_on h1]
  intro ⟨a₁, b₁⟩ h1m ⟨a₂, b₂⟩ h2m heq
  obtain ⟨_, _, hab1, _⟩ := (mem_simpleGraphToEdgeList_iff' G a₁ b₁).mp h1m
  obtain ⟨_, _, hab2, _⟩ := (mem_simpleGraphToEdgeList_iff' G a₂ b₂).mp h2m
  simp only [undirected_mk, Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; omega]

private lemma degree_eq_filter_touches {L : List (ℕ × ℕ)} (hnl : ∀ e ∈ L, e.1 ≠ e.2) (x : ℕ) :
    degree L x = (L.filter fun e => touches x e).length := by
  induction L with
  | nil => simp [degree]
  | cons e M ih =>
    have hne := hnl e List.mem_cons_self
    have ih' := ih fun f hf => hnl f (List.mem_cons_of_mem e hf)
    rw [degree_cons, List.filter_cons, ih']
    by_cases h1 : x = e.1
    · subst h1; simp [touches, ends, hne]; omega
    · by_cases h2 : x = e.2
      · subst h2; simp [touches, ends, hne.symm]; omega
      · simp [touches, ends, h1, h2]

private lemma degree_edgeListToSimpleGraph' {n : ℕ} {L : List (ℕ × ℕ)}
    (hdom : ∀ e ∈ L, e.1 < n ∧ e.2 < n) (hnl : ∀ e ∈ L, e.1 ≠ e.2)
    (hnodup : (L.map undirected).Nodup) (v : Fin n) [DecidableRel (edgeListToSimpleGraph n L).Adj] :
    (edgeListToSimpleGraph n L).degree v = degree L v.1 := by
  have hnodupE : L.Nodup := List.Nodup.of_map undirected hnodup
  rw [degree_eq_filter_touches hnl v.1, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← List.toFinset_card_of_nodup (hnodupE.filter _)]
  symm
  refine Finset.card_bij (fun e he => ⟨other v.1 e, ?_⟩) ?_ ?_ ?_
  · have hmem := List.mem_filter.mp (List.mem_toFinset.mp he)
    have hd := hdom e hmem.1
    dsimp only [other]; split_ifs <;> [exact hd.2; exact hd.1]
  · intro e he
    have hmem := List.mem_filter.mp (List.mem_toFinset.mp he)
    have hne := hnl e hmem.1
    rw [SimpleGraph.mem_neighborFinset]
    refine ⟨fun hEq => ?_, ?_⟩
    · have hv := congrArg Fin.val hEq; dsimp only [other] at hv
      split_ifs at hv with h1
      · exact hne (h1.symm.trans hv)
      · simp only [touches, Bool.or_eq_true, decide_eq_true_eq] at hmem
        exact hne (hv.symm.trans (hmem.2.resolve_left h1))
    · rw [← undirected_mk, ← undirected_eq_of_touches hmem.2]
      exact List.mem_map_of_mem hmem.1
  · intro e₁ he₁ e₂ he₂ heq
    have hm1 := List.mem_filter.mp (List.mem_toFinset.mp he₁)
    have hm2 := List.mem_filter.mp (List.mem_toFinset.mp he₂)
    have hoth : other v.1 e₁ = other v.1 e₂ := congrArg Fin.val heq
    have hund : undirected e₁ = undirected e₂ := by
      rw [undirected_eq_of_touches hm1.2, hoth, ← undirected_eq_of_touches hm2.2]
    exact (List.nodup_map_iff_inj_on hnodupE).mp hnodup e₁ hm1.1 e₂ hm2.1 hund
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    obtain ⟨hne, hmem⟩ := hw
    obtain ⟨e, heL, heu⟩ := List.mem_map.mp hmem
    simp only [undirected, Sym2.eq_iff] at heu
    have ht : touches v.1 e = true := by
      simp only [touches, Bool.or_eq_true, decide_eq_true_eq]
      rcases heu with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1.symm; exact Or.inr h2.symm]
    refine ⟨e, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨heL, ht⟩), ?_⟩
    ext; dsimp only [other]
    rcases heu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1.symm, h2]
    · split_ifs with h
      · exact absurd (Fin.ext (h.trans h1)) hne
      · exact h1

/-- **Corollary (`cor:4regularFactorization`, `main.tex:187-189`) with Polynomial-Time
Certificate**: `decompose4RegularAdjTable` runs in polynomial time (`ComputableInPolyTime`) and
decomposes any `4`-regular simple graph encoded by an adjacency table `a` into two edge-disjoint
`2`-regular spanning subgraphs whose union is `tableSimpleGraph a`. -/
theorem corollary_4regularFactorization_polyTime :
    ComputableInPolyTime decompose4RegularAdjTable
      encAdjTable (encPair encAdjTable encAdjTable) ∧
    ∀ a : List (List Bool),
      (tableSimpleGraph a).IsRegularOfDegree 4 →
      let (a₁, a₂) := decompose4RegularAdjTable a
      ∃ (h₁ : a₁.length = a.length) (h₂ : a₂.length = a.length),
        let G := tableSimpleGraph a
        let G₁ : SimpleGraph (Fin a.length) :=
          (tableSimpleGraph a₁).comap (Fin.cast h₁.symm)
        let G₂ : SimpleGraph (Fin a.length) :=
          (tableSimpleGraph a₂).comap (Fin.cast h₂.symm)
        G₁ ⊔ G₂ = G ∧ Disjoint G₁ G₂ ∧
        (∀ [DecidableRel G₁.Adj], G₁.IsRegularOfDegree 2) ∧
        (∀ [DecidableRel G₂.Adj], G₂.IsRegularOfDegree 2) := by
  refine ⟨computableInPolyTime_decompose4RegularAdjTable, fun a hreg => ?_⟩
  classical
  dsimp only [decompose4RegularAdjTable]
  rw [adjTableToEdgeList_eq_simpleGraphToEdgeList a]
  set n := a.length
  set G := tableSimpleGraph a
  set H := simpleGraphToEdgeList G
  set H₁ := (decompose4RegularList n H).1
  set H₂ := (decompose4RegularList n H).2
  obtain ⟨h₁, heq1⟩ := tableSimpleGraph_edgeListToAdjTable (n := n) H₁
  obtain ⟨h₂, heq2⟩ := tableSimpleGraph_edgeListToAdjTable (n := n) H₂
  refine ⟨h₁, h₂, ?_⟩
  have hG1 : (tableSimpleGraph (edgeListToAdjTable n H₁)).comap (Fin.cast h₁.symm) =
      edgeListToSimpleGraph n H₁ := by ext u v; exact heq1 u v
  have hG2 : (tableSimpleGraph (edgeListToAdjTable n H₂)).comap (Fin.cast h₂.symm) =
      edgeListToSimpleGraph n H₂ := by ext u v; exact heq2 u v
  rw [hG1, hG2]
  have hdom : ∀ e ∈ H, e.1 < n ∧ e.2 < n := fun ⟨u, v⟩ he => by
    obtain ⟨hu, hv, _, _⟩ := (mem_simpleGraphToEdgeList_iff' G u v).mp he; exact ⟨hu, hv⟩
  have hnlH : ∀ e ∈ H, e.1 ≠ e.2 := fun ⟨u, v⟩ he => by
    obtain ⟨_, _, hlt, _⟩ := (mem_simpleGraphToEdgeList_iff' G u v).mp he; omega
  have hnodupH : (H.map undirected).Nodup := nodup_undirected_simpleGraphToEdgeList' G
  have hG_eq : edgeListToSimpleGraph n H = G := by
    ext u v
    simp only [edgeListToSimpleGraph_adj, List.mem_map, Prod.exists, undirected, Sym2.eq_iff]
    constructor
    · rintro ⟨_, x, y, hxy, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · obtain ⟨hx, hy, _, hadj⟩ := (mem_simpleGraphToEdgeList_iff' G x y).mp hxy
        rwa [show u = ⟨x, hx⟩ from Fin.ext h1.symm, show v = ⟨y, hy⟩ from Fin.ext h2.symm]
      · obtain ⟨hx, hy, _, hadj⟩ := (mem_simpleGraphToEdgeList_iff' G x y).mp hxy
        rw [show u = ⟨y, hy⟩ from Fin.ext h2.symm, show v = ⟨x, hx⟩ from Fin.ext h1.symm]
        exact hadj.symm
    · intro hadj
      have hne := G.ne_of_adj hadj; refine ⟨hne, ?_⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ⟨u.1, v.1, (mem_simpleGraphToEdgeList_iff' G u.1 v.1).mpr ⟨u.2, v.2, hlt, hadj⟩,
          Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨v.1, u.1,
          (mem_simpleGraphToEdgeList_iff' G v.1 u.1).mpr ⟨v.2, u.2, hgt, hadj.symm⟩,
          Or.inr ⟨rfl, rfl⟩⟩
  have hdeg4 : ∀ v < n, degree H v = 4 := fun v hv => by
    have h1 := degree_edgeListToSimpleGraph' hdom hnlH hnodupH ⟨v, hv⟩
    rw [← h1]
    have h2 : (edgeListToSimpleGraph n H).degree ⟨v, hv⟩ = G.degree ⟨v, hv⟩ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext w; simp [hG_eq]
    exact h2.trans (hreg ⟨v, hv⟩)
  obtain ⟨hperm, hdeg1, hdeg2⟩ := decompose4RegularList_isTwoRegular hdom hdeg4
  have hnodup12 : ((H₁ ++ H₂).map undirected).Nodup := hperm.nodup_iff.mpr hnodupH
  rw [List.map_append, List.nodup_append] at hnodup12
  obtain ⟨hnodup1, hnodup2, hdisj12⟩ := hnodup12
  have hdom_mem : ∀ e ∈ H₁ ++ H₂, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
    intro e he
    have hm : undirected e ∈ H.map undirected := hperm.subset (List.mem_map_of_mem he)
    obtain ⟨f, hfH, hfe⟩ := List.mem_map.mp hm
    obtain ⟨ha, hb, hab, _⟩ := (mem_simpleGraphToEdgeList_iff' G f.1 f.2).mp hfH
    simp only [undirected, Sym2.eq_iff] at hfe
    rcases hfe with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext u v
    change (edgeListToSimpleGraph n H₁ ⊔ edgeListToSimpleGraph n H₂).Adj u v ↔ G.Adj u v
    rw [← hG_eq]
    simp only [SimpleGraph.sup_adj, edgeListToSimpleGraph_adj]
    constructor
    · rintro (⟨hne, hm⟩ | ⟨hne, hm⟩)
      · exact ⟨hne, hperm.subset (by rw [List.map_append]; exact List.mem_append_left _ hm)⟩
      · exact ⟨hne, hperm.subset (by rw [List.map_append]; exact List.mem_append_right _ hm)⟩
    · rintro ⟨hne, hm⟩
      have hm12 := hperm.symm.subset hm
      rw [List.map_append, List.mem_append] at hm12
      rcases hm12 with hm1 | hm2
      · exact Or.inl ⟨hne, hm1⟩
      · exact Or.inr ⟨hne, hm2⟩
  · rw [disjoint_iff]; ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, edgeListToSimpleGraph_adj, iff_false]
    rintro ⟨⟨_, hm1⟩, ⟨_, hm2⟩⟩
    exact hdisj12 _ hm1 _ hm2 rfl
  · intro _ v
    exact (degree_edgeListToSimpleGraph'
      (fun e he => let h := hdom_mem e (List.mem_append_left _ he); ⟨h.1, h.2.1⟩)
      (fun e he => (hdom_mem e (List.mem_append_left _ he)).2.2) hnodup1 v).trans (hdeg1 v.1 v.2)
  · intro _ v
    exact (degree_edgeListToSimpleGraph'
      (fun e he => let h := hdom_mem e (List.mem_append_right _ he); ⟨h.1, h.2.1⟩)
      (fun e he => (hdom_mem e (List.mem_append_right _ he)).2.2) hnodup2 v).trans (hdeg2 v.1 v.2)

end Papers.arxiv_2311_17010
