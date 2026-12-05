module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balder ten Cate, Maurice Funk, Jean
   Christoph Jung, Carsten Lutz, "Extremal Fitting CQs do not Generalize", arXiv:2312.03407,
   https://arxiv.org/abs/2312.03407. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03407.PathDuality
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Finset.Card

/-!
# Polynomial-Time Computability of Relativized Path Homomorphism Dualities

This module formalizes the polynomial-time computability clause of Lemma 1 (`lem:path-dual`) from
ten Cate, Funk, Jung, and Lutz, *Extremal Fitting CQs do not Generalize* (`arXiv:2312.03407`):
given two path examples `(I, a₀)` and `(J, b₀)`, one can compute a relativized homomorphism dual
`(D, d)` of size at most `|J| · (|I| + 1)²` in time polynomial in `|I|` and `|J|` on a
multi-tape Turing machine (`Turing.MultiTapeTM.ComputableInPolyTime`).

## Main definitions

* `Papers.arxiv_2312_03407.EncodedPath`: list encoding of a path example as edge/unary steps.
* `Papers.arxiv_2312_03407.EncTag`, `EncVertex`, `EncDualOutput`: concrete list/tuple encodings
  of dual tags, dual vertices, and output examples for Turing-machine complexity.
* `Papers.arxiv_2312_03407.pathDualEncoded`: computable polynomial-time construction of the
  relativized homomorphism dual for Lemma 1.
* `Papers.arxiv_2312_03407.RepresentsPath`: semantic correspondence between a `PathPresentation`
  and an `EncodedPath`.
* `Papers.arxiv_2312_03407.decodeDualInstance`: decodes `EncDualOutput` to a `DatabaseInstance`.

## Main results

* `Papers.arxiv_2312_03407.pathDualEncoded_computableInPolyTime`: `pathDualEncoded` is
  computable in polynomial time on a multi-tape Turing machine for any relation-symbol encoding.
* `Papers.arxiv_2312_03407.lemma1_path_hom_duality_polyTime`: for every pair of encoded path
  examples representing `(I, a₀)` and `(J, b₀)`, `pathDualEncoded` outputs a valid data example
  `(D, d)` of size at most `|J| · (|I| + 1)²` such that `({(I, a₀)}, {(D, d)})` is a homomorphism
  duality relative to `(J, b₀)`.
-/

public section

namespace Papers.arxiv_2312_03407

open Turing.MultiTapeTM

section Encodings

/-- List representation of a path instance of length `n`: each step `(R_i, U_i)` records the
binary edge symbol `R_i` from vertex `i` to `i + 1` and the list `U_i` of unary predicates
holding at vertex `i + 1`. -/
abbrev EncodedPath (R : Type) : Type := List (R × List R)

/-- Binary framing encoding of `EncodedPath R` parameterized by an encoding `encR` of relation
symbols. -/
abbrev encPath {R : Type} (encR : R ↪ List Bool) : EncodedPath R ↪ List Bool :=
  encList (encPair encR (encList encR))

/-- Concrete tuple encoding of `DualTag`:
* `(0, (0, []))` encodes `.dummy`,
* `(1, (k, []))` encodes `.prevEdge k`,
* `(2, (k, []))` encodes `.nextEdge k`,
* `(3, (k, [P]))` encodes `.unary k P`. -/
abbrev EncTag (R : Type) : Type := ℕ × ℕ × List R

/-- Turing-machine bitstring encoding of `EncTag R`. -/
abbrev encTag {R : Type} (encR : R ↪ List Bool) : EncTag R ↪ List Bool :=
  encPair encUnary (encPair encUnary (encList encR))

/-- Concrete encoding of a dual vertex `⟨b_i, f⟩` as `(i, tag)`. -/
abbrev EncVertex (R : Type) : Type := ℕ × EncTag R

/-- Turing-machine bitstring encoding of `EncVertex R`. -/
abbrev encVertex {R : Type} (encR : R ↪ List Bool) : EncVertex R ↪ List Bool :=
  encPair encUnary (encTag encR)

/-- Concrete output of the Lemma 1 duality algorithm: a list of binary facts `(R, (u, v))`, a list
of unary facts `(P, u)`, and the distinguished root vertex `d`. -/
abbrev EncDualOutput (R : Type) : Type :=
  (List (R × EncVertex R × EncVertex R) × List (R × EncVertex R)) × EncVertex R

/-- Turing-machine bitstring encoding of `EncDualOutput R`. -/
abbrev encDualOutput {R : Type} (encR : R ↪ List Bool) : EncDualOutput R ↪ List Bool :=
  encPair
    (encPair
      (encList (encPair encR (encPair (encVertex encR) (encVertex encR))))
      (encList (encPair encR (encVertex encR))))
    (encVertex encR)

/-- Executable homomorphism test between two encoded path instances (`(I, a₀) → (J, b₀)`). -/
def pathHomBool {R : Type} [DecidableEq R] (pI pJ : EncodedPath R) : Bool :=
  decide (pI.length ≤ pJ.length) &&
    pI.zipIdx.all fun sI ↦
      pJ.zipIdx.any fun sJ ↦
        decide (sI.2 = sJ.2) && decide (sI.1.1 = sJ.1.1) &&
          sI.1.2.all fun P ↦ sJ.1.2.contains P

/-- Executable list of valid dual tags at position `i` relative to an encoded path `pI`. -/
def validTagsEncoded {R : Type} (pI : EncodedPath R) (i : ℕ) : List (EncTag R) :=
  if i = 0 then
    [(0, (0, [])), (2, (0, []))]
  else if i ≤ pI.length then
    [(1, (i, []))] ++
      (if i < pI.length then [(2, (i, []))] else []) ++
      pI.zipIdx.flatMap fun sI ↦
        if sI.2 + 1 = i then sI.1.2.map fun P ↦ (3, (i, [P])) else []
  else
    [(0, (0, []))]

/-- Executable polynomial-time Lemma 1 construction taking a pair `(pI, pJ)` of encoded path
examples and returning the encoded relativized homomorphism dual `(D, d)`. -/
def pathDualEncoded {R : Type} [DecidableEq R] (p : EncodedPath R × EncodedPath R) :
    EncDualOutput R :=
  let pI := p.1
  let pJ := p.2
  if pathHomBool pI pJ then
    if decide (pI.length = 1) && pI.all (fun s ↦ s.2.isEmpty) then
      let bin := pI.map fun s ↦ (s.1, ((1, (0, (0, []))), (0, (0, (0, [])))))
      ((bin, []), (0, (0, (0, []))))
    else
      let bin := pJ.zipIdx.flatMap fun sJ ↦
        (validTagsEncoded pI sJ.2).flatMap fun t ↦
          (validTagsEncoded pI (sJ.2 + 1)).flatMap fun t' ↦
            if decide (sJ.2 < pI.length) && decide (t = (2, (sJ.2, []))) &&
                decide (t' = (1, (sJ.2 + 1, []))) then
              []
            else
              [(sJ.1.1, ((sJ.2, t), (sJ.2 + 1, t')))]
      let un := pJ.zipIdx.flatMap fun sJ ↦
        sJ.1.2.flatMap fun P ↦
          (validTagsEncoded pI (sJ.2 + 1)).flatMap fun t' ↦
            if decide (sJ.2 < pI.length) && decide (t' = (3, (sJ.2 + 1, [P]))) then
              []
            else
              [(P, (sJ.2 + 1, t'))]
      ((bin, un), (0, (2, (0, []))))
  else
    let bin := pJ.zipIdx.map fun sJ ↦
      (sJ.1.1, ((sJ.2, (0, (0, []))), (sJ.2 + 1, (0, (0, [])))))
    let un := pJ.zipIdx.flatMap fun sJ ↦
      sJ.1.2.map fun P ↦ (P, (sJ.2 + 1, (0, (0, []))))
    ((bin, un), (0, (0, (0, []))))

end Encodings

section PolyTimeProof

private theorem pathHomBool_polyTime {R : Type} [DecidableEq R] (encR : R ↪ List Bool) :
    ComputableInPolyTime (fun p : EncodedPath R × EncodedPath R ↦ pathHomBool p.1 p.2)
      (encPair (encPath encR) (encPath encR)) encBool := by
  unfold pathHomBool
  fun_prop

private theorem validTagsEncoded_polyTime {R : Type} (encR : R ↪ List Bool) :
    ComputableInPolyTime (fun p : EncodedPath R × ℕ ↦ validTagsEncoded p.1 p.2)
      (encPair (encPath encR) encUnary) (encList (encTag encR)) := by
  unfold validTagsEncoded
  fun_prop

/-- Polynomial-time computability of the Lemma 1 path-duality construction on a multi-tape Turing
machine (`Turing.MultiTapeTM.ComputableInPolyTime`), parameterized by any relation encoding. -/
theorem pathDualEncoded_computableInPolyTime {R : Type} [DecidableEq R] (encR : R ↪ List Bool) :
    ComputableInPolyTime (pathDualEncoded (R := R))
      (encPair (encPath encR) (encPath encR)) (encDualOutput encR) := by
  have hhom := pathHomBool_polyTime encR
  have hvt := validTagsEncoded_polyTime encR
  unfold pathDualEncoded
  fun_prop

end PolyTimeProof

section Semantics

universe v w

variable {S : Schema.{0}} {V : Type v} {W : Type w}

/-- `RepresentsPath p L` states that the encoded list `L` has the same length, edge relations,
and unary predicate sets at every step as the path presentation `p`. -/
structure RepresentsPath (p : PathPresentation S V) (L : EncodedPath S.Rel) : Prop where
  /-- Length of the encoded list equals the path length. -/
  length_eq : L.length = p.len
  /-- The `i`-th step records `p.edgeRel i`. -/
  edge_eq : ∀ i : Fin p.len, (L[i.val]'(lt_of_lt_of_eq i.isLt length_eq.symm)).1 = p.edgeRel i
  /-- The `i`-th unary predicate list has the same elements as `p.unaryPreds i`. -/
  unary_iff : ∀ (i : Fin p.len) (P : S.Rel),
    P ∈ (L[i.val]'(lt_of_lt_of_eq i.isLt length_eq.symm)).2 ↔ P ∈ p.unaryPreds i

/-- Every `PathPresentation` admits a canonical duplicate-free list encoding `L : EncodedPath S.Rel`
satisfying `RepresentsPath p L`. -/
theorem exists_encodedPath (p : PathPresentation S V) :
    ∃ L : EncodedPath S.Rel, RepresentsPath p L ∧ ∀ s ∈ L, s.2.Nodup := by
  refine ⟨List.ofFn (fun i : Fin p.len ↦ (p.edgeRel i, (p.unaryPreds i).toList)),
    ⟨List.length_ofFn, fun i ↦ ?_, fun i P ↦ ?_⟩, ?_⟩
  · simp only [List.getElem_ofFn]
  · simp only [List.getElem_ofFn, Finset.mem_toList]
  · intro s hs
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hs
    exact Finset.nodup_toList _

/-- Linear bit-length bound: if every relation symbol encodes in at most `B` bits and the unary
lists of `L` are duplicate-free, then `(encPath encR L).length` is linear in `|I|`. -/
theorem length_encPath_le {p : PathPresentation S V} {L : EncodedPath S.Rel}
    (encR : S.Rel ↪ List Bool) {B : ℕ} (hB : ∀ r : S.Rel, (encR r).length ≤ B)
    (hrep : RepresentsPath p L) (hnodup : ∀ s ∈ L, s.2.Nodup) :
    (encPath encR L).length ≤ (4 * B + 5) * p.toInstance.size := by
  rw [length_encList]
  have hstep : ∀ s : S.Rel × List S.Rel,
      2 * (encPair encR (encList encR) s).length + 1 ≤
        (4 * B + 5) * (1 + s.2.length) := by
    intro s
    rw [length_encPair, length_encList]
    have hr : (encR s.1).length ≤ B := hB s.1
    have hlist : ∀ l : List S.Rel,
        (l.map fun a ↦ 2 * (encR a).length + 1).sum ≤ (2 * B + 1) * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        have ha : (encR a).length ≤ B := hB a
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        linarith
    have := hlist s.2
    linarith
  have hsum : ∀ L' : EncodedPath S.Rel,
      (L'.map fun s ↦ 2 * (encPair encR (encList encR) s).length + 1).sum ≤
        (4 * B + 5) * (L'.map fun s ↦ 1 + s.2.length).sum := by
    intro L'
    induction L' with
    | nil => simp
    | cons s tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hs := hstep s
      linarith
  have hsum1 : ∀ L' : EncodedPath S.Rel,
      (L'.map fun s ↦ 1 + s.2.length).sum =
        L'.length + (L'.map fun s ↦ s.2.length).sum := by
    intro L'
    induction L' with
    | nil => simp
    | cons s tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hcount : (L.map fun s ↦ 1 + s.2.length).sum = p.toInstance.size := by
    rw [p.size_eq, hsum1 L, hrep.length_eq]
    congr 1
    have hfin : (L.map fun s ↦ s.2.length).sum =
        ∑ i : Fin L.length, (L[i.val]'i.isLt).2.length := by
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_ofFn]
    rw [hfin]
    have hLlen := hrep.length_eq
    refine Finset.sum_bij (fun (i : Fin L.length) _ ↦ (⟨i.val, by omega⟩ : Fin p.len))
      (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ ↦ ?_
    have hmem : L[i.val]'i.isLt ∈ L := List.getElem_mem i.isLt
    have hnd : (L[i.val]'i.isLt).2.Nodup := hnodup _ hmem
    classical
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext P
    simp only [List.mem_toFinset]
    exact hrep.unary_iff ⟨i.val, by omega⟩ P
  calc (L.map fun s ↦ 2 * (encPair encR (encList encR) s).length + 1).sum
      ≤ (4 * B + 5) * (L.map fun s ↦ 1 + s.2.length).sum := hsum L
    _ = (4 * B + 5) * p.toInstance.size := by rw [hcount]

/-- Decodes a concrete `EncDualOutput S.Rel` into a `DatabaseInstance S (EncVertex S.Rel)` by
interpreting every binary tuple `(R, (u, v))` with `S.arity R = 2` as `binaryFact` and every
unary tuple `(P, u)` with `S.arity P = 1` as `unaryFact`. -/
noncomputable def decodeDualInstance (out : EncDualOutput S.Rel) :
    DatabaseInstance S (EncVertex S.Rel) := by
  classical
  let binFacts : List (Fact S (EncVertex S.Rel)) :=
    out.1.1.filterMap fun t ↦
      if h : S.arity t.1 = 2 then some (binaryFact t.1 h t.2.1 t.2.2) else none
  let unFacts : List (Fact S (EncVertex S.Rel)) :=
    out.1.2.filterMap fun t ↦
      if h : S.arity t.1 = 1 then some (unaryFact t.1 h t.2) else none
  exact ⟨binFacts.toFinset ∪ unFacts.toFinset⟩

private theorem mem_decodeDualInstance_facts_iff (out : EncDualOutput S.Rel)
    (f : Fact S (EncVertex S.Rel)) :
    f ∈ (decodeDualInstance out).facts ↔
      (∃ R u v, (R, (u, v)) ∈ out.1.1 ∧ ∃ h : S.arity R = 2, f = binaryFact R h u v) ∨
      (∃ P u, (P, u) ∈ out.1.2 ∧ ∃ h : S.arity P = 1, f = unaryFact P h u) := by
  classical
  dsimp only [decodeDualInstance]
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro (⟨⟨R, u, v⟩, hmem, hsome⟩ | ⟨⟨P, u⟩, hmem, hsome⟩)
    · left
      split_ifs at hsome with h2
      exact ⟨R, u, v, hmem, h2, (Option.some.inj hsome).symm⟩
    · right
      split_ifs at hsome with h1
      exact ⟨P, u, hmem, h1, (Option.some.inj hsome).symm⟩
  · rintro (⟨R, u, v, hmem, h2, rfl⟩ | ⟨P, u, hmem, h1, rfl⟩)
    · left
      exact ⟨(R, (u, v)), hmem, by rw [dite_eq_left h2]⟩
    · right
      exact ⟨(P, u), hmem, by rw [dite_eq_left h1]⟩

private def embedTag : DualTag S → EncTag S.Rel
  | .dummy => (0, (0, []))
  | .prevEdge k => (1, (k, []))
  | .nextEdge k => (2, (k, []))
  | .unary k P => (3, (k, [P]))

private theorem embedTag_injective : Function.Injective (embedTag (S := S)) := by
  intro t₁ t₂ h
  cases t₁ <;> cases t₂ <;> simp [embedTag] at h <;> simp_all

private def embedVertex (m : ℕ) : Fin (m + 1) × DualTag S → EncVertex S.Rel :=
  fun x ↦ (x.1.val, embedTag x.2)

private theorem embedVertex_injective (m : ℕ) :
    Function.Injective (embedVertex (S := S) m) := by
  intro ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ h
  simp only [embedVertex, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (embedTag_injective h.2)

private theorem pathHomBool_eq_true_iff [DecidableEq S.Rel] {pI : PathPresentation S V}
    {pJ : PathPresentation S W} {LI LJ : EncodedPath S.Rel}
    (hI : RepresentsPath pI LI) (hJ : RepresentsPath pJ LJ) :
    pathHomBool LI LJ = true ↔ pI.toExample.Hom pJ.toExample := by
  have hLI := hI.length_eq
  have hLJ := hJ.length_eq
  rw [path_hom_iff]
  dsimp only [pathHomBool]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.contains_iff_mem, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨hlen, hall⟩
    have hnm : pI.len ≤ pJ.len := by omega
    refine ⟨hnm, fun i ↦ ?_, fun i P hP ↦ ?_⟩
    · have hiL : i.val < LI.length := by omega
      obtain ⟨⟨sJ, j⟩, hj_get, ⟨⟨hij, hrel⟩, _⟩⟩ :=
        hall (LI[i.val]'hiL, i.val) (by simp [List.getElem?_eq_getElem hiL])
      have hji : j = i.val := hij.symm
      subst hji
      have hiJ : i.val < LJ.length := by omega
      rw [List.getElem?_eq_getElem hiJ] at hj_get
      have hsJ : sJ = LJ[i.val]'hiJ := (Option.some.inj hj_get).symm
      subst hsJ
      exact (hI.edge_eq i).symm.trans (hrel.trans (hJ.edge_eq ⟨i.val, by omega⟩))
    · have hiL : i.val < LI.length := by omega
      obtain ⟨⟨sJ, j⟩, hj_get, ⟨⟨hij, _⟩, hun⟩⟩ :=
        hall (LI[i.val]'hiL, i.val) (by simp [List.getElem?_eq_getElem hiL])
      have hji : j = i.val := hij.symm
      subst hji
      have hiJ : i.val < LJ.length := by omega
      rw [List.getElem?_eq_getElem hiJ] at hj_get
      have hsJ : sJ = LJ[i.val]'hiJ := (Option.some.inj hj_get).symm
      subst hsJ
      exact (hJ.unary_iff ⟨i.val, by omega⟩ P).1 (hun P ((hI.unary_iff i P).2 hP))
  · rintro ⟨hnm, hedge, hunary⟩
    refine ⟨by omega, ?_⟩
    rintro ⟨sI, i⟩ hi_get
    have hiL : i < LI.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hi_get
      cases hi_get
    rw [List.getElem?_eq_getElem hiL] at hi_get
    have hsI : sI = LI[i]'hiL := (Option.some.inj hi_get).symm
    subst hsI
    have hiJ : i < LJ.length := by omega
    refine ⟨(LJ[i]'hiJ, i), by simp [List.getElem?_eq_getElem hiJ],
      ⟨⟨rfl, ?_⟩, fun P hP ↦ ?_⟩⟩
    · exact (hI.edge_eq ⟨i, by omega⟩).trans
        ((hedge ⟨i, by omega⟩).trans (hJ.edge_eq ⟨i, by omega⟩).symm)
    · exact (hJ.unary_iff ⟨i, by omega⟩ P).2
        (hunary ⟨i, by omega⟩ ((hI.unary_iff ⟨i, by omega⟩ P).1 hP))

private theorem mem_validTagsEncoded_iff {pI : PathPresentation S V} {LI : EncodedPath S.Rel}
    (hI : RepresentsPath pI LI) (i : ℕ) (et : EncTag S.Rel) :
    et ∈ validTagsEncoded LI i ↔ ∃ t ∈ DualTag.validTags pI i, embedTag t = et := by
  have hLI := hI.length_eq
  dsimp only [validTagsEncoded]
  by_cases h0 : i = 0
  · subst h0
    rw [ite_eq_left rfl]
    constructor
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨.dummy, (DualTag.mem_validTags_zero_iff pI).2 (Or.inl rfl), rfl⟩
      · exact ⟨.nextEdge 0, (DualTag.mem_validTags_zero_iff pI).2 (Or.inr rfl), rfl⟩
    · rintro ⟨t, ht, rfl⟩
      rcases (DualTag.mem_validTags_zero_iff pI).1 ht with rfl | rfl <;>
        simp [embedTag]
  · rw [ite_eq_right h0]
    by_cases hle : i ≤ pI.len
    · rw [ite_eq_left (by omega : i ≤ LI.length)]
      have hpos : 1 ≤ i := by omega
      constructor
      · intro h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_zipIdx_iff_getElem?] at h
        rcases h with (rfl | hmid) | ⟨⟨sI, j⟩, hj_get, hj_mem⟩
        · exact ⟨.prevEdge i, by
            by_cases hlt : i < pI.len
            · exact (DualTag.mem_validTags_mid_iff pI hpos hlt).2 (Or.inl rfl)
            · have heq : i = pI.len := by omega
              subst heq
              exact (DualTag.mem_validTags_len_iff pI).2 (Or.inl rfl), rfl⟩
        · split_ifs at hmid with hlt
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmid
            subst hmid
            exact ⟨.nextEdge i,
              (DualTag.mem_validTags_mid_iff pI hpos (by omega)).2 (Or.inr (Or.inl rfl)), rfl⟩
          · cases hmid
        · split_ifs at hj_mem with hj1
          · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hj_mem
            have hjL : j < LI.length := by
              by_contra h; rw [List.getElem?_eq_none (by omega)] at hj_get; cases hj_get
            rw [List.getElem?_eq_getElem hjL] at hj_get
            have hsI : sI = LI[j]'hjL := (Option.some.inj hj_get).symm
            subst hsI
            have hPI : P ∈ pI.unaryPreds ⟨i - 1, by omega⟩ := by
              have hidx : (⟨j, by omega⟩ : Fin pI.len) = ⟨i - 1, by omega⟩ :=
                Fin.ext (by change j = i - 1; omega)
              rw [← hidx]
              exact (hI.unary_iff ⟨j, by omega⟩ P).1 hP
            refine ⟨.unary i P, ?_, rfl⟩
            by_cases hlt : i < pI.len
            · exact (DualTag.mem_validTags_mid_iff pI hpos hlt).2 (Or.inr (Or.inr ⟨P, hPI, rfl⟩))
            · have heq : i = pI.len := by omega
              subst heq
              exact (DualTag.mem_validTags_len_iff pI).2 (Or.inr ⟨P, hPI, rfl⟩)
          · cases hj_mem
      · rintro ⟨t, ht, rfl⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_zipIdx_iff_getElem?]
        by_cases hlt : i < pI.len
        · rcases (DualTag.mem_validTags_mid_iff pI hpos hlt).1 ht with
              rfl | rfl | ⟨P, hP, rfl⟩
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (by rw [ite_eq_left (by omega : i < LI.length)]; simp [embedTag]))
          · right
            have hjL : i - 1 < LI.length := by omega
            refine ⟨(LI[i - 1]'hjL, i - 1), by simp [List.getElem?_eq_getElem hjL], ?_⟩
            rw [ite_eq_left (by omega)]
            exact List.mem_map.2 ⟨P, (hI.unary_iff ⟨i - 1, by omega⟩ P).2 hP, rfl⟩
        · have heq : i = pI.len := by omega
          subst heq
          rcases (DualTag.mem_validTags_len_iff pI).1 ht with rfl | ⟨P, hP, rfl⟩
          · exact Or.inl (Or.inl rfl)
          · right
            have hjL : pI.len - 1 < LI.length := by omega
            refine ⟨(LI[pI.len - 1]'hjL, pI.len - 1), by simp [List.getElem?_eq_getElem hjL], ?_⟩
            rw [ite_eq_left (by omega)]
            exact List.mem_map.2 ⟨P, (hI.unary_iff ⟨pI.len - 1, by omega⟩ P).2 hP, rfl⟩
    · rw [ite_eq_right (by omega : ¬ i ≤ LI.length)]
      have hgt : pI.len < i := by omega
      constructor
      · intro h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h
        exact ⟨.dummy, (DualTag.mem_validTags_gt_iff pI hgt).2 rfl, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        rw [(DualTag.mem_validTags_gt_iff pI hgt).1 ht]
        simp [embedTag]

private theorem map_example_homEquiv {V₁ : Type v} {V₂ : Type w}
    (e : DataExample S V₁ 1) (f : V₁ → V₂) (hf : Function.Injective f) :
    ∃ (hadom : f (e.tuple 0) ∈ (e.inst.map f).adom),
      let e' : DataExample S V₂ 1 := ⟨e.inst.map f, fun _ ↦ f (e.tuple 0), fun i ↦ by
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; exact hadom⟩
      e'.inst.size = e.inst.size ∧ e.HomEquiv e' := by
  have hmem : ∀ a ∈ e.inst.adom, f a ∈ (e.inst.map f).adom := by
    intro a ha
    obtain ⟨ft, hft, l, hfl⟩ := DatabaseInstance.mem_adom_iff.1 ha
    have hmf : ft.map f ∈ (e.inst.map f).facts :=
      (DatabaseInstance.mem_map_facts_iff).2 ⟨ft, hft, rfl⟩
    have := (e.inst.map f).arg_mem_adom hmf l
    simpa [Fact.map_args, hfl] using this
  have hadom : f (e.tuple 0) ∈ (e.inst.map f).adom := hmem _ (e.tuple_mem_adom 0)
  let e' : DataExample S V₂ 1 := ⟨e.inst.map f, fun _ ↦ f (e.tuple 0), fun i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact hadom⟩
  have hsize : e'.inst.size = e.inst.size :=
    DatabaseInstance.size_map_of_injOn e.inst (fun a _ b _ h ↦ hf h)
  have hfwd : e.Hom e' := DataExample.Hom.of_hom
    ⟨⟨fun a ↦ ⟨f a.1, hmem a.1 a.2⟩, fun ft hft ↦
      (DatabaseInstance.mem_map_facts_iff).2 ⟨ft, hft, rfl⟩⟩,
      fun i ↦ by have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl⟩
  have hbwd : e'.Hom e := by
    classical
    have hpre : ∀ b : e'.inst.adom, ∃ a : e.inst.adom, f a.1 = b.1 := by
      intro b
      obtain ⟨ft, hft, l, hfl⟩ := DatabaseInstance.mem_adom_iff.1 b.2
      obtain ⟨ft0, hft0, rfl⟩ := (DatabaseInstance.mem_map_facts_iff).1 hft
      exact ⟨⟨ft0.args l, e.inst.arg_mem_adom hft0 l⟩, hfl⟩
    let g : e'.inst.adom → e.inst.adom := fun b ↦ (hpre b).choose
    have hg : ∀ b, f (g b).1 = b.1 := fun b ↦ (hpre b).choose_spec
    refine DataExample.Hom.of_hom ⟨⟨g, fun ft hft ↦ ?_⟩, fun i ↦ ?_⟩
    · obtain ⟨ft0, hft0, rfl⟩ := (DatabaseInstance.mem_map_facts_iff).1 hft
      have hEq : (⟨(ft0.map f).rel, fun l ↦ (g ⟨(ft0.map f).args l,
          (e.inst.map f).arg_mem_adom hft l⟩).1⟩ : Fact S V₁) = ft0 := by
        refine Fact.ext_same_rel (funext fun l ↦ hf ?_)
        exact hg ⟨(ft0.map f).args l, (e.inst.map f).arg_mem_adom hft l⟩
      rw [hEq]; exact hft0
    · have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact hf (hg ⟨f (e.tuple 0), hadom⟩)
  exact ⟨hadom, hsize, DataExample.HomEquiv.mk hfwd hbwd⟩

/-- **Lemma 1 (computational correctness & polynomial-time duality)** (`lem:path-dual`):
For every pair of path examples `(I, a₀)` and `(J, b₀)` represented by `LI` and `LJ`,
`pathDualEncoded (LI, LJ)` (which is Turing-machine polynomial-time computable by
`pathDualEncoded_computableInPolyTime`) decodes to a valid data example `(D, d)` of size at most
`|J| · (|I| + 1)²` such that `({(I, a₀)}, {(D, d)})` is a homomorphism duality relative to
`(J, b₀)`. -/
theorem lemma1_path_hom_duality_polyTime (pI : PathPresentation S V)
    (pJ : PathPresentation S W) [DecidableEq S.Rel] {LI LJ : EncodedPath S.Rel}
    (hI : RepresentsPath pI LI) (hJ : RepresentsPath pJ LJ) :
    ∃ eD : DataExample S (EncVertex S.Rel) 1,
      eD.inst = decodeDualInstance (pathDualEncoded (LI, LJ)) ∧
      eD.tuple 0 = (pathDualEncoded (LI, LJ)).2 ∧
      eD.inst.size ≤ pJ.toInstance.size * (pI.toInstance.size + 1) ^ 2 ∧
      IsHomDualityRelativeTo pJ.toExample {pI.toExample} {eD} := by
  have hLI := hI.length_eq
  have hLJ := hJ.length_eq
  have hIpos := pI.len_pos
  have hJpos := pJ.len_pos
  by_cases hhom : pI.toExample.Hom pJ.toExample
  · have hbool : pathHomBool LI LJ = true := (pathHomBool_eq_true_iff hI hJ).2 hhom
    by_cases hne : 1 < pI.len ∨ (pI.unaryPreds ⟨0, pI.len_pos⟩).Nonempty
    · -- Main case: matches `DualTag.pathDualCoreExample` mapped along `embedVertex pJ.len`
      have hdeg : (decide (LI.length = 1) && LI.all (fun s ↦ s.2.isEmpty)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, List.all_eq_false]
        rcases hne with hgt | ⟨P, hP⟩
        · exact Or.inl (by omega)
        · right
          refine ⟨LI[0]'(by omega), List.getElem_mem (by omega), ?_⟩
          intro hempty
          rw [List.isEmpty_iff] at hempty
          have hmem : P ∈ (LI[0]'(by omega)).2 := (hI.unary_iff ⟨0, pI.len_pos⟩ P).2 hP
          rw [hempty] at hmem; cases hmem
      have hout : pathDualEncoded (LI, LJ) = ((
          LJ.zipIdx.flatMap fun sJ ↦
            (validTagsEncoded LI sJ.2).flatMap fun t ↦
              (validTagsEncoded LI (sJ.2 + 1)).flatMap fun t' ↦
                if decide (sJ.2 < LI.length) && decide (t = (2, (sJ.2, []))) &&
                    decide (t' = (1, (sJ.2 + 1, []))) then []
                else [(sJ.1.1, ((sJ.2, t), (sJ.2 + 1, t')))],
          LJ.zipIdx.flatMap fun sJ ↦
            sJ.1.2.flatMap fun P ↦
              (validTagsEncoded LI (sJ.2 + 1)).flatMap fun t' ↦
                if decide (sJ.2 < LI.length) && decide (t' = (3, (sJ.2 + 1, [P]))) then []
                else [(P, (sJ.2 + 1, t'))]),
          (0, (2, (0, [])))) := by
        dsimp only [pathDualEncoded]
        rw [ite_eq_left hbool, ite_eq_right (by rw [hdeg]; exact Bool.false_ne_true)]
      let eCore := DualTag.pathDualCoreExample pI pJ hne
      obtain ⟨hadomM, hsizeM, hIsoM⟩ :=
        map_example_homEquiv eCore (embedVertex pJ.len) (embedVertex_injective pJ.len)
      have hInstEq : decodeDualInstance (pathDualEncoded (LI, LJ)) =
          eCore.inst.map (embedVertex pJ.len) := by
        rw [hout, DualTag.pathDualCoreExample_inst]
        ext f
        rw [mem_decodeDualInstance_facts_iff, DatabaseInstance.mem_map_facts_iff]
        constructor
        · rintro (⟨R, u, v, hmem, h2, rfl⟩ | ⟨P, u, hmem, h1, rfl⟩)
          · simp only [List.mem_flatMap, List.mem_zipIdx_iff_getElem?] at hmem
            obtain ⟨⟨sJ, j⟩, hj_get, et, het, et', het', hcond⟩ := hmem
            have hjL : j < LJ.length := by
              by_contra h; rw [List.getElem?_eq_none (by omega)] at hj_get; cases hj_get
            rw [List.getElem?_eq_getElem hjL] at hj_get
            have hsJ : sJ = LJ[j]'hjL := (Option.some.inj hj_get).symm
            subst hsJ
            split_ifs at hcond with hforb
            · cases hcond
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcond
              obtain ⟨rfl, rfl, rfl⟩ := hcond
              obtain ⟨t, ht, rfl⟩ := (mem_validTagsEncoded_iff hI j et).1 het
              obtain ⟨t', ht', rfl⟩ := (mem_validTagsEncoded_iff hI (j + 1) et').1 het'
              let idxJ : Fin pJ.len := ⟨j, by omega⟩
              have hrelEq : (LJ[j]'hjL).1 = pJ.edgeRel idxJ := hJ.edge_eq idxJ
              refine ⟨binaryFact (pJ.edgeRel idxJ) (pJ.edgeRel_arity idxJ)
                (idxJ.castSucc, t) (idxJ.succ, t'), ?_, ?_⟩
              · refine (DualTag.mem_dualInstance_facts_iff pI pJ).2
                  (Or.inl ⟨idxJ, t, t', ht, ht', ?_, rfl⟩)
                rintro ⟨hjlt, rfl, rfl⟩
                dsimp only [idxJ] at hjlt
                apply hforb
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨⟨by omega, rfl⟩, rfl⟩
              · rw [binaryFact_map]
                exact binaryFact_congr hrelEq.symm rfl rfl
          · simp only [List.mem_flatMap, List.mem_zipIdx_iff_getElem?] at hmem
            obtain ⟨⟨sJ, j⟩, hj_get, Q, hQ, et', het', hcond⟩ := hmem
            have hjL : j < LJ.length := by
              by_contra h; rw [List.getElem?_eq_none (by omega)] at hj_get; cases hj_get
            rw [List.getElem?_eq_getElem hjL] at hj_get
            have hsJ : sJ = LJ[j]'hjL := (Option.some.inj hj_get).symm
            subst hsJ
            split_ifs at hcond with hforb
            · cases hcond
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcond
              obtain ⟨hQP, rfl⟩ := hcond
              subst hQP
              obtain ⟨t', ht', rfl⟩ := (mem_validTagsEncoded_iff hI (j + 1) et').1 het'
              let idxJ : Fin pJ.len := ⟨j, by omega⟩
              have hPJ : P ∈ pJ.unaryPreds idxJ := (hJ.unary_iff idxJ P).1 hQ
              refine ⟨unaryFact P (pJ.unaryPreds_arity idxJ P hPJ) (idxJ.succ, t'), ?_, ?_⟩
              · refine (DualTag.mem_dualInstance_facts_iff pI pJ).2
                  (Or.inr ⟨idxJ, P, hPJ, t', ht', ?_, rfl⟩)
                rintro ⟨hjlt, rfl⟩
                dsimp only [idxJ] at hjlt
                apply hforb
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨by omega, rfl⟩
              · rw [unaryFact_map]
                exact unaryFact_congr rfl rfl
        · rintro ⟨f0, hf0, rfl⟩
          rcases (DualTag.mem_dualInstance_facts_iff pI pJ).1 hf0 with
              ⟨idxJ, t, t', ht, ht', hok, rfl⟩ | ⟨idxJ, P, hP, t', ht', hok, rfl⟩
          · left
            have hjL : idxJ.val < LJ.length := by omega
            refine ⟨pJ.edgeRel idxJ, embedVertex pJ.len (idxJ.castSucc, t),
              embedVertex pJ.len (idxJ.succ, t'), ?_, pJ.edgeRel_arity idxJ,
              binaryFact_map ..⟩
            simp only [List.mem_flatMap, List.mem_zipIdx_iff_getElem?]
            refine ⟨(LJ[idxJ.val]'hjL, idxJ.val),
              by simp [List.getElem?_eq_getElem hjL],
              embedTag t, (mem_validTagsEncoded_iff hI idxJ.val _).2 ⟨t, ht, rfl⟩,
              embedTag t', (mem_validTagsEncoded_iff hI (idxJ.val + 1) _).2 ⟨t', ht', rfl⟩, ?_⟩
            have hcond : ¬ (decide (idxJ.val < LI.length) &&
                decide (embedTag t = (2, (idxJ.val, []))) &&
                decide (embedTag t' = (1, (idxJ.val + 1, [])))) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              rintro ⟨⟨hjlt, htEq⟩, ht'Eq⟩
              exact hok ⟨by omega,
                embedTag_injective (htEq.trans rfl : embedTag t = embedTag (.nextEdge idxJ.val)),
                embedTag_injective (ht'Eq.trans rfl :
                  embedTag t' = embedTag (.prevEdge (idxJ.val + 1)))⟩
            rw [ite_eq_right hcond]
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
            exact ⟨(hJ.edge_eq idxJ).symm, rfl, rfl⟩
          · right
            have hjL : idxJ.val < LJ.length := by omega
            refine ⟨P, embedVertex pJ.len (idxJ.succ, t'), ?_, pJ.unaryPreds_arity idxJ P hP,
              unaryFact_map ..⟩
            simp only [List.mem_flatMap, List.mem_zipIdx_iff_getElem?]
            refine ⟨(LJ[idxJ.val]'hjL, idxJ.val),
              by simp [List.getElem?_eq_getElem hjL],
              P, (hJ.unary_iff idxJ P).2 hP,
              embedTag t', (mem_validTagsEncoded_iff hI (idxJ.val + 1) _).2 ⟨t', ht', rfl⟩, ?_⟩
            have hcond : ¬ (decide (idxJ.val < LI.length) &&
                decide (embedTag t' = (3, (idxJ.val + 1, [P])))) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              rintro ⟨hjlt, ht'Eq⟩
              exact hok ⟨by omega,
                embedTag_injective (ht'Eq.trans rfl :
                  embedTag t' = embedTag (.unary (idxJ.val + 1) P))⟩
            rw [ite_eq_right hcond]
            simp [embedVertex]
      let eD : DataExample S (EncVertex S.Rel) 1 :=
        ⟨eCore.inst.map (embedVertex pJ.len), fun _ ↦ embedVertex pJ.len (eCore.tuple 0),
          fun i ↦ by have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact hadomM⟩
      refine ⟨eD, hInstEq.symm, ?_, ?_, ?_⟩
      · rw [hout]; change embedVertex pJ.len (eCore.tuple 0) = (0, (2, (0, [])))
        rw [DualTag.pathDualCoreExample_tuple]; rfl
      · exact hsizeM.le.trans (by
          rw [DualTag.pathDualCoreExample_inst]
          exact DualTag.dualInstance_size_le pI pJ)
      · refine IsHomDualityRelativeTo.mk fun e' he'J ↦ ?_
        have hcore := (DualTag.pathDualCoreExample_isHomDuality pI pJ hhom hne).iff_of_hom he'J
        refine hcore.trans ⟨fun hno d hd he'd ↦ ?_, fun hno d hd he'd ↦ ?_⟩
        · rw [Finset.mem_singleton.1 hd] at he'd
          exact hno eCore (Finset.mem_singleton_self _) (he'd.trans hIsoM.mpr)
        · rw [Finset.mem_singleton.1 hd] at he'd
          exact hno eD (Finset.mem_singleton_self _) (he'd.trans hIsoM.mp)
    · -- Degenerate edge case: `pI.len = 1` and `pI.unaryPreds 0 = ∅`
      push Not at hne
      have hlen1 : pI.len = 1 := by have := pI.len_pos; omega
      have hdeg : (decide (LI.length = 1) && LI.all (fun s ↦ s.2.isEmpty)) = true := by
        rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨by omega, fun s hs ↦ ?_⟩
        obtain ⟨j, hjL, rfl⟩ := List.mem_iff_getElem.1 hs
        have hj0 : j = 0 := by omega
        subst hj0
        rw [List.isEmpty_iff]
        by_contra hneL
        obtain ⟨P, hP⟩ := List.exists_mem_of_ne_nil _ hneL
        have hmem := (hI.unary_iff ⟨0, pI.len_pos⟩ P).1 hP
        rw [hne.2] at hmem
        exact Finset.notMem_empty P hmem
      let R₁ : S.Rel := pI.edgeRel ⟨0, pI.len_pos⟩
      have hR₁ : S.arity R₁ = 2 := pI.edgeRel_arity ⟨0, pI.len_pos⟩
      let v0 : EncVertex S.Rel := (0, (0, (0, [])))
      let v1 : EncVertex S.Rel := (1, (0, (0, [])))
      let fD : Fact S (EncVertex S.Rel) := binaryFact R₁ hR₁ v1 v0
      have hout : pathDualEncoded (LI, LJ) =
          ((LI.map fun s ↦ (s.1, (v1, v0)), []), v0) := by
        dsimp only [pathDualEncoded]
        rw [ite_eq_left hbool, ite_eq_left hdeg]
      let eD_nat : DataExample S ℕ 1 :=
        ⟨⟨{binaryFact R₁ hR₁ 1 0}⟩, fun _ ↦ 0,
          fun _ ↦ binaryFact_snd_mem_adom (Finset.mem_singleton_self _)⟩
      have hInstEq : decodeDualInstance (pathDualEncoded (LI, LJ)) =
          eD_nat.inst.map (fun k ↦ (k, (0, (0, [])))) := by
        rw [hout]
        ext f
        rw [mem_decodeDualInstance_facts_iff, DatabaseInstance.mem_map_facts_iff]
        constructor
        · rintro (⟨R, u, v, hmem, h2, rfl⟩ | ⟨P, u, hmem, _, _⟩)
          · obtain ⟨s, hs, hEq⟩ := List.mem_map.1 hmem
            obtain ⟨j, hjL, rfl⟩ := List.mem_iff_getElem.1 hs
            have hj0 : j = 0 := by omega
            subst hj0
            simp only [Prod.mk.injEq] at hEq
            obtain ⟨rfl, rfl, rfl⟩ := hEq
            refine ⟨binaryFact R₁ hR₁ 1 0, Finset.mem_singleton_self _, ?_⟩
            rw [binaryFact_map]
            exact binaryFact_congr (hI.edge_eq ⟨0, pI.len_pos⟩).symm rfl rfl
          · cases hmem
        · rintro ⟨f0, hf0, rfl⟩
          rw [Finset.mem_singleton.1 hf0, binaryFact_map]
          left
          refine ⟨R₁, v1, v0, ?_, hR₁, rfl⟩
          exact List.mem_map.2 ⟨LI[0]'(by omega), List.getElem_mem (by omega),
            Prod.ext (hI.edge_eq ⟨0, pI.len_pos⟩) rfl⟩
      obtain ⟨hadomM, hsizeM, hIsoM⟩ := map_example_homEquiv eD_nat (fun k ↦ (k, (0, (0, []))))
        (fun a b h ↦ by simpa using congrArg Prod.fst h)
      let eD : DataExample S (EncVertex S.Rel) 1 :=
        ⟨eD_nat.inst.map (fun k ↦ (k, (0, (0, [])))), fun _ ↦ v0,
          fun i ↦ by have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact hadomM⟩
      have hsize : eD.inst.size ≤ pJ.toInstance.size * (pI.toInstance.size + 1) ^ 2 := by
        rw [hsizeM, DatabaseInstance.size_eq_card]
        change ({binaryFact R₁ hR₁ 1 0} : Finset (Fact S ℕ)).card ≤ _
        rw [Finset.card_singleton]
        have hJpos' : 1 ≤ pJ.toInstance.size := pJ.len_pos.trans_le pJ.len_le_size
        have h1 : 1 ≤ (pI.toInstance.size + 1) ^ 2 :=
          Nat.one_le_pow 2 _ (Nat.succ_le_succ (Nat.zero_le _))
        exact (Nat.mul_one 1).symm.le.trans (Nat.mul_le_mul hJpos' h1)
      refine ⟨eD, hInstEq.symm, by rw [hout], hsize, IsHomDualityRelativeTo.mk fun e' he'J ↦ ?_⟩
      obtain ⟨hnm, hedgeEq, _⟩ := (path_hom_iff pI pJ).1 hhom
      obtain ⟨h⟩ := he'J.nonempty
      have hItoe' : pI.toExample.Hom e' := by
        obtain ⟨f, hf, l, hfl⟩ := DatabaseInstance.mem_adom_iff.1 (e'.tuple_mem_adom 0)
        have hmap : (⟨f.rel, fun i ↦ (h.toFun ⟨f.args i, e'.inst.arg_mem_adom hf i⟩).1⟩ :
            Fact S W) ∈ pJ.toInstance.facts :=
          (congrArg DatabaseInstance.facts pJ.toExample_inst) ▸ h.map_fact f hf
        rcases pJ.mem_toInstance_facts_iff.1 hmap with ⟨j, hj⟩ | ⟨j, P, hP, hj⟩
        · have hrel : f.rel = pJ.edgeRel j := congrArg Fact.rel hj
          have harity : S.arity f.rel = 2 := hrel ▸ pJ.edgeRel_arity j
          have hlEq := fact_args_congr_eq hj l.val l.isLt
            (by rw [binaryFact_rel, pJ.edgeRel_arity j]; have := l.isLt; omega)
          have hsub : (⟨f.args l, e'.inst.arg_mem_adom hf l⟩ : e'.inst.adom) =
              ⟨e'.tuple 0, e'.tuple_mem_adom 0⟩ := Subtype.ext hfl
          have hval : (h.toFun ⟨f.args l, e'.inst.arg_mem_adom hf l⟩).1 = pJ.verts 0 := by
            rw [hsub]; exact (h.map_tuple 0).trans (pJ.toExample_tuple 0)
          simp only [binaryFact_args] at hlEq; rw [hval] at hlEq
          split_ifs at hlEq with hl0
          · have hj0 : j.val = 0 := congrArg Fin.val (pJ.verts_injective hlEq).symm
            have hR1j : R₁ = pJ.edgeRel j := by
              have hjEq : j = ⟨0, lt_of_lt_of_le pI.len_pos hnm⟩ := Fin.ext hj0
              rw [hjEq]; exact hedgeEq ⟨0, pI.len_pos⟩
            have harg0 : f.args ⟨0, by omega⟩ = e'.tuple 0 := by
              have hl' : l = ⟨0, by omega⟩ := Fin.ext hl0; rwa [← hl']
            have hbin : binaryFact R₁ hR₁ (e'.tuple 0) (f.args ⟨1, by omega⟩) ∈ e'.inst.facts := by
              have hbinEq : binaryFact R₁ hR₁ (e'.tuple 0) (f.args ⟨1, by omega⟩) =
                  binaryFact f.rel harity (f.args ⟨0, by omega⟩) (f.args ⟨1, by omega⟩) :=
                binaryFact_congr (hR1j.trans hrel.symm) harg0.symm rfl
              rw [hbinEq, ← fact_eq_binaryFact harity]; exact hf
            refine (tailHom_zero_iff_hom pI e').1
              ((tailHom_zero_step_iff pI e'.inst (e'.tuple 0)).2 ⟨f.args ⟨1, by omega⟩, hbin, ?_⟩)
            have htail1 : TailHom pI pI.len le_rfl e'.inst (f.args ⟨1, by omega⟩) := by
              rw [tailHom_len_iff]; intro P hP
              have hidxEq : (⟨pI.len - 1, Nat.sub_lt pI.len_pos Nat.one_pos⟩ : Fin pI.len) =
                  ⟨0, pI.len_pos⟩ := Fin.ext (by change pI.len - 1 = 0; omega)
              rw [hidxEq, hne.2] at hP; exact (Finset.notMem_empty P hP).elim
            have h1len : (1 : ℕ) = pI.len := hlen1.symm; convert htail1
          · exfalso
            have hfin := congrArg Fin.val (pJ.verts_injective hlEq)
            simp only [Fin.val_zero, Fin.val_succ] at hfin; omega
        · exfalso
          have hrel : f.rel = P := congrArg Fact.rel hj
          have harity : S.arity f.rel = 1 := hrel ▸ pJ.unaryPreds_arity j P hP
          have hlEq := fact_args_congr_eq hj l.val l.isLt
            (by rw [unaryFact_rel, pJ.unaryPreds_arity j P hP]; have := l.isLt; omega)
          have hsub : (⟨f.args l, e'.inst.arg_mem_adom hf l⟩ : e'.inst.adom) =
              ⟨e'.tuple 0, e'.tuple_mem_adom 0⟩ := Subtype.ext hfl
          have hval : (h.toFun ⟨f.args l, e'.inst.arg_mem_adom hf l⟩).1 = pJ.verts 0 := by
            rw [hsub]; exact (h.map_tuple 0).trans (pJ.toExample_tuple 0)
          simp only [unaryFact_args] at hlEq; rw [hval] at hlEq
          have hfin := congrArg Fin.val (pJ.verts_injective hlEq)
          simp only [Fin.val_zero, Fin.val_succ] at hfin; omega
      have hnot_to_nat : ¬ e'.Hom eD_nat := by
        intro he'D
        obtain ⟨g⟩ := (hItoe'.trans he'D).nonempty
        have hf : binaryFact R₁ hR₁ (pI.verts 0) (pI.verts ⟨1, Nat.succ_lt_succ pI.len_pos⟩) ∈
            pI.toExample.inst.facts := by
          rw [pI.toExample_inst]; exact pI.edge_mem_toInstance ⟨0, pI.len_pos⟩
        have hmem : (⟨R₁, fun l ↦ (g.toFun ⟨(binaryFact R₁ hR₁ (pI.verts 0)
            (pI.verts ⟨1, Nat.succ_lt_succ pI.len_pos⟩)).args l,
            pI.toExample.inst.arg_mem_adom hf l⟩).1⟩ : Fact S ℕ) = binaryFact R₁ hR₁ 1 0 :=
          Finset.mem_singleton.1 (g.map_fact _ hf)
        have h0 := fact_args_congr_eq hmem 0 (by rw [hR₁]; omega)
          (by rw [binaryFact_rel, hR₁]; omega)
        simp only [binaryFact_args, ↓reduceIte] at h0
        have hroot : (g.toFun ⟨pI.verts 0, pI.toExample.inst.arg_mem_adom hf
            ⟨0, by rw [binaryFact_rel, hR₁]; omega⟩⟩).1 = 0 := by
          have hsub : (⟨pI.verts 0, pI.toExample.inst.arg_mem_adom hf
              ⟨0, by rw [binaryFact_rel, hR₁]; omega⟩⟩ : pI.toExample.inst.adom) =
              ⟨pI.toExample.tuple 0, pI.toExample.tuple_mem_adom 0⟩ :=
            Subtype.ext (pI.toExample_tuple 0).symm
          rw [hsub]; exact g.map_tuple 0
        have h0' : (0 : ℕ) = 1 := hroot.symm.trans h0; omega
      refine ⟨fun _ d hd he'd ↦ ?_, fun _ ↦ ⟨pI.toExample, Finset.mem_singleton_self _, hItoe'⟩⟩
      rw [Finset.mem_singleton.1 hd] at he'd
      exact hnot_to_nat (he'd.trans hIsoM.mpr)
  · -- Non-homomorphism case `(I, a₀) ⇸ (J, b₀)`: output is isomorphic to `(J, b₀)`
    classical
    have hbool : pathHomBool LI LJ = false := by
      cases hb : pathHomBool LI LJ
      · rfl
      · exact (hhom ((pathHomBool_eq_true_iff hI hJ).1 hb)).elim
    have hout : pathDualEncoded (LI, LJ) = ((
        LJ.zipIdx.map fun sJ ↦ (sJ.1.1, ((sJ.2, (0, (0, []))), (sJ.2 + 1, (0, (0, []))))),
        LJ.zipIdx.flatMap fun sJ ↦ sJ.1.2.map fun P ↦ (P, (sJ.2 + 1, (0, (0, []))))),
        (0, (0, (0, [])))) := by
      dsimp only [pathDualEncoded]
      rw [ite_eq_right (by rw [hbool]; exact Bool.false_ne_true)]
    let vMap : W → EncVertex S.Rel := fun w ↦
      if hw : ∃ j : Fin (pJ.len + 1), pJ.verts j = w then (hw.choose.val, (0, (0, [])))
      else (pJ.len + 1, (0, (0, [])))
    have hvMap_vert : ∀ j : Fin (pJ.len + 1), vMap (pJ.verts j) = (j.val, (0, (0, []))) := by
      intro j
      dsimp only [vMap]
      have hw : ∃ k : Fin (pJ.len + 1), pJ.verts k = pJ.verts j := ⟨j, rfl⟩
      rw [dite_eq_left hw]
      have hk := pJ.verts_injective hw.choose_spec
      rw [hk]
    have hvMap_injOn : Set.InjOn vMap (pJ.toInstance.adom : Set W) := by
      intro w₁ hw₁ w₂ hw₂ hEq
      obtain ⟨j₁, rfl⟩ := pJ.mem_adom_iff.1 hw₁
      obtain ⟨j₂, rfl⟩ := pJ.mem_adom_iff.1 hw₂
      rw [hvMap_vert j₁, hvMap_vert j₂] at hEq
      have hval : j₁.val = j₂.val := congrArg Prod.fst hEq
      rw [Fin.ext hval]
    have hInstEq : decodeDualInstance (pathDualEncoded (LI, LJ)) = pJ.toInstance.map vMap := by
      rw [hout]
      ext f
      rw [mem_decodeDualInstance_facts_iff, DatabaseInstance.mem_map_facts_iff]
      constructor
      · rintro (⟨R, u, v, hmem, h2, rfl⟩ | ⟨P, u, hmem, h1, rfl⟩)
        · obtain ⟨⟨sJ, j⟩, hj_mem, hEq⟩ := List.mem_map.1 hmem
          have hj_get := List.mem_zipIdx_iff_getElem?.1 hj_mem
          have hjL : j < LJ.length := by
            by_contra h; rw [List.getElem?_eq_none (by omega)] at hj_get; cases hj_get
          rw [List.getElem?_eq_getElem hjL] at hj_get
          have hsJ : sJ = LJ[j]'hjL := (Option.some.inj hj_get).symm
          subst hsJ
          simp only [Prod.mk.injEq] at hEq
          obtain ⟨rfl, rfl, rfl⟩ := hEq
          let idxJ : Fin pJ.len := ⟨j, by omega⟩
          refine ⟨binaryFact (pJ.edgeRel idxJ) (pJ.edgeRel_arity idxJ)
              (pJ.verts idxJ.castSucc) (pJ.verts idxJ.succ),
            pJ.edge_mem_toInstance idxJ, ?_⟩
          rw [binaryFact_map, hvMap_vert, hvMap_vert]
          exact binaryFact_congr (hJ.edge_eq idxJ).symm rfl rfl
        · simp only [List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?] at hmem
          obtain ⟨⟨sJ, j⟩, hj_get, Q, hQ, hEq⟩ := hmem
          have hjL : j < LJ.length := by
            by_contra h; rw [List.getElem?_eq_none (by omega)] at hj_get; cases hj_get
          rw [List.getElem?_eq_getElem hjL] at hj_get
          have hsJ : sJ = LJ[j]'hjL := (Option.some.inj hj_get).symm
          subst hsJ
          simp only [Prod.mk.injEq] at hEq
          obtain ⟨hQP, rfl⟩ := hEq
          subst hQP
          let idxJ : Fin pJ.len := ⟨j, by omega⟩
          have hPJ : Q ∈ pJ.unaryPreds idxJ := (hJ.unary_iff idxJ Q).1 hQ
          refine ⟨unaryFact Q (pJ.unaryPreds_arity idxJ Q hPJ) (pJ.verts idxJ.succ),
            pJ.unary_mem_toInstance idxJ hPJ, ?_⟩
          rw [unaryFact_map, hvMap_vert]
          exact unaryFact_congr rfl rfl
      · rintro ⟨f0, hf0, rfl⟩
        rcases pJ.mem_toInstance_facts_iff.1 hf0 with ⟨idxJ, rfl⟩ | ⟨idxJ, P, hP, rfl⟩
        · left
          have hjL : idxJ.val < LJ.length := by omega
          refine ⟨pJ.edgeRel idxJ, (idxJ.val, (0, (0, []))), (idxJ.val + 1, (0, (0, []))),
            ?_, pJ.edgeRel_arity idxJ, ?_⟩
          · refine List.mem_map.2 ⟨(LJ[idxJ.val]'hjL, idxJ.val),
              List.mem_zipIdx_iff_getElem?.2 (by simp [List.getElem?_eq_getElem hjL]), ?_⟩
            exact Prod.ext (hJ.edge_eq idxJ) rfl
          · rw [binaryFact_map, hvMap_vert, hvMap_vert]
            exact binaryFact_congr rfl rfl rfl
        · right
          have hjL : idxJ.val < LJ.length := by omega
          refine ⟨P, (idxJ.val + 1, (0, (0, []))), ?_, pJ.unaryPreds_arity idxJ P hP, ?_⟩
          · simp only [List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?]
            exact ⟨(LJ[idxJ.val]'hjL, idxJ.val),
              by simp [List.getElem?_eq_getElem hjL],
              P, (hJ.unary_iff idxJ P).2 hP, rfl⟩
          · rw [unaryFact_map, hvMap_vert]
            exact unaryFact_congr rfl rfl
    have hmem_map : ∀ a ∈ pJ.toInstance.adom, vMap a ∈ (pJ.toInstance.map vMap).adom := by
      intro a ha
      obtain ⟨ft, hft, l, hfl⟩ := DatabaseInstance.mem_adom_iff.1 ha
      have hmf : ft.map vMap ∈ (pJ.toInstance.map vMap).facts :=
        (DatabaseInstance.mem_map_facts_iff).2 ⟨ft, hft, rfl⟩
      have := (pJ.toInstance.map vMap).arg_mem_adom hmf l
      simpa [Fact.map_args, hfl] using this
    have hv0 : vMap (pJ.verts 0) = (0, (0, (0, []))) := by simpa using hvMap_vert 0
    have hadom : (0, (0, (0, []))) ∈ (pJ.toInstance.map vMap).adom := by
      rw [← hv0]
      exact hmem_map (pJ.verts 0) (pJ.vert_mem_adom 0)
    have hsize : (pJ.toInstance.map vMap).size ≤
        pJ.toInstance.size * (pI.toInstance.size + 1) ^ 2 := by
      rw [DatabaseInstance.size_map_of_injOn pJ.toInstance hvMap_injOn]
      have h1 : 1 ≤ (pI.toInstance.size + 1) ^ 2 :=
        Nat.one_le_pow 2 _ (Nat.succ_le_succ (Nat.zero_le _))
      exact (Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ h1)
    let eD : DataExample S (EncVertex S.Rel) 1 :=
      ⟨pJ.toInstance.map vMap, fun _ ↦ (0, (0, (0, []))), fun i ↦ by
        have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact hadom⟩
    have hJtoD : pJ.toExample.Hom eD := DataExample.Hom.of_hom
      ⟨⟨fun a ↦ ⟨vMap a.1, hmem_map a.1 (by rw [← pJ.toExample_inst]; exact a.2)⟩,
        fun ft hft ↦ (DatabaseInstance.mem_map_facts_iff).2
          ⟨ft, by rw [← pJ.toExample_inst]; exact hft, rfl⟩⟩,
        fun i ↦ by
          have hi : i = 0 := Subsingleton.elim i 0; subst hi
          change vMap (pJ.toExample.tuple 0) = (0, (0, (0, [])))
          rw [pJ.toExample_tuple 0]; exact hv0⟩
    refine ⟨eD, hInstEq.symm, by rw [hout], hsize, IsHomDualityRelativeTo.mk fun e' he'J ↦ ?_⟩
    constructor
    · rintro ⟨f, hf, hfe'⟩
      rw [Finset.mem_singleton.1 hf] at hfe'
      exact (hhom (hfe'.trans he'J)).elim
    · intro hno
      exact (hno eD (Finset.mem_singleton_self _) (he'J.trans hJtoD)).elim

end Semantics

end Papers.arxiv_2312_03407
