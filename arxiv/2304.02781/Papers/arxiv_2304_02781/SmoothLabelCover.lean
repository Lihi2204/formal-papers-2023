module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Inapproximability
   of sufficient reasons for decision trees", arXiv:2304.02781,
   https://arxiv.org/abs/2304.02781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02781.RegularCSP
public import CslibFrontier.Computability.PCP.Approximation.LabelCover
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.Repetition
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
import CslibFrontier.Computability.PCP.Encoded.Count
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact 2-to-1 Incidence Label Cover and Smooth Parallel Repetition

Converts a loopless regular `Graph Bool` CSP into an exact `2`-to-`1` incidence Label Cover
instance `twoToOneIncidence` without parallel edges, and develops Khot-style smooth parallel
repetition `SmoothGame` with exact `2 ^ s`-to-`1` projections, left/right regularity, smoothness
`≤ s / r`, and exponential soundness via `LabelCoverRepetition.one_sub_unsatVal_pow_le`.

## Main definitions

* `projSrc`, `projDst`, `projAt`, `twoToOneIncidence`: exact `2`-to-`1` incidence Label Cover.
* `SubsetChoice`, `SmoothLeft`, `SmoothRight`, `smoothSrc`, `smoothProj`, `smoothEdgeEquiv`:
  smooth parallel repetition.

## Main results

* `card_smoothProj_fiber`, `smoothSrc_injective`, `smooth_completeness`, `smooth_smoothness`,
  `smooth_soundness`.
-/

public section

namespace Papers.arxiv_2304_02781

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Finset

/-! ### Part 3: Exact 2-to-1 Incidence Label Cover `g₀` -/

/-- Source projection for `c : Bool` on `Fin 6` (viewed as `(x, t) ∈ Fin 3 × Fin 2`):
always projects to `x = a / 2 : Fin 3`, exact `2`-to-`1`. -/
@[expose] def projSrc (_c : Bool) (a : Fin 6) : Fin 3 :=
  ⟨a.val / 2, by omega⟩

/-- Destination projection for `c : Bool` on `Fin 6`:
for `false` (`=`), projects to `x = a / 2`; for `true` (`≠`), projects to `x + (t + 1) mod 3`.
Exact `2`-to-`1` for both `c = false` and `c = true`. -/
@[expose] def projDst (c : Bool) (a : Fin 6) : Fin 3 :=
  if c then ⟨(a.val / 2 + (a.val % 2 + 1)) % 3, Nat.mod_lt _ (by omega)⟩
  else ⟨a.val / 2, by omega⟩

/-- Projection for half-edge `(i, side)` of `G`. -/
@[expose] def projAt (G : Graph Bool) (p : ℕ × Bool) : Fin 6 → Fin 3 :=
  if p.2 then projDst (G.edgeAt false p.1).constraint
  else projSrc (G.edgeAt false p.1).constraint

theorem projAt_mk_true (G : Graph Bool) (i : ℕ) :
    projAt G (i, true) = projDst (G.edgeAt false i).constraint := rfl

theorem projAt_mk_false (G : Graph Bool) (i : ℕ) :
    projAt G (i, false) = projSrc (G.edgeAt false i).constraint := rfl

/-- Both `projSrc c` and `projDst c` are exact `2`-to-`1` on `Fin 6 → Fin 3`. -/
theorem card_fiber_projSrc (c : Bool) (y : Fin 3) :
    (Finset.univ.filter fun a : Fin 6 => projSrc c a = y).card = 2 := by
  cases c <;> fin_cases y <;> decide

theorem card_fiber_projDst (c : Bool) (y : Fin 3) :
    (Finset.univ.filter fun a : Fin 6 => projDst c a = y).card = 2 := by
  cases c <;> fin_cases y <;> decide

theorem card_fiber_projAt (G : Graph Bool) (p : ℕ × Bool) (y : Fin 3) :
    (Finset.univ.filter fun a : Fin 6 => projAt G p a = y).card = 2 := by
  unfold projAt
  split_ifs
  · exact card_fiber_projDst _ y
  · exact card_fiber_projSrc _ y

/-- Every pair `(x, y)` satisfying `colorEval c x y = true` is realized by some `a : Fin 6`. -/
theorem exists_fin6_of_colorEval {c : Bool} {x y : Fin 3} (h : colorEval c x y = true) :
    ∃ a : Fin 6, projSrc c a = x ∧ projDst c a = y := by
  revert h
  cases c <;> fin_cases x <;> fin_cases y <;> decide

/-- Every `a : Fin 6` projects to a pair satisfying `colorEval c`. -/
theorem colorEval_projSrc_projDst (c : Bool) (a : Fin 6) :
    colorEval c (projSrc c a) (projDst c a) = true := by
  cases c <;> fin_cases a <;> decide

/-- Exact `2`-to-`1` incidence Label Cover `g₀` of a `Graph Bool`. -/
@[expose] def twoToOneIncidence (G : Graph Bool) : Graph (Fin 6 → Fin 3) :=
  ⟨G.vertices + G.edges.length,
   G.edges.zipIdx.flatMap fun p =>
     [⟨p.2, p.1.src, projSrc p.1.constraint⟩,
      ⟨p.2, p.1.dst, projDst p.1.constraint⟩]⟩

/-- `twoToOneIncidence G` has `2 * G.edges.length` edges. -/
theorem length_edges_twoToOneIncidence (G : Graph Bool) :
    (twoToOneIncidence G).edges.length = 2 * G.edges.length := by
  simp [twoToOneIncidence, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]

/-- `twoToOneIncidence G` has no parallel edges whenever `G` is loopless. -/
theorem noParallelEdges_twoToOneIncidence {G : Graph Bool} (hG : G.IsLoopless) :
    (twoToOneIncidence G).NoParallelEdges := by
  unfold Graph.NoParallelEdges twoToOneIncidence
  rw [List.map_flatMap, List.nodup_flatMap]
  exact ⟨fun p hp => by simp [hG p.1 (List.fst_mem_of_mem_zipIdx hp)],
    List.Pairwise.of_map Prod.snd (fun p q hne => by simp [Function.onFun, Ne.symm hne])
      (by simpa only [List.zipIdx_map_snd, List.Nodup] using List.nodup_range')⟩

/-- Completeness of `twoToOneIncidence`. -/
theorem satisfiable_twoToOneIncidence {G : Graph Bool}
    (hG : (G.toGraph colorEval).Satisfiable) :
    ((twoToOneIncidence G).toGraph projectionEval).Satisfiable := by
  classical
  obtain ⟨σ, hσ⟩ := hG
  let pick (i : ℕ) : Fin 6 :=
    if hi : i < G.edges.length then
      (exists_fin6_of_colorEval (hσ ⟨i, hi⟩)).choose
    else 0
  refine (satisfiable_toGraph_projectionEval_iff _).2 ⟨pick, σ, fun e he => ?_⟩
  obtain ⟨⟨d, i⟩, hdi, he⟩ := List.mem_flatMap.1 he
  have hi : i < G.edges.length := by
    have := List.mk_mem_zipIdx_iff_getElem?.1 hdi
    exact List.getElem?_eq_some_iff.1 this |>.1
  have hd : G.edges.get ⟨i, hi⟩ = d := by
    have := List.mk_mem_zipIdx_iff_getElem?.1 hdi
    simpa [List.get_eq_getElem] using (List.getElem?_eq_some_iff.1 this).2
  have hspec := (exists_fin6_of_colorEval (hσ ⟨i, hi⟩)).choose_spec
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  simp only [List.get_eq_getElem] at hd
  rcases he with rfl | rfl
  · simpa [pick, hi, hd, Graph.toGraph] using hspec.1
  · simpa [pick, hi, hd, Graph.toGraph] using hspec.2

/-- Soundness of `twoToOneIncidence`: loses at most a factor of `2` in `unsatVal`. -/
theorem half_unsatVal_le_twoToOneIncidence (G : Graph Bool) :
    (G.toGraph colorEval).unsatVal / 2 ≤
      ((twoToOneIncidence G).toGraph projectionEval).unsatVal := by
  refine (ConstraintGraph.le_unsatVal_iff _).2 fun τ => ?_
  have hcnt : G.edges.countP (fun d => !colorEval d.constraint (τ d.src).2 (τ d.dst).2) ≤
      (twoToOneIncidence G).edges.countP
        (fun d => !projectionEval d.constraint (τ d.src) (τ d.dst)) := by
    have hzip : G.edges.countP (fun d => !colorEval d.constraint (τ d.src).2 (τ d.dst).2) =
        G.edges.zipIdx.countP
          ((fun d : Edge Bool => !colorEval d.constraint (τ d.src).2 (τ d.dst).2) ∘ Prod.fst) := by
      rw [← List.countP_map, List.zipIdx_map_fst]
    rw [hzip, twoToOneIncidence, List.countP_flatMap]
    have haux : ∀ (l : List (Edge Bool × ℕ)),
        l.countP (fun p => !colorEval p.1.constraint (τ p.1.src).2 (τ p.1.dst).2) ≤
        (l.map fun p =>
          ([⟨p.2, p.1.src, projSrc p.1.constraint⟩,
            ⟨p.2, p.1.dst, projDst p.1.constraint⟩] : List (Edge (Fin 6 → Fin 3))).countP
            (fun d => !projectionEval d.constraint (τ d.src) (τ d.dst))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p ps ih =>
        rw [List.countP_cons, List.map_cons, List.sum_cons]
        by_cases hbad : colorEval p.1.constraint (τ p.1.src).2 (τ p.1.dst).2 = true
        · simp only [hbad, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          omega
        · have hgood := colorEval_projSrc_projDst p.1.constraint (τ p.2).1
          have hnb : ¬(projSrc p.1.constraint (τ p.2).1 = (τ p.1.src).2 ∧
              projDst p.1.constraint (τ p.2).1 = (τ p.1.dst).2) := by
            rintro ⟨h1, h2⟩
            rw [h1, h2] at hgood
            exact hbad hgood
          have hhead : 1 ≤ ([⟨p.2, p.1.src, projSrc p.1.constraint⟩,
              ⟨p.2, p.1.dst, projDst p.1.constraint⟩] : List (Edge (Fin 6 → Fin 3))).countP
              (fun d => !projectionEval d.constraint (τ d.src) (τ d.dst)) := by
            by_cases h1 : projSrc p.1.constraint (τ p.2).1 = (τ p.1.src).2 <;>
              by_cases h2 : projDst p.1.constraint (τ p.2).1 = (τ p.1.dst).2 <;>
              simp [projectionEval, h1, h2] at hnb ⊢
          have hnot : (!colorEval p.1.constraint (τ p.1.src).2 (τ p.1.dst).2) = true := by
            cases hc : colorEval p.1.constraint (τ p.1.src).2 (τ p.1.dst).2 <;> simp_all
          rw [hnot]
          simp only [↓reduceIte]
          omega
    exact haux G.edges.zipIdx
  have hval := (G.toGraph colorEval).unsatVal_le (fun v => (τ v).2)
  rw [Graph.unsatFrac_toGraph] at hval
  rw [Graph.unsatFrac_toGraph, length_edges_twoToOneIncidence]
  have hcntR : (G.edges.countP (fun d => !colorEval d.constraint (τ d.src).2 (τ d.dst).2) : ℝ) ≤
      ((twoToOneIncidence G).edges.countP
        (fun d => !projectionEval d.constraint (τ d.src) (τ d.dst)) : ℝ) :=
    Nat.cast_le.2 hcnt
  calc (G.toGraph colorEval).unsatVal / 2
      ≤ (G.edges.countP (fun d => !colorEval d.constraint (τ d.src).2 (τ d.dst).2) : ℝ) /
          G.edges.length / 2 := by gcongr
    _ ≤ ((twoToOneIncidence G).edges.countP
          (fun d => !projectionEval d.constraint (τ d.src) (τ d.dst)) : ℝ) /
          G.edges.length / 2 := by gcongr
    _ = _ := by push_cast; ring

/-! ### Part 4: Khot's Smooth Parallel Repetition `SmoothGame r s G` -/

/-- The finite type of `s`-element subsets of `Fin r`. -/
abbrev SubsetChoice (r s : ℕ) := {S : Finset (Fin r) // S.card = s}

/-- Increasing enumeration of the `s` active coordinates `S`. -/
@[expose] noncomputable def orderEmb {r s : ℕ} (S : SubsetChoice r s) : Fin s ↪o Fin r :=
  S.val.orderEmbOfFin S.prop

/-- Increasing enumeration of the `r - s` inactive coordinates `Sᶜ`. -/
@[expose] noncomputable def complEmb {r s : ℕ} (S : SubsetChoice r s) : Fin (r - s) ↪o Fin r :=
  S.valᶜ.orderEmbOfFin (by simp [Finset.card_compl, S.prop])

/-- Disjoint union decomposition `Fin s ⊕ Fin (r - s) ≃ Fin r` induced by `S`. -/
@[expose] noncomputable def splitEquiv {r s : ℕ} (S : SubsetChoice r s) :
    Fin s ⊕ Fin (r - s) ≃ Fin r :=
  Equiv.ofBijective (Sum.elim (orderEmb S) (complEmb S)) (by
    have hinj : Function.Injective (Sum.elim (orderEmb S) (complEmb S)) := by
      rintro (i | i) (j | j) h
      · exact congrArg Sum.inl ((orderEmb S).injective h)
      · exfalso
        simp only [Sum.elim_inl, Sum.elim_inr] at h
        have hi : (orderEmb S i : Fin r) ∈ S.val := Finset.orderEmbOfFin_mem S.val S.prop i
        have hj : (complEmb S j : Fin r) ∈ S.valᶜ :=
          Finset.orderEmbOfFin_mem S.valᶜ _ j
        rw [h] at hi
        exact Finset.mem_compl.1 hj hi
      · exfalso
        simp only [Sum.elim_inr, Sum.elim_inl] at h
        have hi : (complEmb S i : Fin r) ∈ S.valᶜ :=
          Finset.orderEmbOfFin_mem S.valᶜ _ i
        have hj : (orderEmb S j : Fin r) ∈ S.val := Finset.orderEmbOfFin_mem S.val S.prop j
        rw [h] at hi
        exact Finset.mem_compl.1 hi hj
      · exact congrArg Sum.inr ((complEmb S).injective h)
    have hcard : Fintype.card (Fin s ⊕ Fin (r - s)) = Fintype.card (Fin r) := by
      have hsr : s ≤ r := by
        have := Finset.card_le_univ S.val
        simpa [S.prop] using this
      simp [Fintype.card_sum]
      omega
    exact (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩)

@[simp]
theorem splitEquiv_inl {r s : ℕ} (S : SubsetChoice r s) (j : Fin s) :
    splitEquiv S (.inl j) = orderEmb S j := rfl

@[simp]
theorem splitEquiv_inr {r s : ℕ} (S : SubsetChoice r s) (j : Fin (r - s)) :
    splitEquiv S (.inr j) = complEmb S j := rfl

/-- Left vertices of the `(r, s)`-smooth repetition of `G`: `r`-tuples of edges of `G`. -/
abbrev SmoothLeft (G : Graph Bool) (r : ℕ) := Fin r → Fin G.edges.length

/-- Right vertices of the `(r, s)`-smooth repetition of `G`. -/
abbrev SmoothRight (G : Graph Bool) (r s : ℕ) :=
  SubsetChoice r s × (Fin s → Fin G.vertices) × (Fin (r - s) → Fin G.edges.length)

/-- Endpoint vertex of half-edge `(i, side)` in `G`. -/
@[expose] def halfEndpoint (G : Graph Bool) (p : Fin G.edges.length × Bool) : ℕ :=
  if p.2 then (G.edges.get p.1).dst else (G.edges.get p.1).src

/-- Equivalence between `Fin (incEdges G v).length` and `{p : Fin G.edges.length × Bool //
halfEndpoint G p = v}` for any graph `G`. -/
@[expose] noncomputable def incEdgeAt (G : Graph Bool) (v : ℕ)
    (ι : Fin (incEdges G v).length) : Fin G.edges.length × Bool :=
  let p := (incEdges G v).get ι
  have hp := (mem_incEdges_iff G v p).1 (List.get_mem _ _)
  (⟨p.1, hp.1⟩, p.2)

theorem val_fst_incEdgeAt (G : Graph Bool) (v : ℕ) (ι : Fin (incEdges G v).length) :
    (incEdgeAt G v ι).1.val = ((incEdges G v).get ι).1 := rfl

theorem snd_incEdgeAt (G : Graph Bool) (v : ℕ) (ι : Fin (incEdges G v).length) :
    (incEdgeAt G v ι).2 = ((incEdges G v).get ι).2 := rfl

theorem halfEndpoint_incEdgeAt (G : Graph Bool) (v : ℕ) (ι : Fin (incEdges G v).length) :
    halfEndpoint G (incEdgeAt G v ι) = v := by
  have hp := (mem_incEdges_iff G v ((incEdges G v).get ι)).1 (List.get_mem _ _)
  have h2 := hp.2
  simp only [Graph.edgeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp.1,
    Option.getD_some] at h2
  simp only [halfEndpoint, incEdgeAt, List.get_eq_getElem]
  exact h2

theorem incEdgeAt_injective (G : Graph Bool) (v : ℕ) :
    Function.Injective (incEdgeAt G v) := by
  intro i j h
  have hval : (incEdges G v).get i = (incEdges G v).get j := by
    have h1 := congrArg (fun p => p.1.val) h
    have h2 := congrArg Prod.snd h
    exact Prod.ext h1 h2
  exact (List.nodup_iff_injective_get.1 (nodup_incEdges G v)) hval

/-- Left endpoint of the smooth-repetition edge `(v, ι)` (where `v = (S, v_S, u_bar)` and
`ι j : Fin (incEdges G (v_S j)).length`). -/
@[expose] noncomputable def smoothSrc (G : Graph Bool) {r s : ℕ}
    (v : SmoothRight G r s)
    (ι : ∀ j : Fin s, Fin (incEdges G (v.2.1 j).val).length) : SmoothLeft G r :=
  fun i =>
    match (splitEquiv v.1).symm i with
    | .inl j => (incEdgeAt G (v.2.1 j).val (ι j)).1
    | .inr j => v.2.2 j

theorem smoothSrc_orderEmb (G : Graph Bool) {r s : ℕ} (v : SmoothRight G r s)
    (ι : ∀ j : Fin s, Fin (incEdges G (v.2.1 j).val).length) (j : Fin s) :
    smoothSrc G v ι (orderEmb v.1 j) = (incEdgeAt G (v.2.1 j).val (ι j)).1 := by
  simp [smoothSrc, ← splitEquiv_inl]

theorem smoothSrc_complEmb (G : Graph Bool) {r s : ℕ} (v : SmoothRight G r s)
    (ι : ∀ j : Fin s, Fin (incEdges G (v.2.1 j).val).length) (j : Fin (r - s)) :
    smoothSrc G v ι (complEmb v.1 j) = v.2.2 j := by
  simp [smoothSrc, ← splitEquiv_inr]

/-- Projection of the smooth-repetition edge `(v, ι)` on alphabet `(Fin r → Fin 6) →
((Fin s → Fin 3) × (Fin (r - s) → Fin 6))`. -/
@[expose] noncomputable def smoothProj (G : Graph Bool) {r s : ℕ}
    (v : SmoothRight G r s)
    (ι : ∀ j : Fin s, Fin (incEdges G (v.2.1 j).val).length)
    (a : Fin r → Fin 6) : (Fin s → Fin 3) × (Fin (r - s) → Fin 6) :=
  (fun j =>
    let p := incEdgeAt G (v.2.1 j).val (ι j)
    projAt G (p.1.val, p.2) (a (orderEmb v.1 j)),
   fun j => a (complEmb v.1 j))

theorem fst_smoothProj (G : Graph Bool) {r s : ℕ} (v : SmoothRight G r s)
    (ι : ∀ j : Fin s, Fin (incEdges G (v.2.1 j).val).length) (a : Fin r → Fin 6)
    (j : Fin s) :
    (smoothProj G v ι a).1 j =
      projAt G ((incEdgeAt G (v.2.1 j).val (ι j)).1.val,
        (incEdgeAt G (v.2.1 j).val (ι j)).2) (a (orderEmb v.1 j)) := rfl

theorem snd_smoothProj (G : Graph Bool) {r s : ℕ} (v : SmoothRight G r s)
    (ι : ∀ j : Fin s, Fin (incEdges G (v.2.1 j).val).length) (a : Fin r → Fin 6)
    (j : Fin (r - s)) :
    (smoothProj G v ι a).2 j = a (complEmb v.1 j) := rfl

/-- **Exact `2 ^ s`-to-`1` projections**: every fiber of `smoothProj G v ι` has cardinality `2 ^ s`.
-/
theorem card_smoothProj_fiber (G : Graph Bool) {r s : ℕ}
    (v : SmoothRight G r s)
    (ι : ∀ j : Fin s, Fin (incEdges G (v.2.1 j).val).length)
    (b : (Fin s → Fin 3) × (Fin (r - s) → Fin 6)) :
    (Finset.univ.filter fun a : Fin r → Fin 6 => smoothProj G v ι a = b).card = 2 ^ s := by
  classical
  let e : (Fin r → Fin 6) ≃ (Fin s → Fin 6) × (Fin (r - s) → Fin 6) :=
    (Equiv.arrowCongr (splitEquiv v.1).symm (Equiv.refl _)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  have hcard :
      (Finset.univ.filter fun a : Fin r → Fin 6 => smoothProj G v ι a = b).card =
      (Finset.univ.filter fun q : (Fin s → Fin 6) × (Fin (r - s) → Fin 6) =>
        (∀ j : Fin s,
          projAt G ((incEdgeAt G (v.2.1 j).val (ι j)).1.val,
            (incEdgeAt G (v.2.1 j).val (ι j)).2) (q.1 j) = b.1 j) ∧
        q.2 = b.2).card := by
    refine Finset.card_bij (fun a _ => e a) (fun a ha => ?_)
      (fun a₁ _ a₂ _ h => e.injective h) (fun q hq => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      constructor
      · intro j
        have := congrFun (congrArg Prod.fst ha) j
        simpa [e, smoothProj] using this
      · funext j
        have := congrFun (congrArg Prod.snd ha) j
        simpa [e, smoothProj] using this
    · refine ⟨e.symm q, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · simpa [e, smoothProj, ← splitEquiv_inl, Equiv.sumArrowEquivProdArrow] using hq.1 j
      · simpa [e, smoothProj, ← splitEquiv_inr, Equiv.sumArrowEquivProdArrow] using
          congrFun hq.2 j
  rw [hcard]
  have hprod :
      (Finset.univ.filter fun q : (Fin s → Fin 6) × (Fin (r - s) → Fin 6) =>
        (∀ j : Fin s,
          projAt G ((incEdgeAt G (v.2.1 j).val (ι j)).1.val,
            (incEdgeAt G (v.2.1 j).val (ι j)).2) (q.1 j) = b.1 j) ∧
        q.2 = b.2).card =
      (Finset.univ.filter fun f : Fin s → Fin 6 =>
        ∀ j : Fin s,
          projAt G ((incEdgeAt G (v.2.1 j).val (ι j)).1.val,
            (incEdgeAt G (v.2.1 j).val (ι j)).2) (f j) = b.1 j).card := by
    refine Finset.card_bij (fun q _ => q.1) (fun q hq => ?_) (fun q₁ hq₁ q₂ hq₂ h => ?_)
      (fun f hf => ⟨(f, b.2), ?_, rfl⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq.1
    · exact Prod.ext h (((Finset.mem_filter.1 hq₁).2).2.trans ((Finset.mem_filter.1 hq₂).2).2.symm)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact ⟨hf, trivial⟩
  rw [hprod]
  have hpi :
      (Finset.univ.filter fun f : Fin s → Fin 6 =>
        ∀ j : Fin s,
          projAt G ((incEdgeAt G (v.2.1 j).val (ι j)).1.val,
            (incEdgeAt G (v.2.1 j).val (ι j)).2) (f j) = b.1 j) =
      Fintype.piFinset fun j : Fin s =>
        Finset.univ.filter fun a : Fin 6 =>
          projAt G ((incEdgeAt G (v.2.1 j).val (ι j)).1.val,
            (incEdgeAt G (v.2.1 j).val (ι j)).2) a = b.1 j := by
    ext f
    simp [Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset]
  simp [card_fiber_projAt]

/-- **No parallel edges at any right vertex**: when `G` is loopless, `ι ↦ smoothSrc G v ι` is
injective. -/
theorem smoothSrc_injective {G : Graph Bool} (hloop : G.IsLoopless) {r s : ℕ}
    (v : SmoothRight G r s) :
    Function.Injective (smoothSrc G v) := by
  intro ι₁ ι₂ h
  funext j
  have hj := congrFun h (orderEmb v.1 j)
  simp only [smoothSrc, ← splitEquiv_inl, Equiv.symm_apply_apply] at hj
  have hside : (incEdgeAt G (v.2.1 j).val (ι₁ j)).2 = (incEdgeAt G (v.2.1 j).val (ι₂ j)).2 := by
    have he1 := halfEndpoint_incEdgeAt G (v.2.1 j).val (ι₁ j)
    have he2 := halfEndpoint_incEdgeAt G (v.2.1 j).val (ι₂ j)
    unfold halfEndpoint at he1 he2
    rw [hj] at he1
    have hne : (G.edges.get (incEdgeAt G (v.2.1 j).val (ι₂ j)).1).src ≠
        (G.edges.get (incEdgeAt G (v.2.1 j).val (ι₂ j)).1).dst :=
      hloop _ (List.get_mem _ _)
    cases h1 : (incEdgeAt G (v.2.1 j).val (ι₁ j)).2 <;>
      cases h2 : (incEdgeAt G (v.2.1 j).val (ι₂ j)).2 <;>
      simp_all
  exact incEdgeAt_injective G (v.2.1 j).val (Prod.ext hj hside)

/-- **Uniform incidence bijection** for a well-formed `D'`-regular graph `G`:
`(v, ι)` (where `v ∈ SmoothRight G r s` and `ι : Fin s → Fin D'`) is in explicit bijection with
`(u, S, side_S)` (where `u ∈ SmoothLeft G r`, `S ∈ SubsetChoice r s`, `side_S : Fin s → Bool`),
with left endpoint `u` and active sides `side_S`. -/
@[expose] noncomputable def smoothEdgeEquiv {G : Graph Bool} {D' r s : ℕ}
    (hreg : ∀ v < G.vertices, (incEdges G v).length = D')
    (hwf : G.WellFormed) :
    (SmoothRight G r s × (Fin s → Fin D')) ≃
      (SmoothLeft G r × SubsetChoice r s × (Fin s → Bool)) :=
  let toFun : SmoothRight G r s × (Fin s → Fin D') →
      SmoothLeft G r × SubsetChoice r s × (Fin s → Bool) := fun ⟨v, ι⟩ =>
    let ι' : ∀ j : Fin s, Fin (incEdges G (v.2.1 j).val).length :=
      fun j => Fin.cast (hreg (v.2.1 j).val (v.2.1 j).isLt).symm (ι j)
    (smoothSrc G v ι', v.1, fun j => (incEdgeAt G (v.2.1 j).val (ι' j)).2)
  let invFun : SmoothLeft G r × SubsetChoice r s × (Fin s → Bool) →
      SmoothRight G r s × (Fin s → Fin D') := fun ⟨u, S, side⟩ =>
    let v_S : Fin s → Fin G.vertices := fun j =>
      let e := G.edges.get (u (orderEmb S j))
      if side j then ⟨e.dst, (hwf _ (List.get_mem _ _)).2⟩
      else ⟨e.src, (hwf _ (List.get_mem _ _)).1⟩
    let u_bar : Fin (r - s) → Fin G.edges.length := fun j => u (complEmb S j)
    let ι : Fin s → Fin D' := fun j =>
      have hmem : ((u (orderEmb S j)).val, side j) ∈ incEdges G (v_S j).val := by
        rw [mem_incEdges_iff]
        refine ⟨(u (orderEmb S j)).isLt, ?_⟩
        simp only [v_S, Graph.edgeAt, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (u (orderEmb S j)).isLt, Option.getD_some, List.get_eq_getElem]
        cases side j <;> simp
      let idx := (incEdges G (v_S j).val).idxOf ((u (orderEmb S j)).val, side j)
      have hlt : idx < D' := by
        rw [← hreg (v_S j).val (v_S j).isLt]
        exact List.idxOf_lt_length_iff.2 hmem
      ⟨idx, hlt⟩
    ((S, v_S, u_bar), ι)
  { toFun := toFun
    invFun := invFun
    left_inv := fun ⟨⟨S, v_S, u_bar⟩, ι⟩ => by
      have hv_eq : (invFun (toFun ((S, v_S, u_bar), ι))).1.2.1 = v_S := by
        funext j
        have hhe := halfEndpoint_incEdgeAt G (v_S j).val
          (Fin.cast (hreg (v_S j).val (v_S j).isLt).symm (ι j))
        apply Fin.ext
        simp only [invFun, toFun, smoothSrc, ← splitEquiv_inl, Equiv.symm_apply_apply]
        unfold halfEndpoint at hhe
        cases hside : (incEdgeAt G (v_S j).val
            (Fin.cast (hreg (v_S j).val (v_S j).isLt).symm (ι j))).2 <;>
          simpa [hside] using hhe
      have hu_eq : (invFun (toFun ((S, v_S, u_bar), ι))).1.2.2 = u_bar := by
        funext j
        simp [invFun, toFun, smoothSrc, ← splitEquiv_inr]
      have hι_eq : (invFun (toFun ((S, v_S, u_bar), ι))).2 = ι := by
        funext j
        have hval : (invFun (toFun ((S, v_S, u_bar), ι))).1.2.1 j = v_S j :=
          congrFun hv_eq j
        simp only [invFun, toFun, smoothSrc, ← splitEquiv_inl, Equiv.symm_apply_apply] at hval
        let ιj : Fin (incEdges G (v_S j).val).length :=
          Fin.cast (hreg (v_S j).val (v_S j).isLt).symm (ι j)
        apply Fin.ext
        simp only [invFun, toFun, smoothSrc, ← splitEquiv_inl, Equiv.symm_apply_apply]
        have hget : ((incEdges G (v_S j).val).get ιj) =
            ((incEdgeAt G (v_S j).val ιj).1.val, (incEdgeAt G (v_S j).val ιj).2) := rfl
        have hidx : (incEdges G (v_S j).val).idxOf
            ((incEdgeAt G (v_S j).val ιj).1.val, (incEdgeAt G (v_S j).val ιj).2) = ιj.val := by
          rw [← hget, List.get_eq_getElem,
            List.Nodup.idxOf_getElem (nodup_incEdges G (v_S j).val)]
        have hcast : ∀ (w₁ w₂ : Fin G.vertices) (hw : w₁ = w₂) (p : ℕ × Bool),
            (incEdges G w₁).idxOf p = (incEdges G w₂).idxOf p := by
          rintro _ _ rfl _; rfl
        have hsub := hcast _ (v_S j) hval
          ((incEdgeAt G (v_S j).val ιj).1.val, (incEdgeAt G (v_S j).val ιj).2)
        exact hsub.trans hidx
      exact Prod.ext (Prod.ext rfl (Prod.ext hv_eq hu_eq)) hι_eq
    right_inv := fun ⟨u, S, side⟩ => by
      have hsrc : ∀ j : Fin s,
          let v_S_j : Fin G.vertices :=
            if side j then ⟨(G.edges.get (u (orderEmb S j))).dst, (hwf _ (List.get_mem _ _)).2⟩
            else ⟨(G.edges.get (u (orderEmb S j))).src, (hwf _ (List.get_mem _ _)).1⟩
          let ι' := Fin.cast (hreg v_S_j.val v_S_j.isLt).symm ((invFun (u, S, side)).2 j)
          incEdgeAt G v_S_j.val ι' = (u (orderEmb S j), side j) := by
        intro j
        set v_S_j : Fin G.vertices :=
          if side j then ⟨(G.edges.get (u (orderEmb S j))).dst, (hwf _ (List.get_mem _ _)).2⟩
          else ⟨(G.edges.get (u (orderEmb S j))).src, (hwf _ (List.get_mem _ _)).1⟩
        have hmem : ((u (orderEmb S j)).val, side j) ∈ incEdges G v_S_j.val := by
          rw [mem_incEdges_iff]
          refine ⟨(u (orderEmb S j)).isLt, ?_⟩
          simp only [v_S_j, Graph.edgeAt, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (u (orderEmb S j)).isLt, Option.getD_some,
            List.get_eq_getElem]
          cases side j <;> simp
        have hlt : (incEdges G v_S_j.val).idxOf ((u (orderEmb S j)).val, side j) <
            (incEdges G v_S_j.val).length := List.idxOf_lt_length_iff.2 hmem
        have hget : (incEdges G v_S_j.val).get ⟨_, hlt⟩ = ((u (orderEmb S j)).val, side j) :=
          List.idxOf_get hlt
        apply Prod.ext
        · apply Fin.ext
          simp [incEdgeAt, invFun, v_S_j]
        · simp [incEdgeAt, invFun, v_S_j]
      have hu_eq : (toFun (invFun (u, S, side))).1 = u := by
        funext i
        obtain ⟨x, rfl⟩ := (splitEquiv S).surjective i
        cases x with
        | inl j =>
          simp only [toFun, invFun, smoothSrc, Equiv.symm_apply_apply]
          exact congrArg Prod.fst (hsrc j)
        | inr j =>
          simp only [toFun, invFun, smoothSrc, Equiv.symm_apply_apply]
          rfl
      have hside_eq : (toFun (invFun (u, S, side))).2.2 = side := by
        funext j
        exact congrArg Prod.snd (hsrc j)
      exact Prod.ext hu_eq (Prod.ext rfl hside_eq) }

/-- **Smoothness of `SmoothGame`**: for any fixed left vertex `u` and distinct labels `a ≠ a'` in
`Fin r → Fin 6`, at most a fraction `s / r` of the edges incident to `u` map `a` and `a'` to the
same right label. -/
theorem smooth_smoothness {G : Graph Bool} {D' r s : ℕ} (hr : 0 < r) (hs : 1 ≤ s) (hsr : s ≤ r)
    (hreg : ∀ v < G.vertices, (incEdges G v).length = D')
    (hwf : G.WellFormed)
    (u : SmoothLeft G r) {a a' : Fin r → Fin 6} (haa' : a ≠ a') :
    ((Finset.univ.filter fun p : SubsetChoice r s × (Fin s → Bool) =>
      let q := (smoothEdgeEquiv hreg hwf).symm (u, p)
      let ι' := fun j => Fin.cast (hreg (q.1.2.1 j).val (q.1.2.1 j).isLt).symm (q.2 j)
      smoothProj G q.1 ι' a = smoothProj G q.1 ι' a').card : ℝ) /
      ((Fintype.card (SubsetChoice r s) * 2 ^ s : ℕ) : ℝ) ≤ (s : ℝ) / (r : ℝ) := by
  classical
  have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, a i₀ ≠ a' i₀ := by
    by_contra h
    push Not at h
    exact haa' (funext h)
  have hsub : (Finset.univ.filter fun p : SubsetChoice r s × (Fin s → Bool) =>
      let q := (smoothEdgeEquiv hreg hwf).symm (u, p)
      let ι' := fun j => Fin.cast (hreg (q.1.2.1 j).val (q.1.2.1 j).isLt).symm (q.2 j)
      smoothProj G q.1 ι' a = smoothProj G q.1 ι' a').card ≤
      (Finset.univ.filter fun S : SubsetChoice r s => i₀ ∈ S.val).card * 2 ^ s := by
    have hle : (Finset.univ.filter fun p : SubsetChoice r s × (Fin s → Bool) =>
        let q := (smoothEdgeEquiv hreg hwf).symm (u, p)
        let ι' := fun j => Fin.cast (hreg (q.1.2.1 j).val (q.1.2.1 j).isLt).symm (q.2 j)
        smoothProj G q.1 ι' a = smoothProj G q.1 ι' a').card ≤
        ((Finset.univ.filter fun S : SubsetChoice r s => i₀ ∈ S.val) ×ˢ
          (Finset.univ : Finset (Fin s → Bool))).card := by
      refine Finset.card_le_card fun ⟨S, side⟩ hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true] at hp ⊢
      by_contra hnot
      have hmemc : i₀ ∈ S.valᶜ := Finset.mem_compl.2 hnot
      obtain ⟨j, hj⟩ : ∃ j : Fin (r - s), complEmb S j = i₀ := by
        have hcard : S.valᶜ.card = r - s := by simp [Finset.card_compl, S.prop]
        exact ⟨(S.valᶜ.orderIsoOfFin hcard).symm ⟨i₀, hmemc⟩, by
          simp [complEmb, Finset.orderEmbOfFin]⟩
      have h2 := congrFun (congrArg Prod.snd hp) j
      simp only [smoothProj, smoothEdgeEquiv] at h2
      exact hi₀ (hj ▸ h2)
    simpa [Finset.card_product, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hle
  have hcard_all : Fintype.card (SubsetChoice r s) = Nat.choose r s := by
    have h := Finset.card_powersetCard s (Finset.univ : Finset (Fin r))
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [← h]
    refine Finset.card_bij (fun S _ => S.val)
      (fun S _ => Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, S.prop⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun T hT => ⟨⟨T, (Finset.mem_powersetCard.1 hT).2⟩, Finset.mem_univ _, rfl⟩)
  have hcard_hit : (Finset.univ.filter fun S : SubsetChoice r s => i₀ ∈ S.val).card =
      Nat.choose (r - 1) (s - 1) := by
    let hitSet := (Finset.univ.erase i₀).powersetCard (s - 1)
    have hcard_hitSet : hitSet.card = Nat.choose (r - 1) (s - 1) := by
      simp [hitSet, Finset.card_powersetCard, Finset.card_erase_of_mem]
    rw [← hcard_hitSet]
    refine Finset.card_bij (fun S _ => S.val.erase i₀) (fun S hS => ?_) (fun S₁ hS₁ S₂ hS₂ h => ?_)
      (fun T hT => ?_)
    · have hi : i₀ ∈ S.val := (Finset.mem_filter.1 hS).2
      refine Finset.mem_powersetCard.2 ⟨Finset.erase_subset_erase i₀ (Finset.subset_univ _), ?_⟩
      rw [Finset.card_erase_of_mem hi, S.prop]
    · have h1 : i₀ ∈ S₁.val := (Finset.mem_filter.1 hS₁).2
      have h2 : i₀ ∈ S₂.val := (Finset.mem_filter.1 hS₂).2
      apply Subtype.ext
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, h]
    · obtain ⟨hsubT, hcardT⟩ := Finset.mem_powersetCard.1 hT
      have hnot : i₀ ∉ T := fun h => (Finset.mem_erase.1 (hsubT h)).1 rfl
      refine ⟨⟨insert i₀ T, ?_⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
        Finset.erase_insert hnot⟩
      rw [Finset.card_insert_of_notMem hnot, hcardT]
      omega
  have hchoose : Nat.choose (r - 1) (s - 1) * r = s * Nat.choose r s := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    have := Nat.add_one_mul_choose_eq r' s'
    simpa [Nat.succ_sub_one] using
      (by linarith : Nat.choose r' s' * (r' + 1) = (s' + 1) * Nat.choose (r' + 1) (s' + 1))
  have hch_pos : 0 < Nat.choose r s := Nat.choose_pos hsr
  have hdenom : (0 : ℝ) < (Fintype.card (SubsetChoice r s) * 2 ^ s : ℕ) := by
    rw [hcard_all]
    positivity
  rw [div_le_div_iff₀ hdenom (Nat.cast_pos.2 hr)]
  have h1 : ((Finset.univ.filter fun p : SubsetChoice r s × (Fin s → Bool) =>
      let q := (smoothEdgeEquiv hreg hwf).symm (u, p)
      let ι' := fun j => Fin.cast (hreg (q.1.2.1 j).val (q.1.2.1 j).isLt).symm (q.2 j)
      smoothProj G q.1 ι' a = smoothProj G q.1 ι' a').card : ℝ) *
      (r : ℝ) ≤ ((Nat.choose (r - 1) (s - 1) * 2 ^ s : ℕ) : ℝ) * (r : ℝ) := by
    rw [← hcard_hit]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hsub) (Nat.cast_nonneg _)
  refine h1.trans_eq ?_
  rw [hcard_all]
  have hchR : (Nat.choose (r - 1) (s - 1) : ℝ) * (r : ℝ) = (s : ℝ) * (Nat.choose r s : ℝ) := by
    exact_mod_cast hchoose
  push_cast
  calc (Nat.choose (r - 1) (s - 1) : ℝ) * (2 : ℝ) ^ s * (r : ℝ)
      = ((Nat.choose (r - 1) (s - 1) : ℝ) * (r : ℝ)) * (2 : ℝ) ^ s := by ring
    _ = (s : ℝ) * (Nat.choose r s : ℝ) * (2 : ℝ) ^ s := by rw [hchR]
    _ = (s : ℝ) * ((Nat.choose r s : ℝ) * (2 : ℝ) ^ s) := by ring

/-- **Completeness of `SmoothGame`**: if `G` is satisfiable, some `(ℓ, r_lab)` satisfies every
smooth-repetition edge. -/
theorem smooth_completeness {G : Graph Bool} (hsat : (G.toGraph colorEval).Satisfiable)
    {r s : ℕ} :
    ∃ (ℓ : SmoothLeft G r → (Fin r → Fin 6))
      (r_lab : SmoothRight G r s → (Fin s → Fin 3) × (Fin (r - s) → Fin 6)),
      ∀ (v : SmoothRight G r s)
        (ι : ∀ j : Fin s, Fin (incEdges G (v.2.1 j).val).length),
        smoothProj G v ι (ℓ (smoothSrc G v ι)) = r_lab v := by
  classical
  obtain ⟨σ, hσ⟩ := hsat
  let pick (i : Fin G.edges.length) : Fin 6 :=
    (exists_fin6_of_colorEval (hσ i)).choose
  let ℓ : SmoothLeft G r → (Fin r → Fin 6) := fun u i => pick (u i)
  let r_lab : SmoothRight G r s → (Fin s → Fin 3) × (Fin (r - s) → Fin 6) :=
    fun v => (fun j => σ (v.2.1 j).val, fun j => pick (v.2.2 j))
  refine ⟨ℓ, r_lab, fun v ι => ?_⟩
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · simp only [smoothProj, smoothSrc, ℓ, r_lab, ← splitEquiv_inl, Equiv.symm_apply_apply]
    set p := incEdgeAt G (v.2.1 j).val (ι j)
    have hhe := halfEndpoint_incEdgeAt G (v.2.1 j).val (ι j)
    have hspec := (exists_fin6_of_colorEval (hσ p.1)).choose_spec
    simp only [Graph.toGraph] at hspec
    have hget : G.edgeAt false p.1.val = G.edges.get p.1 := by
      simp [Graph.edgeAt, List.getD_eq_getElem?_getD]
    unfold projAt
    rw [hget]
    unfold halfEndpoint at hhe
    change (if p.2 then (G.edges.get p.1).dst else (G.edges.get p.1).src) = (v.2.1 j).val at hhe
    cases hp : p.2
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hhe
      exact hspec.1.trans (congrArg σ hhe)
    · simp only [hp, ↓reduceIte] at hhe
      exact hspec.2.trans (congrArg σ hhe)
  · simp [smoothProj, smoothSrc, ℓ, r_lab, ← splitEquiv_inr]

/-- **Soundness of `SmoothGame`**: for any well-formed, loopless, `D'`-regular `G` with `D' > 0`
and `G.edges ≠ []`, every labeling `(ℓ, r_lab)` satisfies at most a fraction
`(1 - ε ^ 3 / 6000) ^ (s / log₂ 18)` of the smooth-repetition edges, whenever
`ε ≤ ((twoToOneIncidence G).toGraph projectionEval).unsatVal`. -/
theorem smooth_soundness {G : Graph Bool} {D' r s : ℕ}
    (hne : G.edges ≠ [])
    (hloop : G.IsLoopless) (hwf : G.WellFormed)
    (hreg : ∀ v < G.vertices, (incEdges G v).length = D')
    {ε : ℝ} (hε : ε ≤ ((twoToOneIncidence G).toGraph projectionEval).unsatVal)
    (ℓ : SmoothLeft G r → (Fin r → Fin 6))
    (r_lab : SmoothRight G r s → (Fin s → Fin 3) × (Fin (r - s) → Fin 6)) :
    ((Finset.univ.filter fun q : SmoothRight G r s × (Fin s → Fin D') =>
        smoothProj G q.1 (fun j => Fin.cast (hreg (q.1.2.1 j).val (q.1.2.1 j).isLt).symm (q.2 j))
          (ℓ (smoothSrc G q.1
            (fun j => Fin.cast (hreg (q.1.2.1 j).val (q.1.2.1 j).isLt).symm (q.2 j)))) =
        r_lab q.1).card : ℝ) /
      ((Fintype.card (SmoothRight G r s) * D' ^ s : ℕ) : ℝ) ≤
      (1 - ε ^ 3 / 6000) ^ ((s : ℝ) / Real.logb 2 18) := by
  classical
  let g₀ := twoToOneIncidence G
  have hMpos : 0 < G.edges.length := List.length_pos_iff.mpr hne
  have hVpos : 0 < G.vertices := by
    have := (hwf _ (List.get_mem G.edges ⟨0, hMpos⟩)).1
    omega
  have hg₀_len : g₀.edges.length = 2 * G.edges.length := length_edges_twoToOneIncidence G
  have hpow := LabelCoverRepetition.one_sub_unsatVal_pow_le
    (g := g₀) (noParallelEdges_twoToOneIncidence hloop)
    (by simp [Fintype.card_fin] : 2 ≤ Fintype.card (Fin 6) * Fintype.card (Fin 3))
    hε s
  have hcard18 : (Fintype.card (Fin 6) * Fintype.card (Fin 3) : ℝ) = 18 := by
    simp [Fintype.card_fin]
    norm_num
  rw [hcard18] at hpow
  -- Relate the fraction of satisfied smooth edges to `1 - unsatVal(pow s g₀)` by averaging
  -- over `(S, u_bar)`
  let sliceCount (S : SubsetChoice r s) (u_bar : Fin (r - s) → Fin G.edges.length) : ℕ :=
    (Finset.univ.filter fun e_S : Fin s → (Fin G.edges.length × Bool) =>
      let u : SmoothLeft G r := fun i =>
        match (splitEquiv S).symm i with
        | .inl j => (e_S j).1
        | .inr j => u_bar j
      let v_S : Fin s → Fin G.vertices := fun j =>
        let e := G.edges.get (e_S j).1
        if (e_S j).2 then ⟨e.dst, (hwf _ (List.get_mem _ _)).2⟩
        else ⟨e.src, (hwf _ (List.get_mem _ _)).1⟩
      ∀ j : Fin s,
        projAt G ((e_S j).1.val, (e_S j).2) (ℓ u (orderEmb S j)) = (r_lab (S, v_S, u_bar)).1 j).card
  have hslice_le : ∀ S u_bar,
      (sliceCount S u_bar : ℝ) / ((2 * G.edges.length) ^ s : ℝ) ≤
        1 - ((LabelCoverRepetition.pow s g₀).toGraph projectionEval).unsatVal := by
    intro S u_bar
    -- Build a labeling `τ` of `pow s g₀` from `(ℓ, r_lab)` restricted to `(S, u_bar)`
    let decU : ℕ → Fin s → Fin G.edges.length := fun code j =>
      let v := LabelCoverRepetition.tupleDecode s code j
      if h : v < G.edges.length then ⟨v, h⟩ else ⟨0, hMpos⟩
    let decV : ℕ → Fin s → Fin G.vertices := fun code j =>
      let v := LabelCoverRepetition.tupleDecode s code j
      if h : v < G.vertices then ⟨v, h⟩ else ⟨0, hVpos⟩
    let τ : ℕ → (Fin s → Fin 6) × (Fin s → Fin 3) := fun code =>
      (fun j => ℓ (fun i =>
          match (splitEquiv S).symm i with
          | .inl k => decU code k
          | .inr k => u_bar k) (orderEmb S j),
       (r_lab (S, decV code, u_bar)).1)
    have hle_pow := ((LabelCoverRepetition.pow s g₀).toGraph projectionEval).unsatVal_le τ
    -- Biject `(Fin s → Fin G.edges.length × Bool)` with `Fin (pow s g₀).edges.length`
    let edgeOfPair (p : Fin G.edges.length × Bool) : Edge (Fin 6 → Fin 3) :=
      let e := G.edges.get p.1
      if p.2 then ⟨p.1.val, e.dst, projDst e.constraint⟩
      else ⟨p.1.val, e.src, projSrc e.constraint⟩
    have hmem_g0 : ∀ p : Fin G.edges.length × Bool, edgeOfPair p ∈ g₀.edges := by
      intro p
      simp only [g₀, twoToOneIncidence, List.mem_flatMap]
      refine ⟨(G.edges.get p.1, p.1.val), ?_, ?_⟩
      · rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem p.1.isLt]
        rfl
      · cases hp : p.2 <;> simp [edgeOfPair, hp]
    -- Count satisfied edges of `pow s g₀` directly via `countP_tuples`
    have hsat_pow : sliceCount S u_bar ≤
        ((LabelCoverRepetition.pow s g₀).edges.countP
          (fun d => projectionEval d.constraint (τ d.src) (τ d.dst))) := by
      rw [LabelCoverRepetition.edges_pow, List.countP_map,
        LabelCoverRepetition.countP_tuples]
      let pairOfIdx (idx : Fin g₀.edges.length) : Fin G.edges.length × Bool :=
        ⟨⟨idx.val / 2, by omega⟩, idx.val % 2 = 1⟩
      have hpair_bi : Function.Bijective pairOfIdx := by
        refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
        · intro a b hab
          have h1 := congrArg (fun p => p.1.val) hab
          have h2 := congrArg Prod.snd hab
          apply Fin.ext
          simp only [pairOfIdx, decide_eq_decide] at h1 h2
          omega
        · simp [Fintype.card_prod, hg₀_len, Nat.mul_comm]
      let ePair : (Fin s → Fin G.edges.length × Bool) ≃ (Fin s → Fin g₀.edges.length) :=
        Equiv.arrowCongr (Equiv.refl _) (Equiv.ofBijective pairOfIdx hpair_bi).symm
      have hget_pair : ∀ (idx : Fin g₀.edges.length),
          g₀.edges.get idx = edgeOfPair (pairOfIdx idx) := by
        intro idx
        have haux : ∀ (l : List (Edge Bool)) (start : ℕ) (k : ℕ) (hk : k < 2 * l.length),
            ((l.zipIdx start).flatMap fun p =>
              ([⟨p.2, p.1.src, projSrc p.1.constraint⟩,
                ⟨p.2, p.1.dst, projDst p.1.constraint⟩] : List (Edge (Fin 6 → Fin 3)))).get
              ⟨k, by
                simpa [List.length_flatMap, List.map_const', List.sum_replicate,
                  Nat.mul_comm] using hk⟩ =
            let e := l.get ⟨k / 2, by omega⟩
            if k % 2 = 1 then ⟨start + k / 2, e.dst, projDst e.constraint⟩
            else ⟨start + k / 2, e.src, projSrc e.constraint⟩ := by
          intro l
          induction l with
          | nil => intro _ _ hk; simp at hk
          | cons a l ih =>
            intro start k hk
            rcases k with _ | _ | k
            · simp
            · simp
            · have hk' : k < 2 * l.length := by simp at hk; omega
              have hrec := ih (start + 1) k hk'
              simp only [List.zipIdx_cons, List.flatMap_cons, List.cons_append, List.nil_append,
                List.get_eq_getElem, List.getElem_cons_succ] at hrec ⊢
              rw [hrec]
              have hd1 : (k + 2) / 2 = k / 2 + 1 := by omega
              have hm1 : (k + 2) % 2 = k % 2 := by omega
              simp only [hd1, hm1]
              have hadd : start + 1 + k / 2 = start + (k / 2 + 1) := by omega
              simp [hadd]
        rw [List.get_eq_getElem]
        simpa [g₀, twoToOneIncidence, edgeOfPair, pairOfIdx, decide_eq_true_eq] using
          haux G.edges 0 idx.val (hg₀_len ▸ idx.isLt)
      have hsrc_pair : ∀ (t : Fin s → Fin g₀.edges.length),
          decU (LabelCoverRepetition.tupleCode s fun j => (g₀.edges.get (t j)).src) =
            fun j => (pairOfIdx (t j)).1 := by
        intro t
        funext j
        apply Fin.ext
        have hget := hget_pair (t j)
        have hsrc : (g₀.edges.get (t j)).src = (pairOfIdx (t j)).1.val := by
          rw [hget]
          cases h : (pairOfIdx (t j)).2 <;> simp [edgeOfPair, h]
        simp only [List.get_eq_getElem] at hsrc
        simp [decU, LabelCoverRepetition.tupleDecode_tupleCode, hsrc, (pairOfIdx (t j)).1.isLt]
      have hdst_pair : ∀ (t : Fin s → Fin g₀.edges.length),
          decV (LabelCoverRepetition.tupleCode s fun j => (g₀.edges.get (t j)).dst) =
            fun j =>
              let e := G.edges.get (pairOfIdx (t j)).1
              if (pairOfIdx (t j)).2 then ⟨e.dst, (hwf _ (List.get_mem _ _)).2⟩
              else ⟨e.src, (hwf _ (List.get_mem _ _)).1⟩ := by
        intro t
        funext j
        apply Fin.ext
        have hget := hget_pair (t j)
        have hdst : (g₀.edges.get (t j)).dst =
            (if (pairOfIdx (t j)).2 then (G.edges.get (pairOfIdx (t j)).1).dst
             else (G.edges.get (pairOfIdx (t j)).1).src) := by
          rw [hget]
          cases h : (pairOfIdx (t j)).2 <;> simp [edgeOfPair, h]
        have hlt : (g₀.edges.get (t j)).dst < G.vertices := by
          rw [hdst]
          cases (pairOfIdx (t j)).2
          · exact (hwf _ (List.get_mem _ _)).1
          · exact (hwf _ (List.get_mem _ _)).2
        simp only [decV, LabelCoverRepetition.tupleDecode_tupleCode, hlt, ↓reduceDIte]
        rw [hdst]
        cases (pairOfIdx (t j)).2 <;> rfl
      refine Finset.card_le_card_of_injOn (fun e_S => ePair e_S) (fun e_S he_S => ?_)
        (fun a _ b _ h => ePair.injective h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he_S ⊢
      have hpe : ∀ j : Fin s, pairOfIdx (ePair e_S j) = e_S j := fun j =>
        (Equiv.ofBijective pairOfIdx hpair_bi).apply_symm_apply (e_S j)
      simp only [Function.comp_apply, LabelCoverRepetition.repEdge, projectionEval, τ]
      refine decide_eq_true (funext fun j => ?_)
      rw [hsrc_pair, hdst_pair]
      simp only [hpe]
      have hget := hget_pair (ePair e_S j)
      rw [hget, hpe]
      have hcons : (edgeOfPair (e_S j)).constraint =
          projAt G ((e_S j).1.val, (e_S j).2) := by
        unfold edgeOfPair projAt
        have heq : G.edgeAt false (e_S j).1.val = G.edges.get (e_S j).1 := by
          simp [Graph.edgeAt, List.getD_eq_getElem?_getD]
        rw [heq]
        cases (e_S j).2 <;> rfl
      rw [hcons]
      exact he_S j
    -- Convert `countP` to `1 - unsatFrac`
    have htot := List.length_eq_countP_add_countP
      (fun d : Edge ((Fin s → Fin 6) → Fin s → Fin 3) =>
        projectionEval d.constraint (τ d.src) (τ d.dst))
      (l := (LabelCoverRepetition.pow s g₀).edges)
    have hneg : (fun d : Edge ((Fin s → Fin 6) → Fin s → Fin 3) =>
        decide ¬projectionEval d.constraint (τ d.src) (τ d.dst) = true) =
        (fun d => !projectionEval d.constraint (τ d.src) (τ d.dst)) := funext fun _ => by simp
    rw [hneg, LabelCoverRepetition.length_edges_pow, hg₀_len] at htot
    have hsatR : (sliceCount S u_bar : ℝ) ≤
        ((LabelCoverRepetition.pow s g₀).edges.countP
          (fun d => projectionEval d.constraint (τ d.src) (τ d.dst)) : ℝ) :=
      Nat.cast_le.2 hsat_pow
    have hden_pos : (0 : ℝ) < ((2 * G.edges.length) ^ s : ℝ) := by positivity
    have h1 : (sliceCount S u_bar : ℝ) / ((2 * G.edges.length) ^ s : ℝ) ≤
        1 - ((LabelCoverRepetition.pow s g₀).toGraph projectionEval).unsatFrac τ := by
      rw [Graph.unsatFrac_toGraph, LabelCoverRepetition.length_edges_pow, hg₀_len]
      have htotR : ((2 * G.edges.length) ^ s : ℝ) =
          ((LabelCoverRepetition.pow s g₀).edges.countP
            (fun d => projectionEval d.constraint (τ d.src) (τ d.dst)) : ℝ) +
          ((LabelCoverRepetition.pow s g₀).edges.countP
            (fun d => !projectionEval d.constraint (τ d.src) (τ d.dst)) : ℝ) := by
        exact_mod_cast htot
      rw [div_le_iff₀ hden_pos, sub_mul, one_mul]
      push_cast
      rw [div_mul_cancel₀ _ hden_pos.ne']
      linarith
    linarith [hle_pow]
  -- Count satisfied edges of `SmoothGame` via `smoothEdgeEquiv` and sum over `(S, u_bar)`
  let totalSat := (Finset.univ.filter fun q : SmoothRight G r s × (Fin s → Fin D') =>
      smoothProj G q.1 (fun j => Fin.cast (hreg (q.1.2.1 j).val (q.1.2.1 j).isLt).symm (q.2 j))
        (ℓ (smoothSrc G q.1
          (fun j => Fin.cast (hreg (q.1.2.1 j).val (q.1.2.1 j).isLt).symm (q.2 j)))) =
      r_lab q.1).card
  have htotal_le : totalSat ≤ ∑ S : SubsetChoice r s, ∑ u_bar : Fin (r - s) → Fin G.edges.length,
      sliceCount S u_bar := by
    let φMap : SmoothRight G r s × (Fin s → Fin D') →
        SubsetChoice r s × (Fin (r - s) → Fin G.edges.length) ×
          (Fin s → Fin G.edges.length × Bool) := fun q =>
      let p := smoothEdgeEquiv hreg hwf q
      (p.2.1, fun j => p.1 (complEmb p.2.1 j), fun j => (p.1 (orderEmb p.2.1 j), p.2.2 j))
    have hφ_inj : Function.Injective φMap := by
      intro q₁ q₂ h
      dsimp only [φMap] at h
      apply (smoothEdgeEquiv hreg hwf).injective
      have hS : (smoothEdgeEquiv hreg hwf q₁).2.1 = (smoothEdgeEquiv hreg hwf q₂).2.1 :=
        congrArg (fun x => x.1) h
      have hbar := congrArg (fun x => x.2.1) h
      have hact := congrArg (fun x => x.2.2) h
      refine Prod.ext (funext fun i => ?_) (Prod.ext hS (funext fun j => ?_))
      · obtain ⟨x, rfl⟩ := (splitEquiv (smoothEdgeEquiv hreg hwf q₁).2.1).surjective i
        cases x with
        | inl j =>
          have hj := congrArg (fun f => (f j).1) hact
          simpa [hS] using hj
        | inr j =>
          have hj := congrFun hbar j
          simpa [hS] using hj
      · have hj := congrArg (fun f => (f j).2) hact
        simpa [hS] using hj
    let P (S : SubsetChoice r s) (u_bar : Fin (r - s) → Fin G.edges.length)
        (e_S : Fin s → Fin G.edges.length × Bool) : Prop :=
      let u : SmoothLeft G r := fun i =>
        match (splitEquiv S).symm i with
        | .inl j => (e_S j).1
        | .inr j => u_bar j
      let v_S : Fin s → Fin G.vertices := fun j =>
        let e := G.edges.get (e_S j).1
        if (e_S j).2 then ⟨e.dst, (hwf _ (List.get_mem _ _)).2⟩
        else ⟨e.src, (hwf _ (List.get_mem _ _)).1⟩
      ∀ j : Fin s,
        projAt G ((e_S j).1.val, (e_S j).2) (ℓ u (orderEmb S j)) = (r_lab (S, v_S, u_bar)).1 j
    have hsum_eq :
        (∑ S : SubsetChoice r s, ∑ u_bar : Fin (r - s) → Fin G.edges.length, sliceCount S u_bar) =
        (Finset.univ.filter fun t : SubsetChoice r s × (Fin (r - s) → Fin G.edges.length) ×
            (Fin s → Fin G.edges.length × Bool) => P t.1 t.2.1 t.2.2).card := by
      change (∑ S, ∑ u_bar, (Finset.univ.filter (P S u_bar)).card) = _
      suffices ∀ Q : SubsetChoice r s → (Fin (r - s) → Fin G.edges.length) →
          (Fin s → Fin G.edges.length × Bool) → Prop,
          (∑ S, ∑ u_bar, (Finset.univ.filter (Q S u_bar)).card) =
          (Finset.univ.filter fun t : SubsetChoice r s × (Fin (r - s) → Fin G.edges.length) ×
              (Fin s → Fin G.edges.length × Bool) => Q t.1 t.2.1 t.2.2).card by
        convert this P
      intro Q
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      symm
      rw [Fintype.sum_prod_type]
      exact Fintype.sum_congr _ _ fun _ => Fintype.sum_prod_type _
    rw [hsum_eq]
    refine Finset.card_le_card_of_injOn φMap (fun q hq => ?_) (fun a _ b _ h => hφ_inj h)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    -- Show `(S, v_S, u_bar) = q.1` and `u = smoothSrc q.1 ι'`
    have hS_eq : (φMap q).1 = q.1.1 := rfl
    have hubar_eq : (φMap q).2.1 = q.1.2.2 := by
      funext j
      simp [φMap, smoothEdgeEquiv, smoothSrc, ← splitEquiv_inr]
    have hvS_eq : (fun j =>
        let e := G.edges.get ((φMap q).2.2 j).1
        if ((φMap q).2.2 j).2 then ⟨e.dst, (hwf _ (List.get_mem _ _)).2⟩
        else ⟨e.src, (hwf _ (List.get_mem _ _)).1⟩) = q.1.2.1 := by
      funext j
      apply Fin.ext
      have hhe := halfEndpoint_incEdgeAt G (q.1.2.1 j).val
        (Fin.cast (hreg (q.1.2.1 j).val (q.1.2.1 j).isLt).symm (q.2 j))
      dsimp only [φMap, smoothEdgeEquiv]
      unfold halfEndpoint at hhe
      cases hside : (incEdgeAt G (q.1.2.1 j).val
          (Fin.cast (hreg (q.1.2.1 j).val (q.1.2.1 j).isLt).symm (q.2 j))).2 <;>
        simpa [smoothSrc, ← splitEquiv_inl, hside] using hhe
    have hu_eq : (fun i =>
        match (splitEquiv (φMap q).1).symm i with
        | .inl j => ((φMap q).2.2 j).1
        | .inr j => (φMap q).2.1 j) =
        smoothSrc G q.1
          (fun j => Fin.cast (hreg (q.1.2.1 j).val (q.1.2.1 j).isLt).symm (q.2 j)) := by
      funext i
      obtain ⟨x, rfl⟩ := (splitEquiv q.1.1).surjective i
      cases x <;> simp [φMap, smoothEdgeEquiv, smoothSrc, ← splitEquiv_inl, ← splitEquiv_inr]
    intro j
    have hj := congrFun (congrArg Prod.fst hq) j
    have heS : (φMap q).2.2 j =
        incEdgeAt G (q.1.2.1 j).val
          (Fin.cast (hreg (q.1.2.1 j).val (q.1.2.1 j).isLt).symm (q.2 j)) := by
      apply Prod.ext
      · simp [φMap, smoothEdgeEquiv, smoothSrc, ← splitEquiv_inl]
      · simp [φMap, smoothEdgeEquiv]
    rw [hu_eq, hS_eq, hvS_eq, hubar_eq, heS]
    exact hj
  by_cases hS0 : Fintype.card (SubsetChoice r s) = 0
  · have hV0 : Fintype.card (SmoothRight G r s) = 0 := by
      simp [SmoothRight, Fintype.card_prod, hS0]
    have h0 : totalSat = 0 := by
      have : IsEmpty (SmoothRight G r s) := Fintype.card_eq_zero_iff.1 hV0
      simp [totalSat]
    rw [show ((Finset.univ.filter fun q : SmoothRight G r s × (Fin s → Fin D') => _).card : ℝ) =
        (totalSat : ℝ) from rfl, h0, Nat.cast_zero, zero_div]
    have hbase : 0 ≤ 1 - ε ^ 3 / 6000 := by
      have hle1 : ε ≤ 1 := hε.trans (ConstraintGraph.unsatVal_le_one _)
      have : ε ^ 3 ≤ 1 := by
        rcases le_or_gt 0 ε with h | h
        · exact pow_le_one₀ h hle1
        · exact (Odd.pow_nonpos (by decide) h.le).trans zero_le_one
      linarith
    exact Real.rpow_nonneg hbase _
  · have hSpos : 0 < Fintype.card (SubsetChoice r s) := Nat.pos_of_ne_zero hS0
    have hcard_eq : Fintype.card (SmoothRight G r s) * D' ^ s =
        Fintype.card (SubsetChoice r s) * G.edges.length ^ (r - s) * (2 * G.edges.length) ^ s := by
      have heq := Fintype.card_congr (smoothEdgeEquiv (r := r) (s := s) hreg hwf)
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at heq
      have hsr : s ≤ r := by
        obtain ⟨S⟩ := Fintype.card_pos_iff.1 hSpos
        have := Finset.card_le_univ S.val
        simpa [S.prop] using this
      simp only [SmoothRight, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [heq]
      have hsplit : G.edges.length ^ r = G.edges.length ^ (r - s) * G.edges.length ^ s := by
        rw [← pow_add, Nat.sub_add_cancel hsr]
      rw [mul_pow, hsplit]
      ring
    have hden_pos' : (0 : ℝ) < ((Fintype.card (SmoothRight G r s) * D' ^ s : ℕ) : ℝ) := by
      rw [hcard_eq]
      positivity
    have hsumR : (totalSat : ℝ) ≤
        ∑ S : SubsetChoice r s, ∑ u_bar : Fin (r - s) → Fin G.edges.length,
          (sliceCount S u_bar : ℝ) := by
      exact_mod_cast htotal_le
    have hbound_sum :
        (∑ S : SubsetChoice r s, ∑ u_bar : Fin (r - s) → Fin G.edges.length,
          (sliceCount S u_bar : ℝ)) ≤
        ((Fintype.card (SubsetChoice r s) * G.edges.length ^ (r - s) *
          (2 * G.edges.length) ^ s : ℕ) : ℝ) *
          (1 - ((LabelCoverRepetition.pow s g₀).toGraph projectionEval).unsatVal) := by
      have hpt : ∀ (S : SubsetChoice r s) (u_bar : Fin (r - s) → Fin G.edges.length),
          (sliceCount S u_bar : ℝ) ≤
            ((2 * G.edges.length) ^ s : ℝ) *
              (1 - ((LabelCoverRepetition.pow s g₀).toGraph projectionEval).unsatVal) := by
        intro S u_bar
        rw [mul_comm]
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < ((2 * G.edges.length) ^ s : ℝ))).1
          (hslice_le S u_bar)
      calc (∑ S : SubsetChoice r s, ∑ u_bar : Fin (r - s) → Fin G.edges.length,
              (sliceCount S u_bar : ℝ))
          ≤ ∑ _S : SubsetChoice r s, ∑ _u_bar : Fin (r - s) → Fin G.edges.length,
              ((2 * G.edges.length) ^ s : ℝ) *
                (1 - ((LabelCoverRepetition.pow s g₀).toGraph projectionEval).unsatVal) := by
            refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun u_bar _ => hpt S u_bar
        _ = ((Fintype.card (SubsetChoice r s) * G.edges.length ^ (r - s) *
              (2 * G.edges.length) ^ s : ℕ) : ℝ) *
              (1 - ((LabelCoverRepetition.pow s g₀).toGraph projectionEval).unsatVal) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast
            ring
    refine le_trans ?_ hpow
    rw [div_le_iff₀ hden_pos', mul_comm (1 - _)]
    rw [← hcard_eq] at hbound_sum
    exact hsumR.trans hbound_sum

end Papers.arxiv_2304_02781
