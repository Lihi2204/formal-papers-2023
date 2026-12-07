module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Roberson, Tim Seppelt, "Lasserre
   Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability", arXiv:2302.10538,
   https://arxiv.org/abs/2302.10538, DOI: https://doi.org/10.46298/theoretics.24.20. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import Papers.arxiv_2302_10538.Bilabelled
public import Papers.arxiv_2302_10538.Defs
public import Papers.arxiv_2302_10538.HomIndist
public import Papers.arxiv_2302_10538.SheraliAdamsTreewidth
public import Papers.arxiv_2302_10538.Bodlaender
public import Papers.arxiv_2302_10538.UnderlyingMinors

import PaperLib.Combinatorics.GraphMinor.TreeAttachment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Treewidth and Pathwidth Inclusions for $\mathcal{L}_t$ and $\mathcal{L}_t^+$

This module completes the structural inclusions between bounded pathwidth, bounded treewidth,
$\mathcal{L}_t$, and $\mathcal{L}_t^+$, together with Theorems 1.2 and 1.3 (`thm:main2`,
`thm:main3`) and the upper bounds of Theorem 1.1 (`thm:main`) from `final-theoretics.tex`
(`arXiv:2302.10538v3`):

* `diagExcept` ($\boldsymbol{K}_j$, `eq:kj`, Figure 3 / `fig:kj`) and `diagAll`: diagonal atomic
  bilabelled graphs, their homomorphism tensor identities, and fresh-label gluing isomorphisms.
* `underlyingLasserre_of_hasPathwidthLe` (Lemma 4.17 / `lem:pw`): for `1 ≤ t`, every finite graph
  of pathwidth at most `2 * t - 1` underlies a simple graph in $\mathcal{L}_t$.
* `underlyingLasserrePlus_of_hasTreewidthLe` (Lemma 4.18 / `lem:tw2t`): for `1 ≤ t`, every finite
  graph of treewidth at most `2 * t - 1` underlies a simple graph in $\mathcal{L}_t^+$.
* `underlyingLasserre_of_hasTreewidthLe` (Lemma 4.19 / `lem:twt`): for `1 ≤ t`, every finite graph
  of treewidth at most `t - 1` underlies a simple graph in $\mathcal{L}_t$.
* `minorClosed_lasserre_treewidth`, `homIndist_lasserre_equiv` (Theorem 1.2 / `thm:main2`),
  `minorClosed_lasserrePlus_treewidth`, `homIndist_lasserrePlus_equiv` (Theorem 1.3 / `thm:main3`),
  and the implications of Figure 1 (`fig:relationship`) and Theorem 1.1 (`thm:main`) relating
  `SheraliAdamsEquiv`, `LasserrePlusEquiv`, and `LasserreEquiv`.

## Source correspondence

Corresponds to Section 1.1 (Theorems 1.1, 1.2, 1.3, Figure 1 / `thm:main`, `thm:main2`,
`thm:main3`, `fig:relationship`), Section 3.2 (`eq:kj`, Figure 3 / `fig:kj`), and Section 4.3
(Lemmas 4.17, 4.18, 4.19 / `lem:pw`, `lem:tw2t`, `lem:twt`) of `final-theoretics.tex`
(`arXiv:2302.10538v3`).

## Formalization notes

In the proof of Lemma 4.19 (`lem:twt`, `final-theoretics.tex:1376`), the
formula for $\boldsymbol{F}_i'$ contains a minor subscript typo writing $\boldsymbol{F}$ in
place of $\boldsymbol{F}_i$ inside
$\boldsymbol{I}^{j_i, t+j_i} \odot (\boldsymbol{K}_{j_i} \cdot \boldsymbol{F}_i \cdot
\boldsymbol{K}_{j_i})$; the formalization uses the intended factor $\boldsymbol{F}_i$.
-/

public section

namespace Papers.arxiv_2302_10538

open SimpleGraph
open BilabelledGraph (parallelSetoid seriesSetoid)

private lemma labelAt_inl {t : ℕ} (B : BilabelledGraph t t) (i : Fin t) :
    labelAt B (joinFin t (.inl i)) = B.inLabel i :=
  concatTuple_inl B.inLabel B.outLabel i

private lemma labelAt_inr {t : ℕ} (B : BilabelledGraph t t) (j : Fin t) :
    labelAt B (joinFin t (.inr j)) = B.outLabel j :=
  concatTuple_inr B.inLabel B.outLabel j

section DiagExcept

/-- The atomic `(t, t)`-bilabelled graph $\boldsymbol{K}_j$ (`eq:kj`, `fig:kj`) identifying
`inLabel i` with `outLabel i` for all `i ≠ j` while keeping `inLabel j` (`some j`) and
`outLabel j` (`none`) distinct. -/
@[expose] def diagExcept (t : ℕ) (j : Fin t) : BilabelledGraph t t where
  Vertex := Option (Fin t)
  finite := inferInstance
  graph := LoopGraph.bot _
  inLabel i := some i
  outLabel i := if i = j then none else some i

@[simp] lemma diagExcept_inLabel (t : ℕ) (j i : Fin t) :
    (diagExcept t j).inLabel i = some i := rfl

@[simp] lemma diagExcept_outLabel (t : ℕ) (j i : Fin t) :
    (diagExcept t j).outLabel i = if i = j then none else some i := rfl

lemma diagExcept_outLabel_self (t : ℕ) (j : Fin t) : (diagExcept t j).outLabel j = none := by
  simp [diagExcept]

lemma diagExcept_outLabel_ne (t : ℕ) {j i : Fin t} (h : i ≠ j) :
    (diagExcept t j).outLabel i = some i := by simp [diagExcept, h]

@[simp] lemma diagExcept_adj (t : ℕ) (j : Fin t) (a b : Option (Fin t)) :
    (diagExcept t j).graph.adj a b ↔ False := Iff.rfl

/-- `diagExcept t j` is atomic (`IsAtomic`). -/
theorem isAtomic_diagExcept (t : ℕ) (j : Fin t) : IsAtomic (diagExcept t j) := fun
  | none => .inr ⟨j, diagExcept_outLabel_self t j⟩
  | some i => .inl ⟨i, rfl⟩

lemma isSimple_diagExcept (t : ℕ) (j : Fin t) : (diagExcept t j).IsSimple := fun _ h ↦ h

/-- The edgeless diagonal atomic `(t, t)`-bilabelled graph identifying `inLabel i` and
`outLabel i` for all `i : Fin t`. -/
@[expose] def diagAll (t : ℕ) : BilabelledGraph t t where
  Vertex := Fin t
  finite := inferInstance
  graph := LoopGraph.bot _
  inLabel := id
  outLabel := id

@[simp] lemma diagAll_inLabel (t : ℕ) (i : Fin t) : (diagAll t).inLabel i = i := rfl
@[simp] lemma diagAll_outLabel (t : ℕ) (i : Fin t) : (diagAll t).outLabel i = i := rfl
@[simp] lemma diagAll_adj (t : ℕ) (a b : Fin t) : (diagAll t).graph.adj a b ↔ False := Iff.rfl

/-- `diagAll t` is atomic (`IsAtomic`). -/
theorem isAtomic_diagAll (t : ℕ) : IsAtomic (diagAll t) := fun i ↦ .inl ⟨i, rfl⟩

/-- Homomorphism tensor of `diagExcept t j`: equal to `1` iff `u` and `v` agree off `j`, and
`0` otherwise. -/
theorem homTensor_diagExcept {t : ℕ} (j : Fin t) {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v : Fin t → V) :
    (diagExcept t j).homTensor G u v = if ∀ i : Fin t, i ≠ j → u i = v i then 1 else 0 := by
  rw [BilabelledGraph.homTensor_apply]
  by_cases heq : ∀ i : Fin t, i ≠ j → u i = v i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
    have huniq : Unique {h : (diagExcept t j).graph.Hom G //
        (∀ i, h ((diagExcept t j).inLabel i) = u i) ∧
        (∀ i, h ((diagExcept t j).outLabel i) = v i)} :=
      { default :=
          ⟨⟨fun x ↦ Option.elim x (v j) u, fun hab ↦ hab.elim⟩, fun _ ↦ rfl, fun i ↦ by
            change Option.elim ((diagExcept t j).outLabel i) (v j) u = v i
            by_cases hi : i = j
            · subst hi; rw [diagExcept_outLabel_self]; rfl
            · rw [diagExcept_outLabel_ne t hi]; exact heq i hi⟩
        uniq := fun ⟨h, hi, ho⟩ ↦ Subtype.ext (LoopGraph.Hom.ext fun
          | none => (congrArg h (diagExcept_outLabel_self t j).symm).trans (ho j)
          | some i => hi i) }
    rw [Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b ↦ (huniq.uniq a).trans (huniq.uniq b).symm⟩, ⟨huniq.default⟩⟩, Nat.cast_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
    have hemp : IsEmpty {h : (diagExcept t j).graph.Hom G //
        (∀ i, h ((diagExcept t j).inLabel i) = u i) ∧
        (∀ i, h ((diagExcept t j).outLabel i) = v i)} :=
      ⟨fun ⟨h, hi, ho⟩ ↦ heq fun i hne ↦
        (hi i).symm.trans ((congrArg h (diagExcept_outLabel_ne t hne).symm).trans (ho i))⟩
    rw [@Nat.card_of_isEmpty _ hemp, Nat.cast_zero]

private lemma sum_ite_agree_off {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (j : Fin t) (u : Fin t → V) (g : (Fin t → V) → ℂ) :
    (∑ y : Fin t → V, (if ∀ i : Fin t, i ≠ j → u i = y i then (1 : ℂ) else 0) * g y) =
      ∑ w : V, g (Function.update u j w) := by
  classical
  have hfilt : (∑ y : Fin t → V,
      (if ∀ i : Fin t, i ≠ j → u i = y i then (1 : ℂ) else 0) * g y) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin t → V ↦ ∀ i : Fin t, i ≠ j → u i = y i), g y := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
  rw [hfilt]
  refine (Finset.sum_bij (fun w _ ↦ Function.update u j w)
    (fun w _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun i hi ↦ (Function.update_of_ne hi w u).symm⟩)
    (fun _ _ _ _ h ↦ by simpa using congrFun h j)
    (fun y hy ↦ ⟨y j, Finset.mem_univ _, funext fun i ↦ by
      by_cases hi : i = j
      · subst hi; simp
      · rw [Function.update_of_ne hi]; exact (Finset.mem_filter.mp hy).2 i hi⟩)
    fun _ _ ↦ rfl).symm

/-- Left series multiplication by `diagExcept t j` sums over assignments to coordinate `j`. -/
theorem homTensor_diagExcept_series {t : ℕ} (j : Fin t) {V : Type*} [Fintype V]
    (F : BilabelledGraph t t) (G : SimpleGraph V) (u v : Fin t → V) :
    ((diagExcept t j).series F).homTensor G u v =
      ∑ w : V, F.homTensor G (Function.update u j w) v := by
  classical
  rw [BilabelledGraph.homTensor_series, Matrix.mul_apply]
  simp_rw [homTensor_diagExcept j G]
  exact sum_ite_agree_off j u fun y ↦ F.homTensor G y v

/-- Right series multiplication by `diagExcept t j` sums over assignments to coordinate `j`. -/
theorem homTensor_series_diagExcept {t : ℕ} (j : Fin t) {V : Type*} [Fintype V]
    (F : BilabelledGraph t t) (G : SimpleGraph V) (u v : Fin t → V) :
    (F.series (diagExcept t j)).homTensor G u v =
      ∑ w : V, F.homTensor G u (Function.update v j w) := by
  classical
  rw [BilabelledGraph.homTensor_series, Matrix.mul_apply]
  have hrw : (∑ y : Fin t → V, F.homTensor G u y * (diagExcept t j).homTensor G y v) =
      ∑ y : Fin t → V, (if ∀ i : Fin t, i ≠ j → v i = y i then (1 : ℂ) else 0) *
        F.homTensor G u y :=
    Finset.sum_congr rfl fun y _ ↦ by
      rw [homTensor_diagExcept j G, mul_comm,
        if_congr ⟨fun h i hi ↦ (h i hi).symm, fun h i hi ↦ (h i hi).symm⟩ rfl rfl]
  rw [hrw]; exact sum_ite_agree_off j v fun y ↦ F.homTensor G u y

/-- Auxiliary `(t, t)`-bilabelled graph on `F.Vertex ⊕ Unit` extending `F` with an isolated
fresh vertex `.inr ()` and custom `inLabel` and `outLabel` maps. -/
abbrev addFreshWith {t : ℕ} (F : BilabelledGraph t t)
    (inL outL : Fin t → F.Vertex ⊕ Unit) : BilabelledGraph t t where
  Vertex := F.Vertex ⊕ Unit
  finite := inferInstance
  graph :=
    { adj := fun a b ↦ ∃ u v : F.Vertex, a = .inl u ∧ b = .inl v ∧ F.graph.adj u v
      symm := by rintro _ _ ⟨u, v, rfl, rfl, h⟩; exact ⟨v, u, rfl, rfl, F.graph.symm h⟩ }
  inLabel := inL
  outLabel := outL

/-- Auxiliary `(t, t)`-bilabelled graph obtained from `F` by adding an isolated vertex and moving
`inLabel j` to that fresh vertex. -/
abbrev addFreshInLabel {t : ℕ} (F : BilabelledGraph t t) (j : Fin t) : BilabelledGraph t t :=
  addFreshWith F (fun i ↦ if i = j then .inr () else .inl (F.inLabel i))
    (fun k ↦ .inl (F.outLabel k))

/-- Auxiliary `(t, t)`-bilabelled graph obtained from `F` by adding an isolated vertex and moving
`outLabel j` to that fresh vertex. -/
abbrev addFreshOutLabel {t : ℕ} (F : BilabelledGraph t t) (j : Fin t) : BilabelledGraph t t :=
  addFreshWith F (fun k ↦ .inl (F.inLabel k))
    (fun i ↦ if i = j then .inr () else .inl (F.outLabel i))

/-- Auxiliary `(t, t)`-bilabelled graph obtained from `F` by adding an isolated vertex and moving
both `inLabel j` and `outLabel j` to that fresh vertex. -/
abbrev addFreshBothLabels {t : ℕ} (F : BilabelledGraph t t) (j : Fin t) : BilabelledGraph t t :=
  addFreshWith F (fun i ↦ if i = j then .inr () else .inl (F.inLabel i))
    (fun i ↦ if i = j then .inr () else .inl (F.outLabel i))

/-- Left series composition `(diagExcept t j).series F` is isomorphic to `addFreshInLabel F j`. -/
@[expose] def diagExceptSeriesIso (t : ℕ) (j : Fin t) (F : BilabelledGraph t t) :
    ((diagExcept t j).series F).Iso (addFreshInLabel F j) := by
  let fwdRaw : (diagExcept t j).Vertex ⊕ F.Vertex → F.Vertex ⊕ Unit
    | .inl none => .inl (F.inLabel j)
    | .inl (some i) => if i = j then .inr () else .inl (F.inLabel i)
    | .inr v => .inl v
  have hfwd := series_lift_eq fwdRaw fun i ↦ by by_cases hi : i = j <;> simp [fwdRaw, hi]
  let bwd : F.Vertex ⊕ Unit → ((diagExcept t j).series F).Vertex
    | .inl v => Quotient.mk (seriesSetoid (diagExcept t j) F) (.inr v)
    | .inr () => Quotient.mk (seriesSetoid (diagExcept t j) F) (.inl (some j))
  have hleft : ∀ q, bwd (Quotient.lift fwdRaw hfwd q) = q := fun q ↦
    Quotient.inductionOn q fun
      | .inl none => by
        change Quotient.mk (seriesSetoid (diagExcept t j) F) (.inr (F.inLabel j)) =
          Quotient.mk (seriesSetoid (diagExcept t j) F) (.inl none)
        rw [← diagExcept_outLabel_self t j]; exact (sSound (diagExcept t j) F j).symm
      | .inl (some i) => by
        change bwd (if i = j then .inr () else .inl (F.inLabel i)) = _
        by_cases hi : i = j
        · subst hi; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
          exact (sSound (diagExcept t j) F i).symm.trans (congrArg
            (fun z ↦ Quotient.mk (seriesSetoid (diagExcept t j) F) (.inl z))
            (diagExcept_outLabel_ne t hi))
      | .inr _ => rfl
  let eqv : ((diagExcept t j).series F).Vertex ≃ F.Vertex ⊕ Unit :=
    ⟨Quotient.lift fwdRaw hfwd, bwd, hleft, fun
      | .inl _ => rfl
      | .inr () => by dsimp [bwd, fwdRaw]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]⟩
  refine ⟨eqv, @fun a b ↦ ⟨fun ⟨u, v, hu, hv, huv⟩ ↦ ⟨.inr u, .inr v, eqv.injective hu.symm,
      eqv.injective hv.symm, .inr ⟨u, v, rfl, rfl, huv⟩⟩, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rintro ⟨_, _, rfl, rfl, ⟨u, v, rfl, rfl, hbot⟩ | ⟨u, v, rfl, rfl, huv⟩⟩
  · exact hbot.elim
  · exact ⟨u, v, rfl, rfl, huv⟩

/-- Right series composition `F.series (diagExcept t j)` is isomorphic to
`addFreshOutLabel F j`. -/
@[expose] def seriesDiagExceptIso (t : ℕ) (j : Fin t) (F : BilabelledGraph t t) :
    (F.series (diagExcept t j)).Iso (addFreshOutLabel F j) := by
  let fwdRaw : F.Vertex ⊕ (diagExcept t j).Vertex → F.Vertex ⊕ Unit
    | .inl v => .inl v
    | .inr none => .inr ()
    | .inr (some i) => .inl (F.outLabel i)
  have hfwd := series_lift_eq fwdRaw fun _ ↦ rfl
  let bwd : F.Vertex ⊕ Unit → (F.series (diagExcept t j)).Vertex
    | .inl v => Quotient.mk (seriesSetoid F (diagExcept t j)) (.inl v)
    | .inr () => Quotient.mk (seriesSetoid F (diagExcept t j)) (.inr none)
  have hleft : ∀ q, bwd (Quotient.lift fwdRaw hfwd q) = q := fun q ↦
    Quotient.inductionOn q fun
      | .inl _ | .inr none => rfl
      | .inr (some i) => sSound F (diagExcept t j) i
  let eqv : (F.series (diagExcept t j)).Vertex ≃ F.Vertex ⊕ Unit :=
    ⟨Quotient.lift fwdRaw hfwd, bwd, hleft, fun | .inl _ => rfl | .inr () => rfl⟩
  refine ⟨eqv, @fun a b ↦ ⟨fun ⟨u, v, hu, hv, huv⟩ ↦ ⟨.inl u, .inl v, eqv.injective hu.symm,
      eqv.injective hv.symm, .inl ⟨u, v, rfl, rfl, huv⟩⟩, ?_⟩, fun _ ↦ rfl, fun i ↦ ?_⟩
  · rintro ⟨_, _, rfl, rfl, ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, hbot⟩⟩
    · exact ⟨u, v, rfl, rfl, huv⟩
    · exact hbot.elim
  · change fwdRaw (.inr ((diagExcept t j).outLabel i)) = _
    by_cases hi : i = j
    · subst hi; rw [diagExcept_outLabel_self]; simp [fwdRaw]
    · rw [diagExcept_outLabel_ne t hi]; simp [fwdRaw, hi]

/-- Right congruence isomorphism for series composition. -/
@[expose] def seriesIsoRight {k l m : ℕ} (F₁ : BilabelledGraph k l)
    {F₂ F₂' : BilabelledGraph l m} (e : F₂.Iso F₂') : (F₁.series F₂).Iso (F₁.series F₂') :=
  swapIso ((series_swap_iso F₁ F₂).trans
    ((series_iso_left (swapIso e) F₁.swap).trans (series_swap_iso F₁ F₂').symm))

/-- Right congruence isomorphism for parallel composition. -/
@[expose] def parallelIsoRight {k l : ℕ} (F₁ : BilabelledGraph k l)
    {F₂ F₂' : BilabelledGraph k l} (e : F₂.Iso F₂') :
    (F₁.parallel F₂).Iso (F₁.parallel F₂') :=
  (parallel_comm_iso F₁ F₂).trans ((parallel_iso_left e F₁).trans (parallel_comm_iso F₂' F₁))

/-- Auxiliary parallel-gluing isomorphism identifying the fresh in-label and out-label vertex. -/
@[expose] def parallelAtomicIFreshIso {t : ℕ} (j : Fin t) (F : BilabelledGraph t t) :
    ((atomicI t (joinFin t (.inl j)) (joinFin t (.inr j))).parallel
      (addFreshInLabel (addFreshOutLabel F j) j)).Iso (addFreshBothLabels F j) := by
  let A := atomicI t (joinFin t (.inl j)) (joinFin t (.inr j))
  let M := addFreshInLabel (addFreshOutLabel F j) j
  let mapK : Fin (2 * t) → F.Vertex ⊕ Unit := fun k ↦
    match (joinFin t).symm k with
    | .inl i => if i = j then .inr () else .inl (F.inLabel i)
    | .inr i => if i = j then .inr () else .inl (F.outLabel i)
  have hmapK : ∀ a b, (atomicISetoid t (joinFin t (.inl j)) (joinFin t (.inr j))).r a b →
      mapK a = mapK b := fun a b hab ↦ by
    change Relation.EqvGen _ a b at hab
    induction hab with
    | rel _ _ r => rcases r with ⟨rfl, rfl⟩; simp [mapK]
    | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  let fwdRaw : A.Vertex ⊕ M.Vertex → F.Vertex ⊕ Unit
    | .inl q => Quotient.lift mapK hmapK q
    | .inr (.inl (.inl v)) => .inl v
    | .inr (.inl (.inr ())) | .inr (.inr ()) => .inr ()
  have hfwd := parallel_lift_eq fwdRaw
    (fun i ↦ by
      change mapK (joinFin t (.inl i)) =
        fwdRaw (.inr (if i = j then .inr () else .inl (.inl (F.inLabel i))))
      dsimp only [mapK]; rw [Equiv.symm_apply_apply]; by_cases hi : i = j <;> simp [hi, fwdRaw])
    (fun i ↦ by
      change mapK (joinFin t (.inr i)) =
        fwdRaw (.inr (.inl (if i = j then .inr () else .inl (F.outLabel i))))
      dsimp only [mapK]; rw [Equiv.symm_apply_apply]; by_cases hi : i = j <;> simp [hi, fwdRaw])
  let bwd : F.Vertex ⊕ Unit → (A.parallel M).Vertex
    | .inl v => Quotient.mk (parallelSetoid A M) (.inr (.inl (.inl v)))
    | .inr () => Quotient.mk (parallelSetoid A M) (.inr (.inr ()))
  have hmid : Quotient.mk (parallelSetoid A M) (.inr (.inr ())) =
      Quotient.mk (parallelSetoid A M) (.inr (.inl (.inr ()))) := by
    have hin : M.inLabel j = .inr () := by simp [M]
    have hout : M.outLabel j = .inl (.inr ()) := by simp [M]
    have hA : A.inLabel j = A.outLabel j := Quotient.sound (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)
    rw [← hin, ← hout]
    exact (pSoundIn A M j).symm.trans ((congrArg (fun z : A.Vertex ↦
      Quotient.mk (parallelSetoid A M) (.inl z)) hA).trans (pSoundOut A M j))
  have hleft : ∀ q, bwd (Quotient.lift fwdRaw hfwd q) = q := fun q ↦
    Quotient.inductionOn q fun
      | .inl q => Quotient.inductionOn q fun k ↦ by
        change bwd (mapK k) = Quotient.mk (parallelSetoid A M) (.inl (Quotient.mk _ k))
        rcases hk : (joinFin t).symm k with i | i <;>
          rw [(Equiv.symm_apply_eq (joinFin t)).mp hk] <;>
          dsimp only [mapK] <;> rw [Equiv.symm_apply_apply] <;> dsimp only
        · by_cases hi : i = j
          · subst hi; simp only [↓reduceIte]
            exact (congrArg (fun z ↦ Quotient.mk (parallelSetoid A M) (.inr z))
              (by simp [M])).trans (pSoundIn A M i).symm
          · simp only [hi, ↓reduceIte]
            exact (congrArg (fun z ↦ Quotient.mk (parallelSetoid A M) (.inr z))
              (by simp [M, hi])).trans (pSoundIn A M i).symm
        · by_cases hi : i = j
          · subst hi; simp only [↓reduceIte]
            exact hmid.trans ((congrArg (fun z ↦ Quotient.mk (parallelSetoid A M) (.inr z))
              (by simp [M])).trans (pSoundOut A M i).symm)
          · simp only [hi, ↓reduceIte]
            exact (congrArg (fun z ↦ Quotient.mk (parallelSetoid A M) (.inr z))
              (by simp [M, hi])).trans (pSoundOut A M i).symm
      | .inr (.inl (.inl _)) | .inr (.inr ()) => rfl
      | .inr (.inl (.inr ())) => hmid
  let eqv : (A.parallel M).Vertex ≃ F.Vertex ⊕ Unit :=
    ⟨Quotient.lift fwdRaw hfwd, bwd, hleft, fun | .inl _ => rfl | .inr () => rfl⟩
  refine ⟨eqv, @fun a b ↦ ?_,
    fun i ↦ by
      change mapK (joinFin t (.inl i)) = _; dsimp only [mapK]; rw [Equiv.symm_apply_apply],
    fun i ↦ by
      change mapK (joinFin t (.inr i)) = _; dsimp only [mapK]; rw [Equiv.symm_apply_apply]⟩
  constructor
  · rintro ⟨u, v, hu, hv, huv⟩
    exact ⟨.inr (.inl (.inl u)), .inr (.inl (.inl v)),
      eqv.injective hu.symm, eqv.injective hv.symm,
      .inr ⟨.inl (.inl u), .inl (.inl v), rfl, rfl,
        .inl u, .inl v, rfl, rfl, u, v, rfl, rfl, huv⟩⟩
  · rintro ⟨_, _, rfl, rfl, ⟨_, _, rfl, rfl, hbot⟩ |
      ⟨_, _, rfl, rfl, _, _, rfl, rfl, u, v, rfl, rfl, huv⟩⟩
    · exact hbot.elim
    · exact ⟨u, v, rfl, rfl, huv⟩

/-- Gluing isomorphism used in Lemma `lem:twt`:
`I^{j, t+j} ⊙ (K_j · F · K_j)` is bilabelled-isomorphic to `addFreshBothLabels F j`. -/
@[expose] def atomicI_parallel_diagExcept_series_diagExcept_iso (t : ℕ) (j : Fin t)
    (F : BilabelledGraph t t) :
    ((atomicI t (joinFin t (.inl j)) (joinFin t (.inr j))).parallel
      ((diagExcept t j).series (F.series (diagExcept t j)))).Iso (addFreshBothLabels F j) :=
  let eInner := (seriesIsoRight (diagExcept t j) (seriesDiagExceptIso t j F)).trans
    (diagExceptSeriesIso t j (addFreshOutLabel F j))
  (parallelIsoRight _ eInner).trans (parallelAtomicIFreshIso j F)

end DiagExcept

section GluingHelpers

private lemma isAtomic_rootBagGraph {t : ℕ} {U : Type} (F : SimpleGraph U) (R : Set U)
    (x : Fin (2 * t) ≃ R) :
    IsAtomic (BilabelledGraph.ofSimpleGraph (F.comap fun k : Fin (2 * t) ↦ (x k).1)
      (fun i ↦ joinFin t (.inl i)) (fun j ↦ joinFin t (.inr j))) := fun k ↦ by
  rcases h : (joinFin t).symm k with i | j
  · exact .inl ⟨i, ((Equiv.symm_apply_eq (joinFin t)).mp h).symm⟩
  · exact .inr ⟨j, ((Equiv.symm_apply_eq (joinFin t)).mp h).symm⟩

private noncomputable def rootBagGraph {t : ℕ} {U : Type} (F : SimpleGraph U) (R : Set U)
    (x : Fin (2 * t) ≃ R) : BilabelledGraph t t :=
  BilabelledGraph.ofSimpleGraph (F.comap fun k : Fin (2 * t) ↦ (x k).1)
    (fun i ↦ joinFin t (.inl i)) (fun j ↦ joinFin t (.inr j))

private lemma rootBagGraph_isSimple {t : ℕ} {U : Type} (F : SimpleGraph U) (R : Set U)
    (x : Fin (2 * t) ≃ R) : (rootBagGraph F R x).IsSimple :=
  BilabelledGraph.ofSimpleGraph_isSimple _ _ _

private lemma labelAt_rootBagGraph {t : ℕ} {U : Type} (F : SimpleGraph U) (R : Set U)
    (x : Fin (2 * t) ≃ R) (k : Fin (2 * t)) : labelAt (rootBagGraph F R x) k = k := by
  rcases h : (joinFin t).symm k with i | j
  · rw [(Equiv.symm_apply_eq (joinFin t)).mp h, labelAt_inl]; rfl
  · rw [(Equiv.symm_apply_eq (joinFin t)).mp h, labelAt_inr]; rfl

private noncomputable def rootDiagGraph {t : ℕ} {U : Type} (F : SimpleGraph U) (R : Set U)
    (x : Fin t ≃ R) : BilabelledGraph t t :=
  BilabelledGraph.ofSimpleGraph (F.comap fun i : Fin t ↦ (x i).1) id id

private lemma isAtomic_rootDiagGraph {t : ℕ} {U : Type} (F : SimpleGraph U) (R : Set U)
    (x : Fin t ≃ R) : IsAtomic (rootDiagGraph F R x) := fun i ↦ .inl ⟨i, rfl⟩

private lemma labelAt_parallel_mk {t : ℕ} (B₁ B₂ : BilabelledGraph t t) (k : Fin (2 * t)) :
    labelAt (B₁.parallel B₂) k = Quotient.mk (parallelSetoid B₁ B₂) (.inl (labelAt B₁ k)) := by
  rcases h : (joinFin t).symm k with i | j
  · rw [(Equiv.symm_apply_eq (joinFin t)).mp h, labelAt_inl, labelAt_inl]; rfl
  · rw [(Equiv.symm_apply_eq (joinFin t)).mp h, labelAt_inr, labelAt_inr]; rfl

private lemma pSoundLabelAt {t : ℕ} (B₁ B₂ : BilabelledGraph t t) (k : Fin (2 * t)) :
    Quotient.mk (parallelSetoid B₁ B₂) (.inl (labelAt B₁ k)) =
      Quotient.mk (parallelSetoid B₁ B₂) (.inr (labelAt B₂ k)) := by
  rcases h : (joinFin t).symm k with i | j
  · rw [(Equiv.symm_apply_eq (joinFin t)).mp h, labelAt_inl, labelAt_inl]; exact pSoundIn B₁ B₂ i
  · rw [(Equiv.symm_apply_eq (joinFin t)).mp h, labelAt_inr, labelAt_inr]; exact pSoundOut B₁ B₂ j

private lemma glue_inj_aux {V₁ V₂ U K : Type} {S₁ S₂ R : Set U} (hInter : S₁ ∩ S₂ ⊆ R)
    (s : Setoid (V₁ ⊕ V₂)) (x : K → U) (hx : ∀ u ∈ R, ∃ k, x k = u)
    (e₁ : V₁ ≃ S₁) (e₂ : V₂ ≃ S₂) (l₁ : K → V₁) (l₂ : K → V₂)
    (hL₁ : ∀ k, (e₁ (l₁ k)).1 = x k) (hL₂ : ∀ k, (e₂ (l₂ k)).1 = x k)
    (hSound : ∀ k, Quotient.mk s (.inl (l₁ k)) = Quotient.mk s (.inr (l₂ k)))
    (p q : V₁ ⊕ V₂)
    (hpq : (Sum.elim (fun a ↦ (⟨(e₁ a).1, .inl (e₁ a).2⟩ : ↥(S₁ ∪ S₂)))
      (fun b ↦ ⟨(e₂ b).1, .inr (e₂ b).2⟩)) p =
      (Sum.elim (fun a ↦ (⟨(e₁ a).1, .inl (e₁ a).2⟩ : ↥(S₁ ∪ S₂)))
        (fun b ↦ ⟨(e₂ b).1, .inr (e₂ b).2⟩)) q) :
    Quotient.mk s p = Quotient.mk s q := by
  have hpq' := congrArg Subtype.val hpq
  rcases p with a₁ | b₁ <;> rcases q with a₂ | b₂
  · exact congrArg (Quotient.mk _ ∘ Sum.inl) (e₁.injective (Subtype.ext hpq'))
  · obtain ⟨k, hk⟩ := hx _ (hInter ⟨(e₁ a₁).2, hpq' ▸ (e₂ b₂).2⟩)
    rw [e₁.injective (Subtype.ext (hk.symm.trans (hL₁ k).symm)),
      e₂.injective (Subtype.ext (hpq'.symm.trans (hk.symm.trans (hL₂ k).symm)))]
    exact hSound k
  · obtain ⟨k, hk⟩ := hx _ (hInter ⟨(e₁ a₂).2, hpq'.symm ▸ (e₂ b₁).2⟩)
    rw [e₁.injective (Subtype.ext (hk.symm.trans (hL₁ k).symm)),
      e₂.injective (Subtype.ext (hpq'.trans (hk.symm.trans (hL₂ k).symm)))]
    exact (hSound k).symm
  · exact congrArg (Quotient.mk _ ∘ Sum.inr) (e₂.injective (Subtype.ext hpq'))

private lemma sumQuotient_glue_common {k l : ℕ} {U : Type} (F : SimpleGraph U)
    (B₁ B₂ : BilabelledGraph k l) (S₁ S₂ : Set U)
    (s : Setoid (B₁.Vertex ⊕ B₂.Vertex))
    (inL : Fin k → Quotient s) (outL : Fin l → Quotient s)
    (e₁ : B₁.Vertex ≃ S₁) (e₂ : B₂.Vertex ≃ S₂)
    (hφ : ∀ p q, s.r p q →
      (Sum.elim (fun a ↦ (⟨(e₁ a).1, .inl (e₁ a).2⟩ : ↥(S₁ ∪ S₂)))
        (fun b ↦ ⟨(e₂ b).1, .inr (e₂ b).2⟩)) p =
      (Sum.elim (fun a ↦ (⟨(e₁ a).1, .inl (e₁ a).2⟩ : ↥(S₁ ∪ S₂)))
        (fun b ↦ ⟨(e₂ b).1, .inr (e₂ b).2⟩)) q)
    (hinj : ∀ p q,
      (Sum.elim (fun a ↦ (⟨(e₁ a).1, .inl (e₁ a).2⟩ : ↥(S₁ ∪ S₂)))
        (fun b ↦ ⟨(e₂ b).1, .inr (e₂ b).2⟩)) p =
      (Sum.elim (fun a ↦ (⟨(e₁ a).1, .inl (e₁ a).2⟩ : ↥(S₁ ∪ S₂)))
        (fun b ↦ ⟨(e₂ b).1, .inr (e₂ b).2⟩)) q →
      Quotient.mk s p = Quotient.mk s q)
    (hE₁ : ∀ a b, B₁.graph.adj a b → F.Adj (e₁ a).1 (e₁ b).1)
    (hE₂ : ∀ a b, B₂.graph.adj a b → F.Adj (e₂ a).1 (e₂ b).1) :
    ∃ e : Quotient s ≃ ↥(S₁ ∪ S₂),
      (∀ p, (e (Quotient.mk s p)).1 = Sum.elim (fun a ↦ (e₁ a).1) (fun b ↦ (e₂ b).1) p) ∧
      (mkSumQuotient B₁ B₂ s inL outL).IsSimple ∧
      (∀ a b, (mkSumQuotient B₁ B₂ s inL outL).graph.adj a b → F.Adj (e a).1 (e b).1) ∧
      (∀ u v (hu : u ∈ S₁) (hv : v ∈ S₁),
        B₁.graph.adj (e₁.symm ⟨u, hu⟩) (e₁.symm ⟨v, hv⟩) →
        (mkSumQuotient B₁ B₂ s inL outL).graph.adj
          (e.symm ⟨u, .inl hu⟩) (e.symm ⟨v, .inl hv⟩)) ∧
      (∀ u v (hu : u ∈ S₂) (hv : v ∈ S₂),
        B₂.graph.adj (e₂.symm ⟨u, hu⟩) (e₂.symm ⟨v, hv⟩) →
        (mkSumQuotient B₁ B₂ s inL outL).graph.adj
          (e.symm ⟨u, .inr hu⟩) (e.symm ⟨v, .inr hv⟩)) := by
  let φ : B₁.Vertex ⊕ B₂.Vertex → ↥(S₁ ∪ S₂) :=
    Sum.elim (fun a ↦ ⟨(e₁ a).1, .inl (e₁ a).2⟩) (fun b ↦ ⟨(e₂ b).1, .inr (e₂ b).2⟩)
  let e : Quotient s ≃ ↥(S₁ ∪ S₂) := Equiv.ofBijective (Quotient.lift φ hφ)
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun p₁ p₂ h' ↦ hinj p₁ p₂ h') h,
     fun ⟨u, hu⟩ ↦ hu.elim
       (fun h₁ ↦ ⟨Quotient.mk s (.inl (e₁.symm ⟨u, h₁⟩)),
         Subtype.ext (by change (e₁ (e₁.symm ⟨u, h₁⟩)).1 = u; simp)⟩)
       (fun h₂ ↦ ⟨Quotient.mk s (.inr (e₂.symm ⟨u, h₂⟩)),
         Subtype.ext (by change (e₂ (e₂.symm ⟨u, h₂⟩)).1 = u; simp)⟩)⟩
  have hAdj : ∀ a b, (mkSumQuotient B₁ B₂ s inL outL).graph.adj a b →
      F.Adj (e a).1 (e b).1 := by
    rintro a b ⟨p, q, rfl, rfl, ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩⟩
    · exact hE₁ u v huv
    · exact hE₂ u v huv
  have he_inl : ∀ (u : U) (hu : u ∈ S₁),
      e.symm ⟨u, .inl hu⟩ = Quotient.mk s (.inl (e₁.symm ⟨u, hu⟩)) := fun u hu ↦
    e.symm_apply_eq.mpr (Subtype.ext (congrArg Subtype.val (e₁.apply_symm_apply ⟨u, hu⟩)).symm)
  have he_inr : ∀ (u : U) (hu : u ∈ S₂),
      e.symm ⟨u, .inr hu⟩ = Quotient.mk s (.inr (e₂.symm ⟨u, hu⟩)) := fun u hu ↦
    e.symm_apply_eq.mpr (Subtype.ext (congrArg Subtype.val (e₂.apply_symm_apply ⟨u, hu⟩)).symm)
  refine ⟨e, fun | .inl _ => rfl | .inr _ => rfl,
    fun a ha ↦ F.ne_of_adj (hAdj a a ha) rfl, hAdj, ?_, ?_⟩
  · intro u v hu hv huv; rw [he_inl u hu, he_inl v hv]
    exact ⟨_, _, rfl, rfl, .inl ⟨_, _, rfl, rfl, huv⟩⟩
  · intro u v hu hv huv; rw [he_inr u hu, he_inr v hv]
    exact ⟨_, _, rfl, rfl, .inr ⟨_, _, rfl, rfl, huv⟩⟩

private lemma parallel_glue_realization {t : ℕ} {U : Type} (F : SimpleGraph U)
    (B₁ B₂ : BilabelledGraph t t) (S₁ S₂ R : Set U) (hInter : S₁ ∩ S₂ ⊆ R)
    (x : Fin (2 * t) → U) (hx : ∀ u ∈ R, ∃ k, x k = u)
    (e₁ : B₁.Vertex ≃ S₁) (e₂ : B₂.Vertex ≃ S₂)
    (hL₁ : ∀ k, (e₁ (labelAt B₁ k)).1 = x k) (hL₂ : ∀ k, (e₂ (labelAt B₂ k)).1 = x k)
    (hE₁ : ∀ a b, B₁.graph.adj a b → F.Adj (e₁ a).1 (e₁ b).1)
    (hE₂ : ∀ a b, B₂.graph.adj a b → F.Adj (e₂ a).1 (e₂ b).1) :
    ∃ e : (B₁.parallel B₂).Vertex ≃ ↥(S₁ ∪ S₂),
      (B₁.parallel B₂).IsSimple ∧ (∀ k, (e (labelAt (B₁.parallel B₂) k)).1 = x k) ∧
      (∀ a b, (B₁.parallel B₂).graph.adj a b → F.Adj (e a).1 (e b).1) ∧
      (∀ u v (hu : u ∈ S₁) (hv : v ∈ S₁),
        B₁.graph.adj (e₁.symm ⟨u, hu⟩) (e₁.symm ⟨v, hv⟩) →
        (B₁.parallel B₂).graph.adj (e.symm ⟨u, .inl hu⟩) (e.symm ⟨v, .inl hv⟩)) ∧
      (∀ u v (hu : u ∈ S₂) (hv : v ∈ S₂),
        B₂.graph.adj (e₂.symm ⟨u, hu⟩) (e₂.symm ⟨v, hv⟩) →
        (B₁.parallel B₂).graph.adj (e.symm ⟨u, .inr hu⟩) (e.symm ⟨v, .inr hv⟩)) := by
  have hφ := parallel_lift_eq (F₁ := B₁) (F₂ := B₂)
    (Sum.elim (fun a ↦ (⟨(e₁ a).1, .inl (e₁ a).2⟩ : ↥(S₁ ∪ S₂)))
      (fun b ↦ ⟨(e₂ b).1, .inr (e₂ b).2⟩))
    (fun i ↦ Subtype.ext (by
      change (e₁ (B₁.inLabel i)).1 = (e₂ (B₂.inLabel i)).1
      rw [← labelAt_inl B₁ i, ← labelAt_inl B₂ i, hL₁, hL₂]))
    (fun j ↦ Subtype.ext (by
      change (e₁ (B₁.outLabel j)).1 = (e₂ (B₂.outLabel j)).1
      rw [← labelAt_inr B₁ j, ← labelAt_inr B₂ j, hL₁, hL₂]))
  obtain ⟨e, he_mk, hSimp, hAdj, hIn1, hIn2⟩ := sumQuotient_glue_common F B₁ B₂ S₁ S₂
    (parallelSetoid B₁ B₂) (B₁.parallel B₂).inLabel (B₁.parallel B₂).outLabel e₁ e₂ hφ
    (glue_inj_aux hInter (parallelSetoid B₁ B₂) x hx e₁ e₂ (labelAt B₁) (labelAt B₂)
      hL₁ hL₂ (pSoundLabelAt B₁ B₂))
    hE₁ hE₂
  exact ⟨e, hSimp, fun k ↦ by rw [labelAt_parallel_mk]; exact (he_mk _).trans (hL₁ k),
    hAdj, hIn1, hIn2⟩

private lemma series_glue_realization {t : ℕ} {U : Type} (F : SimpleGraph U)
    (B₁ B₂ : BilabelledGraph t t) (S₁ S₂ R : Set U) (hInter : S₁ ∩ S₂ ⊆ R)
    (x : Fin t → U) (hx : ∀ u ∈ R, ∃ i, x i = u)
    (e₁ : B₁.Vertex ≃ S₁) (e₂ : B₂.Vertex ≃ S₂)
    (hL₁ : ∀ i, (e₁ (B₁.inLabel i)).1 = x i ∧ (e₁ (B₁.outLabel i)).1 = x i)
    (hL₂ : ∀ i, (e₂ (B₂.inLabel i)).1 = x i ∧ (e₂ (B₂.outLabel i)).1 = x i)
    (hE₁ : ∀ a b, B₁.graph.adj a b → F.Adj (e₁ a).1 (e₁ b).1)
    (hE₂ : ∀ a b, B₂.graph.adj a b → F.Adj (e₂ a).1 (e₂ b).1) :
    ∃ e : (B₁.series B₂).Vertex ≃ ↥(S₁ ∪ S₂),
      (B₁.series B₂).IsSimple ∧
      (∀ i, (e ((B₁.series B₂).inLabel i)).1 = x i ∧
        (e ((B₁.series B₂).outLabel i)).1 = x i) ∧
      (∀ a b, (B₁.series B₂).graph.adj a b → F.Adj (e a).1 (e b).1) ∧
      (∀ u v (hu : u ∈ S₁) (hv : v ∈ S₁),
        B₁.graph.adj (e₁.symm ⟨u, hu⟩) (e₁.symm ⟨v, hv⟩) →
        (B₁.series B₂).graph.adj (e.symm ⟨u, .inl hu⟩) (e.symm ⟨v, .inl hv⟩)) ∧
      (∀ u v (hu : u ∈ S₂) (hv : v ∈ S₂),
        B₂.graph.adj (e₂.symm ⟨u, hu⟩) (e₂.symm ⟨v, hv⟩) →
        (B₁.series B₂).graph.adj (e.symm ⟨u, .inr hu⟩) (e.symm ⟨v, .inr hv⟩)) := by
  have hφ := series_lift_eq (F₁ := B₁) (F₂ := B₂)
    (Sum.elim (fun a ↦ (⟨(e₁ a).1, .inl (e₁ a).2⟩ : ↥(S₁ ∪ S₂)))
      (fun b ↦ ⟨(e₂ b).1, .inr (e₂ b).2⟩))
    (fun i ↦ Subtype.ext ((hL₁ i).2.trans (hL₂ i).1.symm))
  obtain ⟨e, he_mk, hSimp, hAdj, hIn1, hIn2⟩ := sumQuotient_glue_common F B₁ B₂ S₁ S₂
    (seriesSetoid B₁ B₂) (B₁.series B₂).inLabel (B₁.series B₂).outLabel e₁ e₂ hφ
    (glue_inj_aux hInter (seriesSetoid B₁ B₂) x hx e₁ e₂ B₁.outLabel B₂.inLabel
      (fun i ↦ (hL₁ i).2) (fun i ↦ (hL₂ i).1) (sSound B₁ B₂))
    hE₁ hE₂
  exact ⟨e, hSimp, fun i ↦ ⟨(he_mk (.inl (B₁.inLabel i))).trans (hL₁ i).1,
    (he_mk (.inr (B₂.outLabel i))).trans (hL₂ i).2⟩, hAdj, hIn1, hIn2⟩

private lemma exists_unique_sdiff_of_inter_ncard {U : Type*} {A B : Set U} {m : ℕ}
    (hm : 1 ≤ m) (hAf : A.Finite) (hAc : A.ncard = m)
    (_hBf : B.Finite) (_hBc : B.ncard = m) (hInt : (A ∩ B).ncard = m - 1) :
    ∃ u : U, u ∈ A ∧ u ∉ B ∧ (∀ z ∈ A, z ≠ u → z ∈ B) := by
  have hdiff_sub : A \ (A ∩ B) = A \ B := by
    ext z; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
  have hd := Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_left (s := A) (t := B)) hAf
  rw [hdiff_sub, hInt, hAc] at hd
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp (by omega : (A \ B).ncard = 1)
  have hu_mem : u ∈ A \ B := hu ▸ Set.mem_singleton u
  exact ⟨u, hu_mem.1, hu_mem.2, fun z hzA hzu ↦ by_contra fun hzB ↦
    hzu (Set.mem_singleton_iff.mp (hu ▸ ⟨hzA, hzB⟩))⟩

private lemma equivFin_of_finite_ncard {U : Type*} {R : Set U} {m : ℕ}
    (hRf : R.Finite) (hRc : R.ncard = m) : Nonempty (Fin m ≃ R) := by
  have _ : Fintype R := hRf.fintype
  have hcard : Fintype.card R = m := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hRc]
  exact ⟨((Fintype.equivFin R).trans (finCongr hcard)).symm⟩

private lemma childLabelEquiv {m : ℕ} (hm : 1 ≤ m) {U : Type*}
    {R S : Set U} (hRf : R.Finite) (hRc : R.ncard = m)
    (hSf : S.Finite) (hSc : S.ncard = m) (hInt : (R ∩ S).ncard = m - 1)
    (x : Fin m ≃ R) :
    ∃ (u₀ y₀ : U) (j₀ : Fin m) (x' : Fin m ≃ S),
      u₀ ∈ R ∧ u₀ ∉ S ∧ (∀ z ∈ R, z ≠ u₀ → z ∈ S) ∧
      y₀ ∈ S ∧ y₀ ∉ R ∧ (x j₀).1 = u₀ ∧ (x' j₀).1 = y₀ ∧
      ∀ k, k ≠ j₀ → (x' k).1 = (x k).1 := by
  classical
  obtain ⟨u₀, hu₀_r, hu₀_s, hu₀_uniq⟩ :=
    exists_unique_sdiff_of_inter_ncard hm hRf hRc hSf hSc hInt
  obtain ⟨y₀, hy₀_s, hy₀_r, _⟩ :=
    exists_unique_sdiff_of_inter_ncard hm hSf hSc hRf hRc (Set.inter_comm R S ▸ hInt)
  let j₀ : Fin m := x.symm ⟨u₀, hu₀_r⟩
  have hj₀ : (x j₀).1 = u₀ := congrArg Subtype.val (x.apply_symm_apply ⟨u₀, hu₀_r⟩)
  let x'Fun : Fin m → S := fun k ↦
    if hk : k = j₀ then ⟨y₀, hy₀_s⟩
    else ⟨(x k).1, hu₀_uniq (x k).1 (x k).2 fun h ↦
      hk (x.injective (Subtype.ext (h.trans hj₀.symm)))⟩
  have hx'_inj : Function.Injective x'Fun := fun k₁ k₂ h ↦ by
    have hv : (x'Fun k₁).1 = (x'Fun k₂).1 := congrArg Subtype.val h
    by_cases h1 : k₁ = j₀ <;> by_cases h2 : k₂ = j₀
    · exact h1.trans h2.symm
    · simp only [x'Fun, h1, ↓reduceDIte, h2] at hv; exact absurd (hv ▸ (x k₂).2 : y₀ ∈ R) hy₀_r
    · simp only [x'Fun, h1, ↓reduceDIte, h2] at hv
      exact absurd (hv.symm ▸ (x k₁).2 : y₀ ∈ R) hy₀_r
    · simp only [x'Fun, h1, ↓reduceDIte, h2] at hv; exact x.injective (Subtype.ext hv)
  have _ : Fintype S := hSf.fintype
  have hcard : Fintype.card S = m := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hSc]
  refine ⟨u₀, y₀, j₀, Equiv.ofBijective x'Fun ((Fintype.bijective_iff_injective_and_card
    x'Fun).mpr ⟨hx'_inj, by simp [hcard]⟩),
    hu₀_r, hu₀_s, hu₀_uniq, hy₀_s, hy₀_r, hj₀,
    by change (x'Fun j₀).1 = y₀; simp [x'Fun],
    fun k hk ↦ by change (x'Fun k).1 = (x k).1; simp [x'Fun, hk]⟩

private lemma addFresh_realization {t : ℕ} {U : Type} (F : SimpleGraph U)
    {V_sub R : Set U} {u₀ : U} (hu₀_r : u₀ ∈ R) (hu₀_not_V : u₀ ∉ V_sub)
    (hu₀_uniq : ∀ z ∈ R, z ≠ u₀ → z ∈ V_sub)
    (B_s B' : BilabelledGraph t t) (inL outL : Fin t → B_s.Vertex ⊕ Unit)
    (eIso : B'.Iso (addFreshWith B_s inL outL))
    (hB_s_simp : B_s.IsSimple) (e_s : B_s.toSimpleGraph ≃g F.induce V_sub) :
    B'.IsSimple ∧
      ∃ e' : B'.Vertex ≃ ↥(V_sub ∪ R),
        (∀ v : B_s.Vertex, e' (eIso.toEquiv.symm (.inl v)) = ⟨(e_s v).1, .inl (e_s v).2⟩) ∧
        (e' (eIso.toEquiv.symm (.inr ())) = ⟨u₀, .inr hu₀_r⟩) ∧
        (∀ a b, B'.graph.adj a b → F.Adj (e' a).1 (e' b).1) ∧
        (∀ u v (hu : u ∈ V_sub) (hv : v ∈ V_sub),
          F.Adj u v → B'.graph.adj (e'.symm ⟨u, .inl hu⟩) (e'.symm ⟨v, .inl hv⟩)) := by
  classical
  let eF : (addFreshWith B_s inL outL).Vertex ≃ ↥(V_sub ∪ R) :=
    { toFun := fun | .inl v => ⟨(e_s v).1, .inl (e_s v).2⟩ | .inr () => ⟨u₀, .inr hu₀_r⟩
      invFun := fun ⟨v, _⟩ ↦ if h : v ∈ V_sub then .inl (e_s.symm ⟨v, h⟩) else .inr ()
      left_inv := fun
        | .inl v => by
          dsimp; simp only [(e_s v).2, ↓reduceDIte, Subtype.coe_eta, e_s.symm_apply_apply]
        | .inr () => by dsimp; simp only [hu₀_not_V, ↓reduceDIte]
      right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| by
        dsimp; split_ifs with h
        · exact congrArg Subtype.val (e_s.apply_symm_apply ⟨v, h⟩)
        · exact (by_contra fun hne ↦ h (hu₀_uniq v (hv.resolve_left h) hne) : v = u₀).symm }
  let e' : B'.Vertex ≃ ↥(V_sub ∪ R) := eIso.toEquiv.trans eF
  have hB'_simp : B'.IsSimple := eIso.isSimple_iff.mpr fun
    | .inl w => fun ⟨_, _, hu', hv', huv⟩ ↦ by
      cases Sum.inl.inj hu'; cases Sum.inl.inj hv'; exact hB_s_simp w huv
    | .inr () => fun ⟨_, _, hu', _, _⟩ ↦ by cases hu'
  have hAdj' : ∀ a b, B'.graph.adj a b → F.Adj (e' a).1 (e' b).1 := fun a b hab ↦ by
    obtain ⟨u, v, hu, hv, huv⟩ := eIso.map_adj_iff'.mpr hab
    have hev : ∀ x y, eIso.toEquiv x = .inl y → e' x = ⟨(e_s y).1, .inl (e_s y).2⟩ :=
      fun x y hxy ↦ by change eF (eIso.toEquiv x) = _; rw [hxy]; rfl
    rw [hev a u hu, hev b v hv]
    exact e_s.map_rel_iff.mpr ⟨fun h ↦ by subst h; exact hB_s_simp u huv, huv⟩
  have hInl_symm : ∀ w (hw : w ∈ V_sub),
      eIso.toEquiv (e'.symm ⟨w, .inl hw⟩) = .inl (e_s.symm ⟨w, hw⟩) := fun w hw ↦ by
    change eIso.toEquiv (eIso.toEquiv.symm (eF.symm ⟨w, .inl hw⟩)) = _
    rw [eIso.toEquiv.apply_symm_apply]
    change (if h : w ∈ V_sub then _ else _) = _; split_ifs; rfl
  refine ⟨hB'_simp, e',
    fun v ↦ by change eF (eIso.toEquiv (eIso.toEquiv.symm (.inl v))) = _
               rw [eIso.toEquiv.apply_symm_apply]; rfl,
    by change eF (eIso.toEquiv (eIso.toEquiv.symm (.inr ()))) = _
       rw [eIso.toEquiv.apply_symm_apply]; rfl,
    hAdj', fun u v hu hv huv ↦ eIso.map_adj_iff'.mp ⟨e_s.symm ⟨u, hu⟩, e_s.symm ⟨v, hv⟩,
      hInl_symm u hu, hInl_symm v hv,
      (e_s.symm.map_rel_iff.mpr (show (F.induce V_sub).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)).2⟩⟩

private lemma extendChild_2t {t : ℕ} {U : Type} (F : SimpleGraph U)
    {V_sub R S : Set U} (hS_sub : S ⊆ V_sub) {u₀ : U} (hu₀_r : u₀ ∈ R)
    (hu₀_not_V : u₀ ∉ V_sub) (hu₀_uniq : ∀ z ∈ R, z ≠ u₀ → z ∈ S)
    {j₀ : Fin (2 * t)} {x : Fin (2 * t) ≃ R} {x' : Fin (2 * t) → S}
    (hxj₀ : (x j₀).1 = u₀) (hx_agree : ∀ k, k ≠ j₀ → (x' k).1 = (x k).1)
    (B_s : BilabelledGraph t t) (hB_s_simp : B_s.IsSimple)
    (e_s : B_s.toSimpleGraph ≃g F.induce V_sub)
    (he_s : ∀ k, (e_s (labelAt B_s k)).1 = (x' k).1) :
    ∃ (i : Fin t) (B' : BilabelledGraph t t),
      (B' = (diagExcept t i).series B_s ∨ B' = B_s.series (diagExcept t i)) ∧
      B'.IsSimple ∧
      ∃ e' : B'.Vertex ≃ ↥(V_sub ∪ R),
        (∀ k, (e' (labelAt B' k)).1 = (x k).1) ∧
        (∀ a b, B'.graph.adj a b → F.Adj (e' a).1 (e' b).1) ∧
        (∀ u v (hu : u ∈ V_sub) (hv : v ∈ V_sub),
          F.Adj u v → B'.graph.adj (e'.symm ⟨u, .inl hu⟩) (e'.symm ⟨v, .inl hv⟩)) := by
  have hu₀_uniqV : ∀ z ∈ R, z ≠ u₀ → z ∈ V_sub := fun z hz hzu ↦ hS_sub (hu₀_uniq z hz hzu)
  rcases hj : (joinFin t).symm j₀ with i | i
  · have hj_eq := (Equiv.symm_apply_eq (joinFin t)).mp hj
    let B' := (diagExcept t i).series B_s; let eIso := diagExceptSeriesIso t i B_s
    obtain ⟨hB'_simp, e', hInl, hInr, hAdj', hCov'⟩ :=
      addFresh_realization F hu₀_r hu₀_not_V hu₀_uniqV B_s B' _ _ eIso hB_s_simp e_s
    refine ⟨i, B', .inl rfl, hB'_simp, e', fun k ↦ ?_, hAdj', hCov'⟩
    by_cases hkj : k = j₀
    · subst hkj; rw [hj_eq, labelAt_inl, eIso.toEquiv.eq_symm_apply.mpr
        ((eIso.map_inLabel' i).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)),
        hInr, ← hj_eq, hxj₀]
    · rcases hk : (joinFin t).symm k with a | b
      · have hka := (Equiv.symm_apply_eq (joinFin t)).mp hk
        have hai : a ≠ i := fun h ↦ hkj (hka.trans (hj_eq ▸ congrArg (joinFin t ∘ .inl) h))
        rw [hka, labelAt_inl, eIso.toEquiv.eq_symm_apply.mpr ((eIso.map_inLabel' a).trans
          (ite_eq_right_iff.mpr fun h ↦ absurd h hai)), hInl, ← labelAt_inl, ← hka, he_s k,
          hx_agree k hkj]
      · have hkb := (Equiv.symm_apply_eq (joinFin t)).mp hk
        rw [hkb, labelAt_inr, eIso.toEquiv.eq_symm_apply.mpr (eIso.map_outLabel' b), hInl,
          ← labelAt_inr, ← hkb, he_s k, hx_agree k hkj]
  · have hj_eq := (Equiv.symm_apply_eq (joinFin t)).mp hj
    let B' := B_s.series (diagExcept t i); let eIso := seriesDiagExceptIso t i B_s
    obtain ⟨hB'_simp, e', hInl, hInr, hAdj', hCov'⟩ :=
      addFresh_realization F hu₀_r hu₀_not_V hu₀_uniqV B_s B' _ _ eIso hB_s_simp e_s
    refine ⟨i, B', .inr rfl, hB'_simp, e', fun k ↦ ?_, hAdj', hCov'⟩
    by_cases hkj : k = j₀
    · subst hkj; rw [hj_eq, labelAt_inr, eIso.toEquiv.eq_symm_apply.mpr
        ((eIso.map_outLabel' i).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)),
        hInr, ← hj_eq, hxj₀]
    · rcases hk : (joinFin t).symm k with a | b
      · have hka := (Equiv.symm_apply_eq (joinFin t)).mp hk
        rw [hka, labelAt_inl, eIso.toEquiv.eq_symm_apply.mpr (eIso.map_inLabel' a), hInl,
          ← labelAt_inl, ← hka, he_s k, hx_agree k hkj]
      · have hkb := (Equiv.symm_apply_eq (joinFin t)).mp hk
        have hbi : b ≠ i := fun h ↦ hkj (hkb.trans (hj_eq ▸ congrArg (joinFin t ∘ .inr) h))
        rw [hkb, labelAt_inr, eIso.toEquiv.eq_symm_apply.mpr ((eIso.map_outLabel' b).trans
          (ite_eq_right_iff.mpr fun h ↦ absurd h hbi)), hInl, ← labelAt_inr, ← hkb, he_s k,
          hx_agree k hkj]

private noncomputable def graphIsoOfVertexEquivUniv {t : ℕ} {U : Type} (F : SimpleGraph U)
    (B : BilabelledGraph t t) {S : Set U} (hUniv : S = Set.univ) (e : B.Vertex ≃ S)
    (hAdj : ∀ a b, B.graph.adj a b → F.Adj (e a).1 (e b).1)
    (hCov : ∀ u v (hu : u ∈ S) (hv : v ∈ S),
      F.Adj u v → B.graph.adj (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩)) :
    B.toSimpleGraph ≃g F :=
  ⟨e.trans ⟨fun ⟨u, _⟩ ↦ u, fun u ↦ ⟨u, hUniv ▸ Set.mem_univ u⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩,
   @fun a b ↦ ⟨fun huv ↦ ⟨fun hab ↦ F.ne_of_adj huv (congrArg (fun z ↦ (e z).1) hab), by
       have ha : a = e.symm ⟨(e a).1, (e a).2⟩ := (e.symm_apply_apply a).symm
       have hb : b = e.symm ⟨(e b).1, (e b).2⟩ := (e.symm_apply_apply b).symm
       rw [ha, hb]; exact hCov _ _ (e a).2 (e b).2 huv⟩,
     fun ⟨_, hab⟩ ↦ hAdj a b hab⟩⟩

private lemma coe_subset_ncard {U : Type*} {V : Set U} (A : Set U) (hAV : A ⊆ V)
    (hAf : A.Finite) :
    ({v : V | v.1 ∈ A}).Finite ∧ ({v : V | v.1 ∈ A}).ncard = A.ncard := by
  have himg : Subtype.val '' {v : V | v.1 ∈ A} = A := by
    ext u; exact ⟨fun ⟨_, hw, hwu⟩ ↦ hwu ▸ hw, fun hu ↦ ⟨⟨u, hAV hu⟩, hu, rfl⟩⟩
  exact ⟨(himg ▸ hAf).of_finite_image Subtype.val_injective.injOn,
    by rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]⟩

private noncomputable def equivUnionCons {I U : Type} (R : Set U) (Vbr : I → Set U)
    (s : I) (l' : List I) :
    ↥((R ∪ ⋃ s' ∈ l', Vbr s') ∪ (Vbr s ∪ R)) ≃ ↥(R ∪ ⋃ s' ∈ (s :: l'), Vbr s') :=
  have h : (R ∪ ⋃ s' ∈ l', Vbr s') ∪ (Vbr s ∪ R) = R ∪ ⋃ s' ∈ (s :: l'), Vbr s' := by
    ext u; simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim .inl fun ⟨i, hi, hu⟩ ↦ .inr ⟨i, .inr hi, hu⟩)
        fun h2 ↦ h2.elim (fun hs ↦ .inr ⟨s, .inl rfl, hs⟩) .inl,
      fun h ↦ h.elim (fun hr ↦ .inl (.inl hr)) fun ⟨i, hi, hu⟩ ↦
        hi.elim (fun his ↦ .inr (.inl (his ▸ hu))) fun hil ↦ .inl (.inr ⟨i, hil, hu⟩)⟩
  ⟨fun ⟨u, hu⟩ ↦ ⟨u, h ▸ hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, h.symm ▸ hu⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

private lemma underlyingLasserre_of_natCard_le_two_mul {t : ℕ} {U : Type} [Finite U]
    {F : SimpleGraph U} (hcard : Nat.card U ≤ 2 * t) :
    UnderlyingSimple (InLasserre t) F := by
  by_cases hU : IsEmpty U
  · exact .inl hU
  · have _ : Nonempty U := not_isEmpty_iff.mp hU; let _ : Fintype U := Fintype.ofFinite U
    let eU := Fintype.equivFin U
    have hle : Fintype.card U ≤ 2 * t := by simpa [Nat.card_eq_fintype_card] using hcard
    let φ : Fin (2 * t) → U := fun k ↦
      if h : k.1 < Fintype.card U then eU.symm ⟨k.1, h⟩ else Classical.arbitrary U
    let B := BilabelledGraph.ofSimpleGraph F (splitLeft φ) (splitRight φ)
    have hB : IsAtomic B := fun u ↦ by
      have hφk : φ ⟨(eU u).1, (eU u).isLt.trans_le hle⟩ = u := by
        simp only [φ, (eU u).isLt, ↓reduceDIte, Fin.eta]; exact eU.symm_apply_apply u
      rcases h : (joinFin t).symm ⟨(eU u).1, (eU u).isLt.trans_le hle⟩ with i | j
      · exact .inl ⟨i, by
          change φ (joinFin t (.inl i)) = u
          rw [← (Equiv.symm_apply_eq (joinFin t)).mp h, hφk]⟩
      · exact .inr ⟨j, by
          change φ (joinFin t (.inr j)) = u
          rw [← (Equiv.symm_apply_eq (joinFin t)).mp h, hφk]⟩
    exact .inr ⟨B, .atomic hB, BilabelledGraph.ofSimpleGraph_isSimple F _ _,
      ⟨⟨Equiv.refl _, @fun a b ↦ (by rw [BilabelledGraph.ofSimpleGraph_toSimpleGraph] :
        B.toSimpleGraph.Adj a b ↔ F.Adj a b)⟩⟩⟩

end GluingHelpers

section PathwidthToLasserre

private lemma exists_castSucc_of_ne_last {n : ℕ} {q : Fin (n + 2)} (hq : q ≠ Fin.last (n + 1)) :
    ∃ q' : Fin (n + 1), q'.castSucc = q :=
  ⟨⟨q.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp q.isLt) fun h ↦ hq (Fin.ext h)⟩, Fin.ext rfl⟩

private lemma path_decomposition_realization {t : ℕ} (ht : 1 ≤ t) :
    ∀ (m : ℕ) (hm : 1 ≤ m) {U : Type} [Finite U] (F : SimpleGraph U)
      (X : Fin m → Set U), F.IsPathDecomposition X →
      (∀ i : Fin m, (X i).Finite ∧ (X i).ncard = 2 * t) →
      (∀ {i j : Fin m}, (pathGraph m).Adj i j → (X i ∩ X j).ncard = 2 * t - 1) →
      ∀ (x : Fin (2 * t) ≃ X ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩),
        ∃ B : BilabelledGraph t t, InLasserre t B ∧ B.IsSimple ∧
          ∃ e : B.toSimpleGraph ≃g F, ∀ k : Fin (2 * t), e (labelAt B k) = (x k).1 := by
  intro m; induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ U _ F X hPD hbags hinter x; cases m with
    | zero =>
      let B := rootBagGraph F (X ⟨0, Nat.one_pos⟩) x
      have huniv : X ⟨0, Nat.one_pos⟩ = Set.univ := by
        rw [← hPD.iUnion_eq_univ]; ext u; simp only [Set.mem_iUnion]
        exact ⟨fun h ↦ ⟨0, h⟩, fun ⟨i, h⟩ ↦ by
          rw [show (⟨0, Nat.one_pos⟩ : Fin 1) = 0 from rfl, ← Fin.eq_zero i]; exact h⟩
      exact ⟨B, .atomic (isAtomic_rootBagGraph F _ x), rootBagGraph_isSimple F _ x,
        ⟨⟨fun k ↦ (x k).1, fun u ↦ x.symm ⟨u, huniv.symm ▸ Set.mem_univ u⟩,
          fun k ↦ x.symm_apply_apply k, fun u ↦ congrArg Subtype.val (x.apply_symm_apply _)⟩,
         @fun a b ↦ by
           dsimp [B, rootBagGraph]; rw [BilabelledGraph.ofSimpleGraph_toSimpleGraph]
           exact Iff.rfl⟩,
        fun k ↦ by rw [labelAt_rootBagGraph]; rfl⟩
    | succ n =>
      let r : Fin (n + 2) := Fin.last (n + 1); let s : Fin (n + 2) := (Fin.last n).castSucc
      have hadj : (pathGraph (n + 2)).Adj s r := pathGraph_adj.mpr (.inl (by simp [s, r]))
      obtain ⟨u₀, _, j₀, xS, hu₀_r, hu₀_s, hu₀_uniq, _, _, hxj₀, _, hx_agree⟩ :=
        childLabelEquiv (by omega) (hbags r).1 (hbags r).2 (hbags s).1 (hbags s).2
          (by rw [Set.inter_comm]; exact hinter hadj) x
      let V' : Set U := ⋃ i : Fin (n + 1), X i.castSucc
      have hu₀_not_V : u₀ ∉ V' := fun huV ↦ by
        rcases Set.mem_iUnion.mp huV with ⟨a, ha⟩
        exact hu₀_s (hPD.inter_subset_of_le (Fin.le_def.mpr (Nat.le_of_lt_succ a.isLt))
          (Fin.le_def.mpr (Nat.le_succ n)) ⟨ha, hu₀_r⟩)
      let X' : Fin (n + 1) → Set V' := fun i ↦ {v : V' | v.1 ∈ X i.castSucc}
      have hPD' : (F.induce V').IsPathDecomposition X' := by
        refine ⟨Nat.succ_pos n, by ext ⟨v, hv⟩; simpa [X', V'] using hv, ?_,
          fun {i j l} hij hjl ⟨v, _⟩ hvl ↦ hPD.inter_subset_of_le (Fin.le_def.mpr hij)
            (Fin.le_def.mpr hjl) hvl⟩
        intro ⟨u, hu⟩ ⟨v, hv⟩ huv; obtain ⟨q, hqu, hqv⟩ := hPD.exists_bag_of_adj huv
        by_cases hqr : q = r
        · subst hqr; exact ⟨Fin.last n, hu₀_uniq u hqu fun h ↦ hu₀_not_V (h ▸ hu),
            hu₀_uniq v hqv fun h ↦ hu₀_not_V (h ▸ hv)⟩
        · obtain ⟨q', hq'⟩ := exists_castSucc_of_ne_last hqr
          exact ⟨q', by change u ∈ X q'.castSucc; rw [hq']; exact hqu,
            by change v ∈ X q'.castSucc; rw [hq']; exact hqv⟩
      have hbags' : ∀ i : Fin (n + 1), (X' i).Finite ∧ (X' i).ncard = 2 * t := fun i ↦ by
        have h := coe_subset_ncard (V := V') (X i.castSucc)
          (fun _ hw ↦ Set.mem_iUnion.mpr ⟨i, hw⟩) (hbags i.castSucc).1
        exact ⟨h.1, h.2.trans (hbags i.castSucc).2⟩
      have hinter' : ∀ {i j : Fin (n + 1)}, (pathGraph (n + 1)).Adj i j →
          (X' i ∩ X' j).ncard = 2 * t - 1 := fun {i j} hij ↦ by
        have h := coe_subset_ncard (V := V') (X i.castSucc ∩ X j.castSucc)
          (fun _ hw ↦ Set.mem_iUnion.mpr ⟨i, hw.1⟩) ((hbags i.castSucc).1.inter_of_left _)
        rw [show X' i ∩ X' j = {v : V' | v.1 ∈ X i.castSucc ∩ X j.castSucc} from rfl, h.2]
        rw [pathGraph_adj] at hij
        exact hinter (pathGraph_adj.mpr (by simpa only [Fin.val_castSucc] using hij))
      let eXS : X s ≃ X' ⟨n, Nat.lt_succ_self n⟩ :=
        ⟨fun ⟨u, hu⟩ ↦ ⟨⟨u, Set.mem_iUnion.mpr ⟨Fin.last n, hu⟩⟩, hu⟩,
         fun ⟨u, hu⟩ ↦ ⟨u.1, hu⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      obtain ⟨B_s, hB_s_mem, hB_s_simp, e_s, he_s⟩ :=
        ih (Nat.succ_pos n) (F.induce V') X' hPD' hbags' hinter' (xS.trans eXS)
      obtain ⟨i, B', hEq, hB'_simp, e', hL', hAdj', hCov'⟩ := extendChild_2t F
        (fun u hu ↦ Set.mem_iUnion.mpr ⟨Fin.last n, hu⟩) hu₀_r hu₀_not_V hu₀_uniq hxj₀ hx_agree
        B_s hB_s_simp e_s (fun k ↦ congrArg Subtype.val (he_s k))
      have hB'_mem : InLasserre t B' := by
        rcases hEq with rfl | rfl
        · exact .series (.atomic (isAtomic_diagExcept t i)) hB_s_mem
        · exact .series hB_s_mem (.atomic (isAtomic_diagExcept t i))
      have hV'u_eq : V' ∪ X r = Set.univ := by
        rw [← hPD.iUnion_eq_univ]; ext v; simp only [Set.mem_union, Set.mem_iUnion, V']
        refine ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩) fun hr ↦ ⟨r, hr⟩,
          fun ⟨q, hq⟩ ↦ ?_⟩
        by_cases hqr : q = r
        · exact .inr (hqr ▸ hq)
        · obtain ⟨q', hq'⟩ := exists_castSucc_of_ne_last hqr; exact .inl ⟨q', hq'.symm ▸ hq⟩
      let A := rootBagGraph F (X r) x
      obtain ⟨eP, hP_simp, hLP, hAdjP, hInA, hInB'⟩ := parallel_glue_realization F A B'
        (X r) (V' ∪ X r) (X r) Set.inter_subset_left (fun k ↦ (x k).1)
        (fun u hu ↦ ⟨x.symm ⟨u, hu⟩, congrArg Subtype.val (x.apply_symm_apply ⟨u, hu⟩)⟩)
        x e' (fun k ↦ by rw [labelAt_rootBagGraph]; rfl) hL' (fun _ _ h ↦ h) hAdj'
      refine ⟨A.parallel B', .parallelAtomic (isAtomic_rootBagGraph F _ x) hB'_mem, hP_simp,
        graphIsoOfVertexEquivUniv F (A.parallel B') (by
          rw [Set.union_eq_right.mpr Set.subset_union_right, hV'u_eq]) eP hAdjP
          fun u v _ _ huv ↦ ?_, hLP⟩
      obtain ⟨q, hqu, hqv⟩ := hPD.exists_bag_of_adj huv
      by_cases hqr : q = r
      · subst hqr; refine hInA u v hqu hqv ?_
        change F.Adj (x (x.symm ⟨u, hqu⟩)).1 (x (x.symm ⟨v, hqv⟩)).1
        simpa [x.apply_symm_apply] using huv
      · obtain ⟨q', hq'⟩ := exists_castSucc_of_ne_last hqr
        exact hInB' u v (.inl (Set.mem_iUnion.mpr ⟨q', hq'.symm ▸ hqu⟩))
          (.inl (Set.mem_iUnion.mpr ⟨q', hq'.symm ▸ hqv⟩))
          (hCov' u v (Set.mem_iUnion.mpr ⟨q', hq'.symm ▸ hqu⟩)
            (Set.mem_iUnion.mpr ⟨q', hq'.symm ▸ hqv⟩) huv)

/-- **Lemma `lem:pw`**: for `t ≥ 1`, every finite simple graph of pathwidth at most `2 * t - 1`
underlies a simple bilabelled graph in $\mathcal{L}_t$. -/
theorem underlyingLasserre_of_hasPathwidthLe {t : ℕ} (ht : 1 ≤ t) {U : Type} [Finite U]
    {F : SimpleGraph U} (hF : F.HasPathwidthLe (2 * t - 1)) :
    UnderlyingSimple (InLasserre t) F := by
  by_cases hcard : Nat.card U ≤ 2 * t
  · exact underlyingLasserre_of_natCard_le_two_mul hcard
  · have hle : (2 * t - 1) + 1 ≤ Nat.card U := by omega
    obtain ⟨m, X, hPD, hbags, hinter⟩ := exists_pathDecomposition_card_eq_of_pathwidth_le hF hle
    have hbags' : ∀ i : Fin m, (X i).Finite ∧ (X i).ncard = 2 * t := fun i ↦ by
      simpa [show 2 * t - 1 + 1 = 2 * t by omega] using hbags i
    let last : Fin m := ⟨m - 1, Nat.sub_lt hPD.one_le Nat.one_pos⟩
    obtain ⟨x⟩ := equivFin_of_finite_ncard (hbags' last).1 (hbags' last).2
    obtain ⟨B, hB_mem, hB_simp, e, _⟩ :=
      path_decomposition_realization ht m hPD.one_le F X hPD hbags' hinter x
    exact .inr ⟨B, hB_mem, hB_simp, ⟨e.symm⟩⟩

end PathwidthToLasserre

section TreeSplittingHelpers

private lemma mem_support_of_mk_mem_edges {I : Type*} {G : SimpleGraph I} {a b : I}
    (w : G.Walk a b) {x y : I} (he : s(x, y) ∈ w.edges) : y ∈ w.support := by
  induction w with
  | nil => simp at he
  | @cons u v _ _ q ih =>
    simp only [Walk.edges_cons, List.mem_cons, Walk.support_cons] at he ⊢
    rcases he with heq | heq
    · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact .inr q.start_mem_support
      · exact .inl rfl
    · exact .inr (ih heq)

private def walkToDeleteEdges {I : Type*} {G : SimpleGraph I} {a b : I}
    (w : G.Walk a b) {e : Sym2 I} (he : e ∉ w.edges) : (G.deleteEdges {e}).Walk a b :=
  match w with
  | .nil => .nil
  | .cons huv q =>
    .cons (deleteEdges_adj.mpr ⟨huv, fun hmem ↦
      he ((Set.mem_singleton_iff.mp hmem).symm ▸ List.mem_cons_self)⟩)
      (walkToDeleteEdges q fun hq ↦ he (List.mem_cons_of_mem _ hq))

private lemma disjoint_bridgeReachSet_of_adj_ne {I : Type} {T : SimpleGraph I}
    (hT : T.IsTree) {r s₁ s₂ : I} (h₁ : T.Adj r s₁) (h₂ : T.Adj r s₂) (hne : s₁ ≠ s₂) :
    Disjoint (T.bridgeReachSet s₁ r) (T.bridgeReachSet s₂ r) := by
  classical
  rw [Set.disjoint_left]; intro q hq₁ hq₂
  obtain ⟨p₂⟩ := mem_bridgeReachSet.mp hq₂
  let fDel : (T.deleteEdges {s(s₂, r)}) →g T := ⟨id, fun {a b} h ↦ (deleteEdges_adj.mp h).1⟩
  let p : T.Walk s₂ q := p₂.map fDel
  have hr_not_p : r ∉ p.support := fun hr ↦
    (hT.isTreeCut_bridgeReachSet h₂.symm).v_notMem (mem_bridgeReachSet.mpr
      ⟨p₂.takeUntil r (by simpa [p, Walk.support_map, fDel] using hr)⟩)
  exact hne ((hT.isTreeCut_bridgeReachSet h₁.symm).unique_crossing h₂.symm
    (((hT.isTreeCut_bridgeReachSet h₁.symm).mem_iff_of_walk_notMem_edges fun hed ↦
      hr_not_p (mem_support_of_mk_mem_edges p hed)).mpr hq₁)
    (hT.isTreeCut_bridgeReachSet h₁.symm).v_notMem).1.symm

private lemma exists_adj_mem_bridgeReachSet_of_ne {I : Type} {T : SimpleGraph I}
    (hT : T.IsTree) {r q : I} (hne : r ≠ q) :
    ∃ s : I, T.Adj r s ∧ q ∈ T.bridgeReachSet s r := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path r q
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ s _ hadj q' =>
    have hnd := hp.support_nodup; simp only [Walk.support_cons, List.nodup_cons] at hnd
    exact ⟨s, hadj, mem_bridgeReachSet.mpr ⟨walkToDeleteEdges q' fun he ↦
      hnd.1 (mem_support_of_mk_mem_edges q' he)⟩⟩

private lemma isTreeDecomposition_induce_bridgeReachSet {U I : Type} {F : SimpleGraph U}
    {T : SimpleGraph I} {X : I → Set U} (hTD : F.IsTreeDecomposition T X)
    {r s : I} (hadj : T.Adj r s) :
    let Ts := T.bridgeReachSet s r; let Vs : Set U := ⋃ q ∈ Ts, X q
    (F.induce Vs).IsTreeDecomposition (T.induce Ts) (fun q : Ts ↦ {v : Vs | v.1 ∈ X q.1}) := by
  classical
  intro Ts Vs; have hcut := hTD.isTree.isTreeCut_bridgeReachSet hadj.symm
  refine ⟨hTD.isTree.isTree_induce_bridgeReachSet s r,
    by ext ⟨v, hv⟩; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true,
      Subtype.exists]; simpa [Vs] using hv, ?_, fun ⟨v, _⟩ ↦ ?_⟩
  · intro ⟨u, hu⟩ ⟨v, hv⟩ huv; obtain ⟨q, hqu, hqv⟩ := hTD.exists_bag_of_adj huv
    by_cases hq : q ∈ Ts
    · exact ⟨⟨q, hq⟩, hqu, hqv⟩
    · rcases Set.mem_iUnion₂.mp hu with ⟨qu, hqu_Ts, hqu_mem⟩
      rcases Set.mem_iUnion₂.mp hv with ⟨qv, hqv_Ts, hqv_mem⟩
      exact ⟨⟨s, T.self_mem_bridgeReachSet s r⟩,
        ((hcut.preconnected_induce_iff.mp (hTD.preconnected_fiber u)).2.2
          ⟨qu, hqu_mem, hqu_Ts⟩ ⟨q, hqu, hq⟩).1,
        ((hcut.preconnected_induce_iff.mp (hTD.preconnected_fiber v)).2.2
          ⟨qv, hqv_mem, hqv_Ts⟩ ⟨q, hqv, hq⟩).1⟩
  · rintro ⟨⟨a, haT⟩, ha⟩ ⟨⟨b, hbT⟩, hb⟩
    obtain ⟨p⟩ := (hcut.preconnected_induce_iff.mp (hTD.preconnected_fiber v)).1
      ⟨a, ha, haT⟩ ⟨b, hb, hbT⟩
    let φ : (T.induce ({q : I | v ∈ X q} ∩ Ts)) →g
        ((T.induce Ts).induce {q : Ts | v ∈ X q.1}) :=
      ⟨fun q ↦ ⟨⟨q.1, q.2.2⟩, q.2.1⟩, fun h ↦ h⟩
    exact ⟨p.map φ⟩

private lemma hbags_induce_bridge {U I : Type} {T : SimpleGraph I} {X : I → Set U}
    {m : ℕ} (hbags : ∀ q : I, (X q).Finite ∧ (X q).ncard = m) (r s : I) :
    let Ts := T.bridgeReachSet s r; let Vs : Set U := ⋃ q ∈ Ts, X q
    ∀ q : Ts, ({v : Vs | v.1 ∈ X q.1}).Finite ∧ ({v : Vs | v.1 ∈ X q.1}).ncard = m := fun q ↦
  let h := coe_subset_ncard (V := ⋃ q ∈ T.bridgeReachSet s r, X q) (X q.1)
    (fun _ hv ↦ Set.mem_iUnion₂.mpr ⟨q.1, q.2, hv⟩) (hbags q.1).1
  ⟨h.1, h.2.trans (hbags q.1).2⟩

private lemma hinter_induce_bridge {U I : Type} {T : SimpleGraph I} {X : I → Set U}
    {k : ℕ} (hXf : ∀ q : I, (X q).Finite)
    (hinter : ∀ {a b : I}, T.Adj a b → (X a ∩ X b).ncard = k) (r s : I) :
    let Ts := T.bridgeReachSet s r; let Vs : Set U := ⋃ q ∈ Ts, X q
    ∀ {a b : Ts}, (T.induce Ts).Adj a b →
      ({v : Vs | v.1 ∈ X a.1} ∩ {v : Vs | v.1 ∈ X b.1}).ncard = k := fun {a b} hab ↦ by
  let Vs : Set U := ⋃ q ∈ T.bridgeReachSet s r, X q
  have h := coe_subset_ncard (V := Vs) (X a.1 ∩ X b.1)
    (fun _ hv ↦ Set.mem_iUnion₂.mpr ⟨a.1, a.2, hv.1⟩) ((hXf a.1).inter_of_left _)
  rw [show ({v : Vs | v.1 ∈ X a.1} ∩ {v : Vs | v.1 ∈ X b.1}) =
      {v : Vs | v.1 ∈ X a.1 ∩ X b.1} from rfl, h.2]
  exact hinter hab

private lemma mem_s_of_mem_bridge_union_of_mem_root {U I : Type} {F : SimpleGraph U}
    {T : SimpleGraph I} {X : I → Set U} (hTD : F.IsTreeDecomposition T X)
    {r s : I} (hadj : T.Adj r s) {u : U}
    (huV : u ∈ ⋃ q ∈ T.bridgeReachSet s r, X q) (huR : u ∈ X r) : u ∈ X s := by
  have hcut := hTD.isTree.isTreeCut_bridgeReachSet hadj.symm
  rcases Set.mem_iUnion₂.mp huV with ⟨q, hqT, hqu⟩
  exact ((hcut.preconnected_induce_iff.mp (hTD.preconnected_fiber u)).2.2
    ⟨q, hqu, hqT⟩ ⟨r, huR, hcut.v_notMem⟩).1

private lemma inter_sl_bridge_subset_root {U I : Type} {F : SimpleGraph U}
    {T : SimpleGraph I} {X : I → Set U} (hTD : F.IsTreeDecomposition T X)
    {r s : I} {l' : List I} (hsl' : s ∉ l') (hadj_s : T.Adj r s)
    (hadj_l' : ∀ s' ∈ l', T.Adj r s') :
    (X r ∪ ⋃ s' ∈ l', ⋃ q ∈ T.bridgeReachSet s' r, X q) ∩
      ((⋃ q ∈ T.bridgeReachSet s r, X q) ∪ X r) ⊆ X r := by
  rintro u ⟨huR | huL, huS | huR⟩
  · exact huR
  · exact huR
  · rcases Set.mem_iUnion₂.mp huL with ⟨s', hs', hus'⟩
    have hcut := hTD.isTree.isTreeCut_bridgeReachSet (hadj_l' s' hs').symm
    have hdisj := disjoint_bridgeReachSet_of_adj_ne hTD.isTree (hadj_l' s' hs') hadj_s
      (fun h ↦ hsl' (h ▸ hs'))
    rcases Set.mem_iUnion₂.mp hus' with ⟨q₁, hq₁, huq₁⟩
    rcases Set.mem_iUnion₂.mp huS with ⟨q₂, hq₂, huq₂⟩
    exact ((hcut.preconnected_induce_iff.mp (hTD.preconnected_fiber u)).2.2
      ⟨q₁, huq₁, hq₁⟩ ⟨q₂, huq₂, Set.disjoint_right.mp hdisj hq₂⟩).2
  · exact huR

private lemma univ_eq_root_union_neighborList {U I : Type} [Fintype I] {F : SimpleGraph U}
    {T : SimpleGraph I} [DecidableRel T.Adj] {X : I → Set U}
    (hTD : F.IsTreeDecomposition T X) (r : I) :
    X r ∪ ⋃ s ∈ (T.neighborFinset r).toList, ⋃ q ∈ T.bridgeReachSet s r, X q = Set.univ := by
  have hsub : (⋃ s ∈ (T.neighborFinset r).toList, ⋃ q ∈ T.bridgeReachSet s r, X q) =
      ⋃ s ∈ T.neighborSet r, ⋃ q ∈ T.bridgeReachSet s r, X q := by
    ext u; simp [mem_neighborFinset, mem_neighborSet]
  rw [hsub, ← hTD.iUnion_eq_univ]
  ext u; simp only [Set.mem_union, Set.mem_iUnion, mem_neighborSet]
  refine ⟨fun h ↦ h.elim (fun hr ↦ ⟨r, hr⟩) fun ⟨_, _, q, _, hq⟩ ↦ ⟨q, hq⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  by_cases hqr : q = r
  · exact .inl (hqr ▸ hq)
  · obtain ⟨s, hrs, hqs⟩ := exists_adj_mem_bridgeReachSet_of_ne hTD.isTree (Ne.symm hqr)
    exact .inr ⟨s, hrs, q, hqs, hq⟩

private lemma adj_mem_root_or_neighbor {U I : Type} {F : SimpleGraph U}
    {T : SimpleGraph I} {X : I → Set U} (hTD : F.IsTreeDecomposition T X) (r : I)
    {u v : U} (huv : F.Adj u v) :
    (u ∈ X r ∧ v ∈ X r) ∨ ∃ s : I, T.Adj r s ∧
      u ∈ (⋃ q ∈ T.bridgeReachSet s r, X q) ∧ v ∈ (⋃ q ∈ T.bridgeReachSet s r, X q) := by
  obtain ⟨q, hqu, hqv⟩ := hTD.exists_bag_of_adj huv
  by_cases hqr : q = r
  · exact .inl ⟨hqr ▸ hqu, hqr ▸ hqv⟩
  · obtain ⟨s, hrs, hqs⟩ := exists_adj_mem_bridgeReachSet_of_ne hTD.isTree (Ne.symm hqr)
    exact .inr ⟨s, hrs, Set.mem_iUnion₂.mpr ⟨q, hqs, hqu⟩, Set.mem_iUnion₂.mpr ⟨q, hqs, hqv⟩⟩

end TreeSplittingHelpers

section TreewidthToLasserrePlus

private lemma tree_decomposition_realization_2t {t : ℕ} (ht : 1 ≤ t) :
    ∀ (m : ℕ) {I U : Type} [Finite I] [Finite U] (F : SimpleGraph U)
      (T : SimpleGraph I) (X : I → Set U), Nat.card I = m →
      F.IsTreeDecomposition T X →
      (∀ q : I, (X q).Finite ∧ (X q).ncard = 2 * t) →
      (∀ {a b : I}, T.Adj a b → (X a ∩ X b).ncard = 2 * t - 1) →
      ∀ (r : I) (x : Fin (2 * t) ≃ X r),
        ∃ B : BilabelledGraph t t, InLasserrePlus t B ∧ B.IsSimple ∧
          ∃ e : B.toSimpleGraph ≃g F, ∀ k : Fin (2 * t), e (labelAt B k) = (x k).1 := by
  intro m; induction m using Nat.strongRecOn with | ind m ih =>
    intro I U _ _ F T X hm hTD hbags hinter r x
    classical
    let _ : Fintype I := Fintype.ofFinite I
    let _ : DecidableRel T.Adj := Classical.decRel T.Adj
    let Vbr (s : I) : Set U := ⋃ q ∈ T.bridgeReachSet s r, X q
    have hChild : ∀ (s : I) (hadj : T.Adj r s),
        ∃ B' : BilabelledGraph t t, InLasserrePlus t B' ∧ B'.IsSimple ∧
          ∃ e' : B'.Vertex ≃ ↥(Vbr s ∪ X r),
            (∀ k, (e' (labelAt B' k)).1 = (x k).1) ∧
            (∀ a b, B'.graph.adj a b → F.Adj (e' a).1 (e' b).1) ∧
            (∀ u v (hu : u ∈ Vbr s) (hv : v ∈ Vbr s),
              F.Adj u v → B'.graph.adj (e'.symm ⟨u, .inl hu⟩) (e'.symm ⟨v, .inl hv⟩)) := by
      intro s hadj
      obtain ⟨u₀, _, j₀, xS, hu₀_r, hu₀_s, hu₀_uniq, _, _, hxj₀, _, hx_agree⟩ :=
        childLabelEquiv (by omega) (hbags r).1 (hbags r).2 (hbags s).1 (hbags s).2
          (hinter hadj) x
      have hu₀_not_V : u₀ ∉ Vbr s := fun huV ↦
        hu₀_s (mem_s_of_mem_bridge_union_of_mem_root hTD hadj huV hu₀_r)
      let Ts := T.bridgeReachSet s r; let s₀ : Ts := ⟨s, T.self_mem_bridgeReachSet s r⟩
      let eXS : X s ≃ {v : Vbr s | v.1 ∈ X s₀.1} :=
        ⟨fun ⟨u, hu⟩ ↦ ⟨⟨u, Set.mem_iUnion₂.mpr ⟨s, s₀.2, hu⟩⟩, hu⟩,
         fun ⟨u, hu⟩ ↦ ⟨u.1, hu⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      obtain ⟨B_s, hB_s_mem, hB_s_simp, e_s, he_s⟩ :=
        ih (Nat.card Ts) (hm ▸ hTD.isTree.card_bridgeReachSet_lt hadj.symm)
          (F.induce (Vbr s)) (T.induce Ts) (fun q ↦ {v : Vbr s | v.1 ∈ X q.1}) rfl
          (isTreeDecomposition_induce_bridgeReachSet hTD hadj) (hbags_induce_bridge hbags r s)
          (hinter_induce_bridge (fun q ↦ (hbags q).1) hinter r s) s₀ (xS.trans eXS)
      obtain ⟨i, B', hEq, hB'_simp, e', hL', hAdj', hCov'⟩ := extendChild_2t F
        (fun u hu ↦ Set.mem_iUnion₂.mpr ⟨s, s₀.2, hu⟩) hu₀_r hu₀_not_V hu₀_uniq hxj₀ hx_agree
        B_s hB_s_simp e_s (fun k ↦ congrArg Subtype.val (he_s k))
      have hB'_mem : InLasserrePlus t B' := by
        rcases hEq with rfl | rfl
        · exact .series (.atomic (isAtomic_diagExcept t i)) hB_s_mem
        · exact .series hB_s_mem (.atomic (isAtomic_diagExcept t i))
      exact ⟨B', hB'_mem, hB'_simp, e', hL', hAdj', hCov'⟩
    have hFold : ∀ l : List I, l.Nodup → (∀ s ∈ l, T.Adj r s) →
        ∃ B : BilabelledGraph t t, InLasserrePlus t B ∧ B.IsSimple ∧
          ∃ e : B.Vertex ≃ ↥(X r ∪ ⋃ s ∈ l, Vbr s),
            (∀ k, (e (labelAt B k)).1 = (x k).1) ∧
            (∀ a b, B.graph.adj a b → F.Adj (e a).1 (e b).1) ∧
            (∀ u v (hu : u ∈ X r) (hv : v ∈ X r),
              F.Adj u v → B.graph.adj (e.symm ⟨u, .inl hu⟩) (e.symm ⟨v, .inl hv⟩)) ∧
            (∀ s (hs : s ∈ l), ∀ u v (hu : u ∈ Vbr s) (hv : v ∈ Vbr s), F.Adj u v →
              B.graph.adj (e.symm ⟨u, .inr (Set.mem_iUnion₂.mpr ⟨s, hs, hu⟩)⟩)
                (e.symm ⟨v, .inr (Set.mem_iUnion₂.mpr ⟨s, hs, hv⟩)⟩)) := by
      intro l; induction l with
      | nil =>
        intro _ _; let A := rootBagGraph F (X r) x
        have hS0 : (X r ∪ ⋃ s ∈ ([] : List I), Vbr s) = X r := by simp
        exact ⟨A, .atomic (isAtomic_rootBagGraph F _ x), rootBagGraph_isSimple F _ x,
          x.trans ⟨fun ⟨u, hu⟩ ↦ ⟨u, .inl hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, hS0 ▸ hu⟩,
            fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩,
          fun k ↦ by rw [labelAt_rootBagGraph]; rfl, fun _ _ h ↦ h,
          fun u v hu hv huv ↦ by
            change F.Adj (x (x.symm ⟨u, hu⟩)).1 (x (x.symm ⟨v, hv⟩)).1
            simpa [x.apply_symm_apply] using huv,
          fun s hs ↦ by cases hs⟩
      | @cons s l' ihL =>
        intro hnd hadjL; rcases List.nodup_cons.mp hnd with ⟨hsl', hnd'⟩
        have hadj_s := hadjL s List.mem_cons_self
        have hadj_l' : ∀ s' ∈ l', T.Adj r s' := fun s' hs' ↦ hadjL s' (.tail _ hs')
        obtain ⟨B₁, hB₁_mem, _, e₁, hL₁, hAdj₁, hRoot₁, hCov₁⟩ := ihL hnd' hadj_l'
        obtain ⟨B₂, hB₂_mem, _, e₂, hL₂, hAdj₂, hCov₂⟩ := hChild s hadj_s
        obtain ⟨eP, hP_simp, hLP, hAdjP, hIn1, hIn2⟩ := parallel_glue_realization F B₁ B₂
          (X r ∪ ⋃ s' ∈ l', Vbr s') (Vbr s ∪ X r) (X r)
          (inter_sl_bridge_subset_root hTD hsl' hadj_s hadj_l') (fun k ↦ (x k).1)
          (fun u hu ↦ ⟨x.symm ⟨u, hu⟩, congrArg Subtype.val (x.apply_symm_apply ⟨u, hu⟩)⟩)
          e₁ e₂ hL₁ hL₂ hAdj₁ hAdj₂
        refine ⟨B₁.parallel B₂, .parallel hB₁_mem hB₂_mem, hP_simp,
          eP.trans (equivUnionCons (X r) Vbr s l'), hLP, hAdjP,
          fun u v hu hv huv ↦ hIn1 u v (.inl hu) (.inl hv) (hRoot₁ u v hu hv huv), ?_⟩
        intro s' hs' u v hu hv huv
        rcases List.mem_cons.mp hs' with rfl | hs'l
        · exact hIn2 u v (.inl hu) (.inl hv) (hCov₂ u v hu hv huv)
        · exact hIn1 u v (.inr (Set.mem_iUnion₂.mpr ⟨s', hs'l, hu⟩))
            (.inr (Set.mem_iUnion₂.mpr ⟨s', hs'l, hv⟩)) (hCov₁ s' hs'l u v hu hv huv)
    let N := (T.neighborFinset r).toList
    obtain ⟨B, hB_mem, hB_simp, e, hL, hAdj, hRoot, hCov⟩ := hFold N (Finset.nodup_toList _)
      fun s hs ↦ (mem_neighborFinset T r s).mp (Finset.mem_toList.mp hs)
    refine ⟨B, hB_mem, hB_simp, graphIsoOfVertexEquivUniv F B
      (univ_eq_root_union_neighborList hTD r) e hAdj fun u v _ _ huv ↦ ?_, hL⟩
    rcases adj_mem_root_or_neighbor hTD r huv with ⟨haR, hbR⟩ | ⟨s, hrs, haV, hbV⟩
    · exact hRoot u v haR hbR huv
    · exact hCov s (Finset.mem_toList.mpr ((mem_neighborFinset T r s).mpr hrs)) u v haV hbV huv

/-- **Lemma `lem:tw2t`**: for `t ≥ 1`, every finite simple graph of treewidth at most `2 * t - 1`
underlies a simple bilabelled graph in $\mathcal{L}_t^+$. -/
theorem underlyingLasserrePlus_of_hasTreewidthLe {t : ℕ} (ht : 1 ≤ t) {U : Type} [Finite U]
    {F : SimpleGraph U} (hF : F.HasTreewidthLe (2 * t - 1)) :
    UnderlyingSimple (InLasserrePlus t) F := by
  by_cases hcard : Nat.card U ≤ 2 * t
  · rcases underlyingLasserre_of_natCard_le_two_mul hcard with hU | ⟨B, hB, hS, ⟨e⟩⟩
    · exact .inl hU
    · exact .inr ⟨B, hB.toPlus, hS, ⟨e⟩⟩
  · have hle : (2 * t - 1) + 1 ≤ Nat.card U := by omega
    obtain ⟨n, T, X, hTD, hbags, hinter⟩ :=
      exists_treeDecomposition_card_eq_of_treewidth_le hF hle
    have hbags' : ∀ q : Fin n, (X q).Finite ∧ (X q).ncard = 2 * t := fun q ↦ by
      simpa [show 2 * t - 1 + 1 = 2 * t by omega] using hbags q
    obtain ⟨r⟩ := hTD.isTree.connected.nonempty
    obtain ⟨x⟩ := equivFin_of_finite_ncard (hbags' r).1 (hbags' r).2
    obtain ⟨B, hB_mem, hB_simp, e, _⟩ :=
      tree_decomposition_realization_2t ht (Nat.card (Fin n)) F T X rfl hTD hbags' hinter r x
    exact .inr ⟨B, hB_mem, hB_simp, ⟨e.symm⟩⟩

end TreewidthToLasserrePlus

section TreewidthToLasserre

private lemma labelAt_concat_of_in_out {t : ℕ} {U : Type} (B : BilabelledGraph t t)
    {S : Set U} (e : B.Vertex ≃ S) (y : Fin t → U)
    (h : ∀ i, (e (B.inLabel i)).1 = y i ∧ (e (B.outLabel i)).1 = y i) (k : Fin (2 * t)) :
    (e (labelAt B k)).1 = concatTuple y y k := by
  rcases hk : (joinFin t).symm k with i | j <;> rw [(Equiv.symm_apply_eq (joinFin t)).mp hk]
  · rw [labelAt_inl, (h i).1, concatTuple_inl]
  · rw [labelAt_inr, (h j).2, concatTuple_inr]

private lemma tree_decomposition_realization_t {t : ℕ} (ht : 1 ≤ t) :
    ∀ (m : ℕ) {I U : Type} [Finite I] [Finite U] (F : SimpleGraph U)
      (T : SimpleGraph I) (X : I → Set U), Nat.card I = m →
      F.IsTreeDecomposition T X →
      (∀ q : I, (X q).Finite ∧ (X q).ncard = t) →
      (∀ {a b : I}, T.Adj a b → (X a ∩ X b).ncard = t - 1) →
      ∀ (r : I) (x : Fin t ≃ X r),
        ∃ B : BilabelledGraph t t, InLasserre t B ∧ B.IsSimple ∧
          ∃ e : B.toSimpleGraph ≃g F,
            ∀ i : Fin t, e (B.inLabel i) = (x i).1 ∧ e (B.outLabel i) = (x i).1 := by
  intro m; induction m using Nat.strongRecOn with | ind m ih =>
    intro I U _ _ F T X hm hTD hbags hinter r x
    classical
    let _ : Fintype I := Fintype.ofFinite I
    let _ : DecidableRel T.Adj := Classical.decRel T.Adj
    let Vbr (s : I) : Set U := ⋃ q ∈ T.bridgeReachSet s r, X q
    have hChild : ∀ (s : I) (hadj : T.Adj r s),
        ∃ B' : BilabelledGraph t t, InLasserre t B' ∧ B'.IsSimple ∧
          ∃ e' : B'.Vertex ≃ ↥(Vbr s ∪ X r),
            (∀ i, (e' (B'.inLabel i)).1 = (x i).1 ∧ (e' (B'.outLabel i)).1 = (x i).1) ∧
            (∀ a b, B'.graph.adj a b → F.Adj (e' a).1 (e' b).1) ∧
            (∀ u v (hu : u ∈ Vbr s) (hv : v ∈ Vbr s),
              F.Adj u v → B'.graph.adj (e'.symm ⟨u, .inl hu⟩) (e'.symm ⟨v, .inl hv⟩)) := by
      intro s hadj
      obtain ⟨u₀, _, j₀, xS, hu₀_r, hu₀_s, hu₀_uniq, _, _, hxj₀, _, hx_agree⟩ :=
        childLabelEquiv ht (hbags r).1 (hbags r).2 (hbags s).1 (hbags s).2 (hinter hadj) x
      have hu₀_not_V : u₀ ∉ Vbr s := fun huV ↦
        hu₀_s (mem_s_of_mem_bridge_union_of_mem_root hTD hadj huV hu₀_r)
      let Ts := T.bridgeReachSet s r; let s₀ : Ts := ⟨s, T.self_mem_bridgeReachSet s r⟩
      let eXS : X s ≃ {v : Vbr s | v.1 ∈ X s₀.1} :=
        ⟨fun ⟨u, hu⟩ ↦ ⟨⟨u, Set.mem_iUnion₂.mpr ⟨s, s₀.2, hu⟩⟩, hu⟩,
         fun ⟨u, hu⟩ ↦ ⟨u.1, hu⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      obtain ⟨B_s, hB_s_mem, hB_s_simp, e_s, he_s⟩ :=
        ih (Nat.card Ts) (hm ▸ hTD.isTree.card_bridgeReachSet_lt hadj.symm)
          (F.induce (Vbr s)) (T.induce Ts) (fun q ↦ {v : Vbr s | v.1 ∈ X q.1}) rfl
          (isTreeDecomposition_induce_bridgeReachSet hTD hadj) (hbags_induce_bridge hbags r s)
          (hinter_induce_bridge (fun q ↦ (hbags q).1) hinter r s) s₀ (xS.trans eXS)
      let B' := (atomicI t (joinFin t (.inl j₀)) (joinFin t (.inr j₀))).parallel
        ((diagExcept t j₀).series (B_s.series (diagExcept t j₀)))
      let eIso := atomicI_parallel_diagExcept_series_diagExcept_iso t j₀ B_s
      obtain ⟨hB'_simp, e', hInl, hInr, hAdj', hCov'⟩ := addFresh_realization F hu₀_r hu₀_not_V
        (fun z hz hzu ↦ Set.mem_iUnion₂.mpr ⟨s, s₀.2, hu₀_uniq z hz hzu⟩) B_s B' _ _ eIso
        hB_s_simp e_s
      refine ⟨B', .parallelAtomic (isAtomic_atomicI _ _ _) (.series (.atomic (isAtomic_diagExcept
        t j₀)) (.series hB_s_mem (.atomic (isAtomic_diagExcept t j₀)))), hB'_simp, e',
        fun i ↦ ?_, hAdj', hCov'⟩
      by_cases hij : i = j₀
      · subst hij; rw [eIso.toEquiv.eq_symm_apply.mpr ((eIso.map_inLabel' i).trans
            (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)), eIso.toEquiv.eq_symm_apply.mpr
            ((eIso.map_outLabel' i).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)),
          hInr, hxj₀]; exact ⟨rfl, rfl⟩
      · rw [eIso.toEquiv.eq_symm_apply.mpr ((eIso.map_inLabel' i).trans (ite_eq_right_iff.mpr
            fun h ↦ absurd h hij)), eIso.toEquiv.eq_symm_apply.mpr ((eIso.map_outLabel' i).trans
            (ite_eq_right_iff.mpr fun h ↦ absurd h hij)), hInl, hInl]
        exact ⟨(congrArg Subtype.val (he_s i).1).trans (hx_agree i hij),
          (congrArg Subtype.val (he_s i).2).trans (hx_agree i hij)⟩
    have hFold : ∀ l : List I, l.Nodup → (∀ s ∈ l, T.Adj r s) →
        ∃ B : BilabelledGraph t t, InLasserre t B ∧ B.IsSimple ∧
          ∃ e : B.Vertex ≃ ↥(X r ∪ ⋃ s ∈ l, Vbr s),
            (∀ i, (e (B.inLabel i)).1 = (x i).1 ∧ (e (B.outLabel i)).1 = (x i).1) ∧
            (∀ a b, B.graph.adj a b → F.Adj (e a).1 (e b).1) ∧
            (∀ s (hs : s ∈ l), ∀ u v (hu : u ∈ Vbr s) (hv : v ∈ Vbr s), F.Adj u v →
              B.graph.adj (e.symm ⟨u, .inr (Set.mem_iUnion₂.mpr ⟨s, hs, hu⟩)⟩)
                (e.symm ⟨v, .inr (Set.mem_iUnion₂.mpr ⟨s, hs, hv⟩)⟩)) := by
      intro l; induction l with
      | nil =>
        intro _ _; have hS0 : (X r ∪ ⋃ s ∈ ([] : List I), Vbr s) = X r := by simp
        exact ⟨diagAll t, .atomic (isAtomic_diagAll t), fun _ h ↦ h,
          x.trans ⟨fun ⟨u, hu⟩ ↦ ⟨u, .inl hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, hS0 ▸ hu⟩,
            fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩,
          fun _ ↦ ⟨rfl, rfl⟩, fun _ _ h ↦ h.elim, fun s hs ↦ by cases hs⟩
      | @cons s l' ihL =>
        intro hnd hadjL; rcases List.nodup_cons.mp hnd with ⟨hsl', hnd'⟩
        have hadj_s := hadjL s List.mem_cons_self
        have hadj_l' : ∀ s' ∈ l', T.Adj r s' := fun s' hs' ↦ hadjL s' (.tail _ hs')
        obtain ⟨B₁, hB₁_mem, _, e₁, hL₁, hAdj₁, hCov₁⟩ := ihL hnd' hadj_l'
        obtain ⟨B₂, hB₂_mem, _, e₂, hL₂, hAdj₂, hCov₂⟩ := hChild s hadj_s
        obtain ⟨eS, hS_simp, hLS, hAdjS, hIn1, hIn2⟩ := series_glue_realization F B₁ B₂
          (X r ∪ ⋃ s' ∈ l', Vbr s') (Vbr s ∪ X r) (X r)
          (inter_sl_bridge_subset_root hTD hsl' hadj_s hadj_l') (fun i ↦ (x i).1)
          (fun u hu ↦ ⟨x.symm ⟨u, hu⟩, congrArg Subtype.val (x.apply_symm_apply ⟨u, hu⟩)⟩)
          e₁ e₂ hL₁ hL₂ hAdj₁ hAdj₂
        refine ⟨B₁.series B₂, .series hB₁_mem hB₂_mem, hS_simp,
          eS.trans (equivUnionCons (X r) Vbr s l'), hLS, hAdjS, ?_⟩
        intro s' hs' u v hu hv huv
        rcases List.mem_cons.mp hs' with rfl | hs'l
        · exact hIn2 u v (.inl hu) (.inl hv) (hCov₂ u v hu hv huv)
        · exact hIn1 u v (.inr (Set.mem_iUnion₂.mpr ⟨s', hs'l, hu⟩))
            (.inr (Set.mem_iUnion₂.mpr ⟨s', hs'l, hv⟩)) (hCov₁ s' hs'l u v hu hv huv)
    let N := (T.neighborFinset r).toList
    obtain ⟨B_all, hBall_mem, _, e_all, hL_all, hAdj_all, hCov_all⟩ := hFold N
      (Finset.nodup_toList _) fun s hs ↦ (mem_neighborFinset T r s).mp (Finset.mem_toList.mp hs)
    let A := rootDiagGraph F (X r) x; let y : Fin t → U := fun i ↦ (x i).1
    obtain ⟨eP, hP_simp, hLP, hAdjP, hInA, hInBall⟩ := parallel_glue_realization F A B_all
      (X r) (X r ∪ ⋃ s ∈ N, Vbr s) (X r) Set.inter_subset_left (concatTuple y y)
      (fun u hu ↦ ⟨joinFin t (.inl (x.symm ⟨u, hu⟩)), by
        rw [concatTuple_inl]; exact congrArg Subtype.val (x.apply_symm_apply ⟨u, hu⟩)⟩)
      x e_all (labelAt_concat_of_in_out A x y fun _ ↦ ⟨rfl, rfl⟩)
      (labelAt_concat_of_in_out B_all e_all y hL_all) (fun _ _ h ↦ h) hAdj_all
    let eFinal := graphIsoOfVertexEquivUniv F (A.parallel B_all)
      (by rw [← Set.union_assoc, Set.union_self, univ_eq_root_union_neighborList hTD r])
      eP hAdjP fun u v _ _ huv ↦ by
        rcases adj_mem_root_or_neighbor hTD r huv with ⟨haR, hbR⟩ | ⟨s, hrs, haV, hbV⟩
        · refine hInA u v haR hbR ?_
          change F.Adj (x (x.symm ⟨u, haR⟩)).1 (x (x.symm ⟨v, hbR⟩)).1
          simpa [x.apply_symm_apply] using huv
        · have hsN : s ∈ N := Finset.mem_toList.mpr ((mem_neighborFinset T r s).mpr hrs)
          exact hInBall u v (.inr (Set.mem_iUnion₂.mpr ⟨s, hsN, haV⟩))
            (.inr (Set.mem_iUnion₂.mpr ⟨s, hsN, hbV⟩)) (hCov_all s hsN u v haV hbV huv)
    refine ⟨A.parallel B_all, .parallelAtomic (isAtomic_rootDiagGraph F _ x) hBall_mem, hP_simp,
      eFinal, fun i ↦ ⟨?_, ?_⟩⟩
    · change (eP ((A.parallel B_all).inLabel i)).1 = (x i).1
      rw [← labelAt_inl, hLP, concatTuple_inl]
    · change (eP ((A.parallel B_all).outLabel i)).1 = (x i).1
      rw [← labelAt_inr, hLP, concatTuple_inr]

/-- **Lemma 4.19 (`lem:twt`)**: for `t ≥ 1`, every finite simple graph of treewidth at most `t - 1`
underlies a simple bilabelled graph in $\mathcal{L}_t$. Note that `final-theoretics.tex:1376` has a
minor subscript typo writing $\boldsymbol{F}$ in place of $\boldsymbol{F}_i$ inside
$\boldsymbol{I}^{j_i, t+j_i} \odot (\boldsymbol{K}_{j_i} \cdot \boldsymbol{F}_i \cdot
\boldsymbol{K}_{j_i})$. -/
theorem underlyingLasserre_of_hasTreewidthLe {t : ℕ} (ht : 1 ≤ t) {U : Type} [Finite U]
    {F : SimpleGraph U} (hF : F.HasTreewidthLe (t - 1)) :
    UnderlyingSimple (InLasserre t) F := by
  by_cases hcard : Nat.card U ≤ t
  · exact underlyingLasserre_of_natCard_le_two_mul (hcard.trans (by omega))
  · have hle : (t - 1) + 1 ≤ Nat.card U := by omega
    obtain ⟨n, T, X, hTD, hbags, hinter⟩ :=
      exists_treeDecomposition_card_eq_of_treewidth_le hF hle
    have hbags' : ∀ q : Fin n, (X q).Finite ∧ (X q).ncard = t := fun q ↦ by
      simpa [show t - 1 + 1 = t by omega] using hbags q
    obtain ⟨r⟩ := hTD.isTree.connected.nonempty
    obtain ⟨x⟩ := equivFin_of_finite_ncard (hbags' r).1 (hbags' r).2
    obtain ⟨B, hB_mem, hB_simp, e, _⟩ :=
      tree_decomposition_realization_t ht (Nat.card (Fin n)) F T X rfl hTD hbags' hinter r x
    exact .inr ⟨B, hB_mem, hB_simp, ⟨e.symm⟩⟩

end TreewidthToLasserre

section MainTheorems

universe u v

/-- For `t ≥ 1`, every simple graph underlying an element of $\mathcal{L}_t$ has treewidth
at most `3 * t - 1` (`HasTreewidthLe`). -/
theorem hasTreewidthLe_of_underlyingLasserre {t : ℕ} (ht : 1 ≤ t) {U : Type}
    {F : SimpleGraph U} (hF : UnderlyingSimple (InLasserre t) F) :
    F.HasTreewidthLe (3 * t - 1) :=
  hasTreewidthLe_of_underlyingLasserrePlus ht
    (hF.elim .inl fun ⟨B, hB, hS, e⟩ ↦ .inr ⟨B, hB.toPlus, hS, e⟩)

/-- **Theorem `thm:main2` (treewidth bound)**: for `t ≥ 1`, every finite simple graph underlying
an element of $\mathcal{L}_t$ satisfies `F.treewidth ≤ 3 * t - 1`. -/
theorem treewidth_le_of_underlyingLasserre {t : ℕ} (ht : 1 ≤ t) {U : Type} [Finite U]
    {F : SimpleGraph U} (hF : UnderlyingSimple (InLasserre t) F) :
    F.treewidth ≤ 3 * t - 1 :=
  SimpleGraph.treewidth_le_iff.mpr (hasTreewidthLe_of_underlyingLasserre ht hF)

/-- **Theorem `thm:main2` (homomorphism indistinguishability)**: for `t ≥ 1` and finite simple
graphs `G` and `H`, level-`t` Lasserre feasibility coincides with homomorphism
indistinguishability over `UnderlyingSimple (InLasserre t)`. -/
theorem homIndist_lasserre_equiv {t : ℕ} (ht : 1 ≤ t) {V : Type u} {W : Type v}
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    LasserreEquiv t G H ↔ HomIndistSimple (UnderlyingSimple (InLasserre t)) G H :=
  lasserreEquiv_iff_homIndistSimple_inLasserre ht G H

/-- **Theorem `thm:main2`**: for `t ≥ 1`, `UnderlyingSimple (InLasserre t)` is a minor-closed
graph class of treewidth at most `3 * t - 1`, and characterizes `LasserreEquiv t` via
homomorphism indistinguishability. -/
theorem minorClosed_lasserre_treewidth {t : ℕ} (ht : 1 ≤ t) :
    IsMinorClosedPred.{0} (UnderlyingSimple (InLasserre t)) ∧
      (∀ (U : Type) [Finite U] (F : SimpleGraph U),
        UnderlyingSimple (InLasserre t) F → F.treewidth ≤ 3 * t - 1) ∧
      (∀ {V : Type u} {W : Type v} [Finite V] [Finite W]
        (G : SimpleGraph V) (H : SimpleGraph W),
        LasserreEquiv t G H ↔ HomIndistSimple (UnderlyingSimple (InLasserre t)) G H) :=
  ⟨isMinorClosedPred_underlyingLasserre ht,
   fun _ _ _ hF ↦ treewidth_le_of_underlyingLasserre ht hF,
   fun G H ↦ homIndist_lasserre_equiv ht G H⟩

/-- **Theorem `thm:main3` (homomorphism indistinguishability)**: for `t ≥ 1` and finite simple
graphs `G` and `H`, level-`t` Lasserre feasibility with non-negativity constraints coincides with
homomorphism indistinguishability over `UnderlyingSimple (InLasserrePlus t)`. -/
theorem homIndist_lasserrePlus_equiv {t : ℕ} (ht : 1 ≤ t) {V : Type u} {W : Type v}
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    LasserrePlusEquiv t G H ↔ HomIndistSimple (UnderlyingSimple (InLasserrePlus t)) G H :=
  lasserrePlusEquiv_iff_homIndistSimple_inLasserrePlus ht G H

/-- **Theorem `thm:main3`**: for `t ≥ 1`, `UnderlyingSimple (InLasserrePlus t)` is a minor-closed
graph class of treewidth at most `3 * t - 1`, and characterizes `LasserrePlusEquiv t` via
homomorphism indistinguishability. -/
theorem minorClosed_lasserrePlus_treewidth {t : ℕ} (ht : 1 ≤ t) :
    IsMinorClosedPred.{0} (UnderlyingSimple (InLasserrePlus t)) ∧
      (∀ (U : Type) [Finite U] (F : SimpleGraph U),
        UnderlyingSimple (InLasserrePlus t) F → F.treewidth ≤ 3 * t - 1) ∧
      (∀ {V : Type u} {W : Type v} [Finite V] [Finite W]
        (G : SimpleGraph V) (H : SimpleGraph W),
        LasserrePlusEquiv t G H ↔ HomIndistSimple (UnderlyingSimple (InLasserrePlus t)) G H) :=
  ⟨isMinorClosedPred_underlyingLasserrePlus ht,
   fun _ _ _ hF ↦ treewidth_le_of_underlyingLasserrePlus ht hF,
   fun G H ↦ homIndist_lasserrePlus_equiv ht G H⟩

/-- Class inclusion $\mathcal{L}_t \subseteq \mathcal{L}_t^+$ (`fig:relationship`). -/
theorem underlyingLasserrePlus_of_underlyingLasserre {t : ℕ} {U : Type} {F : SimpleGraph U}
    (hF : UnderlyingSimple (InLasserre t) F) : UnderlyingSimple (InLasserrePlus t) F :=
  hF.elim .inl fun ⟨B, hB, hS, e⟩ ↦ .inr ⟨B, hB.toPlus, hS, e⟩

/-- Upper bound of `thm:main` / `sec:lt-ltplus`: for `t ≥ 1`, level-`3t` Sherali--Adams
feasibility implies level-`t` Lasserre feasibility with non-negativity constraints. -/
theorem sheraliAdamsEquiv_3t_implies_lasserrePlusEquiv {t : ℕ} (ht : 1 ≤ t)
    {V : Type u} {W : Type v} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hSA : SheraliAdamsEquiv (3 * t) G H) : LasserrePlusEquiv t G H := by
  rw [homIndist_lasserrePlus_equiv ht]
  rw [sheraliAdamsEquiv_iff_homIndistSimple_treewidth (by omega : 1 ≤ 3 * t)] at hSA
  exact fun {U} _ F hF ↦ hSA F (hasTreewidthLe_of_underlyingLasserrePlus ht hF)

/-- Upper bound of `thm:main`: for `t ≥ 1`, level-`3t` Sherali--Adams feasibility implies
level-`t` Lasserre feasibility. -/
theorem sheraliAdamsEquiv_3t_implies_lasserreEquiv {t : ℕ} (ht : 1 ≤ t)
    {V : Type u} {W : Type v} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hSA : SheraliAdamsEquiv (3 * t) G H) : LasserreEquiv t G H :=
  (sheraliAdamsEquiv_3t_implies_lasserrePlusEquiv ht hSA).toLasserre

/-- Implication in `fig:relationship` (`lem:tw2t` + `thm:sa`): for `t ≥ 1`, level-`t` Lasserre
feasibility with non-negativity constraints implies level-`2t` Sherali--Adams feasibility. -/
theorem lasserrePlusEquiv_implies_sheraliAdamsEquiv_2t {t : ℕ} (ht : 1 ≤ t)
    {V : Type u} {W : Type v} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hLp : LasserrePlusEquiv t G H) : SheraliAdamsEquiv (2 * t) G H := by
  rw [sheraliAdamsEquiv_iff_homIndistSimple_treewidth (by omega : 1 ≤ 2 * t)]
  rw [homIndist_lasserrePlus_equiv ht] at hLp
  exact fun {U} _ F hF ↦ hLp F (underlyingLasserrePlus_of_hasTreewidthLe ht hF)

/-- Implication in `fig:relationship`: level-`t` Lasserre feasibility with non-negativity
constraints implies level-`t` Lasserre feasibility without non-negativity constraints. -/
theorem lasserrePlusEquiv_implies_lasserreEquiv {t : ℕ}
    {V : Type u} {W : Type v} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hLp : LasserrePlusEquiv t G H) : LasserreEquiv t G H :=
  hLp.toLasserre

/-- Implication in `fig:relationship` (`lem:pw`): for `t ≥ 1`, level-`t` Lasserre feasibility
implies homomorphism indistinguishability over graphs of pathwidth at most `2 * t - 1`. -/
theorem lasserreEquiv_implies_homIndistSimple_pathwidth {t : ℕ} (ht : 1 ≤ t)
    {V : Type u} {W : Type v} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hL : LasserreEquiv t G H) :
    HomIndistSimple (fun F ↦ F.HasPathwidthLe (2 * t - 1)) G H := by
  rw [homIndist_lasserre_equiv ht] at hL
  exact fun {U} _ F hF ↦ hL F (underlyingLasserre_of_hasPathwidthLe ht hF)

/-- Lower implication of `thm:main` (direct restriction from `LasserreSol` to `SheraliAdamsSol`):
for `t ≥ 1`, level-`t` Lasserre feasibility implies level-`t` Sherali--Adams feasibility. -/
theorem lasserreEquiv_implies_sheraliAdamsEquiv {t : ℕ} (ht : 1 ≤ t)
    {V : Type u} {W : Type v} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hL : LasserreEquiv t G H) : SheraliAdamsEquiv t G H :=
  hL.toSheraliAdams ht

/-- Lower implication of `thm:main` via `lem:twt` and `thm:sa`: for `t ≥ 1`, level-`t` Lasserre
feasibility implies level-`t` Sherali--Adams feasibility through homomorphism indistinguishability
over graphs of treewidth at most `t - 1`. -/
theorem lasserreEquiv_implies_sheraliAdamsEquiv_via_homIndist {t : ℕ} (ht : 1 ≤ t)
    {V : Type u} {W : Type v} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hL : LasserreEquiv t G H) : SheraliAdamsEquiv t G H := by
  rw [sheraliAdamsEquiv_iff_homIndistSimple_treewidth ht]
  rw [homIndist_lasserre_equiv ht] at hL
  exact fun {U} _ F hF ↦ hL F (underlyingLasserre_of_hasTreewidthLe ht hF)

end MainTheorems

end Papers.arxiv_2302_10538
