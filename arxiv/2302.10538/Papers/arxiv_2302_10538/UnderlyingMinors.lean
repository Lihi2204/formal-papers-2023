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

public import PaperLib.Combinatorics.GraphMinor.ObstructionSet
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2302_10538.LasserreMinors

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.OfMap

/-!
# Minor Closure and Union Closure of Underlying Classes of $\mathcal{L}_t$ and $\mathcal{L}_t^+$

This module establishes Lemma `lem:minor-closed` of
`lasserre-arxiv.tex` (`arXiv:2302.10538`): for every $t \ge 1$, the
classes of unlabelled simple graphs underlying $\mathcal{L}_t$ and $\mathcal{L}_t^+$ are both
minor-closed (`SimpleGraph.IsMinorClosedPred`) and union-closed (`⊕g`).

## Main declarations

* `Papers.«arxiv-2302.10538».disjoint_sum_series_atomicJ`: $(F_1 \cdot J \cdot F_2)$ realizes
  the disjoint union `F₁.toSimpleGraph ⊕g F₂.toSimpleGraph`.
* `Papers.«arxiv-2302.10538».underlyingLasserre_of_isMinor`,
  `Papers.«arxiv-2302.10538».underlyingLasserrePlus_of_isMinor`,
  `Papers.«arxiv-2302.10538».isMinorClosedPred_underlyingLasserre`,
  `Papers.«arxiv-2302.10538».isMinorClosedPred_underlyingLasserrePlus`: minor-closedness of
  underlying simple graph classes.
* `Papers.«arxiv-2302.10538».underlyingLasserre_sum`,
  `Papers.«arxiv-2302.10538».underlyingLasserrePlus_sum`: union-closedness under disjoint graph
  sums.

## Source correspondence

Corresponds to Section 4.1 (`lem:minor-closed`) and Appendix `app:minors` (`lem:minor-closed`
proof) of `lasserre-arxiv.tex` (`arXiv:2302.10538`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_10538

open SimpleGraph
open BilabelledGraph (parallelSetoid seriesSetoid deleteUnlabelledSet)

private lemma joinFin_label_inl {t : ℕ} (B : BilabelledGraph t t) (i : Fin t) :
    labelAt B (joinFin t (.inl i)) = B.inLabel i :=
  concatTuple_inl B.inLabel B.outLabel i

private lemma joinFin_label_inr {t : ℕ} (B : BilabelledGraph t t) (j : Fin t) :
    labelAt B (joinFin t (.inr j)) = B.outLabel j :=
  concatTuple_inr B.inLabel B.outLabel j

section UnionClosure

private def sumGraphIso {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) :
    (G₁ ⊕g G₂) ≃g (H₁ ⊕g H₂) where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' := by rintro (a | a) (b | b) <;> simp [e₁.map_rel_iff, e₂.map_rel_iff]

/-- Series composition `(F₁ · J) · F₂` with the edgeless atomic graph `J = atomicJ t` has
simple graph isomorphic to the disjoint union `F₁.toSimpleGraph ⊕g F₂.toSimpleGraph`. -/
theorem disjoint_sum_series_atomicJ {t : ℕ} (F₁ F₂ : BilabelledGraph t t)
    (h₁ : F₁.IsSimple) (h₂ : F₂.IsSimple) :
    ((F₁.series (atomicJ t)).series F₂).IsSimple ∧
      Nonempty (((F₁.series (atomicJ t)).series F₂).toSimpleGraph ≃g
        (F₁.toSimpleGraph ⊕g F₂.toSimpleGraph)) := by
  let J := atomicJ t
  let FJ := F₁.series J
  let F := FJ.series F₂
  let toSumFJ : F₁.Vertex ⊕ J.Vertex → F₁.Vertex ⊕ F₂.Vertex
    | .inl x => .inl x
    | .inr k => match (joinFin t).symm k with
      | .inl i => .inl (F₁.outLabel i)
      | .inr j => .inr (F₂.inLabel j)
  have hFJ : ∀ a b, (seriesSetoid F₁ J).r a b → toSumFJ a = toSumFJ b :=
    series_lift_eq _ fun i ↦ by simp [toSumFJ, J]
  let toSumRaw : FJ.Vertex ⊕ F₂.Vertex → F₁.Vertex ⊕ F₂.Vertex
    | .inl q => Quotient.lift toSumFJ hFJ q
    | .inr y => .inr y
  have hF : ∀ a b, (seriesSetoid FJ F₂).r a b → toSumRaw a = toSumRaw b :=
    series_lift_eq _ fun j ↦ by
      change Quotient.lift toSumFJ hFJ (Quotient.mk (seriesSetoid F₁ J) (.inr (J.outLabel j))) =
        Sum.inr (F₂.inLabel j)
      rw [Quotient.lift_mk]; simp [toSumFJ, J]
  let eqv : F.Vertex ≃ F₁.Vertex ⊕ F₂.Vertex :=
    { toFun := Quotient.lift toSumRaw hF
      invFun := Sum.elim (fun x ↦ Quotient.mk (seriesSetoid FJ F₂)
          (.inl (Quotient.mk (seriesSetoid F₁ J) (.inl x))))
        (fun y ↦ Quotient.mk (seriesSetoid FJ F₂) (.inr y))
      left_inv := fun q ↦ by
        refine Quotient.inductionOn q fun a ↦ ?_
        rcases a with p | y
        · refine Quotient.inductionOn p fun b ↦ ?_
          rcases b with x | k
          · rfl
          · have hq_inr : Quotient.lift toSumRaw hF (Quotient.mk (seriesSetoid FJ F₂)
                (.inl (Quotient.mk (seriesSetoid F₁ J) (.inr k)))) = toSumFJ (.inr k) := rfl
            rcases hk : (joinFin t).symm k with i | j
            · have hk' : k = J.inLabel i := (Equiv.symm_apply_eq (joinFin t)).mp hk
              change Sum.elim _ _ (Quotient.lift toSumRaw hF
                (Quotient.mk (seriesSetoid FJ F₂) (.inl
                  (Quotient.mk (seriesSetoid F₁ J) (.inr k))))) = _
              rw [hq_inr]; dsimp only [toSumFJ]; rw [hk]; dsimp only
              exact congrArg (fun u ↦ Quotient.mk (seriesSetoid FJ F₂) (.inl u))
                ((sSound F₁ J i).trans
                  (congrArg (fun z : J.Vertex ↦ Quotient.mk (seriesSetoid F₁ J) (.inr z)) hk'.symm))
            · have hk' : k = J.outLabel j := (Equiv.symm_apply_eq (joinFin t)).mp hk
              change Sum.elim _ _ (Quotient.lift toSumRaw hF
                (Quotient.mk (seriesSetoid FJ F₂) (.inl
                  (Quotient.mk (seriesSetoid F₁ J) (.inr k))))) = _
              rw [hq_inr]; dsimp only [toSumFJ]; rw [hk]; dsimp only
              exact (sSound FJ F₂ j).symm.trans (congrArg (fun u ↦ Quotient.mk (seriesSetoid FJ F₂)
                (.inl (Quotient.mk (seriesSetoid F₁ J) (.inr u)))) hk'.symm)
        · rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  have hadj : ∀ a b : F.Vertex, F.graph.adj a b ↔ (F₁.toSimpleGraph ⊕g F₂.toSimpleGraph).Adj
      (eqv a) (eqv b) := fun a b ↦ by
    constructor
    · rintro ⟨p, q, hp, hq, ⟨u, v, rfl, rfl, h⟩ | ⟨u, v, rfl, rfl, h2⟩⟩
      · rcases h with ⟨_, _, rfl, rfl, ⟨u', v', rfl, rfl, h1⟩ | ⟨u', v', rfl, rfl, hJ⟩⟩
        · have he1 : eqv a = .inl u' := by rw [← hp]; rfl
          have he2 : eqv b = .inl v' := by rw [← hq]; rfl
          rw [he1, he2]; exact ⟨fun heq ↦ h₁ u' (heq ▸ h1), h1⟩
        · cases hJ
      · have he1 : eqv a = .inr u := by rw [← hp]; rfl
        have he2 : eqv b = .inr v := by rw [← hq]; rfl
        rw [he1, he2]; exact ⟨fun heq ↦ h₂ u (heq ▸ h2), h2⟩
    · rcases ha : eqv a with u | u <;> rcases hb : eqv b with v | v <;> simp only [sum_adj]
      · intro huv
        have ha' : a = eqv.symm (.inl u) := (Equiv.eq_symm_apply eqv).mpr ha
        have hb' : b = eqv.symm (.inl v) := (Equiv.eq_symm_apply eqv).mpr hb
        rw [ha', hb']
        exact ⟨.inl (Quotient.mk _ (.inl u)), .inl (Quotient.mk _ (.inl v)), rfl, rfl,
          .inl ⟨Quotient.mk (seriesSetoid F₁ J) (.inl u),
            Quotient.mk (seriesSetoid F₁ J) (.inl v), rfl, rfl,
            .inl u, .inl v, rfl, rfl, .inl ⟨u, v, rfl, rfl, huv.2⟩⟩⟩
      · exact False.elim
      · exact False.elim
      · intro huv
        have ha' : a = eqv.symm (.inr u) := (Equiv.eq_symm_apply eqv).mpr ha
        have hb' : b = eqv.symm (.inr v) := (Equiv.eq_symm_apply eqv).mpr hb
        rw [ha', hb']
        exact ⟨.inr u, .inr v, rfl, rfl, .inr ⟨u, v, rfl, rfl, huv.2⟩⟩
  refine ⟨fun a h ↦ ((hadj a a).mp h).ne rfl, ⟨⟨eqv, @fun a b ↦ ?_⟩⟩⟩
  exact ⟨fun h' ↦ ⟨fun heq ↦ h'.ne (congrArg eqv heq), (hadj a b).mpr h'⟩,
    fun ⟨_, h'⟩ ↦ (hadj a b).mp h'⟩

private def sumEmptyLeftIso {U₁ U₂ : Type*} (h₁ : IsEmpty U₁)
    (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) : (G₁ ⊕g G₂) ≃g G₂ where
  toFun x := x.elim (fun a ↦ (h₁.false a).elim) id
  invFun := .inr
  left_inv x := by
    rcases x with a | b
    · exact (h₁.false a).elim
    · rfl
  right_inv _ := rfl
  map_rel_iff' := @fun a b ↦ by
    rcases a with a | a
    · exact (h₁.false a).elim
    · rcases b with b | b
      · exact (h₁.false b).elim
      · exact SimpleGraph.sum_adj_inr.symm

private def sumEmptyRightIso {U₁ U₂ : Type*} (h₂ : IsEmpty U₂)
    (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) : (G₁ ⊕g G₂) ≃g G₁ where
  toFun x := x.elim id (fun b ↦ (h₂.false b).elim)
  invFun := .inl
  left_inv x := by
    rcases x with a | b
    · rfl
    · exact (h₂.false b).elim
  right_inv _ := rfl
  map_rel_iff' := @fun a b ↦ by
    rcases a with a | a
    · rcases b with b | b
      · exact SimpleGraph.sum_adj_inl.symm
      · exact (h₂.false b).elim
    · exact (h₂.false a).elim

private lemma underlying_sum_of_closed {t : ℕ} {C : BilabelledGraph t t → Prop}
    (hJ : C (atomicJ t)) (hSeries : ∀ {A B : BilabelledGraph t t}, C A → C B → C (A.series B))
    {U₁ U₂ : Type} {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    (h₁ : UnderlyingSimple C G₁) (h₂ : UnderlyingSimple C G₂) :
    UnderlyingSimple C (G₁ ⊕g G₂) := by
  by_cases he₁ : IsEmpty U₁
  · by_cases he₂ : IsEmpty U₂
    · exact .inl ⟨fun x ↦ x.elim he₁.false he₂.false⟩
    · exact h₂.of_iso (sumEmptyLeftIso he₁ G₁ G₂)
  · by_cases he₂ : IsEmpty U₂
    · exact h₁.of_iso (sumEmptyRightIso he₂ G₁ G₂)
    · rcases h₁ with hU₁ | ⟨B₁, hB₁, hS₁, ⟨e₁⟩⟩
      · exact absurd hU₁ he₁
      rcases h₂ with hU₂ | ⟨B₂, hB₂, hS₂, ⟨e₂⟩⟩
      · exact absurd hU₂ he₂
      obtain ⟨hS, ⟨eSum⟩⟩ := disjoint_sum_series_atomicJ B₁ B₂ hS₁ hS₂
      exact .inr ⟨(B₁.series (atomicJ t)).series B₂, hSeries (hSeries hB₁ hJ) hB₂, hS,
        ⟨(sumGraphIso e₁ e₂).trans eSum.symm⟩⟩

/-- Lemma `lem:minor-closed` (union closure for $\mathcal{L}_t$): the underlying simple graph
class of $\mathcal{L}_t$ is closed under disjoint graph sums. -/
theorem underlyingLasserre_sum {t : ℕ} {U₁ U₂ : Type}
    {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    (h₁ : UnderlyingSimple (InLasserre t) G₁) (h₂ : UnderlyingSimple (InLasserre t) G₂) :
    UnderlyingSimple (InLasserre t) (G₁ ⊕g G₂) :=
  underlying_sum_of_closed (.atomic (isAtomic_atomicJ t)) (fun hA hB ↦ .series hA hB) h₁ h₂

/-- Lemma `lem:minor-closed` (union closure for $\mathcal{L}_t^+$): the underlying simple graph
class of $\mathcal{L}_t^+$ is closed under disjoint graph sums. -/
theorem underlyingLasserrePlus_sum {t : ℕ} {U₁ U₂ : Type}
    {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    (h₁ : UnderlyingSimple (InLasserrePlus t) G₁)
    (h₂ : UnderlyingSimple (InLasserrePlus t) G₂) :
    UnderlyingSimple (InLasserrePlus t) (G₁ ⊕g G₂) :=
  underlying_sum_of_closed (.atomic (isAtomic_atomicJ t)) (fun hA hB ↦ .series hA hB) h₁ h₂

end UnionClosure

section IsolatedRemoval

private lemma parallel_atomicI_isolated_step {t : ℕ} (B : BilabelledGraph t t) (hB : B.IsSimple)
    (S : Set B.Vertex) (hIso : ∀ v ∉ S, ∀ w, ¬ B.graph.adj v w)
    (hLab : ∀ v ∉ S, v ∈ Set.range B.inLabel ∪ Set.range B.outLabel)
    (idx₀ : Fin (2 * t)) (hIdx₀ : labelAt B idx₀ ∈ S) (v₀ : B.Vertex) (hv₀ : v₀ ∉ S) :
    let idx₁ := (mem_label_iff_exists_labelAt B v₀ |>.mp (hLab v₀ hv₀)).choose
    let B' := (atomicI t idx₁ idx₀).parallel B
    let π : B.Vertex → B'.Vertex := fun x ↦ Quotient.mk (parallelSetoid _ B) (.inr x)
    let S' : Set B'.Vertex := π '' S
    B'.IsSimple ∧
      Nonempty (B'.toSimpleGraph.induce S' ≃g B.toSimpleGraph.induce S) ∧
      (∀ w ∉ S', ∀ y, ¬ B'.graph.adj w y) ∧
      (∀ w ∉ S', w ∈ Set.range B'.inLabel ∪ Set.range B'.outLabel) ∧
      labelAt B' idx₀ ∈ S' ∧ S'ᶜ.ncard < Sᶜ.ncard := by
  classical
  intro idx₁ B' π S'
  have hv₀_eq : labelAt B idx₁ = v₀ :=
    (mem_label_iff_exists_labelAt B v₀ |>.mp (hLab v₀ hv₀)).choose_spec
  let u₀ := labelAt B idx₀
  have hne_vu : v₀ ≠ u₀ := fun h ↦ hv₀ (h ▸ hIdx₀)
  obtain ⟨eqv, hπ_eq, heqv, hπ_in, hπ_out⟩ := parallel_atomicI_glue_data B idx₁ idx₀
  have hπ_inj_of_ne {x y : B.Vertex} (hx : x ≠ v₀) (hy : y ≠ v₀) (hxy : π x = π y) : x = y :=
    contract_proj_inj_of_ne eqv heqv (hv₀_eq.symm ▸ hx) (hv₀_eq.symm ▸ hy) hxy
  have hmem_S' {x : B.Vertex} (hx : x ≠ v₀) : π x ∈ S' ↔ x ∈ S :=
    ⟨fun ⟨y, hyS, hy⟩ ↦ (hπ_inj_of_ne (fun h ↦ hv₀ (h ▸ hyS)) hx hy) ▸ hyS,
     fun hxS ↦ ⟨x, hxS, rfl⟩⟩
  have hex_rep : ∀ w : B'.Vertex, ∃ x : B.Vertex, x ≠ v₀ ∧ π x = w := fun w ↦ by
    obtain ⟨x, hx, hxw⟩ := contract_proj_surj_ne
      (show u₀ ≠ labelAt B idx₁ from fun h ↦ hne_vu (hv₀_eq.symm.trans h.symm))
      hπ_eq eqv heqv w
    exact ⟨x, fun h ↦ hx (h.trans hv₀_eq.symm), hxw⟩
  have hB'_adj {a b : B.Vertex} (ha : a ≠ v₀) (hb : b ≠ v₀) :
      B'.graph.adj (π a) (π b) ↔ B.graph.adj a b :=
    contract_proj_adj_iff_of_ne (R := B.graph.adj) (R' := B'.graph.adj) eqv heqv
      (fun y hy ↦ hIso _ (hv₀_eq.symm ▸ hv₀) y hy) (fun h ↦ B.graph.symm h)
      (parallel_atomicI_adj_rep B idx₁ idx₀) (hv₀_eq.symm ▸ ha) (hv₀_eq.symm ▸ hb)
  have hB'_simp : B'.IsSimple := by
    intro w hw; obtain ⟨x, hx, rfl⟩ := hex_rep w
    exact hB x ((hB'_adj hx hx).mp hw)
  let bij : {w : B'.Vertex // w ∈ S'} ≃ {x : B.Vertex // x ∈ S} :=
    { toFun := fun w ↦ ⟨w.2.choose, w.2.choose_spec.1⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨π x, x, hx, rfl⟩
      left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext hw.choose_spec.2
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (hπ_inj_of_ne
        (fun h ↦ hv₀ (h ▸ (⟨x, hx, rfl⟩ : π x ∈ S').choose_spec.1))
        (fun h ↦ hv₀ (h ▸ hx)) (⟨x, hx, rfl⟩ : π x ∈ S').choose_spec.2) }
  have hIsoS : B'.toSimpleGraph.induce S' ≃g B.toSimpleGraph.induce S :=
    ⟨bij, @fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      have ha' := ha.choose_spec; have hb' := hb.choose_spec
      have hneA : ha.choose ≠ v₀ := fun h ↦ hv₀ (h ▸ ha'.1)
      have hneB : hb.choose ≠ v₀ := fun h ↦ hv₀ (h ▸ hb'.1)
      change (B.toSimpleGraph.induce S).Adj ⟨ha.choose, ha'.1⟩ ⟨hb.choose, hb'.1⟩ ↔
        (B'.toSimpleGraph.induce S').Adj ⟨a, ha⟩ ⟨b, hb⟩
      simp only [SimpleGraph.induce_adj, BilabelledGraph.toSimpleGraph_adj]
      have hB'_adj' : B'.graph.adj a b ↔ B.graph.adj ha.choose hb.choose :=
        (iff_of_eq (congrArg₂ B'.graph.adj ha'.2 hb'.2)).symm.trans (hB'_adj hneA hneB)
      rw [hB'_adj']
      constructor
      · rintro ⟨hne, hadj⟩
        refine ⟨fun h ↦ hne (hπ_inj_of_ne hneA hneB
          (ha'.2.trans (h.trans hb'.2.symm))), hadj⟩
      · rintro ⟨hne, hadj⟩
        refine ⟨fun h ↦ hne (ha'.2.symm.trans ((congrArg π h).trans hb'.2)), hadj⟩⟩
  have hIso' : ∀ w ∉ S', ∀ y, ¬ B'.graph.adj w y := by
    intro w hw y hy
    obtain ⟨x, hx, rfl⟩ := hex_rep w
    obtain ⟨z, hz, rfl⟩ := hex_rep y
    exact hIso x (fun hxS ↦ hw ((hmem_S' hx).mpr hxS)) z ((hB'_adj hx hz).mp hy)
  have hLab' : ∀ w ∉ S', w ∈ Set.range B'.inLabel ∪ Set.range B'.outLabel := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := hex_rep w
    have hxS : x ∉ S := fun hxS ↦ hw ((hmem_S' hx).mpr hxS)
    exact (hLab x hxS).imp (fun ⟨i, hi⟩ ↦ ⟨i, (hπ_in i).trans (congrArg π hi)⟩)
      (fun ⟨j, hj⟩ ↦ ⟨j, (hπ_out j).trans (congrArg π hj)⟩)
  have hIdx₀' : labelAt B' idx₀ ∈ S' := by
    refine ⟨labelAt B idx₀, hIdx₀, ?_⟩
    rcases h : (joinFin t).symm idx₀ with i | j
    · have hi : idx₀ = joinFin t (.inl i) := (Equiv.symm_apply_eq (joinFin t)).mp h
      rw [hi]; simp only [joinFin_label_inl]; rw [hπ_in i]
    · have hj : idx₀ = joinFin t (.inr j) := (Equiv.symm_apply_eq (joinFin t)).mp h
      rw [hj]; simp only [joinFin_label_inr]; rw [hπ_out j]
  have hfinSc : (Sᶜ : Set B.Vertex).Finite := Set.toFinite _
  have hcard : S'ᶜ.ncard < Sᶜ.ncard := by
    have hle1 : S'ᶜ.ncard ≤ (Sᶜ \ {v₀}).ncard := by
      have _ := Fintype.ofFinite B'.Vertex; have _ := Fintype.ofFinite B.Vertex
      rw [Set.ncard_eq_toFinset_card, Set.ncard_eq_toFinset_card]
      exact Finset.card_le_card_of_injOn
        (fun w ↦ if h : w ∈ S'ᶜ then (hex_rep w).choose else v₀)
        (fun w hw ↦ by
          simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hw ⊢
          simp only [hw, ↓reduceDIte]
          exact ⟨fun hxS ↦ hw ⟨_, hxS, (hex_rep w).choose_spec.2⟩, (hex_rep w).choose_spec.1⟩)
        (fun a ha b hb h ↦ by
          simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at ha hb
          simp only [ha, hb, ↓reduceDIte] at h
          exact (hex_rep a).choose_spec.2.symm.trans
            ((congrArg π h).trans (hex_rep b).choose_spec.2))
    have hlt2 : (Sᶜ \ {v₀}).ncard < Sᶜ.ncard :=
      Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun hsub ↦ (hsub hv₀).2 rfl⟩ hfinSc
    exact hle1.trans_lt hlt2
  exact ⟨hB'_simp, ⟨hIsoS⟩, hIso', hLab', hIdx₀', hcard⟩

private lemma exists_mem_iso_induce_of_label_in_set {t : ℕ}
    {C : BilabelledGraph t t → Prop}
    (hAtomicI : ∀ (i j : Fin (2 * t)) {F : BilabelledGraph t t},
      C F → C ((atomicI t i j).parallel F)) :
    ∀ (n : ℕ) (B : BilabelledGraph t t), C B → B.IsSimple → ∀ (S : Set B.Vertex),
      (∀ v ∉ S, ∀ w, ¬ B.graph.adj v w) →
      (∀ v ∉ S, v ∈ Set.range B.inLabel ∪ Set.range B.outLabel) →
      (∃ idx₀ : Fin (2 * t), labelAt B idx₀ ∈ S) →
      Sᶜ.ncard = n → ∃ K : BilabelledGraph t t, C K ∧ K.IsSimple ∧
        Nonempty (K.toSimpleGraph ≃g B.toSimpleGraph.induce S) := by
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
    intro B hB hBsimp S hIso hLab ⟨idx₀, hIdx₀⟩ hn
    rcases (Sᶜ : Set B.Vertex).eq_empty_or_nonempty with hemp | ⟨v₀, hv₀⟩
    · have huniv : S = Set.univ := Set.ext fun x ↦
        ⟨fun _ ↦ trivial, fun _ ↦ by_contra fun h ↦ Set.eq_empty_iff_forall_notMem.mp hemp x h⟩
      refine ⟨B, hB, hBsimp, ⟨⟨⟨fun x ↦ ⟨x, huniv ▸ Set.mem_univ x⟩, Subtype.val,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, @fun _ _ ↦ Iff.rfl⟩⟩⟩
    · have hst := parallel_atomicI_isolated_step B hBsimp S hIso hLab idx₀ hIdx₀ v₀ hv₀
      obtain ⟨hS', ⟨eS⟩, hIso', hLab', hIdx₀', hlt⟩ := hst
      let idx₁ := (mem_label_iff_exists_labelAt B v₀ |>.mp (hLab v₀ hv₀)).choose
      let B' := (atomicI t idx₁ idx₀).parallel B
      obtain ⟨K, hKC, hKs, ⟨eK⟩⟩ := ih _ (hn ▸ hlt) B' (hAtomicI _ _ hB) hS' _ hIso' hLab'
        ⟨idx₀, hIdx₀'⟩ rfl
      exact ⟨K, hKC, hKs, ⟨eK.trans eS⟩⟩

private lemma exists_mem_iso_induce_of_isolated_and_label {t : ℕ}
    {C : BilabelledGraph t t → Prop}
    (hMinor : ∀ {K F : BilabelledGraph t t}, K.IsMinor F → C F → C K)
    (hAtomicI : ∀ (i j : Fin (2 * t)) {F : BilabelledGraph t t},
      C F → C ((atomicI t i j).parallel F))
    {F : BilabelledGraph t t} (hF : C F) (S : Set F.Vertex)
    (hLabS : ∃ idx₀ : Fin (2 * t), labelAt F idx₀ ∈ S) :
    ∃ K : BilabelledGraph t t, C K ∧ K.IsSimple ∧
      Nonempty (K.toSimpleGraph ≃g F.toSimpleGraph.induce S) := by
  let keepEdge : Sym2 F.Vertex → Prop := fun p ↦
    ∃ a b : F.Vertex, s(a, b) = p ∧ a ∈ S ∧ b ∈ S ∧ a ≠ b
  let F₁ := F.deleteEdges keepEdge
  have hF₁ : C F₁ := hMinor (BilabelledGraph.IsMinor.deleteEdges F keepEdge) hF
  have hF₁simp : F₁.IsSimple := fun x hx ↦ by
    obtain ⟨_, a, b, hab, _, _, hne⟩ := hx
    rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hne (h1.trans h2.symm)
  let T : Set F₁.Vertex := {v | v ∉ S ∧ v ∉ Set.range F₁.inLabel ∧ v ∉ Set.range F₁.outLabel}
  let F₂ := F₁.deleteUnlabelledSet T (fun _ hv ↦ hv.2)
  have hF₂ : C F₂ := hMinor (BilabelledGraph.IsMinor.deleteUnlabelledSet F₁ T _) hF₁
  have hF₂simp : F₂.IsSimple := fun x hx ↦ hF₁simp x.1 hx
  let S₂ : Set F₂.Vertex := {x | x.1 ∈ S}
  have hIso₂ : ∀ v ∉ S₂, ∀ w, ¬ F₂.graph.adj v w := fun v hv w hw ↦ by
    obtain ⟨_, a, b, hab, haS, hbS, _⟩ := hw
    rcases Sym2.eq_iff.mp hab with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> exact hv ‹_›
  have hLab₂ : ∀ v ∉ S₂, v ∈ Set.range F₂.inLabel ∪ Set.range F₂.outLabel := by
    intro v hv; by_contra hnot
    exact v.2 ⟨hv, fun ⟨i, hi⟩ ↦ hnot (.inl ⟨i, Subtype.ext hi⟩),
      fun ⟨j, hj⟩ ↦ hnot (.inr ⟨j, Subtype.ext hj⟩)⟩
  obtain ⟨idx₀, hidx₀⟩ := hLabS
  have hidx₀₂ : labelAt F₂ idx₀ ∈ S₂ := by
    rcases h : (joinFin t).symm idx₀ with i | j
    · have hi : idx₀ = joinFin t (.inl i) := (Equiv.symm_apply_eq (joinFin t)).mp h
      rw [hi] at hidx₀ ⊢; simp only [joinFin_label_inl] at hidx₀ ⊢; exact hidx₀
    · have hj : idx₀ = joinFin t (.inr j) := (Equiv.symm_apply_eq (joinFin t)).mp h
      rw [hj] at hidx₀ ⊢; simp only [joinFin_label_inr] at hidx₀ ⊢; exact hidx₀
  obtain ⟨K, hKC, hKs, ⟨eK⟩⟩ := exists_mem_iso_induce_of_label_in_set hAtomicI _ F₂
    hF₂ hF₂simp S₂ hIso₂ hLab₂ ⟨idx₀, hidx₀₂⟩ rfl
  have e₂ : F₂.toSimpleGraph.induce S₂ ≃g F.toSimpleGraph.induce S :=
    ⟨⟨fun ⟨⟨v, _⟩, hv⟩ ↦ ⟨v, hv⟩, fun ⟨v, hv⟩ ↦ ⟨⟨v, fun hT ↦ hT.1 hv⟩, hv⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩,
     @fun ⟨⟨a, _⟩, ha⟩ ⟨⟨b, _⟩, hb⟩ ↦ by
       change (F.toSimpleGraph.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ ↔
         (F₂.toSimpleGraph.induce S₂).Adj ⟨⟨a, fun hT ↦ hT.1 ha⟩, ha⟩
           ⟨⟨b, fun hT ↦ hT.1 hb⟩, hb⟩
       simp only [SimpleGraph.induce_adj]
       constructor
       · rintro ⟨hne, hadj⟩
         exact ⟨fun h ↦ hne (congrArg Subtype.val h), hadj, a, b, rfl, ha, hb, hne⟩
       · rintro ⟨hne, hadj, _⟩
         exact ⟨fun h ↦ hne (Subtype.ext h), hadj⟩⟩
  exact ⟨K, hKC, hKs, ⟨eK.trans e₂⟩⟩

private def starGlueIn (t : ℕ) (i₀ : Fin t) : BilabelledGraph t t where
  Vertex := Fin t
  finite := inferInstance
  graph := LoopGraph.bot _
  inLabel _ := i₀
  outLabel j := j

private lemma isAtomic_starGlueIn (t : ℕ) (i₀ : Fin t) : IsAtomic (starGlueIn t i₀) :=
  fun j ↦ .inr ⟨j, rfl⟩

private def starGlueOut (t : ℕ) (i₀ : Fin t) : BilabelledGraph t t where
  Vertex := Fin t
  finite := inferInstance
  graph := LoopGraph.bot _
  inLabel i := i
  outLabel _ := i₀

private lemma isAtomic_starGlueOut (t : ℕ) (i₀ : Fin t) : IsAtomic (starGlueOut t i₀) :=
  fun i ↦ .inl ⟨i, rfl⟩

private lemma series_induce_of_middle_mem {t : ℕ}
    {C : BilabelledGraph t t → Prop}
    (hMinor : ∀ {K F : BilabelledGraph t t}, K.IsMinor F → C F → C K)
    (hParAt : ∀ {A F : BilabelledGraph t t}, IsAtomic A → C F → C (A.parallel F))
    (hSeries : ∀ {A B : BilabelledGraph t t}, C A → C B → C (A.series B))
    {F₁ F₂ : BilabelledGraph t t} (h₁ : C F₁) (h₂ : C F₂)
    (S : Set (F₁.series F₂).Vertex)
    (hNoLab : ∀ idx : Fin (2 * t), labelAt (F₁.series F₂) idx ∉ S)
    (i₀ : Fin t) (hi₀ : Quotient.mk (seriesSetoid F₁ F₂) (.inl (F₁.outLabel i₀)) ∈ S) :
    ∃ K : BilabelledGraph t t, C K ∧ K.IsSimple ∧
      Nonempty (K.toSimpleGraph ≃g (F₁.series F₂).toSimpleGraph.induce S) := by
  classical
  let q₁ : F₁.Vertex → (F₁.series F₂).Vertex := fun x ↦ Quotient.mk (seriesSetoid F₁ F₂) (.inl x)
  let q₂ : F₂.Vertex → (F₁.series F₂).Vertex := fun y ↦ Quotient.mk (seriesSetoid F₁ F₂) (.inr y)
  let P₁ : Sym2 F₁.Vertex → Prop := fun p ↦
    ∃ a b, s(a, b) = p ∧ q₁ a ∈ S ∧ q₁ b ∈ S ∧ q₁ a ≠ q₁ b
  let P₂ : Sym2 F₂.Vertex → Prop := fun p ↦
    ∃ a b, s(a, b) = p ∧ q₂ a ∈ S ∧ q₂ b ∈ S ∧ q₂ a ≠ q₂ b
  let F₁' := F₁.deleteEdges P₁; let F₂' := F₂.deleteEdges P₂
  have hF₁' : C F₁' := hMinor (BilabelledGraph.IsMinor.deleteEdges F₁ P₁) h₁
  have hF₂' : C F₂' := hMinor (BilabelledGraph.IsMinor.deleteEdges F₂ P₂) h₂
  let A₁ := starGlueIn t i₀; let A₂ := starGlueOut t i₀
  let M₁ := A₁.parallel F₁'; let M₂ := A₂.parallel F₂'; let M := M₁.series M₂
  have hM : C M :=
    hSeries (hParAt (isAtomic_starGlueIn t i₀) hF₁') (hParAt (isAtomic_starGlueOut t i₀) hF₂')
  let g₀ := q₁ (F₁.outLabel i₀)
  let collapse : (F₁.series F₂).Vertex → (F₁.series F₂).Vertex := fun z ↦ if z ∈ S then z else g₀
  have hcol_self (z : (F₁.series F₂).Vertex) (hz : z ∈ S) : collapse z = z := by
    dsimp only [collapse]; split_ifs; rfl
  have hcol_else (z : (F₁.series F₂).Vertex) (hz : z ∉ S) : collapse z = g₀ := by
    dsimp only [collapse]; split_ifs; rfl
  let ev₁ : A₁.Vertex ⊕ F₁'.Vertex → (F₁.series F₂).Vertex
    | .inl j => if j = i₀ then g₀ else collapse (q₁ (F₁.outLabel j))
    | .inr x => collapse (q₁ x)
  have hev₁ : ∀ a b, (parallelSetoid A₁ F₁').r a b → ev₁ a = ev₁ b :=
    parallel_lift_eq _ (fun i ↦ by
      have hi := hNoLab (joinFin t (.inl i))
      simp only [joinFin_label_inl] at hi
      dsimp only [ev₁, A₁, starGlueIn, F₁']
      simp only [↓reduceIte]; exact (hcol_else _ hi).symm)
      (fun j ↦ by
        by_cases hj : j = i₀
        · subst hj
          dsimp only [ev₁, A₁, starGlueIn, F₁']
          simp only [↓reduceIte]; exact (hcol_self _ hi₀).symm
        · dsimp only [ev₁, A₁, starGlueIn, F₁']
          simp only [hj, ↓reduceIte]; rfl)
  let ev₂ : A₂.Vertex ⊕ F₂'.Vertex → (F₁.series F₂).Vertex
    | .inl i => if i = i₀ then g₀ else collapse (q₂ (F₂.inLabel i))
    | .inr y => collapse (q₂ y)
  have hev₂ : ∀ a b, (parallelSetoid A₂ F₂').r a b → ev₂ a = ev₂ b :=
    parallel_lift_eq _ (fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        have hg₀2 : q₂ (F₂.inLabel i) = g₀ := (sSound F₁ F₂ i).symm
        dsimp only [ev₂, A₂, starGlueOut, F₂']
        simp only [↓reduceIte]
        rw [show q₂ (F₂'.inLabel i) = q₂ (F₂.inLabel i) from rfl, hg₀2]
        exact (hcol_self _ hi₀).symm
      · dsimp only [ev₂, A₂, starGlueOut, F₂']
        simp only [hi, ↓reduceIte]; rfl)
      (fun j ↦ by
        have hj := hNoLab (joinFin t (.inr j))
        simp only [joinFin_label_inr] at hj
        dsimp only [ev₂, A₂, starGlueOut, F₂']
        simp only [↓reduceIte]; exact (hcol_else _ hj).symm)
  let evM : M₁.Vertex ⊕ M₂.Vertex → (F₁.series F₂).Vertex
    | .inl z => Quotient.lift ev₁ hev₁ z
    | .inr w => Quotient.lift ev₂ hev₂ w
  have hevM : ∀ a b, (seriesSetoid M₁ M₂).r a b → evM a = evM b :=
    series_lift_eq _ fun i ↦ by
      change Quotient.lift ev₁ hev₁ (Quotient.mk (parallelSetoid A₁ F₁') (.inl (A₁.outLabel i))) =
        Quotient.lift ev₂ hev₂ (Quotient.mk (parallelSetoid A₂ F₂') (.inl (A₂.inLabel i)))
      rw [Quotient.lift_mk, Quotient.lift_mk]
      by_cases hi : i = i₀
      · subst hi
        simp only [ev₁, ev₂, A₁, A₂, starGlueIn, starGlueOut, ↓reduceIte]
      · simp only [ev₁, ev₂, A₁, A₂, starGlueIn, starGlueOut, hi, ↓reduceIte]
        exact congrArg collapse (sSound F₁ F₂ i)
  let κ : M.Vertex → (F₁.series F₂).Vertex := Quotient.lift evM hevM
  let φRaw : F₁.Vertex ⊕ F₂.Vertex → M.Vertex
    | .inl x =>
      Quotient.mk (seriesSetoid M₁ M₂) (.inl (Quotient.mk (parallelSetoid A₁ F₁') (.inr x)))
    | .inr y =>
      Quotient.mk (seriesSetoid M₁ M₂) (.inr (Quotient.mk (parallelSetoid A₂ F₂') (.inr y)))
  have hφ : ∀ a b, (seriesSetoid F₁ F₂).r a b → φRaw a = φRaw b :=
    series_lift_eq _ fun i ↦ by
      change Quotient.mk (seriesSetoid M₁ M₂) (.inl (Quotient.mk _ (.inr (F₁'.outLabel i)))) =
        Quotient.mk (seriesSetoid M₁ M₂) (.inr (Quotient.mk _ (.inr (F₂'.inLabel i))))
      exact (congrArg (fun z ↦ Quotient.mk (seriesSetoid M₁ M₂) (.inl z))
        (pSoundOut A₁ F₁' i).symm).trans ((sSound M₁ M₂ i).trans
          (congrArg (fun z ↦ Quotient.mk (seriesSetoid M₁ M₂) (.inr z)) (pSoundIn A₂ F₂' i)))
  let φ : (F₁.series F₂).Vertex → M.Vertex := Quotient.lift φRaw hφ
  have hκφ (z : (F₁.series F₂).Vertex) : κ (φ z) = collapse z := by
    refine Quotient.inductionOn z fun a ↦ ?_; cases a <;> rfl
  have hcol_mem (z : (F₁.series F₂).Vertex) : collapse z ∈ S := by
    by_cases h : z ∈ S
    · rw [hcol_self z h]; exact h
    · rw [hcol_else z h]; exact hi₀
  have hκ_range (w : M.Vertex) : κ w ∈ S := by
    refine Quotient.inductionOn w fun a ↦ ?_
    rcases a with z | z
    · refine Quotient.inductionOn z fun b ↦ ?_
      rcases b with j | x
      · change Quotient.lift ev₁ hev₁ (Quotient.mk (parallelSetoid A₁ F₁') (.inl j)) ∈ S
        rw [Quotient.lift_mk]; dsimp only [ev₁]
        split_ifs
        · exact hi₀
        · exact hcol_mem _
      · exact hcol_mem (q₁ x)
    · refine Quotient.inductionOn z fun b ↦ ?_
      rcases b with i | y
      · change Quotient.lift ev₂ hev₂ (Quotient.mk (parallelSetoid A₂ F₂') (.inl i)) ∈ S
        rw [Quotient.lift_mk]; dsimp only [ev₂]
        split_ifs
        · exact hi₀
        · exact hcol_mem _
      · exact hcol_mem (q₂ y)
  let S_M : Set M.Vertex := φ '' S
  have hMin_eq (i : Fin t) : M.inLabel i = φ g₀ := by
    have h1 : φ g₀ = Quotient.mk (seriesSetoid M₁ M₂) (.inl (M₁.outLabel i₀)) :=
      congrArg (fun z ↦ Quotient.mk (seriesSetoid M₁ M₂) (.inl z)) (pSoundOut A₁ F₁' i₀).symm
    change Quotient.mk (seriesSetoid M₁ M₂)
      (.inl (Quotient.mk (parallelSetoid A₁ F₁') (.inl i₀))) = φ g₀
    exact h1.symm
  have hMout_eq (j : Fin t) : M.outLabel j = φ g₀ := by
    have h0 : g₀ = q₂ (F₂.inLabel i₀) := sSound F₁ F₂ i₀
    have h1 : φ (q₂ (F₂.inLabel i₀)) =
        Quotient.mk (seriesSetoid M₁ M₂) (.inr (M₂.inLabel i₀)) :=
      congrArg (fun z ↦ Quotient.mk (seriesSetoid M₁ M₂) (.inr z)) (pSoundIn A₂ F₂' i₀).symm
    change Quotient.mk (seriesSetoid M₁ M₂)
      (.inr (Quotient.mk (parallelSetoid A₂ F₂') (.inl i₀))) = φ g₀
    exact h1.symm.trans (congrArg φ h0.symm)
  have hM_adj_S : ∀ a b : M.Vertex, M.graph.adj a b → a ∈ S_M ∧ b ∈ S_M ∧ κ a ≠ κ b := by
    rintro a b ⟨p, q, hp, hq, hbr⟩
    rcases hbr with ⟨_, _, rfl, rfl, h1⟩ | ⟨_, _, rfl, rfl, h2⟩
    · rcases h1 with ⟨_, _, rfl, rfl, ⟨_, _, rfl, rfl, hA⟩ | ⟨x, y, rfl, rfl, _, Pxy⟩⟩
      · cases hA
      · obtain ⟨a', b', hab, haS, hbS, hne⟩ := Pxy
        have hxy : q₁ (x : F₁.Vertex) ∈ S ∧ q₁ (y : F₁.Vertex) ∈ S ∧
            q₁ (x : F₁.Vertex) ≠ q₁ (y : F₁.Vertex) := by
          rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1 ▸ haS, h2 ▸ hbS, h1 ▸ h2 ▸ hne⟩
          · exact ⟨h2 ▸ hbS, h1 ▸ haS, h1 ▸ h2 ▸ hne.symm⟩
        refine ⟨⟨q₁ x, hxy.1, hp⟩, ⟨q₁ y, hxy.2.1, hq⟩, ?_⟩
        rw [← hp, ← hq]; change κ (φ (q₁ (x : F₁.Vertex))) ≠ κ (φ (q₁ (y : F₁.Vertex)))
        rw [hκφ, hκφ, hcol_self _ hxy.1, hcol_self _ hxy.2.1]; exact hxy.2.2
    · rcases h2 with ⟨_, _, rfl, rfl, ⟨_, _, rfl, rfl, hA⟩ | ⟨x, y, rfl, rfl, _, Pxy⟩⟩
      · cases hA
      · obtain ⟨a', b', hab, haS, hbS, hne⟩ := Pxy
        have hxy : q₂ (x : F₂.Vertex) ∈ S ∧ q₂ (y : F₂.Vertex) ∈ S ∧
            q₂ (x : F₂.Vertex) ≠ q₂ (y : F₂.Vertex) := by
          rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1 ▸ haS, h2 ▸ hbS, h1 ▸ h2 ▸ hne⟩
          · exact ⟨h2 ▸ hbS, h1 ▸ haS, h1 ▸ h2 ▸ hne.symm⟩
        refine ⟨⟨q₂ x, hxy.1, hp⟩, ⟨q₂ y, hxy.2.1, hq⟩, ?_⟩
        rw [← hp, ← hq]; change κ (φ (q₂ (x : F₂.Vertex))) ≠ κ (φ (q₂ (y : F₂.Vertex)))
        rw [hκφ, hκφ, hcol_self _ hxy.1, hcol_self _ hxy.2.1]; exact hxy.2.2
  let T : Set M.Vertex := S_Mᶜ
  have hT : ∀ w ∈ T, w ∉ Set.range M.inLabel ∧ w ∉ Set.range M.outLabel := fun w hw ↦
    ⟨fun ⟨i, hi⟩ ↦ hw ⟨g₀, hi₀, (hMin_eq i).symm.trans hi⟩,
     fun ⟨j, hj⟩ ↦ hw ⟨g₀, hi₀, (hMout_eq j).symm.trans hj⟩⟩
  let K := M.deleteUnlabelledSet T hT
  have hK : C K := hMinor (BilabelledGraph.IsMinor.deleteUnlabelledSet M T hT) hM
  have hKs : K.IsSimple := fun ⟨a, _⟩ ha ↦ (hM_adj_S a a ha).2.2 rfl
  let bij : K.Vertex ≃ S :=
    { toFun := fun ⟨w, _⟩ ↦ ⟨κ w, hκ_range w⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨φ z, fun h ↦ h ⟨z, hz, rfl⟩⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        obtain ⟨z, hzS, rfl⟩ : w ∈ S_M := by_contra fun hn ↦ hw hn
        apply Subtype.ext; change φ (κ (φ z)) = φ z
        rw [hκφ, hcol_self z hzS]
      right_inv := fun ⟨z, hz⟩ ↦ by
        apply Subtype.ext; change κ (φ z) = z
        rw [hκφ, hcol_self z hz] }
  refine ⟨K, hK, hKs, ⟨bij, @fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩⟩
  obtain ⟨za, hzaS, rfl⟩ : a ∈ S_M := by_contra fun hn ↦ ha hn
  obtain ⟨zb, hzbS, rfl⟩ : b ∈ S_M := by_contra fun hn ↦ hb hn
  have hka : κ (φ za) = za := by rw [hκφ, hcol_self za hzaS]
  have hkb : κ (φ zb) = zb := by rw [hκφ, hcol_self zb hzbS]
  change (F₁.series F₂).toSimpleGraph.Adj (κ (φ za)) (κ (φ zb)) ↔ K.toSimpleGraph.Adj _ _
  rw [hka, hkb]
  constructor
  · rintro ⟨hne, p, q, hp, hq, ⟨u, v, rfl, rfl, h1⟩ | ⟨u, v, rfl, rfl, h2⟩⟩
    · have hne' : φ za ≠ φ zb := fun h ↦ hne (hka.symm.trans ((congrArg κ h).trans hkb))
      refine ⟨fun h ↦ hne' (congrArg Subtype.val h), ?_⟩
      change M.graph.adj (φ za) (φ zb)
      rw [← hp, ← hq]
      have hp' : q₁ u = za := hp; have hq' : q₁ v = zb := hq
      exact ⟨.inl (Quotient.mk _ (.inr u)), .inl (Quotient.mk _ (.inr v)), rfl, rfl,
        .inl ⟨Quotient.mk _ (.inr u), Quotient.mk _ (.inr v), rfl, rfl,
          .inr u, .inr v, rfl, rfl,
          .inr ⟨u, v, rfl, rfl, h1, u, v, rfl,
            hp' ▸ hzaS, hq' ▸ hzbS, hp' ▸ hq' ▸ hne⟩⟩⟩
    · have hne' : φ za ≠ φ zb := fun h ↦ hne (hka.symm.trans ((congrArg κ h).trans hkb))
      refine ⟨fun h ↦ hne' (congrArg Subtype.val h), ?_⟩
      change M.graph.adj (φ za) (φ zb)
      rw [← hp, ← hq]
      have hp' : q₂ u = za := hp; have hq' : q₂ v = zb := hq
      exact ⟨.inr (Quotient.mk _ (.inr u)), .inr (Quotient.mk _ (.inr v)), rfl, rfl,
        .inr ⟨Quotient.mk _ (.inr u), Quotient.mk _ (.inr v), rfl, rfl,
          .inr u, .inr v, rfl, rfl,
          .inr ⟨u, v, rfl, rfl, h2, u, v, rfl,
            hp' ▸ hzaS, hq' ▸ hzbS, hp' ▸ hq' ▸ hne⟩⟩⟩
  · rintro ⟨_, p, q, hp, hq, hbr⟩
    have hne' := (hM_adj_S (φ za) (φ zb) ⟨p, q, hp, hq, hbr⟩).2.2
    rw [hka, hkb] at hne'
    refine ⟨hne', ?_⟩
    rcases hbr with ⟨_, _, rfl, rfl, h1⟩ | ⟨_, _, rfl, rfl, h2⟩
    · rcases h1 with ⟨_, _, rfl, rfl, ⟨_, _, rfl, rfl, hA⟩ | ⟨x, y, rfl, rfl, hx, Pxy⟩⟩
      · cases hA
      · obtain ⟨a', b', hab, haS, hbS, _⟩ := Pxy
        have hxS : q₁ (x : F₁.Vertex) ∈ S := by
          rcases Sym2.eq_iff.mp hab with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1 ▸ haS
          · exact h2 ▸ hbS
        have hyS : q₁ (y : F₁.Vertex) ∈ S := by
          rcases Sym2.eq_iff.mp hab with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2 ▸ hbS
          · exact h1 ▸ haS
        have hkx : κ (φ (q₁ (x : F₁.Vertex))) = q₁ x := by rw [hκφ, hcol_self _ hxS]
        have hky : κ (φ (q₁ (y : F₁.Vertex))) = q₁ y := by rw [hκφ, hcol_self _ hyS]
        have he1 : q₁ x = za := hkx.symm.trans ((congrArg κ hp).trans hka)
        have he2 : q₁ y = zb := hky.symm.trans ((congrArg κ hq).trans hkb)
        exact ⟨.inl x, .inl y, he1, he2, .inl ⟨x, y, rfl, rfl, hx⟩⟩
    · rcases h2 with ⟨_, _, rfl, rfl, ⟨_, _, rfl, rfl, hA⟩ | ⟨x, y, rfl, rfl, hy, Pxy⟩⟩
      · cases hA
      · obtain ⟨a', b', hab, haS, hbS, _⟩ := Pxy
        have hxS : q₂ (x : F₂.Vertex) ∈ S := by
          rcases Sym2.eq_iff.mp hab with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1 ▸ haS
          · exact h2 ▸ hbS
        have hyS : q₂ (y : F₂.Vertex) ∈ S := by
          rcases Sym2.eq_iff.mp hab with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2 ▸ hbS
          · exact h1 ▸ haS
        have hkx : κ (φ (q₂ (x : F₂.Vertex))) = q₂ x := by rw [hκφ, hcol_self _ hxS]
        have hky : κ (φ (q₂ (y : F₂.Vertex))) = q₂ y := by rw [hκφ, hcol_self _ hyS]
        have he1 : q₂ x = za := hkx.symm.trans ((congrArg κ hp).trans hka)
        have he2 : q₂ y = zb := hky.symm.trans ((congrArg κ hq).trans hkb)
        exact ⟨.inr x, .inr y, he1, he2, .inr ⟨x, y, rfl, rfl, hy⟩⟩

end IsolatedRemoval

section MinorClosure

private lemma eqvGen_ne_inr_of_rel' {α β : Type*} {R : α ⊕ β → α ⊕ β → Prop} {v : β}
    (hR : ∀ x y, R x y → x ≠ .inr v ∧ y ≠ .inr v) {b : α ⊕ β}
    (hab : Relation.EqvGen R (.inr v) b) : b = .inr v := by
  have hinv : ∀ x y, Relation.EqvGen R x y → (x = .inr v ↔ y = .inr v) := fun x y hxy ↦ by
    induction hxy with
    | rel _ _ r => exact ⟨fun h ↦ absurd h (hR _ _ r).1, fun h ↦ absurd h (hR _ _ r).2⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  exact (hinv (.inr v) b hab).mp rfl

private lemma parallelSetoid_eq_inr_of_unlabelled {k l : ℕ} {F₁ F₂ : BilabelledGraph k l}
    {v : F₂.Vertex} (hv : v ∉ Set.range F₂.inLabel ∧ v ∉ Set.range F₂.outLabel)
    {b : F₁.Vertex ⊕ F₂.Vertex} (hab : (parallelSetoid F₁ F₂).r (.inr v) b) : b = .inr v :=
  eqvGen_ne_inr_of_rel' (fun _ _ r ↦ by
    rcases r with ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
    · exact ⟨by simp, fun h ↦ hv.1 ⟨i, Sum.inr.inj h⟩⟩
    · exact ⟨by simp, fun h ↦ hv.2 ⟨j, Sum.inr.inj h⟩⟩) hab

private lemma parallelSetoid_eq_inl_of_unlabelled' {k l : ℕ} {F₁ F₂ : BilabelledGraph k l}
    {v : F₁.Vertex} (hv : v ∉ Set.range F₁.inLabel ∧ v ∉ Set.range F₁.outLabel)
    {b : F₁.Vertex ⊕ F₂.Vertex} (hab : (parallelSetoid F₁ F₂).r (.inl v) b) : b = .inl v := by
  have hinv : ∀ x y, Relation.EqvGen (fun a b : F₁.Vertex ⊕ F₂.Vertex ↦
      (∃ i : Fin k, a = .inl (F₁.inLabel i) ∧ b = .inr (F₂.inLabel i)) ∨
      (∃ j : Fin l, a = .inl (F₁.outLabel j) ∧ b = .inr (F₂.outLabel j))) x y →
      (x = .inl v ↔ y = .inl v) := fun x y hxy ↦ by
    induction hxy with
    | rel _ _ r =>
      rcases r with ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
      · exact ⟨fun h ↦ absurd ⟨i, Sum.inl.inj h⟩ hv.1, by simp⟩
      · exact ⟨fun h ↦ absurd ⟨j, Sum.inl.inj h⟩ hv.2, by simp⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  exact (hinv (.inl v) b hab).mp rfl

private lemma seriesSetoid_eq_inr_of_not_inLabel {k l m : ℕ}
    {F₁ : BilabelledGraph k l} {F₂ : BilabelledGraph l m}
    {v : F₂.Vertex} (hv : v ∉ Set.range F₂.inLabel)
    {b : F₁.Vertex ⊕ F₂.Vertex} (hab : (seriesSetoid F₁ F₂).r (.inr v) b) : b = .inr v :=
  eqvGen_ne_inr_of_rel' (fun _ _ ⟨i, h1, h2⟩ ↦ ⟨fun h ↦ (by cases h1.symm.trans h),
    fun h ↦ hv ⟨i, Sum.inr.inj (h2 ▸ h)⟩⟩) hab

private lemma sum_induce_of_quotient_disjoint {t : ℕ}
    {F₁ F₂ : BilabelledGraph t t} {s : Setoid (F₁.Vertex ⊕ F₂.Vertex)}
    {inL outL : Fin t → Quotient s}
    (S : Set (mkSumQuotient F₁ F₂ s inL outL).Vertex)
    (h1 : ∀ x : F₁.Vertex, Quotient.mk s (.inl x) ∈ S →
      ∀ b, s.r (.inl x) b → b = .inl x)
    (h2 : ∀ y : F₂.Vertex, Quotient.mk s (.inr y) ∈ S →
      ∀ b, s.r (.inr y) b → b = .inr y) :
    let S₁ : Set F₁.Vertex := {x | Quotient.mk s (.inl x) ∈ S}
    let S₂ : Set F₂.Vertex := {y | Quotient.mk s (.inr y) ∈ S}
    Nonempty ((mkSumQuotient F₁ F₂ s inL outL).toSimpleGraph.induce S ≃g
      ((F₁.toSimpleGraph.induce S₁) ⊕g (F₂.toSimpleGraph.induce S₂))) := by
  intro S₁ S₂
  classical
  let ex2 : ∀ q : (mkSumQuotient F₁ F₂ s inL outL).Vertex,
      ¬ (∃ x : F₁.Vertex, Quotient.mk s (.inl x) = q) →
      ∃ y : F₂.Vertex, Quotient.mk s (.inr y) = q := fun q h ↦ by
    obtain ⟨x | y, rfl⟩ := Quotient.exists_rep q
    · exact absurd ⟨x, rfl⟩ h
    · exact ⟨y, rfl⟩
  let toFun : S → (↥S₁ ⊕ ↥S₂) := fun ⟨q, hq⟩ ↦
    if h : ∃ x : F₁.Vertex, Quotient.mk s (.inl x) = q then
      .inl ⟨h.choose, show Quotient.mk s (.inl h.choose) ∈ S from h.choose_spec.symm ▸ hq⟩
    else
      .inr ⟨(ex2 q h).choose,
        show Quotient.mk s (.inr (ex2 q h).choose) ∈ S from (ex2 q h).choose_spec.symm ▸ hq⟩
  let invFun : (↥S₁ ⊕ ↥S₂) → S
    | .inl ⟨x, hx⟩ => ⟨Quotient.mk s (.inl x), hx⟩
    | .inr ⟨y, hy⟩ => ⟨Quotient.mk s (.inr y), hy⟩
  have hmk1 {x₁ x₂ : F₁.Vertex} (hx₁ : x₁ ∈ S₁) (heq : Quotient.mk s (.inl x₁) =
      Quotient.mk s (.inl x₂)) : x₁ = x₂ :=
    Sum.inl.inj (h1 x₁ hx₁ (.inl x₂) (Quotient.exact heq)).symm
  have hmk2 {y₁ y₂ : F₂.Vertex} (hy₁ : y₁ ∈ S₂) (heq : Quotient.mk s (.inr y₁) =
      Quotient.mk s (.inr y₂)) : y₁ = y₂ :=
    Sum.inr.inj (h2 y₁ hy₁ (.inr y₂) (Quotient.exact heq)).symm
  have hmk_ne {x : F₁.Vertex} {y : F₂.Vertex} (hx : x ∈ S₁) :
      Quotient.mk s (.inl x) ≠ Quotient.mk s (.inr y) := fun h ↦ by
    cases h1 x hx (.inr y) (Quotient.exact h)
  let eqv : S ≃ (↥S₁ ⊕ ↥S₂) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨q, hq⟩ ↦ by
        dsimp only [toFun]; split_ifs with h
        · exact Subtype.ext h.choose_spec
        · exact Subtype.ext (ex2 q h).choose_spec
      right_inv := fun z ↦ by
        rcases z with ⟨x, hx⟩ | ⟨y, hy⟩
        · dsimp only [toFun, invFun]; split_ifs with h
          · exact congrArg Sum.inl (Subtype.ext (hmk1 hx h.choose_spec.symm).symm)
          · exact absurd ⟨x, rfl⟩ h
        · dsimp only [toFun, invFun]; split_ifs with h
          · have hx' : h.choose ∈ S₁ :=
              show Quotient.mk s (.inl h.choose) ∈ S from
                h.choose_spec.symm ▸ (hy : Quotient.mk s (.inr y) ∈ S)
            exact absurd h.choose_spec (hmk_ne hx')
          · exact congrArg Sum.inr (Subtype.ext
              (hmk2 hy (ex2 _ h).choose_spec.symm).symm) }
  let eOut : ((F₁.toSimpleGraph.induce S₁) ⊕g (F₂.toSimpleGraph.induce S₂)) ≃g
      (mkSumQuotient F₁ F₂ s inL outL).toSimpleGraph.induce S :=
    ⟨eqv.symm, @fun a b ↦ by
      have heq_inl : ∀ (x : F₁.Vertex) (hx : x ∈ S₁),
          (eqv.symm (.inl ⟨x, hx⟩)).1 = Quotient.mk s (.inl x) := fun _ _ ↦ rfl
      have heq_inr : ∀ (y : F₂.Vertex) (hy : y ∈ S₂),
          (eqv.symm (.inr ⟨y, hy⟩)).1 = Quotient.mk s (.inr y) := fun _ _ ↦ rfl
      rcases a with ⟨x₁, hx₁⟩ | ⟨y₁, hy₁⟩ <;> rcases b with ⟨x₂, hx₂⟩ | ⟨y₂, hy₂⟩
      · simp only [SimpleGraph.induce_adj, BilabelledGraph.toSimpleGraph_adj, sum_adj_inl,
          heq_inl]
        constructor
        · rintro ⟨hne, p, q, hp, hq, hbr⟩
          have hne' : x₁ ≠ x₂ :=
            fun h ↦ hne (congrArg (fun z ↦ Quotient.mk s (.inl z)) h)
          rcases hbr with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, _⟩
          · have h1u : u = x₁ := Sum.inl.inj (h1 x₁ hx₁ (.inl u) (Quotient.exact hp.symm))
            have h1v : v = x₂ := Sum.inl.inj (h1 x₂ hx₂ (.inl v) (Quotient.exact hq.symm))
            exact ⟨hne', h1u ▸ h1v ▸ huv⟩
          · cases h1 x₁ hx₁ (.inr u) (Quotient.exact hp.symm)
        · rintro ⟨hne, huv⟩
          exact ⟨fun h ↦ hne (hmk1 hx₁ h), .inl x₁, .inl x₂, rfl, rfl,
            .inl ⟨x₁, x₂, rfl, rfl, huv⟩⟩
      · simp only [SimpleGraph.induce_adj, BilabelledGraph.toSimpleGraph_adj, sum_adj,
          heq_inl, heq_inr, iff_false]
        rintro ⟨_, p, q, hp, hq, ⟨_, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl, _⟩⟩
        · cases h2 y₂ hy₂ (.inl _) (Quotient.exact hq.symm)
        · cases h1 x₁ hx₁ (.inr _) (Quotient.exact hp.symm)
      · simp only [SimpleGraph.induce_adj, BilabelledGraph.toSimpleGraph_adj, sum_adj,
          heq_inl, heq_inr, iff_false]
        rintro ⟨_, p, q, hp, hq, ⟨_, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl, _⟩⟩
        · cases h2 y₁ hy₁ (.inl _) (Quotient.exact hp.symm)
        · cases h1 x₂ hx₂ (.inr _) (Quotient.exact hq.symm)
      · simp only [SimpleGraph.induce_adj, BilabelledGraph.toSimpleGraph_adj, sum_adj_inr,
          heq_inr]
        constructor
        · rintro ⟨hne, p, q, hp, hq, hbr⟩
          have hne' : y₁ ≠ y₂ :=
            fun h ↦ hne (congrArg (fun z ↦ Quotient.mk s (.inr z)) h)
          rcases hbr with ⟨u, v, rfl, rfl, _⟩ | ⟨u, v, rfl, rfl, huv⟩
          · cases h2 y₁ hy₁ (.inl u) (Quotient.exact hp.symm)
          · have h2u : u = y₁ := Sum.inr.inj (h2 y₁ hy₁ (.inr u) (Quotient.exact hp.symm))
            have h2v : v = y₂ := Sum.inr.inj (h2 y₂ hy₂ (.inr v) (Quotient.exact hq.symm))
            exact ⟨hne', h2u ▸ h2v ▸ huv⟩
        · rintro ⟨hne, huv⟩
          exact ⟨fun h ↦ hne (hmk2 hy₁ h), .inr y₁, .inr y₂, rfl, rfl,
            .inr ⟨y₁, y₂, rfl, rfl, huv⟩⟩⟩
  exact ⟨eOut.symm⟩

private lemma exists_mem_of_sum_induce {t : ℕ}
    {C : BilabelledGraph t t → Prop}
    (hJ : C (atomicJ t)) (hSeries : ∀ {A B : BilabelledGraph t t}, C A → C B → C (A.series B))
    {F₁ F₂ : BilabelledGraph t t} {s : Setoid (F₁.Vertex ⊕ F₂.Vertex)}
    {inL outL : Fin t → Quotient s}
    (S : Set (mkSumQuotient F₁ F₂ s inL outL).Vertex) (hS : S.Nonempty)
    (hIso : Nonempty ((mkSumQuotient F₁ F₂ s inL outL).toSimpleGraph.induce S ≃g
      ((F₁.toSimpleGraph.induce {x | Quotient.mk s (.inl x) ∈ S}) ⊕g
       (F₂.toSimpleGraph.induce {y | Quotient.mk s (.inr y) ∈ S}))))
    (ih₁ : ({x | Quotient.mk s (.inl x) ∈ S}).Nonempty → ∃ K, C K ∧ K.IsSimple ∧
      Nonempty (K.toSimpleGraph ≃g F₁.toSimpleGraph.induce {x | Quotient.mk s (.inl x) ∈ S}))
    (ih₂ : ({y | Quotient.mk s (.inr y) ∈ S}).Nonempty → ∃ K, C K ∧ K.IsSimple ∧
      Nonempty (K.toSimpleGraph ≃g F₂.toSimpleGraph.induce {y | Quotient.mk s (.inr y) ∈ S})) :
    ∃ K : BilabelledGraph t t, C K ∧ K.IsSimple ∧
      Nonempty (K.toSimpleGraph ≃g (mkSumQuotient F₁ F₂ s inL outL).toSimpleGraph.induce S) := by
  let S₁ : Set F₁.Vertex := {x | Quotient.mk s (.inl x) ∈ S}
  let S₂ : Set F₂.Vertex := {y | Quotient.mk s (.inr y) ∈ S}
  obtain ⟨eSum⟩ := hIso
  rcases S₁.eq_empty_or_nonempty with h1 | h1
  · have h2 : S₂.Nonempty := by
      obtain ⟨q, hq⟩ := hS
      obtain ⟨x | y, rfl⟩ := Quotient.exists_rep q
      · exact absurd hq (Set.eq_empty_iff_forall_notMem.mp h1 x)
      · exact ⟨y, hq⟩
    obtain ⟨K, hKC, hKs, ⟨eK⟩⟩ := ih₂ h2
    have e2 : (F₁.toSimpleGraph.induce S₁ ⊕g F₂.toSimpleGraph.induce S₂) ≃g
        F₂.toSimpleGraph.induce S₂ :=
      ⟨⟨fun z ↦ z.elim (fun ⟨x, hx⟩ ↦ (Set.eq_empty_iff_forall_notMem.mp h1 x hx).elim) id,
        .inr, fun z ↦ by
          rcases z with ⟨x, hx⟩ | y
          · exact (Set.eq_empty_iff_forall_notMem.mp h1 x hx).elim
          · rfl,
        fun _ ↦ rfl⟩,
       @fun a b ↦ by
         rcases a with ⟨x, hx⟩ | y
         · exact (Set.eq_empty_iff_forall_notMem.mp h1 x hx).elim
         · rcases b with ⟨x', hx'⟩ | y'
           · exact (Set.eq_empty_iff_forall_notMem.mp h1 x' hx').elim
           · simp only [SimpleGraph.induce_adj]; rfl⟩
    exact ⟨K, hKC, hKs, ⟨eK.trans (e2.symm.trans eSum.symm)⟩⟩
  · rcases S₂.eq_empty_or_nonempty with h2 | h2
    · obtain ⟨K, hKC, hKs, ⟨eK⟩⟩ := ih₁ h1
      have e1 : (F₁.toSimpleGraph.induce S₁ ⊕g F₂.toSimpleGraph.induce S₂) ≃g
          F₁.toSimpleGraph.induce S₁ :=
        ⟨⟨fun z ↦ z.elim id (fun ⟨y, hy⟩ ↦ (Set.eq_empty_iff_forall_notMem.mp h2 y hy).elim),
          .inl, fun z ↦ by
            rcases z with x | ⟨y, hy⟩
            · rfl
            · exact (Set.eq_empty_iff_forall_notMem.mp h2 y hy).elim,
          fun _ ↦ rfl⟩,
         @fun a b ↦ by
           rcases a with x | ⟨y, hy⟩
           · rcases b with x' | ⟨y', hy'⟩
             · simp only [SimpleGraph.induce_adj]; rfl
             · exact (Set.eq_empty_iff_forall_notMem.mp h2 y' hy').elim
           · exact (Set.eq_empty_iff_forall_notMem.mp h2 y hy).elim⟩
      exact ⟨K, hKC, hKs, ⟨eK.trans (e1.symm.trans eSum.symm)⟩⟩
    · obtain ⟨K₁, hK₁C, hK₁s, ⟨eK₁⟩⟩ := ih₁ h1
      obtain ⟨K₂, hK₂C, hK₂s, ⟨eK₂⟩⟩ := ih₂ h2
      obtain ⟨hS, ⟨eJ⟩⟩ := disjoint_sum_series_atomicJ K₁ K₂ hK₁s hK₂s
      exact ⟨(K₁.series (atomicJ t)).series K₂, hSeries (hSeries hK₁C hJ) hK₂C, hS,
        ⟨eJ.trans ((sumGraphIso eK₁ eK₂).trans eSum.symm)⟩⟩

private lemma exists_inLasserre_iso_induce {t : ℕ} (ht : 1 ≤ t)
    {F : BilabelledGraph t t} (hF : InLasserre t F) :
    ∀ S : Set F.Vertex, S.Nonempty →
      ∃ K : BilabelledGraph t t, InLasserre t K ∧ K.IsSimple ∧
        Nonempty (K.toSimpleGraph ≃g F.toSimpleGraph.induce S) := by
  induction hF with
  | atomic hA =>
    intro S ⟨x₀, hx₀⟩
    obtain ⟨idx₀, hidx₀⟩ := (mem_label_iff_exists_labelAt _ x₀).mp (hA x₀)
    exact exists_mem_iso_induce_of_isolated_and_label (inLasserre_of_isMinor ht)
      (fun _ _ {_} h ↦ .parallelAtomic (isAtomic_atomicI _ _ _) h) (.atomic hA) S
      ⟨idx₀, hidx₀ ▸ hx₀⟩
  | @parallelAtomic A F₁ hA hF₁ ih =>
    intro S hS
    by_cases hLab : ∃ idx : Fin (2 * t), labelAt (A.parallel F₁) idx ∈ S
    · exact exists_mem_iso_induce_of_isolated_and_label (inLasserre_of_isMinor ht)
        (fun _ _ {_} h ↦ .parallelAtomic (isAtomic_atomicI _ _ _) h)
        (.parallelAtomic hA hF₁) S hLab
    · push Not at hLab
      have h1 : ∀ x : A.Vertex, Quotient.mk (parallelSetoid A F₁) (.inl x) ∈ S →
          ∀ b, (parallelSetoid A F₁).r (.inl x) b → b = .inl x := fun x hx _ hab ↦ by
        rcases (mem_label_iff_exists_labelAt A x).mp (hA x) with ⟨idx, rfl⟩
        have hlab' : labelAt (A.parallel F₁) idx =
            Quotient.mk (parallelSetoid A F₁) (.inl (labelAt A idx)) := by
          rcases h : (joinFin t).symm idx with i | j
          · rw [(Equiv.symm_apply_eq (joinFin t)).mp h]
            simp only [joinFin_label_inl]; rfl
          · rw [(Equiv.symm_apply_eq (joinFin t)).mp h]
            simp only [joinFin_label_inr]; rfl
        exact absurd (hlab' ▸ hx) (hLab idx)
      have h2 : ∀ y : F₁.Vertex, Quotient.mk (parallelSetoid A F₁) (.inr y) ∈ S →
          ∀ b, (parallelSetoid A F₁).r (.inr y) b → b = .inr y := fun y hy b hab ↦ by
        refine parallelSetoid_eq_inr_of_unlabelled ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩ hab
        · have : labelAt (A.parallel F₁) (joinFin t (.inl i)) =
              Quotient.mk (parallelSetoid A F₁) (.inr y) := by
            simp only [joinFin_label_inl]
            exact (pSoundIn A F₁ i).trans
              (congrArg (fun z ↦ Quotient.mk (parallelSetoid A F₁) (.inr z)) hi)
          exact hLab _ (this ▸ hy)
        · have : labelAt (A.parallel F₁) (joinFin t (.inr j)) =
              Quotient.mk (parallelSetoid A F₁) (.inr y) := by
            simp only [joinFin_label_inr]
            exact (pSoundOut A F₁ j).trans
              (congrArg (fun z ↦ Quotient.mk (parallelSetoid A F₁) (.inr z)) hj)
          exact hLab _ (this ▸ hy)
      exact exists_mem_of_sum_induce (.atomic (isAtomic_atomicJ t))
        (fun h1 h2 ↦ .series h1 h2) S hS (sum_induce_of_quotient_disjoint S h1 h2)
        (fun ⟨x, hx⟩ ↦ by
          rcases (mem_label_iff_exists_labelAt A x).mp (hA x) with ⟨idx, rfl⟩
          have hlab' : labelAt (A.parallel F₁) idx =
              Quotient.mk (parallelSetoid A F₁) (.inl (labelAt A idx)) := by
            rcases h : (joinFin t).symm idx with i | j
            · rw [(Equiv.symm_apply_eq (joinFin t)).mp h]
              simp only [joinFin_label_inl]; rfl
            · rw [(Equiv.symm_apply_eq (joinFin t)).mp h]
              simp only [joinFin_label_inr]; rfl
          exact absurd (hlab' ▸ hx) (hLab idx)) (fun hS₂ ↦ ih _ hS₂)
  | @series F₁ F₂ hF₁ hF₂ ih₁ ih₂ =>
    intro S hS
    by_cases hLab : ∃ idx : Fin (2 * t), labelAt (F₁.series F₂) idx ∈ S
    · exact exists_mem_iso_induce_of_isolated_and_label (inLasserre_of_isMinor ht)
        (fun _ _ {_} h ↦ .parallelAtomic (isAtomic_atomicI _ _ _) h) (.series hF₁ hF₂) S hLab
    · push Not at hLab
      by_cases hMid : ∃ i₀ : Fin t, Quotient.mk (seriesSetoid F₁ F₂) (.inl (F₁.outLabel i₀)) ∈ S
      · obtain ⟨i₀, hi₀⟩ := hMid
        exact series_induce_of_middle_mem (inLasserre_of_isMinor ht)
          (fun hA hB ↦ .parallelAtomic hA hB) (fun hA hB ↦ .series hA hB)
          hF₁ hF₂ S hLab i₀ hi₀
      · push Not at hMid
        have h1 : ∀ x : F₁.Vertex, Quotient.mk (seriesSetoid F₁ F₂) (.inl x) ∈ S →
            ∀ b, (seriesSetoid F₁ F₂).r (.inl x) b → b = .inl x := fun x hx b ↦
          seriesSetoid_eq_inl_of_not_outLabel (F₂ := F₂) (fun ⟨i, hi⟩ ↦ hMid i (hi ▸ hx))
        have h2 : ∀ y : F₂.Vertex, Quotient.mk (seriesSetoid F₁ F₂) (.inr y) ∈ S →
            ∀ b, (seriesSetoid F₁ F₂).r (.inr y) b → b = .inr y := fun y hy b ↦
          seriesSetoid_eq_inr_of_not_inLabel
            (fun ⟨i, hi⟩ ↦ hMid i (sSound F₁ F₂ i ▸ hi ▸ hy))
        exact exists_mem_of_sum_induce (.atomic (isAtomic_atomicJ t))
          (fun h1 h2 ↦ .series h1 h2) S hS (sum_induce_of_quotient_disjoint S h1 h2)
          (fun hS₁ ↦ ih₁ _ hS₁) (fun hS₂ ↦ ih₂ _ hS₂)
  | permAct σ hF ih =>
    intro S hS; exact ih S hS
  | @iso F₀ F₁ e hF₀ ih =>
    intro S ⟨x, hx⟩
    obtain ⟨K, hKC, hKs, ⟨eK⟩⟩ := ih (e.toEquiv ⁻¹' S) ⟨e.toEquiv.symm x, by simpa using hx⟩
    let isoInd : F₀.toSimpleGraph.induce (e.toEquiv ⁻¹' S) ≃g
        F₁.toSimpleGraph.induce S :=
      ⟨⟨fun ⟨v, hv⟩ ↦ ⟨e.toEquiv v, hv⟩, fun ⟨w, hw⟩ ↦ ⟨e.toEquiv.symm w, by simpa using hw⟩,
        fun ⟨v, _⟩ ↦ Subtype.ext (e.toEquiv.symm_apply_apply v),
        fun ⟨w, _⟩ ↦ Subtype.ext (e.toEquiv.apply_symm_apply w)⟩,
       @fun ⟨a, _⟩ ⟨b, _⟩ ↦ by
         change F₁.toSimpleGraph.Adj (e.toEquiv a) (e.toEquiv b) ↔ F₀.toSimpleGraph.Adj a b
         exact ⟨fun ⟨hne, hadj⟩ ↦ ⟨fun h ↦ hne (congrArg e.toEquiv h), e.map_adj_iff'.mp hadj⟩,
           fun ⟨hne, hadj⟩ ↦ ⟨e.toEquiv.injective.ne hne, e.map_adj_iff'.mpr hadj⟩⟩⟩
    exact ⟨K, hKC, hKs, ⟨eK.trans isoInd⟩⟩

private lemma exists_inLasserrePlus_iso_induce {t : ℕ} (ht : 1 ≤ t)
    {F : BilabelledGraph t t} (hF : InLasserrePlus t F) :
    ∀ S : Set F.Vertex, S.Nonempty →
      ∃ K : BilabelledGraph t t, InLasserrePlus t K ∧ K.IsSimple ∧
        Nonempty (K.toSimpleGraph ≃g F.toSimpleGraph.induce S) := by
  induction hF with
  | atomic hA =>
    intro S ⟨x₀, hx₀⟩
    obtain ⟨idx₀, hidx₀⟩ := (mem_label_iff_exists_labelAt _ x₀).mp (hA x₀)
    exact exists_mem_iso_induce_of_isolated_and_label (inLasserrePlus_of_isMinor ht)
      (fun _ _ {_} h ↦ .parallel (.atomic (isAtomic_atomicI _ _ _)) h) (.atomic hA) S
      ⟨idx₀, hidx₀ ▸ hx₀⟩
  | @parallel F₁ F₂ hF₁ hF₂ ih₁ ih₂ =>
    intro S hS
    by_cases hLab : ∃ idx : Fin (2 * t), labelAt (F₁.parallel F₂) idx ∈ S
    · exact exists_mem_iso_induce_of_isolated_and_label (inLasserrePlus_of_isMinor ht)
        (fun _ _ {_} h ↦ .parallel (.atomic (isAtomic_atomicI _ _ _)) h) (.parallel hF₁ hF₂) S
        hLab
    · push Not at hLab
      have h1 : ∀ x : F₁.Vertex, Quotient.mk (parallelSetoid F₁ F₂) (.inl x) ∈ S →
          ∀ b, (parallelSetoid F₁ F₂).r (.inl x) b → b = .inl x := fun x hx b hab ↦ by
        refine parallelSetoid_eq_inl_of_unlabelled' ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩ hab
        · have : labelAt (F₁.parallel F₂) (joinFin t (.inl i)) =
              Quotient.mk (parallelSetoid F₁ F₂) (.inl x) := by
            simp only [joinFin_label_inl]
            exact congrArg (fun z ↦ Quotient.mk (parallelSetoid F₁ F₂) (.inl z)) hi
          exact hLab _ (this ▸ hx)
        · have : labelAt (F₁.parallel F₂) (joinFin t (.inr j)) =
              Quotient.mk (parallelSetoid F₁ F₂) (.inl x) := by
            simp only [joinFin_label_inr]
            exact congrArg (fun z ↦ Quotient.mk (parallelSetoid F₁ F₂) (.inl z)) hj
          exact hLab _ (this ▸ hx)
      have h2 : ∀ y : F₂.Vertex, Quotient.mk (parallelSetoid F₁ F₂) (.inr y) ∈ S →
          ∀ b, (parallelSetoid F₁ F₂).r (.inr y) b → b = .inr y := fun y hy b hab ↦ by
        refine parallelSetoid_eq_inr_of_unlabelled ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩ hab
        · have : labelAt (F₁.parallel F₂) (joinFin t (.inl i)) =
              Quotient.mk (parallelSetoid F₁ F₂) (.inr y) := by
            simp only [joinFin_label_inl]
            exact (pSoundIn F₁ F₂ i).trans
              (congrArg (fun z ↦ Quotient.mk (parallelSetoid F₁ F₂) (.inr z)) hi)
          exact hLab _ (this ▸ hy)
        · have : labelAt (F₁.parallel F₂) (joinFin t (.inr j)) =
              Quotient.mk (parallelSetoid F₁ F₂) (.inr y) := by
            simp only [joinFin_label_inr]
            exact (pSoundOut F₁ F₂ j).trans
              (congrArg (fun z ↦ Quotient.mk (parallelSetoid F₁ F₂) (.inr z)) hj)
          exact hLab _ (this ▸ hy)
      exact exists_mem_of_sum_induce (.atomic (isAtomic_atomicJ t))
        (fun h1 h2 ↦ .series h1 h2) S hS (sum_induce_of_quotient_disjoint S h1 h2)
        (fun hS₁ ↦ ih₁ _ hS₁) (fun hS₂ ↦ ih₂ _ hS₂)
  | @series F₁ F₂ hF₁ hF₂ ih₁ ih₂ =>
    intro S hS
    by_cases hLab : ∃ idx : Fin (2 * t), labelAt (F₁.series F₂) idx ∈ S
    · exact exists_mem_iso_induce_of_isolated_and_label (inLasserrePlus_of_isMinor ht)
        (fun _ _ {_} h ↦ .parallel (.atomic (isAtomic_atomicI _ _ _)) h) (.series hF₁ hF₂) S
        hLab
    · push Not at hLab
      by_cases hMid : ∃ i₀ : Fin t, Quotient.mk (seriesSetoid F₁ F₂) (.inl (F₁.outLabel i₀)) ∈ S
      · obtain ⟨i₀, hi₀⟩ := hMid
        exact series_induce_of_middle_mem (inLasserrePlus_of_isMinor ht)
          (fun hA hB ↦ .parallel (.atomic hA) hB) (fun hA hB ↦ .series hA hB)
          hF₁ hF₂ S hLab i₀ hi₀
      · push Not at hMid
        have h1 : ∀ x : F₁.Vertex, Quotient.mk (seriesSetoid F₁ F₂) (.inl x) ∈ S →
            ∀ b, (seriesSetoid F₁ F₂).r (.inl x) b → b = .inl x := fun x hx b ↦
          seriesSetoid_eq_inl_of_not_outLabel (F₂ := F₂) (fun ⟨i, hi⟩ ↦ hMid i (hi ▸ hx))
        have h2 : ∀ y : F₂.Vertex, Quotient.mk (seriesSetoid F₁ F₂) (.inr y) ∈ S →
            ∀ b, (seriesSetoid F₁ F₂).r (.inr y) b → b = .inr y := fun y hy b ↦
          seriesSetoid_eq_inr_of_not_inLabel
            (fun ⟨i, hi⟩ ↦ hMid i (sSound F₁ F₂ i ▸ hi ▸ hy))
        exact exists_mem_of_sum_induce (.atomic (isAtomic_atomicJ t))
          (fun h1 h2 ↦ .series h1 h2) S hS (sum_induce_of_quotient_disjoint S h1 h2)
          (fun hS₁ ↦ ih₁ _ hS₁) (fun hS₂ ↦ ih₂ _ hS₂)
  | permAct σ hF ih =>
    intro S hS; exact ih S hS
  | @iso F₀ F₁ e hF₀ ih =>
    intro S ⟨x, hx⟩
    obtain ⟨K, hKC, hKs, ⟨eK⟩⟩ := ih (e.toEquiv ⁻¹' S) ⟨e.toEquiv.symm x, by simpa using hx⟩
    let isoInd : F₀.toSimpleGraph.induce (e.toEquiv ⁻¹' S) ≃g
        F₁.toSimpleGraph.induce S :=
      ⟨⟨fun ⟨v, hv⟩ ↦ ⟨e.toEquiv v, hv⟩, fun ⟨w, hw⟩ ↦ ⟨e.toEquiv.symm w, by simpa using hw⟩,
        fun ⟨v, _⟩ ↦ Subtype.ext (e.toEquiv.symm_apply_apply v),
        fun ⟨w, _⟩ ↦ Subtype.ext (e.toEquiv.apply_symm_apply w)⟩,
       @fun ⟨a, _⟩ ⟨b, _⟩ ↦ by
         change F₁.toSimpleGraph.Adj (e.toEquiv a) (e.toEquiv b) ↔ F₀.toSimpleGraph.Adj a b
         exact ⟨fun ⟨hne, hadj⟩ ↦ ⟨fun h ↦ hne (congrArg e.toEquiv h), e.map_adj_iff'.mp hadj⟩,
           fun ⟨hne, hadj⟩ ↦ ⟨e.toEquiv.injective.ne hne, e.map_adj_iff'.mpr hadj⟩⟩⟩
    exact ⟨K, hKC, hKs, ⟨eK.trans isoInd⟩⟩

/-- Lemma `lem:minor-closed` (minor closure for $\mathcal{L}_t$): if `M` is a minor of `G` and
`G` underlies a graph in $\mathcal{L}_t$, then `M` underlies a graph in $\mathcal{L}_t$. -/
theorem underlyingLasserre_of_isMinor {t : ℕ} (ht : 1 ≤ t) {U W : Type} [Finite U]
    {M : SimpleGraph U} {G : SimpleGraph W} (hG : UnderlyingSimple (InLasserre t) G)
    (hMG : M.IsMinor G) : UnderlyingSimple (InLasserre t) M := by
  by_cases hU : IsEmpty U
  · exact .inl hU
  · have : Nonempty U := not_isEmpty_iff.mp hU
    have : Nonempty W := hMG.nonempty
    rcases hG with hW | ⟨F, hF, _, ⟨eG⟩⟩
    · exact absurd hW (not_isEmpty_iff.mpr inferInstance)
    · have hMF : M.IsMinor F.toSimpleGraph := hMG.trans eG.toCopy.isMinor
      obtain ⟨M', S, hM'F, _, ⟨eM⟩, _⟩ := exists_bilabelledMinor_of_simpleGraph_isMinor hMF
      have hS : S.Nonempty := by
        obtain ⟨u⟩ := ‹Nonempty U›; exact ⟨(eM.symm u).1, (eM.symm u).2⟩
      obtain ⟨K, hKC, hKs, ⟨eK⟩⟩ :=
        exists_inLasserre_iso_induce ht (inLasserre_of_isMinor ht hM'F hF) S hS
      exact .inr ⟨K, hKC, hKs, ⟨eM.symm.trans eK.symm⟩⟩

/-- Lemma `lem:minor-closed` (minor closure for $\mathcal{L}_t^+$): if `M` is a minor of `G`
and `G` underlies a graph in $\mathcal{L}_t^+$, then `M` underlies a graph in $\mathcal{L}_t^+$. -/
theorem underlyingLasserrePlus_of_isMinor {t : ℕ} (ht : 1 ≤ t) {U W : Type} [Finite U]
    {M : SimpleGraph U} {G : SimpleGraph W} (hG : UnderlyingSimple (InLasserrePlus t) G)
    (hMG : M.IsMinor G) : UnderlyingSimple (InLasserrePlus t) M := by
  by_cases hU : IsEmpty U
  · exact .inl hU
  · have : Nonempty U := not_isEmpty_iff.mp hU
    have : Nonempty W := hMG.nonempty
    rcases hG with hW | ⟨F, hF, _, ⟨eG⟩⟩
    · exact absurd hW (not_isEmpty_iff.mpr inferInstance)
    · have hMF : M.IsMinor F.toSimpleGraph := hMG.trans eG.toCopy.isMinor
      obtain ⟨M', S, hM'F, _, ⟨eM⟩, _⟩ := exists_bilabelledMinor_of_simpleGraph_isMinor hMF
      have hS : S.Nonempty := by
        obtain ⟨u⟩ := ‹Nonempty U›; exact ⟨(eM.symm u).1, (eM.symm u).2⟩
      obtain ⟨K, hKC, hKs, ⟨eK⟩⟩ :=
        exists_inLasserrePlus_iso_induce ht (inLasserrePlus_of_isMinor ht hM'F hF) S hS
      exact .inr ⟨K, hKC, hKs, ⟨eM.symm.trans eK.symm⟩⟩

/-- Lemma `lem:minor-closed`: for `1 ≤ t`, `UnderlyingSimple (InLasserre t)` is a
minor-closed graph predicate (`SimpleGraph.IsMinorClosedPred`). -/
theorem isMinorClosedPred_underlyingLasserre {t : ℕ} (ht : 1 ≤ t) :
    IsMinorClosedPred.{0} (UnderlyingSimple (InLasserre t)) :=
  fun _ _ _ _ _ _ hG hMG ↦ underlyingLasserre_of_isMinor ht hG hMG

/-- Lemma `lem:minor-closed`: for `1 ≤ t`, `UnderlyingSimple (InLasserrePlus t)` is a
minor-closed graph predicate (`SimpleGraph.IsMinorClosedPred`). -/
theorem isMinorClosedPred_underlyingLasserrePlus {t : ℕ} (ht : 1 ≤ t) :
    IsMinorClosedPred.{0} (UnderlyingSimple (InLasserrePlus t)) :=
  fun _ _ _ _ _ _ hG hMG ↦ underlyingLasserrePlus_of_isMinor ht hG hMG

end MinorClosure

end Papers.arxiv_2302_10538
