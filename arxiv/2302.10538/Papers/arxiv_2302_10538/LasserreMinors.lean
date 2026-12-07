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

public import Papers.arxiv_2302_10538.BilabelledMinors

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.OfMap

/-!
# Series Minors and Bilabelled Minor Closure of $\mathcal{L}_t$ and $\mathcal{L}_t^+$

This module completes the bilabelled minor theory from `BilabelledMinors` by establishing the
minor series composition lemma (Lemma 4.15 / `lem:mpl`) and bilabelled minor closure of
$\mathcal{L}_t$ and $\mathcal{L}_t^+$ (Lemma 4.16 / `cl:bilabelled-minor-closed`).
Minor-closedness and union-closedness of the underlying unlabelled simple graph classes (Lemma 4.9 /
`lem:minor-closed`) are proved in `Papers.arxiv_2302_10538.UnderlyingMinors`.

## Main declarations

* `Papers.arxiv_2302_10538.not_isMinor_series_contract_selfLoop`,
  `Papers.arxiv_2302_10538.isMinor_series_of_isMinor`,
  `Papers.arxiv_2302_10538.exists_series_iso_of_isMinor_series`: Lemma 4.15 (`lem:mpl`).
* `Papers.arxiv_2302_10538.inLasserre_of_isMinor`,
  `Papers.arxiv_2302_10538.inLasserrePlus_of_isMinor`: Lemma 4.16 (`cl:bilabelled-minor-closed`).

## Source correspondence

Corresponds to Section 4.2 (Lemmas 4.15, 4.16 / `lem:mpl`, `cl:bilabelled-minor-closed`) of
`final-theoretics.tex` (`arXiv:2302.10538v3`).

Note on Lemma 4.15 (1) (`lem:mpl`): gluing can merge parallel edges onto an edge of the other
factor, creating a self-loop (`not_isMinor_series_contract_selfLoop`); the repaired statement holds
assuming `(M₁.series M₂).IsSimple`.
-/

public section

namespace Papers.arxiv_2302_10538

open SimpleGraph

section SeriesMinors

open BilabelledGraph (parallelSetoid seriesSetoid deleteUnlabelledSet)

/-- Counterexample showing that the unguarded claim `M₁ ≤ P₁ → M₂ ≤ P₂ → M₁ · M₂ ≤ P₁ · P₂` in
`lem:mpl` (1) fails when gluing contracts an edge onto a parallel edge of the other factor. -/
theorem not_isMinor_series_contract_selfLoop :
    ∃ (P₁ : BilabelledGraph 0 2) (P₂ : BilabelledGraph 2 0) (M₁ : BilabelledGraph 0 2),
      M₁.IsMinor P₁ ∧ ¬ (M₁.series P₂).IsMinor (P₁.series P₂) := by
  let P₁ : BilabelledGraph 0 2 :=
    ⟨Fin 2, inferInstance, LoopGraph.ofSimpleGraph (completeGraph (Fin 2)), Fin.elim0, id⟩
  let P₂ : BilabelledGraph 2 0 :=
    ⟨Fin 2, inferInstance, LoopGraph.ofSimpleGraph (completeGraph (Fin 2)), id, Fin.elim0⟩
  let M₁ := P₁.contractEdge (0 : Fin 2) (1 : Fin 2)
  refine ⟨P₁, P₂, M₁, Relation.ReflTransGen.single (.contractEdge (F := P₁) (0 : Fin 2) 1
    (by decide) (show (0 : Fin 2) ≠ 1 by decide)), fun hminor ↦ ?_⟩
  have hP_simp : (P₁.series P₂).IsSimple := by
    have hproj := series_lift_eq (F₁ := P₁) (F₂ := P₂) (Sum.elim id id) (fun _ ↦ rfl)
    rintro ⟨c⟩ ⟨a, b, ha, hb, ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩⟩ <;>
      exact huv (hproj _ _ (Quotient.exact (ha.trans hb.symm)))
  refine hminor.isSimple hP_simp (Quotient.mk _ (.inr (P₂.inLabel 0)))
    ⟨.inr (P₂.inLabel 0), .inr (P₂.inLabel 1), rfl, ?_,
     .inr ⟨P₂.inLabel 0, P₂.inLabel 1, rfl, rfl, show (0 : Fin 2) ≠ 1 by decide⟩⟩
  have hM : M₁.outLabel 0 = M₁.outLabel 1 := Quotient.sound (.inr rfl)
  exact (((sSound M₁ P₂ 0).symm.trans (congrArg (fun z ↦ Quotient.mk (seriesSetoid M₁ P₂) (.inl z))
    hM)).trans (sSound M₁ P₂ 1)).symm

private lemma isMinor_deleteLoops_series_left {k l m : ℕ}
    {M₁ P₁ : BilabelledGraph k l} (P₂ : BilabelledGraph l m) (h₁ : M₁.IsMinor P₁) :
    (M₁.series P₂).deleteLoops.IsMinor (P₁.series P₂).deleteLoops :=
  isMinor_deleteLoops_sumQuotient_left P₂ (fun B ↦ seriesSetoid B P₂)
    (fun B i ↦ Quotient.mk _ (.inl (B.inLabel i)))
    (fun _ j ↦ Quotient.mk _ (.inr (P₂.outLabel j))) (fun e ↦ series_iso_left e P₂)
    (fun B v _ hv ↦ ⟨_, ⟨seriesDelUnlabLeftIso B P₂ v hv⟩⟩)
    (fun _ _ _ ↦ ⟨Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩)
    (fun B u v ↦ ⟨sumQuotientContractEquiv B P₂ u v _ _
      (series_lift_eq (F₁ := B.contractEdge u v) (F₂ := P₂) _
        (fun i ↦ congrArg (contractProj _) (sSound _ _ i)))
      (series_lift_eq (F₁ := B) (F₂ := P₂) _ (fun i ↦ sSound _ _ i)),
      fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩) h₁

/-- Lemma `lem:mpl` (1) (repaired with `(M₁.series M₂).IsSimple`; see Source Discrepancies #1):
series composition preserves bilabelled minors whenever `M₁ · M₂` is simple. -/
theorem isMinor_series_of_isMinor {k l m : ℕ}
    {M₁ P₁ : BilabelledGraph k l} {M₂ P₂ : BilabelledGraph l m}
    (h₁ : M₁.IsMinor P₁) (h₂ : M₂.IsMinor P₂) (hsimp : (M₁.series M₂).IsSimple) :
    (M₁.series M₂).IsMinor (P₁.series P₂) := by
  refine (BilabelledGraph.IsMinor.of_iso (iso_deleteLoops_of_isSimple hsimp)).trans
    (((isMinor_deleteLoops_series_left M₂ h₁).trans ?_).trans
      (BilabelledGraph.IsMinor.deleteLoops _))
  have h2s := isMinor_deleteLoops_series_left P₁.swap (isMinor_swap_of_isMinor h₂)
  exact (BilabelledGraph.IsMinor.of_iso (F := (P₁.series M₂).swap.deleteLoops.swap)
    ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
    ((isMinor_swap_of_isMinor ((BilabelledGraph.IsMinor.of_iso
        (deleteLoopsIsoOfIso (series_swap_iso P₁ M₂))).trans
      (h2s.trans (BilabelledGraph.IsMinor.of_iso
        (deleteLoopsIsoOfIso (series_swap_iso P₁ P₂)).symm)))).trans
      (BilabelledGraph.IsMinor.of_iso
        ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩))

private abbrev NoLabel {k l : ℕ} (M : BilabelledGraph k l) (T : Set M.Vertex) : Prop :=
  ∀ v ∈ T, v ∉ Set.range M.inLabel ∧ v ∉ Set.range M.outLabel

private abbrev IsolatedGlue {k l m : ℕ} (M₁ : BilabelledGraph k l) (M₂ : BilabelledGraph l m)
    (T : Set (M₁.series M₂).Vertex) : Prop :=
  ∀ v ∈ T, (∀ w, ¬ (M₁.series M₂).graph.adj v w) ∧
    ∃ i : Fin l, v = Quotient.mk (seriesSetoid M₁ M₂) (.inl (M₁.outLabel i))

private def delUnlabSetLiftIso {k l : ℕ} {M N : BilabelledGraph k l}
    (T : Set M.Vertex) (hT : NoLabel M T) (T' : Set N.Vertex) (hT' : NoLabel N T')
    (e : M.Iso N) (hTT : ∀ v, v ∈ T ↔ e.toEquiv v ∈ T') :
    (M.deleteUnlabelledSet T hT).Iso (N.deleteUnlabelledSet T' hT') :=
  ⟨Equiv.subtypeEquiv e.toEquiv (fun v ↦ not_congr (hTT v)),
   @fun _ _ ↦ e.map_adj_iff', fun i ↦ Subtype.ext (e.map_inLabel' i),
   fun j ↦ Subtype.ext (e.map_outLabel' j)⟩

private lemma exists_series_step_contract_left {k l m : ℕ}
    {M₁ : BilabelledGraph k l} {M₂ : BilabelledGraph l m}
    (T : Set (M₁.series M₂).Vertex) (hT : NoLabel (M₁.series M₂) T) (hTiso : IsolatedGlue M₁ M₂ T)
    (u₀ v₀ : ((M₁.series M₂).deleteUnlabelledSet T hT).Vertex) (hne : u₀ ≠ v₀) {u v : M₁.Vertex}
    (ha : Quotient.mk (seriesSetoid M₁ M₂) (.inl u) = u₀.1)
    (hb : Quotient.mk (seriesSetoid M₁ M₂) (.inl v) = v₀.1) (huv : M₁.graph.adj u v) :
    ∃ (N₁ : BilabelledGraph k l) (N₂ : BilabelledGraph l m)
      (T' : Set (N₁.series N₂).Vertex) (hT' : NoLabel (N₁.series N₂) T'),
      Nonempty (((M₁.series M₂).deleteUnlabelledSet T hT |>.contractEdge u₀ v₀).Iso
        ((N₁.series N₂).deleteUnlabelledSet T' hT')) ∧
      N₁.IsMinor M₁ ∧ N₂.IsMinor M₂ ∧ IsolatedGlue N₁ N₂ T' := by
  classical
  let s := seriesSetoid M₁ M₂; let M := M₁.series M₂; let D := M.deleteUnlabelledSet T hT
  have hne₀ : Quotient.mk s (.inl u) ≠ Quotient.mk s (.inl v) :=
    fun h ↦ hne (Subtype.ext (ha.symm.trans (h.trans hb)))
  let q₀ := s(Quotient.mk s (.inl u), Quotient.mk s (.inl v))
  let P₁k : Sym2 M₁.Vertex → Prop := fun p ↦ p = s(u, v) ∨
    ∀ a b, s(a, b) = p → s(Quotient.mk s (.inl a), Quotient.mk s (.inl b)) ≠ q₀
  let P₂k : Sym2 M₂.Vertex → Prop := fun p ↦
    ∀ a b, s(a, b) = p → s(Quotient.mk s (.inr a), Quotient.mk s (.inr b)) ≠ q₀
  let Q₁ := M₁.deleteEdges P₁k; let Q₂ := M₂.deleteEdges P₂k; let N₁ := Q₁.contractEdge u v
  let eqv_con := sumQuotientContractEquiv Q₁ Q₂ u v s _
    (series_lift_eq (F₁ := N₁) (F₂ := Q₂) _ (fun i ↦ congrArg (contractProj _) (sSound _ _ i)))
    (series_lift_eq (F₁ := M₁) (F₂ := M₂) _ (fun i ↦ sSound _ _ i))
  obtain ⟨eN0, he_inl, hN₁, hN₂⟩ := sumQuotient_contract_left M₁ M₂ s
    (fun i ↦ Quotient.mk s (.inl (M₁.inLabel i)))
    (fun j ↦ Quotient.mk s (.inr (M₂.outLabel j))) u v huv hne₀ P₁k P₂k
    rfl rfl (seriesSetoid N₁ Q₂)
    (fun i ↦ Quotient.mk _ (.inl (N₁.inLabel i))) (fun j ↦ Quotient.mk _ (.inr (Q₂.outLabel j)))
    eqv_con (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  let eN := (contractEdgeIsoOfEq M (by rw [ha, hb])).trans eN0
  let π := contractProj s(u₀.1, v₀.1); let πD := contractProj s(u₀, v₀)
  let T₀ : Set (M.contractEdge u₀.1 v₀.1).Vertex := π '' T
  have hπ_notT : ∀ z ∉ T, π z ∉ T₀ := fun z hz ⟨w, hwT, hw⟩ ↦
    (contractProj_eq_iff.mp hw).elim (fun h ↦ hz (h ▸ hwT)) fun hp ↦
      (Sym2.eq_iff.mp hp).elim (fun ⟨h1, _⟩ ↦ u₀.2 (h1 ▸ hwT)) (fun ⟨h1, _⟩ ↦ v₀.2 (h1 ▸ hwT))
  have hT₀ : NoLabel (M.contractEdge u₀.1 v₀.1) T₀ := fun _ ⟨z, hz, hw⟩ ↦
    ⟨fun ⟨i, hi⟩ ↦ hπ_notT (M.inLabel i) (fun h ↦ (hT _ h).1 ⟨i, rfl⟩) ⟨z, hz, hw.trans hi.symm⟩,
     fun ⟨j, hj⟩ ↦ hπ_notT (M.outLabel j) (fun h ↦ (hT _ h).2 ⟨j, rfl⟩) ⟨z, hz, hw.trans hj.symm⟩⟩
  have hπD_eq (x y : D.Vertex) : πD x = πD y ↔ π x.1 = π y.1 := by
    simp only [πD, π, contractProj_eq_iff, Sym2.eq_iff]
    exact or_congr ⟨congrArg Subtype.val, Subtype.ext⟩
      ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
        (fun ⟨h1, h2⟩ ↦ .inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩),
       fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
        (fun ⟨h1, h2⟩ ↦ .inr ⟨Subtype.ext h1, Subtype.ext h2⟩)⟩
  let eDC : (D.contractEdge u₀ v₀).Iso ((M.contractEdge u₀.1 v₀.1).deleteUnlabelledSet T₀ hT₀) :=
    ⟨⟨Quotient.lift (fun x ↦ ⟨π x.1, hπ_notT x.1 x.2⟩) fun _ _ hxy ↦
        Subtype.ext ((hπD_eq _ _).mp (Quotient.sound hxy)),
      fun ⟨q, hq⟩ ↦ πD ⟨Quotient.out q, fun hwT ↦ hq ⟨Quotient.out q, hwT, Quotient.out_eq q⟩⟩,
      fun q ↦ Quotient.inductionOn q fun _ ↦ (hπD_eq _ _).mpr (Quotient.out_eq _),
      fun ⟨q, _⟩ ↦ Subtype.ext (Quotient.out_eq q)⟩,
     @fun a b ↦ Quotient.inductionOn₂ a b fun ⟨_, _⟩ ⟨_, _⟩ ↦
      ⟨fun ⟨p, q, hp, hq, hMp, hns⟩ ↦ ⟨⟨p, fun hpT ↦ (hTiso p hpT).1 q hMp⟩,
        ⟨q, fun hqT ↦ (hTiso q hqT).1 p (M.graph.symm hMp)⟩, (hπD_eq _ _).mpr hp,
        (hπD_eq _ _).mpr hq, hMp, fun hp' ↦ hns (congrArg (Sym2.map Subtype.val) hp')⟩,
       fun ⟨x', y', hx', hy', hDx, hns⟩ ↦ ⟨x'.1, y'.1, (hπD_eq _ _).mp hx', (hπD_eq _ _).mp hy',
        hDx, fun hp' ↦ hns (Sym2.map.injective Subtype.val_injective hp')⟩⟩,
     fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  let T' := eN.toEquiv '' T₀
  have hT' : NoLabel (N₁.series Q₂) T' := fun _ ⟨w, hw, hzw⟩ ↦
    ⟨fun ⟨i, hi⟩ ↦ (hT₀ w hw).1 ⟨i, eN.toEquiv.injective ((eN.map_inLabel' i).trans
        (hi.trans hzw.symm))⟩,
     fun ⟨j, hj⟩ ↦ (hT₀ w hw).2 ⟨j, eN.toEquiv.injective ((eN.map_outLabel' j).trans
        (hj.trans hzw.symm))⟩⟩
  refine ⟨N₁, Q₂, T', hT', ⟨eDC.trans (delUnlabSetLiftIso T₀ hT₀ T' hT' eN
    (fun z ↦ ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨_, hw, h⟩ ↦ eN.toEquiv.injective h ▸ hw⟩))⟩,
    hN₁, hN₂, ?_⟩
  rintro _ ⟨_, ⟨z, hz, hzw⟩, rfl⟩; obtain ⟨hiso_z, i, hiz⟩ := hTiso z hz
  refine ⟨fun w hw ↦ ?_, i, ?_⟩
  · obtain ⟨w', rfl⟩ := eN.toEquiv.surjective w
    obtain ⟨p, q, hp, _, hMp, _⟩ := hzw.symm ▸ eN.map_adj_iff'.mp hw
    have hpeq : p = z := (contractProj_eq_iff.mp hp.symm).elim Eq.symm fun hp' ↦
      (Sym2.eq_iff.mp hp').elim (fun ⟨h1, _⟩ ↦ absurd (h1 ▸ hz) u₀.2)
        (fun ⟨h1, _⟩ ↦ absurd (h1 ▸ hz) v₀.2)
    exact hiso_z q (hpeq ▸ hMp)
  · have hcon : (contractEdgeIsoOfEq M (by rw [ha, hb])).toEquiv (π z) = contractProj q₀ z := by
      obtain ⟨_, rfl⟩ := Quotient.exists_rep z; rfl
    have htr : eN.toEquiv (π z) = eN0.toEquiv ((contractEdgeIsoOfEq M (by rw [ha, hb])).toEquiv
      (π z)) := rfl
    rw [← hzw, htr, hcon, hiz, he_inl]; rfl

private lemma exists_series_step_delUnlab_glue {k l m : ℕ}
    {M₁ : BilabelledGraph k l} {M₂ : BilabelledGraph l m}
    (T : Set (M₁.series M₂).Vertex) (hT : NoLabel (M₁.series M₂) T) (hTiso : IsolatedGlue M₁ M₂ T)
    (v₀ : ((M₁.series M₂).deleteUnlabelledSet T hT).Vertex)
    (hv₀ : v₀ ∉ Set.range ((M₁.series M₂).deleteUnlabelledSet T hT).inLabel ∧
      v₀ ∉ Set.range ((M₁.series M₂).deleteUnlabelledSet T hT).outLabel) (i₀ : Fin l)
    (hi₀ : Quotient.mk (seriesSetoid M₁ M₂) (.inl (M₁.outLabel i₀)) = v₀.1) :
    ∃ (N₁ : BilabelledGraph k l) (N₂ : BilabelledGraph l m)
      (T' : Set (N₁.series N₂).Vertex) (hT' : NoLabel (N₁.series N₂) T'),
      Nonempty (((M₁.series M₂).deleteUnlabelledSet T hT |>.deleteUnlabelled v₀ hv₀).Iso
        ((N₁.series N₂).deleteUnlabelledSet T' hT')) ∧
      N₁.IsMinor M₁ ∧ N₂.IsMinor M₂ ∧ IsolatedGlue N₁ N₂ T' := by
  let s := seriesSetoid M₁ M₂
  let P₁' : Sym2 M₁.Vertex → Prop := fun p ↦ ∀ a b, s(a, b) = p →
    Quotient.mk s (.inl a) ≠ v₀.1 ∧ Quotient.mk s (.inl b) ≠ v₀.1
  let P₂' : Sym2 M₂.Vertex → Prop := fun p ↦ ∀ a b, s(a, b) = p →
    Quotient.mk s (.inr a) ≠ v₀.1 ∧ Quotient.mk s (.inr b) ≠ v₀.1
  let N₁ := M₁.deleteEdges P₁'; let N₂ := M₂.deleteEdges P₂'; let T' := insert v₀.1 T
  have hT' : NoLabel (N₁.series N₂) T' := fun w hw ↦ hw.elim
    (fun heq ↦ heq ▸ ⟨fun ⟨i, hi⟩ ↦ hv₀.1 ⟨i, Subtype.ext hi⟩,
      fun ⟨j, hj⟩ ↦ hv₀.2 ⟨j, Subtype.ext hj⟩⟩) (hT w)
  have hP₁' (a b) := sym2_forall_iff (fun x y ↦ Quotient.mk s (.inl x) ≠ v₀.1 ∧
    Quotient.mk s (.inl y) ≠ v₀.1) (fun h ↦ h.symm) a b
  have hP₂' (a b) := sym2_forall_iff (fun x y ↦ Quotient.mk s (.inr x) ≠ v₀.1 ∧
    Quotient.mk s (.inr y) ≠ v₀.1) (fun h ↦ h.symm) a b
  let eV : (((M₁.series M₂).deleteUnlabelledSet T hT).deleteUnlabelled v₀ hv₀).Vertex ≃
      ((N₁.series N₂).deleteUnlabelledSet T' hT').Vertex :=
    ⟨fun ⟨⟨w, hwT⟩, hwv⟩ ↦ ⟨w, fun h ↦ h.elim (fun heq ↦ hwv (Subtype.ext heq)) hwT⟩,
     fun ⟨w, hwT'⟩ ↦ ⟨⟨w, fun hwT ↦ hwT' (.inr hwT)⟩,
       fun heq ↦ hwT' (.inl (congrArg Subtype.val heq))⟩, fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  refine ⟨N₁, N₂, T', hT', ⟨⟨eV, @fun ⟨⟨_, _⟩, hav⟩ ⟨⟨_, _⟩, hbv⟩ ↦
      ⟨fun ⟨p, q, hp, hq, hbr⟩ ↦ ⟨p, q, hp, hq, hbr.imp
          (fun ⟨x, y, hx, hy, h1, _⟩ ↦ ⟨x, y, hx, hy, h1⟩)
          (fun ⟨x, y, hx, hy, h2, _⟩ ↦ ⟨x, y, hx, hy, h2⟩)⟩,
        fun ⟨p, q, hp, hq, hbr⟩ ↦ ⟨p, q, hp, hq, hbr.imp
          (fun ⟨x, y, hx, hy, h1⟩ ↦ ⟨x, y, hx, hy, h1, (hP₁' x y).mpr
            ⟨fun h ↦ hav (Subtype.ext (((congrArg (Quotient.mk _) hx.symm).trans hp).symm.trans
                h)),
             fun h ↦ hbv (Subtype.ext (((congrArg (Quotient.mk _) hy.symm).trans hq).symm.trans
                h))⟩⟩)
          (fun ⟨x, y, hx, hy, h2⟩ ↦ ⟨x, y, hx, hy, h2, (hP₂' x y).mpr
            ⟨fun h ↦ hav (Subtype.ext (((congrArg (Quotient.mk _) hx.symm).trans hp).symm.trans
                h)),
             fun h ↦ hbv (Subtype.ext (((congrArg (Quotient.mk _) hy.symm).trans hq).symm.trans
                h))⟩⟩)⟩⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩⟩,
    BilabelledGraph.IsMinor.deleteEdges M₁ P₁', BilabelledGraph.IsMinor.deleteEdges M₂ P₂', ?_⟩
  rintro w (rfl | hw)
  · refine ⟨fun y ⟨p, q, hp, _, hbr⟩ ↦ ?_, i₀, hi₀.symm⟩
    rcases hbr with ⟨x, y', hx, _, _, hk⟩ | ⟨x, y', hx, _, _, hk⟩
    · exact ((hP₁' x y').mp hk).1 ((congrArg (Quotient.mk _) hx.symm).trans hp)
    · exact ((hP₂' x y').mp hk).1 ((congrArg (Quotient.mk _) hx.symm).trans hp)
  · obtain ⟨hw_iso, i, hi⟩ := hTiso w hw
    exact ⟨fun y ⟨p, q, hp, hq, hbr⟩ ↦ hw_iso y ⟨p, q, hp, hq, hbr.imp
      (fun ⟨x, y', hx, hy, h1, _⟩ ↦ ⟨x, y', hx, hy, h1⟩)
      (fun ⟨x, y', hx, hy, h2, _⟩ ↦ ⟨x, y', hx, hy, h2⟩)⟩, i, hi⟩

private lemma exists_series_step_delUnlab_left {k l m : ℕ}
    {M₁ : BilabelledGraph k l} {M₂ : BilabelledGraph l m}
    (T : Set (M₁.series M₂).Vertex) (hT : NoLabel (M₁.series M₂) T) (hTiso : IsolatedGlue M₁ M₂ T)
    (v₀ : ((M₁.series M₂).deleteUnlabelledSet T hT).Vertex)
    (hv₀ : v₀ ∉ Set.range ((M₁.series M₂).deleteUnlabelledSet T hT).inLabel ∧
      v₀ ∉ Set.range ((M₁.series M₂).deleteUnlabelledSet T hT).outLabel)
    {v : M₁.Vertex} (hv_rep : Quotient.mk (seriesSetoid M₁ M₂) (.inl v) = v₀.1)
    (hout : v ∉ Set.range M₁.outLabel) :
    ∃ (N₁ : BilabelledGraph k l) (N₂ : BilabelledGraph l m)
      (T' : Set (N₁.series N₂).Vertex) (hT' : NoLabel (N₁.series N₂) T'),
      Nonempty (((M₁.series M₂).deleteUnlabelledSet T hT |>.deleteUnlabelled v₀ hv₀).Iso
        ((N₁.series N₂).deleteUnlabelledSet T' hT')) ∧
      N₁.IsMinor M₁ ∧ N₂.IsMinor M₂ ∧ IsolatedGlue N₁ N₂ T' := by
  classical
  let M := M₁.series M₂; let D := M.deleteUnlabelledSet T hT
  have hv : v ∉ Set.range M₁.inLabel ∧ v ∉ Set.range M₁.outLabel :=
    ⟨fun ⟨i, hi⟩ ↦ hv₀.1 ⟨i, Subtype.ext ((congrArg
        (fun z : M₁.Vertex ↦ Quotient.mk (seriesSetoid M₁ M₂) (.inl z)) hi).trans hv_rep)⟩, hout⟩
  let N₁ := M₁.deleteUnlabelled v hv; let eN := seriesDelUnlabLeftIso M₁ M₂ v hv
  let T' : Set (N₁.series M₂).Vertex := {w | (eN.toEquiv w).1 ∈ T}
  have hT' : NoLabel (N₁.series M₂) T' := fun w hw ↦
    ⟨fun ⟨i, hi⟩ ↦ (hT _ hw).1 ⟨i, congrArg Subtype.val ((eN.map_inLabel' i).symm.trans
        (congrArg eN.toEquiv hi))⟩,
     fun ⟨j, hj⟩ ↦ (hT _ hw).2 ⟨j, congrArg Subtype.val ((eN.map_outLabel' j).symm.trans
        (congrArg eN.toEquiv hj))⟩⟩
  let T₀ : Set (M.deleteUnlabelled _ (series_delUnlab_hv₀ M₁ M₂ v hv)).Vertex := {x | x.1 ∈ T}
  have hT₀ : NoLabel (M.deleteUnlabelled _ (series_delUnlab_hv₀ M₁ M₂ v hv)) T₀ := fun x hx ↦
    ⟨fun ⟨i, hi⟩ ↦ (hT _ hx).1 ⟨i, congrArg Subtype.val hi⟩,
     fun ⟨j, hj⟩ ↦ (hT _ hx).2 ⟨j, congrArg Subtype.val hj⟩⟩
  let eD0 : (D.deleteUnlabelled v₀ hv₀).Iso
      ((M.deleteUnlabelled _ (series_delUnlab_hv₀ M₁ M₂ v hv)).deleteUnlabelledSet T₀ hT₀) :=
    ⟨⟨fun ⟨⟨w, hwT⟩, hwv⟩ ↦ ⟨⟨w, fun h ↦ hwv (Subtype.ext (h.trans hv_rep))⟩, hwT⟩,
      fun ⟨⟨w, hwv⟩, hwT⟩ ↦ ⟨⟨w, hwT⟩, fun h ↦ hwv ((congrArg Subtype.val h).trans hv_rep.symm)⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩,
     fun {_ _} ↦ Iff.rfl, fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  refine ⟨N₁, M₂, T', hT', ⟨eD0.trans (delUnlabSetLiftIso T₀ hT₀ T' hT' eN.symm fun x ↦ by
      change x.1 ∈ T ↔ (eN.toEquiv (eN.toEquiv.symm x)).1 ∈ T
      rw [eN.toEquiv.apply_symm_apply])⟩,
    Relation.ReflTransGen.single (.deleteUnlabelled v hv), .refl _, fun w hw ↦ ?_⟩
  obtain ⟨hw_iso, i, hi⟩ := hTiso (eN.toEquiv w).1 hw
  refine ⟨fun y hy ↦ hw_iso (eN.toEquiv y).1 (eN.map_adj_iff'.mpr hy), i, ?_⟩
  have heN_out : (eN.toEquiv (Quotient.mk (seriesSetoid N₁ M₂) (.inl (N₁.outLabel i)))).1 =
      Quotient.mk (seriesSetoid M₁ M₂) (.inl (M₁.outLabel i)) := rfl
  exact eN.toEquiv.injective (Subtype.ext (heN_out.trans hi.symm).symm)

private lemma series_swap_lift {k l m : ℕ}
    {M₁ : BilabelledGraph k l} {M₂ : BilabelledGraph l m}
    {T : Set (M₁.series M₂).Vertex} (hT : NoLabel (M₁.series M₂) T) (hTiso : IsolatedGlue M₁ M₂ T)
    {K : BilabelledGraph k m}
    (hStep : ∀ (Ts : Set (M₂.swap.series M₁.swap).Vertex)
      (hTs : NoLabel (M₂.swap.series M₁.swap) Ts), IsolatedGlue M₂.swap M₁.swap Ts →
      ∀ eD : ((M₁.series M₂).deleteUnlabelledSet T hT).swap.Iso
          ((M₂.swap.series M₁.swap).deleteUnlabelledSet Ts hTs),
      (∀ x, (eD.toEquiv x).1 = (series_swap_iso M₁ M₂).toEquiv x.1) →
      ∃ (N₂s : BilabelledGraph m l) (N₁s : BilabelledGraph l k)
        (T's : Set (N₂s.series N₁s).Vertex) (hT's : NoLabel (N₂s.series N₁s) T's),
        Nonempty (K.swap.Iso ((N₂s.series N₁s).deleteUnlabelledSet T's hT's)) ∧
        N₂s.IsMinor M₂.swap ∧ N₁s.IsMinor M₁.swap ∧ IsolatedGlue N₂s N₁s T's) :
    ∃ (N₁ : BilabelledGraph k l) (N₂ : BilabelledGraph l m)
      (T' : Set (N₁.series N₂).Vertex) (hT' : NoLabel (N₁.series N₂) T'),
      Nonempty (K.Iso ((N₁.series N₂).deleteUnlabelledSet T' hT')) ∧
      N₁.IsMinor M₁ ∧ N₂.IsMinor M₂ ∧ IsolatedGlue N₁ N₂ T' := by
  let es := series_swap_iso M₁ M₂; let Ts := es.toEquiv '' T
  have hTs : NoLabel (M₂.swap.series M₁.swap) Ts := fun _ ⟨z, hz, hzw⟩ ↦
    ⟨fun ⟨i, hi⟩ ↦ (hT z hz).2 ⟨i, es.toEquiv.injective ((es.map_inLabel' i).trans
        (hi.trans hzw.symm))⟩,
     fun ⟨j, hj⟩ ↦ (hT z hz).1 ⟨j, es.toEquiv.injective ((es.map_outLabel' j).trans
        (hj.trans hzw.symm))⟩⟩
  have hTsiso : IsolatedGlue M₂.swap M₁.swap Ts := fun _ ⟨z, hz, hz_eq⟩ ↦ by
    obtain ⟨hz_iso, i, rfl⟩ := hTiso z hz
    exact ⟨fun y hy ↦ hz_iso (es.toEquiv.symm y) (es.map_adj_iff'.mp (by simpa [hz_eq] using hy)),
      i, hz_eq ▸ (sSound M₂.swap M₁.swap i).symm⟩
  let eD : ((M₁.series M₂).deleteUnlabelledSet T hT).swap.Iso
      ((M₂.swap.series M₁.swap).deleteUnlabelledSet Ts hTs) :=
    delUnlabSetLiftIso (M := (M₁.series M₂).swap) T (fun w hw ↦ ⟨(hT w hw).2, (hT w hw).1⟩)
      Ts hTs es (fun v ↦ ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨_, hw, h⟩ ↦ es.toEquiv.injective h ▸ hw⟩)
  obtain ⟨N₂s, N₁s, T's, hT's, ⟨eK⟩, hN₂s, hN₁s, hT'siso⟩ := hStep Ts hTs hTsiso eD (fun _ ↦ rfl)
  let N₁ := N₁s.swap; let N₂ := N₂s.swap; let he_sw := series_swap_iso N₁ N₂
  let T' : Set (N₁.series N₂).Vertex := he_sw.toEquiv ⁻¹' T's
  have hT' : NoLabel (N₁.series N₂) T' := fun _ hw ↦
    ⟨fun ⟨i, hi⟩ ↦
        (hT's _ hw).2 ⟨i, (he_sw.map_outLabel' i).symm.trans (congrArg he_sw.toEquiv hi)⟩,
     fun ⟨j, hj⟩ ↦
        (hT's _ hw).1 ⟨j, (he_sw.map_inLabel' j).symm.trans (congrArg he_sw.toEquiv hj)⟩⟩
  have he_del := delUnlabSetLiftIso (M := (N₁.series N₂).swap) T'
    (fun w hw ↦ ⟨(hT' w hw).2, (hT' w hw).1⟩) T's hT's he_sw (fun _ ↦ Iff.rfl)
  refine ⟨N₁, N₂, T', hT', ⟨swapIso (eK.trans he_del.symm)⟩,
    isMinor_swap_of_isMinor hN₁s, isMinor_swap_of_isMinor hN₂s, fun w hw ↦ ?_⟩
  obtain ⟨hw_iso, i, hi⟩ := hT'siso (he_sw.toEquiv w) hw
  exact ⟨fun y hy ↦ hw_iso (he_sw.toEquiv y) (he_sw.map_adj_iff'.mpr hy), i,
    he_sw.toEquiv.injective (hi.trans (sSound N₂s N₁s i))⟩

/-- Lemma `lem:mpl` (2): every bilabelled minor of `P₁ · P₂` decomposes up to isomorphism as
`(M₁ · M₂).deleteUnlabelledSet T hT`, where `M₁ ≤ P₁`, `M₂ ≤ P₂`, and `T` consists of isolated
unlabelled glued vertices of `M₁ · M₂`. -/
theorem exists_series_iso_of_isMinor_series {k l m : ℕ}
    {K : BilabelledGraph k m} {P₁ : BilabelledGraph k l} {P₂ : BilabelledGraph l m}
    (hKP : K.IsMinor (P₁.series P₂)) :
    ∃ (M₁ : BilabelledGraph k l) (M₂ : BilabelledGraph l m)
      (T : Set (M₁.series M₂).Vertex)
      (hT : ∀ v ∈ T, v ∉ Set.range (M₁.series M₂).inLabel ∧
        v ∉ Set.range (M₁.series M₂).outLabel),
      Nonempty (K.Iso ((M₁.series M₂).deleteUnlabelledSet T hT)) ∧
      M₁.IsMinor P₁ ∧ M₂.IsMinor P₂ ∧
      (∀ v ∈ T, (∀ w, ¬ (M₁.series M₂).graph.adj v w) ∧
        ∃ i : Fin l, v = Quotient.mk (seriesSetoid M₁ M₂) (.inl (M₁.outLabel i))) := by
  classical
  induction hKP using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨P₁, P₂, ∅, fun _ h ↦ h.elim, ⟨⟨(Equiv.subtypeUnivEquiv (fun _ h ↦ h.elim)).symm,
      fun {_ _} ↦ Iff.rfl, fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩⟩,
      .refl _, .refl _, fun _ h ↦ h.elim⟩
  | @head A B hstep _ ih =>
    obtain ⟨M₁, M₂, T, hT, ⟨eB⟩, hM₁, hM₂, hTiso⟩ := ih
    obtain ⟨G', ⟨eA⟩, hcase⟩ := exists_step_across_iso hstep eB
    let M := M₁.series M₂; let D := M.deleteUnlabelledSet T hT
    rcases hcase with ⟨⟨eG⟩⟩ | ⟨u₀, v₀, hne, hadj, rfl⟩ | ⟨u₀, v₀, _, rfl⟩ | ⟨v₀, hv₀, rfl⟩
    · exact ⟨M₁, M₂, T, hT, ⟨eA.trans eG⟩, hM₁, hM₂, hTiso⟩
    · rcases hadj with ⟨a, b, ha, hb, ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩⟩
      · obtain ⟨N₁, N₂, T', hT', ⟨eIso⟩, hN₁, hN₂, hT'iso⟩ :=
          exists_series_step_contract_left T hT hTiso u₀ v₀ hne ha hb huv
        exact ⟨N₁, N₂, T', hT', ⟨eA.trans eIso⟩, hN₁.trans hM₁, hN₂.trans hM₂, hT'iso⟩
      · obtain ⟨N₁, N₂, T', hT', ⟨eIso⟩, hN₁, hN₂, hT'iso⟩ :=
          series_swap_lift hT hTiso (K := A) fun Ts hTs hTsiso eD heD ↦ by
            obtain ⟨N₂s, N₁s, T's, hT's, ⟨eIso⟩, hN₂s, hN₁s, hT'siso⟩ :=
              exists_series_step_contract_left Ts hTs hTsiso (eD.toEquiv u₀) (eD.toEquiv v₀)
                (eD.toEquiv.injective.ne hne)
                (show Quotient.mk (seriesSetoid M₂.swap M₁.swap) (.inl u) = (eD.toEquiv u₀).1 from
                  (congrArg (series_swap_iso M₁ M₂).toEquiv ha).trans (heD u₀).symm)
                (show Quotient.mk (seriesSetoid M₂.swap M₁.swap) (.inl v) = (eD.toEquiv v₀).1 from
                  (congrArg (series_swap_iso M₁ M₂).toEquiv hb).trans (heD v₀).symm) huv
            exact ⟨N₂s, N₁s, T's, hT's,
              ⟨(swapIso eA).trans ((contractEdgeIsoOfSym2Map eD rfl).trans eIso)⟩,
              hN₂s, hN₁s, hT'siso⟩
        exact ⟨N₁, N₂, T', hT', ⟨eIso⟩, hN₁.trans hM₁, hN₂.trans hM₂, hT'iso⟩
    · let s := seriesSetoid M₁ M₂
      let P₁' : Sym2 M₁.Vertex → Prop := fun p ↦
        ∀ a b, s(a, b) = p → s(Quotient.mk s (.inl a), Quotient.mk s (.inl b)) ≠ s(u₀.1, v₀.1)
      let P₂' : Sym2 M₂.Vertex → Prop := fun p ↦
        ∀ a b, s(a, b) = p → s(Quotient.mk s (.inr a), Quotient.mk s (.inr b)) ≠ s(u₀.1, v₀.1)
      let N₁ := M₁.deleteEdges P₁'; let N₂ := M₂.deleteEdges P₂'
      let eM : (M.deleteEdge u₀.1 v₀.1).Iso (N₁.series N₂) := sumQuotientDeleteEdgeIso M₁ M₂ s
        (fun i ↦ Quotient.mk s (.inl (M₁.inLabel i)))
        (fun j ↦ Quotient.mk s (.inr (M₂.outLabel j))) u₀.1 v₀.1
      have eDdel : (D.deleteEdge u₀ v₀).Iso ((M.deleteEdge u₀.1 v₀.1).deleteUnlabelledSet T hT) :=
        ⟨Equiv.refl _, @fun _ _ ↦ and_congr Iff.rfl (not_congr
          ((Sym2.map.injective Subtype.val_injective).eq_iff (a := s(_, _)) (b := s(u₀, v₀)))),
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      refine ⟨N₁, N₂, T, hT, ⟨eA.trans (eDdel.trans (delUnlabSetLiftIso
          (M := M.deleteEdge u₀.1 v₀.1) (N := N₁.series N₂) T hT T hT eM (fun _ ↦ Iff.rfl)))⟩,
        (BilabelledGraph.IsMinor.deleteEdges M₁ P₁').trans hM₁,
        (BilabelledGraph.IsMinor.deleteEdges M₂ P₂').trans hM₂, fun w hw ↦ ?_⟩
      obtain ⟨hw_iso, i, hi⟩ := hTiso w hw
      exact ⟨fun y hy ↦ hw_iso y ((eM.map_adj_iff' (a := w) (b := y)).mp hy).1, i, hi⟩
    · obtain ⟨v | v, hv_rep⟩ := Quotient.exists_rep v₀.1
      · by_cases hout : v ∈ Set.range M₁.outLabel
        · obtain ⟨i₀, rfl⟩ := hout
          obtain ⟨N₁, N₂, T', hT', ⟨eIso⟩, hN₁, hN₂, hT'iso⟩ :=
            exists_series_step_delUnlab_glue T hT hTiso v₀ hv₀ i₀ hv_rep
          exact ⟨N₁, N₂, T', hT', ⟨eA.trans eIso⟩, hN₁.trans hM₁, hN₂.trans hM₂, hT'iso⟩
        · obtain ⟨N₁, N₂, T', hT', ⟨eIso⟩, hN₁, hN₂, hT'iso⟩ :=
            exists_series_step_delUnlab_left T hT hTiso v₀ hv₀ hv_rep hout
          exact ⟨N₁, N₂, T', hT', ⟨eA.trans eIso⟩, hN₁.trans hM₁, hN₂.trans hM₂, hT'iso⟩
      · by_cases hin : v ∈ Set.range M₂.inLabel
        · obtain ⟨i₀, rfl⟩ := hin
          obtain ⟨N₁, N₂, T', hT', ⟨eIso⟩, hN₁, hN₂, hT'iso⟩ :=
            exists_series_step_delUnlab_glue T hT hTiso v₀ hv₀ i₀ ((sSound M₁ M₂ i₀).trans hv_rep)
          exact ⟨N₁, N₂, T', hT', ⟨eA.trans eIso⟩, hN₁.trans hM₁, hN₂.trans hM₂, hT'iso⟩
        · obtain ⟨N₁, N₂, T', hT', ⟨eIso⟩, hN₁, hN₂, hT'iso⟩ :=
            series_swap_lift hT hTiso (K := A) fun Ts hTs hTsiso eD heD ↦ by
              have hv₀s : eD.toEquiv v₀ ∉ Set.range
                    ((M₂.swap.series M₁.swap).deleteUnlabelledSet Ts hTs).inLabel ∧
                  eD.toEquiv v₀ ∉ Set.range
                    ((M₂.swap.series M₁.swap).deleteUnlabelledSet Ts hTs).outLabel :=
                ⟨fun ⟨i, hi⟩ ↦ hv₀.2 ⟨i, eD.toEquiv.injective ((eD.map_inLabel' i).trans hi)⟩,
                 fun ⟨j, hj⟩ ↦ hv₀.1 ⟨j, eD.toEquiv.injective ((eD.map_outLabel' j).trans hj)⟩⟩
              obtain ⟨N₂s, N₁s, T's, hT's, ⟨eIso⟩, hN₂s, hN₁s, hT'siso⟩ :=
                exists_series_step_delUnlab_left Ts hTs hTsiso (eD.toEquiv v₀) hv₀s
                  (show Quotient.mk (seriesSetoid M₂.swap M₁.swap) (.inl v) =
                      (eD.toEquiv v₀).1 from
                    (congrArg (series_swap_iso M₁ M₂).toEquiv hv_rep).trans (heD v₀).symm) hin
              have hDsw := delUnlabIsoOfIso eD
                (show v₀ ∉ Set.range D.swap.inLabel ∧ v₀ ∉ Set.range D.swap.outLabel from
                  ⟨hv₀.2, hv₀.1⟩) hv₀s rfl
              exact ⟨N₂s, N₁s, T's, hT's, ⟨(swapIso eA).trans (hDsw.trans eIso)⟩,
                hN₂s, hN₁s, hT'siso⟩
          exact ⟨N₁, N₂, T', hT', ⟨eIso⟩, hN₁.trans hM₁, hN₂.trans hM₂, hT'iso⟩

end SeriesMinors

section BilabelledClosure

open BilabelledGraph (parallelSetoid seriesSetoid deleteUnlabelledSet)

/-- Label vertex at index `k : Fin (2 * t)` combining in-labels and out-labels. -/
@[expose] noncomputable def labelAt {t : ℕ} (B : BilabelledGraph t t) (k : Fin (2 * t)) :
    B.Vertex :=
  concatTuple B.inLabel B.outLabel k

lemma mem_label_iff_exists_labelAt {t : ℕ} (B : BilabelledGraph t t) (x : B.Vertex) :
    (x ∈ Set.range B.inLabel ∪ Set.range B.outLabel) ↔ ∃ k : Fin (2 * t), labelAt B k = x := by
  constructor
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨joinFin t (.inl i), concatTuple_inl B.inLabel B.outLabel i⟩
    · exact ⟨joinFin t (.inr j), concatTuple_inr B.inLabel B.outLabel j⟩
  · rintro ⟨k, rfl⟩
    rcases h : (joinFin t).symm k with i | j
    · refine .inl ⟨i, ?_⟩
      dsimp only [labelAt]
      rw [(Equiv.symm_apply_eq (joinFin t)).mp h, concatTuple_inl]
    · refine .inr ⟨j, ?_⟩
      dsimp only [labelAt]
      rw [(Equiv.symm_apply_eq (joinFin t)).mp h, concatTuple_inr]

lemma parallel_atomicI_glue_data {t : ℕ} (B : BilabelledGraph t t)
    (idx₁ idx₂ : Fin (2 * t)) :
    let I₀ := atomicI t idx₁ idx₂; let B' := I₀.parallel B
    let π : B.Vertex → B'.Vertex := fun x ↦ Quotient.mk (parallelSetoid I₀ B) (.inr x)
    let u₀ := labelAt B idx₁; let v₀ := labelAt B idx₂
    ∃ eqv : B'.Vertex ≃ Quotient (edgeSetoid s(u₀, v₀)),
      π u₀ = π v₀ ∧
      (∀ x : B.Vertex, eqv (π x) = contractProj s(u₀, v₀) x) ∧
      (∀ i : Fin t, B'.inLabel i = π (B.inLabel i)) ∧
      (∀ j : Fin t, B'.outLabel j = π (B.outLabel j)) := by
  intro I₀ B' π u₀ v₀
  let toCE := Quotient (edgeSetoid s(u₀, v₀))
  let mapAt : Fin (2 * t) → toCE := fun k ↦ contractProj s(u₀, v₀) (labelAt B k)
  have hmapAt : ∀ a b, (atomicISetoid t idx₁ idx₂).r a b → mapAt a = mapAt b := fun a b hab ↦ by
    change Relation.EqvGen _ a b at hab
    induction hab with
    | rel _ _ r =>
      rcases r with ⟨rfl, rfl⟩
      exact Quotient.sound (.inr rfl)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  let mapB'Raw : I₀.Vertex ⊕ B.Vertex → toCE
    | .inl z => Quotient.lift mapAt hmapAt z
    | .inr x => contractProj s(u₀, v₀) x
  have hmapB' : ∀ a b, (parallelSetoid I₀ B).r a b → mapB'Raw a = mapB'Raw b :=
    parallel_lift_eq _ (fun p ↦ by
      change Quotient.lift mapAt hmapAt (Quotient.mk _ (joinFin t (.inl p))) = _
      rw [Quotient.lift_mk]; simp [mapAt, labelAt, concatTuple_inl]; rfl)
      (fun q ↦ by
        change Quotient.lift mapAt hmapAt (Quotient.mk _ (joinFin t (.inr q))) = _
        rw [Quotient.lift_mk]; simp [mapAt, labelAt, concatTuple_inr]; rfl)
  let σ : B'.Vertex → toCE := Quotient.lift mapB'Raw hmapB'
  have hI_eq : Quotient.mk (atomicISetoid t idx₁ idx₂) idx₁ =
      Quotient.mk (atomicISetoid t idx₁ idx₂) idx₂ :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)
  have hmk (k : Fin (2 * t)) :
      Quotient.mk (parallelSetoid I₀ B) (.inl (Quotient.mk (atomicISetoid t idx₁ idx₂) k)) =
        π (labelAt B k) := by
    rcases hk : (joinFin t).symm k with p | q
    · rw [(Equiv.symm_apply_eq (joinFin t)).mp hk]
      change Quotient.mk (parallelSetoid I₀ B) (.inl (I₀.inLabel p)) =
        π (concatTuple B.inLabel B.outLabel (joinFin t (.inl p)))
      rw [concatTuple_inl]; exact pSoundIn I₀ B p
    · rw [(Equiv.symm_apply_eq (joinFin t)).mp hk]
      change Quotient.mk (parallelSetoid I₀ B) (.inl (I₀.outLabel q)) =
        π (concatTuple B.inLabel B.outLabel (joinFin t (.inr q)))
      rw [concatTuple_inr]; exact pSoundOut I₀ B q
  have hπ_uv : π u₀ = π v₀ := by rw [← hmk idx₁, ← hmk idx₂, hI_eq]
  let eqv : B'.Vertex ≃ toCE :=
    { toFun := σ
      invFun := Quotient.lift π (edgeSetoid_lift_eq π hπ_uv)
      left_inv := fun q ↦ by
        refine Quotient.inductionOn q fun a ↦ ?_
        rcases a with c | x
        · refine Quotient.inductionOn c fun k ↦ ?_
          exact (hmk k).symm
        · rfl
      right_inv := fun q ↦ by refine Quotient.inductionOn q fun x ↦ rfl }
  exact ⟨eqv, hπ_uv, fun _ ↦ rfl, fun i ↦ pSoundIn I₀ B i, fun j ↦ pSoundOut I₀ B j⟩

private lemma series_parallel_atomicI_glue_data {t : ℕ} (ht : 1 ≤ t)
    (M₁ M₂ : BilabelledGraph t t) (i₀ : Fin t) :
    let idx₀ : Fin (2 * t) := joinFin t (.inl ⟨0, ht⟩)
    let I₀ := atomicI t idx₀ (joinFin t (.inr i₀))
    let M₁' := I₀.parallel M₁; let M := M₁.series M₂; let M' := M₁'.series M₂
    let g₀ : M.Vertex := Quotient.mk (seriesSetoid M₁ M₂) (.inl (M₁.inLabel ⟨0, ht⟩))
    let v₀ : M.Vertex := Quotient.mk (seriesSetoid M₁ M₂) (.inl (M₁.outLabel i₀))
    let πRaw : M₁.Vertex ⊕ M₂.Vertex → M'.Vertex :=
      Sum.elim (fun x ↦ Quotient.mk (seriesSetoid M₁' M₂)
        (.inl (Quotient.mk (parallelSetoid I₀ M₁) (.inr x))))
        (fun y ↦ Quotient.mk (seriesSetoid M₁' M₂) (.inr y))
    let π : M.Vertex → M'.Vertex := Quotient.lift πRaw (series_lift_eq _ fun i ↦
      (congrArg (fun z ↦ Quotient.mk (seriesSetoid M₁' M₂) (.inl z))
        (pSoundOut I₀ M₁ i).symm).trans (sSound M₁' M₂ i))
    ∃ eqv : M'.Vertex ≃ Quotient (edgeSetoid s(g₀, v₀)),
      π g₀ = π v₀ ∧
      (∀ z : M.Vertex, eqv (π z) = contractProj s(g₀, v₀) z) ∧
      (∀ i : Fin t, M'.inLabel i = π (M.inLabel i)) ∧
      (∀ j : Fin t, M'.outLabel j = π (M.outLabel j)) := by
  intro idx₀ I₀ M₁' M M' g₀ v₀ πRaw π
  have hI_eq : I₀.inLabel ⟨0, ht⟩ = I₀.outLabel i₀ :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)
  have hπ_gv : π g₀ = π v₀ :=
    congrArg (fun z ↦ Quotient.mk (seriesSetoid M₁' M₂) (.inl z))
      ((pSoundIn I₀ M₁ ⟨0, ht⟩).symm.trans ((congrArg (fun z ↦
        Quotient.mk (parallelSetoid I₀ M₁) (.inl z)) hI_eq).trans (pSoundOut I₀ M₁ i₀)))
  let toCE := Quotient (edgeSetoid s(g₀, v₀))
  let mapAt : Fin (2 * t) → toCE := fun k ↦ match (joinFin t).symm k with
    | .inl p => contractProj s(g₀, v₀) (Quotient.mk (seriesSetoid M₁ M₂) (.inl (M₁.inLabel p)))
    | .inr q => contractProj s(g₀, v₀) (Quotient.mk (seriesSetoid M₁ M₂) (.inl (M₁.outLabel q)))
  have hmapAt : ∀ a b, (atomicISetoid t idx₀ (joinFin t (.inr i₀))).r a b →
      mapAt a = mapAt b := fun a b hab ↦ by
    change Relation.EqvGen _ a b at hab
    induction hab with
    | rel _ _ r =>
      rcases r with ⟨rfl, rfl⟩
      simp only [mapAt, idx₀, Equiv.symm_apply_apply]
      exact Quotient.sound (s := edgeSetoid s(g₀, v₀)) (Or.inr rfl)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  let mapM₁'Raw : I₀.Vertex ⊕ M₁.Vertex → toCE
    | .inl z => Quotient.lift mapAt hmapAt z
    | .inr x => contractProj s(g₀, v₀) (Quotient.mk (seriesSetoid M₁ M₂) (.inl x))
  have hmapM₁' : ∀ a b, (parallelSetoid I₀ M₁).r a b → mapM₁'Raw a = mapM₁'Raw b :=
    parallel_lift_eq _ (fun p ↦ by simp [mapM₁'Raw, I₀, mapAt])
      (fun q ↦ by simp [mapM₁'Raw, I₀, mapAt])
  let mapM'Raw : M₁'.Vertex ⊕ M₂.Vertex → toCE
    | .inl z => Quotient.lift mapM₁'Raw hmapM₁' z
    | .inr y => contractProj s(g₀, v₀) (Quotient.mk (seriesSetoid M₁ M₂) (.inr y))
  have hmapM' : ∀ a b, (seriesSetoid M₁' M₂).r a b → mapM'Raw a = mapM'Raw b :=
    series_lift_eq _ fun i ↦ by
      change Quotient.lift mapM₁'Raw hmapM₁'
          (Quotient.mk (parallelSetoid I₀ M₁) (.inl (I₀.outLabel i))) =
        contractProj s(g₀, v₀) (Quotient.mk (seriesSetoid M₁ M₂) (.inr (M₂.inLabel i)))
      rw [Quotient.lift_mk]; dsimp only [mapM₁'Raw]
      change Quotient.lift mapAt hmapAt
          (Quotient.mk (atomicISetoid t idx₀ (joinFin t (.inr i₀))) (joinFin t (.inr i))) = _
      rw [Quotient.lift_mk]; simp only [mapAt, Equiv.symm_apply_apply]
      exact congrArg (contractProj s(g₀, v₀)) (sSound M₁ M₂ i)
  let σ : M'.Vertex → toCE := Quotient.lift mapM'Raw hmapM'
  have hσ_π (z : M.Vertex) : σ (π z) = contractProj s(g₀, v₀) z := by
    refine Quotient.inductionOn z fun a ↦ ?_; cases a <;> rfl
  let eqv : M'.Vertex ≃ toCE :=
    { toFun := σ
      invFun := Quotient.lift π (edgeSetoid_lift_eq π hπ_gv)
      left_inv := fun w ↦ by
        refine Quotient.inductionOn w fun a ↦ ?_
        rcases a with z | y
        · refine Quotient.inductionOn z fun b ↦ ?_
          rcases b with c | x
          · refine Quotient.inductionOn c fun k ↦ ?_
            have hσk : σ (Quotient.mk (seriesSetoid M₁' M₂) (.inl (Quotient.mk
                (parallelSetoid I₀ M₁) (.inl (Quotient.mk (atomicISetoid t idx₀
                  (joinFin t (.inr i₀))) k))))) = mapAt k := rfl
            change Quotient.lift π (edgeSetoid_lift_eq π hπ_gv) (σ _) = _
            rw [hσk]
            rcases hk : (joinFin t).symm k with p | q
            · have hk' : k = joinFin t (.inl p) := (Equiv.symm_apply_eq (joinFin t)).mp hk
              simp only [mapAt, hk]
              change π (Quotient.mk (seriesSetoid M₁ M₂) (.inl (M₁.inLabel p))) =
                Quotient.mk _ (.inl (Quotient.mk _ (.inl (Quotient.mk _ k))))
              rw [hk']
              exact congrArg (fun u ↦ Quotient.mk (seriesSetoid M₁' M₂) (.inl u))
                (pSoundIn I₀ M₁ p).symm
            · have hk' : k = joinFin t (.inr q) := (Equiv.symm_apply_eq (joinFin t)).mp hk
              simp only [mapAt, hk]
              change π (Quotient.mk (seriesSetoid M₁ M₂) (.inl (M₁.outLabel q))) =
                Quotient.mk _ (.inl (Quotient.mk _ (.inl (Quotient.mk _ k))))
              rw [hk']
              exact congrArg (fun u ↦ Quotient.mk (seriesSetoid M₁' M₂) (.inl u))
                (pSoundOut I₀ M₁ q).symm
          · rfl
        · rfl
      right_inv := fun q ↦ by refine Quotient.inductionOn q fun z ↦ hσ_π z }
  exact ⟨eqv, hπ_gv, hσ_π,
    fun i ↦ congrArg (fun u ↦ Quotient.mk (seriesSetoid M₁' M₂) (.inl u)) (pSoundIn I₀ M₁ i),
    fun _ ↦ rfl⟩

lemma contract_proj_inj_of_ne {V W : Type*} {π : V → W} {u₀ w₀ : V}
    (eqv : W ≃ Quotient (edgeSetoid s(u₀, w₀)))
    (heqv : ∀ x : V, eqv (π x) = contractProj s(u₀, w₀) x)
    {x y : V} (hx : x ≠ u₀) (hy : y ≠ u₀) (hxy : π x = π y) : x = y := by
  have hce : contractProj s(u₀, w₀) x = contractProj s(u₀, w₀) y := by
    rw [← heqv x, ← heqv y, hxy]
  rcases contractProj_eq_iff.mp hce with rfl | hp
  · rfl
  · rcases Sym2.eq_iff.mp hp with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact absurd rfl hx
    · exact absurd rfl hy

lemma contract_proj_surj {V W : Type*} {π : V → W} {u₀ w₀ : V}
    (eqv : W ≃ Quotient (edgeSetoid s(u₀, w₀)))
    (heqv : ∀ x : V, eqv (π x) = contractProj s(u₀, w₀) x) : Function.Surjective π := by
  intro q; obtain ⟨z, hz⟩ := Quotient.exists_rep (eqv q)
  exact ⟨z, eqv.injective ((heqv z).trans hz)⟩

lemma contract_proj_surj_ne {V W : Type*} {π : V → W} {u₀ w₀ : V}
    (hne : w₀ ≠ u₀) (hπ_eq : π u₀ = π w₀)
    (eqv : W ≃ Quotient (edgeSetoid s(u₀, w₀)))
    (heqv : ∀ x : V, eqv (π x) = contractProj s(u₀, w₀) x) (q : W) :
    ∃ x : V, x ≠ u₀ ∧ π x = q := by
  obtain ⟨x, rfl⟩ := contract_proj_surj eqv heqv q
  by_cases hxu : x = u₀
  · exact ⟨w₀, hne, hπ_eq.symm.trans (congrArg π hxu.symm)⟩
  · exact ⟨x, hxu, rfl⟩

lemma contract_proj_adj_iff_of_ne {V W : Type*} {R : V → V → Prop} {R' : W → W → Prop}
    {π : V → W} {u₀ w₀ : V} (eqv : W ≃ Quotient (edgeSetoid s(u₀, w₀)))
    (heqv : ∀ x : V, eqv (π x) = contractProj s(u₀, w₀) x)
    (hu₀ : ∀ y, ¬ R u₀ y) (hsym : ∀ {a b}, R a b → R b a)
    (hR' : ∀ a b : W, R' a b ↔ ∃ x y : V, π x = a ∧ π y = b ∧ R x y)
    {a b : V} (ha : a ≠ u₀) (hb : b ≠ u₀) : R' (π a) (π b) ↔ R a b := by
  constructor
  · intro h; obtain ⟨x, y, hx, hy, hxy⟩ := (hR' (π a) (π b)).mp h
    have hx_ne : x ≠ u₀ := fun h' ↦ hu₀ y (h' ▸ hxy)
    have hy_ne : y ≠ u₀ := fun h' ↦ hu₀ x (h' ▸ hsym hxy)
    rwa [← contract_proj_inj_of_ne eqv heqv hx_ne ha hx,
      ← contract_proj_inj_of_ne eqv heqv hy_ne hb hy]
  · intro hab; exact (hR' (π a) (π b)).mpr ⟨a, b, rfl, rfl, hab⟩

lemma parallel_atomicI_adj_rep {t : ℕ} (B : BilabelledGraph t t)
    (idx₁ idx₂ : Fin (2 * t)) (a b : (atomicI t idx₁ idx₂ |>.parallel B).Vertex) :
    let I₀ := atomicI t idx₁ idx₂
    let π : B.Vertex → (I₀.parallel B).Vertex := fun x ↦ Quotient.mk (parallelSetoid I₀ B) (.inr x)
    (I₀.parallel B).graph.adj a b ↔ ∃ x y : B.Vertex, π x = a ∧ π y = b ∧ B.graph.adj x y := by
  intro I₀ π
  refine ⟨fun ⟨_, _, hp, hq, hbr⟩ ↦ ?_, fun ⟨x, y, hx, hy, hxy⟩ ↦
    ⟨.inr x, .inr y, hx, hy, .inr ⟨x, y, rfl, rfl, hxy⟩⟩⟩
  rcases hbr with ⟨_, _, rfl, rfl, hI⟩ | ⟨x, y, rfl, rfl, hxy⟩
  · cases hI
  · exact ⟨x, y, hp, hq, hxy⟩

private lemma series_parallel_atomicI_adj_rep {t : ℕ} (ht : 1 ≤ t)
    (M₁ M₂ : BilabelledGraph t t) (i₀ : Fin t) :
    let idx₀ : Fin (2 * t) := joinFin t (.inl ⟨0, ht⟩)
    let I₀ := atomicI t idx₀ (joinFin t (.inr i₀))
    let M₁' := I₀.parallel M₁; let M := M₁.series M₂; let M' := M₁'.series M₂
    let qI : M₁.Vertex → M₁'.Vertex := fun x ↦ Quotient.mk (parallelSetoid I₀ M₁) (.inr x)
    let πRaw : M₁.Vertex ⊕ M₂.Vertex → M'.Vertex :=
      Sum.elim (fun x ↦ Quotient.mk (seriesSetoid M₁' M₂) (.inl (qI x)))
        (fun y ↦ Quotient.mk (seriesSetoid M₁' M₂) (.inr y))
    let π : M.Vertex → M'.Vertex := Quotient.lift πRaw (series_lift_eq _ fun i ↦
      (congrArg (fun z ↦ Quotient.mk (seriesSetoid M₁' M₂) (.inl z))
        (pSoundOut I₀ M₁ i).symm).trans (sSound M₁' M₂ i))
    ∀ a b : M'.Vertex,
      M'.graph.adj a b ↔ ∃ x y : M.Vertex, π x = a ∧ π y = b ∧ M.graph.adj x y := by
  intro idx₀ I₀ M₁' M M' qI πRaw π a b
  constructor
  · rintro ⟨_, _, hp, hq, ⟨u', v', rfl, rfl, h1⟩ | ⟨u', v', rfl, rfl, h2⟩⟩
    · obtain ⟨u, v, hu, hv, huv⟩ :=
        (parallel_atomicI_adj_rep M₁ idx₀ (joinFin t (.inr i₀)) u' v').mp h1
      exact ⟨Quotient.mk (seriesSetoid M₁ M₂) (.inl u), Quotient.mk (seriesSetoid M₁ M₂) (.inl v),
        (congrArg (fun z ↦ Quotient.mk (seriesSetoid M₁' M₂) (.inl z)) hu).trans hp,
        (congrArg (fun z ↦ Quotient.mk (seriesSetoid M₁' M₂) (.inl z)) hv).trans hq,
        ⟨.inl u, .inl v, rfl, rfl, .inl ⟨u, v, rfl, rfl, huv⟩⟩⟩
    · exact ⟨Quotient.mk (seriesSetoid M₁ M₂) (.inr u'),
        Quotient.mk (seriesSetoid M₁ M₂) (.inr v'),
        hp, hq, ⟨.inr u', .inr v', rfl, rfl, .inr ⟨u', v', rfl, rfl, h2⟩⟩⟩
  · rintro ⟨x, y, rfl, rfl, ⟨p, q, hp, hq, ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩⟩⟩
    · exact ⟨.inl (qI u), .inl (qI v), congrArg π hp, congrArg π hq,
        .inl ⟨qI u, qI v, rfl, rfl, ⟨.inr u, .inr v, rfl, rfl, .inr ⟨u, v, rfl, rfl, huv⟩⟩⟩⟩
    · exact ⟨.inr u, .inr v, congrArg π hp, congrArg π hq, .inr ⟨u, v, rfl, rfl, huv⟩⟩

private def edgeSetoid_equiv_of_eq {V : Type*} {p q : Sym2 V} (hpq : p = q) :
    Quotient (edgeSetoid p) ≃ Quotient (edgeSetoid q) where
  toFun := Quotient.lift (contractProj q) fun _ _ h ↦ Quotient.sound (hpq ▸ h)
  invFun := Quotient.lift (contractProj p) fun _ _ h ↦ Quotient.sound (hpq.symm ▸ h)
  left_inv z := Quotient.inductionOn z fun _ ↦ rfl
  right_inv z := Quotient.inductionOn z fun _ ↦ rfl

private lemma glue_atomicI_series_step {t : ℕ} (ht : 1 ≤ t)
    {M₁ M₂ : BilabelledGraph t t} (T : Set (M₁.series M₂).Vertex)
    (hT : NoLabel (M₁.series M₂) T) (hTiso : IsolatedGlue M₁ M₂ T)
    (v₀ : (M₁.series M₂).Vertex) (hv₀T : v₀ ∈ T) :
    let idx₀ : Fin (2 * t) := joinFin t (.inl ⟨0, ht⟩)
    let i₀ : Fin t := (hTiso v₀ hv₀T).2.choose
    let I₀ := atomicI t idx₀ (joinFin t (.inr i₀))
    let M₁' := I₀.parallel M₁
    ∃ (T' : Set (M₁'.series M₂).Vertex) (hT' : NoLabel (M₁'.series M₂) T'),
      Nonempty (((M₁.series M₂).deleteUnlabelledSet T hT).Iso
        ((M₁'.series M₂).deleteUnlabelledSet T' hT')) ∧
      IsolatedGlue M₁' M₂ T' ∧ T'.ncard < T.ncard := by
  classical
  intro idx₀ i₀ I₀ M₁'
  have hv₀_eq : v₀ = Quotient.mk (seriesSetoid M₁ M₂) (.inl (M₁.outLabel i₀)) :=
    (hTiso v₀ hv₀T).2.choose_spec
  let M := M₁.series M₂; let M' := M₁'.series M₂
  let g₀ : M.Vertex := Quotient.mk (seriesSetoid M₁ M₂) (.inl (M₁.inLabel ⟨0, ht⟩))
  have hg₀_ne_v₀ : g₀ ≠ v₀ := fun h ↦ (hT v₀ hv₀T).1 ⟨⟨0, ht⟩, h⟩
  let qI : M₁.Vertex → M₁'.Vertex := fun x ↦ Quotient.mk (parallelSetoid I₀ M₁) (.inr x)
  let πRaw : M₁.Vertex ⊕ M₂.Vertex → M'.Vertex :=
    Sum.elim (fun x ↦ Quotient.mk (seriesSetoid M₁' M₂) (.inl (qI x)))
      (fun y ↦ Quotient.mk (seriesSetoid M₁' M₂) (.inr y))
  let π : M.Vertex → M'.Vertex := Quotient.lift πRaw (series_lift_eq _ fun i ↦
    (congrArg (fun z ↦ Quotient.mk (seriesSetoid M₁' M₂) (.inl z))
      (pSoundOut I₀ M₁ i).symm).trans (sSound M₁' M₂ i))
  obtain ⟨eqv₀, hπ_gv, heqv₀, hπ_in, hπ_out⟩ := series_parallel_atomicI_glue_data ht M₁ M₂ i₀
  rw [← hv₀_eq] at hπ_gv
  have hsym : s(g₀, Quotient.mk (seriesSetoid M₁ M₂) (.inl (M₁.outLabel i₀))) = s(v₀, g₀) := by
    rw [← hv₀_eq, Sym2.eq_swap]
  let eqv₁ : M'.Vertex ≃ Quotient (edgeSetoid s(v₀, g₀)) :=
    eqv₀.trans (edgeSetoid_equiv_of_eq hsym)
  have heqv₁ (z : M.Vertex) : eqv₁ (π z) = contractProj s(v₀, g₀) z := by
    change (edgeSetoid_equiv_of_eq hsym) (eqv₀ (π z)) = contractProj s(v₀, g₀) z
    rw [heqv₀ z]; rfl
  have hπ_inj_of_ne {x y : M.Vertex} (hx : x ≠ v₀) (hy : y ≠ v₀) (hxy : π x = π y) : x = y :=
    contract_proj_inj_of_ne eqv₁ heqv₁ hx hy hxy
  let T' : Set M'.Vertex := π '' (T \ {v₀})
  have hπ_mem_T' {z : M.Vertex} (hz : z ≠ v₀) : π z ∈ T' ↔ z ∈ T :=
    ⟨fun ⟨w, ⟨hwT, hwne⟩, hw⟩ ↦ (hπ_inj_of_ne hwne hz hw) ▸ hwT, fun hzT ↦ ⟨z, ⟨hzT, hz⟩, rfl⟩⟩
  have hT' : NoLabel M' T' := fun _ ⟨z, ⟨hzT, hzne⟩, hw⟩ ↦
    ⟨fun ⟨i, hi⟩ ↦ (hT z hzT).1 ⟨i, hπ_inj_of_ne (fun h ↦ (hT v₀ hv₀T).1 ⟨i, h⟩) hzne
        ((hπ_in i).symm.trans (hi.trans hw.symm))⟩,
     fun ⟨j, hj⟩ ↦ (hT z hzT).2 ⟨j, hπ_inj_of_ne (fun h ↦ (hT v₀ hv₀T).2 ⟨j, h⟩) hzne
        ((hπ_out j).symm.trans (hj.trans hw.symm))⟩⟩
  have hex_rep : ∀ w : M'.Vertex, ∃ z : M.Vertex, z ≠ v₀ ∧ π z = w :=
    fun w ↦ contract_proj_surj_ne hg₀_ne_v₀ hπ_gv.symm eqv₁ heqv₁ w
  let hπ_bij : {z : M.Vertex // z ∉ T} ≃ {w : M'.Vertex // w ∉ T'} :=
    { toFun := fun ⟨z, hz⟩ ↦
        ⟨π z, fun hw ↦ hz ((hπ_mem_T' (fun h ↦ hz (by rw [h]; exact hv₀T))).mp hw)⟩
      invFun := fun ⟨w, hw⟩ ↦
        ⟨(hex_rep w).choose, fun hzT ↦ hw ⟨(hex_rep w).choose,
          ⟨hzT, (hex_rep w).choose_spec.1⟩, (hex_rep w).choose_spec.2⟩⟩
      left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (by
        have hne : z ≠ v₀ := fun h ↦ hz (by rw [h]; exact hv₀T)
        exact hπ_inj_of_ne (hex_rep (π z)).choose_spec.1 hne (hex_rep (π z)).choose_spec.2)
      right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (hex_rep w).choose_spec.2 }
  have hM'_adj {a b : M.Vertex} (ha : a ∉ T) (hb : b ∉ T) :
      M'.graph.adj (π a) (π b) ↔ M.graph.adj a b :=
    contract_proj_adj_iff_of_ne (R := M.graph.adj) (R' := M'.graph.adj) eqv₁ heqv₁
      (fun y hy ↦ (hTiso v₀ hv₀T).1 y hy) (fun h ↦ M.graph.symm h)
      (fun p q ↦ series_parallel_atomicI_adj_rep ht M₁ M₂ i₀ p q)
      (fun h ↦ ha (by rw [h]; exact hv₀T)) (fun h ↦ hb (by rw [h]; exact hv₀T))
  refine ⟨T', hT', ⟨⟨hπ_bij, @fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ hM'_adj ha hb,
    fun i ↦ Subtype.ext (hπ_in i).symm,
    fun j ↦ Subtype.ext (hπ_out j).symm⟩⟩,
    ?_, ?_⟩
  · rintro _ ⟨z, ⟨hzT, hzne⟩, rfl⟩; obtain ⟨hz_iso, i, rfl⟩ := hTiso z hzT
    refine ⟨fun w hw ↦ ?_, i, ?_⟩
    · obtain ⟨y, hy_ne, rfl⟩ := hex_rep w
      exact hz_iso y ((contract_proj_adj_iff_of_ne (R := M.graph.adj) (R' := M'.graph.adj)
        eqv₁ heqv₁ (fun w' hw' ↦ (hTiso v₀ hv₀T).1 w' hw') (fun h ↦ M.graph.symm h)
        (fun p q ↦ series_parallel_atomicI_adj_rep ht M₁ M₂ i₀ p q) hzne hy_ne).mp hw)
    · exact congrArg (fun u ↦ Quotient.mk (seriesSetoid M₁' M₂) (.inl u)) (pSoundOut I₀ M₁ i).symm
  · have hfinT : T.Finite := Set.toFinite T
    calc T'.ncard
        ≤ (T \ {v₀}).ncard := Set.ncard_image_le (hfinT.subset Set.sdiff_subset)
      _ < T.ncard := Set.ncard_lt_ncard
          ⟨Set.sdiff_subset, fun hsub ↦ (hsub hv₀T).2 rfl⟩ hfinT

private lemma glue_isolated_in_class {t : ℕ} (ht : 1 ≤ t)
    (C : BilabelledGraph t t → Prop)
    (hI : ∀ (i j : Fin (2 * t)) {F : BilabelledGraph t t}, C F → C ((atomicI t i j).parallel F))
    (hIso : ∀ {F F' : BilabelledGraph t t}, F.Iso F' → C F → C F')
    {M₁ M₂ : BilabelledGraph t t} (_h₁ : C M₁) (h₂ : C M₂)
    (hSeries : ∀ {A B : BilabelledGraph t t}, C A → C B → C (A.series B)) :
    ∀ (n : ℕ) (M₁ : BilabelledGraph t t), C M₁ →
      ∀ (T : Set (M₁.series M₂).Vertex) (hT : NoLabel (M₁.series M₂) T),
      IsolatedGlue M₁ M₂ T → T.ncard = n → C ((M₁.series M₂).deleteUnlabelledSet T hT) := by
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
    intro M₁' hM₁' T hT hTiso hn
    rcases T.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀T⟩
    · exact hIso ⟨(Equiv.subtypeUnivEquiv (fun _ h ↦ h.elim)).symm, fun {_ _} ↦ Iff.rfl,
        fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩ (hSeries hM₁' h₂)
    · obtain ⟨T', hT', ⟨eIso⟩, hT'iso, hlt⟩ := glue_atomicI_series_step ht T hT hTiso v₀ hv₀T
      exact hIso eIso.symm (ih T'.ncard (hn ▸ hlt) _ (hI _ _ hM₁') T' hT' hT'iso rfl)

/-- Identity permutation `permAct 1` is bilabelled-isomorphic to `F`. -/
@[expose] def permAct_one_iso {t : ℕ} (F : BilabelledGraph t t) : (F.permAct 1).Iso F :=
  ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl,
   fun i ↦ by
     change concatTuple F.inLabel F.outLabel
       ((1 : Equiv.Perm (Fin (2 * t))) (joinFin t (.inl i))) = F.inLabel i
     simp,
   fun j ↦ by
     change concatTuple F.inLabel F.outLabel
       ((1 : Equiv.Perm (Fin (2 * t))) (joinFin t (.inr j))) = F.outLabel j
     simp⟩

/-- Claim `cl:bilabelled-minor-closed` for $\mathcal{L}_t$: if `F ∈ L_t` and `K ≤ F`, then
`K ∈ L_t`. -/
theorem inLasserre_of_isMinor {t : ℕ} (ht : 1 ≤ t) {K F : BilabelledGraph t t}
    (hKF : K.IsMinor F) (hF : InLasserre t F) : InLasserre t K := by
  induction hF generalizing K with
  | atomic hA => exact .atomic (isAtomic_of_isMinor hKF hA)
  | parallelAtomic hA _ ih =>
    obtain ⟨M₁, M₂, ⟨e⟩, h₁, h₂⟩ := exists_parallel_iso_of_isMinor_parallel hKF
    exact .iso e.symm (.parallelAtomic (isAtomic_of_isMinor h₁ hA) (ih h₂))
  | series _ _ ih₁ ih₂ =>
    obtain ⟨M₁, M₂, T, hT, ⟨e⟩, h₁, h₂, hTiso⟩ := exists_series_iso_of_isMinor_series hKF
    exact .iso e.symm (glue_isolated_in_class ht (InLasserre t)
      (fun _ _ {_} h ↦ .parallelAtomic (isAtomic_atomicI _ _ _) h) (fun e h ↦ .iso e h)
      (ih₁ h₁) (ih₂ h₂) (fun hA hB ↦ .series hA hB) T.ncard M₁ (ih₁ h₁) T hT hTiso rfl)
  | permAct σ hF ih =>
    have hK := ih ((isMinor_permAct_of_isMinor σ⁻¹ hKF).trans
      (BilabelledGraph.IsMinor.of_iso (by
        rw [BilabelledGraph.permAct_permAct, mul_inv_cancel]; exact permAct_one_iso _)))
    have hKeq : (K.permAct σ⁻¹).permAct σ = K.permAct 1 := by
      rw [BilabelledGraph.permAct_permAct, inv_mul_cancel]
    exact .iso (hKeq ▸ permAct_one_iso K) (.permAct σ hK)
  | iso e _ ih => exact ih ((BilabelledGraph.IsMinor.iso_congr_right e).mpr hKF)

/-- Claim `cl:bilabelled-minor-closed` for $\mathcal{L}_t^+$: if `F ∈ L_t^+` and `K ≤ F`, then
`K ∈ L_t^+`. -/
theorem inLasserrePlus_of_isMinor {t : ℕ} (ht : 1 ≤ t) {K F : BilabelledGraph t t}
    (hKF : K.IsMinor F) (hF : InLasserrePlus t F) : InLasserrePlus t K := by
  induction hF generalizing K with
  | atomic hA => exact .atomic (isAtomic_of_isMinor hKF hA)
  | parallel _ _ ih₁ ih₂ =>
    obtain ⟨M₁, M₂, ⟨e⟩, h₁, h₂⟩ := exists_parallel_iso_of_isMinor_parallel hKF
    exact .iso e.symm (.parallel (ih₁ h₁) (ih₂ h₂))
  | series _ _ ih₁ ih₂ =>
    obtain ⟨M₁, M₂, T, hT, ⟨e⟩, h₁, h₂, hTiso⟩ := exists_series_iso_of_isMinor_series hKF
    exact .iso e.symm (glue_isolated_in_class ht (InLasserrePlus t)
      (fun _ _ {_} h ↦ .parallel (.atomic (isAtomic_atomicI _ _ _)) h) (fun e h ↦ .iso e h)
      (ih₁ h₁) (ih₂ h₂) (fun hA hB ↦ .series hA hB) T.ncard M₁ (ih₁ h₁) T hT hTiso rfl)
  | permAct σ _ ih =>
    have hK := ih ((isMinor_permAct_of_isMinor σ⁻¹ hKF).trans
      (BilabelledGraph.IsMinor.of_iso (by
        rw [BilabelledGraph.permAct_permAct, mul_inv_cancel]; exact permAct_one_iso _)))
    have hKeq : (K.permAct σ⁻¹).permAct σ = K.permAct 1 := by
      rw [BilabelledGraph.permAct_permAct, inv_mul_cancel]
    exact .iso (hKeq ▸ permAct_one_iso K) (.permAct σ hK)
  | iso e _ ih => exact ih ((BilabelledGraph.IsMinor.iso_congr_right e).mpr hKF)

end BilabelledClosure

end Papers.arxiv_2302_10538
