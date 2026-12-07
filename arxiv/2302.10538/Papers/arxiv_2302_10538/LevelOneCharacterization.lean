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
public import Papers.arxiv_2302_10538.Bilabelled
public import Papers.arxiv_2302_10538.Defs
public import Papers.arxiv_2302_10538.LinearMaps
public import Papers.arxiv_2302_10538.MTLogic
public import Papers.arxiv_2302_10538.MWLAlgorithm
public import Papers.arxiv_2302_10538.MatrixAlgebras
public import Papers.arxiv_2302_10538.OuterplanarClosure
public import Papers.arxiv_2302_10538.SheraliAdamsLogic

import PaperLib.Combinatorics.GraphMinor.TreeAttachment
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Papers.arxiv_2302_10538.BilabelledMinors
import Papers.arxiv_2302_10538.Bodlaender
import Papers.arxiv_2302_10538.HomIndist
import Papers.arxiv_2302_10538.LasserreSystems
import Papers.arxiv_2302_10538.LowerBoundCFI
import Papers.arxiv_2302_10538.MWLAndLogic
import Papers.arxiv_2302_10538.OuterplanarGeneration
import Papers.arxiv_2302_10538.SheraliAdamsTreewidth
import Papers.arxiv_2302_10538.TreewidthInclusions
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.RingTheory.Polynomial.PrescribedPowerSums

/-!
# Level-1 Lasserre Characterization, Connectedness Invariance, and Main Sandwich Theorem

Formalizes Theorem 4.20 (`prop:l1plus`), Corollary 4.22 (`lem:connected`), Theorem 1.5
(`thm:main4`), Theorem 1.1 (`thm:main`), and remaining Figure 1 (`fig:relationship`) inclusions
from `final-theoretics.tex` (`arXiv:2302.10538v3`).
-/

public section

namespace Papers.arxiv_2302_10538

open SimpleGraph
open BilabelledGraph (parallelSetoid seriesSetoid)

universe u v

private structure Realized {U : Type} (F : SimpleGraph U) (S : Set U) (a b : U) where
  B : BilabelledGraph 1 1
  mem : InLasserrePlus 1 B
  simp : B.IsSimple
  eqv : B.Vertex ≃ S
  inEq : (eqv (B.inLabel 0)).1 = a
  outEq : (eqv (B.outLabel 0)).1 = b
  adj : ∀ x y, B.graph.adj x y → F.Adj (eqv x).1 (eqv y).1

private def Realized.hasEdge {U : Type} {F : SimpleGraph U} {S : Set U} {a b : U}
    (R : Realized F S a b) (u v : U) : Prop :=
  ∃ (hu : u ∈ S) (hv : v ∈ S), R.B.graph.adj (R.eqv.symm ⟨u, hu⟩) (R.eqv.symm ⟨v, hv⟩)
private def Realized.Covers {U : Type} {F : SimpleGraph U} {S₀ : Set U} {a b : U}
    (R : Realized F S₀ a b) (S : Set U) : Prop :=
  ∀ u v, u ∈ S → v ∈ S → F.Adj u v → R.hasEdge u v
private def Realized.cast {U : Type} {F : SimpleGraph U} {S S' : Set U} {a b : U}
    (hEq : S = S') (R : Realized F S a b) : Realized F S' a b :=
  { R with eqv := R.eqv.trans ⟨fun ⟨u, hu⟩ ↦ ⟨u, hEq ▸ hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, hEq.symm ▸ hu⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩ }
private lemma Realized.hasEdge_cast {U : Type} {F : SimpleGraph U} {S S' : Set U} {a b : U}
    (hEq : S = S') (R : Realized F S a b) {u v : U} (h : R.hasEdge u v) :
    (R.cast hEq).hasEdge u v := ⟨hEq ▸ h.1, hEq ▸ h.2.1, h.2.2⟩
private noncomputable def Realized.toIsoUniv {U : Type} {F : SimpleGraph U} {S : Set U} {a b : U}
    (R : Realized F S a b) (hUniv : S = Set.univ) (hCov : R.Covers S) :
    R.B.toSimpleGraph ≃g F where
  toEquiv := R.eqv.trans
    ⟨Subtype.val, fun u ↦ ⟨u, hUniv ▸ Set.mem_univ u⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_rel_iff' {x y} := ⟨fun huv ↦
    ⟨fun h ↦ F.ne_of_adj huv (congrArg (fun z ↦ (R.eqv z).1) h), by
      obtain ⟨hu, hv, hadj⟩ := hCov _ _ (R.eqv x).2 (R.eqv y).2 huv
      rwa [show R.eqv.symm ⟨(R.eqv x).1, hu⟩ = x from R.eqv.symm_apply_apply x,
        show R.eqv.symm ⟨(R.eqv y).1, hv⟩ = y from R.eqv.symm_apply_apply y] at hadj⟩,
    fun ⟨_, hab⟩ ↦ R.adj x y hab⟩

private lemma glue_realized {U : Type} {F : SimpleGraph U} {S₁ S₂ : Set U} {a b c d x y : U}
    (R₁ : Realized F S₁ a b) (R₂ : Realized F S₂ c d) (s : Setoid (R₁.B.Vertex ⊕ R₂.B.Vertex))
    (inL outL : Fin 1 → Quotient s)
    (hMem : InLasserrePlus 1 (mkSumQuotient R₁.B R₂.B s inL outL))
    (hφ : ∀ p q, s.r p q → Sum.elim (fun u ↦ (R₁.eqv u).1) (fun v ↦ (R₂.eqv v).1) p =
      Sum.elim (fun u ↦ (R₁.eqv u).1) (fun v ↦ (R₂.eqv v).1) q)
    (hinj : ∀ u v, (R₁.eqv u).1 = (R₂.eqv v).1 → ⟦.inl u⟧ = (⟦.inr v⟧ : Quotient s))
    (inP outP : R₁.B.Vertex ⊕ R₂.B.Vertex) (hInB : inL 0 = ⟦inP⟧) (hOutB : outL 0 = ⟦outP⟧)
    (hInX : Sum.elim (fun u ↦ (R₁.eqv u).1) (fun v ↦ (R₂.eqv v).1) inP = x)
    (hOutY : Sum.elim (fun u ↦ (R₁.eqv u).1) (fun v ↦ (R₂.eqv v).1) outP = y) :
    ∃ R : Realized F (S₁ ∪ S₂) x y,
      (∀ u v, R₁.hasEdge u v → R.hasEdge u v) ∧ (∀ u v, R₂.hasEdge u v → R.hasEdge u v) := by
  let φ : R₁.B.Vertex ⊕ R₂.B.Vertex → ↥(S₁ ∪ S₂) := Sum.elim
    (fun u ↦ ⟨(R₁.eqv u).1, .inl (R₁.eqv u).2⟩) (fun v ↦ ⟨(R₂.eqv v).1, .inr (R₂.eqv v).2⟩)
  have hval : ∀ p, (φ p).1 = Sum.elim (fun u ↦ (R₁.eqv u).1) (fun v ↦ (R₂.eqv v).1) p :=
    fun | .inl _ => rfl | .inr _ => rfl
  let e : Quotient s ≃ ↥(S₁ ∪ S₂) := Equiv.ofBijective
    (Quotient.lift φ fun p q h ↦ Subtype.ext ((hval p).trans ((hφ p q h).trans (hval q).symm)))
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun p₁ p₂ hp ↦ by
      have hp' := congrArg Subtype.val hp; rcases p₁ with u₁ | v₁ <;> rcases p₂ with u₂ | v₂
      · exact congrArg (Quotient.mk _ ∘ Sum.inl) (R₁.eqv.injective (Subtype.ext hp'))
      · exact hinj u₁ v₂ hp'
      · exact (hinj u₂ v₁ hp'.symm).symm
      · exact congrArg (Quotient.mk _ ∘ Sum.inr) (R₂.eqv.injective (Subtype.ext hp')),
     fun ⟨u, hu⟩ ↦ hu.elim
      (fun h₁ ↦ ⟨⟦.inl (R₁.eqv.symm ⟨u, h₁⟩)⟧, Subtype.ext <| by change _ = u; simp [φ]⟩)
      (fun h₂ ↦ ⟨⟦.inr (R₂.eqv.symm ⟨u, h₂⟩)⟧, Subtype.ext <| by change _ = u; simp [φ]⟩)⟩
  have hAdj : ∀ p q, (mkSumQuotient R₁.B R₂.B s inL outL).graph.adj p q →
      F.Adj (e p).1 (e q).1 := by
    rintro p q ⟨p', q', rfl, rfl, ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩⟩
    exacts [R₁.adj u v huv, R₂.adj u v huv]
  have he_inl : ∀ u (hu : u ∈ S₁), e.symm ⟨u, .inl hu⟩ = ⟦.inl (R₁.eqv.symm ⟨u, hu⟩)⟧ :=
    fun u hu ↦ e.symm_apply_eq.mpr <| Subtype.ext <| by
      change u = (φ (.inl (R₁.eqv.symm ⟨u, hu⟩))).1; simp [φ]
  have he_inr : ∀ u (hu : u ∈ S₂), e.symm ⟨u, .inr hu⟩ = ⟦.inr (R₂.eqv.symm ⟨u, hu⟩)⟧ :=
    fun u hu ↦ e.symm_apply_eq.mpr <| Subtype.ext <| by
      change u = (φ (.inr (R₂.eqv.symm ⟨u, hu⟩))).1; simp [φ]
  refine ⟨⟨mkSumQuotient R₁.B R₂.B s inL outL, hMem, fun p hp ↦ F.ne_of_adj (hAdj p p hp) rfl, e,
    by change (e (inL 0)).1 = x; rw [hInB]; cases inP <;> exact hInX,
    by change (e (outL 0)).1 = y; rw [hOutB]; cases outP <;> exact hOutY, hAdj⟩,
    fun u v ⟨hu, hv, huv⟩ ↦ ⟨.inl hu, .inl hv,
      by rw [he_inl u hu, he_inl v hv]; exact ⟨_, _, rfl, rfl, .inl ⟨_, _, rfl, rfl, huv⟩⟩⟩,
    fun u v ⟨hu, hv, huv⟩ ↦ ⟨.inr hu, .inr hv,
      by rw [he_inr u hu, he_inr v hv]; exact ⟨_, _, rfl, rfl, .inr ⟨_, _, rfl, rfl, huv⟩⟩⟩⟩

private lemma parallel_glue_one {U : Type} {F : SimpleGraph U} {S₁ S₂ : Set U} {a b : U}
    (R₁ : Realized F S₁ a b) (R₂ : Realized F S₂ a b) (hInter : S₁ ∩ S₂ ⊆ {a, b}) :
    ∃ R : Realized F (S₁ ∪ S₂) a b,
      (∀ u v, R₁.hasEdge u v → R.hasEdge u v) ∧ (∀ u v, R₂.hasEdge u v → R.hasEdge u v) :=
  glue_realized R₁ R₂ (parallelSetoid R₁.B R₂.B) (fun i ↦ ⟦.inl (R₁.B.inLabel i)⟧)
    (fun j ↦ ⟦.inl (R₁.B.outLabel j)⟧) (.parallel R₁.mem R₂.mem) (parallel_lift_eq _
      (fun i ↦ Fin.eq_zero i ▸ R₁.inEq.trans R₂.inEq.symm)
      (fun j ↦ Fin.eq_zero j ▸ R₁.outEq.trans R₂.outEq.symm))
    (fun u v huv ↦ (hInter ⟨(R₁.eqv u).2, huv ▸ (R₂.eqv v).2⟩).elim
      (fun h ↦ by rw [R₁.eqv.injective (Subtype.ext (h.trans R₁.inEq.symm)), R₂.eqv.injective
        (Subtype.ext (huv.symm.trans (h.trans R₂.inEq.symm)))]; exact pSoundIn _ _ 0)
      (fun h ↦ by rw [R₁.eqv.injective (Subtype.ext (h.trans R₁.outEq.symm)), R₂.eqv.injective
        (Subtype.ext (huv.symm.trans (h.trans R₂.outEq.symm)))]; exact pSoundOut _ _ 0))
    (.inl (R₁.B.inLabel 0)) (.inl (R₁.B.outLabel 0)) rfl rfl R₁.inEq R₁.outEq

private lemma series_glue_one {U : Type} {F : SimpleGraph U} {S₁ S₂ : Set U} {a b c : U}
    (R₁ : Realized F S₁ a b) (R₂ : Realized F S₂ b c) (hInter : S₁ ∩ S₂ ⊆ {b}) :
    ∃ R : Realized F (S₁ ∪ S₂) a c,
      (∀ u v, R₁.hasEdge u v → R.hasEdge u v) ∧ (∀ u v, R₂.hasEdge u v → R.hasEdge u v) :=
  glue_realized R₁ R₂ (seriesSetoid R₁.B R₂.B) (fun i ↦ ⟦.inl (R₁.B.inLabel i)⟧)
    (fun j ↦ ⟦.inr (R₂.B.outLabel j)⟧) (.series R₁.mem R₂.mem)
    (series_lift_eq _ (fun i ↦ Fin.eq_zero i ▸ R₁.outEq.trans R₂.inEq.symm)) (fun u v huv ↦ by
      have hb : (R₁.eqv u).1 = b := hInter ⟨(R₁.eqv u).2, huv ▸ (R₂.eqv v).2⟩
      rw [R₁.eqv.injective (Subtype.ext (hb.trans R₁.outEq.symm)),
        R₂.eqv.injective (Subtype.ext (huv.symm.trans (hb.trans R₂.inEq.symm)))]
      exact sSound _ _ 0)
    (.inl (R₁.B.inLabel 0)) (.inr (R₂.B.outLabel 0)) rfl rfl R₁.inEq R₂.outEq

private lemma coe_subset_ncard {U : Type*} {V : Set U} (A : Set U) (hAV : A ⊆ V)
    (hAf : A.Finite) : ({v : V | v.1 ∈ A}).Finite ∧ ({v : V | v.1 ∈ A}).ncard = A.ncard := by
  have himg : Subtype.val '' {v : V | v.1 ∈ A} = A :=
    Set.ext fun u ↦ ⟨fun ⟨_, hw, hwu⟩ ↦ hwu ▸ hw, fun hu ↦ ⟨⟨u, hAV hu⟩, hu, rfl⟩⟩
  exact ⟨(himg ▸ hAf).of_finite_image Subtype.val_injective.injOn,
    by rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]⟩
private lemma mem_support_of_mk_mem_edges {I : Type*} {G : SimpleGraph I} {a b : I}
    (w : G.Walk a b) {x y : I} (he : s(x, y) ∈ w.edges) : y ∈ w.support := by
  induction w with | nil => simp at he | @cons u v _ _ q ih =>
    rcases List.mem_cons.mp he with heq | heq
    · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      exacts [Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ q.start_mem_support,
        Walk.support_cons _ _ ▸ List.mem_cons_self]
    · exact Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ (ih heq)
private def walkToDeleteEdges {I : Type*} {G : SimpleGraph I} {a b : I} (w : G.Walk a b)
    {e : Sym2 I} (he : e ∉ w.edges) : (G.deleteEdges {e}).Walk a b := match w with
  | .nil => .nil
  | .cons huv q => .cons (deleteEdges_adj.mpr ⟨huv, fun hmem ↦
      he ((Set.mem_singleton_iff.mp hmem).symm ▸ List.mem_cons_self)⟩)
      (walkToDeleteEdges q fun hq ↦ he (List.mem_cons_of_mem _ hq))
private lemma disjoint_bridgeReachSet_of_adj_ne {I : Type} {T : SimpleGraph I}
    (hT : T.IsTree) {r s₁ s₂ : I} (h₁ : T.Adj r s₁) (h₂ : T.Adj r s₂) (hne : s₁ ≠ s₂) :
    Disjoint (T.bridgeReachSet s₁ r) (T.bridgeReachSet s₂ r) := by
  classical
  rw [Set.disjoint_left]; intro q hq₁ hq₂; obtain ⟨p₂⟩ := mem_bridgeReachSet.mp hq₂
  let p : T.Walk s₂ q := p₂.map ⟨id, fun {a b} h ↦ (deleteEdges_adj.mp h).1⟩
  have hr_not_p : r ∉ p.support := fun hr ↦ (hT.isTreeCut_bridgeReachSet h₂.symm).v_notMem
    (mem_bridgeReachSet.mpr ⟨p₂.takeUntil r (by simpa [p, Walk.support_map] using hr)⟩)
  have hcut₁ := hT.isTreeCut_bridgeReachSet h₁.symm
  exact hne (hcut₁.unique_crossing h₂.symm ((hcut₁.mem_iff_of_walk_notMem_edges fun hed ↦
    hr_not_p (mem_support_of_mk_mem_edges p hed)).mpr hq₁) hcut₁.v_notMem).1.symm
private lemma exists_adj_mem_bridgeReachSet_of_ne {I : Type} {T : SimpleGraph I}
    (hT : T.IsTree) {r q : I} (hne : r ≠ q) : ∃ s : I, T.Adj r s ∧ q ∈ T.bridgeReachSet s r := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path r q
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ s _ hadj q' =>
    have hnd := hp.support_nodup; simp only [Walk.support_cons, List.nodup_cons] at hnd
    exact ⟨s, hadj, mem_bridgeReachSet.mpr
      ⟨walkToDeleteEdges q' fun he ↦ hnd.1 (mem_support_of_mk_mem_edges q' he)⟩⟩
private lemma isTreeDecomposition_induce_bridgeReachSet {U I : Type} {F : SimpleGraph U}
    {T : SimpleGraph I} {X : I → Set U} (hTD : F.IsTreeDecomposition T X) {r s : I}
    (hadj : T.Adj r s) : let Ts := T.bridgeReachSet s r; let Vs : Set U := ⋃ q ∈ Ts, X q
    (F.induce Vs).IsTreeDecomposition (T.induce Ts) (fun q : Ts ↦ {v : Vs | v.1 ∈ X q.1}) := by
  classical
  intro Ts Vs; have hcut := hTD.isTree.isTreeCut_bridgeReachSet hadj.symm
  refine ⟨hTD.isTree.isTree_induce_bridgeReachSet s r,
    by ext ⟨v, hv⟩; simpa [Vs] using hv, fun {u v} huv ↦ ?_, fun ⟨v, _⟩ ↦ ?_⟩
  · obtain ⟨q, hqu, hqv⟩ := hTD.exists_bag_of_adj huv
    by_cases hq : q ∈ Ts; · exact ⟨⟨q, hq⟩, hqu, hqv⟩
    · have hs : ∀ w : Vs, w.1 ∈ X q → w.1 ∈ X s := fun w hwq ↦ by
        rcases Set.mem_iUnion₂.mp w.2 with ⟨qw, hqw_Ts, hqw_mem⟩
        exact ((hcut.preconnected_induce_iff.mp (hTD.preconnected_fiber w.1)).2.2
          ⟨qw, hqw_mem, hqw_Ts⟩ ⟨q, hwq, hq⟩).1
      exact ⟨⟨s, T.self_mem_bridgeReachSet s r⟩, hs u hqu, hs v hqv⟩
  · rintro ⟨⟨a, haT⟩, ha⟩ ⟨⟨b, hbT⟩, hb⟩; obtain ⟨p⟩ :=
      (hcut.preconnected_induce_iff.mp (hTD.preconnected_fiber v)).1 ⟨a, ha, haT⟩ ⟨b, hb, hbT⟩
    exact ⟨p.map (⟨fun q ↦ ⟨⟨q.1, q.2.2⟩, q.2.1⟩, fun h ↦ h⟩ :
      (T.induce ({q : I | v ∈ X q} ∩ Ts)) →g ((T.induce Ts).induce {q : Ts | v ∈ X q.1}))⟩
private lemma mem_s_of_mem_bridge_union_of_mem_root {U I : Type} {F : SimpleGraph U}
    {T : SimpleGraph I} {X : I → Set U} (hTD : F.IsTreeDecomposition T X)
    {r s : I} (hadj : T.Adj r s) {u : U}
    (huV : u ∈ ⋃ q ∈ T.bridgeReachSet s r, X q) (huR : u ∈ X r) : u ∈ X s := by
  rcases Set.mem_iUnion₂.mp huV with ⟨q, hqT, hqu⟩
  have hcut := hTD.isTree.isTreeCut_bridgeReachSet hadj.symm
  exact ((hcut.preconnected_induce_iff.mp (hTD.preconnected_fiber u)).2.2
    ⟨q, hqu, hqT⟩ ⟨r, huR, hcut.v_notMem⟩).1
private lemma union_bridge_inter_root {I U : Type} {F : SimpleGraph U} {T : SimpleGraph I}
    {X : I → Set U} (hTD : F.IsTreeDecomposition T X) {r : I} {A B : Set U} {L₁ L₂ : List I}
    (hA : A ⊆ X r) (hB : B ⊆ X r) (hL₁ : ∀ s ∈ L₁, T.Adj r s) (hL₂ : ∀ s ∈ L₂, T.Adj r s)
    (hdisj : ∀ s₁ ∈ L₁, ∀ s₂ ∈ L₂, s₁ ≠ s₂) :
    (A ∪ ⋃ s ∈ L₁, ⋃ q ∈ T.bridgeReachSet s r, X q) ∩
      (B ∪ ⋃ s ∈ L₂, ⋃ q ∈ T.bridgeReachSet s r, X q) ⊆ X r := by
  rintro u ⟨huA | huL₁, huB | huL₂⟩; exacts [hA huA, hA huA, hB huB, by
    rcases Set.mem_iUnion₂.mp huL₁ with ⟨s₁, hs₁, hv₁⟩
    rcases Set.mem_iUnion₂.mp hv₁ with ⟨q₁, hq₁, huq₁⟩
    rcases Set.mem_iUnion₂.mp huL₂ with ⟨s₂, hs₂, hv₂⟩
    rcases Set.mem_iUnion₂.mp hv₂ with ⟨q₂, hq₂, huq₂⟩
    have hcut := hTD.isTree.isTreeCut_bridgeReachSet (hL₁ s₁ hs₁).symm
    exact ((hcut.preconnected_induce_iff.mp (hTD.preconnected_fiber u)).2.2 ⟨q₁, huq₁, hq₁⟩
      ⟨q₂, huq₂, Set.disjoint_right.mp (disjoint_bridgeReachSet_of_adj_ne hTD.isTree
        (hL₁ s₁ hs₁) (hL₂ s₂ hs₂) (hdisj s₁ hs₁ s₂ hs₂)) hq₂⟩).2]
private lemma univ_eq_root_union_neighborList {U I : Type} [Fintype I] {F : SimpleGraph U}
    {T : SimpleGraph I} [DecidableRel T.Adj] {X : I → Set U}
    (hTD : F.IsTreeDecomposition T X) (r : I) :
    X r ∪ ⋃ s ∈ (T.neighborFinset r).toList, ⋃ q ∈ T.bridgeReachSet s r, X q = Set.univ := by
  rw [show (⋃ s ∈ (T.neighborFinset r).toList, ⋃ q ∈ T.bridgeReachSet s r, X q) =
      ⋃ s ∈ T.neighborSet r, ⋃ q ∈ T.bridgeReachSet s r, X q from
      by ext u; simp [mem_neighborFinset, mem_neighborSet], ← hTD.iUnion_eq_univ]
  ext u; simp only [Set.mem_union, Set.mem_iUnion, mem_neighborSet]
  refine ⟨fun h ↦ h.elim (fun hr ↦ ⟨r, hr⟩) fun ⟨_, _, q, _, hq⟩ ↦ ⟨q, hq⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  by_cases hqr : q = r; · exact .inl (hqr ▸ hq)
  · obtain ⟨s, hrs, hqs⟩ := exists_adj_mem_bridgeReachSet_of_ne hTD.isTree (Ne.symm hqr)
    exact .inr ⟨s, hrs, q, hqs, hq⟩
private lemma adj_mem_root_or_neighbor {U I : Type} {F : SimpleGraph U} {T : SimpleGraph I}
    {X : I → Set U} (hTD : F.IsTreeDecomposition T X) (r : I) {u v : U} (huv : F.Adj u v) :
    (u ∈ X r ∧ v ∈ X r) ∨ ∃ s : I, T.Adj r s ∧
      u ∈ (⋃ q ∈ T.bridgeReachSet s r, X q) ∧ v ∈ (⋃ q ∈ T.bridgeReachSet s r, X q) := by
  obtain ⟨q, hqu, hqv⟩ := hTD.exists_bag_of_adj huv
  by_cases hqr : q = r; · exact .inl ⟨hqr ▸ hqu, hqr ▸ hqv⟩
  · obtain ⟨s, hrs, hqs⟩ := exists_adj_mem_bridgeReachSet_of_ne hTD.isTree (Ne.symm hqr)
    exact .inr ⟨s, hrs, Set.mem_iUnion₂.mpr ⟨q, hqs, hqu⟩, Set.mem_iUnion₂.mpr ⟨q, hqs, hqv⟩⟩
private lemma pairGraph_realized {U : Type} (F : SimpleGraph U) (a b : U) :
    ∃ R : Realized F {a, b} a b, R.Covers {a, b} :=
  ⟨{ B := BilabelledGraph.ofSimpleGraph (F.induce ({a, b} : Set U))
        (fun _ ↦ ⟨a, .inl rfl⟩) (fun _ ↦ ⟨b, .inr rfl⟩)
     mem := .atomic fun ⟨_, hu⟩ ↦
       hu.elim (fun h ↦ .inl ⟨0, Subtype.ext h.symm⟩) (fun h ↦ .inr ⟨0, Subtype.ext h.symm⟩)
     simp := BilabelledGraph.ofSimpleGraph_isSimple _ _ _, eqv := Equiv.refl _
     inEq := rfl, outEq := rfl, adj := fun _ _ h ↦ h }, fun _ _ hu hv huv ↦ ⟨hu, hv, huv⟩⟩
private lemma branch_realized {I U : Type} (F : SimpleGraph U) {T : SimpleGraph I}
    {X : I → Set U} (hTD : F.IsTreeDecomposition T X)
    (hinter : ∀ {u v : I}, T.Adj u v → (X u ∩ X v).ncard = 2) (r : I) (a b c : U)
    (ha : a ∈ X r) (hb : b ∈ X r) (hc : c ∈ X r) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hXr : ∀ z ∈ X r, z = a ∨ z = b ∨ z = c) (hChild : ∀ s : I, T.Adj r s → a ∈ X s → b ∈ X s →
      ∃ R_s : Realized F (⋃ q ∈ T.bridgeReachSet s r, X q) a b,
        R_s.Covers (⋃ q ∈ T.bridgeReachSet s r, X q))
    (L : List I) (hnd : L.Nodup) (hL : ∀ s ∈ L, T.Adj r s ∧ c ∉ X s) :
    let Vbr := fun s : I ↦ ⋃ q ∈ T.bridgeReachSet s r, X q
    ∃ R : Realized F ({a, b} ∪ ⋃ s ∈ L, Vbr s) a b, (∀ s ∈ L, T.Adj r s ∧ a ∈ X s ∧ b ∈ X s) ∧
      c ∉ ({a, b} ∪ ⋃ s ∈ L, Vbr s) ∧ R.Covers {a, b} ∧ ∀ s ∈ L, R.Covers (Vbr s) := by
  intro Vbr; have hL_ab : ∀ s ∈ L, T.Adj r s ∧ a ∈ X s ∧ b ∈ X s := fun s hs ↦ by
    have hsub : X r ∩ X s ⊆ {a, b} := fun z ⟨hzR, hzS⟩ ↦ by
      rcases hXr z hzR with rfl | rfl | rfl
      exacts [.inl rfl, .inr rfl, absurd hzS (hL s hs).2]
    have heq := Set.eq_of_subset_of_ncard_le hsub
      (by rw [hinter (hL s hs).1, Set.ncard_pair hab]) (Set.toFinite {a, b})
    exact ⟨(hL s hs).1, (heq ▸ Set.mem_insert a {b} : a ∈ X r ∩ X s).2,
      (heq ▸ Set.mem_insert_of_mem a rfl : b ∈ X r ∩ X s).2⟩
  have hNotC : c ∉ ({a, b} ∪ ⋃ s ∈ L, Vbr s) := by
    rintro ((rfl | rfl) | hu); exacts [hca rfl, hcb rfl, by
      rcases Set.mem_iUnion₂.mp hu with ⟨s, hs, huV⟩
      exact (hL s hs).2 (mem_s_of_mem_bridge_union_of_mem_root hTD (hL s hs).1 huV hc)]
  suffices hFold : ∀ L' : List I, L'.Nodup →
      (∀ s ∈ L', T.Adj r s ∧ a ∈ X s ∧ b ∈ X s ∧ c ∉ X s) →
      ∃ R : Realized F ({a, b} ∪ ⋃ s ∈ L', Vbr s) a b,
        R.Covers {a, b} ∧ ∀ s ∈ L', R.Covers (Vbr s) by
    obtain ⟨R, hPair, hCov⟩ := hFold L hnd fun s hs ↦
      ⟨(hL_ab s hs).1, (hL_ab s hs).2.1, (hL_ab s hs).2.2, (hL s hs).2⟩
    exact ⟨R, hL_ab, hNotC, hPair, hCov⟩
  intro L'
  induction L' with
  | nil =>
    intro _ _; obtain ⟨R₀, hPair⟩ := pairGraph_realized F a b
    have hS0 : (({a, b} : Set U) ∪ ⋃ s ∈ ([] : List I), Vbr s) = {a, b} := by simp
    exact ⟨R₀.cast hS0.symm, fun u v hu hv huv ↦ R₀.hasEdge_cast hS0.symm (hPair u v hu hv huv),
      fun _ hs ↦ by cases hs⟩
  | @cons s l' ih =>
    intro hnd' hL'; rcases List.nodup_cons.mp hnd' with ⟨hsl', hnd''⟩
    obtain ⟨hadj_s, haS, hbS, hcS⟩ := hL' s List.mem_cons_self
    have hl' : ∀ s' ∈ l', T.Adj r s' ∧ a ∈ X s' ∧ b ∈ X s' ∧ c ∉ X s' :=
      fun s' hs' ↦ hL' s' (.tail _ hs')
    obtain ⟨R₁, hPair₁, hCov₁⟩ := ih hnd'' hl'; obtain ⟨R₂, hCov₂⟩ := hChild s hadj_s haS hbS
    have hInter : (({a, b} : Set U) ∪ ⋃ s' ∈ l', Vbr s') ∩ Vbr s ⊆ {a, b} := by
      rintro u ⟨hu1, huS⟩
      have huR := union_bridge_inter_root hTD
        (fun z (hz : z ∈ ({a, b} : Set U)) ↦ hz.elim (· ▸ ha) (· ▸ hb))
        (Set.empty_subset (X r)) (fun s' hs' ↦ (hl' s' hs').1)
        (fun s' hs' ↦ (List.mem_singleton.mp hs') ▸ hadj_s)
        (fun s' hs' s'' hs'' heq ↦ hsl' ((List.mem_singleton.mp hs'') ▸ heq ▸ hs'))
        ⟨hu1, .inr (Set.mem_iUnion₂.mpr ⟨s, List.mem_singleton_self _, huS⟩)⟩
      rcases hXr u huR with rfl | rfl | rfl; exacts [.inl rfl, .inr rfl,
        absurd (mem_s_of_mem_bridge_union_of_mem_root hTD hadj_s huS huR) hcS]
    obtain ⟨R, hIn1, hIn2⟩ := parallel_glue_one R₁ R₂ hInter
    have hSetEq : (({a, b} : Set U) ∪ ⋃ s' ∈ l', Vbr s') ∪ Vbr s =
        ({a, b} : Set U) ∪ ⋃ s' ∈ (s :: l'), Vbr s' := by
      ext u; simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons]; refine ⟨?_, ?_⟩
      · rintro ((h | ⟨i, hi, hu⟩) | hu)
        exacts [.inl h, .inr ⟨i, .inr hi, hu⟩, .inr ⟨s, .inl rfl, hu⟩]
      · rintro (h | ⟨i, rfl | hi, hu⟩)
        exacts [.inl (.inl h), .inr hu, .inl (.inr ⟨i, hi, hu⟩)]
    refine ⟨R.cast hSetEq, fun u v hu hv huv ↦
      R.hasEdge_cast hSetEq (hIn1 _ _ (hPair₁ u v hu hv huv)), fun s' hs' u v hu hv huv ↦ ?_⟩
    rcases List.mem_cons.mp hs' with rfl | hs'l
    exacts [R.hasEdge_cast hSetEq (hIn2 _ _ (hCov₂ u v hu hv huv)),
      R.hasEdge_cast hSetEq (hIn1 _ _ (hCov₁ s' hs'l u v hu hv huv))]
private lemma tree_decomposition_realization_two : ∀ (m : ℕ) {I U : Type} [Finite I] [Finite U]
    (F : SimpleGraph U) (T : SimpleGraph I) (X : I → Set U), Nat.card I = m →
    F.IsTreeDecomposition T X → (∀ q : I, (X q).Finite ∧ (X q).ncard = 3) →
    (∀ {a b : I}, T.Adj a b → (X a ∩ X b).ncard = 2) →
    ∀ (r : I) (xIn xOut : U), xIn ∈ X r → xOut ∈ X r → xIn ≠ xOut →
      ∃ B : BilabelledGraph 1 1, InLasserrePlus 1 B ∧ B.IsSimple ∧
        ∃ e : B.toSimpleGraph ≃g F, e (B.inLabel 0) = xIn ∧ e (B.outLabel 0) = xOut := by
  intro m; induction m using Nat.strongRecOn with | ind m ih =>
    intro I U _ _ F T X hm hTD hbags hinter r xIn xOut hxIn hxOut hne; classical
    let _ : Fintype I := Fintype.ofFinite I; let _ : DecidableRel T.Adj := Classical.decRel T.Adj
    let _ : DecidableEq U := Classical.decEq U
    have hPairR : ∀ {u v : U}, u ∈ X r → v ∈ X r → ({u, v} : Set U) ⊆ X r :=
      fun hu hv _ hz ↦ hz.elim (· ▸ hu) (· ▸ hv)
    obtain ⟨xMid, hxMid_eq⟩ := Set.ncard_eq_one.mp (by
      have hd := Set.ncard_sdiff_add_ncard_of_subset (hPairR hxIn hxOut) (hbags r).1
      rw [Set.ncard_pair hne, (hbags r).2] at hd; omega : (X r \ {xIn, xOut}).ncard = 1)
    obtain ⟨hxMid, hxMid_not⟩ := show xMid ∈ X r \ {xIn, xOut} from hxMid_eq ▸ Set.mem_singleton _
    have hxMid_in : xMid ≠ xIn := fun h ↦ hxMid_not (.inl h)
    have hxMid_out : xMid ≠ xOut := fun h ↦ hxMid_not (.inr h)
    have hXr : ∀ z ∈ X r, z = xIn ∨ z = xMid ∨ z = xOut := fun z hz ↦
      (Classical.em (z = xIn)).elim .inl fun h1 ↦ (Classical.em (z = xOut)).elim (.inr ∘ .inr)
        fun h2 ↦ .inr (.inl (Set.mem_singleton_iff.mp (hxMid_eq ▸ ⟨hz, fun h ↦ h.elim h1 h2⟩)))
    let Vbr (s : I) : Set U := ⋃ q ∈ T.bridgeReachSet s r, X q
    have hChild : ∀ (s : I) (hadj : T.Adj r s) (a b : U), a ∈ X s → b ∈ X s → a ≠ b →
        ∃ R_s : Realized F (Vbr s) a b, R_s.Covers (Vbr s) := fun s hadj a b haS hbS hab ↦ by
      let Ts := T.bridgeReachSet s r; let s₀ : Ts := ⟨s, T.self_mem_bridgeReachSet s r⟩
      have hsub : ∀ {q : Ts} {A : Set U}, A ⊆ X q.1 → A ⊆ Vbr s :=
        fun {q} _ hA _ hv ↦ Set.mem_iUnion₂.mpr ⟨q.1, q.2, hA hv⟩
      obtain ⟨B_s, hB_mem, hB_simp, e_s, he_in, he_out⟩ := ih (Nat.card Ts)
        (hm ▸ hTD.isTree.card_bridgeReachSet_lt hadj.symm) (F.induce (Vbr s)) (T.induce Ts)
        (fun q ↦ {v : Vbr s | v.1 ∈ X q.1}) rfl (isTreeDecomposition_induce_bridgeReachSet hTD hadj)
        (fun q ↦ let h := coe_subset_ncard (X q.1) (hsub Set.Subset.rfl) (hbags q.1).1
          ⟨h.1, h.2.trans (hbags q.1).2⟩)
        (fun {u v} huv ↦ (coe_subset_ncard (X u.1 ∩ X v.1)
          (hsub Set.inter_subset_left) ((hbags u.1).1.inter_of_left _)).2.trans (hinter huv))
        s₀ ⟨a, hsub (q := s₀) Set.Subset.rfl haS⟩ ⟨b, hsub (q := s₀) Set.Subset.rfl hbS⟩ haS hbS
        (fun h ↦ hab (congrArg Subtype.val h))
      exact ⟨⟨B_s, hB_mem, hB_simp, e_s.toEquiv, congrArg Subtype.val he_in,
          congrArg Subtype.val he_out,
          fun x y hxy ↦ e_s.map_rel_iff.mpr ⟨fun h ↦ by subst h; exact hB_simp x hxy, hxy⟩⟩,
        fun u v hu hv huv ↦ ⟨hu, hv, (e_s.symm.map_rel_iff.mpr
          (show (F.induce (Vbr s)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)).2⟩⟩
    let N := (T.neighborFinset r).toList
    have hN_adj : ∀ s ∈ N, T.Adj r s := fun s hs ↦
      (mem_neighborFinset T r s).mp (Finset.mem_toList.mp hs)
    let LIn := N.filter (fun s ↦ decide (xIn ∉ X s))
    let LMid := N.filter (fun s ↦ decide (xIn ∈ X s ∧ xMid ∉ X s))
    let LOut := N.filter (fun s ↦ decide (xIn ∈ X s ∧ xMid ∈ X s))
    have hFil : ∀ {p : I → Bool} {s}, s ∈ N.filter p → T.Adj r s ∧ p s :=
      fun hs ↦ ⟨hN_adj _ (List.mem_filter.mp hs).1, (List.mem_filter.mp hs).2⟩
    obtain ⟨RIn, hLIn_ab, hxIn_not_SIn, hPairIn, hCovIn⟩ := branch_realized F hTD hinter r
      xMid xOut xIn hxMid hxOut hxIn hxMid_out hxMid_in.symm hne
      (fun z hz ↦ by rcases hXr z hz with rfl | rfl | rfl <;> tauto)
      (fun s hadj ha' hb' ↦ hChild s hadj xMid xOut ha' hb' hxMid_out) LIn
      ((Finset.nodup_toList _).filter _)
      fun s hs ↦ ⟨(hFil hs).1, of_decide_eq_true (hFil hs).2⟩
    obtain ⟨RMid, hLMid_ab, hxMid_not_SMid, hPairMid, hCovMid⟩ := branch_realized F hTD hinter r
      xIn xOut xMid hxIn hxOut hxMid hne hxMid_in hxMid_out
      (fun z hz ↦ by rcases hXr z hz with rfl | rfl | rfl <;> tauto)
      (fun s hadj ha' hb' ↦ hChild s hadj xIn xOut ha' hb' hne) LMid
      ((Finset.nodup_toList _).filter _)
      fun s hs ↦ ⟨(hFil hs).1, (of_decide_eq_true (hFil hs).2).2⟩
    obtain ⟨ROut, hLOut_ab, hxOut_not_SOut, hPairOut, hCovOut⟩ := branch_realized F hTD hinter r
      xIn xMid xOut hxIn hxMid hxOut hxMid_in.symm hne.symm hxMid_out.symm hXr
      (fun s hadj ha' hb' ↦ hChild s hadj xIn xMid ha' hb' hxMid_in.symm) LOut
      ((Finset.nodup_toList _).filter _) fun s hs ↦ ⟨(hFil hs).1, fun hxOutS ↦ by
        have hi := hinter (hFil hs).1; have hm := of_decide_eq_true (hFil hs).2
        rw [Set.inter_eq_left.mpr (fun z hz ↦ by
          rcases hXr z hz with rfl | rfl | rfl
          exacts [hm.1, hm.2, hxOutS]), (hbags r).2] at hi; omega⟩
    have hSubInter : ∀ (A B : Set U) (L₁ L₂ : List I) (P : Set U), A ⊆ X r → B ⊆ X r →
        (∀ s ∈ L₁, T.Adj r s) → (∀ s ∈ L₂, T.Adj r s) → (∀ s₁ ∈ L₁, ∀ s₂ ∈ L₂, s₁ ≠ s₂) →
        (∀ z ∈ X r, z ∉ P → z ∉ A ∪ ⋃ s ∈ L₁, Vbr s ∨ z ∉ B ∪ ⋃ s ∈ L₂, Vbr s) →
        (A ∪ ⋃ s ∈ L₁, Vbr s) ∩ (B ∪ ⋃ s ∈ L₂, Vbr s) ⊆ P :=
      fun A B L₁ L₂ P hAX hBX hL₁ hL₂ hd hNot u hu ↦ by_contra fun huP ↦
        (hNot u (union_bridge_inter_root hTD hAX hBX hL₁ hL₂ hd hu) huP).elim (· hu.1) (· hu.2)
    obtain ⟨ROI, hInOut, hInIn⟩ := series_glue_one ROut RIn (hSubInter {xIn, xMid} {xMid, xOut}
      LOut LIn {xMid} (hPairR hxIn hxMid) (hPairR hxMid hxOut) (fun s hs ↦ (hLOut_ab s hs).1)
      (fun s hs ↦ (hLIn_ab s hs).1) (fun s₁ hs₁ s₂ hs₂ heq ↦
        of_decide_eq_true (hFil hs₂).2 (heq ▸ (of_decide_eq_true (hFil hs₁).2).1))
      (fun z hz hzM ↦ by
        rcases hXr z hz with rfl | rfl | rfl
        exacts [.inr hxIn_not_SIn, absurd rfl hzM, .inl hxOut_not_SOut]))
    have hMidInter : ∀ (B : Set U) (L₂ : List I), B ⊆ X r → (∀ s ∈ L₂, T.Adj r s) →
        (∀ s ∈ L₂, xMid ∈ X s) →
        ({xIn, xOut} ∪ ⋃ s ∈ LMid, Vbr s) ∩ (B ∪ ⋃ s ∈ L₂, Vbr s) ⊆ {xIn, xOut} :=
      fun B L₂ hBX hL₂ hM ↦ hSubInter {xIn, xOut} B LMid L₂ {xIn, xOut}
        (hPairR hxIn hxOut) hBX (fun s hs ↦ (hLMid_ab s hs).1) hL₂
        (fun s₁ hs₁ s₂ hs₂ heq ↦ (of_decide_eq_true (hFil hs₁).2).2 (heq ▸ hM s₂ hs₂))
        (fun z hz hzIO ↦ .inl (by
          rcases hXr z hz with rfl | rfl | rfl
          exacts [absurd (.inl rfl) hzIO, hxMid_not_SMid, absurd (.inr rfl) hzIO]))
    obtain ⟨R, hInMid, hInOI⟩ := parallel_glue_one RMid ROI
      (Set.inter_union_distrib_left _ _ _ ▸ Set.union_subset
        (hMidInter {xIn, xMid} LOut (hPairR hxIn hxMid)
          (fun s hs ↦ (hLOut_ab s hs).1) (fun s hs ↦ (hLOut_ab s hs).2.2))
        (hMidInter {xMid, xOut} LIn (hPairR hxMid hxOut)
          (fun s hs ↦ (hLIn_ab s hs).1) (fun s hs ↦ (hLIn_ab s hs).2.1)))
    have hPartN : ∀ s ∈ N, s ∈ LIn ∨ s ∈ LMid ∨ s ∈ LOut := fun s hs ↦ by
      by_cases h1 : xIn ∈ X s <;> by_cases h2 : xMid ∈ X s <;> simp [LIn, LMid, LOut, hs, h1, h2]
    have hUniv : ({xIn, xOut} ∪ ⋃ s ∈ LMid, Vbr s) ∪
        (({xIn, xMid} ∪ ⋃ s ∈ LOut, Vbr s) ∪ ({xMid, xOut} ∪ ⋃ s ∈ LIn, Vbr s)) = Set.univ := by
      ext u; simp only [Set.mem_univ, iff_true]
      rcases (univ_eq_root_union_neighborList hTD r ▸ Set.mem_univ u) with huR | huN
      · rcases hXr u huR with rfl | rfl | rfl
        exacts [.inl (.inl (.inl rfl)), .inr (.inl (.inl (.inr rfl))), .inl (.inl (.inr rfl))]
      · rcases Set.mem_iUnion₂.mp huN with ⟨s, hs, huV⟩
        let m : ∀ {L : List I}, s ∈ L → u ∈ ⋃ s' ∈ L, Vbr s' :=
          fun h ↦ Set.mem_iUnion₂.mpr ⟨s, h, huV⟩
        rcases hPartN s hs with hs | hs | hs
        exacts [.inr (.inr (.inr (m hs))), .inl (.inr (m hs)), .inr (.inl (.inr (m hs)))]
    refine ⟨R.B, R.mem, R.simp, R.toIsoUniv hUniv fun u v _ _ huv ↦ ?_, R.inEq, R.outEq⟩
    rcases adj_mem_root_or_neighbor hTD r huv with ⟨huR, hvR⟩ | ⟨s, hrs, huV, hvV⟩
    · let eOut := fun {x y} hx hy h ↦ hInOI _ _ (hInOut _ _ (hPairOut x y hx hy h))
      let eIn := fun {x y} hx hy h ↦ hInOI _ _ (hInIn _ _ (hPairIn x y hx hy h))
      let eMid := fun {x y} hx hy h ↦ hInMid _ _ (hPairMid x y hx hy h)
      rcases hXr u huR with rfl | rfl | rfl <;> rcases hXr v hvR with rfl | rfl | rfl
      exacts [absurd rfl (F.ne_of_adj huv), eOut (.inl rfl) (.inr rfl) huv,
        eMid (.inl rfl) (.inr rfl) huv, eOut (.inr rfl) (.inl rfl) huv,
        absurd rfl (F.ne_of_adj huv), eIn (.inl rfl) (.inr rfl) huv,
        eMid (.inr rfl) (.inl rfl) huv, eIn (.inr rfl) (.inl rfl) huv,
        absurd rfl (F.ne_of_adj huv)]
    · rcases hPartN s (Finset.mem_toList.mpr ((mem_neighborFinset T r s).mpr hrs)) with
        hs | hs | hs
      exacts [hInOI _ _ (hInIn _ _ (hCovIn s hs u v huV hvV huv)),
        hInMid _ _ (hCovMid s hs u v huV hvV huv),
        hInOI _ _ (hInOut _ _ (hCovOut s hs u v huV hvV huv))]

/-- **Proposition `prop:l1plus`**: a finite simple graph `F` underlies a simple bilabelled graph
in $\mathcal{L}_1^+$ if and only if `F.HasTreewidthLe 2`. -/
theorem underlyingLasserrePlus_one_iff_hasTreewidthLe_two {U : Type} [Finite U]
    (F : SimpleGraph U) : UnderlyingSimple (InLasserrePlus 1) F ↔ F.HasTreewidthLe 2 := by
  refine ⟨hasTreewidthLe_of_underlyingLasserrePlus le_rfl, fun hF ↦ ?_⟩
  by_cases hcard : Nat.card U ≤ 2
  · exact underlyingLasserrePlus_of_hasTreewidthLe le_rfl
      (SimpleGraph.treewidth_le_iff.mp (F.treewidth_le_natCard_sub_one.trans (by omega)))
  · obtain ⟨n, T, X, hTD, hbags, hinter⟩ :=
      exists_treeDecomposition_card_eq_of_treewidth_le hF (by omega : 2 + 1 ≤ Nat.card U)
    rcases hTD.isTree.connected.nonempty with ⟨r⟩
    obtain ⟨xIn, hxIn, xOut, hxOut, hne⟩ :=
      (Set.one_lt_ncard (hbags r).1).mp (by rw [(hbags r).2]; omega)
    obtain ⟨B, hB_mem, hB_simp, e, _⟩ :=
      tree_decomposition_realization_two (Nat.card (Fin n)) F T X rfl hTD hbags hinter
        r xIn xOut hxIn hxOut hne
    exact .inr ⟨B, hB_mem, hB_simp, ⟨e.symm⟩⟩

/-- **Proposition `prop:l1plus` (numeric treewidth form)**: `UnderlyingSimple (InLasserrePlus 1) F`
if and only if `F.treewidth ≤ 2`. -/
theorem underlyingLasserrePlus_one_iff_treewidth_le_two {U : Type} [Finite U]
    (F : SimpleGraph U) : UnderlyingSimple (InLasserrePlus 1) F ↔ F.treewidth ≤ 2 :=
  (underlyingLasserrePlus_one_iff_hasTreewidthLe_two F).trans SimpleGraph.treewidth_le_iff.symm

private def equivHomCompleteGraphOne {V : Type*} (G : SimpleGraph V) :
    (completeGraph (Fin 1) →g G) ≃ V :=
  ⟨fun f ↦ f 0, fun v ↦ ⟨fun _ ↦ v, fun {a b} hab ↦ absurd (Subsingleton.elim a b) hab⟩,
    fun f ↦ by ext x; rw [Fin.eq_zero x]; rfl, fun _ ↦ rfl⟩
private lemma homTensor_trace_eq_homCount {U : Type*} [Fintype U]
    (F : BilabelledGraph 1 1) (K : SimpleGraph U) :
    (F.homTensor K).trace = (((atomicI 1 0 1).parallel F).graph.homCount K : ℂ) := by
  classical
  rw [← BilabelledGraph.homTensor_soe ((atomicI 1 0 1).parallel F) K]
  simp only [BilabelledGraph.homTensor_parallel, Matrix.hadamard_apply, homTensor_atomicI]
  have h0 : (0 : Fin 2) = joinFin 1 (.inl 0) := by decide
  have h1 : (1 : Fin 2) = joinFin 1 (.inr 0) := by decide
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [h0, h1, concatTuple_inl, concatTuple_inr]
  rw [Finset.sum_eq_single x (fun y _ hyx ↦ ?_) (fun hx ↦ absurd (Finset.mem_univ x) hx)]
  · simp
  · simp [show x 0 ≠ y 0 from fun hxy ↦ hyx (funext fun i ↦ by rw [Fin.eq_zero i, hxy])]
private noncomputable def D1 : BilabelledGraph 1 1 :=
  (atomicI 1 0 1).parallel ((atomicA 1 0 1).series (atomicJ 1))
private lemma inLasserre_D1 : InLasserre 1 D1 := .parallelAtomic (isAtomic_atomicI 1 0 1)
  (.series (.atomic (isAtomic_atomicA 1 0 1)) (.atomic (isAtomic_atomicJ 1)))
private def wordProd {R : Type*} [Ring R] : ∀ {k : ℕ}, (Fin (k + 1) → Bool) → R → R → R
  | 0, w, X, Y => if w 0 then X else Y
  | _ + 1, w, X, Y => (if w 0 then X else Y) * wordProd (fun j ↦ w j.succ) X Y
private def wordSign : ∀ {k : ℕ}, (Fin (k + 1) → Bool) → ℂ
  | 0, w => if w 0 then 1 else -1
  | _ + 1, w => (if w 0 then 1 else -1) * wordSign (fun j ↦ w j.succ)
private lemma pow_sub_eq_sum_words {R : Type*} [Ring R] [Module ℂ R]
    [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] (X Y : R) :
    ∀ k : ℕ, (X - Y) ^ (k + 1) = ∑ w : Fin (k + 1) → Bool, wordSign w • wordProd w X Y
  | 0 => by
    let e : (Fin 1 → Bool) ≃ Bool :=
      ⟨fun w ↦ w 0, fun b _ ↦ b, fun w ↦ funext fun i ↦ by rw [Fin.eq_zero i], fun _ ↦ rfl⟩
    rw [pow_one, Fintype.sum_equiv e (fun w ↦ wordSign w • wordProd w X Y)
      (fun b ↦ (if b then (1 : ℂ) else -1) • (if b then X else Y)) (fun _ ↦ rfl)]
    simp [sub_eq_add_neg]
  | k + 1 => by
    rw [pow_succ', pow_sub_eq_sum_words X Y k]
    let e : (Fin (k + 2) → Bool) ≃ Bool × (Fin (k + 1) → Bool) :=
      ⟨fun w ↦ (w 0, fun j ↦ w j.succ), fun p ↦ Fin.cons p.1 p.2,
        fun w ↦ Fin.cons_self_tail w, fun ⟨_, _⟩ ↦ rfl⟩
    rw [Fintype.sum_equiv e (fun w ↦ wordSign w • wordProd w X Y)
      (fun p : Bool × (Fin (k + 1) → Bool) ↦ ((if p.1 then (1 : ℂ) else -1) * wordSign p.2) •
        ((if p.1 then X else Y) * wordProd p.2 X Y)) (fun _ ↦ rfl),
      Fintype.sum_prod_type, Fintype.sum_bool, sub_mul, Finset.mul_sum, Finset.mul_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ ↦ mul_smul_comm _ _ _)
      (Finset.sum_congr rfl fun x _ ↦ by rw [neg_smul, mul_smul_comm])
private noncomputable def wordGraph : ∀ {k : ℕ}, (Fin (k + 1) → Bool) → BilabelledGraph 1 1
  | 0, w => if w 0 then D1 else atomicA 1 0 1
  | _ + 1, w => (if w 0 then D1 else atomicA 1 0 1).series (wordGraph fun j ↦ w j.succ)
private lemma inLasserre_wordGraph : ∀ {k : ℕ} (w : Fin (k + 1) → Bool), InLasserre 1 (wordGraph w)
  | 0, w => by dsimp [wordGraph]; split_ifs
               exacts [inLasserre_D1, .atomic (isAtomic_atomicA 1 0 1)]
  | _ + 1, w => .series (by split_ifs; exacts [inLasserre_D1, .atomic (isAtomic_atomicA 1 0 1)])
      (inLasserre_wordGraph _)
private lemma homTensor_wordGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∀ {k : ℕ} (w : Fin (k + 1) → Bool),
      (wordGraph w).homTensor G = wordProd w (D1.homTensor G) ((atomicA 1 0 1).homTensor G)
  | 0, w => by dsimp [wordGraph, wordProd]; split_ifs <;> rfl
  | _ + 1, w => by
    dsimp [wordGraph, wordProd]; rw [BilabelledGraph.homTensor_series, homTensor_wordGraph G]
    split_ifs <;> rfl
private lemma D1_sub_A1_homTensor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : Fin 1 → V) :
    D1.homTensor G u v - (atomicA 1 0 1).homTensor G u v = (G.lapMatrix ℝ (u 0) (v 0) : ℂ) := by
  have h0 : (0 : Fin 2) = joinFin 1 (.inl 0) := by decide
  have h1 : (1 : Fin 2) = joinFin 1 (.inr 0) := by decide
  have hAJ : ((atomicA 1 0 1).series (atomicJ 1)).homTensor G u v = (G.degree (u 0) : ℂ) := by
    rw [BilabelledGraph.homTensor_series, Matrix.mul_apply]
    simp_rw [homTensor_atomicA, homTensor_atomicJ, mul_one, h0, h1, concatTuple_inl,
      concatTuple_inr]
    let e : (Fin 1 → V) ≃ V :=
      ⟨fun y ↦ y 0, fun w _ ↦ w, fun y ↦ funext fun i ↦ by rw [Fin.eq_zero i], fun _ ↦ rfl⟩
    rw [Fintype.sum_equiv e (fun y : Fin 1 → V ↦ if G.Adj (u 0) (y 0) then (1 : ℂ) else 0)
      (fun w ↦ if G.Adj (u 0) w then (1 : ℂ) else 0) (fun _ ↦ rfl)]
    exact (G.degree_eq_sum_if_adj (R := ℂ) (u 0)).symm
  rw [D1, BilabelledGraph.homTensor_parallel, Matrix.hadamard_apply, homTensor_atomicI,
    homTensor_atomicA, hAJ, h0, h1, concatTuple_inl, concatTuple_inr]
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    SimpleGraph.adjMatrix_apply, Complex.ofReal_sub, Matrix.diagonal_apply]
  split_ifs <;> simp
private lemma reindex_pow {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Semiring R] (M : Matrix α α R) (e : α ≃ β) :
    ∀ n : ℕ, (M.reindex e e) ^ n = (M ^ n).reindex e e
  | 0 => by ext a b; simp [Matrix.one_apply]
  | n + 1 => by
    rw [pow_succ, pow_succ, reindex_pow M e n]; ext a b
    simp only [Matrix.mul_apply, Matrix.reindex_apply]
    exact Fintype.sum_equiv e.symm _ (fun y ↦ (M ^ n) (e.symm a) y * M y (e.symm b)) fun _ ↦ rfl
private lemma matrix_map_pow {m R S : Type*} [Fintype m] [DecidableEq m] [Semiring R]
    [Semiring S] (f : R →+* S) (M : Matrix m m R) : ∀ n : ℕ, (M.map f) ^ n = (M ^ n).map f
  | 0 => by ext a b; simp [Matrix.one_apply, apply_ite f]
  | n + 1 => by rw [pow_succ, pow_succ, matrix_map_pow f M n, Matrix.map_mul]
private lemma trace_lapMatrix_pow_succ_eq_words {U : Type*} [Fintype U] [DecidableEq U]
    (K : SimpleGraph U) [DecidableRel K.Adj] (k : ℕ) : ((K.lapMatrix ℝ ^ (k + 1)).trace : ℂ) =
      ∑ w : Fin (k + 1) → Bool, wordSign w * ((wordGraph w).homTensor K).trace := by
  let e : (Fin 1 → U) ≃ U :=
    ⟨fun y ↦ y 0, fun w _ ↦ w, fun y ↦ funext fun j ↦ by rw [Fin.eq_zero j], fun _ ↦ rfl⟩
  have hLC : D1.homTensor K - (atomicA 1 0 1).homTensor K =
      ((K.lapMatrix ℝ).reindex e.symm e.symm).map Complex.ofRealHom := by
    ext a b; exact D1_sub_A1_homTensor K a b
  have htr : ((K.lapMatrix ℝ ^ (k + 1)).trace : ℂ) =
      ((D1.homTensor K - (atomicA 1 0 1).homTensor K) ^ (k + 1)).trace := by
    rw [hLC, matrix_map_pow, reindex_pow]
    simp only [Matrix.trace, Matrix.diag_map, Matrix.reindex_apply, Complex.ofReal_sum]
    exact (Fintype.sum_equiv e _ (fun y ↦ ((K.lapMatrix ℝ ^ (k + 1)) y y : ℂ)) fun _ ↦ rfl).symm
  rw [htr, pow_sub_eq_sum_words, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Matrix.trace_smul, homTensor_wordGraph K w, smul_eq_mul]
private lemma trace_lapMatrix_pow_eq {V : Type u} {W : Type v}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hcard : Fintype.card V = Fintype.card W)
    (h : HomIndistBilabelled (InLasserre 1) G H) (i : ℕ) :
    (G.lapMatrix ℝ ^ i).trace = (H.lapMatrix ℝ ^ i).trace := by
  cases i with
  | zero => simp [Matrix.trace_one, hcard]
  | succ k =>
    apply Complex.ofReal_injective
    rw [trace_lapMatrix_pow_succ_eq_words G k, trace_lapMatrix_pow_succ_eq_words H k]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [homTensor_trace_eq_homCount, homTensor_trace_eq_homCount,
      h _ (.parallelAtomic (isAtomic_atomicI 1 0 1) (inLasserre_wordGraph w))]
private lemma rank_lapMatrix_eq_card_ne_zero {U : Type*} [Fintype U] [DecidableEq U]
    (K : SimpleGraph U) [DecidableRel K.Adj] : (K.lapMatrix ℝ).rank =
      ((Finset.univ.val.map (K.isHermitian_lapMatrix ℝ).eigenvalues).filter (· ≠ 0)).card := by
  rw [(K.isHermitian_lapMatrix ℝ).rank_eq_card_non_zero_eigs, Fintype.card_subtype,
    Multiset.filter_map, Multiset.card_map]; rfl
private lemma rank_add_card_connectedComponent {U : Type*} [Fintype U] [DecidableEq U]
    (K : SimpleGraph U) [DecidableRel K.Adj] :
    (K.lapMatrix ℝ).rank + Nat.card K.ConnectedComponent = Fintype.card U := by
  classical
  rw [Nat.card_eq_fintype_card, K.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]
  have hrn := LinearMap.finrank_range_add_finrank_ker (K.lapMatrix ℝ).toLin'
  rwa [Module.finrank_pi] at hrn
private lemma connected_iff_card_connectedComponent_eq_one {U : Type*} [Finite U] [Nonempty U]
    (K : SimpleGraph U) : K.Connected ↔ Nat.card K.ConnectedComponent = 1 := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  have : Nonempty K.ConnectedComponent := ⟨K.connectedComponentMk (Classical.arbitrary U)⟩
  rw [Nat.card_eq_fintype_card]
  refine ⟨fun hK ↦ le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr ⟨fun c₁ c₂ ↦ by
      obtain ⟨u, rfl⟩ := Quot.exists_rep c₁; obtain ⟨v, rfl⟩ := Quot.exists_rep c₂
      exact ConnectedComponent.eq.mpr (hK.preconnected u v)⟩) Fintype.card_pos,
    fun hc ↦ ⟨fun u v ↦ ConnectedComponent.eq.mp
      ((Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hc)).elim _ _)⟩⟩

/-- **Corollary `lem:connected`**: if `G` and `H` are homomorphism indistinguishable over the simple
graphs underlying $\mathcal{L}_1$, then `G` is connected if and only if `H` is connected. -/
theorem connected_iff_of_homIndist_lasserre_one {V : Type u} {W : Type v}
    [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (h : HomIndistSimple (UnderlyingSimple (InLasserre 1)) G H) :
    G.Connected ↔ H.Connected := by
  have hcardVW : Nat.card V = Nat.card W := by
    rw [← Nat.card_congr (equivHomCompleteGraphOne G),
      ← Nat.card_congr (equivHomCompleteGraphOne H)]
    exact h (completeGraph (Fin 1)) (underlyingLasserre_of_hasTreewidthLe le_rfl
      (SimpleGraph.treewidth_le_iff.mp (by simp [SimpleGraph.treewidth_completeGraph_fin])))
  rcases isEmpty_or_nonempty V with hV | hV
  · have : Fintype W := Fintype.ofFinite W
    have hW : IsEmpty W := Fintype.card_eq_zero_iff.mp
      (by simpa [Nat.card_eq_fintype_card] using hcardVW.symm)
    exact ⟨fun hG ↦ False.elim (hV.false hG.nonempty.some),
      fun hH ↦ False.elim (hW.false hH.nonempty.some)⟩
  · have hW : Nonempty W := (Nat.card_pos_iff.mp (hcardVW ▸ Nat.card_pos (α := V))).1
    let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
    let _ : DecidableEq V := Classical.decEq V; let _ : DecidableEq W := Classical.decEq W
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    let _ : DecidableRel H.Adj := Classical.decRel H.Adj
    have hcard : Fintype.card V = Fintype.card W := by
      simpa only [Nat.card_eq_fintype_card] using hcardVW
    have hBil : HomIndistBilabelled (InLasserre 1) G H :=
      (homIndistSimple_underlyingSimple_iff (InLasserre 1) G H).mp h
    let sG : Multiset ℝ := Finset.univ.val.map (G.isHermitian_lapMatrix ℝ).eigenvalues
    let sH : Multiset ℝ := Finset.univ.val.map (H.isHermitian_lapMatrix ℝ).eigenvalues
    have hpow : (fun j : ℕ ↦ (sG.map (· ^ j)).sum) = fun j : ℕ ↦ (sH.map (· ^ j)).sum := by
      ext j; simp only [sG, sH, Multiset.map_map, Function.comp_def]
      have hG := (G.isHermitian_lapMatrix ℝ).trace_pow_eq_sum_eigenvalues_pow j
      have hH := (H.isHermitian_lapMatrix ℝ).trace_pow_eq_sum_eigenvalues_pow j
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hG hH
      exact hG.symm.trans ((trace_lapMatrix_pow_eq hcard hBil j).trans hH)
    have hs_eq : sG = sH := by
      have hpoly : TauCeti.newtonPolynomial (fun j ↦ (sG.map (· ^ j)).sum) (Multiset.card sG) =
          TauCeti.newtonPolynomial (fun j ↦ (sH.map (· ^ j)).sum) (Multiset.card sH) := by
        rw [hpow]; congr 1; simpa [sG, sH] using hcard
      have hroots := congrArg Polynomial.roots hpoly
      rwa [TauCeti.roots_newtonPolynomial_sum_map_pow sG,
        TauCeti.roots_newtonPolynomial_sum_map_pow sH] at hroots
    have hrank_eq : (G.lapMatrix ℝ).rank = (H.lapMatrix ℝ).rank := by
      rw [rank_lapMatrix_eq_card_ne_zero G, rank_lapMatrix_eq_card_ne_zero H]
      exact congrArg (fun m : Multiset ℝ ↦ (m.filter (· ≠ 0)).card) hs_eq
    have hcomp_eq : Nat.card G.ConnectedComponent = Nat.card H.ConnectedComponent := by
      have hG := rank_add_card_connectedComponent G; have hH := rank_add_card_connectedComponent H
      omega
    rw [connected_iff_card_connectedComponent_eq_one G,
      connected_iff_card_connectedComponent_eq_one H, hcomp_eq]

/-- **Corollary `lem:connected` (Lasserre feasibility form)**: `LasserreEquiv 1 G H` implies
`G.Connected ↔ H.Connected`. -/
theorem connected_iff_of_lasserreEquiv_one {V : Type u} {W : Type v}
    [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (h : LasserreEquiv 1 G H) : G.Connected ↔ H.Connected :=
  connected_iff_of_homIndist_lasserre_one
    ((lasserreEquiv_iff_homIndistSimple_inLasserre le_rfl G H).mp h)

/-- **Theorem `thm:main4`**: `LasserreEquiv 1 G H ↔ HomIndistSimple IsOuterplanar G H`. -/
theorem lasserreEquiv_one_iff_homIndist_isOuterplanar {V : Type u} {W : Type v}
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    LasserreEquiv 1 G H ↔ HomIndistSimple IsOuterplanar G H := by
  rw [homIndist_lasserre_equiv le_rfl]
  exact ⟨fun h {U} _ F hF ↦ h F ((underlyingLasserre_one_iff_isOuterplanar F).mpr hF),
    fun h {U} _ F hF ↦ h F ((underlyingLasserre_one_iff_isOuterplanar F).mp hF)⟩

/-- **Theorem `thm:main`**: for `t ≥ 1`, level-`3t` Sherali--Adams implies level-`t` Lasserre,
level-`t` Lasserre implies level-`t` Sherali--Adams, and `3t - 1` is sharp. -/
theorem lasserre_sheraliAdams_sandwiched_and_sharp (t : ℕ) (ht : 1 ≤ t) :
    (∀ {V : Type u} {W : Type v} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W},
      SheraliAdamsEquiv (3 * t) G H → LasserreEquiv t G H) ∧
    (∀ {V : Type u} {W : Type v} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W},
      LasserreEquiv t G H → SheraliAdamsEquiv t G H) ∧
    (∃ (V W : Type) (_ : Finite V) (_ : Finite W) (G : SimpleGraph V) (H : SimpleGraph W),
      SheraliAdamsEquiv (3 * t - 1) G H ∧ ¬ LasserreEquiv t G H) :=
  ⟨fun hSA ↦ sheraliAdamsEquiv_3t_implies_lasserreEquiv ht hSA,
   fun hL ↦ lasserreEquiv_implies_sheraliAdamsEquiv ht hL,
   exists_sheraliAdamsEquiv_not_lasserreEquiv t ht⟩

/-- Inclusion $\mathcal{OP} \subseteq \mathcal{L}_t$ (`fig:relationship`): for every `t ≥ 1`, every
outerplanar finite simple graph underlies a simple bilabelled graph in $\mathcal{L}_t$. -/
theorem underlyingLasserre_of_isOuterplanar {t : ℕ} (ht : 1 ≤ t) {U : Type} [Finite U]
    {F : SimpleGraph U} (hF : IsOuterplanar F) : UnderlyingSimple (InLasserre t) F :=
  underlyingLasserre_mono le_rfl ht ((underlyingLasserre_one_iff_isOuterplanar F).mpr hF)

/-- Implication in `fig:relationship`: for `t ≥ 1`, `LasserreEquiv t G H` implies homomorphism
indistinguishability over all outerplanar graphs. -/
theorem lasserreEquiv_implies_homIndistSimple_isOuterplanar {t : ℕ} (ht : 1 ≤ t)
    {V : Type u} {W : Type v} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hL : LasserreEquiv t G H) : HomIndistSimple IsOuterplanar G H := by
  rw [homIndist_lasserre_equiv ht] at hL
  exact fun {U} _ F hF ↦ hL F (underlyingLasserre_of_isOuterplanar ht hF)

/-- Inclusion $\mathcal{TW}_{\max\{2t-1, 2\}} \subseteq \mathcal{L}_t^+$ (`fig:relationship`):
for every `t ≥ 1`, every finite simple graph of treewidth at most $\max\{2t-1, 2\}$ underlies a
simple bilabelled graph in $\mathcal{L}_t^+$. -/
theorem underlyingLasserrePlus_of_hasTreewidthLe_max {t : ℕ} (ht : 1 ≤ t) {U : Type} [Finite U]
    {F : SimpleGraph U} (hF : F.HasTreewidthLe (max (2 * t - 1) 2)) :
    UnderlyingSimple (InLasserrePlus t) F := by
  by_cases ht1 : t = 1
  · subst ht1
    exact (underlyingLasserrePlus_one_iff_hasTreewidthLe_two F).mpr (by simpa using hF)
  · have hle : max (2 * t - 1) 2 = 2 * t - 1 := by omega
    exact underlyingLasserrePlus_of_hasTreewidthLe ht (hle ▸ hF)

/-- Implication in `fig:relationship`: for `t ≥ 1`, `LasserrePlusEquiv t G H` implies
`SheraliAdamsEquiv (max (2 * t) 3) G H`. -/
theorem lasserrePlusEquiv_implies_sheraliAdamsEquiv_max {t : ℕ} (ht : 1 ≤ t)
    {V : Type u} {W : Type v} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hLp : LasserrePlusEquiv t G H) : SheraliAdamsEquiv (max (2 * t) 3) G H := by
  rw [sheraliAdamsEquiv_iff_homIndistSimple_treewidth (by omega : 1 ≤ max (2 * t) 3)]
  rw [homIndist_lasserrePlus_equiv ht] at hLp
  intro U _ F hF
  have hF' : F.HasTreewidthLe (max (2 * t - 1) 2) := by
    rwa [show max (2 * t) 3 - 1 = max (2 * t - 1) 2 by omega] at hF
  exact hLp F (underlyingLasserrePlus_of_hasTreewidthLe_max ht hF')

private theorem lasserrePlusEquiv_refl_of_finite (t : ℕ) {V : Type*} [Finite V]
    (G : SimpleGraph V) : LasserrePlusEquiv t G G := by
  rw [lasserrePlusEquiv_def]
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableEq V := Classical.decEq V
  let w : Finset (V × V) → Prop := fun I ↦ ∀ p ∈ I, p.1 = p.2
  let _ : DecidablePred w := Classical.decPred w
  let val : Finset (V × V) → ℝ := fun I ↦ if w I then 1 else 0
  let u : {I : Finset (V × V) // I.card ≤ t} → ℝ := fun I ↦ if w I.1 then 1 else 0
  have hpsd : (Matrix.of fun I J : {I : Finset (V × V) // I.card ≤ t} ↦
      val (I.1 ∪ J.1)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by
        ext I J
        dsimp only [Matrix.conjTranspose_apply, Matrix.of_apply, val]
        rw [star_trivial, Finset.union_comm])
      fun x ↦ ?_
    have hsq : 0 ≤ (∑ I : {I : Finset (V × V) // I.card ≤ t}, u I * x I) ^ 2 := sq_nonneg _
    convert hsq using 1
    simp only [dotProduct, Matrix.mulVec, star_trivial, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
    have hIJ : w (I.1 ∪ J.1) ↔ w I.1 ∧ w J.1 := Finset.forall_mem_union
    by_cases hI : w I.1 <;> by_cases hJ : w J.1 <;> simp [val, u, hIJ, hI, hJ]; ring
  refine ⟨⟨val, hpsd, fun I _ g ↦ ?_, fun I _ h ↦ ?_, fun I _ hnot ↦ ?_, by simp [val, w]⟩,
    fun I _ ↦ by dsimp only [val]; split_ifs <;> norm_num⟩
  · by_cases hI : w I
    · have hsum : ∀ h : V, val (insert (g, h) I) = if h = g then 1 else 0 := fun h ↦ by
        have hw : w (insert (g, h) I) ↔ h = g :=
          ⟨fun hw ↦ (hw (g, h) (Finset.mem_insert_self _ _)).symm, fun heq p hp ↦
            (Finset.mem_insert.mp hp).elim (fun hpg ↦ hpg ▸ heq.symm) (hI p)⟩
        dsimp only [val]; exact if_congr hw rfl rfl
      simp_rw [hsum]; simp [val, hI]
    · have hz : ∀ h : V, val (insert (g, h) I) = 0 := fun h ↦ by
        have hnot : ¬ w (insert (g, h) I) := fun hw ↦ hI fun p hp ↦
          hw p (Finset.mem_insert_of_mem hp)
        simp [val, hnot]
      simp [val, hI, hz]
  · by_cases hI : w I
    · have hsum : ∀ g : V, val (insert (g, h) I) = if g = h then 1 else 0 := fun g ↦ by
        have hw : w (insert (g, h) I) ↔ g = h :=
          ⟨fun hw ↦ hw (g, h) (Finset.mem_insert_self _ _), fun heq p hp ↦
            (Finset.mem_insert.mp hp).elim (fun hpg ↦ hpg ▸ heq) (hI p)⟩
        dsimp only [val]; exact if_congr hw rfl rfl
      simp_rw [hsum]; simp [val, hI]
    · have hz : ∀ g : V, val (insert (g, h) I) = 0 := fun g ↦ by
        have hnot : ¬ w (insert (g, h) I) := fun hw ↦ hI fun p hp ↦
          hw p (Finset.mem_insert_of_mem hp)
        simp [val, hnot]
      simp [val, hI, hz]
  · by_cases hI : w I
    · exfalso; apply hnot; intro p hp q hq; simp [hI p hp, hI q hq]
    · simp [val, hI]

/-- Non-degenerate reflexivity witness: for every `t : ℕ`, the complete graph $K_3$ satisfies
`LasserrePlusEquiv t K_3 K_3` via the canonical diagonal $\{0, 1\}$-valued Lasserre solution. -/
theorem lasserrePlusEquiv_refl_completeGraph (t : ℕ) :
    LasserrePlusEquiv t (completeGraph (Fin 3)) (completeGraph (Fin 3)) :=
  lasserrePlusEquiv_refl_of_finite t (completeGraph (Fin 3))

/-- Non-degenerate positive and negative joint witnesses for the main relations on $K_3$ and $K_4$
(`G ≠ ⊥`, `H ≠ ⊥`, `t ≥ 1`). -/
theorem nondegenerate_hierarchy_witnesses (t : ℕ) (ht : 1 ≤ t) :
    let G := completeGraph (Fin 3)
    let H := completeGraph (Fin 4)
    G ≠ ⊥ ∧ H ≠ ⊥ ∧
      LasserrePlusEquiv t G G ∧ LasserreEquiv t G G ∧ SheraliAdamsEquiv t G G ∧
      KIsomorphic (fun {_} _ ↦ IsSPlus) t G G ∧ KIsomorphic (fun {_} _ ↦ IsDNN) t G G ∧
      (∃ Φ, IsKIsomorphismMap (fun {_} _ ↦ IsSPlus) t G G Φ) ∧
      (∃ Φ, IsKIsomorphismMap (fun {_} _ ↦ IsDNN) t G G Φ) ∧
      PartiallyTEquivalent t G G ∧ TEquivalent t G G ∧
      MWLEquiv t G G ∧ MTEquiv t G G ∧ CountingEquiv t G G ∧ WLEquiv t G G ∧
      IsOuterplanar G ∧ ¬ IsOuterplanar H ∧ ¬ LasserreEquiv t G H := by
  intro G H
  have hLp : LasserrePlusEquiv t G G := lasserrePlusEquiv_refl_completeGraph t
  have hL : LasserreEquiv t G G := hLp.toLasserre
  have hSA : SheraliAdamsEquiv t G G := hL.toSheraliAdams ht
  have hT := lasserreEquiv_tfae ht G G
  have hTp := lasserrePlusEquiv_tfae ht G G
  have hMWL := lasserrePlusEquiv_mwl_mt_tfae ht G G
  have hSAT := sheraliAdamsEquiv_tfae ht G G
  have hGne : G ≠ ⊥ := fun h ↦ by
    have h01 : G.Adj (0 : Fin 3) 1 := by decide
    rw [h] at h01; exact h01
  have hHne : H ≠ ⊥ := fun h ↦ by
    have h01 : H.Adj (0 : Fin 4) 1 := by decide
    rw [h] at h01; exact h01
  have hnotL : ¬ LasserreEquiv t G H := fun hLH ↦ by
    have hK := (lasserreEquiv_iff_kIsomorphic_sPlus ht G H).mp hLH
    have hcard := KIsomorphic.card_eq_card ht hK
    simp only [Nat.card_fin] at hcard; omega
  exact ⟨hGne, hHne, hLp, hL, hSA, (hT.out 1 2).mp hL, (hTp.out 1 2).mp hLp,
    (hT.out 1 3).mp hL, (hTp.out 1 3).mp hLp, (hT.out 1 4).mp hL, (hTp.out 1 4).mp hLp,
    (hMWL.out 1 2).mp hLp, (hMWL.out 1 4).mp hLp, (hSAT.out 1 2).mp hSA,
    (hSAT.out 1 4).mp hSA, isOuterplanar_of_card_le_three G (by simp),
    fun hOP ↦ hOP.1 (SimpleGraph.IsMinor.of_le le_rfl), hnotL⟩

end Papers.arxiv_2302_10538
