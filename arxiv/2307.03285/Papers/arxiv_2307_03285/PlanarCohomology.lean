module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Bérczi-Kovács, András Frank, "A
   network flow approach to a common generalization of Clar and Fries numbers",
   arXiv:2307.03285, https://arxiv.org/abs/2307.03285, DOI:
   https://doi.org/10.1016/j.disc.2024.114145. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.DegreeFormula
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.Duality
public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2307_03285.Defs

import PaperLib.Combinatorics.RibbonGraph.EdgeDeletion
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Planar Ribbon-Graph Coboundary Exactness and the Plane Bipartite Clar–Fries Framework

Formalizes under standard Lean axioms the planar `1`-cochain coboundary exactness prerequisite and
Section 2 framework of Bérczi-Kovács and Frank, *A network flow approach to a common generalization
of Clar and Fries numbers* (`arXiv:2307.03285`), together with the `6`-vertex, `7`-edge domino plane
bipartite benchmark (`clarNumber = 1 < 2 = friesNumber`).

## Main declarations

* `dartFaceSum`, `exists_vertexPotential_iff_forall_dartFaceSum_eq_zero`,
  `exists_facePotential_iff_forall_vertexSum_eq_zero`: planar `1`-cochain coboundary exactness.
* `PlaneBipartiteGraph`, `IsPerfectMatching`, `isPrimalArc`, `IsAlternatingFace`,
  `IsClockwiseFace`, `IsAntiClockwiseFace`, `IsClarSet`, `IsFriesSet`, `clarNumber`, `friesNumber`,
  `doubleWeightedClarFriesObj`: plane bipartite Clar–Fries theory and `(w, 0)` / `(w, w)` cases.
* `dominoPlaneGraph`, `card_perfectMatchings_dominoPlaneGraph`, `clarNumber_dominoPlaneGraph`,
  `friesNumber_dominoPlaneGraph`: concrete `6`-vertex, `7`-edge benchmark.

## Source correspondence

* Section 2 (lines 677–790) -> `PlaneBipartiteGraph`, `IsPerfectMatching`, `IsClarSet`,
  `IsFriesSet`, `clarNumberWithin`, `clarNumber`, `friesNumberWithin`, `friesNumber`.
* Section 2.1 & Problem 1 `\label{def:DWCFP}` (lines 796–856) -> `isPrimalArc`,
  `IsAlternatingFace`, `IsClockwiseFace`, `IsAntiClockwiseFace`, `isAlternatingFace_iff`,
  `IsClarSet.exists_isPerfectMatching_forall_isClockwiseFace`, `doubleWeightedClarFriesObj`,
  `isGreatest_doubleWeightedClarFriesObj_zero_iff`,
  `isGreatest_doubleWeightedClarFriesObj_self_iff`.
* Planar duality coboundary prerequisite for Section 2.1 / Claim 2.1 ->
  `exists_vertexPotential_iff_forall_dartFaceSum_eq_zero`,
  `exists_facePotential_iff_forall_vertexSum_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_03285

open PaperLib TauCeti
universe u

/-! ### 1. Planar Ribbon-Graph `1`-Cochain Coboundary Exactness -/

section PlanarCohomology

/-- The sum of a dart `1`-cochain `g : N.D → A` around the boundary darts of face `F : N.Face`. -/
@[expose] def dartFaceSum (N : RibbonGraph.{u}) {A : Type*} [AddCommMonoid A]
    (g : N.D → A) (F : N.Face) : A := ∑ d ∈ Finset.univ.filter (fun d ↦ N.faceOf d = F), g d

/-- Definitional expansion of `dartFaceSum`. -/
theorem dartFaceSum_def (N : RibbonGraph.{u}) {A : Type*} [AddCommMonoid A]
    (g : N.D → A) (F : N.Face) :
    dartFaceSum N g F = ∑ d ∈ Finset.univ.filter (fun d ↦ N.faceOf d = F), g d := rfl

/-- Stepping along `N.facePerm` advances the source vertex to `N.vertexOf (N.edgeRev d)`. -/
theorem vertexOf_facePerm (N : RibbonGraph.{u}) (d : N.D) :
    N.vertexOf (N.facePerm d) = N.vertexOf (N.edgeRev d) := by
  rw [N.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
  have h := N.vertexOf_rot (N.rot⁻¹ (N.edgeRev d))
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h; exact h.symm

/-- Any vertex-potential coboundary is skew-symmetric under `N.edgeRev`. -/
theorem vertexPotentialDrop_edgeRev (N : RibbonGraph.{u}) {A : Type*} [AddCommGroup A]
    (π : N.Vertex → A) (d : N.D) :
    π (N.vertexOf (N.edgeRev (N.edgeRev d))) - π (N.vertexOf (N.edgeRev d)) =
      -(π (N.vertexOf (N.edgeRev d)) - π (N.vertexOf d)) := by rw [N.edgeRev_apply_apply, neg_sub]

/-- **Face telescoping.** Around every face `F` of any ribbon graph `N`, the coboundary
`d ↦ π (N.vertexOf (N.edgeRev d)) - π (N.vertexOf d)` sums to `0`. -/
theorem dartFaceSum_sub_vertexOf_eq_zero (N : RibbonGraph.{u}) {A : Type*} [AddCommGroup A]
    (π : N.Vertex → A) (F : N.Face) :
    dartFaceSum N (fun d ↦ π (N.vertexOf (N.edgeRev d)) - π (N.vertexOf d)) F = 0 := by
  rw [dartFaceSum_def, Finset.sum_sub_distrib, sub_eq_zero,
    Finset.sum_congr rfl fun d (_ : d ∈ Finset.univ.filter fun d ↦ N.faceOf d = F) ↦
      congrArg π (vertexOf_facePerm N d).symm]
  refine Finset.sum_bij (fun d _ ↦ N.facePerm d)
    (fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (N.faceOf_facePerm d).trans (Finset.mem_filter.mp hd).2⟩)
    (fun _ _ _ _ h ↦ N.facePerm.injective h) (fun d hd ↦ ⟨N.facePerm⁻¹ d,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hfp := N.faceOf_facePerm (N.facePerm⁻¹ d)
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hfp
        exact hfp.symm.trans (Finset.mem_filter.mp hd).2⟩,
      by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]⟩) (fun _ _ ↦ rfl)

private theorem sameCycle_mul_swap_iff_of_not_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    (σ : Equiv.Perm α) {a b : α} (hnot : ¬ σ.SameCycle a b) :
    (∀ w : α, (σ * Equiv.swap a b).SameCycle w a ↔ σ.SameCycle w a ∨ σ.SameCycle w b) ∧
      (∀ z w : α, ¬ σ.SameCycle z a → ¬ σ.SameCycle z b →
        ((σ * Equiv.swap a b).SameCycle w z ↔ σ.SameCycle w z)) := by
  have hsc (x y : α) : (σ * Equiv.swap a b).SameCycle x y ↔ (Equiv.swap a b * σ⁻¹).SameCycle x y :=
    by rw [← Equiv.Perm.sameCycle_inv, mul_inv_rev, Equiv.swap_inv]
  have hab : (Equiv.swap a b * σ⁻¹).SameCycle a b :=
    sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle (σ⁻¹.injective.mem_periodicPts b)
      (by rwa [Equiv.Perm.sameCycle_inv])
  refine ⟨fun w ↦ ?_, fun z w hza hzb ↦ ?_⟩
  · rw [hsc]; refine ⟨fun h ↦ ?_, fun h ↦ h.elim
      (fun ha ↦ hab.swap_mul_of_sameCycle (Equiv.Perm.sameCycle_inv.mpr ha))
      (fun hb ↦ (hab.swap_mul_of_sameCycle (Equiv.Perm.sameCycle_inv.mpr hb)).trans hab.symm)⟩
    rcases h.sameCycle_or_of_swap_mul with hwa | ⟨hw, _⟩
    · exact Or.inl (Equiv.Perm.sameCycle_inv.mp hwa)
    · exact hw.imp Equiv.Perm.sameCycle_inv.mp Equiv.Perm.sameCycle_inv.mp
  · rw [hsc]
    refine ⟨fun h ↦ ?_, fun h ↦ hab.swap_mul_of_sameCycle (Equiv.Perm.sameCycle_inv.mpr h)⟩
    rcases h.sameCycle_or_of_swap_mul with hwz | ⟨_, hz⟩
    · exact Equiv.Perm.sameCycle_inv.mp hwz
    · exact hz.elim (fun h ↦ absurd (Equiv.Perm.sameCycle_inv.mp h) hza)
        (fun h ↦ absurd (Equiv.Perm.sameCycle_inv.mp h) hzb)

private theorem dartFaceSum_deleteEdge_eq_zero {N : RibbonGraph.{u}} {A : Type*} [AddCommGroup A]
    {d₀ : N.D} (hface : N.faceOf d₀ ≠ N.faceOf (N.edgeRev d₀))
    {g : N.D → A} (hg : ∀ d : N.D, g (N.edgeRev d) = -g d)
    (hsum : ∀ F : N.Face, dartFaceSum N g F = 0) (F' : (N.deleteEdge d₀).Face) :
    dartFaceSum (N.deleteEdge d₀) (fun x ↦ g x.1) F' = 0 := by
  let a := d₀; let b := N.edgeRev d₀
  have ⟨hmerged, hunchanged⟩ := sameCycle_mul_swap_iff_of_not_sameCycle N.facePerm
    (fun h ↦ hface (N.faceOf_eq_faceOf_iff.mpr h))
  obtain ⟨z, rfl⟩ := (N.deleteEdge d₀).faceOf_surjective F'
  have hsc_del (x : (N.deleteEdge d₀).D) :
      (N.deleteEdge d₀).faceOf x = (N.deleteEdge d₀).faceOf z ↔
        (N.facePerm * Equiv.swap a b).SameCycle x.1 z.1 := by
    rw [(N.deleteEdge d₀).faceOf_eq_faceOf_iff, N.facePerm_deleteEdge d₀]
    exact sameCycle_skipPerm_iff (N.facePerm * Equiv.swap a b) a b x z
  by_cases hza : N.faceOf z.1 = N.faceOf a ∨ N.faceOf z.1 = N.faceOf b
  · have hz_tau : (N.facePerm * Equiv.swap a b).SameCycle z.1 a := (hmerged z.1).mpr
      (hza.imp N.faceOf_eq_faceOf_iff.mp N.faceOf_eq_faceOf_iff.mp)
    let S₁ := Finset.univ.filter fun w : N.D ↦ N.faceOf w = N.faceOf a
    let S₂ := Finset.univ.filter fun w : N.D ↦ N.faceOf w = N.faceOf b
    have hdisj : Disjoint (S₁.erase a) (S₂.erase b) := Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
      hface ((Finset.mem_filter.mp (Finset.mem_of_mem_erase hw₁)).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw₂)).2)
    have hbij : dartFaceSum (N.deleteEdge d₀) (fun x ↦ g x.1) ((N.deleteEdge d₀).faceOf z) =
        ∑ w ∈ S₁.erase a ∪ S₂.erase b, g w := by
      rw [dartFaceSum_def]
      refine Finset.sum_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
      · intro x hx; rw [Finset.mem_filter] at hx; rw [Finset.mem_union]
        exact ((hmerged x.1).mp (((hsc_del x).mp hx.2).trans hz_tau)).imp
          (fun hxa ↦ Finset.mem_erase.mpr ⟨x.2.1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, N.faceOf_eq_faceOf_iff.mpr hxa⟩⟩)
          (fun hxb ↦ Finset.mem_erase.mpr ⟨x.2.2,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, N.faceOf_eq_faceOf_iff.mpr hxb⟩⟩)
      · intro w hw; rw [Finset.mem_union] at hw
        have hne : w ≠ a ∧ w ≠ b := hw.elim
          (fun hw₁ ↦ ⟨(Finset.mem_erase.mp hw₁).1, fun hwb ↦ hface
            (by have h := (Finset.mem_filter.mp (Finset.mem_erase.mp hw₁).2).2
                rwa [hwb, eq_comm] at h)⟩)
          (fun hw₂ ↦ ⟨fun hwa ↦ hface
            (by have h := (Finset.mem_filter.mp (Finset.mem_erase.mp hw₂).2).2; rwa [hwa] at h),
            (Finset.mem_erase.mp hw₂).1⟩)
        refine ⟨⟨w, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hsc_del ⟨w, hne⟩).mpr (((hmerged w).mpr ?_).trans hz_tau.symm)⟩, rfl⟩
        exact hw.elim
          (fun h₁ ↦ Or.inl (N.faceOf_eq_faceOf_iff.mp
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase h₁)).2))
          (fun h₂ ↦ Or.inr (N.faceOf_eq_faceOf_iff.mp
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase h₂)).2))
    rw [hbij, Finset.sum_union hdisj]
    have h₁ := (Finset.add_sum_erase S₁ g
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).trans (hsum (N.faceOf a))
    have h₂ : -g a + ∑ x ∈ S₂.erase b, g x = 0 := by
      have hb := (Finset.add_sum_erase S₂ g
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).trans (hsum (N.faceOf b))
      rwa [hg d₀] at hb
    rw [eq_neg_of_add_eq_zero_right h₁, eq_neg_of_add_eq_zero_right h₂, neg_neg, neg_add_cancel]
  · push Not at hza
    have hza' : ¬ N.facePerm.SameCycle z.1 a := fun h ↦ hza.1 (N.faceOf_eq_faceOf_iff.mpr h)
    have hzb' : ¬ N.facePerm.SameCycle z.1 b := fun h ↦ hza.2 (N.faceOf_eq_faceOf_iff.mpr h)
    refine (?_ : dartFaceSum (N.deleteEdge d₀) (fun x ↦ g x.1) ((N.deleteEdge d₀).faceOf z) =
        dartFaceSum N g (N.faceOf z.1)).trans (hsum (N.faceOf z.1))
    rw [dartFaceSum_def, dartFaceSum_def]
    refine Finset.sum_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, N.faceOf_eq_faceOf_iff.mpr
        ((hunchanged z.1 x.1 hza' hzb').mp ((hsc_del x).mp (Finset.mem_filter.mp hx).2))⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
    have hne : w ≠ a ∧ w ≠ b := ⟨fun h ↦ hza.1 (h ▸ (Finset.mem_filter.mp hw).2.symm),
      fun h ↦ hza.2 (h ▸ (Finset.mem_filter.mp hw).2.symm)⟩
    exact ⟨⟨w, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsc_del ⟨w, hne⟩).mpr
      ((hunchanged z.1 w hza' hzb').mpr (N.faceOf_eq_faceOf_iff.mp (Finset.mem_filter.mp hw).2))⟩,
      rfl⟩

private theorem facePerm_edgeRev_rot (N : RibbonGraph.{u}) (d : N.D) :
    N.facePerm (N.edgeRev (N.rot d)) = d := by
  have h := congrArg (fun σ : Equiv.Perm N.D ↦ σ d) N.facePerm_mul_edgeRev_mul_rot
  dsimp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h; exact h

private theorem faceCount_eq_one_of_forall_faceOf_eq_edgeRev {N : RibbonGraph.{u}}
    (hconn : N.IsConnected) (hface : ∀ d : N.D, N.faceOf d = N.faceOf (N.edgeRev d)) :
    N.faceCount = 1 := by
  obtain ⟨⟨d₁⟩, hpre⟩ := N.isConnected_iff.mp hconn
  let H : Subgroup (Equiv.Perm N.D) :=
    { carrier := {σ | ∀ x : N.D, N.faceOf (σ x) = N.faceOf x}
      one_mem' := fun _ ↦ rfl, mul_mem' := fun h₁ h₂ x ↦ (h₁ _).trans (h₂ x)
      inv_mem' := fun {σ} h x ↦ by
        have hx := (h (σ⁻¹ x)).symm; rwa [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hx }
  have hle : N.monodromyGroup ≤ H := by
    rw [N.monodromyGroup_def, Subgroup.closure_le]; intro ρ hρ x
    rcases hρ with rfl | rfl
    · rw [hface (N.rot x), ← N.faceOf_facePerm (N.edgeRev (N.rot x)), facePerm_edgeRev_rot]
    · exact (hface x).symm
  rw [N.faceCount_def, ← Nat.card_eq_fintype_card, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun F₁ F₂ ↦ ?_⟩, ⟨N.faceOf d₁⟩⟩
  obtain ⟨x₁, rfl⟩ := N.faceOf_surjective F₁; obtain ⟨x₂, rfl⟩ := N.faceOf_surjective F₂
  obtain ⟨g, hg⟩ := hpre.exists_smul_eq x₁ x₂
  exact (hle g.2 x₁).symm.trans (congrArg N.faceOf (hg : (g : Equiv.Perm N.D) x₁ = x₂))

private theorem card_quot_eq_one_of_pair {α Q : Type*} [Fintype Q] (q : α → Q)
    (hsurj : Function.Surjective q) {a b : α} (hcases : ∀ x : α, x = a ∨ x = b)
    (hq : q a = q b) : Fintype.card Q = 1 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_eq_one_iff_unique]; refine ⟨⟨fun y₁ y₂ ↦ ?_⟩, ⟨q a⟩⟩
  obtain ⟨x₁, rfl⟩ := hsurj y₁; obtain ⟨x₂, rfl⟩ := hsurj y₂
  rcases hcases x₁ with rfl | rfl <;> rcases hcases x₂ with rfl | rfl
  · rfl
  · exact hq
  · exact hq.symm
  · rfl

private theorem exists_vertexPotential_of_edgeCount {A : Type*} [AddCommGroup A] :
    ∀ (n : ℕ) (N : RibbonGraph.{u}), N.edgeCount = n → N.IsPlanar →
      ∀ (g : N.D → A), (∀ d : N.D, g (N.edgeRev d) = -g d) →
        (∀ F : N.Face, dartFaceSum N g F = 0) →
        ∃ π : N.Vertex → A, ∀ d : N.D, g d = π (N.vertexOf (N.edgeRev d)) - π (N.vertexOf d) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hn hN g hg hsum
    obtain ⟨hconn, hχ⟩ := N.isPlanar_iff_eulerChar_eq_two.mp hN
    obtain ⟨⟨d₀⟩, _⟩ := N.isConnected_iff.mp hconn
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
    · have hcard := N.two_mul_edgeCount
      have hpos : 0 < Fintype.card N.D := Fintype.card_pos_iff.mpr ⟨d₀⟩; omega
    · have hcard2 : Fintype.card N.D = 2 := by have h := N.two_mul_edgeCount; omega
      have huniv : ({d₀, N.edgeRev d₀} : Finset N.D) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair (N.edgeRev_ne d₀).symm, hcard2])
      have hcases (d : N.D) : d = d₀ ∨ d = N.edgeRev d₀ := by
        simpa using (huniv.symm ▸ Finset.mem_univ d : d ∈ ({d₀, N.edgeRev d₀} : Finset N.D))
      by_cases hv : N.vertexOf d₀ = N.vertexOf (N.edgeRev d₀)
      · have hv1 : N.vertexCount = 1 :=
          card_quot_eq_one_of_pair N.vertexOf N.vertexOf_surjective hcases hv
        have hfne : N.faceOf d₀ ≠ N.faceOf (N.edgeRev d₀) := fun hfeq ↦ by
          have hf1 : N.faceCount = 1 :=
            card_quot_eq_one_of_pair N.faceOf N.faceOf_surjective hcases hfeq
          rw [N.eulerChar_def, hv1, hn, hf1] at hχ; omega
        have hfilt : (Finset.univ.filter fun d : N.D ↦ N.faceOf d = N.faceOf d₀) = {d₀} := by
          ext d; rw [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, hd⟩ ↦ (hcases d).resolve_right fun h ↦ hfne (h ▸ hd.symm),
            fun h ↦ ⟨Finset.mem_univ _, h ▸ rfl⟩⟩
        have hgd0 : g d₀ = 0 := by
          have hs := hsum (N.faceOf d₀); rwa [dartFaceSum_def, hfilt, Finset.sum_singleton] at hs
        refine ⟨fun _ ↦ 0, fun d ↦ ?_⟩; rw [sub_self]
        rcases hcases d with rfl | rfl
        · exact hgd0
        · rw [hg d₀, hgd0, neg_zero]
      · refine ⟨fun v ↦ if v = N.vertexOf (N.edgeRev d₀) then g d₀ else 0, fun d ↦ ?_⟩
        rcases hcases d with rfl | rfl
        · simp [hv]
        · rw [N.edgeRev_apply_apply, hg d₀]; simp [hv]
    · have hE : 2 ≤ N.edgeCount := hn ▸ hn2
      have hvMap_inj (d₁ : N.D) : Function.Injective
          (Quotient.map Subtype.val fun (x y : (N.deleteEdge d₁).D) h ↦
            (sameCycle_skipPerm_iff N.rot d₁ (N.edgeRev d₁) x y).mp h :
            (N.deleteEdge d₁).Vertex → N.Vertex) := fun q₁ q₂ h ↦
        Quotient.inductionOn₂ q₁ q₂ (fun x y hxy ↦ Quotient.sound
          ((sameCycle_skipPerm_iff N.rot d₁ (N.edgeRev d₁) x y).mpr (Quotient.exact hxy))) h
      by_cases hex : ∃ d₁ : N.D, N.faceOf d₁ ≠ N.faceOf (N.edgeRev d₁)
      · obtain ⟨d₁, hface_ne⟩ := hex; let N' := N.deleteEdge d₁
        have hN'_edges : N'.edgeCount = n - 1 := by
          have h := N.edgeCount_deleteEdge_add_one d₁
          change (N.deleteEdge d₁).edgeCount = n - 1; omega
        have hv_card : Fintype.card N'.Vertex = Fintype.card N.Vertex := by
          rw [← N'.vertexCount_def, ← N.vertexCount_def]
          have hV := N.vertexCount_deleteEdge_add_dropped d₁
          rwa [hconn.droppedCycles_eq_zero_of_faceOf_ne hE hface_ne, add_zero] at hV
        let vEquiv : N'.Vertex ≃ N.Vertex := Equiv.ofBijective _
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hvMap_inj d₁, hv_card⟩)
        have hv_symm (x : N'.D) : vEquiv.symm (N.vertexOf x.1) = N'.vertexOf x :=
          vEquiv.injective (vEquiv.apply_symm_apply _)
        obtain ⟨π', hπ'⟩ := ih (n - 1) (by omega) N' hN'_edges
          ((hconn.isPlanar_deleteEdge_iff_of_faceOf_ne hE hface_ne).mpr hN) (fun x ↦ g x.1)
          (fun x ↦ hg x.1) (dartFaceSum_deleteEdge_eq_zero hface_ne hg hsum)
        let π : N.Vertex → A := fun v ↦ π' (vEquiv.symm v)
        let hcob : N.D → A := fun w ↦ π (N.vertexOf (N.edgeRev w)) - π (N.vertexOf w)
        have hagrees : ∀ w : N.D, w ≠ d₁ → w ≠ N.edgeRev d₁ → g w = hcob w := fun w hw₁ hw₂ ↦ by
          let x : N'.D := ⟨w, hw₁, hw₂⟩; dsimp only [hcob, π]
          rw [show N.vertexOf (N.edgeRev w) = N.vertexOf (N'.edgeRev x).1 from rfl,
            hv_symm (N'.edgeRev x), show w = x.1 from rfl, hv_symm x]; exact hπ' x
        have hgd1 : g d₁ = hcob d₁ := by
          let S₁ := Finset.univ.filter fun w : N.D ↦ N.faceOf w = N.faceOf d₁
          have hd1_mem : d₁ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have hsg := (Finset.add_sum_erase S₁ g hd1_mem).trans (hsum (N.faceOf d₁))
          have hsh := (Finset.add_sum_erase S₁ hcob hd1_mem).trans
            (dartFaceSum_sub_vertexOf_eq_zero N π (N.faceOf d₁))
          have herase : ∑ w ∈ S₁.erase d₁, g w = ∑ w ∈ S₁.erase d₁, hcob w :=
            Finset.sum_congr rfl fun w hw ↦ hagrees w (Finset.mem_erase.mp hw).1
              fun h ↦ hface_ne (h ▸ (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2.symm)
          rw [herase] at hsg; exact add_right_cancel (hsg.trans hsh.symm)
        refine ⟨π, fun w ↦ ?_⟩
        by_cases hw₁ : w = d₁
        · exact hw₁ ▸ hgd1
        · by_cases hw₂ : w = N.edgeRev d₁
          · rw [hw₂, hg d₁, hgd1]; dsimp only [hcob]; rw [vertexPotentialDrop_edgeRev]
          · exact hagrees w hw₁ hw₂
      · push Not at hex
        have hF1 : N.faceCount = 1 := faceCount_eq_one_of_forall_faceOf_eq_edgeRev hconn hex
        have hVE : N.vertexCount = N.edgeCount + 1 := by rw [N.eulerChar_def, hF1] at hχ; omega
        have hex_leaf : ∃ v : N.Vertex, N.vertexDegree v = 1 := by
          by_contra hno
          have hle := Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ (by
            have h1 := N.one_le_vertexDegree v
            have hne1 : N.vertexDegree v ≠ 1 := fun h ↦ hno ⟨v, h⟩; omega : 2 ≤ N.vertexDegree v)
          rw [Finset.sum_const, Finset.card_univ, ← N.vertexCount_def, smul_eq_mul,
            N.sum_vertexDegree_eq_two_mul_edgeCount, hVE] at hle; omega
        obtain ⟨v₀, hv₀⟩ := hex_leaf; obtain ⟨d₁, rfl⟩ := N.vertexOf_surjective v₀
        have hd₁ : N.rot d₁ = d₁ := by simpa [hv₀] using N.rot_pow_vertexDegree d₁
        let N' := N.deleteEdge d₁
        have hN'_planar : N'.IsPlanar := hN.isPlanar_deleteEdge_of_rot_eq hE hd₁
        have hnd₁' : N.rot (N.edgeRev d₁) ≠ N.edgeRev d₁ := fun hd₁' ↦ by
          have hdrop : droppedCycles N.rot d₁ (N.edgeRev d₁) = 2 := by
            rw [droppedCycles_def]; simp [hd₁, hd₁']
          have heul := N.eulerChar_deleteEdge_add_of_faceOf_eq (hex d₁)
          have hN'_χ := (N'.isPlanar_iff_eulerChar_eq_two.mp hN'_planar).2
          rw [hdrop, hχ] at heul; change N'.eulerChar + 2 * 2 = 2 + 2 at heul; omega
        have hN'_edges : N'.edgeCount = n - 1 := by
          have h := N.edgeCount_deleteEdge_add_one d₁
          change (N.deleteEdge d₁).edgeCount = n - 1; omega
        have hN'_F1 := (N.vertexCount_and_faceCount_deleteEdge_of_leaf hd₁ hnd₁').2.trans hF1
        have hN'_sum : ∀ F' : N'.Face, dartFaceSum N' (fun x ↦ g x.1) F' = 0 := fun F' ↦ by
          have _ : Subsingleton N'.Face :=
            Fintype.card_le_one_iff_subsingleton.mp (N'.faceCount_def ▸ hN'_F1.le)
          have _ : Subsingleton N.Face :=
            Fintype.card_le_one_iff_subsingleton.mp (N.faceCount_def ▸ hF1.le)
          have hall_N : ∑ w : N.D, g w = 0 := by
            have hs := hsum (N.faceOf d₁)
            rwa [dartFaceSum_def, Finset.filter_eq_self.mpr fun _ _ ↦ Subsingleton.elim _ _] at hs
          rw [dartFaceSum_def, Finset.filter_eq_self.mpr fun _ _ ↦ Subsingleton.elim _ _]
          let P : N.D → Prop := fun w ↦ w = d₁ ∨ w = N.edgeRev d₁
          have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset N.D) P g
          have hpair : ∑ w ∈ Finset.univ.filter P, g w = 0 := by
            rw [show Finset.univ.filter P = {d₁, N.edgeRev d₁} by ext w; simp [P],
              Finset.sum_pair (N.edgeRev_ne d₁).symm, hg d₁, add_neg_cancel]
          rw [Finset.sum_bij (s := Finset.univ) (t := Finset.univ.filter fun w ↦ ¬ P w)
            (fun (x : N'.D) _ ↦ x.1)
            (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_or.mpr x.2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun w hw ↦ ⟨⟨w, not_or.mp (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)]
          rw [hpair, zero_add] at hsplit; exact hsplit.trans hall_N
        obtain ⟨π', hπ'⟩ := ih (n - 1) (by omega) N' hN'_edges hN'_planar (fun x ↦ g x.1)
          (fun x ↦ hg x.1) hN'_sum
        have hv_ne (x : N'.D) : N.vertexOf x.1 ≠ N.vertexOf d₁ := fun h ↦
          x.2.1 ((N.vertexOf_eq_vertexOf_iff.mp h).symm.eq_of_left hd₁).symm
        let vLeafMap : N'.Vertex → {v : N.Vertex // v ≠ N.vertexOf d₁} := fun q ↦
          ⟨Quotient.map Subtype.val
            (fun x y h ↦ (sameCycle_skipPerm_iff N.rot d₁ (N.edgeRev d₁) x y).mp h) q,
            Quotient.inductionOn q hv_ne⟩
        let vEquivLeaf : N'.Vertex ≃ {v : N.Vertex // v ≠ N.vertexOf d₁} :=
          Equiv.ofBijective vLeafMap ⟨fun q₁ q₂ h ↦ hvMap_inj d₁ (congrArg Subtype.val h),
            fun ⟨v, hv⟩ ↦ by
              obtain ⟨w, rfl⟩ := N.vertexOf_surjective v
              by_cases hw₂ : w = N.edgeRev d₁
              · subst hw₂; exact ⟨N'.vertexOf ⟨N.rot (N.edgeRev d₁),
                  fun h ↦ hv (by rw [← N.vertexOf_rot (N.edgeRev d₁), h]), hnd₁'⟩,
                  Subtype.ext (N.vertexOf_rot (N.edgeRev d₁))⟩
              · exact ⟨N'.vertexOf ⟨w, fun h ↦ hv (congrArg N.vertexOf h), hw₂⟩, Subtype.ext rfl⟩⟩
        have hv_symm (x : N'.D) : vEquivLeaf.symm ⟨N.vertexOf x.1, hv_ne x⟩ = N'.vertexOf x :=
          vEquivLeaf.injective (vEquivLeaf.apply_symm_apply _)
        have hv1_ne : N.vertexOf (N.edgeRev d₁) ≠ N.vertexOf d₁ := fun h ↦
          N.edgeRev_ne d₁ ((N.vertexOf_eq_vertexOf_iff.mp h).symm.eq_of_left hd₁).symm
        let π : N.Vertex → A := fun v ↦
          if hv : v = N.vertexOf d₁ then
            π' (vEquivLeaf.symm ⟨N.vertexOf (N.edgeRev d₁), hv1_ne⟩) - g d₁
          else π' (vEquivLeaf.symm ⟨v, hv⟩)
        have hπ_d1 : π (N.vertexOf d₁) =
            π' (vEquivLeaf.symm ⟨N.vertexOf (N.edgeRev d₁), hv1_ne⟩) - g d₁ :=
          dite_eq_left_of_eq_true (eq_true rfl)
        have hπ_ne (v : N.Vertex) (hv : v ≠ N.vertexOf d₁) :
            π v = π' (vEquivLeaf.symm ⟨v, hv⟩) := dite_eq_right_of_eq_false (eq_false hv)
        refine ⟨π, fun w ↦ ?_⟩
        by_cases hw₁ : w = d₁
        · subst hw₁; rw [hπ_ne _ hv1_ne, hπ_d1, sub_sub_cancel]
        · by_cases hw₂ : w = N.edgeRev d₁
          · subst hw₂
            rw [N.edgeRev_apply_apply, hπ_d1, hπ_ne _ hv1_ne, sub_right_comm, sub_self, zero_sub,
              hg d₁]
          · let x : N'.D := ⟨w, hw₁, hw₂⟩; let xr : N'.D := N'.edgeRev x
            change g x.1 = π (N.vertexOf xr.1) - π (N.vertexOf x.1)
            rw [hπ_ne _ (hv_ne xr), hπ_ne _ (hv_ne x), hv_symm xr, hv_symm x]; exact hπ' x

/-- **Planar Ribbon-Graph Coboundary Exactness.** On any finite planar ribbon graph `N` and for any
additive commutative group `A`, a skew-symmetric dart `1`-cochain `g : N.D → A`
(`∀ d, g (N.edgeRev d) = -g d`) is the coboundary of a vertex potential `π : N.Vertex → A` if and
only if its sum around every face of `N` vanishes. -/
theorem exists_vertexPotential_iff_forall_dartFaceSum_eq_zero
    {N : RibbonGraph.{u}} {A : Type*} [AddCommGroup A]
    (hN : N.IsPlanar) {g : N.D → A} (hg : ∀ d : N.D, g (N.edgeRev d) = -g d) :
    (∃ π : N.Vertex → A,
      ∀ d : N.D, g d = π (N.vertexOf (N.edgeRev d)) - π (N.vertexOf d)) ↔
      ∀ F : N.Face, dartFaceSum N g F = 0 :=
  ⟨fun ⟨π, hπ⟩ F ↦ (Finset.sum_congr rfl fun d _ ↦ hπ d).trans
      (dartFaceSum_sub_vertexOf_eq_zero N π F),
    exists_vertexPotential_of_edgeCount N.edgeCount N rfl hN g hg⟩

/-- **Dual Planar Coboundary Exactness.** On any finite planar ribbon graph `M` and for any
additive commutative group `A`, a skew-symmetric dart `1`-cochain `g : M.D → A`
(`∀ d, g (M.edgeRev d) = -g d`) is the face-potential drop
`π (M.faceOf (M.edgeRev d)) - π (M.faceOf d)` for some `π : M.Face → A` if and only if the sum of
`g` over all darts leaving each vertex `v : M.Vertex` vanishes. -/
theorem exists_facePotential_iff_forall_vertexSum_eq_zero
    {M : RibbonGraph.{u}} {A : Type*} [AddCommGroup A]
    (hM : M.IsPlanar) {g : M.D → A} (hg : ∀ d : M.D, g (M.edgeRev d) = -g d) :
    (∃ π : M.Face → A,
      ∀ d : M.D, g d = π (M.faceOf (M.edgeRev d)) - π (M.faceOf d)) ↔
      ∀ v : M.Vertex, (∑ d ∈ Finset.univ.filter (fun d ↦ M.vertexOf d = v), g d) = 0 := by
  let g' : M.dual.D → A := g
  refine (exists_vertexPotential_iff_forall_dartFaceSum_eq_zero (N := M.dual)
    (M.isPlanar_dual_iff.mpr hM) (g := g') hg).trans ?_
  have hsum_rel (q : M.dual.Face) : dartFaceSum M.dual g' q =
      -(∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.vertexOf d = M.dualFaceEquivVertex q), g d) := by
    rw [dartFaceSum_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun d _ ↦ M.edgeRev d)
      (fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (M.dualFaceEquivVertex_faceOf d).symm.trans
          (congrArg M.dualFaceEquivVertex (Finset.mem_filter.mp hd).2)⟩)
      (fun _ _ _ _ h ↦ M.edgeRev.injective h) (fun d hd ↦ ⟨M.edgeRev d,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.dualFaceEquivVertex.injective
          (by rw [M.dualFaceEquivVertex_faceOf, M.edgeRev_apply_apply,
                (Finset.mem_filter.mp hd).2])⟩,
        M.edgeRev_apply_apply d⟩) (fun d _ ↦ by rw [hg d, neg_neg])
  exact ⟨fun hall v ↦ by
      have hq := hall (M.dualFaceEquivVertex.symm v)
      rwa [hsum_rel, M.dualFaceEquivVertex.apply_symm_apply, neg_eq_zero] at hq,
    fun hall q ↦ by rw [hsum_rel, hall (M.dualFaceEquivVertex q), neg_zero]⟩

end PlanarCohomology

/-! ### 2. Plane Bipartite Graphs, Perfect Matchings, and Matching Orientations -/

/-- A loopless `2`-connected plane bipartite graph with a designated outer face, modeled on a
finite planar `TauCeti.RibbonGraph` whose vertices carry a proper `2`-coloring `part` (`true` for
`S`, `false` for `T`), with at least two edges and simple face-bounding circuits. -/
structure PlaneBipartiteGraph : Type (u + 1) where
  /-- The underlying finite planar ribbon graph. -/
  map : RibbonGraph.{u}
  /-- Planarity (`IsConnected ∧ genus = 0`) of `map`. -/
  isPlanar : map.IsPlanar
  /-- The designated outer (infinite) face of the plane embedding. -/
  outerFace : map.Face
  /-- Vertex bipartition (`true` represents `S`, `false` represents `T`). -/
  part : map.Vertex → Bool
  /-- Every edge joins `S` and `T`. -/
  part_edgeRev : ∀ d : map.D, part (map.vertexOf (map.edgeRev d)) = !part (map.vertexOf d)
  /-- The graph has at least two edges. -/
  two_le_edgeCount : 2 ≤ map.edgeCount
  /-- Every face is bounded by a simple circuit: at most one dart of any face originates at a
  given vertex. -/
  isSimpleFaceBoundary : ∀ d₁ d₂ : map.D,
    map.faceOf d₁ = map.faceOf d₂ → map.vertexOf d₁ = map.vertexOf d₂ → d₁ = d₂

namespace PlaneBipartiteGraph

variable (G : PlaneBipartiteGraph.{u})

/-- Every `PlaneBipartiteGraph` is connected. -/
theorem isConnected : G.map.IsConnected := (G.map.isPlanar_iff.mp G.isPlanar).1

/-- Every `PlaneBipartiteGraph` has a vertex-bipartite `1`-skeleton. -/
theorem isVertexBipartite : G.map.IsVertexBipartite := G.map.isVertexBipartite_iff.mpr
  ⟨G.part, fun d h ↦ by
    have hp := G.part_edgeRev d; rw [h] at hp; cases G.part (G.map.vertexOf d) <;> simp at hp⟩

/-- A `PlaneBipartiteGraph` is loopless: the two darts of every edge have distinct endpoints. -/
theorem vertexOf_edgeRev_ne (d : G.map.D) : G.map.vertexOf (G.map.edgeRev d) ≠ G.map.vertexOf d :=
  fun h ↦ by
    have hp := G.part_edgeRev d; rw [h] at hp; cases G.part (G.map.vertexOf d) <;> simp at hp

/-- No dart is fixed by `facePerm`. -/
theorem facePerm_ne (d : G.map.D) : G.map.facePerm d ≠ d := fun h ↦
  G.vertexOf_edgeRev_ne d ((vertexOf_facePerm G.map d).symm.trans (congrArg G.map.vertexOf h))

/-- A `PlaneBipartiteGraph` is bridgeless (its planar dual is loopless): the two sides of every
edge belong to distinct faces. -/
theorem faceOf_edgeRev_ne (d : G.map.D) : G.map.faceOf (G.map.edgeRev d) ≠ G.map.faceOf d := by
  intro hf
  have hleaf (x : G.map.D) (hx : G.map.faceOf (G.map.edgeRev x) = G.map.faceOf x) :
      G.map.rot x = x := by
    let x' := G.map.facePerm (G.map.edgeRev x)
    have hx'_eq : x' = G.map.rot⁻¹ x := by
      simp [x', G.map.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
    have hvx' : G.map.vertexOf x' = G.map.vertexOf x := by
      rw [hx'_eq]; have hr := G.map.vertexOf_rot (G.map.rot⁻¹ x)
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hr; exact hr.symm
    have heq : G.map.rot⁻¹ x = x :=
      hx'_eq ▸ G.isSimpleFaceBoundary x' x ((G.map.faceOf_facePerm _).trans hx) hvx'
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq] at heq; exact heq.symm
  have hd := hleaf d hf
  have hd' := hleaf (G.map.edgeRev d) (by rw [G.map.edgeRev_apply_apply]; exact hf.symm)
  have hdrop : droppedCycles G.map.rot d (G.map.edgeRev d) = 2 := by
    rw [droppedCycles_def]; simp [hd, hd']
  have heul := G.map.eulerChar_deleteEdge_add_of_faceOf_eq hf.symm
  have hχ := (G.map.isPlanar_iff_eulerChar_eq_two.mp G.isPlanar).2
  have hχ' := ((G.map.deleteEdge d).isPlanar_iff_eulerChar_eq_two.mp
    (G.isPlanar.isPlanar_deleteEdge_of_rot_eq G.two_le_edgeCount hd)).2
  rw [hdrop, hχ, hχ'] at heul; omega

/-- No vertex of a `PlaneBipartiteGraph` is a leaf (`rot d ≠ d`). -/
theorem rot_ne (d : G.map.D) : G.map.rot d ≠ d := fun hd ↦ by
  have hstep : G.map.facePerm (G.map.edgeRev d) = d := by
    rw [G.map.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply, G.map.edgeRev_apply_apply,
      Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hd.symm
  exact G.faceOf_edgeRev_ne d
    ((G.map.faceOf_facePerm (G.map.edgeRev d)).symm.trans (congrArg G.map.faceOf hstep))

/-- Every face of a `PlaneBipartiteGraph` has even degree. -/
theorem even_faceDegree (F : G.map.Face) : Even (G.map.faceDegree F) :=
  G.isVertexBipartite.even_faceDegree F

/-- The set of inner faces of `G` (all faces other than `G.outerFace`). -/
@[expose] def innerFaces : Finset G.map.Face := Finset.univ.erase G.outerFace

/-- Membership in `G.innerFaces`. -/
@[simp, grind =] theorem mem_innerFaces {F : G.map.Face} : F ∈ G.innerFaces ↔ F ≠ G.outerFace := by
  simp [innerFaces]

/-- The vertex set of the boundary circuit of face `F`. -/
@[expose] def faceVertices (F : G.map.Face) : Finset G.map.Vertex :=
  (Finset.univ.filter fun d ↦ G.map.faceOf d = F).image G.map.vertexOf

/-- Membership in `G.faceVertices F`. -/
@[simp, grind =] theorem mem_faceVertices {F : G.map.Face} {v : G.map.Vertex} :
    v ∈ G.faceVertices F ↔ ∃ d : G.map.D, G.map.faceOf d = F ∧ G.map.vertexOf d = v := by
  simp [faceVertices]

/-- Every face has a nonempty boundary vertex set. -/
theorem faceVertices_nonempty (F : G.map.Face) : (G.faceVertices F).Nonempty :=
  let ⟨d, hd⟩ := G.map.faceOf_surjective F; ⟨G.map.vertexOf d, G.mem_faceVertices.mpr ⟨d, hd, rfl⟩⟩

/-- The edge set of the boundary circuit of face `F`. -/
@[expose] def faceEdges (F : G.map.Face) : Finset G.map.Edge :=
  (Finset.univ.filter fun d ↦ G.map.faceOf d = F).image G.map.edgeOf

/-- Membership in `G.faceEdges F`. -/
@[simp, grind =] theorem mem_faceEdges {F : G.map.Face} {e : G.map.Edge} :
    e ∈ G.faceEdges F ↔ ∃ d : G.map.D, G.map.faceOf d = F ∧ G.map.edgeOf d = e := by
  simp [faceEdges]

/-- An unoriented edge `G.map.edgeOf d` lies on the boundary of face `F` iff `F` is one of the two
faces `G.map.faceOf d` or `G.map.faceOf (G.map.edgeRev d)` across `d`. -/
theorem edgeOf_mem_faceEdges_iff {d : G.map.D} {F : G.map.Face} :
    G.map.edgeOf d ∈ G.faceEdges F ↔ G.map.faceOf d = F ∨ G.map.faceOf (G.map.edgeRev d) = F := by
  rw [G.mem_faceEdges]
  exact ⟨fun ⟨d', hd'F, hed⟩ ↦ (G.map.edgeOf_eq_edgeOf_iff.mp hed).elim
      (fun h ↦ Or.inl (h ▸ hd'F)) (fun h ↦ Or.inr (h ▸ hd'F)),
    fun h ↦ h.elim (fun hF ↦ ⟨d, hF, rfl⟩) (fun hF ↦ ⟨G.map.edgeRev d, hF, G.map.edgeOf_edgeRev d⟩)⟩

/-- Two faces are node-disjoint when their boundary circuits share no vertices. -/
@[expose] def AreFaceDisjoint (F₁ F₂ : G.map.Face) : Prop :=
  Disjoint (G.faceVertices F₁) (G.faceVertices F₂)

/-- Definitional equivalence for `AreFaceDisjoint`. -/
@[simp, grind =] theorem areFaceDisjoint_iff {F₁ F₂ : G.map.Face} :
    G.AreFaceDisjoint F₁ F₂ ↔ Disjoint (G.faceVertices F₁) (G.faceVertices F₂) := Iff.rfl

/-- Computable decidability of `AreFaceDisjoint`. -/
instance instDecidableRelAreFaceDisjoint : DecidableRel G.AreFaceDisjoint :=
  fun F₁ F₂ ↦ inferInstanceAs (Decidable (Disjoint (G.faceVertices F₁) (G.faceVertices F₂)))

/-- Node-disjoint faces are distinct. -/
theorem AreFaceDisjoint.ne {G : PlaneBipartiteGraph.{u}} {F₁ F₂ : G.map.Face}
    (h : G.AreFaceDisjoint F₁ F₂) : F₁ ≠ F₂ := fun heq ↦ by
  subst heq; obtain ⟨v, hv⟩ := G.faceVertices_nonempty F₁; exact Finset.disjoint_left.mp h hv hv

/-- Node-disjoint faces have disjoint edge sets. -/
theorem AreFaceDisjoint.disjoint_faceEdges {G : PlaneBipartiteGraph.{u}} {F₁ F₂ : G.map.Face}
    (h : G.AreFaceDisjoint F₁ F₂) : Disjoint (G.faceEdges F₁) (G.faceEdges F₂) := by
  refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
  obtain ⟨d₁, hd₁F, rfl⟩ := G.mem_faceEdges.mp he₁
  refine Finset.disjoint_left.mp h (G.mem_faceVertices.mpr ⟨d₁, hd₁F, rfl⟩) ?_
  rcases G.edgeOf_mem_faceEdges_iff.mp he₂ with hF₂ | hF₂
  · exact G.mem_faceVertices.mpr ⟨d₁, hF₂, rfl⟩
  · refine G.mem_faceVertices.mpr ⟨G.map.facePerm (G.map.edgeRev d₁),
      (G.map.faceOf_facePerm _).trans hF₂, ?_⟩
    rw [vertexOf_facePerm, G.map.edgeRev_apply_apply]

/-- The two endpoints of an unoriented edge `e : G.map.Edge`. -/
@[expose] def incidentVertices (e : G.map.Edge) : Finset G.map.Vertex :=
  (Finset.univ.filter fun d : G.map.D ↦ G.map.edgeOf d = e).image G.map.vertexOf

/-- Membership in `G.incidentVertices e`. -/
@[simp, grind =] theorem mem_incidentVertices {e : G.map.Edge} {v : G.map.Vertex} :
    v ∈ G.incidentVertices e ↔ ∃ d : G.map.D, G.map.edgeOf d = e ∧ G.map.vertexOf d = v := by
  simp [incidentVertices]

/-- The endpoints of `G.map.edgeOf d` are `{G.map.vertexOf d, G.map.vertexOf (G.map.edgeRev d)}`. -/
theorem incidentVertices_edgeOf (d : G.map.D) : G.incidentVertices (G.map.edgeOf d) =
    {G.map.vertexOf d, G.map.vertexOf (G.map.edgeRev d)} := by
  ext v; rw [G.mem_incidentVertices, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨d', hed, hvd⟩ ↦ (G.map.edgeOf_eq_edgeOf_iff.mp hed).elim
      (fun h ↦ Or.inl (h ▸ hvd.symm)) (fun h ↦ Or.inr (h ▸ hvd.symm)),
    fun h ↦ h.elim (fun hv ↦ ⟨d, rfl, hv.symm⟩)
      (fun hv ↦ ⟨G.map.edgeRev d, G.map.edgeOf_edgeRev d, hv.symm⟩)⟩

/-- Both endpoints of any boundary edge of face `F` belong to `G.faceVertices F`. -/
theorem subset_faceVertices_of_mem_faceEdges {F : G.map.Face} {e : G.map.Edge}
    (he : e ∈ G.faceEdges F) : G.incidentVertices e ⊆ G.faceVertices F := by
  obtain ⟨d, hdF, rfl⟩ := G.mem_faceEdges.mp he; rw [G.incidentVertices_edgeOf]; intro v hv
  exact (Finset.mem_insert.mp hv).elim (fun h ↦ h ▸ G.mem_faceVertices.mpr ⟨d, hdF, rfl⟩)
    (fun h ↦ Finset.mem_singleton.mp h ▸ G.mem_faceVertices.mpr
      ⟨G.map.facePerm d, (G.map.faceOf_facePerm d).trans hdF, vertexOf_facePerm G.map d⟩)

/-- A subset `M : Finset G.map.Edge` is a perfect matching of `G` when every vertex is incident to
a unique edge of `M`. -/
def IsPerfectMatching (M : Finset G.map.Edge) : Prop :=
  ∀ v : G.map.Vertex, ∃! e : G.map.Edge, e ∈ M ∧ v ∈ G.incidentVertices e

/-- Definitional characterization of `IsPerfectMatching`. -/
@[grind =] theorem isPerfectMatching_iff {M : Finset G.map.Edge} :
    G.IsPerfectMatching M ↔ ∀ v : G.map.Vertex, ∃! e, e ∈ M ∧ v ∈ G.incidentVertices e := Iff.rfl

/-- Dart-count characterization of a perfect matching: at every vertex `v`, exactly one outgoing
dart belongs to an edge in `M`. -/
theorem isPerfectMatching_iff_card_darts {M : Finset G.map.Edge} : G.IsPerfectMatching M ↔
    ∀ v : G.map.Vertex, (Finset.univ.filter fun d : G.map.D ↦
      G.map.vertexOf d = v ∧ G.map.edgeOf d ∈ M).card = 1 := by
  rw [G.isPerfectMatching_iff]; refine forall_congr' fun v ↦ ?_
  let Dv := Finset.univ.filter fun d : G.map.D ↦ G.map.vertexOf d = v ∧ G.map.edgeOf d ∈ M
  let Ev := Finset.univ.filter fun e : G.map.Edge ↦ e ∈ M ∧ v ∈ G.incidentVertices e
  have hinj : Set.InjOn G.map.edgeOf (Dv : Set G.map.D) := fun d₁ hd₁ d₂ hd₂ hed ↦
    (G.map.edgeOf_eq_edgeOf_iff.mp hed).resolve_right fun h ↦ G.vertexOf_edgeRev_ne d₂
      ((congrArg G.map.vertexOf h).symm.trans
        ((Finset.mem_filter.mp hd₁).2.1.trans (Finset.mem_filter.mp hd₂).2.1.symm))
  have himg : Dv.image G.map.edgeOf = Ev := by
    ext e; simp only [Dv, Ev, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      G.mem_incidentVertices]
    exact ⟨fun ⟨d, ⟨hvd, hdM⟩, hde⟩ ↦ ⟨hde ▸ hdM, d, hde, hvd⟩,
      fun ⟨heM, d, hde, hvd⟩ ↦ ⟨d, ⟨hvd, hde.symm ▸ heM⟩, hde⟩⟩
  rw [show Dv.card = Ev.card by rw [← himg, Finset.card_image_of_injOn hinj], Finset.card_eq_one]
  exact ⟨fun ⟨e, he, huniq⟩ ↦ ⟨e, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩,
        fun e' he' ↦ huniq e' (Finset.mem_filter.mp he').2⟩⟩,
    fun ⟨e, hEv⟩ ↦ let ⟨he, huniq⟩ := Finset.eq_singleton_iff_unique_mem.mp hEv
      ⟨e, (Finset.mem_filter.mp he).2,
        fun e' he' ↦ huniq e' (Finset.mem_filter.mpr ⟨Finset.mem_univ e', he'⟩)⟩⟩

/-- Computable decidability of `IsPerfectMatching`. -/
instance instDecidablePredIsPerfectMatching : DecidablePred G.IsPerfectMatching :=
  fun _ ↦ decidable_of_iff' _ G.isPerfectMatching_iff_card_darts

/-- `G` is perfectly matchable when it admits at least one perfect matching. -/
def HasPerfectMatching : Prop := ∃ M : Finset G.map.Edge, G.IsPerfectMatching M

/-- Canonical matching orientation $\overrightarrow{G}_M$: dart `d` is a primal arc iff
`edgeOf d ∈ M` and its target lies in `S`, or `edgeOf d ∉ M` and its target lies in `T`. -/
@[expose] def isPrimalArc (M : Finset G.map.Edge) (d : G.map.D) : Bool :=
  decide ((G.map.edgeOf d ∈ M ∧ G.part (G.map.vertexOf (G.map.edgeRev d)) = true) ∨
    (G.map.edgeOf d ∉ M ∧ G.part (G.map.vertexOf (G.map.edgeRev d)) = false))

/-- Characterization of `G.isPrimalArc M d = true`. -/
@[simp, grind =] theorem isPrimalArc_eq_true_iff {M : Finset G.map.Edge} {d : G.map.D} :
    G.isPrimalArc M d = true ↔
      (G.map.edgeOf d ∈ M ∧ G.part (G.map.vertexOf (G.map.edgeRev d)) = true) ∨
        (G.map.edgeOf d ∉ M ∧ G.part (G.map.vertexOf (G.map.edgeRev d)) = false) :=
  decide_eq_true_iff

/-- Boolean-equality form of `isPrimalArc`. -/
theorem isPrimalArc_eq_beq (M : Finset G.map.Edge) (d : G.map.D) :
    G.isPrimalArc M d =
      (decide (G.map.edgeOf d ∈ M) == G.part (G.map.vertexOf (G.map.edgeRev d))) := by
  rw [Bool.eq_iff_iff, G.isPrimalArc_eq_true_iff]
  by_cases hm : G.map.edgeOf d ∈ M <;> cases G.part (G.map.vertexOf (G.map.edgeRev d)) <;> simp [hm]

/-- Reversing a dart negates `isPrimalArc`. -/
@[simp, grind =] theorem isPrimalArc_edgeRev (M : Finset G.map.Edge) (d : G.map.D) :
    G.isPrimalArc M (G.map.edgeRev d) = !G.isPrimalArc M d := by
  rw [G.isPrimalArc_eq_beq, G.isPrimalArc_eq_beq, G.map.edgeOf_edgeRev,
    G.map.edgeRev_apply_apply, G.part_edgeRev]
  cases decide (G.map.edgeOf d ∈ M) <;> cases G.part (G.map.vertexOf d) <;> rfl

private theorem card_isPrimalArc_and_mem_M (M : Finset G.map.Edge) (v : G.map.Vertex) :
    (G.part v = false →
      (Finset.univ.filter fun d : G.map.D ↦ G.map.vertexOf d = v ∧ G.isPrimalArc M d = true).card =
        (Finset.univ.filter fun d : G.map.D ↦ G.map.vertexOf d = v ∧ G.map.edgeOf d ∈ M).card) ∧
    (G.part v = true →
      (Finset.univ.filter fun d : G.map.D ↦ G.map.vertexOf d = v ∧ G.isPrimalArc M d = true).card +
        (Finset.univ.filter fun d : G.map.D ↦ G.map.vertexOf d = v ∧ G.map.edgeOf d ∈ M).card =
          G.map.vertexDegree v) := by
  refine ⟨fun hp ↦ congrArg Finset.card (Finset.ext fun d ↦ ?_), fun hp ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.isPrimalArc_eq_beq]
    refine and_congr_right fun hvd ↦ ?_; rw [G.part_edgeRev, hvd, hp]; simp
  · let Sv := Finset.univ.filter fun d : G.map.D ↦ G.map.vertexOf d = v
    have hsplit := Finset.card_filter_add_card_filter_not (s := Sv) (fun d ↦ G.map.edgeOf d ∈ M)
    have h2 : Sv.filter (fun d ↦ ¬ G.map.edgeOf d ∈ M) =
        Finset.univ.filter (fun d : G.map.D ↦ G.map.vertexOf d = v ∧ G.isPrimalArc M d = true) := by
      ext d; simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and, G.isPrimalArc_eq_beq]
      refine and_congr_right fun hvd ↦ ?_; rw [G.part_edgeRev, hvd, hp]
      by_cases hm : G.map.edgeOf d ∈ M <;> simp [hm]
    rw [show Sv.filter (fun d ↦ G.map.edgeOf d ∈ M) =
      Finset.univ.filter (fun d : G.map.D ↦ G.map.vertexOf d = v ∧ G.map.edgeOf d ∈ M) by
        ext d; simp [Sv], h2, ← G.map.vertexDegree_def v, add_comm] at hsplit
    exact hsplit

/-- Out-degree of every vertex in $\overrightarrow{G}_M$ for a perfect matching `M`: `1` at `T`
(`part v = false`) and `vertexDegree v - 1` at `S` (`part v = true`). -/
theorem IsPerfectMatching.card_isPrimalArc_eq {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) (v : G.map.Vertex) :
    (Finset.univ.filter fun d : G.map.D ↦ G.map.vertexOf d = v ∧ G.isPrimalArc M d = true).card =
      if G.part v = true then G.map.vertexDegree v - 1 else 1 := by
  have hm1 := G.isPerfectMatching_iff_card_darts.mp hM v
  have ⟨hf, ht⟩ := G.card_isPrimalArc_and_mem_M M v
  cases hp : G.part v
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hf hp).trans hm1
  · simp only [↓reduceIte]; have h := ht hp; omega

/-- **Di-circuit equivalence characterization of perfect-matching orientations.** An edge
orientation `dir : G.map.D → Bool` (`∀ d, dir (edgeRev d) = !dir d`) arises as `G.isPrimalArc M'`
for a perfect matching `M'` iff at every vertex `v` it has the same out-degree as `M`. -/
theorem IsPerfectMatching.exists_isPerfectMatching_isPrimalArc_eq_iff
    {G : PlaneBipartiteGraph.{u}} {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M)
    {dir : G.map.D → Bool} (hdir : ∀ d : G.map.D, dir (G.map.edgeRev d) = !dir d) :
    (∃ M' : Finset G.map.Edge, G.IsPerfectMatching M' ∧ G.isPrimalArc M' = dir) ↔
      ∀ v : G.map.Vertex,
        (Finset.univ.filter fun d : G.map.D ↦ G.map.vertexOf d = v ∧ dir d = true).card =
          (Finset.univ.filter fun d : G.map.D ↦
            G.map.vertexOf d = v ∧ G.isPrimalArc M d = true).card := by
  refine ⟨fun ⟨M', hM', h⟩ v ↦ by rw [← h, hM'.card_isPrimalArc_eq v, hM.card_isPrimalArc_eq v],
    fun hdeg ↦ ?_⟩
  let M' : Finset G.map.Edge := (Finset.univ.filter fun d : G.map.D ↦
    dir d = true ∧ G.part (G.map.vertexOf (G.map.edgeRev d)) = true).image G.map.edgeOf
  have hmem_M' (d : G.map.D) :
      G.map.edgeOf d ∈ M' ↔ (dir d == G.part (G.map.vertexOf (G.map.edgeRev d))) = true := by
    simp only [M', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨d', ⟨hd'1, hd'2⟩, hed⟩ ↦ ?_, fun hbeq ↦ ?_⟩
    · rcases G.map.edgeOf_eq_edgeOf_iff.mp hed with rfl | rfl
      · simp [hd'1, hd'2]
      · rw [hdir d] at hd'1; rw [G.map.edgeRev_apply_apply] at hd'2
        rw [G.part_edgeRev d, hd'2]; revert hd'1; cases dir d <;> decide
    · cases hp : G.part (G.map.vertexOf (G.map.edgeRev d)) with
      | true => rw [hp] at hbeq; exact ⟨d, ⟨by simpa using hbeq, hp⟩, rfl⟩
      | false =>
        rw [hp] at hbeq; have hd0 : dir d = false := by simpa using hbeq
        refine ⟨G.map.edgeRev d, ⟨by rw [hdir d, hd0]; rfl, ?_⟩, G.map.edgeOf_edgeRev d⟩
        rw [G.map.edgeRev_apply_apply]; have hp' := G.part_edgeRev d; rw [hp] at hp'
        revert hp'; cases G.part (G.map.vertexOf d) <;> decide
  have harc : G.isPrimalArc M' = dir := by
    ext d; rw [G.isPrimalArc_eq_beq]; have hm := hmem_M' d
    cases h1 : dir d <;> cases h2 : G.part (G.map.vertexOf (G.map.edgeRev d)) <;> simp_all
  refine ⟨M', G.isPerfectMatching_iff_card_darts.mpr fun v ↦ ?_, harc⟩
  have hm1 := G.isPerfectMatching_iff_card_darts.mp hM v
  have ⟨hf, ht⟩ := G.card_isPrimalArc_and_mem_M M v
  have ⟨hf', ht'⟩ := G.card_isPrimalArc_and_mem_M M' v
  have hd_eq : (Finset.univ.filter fun d : G.map.D ↦
      G.map.vertexOf d = v ∧ G.isPrimalArc M' d = true).card = (Finset.univ.filter fun d : G.map.D ↦
        G.map.vertexOf d = v ∧ G.isPrimalArc M d = true).card := by rw [harc, hdeg v]
  cases hp : G.part v
  · exact (hf' hp).symm.trans (hd_eq.trans ((hf hp).trans hm1))
  · have h1 := ht hp; have h2 := ht' hp; omega

/-! ### 3. Alternating Faces, Clar/Fries Sets, and the Double-Weighted Clar–Fries Problem -/

/-- A face `F` of `G` is `M`-alternating when consecutive boundary edges along `facePerm`
alternate between `M` and its complement. -/
def IsAlternatingFace (M : Finset G.map.Edge) (F : G.map.Face) : Prop :=
  ∀ d : G.map.D, G.map.faceOf d = F → (G.map.edgeOf (G.map.facePerm d) ∈ M ↔ G.map.edgeOf d ∉ M)

/-- Computable decidability of `IsAlternatingFace`. -/
instance instDecidableIsAlternatingFace (M : Finset G.map.Edge) (F : G.map.Face) :
    Decidable (G.IsAlternatingFace M F) := inferInstanceAs (Decidable
  (∀ d : G.map.D, G.map.faceOf d = F → (G.map.edgeOf (G.map.facePerm d) ∈ M ↔ G.map.edgeOf d ∉ M)))

/-- A face `F` is anti-clockwise oriented in $\overrightarrow{G}_M$ when every boundary dart `d`
with `faceOf d = F` is a primal arc of $\overrightarrow{G}_M$. -/
def IsAntiClockwiseFace (M : Finset G.map.Edge) (F : G.map.Face) : Prop :=
  ∀ d : G.map.D, G.map.faceOf d = F → G.isPrimalArc M d = true

/-- Computable decidability of `IsAntiClockwiseFace`. -/
instance instDecidableIsAntiClockwiseFace (M : Finset G.map.Edge) (F : G.map.Face) :
    Decidable (G.IsAntiClockwiseFace M F) :=
  inferInstanceAs (Decidable (∀ d : G.map.D, G.map.faceOf d = F → G.isPrimalArc M d = true))

/-- A face `F` is clockwise oriented in $\overrightarrow{G}_M$ when `edgeRev d` is a primal arc for
every boundary dart `d` of `F`. -/
def IsClockwiseFace (M : Finset G.map.Edge) (F : G.map.Face) : Prop :=
  ∀ d : G.map.D, G.map.faceOf d = F → G.isPrimalArc M (G.map.edgeRev d) = true

/-- Computable decidability of `IsClockwiseFace`. -/
instance instDecidableIsClockwiseFace (M : Finset G.map.Edge) (F : G.map.Face) :
    Decidable (G.IsClockwiseFace M F) := inferInstanceAs
  (Decidable (∀ d : G.map.D, G.map.faceOf d = F → G.isPrimalArc M (G.map.edgeRev d) = true))

/-- Equivalent `false`-valued characterization of `IsClockwiseFace`. -/
theorem isClockwiseFace_iff_isPrimalArc_eq_false {M : Finset G.map.Edge} {F : G.map.Face} :
    G.IsClockwiseFace M F ↔ ∀ d : G.map.D, G.map.faceOf d = F → G.isPrimalArc M d = false := by
  refine forall_congr' fun d ↦ imp_congr_right fun _ ↦ ?_
  rw [G.isPrimalArc_edgeRev]; cases G.isPrimalArc M d <;> simp

/-- No face can be simultaneously clockwise and anti-clockwise in $\overrightarrow{G}_M$. -/
theorem not_isClockwiseFace_and_isAntiClockwiseFace (M : Finset G.map.Edge) (F : G.map.Face) :
    ¬ (G.IsClockwiseFace M F ∧ G.IsAntiClockwiseFace M F) := fun ⟨hcw, hacw⟩ ↦
  let ⟨d, hd⟩ := G.map.faceOf_surjective F
  Bool.false_ne_true
    ((G.isClockwiseFace_iff_isPrimalArc_eq_false.mp hcw d hd).symm.trans (hacw d hd))

/-- Stepping along `facePerm` preserves `isPrimalArc` iff consecutive boundary edges have opposite
membership in `M`. -/
theorem isPrimalArc_facePerm_eq_iff (M : Finset G.map.Edge) (d : G.map.D) :
    G.isPrimalArc M (G.map.facePerm d) = G.isPrimalArc M d ↔
      (G.map.edgeOf (G.map.facePerm d) ∈ M ↔ G.map.edgeOf d ∉ M) := by
  rw [G.isPrimalArc_eq_beq, G.isPrimalArc_eq_beq, G.part_edgeRev (G.map.facePerm d),
    vertexOf_facePerm]
  by_cases h1 : G.map.edgeOf (G.map.facePerm d) ∈ M <;>
    by_cases h2 : G.map.edgeOf d ∈ M <;>
    cases G.part (G.map.vertexOf (G.map.edgeRev d)) <;> simp [h1, h2]

/-- **One-way circuit characterization of alternating faces.** A face `F` is `M`-alternating iff
its boundary circuit is either clockwise or anti-clockwise in $\overrightarrow{G}_M$. -/
theorem isAlternatingFace_iff {M : Finset G.map.Edge} {F : G.map.Face} :
    G.IsAlternatingFace M F ↔ G.IsClockwiseFace M F ∨ G.IsAntiClockwiseFace M F := by
  refine ⟨fun halt ↦ ?_, fun h d hd ↦ ?_⟩
  · obtain ⟨d₀, rfl⟩ := G.map.faceOf_surjective F
    have hconst (d : G.map.D) (hd : G.map.faceOf d = G.map.faceOf d₀) :
        G.isPrimalArc M d = G.isPrimalArc M d₀ := by
      obtain ⟨n, _, hn⟩ :=
        (G.map.faceOf_eq_faceOf_iff.mp hd).symm.exists_pos_pow_eq_of_mem_periodicPts
          (G.map.facePerm.injective.mem_periodicPts d₀)
      have hiter (k : ℕ) : G.isPrimalArc M ((G.map.facePerm ^ k) d₀) = G.isPrimalArc M d₀ := by
        induction k with
        | zero => rfl
        | succ k ih =>
          have hfk : G.map.faceOf ((G.map.facePerm ^ k) d₀) = G.map.faceOf d₀ :=
            G.map.faceOf_eq_faceOf_iff.mpr (Equiv.Perm.SameCycle.symm ⟨(k : ℤ), by simp⟩)
          rw [show (G.map.facePerm ^ (k + 1)) d₀ = G.map.facePerm ((G.map.facePerm ^ k) d₀) by
              rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow, Function.iterate_succ_apply'],
            (G.isPrimalArc_facePerm_eq_iff M _).mpr (halt _ hfk), ih]
      exact hn ▸ hiter n
    cases h0 : G.isPrimalArc M d₀
    · exact Or.inl
        (G.isClockwiseFace_iff_isPrimalArc_eq_false.mpr fun d hd ↦ (hconst d hd).trans h0)
    · exact Or.inr fun d hd ↦ (hconst d hd).trans h0
  · rw [← G.isPrimalArc_facePerm_eq_iff]
    exact h.elim
      (fun hcw ↦ (G.isClockwiseFace_iff_isPrimalArc_eq_false.mp hcw _
        ((G.map.faceOf_facePerm d).trans hd)).trans
        (G.isClockwiseFace_iff_isPrimalArc_eq_false.mp hcw d hd).symm)
      (fun hacw ↦ (hacw _ ((G.map.faceOf_facePerm d).trans hd)).trans (hacw d hd).symm)

/-- **Opposite orientations of adjacent alternating faces.** -/
theorem isClockwiseFace_iff_isAntiClockwiseFace_of_edgeRev {M : Finset G.map.Edge} {d : G.map.D}
    (h₁ : G.IsAlternatingFace M (G.map.faceOf d))
    (h₂ : G.IsAlternatingFace M (G.map.faceOf (G.map.edgeRev d))) :
    G.IsClockwiseFace M (G.map.faceOf d) ↔
      G.IsAntiClockwiseFace M (G.map.faceOf (G.map.edgeRev d)) := by
  refine ⟨fun hcw ↦ (G.isAlternatingFace_iff.mp h₂).resolve_left fun hcw₂ ↦ Bool.false_ne_true
      ((G.isClockwiseFace_iff_isPrimalArc_eq_false.mp hcw₂ (G.map.edgeRev d) rfl).symm.trans
        (hcw d rfl)),
    fun hacw₂ ↦ (G.isAlternatingFace_iff.mp h₁).resolve_right fun hacw₁ ↦ ?_⟩
  have h1 := hacw₁ d rfl; have h2 := hacw₂ (G.map.edgeRev d) rfl
  rw [G.isPrimalArc_edgeRev, h1] at h2; exact Bool.false_ne_true h2

/-- The finite set of clockwise `M`-alternating faces of `G`. -/
@[expose] def clockwiseFaces (M : Finset G.map.Edge) : Finset G.map.Face :=
  Finset.univ.filter (G.IsClockwiseFace M)

/-- The finite set of anti-clockwise `M`-alternating faces of `G`. -/
@[expose] def antiClockwiseFaces (M : Finset G.map.Edge) : Finset G.map.Face :=
  Finset.univ.filter (G.IsAntiClockwiseFace M)

/-- The finite set of all `M`-alternating faces of `G`. -/
@[expose] def alternatingFaces (M : Finset G.map.Edge) : Finset G.map.Face :=
  Finset.univ.filter (G.IsAlternatingFace M)

/-- `clockwiseFaces M` and `antiClockwiseFaces M` are disjoint. -/
theorem disjoint_clockwiseFaces_antiClockwiseFaces (M : Finset G.map.Edge) :
    Disjoint (G.clockwiseFaces M) (G.antiClockwiseFaces M) :=
  Finset.disjoint_left.mpr fun F hcw hacw ↦ G.not_isClockwiseFace_and_isAntiClockwiseFace M F
    ⟨(Finset.mem_filter.mp hcw).2, (Finset.mem_filter.mp hacw).2⟩

/-- `clockwiseFaces M ∪ antiClockwiseFaces M = alternatingFaces M`. -/
theorem clockwiseFaces_union_antiClockwiseFaces (M : Finset G.map.Edge) :
    G.clockwiseFaces M ∪ G.antiClockwiseFaces M = G.alternatingFaces M := by
  ext F; simp [clockwiseFaces, antiClockwiseFaces, alternatingFaces, G.isAlternatingFace_iff]

/-- A set `C'` of faces of `G` is a **Clar-set** when its members are pairwise node-disjoint and
simultaneously `M`-alternating for some perfect matching `M` of `G`. -/
def IsClarSet (C' : Finset G.map.Face) : Prop :=
  (C' : Set G.map.Face).Pairwise G.AreFaceDisjoint ∧
    ∃ M : Finset G.map.Edge, G.IsPerfectMatching M ∧ ∀ F ∈ C', G.IsAlternatingFace M F

/-- Computable decidability of `IsClarSet`. -/
instance instDecidablePredIsClarSet : DecidablePred G.IsClarSet := fun C' ↦ inferInstanceAs
  (Decidable ((C' : Set G.map.Face).Pairwise G.AreFaceDisjoint ∧
    ∃ M : Finset G.map.Edge, G.IsPerfectMatching M ∧ ∀ F ∈ C', G.IsAlternatingFace M F))

/-- A set `F'` of faces of `G` is a **Fries-set** (resonant set) when its members are
simultaneously `M`-alternating for some perfect matching `M` of `G`. -/
def IsFriesSet (F' : Finset G.map.Face) : Prop :=
  ∃ M : Finset G.map.Edge, G.IsPerfectMatching M ∧ ∀ F ∈ F', G.IsAlternatingFace M F

/-- Computable decidability of `IsFriesSet`. -/
instance instDecidablePredIsFriesSet : DecidablePred G.IsFriesSet := fun F' ↦ inferInstanceAs
  (Decidable (∃ M : Finset G.map.Edge, G.IsPerfectMatching M ∧ ∀ F ∈ F', G.IsAlternatingFace M F))

/-- Every Clar-set is a Fries-set. -/
theorem IsClarSet.isFriesSet {G : PlaneBipartiteGraph.{u}} {C' : Finset G.map.Face}
    (h : G.IsClarSet C') : G.IsFriesSet C' := h.2

private theorem exists_shared_dart_of_not_areFaceDisjoint {M : Finset G.map.Edge}
    (hM : G.IsPerfectMatching M) {F₁ F₂ : G.map.Face} (hne : F₁ ≠ F₂)
    (halt₁ : G.IsAlternatingFace M F₁) (halt₂ : G.IsAlternatingFace M F₂)
    (hnot : ¬ G.AreFaceDisjoint F₁ F₂) :
    ∃ d : G.map.D, G.map.faceOf d = F₁ ∧ G.map.faceOf (G.map.edgeRev d) = F₂ := by
  have hex_edge {F : G.map.Face} (halt : G.IsAlternatingFace M F) {v : G.map.Vertex}
      (hv : v ∈ G.faceVertices F) : ∃ e ∈ G.faceEdges F, e ∈ M ∧ v ∈ G.incidentVertices e := by
    obtain ⟨d, hdF, rfl⟩ := G.mem_faceVertices.mp hv; let d' := G.map.facePerm⁻¹ d
    have hfp : G.map.facePerm d' = d := by simp [d']
    have hd'F : G.map.faceOf d' = F := by rw [← G.map.faceOf_facePerm d', hfp, hdF]
    by_cases hm : G.map.edgeOf d ∈ M
    · exact ⟨G.map.edgeOf d, G.mem_faceEdges.mpr ⟨d, hdF, rfl⟩, hm,
        G.mem_incidentVertices.mpr ⟨d, rfl, rfl⟩⟩
    · have ha := halt d' hd'F; rw [hfp] at ha
      refine ⟨G.map.edgeOf d', G.mem_faceEdges.mpr ⟨d', hd'F, rfl⟩,
        of_not_not fun h ↦ hm (ha.mpr h), ?_⟩
      rw [G.incidentVertices_edgeOf, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr ((congrArg G.map.vertexOf hfp).symm.trans (vertexOf_facePerm G.map d'))
  obtain ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp hnot
  obtain ⟨e₁, he₁F, he₁M, hv_e₁⟩ := hex_edge halt₁ hv₁
  obtain ⟨e₂, he₂F, he₂M, hv_e₂⟩ := hex_edge halt₂ hv₂; obtain ⟨e, _, huniq⟩ := hM v
  have heq : e₁ = e₂ := (huniq e₁ ⟨he₁M, hv_e₁⟩).trans (huniq e₂ ⟨he₂M, hv_e₂⟩).symm
  subst heq; obtain ⟨d, hdF₁, rfl⟩ := G.mem_faceEdges.mp he₁F
  exact ⟨d, hdF₁, (G.edgeOf_mem_faceEdges_iff.mp he₂F).resolve_left fun h ↦ hne (hdF₁.symm.trans h)⟩

/-- **Distinct clockwise `M`-alternating faces of a perfect matching are node-disjoint.** -/
theorem IsPerfectMatching.areFaceDisjoint_of_isClockwiseFace {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) {F₁ F₂ : G.map.Face} (hne : F₁ ≠ F₂)
    (hcw₁ : G.IsClockwiseFace M F₁) (hcw₂ : G.IsClockwiseFace M F₂) : G.AreFaceDisjoint F₁ F₂ := by
  by_contra hnot
  have h₁ := G.isAlternatingFace_iff.mpr (Or.inl hcw₁)
  have h₂ := G.isAlternatingFace_iff.mpr (Or.inl hcw₂)
  obtain ⟨d, rfl, rfl⟩ := G.exists_shared_dart_of_not_areFaceDisjoint hM hne h₁ h₂ hnot
  exact G.not_isClockwiseFace_and_isAntiClockwiseFace M _
    ⟨hcw₂, (G.isClockwiseFace_iff_isAntiClockwiseFace_of_edgeRev h₁ h₂).mp hcw₁⟩

/-- **Distinct anti-clockwise `M`-alternating faces of a perfect matching are node-disjoint.** -/
theorem IsPerfectMatching.areFaceDisjoint_of_isAntiClockwiseFace {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) {F₁ F₂ : G.map.Face} (hne : F₁ ≠ F₂)
    (hacw₁ : G.IsAntiClockwiseFace M F₁) (hacw₂ : G.IsAntiClockwiseFace M F₂) :
    G.AreFaceDisjoint F₁ F₂ := by
  by_contra hnot
  have h₁ := G.isAlternatingFace_iff.mpr (Or.inr hacw₁)
  have h₂ := G.isAlternatingFace_iff.mpr (Or.inr hacw₂)
  obtain ⟨d, rfl, rfl⟩ := G.exists_shared_dart_of_not_areFaceDisjoint hM hne h₁ h₂ hnot
  have ha := G.isClockwiseFace_iff_isAntiClockwiseFace_of_edgeRev
    (d := G.map.edgeRev d) h₂ (by rwa [G.map.edgeRev_apply_apply])
  rw [G.map.edgeRev_apply_apply] at ha
  exact G.not_isClockwiseFace_and_isAntiClockwiseFace M _ ⟨ha.mpr hacw₁, hacw₂⟩

/-- For any perfect matching `M`, the clockwise `M`-alternating faces form a Clar-set. -/
theorem IsPerfectMatching.isClarSet_clockwiseFaces {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) : G.IsClarSet (G.clockwiseFaces M) :=
  ⟨fun _ h₁ _ h₂ hne ↦ hM.areFaceDisjoint_of_isClockwiseFace hne
      (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2,
    M, hM, fun _ hF ↦ G.isAlternatingFace_iff.mpr (Or.inl (Finset.mem_filter.mp hF).2)⟩

/-- For any perfect matching `M`, the anti-clockwise `M`-alternating faces form a Clar-set. -/
theorem IsPerfectMatching.isClarSet_antiClockwiseFaces {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) : G.IsClarSet (G.antiClockwiseFaces M) :=
  ⟨fun _ h₁ _ h₂ hne ↦ hM.areFaceDisjoint_of_isAntiClockwiseFace hne
      (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2,
    M, hM, fun _ hF ↦ G.isAlternatingFace_iff.mpr (Or.inr (Finset.mem_filter.mp hF).2)⟩

/-- For any perfect matching `M`, `alternatingFaces M` is a Fries-set. -/
theorem IsPerfectMatching.isFriesSet_alternatingFaces {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) : G.IsFriesSet (G.alternatingFaces M) :=
  ⟨M, hM, fun _ hF ↦ (Finset.mem_filter.mp hF).2⟩

/-- **Fries-set decomposition.** Every Fries-set `F'` witnessed by a perfect matching `M` splits
into two disjoint Clar-sets: its clockwise and anti-clockwise `M`-alternating members. -/
theorem IsFriesSet.exists_clarSet_partition {G : PlaneBipartiteGraph.{u}}
    {F' : Finset G.map.Face} (hF' : G.IsFriesSet F') :
    ∃ M : Finset G.map.Edge, G.IsPerfectMatching M ∧
      G.IsClarSet (F'.filter (G.IsClockwiseFace M)) ∧
      G.IsClarSet (F'.filter (G.IsAntiClockwiseFace M)) ∧
      Disjoint (F'.filter (G.IsClockwiseFace M)) (F'.filter (G.IsAntiClockwiseFace M)) ∧
      F'.filter (G.IsClockwiseFace M) ∪ F'.filter (G.IsAntiClockwiseFace M) = F' := by
  obtain ⟨M, hM, halt⟩ := hF'
  refine ⟨M, hM,
    ⟨fun _ h₁ _ h₂ hne ↦ hM.areFaceDisjoint_of_isClockwiseFace hne
        (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2,
      M, hM, fun F hF ↦ halt F (Finset.mem_filter.mp hF).1⟩,
    ⟨fun _ h₁ _ h₂ hne ↦ hM.areFaceDisjoint_of_isAntiClockwiseFace hne
        (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2,
      M, hM, fun F hF ↦ halt F (Finset.mem_filter.mp hF).1⟩,
    Finset.disjoint_left.mpr fun F hcw hacw ↦ G.not_isClockwiseFace_and_isAntiClockwiseFace M F
      ⟨(Finset.mem_filter.mp hcw).2, (Finset.mem_filter.mp hacw).2⟩, Finset.ext fun F ↦ ?_⟩
  simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hF ↦ (G.isAlternatingFace_iff.mp (halt F hF)).elim
    (fun hcw ↦ Or.inl ⟨hF, hcw⟩) (fun hacw ↦ Or.inr ⟨hF, hacw⟩)⟩

private theorem existsUnique_symmDiff_pair {α : Type*} [DecidableEq α] {M U : Finset α}
    {P : α → Prop} (hM : ∃! e, e ∈ M ∧ P e) {e₁ e₂ : α}
    (hU : ∀ e, P e → (e ∈ U ↔ e = e₁ ∨ e = e₂)) (hp₁ : P e₁) (hp₂ : P e₂)
    (he₁M : e₁ ∈ M) (he₂M : e₂ ∉ M) : ∃! e, e ∈ symmDiff M U ∧ P e := by
  obtain ⟨eM, _, heM_uniq⟩ := hM; have he₁_eq := heM_uniq e₁ ⟨he₁M, hp₁⟩
  have hmem (e : α) : e ∈ symmDiff M U ↔ (e ∈ M ↔ e ∉ U) := by rw [Finset.mem_symmDiff]; tauto
  have he₂U := (hU e₂ hp₂).mpr (Or.inr rfl); have he₁U := (hU e₁ hp₁).mpr (Or.inl rfl)
  refine ⟨e₂, ⟨(hmem e₂).mpr ⟨fun h ↦ absurd h he₂M, fun h ↦ absurd he₂U h⟩, hp₂⟩,
    fun e' ⟨he'M', hpe'⟩ ↦ ?_⟩
  by_cases he'U : e' ∈ U
  · exact ((hU e' hpe').mp he'U).resolve_left fun h1 ↦ by
      rw [h1] at he'M' he'U; exact (((hmem e₁).mp he'M').mp he₁M) he'U
  · have he'_eq := (heM_uniq e' ⟨((hmem e').mp he'M').mpr he'U, hpe'⟩).trans he₁_eq.symm
    rw [he'_eq] at he'U; exact absurd he₁U he'U

/-- **Clar-set clockwise alignment.** For any Clar-set `C'`, taking the symmetric difference of a
witnessing perfect matching `M` with the union of edge sets of the anti-clockwise members of `C'`
yields a perfect matching `M'` under which every member of `C'` is `M'`-alternating and
clockwise. -/
theorem IsClarSet.exists_isPerfectMatching_forall_isClockwiseFace {G : PlaneBipartiteGraph.{u}}
    {C' : Finset G.map.Face} (hC' : G.IsClarSet C') :
    ∃ M' : Finset G.map.Edge, G.IsPerfectMatching M' ∧ ∀ F ∈ C', G.IsClockwiseFace M' F := by
  obtain ⟨hdisj, M, hM, halt⟩ := hC'
  let Cac := C'.filter (G.IsAntiClockwiseFace M); let U := Cac.biUnion G.faceEdges
  let M' : Finset G.map.Edge := symmDiff M U
  have hmem_M' (e : G.map.Edge) : e ∈ M' ↔ (e ∈ M ↔ e ∉ U) := by
    simp only [M', Finset.mem_symmDiff]; tauto
  have hCac_disj : (Cac : Set G.map.Face).Pairwise G.AreFaceDisjoint :=
    hdisj.mono fun _ hF ↦ (Finset.mem_filter.mp hF).1
  refine ⟨M', fun v ↦ ?_, fun F hF ↦ G.isClockwiseFace_iff_isPrimalArc_eq_false.mpr fun d hdF ↦ ?_⟩
  · by_cases hv_ex : ∃ F₀ ∈ Cac, v ∈ G.faceVertices F₀
    · obtain ⟨F₀, hF₀_mem, hvF₀⟩ := hv_ex
      have hF₀_uniq (F₁) (hF₁ : F₁ ∈ Cac) (hvF₁ : v ∈ G.faceVertices F₁) : F₁ = F₀ := by
        by_contra hne; exact Finset.disjoint_left.mp (hCac_disj hF₁ hF₀_mem hne) hvF₁ hvF₀
      obtain ⟨d, hdF₀, hvd⟩ := G.mem_faceVertices.mp hvF₀; let d' := G.map.facePerm⁻¹ d
      have hfp_d' : G.map.facePerm d' = d := by simp [d']
      have hd'F₀ : G.map.faceOf d' = F₀ := by rw [← G.map.faceOf_facePerm d', hfp_d', hdF₀]
      let e₁ := G.map.edgeOf d; let e₂ := G.map.edgeOf d'
      have hp₁ : v ∈ G.incidentVertices e₁ := G.mem_incidentVertices.mpr ⟨d, rfl, hvd⟩
      have hp₂ : v ∈ G.incidentVertices e₂ := G.mem_incidentVertices.mpr ⟨G.map.edgeRev d',
        G.map.edgeOf_edgeRev d', (vertexOf_facePerm G.map d').symm.trans (hfp_d' ▸ hvd)⟩
      have hU_pair (e : G.map.Edge) (hve : v ∈ G.incidentVertices e) :
          e ∈ U ↔ e = e₁ ∨ e = e₂ := by
        rw [show (e ∈ U) ↔ e ∈ G.faceEdges F₀ from Finset.mem_biUnion.trans
          ⟨fun ⟨F₁, hF₁, heF₁⟩ ↦
            hF₀_uniq F₁ hF₁ (G.subset_faceVertices_of_mem_faceEdges heF₁ hve) ▸ heF₁,
           fun he₀ ↦ ⟨F₀, hF₀_mem, he₀⟩⟩]
        refine ⟨fun heF₀ ↦ ?_, fun h ↦ h.elim
          (fun h1 ↦ h1 ▸ G.mem_faceEdges.mpr ⟨d, hdF₀, rfl⟩)
          (fun h2 ↦ h2 ▸ G.mem_faceEdges.mpr ⟨d', hd'F₀, rfl⟩)⟩
        obtain ⟨df, hdfF₀, rfl⟩ := G.mem_faceEdges.mp heF₀
        rcases Finset.mem_insert.mp (G.incidentVertices_edgeOf df ▸ hve) with hv_src | hv_tgt
        · exact Or.inl (congrArg G.map.edgeOf
            (G.isSimpleFaceBoundary df d (hdfF₀.trans hdF₀.symm) (hv_src.symm.trans hvd.symm)))
        · have hfp_eq := G.isSimpleFaceBoundary (G.map.facePerm df) d
            ((G.map.faceOf_facePerm df).trans (hdfF₀.trans hdF₀.symm))
            ((vertexOf_facePerm G.map df).trans
              ((Finset.mem_singleton.mp hv_tgt).symm.trans hvd.symm))
          exact Or.inr (congrArg G.map.edgeOf
            (by dsimp only [d']; rw [← hfp_eq, Equiv.Perm.inv_def, Equiv.symm_apply_apply]))
      have halt_F₀ : e₁ ∈ M ↔ e₂ ∉ M := by
        have ha := halt F₀ (Finset.mem_filter.mp hF₀_mem).1 d' hd'F₀; rwa [hfp_d'] at ha
      by_cases he₁M : e₁ ∈ M
      · exact existsUnique_symmDiff_pair (hM v) hU_pair hp₁ hp₂ he₁M (halt_F₀.mp he₁M)
      · exact existsUnique_symmDiff_pair (hM v) (fun e hve ↦ (hU_pair e hve).trans or_comm) hp₂ hp₁
          (of_not_not fun hnot ↦ he₁M (halt_F₀.mpr hnot)) he₁M
    · push Not at hv_ex
      have hnotU (e) (hve : v ∈ G.incidentVertices e) (heU : e ∈ U) : False :=
        let ⟨F₁, hF₁, heF₁⟩ := Finset.mem_biUnion.mp heU
        hv_ex F₁ hF₁ (G.subset_faceVertices_of_mem_faceEdges heF₁ hve)
      obtain ⟨eM, ⟨heM_in, hveM⟩, heM_uniq⟩ := hM v
      exact ⟨eM, ⟨(hmem_M' eM).mpr ⟨fun _ ↦ hnotU eM hveM, fun _ ↦ heM_in⟩, hveM⟩,
        fun e' ⟨he'M', hve'⟩ ↦ heM_uniq e' ⟨((hmem_M' e').mp he'M').mpr (hnotU e' hve'), hve'⟩⟩
  · by_cases hFac : G.IsAntiClockwiseFace M F
    · have hFU : G.map.edgeOf d ∈ U := Finset.mem_biUnion.mpr
        ⟨F, Finset.mem_filter.mpr ⟨hF, hFac⟩, G.mem_faceEdges.mpr ⟨d, hdF, rfl⟩⟩
      have hm_flip : decide (G.map.edgeOf d ∈ M') = !decide (G.map.edgeOf d ∈ M) := by
        have hmiff : G.map.edgeOf d ∈ M' ↔ G.map.edgeOf d ∉ M := by rw [hmem_M']; simp [hFU]
        by_cases hm : G.map.edgeOf d ∈ M <;> simp [hmiff, hm]
      have htrue := hFac d hdF; rw [G.isPrimalArc_eq_beq] at htrue ⊢; rw [hm_flip]
      revert htrue
      cases decide (G.map.edgeOf d ∈ M) <;> cases G.part (G.map.vertexOf (G.map.edgeRev d)) <;>
        decide
    · have hnotU : G.map.edgeOf d ∉ U := fun heU ↦ by
        obtain ⟨F₁, hF₁, heF₁⟩ := Finset.mem_biUnion.mp heU
        exact Finset.disjoint_left.mp
          ((hdisj (Finset.mem_filter.mp hF₁).1 hF
            (fun heq ↦ hFac (heq ▸ (Finset.mem_filter.mp hF₁).2))).disjoint_faceEdges)
          heF₁ (G.mem_faceEdges.mpr ⟨d, hdF, rfl⟩)
      rw [G.isPrimalArc_eq_beq, decide_eq_decide.mpr
        ((hmem_M' _).trans ⟨fun h ↦ h.mpr hnotU, fun hm ↦ ⟨fun _ ↦ hnotU, fun _ ↦ hm⟩⟩),
        ← G.isPrimalArc_eq_beq]
      exact G.isClockwiseFace_iff_isPrimalArc_eq_false.mp
        ((G.isAlternatingFace_iff.mp (halt F hF)).resolve_right hFac) d hdF

/-- The **Clar number within `C'`**: maximum cardinality of a Clar-set contained in `C'`. -/
@[expose] def clarNumberWithin (C' : Finset G.map.Face) : ℕ :=
  (Finset.univ.filter fun S : Finset G.map.Face ↦ S ⊆ C' ∧ G.IsClarSet S).sup Finset.card

/-- The **Clar number** of `G`: maximum cardinality of a Clar-set of inner faces. -/
@[expose] def clarNumber : ℕ := G.clarNumberWithin G.innerFaces

/-- The **Fries number within `C'`**: maximum cardinality of a Fries-set contained in `C'`. -/
@[expose] def friesNumberWithin (C' : Finset G.map.Face) : ℕ :=
  (Finset.univ.filter fun S : Finset G.map.Face ↦ S ⊆ C' ∧ G.IsFriesSet S).sup Finset.card

/-- The **Fries number** of `G`: maximum cardinality of a Fries-set of inner faces. -/
@[expose] def friesNumber : ℕ := G.friesNumberWithin G.innerFaces

/-- Within any subset `C'` of faces, the Clar number is at most the Fries number. -/
theorem clarNumberWithin_le_friesNumberWithin (C' : Finset G.map.Face) :
    G.clarNumberWithin C' ≤ G.friesNumberWithin C' :=
  Finset.sup_mono fun S hS ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ S, (Finset.mem_filter.mp hS).2.1, (Finset.mem_filter.mp hS).2.2.isFriesSet⟩

/-- The Clar number of `G` is at most the Fries number of `G`. -/
theorem clarNumber_le_friesNumber : G.clarNumber ≤ G.friesNumber :=
  G.clarNumberWithin_le_friesNumberWithin G.innerFaces

/-- When `G` is perfectly matchable, the empty set is a Clar-set. -/
theorem HasPerfectMatching.isClarSet_empty {G : PlaneBipartiteGraph.{u}}
    (hG : G.HasPerfectMatching) : G.IsClarSet ∅ :=
  let ⟨M, hM⟩ := hG; ⟨by simp, M, hM, fun _ hF ↦ absurd hF (Finset.notMem_empty _)⟩

private theorem isGreatest_finset_sup_card {α : Type*} [Fintype α] {P : Finset α → Prop}
    [DecidablePred P] (h0 : P ∅) :
    IsGreatest {n : ℕ | ∃ S : Finset α, P S ∧ S.card = n}
      ((Finset.univ.filter P).sup Finset.card) := by
  obtain ⟨S₀, hS₀, hmax⟩ := (Finset.univ.filter P).exists_max_image Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  rw [le_antisymm (Finset.sup_le fun S hS ↦ hmax S hS) (Finset.le_sup (f := Finset.card) hS₀)]
  exact ⟨⟨S₀, (Finset.mem_filter.mp hS₀).2, rfl⟩,
    fun _ ⟨S, hS, hcard⟩ ↦ hcard ▸ hmax S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)⟩

/-- When `G` is perfectly matchable, `G.clarNumberWithin C'` is the exact maximum cardinality of a
Clar-set contained in `C'`. -/
theorem HasPerfectMatching.isGreatest_clarNumberWithin {G : PlaneBipartiteGraph.{u}}
    (hG : G.HasPerfectMatching) (C' : Finset G.map.Face) :
    IsGreatest {n : ℕ | ∃ S : Finset G.map.Face, (S ⊆ C' ∧ G.IsClarSet S) ∧ S.card = n}
      (G.clarNumberWithin C') :=
  isGreatest_finset_sup_card ⟨Finset.empty_subset C', hG.isClarSet_empty⟩

/-- When `G` is perfectly matchable, `G.friesNumberWithin C'` is the exact maximum cardinality of
a Fries-set contained in `C'`. -/
theorem HasPerfectMatching.isGreatest_friesNumberWithin {G : PlaneBipartiteGraph.{u}}
    (hG : G.HasPerfectMatching) (C' : Finset G.map.Face) :
    IsGreatest {n : ℕ | ∃ S : Finset G.map.Face, (S ⊆ C' ∧ G.IsFriesSet S) ∧ S.card = n}
      (G.friesNumberWithin C') :=
  isGreatest_finset_sup_card ⟨Finset.empty_subset C', hG.isClarSet_empty.isFriesSet⟩

/-- **Double-weighted Clar–Fries objective.** -/
@[expose] def doubleWeightedClarFriesObj {R : Type*} [AddCommMonoid R]
    (w₁ w₂ : G.map.Face → R) (M : Finset G.map.Edge) : R :=
  setWeight w₁ (G.clockwiseFaces M) + setWeight w₂ (G.antiClockwiseFaces M)

/-- Definitional expansion of `doubleWeightedClarFriesObj`. -/
theorem doubleWeightedClarFriesObj_def {R : Type*} [AddCommMonoid R]
    (w₁ w₂ : G.map.Face → R) (M : Finset G.map.Edge) :
    G.doubleWeightedClarFriesObj w₁ w₂ M =
      setWeight w₁ (G.clockwiseFaces M) + setWeight w₂ (G.antiClockwiseFaces M) := rfl

/-- At `(w, 0)`, `doubleWeightedClarFriesObj` equals the `w`-weight of `clockwiseFaces M`. -/
@[simp] theorem doubleWeightedClarFriesObj_zero {R : Type*} [AddCommMonoid R]
    (w : G.map.Face → R) (M : Finset G.map.Edge) :
    G.doubleWeightedClarFriesObj w 0 M = setWeight w (G.clockwiseFaces M) := by
  simp [doubleWeightedClarFriesObj_def, setWeight_def]

/-- At `(w, w)`, `doubleWeightedClarFriesObj` equals the `w`-weight of `alternatingFaces M`. -/
@[simp] theorem doubleWeightedClarFriesObj_self {R : Type*} [AddCommMonoid R]
    (w : G.map.Face → R) (M : Finset G.map.Edge) :
    G.doubleWeightedClarFriesObj w w M = setWeight w (G.alternatingFaces M) := by
  rw [doubleWeightedClarFriesObj_def, setWeight_def, setWeight_def, setWeight_def,
    ← Finset.sum_union (G.disjoint_clockwiseFaces_antiClockwiseFaces M),
    G.clockwiseFaces_union_antiClockwiseFaces]

private theorem isGreatest_iff_of_mutual_dom {R : Type*} [PartialOrder R] {S T : Set R}
    (hST : S ⊆ T) (hTS : ∀ y ∈ T, ∃ x ∈ S, y ≤ x) (v : R) : IsGreatest S v ↔ IsGreatest T v :=
  ⟨fun ⟨hv, hub⟩ ↦ ⟨hST hv, fun y hy ↦ let ⟨_, hx, hle⟩ := hTS y hy; hle.trans (hub hx)⟩,
   fun ⟨hv, hub⟩ ↦ let ⟨_, hx, hle⟩ := hTS v hv
     ⟨le_antisymm (hub (hST hx)) hle ▸ hx, fun _ hy ↦ hub (hST hy)⟩⟩

/-- **Clar specialization `(w, 0)` of the double-weighted Clar–Fries problem.** -/
theorem isGreatest_doubleWeightedClarFriesObj_zero_iff
    {R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {w : G.map.Face → R} (hw : ∀ F : G.map.Face, 0 ≤ w F) (v : R) :
    IsGreatest {x : R | ∃ M : Finset G.map.Edge, G.IsPerfectMatching M ∧
        G.doubleWeightedClarFriesObj w 0 M = x} v ↔
      IsGreatest {x : R | ∃ C' : Finset G.map.Face, G.IsClarSet C' ∧ setWeight w C' = x} v := by
  refine isGreatest_iff_of_mutual_dom ?_ ?_ v
  · rintro _ ⟨M, hM, rfl⟩
    exact ⟨G.clockwiseFaces M, hM.isClarSet_clockwiseFaces,
      (G.doubleWeightedClarFriesObj_zero w M).symm⟩
  · rintro _ ⟨C', hC', rfl⟩
    obtain ⟨M', hM', hcw⟩ := hC'.exists_isPerfectMatching_forall_isClockwiseFace
    refine ⟨G.doubleWeightedClarFriesObj w 0 M', ⟨M', hM', rfl⟩, ?_⟩
    rw [G.doubleWeightedClarFriesObj_zero, setWeight_def, setWeight_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun F hF ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ F, hcw F hF⟩) (fun F _ _ ↦ hw F)

/-- **Fries specialization `(w, w)` of the double-weighted Clar–Fries problem.** -/
theorem isGreatest_doubleWeightedClarFriesObj_self_iff
    {R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {w : G.map.Face → R} (hw : ∀ F : G.map.Face, 0 ≤ w F) (v : R) :
    IsGreatest {x : R | ∃ M : Finset G.map.Edge, G.IsPerfectMatching M ∧
        G.doubleWeightedClarFriesObj w w M = x} v ↔
      IsGreatest {x : R | ∃ F' : Finset G.map.Face, G.IsFriesSet F' ∧ setWeight w F' = x} v := by
  refine isGreatest_iff_of_mutual_dom ?_ ?_ v
  · rintro _ ⟨M, hM, rfl⟩
    exact ⟨G.alternatingFaces M, hM.isFriesSet_alternatingFaces,
      (G.doubleWeightedClarFriesObj_self w M).symm⟩
  · rintro _ ⟨F', ⟨M, hM, halt⟩, rfl⟩
    refine ⟨G.doubleWeightedClarFriesObj w w M, ⟨M, hM, rfl⟩, ?_⟩
    rw [G.doubleWeightedClarFriesObj_self, setWeight_def, setWeight_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun F hF ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ F, halt F hF⟩) (fun F _ _ ↦ hw F)

end PlaneBipartiteGraph

/-! ### 4. Concrete Intended-Domain Benchmark: The Domino Plane Bipartite Graph -/

section DominoBenchmark

/-- Anti-clockwise vertex rotation of the `6`-vertex, `7`-edge domino plane graph on `Fin 14`. -/
@[expose] def dominoRot : Equiv.Perm (Fin 14) :=
  Equiv.swap 0 2 * Equiv.swap 1 5 * (Equiv.swap 8 4 * Equiv.swap 4 6) *
    Equiv.swap 9 11 * Equiv.swap 10 12 * (Equiv.swap 13 7 * Equiv.swap 7 3)

/-- Fixed-point-free edge-reversal involution pairing darts `2k ↔ 2k + 1` on `Fin 14`. -/
@[expose] def dominoEdgeRev : Equiv.Perm (Fin 14) :=
  Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5 * Equiv.swap 6 7 *
    Equiv.swap 8 9 * Equiv.swap 10 11 * Equiv.swap 12 13

/-- `dominoEdgeRev` is a fixed-point-free involution. -/
theorem isPerfectMatching_dominoEdgeRev : TauCeti.IsPerfectMatching dominoEdgeRev :=
  TauCeti.isPerfectMatching_iff.mpr ⟨by decide, by decide⟩

/-- Underlying `14`-dart ribbon graph of the domino plane graph (`V = 6, E = 7, F = 3`). -/
@[expose] def dominoMap : RibbonGraph.{0} :=
  { D := Fin 14, fintypeD := inferInstance, decidableEqD := inferInstance
    rot := dominoRot, edgeRev := dominoEdgeRev
    isPerfectMatching_edgeRev := isPerfectMatching_dominoEdgeRev }

private def dominoVertIdx : Fin 14 → Fin 6 := ![0, 1, 0, 5, 2, 1, 2, 5, 2, 3, 4, 3, 4, 5]
private def dominoEdgeIdx (d : Fin 14) : Fin 7 := ⟨d.val / 2, by omega⟩
private def dominoFaceIdx : Fin 14 → Fin 3 := ![0, 1, 1, 0, 1, 0, 2, 1, 0, 2, 2, 0, 0, 2]
private def quotEquivOfRep {n m : ℕ} (σ : Equiv.Perm (Fin n)) (idx : Fin n → Fin m)
    (rep : Fin m → Fin n) (hinv : ∀ d : Fin n, idx (σ d) = idx d)
    (hright : ∀ i : Fin m, idx (rep i) = i)
    (horb : ∀ d : Fin n, ∃ k : Fin n, (σ^[k.val]) (rep (idx d)) = d) :
    Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ Fin m :=
  { toFun := Quotient.lift idx fun _ _ hab ↦ hab.apply_eq_of_apply_eq hinv
    invFun := fun i ↦ Quotient.mk _ (rep i)
    left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ let ⟨k, hk⟩ := horb d
      Quotient.sound ⟨(k.val : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hk⟩
    right_inv := hright }
private def dominoVertexEquiv : dominoMap.Vertex ≃ Fin 6 :=
  quotEquivOfRep dominoRot dominoVertIdx ![0, 1, 4, 9, 10, 3] (by decide) (by decide) (by decide)
private def dominoEdgeEquiv : dominoMap.Edge ≃ Fin 7 :=
  quotEquivOfRep dominoEdgeRev dominoEdgeIdx (fun i ↦ ⟨2 * i.val, by omega⟩)
    (by decide) (by decide) (by decide)
private def dominoFaceEquiv : dominoMap.Face ≃ Fin 3 :=
  quotEquivOfRep dominoMap.facePerm dominoFaceIdx ![0, 1, 6] (by decide) (by decide) (by decide)

/-- `dominoMap` has `6` vertices, `7` edges, and `3` faces. -/
theorem counts_dominoMap :
    dominoMap.vertexCount = 6 ∧ dominoMap.edgeCount = 7 ∧ dominoMap.faceCount = 3 :=
  ⟨dominoMap.vertexCount_def.trans
     ((Fintype.card_congr dominoVertexEquiv).trans (Fintype.card_fin 6)),
   dominoMap.edgeCount_def.trans ((Fintype.card_congr dominoEdgeEquiv).trans (Fintype.card_fin 7)),
   dominoMap.faceCount_def.trans ((Fintype.card_congr dominoFaceEquiv).trans (Fintype.card_fin 3))⟩

/-- `dominoMap` is connected. -/
theorem isConnected_dominoMap : dominoMap.IsConnected := by
  have hsameF (a b : Fin 14) (h : dominoFaceIdx a = dominoFaceIdx b) :
      dominoMap.componentOf a = dominoMap.componentOf b := by
    obtain ⟨k, hk⟩ := dominoMap.faceOf_eq_faceOf_iff.mp (dominoFaceEquiv.injective h.symm)
    exact dominoMap.componentOf_eq_componentOf_iff.mpr
      ⟨⟨dominoMap.facePerm ^ k, zpow_mem dominoMap.facePerm_mem_monodromyGroup k⟩, hk⟩
  have h10 := dominoMap.componentOf_edgeRev (0 : Fin 14)
  have h90 := (dominoMap.componentOf_edgeRev (8 : Fin 14)).trans (hsameF 8 0 rfl)
  rw [dominoMap.isConnected_iff_componentCount_eq_one, dominoMap.componentCount_def,
    ← Nat.card_eq_fintype_card, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun c₁ c₂ ↦ ?_⟩, ⟨dominoMap.componentOf (0 : Fin 14)⟩⟩
  have hto0 (d : Fin 14) : dominoMap.componentOf d = dominoMap.componentOf (0 : Fin 14) := by
    rcases (by generalize dominoFaceIdx d = idx; revert idx; decide :
        dominoFaceIdx d = 0 ∨ dominoFaceIdx d = 1 ∨ dominoFaceIdx d = 2) with h | h | h
    · exact hsameF d 0 h
    · exact (hsameF d 1 h).trans h10
    · exact (hsameF d 9 h).trans h90
  obtain ⟨x₁, rfl⟩ := dominoMap.componentOf_surjective c₁
  obtain ⟨x₂, rfl⟩ := dominoMap.componentOf_surjective c₂
  exact (hto0 x₁).trans (hto0 x₂).symm

/-- `dominoMap` is planar (`IsConnected` and Euler characteristic `6 - 7 + 3 = 2`). -/
theorem isPlanar_dominoMap : dominoMap.IsPlanar := by
  rw [dominoMap.isPlanar_iff_eulerChar_eq_two]; refine ⟨isConnected_dominoMap, ?_⟩
  obtain ⟨hV, hE, hF⟩ := counts_dominoMap; rw [dominoMap.eulerChar_def, hV, hE, hF]; rfl

/-- Parity predicate on `Fin 14` darts (`true` on even indices, `false` on odd indices). -/
@[expose] def dominoDartParity (d : Fin 14) : Bool := decide (d.val % 2 = 0)

/-- Proper bipartition coloring on `dominoMap.Vertex`. -/
@[expose] def dominoPart : dominoMap.Vertex → Bool := Quotient.lift dominoDartParity (by
  intro _ _ hab; exact hab.apply_eq_of_apply_eq (f := dominoDartParity)
    (by decide : ∀ d : Fin 14, dominoDartParity (dominoRot d) = dominoDartParity d))

/-- The `6`-vertex, `7`-edge **domino plane bipartite graph** (`2` inner `4`-faces sharing an edge,
`1` outer `6`-face) on `TauCeti.RibbonGraph`. -/
@[expose] def dominoPlaneGraph : PlaneBipartiteGraph.{0} where
  map := dominoMap
  isPlanar := isPlanar_dominoMap
  outerFace := dominoMap.faceOf (0 : Fin 14)
  part := dominoPart
  part_edgeRev := fun (d : Fin 14) ↦
    (by decide : ∀ x : Fin 14, dominoDartParity (dominoEdgeRev x) = !dominoDartParity x) d
  two_le_edgeCount := by rw [counts_dominoMap.2.1]; decide
  isSimpleFaceBoundary := by
    intro (d₁ : Fin 14) (d₂ : Fin 14) hf hv
    exact (by decide : ∀ x₁ x₂ : Fin 14,
      dominoFaceIdx x₁ = dominoFaceIdx x₂ → dominoVertIdx x₁ = dominoVertIdx x₂ → x₁ = x₂)
      d₁ d₂ (congrArg dominoFaceEquiv hf) (congrArg dominoVertexEquiv hv)

private def dominoPVertexEquiv : dominoPlaneGraph.map.Vertex ≃ Fin 6 := dominoVertexEquiv
private def dominoPEdgeEquiv : dominoPlaneGraph.map.Edge ≃ Fin 7 := dominoEdgeEquiv
private def dominoPFaceEquiv : dominoPlaneGraph.map.Face ≃ Fin 3 := dominoFaceEquiv
private theorem isPerfectMatching_dominoPlaneGraph_iff (M : Finset dominoPlaneGraph.map.Edge) :
    dominoPlaneGraph.IsPerfectMatching M ↔ ∀ i : Fin 6, (Finset.univ.filter fun d : Fin 14 ↦
      dominoVertIdx d = i ∧ dominoEdgeIdx d ∈ M.map dominoPEdgeEquiv.toEmbedding).card = 1 := by
  rw [dominoPlaneGraph.isPerfectMatching_iff_card_darts]
  have hed (d : Fin 14) : dominoEdgeIdx d = dominoPEdgeEquiv (dominoPlaneGraph.map.edgeOf d) := rfl
  have hcard (v : dominoPlaneGraph.map.Vertex) :
      (Finset.univ.filter fun d : dominoPlaneGraph.map.D ↦
          dominoPlaneGraph.map.vertexOf d = v ∧ dominoPlaneGraph.map.edgeOf d ∈ M).card =
        (Finset.univ.filter fun d : Fin 14 ↦ dominoVertIdx d = dominoPVertexEquiv v ∧
          dominoEdgeIdx d ∈ M.map dominoPEdgeEquiv.toEmbedding).card :=
    Finset.card_bij (fun (d : Fin 14) _ ↦ d)
      (fun (d : Fin 14) hd ↦ let ⟨_, hv, he⟩ := Finset.mem_filter.mp hd
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg dominoPVertexEquiv hv,
          Finset.mem_map.mpr ⟨dominoPlaneGraph.map.edgeOf d, he, rfl⟩⟩)
      (fun _ _ _ _ h ↦ h) fun d hd ↦ by
        obtain ⟨_, hv, he⟩ := Finset.mem_filter.mp hd
        rw [hed d, Finset.mem_map_equiv, Equiv.symm_apply_apply] at he
        exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, dominoPVertexEquiv.injective hv, he⟩,
          rfl⟩
  refine ⟨fun h i ↦ ?_, fun h v ↦ (hcard v).trans (h (dominoPVertexEquiv v))⟩
  have hi := (hcard (dominoPVertexEquiv.symm i)).symm.trans (h (dominoPVertexEquiv.symm i))
  rwa [dominoPVertexEquiv.apply_symm_apply] at hi

/-- `dominoPlaneGraph` has `3` distinct perfect matchings. -/
theorem card_perfectMatchings_dominoPlaneGraph :
    (Finset.univ.filter dominoPlaneGraph.IsPerfectMatching).card = 3 := by
  let P (S : Finset (Fin 7)) : Prop := ∀ i : Fin 6,
    (Finset.univ.filter fun d : Fin 14 ↦ dominoVertIdx d = i ∧ dominoEdgeIdx d ∈ S).card = 1
  have hinv_map (S : Finset (Fin 7)) :
      (S.map dominoPEdgeEquiv.symm.toEmbedding).map dominoPEdgeEquiv.toEmbedding = S := by
    ext x; simp [Finset.mem_map_equiv]
  rw [Finset.card_bij (s := Finset.univ.filter dominoPlaneGraph.IsPerfectMatching)
    (t := Finset.univ.filter P) (fun M _ ↦ M.map dominoPEdgeEquiv.toEmbedding)
    (fun M hM ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isPerfectMatching_dominoPlaneGraph_iff M).mp (Finset.mem_filter.mp hM).2⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective dominoPEdgeEquiv.toEmbedding h)
    (fun S hS ↦ ⟨S.map dominoPEdgeEquiv.symm.toEmbedding, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (isPerfectMatching_dominoPlaneGraph_iff _).mpr
        (by rw [hinv_map]; exact (Finset.mem_filter.mp hS).2)⟩, hinv_map S⟩)]
  decide

/-- `dominoPlaneGraph` is perfectly matchable. -/
theorem hasPerfectMatching_dominoPlaneGraph : dominoPlaneGraph.HasPerfectMatching := by
  obtain ⟨M, hM⟩ := Finset.card_pos.mp (by rw [card_perfectMatchings_dominoPlaneGraph]; omega :
    0 < (Finset.univ.filter dominoPlaneGraph.IsPerfectMatching).card)
  exact ⟨M, (Finset.mem_filter.mp hM).2⟩

private theorem innerFaces_dominoPlaneGraph : dominoPlaneGraph.innerFaces =
    {dominoPlaneGraph.map.faceOf (1 : Fin 14), dominoPlaneGraph.map.faceOf (6 : Fin 14)} := by
  ext F; rw [dominoPlaneGraph.mem_innerFaces, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hne ↦ ?_, fun h hEq ↦ ?_⟩
  · have hi : dominoPFaceEquiv F ≠ 0 :=
      fun h ↦ hne (dominoPFaceEquiv.injective (h.trans (rfl : dominoPFaceEquiv _ = 0).symm))
    rcases (by generalize dominoPFaceEquiv F = idx at hi ⊢; revert idx hi; decide :
        dominoPFaceEquiv F = 1 ∨ dominoPFaceEquiv F = 2) with h | h
    · exact Or.inl (dominoPFaceEquiv.injective (h.trans (rfl : dominoPFaceEquiv _ = 1).symm))
    · exact Or.inr (dominoPFaceEquiv.injective (h.trans (rfl : dominoPFaceEquiv _ = 2).symm))
  · rcases h with rfl | rfl <;> exact absurd (congrArg dominoPFaceEquiv hEq) (by decide)
private theorem innerFaces_ne_and_card_dominoPlaneGraph :
    dominoPlaneGraph.map.faceOf (1 : Fin 14) ≠ dominoPlaneGraph.map.faceOf (6 : Fin 14) ∧
      dominoPlaneGraph.innerFaces.card = 2 := by
  have hf_ne : dominoPlaneGraph.map.faceOf (1 : Fin 14) ≠
      dominoPlaneGraph.map.faceOf (6 : Fin 14) :=
    fun h ↦ absurd (congrArg dominoPFaceEquiv h) (by decide)
  exact ⟨hf_ne, by rw [innerFaces_dominoPlaneGraph]; exact Finset.card_pair hf_ne⟩
private def dominoVerticalMatching : Finset dominoPlaneGraph.map.Edge :=
  ({0, 3, 5} : Finset (Fin 7)).map dominoPEdgeEquiv.symm.toEmbedding
private theorem isPerfectMatching_dominoVerticalMatching :
    dominoPlaneGraph.IsPerfectMatching dominoVerticalMatching := by
  rw [isPerfectMatching_dominoPlaneGraph_iff,
    show dominoVerticalMatching.map dominoPEdgeEquiv.toEmbedding = {0, 3, 5} by
      ext x; simp [dominoVerticalMatching]]
  decide
private theorem alternating_innerFaces_dominoVerticalMatching :
    dominoPlaneGraph.IsAlternatingFace dominoVerticalMatching
        (dominoPlaneGraph.map.faceOf (1 : Fin 14)) ∧
      dominoPlaneGraph.IsAlternatingFace dominoVerticalMatching
        (dominoPlaneGraph.map.faceOf (6 : Fin 14)) := by
  have hmem (d : Fin 14) : dominoPlaneGraph.map.edgeOf d ∈ dominoVerticalMatching ↔
      dominoEdgeIdx d ∈ ({0, 3, 5} : Finset (Fin 7)) := Finset.mem_map_equiv
  exact ⟨fun (d : Fin 14) hd ↦ ((hmem (dominoMap.facePerm d)).trans ((by decide : ∀ x : Fin 14,
      dominoFaceIdx x = 1 → (dominoEdgeIdx (dominoMap.facePerm x) ∈ ({0, 3, 5} : Finset (Fin 7)) ↔
        dominoEdgeIdx x ∉ ({0, 3, 5} : Finset (Fin 7)))) d (congrArg dominoPFaceEquiv hd))).trans
      (not_congr (hmem d)).symm,
    fun (d : Fin 14) hd ↦ ((hmem (dominoMap.facePerm d)).trans ((by decide : ∀ x : Fin 14,
      dominoFaceIdx x = 2 → (dominoEdgeIdx (dominoMap.facePerm x) ∈ ({0, 3, 5} : Finset (Fin 7)) ↔
        dominoEdgeIdx x ∉ ({0, 3, 5} : Finset (Fin 7)))) d (congrArg dominoPFaceEquiv hd))).trans
      (not_congr (hmem d)).symm⟩

/-- The **Fries number** of `dominoPlaneGraph` equals `2`: both inner `4`-faces are simultaneously
alternating under the vertical `3`-edge perfect matching. -/
theorem friesNumber_dominoPlaneGraph : dominoPlaneGraph.friesNumber = 2 := by
  obtain ⟨_, hcard_in⟩ := innerFaces_ne_and_card_dominoPlaneGraph
  have ⟨ha1, ha6⟩ := alternating_innerFaces_dominoVerticalMatching
  have hfries : dominoPlaneGraph.IsFriesSet dominoPlaneGraph.innerFaces :=
    ⟨dominoVerticalMatching, isPerfectMatching_dominoVerticalMatching, fun F hF ↦ by
      rw [innerFaces_dominoPlaneGraph, Finset.mem_insert, Finset.mem_singleton] at hF
      exact hF.elim (fun h ↦ h ▸ ha1) (fun h ↦ h ▸ ha6)⟩
  rw [PlaneBipartiteGraph.friesNumber, PlaneBipartiteGraph.friesNumberWithin]
  exact le_antisymm
    (Finset.sup_le fun S hS ↦ (Finset.card_le_card (Finset.mem_filter.mp hS).2.1).trans hcard_in.le)
    (hcard_in ▸ Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, hfries⟩))

/-- The **Clar number** of `dominoPlaneGraph` equals `1`, strictly separating `clarNumber` from
`friesNumber = 2`. -/
theorem clarNumber_dominoPlaneGraph : dominoPlaneGraph.clarNumber = 1 := by
  obtain ⟨hf_ne, hcard_in⟩ := innerFaces_ne_and_card_dominoPlaneGraph
  let s1 : Finset dominoPlaneGraph.map.Face := {dominoPlaneGraph.map.faceOf (1 : Fin 14)}
  have hclar1 : dominoPlaneGraph.IsClarSet s1 :=
    ⟨fun _ hx _ hy hne ↦ absurd ((Finset.mem_singleton.mp hx).trans
        (Finset.mem_singleton.mp hy).symm) hne,
      dominoVerticalMatching, isPerfectMatching_dominoVerticalMatching,
      fun F hF ↦ Finset.mem_singleton.mp hF ▸ alternating_innerFaces_dominoVerticalMatching.1⟩
  rw [PlaneBipartiteGraph.clarNumber, PlaneBipartiteGraph.clarNumberWithin]
  refine le_antisymm (Finset.sup_le fun S hS ↦ ?_) ?_
  · obtain ⟨_, hS_sub, hS_disj, _⟩ := Finset.mem_filter.mp hS
    by_contra hgt
    have hS_eq : S = dominoPlaneGraph.innerFaces := Finset.eq_of_subset_of_card_le hS_sub
      (by rw [le_antisymm ((Finset.card_le_card hS_sub).trans hcard_in.le) (by omega), hcard_in])
    rw [hS_eq, innerFaces_dominoPlaneGraph] at hS_disj
    exact Finset.disjoint_left.mp (hS_disj (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hf_ne)
      (dominoPlaneGraph.mem_faceVertices.mpr ⟨(4 : Fin 14), dominoPFaceEquiv.injective rfl, rfl⟩)
      (dominoPlaneGraph.mem_faceVertices.mpr ⟨(6 : Fin 14), dominoPFaceEquiv.injective rfl,
        dominoPVertexEquiv.injective rfl⟩)
  · have hs1 : s1.card = 1 := rfl; rw [← hs1]
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun F hF ↦ innerFaces_dominoPlaneGraph ▸
        Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hF)), hclar1⟩)

end DominoBenchmark

end Papers.arxiv_2307_03285
