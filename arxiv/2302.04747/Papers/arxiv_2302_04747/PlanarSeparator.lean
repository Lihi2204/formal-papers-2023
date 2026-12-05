module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04747.PlanarTriangulation

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Thorup's Three-Path Planar Separator Theorem (Theorem 3)

This module proves Theorem 3 (`\label{thm: separator}`, Lemma 2.3 of Thorup 2004 / implicit in
Lipton--Tarjan 1979) unconditionally under standard Lean axioms for any finite connected planar
multigraph `G : Cslib.Complexity.Graph`, spanning tree `T` rooted at `r`, and non-negative vertex
weights `w`: there exist three vertices `v₁, v₂, v₃ ∈ G.vertices` such that every connected
component of `G \ (P₁ ∪ P₂ ∪ P₃)` has total vertex weight at most half the total weight of `G`,
where `P_i` is the unique path in `T` between `r` and `v_i`.

The proof triangulates a genus-zero rotation system via `exists_triangulated_rotation`, exploits
the spanning tree / dual cotree cut-cycle duality from `RotationSystem.CycleSpace` and
`RotationSystem.Lifting`, and locates a centroid triangular face `f*` whose three incident vertices
yield the desired three root-to-vertex separator paths.

## Main definitions

* `Papers.arxiv_2302_04747.IsHalfWeightSeparator`: every weakly connected component of `G \ S`
  has total vertex weight at most half the total vertex weight of `G`.

## Main results

* `Papers.arxiv_2302_04747.thorup_planar_separator`: Theorem 3.
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
open Equiv

/-! ### Dual Walks and Face Parity -/

private theorem bool_xor_eq_false_iff {a b : Bool} : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

/-- Dual adjacency between two faces across an edge in `S`. -/
private def DualAdj {G : Graph} (r : RotationSystem G) (S : Finset (Fin G.edges.length))
    (f₁ f₂ : r.Face) : Prop :=
  ∃ e ∈ S,
    ((Quotient.mk _ (e, false) : r.Face) = f₁ ∧ (Quotient.mk _ (e, true) : r.Face) = f₂) ∨
    ((Quotient.mk _ (e, true) : r.Face) = f₁ ∧ (Quotient.mk _ (e, false) : r.Face) = f₂)

/-- Dual reachability between faces using only edges in `S`. -/
private def DualReachable {G : Graph} (r : RotationSystem G) (S : Finset (Fin G.edges.length))
    (f₁ f₂ : r.Face) : Prop :=
  Relation.ReflTransGen (DualAdj r S) f₁ f₂

private theorem DualAdj.symm {G : Graph} {r : RotationSystem G}
    {S : Finset (Fin G.edges.length)} {f₁ f₂ : r.Face} (h : DualAdj r S f₁ f₂) :
    DualAdj r S f₂ f₁ := by
  rcases h with ⟨e, he, h1 | h2⟩
  · exact ⟨e, he, Or.inr ⟨h1.2, h1.1⟩⟩
  · exact ⟨e, he, Or.inl ⟨h2.2, h2.1⟩⟩

private theorem DualReachable.symm {G : Graph} {r : RotationSystem G}
    {S : Finset (Fin G.edges.length)} {f₁ f₂ : r.Face} (h : DualReachable r S f₁ f₂) :
    DualReachable r S f₂ f₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

/-- Face parity of a single edge indicator `singleEdge G e`. -/
private theorem faceParity_singleEdge {G : Graph} (r : RotationSystem G) [DecidableEq r.Face]
    (e : Fin G.edges.length) (f : r.Face) :
    r.faceParity (singleEdge G e) f =
      (decide ((Quotient.mk _ (e, false) : r.Face) = f) ^^
        decide ((Quotient.mk _ (e, true) : r.Face) = f)) := by
  simp only [RotationSystem.faceParity, parityOn_eq_sum, Finset.sum_filter, singleEdge_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single e]
  · rw [Fintype.sum_bool]
    simp only [decide_true]
    change ((if (Quotient.mk _ (e, true) : r.Face) = f then true else false) ^^
        (if (Quotient.mk _ (e, false) : r.Face) = f then true else false)) = _
    by_cases h1 : (Quotient.mk _ (e, false) : r.Face) = f <;>
      by_cases h2 : (Quotient.mk _ (e, true) : r.Face) = f <;> simp [h1, h2]
  · intro i _ hne
    rw [Fintype.sum_bool]
    simp only [hne, decide_false]
    change ((if (Quotient.mk _ (i, true) : r.Face) = f then false else false) ^^
        (if (Quotient.mk _ (i, false) : r.Face) = f then false else false)) = false
    split_ifs <;> rfl
  · intro h; exact (h (Finset.mem_univ e)).elim

/-- Dual walk (list of darts stepping from `mk d` to `mk d.reverse`). -/
private def IsDualWalk {G : Graph} (r : RotationSystem G) (S : Finset (Fin G.edges.length)) :
    r.Face → r.Face → List (Dart G) → Prop
  | f₁, f₂, [] => f₁ = f₂
  | f₁, f₂, d :: ds =>
      d.1 ∈ S ∧ (Quotient.mk _ d : r.Face) = f₁ ∧
        IsDualWalk r S (Quotient.mk _ d.reverse) f₂ ds

private def dualWalkFaces {G : Graph} (r : RotationSystem G) :
    r.Face → List (Dart G) → List r.Face
  | f, [] => [f]
  | f, d :: ds => f :: dualWalkFaces r (Quotient.mk _ d.reverse) ds

private theorem IsDualWalk.mem_edges {G : Graph} {r : RotationSystem G}
    {S : Finset (Fin G.edges.length)} {f₁ f₂ : r.Face} {p : List (Dart G)}
    (hp : IsDualWalk r S f₁ f₂ p) {d : Dart G} (hd : d ∈ p) : d.1 ∈ S := by
  induction p generalizing f₁ with
  | nil => cases hd
  | cons x xs ih =>
    rcases hp with ⟨hx, -, hxrest⟩
    rcases List.mem_cons.mp hd with rfl | hd'
    · exact hx
    · exact ih hxrest hd'

private theorem IsDualWalk.append {G : Graph} {r : RotationSystem G}
    {S : Finset (Fin G.edges.length)} {f₁ f₂ f₃ : r.Face} {p q : List (Dart G)}
    (hp : IsDualWalk r S f₁ f₂ p) (hq : IsDualWalk r S f₂ f₃ q) :
    IsDualWalk r S f₁ f₃ (p ++ q) := by
  induction p generalizing f₁ with
  | nil => subst hp; exact hq
  | cons d ds ih =>
    rcases hp with ⟨hd, hsrc, hrest⟩
    exact ⟨hd, hsrc, ih hrest⟩

private theorem dualReachable_iff_exists_isDualWalk {G : Graph} {r : RotationSystem G}
    {S : Finset (Fin G.edges.length)} {f₁ f₂ : r.Face} :
    DualReachable r S f₁ f₂ ↔ ∃ p : List (Dart G), IsDualWalk r S f₁ f₂ p := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | @tail g h' _ hgh ih =>
      obtain ⟨p, hp⟩ := ih
      rcases hgh with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨p ++ [(e, false)], hp.append ⟨he, h1, h2⟩⟩
      · exact ⟨p ++ [(e, true)], hp.append ⟨he, h1, h2⟩⟩
  · rintro ⟨p, hp⟩
    induction p generalizing f₁ with
    | nil => subst hp; exact Relation.ReflTransGen.refl
    | cons d ds ih =>
      rcases hp with ⟨hd, hsrc, hrest⟩
      have hadj : DualAdj r S f₁ (Quotient.mk _ d.reverse) := by
        rcases d with ⟨e, b⟩
        cases b
        · exact ⟨e, hd, Or.inl ⟨hsrc, rfl⟩⟩
        · exact ⟨e, hd, Or.inr ⟨hsrc, rfl⟩⟩
      exact Relation.ReflTransGen.head hadj (ih hrest)

/-- Loop erasure for dual walks preserving visited face subset. -/
private theorem exists_simple_isDualWalk_sub {G : Graph} {r : RotationSystem G}
    {S : Finset (Fin G.edges.length)} {f₁ f₂ : r.Face} {p : List (Dart G)}
    (hp : IsDualWalk r S f₁ f₂ p) :
    ∃ q : List (Dart G), IsDualWalk r S f₁ f₂ q ∧ (dualWalkFaces r f₁ q).Nodup ∧
      ∀ f ∈ dualWalkFaces r f₁ q, f ∈ dualWalkFaces r f₁ p := by
  classical
  induction hlen : p.length using Nat.strong_induction_on generalizing f₁ p with
  | ind n ih =>
    cases p with
    | nil => subst hp; exact ⟨[], rfl, List.nodup_singleton f₁, fun _ h => h⟩
    | cons d ds =>
      rcases hp with ⟨hd, hsrc, hrest⟩
      by_cases hmem : f₁ ∈ dualWalkFaces r (Quotient.mk _ d.reverse) ds
      · have hsplit : ∀ {a b : r.Face} {l : List (Dart G)}, IsDualWalk r S a b l →
            f₁ ∈ dualWalkFaces r a l →
            ∃ q₂ : List (Dart G), q₂.length ≤ l.length ∧ IsDualWalk r S f₁ b q₂ ∧
              ∀ f ∈ dualWalkFaces r f₁ q₂, f ∈ dualWalkFaces r a l := by
          intro a b l hl hm
          induction l generalizing a with
          | nil =>
            simp only [dualWalkFaces, List.mem_singleton] at hm
            subst hm
            exact ⟨[], le_rfl, hl, fun _ h => h⟩
          | cons x xs ihx =>
            rcases hl with ⟨hx, hxsrc, hxrest⟩
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact ⟨x :: xs, le_rfl, ⟨hx, hxsrc, hxrest⟩, fun _ h => h⟩
            · obtain ⟨q₂, hlen₂, hq₂, hsub₂⟩ := ihx hxrest hm'
              exact ⟨q₂, by simp only [List.length_cons]; omega, hq₂,
                fun f hf => List.mem_cons_of_mem a (hsub₂ f hf)⟩
        obtain ⟨q₂, hlen₂, hq₂, hsub₂⟩ := hsplit hrest hmem
        have hlt : q₂.length < n := by simp only [List.length_cons] at hlen; omega
        obtain ⟨q, hqw, hqnd, hqsub⟩ := ih q₂.length hlt hq₂ rfl
        exact ⟨q, hqw, hqnd, fun f hf => List.mem_cons_of_mem f₁ (hsub₂ f (hqsub f hf))⟩
      · have hlt : ds.length < n := by simp only [List.length_cons] at hlen; omega
        obtain ⟨q, hqw, hqnd, hqsub⟩ := ih ds.length hlt hrest rfl
        have hf₁_not : f₁ ∉ dualWalkFaces r (Quotient.mk _ d.reverse) q :=
          fun h => hmem (hqsub f₁ h)
        refine ⟨d :: q, ⟨hd, hsrc, hqw⟩, List.nodup_cons.mpr ⟨hf₁_not, hqnd⟩, fun f hf => ?_⟩
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem f₁ (hqsub f hf')

/-- Every edge appears at most once in a simple dual walk. -/
private theorem isDualWalk_nodup_edges {G : Graph} {r : RotationSystem G}
    {S : Finset (Fin G.edges.length)} {f₁ f₂ : r.Face} {p : List (Dart G)}
    (hp : IsDualWalk r S f₁ f₂ p) (hnd : (dualWalkFaces r f₁ p).Nodup) :
    (p.map Prod.fst).Nodup := by
  induction p generalizing f₁ with
  | nil => exact List.nodup_nil
  | cons d ds ih =>
    rcases hp with ⟨-, hsrc, hrest⟩
    rw [dualWalkFaces, List.nodup_cons] at hnd
    refine List.nodup_cons.mpr ⟨?_, ih hrest hnd.2⟩
    intro hmem
    obtain ⟨d', hd'm, hd'eq⟩ := List.mem_map.mp hmem
    have hfaces : (Quotient.mk _ (d' : Dart G) : r.Face) ∈
          dualWalkFaces r (Quotient.mk _ d.reverse) ds ∧
        (Quotient.mk _ (Dart.reverse (G := G) d') : r.Face) ∈
          dualWalkFaces r (Quotient.mk _ d.reverse) ds := by
      have hgen : ∀ (a : r.Face) (l : List (Dart G)), IsDualWalk r S a f₂ l → d' ∈ l →
          (Quotient.mk _ (d' : Dart G) : r.Face) ∈ dualWalkFaces r a l ∧
            (Quotient.mk _ (Dart.reverse (G := G) d') : r.Face) ∈ dualWalkFaces r a l := by
        intro a l hl hm
        induction l generalizing a with
        | nil => cases hm
        | cons x xs ihx =>
          rcases hl with ⟨-, hxsrc, hxrest⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · refine ⟨hxsrc ▸ List.mem_cons_self, List.mem_cons_of_mem a ?_⟩
            cases xs <;> simp [dualWalkFaces]
          · obtain ⟨h1, h2⟩ := ihx _ hxrest hm'
            exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩
      exact hgen _ ds hrest hd'm
    have heq_f : (Quotient.mk _ (d' : Dart G) : r.Face) = f₁ ∨
        (Quotient.mk _ (Dart.reverse (G := G) d') : r.Face) = f₁ := by
      rcases d with ⟨e, b⟩
      rcases d' with ⟨e', b'⟩
      dsimp only at hd'eq
      subst hd'eq
      cases b <;> cases b'
      · exact Or.inl hsrc
      · exact Or.inr (by simpa [Dart.reverse] using hsrc)
      · exact Or.inr (by simpa [Dart.reverse] using hsrc)
      · exact Or.inl hsrc
    rcases heq_f with h1 | h2
    · exact hnd.1 (h1 ▸ hfaces.1)
    · exact hnd.1 (h2 ▸ hfaces.2)

/-- Face parity of a simple dual walk from `f₁` to `f₂`. -/
private theorem faceParity_pathEdgeInd_dual {G : Graph} {r : RotationSystem G} [DecidableEq r.Face]
    {S : Finset (Fin G.edges.length)} {f₁ f₂ : r.Face} {p : List (Dart G)}
    (hp : IsDualWalk r S f₁ f₂ p) (hnd : (dualWalkFaces r f₁ p).Nodup) (f : r.Face) :
    r.faceParity (pathEdgeInd p) f = (decide (f₁ = f) ^^ decide (f₂ = f)) := by
  have hnde := isDualWalk_nodup_edges hp hnd
  induction p generalizing f₁ with
  | nil =>
    subst hp
    rw [pathEdgeInd_nil]
    have hfp : r.faceParity (fun _ => false) f = false := by
      simp only [RotationSystem.faceParity, parityOn_eq_sum]
      exact Finset.sum_eq_zero fun _ _ => rfl
    rw [hfp, Bool.xor_self]
  | cons d ds ih =>
    rcases hp with ⟨-, hsrc, hrest⟩
    rw [List.map_cons, List.nodup_cons] at hnde
    rw [dualWalkFaces, List.nodup_cons] at hnd
    have hadd : pathEdgeInd (d :: ds) = singleEdge G d.1 + pathEdgeInd ds := by
      funext i
      rw [Pi.add_apply, pathEdgeInd_apply, singleEdge_apply, pathEdgeInd_apply]
      change decide (i ∈ d.1 :: ds.map Prod.fst) =
        (decide (i = d.1) ^^ decide (i ∈ ds.map Prod.fst))
      by_cases hi : i = d.1
      · subst hi; simp [hnde.1]
      · simp [hi]
    rw [hadd, r.faceParity_add, faceParity_singleEdge, ih hrest hnd.2 hnde.2]
    have hpair : (decide ((Quotient.mk _ (d.1, false) : r.Face) = f) ^^
        decide ((Quotient.mk _ (d.1, true) : r.Face) = f)) =
        (decide (f₁ = f) ^^ decide ((Quotient.mk _ d.reverse : r.Face) = f)) := by
      rcases d with ⟨e, b⟩
      cases b
      · rw [hsrc]; rfl
      · rw [hsrc, Bool.xor_comm]; rfl
    rw [hpair, Bool.xor_assoc, ← Bool.xor_assoc (decide ((Quotient.mk _ d.reverse : r.Face) = f)),
      Bool.xor_self, Bool.false_xor]

/-- Around any vertex, stepping backwards in the rotation matches the reverse dart's face:
`mk (r.rotate.symm d) = mk d.reverse`. -/
private theorem face_rotate_symm_eq_reverse {G : Graph} (r : RotationSystem G) (d : Dart G) :
    (Quotient.mk _ (r.rotate.symm d) : r.Face) = Quotient.mk _ d.reverse := by
  have h := r.face_eq_next d.reverse
  simpa [RotationSystem.faceNext, Dart.reversal, Dart.reverse_reverse] using h

/-! ### Factored Dual Cotree and Centroid Face Lemmas -/

/-- The dual cotree `univ \ T.edges` of a spanning tree is connected on `r.Face`. -/
private theorem cotree_connected {G : Graph} (hG : ValidGraph G) (r : RotationSystem G)
    {root : ℕ} (T : SpanningTree G root) :
    ∀ f₁ f₂ : r.Face, DualReachable r (Finset.univ \ T.edges) f₁ f₂ := by
  classical
  let Tstar : Finset (Fin G.edges.length) := Finset.univ \ T.edges
  intro f₁ f₂
  let q : r.Face → Bool := fun f => decide (DualReachable r Tstar f₁ f)
  have hsupp : ∀ e, r.faceBoundary q e = true → e ∈ T.edges := by
    intro e he
    by_contra hnot
    have heS : e ∈ Tstar := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, hnot⟩
    have hadj : DualAdj r Tstar (Quotient.mk _ (e, false)) (Quotient.mk _ (e, true)) :=
      ⟨e, heS, Or.inl ⟨rfl, rfl⟩⟩
    have hiff : DualReachable r Tstar f₁ (Quotient.mk _ (e, false)) ↔
        DualReachable r Tstar f₁ (Quotient.mk _ (e, true)) :=
      ⟨fun h => Relation.ReflTransGen.tail h hadj,
        fun h => Relation.ReflTransGen.tail h hadj.symm⟩
    have hfb : r.faceBoundary q e = false := by
      simp [RotationSystem.faceBoundary, q, hiff]
    rw [hfb] at he
    exact Bool.false_ne_true he
  have hzero := T.acyclic (r.faceBoundary q) hsupp (r.vertexEven_faceBoundary q)
  have hrev_q : ∀ d : Dart G, q (Quotient.mk _ d) = q (Quotient.mk _ d.reverse) := by
    intro d
    have hbd := congrFun hzero d.1
    rw [r.faceBoundary_dart q d] at hbd
    exact bool_xor_eq_false_iff.mp hbd
  have hrot_q : ∀ d : Dart G, q (Quotient.mk _ (r.rotate.symm d)) = q (Quotient.mk _ d) := by
    intro d
    rw [face_rotate_symm_eq_reverse, ← hrev_q d]
  have hvert_q : ∀ d₁ d₂ : Dart G, d₁.vertex = d₂.vertex →
      q (Quotient.mk _ d₁) = q (Quotient.mk _ d₂) := by
    intro d₁ d₂ hv
    have hsc : Equiv.Perm.SameCycle (r.rotate⁻¹) d₁ d₂ := by
      rw [Equiv.Perm.sameCycle_inv]
      exact (r.sameCycle_iff d₁ d₂).mpr hv
    obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq
    clear hv hsc
    rw [← Equiv.Perm.iterate_eq_pow]
    induction k with
    | zero => rfl
    | succ k ihk =>
      rw [Function.iterate_succ_apply']
      exact ihk.trans (hrot_q _).symm
  have hall_q : ∀ d₁ d₂ : Dart G, q (Quotient.mk _ d₁) = q (Quotient.mk _ d₂) := by
    intro d₁ d₂
    have hv1 : d₁.vertex ∈ G.vertices := RotationSystem.vertex_mem hG.incidence_sub d₁
    have hv2 : d₂.vertex ∈ G.vertices := RotationSystem.vertex_mem hG.incidence_sub d₂
    have hwr : WeaklyReachable G T.edges d₁.vertex d₂.vertex :=
      (T.connected _ hv1).symm.trans (T.connected _ hv2)
    obtain ⟨p, hp⟩ := weaklyReachable_iff_exists_isUWalk.mp hwr
    clear hv1 hv2 hwr
    induction p generalizing d₁ with
    | nil =>
      rw [isUWalk_nil] at hp
      exact hvert_q d₁ d₂ hp
    | cons a as iha =>
      rw [isUWalk_cons] at hp
      rcases hp with ⟨-, hasrc, harest⟩
      exact (hvert_q d₁ a hasrc.symm).trans ((hrev_q a).trans (iha a.reverse harest))
  induction f₁ using Quotient.inductionOn with
  | h d₁ =>
    induction f₂ using Quotient.inductionOn with
    | h d₂ =>
      have hq2 : q (Quotient.mk _ d₂) = true := by
        rw [← hall_q d₁ d₂]
        exact decide_eq_true Relation.ReflTransGen.refl
      exact of_decide_eq_true hq2

/-- In genus zero, the dual cotree `univ \ T.edges` is acyclic. -/
private theorem cotree_acyclic {G : Graph} (hG : ValidGraph G) (r : RotationSystem G)
    (hr : r.NumericalGenusZero) {root : ℕ} (T : SpanningTree G root) :
    ∀ x : Fin G.edges.length → Bool,
      (∀ e, x e = true → e ∈ Finset.univ \ T.edges) → r.FaceEven x → x = fun _ => false := by
  intro x hsupp hfeven
  obtain ⟨spin, hspin⟩ := (r.faceEven_iff_exists_vertexSpins hG.incidence_sub hr x).mp hfeven
  have hconst : ∀ v ∈ G.vertices, spin v = spin root := by
    intro v hv
    have hwr := T.connected v hv
    clear hv
    rw [weaklyReachable_iff] at hwr
    symm
    induction hwr with
    | refl => rfl
    | @tail y z _ hyz ih =>
      rw [weakAdj_iff] at hyz
      rcases hyz with ⟨e, heT, hdir⟩
      have hxe : x e = false := by
        cases h : x e
        · rfl
        · exact ((Finset.mem_sdiff.mp (hsupp e h)).2 heT).elim
      have hge : G.edgeGradient spin e = false := by rw [hspin, hxe]
      have hve := Dart.edge_eq_vertices (G := G) e
      have heq_spin : spin (G.edges[e]).1 = spin (G.edges[e]).2 := by
        have h1 : Dart.vertex (G := G) (e, false) = (G.edges[e]).1 := (congrArg Prod.fst hve).symm
        have h2 : Dart.vertex (G := G) (e, true) = (G.edges[e]).2 := (congrArg Prod.snd hve).symm
        simp only [Graph.edgeGradient, h1, h2] at hge
        exact bool_xor_eq_false_iff.mp hge
      rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ih.trans (h1 ▸ h2 ▸ heq_spin)
      · exact ih.trans (h1 ▸ h2 ▸ heq_spin.symm)
  funext e
  rw [← hspin]
  have hve := Dart.edge_eq_vertices (G := G) e
  have h1 : Dart.vertex (G := G) (e, false) = (G.edges[e]).1 := (congrArg Prod.fst hve).symm
  have h2 : Dart.vertex (G := G) (e, true) = (G.edges[e]).2 := (congrArg Prod.snd hve).symm
  simp only [Graph.edgeGradient, h1, h2,
    hconst _ (hG.endpoints_mem e).1, hconst _ (hG.endpoints_mem e).2, Bool.xor_self]

/-- Every edge `e₀` of the dual cotree is a dual bridge. -/
private theorem cotree_bridge {G : Graph} (hG : ValidGraph G) (r : RotationSystem G)
    (hr : r.NumericalGenusZero) {root : ℕ} (T : SpanningTree G root)
    {e₀ : Fin G.edges.length} (he₀ : e₀ ∈ Finset.univ \ T.edges) :
    ¬ DualReachable r ((Finset.univ \ T.edges).erase e₀)
        (Quotient.mk _ (e₀, false)) (Quotient.mk _ (e₀, true)) := by
  classical
  let Tstar : Finset (Fin G.edges.length) := Finset.univ \ T.edges
  intro hreach
  obtain ⟨p, hp⟩ := dualReachable_iff_exists_isDualWalk.mp hreach
  obtain ⟨q, hqw, hqnd, -⟩ := exists_simple_isDualWalk_sub hp
  have he₀_not_q : e₀ ∉ q.map Prod.fst := by
    intro hm
    obtain ⟨d, hdq, hde⟩ := List.mem_map.mp hm
    exact (Finset.mem_erase.mp (hqw.mem_edges hdq)).1 hde
  let z : Fin G.edges.length → Bool := singleEdge G e₀ + pathEdgeInd q
  have hz_supp : ∀ e, z e = true → e ∈ Tstar := by
    intro e he
    dsimp only [z] at he
    rw [Pi.add_apply, singleEdge_apply, pathEdgeInd_apply] at he
    change (decide (e = e₀) ^^ decide (e ∈ q.map Prod.fst)) = true at he
    by_cases hee₀ : e = e₀
    · exact hee₀ ▸ he₀
    · simp only [hee₀, decide_false, Bool.false_xor, decide_eq_true_eq] at he
      obtain ⟨d, hdq, rfl⟩ := List.mem_map.mp he
      exact Finset.mem_of_mem_erase (hqw.mem_edges hdq)
  have hz_even : r.FaceEven z := fun f => by
    rw [r.faceParity_add, faceParity_singleEdge, faceParity_pathEdgeInd_dual hqw hqnd,
      Bool.xor_self]
  have hz0 := cotree_acyclic hG r hr T z hz_supp hz_even
  have he₀_val := congrFun hz0 e₀
  dsimp only [z] at he₀_val
  rw [Pi.add_apply, singleEdge_apply, pathEdgeInd_apply] at he₀_val
  change (decide (e₀ = e₀) ^^ decide (e₀ ∈ q.map Prod.fst)) = false at he₀_val
  simp only [decide_true, he₀_not_q, decide_false, Bool.xor_false] at he₀_val
  exact absurd he₀_val (by decide)

/-- The dual component of `(e₀, b)` after deleting `e₀` from the cotree `univ \ T.edges`. -/
private def cotreeComp {G : Graph} (r : RotationSystem G) {root : ℕ} (T : SpanningTree G root)
    (e₀ : Fin G.edges.length) (b : Bool) : Set r.Face :=
  {f | DualReachable r ((Finset.univ \ T.edges).erase e₀) (Quotient.mk _ (e₀, b)) f}

/-- Vertices whose every incident dart lies in the face set `A`. -/
private noncomputable def faceStrictInt {G : Graph} (r : RotationSystem G) (A : Set r.Face) :
    Finset ℕ := by
  classical
  exact (vertexFinset G).filter fun v => ∀ d : Dart G, d.vertex = v → (Quotient.mk _ d : r.Face) ∈ A

/-- The dual cut of `cotreeComp r T e₀ b` equals the fundamental cycle of `e₀` in `T`, so every
cut edge has both endpoints on `treePathVerts T (G.edges[e₀]).1 (G.edges[e₀]).2`. -/
private theorem cut_eq_fundamentalCycle {G : Graph} (hG : ValidGraph G) (r : RotationSystem G)
    (hr : r.NumericalGenusZero) {root : ℕ} (T : SpanningTree G root)
    {e₀ : Fin G.edges.length} (he₀ : e₀ ∈ Finset.univ \ T.edges) (b : Bool)
    (e : Fin G.edges.length)
    (hbe : r.faceBoundary (fun f =>
      @decide (f ∈ cotreeComp r T e₀ b) (Classical.propDecidable _)) e = true) :
    (G.edges[e]).1 ∈ treePathVerts T (G.edges[e₀]).1 (G.edges[e₀]).2 ∧
    (G.edges[e]).2 ∈ treePathVerts T (G.edges[e₀]).1 (G.edges[e₀]).2 := by
  classical
  let Tstar := Finset.univ \ T.edges
  let q : r.Face → Bool := fun f => decide (f ∈ cotreeComp r T e₀ b)
  have hbridge := cotree_bridge hG r hr T he₀
  have hself : (Quotient.mk _ (e₀, b) : r.Face) ∈ cotreeComp r T e₀ b := Relation.ReflTransGen.refl
  have hother : (Quotient.mk _ (e₀, !b) : r.Face) ∉ cotreeComp r T e₀ b := by
    intro hmem
    cases b
    · exact hbridge hmem
    · exact hbridge hmem.symm
  have hq_e0 : r.faceBoundary q e₀ = true := by
    cases b
    · simp only [Bool.not_false] at hother
      simp [RotationSystem.faceBoundary, q, hself, hother]
    · simp only [Bool.not_true] at hother
      simp [RotationSystem.faceBoundary, q, hself, hother]
  have hq_other : ∀ e' ∈ Tstar, e' ≠ e₀ → r.faceBoundary q e' = false := by
    intro e' he' hne
    have he'' : e' ∈ Tstar.erase e₀ := Finset.mem_erase.mpr ⟨hne, he'⟩
    have hadj : DualAdj r (Tstar.erase e₀) (Quotient.mk _ (e', false))
        (Quotient.mk _ (e', true)) := ⟨e', he'', Or.inl ⟨rfl, rfl⟩⟩
    have hiff : (Quotient.mk _ (e', false) : r.Face) ∈ cotreeComp r T e₀ b ↔
        (Quotient.mk _ (e', true) : r.Face) ∈ cotreeComp r T e₀ b :=
      ⟨fun h => Relation.ReflTransGen.tail h hadj,
        fun h => Relation.ReflTransGen.tail h hadj.symm⟩
    simp [RotationSystem.faceBoundary, q, hiff]
  obtain ⟨p₀, hp₀⟩ := T.exists_isUPath (hG.endpoints_mem e₀).1 (hG.endpoints_mem e₀).2
  let fc : Fin G.edges.length → Bool := singleEdge G e₀ + pathEdgeInd p₀
  have hfc_even : G.VertexEven fc := fun w => by
    rw [vertexParity_add, vertexParity_singleEdge, vertexParity_pathEdgeInd hp₀]
    have hve := Dart.edge_eq_vertices (G := G) e₀
    have h1 : Dart.vertex (G := G) (e₀, false) = (G.edges[e₀]).1 := (congrArg Prod.fst hve).symm
    have h2 : Dart.vertex (G := G) (e₀, true) = (G.edges[e₀]).2 := (congrArg Prod.snd hve).symm
    rw [h1, h2, Bool.xor_self]
  have hdiff_supp : ∀ e', (r.faceBoundary q + fc) e' = true → e' ∈ T.edges := by
    intro e' he'
    by_contra hnot
    have heS : e' ∈ Tstar := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e', hnot⟩
    have hp0_not : e' ∉ p₀.map Prod.fst := by
      intro hm
      obtain ⟨d, hdp, rfl⟩ := List.mem_map.mp hm
      exact hnot (hp₀.isUWalk.mem_edges hdp)
    by_cases hee₀ : e' = e₀
    · subst hee₀
      have hfc_e0 : fc e' = true := by
        dsimp only [fc]
        rw [Pi.add_apply, singleEdge_apply, pathEdgeInd_apply]
        change (decide (e' = e') ^^ decide (e' ∈ p₀.map Prod.fst)) = true
        simp [hp0_not]
      have hval : (r.faceBoundary q + fc) e' = false := by
        change (r.faceBoundary q e' ^^ fc e') = false
        rw [hq_e0, hfc_e0]; rfl
      rw [hval] at he'
      exact Bool.false_ne_true he'
    · have hfc_e : fc e' = false := by
        dsimp only [fc]
        rw [Pi.add_apply, singleEdge_apply, pathEdgeInd_apply]
        change (decide (e' = e₀) ^^ decide (e' ∈ p₀.map Prod.fst)) = false
        simp [hee₀, hp0_not]
      have hval : (r.faceBoundary q + fc) e' = false := by
        change (r.faceBoundary q e' ^^ fc e') = false
        rw [hq_other e' heS hee₀, hfc_e]; rfl
      rw [hval] at he'
      exact Bool.false_ne_true he'
  have hdiff0 := T.acyclic _ hdiff_supp (VertexEven.add (r.vertexEven_faceBoundary q) hfc_even)
  have heq := congrFun hdiff0 e
  change (r.faceBoundary q e ^^ fc e) = false at heq
  have hfc_true : fc e = true := by
    rw [show r.faceBoundary q e = true from hbe] at heq
    cases h : fc e <;> simp [h] at heq ⊢
  dsimp only [fc] at hfc_true
  rw [Pi.add_apply, singleEdge_apply, pathEdgeInd_apply] at hfc_true
  change (decide (e = e₀) ^^ decide (e ∈ p₀.map Prod.fst)) = true at hfc_true
  by_cases hee₀ : e = e₀
  · subst hee₀
    exact T.end_mem_treePathVerts (hG.endpoints_mem e).1 (hG.endpoints_mem e).2
  · simp only [hee₀, decide_false, Bool.false_xor, decide_eq_true_eq, List.mem_map] at hfc_true
    obtain ⟨d, hdp, rfl⟩ := hfc_true
    have hdv := hp₀.isUWalk.dart_vertices_mem hdp
    rw [← T.uwalkVertices_eq_treePathVerts (hG.endpoints_mem e₀).1 (hG.endpoints_mem e₀).2 hp₀]
    have hve := Dart.edge_eq_vertices (G := G) d.1
    have h1 : Dart.vertex (G := G) (d.1, false) = (G.edges[d.1]).1 := (congrArg Prod.fst hve).symm
    have h2 : Dart.vertex (G := G) (d.1, true) = (G.edges[d.1]).2 := (congrArg Prod.snd hve).symm
    rcases d with ⟨e, _ | _⟩
    · exact ⟨List.mem_toFinset.mpr (h1 ▸ hdv.1), List.mem_toFinset.mpr (h2 ▸ hdv.2)⟩
    · exact ⟨List.mem_toFinset.mpr (h1 ▸ hdv.2), List.mem_toFinset.mpr (h2 ▸ hdv.1)⟩

/-- Existence of a centroid face `f*` in the dual cotree: across every incident cotree edge, the
strictly interior weight on the opposite side is at most `W / 2`. -/
private theorem exists_centroid_face {G : Graph} (hG : ValidGraph G) (r : RotationSystem G)
    (hr : r.NumericalGenusZero) {root : ℕ} (T : SpanningTree G root)
    (hnonempty : Nonempty (Dart G)) {w : ℕ → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ fStar : r.Face, ∀ e ∈ Finset.univ \ T.edges, ∀ b : Bool,
      (Quotient.mk _ (e, !b) : r.Face) = fStar →
      ∑ v ∈ faceStrictInt r (cotreeComp r T e b), w v ≤ (∑ v ∈ vertexFinset G, w v) / 2 := by
  classical
  let Tstar := Finset.univ \ T.edges
  let W : ℝ := ∑ v ∈ vertexFinset G, w v
  have hv_dart : ∀ v ∈ G.vertices, ∃ d : Dart G, d.vertex = v := by
    intro v hv
    obtain ⟨d₀⟩ := hnonempty
    have hv0 : d₀.vertex ∈ G.vertices := RotationSystem.vertex_mem hG.incidence_sub d₀
    have hreach : WeaklyReachable G T.edges d₀.vertex v :=
      (T.connected d₀.vertex hv0).symm.trans (T.connected v hv)
    rw [weaklyReachable_iff] at hreach
    cases hreach with
    | refl => exact ⟨d₀, rfl⟩
    | @tail y _ _ hyz =>
      rw [weakAdj_iff] at hyz
      rcases hyz with ⟨e, -, ⟨-, h2⟩ | ⟨h1, -⟩⟩
      · exact ⟨(e, true), (congrArg Prod.snd (Dart.edge_eq_vertices e)).symm.trans h2⟩
      · exact ⟨(e, false), (congrArg Prod.fst (Dart.edge_eq_vertices e)).symm.trans h1⟩
  have hcomp_disj : ∀ e₀ ∈ Tstar,
      Disjoint (cotreeComp r T e₀ false) (cotreeComp r T e₀ true) := by
    intro e₀ he₀
    rw [Set.disjoint_left]
    intro f hf0 hf1
    exact cotree_bridge hG r hr T he₀ (Relation.ReflTransGen.trans hf0 hf1.symm)
  have hstrict_sum_le : ∀ e₀ ∈ Tstar,
      (∑ v ∈ faceStrictInt r (cotreeComp r T e₀ false), w v) +
        (∑ v ∈ faceStrictInt r (cotreeComp r T e₀ true), w v) ≤ W := by
    intro e₀ he₀
    have hdisj : Disjoint (faceStrictInt r (cotreeComp r T e₀ false))
        (faceStrictInt r (cotreeComp r T e₀ true)) := by
      rw [Finset.disjoint_left]
      intro v hv0 hv1
      unfold faceStrictInt at hv0 hv1
      obtain ⟨d, hd⟩ := hv_dart v (mem_vertexFinset.mp (Finset.mem_filter.mp hv0).1)
      exact Set.disjoint_left.mp (hcomp_disj e₀ he₀)
        ((Finset.mem_filter.mp hv0).2 d hd) ((Finset.mem_filter.mp hv1).2 d hd)
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => hw v)
    exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  by_contra hnone
  push Not at hnone
  have hstep : ∀ f : r.Face, ∃ d : Dart G,
      d.1 ∈ Tstar ∧ (Quotient.mk _ d : r.Face) = f ∧
        W / 2 < ∑ v ∈ faceStrictInt r (cotreeComp r T d.1 (!d.2)), w v := by
    intro f
    obtain ⟨e, heS, b, hfb, hgt⟩ := hnone f
    refine ⟨(e, !b), heS, hfb, ?_⟩
    simpa using hgt
  let nextDart : r.Face → Dart G := fun f => Classical.choose (hstep f)
  have hnext_spec : ∀ f : r.Face,
      (nextDart f).1 ∈ Tstar ∧ (Quotient.mk _ (nextDart f) : r.Face) = f ∧
        W / 2 < ∑ v ∈ faceStrictInt r (cotreeComp r T (nextDart f).1 (!(nextDart f).2)), w v :=
    fun f => Classical.choose_spec (hstep f)
  let stepF : r.Face → r.Face := fun f => Quotient.mk _ (nextDart f).reverse
  obtain ⟨d₀⟩ := hnonempty
  let f₀ : r.Face := Quotient.mk _ d₀
  have hrep : ∃ i j : ℕ, i < j ∧ (stepF^[i]) f₀ = (stepF^[j]) f₀ := by
    obtain ⟨a, b, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (stepF^[n]) f₀)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a, b, hlt, heq⟩
    · exact ⟨b, a, hgt, heq.symm⟩
  have hmin_ex : ∃ L : ℕ, 0 < L ∧ ∃ f : r.Face, (stepF^[L]) f = f := by
    obtain ⟨i, j, hij, heq⟩ := hrep
    refine ⟨j - i, by omega, (stepF^[i]) f₀, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, heq.symm]
  let L := Nat.find hmin_ex
  have hL_spec : 0 < L ∧ ∃ f : r.Face, (stepF^[L]) f = f := Nat.find_spec hmin_ex
  obtain ⟨hL_pos, fc, hfc⟩ := hL_spec
  have hL_min : ∀ k : ℕ, 0 < k → k < L → ∀ f : r.Face, (stepF^[k]) f ≠ f :=
    fun k hk hlt f heq => Nat.find_min hmin_ex hlt ⟨hk, f, heq⟩
  have hL_ne1 : L ≠ 1 := by
    intro h1
    rw [h1] at hfc
    have hspec := hnext_spec fc
    have hsame : (Quotient.mk _ ((nextDart fc).1, false) : r.Face) =
        Quotient.mk _ ((nextDart fc).1, true) := by
      have hEq : (Quotient.mk _ (nextDart fc).reverse : r.Face) =
          Quotient.mk _ (nextDart fc) := by
        simpa [stepF, hspec.2.1] using hfc
      rcases hnd : nextDart fc with ⟨e, b⟩
      rw [hnd] at hEq
      cases b
      · exact hEq.symm
      · exact hEq
    exact cotree_bridge hG r hr T hspec.1 (hsame ▸ Relation.ReflTransGen.refl)
  have hdart_ne_rev : nextDart (stepF fc) ≠ (nextDart fc).reverse := by
    intro heq
    have h1 := (hnext_spec fc).2.2
    have h2 := (hnext_spec (stepF fc)).2.2
    rw [heq] at h2
    have hsum := hstrict_sum_le (nextDart fc).1 (hnext_spec fc).1
    rcases hnd : nextDart fc with ⟨e, b⟩
    rw [hnd] at h1 h2 hsum
    cases b <;> simp [Dart.reverse] at h1 h2 <;> linarith
  have hdistinct : ∀ i j : ℕ, i < L → j < L → (stepF^[i]) fc = (stepF^[j]) fc → i = j := by
    intro i j hi hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hL_min (j - i) (by omega) (by omega) ((stepF^[i]) fc)
        (by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq.symm])
    · exact hL_min (i - j) (by omega) (by omega) ((stepF^[j]) fc)
        (by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, heq])
  let d_first := nextDart fc
  let q_rest : List (Dart G) :=
    (List.range (L - 1)).map fun k => nextDart ((stepF^[k + 1]) fc)
  have hq_walk : ∀ (m : ℕ) (start : ℕ),
      IsDualWalk r Tstar ((stepF^[start]) fc) ((stepF^[start + m]) fc)
        ((List.range m).map fun k => nextDart ((stepF^[start + k]) fc)) := by
    intro m
    induction m with
    | zero => intro start; simp [IsDualWalk]
    | succ m ihm =>
      intro start
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine ⟨(hnext_spec _).1, (hnext_spec _).2.1, ?_⟩
      have hnext_f : (Quotient.mk _ (nextDart ((stepF^[start]) fc)).reverse : r.Face) =
          (stepF^[start + 1]) fc := (Function.iterate_succ_apply' stepF start fc).symm
      rw [hnext_f]
      have hmap_eq : (List.map ((fun k => nextDart ((stepF^[start + k]) fc)) ∘ Nat.succ)
          (List.range m)) = List.map (fun k => nextDart ((stepF^[start + 1 + k]) fc))
          (List.range m) := by
        refine List.map_congr_left fun k _ => ?_
        simp only [Function.comp_apply, show start + (k + 1) = start + 1 + k by omega]
      rw [hmap_eq, show start + (m + 1) = start + 1 + m by omega]
      exact ihm (start + 1)
  have hq_rest_walk : IsDualWalk r Tstar (stepF fc) fc q_rest := by
    have hw' := hq_walk (L - 1) 1
    rw [show 1 + (L - 1) = L by omega, hfc] at hw'
    have heq_map : (List.map (fun k => nextDart ((stepF^[1 + k]) fc)) (List.range (L - 1))) =
        q_rest := by
      refine List.map_congr_left fun k _ => ?_
      simp only [Nat.add_comm 1 k]
    rwa [heq_map] at hw'
  have hd_not_in_q : d_first.1 ∉ q_rest.map Prod.fst := by
    intro hm
    obtain ⟨d, hdq, hdeq⟩ := List.mem_map.mp hm
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hdq
    have hklt : k < L - 1 := List.mem_range.mp hk
    let fk := (stepF^[k + 1]) fc
    have he1 : (nextDart fk).1 = d_first.1 := hdeq
    rcases hd1 : d_first with ⟨e1, b1⟩
    rcases hd2 : nextDart fk with ⟨e2, b2⟩
    rw [hd1, hd2] at he1
    dsimp only at he1
    subst he1
    by_cases hbeq : b2 = b1
    · subst hbeq
      have hfk_eq : fk = fc := by
        rw [← (hnext_spec fk).2.1, ← (hnext_spec fc).2.1, hd2, ← hd1]
      have := hdistinct (k + 1) 0 (by omega) hL_pos (by simpa [fk] using hfk_eq)
      omega
    · have hbnot : b2 = !b1 := by cases b1 <;> cases b2 <;> simp_all
      subst hbnot
      have hfk_eq : fk = stepF fc := by
        rw [← (hnext_spec fk).2.1, hd2]
        change (Quotient.mk _ (e2, !b1) : r.Face) = Quotient.mk _ d_first.reverse
        rw [hd1]; rfl
      apply hdart_ne_rev
      rw [← hfk_eq, hd2]
      change (e2, !b1) = d_first.reverse
      rw [hd1]; rfl
  have hq_erase : IsDualWalk r (Tstar.erase d_first.1) (stepF fc) fc q_rest := by
    have hgen : ∀ (a b : r.Face) (l : List (Dart G)),
        IsDualWalk r Tstar a b l → d_first.1 ∉ l.map Prod.fst →
        IsDualWalk r (Tstar.erase d_first.1) a b l := by
      intro a b l hl hnot
      induction l generalizing a with
      | nil => exact hl
      | cons x xs ih =>
        rcases hl with ⟨hx, hxsrc, hxrest⟩
        rw [List.map_cons, List.mem_cons, not_or] at hnot
        exact ⟨Finset.mem_erase.mpr ⟨Ne.symm hnot.1, hx⟩, hxsrc, ih _ hxrest hnot.2⟩
    exact hgen _ _ _ hq_rest_walk hd_not_in_q
  have hreach_erase : DualReachable r (Tstar.erase d_first.1)
      (Quotient.mk _ d_first.reverse) (Quotient.mk _ d_first) := by
    have h1 : stepF fc = Quotient.mk _ d_first.reverse := rfl
    have h2 : fc = Quotient.mk _ d_first := (hnext_spec fc).2.1.symm
    rw [← h1, ← h2]
    exact dualReachable_iff_exists_isDualWalk.mpr ⟨q_rest, hq_erase⟩
  have hcontra : DualReachable r (Tstar.erase d_first.1)
      (Quotient.mk _ (d_first.1, false)) (Quotient.mk _ (d_first.1, true)) := by
    rcases hd1 : d_first with ⟨e1, b1⟩
    rw [hd1] at hreach_erase
    cases b1
    · exact hreach_erase.symm
    · exact hreach_erase
  exact cotree_bridge hG r hr T (hnext_spec fc).1 hcontra

/-! ### Thorup's Three-Path Planar Separator Theorem (Theorem 3) -/

/-- A vertex subset `S` is a half-weight separator of `(G, w)` if every weakly connected component
of `G \ S` has total vertex weight at most half the total vertex weight of `G`. -/
def IsHalfWeightSeparator (G : Graph) (w : ℕ → ℝ) (S : Finset ℕ) : Prop :=
  let GdelEdges : Finset (Fin G.edges.length) :=
    Finset.univ.filter fun e => (G.edges[e]).1 ∉ S ∧ (G.edges[e]).2 ∉ S
  ∀ u ∈ vertexFinset G \ S,
    ∑ v ∈ @Finset.filter ℕ (fun v => WeaklyReachable G GdelEdges u v)
      (fun _ => Classical.propDecidable _) (vertexFinset G \ S), w v ≤
      (∑ v ∈ vertexFinset G, w v) / 2

/-- Characterization of `IsHalfWeightSeparator`. -/
theorem isHalfWeightSeparator_iff (G : Graph) (w : ℕ → ℝ) (S : Finset ℕ) :
    IsHalfWeightSeparator G w S ↔
      ∀ u ∈ vertexFinset G \ S,
        ∑ v ∈ @Finset.filter ℕ (fun v =>
            WeaklyReachable G (Finset.univ.filter fun e =>
              (G.edges[e]).1 ∉ S ∧ (G.edges[e]).2 ∉ S) u v)
          (fun _ => Classical.propDecidable _) (vertexFinset G \ S), w v ≤
          (∑ v ∈ vertexFinset G, w v) / 2 := Iff.rfl

/-- Lift a spanning tree `T` across an edge-prefix extension `G.edges <+: G'.edges` on the same
vertex list. -/
private def liftSpanningTree {G G' : Graph} {r : ℕ} (T : SpanningTree G r)
    (hVeq : G'.vertices = G.vertices) (hpref : G.edges <+: G'.edges) : SpanningTree G' r where
  edges := T.edges.image (Fin.castLE hpref.length_le)
  root_mem := hVeq.symm ▸ T.root_mem
  connected := by
    intro v hv
    have hvG : v ∈ G.vertices := hVeq ▸ hv
    have hwr := T.connected v hvG
    clear hv hvG
    rw [weaklyReachable_iff] at hwr ⊢
    induction hwr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z _ hyz ih =>
      refine ih.trans (Relation.ReflTransGen.single ?_)
      rw [weakAdj_iff] at hyz ⊢
      rcases hyz with ⟨e, heT, hdir⟩
      have hge : G'.edges[Fin.castLE hpref.length_le e] = G.edges[e] :=
        (hpref.getElem e.isLt).symm
      exact ⟨Fin.castLE hpref.length_le e, Finset.mem_image_of_mem _ heT, by rwa [hge]⟩
  acyclic := by
    intro x hsupp heven
    let hlen_le := hpref.length_le
    let T'edges := T.edges.image (Fin.castLE hlen_le)
    let x₀ : Fin G.edges.length → Bool := fun e => x (Fin.castLE hlen_le e)
    have hget_pref : ∀ i : Fin G.edges.length,
        G'.edges[Fin.castLE hlen_le i] = G.edges[i] := fun i => (hpref.getElem i.isLt).symm
    have hsupp₀ : ∀ e, x₀ e = true → e ∈ T.edges := by
      intro e he
      obtain ⟨e', he'T, heq⟩ := Finset.mem_image.mp (hsupp _ he)
      have hval : e'.val = e.val := by simpa using congrArg Fin.val heq
      exact Fin.ext hval ▸ he'T
    have heven₀ : G.VertexEven x₀ := by
      intro v
      have hlt_of_ne : ∀ e : Fin G'.edges.length,
          (∑ b : Bool, if Dart.vertex (G := G') (e, b) = v then x e else (0 : Bool)) ≠ 0 →
          e.val < G.edges.length := by
        intro e hne
        by_contra hge
        have hnotT' : e ∉ T'edges := by
          intro hm
          obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp hm
          exact hge e₀.isLt
        have hxe : x e = false := by
          cases h : x e
          · rfl
          · exact (hnotT' (hsupp e h)).elim
        apply hne
        rw [Fintype.sum_bool, hxe]
        change ((if Dart.vertex (G := G') (e, true) = v then false else false) ^^
            (if Dart.vertex (G := G') (e, false) = v then false else false)) = false
        split_ifs <;> rfl
      have hpar : G.vertexParity x₀ v = G'.vertexParity x v := by
        unfold Graph.vertexParity
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        symm
        refine Finset.sum_bij_ne_zero (fun e _ hne => ⟨e.val, hlt_of_ne e hne⟩) ?_ ?_ ?_ ?_
        · intro _ _ _; exact Finset.mem_univ _
        · intro e₁ _ _ e₂ _ _ heq
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro e₀ _ hne
          refine ⟨Fin.castLE hlen_le e₀, Finset.mem_univ _, ?_, Fin.ext rfl⟩
          intro hz
          apply hne
          have hve := Dart.edge_eq_vertices (G := G) e₀
          have hve' := Dart.edge_eq_vertices (G := G') (Fin.castLE hlen_le e₀)
          rw [hget_pref e₀, hve] at hve'
          have h1 : Dart.vertex (G := G') (Fin.castLE hlen_le e₀, false) =
              Dart.vertex (G := G) (e₀, false) := (congrArg Prod.fst hve').symm
          have h2 : Dart.vertex (G := G') (Fin.castLE hlen_le e₀, true) =
              Dart.vertex (G := G) (e₀, true) := (congrArg Prod.snd hve').symm
          simpa [Fintype.sum_bool, x₀, h1, h2] using hz
        · intro e _ hne
          have hlt := hlt_of_ne e hne
          have he_eq : Fin.castLE hlen_le ⟨e.val, hlt⟩ = e := Fin.ext rfl
          have hve := Dart.edge_eq_vertices (G := G) ⟨e.val, hlt⟩
          have hve' := Dart.edge_eq_vertices (G := G') e
          rw [← he_eq, hget_pref ⟨e.val, hlt⟩, hve] at hve'
          have h1 : Dart.vertex (G := G') (e, false) = Dart.vertex (G := G) (⟨e.val, hlt⟩, false) :=
            (congrArg Prod.fst hve').symm
          have h2 : Dart.vertex (G := G') (e, true) = Dart.vertex (G := G) (⟨e.val, hlt⟩, true) :=
            (congrArg Prod.snd hve').symm
          rw [Fintype.sum_bool, Fintype.sum_bool]
          simp only [x₀, h1, h2, he_eq]
      rw [hpar, heven v]
    have hx₀ := T.acyclic x₀ hsupp₀ heven₀
    funext e
    by_cases he : e ∈ T'edges
    · obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp he
      exact congrFun hx₀ e₀
    · cases h : x e
      · rfl
      · exact (he (hsupp e h)).elim

/-- Lifting a spanning tree across an edge-prefix extension preserves `treePathVerts`. -/
private theorem treePathVerts_liftSpanningTree {G G' : Graph} {r : ℕ} (T : SpanningTree G r)
    (hVeq : G'.vertices = G.vertices) (hpref : G.edges <+: G'.edges)
    {v : ℕ} (hv : v ∈ G.vertices) :
    treePathVerts T r v = treePathVerts (liftSpanningTree T hVeq hpref) r v := by
  let T' := liftSpanningTree T hVeq hpref
  let hlen_le := hpref.length_le
  have hget_pref : ∀ i : Fin G.edges.length,
      G'.edges[Fin.castLE hlen_le i] = G.edges[i] := fun i => (hpref.getElem i.isLt).symm
  obtain ⟨p, hp⟩ := T.exists_isUPath T.root_mem hv
  let p' : List (Dart G') := p.map fun d => (Fin.castLE hlen_le d.1, d.2)
  have hmap_vert : ∀ d : Dart G,
      Dart.vertex (G := G') (Fin.castLE hlen_le d.1, d.2) = d.vertex := by
    rintro ⟨e, b⟩
    have hve := Dart.edge_eq_vertices (G := G) e
    have hve' := Dart.edge_eq_vertices (G := G') (Fin.castLE hlen_le e)
    rw [hget_pref e, hve] at hve'
    cases b
    · exact (congrArg Prod.fst hve').symm
    · exact (congrArg Prod.snd hve').symm
  have hwalk' : ∀ (a : ℕ) (l : List (Dart G)), IsUWalk G T.edges a v l →
      IsUWalk G' T'.edges a v (l.map fun d => (Fin.castLE hlen_le d.1, d.2)) ∧
        uwalkVertices G' a (l.map fun d => (Fin.castLE hlen_le d.1, d.2)) =
          uwalkVertices G a l := by
    intro a l hl
    induction l generalizing a with
    | nil =>
      rw [isUWalk_nil] at hl
      exact ⟨by simp [hl], by simp only [List.map_nil, uwalkVertices_nil]⟩
    | cons d ds ih =>
      rw [isUWalk_cons] at hl
      rcases hl with ⟨hd, hsrc, hrest⟩
      let d' : Dart G' := (Fin.castLE hlen_le d.1, d.2)
      have hrev_v : d'.reverse.vertex = d.reverse.vertex := hmap_vert d.reverse
      obtain ⟨hw', hv'⟩ := ih _ hrest
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, isUWalk_cons]
        exact ⟨Finset.mem_image_of_mem _ hd, (hmap_vert d).trans hsrc, hrev_v.symm ▸ hw'⟩
      · simp only [List.map_cons, uwalkVertices_cons]
        exact congrArg (a :: ·) (hrev_v.symm ▸ hv')
  obtain ⟨hw', hv'⟩ := hwalk' r p hp.isUWalk
  have hp' : IsUPath G' T'.edges r v p' := IsUPath.mk hw' (hv'.symm ▸ hp.nodup_vertices)
  rw [← T.uwalkVertices_eq_treePathVerts T.root_mem hv hp,
    ← T'.uwalkVertices_eq_treePathVerts T'.root_mem (hVeq.symm ▸ hv) hp', hv']

/-- **Theorem 3** (Lemma 2.3 in Thorup 2004):
Let `G` be a valid connected planar multigraph with non-negative vertex weights `w`, and let `T`
be a spanning tree of `G` rooted at `r ∈ G.vertices`. Then there exist three vertices
`v₁, v₂, v₃ ∈ G.vertices` such that `S = P_T(r, v₁) ∪ P_T(r, v₂) ∪ P_T(r, v₃)` is a half-weight
separator of `(G, w)`. -/
theorem thorup_planar_separator {G : Graph} (hG : ValidGraph G) (hP : IsPlanar G)
    {r : ℕ} (T : SpanningTree G r) {w : ℕ → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ v₁ ∈ G.vertices, ∃ v₂ ∈ G.vertices, ∃ v₃ ∈ G.vertices,
      IsHalfWeightSeparator G w
        (treePathVerts T r v₁ ∪ treePathVerts T r v₂ ∪ treePathVerts T r v₃) := by
  classical
  -- Base case: if `G` has no edges, then `G.vertices` has only `{r}`.
  by_cases hnoedge : G.edges.length = 0
  · refine ⟨r, T.root_mem, r, T.root_mem, r, T.root_mem, ?_⟩
    rw [isHalfWeightSeparator_iff]
    intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨huV, huNotS⟩
    have hru := T.connected u (mem_vertexFinset.mp huV)
    have heq : r = u := by
      rw [weaklyReachable_iff] at hru
      cases hru with
      | refl => rfl
      | tail _ hstep =>
        rw [weakAdj_iff] at hstep
        rcases hstep with ⟨e, -, -⟩
        exact (Nat.not_lt_zero e.val (hnoedge ▸ e.isLt)).elim
    subst heq
    have hrS : r ∈ treePathVerts T r r ∪ treePathVerts T r r ∪ treePathVerts T r r :=
      Finset.mem_union_left _ (Finset.mem_union_left _
        (T.end_mem_treePathVerts T.root_mem T.root_mem).1)
    exact (huNotS hrS).elim
  -- Main case: `G.edges.length > 0`. Triangulate and apply centroid face + dual-cut duality.
  obtain ⟨r0, hr0⟩ := (isPlanar_iff_exists_numericalGenusZero hG).mp hP
  obtain ⟨G', r', hVeq, hpref, hVG', hrG', htri⟩ := exists_triangulated_rotation hG r0 hr0
  have hlen_le : G.edges.length ≤ G'.edges.length := hpref.length_le
  have hG'_nonempty : Nonempty (Dart G') := ⟨(⟨0, by omega⟩, false)⟩
  let T' : SpanningTree G' r := liftSpanningTree T hVeq hpref
  let Tstar : Finset (Fin G'.edges.length) := Finset.univ \ T'.edges
  obtain ⟨fStar, hfStar⟩ := exists_centroid_face hVG' r' hrG' T' hG'_nonempty hw
  obtain ⟨d₀, hd₀_eq⟩ := Quotient.exists_rep fStar
  let d₁ := r'.faceNext d₀
  let d₂ := r'.faceNext d₁
  let v₁ := d₀.vertex
  let v₂ := d₁.vertex
  let v₃ := d₂.vertex
  have hv₁ : v₁ ∈ G.vertices := hVeq ▸ RotationSystem.vertex_mem hVG'.incidence_sub d₀
  have hv₂ : v₂ ∈ G.vertices := hVeq ▸ RotationSystem.vertex_mem hVG'.incidence_sub d₁
  have hv₃ : v₃ ∈ G.vertices := hVeq ▸ RotationSystem.vertex_mem hVG'.incidence_sub d₂
  let S : Finset ℕ := treePathVerts T r v₁ ∪ treePathVerts T r v₂ ∪ treePathVerts T r v₃
  let S' : Finset ℕ := treePathVerts T' r v₁ ∪ treePathVerts T' r v₂ ∪ treePathVerts T' r v₃
  have hSS' : S = S' := by
    simp only [S, S', T', treePathVerts_liftSpanningTree T hVeq hpref hv₁,
      treePathVerts_liftSpanningTree T hVeq hpref hv₂,
      treePathVerts_liftSpanningTree T hVeq hpref hv₃]
  have hv_dart : ∀ v ∈ G'.vertices, ∃ d : Dart G', d.vertex = v := by
    intro v hv
    obtain ⟨da⟩ := hG'_nonempty
    have hv0 : da.vertex ∈ G'.vertices := RotationSystem.vertex_mem hVG'.incidence_sub da
    have hreach : WeaklyReachable G' T'.edges da.vertex v :=
      (T'.connected da.vertex hv0).symm.trans (T'.connected v hv)
    rw [weaklyReachable_iff] at hreach
    cases hreach with
    | refl => exact ⟨da, rfl⟩
    | @tail y _ _ hyz =>
      rw [weakAdj_iff] at hyz
      rcases hyz with ⟨e, -, ⟨-, h2⟩ | ⟨h1, -⟩⟩
      · exact ⟨(e, true), (congrArg Prod.snd (Dart.edge_eq_vertices e)).symm.trans h2⟩
      · exact ⟨(e, false), (congrArg Prod.fst (Dart.edge_eq_vertices e)).symm.trans h1⟩
  have hface_darts : ∀ d : Dart G', (Quotient.mk _ d : r'.Face) = fStar →
      d = d₀ ∨ d = d₁ ∨ d = d₂ := by
    intro d hd
    have hsc : r'.faceNext.SameCycle d₀ d := Quotient.exact (hd₀_eq.trans hd.symm)
    obtain ⟨n, rfl⟩ := hsc.exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow]
    have hle3 := htri d₀
    have hpos : 0 < Function.minimalPeriod r'.faceNext d₀ :=
      Function.minimalPeriod_pos_of_mem_periodicPts (perm_mem_periodicPts r'.faceNext d₀)
    have hmod := Function.iterate_mod_minimalPeriod_eq (f := r'.faceNext) (x := d₀) (n := n)
    rw [← hmod]
    have hlt : n % Function.minimalPeriod r'.faceNext d₀ < 3 := by
      have := Nat.mod_lt n hpos; omega
    interval_cases (n % Function.minimalPeriod r'.faceNext d₀)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hface_v123 : ∀ d : Dart G', (Quotient.mk _ d : r'.Face) = fStar →
      d.vertex ∈ ({v₁, v₂, v₃} : Finset ℕ) ∧ d.reverse.vertex ∈ ({v₁, v₂, v₃} : Finset ℕ) := by
    intro d hd
    refine ⟨?_, ?_⟩
    · rcases hface_darts d hd with rfl | rfl | rfl <;> simp [v₁, v₂, v₃]
    · have hnext_f : (Quotient.mk _ (r'.faceNext d) : r'.Face) = fStar :=
        (r'.face_eq_next d).trans hd
      have hnext_v : (r'.faceNext d).vertex = d.reverse.vertex := by
        change (r'.rotate.symm d.reverse).vertex = d.reverse.vertex
        simpa only [Equiv.apply_symm_apply] using (r'.vertex_rotate (r'.rotate.symm d.reverse)).symm
      rw [← hnext_v]
      rcases hface_darts (r'.faceNext d) hnext_f with h | h | h <;> rw [h] <;> simp [v₁, v₂, v₃]
  have hv123_S' : ∀ v ∈ ({v₁, v₂, v₃} : Finset ℕ), v ∈ S' := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (T'.end_mem_treePathVerts T'.root_mem (hVeq.symm ▸ hv₁)).2)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (T'.end_mem_treePathVerts T'.root_mem (hVeq.symm ▸ hv₂)).2)
    · exact Finset.mem_union_right _
        (T'.end_mem_treePathVerts T'.root_mem (hVeq.symm ▸ hv₃)).2
  have hcut_in_S' : ∀ e₀ ∈ Tstar, ∀ b : Bool, (Quotient.mk _ (e₀, !b) : r'.Face) = fStar →
      ∀ e : Fin G'.edges.length,
        r'.faceBoundary (fun f => decide (f ∈ cotreeComp r' T' e₀ b)) e = true →
        (G'.edges[e]).1 ∈ S' ∧ (G'.edges[e]).2 ∈ S' := by
    intro e₀ he₀ b hfb e hbe
    obtain ⟨he1, he2⟩ := cut_eq_fundamentalCycle hVG' r' hrG' T' he₀ b e hbe
    have hsub := T'.treePathVerts_subset_union (hVG'.endpoints_mem e₀).1 (hVG'.endpoints_mem e₀).2
    have hve := Dart.edge_eq_vertices (G := G') e₀
    have h1 : Dart.vertex (G := G') (e₀, false) = (G'.edges[e₀]).1 := (congrArg Prod.fst hve).symm
    have h2 : Dart.vertex (G := G') (e₀, true) = (G'.edges[e₀]).2 := (congrArg Prod.snd hve).symm
    have hm := hface_v123 (e₀, !b) hfb
    have hu0v0 : (G'.edges[e₀]).1 ∈ ({v₁, v₂, v₃} : Finset ℕ) ∧
        (G'.edges[e₀]).2 ∈ ({v₁, v₂, v₃} : Finset ℕ) := by
      cases b
      · simp only [Bool.not_false, Dart.reverse, Bool.not_true, h1, h2] at hm
        exact ⟨hm.2, hm.1⟩
      · simp only [Bool.not_true, Dart.reverse, Bool.not_false, h1, h2] at hm
        exact ⟨hm.1, hm.2⟩
    have htree_sub : ∀ x ∈ ({v₁, v₂, v₃} : Finset ℕ), treePathVerts T' r x ⊆ S' := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.subset_union_left.trans Finset.subset_union_left
      · exact Finset.subset_union_right.trans Finset.subset_union_left
      · exact Finset.subset_union_right
    have hall_sub : treePathVerts T' (G'.edges[e₀]).1 (G'.edges[e₀]).2 ⊆ S' :=
      hsub.trans (Finset.union_subset (htree_sub _ hu0v0.1) (htree_sub _ hu0v0.2))
    exact ⟨hall_sub he1, hall_sub he2⟩
  -- Helper: rotating around a vertex `v ∉ S'` keeps darts inside `cotreeComp r' T' e₀ b`.
  have hrot_stay : ∀ e₀ ∈ Tstar, ∀ b : Bool, (Quotient.mk _ (e₀, !b) : r'.Face) = fStar →
      ∀ {v : ℕ}, v ∉ S' → ∀ {da a : Dart G'}, da.vertex = v → a.vertex = v →
      (Quotient.mk _ da : r'.Face) ∈ cotreeComp r' T' e₀ b →
      (Quotient.mk _ a : r'.Face) ∈ cotreeComp r' T' e₀ b := by
    intro e₀ he₀ b hfb v hvNotS' da a hda ha hda_in
    have hsc : Equiv.Perm.SameCycle (r'.rotate⁻¹) da a := by
      rw [Equiv.Perm.sameCycle_inv]
      exact (r'.sameCycle_iff da a).mpr (hda.trans ha.symm)
    obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow]
    have hstep_v : ∀ c : Dart G', c.vertex = v →
        ((Quotient.mk _ c : r'.Face) ∈ cotreeComp r' T' e₀ b ↔
          (Quotient.mk _ (r'.rotate.symm c) : r'.Face) ∈ cotreeComp r' T' e₀ b) := by
      intro c hcv
      rw [face_rotate_symm_eq_reverse]
      have hbd : r'.faceBoundary (fun f => decide (f ∈ cotreeComp r' T' e₀ b)) c.1 = false := by
        cases h : r'.faceBoundary (fun f => decide (f ∈ cotreeComp r' T' e₀ b)) c.1
        · rfl
        · have hend := hcut_in_S' e₀ he₀ b hfb c.1 h
          have hvc : v = (G'.edges[c.1]).1 ∨ v = (G'.edges[c.1]).2 := by
            have hve := Dart.edge_eq_vertices (G := G') c.1
            rcases c with ⟨ec, side⟩
            cases side
            · exact Or.inl (hcv.symm.trans (congrArg Prod.fst hve).symm)
            · exact Or.inr (hcv.symm.trans (congrArg Prod.snd hve).symm)
          rcases hvc with h1 | h2
          · exact (hvNotS' (h1 ▸ hend.1)).elim
          · exact (hvNotS' (h2 ▸ hend.2)).elim
      rw [r'.faceBoundary_dart _ c] at hbd
      simpa [bool_xor_eq_false_iff] using hbd
    have hiter : ∀ n : ℕ, (((r'.rotate⁻¹ : Equiv.Perm (Dart G'))^[n]) da).vertex = v ∧
        (Quotient.mk _ (((r'.rotate⁻¹ : Equiv.Perm (Dart G'))^[n]) da) : r'.Face) ∈
          cotreeComp r' T' e₀ b := by
      intro n
      induction n with
      | zero => exact ⟨hda, hda_in⟩
      | succ n ihn =>
        rw [Function.iterate_succ_apply']
        have hv_next : (r'.rotate.symm (((r'.rotate⁻¹ : Equiv.Perm (Dart G'))^[n]) da)).vertex =
            v := by
          have := (r'.vertex_rotate (r'.rotate.symm
            (((r'.rotate⁻¹ : Equiv.Perm (Dart G'))^[n]) da))).symm
          simpa only [Equiv.apply_symm_apply, ihn.1] using this
        exact ⟨hv_next, (hstep_v _ ihn.1).mp ihn.2⟩
    exact (hiter k).2
  -- Every vertex `u ∉ S'` belongs to `faceStrictInt r' (cotreeComp r' T' e₀ b)`.
  have hmem_strict : ∀ u ∈ vertexFinset G' \ S',
      ∃ e₀ ∈ Tstar, ∃ b : Bool, (Quotient.mk _ (e₀, !b) : r'.Face) = fStar ∧
        u ∈ faceStrictInt r' (cotreeComp r' T' e₀ b) := by
    intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨huV, huNotS'⟩
    obtain ⟨du, hdu⟩ := hv_dart u (mem_vertexFinset.mp huV)
    have hfu_ne : (Quotient.mk _ du : r'.Face) ≠ fStar := fun heq =>
      huNotS' (hv123_S' _ (hdu ▸ (hface_v123 du heq).1))
    obtain ⟨p, hp⟩ := dualReachable_iff_exists_isDualWalk.mp
      (cotree_connected hVG' r' T' fStar (Quotient.mk _ du))
    obtain ⟨q, hqw, hqnd, -⟩ := exists_simple_isDualWalk_sub hp
    cases q with
    | nil => exact (hfu_ne hqw.symm).elim
    | cons d_first qs =>
      have hfull_w : IsDualWalk r' Tstar fStar (Quotient.mk _ du) (d_first :: qs) := hqw
      rcases hqw with ⟨hd_in, hd_src, hqs_walk⟩
      have hd_not_qs : d_first.1 ∉ qs.map Prod.fst :=
        (List.nodup_cons.mp (isDualWalk_nodup_edges hfull_w hqnd)).1
      have hqs_erase : IsDualWalk r' (Tstar.erase d_first.1)
          (Quotient.mk _ d_first.reverse) (Quotient.mk _ du) qs := by
        have hgen : ∀ (a b : r'.Face) (l : List (Dart G')),
            IsDualWalk r' Tstar a b l → d_first.1 ∉ l.map Prod.fst →
            IsDualWalk r' (Tstar.erase d_first.1) a b l := by
          intro a b l hl hnot
          induction l generalizing a with
          | nil => exact hl
          | cons x xs ih =>
            rcases hl with ⟨hx, hxsrc, hxrest⟩
            rw [List.map_cons, List.mem_cons, not_or] at hnot
            exact ⟨Finset.mem_erase.mpr ⟨Ne.symm hnot.1, hx⟩, hxsrc, ih _ hxrest hnot.2⟩
        exact hgen _ _ _ hqs_walk hd_not_qs
      let e₀ := d_first.1
      let b := !d_first.2
      have hfb : (Quotient.mk _ (e₀, !b) : r'.Face) = fStar := by
        simpa [e₀, b] using hd_src
      have hdu_in : (Quotient.mk _ du : r'.Face) ∈ cotreeComp r' T' e₀ b :=
        dualReachable_iff_exists_isDualWalk.mpr ⟨qs, by simpa [e₀, b, Dart.reverse] using hqs_erase⟩
      exact ⟨e₀, hd_in, b, hfb, Finset.mem_filter.mpr
        ⟨huV, fun d hd => hrot_stay e₀ hd_in b hfb huNotS' hdu hd hdu_in⟩⟩
  -- Final assembly: prove `S` is a half-weight separator of `(G, w)`.
  refine ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, ?_⟩
  rw [isHalfWeightSeparator_iff]
  intro u hu
  have hVG_eq : vertexFinset G = vertexFinset G' := by
    ext x; simp [mem_vertexFinset, hVeq]
  have hu' : u ∈ vertexFinset G' \ S' := by
    rw [← hVG_eq, ← hSS']; exact hu
  obtain ⟨e₀, he₀, b, hfb, hu_strict⟩ := hmem_strict u hu'
  let Gdel : Finset (Fin G.edges.length) :=
    Finset.univ.filter fun e => (G.edges[e]).1 ∉ S ∧ (G.edges[e]).2 ∉ S
  have hcomp_sub : (vertexFinset G \ S).filter (fun v => WeaklyReachable G Gdel u v) ⊆
      faceStrictInt r' (cotreeComp r' T' e₀ b) := by
    intro v hv
    have hvReach := (Finset.mem_filter.mp hv).2
    clear hv
    rw [weaklyReachable_iff] at hvReach
    induction hvReach with
    | refl => exact hu_strict
    | @tail x y _ hxy ihx =>
      rw [weakAdj_iff] at hxy
      rcases hxy with ⟨e, heDel, hdir⟩
      have he_notS := (Finset.mem_filter.mp heDel).2
      have hyNotS' : y ∉ S' := by
        rw [← hSS']
        rcases hdir with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2 ▸ he_notS.2
        · exact h1 ▸ he_notS.1
      have hyV' : y ∈ vertexFinset G' := by
        rw [← hVG_eq, mem_vertexFinset]
        rcases hdir with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2 ▸ (hG.endpoints_mem e).2
        · exact h1 ▸ (hG.endpoints_mem e).1
      let e' : Fin G'.edges.length := Fin.castLE hlen_le e
      have hve' : G'.edges[e'] = G.edges[e] := (hpref.getElem e.isLt).symm
      obtain ⟨d, hdx, hdy⟩ : ∃ d : Dart G', d.vertex = x ∧ d.reverse.vertex = y := by
        have hde := Dart.edge_eq_vertices (G := G') e'
        rw [hve'] at hde
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨(e', false), (congrArg Prod.fst hde).symm.trans h1,
            (congrArg Prod.snd hde).symm.trans h2⟩
        · exact ⟨(e', true), (congrArg Prod.snd hde).symm.trans h2,
            (congrArg Prod.fst hde).symm.trans h1⟩
      have hrot_x : (r'.rotate.symm d).vertex = x := by
        have := (r'.vertex_rotate (r'.rotate.symm d)).symm
        simpa only [Equiv.apply_symm_apply, hdx] using this
      have hfy_in : (Quotient.mk _ d.reverse : r'.Face) ∈ cotreeComp r' T' e₀ b := by
        rw [← face_rotate_symm_eq_reverse]
        exact (Finset.mem_filter.mp ihx).2 _ hrot_x
      exact Finset.mem_filter.mpr
        ⟨hyV', fun a ha => hrot_stay e₀ he₀ b hfb hyNotS' hdy ha hfy_in⟩
  calc ∑ v ∈ (vertexFinset G \ S).filter (fun v => WeaklyReachable G Gdel u v), w v
      ≤ ∑ v ∈ faceStrictInt r' (cotreeComp r' T' e₀ b), w v :=
        Finset.sum_le_sum_of_subset_of_nonneg hcomp_sub fun v _ _ => hw v
    _ ≤ (∑ v ∈ vertexFinset G', w v) / 2 := hfStar e₀ he₀ b hfb
    _ = (∑ v ∈ vertexFinset G, w v) / 2 := by rw [← hVG_eq]

end Papers.arxiv_2302_04747
