module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Rincon Galeana, Ulrich Schmid,
   "Network Abstractions for Characterizing Communication Requirements in Asynchronous
   Distributed Systems", arXiv:2310.12615, https://arxiv.org/abs/2310.12615. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import Mathlib.Combinatorics.Digraph.Basic
public import TauCeti.Combinatorics.Network.Connectivity.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases

/-!
# Digraph Strong Connectivity, Menger's Theorem, Strong Roots, and Co-Roots

Formalization of the graph-theoretic definitions and results in Section 3 (`sec:results`,
`main.tex:354-387, 473-478`) of `arXiv:2310.12615`:
- `IsStronglyVertexConnected` (`def:vertexconn`, `main.tex:354-356`), defined directly via
  `TauCeti.IsVertexStrong` on the arrow family `digraphQuiver G`.
- `isStronglyVertexConnected_iff_forall_exists_internallyDisjoint` (`thm:menger`,
  `main.tex:358-360`), derived from `TauCeti.isVertexStrong_iff_exists_paths` and bridged to
  `Digraph.IsDipath` / `Digraph.InternallyDisjoint`.
- `source_lemma` (`lem:source`, `main.tex:363-372`), via the auxiliary source vertex `Option V`.
- `IsStrongRoot` (`def:strroot`, `main.tex:376-378`) and
  `isStronglyVertexConnected_iff_forall_isStrongRoot` (`thm:connroot`, `main.tex:380-387`, with
  the required cardinality bound `k < Fintype.card V` and counterexample
  `not_connroot_without_card_bound` when `Fintype.card V ≤ k`).
- `IsCoRoot` (`def:coroot`, `main.tex:473-475`), `IsClosedCoRoot`, and their in-degree
  characterizations (`main.tex:477`).
- `counterexampleDigraph8`: an explicit 8-vertex, 5-strongly vertex-connected digraph whose
  deletion `G \ {0, 1}` is the 3-regular circulant `C₆(1, 2, 3)` having no 5-co-root of size `≥ 1`
  (neither strict nor closed), used to refute `lem:coroot` and `thm:firingrebelsrelay`.
-/

public section

namespace Papers.arxiv_2310_12615

open Digraph Finset TauCeti

universe u

section DigraphBridge

variable {V : Type u}

/-- The thin arrow family (`Quiver` hom family) associated to a directed graph `G : Digraph V`. -/
def digraphQuiver (G : Digraph V) : V → V → Type :=
  fun u v ↦ PLift (G.Adj u v)

private theorem nonempty_digraphQuiver_iff (G : Digraph V) (u v : V) :
    Nonempty (digraphQuiver G u v) ↔ G.Adj u v :=
  ⟨fun ⟨⟨h⟩⟩ ↦ h, fun h ↦ ⟨⟨h⟩⟩⟩

private instance instSubsingletonDigraphQuiver (G : Digraph V) (u v : V) :
    Subsingleton (digraphQuiver G u v) :=
  ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

/-- Every `ArrowWalk` path in `digraphQuiver G` yields a `Digraph.IsDipath`. -/
theorem isDipath_vertices_of_arrowWalk {G : Digraph V} {s t : V}
    {w : ArrowWalk (digraphQuiver G) s t} (hw : w.IsPath) :
    G.IsDipath s t w.vertices := by
  refine ⟨(ArrowWalk.isPath_def w).mp hw, ?_, w.vertices_getLast?, ?_⟩
  · rw [w.vertices_eq_cons_map_target_arrows]
    rfl
  · exact w.isChain_vertices.imp fun _ _ h ↦ (nonempty_digraphQuiver_iff G _ _).mp h

/-- Every `Digraph.IsDipath` lifts to a unique `ArrowWalk` path in `digraphQuiver G` with the
same vertex list. -/
theorem exists_arrowWalk_of_isDipath {G : Digraph V} {s t : V} {p : List V}
    (hp : G.IsDipath s t p) :
    ∃ w : ArrowWalk (digraphQuiver G) s t, w.vertices = p ∧ w.IsPath := by
  have hchain : p.IsChain fun v w ↦ Nonempty (digraphQuiver G v w) :=
    hp.2.2.2.imp fun _ _ h ↦ ⟨⟨h⟩⟩
  obtain ⟨w, hw⟩ := ArrowWalk.exists_vertices_eq_of_isChain hchain hp.2.1 hp.2.2.1
  exact ⟨w, hw, (ArrowWalk.isPath_def w).mpr (hw ▸ hp.1)⟩

/-- Strong vertex connectivity (`def:vertexconn`, `main.tex:354-356`): `G` is `k`-strongly
vertex-connected iff `|V| > k` and after removing any `< k` vertices, every remaining pair of
vertices is mutually reachable. Defined directly via `TauCeti.IsVertexStrong`. -/
def IsStronglyVertexConnected (G : Digraph V) (k : ℕ) : Prop :=
  TauCeti.IsVertexStrong (digraphQuiver G) k

/-- Monotonicity of strong vertex connectivity under adding arcs (`G₁ ≤ G₂`). -/
theorem IsStronglyVertexConnected.mono {G₁ G₂ : Digraph V} {k : ℕ}
    (hsub : G₁ ≤ G₂) (h : IsStronglyVertexConnected G₁ k) :
    IsStronglyVertexConnected G₂ k := by
  rw [IsStronglyVertexConnected, TauCeti.isVertexStrong_def] at h ⊢
  refine ⟨h.1, fun X hX s hs t ht ↦ ?_⟩
  obtain ⟨w, hw⟩ := (TauCeti.reachableAvoiding_def).mp (h.2 X hX hs ht)
  have hchain : w.vertices.IsChain fun u v ↦ Nonempty (digraphQuiver G₂ u v) :=
    w.isChain_vertices.imp fun _ _ ⟨⟨hadj⟩⟩ ↦ ⟨⟨hsub hadj⟩⟩
  have hhead : w.vertices.head? = some s := by
    rw [w.vertices_eq_cons_map_target_arrows]
    rfl
  obtain ⟨w', hw'⟩ := ArrowWalk.exists_vertices_eq_of_isChain hchain hhead w.vertices_getLast?
  exact (TauCeti.reachableAvoiding_def).mpr ⟨w', fun v hv ↦ hw v (hw' ▸ hv)⟩

/-- Helper: in a simple digraph on a finite nontrivial vertex set, `k` distinct pairwise
internally disjoint simple paths from `v` to `w` (`v ≠ w`) force `k < Fintype.card V`. -/
private theorem card_lt_of_exists_internallyDisjoint [Fintype V] {G : Digraph V} {k : ℕ}
    {v w : V} (hvw : v ≠ w) {P : Fin k → List V} (hinj : Function.Injective P)
    (hP : ∀ i, G.IsDipath v w (P i)) (hdisj : Digraph.InternallyDisjoint v w P) :
    k < Fintype.card V := by
  classical
  -- Split indices into those with `P i = [v, w]` (at most 1 by injectivity) and the rest.
  let direct : Finset (Fin k) := Finset.univ.filter fun i ↦ P i = [v, w]
  let long : Finset (Fin k) := Finset.univ.filter fun i ↦ P i ≠ [v, w]
  have hpart : direct.card + long.card = k := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun i ↦ P i = [v, w])
    simpa [direct, long] using this
  have hdir_le : direct.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    simp only [direct, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hinj (ha.trans hb.symm)
  -- Each `i ∈ long` has an internal vertex in `(univ.erase v).erase w`.
  have hex_int : ∀ i ∈ long, ∃ x ∈ (Finset.univ.erase v).erase w, x ∈ P i := by
    intro i hi
    simp only [long, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨hnd, hhead, hlast, -⟩ := hP i
    rcases hPi : P i with _ | ⟨a, rest⟩
    · rw [hPi] at hhead; cases hhead
    have hav : a = v := Option.some.inj (by simpa [hPi] using hhead)
    subst hav
    rcases rest with _ | ⟨b, bs⟩
    · have : a = w := Option.some.inj (by simpa [hPi] using hlast)
      exact absurd this hvw
    rcases bs with _ | ⟨c, cs⟩
    · have hbw : b = w := Option.some.inj (by simpa [hPi] using hlast)
      subst hbw
      exact absurd hPi hi
    · rw [hPi, List.nodup_cons] at hnd
      have hba : b ≠ a := fun h ↦ hnd.1 (h ▸ List.mem_cons_self)
      have hbw : b ≠ w := by
        intro h
        subst h
        have hwmem : b ∈ c :: cs := by
          have h1 : (a :: b :: c :: cs).getLast? = (c :: cs).getLast? := by simp
          rw [hPi] at hlast
          rw [h1] at hlast
          exact List.mem_of_getLast? hlast
        exact (List.nodup_cons.mp hnd.2).1 hwmem
      refine ⟨b, ?_, by simp⟩
      simp [hbw, hba]
  -- Map `long` injectively into `(univ.erase v).erase w`.
  have hlong_le : long.card ≤ ((Finset.univ.erase v).erase w).card := by
    let pick : Fin k → V := fun i ↦
      if hi : i ∈ long then (hex_int i hi).choose else v
    have hmap : ∀ i ∈ long, pick i ∈ (Finset.univ.erase v).erase w := fun i hi ↦ by
      simp only [pick, hi, ↓reduceDIte]
      exact (hex_int i hi).choose_spec.1
    have hpinj : Set.InjOn pick ↑long := by
      intro i hi j hj heq
      by_contra hij
      have hi' : i ∈ long := hi
      have hj' : j ∈ long := hj
      have hxi_mem : pick i ∈ P i := by
        simp only [pick, hi', ↓reduceDIte]
        exact (hex_int i hi').choose_spec.2
      have hxj_mem : pick j ∈ P j := by
        simp only [pick, hj', ↓reduceDIte]
        exact (hex_int j hj').choose_spec.2
      have hxi_in : pick i ∈ (Finset.univ.erase v).erase w := hmap i hi'
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hxi_in
      rcases hdisj hij (pick i) hxi_mem (heq ▸ hxj_mem) with hv' | hw'
      · exact hxi_in.2 hv'
      · exact hxi_in.1 hw'
    exact Finset.card_le_card_of_injOn pick hmap hpinj
  have herase : ((Finset.univ.erase v).erase w).card = Fintype.card V - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩),
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    omega
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨v, w, hvw⟩⟩
  omega

/-- **Menger's Theorem for directed graphs (`thm:menger`, `main.tex:358-360`)**:
A directed graph `G` on a finite nontrivial vertex set `V` is `k`-strongly vertex-connected iff
for every pair of distinct vertices `v ≠ w`, there exist `k` distinct pairwise internally disjoint
simple directed paths from `v` to `w`. Derived directly from
`TauCeti.isVertexStrong_iff_exists_paths`. -/
theorem isStronglyVertexConnected_iff_forall_exists_internallyDisjoint
    [Finite V] [Nontrivial V] (G : Digraph V) (k : ℕ) :
    IsStronglyVertexConnected G k ↔
      ∀ ⦃v w : V⦄, v ≠ w →
        ∃ P : Fin k → List V, Function.Injective P ∧
          (∀ i, G.IsDipath v w (P i)) ∧ Digraph.InternallyDisjoint v w P := by
  have := Fintype.ofFinite V
  rw [IsStronglyVertexConnected, TauCeti.isVertexStrong_iff_exists_paths]
  constructor
  · rintro ⟨-, h⟩ v w hvw
    obtain ⟨W, hWinj, hWpath, hWdisj⟩ := h hvw
    refine ⟨fun i ↦ (W i).vertices, ArrowWalk.vertices_injective.comp hWinj,
      fun i ↦ isDipath_vertices_of_arrowWalk (hWpath i), ?_⟩
    intro i j hij x hxi hxj
    exact (ArrowWalk.internallyDisjoint_def.mp (hWdisj hij)) x hxi hxj
  · intro h
    obtain ⟨v₀, w₀, hvw₀⟩ := exists_pair_ne V
    obtain ⟨P₀, hP₀inj, hP₀path, hP₀disj⟩ := h hvw₀
    have hk : k < Fintype.card V := card_lt_of_exists_internallyDisjoint hvw₀ hP₀inj hP₀path hP₀disj
    refine ⟨?_, fun s t hst ↦ ?_⟩
    · rw [ENat.card_eq_coe_fintype_card]
      exact_mod_cast hk
    · obtain ⟨P, hPinj, hPpath, hPdisj⟩ := h hst
      choose W hWv hWp using fun i ↦ exists_arrowWalk_of_isDipath (hPpath i)
      refine ⟨W, ?_, hWp, ?_⟩
      · intro i j hij
        exact hPinj ((hWv i).symm.trans ((congrArg ArrowWalk.vertices hij).trans (hWv j)))
      · intro i j hij
        rw [ArrowWalk.internallyDisjoint_def]
        intro x hxi hxj
        exact hPdisj hij x (hWv i ▸ hxi) (hWv j ▸ hxj)

/-- **Case-1 edge-case note (`thm:menger`, `main.tex:358-360`)**: On a 1-vertex graph (`Fin 1`),
the RHS of Menger's theorem holds vacuously for `k = 1`, whereas `G` is not `1`-strongly
vertex-connected because `|V| = 1 ≯ 1`. -/
theorem not_menger_without_nontrivial :
    ∃ (G : Digraph (Fin 1)) (k : ℕ),
      (∀ ⦃v w : Fin 1⦄, v ≠ w →
        ∃ P : Fin k → List (Fin 1), Function.Injective P ∧
          (∀ i, G.IsDipath v w (P i)) ∧ Digraph.InternallyDisjoint v w P) ∧
      ¬ IsStronglyVertexConnected G k := by
  refine ⟨⊥, 1, fun v w hvw ↦ absurd (Subsingleton.elim v w) hvw, fun h ↦ ?_⟩
  have hlt := h.lt_natCard
  simp at hlt

/-- A `k`-strongly vertex-connected digraph on a finite type `V` satisfies `k < Fintype.card V`. -/
theorem IsStronglyVertexConnected.lt_fintype_card [Fintype V] {G : Digraph V} {k : ℕ}
    (hG : IsStronglyVertexConnected G k) : k < Fintype.card V := by
  have h := hG.lt_natCard
  rwa [Nat.card_eq_fintype_card] at h

/-- If a digraph `G` on a finite type `V` with `k < Fintype.card V` is NOT `k`-strongly
vertex-connected, then `V` partitions into `L`, `R`, `W` with `#W < k`, `x ∈ L`, `y ∈ R`, and
no arc in `G` from `L` to `R`. -/
theorem exists_cut_partition_of_not_isStronglyVertexConnected [Fintype V] {G : Digraph V} {k : ℕ}
    (hk : k < Fintype.card V) (hnot : ¬ IsStronglyVertexConnected G k) :
    ∃ (L R W : Finset V) (x y : V),
      #W < k ∧ x ∈ L ∧ y ∈ R ∧
      Disjoint L R ∧ Disjoint L W ∧ Disjoint R W ∧
      (∀ z : V, z ∈ L ∨ z ∈ R ∨ z ∈ W) ∧
      ∀ u ∈ L, ∀ v ∈ R, ¬ G.Adj u v := by
  classical
  rw [IsStronglyVertexConnected, TauCeti.isVertexStrong_def] at hnot
  have hk_enat : (k : ENat) < ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hk
  push Not at hnot
  obtain ⟨W, hWcard, x, hxW, y, hyW, hnoReach⟩ := hnot hk_enat
  let L : Finset V := Finset.univ.filter fun z ↦
    z ∉ W ∧ ReachableAvoiding (digraphQuiver G) (W : Set V) x z
  let R : Finset V := (Finset.univ \ W) \ L
  refine ⟨L, R, W, x, y, hWcard, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hxW, ReachableAvoiding.refl hxW⟩
  · simp only [R, L, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨hyW, fun h ↦ hnoReach h.2⟩
  · exact Finset.disjoint_left.mpr fun z hzL hzR ↦ (Finset.mem_sdiff.mp hzR).2 hzL
  · exact Finset.disjoint_left.mpr fun z hzL hzW ↦
      (Finset.mem_filter.mp hzL).2.1 hzW
  · exact Finset.disjoint_left.mpr fun z hzR hzW ↦
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzR).1).2 hzW
  · intro z
    by_cases hzW : z ∈ W
    · exact Or.inr (Or.inr hzW)
    · by_cases hzL : z ∈ L
      · exact Or.inl hzL
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzW⟩, hzL⟩))
  · intro u huL v hvR hadj
    have huR : ReachableAvoiding (digraphQuiver G) (W : Set V) x u :=
      (Finset.mem_filter.mp huL).2.2
    have hvW : v ∉ W := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvR).1).2
    have hvnotL : v ∉ L := (Finset.mem_sdiff.mp hvR).2
    obtain ⟨w, hw⟩ := TauCeti.reachableAvoiding_def.mp huR
    have huv : u ≠ v := fun h ↦ hvnotL (h ▸ huL)
    have hstep : G.IsDipath u v [u, v] :=
      ⟨by simp [huv], rfl, rfl, List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton v⟩⟩
    obtain ⟨w₁, hw₁v, -⟩ := exists_arrowWalk_of_isDipath hstep
    have hreach_uv : ReachableAvoiding (digraphQuiver G) (W : Set V) u v := by
      refine TauCeti.reachableAvoiding_def.mpr ⟨w₁, fun z hz ↦ ?_⟩
      rw [hw₁v] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact (Finset.mem_filter.mp huL).2.1
      · exact hvW
    have hreach_xv : ReachableAvoiding (digraphQuiver G) (W : Set V) x v := huR.trans hreach_uv
    exact hvnotL (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvW, hreach_xv⟩)

/-- In a `k`-strongly vertex-connected digraph with `k ≥ 1`, every vertex has at least one
distinct in-neighbor. -/
theorem IsStronglyVertexConnected.exists_inNeighbor [Finite V] {G : Digraph V} {k : ℕ}
    (hk : 1 ≤ k) (hG : IsStronglyVertexConnected G k) (v : V) :
    ∃ u : V, u ≠ v ∧ G.Adj u v := by
  have := Fintype.ofFinite V
  have hcard : k < Fintype.card V := by
    have := hG.lt_natCard
    rwa [Nat.card_eq_fintype_card] at this
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hxv⟩ := exists_ne v
  obtain ⟨P, -, hPpath, -⟩ :=
    (isStronglyVertexConnected_iff_forall_exists_internallyDisjoint G k).mp hG hxv
  obtain ⟨hnd, hhead, hlast, hch⟩ := hPpath ⟨0, by omega⟩
  set p := P ⟨0, by omega⟩
  have hlen : 2 ≤ p.length := by
    rcases hp : p with _ | ⟨a, rest⟩
    · rw [hp] at hhead; cases hhead
    rcases rest with _ | ⟨b, bs⟩
    · have h1 : a = x := Option.some.inj (by simpa [hp] using hhead)
      have h2 : a = v := Option.some.inj (by simpa [hp] using hlast)
      exact absurd (h1.symm.trans h2) hxv
    · simp
  let u := p[p.length - 2]'(by omega)
  have hpne : p ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hplast : p[p.length - 1]'(by omega) = v := by
    have h1 := List.getLast?_eq_some_getLast hpne
    rw [hlast] at h1
    have h2 := Option.some.inj h1
    rw [← List.getLast_eq_getElem hpne]
    exact h2.symm
  have hadj0 := List.isChain_iff_getElem.mp hch (p.length - 2) (by omega)
  have hidx : p.length - 2 + 1 = p.length - 1 := by omega
  have hadj : G.Adj u v := by
    have : G.Adj u (p[p.length - 1]'(by omega)) := by simpa [u, hidx] using hadj0
    rwa [hplast] at this
  have hune : u ≠ v := by
    intro heq
    have := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hplast.symm)
    omega
  exact ⟨u, hune, hadj⟩

/-! ### Source Lemma (`lem:source`, `main.tex:363-372`) -/

/-- Auxiliary graph `G'` on `Option V` (`main.tex:367`) obtained by adjoining a fresh vertex
`none` connected bidirectionally to every vertex in `S`. -/
private def addSourceVertex (G : Digraph V) (S : Finset V) : Digraph (Option V) where
  Adj x y := match x, y with
    | none, some u => u ∈ S
    | some u, none => u ∈ S
    | some u, some v => G.Adj u v
    | none, none => False

/-- Lifting a walk avoiding `X` in `G` to a walk avoiding `some '' X` in `addSourceVertex G S`. -/
private theorem reachableAvoiding_addSourceVertex_some {G : Digraph V} {S : Finset V}
    {U : Finset (Option V)} {a b : V}
    (h : ReachableAvoiding (digraphQuiver G) ((U.preimage some (Option.some_injective V).injOn :
      Finset V) : Set V) a b) :
    ReachableAvoiding (digraphQuiver (addSourceVertex G S)) (U : Set (Option V))
      (some a) (some b) := by
  obtain ⟨w, hw⟩ := TauCeti.reachableAvoiding_def.mp h
  have hchain : (w.vertices.map some).IsChain
      fun x y ↦ Nonempty (digraphQuiver (addSourceVertex G S) x y) := by
    rw [List.isChain_map]
    exact w.isChain_vertices.imp fun _ _ ⟨⟨hadj⟩⟩ ↦ ⟨⟨hadj⟩⟩
  have hhead : (w.vertices.map some).head? = some (some a) := by
    rw [w.vertices_eq_cons_map_target_arrows]
    rfl
  have hlast : (w.vertices.map some).getLast? = some (some b) := by
    rw [List.getLast?_map, w.vertices_getLast?]
    rfl
  obtain ⟨w', hw'⟩ := ArrowWalk.exists_vertices_eq_of_isChain hchain hhead hlast
  refine TauCeti.reachableAvoiding_def.mpr ⟨w', fun x hx ↦ ?_⟩
  rw [hw', List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hny := hw y hy
  simpa using hny

/-- The auxiliary graph `addSourceVertex G S` preserves `k`-strong vertex connectivity whenever
`#S = k` (`main.tex:369`). -/
private theorem isStronglyVertexConnected_addSourceVertex [Finite V] {G : Digraph V} {k : ℕ}
    (hG : IsStronglyVertexConnected G k) {S : Finset V} (hS : #S = k) :
    IsStronglyVertexConnected (addSourceVertex G S) k := by
  classical
  have := Fintype.ofFinite V
  rw [IsStronglyVertexConnected, TauCeti.isVertexStrong_def] at hG ⊢
  refine ⟨?_, fun U hU s hs t ht ↦ ?_⟩
  · have hlt : k < Fintype.card V := by
      have := hG.1
      rw [ENat.card_eq_coe_fintype_card] at this
      exact_mod_cast this
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_option]
    exact_mod_cast (by omega : k < Fintype.card V + 1)
  · let Uv : Finset V := U.preimage some (Option.some_injective V).injOn
    have hUv_le : #Uv ≤ #U := by
      have himg : Uv.image some ⊆ U := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        exact Finset.mem_preimage.mp hy
      calc #Uv = #(Uv.image some) :=
            (Finset.card_image_of_injective Uv (Option.some_injective V)).symm
        _ ≤ #U := Finset.card_le_card himg
    have hUv_lt : #Uv < k := lt_of_le_of_lt hUv_le hU
    have hsome_reach : ∀ a b : V, some a ∉ U → some b ∉ U →
        ReachableAvoiding (digraphQuiver (addSourceVertex G S)) (U : Set (Option V))
          (some a) (some b) := fun a b ha hb ↦
      reachableAvoiding_addSourceVertex_some (hG.2 Uv hUv_lt (by simpa [Uv] using ha)
        (by simpa [Uv] using hb))
    rcases s with _ | a <;> rcases t with _ | b
    · exact ReachableAvoiding.refl hs
    · -- `none → some b`: pick `u ∈ S \ Uv`, take `none → some u → some b`.
      have hne : (S \ Uv).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        have := Finset.card_le_card hempty
        omega
      obtain ⟨u, hu⟩ := hne
      rw [Finset.mem_sdiff] at hu
      have huU : some u ∉ U := by simpa [Uv] using hu.2
      have hstep : ReachableAvoiding (digraphQuiver (addSourceVertex G S)) (U : Set (Option V))
          none (some u) :=
        (ReachableAvoiding.refl hs).tail ⟨hu.1⟩ huU
      exact hstep.trans (hsome_reach u b huU ht)
    · -- `some a → none`: pick `u ∈ S \ Uv`, take `some a → some u → none`.
      have hne : (S \ Uv).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        have := Finset.card_le_card hempty
        omega
      obtain ⟨u, hu⟩ := hne
      rw [Finset.mem_sdiff] at hu
      have huU : some u ∉ U := by simpa [Uv] using hu.2
      have hstep : ReachableAvoiding (digraphQuiver (addSourceVertex G S)) (U : Set (Option V))
          (some u) none :=
        (ReachableAvoiding.refl huU).tail ⟨hu.1⟩ ht
      exact (hsome_reach a u hs huU).trans hstep
    · exact hsome_reach a b hs ht

/-- Unwrap a simple path from `none` to `some v` (`v ∉ S`) in `addSourceVertex G S` into a simple
path from some `s ∈ S` to `v` in `G`. -/
private theorem unwrap_addSourceVertex_dipath {G : Digraph V} {S : Finset V} {v : V}
    (hv : v ∉ S) {p : List (Option V)}
    (hp : (addSourceVertex G S).IsDipath none (some v) p) :
    ∃ q : List V, p = none :: q.map some ∧ ∃ s ∈ S, G.IsDipath s v q := by
  obtain ⟨hnd, hhead, hlast, hchain⟩ := hp
  rcases p with _ | ⟨x, rest⟩
  · cases hhead
  have hx : x = none := Option.some.inj hhead
  subst hx
  rcases rest with _ | ⟨y, ys⟩
  · simp at hlast
  rw [List.nodup_cons] at hnd
  rw [List.isChain_cons_cons] at hchain
  rcases y with _ | s
  · exact absurd hchain.1 (by simp [addSourceVertex])
  have hsS : s ∈ S := hchain.1
  -- All vertices in `some s :: ys` are `some _` because `none ∉ some s :: ys` (from `hnd.1`).
  have hlift : ∀ (r : List (Option V)), none ∉ r → r.Nodup →
      r.IsChain (addSourceVertex G S).Adj → ∀ u : V, r.head? = some (some u) →
      r.getLast? = some (some v) →
      ∃ q : List V, r = q.map some ∧ G.IsDipath u v q := by
    intro r
    induction r with
    | nil => intro _ _ _ _ hh _; cases hh
    | cons a as ih =>
      intro hno hnd' hch' u hh' hl'
      have ha : a = some u := Option.some.inj hh'
      subst ha
      cases as with
      | nil =>
        have huv : u = v := Option.some.inj (Option.some.inj (by simpa using hl'))
        subst huv
        exact ⟨[u], rfl, List.nodup_singleton u, rfl, rfl, List.isChain_singleton u⟩
      | cons b bs =>
        rcases b with _ | w
        · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hno
        rw [List.nodup_cons] at hnd'
        rw [List.isChain_cons_cons] at hch'
        have hno' : none ∉ some w :: bs := fun hm ↦ hno (List.mem_cons_of_mem _ hm)
        obtain ⟨q', hq'eq, hq'nd, hq'h, hq'l, hq'ch⟩ := ih hno' hnd'.2 hch'.2 w rfl
          (by simpa using hl')
        rcases q' with _ | ⟨q₀, qs⟩
        · cases hq'h
        have hq0 : q₀ = w := Option.some.inj hq'h
        subst hq0
        have hu_not_mem : u ∉ q₀ :: qs := fun hm ↦
          hnd'.1 (hq'eq ▸ List.mem_map_of_mem hm)
        refine ⟨u :: q₀ :: qs, by simp [hq'eq], List.nodup_cons.mpr ⟨hu_not_mem, hq'nd⟩,
          rfl, by simpa using hq'l, List.isChain_cons_cons.mpr ⟨hch'.1, hq'ch⟩⟩
  obtain ⟨q, hqeq, hqdip⟩ := hlift (some s :: ys) hnd.1 hnd.2 hchain.2 s rfl (by simpa using hlast)
  exact ⟨q, by simp [hqeq], s, hsS, hqdip⟩

/-- **Source Lemma (`lem:source`, `main.tex:363-372`)**:
If `G` is `k`-strongly vertex-connected on a finite vertex set `V`, `S : Finset V` has `#S = k`,
and `v ∉ S`, then there exist `k` simple directed paths from `S` to `v` that are pairwise disjoint
except at their common target `v`. -/
theorem source_lemma [Finite V] {G : Digraph V} {k : ℕ}
    (hG : IsStronglyVertexConnected G k) {S : Finset V} (hS : #S = k) {v : V} (hv : v ∉ S) :
    ∃ P : Fin k → List V,
      (∀ i, ∃ s ∈ S, G.IsDipath s v (P i)) ∧
      Pairwise (fun i j ↦ ∀ x ∈ P i, x ∈ P j → x = v) := by
  have hG' : IsStronglyVertexConnected (addSourceVertex G S) k :=
    isStronglyVertexConnected_addSourceVertex hG hS
  have hnt : Nontrivial (Option V) := ⟨⟨none, some v, by simp⟩⟩
  obtain ⟨P', -, hP'path, hP'disj⟩ :=
    (isStronglyVertexConnected_iff_forall_exists_internallyDisjoint
      (addSourceVertex G S) k).mp hG' (by simp : (none : Option V) ≠ some v)
  choose Q hQeq s hsS hQdip using fun i ↦ unwrap_addSourceVertex_dipath hv (hP'path i)
  refine ⟨Q, fun i ↦ ⟨s i, hsS i, hQdip i⟩, fun i j hij x hxi hxj ↦ ?_⟩
  have h1 : some x ∈ P' i := by rw [hQeq i]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hxi)
  have h2 : some x ∈ P' j := by rw [hQeq j]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hxj)
  rcases hP'disj hij (some x) h1 h2 with hnone | hsome
  · cases hnone
  · exact Option.some.inj hsome

/-- Corollary of the Source Lemma for sets `S` of size at least `k`. -/
theorem source_lemma_of_le [Finite V] {G : Digraph V} {k : ℕ}
    (hG : IsStronglyVertexConnected G k) {S : Finset V} (hS : k ≤ #S) {v : V} (hv : v ∉ S) :
    ∃ P : Fin k → List V,
      (∀ i, ∃ s ∈ S, G.IsDipath s v (P i)) ∧
      Pairwise (fun i j ↦ ∀ x ∈ P i, x ∈ P j → x = v) := by
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hS
  obtain ⟨P, hP, hdisj⟩ := source_lemma hG hS'card (fun h ↦ hv (hS'sub h))
  exact ⟨P, fun i ↦ let ⟨s, hs, hp⟩ := hP i; ⟨s, hS'sub hs, hp⟩, hdisj⟩

/-! ### Strong Roots (`def:strroot`, `main.tex:376-378`) and `thm:connroot` (`main.tex:380-387`) -/

/-- A vertex set `S` is a `k`-strong root of `G` (`def:strroot`, `main.tex:376-378`) iff for
every `v ∉ S`, there exist `k` simple directed paths from `S` to `v` that are pairwise disjoint
except at `v`. -/
def IsStrongRoot (G : Digraph V) (k : ℕ) (S : Finset V) : Prop :=
  ∀ v ∉ S, ∃ P : Fin k → List V,
    (∀ i, ∃ s ∈ S, G.IsDipath s v (P i)) ∧
    Pairwise (fun i j ↦ ∀ x ∈ P i, x ∈ P j → x = v)

theorem isStrongRoot_iff (G : Digraph V) (k : ℕ) (S : Finset V) :
    IsStrongRoot G k S ↔
      ∀ v ∉ S, ∃ P : Fin k → List V,
        (∀ i, ∃ s ∈ S, G.IsDipath s v (P i)) ∧
        Pairwise (fun i j ↦ ∀ x ∈ P i, x ∈ P j → x = v) :=
  Iff.rfl

/-- Monotonicity of `IsStrongRoot` under adding arcs to `G`. -/
theorem IsStrongRoot.mono_graph {G₁ G₂ : Digraph V} {k : ℕ} {S : Finset V}
    (hsub : G₁ ≤ G₂) (h : IsStrongRoot G₁ k S) : IsStrongRoot G₂ k S := by
  intro v hv
  obtain ⟨P, hP, hdisj⟩ := h v hv
  refine ⟨P, fun i ↦ ?_, hdisj⟩
  obtain ⟨s, hs, hnd, hh, hl, hch⟩ := hP i
  exact ⟨s, hs, hnd, hh, hl, hch.imp fun _ _ hadj ↦ hsub hadj⟩

/-- **Theorem `thm:connroot` (`main.tex:380-387`, with sharp cardinality guard `k < |V|`)**:
A digraph `G` on a finite vertex set `V` with `k < Fintype.card V` is `k`-strongly
vertex-connected iff every subset `S` of size `k` is a `k`-strong root of `G`. -/
theorem isStronglyVertexConnected_iff_forall_isStrongRoot [Fintype V]
    (G : Digraph V) {k : ℕ} (hk : k < Fintype.card V) :
    IsStronglyVertexConnected G k ↔ ∀ S : Finset V, #S = k → IsStrongRoot G k S := by
  classical
  constructor
  · intro hG S hS v hv
    exact source_lemma hG hS hv
  · intro hroot
    rw [IsStronglyVertexConnected, TauCeti.isVertexStrong_def]
    refine ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hk, fun U hU x hx y hy ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy
      exact ReachableAvoiding.refl hx
    -- Extend `insert x U` (size ≤ k, avoiding `y`) to a set `S ⊆ univ.erase y` of size `k`.
    have hsub_ey : insert x U ⊆ Finset.univ.erase y := by
      intro z hz
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ z⟩
      rcases Finset.mem_insert.mp hz with rfl | hzU
      · exact hxy
      · exact fun hzy ↦ hy (hzy ▸ hzU)
    have hcard_le : #(insert x U) ≤ k := by
      rw [Finset.card_insert_of_notMem hx]
      omega
    have hcard_ey : k ≤ #(Finset.univ.erase y) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
      omega
    have hcard_diff : k - #(insert x U) ≤ #((Finset.univ.erase y) \ insert x U) := by
      have := Finset.card_sdiff_add_card_eq_card hsub_ey
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard_diff
    let S : Finset V := insert x U ∪ T
    have hdisj_UT : Disjoint (insert x U) T :=
      Finset.disjoint_sdiff.mono_right hTsub
    have hinsert_sub : insert x U ⊆ S := Finset.subset_union_left
    have hS_sub_ey : S ⊆ Finset.univ.erase y :=
      Finset.union_subset hsub_ey (hTsub.trans Finset.sdiff_subset)
    have hS_card : #S = k := by
      rw [Finset.card_union_of_disjoint hdisj_UT, hTcard]
      omega
    have hyS : y ∉ S := fun h ↦ (Finset.mem_erase.mp (hS_sub_ey h)).1 rfl
    obtain ⟨P, hP, hdisj⟩ := hroot S hS_card y hyS
    choose s hsS hPdip using hP
    -- The `k` starting vertices `s i ∈ S` are pairwise distinct, hence `s` is surjective onto `S`!
    have hsinj : Function.Injective s := by
      intro i j hij
      by_contra hne
      have h1 : s i ∈ P i := List.mem_of_head? (hPdip i).2.1
      have h2 : s i ∈ P j := hij ▸ List.mem_of_head? (hPdip j).2.1
      exact hyS (hdisj hne (s i) h1 h2 ▸ hsS i)
    have hxS : x ∈ S := hinsert_sub (Finset.mem_insert_self x U)
    have hsurj : Finset.univ.image s = S := by
      refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
        exact hsS i
      · rw [Finset.card_image_of_injective _ hsinj, Finset.card_univ, Fintype.card_fin, hS_card]
    obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp (hsurj.symm ▸ hxS)
    -- The path `P i₀` goes from `x` to `y` and avoids every `u ∈ U ⊆ S \ {x}`!
    have hP_avoids : ∀ z ∈ P i₀, z ∉ U := by
      intro z hz hzU
      have hzS : z ∈ S := hinsert_sub (Finset.mem_insert_of_mem hzU)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (hsurj.symm ▸ hzS)
      have hij : i₀ ≠ j := fun h ↦ hx (hi₀ ▸ h ▸ hj ▸ hzU)
      have hzj : z ∈ P j := hj ▸ List.mem_of_head? (hPdip j).2.1
      have hzy : z = y := hdisj hij z hz hzj
      exact hy (hzy ▸ hzU)
    obtain ⟨w, hwv, -⟩ := exists_arrowWalk_of_isDipath (hi₀ ▸ hPdip i₀)
    exact TauCeti.reachableAvoiding_def.mpr ⟨w, fun z hz ↦ hP_avoids z (hwv ▸ hz)⟩

/-- **Case-1 counterexample (`thm:connroot`, `main.tex:380-382`)**:
Without `k < Fintype.card V`, the equivalence fails: on `Fin 1` with `k = 1`, the empty digraph
`⊥` vacuously has every 1-element set as a 1-strong root, yet is not 1-strongly vertex-connected. -/
theorem not_connroot_without_card_bound :
    ∃ (G : Digraph (Fin 1)) (k : ℕ),
      (∀ S : Finset (Fin 1), #S = k → IsStrongRoot G k S) ∧
      ¬ IsStronglyVertexConnected G k := by
  refine ⟨⊥, 1, fun S hS v hv ↦ ?_, fun h ↦ ?_⟩
  · have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
    exact absurd (hSu ▸ Finset.mem_univ v) hv
  · have hlt := h.lt_natCard
    simp at hlt

/-! ### Co-Roots (`def:coroot`, `main.tex:473-478`) -/

/-- Strict `k`-co-root (`def:coroot`, `main.tex:473-475, 477`): `C` is a `k`-co-root of `G` with
respect to `B` iff `C` is disjoint from `B` and every `v ∈ C` is reached from some `S ⊆ V \ {v}`
via `k` simple directed paths avoiding `B` that are pairwise disjoint except at `v`. -/
def IsCoRoot (G : Digraph V) (k : ℕ) (B C : Finset V) : Prop :=
  Disjoint C B ∧
    ∀ v ∈ C, ∃ S : Finset V, v ∉ S ∧
      ∃ P : Fin k → List V,
        (∀ i, ∃ s ∈ S, G.IsDipath s v (P i)) ∧
        (∀ i, ∀ x ∈ P i, x ∉ B) ∧
        Pairwise (fun i j ↦ ∀ x ∈ P i, x ∈ P j → x = v)

theorem isCoRoot_iff (G : Digraph V) (k : ℕ) (B C : Finset V) :
    IsCoRoot G k B C ↔
      Disjoint C B ∧
        ∀ v ∈ C, ∃ S : Finset V, v ∉ S ∧
          ∃ P : Fin k → List V,
            (∀ i, ∃ s ∈ S, G.IsDipath s v (P i)) ∧
            (∀ i, ∀ x ∈ P i, x ∉ B) ∧
            Pairwise (fun i j ↦ ∀ x ∈ P i, x ∈ P j → x = v) :=
  Iff.rfl

/-- Closed `k`-co-root variant allowing the trivial 0-edge path `[v]` (so `v` may lie in `S`). -/
def IsClosedCoRoot (G : Digraph V) (k : ℕ) (B C : Finset V) : Prop :=
  Disjoint C B ∧
    ∀ v ∈ C, ∃ S : Finset V,
      ∃ P : Fin k → List V,
        Function.Injective P ∧
        (∀ i, ∃ s ∈ S, G.IsDipath s v (P i)) ∧
        (∀ i, ∀ x ∈ P i, x ∉ B) ∧
        Pairwise (fun i j ↦ ∀ x ∈ P i, x ∈ P j → x = v)

theorem isClosedCoRoot_iff (G : Digraph V) (k : ℕ) (B C : Finset V) :
    IsClosedCoRoot G k B C ↔
      Disjoint C B ∧
        ∀ v ∈ C, ∃ S : Finset V,
          ∃ P : Fin k → List V,
            Function.Injective P ∧
            (∀ i, ∃ s ∈ S, G.IsDipath s v (P i)) ∧
            (∀ i, ∀ x ∈ P i, x ∉ B) ∧
            Pairwise (fun i j ↦ ∀ x ∈ P i, x ∈ P j → x = v) :=
  Iff.rfl

/-- Monotonicity of `IsCoRoot` under adding arcs to `G`. -/
theorem IsCoRoot.mono_graph {G₁ G₂ : Digraph V} {k : ℕ} {B C : Finset V}
    (hsub : G₁ ≤ G₂) (h : IsCoRoot G₁ k B C) : IsCoRoot G₂ k B C := by
  refine ⟨h.1, fun v hv ↦ ?_⟩
  obtain ⟨S, hvS, P, hP, hB, hdisj⟩ := h.2 v hv
  refine ⟨S, hvS, P, fun i ↦ ?_, hB, hdisj⟩
  obtain ⟨s, hs, hnd, hh, hl, hch⟩ := hP i
  exact ⟨s, hs, hnd, hh, hl, hch.imp fun _ _ hadj ↦ hsub hadj⟩

/-- **In-degree characterization of co-roots (`main.tex:477`)**:
`C` is a `k`-co-root of `G` with respect to `B` iff `C` is disjoint from `B` and every `v ∈ C`
has at least `k` distinct in-neighbors in `V \ (B ∪ {v})`. -/
theorem isCoRoot_iff_inDegree [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ) (B C : Finset V) :
    IsCoRoot G k B C ↔
      Disjoint C B ∧
        ∀ v ∈ C, k ≤ #(Finset.univ.filter fun u ↦ u ∉ B ∧ u ≠ v ∧ G.Adj u v) := by
  constructor
  · rintro ⟨hdisjCB, hC⟩
    refine ⟨hdisjCB, fun v hv ↦ ?_⟩
    obtain ⟨S, hvS, P, hP, hB, hdisj⟩ := hC v hv
    -- Extract the penultimate vertex (in-neighbor of `v`) from each of the `k` paths.
    have hex_in : ∀ i : Fin k, ∃ u : V, u ∈ P i ∧ u ∉ B ∧ u ≠ v ∧ G.Adj u v := by
      intro i
      obtain ⟨s, hsS, hnd, hh, hl, hch⟩ := hP i
      have hsv : s ≠ v := fun h ↦ hvS (h ▸ hsS)
      have hlen : 2 ≤ (P i).length := by
        rcases hPi : P i with _ | ⟨a, rest⟩
        · rw [hPi] at hh; cases hh
        rcases rest with _ | ⟨b, bs⟩
        · have h1 : a = s := Option.some.inj (by simpa [hPi] using hh)
          have h2 : a = v := Option.some.inj (by simpa [hPi] using hl)
          exact absurd (h1.symm.trans h2) hsv
        · simp
      let u := (P i)[(P i).length - 2]'(by omega)
      have hlast : (P i)[(P i).length - 1]'(by omega) = v := by
        have hne : P i ≠ [] := by intro h; rw [h] at hlen; simp at hlen
        have h1 := List.getLast?_eq_some_getLast hne
        rw [hl] at h1
        have h2 := Option.some.inj h1
        rw [← List.getLast_eq_getElem hne]
        exact h2.symm
      have hadj0 := List.isChain_iff_getElem.mp hch ((P i).length - 2) (by omega)
      have hidx : (P i).length - 2 + 1 = (P i).length - 1 := by omega
      have hadj : G.Adj u v := by
        have : G.Adj u ((P i)[(P i).length - 1]'(by omega)) := by simpa [u, hidx] using hadj0
        rwa [hlast] at this
      have hne_uv : u ≠ v := by
        intro heq
        have := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hlast.symm)
        omega
      have humem : u ∈ P i := List.getElem_mem _
      exact ⟨u, humem, hB i u humem, hne_uv, hadj⟩
    choose nbr hnbr_mem hnbr_B hnbr_ne hnbr_adj using hex_in
    have hnbr_inj : Function.Injective nbr := by
      intro i j hij
      by_contra hne
      exact hnbr_ne i (hdisj hne (nbr i) (hnbr_mem i) (hij ▸ hnbr_mem j))
    calc k = #(Finset.univ : Finset (Fin k)) := by simp
      _ = #(Finset.univ.image nbr) := (Finset.card_image_of_injective _ hnbr_inj).symm
      _ ≤ #(Finset.univ.filter fun u ↦ u ∉ B ∧ u ≠ v ∧ G.Adj u v) := by
        refine Finset.card_le_card fun u hu ↦ ?_
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
        simp [hnbr_B i, hnbr_ne i, hnbr_adj i]
  · rintro ⟨hdisjCB, hdeg⟩
    refine ⟨hdisjCB, fun v hv ↦ ?_⟩
    let N := Finset.univ.filter fun u ↦ u ∉ B ∧ u ≠ v ∧ G.Adj u v
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (hdeg v hv)
    have hvS : v ∉ S := fun h ↦ (Finset.mem_filter.mp (hSsub h)).2.2.1 rfl
    have hvB : v ∉ B := Finset.disjoint_left.mp hdisjCB hv
    let e : Fin k ≃ S := (Fintype.equivOfCardEq (by simp [hScard])).symm
    refine ⟨S, hvS, fun i ↦ [(e i).1, v], fun i ↦ ?_, fun i x hx ↦ ?_, fun i j hij x hxi hxj ↦ ?_⟩
    · have hprop := (Finset.mem_filter.mp (hSsub (e i).2)).2
      exact ⟨(e i).1, (e i).2, by simp [hprop.2.1], rfl, rfl,
        List.isChain_cons_cons.mpr ⟨hprop.2.2, List.isChain_singleton v⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (Finset.mem_filter.mp (hSsub (e i).2)).2.1
      · exact hvB
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
      rcases hxi with rfl | rfl <;> rcases hxj with heq | heq2
      · exact absurd (e.injective (Subtype.ext heq)) hij
      · exact heq2
      · rfl
      · rfl

/-- Closed in-degree bound for `IsClosedCoRoot`: every `v ∈ C` has at least `k - 1` distinct
in-neighbors in `V \ (B ∪ {v})` (equivalently, at least `k` vertices in `(N⁻(v) ∪ {v}) \ B`). -/
theorem card_inNeighbors_of_isClosedCoRoot [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] {k : ℕ} {B C : Finset V} (h : IsClosedCoRoot G k B C) {v : V}
    (hv : v ∈ C) :
    k ≤ #(Finset.univ.filter fun u ↦ u ∉ B ∧ (u = v ∨ G.Adj u v)) := by
  obtain ⟨S, P, hPinj, hP, hB, hdisj⟩ := h.2 v hv
  have hvB : v ∉ B := Finset.disjoint_left.mp h.1 hv
  have hex : ∀ i : Fin k, ∃ u : V, u ∈ P i ∧ u ∉ B ∧ (u = v ∨ G.Adj u v) ∧
      (u = v → P i = [v]) := by
    intro i
    obtain ⟨s, -, hnd, hh, hl, hch⟩ := hP i
    by_cases hlen1 : (P i).length ≤ 1
    · rcases hPi : P i with _ | ⟨a, rest⟩
      · rw [hPi] at hh; cases hh
      rcases rest with _ | ⟨_, _⟩
      · have hav : a = v := Option.some.inj (by simpa [hPi] using hl)
        subst hav
        exact ⟨a, by simp, hvB, Or.inl rfl, fun _ ↦ rfl⟩
      · simp [hPi] at hlen1
    · have hlen2 : 2 ≤ (P i).length := by omega
      let u := (P i)[(P i).length - 2]'(by omega)
      have hlast : (P i)[(P i).length - 1]'(by omega) = v := by
        have hne : P i ≠ [] := by intro h; rw [h] at hlen2; simp at hlen2
        have h1 := List.getLast?_eq_some_getLast hne
        rw [hl] at h1
        have h2 := Option.some.inj h1
        rw [← List.getLast_eq_getElem hne]
        exact h2.symm
      have hadj0 := List.isChain_iff_getElem.mp hch ((P i).length - 2) (by omega)
      have hidx : (P i).length - 2 + 1 = (P i).length - 1 := by omega
      have hadj : G.Adj u v := by
        have : G.Adj u ((P i)[(P i).length - 1]'(by omega)) := by simpa [u, hidx] using hadj0
        rwa [hlast] at this
      have hne_uv : u ≠ v := by
        intro heq
        have := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hlast.symm)
        omega
      have humem : u ∈ P i := List.getElem_mem _
      exact ⟨u, humem, hB i u humem, Or.inr hadj, fun h ↦ absurd h hne_uv⟩
  choose nbr hnbr_mem hnbr_B hnbr_adj hnbr_eq using hex
  have hnbr_inj : Function.Injective nbr := by
    intro i j hij
    by_contra hne
    have hv_eq : nbr i = v := hdisj hne (nbr i) (hnbr_mem i) (hij ▸ hnbr_mem j)
    have hPi : P i = [v] := hnbr_eq i hv_eq
    have hPj : P j = [v] := hnbr_eq j (hij ▸ hv_eq)
    exact hne (hPinj (hPi.trans hPj.symm))
  calc k = #(Finset.univ : Finset (Fin k)) := by simp
    _ = #(Finset.univ.image nbr) := (Finset.card_image_of_injective _ hnbr_inj).symm
    _ ≤ #(Finset.univ.filter fun u ↦ u ∉ B ∧ (u = v ∨ G.Adj u v)) := by
      refine Finset.card_le_card fun u hu ↦ ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
      simp [hnbr_B i, hnbr_adj i]

end DigraphBridge

/-! ### Explicit 8-vertex 5-strongly-connected digraph with no 5-co-root w.r.t. `{0, 1}` -/

/-- An explicit 8-vertex directed graph (`n = 8 = 3f + 2`, `f = 2`): vertices `0` and `1` have
bidirectional arcs to all other vertices, while `{2, 3, 4, 5, 6, 7}` carries the 3-regular
3-strongly-connected circulant `C₆(1, 2, 3)`. Every vertex in `G \ {0, 1}` has strict in-degree
`3 < 5` and closed in-degree `4 < 5`. -/
def counterexampleDigraph8 : Digraph (Fin 8) where
  Adj u v :=
    u ≠ v ∧
      (u.1 < 2 ∨ v.1 < 2 ∨
        (2 ≤ u.1 ∧ 2 ≤ v.1 ∧
          ((v.1 + 6 - u.1) % 6 = 1 ∨ (v.1 + 6 - u.1) % 6 = 2 ∨ (v.1 + 6 - u.1) % 6 = 3)))

private instance instDecidableRelCounterexampleDigraph8 :
    DecidableRel counterexampleDigraph8.Adj := fun u v ↦ by
  unfold counterexampleDigraph8
  dsimp only
  infer_instance

/-- Helper: for any `X : Finset (Fin 8)` with `#X < 5` and `s, t ∉ X`, `s` can reach `t` in
`counterexampleDigraph8` avoiding `X`. -/
private theorem reachableAvoiding_counterexampleDigraph8 {X : Finset (Fin 8)} (hX : #X < 5)
    {s t : Fin 8} (hs : s ∉ X) (ht : t ∉ X) :
    ReachableAvoiding (digraphQuiver counterexampleDigraph8) (X : Set (Fin 8)) s t := by
  by_cases hst : s = t
  · subst hst
    exact ReachableAvoiding.refl hs
  -- Case 1: `0 ∉ X` or `1 ∉ X` gives a 2-hop hub path `s → hub → t`!
  by_cases h0 : (0 : Fin 8) ∉ X
  · have hs0 : ReachableAvoiding (digraphQuiver counterexampleDigraph8) (X : Set (Fin 8)) s 0 := by
      by_cases heq : s = 0
      · subst heq; exact ReachableAvoiding.refl hs
      · exact (ReachableAvoiding.refl hs).tail ⟨⟨heq, Or.inr (Or.inl (by decide))⟩⟩ h0
    have h0t : ReachableAvoiding (digraphQuiver counterexampleDigraph8) (X : Set (Fin 8)) 0 t := by
      by_cases heq : 0 = t
      · subst heq; exact ReachableAvoiding.refl h0
      · exact (ReachableAvoiding.refl h0).tail ⟨⟨heq, Or.inl (by decide)⟩⟩ ht
    exact hs0.trans h0t
  by_cases h1 : (1 : Fin 8) ∉ X
  · have hs1 : ReachableAvoiding (digraphQuiver counterexampleDigraph8) (X : Set (Fin 8)) s 1 := by
      by_cases heq : s = 1
      · subst heq; exact ReachableAvoiding.refl hs
      · exact (ReachableAvoiding.refl hs).tail ⟨⟨heq, Or.inr (Or.inl (by decide))⟩⟩ h1
    have h1t : ReachableAvoiding (digraphQuiver counterexampleDigraph8) (X : Set (Fin 8)) 1 t := by
      by_cases heq : 1 = t
      · subst heq; exact ReachableAvoiding.refl h1
      · exact (ReachableAvoiding.refl h1).tail ⟨⟨heq, Or.inl (by decide)⟩⟩ ht
    exact hs1.trans h1t
  -- Case 2: Both `0 ∈ X` and `1 ∈ X`, so at most 2 vertices of `{2, 3, 4, 5, 6, 7}` lie in `X`!
  push Not at h0 h1
  have hXsub : ({0, 1} : Finset (Fin 8)) ⊆ X := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcard_rest : #(X \ {0, 1}) ≤ 2 := by
    have := Finset.card_sdiff_add_card_eq_card hXsub
    have h01 : #({0, 1} : Finset (Fin 8)) = 2 := by decide
    omega
  -- Helper: given any `u ∉ X` (`u.1 ≥ 2`), the next vertex among `{u+1, u+2, u+3}` (mod 6, shifted
  -- by +2) not in `X` exists because at most 2 vertices of `{2..7}` are in `X`!
  have hstep : ∀ u : Fin 8, u ∉ X →
      ∃ d ∈ ({1, 2, 3} : Finset ℕ),
        let w : Fin 8 := ⟨2 + (u.1 - 2 + d) % 6, by omega⟩
        w ∉ X ∧ counterexampleDigraph8.Adj u w := by
    intro u hu
    have hu2 : 2 ≤ u.1 := by
      by_contra hlt
      have : u = 0 ∨ u = 1 := by omega
      rcases this with rfl | rfl <;> exact hu (by assumption)
    let w1 : Fin 8 := ⟨2 + (u.1 - 2 + 1) % 6, by omega⟩
    let w2 : Fin 8 := ⟨2 + (u.1 - 2 + 2) % 6, by omega⟩
    let w3 : Fin 8 := ⟨2 + (u.1 - 2 + 3) % 6, by omega⟩
    have hadj_fn : ∀ d ∈ ({1, 2, 3} : Finset ℕ),
        counterexampleDigraph8.Adj u ⟨2 + (u.1 - 2 + d) % 6, by omega⟩ := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      refine ⟨?_, Or.inr (Or.inr ⟨hu2, by dsimp only; omega, ?_⟩)⟩
      · intro heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        rcases hd with rfl | rfl | rfl <;> omega
      · dsimp only
        rcases hd with rfl | rfl | rfl
        · left; omega
        · right; left; omega
        · right; right; omega
    by_cases hw1 : w1 ∉ X
    · exact ⟨1, by simp, hw1, hadj_fn 1 (by simp)⟩
    by_cases hw2 : w2 ∉ X
    · exact ⟨2, by simp, hw2, hadj_fn 2 (by simp)⟩
    by_cases hw3 : w3 ∉ X
    · exact ⟨3, by simp, hw3, hadj_fn 3 (by simp)⟩
    push Not at hw1 hw2 hw3
    -- All three distinct vertices `w1, w2, w3` lie in `X \ {0, 1}`,
    -- contradicting `#(X \ {0, 1}) ≤ 2`.
    have hsub3 : ({w1, w2, w3} : Finset (Fin 8)) ⊆ X \ {0, 1} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_sdiff]
      rcases hz with rfl | rfl | rfl
      · exact ⟨hw1, by simp [w1, Fin.ext_iff]; omega⟩
      · exact ⟨hw2, by simp [w2, Fin.ext_iff]; omega⟩
      · exact ⟨hw3, by simp [w3, Fin.ext_iff]; omega⟩
    have hne12 : w1 ≠ w2 := by intro h; have := congrArg Fin.val h; simp [w1, w2] at this; omega
    have hne13 : w1 ≠ w3 := by intro h; have := congrArg Fin.val h; simp [w1, w3] at this; omega
    have hne23 : w2 ≠ w3 := by intro h; have := congrArg Fin.val h; simp [w2, w3] at this; omega
    have hc3 : #({w1, w2, w3} : Finset (Fin 8)) = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
        Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
    have := Finset.card_le_card hsub3
    omega
  -- Prove reachability by strong induction on clockwise distance `dist u t = (t.1 + 6 - u.1) % 6`!
  suffices ∀ n : ℕ, ∀ u : Fin 8, u ∉ X → (t.1 + 6 - u.1) % 6 = n →
      ReachableAvoiding (digraphQuiver counterexampleDigraph8) (X : Set (Fin 8)) u t by
    exact this ((t.1 + 6 - s.1) % 6) s hs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu hdist
    have hu2 : 2 ≤ u.1 := by
      by_contra hlt
      have : u = 0 ∨ u = 1 := by omega
      rcases this with rfl | rfl <;> exact hu (by assumption)
    have ht2 : 2 ≤ t.1 := by
      by_contra hlt
      have : t = 0 ∨ t = 1 := by omega
      rcases this with rfl | rfl <;> exact ht (by assumption)
    by_cases hn0 : n = 0
    · have hut : u = t := Fin.ext (by omega)
      subst hut
      exact ReachableAvoiding.refl hu
    by_cases hn3 : n ≤ 3
    · have hadj : counterexampleDigraph8.Adj u t := by
        refine ⟨fun heq ↦ by subst heq; omega, Or.inr (Or.inr ⟨hu2, ht2, ?_⟩)⟩
        omega
      exact (ReachableAvoiding.refl hu).tail ⟨hadj⟩ ht
    · -- `n ∈ {4, 5}`: take one clockwise step `d ∈ {1, 2, 3}` to `w ∉ X`; its clockwise distance
      -- to `t` is `n - d < n`!
      obtain ⟨d, hd, hwX, hadj⟩ := hstep u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      let w : Fin 8 := ⟨2 + (u.1 - 2 + d) % 6, by omega⟩
      have hdist_w : (t.1 + 6 - w.1) % 6 = n - d := by
        simp only [w]
        rcases hd with rfl | rfl | rfl <;> omega
      have hlt_n : n - d < n := by rcases hd with rfl | rfl | rfl <;> omega
      exact ((ReachableAvoiding.refl hu).tail ⟨hadj⟩ hwX).trans (ih (n - d) hlt_n w hwX hdist_w)

/-- `counterexampleDigraph8` is `5`-strongly vertex-connected (`2f + 1 = 5` for `f = 2`). -/
theorem isStronglyVertexConnected_counterexampleDigraph8 :
    IsStronglyVertexConnected counterexampleDigraph8 5 := by
  rw [IsStronglyVertexConnected, TauCeti.isVertexStrong_def]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide, fun X hX s hs t ht ↦
    reachableAvoiding_counterexampleDigraph8 hX hs ht⟩

/-- In `counterexampleDigraph8 \ {0, 1}`, every vertex has strict in-degree `3 < 5` and closed
in-degree `4 < 5`. Hence **no** digraph `H` whose non-loop arcs are contained in
`counterexampleDigraph8` admits a nonempty `5`-co-root (neither strict nor closed) with respect to
`{0, 1}`. -/
theorem not_exists_nonempty_coRoot_counterexampleDigraph8 {H : Digraph (Fin 8)}
    (hsub : ∀ u v : Fin 8, u ≠ v → H.Adj u v → counterexampleDigraph8.Adj u v)
    (C : Finset (Fin 8)) (hC : C.Nonempty) :
    ¬ IsCoRoot H 5 {0, 1} C ∧ ¬ IsClosedCoRoot H 5 {0, 1} C := by
  classical
  have hclosed_deg : ∀ v : Fin 8, v ∉ ({0, 1} : Finset (Fin 8)) →
      #(Finset.univ.filter fun u : Fin 8 ↦
        u ∉ ({0, 1} : Finset (Fin 8)) ∧ (u = v ∨ counterexampleDigraph8.Adj u v)) ≤ 4 := by
    intro v hv
    fin_cases v
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  obtain ⟨v, hvC⟩ := hC
  constructor
  · intro hco
    have hvB : v ∉ ({0, 1} : Finset (Fin 8)) := Finset.disjoint_left.mp hco.1 hvC
    have hdeg := ((isCoRoot_iff_inDegree H 5 {0, 1} C).mp hco).2 v hvC
    have hle : #(Finset.univ.filter fun u : Fin 8 ↦
        u ∉ ({0, 1} : Finset (Fin 8)) ∧ u ≠ v ∧ H.Adj u v) ≤
        #(Finset.univ.filter fun u : Fin 8 ↦
        u ∉ ({0, 1} : Finset (Fin 8)) ∧ (u = v ∨ counterexampleDigraph8.Adj u v)) := by
      refine Finset.card_le_card fun u hu ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨hu.1, Or.inr (hsub u v hu.2.1 hu.2.2)⟩
    have h4 := hclosed_deg v hvB
    omega
  · intro hcl
    have hvB : v ∉ ({0, 1} : Finset (Fin 8)) := Finset.disjoint_left.mp hcl.1 hvC
    have hdeg := card_inNeighbors_of_isClosedCoRoot hcl hvC
    have hle : #(Finset.univ.filter fun u : Fin 8 ↦
        u ∉ ({0, 1} : Finset (Fin 8)) ∧ (u = v ∨ H.Adj u v)) ≤
        #(Finset.univ.filter fun u : Fin 8 ↦
        u ∉ ({0, 1} : Finset (Fin 8)) ∧ (u = v ∨ counterexampleDigraph8.Adj u v)) := by
      refine Finset.card_le_card fun u hu ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rcases hu.2 with rfl | hadj
      · exact ⟨hu.1, Or.inl rfl⟩
      · by_cases huv : u = v
        · exact ⟨hu.1, Or.inl huv⟩
        · exact ⟨hu.1, Or.inr (hsub u v huv hadj)⟩
    have h4 := hclosed_deg v hvB
    omega

end Papers.arxiv_2310_12615
