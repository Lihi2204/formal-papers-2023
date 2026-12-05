module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hartnick, Merlin Incerti-Medici,
   "Automorphisms of self-similar trees", arXiv:2312.03334, https://arxiv.org/abs/2312.03334.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Papers.arxiv_2312_03334.Automata
public import Papers.arxiv_2312_03334.Covering
public import Papers.arxiv_2312_03334.Portraits

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Infix
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order

/-!
# Topology and Rigid Stabilizers of Automorphisms of Path Language Trees

Formalization under standard Lean axioms of Remark `\label{IsoTrees}` (Section 5.1) and the
pointwise convergence topology, rigid stabilizers, infinite products, and portrait formulas of
Section 5.2 (Proposition `\label{RigidStab}`, Lemma `\label{RistPortrait}`, and Corollary
`\label{PortraitInfProd}`) of Tobias Hartnick and Merlin Incerti-Medici, *Automorphisms of
self-similar trees* (`arXiv:2312.03334`).

## Main declarations

* `mem_inducedSubgraph_pathLanguageTree_iff`, `append_mem_language_iff_mem_reachableClosure`,
  `subtreeEquivReachableClosure`, `subtreeEquivReachableClosure_obj_val`,
  `subtreeEquivReachableClosure_symm_obj_append`:
  identification of the rooted subtree `T_v` of `PathLanguageTree A` with the path language tree
  of the reachable closure `A[q(v)]`.
* `LevelVertex`, `instFiniteLevelVertex`, `length_aut_obj`, `rootedAutTopology`,
  `instTopologicalSpaceRootedAutPathLanguageTree`, `isInducing_rootedAut_obj`,
  `instT2SpaceRootedAutPathLanguageTree`, `instIsTopologicalGroupRootedAutPathLanguageTree`,
  `instCompactSpaceRootedAutPathLanguageTree`, `tendsto_rootedAut_iff`:
  level-`n` vertices, level preservation, and the compact Hausdorff topological group structure
  of pointwise convergence on `RootedAut (PathLanguageTree A)`.
* `vertexStab`, `ristVertex`, `ristVertex_le_vertexStab`, `ristVertex_commute_of_incomparable`,
  `ristLevel`, `mem_ristLevel_iff`, `ristLevel_zero`, `ristLevel_antitone`, `isOpen_ristLevel`,
  `isClosed_ristLevel`, `instNormalRistLevel`, `ristLevelMulEquivProd`, `iInf_ristLevel_eq_bot`,
  `partialProdRist`, `infProdRist`, `infProdRist_obj_eq`, `tendsto_partialProdRist`:
  vertex stabilizers, rigid vertex stabilizers `Rist(v)`, rigid level stabilizers `Rist(n)`,
  openness/closedness, normality, direct-product decomposition, trivial intersection, and
  convergent infinite products.
* `portraitOfAut_of_mem_ristLevel_lt`, `portraitOfAut_mul_of_mem_ristLevel_lt`,
  `portraitOfAut_mul_of_mem_ristLevel_eq`, `portraitOfAut_infProdRist`,
  `portraitOfAut_infProdRist_eq_comp`:
  portrait formulas for products with elements of `Rist(n)` and for infinite products.

## Source correspondence

* Section 5.1:
  - Remark `\label{IsoTrees}`: `mem_inducedSubgraph_pathLanguageTree_iff`,
    `append_mem_language_iff_mem_reachableClosure`, `subtreeEquivReachableClosure`.
* Section 5.2 (Rigid stabilizers):
  - Definition (`\Aut(T)_v`, `\Rist(v)`, `\Rist(n)`): `vertexStab`, `ristVertex`, `ristLevel`.
  - Proposition `\label{RigidStab}` (i)–(iv): `ristLevel_zero`, `ristLevel_antitone`,
    `instNormalRistLevel`, `ristLevelMulEquivProd`, `iInf_ristLevel_eq_bot`, `partialProdRist`,
    `infProdRist`, `infProdRist_obj_eq`, `tendsto_partialProdRist`.
  - Lemma `\label{RistPortrait}`: `portraitOfAut_of_mem_ristLevel_lt`,
    `portraitOfAut_mul_of_mem_ristLevel_lt`, `portraitOfAut_mul_of_mem_ristLevel_eq`.
  - Corollary `\label{PortraitInfProd}`: `portraitOfAut_infProdRist`,
    `portraitOfAut_infProdRist_eq_comp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_03334

universe u v

section

variable {Q : Type u} {Alph : Type v}

/-! ### Helper lemmas on `PathLanguageTree` and automorphisms -/

private theorem inv_obj_obj {A : PartialDFA Q Alph} (g : RootedAut (PathLanguageTree A))
    (v : PathLanguageTree A) : g⁻¹.obj (g.obj v) = v :=
  g.symm_apply_apply v

private theorem obj_inv_obj {A : PartialDFA Q Alph} (g : RootedAut (PathLanguageTree A))
    (v : PathLanguageTree A) : g.obj (g⁻¹.obj v) = v :=
  g.apply_symm_apply v

/-- Two automorphisms of `PathLanguageTree A` with the same vertex action are equal. -/
theorem rootedAut_ext_obj {A : PartialDFA Q Alph}
    {g₁ g₂ : RootedAut (PathLanguageTree A)}
    (h : ∀ v : PathLanguageTree A, g₁.obj v = g₂.obj v) : g₁ = g₂ := by
  apply RootedIso.toRootedHom_injective
  refine RootedHom.ext' h fun u v _ ↦ ?_
  exact ((isTree_pathLanguageTree A).hom_subsingleton (g₁.obj u) (g₁.obj v)).elim _ _

/-- Automorphisms of `PathLanguageTree A` preserve word length (tree level). -/
theorem length_aut_obj (A : PartialDFA Q Alph) (g : RootedAut (PathLanguageTree A))
    (v : PathLanguageTree A) : (g.obj v).1.length = v.1.length := by
  rw [← portraitOfAut_apply_word A g v, Portrait.length_evalWord]

/-! ### 1. Subtree identification with reachable closure (`Remark \label{IsoTrees}`) -/

private theorem step_reachableClosure_none (A : PartialDFA Q Alph) (q : Q)
    (s : { q' : Q // A.IsReachable q q' }) (a : Alph) (h : A.step s.1 a = none) :
    (A.reachableClosure q).step s a = none := by
  change (match h' : A.step s.1 a with
    | none => (none : Option { q' : Q // A.IsReachable q q' })
    | some q'' => some ⟨q'', A.isReachable_trans s.2 ⟨[a], by simpa using h'⟩⟩) = none
  split
  · rfl
  · rename_i q'' h'; cases (h.symm.trans h')

private theorem step_reachableClosure_some (A : PartialDFA Q Alph) (q : Q)
    (s : { q' : Q // A.IsReachable q q' }) (a : Alph) (q'' : Q) (h : A.step s.1 a = some q'') :
    ∃ hr : A.IsReachable q q'', (A.reachableClosure q).step s a = some ⟨q'', hr⟩ := by
  refine ⟨A.isReachable_trans s.2 ⟨[a], by simpa using h⟩, ?_⟩
  change (match h' : A.step s.1 a with
    | none => (none : Option { q' : Q // A.IsReachable q q' })
    | some q₁ => some ⟨q₁, A.isReachable_trans s.2 ⟨[a], by simpa using h'⟩⟩) = _
  split
  · rename_i h'; cases (h.symm.trans h')
  · rename_i q₁ h'
    obtain rfl : q₁ = q'' := Option.some.inj (h'.symm.trans h)
    rfl

private theorem map_eval?_reachableClosure_aux (A : PartialDFA Q Alph) (q : Q)
    (s : { q' : Q // A.IsReachable q q' }) (w : List Alph) :
    ((A.reachableClosure q).eval? s w).map Subtype.val = A.eval? s.1 w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    rw [PartialDFA.eval?_cons, PartialDFA.eval?_cons]
    cases h : A.step s.1 a with
    | none =>
      rw [step_reachableClosure_none A q s a h]
      rfl
    | some q'' =>
      obtain ⟨hr, hstep⟩ := step_reachableClosure_some A q s a q'' h
      rw [hstep]
      exact ih ⟨q'', hr⟩

/-- A vertex `w` lies in the induced subtree rooted at `u` in `PathLanguageTree A` if and only
if the word `u.1` is a prefix of `w.1`. -/
theorem mem_inducedSubgraph_pathLanguageTree_iff (A : PartialDFA Q Alph)
    (u w : PathLanguageTree A) :
    Nonempty (Quiver.Path u w) ↔ u.1 <+: w.1 := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact List.prefix_refl u.1
    | cons _ e ih => exact ih.trans ⟨[e.1], e.2.symm⟩
  · rintro ⟨t, ht⟩
    induction t using List.reverseRecOn generalizing w with
    | nil =>
      have hw : u = w := Subtype.ext (by simpa using ht)
      subst hw
      exact ⟨.nil⟩
    | append_singleton t a ih =>
      have ht' : (u.1 ++ t) ++ [a] = w.1 := by simpa [List.append_assoc] using ht
      have hut_lang : u.1 ++ t ∈ A.language := A.prefix_mem_language (ht' ▸ w.2)
      obtain ⟨p⟩ := ih ⟨u.1 ++ t, hut_lang⟩ rfl
      exact ⟨p.cons ⟨a, ht'.symm⟩⟩

/-- An automorphism of `PathLanguageTree A` preserves the prefix relation on vertices. -/
theorem prefix_aut_obj_iff {A : PartialDFA Q Alph} (g : RootedAut (PathLanguageTree A))
    (u w : PathLanguageTree A) :
    (g.obj u).1 <+: (g.obj w).1 ↔ u.1 <+: w.1 := by
  rw [← mem_inducedSubgraph_pathLanguageTree_iff A, ← mem_inducedSubgraph_pathLanguageTree_iff A]
  refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨p⟩ ↦ ⟨g.toPrefunctor.mapPath p⟩⟩
  exact ⟨(g.symm.toPrefunctor.mapPath p).cast (g.symm_apply_apply u) (g.symm_apply_apply w)⟩

/-- Concatenation `v ++ w` is accepted by `A` if and only if `w` is accepted by the reachable
closure `A[q(v)]`. -/
theorem append_mem_language_iff_mem_reachableClosure (A : PartialDFA Q Alph)
    (v : PathLanguageTree A) (w : List Alph) :
    v.1 ++ w ∈ A.language ↔ w ∈ (A.reachableClosure (A.stateReached v.1 v.2)).language := by
  rw [PartialDFA.mem_language_iff, PartialDFA.mem_language_iff, PartialDFA.eval?_append,
    PartialDFA.eval?_eq_some_stateReached A v.1 v.2,
    ← Option.isSome_map (f := Subtype.val), map_eval?_reachableClosure_aux]
  rfl

private theorem prefix_append_drop {u w : List Alph} (h : u <+: w) :
    u ++ w.drop u.length = w := by
  obtain ⟨t, rfl⟩ := h
  simp

private theorem eq_of_prefix_of_length_eq {u w : List Alph} (h : u <+: w)
    (hlen : u.length = w.length) : u = w := by
  obtain ⟨t, rfl⟩ := h
  simp only [List.length_append] at hlen
  have ht : t.length = 0 := by omega
  have htnil : t = [] := List.length_eq_zero_iff.mp ht
  simp [htnil]

/-- Canonical rooted tree isomorphism `ι_v : T_{A[q(v)]} ≃rq T_v` identifying the path language
tree of the reachable closure `A[q(v)]` with the induced subtree of `PathLanguageTree A` rooted
at `v`, sending `w ↦ v ++ w`. -/
def subtreeEquivReachableClosure (A : PartialDFA Q Alph) (v : PathLanguageTree A) :
    PathLanguageTree (A.reachableClosure (A.stateReached v.1 v.2)) ≃rq
      (PathLanguageTree A).inducedSubgraph v where
  toRootedHom :=
    { toPrefunctor :=
        { obj := fun w ↦
            ⟨⟨v.1 ++ w.1, (append_mem_language_iff_mem_reachableClosure A v w.1).mpr w.2⟩,
              (mem_inducedSubgraph_pathLanguageTree_iff A v _).mpr ⟨w.1, rfl⟩⟩
          map := fun e ↦ ⟨e.1, by simp [e.2, List.append_assoc]⟩ }
      map_root := Subtype.ext (Subtype.ext (List.append_nil v.1)) }
  invRootedHom :=
    { toPrefunctor :=
        { obj := fun x ↦
            ⟨x.1.1.drop v.1.length,
              (append_mem_language_iff_mem_reachableClosure A v _).mp (by
                have hpx : v.1 <+: x.1.1 :=
                  (mem_inducedSubgraph_pathLanguageTree_iff A v x.1).mp x.2
                rw [prefix_append_drop hpx]
                exact x.1.2)⟩
          map := fun {x y} e ↦
            ⟨e.1, by
              dsimp only
              have hpx : v.1 <+: x.1.1 :=
                (mem_inducedSubgraph_pathLanguageTree_iff A v x.1).mp x.2
              have hy : y.1.1 = v.1 ++ (x.1.1.drop v.1.length ++ [e.1]) := by
                rw [← List.append_assoc, prefix_append_drop hpx]
                exact e.2
              exact (congrArg (List.drop v.1.length) hy).trans List.drop_left⟩ }
      map_root := Subtype.ext List.drop_length }
  left_inv := RootedHom.ext'
    (fun w ↦ Subtype.ext List.drop_left)
    (fun u w _ ↦ ((isTree_pathLanguageTree _).hom_subsingleton _ _).elim _ _)
  right_inv := RootedHom.ext'
    (fun x ↦ Subtype.ext (Subtype.ext
      (prefix_append_drop ((mem_inducedSubgraph_pathLanguageTree_iff A v x.1).mp x.2))))
    (fun x y _ ↦
      (((isTree_pathLanguageTree A).inducedSubgraph v).hom_subsingleton _ _).elim _ _)

@[simp]
theorem subtreeEquivReachableClosure_obj_val (A : PartialDFA Q Alph) (v : PathLanguageTree A)
    (w : PathLanguageTree (A.reachableClosure (A.stateReached v.1 v.2))) :
    ((subtreeEquivReachableClosure A v).obj w).1.1 = v.1 ++ w.1 := by
  unfold subtreeEquivReachableClosure
  rfl

@[simp]
theorem subtreeEquivReachableClosure_symm_obj_append (A : PartialDFA Q Alph)
    (v : PathLanguageTree A) (u : List Alph) (hu : v.1 ++ u ∈ A.language)
    (hp : Nonempty (Quiver.Path v ⟨v.1 ++ u, hu⟩)) :
    ((subtreeEquivReachableClosure A v).symm.obj ⟨⟨v.1 ++ u, hu⟩, hp⟩).1 = u :=
  List.drop_left

/-! ### 2. Pointwise convergence topology on `RootedAut (PathLanguageTree A)` -/

/-- The level-`n` vertices `V(T)_n` of `PathLanguageTree A`, consisting of accepted words of
length `n`. -/
abbrev LevelVertex (A : PartialDFA Q Alph) (n : ℕ) : Type v :=
  { v : PathLanguageTree A // v.1.length = n }

/-- When the alphabet `Alph` is finite, every level `LevelVertex A n` is finite. -/
instance instFiniteLevelVertex (A : PartialDFA Q Alph) [Finite Alph] (n : ℕ) :
    Finite (LevelVertex A n) := by
  refine Finite.of_injective
    (fun (v : LevelVertex A n) (i : Fin n) ↦ v.1.1[i.1]'(Nat.lt_of_lt_of_eq i.2 v.2.symm)) ?_
  intro u w h
  apply Subtype.ext
  apply Subtype.ext
  refine List.ext_get (u.2.trans w.2.symm) fun i hi₁ hi₂ ↦ ?_
  exact congrFun h ⟨i, u.2 ▸ hi₁⟩

/-- The topology of pointwise convergence on `RootedAut (PathLanguageTree A)`, induced by the
vertex action `g ↦ g.obj` into the product of discrete copies of `PathLanguageTree A`. -/
@[expose, instance_reducible]
def rootedAutTopology (A : PartialDFA Q Alph) :
    TopologicalSpace (RootedAut (PathLanguageTree A)) :=
  TopologicalSpace.induced (fun g : RootedAut (PathLanguageTree A) ↦ g.obj)
    (@Pi.topologicalSpace _ _ (fun _ ↦ ⊥))

/-- Pointwise convergence topology on `RootedAut (PathLanguageTree A)`. -/
instance instTopologicalSpaceRootedAutPathLanguageTree (A : PartialDFA Q Alph) :
    TopologicalSpace (RootedAut (PathLanguageTree A)) :=
  rootedAutTopology A

/-- The vertex action `g ↦ g.obj` is inducing into the product of discrete vertex spaces. -/
theorem isInducing_rootedAut_obj (A : PartialDFA Q Alph) :
    @Topology.IsInducing (RootedAut (PathLanguageTree A))
      (PathLanguageTree A → PathLanguageTree A) _
      (@Pi.topologicalSpace _ _ (fun _ ↦ ⊥))
      (fun g ↦ g.obj) :=
  @Topology.IsInducing.mk _ _ _ (@Pi.topologicalSpace _ _ (fun _ ↦ ⊥)) _ rfl

/-- Convergence in `RootedAut (PathLanguageTree A)` is eventual pointwise equality on every
vertex. -/
theorem tendsto_rootedAut_iff {A : PartialDFA Q Alph} {ι : Type*} {l : Filter ι}
    {f : ι → RootedAut (PathLanguageTree A)} {g : RootedAut (PathLanguageTree A)} :
    Filter.Tendsto f l (nhds g) ↔
      ∀ v : PathLanguageTree A, ∀ᶠ i in l, (f i).obj v = g.obj v := by
  let : TopologicalSpace (PathLanguageTree A) := ⊥
  have : DiscreteTopology (PathLanguageTree A) := ⟨rfl⟩
  rw [(isInducing_rootedAut_obj A).tendsto_nhds_iff, tendsto_pi_nhds]
  simp [nhds_discrete, Filter.tendsto_pure]

/-- `RootedAut (PathLanguageTree A)` is a Hausdorff (`T2`) topological space. -/
instance instT2SpaceRootedAutPathLanguageTree (A : PartialDFA Q Alph) :
    T2Space (RootedAut (PathLanguageTree A)) := by
  let : TopologicalSpace (PathLanguageTree A) := ⊥
  have : DiscreteTopology (PathLanguageTree A) := ⟨rfl⟩
  have hemb : Topology.IsEmbedding (fun g : RootedAut (PathLanguageTree A) ↦ g.obj) :=
    ⟨isInducing_rootedAut_obj A, fun _ _ h ↦ rootedAut_ext_obj (congrFun h)⟩
  exact hemb.t2Space

/-- `RootedAut (PathLanguageTree A)` is a topological group under the pointwise convergence
topology. -/
instance instIsTopologicalGroupRootedAutPathLanguageTree (A : PartialDFA Q Alph) :
    IsTopologicalGroup (RootedAut (PathLanguageTree A)) where
  continuous_mul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨g₁, g₂⟩
    rw [ContinuousAt, tendsto_rootedAut_iff]
    intro v
    have h2 : ∀ᶠ p : RootedAut (PathLanguageTree A) × RootedAut (PathLanguageTree A) in
        nhds (g₁, g₂), p.2.obj v = g₂.obj v :=
      (tendsto_rootedAut_iff.mp continuous_snd.continuousAt) v
    have h1 : ∀ᶠ p : RootedAut (PathLanguageTree A) × RootedAut (PathLanguageTree A) in
        nhds (g₁, g₂), p.1.obj (g₂.obj v) = g₁.obj (g₂.obj v) :=
      (tendsto_rootedAut_iff.mp continuous_fst.continuousAt) (g₂.obj v)
    filter_upwards [h1, h2] with p hp1 hp2
    change p.1.obj (p.2.obj v) = g₁.obj (g₂.obj v)
    rw [hp2, hp1]
  continuous_inv := by
    rw [continuous_iff_continuousAt]
    intro g
    rw [ContinuousAt, tendsto_rootedAut_iff]
    intro v
    have h : ∀ᶠ h : RootedAut (PathLanguageTree A) in nhds g,
        h.obj (g⁻¹.obj v) = g.obj (g⁻¹.obj v) :=
      (tendsto_rootedAut_iff.mp continuous_id.continuousAt) (g⁻¹.obj v)
    filter_upwards [h] with h hh
    have hv : h.obj (g⁻¹.obj v) = v := hh.trans (obj_inv_obj g v)
    calc
      h⁻¹.obj v = h⁻¹.obj (h.obj (g⁻¹.obj v)) := congrArg h⁻¹.obj hv.symm
      _ = g⁻¹.obj v := inv_obj_obj h (g⁻¹.obj v)

private theorem rootedAut_levelEmbed_isInducing (A : PartialDFA Q Alph) :
    @Topology.IsInducing (RootedAut (PathLanguageTree A))
      (∀ v : PathLanguageTree A, LevelVertex A v.1.length) _
      (@Pi.topologicalSpace _ _ (fun _ ↦ ⊥))
      (fun g v ↦ ⟨g.obj v, length_aut_obj A g v⟩) := by
  refine @Topology.IsInducing.mk _ _ _ (@Pi.topologicalSpace _ _ (fun _ ↦ ⊥)) _ ?_
  change TopologicalSpace.induced (fun g : RootedAut (PathLanguageTree A) ↦ g.obj)
      (@Pi.topologicalSpace _ _ (fun _ ↦ ⊥)) =
    TopologicalSpace.induced (fun (g : RootedAut (PathLanguageTree A)) v ↦
      (⟨g.obj v, length_aut_obj A g v⟩ : LevelVertex A v.1.length))
      (@Pi.topologicalSpace _ _ (fun _ ↦ ⊥))
  simp only [Pi.topologicalSpace, induced_iInf, induced_compose]
  refine iInf_congr fun v ↦ ?_
  have hsub : TopologicalSpace.induced
      (Subtype.val : LevelVertex A v.1.length → PathLanguageTree A) ⊥ = ⊥ :=
    eq_bot_iff.mpr fun s _ ↦ ⟨Subtype.val '' s, trivial, Subtype.val_injective.preimage_image s⟩
  calc
    TopologicalSpace.induced (fun g : RootedAut (PathLanguageTree A) ↦ g.obj v) ⊥
        = TopologicalSpace.induced (fun g : RootedAut (PathLanguageTree A) ↦
            (⟨g.obj v, length_aut_obj A g v⟩ : LevelVertex A v.1.length))
          (TopologicalSpace.induced
            (Subtype.val : LevelVertex A v.1.length → PathLanguageTree A) ⊥) := by
          rw [induced_compose]; rfl
    _ = TopologicalSpace.induced (fun g : RootedAut (PathLanguageTree A) ↦
            (⟨g.obj v, length_aut_obj A g v⟩ : LevelVertex A v.1.length)) ⊥ := by
          rw [hsub]

/-- When `Alph` is finite, `RootedAut (PathLanguageTree A)` is compact (in fact profinite). -/
instance instCompactSpaceRootedAutPathLanguageTree (A : PartialDFA Q Alph) [Finite Alph] :
    CompactSpace (RootedAut (PathLanguageTree A)) := by
  let : ∀ n : ℕ, TopologicalSpace (LevelVertex A n) := fun _ ↦ ⊥
  have : ∀ n : ℕ, DiscreteTopology (LevelVertex A n) := fun _ ↦ ⟨rfl⟩
  let Target := ∀ v : PathLanguageTree A, LevelVertex A v.1.length
  let embed : RootedAut (PathLanguageTree A) → Target :=
    fun g v ↦ ⟨g.obj v, length_aut_obj A g v⟩
  have hind : Topology.IsInducing embed := rootedAut_levelEmbed_isInducing A
  have hinj : Function.Injective embed := fun g₁ g₂ h ↦
    rootedAut_ext_obj fun v ↦ congrArg Subtype.val (congrFun h v)
  have hclosed : IsClosed (Set.range embed) := by
    let S₁ : Set Target :=
      ⋂ u : PathLanguageTree A, ⋂ v : PathLanguageTree A, ⋂ _ : Nonempty (u ⟶ v),
        { f : Target | Nonempty ((f u).1 ⟶ (f v).1) }
    let S₂ : Set Target :=
      ⋂ n : ℕ, ⋂ u : LevelVertex A n, ⋂ v : LevelVertex A n,
        { f : Target | (f u.1).1 = (f v.1).1 → u = v }
    have hrange : Set.range embed = S₁ ∩ S₂ := by
      ext f
      simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, S₁, S₂]
      refine ⟨?_, ?_⟩
      · rintro ⟨g, rfl⟩
        refine ⟨fun u v ⟨e⟩ ↦ ⟨g.map e⟩,
          fun n u v huv ↦ Subtype.ext (g.obj_bijective.injective huv)⟩
      · rintro ⟨hedge, hlevel_inj⟩
        have hroot : (f (PathLanguageTree A).root).1 = (PathLanguageTree A).root :=
          Subtype.ext (List.length_eq_zero_iff.mp (f (PathLanguageTree A).root).2)
        have hobj_inj : Function.Injective (fun v : PathLanguageTree A ↦ (f v).1) := by
          intro u v huv
          dsimp only at huv
          have hlen : u.1.length = v.1.length := by
            have hu := (f u).2
            have hv := (f v).2
            rw [huv] at hu
            exact hu.symm.trans hv
          exact congrArg Subtype.val
            (hlevel_inj u.1.length ⟨u, rfl⟩ ⟨v, hlen.symm⟩ huv)
        have hlevel_bij : ∀ n : ℕ, Function.Bijective
            (fun u : LevelVertex A n ↦ (⟨(f u.1).1, (f u.1).2.trans u.2⟩ : LevelVertex A n)) :=
          fun n ↦ Finite.injective_iff_bijective.mp fun u v h ↦
            hlevel_inj n u v (congrArg Subtype.val h)
        let gHom : PathLanguageTree A →rq PathLanguageTree A :=
          { toPrefunctor :=
              { obj := fun v ↦ (f v).1
                map := fun {u v} e ↦ Classical.choice (hedge u v ⟨e⟩) }
            map_root := hroot }
        have hstar_bij : ∀ u : PathLanguageTree A,
            Function.Bijective (gHom.toPrefunctor.star u) := by
          intro u
          refine ⟨?_, ?_⟩
          · rintro ⟨w₁, e₁⟩ ⟨w₂, e₂⟩ h
            obtain ⟨hw, _⟩ := Sigma.mk.inj_iff.mp h
            obtain rfl : w₁ = w₂ := hobj_inj hw
            exact Sigma.ext rfl (heq_of_eq
              (((isTree_pathLanguageTree A).hom_subsingleton u w₁).elim _ _))
          · rintro ⟨w', a, hw'⟩
            have hw'_len : w'.1.length = u.1.length + 1 := by
              rw [hw', List.length_append, List.length_singleton, (f u).2]
            obtain ⟨⟨y, hy_len⟩, hy_eq⟩ := (hlevel_bij (u.1.length + 1)).2 ⟨w', hw'_len⟩
            have hfy : (f y).1 = w' := congrArg Subtype.val hy_eq
            have hy_ne : y.1 ≠ [] := fun hnil ↦ by simp [hnil] at hy_len
            let x_word := y.1.dropLast
            let b := y.1.getLast hy_ne
            have hy_decomp : y.1 = x_word ++ [b] := (List.dropLast_append_getLast hy_ne).symm
            have hx_lang : x_word ∈ A.language := A.prefix_mem_language (hy_decomp ▸ y.2)
            let x : PathLanguageTree A := ⟨x_word, hx_lang⟩
            have hxy : Nonempty (x ⟶ y) := ⟨⟨b, hy_decomp⟩⟩
            obtain ⟨e_xy⟩ := hedge x y hxy
            have hfx_eq : (f x).1 = (f u).1 := by
              have hcat : (f x).1.1 ++ [e_xy.1] = (f u).1.1 ++ [a] :=
                e_xy.2.symm.trans (hfy.symm ▸ hw')
              have hlen_fx : (f x).1.1.length = (f u).1.1.length := by
                have h1 := congrArg List.length hcat
                simp only [List.length_append, List.length_singleton,
                  Nat.add_right_cancel_iff] at h1
                exact h1
              exact Subtype.ext (List.append_inj_left hcat hlen_fx)
            have hxu : x = u := hobj_inj hfx_eq
            subst hxu
            refine ⟨⟨y, ⟨b, hy_decomp⟩⟩, Sigma.ext hfy ?_⟩
            cases hfy
            exact heq_of_eq (((isTree_pathLanguageTree A).hom_subsingleton _ _).elim _ _)
        have hcov : IsCovering gHom :=
          (isCovering_iff_star_bijective_of_isConnected gHom
            (isTree_pathLanguageTree A).isConnected).mpr hstar_bij
        refine ⟨rootedIsoOfCoveringToTree (isTree_pathLanguageTree A).isConnected
          (isTree_pathLanguageTree A) hcov, ?_⟩
        funext v
        exact Subtype.ext rfl
    rw [hrange]
    refine IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ ?_
      have hcont : Continuous (fun f : Target ↦ (f u, f v)) :=
        (continuous_apply u).prodMk (continuous_apply v)
      exact (isClosed_discrete { p : LevelVertex A u.1.length × LevelVertex A v.1.length |
        Nonempty (p.1.1 ⟶ p.2.1) }).preimage hcont
    · refine isClosed_iInter fun n ↦ isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ ?_
      have hcont : Continuous (fun f : Target ↦ (f u.1, f v.1)) :=
        (continuous_apply u.1).prodMk (continuous_apply v.1)
      exact (isClosed_discrete { p : LevelVertex A u.1.1.length × LevelVertex A v.1.1.length |
        p.1.1 = p.2.1 → u = v }).preimage hcont
  have hce : Topology.IsClosedEmbedding embed := ⟨⟨hind, hinj⟩, hclosed⟩
  exact hce.compactSpace

/-! ### 3. Rigid stabilizers and `Proposition \label{RigidStab}` (Section 5.2) -/

/-- The vertex stabilizer `Aut(T)_v` of a vertex `v` of `PathLanguageTree A`. -/
def vertexStab (A : PartialDFA Q Alph) (v : PathLanguageTree A) :
    Subgroup (RootedAut (PathLanguageTree A)) where
  carrier := { g | g.obj v = v }
  one_mem' := rfl
  mul_mem' {g h} hg hh := by change g.obj (h.obj v) = v; rw [hh, hg]
  inv_mem' {g} hg :=
    (congrArg g⁻¹.obj (hg : g.obj v = v).symm).trans (inv_obj_obj g v)

@[simp]
theorem mem_vertexStab_iff (A : PartialDFA Q Alph) (v : PathLanguageTree A)
    (g : RootedAut (PathLanguageTree A)) :
    g ∈ vertexStab A v ↔ g.obj v = v :=
  Iff.rfl

/-- The rigid vertex stabilizer `Rist(v)` of a vertex `v` of `PathLanguageTree A`, consisting of
all automorphisms acting as the identity outside the subtree `T_v`. -/
def ristVertex (A : PartialDFA Q Alph) (v : PathLanguageTree A) :
    Subgroup (RootedAut (PathLanguageTree A)) where
  carrier := { g | ∀ w : PathLanguageTree A, ¬ (v.1 <+: w.1) → g.obj w = w }
  one_mem' _ _ := rfl
  mul_mem' {g h} hg hh w hw := by change g.obj (h.obj w) = w; rw [hh w hw, hg w hw]
  inv_mem' {g} hg w hw :=
    (congrArg g⁻¹.obj (hg w hw).symm).trans (inv_obj_obj g w)

@[simp]
theorem mem_ristVertex_iff (A : PartialDFA Q Alph) (v : PathLanguageTree A)
    (g : RootedAut (PathLanguageTree A)) :
    g ∈ ristVertex A v ↔ ∀ w : PathLanguageTree A, ¬ (v.1 <+: w.1) → g.obj w = w :=
  Iff.rfl

/-- Every element of the rigid stabilizer `Rist(v)` fixes the vertex `v` itself. -/
theorem ristVertex_le_vertexStab (A : PartialDFA Q Alph) (v : PathLanguageTree A) :
    ristVertex A v ≤ vertexStab A v := by
  intro g hg
  change g.obj v = v
  by_contra hne
  have hnot : ¬ (v.1 <+: (g.obj v).1) := fun hp ↦
    hne (Subtype.ext (eq_of_prefix_of_length_eq hp (length_aut_obj A g v).symm).symm)
  exact hne (g.obj_bijective.injective (hg (g.obj v) hnot))

/-- Elements of `Rist(v)` preserve membership in the subtree `T_v`. -/
theorem prefix_of_mem_ristVertex {A : PartialDFA Q Alph} {v : PathLanguageTree A}
    {g : RootedAut (PathLanguageTree A)} (hg : g ∈ ristVertex A v) (w : PathLanguageTree A) :
    v.1 <+: (g.obj w).1 ↔ v.1 <+: w.1 := by
  have hgv : g.obj v = v := ristVertex_le_vertexStab A v hg
  simpa [hgv] using prefix_aut_obj_iff g v w

private theorem not_prefix_and_prefix_of_incomparable {u v w : List Alph}
    (huv : ¬ u <+: v) (hvu : ¬ v <+: u) (huw : u <+: w) (hvw : v <+: w) : False := by
  rcases List.prefix_or_prefix_of_prefix huw hvw with h | h
  · exact huv h
  · exact hvu h

/-- Elements of rigid stabilizers at incomparable vertices commute. -/
theorem ristVertex_commute_of_incomparable {A : PartialDFA Q Alph}
    {u v : PathLanguageTree A} (huv : ¬ u.1 <+: v.1) (hvu : ¬ v.1 <+: u.1)
    {g h : RootedAut (PathLanguageTree A)}
    (hg : g ∈ ristVertex A u) (hh : h ∈ ristVertex A v) : g * h = h * g := by
  refine rootedAut_ext_obj fun w ↦ ?_
  change g.obj (h.obj w) = h.obj (g.obj w)
  by_cases huw : u.1 <+: w.1
  · have hvw : ¬ v.1 <+: w.1 := fun hvw ↦ not_prefix_and_prefix_of_incomparable huv hvu huw hvw
    have hvgw : ¬ v.1 <+: (g.obj w).1 := fun hvgw ↦
      not_prefix_and_prefix_of_incomparable huv hvu ((prefix_of_mem_ristVertex hg w).mpr huw) hvgw
    rw [hh w hvw, hh (g.obj w) hvgw]
  · by_cases hvw : v.1 <+: w.1
    · have huhw : ¬ u.1 <+: (h.obj w).1 := fun huhw ↦
        not_prefix_and_prefix_of_incomparable huv hvu huhw ((prefix_of_mem_ristVertex hh w).mpr hvw)
      rw [hg w huw, hg (h.obj w) huhw]
    · rw [hh w hvw, hg w huw, hh w hvw]

/-- The `n`-th rigid level stabilizer `Rist(n) = ⟨Rist(v) | v ∈ V(T)_n⟩`. -/
def ristLevel (A : PartialDFA Q Alph) (n : ℕ) :
    Subgroup (RootedAut (PathLanguageTree A)) :=
  ⨆ v : LevelVertex A n, ristVertex A v.1

/-- The pointwise stabilizer of all vertices at depth `≤ n`. -/
private def levelStab (A : PartialDFA Q Alph) (n : ℕ) :
    Subgroup (RootedAut (PathLanguageTree A)) where
  carrier := { g | ∀ v : PathLanguageTree A, v.1.length ≤ n → g.obj v = v }
  one_mem' _ _ := rfl
  mul_mem' {g h} hg hh v hv := by change g.obj (h.obj v) = v; rw [hh v hv, hg v hv]
  inv_mem' {g} hg v hv :=
    (congrArg g⁻¹.obj (hg v hv).symm).trans (inv_obj_obj g v)

/-- Every element of `Rist(n)` fixes all vertices of length `≤ n`. -/
theorem eq_of_mem_ristLevel {A : PartialDFA Q Alph} {n : ℕ}
    {g : RootedAut (PathLanguageTree A)} (hg : g ∈ ristLevel A n)
    {v : PathLanguageTree A} (hv : v.1.length ≤ n) : g.obj v = v := by
  have hle : ristLevel A n ≤ levelStab A n := by
    refine iSup_le fun u g' hg' w hw ↦ ?_
    by_cases hp : u.1.1 <+: w.1
    · have hlen : u.1.1.length = w.1.length := by
        have h1 : u.1.1.length ≤ w.1.length := hp.length_le
        omega
      have hwu : w = u.1 := Subtype.ext (eq_of_prefix_of_length_eq hp hlen).symm
      rw [hwu]
      exact ristVertex_le_vertexStab A u.1 hg'
    · exact hg' w hp
  exact hle hg v hv

/-- Restrict an automorphism fixing all vertices of depth `≤ n` to act on the subtree `T_v`
(for `v : LevelVertex A n`) and as the identity outside `T_v`. -/
private noncomputable def restrictToSubtreeHom (A : PartialDFA Q Alph) {n : ℕ}
    (g : RootedAut (PathLanguageTree A))
    (hg : ∀ w : PathLanguageTree A, w.1.length ≤ n → g.obj w = w)
    (v : LevelVertex A n) : PathLanguageTree A →rq PathLanguageTree A := by
  classical
  refine
    { toPrefunctor :=
        { obj := fun w ↦ if v.1.1 <+: w.1 then g.obj w else w
          map := fun {x y} e ↦ ?_ }
      map_root := ?_ }
  · split_ifs with hx hy hy
    · exact g.map e
    · exact False.elim (hy (hx.trans ⟨[e.1], e.2.symm⟩))
    · have hy_eq : y = v.1 := by
        obtain ⟨t, ht⟩ := hy
        cases t using List.reverseRecOn with
        | nil => exact Subtype.ext (by simpa using ht.symm)
        | append_singleton t a =>
          have hcat : (v.1.1 ++ t) ++ [a] = x.1 ++ [e.1] :=
            (List.append_assoc v.1.1 t [a]).trans (ht.trans e.2)
          have hlen : (v.1.1 ++ t).length = x.1.length := by
            have h1 := congrArg List.length hcat
            simp only [List.length_append, List.length_singleton] at h1 ⊢
            omega
          exact False.elim (hx ⟨t, List.append_inj_left hcat hlen⟩)
      have hgy : g.obj y = y := hg y (hy_eq ▸ le_of_eq v.2)
      exact Quiver.homOfEq e rfl hgy.symm
    · exact e
  · dsimp only
    split_ifs with hr
    · exact g.obj_root
    · rfl

private noncomputable def restrictToSubtreeAut (A : PartialDFA Q Alph) {n : ℕ}
    (g : RootedAut (PathLanguageTree A))
    (hg : ∀ w : PathLanguageTree A, w.1.length ≤ n → g.obj w = w)
    (v : LevelVertex A n) : ristVertex A v.1 := by
  classical
  have hg_inv : ∀ w : PathLanguageTree A, w.1.length ≤ n → g⁻¹.obj w = w := fun w hw ↦
    (congrArg g⁻¹.obj (hg w hw).symm).trans (inv_obj_obj g w)
  have hgv : g.obj v.1 = v.1 := hg v.1 (le_of_eq v.2)
  have hgv_inv : g⁻¹.obj v.1 = v.1 := hg_inv v.1 (le_of_eq v.2)
  let r : RootedAut (PathLanguageTree A) :=
    { toRootedHom := restrictToSubtreeHom A g hg v
      invRootedHom := restrictToSubtreeHom A g⁻¹ hg_inv v
      left_inv := RootedHom.ext'
        (fun w ↦ by
          change (if v.1.1 <+: (if v.1.1 <+: w.1 then g.obj w else w).1 then
            g⁻¹.obj (if v.1.1 <+: w.1 then g.obj w else w) else
            if v.1.1 <+: w.1 then g.obj w else w) = w
          by_cases hw : v.1.1 <+: w.1
          · have hgw : v.1.1 <+: (g.obj w).1 := by
              simpa [hgv] using (prefix_aut_obj_iff g v.1 w).mpr hw
            simp [hw, hgw, inv_obj_obj]
          · simp [hw])
        (fun x y _ ↦ ((isTree_pathLanguageTree A).hom_subsingleton _ _).elim _ _)
      right_inv := RootedHom.ext'
        (fun w ↦ by
          change (if v.1.1 <+: (if v.1.1 <+: w.1 then g⁻¹.obj w else w).1 then
            g.obj (if v.1.1 <+: w.1 then g⁻¹.obj w else w) else
            if v.1.1 <+: w.1 then g⁻¹.obj w else w) = w
          by_cases hw : v.1.1 <+: w.1
          · have hgw : v.1.1 <+: (g⁻¹.obj w).1 := by
              simpa [hgv_inv] using (prefix_aut_obj_iff g⁻¹ v.1 w).mpr hw
            simp [hw, hgw, obj_inv_obj]
          · simp [hw])
        (fun x y _ ↦ ((isTree_pathLanguageTree A).hom_subsingleton _ _).elim _ _) }
  refine ⟨r, fun w hw ↦ ?_⟩
  change (if v.1.1 <+: w.1 then g.obj w else w) = w
  simp [hw]

private theorem restrictToSubtreeAut_obj_of_prefix (A : PartialDFA Q Alph) {n : ℕ}
    (g : RootedAut (PathLanguageTree A))
    (hg : ∀ w : PathLanguageTree A, w.1.length ≤ n → g.obj w = w)
    (v : LevelVertex A n) {w : PathLanguageTree A} (hw : v.1.1 <+: w.1) :
    (restrictToSubtreeAut A g hg v).1.obj w = g.obj w := by
  classical
  change (if v.1.1 <+: w.1 then g.obj w else w) = g.obj w
  simp [hw]

private theorem levelVertex_incomparable {A : PartialDFA Q Alph} {n : ℕ}
    {u v : LevelVertex A n} (huv : u ≠ v) : ¬ u.1.1 <+: v.1.1 := fun hp ↦
  huv (Subtype.ext (Subtype.ext (eq_of_prefix_of_length_eq hp (u.2.trans v.2.symm))))

private theorem pairwise_commute_levelVertex {A : PartialDFA Q Alph} {n : ℕ}
    (φ : ∀ v : LevelVertex A n, ristVertex A v.1) (s : Finset (LevelVertex A n)) :
    (s : Set (LevelVertex A n)).Pairwise (Function.onFun Commute (fun v ↦ (φ v).1)) := by
  intro u _ v _ huv
  exact ristVertex_commute_of_incomparable
    (levelVertex_incomparable huv) (levelVertex_incomparable huv.symm) (φ u).2 (φ v).2

private theorem noncommProd_ristVertex_mem_ristLevel {A : PartialDFA Q Alph} {n : ℕ}
    (φ : ∀ v : LevelVertex A n, ristVertex A v.1) (s : Finset (LevelVertex A n)) :
    s.noncommProd (fun v ↦ (φ v).1) (pairwise_commute_levelVertex φ s) ∈ ristLevel A n := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.noncommProd_empty]
    exact one_mem _
  | cons a s ha ih =>
    rw [Finset.noncommProd_cons]
    refine mul_mem ?_ ih
    exact le_iSup (fun v : LevelVertex A n ↦ ristVertex A v.1) a (φ a).2

private theorem noncommProd_ristVertex_obj_of_forall_not_prefix {A : PartialDFA Q Alph} {n : ℕ}
    (φ : ∀ v : LevelVertex A n, ristVertex A v.1) (s : Finset (LevelVertex A n))
    {w : PathLanguageTree A} (hw : ∀ v ∈ s, ¬ v.1.1 <+: w.1) :
    (s.noncommProd (fun v ↦ (φ v).1) (pairwise_commute_levelVertex φ s)).obj w = w := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.noncommProd_empty]; rfl
  | cons a s ha ih =>
    rw [Finset.noncommProd_cons]
    have h1 : (s.noncommProd (fun v ↦ (φ v).1) (pairwise_commute_levelVertex φ s)).obj w = w :=
      ih fun v hv ↦ hw v (Finset.mem_cons_of_mem hv)
    change (φ a).1.obj
      ((s.noncommProd (fun v ↦ (φ v).1) (pairwise_commute_levelVertex φ s)).obj w) = w
    rw [h1]
    exact (φ a).2 w (hw a (Finset.mem_cons_self a s))

private theorem noncommProd_ristVertex_obj_of_mem {A : PartialDFA Q Alph} {n : ℕ}
    (φ : ∀ v : LevelVertex A n, ristVertex A v.1) (s : Finset (LevelVertex A n))
    {v₀ : LevelVertex A n} (hv₀ : v₀ ∈ s) {w : PathLanguageTree A} (hw : v₀.1.1 <+: w.1) :
    (s.noncommProd (fun v ↦ (φ v).1) (pairwise_commute_levelVertex φ s)).obj w =
      (φ v₀).1.obj w := by
  induction s using Finset.cons_induction with
  | empty => exact False.elim (Finset.notMem_empty v₀ hv₀)
  | cons a s ha ih =>
    rw [Finset.noncommProd_cons]
    rcases Finset.mem_cons.mp hv₀ with hEq | hv₀'
    · subst hEq
      have hnot : ∀ v ∈ s, ¬ v.1.1 <+: w.1 := fun v hv hvw ↦
        have hne : v₀ ≠ v := fun h ↦ ha (h ▸ hv)
        not_prefix_and_prefix_of_incomparable
          (levelVertex_incomparable hne) (levelVertex_incomparable hne.symm) hw hvw
      change (φ v₀).1.obj
        ((s.noncommProd (fun v ↦ (φ v).1) (pairwise_commute_levelVertex φ s)).obj w) =
          (φ v₀).1.obj w
      rw [noncommProd_ristVertex_obj_of_forall_not_prefix φ s hnot]
    · have hne : a ≠ v₀ := fun h ↦ ha (h ▸ hv₀')
      change (φ a).1.obj
        ((s.noncommProd (fun v ↦ (φ v).1) (pairwise_commute_levelVertex φ s)).obj w) =
          (φ v₀).1.obj w
      rw [ih hv₀']
      have hnot : ¬ a.1.1 <+: ((φ v₀).1.obj w).1 := fun haw ↦
        not_prefix_and_prefix_of_incomparable
          (levelVertex_incomparable hne) (levelVertex_incomparable hne.symm) haw
          ((prefix_of_mem_ristVertex (φ v₀).2 w).mpr hw)
      exact (φ a).2 ((φ v₀).1.obj w) hnot

private def takeLevelVertex (A : PartialDFA Q Alph) (n : ℕ) (w : PathLanguageTree A)
    (hn : n ≤ w.1.length) : LevelVertex A n :=
  ⟨⟨w.1.take n,
    A.prefix_mem_language (u := w.1.take n) (w := w.1.drop n)
      (by rw [List.take_append_drop]; exact w.2)⟩,
    List.length_take_of_le hn⟩

/-- Over a finite alphabet, `g ∈ Rist(n)` if and only if `g` fixes every vertex of depth `≤ n`. -/
theorem mem_ristLevel_iff (A : PartialDFA Q Alph) [Finite Alph] (n : ℕ)
    (g : RootedAut (PathLanguageTree A)) :
    g ∈ ristLevel A n ↔ ∀ v : PathLanguageTree A, v.1.length ≤ n → g.obj v = v := by
  refine ⟨fun hg v hv ↦ eq_of_mem_ristLevel hg hv, fun hg ↦ ?_⟩
  let : Fintype (LevelVertex A n) := Fintype.ofFinite (LevelVertex A n)
  let φ : ∀ v : LevelVertex A n, ristVertex A v.1 := restrictToSubtreeAut A g hg
  have heq : Finset.univ.noncommProd (fun v ↦ (φ v).1)
      (pairwise_commute_levelVertex φ Finset.univ) = g := by
    refine rootedAut_ext_obj fun w ↦ ?_
    by_cases hlen : w.1.length < n
    · have hnot : ∀ v ∈ (Finset.univ : Finset (LevelVertex A n)), ¬ v.1.1 <+: w.1 :=
        fun v _ hp ↦ by have h1 := hp.length_le; rw [v.2] at h1; omega
      rw [noncommProd_ristVertex_obj_of_forall_not_prefix φ Finset.univ hnot,
        hg w (le_of_lt hlen)]
    · have hn : n ≤ w.1.length := Nat.le_of_not_lt hlen
      let v₀ := takeLevelVertex A n w hn
      have hp : v₀.1.1 <+: w.1 := List.take_prefix n w.1
      rw [noncommProd_ristVertex_obj_of_mem φ Finset.univ (Finset.mem_univ v₀) hp,
        restrictToSubtreeAut_obj_of_prefix A g hg v₀ hp]
  rw [← heq]
  exact noncommProd_ristVertex_mem_ristLevel φ Finset.univ

/-- The `0`-th rigid level stabilizer is the full automorphism group `Aut(T)`. -/
theorem ristLevel_zero (A : PartialDFA Q Alph) : ristLevel A 0 = ⊤ := by
  rw [eq_top_iff]
  intro g _
  let r : LevelVertex A 0 := ⟨(PathLanguageTree A).root, rfl⟩
  have hg : g ∈ ristVertex A r.1 := fun w hw ↦ False.elim (hw List.nil_prefix)
  exact le_iSup (fun v : LevelVertex A 0 ↦ ristVertex A v.1) r hg

/-- The chain of rigid level stabilizers is antitone: `Rist(n) ≤ Rist(m)` for `m ≤ n`. -/
theorem ristLevel_antitone (A : PartialDFA Q Alph) : Antitone (ristLevel A) := by
  intro m n hmn
  refine iSup_le fun v ↦ ?_
  let u : LevelVertex A m := takeLevelVertex A m v.1 (by rw [v.2]; exact hmn)
  have hle : ristVertex A v.1 ≤ ristVertex A u.1 := fun g hg w huw ↦
    hg w fun hvw ↦ huw ((List.take_prefix m v.1.1).trans hvw)
  exact hle.trans (le_iSup (fun x : LevelVertex A m ↦ ristVertex A x.1) u)

/-- Over a finite alphabet, every rigid level stabilizer `Rist(n)` is open in `Aut(T)`. -/
theorem isOpen_ristLevel (A : PartialDFA Q Alph) [Finite Alph] (n : ℕ) :
    IsOpen (ristLevel A n : Set (RootedAut (PathLanguageTree A))) := by
  let : TopologicalSpace (PathLanguageTree A) := ⊥
  have : DiscreteTopology (PathLanguageTree A) := ⟨rfl⟩
  have hset : (ristLevel A n : Set (RootedAut (PathLanguageTree A))) =
      ⋂ k : Fin (n + 1), ⋂ v : LevelVertex A k.1,
        { g : RootedAut (PathLanguageTree A) | g.obj v.1 = v.1 } := by
    ext g
    simp only [SetLike.mem_coe, mem_ristLevel_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h k v ↦ h v.1 (by rw [v.2]; exact Nat.lt_succ_iff.mp k.2), fun h v hv ↦ ?_⟩
    exact h ⟨v.1.length, Nat.lt_succ_of_le hv⟩ ⟨v, rfl⟩
  rw [hset]
  refine isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun v ↦ ?_
  have hcont : Continuous (fun g : RootedAut (PathLanguageTree A) ↦ g.obj v.1) :=
    (continuous_apply v.1).comp (isInducing_rootedAut_obj A).continuous
  exact (isOpen_discrete ({v.1} : Set (PathLanguageTree A))).preimage hcont

/-- Over a finite alphabet, every rigid level stabilizer `Rist(n)` is closed in `Aut(T)`. -/
theorem isClosed_ristLevel (A : PartialDFA Q Alph) [Finite Alph] (n : ℕ) :
    IsClosed (ristLevel A n : Set (RootedAut (PathLanguageTree A))) :=
  (ristLevel A n).isClosed_of_isOpen (isOpen_ristLevel A n)

/-- Proposition `\label{RigidStab}` (i): every rigid level stabilizer `Rist(n)` is normal in
`Aut(T)`. -/
instance instNormalRistLevel (A : PartialDFA Q Alph) (n : ℕ) :
    (ristLevel A n).Normal := by
  refine ⟨fun h hh g ↦ ?_⟩
  have hle : ristLevel A n ≤ (ristLevel A n).comap (MulAut.conj g).toMonoidHom := by
    refine iSup_le fun v k hk ↦ ?_
    let gv : LevelVertex A n := ⟨g.obj v.1, (length_aut_obj A g v.1).trans v.2⟩
    have hmem : g * k * g⁻¹ ∈ ristVertex A gv.1 := by
      intro w hnot
      have hnot' : ¬ v.1.1 <+: (g⁻¹.obj w).1 := fun hp ↦ by
        have h1 : (g.obj v.1).1 <+: (g.obj (g⁻¹.obj w)).1 :=
          (prefix_aut_obj_iff g v.1 (g⁻¹.obj w)).mpr hp
        rw [obj_inv_obj g w] at h1
        exact hnot h1
      change g.obj (k.obj (g⁻¹.obj w)) = w
      rw [hk (g⁻¹.obj w) hnot', obj_inv_obj g w]
    exact le_iSup (fun u : LevelVertex A n ↦ ristVertex A u.1) gv hmem
  exact hle hh

/-- Proposition `\label{RigidStab}` (ii): over a finite alphabet, `Rist(n)` is canonically
isomorphic to the direct product `∏_{v ∈ V(T)_n} Rist(v)`. -/
noncomputable def ristLevelMulEquivProd (A : PartialDFA Q Alph) [Finite Alph] (n : ℕ) :
    (∀ v : LevelVertex A n, ristVertex A v.1) ≃* ristLevel A n := by
  let : Fintype (LevelVertex A n) := Fintype.ofFinite (LevelVertex A n)
  let toFun : (∀ v : LevelVertex A n, ristVertex A v.1) → ristLevel A n := fun φ ↦
    ⟨Finset.univ.noncommProd (fun v ↦ (φ v).1) (pairwise_commute_levelVertex φ Finset.univ),
      noncommProd_ristVertex_mem_ristLevel φ Finset.univ⟩
  let invFun : ristLevel A n → (∀ v : LevelVertex A n, ristVertex A v.1) := fun g v ↦
    restrictToSubtreeAut A g.1 (fun w hw ↦ eq_of_mem_ristLevel g.2 hw) v
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun φ ↦ ?_
      right_inv := fun g ↦ ?_
      map_mul' := fun φ ψ ↦ ?_ }
  · funext v
    apply Subtype.ext
    refine rootedAut_ext_obj fun w ↦ ?_
    by_cases hw : v.1.1 <+: w.1
    · rw [restrictToSubtreeAut_obj_of_prefix A _ _ v hw,
        noncommProd_ristVertex_obj_of_mem φ Finset.univ (Finset.mem_univ v) hw]
    · rw [(invFun (toFun φ) v).2 w hw, (φ v).2 w hw]
  · apply Subtype.ext
    refine rootedAut_ext_obj fun w ↦ ?_
    by_cases hlen : w.1.length < n
    · have hnot : ∀ v ∈ (Finset.univ : Finset (LevelVertex A n)), ¬ v.1.1 <+: w.1 :=
        fun v _ hp ↦ by have h1 := hp.length_le; rw [v.2] at h1; omega
      rw [noncommProd_ristVertex_obj_of_forall_not_prefix (invFun g) Finset.univ hnot,
        eq_of_mem_ristLevel g.2 (le_of_lt hlen)]
    · have hn : n ≤ w.1.length := Nat.le_of_not_lt hlen
      let v₀ := takeLevelVertex A n w hn
      have hp : v₀.1.1 <+: w.1 := List.take_prefix n w.1
      rw [noncommProd_ristVertex_obj_of_mem (invFun g) Finset.univ (Finset.mem_univ v₀) hp,
        restrictToSubtreeAut_obj_of_prefix A g.1 _ v₀ hp]
  · apply Subtype.ext
    refine rootedAut_ext_obj fun w ↦ ?_
    by_cases hlen : w.1.length < n
    · have hnot : ∀ v ∈ (Finset.univ : Finset (LevelVertex A n)), ¬ v.1.1 <+: w.1 :=
        fun v _ hp ↦ by have h1 := hp.length_le; rw [v.2] at h1; omega
      change (toFun (φ * ψ)).1.obj w = (toFun φ).1.obj ((toFun ψ).1.obj w)
      rw [noncommProd_ristVertex_obj_of_forall_not_prefix (φ * ψ) Finset.univ hnot,
        noncommProd_ristVertex_obj_of_forall_not_prefix ψ Finset.univ hnot,
        noncommProd_ristVertex_obj_of_forall_not_prefix φ Finset.univ hnot]
    · have hn : n ≤ w.1.length := Nat.le_of_not_lt hlen
      let v₀ := takeLevelVertex A n w hn
      have hp : v₀.1.1 <+: w.1 := List.take_prefix n w.1
      have hp' : v₀.1.1 <+: ((ψ v₀).1.obj w).1 :=
        (prefix_of_mem_ristVertex (ψ v₀).2 w).mpr hp
      change (toFun (φ * ψ)).1.obj w = (toFun φ).1.obj ((toFun ψ).1.obj w)
      rw [noncommProd_ristVertex_obj_of_mem (φ * ψ) Finset.univ (Finset.mem_univ v₀) hp,
        noncommProd_ristVertex_obj_of_mem ψ Finset.univ (Finset.mem_univ v₀) hp,
        noncommProd_ristVertex_obj_of_mem φ Finset.univ (Finset.mem_univ v₀) hp']
      rfl

/-- Evaluation of `ristLevelMulEquivProd A n φ` on a vertex `w` in the subtree `T_v`. -/
theorem ristLevelMulEquivProd_obj_of_prefix (A : PartialDFA Q Alph) [Finite Alph] (n : ℕ)
    (φ : ∀ v : LevelVertex A n, ristVertex A v.1) (v : LevelVertex A n)
    {w : PathLanguageTree A} (hw : v.1.1 <+: w.1) :
    ((ristLevelMulEquivProd A n φ).1).obj w = (φ v).1.obj w := by
  let : Fintype (LevelVertex A n) := Fintype.ofFinite (LevelVertex A n)
  exact noncommProd_ristVertex_obj_of_mem φ Finset.univ (Finset.mem_univ v) hw

/-- The inverse of `ristLevelMulEquivProd A n` restricts `g ∈ Rist(n)` to each subtree `T_v`. -/
theorem ristLevelMulEquivProd_symm_obj_of_prefix (A : PartialDFA Q Alph) [Finite Alph] (n : ℕ)
    (g : ristLevel A n) (v : LevelVertex A n)
    {w : PathLanguageTree A} (hw : v.1.1 <+: w.1) :
    ((ristLevelMulEquivProd A n).symm g v).1.obj w = g.1.obj w := by
  have h := ristLevelMulEquivProd_obj_of_prefix A n ((ristLevelMulEquivProd A n).symm g) v hw
  rw [(ristLevelMulEquivProd A n).apply_symm_apply] at h
  exact h.symm

/-- Proposition `\label{RigidStab}` (iii): the intersection of all rigid level stabilizers is
trivial. -/
theorem iInf_ristLevel_eq_bot (A : PartialDFA Q Alph) :
    (⨅ n : ℕ, ristLevel A n) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  refine rootedAut_ext_obj fun v ↦ ?_
  exact eq_of_mem_ristLevel (Subgroup.mem_iInf.mp hg v.1.length) le_rfl

/-- Partial products `∏_{k=0}^{N-1} g_k` of a sequence `g_n ∈ Rist(n)`. -/
@[expose]
def partialProdRist (A : PartialDFA Q Alph) (g : ∀ n : ℕ, ristLevel A n) :
    ℕ → RootedAut (PathLanguageTree A)
  | 0 => 1
  | N + 1 => partialProdRist A g N * (g N).1

@[simp]
theorem partialProdRist_zero (A : PartialDFA Q Alph) (g : ∀ n : ℕ, ristLevel A n) :
    partialProdRist A g 0 = 1 :=
  rfl

@[simp]
theorem partialProdRist_succ (A : PartialDFA Q Alph) (g : ∀ n : ℕ, ristLevel A n) (N : ℕ) :
    partialProdRist A g (N + 1) = partialProdRist A g N * (g N).1 :=
  rfl

/-- The action of `partialProdRist A g N` on a vertex `v` stabilizes once `N ≥ |v|`. -/
theorem partialProdRist_obj_eq_of_le (A : PartialDFA Q Alph) (g : ∀ n : ℕ, ristLevel A n)
    (v : PathLanguageTree A) {M N : ℕ} (hM : v.1.length ≤ M) (hMN : M ≤ N) :
    (partialProdRist A g N).obj v = (partialProdRist A g M).obj v := by
  induction N with
  | zero =>
    have hM0 : M = 0 := Nat.eq_zero_of_le_zero hMN
    subst hM0; rfl
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hMN with rfl | hlt
    · rfl
    · have hMN' : M ≤ N := Nat.lt_succ_iff.mp hlt
      change (partialProdRist A g N).obj ((g N).1.obj v) = (partialProdRist A g M).obj v
      rw [eq_of_mem_ristLevel (g N).2 (hM.trans hMN'), ih hMN']

/-- The inverse action `(partialProdRist A g N)⁻¹` on a vertex `v` also stabilizes once
`N ≥ |v|`. -/
private theorem partialProdRist_inv_obj_eq_of_le (A : PartialDFA Q Alph)
    (g : ∀ n : ℕ, ristLevel A n) (v : PathLanguageTree A) {M N : ℕ}
    (hM : v.1.length ≤ M) (hMN : M ≤ N) :
    (partialProdRist A g N)⁻¹.obj v = (partialProdRist A g M)⁻¹.obj v := by
  apply (partialProdRist A g N).obj_bijective.injective
  have hlen : ((partialProdRist A g M)⁻¹.obj v).1.length ≤ M := by
    rw [length_aut_obj]; exact hM
  rw [obj_inv_obj (partialProdRist A g N) v,
    partialProdRist_obj_eq_of_le A g _ hlen hMN,
    obj_inv_obj (partialProdRist A g M) v]

/-- The convergent infinite product `∏_{n=0}^∞ g_n ∈ Aut(T)` of a sequence `g_n ∈ Rist(n)`. -/
def infProdRist (A : PartialDFA Q Alph) (g : ∀ n : ℕ, ristLevel A n) :
    RootedAut (PathLanguageTree A) where
  toRootedHom :=
    { toPrefunctor :=
        { obj := fun v ↦ (partialProdRist A g v.1.length).obj v
          map := fun {u v} e ↦ by
            have huv : u.1.length ≤ v.1.length := by
              rw [e.2, List.length_append, List.length_singleton]; omega
            have hu : (partialProdRist A g v.1.length).obj u =
                (partialProdRist A g u.1.length).obj u :=
              partialProdRist_obj_eq_of_le A g u le_rfl huv
            exact Quiver.homOfEq ((partialProdRist A g v.1.length).map e) hu rfl }
      map_root := rfl }
  invRootedHom :=
    { toPrefunctor :=
        { obj := fun v ↦ (partialProdRist A g v.1.length)⁻¹.obj v
          map := fun {u v} e ↦ by
            have huv : u.1.length ≤ v.1.length := by
              rw [e.2, List.length_append, List.length_singleton]; omega
            have hu : (partialProdRist A g v.1.length)⁻¹.obj u =
                (partialProdRist A g u.1.length)⁻¹.obj u :=
              partialProdRist_inv_obj_eq_of_le A g u le_rfl huv
            exact Quiver.homOfEq ((partialProdRist A g v.1.length)⁻¹.map e) hu rfl }
      map_root := rfl }
  left_inv := RootedHom.ext'
    (fun v ↦ by
      change (partialProdRist A g ((partialProdRist A g v.1.length).obj v).1.length)⁻¹.obj
        ((partialProdRist A g v.1.length).obj v) = v
      rw [length_aut_obj, inv_obj_obj])
    (fun u v _ ↦ ((isTree_pathLanguageTree A).hom_subsingleton _ _).elim _ _)
  right_inv := RootedHom.ext'
    (fun v ↦ by
      change (partialProdRist A g ((partialProdRist A g v.1.length)⁻¹.obj v).1.length).obj
        ((partialProdRist A g v.1.length)⁻¹.obj v) = v
      rw [length_aut_obj, obj_inv_obj])
    (fun u v _ ↦ ((isTree_pathLanguageTree A).hom_subsingleton _ _).elim _ _)

/-- On any vertex `v`, the infinite product `infProdRist A g` agrees with every partial product
`partialProdRist A g N` for `N ≥ |v|`. -/
theorem infProdRist_obj_eq (A : PartialDFA Q Alph) (g : ∀ n : ℕ, ristLevel A n)
    (v : PathLanguageTree A) (N : ℕ) (hN : v.1.length ≤ N) :
    (infProdRist A g).obj v = (partialProdRist A g N).obj v :=
  (partialProdRist_obj_eq_of_le A g v le_rfl hN).symm

/-- Proposition `\label{RigidStab}` (iv): the partial products `partialProdRist A g` converge
to `infProdRist A g` in the pointwise convergence topology on `Aut(T)`. -/
theorem tendsto_partialProdRist (A : PartialDFA Q Alph) (g : ∀ n : ℕ, ristLevel A n) :
    Filter.Tendsto (partialProdRist A g) Filter.atTop (nhds (infProdRist A g)) := by
  rw [tendsto_rootedAut_iff]
  intro v
  exact Filter.eventually_atTop.mpr ⟨v.1.length, fun N hN ↦ (infProdRist_obj_eq A g v N hN).symm⟩

/-! ### 4. Portraits under `Rist(n)` and infinite products (`Lemma \label{RistPortrait}` &
`Corollary \label{PortraitInfProd}`) -/

/-- If `h` fixes `v`, then `(portraitOfAut A h).atVertex v x` is again an outgoing label at `v`. -/
theorem portraitOfAut_atVertex_mem_of_obj_eq (A : PartialDFA Q Alph)
    {h : RootedAut (PathLanguageTree A)} {v : PathLanguageTree A} (hv : h.obj v = v)
    (x : OutgoingLabels A v) :
    v.1 ++ [(portraitOfAut A h).atVertex v x] ∈ A.language := by
  have heq := obj_append_singleton_eq A h v x
  rw [hv] at heq
  exact heq ▸ (h.obj ⟨v.1 ++ [x.1], x.2⟩).2

/-- Lemma `\label{RistPortrait}` (special case `g = 1`): an element `h ∈ Rist(n)` has trivial
local portrait at every vertex of depth `< n`. -/
theorem portraitOfAut_of_mem_ristLevel_lt (A : PartialDFA Q Alph) {n : ℕ}
    {h : RootedAut (PathLanguageTree A)} (hh : h ∈ ristLevel A n)
    {v : PathLanguageTree A} (hv : v.1.length < n) (x : OutgoingLabels A v) :
    (portraitOfAut A h).atVertex v x = x.1 := by
  let w : PathLanguageTree A := ⟨v.1 ++ [x.1], x.2⟩
  have hhv : h.obj v = v := eq_of_mem_ristLevel hh (le_of_lt hv)
  have hhw : h.obj w = w := eq_of_mem_ristLevel hh (by simp [w]; omega)
  have heq := obj_append_singleton_eq A h v x
  change (h.obj w).1 = (h.obj v).1 ++ [(portraitOfAut A h).atVertex v x] at heq
  rw [hhw, hhv] at heq
  exact (List.singleton_inj.mp (List.append_inj_right heq rfl)).symm

/-- Lemma `\label{RistPortrait}` (first case `|v| < n`): multiplying on the right by `h ∈ Rist(n)`
does not change the portrait at vertices of depth `< n`. -/
theorem portraitOfAut_mul_of_mem_ristLevel_lt (A : PartialDFA Q Alph) {n : ℕ}
    (g : RootedAut (PathLanguageTree A)) {h : RootedAut (PathLanguageTree A)}
    (hh : h ∈ ristLevel A n) {v : PathLanguageTree A} (hv : v.1.length < n)
    (x : OutgoingLabels A v) :
    (portraitOfAut A (g * h)).atVertex v x = (portraitOfAut A g).atVertex v x := by
  let w : PathLanguageTree A := ⟨v.1 ++ [x.1], x.2⟩
  have hhv : h.obj v = v := eq_of_mem_ristLevel hh (le_of_lt hv)
  have hhw : h.obj w = w := eq_of_mem_ristLevel hh (by simp [w]; omega)
  have h1 := obj_append_singleton_eq A (g * h) v x
  have h2 := obj_append_singleton_eq A g v x
  have hghv : (g * h).obj v = g.obj v := by change g.obj (h.obj v) = g.obj v; rw [hhv]
  have hghw : (g * h).obj w = g.obj w := by change g.obj (h.obj w) = g.obj w; rw [hhw]
  change ((g * h).obj w).1 = ((g * h).obj v).1 ++ [(portraitOfAut A (g * h)).atVertex v x] at h1
  rw [hghv, hghw] at h1
  exact List.singleton_inj.mp (List.append_inj_right (h1.symm.trans h2) rfl)

/-- Composition formula for the local portrait of `g * h` at any vertex `v` fixed by `h`. -/
theorem portraitOfAut_mul_of_obj_eq (A : PartialDFA Q Alph)
    (g : RootedAut (PathLanguageTree A)) {h : RootedAut (PathLanguageTree A)}
    {v : PathLanguageTree A} (hv : h.obj v = v) (x : OutgoingLabels A v) :
    (portraitOfAut A (g * h)).atVertex v x =
      (portraitOfAut A g).atVertex v
        ⟨(portraitOfAut A h).atVertex v x, portraitOfAut_atVertex_mem_of_obj_eq A hv x⟩ := by
  let w : PathLanguageTree A := ⟨v.1 ++ [x.1], x.2⟩
  let y : OutgoingLabels A v :=
    ⟨(portraitOfAut A h).atVertex v x, portraitOfAut_atVertex_mem_of_obj_eq A hv x⟩
  have hhw : h.obj w = ⟨v.1 ++ [y.1], y.2⟩ := by
    apply Subtype.ext
    have heq := obj_append_singleton_eq A h v x
    rw [hv] at heq
    exact heq
  have hghv : (g * h).obj v = g.obj v := by change g.obj (h.obj v) = g.obj v; rw [hv]
  have h1 := obj_append_singleton_eq A (g * h) v x
  have h2 := obj_append_singleton_eq A g v y
  change (g.obj (h.obj w)).1 = ((g * h).obj v).1 ++ [(portraitOfAut A (g * h)).atVertex v x] at h1
  rw [hghv, hhw] at h1
  exact List.singleton_inj.mp (List.append_inj_right (h1.symm.trans h2) rfl)

/-- Lemma `\label{RistPortrait}` (second case `|v| = n`): at depth `n`, the portrait of `g * h`
composes the local portrait of `g` with that of `h ∈ Rist(n)`. -/
theorem portraitOfAut_mul_of_mem_ristLevel_eq (A : PartialDFA Q Alph) {n : ℕ}
    (g : RootedAut (PathLanguageTree A)) {h : RootedAut (PathLanguageTree A)}
    (hh : h ∈ ristLevel A n) {v : PathLanguageTree A} (hv : v.1.length = n)
    (x : OutgoingLabels A v) :
    (portraitOfAut A (g * h)).atVertex v x =
      (portraitOfAut A g).atVertex v
        ⟨(portraitOfAut A h).atVertex v x,
          portraitOfAut_atVertex_mem_of_obj_eq A (eq_of_mem_ristLevel hh (le_of_eq hv)) x⟩ :=
  portraitOfAut_mul_of_obj_eq A g (eq_of_mem_ristLevel hh (le_of_eq hv)) x

/-- Corollary `\label{PortraitInfProd}` (first equality): at level `N`, the portrait of the
infinite product `infProdRist A g` agrees with that of `partialProdRist A g (N + 1)`. -/
theorem portraitOfAut_infProdRist (A : PartialDFA Q Alph) (g : ∀ n : ℕ, ristLevel A n)
    (N : ℕ) (v : LevelVertex A N) (x : OutgoingLabels A v.1) :
    (portraitOfAut A (infProdRist A g)).atVertex v.1 x =
      (portraitOfAut A (partialProdRist A g (N + 1))).atVertex v.1 x := by
  let w : PathLanguageTree A := ⟨v.1.1 ++ [x.1], x.2⟩
  have hv : (infProdRist A g).obj v.1 = (partialProdRist A g (N + 1)).obj v.1 :=
    infProdRist_obj_eq A g v.1 (N + 1) (by rw [v.2]; omega)
  have hw : (infProdRist A g).obj w = (partialProdRist A g (N + 1)).obj w :=
    infProdRist_obj_eq A g w (N + 1) (by simp [w, v.2])
  have h1 := obj_append_singleton_eq A (infProdRist A g) v.1 x
  have h2 := obj_append_singleton_eq A (partialProdRist A g (N + 1)) v.1 x
  change ((infProdRist A g).obj w).1 =
    ((infProdRist A g).obj v.1).1 ++ [(portraitOfAut A (infProdRist A g)).atVertex v.1 x] at h1
  rw [hv, hw] at h1
  exact List.singleton_inj.mp (List.append_inj_right (h1.symm.trans h2) rfl)

/-- Corollary `\label{PortraitInfProd}` (second equality): at level `N`, the portrait of
`infProdRist A g` factors as the portrait of `partialProdRist A g N` composed with the local
portrait of `g N`. -/
theorem portraitOfAut_infProdRist_eq_comp (A : PartialDFA Q Alph) (g : ∀ n : ℕ, ristLevel A n)
    (N : ℕ) (v : LevelVertex A N) (x : OutgoingLabels A v.1) :
    (portraitOfAut A (infProdRist A g)).atVertex v.1 x =
      (portraitOfAut A (partialProdRist A g N)).atVertex v.1
        ⟨(portraitOfAut A (g N).1).atVertex v.1 x,
          portraitOfAut_atVertex_mem_of_obj_eq A
            (eq_of_mem_ristLevel (g N).2 (le_of_eq v.2)) x⟩ := by
  rw [portraitOfAut_infProdRist, partialProdRist_succ,
    portraitOfAut_mul_of_mem_ristLevel_eq A _ (g N).2 v.2 x]

/-- Shift a 1-indexed sequence `g : ∀ n : ℕ, ristLevel A (n + 1)` to a 0-indexed sequence with
initial term `1 ∈ Rist(0)`. -/
@[expose]
def ristSeqOfPos (A : PartialDFA Q Alph) (g : ∀ n : ℕ, ristLevel A (n + 1)) :
    ∀ n : ℕ, ristLevel A n
  | 0 => 1
  | n + 1 => g n

@[simp]
theorem ristSeqOfPos_zero (A : PartialDFA Q Alph) (g : ∀ n : ℕ, ristLevel A (n + 1)) :
    ristSeqOfPos A g 0 = 1 :=
  rfl

@[simp]
theorem ristSeqOfPos_succ (A : PartialDFA Q Alph) (g : ∀ n : ℕ, ristLevel A (n + 1)) (n : ℕ) :
    ristSeqOfPos A g (n + 1) = g n :=
  rfl

theorem partialProdRist_ristSeqOfPos_one (A : PartialDFA Q Alph)
    (g : ∀ n : ℕ, ristLevel A (n + 1)) :
    partialProdRist A (ristSeqOfPos A g) 1 = 1 :=
  mul_one 1

/-- Corollary `\label{PortraitInfProd}` for a 1-indexed sequence `g_n ∈ Rist(n)` (`n ≥ 1`). -/
theorem portraitOfAut_infProdRist_pos (A : PartialDFA Q Alph)
    (g : ∀ n : ℕ, ristLevel A (n + 1)) (N : ℕ) (v : LevelVertex A (N + 1))
    (x : OutgoingLabels A v.1) :
    (portraitOfAut A (infProdRist A (ristSeqOfPos A g))).atVertex v.1 x =
      (portraitOfAut A (partialProdRist A (ristSeqOfPos A g) (N + 1))).atVertex v.1
        ⟨(portraitOfAut A (g N).1).atVertex v.1 x,
          portraitOfAut_atVertex_mem_of_obj_eq A
            (eq_of_mem_ristLevel (g N).2 (le_of_eq v.2)) x⟩ :=
  portraitOfAut_infProdRist_eq_comp A (ristSeqOfPos A g) (N + 1) v x

end

/-! ### Non-vacuity witness on `twoStateDFA` -/

/-- `twoStateFlipAut` lies in `Rist(0)` but not in `Rist(1)`, witnessing that the rigid level
stabilizer filtration is strictly descending on `PathLanguageTree twoStateDFA`. -/
theorem twoStateFlipAut_mem_ristLevel_zero_and_not_one :
    twoStateFlipAut ∈ ristLevel twoStateDFA 0 ∧
      twoStateFlipAut ∉ ristLevel twoStateDFA 1 := by
  refine ⟨by rw [ristLevel_zero]; trivial, fun h1 ↦ ?_⟩
  have hfix := eq_of_mem_ristLevel h1 (v := ⟨[0], rfl⟩) le_rfl
  have hval := congrArg (fun v : PathLanguageTree twoStateDFA ↦ v.1) hfix
  cases hval

end Papers.arxiv_2312_03334
