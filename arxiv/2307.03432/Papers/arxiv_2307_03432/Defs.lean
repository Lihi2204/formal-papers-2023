module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. Rozikov, R. Khakimov, M. T.
   Makhammadaliev, "Gibbs measures for a Hard-Core model with a countable set of states",
   arXiv:2307.03432, https://arxiv.org/abs/2307.03432. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Data.Set.Card

/-!
# Countable-State Hard-Core Model on Cayley Trees: Core Definitions

Core definitions and structural bridges for the countable-state Hard-Core (HC) model with spin
space $\mathbb{Z}$ and interaction graph $\mathrm{wand}$ on a Cayley tree $\Im^k$ of order $k$,
under standard Lean axioms.

## Main declarations

* `IsCayleyTree`, `directSuccessors`, `CayleyTreeVertex`, `cayleyTreeGraph`: Cayley tree of order
  $k$ (`T.IsTree ∧ T.IsRegularOfDegree (k + 1)`) and explicit rooted tree realization.
* `wandAdj`, `IsWandAdmissible`, `hamiltonian`: adjacency relation of the $\mathrm{wand}$ graph on
  $\mathbb{Z}$, admissible configurations $\Omega^{\mathrm{wand}}$, and Hamiltonian $H^\lambda_G$.
* `wandBranchSum`, `IsBoundaryLaw`, `IsTISolution`, `IsTIBoundaryLaw`,
  `IsTwoPeriodicTreeSolution`, `IsTwoPeriodicTreeBoundaryLaw`: full Cayley-tree boundary-law
  equations and their translation-invariant and $2$-periodic tree reductions.
* `finiteVolumeWeight`, `finiteVolumeGibbsMeasure`, `IsGibbsMeasureOfBoundaryLaw`: finite-volume
  boundary-law weights, cylinder measures on `V → ℤ`, and non-probability Gibbs measures on
  `MeasureTheory.Measure (V → ℤ)` associated with a boundary law.
* `IsSpinPeriodic`, `IsPairSpinPeriodic`, `IsNormalisable`, `q2Activity`, `q2Seq`,
  `q4GeneralActivity`, `q4Activity`, `q4Seq`, `lambdaCr1`, `lambdaCr2`, `lambdaCr3`:
  $q$-periodicity in spin space, normalisability, canonical $2$- and $4$-periodic sequences, and
  critical activity thresholds.

## Source correspondence

* Section 1 (`RKhM-jezl-eng.tex`): `IsCayleyTree`,
  `directSuccessors`, `wandAdj`, `IsWandAdmissible`, `hamiltonian`, `IsBoundaryLaw`,
  `finiteVolumeWeight`, `finiteVolumeGibbsMeasure`, `IsGibbsMeasureOfBoundaryLaw`.
* Section 2 (`RKhM-jezl-eng.tex`, Remark 1, Definition 1, Definition 2, Remark 2,
  Proposition 1): `IsTISolution`, `IsTIBoundaryLaw`, `IsSpinPeriodic`, `IsNormalisable`,
  `lambdaCr1`.
* Section 3 (`RKhM-jezl-eng.tex`, Definition 3, Remark 4, Proposition 2,
  Proposition 4): `IsTwoPeriodicTreeSolution`, `IsTwoPeriodicTreeBoundaryLaw`,
  `IsPairSpinPeriodic`, `lambdaCr2`, `lambdaCr3`.
-/

public section

namespace Papers.arxiv_2307_03432

open SimpleGraph Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Cayley Trees -/

/-- A locally finite simple graph `T` on `V` is a Cayley tree of order `k` if it is a connected
acyclic graph (`T.IsTree`) that is `(k + 1)`-regular (`T.IsRegularOfDegree (k + 1)`). -/
def IsCayleyTree {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (k : ℕ) : Prop :=
  T.IsTree ∧ T.IsRegularOfDegree (k + 1)

/-- Unfolding lemma for `IsCayleyTree`. -/
theorem isCayleyTree_def {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (k : ℕ) :
    IsCayleyTree T k ↔ T.IsTree ∧ T.IsRegularOfDegree (k + 1) := by
  rfl

/-- The set $S(x)$ of direct successors of `x` in a tree `T` rooted at `x₀`: neighbors of `x`
strictly farther from `x₀`. -/
def directSuccessors {V : Type*} (T : SimpleGraph V) (x₀ x : V) : Set V :=
  {y | T.Adj x y ∧ T.dist x₀ x < T.dist x₀ y}

/-- Membership characterization for `directSuccessors`. -/
@[simp, grind =]
theorem mem_directSuccessors_iff {V : Type*} {T : SimpleGraph V} {x₀ x y : V} :
    y ∈ directSuccessors T x₀ x ↔ T.Adj x y ∧ T.dist x₀ x < T.dist x₀ y := by
  rfl

/-- Along any edge of a tree, graph distance from a fixed root changes by `1`, reversing parity. -/
theorem tree_adj_dist_parity {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (x₀ : V) {x y : V} (hadj : T.Adj x y) :
    (T.dist x₀ y = T.dist x₀ x + 1 ∨ T.dist x₀ x = T.dist x₀ y + 1) ∧
      (Even (T.dist x₀ x) ↔ ¬ Even (T.dist x₀ y)) := by
  classical
  obtain ⟨p, hp, hlen_p⟩ := hT.connected.exists_path_of_dist x₀ x
  obtain ⟨q, hq, hlen_q⟩ := hT.connected.exists_path_of_dist x₀ y
  have hdist_step : T.dist x₀ y = T.dist x₀ x + 1 ∨ T.dist x₀ x = T.dist x₀ y + 1 := by
    by_cases hy : y ∈ p.support
    · have htake : q = p.takeUntil y hy :=
        congrArg Subtype.val
          ((hT.isAcyclic.subsingleton_path x₀ y).elim ⟨q, hq⟩ ⟨_, hp.takeUntil hy⟩)
      have hyx : T.Adj y x := hadj.symm
      have hdrop : p.dropUntil y hy = hyx.toWalk :=
        congrArg Subtype.val ((hT.isAcyclic.subsingleton_path y x).elim
          ⟨_, hp.dropUntil hy⟩ ⟨_, Walk.IsPath.of_adj hyx⟩)
      have hsum := congrArg Walk.length (Walk.take_spec p hy)
      rw [Walk.length_append, ← htake, hdrop, Adj.length_toWalk] at hsum
      omega
    · have hcat : q = p.concat hadj :=
        congrArg Subtype.val ((hT.isAcyclic.subsingleton_path x₀ y).elim
          ⟨q, hq⟩ ⟨_, hp.concat hy hadj⟩)
      have hlen_cat := congrArg Walk.length hcat
      rw [Walk.length_concat] at hlen_cat
      omega
  refine ⟨hdist_step, ?_⟩
  rcases hdist_step with h1 | h2
  · rw [h1, Nat.even_add_one, not_not]
  · rw [h2, Nat.even_add_one]

/-- Every non-root vertex `x ≠ x₀` in a Cayley tree of order `k` has exactly `k` direct
successors. -/
theorem IsCayleyTree.exists_finset_directSuccessors {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {k : ℕ} (hT : IsCayleyTree T k) {x₀ x : V} (hx : x ≠ x₀) :
    ∃ s : Finset V, (s : Set V) = directSuccessors T x₀ x ∧ s.card = k := by
  classical
  obtain ⟨hTree, hdeg⟩ := hT
  let N : Finset V := T.neighborFinset x
  have hN_set : (N : Set V) = T.neighborSet x := T.coe_neighborFinset x
  have hN_card : N.card = k + 1 := hdeg x
  obtain ⟨p, hp, hlen_p⟩ := hTree.connected.exists_path_of_dist x₀ x
  have hne : x₀ ≠ x := hx.symm
  let parent := p.penultimate
  have hparent_adj : T.Adj x parent := (p.adj_penultimate (Walk.not_nil_of_ne hne)).symm
  have hparent_mem : parent ∈ N := by
    rw [← Finset.mem_coe, hN_set]
    exact hparent_adj
  have hparent_dist : T.dist x₀ parent < T.dist x₀ x := by
    have hpar := (tree_adj_dist_parity hTree x₀ hparent_adj).1
    have hmem_supp : parent ∈ p.support := Walk.getVert_mem_support p (p.length - 1)
    have hdist_par : T.dist x₀ parent ≤ (p.takeUntil parent hmem_supp).length := dist_le _
    have htake_le : (p.takeUntil parent hmem_supp).length ≤ p.length :=
      Walk.length_takeUntil_le_length p hmem_supp
    omega
  refine ⟨N.erase parent, ?_, ?_⟩
  · ext y
    simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff, mem_directSuccessors_iff,
      hN_set, mem_neighborSet]
    refine ⟨fun ⟨hadj, hne_par⟩ ↦ ⟨hadj, ?_⟩, fun ⟨hadj, hlt⟩ ↦ ⟨hadj, ?_⟩⟩
    · rcases (tree_adj_dist_parity hTree x₀ hadj).1 with h1 | h2
      · omega
      · exfalso
        apply hne_par
        obtain ⟨q, hq, hlen_q⟩ := hTree.connected.exists_path_of_dist x₀ y
        have hy_not_supp : x ∉ q.support := by
          intro hx_supp
          have hdist_x : T.dist x₀ x ≤ (q.takeUntil x hx_supp).length := dist_le _
          have htake_le : (q.takeUntil x hx_supp).length ≤ q.length :=
            Walk.length_takeUntil_le_length q hx_supp
          omega
        have hconcat_eq : p = q.concat hadj.symm :=
          congrArg Subtype.val ((hTree.isAcyclic.subsingleton_path x₀ x).elim
            ⟨p, hp⟩ ⟨_, hq.concat hy_not_supp hadj.symm⟩)
        have hpen : p.penultimate = (q.concat hadj.symm).penultimate :=
          congrArg Walk.penultimate hconcat_eq
        rw [Walk.penultimate_concat] at hpen
        exact hpen.symm
    · rintro rfl
      omega
  · rw [Finset.card_erase_of_mem hparent_mem, hN_card]
    omega

/-- Vertex set of the explicit rooted Cayley tree of order `k`. -/
abbrev CayleyTreeVertex (k : ℕ) : Type :=
  Unit ⊕ (Fin (k + 1) × List (Fin k))

/-- Depth from the root in `CayleyTreeVertex k`. -/
def cayleyDepth {k : ℕ} : CayleyTreeVertex k → ℕ
  | Sum.inl () => 0
  | Sum.inr (_, l) => l.length + 1

/-- Parent map toward the root in `CayleyTreeVertex k`. -/
def cayleyParent {k : ℕ} : CayleyTreeVertex k → CayleyTreeVertex k
  | Sum.inl () => Sum.inl ()
  | Sum.inr (_, []) => Sum.inl ()
  | Sum.inr (i, _ :: l) => Sum.inr (i, l)

/-- Adjacency relation on `CayleyTreeVertex k` (edge between each non-root vertex and its
parent). -/
def cayleyTreeAdj (k : ℕ) (u v : CayleyTreeVertex k) : Prop :=
  (u ≠ Sum.inl () ∧ v = cayleyParent u) ∨ (v ≠ Sum.inl () ∧ u = cayleyParent v)

private lemma cayleyDepth_parent {k : ℕ} {u : CayleyTreeVertex k} (hu : u ≠ Sum.inl ()) :
    cayleyDepth (cayleyParent u) + 1 = cayleyDepth u := by
  cases u with
  | inl a => cases a; exact absurd rfl hu
  | inr p =>
    rcases p with ⟨i, l⟩
    cases l <;> simp [cayleyDepth, cayleyParent]

/-- Explicit Cayley tree graph of order `k`. -/
def cayleyTreeGraph (k : ℕ) : SimpleGraph (CayleyTreeVertex k) where
  Adj := cayleyTreeAdj k
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩
    · have := cayleyDepth_parent hu
      rw [← heq] at this
      omega
    · have := cayleyDepth_parent hu
      rw [← heq] at this
      omega⟩

/-- Explicit finite neighbor set of a vertex in `cayleyTreeGraph k`. -/
def cayleyNeighborFinset {k : ℕ} : CayleyTreeVertex k → Finset (CayleyTreeVertex k)
  | Sum.inl () => Finset.univ.image (fun i : Fin (k + 1) ↦ Sum.inr (i, []))
  | Sum.inr (i, l) =>
      insert (cayleyParent (Sum.inr (i, l)))
        (Finset.univ.image (fun a : Fin k ↦ Sum.inr (i, a :: l)))

/-- Membership in `cayleyNeighborFinset u` characterizes adjacency in `cayleyTreeGraph k`. -/
@[simp]
theorem mem_cayleyNeighborFinset_iff {k : ℕ} (u w : CayleyTreeVertex k) :
    w ∈ cayleyNeighborFinset u ↔ (cayleyTreeGraph k).Adj u w := by
  cases u with
  | inl a =>
    cases a
    simp only [cayleyNeighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
    change (∃ y, Sum.inr (y, []) = w) ↔ cayleyTreeAdj k (Sum.inl ()) w
    unfold cayleyTreeAdj
    cases w with
    | inl b => cases b; simp
    | inr q =>
      rcases q with ⟨j, m⟩
      cases m <;> simp [cayleyParent]
  | inr p =>
    rcases p with ⟨i, l⟩
    simp only [cayleyNeighborFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and]
    change (w = cayleyParent (Sum.inr (i, l)) ∨ ∃ y, Sum.inr (i, y :: l) = w) ↔
      cayleyTreeAdj k (Sum.inr (i, l)) w
    unfold cayleyTreeAdj
    constructor
    · rintro (rfl | ⟨a, rfl⟩)
      · exact Or.inl ⟨by simp, rfl⟩
      · exact Or.inr ⟨by simp, rfl⟩
    · rintro (⟨_, rfl⟩ | ⟨hw_ne, hpar⟩)
      · exact Or.inl rfl
      · right
        cases w with
        | inl b => cases b; exact absurd rfl hw_ne
        | inr q =>
          rcases q with ⟨j, m⟩
          cases m with
          | nil => simp [cayleyParent] at hpar
          | cons a m' =>
            simp only [cayleyParent, Sum.inr.injEq, Prod.mk.injEq] at hpar
            exact ⟨a, by rw [hpar.1, hpar.2]⟩

/-- `cayleyTreeGraph k` is locally finite. -/
noncomputable instance instLocallyFiniteCayleyTreeGraph (k : ℕ) :
    (cayleyTreeGraph k).LocallyFinite := fun u ↦
  Fintype.ofFinset (cayleyNeighborFinset u) (mem_cayleyNeighborFinset_iff u)

private lemma reachable_root_cayley {k : ℕ} (u : CayleyTreeVertex k) :
    (cayleyTreeGraph k).Reachable u (Sum.inl ()) := by
  cases u with
  | inl a => cases a; exact Reachable.refl _
  | inr p =>
    rcases p with ⟨i, l⟩
    induction l with
    | nil =>
      have hadj : (cayleyTreeGraph k).Adj (Sum.inr (i, [])) (Sum.inl ()) :=
        Or.inl ⟨by simp, rfl⟩
      exact hadj.reachable
    | cons a l' ih =>
      have hadj : (cayleyTreeGraph k).Adj (Sum.inr (i, a :: l')) (Sum.inr (i, l')) :=
        Or.inl ⟨by simp, rfl⟩
      exact hadj.reachable.trans ih

private lemma cayley_down_walk_strict {k : ℕ} {u v : CayleyTreeVertex k}
    (p : (cayleyTreeGraph k).Walk u v) (hp : p.IsTrail) (hne : ¬ p.Nil)
    (hdown : p.snd ≠ Sum.inl () ∧ u = cayleyParent p.snd) :
    cayleyDepth u < cayleyDepth v ∧ v ≠ Sum.inl () ∧ p.penultimate = cayleyParent v := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hne
  | @cons u w v hadj q ih =>
    simp only [Walk.snd_cons] at hdown
    have hlt1 : cayleyDepth u < cayleyDepth w := by
      have := cayleyDepth_parent hdown.1
      rw [← hdown.2] at this
      omega
    rcases q with _ | @⟨_, z, v, hadj2, q'⟩
    · simp only [Walk.penultimate_cons_nil]
      exact ⟨hlt1, hdown⟩
    · have hnot_nil2 : ¬ (Walk.cons hadj2 q').Nil := by simp
      have hp_cons := (Walk.isTrail_def _).1 hp
      rw [Walk.edges_cons, List.nodup_cons] at hp_cons
      have hp2 : (Walk.cons hadj2 q').IsTrail := (Walk.isTrail_def _).2 hp_cons.2
      have hne_edge : s(u, w) ∉ (Walk.cons hadj2 q').edges := hp_cons.1
      have hne_uz : z ≠ u := by
        intro hzu
        apply hne_edge
        rw [Walk.edges_cons, List.mem_cons]
        left
        rw [hzu, Sym2.eq_swap]
      have hadj2' :
          (w ≠ Sum.inl () ∧ z = cayleyParent w) ∨ (z ≠ Sum.inl () ∧ w = cayleyParent z) :=
        hadj2
      have hdown2 :
          (Walk.cons hadj2 q').snd ≠ Sum.inl () ∧ w = cayleyParent (Walk.cons hadj2 q').snd := by
        simp only [Walk.snd_cons]
        rcases hadj2' with ⟨_, hzw⟩ | ⟨hz_ne, hwz⟩
        · exact absurd (hzw.trans hdown.2.symm) hne_uz
        · exact ⟨hz_ne, hwz⟩
      obtain ⟨hlt2, hv_ne, hpen2⟩ := ih hp2 hnot_nil2 hdown2
      have hpen_eq : (Walk.cons hadj (Walk.cons hadj2 q')).penultimate =
          (Walk.cons hadj2 q').penultimate :=
        Walk.penultimate_cons_of_not_nil hadj (Walk.cons hadj2 q') hnot_nil2
      exact ⟨hlt1.trans hlt2, hv_ne, hpen_eq.trans hpen2⟩

/-- The explicit graph `cayleyTreeGraph k` is a Cayley tree of order `k` for every `k : ℕ`. -/
theorem isCayleyTree_cayleyTreeGraph (k : ℕ) : IsCayleyTree (cayleyTreeGraph k) k := by
  refine ⟨⟨⟨fun u v ↦ (reachable_root_cayley u).trans (reachable_root_cayley v).symm⟩, ?_⟩, ?_⟩
  · intro v c hc
    have hnot_nil : ¬ c.Nil := hc.not_nil
    have hadj_snd : (v ≠ Sum.inl () ∧ c.snd = cayleyParent v) ∨
        (c.snd ≠ Sum.inl () ∧ v = cayleyParent c.snd) := c.adj_snd hnot_nil
    rcases hadj_snd with ⟨hv_ne, hsnd_par⟩ | ⟨hsnd_ne, hv_par⟩
    · have hrev_trail : c.reverse.IsTrail := hc.isTrail.reverse
      have hrev_not_nil : ¬ c.reverse.Nil := by simp [hnot_nil]
      have hadj_pen : (c.penultimate ≠ Sum.inl () ∧ v = cayleyParent c.penultimate) ∨
          (v ≠ Sum.inl () ∧ c.penultimate = cayleyParent v) := c.adj_penultimate hnot_nil
      have hrev_down : c.reverse.snd ≠ Sum.inl () ∧ v = cayleyParent c.reverse.snd := by
        rw [Walk.snd_reverse]
        rcases hadj_pen with ⟨hpen_ne, hv_pen⟩ | ⟨_, hpen_par⟩
        · exact ⟨hpen_ne, hv_pen⟩
        · exact absurd (hpen_par.trans hsnd_par.symm) hc.snd_ne_penultimate.symm
      obtain ⟨hlt, _, _⟩ := cayley_down_walk_strict c.reverse hrev_trail hrev_not_nil hrev_down
      omega
    · obtain ⟨hlt, _, _⟩ := cayley_down_walk_strict c hc.isTrail hnot_nil ⟨hsnd_ne, hv_par⟩
      omega
  · intro u
    have hfin_eq : (cayleyTreeGraph k).neighborFinset u = cayleyNeighborFinset u := by
      ext w
      rw [mem_neighborFinset, mem_cayleyNeighborFinset_iff]
    rw [degree, hfin_eq]
    cases u with
    | inl a =>
      cases a
      simp only [cayleyNeighborFinset]
      rw [Finset.card_image_of_injective _
          (fun i j h ↦ by injection h with h'; exact (Prod.mk.inj h').1),
        Finset.card_fin]
    | inr p =>
      rcases p with ⟨i, l⟩
      let children : Finset (CayleyTreeVertex k) :=
        Finset.univ.image (fun a : Fin k ↦ Sum.inr (i, a :: l))
      have hinj :
          Function.Injective (fun a : Fin k ↦ (Sum.inr (i, a :: l) : CayleyTreeVertex k)) := by
        intro a b h
        injection h with h'
        have h'' := (Prod.mk.inj h').2
        exact (List.cons.inj h'').1
      have hpar_not_mem : cayleyParent (Sum.inr (i, l)) ∉ children := by
        simp only [children, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro a ha
        have hdep := congrArg cayleyDepth ha
        have hdep_par := cayleyDepth_parent (u := Sum.inr (i, l)) (by simp)
        simp only [cayleyDepth, List.length_cons] at hdep hdep_par
        omega
      change (insert (cayleyParent (Sum.inr (i, l))) children).card = k + 1
      rw [Finset.card_insert_of_notMem hpar_not_mem, Finset.card_image_of_injective _ hinj,
        Finset.card_fin]

/-! ### Countable-State `wand` Graph, Admissible Configurations & Hamiltonian -/

/-- Adjacency relation of the countable-state graph $\mathrm{wand}$ on $\mathbb{Z}$:
each even vertex $2i$ is adjacent to $2i-1$ and $2i+1$, and each odd vertex $2i+1$ is adjacent
to $2i$, $2i+1$ (a self-loop), and $2i+2$. -/
def wandAdj (u v : ℤ) : Prop :=
  (Even u ∧ (v = u - 1 ∨ v = u + 1)) ∨ (¬ Even u ∧ (v = u - 1 ∨ v = u ∨ v = u + 1))

/-- Unfolding characterization of `wandAdj`. -/
@[simp, grind =]
theorem wandAdj_iff (u v : ℤ) :
    wandAdj u v ↔
      (Even u ∧ (v = u - 1 ∨ v = u + 1)) ∨ (¬ Even u ∧ (v = u - 1 ∨ v = u ∨ v = u + 1)) := by
  rfl

/-- Symmetry of `wandAdj`. -/
theorem wandAdj_symm : Std.Symm wandAdj where
  symm u v h := by
    rw [wandAdj_iff] at h ⊢
    rcases h with ⟨hu, rfl | rfl⟩ | ⟨hu, rfl | rfl | rfl⟩
    · right; refine ⟨?_, Or.inr (Or.inr (by ring))⟩
      rintro ⟨k, hk⟩; rcases hu with ⟨m, hm⟩; omega
    · right; refine ⟨?_, Or.inl (by ring)⟩
      rintro ⟨k, hk⟩; rcases hu with ⟨m, hm⟩; omega
    · left; refine ⟨?_, Or.inr (by ring)⟩
      rcases Int.even_or_odd u with hev | ⟨m, rfl⟩
      · exact absurd hev hu
      · exact ⟨m, by ring⟩
    · exact Or.inr ⟨hu, Or.inr (Or.inl rfl)⟩
    · left; refine ⟨?_, Or.inl (by ring)⟩
      rcases Int.even_or_odd u with hev | ⟨m, rfl⟩
      · exact absurd hev hu
      · exact ⟨m + 1, by ring⟩

/-- Neighbors of an even integer `2 * i` in `wandAdj`. -/
theorem wandAdj_two_mul (i v : ℤ) :
    wandAdj (2 * i) v ↔ v = 2 * i - 1 ∨ v = 2 * i + 1 := by
  simp [wandAdj_iff]

/-- Neighbors of an odd integer `2 * i + 1` in `wandAdj`. -/
theorem wandAdj_two_mul_add_one (i v : ℤ) :
    wandAdj (2 * i + 1) v ↔ v = 2 * i ∨ v = 2 * i + 1 ∨ v = 2 * i + 2 := by
  have hnot_even : ¬ Even (2 * i + 1) := by
    rintro ⟨m, hm⟩
    omega
  rw [wandAdj_iff]
  simp only [hnot_even, false_and, not_false_eq_true, true_and, false_or, add_sub_cancel_right]
  have h2 : 2 * i + 1 + 1 = 2 * i + 2 := by ring
  rw [h2]

/-- A configuration $\sigma : V \to \mathbb{Z}$ on `T` is $\mathrm{wand}$-admissible
($\sigma \in \Omega^{\mathrm{wand}}$) if adjacent tree vertices map to $\mathrm{wand}$-adjacent
spin states. -/
def IsWandAdmissible {V : Type*} (T : SimpleGraph V) (σ : V → ℤ) : Prop :=
  ∀ ⦃x y : V⦄, T.Adj x y → wandAdj (σ x) (σ y)

/-- Characterization of `IsWandAdmissible`. -/
theorem isWandAdmissible_iff {V : Type*} (T : SimpleGraph V) (σ : V → ℤ) :
    IsWandAdmissible T σ ↔ ∀ ⦃x y : V⦄, T.Adj x y → wandAdj (σ x) (σ y) := by
  rfl

/-- Hamiltonian $H^\lambda_G(\sigma)$ of the $\mathrm{wand}$-Hard-Core model: equals
$J \sum_{x \in V} \ln \lambda_{\sigma(x)}$ on $\Omega^{\mathrm{wand}}$ (for summable families)
and $+\infty$ outside $\Omega^{\mathrm{wand}}$. -/
noncomputable def hamiltonian {V : Type*} (T : SimpleGraph V) (lam : ℤ → ℝ) (J : ℝ)
    (σ : V → ℤ) : EReal := by
  classical
  exact if IsWandAdmissible T σ then ((J * ∑' x : V, Real.log (lam (σ x)) : ℝ) : EReal) else ⊤

/-- Unfolding lemma for `hamiltonian`. -/
theorem hamiltonian_def {V : Type*} (T : SimpleGraph V) (lam : ℤ → ℝ) (J : ℝ) (σ : V → ℤ) :
    hamiltonian T lam J σ =
      by
        classical
        exact if IsWandAdmissible T σ then
          ((J * ∑' x : V, Real.log (lam (σ x)) : ℝ) : EReal)
        else ⊤ := by
  rfl

/-- Value of `hamiltonian` on an admissible configuration. -/
@[simp]
theorem hamiltonian_of_admissible {V : Type*} {T : SimpleGraph V} {lam : ℤ → ℝ} {J : ℝ}
    {σ : V → ℤ} (hσ : IsWandAdmissible T σ) :
    hamiltonian T lam J σ = ((J * ∑' x : V, Real.log (lam (σ x)) : ℝ) : EReal) := by
  classical
  unfold hamiltonian
  exact ite_eq_left_iff.mpr fun h ↦ absurd hσ h

/-- Value of `hamiltonian` on a non-admissible configuration. -/
@[simp]
theorem hamiltonian_of_not_admissible {V : Type*} {T : SimpleGraph V} {lam : ℤ → ℝ} {J : ℝ}
    {σ : V → ℤ} (hσ : ¬ IsWandAdmissible T σ) :
    hamiltonian T lam J σ = ⊤ := by
  classical
  unfold hamiltonian
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hσ

/-! ### Boundary-Law Equations & Non-Probability Gibbs Measures -/

/-- Full Cayley-tree boundary-law system on `(T, x₀)` normalized at spin state `0`. -/
def IsBoundaryLaw {V : Type*} (T : SimpleGraph V) (x₀ : V) (lam : ℤ → ℝ)
    (z : V → ℤ → ℝ) : Prop :=
  (∀ x i, 0 < z x i) ∧ (∀ x, z x 0 = 1) ∧
    ∀ x ≠ x₀, ∀ (S : Finset V), (S : Set V) = directSuccessors T x₀ x → ∀ i : ℤ,
      z x (2 * i + 1) =
        lam (2 * i + 1) *
          ∏ y ∈ S, (z y (2 * i) + z y (2 * i + 1) + z y (2 * i + 2)) / (z y (-1) + z y 1) ∧
      z x (2 * i) =
        lam (2 * i) *
          ∏ y ∈ S, (z y (2 * i - 1) + z y (2 * i + 1)) / (z y (-1) + z y 1)

/-- Unfolding lemma for `IsBoundaryLaw`. -/
theorem isBoundaryLaw_def {V : Type*} (T : SimpleGraph V) (x₀ : V) (lam : ℤ → ℝ)
    (z : V → ℤ → ℝ) :
    IsBoundaryLaw T x₀ lam z ↔
      (∀ x i, 0 < z x i) ∧ (∀ x, z x 0 = 1) ∧
        ∀ x ≠ x₀, ∀ (S : Finset V), (S : Set V) = directSuccessors T x₀ x → ∀ i : ℤ,
          z x (2 * i + 1) =
            lam (2 * i + 1) *
              ∏ y ∈ S, (z y (2 * i) + z y (2 * i + 1) + z y (2 * i + 2)) / (z y (-1) + z y 1) ∧
          z x (2 * i) =
            lam (2 * i) *
              ∏ y ∈ S, (z y (2 * i - 1) + z y (2 * i + 1)) / (z y (-1) + z y 1) := by
  rfl

/-- Boundary-law neighbor sum at vertex `y` for spin `s : ℤ` in the $\mathrm{wand}$ graph:
equals `z y (s - 1) + z y (s + 1)` when `s` is even, and
`z y (s - 1) + z y s + z y (s + 1)` when `s` is odd. -/
def wandBranchSum {V : Type*} (z : V → ℤ → ℝ) (y : V) (s : ℤ) : ℝ :=
  if Even s then z y (s - 1) + z y (s + 1) else z y (s - 1) + z y s + z y (s + 1)

/-- Unfolding lemma for `wandBranchSum`. -/
theorem wandBranchSum_def {V : Type*} (z : V → ℤ → ℝ) (y : V) (s : ℤ) :
    wandBranchSum z y s =
      if Even s then z y (s - 1) + z y (s + 1) else z y (s - 1) + z y s + z y (s + 1) := by
  rfl

/-- Evaluation of `wandBranchSum` at an even spin `2 * i`. -/
@[simp]
theorem wandBranchSum_two_mul {V : Type*} (z : V → ℤ → ℝ) (y : V) (i : ℤ) :
    wandBranchSum z y (2 * i) = z y (2 * i - 1) + z y (2 * i + 1) := by
  simp [wandBranchSum_def]

/-- Evaluation of `wandBranchSum` at an odd spin `2 * i + 1`. -/
@[simp]
theorem wandBranchSum_two_mul_add_one {V : Type*} (z : V → ℤ → ℝ) (y : V) (i : ℤ) :
    wandBranchSum z y (2 * i + 1) = z y (2 * i) + z y (2 * i + 1) + z y (2 * i + 2) := by
  have hodd : ¬ Even (2 * i + 1) := by rintro ⟨m, hm⟩; omega
  have h1 : 2 * i + 1 - 1 = 2 * i := by ring
  have h2 : 2 * i + 1 + 1 = 2 * i + 2 := by ring
  rw [wandBranchSum_def, ite_eq_right_iff.mpr fun h ↦ absurd h hodd, h1, h2]

/-- Unnormalized finite-volume Boltzmann–boundary-law weight on configurations `σ : Λ → ℤ` over a
finite vertex set `Λ : Finset V` in `(T, x₀)`: equals zero unless `σ` is $\mathrm{wand}$-admissible
inside `Λ`, and otherwise multiplies interior activities `lam (σ x)` over `x ∈ Λ` by the
boundary-law ratio factors across every edge from `x ∈ Λ` to a direct successor `y ∉ Λ`. -/
noncomputable def finiteVolumeWeight {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (x₀ : V)
    (lam : ℤ → ℝ) (z : V → ℤ → ℝ) (Λ : Finset V) (σ : Λ → ℤ) : ℝ≥0∞ := by
  classical
  exact if ∀ x y : Λ, T.Adj x.1 y.1 → wandAdj (σ x) (σ y) then
    (∏ x : Λ,
      ENNReal.ofReal (lam (σ x)) *
        ∏ y ∈ (T.neighborFinset x.1).filter (fun y ↦ T.dist x₀ x.1 < T.dist x₀ y ∧ y ∉ Λ),
          ENNReal.ofReal (wandBranchSum z y (σ x) / (z y (-1) + z y 1)))
  else 0

/-- Unfolding lemma for `finiteVolumeWeight`. -/
theorem finiteVolumeWeight_def {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (x₀ : V)
    (lam : ℤ → ℝ) (z : V → ℤ → ℝ) (Λ : Finset V) (σ : Λ → ℤ) :
    finiteVolumeWeight T x₀ lam z Λ σ =
      by
        classical
        exact if ∀ x y : Λ, T.Adj x.1 y.1 → wandAdj (σ x) (σ y) then
          (∏ x : Λ,
            ENNReal.ofReal (lam (σ x)) *
              ∏ y ∈ (T.neighborFinset x.1).filter (fun y ↦ T.dist x₀ x.1 < T.dist x₀ y ∧ y ∉ Λ),
                ENNReal.ofReal (wandBranchSum z y (σ x) / (z y (-1) + z y 1)))
        else 0 := by
  rfl

/-- Unnormalized finite-volume measure on `Λ → ℤ` induced by a boundary law `z` via summation of
point masses weighted by `finiteVolumeWeight`. -/
noncomputable def finiteVolumeGibbsMeasure {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (x₀ : V) (lam : ℤ → ℝ) (z : V → ℤ → ℝ) (Λ : Finset V) : Measure (Λ → ℤ) :=
  Measure.sum fun σ : Λ → ℤ ↦ finiteVolumeWeight T x₀ lam z Λ σ • Measure.dirac σ

/-- Unfolding lemma for `finiteVolumeGibbsMeasure`. -/
theorem finiteVolumeGibbsMeasure_def {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (x₀ : V) (lam : ℤ → ℝ) (z : V → ℤ → ℝ) (Λ : Finset V) :
    finiteVolumeGibbsMeasure T x₀ lam z Λ =
      Measure.sum fun σ : Λ → ℤ ↦ finiteVolumeWeight T x₀ lam z Λ σ • Measure.dirac σ := by
  rfl

/-- A measure `μ : Measure (V → ℤ)` is a (non-probability) Gibbs measure on `(T, x₀)` associated
with a boundary law `z` if `z` satisfies `IsBoundaryLaw T x₀ lam z` and for every finite connected
rooted subtree `Λ` containing `x₀`, the cylinder marginal of `μ` on `Λ` is positively proportional
to `finiteVolumeGibbsMeasure T x₀ lam z Λ`. -/
def IsGibbsMeasureOfBoundaryLaw {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (x₀ : V)
    (lam : ℤ → ℝ) (z : V → ℤ → ℝ) (μ : Measure (V → ℤ)) : Prop :=
  IsBoundaryLaw T x₀ lam z ∧
    ∀ (Λ : Finset V), x₀ ∈ Λ → (T.induce (Λ : Set V)).Connected →
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
        ∀ S : Set (Λ → ℤ), MeasurableSet S →
          μ (cylinder Λ S) = c * finiteVolumeGibbsMeasure T x₀ lam z Λ S

/-- Unfolding lemma for `IsGibbsMeasureOfBoundaryLaw`. -/
theorem isGibbsMeasureOfBoundaryLaw_def {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (x₀ : V)
    (lam : ℤ → ℝ) (z : V → ℤ → ℝ) (μ : Measure (V → ℤ)) :
    IsGibbsMeasureOfBoundaryLaw T x₀ lam z μ ↔
      IsBoundaryLaw T x₀ lam z ∧
        ∀ (Λ : Finset V), x₀ ∈ Λ → (T.induce (Λ : Set V)).Connected →
          ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
            ∀ S : Set (Λ → ℤ), MeasurableSet S →
              μ (cylinder Λ S) = c * finiteVolumeGibbsMeasure T x₀ lam z Λ S := by
  rfl

/-- Translation-invariant boundary-law recursion on a Cayley tree of order `k`. -/
def IsTISolution (k : ℕ) (lam : ℤ → ℝ) (z : ℤ → ℝ) : Prop :=
  (∀ i : ℤ, 0 < z i) ∧
    ∀ i : ℤ,
      z (2 * i + 1) =
        lam (2 * i + 1) * ((z (2 * i) + z (2 * i + 1) + z (2 * i + 2)) / (z (-1) + z 1)) ^ k ∧
      z (2 * i) =
        lam (2 * i) * ((z (2 * i - 1) + z (2 * i + 1)) / (z (-1) + z 1)) ^ k

/-- Unfolding lemma for `IsTISolution`. -/
theorem isTISolution_def (k : ℕ) (lam : ℤ → ℝ) (z : ℤ → ℝ) :
    IsTISolution k lam z ↔
      (∀ i : ℤ, 0 < z i) ∧
      ∀ i : ℤ,
        z (2 * i + 1) =
          lam (2 * i + 1) * ((z (2 * i) + z (2 * i + 1) + z (2 * i + 2)) / (z (-1) + z 1)) ^ k ∧
        z (2 * i) =
          lam (2 * i) * ((z (2 * i - 1) + z (2 * i + 1)) / (z (-1) + z 1)) ^ k := by
  rfl

/-- Normalized translation-invariant boundary law (`z 0 = 1`, `lam 0 = 1`). -/
def IsTIBoundaryLaw (k : ℕ) (lam : ℤ → ℝ) (z : ℤ → ℝ) : Prop :=
  IsTISolution k lam z ∧ z 0 = 1 ∧ lam 0 = 1

/-- Unfolding lemma for `IsTIBoundaryLaw`. -/
theorem isTIBoundaryLaw_def (k : ℕ) (lam : ℤ → ℝ) (z : ℤ → ℝ) :
    IsTIBoundaryLaw k lam z ↔ IsTISolution k lam z ∧ z 0 = 1 ∧ lam 0 = 1 := by
  rfl

/-- Every normalized translation-invariant boundary law defines a full Cayley-tree boundary law
via `fun _ ↦ z`. -/
theorem IsTIBoundaryLaw.toBoundaryLaw {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {k : ℕ}
    (hT : IsCayleyTree T k) (x₀ : V) {lam : ℤ → ℝ} {z : ℤ → ℝ}
    (hz : IsTIBoundaryLaw k lam z) :
    IsBoundaryLaw T x₀ lam (fun _ ↦ z) := by
  refine ⟨fun _ i ↦ hz.1.1 i, fun _ ↦ hz.2.1, fun x hx S hS i ↦ ?_⟩
  obtain ⟨S₀, hS₀_set, hS₀_card⟩ := hT.exists_finset_directSuccessors hx
  have hS_eq : S = S₀ := Finset.coe_inj.1 (hS.trans hS₀_set.symm)
  have hcard : S.card = k := hS_eq ▸ hS₀_card
  obtain ⟨hodd, heven⟩ := hz.1.2 i
  refine ⟨?_, ?_⟩
  · rw [Finset.prod_const, hcard]
    exact hodd
  · rw [Finset.prod_const, hcard]
    exact heven

/-- $2$-periodic tree boundary-law recursion on a Cayley tree of order `k`. -/
def IsTwoPeriodicTreeSolution (k : ℕ) (lam : ℤ → ℝ) (z zt : ℤ → ℝ) : Prop :=
  (∀ i : ℤ, 0 < z i) ∧ (∀ i : ℤ, 0 < zt i) ∧
    ∀ i : ℤ,
      z (2 * i + 1) =
        lam (2 * i + 1) *
          ((zt (2 * i) + zt (2 * i + 1) + zt (2 * i + 2)) / (zt (-1) + zt 1)) ^ k ∧
      zt (2 * i + 1) =
        lam (2 * i + 1) *
          ((z (2 * i) + z (2 * i + 1) + z (2 * i + 2)) / (z (-1) + z 1)) ^ k ∧
      z (2 * i) =
        lam (2 * i) * ((zt (2 * i - 1) + zt (2 * i + 1)) / (zt (-1) + zt 1)) ^ k ∧
      zt (2 * i) =
        lam (2 * i) * ((z (2 * i - 1) + z (2 * i + 1)) / (z (-1) + z 1)) ^ k

/-- Unfolding lemma for `IsTwoPeriodicTreeSolution`. -/
theorem isTwoPeriodicTreeSolution_def (k : ℕ) (lam : ℤ → ℝ) (z zt : ℤ → ℝ) :
    IsTwoPeriodicTreeSolution k lam z zt ↔
      (∀ i : ℤ, 0 < z i) ∧ (∀ i : ℤ, 0 < zt i) ∧
      ∀ i : ℤ,
        z (2 * i + 1) =
          lam (2 * i + 1) *
            ((zt (2 * i) + zt (2 * i + 1) + zt (2 * i + 2)) / (zt (-1) + zt 1)) ^ k ∧
        zt (2 * i + 1) =
          lam (2 * i + 1) *
            ((z (2 * i) + z (2 * i + 1) + z (2 * i + 2)) / (z (-1) + z 1)) ^ k ∧
        z (2 * i) =
          lam (2 * i) * ((zt (2 * i - 1) + zt (2 * i + 1)) / (zt (-1) + zt 1)) ^ k ∧
        zt (2 * i) =
          lam (2 * i) * ((z (2 * i - 1) + z (2 * i + 1)) / (z (-1) + z 1)) ^ k := by
  rfl

/-- Normalized $2$-periodic tree boundary law (`z 0 = 1`, `zt 0 = 1`, `lam 0 = 1`). -/
def IsTwoPeriodicTreeBoundaryLaw (k : ℕ) (lam : ℤ → ℝ) (z zt : ℤ → ℝ) : Prop :=
  IsTwoPeriodicTreeSolution k lam z zt ∧ z 0 = 1 ∧ zt 0 = 1 ∧ lam 0 = 1

/-- Unfolding lemma for `IsTwoPeriodicTreeBoundaryLaw`. -/
theorem isTwoPeriodicTreeBoundaryLaw_def (k : ℕ) (lam : ℤ → ℝ) (z zt : ℤ → ℝ) :
    IsTwoPeriodicTreeBoundaryLaw k lam z zt ↔
      IsTwoPeriodicTreeSolution k lam z zt ∧ z 0 = 1 ∧ zt 0 = 1 ∧ lam 0 = 1 := by
  rfl

/-- Every normalized $2$-periodic tree boundary law `(z, zt)` defines a full Cayley-tree
boundary law via distance parity from `x₀`. -/
theorem IsTwoPeriodicTreeBoundaryLaw.toBoundaryLaw {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {k : ℕ} (hT : IsCayleyTree T k) (x₀ : V) {lam : ℤ → ℝ} {z zt : ℤ → ℝ}
    (hz : IsTwoPeriodicTreeBoundaryLaw k lam z zt) :
    IsBoundaryLaw T x₀ lam (fun x ↦ if Even (T.dist x₀ x) then z else zt) := by
  refine ⟨fun x i ↦ ?_, fun x ↦ ?_, fun x hx S hS i ↦ ?_⟩
  · dsimp only
    split_ifs
    · exact hz.1.1 i
    · exact hz.1.2.1 i
  · dsimp only
    split_ifs
    · exact hz.2.1
    · exact hz.2.2.1
  · obtain ⟨S₀, hS₀_set, hS₀_card⟩ := hT.exists_finset_directSuccessors hx
    have hS_eq : S = S₀ := Finset.coe_inj.1 (hS.trans hS₀_set.symm)
    have hcard : S.card = k := hS_eq ▸ hS₀_card
    obtain ⟨h1, h2, h3, h4⟩ := hz.1.2.2 i
    by_cases hev : Even (T.dist x₀ x)
    · have hy_odd : ∀ y ∈ S, ¬ Even (T.dist x₀ y) := by
        intro y hy
        rw [← Finset.mem_coe, hS, mem_directSuccessors_iff] at hy
        exact (tree_adj_dist_parity hT.1 x₀ hy.1).2.1 hev
      simp only [hev, ↓reduceIte]
      have hprod1 :
          ∏ y ∈ S, ((if Even (T.dist x₀ y) then z else zt) (2 * i) +
            (if Even (T.dist x₀ y) then z else zt) (2 * i + 1) +
            (if Even (T.dist x₀ y) then z else zt) (2 * i + 2)) /
            ((if Even (T.dist x₀ y) then z else zt) (-1) +
            (if Even (T.dist x₀ y) then z else zt) 1) =
            ((zt (2 * i) + zt (2 * i + 1) + zt (2 * i + 2)) / (zt (-1) + zt 1)) ^ k := by
        calc ∏ y ∈ S, _ =
              ∏ _y ∈ S, (zt (2 * i) + zt (2 * i + 1) + zt (2 * i + 2)) / (zt (-1) + zt 1) := by
                refine Finset.prod_congr rfl fun y hy ↦ ?_
                simp [hy_odd y hy]
          _ = ((zt (2 * i) + zt (2 * i + 1) + zt (2 * i + 2)) / (zt (-1) + zt 1)) ^ k := by
                rw [Finset.prod_const, hcard]
      have hprod2 :
          ∏ y ∈ S, ((if Even (T.dist x₀ y) then z else zt) (2 * i - 1) +
            (if Even (T.dist x₀ y) then z else zt) (2 * i + 1)) /
            ((if Even (T.dist x₀ y) then z else zt) (-1) +
            (if Even (T.dist x₀ y) then z else zt) 1) =
            ((zt (2 * i - 1) + zt (2 * i + 1)) / (zt (-1) + zt 1)) ^ k := by
        calc ∏ y ∈ S, _ =
              ∏ _y ∈ S, (zt (2 * i - 1) + zt (2 * i + 1)) / (zt (-1) + zt 1) := by
                refine Finset.prod_congr rfl fun y hy ↦ ?_
                simp [hy_odd y hy]
          _ = ((zt (2 * i - 1) + zt (2 * i + 1)) / (zt (-1) + zt 1)) ^ k := by
                rw [Finset.prod_const, hcard]
      exact ⟨by rw [hprod1]; exact h1, by rw [hprod2]; exact h3⟩
    · have hy_even : ∀ y ∈ S, Even (T.dist x₀ y) := by
        intro y hy
        rw [← Finset.mem_coe, hS, mem_directSuccessors_iff] at hy
        exact not_not.1 ((mt (tree_adj_dist_parity hT.1 x₀ hy.1).2.2) hev)
      simp only [hev, ↓reduceIte]
      have hprod1 :
          ∏ y ∈ S, ((if Even (T.dist x₀ y) then z else zt) (2 * i) +
            (if Even (T.dist x₀ y) then z else zt) (2 * i + 1) +
            (if Even (T.dist x₀ y) then z else zt) (2 * i + 2)) /
            ((if Even (T.dist x₀ y) then z else zt) (-1) +
            (if Even (T.dist x₀ y) then z else zt) 1) =
            ((z (2 * i) + z (2 * i + 1) + z (2 * i + 2)) / (z (-1) + z 1)) ^ k := by
        calc ∏ y ∈ S, _ =
              ∏ _y ∈ S, (z (2 * i) + z (2 * i + 1) + z (2 * i + 2)) / (z (-1) + z 1) := by
                refine Finset.prod_congr rfl fun y hy ↦ ?_
                simp [hy_even y hy]
          _ = ((z (2 * i) + z (2 * i + 1) + z (2 * i + 2)) / (z (-1) + z 1)) ^ k := by
                rw [Finset.prod_const, hcard]
      have hprod2 :
          ∏ y ∈ S, ((if Even (T.dist x₀ y) then z else zt) (2 * i - 1) +
            (if Even (T.dist x₀ y) then z else zt) (2 * i + 1)) /
            ((if Even (T.dist x₀ y) then z else zt) (-1) +
            (if Even (T.dist x₀ y) then z else zt) 1) =
            ((z (2 * i - 1) + z (2 * i + 1)) / (z (-1) + z 1)) ^ k := by
        calc ∏ y ∈ S, _ =
              ∏ _y ∈ S, (z (2 * i - 1) + z (2 * i + 1)) / (z (-1) + z 1) := by
                refine Finset.prod_congr rfl fun y hy ↦ ?_
                simp [hy_even y hy]
          _ = ((z (2 * i - 1) + z (2 * i + 1)) / (z (-1) + z 1)) ^ k := by
                rw [Finset.prod_const, hcard]
      exact ⟨by rw [hprod1]; exact h2, by rw [hprod2]; exact h4⟩

/-! ### Periodicity in Spin Space, Normalisability & Critical Activities -/

/-- A sequence `z : ℤ → ℝ` is `q`-periodic if `0 < q` and `z (i + q) = z i` for all `i : ℤ`. -/
def IsSpinPeriodic (q : ℕ) (z : ℤ → ℝ) : Prop :=
  0 < q ∧ ∀ i : ℤ, z (i + q) = z i

/-- Unfolding lemma for `IsSpinPeriodic`. -/
@[simp, grind =]
theorem isSpinPeriodic_iff (q : ℕ) (z : ℤ → ℝ) :
    IsSpinPeriodic q z ↔ 0 < q ∧ ∀ i : ℤ, z (i + q) = z i := by
  rfl

/-- A Gibbs measure `μ : Measure (V → ℤ)` associated with a translation-invariant boundary law `z`
is `q`-periodic in spin space if `z` is `q`-periodic (`IsSpinPeriodic q z`). -/
def IsQPeriodicTIGibbsMeasure {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (x₀ : V)
    (lam : ℤ → ℝ) (q : ℕ) (z : ℤ → ℝ) (μ : Measure (V → ℤ)) : Prop :=
  IsTIBoundaryLaw (T.degree x₀ - 1) lam z ∧ IsSpinPeriodic q z ∧
    IsGibbsMeasureOfBoundaryLaw T x₀ lam (fun _ ↦ z) μ

/-- Unfolding lemma for `IsQPeriodicTIGibbsMeasure`. -/
theorem isQPeriodicTIGibbsMeasure_def {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (x₀ : V)
    (lam : ℤ → ℝ) (q : ℕ) (z : ℤ → ℝ) (μ : Measure (V → ℤ)) :
    IsQPeriodicTIGibbsMeasure T x₀ lam q z μ ↔
      IsTIBoundaryLaw (T.degree x₀ - 1) lam z ∧ IsSpinPeriodic q z ∧
        IsGibbsMeasureOfBoundaryLaw T x₀ lam (fun _ ↦ z) μ := by
  rfl

/-- An ordered pair of sequences `(z, zt)` is `q`-periodic if `0 < q` and
`(z (i + q), zt (i + q)) = (z i, zt i)` for all `i : ℤ`. -/
def IsPairSpinPeriodic (q : ℕ) (z zt : ℤ → ℝ) : Prop :=
  0 < q ∧ ∀ i : ℤ, z (i + q) = z i ∧ zt (i + q) = zt i

/-- Unfolding lemma for `IsPairSpinPeriodic`. -/
@[simp, grind =]
theorem isPairSpinPeriodic_iff (q : ℕ) (z zt : ℤ → ℝ) :
    IsPairSpinPeriodic q z zt ↔ 0 < q ∧ ∀ i : ℤ, z (i + q) = z i ∧ zt (i + q) = zt i := by
  rfl

/-- A Gibbs measure `μ : Measure (V → ℤ)` associated with a $2$-periodic tree boundary law `(z, zt)`
is `q`-periodic in spin space if `(z, zt)` satisfies `IsPairSpinPeriodic q z zt`. -/
def IsQPeriodicTwoPeriodicGibbsMeasure {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (x₀ : V)
    (lam : ℤ → ℝ) (q : ℕ) (z zt : ℤ → ℝ) (μ : Measure (V → ℤ)) : Prop :=
  IsTwoPeriodicTreeBoundaryLaw (T.degree x₀ - 1) lam z zt ∧ IsPairSpinPeriodic q z zt ∧
    IsGibbsMeasureOfBoundaryLaw T x₀ lam (fun x ↦ if Even (T.dist x₀ x) then z else zt) μ

/-- Unfolding lemma for `IsQPeriodicTwoPeriodicGibbsMeasure`. -/
theorem isQPeriodicTwoPeriodicGibbsMeasure_def {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (x₀ : V) (lam : ℤ → ℝ) (q : ℕ) (z zt : ℤ → ℝ) (μ : Measure (V → ℤ)) :
    IsQPeriodicTwoPeriodicGibbsMeasure T x₀ lam q z zt μ ↔
      IsTwoPeriodicTreeBoundaryLaw (T.degree x₀ - 1) lam z zt ∧ IsPairSpinPeriodic q z zt ∧
        IsGibbsMeasureOfBoundaryLaw T x₀ lam (fun x ↦ if Even (T.dist x₀ x) then z else zt) μ := by
  rfl

/-- Normalisability of a boundary-law sequence `z : ℤ → ℝ` (summability over $\mathbb{Z}$). -/
def IsNormalisable (z : ℤ → ℝ) : Prop :=
  Summable z

/-- Unfolding lemma for `IsNormalisable`. -/
@[simp, grind =]
theorem isNormalisable_iff (z : ℤ → ℝ) : IsNormalisable z ↔ Summable z := by
  rfl

/-- Any `q`-periodic sequence `z : ℤ → ℝ` normalized at `z 0 = 1` fails to be summable, so its
corresponding Gibbs measure is non-normalisable. -/
theorem not_isNormalisable_of_isSpinPeriodic {q : ℕ} {z : ℤ → ℝ}
    (hper : IsSpinPeriodic q z) (hz0 : z 0 = 1) : ¬ IsNormalisable z := by
  rw [isNormalisable_iff]
  intro hsum
  have htend : Tendsto z cofinite (𝓝 0) := hsum.tendsto_cofinite_zero
  have hev : ∀ᶠ i : ℤ in cofinite, dist (z i) 0 < (1 / 2 : ℝ) :=
    Metric.tendsto_nhds.1 htend (1 / 2) (by norm_num)
  rw [Filter.eventually_cofinite] at hev
  have hval : ∀ m : ℕ, z ((m : ℤ) * (q : ℤ)) = 1 := by
    intro m
    induction m with
    | zero => simpa using hz0
    | succ m ih =>
      have heq : ((m + 1 : ℕ) : ℤ) * (q : ℤ) = (m : ℤ) * (q : ℤ) + (q : ℤ) := by
        push_cast
        ring
      rw [heq, hper.2, ih]
  have hsub : Set.range (fun m : ℕ ↦ (m : ℤ) * (q : ℤ)) ⊆ {i : ℤ | ¬ dist (z i) 0 < 1 / 2} := by
    rintro _ ⟨m, rfl⟩
    simp [hval m]
    norm_num
  have hinf : (Set.range (fun m : ℕ ↦ (m : ℤ) * (q : ℤ))).Infinite := by
    refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
    have hq_ne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hper.1)
    exact Nat.cast_injective (mul_right_cancel₀ hq_ne hmn)
  exact hinf (hev.subset hsub)

/-- Canonical $2$-periodic activity sequence with $\lambda_{2i} = 1$ and
$\lambda_{2i+1} = \lambda$. -/
def q2Activity (lam : ℝ) (i : ℤ) : ℝ :=
  if Even i then 1 else lam

/-- Unfolding lemma for `q2Activity`. -/
theorem q2Activity_def (lam : ℝ) :
    q2Activity lam = fun i : ℤ ↦ if Even i then 1 else lam := by rfl

/-- Evaluation of `q2Activity`. -/
@[simp, grind =]
theorem q2Activity_apply (lam : ℝ) (i : ℤ) :
    q2Activity lam i = if Even i then 1 else lam := by rfl

/-- Canonical $2$-periodic boundary-law sequence with $z_{2i} = 1$ and $z_{2i+1} = a$. -/
def q2Seq (a : ℝ) (i : ℤ) : ℝ :=
  if Even i then 1 else a

/-- Unfolding lemma for `q2Seq`. -/
theorem q2Seq_def (a : ℝ) :
    q2Seq a = fun i : ℤ ↦ if Even i then 1 else a := by rfl

/-- Evaluation of `q2Seq`. -/
@[simp, grind =]
theorem q2Seq_apply (a : ℝ) (i : ℤ) :
    q2Seq a i = if Even i then 1 else a := by rfl

/-- General $4$-periodic activity sequence $(1, \lambda_1, \lambda_2, \lambda_3)$ modulo $4$. -/
def q4GeneralActivity (l₁ l₂ l₃ : ℝ) (j : ℤ) : ℝ :=
  if j % 4 = 0 then 1 else if j % 4 = 1 then l₁ else if j % 4 = 2 then l₂ else l₃

/-- Unfolding lemma for `q4GeneralActivity`. -/
theorem q4GeneralActivity_def (l₁ l₂ l₃ : ℝ) :
    q4GeneralActivity l₁ l₂ l₃ = fun j : ℤ ↦
      if j % 4 = 0 then 1 else if j % 4 = 1 then l₁ else if j % 4 = 2 then l₂ else l₃ := by rfl

/-- Evaluation of `q4GeneralActivity`. -/
@[simp, grind =]
theorem q4GeneralActivity_apply (l₁ l₂ l₃ : ℝ) (j : ℤ) :
    q4GeneralActivity l₁ l₂ l₃ j =
      if j % 4 = 0 then 1 else if j % 4 = 1 then l₁ else if j % 4 = 2 then l₂ else l₃ := by rfl

/-- Symmetric $4$-periodic activity sequence $(1, \lambda, \lambda_2, \lambda)$ modulo $4$. -/
def q4Activity (lam lam2 : ℝ) (i : ℤ) : ℝ :=
  if i % 4 = 0 then 1 else if i % 4 = 2 then lam2 else lam

/-- Unfolding lemma for `q4Activity`. -/
theorem q4Activity_def (lam lam2 : ℝ) :
    q4Activity lam lam2 = fun i : ℤ ↦
      if i % 4 = 0 then 1 else if i % 4 = 2 then lam2 else lam := by rfl

/-- Evaluation of `q4Activity`. -/
@[simp, grind =]
theorem q4Activity_apply (lam lam2 : ℝ) (i : ℤ) :
    q4Activity lam lam2 i =
      if i % 4 = 0 then 1 else if i % 4 = 2 then lam2 else lam := by rfl

/-- Agreement between `q4Activity lam gamma` and `q4GeneralActivity lam gamma lam`. -/
theorem q4Activity_eq_q4GeneralActivity (lam gamma : ℝ) :
    q4Activity lam gamma = q4GeneralActivity lam gamma lam := by
  ext j
  simp only [q4Activity_apply, q4GeneralActivity_apply]
  rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with h | h | h | h <;>
    simp [h]

/-- Canonical $4$-periodic boundary-law sequence $(1, a, \gamma, b)$ modulo $4$. -/
def q4Seq (gamma a b : ℝ) (i : ℤ) : ℝ :=
  if i % 4 = 0 then 1 else if i % 4 = 1 then a else if i % 4 = 2 then gamma else b

/-- Unfolding lemma for `q4Seq`. -/
theorem q4Seq_def (gamma a b : ℝ) :
    q4Seq gamma a b = fun i : ℤ ↦
      if i % 4 = 0 then 1 else if i % 4 = 1 then a else if i % 4 = 2 then gamma else b := by rfl

/-- Evaluation of `q4Seq`. -/
@[simp, grind =]
theorem q4Seq_apply (gamma a b : ℝ) (i : ℤ) :
    q4Seq gamma a b i =
      if i % 4 = 0 then 1 else if i % 4 = 1 then a else if i % 4 = 2 then gamma else b := by rfl

/-- Critical activity $\lambda_{cr}^{(1)}(k, \lambda_2) = \frac{2^k(\lambda_2 + 1)}{(k-1)k^k}$
for $4$-periodic translation-invariant boundary laws. -/
noncomputable def lambdaCr1 (k : ℕ) (lam2 : ℝ) : ℝ :=
  2 ^ k * (lam2 + 1) / (((k : ℝ) - 1) * (k : ℝ) ^ k)

/-- Unfolding lemma for `lambdaCr1`. -/
theorem lambdaCr1_def (k : ℕ) (lam2 : ℝ) :
    lambdaCr1 k lam2 = 2 ^ k * (lam2 + 1) / (((k : ℝ) - 1) * (k : ℝ) ^ k) := by
  rfl

/-- Critical activity $\lambda_{cr}^{(2)}(k) = \frac{2^{k+1}(k-1)^{k+1}}{k^k}$ for
$2$-periodic boundary laws on the Cayley tree with spin period $2$. -/
noncomputable def lambdaCr2 (k : ℕ) : ℝ :=
  2 ^ (k + 1) * ((k : ℝ) - 1) ^ (k + 1) / (k : ℝ) ^ k

/-- Unfolding lemma for `lambdaCr2`. -/
theorem lambdaCr2_def (k : ℕ) :
    lambdaCr2 k = 2 ^ (k + 1) * ((k : ℝ) - 1) ^ (k + 1) / (k : ℝ) ^ k := by
  rfl

/-- Critical activity $\lambda_{cr}^{(3)}(k, \gamma) = \frac{2^k(\gamma + 1)(k-1)^{k+1}}{k^k}$
for $4$-periodic boundary laws on the invariant set $I_4$. -/
noncomputable def lambdaCr3 (k : ℕ) (gamma : ℝ) : ℝ :=
  2 ^ k * (gamma + 1) * ((k : ℝ) - 1) ^ (k + 1) / (k : ℝ) ^ k

/-- Unfolding lemma for `lambdaCr3`. -/
theorem lambdaCr3_def (k : ℕ) (gamma : ℝ) :
    lambdaCr3 k gamma = 2 ^ k * (gamma + 1) * ((k : ℝ) - 1) ^ (k + 1) / (k : ℝ) ^ k := by
  rfl

/-- At $\gamma = 1$, $\lambda_{cr}^{(3)}(k, 1)$ coincides with $\lambda_{cr}^{(2)}(k)$. -/
theorem lambdaCr3_one_eq_lambdaCr2 (k : ℕ) : lambdaCr3 k 1 = lambdaCr2 k := by
  simp only [lambdaCr3, lambdaCr2]
  ring

end Papers.arxiv_2307_03432
