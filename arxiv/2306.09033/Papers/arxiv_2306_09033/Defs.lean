module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoham Letzter, Natasha Morrison, "Directed
   cycles with zero weight in Zpk", arXiv:2306.09033, https://arxiv.org/abs/2306.09033, DOI:
   https://doi.org/10.1016/j.jctb.2024.05.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Additive.ZeroSumFree

/-!
# Core Definitions for Zero-Weight Directed Cycles in $\mathbb{Z}_p^k$

Core definitions and basic APIs for Letzter and Morrison, *Directed cycles with zero weight in
$\mathbb{Z}_p^k$* (`arXiv:2306.09033`): loopless complete digraphs, directed path and cycle
weights, zero-sum cycle numbers $f(A)$ and $f_p(k)$, reduced multisets and $h_p(k)$,
sumset stabilizers, and gadgets.

## Main declarations

- `completeLooplessDigraph`: the loopless complete digraph on a vertex type `V`.
- `pathEdges`, `pathWeight`, `cycleEdges`, `cycleWeight`: edges and weights of directed paths
  and cycles.
- `HasZeroSumCycle`, `HasZeroSumCycleProp`, `zeroSumCycleNum`, `fp`: zero-sum cycles and the
  extremal functions $f(A)$ and $f_p(k) = f(\mathbb{Z}_p^k)$.
- `IsReduced`, `hp`: reduced multisets and the extremal function $h_p(k)$, together with basic
  structural properties (`obs:reduced` items (i)–(iv) and cardinality bounds).
- `sumsetStabilizer`, `sumsetStabilizerSubmodule`: the stabilizer subgroup/subspace
  $B = \{x : x + \Sigma(S) = \Sigma(S)\}$.
- `Gadget`, `Gadget.verts`, `Gadget.val`: gadgets rooted at distinct vertices $(u, v)$.

## Source correspondence

- Section 1 (`sec:intro`), `zero-cycle4.tex:180-225`: $f(A)$, zero-sum cycles.
- Section 2 (`sec:reduced`), `zero-cycle4.tex:226-288`: $\Sigma(S)$, reduced multisets, $h_p(k)$,
  and `obs:reduced` (`itm:identity`, `itm:cont-reduced`, `itm:reduced-subset`, `itm:reduced-map`).
- Section 3 (`sec:gad`), `zero-cycle4.tex:337-345,422-428`: gadgets and stabilizers $B_i$.

## Formalization Notes

None in the core definitions; see `README.md#formalization-notes` for discrepancies in
subsequent lemmas.
-/

section SubsumFinsetFallback

open scoped Pointwise

namespace Multiset

@[expose]
public def subsumFinset {G : Type*} [AddCommMonoid G] [DecidableEq G] (S : Multiset G) :
    Finset G :=
  S.powerset.toFinset.image Multiset.sum

public lemma subsumFinset_def {G : Type*} [AddCommMonoid G] [DecidableEq G] (S : Multiset G) :
    S.subsumFinset = S.powerset.toFinset.image Multiset.sum := rfl

public lemma mem_subsumFinset {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {S : Multiset G} {x : G} : x ∈ S.subsumFinset ↔ ∃ T ≤ S, T.sum = x := by
  simp [subsumFinset_def]

public lemma subsumFinset_mono {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {S' S : Multiset G} (h : S' ≤ S) : S'.subsumFinset ⊆ S.subsumFinset := by
  intro x hx
  obtain ⟨T, hT, rfl⟩ := mem_subsumFinset.mp hx
  exact mem_subsumFinset.mpr ⟨T, hT.trans h, rfl⟩

@[simp]
public lemma subsumFinset_zero {G : Type*} [AddCommMonoid G] [DecidableEq G] :
    (0 : Multiset G).subsumFinset = {0} := by
  ext x
  simp [mem_subsumFinset, eq_comm]

public lemma subsumFinset_cons {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (x : G) (S : Multiset G) :
    (x ::ₘ S).subsumFinset = S.subsumFinset ∪ (x +ᵥ S.subsumFinset) := by
  ext y
  simp only [mem_subsumFinset, Finset.mem_union, Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨T, hT, rfl⟩
    by_cases hxT : x ∈ T
    · refine Or.inr ⟨(T.erase x).sum, ⟨T.erase x, ?_, rfl⟩, ?_⟩
      · simpa using Multiset.erase_le_erase x hT
      · conv_rhs => rw [← Multiset.cons_erase hxT, Multiset.sum_cons]
    · refine Or.inl ⟨T, Multiset.le_iff_count.mpr fun a ↦ ?_, rfl⟩
      by_cases ha : a = x
      · subst ha; simp [Multiset.count_eq_zero_of_notMem hxT]
      · have hca := Multiset.le_iff_count.mp hT a
        rwa [Multiset.count_cons_of_ne ha] at hca
  · rintro (⟨T, hT, rfl⟩ | ⟨z, ⟨T, hT, rfl⟩, rfl⟩)
    · exact ⟨T, hT.trans (Multiset.le_cons_self S x), rfl⟩
    · exact ⟨x ::ₘ T, Multiset.cons_le_cons x hT, by simp⟩

public lemma subsumFinset_map_fin {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {u : ℕ} (f : Fin u → G) :
    (Finset.univ.val.map f).subsumFinset =
      Finset.univ.powerset.image (fun I : Finset (Fin u) ↦ ∑ i ∈ I, f i) := by
  ext x
  simp only [mem_subsumFinset, Finset.mem_image, Finset.mem_powerset, Finset.subset_univ,
    true_and]
  constructor
  · rintro ⟨T, hT, rfl⟩
    have hex : ∀ {S : Multiset (Fin u)} {Q : Multiset G},
        Q ≤ S.map f → ∃ R ≤ S, R.map f = Q := by
      intro S Q hQ
      induction Q using Multiset.induction generalizing S with
      | empty => exact ⟨0, Multiset.zero_le S, rfl⟩
      | cons b Q ih =>
        have hb : b ∈ S.map f := Multiset.mem_of_le hQ (Multiset.mem_cons_self b Q)
        obtain ⟨a, haS, rfl⟩ := Multiset.mem_map.mp hb
        obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem haS
        rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at hQ
        obtain ⟨R, hRS', rfl⟩ := ih hQ
        exact ⟨a ::ₘ R, Multiset.cons_le_cons a hRS', Multiset.map_cons f a R⟩
    obtain ⟨R, hR, rfl⟩ := hex hT
    have hRnodup : R.Nodup := Multiset.nodup_of_le hR Finset.univ.nodup
    exact ⟨⟨R, hRnodup⟩, rfl⟩
  · rintro ⟨I, rfl⟩
    exact ⟨I.val.map f, Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ I)), rfl⟩

end Multiset

end SubsumFinsetFallback

namespace Papers.arxiv_2306_09033

open scoped Pointwise

public section

section DigraphWeights

variable {V : Type*} {A : Type*}

/-- The loopless complete digraph on `V`, where `u` is adjacent to `v` iff `u ≠ v`. -/
def completeLooplessDigraph (V : Type*) : Digraph V :=
  (Digraph.completeDigraph V).loopless

lemma completeLooplessDigraph_def (V : Type*) :
    completeLooplessDigraph V = (Digraph.completeDigraph V).loopless := by rfl

@[simp]
theorem completeLooplessDigraph_adj (u v : V) :
    (completeLooplessDigraph V).Adj u v ↔ u ≠ v := by
  simp [completeLooplessDigraph_def, Digraph.loopless_adj, Digraph.completeDigraph]

theorem isLoopless_completeLooplessDigraph (V : Type*) :
    (completeLooplessDigraph V).IsLoopless := by
  rw [completeLooplessDigraph_def]
  exact Digraph.isLoopless_loopless _

/-- The list of directed edges along a vertex list representing a directed path. -/
def pathEdges : List V → List (V × V)
  | [] => []
  | [_] => []
  | u :: v :: rest => (u, v) :: pathEdges (v :: rest)

@[simp] lemma pathEdges_nil : pathEdges ([] : List V) = [] := by rfl
@[simp] lemma pathEdges_singleton (u : V) : pathEdges [u] = [] := by rfl
@[simp] lemma pathEdges_cons_cons (u v : V) (rest : List V) :
    pathEdges (u :: v :: rest) = (u, v) :: pathEdges (v :: rest) := by rfl

/-- The list of directed edges around a vertex list representing a directed cycle, including the
closing edge from the last vertex back to the first. -/
def cycleEdges : List V → List (V × V)
  | [] => []
  | u :: rest => pathEdges ((u :: rest) ++ [u])

@[simp] lemma cycleEdges_nil : cycleEdges ([] : List V) = [] := by rfl

lemma cycleEdges_cons (u : V) (rest : List V) :
    cycleEdges (u :: rest) = pathEdges ((u :: rest) ++ [u]) := by rfl

/-- The total weight of the edges along a directed path `P` under weighting `w`. -/
def pathWeight [AddCommMonoid A] (w : V → V → A) (P : List V) : A :=
  ((pathEdges P).map fun e ↦ w e.1 e.2).sum

lemma pathWeight_def [AddCommMonoid A] (w : V → V → A) (P : List V) :
    pathWeight w P = ((pathEdges P).map fun e ↦ w e.1 e.2).sum := by rfl

@[simp] lemma pathWeight_nil [AddCommMonoid A] (w : V → V → A) :
    pathWeight w [] = 0 := by rfl

@[simp] lemma pathWeight_singleton [AddCommMonoid A] (w : V → V → A) (u : V) :
    pathWeight w [u] = 0 := by rfl

@[simp] lemma pathWeight_cons_cons [AddCommMonoid A] (w : V → V → A) (u v : V) (rest : List V) :
    pathWeight w (u :: v :: rest) = w u v + pathWeight w (v :: rest) := by rfl

/-- The total weight of the edges around a directed cycle `C` under weighting `w`. -/
def cycleWeight [AddCommMonoid A] (w : V → V → A) (C : List V) : A :=
  ((cycleEdges C).map fun e ↦ w e.1 e.2).sum

lemma cycleWeight_def [AddCommMonoid A] (w : V → V → A) (C : List V) :
    cycleWeight w C = ((cycleEdges C).map fun e ↦ w e.1 e.2).sum := by rfl

@[simp] lemma cycleWeight_nil [AddCommMonoid A] (w : V → V → A) :
    cycleWeight w [] = 0 := by rfl

lemma cycleWeight_cons [AddCommMonoid A] (w : V → V → A) (u : V) (rest : List V) :
    cycleWeight w (u :: rest) = pathWeight w ((u :: rest) ++ [u]) := by rfl

lemma pathWeight_append_cons [AddCommMonoid A] (w : V → V → A) :
    ∀ (P : List V) (v : V) (Q : List V),
      pathWeight w (P ++ v :: Q) = pathWeight w (P ++ [v]) + pathWeight w (v :: Q)
  | [], _, _ => by simp
  | [u], v, Q => by simp
  | u :: x :: rest, v, Q => by
      have ih := pathWeight_append_cons w (x :: rest) v Q
      simp only [List.cons_append, pathWeight_cons_cons] at ih ⊢
      rw [ih, add_assoc]

lemma pathWeight_append_singleton [AddCommMonoid A] (w : V → V → A) :
    ∀ (P : List V) (hP : P ≠ []) (u : V),
      pathWeight w (P ++ [u]) = pathWeight w P + w (P.getLast hP) u
  | [], hP, _ => absurd rfl hP
  | [v], _, u => by simp
  | v :: x :: rest, _, u => by
      have ih := pathWeight_append_singleton w (x :: rest) (List.cons_ne_nil x rest) u
      simp only [List.cons_append, pathWeight_cons_cons,
        List.getLast_cons (List.cons_ne_nil x rest)] at ih ⊢
      rw [ih, add_assoc]

lemma pathWeight_append_tail [AddCommMonoid A] (w : V → V → A) {P Q : List V} {v : V}
    (hP : P.getLast? = some v) (hQ : Q.head? = some v) :
    pathWeight w (P ++ Q.tail) = pathWeight w P + pathWeight w Q := by
  cases Q with
  | nil => simp at hQ
  | cons q Q' =>
    simp only [List.head?_cons, Option.some.injEq] at hQ
    subst hQ
    have hPne : P ≠ [] := by
      intro h; simp [h] at hP
    have hPlast : P.getLast hPne = q := by
      rw [List.getLast?_eq_some_getLast hPne] at hP
      exact Option.some.inj hP
    have hPeq : P = P.dropLast ++ [q] := by
      rw [← hPlast]; exact (List.dropLast_append_getLast hPne).symm
    conv_lhs => rw [hPeq, List.append_assoc]
    simp only [List.tail_cons, List.singleton_append]
    rw [pathWeight_append_cons, ← hPeq]

lemma pathEdges_map {W : Type*} (f : V → W) :
    ∀ P : List V, pathEdges (P.map f) = (pathEdges P).map fun e ↦ (f e.1, f e.2)
  | [] => by rfl
  | [_] => by rfl
  | u :: v :: rest => by
      have ih := pathEdges_map f (v :: rest)
      simp only [List.map_cons, pathEdges_cons_cons] at ih ⊢
      rw [ih]

lemma pathWeight_map {W : Type*} [AddCommMonoid A] (f : V → W) (w : W → W → A) (P : List V) :
    pathWeight w (P.map f) = pathWeight (fun u v ↦ w (f u) (f v)) P := by
  simp only [pathWeight_def, pathEdges_map, List.map_map, Function.comp_def]

lemma cycleWeight_map {W : Type*} [AddCommMonoid A] (f : V → W) (w : W → W → A) :
    ∀ C : List V, cycleWeight w (C.map f) = cycleWeight (fun u v ↦ w (f u) (f v)) C
  | [] => by rfl
  | u :: rest => by
      simp only [List.map_cons, cycleWeight_cons]
      have h : (f u :: rest.map f) ++ [f u] = ((u :: rest) ++ [u]).map f := by simp
      rw [h, pathWeight_map]

lemma pathWeight_potential_shift [AddCommGroup A] (w : V → V → A) (φ : V → A) :
    ∀ (P : List V) (u v : V), P.head? = some u → P.getLast? = some v →
      pathWeight (fun x y ↦ w x y + φ x - φ y) P = pathWeight w P + φ u - φ v
  | [], _, _, hu, _ => by simp at hu
  | [x], u, v, hu, hv => by
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hu hv
      subst hu hv; simp
  | x :: y :: rest, u, v, hu, hv => by
      simp only [List.head?_cons, Option.some.injEq] at hu
      subst hu
      have hv' : (y :: rest).getLast? = some v := by
        simpa [List.getLast?_cons_cons] using hv
      rw [pathWeight_cons_cons, pathWeight_cons_cons,
        pathWeight_potential_shift w φ (y :: rest) y v rfl hv']
      abel

lemma cycleWeight_potential_shift [AddCommGroup A] (w : V → V → A) (φ : V → A) :
    ∀ C : List V, cycleWeight (fun x y ↦ w x y + φ x - φ y) C = cycleWeight w C
  | [] => by rfl
  | u :: rest => by
      rw [cycleWeight_cons, cycleWeight_cons]
      have hhead : ((u :: rest) ++ [u]).head? = some u := rfl
      have hlast : ((u :: rest) ++ [u]).getLast? = some u := by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u [])]
        rfl
      rw [pathWeight_potential_shift w φ ((u :: rest) ++ [u]) u u hhead hlast]
      abel

lemma mem_pathEdges_mem {P : List V} {e : V × V} :
    e ∈ pathEdges P → e.1 ∈ P ∧ e.2 ∈ P := by
  induction P with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v rest' =>
      rw [pathEdges_cons_cons, List.mem_cons]
      rintro (rfl | h)
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem u List.mem_cons_self⟩
      · obtain ⟨h1, h2⟩ := ih h
        exact ⟨List.mem_cons_of_mem u h1, List.mem_cons_of_mem u h2⟩

lemma mem_cycleEdges_mem {C : List V} {e : V × V} :
    e ∈ cycleEdges C → e.1 ∈ C ∧ e.2 ∈ C := by
  cases C with
  | nil => simp
  | cons u rest =>
    rw [cycleEdges_cons]
    intro h
    obtain ⟨h1, h2⟩ := mem_pathEdges_mem h
    simp only [List.mem_append, List.mem_singleton] at h1 h2
    exact ⟨h1.elim id (fun h' ↦ h' ▸ List.mem_cons_self),
      h2.elim id (fun h' ↦ h' ▸ List.mem_cons_self)⟩

lemma pathWeight_congr [AddCommMonoid A] {w₁ w₂ : V → V → A} {P : List V}
    (h : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → w₁ u v = w₂ u v)
    (hP : (completeLooplessDigraph V).IsDirectedPath P) :
    pathWeight w₁ P = pathWeight w₂ P := by
  induction P with
  | nil => rfl
  | cons u rest ih =>
    cases rest with
    | nil => rfl
    | cons v rest' =>
      rw [pathWeight_cons_cons, pathWeight_cons_cons]
      have huv : u ≠ v := by
        have hc := hP.isChain
        rw [List.isChain_cons_cons] at hc
        exact (completeLooplessDigraph_adj u v).mp hc.1
      have h1 : w₁ u v = w₂ u v :=
        h u List.mem_cons_self v (List.mem_cons_of_mem u List.mem_cons_self) huv
      have hrest : (completeLooplessDigraph V).IsDirectedPath (v :: rest') := by
        rw [Digraph.isDirectedPath_def]
        refine ⟨List.cons_ne_nil v rest', (List.nodup_cons.mp hP.nodup).2, ?_⟩
        exact (List.isChain_cons_cons.mp hP.isChain).2
      rw [h1, ih (fun a ha b hb hab ↦ h a (List.mem_cons_of_mem u ha) b
        (List.mem_cons_of_mem u hb) hab) hrest]

lemma cycleWeight_congr [AddCommMonoid A] {w₁ w₂ : V → V → A} {C : List V}
    (h : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → w₁ u v = w₂ u v)
    (hC : (completeLooplessDigraph V).IsDirectedCycle C) :
    cycleWeight w₁ C = cycleWeight w₂ C := by
  cases C with
  | nil => exact absurd rfl hC.ne_nil
  | cons u rest =>
    rw [cycleWeight_cons, cycleWeight_cons,
      pathWeight_append_singleton w₁ (u :: rest) (List.cons_ne_nil u rest) u,
      pathWeight_append_singleton w₂ (u :: rest) (List.cons_ne_nil u rest) u]
    have hP : pathWeight w₁ (u :: rest) = pathWeight w₂ (u :: rest) :=
      pathWeight_congr h hC.isDirectedPath
    have hlu : (u :: rest).getLast (List.cons_ne_nil u rest) ≠ u :=
      (completeLooplessDigraph_adj _ _).mp hC.adj_getLast_head
    have hmem : (u :: rest).getLast (List.cons_ne_nil u rest) ∈ u :: rest :=
      List.getLast_mem (List.cons_ne_nil u rest)
    rw [hP, h _ hmem u List.mem_cons_self hlu]

end DigraphWeights

section ZeroSumCycles

variable {V W : Type*} {A : Type*}

/-- A weighting `w` of the loopless complete digraph on `V` has a zero-sum directed cycle. -/
def HasZeroSumCycle [AddCommMonoid A] (w : V → V → A) : Prop :=
  ∃ C : List V, (completeLooplessDigraph V).IsDirectedCycle C ∧ cycleWeight w C = 0

lemma hasZeroSumCycle_def [AddCommMonoid A] (w : V → V → A) :
    HasZeroSumCycle w =
      ∃ C : List V, (completeLooplessDigraph V).IsDirectedCycle C ∧ cycleWeight w C = 0 := by rfl

theorem hasZeroSumCycle_iff [AddCommMonoid A] (w : V → V → A) :
    HasZeroSumCycle w ↔
      ∃ C : List V, (completeLooplessDigraph V).IsDirectedCycle C ∧ cycleWeight w C = 0 := Iff.rfl

theorem HasZeroSumCycle.of_injective [AddCommMonoid A] {f : V → W} (hf : Function.Injective f)
    {w : W → W → A} (h : HasZeroSumCycle (fun u v ↦ w (f u) (f v))) :
    HasZeroSumCycle w := by
  obtain ⟨C, hC, hw⟩ := h
  refine ⟨C.map f, ?_, by rwa [cycleWeight_map]⟩
  rw [Digraph.isDirectedCycle_def]
  have hne : C.map f ≠ [] := by
    intro hm
    exact hC.ne_nil (List.eq_nil_of_map_eq_nil hm)
  refine ⟨hne, hC.nodup.map hf, ?_, ?_⟩
  · rw [List.isChain_map]
    exact hC.isChain.imp fun {a b} hab ↦ by
      rw [completeLooplessDigraph_adj] at hab ⊢
      exact hf.ne hab
  · rw [List.getLast_map hne, List.head_map, completeLooplessDigraph_adj]
    exact hf.ne ((completeLooplessDigraph_adj _ _).mp hC.adj_getLast_head)

theorem hasZeroSumCycle_equiv [AddCommMonoid A] (e : V ≃ W) (w : W → W → A) :
    HasZeroSumCycle (fun u v ↦ w (e u) (e v)) ↔ HasZeroSumCycle w := by
  refine ⟨HasZeroSumCycle.of_injective e.injective, fun h ↦ ?_⟩
  have h' : HasZeroSumCycle (fun u v ↦ (fun x y ↦ w (e x) (e y)) (e.symm u) (e.symm v)) := by
    simpa using h
  exact HasZeroSumCycle.of_injective e.symm.injective h'

theorem hasZeroSumCycle_of_addHom_injective {B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (φ : A →+ B) (hφ : Function.Injective φ) {w : V → V → A} :
    HasZeroSumCycle (fun u v ↦ φ (w u v)) ↔ HasZeroSumCycle w := by
  have hwt : ∀ C : List V, cycleWeight (fun u v ↦ φ (w u v)) C = φ (cycleWeight w C) := by
    intro C
    simp only [cycleWeight_def, map_list_sum, List.map_map, Function.comp_def]
  constructor <;> rintro ⟨C, hC, hw⟩
  · exact ⟨C, hC, hφ (by rw [← hwt C, hw, map_zero])⟩
  · exact ⟨C, hC, by rw [hwt C, hw, map_zero]⟩

/-- Every weighting of the loopless complete digraph on `n` vertices into `A` admits a zero-sum
directed cycle. -/
def HasZeroSumCycleProp (A : Type*) [AddCommGroup A] (n : ℕ) : Prop :=
  ∀ w : Fin n → Fin n → A, HasZeroSumCycle w

lemma hasZeroSumCycleProp_def (A : Type*) [AddCommGroup A] (n : ℕ) :
    HasZeroSumCycleProp A n = ∀ w : Fin n → Fin n → A, HasZeroSumCycle w := by rfl

theorem hasZeroSumCycleProp_iff_forall_fintype.{u, v} (A : Type v) [AddCommGroup A] (n : ℕ) :
    HasZeroSumCycleProp A n ↔
      ∀ (V : Type u) [Fintype V], Fintype.card V = n → ∀ w : V → V → A, HasZeroSumCycle w := by
  constructor
  · intro h V _ hcard w
    let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hcard).symm
    exact (hasZeroSumCycle_equiv e w).mp (h fun i j ↦ w (e i) (e j))
  · intro h w
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    exact (hasZeroSumCycle_equiv e w).mp (h (ULift.{u} (Fin n)) hcard fun i j ↦ w (e i) (e j))

theorem HasZeroSumCycleProp.mono {A : Type*} [AddCommGroup A] {m n : ℕ} (hmn : m ≤ n)
    (hm : HasZeroSumCycleProp A m) : HasZeroSumCycleProp A n := by
  intro w
  exact HasZeroSumCycle.of_injective (Fin.castLE_injective hmn)
    (hm fun i j ↦ w (Fin.castLE hmn i) (Fin.castLE hmn j))

theorem HasZeroSumCycleProp.of_addEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) {n : ℕ} (h : HasZeroSumCycleProp A n) : HasZeroSumCycleProp B n := by
  intro w
  have hw := h (fun i j ↦ e.symm (w i j))
  have hiff := hasZeroSumCycle_of_addHom_injective e.toAddMonoidHom e.injective
    (w := fun i j ↦ e.symm (w i j))
  simpa using hiff.mpr hw

/-- The zero-sum cycle number $f(A)$: the minimum `n` such that every `A`-weighted loopless
complete digraph on `n` vertices has a zero-sum directed cycle. -/
noncomputable def zeroSumCycleNum (A : Type*) [AddCommGroup A] : ℕ :=
  sInf {n : ℕ | HasZeroSumCycleProp A n}

lemma zeroSumCycleNum_def (A : Type*) [AddCommGroup A] :
    zeroSumCycleNum A = sInf {n : ℕ | HasZeroSumCycleProp A n} := by rfl

theorem zeroSumCycleNum_le {A : Type*} [AddCommGroup A] {n : ℕ}
    (h : HasZeroSumCycleProp A n) : zeroSumCycleNum A ≤ n :=
  Nat.sInf_le h

theorem hasZeroSumCycleProp_zeroSumCycleNum {A : Type*} [AddCommGroup A]
    (hne : ∃ n, HasZeroSumCycleProp A n) : HasZeroSumCycleProp A (zeroSumCycleNum A) := by
  rw [zeroSumCycleNum_def]
  exact Nat.sInf_mem (s := {n : ℕ | HasZeroSumCycleProp A n}) hne

theorem zeroSumCycleNum_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    zeroSumCycleNum A = zeroSumCycleNum B := by
  simp only [zeroSumCycleNum_def]
  congr 1; ext n
  exact ⟨HasZeroSumCycleProp.of_addEquiv e, HasZeroSumCycleProp.of_addEquiv e.symm⟩

/-- Shorthand $f_p(k) := f(\mathbb{Z}_p^k)$. -/
noncomputable def fp (p k : ℕ) : ℕ :=
  zeroSumCycleNum (Fin k → ZMod p)

lemma fp_def (p k : ℕ) : fp p k = zeroSumCycleNum (Fin k → ZMod p) := by rfl

end ZeroSumCycles

section ReducedMultisets

variable {A B : Type*}

private lemma exists_le_of_le_map {α β : Type*} (f : α → β) {S : Multiset α} {Q : Multiset β}
    (hQ : Q ≤ S.map f) : ∃ R ≤ S, R.map f = Q := by
  induction Q using Multiset.induction generalizing S with
  | empty => exact ⟨0, Multiset.zero_le S, rfl⟩
  | cons b Q ih =>
    have hb : b ∈ S.map f := Multiset.mem_of_le hQ (Multiset.mem_cons_self b Q)
    obtain ⟨a, haS, rfl⟩ := Multiset.mem_map.mp hb
    obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem haS
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at hQ
    obtain ⟨R, hRS', rfl⟩ := ih hQ
    exact ⟨a ::ₘ R, Multiset.cons_le_cons a hRS', Multiset.map_cons f a R⟩

private lemma exists_add_split_of_le_add {α : Type*} {R T D : Multiset α}
    (hR : R ≤ T + D) : ∃ R₁ R₂ : Multiset α, R₁ ≤ T ∧ R₂ ≤ D ∧ R = R₁ + R₂ := by
  induction R using Multiset.induction generalizing T D with
  | empty => exact ⟨0, 0, Multiset.zero_le _, Multiset.zero_le _, rfl⟩
  | cons a R ih =>
    have ha : a ∈ T + D := Multiset.mem_of_le hR (Multiset.mem_cons_self a R)
    rcases Multiset.mem_add.mp ha with haT | haD
    · obtain ⟨T₀, rfl⟩ := Multiset.exists_cons_of_mem haT
      have hR' : R ≤ T₀ + D := by
        rw [Multiset.cons_add] at hR
        exact (Multiset.cons_le_cons_iff a).mp hR
      obtain ⟨R₁, R₂, h1, h2, rfl⟩ := ih hR'
      exact ⟨a ::ₘ R₁, R₂, Multiset.cons_le_cons a h1, h2, (Multiset.cons_add a R₁ R₂).symm⟩
    · obtain ⟨D₀, rfl⟩ := Multiset.exists_cons_of_mem haD
      have hR' : R ≤ T + D₀ := by
        rw [Multiset.add_cons] at hR
        exact (Multiset.cons_le_cons_iff a).mp hR
      obtain ⟨R₁, R₂, h1, h2, rfl⟩ := ih hR'
      exact ⟨R₁, a ::ₘ R₂, h1, Multiset.cons_le_cons a h2, (Multiset.add_cons a R₁ R₂).symm⟩

/-- A multiset `S` in an additive commutative monoid is *reduced* if removing any element
strictly decreases the set of subset sums $\Sigma(S)$. -/
def IsReduced [AddCommMonoid A] (S : Multiset A) : Prop :=
  ∀ s ∈ S, ∀ T : Multiset A, S = s ::ₘ T →
    ∃ x : A, (∃ R ≤ S, R.sum = x) ∧ ¬ ∃ R ≤ T, R.sum = x

lemma isReduced_def [AddCommMonoid A] (S : Multiset A) :
    IsReduced S =
      (∀ s ∈ S, ∀ T : Multiset A, S = s ::ₘ T →
        ∃ x : A, (∃ R ≤ S, R.sum = x) ∧ ¬ ∃ R ≤ T, R.sum = x) := by rfl

theorem isReduced_iff_card_subsumFinset [AddCommMonoid A] [DecidableEq A] {S : Multiset A} :
    IsReduced S ↔ ∀ s ∈ S, (S.erase s).subsumFinset.card < S.subsumFinset.card := by
  constructor
  · intro h s hs
    have hcons : S = s ::ₘ S.erase s := (Multiset.cons_erase hs).symm
    obtain ⟨x, hxS, hxT⟩ := h s hs (S.erase s) hcons
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Multiset.subsumFinset_mono (Multiset.erase_le s S), fun heq ↦ hxT ?_⟩)
    have : x ∈ (S.erase s).subsumFinset := by rw [heq]; exact Multiset.mem_subsumFinset.mpr hxS
    exact Multiset.mem_subsumFinset.mp this
  · intro h s hs T hST
    have hT : T = S.erase s := by
      rw [hST, Multiset.erase_cons_head]
    subst hT
    have hssub : (S.erase s).subsumFinset ⊂ S.subsumFinset :=
      Finset.ssubset_iff_of_subset (Multiset.subsumFinset_mono (Multiset.erase_le s S)) |>.mpr
        (by
          obtain ⟨x, hxS, hxE⟩ := Finset.exists_mem_notMem_of_card_lt_card (h s hs)
          exact ⟨x, hxS, hxE⟩)
    obtain ⟨x, hxS, hxE⟩ := Finset.exists_of_ssubset hssub
    exact ⟨x, Multiset.mem_subsumFinset.mp hxS, fun h' ↦ hxE (Multiset.mem_subsumFinset.mpr h')⟩

@[simp]
theorem isReduced_zero [AddCommMonoid A] : IsReduced (0 : Multiset A) := by
  intro s hs; simp at hs

/-- Observation `obs:reduced` (i) (`itm:identity`): a reduced multiset does not contain `0`. -/
theorem IsReduced.zero_notMem [AddCommMonoid A] {S : Multiset A} (hS : IsReduced S) :
    (0 : A) ∉ S := by
  intro h0
  obtain ⟨T, hT⟩ := Multiset.exists_cons_of_mem h0
  obtain ⟨x, ⟨R, hRS, rfl⟩, hxT⟩ := hS 0 h0 T hT
  apply hxT
  classical
  refine ⟨R.erase 0, ?_, ?_⟩
  · rw [hT] at hRS
    have h1 := Multiset.erase_le_erase (0 : A) hRS
    simpa using h1
  · by_cases h0R : (0 : A) ∈ R
    · have hc := Multiset.cons_erase h0R
      have hsum : (0 ::ₘ R.erase 0).sum = R.sum := by rw [hc]
      simpa using hsum
    · rw [Multiset.erase_of_notMem h0R]

/-- Observation `obs:reduced` (iii) (`itm:reduced-subset`): every submultiset of a reduced multiset
is reduced. -/
theorem IsReduced.mono [AddCommMonoid A] {S T : Multiset A} (hS : IsReduced S) (hTS : T ≤ S) :
    IsReduced T := by
  intro t ht T' hTT'
  obtain ⟨D, rfl⟩ := Multiset.le_iff_exists_add.mp hTS
  have htS : t ∈ T + D := Multiset.mem_add.mpr (Or.inl ht)
  have hcons : T + D = t ::ₘ (T' + D) := by rw [hTT', Multiset.cons_add]
  obtain ⟨x, ⟨R, hR, rfl⟩, hx⟩ := hS t htS (T' + D) hcons
  obtain ⟨R₁, R₂, hR₁, hR₂, rfl⟩ := exists_add_split_of_le_add hR
  refine ⟨R₁.sum, ⟨R₁, hR₁, rfl⟩, fun ⟨Q, hQ, hQsum⟩ ↦ hx ?_⟩
  refine ⟨Q + R₂, add_le_add hQ hR₂, ?_⟩
  rw [Multiset.sum_add, hQsum, Multiset.sum_add]

/-- Observation `obs:reduced` (ii) (`itm:cont-reduced`): every multiset contains a reduced
submultiset with the exact same subset sums. -/
theorem exists_reduced_subset_subsumFinset_eq [AddCommMonoid A] [DecidableEq A] (S : Multiset A) :
    ∃ S' ≤ S, IsReduced S' ∧ S'.subsumFinset = S.subsumFinset := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hred : IsReduced S
    · exact ⟨S, le_rfl, hred, rfl⟩
    · rw [isReduced_iff_card_subsumFinset] at hred
      push Not at hred
      obtain ⟨s, hs, hcard⟩ := hred
      have hsub : (S.erase s).subsumFinset ⊆ S.subsumFinset :=
        Multiset.subsumFinset_mono (Multiset.erase_le s S)
      have heq : (S.erase s).subsumFinset = S.subsumFinset :=
        Finset.eq_of_subset_of_card_le hsub hcard
      have hlt : (S.erase s).card < n := by
        rw [← hn, Multiset.card_erase_of_mem hs]
        exact Nat.sub_lt (Multiset.card_pos_iff_exists_mem.mpr ⟨s, hs⟩) Nat.one_pos
      obtain ⟨S', hS'le, hS'red, hS'eq⟩ := ih (S.erase s).card hlt (S.erase s) rfl
      exact ⟨S', hS'le.trans (Multiset.erase_le s S), hS'red, hS'eq.trans heq⟩

/-- Observation `obs:reduced` (iv) (`itm:reduced-map`): an injective additive homomorphism preserves
reducedness of multisets. -/
theorem IsReduced.map_of_injective [AddCommMonoid A] [AddCommMonoid B] {S : Multiset A}
    (hS : IsReduced S) (f : A →+ B) (hf : Function.Injective f) :
    IsReduced (S.map f) := by
  intro b hb T hcons
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
  obtain ⟨S', hS'⟩ := Multiset.exists_cons_of_mem ha
  have hT : T = S'.map f := by
    have : f a ::ₘ T = f a ::ₘ S'.map f := by rw [← hcons, hS', Multiset.map_cons]
    exact (Multiset.cons_inj_right (f a)).mp this
  subst hT
  obtain ⟨x, ⟨R, hR, rfl⟩, hx⟩ := hS a ha S' hS'
  refine ⟨f R.sum, ⟨R.map f, Multiset.map_le_map hR, by rw [map_multiset_sum]⟩, ?_⟩
  rintro ⟨Q, hQ, hQsum⟩
  obtain ⟨R', hR'le, rfl⟩ := exists_le_of_le_map f hQ
  rw [← map_multiset_sum] at hQsum
  exact hx ⟨R', hR'le, hf hQsum⟩

theorem isReduced_map_iff_of_injective [AddCommMonoid A] [AddCommMonoid B] {S : Multiset A}
    (f : A →+ B) (hf : Function.Injective f) :
    IsReduced (S.map f) ↔ IsReduced S := by
  refine ⟨fun h a ha T hcons ↦ ?_, fun h ↦ h.map_of_injective f hf⟩
  have hfa : f a ∈ S.map f := Multiset.mem_map_of_mem f ha
  have hcons' : S.map f = f a ::ₘ T.map f := by rw [hcons, Multiset.map_cons]
  obtain ⟨y, ⟨R, hR, rfl⟩, hy⟩ := h (f a) hfa (T.map f) hcons'
  obtain ⟨R₀, hR₀, rfl⟩ := exists_le_of_le_map f hR
  refine ⟨R₀.sum, ⟨R₀, hR₀, rfl⟩, fun ⟨Q, hQ, hQsum⟩ ↦ hy ?_⟩
  refine ⟨Q.map f, Multiset.map_le_map hQ, ?_⟩
  rw [← map_multiset_sum, ← map_multiset_sum, hQsum]

/-- Every reduced multiset `S` satisfies `|S| + 1 ≤ |Σ(S)|`. -/
theorem IsReduced.card_add_one_le_card_subsumFinset [AddCommMonoid A] [DecidableEq A]
    {S : Multiset A} (hS : IsReduced S) : S.card + 1 ≤ S.subsumFinset.card := by
  induction S using Multiset.induction with
  | empty => simp
  | cons a T ih =>
    have hT : IsReduced T := hS.mono (Multiset.le_cons_self T a)
    have hlt : T.subsumFinset.card < (a ::ₘ T).subsumFinset.card := by
      have h := (isReduced_iff_card_subsumFinset.mp hS) a (Multiset.mem_cons_self a T)
      simpa using h
    have h1 := ih hT
    simp only [Multiset.card_cons]
    omega

/-- In a finite additive commutative monoid `A`, every reduced multiset has cardinality strictly
less than `|A|`. -/
theorem IsReduced.card_lt_fintype_card [AddCommMonoid A] [Fintype A] {S : Multiset A}
    (hS : IsReduced S) : S.card < Fintype.card A := by
  classical
  have h1 := hS.card_add_one_le_card_subsumFinset
  have h2 : S.subsumFinset.card ≤ Fintype.card A := Finset.card_le_univ _
  omega

/-- The maximum size $h_p(k)$ of a reduced multiset in $\mathbb{Z}_p^k$. -/
noncomputable def hp (p k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ S : Multiset (Fin k → ZMod p), IsReduced S ∧ S.card = n}

lemma hp_def (p k : ℕ) :
    hp p k = sSup {n : ℕ | ∃ S : Multiset (Fin k → ZMod p), IsReduced S ∧ S.card = n} := by rfl

theorem bddAbove_reduced_card (p k : ℕ) [NeZero p] :
    BddAbove {n : ℕ | ∃ S : Multiset (Fin k → ZMod p), IsReduced S ∧ S.card = n} := by
  refine ⟨p ^ k, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  have h := hS.card_lt_fintype_card
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card p] at h
  omega

theorem IsReduced.card_le_hp {p k : ℕ} [NeZero p] {S : Multiset (Fin k → ZMod p)}
    (hS : IsReduced S) : S.card ≤ hp p k :=
  le_csSup (bddAbove_reduced_card p k) ⟨S, hS, rfl⟩

theorem exists_reduced_card_eq_hp (p k : ℕ) [NeZero p] :
    ∃ S : Multiset (Fin k → ZMod p), IsReduced S ∧ S.card = hp p k := by
  have hne : {n : ℕ | ∃ S : Multiset (Fin k → ZMod p), IsReduced S ∧ S.card = n}.Nonempty :=
    ⟨0, 0, isReduced_zero, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_reduced_card p k)

theorem hp_le_of_forall {p k m : ℕ}
    (h : ∀ S : Multiset (Fin k → ZMod p), IsReduced S → S.card ≤ m) :
    hp p k ≤ m :=
  csSup_le ⟨0, 0, isReduced_zero, rfl⟩ fun _ ⟨S, hS, hcard⟩ ↦ hcard ▸ h S hS

end ReducedMultisets

section Stabilizer

variable {A : Type*}

/-- The stabilizer subgroup $B(S) = \{x \in A : x + \Sigma(S) = \Sigma(S)\}$ of the subset-sum
set of a multiset `S`. -/
def sumsetStabilizer [AddCommGroup A] (S : Multiset A) : AddSubgroup A where
  carrier := {x : A | ∀ y : A, (∃ T ≤ S, T.sum = y) ↔ (∃ T ≤ S, T.sum = x + y)}
  zero_mem' y := by simp
  add_mem' {a b} ha hb y := by
    rw [add_assoc]
    exact (hb y).trans (ha (b + y))
  neg_mem' {a} ha y := by
    have h := ha (-a + y)
    rw [add_neg_cancel_left] at h
    exact h.symm

theorem mem_sumsetStabilizer_iff [AddCommGroup A] {S : Multiset A} {x : A} :
    x ∈ sumsetStabilizer S ↔ ∀ y : A, (∃ T ≤ S, T.sum = y) ↔ (∃ T ≤ S, T.sum = x + y) := Iff.rfl

theorem mem_sumsetStabilizer_iff_vadd [AddCommGroup A] [DecidableEq A] {S : Multiset A} {x : A} :
    x ∈ sumsetStabilizer S ↔ x +ᵥ S.subsumFinset = S.subsumFinset := by
  rw [mem_sumsetStabilizer_iff]
  constructor
  · intro h
    ext z
    simp only [Finset.mem_vadd_finset, vadd_eq_add, Multiset.mem_subsumFinset]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (h y).mp hy
    · intro hz
      refine ⟨-x + z, (h (-x + z)).mpr ?_, by abel⟩
      rwa [add_neg_cancel_left]
  · intro h y
    constructor
    · intro hy
      have hmem : x + y ∈ x +ᵥ S.subsumFinset :=
        Finset.mem_vadd_finset.mpr ⟨y, Multiset.mem_subsumFinset.mpr hy, rfl⟩
      rw [h] at hmem
      exact Multiset.mem_subsumFinset.mp hmem
    · intro hxy
      have hmem : x + y ∈ x +ᵥ S.subsumFinset := by
        rw [h]; exact Multiset.mem_subsumFinset.mpr hxy
      obtain ⟨z, hz, hzx⟩ := Finset.mem_vadd_finset.mp hmem
      have hzy : z = y := add_left_cancel hzx
      subst hzy
      exact Multiset.mem_subsumFinset.mp hz

theorem mem_subsumFinset_of_mem_sumsetStabilizer [AddCommGroup A] [DecidableEq A]
    {S : Multiset A} {x : A} (hx : x ∈ sumsetStabilizer S) : x ∈ S.subsumFinset := by
  have h := (mem_sumsetStabilizer_iff.mp hx) 0
  rw [add_zero] at h
  exact Multiset.mem_subsumFinset.mpr (h.mp ⟨0, Multiset.zero_le S, Multiset.sum_zero⟩)

theorem card_subsumFinset_lt_cons_of_notMem_sumsetStabilizer [AddCommGroup A] [DecidableEq A]
    {S : Multiset A} {x : A} (hx : x ∉ sumsetStabilizer S) :
    S.subsumFinset.card < (x ::ₘ S).subsumFinset.card := by
  rw [Multiset.subsumFinset_cons]
  rw [mem_sumsetStabilizer_iff_vadd] at hx
  have hne : ¬ (x +ᵥ S.subsumFinset ⊆ S.subsumFinset) := by
    intro hsub
    exact hx (Finset.eq_of_subset_of_card_le hsub (by simp))
  rw [Finset.not_subset] at hne
  obtain ⟨y, hy1, hy2⟩ := hne
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_union_left, fun heq ↦ hy2 (by rw [heq]; exact Finset.mem_union_right _ hy1)⟩)

/-- Over $\mathbb{F}_p$, the stabilizer subgroup $B(S)$ of a multiset $S \subseteq \mathbb{Z}_p^k$
is a linear subspace of $\mathbb{Z}_p^k$. -/
def sumsetStabilizerSubmodule {p k : ℕ} [Fact p.Prime] (S : Multiset (Fin k → ZMod p)) :
    Submodule (ZMod p) (Fin k → ZMod p) where
  toAddSubmonoid := (sumsetStabilizer S).toAddSubmonoid
  smul_mem' c x hx := by
    have hc : c • x = c.val • x := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [hc]
    exact (sumsetStabilizer S).nsmul_mem hx c.val

@[simp]
theorem mem_sumsetStabilizerSubmodule {p k : ℕ} [Fact p.Prime] {S : Multiset (Fin k → ZMod p)}
    {x : Fin k → ZMod p} :
    x ∈ sumsetStabilizerSubmodule S ↔ x ∈ sumsetStabilizer S := Iff.rfl

end Stabilizer

section Gadgets

variable {V A : Type*}

/-- A *gadget* in the loopless complete digraph on `V` rooted at distinct vertices `(u, v)`:
a pair of directed paths `P` and `Q` from `u` to `v`. -/
structure Gadget (V : Type*) where
  /-- The starting vertex $u(g)$. -/
  u : V
  /-- The ending vertex $v(g)$. -/
  v : V
  /-- The root vertices are distinct. -/
  huv : u ≠ v
  /-- First directed path $P(g)$ from `u` to `v`. -/
  P : List V
  /-- Second directed path $Q(g)$ from `u` to `v`. -/
  Q : List V
  /-- `P` is a directed path from `u` to `v`. -/
  hP : (completeLooplessDigraph V).IsDirectedPathFromTo P u v
  /-- `Q` is a directed path from `u` to `v`. -/
  hQ : (completeLooplessDigraph V).IsDirectedPathFromTo Q u v

attribute [local ext] Gadget

/-- The vertex set $V(g) = V(P(g)) \cup V(Q(g))$ of a gadget `g`. -/
def Gadget.verts [DecidableEq V] (g : Gadget V) : Finset V :=
  g.P.toFinset ∪ g.Q.toFinset

lemma Gadget.verts_def [DecidableEq V] (g : Gadget V) :
    g.verts = g.P.toFinset ∪ g.Q.toFinset := by rfl

/-- The value $g^* = w(Q(g)) - w(P(g))$ of a gadget `g` under weighting `w`. -/
def Gadget.val [AddCommGroup A] (w : V → V → A) (g : Gadget V) : A :=
  pathWeight w g.Q - pathWeight w g.P

lemma Gadget.val_def [AddCommGroup A] (w : V → V → A) (g : Gadget V) :
    g.val w = pathWeight w g.Q - pathWeight w g.P := by rfl

lemma Gadget.val_potential_shift [AddCommGroup A] (w : V → V → A) (φ : V → A) (g : Gadget V) :
    g.val (fun x y ↦ w x y + φ x - φ y) = g.val w := by
  rw [Gadget.val_def, Gadget.val_def,
    pathWeight_potential_shift w φ g.Q g.u g.v g.hQ.head?_eq g.hQ.getLast?_eq,
    pathWeight_potential_shift w φ g.P g.u g.v g.hP.head?_eq g.hP.getLast?_eq]
  abel

/-- The canonical 3-vertex gadget rooted at `(v₀, y)` with `P = [v₀, y]` and `Q = [v₀, x, y]`. -/
def triangleGadget {v₀ x y : V} (hv₀x : v₀ ≠ x) (hxy : x ≠ y) (hv₀y : v₀ ≠ y) : Gadget V where
  u := v₀
  v := y
  huv := hv₀y
  P := [v₀, y]
  Q := [v₀, x, y]
  hP := by
    rw [Digraph.isDirectedPathFromTo_def, Digraph.isDirectedPath_def]
    refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, rfl, rfl⟩
    · simp [hv₀y]
    · simp [hv₀y]
  hQ := by
    rw [Digraph.isDirectedPathFromTo_def, Digraph.isDirectedPath_def]
    refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, rfl, rfl⟩
    · simp [hv₀x, hv₀y, hxy]
    · simp [hv₀x, hxy]

@[simp]
lemma triangleGadget_verts [DecidableEq V] {v₀ x y : V} (hv₀x : v₀ ≠ x) (hxy : x ≠ y)
    (hv₀y : v₀ ≠ y) :
    (triangleGadget hv₀x hxy hv₀y).verts = {v₀, x, y} := by
  ext z
  simp only [Gadget.verts_def, triangleGadget, Finset.mem_union, List.mem_toFinset,
    List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
  tauto

lemma triangleGadget_card_verts [DecidableEq V] {v₀ x y : V} (hv₀x : v₀ ≠ x) (hxy : x ≠ y)
    (hv₀y : v₀ ≠ y) :
    (triangleGadget hv₀x hxy hv₀y).verts.card = 3 := by
  rw [triangleGadget_verts, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [hxy]
  · simp [hv₀x, hv₀y]

lemma triangleGadget_val [AddCommGroup A] (w : V → V → A) {v₀ x y : V} (hv₀x : v₀ ≠ x)
    (hxy : x ≠ y) (hv₀y : v₀ ≠ y) :
    (triangleGadget hv₀x hxy hv₀y).val w = w v₀ x + w x y - w v₀ y := by
  simp [Gadget.val_def, triangleGadget]

end Gadgets

end

end Papers.arxiv_2306_09033
