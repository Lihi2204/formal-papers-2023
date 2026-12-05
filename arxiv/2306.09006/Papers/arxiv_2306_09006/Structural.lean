module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Vilmin, Pierre Faure--Giovagnoli,
   Jean-Marc Petit, Vasile-Marian Scuturici, "Functional Dependencies with Predicates: What
   Makes the $g_3$-error Easy to Compute?", arXiv:2306.09006, https://arxiv.org/abs/2306.09006.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import Papers.arxiv_2306_09006.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD

/-!
# Conflict-Graph Structure: Cographs, Comparability Graphs, and Dilworth–König Duality

Structural graph-theoretic results from Sections 3, 5, and 6 of `arXiv:2306.09006`:

## Main definitions

* `Papers.arxiv_2306_09006.symTraIndepCard`: exact executable formula for the independence number
  of a conflict graph arising from symmetric and transitive predicates on `Fin n`.
* `Papers.arxiv_2306_09006.counterexamplePartialOrder`: the partial order on tuples defined by
  `t₁ ≤ t₂ ↔ t₁ = t₂ ∨ IsCounterexample Φ fd t₁ t₂` when LHS predicates are transitive and the
  RHS predicate is a total order (Proof of Proposition 1, `prop:total-order`).
* `Papers.arxiv_2306_09006.IsComparabilityGraph`,
  `Papers.arxiv_2306_09006.comparabilityGraphOf`: comparability graphs of partial orders
  (Section 2, `main.tex:327-328`).
* `Papers.arxiv_2306_09006.strictOrderGraph`: the comparability graph of an irreflexive
  transitive Boolean relation on `Fin n`.

## Main results

* `Papers.arxiv_2306_09006.isCograph_prunedConflictGraph`: when all predicates on `X ∪ {A}` are
  symmetric and transitive, the pruned conflict graph is a cograph (`SimpleGraph.IsCograph`,
  Proof of Theorem 1, `thm:vpp-ref`).
* `Papers.arxiv_2306_09006.isCograph_classicalConflictGraph`: for classical equality predicates,
  the conflict graph is a cograph (Section 3, `main.tex:416`).
* `Papers.arxiv_2306_09006.indepNum_symTraGraph_eq_symTraIndepCard`: exact independence number
  of a symmetric-transitive conflict graph equals `symTraIndepCard`.
* `Papers.arxiv_2306_09006.exists_partialOrder_conflictGraph_not_isCograph`: dropping symmetry
  allows an induced `P₄` even for reflexive, transitive, antisymmetric predicates (Example 4,
  `main.tex:677-681`).
* `Papers.arxiv_2306_09006.undirectedConflictGraph_eq_comparabilityGraph` and
  `Papers.arxiv_2306_09006.isComparabilityGraph_undirectedConflictGraph`: when LHS predicates
  are transitive and the RHS predicate is a total order, the underlying undirected conflict graph
  is a comparability graph (`IsComparabilityGraph`, Proof of Proposition 1, `prop:total-order`).
* `Papers.arxiv_2306_09006.indepNum_strictOrderGraph_eq_sub_maxMatching`: Dilworth–König bridge
  showing the independence number of a finite comparability graph equals `n - M.card` for any
  maximum bipartite matching `M` of the strict order relation.
-/

public section

namespace Papers.arxiv_2306_09006

open Cslib.Algorithms.Lean.MaxFlow

universe u v

/-! ### Theorem 1 structural core: pruned conflict graph is a cograph -/

/-- If every predicate in `fd.lhs` and `fd.rhs` is symmetric and transitive, then the pruned
conflict graph `prunedConflictGraph Φ r fd` has no induced `P₄` and is therefore a cograph
(Proof of Theorem 1, `thm:vpp-ref`, `main.tex:581-598`). -/
theorem isCograph_prunedConflictGraph {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r : Finset (Tuple Dom)} {fd : FunctionalDep Attr}
    (hsymX : ∀ B ∈ fd.lhs, PredSymm (Φ B)) (htraX : ∀ B ∈ fd.lhs, PredTrans (Φ B))
    (hsymA : PredSymm (Φ fd.rhs)) (htraA : PredTrans (Φ fd.rhs)) :
    (prunedConflictGraph Φ r fd).IsCograph := by
  rw [SimpleGraph.isCograph_iff_forall_four]
  intro t₁ t₂ t₃ t₄ ⟨h12, h23, h34, h13, h14, _⟩
  rw [prunedConflictGraph_adj_of_symm hsymX hsymA] at h12 h23 h34 h13 h14
  have hX13 : ∀ B ∈ fd.lhs, Φ B (t₁.1 B) (t₃.1 B) :=
    fun B hB => (htraX B hB).apply (h12.lhs_holds hB) (h23.lhs_holds hB)
  have hX14 : ∀ B ∈ fd.lhs, Φ B (t₁.1 B) (t₄.1 B) :=
    fun B hB => (htraX B hB).apply (hX13 B hB) (h34.lhs_holds hB)
  have hA13 : Φ fd.rhs (t₁.1 fd.rhs) (t₃.1 fd.rhs) := by
    by_contra hnot
    exact h13 (isCounterexample_iff.mpr ⟨hX13, hnot⟩)
  have hA31 : Φ fd.rhs (t₃.1 fd.rhs) (t₁.1 fd.rhs) := hsymA.apply hA13
  have hA14 : Φ fd.rhs (t₁.1 fd.rhs) (t₄.1 fd.rhs) := by
    by_contra hnot
    exact h14 (isCounterexample_iff.mpr ⟨hX14, hnot⟩)
  have hA34 : Φ fd.rhs (t₃.1 fd.rhs) (t₄.1 fd.rhs) := htraA.apply hA31 hA14
  exact h34.not_rhs hA34

/-- For classical equality predicates, the conflict graph `classicalConflictGraph r fd` is a
cograph (Section 3, `main.tex:416`). -/
theorem isCograph_classicalConflictGraph {Attr : Type u} {Dom : Attr → Type v}
    (r : Finset (Tuple Dom)) (fd : FunctionalDep Attr) :
    (classicalConflictGraph r fd).IsCograph := by
  rw [(classicalConflictGraphIsoPruned r fd).isCograph_iff]
  exact isCograph_prunedConflictGraph (Φ := fun _ : Attr => (Eq : Dom _ → Dom _ → Prop))
    (r := r) (fd := fd)
    (fun _ _ => eq_predSymm _) (fun _ _ => (eq_predPartialOrder _).trans)
    (eq_predSymm _) (eq_predPartialOrder _).trans

/-! ### Exact independence number formula for symmetric and transitive conflict graphs -/

section SymTraFormula

/-- Boolean equivalence relation on `ℕ` induced by a symmetric transitive relation `simX` on
`0, ..., n - 1`: `i ≈ j` iff `i = j` or `simX i j`. -/
def symTraEquivX (simX : ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  decide (i = j) || simX i j

theorem symTraEquivX_eq (simX : ℕ → ℕ → Bool) (i j : ℕ) :
    symTraEquivX simX i j = (decide (i = j) || simX i j) := by rfl

/-- Executable independence-number formula for a pruned conflict graph of `n` tuples with
symmetric transitive Boolean relations `simX` and `simA`. -/
def symTraIndepCard (n : ℕ) (simX simA : ℕ → ℕ → Bool) : ℕ :=
  (((List.range n).filter fun i =>
      (List.range i).all fun j => !(symTraEquivX simX j i)).map fun i =>
    let cls := (List.range n).filter fun j => symTraEquivX simX i j
    cls.foldl
      (fun best j => max best (cls.countP fun k => decide (k = j) || simA j k)) 0).sum

theorem symTraIndepCard_eq (n : ℕ) (simX simA : ℕ → ℕ → Bool) :
    symTraIndepCard n simX simA =
      (((List.range n).filter fun i =>
          (List.range i).all fun j => !(symTraEquivX simX j i)).map fun i =>
        let cls := (List.range n).filter fun j => symTraEquivX simX i j
        cls.foldl
          (fun best j => max best (cls.countP fun k => decide (k = j) || simA j k)) 0).sum := by
  rfl

/-- The conflict graph on `Fin n` defined by `simX` and `simA`. -/
def symTraGraph (n : ℕ) (simX simA : ℕ → ℕ → Bool)
    (hsymX : ∀ i < n, ∀ j < n, simX i j = true → simX j i = true)
    (hsymA : ∀ i < n, ∀ j < n, simA i j = true → simA j i = true) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ simX u.1 v.1 = true ∧ simA u.1 v.1 = false
  symm := ⟨fun u v ⟨hne, hX, hA⟩ =>
    ⟨hne.symm, hsymX u.1 u.2 v.1 v.2 hX, by
      cases h : simA v.1 u.1
      · rfl
      · exact absurd (hsymA v.1 v.2 u.1 u.2 h) (by simp [hA])⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem symTraGraph_adj (n : ℕ) (simX simA : ℕ → ℕ → Bool)
    (hsymX : ∀ i < n, ∀ j < n, simX i j = true → simX j i = true)
    (hsymA : ∀ i < n, ∀ j < n, simA i j = true → simA j i = true) (u v : Fin n) :
    (symTraGraph n simX simA hsymX hsymA).Adj u v ↔
      u ≠ v ∧ simX u.1 v.1 = true ∧ simA u.1 v.1 = false := Iff.rfl

private theorem foldl_max_eq_sup (l : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    l.foldl (fun best j => max best (f j)) init =
      max init (l.toFinset.sup f) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.toFinset_cons, Finset.sup_insert, ih]
    change max (max init (f a)) _ = max init (max (f a) _)
    rw [Nat.max_assoc]

private theorem countP_eq_card_filter_of_nodup {l : List ℕ} (hnd : l.Nodup) (p : ℕ → Bool) :
    l.countP p = (l.toFinset.filter fun k => p k = true).card := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have hnotin : a ∉ t.toFinset := by simpa using hnd.1
    rw [List.countP_cons, List.toFinset_cons, Finset.filter_insert]
    cases hp : p a
    · simp [ih hnd.2]
    · simp only [↓reduceIte, Finset.card_insert_of_notMem
        (fun h => hnotin (Finset.mem_filter.mp h).1), ih hnd.2]

/-- On `Fin n`, when `simX` and `simA` are symmetric and transitive and have no self-counterexample,
the independence number of `symTraGraph` equals the executable formula `symTraIndepCard`. -/
theorem indepNum_symTraGraph_eq_symTraIndepCard (n : ℕ) (simX simA : ℕ → ℕ → Bool)
    (hsymX : ∀ i < n, ∀ j < n, simX i j = true → simX j i = true)
    (htraX : ∀ i < n, ∀ j < n, ∀ k < n,
      simX i j = true → simX j k = true → simX i k = true)
    (hsymA : ∀ i < n, ∀ j < n, simA i j = true → simA j i = true)
    (htraA : ∀ i < n, ∀ j < n, ∀ k < n,
      simA i j = true → simA j k = true → simA i k = true)
    (hpruned : ∀ i < n, simX i i = true → simA i i = true) :
    (symTraGraph n simX simA hsymX hsymA).indepNum = symTraIndepCard n simX simA := by
  classical
  let G := symTraGraph n simX simA hsymX hsymA
  have heqRefl : ∀ i < n, symTraEquivX simX i i = true := by
    intro i _
    simp [symTraEquivX]
  have heqSymm : ∀ i < n, ∀ j < n,
      symTraEquivX simX i j = true → symTraEquivX simX j i = true := by
    intro i hi j hj h
    simp only [symTraEquivX, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (hsymX i hi j hj h)
  have heqTrans : ∀ i < n, ∀ j < n, ∀ k < n,
      symTraEquivX simX i j = true → symTraEquivX simX j k = true →
        symTraEquivX simX i k = true := by
    intro i hi j hj k hk h1 h2
    simp only [symTraEquivX, Bool.or_eq_true, decide_eq_true_eq] at h1 h2 ⊢
    rcases h1 with rfl | h1
    · exact h2
    · rcases h2 with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (htraX i hi j hj k hk h1 h2)
  let C : Fin n → Finset (Fin n) := fun i =>
    Finset.univ.filter fun j => symTraEquivX simX i.1 j.1 = true
  let Reps : Finset (Fin n) := Finset.univ.filter fun i =>
    ∀ j : Fin n, j.1 < i.1 → symTraEquivX simX j.1 i.1 = false
  let D : Fin n → Fin n → Finset (Fin n) := fun i j =>
    (C i).filter fun k => (decide (k.1 = j.1) || simA j.1 k.1) = true
  let w : Fin n → ℕ := fun i => (C i).sup fun j => (D i j).card
  -- Step 1: Relate the list-based `symTraIndepCard` to `∑ i ∈ Reps, w i`.
  have hsum_eq : symTraIndepCard n simX simA = ∑ i ∈ Reps, w i := by
    unfold symTraIndepCard
    let repsList := (List.range n).filter fun i =>
      (List.range i).all fun j => !(symTraEquivX simX j i)
    have hndReps : repsList.Nodup := (List.nodup_range).filter _
    rw [← List.sum_toFinset _ hndReps]
    have hcard_eq : ∀ i : Fin n,
        let cls := (List.range n).filter fun j => symTraEquivX simX i.1 j
        cls.foldl
          (fun best j => max best (cls.countP fun k => decide (k = j) || simA j k)) 0 = w i := by
      intro i
      dsimp only
      let cls := (List.range n).filter fun j => symTraEquivX simX i.1 j
      have hndCls : cls.Nodup := List.nodup_range.filter _
      rw [foldl_max_eq_sup, Nat.zero_max]
      have hcls_map : cls.toFinset = (C i).map ⟨Fin.val, Fin.val_injective⟩ := by
        ext x
        simp only [cls, C, List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_map,
          Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hx, h⟩
          exact ⟨⟨x, hx⟩, h, rfl⟩
        · rintro ⟨⟨x, hx⟩, h, rfl⟩
          exact ⟨hx, h⟩
      rw [hcls_map, Finset.sup_map]
      refine Finset.sup_congr rfl ?_
      intro j _
      dsimp only [Function.comp_def, Function.Embedding.coeFn_mk]
      change cls.countP (fun k => decide (k = j.1) || simA j.1 k) = (D i j).card
      rw [countP_eq_card_filter_of_nodup hndCls, hcls_map]
      have hD_map :
          ((C i).map ⟨Fin.val, Fin.val_injective⟩).filter
            (fun k => (decide (k = j.1) || simA j.1 k) = true) =
          (D i j).map ⟨Fin.val, Fin.val_injective⟩ := by
        ext x
        simp only [D, Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, hp⟩
          exact ⟨y, ⟨hy, hp⟩, rfl⟩
        · rintro ⟨y, ⟨hy, hp⟩, rfl⟩
          exact ⟨⟨y, hy, rfl⟩, hp⟩
      rw [hD_map, Finset.card_map]
    have hreps_map : repsList.toFinset = Reps.map ⟨Fin.val, Fin.val_injective⟩ := by
      ext x
      simp only [repsList, Reps, List.mem_toFinset, List.mem_filter, List.mem_range,
        List.all_eq_true, Bool.not_eq_true', Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hx, hall⟩
        exact ⟨⟨x, hx⟩, fun j hj => hall j.1 hj, rfl⟩
      · rintro ⟨⟨x, hx⟩, hall, rfl⟩
        exact ⟨hx, fun j hj => hall ⟨j, Nat.lt_trans hj hx⟩ hj⟩
    rw [hreps_map, Finset.sum_map]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact hcard_eq i
  -- Step 2: Partition `Fin n` by `{C i | i ∈ Reps}`.
  have hDisj : (Reps : Set (Fin n)).PairwiseDisjoint C := by
    intro i₁ hi₁ i₂ hi₂ hne
    change Disjoint (C i₁) (C i₂)
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    have heq12 : symTraEquivX simX i₁.1 i₂.1 = true :=
      heqTrans i₁.1 i₁.2 k.1 k.2 i₂.1 i₂.2 hk₁ (heqSymm i₂.1 i₂.2 k.1 k.2 hk₂)
    simp only [Reps, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
    · exact absurd heq12 (by simp [hi₂ i₁ hlt])
    · exact hne (Fin.ext heq)
    · exact absurd (heqSymm i₁.1 i₁.2 i₂.1 i₂.2 heq12) (by simp [hi₁ i₂ hgt])
  have hCover : ∀ k : Fin n, ∃ i ∈ Reps, k ∈ C i := by
    intro k
    have hne : (C k).Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, heqRefl k.1 k.2⟩⟩
    let i := (C k).min' hne
    have hiCk : i ∈ C k := Finset.min'_mem (C k) hne
    have hik : symTraEquivX simX k.1 i.1 = true := (Finset.mem_filter.mp hiCk).2
    have hiReps : i ∈ Reps := by
      simp only [Reps, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj
      by_contra hneF
      have hji : symTraEquivX simX j.1 i.1 = true := by
        cases h : symTraEquivX simX j.1 i.1 <;> simp_all
      have hkj : symTraEquivX simX k.1 j.1 = true :=
        heqTrans k.1 k.2 i.1 i.2 j.1 j.2 hik (heqSymm j.1 j.2 i.1 i.2 hji)
      have hjCk : j ∈ C k := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkj⟩
      have hle : i ≤ j := Finset.min'_le (C k) j hjCk
      exact Nat.not_lt.mpr hle hj
    exact ⟨i, hiReps, Finset.mem_filter.mpr ⟨Finset.mem_univ k, heqSymm k.1 k.2 i.1 i.2 hik⟩⟩
  -- Step 3: Within each class `C i`, every `D i j` (`j ∈ C i`) is independent.
  have hD_indep : ∀ i : Fin n, ∀ j ∈ C i, G.IsIndepSet (D i j : Set (Fin n)) := by
    intro i j hj u hu v hv _ hadj
    simp only [D, C, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.or_eq_true, decide_eq_true_eq] at hj hu hv
    have hsimX_uv : simX u.1 v.1 = true := hadj.2.1
    have hsimA_uv : simA u.1 v.1 = false := hadj.2.2
    have hsimX_uu : simX u.1 u.1 = true :=
      htraX u.1 u.2 v.1 v.2 u.1 u.2 hsimX_uv (hsymX u.1 u.2 v.1 v.2 hsimX_uv)
    have hsimA_uu : simA u.1 u.1 = true := hpruned u.1 u.2 hsimX_uu
    have hsimA_ju : simA j.1 u.1 = true := by
      rcases hu.2 with heq | h
      · have hju : j = u := Fin.ext heq.symm
        subst hju
        exact hsimA_uu
      · exact h
    have hsimX_vv : simX v.1 v.1 = true :=
      htraX v.1 v.2 u.1 u.2 v.1 v.2 (hsymX u.1 u.2 v.1 v.2 hsimX_uv) hsimX_uv
    have hsimA_vv : simA v.1 v.1 = true := hpruned v.1 v.2 hsimX_vv
    have hsimA_jv : simA j.1 v.1 = true := by
      rcases hv.2 with heq | h
      · have hjv : j = v := Fin.ext heq.symm
        subst hjv
        exact hsimA_vv
      · exact h
    have htrue : simA u.1 v.1 = true :=
      htraA u.1 u.2 j.1 j.2 v.1 v.2 (hsymA j.1 j.2 u.1 u.2 hsimA_ju) hsimA_jv
    rw [htrue] at hsimA_uv
    exact Bool.noConfusion hsimA_uv
  -- Step 4: Every independent set `S` satisfies `(S ∩ C i).card ≤ w i`.
  have hClass_upper : ∀ (S : Finset (Fin n)), G.IsIndepSet (S : Set (Fin n)) →
      ∀ i : Fin n, (S ∩ C i).card ≤ w i := by
    intro S hS i
    by_cases hne : (S ∩ C i).Nonempty
    · obtain ⟨j, hj⟩ := hne
      have hjS : j ∈ S := (Finset.mem_inter.mp hj).1
      have hjC : j ∈ C i := (Finset.mem_inter.mp hj).2
      have hsub : S ∩ C i ⊆ D i j := by
        intro k hk
        have hkS : k ∈ S := (Finset.mem_inter.mp hk).1
        have hkC : k ∈ C i := (Finset.mem_inter.mp hk).2
        refine Finset.mem_filter.mpr ⟨hkC, ?_⟩
        by_cases hkj : k = j
        · simp [hkj]
        · have heq_jk : symTraEquivX simX j.1 k.1 = true :=
            heqTrans j.1 j.2 i.1 i.2 k.1 k.2
              (heqSymm i.1 i.2 j.1 j.2 (Finset.mem_filter.mp hjC).2)
              (Finset.mem_filter.mp hkC).2
          have hsimX_jk : simX j.1 k.1 = true := by
            simp only [symTraEquivX, Bool.or_eq_true, decide_eq_true_eq] at heq_jk
            exact heq_jk.resolve_left (fun h => hkj (Fin.ext h.symm))
          have hnotAdj : ¬ G.Adj j k := hS hjS hkS (Ne.symm hkj)
          have hsimA_jk : simA j.1 k.1 = true := by
            cases hA : simA j.1 k.1
            · exact (hnotAdj ⟨Ne.symm hkj, hsimX_jk, hA⟩).elim
            · rfl
          simp [hsimA_jk]
      exact (Finset.card_le_card hsub).trans (Finset.le_sup (f := fun j => (D i j).card) hjC)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact Nat.zero_le _
  -- Step 5: Combine upper and lower bounds to prove `G.indepNum = ∑ i ∈ Reps, w i`.
  rw [hsum_eq]
  apply le_antisymm
  · obtain ⟨S, hSind, hScard⟩ := G.exists_isNIndepSet_indepNum
    have hpart : S = Reps.biUnion fun i => S ∩ C i := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hk
        obtain ⟨i, hi, hkC⟩ := hCover k
        exact ⟨i, hi, hk, hkC⟩
      · rintro ⟨_, _, hk, _⟩
        exact hk
    have hDisjS : (Reps : Set (Fin n)).PairwiseDisjoint (fun i => S ∩ C i) :=
      hDisj.mono_on fun _ _ => Finset.inter_subset_right
    rw [← hScard, hpart, Finset.card_biUnion hDisjS]
    exact Finset.sum_le_sum fun i _ => hClass_upper S hSind i
  · have hpick : ∀ i : Fin n, ∃ j ∈ C i, (D i j).card = w i := by
      intro i
      have hCi_ne : (C i).Nonempty :=
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, heqRefl i.1 i.2⟩⟩
      obtain ⟨j, hjC, hjeq⟩ := Finset.exists_mem_eq_sup (C i) hCi_ne (fun j => (D i j).card)
      exact ⟨j, hjC, hjeq.symm⟩
    let jMax : Fin n → Fin n := fun i => (hpick i).choose
    have hjMax_mem : ∀ i, jMax i ∈ C i := fun i => (hpick i).choose_spec.1
    have hjMax_card : ∀ i, (D i (jMax i)).card = w i := fun i => (hpick i).choose_spec.2
    let Sstar : Finset (Fin n) := Reps.biUnion fun i => D i (jMax i)
    have hDisjD : (Reps : Set (Fin n)).PairwiseDisjoint (fun i => D i (jMax i)) :=
      hDisj.mono_on fun _ _ => Finset.filter_subset _ _
    have hSstar_card : Sstar.card = ∑ i ∈ Reps, w i := by
      rw [Finset.card_biUnion hDisjD]
      exact Finset.sum_congr rfl fun i _ => hjMax_card i
    have hSstar_indep : G.IsIndepSet (Sstar : Set (Fin n)) := by
      intro u hu v hv hne hadj
      simp only [Sstar, Finset.mem_coe, Finset.mem_biUnion] at hu hv
      rcases hu with ⟨i₁, hi₁, huD⟩
      rcases hv with ⟨i₂, hi₂, hvD⟩
      by_cases heqi : i₁ = i₂
      · subst heqi
        exact hD_indep i₁ (jMax i₁) (hjMax_mem i₁) huD hvD hne hadj
      · have huC : u ∈ C i₁ := (Finset.mem_filter.mp huD).1
        have hvC : v ∈ C i₂ := (Finset.mem_filter.mp hvD).1
        have heq_uv : symTraEquivX simX u.1 v.1 = true := by
          simp [symTraEquivX, hadj.2.1]
        have heq_i1v : symTraEquivX simX i₁.1 v.1 = true :=
          heqTrans i₁.1 i₁.2 u.1 u.2 v.1 v.2 (Finset.mem_filter.mp huC).2 heq_uv
        have hvC1 : v ∈ C i₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq_i1v⟩
        exact Finset.disjoint_left.mp (hDisj hi₁ hi₂ heqi) hvC1 hvC
    rw [← hSstar_card]
    exact hSstar_indep.card_le_indepNum

end SymTraFormula

/-! ### Example 4: dropping symmetry allows an induced `P₄` even for partial orders -/

section NonCographWitness

/-- Attribute predicate `φ_A` from Example 3 (`main.tex:644-650`) on `Fin 4` (0-indexed `{0,1,2,3}`
for `{1,2,3,4}`): `x = y`, or `x = 0 ∧ (y = 1 ∨ y = 3)`, or `x = 2 ∧ y = 3`. -/
def example3PredA (x y : Fin 4) : Prop :=
  x = y ∨ (x = 0 ∧ (y = 1 ∨ y = 3)) ∨ (x = 2 ∧ y = 3)

/-- The two-attribute predicate family of Example 3 (`main.tex:637-653`): `C` carries `≤` and `A`
carries `example3PredA`. -/
def example3Preds : ∀ a : Fin 2, (fun _ : Fin 2 => Fin 4) a → (fun _ : Fin 2 => Fin 4) a → Prop
  | ⟨0, _⟩ => fun x y => x ≤ y
  | ⟨1, _⟩ => example3PredA

theorem example3Preds_partialOrder (a : Fin 2) : PredPartialOrder (example3Preds a) := by
  fin_cases a
  · rw [predPartialOrder_iff, predRefl_iff, predTrans_iff, predAntisymm_iff]
    exact ⟨fun _ => le_rfl, fun _ _ _ h₁ h₂ => le_trans h₁ h₂, fun _ _ h₁ h₂ => le_antisymm h₁ h₂⟩
  · rw [predPartialOrder_iff, predRefl_iff, predTrans_iff, predAntisymm_iff]
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · intro x y z hxy hyz
      rcases hxy with rfl | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
      · exact hyz
      · rcases hyz with rfl | ⟨h0, _⟩ | ⟨h2, _⟩
        · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
        · exact absurd h0 (by decide)
        · exact absurd h2 (by decide)
      · rcases hyz with rfl | ⟨h0, _⟩ | ⟨h2, _⟩
        · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
        · exact absurd h0 (by decide)
        · exact absurd h2 (by decide)
      · rcases hyz with rfl | ⟨h0, _⟩ | ⟨h2, _⟩
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact absurd h0 (by decide)
        · exact absurd h2 (by decide)
    · intro x y hxy hyx
      rcases hxy with rfl | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rcases hyx with h | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      · rcases hyx with h | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      · rcases hyx with h | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

/-- Witness of Example 4 (`main.tex:677-681`): even when every predicate is reflexive, transitive,
and antisymmetric (a partial order), the underlying undirected conflict graph of `C → A` can
contain an induced `P₄` and thus fail to be a cograph. -/
theorem exists_partialOrder_conflictGraph_not_isCograph :
    ∃ (r : Finset (Tuple (fun _ : Fin 2 => Fin 4))) (fd : FunctionalDep (Fin 2)),
      (∀ a : Fin 2, PredPartialOrder (example3Preds a)) ∧
      ¬ (undirectedConflictGraph example3Preds r fd).IsCograph := by
  let t₁ : Tuple (fun _ : Fin 2 => Fin 4) := ![0, 0]
  let t₂ : Tuple (fun _ : Fin 2 => Fin 4) := ![1, 2]
  let t₃ : Tuple (fun _ : Fin 2 => Fin 4) := ![2, 1]
  let t₄ : Tuple (fun _ : Fin 2 => Fin 4) := ![3, 3]
  let r : Finset (Tuple (fun _ : Fin 2 => Fin 4)) := {t₁, t₂, t₃, t₄}
  let fd : FunctionalDep (Fin 2) := ⟨{0}, 1⟩
  refine ⟨r, fd, example3Preds_partialOrder, ?_⟩
  rw [SimpleGraph.isCograph_iff_forall_four]
  push Not
  have ht₁ : t₁ ∈ r := by simp [r]
  have ht₂ : t₂ ∈ r := by simp [r]
  have ht₃ : t₃ ∈ r := by simp [r]
  have ht₄ : t₄ ∈ r := by simp [r]
  refine ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩, ⟨t₃, ht₃⟩, ⟨t₄, ht₄⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [undirectedConflictGraph_adj]
    refine ⟨fun h => by
      have h0 := congrFun (congrArg Subtype.val h) 0
      dsimp only [t₁, t₂] at h0; exact absurd h0 (by decide),
      Or.inl (isCounterexample_iff.mpr ⟨?_, ?_⟩)⟩
    · intro B hB; simp only [fd, Finset.mem_singleton] at hB; subst hB
      dsimp only [example3Preds, t₁, t₂]; decide
    · simp only [fd, example3Preds, example3PredA, t₁, t₂, Matrix.cons_val_one,
        Matrix.cons_val_zero]; decide
  · rw [undirectedConflictGraph_adj]
    refine ⟨fun h => by
      have h0 := congrFun (congrArg Subtype.val h) 0
      dsimp only [t₂, t₃] at h0; exact absurd h0 (by decide),
      Or.inl (isCounterexample_iff.mpr ⟨?_, ?_⟩)⟩
    · intro B hB; simp only [fd, Finset.mem_singleton] at hB; subst hB
      dsimp only [example3Preds, t₂, t₃]; decide
    · simp only [fd, example3Preds, example3PredA, t₂, t₃, Matrix.cons_val_one,
        Matrix.cons_val_zero]; decide
  · rw [undirectedConflictGraph_adj]
    refine ⟨fun h => by
      have h0 := congrFun (congrArg Subtype.val h) 0
      dsimp only [t₃, t₄] at h0; exact absurd h0 (by decide),
      Or.inl (isCounterexample_iff.mpr ⟨?_, ?_⟩)⟩
    · intro B hB; simp only [fd, Finset.mem_singleton] at hB; subst hB
      dsimp only [example3Preds, t₃, t₄]; decide
    · simp only [fd, example3Preds, example3PredA, t₃, t₄, Matrix.cons_val_one,
        Matrix.cons_val_zero]; decide
  · rw [undirectedConflictGraph_adj]
    rintro ⟨_, h | h⟩
    · exact h.not_rhs (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    · have h0 := h.lhs_holds (B := 0) (by simp [fd])
      dsimp only [example3Preds, t₃, t₁] at h0
      exact absurd h0 (by decide)
  · rw [undirectedConflictGraph_adj]
    rintro ⟨_, h | h⟩
    · exact h.not_rhs (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
    · have h0 := h.lhs_holds (B := 0) (by simp [fd])
      dsimp only [example3Preds, t₄, t₁] at h0
      exact absurd h0 (by decide)
  · rw [undirectedConflictGraph_adj]
    rintro ⟨_, h | h⟩
    · exact h.not_rhs (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · have h0 := h.lhs_holds (B := 0) (by simp [fd])
      dsimp only [example3Preds, t₄, t₂] at h0
      exact absurd h0 (by decide)

end NonCographWitness

/-! ### Proposition 1 structural core: comparability graph when LHS is transitive, RHS is total -/

/-- Partial order on `{t // t ∈ r}` defined by `u ≤ v ↔ u = v ∨ IsCounterexample Φ fd u.1 v.1`
when every predicate in `fd.lhs` is transitive and `Φ fd.rhs` is a total order
(Proof of Proposition 1, `prop:total-order`, `main.tex:793-831`). -/
@[instance_reducible]
def counterexamplePartialOrder {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r : Finset (Tuple Dom)} {fd : FunctionalDep Attr}
    (htraX : ∀ B ∈ fd.lhs, PredTrans (Φ B)) (htotA : PredTotalOrder (Φ fd.rhs)) :
    PartialOrder {t // t ∈ r} where
  le u v := u = v ∨ IsCounterexample Φ fd u.1 v.1
  le_refl u := Or.inl rfl
  le_antisymm u v huv hvu := by
    rcases huv with rfl | hce1
    · rfl
    · rcases hvu with rfl | hce2
      · rfl
      · rcases htotA.total.apply (u.1 fd.rhs) (v.1 fd.rhs) with h | h
        · exact (hce1.not_rhs h).elim
        · exact (hce2.not_rhs h).elim
  le_trans u v w huv hvw := by
    rcases huv with rfl | hce1
    · exact hvw
    · rcases hvw with rfl | hce2
      · exact Or.inr hce1
      · refine Or.inr (isCounterexample_iff.mpr
          ⟨fun B hB => (htraX B hB).apply (hce1.lhs_holds hB) (hce2.lhs_holds hB), ?_⟩)
        intro hAuw
        have hAwv : Φ fd.rhs (w.1 fd.rhs) (v.1 fd.rhs) :=
          (htotA.total.apply (v.1 fd.rhs) (w.1 fd.rhs)).resolve_left hce2.not_rhs
        exact hce1.not_rhs (htotA.trans.apply hAuw hAwv)

theorem counterexamplePartialOrder_lt_iff {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r : Finset (Tuple Dom)} {fd : FunctionalDep Attr}
    (htraX : ∀ B ∈ fd.lhs, PredTrans (Φ B)) (htotA : PredTotalOrder (Φ fd.rhs))
    (u v : {t // t ∈ r}) :
    (counterexamplePartialOrder htraX htotA).lt u v ↔ IsCounterexample Φ fd u.1 v.1 := by
  let _ : PartialOrder {t // t ∈ r} := counterexamplePartialOrder htraX htotA
  change u ≤ v ∧ ¬ v ≤ u ↔ IsCounterexample Φ fd u.1 v.1
  constructor
  · rintro ⟨rfl | hce, hnot⟩
    · exact (hnot (Or.inl rfl)).elim
    · exact hce
  · intro hce
    refine ⟨Or.inr hce, ?_⟩
    rintro (rfl | hce')
    · exact not_isCounterexample_self_of_refl htotA.refl v.1 hce
    · rcases htotA.total.apply (u.1 fd.rhs) (v.1 fd.rhs) with h | h
      · exact hce.not_rhs h
      · exact hce'.not_rhs h

/-- An undirected graph `G` is a comparability graph if its edges can be oriented as the strict
order relation of a partial order on its vertex set (Section 2, `main.tex:327-328`). -/
def IsComparabilityGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ inst : PartialOrder V, ∀ u v : V, G.Adj u v ↔ inst.lt u v ∨ inst.lt v u

/-- The comparability graph associated to a partial order `inst`. -/
def comparabilityGraphOf {V : Type*} (inst : PartialOrder V) : SimpleGraph V where
  Adj u v := inst.lt u v ∨ inst.lt v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    let _ : PartialOrder V := inst
    rcases h with h | h <;> exact _root_.lt_irrefl x h⟩

/-- The underlying undirected conflict graph equals the comparability graph of
`counterexamplePartialOrder` (Proof of Proposition 1, `main.tex:831`). -/
theorem undirectedConflictGraph_eq_comparabilityGraph {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r : Finset (Tuple Dom)} {fd : FunctionalDep Attr}
    (htraX : ∀ B ∈ fd.lhs, PredTrans (Φ B)) (htotA : PredTotalOrder (Φ fd.rhs)) :
    undirectedConflictGraph Φ r fd =
      comparabilityGraphOf (counterexamplePartialOrder htraX htotA) := by
  ext u v
  rw [undirectedConflictGraph_adj]
  simp only [comparabilityGraphOf, counterexamplePartialOrder_lt_iff htraX htotA,
    ne_eq, and_iff_right_iff_imp]
  rintro (h | h) rfl
  · exact not_isCounterexample_self_of_refl htotA.refl u.1 h
  · exact not_isCounterexample_self_of_refl htotA.refl u.1 h

/-- When every LHS predicate is transitive and the RHS predicate is a total order, the underlying
undirected conflict graph is a comparability graph (Proof of Proposition 1,
`prop:total-order`). -/
theorem isComparabilityGraph_undirectedConflictGraph {Attr : Type u} {Dom : Attr → Type v}
    {Φ : ∀ A : Attr, Dom A → Dom A → Prop} {r : Finset (Tuple Dom)} {fd : FunctionalDep Attr}
    (htraX : ∀ B ∈ fd.lhs, PredTrans (Φ B)) (htotA : PredTotalOrder (Φ fd.rhs)) :
    IsComparabilityGraph (undirectedConflictGraph Φ r fd) := by
  refine ⟨counterexamplePartialOrder htraX htotA, fun u v => ?_⟩
  rw [undirectedConflictGraph_eq_comparabilityGraph htraX htotA]
  rfl

/-! ### Dilworth–König bridge: maximum independent set of a strict partial order via matching -/

section DilworthKonig

/-- The comparability simple graph on `Fin n` induced by an irreflexive transitive Boolean
relation `lt`. -/
def strictOrderGraph {n : ℕ} (lt : Fin n → Fin n → Bool)
    (hirr : ∀ i, lt i i = false) : SimpleGraph (Fin n) where
  Adj u v := lt u v = true ∨ lt v u = true
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> rw [hirr i] at h <;> exact Bool.noConfusion h⟩

theorem strictOrderGraph_adj {n : ℕ} (lt : Fin n → Fin n → Bool)
    (hirr : ∀ i, lt i i = false) (u v : Fin n) :
    (strictOrderGraph lt hirr).Adj u v ↔ lt u v = true ∨ lt v u = true := Iff.rfl

private noncomputable def nextInMatching {n : ℕ} (M : Finset (Fin n × Fin n)) (x : Fin n) :
    Fin n := by
  classical
  exact if h : ∃ y : Fin n, (x, y) ∈ M then h.choose else x

private theorem nextInMatching_eq_of_mem {n : ℕ} {H : Fin n × Fin n → Bool}
    {M : Finset (Fin n × Fin n)} (hM : IsMatching H M) {x y : Fin n} (hxy : (x, y) ∈ M) :
    nextInMatching M x = y := by
  classical
  unfold nextInMatching
  split_ifs with h
  · exact hM.2.1 x h.choose y h.choose_spec hxy
  · exact (h ⟨y, hxy⟩).elim

private theorem nextInMatching_eq_self_of_not_exists {n : ℕ} (M : Finset (Fin n × Fin n))
    {x : Fin n} (hno : ¬ ∃ y : Fin n, (x, y) ∈ M) :
    nextInMatching M x = x := by
  classical
  unfold nextInMatching
  split_ifs
  rfl

private theorem iter_eq_or_lt {n : ℕ} {lt : Fin n → Fin n → Bool}
    (htrans : ∀ i j k, lt i j = true → lt j k = true → lt i k = true)
    {M : Finset (Fin n × Fin n)} (hM : IsMatching (fun p => lt p.1 p.2) M) :
    ∀ (k : ℕ) (x : Fin n),
      (nextInMatching M)^[k] x = x ∨ lt x ((nextInMatching M)^[k] x) = true := by
  intro k
  induction k with
  | zero => intro x; exact Or.inl rfl
  | succ k ih =>
    intro x
    rw [Function.iterate_succ_apply']
    set z := (nextInMatching M)^[k] x
    by_cases hex : ∃ y : Fin n, (z, y) ∈ M
    · obtain ⟨y, hzy⟩ := hex
      rw [nextInMatching_eq_of_mem hM hzy]
      have hltzy : lt z y = true := hM.1 (z, y) hzy
      rcases ih x with hzx | hltxz
      · exact Or.inr (hzx ▸ hltzy)
      · exact Or.inr (htrans x z y hltxz hltzy)
    · rw [nextInMatching_eq_self_of_not_exists M hex]
      exact ih x

private theorem iter_fix_of_not_exists {n : ℕ} (M : Finset (Fin n × Fin n)) {x : Fin n}
    (hno : ¬ ∃ y : Fin n, (x, y) ∈ M) :
    ∀ k : ℕ, (nextInMatching M)^[k] x = x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, nextInMatching_eq_self_of_not_exists M hno]

private theorem iter_n_sink {n : ℕ} {lt : Fin n → Fin n → Bool}
    (hirr : ∀ i, lt i i = false)
    (htrans : ∀ i j k, lt i j = true → lt j k = true → lt i k = true)
    {M : Finset (Fin n × Fin n)} (hM : IsMatching (fun p => lt p.1 p.2) M) (x : Fin n) :
    ¬ ∃ y : Fin n, ((nextInMatching M)^[n] x, y) ∈ M := by
  intro hsink
  have hex_le : ∀ j ≤ n, ∃ y : Fin n, ((nextInMatching M)^[j] x, y) ∈ M := by
    intro j hj
    by_contra hno
    have hfix : (nextInMatching M)^[n] x = (nextInMatching M)^[j] x := by
      have h1 : (nextInMatching M)^[n] x = (nextInMatching M)^[(n - j) + j] x := by
        rw [Nat.sub_add_cancel hj]
      rw [h1, Function.iterate_add_apply, iter_fix_of_not_exists M hno]
    exact hno (hfix ▸ hsink)
  have hstrict : ∀ i j : Fin (n + 1), i < j →
      lt ((nextInMatching M)^[i.1] x) ((nextInMatching M)^[j.1] x) = true := by
    intro i j hij
    have hi_le : i.1 ≤ n := Nat.le_of_lt_succ i.2
    obtain ⟨y, hy⟩ := hex_le i.1 hi_le
    have hstep : (nextInMatching M)^[i.1 + 1] x = y := by
      rw [Function.iterate_succ_apply', nextInMatching_eq_of_mem hM hy]
    have hlty : lt ((nextInMatching M)^[i.1] x) y = true := hM.1 _ hy
    have h1 : (nextInMatching M)^[j.1] x =
        (nextInMatching M)^[(j.1 - (i.1 + 1)) + (i.1 + 1)] x := by
      rw [Nat.sub_add_cancel hij]
    have hsplit : (nextInMatching M)^[j.1] x = (nextInMatching M)^[j.1 - (i.1 + 1)] y := by
      rw [h1, Function.iterate_add_apply, hstep]
    rw [hsplit]
    rcases iter_eq_or_lt htrans hM (j.1 - (i.1 + 1)) y with hEq | hLt
    · exact hEq.symm ▸ hlty
    · exact htrans _ y _ hlty hLt
  have hinj : Function.Injective (fun i : Fin (n + 1) => (nextInMatching M)^[i.1] x) := by
    intro i j heq
    dsimp only at heq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h := hstrict i j hlt
      rw [heq, hirr] at h
      exact Bool.noConfusion h
    · rfl
    · have h := hstrict j i hgt
      rw [heq, hirr] at h
      exact Bool.noConfusion h
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hle
  omega

private theorem comparable_of_iter_eq {n : ℕ} {lt : Fin n → Fin n → Bool}
    (htrans : ∀ i j k, lt i j = true → lt j k = true → lt i k = true)
    {M : Finset (Fin n × Fin n)} (hM : IsMatching (fun p => lt p.1 p.2) M) :
    ∀ (s a b : ℕ) (x y : Fin n), a + b = s →
      (nextInMatching M)^[a] x = (nextInMatching M)^[b] y →
        x = y ∨ lt x y = true ∨ lt y x = true := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b x y hs heq
    cases a with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at heq
      rcases iter_eq_or_lt htrans hM b y with h | h
      · exact Or.inl (heq.trans h)
      · exact Or.inr (Or.inr (heq ▸ h))
    | succ a' =>
      cases b with
      | zero =>
        simp only [Function.iterate_zero, id_eq] at heq
        rcases iter_eq_or_lt htrans hM (a' + 1) x with h | h
        · exact Or.inl (h.symm.trans heq)
        · exact Or.inr (Or.inl (heq ▸ h))
      | succ b' =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
        set u := (nextInMatching M)^[a'] x
        set v := (nextInMatching M)^[b'] y
        by_cases hu : ∃ w, (u, w) ∈ M
        · by_cases hv : ∃ w', (v, w') ∈ M
          · obtain ⟨w, huw⟩ := hu
            obtain ⟨w', hvw'⟩ := hv
            rw [nextInMatching_eq_of_mem hM huw, nextInMatching_eq_of_mem hM hvw'] at heq
            subst heq
            have huv : u = v := hM.2.2 u v w huw hvw'
            exact ih (a' + b') (by omega) a' b' x y rfl huv
          · rw [nextInMatching_eq_self_of_not_exists M hv] at heq
            have heq' : (nextInMatching M)^[a' + 1] x = (nextInMatching M)^[b'] y := by
              simpa [u, v, Function.iterate_succ_apply'] using heq
            exact ih (a' + 1 + b') (by omega) (a' + 1) b' x y rfl heq'
        · rw [nextInMatching_eq_self_of_not_exists M hu] at heq
          have heq' : (nextInMatching M)^[a'] x = (nextInMatching M)^[b' + 1] y := by
            simpa [u, v, Function.iterate_succ_apply'] using heq
          exact ih (a' + (b' + 1)) (by omega) a' (b' + 1) x y rfl heq'

/-- **Dilworth–König Bridge**: for any irreflexive transitive relation `lt` on `Fin n` and any
maximum matching `M` of the bipartite graph `(u, v) ↦ lt u v`, the independence number of the
comparability graph `strictOrderGraph lt hirr` equals `n - M.card`. -/
theorem indepNum_strictOrderGraph_eq_sub_maxMatching {n : ℕ} (lt : Fin n → Fin n → Bool)
    (hirr : ∀ i, lt i i = false)
    (htrans : ∀ i j k, lt i j = true → lt j k = true → lt i k = true)
    {M : Finset (Fin n × Fin n)} (hM : IsMaxMatching (fun p => lt p.1 p.2) M) :
    (strictOrderGraph lt hirr).indepNum = n - M.card := by
  classical
  let G := strictOrderGraph lt hirr
  let H : Fin n × Fin n → Bool := fun p => lt p.1 p.2
  have hMmatch : IsMatching H M := hM.1
  -- Upper bound: every independent set `S` injects into the `n - M.card` sinks.
  have hUpper : G.indepNum ≤ n - M.card := by
    obtain ⟨S, hSind, hScard⟩ := G.exists_isNIndepSet_indepNum
    let f : Fin n → Fin n := fun x => (nextInMatching M)^[n] x
    let leftVerts : Finset (Fin n) := M.image Prod.fst
    have hcard_left : leftVerts.card = M.card := by
      refine Finset.card_image_of_injOn ?_
      intro e₁ he₁ e₂ he₂ hfsteq
      exact Prod.ext hfsteq (hMmatch.2.1 e₁.1 e₁.2 e₂.2 he₁ (hfsteq ▸ he₂))
    have hmaps : Set.MapsTo f (S : Set (Fin n)) (Finset.univ \ leftVerts : Finset (Fin n)) := by
      intro x _
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, leftVerts,
        Finset.mem_image, Prod.exists]
      rintro ⟨a, b, hab, hax⟩
      exact iter_n_sink hirr htrans hMmatch x ⟨b, by simpa [f, ← hax] using hab⟩
    have hinj : Set.InjOn f (S : Set (Fin n)) := by
      intro x hx y hy hxy
      rcases comparable_of_iter_eq htrans hMmatch (n + n) n n x y rfl hxy with rfl | hlt | hgt
      · rfl
      · by_cases hne : x = y
        · exact hne
        · exact (hSind hx hy hne (Or.inl hlt)).elim
      · by_cases hne : x = y
        · exact hne
        · exact (hSind hx hy hne (Or.inr hgt)).elim
    have hle := Finset.card_le_card_of_injOn f hmaps hinj
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      hcard_left, hScard] at hle
    exact hle
  -- Lower bound: König's theorem produces a vertex cover `C` of size `M.card`, giving an
  -- antichain `Finset.univ \ (C.left ∪ C.right)` of size at least `n - M.card`.
  have hLower : n - M.card ≤ G.indepNum := by
    obtain ⟨M₀, C, hM₀, hC, hEq⟩ := exists_maxMatching_eq_minVertexCover H
    have hMcard : M.card = M₀.card := le_antisymm (hM₀.2 M hMmatch) (hM.2 M₀ hM₀.1)
    let A : Finset (Fin n) := Finset.univ \ (C.left ∪ C.right)
    have hAind : G.IsIndepSet (A : Set (Fin n)) := by
      intro u hu v hv _ hadj
      simp only [A, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_union, not_or] at hu hv
      rcases hadj with hlt | hgt
      · rcases hC.1 u v hlt with h | h
        · exact hu.1 h
        · exact hv.2 h
      · rcases hC.1 v u hgt with h | h
        · exact hv.1 h
        · exact hu.2 h
    have hAcard : n - C.size ≤ A.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      exact Nat.sub_le_sub_left (Finset.card_union_le C.left C.right) n
    rw [hMcard, hEq]
    exact hAcard.trans hAind.card_le_indepNum
  exact le_antisymm hUpper hLower

end DilworthKonig

end Papers.arxiv_2306_09006
