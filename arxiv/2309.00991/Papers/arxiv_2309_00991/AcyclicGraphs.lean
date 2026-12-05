module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: DARÍO GARCÍA, MELISSA ROBLES,
   "PSEUDOFINITENESS AND MEASURABILITY OF THE EVERYWHERE INFINITE FOREST", arXiv:2309.00991,
   https://arxiv.org/abs/2309.00991, DOI: https://doi.org/10.1017/jsl.2025.10172. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00991.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.ModelTheory.Encoding

/-!
# Acyclic Graphs, Concrete Tree Models, and Path-Distance Closures (`arXiv:2309.00991v1`)

Formalization of Sections 1 and 2 of Darío García & Melissa Robles, *"Pseudofiniteness and
measurability of the everywhere infinite forest"*, *J. Symbolic Logic* (2025),
DOI `10.1017/jsl.2025.10172` (`arXiv:2309.00991v1`), verified under standard Lean axioms.

## Main declarations

* **Section 1**: `isPseudofiniteStructure_iff_exists_ultraproduct`, `RT3Graph`,
  `rt3Graph_models_sigmaRT3`, `not_realize_sigmaRT3_of_finite`,
  `not_isPseudofiniteStructure_rt3Graph`, `GammaInftyGraph`, `gammaInftyGraph_models_T_infty`,
  `gammaInftyGraph_models_T_infty_dist`, `GammaRegCarrier`, `GammaRegGraph`,
  `gammaRegGraph_models_T_reg_inf`, `gammaRegGraph_models_T_reg_inf_dist`, `model_T_infty_iff`,
  `model_T_reg_iff`, `infinite_of_model_T_reg`.
* **Section 2**: `existsUnique_isPath_of_edist_lt_top`, `ncard_pathSet_eq_dist_add_one`,
  `mem_pathSet_iff_edist_add_eq`, `existsUnique_mem_pathSet_edist`, `convClosure_idem`,
  `finite_convClosure`, `convDeg_convClosure`, `realize_graphPathFormula_iff_exists_isPath`,
  `realize_graphDistFormula_iff_edist_eq`, `realize_graphPathFormula_iff_edist_eq_of_isAcyclic`,
  `distStructure_models_distDefSentence`, `existsUnique_edist_eq_edistToSet_of_convClosure_eq`,
  `edistToSet_pathSet_eq_of_edist_pair`, `exists_center_in_pathSet_of_bounds`,
  `existsUnique_center_in_pathSet_of_bounds`, `prop_2_7_symm_triangle_of_cond_ii`,
  `exists_center_in_convClosure_of_conds`, `existsUnique_center_in_convClosure_of_conds`,
  `exists_center_of_nonempty_pos_conjunction`, `converse_prop_2_7_of_exists_realization`,
  `exists_injective_index_tuple_of_two_le_convDeg`.

## Source correspondence

* `main.tex` (`arXiv:2309.00991v1`): §1 (`L195`, `L208–462`) and §2
  (`\label{unique-path-v0}`, `L483–701`).

## Formalization notes

* **Lemma 2.6(2)** (`\label{unique-c-2}`, `L523`): literal bounds omit $k_2 \le k_1 + d$
  (`counterexample_lemma_2_6_missing_upper_bound`) and vacuous cases admit multiple centers
  (`counterexample_lemma_2_6_vacuous_uniqueness`); repaired in
  `exists_center_in_pathSet_of_bounds` and `existsUnique_center_in_pathSet_of_bounds`.
* **Proposition 2.7** (`\label{unique-c-n}`, `L553`): $\ell_{ij} \in \mathbb{Z}$ alone admits
  $\ell < 0$ (`counterexample_prop_2_7_negative_ell`); requiring $d_{ij} \le k_i + k_j$ repairs
  `exists_center_in_convClosure_of_conds` and `existsUnique_center_in_convClosure_of_conds`.
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set

/-! ## Section 1: Pseudofiniteness and Concrete Tree Models -/

/-- In a countable language `L`, an `L`-structure `M` is pseudofinite iff it is elementarily
equivalent to an `ℕ`-indexed ultraproduct of nonempty finite `L`-structures. -/
theorem isPseudofiniteStructure_iff_exists_ultraproduct (L : Language.{0, 0})
    [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)] (M : Type*)
    [L.Structure M] : IsPseudofiniteStructure L M ↔
      ∃ (V : ℕ → Type) (_ : ∀ k, Fintype (V k)) (_ : ∀ k, Nonempty (V k))
        (_ : ∀ k, L.Structure (V k)) (U : Ultrafilter ℕ), M ≅[L] (U : Filter ℕ).Product V := by
  refine ⟨fun hpsf ↦ ?_, fun ⟨V, instFin, instNe, instStr, U, heq⟩ ↦ ?_⟩
  · have _ : Countable L.Symbols := inferInstance
    obtain ⟨f, hf⟩ := (Set.to_countable (L.completeTheory M)).exists_eq_range
      ⟨(⊤ : L.Sentence), (L.mem_completeTheory (φ := ⊤)).mpr (by simp)⟩
    let conjSent (k : ℕ) : L.Sentence := Formula.iInf fun i : Fin (k + 1) ↦ f i.1
    choose V instFin instNe instStr hV using fun k ↦ isPseudofiniteStructure_iff.mp hpsf
      (conjSent k) (by simp only [Sentence.Realize, conjSent, Formula.realize_iInf]; exact fun i ↦
        (L.mem_completeTheory).mp (hf ▸ Set.mem_range_self i.1))
    let U : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite
    refine ⟨V, instFin, instNe, instStr, U, elementarilyEquivalent_iff.mpr ?_⟩
    have hforward : ∀ σ : L.Sentence, M ⊨ σ → (U : Filter ℕ).Product V ⊨ σ := fun σ hσ ↦ by
      obtain ⟨k₀, rfl⟩ : σ ∈ Set.range f := hf ▸ (L.mem_completeTheory).mpr hσ
      rw [Ultraproduct.sentence_realize]
      have hcof : {k : ℕ | k₀ ≤ k} ∈ Filter.cofinite := Filter.mem_cofinite.mpr
        ((Set.finite_lt_nat k₀).subset fun _ hk ↦ show _ < k₀ from not_le.mp hk)
      exact Filter.mem_of_superset (Ultrafilter.of_le Filter.cofinite hcof) fun k hk ↦ by
        have hk' := hV k; simp only [Sentence.Realize, conjSent, Formula.realize_iInf] at hk'
        exact hk' ⟨k₀, Nat.lt_succ_of_le hk⟩
    exact fun σ ↦ ⟨hforward σ, fun hprod ↦ by_contra fun hnot ↦
      (Sentence.realize_not _).mp (hforward σ.not ((Sentence.realize_not M).mpr hnot)) hprod⟩
  · rw [isPseudofiniteStructure_iff]; intro σ hσ
    obtain ⟨k, hk⟩ := ((Ultraproduct.sentence_realize σ).mp ((heq.realize_sentence σ).mp hσ)).exists
    exact ⟨V k, instFin k, instNe k, instStr k, hk⟩
private def listTree (α : Type*) : SimpleGraph (List α) where
  Adj u v := (∃ a : α, v = a :: u) ∨ (∃ a : α, u = a :: v)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, heq⟩ | ⟨_, heq⟩ <;> { have hl := congrArg List.length heq; simp at hl }⟩
private lemma listTree_connected (α : Type*) : (listTree α).Connected :=
  (connected_iff_exists_forall_reachable _).mpr ⟨[], fun w ↦ by
    induction w with | nil => exact Reachable.refl [] | cons a _ ih =>
      exact ih.trans (Adj.reachable (Or.inl ⟨a, rfl⟩))⟩
private lemma listTree_isAcyclic (α : Type*) : (listTree α).IsAcyclic := by
  classical
  intro v₀ c hc
  obtain ⟨m, hm_mem, hm_max⟩ := c.support.toFinset.exists_max_image List.length
    ⟨v₀, List.mem_toFinset.mpr c.start_mem_support⟩
  have hm_supp : m ∈ c.support := List.mem_toFinset.mp hm_mem
  let c' := c.rotate m hm_supp; have hc' : c'.IsCycle := hc.rotate hm_supp
  have hx_le : c'.snd.length ≤ m.length := hm_max _ (List.mem_toFinset.mpr
    ((c.mem_support_rotate_iff m hm_supp).mp (c'.getVert_mem_support 1)))
  have hy_le : c'.penultimate.length ≤ m.length := hm_max _ (List.mem_toFinset.mpr
    ((c.mem_support_rotate_iff m hm_supp).mp (c'.getVert_mem_support _)))
  have hx_eq : c'.snd = m.tail := (c'.adj_snd hc'.not_nil).elim
    (fun ⟨_, heq⟩ ↦ by have hl := congrArg List.length heq; simp at hl; omega)
    (fun ⟨_, heq⟩ ↦ (congrArg List.tail heq).symm)
  have hy_eq : c'.penultimate = m.tail := (c'.adj_penultimate hc'.not_nil).symm.elim
    (fun ⟨_, heq⟩ ↦ by have hl := congrArg List.length heq; simp at hl; omega)
    (fun ⟨_, heq⟩ ↦ (congrArg List.tail heq).symm)
  exact hc'.snd_ne_penultimate (hx_eq.trans hy_eq.symm)
/-- The rooted $3$-branching tree $\textsc{RT}_3$ on `List (Fin 3)`. -/
def RT3Graph : SimpleGraph (List (Fin 3)) := listTree (Fin 3)
/-- Adjacency characterization in `RT3Graph`. -/
@[simp] theorem rt3Graph_adj (u v : List (Fin 3)) :
    RT3Graph.Adj u v ↔ (∃ i : Fin 3, v = i :: u) ∨ (∃ i : Fin 3, u = i :: v) := Iff.rfl
/-- `RT3Graph` is connected. -/
theorem rt3Graph_connected : RT3Graph.Connected := listTree_connected (Fin 3)
/-- `RT3Graph` is acyclic. -/
theorem rt3Graph_isAcyclic : RT3Graph.IsAcyclic := listTree_isAcyclic (Fin 3)
/-- The vertex carrier `List (Fin 3)` of `RT3Graph` is countable. -/
theorem rt3Graph_countable : Countable (List (Fin 3)) := inferInstance
/-- `RT3Graph` models `sigmaRT3`: `[]` has degree `3` and non-root vertices have degree `4`. -/
theorem rt3Graph_models_sigmaRT3 :
    @Sentence.Realize _ (List (Fin 3)) RT3Graph.structure sigmaRT3 := by
  rw [realize_sigmaRT3]
  refine ⟨[], ⟨fun i ↦ [i], fun _ _ h ↦ by simpa using h, fun i ↦ Or.inl ⟨i, rfl⟩,
    fun z h ↦ h.elim (fun ⟨i, hr⟩ ↦ ⟨i, hr⟩) (fun ⟨_, h⟩ ↦ by simp at h)⟩, ?_⟩
  rintro (_ | ⟨a, u⟩) hy; · exact absurd rfl hy
  let w : Fin 4 → List (Fin 3) := Fin.cases u (fun i : Fin 3 ↦ i :: a :: u)
  refine ⟨w, ?_, fun i ↦ Fin.cases (Or.inr ⟨a, rfl⟩) (fun i' ↦ Or.inl ⟨i', rfl⟩) i,
    fun z h ↦ h.elim (fun ⟨i, hr⟩ ↦ ⟨i.succ, hr⟩) (fun ⟨_, hr⟩ ↦ ⟨0, (List.cons.inj hr).2.symm⟩)⟩
  intro i j; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;> intro hij
  · rfl
  · have hl := congrArg List.length hij; simp [w] at hl; omega
  · have hl := congrArg List.length hij; simp [w] at hl; omega
  · simp only [w, Fin.cases_succ] at hij; exact congrArg Fin.succ (List.cons.inj hij).1
private lemma degree_eq_of_realize_degExact {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V} {r : ℕ}
    (h : ∃ y : Fin r → V, Function.Injective y ∧ (∀ i, G.Adj v (y i)) ∧
      ∀ z, G.Adj v z → ∃ i, z = y i) : G.degree v = r := by
  classical
  obtain ⟨y, hy_inj, hy_adj, hy_surj⟩ := h
  have hset : G.neighborFinset v = Finset.univ.image y := Finset.ext fun z ↦ by
    simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hz ↦ (hy_surj z hz).imp fun _ h ↦ h.symm, fun ⟨i, hi⟩ ↦ hi ▸ hy_adj i⟩
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_image_of_injective _ hy_inj]; simp
/-- Handshaking-parity obstruction: no nonempty finite simple graph satisfies `sigmaRT3`. -/
theorem not_realize_sigmaRT3_of_finite {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ¬ @Sentence.Realize _ V G.structure sigmaRT3 := by
  classical
  let _ := Fintype.ofFinite V; intro h; obtain ⟨x, hx3, hy4⟩ := (realize_sigmaRT3 G).mp h
  have hsum : ∑ v : V, G.degree v = 3 + (Fintype.card V - 1) * 4 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), degree_eq_of_realize_degExact G hx3,
      Finset.sum_congr rfl (fun y hy ↦
        degree_eq_of_realize_degExact G (hy4 y (Finset.ne_of_mem_erase hy))),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, smul_eq_mul]
  have := G.sum_degrees_eq_twice_card_edges; have : 1 ≤ Fintype.card V := Fintype.card_pos; omega
/-- The countable acyclic graph `RT3Graph` is not pseudofinite as a `Language.graph`-structure. -/
theorem not_isPseudofiniteStructure_rt3Graph :
    ¬ @IsPseudofiniteStructure Language.graph (List (Fin 3)) RT3Graph.structure := by
  let _ : Language.graph.Structure (List (Fin 3)) := RT3Graph.structure
  intro hpsf; let ψ : Language.graph.Sentence := adj.irreflexive ⊓ adj.symmetric ⊓ sigmaRT3
  have hsg := (Theory.simpleGraph_model_iff (V := List (Fin 3))).mp inferInstance
  have hRT3 : (List (Fin 3)) ⊨ ψ := by
    simp only [ψ, Sentence.Realize, Formula.realize_inf]
    exact ⟨⟨Relations.realize_irreflexive.mpr hsg.1, Relations.realize_symmetric.mpr hsg.2⟩,
      rt3Graph_models_sigmaRT3⟩
  obtain ⟨W, instFin, instNe, instStr, hW⟩ := isPseudofiniteStructure_iff.mp hpsf ψ hRT3
  let _ := instFin; let _ := instNe; let _ := instStr
  simp only [ψ, Sentence.Realize, Formula.realize_inf] at hW
  have _ : W ⊨ Theory.simpleGraph := Theory.simpleGraph_model_iff.mpr
    ⟨Relations.realize_irreflexive.mp hW.1.1, Relations.realize_symmetric.mp hW.1.2⟩
  exact not_realize_sigmaRT3_of_finite (simpleGraphOfStructure W)
    (by rw [structure_simpleGraphOfStructure]; exact hW.2)

/-! ### Theories $\mathcal{T}_\infty$ and $\mathcal{T}_r$, and Models $\Gamma_\infty$, $\Gamma_r$ -/

private def walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ {m : ℕ} (z : Fin (m + 1) → V), (∀ i : Fin m, G.Adj (z i.castSucc) (z i.succ)) →
      G.Walk (z ⟨0, Nat.zero_lt_succ m⟩) (z ⟨m, Nat.lt_succ_self m⟩)
  | 0, _, _ => .nil
  | m + 1, z, hadj => Walk.cons (hadj ⟨0, Nat.zero_lt_succ m⟩)
      (walkOfChain (fun i ↦ z i.succ) (fun i ↦ hadj i.succ))
private lemma length_walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ {m : ℕ} (z : Fin (m + 1) → V) (hadj : ∀ i : Fin m, G.Adj (z i.castSucc) (z i.succ)),
      (walkOfChain z hadj).length = m
  | 0, _, _ => rfl | _ + 1, _, _ => by rw [walkOfChain, Walk.length_cons, length_walkOfChain]
private lemma support_walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ {m : ℕ} (z : Fin (m + 1) → V) (hadj : ∀ i : Fin m, G.Adj (z i.castSucc) (z i.succ)),
      (walkOfChain z hadj).support = List.ofFn z
  | 0, _, _ => rfl | _ + 1, z, _ => by
    rw [walkOfChain, Walk.support_cons, support_walkOfChain]; exact (List.ofFn_succ (f := z)).symm
private lemma isPath_walkOfChain {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (z : Fin (m + 1) → V) (hadj : ∀ i : Fin m, G.Adj (z i.castSucc) (z i.succ))
    (hinj : Function.Injective z) : (walkOfChain z hadj).IsPath := by
  rw [Walk.isPath_def, support_walkOfChain]; exact List.nodup_ofFn.mpr hinj
private lemma getVert_injOn_of_isPath {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have h1 : p.support[i]'(by rw [p.length_support]; omega) =
      p.support[j]'(by rw [p.length_support]; omega) := by
    rw [← p.getVert_eq_support_getElem hi, ← p.getVert_eq_support_getElem hj, heq]
  exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp h1
private lemma models_noCycleSentences_iff_isAcyclic {V : Type*} (G : SimpleGraph V) :
    (∀ n : ℕ, @Sentence.Realize _ V G.structure (noCycleSentence n)) ↔ G.IsAcyclic := by
  refine ⟨fun h v c hc ↦ ?_, fun hG n ↦ ?_⟩
  · have hn : 3 ≤ c.length := hc.three_le_length
    cases c with | nil => exact hc.not_nil .nil | @cons _ u _ hadj p' =>
      rw [Walk.length_cons] at hn; have hp' : p'.IsPath := ((Walk.cons_isCycle_iff p' hadj).mp hc).1
      exact (realize_noCycleSentence_of_three_le G hn).mp (h (p'.length + 1))
        (fun i ↦ p'.getVert i.1)
        (fun _ _ hij ↦ Fin.ext (getVert_injOn_of_isPath hp' (by omega) (by omega) hij))
        (fun i ↦ by dsimp only; exact p'.adj_getVert_succ (by have := i.2; omega))
        (by simpa using hadj)
  · rcases lt_or_ge n 3 with hlt | hn
    · exact realize_noCycleSentence_of_lt_three G hlt
    · rw [realize_noCycleSentence_of_three_le G hn]; intro y hinj hadj hadj_last
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hadj0m : G.Adj (y ⟨0, Nat.zero_lt_succ m⟩) (y ⟨m, Nat.lt_succ_self m⟩) := hadj_last.symm
      have hlen := congrArg (fun q : G.Path _ _ ↦ q.1.length) ((hG.subsingleton_path _ _).elim
        ⟨walkOfChain y fun i ↦ hadj i, isPath_walkOfChain y (fun i ↦ hadj i) hinj⟩
        ⟨hadj0m.toWalk, hadj0m.isPath_toWalk⟩)
      rw [length_walkOfChain, Adj.length_toWalk] at hlen; omega
private lemma models_degAtLeastSentences_iff_infinite_neighborSet {V : Type*} (G : SimpleGraph V) :
    (∀ n : ℕ, @Sentence.Realize _ V G.structure (degAtLeastSentence n)) ↔
      ∀ x : V, (G.neighborSet x).Infinite := by
  refine ⟨fun h x hfin ↦ ?_, fun h n ↦ (realize_degAtLeastSentence G n).mpr fun v ↦ ?_⟩
  · obtain ⟨y, hy_inj, hy_adj⟩ :=
      (realize_degAtLeastSentence G ((G.neighborSet x).ncard + 1)).mp (h _) x
    have hle := Set.ncard_le_ncard (Set.range_subset_iff.mpr hy_adj) hfin
    rw [Set.ncard_range_of_injective hy_inj, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    omega
  · let emb := (h v).natEmbedding; exact ⟨fun i : Fin n ↦ (emb i.1).1,
      fun _ _ hij ↦ Fin.ext (emb.injective (Subtype.ext hij)), fun i ↦ (emb i.1).2⟩
private lemma realize_degExactSentence_iff_ncard {V : Type*} (G : SimpleGraph V) (r : ℕ) :
    @Sentence.Realize _ V G.structure (degExactSentence r) ↔
      ∀ x : V, (G.neighborSet x).Finite ∧ (G.neighborSet x).ncard = r := by
  rw [realize_degExactSentence]; refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨y, hy_inj, hy_adj, hy_surj⟩ := h x
    have hset : G.neighborSet x = Set.range y := Set.ext fun z ↦
      ⟨fun hz ↦ (hy_surj z hz).imp fun _ hr ↦ hr.symm, fun ⟨i, hi⟩ ↦ hi ▸ hy_adj i⟩
    rw [hset, Set.ncard_range_of_injective hy_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact ⟨Set.finite_range y, rfl⟩
  · obtain ⟨hfin, hcard⟩ := h x; have _ : Finite (G.neighborSet x) := hfin.to_subtype
    let e : Fin r ≃ G.neighborSet x :=
      (Finite.equivFinOfCardEq ((Nat.card_coe_set_eq _).trans hcard)).symm
    exact ⟨fun i ↦ (e i).1, fun _ _ hij ↦ e.injective (Subtype.ext hij),
      fun i ↦ (e i).2, fun z hz ↦ ⟨e.symm ⟨z, hz⟩, by simp⟩⟩
/-- A simple graph `G` models `T_infty` iff `G` is acyclic and every vertex has infinite degree. -/
theorem model_T_infty_iff {V : Type*} (G : SimpleGraph V) :
    @Theory.Model _ V G.structure T_infty ↔ G.IsAcyclic ∧ ∀ x : V, (G.neighborSet x).Infinite := by
  let _ : Language.graph.Structure V := G.structure
  rw [T_infty_def, Theory.model_union_iff, Theory.model_union_iff,
    ← models_noCycleSentences_iff_isAcyclic G,
    ← models_degAtLeastSentences_iff_infinite_neighborSet G]
  have hsg : V ⊨ Theory.simpleGraph := inferInstance
  simp only [hsg, true_and, Theory.model_iff, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, and_comm]
/-- A simple graph `G` models `T_reg r` iff `G` is acyclic and every vertex has exact degree `r`. -/
theorem model_T_reg_iff {V : Type*} (G : SimpleGraph V) (r : ℕ) :
    @Theory.Model _ V G.structure (T_reg r) ↔
      G.IsAcyclic ∧ ∀ x : V, (G.neighborSet x).Finite ∧ (G.neighborSet x).ncard = r := by
  let _ : Language.graph.Structure V := G.structure
  rw [T_reg_def, Theory.model_union_iff, Theory.model_union_iff,
    ← models_noCycleSentences_iff_isAcyclic G, ← realize_degExactSentence_iff_ncard G r]
  have hsg : V ⊨ Theory.simpleGraph := inferInstance
  simp only [hsg, true_and, Theory.model_iff, Set.mem_singleton_iff, Set.mem_range, forall_eq,
    forall_exists_index, forall_apply_eq_imp_iff, and_comm]
private lemma penultimate_append_of_not_nil {V : Type*} {G : SimpleGraph V} {u w v : V}
    (q : G.Walk u w) {r : G.Walk w v} (hr : ¬ r.Nil) :
    (q.append r).penultimate = r.penultimate := by
  induction q with | nil => rfl | cons _ q' ih =>
    have hne : ¬ (q'.append r).Nil := fun hnil ↦ by
      cases q' with | nil => exact hr hnil | cons _ _ => exact Walk.not_nil_cons hnil
    rw [Walk.cons_append, Walk.penultimate_cons_of_not_nil _ _ hne, ih hr]
private lemma isPath_concat_of_isAcyclic {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {u v w : V} {p : G.Walk u v} (hp : p.IsPath) (hadj : G.Adj v w) (hw : w ≠ p.penultimate) :
    (p.concat hadj).IsPath := by
  refine hp.concat (fun hmem ↦ ?_) hadj
  obtain ⟨q, r, _, hr, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hmem
  have hr_ne : ¬ r.Nil := fun hnil ↦ by cases hnil; exact hadj.ne rfl
  have hpen : p.penultimate = r.penultimate := by
    rw [hp_eq, penultimate_append_of_not_nil q hr_ne]
  exact hG (Walk.cons hadj r) ((Walk.cons_isCycle_iff r hadj).mpr
    ⟨hr, fun he ↦ hw ((hr.eq_penultimate_of_mem_edges he).trans hpen.symm)⟩)
private lemma exists_isPath_of_length_of_two_le_deg {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) (hdeg : ∀ x : V, (G.neighborSet x).Finite ∧ 2 ≤ (G.neighborSet x).ncard)
    (v₀ : V) : ∀ k : ℕ, ∃ (w : V) (p : G.Walk v₀ w), p.IsPath ∧ p.length = k
  | 0 => ⟨v₀, .nil, Walk.IsPath.nil, rfl⟩
  | k + 1 => by
    obtain ⟨v, p, hp, hlen⟩ := exists_isPath_of_length_of_two_le_deg hG hdeg v₀ k
    obtain ⟨hfin, hcard⟩ := hdeg v
    have hpos : 0 < (G.neighborSet v \ {p.penultimate}).ncard := by
      by_cases hm : p.penultimate ∈ G.neighborSet v
      · have := Set.ncard_sdiff_singleton_add_one hm hfin; omega
      · rw [Set.sdiff_singleton_eq_self hm]; omega
    obtain ⟨w, hw_mem, hw_ne⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
    have hw_adj : G.Adj v w := hw_mem
    exact ⟨w, p.concat hw_adj,
      isPath_concat_of_isAcyclic hG hp hw_adj (Set.notMem_singleton_iff.mp hw_ne),
      by rw [Walk.length_concat, hlen]⟩
/-- For `2 ≤ r`, every nonempty model `G` of `T_reg r` is infinite and models `T_reg_inf r`. -/
theorem infinite_of_model_T_reg {V : Type*} [Nonempty V] (G : SimpleGraph V) {r : ℕ}
    (hr : 2 ≤ r) (hM : @Theory.Model _ V G.structure (T_reg r)) :
    Infinite V ∧ @Theory.Model _ V G.structure (T_reg_inf r) := by
  let _ : Language.graph.Structure V := G.structure
  obtain ⟨hG, hdeg⟩ := (model_T_reg_iff G r).mp hM; obtain ⟨v₀⟩ := ‹Nonempty V›
  have hcard_n : ∀ n : ℕ, ∃ x : Fin n → V, Function.Injective x := fun n ↦ by
    obtain ⟨_, p, hp, hlen⟩ := exists_isPath_of_length_of_two_le_deg hG
      (fun x ↦ ⟨(hdeg x).1, hr.trans_eq (hdeg x).2.symm⟩) v₀ n
    exact ⟨fun i ↦ p.getVert i.1,
      fun _ _ hij ↦ Fin.ext (getVert_injOn_of_isPath hp (by omega) (by omega) hij)⟩
  refine ⟨not_finite_iff_infinite.mp fun hfin ↦ ?_, ?_⟩
  · let _ : Fintype V := Fintype.ofFinite V; obtain ⟨x, hx⟩ := hcard_n (Fintype.card V + 1)
    have hle := Fintype.card_le_of_injective x hx; simp only [Fintype.card_fin] at hle; omega
  · rw [T_reg_inf_def, Theory.model_union_iff]
    exact ⟨hM, (Theory.model_iff _).mpr fun _ ⟨n, h⟩ ↦
      h ▸ (realize_cardAtLeastSentence n).mpr (hcard_n n)⟩
/-- For every simple graph `G`, `distStructure G` expands `G.structure` along `graphToDistLHom`. -/
theorem graphToDistLHom_isExpansionOn {V : Type*} (G : SimpleGraph V) :
    @LHom.IsExpansionOn Language.graph distLang graphToDistLHom V G.structure (distStructure G) :=
  let _ : Language.graph.Structure V := G.structure; let _ := distStructure G
  ⟨fun {n} f _ ↦ Empty.elim f, fun {n} R x ↦ by
    cases R; exact propext ((relMap_distStructure G 1 x).trans edist_eq_one_iff_adj)⟩
/-- The canonical connected infinite-branching tree $\Gamma_\infty$ on `List ℕ`. -/
def GammaInftyGraph : SimpleGraph (List ℕ) := listTree ℕ
/-- Adjacency characterization in `GammaInftyGraph`. -/
@[simp] theorem gammaInftyGraph_adj (u v : List ℕ) :
    GammaInftyGraph.Adj u v ↔ (∃ n : ℕ, v = n :: u) ∨ (∃ n : ℕ, u = n :: v) := Iff.rfl
/-- `GammaInftyGraph` is connected. -/
theorem gammaInftyGraph_connected : GammaInftyGraph.Connected := listTree_connected ℕ
/-- `GammaInftyGraph` is acyclic. -/
theorem gammaInftyGraph_isAcyclic : GammaInftyGraph.IsAcyclic := listTree_isAcyclic ℕ
/-- Every vertex in `GammaInftyGraph` has infinite degree. -/
theorem gammaInftyGraph_neighborSet_infinite (x : List ℕ) :
    (GammaInftyGraph.neighborSet x).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ n :: x)
    (fun _ _ h ↦ (List.cons.inj h).1) (fun n ↦ Or.inl ⟨n, rfl⟩)
/-- `GammaInftyGraph` models `T_infty` in `Language.graph`. -/
theorem gammaInftyGraph_models_T_infty :
    @Theory.Model _ (List ℕ) GammaInftyGraph.structure T_infty :=
  (model_T_infty_iff GammaInftyGraph).mpr
    ⟨gammaInftyGraph_isAcyclic, gammaInftyGraph_neighborSet_infinite⟩
/-- Vertex carrier of the canonical infinite $r$-regular acyclic graph $\Gamma_r$. -/
@[expose] def GammaRegCarrier : ℕ → Type
  | 0 => ℕ | 1 => ℕ × Bool | r' + 2 => {l : List (Fin (r' + 2)) // l.IsChain (· ≠ ·)}
/-- The canonical infinite $r$-regular acyclic graph $\Gamma_r$ on `GammaRegCarrier r`. -/
def GammaRegGraph : (r : ℕ) → SimpleGraph (GammaRegCarrier r)
  | 0 => ⊥
  | 1 => { Adj := fun u v ↦ u.1 = v.1 ∧ u.2 ≠ v.2,
           symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩, loopless := ⟨fun _ h ↦ h.2 rfl⟩ }
  | r' + 2 => { Adj := fun u v ↦
                  (∃ i : Fin (r' + 2), v.1 = i :: u.1) ∨ (∃ i : Fin (r' + 2), u.1 = i :: v.1)
                symm := ⟨fun _ _ h ↦ h.symm⟩
                loopless := ⟨fun _ h ↦ by
                  rcases h with ⟨_, heq⟩ | ⟨_, heq⟩ <;>
                    { have hl := congrArg List.length heq; simp at hl }⟩ }
/-- `GammaRegGraph 0` is the edgeless graph on `GammaRegCarrier 0`. -/
@[simp] theorem gammaRegGraph_zero : GammaRegGraph 0 = (⊥ : SimpleGraph (GammaRegCarrier 0)) :=
  by rfl
/-- Adjacency characterization in `GammaRegGraph 1`. -/
@[simp] theorem gammaRegGraph_one_adj (u v : ℕ × Bool) :
    (GammaRegGraph 1).Adj u v ↔ u.1 = v.1 ∧ u.2 ≠ v.2 := by rfl
/-- Adjacency characterization in `GammaRegGraph (r' + 2)`. -/
@[simp] theorem gammaRegGraph_add_two_adj (r' : ℕ) (u v : GammaRegCarrier (r' + 2)) :
    (GammaRegGraph (r' + 2)).Adj u v ↔
      (∃ i : Fin (r' + 2), v.1 = i :: u.1) ∨ (∃ i : Fin (r' + 2), u.1 = i :: v.1) := by rfl
/-- `GammaRegGraph r` is acyclic for every `r : ℕ`. -/
theorem gammaRegGraph_isAcyclic : ∀ r : ℕ, (GammaRegGraph r).IsAcyclic
  | 0 => isAcyclic_bot
  | 1 => fun u c hc ↦ by
    have h1 : (GammaRegGraph 1).Adj u c.snd := c.adj_snd hc.not_nil
    have h2 : (GammaRegGraph 1).Adj u c.penultimate := (c.adj_penultimate hc.not_nil).symm
    refine hc.snd_ne_penultimate (Prod.ext (h1.1.symm.trans h2.1) ?_)
    have hb1 : u.2 ≠ c.snd.2 := h1.2; have hb2 : u.2 ≠ c.penultimate.2 := h2.2
    revert hb1 hb2; cases u.2 <;> cases c.snd.2 <;> cases c.penultimate.2 <;> decide
  | r' + 2 => (listTree_isAcyclic (Fin (r' + 2))).comap
      (⟨Subtype.val, fun h ↦ h⟩ : GammaRegGraph (r' + 2) →g listTree (Fin (r' + 2)))
      Subtype.val_injective
/-- For `2 ≤ r`, `GammaRegGraph r` is connected (an infinite $r$-regular tree). -/
theorem gammaRegGraph_connected {r : ℕ} (hr : 2 ≤ r) : (GammaRegGraph r).Connected := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨[], List.isChain_nil⟩, ?_⟩
  rintro ⟨l, hl⟩; induction l with | nil => exact Reachable.refl _ | cons a _ ih =>
    exact (ih (List.isChain_cons.mp hl).2).trans (Adj.reachable (Or.inl ⟨a, rfl⟩))
/-- Every vertex in `GammaRegGraph r` has finite neighbor set of exact cardinality `r`. -/
theorem gammaRegGraph_neighborSet_ncard : ∀ (r : ℕ) (x : GammaRegCarrier r),
    ((GammaRegGraph r).neighborSet x).Finite ∧ ((GammaRegGraph r).neighborSet x).ncard = r
  | 0, _ => by rw [gammaRegGraph_zero, neighborSet_bot]; exact ⟨Set.finite_empty, Set.ncard_empty _⟩
  | 1, (x : ℕ × Bool) => by
    have hset : (GammaRegGraph 1).neighborSet x = {(x.1, !x.2)} := by
      ext ⟨m, b⟩; change (x.1 = m ∧ x.2 ≠ b) ↔ (m, b) = (x.1, !x.2); rw [Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, by cases hx : x.2 <;> cases b <;> simp_all⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1.symm, by subst h2; cases x.2 <;> decide⟩⟩
    rw [hset]; exact ⟨Set.finite_singleton _, Set.ncard_singleton _⟩
  | r' + 2, (⟨[], hl⟩ : {l : List (Fin (r' + 2)) // l.IsChain (· ≠ ·)}) => by
    let f : Fin (r' + 2) → GammaRegCarrier (r' + 2) := fun i ↦ ⟨[i], List.isChain_singleton i⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦ by simpa [f] using congrArg Subtype.val h
    have hset : (GammaRegGraph (r' + 2)).neighborSet ⟨[], hl⟩ = Set.range f := by
      ext ⟨w, hw⟩; change ((∃ i, w = [i]) ∨ (∃ i, ([] : List _) = i :: w)) ↔ ∃ i, f i = ⟨w, hw⟩
      exact ⟨fun h ↦ h.elim (fun ⟨i, hr⟩ ↦ ⟨i, Subtype.ext hr.symm⟩) (fun ⟨_, h'⟩ ↦ by simp at h'),
        fun ⟨i, h⟩ ↦ Or.inl ⟨i, (congrArg Subtype.val h).symm⟩⟩
    rw [hset, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact ⟨Set.finite_range f, rfl⟩
  | r' + 2, (⟨a :: u, hl⟩ : {l : List (Fin (r' + 2)) // l.IsChain (· ≠ ·)}) => by
    let par : GammaRegCarrier (r' + 2) := ⟨u, (List.isChain_cons.mp hl).2⟩
    let g : {i : Fin (r' + 2) // i ≠ a} → GammaRegCarrier (r' + 2) :=
      fun i ↦ ⟨i.1 :: a :: u, List.isChain_cons_cons.mpr ⟨i.2, hl⟩⟩
    have hg_inj : Function.Injective g := fun _ _ h ↦
      Subtype.ext (List.cons.inj (congrArg Subtype.val h)).1
    have hset : (GammaRegGraph (r' + 2)).neighborSet ⟨a :: u, hl⟩ = insert par (Set.range g) := by
      ext ⟨w, hw⟩; change ((∃ i, w = i :: a :: u) ∨ (∃ i, a :: u = i :: w)) ↔
        (⟨w, hw⟩ : GammaRegCarrier (r' + 2)) = par ∨ ∃ i, g i = ⟨w, hw⟩
      refine ⟨?_, ?_⟩
      · rintro (⟨i, rfl⟩ | ⟨_, h⟩)
        · exact Or.inr ⟨⟨i, (List.isChain_cons_cons.mp hw).1⟩, rfl⟩
        · obtain ⟨_, rfl⟩ := List.cons.inj h; exact Or.inl rfl
      · rintro (h | ⟨i, h⟩)
        · have hw' : w = u := congrArg Subtype.val h; exact Or.inr ⟨a, hw' ▸ rfl⟩
        · exact Or.inl ⟨i.1, (congrArg Subtype.val h).symm⟩
    have hpar_not : par ∉ Set.range g := fun ⟨_, h⟩ ↦ by
      have hl' := congrArg (fun z : GammaRegCarrier (r' + 2) ↦ z.1.length) h
      simp [g, par] at hl'; omega
    have hS_card : (Set.range g).ncard = r' + 1 := by
      rw [Set.ncard_range_of_injective hg_inj, Nat.card_eq_fintype_card]
      have hc : Fintype.card {i : Fin (r' + 2) // i ≠ a} = (Finset.univ.erase a).card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr
          ⟨fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
           fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hc, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]; omega
    rw [hset]; exact ⟨(Set.finite_range g).insert par,
      by rw [Set.ncard_insert_of_notMem hpar_not (Set.finite_range g), hS_card]⟩
/-- `GammaRegGraph r` models `T_reg r` for every `r : ℕ`. -/
theorem gammaRegGraph_models_T_reg (r : ℕ) :
    @Theory.Model _ (GammaRegCarrier r) (GammaRegGraph r).structure (T_reg r) :=
  (model_T_reg_iff (GammaRegGraph r) r).mpr
    ⟨gammaRegGraph_isAcyclic r, gammaRegGraph_neighborSet_ncard r⟩
/-- `GammaRegCarrier r` is nonempty for every `r : ℕ`. -/
instance instNonemptyGammaRegCarrier : ∀ r : ℕ, Nonempty (GammaRegCarrier r)
  | 0 => ⟨(0 : ℕ)⟩ | 1 => ⟨((0 : ℕ), false)⟩ | _ + 2 => ⟨⟨[], List.isChain_nil⟩⟩
/-- `GammaRegCarrier r` is infinite for every `r : ℕ`. -/
instance instInfiniteGammaRegCarrier : ∀ r : ℕ, Infinite (GammaRegCarrier r)
  | 0 => (inferInstance : Infinite ℕ) | 1 => (inferInstance : Infinite (ℕ × Bool))
  | r' + 2 => (infinite_of_model_T_reg _ (by omega) (gammaRegGraph_models_T_reg (r' + 2))).1
/-- `GammaRegGraph r` models `T_reg_inf r` for every `r : ℕ`. -/
theorem gammaRegGraph_models_T_reg_inf (r : ℕ) :
    @Theory.Model _ (GammaRegCarrier r) (GammaRegGraph r).structure (T_reg_inf r) := by
  let _ : Language.graph.Structure (GammaRegCarrier r) := (GammaRegGraph r).structure
  rw [T_reg_inf_def, Theory.model_union_iff]
  refine ⟨gammaRegGraph_models_T_reg r, (Theory.model_iff _).mpr fun _ ⟨n, h⟩ ↦ h ▸ ?_⟩
  let emb := Infinite.natEmbedding (GammaRegCarrier r)
  exact (realize_cardAtLeastSentence n).mpr
    ⟨fun i : Fin n ↦ emb i.1, fun _ _ hij ↦ Fin.ext (emb.injective hij)⟩

/-! ## Section 2: Unique Paths, Closures, and Nearest-Point Projections -/

private lemma path_eq_of_isAcyclic {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) {a b : V}
    {p q : G.Walk a b} (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  congrArg Subtype.val ((hG.subsingleton_path a b).elim ⟨p, hp⟩ ⟨q, hq⟩)
private lemma length_eq_dist_of_isPath {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) : p.length = G.dist a b := by
  obtain ⟨q, hq, hq_dist⟩ := p.reachable.exists_path_of_dist
  rw [path_eq_of_isAcyclic hG hp hq, hq_dist]
private lemma edist_eq_length_of_isPath {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) : G.edist a b = p.length := by
  rw [length_eq_dist_of_isPath hG hp, p.reachable.coe_dist_eq_edist]
private lemma edist_eq_coe_dist {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : G.edist a b < ⊤) : G.edist a b = (G.dist a b : ℕ∞) :=
  (exists_walk_of_edist_ne_top hab.ne).elim fun w _ ↦ w.reachable.coe_dist_eq_edist.symm
private lemma dist_eq_of_edist_eq_coe {V : Type*} {G : SimpleGraph V} {a b : V} {k : ℕ}
    (h : G.edist a b = k) : G.dist a b = k :=
  Nat.cast_injective ((edist_eq_coe_dist (h ▸ ENat.natCast_lt_top k)).symm.trans h)
private lemma dist_eq_add_of_edist_eq_add {V : Type*} {G : SimpleGraph V} {u v w x y z : V}
    (huv : G.edist u v < ⊤) (h : G.edist u v = G.edist w x + G.edist y z) :
    G.edist w x < ⊤ ∧ G.edist y z < ⊤ ∧ G.dist u v = G.dist w x + G.dist y z := by
  have hwx : G.edist w x < ⊤ := lt_of_le_of_lt le_self_add (h.symm.trans_lt huv)
  have hyz : G.edist y z < ⊤ := lt_of_le_of_lt le_add_self (h.symm.trans_lt huv)
  rw [edist_eq_coe_dist huv, edist_eq_coe_dist hwx, edist_eq_coe_dist hyz] at h
  exact ⟨hwx, hyz, Nat.cast_injective (by push_cast at h ⊢; exact h)⟩
/-- In an acyclic graph, if `G.edist a b < ⊤`, there is a unique simple path from `a` to `b`. -/
theorem existsUnique_isPath_of_edist_lt_top {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b : V} (hab : G.edist a b < ⊤) : ∃! p : G.Walk a b, p.IsPath :=
  let ⟨w, _⟩ := exists_walk_of_edist_ne_top hab.ne
  let ⟨p, hp, _⟩ := w.reachable.exists_path_of_dist
  ⟨p, hp, fun _ hq ↦ path_eq_of_isAcyclic hG hq hp⟩
/-- `pathSet G a b` is symmetric in `a` and `b`. -/
theorem pathSet_comm {V : Type*} (G : SimpleGraph V) (a b : V) :
    pathSet G a b = pathSet G b a := by
  ext v; simp only [mem_pathSet_iff]
  exact ⟨fun ⟨p, hp, hv⟩ ↦ ⟨p.reverse, hp.reverse, p.support_reverse ▸ List.mem_reverse.mpr hv⟩,
    fun ⟨p, hp, hv⟩ ↦ ⟨p.reverse, hp.reverse, p.support_reverse ▸ List.mem_reverse.mpr hv⟩⟩
/-- When `G.edist a b = ⊤`, `pathSet G a b` is empty. -/
theorem pathSet_eq_empty_of_edist_eq_top {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : G.edist a b = ⊤) : pathSet G a b = ∅ := by
  ext v; simp only [mem_pathSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun p _ _ ↦ absurd (hab ▸ p.edist_le) (not_le_of_gt (ENat.natCast_lt_top p.length))
/-- If `v ∈ pathSet G a b`, then `G.edist a b < ⊤`. -/
theorem edist_lt_top_of_mem_pathSet {V : Type*} {G : SimpleGraph V} {a b v : V}
    (hv : v ∈ pathSet G a b) : G.edist a b < ⊤ :=
  let ⟨p, _, _⟩ := mem_pathSet_iff.mp hv; lt_of_le_of_lt p.edist_le (ENat.natCast_lt_top p.length)
/-- Start vertex membership in `pathSet G a b` when `G.edist a b < ⊤`. -/
theorem left_mem_pathSet_of_edist_lt_top {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : G.edist a b < ⊤) : a ∈ pathSet G a b :=
  let ⟨w, _⟩ := exists_walk_of_edist_ne_top hab.ne
  let ⟨p, hp, _⟩ := w.reachable.exists_path_of_dist
  mem_pathSet_iff.mpr ⟨p, hp, p.start_mem_support⟩
/-- End vertex membership in `pathSet G a b` when `G.edist a b < ⊤`. -/
theorem right_mem_pathSet_of_edist_lt_top {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : G.edist a b < ⊤) : b ∈ pathSet G a b := by
  rw [pathSet_comm]; exact left_mem_pathSet_of_edist_lt_top (by rwa [SimpleGraph.edist_comm])
/-- In an acyclic graph, `pathSet G a b` equals the support of the unique simple path `p`. -/
theorem pathSet_eq_support_of_isPath {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) : pathSet G a b = {v : V | v ∈ p.support} := by
  ext v; simp only [mem_pathSet_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨q, hq, hv⟩ ↦ path_eq_of_isAcyclic hG hq hp ▸ hv, fun hv ↦ ⟨p, hp, hv⟩⟩
/-- In an acyclic graph, `pathSet G a a = {a}`. -/
@[simp] theorem pathSet_self {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) (a : V) :
    pathSet G a a = {a} := by
  rw [pathSet_eq_support_of_isPath hG Walk.IsPath.nil]; ext v; simp
/-- In an acyclic graph, every `pathSet G a b` is finite. -/
theorem finite_pathSet {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) (a b : V) :
    (pathSet G a b).Finite := by
  rcases eq_or_lt_of_le (le_top : G.edist a b ≤ ⊤) with htop | hlt
  · rw [pathSet_eq_empty_of_edist_eq_top htop]; exact Set.finite_empty
  · obtain ⟨p, hp, _⟩ := existsUnique_isPath_of_edist_lt_top hG hlt
    rw [pathSet_eq_support_of_isPath hG hp]; exact p.support.finite_toSet
/-- In an acyclic graph with `G.edist a b < ⊤`, `(pathSet G a b).ncard = G.dist a b + 1`. -/
theorem ncard_pathSet_eq_dist_add_one {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b : V} (hab : G.edist a b < ⊤) : (pathSet G a b).ncard = G.dist a b + 1 := by
  classical
  obtain ⟨p, hp, _⟩ := existsUnique_isPath_of_edist_lt_top hG hab
  rw [show pathSet G a b = p.support.toFinset from Set.ext fun _ ↦ by
    simp [pathSet_eq_support_of_isPath hG hp], Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hp.support_nodup, p.length_support, length_eq_dist_of_isPath hG hp]
/-- In an acyclic graph with `G.edist a b < ⊤`, `G.dist a b = (pathSet G a b).ncard - 1`. -/
theorem dist_eq_ncard_pathSet_sub_one {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b : V} (hab : G.edist a b < ⊤) : G.dist a b = (pathSet G a b).ncard - 1 := by
  rw [ncard_pathSet_eq_dist_add_one hG hab]; omega
/-- Concatenation of two paths meeting at most at `c` in an acyclic graph yields the unique path
between their outer endpoints. -/
theorem edist_eq_add_and_pathSet_eq_union_of_inter_subset {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {a c b : V} (hac : G.edist a c < ⊤) (hcb : G.edist c b < ⊤)
    (hinter : pathSet G a c ∩ pathSet G c b ⊆ {c}) :
    G.edist a b = G.edist a c + G.edist c b ∧
      pathSet G a b = pathSet G a c ∪ pathSet G c b ∧ c ∈ pathSet G a b := by
  obtain ⟨p₁, hp₁, _⟩ := existsUnique_isPath_of_edist_lt_top hG hac
  obtain ⟨p₂, hp₂, _⟩ := existsUnique_isPath_of_edist_lt_top hG hcb
  have hp_app : (p₁.append p₂).IsPath :=
    (Walk.isPath_append p₁ p₂).mpr ⟨hp₁, hp₂.tail, fun v hv₁ hv₂ ↦ by
      have hvc : v = c := Set.mem_singleton_iff.mp (hinter ⟨mem_pathSet_iff.mpr ⟨p₁, hp₁, hv₁⟩,
        mem_pathSet_iff.mpr ⟨p₂, hp₂, List.mem_of_mem_tail hv₂⟩⟩)
      have hnd := hp₂.support_nodup; rw [← Walk.cons_tail_support] at hnd
      exact (List.nodup_cons.mp hnd).1 (hvc ▸ hv₂)⟩
  refine ⟨?_, ?_, mem_pathSet_iff.mpr
    ⟨p₁.append p₂, hp_app, (p₁.mem_support_append_iff p₂).mpr (Or.inl p₁.end_mem_support)⟩⟩
  · rw [edist_eq_length_of_isPath hG hp_app, edist_eq_length_of_isPath hG hp₁,
      edist_eq_length_of_isPath hG hp₂, Walk.length_append, Nat.cast_add]
  · rw [pathSet_eq_support_of_isPath hG hp_app, pathSet_eq_support_of_isPath hG hp₁,
      pathSet_eq_support_of_isPath hG hp₂]; ext v; simp [Walk.mem_support_append_iff]
/-- Splitting `pathSet G a b` at any `c ∈ pathSet G a b` in an acyclic graph. -/
theorem pathSet_split_of_mem {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b c : V} (hc : c ∈ pathSet G a b) :
    G.edist a c + G.edist c b = G.edist a b ∧ pathSet G a b = pathSet G a c ∪ pathSet G c b ∧
      pathSet G a c ∩ pathSet G c b = {c} := by
  classical
  obtain ⟨p, hp, _⟩ := existsUnique_isPath_of_edist_lt_top hG (edist_lt_top_of_mem_pathSet hc)
  have hc_supp : c ∈ p.support := by rwa [pathSet_eq_support_of_isPath hG hp] at hc
  let p₁ := p.takeUntil c hc_supp; let p₂ := p.dropUntil c hc_supp
  have hp₁ : p₁.IsPath := hp.takeUntil hc_supp; have hp₂ : p₂.IsPath := hp.dropUntil hc_supp
  have happ : p₁.append p₂ = p := Walk.take_spec p hc_supp; refine ⟨?_, ?_, ?_⟩
  · rw [edist_eq_length_of_isPath hG hp₁, edist_eq_length_of_isPath hG hp₂,
      edist_eq_length_of_isPath hG hp, ← happ, Walk.length_append, Nat.cast_add]
  · rw [pathSet_eq_support_of_isPath hG hp, pathSet_eq_support_of_isPath hG hp₁,
      pathSet_eq_support_of_isPath hG hp₂, ← happ]; ext v; simp [Walk.mem_support_append_iff]
  · rw [pathSet_eq_support_of_isPath hG hp₁, pathSet_eq_support_of_isPath hG hp₂]
    ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hv₁, hv₂⟩ ↦ ?_, fun hvc ↦ by
      subst hvc; exact ⟨p₁.end_mem_support, p₂.start_mem_support⟩⟩
    rw [← Walk.cons_tail_support] at hv₂
    exact (List.mem_cons.mp hv₂).resolve_right (((Walk.isPath_append p₁ p₂).mp (happ ▸ hp)).2.2 hv₁)
private lemma getVert_append_length_left {V : Type*} {G : SimpleGraph V} {u w v : V}
    (q₁ : G.Walk u w) (q₂ : G.Walk w v) : (q₁.append q₂).getVert q₁.length = w := by
  induction q₁ with | nil => exact q₂.getVert_zero | cons _ q₁' ih => exact ih q₂
/-- In an acyclic graph with `G.edist a b = d` (`d : ℕ`), for every `r ≤ d` there is a unique
`c ∈ pathSet G a b` with `G.edist a c = r`, and moreover `G.edist c b = d - r`. -/
theorem existsUnique_mem_pathSet_edist {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b : V} {d r : ℕ} (hd : G.edist a b = d) (hr : r ≤ d) :
    (∃! c : V, c ∈ pathSet G a b ∧ G.edist a c = r) ∧
      ∀ c : V, c ∈ pathSet G a b → G.edist a c = r → G.edist c b = (d - r : ℕ) := by
  classical
  have hab : G.edist a b < ⊤ := hd ▸ ENat.natCast_lt_top d
  obtain ⟨p, hp, _⟩ := existsUnique_isPath_of_edist_lt_top hG hab
  have hplen : p.length = d := (length_eq_dist_of_isPath hG hp).trans (dist_eq_of_edist_eq_coe hd)
  have hgv_eq (c : V) (hc : c ∈ p.support) : p.getVert (p.takeUntil c hc).length = c ∧
      (p.takeUntil c hc).length ≤ p.length ∧ G.edist a c = (p.takeUntil c hc).length := by
    have happ := Walk.take_spec p hc
    have hgv := getVert_append_length_left (p.takeUntil c hc) (p.dropUntil c hc); rw [happ] at hgv
    exact ⟨hgv, by have := congrArg Walk.length happ; rw [Walk.length_append] at this; omega,
      edist_eq_length_of_isPath hG (hp.takeUntil hc)⟩
  refine ⟨⟨p.getVert r, ?_, ?_⟩, fun c hc hac ↦ ?_⟩
  · obtain ⟨hgv, hle, hed⟩ := hgv_eq (p.getVert r) (p.getVert_mem_support r)
    exact ⟨by rw [pathSet_eq_support_of_isPath hG hp]; exact p.getVert_mem_support r,
      hed.trans (congrArg Nat.cast (getVert_injOn_of_isPath hp hle (hplen ▸ hr) hgv))⟩
  · rintro c ⟨hc, hac⟩
    obtain ⟨hgv, _, hed⟩ := hgv_eq c (by rwa [pathSet_eq_support_of_isPath hG hp] at hc)
    exact hgv.symm.trans (congrArg p.getVert (Nat.cast_injective (hed.symm.trans hac)))
  · obtain ⟨_, hcb, hn⟩ := dist_eq_add_of_edist_eq_add hab (pathSet_split_of_mem hG hc).1.symm
    rw [dist_eq_of_edist_eq_coe hd, dist_eq_of_edist_eq_coe hac] at hn
    exact (edist_eq_coe_dist hcb).trans (congrArg Nat.cast (by omega))

/-! ### Closures and Distance-Language Formulas -/

private lemma pathSet_subset_union_of_edist_lt_top {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {u c v : V} (huc : G.edist u c < ⊤) (hcv : G.edist c v < ⊤) :
    pathSet G u v ⊆ pathSet G u c ∪ pathSet G c v := by
  classical
  obtain ⟨p₁, hp₁, _⟩ := existsUnique_isPath_of_edist_lt_top hG huc
  obtain ⟨p₂, hp₂, _⟩ := existsUnique_isPath_of_edist_lt_top hG hcv
  rw [pathSet_eq_support_of_isPath hG (p₁.append p₂).bypass_isPath,
    pathSet_eq_support_of_isPath hG hp₁, pathSet_eq_support_of_isPath hG hp₂]
  exact fun x hx ↦ (p₁.mem_support_append_iff p₂).mp
    ((p₁.append p₂).support_bypass_subset_support hx)
/-- Every set is contained in its convex closure. -/
theorem subset_convClosure {V : Type*} (G : SimpleGraph V) (A : Set V) :
    A ⊆ convClosure G A := fun _ ha ↦ by rw [convClosure_def]; exact Or.inl ha
/-- `convClosure G` is monotone with respect to set inclusion. -/
theorem convClosure_mono {V : Type*} {G : SimpleGraph V} {A B : Set V} (hAB : A ⊆ B) :
    convClosure G A ⊆ convClosure G B := fun _ hv ↦
  let ⟨a, ha, a', ha', hv_p⟩ := mem_convClosure_iff.mp hv
  mem_convClosure_iff.mpr ⟨a, hAB ha, a', hAB ha', hv_p⟩
/-- In an acyclic graph, `convClosure G` is idempotent. -/
@[simp] theorem convClosure_idem {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) (A : Set V) :
    convClosure G (convClosure G A) = convClosure G A := by
  refine Subset.antisymm (fun v hv ↦ ?_) (subset_convClosure G _)
  obtain ⟨x₁, hx₁, x₂, hx₂, hv_x⟩ := mem_convClosure_iff.mp hv
  obtain ⟨a₁, ha₁, a₁', ha₁', hx₁_p⟩ := mem_convClosure_iff.mp hx₁
  obtain ⟨a₂, ha₂, a₂', ha₂', hx₂_p⟩ := mem_convClosure_iff.mp hx₂
  have hs₁ := pathSet_split_of_mem hG hx₁_p; have hs₂ := pathSet_split_of_mem hG hx₂_p
  have ha₁x₁ := (dist_eq_add_of_edist_eq_add (edist_lt_top_of_mem_pathSet hx₁_p) hs₁.1.symm).1
  have ha₂x₂ := (dist_eq_add_of_edist_eq_add (edist_lt_top_of_mem_pathSet hx₂_p) hs₂.1.symm).1
  have ha₁x₂ : G.edist a₁ x₂ < ⊤ := lt_of_le_of_lt G.edist_triangle
    (ENat.add_lt_top.mpr ⟨ha₁x₁, edist_lt_top_of_mem_pathSet hv_x⟩)
  have ha₁a₂ : G.edist a₁ a₂ < ⊤ := lt_of_le_of_lt G.edist_triangle
    (ENat.add_lt_top.mpr ⟨ha₁x₂, by rwa [SimpleGraph.edist_comm]⟩)
  rcases pathSet_subset_union_of_edist_lt_top hG
      (by rwa [SimpleGraph.edist_comm]) ha₁x₂ hv_x with hv₁ | hv_a₁x₂
  · rw [pathSet_comm] at hv₁
    exact mem_convClosure_iff.mpr ⟨a₁, ha₁, a₁', ha₁', hs₁.2.1 ▸ Or.inl hv₁⟩
  · exact (pathSet_subset_union_of_edist_lt_top hG ha₁a₂ ha₂x₂ hv_a₁x₂).elim
      (fun hv₂ ↦ mem_convClosure_iff.mpr ⟨a₁, ha₁, a₂, ha₂, hv₂⟩)
      (fun hv₃ ↦ mem_convClosure_iff.mpr ⟨a₂, ha₂, a₂', ha₂', hs₂.2.1 ▸ Or.inl hv₃⟩)
/-- In an acyclic graph, every `pathSet G a₁ a₂` is convex (`convClosure = self`). -/
theorem convClosure_pathSet {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) (a₁ a₂ : V) :
    convClosure G (pathSet G a₁ a₂) = pathSet G a₁ a₂ := by
  refine Subset.antisymm (fun v hv ↦ ?_) (subset_convClosure G _)
  obtain ⟨x, hx, y, hy, hv_xy⟩ := mem_convClosure_iff.mp hv
  have huni_x := (pathSet_split_of_mem hG hx).2.1
  rcases (huni_x ▸ hy : y ∈ pathSet G a₁ x ∪ pathSet G x a₂) with hy₁ | hy₂
  · have hsub_y := (pathSet_split_of_mem hG hy₁).2.1; rw [pathSet_comm G y x] at hsub_y
    exact huni_x ▸ Or.inl (hsub_y ▸ Or.inr hv_xy)
  · exact huni_x ▸ Or.inr ((pathSet_split_of_mem hG hy₂).2.1 ▸ Or.inl hv_xy)
/-- In an acyclic graph, the convex closure of a finite set is finite. -/
theorem finite_convClosure {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {A : Set V} (hA : A.Finite) : (convClosure G A).Finite := by
  have heq : convClosure G A = A ∪ ⋃ a ∈ A, ⋃ a' ∈ A, pathSet G a a' := by
    ext v; simp [convClosure_def]
  exact heq ▸ hA.union (hA.biUnion fun a _ ↦ hA.biUnion fun a' _ ↦ finite_pathSet hG a a')
/-- In an acyclic graph, `convDeg G (convClosure G A) c = convDeg G A c`. -/
@[simp] theorem convDeg_convClosure {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    (A : Set V) (c : V) : convDeg G (convClosure G A) c = convDeg G A c := by
  rw [convDeg_def, convDeg_def, convClosure_idem hG]
/-- `graphPathFormula k x y` holds iff there is a length-`k` simple path from `v x` to `v y`. -/
theorem realize_graphPathFormula_iff_exists_isPath {V : Type*} (G : SimpleGraph V)
    {α : Type*} (k : ℕ) (x y : α) (v : α → V) :
    @Formula.Realize _ V G.structure α (graphPathFormula k x y) v ↔
      ∃ p : G.Walk (v x) (v y), p.IsPath ∧ p.length = k := by
  rw [realize_graphPathFormula]
  exact ⟨fun ⟨z, hz0, hzk, hinj, hadj⟩ ↦ ⟨(walkOfChain z hadj).copy hz0 hzk,
      (Walk.isPath_copy _ hz0 hzk).mpr (isPath_walkOfChain z hadj hinj),
      by rw [Walk.length_copy, length_walkOfChain]⟩,
    fun ⟨p, hp, hlen⟩ ↦ ⟨fun i ↦ p.getVert i.1, p.getVert_zero, by simp [← hlen],
      fun i j hij ↦ Fin.ext (getVert_injOn_of_isPath hp (by omega) (by omega) hij),
      fun i ↦ by simp only [Fin.val_castSucc, Fin.val_succ]; exact p.adj_getVert_succ (by omega)⟩⟩
/-- In any simple graph `G`, `graphDistFormula k x y` holds iff `G.edist (v x) (v y) = k`. -/
theorem realize_graphDistFormula_iff_edist_eq {V : Type*} (G : SimpleGraph V)
    {α : Type*} (k : ℕ) (x y : α) (v : α → V) :
    @Formula.Realize _ V G.structure α (graphDistFormula k x y) v ↔ G.edist (v x) (v y) = k := by
  let _ : Language.graph.Structure V := G.structure
  simp only [graphDistFormula_def, Formula.realize_inf, Formula.realize_iInf, Formula.realize_not,
    realize_graphPathFormula_iff_exists_isPath]
  refine ⟨fun ⟨⟨p, _, hlen⟩, hno⟩ ↦ le_antisymm (hlen ▸ p.edist_le) ?_, fun hed ↦ ?_⟩
  · by_contra hlt; push Not at hlt; obtain ⟨q, hq, hq_len⟩ := p.reachable.exists_path_of_dist
    rw [← p.reachable.coe_dist_eq_edist] at hlt
    exact hno ⟨G.dist (v x) (v y), Nat.cast_lt.mp hlt⟩ ⟨q, hq, hq_len⟩
  · obtain ⟨w, _⟩ := exists_walk_of_edist_ne_top (hed ▸ ENat.natCast_ne_top k)
    obtain ⟨p, hp, hp_len⟩ := w.reachable.exists_path_of_dist
    exact ⟨⟨p, hp, hp_len.trans (dist_eq_of_edist_eq_coe hed)⟩, fun j ⟨q, _, hq_len⟩ ↦
      not_lt_of_ge (Nat.cast_le.mp (by rw [← hed, ← hq_len]; exact q.edist_le)) j.2⟩
/-- In an acyclic graph `G`, `graphPathFormula k x y` holds iff `G.edist (v x) (v y) = k`. -/
theorem realize_graphPathFormula_iff_edist_eq_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {α : Type*} (k : ℕ) (x y : α) (v : α → V) :
    @Formula.Realize _ V G.structure α (graphPathFormula k x y) v ↔ G.edist (v x) (v y) = k := by
  rw [realize_graphPathFormula_iff_exists_isPath]
  refine ⟨fun ⟨p, hp, hlen⟩ ↦ by rw [edist_eq_length_of_isPath hG hp, hlen], fun hed ↦ ?_⟩
  obtain ⟨p, hp, _⟩ := existsUnique_isPath_of_edist_lt_top hG (hed ▸ ENat.natCast_lt_top k)
  exact ⟨p, hp, (length_eq_dist_of_isPath hG hp).trans (dist_eq_of_edist_eq_coe hed)⟩
/-- For every acyclic graph `G`, `distStructure G` satisfies `distDefSentence k` for all `k : ℕ`. -/
theorem distStructure_models_distDefSentence {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) (k : ℕ) :
    @Sentence.Realize distLang V (distStructure G) (distDefSentence k) := by
  let _ : Language.graph.Structure V := G.structure; let _ := distStructure G
  have _ : graphToDistLHom.IsExpansionOn V := graphToDistLHom_isExpansionOn G
  simp only [distDefSentence_def, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iff,
    Formula.realize_relabel, realize_distAtomFormula, Term.realize_var, Sum.elim_inr]; intro x
  change G.edist (x 0) (x 1) = k ↔ (graphToDistLHom.onFormula (graphPathFormula k 0 1)).Realize x
  rw [LHom.realize_onFormula graphToDistLHom,
    realize_graphPathFormula_iff_edist_eq_of_isAcyclic hG k 0 1 x]
/-- `distStructure GammaInftyGraph` models `T_infty_dist`. -/
theorem gammaInftyGraph_models_T_infty_dist :
    @Theory.Model distLang (List ℕ) (distStructure GammaInftyGraph) T_infty_dist := by
  let _ := GammaInftyGraph.structure; let _ := distStructure GammaInftyGraph
  have _ : graphToDistLHom.IsExpansionOn (List ℕ) := graphToDistLHom_isExpansionOn GammaInftyGraph
  rw [T_infty_dist_def, Theory.model_union_iff, LHom.onTheory_model]
  exact ⟨gammaInftyGraph_models_T_infty, (Theory.model_iff _).mpr fun _ ⟨k, h⟩ ↦
    h ▸ distStructure_models_distDefSentence gammaInftyGraph_isAcyclic k⟩
/-- `distStructure (GammaRegGraph r)` models `T_reg_inf_dist r` for every `r : ℕ`. -/
theorem gammaRegGraph_models_T_reg_inf_dist (r : ℕ) :
    @Theory.Model distLang (GammaRegCarrier r) (distStructure (GammaRegGraph r))
      (T_reg_inf_dist r) := by
  let _ := (GammaRegGraph r).structure; let _ := distStructure (GammaRegGraph r)
  have _ : graphToDistLHom.IsExpansionOn _ := graphToDistLHom_isExpansionOn (GammaRegGraph r)
  rw [T_reg_inf_dist_def, Theory.model_union_iff, LHom.onTheory_model]
  exact ⟨gammaRegGraph_models_T_reg_inf r, (Theory.model_iff _).mpr fun _ ⟨k, h⟩ ↦
    h ▸ distStructure_models_distDefSentence (gammaRegGraph_isAcyclic r) k⟩

/-! ### Nearest-Point Projection on Convex Sets -/

/-- Any `c ∈ A` minimizing `G.edist b c = G.edistToSet b A < ⊤` in an acyclic graph satisfies
`pathSet G b c ∩ A = {c}`. -/
theorem pathSet_inter_eq_singleton_of_edist_eq_edistToSet {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {A : Set V} {b c : V} (hc : c ∈ A)
    (hmin : G.edistToSet b A = G.edist b c) (hlt : G.edistToSet b A < ⊤) :
    pathSet G b c ∩ A = {c} := by
  have hbc : G.edist b c < ⊤ := hmin ▸ hlt
  ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx_p, hx_A⟩ ↦ ?_, fun hxc ↦ by
    subst hxc; exact ⟨right_mem_pathSet_of_edist_lt_top hbc, hc⟩⟩
  obtain ⟨hbx, hxc, hn_sum⟩ := dist_eq_add_of_edist_eq_add hbc (pathSet_split_of_mem hG hx_p).1.symm
  have hn_le : G.dist b c ≤ G.dist b x := Nat.cast_le.mp (by
    rw [← edist_eq_coe_dist hbc, ← edist_eq_coe_dist hbx, ← hmin]
    exact G.edistToSet_le_of_mem hx_A)
  exact edist_eq_zero_iff.mp ((edist_eq_coe_dist hxc).trans (by exact_mod_cast (by omega)))
/-- Distance additivity across a convex set `A` (`convClosure G A = A`) in an acyclic graph. -/
theorem edist_eq_add_of_pathSet_inter_eq_singleton {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {A : Set V} (hA : convClosure G A = A) {b c : V}
    (hc : c ∈ A) (hbc : G.edist b c < ⊤) (hinter : pathSet G b c ∩ A = {c}) :
    ∀ a ∈ A, G.edist b a = G.edist b c + G.edist c a := fun a ha ↦ by
  rcases eq_or_lt_of_le (le_top : G.edist c a ≤ ⊤) with htop | hca
  · have hba_top : G.edist b a = ⊤ := by_contra fun hne ↦ by
      have hca_le : G.edist c a ≤ G.edist b c + G.edist b a := by
        rw [@SimpleGraph.edist_comm _ G b c]; exact G.edist_triangle
      exact absurd (htop ▸ hca_le)
        (not_le_of_gt (ENat.add_lt_top.mpr ⟨hbc, lt_top_iff_ne_top.mpr hne⟩))
    rw [hba_top, htop]; simp
  · have hsub_A : pathSet G c a ⊆ A := fun v hv ↦ hA ▸ mem_convClosure_iff.mpr ⟨c, hc, a, ha, hv⟩
    exact (edist_eq_add_and_pathSet_eq_union_of_inter_subset hG hbc hca
      ((Set.inter_subset_inter_right _ hsub_A).trans hinter.subset)).1
/-- Unique closest point in a convex subset `A` (`convClosure G A = A`) of an acyclic graph `G`:
whenever `G.edistToSet b A < ⊤`, there is a unique `c ∈ A` with `G.edistToSet b A = G.edist b c`. -/
theorem existsUnique_edist_eq_edistToSet_of_convClosure_eq {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {A : Set V} (hA : convClosure G A = A) {b : V}
    (hb : G.edistToSet b A < ⊤) : ∃! c : V, c ∈ A ∧ G.edistToSet b A = G.edist b c := by
  obtain ⟨ℓ, hℓ⟩ := ENat.ne_top_iff_exists.mp hb.ne
  obtain ⟨c, hc, hbc⟩ : ∃ c ∈ A, G.edist b c = ℓ := by
    by_contra hnone; push Not at hnone
    have hge := G.le_edistToSet_iff.mpr fun a ha ↦ Order.add_one_le_of_lt
      (lt_of_le_of_ne (hℓ ▸ G.edistToSet_le_of_mem ha) (Ne.symm (hnone a ha)))
    rw [← hℓ, ← Nat.cast_add_one] at hge; exact absurd (Nat.cast_le.mp hge) (by omega)
  refine ⟨c, ⟨hc, hℓ.symm.trans hbc.symm⟩, fun c' ⟨hc', hbc'⟩ ↦ ?_⟩
  have hbc'_eq : G.edist b c' = ℓ := hbc'.symm.trans hℓ.symm
  obtain ⟨_, hcc', hn⟩ := dist_eq_add_of_edist_eq_add (hbc'_eq ▸ ENat.natCast_lt_top ℓ)
    (edist_eq_add_of_pathSet_inter_eq_singleton hG hA hc (hbc ▸ ENat.natCast_lt_top ℓ)
      (pathSet_inter_eq_singleton_of_edist_eq_edistToSet hG hc (hℓ.symm.trans hbc.symm) hb) c' hc')
  rw [dist_eq_of_edist_eq_coe hbc'_eq, dist_eq_of_edist_eq_coe hbc] at hn
  exact (edist_eq_zero_iff.mp ((edist_eq_coe_dist hcc').trans (by exact_mod_cast (by omega)))).symm
/-- Bridge between path-intersection conditions and `G.avoidBranchSphere c ℓ A` when `c ∈ A`. -/
theorem edist_and_pathSet_inter_iff_mem_avoidBranchSphere {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {A : Set V} {b c : V} (hc : c ∈ A) (ℓ : ℕ) :
    (G.edist b c = ℓ ∧ pathSet G b c ∩ A = {c}) ↔ b ∈ G.avoidBranchSphere c ℓ A := by
  rw [mem_avoidBranchSphere_iff_of_isAcyclic hG]; refine ⟨fun ⟨hed, hinter⟩ ↦ ?_, ?_⟩
  · have hcb : G.edist c b = ℓ := by rwa [SimpleGraph.edist_comm]
    obtain ⟨p, hp, _⟩ := existsUnique_isPath_of_edist_lt_top hG (hcb ▸ ENat.natCast_lt_top ℓ)
    refine ⟨p, hp, (length_eq_dist_of_isPath hG hp).trans (dist_eq_of_edist_eq_coe hcb),
      fun v hv hvA ↦ Set.mem_singleton_iff.mp (hinter.subset ⟨?_, hvA⟩)⟩
    rw [pathSet_comm, pathSet_eq_support_of_isPath hG hp]; exact hv
  · rintro ⟨p, hp, hplen, hpA⟩
    have hcb : G.edist c b = ℓ := by rw [edist_eq_length_of_isPath hG hp, hplen]
    refine ⟨by rwa [SimpleGraph.edist_comm], ?_⟩
    rw [pathSet_comm, pathSet_eq_support_of_isPath hG hp]
    ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨hv, hvA⟩ ↦ hpA v hv hvA, fun hvc ↦ by subst hvc; exact ⟨p.start_mem_support, hc⟩⟩
/-- If `c ∈ A` satisfies `G.edist b c = ℓ` and `pathSet G b c ∩ A = {c}` on a convex set `A`,
then `G.edistToSet b A = ℓ`. -/
theorem edistToSet_eq_of_pathSet_inter_eq_singleton {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {A : Set V} (hA : convClosure G A = A) {b c : V} {ℓ : ℕ}
    (hc : c ∈ A) (hed : G.edist b c = ℓ) (hinter : pathSet G b c ∩ A = {c}) :
    G.edistToSet b A = ℓ := by
  have hadd := edist_eq_add_of_pathSet_inter_eq_singleton hG hA hc (hed ▸ ENat.natCast_lt_top ℓ)
    hinter
  exact le_antisymm (hed ▸ G.edistToSet_le_of_mem hc)
    (G.le_edistToSet_iff.mpr fun a ha ↦ by rw [hadd a ha, hed]; exact le_self_add)

/-! ### Two-Parameter Distance Conjunctions and Counterexamples -/

/-- In an infinite-degree acyclic graph, every finite-set-avoiding branch sphere is nonempty. -/
theorem nonempty_avoidBranchSphere_of_infinite_neighborSet {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) (hinf : ∀ x : V, (G.neighborSet x).Infinite)
    {S : Set V} (hS : S.Finite) (c : V) : ∀ ℓ : ℕ, (G.avoidBranchSphere c ℓ S).Nonempty
  | 0 => ⟨c, by rw [avoidBranchSphere_zero]; rfl⟩
  | ℓ + 1 => by
    obtain ⟨b, hb⟩ := nonempty_avoidBranchSphere_of_infinite_neighborSet hG hinf hS c ℓ
    obtain ⟨p, hp, hlen, hpS⟩ := (mem_avoidBranchSphere_iff_of_isAcyclic hG).mp hb
    obtain ⟨b', hb'_mem, hb'_not⟩ := ((hinf b).sdiff (hS.union p.support.finite_toSet)).nonempty
    have hb'_adj : G.Adj b b' := hb'_mem
    refine ⟨b', (mem_avoidBranchSphere_iff_of_isAcyclic hG).mpr
      ⟨p.concat hb'_adj, hp.concat (fun h ↦ hb'_not (Or.inr h)) hb'_adj,
        by rw [Walk.length_concat, hlen], fun v hv hvS ↦ ?_⟩⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    exact hv.elim (fun hvp ↦ hpS v hvp hvS) (fun hvb' ↦ absurd (hvb' ▸ hvS) (hb'_not ∘ Or.inl))
/-- Distances `k₁, k₂` from `b` to `a₁, a₂` (`G.edist a₁ a₂ = d`) in an acyclic graph satisfy the
triangle bounds, `Even (k₁ + k₂ - d)`, and `edistToSet = (k₁ + k₂ - d) / 2`. -/
theorem edistToSet_pathSet_eq_of_edist_pair {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a₁ a₂ b : V} {d k₁ k₂ : ℕ} (hd : G.edist a₁ a₂ = d)
    (hk₁ : G.edist b a₁ = k₁) (hk₂ : G.edist b a₂ = k₂) :
    d ≤ k₁ + k₂ ∧ k₁ ≤ k₂ + d ∧ k₂ ≤ k₁ + d ∧ Even (k₁ + k₂ - d) ∧
      G.edistToSet b (pathSet G a₁ a₂) = ((k₁ + k₂ - d) / 2 : ℕ) := by
  have hd_lt : G.edist a₁ a₂ < ⊤ := hd ▸ ENat.natCast_lt_top d
  have hbP : G.edistToSet b (pathSet G a₁ a₂) < ⊤ := lt_of_le_of_lt
    (G.edistToSet_le_of_mem (left_mem_pathSet_of_edist_lt_top hd_lt)) (hk₁ ▸ ENat.natCast_lt_top k₁)
  obtain ⟨c, ⟨hc, hmin⟩, _⟩ := existsUnique_edist_eq_edistToSet_of_convClosure_eq hG
    (convClosure_pathSet hG a₁ a₂) hbP; have hbc : G.edist b c < ⊤ := hmin ▸ hbP
  have hadd := edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_pathSet hG a₁ a₂) hc hbc
    (pathSet_inter_eq_singleton_of_edist_eq_edistToSet hG hc hmin hbP)
  have hn₁ := (dist_eq_add_of_edist_eq_add (hk₁ ▸ ENat.natCast_lt_top k₁)
    (hadd a₁ (left_mem_pathSet_of_edist_lt_top hd_lt))).2.2
  have hn₂ := (dist_eq_add_of_edist_eq_add (hk₂ ▸ ENat.natCast_lt_top k₂)
    (hadd a₂ (right_mem_pathSet_of_edist_lt_top hd_lt))).2.2
  have hn₃ := (dist_eq_add_of_edist_eq_add hd_lt (pathSet_split_of_mem hG hc).1.symm).2.2
  rw [dist_eq_of_edist_eq_coe hk₁, @SimpleGraph.dist_comm _ G c a₁] at hn₁
  rw [dist_eq_of_edist_eq_coe hk₂] at hn₂; rw [dist_eq_of_edist_eq_coe hd] at hn₃
  refine ⟨by omega, by omega, by omega, ⟨G.dist b c, by omega⟩, ?_⟩
  rw [hmin, edist_eq_coe_dist hbc]; exact congrArg Nat.cast (by omega)
/-- When `G.edist a b < ⊤` in an acyclic graph, `c ∈ pathSet G a b` iff `edist` is additive. -/
theorem mem_pathSet_iff_edist_add_eq {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b c : V} (hab : G.edist a b < ⊤) :
    c ∈ pathSet G a b ↔ G.edist a c + G.edist c b = G.edist a b := by
  refine ⟨fun hc ↦ (pathSet_split_of_mem hG hc).1, fun hsum ↦ ?_⟩
  obtain ⟨hac, hcb, hn⟩ := dist_eq_add_of_edist_eq_add hab hsum.symm
  have hto := (edistToSet_pathSet_eq_of_edist_pair hG (edist_eq_coe_dist hab)
    (by rw [SimpleGraph.edist_comm]; exact edist_eq_coe_dist hac) (edist_eq_coe_dist hcb)).2.2.2.2
  rw [show (G.dist a c + G.dist c b - G.dist a b) / 2 = 0 by omega] at hto
  obtain ⟨c₀, ⟨hc₀, hc₀_min⟩, _⟩ := existsUnique_edist_eq_edistToSet_of_convClosure_eq hG
    (convClosure_pathSet hG a b) (hto ▸ ENat.natCast_lt_top 0)
  rw [edist_eq_zero_iff.mp (hc₀_min.symm.trans hto)]; exact hc₀
private lemma eq_of_iff_pathSet_inter {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {A : Set V} (hA : convClosure G A = A) {c c' : V} {ℓ : ℕ} (hc : c ∈ A) (hc' : c' ∈ A)
    (hiff : ∀ b : V, (G.edist b c = ℓ ∧ pathSet G b c ∩ A = {c}) ↔
      (G.edist b c' = ℓ ∧ pathSet G b c' ∩ A = {c'}))
    (hne : (G.avoidBranchSphere c ℓ A).Nonempty) : c' = c := by
  obtain ⟨b, hb⟩ := hne
  have hb₁ := (edist_and_pathSet_inter_iff_mem_avoidBranchSphere hG hc ℓ).mpr hb
  have hb₂ := (hiff b).mp hb₁
  have hto := edistToSet_eq_of_pathSet_inter_eq_singleton hG hA hc hb₁.1 hb₁.2
  exact (existsUnique_edist_eq_edistToSet_of_convClosure_eq hG hA
    (hto ▸ ENat.natCast_lt_top ℓ)).unique ⟨hc', hto.trans hb₂.1.symm⟩ ⟨hc, hto.trans hb₁.1.symm⟩
/-- Characterization of a two-parameter distance conjunction in an acyclic graph under the
triangle inequalities and even-excess condition. -/
theorem exists_center_in_pathSet_of_bounds {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a₁ a₂ : V} {d k₁ k₂ : ℕ} (hd : G.edist a₁ a₂ = d)
    (h₁ : k₁ ≤ k₂ + d) (h₂ : k₂ ≤ k₁ + d) (hd_le : d ≤ k₁ + k₂) (heven : Even (k₁ + k₂ - d)) :
    let ℓ := (k₁ + k₂ - d) / 2
    ∃! c : V, c ∈ pathSet G a₁ a₂ ∧ G.edist a₁ c = (k₁ - ℓ : ℕ) ∧ G.edist c a₂ = (k₂ - ℓ : ℕ) ∧
      ∀ b : V, (G.edist b a₁ = k₁ ∧ G.edist b a₂ = k₂) ↔
        (G.edist b c = ℓ ∧ pathSet G b c ∩ pathSet G a₁ a₂ = {c}) := by
  intro ℓ; obtain ⟨m, hm⟩ := heven; have h2ℓ : 2 * ℓ = k₁ + k₂ - d := by dsimp only [ℓ]; omega
  obtain ⟨⟨c, ⟨hc_mem, hac₁⟩, hc_uniq⟩, hc_dist₂⟩ :=
    existsUnique_mem_pathSet_edist hG hd (by omega : k₁ - ℓ ≤ d)
  have hca₂ : G.edist c a₂ = (k₂ - ℓ : ℕ) :=
    (hc_dist₂ c hc_mem hac₁).trans (congrArg Nat.cast (by omega))
  have hd_lt : G.edist a₁ a₂ < ⊤ := hd ▸ ENat.natCast_lt_top d
  have hiff : ∀ b : V, (G.edist b a₁ = k₁ ∧ G.edist b a₂ = k₂) ↔
      (G.edist b c = ℓ ∧ pathSet G b c ∩ pathSet G a₁ a₂ = {c}) := fun b ↦ by
    refine ⟨fun ⟨hb₁, hb₂⟩ ↦ ?_, fun ⟨hbc, hinter⟩ ↦ ?_⟩
    · have hto := (edistToSet_pathSet_eq_of_edist_pair hG hd hb₁ hb₂).2.2.2.2
      have hlt : G.edistToSet b (pathSet G a₁ a₂) < ⊤ := hto ▸ ENat.natCast_lt_top ℓ
      obtain ⟨c', ⟨hc'_mem, hc'_min⟩, _⟩ :=
        existsUnique_edist_eq_edistToSet_of_convClosure_eq hG (convClosure_pathSet hG a₁ a₂) hlt
      have hbc' : G.edist b c' = ℓ := hc'_min.symm.trans hto
      have hinter' := pathSet_inter_eq_singleton_of_edist_eq_edistToSet hG hc'_mem hc'_min hlt
      obtain ⟨_, hca₁', hn₁⟩ := dist_eq_add_of_edist_eq_add (hb₁ ▸ ENat.natCast_lt_top k₁)
        (edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_pathSet hG a₁ a₂) hc'_mem
          (hbc' ▸ ENat.natCast_lt_top ℓ) hinter' a₁ (left_mem_pathSet_of_edist_lt_top hd_lt))
      rw [dist_eq_of_edist_eq_coe hb₁, dist_eq_of_edist_eq_coe hbc',
        @SimpleGraph.dist_comm _ G c' a₁] at hn₁
      have heq : c' = c := hc_uniq c' ⟨hc'_mem, (edist_eq_coe_dist
        (by rwa [SimpleGraph.edist_comm])).trans (congrArg Nat.cast (by omega))⟩
      exact heq ▸ ⟨hbc', hinter'⟩
    · have hadd := edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_pathSet hG a₁ a₂)
        hc_mem (hbc ▸ ENat.natCast_lt_top ℓ) hinter
      have hb₁ := hadd a₁ (left_mem_pathSet_of_edist_lt_top hd_lt)
      have hb₂ := hadd a₂ (right_mem_pathSet_of_edist_lt_top hd_lt)
      rw [hbc, @SimpleGraph.edist_comm _ G c a₁, hac₁, ← Nat.cast_add] at hb₁
      rw [hbc, hca₂, ← Nat.cast_add] at hb₂
      exact ⟨hb₁.trans (congrArg Nat.cast (by omega)), hb₂.trans (congrArg Nat.cast (by omega))⟩
  exact ⟨c, ⟨hc_mem, hac₁, hca₂, hiff⟩, fun c' ⟨hc'₁, hc'₂, _, _⟩ ↦ hc_uniq c' ⟨hc'₁, hc'₂⟩⟩
/-- Uniqueness of `c ∈ pathSet G a₁ a₂` for the two-parameter distance equivalence whenever
`ℓ = 0`, a realization exists, or `G` models `T_infty`. -/
theorem existsUnique_center_in_pathSet_of_bounds {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {a₁ a₂ : V} {d k₁ k₂ : ℕ} (hd : G.edist a₁ a₂ = d)
    (h₁ : k₁ ≤ k₂ + d) (h₂ : k₂ ≤ k₁ + d) (hd_le : d ≤ k₁ + k₂) (heven : Even (k₁ + k₂ - d))
    (hnonvac : (k₁ + k₂ - d) / 2 = 0 ∨ (∃ b : V, G.edist b a₁ = k₁ ∧ G.edist b a₂ = k₂) ∨
      @Theory.Model _ V G.structure T_infty) :
    let ℓ := (k₁ + k₂ - d) / 2
    ∃! c : V, c ∈ pathSet G a₁ a₂ ∧ ∀ b : V, (G.edist b a₁ = k₁ ∧ G.edist b a₂ = k₂) ↔
      (G.edist b c = ℓ ∧ pathSet G b c ∩ pathSet G a₁ a₂ = {c}) := by
  intro ℓ; obtain ⟨c, ⟨hc_mem, _, _, hiff⟩, _⟩ :=
    exists_center_in_pathSet_of_bounds hG hd h₁ h₂ hd_le heven
  refine ⟨c, ⟨hc_mem, hiff⟩, fun c' ⟨hc'_mem, hiff'⟩ ↦ eq_of_iff_pathSet_inter hG
    (convClosure_pathSet hG a₁ a₂) hc_mem hc'_mem (fun b ↦ (hiff b).symm.trans (hiff' b)) ?_⟩
  rcases hnonvac with h0 | ⟨b, hb⟩ | hT
  · exact ⟨c, by rw [h0, avoidBranchSphere_zero]; rfl⟩
  · exact ⟨b, (edist_and_pathSet_inter_iff_mem_avoidBranchSphere hG hc_mem ℓ).mp ((hiff b).mp hb)⟩
  · exact nonempty_avoidBranchSphere_of_infinite_neighborSet hG
      ((model_T_infty_iff G).mp hT).2 (finite_pathSet hG a₁ a₂) c ℓ
private lemma not_exists_center_of_adj_three {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a₁ a₂ : V} (hadj : G.Adj a₁ a₂)
    (hext : ∀ c : V, (c = a₁ ∨ c = a₂) → ∃ b : V, G.Adj b c ∧ b ≠ a₁ ∧ b ≠ a₂) :
    G.edist a₁ a₂ = 1 ∧ ¬ ∃ c ∈ pathSet G a₁ a₂, ∀ b : V,
      (G.edist b a₁ = 0 ∧ G.edist b a₂ = 3) ↔
        (G.edist b c = 1 ∧ pathSet G b c ∩ pathSet G a₁ a₂ = {c}) := by
  have hp_set : pathSet G a₁ a₂ = {a₁, a₂} := by
    rw [pathSet_eq_support_of_isPath hG hadj.isPath_toWalk]; ext v; simp
  refine ⟨edist_eq_one_iff_adj.mpr hadj, fun ⟨c, hc_mem, hiff⟩ ↦ ?_⟩
  have hc_or : c = a₁ ∨ c = a₂ := by simpa [hp_set] using hc_mem
  obtain ⟨b, hbc, hba₁, hba₂⟩ := hext c hc_or
  have hpb : pathSet G b c = {b, c} := by
    rw [pathSet_eq_support_of_isPath hG hbc.isPath_toWalk]; ext v; simp
  have hinter : pathSet G b c ∩ pathSet G a₁ a₂ = {c} := by
    rw [hpb, hp_set]; ext v
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hvb ↦ False.elim (h2.elim (hvb ▸ hba₁) (hvb ▸ hba₂))) id,
      fun hvc ↦ ⟨Or.inr hvc, hvc ▸ hc_or⟩⟩
  exact hba₁ (edist_eq_zero_iff.mp ((hiff b).mpr ⟨edist_eq_one_iff_adj.mpr hbc, hinter⟩).1)
/-- Counterexample on `pathGraph 4` and `GammaInftyGraph` (`d = 1, k₁ = 0, k₂ = 3, ℓ = 1`):
`k₁ ≤ k₂ + d` and `2 * ℓ + d = k₁ + k₂` hold while `k₂ ≤ k₁ + d` fails, and no `c ∈ pathSet G a₁ a₂`
satisfies the two-parameter equivalence. -/
theorem counterexample_lemma_2_6_missing_upper_bound :
    ((pathGraph 4).IsAcyclic ∧ (pathGraph 4).edist (1 : Fin 4) 2 = 1 ∧
      ¬ ∃ c ∈ pathSet (pathGraph 4) 1 2, ∀ b : Fin 4,
        ((pathGraph 4).edist b 1 = 0 ∧ (pathGraph 4).edist b 2 = 3) ↔
          ((pathGraph 4).edist b c = 1 ∧
            pathSet (pathGraph 4) b c ∩ pathSet (pathGraph 4) 1 2 = {c})) ∧
    (@Theory.Model _ (List ℕ) GammaInftyGraph.structure T_infty ∧
      GammaInftyGraph.edist ([] : List ℕ) [0] = 1 ∧
      ¬ ∃ c ∈ pathSet GammaInftyGraph [] [0], ∀ b : List ℕ,
        (GammaInftyGraph.edist b [] = 0 ∧ GammaInftyGraph.edist b [0] = 3) ↔
          (GammaInftyGraph.edist b c = 1 ∧
            pathSet GammaInftyGraph b c ∩ pathSet GammaInftyGraph [] [0] = {c})) := by
  have hA := not_exists_center_of_adj_three (isAcyclic_pathGraph 4)
    (a₁ := (1 : Fin 4)) (a₂ := (2 : Fin 4)) (pathGraph_adj.mpr (Or.inl rfl))
    (by rintro c (rfl | rfl); exacts [⟨0, pathGraph_adj.mpr (Or.inl rfl), by decide, by decide⟩,
      ⟨3, pathGraph_adj.mpr (Or.inr rfl), by decide, by decide⟩])
  have hB := not_exists_center_of_adj_three gammaInftyGraph_isAcyclic
    (a₁ := ([] : List ℕ)) (a₂ := ([0] : List ℕ)) (Or.inl ⟨0, rfl⟩)
    (by rintro c (rfl | rfl); exacts [⟨[1], Or.inr ⟨1, rfl⟩, by simp, by simp⟩,
      ⟨[0, 0], Or.inr ⟨0, rfl⟩, by simp, by simp⟩])
  exact ⟨⟨isAcyclic_pathGraph 4, hA.1, hA.2⟩, ⟨gammaInftyGraph_models_T_infty, hB.1, hB.2⟩⟩
/-- Counterexample on `pathGraph 2` (`a₁ = 0, a₂ = 1, d = 1, k₁ = 1, k₂ = 2, ℓ = 1`): all bounds
hold, yet both distinct vertices `0` and `1` satisfy the two-parameter equivalence vacuously. -/
theorem counterexample_lemma_2_6_vacuous_uniqueness :
    (pathGraph 2).IsAcyclic ∧ (pathGraph 2).edist (0 : Fin 2) 1 = 1 ∧
      (0 : Fin 2) ∈ pathSet (pathGraph 2) 0 1 ∧ (1 : Fin 2) ∈ pathSet (pathGraph 2) 0 1 ∧
      (0 : Fin 2) ≠ 1 ∧ ∀ c : Fin 2, ∀ b : Fin 2,
        ((pathGraph 2).edist b 0 = 1 ∧ (pathGraph 2).edist b 1 = 2) ↔
          ((pathGraph 2).edist b c = 1 ∧
            pathSet (pathGraph 2) b c ∩ pathSet (pathGraph 2) 0 1 = {c}) := by
  have hed : (pathGraph 2).edist (0 : Fin 2) 1 = 1 :=
    edist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (Or.inl rfl))
  have hlt : (pathGraph 2).edist (0 : Fin 2) 1 < ⊤ := hed ▸ ENat.one_lt_top
  refine ⟨isAcyclic_pathGraph 2, hed, left_mem_pathSet_of_edist_lt_top hlt,
    right_mem_pathSet_of_edist_lt_top hlt, by decide,
    fun c b ↦ ⟨fun ⟨h0, h1⟩ ↦ by fin_cases b <;> simp_all, fun ⟨hbc, hi⟩ ↦ ?_⟩⟩
  have hb_ne : b ≠ c := fun h ↦ by subst h; simp at hbc
  have hb_p01 : b ∈ pathSet (pathGraph 2) 0 1 := by
    fin_cases b; · exact left_mem_pathSet_of_edist_lt_top hlt
    exact right_mem_pathSet_of_edist_lt_top hlt
  exact absurd (Set.mem_singleton_iff.mp
    (hi.subset ⟨left_mem_pathSet_of_edist_lt_top (hbc ▸ ENat.one_lt_top), hb_p01⟩)) hb_ne

/-! ### Multi-Parameter Distance Conjunctions and High-Degree Index Selection -/

private lemma edist_two_and_convClosure_of_adj_adj {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {u m v : V} (hum : G.Adj u m) (hmv : G.Adj m v) (huv : u ≠ v) :
    let a : Fin 2 → V := ![u, v]; let d : Fin 2 → Fin 2 → ℕ := fun i j ↦ if i = j then 0 else 2
    (∀ i j : Fin 2, G.edist (a i) (a j) = d i j) ∧ (convClosure G (Set.range a)).ncard = 3 ∧
      ∀ c ∈ convClosure G (Set.range a), ∀ b : V, (∀ i : Fin 2, G.edist b (a i) = 0) ↔
        (G.edist b c < ⊤ ∧ (G.dist b c : ℤ) = -1 ∧
          pathSet G b c ∩ convClosure G (Set.range a) = {c}) := by
  intro a d; let p : G.Walk u v := Walk.cons hum (Walk.cons hmv .nil)
  have hp : p.IsPath := by rw [Walk.isPath_def]; simp [p, hum.ne, hmv.ne, huv]
  have hp_ed : G.edist u v = 2 := by rw [edist_eq_length_of_isPath hG hp]; rfl
  have hp_set : pathSet G u v = {u, m, v} := by
    rw [pathSet_eq_support_of_isPath hG hp]; ext x; simp [p]
  have hconv : convClosure G (Set.range a) = {u, m, v} := Subset.antisymm
    (hp_set ▸ convClosure_pathSet hG u v ▸ convClosure_mono fun x ⟨i, hi⟩ ↦ by
      rw [hp_set]; fin_cases i <;> simp [← hi, a])
    (hp_set ▸ fun x hx ↦ mem_convClosure_iff.mpr ⟨u, ⟨0, rfl⟩, v, ⟨1, rfl⟩, hx⟩)
  have hcard : ({u, m, v} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hum.ne, huv]) (by simp),
      Set.ncard_insert_of_notMem (by simp [hmv.ne]) (Set.finite_singleton v), Set.ncard_singleton]
  exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [a, d, hp_ed, SimpleGraph.edist_comm],
    hconv ▸ hcard, fun _ _ _ ↦ ⟨fun hb ↦ absurd
      ((edist_eq_zero_iff.mp (hb 0)).symm.trans (edist_eq_zero_iff.mp (hb 1))) huv,
      fun ⟨_, hneg, _⟩ ↦ by omega⟩⟩
/-- Counterexample on `GammaInftyGraph` and `pathGraph 3` (`n = 2`, `d 0 1 = 2`, `k = ![0, 0]`):
`ℓ = -1 ∈ ℤ` satisfies parity and conditions (i) and (ii), yet all `3` vertices in `convClosure`
satisfy the equivalence vacuously when `d 0 1 ≤ k 0 + k 1` is omitted. -/
theorem counterexample_prop_2_7_negative_ell :
    let d : Fin 2 → Fin 2 → ℕ := fun i j ↦ if i = j then 0 else 2
    let k : Fin 2 → ℕ := ![0, 0]
    Even ((k 0 : ℤ) + (k 1 : ℤ) - (d 0 1 : ℤ)) ∧
      ((k 0 : ℤ) + (k 1 : ℤ) - (d 0 1 : ℤ)) / 2 = -1 ∧
      (∀ i j : Fin 2, i < j → k i ≤ k j + d i j) ∧
      (∀ i : Fin 2, (d 0 i + k 1 < k 0 + d 1 i ∧ k i + d 0 1 = k 0 + d 1 i) ∨
        (k 0 + d 1 i ≤ d 0 i + k 1 ∧ k i + d 0 1 = k 1 + d 0 i)) ∧
      (let a : Fin 2 → List ℕ := ![([] : List ℕ), [0, 0] ]
       (∀ i j, GammaInftyGraph.edist (a i) (a j) = d i j) ∧
         (convClosure GammaInftyGraph (Set.range a)).ncard = 3 ∧
         ∀ c ∈ convClosure GammaInftyGraph (Set.range a), ∀ b : List ℕ,
           (∀ i, GammaInftyGraph.edist b (a i) = k i) ↔
             (GammaInftyGraph.edist b c < ⊤ ∧ (GammaInftyGraph.dist b c : ℤ) = -1 ∧
               pathSet GammaInftyGraph b c ∩ convClosure GammaInftyGraph (Set.range a) = {c})) ∧
      (let a : Fin 2 → Fin 3 := ![0, 2]
       (∀ i j, (pathGraph 3).edist (a i) (a j) = d i j) ∧
         (convClosure (pathGraph 3) (Set.range a)).ncard = 3 ∧
         ∀ c ∈ convClosure (pathGraph 3) (Set.range a), ∀ b : Fin 3,
           (∀ i, (pathGraph 3).edist b (a i) = k i) ↔
             ((pathGraph 3).edist b c < ⊤ ∧ ((pathGraph 3).dist b c : ℤ) = -1 ∧
               pathSet (pathGraph 3) b c ∩ convClosure (pathGraph 3) (Set.range a) = {c})) := by
  intro d k; have h₁ := edist_two_and_convClosure_of_adj_adj gammaInftyGraph_isAcyclic
    (u := ([] : List ℕ)) (m := [0]) (v := [0, 0]) (Or.inl ⟨0, rfl⟩) (Or.inl ⟨0, rfl⟩) (by simp)
  have h₂ := edist_two_and_convClosure_of_adj_adj (isAcyclic_pathGraph 3) (u := (0 : Fin 3))
    (m := 1) (v := 2) (pathGraph_adj.mpr (Or.inl rfl)) (pathGraph_adj.mpr (Or.inl rfl)) (by decide)
  exact ⟨⟨-1, by decide⟩, by decide, by decide, by decide,
    ⟨h₁.1, h₁.2.1, fun c hc b ↦
      (forall_congr' fun i ↦ by fin_cases i <;> rfl).trans (h₁.2.2 c hc b)⟩,
    ⟨h₂.1, h₂.2.1, fun c hc b ↦
      (forall_congr' fun i ↦ by fin_cases i <;> rfl).trans (h₂.2.2 c hc b)⟩⟩
/-- Condition (ii) at index `0` automatically yields `k ⟨1, _⟩ ≤ k ⟨0, _⟩ + d ⟨0, _⟩ ⟨1, _⟩`. -/
theorem prop_2_7_symm_triangle_of_cond_ii {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ}
    {d : Fin n → Fin n → ℕ} (hd0 : d ⟨0, by omega⟩ ⟨0, by omega⟩ = 0)
    (hdsym : d ⟨1, by omega⟩ ⟨0, by omega⟩ = d ⟨0, by omega⟩ ⟨1, by omega⟩)
    (hii0 : (d ⟨0, by omega⟩ ⟨0, by omega⟩ + k ⟨1, by omega⟩ <
          k ⟨0, by omega⟩ + d ⟨1, by omega⟩ ⟨0, by omega⟩ ∧
        k ⟨0, by omega⟩ + d ⟨0, by omega⟩ ⟨1, by omega⟩ =
          k ⟨0, by omega⟩ + d ⟨1, by omega⟩ ⟨0, by omega⟩) ∨
      (k ⟨0, by omega⟩ + d ⟨1, by omega⟩ ⟨0, by omega⟩ ≤
          d ⟨0, by omega⟩ ⟨0, by omega⟩ + k ⟨1, by omega⟩ ∧
        k ⟨0, by omega⟩ + d ⟨0, by omega⟩ ⟨1, by omega⟩ =
          k ⟨1, by omega⟩ + d ⟨0, by omega⟩ ⟨0, by omega⟩)) :
    k ⟨1, by omega⟩ ≤ k ⟨0, by omega⟩ + d ⟨0, by omega⟩ ⟨1, by omega⟩ := by omega
private lemma dist_to_center_on_pathSet {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a₁ a₂ c y : V} {d₁₂ r₁ r₂ d₁ d₂ : ℕ} (hd₁₂ : G.edist a₁ a₂ = d₁₂)
    (hc : c ∈ pathSet G a₁ a₂) (hr₁ : G.edist a₁ c = r₁) (hr₂ : G.edist c a₂ = r₂)
    (hd₁ : G.edist y a₁ = d₁) (hd₂ : G.edist y a₂ = d₂) :
    (d₁ + r₂ < r₁ + d₂ ∧ G.dist c y + d₁₂ = r₁ + d₂) ∨
      (r₁ + d₂ ≤ d₁ + r₂ ∧ G.dist c y + d₁₂ = r₂ + d₁) := by
  obtain ⟨hd_le, _, _, ⟨m₀, hm₀⟩, hto⟩ := edistToSet_pathSet_eq_of_edist_pair hG hd₁₂ hd₁ hd₂
  set m := (d₁ + d₂ - d₁₂) / 2 with hm_def; have hlt := hto ▸ ENat.natCast_lt_top m
  obtain ⟨e, ⟨he, he_min⟩, _⟩ := existsUnique_edist_eq_edistToSet_of_convClosure_eq hG
    (convClosure_pathSet hG a₁ a₂) hlt; have hye : G.edist y e = m := he_min.symm.trans hto
  have hadd := edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_pathSet hG a₁ a₂) he
    (hye ▸ ENat.natCast_lt_top m)
    (pathSet_inter_eq_singleton_of_edist_eq_edistToSet hG he he_min hlt)
  have hsc := pathSet_split_of_mem hG hc; have h2m : 2 * m = d₁ + d₂ - d₁₂ := by omega
  have hd₁₂_lt : G.edist a₁ a₂ < ⊤ := hd₁₂ ▸ ENat.natCast_lt_top d₁₂
  have hs_e := dist_eq_add_of_edist_eq_add hd₁₂_lt (pathSet_split_of_mem hG he).1.symm
  have hec : G.edist e c < ⊤ := lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr
    ⟨by rw [SimpleGraph.edist_comm]; exact hs_e.1, hr₁ ▸ ENat.natCast_lt_top r₁⟩)
  have hn_d₁ := (dist_eq_add_of_edist_eq_add (hd₁ ▸ ENat.natCast_lt_top d₁)
    (hadd a₁ (left_mem_pathSet_of_edist_lt_top hd₁₂_lt))).2.2
  have hn_d₂ := (dist_eq_add_of_edist_eq_add (hd₂ ▸ ENat.natCast_lt_top d₂)
    (hadd a₂ (right_mem_pathSet_of_edist_lt_top hd₁₂_lt))).2.2
  have hn_yc := (dist_eq_add_of_edist_eq_add
    ((hadd c hc) ▸ ENat.add_lt_top.mpr ⟨hye ▸ ENat.natCast_lt_top m, hec⟩) (hadd c hc)).2.2
  have hn_c := (dist_eq_add_of_edist_eq_add hd₁₂_lt hsc.1.symm).2.2
  rw [dist_eq_of_edist_eq_coe hye] at hn_d₁ hn_d₂ hn_yc
  rw [dist_eq_of_edist_eq_coe hd₁, @SimpleGraph.dist_comm _ G e a₁] at hn_d₁
  rw [dist_eq_of_edist_eq_coe hd₂] at hn_d₂; rw [@SimpleGraph.dist_comm _ G y c] at hn_yc
  rw [dist_eq_of_edist_eq_coe hd₁₂, dist_eq_of_edist_eq_coe hr₁,
    dist_eq_of_edist_eq_coe hr₂] at hn_c
  by_cases he_right : e ∈ pathSet G c a₂
  · have hs_r := (dist_eq_add_of_edist_eq_add (hr₂ ▸ ENat.natCast_lt_top r₂)
      (pathSet_split_of_mem hG he_right).1.symm).2.2
    rw [dist_eq_of_edist_eq_coe hr₂, @SimpleGraph.dist_comm _ G c e] at hs_r
    exact Or.inr ⟨by omega, by omega⟩
  · have he_left : e ∈ pathSet G a₁ c := (hsc.2.1 ▸ he).resolve_right he_right
    have he_ne : G.dist e c ≠ 0 := fun h0 ↦ he_right <| by
      rw [edist_eq_zero_iff.mp ((edist_eq_coe_dist hec).trans (by rw [h0]; rfl))]
      exact left_mem_pathSet_of_edist_lt_top (hr₂ ▸ ENat.natCast_lt_top r₂)
    have hs_l := (dist_eq_add_of_edist_eq_add (hr₁ ▸ ENat.natCast_lt_top r₁)
      (pathSet_split_of_mem hG he_left).1.symm).2.2
    rw [dist_eq_of_edist_eq_coe hr₁] at hs_l; exact Or.inl ⟨by omega, by omega⟩
private lemma inter_convClosure_of_min_pair {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {n : ℕ} (hn : 2 ≤ n) {a : Fin n → V} {k : Fin n → ℕ} {d : Fin n → Fin n → ℕ}
    (hd : ∀ i j : Fin n, G.edist (a i) (a j) = d i j)
    (hmin : ∀ i j : Fin n, i < j →
      (k ⟨0, by omega⟩ + k ⟨1, by omega⟩ - d ⟨0, by omega⟩ ⟨1, by omega⟩) / 2 ≤
        (k i + k j - d i j) / 2)
    {b c : V} (hb : ∀ i : Fin n, G.edist b (a i) = k i) (hc_conv : c ∈ convClosure G (Set.range a))
    (hbc : G.edist b c =
      ((k ⟨0, by omega⟩ + k ⟨1, by omega⟩ - d ⟨0, by omega⟩ ⟨1, by omega⟩) / 2 : ℕ)) :
    pathSet G b c ∩ convClosure G (Set.range a) = {c} := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  set ℓ := (k i₀ + k i₁ - d i₀ i₁) / 2; have hlt_d (u v) : G.edist (a u) (a v) < ⊤ :=
    (hd u v) ▸ ENat.natCast_lt_top _
  have hto_le : G.edistToSet b (convClosure G (Set.range a)) ≤ ℓ :=
    hbc ▸ G.edistToSet_le_of_mem hc_conv
  have hpair (u w : Fin n) (huw : u < w) : (ℓ : ℕ∞) ≤ G.edistToSet b (pathSet G (a u) (a w)) :=
    (Nat.cast_le.mpr (hmin u w huw)).trans_eq
      (edistToSet_pathSet_eq_of_edist_pair hG (hd u w) (hb u) (hb w)).2.2.2.2.symm
  have hge : (ℓ : ℕ∞) ≤ G.edistToSet b (convClosure G (Set.range a)) :=
    G.le_edistToSet_iff.mpr fun v hv ↦ by
      obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hv_xy⟩ := mem_convClosure_iff.mp hv
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact (hpair x y hlt).trans (G.edistToSet_le_of_mem hv_xy)
      · rw [pathSet_self hG, Set.mem_singleton_iff] at hv_xy; subst hv_xy
        by_cases hx0 : x = i₀
        · subst hx0; exact (hpair i₀ i₁ (Fin.mk_lt_mk.mpr (by omega))).trans
            (G.edistToSet_le_of_mem (left_mem_pathSet_of_edist_lt_top (hlt_d _ _)))
        · exact (hpair i₀ x (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h0 ↦ hx0 (Fin.ext h0)))).trans
            (G.edistToSet_le_of_mem (right_mem_pathSet_of_edist_lt_top (hlt_d _ _)))
      · rw [pathSet_comm] at hv_xy; exact (hpair y x hgt).trans (G.edistToSet_le_of_mem hv_xy)
  exact pathSet_inter_eq_singleton_of_edist_eq_edistToSet hG hc_conv
    ((le_antisymm hto_le hge).trans hbc.symm) (lt_of_le_of_lt hto_le (ENat.natCast_lt_top ℓ))
/-- Multi-parameter positive distance conjunction characterization in an acyclic graph under
non-negative integer branch radii minimal at `(0, 1)` and compatibility conditions (i) and (ii). -/
theorem exists_center_in_convClosure_of_conds {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {n : ℕ} (hn : 2 ≤ n) {a : Fin n → V} {k : Fin n → ℕ} {d : Fin n → Fin n → ℕ}
    (hd : ∀ i j : Fin n, G.edist (a i) (a j) = d i j)
    (hnonneg : ∀ i j : Fin n, i < j → d i j ≤ k i + k j ∧ Even (k i + k j - d i j))
    (hmin : ∀ i j : Fin n, i < j →
      (k ⟨0, by omega⟩ + k ⟨1, by omega⟩ - d ⟨0, by omega⟩ ⟨1, by omega⟩) / 2 ≤
        (k i + k j - d i j) / 2)
    (hcond_i : ∀ i j : Fin n, i < j → k i ≤ k j + d i j)
    (hcond_ii : ∀ i : Fin n,
      (d ⟨0, by omega⟩ i + k ⟨1, by omega⟩ < k ⟨0, by omega⟩ + d ⟨1, by omega⟩ i ∧
        k i + d ⟨0, by omega⟩ ⟨1, by omega⟩ = k ⟨0, by omega⟩ + d ⟨1, by omega⟩ i) ∨
      (k ⟨0, by omega⟩ + d ⟨1, by omega⟩ i ≤ d ⟨0, by omega⟩ i + k ⟨1, by omega⟩ ∧
        k i + d ⟨0, by omega⟩ ⟨1, by omega⟩ = k ⟨1, by omega⟩ + d ⟨0, by omega⟩ i)) :
    let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
    let ℓ := (k i₀ + k i₁ - d i₀ i₁) / 2
    ∃! c : V, c ∈ pathSet G (a i₀) (a i₁) ∧ G.edist (a i₀) c = (k i₀ - ℓ : ℕ) ∧
      c ∈ convClosure G (Set.range a) ∧
      (∀ b : V, (∀ i : Fin n, G.edist b (a i) = k i) ↔
        (G.edist b c = ℓ ∧ pathSet G b c ∩ convClosure G (Set.range a) = {c})) ∧
      (∀ b : V, (∀ i : Fin n, G.edist b (a i) = k i) ↔
        b ∈ G.avoidBranchSphere c ℓ (convClosure G (Set.range a))) := by
  intro i₀ i₁ ℓ; have hd00 : d i₀ i₀ = 0 := Nat.cast_injective ((hd i₀ i₀).symm.trans edist_self)
  have hdsym : d i₁ i₀ = d i₀ i₁ :=
    Nat.cast_injective ((hd i₁ i₀).symm.trans (SimpleGraph.edist_comm.trans (hd i₀ i₁)))
  have hk₁₀ := prop_2_7_symm_triangle_of_cond_ii hn hd00 hdsym (hcond_ii i₀)
  have hi₀₁ : i₀ < i₁ := Fin.mk_lt_mk.mpr (by omega); obtain ⟨m₀, hm₀⟩ := (hnonneg i₀ i₁ hi₀₁).2
  obtain ⟨c, ⟨hc_p, hac₀, hca₁, hiff₂⟩, _⟩ := exists_center_in_pathSet_of_bounds hG
    (hd i₀ i₁) (hcond_i i₀ i₁ hi₀₁) hk₁₀ (hnonneg i₀ i₁ hi₀₁).1 (hnonneg i₀ i₁ hi₀₁).2
  have hc_conv : c ∈ convClosure G (Set.range a) :=
    mem_convClosure_iff.mpr ⟨a i₀, ⟨i₀, rfl⟩, a i₁, ⟨i₁, rfl⟩, hc_p⟩
  have h₁_le := hcond_i i₀ i₁ hi₀₁; have hd_le₀₁ := (hnonneg i₀ i₁ hi₀₁).1
  have hiff (b : V) : (∀ i : Fin n, G.edist b (a i) = k i) ↔
      (G.edist b c = ℓ ∧ pathSet G b c ∩ convClosure G (Set.range a) = {c}) := by
    refine ⟨fun hb ↦ ⟨((hiff₂ b).mp ⟨hb i₀, hb i₁⟩).1,
      inter_convClosure_of_min_pair hG hn hd hmin hb hc_conv ((hiff₂ b).mp ⟨hb i₀, hb i₁⟩).1⟩,
      fun ⟨hbc, hinter⟩ i ↦ ?_⟩
    have hadd := edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_idem hG _)
      hc_conv (hbc ▸ ENat.natCast_lt_top ℓ) hinter (a i) (subset_convClosure G _ ⟨i, rfl⟩)
    have hcai : G.edist c (a i) < ⊤ := lt_of_le_of_lt G.edist_triangle
      (ENat.add_lt_top.mpr ⟨by rw [SimpleGraph.edist_comm, hac₀]; exact ENat.natCast_lt_top _,
        (hd i₀ i) ▸ ENat.natCast_lt_top _⟩)
    have hcases := dist_to_center_on_pathSet hG (hd i₀ i₁) hc_p hac₀ hca₁
      (by rw [SimpleGraph.edist_comm, hd i₀ i]) (by rw [SimpleGraph.edist_comm, hd i₁ i])
    have hki_eq : ℓ + G.dist c (a i) = k i := by
      have hii := hcond_ii i; dsimp only [i₀, i₁, ℓ] at hm₀ h₁_le hk₁₀ hd_le₀₁ hcases hii ⊢
      rcases hcases with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hii with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rw [hadd, hbc, edist_eq_coe_dist hcai, ← Nat.cast_add, hki_eq]
  exact ⟨c, ⟨hc_p, hac₀, hc_conv, hiff, fun b ↦ (hiff b).trans
    (edist_and_pathSet_inter_iff_mem_avoidBranchSphere hG hc_conv ℓ)⟩,
    fun c' ⟨hc'₁, hc'₂, _⟩ ↦ (existsUnique_mem_pathSet_edist hG (hd i₀ i₁)
      (by dsimp only [ℓ]; omega)).1.unique ⟨hc'₁, hc'₂⟩ ⟨hc_p, hac₀⟩⟩
/-- Uniqueness of `c ∈ convClosure G (Set.range a)` for the `n`-parameter distance equivalence
whenever `ℓ = 0`, a realization exists, or `G` models `T_infty`. -/
theorem existsUnique_center_in_convClosure_of_conds {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {n : ℕ} (hn : 2 ≤ n) {a : Fin n → V} {k : Fin n → ℕ}
    {d : Fin n → Fin n → ℕ} (hd : ∀ i j : Fin n, G.edist (a i) (a j) = d i j)
    (hnonneg : ∀ i j : Fin n, i < j → d i j ≤ k i + k j ∧ Even (k i + k j - d i j))
    (hmin : ∀ i j : Fin n, i < j →
      (k ⟨0, by omega⟩ + k ⟨1, by omega⟩ - d ⟨0, by omega⟩ ⟨1, by omega⟩) / 2 ≤
        (k i + k j - d i j) / 2)
    (hcond_i : ∀ i j : Fin n, i < j → k i ≤ k j + d i j)
    (hcond_ii : ∀ i : Fin n,
      (d ⟨0, by omega⟩ i + k ⟨1, by omega⟩ < k ⟨0, by omega⟩ + d ⟨1, by omega⟩ i ∧
        k i + d ⟨0, by omega⟩ ⟨1, by omega⟩ = k ⟨0, by omega⟩ + d ⟨1, by omega⟩ i) ∨
      (k ⟨0, by omega⟩ + d ⟨1, by omega⟩ i ≤ d ⟨0, by omega⟩ i + k ⟨1, by omega⟩ ∧
        k i + d ⟨0, by omega⟩ ⟨1, by omega⟩ = k ⟨1, by omega⟩ + d ⟨0, by omega⟩ i))
    (hnonvac : (k ⟨0, by omega⟩ + k ⟨1, by omega⟩ - d ⟨0, by omega⟩ ⟨1, by omega⟩) / 2 = 0 ∨
      (∃ b : V, ∀ i : Fin n, G.edist b (a i) = k i) ∨ @Theory.Model _ V G.structure T_infty) :
    let ℓ := (k ⟨0, by omega⟩ + k ⟨1, by omega⟩ - d ⟨0, by omega⟩ ⟨1, by omega⟩) / 2
    ∃! c : V, c ∈ convClosure G (Set.range a) ∧ ∀ b : V, (∀ i : Fin n, G.edist b (a i) = k i) ↔
      (G.edist b c = ℓ ∧ pathSet G b c ∩ convClosure G (Set.range a) = {c}) := by
  intro ℓ; obtain ⟨c, ⟨_, _, hc_conv, hiff, hiff_sph⟩, _⟩ :=
    exists_center_in_convClosure_of_conds hG hn hd hnonneg hmin hcond_i hcond_ii
  refine ⟨c, ⟨hc_conv, hiff⟩, fun c' ⟨hc'_conv, hiff'⟩ ↦ eq_of_iff_pathSet_inter hG
    (convClosure_idem hG _) hc_conv hc'_conv (fun b ↦ (hiff b).symm.trans (hiff' b)) ?_⟩
  rcases hnonvac with h0 | ⟨b, hb⟩ | hT
  · exact ⟨c, by rw [h0, avoidBranchSphere_zero]; rfl⟩
  · exact ⟨b, (hiff_sph b).mp hb⟩
  · exact nonempty_avoidBranchSphere_of_infinite_neighborSet hG
      ((model_T_infty_iff G).mp hT).2 (finite_convClosure hG (Set.finite_range a)) c ℓ
/-- Permutation-free characterization for `1 ≤ n`: whenever `{b | ∀ i, G.edist b (a i) = k i}` is
nonempty in an acyclic graph `G`, there is a unique `(c, ℓ)` with `c ∈ convClosure G (Set.range a)`
equating the solution set to `G.avoidBranchSphere c ℓ (convClosure G (Set.range a))` (`ℓ ≤ k i`). -/
theorem exists_center_of_nonempty_pos_conjunction {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {n : ℕ} (hn : 1 ≤ n) (a : Fin n → V) (k : Fin n → ℕ)
    (hex : ∃ b : V, ∀ i : Fin n, G.edist b (a i) = k i) :
    ∃! p : V × ℕ, p.1 ∈ convClosure G (Set.range a) ∧
      {b : V | ∀ i : Fin n, G.edist b (a i) = k i} =
        G.avoidBranchSphere p.1 p.2 (convClosure G (Set.range a)) ∧ ∀ i : Fin n, p.2 ≤ k i := by
  obtain ⟨b₀, hb₀⟩ := hex; set A := Set.range a
  have hlt₀ : G.edistToSet b₀ (convClosure G A) < ⊤ := lt_of_le_of_lt
    (G.edistToSet_le_of_mem (subset_convClosure G A ⟨⟨0, by omega⟩, rfl⟩))
    (hb₀ ⟨0, by omega⟩ ▸ ENat.natCast_lt_top _)
  obtain ⟨c, ⟨hc, hc_min⟩, hc_uniq⟩ :=
    existsUnique_edist_eq_edistToSet_of_convClosure_eq hG (convClosure_idem hG A) hlt₀
  set ℓ := G.dist b₀ c; have hb₀c : G.edist b₀ c = ℓ := edist_eq_coe_dist (hc_min ▸ hlt₀)
  have hadd₀ := edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_idem hG A) hc
    (hc_min ▸ hlt₀) (pathSet_inter_eq_singleton_of_edist_eq_edistToSet hG hc hc_min hlt₀)
  have hca_eq (i : Fin n) : G.edist c (a i) = (k i - ℓ : ℕ) ∧ ℓ ≤ k i := by
    obtain ⟨_, hcai, hn_i⟩ := dist_eq_add_of_edist_eq_add (hb₀ i ▸ ENat.natCast_lt_top _)
      (hadd₀ (a i) (subset_convClosure G A ⟨i, rfl⟩))
    rw [dist_eq_of_edist_eq_coe (hb₀ i)] at hn_i
    exact ⟨(edist_eq_coe_dist hcai).trans (congrArg Nat.cast (by omega)), by omega⟩
  have hset : {b : V | ∀ i, G.edist b (a i) = k i} = G.avoidBranchSphere c ℓ (convClosure G A) := by
    ext b; rw [Set.mem_ofPred_eq, ← edist_and_pathSet_inter_iff_mem_avoidBranchSphere hG hc ℓ]
    refine ⟨fun hb ↦ ?_, fun ⟨hbc, hinter⟩ i ↦ ?_⟩
    · have hpair_same (x y : Fin n) (hxy : G.edist (a x) (a y) < ⊤) :
          G.edistToSet b (pathSet G (a x) (a y)) = G.edistToSet b₀ (pathSet G (a x) (a y)) := by
        have hd_xy := edist_eq_coe_dist hxy
        rw [(edistToSet_pathSet_eq_of_edist_pair hG hd_xy (hb x) (hb y)).2.2.2.2,
          (edistToSet_pathSet_eq_of_edist_pair hG hd_xy (hb₀ x) (hb₀ y)).2.2.2.2]
      have hto_ge : (ℓ : ℕ∞) ≤ G.edistToSet b (convClosure G A) :=
        G.le_edistToSet_iff.mpr fun v hv ↦ by
          obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hv_xy⟩ := mem_convClosure_iff.mp hv
          calc (ℓ : ℕ∞) = G.edistToSet b₀ (convClosure G A) := (hc_min.trans hb₀c).symm
            _ ≤ G.edistToSet b₀ (pathSet G (a x) (a y)) := G.le_edistToSet_iff.mpr fun w hw ↦
                G.edistToSet_le_of_mem (mem_convClosure_iff.mpr ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hw⟩)
            _ = G.edistToSet b (pathSet G (a x) (a y)) :=
                (hpair_same x y (edist_lt_top_of_mem_pathSet hv_xy)).symm
            _ ≤ G.edist b v := G.edistToSet_le_of_mem hv_xy
      obtain ⟨_, ⟨x₀, rfl⟩, _, ⟨y₀, rfl⟩, hc_xy⟩ := mem_convClosure_iff.mp hc
      have hd_xy := edist_eq_coe_dist (edist_lt_top_of_mem_pathSet hc_xy)
      have hb₀_p := edistToSet_pathSet_eq_of_edist_pair hG hd_xy (hb₀ x₀) (hb₀ y₀)
      obtain ⟨c₂, ⟨hc₂_p, _, _, hiff₂⟩, _⟩ := exists_center_in_pathSet_of_bounds hG hd_xy
        hb₀_p.2.1 hb₀_p.2.2.1 hb₀_p.1 hb₀_p.2.2.2.1
      have hb₀_c₂ := (hiff₂ b₀).mp ⟨hb₀ x₀, hb₀ y₀⟩
      have hto_p := edistToSet_eq_of_pathSet_inter_eq_singleton hG (convClosure_pathSet hG _ _)
        hc₂_p hb₀_c₂.1 hb₀_c₂.2
      have hto_p_c : G.edistToSet b₀ (pathSet G (a x₀) (a y₀)) = G.edist b₀ c :=
        le_antisymm (G.edistToSet_le_of_mem hc_xy) (hc_min.symm ▸ G.le_edistToSet_iff.mpr fun w hw ↦
          G.edistToSet_le_of_mem (mem_convClosure_iff.mpr ⟨_, ⟨x₀, rfl⟩, _, ⟨y₀, rfl⟩, hw⟩))
      have hc₂_eq : c₂ = c := (existsUnique_edist_eq_edistToSet_of_convClosure_eq hG
        (convClosure_pathSet hG _ _) (hto_p ▸ ENat.natCast_lt_top _)).unique
        ⟨hc₂_p, hto_p.trans hb₀_c₂.1.symm⟩ ⟨hc_xy, hto_p_c⟩
      have hbc : G.edist b c = ℓ := (hc₂_eq ▸ ((hiff₂ b).mp ⟨hb x₀, hb y₀⟩).1).trans
        ((hc₂_eq ▸ hb₀_c₂.1).symm.trans hb₀c)
      have hto_eq : G.edistToSet b (convClosure G A) = G.edist b c :=
        (le_antisymm (hbc ▸ G.edistToSet_le_of_mem hc) hto_ge).trans hbc.symm
      exact ⟨hbc, pathSet_inter_eq_singleton_of_edist_eq_edistToSet hG hc hto_eq
        (hto_eq ▸ hbc ▸ ENat.natCast_lt_top ℓ)⟩
    · have hadd := edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_idem hG A) hc
        (hbc ▸ ENat.natCast_lt_top ℓ) hinter (a i) (subset_convClosure G A ⟨i, rfl⟩)
      rw [hadd, hbc, (hca_eq i).1, ← Nat.cast_add]
      exact congrArg Nat.cast (Nat.add_sub_of_le (hca_eq i).2)
  refine ⟨(c, ℓ), ⟨hc, hset, fun i ↦ (hca_eq i).2⟩, fun ⟨c', ℓ'⟩ ⟨hc', hset', _⟩ ↦ ?_⟩
  obtain ⟨hb₀c', hinter'⟩ := (edist_and_pathSet_inter_iff_mem_avoidBranchSphere hG hc' ℓ').mpr
    (Eq.mp (congrArg (b₀ ∈ ·) hset') hb₀)
  have hto' := edistToSet_eq_of_pathSet_inter_eq_singleton hG (convClosure_idem hG A) hc'
    hb₀c' hinter'
  exact Prod.ext (hc_uniq c' ⟨hc', hto'.trans hb₀c'.symm⟩)
    (Nat.cast_injective (hto'.symm.trans (hc_min.trans hb₀c)))
/-- Converse of the `n`-parameter characterization: whenever a realization `b` exists with
`ℓ_pair ⟨0, _⟩ ⟨1, _⟩` minimal among `i < j`, all `G.edist (a i) (a j)` are finite, all
`ℓ_pair i j` are non-negative integers, and conditions (i) and (ii) hold. -/
theorem converse_prop_2_7_of_exists_realization {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {n : ℕ} (hn : 2 ≤ n) {a : Fin n → V} {k : Fin n → ℕ} {b : V}
    (hb : ∀ i : Fin n, G.edist b (a i) = k i)
    (hmin : ∀ i j : Fin n, i < j →
      (k ⟨0, by omega⟩ + k ⟨1, by omega⟩ - G.dist (a ⟨0, by omega⟩) (a ⟨1, by omega⟩)) / 2 ≤
        (k i + k j - G.dist (a i) (a j)) / 2) :
    let d := fun i j : Fin n ↦ G.dist (a i) (a j)
    (∀ i j : Fin n, G.edist (a i) (a j) = d i j) ∧
      (∀ i j : Fin n, i < j → d i j ≤ k i + k j ∧ Even (k i + k j - d i j)) ∧
      (∀ i j : Fin n, i < j → k i ≤ k j + d i j) ∧
      (∀ i : Fin n,
        (d ⟨0, by omega⟩ i + k ⟨1, by omega⟩ < k ⟨0, by omega⟩ + d ⟨1, by omega⟩ i ∧
          k i + d ⟨0, by omega⟩ ⟨1, by omega⟩ = k ⟨0, by omega⟩ + d ⟨1, by omega⟩ i) ∨
        (k ⟨0, by omega⟩ + d ⟨1, by omega⟩ i ≤ d ⟨0, by omega⟩ i + k ⟨1, by omega⟩ ∧
          k i + d ⟨0, by omega⟩ ⟨1, by omega⟩ = k ⟨1, by omega⟩ + d ⟨0, by omega⟩ i)) := by
  intro d; have hd (i j : Fin n) : G.edist (a i) (a j) = d i j := edist_eq_coe_dist (lt_of_le_of_lt
    (G.edist_triangle : G.edist (a i) (a j) ≤ G.edist (a i) b + G.edist b (a j))
    (ENat.add_lt_top.mpr ⟨by rw [SimpleGraph.edist_comm, hb i]; exact ENat.natCast_lt_top _,
      hb j ▸ ENat.natCast_lt_top _⟩))
  have hpair (i j : Fin n) := edistToSet_pathSet_eq_of_edist_pair hG (hd i j) (hb i) (hb j)
  refine ⟨hd, fun i j _ ↦ ⟨(hpair i j).1, (hpair i j).2.2.2.1⟩, fun i j _ ↦ (hpair i j).2.1, ?_⟩
  intro i; set i₀ : Fin n := ⟨0, by omega⟩; set i₁ : Fin n := ⟨1, by omega⟩
  set ℓ := (k i₀ + k i₁ - d i₀ i₁) / 2; obtain ⟨hd₀₁, hk₀₁, hk₁₀, ⟨m₀, hm₀⟩, _⟩ := hpair i₀ i₁
  obtain ⟨c, ⟨hc_p, hac₀, hca₁, hiff₂⟩, _⟩ := exists_center_in_pathSet_of_bounds hG (hd i₀ i₁)
    hk₀₁ hk₁₀ hd₀₁ ⟨m₀, hm₀⟩
  have hbc := ((hiff₂ b).mp ⟨hb i₀, hb i₁⟩).1; have hc_conv : c ∈ convClosure G (Set.range a) :=
    mem_convClosure_iff.mpr ⟨a i₀, ⟨i₀, rfl⟩, a i₁, ⟨i₁, rfl⟩, hc_p⟩
  have hadd_i := edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_idem hG _) hc_conv
    (hbc ▸ ENat.natCast_lt_top ℓ) (inter_convClosure_of_min_pair hG hn hd hmin hb hc_conv hbc)
    (a i) (subset_convClosure G _ ⟨i, rfl⟩)
  have hki := (dist_eq_add_of_edist_eq_add (hb i ▸ ENat.natCast_lt_top _) hadd_i).2.2
  rw [dist_eq_of_edist_eq_coe (hb i), dist_eq_of_edist_eq_coe hbc] at hki
  have hcases := dist_to_center_on_pathSet hG (hd i₀ i₁) hc_p hac₀ hca₁
    (by rw [SimpleGraph.edist_comm, hd i₀ i]) (by rw [SimpleGraph.edist_comm, hd i₁ i])
  dsimp only [i₀, i₁, ℓ] at hd₀₁ hk₀₁ hk₁₀ hm₀ hki hcases ⊢
  exact hcases.elim (fun ⟨_, _⟩ ↦ Or.inl ⟨by omega, by omega⟩)
    (fun ⟨_, _⟩ ↦ Or.inr ⟨by omega, by omega⟩)
private lemma first_step_unique_in_pathSet {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {c y w₁ w₂ : V} (ha₁ : G.Adj c w₁) (ha₂ : G.Adj c w₂)
    (hw₁ : w₁ ∈ pathSet G c y) (hw₂ : w₂ ∈ pathSet G c y) : w₁ = w₂ := by
  have hy : G.edist c y < ⊤ := edist_lt_top_of_mem_pathSet hw₁
  have h1 : 1 ≤ G.dist c y := Nat.cast_le.mp (by
    rw [← edist_eq_coe_dist hy, Nat.cast_one, ← edist_eq_one_iff_adj.mpr ha₁]
    exact le_self_add.trans (pathSet_split_of_mem hG hw₁).1.le)
  exact (existsUnique_mem_pathSet_edist hG (edist_eq_coe_dist hy) h1).1.unique
    ⟨hw₁, edist_eq_one_iff_adj.mpr ha₁⟩ ⟨hw₂, edist_eq_one_iff_adj.mpr ha₂⟩
private lemma inter_subset_singleton_of_ne_first_step {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {c u v w₁ w₂ : V} (ha₁ : G.Adj c w₁) (ha₂ : G.Adj c w₂)
    (hw₁ : w₁ ∈ pathSet G c u) (hw₂ : w₂ ∈ pathSet G c v) (hne : w₁ ≠ w₂) :
    pathSet G u c ∩ pathSet G c v ⊆ {c} := by
  intro z ⟨hz_u, hz_v⟩; rw [Set.mem_singleton_iff]; by_contra hzc; rw [pathSet_comm] at hz_u
  have hcz : G.edist c z < ⊤ := (dist_eq_add_of_edist_eq_add (edist_lt_top_of_mem_pathSet hz_u)
    (pathSet_split_of_mem hG hz_u).1.symm).1
  have h1 : 1 ≤ G.dist c z := Nat.pos_of_ne_zero fun h0 ↦ hzc <|
    (edist_eq_zero_iff.mp ((edist_eq_coe_dist hcz).trans (by rw [h0]; rfl))).symm
  obtain ⟨w, ⟨hw_cz, hcw⟩, _⟩ := (existsUnique_mem_pathSet_edist hG (edist_eq_coe_dist hcz) h1).1
  have hadj_w : G.Adj c w := edist_eq_one_iff_adj.mp hcw
  exact hne ((first_step_unique_in_pathSet hG ha₁ hadj_w hw₁
    ((pathSet_split_of_mem hG hz_u).2.1 ▸ Or.inl hw_cz)).trans
    (first_step_unique_in_pathSet hG hadj_w ha₂
      ((pathSet_split_of_mem hG hz_v).2.1 ▸ Or.inl hw_cz) hw₂))
/-- High-degree index selection around the closest point `c ∈ convClosure G (Set.range a)` to a
realization `b` when `convDeg G (Set.range a) c = m ≥ 2`: `G.dist b c` is the minimum of `ℓ_pair`
over `i < j`, and there is an injective `s : Fin m → Fin n` with pairwise `ℓ_pair = G.dist b c`
and `Xor` witness pairs for every outside `a t ≠ c`. -/
theorem exists_injective_index_tuple_of_two_le_convDeg {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {n m : ℕ} {a : Fin n → V} {k : Fin n → ℕ} {b c : V}
    (hb : ∀ i : Fin n, G.edist b (a i) = k i) (hc : c ∈ convClosure G (Set.range a))
    (hc_min : G.edistToSet b (convClosure G (Set.range a)) = G.edist b c)
    (hm : convDeg G (Set.range a) c = m) (hm2 : 2 ≤ m) :
    let ℓ_pair := fun i j : Fin n ↦ (k i + k j - G.dist (a i) (a j)) / 2
    ((∀ i j : Fin n, i < j → G.dist b c ≤ ℓ_pair i j) ∧
      (∃ i j : Fin n, i < j ∧ ℓ_pair i j = G.dist b c) ∧
      G.edistToSet b (convClosure G (Set.range a)) =
        ⨅ (i : Fin n) (j : Fin n) (_ : i < j), ((ℓ_pair i j : ℕ) : ℕ∞)) ∧
    ∃ s : Fin m → Fin n, Function.Injective s ∧
      (∀ i j : Fin m, i < j → ℓ_pair (s i) (s j) = G.dist b c) ∧
      (∀ t : Fin n, (∀ i : Fin m, t ≠ s i) → a t ≠ c → ∃ i₁ i₂ : Fin m,
        Xor (ℓ_pair t (s i₁) = G.dist b c) (ℓ_pair t (s i₂) = G.dist b c)) := by
  intro ℓ_pair; set A := Set.range a; set SN := G.neighborSet c ∩ convClosure G A
  have hSN_fin : SN.Finite := (finite_convClosure hG (Set.finite_range a)).inter_of_right _
  have hSN_card : SN.ncard = m := by rw [← convDeg_def]; exact hm
  obtain ⟨w₀, _, hw₀_conv⟩ := Set.nonempty_of_ncard_ne_zero (by omega : SN.ncard ≠ 0)
  obtain ⟨_, ⟨x₀, rfl⟩, _⟩ := mem_convClosure_iff.mp hw₀_conv
  have hlt_to : G.edistToSet b (convClosure G A) < ⊤ := lt_of_le_of_lt
    (G.edistToSet_le_of_mem (subset_convClosure G A ⟨x₀, rfl⟩)) (hb x₀ ▸ ENat.natCast_lt_top _)
  have hbc : G.edist b c < ⊤ := hc_min ▸ hlt_to; set ℓ := G.dist b c
  have hadd_bc := edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_idem hG A) hc hbc
    (pathSet_inter_eq_singleton_of_edist_eq_edistToSet hG hc hc_min hlt_to)
  have hcu (u : Fin n) : G.edist c (a u) < ⊤ ∧ k u = ℓ + G.dist c (a u) := by
    obtain ⟨_, hlt_u, hn_u⟩ := dist_eq_add_of_edist_eq_add (hb u ▸ ENat.natCast_lt_top _)
      (hadd_bc (a u) (subset_convClosure G A ⟨u, rfl⟩))
    rw [dist_eq_of_edist_eq_coe (hb u)] at hn_u; exact ⟨hlt_u, hn_u⟩
  have htri_ed (x u v : V) : G.edist u v ≤ G.edist x u + G.edist x v := by
    rw [@SimpleGraph.edist_comm _ G x u]; exact G.edist_triangle
  have hd_uv (u v : Fin n) : G.edist (a u) (a v) = G.dist (a u) (a v) :=
    edist_eq_coe_dist (lt_of_le_of_lt (htri_ed c (a u) (a v))
      (ENat.add_lt_top.mpr ⟨(hcu u).1, (hcu v).1⟩))
  have hℓ_prop (u v : Fin n) :
      ℓ ≤ ℓ_pair u v ∧ (ℓ_pair u v = ℓ ↔ c ∈ pathSet G (a u) (a v)) := by
    obtain ⟨hd_le, _, _, ⟨m₀, hm₀⟩, _⟩ :=
      edistToSet_pathSet_eq_of_edist_pair hG (hd_uv u v) (hb u) (hb v)
    have htri : G.dist (a u) (a v) ≤ G.dist c (a u) + G.dist c (a v) := Nat.cast_le.mp (by
      push_cast; rw [← hd_uv u v, ← edist_eq_coe_dist (hcu u).1, ← edist_eq_coe_dist (hcu v).1]
      exact htri_ed c (a u) (a v))
    have hku := (hcu u).2; have hkv := (hcu v).2; refine ⟨by dsimp only [ℓ_pair]; omega, ?_⟩
    rw [mem_pathSet_iff_edist_add_eq hG ((hd_uv u v) ▸ ENat.natCast_lt_top _),
      @SimpleGraph.edist_comm _ G (a u) c, edist_eq_coe_dist (hcu u).1,
      edist_eq_coe_dist (hcu v).1, hd_uv u v, ← Nat.cast_add, Nat.cast_inj]
    dsimp only [ℓ_pair]; omega
  have _ : Finite SN := hSN_fin.to_subtype
  let eqv : Fin m ≃ SN := (Finite.equivFinOfCardEq ((Nat.card_coe_set_eq SN).trans hSN_card)).symm
  let e : Fin m → V := fun i ↦ (eqv i).1; have he_adj (i : Fin m) : G.Adj c (e i) := (eqv i).2.1
  have he_inj : Function.Injective e := fun _ _ h ↦ eqv.injective (Subtype.ext h)
  have hex_s (i : Fin m) : ∃ idx : Fin n, e i ∈ pathSet G c (a idx) := by
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hxy⟩ := mem_convClosure_iff.mp (eqv i).2.2
    exact (pathSet_subset_union_of_edist_lt_top hG
      (by rw [SimpleGraph.edist_comm]; exact (hcu x).1) (hcu y).1 hxy).elim
      (fun hx ↦ ⟨x, by rwa [pathSet_comm] at hx⟩) (fun hy ↦ ⟨y, hy⟩)
  choose s hs using hex_s
  have hs_inj : Function.Injective s := fun i j hij ↦ he_inj
    (first_step_unique_in_pathSet hG (he_adj i) (he_adj j) (hs i) (hij ▸ hs j))
  have hs_pair (i j : Fin m) (hij : i ≠ j) : ℓ_pair (s i) (s j) = ℓ :=
    (hℓ_prop _ _).2.mpr (edist_eq_add_and_pathSet_eq_union_of_inter_subset hG
      (by rw [SimpleGraph.edist_comm]; exact (hcu (s i)).1) (hcu (s j)).1
      (inter_subset_singleton_of_ne_first_step hG (he_adj i) (he_adj j) (hs i) (hs j)
        (he_inj.ne hij))).2.2
  have hex_min : ∃ u v : Fin n, u < v ∧ ℓ_pair u v = ℓ := by
    let j₀ : Fin m := ⟨0, by omega⟩; let j₁ : Fin m := ⟨1, by omega⟩
    have hjne : j₀ ≠ j₁ := Fin.ne_of_val_ne (by simp [j₀, j₁])
    rcases lt_trichotomy (s j₀) (s j₁) with hlt | heq | hgt
    · exact ⟨s j₀, s j₁, hlt, hs_pair j₀ j₁ hjne⟩
    · exact absurd (hs_inj heq) hjne
    · exact ⟨s j₁, s j₀, hgt, hs_pair j₁ j₀ hjne.symm⟩
  have hinf_eq : G.edistToSet b (convClosure G A) =
      ⨅ (i : Fin n) (j : Fin n) (_ : i < j), ((ℓ_pair i j : ℕ) : ℕ∞) := by
    rw [hc_min, edist_eq_coe_dist hbc]; symm; obtain ⟨u, v, huv, heq⟩ := hex_min
    exact le_antisymm (iInf_le_of_le u (iInf_le_of_le v (iInf_le_of_le huv (by rw [heq]))))
      (le_iInf fun u ↦ le_iInf fun v ↦ le_iInf fun _ ↦ Nat.cast_le.mpr (hℓ_prop u v).1)
  refine ⟨⟨fun i j _ ↦ (hℓ_prop i j).1, hex_min, hinf_eq⟩, s, hs_inj,
    fun i j hij ↦ hs_pair i j hij.ne, fun t _ hat_ne ↦ ?_⟩
  have h1_t : 1 ≤ G.dist c (a t) := Nat.pos_of_ne_zero fun h0 ↦ hat_ne <|
    (edist_eq_zero_iff.mp ((edist_eq_coe_dist (hcu t).1).trans (by rw [h0]; rfl))).symm
  obtain ⟨z, ⟨hz_t, hcz⟩, _⟩ :=
    (existsUnique_mem_pathSet_edist hG (edist_eq_coe_dist (hcu t).1) h1_t).1
  have hz_SN : z ∈ SN := ⟨edist_eq_one_iff_adj.mp hcz, (convClosure_idem hG A) ▸
    mem_convClosure_iff.mpr ⟨c, hc, a t, subset_convClosure G A ⟨t, rfl⟩, hz_t⟩⟩
  let i₂ : Fin m := eqv.symm ⟨z, hz_SN⟩
  have hei₂_z : e i₂ = z := congrArg Subtype.val (eqv.apply_symm_apply ⟨z, hz_SN⟩)
  let i₁ : Fin m := if i₂ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hi₁₂ : i₁ ≠ i₂ := by
    dsimp only [i₁]; split_ifs with h0; · exact h0 ▸ Fin.ne_of_val_ne (by simp)
    exact Ne.symm h0
  have h_eq₁ : ℓ_pair t (s i₁) = ℓ := (hℓ_prop _ _).2.mpr
    (edist_eq_add_and_pathSet_eq_union_of_inter_subset hG
      (by rw [SimpleGraph.edist_comm]; exact (hcu t).1) (hcu (s i₁)).1
      (inter_subset_singleton_of_ne_first_step hG (hei₂_z ▸ hz_SN.1) (he_adj i₁)
        (hei₂_z.symm ▸ hz_t) (hs i₁) (he_inj.ne hi₁₂.symm))).2.2
  refine ⟨i₁, i₂, Or.inl ⟨h_eq₁, fun h_eq₂ ↦ ?_⟩⟩
  obtain ⟨_, het, hn_t⟩ := dist_eq_add_of_edist_eq_add (hcu t).1
    (pathSet_split_of_mem hG (hei₂_z.symm ▸ hz_t)).1.symm
  obtain ⟨_, hes, hn_s⟩ := dist_eq_add_of_edist_eq_add (hcu (s i₂)).1
    (pathSet_split_of_mem hG (hs i₂)).1.symm
  have hn_ts := (dist_eq_add_of_edist_eq_add ((hd_uv t (s i₂)) ▸ ENat.natCast_lt_top _)
    (pathSet_split_of_mem hG ((hℓ_prop _ _).2.mp h_eq₂)).1.symm).2.2
  have hce_ed : G.edist c (e i₂) = 1 := edist_eq_one_iff_adj.mpr (he_adj i₂)
  have htri_e : G.dist (a t) (a (s i₂)) ≤ G.dist (e i₂) (a t) + G.dist (e i₂) (a (s i₂)) :=
    Nat.cast_le.mp (by push_cast; rw [← hd_uv t (s i₂), ← edist_eq_coe_dist het,
      ← edist_eq_coe_dist hes]; exact htri_ed (e i₂) (a t) (a (s i₂)))
  rw [dist_eq_of_edist_eq_coe hce_ed] at hn_t hn_s
  rw [@SimpleGraph.dist_comm _ G (a t) c] at hn_ts; omega
end Papers.arxiv_2309_00991
