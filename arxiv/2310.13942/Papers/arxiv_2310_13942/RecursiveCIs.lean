module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batya Kenig, "Approximate Implication for
   Probabilistic Graphical Models", arXiv:2310.13942 (v1), https://arxiv.org/abs/2310.13942v1,
   DOI: https://doi.org/10.1613/jair.1.16467. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13942.Defs

import PaperLib.Probability.GraphicalModel.ColliderWalk

/-!
# Approximate Implication for Recursive CIs (`arXiv:2310.13942v1`, Sections 4 & 8)

Formalization of Section 4 and Section 8
(`\label{sec:recursiveProof}`, `ApproximateImplicationRecursiveCIs.tex`, including Section 8.1
tightness `\label{eq:tightBound}`) of Batya Kenig, *Approximate Implication for Probabilistic
Graphical Models* (`arXiv:2310.13942v1`), under standard Lean axioms.

Specifically, we prove:
1. **Soundness and completeness bridge**: for any finite
   acyclic digraph $D$, topological ordering $\sigma$, and pairwise disjoint subsets $A, B, C$,
   exact polymatroid implication $\Gamma_n \models_{\mathrm{EI}} \Sigma_{\mathrm{RB}} \implies
   (A; B \mid C)$ coincides with $d$-separation $I_D(A; B \mid C)$ and with semi-graphoid
   derivability from $\Sigma_{\mathrm{RB}}$. Moreover, for *arbitrary* subsets $A, B, C$, exact
   polymatroid implication from $\Sigma_{\mathrm{RB}}$ forces $A \setminus C$ and $B \setminus C$
   to be disjoint.
2. **Exact $1$-relaxation of recursive bases**: for every finite
   acyclic digraph $D$, topological ordering $\sigma$, and arbitrary CI triple
   $\tau = (A; B \mid C)$,
   $$\Gamma_n \models_{\mathrm{EI}} \Sigma_{\mathrm{RB}} \implies \tau \quad\text{if and only if}
   \quad \Gamma_n \models h(\Sigma_{\mathrm{RB}}) \ge h(\tau),$$
   so the class of recursive-basis queries admits a $1$-relaxation over $\Gamma_n$. The proof
   proceeds by induction on the number of variables $n = |V|$, splitting on whether the top
   sink $X_n = \sigma(n - 1)$ lies outside $A \cup B \cup C$, in $A \cup B$, or in $C$ (via
   Pearl's weak transitivity `\label{lem:weaktransitivitydSep}`).
3. **Tightness of the $1$-relaxation bound** (`\label{eq:tightBound}`, Section 8.1): for every
   $n \ge 2$, the chain DAG $D_n$ on `Fin n` with arcs $u \to v$ for $0 < u < v$ and target
   $\tau = (\{0\}; \{1, \dots, n - 1\} \mid \emptyset)$ satisfies
   $I_h(\tau) = h(\Sigma_{\mathrm{RB}})$ identically for all set functions $h$, whence
   $\Gamma_n \models_{\mathrm{EI}} \Sigma_{\mathrm{RB}} \implies \tau$ while no $\lambda < 1$
   satisfies $\Gamma_n \models \lambda \cdot h(\Sigma_{\mathrm{RB}}) \ge h(\tau)$ (witnessed by
   an explicit joint distribution $p \in \mathrm{PMF}(\mathrm{Fin}\,n \to \mathrm{Bool})$ with
   $I_{p,2}(\tau) = 1$).

## Main declarations

- Soundness/completeness and disjointness bridges:
  `Papers.arxiv_2310_13942.exactImplies_recursiveBasis_iff_dSeparated`,
  `Papers.arxiv_2310_13942.exactImplies_recursiveBasis_iff_semiGraphoidClosure`,
  `Papers.arxiv_2310_13942.disjoint_sdiff_of_exactImplies_recursiveBasis`,
  `Papers.arxiv_2310_13942.exactImplies_sdiff_iff`,
  `Papers.arxiv_2310_13942.approxImpliesWith_sdiff_iff`.
- Recursive-basis $1$-relaxation:
  `Papers.arxiv_2310_13942.dSeparated_imp_approxImpliesWith_recursiveBasis`,
  `Papers.arxiv_2310_13942.recursiveCIs_exactImplies_iff_approxImpliesWith`,
  `Papers.arxiv_2310_13942.recursiveCIs_admitsRelaxation`,
  `Papers.arxiv_2310_13942.ciEval_le_ciSetEval_of_dSeparated`,
  `Papers.arxiv_2310_13942.ciEval_le_card_mul_of_dSeparated`.
- Tightness witness (`\label{eq:tightBound}`, Section 8.1):
  `Papers.arxiv_2310_13942.tightChainDigraph`,
  `Papers.arxiv_2310_13942.tightChainOrdering`,
  `Papers.arxiv_2310_13942.isAcyclic_tightChainDigraph`,
  `Papers.arxiv_2310_13942.isTopologicalOrdering_tightChainDigraph`,
  `Papers.arxiv_2310_13942.tightChainDigraph_ciEval_eq_ciSetEval`,
  `Papers.arxiv_2310_13942.tightChainDigraph_exactImplies`,
  `Papers.arxiv_2310_13942.tightChainWitnessPMF`,
  `Papers.arxiv_2310_13942.tightChainWitnessPMF_ciEval_eq_one`,
  `Papers.arxiv_2310_13942.tightChainDigraph_not_approxImpliesWith`.

## Source correspondence

From Batya Kenig, *Approximate Implication for Probabilistic Graphical Models*
(`arXiv:2310.13942v1`):
- `Preliminaries.tex`:
  `exactImplies_recursiveBasis_iff_dSeparated`,
  `exactImplies_recursiveBasis_iff_semiGraphoidClosure`.
- `FormalStatementOfResults.tex` and
  `ApproximateImplicationRecursiveCIs.tex`:
  `disjoint_sdiff_of_exactImplies_recursiveBasis`,
  `dSeparated_imp_approxImpliesWith_recursiveBasis`,
  `recursiveCIs_exactImplies_iff_approxImpliesWith`,
  `recursiveCIs_admitsRelaxation`,
  `ciEval_le_ciSetEval_of_dSeparated`,
  `ciEval_le_card_mul_of_dSeparated`.
- `ApproximateImplicationRecursiveCIs.tex`, Section 8.1:
  `tightChainDigraph`, `tightChainOrdering`, `isAcyclic_tightChainDigraph`,
  `isTopologicalOrdering_tightChainDigraph`, `tightChainDigraph_ciEval_eq_ciSetEval`,
  `tightChainDigraph_exactImplies`, `tightChainWitnessPMF`,
  `tightChainWitnessPMF_ciEval_eq_one`, `tightChainDigraph_not_approxImpliesWith`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open Function Relation MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2310_13942

/-! ### Soundness, completeness, and disjointness bridges for recursive bases -/

section Bridges

variable {V : Type*}

/-- **Polymatroid exact implication vs. $d$-separation**:
on a finite acyclic digraph `D` with topological ordering `σ`, for any pairwise disjoint
`Finset`s `A, B, C`, `ExactImplies (polymatroidCone V) (D.recursiveBasis σ) (A, B, C)` holds if
and only if `A` and `B` are $d$-separated given `C` in `D`. -/
theorem exactImplies_recursiveBasis_iff_dSeparated [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V}
    (hσ : D.IsTopologicalOrdering σ) {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ExactImplies (polymatroidCone V) (D.recursiveBasis σ) (A, B, C) ↔
      D.DSeparated (A : Set V) (B : Set V) (C : Set V) := by
  rw [exactImplies_iff,
    dSeparated_iff_forall_isPolymatroidRank_condMutualInfo_eq_zero hD hσ hAB hAC hBC]
  refine ⟨fun himp h hh hbasis ↦ ?_, fun hall h hh hbasis ↦ ?_⟩
  · have hmem : h ∈ polymatroidCone V := mem_polymatroidCone_iff.mpr hh
    have hset : ciSetEval h (D.recursiveBasis σ) = 0 :=
      (ciSetEval_eq_zero_iff hmem (D.recursiveBasis σ)).mpr fun t ht ↦ hbasis t ht
    exact himp h hmem hset
  · have hrank : InformationTheory.IsPolymatroidRank h := mem_polymatroidCone_iff.mp hh
    exact hall h hrank fun t ht ↦ (ciSetEval_eq_zero_iff hh (D.recursiveBasis σ)).mp hbasis t ht

/-- **Polymatroid exact implication vs. semi-graphoid closure**: on a finite acyclic digraph `D`
with topological ordering `σ`, for any pairwise disjoint `Finset`s `A, B, C`,
`ExactImplies (polymatroidCone V) (D.recursiveBasis σ) (A, B, C)` holds if and only if
`(A, B, C)` belongs to `SemiGraphoidClosure (D.recursiveBasis σ)`. -/
theorem exactImplies_recursiveBasis_iff_semiGraphoidClosure [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V}
    (hσ : D.IsTopologicalOrdering σ) {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ExactImplies (polymatroidCone V) (D.recursiveBasis σ) (A, B, C) ↔
      SemiGraphoidClosure (D.recursiveBasis σ) (A, B, C) :=
  (exactImplies_recursiveBasis_iff_dSeparated hD hσ hAB hAC hBC).trans
    (dSeparated_iff_semiGraphoidClosure_recursiveBasis hD hσ hAB hAC hBC)

/-- **Disjointness of residual sets under exact implication**: for *any* `Finset`s `A, B, C`
(without assuming pairwise disjointness), if `ExactImplies (polymatroidCone V) (D.recursiveBasis σ)
(A, B, C)` holds, then `A \ C` and `B \ C` are disjoint. -/
theorem disjoint_sdiff_of_exactImplies_recursiveBasis [Fintype V] [DecidableEq V]
    {D : Digraph V} {σ : Fin (Fintype.card V) ≃ V} {A B C : Finset V}
    (himp : ExactImplies (polymatroidCone V) (D.recursiveBasis σ) (A, B, C)) :
    Disjoint (A \ C) (B \ C) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxA hxB
  obtain ⟨hxA', hxC⟩ := Finset.mem_sdiff.mp hxA
  have hxB' : x ∈ B := (Finset.mem_sdiff.mp hxB).1
  let w : Finset V → ℝ := fun U ↦ if U = {x} then 1 else 0
  let h : Finset V → ℝ := InformationTheory.polymatroidOfAtoms w
  have hw_nn : ∀ U : Finset V, 0 ≤ w U := fun U ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hh : h ∈ polymatroidCone V :=
    positivePolymatroidCone_subset_polymatroidCone V
      (polymatroidOfAtoms_mem_positivePolymatroidCone fun U _ ↦ hw_nn U)
  have hbasis : ciSetEval h (D.recursiveBasis σ) = 0 := by
    rw [ciSetEval_eq_zero_iff hh]
    intro t ht
    obtain ⟨k, rfl⟩ := Digraph.mem_recursiveBasis_iff.mp ht
    rw [ciEval_polymatroidOfAtoms]
    refine Finset.sum_eq_zero fun U hU ↦ ?_
    have hne : U ≠ {x} := fun heq ↦ by
      subst heq
      rw [mem_ciIMeasureSet_iff, Digraph.recursiveTriple_apply] at hU
      obtain ⟨u, hu⟩ := hU.1
      obtain ⟨v, hv⟩ := hU.2.1
      have hux : u = x := Finset.mem_singleton.mp (Finset.mem_inter.mp hu).1
      have huk : u = σ k := Finset.mem_singleton.mp (Finset.mem_inter.mp hu).2
      have hvx : v = x := Finset.mem_singleton.mp (Finset.mem_inter.mp hv).1
      have hvk : σ k ∈ Digraph.prefixFinset σ k := by
        rw [← huk, hux, ← hvx]
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1
      rw [Digraph.mem_prefixFinset_iff, Equiv.symm_apply_apply] at hvk
      exact lt_irrefl k hvk
    dsimp only [w]
    exact ite_eq_right_iff.mpr fun hcontra ↦ absurd hcontra hne
  have h0 : ciEval h (A, B, C) = 0 := himp h hh hbasis
  have hmem : ({x} : Finset V) ∈ ciIMeasureSet (A, B, C) := by
    rw [mem_ciIMeasureSet_iff]
    exact ⟨⟨x, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x, hxA'⟩⟩,
      ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x, hxB'⟩⟩,
      Finset.disjoint_singleton_left.mpr hxC⟩
  have hle : (1 : ℝ) ≤ ciEval h (A, B, C) := by
    rw [ciEval_polymatroidOfAtoms]
    have hx_val : w {x} = 1 := by simp [w]
    rw [← hx_val]
    exact Finset.single_le_sum (fun U _ ↦ hw_nn U) hmem
  linarith

/-- Conditioning-set subtraction invariance of `ExactImplies`: `ExactImplies K S (A \ C, B \ C, C)`
holds if and only if `ExactImplies K S (A, B, C)` holds. -/
theorem exactImplies_sdiff_iff [DecidableEq V] (K : Set (Finset V → ℝ))
    (S : Finset (CITriple V)) (A B C : Finset V) :
    ExactImplies K S (A \ C, B \ C, C) ↔ ExactImplies K S (A, B, C) := by
  simp only [exactImplies_iff, ciEval_sdiff]

/-- Conditioning-set subtraction invariance of `ApproxImpliesWith`:
`ApproxImpliesWith K lam S (A \ C, B \ C, C)` holds if and only if
`ApproxImpliesWith K lam S (A, B, C)` holds. -/
theorem approxImpliesWith_sdiff_iff [DecidableEq V] (K : Set (Finset V → ℝ)) (lam : ℝ)
    (S : Finset (CITriple V)) (A B C : Finset V) :
    ApproxImpliesWith K lam S (A \ C, B \ C, C) ↔ ApproxImpliesWith K lam S (A, B, C) := by
  simp only [approxImpliesWith_iff, ciEval_sdiff]

end Bridges

/-! ### Inductive $1$-approximation proof for recursive bases -/

section RecursiveApproximation

variable {V : Type*}

private lemma toSimpleGraphInclusive_adj_of_isAcyclic {D : Digraph V} (hD : D.IsAcyclic)
    {u v : V} (huv : D.Adj u v) : D.toSimpleGraphInclusive.Adj u v := by
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact ⟨hD.isLoopless.ne_of_adj huv, .inl huv⟩

private lemma length_cons_nil_eq_one {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (SimpleGraph.Walk.cons h .nil).length = 1 := rfl

private lemma isSink_topological_last [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {σ : Fin (Fintype.card V) ≃ V} (hσ : D.IsTopologicalOrdering σ) {m : ℕ}
    (hm : m < Fintype.card V) (hcard : Fintype.card V = m + 1) :
    D.IsSink (σ ⟨m, hm⟩) := by
  rw [Digraph.isSink_iff]
  intro w hadj
  have hle : m ≤ (σ.symm w).val := by
    have h := hσ.symm_le_of_adj hadj
    rw [Equiv.symm_apply_apply] at h
    exact h
  have hlt := (σ.symm w).isLt
  have hne : (σ.symm w).val ≠ m := fun heq ↦
    hD.isLoopless.ne_of_adj hadj ((Equiv.symm_apply_eq σ).mp (Fin.ext heq)).symm
  omega

private lemma prefixFinset_topological_last [Fintype V] [DecidableEq V]
    {σ : Fin (Fintype.card V) ≃ V} {m : ℕ} (hm : m < Fintype.card V)
    (hcard : Fintype.card V = m + 1) :
    Digraph.prefixFinset σ ⟨m, hm⟩ = Finset.univ.erase (σ ⟨m, hm⟩) := by
  ext u
  simp only [Digraph.mem_prefixFinset_iff, Finset.mem_erase, Finset.mem_univ, and_true,
    Fin.lt_def, ne_eq]
  refine ⟨fun hlt heq ↦ by rw [heq, Equiv.symm_apply_apply] at hlt; exact Nat.lt_irrefl m hlt,
    fun hne ↦ ?_⟩
  have hval : (σ.symm u).val ≠ m := fun h ↦
    hne (σ.symm.injective (by simpa using (Fin.ext h : σ.symm u = ⟨m, hm⟩)))
  have hlt : (σ.symm u).val < m + 1 := hcard ▸ (σ.symm u).isLt
  omega

private lemma disjoint_parentFinset_of_dSeparated [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {A B C : Finset V} (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsep : D.DSeparated (A : Set V) (B : Set V) (C : Set V)) {v : V} (hvA : v ∈ A) :
    Disjoint B (D.parentFinset v) := by
  rw [Finset.disjoint_left]
  intro b hbB hbP
  let w : D.toSimpleGraphInclusive.Walk v b :=
    .cons (toSimpleGraphInclusive_adj_of_isAcyclic hD (Digraph.mem_parentFinset_iff.mp hbP)).symm
      .nil
  exact hD.dSeparated_iff_forall_not_isActiveWalk.mp hsep hvA hbB w
    (Digraph.isActiveWalk_iff.mpr ⟨Finset.disjoint_left.mp hAC hvA, Finset.disjoint_left.mp hBC hbB,
      fun k hk ↦ by dsimp only [w] at hk; rw [length_cons_nil_eq_one] at hk; omega⟩)

private lemma dSeparated_subtype_ne [DecidableEq V] {D : Digraph V} {s : V}
    {A B C : Finset V} (hsA : s ∉ A) (hsB : s ∉ B) (hsC : s ∉ C)
    (hsep : D.DSeparated (A : Set V) (B : Set V) (C : Set V)) :
    let V' := {u : V // u ≠ s}
    (D.induce {u : V | u ≠ s}).DSeparated
      ((A.attach.image fun x ↦ ⟨x.1, fun h ↦ hsA (h ▸ x.2)⟩ : Finset V') : Set V')
      ((B.attach.image fun x ↦ ⟨x.1, fun h ↦ hsB (h ▸ x.2)⟩ : Finset V') : Set V')
      ((C.attach.image fun x ↦ ⟨x.1, fun h ↦ hsC (h ▸ x.2)⟩ : Finset V') : Set V') := by
  intro V' a' ha' b' hb' p' hp'
  let hom : (D.induce {u : V | u ≠ s}).toSimpleGraphInclusive →g D.toSimpleGraphInclusive :=
    ⟨Subtype.val, fun hadj ↦ by
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
        Digraph.induce_adj] at hadj ⊢
      exact ⟨fun h ↦ hadj.1 (Subtype.ext h), hadj.2⟩⟩
  have hmem_coe : ∀ {W : Finset V} {hsW : s ∉ W} {u' : V'},
      u' ∈ ((W.attach.image fun x ↦ ⟨x.1, fun h ↦ hsW (h ▸ x.2)⟩ : Finset V') : Set V') ↔
        u'.1 ∈ (W : Set V) := fun {W hsW u'} ↦ by
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hu ↦ ⟨⟨u'.1, hu⟩, Subtype.ext rfl⟩⟩
  have hlift_reach : ∀ {x y : V'},
      ReflTransGen (D.induce {u : V | u ≠ s}).Adj x y → ReflTransGen D.Adj x.1 y.1 := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail (Digraph.induce_adj.mp hadj)
  have hg : ∀ {u w : V'}
      (q : (D.induce {u : V | u ≠ s}).toSimpleGraphInclusive.Walk u w) (i : ℕ),
      (q.map hom).getVert i = (q.getVert i).1 := by
    intro u w q
    induction q with
    | nil => intro _; rfl
    | cons _ _ ih => intro i; cases i with | zero => rfl | succ i => exact ih i
  refine hsep (hmem_coe.mp ha') (hmem_coe.mp hb') (p'.map hom) ⟨?_, hp'.2.map Subtype.val_injective⟩
  rw [Digraph.isActiveWalk_iff]
  refine ⟨fun h ↦ hp'.1.1 (hmem_coe.mpr h), fun h ↦ hp'.1.2.1 (hmem_coe.mpr h), fun k hk ↦ ?_⟩
  rw [SimpleGraph.Walk.length_map] at hk
  rw [hg p' k, hg p' (k + 1), hg p' (k + 2)]
  obtain ⟨hcol, hnon⟩ := hp'.1.2.2 k hk
  exact ⟨fun hc ↦ let ⟨c', hc', hr⟩ := hcol ⟨Digraph.induce_adj.mpr hc.1,
      Digraph.induce_adj.mpr hc.2⟩; ⟨c'.1, hmem_coe.mp hc', hlift_reach hr⟩,
    fun hnc hC ↦ hnon (fun hc ↦ hnc ⟨Digraph.induce_adj.mp hc.1, Digraph.induce_adj.mp hc.2⟩)
      (hmem_coe.mpr hC)⟩

private lemma approxImpliesWith_recursiveBasis_of_dSeparated_aux (n : ℕ) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ {D : Digraph V}, D.IsAcyclic →
      ∀ {σ : Fin (Fintype.card V) ≃ V}, D.IsTopologicalOrdering σ →
      ∀ {A B C : Finset V}, Disjoint A B → Disjoint A C → Disjoint B C →
        D.DSeparated (A : Set V) (B : Set V) (C : Set V) →
        ApproxImpliesWith (polymatroidCone V) 1 (D.recursiveBasis σ) (A, B, C) := by
  induction n with
  | zero =>
    intro V _ _ hcard D _ σ _ A B C _ _ _ _
    have _ : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    rw [Finset.eq_empty_of_isEmpty A]
    intro h hh
    rw [ciEval_empty_left, one_mul]
    exact ciSetEval_nonneg hh _
  | succ m ih =>
    intro V _ _ hcard D hD σ hσ A B C hAB hAC hBC hsep
    have hm_lt : m < Fintype.card V := by omega
    let k_last : Fin (Fintype.card V) := ⟨m, hm_lt⟩
    let top : V := σ k_last
    have hsink : D.IsSink top := isSink_topological_last hD hσ hm_lt hcard
    have hprefix_last : Digraph.prefixFinset σ k_last = Finset.univ.erase top :=
      prefixFinset_topological_last hm_lt hcard
    let V' := {u : V // u ≠ top}
    let f : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hcard' : Fintype.card V' = m := by
      rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, hcard]
      omega
    let D' : Digraph V' := D.induce {u : V | u ≠ top}
    let ι : Fin (Fintype.card V') → Fin (Fintype.card V) := fun i ↦ ⟨i.val, by omega⟩
    have hι_ne : ∀ i : Fin (Fintype.card V'), σ (ι i) ≠ top := fun i heq ↦ by
      have := congrArg Fin.val (σ.injective heq)
      dsimp only [ι, k_last] at this
      omega
    have hinv_lt : ∀ u : V', (σ.symm u.1).val < Fintype.card V' := fun u ↦ by
      have hne : σ.symm u.1 ≠ k_last := fun h ↦
        u.2 (by simpa [top] using (Equiv.symm_apply_eq σ).mp h)
      have hval : (σ.symm u.1).val ≠ m := fun h ↦ hne (Fin.ext h)
      have hlt := (σ.symm u.1).isLt
      omega
    let σ' : Fin (Fintype.card V') ≃ V' :=
      { toFun := fun i ↦ ⟨σ (ι i), hι_ne i⟩
        invFun := fun u ↦ ⟨(σ.symm u.1).val, hinv_lt u⟩
        left_inv := fun i ↦ by ext; simp [ι]
        right_inv := fun u ↦ by ext; simp [ι] }
    have hσ' : D'.IsTopologicalOrdering σ' := by
      rw [Digraph.isTopologicalOrdering_iff]
      intro i j hij hadj
      exact hσ (Fin.lt_def.mpr hij) (Digraph.induce_adj.mp hadj)
    let mapTriple : CITriple V' → CITriple V := fun t ↦ (t.1.map f, t.2.1.map f, t.2.2.map f)
    let S' : Finset (CITriple V) := (D'.recursiveBasis σ').image mapTriple
    let σ_top : CITriple V := D.recursiveTriple σ k_last
    have hmap_triple : ∀ i : Fin (Fintype.card V'),
        mapTriple (D'.recursiveTriple σ' i) = D.recursiveTriple σ (ι i) := by
      intro i
      have hpa : (D'.parentFinset (σ' i)).map f = D.parentFinset (σ (ι i)) := by
        ext u
        simp only [f, Finset.mem_map, Digraph.mem_parentFinset_iff, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨u', hu', heq⟩ ↦ heq ▸ Digraph.induce_adj.mp hu',
          fun hadj ↦ ⟨⟨u, fun heq ↦ hsink.not_adj (σ (ι i)) (heq ▸ hadj)⟩,
            Digraph.induce_adj.mpr hadj, rfl⟩⟩
      have hpref : (Digraph.prefixFinset σ' i).map f = Digraph.prefixFinset σ (ι i) := by
        ext u
        simp only [f, Finset.mem_map, Digraph.mem_prefixFinset_iff, Function.Embedding.coeFn_mk,
          Fin.lt_def]
        refine ⟨fun ⟨u', hu', heq⟩ ↦ heq ▸ hu', fun hlt ↦ ?_⟩
        have hne : u ≠ top := fun heq ↦ by
          rw [heq, Equiv.symm_apply_apply] at hlt
          dsimp only [ι, k_last] at hlt
          omega
        exact ⟨⟨u, hne⟩, hlt, rfl⟩
      simp only [mapTriple, Digraph.recursiveTriple_apply, Finset.map_singleton,
        Finset.map_sdiff, hpref, hpa]
      rfl
    have hbasis_eq : D.recursiveBasis σ = insert σ_top S' := by
      ext t
      simp only [Digraph.mem_recursiveBasis_iff, Finset.mem_insert, S', Finset.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨k, rfl⟩
        by_cases hk : k = k_last
        · exact Or.inl (hk ▸ rfl)
        · right
          have hk_lt : k.val < Fintype.card V' := by
            have hne : k.val ≠ m := fun h ↦ hk (Fin.ext h)
            have hlt := k.isLt
            omega
          refine ⟨D'.recursiveTriple σ' ⟨k.val, hk_lt⟩, ⟨⟨k.val, hk_lt⟩, rfl⟩, ?_⟩
          exact (hmap_triple ⟨k.val, hk_lt⟩).trans (by congr 1)
      · rintro (rfl | ⟨_, ⟨i, rfl⟩, rfl⟩)
        · exact ⟨k_last, rfl⟩
        · exact ⟨ι i, (hmap_triple i).symm⟩
    have htop_not_mem : σ_top ∉ S' := by
      intro hmem
      simp only [S', Finset.mem_image, Digraph.mem_recursiveBasis_iff] at hmem
      obtain ⟨_, ⟨i, rfl⟩, heq⟩ := hmem
      rw [hmap_triple i] at heq
      have h1 : ({σ (ι i)} : Finset V) = {top} := congrArg Prod.fst heq
      have h2 : ι i = k_last := σ.injective (Finset.singleton_injective h1)
      have h3 := congrArg Fin.val h2
      dsimp only [ι, k_last] at h3
      omega
    have hmap_inj : Function.Injective mapTriple := by
      intro t₁ t₂ heq
      have h1 : t₁.1.map f = t₂.1.map f := congrArg Prod.fst heq
      have h2 : t₁.2.1.map f = t₂.2.1.map f := congrArg (fun t ↦ t.2.1) heq
      have h3 : t₁.2.2.map f = t₂.2.2.map f := congrArg (fun t ↦ t.2.2) heq
      exact Prod.ext ((Finset.map_injective f) h1)
        (Prod.ext ((Finset.map_injective f) h2) ((Finset.map_injective f) h3))
    have hciEval_map : ∀ (h : Finset V → ℝ) (t : CITriple V'),
        ciEval h (mapTriple t) = ciEval (fun U : Finset V' ↦ h (U.map f)) t := by
      intro h t
      simp only [mapTriple, ciEval_apply, Finset.map_union]
    have hnotMem_step : ∀ {X Y Z : Finset V},
        top ∉ X → top ∉ Y → top ∉ Z → Disjoint X Y → Disjoint X Z → Disjoint Y Z →
        D.DSeparated (X : Set V) (Y : Set V) (Z : Set V) →
        ∀ h ∈ polymatroidCone V, ciEval h (X, Y, Z) ≤ ciSetEval h S' := by
      intro X Y Z hvX hvY hvZ hXY hXZ hYZ hsepXYZ h hh
      let liftFin : ∀ {W : Finset V}, top ∉ W → Finset V' := fun {W} hvW ↦
        W.attach.image fun x ↦ ⟨x.1, fun h ↦ hvW (h ▸ x.2)⟩
      have hlift_map : ∀ {W : Finset V} (hvW : top ∉ W), (liftFin hvW).map f = W := by
        intro W hvW
        ext u
        simp only [liftFin, f, Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨_, ⟨x, hx⟩, hxu⟩ ↦ hxu ▸ hx ▸ x.2,
          fun huW ↦ ⟨⟨u, fun h ↦ hvW (h ▸ huW)⟩, ⟨⟨u, huW⟩, rfl⟩, rfl⟩⟩
      have hdisj_lift : ∀ {U W : Finset V} (hvU : top ∉ U) (hvW : top ∉ W),
          Disjoint U W → Disjoint (liftFin hvU) (liftFin hvW) := fun hvU hvW hUW ↦ by
        rw [Finset.disjoint_left]
        intro u huU huW
        exact Finset.disjoint_left.mp hUW (hlift_map hvU ▸ Finset.mem_map_of_mem f huU)
          (hlift_map hvW ▸ Finset.mem_map_of_mem f huW)
      let h' : Finset V' → ℝ := fun U ↦ h (U.map f)
      have hh' : h' ∈ polymatroidCone V' := by
        rw [mem_polymatroidCone_iff] at hh ⊢
        refine ⟨by simp [h', hh.map_empty],
          fun U W hUW ↦ hh.mono (Finset.map_subset_map.mpr hUW),
          fun U W ↦ ?_⟩
        dsimp only [h']
        rw [Finset.map_union, Finset.map_inter]
        exact hh.submodular (U.map f) (W.map f)
      have hih := ih hcard' (hD.induce _) hσ' (hdisj_lift hvX hvY hXY) (hdisj_lift hvX hvZ hXZ)
        (hdisj_lift hvY hvZ hYZ) (dSeparated_subtype_ne hvX hvY hvZ hsepXYZ) h' hh'
      rw [one_mul] at hih
      have hlhs : ciEval h (X, Y, Z) = ciEval h' (liftFin hvX, liftFin hvY, liftFin hvZ) := by
        have htrip : (X, Y, Z) = mapTriple (liftFin hvX, liftFin hvY, liftFin hvZ) := by
          simp only [mapTriple, hlift_map]
        rw [htrip, hciEval_map h]
      have hrhs : ciSetEval h S' = ciSetEval h' (D'.recursiveBasis σ') := by
        rw [ciSetEval_def, ciSetEval_def, Finset.sum_image hmap_inj.injOn]
        exact Finset.sum_congr rfl fun t _ ↦ hciEval_map h t
      rw [hlhs, hrhs]
      exact hih
    have hcase_top_left : ∀ {X Y Z : Finset V},
        top ∈ X → Disjoint X Y → Disjoint X Z → Disjoint Y Z →
        D.DSeparated (X : Set V) (Y : Set V) (Z : Set V) →
        ∀ h ∈ polymatroidCone V, ciEval h (X, Y, Z) ≤ ciSetEval h (D.recursiveBasis σ) := by
      intro X Y Z htopX hXY hXZ hYZ hsepXYZ h hh
      have htopY : top ∉ Y := Finset.disjoint_left.mp hXY htopX
      have htopZ : top ∉ Z := Finset.disjoint_left.mp hXZ htopX
      let X₀ : Finset V := X.erase top
      have htopX₀ : top ∉ X₀ := Finset.notMem_erase top X
      have hX_eq : insert top X₀ = X := Finset.insert_erase htopX
      let Y_top : Finset V := Digraph.prefixFinset σ k_last \ D.parentFinset top
      let Z_top : Finset V := D.parentFinset top
      have hpa_sub : Z_top ⊆ Digraph.prefixFinset σ k_last := by
        intro u hu
        rw [hprefix_last, Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ u⟩
        exact hD.isLoopless.ne_of_adj (Digraph.mem_parentFinset_iff.mp hu)
      have huniv_part : ({top} : Finset V) ∪ Y_top ∪ Z_top = Finset.univ := by
        rw [Finset.union_assoc, Finset.sdiff_union_of_subset hpa_sub, hprefix_last,
          Finset.singleton_union, Finset.insert_erase (Finset.mem_univ top)]
      have hYY : Y ⊆ Y_top := by
        intro y hy
        rw [Finset.mem_sdiff, hprefix_last, Finset.mem_erase]
        refine ⟨⟨fun heq ↦ htopY (heq ▸ hy), Finset.mem_univ y⟩, fun hyP ↦ ?_⟩
        exact Finset.disjoint_left.mp (disjoint_parentFinset_of_dSeparated hD hXZ hYZ hsepXYZ htopX)
          hy hyP
      let Z' : Finset V := Z_top \ (X₀ ∪ Z)
      have htopZ' : top ∉ Z' := fun hm ↦
        hD.isLoopless.not_adj_self top (Digraph.mem_parentFinset_iff.mp (Finset.mem_sdiff.mp hm).1)
      have hX₀Y : Disjoint X₀ Y := hXY.mono_left (Finset.erase_subset top X)
      have hX₀Z : Disjoint X₀ Z := hXZ.mono_left (Finset.erase_subset top X)
      have hZ'X₀ : Disjoint Z' X₀ :=
        Finset.disjoint_sdiff.symm.mono_right Finset.subset_union_left
      have hZ'Z : Disjoint Z' Z :=
        Finset.disjoint_sdiff.symm.mono_right Finset.subset_union_right
      have hZ'Y : Disjoint Z' Y := by
        rw [Finset.disjoint_left]
        intro z hzZ' hzY
        exact (Finset.mem_sdiff.mp (hYY hzY)).2 (Finset.mem_sdiff.mp hzZ').1
      have hsep_insert :
          D.DSeparated (({top} ∪ X₀ : Finset V) : Set V) (Y : Set V) (Z : Set V) := by
        have hcoe : (({top} ∪ X₀ : Finset V) : Set V) = (X : Set V) := by
          rw [Finset.singleton_union, hX_eq]
        rwa [hcoe]
      have hsep_top : D.DSeparated ({top} : Set V) (Y : Set V) ((X₀ ∪ Z : Finset V) : Set V) := by
        have h1 := hsep_insert.symm
        rw [Finset.coe_union, Finset.coe_singleton] at h1
        have h2 := hD.isSemiGraphoid_dSeparated.weak_union h1
        rw [Set.union_comm (Z : Set V) (X₀ : Set V), ← Finset.coe_union] at h2
        exact h2.symm
      have hsep_X₀ : D.DSeparated (X₀ : Set V) (Y : Set V) (Z : Set V) := by
        refine hsep_insert.mono_left ?_
        rw [Finset.coe_union]
        exact Set.subset_union_right
      have hsep_Z' : D.DSeparated (Z' : Set V) (Y : Set V) ((X₀ ∪ Z : Finset V) : Set V) := by
        intro z hz y hy γ hγ
        have hzP : D.Adj z top :=
          Digraph.mem_parentFinset_iff.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp hz)).1
        let step : D.toSimpleGraphInclusive.Walk top z :=
          .cons (toSimpleGraphInclusive_adj_of_isAcyclic hD hzP).symm .nil
        have htop_not_XZ : top ∉ ((X₀ ∪ Z : Finset V) : Set V) := by
          simp [htopX₀, htopZ]
        exact hD.dSeparated_iff_forall_not_isActiveWalk.mp hsep_top
          (Set.mem_singleton top) hy (step.append γ)
          (Digraph.isActiveWalk_append_of_interior
            (fun k hk ↦ by dsimp only [step] at hk; rw [length_cons_nil_eq_one] at hk; omega)
            hγ.1.2.2 htop_not_XZ hγ.1.2.1 fun _ _ ↦
              ⟨fun ⟨hfwd, _⟩ ↦ (hsink.not_adj z hfwd).elim, fun _ ↦ hγ.1.1⟩)
      have hsep_comb :
          D.DSeparated ((X₀ ∪ Z' : Finset V) : Set V) (Y : Set V) (Z : Set V) := by
        have h2 := hsep_Z'.symm
        rw [Finset.coe_union] at h2 ⊢
        exact (hD.isSemiGraphoid_dSeparated.contraction hsep_X₀.symm h2).symm
      have h1_bound : ciEval h (X₀ ∪ Z', Y, Z) ≤ ciSetEval h S' :=
        hnotMem_step (Finset.notMem_union.mpr ⟨htopX₀, htopZ'⟩) htopY htopZ
          (Finset.disjoint_union_left.mpr ⟨hX₀Y, hZ'Y⟩)
          (Finset.disjoint_union_left.mpr ⟨hX₀Z, hZ'Z⟩) hYZ hsep_comb h hh
      have hZ_top_sub : Z_top ⊆ X₀ ∪ Z' ∪ Z := by
        intro z hz
        by_cases hzXZ : z ∈ X₀ ∪ Z
        · rcases Finset.mem_union.mp hzXZ with hzX₀ | hzZ
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hzX₀)
          · exact Finset.mem_union_right _ hzZ
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, hzXZ⟩))
      have h2_bound : ciEval h ({top}, Y, X₀ ∪ Z' ∪ Z) ≤ ciEval h σ_top :=
        ciEval_le_of_subset hh Finset.Subset.rfl hYY hZ_top_sub
          (huniv_part.symm ▸ Finset.subset_univ _)
      have hX_sub : X ⊆ (X₀ ∪ Z') ∪ {top} := by
        rw [← hX_eq, ← Finset.singleton_union]
        intro u hu
        rcases Finset.mem_union.mp hu with hu_top | hu_X₀
        · exact Finset.mem_union_right _ hu_top
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hu_X₀)
      have hstep1 : ciEval h (X, Y, Z) ≤ ciEval h ((X₀ ∪ Z') ∪ {top}, Y, Z) :=
        ciEval_le_of_subset hh hX_sub Finset.Subset.rfl Finset.Subset.rfl
          (Finset.subset_union_right)
      have hstep2 : ciEval h ((X₀ ∪ Z') ∪ {top}, Y, Z) =
          ciEval h (X₀ ∪ Z', Y, Z) + ciEval h ({top}, Y, X₀ ∪ Z' ∪ Z) :=
        ciEval_union_left h (X₀ ∪ Z') {top} Y Z
      rw [hbasis_eq, ciSetEval_insert h htop_not_mem]
      linarith
    intro h hh
    rw [one_mul]
    by_cases htopA : top ∈ A
    · exact hcase_top_left htopA hAB hAC hBC hsep h hh
    · by_cases htopB : top ∈ B
      · rw [ciEval_comm]
        exact hcase_top_left htopB hAB.symm hBC hAC hsep.symm h hh
      · by_cases htopC : top ∈ C
        · let C₀ : Finset V := C.erase top
          have htopC₀ : top ∉ C₀ := Finset.notMem_erase top C
          have hC_eq : insert top C₀ = C := Finset.insert_erase htopC
          have hsep_ins : D.DSeparated (A : Set V) (B : Set V)
              (insert top (C₀ : Set V)) := by
            have hcoe : insert top (C₀ : Set V) = (C : Set V) := by
              rw [← Finset.coe_insert, hC_eq]
            rwa [hcoe]
          have hsep₀ : D.DSeparated (A : Set V) (B : Set V) (C₀ : Set V) := by
            have her := hsink.dSeparated_erase_of_dSeparated htopA htopB hsep_ins
            have hsdiff : insert top (C₀ : Set V) \ {top} = (C₀ : Set V) := by
              ext u
              simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
              exact ⟨fun ⟨hor, hne⟩ ↦ hor.resolve_left hne,
                fun hu ↦ ⟨Or.inr hu, fun heq ↦ htopC₀ (heq ▸ hu)⟩⟩
            rwa [hsdiff] at her
          have hweak := hD.dSeparated_weak_transitivity htopA htopB htopC₀ hsep₀ hsep_ins
          have hAC₀ : Disjoint A C₀ := hAC.mono_right (Finset.erase_subset top C)
          have hBC₀ : Disjoint B C₀ := hBC.mono_right (Finset.erase_subset top C)
          rcases hweak with hA_top | htop_B
          · have hsep_AB : D.DSeparated (A : Set V) ((insert top B : Finset V) : Set V)
                (C₀ : Set V) := by
              rw [Finset.coe_insert]
              exact hD.isSemiGraphoid_dSeparated.contraction hA_top hsep_ins
            have hdisj_AB : Disjoint A (insert top B) :=
              Finset.disjoint_insert_right.mpr ⟨htopA, hAB⟩
            have hdisj_BC₀ : Disjoint (insert top B) C₀ :=
              Finset.disjoint_insert_left.mpr ⟨htopC₀, hBC₀⟩
            have hbound_top :
                ciEval h (A, insert top B, C₀) ≤ ciSetEval h (D.recursiveBasis σ) := by
              rw [ciEval_comm]
              exact hcase_top_left (Finset.mem_insert_self top B) hdisj_AB.symm hdisj_BC₀ hAC₀
                hsep_AB.symm h hh
            have hbound_le : ciEval h (A, B, C) ≤ ciEval h (A, insert top B, C₀) := by
              rw [← hC_eq]
              refine ciEval_le_of_subset hh Finset.Subset.rfl (Finset.subset_insert top B)
                (Finset.subset_insert top C₀) ?_
              intro u hu
              rcases Finset.mem_insert.mp hu with rfl | huC₀
              · exact Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
              · exact Finset.mem_union_right _ huC₀
            exact hbound_le.trans hbound_top
          · have hsep_AB : D.DSeparated ((insert top A : Finset V) : Set V) (B : Set V)
                (C₀ : Set V) := by
              rw [Finset.coe_insert]
              exact (hD.isSemiGraphoid_dSeparated.contraction htop_B.symm hsep_ins.symm).symm
            have hdisj_AB : Disjoint (insert top A) B :=
              Finset.disjoint_insert_left.mpr ⟨htopB, hAB⟩
            have hdisj_AC₀ : Disjoint (insert top A) C₀ :=
              Finset.disjoint_insert_left.mpr ⟨htopC₀, hAC₀⟩
            have hbound_top : ciEval h (insert top A, B, C₀) ≤ ciSetEval h (D.recursiveBasis σ) :=
              hcase_top_left (Finset.mem_insert_self top A) hdisj_AB hdisj_AC₀ hBC₀ hsep_AB h hh
            have hbound_le : ciEval h (A, B, C) ≤ ciEval h (insert top A, B, C₀) := by
              rw [← hC_eq]
              refine ciEval_le_of_subset hh (Finset.subset_insert top A) Finset.Subset.rfl
                (Finset.subset_insert top C₀) ?_
              intro u hu
              rcases Finset.mem_insert.mp hu with rfl | huC₀
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
              · exact Finset.mem_union_right _ huC₀
            exact hbound_le.trans hbound_top
        · exact (hnotMem_step htopA htopB htopC hAB hAC hBC hsep h hh).trans <| by
            rw [hbasis_eq, ciSetEval_insert h htop_not_mem]
            linarith [ciEval_nonneg hh σ_top]

/-- **d-Separation implies $1$-approximate implication from the recursive basis**: on any finite
acyclic digraph `D` with topological ordering `σ`, if pairwise disjoint `Finset`s `A, B, C`
satisfy `D.DSeparated (A : Set V) (B : Set V) (C : Set V)`, then
`ApproxImpliesWith (polymatroidCone V) 1 (D.recursiveBasis σ) (A, B, C)`. -/
theorem dSeparated_imp_approxImpliesWith_recursiveBasis [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V}
    (hσ : D.IsTopologicalOrdering σ) {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsep : D.DSeparated (A : Set V) (B : Set V) (C : Set V)) :
    ApproxImpliesWith (polymatroidCone V) 1 (D.recursiveBasis σ) (A, B, C) :=
  approxImpliesWith_recursiveBasis_of_dSeparated_aux (Fintype.card V) rfl hD hσ hAB hAC hBC hsep

/-- **Approximate implication for recursive CIs**: for any finite
acyclic digraph `D`, topological ordering `σ`, and arbitrary CI triple `τ = (A, B, C)`,
$$\Gamma_n \models_{\mathrm{EI}} \Sigma_{\mathrm{RB}} \implies \tau \quad\text{if and only if}\quad
\Gamma_n \models h(\Sigma_{\mathrm{RB}}) \ge h(\tau).$$ -/
theorem recursiveCIs_exactImplies_iff_approxImpliesWith [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V}
    (hσ : D.IsTopologicalOrdering σ) (τ : CITriple V) :
    ExactImplies (polymatroidCone V) (D.recursiveBasis σ) τ ↔
      ApproxImpliesWith (polymatroidCone V) 1 (D.recursiveBasis σ) τ := by
  rcases τ with ⟨A, B, C⟩
  refine ⟨fun himp ↦ ?_, approxImpliesWith_imp_exactImplies (Set.Subset.refl _)⟩
  have hAB : Disjoint (A \ C) (B \ C) := disjoint_sdiff_of_exactImplies_recursiveBasis himp
  have hAC : Disjoint (A \ C) C := disjoint_sdiff_self_left
  have hBC : Disjoint (B \ C) C := disjoint_sdiff_self_left
  have himp' : ExactImplies (polymatroidCone V) (D.recursiveBasis σ) (A \ C, B \ C, C) :=
    (exactImplies_sdiff_iff (polymatroidCone V) (D.recursiveBasis σ) A B C).mpr himp
  have hsep : D.DSeparated ((A \ C : Finset V) : Set V) ((B \ C : Finset V) : Set V) (C : Set V) :=
    (exactImplies_recursiveBasis_iff_dSeparated hD hσ hAB hAC hBC).mp himp'
  exact (approxImpliesWith_sdiff_iff (polymatroidCone V) 1 (D.recursiveBasis σ) A B C).mp
    (dSeparated_imp_approxImpliesWith_recursiveBasis hD hσ hAB hAC hBC hsep)

/-- **Recursive CIs admit a $1$-relaxation**: for any finite acyclic digraph `D` and topological
ordering `σ`, the class of implication queries whose antecedent set is `D.recursiveBasis σ`
admits a $1$-relaxation over `polymatroidCone V`. -/
theorem recursiveCIs_admitsRelaxation [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V}
    (hσ : D.IsTopologicalOrdering σ) :
    AdmitsRelaxation (polymatroidCone V) {p | p.1 = D.recursiveBasis σ} 1 := by
  rw [admitsRelaxation_iff]
  rintro ⟨S, τ⟩ hS
  change S = D.recursiveBasis σ at hS
  subst hS
  exact recursiveCIs_exactImplies_iff_approxImpliesWith hD hσ τ

/-- **Polymatroid bound under d-separation**: if `A, B, C` are pairwise disjoint and d-separated
given `C` in an acyclic digraph `D` with topological ordering `σ`, then
`ciEval h (A, B, C) ≤ ciSetEval h (D.recursiveBasis σ)` for every `h ∈ polymatroidCone V`. -/
theorem ciEval_le_ciSetEval_of_dSeparated [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V}
    (hσ : D.IsTopologicalOrdering σ) {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsep : D.DSeparated (A : Set V) (B : Set V) (C : Set V))
    {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V) :
    ciEval h (A, B, C) ≤ ciSetEval h (D.recursiveBasis σ) := by
  simpa only [one_mul] using
    dSeparated_imp_approxImpliesWith_recursiveBasis hD hσ hAB hAC hBC hsep h hh

/-- **Approximate d-separation error bound**: if `h ∈ polymatroidCone V` satisfies
`ciEval h t ≤ ε` for every basis triple `t ∈ D.recursiveBasis σ` (with `0 ≤ ε`), and `A, B, C`
are pairwise disjoint and d-separated given `C`, then `ciEval h (A, B, C) ≤ Fintype.card V * ε`. -/
theorem ciEval_le_card_mul_of_dSeparated [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V}
    (hσ : D.IsTopologicalOrdering σ) {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsep : D.DSeparated (A : Set V) (B : Set V) (C : Set V))
    {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V) {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ t ∈ D.recursiveBasis σ, ciEval h t ≤ ε) :
    ciEval h (A, B, C) ≤ (Fintype.card V : ℝ) * ε := by
  have h1 := ciEval_le_ciSetEval_of_dSeparated hD hσ hAB hAC hBC hsep hh
  have h2 : ciSetEval h (D.recursiveBasis σ) ≤ ((D.recursiveBasis σ).card : ℝ) * ε := by
    rw [ciSetEval_def]
    exact (Finset.sum_le_card_nsmul (D.recursiveBasis σ) (ciEval h) ε happrox).trans_eq
      (nsmul_eq_mul _ _)
  have hcard : ((D.recursiveBasis σ).card : ℝ) ≤ (Fintype.card V : ℝ) := by
    rw [Digraph.recursiveBasis_def]
    exact_mod_cast (Finset.card_image_le.trans (by simp))
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hcard hε))

end RecursiveApproximation

/-! ### Tightness of the $1$-relaxation bound (`\label{eq:tightBound}`, Section 8.1) -/

section Tightness

/-- The chain DAG $D_n$ on `Fin n` with directed arcs $u \to v$ whenever $0 < u < v$, whose
recursive basis under the natural ordering is
$\{(X_0; \emptyset \mid \emptyset)\} \cup \{(X_i; X_0 \mid X_1 \dots X_{i-1}) : 1 \le i < n\}$. -/
def tightChainDigraph (n : ℕ) : Digraph (Fin n) where
  Adj u v := 0 < u.1 ∧ u.1 < v.1

/-- Definitional unfolding of `tightChainDigraph`. -/
lemma tightChainDigraph_def (n : ℕ) :
    tightChainDigraph n = ⟨fun u v : Fin n ↦ 0 < u.1 ∧ u.1 < v.1⟩ := rfl

/-- Adjacency characterization of `tightChainDigraph n`. -/
@[simp, grind =]
theorem tightChainDigraph_adj (n : ℕ) (u v : Fin n) :
    (tightChainDigraph n).Adj u v ↔ 0 < u.1 ∧ u.1 < v.1 := Iff.rfl

/-- Canonical topological ordering `Fin (Fintype.card (Fin n)) ≃ Fin n` for `tightChainDigraph n`.
-/
def tightChainOrdering (n : ℕ) : Fin (Fintype.card (Fin n)) ≃ Fin n :=
  finCongr (Fintype.card_fin n)

/-- Definitional unfolding of `tightChainOrdering`. -/
lemma tightChainOrdering_def (n : ℕ) :
    tightChainOrdering n = finCongr (Fintype.card_fin n) := rfl

/-- Underlying natural-number index of `tightChainOrdering n k`. -/
@[simp]
lemma tightChainOrdering_apply_val (n : ℕ) (k : Fin (Fintype.card (Fin n))) :
    (tightChainOrdering n k).1 = k.1 :=
  finCongr_apply_coe (Fintype.card_fin n) k

/-- Underlying natural-number index of `(tightChainOrdering n).symm u`. -/
@[simp]
lemma tightChainOrdering_symm_apply_val (n : ℕ) (u : Fin n) :
    ((tightChainOrdering n).symm u).1 = u.1 :=
  finCongr_apply_coe (Fintype.card_fin n).symm u

/-- `tightChainDigraph n` is acyclic for every `n : ℕ`. -/
theorem isAcyclic_tightChainDigraph (n : ℕ) : (tightChainDigraph n).IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun _ _ hadj ↦ Fin.lt_def.mpr hadj.2⟩

/-- `tightChainOrdering n` is a topological ordering of `tightChainDigraph n`. -/
theorem isTopologicalOrdering_tightChainDigraph (n : ℕ) :
    (tightChainDigraph n).IsTopologicalOrdering (tightChainOrdering n) := by
  rw [Digraph.isTopologicalOrdering_iff_adj_imp_le]
  intro u v hadj
  exact Fin.le_def.mpr (by simp [le_of_lt hadj.2])

private lemma recursiveTriple_injective {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V) :
    Function.Injective (D.recursiveTriple σ) := by
  intro k₁ k₂ heq
  have h1 : ({σ k₁} : Finset V) = {σ k₂} := congrArg Prod.fst heq
  exact σ.injective (Finset.singleton_injective h1)

/-- **Exact chain-rule equality**: for every $n \ge 2$ and every set
function `h : Finset (Fin n) → ℝ`, letting $v_0 = \langle 0, \dots \rangle$ and
$\tau = (\{v_0\}, \mathrm{univ} \setminus \{v_0\}, \emptyset)$, we have
$$I_h(X_0; X_1 \dots X_{n-1}) = h(\Sigma_{\mathrm{RB}}(D_n)).$$ -/
theorem tightChainDigraph_ciEval_eq_ciSetEval (n : ℕ) (hn : 2 ≤ n)
    (h : Finset (Fin n) → ℝ) :
    let v₀ : Fin n := ⟨0, by omega⟩
    ciEval h ({v₀}, Finset.univ.erase v₀, ∅) =
      ciSetEval h ((tightChainDigraph n).recursiveBasis (tightChainOrdering n)) := by
  intro v₀
  let P : ℕ → Finset (Fin n) := fun m ↦ Finset.univ.filter fun u : Fin n ↦ 0 < u.1 ∧ u.1 < m
  let F : ℕ → Finset (Fin (Fintype.card (Fin n))) := fun m ↦ Finset.univ.filter fun k ↦ k.1 < m
  have htriple_zero : ∀ k : Fin (Fintype.card (Fin n)), k.1 = 0 →
      ciEval h ((tightChainDigraph n).recursiveTriple (tightChainOrdering n) k) = 0 := by
    intro k hk0
    have hpref : Digraph.prefixFinset (tightChainOrdering n) k = ∅ := by
      ext u
      simp only [Digraph.mem_prefixFinset_iff, Finset.notMem_empty, iff_false, Fin.lt_def,
        tightChainOrdering_symm_apply_val]
      omega
    have hpa : (tightChainDigraph n).parentFinset (tightChainOrdering n k) = ∅ := by
      ext u
      simp only [Digraph.mem_parentFinset_iff, tightChainDigraph_adj,
        tightChainOrdering_apply_val, Finset.notMem_empty, iff_false]
      omega
    rw [Digraph.recursiveTriple_apply, hpref, hpa, Finset.empty_sdiff, ciEval_empty_right]
  have htriple_pos : ∀ k : Fin (Fintype.card (Fin n)), 0 < k.1 →
      (tightChainDigraph n).recursiveTriple (tightChainOrdering n) k =
        ({tightChainOrdering n k}, {v₀}, P k.1) := by
    intro k hk_pos
    rw [Digraph.recursiveTriple_apply]
    have hpa : (tightChainDigraph n).parentFinset (tightChainOrdering n k) = P k.1 := by
      ext u
      simp only [Digraph.mem_parentFinset_iff, tightChainDigraph_adj,
        tightChainOrdering_apply_val, P, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsdiff : Digraph.prefixFinset (tightChainOrdering n) k \
        (tightChainDigraph n).parentFinset (tightChainOrdering n k) = {v₀} := by
      rw [hpa]
      ext u
      simp only [Finset.mem_sdiff, Digraph.mem_prefixFinset_iff, Fin.lt_def,
        tightChainOrdering_symm_apply_val, P, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff, v₀]
      omega
    rw [hsdiff, hpa]
  have hrec : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ciEval h ({v₀}, P m, ∅) =
        ∑ k ∈ F m, ciEval h ((tightChainDigraph n).recursiveTriple (tightChainOrdering n) k) := by
    intro m hm1 hmn
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        have hP1 : P 1 = ∅ := by
          ext u
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          omega
        rw [hP1, ciEval_empty_right]
        symm
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hklt : k.1 < 1 := (Finset.mem_filter.mp hk).2
        exact htriple_zero k (by omega)
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        let k_m : Fin (Fintype.card (Fin n)) := ⟨m, by rw [Fintype.card_fin]; omega⟩
        let v_m : Fin n := tightChainOrdering n k_m
        have hF_succ : F (m + 1) = insert k_m (F m) := by
          ext k
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, k_m]
          omega
        have hk_not : k_m ∉ F m := by simp [F, k_m]
        have hP_succ : P (m + 1) = P m ∪ {v_m} := by
          ext u
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_singleton, Fin.ext_iff, v_m, tightChainOrdering_apply_val, k_m]
          omega
        have hkm_pos : 0 < k_m.1 := hm_pos
        rw [hF_succ, Finset.sum_insert hk_not, hP_succ, ciEval_union_right h {v₀} (P m) {v_m} ∅,
          Finset.union_empty, ciEval_comm h {v₀} {v_m} (P m), htriple_pos k_m hkm_pos,
          ih hm_pos (by omega), add_comm]
  have hPn : P n = Finset.univ.erase v₀ := by
    ext u
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff, v₀, and_true]
    exact ⟨fun ⟨hpos, _⟩ ↦ Nat.ne_of_gt hpos, fun hne ↦ ⟨Nat.pos_of_ne_zero hne, u.isLt⟩⟩
  have hFn : F n = Finset.univ := by
    ext k
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_of_lt_of_eq k.isLt (Fintype.card_fin n)
  have hbasis_sum :
      ciSetEval h ((tightChainDigraph n).recursiveBasis (tightChainOrdering n)) =
        ∑ k : Fin (Fintype.card (Fin n)),
          ciEval h ((tightChainDigraph n).recursiveTriple (tightChainOrdering n) k) := by
    rw [ciSetEval_def, Digraph.recursiveBasis_def,
      Finset.sum_image (recursiveTriple_injective _ _).injOn]
  rw [← hPn, hrec n (by omega) le_rfl, hFn, hbasis_sum]

/-- **Exact implication on `tightChainDigraph n`**: for every $n \ge 2$,
`ExactImplies (polymatroidCone (Fin n))` holds from
`(tightChainDigraph n).recursiveBasis (tightChainOrdering n)` to
`({v₀}, Finset.univ.erase v₀, ∅)`. -/
theorem tightChainDigraph_exactImplies (n : ℕ) (hn : 2 ≤ n) :
    let v₀ : Fin n := ⟨0, by omega⟩
    ExactImplies (polymatroidCone (Fin n))
      ((tightChainDigraph n).recursiveBasis (tightChainOrdering n))
      ({v₀}, Finset.univ.erase v₀, ∅) := by
  intro v₀ h _ hS
  rw [tightChainDigraph_ciEval_eq_ciSetEval n hn h, hS]

/-- Joint probability mass function $p \in \mathrm{PMF}(\mathrm{Fin}\,n \to \mathrm{Bool})$
for tightness of the $1$-relaxation bound: $X_0$ is a fair coin, $X_1 = X_0$, and $X_i = 0$
for all $i \ge 2$. -/
def tightChainWitnessPMF (n : ℕ) : PMF (Fin n → Bool) :=
  (PMF.uniformFintype Bool).map (fun b (i : Fin n) ↦ if i.1 ≤ 1 then b else false)

/-- Definitional unfolding of `tightChainWitnessPMF`. -/
lemma tightChainWitnessPMF_def (n : ℕ) :
    tightChainWitnessPMF n =
      (PMF.uniformFintype Bool).map (fun b (i : Fin n) ↦ if i.1 ≤ 1 then b else false) := rfl

private lemma pmfSubsetEntropyBase_tightChainWitnessPMF_eq_one (n : ℕ)
    {S : Finset (Fin n)} {j : Fin n} (hjS : j ∈ S) (hj1 : j.1 ≤ 1) :
    pmfSubsetEntropyBase (tightChainWitnessPMF n) S = 1 := by
  let rep : Bool → (Fin n → Bool) := fun b i ↦ if i.1 ≤ 1 then b else false
  have hinj : Function.Injective (S.restrict ∘ rep) := by
    intro b₁ b₂ heq
    have hval := congrFun heq ⟨j, hjS⟩
    dsimp only [Function.comp_apply, Finset.restrict, rep] at hval
    split_ifs at hval
    exact hval
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [pmfSubsetEntropyBase_eq_pmfEntropyBase, tightChainWitnessPMF_def, PMF.map_comp,
    InformationTheory.pmfEntropyBase_def, ← InformationTheory.pmfShannonEntropyReal_def,
    InformationTheory.pmfShannonEntropyReal_map_of_injective _ hinj,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl,
    Fintype.card_bool]
  simp only [Nat.cast_ofNat]
  exact div_self hlog2

/-- Under `tightChainWitnessPMF n` ($n \ge 2$), the target mutual information
$I_{p,2}(X_0; X_1 \dots X_{n-1})$ equals $1$. -/
theorem tightChainWitnessPMF_ciEval_eq_one (n : ℕ) (hn : 2 ≤ n) :
    let v₀ : Fin n := ⟨0, by omega⟩
    ciEval (pmfSubsetEntropyBase (tightChainWitnessPMF n)) ({v₀}, Finset.univ.erase v₀, ∅) = 1 := by
  intro v₀
  let v₁ : Fin n := ⟨1, by omega⟩
  have hv₁_mem : v₁ ∈ Finset.univ.erase v₀ ∪ ∅ := by
    rw [Finset.union_empty, Finset.mem_erase]
    exact ⟨fun heq ↦ by have := congrArg Fin.val heq; dsimp [v₁, v₀] at this; omega,
      Finset.mem_univ v₁⟩
  have h1 : pmfSubsetEntropyBase (tightChainWitnessPMF n) ({v₀} ∪ ∅) = 1 :=
    pmfSubsetEntropyBase_tightChainWitnessPMF_eq_one n
      (Finset.mem_union_left _ (Finset.mem_singleton_self v₀)) (by simp [v₀])
  have h2 : pmfSubsetEntropyBase (tightChainWitnessPMF n) (Finset.univ.erase v₀ ∪ ∅) = 1 :=
    pmfSubsetEntropyBase_tightChainWitnessPMF_eq_one n hv₁_mem (by simp [v₁])
  have h3 : pmfSubsetEntropyBase (tightChainWitnessPMF n) ({v₀} ∪ Finset.univ.erase v₀ ∪ ∅) = 1 :=
    pmfSubsetEntropyBase_tightChainWitnessPMF_eq_one n
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self v₀)))
      (by simp [v₀])
  rw [ciEval_apply, h1, h2, h3, pmfSubsetEntropyBase_empty]
  ring

/-- **Sharpness of $\lambda = 1$ for recursive CIs**:
for every $n \ge 2$ and every $\lambda < 1$, `tightChainDigraph n` and target
$\tau = (\{v_0\}, \mathrm{univ} \setminus \{v_0\}, \emptyset)$ fail $\lambda$-approximate
implication over `polymatroidCone (Fin n)`. -/
theorem tightChainDigraph_not_approxImpliesWith (n : ℕ) (hn : 2 ≤ n) {lam : ℝ} (hlam : lam < 1) :
    let v₀ : Fin n := ⟨0, by omega⟩
    ¬ ApproxImpliesWith (polymatroidCone (Fin n)) lam
        ((tightChainDigraph n).recursiveBasis (tightChainOrdering n))
        ({v₀}, Finset.univ.erase v₀, ∅) := by
  intro v₀ happrox
  let p := tightChainWitnessPMF n
  let h := pmfSubsetEntropyBase p
  have hh : h ∈ polymatroidCone (Fin n) := pmfSubsetEntropyBase_mem_polymatroidCone p
  have hle := happrox h hh
  have hτ : ciEval h ({v₀}, Finset.univ.erase v₀, ∅) = 1 :=
    tightChainWitnessPMF_ciEval_eq_one n hn
  have hS : ciSetEval h ((tightChainDigraph n).recursiveBasis (tightChainOrdering n)) = 1 := by
    rw [← tightChainDigraph_ciEval_eq_ciSetEval n hn h, hτ]
  rw [hτ, hS, mul_one] at hle
  linarith

end Tightness

end Papers.arxiv_2310_13942

end
