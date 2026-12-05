module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Gao, Hong Liu, "Many
   Hamiltonian subsets in large graphs with given density", arXiv:2301.07467
   (arXiv:2301.07467v2), https://arxiv.org/abs/2301.07467,
   DOI: https://doi.org/10.1017/s0963548323000317. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2301_07467.Defs

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Concluding Remarks: Odd-$d$ Extremal Question, Equality Constructions, and Matchings
(`arXiv:2301.07467v2`)

This module formalizes under standard Lean axioms all definitions, extremal equality constructions,
and parity comparisons from Section 6 (`\label{sec:conc}`, `main.tex`, `arXiv:2301.07467v2`, lines
798–811) of Stijn Cambie, Jun Gao, and Hong Liu, *Many Hamiltonian subsets in large graphs with
given density* (`arXiv:2301.07467v2`):

1. **Universe-polymorphic odd-$d$ Komlós extension question and $2 h(K_{d+1})$ identity**:
   `KomlosOddExtensionQuestion`, universe-invariance `komlosOddExtensionQuestion_iff_u0`, and the
   exact closed form $2 h(K_{d+1}) = 2^{d+2} - d^2 - 3d - 4$
   (`two_mul_hamiltonianSubsetCount_top_succ`).
2. **Disjoint union $2 K_{d+1}$**:
   general additivity `hamiltonianSubsetCount_sum` on `SimpleGraph.sum` (`G₁ ⊕g G₂`) and exact
   equality $h(2 K_{d+1}) = 2 h(K_{d+1})$ (`hamiltonianSubsetCount_two_cliques`).
3. **Vertex-amalgamated cliques $K_{d+1} \star K_{d+1}$**:
   `cliqueStar`, minimum-degree bound $\delta(K_{d+1} \star K_{d+1}) \ge d$, non-isomorphism to
   $K_{d+1}$ for $d \ge 1$, and exact equality $h(K_{d+1} \star K_{d+1}) = 2 h(K_{d+1})$
   (`hamiltonianSubsetCount_cliqueStar`).
4. **Complete bipartite graph $K_{3,3}$ at $d = 3$**:
   $3$-regularity, non-isomorphism to $K_4$, and exact equality $h(K_{3,3}) = 2 h(K_4) = 10$
   (`hamiltonianSubsetCount_completeBipartiteGraph_three`).
5. **Complete graphs minus matchings (odd-$d$ maximum matching vs. even-$d$ cocktail party)**:
   - Master matching-deletion identity `hamiltonianSubsetCount_top_sdiff_matching_add_eq` for
     `(⊤ : SimpleGraph V) \ M.spanningCoe` for any matching `M.IsMatching`.
   - Even-$d$ formulas and strict inequality $h(K_{d+2} \setminus M) = 2^{d+2} - d^2 - \frac{7}{2}d
     - 4 < 2 h(K_{d+1})$ on canonical `SimpleGraph.cocktailPartyGraph`
     (`hamiltonianSubsetCount_cocktailPartyGraph_real`,
     `hamiltonianSubsetCount_cocktailPartyGraph_lt_two_mul_top`,
     `exists_even_minDegree_hamiltonianSubsetCount_lt_two_mul_top`).
   - Odd-$d$ source erratum disproof `not_exists_isPerfectMatching_completeGraph_succ_succ_of_odd`
     (for odd $d$, $d + 2$ is odd so $K_{d+2}$ has no perfect matching) paired with the sharp
     maximum-matching equality $h(K_{d+2} \setminus M) = 2 h(K_{d+1})$ when $M$ is a near-perfect
     matching covering $d + 1$ vertices (`hamiltonianSubsetCount_top_sdiff_maxMatching_eq_two_mul`,
     `exists_maxMatching_completeGraph_succ_succ_of_odd`).

## Main declarations

- `Papers.«arxiv-2301.07467».KomlosOddExtensionQuestion`,
  `Papers.«arxiv-2301.07467».komlosOddExtensionQuestion_iff_u0`,
  `Papers.«arxiv-2301.07467».two_mul_hamiltonianSubsetCount_top_succ`
- `Papers.«arxiv-2301.07467».hamiltonianSubsetCount_sum`,
  `Papers.«arxiv-2301.07467».hamiltonianSubsetCount_two_cliques`
- `Papers.«arxiv-2301.07467».cliqueStar`,
  `Papers.«arxiv-2301.07467».hamiltonianSubsetCount_cliqueStar`
- `Papers.«arxiv-2301.07467».hamiltonianSubsetCount_completeBipartiteGraph_three`
- `Papers.«arxiv-2301.07467».hamiltonianSubsetCount_top_sdiff_matching_add_eq`,
  `Papers.«arxiv-2301.07467».not_exists_isPerfectMatching_completeGraph_succ_succ_of_odd`,
  `Papers.«arxiv-2301.07467».hamiltonianSubsetCount_top_sdiff_maxMatching_eq_two_mul`,
  `Papers.«arxiv-2301.07467».exists_maxMatching_completeGraph_succ_succ_of_odd`
- `Papers.«arxiv-2301.07467».hamiltonianSubsetCount_cocktailPartyGraph_real`,
  `Papers.«arxiv-2301.07467».hamiltonianSubsetCount_cocktailPartyGraph_lt_two_mul_top`,
  `Papers.«arxiv-2301.07467».exists_even_minDegree_hamiltonianSubsetCount_lt_two_mul_top`

## Source correspondence

- Section 6 (`main.tex`, `arXiv:2301.07467v2`, lines 802–806, Problem 6.1):
  `KomlosOddExtensionQuestion`.
- Section 6 (`main.tex`, `arXiv:2301.07467v2`, lines 808–809, odd-$d$ equality constructions):
  `hamiltonianSubsetCount_two_cliques`, `hamiltonianSubsetCount_cliqueStar`,
  `hamiltonianSubsetCount_completeBipartiteGraph_three`,
  `hamiltonianSubsetCount_top_sdiff_maxMatching_eq_two_mul`,
  `exists_maxMatching_completeGraph_succ_succ_of_odd`.
- Section 6 (`main.tex`, `arXiv:2301.07467v2`, lines 809–810, even-$d$ cocktail-party formula):
  `two_mul_hamiltonianSubsetCount_top_succ`, `hamiltonianSubsetCount_cocktailPartyGraph_real`,
  `hamiltonianSubsetCount_cocktailPartyGraph_lt_two_mul_top`,
  `exists_even_minDegree_hamiltonianSubsetCount_lt_two_mul_top`.
-/

public section

open Finset Function SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2301_07467

/-! ### 1. Odd-$d$ Extremal Question and Twice-$h(K_{d+1})$ Closed Form -/

section OddExtensionQuestion

/-- Open question of Cambie, Gao, and Liu extending Komlós's conjecture for odd minimum degree:
whether for every odd integer $d \ge 3$ and every nonempty finite simple graph $G$ not isomorphic
to $K_{d + 1}$ with minimum degree at least $d$, $h(G) \ge 2 h(K_{d + 1})$. -/
def KomlosOddExtensionQuestion.{u} : Prop :=
  ∀ ⦃d : ℕ⦄, Odd d ∧ 3 ≤ d →
    ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsEmpty (G ≃g (⊤ : SimpleGraph (Fin (d + 1)))) →
      (∀ v : V, d ≤ G.degree v) →
      2 * hamiltonianSubsetCount (⊤ : SimpleGraph (Fin (d + 1))) ≤ hamiltonianSubsetCount G

/-- Definitional unfolding of `KomlosOddExtensionQuestion`. -/
theorem komlosOddExtensionQuestion_def.{u} :
    KomlosOddExtensionQuestion.{u} =
      (∀ ⦃d : ℕ⦄, Odd d ∧ 3 ≤ d →
        ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
          IsEmpty (G ≃g (⊤ : SimpleGraph (Fin (d + 1)))) →
          (∀ v : V, d ≤ G.degree v) →
          2 * hamiltonianSubsetCount (⊤ : SimpleGraph (Fin (d + 1))) ≤ hamiltonianSubsetCount G) :=
  by rfl

/-- Logical characterization of `KomlosOddExtensionQuestion`. -/
@[grind =]
theorem komlosOddExtensionQuestion_iff.{u} :
    KomlosOddExtensionQuestion.{u} ↔
      ∀ ⦃d : ℕ⦄, Odd d ∧ 3 ≤ d →
        ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
          IsEmpty (G ≃g (⊤ : SimpleGraph (Fin (d + 1)))) →
          (∀ v : V, d ≤ G.degree v) →
          2 * hamiltonianSubsetCount (⊤ : SimpleGraph (Fin (d + 1))) ≤ hamiltonianSubsetCount G :=
  Iff.rfl

/-- Graph isomorphisms preserve `hamiltonianSubsetCount`. -/
theorem Iso.hamiltonianSubsetCount_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    hamiltonianSubsetCount G = hamiltonianSubsetCount H :=
  le_antisymm (hamiltonianSubsetCount_le_of_copy e.toCopy)
    (hamiltonianSubsetCount_le_of_copy e.symm.toCopy)

/-- Universe invariance of `KomlosOddExtensionQuestion`: truth in `Type u` is equivalent to truth
in `Type 0`. -/
theorem komlosOddExtensionQuestion_iff_u0.{u} :
    KomlosOddExtensionQuestion.{u} ↔ KomlosOddExtensionQuestion.{0} := by
  refine ⟨fun hQ d hd {V} _ _ G _ hiso hdeg ↦ ?_, fun hQ d hd {V} _ _ G _ hiso hdeg ↦ ?_⟩
  · let e : V ≃ ULift.{u} V := Equiv.ulift.symm
    have : Nonempty (ULift.{u} V) := ⟨e (Classical.arbitrary V)⟩
    let G' : SimpleGraph (ULift.{u} V) :=
      { Adj := fun x y ↦ G.Adj x.down y.down
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun x h ↦ G.loopless.irrefl x.down h⟩ }
    let instDec : DecidableRel G'.Adj :=
      fun x y ↦ inferInstanceAs (Decidable (G.Adj x.down y.down))
    let iso : G ≃g G' := { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hiso' : IsEmpty (G' ≃g (⊤ : SimpleGraph (Fin (d + 1)))) :=
      ⟨fun f ↦ hiso.false (iso.trans f)⟩
    have hdeg' : ∀ x : ULift.{u} V, d ≤ @SimpleGraph.degree _ G' x _ := fun x ↦ by
      have heq : G.degree x.down = @SimpleGraph.degree _ G' x _ := by
        rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
        exact Finset.card_bij (fun w _ ↦ e w)
          (fun w hw ↦ (G'.mem_neighborFinset _ _).mpr
            (by simpa [G', e] using (G.mem_neighborFinset _ _).mp hw))
          (fun _ _ _ _ h ↦ e.injective h)
          (fun y hy ↦ ⟨y.down, (G.mem_neighborFinset _ _).mpr
            (by simpa [G', e] using (G'.mem_neighborFinset _ _).mp hy), rfl⟩)
      exact heq ▸ hdeg x.down
    exact Iso.hamiltonianSubsetCount_eq iso.symm ▸
      @hQ d hd (ULift.{u} V) _ _ G' instDec hiso' hdeg'
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    have : Nonempty (Fin (Fintype.card V)) := ⟨e (Classical.arbitrary V)⟩
    let G' : SimpleGraph (Fin (Fintype.card V)) :=
      { Adj := fun x y ↦ G.Adj (e.symm x) (e.symm y)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun x h ↦ G.loopless.irrefl (e.symm x) h⟩ }
    let instDec : DecidableRel G'.Adj :=
      fun x y ↦ inferInstanceAs (Decidable (G.Adj (e.symm x) (e.symm y)))
    let iso : G ≃g G' := { toEquiv := e, map_rel_iff' := fun {a b} ↦ by simp [G'] }
    have hiso' : IsEmpty (G' ≃g (⊤ : SimpleGraph (Fin (d + 1)))) :=
      ⟨fun f ↦ hiso.false (iso.trans f)⟩
    have hdeg' : ∀ x : Fin (Fintype.card V), d ≤ @SimpleGraph.degree _ G' x _ := fun x ↦ by
      have heq : G.degree (e.symm x) = @SimpleGraph.degree _ G' x _ := by
        rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
        exact Finset.card_bij (fun w _ ↦ e w)
          (fun w hw ↦ (G'.mem_neighborFinset _ _).mpr
            (by simpa [G'] using (G.mem_neighborFinset _ _).mp hw))
          (fun _ _ _ _ h ↦ e.injective h)
          (fun y hy ↦ ⟨e.symm y, (G.mem_neighborFinset _ _).mpr
            (by simpa [G'] using (G'.mem_neighborFinset _ _).mp hy), e.apply_symm_apply y⟩)
      exact heq ▸ hdeg (e.symm x)
    exact Iso.hamiltonianSubsetCount_eq iso.symm ▸
      @hQ d hd (Fin (Fintype.card V)) _ _ G' instDec hiso' hdeg'

private lemma one_add_self_add_choose_two_le_two_pow :
    ∀ n : ℕ, 1 + n + n.choose 2 ≤ 2 ^ n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
      have ih := one_add_self_add_choose_two_le_two_pow (n + 1)
      have hc : (n + 2).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 :=
        Nat.choose_succ_succ (n + 1) 1
      rw [Nat.choose_one_right] at hc
      have hlt : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      have hpow : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by ring
      omega

/-- Exact natural-number additive identity for twice $h(K_{d + 1})$:
$2 h(K_{d + 1}) + (d^2 + 3d + 4) = 2^{d + 2}$. -/
theorem two_mul_hamiltonianSubsetCount_top_succ_add_eq (d : ℕ) :
    2 * hamiltonianSubsetCount (⊤ : SimpleGraph (Fin (d + 1))) + (d ^ 2 + 3 * d + 4) =
      2 ^ (d + 2) := by
  have htop := hamiltonianSubsetCount_top (V := Fin (d + 1))
  rw [Fintype.card_fin] at htop
  have hle := one_add_self_add_choose_two_le_two_pow (d + 1)
  have hc2 : 2 * (d + 1).choose 2 = d ^ 2 + d := by
    calc 2 * (d + 1).choose 2
        = (d + 1) * d := by
            rw [Nat.choose_two_right]
            exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (d + 1)).two_dvd
      _ = d ^ 2 + d := by ring
  have hpow : 2 * 2 ^ (d + 1) = 2 ^ (d + 2) := by ring
  omega

/-- Exact real-number formula for twice the Hamiltonian-subset count of $K_{d + 1}$:
$$2 h(K_{d + 1}) = 2^{d + 2} - d^2 - 3d - 4.$$ -/
theorem two_mul_hamiltonianSubsetCount_top_succ (d : ℕ) :
    (2 * (hamiltonianSubsetCount (⊤ : SimpleGraph (Fin (d + 1))) : ℝ)) =
      (2 : ℝ) ^ (d + 2) - (d : ℝ) ^ 2 - 3 * (d : ℝ) - 4 := by
  have hnat := two_mul_hamiltonianSubsetCount_top_succ_add_eq d
  have hcast : ((2 * hamiltonianSubsetCount (⊤ : SimpleGraph (Fin (d + 1))) +
      (d ^ 2 + 3 * d + 4) : ℕ) : ℝ) = ((2 ^ (d + 2) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hcast
  linarith

end OddExtensionQuestion

/-! ### 2. Equality Case 1: Disjoint Union $2 K_{d+1}$ (`SimpleGraph.sum`) -/

section DisjointUnionCliques

private lemma reachable_of_mem_support {V : Type*} {G : SimpleGraph V} :
    ∀ {u v w : V} (p : G.Walk u v), w ∈ p.support → G.Reachable u w
  | _, _, _, .nil, hw => by
      rw [Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ Reachable.rfl
  | _, _, _, .cons hadj q, hw => by
      rw [Walk.support_cons, List.mem_cons] at hw
      exact hw.elim (fun h ↦ h ▸ Reachable.rfl)
        (fun hq ↦ hadj.reachable.trans (reachable_of_mem_support q hq))

/-- Additivity of `hamiltonianSubsetCount` under disjoint graph sums `G₁ ⊕g G₂`. -/
theorem hamiltonianSubsetCount_sum {V W : Type*} [Fintype V] [Fintype W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    hamiltonianSubsetCount (G₁ ⊕g G₂) = hamiltonianSubsetCount G₁ + hamiltonianSubsetCount G₂ := by
  classical
  let inlSet : Finset V ↪ Finset (V ⊕ W) :=
    ⟨fun A ↦ A.map Embedding.inl, fun A₁ A₂ h ↦ by
      ext x; simpa using congrArg (Sum.inl x ∈ ·) h⟩
  let inrSet : Finset W ↪ Finset (V ⊕ W) :=
    ⟨fun B ↦ B.map Embedding.inr, fun B₁ B₂ h ↦ by
      ext y; simpa using congrArg (Sum.inr y ∈ ·) h⟩
  have hdecomp : hamiltonianSubsets (G₁ ⊕g G₂) =
      (hamiltonianSubsets G₁).map inlSet ∪ (hamiltonianSubsets G₂).map inrSet := by
    ext A
    simp only [Finset.mem_union, Finset.mem_map, mem_hamiltonianSubsets_iff, inlSet, inrSet]
    refine ⟨fun hA ↦ ?_, ?_⟩
    · obtain ⟨u₀, p, hp, hmem⟩ := id hA
      cases u₀ with
      | inl x₀ =>
        have hno_inr : ∀ y : W, Sum.inr y ∉ A := fun y hy ↦
          SimpleGraph.not_reachable_sum_inl_inr x₀ y
            (reachable_of_mem_support p (List.mem_of_mem_tail ((hmem _).mpr hy)))
        let A₁ : Finset V := Finset.univ.filter fun x ↦ Sum.inl x ∈ A
        have hA_eq : A₁.map Function.Embedding.inl = A := by
          ext z; cases z with
          | inl x => simp [A₁]
          | inr y => simp [hno_inr y]
        refine Or.inl ⟨A₁, ?_, hA_eq⟩
        exact (isHamiltonianSubset_map_embedding_iff
          (SimpleGraph.Embedding.sumInl (G := G₁) (H := G₂))).mp (hA_eq.symm ▸ hA)
      | inr y₀ =>
        have hno_inl : ∀ x : V, Sum.inl x ∉ A := fun x hx ↦
          SimpleGraph.not_reachable_sum_inl_inr x y₀
            ((reachable_of_mem_support p (List.mem_of_mem_tail ((hmem _).mpr hx))).symm)
        let B₁ : Finset W := Finset.univ.filter fun y ↦ Sum.inr y ∈ A
        have hA_eq : B₁.map Function.Embedding.inr = A := by
          ext z; cases z with
          | inl x => simp [hno_inl x]
          | inr y => simp [B₁]
        refine Or.inr ⟨B₁, ?_, hA_eq⟩
        exact (isHamiltonianSubset_map_embedding_iff
          (SimpleGraph.Embedding.sumInr (G := G₁) (H := G₂))).mp (hA_eq.symm ▸ hA)
    · rintro (⟨A₁, hA₁, rfl⟩ | ⟨B₁, hB₁, rfl⟩)
      · exact hA₁.map_embedding SimpleGraph.Embedding.sumInl
      · exact hB₁.map_embedding SimpleGraph.Embedding.sumInr
  have hdisj : Disjoint ((hamiltonianSubsets G₁).map inlSet)
      ((hamiltonianSubsets G₂).map inrSet) :=
    Finset.disjoint_left.mpr fun A hL hR ↦ by
      obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_map.mp hL
      obtain ⟨B₁, _, heq⟩ := Finset.mem_map.mp hR
      obtain ⟨x, hx⟩ := (mem_hamiltonianSubsets_iff.mp hA₁).nonempty
      have heq' : A₁.map Function.Embedding.inl = B₁.map Function.Embedding.inr := heq.symm
      have hmem : Sum.inl x ∈ B₁.map Function.Embedding.inr :=
        heq' ▸ Finset.mem_map_of_mem _ hx
      simp at hmem
  rw [hamiltonianSubsetCount_def, hdecomp, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_map, ← hamiltonianSubsetCount_def, ← hamiltonianSubsetCount_def]

/-- Exact extremal equality for the disjoint union $2 K_{d+1}$: for every $d : \mathbb{N}$,
`(⊤ : SimpleGraph (Fin (d + 1))) ⊕g (⊤ : SimpleGraph (Fin (d + 1)))` is $d$-regular, not isomorphic
to $K_{d+1}$, and satisfies $h(2 K_{d+1}) = 2 h(K_{d+1})$. -/
theorem hamiltonianSubsetCount_two_cliques (d : ℕ) :
    let G := (⊤ : SimpleGraph (Fin (d + 1))) ⊕g (⊤ : SimpleGraph (Fin (d + 1)))
    G.IsRegularOfDegree d ∧
      IsEmpty (G ≃g (⊤ : SimpleGraph (Fin (d + 1)))) ∧
      hamiltonianSubsetCount G = 2 * hamiltonianSubsetCount (⊤ : SimpleGraph (Fin (d + 1))) := by
  intro G
  refine ⟨?_, ?_, ?_⟩
  · rintro (a | a) <;>
      simp [G, SimpleGraph.degree, SimpleGraph.neighborFinset, SimpleGraph.neighborSet_sum_inl,
        SimpleGraph.neighborSet_sum_inr, Set.toFinset_image,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_compl, Fintype.card_fin]
  · exact ⟨fun e ↦ by
      have hc := Fintype.card_congr e.toEquiv
      simp only [Fintype.card_sum, Fintype.card_fin] at hc; omega⟩
  · rw [hamiltonianSubsetCount_sum, two_mul]

end DisjointUnionCliques

/-! ### 3. Equality Case 2: Vertex-Amalgamated Cliques $K_{d+1} \star K_{d+1}$ (`cliqueStar`) -/

section CliqueStar

/-- The union $K_{d+1} \star K_{d+1}$ of two $(d + 1)$-cliques sharing a single cut-vertex `none`
on `Option (Fin d ⊕ Fin d)` ($2d + 1$ vertices). -/
def cliqueStar (d : ℕ) : SimpleGraph (Option (Fin d ⊕ Fin d)) where
  Adj x y := match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some (Sum.inl a), some (Sum.inl b) => a ≠ b
    | some (Sum.inr a), some (Sum.inr b) => a ≠ b
    | some (Sum.inl _), some (Sum.inr _) => False
    | some (Sum.inr _), some (Sum.inl _) => False
  symm := ⟨fun x y h ↦ by
    rcases x with _ | (a | a) <;> rcases y with _ | (b | b) <;> simp_all [ne_comm]⟩
  loopless := ⟨fun x h ↦ by rcases x with _ | (a | a) <;> simp_all⟩

/-- Definitional expansion of `cliqueStar`. -/
theorem cliqueStar_def (d : ℕ) :
    cliqueStar d =
      { Adj := fun x y ↦ match x, y with
          | none, none => False
          | none, some _ => True
          | some _, none => True
          | some (Sum.inl a), some (Sum.inl b) => a ≠ b
          | some (Sum.inr a), some (Sum.inr b) => a ≠ b
          | some (Sum.inl _), some (Sum.inr _) => False
          | some (Sum.inr _), some (Sum.inl _) => False
        symm := ⟨fun x y h ↦ by
          rcases x with _ | (a | a) <;> rcases y with _ | (b | b) <;> simp_all [ne_comm]⟩
        loopless := ⟨fun x h ↦ by rcases x with _ | (a | a) <;> simp_all⟩ } := by rfl

/-- Adjacency characterization for `cliqueStar`. -/
@[simp, grind =]
theorem cliqueStar_adj (d : ℕ) (x y : Option (Fin d ⊕ Fin d)) :
    (cliqueStar d).Adj x y ↔
      match x, y with
      | none, none => False
      | none, some _ => True
      | some _, none => True
      | some (Sum.inl a), some (Sum.inl b) => a ≠ b
      | some (Sum.inr a), some (Sum.inr b) => a ≠ b
      | some (Sum.inl _), some (Sum.inr _) => False
      | some (Sum.inr _), some (Sum.inl _) => False := by rfl

/-- Decidable adjacency instance for `cliqueStar d`. -/
instance instDecidableRelCliqueStarAdj (d : ℕ) : DecidableRel (cliqueStar d).Adj :=
  fun x y ↦ by
    rw [cliqueStar_adj]
    rcases x with _ | (a | a) <;> rcases y with _ | (b | b) <;> infer_instance

/-- Every vertex of `cliqueStar d` has degree at least `d` (`none` has degree `2d`, and every other
vertex has degree `d`). -/
theorem degree_ge_of_cliqueStar (d : ℕ) (v : Option (Fin d ⊕ Fin d)) :
    d ≤ (cliqueStar d).degree v := by
  rw [← (cliqueStar d).card_neighborFinset_eq_degree]
  rcases v with _ | (a | a)
  · have hnb : (cliqueStar d).neighborFinset none = Finset.univ.erase none := by
      ext z; rcases z with _ | (b | b) <;> simp
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  · have hnb : (cliqueStar d).neighborFinset (some (Sum.inl a)) =
        insert none ((Finset.univ.erase a).image fun b ↦ some (Sum.inl b)) := by
      ext z; rcases z with _ | (b | b) <;> simp [eq_comm]
    rw [hnb, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  · have hnb : (cliqueStar d).neighborFinset (some (Sum.inr a)) =
        insert none ((Finset.univ.erase a).image fun b ↦ some (Sum.inr b)) := by
      ext z; rcases z with _ | (b | b) <;> simp [eq_comm]
    rw [hnb, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega

/-- For $d \ge 1$, `cliqueStar d` has $2d + 1 > d + 1$ vertices and is not isomorphic to
$K_{d+1}$. -/
theorem isEmpty_iso_cliqueStar_top {d : ℕ} (hd : 1 ≤ d) :
    IsEmpty (cliqueStar d ≃g (⊤ : SimpleGraph (Fin (d + 1)))) :=
  ⟨fun e ↦ by
    have hc := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at hc; omega⟩

private def cliqueStarInlEmb (d : ℕ) : (⊤ : SimpleGraph (Fin (d + 1))) ↪g cliqueStar d where
  toFun := Fin.cases none (fun i ↦ some (Sum.inl i))
  inj' a b h := by
    cases a using Fin.cases with
    | zero => cases b using Fin.cases with | zero => rfl | succ j => simp at h
    | succ i =>
      cases b using Fin.cases with
      | zero => simp at h
      | succ j => exact congrArg Fin.succ (Sum.inl.inj (Option.some.inj h))
  map_rel_iff' {a b} := by
    change (cliqueStar d).Adj (Fin.cases none (fun i ↦ some (Sum.inl i)) a)
      (Fin.cases none (fun i ↦ some (Sum.inl i)) b) ↔ a ≠ b
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => simp
      | succ j => simp [(Fin.succ_ne_zero j).symm]
    | succ i =>
      cases b using Fin.cases with
      | zero => simp [Fin.succ_ne_zero]
      | succ j => simp [Fin.succ_inj]

@[simp]
private lemma cliqueStarInlEmb_zero (d : ℕ) : cliqueStarInlEmb d 0 = none := rfl

@[simp]
private lemma cliqueStarInlEmb_succ (d : ℕ) (i : Fin d) :
    cliqueStarInlEmb d i.succ = some (Sum.inl i) := rfl

private def cliqueStarInrEmb (d : ℕ) : (⊤ : SimpleGraph (Fin (d + 1))) ↪g cliqueStar d where
  toFun := Fin.cases none (fun i ↦ some (Sum.inr i))
  inj' a b h := by
    cases a using Fin.cases with
    | zero => cases b using Fin.cases with | zero => rfl | succ j => simp at h
    | succ i =>
      cases b using Fin.cases with
      | zero => simp at h
      | succ j => exact congrArg Fin.succ (Sum.inr.inj (Option.some.inj h))
  map_rel_iff' {a b} := by
    change (cliqueStar d).Adj (Fin.cases none (fun i ↦ some (Sum.inr i)) a)
      (Fin.cases none (fun i ↦ some (Sum.inr i)) b) ↔ a ≠ b
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => simp
      | succ j => simp [(Fin.succ_ne_zero j).symm]
    | succ i =>
      cases b using Fin.cases with
      | zero => simp [Fin.succ_ne_zero]
      | succ j => simp [Fin.succ_inj]

@[simp]
private lemma cliqueStarInrEmb_zero (d : ℕ) : cliqueStarInrEmb d 0 = none := rfl

@[simp]
private lemma cliqueStarInrEmb_succ (d : ℕ) (i : Fin d) :
    cliqueStarInrEmb d i.succ = some (Sum.inr i) := rfl

private lemma walk_avoid_none_inl {d : ℕ} {x y : Option (Fin d ⊕ Fin d)}
    (w : (cliqueStar d).Walk x y) (hnone : none ∉ w.support) (hx : ∃ a, x = some (Sum.inl a))
    (b : Fin d) : some (Sum.inr b) ∉ w.support := by
  induction w with
  | nil =>
    rcases hx with ⟨a, rfl⟩
    simp
  | @cons u v _ huv w' ih =>
    rcases hx with ⟨a, rfl⟩
    rw [Walk.support_cons, List.mem_cons] at hnone ⊢
    push Not at hnone ⊢
    refine ⟨by simp, ih hnone.2 ?_⟩
    rcases v with _ | (a' | b')
    · exact False.elim (hnone.2 w'.start_mem_support)
    · exact ⟨a', rfl⟩
    · simp at huv

private lemma walk_to_none_nodup_same_side {d : ℕ} {x z : Option (Fin d ⊕ Fin d)}
    (w : (cliqueStar d).Walk x z) (hz : z = none) (hnd : w.support.Nodup) :
    (∀ b, some (Sum.inr b) ∉ w.support) ∨ (∀ a, some (Sum.inl a) ∉ w.support) := by
  induction w with
  | nil =>
    subst hz
    exact Or.inl (by simp)
  | @cons u y _ huy w' ih =>
    subst hz
    rw [Walk.support_cons, List.nodup_cons] at hnd
    have hu_ne : u ≠ none := fun hu0 ↦ hnd.1 (hu0 ▸ w'.end_mem_support)
    rcases u with _ | (a₀ | b₀)
    · exact False.elim (hu_ne rfl)
    · left
      intro b
      rw [Walk.support_cons, List.mem_cons, not_or]
      refine ⟨by simp, ?_⟩
      rcases y with _ | (a₁ | b₁)
      · cases w' with
        | nil => simp
        | cons _ w'' =>
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact False.elim (hnd.2.1 w''.end_mem_support)
      · rcases ih rfl hnd.2 with hno_r | hno_l
        · exact hno_r b
        · exact False.elim (hno_l a₁ w'.start_mem_support)
      · simp at huy
    · right
      intro a
      rw [Walk.support_cons, List.mem_cons, not_or]
      refine ⟨by simp, ?_⟩
      rcases y with _ | (a₁ | b₁)
      · cases w' with
        | nil => simp
        | cons _ w'' =>
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact False.elim (hnd.2.1 w''.end_mem_support)
      · simp at huy
      · rcases ih rfl hnd.2 with hno_r | hno_l
        · exact False.elim (hno_r b₁ w'.start_mem_support)
        · exact hno_l a

/-- Exact extremal equality for $K_{d+1} \star K_{d+1}$:
$h(K_{d+1} \star K_{d+1}) = 2 h(K_{d+1})$ for every $d : \mathbb{N}$. -/
theorem hamiltonianSubsetCount_cliqueStar (d : ℕ) :
    hamiltonianSubsetCount (cliqueStar d) =
      2 * hamiltonianSubsetCount (⊤ : SimpleGraph (Fin (d + 1))) := by
  classical
  let eL := (cliqueStarInlEmb d).toEmbedding
  let eR := (cliqueStarInrEmb d).toEmbedding
  let mapL : Finset (Fin (d + 1)) ↪ Finset (Option (Fin d ⊕ Fin d)) :=
    ⟨fun A ↦ A.map eL, fun A₁ A₂ h ↦ by
      ext i; simpa using congrArg (eL i ∈ ·) h⟩
  let mapR : Finset (Fin (d + 1)) ↪ Finset (Option (Fin d ⊕ Fin d)) :=
    ⟨fun A ↦ A.map eR, fun A₁ A₂ h ↦ by
      ext i; simpa using congrArg (eR i ∈ ·) h⟩
  have hL_range : ∀ z : Option (Fin d ⊕ Fin d),
      (∀ b, z ≠ some (Sum.inr b)) → ∃ i : Fin (d + 1), eL i = z := by
    rintro (_ | (a | b)) hz
    · exact ⟨0, rfl⟩
    · exact ⟨a.succ, rfl⟩
    · exact False.elim (hz b rfl)
  have hR_range : ∀ z : Option (Fin d ⊕ Fin d),
      (∀ a, z ≠ some (Sum.inl a)) → ∃ i : Fin (d + 1), eR i = z := by
    rintro (_ | (a | b)) hz
    · exact ⟨0, rfl⟩
    · exact False.elim (hz a rfl)
    · exact ⟨b.succ, rfl⟩
  have hdecomp : hamiltonianSubsets (cliqueStar d) =
      (hamiltonianSubsets (⊤ : SimpleGraph (Fin (d + 1)))).map mapL ∪
        (hamiltonianSubsets (⊤ : SimpleGraph (Fin (d + 1)))).map mapR := by
    ext A
    simp only [Finset.mem_union, Finset.mem_map, mem_hamiltonianSubsets_iff, mapL, mapR]
    refine ⟨fun hA ↦ ?_, ?_⟩
    · have hside : (∀ b, some (Sum.inr b) ∉ A) ∨ (∀ a, some (Sum.inl a) ∉ A) := by
        by_contra hboth
        push Not at hboth
        obtain ⟨⟨b₀, hb₀⟩, ⟨a₀, ha₀⟩⟩ := hboth
        obtain ⟨u₀, p, hp, hmem⟩ := id hA
        by_cases hnone : (none : Option (Fin d ⊕ Fin d)) ∈ p.support
        · let q := p.rotate none hnone
          have hq : q.IsCycle := hp.rotate hnone
          have hmem_q : ∀ z, z ∈ A → z ∈ q.tail.support := fun z hzA ↦ by
            have hz_p : z ∈ p.support := List.mem_of_mem_tail ((hmem z).mpr hzA)
            have hz_q : z ∈ q.support := (Walk.mem_support_rotate_iff p none hnone).mpr hz_p
            rw [← Walk.cons_support_tail hq.not_nil, List.mem_cons] at hz_q
            exact hz_q.elim (fun h ↦ h ▸ q.tail.end_mem_support) id
          have hnd_tail : q.tail.support.Nodup := by
            rw [Walk.support_tail_of_not_nil q hq.not_nil]
            exact hq.support_nodup
          rcases walk_to_none_nodup_same_side q.tail rfl hnd_tail with hno_r | hno_l
          · exact hno_r b₀ (hmem_q _ hb₀)
          · exact hno_l a₀ (hmem_q _ ha₀)
        · have ha_supp : some (Sum.inl a₀) ∈ p.support :=
            List.mem_of_mem_tail ((hmem _).mpr ha₀)
          let q := p.rotate (some (Sum.inl a₀)) ha_supp
          have hnone_q : (none : Option (Fin d ⊕ Fin d)) ∉ q.support := fun hn ↦
            hnone ((Walk.mem_support_rotate_iff p (some (Sum.inl a₀)) ha_supp).mp hn)
          have hb_supp : some (Sum.inr b₀) ∈ q.support :=
            (Walk.mem_support_rotate_iff p (some (Sum.inl a₀)) ha_supp).mpr
              (List.mem_of_mem_tail ((hmem _).mpr hb₀))
          exact walk_avoid_none_inl q hnone_q ⟨a₀, rfl⟩ b₀ hb_supp
      rcases hside with hno_r | hno_l
      · let A₀ : Finset (Fin (d + 1)) := Finset.univ.filter fun i ↦ eL i ∈ A
        have hA_eq : A₀.map eL = A := by
          ext z; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, A₀]
          exact ⟨fun ⟨i, hi, hiz⟩ ↦ hiz ▸ hi, fun hz ↦
            let ⟨i, hi⟩ := hL_range z (fun b hb ↦ hno_r b (hb ▸ hz)); ⟨i, hi.symm ▸ hz, hi⟩⟩
        exact Or.inl ⟨A₀, (isHamiltonianSubset_map_embedding_iff
          (cliqueStarInlEmb d)).mp (hA_eq.symm ▸ hA), hA_eq⟩
      · let A₀ : Finset (Fin (d + 1)) := Finset.univ.filter fun i ↦ eR i ∈ A
        have hA_eq : A₀.map eR = A := by
          ext z; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, A₀]
          exact ⟨fun ⟨i, hi, hiz⟩ ↦ hiz ▸ hi, fun hz ↦
            let ⟨i, hi⟩ := hR_range z (fun a ha ↦ hno_l a (ha ▸ hz)); ⟨i, hi.symm ▸ hz, hi⟩⟩
        exact Or.inr ⟨A₀, (isHamiltonianSubset_map_embedding_iff
          (cliqueStarInrEmb d)).mp (hA_eq.symm ▸ hA), hA_eq⟩
    · rintro (⟨A₀, hA₀, rfl⟩ | ⟨A₀, hA₀, rfl⟩)
      · exact hA₀.map_embedding (cliqueStarInlEmb d)
      · exact hA₀.map_embedding (cliqueStarInrEmb d)
  have hdisj : Disjoint ((hamiltonianSubsets (⊤ : SimpleGraph (Fin (d + 1)))).map mapL)
      ((hamiltonianSubsets (⊤ : SimpleGraph (Fin (d + 1)))).map mapR) :=
    Finset.disjoint_left.mpr fun A hL hR ↦ by
      obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_map.mp hL
      obtain ⟨A₂, _, heq⟩ := Finset.mem_map.mp hR
      have heq' : A₂.map eR = A₁.map eL := heq
      have h3 : 3 ≤ #(A₁.map eL) :=
        Finset.card_map eL ▸ (mem_hamiltonianSubsets_iff.mp hA₁).three_le_card
      have hsub_none : A₁.map eL ⊆ {none} := fun z hz ↦ by
        have hzR : z ∈ A₂.map eR := heq'.symm ▸ hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hzR
        cases i using Fin.cases with
        | zero => simp [eL]
        | succ i' =>
          cases j using Fin.cases with
          | zero => simp [eL, eR] at hj
          | succ j' => simp [eL, eR] at hj
      have hle1 : #(A₁.map eL) ≤ 1 :=
        (Finset.card_le_card hsub_none).trans_eq (Finset.card_singleton _)
      omega
  rw [hamiltonianSubsetCount_def, hdecomp, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_map, ← hamiltonianSubsetCount_def, two_mul]

end CliqueStar

/-! ### 4. Equality Case 3: Complete Bipartite Graph $K_{3,3}$ at $d = 3$ -/

section CompleteBipartiteThree

/-- The complete bipartite graph `completeBipartiteGraph (Fin 3) (Fin 3)` ($K_{3,3}$) admits a
decidable adjacency relation under which it is $3$-regular. -/
theorem exists_decidableRel_isRegularOfDegree_completeBipartiteGraph_three :
    ∃ (_ : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj),
      (completeBipartiteGraph (Fin 3) (Fin 3)).IsRegularOfDegree 3 := by
  let inst : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj :=
    fun x y ↦ decidable_of_iff' _ (completeBipartiteGraph_adj (Fin 3) (Fin 3) x y).to_iff
  let _ : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj := inst
  refine ⟨inst, ?_⟩
  rintro (a | b)
  · rw [← card_neighborFinset_eq_degree]
    have hnb : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inl a) =
        Finset.univ.map Function.Embedding.inr := by
      ext (x | y) <;> simp
    rw [hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · rw [← card_neighborFinset_eq_degree]
    have hnb : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inr b) =
        Finset.univ.map Function.Embedding.inl := by
      ext (x | y) <;> simp
    rw [hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- $K_{3,3}$ has $6 \ne 4$ vertices and is not isomorphic to $K_4$. -/
theorem isEmpty_iso_completeBipartiteGraph_three_top_four :
    IsEmpty (completeBipartiteGraph (Fin 3) (Fin 3) ≃g (⊤ : SimpleGraph (Fin 4))) :=
  ⟨fun e ↦ by
    have hc := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_sum, Fintype.card_fin] at hc; omega⟩

/-- Exact extremal equality for $K_{3,3}$ at $d = 3$:
$h(K_{3,3}) = 2 h(K_4) = 10$. -/
theorem hamiltonianSubsetCount_completeBipartiteGraph_three :
    hamiltonianSubsetCount (completeBipartiteGraph (Fin 3) (Fin 3)) =
      2 * hamiltonianSubsetCount (⊤ : SimpleGraph (Fin 4)) := by
  let K33 := completeBipartiteGraph (Fin 3) (Fin 3)
  let SL : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.map Function.Embedding.inl
  let SR : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.map Function.Embedding.inr
  have hK33_bip : K33 = bipartiteSubgraph (⊤ : SimpleGraph (Fin 3 ⊕ Fin 3)) (SL : Set _) := by
    ext (a₁ | b₁) (a₂ | b₂) <;> simp [K33, SL]
  have hpart_A : ∀ A : Finset (Fin 3 ⊕ Fin 3), #A = #(A ∩ SL) + #(A ∩ SR) := fun A ↦ by
    have hu : A ∩ SL ∪ A ∩ SR = A := by
      ext (a | b) <;> simp [SL, SR]
    have hd : Disjoint (A ∩ SL) (A ∩ SR) :=
      Finset.disjoint_left.mpr fun z hL hR ↦ by
        rcases z with a | b <;> simp [SL, SR] at hL hR
    conv_lhs => rw [← hu]
    exact Finset.card_union_of_disjoint hd
  have hham_iff : ∀ A : Finset (Fin 3 ⊕ Fin 3),
      IsHamiltonianSubset K33 A ↔
        (#(A ∩ SL) = 2 ∧ #(A ∩ SR) = 2) ∨ (#(A ∩ SL) = 3 ∧ #(A ∩ SR) = 3) := by
    intro A
    refine ⟨fun hA ↦ ?_, fun hbal ↦ ?_⟩
    · have h3 : 3 ≤ #A := hA.three_le_card
      have hhalf : 2 * #(A ∩ SL) = #A :=
        two_mul_card_inter_eq_card_of_isHamiltonianSubset_bipartiteSubgraph (hK33_bip ▸ hA)
      have hle3 : #(A ∩ SL) ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans_eq (by simp [SL])
      have hsum := hpart_A A
      omega
    · classical
      have hk : ∃ k : ℕ, 2 ≤ k ∧ #(A ∩ SL) = k ∧ #(A ∩ SR) = k :=
        hbal.elim (fun h ↦ ⟨2, le_rfl, h.1, h.2⟩) (fun h ↦ ⟨3, by omega, h.1, h.2⟩)
      obtain ⟨k, hk2, hkL, hkR⟩ := hk
      have hcardA : #A = 2 * k := by rw [hpart_A A, hkL, hkR]; ring
      have hcA : Fintype.card (A : Set (Fin 3 ⊕ Fin 3)) = #A := Fintype.card_coe A
      rw [isHamiltonianSubset_iff_induce_isHamiltonian]
      refine ⟨by omega, SimpleGraph.isHamiltonian_of_dirac (by omega) fun ⟨z, hzA⟩ ↦ ?_⟩
      rw [hcA, hcardA, ← card_neighborFinset_eq_degree]
      rcases z with a | b
      · have hsub : A ∩ SR ⊆
            ((K33.induce (A : Set _)).neighborFinset ⟨Sum.inl a, hzA⟩).map
              (Function.Embedding.subtype _) := fun w hw ↦ by
          obtain ⟨hwA, hwR⟩ := Finset.mem_inter.mp hw
          obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hwR
          exact Finset.mem_map.mpr ⟨⟨Sum.inr b, hwA⟩,
            ((K33.induce (A : Set _)).mem_neighborFinset ⟨Sum.inl a, hzA⟩
              ⟨Sum.inr b, hwA⟩).mpr (by simp [K33]), rfl⟩
        have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_map _)
        omega
      · have hsub : A ∩ SL ⊆
            ((K33.induce (A : Set _)).neighborFinset ⟨Sum.inr b, hzA⟩).map
              (Function.Embedding.subtype _) := fun w hw ↦ by
          obtain ⟨hwA, hwL⟩ := Finset.mem_inter.mp hw
          obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hwL
          exact Finset.mem_map.mpr ⟨⟨Sum.inl a, hwA⟩,
            ((K33.induce (A : Set _)).mem_neighborFinset ⟨Sum.inr b, hzA⟩
              ⟨Sum.inl a, hwA⟩).mpr (by simp [K33]), rfl⟩
        have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_map _)
        omega
  let Pairs : Finset (Finset (Fin 3) × Finset (Fin 3)) :=
    ((Finset.univ.powersetCard 2) ×ˢ (Finset.univ.powersetCard 2)) ∪
      ((Finset.univ.powersetCard 3) ×ˢ (Finset.univ.powersetCard 3))
  have hbij : #Pairs = #(hamiltonianSubsets K33) := by
    refine Finset.card_bij
      (fun p _ ↦ p.1.map Function.Embedding.inl ∪ p.2.map Function.Embedding.inr) ?_ ?_ ?_
    · intro ⟨L, R⟩ hp
      have hinterL : (L.map Function.Embedding.inl ∪ R.map Function.Embedding.inr) ∩ SL =
          L.map Function.Embedding.inl := by
        ext (a | b) <;> simp [SL]
      have hinterR : (L.map Function.Embedding.inl ∪ R.map Function.Embedding.inr) ∩ SR =
          R.map Function.Embedding.inr := by
        ext (a | b) <;> simp [SR]
      rw [mem_hamiltonianSubsets_iff, hham_iff, hinterL, hinterR, Finset.card_map, Finset.card_map]
      simp only [Pairs, Finset.mem_union, Finset.mem_product, Finset.mem_powersetCard] at hp
      exact hp.imp (fun h ↦ ⟨h.1.2, h.2.2⟩) (fun h ↦ ⟨h.1.2, h.2.2⟩)
    · intro ⟨L₁, R₁⟩ _ ⟨L₂, R₂⟩ _ heq
      dsimp only at heq
      refine Prod.ext (by ext a; simpa using congrArg (Sum.inl a ∈ ·) heq)
        (by ext b; simpa using congrArg (Sum.inr b ∈ ·) heq)
    · intro A hA
      let L : Finset (Fin 3) := Finset.univ.filter fun a ↦ Sum.inl a ∈ A
      let R : Finset (Fin 3) := Finset.univ.filter fun b ↦ Sum.inr b ∈ A
      have hL_eq : L.map Function.Embedding.inl = A ∩ SL := by ext (a | b) <;> simp [L, SL]
      have hR_eq : R.map Function.Embedding.inr = A ∩ SR := by ext (a | b) <;> simp [R, SR]
      have hu : L.map Function.Embedding.inl ∪ R.map Function.Embedding.inr = A := by
        ext (a | b) <;> simp [L, R]
      have hbal := (hham_iff A).mp (mem_hamiltonianSubsets_iff.mp hA)
      rw [← hL_eq, ← hR_eq, Finset.card_map, Finset.card_map] at hbal
      refine ⟨(L, R), ?_, hu⟩
      simp only [Pairs, Finset.mem_union, Finset.mem_product, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact hbal
  have hPairs_card : #Pairs = 10 := by decide
  have hK4_card : 2 * hamiltonianSubsetCount (⊤ : SimpleGraph (Fin 4)) = 10 := by
    rw [hamiltonianSubsetCount_top, Fintype.card_fin]; decide
  rw [hamiltonianSubsetCount_def, ← hbij, hPairs_card, hK4_card]

end CompleteBipartiteThree

/-! ### 5. Complete Graphs Minus Matchings: Odd-$d$ Repair and Even-$d$ Cocktail Party -/

section CompleteMinusMatching

/-- Exact characterization of Hamiltonian subsets of `(⊤ : SimpleGraph V) \ M.spanningCoe` for any
matching `M`: a subset `A : Finset V` is Hamiltonian if and only if either `4 ≤ #A` or `#A = 3`
and `A` contains no edge of `M`. -/
theorem isHamiltonianSubset_top_sdiff_matching_iff {V : Type*} [Finite V]
    {M : (⊤ : SimpleGraph V).Subgraph} (hM : M.IsMatching) {A : Finset V} :
    IsHamiltonianSubset ((⊤ : SimpleGraph V) \ M.spanningCoe) A ↔
      4 ≤ #A ∨ (#A = 3 ∧ ∀ u ∈ A, ∀ v ∈ A, ¬M.Adj u v) := by
  cases nonempty_fintype V
  classical
  let G := (⊤ : SimpleGraph V) \ M.spanningCoe
  have hcardA : Fintype.card (A : Set V) = #A := Fintype.card_coe A
  refine ⟨fun hA ↦ ?_, ?_⟩
  · have h3 : 3 ≤ #A := hA.three_le_card
    by_cases h4 : 4 ≤ #A
    · exact Or.inl h4
    · have hA3 : #A = 3 := by omega
      refine Or.inr ⟨hA3, fun u hu v hv hMuv ↦ ?_⟩
      have huv : u ≠ v := M.adj_sub hMuv
      obtain ⟨w₀, q, hq⟩ := isHamiltonianSubset_iff_exists_isHamiltonianCycle.mp hA
      have hu_supp : (⟨u, hu⟩ : (A : Set V)) ∈ q.support := hq.mem_support ⟨u, hu⟩
      let r := q.rotate ⟨u, hu⟩ hu_supp
      have hr : r.IsCycle := hq.isCycle.rotate hu_supp
      have hadj1 : G.Adj u r.snd.1 := r.adj_snd hr.not_nil
      have hadj2 : G.Adj u r.penultimate.1 := (r.adj_penultimate hr.not_nil).symm
      have hne12 : r.snd.1 ≠ r.penultimate.1 :=
        fun heq ↦ hr.snd_ne_penultimate (Subtype.ext heq)
      let N : Finset V := {r.snd.1, r.penultimate.1}
      have hN_card : #N = 2 := Finset.card_pair hne12
      have hN_sub : N ⊆ (A.erase u).erase v := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_erase.mpr ⟨fun hzv ↦ hadj1.2 (hzv ▸ hMuv),
            Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj1).symm, r.snd.2⟩⟩
        · rw [Finset.mem_singleton] at hz'; subst hz'
          exact Finset.mem_erase.mpr ⟨fun hzv ↦ hadj2.2 (hzv ▸ hMuv),
            Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj2).symm, r.penultimate.2⟩⟩
      have hcard_er : #((A.erase u).erase v) = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
          Finset.card_erase_of_mem hu, hA3]
      have := Finset.card_le_card hN_sub
      omega
  · rintro (h4 | ⟨hA3, hnoM⟩)
    · rw [isHamiltonianSubset_iff_induce_isHamiltonian]
      refine ⟨by omega, SimpleGraph.isHamiltonian_of_dirac (by omega) fun x ↦ ?_⟩
      have hcard_compl_le :
          #(((G.induce (A : Set V)).neighborFinset x)ᶜ) ≤ 2 := by
        by_cases hxM : x.1 ∈ M.verts
        · obtain ⟨y₀, hy₀, hy₀_uniq⟩ := hM hxM
          refine (Finset.card_le_card_of_injOn (s := _) (t := ({x.1, y₀} : Finset V))
            (fun y : (A : Set V) ↦ y.1)
            (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)).trans Finset.card_le_two
          rw [Finset.mem_coe, Finset.mem_compl, SimpleGraph.mem_neighborFinset] at hy
          by_cases hyx : y.1 = x.1
          · exact Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl hyx))
          · have hMxy : M.Adj x.1 y.1 := by
              by_contra hnM
              exact hy ⟨Ne.symm hyx, hnM⟩
            exact Finset.mem_coe.mpr (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_singleton.mpr (hy₀_uniq y.1 hMxy))))
        · refine (Finset.card_le_card_of_injOn (s := _) (t := ({x.1} : Finset V))
            (fun y : (A : Set V) ↦ y.1)
            (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)).trans
              ((Finset.card_singleton x.1).le.trans (by omega))
          rw [Finset.mem_coe, Finset.mem_compl, SimpleGraph.mem_neighborFinset] at hy
          by_cases hyx : y.1 = x.1
          · exact Finset.mem_coe.mpr (Finset.mem_singleton.mpr hyx)
          · exact False.elim (hy ⟨Ne.symm hyx, fun hMxy ↦ hxM (M.edge_vert hMxy)⟩)
      have hsum := Finset.card_add_card_compl ((G.induce (A : Set V)).neighborFinset x)
      rw [SimpleGraph.card_neighborFinset_eq_degree, hcardA] at hsum
      dsimp only [G] at hsum hcard_compl_le
      omega
    · rw [isHamiltonianSubset_iff_induce_isHamiltonian]
      refine ⟨by omega, ?_⟩
      have htop : G.induce (A : Set V) = ⊤ := by
        ext ⟨u, hu⟩ ⟨v, hv⟩
        simp only [G, SimpleGraph.induce_adj, SimpleGraph.sdiff_adj,
          SimpleGraph.Subgraph.spanningCoe_adj, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
        exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, hnoM u hu v hv⟩⟩
      rw [htop]
      exact SimpleGraph.isHamiltonian_top (by omega)

/-- Master additive formula for $h(\top \setminus M)$ for any matching `M` on a finite vertex type
`V` of cardinality `n`:
$$h(\top \setminus M) + \left(1 + n + \binom{n}{2} + \frac{|V(M)|}{2} (n - 2)\right) = 2^n.$$ -/
theorem hamiltonianSubsetCount_top_sdiff_matching_add_eq {V : Type*} [Fintype V]
    {M : (⊤ : SimpleGraph V).Subgraph} (hM : M.IsMatching) :
    hamiltonianSubsetCount ((⊤ : SimpleGraph V) \ M.spanningCoe) +
      (1 + Fintype.card V + (Fintype.card V).choose 2 +
        (M.verts.ncard / 2) * (Fintype.card V - 2)) = 2 ^ Fintype.card V := by
  classical
  let n := Fintype.card V
  let G := (⊤ : SimpleGraph V) \ M.spanningCoe
  let U : Finset (Finset V) := Finset.univ
  have hpart_card : ∀ k : ℕ, #(U.filter fun A ↦ #A = k) = n.choose k := fun k ↦ by
    have hpow : U = (Finset.univ : Finset V).powerset := by ext A; simp [U]
    rw [hpow, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard, Finset.card_univ]
  let S₀ := U.filter fun A ↦ #A = 0
  let S₁ := U.filter fun A ↦ #A = 1
  let S₂ := U.filter fun A ↦ #A = 2
  let Bad₃ := ((Finset.univ : Finset V).powersetCard 3).filter fun A ↦
    ∃ u ∈ A, ∃ v ∈ A, M.Adj u v
  have hBad₃_card_three : ∀ A ∈ Bad₃, #A = 3 := fun A hA ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
  have hBad₃_count : #Bad₃ = (M.verts.ncard / 2) * (n - 2) := by
    let MV : Finset V := M.verts.toFinset
    have hMV_card : #MV = M.verts.ncard := by
      rw [Set.ncard_eq_toFinset_card']
    let mate : V → V := fun u ↦
      if hu : u ∈ M.verts then Classical.choose (hM hu) else u
    have hmate_adj : ∀ {u : V}, u ∈ MV → M.Adj u (mate u) := fun {u} hu ↦ by
      have huM : u ∈ M.verts := Set.mem_toFinset.mp hu
      dsimp only [mate]
      split_ifs
      exact (Classical.choose_spec (hM huM)).1
    have hmate_uniq : ∀ {u : V}, u ∈ MV → ∀ y : V, M.Adj u y → y = mate u :=
      fun {u} hu y hy ↦ by
        have huM : u ∈ M.verts := Set.mem_toFinset.mp hu
        dsimp only [mate]
        split_ifs
        exact (Classical.choose_spec (hM huM)).2 y hy
    let P : Finset (V × V) :=
      MV.biUnion fun u ↦
        ((Finset.univ.erase u).erase (mate u)).image fun w ↦ (u, w)
    have hmem_P : ∀ u w : V, (u, w) ∈ P ↔ u ∈ MV ∧ w ≠ mate u ∧ w ≠ u := by
      intro u w
      simp only [P, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
        and_true, Prod.mk.injEq]
      exact ⟨fun ⟨u', hu', w', ⟨hw1, hw2⟩, he1, he2⟩ ↦
        by subst he1; subst he2; exact ⟨hu', hw1, hw2⟩,
        fun ⟨hu, hw1, hw2⟩ ↦ ⟨u, hu, w, ⟨hw1, hw2⟩, rfl, rfl⟩⟩
    have hP_card : #P = M.verts.ncard * (n - 2) := by
      rw [Finset.card_biUnion (fun u₁ _ u₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        obtain ⟨_, _, e1⟩ := Finset.mem_image.mp hp₁
        obtain ⟨_, _, e2⟩ := Finset.mem_image.mp hp₂
        exact hne (Prod.mk.inj (e1.trans e2.symm)).1)]
      have hfib : ∀ u ∈ MV,
          #(((Finset.univ.erase u).erase (mate u)).image fun w ↦ (u, w)) = n - 2 := fun u hu ↦ by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
        have hne_m : mate u ≠ u := (M.adj_sub (hmate_adj hu)).symm
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_m, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
        dsimp only [n]; omega
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, hMV_card, smul_eq_mul]
    let toTriple : V × V → Finset V := fun p ↦ {p.1, mate p.1, p.2}
    have hmaps : ∀ p ∈ P, toTriple p ∈ Bad₃ := by
      rintro ⟨u, w⟩ hp
      obtain ⟨hu, hw_mate, hw_u⟩ := (hmem_P u w).mp hp
      have hu_ne_mate : u ≠ mate u := M.adj_sub (hmate_adj hu)
      have hcard3 : #({u, mate u, w} : Finset V) = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hu_ne_mate, hw_u.symm]),
          Finset.card_pair hw_mate.symm]
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard3⟩,
        u, by simp [toTriple], mate u, by simp [toTriple], hmate_adj hu⟩
    have htwo_fib : ∀ A ∈ Bad₃, #(P.filter fun p ↦ toTriple p = A) = 2 := by
      intro A hA
      obtain ⟨hA_pow, u₀, hu₀A, v₀, hv₀A, huv₀⟩ := Finset.mem_filter.mp hA
      have hA3 : #A = 3 := (Finset.mem_powersetCard.mp hA_pow).2
      have huv_ne : u₀ ≠ v₀ := M.adj_sub huv₀
      let rem := (A.erase u₀).erase v₀
      have hrem1 : #rem = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv_ne.symm, hv₀A⟩),
          Finset.card_erase_of_mem hu₀A, hA3]
      obtain ⟨w₀, hw₀_rem⟩ := Finset.card_pos.mp (by omega : 0 < #rem)
      have hw₀_ne_v : w₀ ≠ v₀ := (Finset.mem_erase.mp hw₀_rem).1
      have hw₀_ne_u : w₀ ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₀_rem).2).1
      have hw₀A : w₀ ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw₀_rem)
      have hA_eq : A = {u₀, v₀, w₀} := (Finset.eq_of_subset_of_card_le
        (fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hu₀A
          · rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hv₀A
            · exact (Finset.mem_singleton.mp hz) ▸ hw₀A)
        (by
          rw [Finset.card_insert_of_notMem (by simp [huv_ne, hw₀_ne_u.symm]),
            Finset.card_pair hw₀_ne_v.symm, hA3])).symm
      have hu₀_MV : u₀ ∈ MV := Set.mem_toFinset.mpr (M.edge_vert huv₀)
      have hv₀_MV : v₀ ∈ MV := Set.mem_toFinset.mpr (M.edge_vert huv₀.symm)
      have hmate_u₀ : mate u₀ = v₀ := (hmate_uniq hu₀_MV v₀ huv₀).symm
      have hmate_v₀ : mate v₀ = u₀ := (hmate_uniq hv₀_MV u₀ huv₀.symm).symm
      have hfib_eq : (P.filter fun p ↦ toTriple p = A) = {(u₀, w₀), (v₀, w₀)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨hxyP, htri⟩ ↦ ?_, ?_⟩
        · obtain ⟨hxMV, hy_mate, hy_x⟩ := (hmem_P x y).mp hxyP
          have hx_mem : x ∈ ({u₀, v₀, w₀} : Finset V) :=
            hA_eq ▸ htri ▸ (by simp [toTriple] : x ∈ toTriple (x, y))
          have hm_mem : mate x ∈ ({u₀, v₀, w₀} : Finset V) :=
            hA_eq ▸ htri ▸ (by simp [toTriple] : mate x ∈ toTriple (x, y))
          have hy_mem : y ∈ ({u₀, v₀, w₀} : Finset V) :=
            hA_eq ▸ htri ▸ (by simp [toTriple] : y ∈ toTriple (x, y))
          have hx_not_w₀ : x ≠ w₀ := fun hxw ↦ by
            have hmx : M.Adj w₀ (mate x) := hxw ▸ hmate_adj hxMV
            rcases Finset.mem_insert.mp hm_mem with hm | hm
            · have hwu : w₀ = mate u₀ := hmate_uniq hu₀_MV w₀ (hm ▸ hmx).symm
              exact hw₀_ne_v (hwu.trans hmate_u₀)
            · rcases Finset.mem_insert.mp hm with hm | hm
              · have hwv : w₀ = mate v₀ := hmate_uniq hv₀_MV w₀ (hm ▸ hmx).symm
                exact hw₀_ne_u (hwv.trans hmate_v₀)
              · exact M.adj_sub hmx (Finset.mem_singleton.mp hm).symm
          rcases Finset.mem_insert.mp hx_mem with hx | hx_rest
          · left; refine ⟨hx, ?_⟩
            rcases Finset.mem_insert.mp hy_mem with hy | hy_rest
            · exact False.elim (hy_x (hy.trans hx.symm))
            · rcases Finset.mem_insert.mp hy_rest with hy | hy_w
              · exact False.elim (hy_mate (hy.trans (hx ▸ hmate_u₀).symm))
              · exact Finset.mem_singleton.mp hy_w
          · rcases Finset.mem_insert.mp hx_rest with hx | hx_w
            · right; refine ⟨hx, ?_⟩
              rcases Finset.mem_insert.mp hy_mem with hy | hy_rest
              · exact False.elim (hy_mate (hy.trans (hx ▸ hmate_v₀).symm))
              · rcases Finset.mem_insert.mp hy_rest with hy | hy_w
                · exact False.elim (hy_x (hy.trans hx.symm))
                · exact Finset.mem_singleton.mp hy_w
            · exact False.elim (hx_not_w₀ (Finset.mem_singleton.mp hx_w))
        · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
          · rw [hx, hy]
            refine ⟨(hmem_P u₀ w₀).mpr ⟨hu₀_MV, hmate_u₀ ▸ hw₀_ne_v, hw₀_ne_u⟩, ?_⟩
            dsimp [toTriple]; rw [hmate_u₀, hA_eq]
          · rw [hx, hy]
            refine ⟨(hmem_P v₀ w₀).mpr ⟨hv₀_MV, hmate_v₀ ▸ hw₀_ne_u, hw₀_ne_v⟩, ?_⟩
            dsimp [toTriple]; rw [hmate_v₀, hA_eq]
            ext z; simp [or_left_comm]
      rw [hfib_eq, Finset.card_pair (fun h ↦ huv_ne (Prod.mk.inj h).1)]
    have hsum_fib := Finset.card_eq_sum_card_fiberwise (f := toTriple) (s := P) (t := Bad₃)
      (fun p hp ↦ hmaps p hp)
    rw [Finset.sum_congr rfl htwo_fib, Finset.sum_const, smul_eq_mul, hP_card] at hsum_fib
    have heven : Even M.verts.ncard := by
      rw [← hMV_card]; exact hM.even_card
    obtain ⟨e, he⟩ := heven
    rw [he, show e + e = 2 * e by ring] at hsum_fib ⊢
    have hdiv : 2 * e / 2 = e := by omega
    rw [hdiv]
    exact Nat.eq_of_mul_eq_mul_left zero_lt_two
      (by linear_combination (norm := ring) -hsum_fib)
  have hnonham : U.filter (fun A ↦ ¬IsHamiltonianSubset G A) = S₀ ∪ S₁ ∪ S₂ ∪ Bad₃ := by
    ext A
    simp only [G, U, S₀, S₁, S₂, Bad₃, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ,
      isHamiltonianSubset_top_sdiff_matching_iff hM]
    push Not
    refine ⟨fun ⟨hlt4, hnot3⟩ ↦ ?_, ?_⟩
    · rcases (by omega : #A = 0 ∨ #A = 1 ∨ #A = 2 ∨ #A = 3) with h0 | h1 | h2 | h3
      · exact Or.inl (Or.inl (Or.inl h0))
      · exact Or.inl (Or.inl (Or.inr h1))
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h3, hnot3 h3⟩
    · rintro (((h0 | h1) | h2) | ⟨h3, hex⟩)
      · exact ⟨by omega, fun h3 ↦ by omega⟩
      · exact ⟨by omega, fun h3 ↦ by omega⟩
      · exact ⟨by omega, fun h3 ↦ by omega⟩
      · exact ⟨by omega, fun _ ↦ hex⟩
  have hd01 : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun A h0 h1 ↦ by
    simp only [S₀, S₁, Finset.mem_filter] at h0 h1; omega
  have hd01_2 : Disjoint (S₀ ∪ S₁) S₂ := Finset.disjoint_left.mpr fun A h01 h2 ↦ by
    simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter] at h01 h2; omega
  have hd012_3 : Disjoint (S₀ ∪ S₁ ∪ S₂) Bad₃ := Finset.disjoint_left.mpr fun A h012 h3 ↦ by
    have hc3 := hBad₃_card_three A h3
    simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter] at h012; omega
  have hnonham_card : #(U.filter fun A ↦ ¬IsHamiltonianSubset G A) =
      1 + n + n.choose 2 + (M.verts.ncard / 2) * (n - 2) := by
    rw [hnonham, Finset.card_union_of_disjoint hd012_3, Finset.card_union_of_disjoint hd01_2,
      Finset.card_union_of_disjoint hd01, hpart_card 0, hpart_card 1, hpart_card 2,
      Nat.choose_zero_right, Nat.choose_one_right, hBad₃_count]
  have hcov : U = hamiltonianSubsets G ∪ U.filter (fun A ↦ ¬IsHamiltonianSubset G A) := by
    ext A
    simp only [U, Finset.mem_univ, Finset.mem_union, mem_hamiltonianSubsets_iff,
      Finset.mem_filter, true_and]
    exact ⟨fun _ ↦ em _, fun _ ↦ trivial⟩
  have hd_ham : Disjoint (hamiltonianSubsets G) (U.filter fun A ↦ ¬IsHamiltonianSubset G A) :=
    Finset.disjoint_left.mpr fun A h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (mem_hamiltonianSubsets_iff.mp h1)
  have hsum := congrArg Finset.card hcov
  rw [show #U = 2 ^ n by simp [U, n], Finset.card_union_of_disjoint hd_ham, hnonham_card,
    ← hamiltonianSubsetCount_def] at hsum
  exact hsum.symm

private def cocktailMatching (m : ℕ) : (⊤ : SimpleGraph (Fin m × Bool)).Subgraph where
  verts := Set.univ
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  adj_sub h := fun huv ↦ h.2 (congrArg Prod.snd huv)
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩

private lemma isMatching_cocktailMatching (m : ℕ) : (cocktailMatching m).IsMatching := by
  rintro ⟨i, b⟩ _
  refine ⟨(i, !b), ⟨rfl, by cases b <;> simp⟩, ?_⟩
  rintro ⟨j, b'⟩ ⟨hij, hb⟩
  subst hij
  exact Prod.ext rfl (by cases b <;> cases b' <;> simp_all)

private lemma cocktailPartyGraph_eq_top_sdiff_cocktailMatching (m : ℕ) :
    SimpleGraph.cocktailPartyGraph m =
      (⊤ : SimpleGraph (Fin m × Bool)) \ (cocktailMatching m).spanningCoe := by
  ext ⟨i, b₁⟩ ⟨j, b₂⟩
  simp only [SimpleGraph.cocktailPartyGraph_adj, SimpleGraph.sdiff_adj,
    SimpleGraph.Subgraph.spanningCoe_adj, SimpleGraph.top_adj, cocktailMatching, ne_eq,
    Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij; cases b₁ <;> cases b₂ <;> simp
  · simp [hij]

/-- Exact characterization of Hamiltonian subsets of `SimpleGraph.cocktailPartyGraph m`:
a subset `A : Finset (Fin m × Bool)` is Hamiltonian if and only if either `4 ≤ #A` or `#A = 3`
and `A` contains no matched pair `{(i, false), (i, true)}`. -/
theorem isHamiltonianSubset_cocktailPartyGraph_iff {m : ℕ} {A : Finset (Fin m × Bool)} :
    IsHamiltonianSubset (SimpleGraph.cocktailPartyGraph m) A ↔
      4 ≤ #A ∨ (#A = 3 ∧ ∀ u ∈ A, ∀ v ∈ A, u ≠ v → u.1 ≠ v.1) := by
  rw [cocktailPartyGraph_eq_top_sdiff_cocktailMatching m,
    isHamiltonianSubset_top_sdiff_matching_iff (isMatching_cocktailMatching m)]
  refine or_congr Iff.rfl (and_congr Iff.rfl ⟨fun h u hu v hv huv hfst ↦ ?_,
    fun h u hu v hv hM ↦ h u hu v hv (fun heq ↦ hM.2 (congrArg Prod.snd heq)) hM.1⟩)
  exact h u hu v hv ⟨hfst, fun hsnd ↦ huv (Prod.ext hfst hsnd)⟩

/-- Exact natural-number additive identity for $h(\mathrm{CP}(m))$:
$$h(\mathrm{CP}(m)) + \left(1 + 2m + \binom{2m}{2} + m(2m - 2)\right) = 2^{2m}.$$ -/
theorem hamiltonianSubsetCount_cocktailPartyGraph_add_eq (m : ℕ) :
    hamiltonianSubsetCount (SimpleGraph.cocktailPartyGraph m) +
      (1 + 2 * m + (2 * m).choose 2 + m * (2 * m - 2)) = 2 ^ (2 * m) := by
  have h := hamiltonianSubsetCount_top_sdiff_matching_add_eq (isMatching_cocktailMatching m)
  rw [← cocktailPartyGraph_eq_top_sdiff_cocktailMatching m] at h
  have hcard : Fintype.card (Fin m × Bool) = 2 * m := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hncard : (cocktailMatching m).verts.ncard / 2 = m := by
    change (Set.univ : Set (Fin m × Bool)).ncard / 2 = m
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard]
    omega
  rwa [hcard, hncard] at h

/-- Exact natural-number formula for $h(\mathrm{CP}(m))$:
$$h(\mathrm{CP}(m)) = 2^{2m} - \left(1 + 2m + \binom{2m}{2} + m(2m - 2)\right).$$ -/
theorem hamiltonianSubsetCount_cocktailPartyGraph_nat (m : ℕ) :
    hamiltonianSubsetCount (SimpleGraph.cocktailPartyGraph m) =
      2 ^ (2 * m) - (1 + 2 * m + (2 * m).choose 2 + m * (2 * m - 2)) := by
  have h := hamiltonianSubsetCount_cocktailPartyGraph_add_eq m
  omega

/-- Exact real-number formula for the cocktail-party graph `SimpleGraph.cocktailPartyGraph (k + 1)`
($K_{d + 2} \setminus M$ for even $d = 2k$):
$$h(K_{d + 2} \setminus M) = 2^{d + 2} - d^2 - \frac{7}{2} d - 4.$$ -/
theorem hamiltonianSubsetCount_cocktailPartyGraph_real (k : ℕ) :
    let d : ℕ := 2 * k
    (hamiltonianSubsetCount (SimpleGraph.cocktailPartyGraph (k + 1)) : ℝ) =
      (2 : ℝ) ^ (d + 2) - (d : ℝ) ^ 2 - (7 / 2 : ℝ) * (d : ℝ) - 4 := by
  intro d
  have hadd := hamiltonianSubsetCount_cocktailPartyGraph_add_eq (k + 1)
  have hc2 : (2 * (k + 1)).choose 2 = (k + 1) * (2 * k + 1) := by
    have h2 : 2 * (2 * (k + 1)).choose 2 = 2 * ((k + 1) * (2 * k + 1)) := by
      calc 2 * (2 * (k + 1)).choose 2
          = (2 * (k + 1)) * (2 * (k + 1) - 1) := by
              rw [Nat.choose_two_right]
              exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 * (k + 1))).two_dvd
        _ = (2 * (k + 1)) * (2 * k + 1) := rfl
        _ = 2 * ((k + 1) * (2 * k + 1)) := by ring
    exact Nat.eq_of_mul_eq_mul_left zero_lt_two h2
  have hpoly : 1 + 2 * (k + 1) + (2 * (k + 1)).choose 2 + (k + 1) * (2 * (k + 1) - 2) =
      4 * k ^ 2 + 7 * k + 4 := by
    rw [hc2, show 2 * (k + 1) - 2 = 2 * k by omega]; ring
  rw [hpoly] at hadd
  have hexp : 2 * (k + 1) = d + 2 := by dsimp [d]; omega
  have hcast : ((hamiltonianSubsetCount (SimpleGraph.cocktailPartyGraph (k + 1)) +
      (4 * k ^ 2 + 7 * k + 4) : ℕ) : ℝ) = ((2 ^ (d + 2) : ℕ) : ℝ) := by
    rw [← hexp]; exact_mod_cast hadd
  push_cast [d] at hcast ⊢
  linarith

/-- For every $k \ge 1$ (even $d = 2k \ge 2$), `SimpleGraph.cocktailPartyGraph (k + 1)` has strictly
fewer Hamiltonian subsets than $2 h(K_{2k + 1})$. -/
theorem hamiltonianSubsetCount_cocktailPartyGraph_lt_two_mul_top {k : ℕ} (hk : 1 ≤ k) :
    hamiltonianSubsetCount (SimpleGraph.cocktailPartyGraph (k + 1)) <
      2 * hamiltonianSubsetCount (⊤ : SimpleGraph (Fin (2 * k + 1))) := by
  have h1 := hamiltonianSubsetCount_cocktailPartyGraph_real k
  have h2 := two_mul_hamiltonianSubsetCount_top_succ (2 * k)
  dsimp only at h1
  have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hd_cast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  rw [hd_cast] at h1 h2
  have hlt_real : (hamiltonianSubsetCount (SimpleGraph.cocktailPartyGraph (k + 1)) : ℝ) <
      ((2 * hamiltonianSubsetCount (⊤ : SimpleGraph (Fin (2 * k + 1))) : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hlt_real

/-- `SimpleGraph.cocktailPartyGraph (k + 1)` has $2k + 2$ vertices and is not isomorphic to
$K_{2k + 1}$. -/
theorem isEmpty_iso_cocktailPartyGraph_top_odd (k : ℕ) :
    IsEmpty (SimpleGraph.cocktailPartyGraph (k + 1) ≃g (⊤ : SimpleGraph (Fin (2 * k + 1)))) :=
  ⟨fun e ↦ by
    have hc := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc; omega⟩

/-- Explicit failure of the $2 h(K_{d + 1})$ threshold for every even minimum degree $d \ge 2$ on
canonical `SimpleGraph.cocktailPartyGraph`. -/
theorem exists_even_minDegree_hamiltonianSubsetCount_lt_two_mul_top {d : ℕ}
    (heven : Even d) (hd : 2 ≤ d) :
    ∃ (m : ℕ) (_ : Nonempty (Fin m × Bool)),
      IsEmpty (SimpleGraph.cocktailPartyGraph m ≃g (⊤ : SimpleGraph (Fin (d + 1)))) ∧
      (∀ v : Fin m × Bool, d ≤ (SimpleGraph.cocktailPartyGraph m).degree v) ∧
      (hamiltonianSubsetCount (SimpleGraph.cocktailPartyGraph m) : ℝ) =
        (2 : ℝ) ^ (d + 2) - (d : ℝ) ^ 2 - (7 / 2 : ℝ) * (d : ℝ) - 4 ∧
      hamiltonianSubsetCount (SimpleGraph.cocktailPartyGraph m) <
        2 * hamiltonianSubsetCount (⊤ : SimpleGraph (Fin (d + 1))) := by
  obtain ⟨k, hk_eq⟩ := heven
  have hd2k : d = 2 * k := by omega
  subst hd2k
  have hk1 : 1 ≤ k := by omega
  refine ⟨k + 1, ⟨(⟨0, by omega⟩, false)⟩, isEmpty_iso_cocktailPartyGraph_top_odd k,
    fun v ↦ by rw [SimpleGraph.degree_cocktailPartyGraph]; omega,
    hamiltonianSubsetCount_cocktailPartyGraph_real k,
    hamiltonianSubsetCount_cocktailPartyGraph_lt_two_mul_top hk1⟩

/-- Source erratum disproof for odd $d$: when $d$ is odd, $d + 2$ is odd, so the complete graph
$K_{d + 2}$ on `Fin (d + 2)` admits **no** perfect matching (`Subgraph.IsPerfectMatching`). -/
theorem not_exists_isPerfectMatching_completeGraph_succ_succ_of_odd {d : ℕ} (hd : Odd d) :
    ¬∃ M : (⊤ : SimpleGraph (Fin (d + 2))).Subgraph, M.IsPerfectMatching := by
  rintro ⟨M, hM⟩
  have heven : Even (Fintype.card (Fin (d + 2))) := hM.even_card
  rw [Fintype.card_fin] at heven
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨m, hm⟩ := heven
  omega

/-- Sharp repaired odd-$d$ matching equality: for any odd $d$ and any maximum (near-perfect)
matching `M` covering $d + 1$ vertices on a $(d + 2)$-vertex complete graph `(⊤ : SimpleGraph V)`,
`⊤ \ M.spanningCoe` is not isomorphic to $K_{d + 1}$ and has Hamiltonian-subset count equal to
$2 h(K_{d + 1})$. -/
theorem hamiltonianSubsetCount_top_sdiff_maxMatching_eq_two_mul {V : Type*} [Fintype V]
    {d : ℕ} (hd : Odd d) (hcard : Fintype.card V = d + 2)
    {M : (⊤ : SimpleGraph V).Subgraph} (hM : M.IsMatching) (hverts : M.verts.ncard = d + 1) :
    IsEmpty (((⊤ : SimpleGraph V) \ M.spanningCoe) ≃g (⊤ : SimpleGraph (Fin (d + 1)))) ∧
      hamiltonianSubsetCount ((⊤ : SimpleGraph V) \ M.spanningCoe) =
        2 * hamiltonianSubsetCount (⊤ : SimpleGraph (Fin (d + 1))) := by
  refine ⟨⟨fun e ↦ by
    have hc := Fintype.card_congr e.toEquiv
    rw [hcard, Fintype.card_fin] at hc; omega⟩, ?_⟩
  have h1 := hamiltonianSubsetCount_top_sdiff_matching_add_eq hM
  have h2 := two_mul_hamiltonianSubsetCount_top_succ_add_eq d
  rw [hcard, hverts] at h1
  obtain ⟨k, rfl⟩ := hd
  have h3 : 2 * k + 1 + 2 = 2 * k + 3 := by omega
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hsub : 2 * k + 1 + 2 - 2 = 2 * k + 1 := by omega
  have hc2 : (2 * k + 3).choose 2 = (k + 1) * (2 * k + 3) := by
    have hm2 : 2 * (2 * k + 3).choose 2 = 2 * ((k + 1) * (2 * k + 3)) := by
      calc 2 * (2 * k + 3).choose 2
          = (2 * k + 3) * (2 * k + 2) := by
              rw [Nat.choose_two_right]
              exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 * k + 3)).two_dvd
        _ = 2 * ((k + 1) * (2 * k + 3)) := by ring
    exact Nat.eq_of_mul_eq_mul_left zero_lt_two hm2
  rw [hdiv, hsub, h3, hc2] at h1
  rw [h3] at h2
  have hpoly : 1 + (2 * k + 3) + (k + 1) * (2 * k + 3) + (k + 1) * (2 * k + 1) =
      (2 * k + 1) ^ 2 + 3 * (2 * k + 1) + 4 := by ring
  rw [hpoly] at h1
  exact Nat.add_right_cancel (h1.trans h2.symm)

/-- Concrete existence of a maximum matching $M$ on $K_{d + 2}$ (`Fin (d + 2)`) for every odd $d$:
deleting $M$ produces a simple graph not isomorphic to $K_{d + 1}$ with minimum degree at least $d$
and $h(K_{d + 2} \setminus M) = 2 h(K_{d + 1})$. -/
theorem exists_maxMatching_completeGraph_succ_succ_of_odd {d : ℕ} (hd : Odd d) :
    ∃ (M : (⊤ : SimpleGraph (Fin (d + 2))).Subgraph)
      (_ : DecidableRel (((⊤ : SimpleGraph (Fin (d + 2))) \ M.spanningCoe)).Adj),
      let G := (⊤ : SimpleGraph (Fin (d + 2))) \ M.spanningCoe
      M.IsMatching ∧ M.verts.ncard = d + 1 ∧
      IsEmpty (G ≃g (⊤ : SimpleGraph (Fin (d + 1)))) ∧
      (∀ v : Fin (d + 2), d ≤ G.degree v) ∧
      hamiltonianSubsetCount G =
        2 * hamiltonianSubsetCount (⊤ : SimpleGraph (Fin (d + 1))) := by
  let S : Set (Fin (d + 2)) := Set.univ \ {0}
  have hS_ncard : S.ncard = d + 1 := by
    have hto : S = ((Finset.univ.erase (0 : Fin (d + 2)) : Finset (Fin (d + 2))) : Set _) := by
      ext x; simp [S]
    rw [hto, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hS_even : Even S.ncard := by
    rw [hS_ncard]; obtain ⟨k, rfl⟩ := hd; exact ⟨k + 1, by ring⟩
  have hcliq : (⊤ : SimpleGraph (Fin (d + 2))).IsClique S := fun _ _ _ _ hne ↦ hne
  obtain ⟨M, hM_verts, hM⟩ := (hcliq.even_iff_exists_isMatching (Set.toFinite S)).mp hS_even
  have hncard_M : M.verts.ncard = d + 1 := hM_verts ▸ hS_ncard
  obtain ⟨hiso, hcount⟩ :=
    hamiltonianSubsetCount_top_sdiff_maxMatching_eq_two_mul hd (Fintype.card_fin _) hM hncard_M
  let G := (⊤ : SimpleGraph (Fin (d + 2))) \ M.spanningCoe
  let instDec : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel G.Adj := instDec
  refine ⟨M, instDec, hM, hncard_M, hiso, ?_, hcount⟩
  intro v
  rw [← G.card_neighborFinset_eq_degree]
  by_cases hvM : v ∈ M.verts
  · obtain ⟨w₀, hw₀, hw₀_uniq⟩ := hM hvM
    have hvw : w₀ ≠ v := (M.adj_sub hw₀).symm
    have hsub : (Finset.univ.erase v).erase w₀ ⊆ G.neighborFinset v := fun z hz ↦ by
      obtain ⟨hz_w, hz_v⟩ := Finset.mem_erase.mp hz
      have hz_ne_v : z ≠ v := (Finset.mem_erase.mp hz_v).1
      exact (G.mem_neighborFinset v z).mpr ⟨hz_ne_v.symm, fun hMz ↦ hz_w (hw₀_uniq z hMz)⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle
    omega
  · have hsub : Finset.univ.erase v ⊆ G.neighborFinset v := fun z hz ↦
      (G.mem_neighborFinset v z).mpr
        ⟨(Finset.mem_erase.mp hz).1.symm, fun hMz ↦ hvM (M.edge_vert hMz)⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle
    omega

end CompleteMinusMatching

end Papers.arxiv_2301_07467

end
