module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Marcus Michelen, Fan Wei,
   "The Binomial Random Graph is a Bad Inducer", arXiv:2306.13014,
   https://arxiv.org/abs/2306.13014, DOI: https://doi.org/10.1002/rsa.70067. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13014.UnlabeledSubgraph
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Subgraph Split Counts, Expansion Polynomials, and Kernel Expansion

This module develops the combinatorial split counts $n_j(H, F)$, the expansion polynomials
$P_{H, F}(X) \in \mathbb{R}[X]$, and the full polynomial kernel expansion of the induced
homomorphism density $\rho_F(W_p + \Delta)$ around the constant graphon $W_p$ in
*The Binomial Random Graph is a Bad Inducer* (`arXiv:2306.13014`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_13014.subgraphEdgeSets`,
  `Papers.arxiv_2306_13014.mem_subgraphEdgeSets`
- `Papers.arxiv_2306_13014.subgraphSplitCount`,
  `Papers.arxiv_2306_13014.subgraphSplitCount_def`,
  `Papers.arxiv_2306_13014.bounds_of_subgraphSplitCount_ne_zero`
- `Papers.arxiv_2306_13014.expansionPoly`,
  `Papers.arxiv_2306_13014.expansionPoly_eval`
- `Papers.arxiv_2306_13014.indHomDensity_addKernel_constGraphon`
- `Papers.arxiv_2306_13014.expansionPoly_eval_eq_div`
- `Papers.arxiv_2306_13014.expansionPoly_topClique`,
  `Papers.arxiv_2306_13014.expansionPoly_eval_topClique`

## Source correspondence

- Section 2 (`main.tex`, lines 265–279):
  - $n_j(H, F)$, $P_{H, F}$ -> `subgraphEdgeSets`, `subgraphSplitCount`, `expansionPoly`
  - `\label{lem:expansion}` -> `indHomDensity_addKernel_constGraphon`,
    `expansionPoly_eval_eq_div`, `expansionPoly_topClique`

## Formalization notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set SimpleGraph TauCeti.DenseGraphLimits

open scoped Polynomial Topology unitInterval

namespace Papers.arxiv_2306_13014

section Expansion

variable {V : Type*} [Fintype V]

private theorem card_edgeFinset_eq_natCard {U : Type*} (G : SimpleGraph U) [Fintype G.edgeSet] :
    #G.edgeFinset = Nat.card G.edgeSet := by
  rw [G.edgeFinset_card, Nat.card_eq_fintype_card]

/-- The finset of edge sets `E ⊆ E(K_V)` representing `H : UnlabeledSubgraph V` and containing
exactly `j` non-edges of `F`. -/
def subgraphEdgeSets (F : SimpleGraph V) (H : UnlabeledSubgraph V) (j : ℕ) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact (⊤ : SimpleGraph V).edgeFinset.powerset.filter fun E ↦
    ∃ (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hne : E.Nonempty),
      UnlabeledSubgraph.mk E hdiag hne = H ∧ #(E \ F.edgeFinset) = j

/-- Membership characterization for `subgraphEdgeSets`. -/
theorem mem_subgraphEdgeSets [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (H : UnlabeledSubgraph V) (j : ℕ) {E : Finset (Sym2 V)} :
    E ∈ subgraphEdgeSets F H j ↔
      E ⊆ (⊤ : SimpleGraph V).edgeFinset ∧
      ∃ (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hne : E.Nonempty),
        UnlabeledSubgraph.mk E hdiag hne = H ∧ #(E \ F.edgeFinset) = j := by
  classical
  dsimp only [subgraphEdgeSets]
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor <;> rintro ⟨hsub, hdiag, hne, hH, hj⟩ <;>
    exact ⟨by convert hsub, hdiag, hne, hH, by convert hj⟩

/-- The count $n_j(H, F)$ of edge sets in $K_V$ isomorphic to `H` having `j` edges outside
$E(F)$ (and `H.edgeCount - j` edges inside $E(F)$). -/
def subgraphSplitCount (F : SimpleGraph V) (H : UnlabeledSubgraph V) (j : ℕ) : ℕ :=
  #(subgraphEdgeSets F H j)

/-- Defining formula for `subgraphSplitCount`. -/
theorem subgraphSplitCount_def (F : SimpleGraph V) (H : UnlabeledSubgraph V) (j : ℕ) :
    subgraphSplitCount F H j = #(subgraphEdgeSets F H j) := (rfl)

/-- If `subgraphSplitCount F H j ≠ 0`, then `j ≤ H.edgeCount`,
`H.edgeCount - j ≤ #F.edgeFinset`, and `j ≤ (Fintype.card V).choose 2 - #F.edgeFinset`. -/
theorem bounds_of_subgraphSplitCount_ne_zero (F : SimpleGraph V) [DecidableRel F.Adj]
    {H : UnlabeledSubgraph V} {j : ℕ} (hne : subgraphSplitCount F H j ≠ 0) :
    j ≤ H.edgeCount ∧ H.edgeCount - j ≤ #F.edgeFinset ∧
      j ≤ (Fintype.card V).choose 2 - #F.edgeFinset := by
  classical
  obtain ⟨E, hE⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨hEtop, hdiag, hneE, rfl, hj⟩ := (mem_subgraphEdgeSets F H j).mp hE
  rw [UnlabeledSubgraph.edgeCount_mk]
  have h1 : j ≤ E.card := hj ▸ Finset.card_le_card Finset.sdiff_subset
  have hinter : (E ∩ F.edgeFinset).card = E.card - j := by
    have hsplit := Finset.card_inter_add_card_sdiff E F.edgeFinset
    omega
  have h2 : E.card - j ≤ #F.edgeFinset := hinter ▸ Finset.card_le_card Finset.inter_subset_right
  have h3 : j ≤ (Fintype.card V).choose 2 - #F.edgeFinset := by
    have hsdiff : E \ F.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset \ F.edgeFinset :=
      Finset.sdiff_subset_sdiff hEtop (Finset.Subset.rfl : F.edgeFinset ⊆ F.edgeFinset)
    have hcard := Finset.card_le_card hsdiff
    rw [Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono le_top),
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hj] at hcard
    exact hcard
  exact ⟨h1, h2, h3⟩

/-- The **expansion polynomial** $P_{H, F}(X) \in \mathbb{R}[X]$:
$$P_{H, F}(p) = \sum_{j=0}^{e(H)} (-1)^j n_j(H, F) p^{|E(F)| - (e(H) - j)}
(1 - p)^{|\overline{E(F)}| - j}.$$ -/
def expansionPoly (F : SimpleGraph V) (H : UnlabeledSubgraph V) : Polynomial ℝ := by
  classical
  exact ∑ j ∈ Finset.range (H.edgeCount + 1),
    Polynomial.C ((-1 : ℝ) ^ j * (subgraphSplitCount F H j : ℝ)) *
      Polynomial.X ^ (#F.edgeFinset - (H.edgeCount - j)) *
      (1 - Polynomial.X) ^ (((Fintype.card V).choose 2 - #F.edgeFinset) - j)

/-- Explicit evaluation formula for `(expansionPoly F H).eval p`. -/
theorem expansionPoly_eval (F : SimpleGraph V) [DecidableRel F.Adj]
    (H : UnlabeledSubgraph V) (p : ℝ) :
    (expansionPoly F H).eval p =
      ∑ j ∈ Finset.range (H.edgeCount + 1),
        (-1 : ℝ) ^ j * (subgraphSplitCount F H j : ℝ) *
          p ^ (#F.edgeFinset - (H.edgeCount - j)) *
          (1 - p) ^ (((Fintype.card V).choose 2 - #F.edgeFinset) - j) := by
  classical
  dsimp only [expansionPoly]
  rw [← Polynomial.coe_evalRingHom, map_sum (Polynomial.evalRingHom p)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  congr!

/-- **Kernel expansion of induced density around $W_p$**:
$$\rho_F(W_p + \Delta) = \mathrm{rand}(F, p) + \sum_H P_{H, F}(p) \cdot t(H, \Delta),$$
where the sum runs over all non-empty unlabeled subgraphs of $K_V$ without isolated vertices. -/
theorem indHomDensity_addKernel_constGraphon (F : SimpleGraph V) (p : I)
    (Δ : SymmKernel I (volume : Measure I))
    (hΔ : ∀ x y : I, Graphon.const (volume : Measure I) p x y + Δ x y ∈ Set.Icc (0 : ℝ) 1) :
    indHomDensity F (addKernel (Graphon.const (volume : Measure I) p) Δ hΔ) =
      randInducedDensity F (p : ℝ) +
        ∑ H : UnlabeledSubgraph V, (expansionPoly F H).eval (p : ℝ) * H.homDensity Δ := by
  classical
  let W := addKernel (Graphon.const (volume : Measure I) p) Δ hΔ
  let Etop : Finset (Sym2 V) := (⊤ : SimpleGraph V).edgeFinset
  let Ebar : Finset (Sym2 V) := Etop \ F.edgeFinset
  have hEbar_card : Ebar.card = (Fintype.card V).choose 2 - #F.edgeFinset := by
    rw [Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono le_top),
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  let coeff (E : Finset (Sym2 V)) : ℝ :=
    (-1 : ℝ) ^ #(E \ F.edgeFinset) * (p : ℝ) ^ (#F.edgeFinset - #(E ∩ F.edgeFinset)) *
      (1 - (p : ℝ)) ^ (((Fintype.card V).choose 2 - #F.edgeFinset) - #(E \ F.edgeFinset))
  have hpoint (x : V → I) :
      indHomIntegrand F W x = ∑ E ∈ Etop.powerset, coeff E * ∏ e ∈ E, Δ.edgeFactor x e := by
    have hed (e : Sym2 V) : edgeFactor W x e = (p : ℝ) + Δ.edgeFactor x e := by
      induction e using Sym2.ind with | _ a b => simp [W]
    have h1 : ∏ e ∈ F.edgeFinset, edgeFactor W x e =
        ∑ A ∈ F.edgeFinset.powerset,
          (∏ e ∈ A, Δ.edgeFactor x e) * (p : ℝ) ^ (#F.edgeFinset - #A) := by
      have hadd (e : Sym2 V) : edgeFactor W x e = Δ.edgeFactor x e + (p : ℝ) := by
        rw [hed e, add_comm]
      simp_rw [hadd, Finset.prod_add, Finset.prod_const]
      exact Finset.sum_congr rfl fun A hA ↦ by
        rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hA)]
    have h2 : ∏ f ∈ Ebar, (1 - edgeFactor W x f) =
        ∑ B ∈ Ebar.powerset,
          (-1 : ℝ) ^ #B * (∏ f ∈ B, Δ.edgeFactor x f) * (1 - (p : ℝ)) ^ (Ebar.card - #B) := by
      have hed_c (f : Sym2 V) : 1 - edgeFactor W x f = (-Δ.edgeFactor x f) + (1 - (p : ℝ)) := by
        rw [hed f]; ring
      simp_rw [hed_c, Finset.prod_add, Finset.prod_const, Finset.prod_neg]
      exact Finset.sum_congr rfl fun B hB ↦ by
        rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hB)]
    rw [indHomIntegrand_def, h1, h2, Finset.sum_mul_sum, ← Finset.sum_product']
    have hinter {A B : Finset (Sym2 V)} (hA : A ⊆ F.edgeFinset) (hB : B ⊆ Ebar) :
        (A ∪ B) ∩ F.edgeFinset = A := by
      ext e; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨by rintro ⟨h1 | h2, hF⟩; exacts [h1, False.elim ((Finset.mem_sdiff.mp (hB h2)).2 hF)],
        fun h ↦ ⟨Or.inl h, hA h⟩⟩
    have hsdiff {A B : Finset (Sym2 V)} (hA : A ⊆ F.edgeFinset) (hB : B ⊆ Ebar) :
        (A ∪ B) \ F.edgeFinset = B := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨by rintro ⟨h1 | h2, hnot⟩; exacts [False.elim (hnot (hA h1)), h2],
        fun h ↦ ⟨Or.inr h, (Finset.mem_sdiff.mp (hB h)).2⟩⟩
    refine Finset.sum_nbij' (fun q ↦ q.1 ∪ q.2) (fun E ↦ (E ∩ F.edgeFinset, E \ F.edgeFinset))
      (fun q hq ↦ by
        rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hq
        exact Finset.mem_powerset.mpr (Finset.union_subset
          (hq.1.trans (SimpleGraph.edgeFinset_mono le_top)) (hq.2.trans Finset.sdiff_subset)))
      (fun E hE ↦ by
        rw [Finset.mem_powerset] at hE
        rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
        exact ⟨Finset.inter_subset_right, Finset.sdiff_subset_sdiff hE Finset.Subset.rfl⟩)
      (fun q hq ↦ by
        rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hq
        exact Prod.ext (hinter hq.1 hq.2) (hsdiff hq.1 hq.2))
      (fun E _ ↦ by
        ext e
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [h, h],
          fun h ↦ (em (e ∈ F.edgeFinset)).imp (fun hf ↦ ⟨h, hf⟩) (fun hnf ↦ ⟨h, hnf⟩)⟩)
      (fun q hq ↦ by
        rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hq
        have hdisj : Disjoint q.1 q.2 := Disjoint.mono hq.1 hq.2 disjoint_sdiff_self_right
        dsimp only [coeff]
        rw [hinter hq.1 hq.2, hsdiff hq.1 hq.2, Finset.prod_union hdisj, hEbar_card]
        ring)
  have hint (E : Finset (Sym2 V)) :
      Integrable (fun x : V → I ↦ coeff E * ∏ e ∈ E, Δ.edgeFactor x e)
        (Measure.pi fun _ : V ↦ volume) :=
    (SymmKernel.integrable_prod_edgeFactor E fun _ ↦ Δ).const_mul (coeff E)
  rw [indHomDensity_def, integral_congr_ae (ae_of_all _ hpoint),
    integral_finsetSum Etop.powerset fun E _ ↦ hint E,
    ← Finset.add_sum_erase Etop.powerset _ (Finset.mem_powerset.mpr (Finset.empty_subset _))]
  have hterm0 : (∫ x : V → I, coeff ∅ * ∏ e ∈ (∅ : Finset (Sym2 V)), Δ.edgeFactor x e
      ∂(Measure.pi fun _ : V ↦ volume)) = randInducedDensity F (p : ℝ) := by
    simp only [coeff, Finset.empty_sdiff, Finset.empty_inter, Finset.card_empty, pow_zero,
      one_mul, Nat.sub_zero, Finset.prod_empty, mul_one, integral_const, probReal_univ, smul_eq_mul]
    rw [randInducedDensity_def]
  rw [hterm0]
  congr 1
  rw [Finset.sum_congr rfl fun E _ ↦ integral_const_mul _ _]
  let g (E : Finset (Sym2 V)) : ℝ :=
    coeff E * ∫ x : V → I, (∏ e ∈ E, Δ.edgeFactor x e) ∂(Measure.pi fun _ : V ↦ volume)
  have hpair_j (H : UnlabeledSubgraph V) :
      Set.PairwiseDisjoint ↑(Finset.range (H.edgeCount + 1)) (subgraphEdgeSets F H) := by
    intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro E h1 h2
    obtain ⟨_, _, _, _, hj1⟩ := (mem_subgraphEdgeSets F H j₁).mp h1
    obtain ⟨_, _, _, _, hj2⟩ := (mem_subgraphEdgeSets F H j₂).mp h2
    exact hne (hj1.symm.trans hj2)
  have hpair_H : Set.PairwiseDisjoint ↑(Finset.univ : Finset (UnlabeledSubgraph V))
      (fun H ↦ (Finset.range (H.edgeCount + 1)).biUnion (subgraphEdgeSets F H)) := by
    intro H₁ _ H₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro E h1 h2
    obtain ⟨j₁, _, hE1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨j₂, _, hE2⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨_, _, _, rfl, _⟩ := (mem_subgraphEdgeSets F H₁ j₁).mp hE1
    obtain ⟨_, _, _, hEq, _⟩ := (mem_subgraphEdgeSets F H₂ j₂).mp hE2
    exact hne hEq
  have hcover : Finset.univ.biUnion (fun H : UnlabeledSubgraph V ↦
        (Finset.range (H.edgeCount + 1)).biUnion (subgraphEdgeSets F H)) =
      Etop.powerset.erase ∅ := by
    ext E
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_powerset]
    constructor
    · rintro ⟨H, j, _, hEj⟩
      obtain ⟨hsub, _, hneE, _, _⟩ := (mem_subgraphEdgeSets F H j).mp hEj
      exact ⟨Finset.nonempty_iff_ne_empty.mp hneE, hsub⟩
    · rintro ⟨hE0, hEsub⟩
      have hdiag : ∀ e ∈ E, ¬ e.IsDiag :=
        fun e he ↦ SimpleGraph.not_isDiag_of_mem_edgeFinset (hEsub he)
      have hneE : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE0
      let H := UnlabeledSubgraph.mk E hdiag hneE
      refine ⟨H, #(E \ F.edgeFinset), ?_,
        (mem_subgraphEdgeSets F H _).mpr ⟨hEsub, hdiag, hneE, rfl, rfl⟩⟩
      rw [Finset.mem_range, UnlabeledSubgraph.edgeCount_mk]
      exact Nat.lt_succ_of_le (Finset.card_le_card Finset.sdiff_subset)
  have hfib : (∑ E ∈ Etop.powerset.erase ∅, g E) =
      ∑ H : UnlabeledSubgraph V, ∑ j ∈ Finset.range (H.edgeCount + 1),
        ∑ E ∈ subgraphEdgeSets F H j, g E := by
    calc (∑ E ∈ Etop.powerset.erase ∅, g E)
        = ∑ E ∈ Finset.univ.biUnion (fun H : UnlabeledSubgraph V ↦
            (Finset.range (H.edgeCount + 1)).biUnion (subgraphEdgeSets F H)), g E := by rw [hcover]
      _ = ∑ H : UnlabeledSubgraph V,
            ∑ E ∈ (Finset.range (H.edgeCount + 1)).biUnion (subgraphEdgeSets F H), g E :=
          Finset.sum_biUnion hpair_H
      _ = _ := Finset.sum_congr rfl fun H _ ↦ Finset.sum_biUnion (hpair_j H)
  rw [hfib]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [expansionPoly_eval, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm (E : Finset (Sym2 V)) (hE : E ∈ subgraphEdgeSets F H j) :
      g E = (-1 : ℝ) ^ j * (p : ℝ) ^ (#F.edgeFinset - (H.edgeCount - j)) *
          (1 - (p : ℝ)) ^ (((Fintype.card V).choose 2 - #F.edgeFinset) - j) * H.homDensity Δ := by
    obtain ⟨_, hdiag, hneE, rfl, hj⟩ := (mem_subgraphEdgeSets F H j).mp hE
    have hsplit := Finset.card_inter_add_card_sdiff E F.edgeFinset
    have hinter : #(E ∩ F.edgeFinset) = (UnlabeledSubgraph.mk E hdiag hneE).edgeCount - j := by
      rw [UnlabeledSubgraph.edgeCount_mk]; omega
    dsimp only [g]
    rw [← UnlabeledSubgraph.homDensity_mk_eq_integral E hdiag hneE Δ]
    simp only [coeff, hj, hinter]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, subgraphSplitCount_def]
  ring

/-- **Rational formula for the expansion polynomial** away from $p \in \{0, 1\}$:
$$P_{H, F}(p) = \frac{\mathrm{rand}(F, p)}{(p(1 - p))^{e(H)}}
\sum_{j=0}^{e(H)} (1 - p)^{e(H) - j} (-p)^j n_j(H, F).$$ -/
theorem expansionPoly_eval_eq_div (F : SimpleGraph V) (H : UnlabeledSubgraph V)
    {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    (expansionPoly F H).eval p =
      (randInducedDensity F p / (p * (1 - p)) ^ H.edgeCount) *
        ∑ j ∈ Finset.range (H.edgeCount + 1),
          (1 - p) ^ (H.edgeCount - j) * (-p) ^ j * (subgraphSplitCount F H j : ℝ) := by
  classical
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  rw [expansionPoly_eval, randInducedDensity_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ H.edgeCount := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hcnt : subgraphSplitCount F H j = 0
  · simp [hcnt]
  · obtain ⟨_, hE, hEbar⟩ := bounds_of_subgraphSplitCount_ne_zero F hcnt
    have hexp_p : p ^ #F.edgeFinset =
        p ^ (#F.edgeFinset - (H.edgeCount - j)) * p ^ (H.edgeCount - j) := by
      rw [← pow_add, Nat.sub_add_cancel hE]
    have hexp_q : (1 - p) ^ ((Fintype.card V).choose 2 - #F.edgeFinset) =
        (1 - p) ^ (((Fintype.card V).choose 2 - #F.edgeFinset) - j) * (1 - p) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hEbar]
    have hden : (p * (1 - p)) ^ H.edgeCount =
        p ^ (H.edgeCount - j) * p ^ j * ((1 - p) ^ (H.edgeCount - j) * (1 - p) ^ j) := by
      rw [mul_pow, ← pow_add, ← pow_add, Nat.sub_add_cancel hj_le]
    have hpow_neg : (-p) ^ j = (-1 : ℝ) ^ j * p ^ j := by rw [← mul_pow, neg_one_mul]
    rw [hexp_p, hexp_q, hden, hpow_neg]
    have hp_ne : p ^ (H.edgeCount - j) ≠ 0 := pow_ne_zero _ hp0
    have hq_ne : (1 - p) ^ j ≠ 0 := pow_ne_zero _ h1p
    have hp_ne2 : p ^ j ≠ 0 := pow_ne_zero _ hp0
    have hq_ne2 : (1 - p) ^ (H.edgeCount - j) ≠ 0 := pow_ne_zero _ h1p
    field_simp

/-- **Top-clique coefficient specialization**: for $m = |V| \ge 2$, the expansion polynomial of
$K_m$ is the constant polynomial $(-1)^{|\overline{E(F)}|}$. -/
theorem expansionPoly_topClique (F : SimpleGraph V) (hm : 2 ≤ Fintype.card V) :
    expansionPoly F (UnlabeledSubgraph.topClique hm) =
      Polynomial.C ((-1 : ℝ) ^ ((Fintype.card V).choose 2 -
        (by classical exact #F.edgeFinset))) := by
  classical
  let Km := UnlabeledSubgraph.topClique hm
  let j₀ := (Fintype.card V).choose 2 - #F.edgeFinset
  have hj₀_mem : j₀ ∈ Finset.range (Km.edgeCount + 1) := by
    rw [Finset.mem_range, UnlabeledSubgraph.edgeCount_topClique]
    exact Nat.lt_succ_of_le (Nat.sub_le _ _)
  have hdiag_top : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset, ¬ e.IsDiag :=
    fun _ he ↦ SimpleGraph.not_isDiag_of_mem_edgeFinset he
  have hne_top : (⊤ : SimpleGraph V).edgeFinset.Nonempty := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    exact ⟨s(a, b), by simp [hab]⟩
  have htop_eq : UnlabeledSubgraph.mk (⊤ : SimpleGraph V).edgeFinset hdiag_top hne_top = Km := by
    have hmem (v : V) : v ∈ edgeSupport (⊤ : SimpleGraph V).edgeFinset := by
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨w, hvw⟩ := exists_ne v
      exact mem_edgeSupport.mpr ⟨s(v, w), by simp [hvw.symm], by simp⟩
    let φ : supportGraph (⊤ : SimpleGraph V).edgeFinset ≃g (⊤ : SimpleGraph V) :=
      { toFun := fun u ↦ u.1, invFun := fun v ↦ ⟨v, hmem v⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_rel_iff' := fun {u v} ↦ by simp [supportGraph_adj] }
    obtain ⟨E', hd', hne', hEq⟩ := UnlabeledSubgraph.exists_repr Km
    have hcliq : Km.IsClique := UnlabeledSubgraph.isClique_topClique hm
    rw [hEq, UnlabeledSubgraph.isClique_mk] at hcliq
    have hcard : Fintype.card (edgeSupport E') = Fintype.card V := by
      have hv : Km.vertexCount = Fintype.card V := by
        dsimp only [Km]
        rw [UnlabeledSubgraph.topClique_eq_cliqueSubgraph,
          UnlabeledSubgraph.vertexCount_cliqueSubgraph]
      simpa [hEq] using hv
    let e0 : edgeSupport E' ≃ V :=
      (Fintype.equivFin (edgeSupport E')).trans ((finCongr hcard).trans (Fintype.equivFin V).symm)
    have ψ0 : supportGraph E' ≃g (⊤ : SimpleGraph V) :=
      { toEquiv := e0, map_rel_iff' := fun {u v} ↦ by rw [hcliq]; simp [e0.injective.eq_iff] }
    rw [hEq]
    exact UnlabeledSubgraph.mk_eq_mk_iff.mpr ⟨φ.trans ψ0.symm⟩
  have hE_eq_top {E : Finset (Sym2 V)} (hsub : E ⊆ (⊤ : SimpleGraph V).edgeFinset)
      (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (hne : E.Nonempty)
      (hEq : UnlabeledSubgraph.mk E hdiag hne = Km) : E = (⊤ : SimpleGraph V).edgeFinset := by
    have hcard_eq : E.card = #(⊤ : SimpleGraph V).edgeFinset := by
      have h1 := congrArg UnlabeledSubgraph.edgeCount hEq
      rw [UnlabeledSubgraph.edgeCount_mk, UnlabeledSubgraph.edgeCount_topClique,
        ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at h1
      exact h1
    exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
  have hsplit_eq (j : ℕ) : subgraphSplitCount F Km j = if j = j₀ then 1 else 0 := by
    split_ifs with hj
    · subst hj
      rw [subgraphSplitCount_def, Finset.card_eq_one]
      refine ⟨(⊤ : SimpleGraph V).edgeFinset, ?_⟩
      ext E; rw [Finset.mem_singleton, mem_subgraphEdgeSets]
      exact ⟨fun ⟨hsub, hdiag, hne, hEq, _⟩ ↦ hE_eq_top hsub hdiag hne hEq, by
        rintro rfl
        refine ⟨Finset.Subset.rfl, hdiag_top, hne_top, htop_eq, ?_⟩
        rw [Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono le_top),
          SimpleGraph.card_edgeFinset_top_eq_card_choose_two]⟩
    · by_contra hne0
      obtain ⟨E, hE⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
      obtain ⟨hsub, hdiag, hneE, hEq, hjE⟩ := (mem_subgraphEdgeSets F Km j).mp hE
      rw [hE_eq_top hsub hdiag hneE hEq,
        Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono le_top),
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at hjE
      exact hj hjE.symm
  have hexp : expansionPoly F Km = ∑ j ∈ Finset.range (Km.edgeCount + 1),
      Polynomial.C ((-1 : ℝ) ^ j * (subgraphSplitCount F Km j : ℝ)) *
        Polynomial.X ^ (#F.edgeFinset - (Km.edgeCount - j)) *
        (1 - Polynomial.X) ^ (((Fintype.card V).choose 2 - #F.edgeFinset) - j) := by
    dsimp only [expansionPoly]
  rw [hexp, ← Finset.add_sum_erase _ _ hj₀_mem]
  have hzero : (∑ j ∈ (Finset.range (Km.edgeCount + 1)).erase j₀,
        Polynomial.C ((-1 : ℝ) ^ j * (subgraphSplitCount F Km j : ℝ)) *
          Polynomial.X ^ (#F.edgeFinset - (Km.edgeCount - j)) *
          (1 - Polynomial.X) ^ (((Fintype.card V).choose 2 - #F.edgeFinset) - j)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hsplit_eq j]
      split_ifs with h
      · exact absurd h (Finset.ne_of_mem_erase hj)
      · simp
  rw [hzero, add_zero, hsplit_eq j₀]
  simp only [ite_true]
  have hexp1 : #F.edgeFinset - (Km.edgeCount - j₀) = 0 := by
    rw [UnlabeledSubgraph.edgeCount_topClique]
    have hle : #F.edgeFinset ≤ (Fintype.card V).choose 2 := F.card_edgeFinset_le_card_choose_two
    dsimp only [j₀]; omega
  rw [hexp1, Nat.sub_self, pow_zero, pow_zero, mul_one, mul_one, Nat.cast_one, mul_one]

/-- Evaluating `expansionPoly F (topClique hm)` at any `p : ℝ` yields `(-1) ^ |\overline{E(F)}|`. -/
@[simp]
theorem expansionPoly_eval_topClique (F : SimpleGraph V) [DecidableRel F.Adj]
    (hm : 2 ≤ Fintype.card V) (p : ℝ) :
    (expansionPoly F (UnlabeledSubgraph.topClique hm)).eval p =
      (-1 : ℝ) ^ ((Fintype.card V).choose 2 - #F.edgeFinset) := by
  classical
  rw [expansionPoly_topClique F hm, Polynomial.eval_C, card_edgeFinset_eq_natCard,
    card_edgeFinset_eq_natCard]

end Expansion

end Papers.arxiv_2306_13014
