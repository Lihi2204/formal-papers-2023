module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.SufficientCond

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Networks, Wheatstone Example, and Remark 14

Formalization of the opening of Section 3 (`sec:classes_of_nondeg_graphs`, up to Remark 14
`lem:rank_min_tree_size`) of Brandenberg and Stursberg, *Extremal solutions for Network Flow with
Differential Constraints -- A Generalization of Spanning Trees* (`arXiv:2308.07396v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_07396.mkWheatstoneExampleNetwork`,
  `Papers.arxiv_2308_07396.wheatstoneZeroExtreme_iff_ratio_ne`: Wheatstone counterexample.
- `Papers.arxiv_2308_07396.Network.IsFixedBoundsNonDegenerate`,
  `Papers.arxiv_2308_07396.IsWeightedGraphNonDegenerate`,
  `Papers.arxiv_2308_07396.Network.IsAlphaTreeNonDegenerate`,
  `Papers.arxiv_2308_07396.IsTopologyNonDegenerate`: non-degenerateness notions.
- `Papers.arxiv_2308_07396.card_le_two_imp_isFixedBoundsNonDegenerate`: non-degenerateness on at
  most `2` vertices.
- `Papers.arxiv_2308_07396.remark14_literal_counterexample`,
  `Papers.arxiv_2308_07396.rank_activeConstraintMatrix_eq_iff_exists_isFMaximal`,
  `Papers.arxiv_2308_07396.isFMaximal_iff_size_eq_rank_of_isAlphaTreeNonDegenerate`: Remark 14
  counterexample and sharp `f`-maximal repair.

## Source correspondence & formalization notes

Covers `ex:DC_nondeg_fails`, `def:DC_nondeg_extremal_rep`, and `lem:rank_min_tree_size` from
`Paper-Flows.tex`.

In Remark 14 (`lem:rank_min_tree_size`, line 975), the literal equivalence between active
constraint rank `k` and existence of an arbitrary conforming alpha-forest of size `k` fails on
`k2Network` at `-2` with `F := ⟨∅, ∅⟩` (`remark14_literal_counterexample`); restricting to
`f`-maximal alpha-forests yields the exact equivalence
(`rank_activeConstraintMatrix_eq_iff_exists_isFMaximal`).
-/

public section

open Matrix

namespace Papers.arxiv_2308_07396

/-! ### 1. Wheatstone Diamond Degeneracy Example (`ex:DC_nondeg_fails`) -/

section WheatstoneExample

/-- Parametric Wheatstone diamond network (`0 = w, 1 = v, 2 = s, 3 = t`) with active zero
bounds on bridge edge `0 = (0, 1)` and active vertices `{0, 1}`, and infinite bounds elsewhere. -/
@[expose]
def mkWheatstoneExampleNetwork (b : Fin 5 → ℝ) (hb : ∀ e, 0 < b e) : Network (Fin 4) (Fin 5) :=
  mkWheatstoneNetwork b hb
    ![((0 : ℝ) : WithBot ℝ), ((0 : ℝ) : WithBot ℝ), ⊥, ⊥]
    ![((0 : ℝ) : WithTop ℝ), ((0 : ℝ) : WithTop ℝ), ⊤, ⊤] (fun v ↦ by fin_cases v <;> simp)
    ![((0 : ℝ) : WithBot ℝ), ⊥, ⊥, ⊥, ⊥] ![((0 : ℝ) : WithTop ℝ), ⊤, ⊤, ⊤, ⊤]
    (fun e ↦ by fin_cases e <;> simp)

theorem mkWheatstoneExampleNetwork_def (b : Fin 5 → ℝ) (hb : ∀ e, 0 < b e) :
    mkWheatstoneExampleNetwork b hb =
      mkWheatstoneNetwork b hb
        ![((0 : ℝ) : WithBot ℝ), ((0 : ℝ) : WithBot ℝ), ⊥, ⊥]
        ![((0 : ℝ) : WithTop ℝ), ((0 : ℝ) : WithTop ℝ), ⊤, ⊤] (fun v ↦ by fin_cases v <;> simp)
        ![((0 : ℝ) : WithBot ℝ), ⊥, ⊥, ⊥, ⊥] ![((0 : ℝ) : WithTop ℝ), ⊤, ⊤, ⊤, ⊤]
        (fun e ↦ by fin_cases e <;> simp) := rfl

@[simp] theorem mkWheatstoneExampleNetwork_src (b : Fin 5 → ℝ) (hb : ∀ e, 0 < b e) :
    (mkWheatstoneExampleNetwork b hb).src = wheatstoneSrc := rfl
@[simp] theorem mkWheatstoneExampleNetwork_dst (b : Fin 5 → ℝ) (hb : ∀ e, 0 < b e) :
    (mkWheatstoneExampleNetwork b hb).dst = wheatstoneDst := rfl
@[simp] theorem mkWheatstoneExampleNetwork_b (b : Fin 5 → ℝ) (hb : ∀ e, 0 < b e) :
    (mkWheatstoneExampleNetwork b hb).b = b := rfl
@[simp] theorem mkWheatstoneExampleNetwork_pLower (b : Fin 5 → ℝ) (hb : ∀ e, 0 < b e) :
    (mkWheatstoneExampleNetwork b hb).pLower =
      ![((0 : ℝ) : WithBot ℝ), ((0 : ℝ) : WithBot ℝ), ⊥, ⊥] := rfl
@[simp] theorem mkWheatstoneExampleNetwork_pUpper (b : Fin 5 → ℝ) (hb : ∀ e, 0 < b e) :
    (mkWheatstoneExampleNetwork b hb).pUpper =
      ![((0 : ℝ) : WithTop ℝ), ((0 : ℝ) : WithTop ℝ), ⊤, ⊤] := rfl
@[simp] theorem mkWheatstoneExampleNetwork_fLower (b : Fin 5 → ℝ) (hb : ∀ e, 0 < b e) :
    (mkWheatstoneExampleNetwork b hb).fLower =
      ![((0 : ℝ) : WithBot ℝ), ⊥, ⊥, ⊥, ⊥] := rfl
@[simp] theorem mkWheatstoneExampleNetwork_fUpper (b : Fin 5 → ℝ) (hb : ∀ e, 0 < b e) :
    (mkWheatstoneExampleNetwork b hb).fUpper =
      ![((0 : ℝ) : WithTop ℝ), ⊤, ⊤, ⊤, ⊤] := rfl

/-- The zero flow is feasible in `mkWheatstoneExampleNetwork b hb`. -/
theorem wheatstoneExample_zero_mem_diffFlowPolytope (b : Fin 5 → ℝ) (hb : ∀ e, 0 < b e) :
    (0 : Fin 5 → ℝ) ∈ (mkWheatstoneExampleNetwork b hb).diffFlowPolytope := by
  refine ⟨⟨0, by ext e; simp⟩, fun v ↦ ?_, fun e ↦ ?_⟩ <;>
    [fin_cases v <;> simp; fin_cases e <;> simp]

/-- `F := ⟨{0}, {0, 1}⟩` is an alpha-tree in `mkWheatstoneExampleNetwork b hb` via the paper's
orientation map `α(0) = 3` (`w → t`) and `α(1) = 2` (`v → s`). -/
theorem wheatstoneExample_alphaTree (b : Fin 5 → ℝ) (hb : ∀ e, 0 < b e) :
    IsAlphaTree (mkWheatstoneExampleNetwork b hb) ⟨{0}, {0, 1}⟩ := by
  let G := mkWheatstoneExampleNetwork b hb
  let F : AlphaForest (Fin 4) (Fin 5) := ⟨{0}, {0, 1}⟩
  let α : F.vertexSet → Fin 5 := fun v ↦ if v.1 = 0 then 3 else 2
  have hα_inj : Function.Injective α := fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl <;> first | rfl | simp [α] at h
  have hα_inc : ∀ v : F.vertexSet, α v ∉ F.edgeSet ∧
      (G.src (α v) = v.1 ∨ G.dst (α v) = v.1) := fun ⟨v, hv⟩ ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact ⟨by simp [F, α], Or.inl (by simp [G, α])⟩
  let S : Finset (Fin 5) := {0, 2, 3}
  have hS_eq : F.edgeSet ∪ Finset.univ.image α = S := by
    ext e
    simp only [F, S, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_insert, α]
    constructor
    · rintro (rfl | ⟨⟨v, hv⟩, rfl⟩)
      · exact Or.inl rfl
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Or.inr (Or.inr rfl)
        · simp [Finset.mem_singleton.mp hv']
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨1, by simp⟩, rfl⟩
      · exact Or.inr ⟨⟨0, by simp⟩, rfl⟩
  have hconn : (edgeInducedGraph G S).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun v ↦ ?_⟩
    have h01 : (edgeInducedGraph G S).Adj 0 1 :=
      ⟨by decide, 0, by simp [S], Or.inl ⟨by simp [G], by simp [G]⟩⟩
    have h12 : (edgeInducedGraph G S).Adj 1 2 :=
      ⟨by decide, 2, by simp [S], Or.inl ⟨by simp [G], by simp [G]⟩⟩
    have h03 : (edgeInducedGraph G S).Adj 0 3 :=
      ⟨by decide, 3, by simp [S], Or.inl ⟨by simp [G], by simp [G]⟩⟩
    fin_cases v <;> [exact SimpleGraph.Reachable.rfl; exact h01.reachable;
      exact h01.reachable.trans h12.reachable; exact h03.reachable]
  have hcard_S : Nat.card (edgeInducedGraph G S).edgeSet + 1 = Nat.card (Fin 4) := by
    change (edgeInducedGraph G S).edgeSet.ncard + 1 = Nat.card (Fin 4)
    rw [ncard_edgeSet_edgeInducedGraph, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
  have hacyc : (edgeInducedGraph G (F.edgeSet ∪ Finset.univ.image α)).IsAcyclic := by
    rw [hS_eq]; exact (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard_S⟩).isAcyclic
  exact (isAlphaTree_iff_size_eq G F).mpr
    ⟨⟨α, hα_inj, hα_inc, hacyc⟩, by simp [F, AlphaForest.size_def]⟩

/-- The zero flow conforms with `⟨{0}, {0, 1}⟩` in `mkWheatstoneExampleNetwork b hb`. -/
theorem wheatstoneExample_conformsWith (b : Fin 5 → ℝ) (hb : ∀ e, 0 < b e) :
    ConformsWith (mkWheatstoneExampleNetwork b hb) ⟨{0}, {0, 1}⟩ 0 := by
  refine ⟨fun e he ↦ ?_, fun v hv ↦ ?_⟩
  · rw [Finset.mem_singleton.mp he]; left; simp
  · have h0v : (-((mkWheatstoneExampleNetwork b hb).incidenceMatrix *ᵥ (0 : Fin 5 → ℝ)) v) = 0 := by
      rw [Matrix.mulVec_zero]; simp
    rw [h0v]
    rcases Finset.mem_insert.mp hv with rfl | hv' <;>
      [exact Or.inl (by simp); exact Or.inl (by rw [Finset.mem_singleton.mp hv']; simp)]

private lemma wheatstoneExample_neg_incidence_mulVec (b : Fin 5 → ℝ) (hb : ∀ e, 0 < b e)
    (f : Fin 5 → ℝ) :
    -((mkWheatstoneExampleNetwork b hb).incidenceMatrix *ᵥ f) 0 = f 0 + f 1 + f 3 ∧
      -((mkWheatstoneExampleNetwork b hb).incidenceMatrix *ᵥ f) 1 = f 2 + f 4 - f 0 := by
  constructor <;>
    (simp only [mulVec, dotProduct, Network.incidenceMatrix_apply, Fin.sum_univ_five,
      mkWheatstoneExampleNetwork_src, mkWheatstoneExampleNetwork_dst, wheatstoneSrc_apply,
      wheatstoneDst_apply]; norm_num; ring)

/-- Exact extremality characterization for `0` in `mkWheatstoneExampleNetwork b hb`
(`ex:DC_nondeg_fails`): `0` is an extreme point iff `b 3 / b 1 ≠ b 4 / b 2`. -/
theorem wheatstoneZeroExtreme_iff_ratio_ne (b : Fin 5 → ℝ) (hb : ∀ e, 0 < b e) :
    (0 : Fin 5 → ℝ) ∈ Set.extremePoints ℝ (mkWheatstoneExampleNetwork b hb).diffFlowPolytope ↔
      b 3 / b 1 ≠ b 4 / b 2 := by
  let G := mkWheatstoneExampleNetwork b hb
  have hz := wheatstoneExample_zero_mem_diffFlowPolytope b hb
  rw [mem_extremePoints_diffFlowPolytope_iff_not_exists_perturbation G hz]
  have hb1 : b 1 ≠ 0 := (hb 1).ne'
  have hb2 : b 2 ≠ 0 := (hb 2).ne'
  have hratio : b 3 / b 1 = b 4 / b 2 ↔ b 3 * b 2 = b 4 * b 1 := div_eq_div_iff hb1 hb2
  constructor
  · intro hno heq
    rw [hratio] at heq
    let φ : Fin 4 → ℝ := ![0, 0, b 3, -b 1]
    let g : Fin 5 → ℝ := G.elasticityMatrixᵀ *ᵥ φ
    have hg0 : g 0 = 0 := by simp [g, G, φ]
    have hg1 : g 1 = b 1 * b 3 := by simp [g, G, φ]
    have hg2 : g 2 = b 2 * b 3 := by simp [g, G, φ]
    have hg3 : g 3 = b 3 * (-b 1) := by simp [g, G, φ]
    have hg4 : g 4 = b 4 * (-b 1) := by simp [g, G, φ]
    have hgne : g ≠ 0 := fun h ↦ mul_ne_zero hb1 (hb 3).ne' (by simpa [hg1] using congrFun h 1)
    obtain ⟨hv0, hv1⟩ := wheatstoneExample_neg_incidence_mulVec b hb g
    have hv0_0 : -(G.incidenceMatrix *ᵥ g) 0 = 0 := by rw [hv0, hg0, hg1, hg3]; ring
    have hv1_0 : -(G.incidenceMatrix *ᵥ g) 1 = 0 := by rw [hv1, hg0, hg2, hg4]; linarith
    have hv0_neg : -(G.incidenceMatrix *ᵥ (-g)) 0 = 0 := by
      rw [Matrix.mulVec_neg, Pi.neg_apply]; linarith
    have hv1_neg : -(G.incidenceMatrix *ᵥ (-g)) 1 = 0 := by
      rw [Matrix.mulVec_neg, Pi.neg_apply]; linarith
    have hmem : ∀ (φ' : Fin 4 → ℝ) (g' : Fin 5 → ℝ), G.elasticityMatrixᵀ *ᵥ φ' = g' → g' 0 = 0 →
        -(G.incidenceMatrix *ᵥ g') 0 = 0 → -(G.incidenceMatrix *ᵥ g') 1 = 0 →
        g' ∈ G.diffFlowPolytope := fun φ' g' hdiff hg'0 h0 h1 ↦ by
      refine ⟨⟨φ', hdiff⟩, fun v ↦ ?_, fun e ↦ ?_⟩
      · fin_cases v
        · change (G.pLower 0 : EReal) ≤ ((-(G.incidenceMatrix *ᵥ g') 0 : ℝ) : EReal) ∧
            ((-(G.incidenceMatrix *ᵥ g') 0 : ℝ) : EReal) ≤ (G.pUpper 0 : EReal)
          rw [h0]; simp [G]
        · change (G.pLower 1 : EReal) ≤ ((-(G.incidenceMatrix *ᵥ g') 1 : ℝ) : EReal) ∧
            ((-(G.incidenceMatrix *ᵥ g') 1 : ℝ) : EReal) ≤ (G.pUpper 1 : EReal)
          rw [h1]; simp [G]
        · simp [G]
        · simp [G]
      · fin_cases e <;> simp [G, hg'0]
    exact hno ⟨g, hgne, G.isDiffFlow_elasticity_mulVec φ,
      by simpa [zero_add] using (hmem φ g rfl hg0 hv0_0 hv1_0),
      by simpa [zero_sub] using (hmem (-φ) (-g) (by rw [Matrix.mulVec_neg])
        (by simp [hg0]) hv0_neg hv1_neg)⟩
  · rintro hne ⟨g, hg0, hgdiff, hplus, hminus⟩
    rw [Network.isDiffFlow_iff_exists_elasticity_mulVec] at hgdiff
    rcases hgdiff with ⟨φ, rfl⟩
    have hg_e0 : (G.elasticityMatrixᵀ *ᵥ φ) 0 = 0 :=
      perturbation_eq_zero_on_activeEdgeSet G hplus hminus
        ((mem_activeEdgeSet_iff G 0 0).mpr (Or.inl (by simp [G])))
    have hv_tight : ∀ v : Fin 4, v = 0 ∨ v = 1 →
        -(G.incidenceMatrix *ᵥ (G.elasticityMatrixᵀ *ᵥ φ)) v = 0 := fun v hv ↦ by
      have h0 : -(G.incidenceMatrix *ᵥ (0 : Fin 5 → ℝ)) v = 0 := by rw [Matrix.mulVec_zero]; simp
      have ha : v ∈ activeVertexSet G 0 := (mem_activeVertexSet_iff G 0 v).mpr (Or.inl (by
        rcases hv with rfl | rfl <;> [rw [h0]; rw [h0]] <;> simp [G]))
      have hn := perturbation_nodal_eq_zero_on_activeVertexSet G hplus hminus ha
      change -((G.incidenceMatrix *ᵥ (G.elasticityMatrixᵀ *ᵥ φ)) v) = 0; rw [hn, neg_zero]
    have hv0_tight := hv_tight 0 (Or.inl rfl)
    have hv1_tight := hv_tight 1 (Or.inr rfl)
    have hφ01 : φ 1 = φ 0 := by
      simp only [G, Network.elasticityMatrix_transpose_mulVec_apply, mkWheatstoneExampleNetwork_b,
        mkWheatstoneExampleNetwork_dst, mkWheatstoneExampleNetwork_src, wheatstoneDst_apply,
        wheatstoneSrc_apply, Matrix.cons_val_zero] at hg_e0
      linarith [(mul_eq_zero.mp hg_e0).resolve_left (hb 0).ne']
    obtain ⟨hv0, hv1⟩ := wheatstoneExample_neg_incidence_mulVec b hb (G.elasticityMatrixᵀ *ᵥ φ)
    change -(G.incidenceMatrix *ᵥ (G.elasticityMatrixᵀ *ᵥ φ)) 0 = _ at hv0
    change -(G.incidenceMatrix *ᵥ (G.elasticityMatrixᵀ *ᵥ φ)) 1 = _ at hv1
    have eq1 : b 1 * (φ 2 - φ 0) + b 3 * (φ 3 - φ 0) = 0 := by
      have he1 : (G.elasticityMatrixᵀ *ᵥ φ) 1 = b 1 * (φ 2 - φ 0) := by
        simp [G, Network.elasticityMatrix_transpose_mulVec_apply]
      have he3 : (G.elasticityMatrixᵀ *ᵥ φ) 3 = b 3 * (φ 3 - φ 0) := by
        simp [G, Network.elasticityMatrix_transpose_mulVec_apply]
      linarith
    have eq2 : b 2 * (φ 2 - φ 0) + b 4 * (φ 3 - φ 0) = 0 := by
      have he2 : (G.elasticityMatrixᵀ *ᵥ φ) 2 = b 2 * (φ 2 - φ 0) := by
        simp [G, Network.elasticityMatrix_transpose_mulVec_apply, hφ01]
      have he4 : (G.elasticityMatrixᵀ *ᵥ φ) 4 = b 4 * (φ 3 - φ 0) := by
        simp [G, Network.elasticityMatrix_transpose_mulVec_apply, hφ01]
      linarith
    have hdet : b 1 * b 4 - b 2 * b 3 ≠ 0 := fun h ↦ hne (hratio.mpr (by linarith))
    have hdiff3 : φ 3 - φ 0 = 0 := by
      have hmul : (b 1 * b 4 - b 2 * b 3) * (φ 3 - φ 0) =
          b 1 * (b 2 * (φ 2 - φ 0) + b 4 * (φ 3 - φ 0)) -
          b 2 * (b 1 * (φ 2 - φ 0) + b 3 * (φ 3 - φ 0)) := by ring
      rw [eq2, eq1, mul_zero, mul_zero, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hdet
    have hdiff2 : φ 2 - φ 0 = 0 := by
      rw [hdiff3, mul_zero, add_zero] at eq1
      exact (mul_eq_zero.mp eq1).resolve_left hb1
    have hconst : φ = fun _ ↦ φ 0 := funext fun v ↦ by
      fin_cases v <;> [rfl; exact hφ01; exact sub_eq_zero.mp hdiff2; exact sub_eq_zero.mp hdiff3]
    exact hg0 (funext fun e ↦ by rw [G.elasticityMatrix_transpose_mulVec_apply, hconst]; simp)

/-- Balanced `wheatstoneNetwork` (`b = ![1, 1, 2, 1, 2]`) matches `mkWheatstoneExampleNetwork`
and fails extremality at `0` because `1 / 1 = 2 / 2`. -/
theorem wheatstoneNetwork_not_extreme_via_ratio :
    (0 : Fin 5 → ℝ) ∉ Set.extremePoints ℝ wheatstoneNetwork.diffFlowPolytope := by
  have heq : wheatstoneNetwork =
      mkWheatstoneExampleNetwork ![1, 1, 2, 1, 2] (fun e ↦ by fin_cases e <;> norm_num) := rfl
  rw [heq, wheatstoneZeroExtreme_iff_ratio_ne]; norm_num

/-- Unbalanced Wheatstone example with `b = ![1, 1, 1, 1, 2]`: `0` IS an extreme point since
`1 / 1 ≠ 2 / 1`. -/
theorem wheatstoneUnbalanced_zero_extreme :
    let b : Fin 5 → ℝ := ![1, 1, 1, 1, 2]
    let hb : ∀ e, 0 < b e := fun e ↦ by fin_cases e <;> dsimp [b] <;> norm_num
    let G := mkWheatstoneExampleNetwork b hb
    IsAlphaTree G ⟨{0}, {0, 1}⟩ ∧ ConformsWith G ⟨{0}, {0, 1}⟩ 0 ∧
      (0 : Fin 5 → ℝ) ∈ Set.extremePoints ℝ G.diffFlowPolytope := by
  intro b hb G
  refine ⟨wheatstoneExample_alphaTree b hb, wheatstoneExample_conformsWith b hb, ?_⟩
  rw [wheatstoneZeroExtreme_iff_ratio_ne b hb]; norm_num [b]

end WheatstoneExample

/-! ### 2. Non-Degenerateness Definitions (`def:DC_nondeg_extremal_rep`) -/

section NonDegenerateDefs

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A network `G` is non-degenerate at its fixed bounds `(p⁻, p⁺, f⁻, f⁺)` if every feasible
differential flow is extremal iff it admits a conforming alpha-tree. -/
@[expose]
def Network.IsFixedBoundsNonDegenerate (G : Network V E) : Prop :=
  ∀ f ∈ G.diffFlowPolytope, f ∈ Set.extremePoints ℝ G.diffFlowPolytope ↔
    ∃ F : AlphaForest V E, IsAlphaTree G F ∧ ConformsWith G F f

theorem isFixedBoundsNonDegenerate_def (G : Network V E) :
    G.IsFixedBoundsNonDegenerate = (∀ f ∈ G.diffFlowPolytope,
      f ∈ Set.extremePoints ℝ G.diffFlowPolytope ↔
        ∃ F : AlphaForest V E, IsAlphaTree G F ∧ ConformsWith G F f) := rfl

@[simp, grind =]
theorem isFixedBoundsNonDegenerate_iff (G : Network V E) :
    G.IsFixedBoundsNonDegenerate ↔ ∀ f ∈ G.diffFlowPolytope,
      f ∈ Set.extremePoints ℝ G.diffFlowPolytope ↔
        ∃ F : AlphaForest V E, IsAlphaTree G F ∧ ConformsWith G F f := Iff.rfl

/-- Fixed-bounds non-degenerateness holds iff every conforming alpha-tree witnesses extremality. -/
theorem isFixedBoundsNonDegenerate_iff_conformsWith_imp_extreme (G : Network V E) :
    G.IsFixedBoundsNonDegenerate ↔
      ∀ f ∈ G.diffFlowPolytope, ∀ F : AlphaForest V E,
        IsAlphaTree G F → ConformsWith G F f → f ∈ Set.extremePoints ℝ G.diffFlowPolytope := by
  rw [isFixedBoundsNonDegenerate_iff]
  exact ⟨fun h f hf F hF hc ↦ (h f hf).mpr ⟨F, hF, hc⟩,
    fun h f hf ↦ ⟨fun hext ↦ exists_isAlphaTree_conformsWith_of_mem_extremePoints G hext,
      fun ⟨F, hF, hc⟩ ↦ h f hf F hF hc⟩⟩

/-- A weighted directed graph `(V, E, b)` is alpha-tree non-degenerate if every network with that
underlying weighted graph is non-degenerate regardless of its bounds (`def:DC_nondeg_extremal_rep`).
-/
@[expose]
def IsWeightedGraphNonDegenerate (src dst : E → V) (b : E → ℝ) : Prop :=
  ∀ G : Network V E, G.src = src → G.dst = dst → G.b = b → G.IsFixedBoundsNonDegenerate

theorem isWeightedGraphNonDegenerate_def (src dst : E → V) (b : E → ℝ) :
    IsWeightedGraphNonDegenerate src dst b =
      (∀ G : Network V E, G.src = src → G.dst = dst → G.b = b →
        G.IsFixedBoundsNonDegenerate) := rfl

@[simp, grind =]
theorem isWeightedGraphNonDegenerate_iff (src dst : E → V) (b : E → ℝ) :
    IsWeightedGraphNonDegenerate src dst b ↔ ∀ G : Network V E,
      G.src = src → G.dst = dst → G.b = b → G.IsFixedBoundsNonDegenerate := Iff.rfl

/-- Perturbation-free characterization of `IsWeightedGraphNonDegenerate`. -/
theorem isWeightedGraphNonDegenerate_iff_conformsWith_imp_extreme
    (src dst : E → V) (b : E → ℝ) :
    IsWeightedGraphNonDegenerate src dst b ↔
      ∀ G : Network V E, G.src = src → G.dst = dst → G.b = b →
        ∀ f ∈ G.diffFlowPolytope, ∀ F : AlphaForest V E,
          IsAlphaTree G F → ConformsWith G F f → f ∈ Set.extremePoints ℝ G.diffFlowPolytope := by
  simp only [isWeightedGraphNonDegenerate_iff,
    isFixedBoundsNonDegenerate_iff_conformsWith_imp_extreme]

/-- A network `G` is alpha-tree non-degenerate if `(G.src, G.dst, G.b)` is alpha-tree
non-degenerate (`def:DC_nondeg_extremal_rep`). -/
@[expose]
def Network.IsAlphaTreeNonDegenerate (G : Network V E) : Prop :=
  IsWeightedGraphNonDegenerate G.src G.dst G.b

theorem isAlphaTreeNonDegenerate_def (G : Network V E) :
    G.IsAlphaTreeNonDegenerate = IsWeightedGraphNonDegenerate G.src G.dst G.b := rfl

@[simp, grind =]
theorem isAlphaTreeNonDegenerate_iff (G : Network V E) :
    G.IsAlphaTreeNonDegenerate ↔ IsWeightedGraphNonDegenerate G.src G.dst G.b := Iff.rfl

/-- An alpha-tree non-degenerate network is in particular fixed-bounds non-degenerate. -/
theorem Network.IsAlphaTreeNonDegenerate.isFixedBoundsNonDegenerate {G : Network V E}
    (h : G.IsAlphaTreeNonDegenerate) : G.IsFixedBoundsNonDegenerate := h G rfl rfl rfl

/-- Characterization of `Network.IsAlphaTreeNonDegenerate` via conforming alpha-trees. -/
theorem isAlphaTreeNonDegenerate_iff_conformsWith_imp_extreme (G : Network V E) :
    G.IsAlphaTreeNonDegenerate ↔
      ∀ G' : Network V E, G'.src = G.src → G'.dst = G.dst → G'.b = G.b →
        ∀ f ∈ G'.diffFlowPolytope, ∀ F : AlphaForest V E,
          IsAlphaTree G' F → ConformsWith G' F f → f ∈ Set.extremePoints ℝ G'.diffFlowPolytope :=
  isWeightedGraphNonDegenerate_iff_conformsWith_imp_extreme G.src G.dst G.b

/-- A directed graph topology `(src, dst)` is non-degenerate if every network with that underlying
graph is non-degenerate for all positive elasticities `b > 0` and all bounds. -/
@[expose]
def IsTopologyNonDegenerate (src dst : E → V) : Prop :=
  ∀ G : Network V E, G.src = src → G.dst = dst → G.IsFixedBoundsNonDegenerate

theorem isTopologyNonDegenerate_def (src dst : E → V) :
    IsTopologyNonDegenerate src dst =
      (∀ G : Network V E, G.src = src → G.dst = dst → G.IsFixedBoundsNonDegenerate) := rfl

@[simp, grind =]
theorem isTopologyNonDegenerate_iff (src dst : E → V) :
    IsTopologyNonDegenerate src dst ↔
      ∀ G : Network V E, G.src = src → G.dst = dst → G.IsFixedBoundsNonDegenerate := Iff.rfl

/-- Equivalence between `IsTopologyNonDegenerate` and `IsAlphaTreeNonDegenerate` for every
network on `(src, dst)`. -/
theorem isTopologyNonDegenerate_iff_forall_isAlphaTreeNonDegenerate (src dst : E → V) :
    IsTopologyNonDegenerate src dst ↔
      ∀ G : Network V E, G.src = src → G.dst = dst → G.IsAlphaTreeNonDegenerate :=
  ⟨fun h _ hsrc hdst G' hsrc' hdst' _ ↦ h G' (hsrc'.trans hsrc) (hdst'.trans hdst),
   fun h G hsrc hdst ↦ (h G hsrc hdst).isFixedBoundsNonDegenerate⟩

/-- Equivalence between `IsTopologyNonDegenerate` and `IsWeightedGraphNonDegenerate` for every
elasticity vector `b`. -/
theorem isTopologyNonDegenerate_iff_forall_weightedGraph (src dst : E → V) :
    IsTopologyNonDegenerate src dst ↔ ∀ b : E → ℝ, IsWeightedGraphNonDegenerate src dst b :=
  ⟨fun h _ G hsrc hdst _ ↦ h G hsrc hdst, fun h G hsrc hdst ↦ h G.b G hsrc hdst rfl⟩

/-- `wheatstoneNetwork` is neither fixed-bounds non-degenerate nor alpha-tree non-degenerate. -/
theorem wheatstoneNetwork_not_isFixedBoundsNonDegenerate :
    ¬ wheatstoneNetwork.IsFixedBoundsNonDegenerate := fun h ↦ by
  obtain ⟨hF, hconf, hnot⟩ := wheatstoneNetwork_alphaTree_conformsWith
  exact hnot ((h 0 wheatstoneNetwork_zero_mem_diffFlowPolytope).mpr ⟨⟨{0}, {0, 1}⟩, hF, hconf⟩)

theorem wheatstoneNetwork_not_isAlphaTreeNonDegenerate :
    ¬ wheatstoneNetwork.IsAlphaTreeNonDegenerate :=
  fun h ↦ wheatstoneNetwork_not_isFixedBoundsNonDegenerate h.isFixedBoundsNonDegenerate

theorem not_isTopologyNonDegenerate_wheatstone :
    ¬ IsTopologyNonDegenerate wheatstoneSrc wheatstoneDst :=
  fun h ↦ wheatstoneNetwork_not_isFixedBoundsNonDegenerate (h wheatstoneNetwork rfl rfl)

end NonDegenerateDefs

/-! ### 3. Remark 14 (`lem:rank_min_tree_size`) Counterexample and Sharp Repair -/

section Remark14

/-- Every network on at most `2` vertices is fixed-bounds non-degenerate. -/
theorem card_le_two_imp_isFixedBoundsNonDegenerate {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (hcard : Fintype.card V ≤ 2) (G : Network V E) :
    G.IsFixedBoundsNonDegenerate := by
  rw [isFixedBoundsNonDegenerate_iff_conformsWith_imp_extreme]
  intro f hf F hF hconf
  have hsz := ((isAlphaTree_iff_size_eq G F).mp hF).2
  have hVcard : F.vertexSet.card ≤ 1 := by rw [AlphaForest.size_def] at hsz; omega
  exact extremePoint_of_isAlphaTree_conformsWith_component_subsingleton G hf hF hconf
    fun u hu v hv _ ↦ Finset.card_le_one.mp hVcard u hu v hv

/-- Counterexample refuting the literal wording of Remark 14 (`lem:rank_min_tree_size`): even on
the non-degenerate network `k2Network` at `f ≡ -2`, the active constraint matrix has rank `1`, yet
the empty alpha-forest `⟨∅, ∅⟩` conforms with `f` and has size `0 ≠ 1`. -/
theorem remark14_literal_counterexample :
    let f : Fin 1 → ℝ := fun _ ↦ -2
    let F : AlphaForest (Fin 2) (Fin 1) := ⟨∅, ∅⟩
    k2Network.IsAlphaTreeNonDegenerate ∧ f ∈ k2Network.diffFlowPolytope ∧
      (activeConstraintMatrix k2Network
        (activeEdgeSet k2Network f) (activeVertexSet k2Network f)).rank = 1 ∧
      IsAlphaForest k2Network F ∧ ConformsWith k2Network F f ∧ F.size = 0 ∧ F.size ≠ 1 := by
  intro f F
  have hnd : k2Network.IsAlphaTreeNonDegenerate :=
    fun G _ _ _ ↦ card_le_two_imp_isFixedBoundsNonDegenerate (by decide) G
  obtain ⟨hext, _, _⟩ := k2Network_extremePoint_conformsWith
  have hf_mem : f ∈ k2Network.diffFlowPolytope := extremePoints_subset hext
  obtain ⟨E_star, hEsub, V_star, hVsub, _, hrank_star⟩ :=
    (mem_extremePoints_diffFlowPolytope_iff_active_rank k2Network hf_mem).mp hext
  have hle_rank : (activeConstraintMatrix k2Network E_star V_star).rank ≤
      (activeConstraintMatrix k2Network
        (activeEdgeSet k2Network f) (activeVertexSet k2Network f)).rank := by
    rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
    refine Submodule.finrank_mono (Submodule.span_mono ?_)
    rintro _ ⟨⟨e, he⟩ | ⟨v, hv⟩, rfl⟩
    · exact ⟨Sum.inl ⟨e, hEsub he⟩, rfl⟩
    · exact ⟨Sum.inr ⟨v, hVsub hv⟩, rfl⟩
  have hrank_le : (activeConstraintMatrix k2Network
      (activeEdgeSet k2Network f) (activeVertexSet k2Network f)).rank ≤ 1 := by
    simpa using activeConstraintMatrix_rank_le k2Network
      (activeEdgeSet k2Network f) (activeVertexSet k2Network f)
  have hrank_eq : (activeConstraintMatrix k2Network
      (activeEdgeSet k2Network f) (activeVertexSet k2Network f)).rank = 1 := by
    simp only [Fintype.card_fin] at hrank_star; omega
  exact ⟨hnd, hf_mem, hrank_eq, ⟨fun v ↦ (Finset.notMem_empty v.1 v.2).elim,
    fun v ↦ (Finset.notMem_empty v.1 v.2).elim, fun v ↦ (Finset.notMem_empty v.1 v.2).elim,
    SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩,
    ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ h ↦ absurd h (Finset.notMem_empty _)⟩,
    rfl, by decide⟩

section Remark14Repair

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private lemma row_rank_eq_card_imp_linearIndependent {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (h : M.rank = Fintype.card m) : LinearIndependent ℝ M.row := by
  rw [Matrix.rank_eq_finrank_span_row] at h
  exact linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Set.finrank, h])

/-- In an alpha-tree non-degenerate network, every alpha-forest conforming with `f` has size at
most the rank of `activeConstraintMatrix G (activeEdgeSet G f) (activeVertexSet G f)`. -/
theorem ConformsWith.size_le_rank_of_isAlphaTreeNonDegenerate (G : Network V E)
    (hnd : G.IsAlphaTreeNonDegenerate) {f : E → ℝ} (hf : f ∈ G.diffFlowPolytope)
    {F : AlphaForest V E} (hF : IsAlphaForest G F) (hconf : ConformsWith G F f) :
    F.size ≤ (activeConstraintMatrix G (activeEdgeSet G f) (activeVertexSet G f)).rank := by
  classical
  obtain ⟨F', hF', hEsub, hVeq⟩ := hF.exists_isAlphaTree_superset
  let E_act := activeEdgeSet G f; let V_act := activeVertexSet G f
  let E_add : Finset E := F'.edgeSet \ E_act
  let G' : Network V E :=
    { src := G.src, dst := G.dst, noLoop := G.noLoop, antiSymm := G.antiSymm,
      weaklyConnected := G.weaklyConnected, b := G.b, hb := G.hb, pLower := G.pLower,
      pUpper := G.pUpper, hp := G.hp,
      fLower := fun e ↦ if e ∈ E_add then ((f e : ℝ) : WithBot ℝ) else G.fLower e,
      fUpper := fun e ↦ if e ∈ E_add then ((f e : ℝ) : WithTop ℝ) else G.fUpper e,
      hf := fun e ↦ by by_cases he : e ∈ E_add <;> simp [he, G.hf e] }
  have hinc' : G'.incidenceMatrix = G.incidenceMatrix := rfl
  have hf_mem' : f ∈ G'.diffFlowPolytope := by
    rcases (Network.mem_diffFlowPolytope_iff G f).mp hf with ⟨hdiff, hp, hfe⟩
    exact ⟨hdiff, hp, fun e ↦ by by_cases he : e ∈ E_add <;> simp [G', he, hfe e]⟩
  have hconf' : ConformsWith G' F' f := by
    refine ⟨fun e heF ↦ ?_, fun v hvF ↦ ?_⟩
    · by_cases he : e ∈ E_add
      · left; simp [G', he]
      · have he_act : e ∈ E_act := by by_contra hnot; exact he (Finset.mem_sdiff.mpr ⟨heF, hnot⟩)
        simpa [G', he] using (mem_activeEdgeSet_iff G f e).mp he_act
    · rw [hinc']; exact hconf.2 v (hVeq ▸ hvF)
  have hext' : f ∈ Set.extremePoints ℝ G'.diffFlowPolytope :=
    (hnd G' rfl rfl rfl f hf_mem').mpr ⟨F', hF', hconf'⟩
  obtain ⟨E_star, hEstar_sub, V_star, hVstar_sub, _, hrank_star⟩ :=
    (mem_extremePoints_diffFlowPolytope_iff_active_rank G' hf_mem').mp hext'
  have hact_eqE : activeEdgeSet G' f = E_act ∪ E_add := by
    ext e; simp only [Finset.mem_union, mem_activeEdgeSet_iff]
    by_cases he : e ∈ E_add <;> simp [G', he, E_act]
  have hact_eqV : activeVertexSet G' f = V_act := by
    ext v; simp only [mem_activeVertexSet_iff, V_act, hinc']; rfl
  have hmat_eq : ∀ E₀ V₀, activeConstraintMatrix G' E₀ V₀ = activeConstraintMatrix G E₀ V₀ :=
    fun E₀ V₀ ↦ by ext x w; rcases x with e | v <;> rfl
  have hrank_union :
      (activeConstraintMatrix G (E_act ∪ E_add) V_act).rank = Fintype.card V - 1 := by
    refine le_antisymm (activeConstraintMatrix_rank_le G _ _) ?_
    rw [← hrank_star, hmat_eq E_star V_star, Matrix.rank_eq_finrank_span_row,
      Matrix.rank_eq_finrank_span_row]
    refine Submodule.finrank_mono (Submodule.span_mono ?_)
    rintro _ ⟨⟨e, he⟩ | ⟨v, hv⟩, rfl⟩
    · refine ⟨Sum.inl ⟨e, ?_⟩, rfl⟩; rw [← hact_eqE]; exact hEstar_sub he
    · refine ⟨Sum.inr ⟨v, ?_⟩, rfl⟩; rw [← hact_eqV]; exact hVstar_sub hv
  let S_orig : Submodule ℝ (V → ℝ) :=
    Submodule.span ℝ (Set.range (activeConstraintMatrix G E_act V_act).row)
  let S_add : Submodule ℝ (V → ℝ) :=
    Submodule.span ℝ (Set.range ((G.elasticityMatrixᵀ).submatrix (fun e : E_add ↦ e.1) id).row)
  have hspan_le : Submodule.span ℝ
      (Set.range (activeConstraintMatrix G (E_act ∪ E_add) V_act).row) ≤ S_orig ⊔ S_add := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨e, he⟩ | ⟨v, hv⟩, rfl⟩
    · rcases Finset.mem_union.mp he with he₁ | he₂
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨Sum.inl ⟨e, he₁⟩, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨e, he₂⟩, rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨Sum.inr ⟨v, hv⟩, rfl⟩)
  have hfin_union :
      Fintype.card V - 1 ≤ (activeConstraintMatrix G E_act V_act).rank + E_add.card := by
    have h1 : Fintype.card V - 1 ≤ Module.finrank ℝ ↥(S_orig ⊔ S_add) := by
      rw [← hrank_union, Matrix.rank_eq_finrank_span_row]; exact Submodule.finrank_mono hspan_le
    have h2 :
        Module.finrank ℝ ↥(S_orig ⊔ S_add) ≤
          Module.finrank ℝ S_orig + Module.finrank ℝ S_add := by
      have heq := Submodule.finrank_sup_add_finrank_inf_eq S_orig S_add; omega
    have h3 : Module.finrank ℝ S_add ≤ E_add.card := by
      have hle := finrank_range_le_card (R := ℝ) (M := V → ℝ)
        ((G.elasticityMatrixᵀ).submatrix (fun e : E_add ↦ e.1) id).row
      simpa [S_add, Set.finrank, Fintype.card_coe] using hle
    have hS0 : Module.finrank ℝ S_orig = (activeConstraintMatrix G E_act V_act).rank :=
      (Matrix.rank_eq_finrank_span_row _).symm
    omega
  have hadd_sub : E_add ⊆ F'.edgeSet \ F.edgeSet :=
    Finset.sdiff_subset_sdiff Finset.Subset.rfl ((conformsWith_iff_subset_active G F f).mp hconf).1
  have hadd_card : E_add.card ≤ Fintype.card V - 1 - F.size := by
    have h1 := Finset.card_le_card hadd_sub; have h2 := Finset.card_sdiff_add_card_eq_card hEsub
    have hszF' := ((isAlphaTree_iff_size_eq G F').mp hF').2
    rw [AlphaForest.size_def, hVeq] at hszF'; rw [AlphaForest.size_def]; omega
  have hF_le := hF.size_le_card_sub_one
  change F.size ≤ (activeConstraintMatrix G E_act V_act).rank; omega

private lemma exists_edge_extension_full_rank (G : Network V E) :
    ∀ (d : ℕ) (E₀ : Finset E) (V₀ : Finset V),
      LinearIndependent ℝ (activeConstraintMatrix G E₀ V₀).row →
      Fintype.card V - 1 - (E₀.card + V₀.card) = d →
      ∃ E_extra : Finset E, Disjoint E₀ E_extra ∧
        E₀.card + V₀.card + E_extra.card = Fintype.card V - 1 ∧
        (activeConstraintMatrix G (E₀ ∪ E_extra) V₀).rank = Fintype.card V - 1 := by
  intro d; induction d with
  | zero =>
    intro E₀ V₀ hli hd
    have hle : E₀.card + V₀.card ≤ Fintype.card V - 1 := by
      have hr := activeConstraintMatrix_rank_le G E₀ V₀
      rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hli, Fintype.card_sum,
        Fintype.card_coe, Fintype.card_coe] at hr; exact hr
    have heq : E₀.card + V₀.card = Fintype.card V - 1 := by omega
    refine ⟨∅, Finset.disjoint_empty_right E₀, by simp [heq], ?_⟩
    rw [Finset.union_empty, Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hli,
      Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, heq]
  | succ d ih =>
    intro E₀ V₀ hli hd
    let W := Submodule.span ℝ (Set.range (activeConstraintMatrix G E₀ V₀).row)
    let R_E := Submodule.span ℝ (Set.range G.elasticityMatrixᵀ.row)
    have hW_fin : Module.finrank ℝ W = E₀.card + V₀.card := by
      rw [finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have hRE_fin : Module.finrank ℝ R_E = Fintype.card V - 1 := by
      rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank_transpose, G.rank_elasticityMatrix]
    have hnot_le : ¬ R_E ≤ W := fun hle ↦ by have := Submodule.finrank_mono hle; omega
    have hex : ∃ e : E, G.elasticityMatrixᵀ.row e ∉ W := by
      by_contra hall; push Not at hall
      exact hnot_le (Submodule.span_le.mpr fun _ ⟨e, he⟩ ↦ he ▸ hall e)
    rcases hex with ⟨e, he_notW⟩
    have he_notE₀ : e ∉ E₀ := fun he ↦ he_notW (Submodule.subset_span ⟨Sum.inl ⟨e, he⟩, rfl⟩)
    let eqv : Option (↥E₀ ⊕ ↥V₀) ≃ (↥(insert e E₀) ⊕ ↥V₀) :=
      { toFun := fun o ↦ match o with
          | none => Sum.inl ⟨e, Finset.mem_insert_self e E₀⟩
          | some (Sum.inl e') => Sum.inl ⟨e'.1, Finset.mem_insert_of_mem e'.2⟩
          | some (Sum.inr v) => Sum.inr v
        invFun := Sum.elim (fun e' ↦ if h : e'.1 = e then none
            else some (Sum.inl ⟨e'.1, (Finset.mem_insert.mp e'.2).resolve_left h⟩))
          (fun v ↦ some (Sum.inr v))
        left_inv := fun o ↦ by
          rcases o with _ | (⟨e', he'⟩ | v) <;> [simp;
            (have hne : e' ≠ e := fun h ↦ he_notE₀ (h ▸ he'); simp [hne]); simp]
        right_inv := fun x ↦ by
          rcases x with ⟨e', he'⟩ | v
          · by_cases h : e' = e
            · subst h; simp
            · simp [h]
          · simp }
    have hli' : LinearIndependent ℝ (activeConstraintMatrix G (insert e E₀) V₀).row := by
      have hcomp : (activeConstraintMatrix G (insert e E₀) V₀).row ∘ eqv =
          fun o ↦ Option.casesOn' o (G.elasticityMatrixᵀ.row e)
            (activeConstraintMatrix G E₀ V₀).row := by
        ext o w; rcases o with _ | (e' | v) <;> rfl
      have hli_opt := hli.option he_notW; rw [← hcomp] at hli_opt
      exact (linearIndependent_equiv eqv).mp hli_opt
    have hcard_ins : (insert e E₀).card + V₀.card = E₀.card + V₀.card + 1 := by
      rw [Finset.card_insert_of_notMem he_notE₀]; ring
    obtain ⟨E_extra', hdisj', hcard', hrank'⟩ := ih (insert e E₀) V₀ hli' (by omega)
    have he_notExtra' : e ∉ E_extra' :=
      fun h ↦ Finset.disjoint_left.mp hdisj' (Finset.mem_insert_self e E₀) h
    refine ⟨insert e E_extra', Finset.disjoint_insert_right.mpr ⟨he_notE₀,
      Finset.disjoint_of_subset_left (Finset.subset_insert e E₀) hdisj'⟩,
      by rw [Finset.card_insert_of_notMem he_notExtra']; omega, ?_⟩
    rwa [show E₀ ∪ insert e E_extra' = insert e E₀ ∪ E_extra' by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto]

/-- In any network `G` and feasible flow `f`, there exists an alpha-forest conforming with `f` of
size at least the rank of `activeConstraintMatrix G (activeEdgeSet G f) (activeVertexSet G f)`. -/
theorem exists_isAlphaForest_conformsWith_size_ge_rank (G : Network V E)
    {f : E → ℝ} (hf : f ∈ G.diffFlowPolytope) :
    ∃ F : AlphaForest V E, IsAlphaForest G F ∧ ConformsWith G F f ∧
      (activeConstraintMatrix G (activeEdgeSet G f) (activeVertexSet G f)).rank ≤ F.size := by
  classical
  let E_act := activeEdgeSet G f; let V_act := activeVertexSet G f
  let M_act := activeConstraintMatrix G E_act V_act
  obtain ⟨κ, a, hainj, hspan, hli⟩ := exists_linearIndependent' ℝ M_act.row
  have : Finite κ := Finite.of_injective a hainj
  have : Fintype κ := Fintype.ofFinite κ
  let E_star : Finset E := E_act.filter fun e ↦ ∃ he, Sum.inl ⟨e, he⟩ ∈ Set.range a
  let V_star : Finset V := V_act.filter fun v ↦ ∃ hv, Sum.inr ⟨v, hv⟩ ∈ Set.range a
  have hEsub : E_star ⊆ E_act := Finset.filter_subset _ _
  have hVsub : V_star ⊆ V_act := Finset.filter_subset _ _
  let inc : E_star ⊕ V_star → E_act ⊕ V_act :=
    Sum.elim (fun e ↦ Sum.inl ⟨e.1, hEsub e.2⟩) (fun v ↦ Sum.inr ⟨v.1, hVsub v.2⟩)
  have hinc_inj : Function.Injective inc := by
    rintro (⟨e₁, _⟩ | ⟨v₁, _⟩) (⟨e₂, _⟩ | ⟨v₂, _⟩) h
    · simp only [inc, Sum.elim_inl, Sum.inl.injEq, Subtype.mk.injEq] at h
      exact congrArg Sum.inl (Subtype.ext h)
    · cases h
    · cases h
    · simp only [inc, Sum.elim_inr, Sum.inr.injEq, Subtype.mk.injEq] at h
      exact congrArg Sum.inr (Subtype.ext h)
  have hinc_range : Set.range inc = Set.range a := by
    ext x; constructor
    · rintro ⟨⟨e, he⟩ | ⟨v, hv⟩, rfl⟩
      · obtain ⟨_, _, k, hk⟩ := Finset.mem_filter.mp he; exact ⟨k, hk⟩
      · obtain ⟨_, _, k, hk⟩ := Finset.mem_filter.mp hv; exact ⟨k, hk⟩
    · rintro ⟨k, rfl⟩
      cases hk : a k with
      | inl p => exact ⟨Sum.inl ⟨p.1, Finset.mem_filter.mpr ⟨p.2, p.2, k, hk⟩⟩, rfl⟩
      | inr p => exact ⟨Sum.inr ⟨p.1, Finset.mem_filter.mpr ⟨p.2, p.2, k, hk⟩⟩, rfl⟩
  have hfin_k : Fintype.card κ = M_act.rank := by
    rw [← finrank_span_eq_card hli, hspan, ← M_act.rank_eq_finrank_span_row]
  have hcard_eq : E_star.card + V_star.card = M_act.rank := by
    have h1 : Fintype.card (E_star ⊕ V_star) = Fintype.card κ :=
      Fintype.card_congr (((Equiv.ofInjective inc hinc_inj).trans
        ⟨fun x ↦ ⟨x.1, hinc_range ▸ x.2⟩, fun y ↦ ⟨y.1, hinc_range.symm ▸ y.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (Equiv.ofInjective a hainj).symm)
    simp only [Fintype.card_sum, Fintype.card_coe] at h1; omega
  have hrank_star : (activeConstraintMatrix G E_star V_star).rank = M_act.rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    have hrow_eq : (activeConstraintMatrix G E_star V_star).row = M_act.row ∘ inc := by
      ext x w; rcases x with e | v <;> simp [M_act, inc]
    have hrange : Set.range (activeConstraintMatrix G E_star V_star).row =
        Set.range (M_act.row ∘ a) := by
      rw [hrow_eq, Set.range_comp, hinc_range, ← Set.range_comp]
    rw [hrange, hspan, ← M_act.rank_eq_finrank_span_row]
  have hli_star : LinearIndependent ℝ (activeConstraintMatrix G E_star V_star).row :=
    row_rank_eq_card_imp_linearIndependent _ (by
      simp only [Fintype.card_sum, Fintype.card_coe]; exact hrank_star.trans hcard_eq.symm)
  obtain ⟨E_extra, hdisj_ext, hcard_tot, hrank_tot⟩ :=
    exists_edge_extension_full_rank G (Fintype.card V - 1 - (E_star.card + V_star.card))
      E_star V_star hli_star rfl
  let G' : Network V E :=
    { src := G.src, dst := G.dst, noLoop := G.noLoop, antiSymm := G.antiSymm,
      weaklyConnected := G.weaklyConnected, b := G.b, hb := G.hb,
      pLower := fun v ↦ if v ∈ V_star then ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : WithBot ℝ) else ⊥,
      pUpper := fun v ↦ if v ∈ V_star then ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : WithTop ℝ) else ⊤,
      hp := fun v ↦ by
        by_cases hv : v ∈ V_star
        · simp only [hv, ↓reduceIte, withBotToEReal_coe, withTopToEReal_coe, le_refl]
        · simp [hv],
      fLower := fun e ↦ if e ∈ E_star ∪ E_extra then ((f e : ℝ) : WithBot ℝ) else ⊥,
      fUpper := fun e ↦ if e ∈ E_star ∪ E_extra then ((f e : ℝ) : WithTop ℝ) else ⊤,
      hf := fun e ↦ by by_cases he : e ∈ E_star ∪ E_extra <;> simp [he] }
  have hinc' : G'.incidenceMatrix = G.incidenceMatrix := rfl
  have hf_mem' : f ∈ G'.diffFlowPolytope := by
    refine ⟨((Network.mem_diffFlowPolytope_iff G f).mp hf).1, fun v ↦ ?_, fun e ↦ ?_⟩
    · rw [hinc']; by_cases hv : v ∈ V_star
      · simp only [G', hv, ↓reduceIte, withBotToEReal_coe, withTopToEReal_coe, le_refl, and_self]
      · simp [G', hv]
    · by_cases he : e ∈ E_star ∪ E_extra <;> simp [G', he]
  have hactE' : activeEdgeSet G' f = E_star ∪ E_extra := by
    ext e; rw [mem_activeEdgeSet_iff]; by_cases he : e ∈ E_star ∪ E_extra <;> simp [G', he]
  have hactV' : activeVertexSet G' f = V_star := by
    ext v; rw [mem_activeVertexSet_iff, hinc']; by_cases hv : v ∈ V_star <;> simp [G', hv]
  have hext' : f ∈ Set.extremePoints ℝ G'.diffFlowPolytope := by
    rw [mem_extremePoints_diffFlowPolytope_iff_active_rank G' hf_mem']
    refine ⟨E_star ∪ E_extra, hactE'.symm.subset, V_star, hactV'.symm.subset,
      by rw [Finset.card_union_of_disjoint hdisj_ext]; omega, ?_⟩
    have hmat : activeConstraintMatrix G' (E_star ∪ E_extra) V_star =
        activeConstraintMatrix G (E_star ∪ E_extra) V_star := by
      ext x w; rcases x with e | v <;> rfl
    rwa [hmat]
  obtain ⟨F', hF'_tree, hF'_conf⟩ := exists_isAlphaTree_conformsWith_of_mem_extremePoints G' hext'
  let F : AlphaForest V E := ⟨F'.edgeSet \ E_extra, F'.vertexSet⟩
  have hF_forest : IsAlphaForest G F := by
    rcases hF'_tree.1 with ⟨α', hinj', hinc', hacyc'⟩
    exact ⟨α', hinj', fun v ↦ ⟨fun hm ↦ (hinc' v).1 (Finset.mem_sdiff.mp hm).1, (hinc' v).2⟩,
      hacyc'.anti (edgeInducedGraph_mono G
        (Finset.union_subset_union Finset.sdiff_subset Finset.Subset.rfl))⟩
  have hF_conf : ConformsWith G F f := by
    rw [conformsWith_iff_subset_active]
    have hsub' := (conformsWith_iff_subset_active G' F' f).mp hF'_conf
    rw [hactE', hactV'] at hsub'
    refine ⟨fun e he ↦ ?_, hsub'.2.trans hVsub⟩
    obtain ⟨heF', he_not⟩ := Finset.mem_sdiff.mp he
    exact hEsub ((Finset.mem_union.mp (hsub'.1 heF')).resolve_right he_not)
  have hF'_sz := ((isAlphaTree_iff_size_eq G' F').mp hF'_tree).2
  have hF_size : M_act.rank ≤ F.size := by
    have hsub_un : F'.edgeSet ⊆ (F'.edgeSet \ E_extra) ∪ E_extra := fun x hx ↦ by
      by_cases hx' : x ∈ E_extra <;> simp [hx, hx']
    have hcov : F'.edgeSet.card ≤ (F'.edgeSet \ E_extra).card + E_extra.card :=
      (Finset.card_le_card hsub_un).trans (Finset.card_union_le _ _)
    simp only [AlphaForest.size_def, F] at hF'_sz ⊢; omega
  exact ⟨F, hF_forest, hF_conf, hF_size⟩

/-- Sharp repair of Remark 14 (`lem:rank_min_tree_size`): in an alpha-tree non-degenerate
network `G`, the active constraint matrix at `f ∈ Q_f(G)` has rank `k` if and only if there
exists an `f`-maximal alpha-forest of size `k` in `G`. -/
theorem rank_activeConstraintMatrix_eq_iff_exists_isFMaximal (G : Network V E)
    (hnd : G.IsAlphaTreeNonDegenerate) {f : E → ℝ} (hf : f ∈ G.diffFlowPolytope) (k : ℕ) :
    (activeConstraintMatrix G (activeEdgeSet G f) (activeVertexSet G f)).rank = k ↔
      ∃ F : AlphaForest V E, IsFMaximal G F f ∧ F.size = k := by
  constructor
  · rintro rfl
    obtain ⟨F, hF_forest, hF_conf, hge⟩ := exists_isAlphaForest_conformsWith_size_ge_rank G hf
    have hle := ConformsWith.size_le_rank_of_isAlphaTreeNonDegenerate G hnd hf hF_forest hF_conf
    have hsz := le_antisymm hle hge
    exact ⟨F, ⟨hF_forest, hF_conf, fun F' hF' hconf' ↦
      (ConformsWith.size_le_rank_of_isAlphaTreeNonDegenerate G hnd hf hF' hconf').trans_eq
        hsz.symm⟩, hsz⟩
  · rintro ⟨F, ⟨hF_forest, hF_conf, hmax⟩, rfl⟩
    have hle := ConformsWith.size_le_rank_of_isAlphaTreeNonDegenerate G hnd hf hF_forest hF_conf
    obtain ⟨F₁, hF₁_forest, hF₁_conf, hge⟩ := exists_isAlphaForest_conformsWith_size_ge_rank G hf
    exact le_antisymm (hge.trans (hmax F₁ hF₁_forest hF₁_conf)) hle

/-- In an alpha-tree non-degenerate network, `F` is `f`-maximal iff it conforms with `f` and
achieves size equal to the active constraint matrix rank. -/
theorem isFMaximal_iff_size_eq_rank_of_isAlphaTreeNonDegenerate (G : Network V E)
    (hnd : G.IsAlphaTreeNonDegenerate) {f : E → ℝ} (hf : f ∈ G.diffFlowPolytope)
    (F : AlphaForest V E) :
    IsFMaximal G F f ↔ IsAlphaForest G F ∧ ConformsWith G F f ∧
      F.size = (activeConstraintMatrix G (activeEdgeSet G f) (activeVertexSet G f)).rank := by
  constructor
  · rintro ⟨hforest, hconf, hmax⟩
    have hle := ConformsWith.size_le_rank_of_isAlphaTreeNonDegenerate G hnd hf hforest hconf
    obtain ⟨F₁, hF₁, hconf₁, hge⟩ := exists_isAlphaForest_conformsWith_size_ge_rank G hf
    exact ⟨hforest, hconf, le_antisymm hle (hge.trans (hmax F₁ hF₁ hconf₁))⟩
  · rintro ⟨hforest, hconf, hsz⟩
    exact ⟨hforest, hconf, fun F' hF' hconf' ↦
      (ConformsWith.size_le_rank_of_isAlphaTreeNonDegenerate G hnd hf hF' hconf').trans_eq hsz.symm⟩

end Remark14Repair

end Remark14

end Papers.arxiv_2308_07396

end
