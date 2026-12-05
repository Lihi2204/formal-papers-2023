module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Jiang Zhu, "Communication-Efficient
   Distributed Graph Clustering and Sparsification under Duplication Models", arXiv:2302.09652,
   https://arxiv.org/abs/2302.09652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09652.Defs
public import Papers.arxiv_2302_09652.WeightedSpanners
public import Papers.arxiv_2302_09652.ResistanceAndBundles
public import Papers.arxiv_2302_09652.LightSparsifierStep
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.Event
public import Cslib.Probability.PMF

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Round Distributed Spectral Sparsification (`alg:ss`, Theorem 3)

This module formalizes the shared multi-iteration distributed spectral sparsification analysis
(`algSSOutcome_guarantees`) and the blackboard half of **Theorem 3 (`thm:distributed`,
`main.tex:373, 582`)** of Chun Jiang Zhu (`arXiv:2302.09652`) under arbitrary edge duplication
(the coordinator message-passing half `thm_distributed_mp` is in `SpectralSparsificationMP.lean`).

## Main results

* `Papers.arxiv_2302_09652.algSSOutcome_guarantees`
* `Papers.arxiv_2302_09652.thm_distributed_bb`
-/

public section

namespace Papers.arxiv_2302_09652

open Finset SimpleGraph Cslib.Probability Matrix
open scoped BigOperators

/-! ### 1. Public Round State and Generic Multi-Round Sparsification Analysis -/

section GenericAlgSS

/-- Filter a simple graph by a symmetric edge predicate. -/
def filterGraph {V : Type*} (G : SimpleGraph V) (P : Sym2 V → Prop) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ P s(u, v)
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun v ⟨h, _⟩ ↦ G.loopless.irrefl v h⟩

/-- Public round weight function at iteration `ℓ`: edges in `seen` use `pubW`; unseen edges
have weight `4 ^ ℓ * w u v`. -/
noncomputable def roundWeight {n : ℕ} (w : Fin n → Fin n → ℝ) (ℓ : ℕ)
    (seen : SimpleGraph (Fin n)) (pubW : WeightedGraph (Fin n)) (u v : Fin n) : ℝ := by
  classical
  exact if seen.Adj u v then pubW.weight u v else (4 : ℝ) ^ ℓ * w u v

/-- Normalized resistance function at round `ℓ` (mapped into `[1, 2 ^ (numScales + 2 * T))`). -/
noncomputable def roundResistance {n : ℕ} (w : Fin n → Fin n → ℝ) (W_max : ℝ) (ℓ : ℕ)
    (seen : SimpleGraph (Fin n)) (pubW : WeightedGraph (Fin n)) (u v : Fin n) : ℝ :=
  (4 : ℝ) ^ ℓ * W_max * (roundWeight w ℓ seen pubW u v)⁻¹

/-- Symmetry of `roundResistance`. -/
theorem roundResistance_symm {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw_symm : ∀ u v, w u v = w v u) (W_max : ℝ) (ℓ : ℕ)
    (seen : SimpleGraph (Fin n)) (pubW : WeightedGraph (Fin n)) (u v : Fin n) :
    roundResistance w W_max ℓ seen pubW u v = roundResistance w W_max ℓ seen pubW v u := by
  classical
  unfold roundResistance roundWeight
  simp only [seen.adj_comm, pubW.weight_symm, hw_symm u v]

/-- Public update of `(seen, pubW)` after round `ℓ` produces bundle spanner `J_union` and round-`ℓ`
coins `coin_ℓ` are applied. -/
noncomputable def updatePublicState {n : ℕ} (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (_hw_self : ∀ v, w v v = 0)
    (ℓ : ℕ) (seen : SimpleGraph (Fin n)) (pubW : WeightedGraph (Fin n))
    (J_union : SimpleGraph (Fin n)) (coin_ℓ : Sym2 (Fin n) → Fin 4) :
    SimpleGraph (Fin n) × WeightedGraph (Fin n) :=
  (seen ⊔ J_union,
    { weight := fun u v ↦ by
        classical
        exact if J_union.Adj u v then roundWeight w ℓ seen pubW u v
          else if seen.Adj u v ∧ coin_ℓ s(u, v) = 0 then 4 * pubW.weight u v
          else 0
      weight_nonneg := fun u v ↦ by
        classical
        split_ifs
        · unfold roundWeight
          split_ifs
          · exact pubW.weight_nonneg u v
          · exact mul_nonneg (by positivity) (hw_nn u v)
        · exact mul_nonneg (by norm_num) (pubW.weight_nonneg u v)
        · exact le_rfl
      weight_symm := fun u v ↦ by
        classical
        simp only [J_union.adj_comm, seen.adj_comm, Sym2.eq_swap, pubW.weight_symm]
        split_ifs
        · unfold roundWeight; simp only [seen.adj_comm, pubW.weight_symm, hw_symm u v]
        · rfl
        · rfl
      weight_self := fun v ↦ by
        classical
        simp })

/-- Full global graph `G_ℓ` represented by `(D, seen, pubW)` and surviving coins at round `ℓ`. -/
noncomputable def fullRoundGraph {n s : ℕ} (D : DistributedGraph s (Fin n))
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (_hw_self : ∀ v, w v v = 0)
    (ℓ : ℕ) (seen : SimpleGraph (Fin n)) (pubW : WeightedGraph (Fin n))
    (surv : Sym2 (Fin n) → Prop) : WeightedGraph (Fin n) where
  weight u v := by
    classical
    exact if seen.Adj u v then pubW.weight u v
      else if D.unionGraph.Adj u v ∧ surv s(u, v) then (4 : ℝ) ^ ℓ * w u v else 0
  weight_nonneg u v := by
    classical
    split_ifs
    · exact pubW.weight_nonneg u v
    · exact mul_nonneg (by positivity) (hw_nn u v)
    · exact le_rfl
  weight_symm u v := by
    classical
    simp only [seen.adj_comm, D.unionGraph.adj_comm, Sym2.eq_swap, pubW.weight_symm, hw_symm u v]
  weight_self v := by
    classical
    simp

/-- Local graph view held by site `j` at round `ℓ` given public state `(seen, pubW)` and survival
predicate `surv`: site `0` injects `pubW.supportGraph`, and every site filters its unseen edges
by `surv`. -/
def siteRoundGraph {n s : ℕ} (hs : 0 < s) (seen : SimpleGraph (Fin n))
    (pubW : WeightedGraph (Fin n)) (surv : Sym2 (Fin n) → Prop)
    (j : Fin s) (Gj : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  let unseen := filterGraph (graphDiff Gj seen) surv
  if j = ⟨0, hs⟩ then pubW.supportGraph ⊔ unseen else unseen

private lemma unionGraph_siteRoundGraph {n s : ℕ} (hs : 0 < s)
    (D : DistributedGraph s (Fin n)) (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0)
    (hw_pos : ∀ u v, D.unionGraph.Adj u v → 0 < w u v)
    (ℓ : ℕ) (seen : SimpleGraph (Fin n)) (pubW : WeightedGraph (Fin n))
    (hpub_sub : pubW.supportGraph ≤ seen) (surv : Sym2 (Fin n) → Prop) :
    DistributedGraph.unionGraph (fun j ↦ siteRoundGraph hs seen pubW surv j (D j)) =
      (fullRoundGraph D w hw_nn hw_symm hw_self ℓ seen pubW surv).supportGraph := by
  classical
  ext u v
  simp only [DistributedGraph.unionGraph_adj, WeightedGraph.supportGraph_adj]
  change (∃ j : Fin s, (siteRoundGraph hs seen pubW surv j (D j)).Adj u v) ↔
    0 < (if seen.Adj u v then pubW.weight u v
      else if D.unionGraph.Adj u v ∧ surv s(u, v) then (4 : ℝ) ^ ℓ * w u v else 0)
  by_cases hseen : seen.Adj u v
  · simp only [hseen, ↓reduceIte]
    constructor
    · rintro ⟨j, hj⟩
      dsimp only [siteRoundGraph] at hj
      split_ifs at hj with hj0
      · simp only [SimpleGraph.sup_adj, filterGraph, graphDiff_adj,
          WeightedGraph.supportGraph_adj] at hj
        rcases hj with hpub | ⟨⟨_, hnot⟩, _⟩
        · exact hpub
        · exact absurd hseen hnot
      · simp only [filterGraph, graphDiff_adj] at hj
        exact absurd hseen hj.1.2
    · intro hpos
      refine ⟨⟨0, hs⟩, ?_⟩
      simp only [siteRoundGraph, ↓reduceIte, SimpleGraph.sup_adj, WeightedGraph.supportGraph_adj]
      exact Or.inl hpos
  · simp only [hseen, ↓reduceIte]
    constructor
    · rintro ⟨j, hj⟩
      dsimp only [siteRoundGraph] at hj
      have hunseen : (D j).Adj u v ∧ surv s(u, v) := by
        split_ifs at hj
        · simp only [SimpleGraph.sup_adj, filterGraph, graphDiff_adj] at hj
          rcases hj with hpub | ⟨⟨hadj, _⟩, hsurv⟩
          · exact absurd (hpub_sub hpub) hseen
          · exact ⟨hadj, hsurv⟩
        · simp only [filterGraph, graphDiff_adj] at hj
          exact ⟨hj.1.1, hj.2⟩
      have hGadj : D.unionGraph.Adj u v := (D.unionGraph_adj u v).mpr ⟨j, hunseen.1⟩
      simp only [hGadj, hunseen.2, and_self, ↓reduceIte]
      exact mul_pos (by positivity) (hw_pos u v hGadj)
    · intro hpos
      split_ifs at hpos with hcond
      · obtain ⟨j, hj⟩ := (D.unionGraph_adj u v).mp hcond.1
        refine ⟨j, ?_⟩
        dsimp only [siteRoundGraph]
        split_ifs
        · simp only [SimpleGraph.sup_adj, filterGraph, graphDiff_adj]
          exact Or.inr ⟨⟨hj, hseen⟩, hcond.2⟩
        · simp only [filterGraph, graphDiff_adj]
          exact ⟨⟨hj, hseen⟩, hcond.2⟩
      · exact absurd hpos (lt_irrefl 0)

private lemma updatePublicState_matches_lightSS {n s : ℕ}
    (D : DistributedGraph s (Fin n)) (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0)
    (ℓ : ℕ) (seen : SimpleGraph (Fin n)) (pubW : WeightedGraph (Fin n))
    (surv : Sym2 (Fin n) → Prop) (J_union : SimpleGraph (Fin n))
    (hJ_le : J_union ≤ (fullRoundGraph D w hw_nn hw_symm hw_self ℓ seen pubW surv).supportGraph)
    (coin_ℓ : Sym2 (Fin n) → Fin 4) :
    let upd := updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union coin_ℓ
    fullRoundGraph D w hw_nn hw_symm hw_self (ℓ + 1) upd.1 upd.2
        (fun e ↦ surv e ∧ coin_ℓ e = 0) =
      lightSSGraph (fullRoundGraph D w hw_nn hw_symm hw_self ℓ seen pubW surv) J_union coin_ℓ := by
  classical
  ext u v
  rw [lightSSGraph_weight]
  simp only [fullRoundGraph, updatePublicState]
  by_cases hJ : J_union.Adj u v
  · have hsup : (seen ⊔ J_union).Adj u v := Or.inr hJ
    simp only [hsup, hJ, ↓reduceIte, roundWeight]
    by_cases hseen : seen.Adj u v
    · simp [hseen]
    · simp only [hseen, ↓reduceIte]
      have hpos := hJ_le hJ
      rw [WeightedGraph.supportGraph_adj] at hpos
      simp only [fullRoundGraph, hseen, ↓reduceIte] at hpos
      have hcond : D.unionGraph.Adj u v ∧ surv s(u, v) := by
        by_contra hnot; simp [hnot] at hpos
      simp [hcond]
  · by_cases hseen : seen.Adj u v
    · have hsup : (seen ⊔ J_union).Adj u v := Or.inl hseen
      simp only [hsup, hJ, hseen, true_and, ↓reduceIte]
    · have hnsup : ¬ (seen ⊔ J_union).Adj u v := by simp [SimpleGraph.sup_adj, hseen, hJ]
      simp only [hnsup, hJ, hseen, ↓reduceIte]
      by_cases hc : coin_ℓ s(u, v) = 0
      · by_cases hcond : D.unionGraph.Adj u v ∧ surv s(u, v)
        · simp only [hcond.1, hcond.2, hc, and_self, ↓reduceIte]
          rw [pow_succ']
          ring
        · simp [hc, hcond]
      · simp [hc]

/-- Pure multi-round execution trace of `alg:ss` parameterized by any deterministic `t`-bundle
spanner oracle `bundle`. Both the blackboard protocol (`runAlgSSBB`) and the coordinator
message-passing protocol (`runAlgSSMP`) compute `algSSOutcome` for their respective `t`-bundle
oracles, sharing the entire spectral and sparsity analysis below. -/
noncomputable def algSSOutcome {n t T : ℕ}
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0)
    (bundle : ℕ → SimpleGraph (Fin n) → WeightedGraph (Fin n) → (Sym2 (Fin n) → Prop) →
      Fin t → SimpleGraph (Fin n))
    (ω : Fin T → Sym2 (Fin n) → Fin 4) :
    (rem : ℕ) → (ℓ : ℕ) → (ℓ + rem = T) → SimpleGraph (Fin n) → WeightedGraph (Fin n) →
    (Sym2 (Fin n) → Prop) → WeightedGraph (Fin n)
  | 0, _, _, _, pubW, _ => pubW
  | rem + 1, ℓ, hsum, seen, pubW, surv =>
      let J := bundle ℓ seen pubW surv
      let J_union := ⨆ i : Fin t, J i
      let upd := updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union (ω ⟨ℓ, by omega⟩)
      algSSOutcome w hw_nn hw_symm hw_self bundle ω rem (ℓ + 1) (by omega)
        upd.1 upd.2 (fun e ↦ surv e ∧ ω ⟨ℓ, by omega⟩ e = 0)

/-- Base equation for `algSSOutcome` when `0` rounds remain. -/
theorem algSSOutcome_zero {n t T : ℕ}
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0)
    (bundle : ℕ → SimpleGraph (Fin n) → WeightedGraph (Fin n) → (Sym2 (Fin n) → Prop) →
      Fin t → SimpleGraph (Fin n))
    (ω : Fin T → Sym2 (Fin n) → Fin 4) (ℓ : ℕ) (hsum : ℓ + 0 = T)
    (seen : SimpleGraph (Fin n)) (pubW : WeightedGraph (Fin n)) (surv : Sym2 (Fin n) → Prop) :
    algSSOutcome w hw_nn hw_symm hw_self bundle ω 0 ℓ hsum seen pubW surv = pubW := by
  rfl

/-- Step equation for `algSSOutcome` when `rem + 1` rounds remain. -/
theorem algSSOutcome_succ {n t T : ℕ}
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0)
    (bundle : ℕ → SimpleGraph (Fin n) → WeightedGraph (Fin n) → (Sym2 (Fin n) → Prop) →
      Fin t → SimpleGraph (Fin n))
    (ω : Fin T → Sym2 (Fin n) → Fin 4) (rem ℓ : ℕ) (hsum : ℓ + (rem + 1) = T)
    (seen : SimpleGraph (Fin n)) (pubW : WeightedGraph (Fin n)) (surv : Sym2 (Fin n) → Prop) :
    algSSOutcome w hw_nn hw_symm hw_self bundle ω (rem + 1) ℓ hsum seen pubW surv =
      let J := bundle ℓ seen pubW surv
      let J_union := ⨆ i : Fin t, J i
      let upd := updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union (ω ⟨ℓ, by omega⟩)
      algSSOutcome w hw_nn hw_symm hw_self bundle ω rem (ℓ + 1) (by omega)
        upd.1 upd.2 (fun e ↦ surv e ∧ ω ⟨ℓ, by omega⟩ e = 0) := by
  rfl

/-- Specification satisfied by any valid `t`-bundle resistance spanner oracle at every round `ℓ`. -/
@[expose] def ValidBundleOracle {n s t k numScales T : ℕ} (hs : 0 < s)
    (w : Fin n → Fin n → ℝ) (W_max : ℝ) (D : DistributedGraph s (Fin n))
    (bundle : ℕ → SimpleGraph (Fin n) → WeightedGraph (Fin n) → (Sym2 (Fin n) → Prop) →
      Fin t → SimpleGraph (Fin n)) : Prop :=
  ∀ (ℓ : ℕ) (seen : SimpleGraph (Fin n)) (pubW : WeightedGraph (Fin n))
    (surv : Sym2 (Fin n) → Prop),
    let D_ℓ : DistributedGraph s (Fin n) := fun j ↦ siteRoundGraph hs seen pubW surv j (D j)
    let res := roundResistance w W_max ℓ seen pubW
    (∀ u v, D_ℓ.unionGraph.Adj u v → 1 ≤ res u v ∧ res u v < (2 : ℝ) ^ (numScales + 2 * T)) →
    let J := bundle ℓ seen pubW surv
    (∀ i : Fin t, J i ≤ D_ℓ.unionGraph) ∧
    (∀ i j : Fin t, i ≠ j → Disjoint (J i) (J j)) ∧
    (∀ i : Fin t, ∀ [Fintype (J i).edgeSet], (J i).edgeFinset.card ≤ mooreEdgeCap n k) ∧
    (∀ u v : Fin n, D_ℓ.unionGraph.Adj u v → (∀ i : Fin t, ¬ (J i).Adj u v) →
      ∀ i : Fin t, (J i).Reachable u v ∧
        WeightedGraph.weightedDist (J i) res u v ≤ (4 * (k : ℝ) - 2) * res u v)

/-- Inductive multi-round analysis of `algSSOutcome` for any `ValidBundleOracle`. -/
private lemma algSSOutcome_analysis {n s t k numScales T : ℕ}
    (hs : 0 < s) (ht : 0 < t) (hk : 1 ≤ k) (_hT : 1 ≤ T)
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0)
    (W_max : ℝ) (hW_pos : 0 < W_max) (D : DistributedGraph s (Fin n))
    (hW_range : ∀ u v, D.unionGraph.Adj u v →
      W_max / (2 : ℝ) ^ numScales < w u v ∧ w u v ≤ W_max)
    (bundle : ℕ → SimpleGraph (Fin n) → WeightedGraph (Fin n) → (Sym2 (Fin n) → Prop) →
      Fin t → SimpleGraph (Fin n))
    (hbundle_ok : ValidBundleOracle (k := k) (numScales := numScales) (T := T) hs w W_max D bundle)
    {ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) :
    ∀ (rem ℓ : ℕ) (hsum : ℓ + rem = T)
      (seen : SimpleGraph (Fin n)) (pubW : WeightedGraph (Fin n)) (surv : Sym2 (Fin n) → Prop),
      pubW.supportGraph ≤ seen →
      (∀ u v, seen.Adj u v → pubW.weight u v = 0 ∨
        (w u v ≤ pubW.weight u v ∧ pubW.weight u v ≤ (4 : ℝ) ^ ℓ * W_max)) →
      (∀ u v, seen.Adj u v → D.unionGraph.Adj u v) →
      (∀ [Fintype seen.edgeSet], seen.edgeFinset.card ≤ ℓ * t * mooreEdgeCap n k) →
      let G_start := fullRoundGraph D w hw_nn hw_symm hw_self ℓ seen pubW surv
      let pRem := Cslib.Probability.PMF.pi (fun _ : Fin rem ↦
        Cslib.Probability.PMF.pi (fun _ : Sym2 (Fin n) ↦ quarterCoinPMF))
      (∀ ω : Fin T → Sym2 (Fin n) → Fin 4, ∀ [Fintype (algSSOutcome w hw_nn hw_symm hw_self bundle
          ω rem ℓ hsum seen pubW surv).supportGraph.edgeSet],
        (algSSOutcome w hw_nn hw_symm hw_self bundle ω rem ℓ hsum seen pubW
          surv).supportGraph.edgeFinset.card ≤ T * t * mooreEdgeCap n k) ∧
      (∀ (ωPrefix : Fin ℓ → Sym2 (Fin n) → Fin 4),
        (pRem.toOuterMeasure {ωRem : Fin rem → Sym2 (Fin n) → Fin 4 |
          let ωFull : Fin T → Sym2 (Fin n) → Fin 4 := fun r ↦
            if hr : r.1 < ℓ then ωPrefix ⟨r.1, hr⟩ else ωRem ⟨r.1 - ℓ, by omega⟩
          let H_out := algSSOutcome w hw_nn hw_symm hw_self bundle ωFull rem ℓ hsum seen pubW surv
          ¬ (H_out.supportGraph ≤ G_start.supportGraph ∧
              ∀ x : Fin n → ℝ,
                (1 - ε') ^ rem * (x ⬝ᵥ (G_start.combLaplacian *ᵥ x)) ≤
                  x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ∧
                x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ≤
                  (1 + ε') ^ rem * (x ⬝ᵥ (G_start.combLaplacian *ᵥ x))) ∧
          (∀ u v : Fin n, D.unionGraph.Adj u v → ¬ seen.Adj u v → surv s(u, v) →
            ¬ ∀ r : Fin rem, ωRem r s(u, v) = 0)}).toReal ≤
          (rem : ℝ) * (2 * (n : ℝ) * Real.exp (-ε' ^ 2 * (t : ℝ) / (12 * (4 * (k : ℝ) - 2))))) := by
  classical
  intro rem
  induction rem with
  | zero =>
      intro ℓ hsum seen pubW surv hpub_sub _ _ hseen_card
      have hℓT : ℓ = T := by omega
      refine ⟨fun ω inst ↦ ?_, fun ωPrefix ↦ ?_⟩
      · simp only [algSSOutcome] at inst ⊢
        have h1 : (@SimpleGraph.edgeFinset _ pubW.supportGraph inst).card ≤ seen.edgeFinset.card :=
          Finset.card_le_card fun e he ↦ by
            rw [SimpleGraph.mem_edgeFinset] at he ⊢
            exact SimpleGraph.edgeSet_mono hpub_sub he
        exact h1.trans (hℓT ▸ hseen_card)
      · have hempty : {ωRem : Fin 0 → Sym2 (Fin n) → Fin 4 |
            let ωFull : Fin T → Sym2 (Fin n) → Fin 4 := fun r ↦
              if hr : r.1 < ℓ then ωPrefix ⟨r.1, hr⟩ else ωRem ⟨r.1 - ℓ, by omega⟩
            let H_out := algSSOutcome w hw_nn hw_symm hw_self bundle ωFull 0 ℓ hsum seen pubW surv
            ¬ (H_out.supportGraph ≤
                (fullRoundGraph D w hw_nn hw_symm hw_self ℓ seen pubW surv).supportGraph ∧
                ∀ x : Fin n → ℝ,
                  (1 - ε') ^ 0 * (x ⬝ᵥ ((fullRoundGraph D w hw_nn hw_symm hw_self ℓ seen pubW
                    surv).combLaplacian *ᵥ x)) ≤ x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ∧
                  x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ≤
                    (1 + ε') ^ 0 * (x ⬝ᵥ ((fullRoundGraph D w hw_nn hw_symm hw_self ℓ seen pubW
                      surv).combLaplacian *ᵥ x))) ∧
            (∀ u v : Fin n, D.unionGraph.Adj u v → ¬ seen.Adj u v → surv s(u, v) →
              ¬ ∀ r : Fin 0, ωRem r s(u, v) = 0)} = ∅ := by
          ext ωRem
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            algSSOutcome, pow_zero, one_mul]
          rintro ⟨hbad, hno_unseen⟩
          have heqG : pubW = fullRoundGraph D w hw_nn hw_symm hw_self ℓ seen pubW surv := by
            ext u v
            change pubW.weight u v = if seen.Adj u v then pubW.weight u v
              else if D.unionGraph.Adj u v ∧ surv s(u, v) then (4 : ℝ) ^ ℓ * w u v else 0
            by_cases hseen : seen.Adj u v
            · simp [hseen]
            · simp only [hseen, ↓reduceIte]
              have hnot_cond : ¬ (D.unionGraph.Adj u v ∧ surv s(u, v)) := fun ⟨h1, h2⟩ ↦
                hno_unseen u v h1 hseen h2 (fun r ↦ r.elim0)
              simp only [hnot_cond, ↓reduceIte]
              exact pubW.weight_eq_zero_of_not_adj fun h ↦ hseen (hpub_sub h)
          apply hbad
          rw [← heqG]
          exact ⟨le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
        rw [hempty]
        simp
  | succ rem ih =>
      intro ℓ hsum seen pubW surv hpub_sub hpub_wt hseen_sub hseen_card
      have hℓ_lt : ℓ < T := by omega
      have hw_pos : ∀ u v, D.unionGraph.Adj u v → 0 < w u v := fun u v huv ↦ by
        have h1 := (hW_range u v huv).1
        have h2 : 0 < W_max / (2 : ℝ) ^ numScales := by positivity
        linarith
      set G_start := fullRoundGraph D w hw_nn hw_symm hw_self ℓ seen pubW surv
      set res := roundResistance w W_max ℓ seen pubW
      let D_ℓ : DistributedGraph s (Fin n) := fun j ↦ siteRoundGraph hs seen pubW surv j (D j)
      have hD_union : D_ℓ.unionGraph = G_start.supportGraph :=
        unionGraph_siteRoundGraph hs D w hw_nn hw_symm hw_self hw_pos ℓ seen pubW hpub_sub surv
      have hres_range : ∀ u v, D_ℓ.unionGraph.Adj u v →
          1 ≤ res u v ∧ res u v < (2 : ℝ) ^ (numScales + 2 * T) := by
        intro u v huv
        rw [hD_union, WeightedGraph.supportGraph_adj] at huv
        simp only [G_start, fullRoundGraph] at huv
        have hwt_bounds : w u v ≤ roundWeight w ℓ seen pubW u v ∧
            roundWeight w ℓ seen pubW u v ≤ (4 : ℝ) ^ ℓ * W_max ∧
            D.unionGraph.Adj u v := by
          unfold roundWeight
          by_cases hseen : seen.Adj u v
          · simp only [hseen, ↓reduceIte] at huv ⊢
            have hDadj := hseen_sub u v hseen
            rcases hpub_wt u v hseen with h0 | ⟨hlo, hhi⟩
            · linarith
            · exact ⟨hlo, hhi, hDadj⟩
          · simp only [hseen, ↓reduceIte] at huv ⊢
            have hcond : D.unionGraph.Adj u v ∧ surv s(u, v) := by
              by_contra hnot; simp [hnot] at huv
            have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
            exact ⟨by nlinarith [hw_pos u v hcond.1],
              mul_le_mul_of_nonneg_left (hW_range u v hcond.1).2 (by positivity), hcond.1⟩
        have hW_r := hW_range u v hwt_bounds.2.2
        have hwt_pos : 0 < roundWeight w ℓ seen pubW u v :=
          lt_of_lt_of_le (hw_pos u v hwt_bounds.2.2) hwt_bounds.1
        dsimp only [res, roundResistance]
        constructor
        · rw [← div_eq_mul_inv, one_le_div hwt_pos]
          exact hwt_bounds.2.1
        · rw [← div_eq_mul_inv, div_lt_iff₀ hwt_pos]
          have hpow4 : (4 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (2 * T) := by
            have h1 : (4 : ℝ) ^ ℓ = ((2 : ℝ) ^ 2) ^ ℓ := by norm_num
            rw [h1, ← pow_mul]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          have hpow_split : (2 : ℝ) ^ (numScales + 2 * T) =
              (2 : ℝ) ^ numScales * (2 : ℝ) ^ (2 * T) := pow_add 2 numScales (2 * T)
          rw [hpow_split]
          have hW_lt : W_max < (2 : ℝ) ^ numScales * w u v := by
            have := hW_r.1
            rwa [div_lt_iff₀ (by positivity), mul_comm] at this
          calc (4 : ℝ) ^ ℓ * W_max
              ≤ (2 : ℝ) ^ (2 * T) * W_max := mul_le_mul_of_nonneg_right hpow4 hW_pos.le
            _ < (2 : ℝ) ^ (2 * T) * ((2 : ℝ) ^ numScales * w u v) :=
                mul_lt_mul_of_pos_left hW_lt (by positivity)
            _ = (2 : ℝ) ^ numScales * (2 : ℝ) ^ (2 * T) * w u v := by ring
            _ ≤ (2 : ℝ) ^ numScales * (2 : ℝ) ^ (2 * T) * roundWeight w ℓ seen pubW u v :=
                mul_le_mul_of_nonneg_left hwt_bounds.1 (by positivity)
      have hbundle := hbundle_ok ℓ seen pubW surv hres_range
      set J := bundle ℓ seen pubW surv
      set J_union := ⨆ i : Fin t, J i
      have hJ_le_G : ∀ i : Fin t, J i ≤ G_start.supportGraph := fun i ↦ by
        rw [← hD_union]; exact hbundle.1 i
      have hJU_le_G : J_union ≤ G_start.supportGraph := iSup_le hJ_le_G
      have hupd_inv : ∀ coin₀ : Sym2 (Fin n) → Fin 4,
          let upd := updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union coin₀
          upd.2.supportGraph ≤ upd.1 ∧
          (∀ u v, upd.1.Adj u v → upd.2.weight u v = 0 ∨
            (w u v ≤ upd.2.weight u v ∧ upd.2.weight u v ≤ (4 : ℝ) ^ (ℓ + 1) * W_max)) ∧
          (∀ u v, upd.1.Adj u v → D.unionGraph.Adj u v) ∧
          (∀ [Fintype upd.1.edgeSet], upd.1.edgeFinset.card ≤ (ℓ + 1) * t * mooreEdgeCap n k) := by
        intro coin₀
        dsimp only [updatePublicState]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro u v huv
          rw [WeightedGraph.supportGraph_adj] at huv
          by_cases hJ : J_union.Adj u v
          · exact Or.inr hJ
          · simp only [hJ, ↓reduceIte] at huv
            by_cases hsc : seen.Adj u v ∧ coin₀ s(u, v) = 0
            · exact Or.inl hsc.1
            · simp [hsc] at huv
        · intro u v huv
          by_cases hJ : J_union.Adj u v
          · simp only [hJ, ↓reduceIte]
            have hGadj := hJU_le_G hJ
            by_cases hseen : seen.Adj u v
            · simp only [roundWeight, hseen, ↓reduceIte]
              rcases hpub_wt u v hseen with h0 | ⟨hlo, hhi⟩
              · exact Or.inl h0
              · right; refine ⟨hlo, hhi.trans ?_⟩
                rw [pow_succ']
                have h4nn : 0 ≤ (4 : ℝ) ^ ℓ * W_max := by positivity
                linarith
            · simp only [roundWeight, hseen, ↓reduceIte]
              rw [WeightedGraph.supportGraph_adj] at hGadj
              simp only [G_start, fullRoundGraph, hseen, ↓reduceIte] at hGadj
              have hcond : D.unionGraph.Adj u v ∧ surv s(u, v) := by
                by_contra hnot; simp [hnot] at hGadj
              right
              have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
              refine ⟨by nlinarith [hw_pos u v hcond.1], ?_⟩
              have h1 : (4 : ℝ) ^ ℓ * w u v ≤ (4 : ℝ) ^ ℓ * W_max :=
                mul_le_mul_of_nonneg_left (hW_range u v hcond.1).2 (by positivity)
              rw [pow_succ']
              nlinarith
          · simp only [hJ, ↓reduceIte]
            have hseen : seen.Adj u v := huv.resolve_right hJ
            by_cases hc : coin₀ s(u, v) = 0
            · simp only [hseen, hc, and_self, ↓reduceIte]
              rcases hpub_wt u v hseen with h0 | ⟨hlo, hhi⟩
              · left; rw [h0, mul_zero]
              · right
                have hwnn : 0 ≤ w u v := hw_nn u v
                rw [pow_succ']
                exact ⟨by linarith, by linarith⟩
            · simp [hc]
        · intro u v huv
          rcases huv with hseen | hJ
          · exact hseen_sub u v hseen
          · have hGadj := hJU_le_G hJ
            by_cases hseen : seen.Adj u v
            · exact hseen_sub u v hseen
            · rw [WeightedGraph.supportGraph_adj] at hGadj
              simp only [G_start, fullRoundGraph, hseen, ↓reduceIte] at hGadj
              by_contra hnot
              simp [hnot] at hGadj
        · intro _
          have hsub : (seen ⊔ J_union).edgeFinset ⊆
              seen.edgeFinset ∪ Finset.univ.biUnion fun i : Fin t ↦ (J i).edgeFinset := by
            intro e he
            rw [SimpleGraph.mem_edgeFinset] at he
            induction e using Sym2.ind with
            | _ a b =>
              rcases he with hs' | hJ'
              · exact Finset.mem_union_left _ (SimpleGraph.mem_edgeFinset.mpr hs')
              · obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp hJ'
                exact Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
                    SimpleGraph.mem_edgeFinset.mpr hi⟩)
          calc (seen ⊔ J_union).edgeFinset.card
              ≤ (seen.edgeFinset ∪ Finset.univ.biUnion fun i : Fin t ↦ (J i).edgeFinset).card :=
                Finset.card_le_card hsub
            _ ≤ seen.edgeFinset.card +
                  (Finset.univ.biUnion fun i : Fin t ↦ (J i).edgeFinset).card :=
                Finset.card_union_le _ _
            _ ≤ ℓ * t * mooreEdgeCap n k + ∑ i : Fin t, (J i).edgeFinset.card :=
                Nat.add_le_add hseen_card Finset.card_biUnion_le
            _ ≤ ℓ * t * mooreEdgeCap n k + ∑ _i : Fin t, mooreEdgeCap n k :=
                Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦ hbundle.2.2.1 i) _
            _ = (ℓ + 1) * t * mooreEdgeCap n k := by simp; ring
      refine ⟨fun ω inst ↦ ?_, fun ωPrefix ↦ ?_⟩
      · simp only [algSSOutcome] at inst ⊢
        have hu := hupd_inv (ω ⟨ℓ, hℓ_lt⟩)
        have hih1 := (ih (ℓ + 1) (by omega) _ _ (fun e ↦ surv e ∧ ω ⟨ℓ, hℓ_lt⟩ e = 0)
          hu.1 hu.2.1 hu.2.2.1 hu.2.2.2).1
        exact @hih1 ω inst
      · have hdist_G : ∀ u v : Fin n, G_start.supportGraph.Adj u v →
            (∀ i : Fin t, ¬ (J i).Adj u v) →
            ∀ i : Fin t, (J i).Reachable u v ∧
              WeightedGraph.weightedDist (J i) (fun a b ↦ (G_start.weight a b)⁻¹) u v ≤
                (4 * (k : ℝ) - 2) * (G_start.weight u v)⁻¹ := by
          intro u v huv hnotJ i
          have huv' : D_ℓ.unionGraph.Adj u v := hD_union.symm ▸ huv
          obtain ⟨hreach, hwd⟩ := hbundle.2.2.2 u v huv' hnotJ i
          refine ⟨hreach, ?_⟩
          have hscale_eq : ∀ a b : Fin n, G_start.supportGraph.Adj a b →
              res a b = ((4 : ℝ) ^ ℓ * W_max) * (G_start.weight a b)⁻¹ := by
            intro a b hab
            dsimp only [res, roundResistance, roundWeight, G_start, fullRoundGraph]
            by_cases hseen : seen.Adj a b
            · simp [hseen]
            · simp only [hseen, ↓reduceIte]
              rw [WeightedGraph.supportGraph_adj] at hab
              simp only [G_start, fullRoundGraph, hseen, ↓reduceIte] at hab
              have hcond : D.unionGraph.Adj a b ∧ surv s(a, b) := by
                by_contra hnot; simp [hnot] at hab
              simp [hcond]
          have hCpos : 0 < (4 : ℝ) ^ ℓ * W_max := by positivity
          have hwalk_scale : ∀ {a b : Fin n} (p : (J i).Walk a b),
              WeightedGraph.walkWeight res p =
                ((4 : ℝ) ^ ℓ * W_max) *
                  WeightedGraph.walkWeight (fun x y ↦ (G_start.weight x y)⁻¹) p := by
            intro a b p
            induction p with
            | nil => simp [WeightedGraph.walkWeight_nil]
            | @cons x y z hxy rest ihp =>
                simp only [WeightedGraph.walkWeight_cons, ihp, hscale_eq x y (hJ_le_G i hxy),
                  mul_add]
          have hdist_scale : WeightedGraph.weightedDist (J i) res u v =
              ((4 : ℝ) ^ ℓ * W_max) *
                WeightedGraph.weightedDist (J i) (fun a b ↦ (G_start.weight a b)⁻¹) u v := by
            have hres_nn : ∀ a b, (J i).Adj a b → 0 ≤ res a b := fun a b hab ↦
              le_trans zero_le_one (hres_range a b (hbundle.1 i hab)).1
            have hinv_nn : ∀ a b, (J i).Adj a b → 0 ≤ (G_start.weight a b)⁻¹ := fun a b _ ↦
              inv_nonneg.mpr (G_start.weight_nonneg a b)
            apply le_antisymm
            · by_contra hlt
              push Not at hlt
              rw [← lt_div_iff₀' hCpos] at hlt
              obtain ⟨q, hq⟩ := WeightedGraph.exists_walk_walkWeight_lt hinv_nn hreach hlt
              have hle := WeightedGraph.weightedDist_le_walkWeight hres_nn q
              rw [hwalk_scale q] at hle
              rw [lt_div_iff₀' hCpos] at hq
              linarith
            · by_contra hlt
              push Not at hlt
              obtain ⟨q, hq⟩ := WeightedGraph.exists_walk_walkWeight_lt hres_nn hreach hlt
              have hle := WeightedGraph.weightedDist_le_walkWeight hinv_nn q
              rw [hwalk_scale q] at hq
              nlinarith
          change WeightedGraph.weightedDist (J i) res u v ≤ (4 * (k : ℝ) - 2) * res u v at hwd
          rw [hdist_scale, hscale_eq u v huv] at hwd
          have hmul : ((4 : ℝ) ^ ℓ * W_max) *
                WeightedGraph.weightedDist (J i) (fun a b ↦ (G_start.weight a b)⁻¹) u v ≤
              ((4 : ℝ) ^ ℓ * W_max) * ((4 * (k : ℝ) - 2) * (G_start.weight u v)⁻¹) := by
            linarith
          exact le_of_mul_le_mul_left hmul hCpos
        have hk_alpha : 0 < 4 * (k : ℝ) - 2 := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have hstep0 := lightSS_spectral_approx ht G_start J hJ_le_G hbundle.2.1 hk_alpha hε'0 hε'1
          hdist_G
        let p0 := Cslib.Probability.PMF.pi (fun _ : Sym2 (Fin n) ↦ quarterCoinPMF)
        let pTail := Cslib.Probability.PMF.pi (fun _ : Fin rem ↦ p0)
        let pAll := Cslib.Probability.PMF.pi (fun _ : Fin (rem + 1) ↦ p0)
        let eSplit : (Sym2 (Fin n) → Fin 4) × (Fin rem → Sym2 (Fin n) → Fin 4) ≃
            (Fin (rem + 1) → Sym2 (Fin n) → Fin 4) :=
          { toFun := fun ⟨c0, wt⟩ ↦ Fin.cons c0 wt
            invFun := fun w ↦ (w 0, fun r ↦ w r.succ)
            left_inv := fun ⟨c0, wt⟩ ↦ by ext <;> simp
            right_inv := fun w ↦ by funext r; refine Fin.cases ?_ ?_ r <;> simp }
        have hpAll_eq : ∀ c0 wt,
            ((Cslib.Probability.PMF.pi (fun _ : Fin (rem + 1) ↦
              Cslib.Probability.PMF.pi (fun _ : Sym2 (Fin n) ↦ quarterCoinPMF)))
              (eSplit (c0, wt))).toReal =
            (p0 c0).toReal * (pTail wt).toReal := by
          intro c0 wt
          simp only [p0, pTail, eSplit, Equiv.coe_fn_mk, Cslib.Probability.PMF.pi_apply,
            Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ENNReal.toReal_mul]
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
        simp_rw [hpAll_eq]
        have hbound_pair : ∀ c0 : Sym2 (Fin n) → Fin 4, ∀ wt : Fin rem → Sym2 (Fin n) → Fin 4,
            (if eSplit (c0, wt) ∈ {ωRem : Fin (rem + 1) → Sym2 (Fin n) → Fin 4 |
                let ωFull : Fin T → Sym2 (Fin n) → Fin 4 := fun r ↦
                  if hr : r.1 < ℓ then ωPrefix ⟨r.1, hr⟩ else ωRem ⟨r.1 - ℓ, by omega⟩
                let H_out := algSSOutcome w hw_nn hw_symm hw_self bundle ωFull (rem + 1) ℓ hsum
                  seen pubW surv
                ¬ (H_out.supportGraph ≤ G_start.supportGraph ∧
                    ∀ x : Fin n → ℝ,
                      (1 - ε') ^ (rem + 1) * (x ⬝ᵥ (G_start.combLaplacian *ᵥ x)) ≤
                        x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ∧
                      x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ≤
                        (1 + ε') ^ (rem + 1) * (x ⬝ᵥ (G_start.combLaplacian *ᵥ x))) ∧
                (∀ u v : Fin n, D.unionGraph.Adj u v → ¬ seen.Adj u v → surv s(u, v) →
                  ¬ ∀ r : Fin (rem + 1), ωRem r s(u, v) = 0)} then
              (p0 c0).toReal * (pTail wt).toReal else 0) ≤
            (if c0 ∈ {c | ¬ IsSpectralSparsifier G_start (lightSSGraph G_start J_union c) ε'} then
              (p0 c0).toReal * (pTail wt).toReal else 0) +
            (if wt ∈ {ωRem : Fin rem → Sym2 (Fin n) → Fin 4 |
                let upd := updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union c0
                let ωPrefix' : Fin (ℓ + 1) → Sym2 (Fin n) → Fin 4 := fun r ↦
                  if hr : r.1 < ℓ then ωPrefix ⟨r.1, hr⟩ else c0
                let ωFull' : Fin T → Sym2 (Fin n) → Fin 4 := fun r ↦
                  if hr : r.1 < ℓ + 1 then ωPrefix' ⟨r.1, hr⟩
                  else ωRem ⟨r.1 - (ℓ + 1), by omega⟩
                let H_out := algSSOutcome w hw_nn hw_symm hw_self bundle ωFull' rem (ℓ + 1)
                  (by omega) upd.1 upd.2 (fun e ↦ surv e ∧ c0 e = 0)
                let G_next := fullRoundGraph D w hw_nn hw_symm hw_self (ℓ + 1) upd.1 upd.2
                  (fun e ↦ surv e ∧ c0 e = 0)
                ¬ (H_out.supportGraph ≤ G_next.supportGraph ∧
                    ∀ x : Fin n → ℝ,
                      (1 - ε') ^ rem * (x ⬝ᵥ (G_next.combLaplacian *ᵥ x)) ≤
                        x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ∧
                      x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ≤
                        (1 + ε') ^ rem * (x ⬝ᵥ (G_next.combLaplacian *ᵥ x))) ∧
                (∀ u v : Fin n, D.unionGraph.Adj u v → ¬ upd.1.Adj u v →
                  (surv s(u, v) ∧ c0 s(u, v) = 0) →
                  ¬ ∀ r : Fin rem, ωRem r s(u, v) = 0)} then
              (p0 c0).toReal * (pTail wt).toReal else 0) := by
          intro c0 wt
          have hnn : 0 ≤ (p0 c0).toReal * (pTail wt).toReal := by positivity
          by_cases hA :
              c0 ∈ {c | ¬ IsSpectralSparsifier G_start (lightSSGraph G_start J_union c) ε'}
          · simp only [hA, ↓reduceIte]
            split_ifs <;> linarith
          · simp only [hA, ↓reduceIte, zero_add]
            have hspec0 : IsSpectralSparsifier G_start (lightSSGraph G_start J_union c0) ε' := by
              simpa [Set.mem_ofPred_eq] using hA
            by_cases hL : eSplit (c0, wt) ∈ {ωRem : Fin (rem + 1) → Sym2 (Fin n) → Fin 4 |
                let ωFull : Fin T → Sym2 (Fin n) → Fin 4 := fun r ↦
                  if hr : r.1 < ℓ then ωPrefix ⟨r.1, hr⟩ else ωRem ⟨r.1 - ℓ, by omega⟩
                let H_out := algSSOutcome w hw_nn hw_symm hw_self bundle ωFull (rem + 1) ℓ hsum
                  seen pubW surv
                ¬ (H_out.supportGraph ≤ G_start.supportGraph ∧
                    ∀ x : Fin n → ℝ,
                      (1 - ε') ^ (rem + 1) * (x ⬝ᵥ (G_start.combLaplacian *ᵥ x)) ≤
                        x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ∧
                      x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ≤
                        (1 + ε') ^ (rem + 1) * (x ⬝ᵥ (G_start.combLaplacian *ᵥ x))) ∧
                (∀ u v : Fin n, D.unionGraph.Adj u v → ¬ seen.Adj u v → surv s(u, v) →
                  ¬ ∀ r : Fin (rem + 1), ωRem r s(u, v) = 0)}
            · simp only [hL, ↓reduceIte]
              have hB : wt ∈ {ωRem : Fin rem → Sym2 (Fin n) → Fin 4 |
                  let upd := updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union c0
                  let ωPrefix' : Fin (ℓ + 1) → Sym2 (Fin n) → Fin 4 := fun r ↦
                    if hr : r.1 < ℓ then ωPrefix ⟨r.1, hr⟩ else c0
                  let ωFull' : Fin T → Sym2 (Fin n) → Fin 4 := fun r ↦
                    if hr : r.1 < ℓ + 1 then ωPrefix' ⟨r.1, hr⟩
                    else ωRem ⟨r.1 - (ℓ + 1), by omega⟩
                  let H_out := algSSOutcome w hw_nn hw_symm hw_self bundle ωFull' rem (ℓ + 1)
                    (by omega) upd.1 upd.2 (fun e ↦ surv e ∧ c0 e = 0)
                  let G_next := fullRoundGraph D w hw_nn hw_symm hw_self (ℓ + 1) upd.1 upd.2
                    (fun e ↦ surv e ∧ c0 e = 0)
                  ¬ (H_out.supportGraph ≤ G_next.supportGraph ∧
                      ∀ x : Fin n → ℝ,
                        (1 - ε') ^ rem * (x ⬝ᵥ (G_next.combLaplacian *ᵥ x)) ≤
                          x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ∧
                        x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ≤
                          (1 + ε') ^ rem * (x ⬝ᵥ (G_next.combLaplacian *ᵥ x))) ∧
                  (∀ u v : Fin n, D.unionGraph.Adj u v → ¬ upd.1.Adj u v →
                    (surv s(u, v) ∧ c0 s(u, v) = 0) →
                    ¬ ∀ r : Fin rem, ωRem r s(u, v) = 0)} := by
                simp only [Set.mem_ofPred_eq] at hL ⊢
                have hωeq : (fun r : Fin T ↦
                    if hr : r.1 < ℓ then ωPrefix ⟨r.1, hr⟩
                    else eSplit (c0, wt) ⟨r.1 - ℓ, by omega⟩) =
                    (fun r : Fin T ↦
                      if hr : r.1 < ℓ + 1 then
                        (if hr' : r.1 < ℓ then ωPrefix ⟨r.1, hr'⟩ else c0)
                      else wt ⟨r.1 - (ℓ + 1), by omega⟩) := by
                  funext r
                  by_cases h1 : r.1 < ℓ
                  · have h2 : r.1 < ℓ + 1 := by omega
                    simp [h1, h2]
                  · by_cases h2 : r.1 < ℓ + 1
                    · have hsub : r.1 - ℓ = 0 := by omega
                      simp only [h1, h2, ↓reduceDIte, eSplit, Equiv.coe_fn_mk]
                      have hfin0 : (⟨r.1 - ℓ, by omega⟩ : Fin (rem + 1)) = 0 := Fin.ext hsub
                      rw [hfin0, Fin.cons_zero]
                    · simp only [h1, h2, ↓reduceDIte, eSplit, Equiv.coe_fn_mk]
                      have hfinS : (⟨r.1 - ℓ, by omega⟩ : Fin (rem + 1)) =
                          Fin.succ ⟨r.1 - (ℓ + 1), by omega⟩ := Fin.ext (by simp; omega)
                      rw [hfinS, Fin.cons_succ]
                have hH_eq : algSSOutcome w hw_nn hw_symm hw_self bundle
                      (fun r : Fin T ↦ if hr : r.1 < ℓ then ωPrefix ⟨r.1, hr⟩
                        else eSplit (c0, wt) ⟨r.1 - ℓ, by omega⟩)
                      (rem + 1) ℓ hsum seen pubW surv =
                    algSSOutcome w hw_nn hw_symm hw_self bundle
                      (fun r : Fin T ↦ if hr : r.1 < ℓ + 1 then
                          (if hr' : r.1 < ℓ then ωPrefix ⟨r.1, hr'⟩ else c0)
                        else wt ⟨r.1 - (ℓ + 1), by omega⟩)
                      rem (ℓ + 1) (by omega)
                      (updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union c0).1
                      (updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union c0).2
                      (fun e ↦ surv e ∧ c0 e = 0) := by
                  rw [hωeq]
                  simp only [algSSOutcome]
                  have hlt_not : ¬ (ℓ < ℓ) := lt_irrefl ℓ
                  have hlt_succ : ℓ < ℓ + 1 := Nat.lt_succ_self ℓ
                  simp only [hlt_succ, hlt_not, ↓reduceDIte]
                  rfl
                refine ⟨fun hgood_tail ↦ hL.1 ?_, fun u v hD hnot_upd ⟨hsurv, hc0⟩ hall_tail ↦ ?_⟩
                · rw [hH_eq]
                  have hGnext_eq := updatePublicState_matches_lightSS D w hw_nn hw_symm hw_self
                    ℓ seen pubW surv J_union hJU_le_G c0
                  rw [hGnext_eq] at hgood_tail
                  have hcomp := isSpectralSparsifier_mul
                    (pow_nonneg (by linarith : 0 ≤ 1 - ε') rem)
                    (pow_nonneg (by linarith : 0 ≤ 1 + ε') rem)
                    hspec0 hgood_tail
                  simpa only [pow_succ'] using hcomp
                · have hnot_seen : ¬ seen.Adj u v := fun hs' ↦ hnot_upd (Or.inl hs')
                  exact hL.2 u v hD hnot_seen hsurv (fun r ↦ Fin.cases hc0 hall_tail r)
              simp only [hB, ↓reduceIte, le_rfl]
            · simp only [hL, ↓reduceIte]
              split_ifs <;> linarith
        have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset (Sym2 (Fin n) → Fin 4)))
          fun c0 _ ↦ Finset.sum_le_sum
            (s := (Finset.univ : Finset (Fin rem → Sym2 (Fin n) → Fin 4)))
            fun wt _ ↦ hbound_pair c0 wt
        have hsum_pTail_one : ∑ wt : Fin rem → Sym2 (Fin n) → Fin 4, (pTail wt).toReal = 1 := by
          have h1 : (∑ wt, pTail wt) = 1 := by
            have hts := pTail.tsum_coe
            rwa [tsum_eq_sum (s := Finset.univ) fun r hr ↦ absurd (Finset.mem_univ r) hr] at hts
          rw [← ENNReal.toReal_sum fun r _ ↦ pTail.apply_ne_top r, h1, ENNReal.toReal_one]
        have hsum_p0_one : ∑ c0 : Sym2 (Fin n) → Fin 4, (p0 c0).toReal = 1 := by
          have h1 : (∑ c0, p0 c0) = 1 := by
            have hts := p0.tsum_coe
            rwa [tsum_eq_sum (s := Finset.univ) fun r hr ↦ absurd (Finset.mem_univ r) hr] at hts
          rw [← ENNReal.toReal_sum fun r _ ↦ p0.apply_ne_top r, h1, ENNReal.toReal_one]
        have hterm1 : (∑ c0 : Sym2 (Fin n) → Fin 4, ∑ wt : Fin rem → Sym2 (Fin n) → Fin 4,
            if c0 ∈ {c | ¬ IsSpectralSparsifier G_start (lightSSGraph G_start J_union c) ε'} then
              (p0 c0).toReal * (pTail wt).toReal else 0) ≤
            2 * (n : ℝ) * Real.exp (-ε' ^ 2 * (t : ℝ) / (12 * (4 * (k : ℝ) - 2))) := by
          have heq : (∑ c0 : Sym2 (Fin n) → Fin 4, ∑ wt : Fin rem → Sym2 (Fin n) → Fin 4,
              if c0 ∈ {c | ¬ IsSpectralSparsifier G_start (lightSSGraph G_start J_union c) ε'} then
                (p0 c0).toReal * (pTail wt).toReal else 0) =
              (p0.toOuterMeasure {c |
                ¬ IsSpectralSparsifier G_start (lightSSGraph G_start J_union c) ε'}).toReal := by
            rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
            refine Finset.sum_congr rfl fun c0 _ ↦ ?_
            by_cases hc :
                c0 ∈ {c | ¬ IsSpectralSparsifier G_start (lightSSGraph G_start J_union c) ε'}
            · simp only [hc, ↓reduceIte, ← Finset.mul_sum, hsum_pTail_one, mul_one]
            · simp [hc]
          rw [heq]
          exact hstep0
        have hterm2 : (∑ c0 : Sym2 (Fin n) → Fin 4, ∑ wt : Fin rem → Sym2 (Fin n) → Fin 4,
            if wt ∈ {ωRem : Fin rem → Sym2 (Fin n) → Fin 4 |
                let upd := updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union c0
                let ωPrefix' : Fin (ℓ + 1) → Sym2 (Fin n) → Fin 4 := fun r ↦
                  if hr : r.1 < ℓ then ωPrefix ⟨r.1, hr⟩ else c0
                let ωFull' : Fin T → Sym2 (Fin n) → Fin 4 := fun r ↦
                  if hr : r.1 < ℓ + 1 then ωPrefix' ⟨r.1, hr⟩
                  else ωRem ⟨r.1 - (ℓ + 1), by omega⟩
                let H_out := algSSOutcome w hw_nn hw_symm hw_self bundle ωFull' rem (ℓ + 1)
                  (by omega) upd.1 upd.2 (fun e ↦ surv e ∧ c0 e = 0)
                let G_next := fullRoundGraph D w hw_nn hw_symm hw_self (ℓ + 1) upd.1 upd.2
                  (fun e ↦ surv e ∧ c0 e = 0)
                ¬ (H_out.supportGraph ≤ G_next.supportGraph ∧
                    ∀ x : Fin n → ℝ,
                      (1 - ε') ^ rem * (x ⬝ᵥ (G_next.combLaplacian *ᵥ x)) ≤
                        x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ∧
                      x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ≤
                        (1 + ε') ^ rem * (x ⬝ᵥ (G_next.combLaplacian *ᵥ x))) ∧
                (∀ u v : Fin n, D.unionGraph.Adj u v → ¬ upd.1.Adj u v →
                  (surv s(u, v) ∧ c0 s(u, v) = 0) →
                  ¬ ∀ r : Fin rem, ωRem r s(u, v) = 0)} then
              (p0 c0).toReal * (pTail wt).toReal else 0) ≤
            (rem : ℝ) * (2 * (n : ℝ) * Real.exp (-ε' ^ 2 * (t : ℝ) / (12 * (4 * (k : ℝ) -
              2)))) := by
          have hinner : ∀ c0 : Sym2 (Fin n) → Fin 4,
              (∑ wt : Fin rem → Sym2 (Fin n) → Fin 4,
                if wt ∈ {ωRem : Fin rem → Sym2 (Fin n) → Fin 4 |
                    let upd := updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union c0
                    let ωPrefix' : Fin (ℓ + 1) → Sym2 (Fin n) → Fin 4 := fun r ↦
                      if hr : r.1 < ℓ then ωPrefix ⟨r.1, hr⟩ else c0
                    let ωFull' : Fin T → Sym2 (Fin n) → Fin 4 := fun r ↦
                      if hr : r.1 < ℓ + 1 then ωPrefix' ⟨r.1, hr⟩
                      else ωRem ⟨r.1 - (ℓ + 1), by omega⟩
                    let H_out := algSSOutcome w hw_nn hw_symm hw_self bundle ωFull' rem (ℓ + 1)
                      (by omega) upd.1 upd.2 (fun e ↦ surv e ∧ c0 e = 0)
                    let G_next := fullRoundGraph D w hw_nn hw_symm hw_self (ℓ + 1) upd.1 upd.2
                      (fun e ↦ surv e ∧ c0 e = 0)
                    ¬ (H_out.supportGraph ≤ G_next.supportGraph ∧
                        ∀ x : Fin n → ℝ,
                          (1 - ε') ^ rem * (x ⬝ᵥ (G_next.combLaplacian *ᵥ x)) ≤
                            x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ∧
                          x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ≤
                            (1 + ε') ^ rem * (x ⬝ᵥ (G_next.combLaplacian *ᵥ x))) ∧
                    (∀ u v : Fin n, D.unionGraph.Adj u v → ¬ upd.1.Adj u v →
                      (surv s(u, v) ∧ c0 s(u, v) = 0) →
                      ¬ ∀ r : Fin rem, ωRem r s(u, v) = 0)} then
                  (p0 c0).toReal * (pTail wt).toReal else 0) ≤
              (p0 c0).toReal * ((rem : ℝ) *
                (2 * (n : ℝ) * Real.exp (-ε' ^ 2 * (t : ℝ) / (12 * (4 * (k : ℝ) - 2))))) := by
            intro c0
            have hu := hupd_inv c0
            have heq_sum :
                (∑ wt : Fin rem → Sym2 (Fin n) → Fin 4,
                  if wt ∈ {ωRem : Fin rem → Sym2 (Fin n) → Fin 4 |
                      let upd := updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union c0
                      let ωPrefix' : Fin (ℓ + 1) → Sym2 (Fin n) → Fin 4 := fun r ↦
                        if hr : r.1 < ℓ then ωPrefix ⟨r.1, hr⟩ else c0
                      let ωFull' : Fin T → Sym2 (Fin n) → Fin 4 := fun r ↦
                        if hr : r.1 < ℓ + 1 then ωPrefix' ⟨r.1, hr⟩
                        else ωRem ⟨r.1 - (ℓ + 1), by omega⟩
                      let H_out := algSSOutcome w hw_nn hw_symm hw_self bundle ωFull' rem (ℓ + 1)
                        (by omega) upd.1 upd.2 (fun e ↦ surv e ∧ c0 e = 0)
                      let G_next := fullRoundGraph D w hw_nn hw_symm hw_self (ℓ + 1) upd.1 upd.2
                        (fun e ↦ surv e ∧ c0 e = 0)
                      ¬ (H_out.supportGraph ≤ G_next.supportGraph ∧
                          ∀ x : Fin n → ℝ,
                            (1 - ε') ^ rem * (x ⬝ᵥ (G_next.combLaplacian *ᵥ x)) ≤
                              x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ∧
                            x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ≤
                              (1 + ε') ^ rem * (x ⬝ᵥ (G_next.combLaplacian *ᵥ x))) ∧
                      (∀ u v : Fin n, D.unionGraph.Adj u v → ¬ upd.1.Adj u v →
                        (surv s(u, v) ∧ c0 s(u, v) = 0) →
                        ¬ ∀ r : Fin rem, ωRem r s(u, v) = 0)} then
                    (p0 c0).toReal * (pTail wt).toReal else 0) =
                  (p0 c0).toReal * (pTail.toOuterMeasure {ωRem |
                      let ωFull := fun r : Fin T ↦
                        if hr : r.1 < ℓ + 1 then
                          (if hr_1 : r.1 < ℓ then ωPrefix ⟨r.1, hr_1⟩ else c0)
                        else ωRem ⟨r.1 - (ℓ + 1), by omega⟩
                      let H_out := algSSOutcome w hw_nn hw_symm hw_self bundle ωFull rem (ℓ + 1)
                        (by omega)
                        (updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union c0).1
                        (updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union c0).2
                        (fun e ↦ surv e ∧ c0 e = 0)
                      let G_next := fullRoundGraph D w hw_nn hw_symm hw_self (ℓ + 1)
                        (updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union c0).1
                        (updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union c0).2
                        (fun e ↦ surv e ∧ c0 e = 0)
                      ¬ (H_out.supportGraph ≤ G_next.supportGraph ∧
                          ∀ x : Fin n → ℝ,
                            (1 - ε') ^ rem * (x ⬝ᵥ (G_next.combLaplacian *ᵥ x)) ≤
                              x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ∧
                            x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ≤
                              (1 + ε') ^ rem * (x ⬝ᵥ (G_next.combLaplacian *ᵥ x))) ∧
                      (∀ u v : Fin n, D.unionGraph.Adj u v →
                        ¬ (updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union c0).1.Adj
                          u v →
                        (surv s(u, v) ∧ c0 s(u, v) = 0) →
                        ¬ ∀ r : Fin rem, ωRem r s(u, v) = 0)}).toReal := by
              rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
              refine Finset.sum_congr rfl fun wt _ ↦ ?_
              by_cases hmem : wt ∈ {ωRem : Fin rem → Sym2 (Fin n) → Fin 4 |
                  let upd := updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union c0
                  let ωPrefix' : Fin (ℓ + 1) → Sym2 (Fin n) → Fin 4 := fun r ↦
                    if hr : r.1 < ℓ then ωPrefix ⟨r.1, hr⟩ else c0
                  let ωFull' : Fin T → Sym2 (Fin n) → Fin 4 := fun r ↦
                    if hr : r.1 < ℓ + 1 then ωPrefix' ⟨r.1, hr⟩
                    else ωRem ⟨r.1 - (ℓ + 1), by omega⟩
                  let H_out := algSSOutcome w hw_nn hw_symm hw_self bundle ωFull' rem (ℓ + 1)
                    (by omega) upd.1 upd.2 (fun e ↦ surv e ∧ c0 e = 0)
                  let G_next := fullRoundGraph D w hw_nn hw_symm hw_self (ℓ + 1) upd.1 upd.2
                    (fun e ↦ surv e ∧ c0 e = 0)
                  ¬ (H_out.supportGraph ≤ G_next.supportGraph ∧
                      ∀ x : Fin n → ℝ,
                        (1 - ε') ^ rem * (x ⬝ᵥ (G_next.combLaplacian *ᵥ x)) ≤
                          x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ∧
                        x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ≤
                          (1 + ε') ^ rem * (x ⬝ᵥ (G_next.combLaplacian *ᵥ x))) ∧
                  (∀ u v : Fin n, D.unionGraph.Adj u v → ¬ upd.1.Adj u v →
                    (surv s(u, v) ∧ c0 s(u, v) = 0) →
                    ¬ ∀ r : Fin rem, ωRem r s(u, v) = 0)}
              · simp only [hmem, ↓reduceIte]
              · simp only [hmem, ↓reduceIte, mul_zero]
            rw [heq_sum]
            have hih' := (ih (ℓ + 1) (by omega) _ _ (fun e ↦ surv e ∧ c0 e = 0)
              hu.1 hu.2.1 hu.2.2.1 hu.2.2.2).2
              (fun r ↦ if hr : r.1 < ℓ then ωPrefix ⟨r.1, hr⟩ else c0)
            exact mul_le_mul_of_nonneg_left hih' ENNReal.toReal_nonneg
          calc (∑ c0, ∑ wt, _)
              ≤ ∑ c0 : Sym2 (Fin n) → Fin 4, (p0 c0).toReal * ((rem : ℝ) *
                  (2 * (n : ℝ) * Real.exp (-ε' ^ 2 * (t : ℝ) / (12 * (4 * (k : ℝ) - 2))))) :=
                Finset.sum_le_sum fun c0 _ ↦ hinner c0
            _ = (∑ c0, (p0 c0).toReal) * ((rem : ℝ) *
                  (2 * (n : ℝ) * Real.exp (-ε' ^ 2 * (t : ℝ) / (12 * (4 * (k : ℝ) - 2))))) :=
                (Finset.sum_mul _ _ _).symm
            _ = (rem : ℝ) * (2 * (n : ℝ) *
                  Real.exp (-ε' ^ 2 * (t : ℝ) / (12 * (4 * (k : ℝ) - 2)))) := by
                rw [hsum_p0_one, one_mul]
        simp_rw [Finset.sum_add_distrib] at hsum_all
        have hcast_succ : ((rem + 1 : ℕ) : ℝ) = (rem : ℝ) + 1 := by push_cast; ring
        rw [hcast_succ]
        have hcomb := hsum_all.trans (add_le_add hterm1 hterm2)
        linarith

/-- Union bound on the event that some edge of `G` survives all `T` quarter-coin rounds:
probability at most `|E(G)| * (1 / 4) ^ T`. -/
private lemma prob_exists_surviving_edge_le {n T : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] :
    let pT := Cslib.Probability.PMF.pi (fun _ : Fin T ↦
      Cslib.Probability.PMF.pi (fun _ : Sym2 (Fin n) ↦ quarterCoinPMF))
    (pT.toOuterMeasure {ω : Fin T → Sym2 (Fin n) → Fin 4 |
        ∃ u v : Fin n, G.Adj u v ∧ ∀ r : Fin T, ω r s(u, v) = 0}).toReal ≤
      (G.edgeFinset.card : ℝ) * (1 / 4 : ℝ) ^ T := by
  classical
  intro pT
  have hsingle : ∀ e : Sym2 (Fin n),
      (pT.toOuterMeasure {ω : Fin T → Sym2 (Fin n) → Fin 4 | ∀ r : Fin T, ω r e = 0}).toReal =
        (1 / 4 : ℝ) ^ T := by
    intro e
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hp_val : ∀ ω : Fin T → Sym2 (Fin n) → Fin 4,
        (pT ω).toReal = (1 / 4 : ℝ) ^ (T * Fintype.card (Sym2 (Fin n))) := fun ω ↦ by
      simp only [pT, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, quarterCoinPMF_toReal,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_mul, mul_comm]
    have hcard : (Finset.univ.filter fun ω : Fin T → Sym2 (Fin n) → Fin 4 ↦
        ∀ r : Fin T, ω r e = 0).card =
        4 ^ (T * (Fintype.card (Sym2 (Fin n)) - 1)) := by
      let eBi : {ω : Fin T → Sym2 (Fin n) → Fin 4 // ∀ r, ω r e = 0} ≃
          (Fin T → {e' : Sym2 (Fin n) // e' ≠ e} → Fin 4) :=
        { toFun := fun ⟨ω, _⟩ r e' ↦ ω r e'.1
          invFun := fun f ↦
            ⟨fun r e' ↦ if h : e' = e then 0 else f r ⟨e', h⟩, fun r ↦ by simp⟩
          left_inv := fun ⟨ω, hω⟩ ↦ by
            apply Subtype.ext; funext r e'
            by_cases h : e' = e
            · subst h; simp [hω r]
            · simp [h]
          right_inv := fun f ↦ by
            funext r ⟨e', he'⟩; simp [he'] }
      have hcard_eq1 : Fintype.card {x : Sym2 (Fin n) // x = e} = 1 := Fintype.card_unique
      rw [← Fintype.card_subtype, Fintype.card_congr eBi, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype_compl,
        hcard_eq1, ← pow_mul, mul_comm]
    have hpos_sym : 1 ≤ Fintype.card (Sym2 (Fin n)) := by
      have : Nonempty (Sym2 (Fin n)) := ⟨e⟩
      exact Fintype.card_pos
    have hfilt : (∑ ω : Fin T → Sym2 (Fin n) → Fin 4,
        if ω ∈ {ω | ∀ r : Fin T, ω r e = 0} then (pT ω).toReal else 0) =
        ((Finset.univ.filter fun ω : Fin T → Sym2 (Fin n) → Fin 4 ↦
          ∀ r : Fin T, ω r e = 0).card : ℝ) *
        (1 / 4 : ℝ) ^ (T * Fintype.card (Sym2 (Fin n))) := by
      rw [← Finset.sum_filter]
      have heq_f : Finset.univ.filter (fun ω : Fin T → Sym2 (Fin n) → Fin 4 ↦
          ω ∈ {ω | ∀ r : Fin T, ω r e = 0}) =
          Finset.univ.filter (fun ω : Fin T → Sym2 (Fin n) → Fin 4 ↦
            ∀ r : Fin T, ω r e = 0) := by
        ext ω; simp [Set.mem_ofPred_eq]
      rw [heq_f, Finset.sum_congr rfl (fun ω _ ↦ hp_val ω), Finset.sum_const, nsmul_eq_mul]
    have hsum_congr : (∑ a : Fin T → Sym2 (Fin n) → Fin 4,
        @ite ℝ (a ∈ {ω | ∀ r : Fin T, ω r e = 0}) (Classical.propDecidable _) (pT a).toReal 0) =
        ∑ ω : Fin T → Sym2 (Fin n) → Fin 4,
          if ω ∈ {ω | ∀ r : Fin T, ω r e = 0} then (pT ω).toReal else 0 :=
      Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> rfl
    rw [hsum_congr, hfilt, hcard]
    push_cast
    have hmul_sub : T * (Fintype.card (Sym2 (Fin n)) - 1) + T =
        T * Fintype.card (Sym2 (Fin n)) := by
      have : Fintype.card (Sym2 (Fin n)) - 1 + 1 = Fintype.card (Sym2 (Fin n)) := by omega
      calc T * (Fintype.card (Sym2 (Fin n)) - 1) + T
          = T * (Fintype.card (Sym2 (Fin n)) - 1 + 1) := by ring
        _ = T * Fintype.card (Sym2 (Fin n)) := by rw [this]
    simp only [one_div, inv_pow]
    rw [← hmul_sub, pow_add]
    field_simp
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hle_sum : (∑ ω, @ite ℝ (ω ∈ {ω : Fin T → Sym2 (Fin n) → Fin 4 |
        ∃ u v : Fin n, G.Adj u v ∧ ∀ r : Fin T, ω r s(u, v) = 0})
        (Classical.propDecidable _) (pT ω).toReal 0) ≤
      ∑ e ∈ G.edgeFinset, (pT.toOuterMeasure {ω | ∀ r : Fin T, ω r e = 0}).toReal := by
    simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    by_cases hex : ω ∈ {ω : Fin T → Sym2 (Fin n) → Fin 4 |
        ∃ u v : Fin n, G.Adj u v ∧ ∀ r : Fin T, ω r s(u, v) = 0}
    · simp only [hex, ↓reduceIte]
      obtain ⟨u, v, huv, hall⟩ := hex
      have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      have h1 := Finset.single_le_sum
        (f := fun e ↦ @ite ℝ (ω ∈ {ω : Fin T → Sym2 (Fin n) → Fin 4 | ∀ r : Fin T, ω r e = 0})
          (Classical.propDecidable _) (pT ω).toReal 0)
        (fun e _ ↦ by split_ifs <;> positivity) hmem
      have hval : (@ite ℝ (ω ∈ {ω : Fin T → Sym2 (Fin n) → Fin 4 | ∀ r : Fin T, ω r s(u, v) = 0})
          (Classical.propDecidable _) (pT ω).toReal 0) = (pT ω).toReal := by
        simp [Set.mem_ofPred_eq, hall]
      rwa [hval] at h1
    · simp only [hex, ↓reduceIte]
      exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> positivity
  calc _ ≤ ∑ e ∈ G.edgeFinset, (pT.toOuterMeasure {ω | ∀ r : Fin T, ω r e = 0}).toReal := hle_sum
    _ = ∑ _e ∈ G.edgeFinset, (1 / 4 : ℝ) ^ T := Finset.sum_congr rfl fun e _ ↦ hsingle e
    _ = (G.edgeFinset.card : ℝ) * (1 / 4 : ℝ) ^ T := by simp

/-- Combined sparsity and spectral approximation probability guarantee for `algSSOutcome`. -/
theorem algSSOutcome_guarantees {n s t k numScales T : ℕ}
    (hs : 0 < s) (ht : 0 < t) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0)
    {W_max ε : ℝ} (hW_pos : 0 < W_max) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (D : DistributedGraph s (Fin n))
    (hrange : ∀ u v, D.unionGraph.Adj u v → W_max / (2 : ℝ) ^ numScales < w u v ∧ w u v ≤ W_max)
    (bundle : ℕ → SimpleGraph (Fin n) → WeightedGraph (Fin n) → (Sym2 (Fin n) → Prop) →
      Fin t → SimpleGraph (Fin n))
    (hbundle_ok : ValidBundleOracle (k := k) (numScales := numScales) (T :=
      T) hs w W_max D bundle) :
    let G := DistributedWeightedGraph.toWeightedGraph ⟨D, w, hw_nn, hw_symm, hw_self⟩
    let pT := Cslib.Probability.PMF.pi (fun _ : Fin T ↦
      Cslib.Probability.PMF.pi (fun _ : Sym2 (Fin n) ↦ quarterCoinPMF))
    (∀ ω : Fin T → Sym2 (Fin n) → Fin 4, ∀ [Fintype (algSSOutcome w hw_nn hw_symm hw_self bundle ω
        T 0 (by omega) ⊥ WeightedGraph.zero (fun _ ↦ True)).supportGraph.edgeSet],
      (algSSOutcome w hw_nn hw_symm hw_self bundle ω T 0 (by omega) ⊥ WeightedGraph.zero
        (fun _ ↦ True)).supportGraph.edgeFinset.card ≤ T * t * mooreEdgeCap n k) ∧
    (∀ [Fintype D.unionGraph.edgeSet],
      (pT.toOuterMeasure {ω : Fin T → Sym2 (Fin n) → Fin 4 |
        ¬ IsSpectralSparsifier G (algSSOutcome w hw_nn hw_symm hw_self bundle ω T 0
          (by omega) ⊥ WeightedGraph.zero (fun _ ↦ True)) ε}).toReal ≤
        2 * (T : ℝ) * (n : ℝ) *
          Real.exp (-(ε / (2 * (T : ℝ))) ^ 2 * (t : ℝ) / (12 * (4 * (k : ℝ) - 2))) +
        (D.unionGraph.edgeFinset.card : ℝ) * (1 / 4 : ℝ) ^ T) := by
  classical
  intro G pT
  set ε' := ε / (2 * (T : ℝ))
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have htel := telescoping_spectral_bounds hT hε0 hε1
  have han := algSSOutcome_analysis hs ht hk hT w hw_nn hw_symm hw_self W_max hW_pos D hrange
    bundle hbundle_ok hε'0 hε'1 T 0 (by omega) ⊥ WeightedGraph.zero (fun _ ↦ True)
    (by intro u v h; simp [WeightedGraph.supportGraph_adj] at h)
    (by intro u v h; exact False.elim h) (by intro u v h; exact False.elim h)
    (by intro _; simp)
  refine ⟨han.1, ?_⟩
  intro instF
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hG0_eq : fullRoundGraph D w hw_nn hw_symm hw_self 0 ⊥ WeightedGraph.zero (fun _ ↦ True) =
      G := by
    ext u v
    simp only [fullRoundGraph]
    by_cases hadj : D.unionGraph.Adj u v
    · rw [DistributedWeightedGraph.toWeightedGraph_weight_of_adj
        ⟨D, w, hw_nn, hw_symm, hw_self⟩ hadj]
      simp [hadj]
    · rw [DistributedWeightedGraph.toWeightedGraph_weight_of_not_adj
        ⟨D, w, hw_nn, hw_symm, hw_self⟩ hadj]
      simp [hadj]
  have hprob1 := han.2 Fin.elim0
  have hprob2 := @prob_exists_surviving_edge_le n T D.unionGraph instF
  dsimp only at hprob1 hprob2
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hprob1 hprob2
  let E0 : Set (Fin T → Sym2 (Fin n) → Fin 4) :=
    {ω | ¬ IsSpectralSparsifier G (algSSOutcome w hw_nn hw_symm hw_self bundle ω T 0 (by omega)
      ⊥ WeightedGraph.zero (fun _ ↦ True)) ε}
  let E1 : Set (Fin T → Sym2 (Fin n) → Fin 4) :=
    {ωRem |
      let ωFull : Fin T → Sym2 (Fin n) → Fin 4 := fun r ↦
        if hr : r.1 < 0 then Fin.elim0 ⟨r.1, hr⟩ else ωRem ⟨r.1 - 0, by omega⟩
      let H_out := algSSOutcome w hw_nn hw_symm hw_self bundle ωFull T 0 (by omega) ⊥
        WeightedGraph.zero (fun _ ↦ True)
      ¬ (H_out.supportGraph ≤
          (fullRoundGraph D w hw_nn hw_symm hw_self 0 ⊥ WeightedGraph.zero
            (fun _ ↦ True)).supportGraph ∧
          ∀ x : Fin n → ℝ,
            (1 - ε') ^ T * (x ⬝ᵥ ((fullRoundGraph D w hw_nn hw_symm hw_self 0 ⊥
              WeightedGraph.zero (fun _ ↦ True)).combLaplacian *ᵥ x)) ≤
              x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ∧
            x ⬝ᵥ (H_out.combLaplacian *ᵥ x) ≤
              (1 + ε') ^ T * (x ⬝ᵥ ((fullRoundGraph D w hw_nn hw_symm hw_self 0 ⊥
                WeightedGraph.zero (fun _ ↦ True)).combLaplacian *ᵥ x))) ∧
      (∀ u v : Fin n, D.unionGraph.Adj u v → ¬ (⊥ : SimpleGraph (Fin n)).Adj u v →
        True → ¬ ∀ r : Fin T, ωRem r s(u, v) = 0)}
  let E2 : Set (Fin T → Sym2 (Fin n) → Fin 4) :=
    {ω | ∃ u v : Fin n, D.unionGraph.Adj u v ∧ ∀ r : Fin T, ω r s(u, v) = 0}
  have hsub_union : E0 ⊆ E1 ∪ E2 := by
    intro ω hbad
    by_cases hsurv : ω ∈ E2
    · exact Or.inr hsurv
    · left
      simp only [E1, Set.mem_ofPred_eq]
      have hωid : (fun r : Fin T ↦
          if hr : r.1 < 0 then Fin.elim0 ⟨r.1, hr⟩ else ω ⟨r.1 - 0, by omega⟩) = ω := by
        funext r; simp
      rw [hωid, hG0_eq]
      refine ⟨fun hgood ↦ hbad ?_, fun u v huv _ _ hall ↦ hsurv ⟨u, v, huv, hall⟩⟩
      refine ⟨hgood.1, fun x ↦ ⟨?_, ?_⟩⟩
      · have hqnn := G.dotProduct_combLaplacian_mulVec_nonneg x
        exact (mul_le_mul_of_nonneg_right htel.1 hqnn).trans (hgood.2 x).1
      · have hqnn := G.dotProduct_combLaplacian_mulVec_nonneg x
        exact (hgood.2 x).2.trans (mul_le_mul_of_nonneg_right htel.2 hqnn)
  have hpoint : ∀ ω : Fin T → Sym2 (Fin n) → Fin 4,
      (if ω ∈ E0 then (pT ω).toReal else 0) ≤
        (if ω ∈ E1 then (pT ω).toReal else 0) + (if ω ∈ E2 then (pT ω).toReal else 0) := by
    intro ω
    have hnn : 0 ≤ (pT ω).toReal := ENNReal.toReal_nonneg
    by_cases h0 : ω ∈ E0
    · rcases hsub_union h0 with h1 | h2
      · simp only [h0, h1, ↓reduceIte]; split_ifs <;> linarith
      · simp only [h0, h2, ↓reduceIte]; split_ifs <;> linarith
    · simp only [h0, ↓reduceIte]; split_ifs <;> linarith
  calc (∑ ω : Fin T → Sym2 (Fin n) → Fin 4,
          @ite ℝ (ω ∈ E0) (Classical.propDecidable _) (pT ω).toReal 0)
      = ∑ ω, if ω ∈ E0 then (pT ω).toReal else 0 :=
        Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> rfl
    _ ≤ ∑ ω, ((if ω ∈ E1 then (pT ω).toReal else 0) + (if ω ∈ E2 then (pT ω).toReal else 0)) :=
        Finset.sum_le_sum fun ω _ ↦ hpoint ω
    _ = (∑ ω, if ω ∈ E1 then (pT ω).toReal else 0) + (∑ ω, if ω ∈ E2 then (pT ω).toReal else 0) :=
        Finset.sum_add_distrib
    _ ≤ (T : ℝ) * (2 * (n : ℝ) * Real.exp (-ε' ^ 2 * (t : ℝ) / (12 * (4 * (k : ℝ) - 2)))) +
          (D.unionGraph.edgeFinset.card : ℝ) * (1 / 4 : ℝ) ^ T := by
        refine add_le_add ?_ ?_
        · convert hprob1 using 1
          exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> rfl
        · convert hprob2 using 1
          exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> rfl
    _ = 2 * (T : ℝ) * (n : ℝ) * Real.exp (-ε' ^ 2 * (t : ℝ) / (12 * (4 * (k : ℝ) - 2))) +
          (D.unionGraph.edgeFinset.card : ℝ) * (1 / 4 : ℝ) ^ T := by ring

end GenericAlgSS

/-! ### 2. Blackboard Protocol and `thm_distributed_bb` (`O~(n + s)` bits) -/

section BlackboardAlgSS

/-- Blackboard protocol for `alg:ss` (`T` rounds of `t`-bundle resistance spanners + local coin
sampling) given public coin table `ω : Fin T → Sym2 (Fin n) → Fin 4`. -/
noncomputable def algSSBBLoop {n s : ℕ} (hs : 0 < s) (t k numScales T : ℕ)
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0) (W_max : ℝ)
    (ω : Fin T → Sym2 (Fin n) → Fin 4) :
    (rem : ℕ) → (ℓ : ℕ) → (ℓ + rem = T) → SimpleGraph (Fin n) → WeightedGraph (Fin n) →
    (Sym2 (Fin n) → Prop) →
    BlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (WeightedGraph (Fin n))
  | 0, _, _, _, pubW, _ => .output pubW
  | rem + 1, ℓ, hsum, seen, pubW, surv =>
      let res := roundResistance w W_max ℓ seen pubW
      let hlt : ℓ < T := by omega
      ((tBundleSpannerBB n s t k (numScales + 2 * T) res).comap
          (siteRoundGraph hs seen pubW surv)).bind fun J ↦
        let J_union := ⨆ i : Fin t, J i
        let upd := updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union (ω ⟨ℓ, hlt⟩)
        algSSBBLoop hs t k numScales T w hw_nn hw_symm hw_self W_max ω
          rem (ℓ + 1) (by omega) upd.1 upd.2 (fun e ↦ surv e ∧ ω ⟨ℓ, hlt⟩ e = 0)

private lemma depth_algSSBBLoop_le {n s : ℕ} (hs : 0 < s) (t k numScales T : ℕ) (hk : 1 ≤ k)
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0) (W_max : ℝ)
    (ω : Fin T → Sym2 (Fin n) → Fin 4) :
    ∀ (rem ℓ : ℕ) (hsum : ℓ + rem = T) (seen : SimpleGraph (Fin n))
      (pubW : WeightedGraph (Fin n)) (surv : Sym2 (Fin n) → Prop),
      (algSSBBLoop hs t k numScales T w hw_nn hw_symm hw_self W_max ω
        rem ℓ hsum seen pubW surv).depth ≤
        rem * (t * ((numScales + 2 * T) * s + (mooreEdgeCap n k + 1) * (1 + edgePairBits n)))
  | 0, _, _, _, _, _ => by simp [algSSBBLoop]
  | rem + 1, ℓ, hsum, seen, pubW, surv => by
      simp only [algSSBBLoop]
      let kNext : (Fin t → SimpleGraph (Fin n)) →
          BlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (WeightedGraph (Fin n)) := fun J ↦
        let J_union := ⨆ i : Fin t, J i
        let upd := updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union
          (ω ⟨ℓ, by omega⟩)
        algSSBBLoop hs t k numScales T w hw_nn hw_symm hw_self W_max ω
          rem (ℓ + 1) (by omega) upd.1 upd.2 (fun e ↦ surv e ∧ ω ⟨ℓ, by omega⟩ e = 0)
      have h1 := BlackboardProtocol.depth_bind_le
        ((tBundleSpannerBB n s t k (numScales + 2 * T)
          (roundResistance w W_max ℓ seen pubW)).comap (siteRoundGraph hs seen pubW surv))
        kNext (d := rem * (t * ((numScales + 2 * T) * s +
          (mooreEdgeCap n k + 1) * (1 + edgePairBits n))))
        (fun J ↦ depth_algSSBBLoop_le hs t k numScales T hk w hw_nn hw_symm hw_self W_max ω
          rem (ℓ + 1) (by omega) _ _ _)
      dsimp only [kNext] at h1
      have h0 : ((tBundleSpannerBB n s t k (numScales + 2 * T)
          (roundResistance w W_max ℓ seen pubW)).comap (siteRoundGraph hs seen pubW surv)).depth ≤
          t * ((numScales + 2 * T) * s + (mooreEdgeCap n k + 1) * (1 + edgePairBits n)) := by
        rw [BlackboardProtocol.depth_comap]
        exact (tBundleSpannerBB_correct (n := n) (s := s) (t := t) (k := k)
          (numScales := numScales + 2 * T) hk (roundResistance w W_max ℓ seen pubW)
          (roundResistance_symm hw_symm W_max ℓ seen pubW)).1
      have hmul : (rem + 1) * (t * ((numScales + 2 * T) * s +
          (mooreEdgeCap n k + 1) * (1 + edgePairBits n))) =
          t * ((numScales + 2 * T) * s + (mooreEdgeCap n k + 1) * (1 + edgePairBits n)) +
          rem * (t * ((numScales + 2 * T) * s +
            (mooreEdgeCap n k + 1) * (1 + edgePairBits n))) := by ring
      omega

private lemma run_algSSBBLoop_eq {n s : ℕ} (hs : 0 < s) (t k numScales T : ℕ)
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0) (W_max : ℝ)
    (ω : Fin T → Sym2 (Fin n) → Fin 4) (D : DistributedGraph s (Fin n)) :
    ∀ (rem ℓ : ℕ) (hsum : ℓ + rem = T) (seen : SimpleGraph (Fin n))
      (pubW : WeightedGraph (Fin n)) (surv : Sym2 (Fin n) → Prop),
      (algSSBBLoop hs t k numScales T w hw_nn hw_symm hw_self W_max ω
        rem ℓ hsum seen pubW surv).run D =
        algSSOutcome w hw_nn hw_symm hw_self
          (fun r sn pw sv ↦
            (tBundleSpannerBB n s t k (numScales + 2 * T) (roundResistance w W_max r sn pw)).run
              (fun j ↦ siteRoundGraph hs sn pw sv j (D j)))
          ω rem ℓ hsum seen pubW surv
  | 0, _, _, _, _, _ => rfl
  | rem + 1, ℓ, hsum, seen, pubW, surv => by
      simp only [algSSBBLoop, algSSOutcome, BlackboardProtocol.run_bind,
        BlackboardProtocol.run_comap]
      exact run_algSSBBLoop_eq hs t k numScales T w hw_nn hw_symm hw_self W_max ω D
        rem (ℓ + 1) (by omega) _ _ _

/-- **Theorem 3 (`thm:distributed`, Blackboard Model, `main.tex:373/582`)**:
for any `s ≥ 1`, `n`, `t ≥ 1`, `k ≥ 1`, `T ≥ 1`, weight bounds `W_max > 0` and `numScales`, and
accuracy `ε ∈ (0, 1]`, there exists a randomized blackboard protocol `P` (working under arbitrary
edge duplication) with worst-case communication cost
`P.cost ≤ T * (t * ((numScales + 2 * T) * s + (mooreEdgeCap n k + 1) * (1 + edgePairBits n)))`
(`O~(n + s)` at `k = Nat.clog 2 n + 1`, `T = O(c log n)`, `t = O((c + 2) * ε⁻² * T² * log² n)`)
such that for every distributed graph `D` with weights in `(W_max / 2^numScales, W_max]`:
1. Every output branch has at most `T * t * mooreEdgeCap n k` edges (`O~(n)`).
2. With probability at least
   `1 - (2 * T * n * exp (-(ε / (2 * T))² * t / (12 * (4 * k - 2))) + |E(G)| * (1 / 4)^T)`,
   `P` outputs a `(1 + ε)`-spectral sparsifier of `G`. -/
theorem thm_distributed_bb {n s t k numScales T : ℕ}
    (hs : 0 < s) (ht : 0 < t) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0)
    {W_max ε : ℝ} (hW_pos : 0 < W_max) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (WeightedGraph (Fin n)),
      P.cost ≤ T * (t * ((numScales + 2 * T) * s +
        (mooreEdgeCap n k + 1) * (1 + edgePairBits n))) ∧
      (∀ D : DistributedGraph s (Fin n), ∀ r : Fin P.numCoins,
        (∀ u v, D.unionGraph.Adj u v → W_max / (2 : ℝ) ^ numScales < w u v ∧ w u v ≤ W_max) →
        ∀ [Fintype ((P.proto r).run D).supportGraph.edgeSet],
          ((P.proto r).run D).supportGraph.edgeFinset.card ≤ T * t * mooreEdgeCap n k) ∧
      (∀ D : DistributedGraph s (Fin n),
        (∀ u v, D.unionGraph.Adj u v → W_max / (2 : ℝ) ^ numScales < w u v ∧ w u v ≤ W_max) →
        let G := DistributedWeightedGraph.toWeightedGraph ⟨D, w, hw_nn, hw_symm, hw_self⟩
        ∀ [Fintype D.unionGraph.edgeSet],
          1 - (2 * (T : ℝ) * (n : ℝ) *
                Real.exp (-(ε / (2 * (T : ℝ))) ^ 2 * (t : ℝ) / (12 * (4 * (k : ℝ) - 2))) +
              (D.unionGraph.edgeFinset.card : ℝ) * (1 / 4 : ℝ) ^ T) ≤
            P.probSatisfies D (fun H ↦ IsSpectralSparsifier G H ε)) := by
  classical
  let Ω := Fin T → Sym2 (Fin n) → Fin 4
  let pT : PMF Ω := Cslib.Probability.PMF.pi (fun _ : Fin T ↦
    Cslib.Probability.PMF.pi (fun _ : Sym2 (Fin n) ↦ quarterCoinPMF))
  let eΩ : Ω ≃ Fin (Fintype.card Ω) := Fintype.equivFin Ω
  let P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (WeightedGraph (Fin n)) :=
    { numCoins := Fintype.card Ω
      dist := pT.map eΩ
      proto := fun c ↦ algSSBBLoop hs t k numScales T w hw_nn hw_symm hw_self W_max (eΩ.symm c)
        T 0 (by omega) ⊥ WeightedGraph.zero (fun _ ↦ True) }
  have hdist_eq : ∀ ω : Ω, (P.dist (eΩ ω)).toReal = (pT ω).toReal := fun ω ↦ by
    change ((pT.map eΩ) (eΩ ω)).toReal = (pT ω).toReal
    rw [PMF.map_apply]
    have hsum : (∑' a : Ω, if eΩ ω = eΩ a then pT a else 0) = pT ω := by
      rw [tsum_eq_single ω]
      · simp
      · intro a ha
        have hne : eΩ ω ≠ eΩ a := fun h ↦ ha (eΩ.injective h.symm)
        simp [hne]
    convert congrArg ENNReal.toReal hsum using 2
    exact tsum_congr fun a ↦ by split_ifs <;> rfl
  have horacle : ∀ D : DistributedGraph s (Fin n),
      ValidBundleOracle (k := k) (numScales := numScales) (T := T) hs w W_max D
        (fun r sn pw sv ↦
          (tBundleSpannerBB n s t k (numScales + 2 * T) (roundResistance w W_max r sn pw)).run
            (fun j ↦ siteRoundGraph hs sn pw sv j (D j))) := fun D r sn pw sv hres ↦
    (tBundleSpannerBB_correct (n := n) (s := s) (t := t) (k := k)
      (numScales := numScales + 2 * T) hk (roundResistance w W_max r sn pw)
      (roundResistance_symm hw_symm W_max r sn pw)).2 _ hres
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [P.cost_le_iff]
    intro c
    exact depth_algSSBBLoop_le hs t k numScales T hk w hw_nn hw_symm hw_self W_max (eΩ.symm c)
      T 0 (by omega) ⊥ WeightedGraph.zero (fun _ ↦ True)
  · intro D c hrange _
    have hrun := run_algSSBBLoop_eq hs t k numScales T w hw_nn hw_symm hw_self W_max (eΩ.symm c) D
      T 0 (by omega) ⊥ WeightedGraph.zero (fun _ ↦ True)
    have hguar := algSSOutcome_guarantees hs ht hk hT w hw_nn hw_symm hw_self hW_pos hε0 hε1 D
      hrange _ (horacle D)
    have hcard_eq : ∀ {G₁ G₂ : WeightedGraph (Fin n)} (h : G₁ = G₂)
        [Fintype G₁.supportGraph.edgeSet],
        (∀ [Fintype G₂.supportGraph.edgeSet],
          G₂.supportGraph.edgeFinset.card ≤ T * t * mooreEdgeCap n k) →
        G₁.supportGraph.edgeFinset.card ≤ T * t * mooreEdgeCap n k := by
      rintro G₁ G₂ rfl _ h; exact h
    exact hcard_eq hrun (hguar.1 (eΩ.symm c))
  · intro D hrange G _
    have hguar := algSSOutcome_guarantees hs ht hk hT w hw_nn hw_symm hw_self hW_pos hε0 hε1 D
      hrange _ (horacle D)
    have hfail : 1 - P.probSatisfies D (fun H ↦ IsSpectralSparsifier G H ε) ≤
        2 * (T : ℝ) * (n : ℝ) *
          Real.exp (-(ε / (2 * (T : ℝ))) ^ 2 * (t : ℝ) / (12 * (4 * (k : ℝ) - 2))) +
        (D.unionGraph.edgeFinset.card : ℝ) * (1 / 4 : ℝ) ^ T := by
      rw [P.one_sub_probSatisfies_eq, ← Equiv.sum_comp eΩ]
      have hrew : (∑ ω : Ω, if ¬ IsSpectralSparsifier G ((P.proto (eΩ ω)).run D) ε then
          (P.dist (eΩ ω)).toReal else 0) =
          (pT.toOuterMeasure {ω : Ω | ¬ IsSpectralSparsifier G (algSSOutcome w hw_nn hw_symm hw_self
            (fun r sn pw sv ↦
              (tBundleSpannerBB n s t k (numScales + 2 * T) (roundResistance w W_max r sn pw)).run
                (fun j ↦ siteRoundGraph hs sn pw sv j (D j)))
            ω T 0 (by omega) ⊥ WeightedGraph.zero (fun _ ↦ True)) ε}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [hdist_eq ω]
        have hrun : (P.proto (eΩ ω)).run D = algSSOutcome w hw_nn hw_symm hw_self
            (fun r sn pw sv ↦
              (tBundleSpannerBB n s t k (numScales + 2 * T) (roundResistance w W_max r sn pw)).run
                (fun j ↦ siteRoundGraph hs sn pw sv j (D j)))
            ω T 0 (by omega) ⊥ WeightedGraph.zero (fun _ ↦ True) := by
          dsimp only [P]
          rw [Equiv.symm_apply_apply]
          exact run_algSSBBLoop_eq hs t k numScales T w hw_nn hw_symm hw_self W_max ω D
            T 0 (by omega) ⊥ WeightedGraph.zero (fun _ ↦ True)
        rw [hrun]
        split_ifs <;> simp_all
      have hcongr : (∑ i : Ω,
          @ite _ (¬ IsSpectralSparsifier G ((P.proto (eΩ i)).run D) ε)
            (Classical.propDecidable _) (P.dist (eΩ i)).toReal 0) =
          ∑ ω : Ω, if ¬ IsSpectralSparsifier G ((P.proto (eΩ ω)).run D) ε then
            (P.dist (eΩ ω)).toReal else 0 :=
        Finset.sum_congr rfl fun ω _ ↦ by
          by_cases h : IsSpectralSparsifier G ((P.proto (eΩ ω)).run D) ε <;> simp [h]
      rw [hcongr, hrew]
      exact hguar.2
    linarith

end BlackboardAlgSS

end Papers.arxiv_2302_09652
