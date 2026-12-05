module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey,
   "Connectivity of random graphs after centrality-based vertex removal", arXiv:2303.16596,
   https://arxiv.org/abs/2303.16596, DOI: https://doi.org/10.1017/jpr.2023.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16596.ExplodedRegularity

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Giant Component Asymptotics after Degree-Based Vertex Removal

Asymptotic phase transition and limiting giant component vertex and edge proportions after
degree-based vertex removal in the configuration model from Remco van der Hofstad and Manish
Pandey, *Connectivity of random graphs after centrality-based vertex removal*
(`arXiv:2303.16596v1`), proved on canonical `GiantComponent` carriers using
`janson_luczak_giant_component` under standard Lean axioms.

## Main declarations

- `maxComponentEdges_eq_of_second_lt`, `two_mul_maxComponentEdges_le_cutoff`: exact edge
  identification for `removedGraph` when the exploded giant exceeds the second component, and
  degree-cutoff edge upper bound.
- `TendstoUnifDegRemoval`, `tendstoUnif_redInLargestConfig`: uniform convergence over
  `IsDegRemovalSet (d n) (rn n) S` and red-leaf concentration in the exploded giant.
- `giant_vertices_after_removal_supercritical`, `giant_vertices_after_removal_subcritical`,
  `giant_vertices_exists_iff_one_lt_nuENNReal`, `no_giant_vertices_iff_nuENNReal_le_one`:
  supercritical limiting giant vertex proportion `giantVertexProp p r` and subcritical vanishing
  dichotomy.
- `giant_edges_exploded_after_removal_supercritical`,
  `giant_edges_exploded_after_removal_subcritical`,
  `giant_edges_after_removal_supercritical`, `giant_edges_after_removal_subcritical`,
  `giant_edges_exists_iff_one_lt_nuENNReal`, `no_giant_edges_iff_nuENNReal_le_one`,
  `degRemovalProb_giant_vertices_supercritical`, `degRemovalProb_giant_vertices_subcritical`,
  `degRemovalProb_giant_edges_supercritical`, `degRemovalProb_giant_edges_subcritical`:
  limiting giant edge proportion `giantEdgeProp p r` (eq. `\label{rho1}`) and uniform
  `degRemovalProb` corollaries.

## Source correspondence

- `new.tex` (`arXiv:2303.16596v1`):
  `\label{giant component condition and the proportion of giant}`, `\label{condition for giant}`,
  `\label{rho}`, `\label{rho1}`, `\label{equation comparison}`, `\label{edges limit}`,
  and Section 3.1 (lines 258–282, 742–780).
-/

public section

namespace Papers.arxiv_2303_16596

open Filter Topology Finset ProbabilityTheory.ConfigurationModel
open scoped BigOperators ENNReal NNReal Graph Sym2

universe u

/-! ### 1. Finite-Graph Edge Correspondence and Cutoff Bound for `removedGraph` -/

section RemovedEdgeHelpers

private lemma maxComponentEdges_cases {V : Type*} [Finite V] {d : V → ℕ}
    (C : Configuration d) (S : Finset V) :
    (V(removedGraph C S) = ∅ ∧ maxComponentEdges C S = 0) ∨
      (∃ M : (removedGraph C S).ConnectedComponent,
        V(M.1).ncard = maxComponentVertices C S ∧ maxComponentEdges C S = E(M.1).ncard) := by
  classical
  rw [maxComponentEdges_def]
  by_cases h : ∃ K : (removedGraph C S).ConnectedComponent,
      V(K.1).ncard = maxComponentVertices C S
  · have hopt : maxComponentOpt C S = some h.choose := by
      rw [maxComponentOpt_def]
      split_ifs; rfl
    rw [hopt]; exact .inr ⟨h.choose, h.choose_spec, rfl⟩
  · have hem : V(removedGraph C S) = ∅ := by
      by_contra hne
      obtain ⟨K, hK⟩ := Graph.exists_connectedComponent_ncard_eq_maxComponentCard
        (Set.nonempty_iff_ne_empty.mpr hne)
      exact h ⟨K, by rw [maxComponentVertices_def]; exact hK⟩
    have hnone : maxComponentOpt C S = none := by
      rw [maxComponentOpt_def]
      split_ifs; rfl
    rw [hnone]; exact .inl ⟨hem, rfl⟩

/-- When the exploded giant component remains strictly larger than the exploded second component
even after deleting its red vertices, `maxComponentEdges C S` equals the exploded largest
component edge count minus `redInLargestConfig S (explodeConfigEquiv d S C)`. -/
theorem maxComponentEdges_eq_of_second_lt {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    (C : Configuration d) (S : Finset V)
    (hlt : (explodeConfigEquiv d S C).secondComponentVertices <
      (explodeConfigEquiv d S C).largestComponentVertices -
        redInLargestConfig S (explodeConfigEquiv d S C)) :
    maxComponentEdges C S =
        (explodeConfigEquiv d S C).largestComponentEdges -
          redInLargestConfig S (explodeConfigEquiv d S C) ∧
      redInLargestConfig S (explodeConfigEquiv d S C) ≤
        (explodeConfigEquiv d S C).largestComponentEdges := by
  classical
  let C' := explodeConfigEquiv d S C
  have hlt' : C'.secondComponentVertices <
      C'.largestComponentVertices - redInLargestConfig S C' := hlt
  have hred_le_v : redInLargestConfig S C' ≤ C'.largestComponentVertices :=
    redInLargestConfig_le_largest S C'
  have hlt2 : C'.secondComponentVertices < C'.largestComponentVertices := by omega
  have : Nonempty (ExplodedVert d S) := nonempty_of_second_lt hlt2
  obtain ⟨K₀, hK₀opt, hK₀card⟩ := C'.exists_largestComponentOpt
  have hred_eq : redInLargestConfig S C' = redInComp C S K₀ := by
    rw [redInLargestConfig_def, hK₀opt]; dsimp only; rw [redInComp_eq_redInCompConfig]
  have hsurv_pos : 0 < #(survivingInComp C S K₀) := by
    rw [card_survivingInComp, hK₀card, ← hred_eq]; omega
  obtain ⟨M₀, _, _, _⟩ := survivingInComp_eq_component (Finset.card_pos.mp hsurv_pos)
  obtain ⟨v₀, hv₀⟩ := M₀.property.nonempty
  have hVne : V(removedGraph C S) ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp ⟨v₀, M₀.property.le.vertexSet_mono hv₀⟩
  rcases maxComponentEdges_cases C S with ⟨hem, _⟩ | ⟨M, hMv, hMe⟩
  · exact absurd hem hVne
  · obtain ⟨K, _, _, hVK, hEK, _, hredK⟩ := removedGraph_component_eq_surviving C S M
    have hKK₀ : K = K₀ := by
      by_contra hne
      have hsec := C'.card_componentVertFinset_le_second (Ne.symm hne) hK₀card
      have hm := (maxComponentVertices_eq_of_second_lt C S hlt).1
      dsimp only [C'] at hsec hVK hred_eq
      omega
    subst hKK₀
    have hE₀ : C'.largestComponentEdges = componentEdgeCount C' K :=
      Configuration.largestComponentEdges_of_some C' hK₀opt
    rw [hMe, hEK, hE₀, hred_eq]
    exact ⟨rfl, hred_eq ▸ hredK⟩

/-- Degree-cutoff upper bound for the selected largest component of `removedGraph C S`:
`2 * maxComponentEdges C S ≤ M * maxComponentVertices C S + ∑ v, if M ≤ d v then d v else 0`. -/
theorem two_mul_maxComponentEdges_le_cutoff {V : Type*} [Fintype V] {d : V → ℕ}
    (C : Configuration d) (S : Finset V) (M : ℕ) :
    2 * maxComponentEdges C S ≤
      M * maxComponentVertices C S + ∑ v : V, if M ≤ d v then d v else 0 := by
  classical
  rcases maxComponentEdges_cases C S with ⟨_, hed⟩ | ⟨M₀, hMv, hMe⟩
  · rw [hed, mul_zero]; exact Nat.zero_le _
  · let C' := explodeConfigEquiv d S C
    obtain ⟨K, hne, _, hVK, hEK, _, _⟩ := removedGraph_component_eq_surviving C S M₀
    have h2e := (componentEdgeCount_survivingInComp C S K hne).1
    have hsurv_card : #(survivingInComp C S K) = maxComponentVertices C S := by
      rw [card_survivingInComp, ← hVK, hMv]
    have hsum_eq : ∑ x ∈ (componentVertFinset C' K).filter (fun x ↦ ¬ isRedVert d S x),
        explodedDeg d S x = ∑ v ∈ survivingInComp C S K, d v :=
      Finset.sum_bij
        (fun x hx ↦ match x with
          | .inl v => v.1
          | .inr u => absurd (by simp : isRedVert d S (.inr u)) (Finset.mem_filter.mp hx).2)
        (fun x hx ↦ match x with
          | .inl v => (mem_survivingInComp C S K v.1).mpr
              ⟨v.2, (mem_componentVertFinset C' K _).mp (Finset.mem_filter.mp hx).1⟩
          | .inr u => absurd (by simp : isRedVert d S (.inr u)) (Finset.mem_filter.mp hx).2)
        (fun x₁ hx₁ x₂ hx₂ h ↦ match x₁, x₂ with
          | .inl _, .inl _ => congrArg Sum.inl (Subtype.ext h)
          | .inr u₁, _ => absurd (by simp : isRedVert d S (.inr u₁)) (Finset.mem_filter.mp hx₁).2
          | _, .inr u₂ => absurd (by simp : isRedVert d S (.inr u₂)) (Finset.mem_filter.mp hx₂).2)
        (fun v hv ↦ let ⟨hv_ns, hv_supp⟩ := (mem_survivingInComp C S K v).mp hv
          ⟨.inl ⟨v, hv_ns⟩, Finset.mem_filter.mpr
            ⟨(mem_componentVertFinset C' K _).mpr hv_supp, by simp⟩, rfl⟩)
        (fun x hx ↦ match x with
          | .inl _ => rfl
          | .inr u => absurd (by simp : isRedVert d S (.inr u)) (Finset.mem_filter.mp hx).2)
    have hle1 : 2 * maxComponentEdges C S ≤ ∑ v ∈ survivingInComp C S K, d v := by
      rw [hMe, hEK, ← hsum_eq]; dsimp only [C'] at *; omega
    have hle2 : ∑ v ∈ survivingInComp C S K, d v ≤
        ∑ v ∈ survivingInComp C S K, (M + if M ≤ d v then d v else 0) :=
      Finset.sum_le_sum fun v _ ↦ by by_cases hv : M ≤ d v <;> simp [hv]; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hsurv_card, mul_comm _ M] at hle2
    exact (hle1.trans hle2).trans
      (Nat.add_le_add_left (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _) _)

end RemovedEdgeHelpers

/-! ### 2. Main Phase-Transition Asymptotics -/

section MainTheorems

/-- Uniform convergence in configuration-model probability over all degree removal sets
`S` satisfying `IsDegRemovalSet (d n) (rn n) S`. -/
def TendstoUnifDegRemoval {V : ℕ → Type u} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (d : ∀ n, V n → ℕ) (rn : ℕ → ℕ → ℝ) (X : ∀ n, Configuration (d n) → Finset (V n) → ℝ)
    (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ S : Finset (V n),
    IsDegRemovalSet (d n) (rn n) S → configProb (d n) (fun C ↦ ε ≤ |X n C S - c|) ≤ δ

@[simp] theorem tendstoUnifDegRemoval_iff {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] (d : ∀ n, V n → ℕ) (rn : ℕ → ℕ → ℝ)
    (X : ∀ n, Configuration (d n) → Finset (V n) → ℝ) (c : ℝ) :
    TendstoUnifDegRemoval d rn X c ↔
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ S : Finset (V n),
        IsDegRemovalSet (d n) (rn n) S → configProb (d n) (fun C ↦ ε ≤ |X n C S - c|) ≤ δ :=
  Iff.rfl

theorem TendstoUnifDegRemoval.tendsto_degRemovalProb {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {rn : ℕ → ℕ → ℝ}
    {X : ∀ n, Configuration (d n) → Finset (V n) → ℝ} {c : ℝ}
    (h : TendstoUnifDegRemoval d rn X c) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ degRemovalProb (d n) (rn n) (fun C S ↦ ε ≤ |X n C S - c|)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h ε hε (δ / 2) (half_pos hδ))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (degRemovalProb_nonneg _ _ _)]
  exact (degRemovalProb_le_of_forall (by positivity) fun S hS ↦
    (configProb_congr_iff fun _ ↦ Iff.rfl).le.trans (hN n hn S hS)).trans_lt (half_lt_self hδ)

theorem TendstoUnifDegRemoval.tendstoInConfigProb {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {rn : ℕ → ℕ → ℝ}
    {X : ∀ n, Configuration (d n) → Finset (V n) → ℝ} {c : ℝ}
    (h : TendstoUnifDegRemoval d rn X c) (S : ∀ n, Finset (V n))
    (hS : ∀ᶠ n in atTop, IsDegRemovalSet (d n) (rn n) (S n)) :
    TendstoInConfigProb d (fun n C ↦ X n C (S n)) c := by
  rw [tendstoInConfigProb_iff]; intro ε hε; rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hS.and (h ε hε (δ / 2) (half_pos hδ)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (configProb_nonneg _ _)]
  exact ((hN n hn).2 (S n) (hN n hn).1).trans_lt (half_lt_self hδ)

private lemma TendstoUnifDegRemoval.congr {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {rn : ℕ → ℕ → ℝ}
    {X Y : ∀ n, Configuration (d n) → Finset (V n) → ℝ} {c₁ c₂ : ℝ}
    (h : TendstoUnifDegRemoval d rn X c₁) (heq : ∀ n C S, X n C S = Y n C S)
    (hc : c₁ = c₂) : TendstoUnifDegRemoval d rn Y c₂ := by
  subst hc; rw [tendstoUnifDegRemoval_iff] at h ⊢; intro ε hε δ hδ
  filter_upwards [h ε hε δ hδ] with n hn S hS
  exact (configProb_congr_iff fun C ↦ by rw [heq n C S]).le.trans (hn S hS)

private lemma tendstoUnif_add {V : ℕ → Type u} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {d : ∀ n, V n → ℕ} {rn : ℕ → ℕ → ℝ} {X₁ X₂ : ∀ n, Configuration (d n) → Finset (V n) → ℝ}
    {c₁ c₂ : ℝ} (h₁ : TendstoUnifDegRemoval d rn X₁ c₁) (h₂ : TendstoUnifDegRemoval d rn X₂ c₂) :
    TendstoUnifDegRemoval d rn (fun n C S ↦ X₁ n C S + X₂ n C S) (c₁ + c₂) := by
  rw [tendstoUnifDegRemoval_iff]; intro ε hε δ hδ; classical
  filter_upwards [h₁ (ε / 2) (by positivity) (δ / 2) (by positivity),
    h₂ (ε / 2) (by positivity) (δ / 2) (by positivity)] with n hn₁ hn₂ S hS
  have hm := configProb_mono (d := d n) (P := fun C ↦ ε ≤ |X₁ n C S + X₂ n C S - (c₁ + c₂)|)
    (Q := fun C ↦ ε / 2 ≤ |X₁ n C S - c₁| ∨ ε / 2 ≤ |X₂ n C S - c₂|) fun C hC ↦ by
      by_contra! hnot
      rw [show X₁ n C S + X₂ n C S - (c₁ + c₂) = (X₁ n C S - c₁) + (X₂ n C S - c₂) by ring] at hC
      linarith [abs_add_le (X₁ n C S - c₁) (X₂ n C S - c₂), hnot.1, hnot.2]
  exact (hm.trans (configProb_union_le (d n) _ _)).trans (by linarith [hn₁ S hS, hn₂ S hS])

private lemma tendstoUnif_sub {V : ℕ → Type u} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {d : ∀ n, V n → ℕ} {rn : ℕ → ℕ → ℝ} {X₁ X₂ : ∀ n, Configuration (d n) → Finset (V n) → ℝ}
    {c₁ c₂ : ℝ} (h₁ : TendstoUnifDegRemoval d rn X₁ c₁) (h₂ : TendstoUnifDegRemoval d rn X₂ c₂) :
    TendstoUnifDegRemoval d rn (fun n C S ↦ X₁ n C S - X₂ n C S) (c₁ - c₂) := by
  have hneg : TendstoUnifDegRemoval d rn (fun n C S ↦ -X₂ n C S) (-c₂) := fun ε hε δ hδ ↦
    (h₂ ε hε δ hδ).mono fun n hn S hS ↦ (configProb_congr_iff fun C ↦ by
      rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, abs_sub_comm]).le.trans (hn S hS)
  exact (tendstoUnif_add h₁ hneg).congr (fun _ _ _ ↦ sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

private lemma tendstoUnif_sandwich {V : ℕ → Type u} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {d : ∀ n, V n → ℕ} {rn : ℕ → ℕ → ℝ} {Xlo Y Xhi : ∀ n, Configuration (d n) → Finset (V n) → ℝ}
    {c : ℝ} (hlo : TendstoUnifDegRemoval d rn Xlo c) (hhi : TendstoUnifDegRemoval d rn Xhi c)
    (hle : ∀ n C S, Xlo n C S ≤ Y n C S ∧ Y n C S ≤ Xhi n C S) :
    TendstoUnifDegRemoval d rn Y c := by
  rw [tendstoUnifDegRemoval_iff]; intro ε hε δ hδ; classical
  filter_upwards [hlo ε hε (δ / 2) (by positivity),
    hhi ε hε (δ / 2) (by positivity)] with n h1 h2 S hS
  have hm := configProb_mono (d := d n) (P := fun C ↦ ε ≤ |Y n C S - c|)
    (Q := fun C ↦ ε ≤ |Xlo n C S - c| ∨ ε ≤ |Xhi n C S - c|) fun C hC ↦ by
      by_contra! hnot; obtain ⟨h3, h4⟩ := hle n C S
      simp only [abs_lt] at hnot; rw [le_abs'] at hC; rcases hC with hC | hC <;> linarith
  exact (hm.trans (configProb_union_le (d n) _ _)).trans (by linarith [h1 S hS, h2 S hS])

private lemma tendstoUnif_exploded_of_reindex {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {rn : ℕ → ℕ → ℝ}
    (S₀ : ∀ n, Finset (V n)) (hS₀ : ∀ n, IsDegRemovalSet (d n) (rn n) (S₀ n))
    (F : ∀ {W : Type u} [Fintype W] {d' : W → ℕ}, Configuration d' → ℝ)
    (hF_inv : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] {d₁ : W₁ → ℕ} {d₂ : W₂ → ℕ}
      (e : W₁ ≃ W₂) (hd : ∀ x, d₁ x = d₂ (e x)) (C' : Configuration d₁),
      F (Configuration.reindexVerts e hd C') = F C')
    {c : ℝ} (hF : TendstoInConfigProb (fun n ↦ explodedDeg (d n) (S₀ n))
      (fun n C' ↦ F C' / (Fintype.card (V n) : ℝ)) c) :
    TendstoUnifDegRemoval d rn
      (fun n C S ↦ F (explodeConfigEquiv (d n) S C) / (Fintype.card (V n) : ℝ)) c := by
  rw [tendstoUnifDegRemoval_iff]; intro ε hε δ hδ
  filter_upwards [((tendstoInConfigProb_iff _ _ _).mp hF ε hε).eventually
    (Metric.ball_mem_nhds 0 hδ)] with n hn S hS
  rw [configProb_explodeConfigEquiv (d n) S (fun C' ↦ ε ≤ |F C' / (Fintype.card (V n) : ℝ) - c|),
    configProb_explode_eq_of_reindex hS (hS₀ n)
      (fun C' ↦ ε ≤ |F C' / (Fintype.card (V n) : ℝ) - c|)
      (fun C' ↦ ε ≤ |F C' / (Fintype.card (V n) : ℝ) - c|)
      fun e hd C' ↦ by rw [hF_inv e hd C']]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (configProb_nonneg _ _)] at hn; exact hn.le

private lemma tendstoUnif_exploded_of_reindex_lt {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {rn : ℕ → ℕ → ℝ}
    (S₀ : ∀ n, Finset (V n)) (hS₀ : ∀ n, IsDegRemovalSet (d n) (rn n) (S₀ n))
    (htie : Tendsto (fun n ↦ configProb (explodedDeg (d n) (S₀ n))
      (fun C' ↦ C'.largestComponentVertices ≤ C'.secondComponentVertices)) atTop (𝓝 0))
    (F : ∀ {W : Type u} [Fintype W] {d' : W → ℕ}, Configuration d' → ℝ)
    (hF_inv : ∀ {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] {d₁ : W₁ → ℕ} {d₂ : W₂ → ℕ}
      (e : W₁ ≃ W₂) (hd : ∀ x, d₁ x = d₂ (e x)) (C' : Configuration d₁),
      C'.secondComponentVertices < C'.largestComponentVertices →
      F (Configuration.reindexVerts e hd C') = F C')
    {c : ℝ} (hF : TendstoInConfigProb (fun n ↦ explodedDeg (d n) (S₀ n))
      (fun n C' ↦ F C' / (Fintype.card (V n) : ℝ)) c) :
    TendstoUnifDegRemoval d rn
      (fun n C S ↦ F (explodeConfigEquiv (d n) S C) / (Fintype.card (V n) : ℝ)) c := by
  rw [tendstoUnifDegRemoval_iff]; intro ε hε δ hδ
  have hsum := htie.add ((tendstoInConfigProb_iff _ _ _).mp hF ε hε); rw [add_zero] at hsum
  filter_upwards [hsum.eventually (gt_mem_nhds hδ)] with n htot S hS
  rw [configProb_explodeConfigEquiv (d n) S (fun C' ↦ ε ≤ |F C' / (Fintype.card (V n) : ℝ) - c|)]
  have hsplit := configProb_mono (d := explodedDeg (d n) S)
    (P := fun C' ↦ ε ≤ |F C' / (Fintype.card (V n) : ℝ) - c|)
    (Q := fun C' ↦ C'.largestComponentVertices ≤ C'.secondComponentVertices ∨
      ε ≤ |F C' / (Fintype.card (V n) : ℝ) - c|) fun _ h ↦ .inr h
  have heq := configProb_explode_eq_of_reindex hS (hS₀ n)
    (fun C' ↦ C'.largestComponentVertices ≤ C'.secondComponentVertices ∨
      ε ≤ |F C' / (Fintype.card (V n) : ℝ) - c|)
    (fun C' ↦ C'.largestComponentVertices ≤ C'.secondComponentVertices ∨
      ε ≤ |F C' / (Fintype.card (V n) : ℝ) - c|) fun e hd C' ↦ by
      rw [Configuration.largestComponentVertices_reindexVerts,
        Configuration.secondComponentVertices_reindexVerts]
      by_cases hle : C'.largestComponentVertices ≤ C'.secondComponentVertices
      · simp [hle]
      · simp [hle, hF_inv e hd C' (not_le.mp hle)]
  exact ((hsplit.trans heq.le).trans (configProb_union_le _ _ _)).trans htot.le

theorem tendstoUnif_redInLargestConfig {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r) :
    TendstoUnifDegRemoval d rn
      (fun n C S ↦ (redInLargestConfig S (explodeConfigEquiv (d n) S C) : ℝ) /
        (Fintype.card (V n) : ℝ))
      (expectedDegRemoval p r * (1 - etaParam p r)) := by
  classical
  let S₀ := canonRemovalSet d hrn; have hS₀ := canonRemovalSet_spec d hrn
  let q := explodedPMF p r hc.p_zero hc.summable_mean hr.isRemovalSeq
  let lim := expectedDegRemoval p r * (1 - etaParam p r)
  obtain ⟨hreg, hq1⟩ := canon_exploded_regular hc hcard heven hr hrn
  have hsup := (one_lt_nuENNReal_iff_isSupercriticalPMF_explodedPMF
    hc.p_zero hc.summable_mean hr.isRemovalSeq).mp hnu
  have hdeg1 := tendstoInConfigProb_scale_V hc hcard hrn
    (((janson_luczak_giant_component hreg hq1).1 hsup).1 1)
  have hq1_pos : 0 < (q 1).toReal := ENNReal.toReal_pos hq1.ne' (q.apply_ne_top 1)
  have hbp := betaParam_pos hc.p_zero hc.summable_mean hr.isRemovalSeq
  have hbeta := tendsto_card_explodedVert_div hc hcard hrn S₀ (Eventually.of_forall hS₀)
  have hdc1_t : Tendsto (fun n ↦ (degreeCount (explodedDeg (d n) (S₀ n)) 1 : ℝ) /
      (Fintype.card (V n) : ℝ)) atTop (𝓝 (betaParam p r * (q 1).toReal)) :=
    (hbeta.mul (hreg.tendsto_prop 1)).congr' <| by
      filter_upwards [hc.eventually_card_pos] with n hpos
      have hV' : (0 : ℝ) < Fintype.card (ExplodedVert (d n) (S₀ n)) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le hpos (card_explodedVert_isDegRemovalSet (hS₀ n)).2)
      dsimp only [S₀, Pi.mul_apply] at hV' ⊢
      field_simp [hV'.ne']
  have hratio_t : Tendsto (fun n ↦ (redCount (d n) (S₀ n) : ℝ) /
      (degreeCount (explodedDeg (d n) (S₀ n)) 1 : ℝ)) atTop
      (𝓝 (expectedDegRemoval p r / (betaParam p r * (q 1).toReal))) :=
    ((tendsto_redCount_div hc hcard hrn S₀ (Eventually.of_forall hS₀)).div hdc1_t
      (mul_pos hbp hq1_pos).ne').congr' <| by
      filter_upwards [hc.eventually_card_pos] with n hpos
      rw [Pi.div_apply]
      exact div_div_div_cancel_right₀ ((Nat.cast_pos (α := ℝ)).mpr hpos).ne' _ _
  have happrox := tendstoInConfigProb_mul_det hdeg1 hratio_t
  rw [show expectedDegRemoval p r / (betaParam p r * (q 1).toReal) *
      (betaParam p r * ((q 1).toReal * (1 - halfEdgeExtinction q ^ 1))) = lim by
    dsimp [lim]; rw [pow_one, ← hr.etaParam_eq_halfEdgeExtinction_explodedPMF hc.p_zero
      hc.summable_mean]; field_simp [hbp.ne', hq1_pos.ne']] at happrox
  have htie := configProb_tie_tendsto hc hcard heven hr hrn hnu
  rw [tendstoUnifDegRemoval_iff]; intro ε hε δ hδ
  have hcheb_lim : Tendsto (fun n ↦ (degreeSequenceSum (d n) : ℝ) /
      (4 * (ε / 2 * (Fintype.card (V n) : ℝ)) ^ 2)) atTop (𝓝 0) := by
    have hmean : Tendsto (fun n ↦ (degreeSequenceSum (d n) : ℝ) / (Fintype.card (V n) : ℝ))
        atTop (𝓝 (pmfMean p)) :=
      hc.tendsto_mean.congr' (Eventually.of_forall fun n ↦ tsum_mul_empiricalDegreeProp (d n))
    have hinv := tendsto_const_nhds (x := (1 : ℝ)).div_atTop
      ((tendsto_natCast_atTop_atTop.comp hcard).const_mul_atTop (by positivity : 0 < ε ^ 2))
    simpa [mul_zero] using (hmean.mul hinv).congr' <| by
      filter_upwards [hc.eventually_card_pos] with n hpos
      dsimp only [Function.comp_apply]; field_simp [(Nat.cast_pos.mpr hpos).ne', hε.ne']; ring
  have hsum := (hcheb_lim.add (htie.const_mul 2)).add
    ((tendstoInConfigProb_iff _ _ _).mp happrox (ε / 2) (half_pos hε))
  simp only [mul_zero, add_zero] at hsum
  filter_upwards [hsum.eventually (gt_mem_nhds hδ), hc.eventually_card_pos] with n htot hpos S hS
  have hV : (0 : ℝ) < Fintype.card (V n) := Nat.cast_pos.mpr hpos
  let f (S' : Finset (V n)) (C' : Configuration (explodedDeg (d n) S')) : ℝ :=
    (redCount (d n) S' : ℝ) / (degreeCount (explodedDeg (d n) S') 1 : ℝ) *
      ((C'.largestComponentDegVertices 1 : ℝ) / (Fintype.card (V n) : ℝ))
  rw [configProb_explodeConfigEquiv (d n) S
    (fun C' ↦ ε ≤ |(redInLargestConfig S C' : ℝ) / (Fintype.card (V n) : ℝ) - lim|)]
  have htri : configProb (explodedDeg (d n) S)
      (fun C' ↦ ε ≤ |(redInLargestConfig S C' : ℝ) / (Fintype.card (V n) : ℝ) - lim|) ≤
      configProb (explodedDeg (d n) S) (fun C' ↦ ε / 2 * (Fintype.card (V n) : ℝ) ≤
        |(redInLargestConfig S C' : ℝ) - (redCount (d n) S : ℝ) *
          (C'.largestComponentDegVertices 1 : ℝ) / (degreeCount (explodedDeg (d n) S) 1 : ℝ)|) +
      configProb (explodedDeg (d n) S) (fun C' ↦ ε / 2 ≤ |f S C' - lim|) := by
    refine (configProb_mono fun C' hC' ↦ ?_).trans (configProb_union_le _ _ _)
    by_contra! hnot; rcases hnot with ⟨h1, h2⟩
    have h1' : |(redInLargestConfig S C' : ℝ) / (Fintype.card (V n) : ℝ) - f S C'| < ε / 2 := by
      rw [show (redInLargestConfig S C' : ℝ) / (Fintype.card (V n) : ℝ) - f S C' =
          ((redInLargestConfig S C' : ℝ) - (redCount (d n) S : ℝ) *
            (C'.largestComponentDegVertices 1 : ℝ) / (degreeCount (explodedDeg (d n) S) 1 : ℝ)) /
            (Fintype.card (V n) : ℝ) by dsimp [f]; ring, abs_div, abs_of_pos hV, div_lt_iff₀ hV]
      exact h1
    linarith [abs_sub_le ((redInLargestConfig S C' : ℝ) / Fintype.card (V n)) (f S C') lim]
  have hdc_le_sum : degreeCount (explodedDeg (d n) S) 1 ≤ degreeSequenceSum (d n) := by
    rw [← degreeSequenceSum_explodedDeg (d n) S, ← sum_mul_degreeCount]
    by_cases h1 : 1 ∈ Finset.univ.image (explodedDeg (d n) S)
    · simpa using Finset.single_le_sum (f := fun j ↦ j * degreeCount (explodedDeg (d n) S) j)
        (fun _ _ ↦ Nat.zero_le _) h1
    · rw [degreeCount_eq_zero_of_notMem _ h1]; exact Nat.zero_le _
  have hcheb1 : (degreeCount (explodedDeg (d n) S) 1 : ℝ) /
      (4 * (ε / 2 * (Fintype.card (V n) : ℝ)) ^ 2) ≤
      (degreeSequenceSum (d n) : ℝ) / (4 * (ε / 2 * (Fintype.card (V n) : ℝ)) ^ 2) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hdc_le_sum) (by positivity)
  have htie_eq := configProb_explode_eq_of_reindex hS (hS₀ n)
    (fun C' ↦ C'.largestComponentVertices ≤ C'.secondComponentVertices)
    (fun C' ↦ C'.largestComponentVertices ≤ C'.secondComponentVertices) fun e hd C' ↦ by
      rw [Configuration.largestComponentVertices_reindexVerts,
        Configuration.secondComponentVertices_reindexVerts]
  have hred_eq : redCount (d n) S = redCount (d n) (S₀ n) := by
    rw [redCount_isDegRemovalSet hS, redCount_isDegRemovalSet (hS₀ n)]
  have hdc_eq : degreeCount (explodedDeg (d n) S) 1 = degreeCount (explodedDeg (d n) (S₀ n)) 1 := by
    rw [degreeCount_explodedDeg_one, degreeCount_explodedDeg_one, hred_eq,
      card_filter_isDegRemovalSet hS le_rfl, card_filter_isDegRemovalSet (hS₀ n) le_rfl]
  have hdeg_le : configProb (explodedDeg (d n) S) (fun C' ↦ ε / 2 ≤ |f S C' - lim|) ≤
      configProb (explodedDeg (d n) (S₀ n))
        (fun C' ↦ C'.largestComponentVertices ≤ C'.secondComponentVertices) +
      configProb (explodedDeg (d n) (S₀ n)) (fun C' ↦ ε / 2 ≤ |f (S₀ n) C' - lim|) := by
    have hsplit := configProb_mono (d := explodedDeg (d n) S)
      (P := fun C' ↦ ε / 2 ≤ |f S C' - lim|)
      (Q := fun C' ↦ C'.largestComponentVertices ≤ C'.secondComponentVertices ∨
        ε / 2 ≤ |f S C' - lim|) fun _ h ↦ .inr h
    have heq := configProb_explode_eq_of_reindex hS (hS₀ n)
      (fun C' ↦ C'.largestComponentVertices ≤ C'.secondComponentVertices ∨
        ε / 2 ≤ |f S C' - lim|)
      (fun C' ↦ C'.largestComponentVertices ≤ C'.secondComponentVertices ∨
        ε / 2 ≤ |f (S₀ n) C' - lim|) fun e hd C' ↦ by
        rw [Configuration.largestComponentVertices_reindexVerts,
          Configuration.secondComponentVertices_reindexVerts]
        by_cases hle : C'.largestComponentVertices ≤ C'.secondComponentVertices
        · simp [hle]
        · have hf_eq : f (S₀ n) (Configuration.reindexVerts e hd C') = f S C' := by
            dsimp [f]
            rw [largestComponentDegVertices_reindexVerts_of_lt e hd C' (not_le.mp hle) 1,
              hred_eq, hdc_eq]
          simp [hle, hf_eq]
    exact (hsplit.trans heq.le).trans (configProb_union_le _ _ _)
  linarith [htri, configProb_redInLargest_diff_le (d n) S (mul_pos (half_pos hε) hV)]

private lemma tendstoUnif_largestSub_red {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r) :
    TendstoUnifDegRemoval d rn
      (fun n C S ↦ (((explodeConfigEquiv (d n) S C).largestComponentVertices : ℝ) -
        (redInLargestConfig S (explodeConfigEquiv (d n) S C) : ℝ)) / (Fintype.card (V n) : ℝ))
      (giantVertexProp p r) := by
  classical
  let S₀ := canonRemovalSet d hrn; have hS₀ := canonRemovalSet_spec d hrn
  let q := explodedPMF p r hc.p_zero hc.summable_mean hr.isRemovalSeq
  obtain ⟨hreg, hq1⟩ := canon_exploded_regular hc hcard heven hr hrn
  have hsup := (one_lt_nuENNReal_iff_isSupercriticalPMF_explodedPMF
    hc.p_zero hc.summable_mean hr.isRemovalSeq).mp hnu
  have hL := tendstoUnif_exploded_of_reindex S₀ hS₀ (fun C' ↦ (C'.largestComponentVertices : ℝ))
    (fun e hd C' ↦ by simp [Configuration.largestComponentVertices_reindexVerts])
    (tendstoInConfigProb_scale_V hc hcard hrn
      (tendsto_largestComponentVertices_of_supercritical hreg hq1 hsup))
  have hR := tendstoUnif_redInLargestConfig hc hcard heven hr hrn hnu
  have hrho : betaParam p r * (1 - pmfPGF q (halfEdgeExtinction q)) -
      expectedDegRemoval p r * (1 - etaParam p r) = giantVertexProp p r := by
    rw [giantVertexProp_eq_pmfPGF_explodedPMF hc.p_zero hc.summable_mean hr.isRemovalSeq
      (hr.expectedRemoval_eq ▸ hr.alpha_pos),
      ← hr.etaParam_eq_halfEdgeExtinction_explodedPMF hc.p_zero hc.summable_mean]; ring
  exact (tendstoUnif_sub hL hR).congr (fun _ _ _ ↦ (sub_div _ _ _).symm) hrho

private lemma tendstoUnif_secondComponent {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r) :
    TendstoUnifDegRemoval d rn
      (fun n C S ↦ ((explodeConfigEquiv (d n) S C).secondComponentVertices : ℝ) /
        (Fintype.card (V n) : ℝ)) 0 := by
  classical
  let S₀ := canonRemovalSet d hrn; have hS₀ := canonRemovalSet_spec d hrn
  obtain ⟨hreg, hq1⟩ := canon_exploded_regular hc hcard heven hr hrn
  have hsup := (one_lt_nuENNReal_iff_isSupercriticalPMF_explodedPMF
    hc.p_zero hc.summable_mean hr.isRemovalSeq).mp hnu
  exact tendstoUnif_exploded_of_reindex S₀ hS₀ (fun C' ↦ (C'.secondComponentVertices : ℝ))
    (fun e hd C' ↦ by simp [Configuration.secondComponentVertices_reindexVerts])
    (by simpa only [mul_zero] using
      tendstoInConfigProb_scale_V hc hcard hrn ((janson_luczak_giant_component hreg hq1).1 hsup).2)

/-- Supercritical giant vertex proportion: for `1 < nuENNReal p r`,
`maxComponentVertices C S / |V n|` converges uniformly over `IsDegRemovalSet (d n) (rn n) S`
to `giantVertexProp p r > 0`. -/
theorem giant_vertices_after_removal_supercritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r) :
    TendstoUnifDegRemoval d rn
      (fun n C S ↦ (maxComponentVertices C S : ℝ) / (Fintype.card (V n) : ℝ))
      (giantVertexProp p r) ∧ 0 < giantVertexProp p r := by
  have hsub := tendstoUnif_largestSub_red hc hcard heven hr hrn hnu
  have hS2 := tendstoUnif_secondComponent hc hcard heven hr hrn hnu
  have hhi := (tendstoUnif_add hsub hS2).congr (fun _ _ _ ↦ (add_div _ _ _).symm) (add_zero _)
  refine ⟨tendstoUnif_sandwich hsub hhi fun n C S ↦ ?_,
    (hr.giantVertexProp_pos_iff hc.p_zero hc.summable_mean).mpr hnu⟩
  have hle := redInLargestConfig_le_largest S (explodeConfigEquiv (d n) S C)
  have h1 : (((explodeConfigEquiv (d n) S C).largestComponentVertices -
      redInLargestConfig S (explodeConfigEquiv (d n) S C) : ℕ) : ℝ) ≤
      maxComponentVertices C S := by
    exact_mod_cast largestSub_le_maxComponentVertices C S
  have h2 : (maxComponentVertices C S : ℝ) ≤
      ((explodeConfigEquiv (d n) S C).largestComponentVertices -
        redInLargestConfig S (explodeConfigEquiv (d n) S C) : ℕ) +
      (explodeConfigEquiv (d n) S C).secondComponentVertices := by
    exact_mod_cast (maxComponentVertices_le_max C S).trans
      (max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _))
  rw [Nat.cast_sub hle] at h1 h2
  exact ⟨div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)⟩

/-- Subcritical absence of giant component: for `nuENNReal p r ≤ 1`,
`maxComponentVertices C S / |V n| → 0` uniformly over `IsDegRemovalSet (d n) (rn n) S`. -/
theorem giant_vertices_after_removal_subcritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) (hnu : nuENNReal p r ≤ 1) :
    TendstoUnifDegRemoval d rn
      (fun n C S ↦ (maxComponentVertices C S : ℝ) / (Fintype.card (V n) : ℝ)) 0 := by
  classical
  let S₀ := canonRemovalSet d hrn; have hS₀ := canonRemovalSet_spec d hrn
  obtain ⟨hreg, hq1⟩ := canon_exploded_regular hc hcard heven hr hrn
  have hnsup : ¬ IsSupercriticalPMF (explodedPMF p r hc.p_zero hc.summable_mean hr.isRemovalSeq) :=
    fun hs ↦ not_lt_of_ge hnu ((one_lt_nuENNReal_iff_isSupercriticalPMF_explodedPMF
      hc.p_zero hc.summable_mean hr.isRemovalSeq).mpr hs)
  have hL := tendstoUnif_exploded_of_reindex S₀ hS₀ (fun C' ↦ (C'.largestComponentVertices : ℝ))
    (fun e hd C' ↦ by simp [Configuration.largestComponentVertices_reindexVerts])
    (by simpa only [mul_zero] using
      tendstoInConfigProb_scale_V hc hcard hrn ((janson_luczak_giant_component hreg hq1).2 hnsup))
  rw [tendstoUnifDegRemoval_iff]; intro ε hε δ hδ
  filter_upwards [hL ε hε δ hδ] with n hn S hS
  refine (configProb_mono fun C hC ↦ ?_).trans (hn S hS)
  have hle : (maxComponentVertices C S : ℝ) ≤
      (explodeConfigEquiv (d n) S C).largestComponentVertices := by
    exact_mod_cast maxComponentVertices_le_largest C S
  rw [sub_zero, abs_of_nonneg (by positivity)] at hC ⊢
  exact hC.trans (div_le_div_of_nonneg_right hle (Nat.cast_nonneg _))

/-- Supercritical giant edge proportion in the exploded model:
`((explodeConfigEquiv (d n) S C).largestComponentEdges - redInLargestConfig S ...) / |V n| →
giantEdgeProp p r > 0` uniformly over `IsDegRemovalSet (d n) (rn n) S`. -/
theorem giant_edges_exploded_after_removal_supercritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r) :
    TendstoUnifDegRemoval d rn
      (fun n C S ↦ (((explodeConfigEquiv (d n) S C).largestComponentEdges : ℝ) -
        (redInLargestConfig S (explodeConfigEquiv (d n) S C) : ℝ)) / (Fintype.card (V n) : ℝ))
      (giantEdgeProp p r) ∧ 0 < giantEdgeProp p r := by
  classical
  let S₀ := canonRemovalSet d hrn; have hS₀ := canonRemovalSet_spec d hrn
  let q := explodedPMF p r hc.p_zero hc.summable_mean hr.isRemovalSeq
  obtain ⟨hreg, hq1⟩ := canon_exploded_regular hc hcard heven hr hrn
  have hsup := (one_lt_nuENNReal_iff_isSupercriticalPMF_explodedPMF
    hc.p_zero hc.summable_mean hr.isRemovalSeq).mp hnu
  have hE := tendstoUnif_exploded_of_reindex_lt S₀ hS₀
    (configProb_tie_tendsto hc hcard heven hr hrn hnu) (fun C' ↦ (C'.largestComponentEdges : ℝ))
    (fun e hd C' hlt ↦ by rw [largestComponentEdges_reindexVerts_of_lt e hd C' hlt])
    (tendstoInConfigProb_scale_V hc hcard hrn
      (tendsto_largestComponentEdges_of_supercritical hreg hq1 hsup))
  have hedge : betaParam p r * (pmfMean q / 2 * (1 - halfEdgeExtinction q ^ 2)) -
      expectedDegRemoval p r * (1 - etaParam p r) = giantEdgeProp p r := by
    have hbp := (betaParam_pos hc.p_zero hc.summable_mean hr.isRemovalSeq).ne'
    rw [giantEdgeProp_def, pmfMean_explodedPMF,
      ← hr.etaParam_eq_halfEdgeExtinction_explodedPMF hc.p_zero hc.summable_mean]
    field_simp [hbp]
  refine ⟨(tendstoUnif_sub hE (tendstoUnif_redInLargestConfig hc hcard heven hr hrn hnu)).congr
      (fun _ _ _ ↦ (sub_div _ _ _).symm) hedge,
    (hr.giantEdgeProp_pos_iff hc.p_zero hc.summable_mean).mpr hnu⟩

private lemma exists_cutoff_tail_tendsto {V : ℕ → Type u} [∀ n, Fintype (V n)]
    {d : ∀ n, V n → ℕ} {p : PMF ℕ} (hc : DegreeConditions d p) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ᶠ n in atTop,
      (∑ v : V n, if M ≤ d n v then (d n v : ℝ) else 0) / (Fintype.card (V n) : ℝ) < η := by
  have htail_lim : Tendsto (fun M ↦ pmfMean p - ∑ j ∈ Finset.range M, (j : ℝ) * (p j).toReal)
      atTop (𝓝 0) := by
    simpa [pmfMean_def] using (tendsto_const_nhds (x := pmfMean p)).sub
      hc.summable_mean.hasSum.tendsto_sum_nat
  obtain ⟨M, hM2, hM_eps⟩ := ((eventually_ge_atTop 2).and
    (htail_lim.eventually (gt_mem_nhds hη))).exists
  have htail_n : Tendsto (fun n ↦ (∑ v : V n,
        if M ≤ d n v then (d n v : ℝ) else 0) / (Fintype.card (V n) : ℝ))
      atTop (𝓝 (pmfMean p - ∑ j ∈ Finset.range M, (j : ℝ) * (p j).toReal)) := by
    have hhead : Tendsto (fun n ↦ ∑ j ∈ Finset.range M, (j : ℝ) * empiricalDegreeProp (d n) j)
        atTop (𝓝 (∑ j ∈ Finset.range M, (j : ℝ) * (p j).toReal)) :=
      tendsto_finsetSum (Finset.range M) fun j _ ↦ (hc.tendsto_prop_all j).const_mul (j : ℝ)
    have hmean : Tendsto (fun n ↦ (degreeSequenceSum (d n) : ℝ) / (Fintype.card (V n) : ℝ))
        atTop (𝓝 (pmfMean p)) :=
      hc.tendsto_mean.congr' (Eventually.of_forall fun n ↦ tsum_mul_empiricalDegreeProp (d n))
    refine (hmean.sub hhead).congr' ?_
    filter_upwards [hc.eventually_card_pos] with n _
    have hfib : (∑ v : V n, if d n v < M then (d n v : ℝ) else 0) =
        ∑ j ∈ Finset.range M, (j : ℝ) * (degreeCount (d n) j : ℝ) := by
      simp_rw [degreeCount_def, Finset.card_filter, Nat.cast_sum,
        apply_ite (Nat.cast (R := ℝ)), Nat.cast_one, Nat.cast_zero,
        Finset.mul_sum, mul_ite, mul_one, mul_zero, Finset.sum_comm (s := Finset.range M)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : d n v < M
      · rw [Finset.sum_eq_single (d n v)
          (fun j _ hj ↦ by split_ifs with h <;> [exact absurd h.symm hj; rfl])
          (fun h ↦ absurd (Finset.mem_range.mpr hv) h)]
        simp only [hv, ↓reduceIte]
      · rw [Finset.sum_eq_zero fun j hj ↦ by
          split_ifs with h <;> [exact absurd (h ▸ Finset.mem_range.mp hj) hv; rfl]]
        simp only [hv, ↓reduceIte]
    have hsplit_v : (degreeSequenceSum (d n) : ℝ) =
        (∑ v : V n, if M ≤ d n v then (d n v : ℝ) else 0) +
        (∑ v : V n, if d n v < M then (d n v : ℝ) else 0) := by
      rw [degreeSequenceSum_def, Nat.cast_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by by_cases hv : M ≤ d n v <;> simp [hv, not_le.mp]
    simp_rw [empiricalDegreeProp_def, mul_div_assoc', ← Finset.sum_div, ← hfib]
    rw [hsplit_v, add_div, add_sub_cancel_right]
  exact ⟨M, hM2, htail_n.eventually (gt_mem_nhds hM_eps)⟩

/-- Subcritical giant edge proportion in the exploded model: for `nuENNReal p r ≤ 1`,
`((explodeConfigEquiv (d n) S C).largestComponentEdges - redInLargestConfig S ...) / |V n| → 0`
uniformly over `IsDegRemovalSet (d n) (rn n) S`. -/
theorem giant_edges_exploded_after_removal_subcritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) (hnu : nuENNReal p r ≤ 1) :
    TendstoUnifDegRemoval d rn
      (fun n C S ↦ (((explodeConfigEquiv (d n) S C).largestComponentEdges : ℝ) -
        (redInLargestConfig S (explodeConfigEquiv (d n) S C) : ℝ)) / (Fintype.card (V n) : ℝ))
      0 := by
  classical
  let S₀ := canonRemovalSet d hrn
  obtain ⟨hreg, hq1⟩ := canon_exploded_regular hc hcard heven hr hrn
  have hnsup : ¬ IsSupercriticalPMF (explodedPMF p r hc.p_zero hc.summable_mean hr.isRemovalSeq) :=
    fun hs ↦ not_lt_of_ge hnu ((one_lt_nuENNReal_iff_isSupercriticalPMF_explodedPMF
      hc.p_zero hc.summable_mean hr.isRemovalSeq).mpr hs)
  have hL := tendstoUnif_exploded_of_reindex S₀ (canonRemovalSet_spec d hrn)
    (fun C' ↦ (C'.largestComponentVertices : ℝ))
    (fun e hd C' ↦ by simp [Configuration.largestComponentVertices_reindexVerts])
    (by simpa only [mul_zero] using
      tendstoInConfigProb_scale_V hc hcard hrn ((janson_luczak_giant_component hreg hq1).2 hnsup))
  rw [tendstoUnifDegRemoval_iff] at hL ⊢; intro ε hε δ hδ
  obtain ⟨M, hM2, htail⟩ := exists_cutoff_tail_tendsto hc (by positivity : 0 < ε / 2)
  filter_upwards [hL (ε / (M + 2 : ℝ)) (by positivity) δ hδ,
    htail, hc.eventually_card_pos] with n hn htail_b hpos S hS
  have hV : (0 : ℝ) < Fintype.card (V n) := Nat.cast_pos.mpr hpos
  refine (configProb_mono fun C hC ↦ ?_).trans (hn S hS)
  let C' := explodeConfigEquiv (d n) S C
  have htail_exp : (∑ x : ExplodedVert (d n) S,
      if M ≤ explodedDeg (d n) S x then explodedDeg (d n) S x else 0) ≤
      ∑ v : V n, if M ≤ d n v then d n v else 0 := by
    rw [Fintype.sum_sum_type]
    have hlt1 : ¬ M ≤ 1 := by omega
    have hred0 : ∑ u : (Σ v : S, Fin (d n v.1)),
        (if M ≤ explodedDeg (d n) S (.inr u) then explodedDeg (d n) S (.inr u) else 0) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by simp [explodedDeg_inr, hlt1]
    rw [hred0, add_zero]
    have hbij : (∑ v : {v : V n // v ∉ S},
        if M ≤ d n v.1 then d n v.1 else 0) =
        ∑ v ∈ Finset.univ.filter (· ∉ S), if M ≤ d n v then d n v else 0 :=
      Finset.sum_bij (fun v _ ↦ v.1)
        (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
        fun _ _ ↦ rfl
    exact hbij.le.trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
  have hcut : (2 : ℝ) * (C'.largestComponentEdges : ℝ) ≤
      (M : ℝ) * (C'.largestComponentVertices : ℝ) +
        ∑ v : V n, if M ≤ d n v then (d n v : ℝ) else 0 := by
    have hnat : ((2 * C'.largestComponentEdges : ℕ) : ℝ) ≤
        ((M * C'.largestComponentVertices +
          ∑ v : V n, if M ≤ d n v then d n v else 0 : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((two_mul_largestComponentEdges_le_cutoff C' M).trans
        (Nat.add_le_add_left htail_exp _))
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sum, apply_ite (Nat.cast (R := ℝ)),
      Nat.cast_zero, Nat.cast_ofNat] using hnat
  have hred_le : (redInLargestConfig S C' : ℝ) ≤ C'.largestComponentVertices := by
    exact_mod_cast redInLargestConfig_le_largest S C'
  have habs : |((C'.largestComponentEdges : ℝ) - (redInLargestConfig S C' : ℝ)) /
      (Fintype.card (V n) : ℝ) - 0| ≤
      ((C'.largestComponentEdges : ℝ) + (redInLargestConfig S C' : ℝ)) /
        (Fintype.card (V n) : ℝ) := by
    rw [sub_zero, abs_div, abs_of_pos hV]
    exact div_le_div_of_nonneg_right ((abs_sub_le _ 0 _).trans_eq (by
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg C'.largestComponentEdges),
        abs_of_nonneg (Nat.cast_nonneg (redInLargestConfig S C'))])) hV.le
  have hMpos : (0 : ℝ) < (M : ℝ) + 2 := by positivity
  rw [sub_zero, abs_of_nonneg (by positivity)]
  by_contra! hlt
  have hEdiv : (C'.largestComponentEdges : ℝ) / (Fintype.card (V n) : ℝ) ≤
      ((M : ℝ) * (C'.largestComponentVertices : ℝ) +
        ∑ v : V n, if M ≤ d n v then (d n v : ℝ) else 0) / (2 * (Fintype.card (V n) : ℝ)) := by
    rw [div_le_div_iff₀ hV (by positivity)]; nlinarith [hcut, hV]
  have hadd : ((C'.largestComponentEdges : ℝ) + (redInLargestConfig S C' : ℝ)) /
      (Fintype.card (V n) : ℝ) ≤
      ((M : ℝ) / 2 + 1) * ((C'.largestComponentVertices : ℝ) / (Fintype.card (V n) : ℝ)) +
      (∑ v : V n, if M ≤ d n v then (d n v : ℝ) else 0) / (2 * (Fintype.card (V n) : ℝ)) := by
    rw [add_div]
    refine (add_le_add hEdiv (div_le_div_of_nonneg_right hred_le hV.le)).trans_eq (by ring)
  have h1 : ((M : ℝ) / 2 + 1) * ((C'.largestComponentVertices : ℝ) /
      (Fintype.card (V n) : ℝ)) < ε / 2 :=
    (mul_lt_mul_of_pos_left hlt (by positivity)).trans_eq (by field_simp [hMpos.ne'])
  have h3 : (∑ v : V n, if M ≤ d n v then (d n v : ℝ) else 0) / (2 * (Fintype.card (V n) : ℝ)) <
      ε / 4 := by rw [mul_comm (2 : ℝ), ← div_div]; linarith
  linarith [hC, habs, hadd]

/-- Supercritical giant edge proportion (Theorem 1.13, eq. `\label{rho1}`): for
`1 < nuENNReal p r`, `maxComponentEdges C S / |V n|` converges uniformly over
`IsDegRemovalSet (d n) (rn n) S` to `giantEdgeProp p r > 0`. -/
theorem giant_edges_after_removal_supercritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r) :
    TendstoUnifDegRemoval d rn
      (fun n C S ↦ (maxComponentEdges C S : ℝ) / (Fintype.card (V n) : ℝ))
      (giantEdgeProp p r) ∧ 0 < giantEdgeProp p r := by
  have hExp := giant_edges_exploded_after_removal_supercritical hc hcard heven hr hrn hnu
  refine ⟨?_, hExp.2⟩
  have hSub := tendstoUnif_largestSub_red hc hcard heven hr hrn hnu
  have hS2 := tendstoUnif_secondComponent hc hcard heven hr hrn hnu
  have hρ : 0 < giantVertexProp p r :=
    (hr.giantVertexProp_pos_iff hc.p_zero hc.summable_mean).mpr hnu
  set ρ := giantVertexProp p r
  rw [tendstoUnifDegRemoval_iff]; intro ε hε δ hδ; classical
  filter_upwards [hSub (ρ / 3) (by positivity) (δ / 3) (by positivity),
    hS2 (ρ / 3) (by positivity) (δ / 3) (by positivity),
    hExp.1 ε hε (δ / 3) (by positivity), hc.eventually_card_pos] with n h1 h2 h3 hpos S hS
  have hV : (0 : ℝ) < Fintype.card (V n) := Nat.cast_pos.mpr hpos
  let P (C : Configuration (d n)) : Prop :=
    ε ≤ |(maxComponentEdges C S : ℝ) / (Fintype.card (V n) : ℝ) - giantEdgeProp p r|
  let Q₁ (C : Configuration (d n)) : Prop :=
    ρ / 3 ≤ |(((explodeConfigEquiv (d n) S C).largestComponentVertices : ℝ) -
      (redInLargestConfig S (explodeConfigEquiv (d n) S C) : ℝ)) /
      (Fintype.card (V n) : ℝ) - ρ|
  let Q₂ (C : Configuration (d n)) : Prop :=
    ρ / 3 ≤ |((explodeConfigEquiv (d n) S C).secondComponentVertices : ℝ) /
      (Fintype.card (V n) : ℝ) - 0|
  let Q₃ (C : Configuration (d n)) : Prop :=
    ε ≤ |(((explodeConfigEquiv (d n) S C).largestComponentEdges : ℝ) -
      (redInLargestConfig S (explodeConfigEquiv (d n) S C) : ℝ)) /
      (Fintype.card (V n) : ℝ) - giantEdgeProp p r|
  have hm : configProb (d n) P ≤ configProb (d n) (fun C ↦ Q₁ C ∨ Q₂ C ∨ Q₃ C) := by
    refine configProb_mono fun C hC ↦ ?_
    by_contra! hnot; rcases hnot with ⟨hn1, hn2, hn3⟩
    let C' := explodeConfigEquiv (d n) S C
    dsimp only [Q₁, Q₂, Q₃] at hn1 hn2 hn3
    rw [not_le, abs_lt] at hn1; rw [not_le, sub_zero, abs_lt] at hn2
    have hdiv_lt : (C'.secondComponentVertices : ℝ) / (Fintype.card (V n) : ℝ) <
        ((C'.largestComponentVertices : ℝ) - (redInLargestConfig S C' : ℝ)) /
          (Fintype.card (V n) : ℝ) := by dsimp only [C']; linarith
    have hR_lt : (C'.secondComponentVertices : ℝ) <
        (C'.largestComponentVertices : ℝ) - (redInLargestConfig S C' : ℝ) :=
      (div_lt_div_iff_of_pos_right hV).mp hdiv_lt
    have hlt : C'.secondComponentVertices <
        C'.largestComponentVertices - redInLargestConfig S C' := by
      have hle := redInLargestConfig_le_largest S C'
      exact_mod_cast (by rwa [Nat.cast_sub hle] :
        (C'.secondComponentVertices : ℝ) <
          ((C'.largestComponentVertices - redInLargestConfig S C' : ℕ) : ℝ))
    obtain ⟨hed, hred_le⟩ := maxComponentEdges_eq_of_second_lt C S hlt
    have hP_eq : (maxComponentEdges C S : ℝ) =
        (C'.largestComponentEdges : ℝ) - (redInLargestConfig S C' : ℝ) := by
      rw [hed, Nat.cast_sub hred_le]
    dsimp [P] at hC; rw [hP_eq] at hC; exact hn3 hC
  have hu : configProb (d n) (fun C ↦ Q₁ C ∨ Q₂ C ∨ Q₃ C) ≤
      configProb (d n) Q₁ + configProb (d n) Q₂ + configProb (d n) Q₃ := by
    have h12 := configProb_union_le (d n) Q₁ (fun C ↦ Q₂ C ∨ Q₃ C)
    have h23 := configProb_union_le (d n) Q₂ Q₃
    linarith
  linarith [hm, hu, h1 S hS, h2 S hS, h3 S hS]

/-- Subcritical absence of giant edge component (Theorem 1.13, eq. `\label{rho1}`): for
`nuENNReal p r ≤ 1`, `maxComponentEdges C S / |V n| → 0` uniformly over
`IsDegRemovalSet (d n) (rn n) S`. -/
theorem giant_edges_after_removal_subcritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) (hnu : nuENNReal p r ≤ 1) :
    TendstoUnifDegRemoval d rn
      (fun n C S ↦ (maxComponentEdges C S : ℝ) / (Fintype.card (V n) : ℝ)) 0 := by
  classical
  have hV_sub := giant_vertices_after_removal_subcritical hc hcard heven hr hrn hnu
  rw [tendstoUnifDegRemoval_iff] at hV_sub ⊢; intro ε hε δ hδ
  obtain ⟨M, hM2, htail⟩ := exists_cutoff_tail_tendsto hc hε
  have hMpos : (0 : ℝ) < M := by positivity
  filter_upwards [hV_sub (ε / (M : ℝ)) (by positivity) δ hδ,
    htail, hc.eventually_card_pos] with n hn htail_b hpos S hS
  have hV : (0 : ℝ) < Fintype.card (V n) := Nat.cast_pos.mpr hpos
  refine (configProb_mono fun C hC ↦ ?_).trans (hn S hS)
  have hcut : (2 : ℝ) * (maxComponentEdges C S : ℝ) ≤
      (M : ℝ) * (maxComponentVertices C S : ℝ) +
        ∑ v : V n, if M ≤ d n v then (d n v : ℝ) else 0 := by
    have hnat : ((2 * maxComponentEdges C S : ℕ) : ℝ) ≤
        ((M * maxComponentVertices C S +
          ∑ v : V n, if M ≤ d n v then d n v else 0 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (two_mul_maxComponentEdges_le_cutoff C S M)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sum, apply_ite (Nat.cast (R := ℝ)),
      Nat.cast_zero, Nat.cast_ofNat] using hnat
  rw [sub_zero, abs_of_nonneg (by positivity)] at hC ⊢
  by_contra! hlt
  have hEdiv : (maxComponentEdges C S : ℝ) / (Fintype.card (V n) : ℝ) ≤
      (M : ℝ) / 2 * ((maxComponentVertices C S : ℝ) / (Fintype.card (V n) : ℝ)) +
        (∑ v : V n, if M ≤ d n v then (d n v : ℝ) else 0) / (2 * (Fintype.card (V n) : ℝ)) := by
    have h1 : (maxComponentEdges C S : ℝ) / (Fintype.card (V n) : ℝ) ≤
        ((M : ℝ) * (maxComponentVertices C S : ℝ) +
          ∑ v : V n, if M ≤ d n v then (d n v : ℝ) else 0) / (2 * (Fintype.card (V n) : ℝ)) := by
      rw [div_le_div_iff₀ hV (by positivity)]; nlinarith [hcut, hV]
    exact h1.trans_eq (by ring)
  have hm1 : (M : ℝ) / 2 * ((maxComponentVertices C S : ℝ) / (Fintype.card (V n) : ℝ)) <
      ε / 2 := (mul_lt_mul_of_pos_left hlt (by positivity)).trans_eq (by field_simp [hMpos.ne'])
  have hm2 : (∑ v : V n, if M ≤ d n v then (d n v : ℝ) else 0) /
      (2 * (Fintype.card (V n) : ℝ)) < ε / 2 := by
    rw [mul_comm (2 : ℝ), ← div_div]; linarith
  linarith

/-- Dichotomy characterization: existence of a positive giant vertex proportion
`0 < giantVertexProp p r` with uniform convergence holds if and only if `1 < nuENNReal p r`. -/
theorem giant_vertices_exists_iff_one_lt_nuENNReal {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) :
    (0 < giantVertexProp p r ∧ TendstoUnifDegRemoval d rn
      (fun n C S ↦ (maxComponentVertices C S : ℝ) / (Fintype.card (V n) : ℝ))
      (giantVertexProp p r)) ↔ (1 : ℝ≥0∞) < nuENNReal p r :=
  ⟨fun h ↦ (hr.giantVertexProp_pos_iff hc.p_zero hc.summable_mean).mp h.1,
    fun hnu ↦ let ⟨h1, h2⟩ := giant_vertices_after_removal_supercritical hc hcard heven hr hrn hnu
      ⟨h2, h1⟩⟩

/-- Dichotomy characterization: vanishing giant vertex proportion (`giantVertexProp p r = 0` and
uniform convergence to `0`) holds if and only if `nuENNReal p r ≤ 1`. -/
theorem no_giant_vertices_iff_nuENNReal_le_one {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) :
    (giantVertexProp p r = 0 ∧ TendstoUnifDegRemoval d rn
      (fun n C S ↦ (maxComponentVertices C S : ℝ) / (Fintype.card (V n) : ℝ)) 0) ↔
      nuENNReal p r ≤ 1 :=
  ⟨fun h ↦ not_lt.mp fun hnu ↦ by
      have := (hr.giantVertexProp_pos_iff hc.p_zero hc.summable_mean).mpr hnu; linarith [h.1],
    fun hnu ↦ ⟨hr.giantVertexProp_eq_zero_of_le_one hc.p_zero hc.summable_mean hnu,
      giant_vertices_after_removal_subcritical hc hcard heven hr hrn hnu⟩⟩

/-- Dichotomy characterization: existence of a positive giant edge proportion
`0 < giantEdgeProp p r` with uniform convergence holds if and only if `1 < nuENNReal p r`. -/
theorem giant_edges_exists_iff_one_lt_nuENNReal {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) :
    (0 < giantEdgeProp p r ∧ TendstoUnifDegRemoval d rn
      (fun n C S ↦ (maxComponentEdges C S : ℝ) / (Fintype.card (V n) : ℝ))
      (giantEdgeProp p r)) ↔ (1 : ℝ≥0∞) < nuENNReal p r :=
  ⟨fun h ↦ (hr.giantEdgeProp_pos_iff hc.p_zero hc.summable_mean).mp h.1,
    fun hnu ↦ let ⟨h1, h2⟩ := giant_edges_after_removal_supercritical hc hcard heven hr hrn hnu
      ⟨h2, h1⟩⟩

/-- Dichotomy characterization: vanishing giant edge proportion (`giantEdgeProp p r = 0` and
uniform convergence to `0`) holds if and only if `nuENNReal p r ≤ 1`. -/
theorem no_giant_edges_iff_nuENNReal_le_one {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) :
    (giantEdgeProp p r = 0 ∧ TendstoUnifDegRemoval d rn
      (fun n C S ↦ (maxComponentEdges C S : ℝ) / (Fintype.card (V n) : ℝ)) 0) ↔
      nuENNReal p r ≤ 1 :=
  ⟨fun h ↦ not_lt.mp fun hnu ↦ by
      have := (hr.giantEdgeProp_pos_iff hc.p_zero hc.summable_mean).mpr hnu; linarith [h.1],
    fun hnu ↦ ⟨hr.giantEdgeProp_eq_zero_of_le_one hc.p_zero hc.summable_mean hnu,
      giant_edges_after_removal_subcritical hc hcard heven hr hrn hnu⟩⟩

theorem degRemovalProb_giant_vertices_supercritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ degRemovalProb (d n) (rn n) fun C S ↦
      ε ≤ |(maxComponentVertices C S : ℝ) / (Fintype.card (V n) : ℝ) - giantVertexProp p r|)
      atTop (𝓝 0) :=
  (giant_vertices_after_removal_supercritical hc hcard heven hr hrn hnu).1.tendsto_degRemovalProb hε

theorem degRemovalProb_giant_vertices_subcritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) (hnu : nuENNReal p r ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ degRemovalProb (d n) (rn n) fun C S ↦
      ε ≤ |(maxComponentVertices C S : ℝ) / (Fintype.card (V n) : ℝ) - 0|)
      atTop (𝓝 0) :=
  (giant_vertices_after_removal_subcritical hc hcard heven hr hrn hnu).tendsto_degRemovalProb hε

theorem degRemovalProb_giant_edges_supercritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ degRemovalProb (d n) (rn n) fun C S ↦
      ε ≤ |(maxComponentEdges C S : ℝ) / (Fintype.card (V n) : ℝ) - giantEdgeProp p r|)
      atTop (𝓝 0) :=
  (giant_edges_after_removal_supercritical hc hcard heven hr hrn hnu).1.tendsto_degRemovalProb hε

theorem degRemovalProb_giant_edges_subcritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) (hnu : nuENNReal p r ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ degRemovalProb (d n) (rn n) fun C S ↦
      ε ≤ |(maxComponentEdges C S : ℝ) / (Fintype.card (V n) : ℝ) - 0|)
      atTop (𝓝 0) :=
  (giant_edges_after_removal_subcritical hc hcard heven hr hrn hnu).tendsto_degRemovalProb hε

theorem degRemovalProb_giant_edges_exploded_supercritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) (hnu : (1 : ℝ≥0∞) < nuENNReal p r) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ degRemovalProb (d n) (rn n) fun C S ↦
      ε ≤ |(((explodeConfigEquiv (d n) S C).largestComponentEdges : ℝ) -
        (redInLargestConfig S (explodeConfigEquiv (d n) S C) : ℝ)) /
        (Fintype.card (V n) : ℝ) - giantEdgeProp p r|) atTop (𝓝 0) :=
  (giant_edges_exploded_after_removal_supercritical hc hcard heven
    hr hrn hnu).1.tendsto_degRemovalProb hε

theorem degRemovalProb_giant_edges_exploded_subcritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    {rn : ℕ → ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hr : IsAlphaSeq p α r)
    (hrn : rn ∈ rSetWeak p r) (hnu : nuENNReal p r ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ degRemovalProb (d n) (rn n) fun C S ↦
      ε ≤ |(((explodeConfigEquiv (d n) S C).largestComponentEdges : ℝ) -
        (redInLargestConfig S (explodeConfigEquiv (d n) S C) : ℝ)) /
        (Fintype.card (V n) : ℝ) - 0|) atTop (𝓝 0) :=
  (giant_edges_exploded_after_removal_subcritical hc hcard heven
    hr hrn hnu).tendsto_degRemovalProb hε

end MainTheorems

end Papers.arxiv_2303_16596

end
