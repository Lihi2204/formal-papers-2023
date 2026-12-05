module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyi Huang, Kinkar Chandra Das, Shunlai
   Zhu, "Toughness and normalized Laplacian eigenvalues of graphs", arXiv:2301.02981,
   https://arxiv.org/abs/2301.02981v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02981.Defs
public import Papers.arxiv_2301_02981.LaplacianJoin

import PaperLib.Combinatorics.SpectralGraph.ConnectivityBounds
import Papers.arxiv_2301_02981.ExpanderAndIndependence
import Papers.arxiv_2301_02981.JoinAndCutBounds

/-!
# Extremal Characterizations of Gu–Haemers Toughness Bounds and Algebraic Connectivity

This module formalizes the complete extremal graph characterizations for both Gu–Haemers
combinatorial Laplacian toughness lower bounds and the resulting algebraic-connectivity upper bound
for `arXiv:2301.02981v1` under standard Lean axioms:

1. **Structural join and component-transversal infrastructure**: independent component transversals
   whose distinct vertices lie in distinct connected components of $G - S$, characterization of
   edgeless vertex-deleted subgraphs via $\omega_{G - S} = |V \setminus S|$, universe-polymorphic
   equivalence between `Fin G.minDegree`-indexed and arbitrary-type extremal joins, and exact
   toughness and spectral evaluations on complete joins $H \vee \overline{K}_m$.
2. **Extremal characterization of the first Gu–Haemers bound
   (`toughness_eq_gu_haemers_first_iff`, `realToughness_eq_gu_haemers_first_iff`)**: for every
   nontrivial connected finite simple graph $G$ on $n$ vertices with minimum degree $\delta$,
   $$\tau_G = \frac{\mu_1^G \mu_{n-1}^G}{n (\mu_1^G - \delta)}$$
   holds if and only if $1 \le \delta$, $\delta + 2 \le n$, and
   $G \cong H \vee (n - \delta) K_1$ for some graph $H$ of order $\delta$ satisfying
   $\mu_{\delta - 1}^H \ge 2 \delta - n$.
3. **Extremal characterization of the second Gu–Haemers bound and combined equivalence
   (`realToughness_eq_gu_haemers_second_iff`, `toughness_eq_gu_haemers_second_iff`,
   `toughness_eq_gu_haemers_first_iff_second`, `toughness_eq_gu_haemers_bounds_iff`)**: for every
   nontrivial non-complete connected finite simple graph $G$,
   $$\tau_G = \frac{\mu_{n-1}^G}{\mu_1^G - \mu_{n-1}^G}$$
   holds if and only if the first Gu–Haemers equality holds, if and only if
   $G \cong H \vee (n - \delta) K_1$ with $1 \le \delta \le n - 2$ and
   $\mu_{\delta - 1}^H \ge 2 \delta - n$.
4. **Algebraic-connectivity upper bound in terms of toughness and Laplacian spectral radius
   (`algebraicConnectivity_le_realToughness_div_add_one_mul_maxLap`,
   `algebraicConnectivity_eq_realToughness_div_add_one_mul_maxLap_iff`,
   `algebraicConnectivity_le_tauRatio_toughness_mul_maxLap`,
   `algebraicConnectivity_eq_tauRatio_toughness_mul_maxLap_iff`)**: proves
   $$\mu_{n-1}^G \le \frac{\tau_G}{\tau_G + 1} \mu_1^G$$
   both in finite real form for $G \ne \top$ and unconditionally via `tauRatio G.toughness` for
   all nontrivial connected graphs, together with exact equality characterizations in both forms.
5. **Non-degenerate extremal witnesses (`starGraph_fin_one_fin_two_extremal_witness`,
   `splitGraph_fin_two_fin_two_extremal_witness`,
   `completeBipartite_fin_two_fin_three_extremal_witness`)**: concrete witnesses at $\delta = 1$
   ($K_1 \vee 2 K_1$ on $3$ vertices), $\delta = 2$ with connected left factor ($K_2 \vee 2 K_1$
   on $4$ vertices), and $\delta = 2$ with disconnected left factor ($2 K_1 \vee 3 K_1 = K_{2,3}$
   on $5$ vertices) simultaneously attaining all three extremal equalities.

## Main declarations

- **Universe-polymorphic and join-evaluation APIs**:
  - `Papers.arxiv_2301_02981.exists_fin_extremal_join_iff_exists_type`
  - `Papers.arxiv_2301_02981.extremal_join_bot_invariants`
- **Gu–Haemers equality characterizations**:
  - `Papers.arxiv_2301_02981.toughness_eq_gu_haemers_first_iff`
  - `Papers.arxiv_2301_02981.realToughness_eq_gu_haemers_first_iff`
  - `Papers.arxiv_2301_02981.realToughness_eq_gu_haemers_second_iff`
  - `Papers.arxiv_2301_02981.toughness_eq_gu_haemers_second_iff`
  - `Papers.arxiv_2301_02981.toughness_eq_gu_haemers_first_iff_second`
  - `Papers.arxiv_2301_02981.toughness_eq_gu_haemers_bounds_iff`
- **Algebraic connectivity upper bound and equality characterizations**:
  - `Papers.arxiv_2301_02981.algebraicConnectivity_le_realToughness_div_add_one_mul_maxLap`
  - `Papers.arxiv_2301_02981.algebraicConnectivity_eq_realToughness_div_add_one_mul_maxLap_iff`
  - `Papers.arxiv_2301_02981.algebraicConnectivity_le_tauRatio_toughness_mul_maxLap`
  - `Papers.arxiv_2301_02981.algebraicConnectivity_eq_tauRatio_toughness_mul_maxLap_top`
  - `Papers.arxiv_2301_02981.algebraicConnectivity_eq_tauRatio_toughness_mul_maxLap_iff`
- **Concrete extremal witnesses**:
  - `Papers.arxiv_2301_02981.starGraph_fin_one_fin_two_extremal_witness`
  - `Papers.arxiv_2301_02981.splitGraph_fin_two_fin_two_extremal_witness`
  - `Papers.arxiv_2301_02981.completeBipartite_fin_two_fin_three_extremal_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.02981v1`):
- Section 1, Theorem 1.3 (`\label{thm:Main2}`, Equations `\eqref{equ:1-1}` and `\eqref{equ:1-2}`,
  lines 149–153) and Section 3 proof of Theorem 1.3 (lines 371–397):
  `toughness_eq_gu_haemers_first_iff`, `realToughness_eq_gu_haemers_first_iff`,
  `realToughness_eq_gu_haemers_second_iff`, `toughness_eq_gu_haemers_second_iff`,
  `toughness_eq_gu_haemers_first_iff_second`, `toughness_eq_gu_haemers_bounds_iff`.
- Section 1, Corollary 1.1 (lines 155–159):
  `algebraicConnectivity_le_realToughness_div_add_one_mul_maxLap`,
  `algebraicConnectivity_eq_realToughness_div_add_one_mul_maxLap_iff`,
  `algebraicConnectivity_le_tauRatio_toughness_mul_maxLap`,
  `algebraicConnectivity_eq_tauRatio_toughness_mul_maxLap_iff`.

## Formalization notes

In `arXiv:2301.02981v1`, Section 1, Corollary 1.1 (lines 156–159), the upper bound
$\mu_{n-1}^G \le \frac{\tau_G}{\tau_G + 1} \mu_1^G$ and its extremal characterization are derived
from Equation `\eqref{equ:1-2}` ($\tau_G \ge \mu_{n-1}^G / (\mu_1^G - \mu_{n-1}^G)$), where finite
toughness ($G \not\cong K_n$, so $\mu_1^G > \mu_{n-1}^G$) is tacit; for non-complete connected
graphs (`G ≠ ⊤`), `algebraicConnectivity_eq_realToughness_div_add_one_mul_maxLap_iff` establishes
the exact stated characterization $G \cong H \vee (n - \delta) K_1$ with $1 \le \delta \le n - 2$.
Under the paper's convention $\tau_{K_n} = \infty$ (line 116) and the continuous extension
$\infty / (\infty + 1) = 1$ (`tauRatio ⊤ = 1`), complete graphs $K_n$ ($n \ge 2$) also satisfy
$\mu_{n-1}^{K_n} = n = 1 \cdot \mu_1^{K_n}$ while $\delta_{K_n} = n - 1$
(`algebraicConnectivity_eq_tauRatio_toughness_mul_maxLap_top`); the unconditional extended-real
characterization `algebraicConnectivity_eq_tauRatio_toughness_mul_maxLap_iff` includes this
$G = \top$ branch explicitly.
-/

public section

namespace Papers.arxiv_2301_02981

open Finset SimpleGraph

/-! ### 1. Structural Join Reindexing, Component Transversals, and Converse Join Invariants -/

private lemma ne_bot_of_connected_nontrivial {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) : G ≠ ⊥ := by
  intro hbot
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact huv rfl
  | @cons _ _ _ hadj _ =>
      rw [hbot] at hadj
      exact hadj

private lemma card_compl_coe_finset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype.card ↑((S : Set V)ᶜ) = Fintype.card V - S.card := by
  have heq : Fintype.card ↑((S : Set V)ᶜ) = Fintype.card {x : V // x ∉ S} :=
    Fintype.card_congr (Equiv.refl _)
  rw [heq, Fintype.card_subtype_compl]
  simp

private def isoComapSymm {U W : Type*} (K : SimpleGraph U) (e : U ≃ W) :
    K ≃g K.comap e.symm where
  toFun := e
  invFun := e.symm
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply
  map_rel_iff' := by simp

private def botIsoOfEquiv {U W : Type*} (e : U ≃ W) :
    (⊥ : SimpleGraph U) ≃g (⊥ : SimpleGraph W) where
  toFun := e
  invFun := e.symm
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply
  map_rel_iff' := by simp

private def connectedComponentBotEquiv (W : Type*) :
    (⊥ : SimpleGraph W).ConnectedComponent ≃ W where
  toFun := Quot.lift id fun _ _ h ↦ by
    obtain ⟨p⟩ := h
    cases p with
    | nil => rfl
    | cons hadj _ => exact False.elim hadj
  invFun := (⊥ : SimpleGraph W).connectedComponentMk
  left_inv := ConnectedComponent.ind fun _ ↦ rfl
  right_inv _ := rfl

private lemma compCount_join_bot_inl {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (G₁ : SimpleGraph W₁) :
    compCount (G₁.join (⊥ : SimpleGraph W₂)) (Finset.univ.map Function.Embedding.inl) =
      Fintype.card W₂ := by
  classical
  rw [compCount_eq_fintype_card]
  have hiso := induceComplInlJoinIso G₁ (⊥ : SimpleGraph W₂)
  exact (Fintype.card_congr hiso.connectedComponentEquiv).trans
    (Fintype.card_congr (connectedComponentBotEquiv W₂))

/-- Selecting one representative vertex from each connected component of `G - S` produces an
independent vertex finset `I` disjoint from `S` of cardinality `compCount G S` whose distinct
vertices lie in distinct connected components of `G - S`. -/
private lemma exists_transversal_indepSet_compCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    ∃ I : Finset V,
      Disjoint I S ∧
      G.IsIndepSet (I : Set V) ∧
      I.card = compCount G S ∧
      ∀ u ∈ I, ∀ v ∈ I, u ≠ v →
        ∀ (hu : u ∈ ((S : Set V)ᶜ)) (hv : v ∈ ((S : Set V)ᶜ)),
          ¬ (G.induce ((S : Set V)ᶜ)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  let K := G.induce ((S : Set V)ᶜ)
  have hsurj : ∀ c : K.ConnectedComponent, ∃ x : ↑((S : Set V)ᶜ), K.connectedComponentMk x = c :=
    ConnectedComponent.ind fun x ↦ ⟨x, rfl⟩
  let rep : K.ConnectedComponent → ↑((S : Set V)ᶜ) := fun c ↦ (hsurj c).choose
  have hrep_mk : ∀ c : K.ConnectedComponent, K.connectedComponentMk (rep c) = c :=
    fun c ↦ (hsurj c).choose_spec
  have hrep_inj : Function.Injective (fun c : K.ConnectedComponent ↦ (rep c).1) := by
    intro c₁ c₂ heq
    have hsub : rep c₁ = rep c₂ := Subtype.ext heq
    rw [← hrep_mk c₁, ← hrep_mk c₂, hsub]
  let emb : K.ConnectedComponent ↪ V := ⟨fun c ↦ (rep c).1, hrep_inj⟩
  let I : Finset V := Finset.univ.map emb
  have hdisj : Disjoint I S := Finset.disjoint_left.mpr fun v hvI hvS ↦ by
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hvI
    exact (rep c).2 hvS
  have hnreach : ∀ u ∈ I, ∀ v ∈ I, u ≠ v →
      ∀ (hu : u ∈ ((S : Set V)ᶜ)) (hv : v ∈ ((S : Set V)ᶜ)),
        ¬ K.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u huI v hvI huv hu hv hreach
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_map.mp huI
    obtain ⟨c₂, _, rfl⟩ := Finset.mem_map.mp hvI
    have h1 : (⟨emb c₁, hu⟩ : ↑((S : Set V)ᶜ)) = rep c₁ := Subtype.ext rfl
    have h2 : (⟨emb c₂, hv⟩ : ↑((S : Set V)ᶜ)) = rep c₂ := Subtype.ext rfl
    rw [h1, h2] at hreach
    have hc : c₁ = c₂ := by
      rw [← hrep_mk c₁, ← hrep_mk c₂]
      exact ConnectedComponent.sound hreach
    exact huv (congrArg emb hc)
  refine ⟨I, hdisj, fun u hu v hv huv hadj ↦ ?_, ?_, hnreach⟩
  · have huI : u ∈ I := Finset.mem_coe.mp hu
    have hvI : v ∈ I := Finset.mem_coe.mp hv
    have huS : u ∈ ((S : Set V)ᶜ) := Finset.disjoint_left.mp hdisj huI
    have hvS : v ∈ ((S : Set V)ᶜ) := Finset.disjoint_left.mp hdisj hvI
    have hadjK : K.Adj ⟨u, huS⟩ ⟨v, hvS⟩ := hadj
    exact hnreach u huI v hvI huv huS hvS hadjK.reachable
  · rw [Finset.card_map, Finset.card_univ, compCount_eq_fintype_card]

/-- Whenever `compCount G S = Fintype.card V - S.card`, the connected-component projection on
`G - S` is a surjection between equinumerous finite types and hence injective, forcing
`G.induce ((S : Set V)ᶜ) = ⊥`. -/
private lemma induce_compl_eq_bot_of_compCount_eq_sub {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : Finset V}
    (hcomp : compCount G S = Fintype.card V - S.card) :
    G.induce ((S : Set V)ᶜ) = ⊥ := by
  classical
  let K := G.induce ((S : Set V)ᶜ)
  have hsurj : Function.Surjective K.connectedComponentMk :=
    ConnectedComponent.ind fun x ↦ ⟨x, rfl⟩
  have hcard : Fintype.card ↑((S : Set V)ᶜ) = Fintype.card K.ConnectedComponent := by
    rw [card_compl_coe_finset, ← compCount_eq_fintype_card, hcomp]
  have hinj : Function.Injective K.connectedComponentMk :=
    ((Fintype.bijective_iff_surjective_and_card K.connectedComponentMk).mpr ⟨hsurj, hcard⟩).1
  ext x y
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hadj
  exact K.ne_of_adj hadj (hinj (ConnectedComponent.sound hadj.reachable))

/-- Packages a join cut `S` of cardinality `G.minDegree` whose complement induces `⊥` into the
canonical `Fin G.minDegree`-indexed extremal join form. -/
private lemma extremal_join_of_cut_eq_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hS_card : S.card = G.minDegree)
    (hδ1 : 1 ≤ G.minDegree) (hδ2 : G.minDegree + 2 ≤ Fintype.card V)
    (hadj : ∀ s ∈ S, ∀ u ∉ S, G.Adj s u)
    (hbot : G.induce ((S : Set V)ᶜ) = ⊥)
    (hind :
      2 * (G.minDegree : ℝ) - (Fintype.card V : ℝ) ≤
        (G.induce (S : Set V)).algebraicConnectivity) :
    1 ≤ G.minDegree ∧ G.minDegree + 2 ≤ Fintype.card V ∧
      ∃ H : SimpleGraph (Fin G.minDegree),
        2 * (G.minDegree : ℝ) - (Fintype.card V : ℝ) ≤ H.algebraicConnectivity ∧
        Nonempty (G ≃g H.join (⊥ : SimpleGraph (Fin (Fintype.card V - G.minDegree)))) := by
  classical
  have hcardS : Fintype.card ↑(S : Set V) = Fintype.card (Fin G.minDegree) := by
    simp [hS_card]
  have hcardSc :
      Fintype.card ↑((S : Set V)ᶜ) = Fintype.card (Fin (Fintype.card V - G.minDegree)) := by
    rw [card_compl_coe_finset, hS_card, Fintype.card_fin]
  let eS : ↑(S : Set V) ≃ Fin G.minDegree := Fintype.equivOfCardEq hcardS
  let eSc : ↑((S : Set V)ᶜ) ≃ Fin (Fintype.card V - G.minDegree) := Fintype.equivOfCardEq hcardSc
  let H : SimpleGraph (Fin G.minDegree) := (G.induce (S : Set V)).comap eS.symm
  let isoLeft : G.induce (S : Set V) ≃g H := isoComapSymm (G.induce (S : Set V)) eS
  have hisoRight :
      Nonempty (G.induce ((S : Set V)ᶜ) ≃g
        (⊥ : SimpleGraph (Fin (Fintype.card V - G.minDegree)))) := by
    rw [hbot]
    exact ⟨botIsoOfEquiv eSc⟩
  obtain ⟨isoRight⟩ := hisoRight
  refine ⟨hδ1, hδ2, H, ?_,
    ⟨(joinInduceComplIso hadj).trans (Iso.joinCongr isoLeft isoRight)⟩⟩
  rw [← SimpleGraph.Iso.algebraicConnectivity_eq isoLeft]
  exact hind

/-- Indexing the left factor `H` of the extremal join characterization on `Fin G.minDegree` is
equivalent to quantifying over an arbitrary finite vertex type `W : Type u` of cardinality
`G.minDegree` in any universe `u`. -/
theorem exists_fin_extremal_join_iff_exists_type.{u}
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    (∃ H : SimpleGraph (Fin G.minDegree),
        2 * (G.minDegree : ℝ) - (Fintype.card V : ℝ) ≤ H.algebraicConnectivity ∧
        Nonempty (G ≃g H.join (⊥ : SimpleGraph (Fin (Fintype.card V - G.minDegree))))) ↔
      ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W),
        Fintype.card W = G.minDegree ∧
        2 * (G.minDegree : ℝ) - (Fintype.card V : ℝ) ≤ H.algebraicConnectivity ∧
        Nonempty (G ≃g H.join (⊥ : SimpleGraph (Fin (Fintype.card V - G.minDegree)))) := by
  constructor
  · rintro ⟨H, hH, ⟨e⟩⟩
    let W : Type u := ULift.{u} (Fin G.minDegree)
    let eW : Fin G.minDegree ≃ W := Equiv.ulift.symm
    let HW : SimpleGraph W := H.comap eW.symm
    let isoHW : H ≃g HW := isoComapSymm H eW
    refine ⟨W, inferInstance, HW, by simp [W], ?_,
      ⟨e.trans (Iso.joinCongr isoHW Iso.refl)⟩⟩
    rw [← SimpleGraph.Iso.algebraicConnectivity_eq isoHW]
    exact hH
  · rintro ⟨W, _, HW, hcard, hHW, ⟨e⟩⟩
    let eW : W ≃ Fin G.minDegree := Fintype.equivOfCardEq (hcard.trans (Fintype.card_fin _).symm)
    let H : SimpleGraph (Fin G.minDegree) := HW.comap eW.symm
    let isoH : HW ≃g H := isoComapSymm HW eW
    refine ⟨H, ?_, ⟨e.trans (Iso.joinCongr isoH Iso.refl)⟩⟩
    rw [← SimpleGraph.Iso.algebraicConnectivity_eq isoH]
    exact hHW

/-- Complete spectral, degree, connectivity, and toughness evaluation for any graph `G` isomorphic
to `H.join (⊥ : SimpleGraph W₂)` with `W₁` nonempty, `W₂` nontrivial, and
`2 * |W₁| - |V| ≤ H.algebraicConnectivity`: `G` is connected and non-complete,
`G.minDegree = |W₁|`, `G.algebraicConnectivity = |W₁|`, `G.maxLapEigenvalue = |V|`,
`realToughness G = |W₁| / |W₂|`, and `G` attains both Gu–Haemers bounds with equality. -/
theorem extremal_join_bot_invariants
    {V W₁ W₂ : Type*} [Fintype V] [Fintype W₁] [Fintype W₂] [Nonempty W₁] [Nontrivial W₂]
    {G : SimpleGraph V} [DecidableRel G.Adj] (H : SimpleGraph W₁)
    (hH : 2 * (Fintype.card W₁ : ℝ) - (Fintype.card V : ℝ) ≤ H.algebraicConnectivity)
    (e : G ≃g H.join (⊥ : SimpleGraph W₂)) :
    G.Connected ∧ G ≠ ⊤ ∧
      G.minDegree = Fintype.card W₁ ∧
      G.algebraicConnectivity = (Fintype.card W₁ : ℝ) ∧
      G.maxLapEigenvalue = (Fintype.card V : ℝ) ∧
      realToughness G = (Fintype.card W₁ : ℝ) / (Fintype.card W₂ : ℝ) ∧
      realToughness G =
        G.maxLapEigenvalue * G.algebraicConnectivity /
          ((Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ))) ∧
      realToughness G =
        G.algebraicConnectivity / (G.maxLapEigenvalue - G.algebraicConnectivity) := by
  classical
  have hcardV : Fintype.card V = Fintype.card W₁ + Fintype.card W₂ := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_sum]
  have hW₁_pos : 1 ≤ Fintype.card W₁ := Fintype.card_pos
  have hW₂_two : 2 ≤ Fintype.card W₂ := Fintype.one_lt_card
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdisc_bot : ¬ (⊥ : SimpleGraph W₂).Connected := by
    intro hc
    obtain ⟨a, b, hab⟩ := exists_pair_ne W₂
    obtain ⟨p⟩ := hc a b
    cases p with
    | nil => exact hab rfl
    | cons hadj _ => exact hadj
  obtain ⟨hconn, hne_top, halg, hvconn⟩ :=
    kmns_algebraicConnectivity_and_vertexConnectivity_of_join H (⊥ : SimpleGraph W₂)
      hdisc_bot hH e
  obtain ⟨_, _, hmax, _⟩ :=
    kmns_exists_join_of_algebraicConnectivity_eq_vertexConnectivity hconn hne_top hvconn halg
  have hH_sum :
      2 * (Fintype.card W₁ : ℝ) - (Fintype.card W₁ + Fintype.card W₂ : ℝ) ≤
        H.algebraicConnectivity := by
    have hcast : (Fintype.card W₁ + Fintype.card W₂ : ℝ) = (Fintype.card V : ℝ) := by
      rw [hcardV, Nat.cast_add]
    rwa [hcast]
  have hmin : G.minDegree = Fintype.card W₁ := by
    rw [e.minDegree_eq]
    exact minDegree_join_bot H hH_sum
  let S_inl : Finset (W₁ ⊕ W₂) := Finset.univ.map Function.Embedding.inl
  have hS_card : S_inl.card = Fintype.card W₁ := by simp [S_inl]
  have hS_comp : compCount (H.join (⊥ : SimpleGraph W₂)) S_inl = Fintype.card W₂ :=
    compCount_join_bot_inl H
  have hS_cut : IsDisconnectCut (H.join (⊥ : SimpleGraph W₂)) S_inl := by
    rw [isDisconnectCut_def, hS_comp]
    exact hW₂_two
  have hreal_le : realToughness G ≤ (Fintype.card W₁ : ℝ) / (Fintype.card W₂ : ℝ) := by
    rw [Iso.realToughness_eq e]
    have hle := realToughness_le_of_isDisconnectCut hS_cut
    rwa [hS_card, hS_comp] at hle
  have hsub_eq : (Fintype.card V : ℝ) - (Fintype.card W₁ : ℝ) = (Fintype.card W₂ : ℝ) := by
    rw [hcardV, Nat.cast_add]
    ring
  have hreal_ge : (Fintype.card W₁ : ℝ) / (Fintype.card W₂ : ℝ) ≤ realToughness G := by
    have hge := realToughness_ge_gu_haemers_second hconn hne_top
    rwa [halg, hmax, hsub_eq] at hge
  have hreal : realToughness G = (Fintype.card W₁ : ℝ) / (Fintype.card W₂ : ℝ) :=
    le_antisymm hreal_le hreal_ge
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have heq1 : realToughness G =
      G.maxLapEigenvalue * G.algebraicConnectivity /
        ((Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ))) := by
    rw [hreal, hmax, halg, hmin, hsub_eq, mul_div_mul_left _ _ hn_pos.ne']
  have heq2 : realToughness G =
      G.algebraicConnectivity / (G.maxLapEigenvalue - G.algebraicConnectivity) := by
    rw [hreal, hmax, halg, hsub_eq]
  exact ⟨hconn, hne_top, hmin, halg, hmax, hreal, heq1, heq2⟩

/-! ### 2. Extremal Characterizations of Both Gu–Haemers Toughness Bounds -/

/-- **Extremal characterization of the first Gu–Haemers Laplacian toughness bound (`toughness`
form)**: for every nontrivial connected finite simple graph `G` (including complete graphs where
`G.toughness = ⊤`), equality `G.toughness = ((μ₁ * μ_{n-1} / (|V| * (μ₁ - δ)) : ℝ) : EReal)` holds
if and only if `1 ≤ δ`, `δ + 2 ≤ |V|`, and `G ≃g H.join (⊥ : SimpleGraph (Fin (|V| - δ)))` for some
graph `H` on `Fin δ` satisfying `2 * δ - |V| ≤ H.algebraicConnectivity`. -/
theorem toughness_eq_gu_haemers_first_iff
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) :
    G.toughness =
        ((G.maxLapEigenvalue * G.algebraicConnectivity /
            ((Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ))) : ℝ) : EReal) ↔
      1 ≤ G.minDegree ∧ G.minDegree + 2 ≤ Fintype.card V ∧
        ∃ H : SimpleGraph (Fin G.minDegree),
          2 * (G.minDegree : ℝ) - (Fintype.card V : ℝ) ≤ H.algebraicConnectivity ∧
          Nonempty (G ≃g H.join (⊥ : SimpleGraph (Fin (Fintype.card V - G.minDegree)))) := by
  constructor
  · intro htough
    classical
    obtain ⟨hG, hextr⟩ := eq_gu_haemers_first_imp hconn htough
    obtain ⟨S, hS, hS_eq⟩ := exists_isDisconnectCut_eq_realToughness hG
    obtain ⟨hScard_alg, hvconn, hcomp_indep, hindep_gn⟩ := hextr S hS hS_eq
    obtain ⟨hadj, _, ⟨hS1, hS2⟩, _, hind⟩ :=
      kmns_join_of_algebraicConnectivity_eq_card hconn hS hScard_alg.symm
    obtain ⟨_, _, hmax, _⟩ :=
      kmns_exists_join_of_algebraicConnectivity_eq_vertexConnectivity hconn hG hvconn
        hScard_alg.symm
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcomp_real : (compCount G S : ℝ) = (Fintype.card V : ℝ) - (G.minDegree : ℝ) := by
      rw [hcomp_indep, hindep_gn, hmax, mul_div_cancel_left₀ _ hn_pos.ne']
    have hδ_le_n : G.minDegree ≤ Fintype.card V := by
      obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
      exact (G.minDegree_le_degree v₀).trans (G.degree_lt_card_verts v₀).le
    have hcomp_nat : compCount G S = Fintype.card V - G.minDegree := by
      apply Nat.cast_injective (R := ℝ)
      rw [hcomp_real, Nat.cast_sub hδ_le_n]
    obtain ⟨I, hIS, hI_indep, hI_card, hI_nreach⟩ := exists_transversal_indepSet_compCount G S
    have hbot_G : G ≠ ⊥ := ne_bot_of_connected_nontrivial hconn
    have hI_gn : (I.card : ℝ) =
        (Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ)) / G.maxLapEigenvalue := by
      have hcast : (I.card : ℝ) = (compCount G S : ℝ) := congrArg Nat.cast hI_card
      exact hcast.trans (hcomp_indep.trans hindep_gn)
    have hsemi := (bipartiteCutGraph_semiregular_of_indepSet_card_eq hbot_G hI_indep hI_gn).2
    have hadj_all_I : ∀ w ∉ I, ∀ u ∈ I, G.Adj w u := by
      intro w hwI u huI
      have hdeg_real := hsemi w hwI
      rw [bipartiteCutGraph_degree_of_notMem G I hwI, hmax, ← hcomp_real, ← hI_card] at hdeg_real
      have hcard_inter : (G.neighborFinset w ∩ I).card = I.card := Nat.cast_injective hdeg_real
      have heq_I : G.neighborFinset w ∩ I = I :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcard_inter.ge
      have hu_inter : u ∈ G.neighborFinset w ∩ I := heq_I.symm ▸ huI
      exact (G.mem_neighborFinset w u).mp (Finset.mem_of_mem_inter_left hu_inter)
    have hI_sub_Sc : I ⊆ Sᶜ := fun u huI ↦
      Finset.mem_compl.mpr (Finset.disjoint_left.mp hIS huI)
    have hSc_sub_I : Sᶜ ⊆ I := by
      intro w hwSc
      by_contra hwI
      have hI_two : 1 < I.card := by
        have h2 : 2 ≤ compCount G S := isDisconnectCut_iff.mp hS
        omega
      obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp hI_two
      have hu₁S : u₁ ∈ ((S : Set V)ᶜ) := Finset.mem_compl.mp (hI_sub_Sc hu₁)
      have hu₂S : u₂ ∈ ((S : Set V)ᶜ) := Finset.mem_compl.mp (hI_sub_Sc hu₂)
      have hwS : w ∈ ((S : Set V)ᶜ) := Finset.mem_compl.mp hwSc
      have hadj₁ : (G.induce ((S : Set V)ᶜ)).Adj ⟨u₁, hu₁S⟩ ⟨w, hwS⟩ :=
        (hadj_all_I w hwI u₁ hu₁).symm
      have hadj₂ : (G.induce ((S : Set V)ᶜ)).Adj ⟨w, hwS⟩ ⟨u₂, hu₂S⟩ :=
        hadj_all_I w hwI u₂ hu₂
      exact hI_nreach u₁ hu₁ u₂ hu₂ hu₁₂ hu₁S hu₂S (hadj₁.reachable.trans hadj₂.reachable)
    have hI_eq_Sc : I = Sᶜ := Finset.Subset.antisymm hI_sub_Sc hSc_sub_I
    have hSc_card : (Sᶜ : Finset V).card = Fintype.card V - G.minDegree := by
      rw [← hI_eq_Sc, hI_card, hcomp_nat]
    have hS_card : S.card = G.minDegree := by
      have h1 := Finset.card_compl S
      have h2 := S.card_le_univ
      omega
    have hbot_ind : G.induce ((S : Set V)ᶜ) = ⊥ :=
      induce_compl_eq_bot_of_compCount_eq_sub (by omega)
    exact extremal_join_of_cut_eq_minDegree hS_card (hS_card ▸ hS1) (hS_card ▸ hS2) hadj hbot_ind
      (hS_card ▸ hind)
  · rintro ⟨hδ1, hδ2, H, hH, ⟨e⟩⟩
    have : Nonempty (Fin G.minDegree) := ⟨⟨0, hδ1⟩⟩
    have : Nontrivial (Fin (Fintype.card V - G.minDegree)) :=
      ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
    have hH' :
        2 * (Fintype.card (Fin G.minDegree) : ℝ) - (Fintype.card V : ℝ) ≤
          H.algebraicConnectivity := by
      simpa only [Fintype.card_fin] using hH
    obtain ⟨_, hne_top, _, _, _, _, heq1, _⟩ := extremal_join_bot_invariants H hH' e
    rw [toughness_eq_coe_realToughness hne_top, heq1]

/-- **Extremal characterization of the first Gu–Haemers Laplacian toughness bound (`realToughness`
form)**: for every nontrivial connected non-complete finite simple graph `G`, equality
`realToughness G = μ₁ * μ_{n-1} / (|V| * (μ₁ - δ))` holds if and only if `1 ≤ δ`, `δ + 2 ≤ |V|`,
and `G ≃g H.join (⊥ : SimpleGraph (Fin (|V| - δ)))` for some graph `H` on `Fin δ` satisfying
`2 * δ - |V| ≤ H.algebraicConnectivity`. -/
theorem realToughness_eq_gu_haemers_first_iff
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hG : G ≠ ⊤) :
    realToughness G =
        G.maxLapEigenvalue * G.algebraicConnectivity /
          ((Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ))) ↔
      1 ≤ G.minDegree ∧ G.minDegree + 2 ≤ Fintype.card V ∧
        ∃ H : SimpleGraph (Fin G.minDegree),
          2 * (G.minDegree : ℝ) - (Fintype.card V : ℝ) ≤ H.algebraicConnectivity ∧
          Nonempty (G ≃g H.join (⊥ : SimpleGraph (Fin (Fintype.card V - G.minDegree)))) := by
  rw [← EReal.coe_eq_coe_iff, ← toughness_eq_coe_realToughness hG]
  exact toughness_eq_gu_haemers_first_iff hconn

/-- **Extremal characterization of the second Gu–Haemers Laplacian toughness bound (`realToughness`
form)**: for every nontrivial connected non-complete finite simple graph `G`, equality
`realToughness G = μ_{n-1} / (μ₁ - μ_{n-1})` holds if and only if `1 ≤ δ`, `δ + 2 ≤ |V|`, and
`G ≃g H.join (⊥ : SimpleGraph (Fin (|V| - δ)))` for some graph `H` on `Fin δ` satisfying
`2 * δ - |V| ≤ H.algebraicConnectivity`. -/
theorem realToughness_eq_gu_haemers_second_iff
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hG : G ≠ ⊤) :
    realToughness G =
        G.algebraicConnectivity / (G.maxLapEigenvalue - G.algebraicConnectivity) ↔
      1 ≤ G.minDegree ∧ G.minDegree + 2 ≤ Fintype.card V ∧
        ∃ H : SimpleGraph (Fin G.minDegree),
          2 * (G.minDegree : ℝ) - (Fintype.card V : ℝ) ≤ H.algebraicConnectivity ∧
          Nonempty (G ≃g H.join (⊥ : SimpleGraph (Fin (Fintype.card V - G.minDegree)))) := by
  constructor
  · intro hr
    obtain ⟨S, hS, hS_eq⟩ := exists_isDisconnectCut_eq_realToughness hG
    obtain ⟨hsing, _, halg_eq_min, _, hScard_eq_min⟩ :=
      eq_gu_haemers_second_imp hconn hG hr hS hS_eq
    obtain ⟨hadj, _, ⟨hδ1, hδ2⟩, hind⟩ :=
      kmns_join_of_algebraicConnectivity_eq_vertexConnectivity hconn halg_eq_min hS hScard_eq_min
    have hbot_ind : G.induce ((S : Set V)ᶜ) = ⊥ :=
      induce_compl_eq_bot_of_compCount_eq_sub hsing.symm
    exact extremal_join_of_cut_eq_minDegree hScard_eq_min hδ1 hδ2 hadj hbot_ind hind
  · rintro ⟨hδ1, hδ2, H, hH, ⟨e⟩⟩
    have : Nonempty (Fin G.minDegree) := ⟨⟨0, hδ1⟩⟩
    have : Nontrivial (Fin (Fintype.card V - G.minDegree)) :=
      ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
    have hH' :
        2 * (Fintype.card (Fin G.minDegree) : ℝ) - (Fintype.card V : ℝ) ≤
          H.algebraicConnectivity := by
      simpa only [Fintype.card_fin] using hH
    exact (extremal_join_bot_invariants H hH' e).2.2.2.2.2.2.2

/-- **Extremal characterization of the second Gu–Haemers Laplacian toughness bound (`toughness`
form)**: for every nontrivial connected non-complete finite simple graph `G`, equality
`G.toughness = ((μ_{n-1} / (μ₁ - μ_{n-1}) : ℝ) : EReal)` holds if and only if `1 ≤ δ`,
`δ + 2 ≤ |V|`, and `G ≃g H.join (⊥ : SimpleGraph (Fin (|V| - δ)))` for some graph `H` on `Fin δ`
satisfying `2 * δ - |V| ≤ H.algebraicConnectivity`. -/
theorem toughness_eq_gu_haemers_second_iff
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hG : G ≠ ⊤) :
    G.toughness =
        ((G.algebraicConnectivity /
            (G.maxLapEigenvalue - G.algebraicConnectivity) : ℝ) : EReal) ↔
      1 ≤ G.minDegree ∧ G.minDegree + 2 ≤ Fintype.card V ∧
        ∃ H : SimpleGraph (Fin G.minDegree),
          2 * (G.minDegree : ℝ) - (Fintype.card V : ℝ) ≤ H.algebraicConnectivity ∧
          Nonempty (G ≃g H.join (⊥ : SimpleGraph (Fin (Fintype.card V - G.minDegree)))) := by
  rw [toughness_eq_coe_realToughness hG, EReal.coe_eq_coe_iff]
  exact realToughness_eq_gu_haemers_second_iff hconn hG

/-- For every nontrivial connected non-complete finite simple graph `G`, equality in the first
Gu–Haemers Laplacian toughness bound holds if and only if equality in the second Gu–Haemers
Laplacian toughness bound holds. -/
theorem toughness_eq_gu_haemers_first_iff_second
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hG : G ≠ ⊤) :
    G.toughness =
        ((G.maxLapEigenvalue * G.algebraicConnectivity /
            ((Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ))) : ℝ) : EReal) ↔
      G.toughness =
        ((G.algebraicConnectivity /
            (G.maxLapEigenvalue - G.algebraicConnectivity) : ℝ) : EReal) :=
  (toughness_eq_gu_haemers_first_iff hconn).trans
    (toughness_eq_gu_haemers_second_iff hconn hG).symm

/-- **Combined extremal characterization of both Gu–Haemers Laplacian toughness bounds**: for every
nontrivial connected non-complete finite simple graph `G`, equality in the first Gu–Haemers bound
and equality in the second Gu–Haemers bound are equivalent to each other and to the complete-join
decomposition `G ≃g H.join (⊥ : SimpleGraph (Fin (|V| - δ)))` with `1 ≤ δ`, `δ + 2 ≤ |V|`, and
`2 * δ - |V| ≤ H.algebraicConnectivity`. -/
theorem toughness_eq_gu_haemers_bounds_iff
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hG : G ≠ ⊤) :
    (G.toughness =
        ((G.maxLapEigenvalue * G.algebraicConnectivity /
            ((Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ))) : ℝ) : EReal) ↔
      G.toughness =
        ((G.algebraicConnectivity /
            (G.maxLapEigenvalue - G.algebraicConnectivity) : ℝ) : EReal)) ∧
    (G.toughness =
        ((G.maxLapEigenvalue * G.algebraicConnectivity /
            ((Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ))) : ℝ) : EReal) ↔
      1 ≤ G.minDegree ∧ G.minDegree + 2 ≤ Fintype.card V ∧
        ∃ H : SimpleGraph (Fin G.minDegree),
          2 * (G.minDegree : ℝ) - (Fintype.card V : ℝ) ≤ H.algebraicConnectivity ∧
          Nonempty (G ≃g H.join (⊥ : SimpleGraph (Fin (Fintype.card V - G.minDegree))))) ∧
    (G.toughness =
        ((G.algebraicConnectivity /
            (G.maxLapEigenvalue - G.algebraicConnectivity) : ℝ) : EReal) ↔
      1 ≤ G.minDegree ∧ G.minDegree + 2 ≤ Fintype.card V ∧
        ∃ H : SimpleGraph (Fin G.minDegree),
          2 * (G.minDegree : ℝ) - (Fintype.card V : ℝ) ≤ H.algebraicConnectivity ∧
          Nonempty (G ≃g H.join (⊥ : SimpleGraph (Fin (Fintype.card V - G.minDegree))))) :=
  ⟨toughness_eq_gu_haemers_first_iff_second hconn hG,
    toughness_eq_gu_haemers_first_iff hconn,
    toughness_eq_gu_haemers_second_iff hconn hG⟩

/-! ### 3. Algebraic Connectivity Upper Bound and Extremal Characterizations -/

/-- **Algebraic connectivity upper bound in terms of toughness and Laplacian spectral radius
(`realToughness` form)**: for every nontrivial connected non-complete finite simple graph `G`,
`G.algebraicConnectivity ≤ realToughness G / (realToughness G + 1) * G.maxLapEigenvalue`. -/
theorem algebraicConnectivity_le_realToughness_div_add_one_mul_maxLap
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : G ≠ ⊤) :
    G.algebraicConnectivity ≤
      realToughness G / (realToughness G + 1) * G.maxLapEigenvalue := by
  have hgap_pos : 0 < G.maxLapEigenvalue - G.algebraicConnectivity :=
    sub_pos.mpr (algebraicConnectivity_lt_maxLapEigenvalue hconn hG)
  have hτ_nn : 0 ≤ realToughness G := realToughness_nonneg G
  have hden_pos : 0 < realToughness G + 1 := by linarith
  have hgh := realToughness_ge_gu_haemers_second hconn hG
  have hmul : G.algebraicConnectivity ≤
      realToughness G * (G.maxLapEigenvalue - G.algebraicConnectivity) :=
    (div_le_iff₀ hgap_pos).mp hgh
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  linarith

/-- **Extremal characterization of the algebraic-connectivity upper bound (`realToughness` form)**:
for every nontrivial connected non-complete finite simple graph `G`, equality
`G.algebraicConnectivity = realToughness G / (realToughness G + 1) * G.maxLapEigenvalue` holds if
and only if `1 ≤ δ`, `δ + 2 ≤ |V|`, and `G ≃g H.join (⊥ : SimpleGraph (Fin (|V| - δ)))` for some
graph `H` on `Fin δ` satisfying `2 * δ - |V| ≤ H.algebraicConnectivity`. -/
theorem algebraicConnectivity_eq_realToughness_div_add_one_mul_maxLap_iff
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hG : G ≠ ⊤) :
    G.algebraicConnectivity =
        realToughness G / (realToughness G + 1) * G.maxLapEigenvalue ↔
      1 ≤ G.minDegree ∧ G.minDegree + 2 ≤ Fintype.card V ∧
        ∃ H : SimpleGraph (Fin G.minDegree),
          2 * (G.minDegree : ℝ) - (Fintype.card V : ℝ) ≤ H.algebraicConnectivity ∧
          Nonempty (G ≃g H.join (⊥ : SimpleGraph (Fin (Fintype.card V - G.minDegree)))) := by
  have hgap_pos : 0 < G.maxLapEigenvalue - G.algebraicConnectivity :=
    sub_pos.mpr (algebraicConnectivity_lt_maxLapEigenvalue hconn hG)
  have hτ_nn : 0 ≤ realToughness G := realToughness_nonneg G
  have hden_ne : realToughness G + 1 ≠ 0 := by linarith
  have heq_iff :
      G.algebraicConnectivity =
          realToughness G / (realToughness G + 1) * G.maxLapEigenvalue ↔
        realToughness G =
          G.algebraicConnectivity / (G.maxLapEigenvalue - G.algebraicConnectivity) := by
    rw [div_mul_eq_mul_div, eq_div_iff hden_ne, eq_div_iff hgap_pos.ne']
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact heq_iff.trans (realToughness_eq_gu_haemers_second_iff hconn hG)

/-- **Unconditional algebraic connectivity upper bound (`tauRatio` form)**: for every nontrivial
connected finite simple graph `G` (including complete graphs where `G.toughness = ⊤` and
`tauRatio ⊤ = 1`), `G.algebraicConnectivity ≤ tauRatio G.toughness * G.maxLapEigenvalue`. -/
theorem algebraicConnectivity_le_tauRatio_toughness_mul_maxLap
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.algebraicConnectivity ≤ tauRatio G.toughness * G.maxLapEigenvalue := by
  by_cases hG : G = ⊤
  · subst hG
    rw [toughness_top, tauRatio_top, one_mul]
    exact SimpleGraph.algebraicConnectivity_le_maxLapEigenvalue _
  · rw [toughness_eq_coe_realToughness hG, tauRatio_coe]
    exact algebraicConnectivity_le_realToughness_div_add_one_mul_maxLap hconn hG

/-- On any finite nontrivial vertex type `V`, the complete graph `⊤ : SimpleGraph V` attains
equality in the extended-real algebraic-connectivity bound
`algebraicConnectivity = tauRatio (⊤ : SimpleGraph V).toughness * maxLapEigenvalue`
(both sides equal `|V|`). -/
theorem algebraicConnectivity_eq_tauRatio_toughness_mul_maxLap_top
    {V : Type*} [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).algebraicConnectivity =
      tauRatio (⊤ : SimpleGraph V).toughness * (⊤ : SimpleGraph V).maxLapEigenvalue := by
  have halg : (⊤ : SimpleGraph V).algebraicConnectivity = (Fintype.card V : ℝ) :=
    SimpleGraph.algebraicConnectivity_top
  have hmax : (⊤ : SimpleGraph V).maxLapEigenvalue = (Fintype.card V : ℝ) :=
    le_antisymm (SimpleGraph.maxLapEigenvalue_le_card _)
      (halg.symm.trans_le (SimpleGraph.algebraicConnectivity_le_maxLapEigenvalue _))
  rw [toughness_top, tauRatio_top, one_mul, halg, hmax]

/-- **Unconditional equality characterization of the algebraic-connectivity bound (`tauRatio`
form)**: for every nontrivial connected finite simple graph `G`,
`G.algebraicConnectivity = tauRatio G.toughness * G.maxLapEigenvalue` holds if and only if either
`G = ⊤` or `1 ≤ δ`, `δ + 2 ≤ |V|`, and `G ≃g H.join (⊥ : SimpleGraph (Fin (|V| - δ)))` for some
graph `H` on `Fin δ` satisfying `2 * δ - |V| ≤ H.algebraicConnectivity`. -/
theorem algebraicConnectivity_eq_tauRatio_toughness_mul_maxLap_iff
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) :
    G.algebraicConnectivity = tauRatio G.toughness * G.maxLapEigenvalue ↔
      G = ⊤ ∨
        (1 ≤ G.minDegree ∧ G.minDegree + 2 ≤ Fintype.card V ∧
          ∃ H : SimpleGraph (Fin G.minDegree),
            2 * (G.minDegree : ℝ) - (Fintype.card V : ℝ) ≤ H.algebraicConnectivity ∧
            Nonempty (G ≃g H.join (⊥ : SimpleGraph (Fin (Fintype.card V - G.minDegree))))) := by
  by_cases hG : G = ⊤
  · subst hG
    exact ⟨fun _ ↦ Or.inl rfl,
      fun _ ↦ algebraicConnectivity_eq_tauRatio_toughness_mul_maxLap_top⟩
  · rw [toughness_eq_coe_realToughness hG, tauRatio_coe,
      algebraicConnectivity_eq_realToughness_div_add_one_mul_maxLap_iff hconn hG]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hG⟩

/-! ### 4. Concrete Non-Degenerate Extremal Witnesses -/

/-- **Extremal witness for `δ = 1` (`K₁ ∨ 2K₁` on `3` vertices)**: the `3`-vertex star graph
`(⊥ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin 2))` is connected and non-complete with
`minDegree = 1`, `algebraicConnectivity = 1`, `maxLapEigenvalue = 3`, and `realToughness = 1 / 2`,
attaining simultaneous equality in both Gu–Haemers Laplacian toughness bounds and in the
algebraic-connectivity upper bound. -/
theorem starGraph_fin_one_fin_two_extremal_witness :
    let S₃ : SimpleGraph (Fin 1 ⊕ Fin 2) :=
      (⊥ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin 2))
    S₃.Connected ∧ S₃ ≠ ⊤ ∧
      S₃.minDegree = 1 ∧ S₃.algebraicConnectivity = 1 ∧ S₃.maxLapEigenvalue = 3 ∧
      realToughness S₃ = 1 / 2 ∧ S₃.toughness = ((1 / 2 : ℝ) : EReal) ∧
      S₃.toughness =
        ((S₃.maxLapEigenvalue * S₃.algebraicConnectivity /
            ((Fintype.card (Fin 1 ⊕ Fin 2) : ℝ) *
              (S₃.maxLapEigenvalue - (S₃.minDegree : ℝ))) : ℝ) : EReal) ∧
      S₃.toughness =
        ((S₃.algebraicConnectivity /
            (S₃.maxLapEigenvalue - S₃.algebraicConnectivity) : ℝ) : EReal) ∧
      S₃.algebraicConnectivity =
        realToughness S₃ / (realToughness S₃ + 1) * S₃.maxLapEigenvalue ∧
      S₃.algebraicConnectivity = tauRatio S₃.toughness * S₃.maxLapEigenvalue := by
  intro S₃
  have hH :
      2 * (Fintype.card (Fin 1) : ℝ) - (Fintype.card (Fin 1 ⊕ Fin 2) : ℝ) ≤
        (⊥ : SimpleGraph (Fin 1)).algebraicConnectivity := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    push_cast
    linarith [SimpleGraph.algebraicConnectivity_nonneg (⊥ : SimpleGraph (Fin 1))]
  obtain ⟨hconn, hne_top, hmin, halg, hmax, hreal, heq1, heq2⟩ :=
    extremal_join_bot_invariants (⊥ : SimpleGraph (Fin 1)) hH (Iso.refl : S₃ ≃g _)
  have hmin1 : S₃.minDegree = 1 := by simpa using hmin
  have halg1 : S₃.algebraicConnectivity = 1 := by simpa using halg
  have hmax3 : S₃.maxLapEigenvalue = 3 := by
    rw [hmax, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; norm_num
  have hreal_half : realToughness S₃ = 1 / 2 := by
    rw [hreal, Fintype.card_fin, Fintype.card_fin]; norm_num
  have htough : S₃.toughness = ((1 / 2 : ℝ) : EReal) := by
    rw [toughness_eq_coe_realToughness hne_top, hreal_half]
  have hcor_real : S₃.algebraicConnectivity =
      realToughness S₃ / (realToughness S₃ + 1) * S₃.maxLapEigenvalue := by
    rw [halg1, hreal_half, hmax3]; norm_num
  have hcor_tau : S₃.algebraicConnectivity = tauRatio S₃.toughness * S₃.maxLapEigenvalue := by
    rw [toughness_eq_coe_realToughness hne_top, tauRatio_coe]; exact hcor_real
  exact ⟨hconn, hne_top, hmin1, halg1, hmax3, hreal_half, htough,
    by rw [toughness_eq_coe_realToughness hne_top, heq1],
    by rw [toughness_eq_coe_realToughness hne_top, heq2], hcor_real, hcor_tau⟩

/-- **Extremal witness for `δ = 2` (`K₂ ∨ 2K₁` on `4` vertices)**: the `4`-vertex split graph
`(⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2))` is connected and non-complete with
`minDegree = 2`, `algebraicConnectivity = 2`, `maxLapEigenvalue = 4`, and `realToughness = 1`,
attaining simultaneous equality in both Gu–Haemers Laplacian toughness bounds and in the
algebraic-connectivity upper bound. -/
theorem splitGraph_fin_two_fin_two_extremal_witness :
    let K : SimpleGraph (Fin 2 ⊕ Fin 2) :=
      (⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2))
    K.Connected ∧ K ≠ ⊤ ∧
      K.minDegree = 2 ∧ K.algebraicConnectivity = 2 ∧ K.maxLapEigenvalue = 4 ∧
      realToughness K = 1 ∧ K.toughness = 1 ∧
      K.toughness =
        ((K.maxLapEigenvalue * K.algebraicConnectivity /
            ((Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) *
              (K.maxLapEigenvalue - (K.minDegree : ℝ))) : ℝ) : EReal) ∧
      K.toughness =
        ((K.algebraicConnectivity /
            (K.maxLapEigenvalue - K.algebraicConnectivity) : ℝ) : EReal) ∧
      K.algebraicConnectivity =
        realToughness K / (realToughness K + 1) * K.maxLapEigenvalue ∧
      K.algebraicConnectivity = tauRatio K.toughness * K.maxLapEigenvalue := by
  intro K
  have hH :
      2 * (Fintype.card (Fin 2) : ℝ) - (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) ≤
        (⊤ : SimpleGraph (Fin 2)).algebraicConnectivity := by
    rw [SimpleGraph.algebraicConnectivity_top_fin_two, Fintype.card_sum, Fintype.card_fin]
    norm_num
  obtain ⟨hconn, hne_top, hmin, halg, hmax, hreal, heq1, heq2⟩ :=
    extremal_join_bot_invariants (⊤ : SimpleGraph (Fin 2)) hH (Iso.refl : K ≃g _)
  have hmin2 : K.minDegree = 2 := by simpa using hmin
  have halg2 : K.algebraicConnectivity = 2 := by simpa using halg
  have hmax4 : K.maxLapEigenvalue = 4 := by
    rw [hmax, Fintype.card_sum, Fintype.card_fin]; norm_num
  have hreal1 : realToughness K = 1 := by rw [hreal, Fintype.card_fin]; norm_num
  have htough1 : K.toughness = 1 := by
    rw [toughness_eq_coe_realToughness hne_top, hreal1, EReal.coe_one]
  have hcor_real : K.algebraicConnectivity =
      realToughness K / (realToughness K + 1) * K.maxLapEigenvalue := by
    rw [halg2, hreal1, hmax4]; norm_num
  have hcor_tau : K.algebraicConnectivity = tauRatio K.toughness * K.maxLapEigenvalue := by
    rw [toughness_eq_coe_realToughness hne_top, tauRatio_coe]; exact hcor_real
  exact ⟨hconn, hne_top, hmin2, halg2, hmax4, hreal1, htough1,
    by rw [toughness_eq_coe_realToughness hne_top, heq1],
    by rw [toughness_eq_coe_realToughness hne_top, heq2], hcor_real, hcor_tau⟩

/-- **Extremal witness for `δ = 2` with disconnected left factor (`2K₁ ∨ 3K₁ = K_{2,3}` on `5`
vertices)**: the complete bipartite graph
`(⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 3))` has disconnected left factor `H = 2K₁`
satisfying `2 * 2 - 5 = -1 ≤ 0 = H.algebraicConnectivity`, and simultaneously attains equality in
both Gu–Haemers Laplacian toughness bounds and in the algebraic-connectivity upper bound with
`realToughness = 2 / 3`. -/
theorem completeBipartite_fin_two_fin_three_extremal_witness :
    let B : SimpleGraph (Fin 2 ⊕ Fin 3) :=
      (⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 3))
    B.Connected ∧ B ≠ ⊤ ∧ ¬ (⊥ : SimpleGraph (Fin 2)).Connected ∧
      B.minDegree = 2 ∧ B.algebraicConnectivity = 2 ∧ B.maxLapEigenvalue = 5 ∧
      realToughness B = 2 / 3 ∧ B.toughness = ((2 / 3 : ℝ) : EReal) ∧
      B.toughness =
        ((B.maxLapEigenvalue * B.algebraicConnectivity /
            ((Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) *
              (B.maxLapEigenvalue - (B.minDegree : ℝ))) : ℝ) : EReal) ∧
      B.toughness =
        ((B.algebraicConnectivity /
            (B.maxLapEigenvalue - B.algebraicConnectivity) : ℝ) : EReal) ∧
      B.algebraicConnectivity =
        realToughness B / (realToughness B + 1) * B.maxLapEigenvalue ∧
      B.algebraicConnectivity = tauRatio B.toughness * B.maxLapEigenvalue := by
  intro B
  have hdisc_H : ¬ (⊥ : SimpleGraph (Fin 2)).Connected := fun hc ↦ by
    obtain ⟨p⟩ := hc 0 1; cases p with | cons hadj _ => exact hadj
  have hH :
      2 * (Fintype.card (Fin 2) : ℝ) - (Fintype.card (Fin 2 ⊕ Fin 3) : ℝ) ≤
        (⊥ : SimpleGraph (Fin 2)).algebraicConnectivity := by
    rw [algebraicConnectivity_eq_zero_of_not_connected hdisc_H, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
    norm_num
  obtain ⟨hconn, hne_top, hmin, halg, hmax, hreal, heq1, heq2⟩ :=
    extremal_join_bot_invariants (⊥ : SimpleGraph (Fin 2)) hH (Iso.refl : B ≃g _)
  have hmin2 : B.minDegree = 2 := by simpa using hmin
  have halg2 : B.algebraicConnectivity = 2 := by simpa using halg
  have hmax5 : B.maxLapEigenvalue = 5 := by
    rw [hmax, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; norm_num
  have hreal_val : realToughness B = 2 / 3 := by
    rw [hreal, Fintype.card_fin, Fintype.card_fin]; norm_num
  have htough : B.toughness = ((2 / 3 : ℝ) : EReal) := by
    rw [toughness_eq_coe_realToughness hne_top, hreal_val]
  have hcor_real : B.algebraicConnectivity =
      realToughness B / (realToughness B + 1) * B.maxLapEigenvalue := by
    rw [halg2, hreal_val, hmax5]; norm_num
  have hcor_tau : B.algebraicConnectivity = tauRatio B.toughness * B.maxLapEigenvalue := by
    rw [toughness_eq_coe_realToughness hne_top, tauRatio_coe]; exact hcor_real
  exact ⟨hconn, hne_top, hdisc_H, hmin2, halg2, hmax5, hreal_val, htough,
    by rw [toughness_eq_coe_realToughness hne_top, heq1],
    by rw [toughness_eq_coe_realToughness hne_top, heq2], hcor_real, hcor_tau⟩

end Papers.arxiv_2301_02981
