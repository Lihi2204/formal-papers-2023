module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Qinshuang Wei, Zhenyu Gao, John-Paul Clarke, and Ufuk Topcu,
   "Risk-aware Urban Air Mobility Network Design with Overflow Redundancy",
   arXiv:2306.05581 (v1), https://arxiv.org/abs/2306.05581.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, statements, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2306_05581.MatrixAndGraph

/-!
# Risk-Aware Urban Air Mobility Network Model

Formalization of the risk-aware original air transportation network model, disturbance
assumptions, and momentary network realizations from Section 3.1 of Wei, Gao, Clarke, and Topcu
(`arXiv:2306.05581v1`). Matrix notation, directed graph incidence matrices, and demand indicators
live in `Papers.arxiv_2306_05581.MatrixAndGraph`.

## Main declarations

- **Risk-aware network and disturbance model**: `Papers.arxiv_2306_05581.OriginalNetwork`,
  `Papers.arxiv_2306_05581.elemDisProbE`, `Papers.arxiv_2306_05581.elemDisProbV`,
  `Papers.arxiv_2306_05581.undisturbedElemProbE`,
  `Papers.arxiv_2306_05581.undisturbedElemProbV`,
  `Papers.arxiv_2306_05581.undisturbedNetProb`,
  `Papers.arxiv_2306_05581.IsValidDisturbedNetwork`,
  `Papers.arxiv_2306_05581.sum_elemDisProb_eq_probDis`,
  `Papers.arxiv_2306_05581.undisturbedNetProb_nonneg`,
  `Papers.arxiv_2306_05581.elemDisProbE_nonneg`,
  `Papers.arxiv_2306_05581.elemDisProbV_nonneg`,
  `Papers.arxiv_2306_05581.elemDisProbE_le_probDis`,
  `Papers.arxiv_2306_05581.elemDisProbV_le_probDis`,
  `Papers.arxiv_2306_05581.probE_le_probDis`,
  `Papers.arxiv_2306_05581.probV_le_probDis`,
  `Papers.arxiv_2306_05581.undisturbedElemProbE_nonneg`,
  `Papers.arxiv_2306_05581.undisturbedElemProbV_nonneg`.
- **Momentary networks and scenarios**: `Papers.arxiv_2306_05581.MomentaryNetwork`,
  `Papers.arxiv_2306_05581.Scenario`, `Papers.arxiv_2306_05581.Scenario.toSum`,
  `Papers.arxiv_2306_05581.sum_scenario`,
  `Papers.arxiv_2306_05581.OriginalNetwork.disturbedCapE`,
  `Papers.arxiv_2306_05581.OriginalNetwork.disturbedCapV`,
  `Papers.arxiv_2306_05581.OriginalNetwork.moment`,
  `Papers.arxiv_2306_05581.OriginalNetwork.moment_capE_nonneg`,
  `Papers.arxiv_2306_05581.OriginalNetwork.moment_capV_nonneg`.

## Source correspondence

Corresponds to `main_TRB.tex` (Section 3.1):

- `\label{sec:original_model}`, `\label{def:network_ori}`:
  `OriginalNetwork`, `elemDisProbE`, `elemDisProbV`, `undisturbedElemProbE`,
  `undisturbedElemProbV`, `undisturbedNetProb`, `IsValidDisturbedNetwork`, `probE_le_probDis`,
  `probV_le_probDis`.
- `\label{def:moment_ATN}`: `MomentaryNetwork`, `Scenario`, `Scenario.toSum`, `sum_scenario`,
  `OriginalNetwork.disturbedCapE`, `OriginalNetwork.disturbedCapV`, `OriginalNetwork.moment`,
  `OriginalNetwork.moment_capE_nonneg`, `OriginalNetwork.moment_capV_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_05581

/-! ### Risk-aware original network and disturbance model -/

section OriginalNetworkModel

/-- A risk-aware air transportation network `\mathcal{N} = (\mathcal{G}, P_{\mathrm{dis}},
C^{\mathcal{E}}, C^{\mathcal{V}}, P^{\mathcal{E}}, P^{\mathcal{V}})` paired with its
O-D demand set `S`. -/
@[ext]
structure OriginalNetwork (N_V N_E N_S : ℕ) where
  /-- The underlying directed graph `\mathcal{G} = (\mathcal{V}, \mathcal{E})`. -/
  graph : DirectedMultigraph (Fin N_V) (Fin N_E)
  /-- The O-D travel demands `S`. -/
  demands : DemandSet N_V N_S
  /-- Undisturbed link capacities `C_{e_i}`. -/
  capE : Fin N_E → ℝ
  /-- Undisturbed node capacities `C_{v_j}`. -/
  capV : Fin N_V → ℝ
  /-- Overall network disturbance probability `P_{\mathrm{dis}}`. -/
  probDis : ℝ
  /-- Number `k_{e_i}` of disturbed capacity levels for each link `i`. -/
  kE : Fin N_E → ℕ
  /-- Disturbed capacity values `c_{e_i, k}` for link `i` (`0`-indexed over `Fin (kE i)`). -/
  distCapE : ∀ i, Fin (kE i) → ℝ
  /-- Disturbance probabilities `p_{e_i, k}` for link `i` and level `k`. -/
  probE : ∀ i, Fin (kE i) → ℝ
  /-- Number `k_{v_j}` of disturbed capacity levels for each node `j`. -/
  kV : Fin N_V → ℕ
  /-- Disturbed capacity values `c_{v_j, k}` for node `j` (`0`-indexed over `Fin (kV j)`). -/
  distCapV : ∀ j, Fin (kV j) → ℝ
  /-- Disturbance probabilities `p_{v_j, k}` for node `j` and level `k`. -/
  probV : ∀ j, Fin (kV j) → ℝ

/-- Total probability `P^{e_i}_{\mathrm{dis}} = \sum_{k} p_{e_i, k}` that link `i` is
disturbed. -/
def elemDisProbE {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S) (i : Fin N_E) : ℝ :=
  ∑ k : Fin (N.kE i), N.probE i k

lemma elemDisProbE_def {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S) (i : Fin N_E) :
    elemDisProbE N i = ∑ k : Fin (N.kE i), N.probE i k := rfl

/-- Total probability `P^{v_j}_{\mathrm{dis}} = \sum_{k} p_{v_j, k}` that node `j` is
disturbed. -/
def elemDisProbV {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S) (j : Fin N_V) : ℝ :=
  ∑ k : Fin (N.kV j), N.probV j k

lemma elemDisProbV_def {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S) (j : Fin N_V) :
    elemDisProbV N j = ∑ k : Fin (N.kV j), N.probV j k := rfl

/-- Marginal probability `p_{e_i, 0} = 1 - P^{e_i}_{\mathrm{dis}}` that link `i` is
undisturbed. -/
def undisturbedElemProbE {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S) (i : Fin N_E) : ℝ :=
  1 - elemDisProbE N i

lemma undisturbedElemProbE_def {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S) (i : Fin N_E) :
    undisturbedElemProbE N i = 1 - elemDisProbE N i := rfl

/-- Marginal probability `p_{v_j, 0} = 1 - P^{v_j}_{\mathrm{dis}}` that node `j` is
undisturbed. -/
def undisturbedElemProbV {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S) (j : Fin N_V) : ℝ :=
  1 - elemDisProbV N j

lemma undisturbedElemProbV_def {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S) (j : Fin N_V) :
    undisturbedElemProbV N j = 1 - elemDisProbV N j := rfl

/-- Probability `1 - P_{\mathrm{dis}}` that the entire network is undisturbed. -/
def undisturbedNetProb {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S) : ℝ :=
  1 - N.probDis

lemma undisturbedNetProb_def {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S) :
    undisturbedNetProb N = 1 - N.probDis := rfl

/-- Validity predicate encoding the standing network hypotheses and disturbance assumptions
for an `OriginalNetwork`. -/
def IsValidDisturbedNetwork {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S) : Prop :=
  N.graph.IsLoopless ∧ N.demands.IsDistinct ∧ (0 ≤ N.probDis ∧ N.probDis ≤ 1) ∧
    (∀ i, 0 < N.capE i) ∧ (∀ j, 0 < N.capV j) ∧ (∀ i, 0 < N.kE i) ∧ (∀ j, 0 < N.kV j) ∧
    (∀ i (k : Fin (N.kE i)), 0 ≤ N.distCapE i k) ∧
    (∀ i (k : Fin (N.kE i)), N.distCapE i k < N.capE i) ∧ (∀ i, StrictAnti (N.distCapE i)) ∧
    (∀ j (k : Fin (N.kV j)), 0 ≤ N.distCapV j k) ∧
    (∀ j (k : Fin (N.kV j)), N.distCapV j k < N.capV j) ∧ (∀ j, StrictAnti (N.distCapV j)) ∧
    (∀ i (k : Fin (N.kE i)), 0 ≤ N.probE i k) ∧ (∀ j (k : Fin (N.kV j)), 0 ≤ N.probV j k) ∧
    ∑ i, ∑ k : Fin (N.kE i), N.probE i k + ∑ j, ∑ k : Fin (N.kV j), N.probV j k = N.probDis

lemma isValidDisturbedNetwork_def {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S) :
    IsValidDisturbedNetwork N =
      (N.graph.IsLoopless ∧ N.demands.IsDistinct ∧ (0 ≤ N.probDis ∧ N.probDis ≤ 1) ∧
        (∀ i, 0 < N.capE i) ∧ (∀ j, 0 < N.capV j) ∧ (∀ i, 0 < N.kE i) ∧ (∀ j, 0 < N.kV j) ∧
        (∀ i (k : Fin (N.kE i)), 0 ≤ N.distCapE i k) ∧
        (∀ i (k : Fin (N.kE i)), N.distCapE i k < N.capE i) ∧ (∀ i, StrictAnti (N.distCapE i)) ∧
        (∀ j (k : Fin (N.kV j)), 0 ≤ N.distCapV j k) ∧
        (∀ j (k : Fin (N.kV j)), N.distCapV j k < N.capV j) ∧ (∀ j, StrictAnti (N.distCapV j)) ∧
        (∀ i (k : Fin (N.kE i)), 0 ≤ N.probE i k) ∧ (∀ j (k : Fin (N.kV j)), 0 ≤ N.probV j k) ∧
        ∑ i, ∑ k : Fin (N.kE i), N.probE i k + ∑ j, ∑ k : Fin (N.kV j), N.probV j k = N.probDis) :=
  rfl

lemma isValidDisturbedNetwork_iff {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S) :
    IsValidDisturbedNetwork N ↔
      N.graph.IsLoopless ∧ N.demands.IsDistinct ∧ (0 ≤ N.probDis ∧ N.probDis ≤ 1) ∧
        (∀ i, 0 < N.capE i) ∧ (∀ j, 0 < N.capV j) ∧ (∀ i, 0 < N.kE i) ∧ (∀ j, 0 < N.kV j) ∧
        (∀ i (k : Fin (N.kE i)), 0 ≤ N.distCapE i k) ∧
        (∀ i (k : Fin (N.kE i)), N.distCapE i k < N.capE i) ∧ (∀ i, StrictAnti (N.distCapE i)) ∧
        (∀ j (k : Fin (N.kV j)), 0 ≤ N.distCapV j k) ∧
        (∀ j (k : Fin (N.kV j)), N.distCapV j k < N.capV j) ∧ (∀ j, StrictAnti (N.distCapV j)) ∧
        (∀ i (k : Fin (N.kE i)), 0 ≤ N.probE i k) ∧ (∀ j (k : Fin (N.kV j)), 0 ≤ N.probV j k) ∧
        ∑ i, ∑ k : Fin (N.kE i), N.probE i k + ∑ j, ∑ k : Fin (N.kV j), N.probV j k = N.probDis :=
  Iff.rfl

section Projections
variable {N_V N_E N_S : ℕ} {N : OriginalNetwork N_V N_E N_S}
lemma IsValidDisturbedNetwork.noSelfLoops (hN : IsValidDisturbedNetwork N) :
    N.graph.IsLoopless := hN.1
lemma IsValidDisturbedNetwork.isDistinct (hN : IsValidDisturbedNetwork N) :
    N.demands.IsDistinct := hN.2.1
lemma IsValidDisturbedNetwork.probDis_nonneg (hN : IsValidDisturbedNetwork N) :
    0 ≤ N.probDis := hN.2.2.1.1
lemma IsValidDisturbedNetwork.probDis_le_one (hN : IsValidDisturbedNetwork N) :
    N.probDis ≤ 1 := hN.2.2.1.2
lemma IsValidDisturbedNetwork.capE_pos (hN : IsValidDisturbedNetwork N) (i : Fin N_E) :
    0 < N.capE i := hN.2.2.2.1 i
lemma IsValidDisturbedNetwork.capV_pos (hN : IsValidDisturbedNetwork N) (j : Fin N_V) :
    0 < N.capV j := hN.2.2.2.2.1 j
lemma IsValidDisturbedNetwork.kE_pos (hN : IsValidDisturbedNetwork N) (i : Fin N_E) :
    0 < N.kE i := hN.2.2.2.2.2.1 i
lemma IsValidDisturbedNetwork.kV_pos (hN : IsValidDisturbedNetwork N) (j : Fin N_V) :
    0 < N.kV j := hN.2.2.2.2.2.2.1 j
lemma IsValidDisturbedNetwork.distCapE_nonneg (hN : IsValidDisturbedNetwork N)
    (i : Fin N_E) (k : Fin (N.kE i)) : 0 ≤ N.distCapE i k := hN.2.2.2.2.2.2.2.1 i k
lemma IsValidDisturbedNetwork.distCapE_lt_capE (hN : IsValidDisturbedNetwork N)
    (i : Fin N_E) (k : Fin (N.kE i)) : N.distCapE i k < N.capE i := hN.2.2.2.2.2.2.2.2.1 i k
lemma IsValidDisturbedNetwork.distCapE_strictAnti (hN : IsValidDisturbedNetwork N)
    (i : Fin N_E) : StrictAnti (N.distCapE i) := hN.2.2.2.2.2.2.2.2.2.1 i
lemma IsValidDisturbedNetwork.distCapV_nonneg (hN : IsValidDisturbedNetwork N)
    (j : Fin N_V) (k : Fin (N.kV j)) : 0 ≤ N.distCapV j k := hN.2.2.2.2.2.2.2.2.2.2.1 j k
lemma IsValidDisturbedNetwork.distCapV_lt_capV (hN : IsValidDisturbedNetwork N)
    (j : Fin N_V) (k : Fin (N.kV j)) : N.distCapV j k < N.capV j :=
  hN.2.2.2.2.2.2.2.2.2.2.2.1 j k
lemma IsValidDisturbedNetwork.distCapV_strictAnti (hN : IsValidDisturbedNetwork N)
    (j : Fin N_V) : StrictAnti (N.distCapV j) := hN.2.2.2.2.2.2.2.2.2.2.2.2.1 j
lemma IsValidDisturbedNetwork.probE_nonneg (hN : IsValidDisturbedNetwork N)
    (i : Fin N_E) (k : Fin (N.kE i)) : 0 ≤ N.probE i k :=
  hN.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i k
lemma IsValidDisturbedNetwork.probV_nonneg (hN : IsValidDisturbedNetwork N)
    (j : Fin N_V) (k : Fin (N.kV j)) : 0 ≤ N.probV j k :=
  hN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j k
lemma IsValidDisturbedNetwork.sum_prob_eq_probDis (hN : IsValidDisturbedNetwork N) :
    ∑ i, ∑ k : Fin (N.kE i), N.probE i k + ∑ j, ∑ k : Fin (N.kV j), N.probV j k = N.probDis :=
  hN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
end Projections

/-- The sum of all element disturbance probabilities `P^{ev}_{\mathrm{dis}}` across links and
nodes equals `P_{\mathrm{dis}}`. -/
theorem sum_elemDisProb_eq_probDis {N_V N_E N_S : ℕ} {N : OriginalNetwork N_V N_E N_S}
    (hN : IsValidDisturbedNetwork N) :
    ∑ i, elemDisProbE N i + ∑ j, elemDisProbV N j = N.probDis :=
  hN.sum_prob_eq_probDis

/-- The probability `undisturbedNetProb N = 1 - N.probDis` is nonnegative. -/
theorem undisturbedNetProb_nonneg {N_V N_E N_S : ℕ} {N : OriginalNetwork N_V N_E N_S}
    (hN : IsValidDisturbedNetwork N) :
    0 ≤ undisturbedNetProb N :=
  sub_nonneg.mpr hN.probDis_le_one

/-- Each link disturbance probability `P^{e_i}_{\mathrm{dis}}` is nonnegative. -/
theorem elemDisProbE_nonneg {N_V N_E N_S : ℕ} {N : OriginalNetwork N_V N_E N_S}
    (hN : IsValidDisturbedNetwork N) (i : Fin N_E) :
    0 ≤ elemDisProbE N i :=
  Finset.sum_nonneg fun k _ ↦ hN.probE_nonneg i k

/-- Each node disturbance probability `P^{v_j}_{\mathrm{dis}}` is nonnegative. -/
theorem elemDisProbV_nonneg {N_V N_E N_S : ℕ} {N : OriginalNetwork N_V N_E N_S}
    (hN : IsValidDisturbedNetwork N) (j : Fin N_V) :
    0 ≤ elemDisProbV N j :=
  Finset.sum_nonneg fun k _ ↦ hN.probV_nonneg j k

/-- Each link disturbance probability `P^{e_i}_{\mathrm{dis}}` is at most `N.probDis`. -/
theorem elemDisProbE_le_probDis {N_V N_E N_S : ℕ} {N : OriginalNetwork N_V N_E N_S}
    (hN : IsValidDisturbedNetwork N) (i : Fin N_E) :
    elemDisProbE N i ≤ N.probDis := by
  have h1 : elemDisProbE N i ≤ ∑ l, elemDisProbE N l :=
    Finset.single_le_sum (fun l _ ↦ elemDisProbE_nonneg hN l) (Finset.mem_univ i)
  have h2 : 0 ≤ ∑ j, elemDisProbV N j :=
    Finset.sum_nonneg fun j _ ↦ elemDisProbV_nonneg hN j
  linarith [sum_elemDisProb_eq_probDis hN]

/-- Each node disturbance probability `P^{v_j}_{\mathrm{dis}}` is at most `N.probDis`. -/
theorem elemDisProbV_le_probDis {N_V N_E N_S : ℕ} {N : OriginalNetwork N_V N_E N_S}
    (hN : IsValidDisturbedNetwork N) (j : Fin N_V) :
    elemDisProbV N j ≤ N.probDis := by
  have h1 : elemDisProbV N j ≤ ∑ l, elemDisProbV N l :=
    Finset.single_le_sum (fun l _ ↦ elemDisProbV_nonneg hN l) (Finset.mem_univ j)
  have h2 : 0 ≤ ∑ i, elemDisProbE N i :=
    Finset.sum_nonneg fun i _ ↦ elemDisProbE_nonneg hN i
  linarith [sum_elemDisProb_eq_probDis hN]

/-- Each link disturbance probability `p_{e_i, k}` is at most `N.probDis`. -/
theorem probE_le_probDis {N_V N_E N_S : ℕ} {N : OriginalNetwork N_V N_E N_S}
    (hN : IsValidDisturbedNetwork N) (i : Fin N_E) (k : Fin (N.kE i)) :
    N.probE i k ≤ N.probDis := by
  have hle : N.probE i k ≤ elemDisProbE N i :=
    Finset.single_le_sum (fun k' _ ↦ hN.probE_nonneg i k') (Finset.mem_univ k)
  exact hle.trans (elemDisProbE_le_probDis hN i)

/-- Each node disturbance probability `p_{v_j, k}` is at most `N.probDis`. -/
theorem probV_le_probDis {N_V N_E N_S : ℕ} {N : OriginalNetwork N_V N_E N_S}
    (hN : IsValidDisturbedNetwork N) (j : Fin N_V) (k : Fin (N.kV j)) :
    N.probV j k ≤ N.probDis := by
  have hle : N.probV j k ≤ elemDisProbV N j :=
    Finset.single_le_sum (fun k' _ ↦ hN.probV_nonneg j k') (Finset.mem_univ k)
  exact hle.trans (elemDisProbV_le_probDis hN j)

/-- The undisturbed probability `1 - P^{e_i}_{\mathrm{dis}}` of each link `i` is nonnegative. -/
theorem undisturbedElemProbE_nonneg {N_V N_E N_S : ℕ} {N : OriginalNetwork N_V N_E N_S}
    (hN : IsValidDisturbedNetwork N) (i : Fin N_E) :
    0 ≤ undisturbedElemProbE N i := by
  rw [undisturbedElemProbE_def, sub_nonneg]
  exact (elemDisProbE_le_probDis hN i).trans hN.probDis_le_one

/-- The undisturbed probability `1 - P^{v_j}_{\mathrm{dis}}` of each node `j` is nonnegative. -/
theorem undisturbedElemProbV_nonneg {N_V N_E N_S : ℕ} {N : OriginalNetwork N_V N_E N_S}
    (hN : IsValidDisturbedNetwork N) (j : Fin N_V) :
    0 ≤ undisturbedElemProbV N j := by
  rw [undisturbedElemProbV_def, sub_nonneg]
  exact (elemDisProbV_le_probDis hN j).trans hN.probDis_le_one

end OriginalNetworkModel

/-! ### Momentary networks and disturbance scenarios -/

section MomentaryModel

/-- A momentary air transportation network `\mathcal{N}^M = (\mathcal{G}, \vec{C}_1, \vec{C}_2)`
with directed graph `graph`, link capacities `capE`, and node capacities `capV`. -/
@[ext]
structure MomentaryNetwork (N_V N_E : ℕ) where
  /-- The underlying directed graph `\mathcal{G}`. -/
  graph : DirectedMultigraph (Fin N_V) (Fin N_E)
  /-- The link capacity vector `\vec{C}_1 \in \mathbb{R}^{N_E}`. -/
  capE : Fin N_E → ℝ
  /-- The node capacity vector `\vec{C}_2 \in \mathbb{R}^{N_V}`. -/
  capV : Fin N_V → ℝ

/-- Realization scenarios for a risk-aware network: `undisturbed` `(0, 0)`, a disturbed link
`link i k`, or a disturbed node `node j k`. -/
inductive Scenario {N_V N_E : ℕ} (kE : Fin N_E → ℕ) (kV : Fin N_V → ℕ) where
  /-- The undisturbed scenario `(0, 0)`. -/
  | undisturbed
  /-- Link `i` drops to its `k`-th disturbed capacity level. -/
  | link (i : Fin N_E) (k : Fin (kE i))
  /-- Node `j` drops to its `k`-th disturbed capacity level. -/
  | node (j : Fin N_V) (k : Fin (kV j))
  deriving DecidableEq

/-- Equivalence between `Scenario kE kV` and the tagged disjoint sum
`Unit ⊕ (Σ i : Fin N_E, Fin (kE i)) ⊕ (Σ j : Fin N_V, Fin (kV j))`. -/
def Scenario.toSum {N_V N_E : ℕ} (kE : Fin N_E → ℕ) (kV : Fin N_V → ℕ) :
    Scenario kE kV ≃ Unit ⊕ (Σ i : Fin N_E, Fin (kE i)) ⊕ (Σ j : Fin N_V, Fin (kV j)) where
  toFun
    | .undisturbed => Sum.inl ()
    | .link i k => Sum.inr (Sum.inl ⟨i, k⟩)
    | .node j k => Sum.inr (Sum.inr ⟨j, k⟩)
  invFun
    | Sum.inl () => .undisturbed
    | Sum.inr (Sum.inl ⟨i, k⟩) => .link i k
    | Sum.inr (Sum.inr ⟨j, k⟩) => .node j k
  left_inv s := by cases s <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (⟨i, k⟩ | ⟨j, k⟩) <;> rfl

@[simp]
lemma Scenario.toSum_undisturbed {N_V N_E : ℕ} (kE : Fin N_E → ℕ) (kV : Fin N_V → ℕ) :
    Scenario.toSum kE kV .undisturbed = Sum.inl () := rfl

@[simp]
lemma Scenario.toSum_link {N_V N_E : ℕ} (kE : Fin N_E → ℕ) (kV : Fin N_V → ℕ)
    (i : Fin N_E) (k : Fin (kE i)) :
    Scenario.toSum kE kV (.link i k) = Sum.inr (Sum.inl ⟨i, k⟩) := rfl

@[simp]
lemma Scenario.toSum_node {N_V N_E : ℕ} (kE : Fin N_E → ℕ) (kV : Fin N_V → ℕ)
    (j : Fin N_V) (k : Fin (kV j)) :
    Scenario.toSum kE kV (.node j k) = Sum.inr (Sum.inr ⟨j, k⟩) := rfl

@[simp]
lemma Scenario.toSum_symm_inl {N_V N_E : ℕ} (kE : Fin N_E → ℕ) (kV : Fin N_V → ℕ) :
    (Scenario.toSum kE kV).symm (Sum.inl ()) = .undisturbed := rfl

@[simp]
lemma Scenario.toSum_symm_inr_inl {N_V N_E : ℕ} (kE : Fin N_E → ℕ) (kV : Fin N_V → ℕ)
    (p : Σ i : Fin N_E, Fin (kE i)) :
    (Scenario.toSum kE kV).symm (Sum.inr (Sum.inl p)) = .link p.1 p.2 := rfl

@[simp]
lemma Scenario.toSum_symm_inr_inr {N_V N_E : ℕ} (kE : Fin N_E → ℕ) (kV : Fin N_V → ℕ)
    (p : Σ j : Fin N_V, Fin (kV j)) :
    (Scenario.toSum kE kV).symm (Sum.inr (Sum.inr p)) = .node p.1 p.2 := rfl

/-- Finite enumeration of `Scenario kE kV` induced by `Scenario.toSum`. -/
instance instFintypeScenario {N_V N_E : ℕ} (kE : Fin N_E → ℕ) (kV : Fin N_V → ℕ) :
    Fintype (Scenario kE kV) :=
  Fintype.ofEquiv _ (Scenario.toSum kE kV).symm

/-- Splitting a sum over all scenarios `Scenario kE kV` into the undisturbed term, link-disturbed
terms, and node-disturbed terms. -/
theorem sum_scenario {N_V N_E : ℕ} (kE : Fin N_E → ℕ) (kV : Fin N_V → ℕ)
    (f : Scenario kE kV → ℝ) :
    ∑ s : Scenario kE kV, f s =
      f .undisturbed +
        ∑ i : Fin N_E, ∑ k : Fin (kE i), f (.link i k) +
        ∑ j : Fin N_V, ∑ k : Fin (kV j), f (.node j k) := by
  rw [Fintype.sum_equiv (Scenario.toSum kE kV) _
    (fun x ↦ f ((Scenario.toSum kE kV).symm x)) (fun s ↦ by simp)]
  simp [Fintype.sum_sum_type, Fintype.sum_sigma, add_assoc]

/-- The link capacity vector `C^{\mathcal{E}}(s)` of `N` in scenario `s`: link `i` drops to
`N.distCapE i k` if `s = .link i k`, and all other links keep their undisturbed capacities. -/
def OriginalNetwork.disturbedCapE {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (s : Scenario N.kE N.kV) : Fin N_E → ℝ :=
  match s with
  | .undisturbed => N.capE
  | .link i k => fun l ↦ if l = i then N.distCapE i k else N.capE l
  | .node _ _ => N.capE

lemma OriginalNetwork.disturbedCapE_def {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (s : Scenario N.kE N.kV) :
    N.disturbedCapE s =
      match s with
      | .undisturbed => N.capE
      | .link i k => fun l ↦ if l = i then N.distCapE i k else N.capE l
      | .node _ _ => N.capE := rfl

@[simp]
lemma OriginalNetwork.disturbedCapE_undisturbed {N_V N_E N_S : ℕ}
    (N : OriginalNetwork N_V N_E N_S) : N.disturbedCapE .undisturbed = N.capE := rfl

@[simp]
lemma OriginalNetwork.disturbedCapE_node {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (j : Fin N_V) (k : Fin (N.kV j)) : N.disturbedCapE (.node j k) = N.capE := rfl

@[simp, grind =]
lemma OriginalNetwork.disturbedCapE_link_apply {N_V N_E N_S : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (i : Fin N_E) (k : Fin (N.kE i)) (l : Fin N_E) :
    N.disturbedCapE (.link i k) l = if l = i then N.distCapE i k else N.capE l := rfl

/-- The node capacity vector `C^{\mathcal{V}}(s)` of `N` in scenario `s`: node `j` drops to
`N.distCapV j k` if `s = .node j k`, and all other nodes keep their undisturbed capacities. -/
def OriginalNetwork.disturbedCapV {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (s : Scenario N.kE N.kV) : Fin N_V → ℝ :=
  match s with
  | .undisturbed => N.capV
  | .link _ _ => N.capV
  | .node j k => fun l ↦ if l = j then N.distCapV j k else N.capV l

lemma OriginalNetwork.disturbedCapV_def {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (s : Scenario N.kE N.kV) :
    N.disturbedCapV s =
      match s with
      | .undisturbed => N.capV
      | .link _ _ => N.capV
      | .node j k => fun l ↦ if l = j then N.distCapV j k else N.capV l := rfl

@[simp]
lemma OriginalNetwork.disturbedCapV_undisturbed {N_V N_E N_S : ℕ}
    (N : OriginalNetwork N_V N_E N_S) : N.disturbedCapV .undisturbed = N.capV := rfl

@[simp]
lemma OriginalNetwork.disturbedCapV_link {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (i : Fin N_E) (k : Fin (N.kE i)) : N.disturbedCapV (.link i k) = N.capV := rfl

@[simp, grind =]
lemma OriginalNetwork.disturbedCapV_node_apply {N_V N_E N_S : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (j : Fin N_V) (k : Fin (N.kV j)) (l : Fin N_V) :
    N.disturbedCapV (.node j k) l = if l = j then N.distCapV j k else N.capV l := rfl

/-- The momentary air transportation network `\mathcal{N}(s)` realized from `N` under
scenario `s`. -/
def OriginalNetwork.moment {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (s : Scenario N.kE N.kV) : MomentaryNetwork N_V N_E where
  graph := N.graph
  capE := N.disturbedCapE s
  capV := N.disturbedCapV s

@[simp]
lemma OriginalNetwork.moment_graph {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (s : Scenario N.kE N.kV) : (N.moment s).graph = N.graph := rfl

@[simp]
lemma OriginalNetwork.moment_capE {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (s : Scenario N.kE N.kV) : (N.moment s).capE = N.disturbedCapE s := rfl

@[simp]
lemma OriginalNetwork.moment_capV {N_V N_E N_S : ℕ} (N : OriginalNetwork N_V N_E N_S)
    (s : Scenario N.kE N.kV) : (N.moment s).capV = N.disturbedCapV s := rfl

/-- Every link capacity of the momentary network `N.moment s` is nonnegative under
`IsValidDisturbedNetwork N`. -/
theorem OriginalNetwork.moment_capE_nonneg {N_V N_E N_S : ℕ} {N : OriginalNetwork N_V N_E N_S}
    (hN : IsValidDisturbedNetwork N) (s : Scenario N.kE N.kV) (i : Fin N_E) :
    0 ≤ (N.moment s).capE i := by
  cases s with
  | undisturbed => exact (hN.capE_pos i).le
  | link l k =>
    simp only [OriginalNetwork.moment_capE, OriginalNetwork.disturbedCapE_link_apply]
    split_ifs
    · exact hN.distCapE_nonneg l k
    · exact (hN.capE_pos i).le
  | node j k => exact (hN.capE_pos i).le

/-- Every node capacity of the momentary network `N.moment s` is nonnegative under
`IsValidDisturbedNetwork N`. -/
theorem OriginalNetwork.moment_capV_nonneg {N_V N_E N_S : ℕ} {N : OriginalNetwork N_V N_E N_S}
    (hN : IsValidDisturbedNetwork N) (s : Scenario N.kE N.kV) (j : Fin N_V) :
    0 ≤ (N.moment s).capV j := by
  cases s with
  | undisturbed => exact (hN.capV_pos j).le
  | link i k => exact (hN.capV_pos j).le
  | node l k =>
    simp only [OriginalNetwork.moment_capV, OriginalNetwork.disturbedCapV_node_apply]
    split_ifs
    · exact hN.distCapV_nonneg l k
    · exact (hN.capV_pos j).le

end MomentaryModel

end Papers.arxiv_2306_05581
