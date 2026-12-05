module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
"Linearity Property of Unique Colourings in Random Graphs", arXiv:2311.11733 (v1),
https://arxiv.org/abs/2311.11733 (CC-BY-4.0). Original paper copyright (c) 2023
Ghurumuruhan Ganesan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2311_11733.RandomGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Sym.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic

/-!
# Edge Concentration and Tree Subgraph Containment in `G(n, p)`

Section 3 edge-concentration events, degree-sandwich
existence (`con_col24.tex:546`), deterministic minimum-degree tree embedding, and Lemma 3 for
Ghurumuruhan Ganesan, "Linearity Property of Unique
Colourings in Random Graphs", `arXiv:2311.11733v1`:

1. **Edge-count concentration (`\label{edge_est}`, `con_col24.tex:536-546`)**:
   - `edgeUpperEvent` and `prob_edgeUpperEvent_ge`: `ℙ(m ≤ n ^ 2 p) ≥
     1 - exp(-(1 / 9) n ^ 2 p)`.
   - `subsetEdgeLowerEvent` and `prob_subsetEdgeLowerEvent_ge`:
     `ℙ(∀ S, |S| ≥ 2 n / 3 → m(S) ≥ n ^ 2 p / 10) ≥ 1 - exp(-(1 / 300) n ^ 2 p)`.
   - `exists_degree_sandwich_of_edge_events` (`con_col24.tex:546`): on `E_low ∩ E_up`, some vertex
     `z` satisfies `n p / 10 ≤ d(z) ≤ 6 n p`.
2. **Deterministic minimum-degree extraction & tree embedding**:
   - `exists_induce_minDegree_ge_of_edges`: every finite graph with `(d - 1) |V| < |E|` (`d ≥ 1`)
     contains a nonempty induced subgraph of minimum degree at least `d`.
   - `isContained_of_isTree_of_minDegree_ge`: every nonempty finite graph of minimum degree at
     least `t - 1` contains an isomorphic copy (`T ⊑ H`) of every `t`-vertex tree `T`.
3. **Tree containment probability (`\label{t_lem}`, `con_col24.tex:516-521`)**:
   - `prob_contains_tree_ge_of_np`: finite-`n` bound `ℙ(T ⊑ G) ≥ 1 - exp(-(1 / 64) n ^ 2 p)`
     whenever `(n - 1) p ≥ 4 t`.
   - `tree_subgraph_prob_bound`: asymptotic bound with
     `C = C(t) > 0` independent of `T` and `p` whenever `p = o(1)` and `n p → ∞`.
   - `rootedNearlyRegularTree_prob_bound`: specialization to `T_{l,t}`.

## Main declarations

- `Papers.arxiv_2311_11733.edgeUpperEvent`,
  `Papers.arxiv_2311_11733.prob_edgeUpperEvent_ge`
- `Papers.arxiv_2311_11733.subsetEdgeLowerEvent`,
  `Papers.arxiv_2311_11733.prob_subsetEdgeLowerEvent_ge`
- `Papers.arxiv_2311_11733.exists_degree_sandwich_of_edge_events`
- `Papers.arxiv_2311_11733.exists_induce_minDegree_ge_of_edges`
- `Papers.arxiv_2311_11733.isContained_of_isTree_of_minDegree_ge`
- `Papers.arxiv_2311_11733.prob_contains_tree_ge_of_np`
- `Papers.arxiv_2311_11733.tree_subgraph_prob_bound`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_11733

open Filter Finset Function MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset SimpleGraph Topology

/-! ### 1. Edge-Count Sums and Concentration -/

section EdgeConcentration

/-- Twice the number of non-diagonal vertex pairs on `V` equals `|V| * (|V| - 1)`. -/
theorem two_mul_card_nonDiagPair (V : Type*) [Fintype V] [DecidableEq V] :
    2 * Fintype.card (NonDiagPair V) = Fintype.card V * (Fintype.card V - 1) := by
  classical
  have hcard : Fintype.card (NonDiagPair V) = #(⊤ : SimpleGraph V).edgeFinset := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← Set.ncard_coe_finset, coe_edgeFinset]
    have himg : Subtype.val '' (Set.univ : Set (NonDiagPair V)) = (⊤ : SimpleGraph V).edgeSet := by
      ext e
      induction e using Sym2.ind with
      | _ u v => simp [Sym2.mk_isDiag_iff]
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hdeg : ∀ v : V, (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    have hnf : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
      ext w
      simp [ne_comm]
    rw [hnf, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  rw [hcard, ← (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges]
  simp [hdeg]

/-- Total edge count `G.edgeSet.ncard` expressed as the sum of `edgeIndicator e G` over all
non-diagonal pairs `e : NonDiagPair V`. -/
theorem edgeSet_ncard_eq_sum_edgeIndicator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (G.edgeSet.ncard : ℝ) = ∑ e : NonDiagPair V, edgeIndicator e G := by
  classical
  let E_nd : Finset (NonDiagPair V) := Finset.univ.filter fun e ↦ e.1 ∈ G.edgeSet
  have himg : G.edgeSet = Subtype.val '' (E_nd : Set (NonDiagPair V)) := by
    ext e
    simp only [Set.mem_image, mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, E_nd]
    exact ⟨fun he ↦ ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩, he, rfl⟩,
      fun ⟨x, hx, hxe⟩ ↦ hxe ▸ hx⟩
  have hncard : G.edgeSet.ncard = #E_nd := by
    rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  have hterm : ∀ e : NonDiagPair V,
      edgeIndicator e G = if e.1 ∈ G.edgeSet then (1 : ℝ) else 0 := by
    intro e
    by_cases he : e.1 ∈ G.edgeSet
    · have h1 : edgeIndicator e G = 1 := (edgeIndicator_eq_one_iff e G).mpr he
      simp [h1, he]
    · have h0 : edgeIndicator e G = 0 := (edgeIndicator_eq_zero_iff e G).mpr he
      simp [h0, he]
  rw [hncard]
  simp_rw [hterm]
  rw [Finset.sum_boole]

/-- Expected total edge count `𝔼[|E(G)|] = |NonDiagPair V| * p` under `G(V, p)`. -/
theorem expected_sum_all_edges (V : Type*) [Fintype V] [DecidableEq V] (p : unitInterval) :
    ∑ e : NonDiagPair V, ∫ G, edgeIndicator e G ∂G(V, p) =
      (Fintype.card (NonDiagPair V) : ℝ) * (p : ℝ) := by
  simp

/-- Upper edge-count concentration event `E_up := {|E(G)| ≤ n ^ 2 * p}` (`\label{edge_est}`,
`con_col24.tex:536`). -/
def edgeUpperEvent (n : ℕ) (p : unitInterval) : Set (SimpleGraph (Fin n)) :=
  {G | (G.edgeSet.ncard : ℝ) ≤ (n : ℝ) ^ 2 * (p : ℝ)}

@[simp]
theorem mem_edgeUpperEvent {n : ℕ} {p : unitInterval} {G : SimpleGraph (Fin n)} :
    G ∈ edgeUpperEvent n p ↔ (G.edgeSet.ncard : ℝ) ≤ (n : ℝ) ^ 2 * (p : ℝ) :=
  Iff.rfl

/-- Upper edge-count Chernoff bound (`\label{edge_est}`, `con_col24.tex:537-539`):
`ℙ(E_up) ≥ 1 - exp(-(1 / 9) * n ^ 2 * p)` for every `n : ℕ` and `p : unitInterval`. -/
theorem prob_edgeUpperEvent_ge (n : ℕ) (p : unitInterval) :
    1 - Real.exp (-(1 / 9 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ)) ≤
      G(Fin n, p).real (edgeUpperEvent n p) := by
  have hp_nn : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hmeas_ind : ∀ e : NonDiagPair (Fin n), AEMeasurable (edgeIndicator e) G(Fin n, p) :=
    fun e ↦ (show Measurable (edgeIndicator e) from
      fun s _ ↦ (Set.toFinite (edgeIndicator e ⁻¹' s)).measurableSet).aemeasurable
  have h01 : ∀ e ∈ (Finset.univ : Finset (NonDiagPair (Fin n))),
      ∀ᵐ G ∂G(Fin n, p), edgeIndicator e G ∈ Set.Icc (0 : ℝ) 1 :=
    fun e _ ↦ Filter.Eventually.of_forall (edgeIndicator_mem_Icc e)
  set M : ℝ := (1 / 2 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ)
  have hcard_le : (Fintype.card (NonDiagPair (Fin n)) : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ 2 := by
    have h2 := two_mul_card_nonDiagPair (Fin n)
    rw [Fintype.card_fin] at h2
    have hle_nat : 2 * Fintype.card (NonDiagPair (Fin n)) ≤ n * n := by
      rw [h2]
      exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have hreal : (2 : ℝ) * (Fintype.card (NonDiagPair (Fin n)) : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
      exact_mod_cast hle_nat
    nlinarith
  have hM : ∑ e ∈ (Finset.univ : Finset (NonDiagPair (Fin n))),
      ∫ G, edgeIndicator e G ∂G(Fin n, p) ≤ M := by
    rw [expected_sum_all_edges]
    dsimp only [M]
    exact mul_le_mul_of_nonneg_right hcard_le hp_nn
  have htail := indep_unit_sum_ge_two_mul_le (iIndepFun_edgeIndicator (Fin n) p) hmeas_ind h01 hM
  have hcompl_sub : (edgeUpperEvent n p)ᶜ ⊆
      {G : SimpleGraph (Fin n) |
        2 * M ≤ ∑ e ∈ (Finset.univ : Finset (NonDiagPair (Fin n))), edgeIndicator e G} := by
    intro G hG
    simp only [Set.mem_compl_iff, mem_edgeUpperEvent, not_le, Set.mem_ofPred_eq] at hG ⊢
    rw [← edgeSet_ncard_eq_sum_edgeIndicator G]
    dsimp only [M]
    linarith
  have hexp_eq : Real.exp (-(2 / 9 : ℝ) * M) =
      Real.exp (-(1 / 9 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ)) := by
    congr 1
    dsimp only [M]
    ring
  have hcompl_le : G(Fin n, p).real (edgeUpperEvent n p)ᶜ ≤
      Real.exp (-(1 / 9 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ)) :=
    (measureReal_mono hcompl_sub).trans (htail.trans_eq hexp_eq)
  have hc := probReal_compl_eq_one_sub
    (μ := G(Fin n, p)) (Set.toFinite (edgeUpperEvent n p)).measurableSet
  linarith

/-- Lower subset-edge concentration event `E_low` (`\label{edge_est2}`, `con_col24.tex:540`):
every vertex subset `S` of size `#S ≥ 2 * n / 3` spans at least `n ^ 2 * p / 10` edges. -/
def subsetEdgeLowerEvent (n : ℕ) (p : unitInterval) : Set (SimpleGraph (Fin n)) :=
  {G | ∀ S : Finset (Fin n), 2 * (n : ℝ) / 3 ≤ (#S : ℝ) →
    (n : ℝ) ^ 2 * (p : ℝ) / 10 ≤ ((G.induce (S : Set (Fin n))).edgeSet.ncard : ℝ)}

@[simp]
theorem mem_subsetEdgeLowerEvent {n : ℕ} {p : unitInterval} {G : SimpleGraph (Fin n)} :
    G ∈ subsetEdgeLowerEvent n p ↔
      ∀ S : Finset (Fin n), 2 * (n : ℝ) / 3 ≤ (#S : ℝ) →
        (n : ℝ) ^ 2 * (p : ℝ) / 10 ≤ ((G.induce (S : Set (Fin n))).edgeSet.ncard : ℝ) :=
  Iff.rfl

/-- Lower subset-edge concentration bound (`\label{edge_est2}`, `con_col24.tex:541-544`):
for `n ≥ 6` and `n * p ≥ 300`, `ℙ(E_low) ≥ 1 - exp(-(1 / 300) * n ^ 2 * p)`. -/
theorem prob_subsetEdgeLowerEvent_ge {n : ℕ} (hn : 6 ≤ n) {p : unitInterval}
    (hnp : 300 ≤ (n : ℝ) * (p : ℝ)) :
    1 - Real.exp (-(1 / 300 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ)) ≤
      G(Fin n, p).real (subsetEdgeLowerEvent n p) := by
  classical
  have hp_nn : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hn_real : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let largeSubsets : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S : Finset (Fin n) ↦ 2 * (n : ℝ) / 3 ≤ (#S : ℝ)
  have hsingle : ∀ S : {S : Finset (Fin n) // S ∈ largeSubsets},
      G(Fin n, p).real
        {G | ((G.induce (S.1 : Set (Fin n))).edgeSet.ncard : ℝ) <
          (n : ℝ) ^ 2 * (p : ℝ) / 10} ≤
        Real.exp (-(1 / 150 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ)) := by
    intro ⟨S, hS⟩
    have hS_ge : 2 * (n : ℝ) / 3 ≤ (#S : ℝ) := (Finset.mem_filter.mp hS).2
    have hS_ge4 : 4 ≤ #S := by
      have hr : (4 : ℝ) ≤ (#S : ℝ) := by linarith
      exact_mod_cast hr
    let VS : Type := ↥(S : Set (Fin n))
    let ιS : VS ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
    have hmp := measurePreserving_comap_binomialRandom (V := Fin n) p ιS
    have hmeas_S : ∀ e : NonDiagPair VS, AEMeasurable (edgeIndicator e) G(VS, p) :=
      fun e ↦ (show Measurable (edgeIndicator e) from
        fun s _ ↦ (Set.toFinite (edgeIndicator e ⁻¹' s)).measurableSet).aemeasurable
    have h01_S : ∀ e ∈ (Finset.univ : Finset (NonDiagPair VS)),
        ∀ᵐ H ∂G(VS, p), edgeIndicator e H ∈ Set.Icc (0 : ℝ) 1 :=
      fun e _ ↦ Filter.Eventually.of_forall (edgeIndicator_mem_Icc e)
    set μS : ℝ := ∑ e ∈ (Finset.univ : Finset (NonDiagPair VS)),
      ∫ H, edgeIndicator e H ∂G(VS, p)
    have hμS_ge : (1 / 6 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ) ≤ μS := by
      have hμ_eq : μS = (Fintype.card (NonDiagPair VS) : ℝ) * (p : ℝ) :=
        expected_sum_all_edges VS p
      have h2 := two_mul_card_nonDiagPair VS
      have hVS_card : Fintype.card VS = #S := Fintype.card_coe S
      rw [hVS_card] at h2
      have h2_real : (2 : ℝ) * (Fintype.card (NonDiagPair VS) : ℝ) =
          (#S : ℝ) * ((#S - 1 : ℕ) : ℝ) := by exact_mod_cast h2
      have hsub1 : ((#S - 1 : ℕ) : ℝ) = (#S : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ #S)
      rw [hsub1] at h2_real
      have hS4_real : (4 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hS_ge4
      have hcard_ge : (1 / 6 : ℝ) * (n : ℝ) ^ 2 ≤ (Fintype.card (NonDiagPair VS) : ℝ) := by
        have h34 : (3 / 4 : ℝ) * (#S : ℝ) ≤ (#S : ℝ) - 1 := by linarith
        have hsq : (4 / 9 : ℝ) * (n : ℝ) ^ 2 ≤ (#S : ℝ) ^ 2 := by nlinarith [hS_ge]
        nlinarith [h2_real]
      rw [hμ_eq]
      exact mul_le_mul_of_nonneg_right hcard_ge hp_nn
    have hlo := indep_unit_sum_lower_tail (iIndepFun_edgeIndicator VS p)
      hmeas_S h01_S (by norm_num : (0 : ℝ) ≤ 2 / 5)
    let badH : Set (SimpleGraph VS) :=
      {H | ∑ e ∈ (Finset.univ : Finset (NonDiagPair VS)), edgeIndicator e H ≤
        (1 - (2 / 5 : ℝ)) * μS}
    have hmeas_badH : MeasurableSet badH := (Set.toFinite badH).measurableSet
    have hpre_sub : {G : SimpleGraph (Fin n) |
        ((G.induce (S : Set (Fin n))).edgeSet.ncard : ℝ) < (n : ℝ) ^ 2 * (p : ℝ) / 10} ⊆
        (fun G : SimpleGraph (Fin n) ↦ G.comap ιS) ⁻¹' badH := by
      intro G hG
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, badH] at hG ⊢
      have hind_eq : G.comap ιS = G.induce (S : Set (Fin n)) := rfl
      rw [← edgeSet_ncard_eq_sum_edgeIndicator (G.comap ιS), hind_eq]
      linarith [hμS_ge]
    have hexp_le : Real.exp (-((2 / 5 : ℝ) ^ 2 / 4) * μS) ≤
        Real.exp (-(1 / 150 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ)) := by
      apply Real.exp_le_exp.mpr
      linarith [hμS_ge]
    calc
      G(Fin n, p).real
          {G | ((G.induce (S : Set (Fin n))).edgeSet.ncard : ℝ) < (n : ℝ) ^ 2 * (p : ℝ) / 10}
        ≤ G(Fin n, p).real ((fun G : SimpleGraph (Fin n) ↦ G.comap ιS) ⁻¹' badH) :=
          measureReal_mono hpre_sub
      _ = G(VS, p).real badH := by
          rw [measureReal_def, ← Measure.map_apply hmp.measurable hmeas_badH,
            hmp.map_eq, ← measureReal_def]
      _ ≤ Real.exp (-((2 / 5 : ℝ) ^ 2 / 4) * μS) := hlo
      _ ≤ Real.exp (-(1 / 150 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ)) := hexp_le
  have hcompl_sub : (subsetEdgeLowerEvent n p)ᶜ ⊆
      ⋃ S : {S : Finset (Fin n) // S ∈ largeSubsets},
        {G : SimpleGraph (Fin n) |
          ((G.induce (S.1 : Set (Fin n))).edgeSet.ncard : ℝ) < (n : ℝ) ^ 2 * (p : ℝ) / 10} := by
    intro G hG
    simp only [Set.mem_compl_iff, mem_subsetEdgeLowerEvent, not_forall, not_le,
      Set.mem_iUnion, Subtype.exists] at hG ⊢
    rcases hG with ⟨S, hS, hlt⟩
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩, hlt⟩
  have hcard_sub : (#largeSubsets : ℝ) ≤ Real.exp (n : ℝ) := by
    have hle_univ : #largeSubsets ≤ #(Finset.univ : Finset (Finset (Fin n))) :=
      Finset.card_le_univ _
    have huniv : #(Finset.univ : Finset (Finset (Fin n))) = 2 ^ n := by simp
    have h2_exp : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc
        (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2 n
        _ = Real.exp ((n : ℝ) * 1) := (Real.exp_nat_mul 1 n).symm
        _ = Real.exp (n : ℝ) := by ring_nf
    exact (Nat.cast_le.mpr (hle_univ.trans_eq huniv)).trans (by simpa using h2_exp)
  have hprod_le : Real.exp (n : ℝ) * Real.exp (-(1 / 150 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ)) ≤
      Real.exp (-(1 / 300 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hnp (by positivity : (0 : ℝ) ≤ (n : ℝ))
    nlinarith
  have hunion : G(Fin n, p).real (subsetEdgeLowerEvent n p)ᶜ ≤
      Real.exp (-(1 / 300 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ)) := by
    calc
      G(Fin n, p).real (subsetEdgeLowerEvent n p)ᶜ
        ≤ G(Fin n, p).real (⋃ S : {S // S ∈ largeSubsets}, _) := measureReal_mono hcompl_sub
      _ ≤ ∑ S : {S // S ∈ largeSubsets}, G(Fin n, p).real _ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _S : {S // S ∈ largeSubsets},
            Real.exp (-(1 / 150 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ)) :=
          Finset.sum_le_sum fun S _ ↦ hsingle S
      _ = (#largeSubsets : ℝ) * Real.exp (-(1 / 150 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ Real.exp (n : ℝ) * Real.exp (-(1 / 150 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_sub (Real.exp_pos _).le
      _ ≤ Real.exp (-(1 / 300 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ)) := hprod_le
  have hc := probReal_compl_eq_one_sub
    (μ := G(Fin n, p)) (Set.toFinite (subsetEdgeLowerEvent n p)).measurableSet
  linarith

/-- Deterministic degree-sandwich lemma (`con_col24.tex:546`): whenever `n ≥ 1` and
`G ∈ edgeUpperEvent n p ∩ subsetEdgeLowerEvent n p`, there exists a vertex `z : Fin n` with
`n * p / 10 ≤ d(z) ≤ 6 * n * p`. -/
theorem exists_degree_sandwich_of_edge_events {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    {G : SimpleGraph (Fin n)} (hup : G ∈ edgeUpperEvent n p)
    (hlo : G ∈ subsetEdgeLowerEvent n p) :
    ∃ z : Fin n,
      (n : ℝ) * (p : ℝ) / 10 ≤ ((G.neighborSet z).ncard : ℝ) ∧
        ((G.neighborSet z).ncard : ℝ) ≤ 6 * (n : ℝ) * (p : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rcases eq_or_lt_of_le (unitInterval.nonneg p) with hp0 | hp_pos
  · have hp_zero : (p : ℝ) = 0 := hp0.symm
    have hcard_zero : G.edgeSet.ncard = 0 := by
      have h1 : (G.edgeSet.ncard : ℝ) ≤ 0 := by
        simpa [hp_zero] using hup
      exact_mod_cast le_antisymm h1 (Nat.cast_nonneg _)
    let z0 : Fin n := ⟨0, hn⟩
    have hz0 : (G.neighborSet z0).ncard = 0 := by
      have hempty : G.neighborSet z0 = ∅ := by
        ext w
        simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
        intro hadj
        have hpos_f : 0 < #G.edgeFinset :=
          Finset.card_pos.mpr ⟨s(z0, w), G.mem_edgeFinset.mpr hadj⟩
        have heq_f : G.edgeSet.ncard = #G.edgeFinset := by
          rw [← coe_edgeFinset, Set.ncard_coe_finset]
        omega
      rw [hempty, Set.ncard_empty]
    refine ⟨z0, ?_, ?_⟩
    · simp [hp_zero, hz0]
    · simp [hp_zero, hz0]
  · let S : Finset (Fin n) :=
      Finset.univ.filter fun v : Fin n ↦ ((G.neighborSet v).ncard : ℝ) ≤ 6 * (n : ℝ) * (p : ℝ)
    let Sc : Finset (Fin n) :=
      Finset.univ.filter fun v : Fin n ↦ ¬ (((G.neighborSet v).ncard : ℝ) ≤ 6 * (n : ℝ) * (p : ℝ))
    have hcard_tot : #S + #Sc = n := by
      simpa [S, Sc] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n)))
        (p := fun v : Fin n ↦ ((G.neighborSet v).ncard : ℝ) ≤ 6 * (n : ℝ) * (p : ℝ))
    have hdeg_ncard : ∀ v : Fin n, (G.neighborSet v).ncard = G.degree v := by
      intro v
      have hc : ((G.neighborFinset v : Set (Fin n))).ncard = #(G.neighborFinset v) :=
        Set.ncard_coe_finset _
      rwa [coe_neighborFinset, card_neighborFinset_eq_degree] at hc
    have hedge_ncard : G.edgeSet.ncard = #G.edgeFinset := by
      have hc : ((G.edgeFinset : Set (Sym2 (Fin n)))).ncard = #G.edgeFinset :=
        Set.ncard_coe_finset _
      rwa [coe_edgeFinset] at hc
    have hsum_deg : (∑ v : Fin n, ((G.neighborSet v).ncard : ℝ)) ≤
        2 * ((n : ℝ) ^ 2 * (p : ℝ)) := by
      have hhs := G.sum_degrees_eq_twice_card_edges
      have hhs_real : (∑ v : Fin n, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
        exact_mod_cast hhs
      simp_rw [hdeg_ncard]
      rw [hhs_real, ← hedge_ncard]
      linarith [mem_edgeUpperEvent.mp hup]
    have hSc_sum : (#Sc : ℝ) * (6 * (n : ℝ) * (p : ℝ)) ≤
        ∑ v : Fin n, ((G.neighborSet v).ncard : ℝ) := by
      calc
        (#Sc : ℝ) * (6 * (n : ℝ) * (p : ℝ))
          = ∑ _v ∈ Sc, (6 * (n : ℝ) * (p : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Sc, ((G.neighborSet v).ncard : ℝ) := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have hgt : ¬ (((G.neighborSet v).ncard : ℝ) ≤ 6 * (n : ℝ) * (p : ℝ)) :=
              (Finset.mem_filter.mp hv).2
            linarith
        _ ≤ ∑ v ∈ Finset.univ, ((G.neighborSet v).ncard : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sc)
              (fun _ _ _ ↦ Nat.cast_nonneg _)
    have hSc_le : 3 * (#Sc : ℝ) ≤ (n : ℝ) := by
      have h1 : (#Sc : ℝ) * (6 * (n : ℝ) * (p : ℝ)) ≤ 2 * ((n : ℝ) ^ 2 * (p : ℝ)) :=
        hSc_sum.trans hsum_deg
      have hpos_np : 0 < 2 * (n : ℝ) * (p : ℝ) := by positivity
      nlinarith
    have hS_ge : 2 * (n : ℝ) / 3 ≤ (#S : ℝ) := by
      have htot_r : (#S : ℝ) + (#Sc : ℝ) = (n : ℝ) := by exact_mod_cast hcard_tot
      linarith
    have hmS : (n : ℝ) ^ 2 * (p : ℝ) / 10 ≤ ((G.induce (S : Set (Fin n))).edgeSet.ncard : ℝ) :=
      mem_subsetEdgeLowerEvent.mp hlo S hS_ge
    have hS_nonempty : S.Nonempty := by
      apply Finset.card_pos.mp
      have : (0 : ℝ) < (#S : ℝ) := by linarith
      exact_mod_cast this
    let HS : SimpleGraph ↥(S : Set (Fin n)) := G.induce (S : Set (Fin n))
    have hsum_HS : (n : ℝ) ^ 2 * (p : ℝ) / 5 ≤ ∑ u : ↥(S : Set (Fin n)), (HS.degree u : ℝ) := by
      have hhs_S : (∑ u : ↥(S : Set (Fin n)), (HS.degree u : ℝ)) = 2 * (#HS.edgeFinset : ℝ) := by
        exact_mod_cast HS.sum_degrees_eq_twice_card_edges
      have hedge_S : HS.edgeSet.ncard = #HS.edgeFinset := by
        have hc : ((HS.edgeFinset : Set (Sym2 ↥(S : Set (Fin n))))).ncard = #HS.edgeFinset :=
          Set.ncard_coe_finset _
        rwa [coe_edgeFinset] at hc
      rw [hhs_S, ← hedge_S]
      linarith
    have hex_z : ∃ u : ↥(S : Set (Fin n)), (n : ℝ) * (p : ℝ) / 10 ≤ (HS.degree u : ℝ) := by
      by_contra hall
      push Not at hall
      have hlt_sum : (∑ u : ↥(S : Set (Fin n)), (HS.degree u : ℝ)) <
          (#S : ℝ) * ((n : ℝ) * (p : ℝ) / 10) := by
        have hne_univ : (Finset.univ : Finset ↥(S : Set (Fin n))).Nonempty := by
          rcases hS_nonempty with ⟨x, hx⟩
          exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩
        calc
          (∑ u : ↥(S : Set (Fin n)), (HS.degree u : ℝ))
            < ∑ _u : ↥(S : Set (Fin n)), ((n : ℝ) * (p : ℝ) / 10) :=
              Finset.sum_lt_sum_of_nonempty hne_univ fun u _ ↦ hall u
          _ = (#S : ℝ) * ((n : ℝ) * (p : ℝ) / 10) := by simp
      have hS_le_n : (#S : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
      have hprod_S : (#S : ℝ) * ((n : ℝ) * (p : ℝ) / 10) ≤ (n : ℝ) ^ 2 * (p : ℝ) / 10 := by
        have hnn : 0 ≤ (n : ℝ) * (p : ℝ) / 10 := by positivity
        nlinarith
      have hnn2 : 0 < (n : ℝ) ^ 2 * (p : ℝ) := by positivity
      linarith
    obtain ⟨⟨z, hzS⟩, hz_deg⟩ := hex_z
    have hdeg_le_G : HS.degree ⟨z, hzS⟩ ≤ (G.neighborSet z).ncard := by
      rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset (HS.neighborFinset _),
        coe_neighborFinset]
      let embV : ↥(S : Set (Fin n)) ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
      rw [← Set.ncard_image_of_injective _ embV.injective]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro _ ⟨w, hw, rfl⟩
      exact hw
    exact ⟨z, hz_deg.trans (Nat.cast_le.mpr hdeg_le_G), (Finset.mem_filter.mp hzS).2⟩

end EdgeConcentration

/-! ### 2. Minimum-Degree Extraction and Arbitrary Tree Embedding -/

section TreeEmbedding

private noncomputable def degInSubset {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) :
    ℕ :=
  #(S.filter fun w ↦ @decide (G.Adj v w) (Classical.propDecidable _) = true)

private lemma degInSubset_eq_card_filter {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    degInSubset G S v = #(S.filter fun w ↦ G.Adj v w) := by
  dsimp only [degInSubset]
  congr 1
  ext w
  simp [decide_eq_true_eq]

private lemma sum_degInSubset_erase {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} {u : V} (hu : u ∈ S) :
    ∑ v ∈ S, degInSubset G S v =
      ∑ v ∈ S.erase u, degInSubset G (S.erase u) v + 2 * degInSubset G S u := by
  classical
  set S' : Finset V := S.erase u
  have hterm : ∀ v ∈ S',
      degInSubset G S v = degInSubset G S' v + (if G.Adj u v then 1 else 0) := by
    intro v _
    rw [degInSubset_eq_card_filter, degInSubset_eq_card_filter]
    by_cases hadj : G.Adj u v
    · have hfilt : S.filter (fun w ↦ G.Adj v w) =
          insert u (S'.filter fun w ↦ G.Adj v w) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, S']
        constructor
        · rintro ⟨hwS, hvw⟩
          by_cases hwu : w = u
          · exact Or.inl hwu
          · exact Or.inr ⟨⟨hwu, hwS⟩, hvw⟩
        · rintro (rfl | ⟨⟨_, hwS⟩, hvw⟩)
          · exact ⟨hu, hadj.symm⟩
          · exact ⟨hwS, hvw⟩
      have hnotMem : u ∉ S'.filter (fun w ↦ G.Adj v w) := by
        simp [S']
      simp [hfilt, Finset.card_insert_of_notMem hnotMem, hadj]
    · have hfilt : S.filter (fun w ↦ G.Adj v w) = S'.filter (fun w ↦ G.Adj v w) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_erase, S']
        constructor
        · rintro ⟨hwS, hvw⟩
          refine ⟨⟨?_, hwS⟩, hvw⟩
          rintro rfl
          exact hadj hvw.symm
        · rintro ⟨⟨_, hwS⟩, hvw⟩
          exact ⟨hwS, hvw⟩
      simp [hfilt, hadj]
  have hsum_ind : ∑ v ∈ S', (if G.Adj u v then 1 else 0) = degInSubset G S u := by
    rw [Finset.sum_boole, Nat.cast_id, degInSubset_eq_card_filter]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, S']
    exact ⟨fun ⟨⟨_, hwS⟩, hadj⟩ ↦ ⟨hwS, hadj⟩,
      fun ⟨hwS, hadj⟩ ↦ ⟨⟨hadj.ne.symm, hwS⟩, hadj⟩⟩
  rw [← Finset.sum_erase_add S (f := degInSubset G S) hu,
    Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hsum_ind]
  omega

private lemma exists_subset_degInSubset_ge_aux {V : Type*} (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) :
    ∀ (k : ℕ) (S : Finset V), #S = k → 2 * (d - 1) * #S < ∑ v ∈ S, degInSubset G S v →
      ∃ T : Finset V, T.Nonempty ∧ T ⊆ S ∧ ∀ v ∈ T, d ≤ degInSubset G T v
  | 0, S, hcard, hlt => by
    rw [Finset.card_eq_zero.mp hcard] at hlt
    simp at hlt
  | k + 1, S, hcard, hlt => by
    classical
    by_cases hall : ∀ v ∈ S, d ≤ degInSubset G S v
    · exact ⟨S, Finset.card_pos.mp (by omega), Subset.rfl, hall⟩
    · push Not at hall
      obtain ⟨u, huS, hu_lt⟩ := hall
      set S' : Finset V := S.erase u
      have hcard' : #S' = k := by
        rw [Finset.card_erase_of_mem huS, hcard]
        rfl
      have hsum_eq : ∑ v ∈ S, degInSubset G S v =
          ∑ v ∈ S', degInSubset G S' v + 2 * degInSubset G S u :=
        sum_degInSubset_erase G huS
      have hlt' : 2 * (d - 1) * #S' < ∑ v ∈ S', degInSubset G S' v := by
        rw [hcard, hsum_eq] at hlt
        rw [hcard']
        have hdu : degInSubset G S u ≤ d - 1 := by omega
        have hmul : 2 * (d - 1) * (k + 1) = 2 * (d - 1) * k + 2 * (d - 1) := by ring
        omega
      obtain ⟨T, hT_ne, hT_sub, hT_deg⟩ :=
        exists_subset_degInSubset_ge_aux G hd k S' hcard' hlt'
      exact ⟨T, hT_ne, hT_sub.trans (Finset.erase_subset u S), hT_deg⟩

/-- Minimum-degree subgraph extraction: every finite graph `G` on `V` satisfying
`(d - 1) * Fintype.card V < G.edgeSet.ncard` (`d ≥ 1`) contains a nonempty vertex subset `T` whose
induced subgraph `G.induce T` has minimum degree at least `d`. -/
theorem exists_induce_minDegree_ge_of_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) (hedges : (d - 1) * Fintype.card V < G.edgeSet.ncard) :
    ∃ T : Finset V, T.Nonempty ∧
      ∀ u : ↥(T : Set V), d ≤ ((G.induce (T : Set V)).neighborSet u).ncard := by
  classical
  have huniv_deg : ∀ v : V, degInSubset G Finset.univ v = G.degree v := by
    intro v
    rw [degInSubset_eq_card_filter, ← card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  have hsum_univ : ∑ v ∈ (Finset.univ : Finset V), degInSubset G Finset.univ v =
      2 * G.edgeSet.ncard := by
    simp_rw [huniv_deg]
    have hc : ((G.edgeFinset : Set (Sym2 V))).ncard = #G.edgeFinset := Set.ncard_coe_finset _
    rw [coe_edgeFinset] at hc
    rw [G.sum_degrees_eq_twice_card_edges, ← hc]
  have hlt_univ : 2 * (d - 1) * #(Finset.univ : Finset V) <
      ∑ v ∈ (Finset.univ : Finset V), degInSubset G Finset.univ v := by
    rw [Finset.card_univ, hsum_univ, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hedges (by omega)
  obtain ⟨T, hT_ne, _, hT_deg⟩ :=
    exists_subset_degInSubset_ge_aux G hd (Fintype.card V) Finset.univ Finset.card_univ hlt_univ
  refine ⟨T, hT_ne, fun u ↦ ?_⟩
  have hncard_eq : ((G.induce (T : Set V)).neighborSet u).ncard = degInSubset G T u.1 := by
    rw [degInSubset_eq_card_filter, ← Set.ncard_coe_finset (T.filter fun w ↦ G.Adj u.1 w)]
    let embT : ↥(T : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    rw [← Set.ncard_image_of_injective _ embT.injective]
    congr 1
    ext w
    constructor
    · rintro ⟨v', hv', rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨v'.2, hv'⟩)
    · intro hw
      obtain ⟨hwT, hadj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
      exact ⟨⟨w, hwT⟩, hadj, rfl⟩
  rw [hncard_eq]
  exact hT_deg u.1 u.2

private lemma isContained_of_isTree_aux :
    ∀ (k : ℕ) {V' : Type*} [Finite V'] [Nonempty V'] {H : SimpleGraph V'}
      {W : Type*} [Finite W] {T : SimpleGraph W},
      T.IsTree → Nat.card W = k →
      (∀ u : V', k - 1 ≤ (H.neighborSet u).ncard) → T ⊑ H
  | 0, _, _, _, _, W, _, T, hT, hcard, _ => by
    have hpos : 0 < Nat.card W := @Nat.card_pos W hT.connected.nonempty _
    omega
  | 1, V', _, _, H, W, _, T, _, hcard, _ => by
    cases nonempty_fintype W
    have hcard_f : Fintype.card W ≤ 1 := by simpa [Nat.card_eq_fintype_card] using hcard.le
    have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcard_f
    let u₀ : V' := Classical.arbitrary V'
    refine ⟨⟨⟨fun _ ↦ u₀, ?_⟩, fun a b _ ↦ Subsingleton.elim a b⟩⟩
    intro a b hadj
    exact absurd (Subsingleton.elim a b) hadj.ne
  | k + 2, V', _, _, H, W, _, T, hT, hcard, hdeg => by
    classical
    cases nonempty_fintype V'
    cases nonempty_fintype W
    have hcard_f : Fintype.card W = k + 2 := by simpa [Nat.card_eq_fintype_card] using hcard
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, hx_deg⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨y, hxy, hy_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hx_deg
    have hy_ne : y ≠ x := hxy.ne.symm
    let W' : Set W := {x}ᶜ
    let T' : SimpleGraph W' := T.induce W'
    have hT'_conn : T'.Connected := hT.connected.induce_compl_singleton_of_degree_eq_one hx_deg
    have hT'_acyc : T'.IsAcyclic :=
      hT.isAcyclic.comap ⟨Subtype.val, id⟩ Subtype.val_injective
    have hT'_tree : T'.IsTree := ⟨hT'_conn, hT'_acyc⟩
    have hcard_W' : Nat.card W' = k + 1 := by
      rw [Nat.card_eq_fintype_card]
      have hcompl : Fintype.card W' = #(Finset.univ.erase x) :=
        Fintype.card_of_subtype (Finset.univ.erase x) (by simp [W'])
      rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard_f]
      rfl
    have hdeg' : ∀ u : V', (k + 1) - 1 ≤ (H.neighborSet u).ncard := fun u ↦
      (by omega : (k + 1) - 1 ≤ (k + 2) - 1).trans (hdeg u)
    obtain ⟨τ'⟩ := isContained_of_isTree_aux (k + 1) hT'_tree hcard_W' hdeg'
    let y' : W' := ⟨y, hy_ne⟩
    let v_y : V' := τ' y'
    let otherVerts : Set W' := {y'}ᶜ
    let imgOther : Set V' := τ' '' otherVerts
    have himg_card : imgOther.ncard ≤ k := by
      have hother_card : otherVerts.ncard = k := by
        have htot := Set.ncard_add_ncard_compl ({y'} : Set W')
        rw [Set.ncard_singleton, hcard_W'] at htot
        dsimp only [otherVerts]
        omega
      exact (Set.ncard_image_le (Set.toFinite _)).trans_eq hother_card
    have hneigh_gt : imgOther.ncard < (H.neighborSet v_y).ncard := by
      have hv_deg := hdeg v_y
      omega
    have hnot_sub : ¬ H.neighborSet v_y ⊆ imgOther := fun hsub ↦
      (Set.ncard_le_ncard hsub (Set.toFinite _)).not_gt hneigh_gt
    obtain ⟨u_x, hu_adj, hu_not_other⟩ := Set.not_subset.mp hnot_sub
    have hu_ne_vy : u_x ≠ v_y := hu_adj.ne.symm
    have hu_not_range : u_x ∉ Set.range τ' := by
      rintro ⟨z, rfl⟩
      by_cases hzy : z = y'
      · subst hzy
        exact hu_ne_vy rfl
      · exact hu_not_other ⟨z, hzy, rfl⟩
    let f : W → V' := fun w ↦ if hw : w = x then u_x else τ' ⟨w, hw⟩
    have hf_inj : Injective f := by
      intro w₁ w₂ hfw
      by_cases hw₁ : w₁ = x
      · by_cases hw₂ : w₂ = x
        · exact hw₁.trans hw₂.symm
        · simp only [f, hw₁, hw₂, ↓reduceDIte] at hfw
          exact False.elim (hu_not_range ⟨⟨w₂, hw₂⟩, hfw.symm⟩)
      · by_cases hw₂ : w₂ = x
        · simp only [f, hw₁, hw₂, ↓reduceDIte] at hfw
          exact False.elim (hu_not_range ⟨⟨w₁, hw₁⟩, hfw⟩)
        · simp only [f, hw₁, hw₂, ↓reduceDIte] at hfw
          exact congrArg Subtype.val (τ'.injective hfw)
    refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
    intro w₁ w₂ hadj
    by_cases hw₁ : w₁ = x
    · by_cases hw₂ : w₂ = x
      · exact absurd (hw₁.trans hw₂.symm) hadj.ne
      · simp only [f, hw₁, hw₂, ↓reduceDIte]
        have hw₂_eq : w₂ = y := hy_uniq w₂ (hw₁ ▸ hadj)
        have hsub_eq : (⟨w₂, hw₂⟩ : W') = y' := Subtype.ext hw₂_eq
        rw [hsub_eq]
        exact hu_adj.symm
    · by_cases hw₂ : w₂ = x
      · simp only [f, hw₁, hw₂, ↓reduceDIte]
        have hw₁_eq : w₁ = y := hy_uniq w₁ (hw₂ ▸ hadj.symm)
        have hsub_eq : (⟨w₁, hw₁⟩ : W') = y' := Subtype.ext hw₁_eq
        rw [hsub_eq]
        exact hu_adj
      · simp only [f, hw₁, hw₂, ↓reduceDIte]
        exact τ'.toHom.map_adj hadj

/-- Deterministic tree containment from minimum degree: every nonempty finite graph `H` of minimum
degree at least `Nat.card W - 1` contains an isomorphic copy (`T ⊑ H`) of every tree `T` on `W`. -/
theorem isContained_of_isTree_of_minDegree_ge {V' : Type*} [Finite V'] [Nonempty V']
    {H : SimpleGraph V'} {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsTree)
    (hdeg : ∀ u : V', Nat.card W - 1 ≤ (H.neighborSet u).ncard) :
    T ⊑ H :=
  isContained_of_isTree_aux (Nat.card W) hT rfl hdeg

/-- Deterministic edge-threshold tree containment: for any `t`-vertex tree `T` (`t ≥ 2`), every
finite graph `G` on `V` satisfying `(t - 2) * Fintype.card V < G.edgeSet.ncard` contains a copy of
`T` (`T ⊑ G`). -/
theorem isContained_of_isTree_of_edges_gt {V : Type*} [Fintype V] {G : SimpleGraph V}
    {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsTree) (ht : 2 ≤ Nat.card W)
    (hedges : (Nat.card W - 2) * Fintype.card V < G.edgeSet.ncard) :
    T ⊑ G := by
  have hd_pos : 1 ≤ Nat.card W - 1 := by omega
  have hsub : Nat.card W - 1 - 1 = Nat.card W - 2 := by omega
  rw [← hsub] at hedges
  obtain ⟨S, hS_ne, hS_deg⟩ := exists_induce_minDegree_ge_of_edges G hd_pos hedges
  have : Nonempty ↥(S : Set V) := by
    rcases hS_ne with ⟨v, hv⟩
    exact ⟨⟨v, hv⟩⟩
  obtain ⟨τS⟩ := isContained_of_isTree_of_minDegree_ge hT hS_deg
  exact ⟨(Embedding.induce (S : Set V)).toCopy.comp τS⟩

end TreeEmbedding

/-! ### 3. Quantitative and Asymptotic Lemma 3 -/

section TreeContainmentProb

/-- Quantitative finite-`n` tree containment bound: for every finite tree `T` on `t ≥ 2` vertices,
`n ≥ 2`, and `p : unitInterval` with `4 * t ≤ (n - 1) * p`,
`ℙ(T ⊑ G) ≥ 1 - exp(-(1 / 64) * n ^ 2 * p)`. -/
theorem prob_contains_tree_ge_of_np {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (ht : 2 ≤ Nat.card W) {n : ℕ} (hn : 2 ≤ n) {p : unitInterval}
    (hnp : 4 * (Nat.card W : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (p : ℝ)) :
    1 - Real.exp (-(1 / 64 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ)) ≤
      G(Fin n, p).real {G | T ⊑ G} := by
  have hp_nn : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmeas_ind : ∀ e : NonDiagPair (Fin n), AEMeasurable (edgeIndicator e) G(Fin n, p) :=
    fun e ↦ (show Measurable (edgeIndicator e) from
      fun s _ ↦ (Set.toFinite (edgeIndicator e ⁻¹' s)).measurableSet).aemeasurable
  have h01 : ∀ e ∈ (Finset.univ : Finset (NonDiagPair (Fin n))),
      ∀ᵐ G ∂G(Fin n, p), edgeIndicator e G ∈ Set.Icc (0 : ℝ) 1 :=
    fun e _ ↦ Filter.Eventually.of_forall (edgeIndicator_mem_Icc e)
  set μ : ℝ := ∑ e ∈ (Finset.univ : Finset (NonDiagPair (Fin n))),
    ∫ G, edgeIndicator e G ∂G(Fin n, p)
  have hμ_eq : μ = (1 / 2 : ℝ) * (n : ℝ) * (((n - 1 : ℕ) : ℝ) * (p : ℝ)) := by
    dsimp only [μ]
    rw [expected_sum_all_edges]
    have h2 := two_mul_card_nonDiagPair (Fin n)
    rw [Fintype.card_fin] at h2
    have h2_r : (2 : ℝ) * (Fintype.card (NonDiagPair (Fin n)) : ℝ) =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    nlinarith
  have hμ_ge_quarter : (1 / 4 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ) ≤ μ := by
    have hn1_ge : (1 / 2 : ℝ) * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
      linarith
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn1_ge (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ))) hp_nn
    rw [hμ_eq]
    nlinarith
  have hcompl_sub : {G : SimpleGraph (Fin n) | T ⊑ G}ᶜ ⊆
      {G : SimpleGraph (Fin n) |
        ∑ e ∈ (Finset.univ : Finset (NonDiagPair (Fin n))), edgeIndicator e G ≤
          (1 - (1 / 2 : ℝ)) * μ} := by
    intro G hG
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hG ⊢
    have hle_edges : G.edgeSet.ncard ≤ (Nat.card W - 2) * n := by
      by_contra hgt
      push Not at hgt
      have hgt' : (Nat.card W - 2) * Fintype.card (Fin n) < G.edgeSet.ncard := by
        simpa using hgt
      exact hG (isContained_of_isTree_of_edges_gt hT ht hgt')
    have hreal_edges : (G.edgeSet.ncard : ℝ) ≤ ((Nat.card W - 2 : ℕ) : ℝ) * (n : ℝ) := by
      exact_mod_cast hle_edges
    have hsub_lt : ((Nat.card W - 2 : ℕ) : ℝ) < (Nat.card W : ℝ) := by
      exact_mod_cast (by omega : Nat.card W - 2 < Nat.card W)
    have hhalf_μ : (Nat.card W : ℝ) * (n : ℝ) ≤ (1 - (1 / 2 : ℝ)) * μ := by
      rw [hμ_eq]
      nlinarith
    rw [← edgeSet_ncard_eq_sum_edgeIndicator G]
    nlinarith
  have hlo := indep_unit_sum_lower_tail (iIndepFun_edgeIndicator (Fin n) p) hmeas_ind h01
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hexp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 / 4) * μ) ≤
      Real.exp (-(1 / 64 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ)) := by
    apply Real.exp_le_exp.mpr
    linarith [hμ_ge_quarter]
  have hcompl_le : G(Fin n, p).real {G : SimpleGraph (Fin n) | T ⊑ G}ᶜ ≤
      Real.exp (-(1 / 64 : ℝ) * (n : ℝ) ^ 2 * (p : ℝ)) :=
    (measureReal_mono hcompl_sub).trans (hlo.trans hexp_le)
  have hc := probReal_compl_eq_one_sub
    (μ := G(Fin n, p)) (Set.toFinite {G : SimpleGraph (Fin n) | T ⊑ G}).measurableSet
  linarith

/-- Tree subgraph probability bound (`\label{t_lem}`, `con_col24.tex:516-521`):
for every integer `t ≥ 2`, there exists a constant `C = C(t) > 0` depending only on `t` (and not on
the choice of `t`-vertex tree `T`) such that whenever `p = o(1)` and `n * p → ∞` as `n → ∞`,
`ℙ(T ⊑ G(Fin n, p n)) ≥ 1 - exp(-C * n ^ 2 * p n)` for all sufficiently large `n`. -/
theorem tree_subgraph_prob_bound {t : ℕ} (ht : 2 ≤ t) :
    ∃ C > 0, ∀ {W : Type*} [Fintype W], Fintype.card W = t →
      ∀ (T : SimpleGraph W), T.IsTree →
      ∀ (p : ℕ → unitInterval),
        Tendsto (fun n ↦ (p n : ℝ)) atTop (nhds 0) →
        Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop →
        ∀ᶠ (n : ℕ) in atTop,
          1 - Real.exp (-C * (n : ℝ) ^ 2 * (p n : ℝ)) ≤
            G(Fin n, p n).real {G | T ⊑ G} := by
  refine ⟨1 / 64, by norm_num, fun {W} _ hW T hT p hp_zero hnp_inf ↦ ?_⟩
  have hev_p : ∀ᶠ n : ℕ in atTop, (p n : ℝ) < 1 :=
    hp_zero.eventually (Iio_mem_nhds zero_lt_one)
  have hev_np : ∀ᶠ n : ℕ in atTop, 4 * (t : ℝ) + 1 ≤ (n : ℝ) * (p n : ℝ) :=
    hnp_inf.eventually (eventually_ge_atTop _)
  have hev_n2 : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  filter_upwards [hev_p, hev_np, hev_n2] with n hpn1 hnpn hn2
  have hcardW : Nat.card W = t := by simpa [Nat.card_eq_fintype_card] using hW
  have htW : 2 ≤ Nat.card W := by omega
  have hn1_np : 4 * (Nat.card W : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (p n : ℝ) := by
    have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
    rw [hcardW, hc, sub_mul, one_mul]
    linarith
  simpa using prob_contains_tree_ge_of_np hT htW hn2 hn1_np

/-- Specialization of `tree_subgraph_prob_bound` to the rooted nearly-regular tree
`T_{l,t}` (`\label{fig_tree}`, `con_col24.tex:524`). -/
theorem rootedNearlyRegularTree_prob_bound {l t : ℕ} (hl : 1 ≤ l) (ht : 1 ≤ t)
    {p : ℕ → unitInterval} (hp_zero : Tendsto (fun n ↦ (p n : ℝ)) atTop (nhds 0))
    (hnp_inf : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    ∃ C > 0, ∀ᶠ (n : ℕ) in atTop,
      1 - Real.exp (-C * (n : ℝ) ^ 2 * (p n : ℝ)) ≤
        G(Fin n, p n).real {G | rootedNearlyRegularTree l t ⊑ G} := by
  have hcard_ge2 : 2 ≤ Fintype.card (RootedTreeVert l t) := by
    have hdeg := root_degree_rootedNearlyRegularTree hl t
    have hsub : (rootedNearlyRegularTree l t).neighborSet (rootedTreeRoot l t) ⊆
        ({rootedTreeRoot l t}ᶜ : Set (RootedTreeVert l t)) := by
      intro v hv heq
      rw [Set.mem_singleton_iff] at heq
      subst heq
      exact (rootedNearlyRegularTree l t).loopless.irrefl _ hv
    have hcompl_card : t ≤ ({rootedTreeRoot l t}ᶜ : Set (RootedTreeVert l t)).ncard :=
      hdeg.symm.le.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
    have htot := Set.ncard_add_ncard_compl ({rootedTreeRoot l t} : Set (RootedTreeVert l t))
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at htot
    omega
  obtain ⟨C, hC_pos, hbound⟩ := tree_subgraph_prob_bound hcard_ge2
  exact ⟨C, hC_pos,
    hbound rfl (rootedNearlyRegularTree l t) (isTree_rootedNearlyRegularTree l t)
      p hp_zero hnp_inf⟩

end TreeContainmentProb

end Papers.arxiv_2311_11733
