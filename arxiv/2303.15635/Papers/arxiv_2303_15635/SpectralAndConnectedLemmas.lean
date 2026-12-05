module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dheer Noal Desai, "Spectral Turán problems
   for intersecting even cycles", arXiv:2303.15635, https://arxiv.org/abs/2303.15635, DOI:
   https://doi.org/10.1016/j.laa.2023.11.018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteMaxDegree.ConlonLee
public import PaperLib.Combinatorics.SpectralGraph.NonnegMatrixBounds
public import Papers.arxiv_2303_15635.Definitions
public import Papers.arxiv_2303_15635.FourCycleSpex
public import Papers.arxiv_2303_15635.TemplatePathLemmas

import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Bounds, Turán Bounds, and Connectedness (`arXiv:2303.15635`, Section 3)

This module formalizes the Section 3 spectral lower/upper bounds, degree-square bounds, Turán
number bounds, and connectedness / minimum-entry results used by
`Papers.arxiv_2303_15635.PrelimLemmas`, under standard Lean axioms.

## Main declarations

- `le_adjSpectralRadius_of_le_mulVec`
- `le_adjSpectralRadius_induce_of_le_mulVec`
- `sum_sq_degree_le_of_free_intersectingEvenCycle`
- `sum_sq_degree_lt_of_free_intersectingEvenCycle`
- `adjSpectralRadius_snkGraph_eq`
- `sqrt_mul_le_adjSpectralRadius_snkGraph`
- `adjSpectralRadius_snkGraph_lt_snkPlusGraph`
- `adjSpectralRadius_snkGraph_lt_fnkGraph`
- `adjSpectralRadius_lt_sqrt_mul_of_free_intersectingEvenCycle`
- `sqrt_kappa_mul_le_adjSpectralRadius_of_free_templates`
- `sqrt_kappa_mul_le_adjSpectralRadius_of_isSpexExtremal`
- `adjSpectralRadius_snkGraph_le_of_isSpexExtremal`
- `extremalNumber_le_const_rpow_of_isContained_iec`
- `extremalNumber_intersectingEvenCycle_le_const_rpow`
- `exists_const_delta_extremalNumber_le_of_isContained_iec_free_c4`
- `exists_const_delta_extremalNumber_intersectingEvenCycle_le`
- `connected_and_inv_adjSpectralRadius_le_of_isSpexExtremal_intersectingEvenCycle`
- `connected_and_inv_adjSpectralRadius_le_of_isSpexExtremal_card_lt`

## Source correspondence

Corresponds to `main.tex`, Section 3 (`lines 217–385, 483–513`):
- `\label{lower bound for spectral radius of nonnegative matrices}`:
  `le_adjSpectralRadius_of_le_mulVec`, `le_adjSpectralRadius_induce_of_le_mulVec`.
- `\label{theorem degree squares}`: `sum_sq_degree_le_of_free_intersectingEvenCycle`,
  `sum_sq_degree_lt_of_free_intersectingEvenCycle`.
- `\label{bounds on lambda}`: `adjSpectralRadius_lt_sqrt_mul_of_free_intersectingEvenCycle`,
  `sqrt_kappa_mul_le_adjSpectralRadius_of_isSpexExtremal`.
- `\label{extremal containing C4}`: `extremalNumber_intersectingEvenCycle_le_const_rpow`.
- `\label{bounds on turan number for 1-subdivisions}`, `\label{extremal not containing C4}`:
  `exists_const_delta_extremalNumber_intersectingEvenCycle_le`.
- `\label{G is connected}`, `\label{remark for G is connected}`:
  `connected_and_inv_adjSpectralRadius_le_of_isSpexExtremal_intersectingEvenCycle`,
  `connected_and_inv_adjSpectralRadius_le_of_isSpexExtremal_card_lt`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers.arxiv_2303_15635.PrelimLemmas`.
-/

public section

namespace Papers.arxiv_2303_15635

open Finset SimpleGraph
open scoped Matrix

section SpectralLowerAndDegreeSquares

/-- Nonnegative-matrix spectral lower bound for finite simple graphs: if `y ≠ 0` is nonnegative
and `∀ v, c * y v ≤ ∑ u ∈ G.neighborFinset v, y u`, then `c ≤ G.adjSpectralRadius`. -/
theorem le_adjSpectralRadius_of_le_mulVec {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {y : V → ℝ} (hy : ∀ v, 0 ≤ y v) (hy0 : y ≠ 0) {c : ℝ}
    (hcy : ∀ v, c * y v ≤ ∑ u ∈ G.neighborFinset v, y u) :
    c ≤ G.adjSpectralRadius := by
  have hnn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [adjMatrix_apply]; split_ifs <;> norm_num
  refine Matrix.le_realSpectralRadius_of_le_mulVec hnn hy hy0 fun v ↦ ?_
  simpa [adjMatrix_mulVec_apply] using hcy v

/-- Induced-subgraph spectral lower bound: if `y` is nonnegative on `S`, nonzero at some `v ∈ S`,
and `∀ v ∈ S, c * y v ≤ ∑ u ∈ S ∩ G.neighborFinset v, y u`, then
`c ≤ (G.induce (S : Set V)).adjSpectralRadius`. -/
theorem le_adjSpectralRadius_induce_of_le_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] {y : V → ℝ}
    (hy : ∀ v ∈ S, 0 ≤ y v) (hy0 : ∃ v ∈ S, y v ≠ 0) {c : ℝ}
    (hcy : ∀ v ∈ S, c * y v ≤ ∑ u ∈ S ∩ G.neighborFinset v, y u) :
    c ≤ (G.induce (S : Set V)).adjSpectralRadius := by
  classical
  let H := G.induce (S : Set V)
  let yS : S → ℝ := fun v ↦ y v.1
  obtain ⟨v₀, hv₀S, hv₀⟩ := hy0
  have hyS0 : yS ≠ 0 := Function.ne_iff.mpr ⟨⟨v₀, hv₀S⟩, hv₀⟩
  have hle := le_adjSpectralRadius_of_le_mulVec (G := H) (y := yS) (fun v ↦ hy v.1 v.2) hyS0
    (c := c) fun v ↦ ?_
  · exact hle.trans_eq (adjSpectralRadius_congr _ _)
  · have hmap : (H.neighborFinset v).image Subtype.val = S ∩ G.neighborFinset v.1 := by
      ext u; simp only [Finset.mem_image, H.mem_neighborFinset, Finset.mem_inter,
        G.mem_neighborFinset, Subtype.exists, H, comap_adj, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨a, ha, hadj, haeq⟩ ↦ ⟨haeq ▸ ha, haeq ▸ hadj⟩,
        fun ⟨huS, hadj⟩ ↦ ⟨u, huS, hadj, rfl⟩⟩
    have hsum : ∑ u ∈ H.neighborFinset v, yS u = ∑ u ∈ S ∩ G.neighborFinset v.1, y u := by
      rw [← hmap, Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h]
    rw [hsum]
    exact hcy v.1 v.2

/-- Repaired degree-square inequality: for `1 ≤ t`, `∀ i, 2 ≤ k i`, and any
`(intersectingEvenCycle k)`-free graph `G`,
`∑ u, (G.degree u : ℝ) ^ 2 ≤ (4 * κ + t - 1) * (|V| - 1) * |V|`. -/
theorem sum_sq_degree_le_of_free_intersectingEvenCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hfree : (intersectingEvenCycle k).Free G) :
    ∑ u : V, (G.degree u : ℝ) ^ 2 ≤
      ((4 * kappaVal k + t - 1 : ℕ) : ℝ) * ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · have hV1 : 1 ≤ Fintype.card V := Fintype.card_pos
    have hκ : 1 ≤ kappaVal k := le_trans ht (le_kappaVal_of_two_le hk)
    have hswap : ∑ u : V, G.degree u ^ 2 = ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v := by
      have h1 : ∀ v : V, G.degree v ^ 2 = ∑ _u ∈ G.neighborFinset v, G.degree v := fun v ↦ by
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, sq]
      rw [Finset.sum_congr rfl fun v _ ↦ h1 v]
      simp_rw [G.neighborFinset_eq_filter, Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        simp only [G.adj_comm]
    have h_u : ∀ u : V, 2 * ∑ v ∈ G.neighborFinset u, G.degree v ≤
        (4 * kappaVal k + t) * G.degree u + (4 * kappaVal k + t - 2) * (Fintype.card V - 1) := by
      intro u
      have hsub := sum_degree_sub_one_neighborFinset_le_of_free_intersectingEvenCycle ht hk hfree u
      have hid : ∑ v ∈ G.neighborFinset u, G.degree v =
          (∑ v ∈ G.neighborFinset u, (G.degree v - 1)) + G.degree u := by
        rw [← G.card_neighborFinset_eq_degree u]
        have hpos : ∀ v ∈ G.neighborFinset u, G.degree v = (G.degree v - 1) + 1 := fun v hv ↦ by
          have : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).mpr
            ⟨u, ((G.mem_neighborFinset u v).mp hv).symm⟩
          omega
        rw [Finset.sum_congr rfl hpos, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          mul_one]
      have h42 : 4 * kappaVal k + t - 2 + 2 = 4 * kappaVal k + t := by omega
      calc 2 * ∑ v ∈ G.neighborFinset u, G.degree v
          = 2 * ∑ v ∈ G.neighborFinset u, (G.degree v - 1) + 2 * G.degree u := by rw [hid]; ring
        _ ≤ (4 * kappaVal k + t - 2) * (G.degree u + (Fintype.card V - 1)) + 2 * G.degree u := by
            gcongr
        _ = (4 * kappaVal k + t - 2 + 2) * G.degree u +
              (4 * kappaVal k + t - 2) * (Fintype.card V - 1) := by ring
        _ = (4 * kappaVal k + t) * G.degree u +
              (4 * kappaVal k + t - 2) * (Fintype.card V - 1) := by rw [h42]
    have h2e : 2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
      have h1 := G.card_edgeFinset_le_card_choose_two
      rw [Nat.choose_two_right] at h1
      have := Nat.div_mul_le_self (Fintype.card V * (Fintype.card V - 1)) 2
      omega
    have hsum_deg := G.sum_degrees_eq_twice_card_edges
    have hnat : 2 * ∑ u : V, G.degree u ^ 2 ≤
        2 * ((4 * kappaVal k + t - 1) * (Fintype.card V - 1) * Fintype.card V) := by
      calc 2 * ∑ u : V, G.degree u ^ 2
          = ∑ u : V, 2 * ∑ v ∈ G.neighborFinset u, G.degree v := by
            rw [hswap, Finset.mul_sum]
        _ ≤ ∑ u : V, ((4 * kappaVal k + t) * G.degree u +
              (4 * kappaVal k + t - 2) * (Fintype.card V - 1)) :=
            Finset.sum_le_sum fun u _ ↦ h_u u
        _ = (4 * kappaVal k + t) * (2 * G.edgeFinset.card) +
              (4 * kappaVal k + t - 2) * (Fintype.card V - 1) * Fintype.card V := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_deg, Finset.sum_const,
              Finset.card_univ, smul_eq_mul]
            ring
        _ ≤ (4 * kappaVal k + t) * (Fintype.card V * (Fintype.card V - 1)) +
              (4 * kappaVal k + t - 2) * (Fintype.card V - 1) * Fintype.card V := by gcongr
        _ = 2 * ((4 * kappaVal k + t - 1) * (Fintype.card V - 1) * Fintype.card V) := by
            have h41 : 4 * kappaVal k + t + (4 * kappaVal k + t - 2) =
                2 * (4 * kappaVal k + t - 1) := by omega
            calc (4 * kappaVal k + t) * (Fintype.card V * (Fintype.card V - 1)) +
                  (4 * kappaVal k + t - 2) * (Fintype.card V - 1) * Fintype.card V
                = (4 * kappaVal k + t + (4 * kappaVal k + t - 2)) *
                    ((Fintype.card V - 1) * Fintype.card V) := by ring
              _ = 2 * (4 * kappaVal k + t - 1) * ((Fintype.card V - 1) * Fintype.card V) := by
                    rw [h41]
              _ = 2 * ((4 * kappaVal k + t - 1) * (Fintype.card V - 1) * Fintype.card V) := by ring
    have hnat' : ∑ u : V, G.degree u ^ 2 ≤
        (4 * kappaVal k + t - 1) * (Fintype.card V - 1) * Fintype.card V := by omega
    have hreal : ∑ u : V, (G.degree u : ℝ) ^ 2 ≤
        ((4 * kappaVal k + t - 1 : ℕ) : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) *
          (Fintype.card V : ℝ) := by exact_mod_cast hnat'
    rwa [Nat.cast_sub hV1, Nat.cast_one] at hreal

/-- Strict degree-square bound (repaired for `2 ≤ |V|`): for `2 ≤ Fintype.card V`, `1 ≤ t`,
`∀ i, 2 ≤ k i`, and any `(intersectingEvenCycle k)`-free graph `G`,
`∑ u, (G.degree u : ℝ) ^ 2 < (4 * κ + t) * (|V| - 1) * |V|`. -/
theorem sum_sq_degree_lt_of_free_intersectingEvenCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hfree : (intersectingEvenCycle k).Free G) (hn : 2 ≤ Fintype.card V) :
    ∑ u : V, (G.degree u : ℝ) ^ 2 <
      ((4 * kappaVal k + t : ℕ) : ℝ) * ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ) := by
  have hle := sum_sq_degree_le_of_free_intersectingEvenCycle ht hk hfree
  have hκ : 1 ≤ kappaVal k := le_trans ht (le_kappaVal_of_two_le hk)
  have hcast : ((4 * kappaVal k + t - 1 : ℕ) : ℝ) = ((4 * kappaVal k + t : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hpos : (0 : ℝ) < ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ) := by
    have hnR : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hn
    nlinarith
  rw [hcast] at hle
  nlinarith

end SpectralLowerAndDegreeSquares

/-! ### 2. Spectral Radius of Extremal Templates (`snkGraph`, `snkPlusGraph`, `fnkGraph`) -/

section ExtremalTemplateSpectra

/-- Exact spectral radius of `snkGraph n κ` (`K_κ ∨ (n - κ) K_1`) for `1 ≤ κ ≤ n`. -/
theorem adjSpectralRadius_snkGraph_eq {n κ : ℕ} (hκ : 1 ≤ κ) (hκn : κ ≤ n) :
    (snkGraph n κ).adjSpectralRadius =
      (((κ : ℝ) - 1) +
        Real.sqrt (((κ : ℝ) - 1) ^ 2 + 4 * (κ : ℝ) * ((n - κ : ℕ) : ℝ))) / 2 := by
  let μ : ℝ := (((κ : ℝ) - 1) +
    Real.sqrt (((κ : ℝ) - 1) ^ 2 + 4 * (κ : ℝ) * ((n - κ : ℕ) : ℝ))) / 2
  by_cases h11 : κ = 1 ∧ n = 1
  · rcases h11 with ⟨rfl, rfl⟩
    have hbot : snkGraph 1 1 = ⊥ := by
      ext a b
      rcases a with a | a <;> rcases b with b | b
      · have hab : a = b := Subsingleton.elim a b
        subst hab; simp
      · exact Fin.elim0 b
      · exact Fin.elim0 a
      · exact Fin.elim0 a
    have hiso_bot : snkGraph 1 1 ≃g (⊥ : SimpleGraph (Fin 1 ⊕ Fin (1 - 1))) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := @fun a b ↦ by
          change (⊥ : SimpleGraph (Fin 1 ⊕ Fin (1 - 1))).Adj a b ↔ (snkGraph 1 1).Adj a b
          rw [← hbot] }
    rw [hiso_bot.adjSpectralRadius_eq, adjSpectralRadius_bot]
    norm_num
  · have hμ_pos : 0 < μ := by
      by_cases hκ2 : 2 ≤ κ
      · have : (1 : ℝ) ≤ (κ : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ2
          linarith
        have := Real.sqrt_nonneg (((κ : ℝ) - 1) ^ 2 + 4 * (κ : ℝ) * ((n - κ : ℕ) : ℝ))
        dsimp [μ]; linarith
      · have hκ1 : κ = 1 := by omega
        have hn2 : 1 ≤ n - κ := by omega
        have hpos_term : 0 < 4 * (κ : ℝ) * ((n - κ : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
          have : (1 : ℝ) ≤ ((n - κ : ℕ) : ℝ) := by exact_mod_cast hn2
          positivity
        have hlt_sq : ((κ : ℝ) - 1) ^ 2 <
            ((κ : ℝ) - 1) ^ 2 + 4 * (κ : ℝ) * ((n - κ : ℕ) : ℝ) := by linarith
        have hlt_sqrt : |(κ : ℝ) - 1| <
            Real.sqrt (((κ : ℝ) - 1) ^ 2 + 4 * (κ : ℝ) * ((n - κ : ℕ) : ℝ)) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
        have := neg_abs_le ((κ : ℝ) - 1)
        dsimp [μ]; linarith
    let v : Fin κ ⊕ Fin (n - κ) → ℝ := fun
      | .inl _ => μ
      | .inr _ => (κ : ℝ)
    have hv_nn : ∀ i, 0 ≤ v i := fun i ↦ by
      cases i
      · exact hμ_pos.le
      · positivity
    have hv_ne : v ≠ 0 := Function.ne_iff.mpr ⟨.inl ⟨0, hκ⟩, hμ_pos.ne'⟩
    have hμ_sq : μ ^ 2 = ((κ : ℝ) - 1) * μ + (κ : ℝ) * ((n - κ : ℕ) : ℝ) := by
      have hdisc_nn : 0 ≤ ((κ : ℝ) - 1) ^ 2 + 4 * (κ : ℝ) * ((n - κ : ℕ) : ℝ) := by positivity
      have h2μ : (2 * μ - ((κ : ℝ) - 1)) ^ 2 =
          ((κ : ℝ) - 1) ^ 2 + 4 * (κ : ℝ) * ((n - κ : ℕ) : ℝ) := by
        have hsub : 2 * μ - ((κ : ℝ) - 1) =
            Real.sqrt (((κ : ℝ) - 1) ^ 2 + 4 * (κ : ℝ) * ((n - κ : ℕ) : ℝ)) := by
          dsimp [μ]; ring
        rw [hsub, Real.sq_sqrt hdisc_nn]
      linarith
    have heig : (snkGraph n κ).adjMatrix ℝ *ᵥ v = μ • v := by
      ext i
      rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      cases i with
      | inl a =>
        have hnb : (snkGraph n κ).neighborFinset (.inl a) =
            ((Finset.univ.erase a).image Sum.inl) ∪
              ((Finset.univ : Finset (Fin (n - κ))).image Sum.inr) := by
          ext w; rcases w with a' | b'
          · simp [mem_neighborFinset, snkGraph_adj_inl_inl, eq_comm]
          · simp [mem_neighborFinset]
        have hdisj : Disjoint ((Finset.univ.erase a).image Sum.inl)
            ((Finset.univ : Finset (Fin (n - κ))).image Sum.inr) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨b', _, h⟩ := Finset.mem_image.mp hx2
          cases h
        rw [hnb, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
          Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
        simp only [v, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Nat.cast_sub hκ, Nat.cast_one]
        nlinarith [hμ_sq]
      | inr b =>
        have hnb : (snkGraph n κ).neighborFinset (.inr b) =
            (Finset.univ : Finset (Fin κ)).image Sum.inl := by
          ext w; rcases w with a' | b' <;> simp [mem_neighborFinset]
        rw [hnb, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
        simp only [v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    exact ((connected_snkGraph hκ).eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
      hv_nn hv_ne heig).symm

/-- For `2 ≤ κ ≤ n` and `κ ^ 3 ≤ (κ - 1) ^ 2 * n`, `√(κ * n) ≤ (snkGraph n κ).adjSpectralRadius`.
-/
theorem sqrt_mul_le_adjSpectralRadius_snkGraph {n κ : ℕ} (hκ : 2 ≤ κ) (hκn : κ ≤ n)
    (hle : κ ^ 3 ≤ (κ - 1) ^ 2 * n) :
    Real.sqrt ((κ : ℝ) * (n : ℝ)) ≤ (snkGraph n κ).adjSpectralRadius := by
  rw [adjSpectralRadius_snkGraph_eq (by omega) hκn]
  set s := Real.sqrt ((κ : ℝ) * (n : ℝ))
  have hs_sq : s ^ 2 = (κ : ℝ) * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hleR : (κ : ℝ) ^ 3 ≤ ((κ : ℝ) - 1) ^ 2 * (n : ℝ) := by
    have : ((κ ^ 3 : ℕ) : ℝ) ≤ (((κ - 1) ^ 2 * n : ℕ) : ℝ) := Nat.cast_le.mpr hle
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one] at this
  have hκpos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast (by omega : 0 < κ)
  have hκ1_pos : (0 : ℝ) < (κ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
    linarith
  have hs_ge : (κ : ℝ) ^ 2 ≤ ((κ : ℝ) - 1) * s := by
    have hsq : ((κ : ℝ) ^ 2) ^ 2 ≤ (((κ : ℝ) - 1) * s) ^ 2 := by
      rw [mul_pow, hs_sq]; nlinarith
    exact le_of_pow_le_pow_left₀ (by positivity) (by positivity) hsq
  have hsub_sq : (2 * s - ((κ : ℝ) - 1)) ^ 2 ≤
      ((κ : ℝ) - 1) ^ 2 + 4 * (κ : ℝ) * ((n - κ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hκn]
    nlinarith [hs_sq, hs_ge]
  have hsqrt := Real.le_sqrt_of_sq_le hsub_sq
  linarith

/-- For `1 ≤ κ` and `κ + 2 ≤ n`, `(snkGraph n κ).adjSpectralRadius <
(snkPlusGraph n κ).adjSpectralRadius`. -/
theorem adjSpectralRadius_snkGraph_lt_snkPlusGraph {n κ : ℕ} (hκ : 1 ≤ κ) (hn : κ + 2 ≤ n) :
    (snkGraph n κ).adjSpectralRadius < (snkPlusGraph n κ).adjSpectralRadius := by
  refine (connected_snkGraph hκ).adjSpectralRadius_lt_of_lt_left
    (lt_of_le_of_ne (snkGraph_le_snkPlusGraph n κ) fun heq ↦ ?_)
  have hadj : (snkPlusGraph n κ).Adj (.inr ⟨0, by omega⟩) (.inr ⟨1, by omega⟩) := by
    simp [snkPlusGraph_adj_inr_inr]
  rw [← heq] at hadj
  simp at hadj

/-- For `1 ≤ κ` and `κ + 2 ≤ n`, `(snkGraph n κ).adjSpectralRadius <
(fnkGraph n κ).adjSpectralRadius`. -/
theorem adjSpectralRadius_snkGraph_lt_fnkGraph {n κ : ℕ} (hκ : 1 ≤ κ) (hn : κ + 2 ≤ n) :
    (snkGraph n κ).adjSpectralRadius < (fnkGraph n κ).adjSpectralRadius :=
  (adjSpectralRadius_snkGraph_lt_snkPlusGraph hκ hn).trans_le
    (adjSpectralRadius_mono (snkPlusGraph_le_fnkGraph n κ))

end ExtremalTemplateSpectra

/-! ### 3. Section 3 Spectral Bounds and Turán Number Bounds -/

section SpectralAndTuranBounds

/-- Upper bound on `λ(G)` (repaired for `2 ≤ |V|`): for `1 ≤ t`, `∀ i, 2 ≤ k i`, and any
`(intersectingEvenCycle k)`-free graph `G` with `2 ≤ |V|`,
`λ(G) < √((4κ + t)(|V| - 1)) < √(5κ |V|)`. -/
theorem adjSpectralRadius_lt_sqrt_mul_of_free_intersectingEvenCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hfree : (intersectingEvenCycle k).Free G) (hn : 2 ≤ Fintype.card V) :
    G.adjSpectralRadius <
        Real.sqrt (((4 * kappaVal k + t : ℕ) : ℝ) * ((Fintype.card V : ℝ) - 1)) ∧
      Real.sqrt (((4 * kappaVal k + t : ℕ) : ℝ) * ((Fintype.card V : ℝ) - 1)) <
        Real.sqrt (5 * (kappaVal k : ℝ) * (Fintype.card V : ℝ)) := by
  classical
  have hκ : 1 ≤ kappaVal k := le_trans ht (le_kappaVal_of_two_le hk)
  have ht_le_κ : t ≤ kappaVal k := le_kappaVal_of_two_le hk
  have hdeg_sum : ∀ u : V, ∑ v ∈ G.neighborFinset u, G.degree v ≤
      (4 * kappaVal k + t - 1) * (Fintype.card V - 1) := by
    intro u
    have hsub := sum_degree_sub_one_neighborFinset_le_of_free_intersectingEvenCycle ht hk hfree u
    have hid : ∑ v ∈ G.neighborFinset u, G.degree v =
        (∑ v ∈ G.neighborFinset u, (G.degree v - 1)) + G.degree u := by
      rw [← G.card_neighborFinset_eq_degree u]
      have hpos : ∀ v ∈ G.neighborFinset u, G.degree v = (G.degree v - 1) + 1 := fun v hv ↦ by
        have := (G.degree_pos_iff_exists_adj v).mpr ⟨u, ((G.mem_neighborFinset u v).mp hv).symm⟩
        omega
      rw [Finset.sum_congr rfl hpos, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        mul_one]
    have hdu : G.degree u ≤ Fintype.card V - 1 := by
      rw [← G.card_neighborFinset_eq_degree u]
      have hsub' : G.neighborFinset u ⊆ Finset.univ.erase u := fun v hv ↦
        Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset u v).mp hv)).symm,
          Finset.mem_univ _⟩
      have := Finset.card_le_card hsub'
      rwa [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at this
    have h42 : 4 * kappaVal k + t - 2 + 2 = 4 * kappaVal k + t := by omega
    have h41 : 4 * kappaVal k + t + (4 * kappaVal k + t - 2) =
        2 * (4 * kappaVal k + t - 1) := by omega
    have h2 : 2 * ∑ v ∈ G.neighborFinset u, G.degree v ≤
        2 * ((4 * kappaVal k + t - 1) * (Fintype.card V - 1)) := by
      calc 2 * ∑ v ∈ G.neighborFinset u, G.degree v
          = 2 * ∑ v ∈ G.neighborFinset u, (G.degree v - 1) + 2 * G.degree u := by rw [hid]; ring
        _ ≤ (4 * kappaVal k + t - 2) * (G.degree u + (Fintype.card V - 1)) + 2 * G.degree u := by
            gcongr
        _ = (4 * kappaVal k + t - 2 + 2) * G.degree u +
              (4 * kappaVal k + t - 2) * (Fintype.card V - 1) := by ring
        _ = (4 * kappaVal k + t) * G.degree u +
              (4 * kappaVal k + t - 2) * (Fintype.card V - 1) := by rw [h42]
        _ ≤ (4 * kappaVal k + t) * (Fintype.card V - 1) +
              (4 * kappaVal k + t - 2) * (Fintype.card V - 1) := by gcongr
        _ = (4 * kappaVal k + t + (4 * kappaVal k + t - 2)) * (Fintype.card V - 1) := by ring
        _ = 2 * ((4 * kappaVal k + t - 1) * (Fintype.card V - 1)) := by rw [h41, mul_assoc]
    omega
  have hsq_le := G.adjSpectralRadius_sq_le_of_sum_degree_neighborFinset_le_nat hdeg_sum
  have hcast : (((4 * kappaVal k + t - 1) * (Fintype.card V - 1) : ℕ) : ℝ) =
      (((4 * kappaVal k + t : ℕ) : ℝ) - 1) * ((Fintype.card V : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hsq_le
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hsq_lt : G.adjSpectralRadius ^ 2 <
      ((4 * kappaVal k + t : ℕ) : ℝ) * ((Fintype.card V : ℝ) - 1) := by nlinarith
  have hlt1 : G.adjSpectralRadius <
      Real.sqrt (((4 * kappaVal k + t : ℕ) : ℝ) * ((Fintype.card V : ℝ) - 1)) :=
    Real.lt_sqrt_of_sq_lt hsq_lt
  have hlt2 : Real.sqrt (((4 * kappaVal k + t : ℕ) : ℝ) * ((Fintype.card V : ℝ) - 1)) <
      Real.sqrt (5 * (kappaVal k : ℝ) * (Fintype.card V : ℝ)) := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have h4t : ((4 * kappaVal k + t : ℕ) : ℝ) ≤ 5 * (kappaVal k : ℝ) := by
      exact_mod_cast (by omega : 4 * kappaVal k + t ≤ 5 * kappaVal k)
    have hκpos : (0 : ℝ) < 5 * (kappaVal k : ℝ) := by positivity
    nlinarith
  exact ⟨hlt1, hlt2⟩

private lemma free_of_iso {V₁ V₂ W : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H : SimpleGraph W} (hiso : G₁ ≃g G₂) (hfree : H.Free G₂) : H.Free G₁ := fun ⟨c⟩ ↦
  hfree ⟨⟨hiso ∘ c, fun hab ↦ hiso.map_rel_iff.mpr (c.toHom.map_adj hab)⟩,
    hiso.injective.comp c.injective⟩

/-- General lower bound `√(κ * |V|) ≤ G.adjSpectralRadius` for any `H`-extremal graph `G` when
`4 * κ ≤ |V|` and the corresponding template (`fnkGraph |V| 1` if `κ = 1`, `snkGraph |V| κ` if
`2 ≤ κ`) is `H`-free. -/
theorem sqrt_kappa_mul_le_adjSpectralRadius_of_free_templates {V W : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    (hn : 4 * kappaVal k ≤ Fintype.card V) (hG : G.IsSpexExtremal H)
    (hfree_tmpl : if kappaVal k = 1 then H.Free (fnkGraph (Fintype.card V) 1)
      else H.Free (snkGraph (Fintype.card V) (kappaVal k))) :
    Real.sqrt ((kappaVal k : ℝ) * (Fintype.card V : ℝ)) ≤ G.adjSpectralRadius := by
  classical
  set n := Fintype.card V
  set κ := kappaVal k
  split_ifs at hfree_tmpl with hκ1
  · have hn3 : 3 ≤ n := by omega
    have hsqrt : Real.sqrt (n : ℝ) < (fnkGraph n 1).adjSpectralRadius :=
      sqrt_lt_adjSpectralRadius_fnkGraph_one hn3
    have hcard_eq : Fintype.card (Fin 1 ⊕ Fin (n - 1)) = Fintype.card V := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    let e : V ≃ Fin 1 ⊕ Fin (n - 1) := (Fintype.equivOfCardEq hcard_eq).symm
    let G' : SimpleGraph V := (fnkGraph n 1).comap e.toEmbedding
    have hiso : G' ≃g fnkGraph n 1 :=
      { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hfree' : H.Free G' := free_of_iso hiso hfree_tmpl
    have hle := hG.adjSpectralRadius_le (G' := G') hfree'
    rw [hiso.adjSpectralRadius_eq] at hle
    simpa [hκ1] using hsqrt.le.trans hle
  · have hκ : 1 ≤ κ := le_trans ht (le_kappaVal_of_two_le hk)
    have hκ2 : 2 ≤ κ := by omega
    have hκn : κ ≤ n := by omega
    have hcube : κ ^ 3 ≤ (κ - 1) ^ 2 * n := by
      have hsq : κ ^ 2 ≤ 4 * (κ - 1) ^ 2 := by
        have h2 : κ ≤ 2 * (κ - 1) := by omega
        calc κ ^ 2 = κ * κ := sq κ
          _ ≤ (2 * (κ - 1)) * (2 * (κ - 1)) := Nat.mul_le_mul h2 h2
          _ = 4 * (κ - 1) ^ 2 := by ring
      calc κ ^ 3 = κ ^ 2 * κ := by ring
        _ ≤ (4 * (κ - 1) ^ 2) * κ := Nat.mul_le_mul_right κ hsq
        _ = (κ - 1) ^ 2 * (4 * κ) := by ring
        _ ≤ (κ - 1) ^ 2 * n := Nat.mul_le_mul_left _ hn
    have hsqrt := sqrt_mul_le_adjSpectralRadius_snkGraph hκ2 hκn hcube
    have hcard_eq : Fintype.card (Fin κ ⊕ Fin (n - κ)) = Fintype.card V := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    let e : V ≃ Fin κ ⊕ Fin (n - κ) := (Fintype.equivOfCardEq hcard_eq).symm
    let G' : SimpleGraph V := (snkGraph n κ).comap e.toEmbedding
    have hiso : G' ≃g snkGraph n κ :=
      { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hfree' : H.Free G' := free_of_iso hiso hfree_tmpl
    have hle := hG.adjSpectralRadius_le (G' := G') hfree'
    rw [hiso.adjSpectralRadius_eq] at hle
    exact hsqrt.trans hle

/-- Lower bound on `λ(G)` for any `(intersectingEvenCycle k)`-extremal graph `G` with
`4 * κ ≤ |V|`: `√(κ * |V|) ≤ G.adjSpectralRadius`. -/
theorem sqrt_kappa_mul_le_adjSpectralRadius_of_isSpexExtremal {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hn : 4 * kappaVal k ≤ Fintype.card V)
    (hG : G.IsSpexExtremal (intersectingEvenCycle k)) :
    Real.sqrt ((kappaVal k : ℝ) * (Fintype.card V : ℝ)) ≤ G.adjSpectralRadius := by
  refine sqrt_kappa_mul_le_adjSpectralRadius_of_free_templates ht hk hn hG ?_
  split_ifs with hκ1
  · have ht1 : t = 1 := by
      have := le_kappaVal_of_two_le hk
      omega
    subst ht1
    have hk0 : k = fun _ : Fin 1 ↦ 2 := by
      ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      have hk0' : k 0 - 1 = 1 := by simpa [kappaVal_def] using hκ1
      have := hk 0; omega
    rw [hk0]
    exact free_intersectingEvenCycle_fnkGraph_const_two (Fintype.card V) (le_refl 1)
  · exact free_intersectingEvenCycle_snkGraph (Fintype.card V) ht hk

/-- Comparison `(snkGraph |V| κ).adjSpectralRadius ≤ G.adjSpectralRadius` for any
`(intersectingEvenCycle k)`-extremal graph `G` with `κ ≤ |V|`. -/
theorem adjSpectralRadius_snkGraph_le_of_isSpexExtremal {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hn : kappaVal k ≤ Fintype.card V)
    (hG : G.IsSpexExtremal (intersectingEvenCycle k)) :
    (snkGraph (Fintype.card V) (kappaVal k)).adjSpectralRadius ≤ G.adjSpectralRadius := by
  classical
  set n := Fintype.card V
  set κ := kappaVal k
  have hcard_eq : Fintype.card (Fin κ ⊕ Fin (n - κ)) = Fintype.card V := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  let e : V ≃ Fin κ ⊕ Fin (n - κ) := (Fintype.equivOfCardEq hcard_eq).symm
  let G' : SimpleGraph V := (snkGraph n κ).comap e.toEmbedding
  have hiso : G' ≃g snkGraph n κ := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hfree' : (intersectingEvenCycle k).Free G' :=
    free_of_iso hiso (free_intersectingEvenCycle_snkGraph n ht hk)
  simpa [hiso.adjSpectralRadius_eq] using hG.adjSpectralRadius_le (G' := G') hfree'

private lemma exists_bipartite_maxDegree_two_of_isContained_iec {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {t : ℕ} {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    (hsub : H ⊑ intersectingEvenCycle k) :
    ∃ A B : Finset W, H.IsBipartiteWith (A : Set W) (B : Set W) ∧
      (A : Set W) ∪ (B : Set W) = Set.univ ∧ ∀ y ∈ B, H.degree y ≤ 2 := by
  classical
  obtain ⟨f⟩ := hsub
  let A : Finset W := Finset.univ.filter fun u ↦ f u ∈ iecEvenPart k
  let B : Finset W := Finset.univ.filter fun u ↦ f u ∈ iecOddPart k
  have hbip := isBipartiteWith_intersectingEvenCycle k
  refine ⟨A, B, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Set.disjoint_iff]
    intro x ⟨hxA, hxB⟩
    have hA' : f x ∈ iecEvenPart k := (Finset.mem_filter.mp hxA).2
    have hB' : f x ∈ iecOddPart k := (Finset.mem_filter.mp hxB).2
    exact Set.disjoint_left.mp hbip.1.disjoint hA' hB'
  · intro u v huv
    have hadj := hbip.1.2 (f.toHom.map_adj huv)
    simpa [A, B, Finset.mem_filter, Finset.mem_univ] using hadj
  · ext u
    have hu := Set.ext_iff.mp hbip.2 (f u)
    simpa [A, B, Finset.mem_filter, Finset.mem_univ] using hu
  · intro y hy
    have hyB : f y ∈ iecOddPart k := (Finset.mem_filter.mp hy).2
    rw [← H.card_neighborFinset_eq_degree]
    have himg : (H.neighborFinset y).image f ⊆ (intersectingEvenCycle k).neighborFinset (f y) := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      rw [mem_neighborFinset] at hz ⊢
      exact f.toHom.map_adj hz
    calc #(H.neighborFinset y)
        = #((H.neighborFinset y).image f) := (Finset.card_image_of_injective _ f.injective).symm
      _ ≤ #((intersectingEvenCycle k).neighborFinset (f y)) := Finset.card_le_card himg
      _ = (intersectingEvenCycle k).degree (f y) :=
          (intersectingEvenCycle k).card_neighborFinset_eq_degree (f y)
      _ = 2 := degree_intersectingEvenCycle_oddPart hk hyB

/-- Turán upper bound `ex(n, H) ≤ C * n ^ (3 / 2)` for any `H ⊑ intersectingEvenCycle k`. -/
theorem extremalNumber_le_const_rpow_of_isContained_iec {W : Type*}
    {H : SimpleGraph W} {t : ℕ} {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    (hsub : H ⊑ intersectingEvenCycle k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  classical
  obtain ⟨f⟩ := hsub
  have : Finite W := Finite.of_injective f f.injective
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨A, B, hBip, hcov, hdeg⟩ := exists_bipartite_maxDegree_two_of_isContained_iec hk ⟨f⟩
  simpa only [show (2 : ℝ) - 1 / ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 by norm_num] using
    extremalNumber_le_const_rpow_of_bipartite_maxDegree_le hBip hcov (by decide : 1 ≤ 2) hdeg

/-- Turán upper bound: `ex(n, C_{2k_1,...,2k_t}) ≤ C * n ^ (3 / 2)` whenever
`∀ i, 2 ≤ k i`. -/
theorem extremalNumber_intersectingEvenCycle_le_const_rpow {t : ℕ} (k : Fin t → ℕ)
    (hk : ∀ i, 2 ≤ k i) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (extremalNumber n (intersectingEvenCycle k) : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2) :=
  extremalNumber_le_const_rpow_of_isContained_iec hk (IsContained.refl _)

/-- Conlon–Lee Turán saving `ex(n, H) ≤ C * n ^ (3 / 2 - δ)` for any `C_4`-free graph
`H ⊑ intersectingEvenCycle k`. -/
theorem exists_const_delta_extremalNumber_le_of_isContained_iec_free_c4 {W : Type*}
    {H : SimpleGraph W} {t : ℕ} {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    (hsub : H ⊑ intersectingEvenCycle k) (hfree : (cycleGraph 4).Free H) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2 - δ) := by
  classical
  obtain ⟨f⟩ := hsub
  have : Finite W := Finite.of_injective f f.injective
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨A, B, hBip, hcov, hdeg⟩ := exists_bipartite_maxDegree_two_of_isContained_iec hk ⟨f⟩
  exact exists_const_delta_extremalNumber_le_of_bipartite_maxDegree_two_free_cycleGraph_four
    hBip hcov hdeg hfree

/-- Conlon–Lee Turán saving: when `∀ i, 3 ≤ k i`, there exist `C > 0` and `δ > 0` such that
`ex(n, C_{2k_1,...,2k_t}) ≤ C * n ^ (3 / 2 - δ)`. -/
theorem exists_const_delta_extremalNumber_intersectingEvenCycle_le {t : ℕ} (k : Fin t → ℕ)
    (hk : ∀ i, 3 ≤ k i) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ n : ℕ, (extremalNumber n (intersectingEvenCycle k) : ℝ) ≤
        C * (n : ℝ) ^ ((3 : ℝ) / 2 - δ) :=
  exists_const_delta_extremalNumber_le_of_isContained_iec_free_c4
    (fun i ↦ le_trans (by decide) (hk i)) (IsContained.refl _)
    (free_cycleGraph_four_intersectingEvenCycle hk)

end SpectralAndTuranBounds

/-! ### 4. Connectedness and Minimum Eigenvector Entry -/

section ConnectedAndMinEntry

private lemma one_le_adjSpectralRadius_of_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hpos : 0 < G.adjSpectralRadius) :
    1 ≤ G.adjSpectralRadius := by
  classical
  have hne_bot : G ≠ ⊥ := fun hbot ↦ by
    have hiso : G ≃g (⊥ : SimpleGraph V) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := @fun a b ↦ by
          change (⊥ : SimpleGraph V).Adj a b ↔ G.Adj a b
          rw [← hbot] }
    rw [hiso.adjSpectralRadius_eq, adjSpectralRadius_bot] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨a, b, hab⟩ : ∃ a b : V, G.Adj a b := by
    by_contra! hno
    apply hne_bot
    ext x y; simp [hno x y]
  let y : V → ℝ := fun w ↦ if w = a ∨ w = b then 1 else 0
  refine le_adjSpectralRadius_of_le_mulVec (y := y)
    (fun w ↦ by dsimp [y]; split_ifs <;> norm_num)
    (Function.ne_iff.mpr ⟨a, by simp [y]⟩) fun w ↦ ?_
  dsimp [y]
  split_ifs with hw
  · rcases hw with rfl | rfl
    · have hb : b ∈ G.neighborFinset w := (G.mem_neighborFinset w b).mpr hab
      have hsingle := Finset.single_le_sum (f := fun u ↦ if u = w ∨ u = b then (1 : ℝ) else 0)
        (fun _ _ ↦ by split_ifs <;> norm_num) hb
      simp only [or_true, ↓reduceIte] at hsingle
      linarith
    · have ha : a ∈ G.neighborFinset w := (G.mem_neighborFinset w a).mpr hab.symm
      have hsingle := Finset.single_le_sum (f := fun u ↦ if u = a ∨ u = w then (1 : ℝ) else 0)
        (fun _ _ ↦ by split_ifs <;> norm_num) ha
      simp only [true_or, ↓reduceIte] at hsingle
      linarith
  · rw [mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

private def rerouteLeafSafe {V : Type*} (G : SimpleGraph V) {z v : V} (hne : v ≠ z) :
    SimpleGraph V where
  Adj a b := (a ≠ v ∧ b ≠ v ∧ G.Adj a b) ∨ (a = v ∧ b = z) ∨ (a = z ∧ b = v)
  symm := ⟨fun _ _ hab ↦ by
    rcases hab with ⟨ha, hb, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hb, ha, h.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun a ha ↦ by
    rcases ha with ⟨_, _, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact G.loopless.irrefl a h
    · exact hne h
    · exact hne h.symm⟩

private instance instDecidableRelRerouteLeafSafeAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {z v : V} (hne : v ≠ z) :
    DecidableRel (rerouteLeafSafe G hne).Adj := fun a b ↦
  inferInstanceAs (Decidable ((a ≠ v ∧ b ≠ v ∧ G.Adj a b) ∨ (a = v ∧ b = z) ∨ (a = z ∧ b = v)))

private lemma adjSpectralRadius_lt_deleteIncidence_add_edge {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ}
    (hx_pos : ∀ v, 0 < x v) {z v : V} (hz : x z = 1) (hnadj : ¬ G.Adj z v) (hne : v ≠ z)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hlt : G.adjSpectralRadius * x v < 1) :
    G.adjSpectralRadius < (rerouteLeafSafe G hne).adjSpectralRadius := by
  let G' := rerouteLeafSafe G hne
  have hx_ne : x ≠ 0 := Function.ne_iff.mpr ⟨z, hz ▸ one_ne_zero⟩
  refine adjSpectralRadius_lt_of_quad_sub_pos hx_ne hx_eig ?_
  rw [dotProduct_adjMatrix_sub_mulVec_self_eq_two_mul_sum_sdiff_edgeFinset G G' x]
  have hsdiff_add : G'.edgeFinset \ G.edgeFinset = {s(v, z)} := by
    ext e; rcases e with ⟨a, b⟩
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, mem_edgeFinset, mem_edgeSet,
      Finset.mem_singleton, Sym2.eq_iff]
    simp only [G', rerouteLeafSafe]
    constructor
    · rintro ⟨⟨_, _, h⟩ | h | h, hnot⟩
      · exact False.elim (hnot h)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun h ↦ hnadj h.symm⟩
      · exact ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), hnadj⟩
  have hsdiff_del : G.edgeFinset \ G'.edgeFinset =
      (G.neighborFinset v).image (fun w ↦ s(v, w)) := by
    ext e; rcases e with ⟨a, b⟩
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, mem_edgeFinset, mem_edgeSet,
      Finset.mem_image]
    simp only [G.mem_neighborFinset, Sym2.eq_iff, G', rerouteLeafSafe]
    constructor
    · rintro ⟨hab, hnot⟩
      by_cases hav : a = v
      · subst hav; exact ⟨b, hab, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hbv : b = v
        · subst hbv; exact ⟨a, hab.symm, Or.inr ⟨rfl, rfl⟩⟩
        · exact False.elim (hnot (Or.inl ⟨hav, hbv, hab⟩))
    · rintro ⟨w, hvw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · refine ⟨hvw, ?_⟩
        rintro (⟨hvv, _, _⟩ | ⟨_, hzw⟩ | ⟨hvz, _⟩)
        · exact hvv rfl
        · exact hnadj (hzw ▸ hvw.symm)
        · exact hne hvz
      · refine ⟨hvw.symm, ?_⟩
        rintro (⟨_, hvv, _⟩ | ⟨hwv, _⟩ | ⟨hwz, _⟩)
        · exact hvv rfl
        · exact G.ne_of_adj hvw hwv.symm
        · rw [hwz] at hvw; exact hnadj hvw.symm
  rw [hsdiff_add, hsdiff_del, Finset.sum_singleton, Sym2.lift_mk]
  dsimp only
  rw [hz, mul_one]
  have himg_sum : ∑ e ∈ (G.neighborFinset v).image (fun w ↦ s(v, w)),
      Sym2.lift ⟨fun a b ↦ x a * x b, fun _ _ ↦ mul_comm _ _⟩ e =
      ∑ w ∈ G.neighborFinset v, x v * x w := by
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun w _ ↦ rfl
    · intro w₁ hw₁ w₂ hw₂ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (G.ne_of_adj ((G.mem_neighborFinset v w₂).mp hw₂))
  rw [himg_sum, ← Finset.mul_sum, ← adjSpectralRadius_mul_apply_eq_sum_neighborFinset hx_eig v]
  have hpos_diff : 0 < x v * (1 - G.adjSpectralRadius * x v) :=
    mul_pos (hx_pos v) (sub_pos.mpr hlt)
  linarith

private lemma free_of_reroute_single_leaf {V W : Type*} [Fintype V] [Fintype W]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} (hfree : H.Free G)
    {z w₀ : V} (hcard : Fintype.card W < G.degree z) (S : Set V)
    (hG'_in : ∀ a b, a ∈ S → b ∈ S → G'.Adj a b → G.Adj a b)
    (hG'_supp : ∀ a b, G'.Adj a b → a ∈ insert w₀ S ∧ b ∈ insert w₀ S)
    (hG'_leaf : ∀ b, G'.Adj w₀ b → b = z) :
    H.Free G' := by
  classical
  rintro ⟨f⟩
  let W_ni : Finset W := Finset.univ.filter fun c ↦ ∃ d : W, H.Adj c d
  let W_iso : Finset W := Finset.univ \ W_ni
  have hni_in : ∀ c ∈ W_ni, f c ∈ insert w₀ S := fun c hc ↦ by
    obtain ⟨d, hcd⟩ := (Finset.mem_filter.mp hc).2
    exact (hG'_supp (f c) (f d) (f.toHom.map_adj hcd)).1
  have h_ni_copy : ∃ f_ni : W_ni → V,
      Function.Injective f_ni ∧ ∀ c₁ c₂ : W_ni, H.Adj c₁.1 c₂.1 → G.Adj (f_ni c₁) (f_ni c₂) := by
    by_cases hhit : ∃ a ∈ W_ni, f a = w₀
    · obtain ⟨a, ha_ni, hfa⟩ := hhit
      let used : Finset V := W_ni.image f
      have hused_lt : #used < #(G.neighborFinset z) := by
        rw [G.card_neighborFinset_eq_degree z]
        calc #used ≤ #W_ni := Finset.card_image_le
          _ ≤ Fintype.card W := Finset.card_le_univ _
          _ < G.degree z := hcard
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
        have hsub := Finset.card_le_card_sdiff_add_card (s := G.neighborFinset z) (t := used)
        omega : 0 < #(G.neighborFinset z \ used))
      have hy_nb : G.Adj z y := (G.mem_neighborFinset z y).mp (Finset.mem_sdiff.mp hy).1
      have hy_unused : y ∉ used := (Finset.mem_sdiff.mp hy).2
      let f_ni : W_ni → V := fun c ↦ if c.1 = a then y else f c.1
      refine ⟨f_ni, fun c₁ c₂ heq ↦ ?_, fun c₁ c₂ hadj ↦ ?_⟩
      · dsimp only [f_ni] at heq
        split_ifs at heq with h1 h2
        · exact Subtype.ext (h1.trans h2.symm)
        · exact False.elim (hy_unused (Finset.mem_image.mpr ⟨c₂.1, c₂.2, heq.symm⟩))
        · exact False.elim (hy_unused (Finset.mem_image.mpr ⟨c₁.1, c₁.2, heq⟩))
        · exact Subtype.ext (f.injective heq)
      · have hadj' := f.toHom.map_adj hadj
        dsimp only [f_ni]
        by_cases h1 : c₁.1 = a
        · have h2 : c₂.1 ≠ a := fun h ↦ H.ne_of_adj hadj (h1.trans h.symm)
          simp only [h1, h2, ↓reduceIte]
          have hfc2 : f c₂.1 = z := hG'_leaf (f c₂.1) ((h1 ▸ hfa) ▸ hadj')
          rw [hfc2]
          exact hy_nb.symm
        · by_cases h2 : c₂.1 = a
          · simp only [h1, h2, ↓reduceIte]
            have hfc1 : f c₁.1 = z := hG'_leaf (f c₁.1) ((h2 ▸ hfa) ▸ hadj'.symm)
            rw [hfc1]
            exact hy_nb
          · simp only [h1, h2, ↓reduceIte]
            have hc1S : f c₁.1 ∈ S := by
              rcases Set.mem_insert_iff.mp (hni_in c₁.1 c₁.2) with h | h
              · exact False.elim (h1 (f.injective (h.trans hfa.symm)))
              · exact h
            have hc2S : f c₂.1 ∈ S := by
              rcases Set.mem_insert_iff.mp (hni_in c₂.1 c₂.2) with h | h
              · exact False.elim (h2 (f.injective (h.trans hfa.symm)))
              · exact h
            exact hG'_in (f c₁.1) (f c₂.1) hc1S hc2S hadj'
    · push Not at hhit
      refine ⟨fun c ↦ f c.1, fun c₁ c₂ heq ↦ Subtype.ext (f.injective heq), fun c₁ c₂ hadj ↦ ?_⟩
      have hc1S : f c₁.1 ∈ S := by
        rcases Set.mem_insert_iff.mp (hni_in c₁.1 c₁.2) with h | h
        · exact False.elim (hhit c₁.1 c₁.2 h)
        · exact h
      have hc2S : f c₂.1 ∈ S := by
        rcases Set.mem_insert_iff.mp (hni_in c₂.1 c₂.2) with h | h
        · exact False.elim (hhit c₂.1 c₂.2 h)
        · exact h
      exact hG'_in (f c₁.1) (f c₂.1) hc1S hc2S (f.toHom.map_adj hadj)
  obtain ⟨f_ni, hf_ni_inj, hf_ni_adj⟩ := h_ni_copy
  let used_ni : Finset V := (Finset.univ : Finset W_ni).image f_ni
  let rem_V : Finset V := Finset.univ \ used_ni
  have hcard_iso : Fintype.card W_iso ≤ Fintype.card rem_V := by
    rw [Fintype.card_coe, Fintype.card_coe]
    have h1 : #W_iso + #W_ni = Fintype.card W := by
      simpa [W_iso] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W_ni)
    have h2 : #used_ni = #W_ni := by
      rw [Finset.card_image_of_injective _ hf_ni_inj, Finset.card_univ, Fintype.card_coe]
    have h3 : #rem_V + #used_ni = Fintype.card V := by
      simpa [rem_V] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ used_ni)
    have h4 : G.degree z < Fintype.card V := by
      rw [← G.card_neighborFinset_eq_degree z]
      have hsub : G.neighborFinset z ⊆ Finset.univ.erase z := fun y hy ↦
        Finset.mem_erase.mpr
          ⟨(G.ne_of_adj ((G.mem_neighborFinset z y).mp hy)).symm, Finset.mem_univ _⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ] at this
      have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨z⟩
      omega
    omega
  obtain ⟨g_iso⟩ : Nonempty (W_iso ↪ rem_V) := Function.Embedding.nonempty_of_card_le hcard_iso
  let f_full : W → V := fun c ↦
    if hc : c ∈ W_ni then f_ni ⟨c, hc⟩
    else (g_iso ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩⟩).1
  have hf_full_inj : Function.Injective f_full := by
    intro c₁ c₂ heq
    dsimp only [f_full] at heq
    by_cases h1 : c₁ ∈ W_ni <;> by_cases h2 : c₂ ∈ W_ni
    · simp only [h1, h2, ↓reduceDIte] at heq
      exact congrArg Subtype.val (hf_ni_inj heq)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hmem : (g_iso ⟨c₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c₂, h2⟩⟩).1 ∈ rem_V :=
        (g_iso _).2
      have hin : f_ni ⟨c₁, h1⟩ ∈ used_ni := Finset.mem_image.mpr ⟨⟨c₁, h1⟩, Finset.mem_univ _, rfl⟩
      rw [heq] at hin
      exact False.elim ((Finset.mem_sdiff.mp hmem).2 hin)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hmem : (g_iso ⟨c₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c₁, h1⟩⟩).1 ∈ rem_V :=
        (g_iso _).2
      have hin : f_ni ⟨c₂, h2⟩ ∈ used_ni := Finset.mem_image.mpr ⟨⟨c₂, h2⟩, Finset.mem_univ _, rfl⟩
      rw [← heq] at hin
      exact False.elim ((Finset.mem_sdiff.mp hmem).2 hin)
    · simp only [h1, h2, ↓reduceDIte] at heq
      exact congrArg Subtype.val (g_iso.injective (Subtype.ext heq))
  refine hfree ⟨⟨f_full, fun {c₁ c₂} hcd ↦ ?_⟩, hf_full_inj⟩
  have h1 : c₁ ∈ W_ni := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c₂, hcd⟩⟩
  have h2 : c₂ ∈ W_ni := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c₁, hcd.symm⟩⟩
  simp only [f_full, h1, h2, ↓reduceDIte]
  exact hf_ni_adj ⟨c₁, h1⟩ ⟨c₂, h2⟩ hcd

/-- Connectedness and lower bounds `1 / √(5κ|V|) < 1 / λ(G) ≤ x v` for any
`(intersectingEvenCycle k)`-extremal graph `G` with `1 ≤ t`, `∀ i, 2 ≤ k i`, `Nonempty V`,
and `0 < G.adjSpectralRadius`. -/
theorem connected_and_inv_adjSpectralRadius_le_of_isSpexExtremal_intersectingEvenCycle
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    (hG : G.IsSpexExtremal (intersectingEvenCycle k)) (hpos : 0 < G.adjSpectralRadius)
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v)
    (hx_z : ∃ z, x z = 1) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    G.Connected ∧
      1 / Real.sqrt (5 * (kappaVal k : ℝ) * (Fintype.card V : ℝ)) < 1 / G.adjSpectralRadius ∧
      ∀ v, 1 / G.adjSpectralRadius ≤ x v := by
  classical
  obtain ⟨z, hz⟩ := hx_z
  have hdeg2_iec : ∀ w : Option (Σ i : Fin t, Fin (2 * k i - 1)),
      2 ≤ (intersectingEvenCycle k).degree w := fun w ↦ by
    cases w with
    | none => rw [degree_intersectingEvenCycle_none hk]; omega
    | some p => rw [degree_intersectingEvenCycle_some hk p.1 p.2]
  have hconn : G.Connected := by
    by_contra hnc
    rw [connected_iff, not_and_or] at hnc
    rcases hnc with hnp | hne
    · rw [Preconnected] at hnp
      push Not at hnp
      obtain ⟨a, b, hnr⟩ := hnp
      have hex_out : ∃ u : V, u ∉ (G.connectedComponentMk z).supp := by
        by_cases ha : a ∈ (G.connectedComponentMk z).supp
        · exact ⟨b, fun hb ↦ hnr (ConnectedComponent.eq.mp (ha.trans hb.symm))⟩
        · exact ⟨a, ha⟩
      obtain ⟨u, hu⟩ := hex_out
      let G' : SimpleGraph V :=
        (G.induce (G.connectedComponentMk z).supp).spanningCoe ⊔ SimpleGraph.fromEdgeSet {s(u, z)}
      have huz : u ≠ z := fun h ↦ hu (by subst h; rfl)
      have hfree' : (intersectingEvenCycle k).Free G' := by
        rintro ⟨f⟩
        by_cases hu_hit : ∃ w, f w = u
        · obtain ⟨w, hw⟩ := hu_hit
          have hle_deg : (intersectingEvenCycle k).degree w ≤ G'.degree u := by
            rw [← hw]; exact f.degree_le w
          have hdeg_u1 : G'.degree u = 1 := by
            rw [← G'.card_neighborFinset_eq_degree u]
            have hset : G'.neighborFinset u = {z} := by
              ext y; rw [G'.mem_neighborFinset, Finset.mem_singleton]
              rw [G.spanningCoe_induce_sup_edge_adj _ huz]
              constructor
              · rintro (⟨h1, _, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩)
                · exact False.elim (hu h1)
                · rfl
                · exact False.elim (huz rfl)
              · rintro rfl; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            rw [hset, Finset.card_singleton]
          have := hdeg2_iec w
          omega
        · push Not at hu_hit
          refine hG.free ⟨⟨⇑f, fun {a b} hab ↦ ?_⟩, f.injective⟩
          have hadj := f.toHom.map_adj hab
          rw [G.spanningCoe_induce_sup_edge_adj _ huz] at hadj
          rcases hadj with ⟨_, _, hGadj⟩ | ⟨hfa, _⟩ | ⟨_, hfb⟩
          · exact hGadj
          · exact False.elim (hu_hit a hfa)
          · exact False.elim (hu_hit b hfb)
      have hlt := G.adjSpectralRadius_lt_add_edge_of_not_connected hx_nn hz hx_eig hu
      have hle := hG.adjSpectralRadius_le (G' := G') hfree'
      exact absurd (hlt.trans_le hle) (lt_irrefl _)
    · exact hne ‹Nonempty V›
  have hn2 : 2 ≤ Fintype.card V := by
    by_contra hlt
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hbot : G = ⊥ := by ext u v; simp [Subsingleton.elim u v]
    have hiso : G ≃g (⊥ : SimpleGraph V) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := @fun a b ↦ by
          change (⊥ : SimpleGraph V).Adj a b ↔ G.Adj a b; rw [← hbot] }
    rw [hiso.adjSpectralRadius_eq, adjSpectralRadius_bot] at hpos
    exact lt_irrefl 0 hpos
  have hinv_lt :
      1 / Real.sqrt (5 * (kappaVal k : ℝ) * (Fintype.card V : ℝ)) < 1 / G.adjSpectralRadius := by
    have hlt := adjSpectralRadius_lt_sqrt_mul_of_free_intersectingEvenCycle ht hk hG.free hn2
    exact one_div_lt_one_div_of_lt hpos (hlt.1.trans hlt.2)
  have hx_pos : ∀ v : V, 0 < x v :=
    hconn.pos_of_adjMatrix_mulVec_eq_smul hx_nn (Function.ne_iff.mpr ⟨z, hz ▸ one_ne_zero⟩) hx_eig
  have hlam1 : 1 ≤ G.adjSpectralRadius := one_le_adjSpectralRadius_of_pos hpos
  refine ⟨hconn, hinv_lt, fun v ↦ ?_⟩
  by_cases hvz : v = z
  · rw [hvz, hz]; exact div_le_one_of_le₀ hlam1 (by linarith)
  · by_cases hadj : G.Adj z v
    · have hrow := adjSpectralRadius_mul_apply_eq_sum_neighborFinset hx_eig v
      have hz_in : z ∈ G.neighborFinset v := (G.mem_neighborFinset v z).mpr hadj.symm
      have hge1 : 1 ≤ G.adjSpectralRadius * x v := by
        rw [hrow, ← hz]
        exact Finset.single_le_sum (fun w _ ↦ hx_nn w) hz_in
      exact (div_le_iff₀ hpos).mpr (by linarith)
    · by_contra! hlt
      have hmul_lt : G.adjSpectralRadius * x v < 1 :=
        mul_comm (x v) _ ▸ (lt_div_iff₀ hpos).mp hlt
      let G' := rerouteLeafSafe G hvz
      have hfree' : (intersectingEvenCycle k).Free G' := by
        rintro ⟨f⟩
        by_cases hv_hit : ∃ w, f w = v
        · obtain ⟨w, hw⟩ := hv_hit
          have hle_deg : (intersectingEvenCycle k).degree w ≤ G'.degree v := by
            have := f.degree_le w; rwa [hw] at this
          have hdeg_v1 : G'.degree v = 1 := by
            rw [← G'.card_neighborFinset_eq_degree v]
            have hset : G'.neighborFinset v = {z} := by
              ext y; rw [G'.mem_neighborFinset, Finset.mem_singleton]
              simp only [G', rerouteLeafSafe]
              constructor
              · rintro (⟨hvv, _, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩)
                · exact False.elim (hvv rfl)
                · rfl
                · exact False.elim (hvz rfl)
              · rintro rfl; exact Or.inr (Or.inl ⟨trivial, rfl⟩)
            rw [hset, Finset.card_singleton]
          have := hdeg2_iec w
          omega
        · push Not at hv_hit
          refine hG.free ⟨⟨⇑f, fun {a b} hab ↦ ?_⟩, f.injective⟩
          have hadj' : G'.Adj (f a) (f b) := f.toHom.map_adj hab
          rcases hadj' with ⟨_, _, hGadj⟩ | ⟨hfa, _⟩ | ⟨_, hfb⟩
          · exact hGadj
          · exact False.elim (hv_hit a hfa)
          · exact False.elim (hv_hit b hfb)
      have hlt' := adjSpectralRadius_lt_deleteIncidence_add_edge hx_pos hz hadj hvz hx_eig hmul_lt
      have hle' := hG.adjSpectralRadius_le (G' := G') hfree'
      exact absurd (hlt'.trans_le hle') (lt_irrefl _)

/-- Connectedness and lower bound `1 / λ(G) ≤ x v` for any finite simple graph `H : SimpleGraph W`
with `|W| < λ(G)` and `G.IsSpexExtremal H`. -/
theorem connected_and_inv_adjSpectralRadius_le_of_isSpexExtremal_card_lt {V W : Type*}
    [Fintype V] [Fintype W] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} (hG : G.IsSpexExtremal H)
    (hcard : (Fintype.card W : ℝ) < G.adjSpectralRadius)
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hx_le : ∀ v, x v ≤ 1)
    (hx_z : ∃ z, x z = 1) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    G.Connected ∧ ∀ v, 1 / G.adjSpectralRadius ≤ x v := by
  classical
  obtain ⟨z, hz⟩ := hx_z
  have hpos : 0 < G.adjSpectralRadius := lt_of_le_of_lt (Nat.cast_nonneg _) hcard
  have hdeg_z : Fintype.card W < G.degree z := by
    have hle := adjSpectralRadius_mul_apply_le_degree hx_le hx_eig z
    rw [hz, mul_one] at hle
    exact_mod_cast (hcard.trans_le hle)
  have hconn : G.Connected := by
    by_contra hnc
    rw [connected_iff, not_and_or] at hnc
    rcases hnc with hnp | hne
    · rw [Preconnected] at hnp
      push Not at hnp
      obtain ⟨a, b, hnr⟩ := hnp
      have hex_out : ∃ u : V, u ∉ (G.connectedComponentMk z).supp := by
        by_cases ha : a ∈ (G.connectedComponentMk z).supp
        · exact ⟨b, fun hb ↦ hnr (ConnectedComponent.eq.mp (ha.trans hb.symm))⟩
        · exact ⟨a, ha⟩
      obtain ⟨u, hu⟩ := hex_out
      let G' : SimpleGraph V :=
        (G.induce (G.connectedComponentMk z).supp).spanningCoe ⊔ SimpleGraph.fromEdgeSet {s(u, z)}
      have huz : u ≠ z := fun h ↦ hu (by subst h; rfl)
      have hfree' : H.Free G' := by
        refine free_of_reroute_single_leaf hG.free hdeg_z (G.connectedComponentMk z).supp
          (fun a b _ _ hab ↦ by
            rw [G.spanningCoe_induce_sup_edge_adj _ huz] at hab
            rcases hab with ⟨_, _, h⟩ | ⟨hau, _⟩ | ⟨_, hbu⟩
            · exact h
            · exact False.elim (hu (hau ▸ ‹_›))
            · exact False.elim (hu (hbu ▸ ‹_›)))
          (fun a b hab ↦ by
            rw [G.spanningCoe_induce_sup_edge_adj _ huz] at hab
            rcases hab with ⟨ha, hb, _⟩ | ⟨hau, hbz⟩ | ⟨haz, hbu⟩
            · exact ⟨Set.mem_insert_of_mem u ha, Set.mem_insert_of_mem u hb⟩
            · rw [hau, hbz]; exact ⟨Set.mem_insert u _, Set.mem_insert_of_mem u rfl⟩
            · rw [haz, hbu]; exact ⟨Set.mem_insert_of_mem u rfl, Set.mem_insert u _⟩)
          (fun b hb ↦ by
            rw [G.spanningCoe_induce_sup_edge_adj _ huz] at hb
            rcases hb with ⟨hu', _, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact False.elim (hu hu')
            · rfl
            · exact False.elim (huz rfl))
      have hlt := G.adjSpectralRadius_lt_add_edge_of_not_connected hx_nn hz hx_eig hu
      have hle := hG.adjSpectralRadius_le (G' := G') hfree'
      exact absurd (hlt.trans_le hle) (lt_irrefl _)
    · exact hne ‹Nonempty V›
  have hx_pos : ∀ v : V, 0 < x v :=
    hconn.pos_of_adjMatrix_mulVec_eq_smul hx_nn (Function.ne_iff.mpr ⟨z, hz ▸ one_ne_zero⟩) hx_eig
  have hlam1 : 1 ≤ G.adjSpectralRadius := one_le_adjSpectralRadius_of_pos hpos
  refine ⟨hconn, fun v ↦ ?_⟩
  by_cases hvz : v = z
  · rw [hvz, hz]; exact div_le_one_of_le₀ hlam1 (by linarith)
  · by_cases hadj : G.Adj z v
    · have hrow := adjSpectralRadius_mul_apply_eq_sum_neighborFinset hx_eig v
      have hz_in : z ∈ G.neighborFinset v := (G.mem_neighborFinset v z).mpr hadj.symm
      have hge1 : 1 ≤ G.adjSpectralRadius * x v := by
        rw [hrow, ← hz]
        exact Finset.single_le_sum (fun w _ ↦ hx_nn w) hz_in
      exact (div_le_iff₀ hpos).mpr (by linarith)
    · by_contra! hlt
      have hmul_lt : G.adjSpectralRadius * x v < 1 :=
        mul_comm (x v) _ ▸ (lt_div_iff₀ hpos).mp hlt
      let G' := rerouteLeafSafe G hvz
      have hfree' : H.Free G' := by
        refine free_of_reroute_single_leaf hG.free hdeg_z {w : V | w ≠ v}
          (fun a b ha hb hab ↦ by
            rcases hab with ⟨_, _, h⟩ | ⟨hav, _⟩ | ⟨_, hbv⟩
            · exact h
            · exact False.elim (ha hav)
            · exact False.elim (hb hbv))
          (fun a b _ ↦
            ⟨if h : a = v then Or.inl h else Or.inr h,
              if h : b = v then Or.inl h else Or.inr h⟩)
          (fun b hb ↦ by
            rcases hb with ⟨hvv, _, _⟩ | ⟨_, hbz⟩ | ⟨hvz', _⟩
            · exact False.elim (hvv rfl)
            · exact hbz
            · exact False.elim (hvz hvz'))
      have hlt' := adjSpectralRadius_lt_deleteIncidence_add_edge hx_pos hz hadj hvz hx_eig hmul_lt
      have hle' := hG.adjSpectralRadius_le (G' := G') hfree'
      exact absurd (hlt'.trans_le hle') (lt_irrefl _)

end ConnectedAndMinEntry

end Papers.arxiv_2303_15635
