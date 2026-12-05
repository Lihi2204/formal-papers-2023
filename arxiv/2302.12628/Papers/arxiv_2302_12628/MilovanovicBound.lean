module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert E. Kooij, Massimo A. Achterberg,
   "Minimizing the effective graph resistance by adding links is NP-hard", arXiv:2302.12628,
   https://arxiv.org/abs/2302.12628. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2302_12628.EffectiveResistance

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Milovanović–Milovanović Lower Bound on Effective Graph Resistance

This module formalizes Palacios's graph class `Γ_d` (`InGammaClass`) and Lemma 3 of Kooij and
Achterberg (`arXiv:2302.12628`), originally due to
Milovanović and Milovanović (2017): for every simple connected graph `G` with `N ≥ 2` vertices
and `L` edges,
$$R_G(G) \ge \frac{N^2 (N - 1)}{2 L} - 1,$$
with equality if and only if `G ≅ K_N`, `G ≅ K_{N/2, N/2}` (`N` even), or `G ∈ Γ_d` for some
`1 ≤ d ≤ N - 1`.

We prove the bound directly under standard Lean axioms via:
1. the sharp non-adjacent pairwise lower bound `ω_{ij} ≥ d_i⁻¹ + d_j⁻¹` with equality iff
   `N(i) = N(j)` (via positivity of the Laplacian quadratic form on `v - f`),
2. Foster's first theorem (`foster_first_theorem`) for adjacent pairs, and
3. the arithmetic–harmonic mean inequality on vertex degrees.

## Main definitions

* `Papers.arxiv_2302_12628.InGammaClass`: Palacios's class `Γ_d` of `d`-regular graphs with
  diameter `2` such that every non-adjacent pair has `d` common neighbors.

## Main results

* `Papers.arxiv_2302_12628.effectiveResistance_ge_inv_degree_add_inv_degree`:
  `d_i⁻¹ + d_j⁻¹ ≤ ω_{ij}` for distinct non-adjacent vertices `i, j` in a connected graph.
* `Papers.arxiv_2302_12628.effectiveResistance_eq_inv_degree_add_inv_degree_iff`:
  equality holds iff `G.neighborFinset i = G.neighborFinset j`.
* `Papers.arxiv_2302_12628.milovanovic_lower_bound`: Lemma 3 inequality.
* `Papers.arxiv_2302_12628.milovanovic_eq_iff`: Lemma 3 equality characterization.
* `Papers.arxiv_2302_12628.effectiveGraphResistance_ge_card_sub_one`: `N - 1 ≤ R_G(G)` with
  equality iff `G = ⊤`.
-/

public section

namespace Papers.arxiv_2302_12628

open Finset Matrix SimpleGraph

variable {V : Type*} [Fintype V]

/-! ### Degree Positivity and AM–HM Inequality -/

/-- Every vertex of a connected simple graph on at least 2 vertices has positive degree. -/
theorem degree_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) : 0 < G.degree v := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hne⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ u _ hadj _ =>
    rw [SimpleGraph.degree, Finset.card_pos]
    exact ⟨u, (SimpleGraph.mem_neighborFinset G v u).mpr hadj⟩

/-- A connected simple graph on at least 2 vertices has at least one edge. -/
theorem edgeFinset_card_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) : 0 < G.edgeFinset.card := by
  obtain ⟨v⟩ := hconn.nonempty
  have hdeg : 0 < G.degree v := degree_pos_of_connected hconn hcard v
  have hsum : ∑ u : V, G.degree u = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hpos : 0 < ∑ u : V, G.degree u :=
    lt_of_lt_of_le hdeg
      (Finset.single_le_sum (f := fun u : V ↦ G.degree u) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ v))
  omega

private lemma am_hm_identity (d : V → ℝ) (hd : ∀ i : V, 0 < d i) :
    (∑ i : V, d i) * (∑ j : V, (d j)⁻¹) - (Fintype.card V : ℝ) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, (d i - d j) ^ 2 / (d i * d j) := by
  have hterm :
      ∑ i : V, ∑ j : V, (d i - d j) ^ 2 / (d i * d j) =
        ∑ i : V, ∑ j : V, (d i * (d j)⁻¹ + d j * (d i)⁻¹ - 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hi : d i ≠ 0 := (hd i).ne'
    have hj : d j ≠ 0 := (hd j).ne'
    field_simp
    ring
  rw [hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have h1 : ∑ i : V, ∑ j : V, d i * (d j)⁻¹ = (∑ i : V, d i) * (∑ j : V, (d j)⁻¹) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
  have h2 : ∑ i : V, ∑ j : V, d j * (d i)⁻¹ = (∑ i : V, d i) * (∑ j : V, (d j)⁻¹) := by
    rw [Finset.sum_comm]
    exact h1
  rw [h1, h2]
  ring

private lemma am_hm_le (d : V → ℝ) (hd : ∀ i : V, 0 < d i) :
    (Fintype.card V : ℝ) ^ 2 ≤ (∑ i : V, d i) * (∑ j : V, (d j)⁻¹) := by
  have hid := am_hm_identity d hd
  have hnonneg : 0 ≤ ∑ i : V, ∑ j : V, (d i - d j) ^ 2 / (d i * d j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      div_nonneg (sq_nonneg _) (mul_pos (hd i) (hd j)).le
  linarith

private lemma am_hm_eq_iff (d : V → ℝ) (hd : ∀ i : V, 0 < d i) :
    (∑ i : V, d i) * (∑ j : V, (d j)⁻¹) = (Fintype.card V : ℝ) ^ 2 ↔ ∀ i j : V, d i = d j := by
  have hid := am_hm_identity d hd
  constructor
  · intro heq i j
    have hsum0 : ∑ a : V, ∑ b : V, (d a - d b) ^ 2 / (d a * d b) = 0 := by linarith
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦
        div_nonneg (sq_nonneg _) (mul_pos (hd a) (hd b)).le).mp hsum0 i (Finset.mem_univ i)
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      div_nonneg (sq_nonneg _) (mul_pos (hd i) (hd b)).le).mp hrow0 j (Finset.mem_univ j)
    have hmul_pos : 0 < d i * d j := mul_pos (hd i) (hd j)
    rw [div_eq_zero_iff] at hterm0
    rcases hterm0 with hsq | hden
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · exact (hmul_pos.ne' hden).elim
  · intro hall
    have hsum0 : ∑ a : V, ∑ b : V, (d a - d b) ^ 2 / (d a * d b) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      rw [hall a b, sub_self, zero_pow two_ne_zero, zero_div]
    linarith

/-! ### Non-Adjacent Pairwise Resistance Bound -/

section ResistanceBounds

variable [DecidableEq V]

/-- Auxiliary test potential `f = d_i⁻¹ e_i - d_j⁻¹ e_j` for non-adjacent distinct vertices. -/
private noncomputable def nonAdjTestPotential (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : V) : V → ℝ :=
  (G.degree i : ℝ)⁻¹ • Pi.single (M := fun _ ↦ ℝ) i 1 -
    (G.degree j : ℝ)⁻¹ • Pi.single (M := fun _ ↦ ℝ) j 1

private lemma lapMatrix_mulVec_nonAdjTestPotential_apply {G : SimpleGraph V} [DecidableRel G.Adj]
    {i j : V} (hne : i ≠ j) (hnadj : ¬ G.Adj i j)
    (hdi : 0 < G.degree i) (hdj : 0 < G.degree j) (u : V) :
    (G.lapMatrix ℝ *ᵥ nonAdjTestPotential G i j) u =
      if u = i then 1
      else if u = j then -1
      else -(if G.Adj u i then (G.degree i : ℝ)⁻¹ else 0) +
        (if G.Adj u j then (G.degree j : ℝ)⁻¹ else 0) := by
  have hdi_ne : (G.degree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdi.ne'
  have hdj_ne : (G.degree j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdj.ne'
  rw [SimpleGraph.lapMatrix_mulVec_apply]
  have hf_val : ∀ w : V, nonAdjTestPotential G i j w =
      (if w = i then (G.degree i : ℝ)⁻¹ else 0) -
        (if w = j then (G.degree j : ℝ)⁻¹ else 0) := by
    intro w
    simp only [nonAdjTestPotential, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  by_cases hui : u = i
  · subst hui
    have hsum : ∑ w ∈ G.neighborFinset u, nonAdjTestPotential G u j w = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hwu : w ≠ u := (G.ne_of_adj hw).symm
      have hwj : w ≠ j := fun h ↦ hnadj (h ▸ hw)
      simp only [hf_val w, hwu, hwj, ↓reduceIte, sub_self]
    simp only [hf_val u, hne, ↓reduceIte, sub_zero, hsum]
    field_simp
  · by_cases huj : u = j
    · subst huj
      have hsum : ∑ w ∈ G.neighborFinset u, nonAdjTestPotential G i u w = 0 := by
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        rw [SimpleGraph.mem_neighborFinset] at hw
        have hwu : w ≠ u := (G.ne_of_adj hw).symm
        have hwi : w ≠ i := fun h ↦ hnadj (h ▸ hw).symm
        simp only [hf_val w, hwi, hwu, ↓reduceIte, sub_self]
      simp only [hf_val u, hui, ↓reduceIte, zero_sub, hsum]
      field_simp
      ring
    · have hsum : ∑ w ∈ G.neighborFinset u, nonAdjTestPotential G i j w =
          (if G.Adj u i then (G.degree i : ℝ)⁻¹ else 0) -
            (if G.Adj u j then (G.degree j : ℝ)⁻¹ else 0) := by
        simp_rw [hf_val]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [SimpleGraph.mem_neighborFinset]
      simp only [hf_val u, hui, huj, ↓reduceIte, sub_self, mul_zero, zero_sub, hsum]
      ring

private lemma nonAdjTestPotential_quadForm_diff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {i j : V} (hne : i ≠ j) (hnadj : ¬ G.Adj i j)
    (hdi : 0 < G.degree i) (hdj : 0 < G.degree j) :
    let rhs : V → ℝ := Pi.single (M := fun _ ↦ ℝ) i 1 - Pi.single (M := fun _ ↦ ℝ) j 1
    let v : V → ℝ := laplacianPseudoInverse G *ᵥ rhs
    let f : V → ℝ := nonAdjTestPotential G i j
    (v - f) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (v - f)) =
      effectiveResistance G i j - ((G.degree i : ℝ)⁻¹ + (G.degree j : ℝ)⁻¹) := by
  intro rhs v f
  have hrhs_sum : ∑ u : V, rhs u = 0 := by
    simp only [rhs, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte, sub_self]
  have hQv : G.lapMatrix ℝ *ᵥ v = rhs :=
    lapMatrix_mulVec_laplacianPseudoInverse_of_sum_eq_zero hconn hrhs_sum
  have hvv : v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) = effectiveResistance G i j :=
    (effectiveResistance_eq_quadForm_of_potential hconn hQv).symm
  have hfi : f i = (G.degree i : ℝ)⁻¹ := by
    simp only [f, nonAdjTestPotential, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      ↓reduceIte, hne, mul_one, mul_zero, sub_zero]
  have hfj : f j = -(G.degree j : ℝ)⁻¹ := by
    simp only [f, nonAdjTestPotential, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      hne.symm, ↓reduceIte, mul_zero, mul_one, zero_sub]
  have hf_zero : ∀ u : V, u ≠ i → u ≠ j → f u = 0 := by
    intro u hui huj
    simp only [f, nonAdjTestPotential, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      hui, huj, ↓reduceIte, mul_zero, sub_self]
  have hfv : f ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) = (G.degree i : ℝ)⁻¹ + (G.degree j : ℝ)⁻¹ := by
    rw [hQv]
    simp only [rhs, dotProduct_sub, dotProduct_single, mul_one, hfi, hfj]
    ring
  have hvf : v ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) = f ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) := by
    have hsymm : (G.lapMatrix ℝ)ᵀ = G.lapMatrix ℝ := (G.isSymm_lapMatrix (R := ℝ)).eq
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
  have hff : f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) = (G.degree i : ℝ)⁻¹ + (G.degree j : ℝ)⁻¹ := by
    change ∑ u : V, f u * (G.lapMatrix ℝ *ᵥ f) u = _
    have hterm :
        ∑ u : V, f u * (G.lapMatrix ℝ *ᵥ f) u =
          ∑ u : V, ((if u = i then (G.degree i : ℝ)⁻¹ else 0) +
            (if u = j then (G.degree j : ℝ)⁻¹ else 0)) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [lapMatrix_mulVec_nonAdjTestPotential_apply hne hnadj hdi hdj u]
      by_cases hui : u = i
      · subst hui
        simp only [↓reduceIte, hne, hfi, add_zero, mul_one]
      · by_cases huj : u = j
        · subst huj
          simp only [hui, ↓reduceIte, hfj, zero_add]
          ring
        · simp only [hui, huj, ↓reduceIte, hf_zero u hui huj, zero_mul, add_zero]
    rw [hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hvv, hvf, hfv, hff]
  ring

/-- For distinct non-adjacent vertices `i` and `j` in a connected simple graph `G` on at least 2
vertices, the effective resistance satisfies `ω_{ij} ≥ d_i⁻¹ + d_j⁻¹`. -/
theorem effectiveResistance_ge_inv_degree_add_inv_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) {i j : V} (hne : i ≠ j)
    (hnadj : ¬ G.Adj i j) :
    (G.degree i : ℝ)⁻¹ + (G.degree j : ℝ)⁻¹ ≤ effectiveResistance G i j := by
  have hdi : 0 < G.degree i := degree_pos_of_connected hconn hcard i
  have hdj : 0 < G.degree j := degree_pos_of_connected hconn hcard j
  have hdiff := nonAdjTestPotential_quadForm_diff hconn hne hnadj hdi hdj
  have hnonneg :
      0 ≤ (laplacianPseudoInverse G *ᵥ
            (Pi.single (M := fun _ ↦ ℝ) i 1 - Pi.single (M := fun _ ↦ ℝ) j 1) -
            nonAdjTestPotential G i j) ⬝ᵥ
          (G.lapMatrix ℝ *ᵥ
            (laplacianPseudoInverse G *ᵥ
              (Pi.single (M := fun _ ↦ ℝ) i 1 - Pi.single (M := fun _ ↦ ℝ) j 1) -
              nonAdjTestPotential G i j)) := by
    simpa only [star_trivial] using
      (G.posSemidef_lapMatrix (R := ℝ)).dotProduct_mulVec_nonneg _
  dsimp only at hdiff
  linarith

/-- Sharp equality characterization for the non-adjacent pairwise bound: for distinct non-adjacent
vertices `i` and `j` in a connected graph `G`, `ω_{ij} = d_i⁻¹ + d_j⁻¹` if and only if `i` and
`j` have the exact same neighborhood `G.neighborFinset i = G.neighborFinset j`. -/
theorem effectiveResistance_eq_inv_degree_add_inv_degree_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) {i j : V}
    (hne : i ≠ j) (hnadj : ¬ G.Adj i j) :
    effectiveResistance G i j = (G.degree i : ℝ)⁻¹ + (G.degree j : ℝ)⁻¹ ↔
      G.neighborFinset i = G.neighborFinset j := by
  have hdi : 0 < G.degree i := degree_pos_of_connected hconn hcard i
  have hdj : 0 < G.degree j := degree_pos_of_connected hconn hcard j
  have hdi_pos : (0 : ℝ) < (G.degree i : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hdi)
  have hdj_pos : (0 : ℝ) < (G.degree j : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hdj)
  let rhs : V → ℝ := Pi.single (M := fun _ ↦ ℝ) i 1 - Pi.single (M := fun _ ↦ ℝ) j 1
  let v : V → ℝ := laplacianPseudoInverse G *ᵥ rhs
  let f : V → ℝ := nonAdjTestPotential G i j
  have hrhs_sum : ∑ u : V, rhs u = 0 := by
    simp only [rhs, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte, sub_self]
  have hQv : G.lapMatrix ℝ *ᵥ v = rhs :=
    lapMatrix_mulVec_laplacianPseudoInverse_of_sum_eq_zero hconn hrhs_sum
  have hdiff := nonAdjTestPotential_quadForm_diff hconn hne hnadj hdi hdj
  dsimp only at hdiff
  constructor
  · intro heq
    have hq0 : (G.lapMatrix ℝ).toLinearMap₂' ℝ (v - f) (v - f) = 0 := by
      rw [Matrix.toLinearMap₂'_apply']
      linarith
    have hconst : ∀ a b : V, (v - f) a = (v - f) b := fun a b ↦
      (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable (R := ℝ) (v - f)).mp hq0 a b
        (hconn a b)
    have hQdiff : G.lapMatrix ℝ *ᵥ (v - f) = 0 :=
      G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mpr fun a b _ ↦ hconst a b
    have hQf : G.lapMatrix ℝ *ᵥ f = rhs := by
      rw [Matrix.mulVec_sub, hQv, sub_eq_zero] at hQdiff
      exact hQdiff.symm
    ext u
    simp only [SimpleGraph.mem_neighborFinset]
    by_cases hui : u = i
    · subst hui
      exact ⟨fun h ↦ (G.ne_of_adj h rfl).elim, fun h ↦ (hnadj h.symm).elim⟩
    · by_cases huj : u = j
      · subst huj
        exact ⟨fun h ↦ (hnadj h).elim, fun h ↦ (G.ne_of_adj h rfl).elim⟩
      · have hu := congrFun hQf u
        rw [lapMatrix_mulVec_nonAdjTestPotential_apply hne hnadj hdi hdj u] at hu
        simp only [hui, huj, ↓reduceIte] at hu
        have hrhs_u : rhs u = 0 := by
          simp only [rhs, Pi.sub_apply, Pi.single_apply, hui, huj, ↓reduceIte, sub_self]
        rw [hrhs_u] at hu
        constructor
        · intro hiu
          have hui_adj : G.Adj u i := hiu.symm
          by_contra hju
          have huj_nadj : ¬ G.Adj u j := fun h ↦ hju h.symm
          simp only [hui_adj, huj_nadj, ↓reduceIte, add_zero] at hu
          linarith
        · intro hju
          have huj_adj : G.Adj u j := hju.symm
          by_contra hiu
          have hui_nadj : ¬ G.Adj u i := fun h ↦ hiu h.symm
          simp only [hui_nadj, huj_adj, ↓reduceIte, neg_zero, zero_add] at hu
          linarith
  · intro hN_eq
    have hdeg_eq : G.degree i = G.degree j := by
      simp only [SimpleGraph.degree, hN_eq]
    have hQf : G.lapMatrix ℝ *ᵥ f = rhs := by
      ext u
      rw [lapMatrix_mulVec_nonAdjTestPotential_apply hne hnadj hdi hdj u]
      by_cases hui : u = i
      · subst hui
        simp only [rhs, Pi.sub_apply, Pi.single_apply, ↓reduceIte, hne, sub_zero]
      · by_cases huj : u = j
        · subst huj
          simp only [rhs, Pi.sub_apply, Pi.single_apply, hui, ↓reduceIte, zero_sub]
        · have hadj_iff : G.Adj u i ↔ G.Adj u j := by
            rw [G.adj_comm u i, G.adj_comm u j, ← SimpleGraph.mem_neighborFinset,
              ← SimpleGraph.mem_neighborFinset, hN_eq]
          simp only [rhs, Pi.sub_apply, Pi.single_apply, hui, huj, ↓reduceIte, sub_self,
            hdeg_eq, hadj_iff]
          ring
    have hfi : f i = (G.degree i : ℝ)⁻¹ := by
      simp only [f, nonAdjTestPotential, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        ↓reduceIte, hne, mul_one, mul_zero, sub_zero]
    have hfj : f j = -(G.degree j : ℝ)⁻¹ := by
      simp only [f, nonAdjTestPotential, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        hne.symm, ↓reduceIte, mul_zero, mul_one, zero_sub]
    rw [effectiveResistance_eq_potential_sub hconn hQf, hfi, hfj]
    ring

/-! ### Degree-Reciprocal Bound -/

private lemma sum_effectiveResistance_split (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : V, ∑ j : V, effectiveResistance G i j =
      (∑ i : V, ∑ j : V, if G.Adj i j then effectiveResistance G i j else 0) +
      (∑ i : V, ∑ j : V, if i ≠ j ∧ ¬ G.Adj i j then effectiveResistance G i j else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hadj : G.Adj i j
  · simp only [hadj, not_true_eq_false, and_false, ↓reduceIte, add_zero]
  · by_cases hij : i = j
    · subst hij
      simp only [hadj, ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero,
        effectiveResistance_self]
    · simp only [hadj, hij, ne_eq, not_false_eq_true, and_self, ↓reduceIte, zero_add]

private lemma sum_nonadj_inv_degree_add {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg_pos : ∀ i : V, 0 < G.degree i) :
    ∑ i : V, ∑ j : V, (if i ≠ j ∧ ¬ G.Adj i j then
        (G.degree i : ℝ)⁻¹ + (G.degree j : ℝ)⁻¹ else 0) =
      2 * (((Fintype.card V : ℝ) - 1) * (∑ i : V, (G.degree i : ℝ)⁻¹) -
        (Fintype.card V : ℝ)) := by
  have hsplit2 :
      ∑ i : V, ∑ j : V, (if i ≠ j ∧ ¬ G.Adj i j then
          (G.degree i : ℝ)⁻¹ + (G.degree j : ℝ)⁻¹ else 0) =
        (∑ i : V, ∑ j : V, if i ≠ j ∧ ¬ G.Adj i j then (G.degree i : ℝ)⁻¹ else 0) +
        (∑ i : V, ∑ j : V, if i ≠ j ∧ ¬ G.Adj i j then (G.degree j : ℝ)⁻¹ else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hsymm_part :
      ∑ i : V, ∑ j : V, (if i ≠ j ∧ ¬ G.Adj i j then (G.degree j : ℝ)⁻¹ else 0) =
        ∑ i : V, ∑ j : V, (if i ≠ j ∧ ¬ G.Adj i j then (G.degree i : ℝ)⁻¹ else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hcond : (i ≠ j ∧ ¬ G.Adj i j) ↔ (j ≠ i ∧ ¬ G.Adj j i) := by
      rw [ne_comm, G.adj_comm]
    simp only [hcond]
  have hrow :
      ∀ i : V,
        ∑ j : V, (if i ≠ j ∧ ¬ G.Adj i j then (G.degree i : ℝ)⁻¹ else 0) =
          ((Fintype.card V : ℝ) - 1) * (G.degree i : ℝ)⁻¹ - 1 := by
    intro i
    have hdi_ne : (G.degree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg_pos i).ne'
    have hcount :
        (∑ j : V, (if i ≠ j ∧ ¬ G.Adj i j then (1 : ℝ) else 0)) =
          (Fintype.card V : ℝ) - 1 - (G.degree i : ℝ) := by
      have hpart :
          ∑ j : V, (1 : ℝ) =
            (∑ j : V, if j = i then (1 : ℝ) else 0) +
            (∑ j : V, if G.Adj i j then (1 : ℝ) else 0) +
            (∑ j : V, if i ≠ j ∧ ¬ G.Adj i j then (1 : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hji : j = i
        · subst hji; simp
        · have hij : i ≠ j := Ne.symm hji
          by_cases hadj : G.Adj i j <;> simp [hji, hij, hadj]
      have h1 : ∑ j : V, (1 : ℝ) = (Fintype.card V : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have h2 : ∑ j : V, (if j = i then (1 : ℝ) else 0) = 1 := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h3 : ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) = (G.degree i : ℝ) :=
        (G.degree_eq_sum_if_adj (R := ℝ) i).symm
      linarith
    calc
      ∑ j : V, (if i ≠ j ∧ ¬ G.Adj i j then (G.degree i : ℝ)⁻¹ else 0)
          = (∑ j : V, (if i ≠ j ∧ ¬ G.Adj i j then (1 : ℝ) else 0)) * (G.degree i : ℝ)⁻¹ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      _ = ((Fintype.card V : ℝ) - 1 - (G.degree i : ℝ)) * (G.degree i : ℝ)⁻¹ := by rw [hcount]
      _ = ((Fintype.card V : ℝ) - 1) * (G.degree i : ℝ)⁻¹ - 1 := by field_simp
  rw [hsplit2, hsymm_part, ← two_mul]
  congr 1
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-- Lower bound on effective graph resistance in terms of vertex degrees:
`(N - 1) * ∑ i, d_i⁻¹ - 1 ≤ R_G(G)`. -/
theorem effectiveGraphResistance_ge_degree_inv_sum {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ((Fintype.card V : ℝ) - 1) * (∑ i : V, (G.degree i : ℝ)⁻¹) - 1 ≤
      effectiveGraphResistance G := by
  have hdeg_pos : ∀ i : V, 0 < G.degree i := degree_pos_of_connected hconn hcard
  have hnonadj_lb :
      ∑ i : V, ∑ j : V, (if i ≠ j ∧ ¬ G.Adj i j then
          (G.degree i : ℝ)⁻¹ + (G.degree j : ℝ)⁻¹ else 0) ≤
        ∑ i : V, ∑ j : V, (if i ≠ j ∧ ¬ G.Adj i j then effectiveResistance G i j else 0) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with h
    · exact effectiveResistance_ge_inv_degree_add_inv_degree hconn hcard h.1 h.2
    · exact le_rfl
  have hnonadj_eval := sum_nonadj_inv_degree_add hdeg_pos
  have hfoster := foster_first_theorem hconn
  rw [effectiveGraphResistance_eq_half_sum, sum_effectiveResistance_split G]
  linarith

/-- Equality in the degree-reciprocal lower bound holds iff all non-adjacent distinct pairs share
the same neighborhood. -/
theorem effectiveGraphResistance_eq_degree_inv_sum_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    effectiveGraphResistance G =
        ((Fintype.card V : ℝ) - 1) * (∑ i : V, (G.degree i : ℝ)⁻¹) - 1 ↔
      ∀ i j : V, i ≠ j → ¬ G.Adj i j → G.neighborFinset i = G.neighborFinset j := by
  have hdeg_pos : ∀ i : V, 0 < G.degree i := degree_pos_of_connected hconn hcard
  have hnonadj_eval := sum_nonadj_inv_degree_add hdeg_pos
  have hfoster := foster_first_theorem hconn
  have hsum_iff :
      effectiveGraphResistance G =
          ((Fintype.card V : ℝ) - 1) * (∑ i : V, (G.degree i : ℝ)⁻¹) - 1 ↔
        ∑ i : V, ∑ j : V, (if i ≠ j ∧ ¬ G.Adj i j then
            (G.degree i : ℝ)⁻¹ + (G.degree j : ℝ)⁻¹ else 0) =
          ∑ i : V, ∑ j : V,
            (if i ≠ j ∧ ¬ G.Adj i j then effectiveResistance G i j else 0) := by
    rw [effectiveGraphResistance_eq_half_sum, sum_effectiveResistance_split G, hnonadj_eval]
    constructor <;> intro h <;> linarith
  rw [hsum_iff]
  have hle_row : ∀ i ∈ (Finset.univ : Finset V),
      (∑ j : V, if i ≠ j ∧ ¬ G.Adj i j then (G.degree i : ℝ)⁻¹ + (G.degree j : ℝ)⁻¹ else 0) ≤
        ∑ j : V, if i ≠ j ∧ ¬ G.Adj i j then effectiveResistance G i j else 0 := by
    intro i _
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with h
    · exact effectiveResistance_ge_inv_degree_add_inv_degree hconn hcard h.1 h.2
    · exact le_rfl
  rw [Finset.sum_eq_sum_iff_of_le hle_row]
  constructor
  · intro hall i j hne hnadj
    have hi := hall i (Finset.mem_univ i)
    have hle_j : ∀ k ∈ (Finset.univ : Finset V),
        (if i ≠ k ∧ ¬ G.Adj i k then (G.degree i : ℝ)⁻¹ + (G.degree k : ℝ)⁻¹ else 0) ≤
          (if i ≠ k ∧ ¬ G.Adj i k then effectiveResistance G i k else 0) := by
      intro k _
      split_ifs with h
      · exact effectiveResistance_ge_inv_degree_add_inv_degree hconn hcard h.1 h.2
      · exact le_rfl
    have hj := (Finset.sum_eq_sum_iff_of_le hle_j).mp hi j (Finset.mem_univ j)
    simp only [hne, hnadj, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hj
    exact (effectiveResistance_eq_inv_degree_add_inv_degree_iff hconn hcard hne hnadj).mp hj.symm
  · intro hall i _
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · exact ((effectiveResistance_eq_inv_degree_add_inv_degree_iff hconn hcard h.1 h.2).mpr
        (hall i j h.1 h.2)).symm
    · rfl

/-! ### Palacios's Class `Γ_d` and Milovanović–Milovanović Lemma 3 -/

/-- Palacios's class `Γ_d` (`arXiv:2302.12628`, p. 4; Palacios 2016): the class of all `d`-regular
simple graphs (`1 ≤ d ≤ N - 1`) with diameter `2` such that every pair of non-adjacent vertices
shares exactly `d` common neighbors. -/
def InGammaClass (d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  1 ≤ d ∧ d ≤ Fintype.card V - 1 ∧ G.IsRegularOfDegree d ∧ G.ediam = 2 ∧
    ∀ i j : V, ¬ G.Adj i j → (G.neighborFinset i ∩ G.neighborFinset j).card = d

/-- Every graph in `Γ_d` is `d`-regular. -/
theorem InGammaClass.isRegularOfDegree {d : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : InGammaClass d G) : G.IsRegularOfDegree d :=
  hG.2.2.1

/-- Characterization of `InGammaClass`: in any `d`-regular graph of class `Γ_d`, non-adjacent
vertices have identical neighborhoods. -/
theorem InGammaClass.neighborFinset_eq_of_not_adj {d : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : InGammaClass d G) {i j : V} (hnadj : ¬ G.Adj i j) :
    G.neighborFinset i = G.neighborFinset j := by
  have hreg := hG.2.2.1
  have hinter := hG.2.2.2.2 i j hnadj
  have h1 : G.neighborFinset i ∩ G.neighborFinset j = G.neighborFinset i :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [hinter, ← SimpleGraph.degree, hreg i])
  have h2 : G.neighborFinset i ∩ G.neighborFinset j = G.neighborFinset j :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by rw [hinter, ← SimpleGraph.degree, hreg j])
  exact h1.symm.trans h2

/-- Every graph in `Γ_d` is connected (having diameter `2`). -/
theorem InGammaClass.connected {d : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : InGammaClass d G) : G.Connected := by
  have hed : G.ediam ≠ ⊤ := by rw [hG.2.2.2.1]; decide
  have hnt : Nontrivial V := SimpleGraph.nontrivial_of_ediam_ne_zero (by rw [hG.2.2.2.1]; decide)
  exact SimpleGraph.connected_of_ediam_ne_top hed

/-- **Lemma 3 (`\label{Milovanovic}`, Milovanović & Milovanović 2017)**:
For every simple connected graph `G` with `N ≥ 2` vertices and `L` edges,
`R_G(G) ≥ N² (N - 1) / (2 L) - 1`. -/
theorem milovanovic_lower_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) /
        (2 * (G.edgeFinset.card : ℝ)) - 1 ≤
      effectiveGraphResistance G := by
  have hdeg_pos : ∀ i : V, (0 : ℝ) < (G.degree i : ℝ) :=
    fun i ↦ Nat.cast_pos.mpr (degree_pos_of_connected hconn hcard i)
  have hsum_deg : ∑ i : V, (G.degree i : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hL_pos : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by
    have hL := edgeFinset_card_pos_of_connected hconn hcard
    positivity
  have hamhm : (Fintype.card V : ℝ) ^ 2 / (2 * (G.edgeFinset.card : ℝ)) ≤
      ∑ i : V, (G.degree i : ℝ)⁻¹ := by
    rw [div_le_iff₀ hL_pos, ← hsum_deg, mul_comm]
    exact am_hm_le (fun i ↦ (G.degree i : ℝ)) hdeg_pos
  have hN1_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hcard
    linarith
  have hstep : ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) /
      (2 * (G.edgeFinset.card : ℝ)) - 1 ≤
      ((Fintype.card V : ℝ) - 1) * (∑ i : V, (G.degree i : ℝ)⁻¹) - 1 := by
    have hmul := mul_le_mul_of_nonneg_left hamhm hN1_nonneg
    have hrew : ((Fintype.card V : ℝ) - 1) *
        ((Fintype.card V : ℝ) ^ 2 / (2 * (G.edgeFinset.card : ℝ))) =
        ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) /
          (2 * (G.edgeFinset.card : ℝ)) := by ring
    linarith
  exact hstep.trans (effectiveGraphResistance_ge_degree_inv_sum hconn hcard)

/-- **Lemma 3 equality characterization (`\label{Milovanovic}`, Milovanović & Milovanović 2017)**:
For a simple connected graph `G` with `N ≥ 2` vertices and `L` edges,
`R_G(G) = N² (N - 1) / (2 L) - 1` if and only if `G ≅ K_N`, or `N` is even and
`G ≅ K_{N/2, N/2}`, or `G ∈ Γ_d` for some `d`. -/
theorem milovanovic_eq_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    effectiveGraphResistance G =
        ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) /
          (2 * (G.edgeFinset.card : ℝ)) - 1 ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) ∨
        (Even (Fintype.card V) ∧
          Nonempty (G ≃g SimpleGraph.completeEquipartiteGraph 2 (Fintype.card V / 2))) ∨
        ∃ d : ℕ, InGammaClass d G := by
  have hdeg_pos : ∀ i : V, (0 : ℝ) < (G.degree i : ℝ) :=
    fun i ↦ Nat.cast_pos.mpr (degree_pos_of_connected hconn hcard i)
  have hsum_deg : ∑ i : V, (G.degree i : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hL_pos : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by
    have hL := edgeFinset_card_pos_of_connected hconn hcard
    positivity
  have hN1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hcard
    linarith
  have hamhm : (Fintype.card V : ℝ) ^ 2 / (2 * (G.edgeFinset.card : ℝ)) ≤
      ∑ i : V, (G.degree i : ℝ)⁻¹ := by
    rw [div_le_iff₀ hL_pos, ← hsum_deg, mul_comm]
    exact am_hm_le (fun i ↦ (G.degree i : ℝ)) hdeg_pos
  have hdeg_lb := effectiveGraphResistance_ge_degree_inv_sum hconn hcard
  have hcomb :
      effectiveGraphResistance G =
          ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) /
            (2 * (G.edgeFinset.card : ℝ)) - 1 ↔
        (∀ i j : V, G.degree i = G.degree j) ∧
          (∀ i j : V, i ≠ j → ¬ G.Adj i j → G.neighborFinset i = G.neighborFinset j) := by
    constructor
    · intro heq
      have hstep1 : effectiveGraphResistance G =
          ((Fintype.card V : ℝ) - 1) * (∑ i : V, (G.degree i : ℝ)⁻¹) - 1 := by
        have hmul := mul_le_mul_of_nonneg_left hamhm hN1_pos.le
        have hrew : ((Fintype.card V : ℝ) - 1) *
            ((Fintype.card V : ℝ) ^ 2 / (2 * (G.edgeFinset.card : ℝ))) =
            ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) /
              (2 * (G.edgeFinset.card : ℝ)) := by ring
        linarith
      have hstep2 : ∑ i : V, (G.degree i : ℝ)⁻¹ =
          (Fintype.card V : ℝ) ^ 2 / (2 * (G.edgeFinset.card : ℝ)) := by
        have hmul_eq : ((Fintype.card V : ℝ) - 1) * (∑ i : V, (G.degree i : ℝ)⁻¹) =
            ((Fintype.card V : ℝ) - 1) *
              ((Fintype.card V : ℝ) ^ 2 / (2 * (G.edgeFinset.card : ℝ))) := by
          have hrew : ((Fintype.card V : ℝ) - 1) *
              ((Fintype.card V : ℝ) ^ 2 / (2 * (G.edgeFinset.card : ℝ))) =
              ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) /
                (2 * (G.edgeFinset.card : ℝ)) := by ring
          linarith
        exact mul_left_cancel₀ hN1_pos.ne' hmul_eq
      have hprod_eq : (∑ i : V, (G.degree i : ℝ)) * (∑ i : V, (G.degree i : ℝ)⁻¹) =
          (Fintype.card V : ℝ) ^ 2 := by
        rw [hsum_deg, hstep2, mul_div_cancel₀ _ hL_pos.ne']
      have hall_real := (am_hm_eq_iff (fun i ↦ (G.degree i : ℝ)) hdeg_pos).mp hprod_eq
      exact ⟨fun i j ↦ Nat.cast_injective (hall_real i j),
        (effectiveGraphResistance_eq_degree_inv_sum_iff hconn hcard).mp hstep1⟩
    · rintro ⟨hreg, hnbr⟩
      have hstep1 := (effectiveGraphResistance_eq_degree_inv_sum_iff hconn hcard).mpr hnbr
      have hprod_eq := (am_hm_eq_iff (fun i ↦ (G.degree i : ℝ)) hdeg_pos).mpr
        (fun i j ↦ congrArg Nat.cast (hreg i j))
      rw [hsum_deg] at hprod_eq
      have hinv : ∑ i : V, (G.degree i : ℝ)⁻¹ =
          (Fintype.card V : ℝ) ^ 2 / (2 * (G.edgeFinset.card : ℝ)) := by
        rw [eq_div_iff hL_pos.ne', mul_comm]
        exact hprod_eq
      rw [hstep1, hinv]
      ring
  rw [hcomb]
  constructor
  · rintro ⟨hdeg_eq, hnbr⟩
    by_cases htop : G = ⊤
    · left
      subst htop
      let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
      exact ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ by simp [e.injective.eq_iff] }⟩
    · right; right
      obtain ⟨v₀⟩ := hconn.nonempty
      let d := G.degree v₀
      refine ⟨d, degree_pos_of_connected hconn hcard v₀, ?_, fun v ↦ (hdeg_eq v v₀), ?_, ?_⟩
      · have hlt : G.degree v₀ < Fintype.card V := G.degree_lt_card_verts v₀
        omega
      · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        have hle2 : G.ediam ≤ 2 := by
          rw [SimpleGraph.ediam_le_iff]
          intro u v
          by_cases huv : u = v
          · subst huv; simp
          · by_cases hadj : G.Adj u v
            · let hwalk1 : G.Walk u v := SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
              have hle1 : G.edist u v ≤ (hwalk1.length : ℕ∞) := SimpleGraph.edist_le hwalk1
              have hlen1 : (hwalk1.length : ℕ∞) = 1 := rfl
              rw [hlen1] at hle1
              exact hle1.trans (by decide)
            · have hpos : 0 < (G.neighborFinset u).card := degree_pos_of_connected hconn hcard u
              obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
              have hwu : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hw
              have hwv : G.Adj v w :=
                (SimpleGraph.mem_neighborFinset G v w).mp (hnbr u v huv hadj ▸ hw)
              let hwalk : G.Walk u v :=
                SimpleGraph.Walk.cons hwu (SimpleGraph.Walk.cons hwv.symm SimpleGraph.Walk.nil)
              have hle_w : G.edist u v ≤ (hwalk.length : ℕ∞) := SimpleGraph.edist_le hwalk
              have hlen : (hwalk.length : ℕ∞) = 2 := rfl
              rwa [hlen] at hle_w
        have hne0 : G.ediam ≠ 0 := SimpleGraph.ediam_ne_zero
        have hne1 : G.ediam ≠ 1 := fun h1 ↦ htop (SimpleGraph.ediam_eq_one.mp h1)
        rcases le_iff_lt_or_eq.mp hle2 with hlt | heq
        · exfalso
          have hfin : G.ediam ≠ ⊤ := ne_top_of_lt hlt
          obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
          rw [← hk] at hlt hne0 hne1
          have hk2 : k < 2 := Nat.cast_lt.mp hlt
          have hk0 : k ≠ 0 := fun h ↦ by subst h; exact hne0 rfl
          have hk1 : k ≠ 1 := fun h ↦ by subst h; exact hne1 rfl
          omega
        · exact heq
      · intro i j hnadj
        by_cases hij : i = j
        · subst hij
          rw [Finset.inter_self, ← SimpleGraph.degree, hdeg_eq i v₀]
        · rw [hnbr i j hij hnadj, Finset.inter_self, ← SimpleGraph.degree, hdeg_eq j v₀]
  · intro hdisj
    rcases hdisj with he | ⟨_, he⟩ | ⟨d, hG⟩
    · obtain ⟨e⟩ := he
      have hdeg_top : ∀ x : Fin (Fintype.card V),
          (⊤ : SimpleGraph (Fin (Fintype.card V))).degree x = Fintype.card V - 1 := by
        intro x
        rw [SimpleGraph.degree]
        have hnf : (⊤ : SimpleGraph (Fin (Fintype.card V))).neighborFinset x =
            Finset.univ.erase x := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, Finset.mem_erase,
            Finset.mem_univ, and_true, ne_comm]
        rw [hnf, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      refine ⟨fun i j ↦ ?_, fun i j hne hnadj ↦ ?_⟩
      · rw [← e.degree_eq i, ← e.degree_eq j, hdeg_top, hdeg_top]
      · exfalso
        have hne' : e i ≠ e j := fun h ↦ hne (e.injective h)
        exact hnadj (e.map_rel_iff.mp hne')
    · obtain ⟨e⟩ := he
      have hreg_bip : ∀ x : Fin 2 × Fin (Fintype.card V / 2),
          (SimpleGraph.completeEquipartiteGraph 2 (Fintype.card V / 2)).degree x =
            Fintype.card V / 2 := by
        intro x
        rw [SimpleGraph.degree]
        have hnf :
            (SimpleGraph.completeEquipartiteGraph 2 (Fintype.card V / 2)).neighborFinset x =
              Finset.univ.filter (fun y : Fin 2 × Fin (Fintype.card V / 2) ↦ y.1 ≠ x.1) := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.completeEquipartiteGraph_adj,
            Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
        rw [hnf]
        have hbij :
            (Finset.univ.filter
              (fun y : Fin 2 × Fin (Fintype.card V / 2) ↦ y.1 ≠ x.1)).card =
              Fintype.card (Fin (Fintype.card V / 2)) := by
          refine Finset.card_bij (fun y _ ↦ y.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
          · intro a ha b hb hab
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            ext
            · omega
            · exact congrArg Fin.val hab
          · intro b _
            let c : Fin 2 := ⟨1 - x.1.1, by omega⟩
            refine ⟨(c, b), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
            intro h
            have hv := congrArg Fin.val h
            dsimp only at hv
            omega
        simpa only [Fintype.card_fin] using hbij
      refine ⟨fun i j ↦ ?_, fun i j _ hnadj ↦ ?_⟩
      · rw [← e.degree_eq i, ← e.degree_eq j, hreg_bip, hreg_bip]
      · have hsame : (e i).1 = (e j).1 := by
          by_contra hne1
          exact hnadj (e.map_rel_iff.mp hne1)
        ext w
        simp only [SimpleGraph.mem_neighborFinset]
        rw [← e.map_rel_iff, ← e.map_rel_iff, SimpleGraph.completeEquipartiteGraph_adj,
          SimpleGraph.completeEquipartiteGraph_adj, hsame]
    · exact ⟨fun i j ↦ (hG.2.2.1 i).trans (hG.2.2.1 j).symm,
        fun i j _ hnadj ↦ hG.neighborFinset_eq_of_not_adj hnadj⟩

/-- Minimum effective graph resistance over all connected graphs on `N ≥ 2` vertices:
`N - 1 ≤ R_G(G)`. -/
theorem effectiveGraphResistance_ge_card_sub_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) - 1 ≤ effectiveGraphResistance G := by
  have hL_pos : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by
    have := edgeFinset_card_pos_of_connected hconn hcard
    positivity
  have h2L_le : 2 * (G.edgeFinset.card : ℝ) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have hdeg_le : ∀ v : V, G.degree v ≤ Fintype.card V - 1 := fun v ↦
      Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
    have hsum_le : ∑ v : V, G.degree v ≤ Fintype.card V * (Fintype.card V - 1) := by
      calc
        ∑ v : V, G.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
          Finset.sum_le_sum fun v _ ↦ hdeg_le v
        _ = Fintype.card V * (Fintype.card V - 1) := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [G.sum_degrees_eq_twice_card_edges] at hsum_le
    have hcast : (2 * G.edgeFinset.card : ℝ) ≤
        ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_le
    have h1le : 1 ≤ Fintype.card V := by omega
    rw [Nat.cast_mul, Nat.cast_sub h1le, Nat.cast_one] at hcast
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
  have hN_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hstep : (Fintype.card V : ℝ) - 1 ≤
      ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) /
        (2 * (G.edgeFinset.card : ℝ)) - 1 := by
    have hdiv : (Fintype.card V : ℝ) ≤
        ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) /
          (2 * (G.edgeFinset.card : ℝ)) := by
      rw [le_div_iff₀ hL_pos]
      have hmul := mul_le_mul_of_nonneg_left h2L_le hN_nonneg
      linarith
    linarith
  exact hstep.trans (milovanovic_lower_bound hconn hcard)

/-- Equality in `N - 1 ≤ R_G(G)` holds iff `G = ⊤`. -/
theorem effectiveGraphResistance_eq_card_sub_one_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    effectiveGraphResistance G = (Fintype.card V : ℝ) - 1 ↔ G = ⊤ := by
  constructor
  · intro heq
    have hL_pos : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by
      have := edgeFinset_card_pos_of_connected hconn hcard
      positivity
    have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hcard
      linarith
    have hml := milovanovic_lower_bound hconn hcard
    have hdiv_le : ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) /
        (2 * (G.edgeFinset.card : ℝ)) ≤ (Fintype.card V : ℝ) := by linarith
    rw [div_le_iff₀ hL_pos] at hdiv_le
    have h2L_ge : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ≤
        2 * (G.edgeFinset.card : ℝ) := by nlinarith
    have h1le : 1 ≤ Fintype.card V := by omega
    have hsum_ge : Fintype.card V * (Fintype.card V - 1) ≤ ∑ v : V, G.degree v := by
      rw [G.sum_degrees_eq_twice_card_edges]
      have hcast : ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) ≤
          ((2 * G.edgeFinset.card : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub h1le, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
        exact h2L_ge
      exact_mod_cast hcast
    have hdeg_le : ∀ v ∈ (Finset.univ : Finset V), G.degree v ≤ Fintype.card V - 1 := fun v _ ↦
      Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
    have hsum_eq : ∑ v : V, G.degree v = ∑ _v : V, (Fintype.card V - 1) := by
      refine le_antisymm (Finset.sum_le_sum hdeg_le) ?_
      simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using hsum_ge
    have hall := (Finset.sum_eq_sum_iff_of_le hdeg_le).mp hsum_eq
    ext u v
    simp only [SimpleGraph.top_adj]
    refine ⟨fun h ↦ G.ne_of_adj h, fun hne ↦ ?_⟩
    have hcard_nf : (G.neighborFinset u).card = (Finset.univ.erase u).card := by
      rw [← SimpleGraph.degree, hall u (Finset.mem_univ u), Finset.card_erase_of_mem
        (Finset.mem_univ u), Finset.card_univ]
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun w hw ↦
      Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u w).mp hw)).symm,
        Finset.mem_univ w⟩
    have hnf_eq : G.neighborFinset u = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le hsub hcard_nf.ge
    have hv_mem : v ∈ G.neighborFinset u := by
      rw [hnf_eq]
      exact Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
    exact (SimpleGraph.mem_neighborFinset G u v).mp hv_mem
  · intro htop
    subst htop
    have := hconn.nonempty
    convert effectiveGraphResistance_top (V := V)

end ResistanceBounds

end Papers.arxiv_2302_12628
