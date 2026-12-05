module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Min Shin, Won-Yong Shin, "Propagate &
   Distill: Towards Effective Graph Learners Using Propagation-Embracing MLPs", arXiv:2311.17781
   (v1), https://arxiv.org/abs/2311.17781v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17781.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homophily Propagation Equations (`arXiv:2311.17781v1`)

This module formalizes the neighbor-sum decompositions, one-step matrix propagation formulas, and
expected and discrete teacher-perturbation evaluations on homophilous $d$-regular graphs from
Yong-Min Shin and Won-Yong Shin, *Propagate & Distill: Towards Effective Graph Learners Using
Propagation-Embracing MLPs* (`arXiv:2311.17781v1`), proved under standard Lean axioms.

## Main declarations

* `IsHomophilousRegularGraph.homophily_nonneg`, `IsHomophilousRegularGraph.homophily_le_one`,
  `IsHomophilousRegularGraph.sum_neighborFinset_eq`: homophily bounds $0 \le h \le 1$ and
  class-fiber neighbor-sum identities.
* `adjMatrix_mul_classOneHotMatrix_apply`, `adjAddOne_mul_classOneHotMatrix_apply`,
  `gammaAdjAddOneSub_mul_classOneHotMatrix_apply`,
  `gammaNormAdjAddOneSub_mul_classOneHotMatrix_apply`: one-hot propagation entries.
* `propagatedCorrectProb`, `propagatedOtherProb`, `betaQ`, `betaPrimeQ`, `betaQEps`,
  `betaPrimeQEps`, `expectedCorruptedTeacherRow_eq`, `sum_erase_const_eps`,
  `corruptedLabelWeight_nonneg`, `sum_corruptedLabelWeight_eq_one`,
  `expected_error_count_corruptedLabelWeight`,
  `expected_discreteTeacherMatrix_eq_epsPerturbedTeacherMatrix`,
  `expected_pndStep_discreteTeacherMatrix_eq`,
  `gammaNormAdjAddOneSub_mul_uniformTeacherMatrix_apply`,
  `gammaNormAdjAddOneSub_mul_singleNodePerturbedTeacherMatrix_apply`,
  `gammaNormAdjAddOneSub_mul_epsPerturbedTeacherMatrix_apply`,
  `gammaNormAdjAddOneSub_mul_discreteTeacherMatrix_apply`: soft, expected i.i.d. error, and
  discrete neighbor-error propagation formulas.

## Source correspondence

* Appendix H, lines 781–985 of `main.tex`:
  * Standing model and error setup (lines 781–788, Equation (7)):
    `IsHomophilousRegularGraph.homophily_nonneg`, `IsHomophilousRegularGraph.homophily_le_one`,
    `expectedCorruptedTeacherRow_eq`, `sum_erase_const_eps`, `sum_corruptedLabelWeight_eq_one`,
    `expected_error_count_corruptedLabelWeight`,
    `expected_discreteTeacherMatrix_eq_epsPerturbedTeacherMatrix`,
    `expected_pndStep_discreteTeacherMatrix_eq`.
  * Equations (9)–(12) (`\label{eq:naivelp}`, lines 800–873):
    `adjMatrix_mul_classOneHotMatrix_apply`, `adjAddOne_mul_classOneHotMatrix_apply`,
    `gammaAdjAddOneSub_mul_classOneHotMatrix_apply`,
    `gammaNormAdjAddOneSub_mul_classOneHotMatrix_apply`.
  * Equations (13)–(15) (`\label{eq:beta_q}`, lines 876–915):
    `uniformTeacherMatrix_one`, `propagatedCorrectProb`, `propagatedOtherProb`,
    `gammaNormAdjAddOneSub_mul_uniformTeacherMatrix_apply`.
  * Imperfect-teacher propagation entries, Equations (16)–(17) (lines 919–938):
    `betaQEps`, `betaPrimeQEps`, `gammaNormAdjAddOneSub_mul_epsPerturbedTeacherMatrix_apply`,
    `gammaNormAdjAddOneSub_mul_discreteTeacherMatrix_apply`.
  * Single-node propagation entries, Equation (21) (lines 968–972): `betaQ`, `betaPrimeQ`,
    `gammaNormAdjAddOneSub_mul_singleNodePerturbedTeacherMatrix_apply`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_17781

open Finset Matrix SimpleGraph

noncomputable section

/-! ### 1. Homophilous Regular Graph Neighbor Sums -/

/-- In a homophilous regular graph of positive degree on a nonempty vertex set, `0 ≤ h`. -/
theorem IsHomophilousRegularGraph.homophily_nonneg {V Y : Type*} [Fintype V] [Nonempty V]
    [Fintype Y] [DecidableEq Y] {G : SimpleGraph V} [DecidableRel G.Adj] {y : V → Y}
    {d : ℕ} {h : ℝ} (hg : IsHomophilousRegularGraph G y d h) (hd : 0 < d) : 0 ≤ h := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hcard : 0 ≤ (((G.neighborFinset v).filter (fun u ↦ y u = y v)).card : ℝ) :=
    Nat.cast_nonneg _
  rw [hg.card_same_label v] at hcard
  exact nonneg_of_mul_nonneg_left hcard (Nat.cast_pos.mpr hd)

/-- In a homophilous regular graph of positive degree on a nonempty vertex set, `h ≤ 1`. -/
theorem IsHomophilousRegularGraph.homophily_le_one {V Y : Type*} [Fintype V] [Nonempty V]
    [Fintype Y] [DecidableEq Y] {G : SimpleGraph V} [DecidableRel G.Adj] {y : V → Y}
    {d : ℕ} {h : ℝ} (hg : IsHomophilousRegularGraph G y d h) (hd : 0 < d) : h ≤ 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hle : (((G.neighborFinset v).filter (fun u ↦ y u = y v)).card : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (hg.isRegular v)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [hg.card_same_label v] at hle; nlinarith

private theorem sum_class_fiberwise {V Y : Type*} [Fintype Y] [DecidableEq Y]
    (s : Finset V) (y : V → Y) (f : Y → ℝ) :
    ∑ u ∈ s, f (y u) = ∑ c : Y, (((s.filter (fun u ↦ y u = c)).card : ℝ) * f c) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := y) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  calc ∑ u ∈ s with y u = c, f (y u)
    _ = ∑ _u ∈ s with y _u = c, f c :=
      Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
    _ = (((s.filter (fun u ↦ y u = c)).card : ℝ) * f c) := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem card_univ_erase_cast_real {Y : Type*} [Fintype Y] [DecidableEq Y] (c₀ : Y) :
    (((Finset.univ.erase c₀).card : ℕ) : ℝ) = (Fintype.card Y : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨c₀⟩), Nat.cast_one]

private theorem card_univ_erase_erase_cast_real {Y : Type*} [Fintype Y] [DecidableEq Y]
    {c₀ c₁ : Y} (hne : c₁ ≠ c₀) :
    ((((Finset.univ.erase c₀).erase c₁).card : ℕ) : ℝ) = (Fintype.card Y : ℝ) - 2 := by
  have hmem : c₁ ∈ Finset.univ.erase c₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c₁⟩
  rw [Finset.card_erase_of_mem hmem, Nat.cast_sub (Finset.card_pos.mpr ⟨c₁, hmem⟩),
    card_univ_erase_cast_real]; ring

private theorem adjMatrix_mul_apply_eq_sum_neighborFinset {V Y : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Matrix V Y ℝ) (v : V) (c : Y) :
    (G.adjMatrix ℝ * M) v c = ∑ u ∈ G.neighborFinset v, M u c := by
  rw [Matrix.mul_apply]
  simp only [SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext u; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl

section NeighborSums

variable {V Y : Type*} [Fintype V] [Fintype Y] [DecidableEq Y]
  {G : SimpleGraph V} [DecidableRel G.Adj] {y : V → Y} {d : ℕ} {h : ℝ}

/-- In a homophilous regular graph, summing `f (y u)` over `G.neighborFinset v` splits into
`h d f (y v)` and `((1 - h) / (|Y| - 1)) d` times the sum of `f c` over `c ≠ y v`. -/
theorem IsHomophilousRegularGraph.sum_neighborFinset_eq
    (hg : IsHomophilousRegularGraph G y d h) (f : Y → ℝ) (v : V) :
    ∑ u ∈ G.neighborFinset v, f (y u) =
      h * (d : ℝ) * f (y v) +
        (1 - h) / ((Fintype.card Y : ℝ) - 1) * (d : ℝ) * ∑ c ∈ Finset.univ.erase (y v), f c := by
  rw [sum_class_fiberwise (G.neighborFinset v) y f,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (y v)), hg.card_same_label v,
    Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun c hc ↦ by
    rw [hg.card_other_label v c (Finset.ne_of_mem_erase hc)])

/-- Neighbor sum of `if y v = y u then a else b` centered at `y v`. -/
theorem IsHomophilousRegularGraph.sum_neighborFinset_ite_same
    (hg : IsHomophilousRegularGraph G y d h) (a b : ℝ) (v : V) :
    ∑ u ∈ G.neighborFinset v, (if y v = y u then a else b) =
      h * (d : ℝ) * a +
        (1 - h) / ((Fintype.card Y : ℝ) - 1) * (d : ℝ) * (((Fintype.card Y : ℝ) - 1) * b) := by
  rw [hg.sum_neighborFinset_eq (fun c ↦ if y v = c then a else b) v]
  simp only [↓reduceIte]; congr 2
  calc ∑ c ∈ Finset.univ.erase (y v), (if y v = c then a else b)
    _ = ∑ _c ∈ Finset.univ.erase (y v), b :=
      Finset.sum_congr rfl fun c hc ↦ by simp [(Finset.ne_of_mem_erase hc).symm]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_univ_erase_cast_real]

/-- Neighbor sum of `if c = y u then a else b` centered at `c ≠ y v`. -/
theorem IsHomophilousRegularGraph.sum_neighborFinset_ite_other
    (hg : IsHomophilousRegularGraph G y d h) (a b : ℝ) (v : V) {c : Y} (hc : c ≠ y v) :
    ∑ u ∈ G.neighborFinset v, (if c = y u then a else b) =
      h * (d : ℝ) * b +
        (1 - h) / ((Fintype.card Y : ℝ) - 1) * (d : ℝ) *
          (a + ((Fintype.card Y : ℝ) - 2) * b) := by
  rw [hg.sum_neighborFinset_eq (fun c' ↦ if c = c' then a else b) v]
  simp only [hc, ↓reduceIte]; congr 2
  have hmem : c ∈ Finset.univ.erase (y v) := Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase (y v)) _ hmem]; simp only [↓reduceIte]; congr 1
  calc ∑ c' ∈ (Finset.univ.erase (y v)).erase c, (if c = c' then a else b)
    _ = ∑ _c' ∈ (Finset.univ.erase (y v)).erase c, b :=
      Finset.sum_congr rfl fun c' hc' ↦ by simp [(Finset.ne_of_mem_erase hc').symm]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_univ_erase_erase_cast_real hc]

/-! ### 2. Preliminary Propagation Equations -/

/-- Multiplying `G.adjMatrix ℝ` by `oneHotMatrix y` counts neighbors of `v` in class `c`:
`h d` when `c = y v` and `((1 - h) / (|Y| - 1)) d` when `c ≠ y v`. -/
theorem adjMatrix_mul_classOneHotMatrix_apply
    (hg : IsHomophilousRegularGraph G y d h) (v : V) (c : Y) :
    (G.adjMatrix ℝ * oneHotMatrix y) v c =
      if c = y v then h * (d : ℝ) else (1 - h) / ((Fintype.card Y : ℝ) - 1) * (d : ℝ) := by
  rw [adjMatrix_mul_apply_eq_sum_neighborFinset]
  have hsum : (∑ u ∈ G.neighborFinset v, oneHotMatrix y u c) =
      (((G.neighborFinset v).filter (fun u ↦ y u = c)).card : ℝ) := by
    simp only [oneHotMatrix_apply]
    have hcongr : (∑ u ∈ G.neighborFinset v, (if c = y u then (1 : ℝ) else 0)) =
        ∑ u ∈ G.neighborFinset v, (if y u = c then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun u _ ↦ by by_cases hcu : c = y u <;> simp [hcu, eq_comm]
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]; split_ifs with hc
  · exact hc ▸ hg.card_same_label v
  · exact hg.card_other_label v c hc

end NeighborSums

private theorem symNormAdjMatrix_eq_inv_smul_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.symNormAdjMatrix = (d : ℝ)⁻¹ • G.adjMatrix ℝ := by
  rw [G.symNormAdjMatrix_eq_normAdjMatrix hreg, G.normAdjMatrix_def, one_div]

/-- Entrywise evaluation of `pndStep γ G.symNormAdjMatrix M` on a `d`-regular graph `G`. -/
theorem pndStep_symNormAdj_regular_apply {V Y : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (γ : ℝ) (M : Matrix V Y ℝ) (v : V) (c : Y) :
    pndStep γ G.symNormAdjMatrix M v c =
      γ * ((d : ℝ)⁻¹ * ∑ u ∈ G.neighborFinset v, M u c) + (1 - γ) * M v c := by
  rw [pndStep_apply, symNormAdjMatrix_eq_inv_smul_adjMatrix hreg]
  have hsum : (∑ j : V, ((d : ℝ)⁻¹ • G.adjMatrix ℝ) v j * M j c) =
      (d : ℝ)⁻¹ * (G.adjMatrix ℝ * M) v c := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [hsum, adjMatrix_mul_apply_eq_sum_neighborFinset]

/-- Setting `p = 1` in `uniformTeacherMatrix y p` recovers `oneHotMatrix y`. -/
@[simp]
theorem uniformTeacherMatrix_one {V Y : Type*} [Fintype Y] [DecidableEq Y] (y : V → Y) :
    uniformTeacherMatrix y 1 = oneHotMatrix y := by
  ext i c; simp [uniformTeacherMatrix_apply, oneHotMatrix_apply]

/-- Post-propagation probability $\beta$ on the ground-truth class for an error-free teacher. -/
def propagatedCorrectProb (γ K h p : ℝ) : ℝ :=
  (1 - γ) * p + γ * h * p + γ * ((1 - h) / (K - 1)) * (1 - p)

/-- Definitional unfolding of `propagatedCorrectProb`. -/
theorem propagatedCorrectProb_def (γ K h p : ℝ) :
    propagatedCorrectProb γ K h p =
      (1 - γ) * p + γ * h * p + γ * ((1 - h) / (K - 1)) * (1 - p) := by rfl

/-- Post-propagation probability $\beta'$ on each non-true class for an error-free teacher. -/
def propagatedOtherProb (γ K h p : ℝ) : ℝ :=
  (1 - γ) * ((1 - p) / (K - 1)) + γ * (h / (K - 1)) * (1 - p) +
    γ * ((1 - h) / (K - 1)) * p + γ * (1 - h) * ((K - 2) / (K - 1) ^ 2) * (1 - p)

/-- Definitional unfolding of `propagatedOtherProb`. -/
theorem propagatedOtherProb_def (γ K h p : ℝ) :
    propagatedOtherProb γ K h p =
      (1 - γ) * ((1 - p) / (K - 1)) + γ * (h / (K - 1)) * (1 - p) +
        γ * ((1 - h) / (K - 1)) * p + γ * (1 - h) * ((K - 2) / (K - 1) ^ 2) * (1 - p) := by rfl

/-! ### 3. Single-Node, Expected-Error, and Discrete-Error Propagation Evaluations -/

/-- Propagated probability $\beta_q$ on `y v_star` for single-node perturbation ($\epsilon = 0$). -/
def betaQ (γ K h p q : ℝ) : ℝ := (1 - γ) * q + γ * h * p + γ * ((1 - h) / (K - 1)) * (1 - p)

/-- Definitional unfolding of `betaQ`. -/
theorem betaQ_def (γ K h p q : ℝ) :
    betaQ γ K h p q = (1 - γ) * q + γ * h * p + γ * ((1 - h) / (K - 1)) * (1 - p) := by rfl

/-- Propagated probability $\beta'_q$ on `c ≠ y v_star` for single-node ($\epsilon = 0$) input. -/
def betaPrimeQ (γ K h p q : ℝ) : ℝ :=
  (1 - γ) * ((1 - q) / (K - 1)) + γ * (h / (K - 1)) * (1 - p) +
    γ * ((1 - h) / (K - 1)) * p + γ * (1 - h) * ((K - 2) / (K - 1) ^ 2) * (1 - p)

/-- Definitional unfolding of `betaPrimeQ`. -/
theorem betaPrimeQ_def (γ K h p q : ℝ) :
    betaPrimeQ γ K h p q =
      (1 - γ) * ((1 - q) / (K - 1)) + γ * (h / (K - 1)) * (1 - p) +
        γ * ((1 - h) / (K - 1)) * p + γ * (1 - h) * ((K - 2) / (K - 1) ^ 2) * (1 - p) := by rfl

/-- Propagated probability $\beta_{q,\epsilon}$ on `y v_star` under neighbor error $\epsilon$. -/
def betaQEps (γ K h p q ε : ℝ) : ℝ :=
  (1 - γ) * q + γ * h * ((1 - ε) * p + ε * ((1 - p) / (K - 1))) +
    γ * (1 - h) * (ε * (1 / (K - 1)) * p + ((K - 1 - ε) / (K - 1) ^ 2) * (1 - p))

/-- Definitional unfolding of `betaQEps`. -/
theorem betaQEps_def (γ K h p q ε : ℝ) :
    betaQEps γ K h p q ε =
      (1 - γ) * q + γ * h * ((1 - ε) * p + ε * ((1 - p) / (K - 1))) +
        γ * (1 - h) * (ε * (1 / (K - 1)) * p + ((K - 1 - ε) / (K - 1) ^ 2) * (1 - p)) := by rfl

/-- Propagated probability $\beta'_{q,\epsilon}$ on `c ≠ y v_star` under neighbor error $\epsilon$.
-/
def betaPrimeQEps (γ K h p q ε : ℝ) : ℝ :=
  (1 - γ) * ((1 - q) / (K - 1)) +
    γ * h * ((ε / (K - 1)) * p + ((K - 1 - ε) / (K - 1) ^ 2) * (1 - p)) +
    γ * ((1 - h) / (K - 1)) * (ε * (1 / (K - 1)) * (1 - p) + (1 - ε) * p) +
    γ * (1 - h) * ((K - 2) / (K - 1)) *
      ((ε / (K - 1)) * p + ((K - 1 - ε) / (K - 1) ^ 2) * (1 - p))

/-- Definitional unfolding of `betaPrimeQEps`. -/
theorem betaPrimeQEps_def (γ K h p q ε : ℝ) :
    betaPrimeQEps γ K h p q ε =
      (1 - γ) * ((1 - q) / (K - 1)) +
        γ * h * ((ε / (K - 1)) * p + ((K - 1 - ε) / (K - 1) ^ 2) * (1 - p)) +
        γ * ((1 - h) / (K - 1)) * (ε * (1 / (K - 1)) * (1 - p) + (1 - ε) * p) +
        γ * (1 - h) * ((K - 2) / (K - 1)) *
          ((ε / (K - 1)) * p + ((K - 1 - ε) / (K - 1) ^ 2) * (1 - p)) := by rfl

/-- At `ε = 0`, `betaQEps` reduces to `betaQ`. -/
@[simp]
theorem betaQEps_zero (γ K h p q : ℝ) : betaQEps γ K h p q 0 = betaQ γ K h p q := by
  rw [betaQEps_def, betaQ_def]; by_cases hK : K - 1 = 0 <;> [simp [hK]; (field_simp [hK]; ring)]

/-- At `ε = 0`, `betaPrimeQEps` reduces to `betaPrimeQ`. -/
@[simp]
theorem betaPrimeQEps_zero (γ K h p q : ℝ) : betaPrimeQEps γ K h p q 0 = betaPrimeQ γ K h p q := by
  rw [betaPrimeQEps_def, betaPrimeQ_def]
  by_cases hK : K - 1 = 0 <;> [simp [hK]; (field_simp [hK]; ring)]

/-- At `ε = 0`, `epsPerturbedTeacherMatrix` reduces to `singleNodePerturbedTeacherMatrix` whenever
`2 ≤ Fintype.card Y`. -/
theorem epsPerturbedTeacherMatrix_zero {V Y : Type*} [Fintype Y] [DecidableEq V] [DecidableEq Y]
    (y : V → Y) (v_star : V) (p q : ℝ) (hY : 2 ≤ Fintype.card Y) :
    epsPerturbedTeacherMatrix y v_star p q 0 = singleNodePerturbedTeacherMatrix y v_star p q := by
  have hY_cast : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hY
  have hY_ne : (Fintype.card Y : ℝ) - 1 ≠ 0 := by linarith
  ext i c; rw [epsPerturbedTeacherMatrix_apply, singleNodePerturbedTeacherMatrix_apply]
  split_ifs <;> field_simp [hY_ne] <;> ring

private theorem expected_teacherClassVec_eq {Y : Type*} [Fintype Y] [DecidableEq Y]
    (c₁ : Y) (p ε : ℝ) (hY : 2 ≤ Fintype.card Y) (c : Y) :
    (1 - ε) * teacherClassVec c₁ p c +
        (ε / ((Fintype.card Y : ℝ) - 1)) * ∑ c₂ ∈ Finset.univ.erase c₁, teacherClassVec c₂ p c =
      if c = c₁ then (1 - ε) * p + ε * ((1 - p) / ((Fintype.card Y : ℝ) - 1))
      else (ε / ((Fintype.card Y : ℝ) - 1)) * p +
        (((Fintype.card Y : ℝ) - 1 - ε) / ((Fintype.card Y : ℝ) - 1) ^ 2) * (1 - p) := by
  have hY_cast : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hY
  have hY_ne : (Fintype.card Y : ℝ) - 1 ≠ 0 := by linarith
  rw [teacherClassVec_apply]; split_ifs with hc
  · subst hc
    have hsum : (∑ c₂ ∈ Finset.univ.erase c, teacherClassVec c₂ p c) =
        ((Fintype.card Y : ℝ) - 1) * ((1 - p) / ((Fintype.card Y : ℝ) - 1)) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 - p) / ((Fintype.card Y : ℝ) - 1)) fun c₂ hc₂ ↦ by
          simp [teacherClassVec_apply, (Finset.ne_of_mem_erase hc₂).symm],
        Finset.sum_const, nsmul_eq_mul, card_univ_erase_cast_real]
    rw [hsum]; field_simp [hY_ne]
  · rw [← Finset.add_sum_erase (Finset.univ.erase c₁) _ (Finset.mem_erase.mpr ⟨hc, mem_univ c⟩)]
    have hrest : (∑ x ∈ (Finset.univ.erase c₁).erase c, teacherClassVec x p c) =
        ((Fintype.card Y : ℝ) - 2) * ((1 - p) / ((Fintype.card Y : ℝ) - 1)) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 - p) / ((Fintype.card Y : ℝ) - 1)) fun x hx ↦ by
          simp [teacherClassVec_apply, (Finset.ne_of_mem_erase hx).symm],
        Finset.sum_const, nsmul_eq_mul, card_univ_erase_erase_cast_real hc]
    rw [hrest]; simp only [teacherClassVec_apply, ↓reduceIte]; field_simp [hY_ne]; ring

/-- Probabilistic expectation identity justifying `epsPerturbedTeacherMatrix` at `i ≠ v_star`. -/
theorem expectedCorruptedTeacherRow_eq {V Y : Type*} [Fintype Y] [DecidableEq V] [DecidableEq Y]
    (y : V → Y) (v_star : V) (p q ε : ℝ) {i : V} (hi : i ≠ v_star)
    (hY : 2 ≤ Fintype.card Y) (c : Y) :
    (1 - ε) * teacherClassVec (y i) p c +
        (ε / ((Fintype.card Y : ℝ) - 1)) *
          ∑ c' ∈ Finset.univ.erase (y i), teacherClassVec c' p c =
      epsPerturbedTeacherMatrix y v_star p q ε i c := by
  simp only [epsPerturbedTeacherMatrix_apply, hi, ↓reduceIte]
  exact expected_teacherClassVec_eq (y i) p ε hY c

/-- Summing a uniform error rate `ε` over all vertices outside `v_star` gives `ε (|V| - 1)`. -/
theorem sum_erase_const_eps {V : Type*} [Fintype V] [DecidableEq V] (v_star : V) (ε : ℝ) :
    ∑ _u ∈ (Finset.univ : Finset V).erase v_star, ε = ε * ((Fintype.card V : ℝ) - 1) := by
  rw [Finset.sum_const, nsmul_eq_mul, card_univ_erase_cast_real, mul_comm]

private theorem sum_corruptedVertexProb_eq_one {V Y : Type*} [Fintype Y] [DecidableEq V]
    [DecidableEq Y] (y : V → Y) (v_star : V) (ε : ℝ) (hY : 2 ≤ Fintype.card Y) (u : V) :
    ∑ c : Y, corruptedVertexProb y v_star ε u c = 1 := by
  by_cases hu : u = v_star
  · simp [corruptedVertexProb_apply, hu]
  · have hY_cast : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hY
    have hY_ne : (Fintype.card Y : ℝ) - 1 ≠ 0 := by linarith
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (y u))]
    simp only [corruptedVertexProb_apply, hu, ↓reduceIte]
    have hrest : (∑ c ∈ Finset.univ.erase (y u),
        (if c = y u then 1 - ε else ε / ((Fintype.card Y : ℝ) - 1))) =
        ((Fintype.card Y : ℝ) - 1) * (ε / ((Fintype.card Y : ℝ) - 1)) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ ε / ((Fintype.card Y : ℝ) - 1)) fun c hc ↦ by
          simp [Finset.ne_of_mem_erase hc],
        Finset.sum_const, nsmul_eq_mul, card_univ_erase_cast_real]
    rw [hrest]; field_simp [hY_ne]; ring

/-- Every `corruptedLabelWeight` is nonnegative when `2 ≤ Fintype.card Y` and `ε ∈ [0, 1]`. -/
theorem corruptedLabelWeight_nonneg {V Y : Type*} [Fintype V] [Fintype Y] [DecidableEq V]
    [DecidableEq Y] (y : V → Y) (v_star : V) {ε : ℝ} (hY : 2 ≤ Fintype.card Y)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (y_hat : V → Y) :
    0 ≤ corruptedLabelWeight y v_star ε y_hat := by
  have hY_cast : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hY
  rw [corruptedLabelWeight_def]
  refine Finset.prod_nonneg fun u _ ↦ ?_
  rw [corruptedVertexProb_apply]
  split_ifs <;> linarith [div_nonneg hε₀ (show (0 : ℝ) ≤ (Fintype.card Y : ℝ) - 1 by linarith)]

/-- The product weights `corruptedLabelWeight` sum to `1` over all `y_hat : V → Y`. -/
theorem sum_corruptedLabelWeight_eq_one {V Y : Type*} [Fintype V] [Fintype Y] [DecidableEq V]
    [DecidableEq Y] (y : V → Y) (v_star : V) (ε : ℝ) (hY : 2 ≤ Fintype.card Y) :
    ∑ y_hat : V → Y, corruptedLabelWeight y v_star ε y_hat = 1 := by
  simp_rw [corruptedLabelWeight_def, ← Fintype.prod_sum,
    sum_corruptedVertexProb_eq_one y v_star ε hY, Finset.prod_const_one]

private theorem sum_corruptedLabelWeight_mul_coord {V Y : Type*} [Fintype V] [Fintype Y]
    [DecidableEq V] [DecidableEq Y] (y : V → Y) (v_star : V) (ε : ℝ)
    (hY : 2 ≤ Fintype.card Y) (i : V) (g : Y → ℝ) :
    ∑ y_hat : V → Y, corruptedLabelWeight y v_star ε y_hat * g (y_hat i) =
      ∑ c : Y, corruptedVertexProb y v_star ε i c * g c := by
  let f : V → Y → ℝ := fun u c ↦ corruptedVertexProb y v_star ε u c * if u = i then g c else 1
  have hterm : ∀ y_hat : V → Y,
      corruptedLabelWeight y v_star ε y_hat * g (y_hat i) = ∏ u : V, f u (y_hat u) := fun y_hat ↦ by
    dsimp [f]
    rw [Finset.prod_mul_distrib, ← corruptedLabelWeight_def]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    rw [Finset.prod_eq_one fun u hu ↦ by simp [Finset.ne_of_mem_erase hu], mul_one]
  simp_rw [hterm, ← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : (∏ u ∈ Finset.univ.erase i, ∑ c : Y, f u c) = 1 := by
    refine Finset.prod_eq_one fun u hu ↦ ?_
    have hui : u ≠ i := Finset.ne_of_mem_erase hu
    simpa [f, hui] using sum_corruptedVertexProb_eq_one y v_star ε hY u
  rw [hrest, mul_one]
  exact Finset.sum_congr rfl fun c _ ↦ by simp [f]

/-- Under the i.i.d. uniform teacher error model `corruptedLabelWeight`, the expected number of
misclassified vertices outside `v_star` equals `ε (|V| - 1)`. -/
theorem expected_error_count_corruptedLabelWeight {V Y : Type*} [Fintype V] [Fintype Y]
    [DecidableEq V] [DecidableEq Y] (y : V → Y) (v_star : V) (ε : ℝ)
    (hY : 2 ≤ Fintype.card Y) :
    ∑ y_hat : V → Y, corruptedLabelWeight y v_star ε y_hat *
        (((Finset.univ.erase v_star).filter (fun u ↦ y_hat u ≠ y u)).card : ℝ) =
      ε * ((Fintype.card V : ℝ) - 1) := by
  have hY_cast : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hY
  have hY_ne : (Fintype.card Y : ℝ) - 1 ≠ 0 := by linarith
  have hcard : ∀ y_hat : V → Y,
      (((Finset.univ.erase v_star).filter (fun u ↦ y_hat u ≠ y u)).card : ℝ) =
        ∑ u ∈ Finset.univ.erase v_star, if y_hat u = y u then (0 : ℝ) else 1 := fun y_hat ↦ by
    have hcongr : (∑ u ∈ Finset.univ.erase v_star, if y_hat u = y u then (0 : ℝ) else 1) =
        ∑ u ∈ Finset.univ.erase v_star, if y_hat u ≠ y u then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun u _ ↦ by by_cases h : y_hat u = y u <;> simp [h]
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ u ∈ (Finset.univ : Finset V).erase v_star,
      (∑ y_hat : V → Y, corruptedLabelWeight y v_star ε y_hat *
        if y_hat u = y u then (0 : ℝ) else 1) = ε := fun u hu ↦ by
    have huv : u ≠ v_star := Finset.ne_of_mem_erase hu
    rw [sum_corruptedLabelWeight_mul_coord y v_star ε hY u
      (fun c ↦ if c = y u then (0 : ℝ) else 1),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (y u))]
    simp only [corruptedVertexProb_apply, huv, ↓reduceIte, mul_zero, zero_add]
    have hrest : (∑ c ∈ Finset.univ.erase (y u),
        (if c = y u then 1 - ε else ε / ((Fintype.card Y : ℝ) - 1)) *
          if c = y u then (0 : ℝ) else 1) =
        ((Fintype.card Y : ℝ) - 1) * (ε / ((Fintype.card Y : ℝ) - 1)) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ ε / ((Fintype.card Y : ℝ) - 1)) fun c hc ↦ by
          simp [Finset.ne_of_mem_erase hc],
        Finset.sum_const, nsmul_eq_mul, card_univ_erase_cast_real]
    rw [hrest]; field_simp [hY_ne]
  rw [Finset.sum_congr rfl hcoord, sum_erase_const_eps]

/-- Under `corruptedLabelWeight`, the expected entry of `discreteTeacherMatrix` equals
`epsPerturbedTeacherMatrix` at every vertex `i` and class `c`. -/
theorem expected_discreteTeacherMatrix_eq_epsPerturbedTeacherMatrix {V Y : Type*} [Fintype V]
    [Fintype Y] [DecidableEq V] [DecidableEq Y] (y : V → Y) (v_star : V) (p q ε : ℝ)
    (hY : 2 ≤ Fintype.card Y) (i : V) (c : Y) :
    ∑ y_hat : V → Y, corruptedLabelWeight y v_star ε y_hat *
        discreteTeacherMatrix y y_hat v_star p q i c =
      epsPerturbedTeacherMatrix y v_star p q ε i c := by
  by_cases hi : i = v_star
  · subst hi
    simp only [discreteTeacherMatrix_apply, epsPerturbedTeacherMatrix_apply, ↓reduceIte,
      ← Finset.sum_mul, sum_corruptedLabelWeight_eq_one y i ε hY, one_mul]
  · have hdisc : ∀ y_hat : V → Y,
        discreteTeacherMatrix y y_hat v_star p q i c = teacherClassVec (y_hat i) p c :=
      fun y_hat ↦ by rw [discreteTeacherMatrix_def]; simp [hi]
    simp_rw [hdisc]
    rw [sum_corruptedLabelWeight_mul_coord y v_star ε hY i (fun c' ↦ teacherClassVec c' p c),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (y i)),
      ← expectedCorruptedTeacherRow_eq y v_star p q ε hi hY c]
    simp only [corruptedVertexProb_apply, hi, ↓reduceIte, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun c' hc' ↦ by simp [Finset.ne_of_mem_erase hc']

/-- By linearity of `pndStep`, the expected post-propagation score of `discreteTeacherMatrix` under
`corruptedLabelWeight` equals `pndStep` applied to `epsPerturbedTeacherMatrix`. -/
theorem expected_pndStep_discreteTeacherMatrix_eq {V Y : Type*} [Fintype V] [Fintype Y]
    [DecidableEq V] [DecidableEq Y] (A_tilde : Matrix V V ℝ) (y : V → Y) (v_star : V)
    (γ p q ε : ℝ) (hY : 2 ≤ Fintype.card Y) (i : V) (c : Y) :
    ∑ y_hat : V → Y, corruptedLabelWeight y v_star ε y_hat *
        pndStep γ A_tilde (discreteTeacherMatrix y y_hat v_star p q) i c =
      pndStep γ A_tilde (epsPerturbedTeacherMatrix y v_star p q ε) i c := by
  simp only [pndStep_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · simp_rw [show ∀ y_hat : V → Y,
        corruptedLabelWeight y v_star ε y_hat *
          (γ * ∑ j : V, A_tilde i j * discreteTeacherMatrix y y_hat v_star p q j c) =
        γ * ∑ j : V, A_tilde i j *
          (corruptedLabelWeight y v_star ε y_hat *
            discreteTeacherMatrix y y_hat v_star p q j c) from
      fun y_hat ↦ by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum,
      expected_discreteTeacherMatrix_eq_epsPerturbedTeacherMatrix y v_star p q ε hY j c]
  · simp_rw [show ∀ y_hat : V → Y,
        corruptedLabelWeight y v_star ε y_hat *
          ((1 - γ) * discreteTeacherMatrix y y_hat v_star p q i c) =
        (1 - γ) * (corruptedLabelWeight y v_star ε y_hat *
          discreteTeacherMatrix y y_hat v_star p q i c) from fun _ ↦ by ring]
    rw [← Finset.mul_sum,
      expected_discreteTeacherMatrix_eq_epsPerturbedTeacherMatrix y v_star p q ε hY i c]

section MatrixPropagation

variable {V Y : Type*} [Fintype V] [Fintype Y] [DecidableEq V] [DecidableEq Y]
  {G : SimpleGraph V} [DecidableRel G.Adj] {y : V → Y} {d : ℕ} {h : ℝ}

/-- Unnormalized one-hot propagation `(A + I) Y` on a homophilous `d`-regular graph. -/
theorem adjAddOne_mul_classOneHotMatrix_apply
    (hg : IsHomophilousRegularGraph G y d h) (v : V) (c : Y) :
    ((G.adjMatrix ℝ + (1 : Matrix V V ℝ)) * oneHotMatrix y) v c =
      if c = y v then h * (d : ℝ) + 1 else (1 - h) / ((Fintype.card Y : ℝ) - 1) * (d : ℝ) := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
    adjMatrix_mul_classOneHotMatrix_apply hg, oneHotMatrix_apply]; split_ifs <;> ring

/-- Weighted unnormalized one-hot propagation `(γ A + (1 - γ) I) Y`. -/
theorem gammaAdjAddOneSub_mul_classOneHotMatrix_apply
    (hg : IsHomophilousRegularGraph G y d h) (γ : ℝ) (v : V) (c : Y) :
    ((γ • G.adjMatrix ℝ + (1 - γ) • (1 : Matrix V V ℝ)) * oneHotMatrix y) v c =
      if c = y v then γ * h * (d : ℝ) + (1 - γ)
      else γ * ((1 - h) / ((Fintype.card Y : ℝ) - 1)) * (d : ℝ) := by
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, adjMatrix_mul_classOneHotMatrix_apply hg,
    oneHotMatrix_apply, smul_eq_mul, smul_eq_mul]; split_ifs <;> ring

/-- Normalized one-hot propagation `(γ D^{-1/2} A D^{-1/2} + (1 - γ) I) Y` when `0 < d`. -/
theorem gammaNormAdjAddOneSub_mul_classOneHotMatrix_apply
    (hg : IsHomophilousRegularGraph G y d h) (hd : 0 < d) (γ : ℝ) (v : V) (c : Y) :
    ((γ • G.symNormAdjMatrix + (1 - γ) • (1 : Matrix V V ℝ)) * oneHotMatrix y) v c =
      if c = y v then γ * h + (1 - γ) else γ * ((1 - h) / ((Fintype.card Y : ℝ) - 1)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  rw [symNormAdjMatrix_eq_inv_smul_adjMatrix hg.isRegular, Matrix.add_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.smul_apply, adjMatrix_mul_classOneHotMatrix_apply hg,
    oneHotMatrix_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  split_ifs <;> [field_simp [hd_ne]; (field_simp [hd_ne]; ring)]

private theorem pndStep_symNormAdj_of_neighbor_ite
    (hg : IsHomophilousRegularGraph G y d h) (hd : 0 < d) (γ a b : ℝ)
    (M : Matrix V Y ℝ) (v : V) (c : Y)
    (hN : ∀ u ∈ G.neighborFinset v, M u c = if c = y u then a else b) :
    pndStep γ G.symNormAdjMatrix M v c =
      if c = y v then
        γ * (h * a + (1 - h) / ((Fintype.card Y : ℝ) - 1) * (((Fintype.card Y : ℝ) - 1) * b)) +
          (1 - γ) * M v c
      else
        γ * (h * b + (1 - h) / ((Fintype.card Y : ℝ) - 1) *
          (a + ((Fintype.card Y : ℝ) - 2) * b)) + (1 - γ) * M v c := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  rw [pndStep_symNormAdj_regular_apply hg.isRegular, Finset.sum_congr rfl hN]
  split_ifs with hc
  · subst hc; rw [hg.sum_neighborFinset_ite_same]; field_simp [hd_ne]
  · rw [hg.sum_neighborFinset_ite_other _ _ v hc]; field_simp [hd_ne]

/-- One-step normalized propagation of `uniformTeacherMatrix y p` yields `propagatedCorrectProb` on
`y v` and `propagatedOtherProb` on `c ≠ y v`. -/
theorem gammaNormAdjAddOneSub_mul_uniformTeacherMatrix_apply
    (hg : IsHomophilousRegularGraph G y d h) (hd : 0 < d) (hY : 2 ≤ Fintype.card Y)
    (γ p : ℝ) (v : V) (c : Y) :
    pndStep γ G.symNormAdjMatrix (uniformTeacherMatrix y p) v c =
      if c = y v then propagatedCorrectProb γ (Fintype.card Y) h p
      else propagatedOtherProb γ (Fintype.card Y) h p := by
  have hY_cast : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hY
  have hY_ne : (Fintype.card Y : ℝ) - 1 ≠ 0 := by linarith
  rw [pndStep_symNormAdj_of_neighbor_ite hg hd γ p ((1 - p) / ((Fintype.card Y : ℝ) - 1)) _ v c
    (fun _ _ ↦ uniformTeacherMatrix_apply _ _ _ _)]
  split_ifs with hc <;> simp only [uniformTeacherMatrix_apply, hc, ↓reduceIte]
  · rw [propagatedCorrectProb_def]; field_simp [hY_ne]; ring
  · rw [propagatedOtherProb_def]; field_simp [hY_ne]; ring

/-- At `v_star`, one step of normalized propagation on `singleNodePerturbedTeacherMatrix` yields
`betaQ` on `y v_star` and `betaPrimeQ` on `c ≠ y v_star`. -/
theorem gammaNormAdjAddOneSub_mul_singleNodePerturbedTeacherMatrix_apply
    (hg : IsHomophilousRegularGraph G y d h) (hd : 0 < d) (hY : 2 ≤ Fintype.card Y)
    (v_star : V) (γ p q : ℝ) (c : Y) :
    pndStep γ G.symNormAdjMatrix (singleNodePerturbedTeacherMatrix y v_star p q) v_star c =
      if c = y v_star then betaQ γ (Fintype.card Y) h p q
      else betaPrimeQ γ (Fintype.card Y) h p q := by
  have hY_cast : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hY
  have hY_ne : (Fintype.card Y : ℝ) - 1 ≠ 0 := by linarith
  rw [pndStep_symNormAdj_of_neighbor_ite hg hd γ p ((1 - p) / ((Fintype.card Y : ℝ) - 1)) _ v_star
    c (fun u hu ↦ by
      have hne : u ≠ v_star := fun h0 ↦ G.notMem_neighborFinset_self v_star (by rwa [h0] at hu)
      simp [singleNodePerturbedTeacherMatrix_apply, hne])]
  split_ifs with hc <;> simp only [singleNodePerturbedTeacherMatrix_apply, hc, ↓reduceIte]
  · rw [betaQ_def]; field_simp [hY_ne]; ring
  · rw [betaPrimeQ_def]; field_simp [hY_ne]; ring

/-- At `v_star`, one step of normalized propagation on `epsPerturbedTeacherMatrix` yields `betaQEps`
on `y v_star` and `betaPrimeQEps` on `c ≠ y v_star`. -/
theorem gammaNormAdjAddOneSub_mul_epsPerturbedTeacherMatrix_apply
    (hg : IsHomophilousRegularGraph G y d h) (hd : 0 < d) (hY : 2 ≤ Fintype.card Y)
    (v_star : V) (γ p q ε : ℝ) (c : Y) :
    pndStep γ G.symNormAdjMatrix (epsPerturbedTeacherMatrix y v_star p q ε) v_star c =
      if c = y v_star then betaQEps γ (Fintype.card Y) h p q ε
      else betaPrimeQEps γ (Fintype.card Y) h p q ε := by
  have hY_cast : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hY
  have hY_ne : (Fintype.card Y : ℝ) - 1 ≠ 0 := by linarith
  let a : ℝ := (1 - ε) * p + ε * ((1 - p) / ((Fintype.card Y : ℝ) - 1))
  let b : ℝ := (ε / ((Fintype.card Y : ℝ) - 1)) * p +
    (((Fintype.card Y : ℝ) - 1 - ε) / ((Fintype.card Y : ℝ) - 1) ^ 2) * (1 - p)
  rw [pndStep_symNormAdj_of_neighbor_ite hg hd γ a b _ v_star c (fun u hu ↦ by
      have hne : u ≠ v_star := fun h0 ↦ G.notMem_neighborFinset_self v_star (by rwa [h0] at hu)
      simp [epsPerturbedTeacherMatrix_apply, hne, a, b])]
  split_ifs with hc <;> simp only [epsPerturbedTeacherMatrix_apply, hc, ↓reduceIte]
  · rw [betaQEps_def]; dsimp [a, b]; field_simp [hY_ne]; ring
  · rw [betaPrimeQEps_def]; dsimp [a, b]; field_simp [hY_ne]; ring

private theorem sum_neighborFinset_discreteTeacherMatrix_eq {y_hat : V → Y} {v_star : V} {ε : ℝ}
    (hg : IsHomophilousRegularGraph G y d h)
    (herr : IsUniformNeighborError G y y_hat v_star d h ε)
    (hY : 2 ≤ Fintype.card Y) (p q : ℝ) (c : Y) :
    ∑ u ∈ G.neighborFinset v_star, discreteTeacherMatrix y y_hat v_star p q u c =
      ∑ u ∈ G.neighborFinset v_star, epsPerturbedTeacherMatrix y v_star p q ε u c := by
  let N := G.neighborFinset v_star
  let a : ℝ := (1 - ε) * p + ε * ((1 - p) / ((Fintype.card Y : ℝ) - 1))
  let b : ℝ := (ε / ((Fintype.card Y : ℝ) - 1)) * p +
    (((Fintype.card Y : ℝ) - 1 - ε) / ((Fintype.card Y : ℝ) - 1) ^ 2) * (1 - p)
  have hdisc : (∑ u ∈ N, discreteTeacherMatrix y y_hat v_star p q u c) =
      ∑ u ∈ N, teacherClassVec (y_hat u) p c := Finset.sum_congr rfl fun u hu ↦ by
    simp [discreteTeacherMatrix_apply, teacherClassVec_apply,
      show u ≠ v_star from fun h0 ↦ G.notMem_neighborFinset_self v_star (by rwa [h0] at hu)]
  have heps : (∑ u ∈ N, epsPerturbedTeacherMatrix y v_star p q ε u c) =
      ∑ u ∈ N, (if c = y u then a else b) := Finset.sum_congr rfl fun u hu ↦ by
    simp [epsPerturbedTeacherMatrix_apply, a, b,
      show u ≠ v_star from fun h0 ↦ G.notMem_neighborFinset_self v_star (by rwa [h0] at hu)]
  rw [hdisc, heps,
    ← Finset.sum_fiberwise_of_maps_to (g := y) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
    ← Finset.sum_fiberwise_of_maps_to (s := N) (g := y) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  have hrhs : (∑ u ∈ N with y u = c₁, (if c = y u then a else b)) =
      (((N.filter (fun u ↦ y u = c₁)).card : ℝ) * (if c = c₁ then a else b)) := by
    rw [Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hrhs,
    sum_class_fiberwise (N.filter (fun u ↦ y u = c₁)) y_hat (fun c₂ ↦ teacherClassVec c₂ p c)]
  have hfilter : ∀ c₂ : Y, (N.filter (fun u ↦ y u = c₁)).filter (fun u ↦ y_hat u = c₂) =
      N.filter (fun u ↦ y u = c₁ ∧ y_hat u = c₂) := fun c₂ ↦ by ext u; simp [and_assoc]
  simp only [hfilter]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₁),
    ← expected_teacherClassVec_eq c₁ p ε hY c]
  by_cases hc₁ : c₁ = y v_star
  · subst hc₁; rw [herr.card_same_pred_same, hg.card_same_label v_star,
      Finset.sum_congr rfl fun c₂ hc₂ ↦ by
        rw [herr.card_same_pred_other c₂ (Finset.ne_of_mem_erase hc₂)],
      ← Finset.mul_sum]; ring
  · rw [herr.card_other_pred_same c₁ hc₁, hg.card_other_label v_star c₁ hc₁,
      Finset.sum_congr rfl fun c₂ hc₂ ↦ by
        rw [herr.card_other_pred_other c₁ c₂ hc₁ (Finset.ne_of_mem_erase hc₂)],
      ← Finset.mul_sum]; ring

/-- At `v_star`, one step of normalized propagation on `discreteTeacherMatrix` under
`IsUniformNeighborError` yields `betaQEps` on `y v_star` and `betaPrimeQEps` on other classes. -/
theorem gammaNormAdjAddOneSub_mul_discreteTeacherMatrix_apply {y_hat : V → Y} {ε : ℝ} {v_star : V}
    (hg : IsHomophilousRegularGraph G y d h)
    (herr : IsUniformNeighborError G y y_hat v_star d h ε)
    (hd : 0 < d) (hY : 2 ≤ Fintype.card Y) (γ p q : ℝ) (c : Y) :
    pndStep γ G.symNormAdjMatrix (discreteTeacherMatrix y y_hat v_star p q) v_star c =
      if c = y v_star then betaQEps γ (Fintype.card Y) h p q ε
      else betaPrimeQEps γ (Fintype.card Y) h p q ε := by
  rw [← gammaNormAdjAddOneSub_mul_epsPerturbedTeacherMatrix_apply hg hd hY v_star γ p q ε c,
    pndStep_symNormAdj_regular_apply hg.isRegular, pndStep_symNormAdj_regular_apply hg.isRegular,
    sum_neighborFinset_discreteTeacherMatrix_eq hg herr hY p q c]
  simp [discreteTeacherMatrix_apply, epsPerturbedTeacherMatrix_apply]

end MatrixPropagation

end

end Papers.arxiv_2311_17781
