module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Qiu, "Random Projections of Sparse
   Adjacency Matrices", arXiv:2309.01360, https://arxiv.org/abs/2309.01360. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01360.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Support

/-!
# Refutations of the first- and second-order Bernstein scaling theorems

This module disproves both parts of **Theorem A.1** (`Thm:FirstOrderScaling`, `eq:EQTrueQuery` at
`main.tex:279` and `eq:EQFalseQuery` at `main.tex:283`) and both parts of **Theorem A.2**
(`Thm:SecondOrderScaling`, `eq:ECTrueQuery` at `main.tex:331` and `eq:ECFalseQuery` at
`main.tex:335`) from Frank Qiu, "Random Projections of Sparse Adjacency Matrices"
(`arXiv:2309.01360`).

In every case, the refutation holds for **every** projection dimension `d ≥ 1` on simple,
loopless, oriented, bipartite (and acyclic) directed graphs with exact edge count and exact
maximum node degree `l / 2`. The underlying mathematical obstruction is that the paper applies
Bernstein's inequality for independent bounded summands to sums of strongly dependent quadratic
and cubic products of spherical dot products; on graphs containing a complete bipartite block
`K_{s, s}`, all `2s + O(1)` vertex vectors fall simultaneously into an open cap of `𝕊^{d-1}`
with probability `q^{2s + O(1)} = exp(-Θ_d(s))`, causing a `Θ(s²)` (first-order) or `Θ(s⁴)`
(second-order) deviation whose claimed Bernstein bound decays as `exp(-Θ(s²))` or `exp(-Θ(s⁴))`.

## Main results

* `Papers.arxiv_2309_01360.sphere_cap_measure_pos` and
  `Papers.arxiv_2309_01360.inner_gt_half_of_mem_sphereCap`: open-cap positivity and pairwise
  inner-product lower bound `⟨x, y⟩ > 1 / 2` on `𝕊^{d-1}` for every `d ≥ 1`.
* `Papers.arxiv_2309_01360.refute_firstOrderScaling_trueQuery`: disproof of
  `Thm:FirstOrderScaling` (1) (`eq:EQTrueQuery`, `main.tex:279`) for every `d ≥ 1`.
* `Papers.arxiv_2309_01360.refute_firstOrderScaling_falseQuery`: disproof of
  `Thm:FirstOrderScaling` (2) (`eq:EQFalseQuery`, `main.tex:283`) for every `d ≥ 1`.
* `Papers.arxiv_2309_01360.refute_secondOrderScaling_trueQuery`: disproof of
  `Thm:SecondOrderScaling` (1) (`eq:ECTrueQuery`, `main.tex:331`) for every `d ≥ 1`.
* `Papers.arxiv_2309_01360.refute_secondOrderScaling_falseQuery`: disproof of
  `Thm:SecondOrderScaling` (2) (`eq:ECFalseQuery`, `main.tex:335`) for every `d ≥ 1`.
* `Papers.arxiv_2309_01360.secondOrderScaling_varianceProxy_neg_at_k_two`: the claimed
  second-order variance proxy evaluates to `-1 < 0` at `k = 2, d = 1` for every `l`.
* `Papers.arxiv_2309_01360.standingHypotheses_scaling_nonvacuity`: unconditional non-degenerate
  joint inhabitation witness for all standing and local hypotheses of Theorems A.1 and A.2.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2309_01360

section OpenCapMachinery

/-- Canonical north-pole unit vector `e₀ ∈ 𝕊^{d-1}` for `d ≥ 1`. -/
def sphereNorthPole (d : ℕ) [NeZero d] : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1, by
    rw [mem_sphere_zero_iff_norm]
    simp [EuclideanSpace.single]⟩

/-- Open spherical cap of radius `1 / 2` around `sphereNorthPole d` on `𝕊^{d-1}`. -/
def sphereCap (d : ℕ) [NeZero d] : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {x | dist (x : EuclideanSpace ℝ (Fin d)) (sphereNorthPole d : EuclideanSpace ℝ (Fin d)) < 1 / 2}

/-- The spherical cap `sphereCap d` is an open subset of `𝕊^{d-1}`. -/
theorem isOpen_sphereCap (d : ℕ) [NeZero d] : IsOpen (sphereCap d) :=
  isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const

/-- The north pole belongs to `sphereCap d`. -/
theorem sphereNorthPole_mem_sphereCap (d : ℕ) [NeZero d] :
    sphereNorthPole d ∈ sphereCap d := by
  simp [sphereCap]

/-- Any two points in `sphereCap d` have inner product strictly greater than `1 / 2`. -/
theorem inner_gt_half_of_mem_sphereCap {d : ℕ} [NeZero d]
    {x y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hx : x ∈ sphereCap d) (hy : y ∈ sphereCap d) :
    (1 / 2 : ℝ) < ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
  have hdx : dist (x : EuclideanSpace ℝ (Fin d)) (sphereNorthPole d : EuclideanSpace ℝ (Fin d)) <
      1 / 2 := hx
  have hdy : dist (y : EuclideanSpace ℝ (Fin d)) (sphereNorthPole d : EuclideanSpace ℝ (Fin d)) <
      1 / 2 := hy
  have hdxy : ‖(x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d))‖ < 1 := by
    rw [← dist_eq_norm]
    have htri := dist_triangle (x : EuclideanSpace ℝ (Fin d))
      (sphereNorthPole d : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d))
    rw [dist_comm (sphereNorthPole d : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d))]
      at htri
    linarith
  have hsq : ‖(x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d))‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg ((x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)))]
  rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2] at hsq
  linarith

/-- For every `d ≥ 1`, the open cap `sphereCap d` has strictly positive probability under the
uniform sphere measure on `𝕊^{d-1}`. -/
theorem sphere_cap_measure_pos (d : ℕ) [NeZero d] :
    0 < (TauCeti.Probability.uniformSphereMeasure
      (EuclideanSpace ℝ (Fin d))).real (sphereCap d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by
      rw [finrank_euclideanSpace_fin]
      exact Nat.pos_of_ne_zero (NeZero.ne d))
  have hmem : sphereNorthPole d ∈
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).support := by
    rw [TauCeti.Probability.support_uniformSphereMeasure]
    exact mem_univ _
  have hpos :
      0 < TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) (sphereCap d) :=
    (Measure.mem_support_iff_forall (sphereNorthPole d)).mp hmem (sphereCap d)
      ((isOpen_sphereCap d).mem_nhds (sphereNorthPole_mem_sphereCap d))
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

/-- The probability that every vertex in `V` independently lands in `sphereCap d` is `q ^ |V|`. -/
theorem sphereSampleMeasure_pi_sphereCap (V : Type*) [Fintype V] (d : ℕ) [NeZero d] :
    (sphereSampleMeasure V d).real (Set.univ.pi fun _ : V ↦ sphereCap d) =
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real (sphereCap d)) ^
        Fintype.card V := by
  rw [Measure.real, sphereSampleMeasure_eq_pi,
    Measure.pi_pi _ (fun _ ↦ sphereCap d), ENNReal.toReal_prod]
  simp [Measure.real]

/-- Exponential-vs-quadratic dominance lemma: for any `q > 0`, `a > 0`, and offset `c : ℕ`, there
exists `s ≥ 4` such that `2 * exp (-a * s²) < q ^ (2 * s + c)`. -/
theorem exists_nat_ge_four_two_exp_neg_sq_lt_pow {q a : ℝ} (hq : 0 < q) (ha : 0 < a) (c : ℕ) :
    ∃ s : ℕ, 4 ≤ s ∧ 2 * Real.exp (-(a * (s : ℝ) ^ 2)) < q ^ (2 * s + c) := by
  let L : ℝ := max 0 (-Real.log q)
  obtain ⟨N, hN⟩ := exists_nat_gt ((Real.log 2 + ((2 + c : ℕ) : ℝ) * L + 1) / a)
  refine ⟨max 4 N, le_max_left _ _, ?_⟩
  set s := max 4 N
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by
    have : 4 ≤ s := le_max_left _ _
    exact_mod_cast (by omega : 1 ≤ s)
  have hsN : (N : ℝ) ≤ (s : ℝ) := by exact_mod_cast le_max_right 4 N
  have hs_gt : (Real.log 2 + ((2 + c : ℕ) : ℝ) * L + 1) / a < (s : ℝ) := lt_of_lt_of_le hN hsN
  have has : Real.log 2 + ((2 + c : ℕ) : ℝ) * L + 1 < a * (s : ℝ) := by
    rw [div_lt_iff₀ ha] at hs_gt
    linarith
  have has2 : Real.log 2 + ((2 + c : ℕ) : ℝ) * L * (s : ℝ) < a * (s : ℝ) ^ 2 := by
    have hmul : (Real.log 2 + ((2 + c : ℕ) : ℝ) * L + 1) * (s : ℝ) < a * (s : ℝ) * (s : ℝ) :=
      mul_lt_mul_of_pos_right has (by linarith)
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have hlin : ((2 * s + c : ℕ) : ℝ) * (-Real.log q) ≤ ((2 + c : ℕ) : ℝ) * L * (s : ℝ) := by
    have hL : -Real.log q ≤ L := le_max_right 0 _
    have hL_nn : 0 ≤ L := le_max_left 0 _
    have h2sc : ((2 * s + c : ℕ) : ℝ) ≤ ((2 + c : ℕ) : ℝ) * (s : ℝ) := by
      push_cast
      have : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      nlinarith
    calc
      ((2 * s + c : ℕ) : ℝ) * (-Real.log q)
          ≤ ((2 * s + c : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)
      _ ≤ (((2 + c : ℕ) : ℝ) * (s : ℝ)) * L := mul_le_mul_of_nonneg_right h2sc hL_nn
      _ = ((2 + c : ℕ) : ℝ) * L * (s : ℝ) := by ring
  have hexp_lt : Real.log 2 - a * (s : ℝ) ^ 2 < ((2 * s + c : ℕ) : ℝ) * Real.log q := by
    linarith
  have hpow : q ^ (2 * s + c) = Real.exp (((2 * s + c : ℕ) : ℝ) * Real.log q) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq, mul_comm]
  rw [hpow]
  have h2 : (2 : ℝ) * Real.exp (-(a * (s : ℝ) ^ 2)) =
      Real.exp (Real.log 2 - a * (s : ℝ) ^ 2) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [h2]
  exact Real.exp_lt_exp.mpr hexp_lt

end OpenCapMachinery

section CounterexampleGraphs

/-- Disjoint bipartite block `K_{s, s}` embedded on vertices `offset .. offset + 2s - 1` of
`Fin (2 * s + offset)`. -/
def bipartiteBlock (offset s : ℕ) : Finset (Fin (2 * s + offset) × Fin (2 * s + offset)) :=
  (Finset.univ : Finset (Fin s × Fin s)).image fun p ↦
    (⟨offset + p.1.val, by omega⟩, ⟨offset + s + p.2.val, by omega⟩)

private lemma mem_bipartiteBlock_iff {offset s : ℕ}
    {e : Fin (2 * s + offset) × Fin (2 * s + offset)} :
    e ∈ bipartiteBlock offset s ↔
      (offset ≤ e.1.val ∧ e.1.val < offset + s) ∧
        (offset + s ≤ e.2.val ∧ e.2.val < offset + 2 * s) := by
  simp only [bipartiteBlock, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨i, j, rfl⟩
    have hi := i.isLt
    have hj := j.isLt
    dsimp only
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    refine ⟨⟨e.1.val - offset, by omega⟩, ⟨e.2.val - (offset + s), by omega⟩, ?_⟩
    ext <;> dsimp <;> omega

private lemma card_bipartiteBlock (offset s : ℕ) :
    (bipartiteBlock offset s).card = s ^ 2 := by
  rw [bipartiteBlock, Finset.card_image_of_injective]
  · simp [sq]
  · intro p q h
    have h1 := congrArg (fun x ↦ x.1.val) h
    have h2 := congrArg (fun x ↦ x.2.val) h
    dsimp at h1 h2
    ext <;> omega

private lemma isOriented_bipartiteBlock (offset s : ℕ) :
    IsOriented (bipartiteBlock offset s) := by
  rw [isOriented_iff]
  intro u v huv hvu
  rw [mem_bipartiteBlock_iff] at huv hvu
  dsimp at huv hvu
  omega

private lemma totalDegree_bipartiteBlock (offset s : ℕ) (v : Fin (2 * s + offset)) :
    totalDegree (bipartiteBlock offset s) v =
      if offset ≤ v.val then s else 0 := by
  have hvlt := v.isLt
  have hout : outDegree (bipartiteBlock offset s) v =
      if offset ≤ v.val ∧ v.val < offset + s then s else 0 := by
    rw [outDegree_eq_card_filter]
    by_cases hv : offset ≤ v.val ∧ v.val < offset + s
    · simp only [hv]
      have heq : ((bipartiteBlock offset s).filter fun e ↦ e.1 = v) =
          (Finset.univ : Finset (Fin s)).image fun j ↦ (v, ⟨offset + s + j.val, by omega⟩) := by
        ext e
        simp only [Finset.mem_filter, mem_bipartiteBlock_iff, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨⟨_, h2⟩, rfl⟩
          exact ⟨⟨e.2.val - (offset + s), by omega⟩, by ext <;> dsimp; omega⟩
        · rintro ⟨j, rfl⟩
          have hj := j.isLt
          dsimp only
          exact ⟨⟨hv, ⟨by omega, by omega⟩⟩, rfl⟩
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro i j h
        have h2 := congrArg (fun x ↦ x.2.val) h
        dsimp at h2
        ext; omega
    · simp only [hv, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he h1
      rw [mem_bipartiteBlock_iff] at he
      subst h1
      exact hv he.1
  have hin : inDegree (bipartiteBlock offset s) v =
      if offset + s ≤ v.val then s else 0 := by
    rw [inDegree_eq_card_filter]
    by_cases hv : offset + s ≤ v.val
    · simp only [hv, ↓reduceIte]
      have heq : ((bipartiteBlock offset s).filter fun e ↦ e.2 = v) =
          (Finset.univ : Finset (Fin s)).image fun i ↦ (⟨offset + i.val, by omega⟩, v) := by
        ext e
        simp only [Finset.mem_filter, mem_bipartiteBlock_iff, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨⟨h1, _⟩, rfl⟩
          exact ⟨⟨e.1.val - offset, by omega⟩, by ext <;> dsimp; omega⟩
        · rintro ⟨i, rfl⟩
          have hi := i.isLt
          dsimp only
          exact ⟨⟨⟨by omega, by omega⟩, ⟨hv, by omega⟩⟩, rfl⟩
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro i j h
        have h1 := congrArg (fun x ↦ x.1.val) h
        dsimp at h1
        ext; omega
    · simp only [hv, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he h2
      rw [mem_bipartiteBlock_iff] at he
      subst h2
      exact hv he.2.1
  rw [totalDegree_eq_add, hout, hin]
  split_ifs <;> omega

/-- Counterexample graph for `Thm:FirstOrderScaling` (1) (`eq:EQTrueQuery`): edge `(0, 1)` plus a
vertex-disjoint complete bipartite block `K_{s, s}` on `Fin (2 * s + 2)`. -/
def firstOrderTrueGraph (s : ℕ) : Finset (Fin (2 * s + 2) × Fin (2 * s + 2)) :=
  insert (⟨0, by omega⟩, ⟨1, by omega⟩) (bipartiteBlock 2 s)

/-- Counterexample graph for `Thm:FirstOrderScaling` (2) (`eq:EQFalseQuery`): complete bipartite
block `K_{s, s}` on vertices `2 .. 2s + 1` of `Fin (2 * s + 2)`, leaving `0` and `1` isolated. -/
def firstOrderFalseGraph (s : ℕ) : Finset (Fin (2 * s + 2) × Fin (2 * s + 2)) :=
  bipartiteBlock 2 s

/-- Counterexample graph for `Thm:SecondOrderScaling` (1) (`eq:ECTrueQuery`): unique composable
2-path `(0, 1), (1, 2)` plus a vertex-disjoint complete bipartite block `K_{s, s}` on
`Fin (2 * s + 3)`. -/
def secondOrderTrueGraph (s : ℕ) : Finset (Fin (2 * s + 3) × Fin (2 * s + 3)) :=
  insert (⟨0, by omega⟩, ⟨1, by omega⟩)
    (insert (⟨1, by omega⟩, ⟨2, by omega⟩) (bipartiteBlock 3 s))

/-- Counterexample graph for `Thm:SecondOrderScaling` (2) (`eq:ECFalseQuery`): unique composable
2-path `(0, 1), (1, 2)` plus `K_{s, s}` on vertices `5 .. 2s + 4` of `Fin (2 * s + 5)`, leaving
false-query vertices `3` and `4` isolated. -/
def secondOrderFalseGraph (s : ℕ) : Finset (Fin (2 * s + 5) × Fin (2 * s + 5)) :=
  insert (⟨0, by omega⟩, ⟨1, by omega⟩)
    (insert (⟨1, by omega⟩, ⟨2, by omega⟩) (bipartiteBlock 5 s))

/-- `firstOrderTrueGraph s` is oriented (hence loopless), has `s² + 1` edges, contains `(0, 1)`,
and has maximum total degree `s` for `s ≥ 1`. -/
theorem firstOrderTrueGraph_props {s : ℕ} (hs : 1 ≤ s) :
    IsOriented (firstOrderTrueGraph s) ∧
      (firstOrderTrueGraph s).card = s ^ 2 + 1 ∧
      ((⟨0, by omega⟩, ⟨1, by omega⟩) ∈ firstOrderTrueGraph s) ∧
      HasMaxDegreeLe (firstOrderTrueGraph s) s ∧
      (∃ v, totalDegree (firstOrderTrueGraph s) v = s) := by
  have hnotmem : (⟨0, by omega⟩, ⟨1, by omega⟩) ∉ bipartiteBlock 2 s := by
    rw [mem_bipartiteBlock_iff]; dsimp; omega
  have hori : IsOriented (firstOrderTrueGraph s) := by
    rw [isOriented_iff]
    intro u v huv hvu
    simp only [firstOrderTrueGraph, Finset.mem_insert, Prod.mk.injEq, Fin.ext_iff] at huv hvu
    rcases huv with ⟨h1a, h1b⟩ | h1 <;> rcases hvu with ⟨h2a, h2b⟩ | h2
    · omega
    · rw [mem_bipartiteBlock_iff] at h2; dsimp at h2; omega
    · rw [mem_bipartiteBlock_iff] at h1; dsimp at h1; omega
    · exact (isOriented_bipartiteBlock 2 s).not_rev h1 h2
  have hcard : (firstOrderTrueGraph s).card = s ^ 2 + 1 := by
    rw [firstOrderTrueGraph, Finset.card_insert_of_notMem hnotmem, card_bipartiteBlock]
  have hdeg (v : Fin (2 * s + 2)) :
      totalDegree (firstOrderTrueGraph s) v = if 2 ≤ v.val then s else 1 := by
    have hdisj : Disjoint ({(⟨0, by omega⟩, ⟨1, by omega⟩)} : Finset _) (bipartiteBlock 2 s) :=
      Finset.disjoint_singleton_left.mpr hnotmem
    have hunion : firstOrderTrueGraph s =
        {(⟨0, by omega⟩, ⟨1, by omega⟩)} ∪ bipartiteBlock 2 s := by
      ext x; simp [firstOrderTrueGraph]
    have htot : totalDegree (firstOrderTrueGraph s) v =
        (if (⟨0, by omega⟩ : Fin (2 * s + 2)) = v then 1 else 0) +
        (if (⟨1, by omega⟩ : Fin (2 * s + 2)) = v then 1 else 0) +
        totalDegree (bipartiteBlock 2 s) v := by
      rw [hunion, totalDegree_union_of_disjoint hdisj, totalDegree_eq_add,
        outDegree_eq_card_filter, inDegree_eq_card_filter]
      simp only [Finset.filter_singleton]
      split_ifs <;> simp
    rw [htot, totalDegree_bipartiteBlock]
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  refine ⟨hori, hcard, Finset.mem_insert_self _ _, (hasMaxDegreeLe_iff _ _).mpr fun v ↦ ?_,
    ⟨⟨2, by omega⟩, ?_⟩⟩
  · rw [hdeg v]; split_ifs <;> omega
  · rw [hdeg ⟨2, by omega⟩]; simp

/-- `firstOrderFalseGraph s` is oriented, has `s²` edges, excludes `(0, 1)` and `(1, 0)`, and has
maximum total degree `s` for `s ≥ 1`. -/
theorem firstOrderFalseGraph_props {s : ℕ} (hs : 1 ≤ s) :
    IsOriented (firstOrderFalseGraph s) ∧
      (firstOrderFalseGraph s).card = s ^ 2 ∧
      ((⟨0, by omega⟩, ⟨1, by omega⟩) ∉ firstOrderFalseGraph s) ∧
      ((⟨1, by omega⟩, ⟨0, by omega⟩) ∉ firstOrderFalseGraph s) ∧
      HasMaxDegreeLe (firstOrderFalseGraph s) s ∧
      (∃ v, totalDegree (firstOrderFalseGraph s) v = s) := by
  refine ⟨isOriented_bipartiteBlock 2 s, card_bipartiteBlock 2 s, ?_, ?_,
    (hasMaxDegreeLe_iff _ _).mpr fun v ↦ ?_, ⟨⟨2, by omega⟩, ?_⟩⟩
  · rw [firstOrderFalseGraph, mem_bipartiteBlock_iff]; dsimp; omega
  · rw [firstOrderFalseGraph, mem_bipartiteBlock_iff]; dsimp; omega
  · rw [firstOrderFalseGraph, totalDegree_bipartiteBlock]; split_ifs <;> omega
  · rw [firstOrderFalseGraph, totalDegree_bipartiteBlock]; simp

private lemma secondOrderGraph_props_aux {offset s : ℕ} (hoff : 3 ≤ offset) (hs : 2 ≤ s) :
    let E : Finset (Fin (2 * s + offset) × Fin (2 * s + offset)) :=
      insert (⟨0, by omega⟩, ⟨1, by omega⟩)
        (insert (⟨1, by omega⟩, ⟨2, by omega⟩) (bipartiteBlock offset s))
    IsOriented E ∧
      E.card = s ^ 2 + 2 ∧
      ((⟨0, by omega⟩, ⟨1, by omega⟩) ∈ E) ∧
      ((⟨1, by omega⟩, ⟨2, by omega⟩) ∈ E) ∧
      (∀ v : Fin (2 * s + offset),
        ((⟨0, by omega⟩, v) ∈ E ∧ (v, ⟨2, by omega⟩) ∈ E) ↔ v = ⟨1, by omega⟩) ∧
      HasMaxDegreeLe E s ∧
      (∃ v, totalDegree E v = s) := by
  intro E
  have hnot1 : (⟨1, by omega⟩, ⟨2, by omega⟩) ∉ bipartiteBlock offset s := by
    rw [mem_bipartiteBlock_iff]; dsimp; omega
  have hnot0 : (⟨0, by omega⟩, ⟨1, by omega⟩) ∉
      insert (⟨1, by omega⟩, ⟨2, by omega⟩) (bipartiteBlock offset s) := by
    simp only [Finset.mem_insert, Prod.mk.injEq, Fin.mk.injEq, mem_bipartiteBlock_iff]
    omega
  have hori : IsOriented E := by
    rw [isOriented_iff]
    intro u v huv hvu
    simp only [E, Finset.mem_insert, Prod.mk.injEq, Fin.ext_iff] at huv hvu
    rcases huv with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | h1 <;>
      rcases hvu with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | h2
    · omega
    · omega
    · rw [mem_bipartiteBlock_iff] at h2; dsimp at h2; omega
    · omega
    · omega
    · rw [mem_bipartiteBlock_iff] at h2; dsimp at h2; omega
    · rw [mem_bipartiteBlock_iff] at h1; dsimp at h1; omega
    · rw [mem_bipartiteBlock_iff] at h1; dsimp at h1; omega
    · exact (isOriented_bipartiteBlock offset s).not_rev h1 h2
  have hcard : E.card = s ^ 2 + 2 := by
    rw [show E = insert (⟨0, by omega⟩, ⟨1, by omega⟩)
      (insert (⟨1, by omega⟩, ⟨2, by omega⟩) (bipartiteBlock offset s)) from rfl]
    rw [Finset.card_insert_of_notMem hnot0, Finset.card_insert_of_notMem hnot1,
      card_bipartiteBlock]
  have hpath (v : Fin (2 * s + offset)) :
      ((⟨0, by omega⟩, v) ∈ E ∧ (v, ⟨2, by omega⟩) ∈ E) ↔ v = ⟨1, by omega⟩ := by
    constructor
    · rintro ⟨h1, _⟩
      simp only [E, Finset.mem_insert, Prod.mk.injEq, Fin.ext_iff, mem_bipartiteBlock_iff] at h1
      rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨⟨h, _⟩, _⟩
      · exact Fin.ext h
      · omega
      · omega
    · rintro rfl
      exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have hdeg (v : Fin (2 * s + offset)) :
      totalDegree E v =
        if offset ≤ v.val then s else if v.val = 1 then 2 else if v.val ≤ 2 then 1 else 0 := by
    let P2 : Finset (Fin (2 * s + offset) × Fin (2 * s + offset)) :=
      {(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩)}
    have hdisj : Disjoint P2 (bipartiteBlock offset s) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [P2, Finset.mem_insert, Finset.mem_singleton] at he1
      rw [mem_bipartiteBlock_iff] at he2
      rcases he1 with rfl | rfl <;> dsimp at he2 <;> omega
    have hunion : E = P2 ∪ bipartiteBlock offset s := by
      ext e; simp [E, P2]
    have htot : totalDegree E v = totalDegree P2 v + totalDegree (bipartiteBlock offset s) v := by
      rw [hunion, totalDegree_union_of_disjoint hdisj]
    have hP2 : totalDegree P2 v =
        if v.val = 1 then 2 else if v.val ≤ 2 then 1 else 0 := by
      let e01 : Fin (2 * s + offset) × Fin (2 * s + offset) := (⟨0, by omega⟩, ⟨1, by omega⟩)
      let e12 : Fin (2 * s + offset) × Fin (2 * s + offset) := (⟨1, by omega⟩, ⟨2, by omega⟩)
      have hdisjP : Disjoint ({e01} : Finset _) {e12} := by
        rw [Finset.disjoint_singleton]
        intro h
        have h1 := congrArg (fun x : Fin (2 * s + offset) × Fin (2 * s + offset) ↦ x.1.val) h
        dsimp [e01, e12] at h1
        omega
      have hP2u : P2 = {e01} ∪ {e12} := by
        ext e; simp [P2, e01, e12]
      rw [hP2u, totalDegree_union_of_disjoint hdisjP]
      simp only [totalDegree_eq_add, outDegree_eq_card_filter, inDegree_eq_card_filter,
        Finset.filter_singleton, Fin.ext_iff, e01, e12]
      split_ifs <;> simp <;> omega
    rw [htot, hP2, totalDegree_bipartiteBlock]
    split_ifs <;> omega
  refine ⟨hori, hcard, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hpath,
    (hasMaxDegreeLe_iff _ _).mpr fun v ↦ ?_, ⟨⟨offset, by omega⟩, ?_⟩⟩
  · rw [hdeg v]; split_ifs <;> omega
  · rw [hdeg ⟨offset, by omega⟩]; simp

end CounterexampleGraphs

section Refutations

/-- **Refutation of Theorem A.1 (1) (`Thm:FirstOrderScaling`, `eq:EQTrueQuery`,
`main.tex:274-280`)**: for every projection dimension `d ≥ 1`, there exist a finite vertex set
`V = Fin (2s + 2)`, a simple, loopless, oriented, bipartite directed graph `E` with `k + 1` edges
and exact maximum node degree `l / 2` (`HasMaxDegreeLe E s` with `l = 2s` attained), a true edge
`(u, v) ∈ E`, and `ε > 0` such that the true first-order query `T = p_uᵀ π_V(A_E) p_v` violates
`eq:EQTrueQuery`:
`P(|T - 1| > ε) > 2 exp (-ε² / (2 (l / d + (k - l) / d² + ε / 3)))`. -/
theorem refute_firstOrderScaling_trueQuery (d : ℕ) [NeZero d] :
    ∃ (s k l : ℕ) (E : Finset (Fin (2 * s + 2) × Fin (2 * s + 2)))
      (u v : Fin (2 * s + 2)) (ε : ℝ),
      IsOriented E ∧ E.card = k + 1 ∧ 2 * s = l ∧ HasMaxDegreeLe E s ∧
      (∃ w, totalDegree E w = s) ∧ (u, v) ∈ E ∧ 0 < ε ∧
      2 * Real.exp (-ε ^ 2 / (2 * ((l : ℝ) / (d : ℝ) + ((k : ℝ) - (l : ℝ)) / (d : ℝ) ^ 2 +
        ε / 3))) <
      (sphereSampleMeasure (Fin (2 * s + 2)) d).real
        {P | ε < |edgeQuery P (randomProjection P (adjacencyMatrix E)) u v - 1|} := by
  have hq : 0 < (TauCeti.Probability.uniformSphereMeasure
      (EuclideanSpace ℝ (Fin d))).real (sphereCap d) := sphere_cap_measure_pos d
  obtain ⟨s, hs4, hdom⟩ := exists_nat_ge_four_two_exp_neg_sq_lt_pow hq
    (a := 1 / 64) (by norm_num) 2
  refine ⟨s, s ^ 2, 2 * s, firstOrderTrueGraph s, ⟨0, by omega⟩, ⟨1, by omega⟩,
    (s : ℝ) ^ 2 / 4, ?_⟩
  obtain ⟨hori, hcard, hmem, hmax, hatt⟩ := firstOrderTrueGraph_props (by omega : 1 ≤ s)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hε_pos : (0 : ℝ) < (s : ℝ) ^ 2 / 4 := by positivity
  refine ⟨hori, hcard, rfl, hmax, hatt, hmem, hε_pos, ?_⟩
  -- Step 1: Lower-bound the tail probability via the product open cap.
  have hsub : (Set.univ.pi fun _ : Fin (2 * s + 2) ↦ sphereCap d) ⊆
      {P | (s : ℝ) ^ 2 / 4 <
        |edgeQuery P (randomProjection P (adjacencyMatrix (firstOrderTrueGraph s)))
          ⟨0, by omega⟩ ⟨1, by omega⟩ - 1|} := by
    intro P hP
    rw [Set.mem_ofPred_eq]
    have hnotmem : (⟨0, by omega⟩, ⟨1, by omega⟩) ∉ bipartiteBlock 2 s := by
      rw [mem_bipartiteBlock_iff]; dsimp; omega
    have hval :
        edgeQuery P (randomProjection P (adjacencyMatrix (firstOrderTrueGraph s)))
            ⟨0, by omega⟩ ⟨1, by omega⟩ - 1 =
          ∑ e ∈ bipartiteBlock 2 s,
            ⟪(P ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin d)),
                (P e.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
              ⟪(P ⟨1, by omega⟩ : EuclideanSpace ℝ (Fin d)),
                (P e.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
      rw [edgeQuery_randomProjection_eq_sum, firstOrderTrueGraph, Finset.sum_insert hnotmem]
      simp
    have hgt : (s : ℝ) ^ 2 / 4 <
        edgeQuery P (randomProjection P (adjacencyMatrix (firstOrderTrueGraph s)))
          ⟨0, by omega⟩ ⟨1, by omega⟩ - 1 := by
      rw [hval]
      have hne : (bipartiteBlock 2 s).Nonempty := by
        rw [← Finset.card_pos, card_bipartiteBlock]; positivity
      have hterm : ∀ e ∈ bipartiteBlock 2 s,
          (1 / 4 : ℝ) <
            ⟪(P ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin d)),
                (P e.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
              ⟪(P ⟨1, by omega⟩ : EuclideanSpace ℝ (Fin d)),
                (P e.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ := fun e _ ↦ by
        have h1 := inner_gt_half_of_mem_sphereCap (hP ⟨0, by omega⟩ (mem_univ _))
          (hP e.1 (mem_univ _))
        have h2 := inner_gt_half_of_mem_sphereCap (hP ⟨1, by omega⟩ (mem_univ _))
          (hP e.2 (mem_univ _))
        nlinarith
      calc
        (s : ℝ) ^ 2 / 4 = ∑ _e ∈ bipartiteBlock 2 s, (1 / 4 : ℝ) := by
          rw [Finset.sum_const, card_bipartiteBlock, nsmul_eq_mul]
          push_cast; ring
        _ < _ := Finset.sum_lt_sum_of_nonempty hne hterm
    exact lt_of_lt_of_le hgt (le_abs_self _)
  have hprob : ((TauCeti.Probability.uniformSphereMeasure
      (EuclideanSpace ℝ (Fin d))).real (sphereCap d)) ^ (2 * s + 2) ≤
      (sphereSampleMeasure (Fin (2 * s + 2)) d).real
        {P | (s : ℝ) ^ 2 / 4 <
          |edgeQuery P (randomProjection P (adjacencyMatrix (firstOrderTrueGraph s)))
            ⟨0, by omega⟩ ⟨1, by omega⟩ - 1|} := by
    have h := measureReal_mono (μ := sphereSampleMeasure (Fin (2 * s + 2)) d) hsub
    rwa [sphereSampleMeasure_pi_sphereCap, Fintype.card_fin] at h
  -- Step 2: Upper-bound the paper's Bernstein RHS by `2 * exp (-s² / 64)`.
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hs4r : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4
  have hdenom_pos : 0 < 2 * (((2 * s : ℕ) : ℝ) / (d : ℝ) +
      (((s ^ 2 : ℕ) : ℝ) - ((2 * s : ℕ) : ℝ)) / (d : ℝ) ^ 2 + (s : ℝ) ^ 2 / 4 / 3) := by
    have h1 : 0 ≤ (((2 * s : ℕ) : ℝ) / (d : ℝ) +
        (((s ^ 2 : ℕ) : ℝ) - ((2 * s : ℕ) : ℝ)) / (d : ℝ) ^ 2) := by
      have : (((2 * s : ℕ) : ℝ) / (d : ℝ) +
          (((s ^ 2 : ℕ) : ℝ) - ((2 * s : ℕ) : ℝ)) / (d : ℝ) ^ 2) =
          (((2 * s : ℕ) : ℝ) * ((d : ℝ) - 1) + ((s ^ 2 : ℕ) : ℝ)) / (d : ℝ) ^ 2 := by
        field_simp; ring
      rw [this]
      exact div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        (Nat.cast_nonneg _)) (sq_nonneg _)
    linarith
  have hdenom_le : 2 * (((2 * s : ℕ) : ℝ) / (d : ℝ) +
      (((s ^ 2 : ℕ) : ℝ) - ((2 * s : ℕ) : ℝ)) / (d : ℝ) ^ 2 + (s : ℝ) ^ 2 / 4 / 3) ≤
      4 * (s : ℝ) ^ 2 := by
    push_cast
    have h1 : (2 * (s : ℝ)) / (d : ℝ) ≤ 2 * (s : ℝ) := div_le_self (by positivity) hd1
    have h2 : ((s : ℝ) ^ 2 - 2 * (s : ℝ)) / (d : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := by
      have hnum : (s : ℝ) ^ 2 - 2 * (s : ℝ) ≤ (s : ℝ) ^ 2 := by linarith
      have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans
        (div_le_self (sq_nonneg _) hd2)
    nlinarith
  have hexp_le : -((s : ℝ) ^ 2 / 4) ^ 2 /
      (2 * (((2 * s : ℕ) : ℝ) / (d : ℝ) +
        (((s ^ 2 : ℕ) : ℝ) - ((2 * s : ℕ) : ℝ)) / (d : ℝ) ^ 2 + (s : ℝ) ^ 2 / 4 / 3)) ≤
      -(1 / 64 * (s : ℝ) ^ 2) := by
    have hfrac : 1 / 64 * (s : ℝ) ^ 2 ≤ ((s : ℝ) ^ 2 / 4) ^ 2 /
        (2 * (((2 * s : ℕ) : ℝ) / (d : ℝ) +
          (((s ^ 2 : ℕ) : ℝ) - ((2 * s : ℕ) : ℝ)) / (d : ℝ) ^ 2 + (s : ℝ) ^ 2 / 4 / 3)) := by
      rw [le_div_iff₀ hdenom_pos]
      nlinarith
    rw [neg_div]
    exact neg_le_neg hfrac
  have hrhs_le : 2 * Real.exp (-((s : ℝ) ^ 2 / 4) ^ 2 /
      (2 * (((2 * s : ℕ) : ℝ) / (d : ℝ) +
        (((s ^ 2 : ℕ) : ℝ) - ((2 * s : ℕ) : ℝ)) / (d : ℝ) ^ 2 + (s : ℝ) ^ 2 / 4 / 3))) ≤
      2 * Real.exp (-(1 / 64 * (s : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
  exact (hrhs_le.trans_lt hdom).trans_le hprob

/-- **Refutation of Theorem A.1 (2) (`Thm:FirstOrderScaling`, `eq:EQFalseQuery`,
`main.tex:281-285`)**: for every projection dimension `d ≥ 1`, there exist a finite vertex set
`V = Fin (2s + 2)`, a simple, loopless, oriented, bipartite directed graph `E` with `k + 1` edges
and exact maximum node degree `l / 2`, a non-adjacent distinct pair `(u, v)` (`(u, v) ∉ E`,
`(v, u) ∉ E`), and `ε > 0` such that the false first-order query `F = p_uᵀ π_V(A_E) p_v` violates
`eq:EQFalseQuery`:
`P(|F| > ε) > 2 exp (-ε² / (2 (l / d + (k + 1 - l) / d² + ε / 3)))`. -/
theorem refute_firstOrderScaling_falseQuery (d : ℕ) [NeZero d] :
    ∃ (s k l : ℕ) (E : Finset (Fin (2 * s + 2) × Fin (2 * s + 2)))
      (u v : Fin (2 * s + 2)) (ε : ℝ),
      IsOriented E ∧ E.card = k + 1 ∧ 2 * s = l ∧ HasMaxDegreeLe E s ∧
      (∃ w, totalDegree E w = s) ∧ u ≠ v ∧ (u, v) ∉ E ∧ (v, u) ∉ E ∧ 0 < ε ∧
      2 * Real.exp (-ε ^ 2 / (2 * ((l : ℝ) / (d : ℝ) +
        (((k : ℝ) + 1) - (l : ℝ)) / (d : ℝ) ^ 2 + ε / 3))) <
      (sphereSampleMeasure (Fin (2 * s + 2)) d).real
        {P | ε < |edgeQuery P (randomProjection P (adjacencyMatrix E)) u v|} := by
  have hq : 0 < (TauCeti.Probability.uniformSphereMeasure
      (EuclideanSpace ℝ (Fin d))).real (sphereCap d) := sphere_cap_measure_pos d
  obtain ⟨s, hs4, hdom⟩ := exists_nat_ge_four_two_exp_neg_sq_lt_pow hq
    (a := 1 / 64) (by norm_num) 2
  refine ⟨s, s ^ 2 - 1, 2 * s, firstOrderFalseGraph s, ⟨0, by omega⟩, ⟨1, by omega⟩,
    (s : ℝ) ^ 2 / 4, ?_⟩
  obtain ⟨hori, hcard, hnot1, hnot2, hmax, hatt⟩ := firstOrderFalseGraph_props (by omega : 1 ≤ s)
  have hs2_ge : 1 ≤ s ^ 2 := by nlinarith
  have hcard' : (firstOrderFalseGraph s).card = (s ^ 2 - 1) + 1 := by omega
  have hne01 : (⟨0, by omega⟩ : Fin (2 * s + 2)) ≠ ⟨1, by omega⟩ := by
    intro h; simp at h
  have hε_pos : (0 : ℝ) < (s : ℝ) ^ 2 / 4 := by
    have : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    positivity
  refine ⟨hori, hcard', rfl, hmax, hatt, hne01, hnot1, hnot2, hε_pos, ?_⟩
  have hsub : (Set.univ.pi fun _ : Fin (2 * s + 2) ↦ sphereCap d) ⊆
      {P | (s : ℝ) ^ 2 / 4 <
        |edgeQuery P (randomProjection P (adjacencyMatrix (firstOrderFalseGraph s)))
          ⟨0, by omega⟩ ⟨1, by omega⟩|} := by
    intro P hP
    rw [Set.mem_ofPred_eq]
    have hgt : (s : ℝ) ^ 2 / 4 <
        edgeQuery P (randomProjection P (adjacencyMatrix (firstOrderFalseGraph s)))
          ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [edgeQuery_randomProjection_eq_sum, firstOrderFalseGraph]
      have hne : (bipartiteBlock 2 s).Nonempty := by
        rw [← Finset.card_pos, card_bipartiteBlock]; positivity
      have hterm : ∀ e ∈ bipartiteBlock 2 s,
          (1 / 4 : ℝ) <
            ⟪(P ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin d)),
                (P e.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
              ⟪(P ⟨1, by omega⟩ : EuclideanSpace ℝ (Fin d)),
                (P e.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ := fun e _ ↦ by
        have h1 := inner_gt_half_of_mem_sphereCap (hP ⟨0, by omega⟩ (mem_univ _))
          (hP e.1 (mem_univ _))
        have h2 := inner_gt_half_of_mem_sphereCap (hP ⟨1, by omega⟩ (mem_univ _))
          (hP e.2 (mem_univ _))
        nlinarith
      calc
        (s : ℝ) ^ 2 / 4 = ∑ _e ∈ bipartiteBlock 2 s, (1 / 4 : ℝ) := by
          rw [Finset.sum_const, card_bipartiteBlock, nsmul_eq_mul]
          push_cast; ring
        _ < _ := Finset.sum_lt_sum_of_nonempty hne hterm
    exact lt_of_lt_of_le hgt (le_abs_self _)
  have hprob : ((TauCeti.Probability.uniformSphereMeasure
      (EuclideanSpace ℝ (Fin d))).real (sphereCap d)) ^ (2 * s + 2) ≤
      (sphereSampleMeasure (Fin (2 * s + 2)) d).real
        {P | (s : ℝ) ^ 2 / 4 <
          |edgeQuery P (randomProjection P (adjacencyMatrix (firstOrderFalseGraph s)))
            ⟨0, by omega⟩ ⟨1, by omega⟩|} := by
    have h := measureReal_mono (μ := sphereSampleMeasure (Fin (2 * s + 2)) d) hsub
    rwa [sphereSampleMeasure_pi_sphereCap, Fintype.card_fin] at h
  have hk_cast : ((s ^ 2 - 1 : ℕ) : ℝ) + 1 = (s : ℝ) ^ 2 := by
    have hnat : (s ^ 2 - 1) + 1 = s ^ 2 := by omega
    exact_mod_cast hnat
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hs4r : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4
  rw [hk_cast]
  have hdenom_pos : 0 < 2 * (((2 * s : ℕ) : ℝ) / (d : ℝ) +
      ((s : ℝ) ^ 2 - ((2 * s : ℕ) : ℝ)) / (d : ℝ) ^ 2 + (s : ℝ) ^ 2 / 4 / 3) := by
    have h1 : 0 ≤ ((2 * s : ℕ) : ℝ) / (d : ℝ) +
        ((s : ℝ) ^ 2 - ((2 * s : ℕ) : ℝ)) / (d : ℝ) ^ 2 := by
      have : ((2 * s : ℕ) : ℝ) / (d : ℝ) + ((s : ℝ) ^ 2 - ((2 * s : ℕ) : ℝ)) / (d : ℝ) ^ 2 =
          (((2 * s : ℕ) : ℝ) * ((d : ℝ) - 1) + (s : ℝ) ^ 2) / (d : ℝ) ^ 2 := by
        field_simp; ring
      rw [this]
      exact div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (sq_nonneg _))
        (sq_nonneg _)
    linarith
  have hdenom_le : 2 * (((2 * s : ℕ) : ℝ) / (d : ℝ) +
      ((s : ℝ) ^ 2 - ((2 * s : ℕ) : ℝ)) / (d : ℝ) ^ 2 + (s : ℝ) ^ 2 / 4 / 3) ≤
      4 * (s : ℝ) ^ 2 := by
    push_cast
    have h1 : (2 * (s : ℝ)) / (d : ℝ) ≤ 2 * (s : ℝ) := div_le_self (by positivity) hd1
    have h2 : ((s : ℝ) ^ 2 - 2 * (s : ℝ)) / (d : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := by
      have hnum : (s : ℝ) ^ 2 - 2 * (s : ℝ) ≤ (s : ℝ) ^ 2 := by linarith
      have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans
        (div_le_self (sq_nonneg _) hd2)
    nlinarith
  have hexp_le : -((s : ℝ) ^ 2 / 4) ^ 2 /
      (2 * (((2 * s : ℕ) : ℝ) / (d : ℝ) +
        ((s : ℝ) ^ 2 - ((2 * s : ℕ) : ℝ)) / (d : ℝ) ^ 2 + (s : ℝ) ^ 2 / 4 / 3)) ≤
      -(1 / 64 * (s : ℝ) ^ 2) := by
    have hfrac : 1 / 64 * (s : ℝ) ^ 2 ≤ ((s : ℝ) ^ 2 / 4) ^ 2 /
        (2 * (((2 * s : ℕ) : ℝ) / (d : ℝ) +
          ((s : ℝ) ^ 2 - ((2 * s : ℕ) : ℝ)) / (d : ℝ) ^ 2 + (s : ℝ) ^ 2 / 4 / 3)) := by
      rw [le_div_iff₀ hdenom_pos]
      nlinarith
    rw [neg_div]
    exact neg_le_neg hfrac
  have hrhs_le : 2 * Real.exp (-((s : ℝ) ^ 2 / 4) ^ 2 /
      (2 * (((2 * s : ℕ) : ℝ) / (d : ℝ) +
        ((s : ℝ) ^ 2 - ((2 * s : ℕ) : ℝ)) / (d : ℝ) ^ 2 + (s : ℝ) ^ 2 / 4 / 3))) ≤
      2 * Real.exp (-(1 / 64 * (s : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
  exact (hrhs_le.trans_lt hdom).trans_le hprob

/-- At `k = 2` (the minimal 2-edge composable path with zero nuisance edges) and `d = 1`, the
variance proxy claimed in `eq:ECTrueQuery` (`main.tex:331`) evaluates identically to `-1 < 0`
for every `l`. -/
theorem secondOrderScaling_varianceProxy_neg_at_k_two (l : ℝ) :
    (2 * l + 1) / (1 : ℝ) + (2 * l - 3 * l - 3) / (1 : ℝ) ^ 2 +
      ((2 : ℝ) ^ 2 - 2 * (l + 2) + l + 1) / (1 : ℝ) ^ 3 = -1 := by
  ring

/-- **Refutation of Theorem A.2 (1) (`Thm:SecondOrderScaling`, `eq:ECTrueQuery`,
`main.tex:326-332`)**: for every projection dimension `d ≥ 1`, there exist a finite vertex set
`V = Fin (2s + 3)`, a simple, loopless, oriented directed graph `E` with `k` edges, composable
edges `(u, v), (v, w)` forming the unique length-2 path from `u` to `w`, exact maximum total
degree `l / 2`, and `ε > 0` such that `T = p_uᵀ π_V(A_E)² p_w` violates `eq:ECTrueQuery`. -/
theorem refute_secondOrderScaling_trueQuery (d : ℕ) [NeZero d] :
    ∃ (s k l : ℕ) (E : Finset (Fin (2 * s + 3) × Fin (2 * s + 3)))
      (u v w : Fin (2 * s + 3)) (ε : ℝ),
      IsOriented E ∧ E.card = k ∧ 2 ≤ k ∧ 2 * s = l ∧ HasMaxDegreeLe E s ∧
      (∃ x, totalDegree E x = s) ∧ (u, v) ∈ E ∧ (v, w) ∈ E ∧
      (∀ z, ((u, z) ∈ E ∧ (z, w) ∈ E) ↔ z = v) ∧ 0 < ε ∧
      2 * Real.exp (-ε ^ 2 / (2 * ((2 * (l : ℝ) + 1) / (d : ℝ) +
        ((k : ℝ) * (l : ℝ) - 3 * (l : ℝ) - 3) / (d : ℝ) ^ 2 +
        ((k : ℝ) ^ 2 - (k : ℝ) * ((l : ℝ) + 2) + (l : ℝ) + 1) / (d : ℝ) ^ 3 + ε / 3))) <
      (sphereSampleMeasure (Fin (2 * s + 3)) d).real
        {P | ε < |secondOrderQuery P (adjacencyMatrix E) u w - 1|} := by
  have hq : 0 < (TauCeti.Probability.uniformSphereMeasure
      (EuclideanSpace ℝ (Fin d))).real (sphereCap d) := sphere_cap_measure_pos d
  obtain ⟨s, hs4, hdom⟩ := exists_nat_ge_four_two_exp_neg_sq_lt_pow hq
    (a := 1 / 1024) (by norm_num) 3
  refine ⟨s, s ^ 2 + 2, 2 * s, secondOrderTrueGraph s,
    ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, (s : ℝ) ^ 4 / 8, ?_⟩
  obtain ⟨hori, hcard, h01, h12, hpath, hmax, hatt⟩ :=
    secondOrderGraph_props_aux (offset := 3) (by omega) (by omega : 2 ≤ s)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hε_pos : (0 : ℝ) < (s : ℝ) ^ 4 / 8 := by positivity
  refine ⟨hori, hcard, by omega, rfl, hmax, hatt, h01, h12, hpath, hε_pos, ?_⟩
  have hsub : (Set.univ.pi fun _ : Fin (2 * s + 3) ↦ sphereCap d) ⊆
      {P | (s : ℝ) ^ 4 / 8 <
        |secondOrderQuery P (adjacencyMatrix (secondOrderTrueGraph s))
          ⟨0, by omega⟩ ⟨2, by omega⟩ - 1|} := by
    intro P hP
    rw [Set.mem_ofPred_eq]
    have hall_pos : ∀ a b : Fin (2 * s + 3),
        (1 / 2 : ℝ) <
          ⟪(P a : EuclideanSpace ℝ (Fin d)), (P b : EuclideanSpace ℝ (Fin d))⟫_ℝ := fun a b ↦
      inner_gt_half_of_mem_sphereCap (hP a (mem_univ _)) (hP b (mem_univ _))
    have hterm_nn : ∀ e₁ e₂ : Fin (2 * s + 3) × Fin (2 * s + 3),
        0 ≤ ⟪(P ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin d)),
              (P e₁.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(P e₁.2 : EuclideanSpace ℝ (Fin d)), (P e₂.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(P e₂.2 : EuclideanSpace ℝ (Fin d)),
              (P ⟨2, by omega⟩ : EuclideanSpace ℝ (Fin d))⟫_ℝ := fun e₁ e₂ ↦ by
      have h1 := hall_pos ⟨0, by omega⟩ e₁.1
      have h2 := hall_pos e₁.2 e₂.1
      have h3 := hall_pos e₂.2 ⟨2, by omega⟩
      positivity
    have hpair_mem : ((⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩)) ∈
        (secondOrderTrueGraph s) ×ˢ (secondOrderTrueGraph s) :=
      Finset.mem_product.mpr ⟨h01, h12⟩
    have hblock_sub : (bipartiteBlock 3 s) ×ˢ (bipartiteBlock 3 s) ⊆
        ((secondOrderTrueGraph s) ×ˢ (secondOrderTrueGraph s)).erase
          ((⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩)) := by
      intro q hqmem
      rw [Finset.mem_product] at hqmem
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_product.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hqmem.1),
         Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hqmem.2)⟩⟩
      intro heq
      have h1 := (mem_bipartiteBlock_iff.mp hqmem.1).1.1
      have h0 : q.1.1.val = 0 := congrArg (fun x ↦ x.1.1.val) heq
      omega
    have hgt : (s : ℝ) ^ 4 / 8 <
        secondOrderQuery P (adjacencyMatrix (secondOrderTrueGraph s))
          ⟨0, by omega⟩ ⟨2, by omega⟩ - 1 := by
      rw [secondOrderQuery_randomProjection_eq_sum, ← Finset.sum_product',
        ← Finset.add_sum_erase _ _ hpair_mem]
      have hdiag1 :
          ⟪(P ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin d)),
              (P ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(P ⟨1, by omega⟩ : EuclideanSpace ℝ (Fin d)),
              (P ⟨1, by omega⟩ : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(P ⟨2, by omega⟩ : EuclideanSpace ℝ (Fin d)),
              (P ⟨2, by omega⟩ : EuclideanSpace ℝ (Fin d))⟫_ℝ = 1 := by
        simp
      rw [hdiag1, add_sub_cancel_left]
      have hle_sum :
          ∑ q ∈ (bipartiteBlock 3 s) ×ˢ (bipartiteBlock 3 s),
            ⟪(P ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin d)),
                (P q.1.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
              ⟪(P q.1.2 : EuclideanSpace ℝ (Fin d)),
                (P q.2.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
              ⟪(P q.2.2 : EuclideanSpace ℝ (Fin d)),
                (P ⟨2, by omega⟩ : EuclideanSpace ℝ (Fin d))⟫_ℝ ≤
          ∑ q ∈ ((secondOrderTrueGraph s) ×ˢ (secondOrderTrueGraph s)).erase
              ((⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨2, by omega⟩)),
            ⟪(P ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin d)),
                (P q.1.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
              ⟪(P q.1.2 : EuclideanSpace ℝ (Fin d)),
                (P q.2.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
              ⟪(P q.2.2 : EuclideanSpace ℝ (Fin d)),
                (P ⟨2, by omega⟩ : EuclideanSpace ℝ (Fin d))⟫_ℝ :=
        Finset.sum_le_sum_of_subset_of_nonneg hblock_sub fun q _ _ ↦ hterm_nn q.1 q.2
      have hne : ((bipartiteBlock 3 s) ×ˢ (bipartiteBlock 3 s)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_product, card_bipartiteBlock]; positivity
      have hlt_block : (s : ℝ) ^ 4 / 8 <
          ∑ q ∈ (bipartiteBlock 3 s) ×ˢ (bipartiteBlock 3 s),
            ⟪(P ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin d)),
                (P q.1.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
              ⟪(P q.1.2 : EuclideanSpace ℝ (Fin d)),
                (P q.2.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
              ⟪(P q.2.2 : EuclideanSpace ℝ (Fin d)),
                (P ⟨2, by omega⟩ : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
        calc
          (s : ℝ) ^ 4 / 8 = ∑ _q ∈ (bipartiteBlock 3 s) ×ˢ (bipartiteBlock 3 s), (1 / 8 : ℝ) := by
            rw [Finset.sum_const, Finset.card_product, card_bipartiteBlock, nsmul_eq_mul]
            push_cast; ring
          _ < _ := Finset.sum_lt_sum_of_nonempty hne fun q _ ↦ by
            have h1 := hall_pos ⟨0, by omega⟩ q.1.1
            have h2 := hall_pos q.1.2 q.2.1
            have h3 := hall_pos q.2.2 ⟨2, by omega⟩
            have h12 : (1 / 4 : ℝ) <
                ⟪(P ⟨0, by omega⟩ : EuclideanSpace ℝ (Fin d)),
                  (P q.1.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
                ⟪(P q.1.2 : EuclideanSpace ℝ (Fin d)),
                  (P q.2.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ := by nlinarith
            nlinarith
      exact hlt_block.trans_le hle_sum
    exact lt_of_lt_of_le hgt (le_abs_self _)
  have hprob : ((TauCeti.Probability.uniformSphereMeasure
      (EuclideanSpace ℝ (Fin d))).real (sphereCap d)) ^ (2 * s + 3) ≤
      (sphereSampleMeasure (Fin (2 * s + 3)) d).real
        {P | (s : ℝ) ^ 4 / 8 <
          |secondOrderQuery P (adjacencyMatrix (secondOrderTrueGraph s))
            ⟨0, by omega⟩ ⟨2, by omega⟩ - 1|} := by
    have h := measureReal_mono (μ := sphereSampleMeasure (Fin (2 * s + 3)) d) hsub
    rwa [sphereSampleMeasure_pi_sphereCap, Fintype.card_fin] at h
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hs4r : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4
  set D := 2 * ((2 * ((2 * s : ℕ) : ℝ) + 1) / (d : ℝ) +
      (((s ^ 2 + 2 : ℕ) : ℝ) * ((2 * s : ℕ) : ℝ) - 3 * ((2 * s : ℕ) : ℝ) - 3) / (d : ℝ) ^ 2 +
      (((s ^ 2 + 2 : ℕ) : ℝ) ^ 2 - ((s ^ 2 + 2 : ℕ) : ℝ) * (((2 * s : ℕ) : ℝ) + 2) +
        ((2 * s : ℕ) : ℝ) + 1) / (d : ℝ) ^ 3 + (s : ℝ) ^ 4 / 8 / 3)
  have hD_pos : 0 < D := by
    have ht1 : 0 ≤ (2 * ((2 * s : ℕ) : ℝ) + 1) / (d : ℝ) := by positivity
    have ht2 : 0 ≤ (((s ^ 2 + 2 : ℕ) : ℝ) * ((2 * s : ℕ) : ℝ) -
        3 * ((2 * s : ℕ) : ℝ) - 3) / (d : ℝ) ^ 2 := by
      refine div_nonneg ?_ (sq_nonneg _)
      push_cast
      nlinarith
    have ht3 : 0 ≤ (((s ^ 2 + 2 : ℕ) : ℝ) ^ 2 -
        ((s ^ 2 + 2 : ℕ) : ℝ) * (((2 * s : ℕ) : ℝ) + 2) + ((2 * s : ℕ) : ℝ) + 1) /
        (d : ℝ) ^ 3 := by
      refine div_nonneg ?_ (by positivity)
      push_cast
      have : ((s : ℝ) ^ 2 + 2) ^ 2 - ((s : ℝ) ^ 2 + 2) * (2 * (s : ℝ) + 2) + 2 * (s : ℝ) + 1 =
          (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 - 2 * (s : ℝ) + 2) - 2 * (s : ℝ) + 1 := by ring
      rw [this]
      have hsq : 10 ≤ (s : ℝ) ^ 2 - 2 * (s : ℝ) + 2 := by nlinarith
      nlinarith
    dsimp [D]
    linarith
  have hD_le : D ≤ 16 * (s : ℝ) ^ 4 := by
    dsimp [D]
    push_cast
    have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := by nlinarith
    have ht1 : (2 * (2 * (s : ℝ)) + 1) / (d : ℝ) ≤ 4 * (s : ℝ) + 1 :=
      (div_le_self (by positivity) hd1).trans (by linarith)
    have ht2 : (((s : ℝ) ^ 2 + 2) * (2 * (s : ℝ)) - 3 * (2 * (s : ℝ)) - 3) / (d : ℝ) ^ 2 ≤
        2 * (s : ℝ) ^ 3 := by
      have hnum : ((s : ℝ) ^ 2 + 2) * (2 * (s : ℝ)) - 3 * (2 * (s : ℝ)) - 3 ≤ 2 * (s : ℝ) ^ 3 := by
        nlinarith
      exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans
        (div_le_self (by positivity) hd2)
    have ht3 : (((s : ℝ) ^ 2 + 2) ^ 2 - ((s : ℝ) ^ 2 + 2) * (2 * (s : ℝ) + 2) +
        2 * (s : ℝ) + 1) / (d : ℝ) ^ 3 ≤ 2 * (s : ℝ) ^ 4 := by
      have hnum : ((s : ℝ) ^ 2 + 2) ^ 2 - ((s : ℝ) ^ 2 + 2) * (2 * (s : ℝ) + 2) +
          2 * (s : ℝ) + 1 ≤ 2 * (s : ℝ) ^ 4 := by
        nlinarith
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_self (by positivity) hd3)
    have hs3 : (s : ℝ) ^ 3 ≤ (s : ℝ) ^ 4 := by nlinarith
    have hs1 : (s : ℝ) ≤ (s : ℝ) ^ 4 := by nlinarith
    have h1s4 : (1 : ℝ) ≤ (s : ℝ) ^ 4 := by nlinarith
    nlinarith
  have hexp_le : -((s : ℝ) ^ 4 / 8) ^ 2 / D ≤ -(1 / 1024 * (s : ℝ) ^ 2) := by
    have hfrac : 1 / 1024 * (s : ℝ) ^ 2 ≤ ((s : ℝ) ^ 4 / 8) ^ 2 / D := by
      rw [le_div_iff₀ hD_pos]
      have hmul : 1 / 1024 * (s : ℝ) ^ 2 * D ≤ 1 / 1024 * (s : ℝ) ^ 2 * (16 * (s : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hD_le (by positivity)
      have hpow : 1 / 64 * (s : ℝ) ^ 6 ≤ ((s : ℝ) ^ 4 / 8) ^ 2 := by
        have h6 : (s : ℝ) ^ 6 ≤ (s : ℝ) ^ 8 := by
          have : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
          calc
            (s : ℝ) ^ 6 = (s : ℝ) ^ 6 * 1 := by ring
            _ ≤ (s : ℝ) ^ 6 * (s : ℝ) ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
            _ = (s : ℝ) ^ 8 := by ring
        linarith [show ((s : ℝ) ^ 4 / 8) ^ 2 = (1 / 64 : ℝ) * (s : ℝ) ^ 8 by ring]
      linarith
    rw [neg_div]
    exact neg_le_neg hfrac
  have hrhs_le : 2 * Real.exp (-((s : ℝ) ^ 4 / 8) ^ 2 / D) ≤
      2 * Real.exp (-(1 / 1024 * (s : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
  exact (hrhs_le.trans_lt hdom).trans_le hprob

/-- **Refutation of Theorem A.2 (2) (`Thm:SecondOrderScaling`, `eq:ECFalseQuery`,
`main.tex:333-337`)**: for every projection dimension `d ≥ 1`, there exist a finite vertex set
`V = Fin (2s + 5)`, a simple, loopless, oriented directed graph `E` with `k` edges, composable
edges `(u, v), (v, w)`, exact maximum total degree `l / 2`, a spurious pair `(x, y)` with no
length-2 path in `E`, and `ε > 0` such that `F = p_xᵀ π_V(A_E)² p_y` violates `eq:ECFalseQuery`. -/
theorem refute_secondOrderScaling_falseQuery (d : ℕ) [NeZero d] :
    ∃ (s k l : ℕ) (E : Finset (Fin (2 * s + 5) × Fin (2 * s + 5)))
      (u v w x y : Fin (2 * s + 5)) (ε : ℝ),
      IsOriented E ∧ E.card = k ∧ 2 ≤ k ∧ 2 * s = l ∧ HasMaxDegreeLe E s ∧
      (∃ z, totalDegree E z = s) ∧ (u, v) ∈ E ∧ (v, w) ∈ E ∧
      x ≠ y ∧ (∀ z, ¬((x, z) ∈ E ∧ (z, y) ∈ E)) ∧ 0 < ε ∧
      2 * Real.exp (-ε ^ 2 / (2 * (((k : ℝ) * (l : ℝ)) / (d : ℝ) ^ 2 +
        ((k : ℝ) ^ 2 - (k : ℝ) * (l : ℝ)) / (d : ℝ) ^ 3 + ε / 3))) <
      (sphereSampleMeasure (Fin (2 * s + 5)) d).real
        {P | ε < |secondOrderQuery P (adjacencyMatrix E) x y|} := by
  have hq : 0 < (TauCeti.Probability.uniformSphereMeasure
      (EuclideanSpace ℝ (Fin d))).real (sphereCap d) := sphere_cap_measure_pos d
  obtain ⟨s, hs4, hdom⟩ := exists_nat_ge_four_two_exp_neg_sq_lt_pow hq
    (a := 1 / 1024) (by norm_num) 5
  refine ⟨s, s ^ 2 + 2, 2 * s, secondOrderFalseGraph s,
    ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩,
    (s : ℝ) ^ 4 / 8, ?_⟩
  obtain ⟨hori, hcard, h01, h12, _, hmax, hatt⟩ :=
    secondOrderGraph_props_aux (offset := 5) (by omega) (by omega : 2 ≤ s)
  have hne34 : (⟨3, by omega⟩ : Fin (2 * s + 5)) ≠ ⟨4, by omega⟩ := by
    intro h; simp at h
  have hno2path : ∀ z : Fin (2 * s + 5),
      ¬((⟨3, by omega⟩, z) ∈ secondOrderFalseGraph s ∧
        (z, ⟨4, by omega⟩) ∈ secondOrderFalseGraph s) := by
    intro z hz
    have h1 := hz.1
    simp only [secondOrderFalseGraph, Finset.mem_insert, Prod.mk.injEq, Fin.mk.injEq,
      mem_bipartiteBlock_iff] at h1
    omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hε_pos : (0 : ℝ) < (s : ℝ) ^ 4 / 8 := by positivity
  refine ⟨hori, hcard, by omega, rfl, hmax, hatt, h01, h12, hne34, hno2path, hε_pos, ?_⟩
  have hsub : (Set.univ.pi fun _ : Fin (2 * s + 5) ↦ sphereCap d) ⊆
      {P | (s : ℝ) ^ 4 / 8 <
        |secondOrderQuery P (adjacencyMatrix (secondOrderFalseGraph s))
          ⟨3, by omega⟩ ⟨4, by omega⟩|} := by
    intro P hP
    rw [Set.mem_ofPred_eq]
    have hall_pos : ∀ a b : Fin (2 * s + 5),
        (1 / 2 : ℝ) <
          ⟪(P a : EuclideanSpace ℝ (Fin d)), (P b : EuclideanSpace ℝ (Fin d))⟫_ℝ := fun a b ↦
      inner_gt_half_of_mem_sphereCap (hP a (mem_univ _)) (hP b (mem_univ _))
    have hblock_sub : (bipartiteBlock 5 s) ×ˢ (bipartiteBlock 5 s) ⊆
        (secondOrderFalseGraph s) ×ˢ (secondOrderFalseGraph s) := by
      intro q hqmem
      rw [Finset.mem_product] at hqmem ⊢
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hqmem.1),
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hqmem.2)⟩
    have hgt : (s : ℝ) ^ 4 / 8 <
        secondOrderQuery P (adjacencyMatrix (secondOrderFalseGraph s))
          ⟨3, by omega⟩ ⟨4, by omega⟩ := by
      rw [secondOrderQuery_randomProjection_eq_sum, ← Finset.sum_product']
      have hle_sum :
          ∑ q ∈ (bipartiteBlock 5 s) ×ˢ (bipartiteBlock 5 s),
            ⟪(P ⟨3, by omega⟩ : EuclideanSpace ℝ (Fin d)),
                (P q.1.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
              ⟪(P q.1.2 : EuclideanSpace ℝ (Fin d)),
                (P q.2.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
              ⟪(P q.2.2 : EuclideanSpace ℝ (Fin d)),
                (P ⟨4, by omega⟩ : EuclideanSpace ℝ (Fin d))⟫_ℝ ≤
          ∑ q ∈ (secondOrderFalseGraph s) ×ˢ (secondOrderFalseGraph s),
            ⟪(P ⟨3, by omega⟩ : EuclideanSpace ℝ (Fin d)),
                (P q.1.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
              ⟪(P q.1.2 : EuclideanSpace ℝ (Fin d)),
                (P q.2.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
              ⟪(P q.2.2 : EuclideanSpace ℝ (Fin d)),
                (P ⟨4, by omega⟩ : EuclideanSpace ℝ (Fin d))⟫_ℝ :=
        Finset.sum_le_sum_of_subset_of_nonneg hblock_sub fun q _ _ ↦ by
          have h1 := hall_pos ⟨3, by omega⟩ q.1.1
          have h2 := hall_pos q.1.2 q.2.1
          have h3 := hall_pos q.2.2 ⟨4, by omega⟩
          positivity
      have hne : ((bipartiteBlock 5 s) ×ˢ (bipartiteBlock 5 s)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_product, card_bipartiteBlock]; positivity
      have hlt_block : (s : ℝ) ^ 4 / 8 <
          ∑ q ∈ (bipartiteBlock 5 s) ×ˢ (bipartiteBlock 5 s),
            ⟪(P ⟨3, by omega⟩ : EuclideanSpace ℝ (Fin d)),
                (P q.1.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
              ⟪(P q.1.2 : EuclideanSpace ℝ (Fin d)),
                (P q.2.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
              ⟪(P q.2.2 : EuclideanSpace ℝ (Fin d)),
                (P ⟨4, by omega⟩ : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
        calc
          (s : ℝ) ^ 4 / 8 = ∑ _q ∈ (bipartiteBlock 5 s) ×ˢ (bipartiteBlock 5 s), (1 / 8 : ℝ) := by
            rw [Finset.sum_const, Finset.card_product, card_bipartiteBlock, nsmul_eq_mul]
            push_cast; ring
          _ < _ := Finset.sum_lt_sum_of_nonempty hne fun q _ ↦ by
            have h1 := hall_pos ⟨3, by omega⟩ q.1.1
            have h2 := hall_pos q.1.2 q.2.1
            have h3 := hall_pos q.2.2 ⟨4, by omega⟩
            have h12 : (1 / 4 : ℝ) <
                ⟪(P ⟨3, by omega⟩ : EuclideanSpace ℝ (Fin d)),
                  (P q.1.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
                ⟪(P q.1.2 : EuclideanSpace ℝ (Fin d)),
                  (P q.2.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ := by nlinarith
            nlinarith
      exact hlt_block.trans_le hle_sum
    exact lt_of_lt_of_le hgt (le_abs_self _)
  have hprob : ((TauCeti.Probability.uniformSphereMeasure
      (EuclideanSpace ℝ (Fin d))).real (sphereCap d)) ^ (2 * s + 5) ≤
      (sphereSampleMeasure (Fin (2 * s + 5)) d).real
        {P | (s : ℝ) ^ 4 / 8 <
          |secondOrderQuery P (adjacencyMatrix (secondOrderFalseGraph s))
            ⟨3, by omega⟩ ⟨4, by omega⟩|} := by
    have h := measureReal_mono (μ := sphereSampleMeasure (Fin (2 * s + 5)) d) hsub
    rwa [sphereSampleMeasure_pi_sphereCap, Fintype.card_fin] at h
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hs4r : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4
  set D := 2 * ((((s ^ 2 + 2 : ℕ) : ℝ) * ((2 * s : ℕ) : ℝ)) / (d : ℝ) ^ 2 +
      (((s ^ 2 + 2 : ℕ) : ℝ) ^ 2 - ((s ^ 2 + 2 : ℕ) : ℝ) * ((2 * s : ℕ) : ℝ)) / (d : ℝ) ^ 3 +
      (s : ℝ) ^ 4 / 8 / 3)
  have hD_pos : 0 < D := by
    have ht1 : 0 ≤ (((s ^ 2 + 2 : ℕ) : ℝ) * ((2 * s : ℕ) : ℝ)) / (d : ℝ) ^ 2 := by positivity
    have ht2 : 0 ≤ (((s ^ 2 + 2 : ℕ) : ℝ) ^ 2 -
        ((s ^ 2 + 2 : ℕ) : ℝ) * ((2 * s : ℕ) : ℝ)) / (d : ℝ) ^ 3 := by
      refine div_nonneg ?_ (by positivity)
      push_cast
      have : ((s : ℝ) ^ 2 + 2) ^ 2 - ((s : ℝ) ^ 2 + 2) * (2 * (s : ℝ)) =
          ((s : ℝ) ^ 2 + 2) * ((s : ℝ) ^ 2 - 2 * (s : ℝ) + 2) := by ring
      rw [this]
      have hsq : 0 ≤ (s : ℝ) ^ 2 - 2 * (s : ℝ) + 2 := by nlinarith
      positivity
    dsimp [D]
    linarith
  have hD_le : D ≤ 16 * (s : ℝ) ^ 4 := by
    dsimp [D]
    push_cast
    have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := by nlinarith
    have ht1 : (((s : ℝ) ^ 2 + 2) * (2 * (s : ℝ))) / (d : ℝ) ^ 2 ≤ 3 * (s : ℝ) ^ 3 := by
      have hnum : ((s : ℝ) ^ 2 + 2) * (2 * (s : ℝ)) ≤ 3 * (s : ℝ) ^ 3 := by nlinarith
      exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans
        (div_le_self (by positivity) hd2)
    have ht2 : (((s : ℝ) ^ 2 + 2) ^ 2 - ((s : ℝ) ^ 2 + 2) * (2 * (s : ℝ))) / (d : ℝ) ^ 3 ≤
        2 * (s : ℝ) ^ 4 := by
      have hnum : ((s : ℝ) ^ 2 + 2) ^ 2 - ((s : ℝ) ^ 2 + 2) * (2 * (s : ℝ)) ≤ 2 * (s : ℝ) ^ 4 := by
        nlinarith
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_self (by positivity) hd3)
    have hs3 : (s : ℝ) ^ 3 ≤ (s : ℝ) ^ 4 := by nlinarith
    nlinarith
  have hexp_le : -((s : ℝ) ^ 4 / 8) ^ 2 / D ≤ -(1 / 1024 * (s : ℝ) ^ 2) := by
    have hfrac : 1 / 1024 * (s : ℝ) ^ 2 ≤ ((s : ℝ) ^ 4 / 8) ^ 2 / D := by
      rw [le_div_iff₀ hD_pos]
      have hmul : 1 / 1024 * (s : ℝ) ^ 2 * D ≤ 1 / 1024 * (s : ℝ) ^ 2 * (16 * (s : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hD_le (by positivity)
      have hpow : 1 / 64 * (s : ℝ) ^ 6 ≤ ((s : ℝ) ^ 4 / 8) ^ 2 := by
        have h6 : (s : ℝ) ^ 6 ≤ (s : ℝ) ^ 8 := by
          have : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
          calc
            (s : ℝ) ^ 6 = (s : ℝ) ^ 6 * 1 := by ring
            _ ≤ (s : ℝ) ^ 6 * (s : ℝ) ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
            _ = (s : ℝ) ^ 8 := by ring
        linarith [show ((s : ℝ) ^ 4 / 8) ^ 2 = (1 / 64 : ℝ) * (s : ℝ) ^ 8 by ring]
      linarith
    rw [neg_div]
    exact neg_le_neg hfrac
  have hrhs_le : 2 * Real.exp (-((s : ℝ) ^ 4 / 8) ^ 2 / D) ≤
      2 * Real.exp (-(1 / 1024 * (s : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
  exact (hrhs_le.trans_lt hdom).trans_le hprob

/-- Joint standing-hypothesis non-vacuity witness for Theorems A.1 and A.2: there exist
concrete non-degenerate simple, loopless, oriented graphs simultaneously satisfying every
standing and local hypothesis (exact edge count, exact max degree, true/false edges, unique
length-2 path, nontrivial dimension `d = 2`). -/
theorem standingHypotheses_scaling_nonvacuity :
    (IsOriented (firstOrderTrueGraph 4) ∧
      (firstOrderTrueGraph 4).card = 17 ∧
      HasMaxDegreeLe (firstOrderTrueGraph 4) 4 ∧
      (∃ v, totalDegree (firstOrderTrueGraph 4) v = 4)) ∧
    (IsOriented (secondOrderTrueGraph 3) ∧
      (secondOrderTrueGraph 3).card = 11 ∧
      HasMaxDegreeLe (secondOrderTrueGraph 3) 3 ∧
      (∃ v, totalDegree (secondOrderTrueGraph 3) v = 3) ∧
      ((⟨0, by omega⟩, ⟨1, by omega⟩) ∈ secondOrderTrueGraph 3) ∧
      ((⟨1, by omega⟩, ⟨2, by omega⟩) ∈ secondOrderTrueGraph 3)) := by
  obtain ⟨h1, h2, _, h3, h4⟩ := firstOrderTrueGraph_props (s := 4) (by omega)
  obtain ⟨g1, g2, g3, g4, _, g5, g6⟩ :=
    secondOrderGraph_props_aux (offset := 3) (s := 3) (by omega) (by omega)
  exact ⟨⟨h1, h2, h3, h4⟩, ⟨g1, g2, g5, g6, g3, g4⟩⟩

end Refutations

end Papers.arxiv_2309_01360
