module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Beretta, A. Torcinovich, M. Pelillo, "On
   generalized KKT points for the Motzkin-Straus program", arXiv:2305.08519 (v2),
   https://arxiv.org/abs/2305.08519, DOI: https://doi.org/10.1007/s10898-024-01457-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.Optimization.GameTheory.EvolutionaryStability
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Simplex Faces, Induced Support Partitions, and Symmetric Quadratic KKT Systems

Foundational simplex geometry, characteristic vectors, symmetric quadratic KKT characterizations,
and continuous-time replicator vector fields under standard Lean axioms for Sections 2, 3, 4, 5,
and 9 of `arXiv:2305.08519v2` (*On Generalized KKT Points for the Motzkin-Straus Program* by
Beretta, Torcinovich, and Pelillo):

1. **Simplex geometry, support, faces, and induced partitions (`Papers.arxiv_2305_08519`)**:
   finite support `suppFinset`, coordinate standard simplex `stdSimplexVec`, coordinate faces
   `simplexFace`, relative interiors `simplexRelInt`, relative boundaries `simplexRelBdy` (with
   compactness and Cauchy–Schwarz Euclidean norm lower bounds), level-set support partitions
   `inducedPartition`, and characteristic vectors `charVec` / `IsCharVec` (with pairwise-disjoint
   linear independence).
2. **Symmetric quadratic KKT theory & replicator dynamics (`Papers.arxiv_2305_08519`)**:
   quadratic objective `quadFormObj`, Lagrangian `quadLagrangian`, Fréchet derivatives
   `hasFDerivAt_quadFormObj` / `hasFDerivAt_quadLagrangian`, open-face KKT points `relIntKKTSet`
   (including strict-positivity face KKT equivalence and first-order optimality on `simplexFace`),
   minimization KKT points `minSimplexKKTSet`, and replicator vector fields `replicatorField`
   (stationary points and Lyapunov directional derivative).

## Main declarations

* `Papers.arxiv_2305_08519.suppFinset`, `Papers.arxiv_2305_08519.stdSimplexVec`,
  `Papers.arxiv_2305_08519.simplexFace`, `Papers.arxiv_2305_08519.simplexRelInt`,
  `Papers.arxiv_2305_08519.simplexRelBdy`, `Papers.arxiv_2305_08519.inducedPartition`.
* `Papers.arxiv_2305_08519.charVec`, `Papers.arxiv_2305_08519.IsCharVec`,
  `Papers.arxiv_2305_08519.linearIndependent_charVec`.
* `Papers.arxiv_2305_08519.quadFormObj`, `Papers.arxiv_2305_08519.quadLagrangian`,
  `Papers.arxiv_2305_08519.const_on_suppFinset_iff_eq_quadFormObj`,
  `Papers.arxiv_2305_08519.relIntKKTSet`, `Papers.arxiv_2305_08519.minSimplexKKTSet`,
  `Papers.arxiv_2305_08519.replicatorField` (abbreviation for `GameTheory.replicatorVecField`),
  `Papers.arxiv_2305_08519.stdSimplexVec_eq_simplexSet`,
  `Papers.arxiv_2305_08519.stdSimplexVec_eq_inter`,
  `Papers.arxiv_2305_08519.replicatorField_eq_zero_iff_isReplicatorEquilibrium`.

## Source correspondence

Corresponds to `0_main.tex`:
* `\label{sec:notation}`: `suppFinset`, `stdSimplexVec`, `simplexFace`, `simplexRelInt`,
  `simplexRelBdy`, `one_div_card_le_dotProduct_self_of_mem_simplexFace`,
  `one_div_card_sub_one_le_dotProduct_self_of_mem_simplexRelBdy`.
* `\label{def:induced-partition}`: `inducedPartition`, `mem_parts_inducedPartition_iff`,
  `mem_part_inducedPartition_iff`, `eq_of_mem_part_inducedPartition`.
* `\label{sec:char_vec}`: `charVec`, `IsCharVec`, `linearIndependent_charVec`,
  `isCharVec_iff_const_on_suppFinset`.
* `\label{p:face}`,
  `\label{prog:ms-c-min}`: `quadFormObj`, `quadLagrangian`,
  `const_on_suppFinset_iff_eq_quadFormObj`, `relIntKKTSet`,
  `mem_relIntKKTSet_iff_exists_face_multipliers`, `mem_relIntKKTSet_of_isMaxOn_simplexFace`,
  `minSimplexKKTSet`.
* `\label{eq:rd_cont}`: `replicatorField`, `replicatorField_eq_zero_iff`,
  `fderiv_quadFormObj_replicatorField`, `fderiv_quadFormObj_replicatorField_nonneg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08519

open Function
open scoped Finset Matrix

/-! ### 1. Finite Support, Standard Simplex, and Coordinate Faces -/

section StdSimplexGeneral

variable {V : Type*}

variable (V) in
/-- The standard simplex `Δ(V) ⊆ (V → ℝ)` realized as the range of weight vectors of
`Convexity.StdSimplex ℝ V`. -/
@[expose] def stdSimplexVec : Set (V → ℝ) :=
  Set.range fun s : Convexity.StdSimplex ℝ V ↦ ⇑s.weights

variable (V) in
theorem stdSimplexVec_def :
    stdSimplexVec V = Set.range fun s : Convexity.StdSimplex ℝ V ↦ ⇑s.weights := rfl

theorem nonneg_of_mem_stdSimplexVec {x : V → ℝ} (hx : x ∈ stdSimplexVec V) (i : V) :
    0 ≤ x i := by obtain ⟨s, rfl⟩ := hx; exact s.nonneg i

theorem le_one_of_mem_stdSimplexVec {x : V → ℝ} (hx : x ∈ stdSimplexVec V) (i : V) :
    x i ≤ 1 := by
  obtain ⟨s, rfl⟩ := hx; change s.weights i ≤ 1; rw [← s.total, Finsupp.sum]
  by_cases hi : i ∈ s.weights.support
  · exact Finset.single_le_sum (fun j _ ↦ s.nonneg j) hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Finset.sum_nonneg fun j _ ↦ s.nonneg j

variable (V) in
theorem convex_stdSimplexVec : Convex ℝ (stdSimplexVec V) :=
  Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ V

variable (V) in
theorem isCompact_stdSimplexVec [Finite V] : IsCompact (stdSimplexVec V) :=
  isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ V).continuous

variable (V) in
theorem isClosed_stdSimplexVec [Finite V] : IsClosed (stdSimplexVec V) :=
  (isCompact_stdSimplexVec V).isClosed

variable (V) in
theorem stdSimplexVec_nonempty [Nonempty V] : (stdSimplexVec V).Nonempty := by
  classical obtain ⟨i₀⟩ := ‹Nonempty V›
  exact ⟨⇑(Convexity.StdSimplex.single i₀ : Convexity.StdSimplex ℝ V).weights, ⟨_, rfl⟩⟩

theorem ne_zero_of_mem_stdSimplexVec {x : V → ℝ} (hx : x ∈ stdSimplexVec V) : x ≠ 0 := by
  rintro rfl; obtain ⟨s, hs⟩ := hx; exact s.weights_ne_zero (DFunLike.coe_injective hs)

end StdSimplexGeneral

section SimplexFaces

variable {V : Type*} [Fintype V]

/-- The finite support `{i : V | x i ≠ 0}` of a real vector `x : V → ℝ` on a finite type `V`. -/
@[expose] noncomputable def suppFinset (x : V → ℝ) : Finset V :=
  have := Classical.decPred fun i : V ↦ x i ≠ 0
  Finset.univ.filter fun i ↦ x i ≠ 0

theorem suppFinset_def (x : V → ℝ) :
    suppFinset x = @Finset.filter V (fun i ↦ x i ≠ 0) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_suppFinset_iff {x : V → ℝ} {i : V} : i ∈ suppFinset x ↔ x i ≠ 0 := by
  rw [suppFinset_def]
  exact (@Finset.mem_filter V _ (Classical.decPred _) Finset.univ i).trans
    (and_iff_right (Finset.mem_univ i))

theorem notMem_suppFinset_iff {x : V → ℝ} {i : V} : i ∉ suppFinset x ↔ x i = 0 := by simp

@[simp]
theorem coe_suppFinset (x : V → ℝ) : (suppFinset x : Set V) = Function.support x := by
  ext i; simp [Function.mem_support]

@[simp]
theorem suppFinset_eq_empty_iff {x : V → ℝ} : suppFinset x = ∅ ↔ x = 0 := by
  simp [Finset.ext_iff, funext_iff]

@[simp]
theorem suppFinset_zero : suppFinset (0 : V → ℝ) = ∅ := by simp

theorem suppFinset_nonempty_iff {x : V → ℝ} : (suppFinset x).Nonempty ↔ x ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, suppFinset_eq_empty_iff]

@[simp, grind =]
theorem mem_stdSimplexVec_iff {x : V → ℝ} :
    x ∈ stdSimplexVec V ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

theorem sum_eq_one_of_mem_stdSimplexVec {x : V → ℝ} (hx : x ∈ stdSimplexVec V) :
    ∑ i, x i = 1 := (mem_stdSimplexVec_iff.mp hx).2

theorem one_dotProduct_eq_one_of_mem_stdSimplexVec {x : V → ℝ} (hx : x ∈ stdSimplexVec V) :
    (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ x = 1 := by
  simpa [dotProduct] using sum_eq_one_of_mem_stdSimplexVec hx

theorem suppFinset_nonempty_of_mem_stdSimplexVec {x : V → ℝ} (hx : x ∈ stdSimplexVec V) :
    (suppFinset x).Nonempty := suppFinset_nonempty_iff.mpr (ne_zero_of_mem_stdSimplexVec hx)

theorem mem_suppFinset_iff_pos_of_mem_stdSimplexVec {x : V → ℝ} (hx : x ∈ stdSimplexVec V)
    {i : V} : i ∈ suppFinset x ↔ 0 < x i :=
  mem_suppFinset_iff.trans
    ⟨fun hne ↦ lt_of_le_of_ne (nonneg_of_mem_stdSimplexVec hx i) hne.symm, ne_of_gt⟩

theorem sum_suppFinset_eq_one_of_mem_stdSimplexVec {x : V → ℝ} (hx : x ∈ stdSimplexVec V) :
    ∑ i ∈ suppFinset x, x i = 1 := by
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ notMem_suppFinset_iff.mp hi)]
  exact sum_eq_one_of_mem_stdSimplexVec hx

/-- The face `Δ(S) = {x ∈ Δ(V) | supp(x) ⊆ S}` of the standard simplex associated with
`S : Finset V`. -/
@[expose] def simplexFace (S : Finset V) : Set (V → ℝ) := {x ∈ stdSimplexVec V | suppFinset x ⊆ S}

theorem simplexFace_def (S : Finset V) :
    simplexFace S = {x ∈ stdSimplexVec V | suppFinset x ⊆ S} := rfl

@[simp, grind =]
theorem mem_simplexFace_iff {S : Finset V} {x : V → ℝ} :
    x ∈ simplexFace S ↔ x ∈ stdSimplexVec V ∧ suppFinset x ⊆ S := Iff.rfl

theorem mem_simplexFace_iff_eq_zero {S : Finset V} {x : V → ℝ} :
    x ∈ simplexFace S ↔ x ∈ stdSimplexVec V ∧ ∀ i ∉ S, x i = 0 := by
  rw [mem_simplexFace_iff]; refine and_congr_right' ⟨fun h i hiS ↦ ?_, fun h i hi ↦ ?_⟩
  · by_contra hne; exact hiS (h (mem_suppFinset_iff.mpr hne))
  · by_contra hiS; exact mem_suppFinset_iff.mp hi (h i hiS)

theorem simplexFace_subset_stdSimplexVec (S : Finset V) : simplexFace S ⊆ stdSimplexVec V :=
  fun _ hx ↦ hx.1

theorem sum_simplexFace_eq_one {S : Finset V} {x : V → ℝ} (hx : x ∈ simplexFace S) :
    ∑ i ∈ S, x i = 1 := by
  obtain ⟨hx0, hsupp⟩ := mem_simplexFace_iff_eq_zero.mp hx
  rw [Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ hsupp i hi)]
  exact sum_eq_one_of_mem_stdSimplexVec hx0

theorem simplexFace_eq_convexHull [DecidableEq V] (S : Finset V) :
    simplexFace S = convexHull ℝ ((fun i : V ↦ Pi.single i (1 : ℝ)) '' (S : Set V)) := by
  ext x
  rw [mem_simplexFace_iff_eq_zero, TauCeti.mem_convexHull_pi_single_iff, mem_stdSimplexVec_iff,
    and_assoc]
  simp only [Finset.mem_coe]

@[simp]
theorem simplexFace_univ : simplexFace (Finset.univ : Finset V) = stdSimplexVec V := by
  ext x; simp

@[simp]
theorem simplexFace_empty : simplexFace (∅ : Finset V) = ∅ := by
  ext x; simp only [mem_simplexFace_iff, Finset.subset_empty, Set.mem_empty_iff_false, iff_false,
    not_and]
  exact fun hx ↦ (suppFinset_nonempty_of_mem_stdSimplexVec hx).ne_empty

theorem simplexFace_mono {S T : Finset V} (hST : S ⊆ T) : simplexFace S ⊆ simplexFace T :=
  fun _ ⟨hx, hsupp⟩ ↦ ⟨hx, hsupp.trans hST⟩

theorem convex_simplexFace (S : Finset V) : Convex ℝ (simplexFace S) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hxs⟩ := mem_simplexFace_iff_eq_zero.mp hx
  obtain ⟨hy0, hys⟩ := mem_simplexFace_iff_eq_zero.mp hy
  refine mem_simplexFace_iff_eq_zero.mpr ⟨convex_stdSimplexVec V hx0 hy0 ha hb hab, fun i hi ↦ ?_⟩
  simp [hxs i hi, hys i hi]

theorem isClosed_simplexFace (S : Finset V) : IsClosed (simplexFace S) := by
  have hEq :
      simplexFace S = stdSimplexVec V ∩ ⋂ (i : V) (_ : i ∉ S), {x : V → ℝ | x i = 0} := by
    ext x; rw [mem_simplexFace_iff_eq_zero, Set.mem_inter_iff, Set.mem_iInter]; simp
  rw [hEq]
  refine (isClosed_stdSimplexVec V).inter <| isClosed_iInter fun i ↦ ?_
  exact isClosed_iInter fun _ ↦ isClosed_eq (continuous_apply i) continuous_const

theorem isCompact_simplexFace (S : Finset V) : IsCompact (simplexFace S) :=
  (isCompact_stdSimplexVec V).of_isClosed_subset (isClosed_simplexFace S)
    (simplexFace_subset_stdSimplexVec S)

@[simp]
theorem simplexFace_nonempty_iff {S : Finset V} : (simplexFace S).Nonempty ↔ S.Nonempty := by
  refine ⟨fun ⟨x, hx⟩ ↦ (suppFinset_nonempty_of_mem_stdSimplexVec hx.1).mono hx.2, fun ⟨i, hi⟩ ↦ ?_⟩
  classical
  refine ⟨Pi.single i 1, mem_simplexFace_iff_eq_zero.mpr ⟨?_, fun j hj ↦ ?_⟩⟩
  · rw [mem_stdSimplexVec_iff]
    exact ⟨fun j ↦ by rcases eq_or_ne j i with rfl | hji <;> simp [*], by simp⟩
  · rcases eq_or_ne j i with rfl | hji
    · exact absurd hi hj
    · simp [hji]

/-- **Cauchy–Schwarz norm lower bound on a simplex face**: for nonempty `S : Finset V` and
`x ∈ simplexFace S`, `(1 : ℝ) / (S.card : ℝ) ≤ x ⬝ᵥ x`. -/
theorem one_div_card_le_dotProduct_self_of_mem_simplexFace {S : Finset V} (hS : S.Nonempty)
    {x : V → ℝ} (hx : x ∈ simplexFace S) :
    (1 : ℝ) / (S.card : ℝ) ≤ x ⬝ᵥ x := by
  have hcard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsumS : ∑ i ∈ S, x i = 1 := sum_simplexFace_eq_one hx
  have hdotS : ∑ i ∈ S, x i * x i = x ⬝ᵥ x := by
    obtain ⟨_, hzero⟩ := mem_simplexFace_iff_eq_zero.mp hx
    simpa [dotProduct] using Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi ↦ by simp [hzero i hi])
  set c : ℝ := (1 : ℝ) / (S.card : ℝ)
  have hnonneg : 0 ≤ ∑ i ∈ S, (x i - c) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcalc : ∑ i ∈ S, (x i - c) ^ 2 = x ⬝ᵥ x - c := by
    have h1 : ∑ i ∈ S, (x i - c) ^ 2 =
        (∑ i ∈ S, x i * x i) - 2 * c * (∑ i ∈ S, x i) + (S.card : ℝ) * c ^ 2 := by
      calc
        ∑ i ∈ S, (x i - c) ^ 2
            = ∑ i ∈ S, ((x i * x i - 2 * c * x i) + c ^ 2) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ i ∈ S, (x i * x i - 2 * c * x i)) + ∑ _i ∈ S, c ^ 2 := Finset.sum_add_distrib
        _ = (∑ i ∈ S, x i * x i) - 2 * c * (∑ i ∈ S, x i) + (S.card : ℝ) * c ^ 2 := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hsc : (S.card : ℝ) * c = 1 := mul_one_div_cancel hcard.ne'
    rw [h1, hdotS, hsumS]; linear_combination c * hsc
  linarith

/-- The relative interior `int(Δ(S)) = {x ∈ Δ(V) | supp(x) = S}` of the coordinate face `Δ(S)`. -/
@[expose] def simplexRelInt (S : Finset V) : Set (V → ℝ) := {x ∈ stdSimplexVec V | suppFinset x = S}

theorem simplexRelInt_def (S : Finset V) :
    simplexRelInt S = {x ∈ stdSimplexVec V | suppFinset x = S} := rfl

@[simp, grind =]
theorem mem_simplexRelInt_iff {S : Finset V} {x : V → ℝ} :
    x ∈ simplexRelInt S ↔ x ∈ stdSimplexVec V ∧ suppFinset x = S := Iff.rfl

theorem mem_simplexRelInt_iff_pos {S : Finset V} {x : V → ℝ} :
    x ∈ simplexRelInt S ↔ x ∈ stdSimplexVec V ∧ ∀ i, i ∈ S ↔ 0 < x i := by
  rw [mem_simplexRelInt_iff]; refine and_congr_right fun hx ↦ ?_
  simp_rw [← mem_suppFinset_iff_pos_of_mem_stdSimplexVec hx, Finset.ext_iff, iff_comm]

theorem mem_simplexRelInt_univ_iff {x : V → ℝ} :
    x ∈ simplexRelInt (Finset.univ : Finset V) ↔ x ∈ stdSimplexVec V ∧ ∀ i, 0 < x i := by
  rw [mem_simplexRelInt_iff_pos]; simp

theorem simplexRelInt_subset_simplexFace (S : Finset V) : simplexRelInt S ⊆ simplexFace S :=
  fun _ ⟨hx, hsupp⟩ ↦ ⟨hx, hsupp.subset⟩

theorem simplexRelInt_subset_stdSimplexVec (S : Finset V) : simplexRelInt S ⊆ stdSimplexVec V :=
  fun _ hx ↦ hx.1

@[simp]
theorem simplexRelInt_empty : simplexRelInt (∅ : Finset V) = ∅ := by
  ext x; simp only [mem_simplexRelInt_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hx ↦ (suppFinset_nonempty_of_mem_stdSimplexVec hx).ne_empty

@[simp]
theorem simplexRelInt_nonempty_iff {S : Finset V} :
    (simplexRelInt S).Nonempty ↔ S.Nonempty := by
  refine ⟨fun ⟨x, hx⟩ ↦ hx.2 ▸ suppFinset_nonempty_of_mem_stdSimplexVec hx.1, fun hS ↦ ?_⟩
  classical
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  refine ⟨fun i ↦ if i ∈ S then ((S.card : ℝ))⁻¹ else 0, mem_simplexRelInt_iff_pos.mpr ⟨?_, ?_⟩⟩
  · rw [mem_stdSimplexVec_iff]
    exact ⟨fun i ↦ by by_cases hi : i ∈ S <;> simp [hi], by simp [mul_inv_cancel₀ hpos.ne']⟩
  · intro i; by_cases hi : i ∈ S <;> simp [hi, hpos]

theorem convex_simplexRelInt (S : Finset V) : Convex ℝ (simplexRelInt S) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hxs⟩ := mem_simplexRelInt_iff_pos.mp hx
  obtain ⟨hy0, hys⟩ := mem_simplexRelInt_iff_pos.mp hy
  refine mem_simplexRelInt_iff_pos.mpr ⟨convex_stdSimplexVec V hx0 hy0 ha hb hab, fun i ↦ ?_⟩
  refine ⟨fun hiS ↦ ?_, fun hpos ↦ ?_⟩
  · have hxi : 0 < x i := (hxs i).mp hiS
    have hyi : 0 < y i := (hys i).mp hiS
    rcases ha.eq_or_lt with rfl | ha'
    · simpa [show b = 1 by linarith] using hyi
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hxi) (mul_nonneg hb hyi.le)
  · by_contra hiS
    have hxi : x i = 0 := le_antisymm (le_of_not_gt (mt (hxs i).mpr hiS))
      (nonneg_of_mem_stdSimplexVec hx0 i)
    have hyi : y i = 0 := le_antisymm (le_of_not_gt (mt (hys i).mpr hiS))
      (nonneg_of_mem_stdSimplexVec hy0 i)
    simp [hxi, hyi] at hpos

/-- The relative boundary `∂(Δ(S)) = Δ(S) \ int(Δ(S))` of the coordinate face `Δ(S)`. -/
@[expose] def simplexRelBdy (S : Finset V) : Set (V → ℝ) := simplexFace S \ simplexRelInt S

theorem simplexRelBdy_def (S : Finset V) : simplexRelBdy S = simplexFace S \ simplexRelInt S := rfl

@[simp, grind =]
theorem mem_simplexRelBdy_iff {S : Finset V} {x : V → ℝ} :
    x ∈ simplexRelBdy S ↔ x ∈ simplexFace S ∧ x ∉ simplexRelInt S := Iff.rfl

theorem mem_simplexRelBdy_iff_exists_zero {S : Finset V} {x : V → ℝ} :
    x ∈ simplexRelBdy S ↔ x ∈ simplexFace S ∧ ∃ i ∈ S, x i = 0 := by
  rw [mem_simplexRelBdy_iff]; refine and_congr_right fun hx ↦ ?_; rw [mem_simplexRelInt_iff]
  constructor
  · intro hnot
    have hne : suppFinset x ≠ S := fun hEq ↦ hnot ⟨hx.1, hEq⟩
    have hnotSub : ¬ S ⊆ suppFinset x := fun hsub ↦ hne (Finset.Subset.antisymm hx.2 hsub)
    obtain ⟨i, hiS, hi⟩ := Finset.not_subset.mp hnotSub
    exact ⟨i, hiS, notMem_suppFinset_iff.mp hi⟩
  · rintro ⟨i, hiS, hxi⟩ ⟨_, rfl⟩; exact mem_suppFinset_iff.mp hiS hxi

theorem simplexRelBdy_eq_setOf_exists_zero (S : Finset V) :
    simplexRelBdy S = {x ∈ simplexFace S | ∃ i ∈ S, x i = 0} := by
  ext x; exact mem_simplexRelBdy_iff_exists_zero

theorem simplexRelBdy_subset_simplexFace (S : Finset V) : simplexRelBdy S ⊆ simplexFace S :=
  fun _ hx ↦ hx.1

theorem simplexRelBdy_univ :
    simplexRelBdy (Finset.univ : Finset V) = TauCeti.stdSimplexBoundary V := by
  ext x; rw [mem_simplexRelBdy_iff_exists_zero, TauCeti.mem_stdSimplexBoundary]
  simp [stdSimplexVec_def]

theorem isClosed_simplexRelBdy (S : Finset V) : IsClosed (simplexRelBdy S) := by
  have hEq : simplexRelBdy S = simplexFace S ∩ ⋃ i ∈ (S : Set V), {x : V → ℝ | x i = 0} := by
    ext x; rw [mem_simplexRelBdy_iff_exists_zero, Set.mem_inter_iff, Set.mem_iUnion₂]; simp
  rw [hEq]
  exact (isClosed_simplexFace S).inter <|
    S.finite_toSet.isClosed_biUnion fun i _ ↦ isClosed_eq (continuous_apply i) continuous_const

theorem isCompact_simplexRelBdy (S : Finset V) : IsCompact (simplexRelBdy S) :=
  (isCompact_simplexFace S).of_isClosed_subset (isClosed_simplexRelBdy S)
    (simplexRelBdy_subset_simplexFace S)

@[simp]
theorem simplexRelBdy_nonempty_iff {S : Finset V} :
    (simplexRelBdy S).Nonempty ↔ 2 ≤ S.card := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hface, i, hiS, hxi⟩ := mem_simplexRelBdy_iff_exists_zero.mp hx
    obtain ⟨j, hjx⟩ := suppFinset_nonempty_of_mem_stdSimplexVec hface.1
    exact Finset.one_lt_card.mpr ⟨j, hface.2 hjx, i, hiS,
      fun h ↦ mem_suppFinset_iff.mp hjx (h ▸ hxi)⟩
  · intro hcard
    obtain ⟨i, hiS, j, hjS, hij⟩ := Finset.one_lt_card.mp hcard
    refine ⟨Pi.single i 1, mem_simplexRelBdy_iff_exists_zero.mpr ⟨?_, j, hjS, ?_⟩⟩
    · refine mem_simplexFace_iff_eq_zero.mpr ⟨?_, fun k hk ↦ ?_⟩
      · rw [mem_stdSimplexVec_iff]
        exact ⟨fun k ↦ by rcases eq_or_ne k i with rfl | hki <;> simp [*], by simp⟩
      · rcases eq_or_ne k i with rfl | hki
        · exact absurd hiS hk
        · simp [hki]
    · exact Pi.single_eq_of_ne hij.symm 1

/-- **Cauchy–Schwarz norm lower bound on the relative boundary**: for `2 ≤ S.card` and
`x ∈ simplexRelBdy S`, `(1 : ℝ) / ((S.card : ℝ) - 1) ≤ x ⬝ᵥ x`. -/
theorem one_div_card_sub_one_le_dotProduct_self_of_mem_simplexRelBdy {S : Finset V}
    (hS : 2 ≤ S.card) {x : V → ℝ} (hx : x ∈ simplexRelBdy S) :
    (1 : ℝ) / ((S.card : ℝ) - 1) ≤ x ⬝ᵥ x := by
  classical
  obtain ⟨hface, i₀, hi₀S, hxi₀⟩ := mem_simplexRelBdy_iff_exists_zero.mp hx
  have herase_face : x ∈ simplexFace (S.erase i₀) :=
    ⟨hface.1, fun j hj ↦ Finset.mem_erase.mpr
      ⟨fun hji₀ ↦ mem_suppFinset_iff.mp hj (hji₀ ▸ hxi₀), hface.2 hj⟩⟩
  have herase_card : (S.erase i₀).card = S.card - 1 := Finset.card_erase_of_mem hi₀S
  have herase_ne : (S.erase i₀).Nonempty := Finset.card_pos.mp (by omega)
  have hcast : ((S.erase i₀).card : ℝ) = (S.card : ℝ) - 1 := by
    rw [herase_card, Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
  simpa [hcast] using one_div_card_le_dotProduct_self_of_mem_simplexFace herase_ne herase_face

end SimplexFaces

/-! ### 2. Partition Induced by Support Values and Characteristic Vectors -/

section InducedPartition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite partition of `suppFinset x` into equivalence classes of `i ∼ j ↔ x i = x j`. -/
@[expose] noncomputable def inducedPartition (x : V → ℝ) : Finpartition (suppFinset x) :=
  have := Classical.decRel (Setoid.ker x).r
  Finpartition.ofSetSetoid (Setoid.ker x) (suppFinset x)

theorem inducedPartition_def (x : V → ℝ) :
    inducedPartition x =
      @Finpartition.ofSetSetoid V _ (Setoid.ker x) (suppFinset x) (Classical.decRel _) := rfl

/-- Membership in the `inducedPartition x` equivalence class of `i`. -/
@[simp, grind =]
theorem mem_part_inducedPartition_iff {x : V → ℝ} {i j : V} :
    j ∈ (inducedPartition x).part i ↔ i ∈ suppFinset x ∧ j ∈ suppFinset x ∧ x i = x j := by
  rw [inducedPartition_def]
  exact @Finpartition.mem_part_ofSetSetoid_iff_rel V _ i (Setoid.ker x) (suppFinset x)
    (Classical.decRel _) j

/-- Elements of the same `inducedPartition x` class have equal coordinates. -/
theorem eq_of_mem_part_inducedPartition {x : V → ℝ} {i j : V}
    (hj : j ∈ (inducedPartition x).part i) : x i = x j :=
  (mem_part_inducedPartition_iff.mp hj).2.2

/-- Characterization of the parts of `inducedPartition x` as level sets of `x` on `suppFinset x`. -/
theorem mem_parts_inducedPartition_iff {x : V → ℝ} {P : Finset V} :
    P ∈ (inducedPartition x).parts ↔
      ∃ i ∈ suppFinset x, ∀ j, j ∈ P ↔ j ∈ suppFinset x ∧ x i = x j := by
  constructor
  · intro hP
    obtain ⟨i, hiP⟩ := (inducedPartition x).nonempty_of_mem_parts hP
    have hisupp : i ∈ suppFinset x := (inducedPartition x).le hP hiP
    have hpart : (inducedPartition x).part i = P := (inducedPartition x).part_eq_of_mem hP hiP
    refine ⟨i, hisupp, fun j ↦ ?_⟩
    rw [← hpart, mem_part_inducedPartition_iff]
    exact ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨hisupp, h.1, h.2⟩⟩
  · rintro ⟨i, hisupp, hP⟩
    have hEq : P = (inducedPartition x).part i := by
      ext j; rw [hP j, mem_part_inducedPartition_iff]
      exact ⟨fun h ↦ ⟨hisupp, h.1, h.2⟩, fun h ↦ ⟨h.2.1, h.2.2⟩⟩
    rw [hEq]; exact (inducedPartition x).part_mem.mpr hisupp

theorem eq_of_mem_parts_inducedPartition {x : V → ℝ} {P : Finset V}
    (hP : P ∈ (inducedPartition x).parts) {i j : V} (hi : i ∈ P) (hj : j ∈ P) :
    x i = x j := by
  obtain ⟨k, _, hk⟩ := mem_parts_inducedPartition_iff.mp hP
  exact ((hk i).mp hi).2.symm.trans ((hk j).mp hj).2

theorem mem_of_mem_parts_inducedPartition_of_eq {x : V → ℝ} {P : Finset V}
    (hP : P ∈ (inducedPartition x).parts) {i j : V} (hi : i ∈ P) (hj : j ∈ suppFinset x)
    (hij : x i = x j) : j ∈ P := by
  obtain ⟨k, _, hk⟩ := mem_parts_inducedPartition_iff.mp hP
  exact (hk j).mpr ⟨hj, ((hk i).mp hi).2.trans hij⟩

end InducedPartition

section CharVec

variable {V : Type*} [DecidableEq V]

/-- The characteristic vector `x^S : V → ℝ` assigning `(S.card : ℝ)⁻¹` on `S` and `0` outside
`S`. -/
@[expose] noncomputable def charVec (S : Finset V) : V → ℝ :=
  fun i ↦ if i ∈ S then ((S.card : ℝ))⁻¹ else 0

theorem charVec_def (S : Finset V) :
    charVec S = fun i ↦ if i ∈ S then ((S.card : ℝ))⁻¹ else 0 := rfl

@[simp, grind =]
theorem charVec_apply (S : Finset V) (i : V) :
    charVec S i = if i ∈ S then ((S.card : ℝ))⁻¹ else 0 := rfl

theorem charVec_of_mem {S : Finset V} {i : V} (hi : i ∈ S) :
    charVec S i = ((S.card : ℝ))⁻¹ := by simp [hi]

theorem charVec_of_notMem {S : Finset V} {i : V} (hi : i ∉ S) :
    charVec S i = 0 := by simp [hi]

@[simp]
theorem charVec_empty : charVec (∅ : Finset V) = 0 := by ext i; simp

theorem charVec_nonneg (S : Finset V) (i : V) : 0 ≤ charVec S i := by
  by_cases hi : i ∈ S <;> simp [hi]

@[simp]
theorem support_charVec {S : Finset V} (hS : S.Nonempty) :
    Function.support (charVec S) = (S : Set V) := by
  have hne : ((S.card : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hS.card_pos.ne')
  ext i; by_cases hi : i ∈ S <;> simp [hi, hne]

theorem charVec_mem_stdSimplexVec {S : Finset V} (hS : S.Nonempty) :
    charVec S ∈ stdSimplexVec V := by
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  let w : V →₀ ℝ := Finsupp.onFinset S (charVec S) fun i hi ↦ by
    by_contra hiS; exact hi (charVec_of_notMem hiS)
  refine ⟨⟨w, fun i ↦ ?_, ?_⟩, ?_⟩
  · simpa [w] using charVec_nonneg S i
  · change w.sum (fun _ r ↦ r) = 1
    rw [Finsupp.sum_of_support_subset w Finsupp.support_onFinset_subset _ (fun _ _ ↦ rfl)]
    calc
      ∑ x ∈ S, w x = ∑ _x ∈ S, ((S.card : ℝ))⁻¹ :=
        Finset.sum_congr rfl fun i hi ↦ by simp [w, hi]
      _ = 1 := by simp [mul_inv_cancel₀ hpos.ne']
  · ext i; simp [w]

/-- Characteristic vectors of pairwise disjoint nonempty finite subsets are linearly independent
over `ℝ`. -/
theorem linearIndependent_charVec {ι : Type*} {Vfam : ι → Finset V}
    (hne : ∀ k, (Vfam k).Nonempty) (hdisj : Pairwise (Disjoint on Vfam)) :
    LinearIndependent ℝ fun k ↦ charVec (Vfam k) := by
  rw [linearIndependent_iff']; intro s g hg k₀ hk₀; obtain ⟨i₀, hi₀⟩ := hne k₀
  have heval : (∑ k ∈ s, g k • charVec (Vfam k)) i₀ = 0 := by rw [hg]; rfl
  rw [Finset.sum_apply] at heval
  have hsingle : ∑ k ∈ s, (g k • charVec (Vfam k)) i₀ = g k₀ * ((Vfam k₀).card : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single k₀]
    · simp [hi₀]
    · intro k _ hkk₀; simp [Finset.disjoint_left.mp (hdisj hkk₀.symm) hi₀]
    · exact fun hnot ↦ absurd hk₀ hnot
  rw [hsingle] at heval
  exact (mul_eq_zero.mp heval).resolve_right
    (inv_ne_zero (Nat.cast_ne_zero.mpr (hne k₀).card_pos.ne'))

/-- Predicate asserting that `x : V → ℝ` is the characteristic vector `charVec S` of some nonempty
subset `S : Finset V`. -/
@[expose] def IsCharVec (x : V → ℝ) : Prop := ∃ S : Finset V, S.Nonempty ∧ x = charVec S

theorem isCharVec_def (x : V → ℝ) : IsCharVec x ↔ ∃ S : Finset V, S.Nonempty ∧ x = charVec S :=
  Iff.rfl

@[simp, grind =]
theorem isCharVec_iff {x : V → ℝ} :
    IsCharVec x ↔ ∃ S : Finset V, S.Nonempty ∧ x = charVec S := Iff.rfl

theorem isCharVec_charVec {S : Finset V} (hS : S.Nonempty) : IsCharVec (charVec S) :=
  ⟨S, hS, rfl⟩

theorem IsCharVec.mem_stdSimplexVec {x : V → ℝ} (hx : IsCharVec x) : x ∈ stdSimplexVec V := by
  obtain ⟨S, hS, rfl⟩ := hx; exact charVec_mem_stdSimplexVec hS

section CharVecFintype

variable [Fintype V]

theorem sum_charVec {S : Finset V} (hS : S.Nonempty) : ∑ i, charVec S i = 1 :=
  sum_eq_one_of_mem_stdSimplexVec (charVec_mem_stdSimplexVec hS)

@[simp]
theorem suppFinset_charVec {S : Finset V} (hS : S.Nonempty) : suppFinset (charVec S) = S := by
  rw [← Finset.coe_inj, coe_suppFinset, support_charVec hS]

theorem charVec_mem_simplexRelInt {S : Finset V} (hS : S.Nonempty) :
    charVec S ∈ simplexRelInt S :=
  ⟨charVec_mem_stdSimplexVec hS, suppFinset_charVec hS⟩

theorem charVec_mem_simplexFace {S : Finset V} (hS : S.Nonempty) :
    charVec S ∈ simplexFace S :=
  simplexRelInt_subset_simplexFace S (charVec_mem_simplexRelInt hS)

theorem charVec_dot_charVec {S : Finset V} (hS : S.Nonempty) :
    charVec S ⬝ᵥ charVec S = ((S.card : ℝ))⁻¹ := by
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum : ∑ i : V, charVec S i * charVec S i =
      ∑ _i ∈ S, ((S.card : ℝ))⁻¹ * ((S.card : ℝ))⁻¹ := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    · intro i _ hi; simp [hi]
  rw [dotProduct, hsum, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne',
    one_mul]

theorem charVec_dot_charVec_of_disjoint {S T : Finset V} (hST : Disjoint S T) :
    charVec S ⬝ᵥ charVec T = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hiS : i ∈ S <;> simp [hiS, Finset.disjoint_left.mp hST]

theorem IsCharVec.eq_charVec_suppFinset {x : V → ℝ} (hx : IsCharVec x) :
    x = charVec (suppFinset x) := by
  obtain ⟨S, hS, rfl⟩ := hx; rw [suppFinset_charVec hS]

/-- A simplex vector is a characteristic vector if and only if it is constant on its support. -/
theorem isCharVec_iff_const_on_suppFinset {x : V → ℝ} (hx : x ∈ stdSimplexVec V) :
    IsCharVec x ↔ ∃ a : ℝ, ∀ i ∈ suppFinset x, x i = a := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨((S.card : ℝ))⁻¹, fun i hi ↦ ?_⟩
    rw [suppFinset_charVec hS] at hi; exact charVec_of_mem hi
  · rintro ⟨a, ha⟩
    have hne : (suppFinset x).Nonempty := suppFinset_nonempty_of_mem_stdSimplexVec hx
    have hsum : ((suppFinset x).card : ℝ) * a = 1 := by
      calc
        ((suppFinset x).card : ℝ) * a = ∑ _i ∈ suppFinset x, a := by simp
        _ = ∑ i ∈ suppFinset x, x i := Finset.sum_congr rfl fun i hi ↦ (ha i hi).symm
        _ = 1 := sum_suppFinset_eq_one_of_mem_stdSimplexVec hx
    have ha_eq : a = (((suppFinset x).card : ℝ))⁻¹ := (inv_eq_of_mul_eq_one_right hsum).symm
    refine ⟨suppFinset x, hne, funext fun i ↦ ?_⟩
    by_cases hi : i ∈ suppFinset x
    · rw [ha i hi, ha_eq, charVec_of_mem hi]
    · rw [notMem_suppFinset_iff.mp hi, charVec_of_notMem hi]

end CharVecFintype

end CharVec

/-! ### 3. Symmetric Quadratic KKT Systems and Replicator Dynamics -/

section QuadKKT

variable {V : Type*} [Fintype V]

/-- The quadratic form `x ↦ x ⬝ᵥ (M *ᵥ x)` (`\mathbf{x}^\top \mathbf{M} \mathbf{x}`) associated
with `M : Matrix V V ℝ`. -/
@[expose] def quadFormObj (M : Matrix V V ℝ) (x : V → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ x)

theorem quadFormObj_def (M : Matrix V V ℝ) (x : V → ℝ) : quadFormObj M x = x ⬝ᵥ (M *ᵥ x) := rfl

@[simp, grind =]
theorem quadFormObj_apply (M : Matrix V V ℝ) (x : V → ℝ) : quadFormObj M x = x ⬝ᵥ (M *ᵥ x) := rfl

theorem quadFormObj_eq_sum (M : Matrix V V ℝ) (x : V → ℝ) :
    quadFormObj M x = ∑ i, x i * (M *ᵥ x) i := rfl

theorem quadFormObj_eq_sum_suppFinset (M : Matrix V V ℝ) (x : V → ℝ) :
    quadFormObj M x = ∑ i ∈ suppFinset x, x i * (M *ᵥ x) i := by
  rw [quadFormObj_eq_sum, ← Finset.sum_subset (Finset.subset_univ (suppFinset x))]
  exact fun i _ hi ↦ by simp [notMem_suppFinset_iff.mp hi]

theorem quadFormObj_eq_of_const_on_suppFinset {M : Matrix V V ℝ} {x : V → ℝ}
    (hx : x ∈ stdSimplexVec V) {lam : ℝ} (hlam : ∀ i ∈ suppFinset x, (M *ᵥ x) i = lam) :
    quadFormObj M x = lam := by
  calc
    quadFormObj M x = ∑ i ∈ suppFinset x, x i * (M *ᵥ x) i := quadFormObj_eq_sum_suppFinset M x
    _ = ∑ i ∈ suppFinset x, x i * lam := Finset.sum_congr rfl fun i hi ↦ by rw [hlam i hi]
    _ = (∑ i ∈ suppFinset x, x i) * lam := (Finset.sum_mul _ _ _).symm
    _ = lam := by rw [sum_suppFinset_eq_one_of_mem_stdSimplexVec hx, one_mul]

/-- Constancy of `(M *ᵥ x)` on `suppFinset x` is equivalent to equality with `quadFormObj M x` on
`suppFinset x` for every `x ∈ stdSimplexVec V`. -/
theorem const_on_suppFinset_iff_eq_quadFormObj (M : Matrix V V ℝ) {x : V → ℝ}
    (hx : x ∈ stdSimplexVec V) :
    (∀ i ∈ suppFinset x, ∀ j ∈ suppFinset x, (M *ᵥ x) i = (M *ᵥ x) j) ↔
      ∀ i ∈ suppFinset x, (M *ᵥ x) i = quadFormObj M x := by
  refine ⟨fun hconst ↦ ?_, fun heq i hi j hj ↦ (heq i hi).trans (heq j hj).symm⟩
  obtain ⟨j₀, hj₀⟩ := suppFinset_nonempty_of_mem_stdSimplexVec hx
  have hobj : quadFormObj M x = (M *ᵥ x) j₀ :=
    quadFormObj_eq_of_const_on_suppFinset hx fun i hi ↦ hconst i hi j₀ hj₀
  exact fun i hi ↦ (hconst i hi j₀ hj₀).trans hobj.symm

theorem continuous_quadFormObj (M : Matrix V V ℝ) : Continuous (quadFormObj M) := by
  unfold quadFormObj; simp only [dotProduct, Matrix.mulVec]; fun_prop

/-- The Lagrangian `x ⬝ᵥ (M *ᵥ x) + μ₀ * ((∑ i, x i) - 1) + μ ⬝ᵥ x` for standard-simplex quadratic
maximization. -/
@[expose] def quadLagrangian (M : Matrix V V ℝ) (x : V → ℝ) (μ₀ : ℝ) (μ : V → ℝ) : ℝ :=
  quadFormObj M x + μ₀ * ((∑ i, x i) - 1) + μ ⬝ᵥ x

theorem quadLagrangian_def (M : Matrix V V ℝ) (x : V → ℝ) (μ₀ : ℝ) (μ : V → ℝ) :
    quadLagrangian M x μ₀ μ = quadFormObj M x + μ₀ * ((∑ i, x i) - 1) + μ ⬝ᵥ x := rfl

@[simp, grind =]
theorem quadLagrangian_apply (M : Matrix V V ℝ) (x : V → ℝ) (μ₀ : ℝ) (μ : V → ℝ) :
    quadLagrangian M x μ₀ μ = quadFormObj M x + μ₀ * ((∑ i, x i) - 1) + μ ⬝ᵥ x := rfl

/-- Continuous linear functional `h ↦ v ⬝ᵥ h` on `V → ℝ`. -/
@[expose] def dotProductCLM (v : V → ℝ) : (V → ℝ) →L[ℝ] ℝ :=
  ∑ i : V, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i

theorem dotProductCLM_def (v : V → ℝ) :
    dotProductCLM v = ∑ i : V, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i := rfl

@[simp, grind =]
theorem dotProductCLM_apply (v h : V → ℝ) : dotProductCLM v h = v ⬝ᵥ h := by
  simp [dotProductCLM_def, dotProduct]

@[simp]
theorem dotProductCLM_eq_zero_iff {v : V → ℝ} : dotProductCLM v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by subst h0; ext h; simp⟩
  classical
  ext i
  have hi : dotProductCLM v (Pi.single i 1) = 0 := by rw [h0]; rfl
  simpa using hi

private lemma hasFDerivAt_dotProduct_left (v x : V → ℝ) :
    HasFDerivAt (fun z : V → ℝ ↦ v ⬝ᵥ z) (dotProductCLM v) x := by
  have hEq : (fun z : V → ℝ ↦ v ⬝ᵥ z) = ⇑(dotProductCLM v) := by
    ext z; exact (dotProductCLM_apply v z).symm
  rw [hEq]; exact (dotProductCLM v).hasFDerivAt

/-- For symmetric `M`, `quadFormObj M` has Fréchet derivative `dotProductCLM (2 • (M *ᵥ x))` at
`x`. -/
theorem hasFDerivAt_quadFormObj {M : Matrix V V ℝ} (hM : M.IsSymm) (x : V → ℝ) :
    HasFDerivAt (quadFormObj M) (dotProductCLM (2 • (M *ᵥ x))) x := by
  let P : V → (V → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i
  let term : V → V → (V → ℝ) → ℝ := fun i j z ↦ M i j * (P i z * P j z)
  have hfun : quadFormObj M = ∑ i : V, ∑ j : V, term i j := by
    ext z; simp [term, P, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm]
  have hraw : HasFDerivAt (∑ i : V, ∑ j : V, term i j)
      (∑ i : V, ∑ j : V, M i j • ((P i) x • P j + (P j) x • P i)) x :=
    HasFDerivAt.sum fun i _ ↦ HasFDerivAt.sum fun j _ ↦
      (((P i).hasFDerivAt.mul (P j).hasFDerivAt).const_mul (M i j))
  have hF : (∑ i : V, ∑ j : V, M i j • ((P i) x • P j + (P j) x • P i)) =
      dotProductCLM (2 • (M *ᵥ x)) := by
    ext h
    simp only [P, dotProductCLM_apply, sum_apply, smul_apply, add_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, two_nsmul, dotProduct]
    have hsymm : ∀ i j : V, M j i = M i j := fun i j ↦ congrFun (congrFun hM i) j
    calc
      ∑ i : V, ∑ j : V, M i j * (x i * h j + x j * h i)
          = (∑ i : V, ∑ j : V, M i j * (x j * h i)) + ∑ i : V, ∑ j : V, M i j * (x i * h j) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i : V, (∑ j : V, M i j * x j) * h i) +
            ∑ j : V, (∑ i : V, M i j * x i) * h j := by
          congr 1
          · exact Finset.sum_congr rfl fun i _ ↦ by simp_rw [Finset.sum_mul, mul_assoc]
          · refine Finset.sum_comm.trans ?_
            exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [Finset.sum_mul, mul_assoc]
      _ = ∑ i : V, ((M *ᵥ x) i + (M *ᵥ x) i) * h i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hrow : ∑ j : V, M j i * x j = ∑ j : V, M i j * x j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hsymm]
          rw [hrow, ← add_mul]; rfl
  rw [hfun, ← hF]; exact hraw

theorem fderiv_quadFormObj {M : Matrix V V ℝ} (hM : M.IsSymm) (x : V → ℝ) :
    fderiv ℝ (quadFormObj M) x = dotProductCLM (2 • (M *ᵥ x)) :=
  (hasFDerivAt_quadFormObj hM x).fderiv

theorem fderiv_quadFormObj_apply {M : Matrix V V ℝ} (hM : M.IsSymm) (x h : V → ℝ) :
    fderiv ℝ (quadFormObj M) x h = (2 • (M *ᵥ x)) ⬝ᵥ h := by
  rw [fderiv_quadFormObj hM x, dotProductCLM_apply]

/-- For symmetric `M`, `z ↦ quadLagrangian M z μ₀ μ` has Fréchet derivative
`dotProductCLM (2 • (M *ᵥ x) + μ₀ • 1 + μ)` at `x`. -/
theorem hasFDerivAt_quadLagrangian {M : Matrix V V ℝ} (hM : M.IsSymm) (x : V → ℝ) (μ₀ : ℝ)
    (μ : V → ℝ) :
    HasFDerivAt (fun z ↦ quadLagrangian M z μ₀ μ)
      (dotProductCLM (2 • (M *ᵥ x) + μ₀ • (fun _ : V ↦ (1 : ℝ)) + μ)) x := by
  have hlin_eq : (fun z : V → ℝ ↦ μ₀ * ((∑ i, z i) - 1)) =
      fun z : V → ℝ ↦ μ₀ * (((fun _ : V ↦ (1 : ℝ)) ⬝ᵥ z) - 1) := by ext z; simp [dotProduct]
  have hlin : HasFDerivAt (fun z : V → ℝ ↦ μ₀ * ((∑ i, z i) - 1))
      (μ₀ • dotProductCLM (fun _ : V ↦ (1 : ℝ))) x := by
    rw [hlin_eq]
    exact ((hasFDerivAt_dotProduct_left (fun _ : V ↦ (1 : ℝ)) x).sub_const 1).const_mul μ₀
  have htot : HasFDerivAt (fun z ↦ quadLagrangian M z μ₀ μ)
      ((dotProductCLM (2 • (M *ᵥ x)) + μ₀ • dotProductCLM (fun _ : V ↦ (1 : ℝ))) +
        dotProductCLM μ) x :=
    ((hasFDerivAt_quadFormObj hM x).add hlin).add (hasFDerivAt_dotProduct_left μ x)
  have hF : ((dotProductCLM (2 • (M *ᵥ x)) + μ₀ • dotProductCLM (fun _ : V ↦ (1 : ℝ))) +
      dotProductCLM μ) = dotProductCLM (2 • (M *ᵥ x) + μ₀ • (fun _ : V ↦ (1 : ℝ)) + μ) := by
    ext h; simp only [add_apply, smul_apply, dotProductCLM_apply, smul_eq_mul, add_dotProduct,
      smul_dotProduct, two_nsmul]
  rwa [hF] at htot

theorem fderiv_quadLagrangian {M : Matrix V V ℝ} (hM : M.IsSymm) (x : V → ℝ) (μ₀ : ℝ)
    (μ : V → ℝ) :
    fderiv ℝ (fun z ↦ quadLagrangian M z μ₀ μ) x =
      dotProductCLM (2 • (M *ᵥ x) + μ₀ • (fun _ : V ↦ (1 : ℝ)) + μ) :=
  (hasFDerivAt_quadLagrangian hM x μ₀ μ).fderiv

theorem fderiv_quadLagrangian_eq_zero_iff {M : Matrix V V ℝ} (hM : M.IsSymm) {x : V → ℝ}
    {μ₀ : ℝ} {μ : V → ℝ} :
    fderiv ℝ (fun z ↦ quadLagrangian M z μ₀ μ) x = 0 ↔
      2 • (M *ᵥ x) + μ₀ • (fun _ : V ↦ (1 : ℝ)) + μ = 0 := by
  rw [fderiv_quadLagrangian hM x μ₀ μ, dotProductCLM_eq_zero_iff]

/-- KKT points of the open-face quadratic program `max_{y ∈ int(Δ(S))} y ⬝ᵥ (M *ᵥ y)`. -/
@[expose] def relIntKKTSet (M : Matrix V V ℝ) (S : Finset V) : Set (V → ℝ) :=
  {y ∈ simplexRelInt S | ∃ (μ₀ : ℝ) (μ : V → ℝ),
    (∀ i ∈ S, μ i = 0) ∧ fderiv ℝ (fun z ↦ quadLagrangian M z μ₀ μ) y = 0}

theorem relIntKKTSet_def (M : Matrix V V ℝ) (S : Finset V) :
    relIntKKTSet M S =
      {y ∈ simplexRelInt S | ∃ (μ₀ : ℝ) (μ : V → ℝ),
        (∀ i ∈ S, μ i = 0) ∧ fderiv ℝ (fun z ↦ quadLagrangian M z μ₀ μ) y = 0} := rfl

theorem mem_relIntKKTSet_iff_exists_multipliers {M : Matrix V V ℝ} {S : Finset V} {y : V → ℝ} :
    y ∈ relIntKKTSet M S ↔
      y ∈ simplexRelInt S ∧ ∃ (μ₀ : ℝ) (μ : V → ℝ),
        (∀ i ∈ S, μ i = 0) ∧ fderiv ℝ (fun z ↦ quadLagrangian M z μ₀ μ) y = 0 := Iff.rfl

/-- Equivalence between the open-face equality-constraint KKT system `\label{eq:kkt-sys-II}`
(`∀ i ∈ S, μ i = 0`) and the strict-positivity face KKT system `\label{eq:face-kkt-sys}`
(`(∀ i, μ i * y i = 0) ∧ (∀ i ∈ S, 0 ≤ μ i)`) for `y ∈ simplexRelInt S`. -/
theorem mem_relIntKKTSet_iff_exists_face_multipliers {M : Matrix V V ℝ} {S : Finset V}
    {y : V → ℝ} :
    y ∈ relIntKKTSet M S ↔
      y ∈ simplexRelInt S ∧ ∃ (μ₀ : ℝ) (μ : V → ℝ),
        fderiv ℝ (fun z ↦ quadLagrangian M z μ₀ μ) y = 0 ∧
        (∀ i, μ i * y i = 0) ∧ (∀ i ∈ S, 0 ≤ μ i) := by
  rw [mem_relIntKKTSet_iff_exists_multipliers]
  refine and_congr_right fun hy ↦ ?_
  have hsupp : suppFinset y = S := (mem_simplexRelInt_iff.mp hy).2
  constructor
  · rintro ⟨μ₀, μ, hμS, hf⟩
    refine ⟨μ₀, μ, hf, fun i ↦ ?_, fun i hi ↦ (hμS i hi).ge⟩
    by_cases hiS : i ∈ S
    · simp [hμS i hiS]
    · simp [notMem_suppFinset_iff.mp (hsupp ▸ hiS)]
  · rintro ⟨μ₀, μ, hf, hcomp, _⟩
    refine ⟨μ₀, μ, fun i hiS ↦ ?_, hf⟩
    exact (mul_eq_zero.mp (hcomp i)).resolve_right (mem_suppFinset_iff.mp (hsupp ▸ hiS))

/-- For symmetric `M`, `y ∈ relIntKKTSet M S` holds if and only if `y ∈ simplexRelInt S` and
`M *ᵥ y` is constant on `S`. -/
theorem mem_relIntKKTSet_iff {M : Matrix V V ℝ} (hM : M.IsSymm) {S : Finset V} {y : V → ℝ} :
    y ∈ relIntKKTSet M S ↔ y ∈ simplexRelInt S ∧ ∃ lam : ℝ, ∀ i ∈ S, (M *ᵥ y) i = lam := by
  rw [mem_relIntKKTSet_iff_exists_multipliers]
  refine and_congr_right fun _ ↦ ?_
  simp_rw [fderiv_quadLagrangian_eq_zero_iff hM]
  constructor
  · rintro ⟨μ₀, μ, hμS, hstat⟩
    refine ⟨-μ₀ / 2, fun i hiS ↦ ?_⟩
    have hi := congrFun hstat i
    simp only [Pi.add_apply, Pi.smul_apply, two_nsmul, smul_eq_mul, mul_one, Pi.zero_apply,
      hμS i hiS, add_zero] at hi
    linarith
  · rintro ⟨lam, hlam⟩
    refine ⟨-2 * lam, fun i ↦ 2 * (lam - (M *ᵥ y) i), fun i hiS ↦ by simp [hlam i hiS], ?_⟩
    ext i; simp only [Pi.add_apply, Pi.smul_apply, two_nsmul, smul_eq_mul, mul_one, Pi.zero_apply]
    ring

theorem mem_relIntKKTSet_iff_eq_quadFormObj {M : Matrix V V ℝ} (hM : M.IsSymm) {S : Finset V}
    {y : V → ℝ} :
    y ∈ relIntKKTSet M S ↔
      y ∈ simplexRelInt S ∧ ∀ i ∈ S, (M *ᵥ y) i = quadFormObj M y := by
  rw [mem_relIntKKTSet_iff hM]
  refine and_congr_right fun hy ↦ ?_
  refine ⟨fun ⟨lam, hlam⟩ i hiS ↦ ?_, fun h ↦ ⟨quadFormObj M y, h⟩⟩
  rw [quadFormObj_eq_of_const_on_suppFinset hy.1 (hy.2.symm ▸ hlam), hlam i hiS]

theorem mem_relIntKKTSet_univ_iff {M : Matrix V V ℝ} (hM : M.IsSymm) {y : V → ℝ} :
    y ∈ relIntKKTSet M (Finset.univ : Finset V) ↔
      y ∈ simplexRelInt (Finset.univ : Finset V) ∧ ∃ lam : ℝ, ∀ i, (M *ᵥ y) i = lam := by
  simp [mem_relIntKKTSet_iff hM]

theorem mem_relIntKKTSet_univ_iff_eq_quadFormObj {M : Matrix V V ℝ} (hM : M.IsSymm)
    {y : V → ℝ} :
    y ∈ relIntKKTSet M (Finset.univ : Finset V) ↔
      y ∈ simplexRelInt (Finset.univ : Finset V) ∧ ∀ i, (M *ᵥ y) i = quadFormObj M y := by
  simp [mem_relIntKKTSet_iff_eq_quadFormObj hM]

private lemma quadFormObj_add_smul_eq {M : Matrix V V ℝ} (hM : M.IsSymm) (z d : V → ℝ) (t : ℝ) :
    quadFormObj M (z + t • d) =
      quadFormObj M z + 2 * t * (d ⬝ᵥ (M *ᵥ z)) + t ^ 2 * quadFormObj M d := by
  have hsymm : z ⬝ᵥ (M *ᵥ d) = d ⬝ᵥ (M *ᵥ z) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  simp only [quadFormObj_apply, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymm]
  ring

/-- **First-order optimality on a simplex face**: if `M` is symmetric and `z ∈ simplexRelInt S`
maximizes `quadFormObj M` over `simplexFace S`, then `z ∈ relIntKKTSet M S`. -/
theorem mem_relIntKKTSet_of_isMaxOn_simplexFace {M : Matrix V V ℝ} (hM : M.IsSymm) {S : Finset V}
    {z : V → ℝ} (hz : z ∈ simplexRelInt S) (hmax : IsMaxOn (quadFormObj M) (simplexFace S) z) :
    z ∈ relIntKKTSet M S := by
  classical
  have hle : ∀ i ∈ S, ∀ j ∈ S, (M *ᵥ z) j ≤ (M *ᵥ z) i := by
    intro i hiS j hjS
    rcases eq_or_ne i j with rfl | hij
    · exact le_rfl
    have hzi_pos : 0 < z i := ((mem_simplexRelInt_iff_pos.mp hz).2 i).mp hiS
    let d : V → ℝ := Pi.single j 1 - Pi.single i 1
    have hd_dot : d ⬝ᵥ (M *ᵥ z) = (M *ᵥ z) j - (M *ᵥ z) i := by simp [d, sub_dotProduct]
    by_contra hnotle
    have hδ : 0 < d ⬝ᵥ (M *ᵥ z) := by rw [hd_dot]; linarith
    set δ : ℝ := d ⬝ᵥ (M *ᵥ z)
    set Q : ℝ := quadFormObj M d
    let t : ℝ := min (z i) (δ / (|Q| + 1))
    have hden : 0 < |Q| + 1 := by positivity
    have ht_pos : 0 < t := lt_min hzi_pos (div_pos hδ hden)
    have ht_le_zi : t ≤ z i := min_le_left _ _
    have ht_le_div : t ≤ δ / (|Q| + 1) := min_le_right _ _
    have hw_mem : z + t • d ∈ simplexFace S := by
      obtain ⟨hz0, hzsupp⟩ := mem_simplexFace_iff_eq_zero.mp
        (simplexRelInt_subset_simplexFace S hz)
      refine mem_simplexFace_iff_eq_zero.mpr ⟨mem_stdSimplexVec_iff.mpr ⟨fun k ↦ ?_, ?_⟩, ?_⟩
      · rcases eq_or_ne k j with rfl | hkj
        · simp only [d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne hij.symm, sub_zero, smul_eq_mul, mul_one]
          linarith [nonneg_of_mem_stdSimplexVec hz0 k]
        · rcases eq_or_ne k i with rfl | hki
          · simp only [d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hkj,
              Pi.single_eq_same, zero_sub, smul_eq_mul, mul_neg, mul_one]
            linarith
          · simp only [d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hkj,
              Pi.single_eq_of_ne hki, sub_self, smul_zero, add_zero]
            exact nonneg_of_mem_stdSimplexVec hz0 k
      · simp [d, Finset.sum_add_distrib, ← Finset.mul_sum, sum_eq_one_of_mem_stdSimplexVec hz0]
      · intro k hkS
        have hkj : k ≠ j := fun h ↦ hkS (h ▸ hjS)
        have hki : k ≠ i := fun h ↦ hkS (h ▸ hiS)
        simp [d, hzsupp k hkS, Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hki]
    have hopt : quadFormObj M (z + t • d) ≤ quadFormObj M z := hmax hw_mem
    rw [quadFormObj_add_smul_eq hM z d t] at hopt
    have hineq : 2 * δ + t * Q ≤ 0 := by nlinarith
    have htQ : t * |Q| < δ := by
      have h1 : t * (|Q| + 1) ≤ δ := (le_div_iff₀ hden).mp ht_le_div; linarith
    have htQ' : -(t * |Q|) ≤ t * Q := by nlinarith [neg_abs_le Q]
    linarith
  obtain ⟨i₀, hi₀S⟩ := simplexRelInt_nonempty_iff.mp ⟨z, hz⟩
  exact (mem_relIntKKTSet_iff hM).mpr ⟨hz, (M *ᵥ z) i₀, fun i hiS ↦
    le_antisymm (hle i₀ hi₀S i hiS) (hle i hiS i₀ hi₀S)⟩

/-- KKT points of the standard-simplex quadratic minimization program
`min_{x ∈ Δ(V)} x ⬝ᵥ (M *ᵥ x)`. -/
@[expose] def minSimplexKKTSet (M : Matrix V V ℝ) : Set (V → ℝ) :=
  {x : V → ℝ | ∃ (μ₀ : ℝ) (μ : V → ℝ),
    fderiv ℝ (fun z ↦ quadFormObj M z + μ₀ * ((∑ i, z i) - 1) - μ ⬝ᵥ z) x = 0 ∧
    (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ x = 1 ∧
    (∀ i, 0 ≤ x i) ∧
    (∀ i, μ i * x i = 0) ∧
    (∀ i, 0 ≤ μ i)}

theorem minSimplexKKTSet_def (M : Matrix V V ℝ) :
    minSimplexKKTSet M =
      {x : V → ℝ | ∃ (μ₀ : ℝ) (μ : V → ℝ),
        fderiv ℝ (fun z ↦ quadFormObj M z + μ₀ * ((∑ i, z i) - 1) - μ ⬝ᵥ z) x = 0 ∧
        (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ x = 1 ∧
        (∀ i, 0 ≤ x i) ∧
        (∀ i, μ i * x i = 0) ∧
        (∀ i, 0 ≤ μ i)} := rfl

theorem mem_minSimplexKKTSet_iff_exists_multipliers {M : Matrix V V ℝ} {x : V → ℝ} :
    x ∈ minSimplexKKTSet M ↔
      ∃ (μ₀ : ℝ) (μ : V → ℝ),
        fderiv ℝ (fun z ↦ quadFormObj M z + μ₀ * ((∑ i, z i) - 1) - μ ⬝ᵥ z) x = 0 ∧
        (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ x = 1 ∧
        (∀ i, 0 ≤ x i) ∧
        (∀ i, μ i * x i = 0) ∧
        (∀ i, 0 ≤ μ i) := Iff.rfl

theorem mem_minSimplexKKTSet_iff {M : Matrix V V ℝ} (hM : M.IsSymm) {x : V → ℝ} :
    x ∈ minSimplexKKTSet M ↔
      x ∈ stdSimplexVec V ∧
      (∀ i ∈ suppFinset x, (M *ᵥ x) i = quadFormObj M x) ∧
      (∀ i ∉ suppFinset x, quadFormObj M x ≤ (M *ᵥ x) i) := by
  have hlag : ∀ (μ₀ : ℝ) (μ : V → ℝ),
      (fun z ↦ quadFormObj M z + μ₀ * ((∑ i, z i) - 1) - μ ⬝ᵥ z) =
        fun z ↦ quadLagrangian M z μ₀ (-μ) := fun _ _ ↦ by
    ext z; simp [sub_eq_add_neg]
  constructor
  · rintro ⟨μ₀, μ, hfderiv, hsum1, hnn, hcomp, hμnn⟩
    rw [hlag μ₀ μ, fderiv_quadLagrangian_eq_zero_iff hM] at hfderiv
    have hx : x ∈ stdSimplexVec V :=
      mem_stdSimplexVec_iff.mpr ⟨hnn, by simpa [dotProduct] using hsum1⟩
    have hsupp : ∀ i ∈ suppFinset x, (M *ᵥ x) i = -μ₀ / 2 := by
      intro i hi
      have hμi : μ i = 0 := (mul_eq_zero.mp (hcomp i)).resolve_right (mem_suppFinset_iff.mp hi)
      have hfi := congrFun hfderiv i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, two_nsmul, smul_eq_mul, mul_one,
        Pi.zero_apply, hμi, neg_zero, add_zero] at hfi
      linarith
    have hlam : quadFormObj M x = -μ₀ / 2 := quadFormObj_eq_of_const_on_suppFinset hx hsupp
    refine ⟨hx, fun i hi ↦ (hsupp i hi).trans hlam.symm, fun i _ ↦ ?_⟩
    have hfi := congrFun hfderiv i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, two_nsmul, smul_eq_mul, mul_one,
      Pi.zero_apply] at hfi
    rw [hlam]; linarith [hμnn i]
  · rintro ⟨hx, hsupp, hnot⟩
    set lam : ℝ := quadFormObj M x
    refine ⟨-2 * lam, fun i ↦ 2 * ((M *ᵥ x) i - lam), ?_,
      one_dotProduct_eq_one_of_mem_stdSimplexVec hx, nonneg_of_mem_stdSimplexVec hx,
      fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hlag, fderiv_quadLagrangian_eq_zero_iff hM]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, two_nsmul, smul_eq_mul,
        mul_one, Pi.zero_apply]; ring
    · by_cases hi : i ∈ suppFinset x
      · simp [hsupp i hi, lam]
      · simp [notMem_suppFinset_iff.mp hi]
    · by_cases hi : i ∈ suppFinset x
      · simp [hsupp i hi, lam]
      · linarith [hnot i hi]

/-- Continuous-time replicator dynamics vector field `x_i ((M *ᵥ x)_i - x ⬝ᵥ (M *ᵥ x))` associated
with payoff matrix `M : Matrix V V ℝ`, agreeing with `GameTheory.replicatorVecField M`. -/
abbrev replicatorField (M : Matrix V V ℝ) (x : V → ℝ) : V → ℝ :=
  GameTheory.replicatorVecField M x

theorem stdSimplexVec_eq_simplexSet : stdSimplexVec V = GameTheory.simplexSet V := by
  ext x; rw [mem_stdSimplexVec_iff, GameTheory.mem_simplexSet_iff]

theorem stdSimplexVec_eq_inter :
    stdSimplexVec V = (⋂ i : V, {s : V → ℝ | 0 ≤ s i}) ∩ {s : V → ℝ | ∑ i, s i = 1} :=
  Convexity.StdSimplex.range_toFun_comp_weights

theorem replicatorField_def (M : Matrix V V ℝ) (x : V → ℝ) :
    replicatorField M x = fun i ↦ x i * ((M *ᵥ x) i - quadFormObj M x) := rfl

@[simp, grind =]
theorem replicatorField_apply (M : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    replicatorField M x i = x i * ((M *ᵥ x) i - quadFormObj M x) := rfl

theorem replicatorField_eq_zero_iff_isReplicatorEquilibrium (M : Matrix V V ℝ) (x : V → ℝ) :
    replicatorField M x = 0 ↔ GameTheory.IsReplicatorEquilibrium M x :=
  GameTheory.isReplicatorEquilibrium_iff_vecField_eq_zero.symm

theorem sum_replicatorField_eq_zero (M : Matrix V V ℝ) {x : V → ℝ} (hx : x ∈ stdSimplexVec V) :
    ∑ i, replicatorField M x i = 0 :=
  GameTheory.sum_replicatorVecField_of_sum_eq_one M (sum_eq_one_of_mem_stdSimplexVec hx)

theorem replicatorField_eq_zero_of_apply_eq_zero (M : Matrix V V ℝ) {x : V → ℝ} {i : V}
    (hxi : x i = 0) : replicatorField M x i = 0 := by simp [hxi]

/-- A simplex point is stationary under `replicatorField M` if and only if `M *ᵥ x` is constant on
`suppFinset x`. -/
theorem replicatorField_eq_zero_iff (M : Matrix V V ℝ) {x : V → ℝ} (hx : x ∈ stdSimplexVec V) :
    replicatorField M x = 0 ↔ ∃ lam : ℝ, ∀ i ∈ suppFinset x, (M *ᵥ x) i = lam := by
  constructor
  · intro h0
    refine ⟨quadFormObj M x, fun i hi ↦ ?_⟩
    have hi0 : x i * ((M *ᵥ x) i - quadFormObj M x) = 0 := congrFun h0 i
    exact sub_eq_zero.mp ((mul_eq_zero.mp hi0).resolve_left (mem_suppFinset_iff.mp hi))
  · rintro ⟨lam, hlam⟩
    have hq : quadFormObj M x = lam := quadFormObj_eq_of_const_on_suppFinset hx hlam
    ext i; rw [replicatorField_apply, hq]
    by_cases hi : i ∈ suppFinset x
    · simp [hlam i hi]
    · simp [notMem_suppFinset_iff.mp hi]

/-- **Fundamental Theorem of Natural Selection identity**: for symmetric `M` and `x ∈ Δ(V)`, the
directional derivative of `quadFormObj M` along `replicatorField M x` equals twice the payoff
variance `2 * ∑ i, x i * ((M *ᵥ x) i - quadFormObj M x) ^ 2`. -/
theorem fderiv_quadFormObj_replicatorField {M : Matrix V V ℝ} (hM : M.IsSymm) {x : V → ℝ}
    (hx : x ∈ stdSimplexVec V) :
    fderiv ℝ (quadFormObj M) x (replicatorField M x) =
      2 * ∑ i, x i * ((M *ᵥ x) i - quadFormObj M x) ^ 2 := by
  rw [fderiv_quadFormObj_apply hM x (replicatorField M x)]
  have hsum0 : ∑ i, quadFormObj M x * replicatorField M x i = 0 := by
    rw [← Finset.mul_sum, sum_replicatorField_eq_zero M hx, mul_zero]
  calc
    (2 • (M *ᵥ x)) ⬝ᵥ replicatorField M x
        = 2 * (∑ i, (M *ᵥ x) i * replicatorField M x i) -
            2 * ∑ i, quadFormObj M x * replicatorField M x i := by
          rw [hsum0, mul_zero, sub_zero]; simp [dotProduct, Finset.mul_sum, mul_assoc]
    _ = 2 * ∑ i, ((M *ᵥ x) i - quadFormObj M x) * replicatorField M x i := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 2 * ∑ i, x i * ((M *ᵥ x) i - quadFormObj M x) ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [replicatorField_apply]; ring

/-- Nonnegativity of the directional derivative of `quadFormObj M` along `replicatorField M` for
symmetric `M` on `stdSimplexVec V`. -/
theorem fderiv_quadFormObj_replicatorField_nonneg {M : Matrix V V ℝ} (hM : M.IsSymm) {x : V → ℝ}
    (hx : x ∈ stdSimplexVec V) :
    0 ≤ fderiv ℝ (quadFormObj M) x (replicatorField M x) := by
  rw [fderiv_quadFormObj_replicatorField hM hx]
  exact mul_nonneg zero_le_two <|
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (nonneg_of_mem_stdSimplexVec hx i) (sq_nonneg _)

end QuadKKT

end Papers.arxiv_2305_08519
