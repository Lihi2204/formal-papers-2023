module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Zappala, Daniel Levine, Sizhuang
   He, Syed Rizvi, Sacha Levy, David van Dijk, "Operator Learning Meets Numerical Analysis:
   Improving Neural Networks through Iterative Methods", arXiv:2310.01618 (v1),
   https://arxiv.org/abs/2310.01618. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2310_01618.OperatorIteration

import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.Finite

/-!
# Graph Neural Networks as Contractive Iterative Operators

This module formalizes Appendix A.3 (`subsec:theoretical_GNN`, `main.tex:752-820`), together with
the Picard Iteration Graph Neural Network (PIGN) smoothed message-passing iteration (`algo:GNN`,
`main.tex:343-362`) and the operator-equation perspective on graph message passing
(`subsec:app_Graphs`, `main.tex:872-891`), of Emanuele Zappala, Daniel Levine, Sizhuang He, Syed
Rizvi, Sacha Levy, and David van Dijk, *Operator Learning Meets Numerical Analysis: Improving
Neural Networks through Iterative Methods* (`arXiv:2310.01618v1`), proved under standard Lean
axioms.

Given a finite simple graph `Γ : SimpleGraph V`, each vertex `v : V` carries a copy of the Hilbert
space `VertexFeatureLp = L²([-1, 1])`. Following the explicit direct-sum norm identities in
`main.tex:785` and `main.tex:815`, we define `GraphFeatureSpace V` as the `ℓ¹` Banach direct sum
`PiLp 1 (fun _ : V ↦ VertexFeatureLp)` (`‖f‖ = ∑ v, ‖f v‖`), and we also establish the matching
contraction and convergence results on the `ℓ²` Hilbert direct sum
`GraphFeatureHilbertSpace V = PiLp 2 (fun _ : V ↦ VertexFeatureLp)` under the exact same threshold
`L * gnnMaxCoeff Γ < 1`.

## Main declarations

* `Papers.«arxiv-2310.01618».VertexFeatureLp`, `Papers.«arxiv-2310.01618».GraphFeatureSpace`, and
  `Papers.«arxiv-2310.01618».GraphFeatureHilbertSpace`: the vertex feature Hilbert space
  `L²([-1, 1])` and its `ℓ¹` Banach and `ℓ²` Hilbert finite graph direct sums.
* `Papers.«arxiv-2310.01618».reluLp` and `Papers.«arxiv-2310.01618».finsetMaxLp`: pointwise ReLU
  `u ↦ max u 0` and finite-neighborhood pointwise maximum on `L²([-1, 1])`, with
  `norm_reluLp_sub_le` and `norm_finsetMaxLp_sub_le_sum_norm`.
* `Papers.«arxiv-2310.01618».gnnVertexAgg` and `Papers.«arxiv-2310.01618».gnnOperator`: GraphSAGE
  max-pooling vertex aggregation `A_v(f)(t) = max_{u ∈ N(v)} R(W(f_u))(t)` and the total GNN
  operator `T(f) = ⨁_v A_v(f)`.
* `Papers.«arxiv-2310.01618».gnnSupportPoly`, `Papers.«arxiv-2310.01618».lemma_gnn_poly`, and
  `Papers.«arxiv-2310.01618».exists_gnn_poly`: the graph-determined linear multivariate polynomial
  `P(z) = ∑_{u : V} deg_Γ(u) z_u ∈ ℤ[V]` and the Lipschitz-polynomial bound for `gnnOperator`.
* `Papers.«arxiv-2310.01618».gnnMaxCoeff` and
  `Papers.«arxiv-2310.01618».theorem_gnn_iteration_convergence`: contraction bound
  `‖T f - T g‖ ≤ (L * α) * ‖f - g‖`, unique solvability of `T y + f = y`, Picard convergence, and
  PIGN damped Picard convergence when `L * α < 1`, together with
  `corollary_gnn_uniform_convergence` and `theorem_gnn_hilbert_iteration_convergence`.
* `Papers.«arxiv-2310.01618».completeGraphFin3_gnn_iteration_sanity`: concrete intended-domain
  instantiation on `K₃ = (⊤ : SimpleGraph (Fin 3))` with a nonzero `(1 / 3)`-Lipschitz operator on
  `L²([-1, 1])`, witnessing `totalDegree = 1`, `L * α = 2 / 3 < 1`, genuine nonlinearity, and
  Picard / PIGN convergence.

## Source correspondence

* Vertex and total feature spaces (`main.tex:756`, `785`, `815`) →
  `VertexFeatureLp`, `GraphFeatureSpace`, `GraphFeatureHilbertSpace`
* Pointwise ReLU and GraphSAGE max-pooling aggregation `eqn:Av` (`main.tex:758-764`) →
  `reluLp`, `finsetMaxLp`, `gnnVertexAgg`, `coeFn_gnnVertexAgg_of_nonempty`
* Total GNN operator `eqn:def_GNN_T` (`main.tex:766-769`, `subsec:app_Graphs` `main.tex:878-890`) →
  `gnnOperator`, `gnnOperator_eq_sum_single`, `gnnHilbertOperator`
* Direct-sum and max-pooling Lipschitz estimates (`main.tex:782-798`) →
  `norm_gnnOperator_sub_eq_sum`, `norm_finsetSup'_sub_le_norm_sup'_abs`,
  `norm_finsetMaxLp_sub_le_sum_norm`, `norm_gnnVertexAgg_sub_le`
* `lem:poly`, `ineq:GNN` (`main.tex:773-779`) →
  `gnnSupportPoly`, `gnnSupportPoly_coeff_nonneg`, `gnnSupportPoly_totalDegree_le_one`,
  `gnnSupportPoly_totalDegree_eq_one_iff`, `lemma_gnn_poly`, `exists_gnn_poly`
* GNN convergence theorem and PIGN iteration (`main.tex:803-818`, `algo:GNN` `main.tex:343-362`) →
  `gnnMaxCoeff`, `norm_gnnOperator_sub_le`, `theorem_gnn_iteration_convergence`,
  `corollary_gnn_uniform_convergence`, `theorem_gnn_hilbert_iteration_convergence`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_01618

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal

/-! ### Vertex Hilbert Space `L²([-1, 1])` and Graph Direct-Sum Spaces -/

/-- Vertex feature Hilbert space `L²([-1, 1])` equipped with Lebesgue measure restricted to
`[-1, 1]`. -/
noncomputable abbrev VertexFeatureLp : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))

/-- Direct-sum graph feature Banach space `⨁_{v : V} L²([-1, 1])` equipped with the `ℓ¹`
direct-sum norm `‖f‖ = ∑ v, ‖f v‖`. -/
noncomputable abbrev GraphFeatureSpace (V : Type*) : Type _ :=
  PiLp 1 (fun _ : V ↦ VertexFeatureLp)

/-- Direct-sum graph feature Hilbert space `⨁_{v : V} L²([-1, 1])` equipped with the `ℓ²`
inner-product norm `‖f‖ = √(∑ v, ‖f v‖ ^ 2)`. -/
noncomputable abbrev GraphFeatureHilbertSpace (V : Type*) : Type _ :=
  PiLp 2 (fun _ : V ↦ VertexFeatureLp)

/-- Total measure `(volume.restrict [-1, 1]) Set.univ = 2` of the vertex domain `[-1, 1]`. -/
theorem volume_restrict_Icc_univ :
    (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)) Set.univ = 2 := by
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- Finiteness `(volume.restrict [-1, 1]) Set.univ ≠ ∞` of Lebesgue measure on `[-1, 1]`. -/
theorem volume_restrict_Icc_univ_ne_top :
    (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)) Set.univ ≠ ∞ := by
  rw [volume_restrict_Icc_univ]
  exact ENNReal.ofNat_ne_top

/-- Constant function `1` on `[-1, 1]` as a concrete nonzero element of `VertexFeatureLp`. -/
noncomputable def unitIntervalConstOneLp : VertexFeatureLp :=
  MeasureTheory.indicatorConstLp 2 MeasurableSet.univ volume_restrict_Icc_univ_ne_top (1 : ℝ)

/-- Unapplied definitional equality for `unitIntervalConstOneLp`. -/
theorem unitIntervalConstOneLp_def :
    unitIntervalConstOneLp =
      MeasureTheory.indicatorConstLp 2 MeasurableSet.univ volume_restrict_Icc_univ_ne_top
        (1 : ℝ) := by
  rfl

/-- Norm of `unitIntervalConstOneLp` in `L²([-1, 1])` equals `√2`. -/
theorem norm_unitIntervalConstOneLp : ‖unitIntervalConstOneLp‖ = Real.sqrt 2 := by
  rw [unitIntervalConstOneLp_def,
    MeasureTheory.norm_indicatorConstLp (by norm_num) (by norm_num), Measure.real_def,
    volume_restrict_Icc_univ, norm_one, one_mul, ENNReal.toReal_ofNat, one_div,
    Real.sqrt_eq_rpow]
  norm_num

/-- `unitIntervalConstOneLp` is nonzero in `VertexFeatureLp`. -/
theorem unitIntervalConstOneLp_ne_zero : unitIntervalConstOneLp ≠ 0 := by
  intro h
  have hnorm : ‖unitIntervalConstOneLp‖ = 0 := by rw [h, norm_zero]
  rw [norm_unitIntervalConstOneLp] at hnorm
  exact (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)) hnorm

/-- `VertexFeatureLp` is nontrivial (`L²([-1, 1]) ≠ {0}`). -/
theorem vertexFeatureLp_nontrivial : Nontrivial VertexFeatureLp :=
  ⟨⟨unitIntervalConstOneLp, 0, unitIntervalConstOneLp_ne_zero⟩⟩

/-- Any real constant `L` satisfying `∀ x y : VertexFeatureLp, ‖W x - W y‖ ≤ L * ‖x - y‖` is
automatically nonnegative because `VertexFeatureLp` contains nonzero elements. -/
theorem lip_const_nonneg_of_vertexFeatureLp {W : VertexFeatureLp → VertexFeatureLp} {L : ℝ}
    (hW : ∀ x y : VertexFeatureLp, ‖W x - W y‖ ≤ L * ‖x - y‖) : 0 ≤ L := by
  have hpos : 0 < ‖unitIntervalConstOneLp - 0‖ := by
    rw [sub_zero, norm_pos_iff]
    exact unitIntervalConstOneLp_ne_zero
  have hle : 0 ≤ L * ‖unitIntervalConstOneLp - 0‖ :=
    (norm_nonneg _).trans (hW unitIntervalConstOneLp 0)
  exact nonneg_of_mul_nonneg_left hle hpos

/-- Direct-sum norm identity `‖f‖ = ∑ v, ‖f v‖` on `GraphFeatureSpace V`. -/
theorem graphFeatureSpace_norm_eq {V : Type*} [Fintype V] (f : GraphFeatureSpace V) :
    ‖f‖ = ∑ v : V, ‖f v‖ :=
  PiLp.norm_eq_of_L1 f

/-- Direct-sum squared-norm identity `‖f‖ ^ 2 = ∑ v, ‖f v‖ ^ 2` on
`GraphFeatureHilbertSpace V`. -/
theorem graphFeatureHilbertSpace_norm_sq_eq {V : Type*} [Fintype V]
    (f : GraphFeatureHilbertSpace V) : ‖f‖ ^ 2 = ∑ v : V, ‖f v‖ ^ 2 := by
  rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hnonneg : 0 ≤ ∑ v : V, ‖f v‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg (norm_nonneg (f v)) 2
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg]
  norm_num

/-- Direct-sum real inner-product identity `⟪f, g⟫_ℝ = ∑ v, ⟪f v, g v⟫_ℝ` on
`GraphFeatureHilbertSpace V`. -/
theorem graphFeatureHilbertSpace_inner_eq {V : Type*} [Fintype V]
    (f g : GraphFeatureHilbertSpace V) :
    inner ℝ f g = ∑ v : V, inner ℝ (f v) (g v) :=
  PiLp.inner_apply f g

/-! ### Pointwise ReLU and Finite Maximum on `L²([-1, 1])` -/

/-- Pointwise ReLU nonlinearity `u ↦ max u 0` lifted to `VertexFeatureLp = L²([-1, 1])`. -/
noncomputable def reluLp (u : VertexFeatureLp) : VertexFeatureLp :=
  (LipschitzWith.id.max_const (0 : ℝ)).compLp (max_self (0 : ℝ)) u

/-- Unapplied definitional equality for `reluLp`. -/
theorem reluLp_def :
    reluLp = (LipschitzWith.id.max_const (0 : ℝ)).compLp (max_self (0 : ℝ)) := by
  rfl

/-- Almost-everywhere pointwise formula `reluLp u t = max (u t) 0` on `[-1, 1]`. -/
theorem coeFn_reluLp (u : VertexFeatureLp) :
    reluLp u =ᵐ[MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)] fun t ↦ max (u t) 0 :=
  (LipschitzWith.id.max_const (0 : ℝ)).coeFn_compLp (max_self (0 : ℝ)) u

/-- `reluLp u` coincides with the Banach-lattice positive part `u ⊔ 0` in `VertexFeatureLp`. -/
theorem reluLp_eq_sup_zero (u : VertexFeatureLp) : reluLp u = u ⊔ 0 := by
  refine MeasureTheory.Lp.ext ?_
  filter_upwards [coeFn_reluLp u, MeasureTheory.Lp.coeFn_sup u 0,
    MeasureTheory.Lp.coeFn_zero ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))] with
    t ht hsup hzero
  rw [ht, hsup, Pi.sup_apply, hzero, Pi.zero_apply]

/-- `reluLp` maps `0` to `0`. -/
@[simp, grind =]
theorem reluLp_zero : reluLp 0 = 0 :=
  (LipschitzWith.id.max_const (0 : ℝ)).compLp_zero (max_self (0 : ℝ))

/-- Every output of `reluLp` is nonnegative in the `L²([-1, 1])` lattice order. -/
theorem reluLp_nonneg (u : VertexFeatureLp) : 0 ≤ reluLp u := by
  rw [reluLp_eq_sup_zero]
  exact le_sup_right

/-- `reluLp` is `1`-Lipschitz in norm on `VertexFeatureLp`. -/
theorem norm_reluLp_sub_le (u w : VertexFeatureLp) : ‖reluLp u - reluLp w‖ ≤ ‖u - w‖ := by
  rw [reluLp_eq_sup_zero, reluLp_eq_sup_zero]
  exact norm_sup_sub_sup_le_norm u w 0

/-- `reluLp` is `1`-Lipschitz as a metric map on `VertexFeatureLp`. -/
theorem lipschitzWith_reluLp : LipschitzWith 1 reluLp := by
  refine LipschitzWith.of_dist_le_mul fun u w ↦ ?_
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using norm_reluLp_sub_le u w

/-- Norm bound `‖reluLp u‖ ≤ ‖u‖` on `VertexFeatureLp`. -/
theorem norm_reluLp_le (u : VertexFeatureLp) : ‖reluLp u‖ ≤ ‖u‖ := by
  simpa only [reluLp_zero, sub_zero] using norm_reluLp_sub_le u 0

/-- Composing an `L`-Lipschitz operator `W` on `VertexFeatureLp` with `reluLp` remains
`L`-Lipschitz. -/
theorem norm_reluLp_comp_sub_le {W : VertexFeatureLp → VertexFeatureLp} {L : ℝ}
    (hW : ∀ x y : VertexFeatureLp, ‖W x - W y‖ ≤ L * ‖x - y‖) (x y : VertexFeatureLp) :
    ‖reluLp (W x) - reluLp (W y)‖ ≤ L * ‖x - y‖ :=
  (norm_reluLp_sub_le (W x) (W y)).trans (hW x y)

/-- Pointwise `L²([-1, 1])` finite maximum `max_{u ∈ s} (a u)` over a finite vertex set `s`,
returning `0` when `s` is empty. -/
noncomputable def finsetMaxLp {V : Type*} (s : Finset V) (a : V → VertexFeatureLp) :
    VertexFeatureLp :=
  if hs : s.Nonempty then s.sup' hs a else 0

/-- Unapplied definitional equality for `finsetMaxLp`. -/
theorem finsetMaxLp_def {V : Type*} (s : Finset V) :
    finsetMaxLp s = fun a : V → VertexFeatureLp ↦
      if hs : s.Nonempty then s.sup' hs a else 0 := by
  rfl

/-- `finsetMaxLp` on the empty vertex set is `0`. -/
@[simp, grind =]
theorem finsetMaxLp_empty {V : Type*} (a : V → VertexFeatureLp) :
    finsetMaxLp (∅ : Finset V) a = 0 := by
  simp [finsetMaxLp_def]

/-- On a nonempty finite set `s`, `finsetMaxLp s a` equals the lattice supremum `s.sup' hs a`. -/
theorem finsetMaxLp_of_nonempty {V : Type*} {s : Finset V} (hs : s.Nonempty)
    (a : V → VertexFeatureLp) : finsetMaxLp s a = s.sup' hs a := by
  simp [finsetMaxLp_def, hs]

/-- `finsetMaxLp` over a singleton `{u}` evaluates to `a u`. -/
@[simp, grind =]
theorem finsetMaxLp_singleton {V : Type*} (u : V) (a : V → VertexFeatureLp) :
    finsetMaxLp ({u} : Finset V) a = a u := by
  rw [finsetMaxLp_of_nonempty (Finset.singleton_nonempty u), Finset.sup'_singleton]

/-- `finsetMaxLp` of the identically zero family is `0`. -/
@[simp]
theorem finsetMaxLp_const_zero {V : Type*} (s : Finset V) :
    finsetMaxLp s (fun _ ↦ (0 : VertexFeatureLp)) = 0 := by
  by_cases hs : s.Nonempty
  · rw [finsetMaxLp_of_nonempty hs]
    exact le_antisymm (Finset.sup'_le hs _ fun _ _ ↦ le_rfl)
      (by obtain ⟨u, hu⟩ := hs; exact Finset.le_sup' (fun _ ↦ (0 : VertexFeatureLp)) hu)
  · simp [finsetMaxLp_def, hs]

/-- Almost-everywhere pointwise representation `finsetMaxLp s a t = max_{u ∈ s} (a u t)` for any
nonempty finite set `s`. -/
theorem coeFn_finsetMaxLp_of_nonempty {V : Type*} {s : Finset V} (hs : s.Nonempty)
    (a : V → VertexFeatureLp) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)),
      finsetMaxLp s a t = s.sup' hs (fun u ↦ a u t) := by
  rw [finsetMaxLp_of_nonempty hs]
  induction hs using Finset.Nonempty.cons_induction with
  | singleton u =>
    exact Filter.Eventually.of_forall fun t ↦ by simp
  | cons u t hut ht ih =>
    filter_upwards [MeasureTheory.Lp.coeFn_sup (a u) (t.sup' ht a), ih] with x hsup hih
    rw [Finset.sup'_cons ht, Finset.sup'_cons ht, hsup, Pi.sup_apply, hih]

private lemma abs_finsetSup'_sub_le {α V : Type*} [AddCommGroup α] [Lattice α]
    [IsOrderedAddMonoid α] {s : Finset V} (hs : s.Nonempty) (a b : V → α) :
    |s.sup' hs a - s.sup' hs b| ≤ s.sup' hs (fun i ↦ |a i - b i|) := by
  have hle : ∀ x y : V → α, s.sup' hs x - s.sup' hs y ≤ s.sup' hs (fun i ↦ |x i - y i|) := by
    intro x y
    rw [sub_le_iff_le_add']
    refine Finset.sup'_le hs _ fun i hi ↦ ?_
    calc
      x i = y i + (x i - y i) := (add_sub_cancel _ _).symm
      _ ≤ s.sup' hs y + |x i - y i| := add_le_add (Finset.le_sup' y hi) (le_abs_self _)
      _ ≤ s.sup' hs y + s.sup' hs (fun j ↦ |x j - y j|) :=
        add_le_add le_rfl (Finset.le_sup' (fun j ↦ |x j - y j|) hi)
  refine sup_le (hle a b) ?_
  rw [neg_sub]
  refine (hle b a).trans ?_
  refine Finset.sup'_le hs _ fun i hi ↦ ?_
  rw [abs_sub_comm]
  exact Finset.le_sup' (fun j ↦ |a j - b j|) hi

/-- In a normed lattice, the norm of a difference of nonempty finite suprema is bounded by the
norm of the finite supremum of pointwise absolute differences. -/
theorem norm_finsetSup'_sub_le_norm_sup'_abs {V : Type*} {s : Finset V} (hs : s.Nonempty)
    (a b : V → VertexFeatureLp) :
    ‖s.sup' hs a - s.sup' hs b‖ ≤ ‖s.sup' hs (fun i ↦ |a i - b i|)‖ := by
  refine norm_le_norm_of_abs_le_abs ?_
  have hnonneg : 0 ≤ s.sup' hs (fun i ↦ |a i - b i|) := by
    obtain ⟨i₀, hi₀⟩ := hs
    exact (abs_nonneg (a i₀ - b i₀)).trans (Finset.le_sup' (fun i ↦ |a i - b i|) hi₀)
  rw [abs_of_nonneg hnonneg]
  exact abs_finsetSup'_sub_le hs a b

/-- The norm of the finite supremum of pointwise absolute differences is bounded by the sum of the
componentwise norms. -/
theorem norm_finsetSup'_abs_le_sum_norm {V : Type*} {s : Finset V} (hs : s.Nonempty)
    (a b : V → VertexFeatureLp) :
    ‖s.sup' hs (fun i ↦ |a i - b i|)‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  have hsup_nonneg : 0 ≤ s.sup' hs (fun i ↦ |a i - b i|) := by
    obtain ⟨i₀, hi₀⟩ := hs
    exact (abs_nonneg (a i₀ - b i₀)).trans (Finset.le_sup' (fun i ↦ |a i - b i|) hi₀)
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, |a i - b i| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hle_sum : s.sup' hs (fun i ↦ |a i - b i|) ≤ ∑ i ∈ s, |a i - b i| :=
    Finset.sup'_le hs _ fun i hi ↦
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (a j - b j)) hi
  have hnorm_le : ‖s.sup' hs (fun i ↦ |a i - b i|)‖ ≤ ‖∑ i ∈ s, |a i - b i|‖ := by
    refine norm_le_norm_of_abs_le_abs ?_
    rw [abs_of_nonneg hsup_nonneg, abs_of_nonneg hsum_nonneg]
    exact hle_sum
  refine hnorm_le.trans ?_
  refine (norm_sum_le s (fun i ↦ |a i - b i|)).trans ?_
  exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ norm_abs_eq_norm (a i - b i))

/-- Subadditivity of `finsetMaxLp` differences in `L²([-1, 1])`:
`‖finsetMaxLp s a - finsetMaxLp s b‖ ≤ ∑ i ∈ s, ‖a i - b i‖`. -/
theorem norm_finsetMaxLp_sub_le_sum_norm {V : Type*} (s : Finset V)
    (a b : V → VertexFeatureLp) :
    ‖finsetMaxLp s a - finsetMaxLp s b‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  by_cases hs : s.Nonempty
  · rw [finsetMaxLp_of_nonempty hs, finsetMaxLp_of_nonempty hs]
    exact (norm_finsetSup'_sub_le_norm_sup'_abs hs a b).trans
      (norm_finsetSup'_abs_le_sum_norm hs a b)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, finsetMaxLp_empty, finsetMaxLp_empty, sub_self,
      norm_zero, Finset.sum_empty]

/-- Norm bound `‖finsetMaxLp s a‖ ≤ ∑ i ∈ s, ‖a i‖` for any finite set `s`. -/
theorem norm_finsetMaxLp_le_sum_norm {V : Type*} (s : Finset V) (a : V → VertexFeatureLp) :
    ‖finsetMaxLp s a‖ ≤ ∑ i ∈ s, ‖a i‖ := by
  simpa only [finsetMaxLp_const_zero, sub_zero] using
    norm_finsetMaxLp_sub_le_sum_norm s a (fun _ ↦ 0)

/-! ### GraphSAGE Max-Pooling Vertex Aggregation and Total GNN Operator -/

section GNNOperator

variable {V : Type*} [Fintype V]

/-- Classical neighborhood `Finset V` of `v` in `Γ`, avoiding decidability assumptions on `V` or
`Γ.Adj` in public operator signatures. -/
private noncomputable def gnnNeighborFinset (Γ : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Γ.neighborFinset v

private lemma mem_gnnNeighborFinset_iff (Γ : SimpleGraph V) (v w : V) :
    w ∈ gnnNeighborFinset Γ v ↔ Γ.Adj v w := by
  classical
  exact Γ.mem_neighborFinset v w

private lemma gnnNeighborFinset_eq_neighborFinset (Γ : SimpleGraph V) (v : V)
    [Fintype (Γ.neighborSet v)] : gnnNeighborFinset Γ v = Γ.neighborFinset v := by
  ext w
  rw [mem_gnnNeighborFinset_iff, Γ.mem_neighborFinset]

private lemma card_gnnNeighborFinset_eq_ncard (Γ : SimpleGraph V) (v : V) :
    (gnnNeighborFinset Γ v).card = (Γ.neighborSet v).ncard := by
  classical
  rw [gnnNeighborFinset_eq_neighborFinset, Γ.card_neighborFinset_eq_degree, Γ.ncard_neighborSet]

/-- GraphSAGE max-pooling aggregation operator `A_v(f)(t) = max_{u ∈ N(v)} R(W(f_u))(t)` at
vertex `v : V`, returning `0` when `v` is isolated. -/
noncomputable def gnnVertexAgg (Γ : SimpleGraph V) (W : VertexFeatureLp → VertexFeatureLp)
    (f : GraphFeatureSpace V) (v : V) : VertexFeatureLp :=
  finsetMaxLp (gnnNeighborFinset Γ v) (fun u ↦ reluLp (W (f u)))

/-- Explicit representation of `gnnVertexAgg` over `Γ.neighborFinset v` whenever
`Fintype (Γ.neighborSet v)` is available (in particular under `[DecidableRel Γ.Adj]`). -/
theorem gnnVertexAgg_eq_neighborFinset (Γ : SimpleGraph V)
    (W : VertexFeatureLp → VertexFeatureLp) (f : GraphFeatureSpace V) (v : V)
    [Fintype (Γ.neighborSet v)] :
    gnnVertexAgg Γ W f v = finsetMaxLp (Γ.neighborFinset v) (fun u ↦ reluLp (W (f u))) := by
  change finsetMaxLp (gnnNeighborFinset Γ v) _ = _
  rw [gnnNeighborFinset_eq_neighborFinset]

/-- At an isolated vertex `v` (`Γ.IsIsolated v`), `gnnVertexAgg` evaluates to `0`. -/
theorem gnnVertexAgg_of_isIsolated (Γ : SimpleGraph V) (W : VertexFeatureLp → VertexFeatureLp)
    (f : GraphFeatureSpace V) {v : V} (hv : Γ.IsIsolated v) :
    gnnVertexAgg Γ W f v = 0 := by
  classical
  rw [gnnVertexAgg_eq_neighborFinset, (Γ.neighborFinset_eq_empty v).mpr hv, finsetMaxLp_empty]

/-- Almost-everywhere pointwise formula `A_v(f)(t) = max_{u ∈ N(v)} max(W(f_u)(t), 0)` at any
non-isolated vertex `v`. -/
theorem coeFn_gnnVertexAgg_of_nonempty (Γ : SimpleGraph V)
    (W : VertexFeatureLp → VertexFeatureLp) (f : GraphFeatureSpace V) (v : V)
    [Fintype (Γ.neighborSet v)] (hv : (Γ.neighborFinset v).Nonempty) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)),
      gnnVertexAgg Γ W f v t =
        (Γ.neighborFinset v).sup' hv (fun u ↦ max (W (f u) t) 0) := by
  rw [gnnVertexAgg_eq_neighborFinset]
  have hae_all :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)),
        ∀ u ∈ Γ.neighborFinset v, reluLp (W (f u)) t = max (W (f u) t) 0 :=
    (Filter.eventually_all_finset (Γ.neighborFinset v)).mpr fun u _ ↦ coeFn_reluLp (W (f u))
  filter_upwards [coeFn_finsetMaxLp_of_nonempty hv (fun u ↦ reluLp (W (f u))), hae_all] with
    t hmax hpt
  rw [hmax]
  exact Finset.sup'_congr hv rfl fun u hu ↦ hpt u hu

/-- Vertex-level Lipschitz estimate
`‖A_v(f) - A_v(g)‖ ≤ ∑ u ∈ Γ.neighborFinset v, L * ‖f u - g u‖` when `W` is `L`-Lipschitz. -/
theorem norm_gnnVertexAgg_sub_le {Γ : SimpleGraph V} {W : VertexFeatureLp → VertexFeatureLp}
    {L : ℝ} (hW : ∀ x y : VertexFeatureLp, ‖W x - W y‖ ≤ L * ‖x - y‖)
    (f g : GraphFeatureSpace V) (v : V) [Fintype (Γ.neighborSet v)] :
    ‖gnnVertexAgg Γ W f v - gnnVertexAgg Γ W g v‖ ≤
      ∑ u ∈ Γ.neighborFinset v, L * ‖f u - g u‖ := by
  rw [gnnVertexAgg_eq_neighborFinset, gnnVertexAgg_eq_neighborFinset]
  refine (norm_finsetMaxLp_sub_le_sum_norm (Γ.neighborFinset v) _ _).trans ?_
  exact Finset.sum_le_sum fun u _ ↦ norm_reluLp_comp_sub_le hW (f u) (g u)

/-- Total GNN message-passing operator `T : GraphFeatureSpace V → GraphFeatureSpace V` acting
coordinatewise by `v ↦ A_v(f)`. -/
noncomputable def gnnOperator (Γ : SimpleGraph V) (W : VertexFeatureLp → VertexFeatureLp)
    (f : GraphFeatureSpace V) : GraphFeatureSpace V :=
  WithLp.toLp 1 (fun v ↦ gnnVertexAgg Γ W f v)

/-- Unapplied definitional equality for `gnnOperator`. -/
theorem gnnOperator_def (Γ : SimpleGraph V) (W : VertexFeatureLp → VertexFeatureLp) :
    gnnOperator Γ W = fun f ↦ WithLp.toLp 1 (fun v ↦ gnnVertexAgg Γ W f v) := by
  rfl

/-- Evaluation of `gnnOperator` at vertex `v` gives `gnnVertexAgg Γ W f v`. -/
@[simp, grind =]
theorem gnnOperator_apply (Γ : SimpleGraph V) (W : VertexFeatureLp → VertexFeatureLp)
    (f : GraphFeatureSpace V) (v : V) :
    gnnOperator Γ W f v = gnnVertexAgg Γ W f v := by
  rfl

/-- Direct-sum decomposition `T(f) = ∑ v, ι_v (A_v(f))` of `gnnOperator` into vertex embeddings
`PiLp.single 1 v`. -/
theorem gnnOperator_eq_sum_single [DecidableEq V] (Γ : SimpleGraph V)
    (W : VertexFeatureLp → VertexFeatureLp) (f : GraphFeatureSpace V) :
    gnnOperator Γ W f = ∑ v : V, PiLp.single 1 v (gnnVertexAgg Γ W f v) := by
  refine PiLp.ext fun w ↦ ?_
  rw [gnnOperator_apply]
  have hsum :
      (∑ v : V, (PiLp.single 1 v (gnnVertexAgg Γ W f v) : GraphFeatureSpace V)) w =
        ∑ v : V, (PiLp.single 1 v (gnnVertexAgg Γ W f v) : GraphFeatureSpace V) w := by
    let projW : GraphFeatureSpace V →ₗ[ℝ] VertexFeatureLp :=
      PiLp.projₗ (𝕜 := ℝ) 1 (fun _ : V ↦ VertexFeatureLp) w
    exact map_sum projW _ Finset.univ
  rw [hsum, Finset.sum_eq_single w]
  · exact (PiLp.single_eq_same (β := fun _ : V ↦ VertexFeatureLp) 1 w _).symm
  · intro v _ hvw
    exact PiLp.single_eq_of_ne (β := fun _ : V ↦ VertexFeatureLp) (p := 1) hvw.symm _
  · intro hw
    exact absurd (Finset.mem_univ w) hw

/-- On the edgeless graph `⊥ : SimpleGraph V`, every vertex is isolated and `gnnOperator` is
identically `0`. -/
@[simp]
theorem gnnOperator_bot (W : VertexFeatureLp → VertexFeatureLp) (f : GraphFeatureSpace V) :
    gnnOperator (⊥ : SimpleGraph V) W f = 0 := by
  refine PiLp.ext fun v ↦ ?_
  rw [gnnOperator_apply, PiLp.zero_apply]
  exact gnnVertexAgg_of_isIsolated ⊥ W f (by simp [SimpleGraph.IsIsolated])

/-- Direct-sum norm decomposition
`‖T(f) - T(g)‖ = ∑ v : V, ‖A_v(f) - A_v(g)‖` on `GraphFeatureSpace V`. -/
theorem norm_gnnOperator_sub_eq_sum (Γ : SimpleGraph V) (W : VertexFeatureLp → VertexFeatureLp)
    (f g : GraphFeatureSpace V) :
    ‖gnnOperator Γ W f - gnnOperator Γ W g‖ =
      ∑ v : V, ‖gnnVertexAgg Γ W f v - gnnVertexAgg Γ W g v‖ := by
  rw [graphFeatureSpace_norm_eq]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [PiLp.sub_apply, gnnOperator_apply, gnnOperator_apply]

/-! ### Graph Support Polynomial and Lipschitz-Polynomial Inequality -/

/-- Graph-determined homogeneous linear polynomial
`P_Γ(z) = ∑_{u : V} deg_Γ(u) z_u ∈ MvPolynomial V ℤ` governing the Lipschitz propagation of
`gnnOperator` across `Γ`. -/
noncomputable def gnnSupportPoly (Γ : SimpleGraph V) : MvPolynomial V ℤ :=
  ∑ u : V, ((Γ.neighborSet u).ncard : ℤ) • MvPolynomial.X u

/-- Unapplied definitional equality for `gnnSupportPoly`. -/
theorem gnnSupportPoly_def (Γ : SimpleGraph V) :
    gnnSupportPoly Γ = ∑ u : V, ((Γ.neighborSet u).ncard : ℤ) • MvPolynomial.X u := by
  rfl

/-- Representation of `gnnSupportPoly Γ` directly in terms of `Γ.degree u` when
`[DecidableRel Γ.Adj]` is available. -/
theorem gnnSupportPoly_eq_sum_degree (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    gnnSupportPoly Γ = ∑ u : V, (Γ.degree u : ℤ) • MvPolynomial.X u := by
  rw [gnnSupportPoly_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Γ.ncard_neighborSet]

/-- On the edgeless graph `⊥ : SimpleGraph V`, `gnnSupportPoly` is the zero polynomial. -/
@[simp]
theorem gnnSupportPoly_bot : gnnSupportPoly (⊥ : SimpleGraph V) = 0 := by
  rw [gnnSupportPoly_def]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hset : (⊥ : SimpleGraph V).neighborSet u = ∅ := by
    ext w
    simp
  rw [hset, Set.ncard_empty, Nat.cast_zero, zero_smul]

/-- Coefficient of the linear monomial `X w` in `gnnSupportPoly Γ` equals `(Γ.neighborSet w).ncard`
(i.e. the degree of vertex `w` in `Γ`). -/
theorem coeff_gnnSupportPoly_single (Γ : SimpleGraph V) (w : V) :
    (gnnSupportPoly Γ).coeff (Finsupp.single w 1) =
      ((Γ.neighborSet w).ncard : ℤ) := by
  classical
  rw [gnnSupportPoly_def, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single w]
  · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X_same, smul_eq_mul, mul_one]
  · intro u _ huw
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X, smul_eq_mul]
    have hne : Finsupp.single u 1 ≠ Finsupp.single w 1 := fun heq ↦
      huw (Finsupp.single_left_inj one_ne_zero |>.mp heq)
    simp only [hne, ↓reduceIte, mul_zero]
  · intro hw
    exact absurd (Finset.mem_univ w) hw

/-- Every coefficient of `gnnSupportPoly Γ` in `ℤ` is nonnegative. -/
theorem gnnSupportPoly_coeff_nonneg (Γ : SimpleGraph V) (m : V →₀ ℕ) :
    0 ≤ (gnnSupportPoly Γ).coeff m := by
  classical
  rw [gnnSupportPoly_def, MvPolynomial.coeff_sum]
  refine Finset.sum_nonneg fun u _ ↦ ?_
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X, smul_eq_mul]
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) zero_le_one
  · rw [mul_zero]

/-- `gnnSupportPoly Γ` has total degree at most `1`. -/
theorem gnnSupportPoly_totalDegree_le_one (Γ : SimpleGraph V) :
    (gnnSupportPoly Γ).totalDegree ≤ 1 := by
  rw [gnnSupportPoly_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun u _ ↦ ?_
  exact (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X u).le

/-- `gnnSupportPoly Γ` has exact total degree `1` if and only if `Γ` has at least one edge
(`Γ ≠ ⊥`). -/
theorem gnnSupportPoly_totalDegree_eq_one_iff (Γ : SimpleGraph V) :
    (gnnSupportPoly Γ).totalDegree = 1 ↔ Γ ≠ ⊥ := by
  constructor
  · intro hdeg hbot
    rw [hbot, gnnSupportPoly_bot, MvPolynomial.totalDegree_zero] at hdeg
    exact zero_ne_one hdeg
  · intro hne
    refine le_antisymm (gnnSupportPoly_totalDegree_le_one Γ) ?_
    have hex : ∃ u w : V, Γ.Adj u w := by
      by_contra! hall
      apply hne
      ext u w
      simp [hall u w]
    obtain ⟨u, w, hadj⟩ := hex
    have hmem_supp : Finsupp.single u 1 ∈ (gnnSupportPoly Γ).support := by
      rw [MvPolynomial.mem_support_iff, coeff_gnnSupportPoly_single]
      have hpos : 0 < (Γ.neighborSet u).ncard := by
        classical
        rw [Γ.ncard_neighborSet, Γ.degree_pos_iff_exists_adj]
        exact ⟨w, hadj⟩
      exact Int.natCast_ne_zero.mpr hpos.ne'
    have hle := MvPolynomial.le_totalDegree hmem_supp
    have hsum : (Finsupp.single u 1).sum (fun (_ : V) (e : ℕ) ↦ e) = 1 :=
      Finsupp.sum_single_index rfl
    omega

/-- Real evaluation of `gnnSupportPoly Γ` at `z : V → ℝ` equals
`∑ u : V, ((Γ.neighborSet u).ncard : ℝ) * z u`. -/
theorem eval₂_gnnSupportPoly (Γ : SimpleGraph V) (z : V → ℝ) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) z (gnnSupportPoly Γ) =
      ∑ u : V, ((Γ.neighborSet u).ncard : ℝ) * z u := by
  change MvPolynomial.eval₂Hom (Int.castRingHom ℝ) z (gnnSupportPoly Γ) = _
  rw [gnnSupportPoly_def, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsmul :
      (((Γ.neighborSet u).ncard : ℤ) • MvPolynomial.X u : MvPolynomial V ℤ) =
        MvPolynomial.C ((Γ.neighborSet u).ncard : ℤ) * MvPolynomial.X u := by
    rw [MvPolynomial.smul_eq_C_mul]
  rw [hsmul, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Int.coe_castRingHom]
  dsimp only
  rw [Int.cast_natCast]

private lemma sum_neighborFinset_eq_sum_ncard (Γ : SimpleGraph V) (z : V → ℝ) :
    (∑ v : V, ∑ u ∈ gnnNeighborFinset Γ v, z u) =
      ∑ u : V, ((Γ.neighborSet u).ncard : ℝ) * z u := by
  classical
  calc
    (∑ v : V, ∑ u ∈ gnnNeighborFinset Γ v, z u) =
        ∑ v : V, ∑ u : V, if Γ.Adj v u then z u else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u
      simp [mem_gnnNeighborFinset_iff]
    _ = ∑ u : V, ∑ v : V, if Γ.Adj u v then z u else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Γ.adj_comm]
    _ = ∑ u : V, ∑ _v ∈ gnnNeighborFinset Γ u, z u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v
      simp [mem_gnnNeighborFinset_iff]
    _ = ∑ u : V, ((Γ.neighborSet u).ncard : ℝ) * z u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul, card_gnnNeighborFinset_eq_ncard]

/-- Polynomial Lipschitz bound for the GNN operator: if `W` is `L`-Lipschitz on
`VertexFeatureLp`, then `‖T(f) - T(g)‖ ≤ L * P_Γ(‖f_u - g_u‖_{u : V})`, where `P_Γ` equals
`gnnSupportPoly Γ` and depends solely on the graph `Γ`. -/
theorem lemma_gnn_poly {Γ : SimpleGraph V} {W : VertexFeatureLp → VertexFeatureLp} {L : ℝ}
    (hW : ∀ x y : VertexFeatureLp, ‖W x - W y‖ ≤ L * ‖x - y‖)
    (f g : GraphFeatureSpace V) :
    ‖gnnOperator Γ W f - gnnOperator Γ W g‖ ≤
      L * MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun u : V ↦ ‖f u - g u‖)
        (gnnSupportPoly Γ) := by
  classical
  calc
    ‖gnnOperator Γ W f - gnnOperator Γ W g‖ =
        ∑ v : V, ‖gnnVertexAgg Γ W f v - gnnVertexAgg Γ W g v‖ :=
      norm_gnnOperator_sub_eq_sum Γ W f g
    _ ≤ ∑ v : V, ∑ u ∈ gnnNeighborFinset Γ v, L * ‖f u - g u‖ := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [gnnNeighborFinset_eq_neighborFinset]
      exact norm_gnnVertexAgg_sub_le hW f g v
    _ = ∑ u : V, ((Γ.neighborSet u).ncard : ℝ) * (L * ‖f u - g u‖) :=
      sum_neighborFinset_eq_sum_ncard Γ (fun u ↦ L * ‖f u - g u‖)
    _ = L * ∑ u : V, ((Γ.neighborSet u).ncard : ℝ) * ‖f u - g u‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    _ = L * MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun u : V ↦ ‖f u - g u‖)
          (gnnSupportPoly Γ) := by
      rw [eval₂_gnnSupportPoly]

/-- Existential formulation of the graph-polynomial Lipschitz bound, quantifying `P` purely as a
function of `Γ` (independent of `W`, `L`, `f`, and `g`), with exact total degree `1` on any
nonempty vertex set `V`. -/
theorem exists_gnn_poly [Nonempty V] (Γ : SimpleGraph V) :
    ∃ P : MvPolynomial V ℤ,
      P.totalDegree = 1 ∧
      (∀ m : V →₀ ℕ, 0 ≤ P.coeff m) ∧
      ∀ (W : VertexFeatureLp → VertexFeatureLp) (L : ℝ),
        (∀ x y : VertexFeatureLp, ‖W x - W y‖ ≤ L * ‖x - y‖) →
        ∀ f g : GraphFeatureSpace V,
          ‖gnnOperator Γ W f - gnnOperator Γ W g‖ ≤
            L * MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun u : V ↦ ‖f u - g u‖) P := by
  classical
  by_cases hbot : Γ = ⊥
  · subst hbot
    let v₀ : V := Classical.arbitrary V
    refine ⟨MvPolynomial.X v₀, MvPolynomial.totalDegree_X v₀, fun m ↦ ?_,
      fun W L hW f g ↦ ?_⟩
    · rw [MvPolynomial.coeff_X]
      split_ifs <;> norm_num
    · have hL : 0 ≤ L := lip_const_nonneg_of_vertexFeatureLp hW
      rw [gnnOperator_bot, gnnOperator_bot, sub_self, norm_zero, MvPolynomial.eval₂_X]
      exact mul_nonneg hL (norm_nonneg _)
  · exact ⟨gnnSupportPoly Γ, (gnnSupportPoly_totalDegree_eq_one_iff Γ).mpr hbot,
      gnnSupportPoly_coeff_nonneg Γ, fun W L hW f g ↦ lemma_gnn_poly hW f g⟩

/-! ### Contraction Bound, Fixed-Point Solvability, and PIGN Convergence -/

/-- Maximum linear coefficient `α := max_{u : V} α_u` of `gnnSupportPoly Γ` as a real scalar
(equal to the maximum vertex degree of `Γ`, and `0` when `V` is empty). -/
noncomputable def gnnMaxCoeff (Γ : SimpleGraph V) : ℝ :=
  ((Finset.univ.sup fun u : V ↦ (Γ.neighborSet u).ncard) : ℕ)

/-- Unapplied definitional equality for `gnnMaxCoeff`. -/
theorem gnnMaxCoeff_def (Γ : SimpleGraph V) :
    gnnMaxCoeff Γ = (((Finset.univ.sup fun u : V ↦ (Γ.neighborSet u).ncard) : ℕ) : ℝ) := by
  rfl

/-- `gnnMaxCoeff Γ` is always nonnegative. -/
theorem gnnMaxCoeff_nonneg (Γ : SimpleGraph V) : 0 ≤ gnnMaxCoeff Γ :=
  Nat.cast_nonneg _

/-- Every vertex neighborhood cardinality is bounded above by `gnnMaxCoeff Γ`. -/
theorem ncard_neighborSet_le_gnnMaxCoeff (Γ : SimpleGraph V) (u : V) :
    ((Γ.neighborSet u).ncard : ℝ) ≤ gnnMaxCoeff Γ := by
  rw [gnnMaxCoeff_def]
  exact_mod_cast Finset.le_sup (f := fun w : V ↦ (Γ.neighborSet w).ncard) (Finset.mem_univ u)

/-- Every linear monomial coefficient `α_u` of `gnnSupportPoly Γ` is bounded above by
`gnnMaxCoeff Γ`. -/
theorem coeff_gnnSupportPoly_single_le_gnnMaxCoeff (Γ : SimpleGraph V) (u : V) :
    ((gnnSupportPoly Γ).coeff (Finsupp.single u 1) : ℝ) ≤ gnnMaxCoeff Γ := by
  rw [coeff_gnnSupportPoly_single, Int.cast_natCast]
  exact ncard_neighborSet_le_gnnMaxCoeff Γ u

/-- When `[DecidableRel Γ.Adj]` is available, `gnnMaxCoeff Γ` coincides with `(Γ.maxDegree : ℝ)`. -/
theorem gnnMaxCoeff_eq_maxDegree (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    gnnMaxCoeff Γ = (Γ.maxDegree : ℝ) := by
  rw [gnnMaxCoeff_def]
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun u _ ↦ ?_
    rw [Γ.ncard_neighborSet]
    exact Γ.degree_le_maxDegree u
  · refine Γ.maxDegree_le_of_forall_degree_le _ fun u ↦ ?_
    rw [← Γ.ncard_neighborSet]
    exact Finset.le_sup (f := fun w : V ↦ (Γ.neighborSet w).ncard) (Finset.mem_univ u)

/-- On the edgeless graph `⊥ : SimpleGraph V`, `gnnMaxCoeff` equals `0`. -/
@[simp]
theorem gnnMaxCoeff_bot : gnnMaxCoeff (⊥ : SimpleGraph V) = 0 := by
  classical
  rw [gnnMaxCoeff_eq_maxDegree, SimpleGraph.maxDegree_bot_eq_zero, Nat.cast_zero]

/-- Global `ℓ¹` direct-sum Lipschitz bound
`‖T(f) - T(g)‖ ≤ (L * gnnMaxCoeff Γ) * ‖f - g‖` on `GraphFeatureSpace V`. -/
theorem norm_gnnOperator_sub_le {Γ : SimpleGraph V} {W : VertexFeatureLp → VertexFeatureLp}
    {L : ℝ} (hW : ∀ x y : VertexFeatureLp, ‖W x - W y‖ ≤ L * ‖x - y‖)
    (f g : GraphFeatureSpace V) :
    ‖gnnOperator Γ W f - gnnOperator Γ W g‖ ≤ (L * gnnMaxCoeff Γ) * ‖f - g‖ := by
  have hL : 0 ≤ L := lip_const_nonneg_of_vertexFeatureLp hW
  calc
    ‖gnnOperator Γ W f - gnnOperator Γ W g‖ ≤
        L * MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun u : V ↦ ‖f u - g u‖)
          (gnnSupportPoly Γ) :=
      lemma_gnn_poly hW f g
    _ = L * ∑ u : V, ((Γ.neighborSet u).ncard : ℝ) * ‖f u - g u‖ := by
      rw [eval₂_gnnSupportPoly]
    _ ≤ L * ∑ u : V, gnnMaxCoeff Γ * ‖f u - g u‖ := by
      refine mul_le_mul_of_nonneg_left ?_ hL
      refine Finset.sum_le_sum fun u _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (ncard_neighborSet_le_gnnMaxCoeff Γ u) (norm_nonneg _)
    _ = (L * gnnMaxCoeff Γ) * ∑ u : V, ‖(f - g) u‖ := by
      rw [← Finset.mul_sum, mul_assoc]
      have hcongr : (∑ u : V, ‖f u - g u‖) = ∑ u : V, ‖(f - g) u‖ :=
        Finset.sum_congr rfl fun u _ ↦ by rw [PiLp.sub_apply]
      rw [hcongr]
    _ = (L * gnnMaxCoeff Γ) * ‖f - g‖ := by
      rw [graphFeatureSpace_norm_eq]

/-- Convergence and unique solvability of GNN fixed-point iterations on `GraphFeatureSpace V`:
if `W` is `L`-Lipschitz on `VertexFeatureLp` and `L * gnnMaxCoeff Γ < 1`, then `gnnOperator Γ W`
is `(L * gnnMaxCoeff Γ)`-contractive, the fixed-point equation `T(y) + f = y` admits a unique
solution `y` for every `f : GraphFeatureSpace V`, standard Picard iterates `y₀ = f`,
`y_{n+1} = T(y_n) + f` converge to `y`, and PIGN smoothed message-passing iterates
`dampedPicardIterate` converge to `y` for every smoothing factor `0 ≤ beta < 1`. -/
theorem theorem_gnn_iteration_convergence {Γ : SimpleGraph V}
    {W : VertexFeatureLp → VertexFeatureLp} {L : ℝ}
    (hW : ∀ x y : VertexFeatureLp, ‖W x - W y‖ ≤ L * ‖x - y‖)
    (hLα : L * gnnMaxCoeff Γ < 1) :
    (∀ f g : GraphFeatureSpace V,
      ‖gnnOperator Γ W f - gnnOperator Γ W g‖ ≤ (L * gnnMaxCoeff Γ) * ‖f - g‖) ∧
    (∀ f : GraphFeatureSpace V,
      (∃! y : GraphFeatureSpace V, IsOperatorEqnSolution (gnnOperator Γ W) 1 f y) ∧
      (∀ y : GraphFeatureSpace V, IsOperatorEqnSolution (gnnOperator Γ W) 1 f y →
        Tendsto (picardIterate (gnnOperator Γ W) 1 f) atTop (𝓝 y)) ∧
      (∀ (beta : ℝ), 0 ≤ beta → beta < 1 →
        ∀ y : GraphFeatureSpace V, IsOperatorEqnSolution (gnnOperator Γ W) 1 f y →
          Tendsto (dampedPicardIterate (gnnOperator Γ W) 1 beta f) atTop (𝓝 y))) := by
  have hL : 0 ≤ L := lip_const_nonneg_of_vertexFeatureLp hW
  have hk : 0 ≤ L * gnnMaxCoeff Γ := mul_nonneg hL (gnnMaxCoeff_nonneg Γ)
  have hlam : |(1 : ℝ)| * (L * gnnMaxCoeff Γ) < 1 := by
    simpa only [abs_one, one_mul] using hLα
  have hlip : ∀ f g : GraphFeatureSpace V,
      ‖gnnOperator Γ W f - gnnOperator Γ W g‖ ≤ (L * gnnMaxCoeff Γ) * ‖f - g‖ :=
    norm_gnnOperator_sub_le hW
  refine ⟨hlip, fun f ↦ ?_⟩
  have hex := corollary_existence hk hlip hlam f
  refine ⟨hex.1, hex.2, fun beta hbeta_nonneg hbeta_lt y hy ↦ ?_⟩
  exact (dampedPicardIterate_converges hk hlip hbeta_nonneg hbeta_lt hlam f).2 y hy

/-- Uniform-in-`f` Picard residual threshold for `gnnOperator`: when `W` is `L`-Lipschitz with
`L * gnnMaxCoeff Γ < 1` and uniformly norm-bounded (`∃ M, ∀ x, ‖W x‖ ≤ M`), the iteration index
`ν` achieving `‖T(y_n) + f - y_n‖ < ε` can be chosen independently of the input features `f`. -/
theorem corollary_gnn_uniform_convergence {Γ : SimpleGraph V}
    {W : VertexFeatureLp → VertexFeatureLp} {L ε : ℝ} (hε : 0 < ε)
    (hW : ∀ x y : VertexFeatureLp, ‖W x - W y‖ ≤ L * ‖x - y‖)
    (hW_bdd : ∃ M : ℝ, ∀ x : VertexFeatureLp, ‖W x‖ ≤ M)
    (hLα : L * gnnMaxCoeff Γ < 1) :
    ∃ ν : ℕ, ∀ (f : GraphFeatureSpace V) (n : ℕ), ν ≤ n →
      ‖(1 : ℝ) • gnnOperator Γ W (picardIterate (gnnOperator Γ W) 1 f n) + f -
        picardIterate (gnnOperator Γ W) 1 f n‖ < ε := by
  obtain ⟨M, hM⟩ := hW_bdd
  have hL : 0 ≤ L := lip_const_nonneg_of_vertexFeatureLp hW
  have hk : 0 ≤ L * gnnMaxCoeff Γ := mul_nonneg hL (gnnMaxCoeff_nonneg Γ)
  have hlam : |(1 : ℝ)| * (L * gnnMaxCoeff Γ) < 1 := by
    simpa only [abs_one, one_mul] using hLα
  have hT_bdd : ∃ B : ℝ, ∀ f : GraphFeatureSpace V, ‖gnnOperator Γ W f‖ ≤ B := by
    refine ⟨∑ v : V, ((Γ.neighborSet v).ncard : ℝ) * M, fun f ↦ ?_⟩
    rw [graphFeatureSpace_norm_eq]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [gnnOperator_apply]
    have hmax := norm_finsetMaxLp_le_sum_norm (gnnNeighborFinset Γ v)
      (fun u ↦ reluLp (W (f u)))
    refine hmax.trans ?_
    calc
      (∑ u ∈ gnnNeighborFinset Γ v, ‖reluLp (W (f u))‖) ≤
          ∑ _u ∈ gnnNeighborFinset Γ v, M :=
        Finset.sum_le_sum fun u _ ↦ (norm_reluLp_le _).trans (hM (f u))
      _ = ((Γ.neighborSet v).ncard : ℝ) * M := by
        rw [Finset.sum_const, nsmul_eq_mul, card_gnnNeighborFinset_eq_ncard]
  exact corollary_uniform hε hk (norm_gnnOperator_sub_le hW) hT_bdd hlam

/-! ### `ℓ²` Hilbert Direct-Sum Counterpart (`GraphFeatureHilbertSpace V`) -/

/-- Total GNN message-passing operator realized on the `ℓ²` Hilbert direct sum
`GraphFeatureHilbertSpace V = PiLp 2 (fun _ : V ↦ VertexFeatureLp)`. -/
noncomputable def gnnHilbertOperator (Γ : SimpleGraph V)
    (W : VertexFeatureLp → VertexFeatureLp) (f : GraphFeatureHilbertSpace V) :
    GraphFeatureHilbertSpace V :=
  WithLp.toLp 2 (fun v ↦ gnnVertexAgg Γ W (WithLp.toLp 1 fun u ↦ f u) v)

/-- Unapplied definitional equality for `gnnHilbertOperator`. -/
theorem gnnHilbertOperator_def (Γ : SimpleGraph V) (W : VertexFeatureLp → VertexFeatureLp) :
    gnnHilbertOperator Γ W = fun f ↦
      WithLp.toLp 2 (fun v ↦ gnnVertexAgg Γ W (WithLp.toLp 1 fun u ↦ f u) v) := by
  rfl

/-- Coordinatewise agreement between `gnnHilbertOperator` and `gnnVertexAgg`. -/
@[simp, grind =]
theorem gnnHilbertOperator_apply (Γ : SimpleGraph V) (W : VertexFeatureLp → VertexFeatureLp)
    (f : GraphFeatureHilbertSpace V) (v : V) :
    gnnHilbertOperator Γ W f v =
      gnnVertexAgg Γ W (WithLp.toLp 1 (fun u ↦ f u)) v := by
  rfl

/-- Cauchy–Schwarz `ℓ²` Hilbert direct-sum Lipschitz bound: under the same condition
`∀ x y, ‖W x - W y‖ ≤ L * ‖x - y‖`, `gnnHilbertOperator Γ W` is `(L * gnnMaxCoeff Γ)`-Lipschitz
on `GraphFeatureHilbertSpace V`. -/
theorem norm_gnnHilbertOperator_sub_le {Γ : SimpleGraph V}
    {W : VertexFeatureLp → VertexFeatureLp} {L : ℝ}
    (hW : ∀ x y : VertexFeatureLp, ‖W x - W y‖ ≤ L * ‖x - y‖)
    (f g : GraphFeatureHilbertSpace V) :
    ‖gnnHilbertOperator Γ W f - gnnHilbertOperator Γ W g‖ ≤
      (L * gnnMaxCoeff Γ) * ‖f - g‖ := by
  classical
  have hL : 0 ≤ L := lip_const_nonneg_of_vertexFeatureLp hW
  have hα : 0 ≤ gnnMaxCoeff Γ := gnnMaxCoeff_nonneg Γ
  have hrhs_nonneg : 0 ≤ (L * gnnMaxCoeff Γ) * ‖f - g‖ :=
    mul_nonneg (mul_nonneg hL hα) (norm_nonneg _)
  suffices hsq :
      ‖gnnHilbertOperator Γ W f - gnnHilbertOperator Γ W g‖ ^ 2 ≤
        ((L * gnnMaxCoeff Γ) * ‖f - g‖) ^ 2 by
    exact le_of_sq_le_sq hsq hrhs_nonneg
  rw [graphFeatureHilbertSpace_norm_sq_eq]
  have hv_sq : ∀ v : V,
      ‖(gnnHilbertOperator Γ W f - gnnHilbertOperator Γ W g) v‖ ^ 2 ≤
        L ^ 2 * gnnMaxCoeff Γ * ∑ u ∈ gnnNeighborFinset Γ v, ‖f u - g u‖ ^ 2 := by
    intro v
    rw [PiLp.sub_apply, gnnHilbertOperator_apply, gnnHilbertOperator_apply]
    have hv_le :
        ‖gnnVertexAgg Γ W (WithLp.toLp 1 fun u ↦ f u) v -
            gnnVertexAgg Γ W (WithLp.toLp 1 fun u ↦ g u) v‖ ≤
          L * ∑ u ∈ gnnNeighborFinset Γ v, 1 * ‖f u - g u‖ := by
      have h1 := norm_gnnVertexAgg_sub_le (Γ := Γ) hW (WithLp.toLp 1 fun u ↦ f u)
        (WithLp.toLp 1 fun u ↦ g u) v
      rw [← gnnNeighborFinset_eq_neighborFinset, ← Finset.mul_sum] at h1
      simpa only [one_mul] using h1
    have hsq1 :
        ‖gnnVertexAgg Γ W (WithLp.toLp 1 fun u ↦ f u) v -
            gnnVertexAgg Γ W (WithLp.toLp 1 fun u ↦ g u) v‖ ^ 2 ≤
          L ^ 2 * (∑ u ∈ gnnNeighborFinset Γ v, 1 * ‖f u - g u‖) ^ 2 := by
      calc
        _ ≤ (L * ∑ u ∈ gnnNeighborFinset Γ v, 1 * ‖f u - g u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hv_le 2
        _ = L ^ 2 * (∑ u ∈ gnnNeighborFinset Γ v, 1 * ‖f u - g u‖) ^ 2 := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (gnnNeighborFinset Γ v)
      (fun _ : V ↦ (1 : ℝ)) (fun u : V ↦ ‖f u - g u‖)
    have hcard :
        (∑ _u ∈ gnnNeighborFinset Γ v, (1 : ℝ) ^ 2) ≤ gnnMaxCoeff Γ := by
      rw [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, card_gnnNeighborFinset_eq_ncard]
      exact ncard_neighborSet_le_gnnMaxCoeff Γ v
    calc
      _ ≤ L ^ 2 * (∑ u ∈ gnnNeighborFinset Γ v, 1 * ‖f u - g u‖) ^ 2 := hsq1
      _ ≤ L ^ 2 * ((∑ _u ∈ gnnNeighborFinset Γ v, (1 : ℝ) ^ 2) *
            ∑ u ∈ gnnNeighborFinset Γ v, ‖f u - g u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg L)
      _ ≤ L ^ 2 * (gnnMaxCoeff Γ * ∑ u ∈ gnnNeighborFinset Γ v, ‖f u - g u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          (sq_nonneg L)
      _ = L ^ 2 * gnnMaxCoeff Γ * ∑ u ∈ gnnNeighborFinset Γ v, ‖f u - g u‖ ^ 2 := by ring
  calc
    (∑ v : V, ‖(gnnHilbertOperator Γ W f - gnnHilbertOperator Γ W g) v‖ ^ 2) ≤
        ∑ v : V, L ^ 2 * gnnMaxCoeff Γ * ∑ u ∈ gnnNeighborFinset Γ v, ‖f u - g u‖ ^ 2 :=
      Finset.sum_le_sum fun v _ ↦ hv_sq v
    _ = L ^ 2 * gnnMaxCoeff Γ * ∑ v : V, ∑ u ∈ gnnNeighborFinset Γ v, ‖f u - g u‖ ^ 2 := by
      rw [Finset.mul_sum]
    _ = L ^ 2 * gnnMaxCoeff Γ * ∑ u : V, ((Γ.neighborSet u).ncard : ℝ) * ‖f u - g u‖ ^ 2 := by
      rw [sum_neighborFinset_eq_sum_ncard]
    _ ≤ L ^ 2 * gnnMaxCoeff Γ * ∑ u : V, gnnMaxCoeff Γ * ‖f u - g u‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg L) hα)
      refine Finset.sum_le_sum fun u _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (ncard_neighborSet_le_gnnMaxCoeff Γ u) (sq_nonneg _)
    _ = (L * gnnMaxCoeff Γ) ^ 2 * ∑ u : V, ‖(f - g) u‖ ^ 2 := by
      rw [← Finset.mul_sum]
      have hcongr : (∑ u : V, ‖f u - g u‖ ^ 2) = ∑ u : V, ‖(f - g) u‖ ^ 2 :=
        Finset.sum_congr rfl fun u _ ↦ by rw [PiLp.sub_apply]
      rw [hcongr]
      ring
    _ = ((L * gnnMaxCoeff Γ) * ‖f - g‖) ^ 2 := by
      rw [mul_pow, mul_pow, graphFeatureHilbertSpace_norm_sq_eq]
      ring

/-- Hilbert-space GNN convergence theorem on `GraphFeatureHilbertSpace V`: when `W` is
`L`-Lipschitz and `L * gnnMaxCoeff Γ < 1`, `T(y) + f = y` admits a unique solution in the `ℓ²`
Hilbert direct sum `⨁_{v : V} L²([-1, 1])`, and both standard Picard and PIGN damped Picard
iterations converge to that solution. -/
theorem theorem_gnn_hilbert_iteration_convergence {Γ : SimpleGraph V}
    {W : VertexFeatureLp → VertexFeatureLp} {L : ℝ}
    (hW : ∀ x y : VertexFeatureLp, ‖W x - W y‖ ≤ L * ‖x - y‖)
    (hLα : L * gnnMaxCoeff Γ < 1) (f : GraphFeatureHilbertSpace V) :
    (∃! y : GraphFeatureHilbertSpace V, IsOperatorEqnSolution (gnnHilbertOperator Γ W) 1 f y) ∧
    (∀ y : GraphFeatureHilbertSpace V, IsOperatorEqnSolution (gnnHilbertOperator Γ W) 1 f y →
      Tendsto (picardIterate (gnnHilbertOperator Γ W) 1 f) atTop (𝓝 y)) ∧
    (∀ (beta : ℝ), 0 ≤ beta → beta < 1 →
      ∀ y : GraphFeatureHilbertSpace V, IsOperatorEqnSolution (gnnHilbertOperator Γ W) 1 f y →
        Tendsto (dampedPicardIterate (gnnHilbertOperator Γ W) 1 beta f) atTop (𝓝 y)) := by
  have hL : 0 ≤ L := lip_const_nonneg_of_vertexFeatureLp hW
  have hk : 0 ≤ L * gnnMaxCoeff Γ := mul_nonneg hL (gnnMaxCoeff_nonneg Γ)
  have hlam : |(1 : ℝ)| * (L * gnnMaxCoeff Γ) < 1 := by
    simpa only [abs_one, one_mul] using hLα
  have hlip := norm_gnnHilbertOperator_sub_le (Γ := Γ) hW
  have hex := corollary_existence hk hlip hlam f
  refine ⟨hex.1, hex.2, fun beta hbeta_nonneg hbeta_lt y hy ↦ ?_⟩
  exact (dampedPicardIterate_converges hk hlip hbeta_nonneg hbeta_lt hlam f).2 y hy

end GNNOperator

/-! ### Concrete Intended-Domain Sanity Check on `K₃` -/

/-- Complete graph `K₃` on `Fin 3` as a concrete connected graph with edges. -/
abbrev completeGraphFin3 : SimpleGraph (Fin 3) := ⊤

/-- Concrete nonzero `(1 / 3)`-Lipschitz linear operator `u ↦ (1 / 3) • u` on
`VertexFeatureLp = L²([-1, 1])`. -/
noncomputable def thirdScaleLp (u : VertexFeatureLp) : VertexFeatureLp :=
  (1 / 3 : ℝ) • u

/-- Unapplied definitional equality for `thirdScaleLp`. -/
theorem thirdScaleLp_def : thirdScaleLp = fun u : VertexFeatureLp ↦ (1 / 3 : ℝ) • u := by
  rfl

/-- Evaluation of `thirdScaleLp` at `u`. -/
@[simp, grind =]
theorem thirdScaleLp_apply (u : VertexFeatureLp) : thirdScaleLp u = (1 / 3 : ℝ) • u := by
  rfl

/-- `thirdScaleLp` is `(1 / 3)`-Lipschitz on `VertexFeatureLp`. -/
theorem thirdScaleLp_norm_sub_le (x y : VertexFeatureLp) :
    ‖thirdScaleLp x - thirdScaleLp y‖ ≤ (1 / 3 : ℝ) * ‖x - y‖ := by
  rw [thirdScaleLp_apply, thirdScaleLp_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]
  norm_num

/-- Maximum polynomial coefficient `gnnMaxCoeff` of `K₃` equals `2`. -/
theorem completeGraphFin3_maxCoeff : gnnMaxCoeff completeGraphFin3 = 2 := by
  have hmax : completeGraphFin3.maxDegree = 2 := by decide
  rw [gnnMaxCoeff_eq_maxDegree, hmax]
  norm_num

/-- Support polynomial `gnnSupportPoly` of `K₃` has exact total degree `1`. -/
theorem completeGraphFin3_supportPoly_totalDegree :
    (gnnSupportPoly completeGraphFin3).totalDegree = 1 := by
  rw [gnnSupportPoly_totalDegree_eq_one_iff]
  intro h
  have hadj : completeGraphFin3.Adj 0 1 := by decide
  rw [h] at hadj
  exact hadj

private lemma smul_unitIntervalConstOneLp_nonneg {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ c • unitIntervalConstOneLp := by
  have hcoe := MeasureTheory.Lp.coeFn_nonneg (c • unitIntervalConstOneLp)
  rw [← hcoe]
  filter_upwards [MeasureTheory.Lp.coeFn_smul c unitIntervalConstOneLp,
    unitIntervalConstOneLp_def ▸ MeasureTheory.indicatorConstLp_coeFn] with t hsm hind
  rw [Pi.zero_apply, hsm, Pi.smul_apply, hind, Set.indicator_univ, smul_eq_mul, mul_one]
  exact hc

private lemma gnnOperator_completeGraphFin3_constOne :
    gnnOperator completeGraphFin3 thirdScaleLp
      (WithLp.toLp 1 (fun _ : Fin 3 ↦ unitIntervalConstOneLp)) 0 =
        (1 / 3 : ℝ) • unitIntervalConstOneLp := by
  have hrelu :
      reluLp (thirdScaleLp unitIntervalConstOneLp) = (1 / 3 : ℝ) • unitIntervalConstOneLp := by
    rw [thirdScaleLp_apply, reluLp_eq_sup_zero]
    exact sup_eq_left.mpr (smul_unitIntervalConstOneLp_nonneg (by norm_num))
  rw [gnnOperator_apply, gnnVertexAgg_eq_neighborFinset]
  have h1 : (1 : Fin 3) ∈ completeGraphFin3.neighborFinset 0 := by simp
  have hne : (completeGraphFin3.neighborFinset 0).Nonempty := ⟨1, h1⟩
  rw [finsetMaxLp_of_nonempty hne]
  have hfn :
      (fun u : Fin 3 ↦
        reluLp (thirdScaleLp ((WithLp.toLp 1 fun _ : Fin 3 ↦ unitIntervalConstOneLp) u))) =
        fun _ : Fin 3 ↦ (1 / 3 : ℝ) • unitIntervalConstOneLp :=
    funext fun _ ↦ hrelu
  rw [hfn]
  exact le_antisymm (Finset.sup'_le hne _ fun _ _ ↦ le_rfl)
    (Finset.le_sup' (fun _ : Fin 3 ↦ (1 / 3 : ℝ) • unitIntervalConstOneLp) h1)

/-- `gnnOperator completeGraphFin3 thirdScaleLp` is genuinely nonlinear (not additive) and
nonzero on `GraphFeatureSpace (Fin 3)`. -/
theorem gnnOperator_completeGraphFin3_not_additive :
    ∃ f g : GraphFeatureSpace (Fin 3),
      gnnOperator completeGraphFin3 thirdScaleLp f ≠ 0 ∧
      gnnOperator completeGraphFin3 thirdScaleLp (f + g) ≠
        gnnOperator completeGraphFin3 thirdScaleLp f +
          gnnOperator completeGraphFin3 thirdScaleLp g := by
  let f : GraphFeatureSpace (Fin 3) := WithLp.toLp 1 (fun _ ↦ unitIntervalConstOneLp)
  have hf0 : gnnOperator completeGraphFin3 thirdScaleLp f 0 =
      (1 / 3 : ℝ) • unitIntervalConstOneLp :=
    gnnOperator_completeGraphFin3_constOne
  refine ⟨f, -f, ?_, ?_⟩
  · intro hzero
    have h0 : gnnOperator completeGraphFin3 thirdScaleLp f 0 = 0 := by
      rw [hzero, PiLp.zero_apply]
    rw [hf0] at h0
    exact unitIntervalConstOneLp_ne_zero (smul_eq_zero.mp h0 |>.resolve_left (by norm_num))
  · have hzero_fg : gnnOperator completeGraphFin3 thirdScaleLp (f + -f) 0 = 0 := by
      rw [add_neg_cancel, gnnOperator_apply, gnnVertexAgg_eq_neighborFinset]
      have hconst :
          (fun u : Fin 3 ↦ reluLp (thirdScaleLp ((0 : GraphFeatureSpace (Fin 3)) u))) =
            fun _ ↦ 0 :=
        funext fun u ↦ by rw [PiLp.zero_apply, thirdScaleLp_apply, smul_zero, reluLp_zero]
      rw [hconst, finsetMaxLp_const_zero]
    have hneg_zero : gnnOperator completeGraphFin3 thirdScaleLp (-f) 0 = 0 := by
      have hle0 : thirdScaleLp (-unitIntervalConstOneLp) ≤ 0 := by
        rw [thirdScaleLp_apply, smul_neg, neg_nonpos]
        exact smul_unitIntervalConstOneLp_nonneg (by norm_num)
      have hrelu_neg : reluLp (thirdScaleLp (-unitIntervalConstOneLp)) = 0 := by
        rw [reluLp_eq_sup_zero, sup_eq_right.mpr hle0]
      rw [gnnOperator_apply, gnnVertexAgg_eq_neighborFinset]
      have hconst : (fun u : Fin 3 ↦ reluLp (thirdScaleLp ((-f) u))) = fun _ ↦ 0 :=
        funext fun _ ↦ hrelu_neg
      rw [hconst, finsetMaxLp_const_zero]
    intro hadd
    have h0 := congrArg (fun h : GraphFeatureSpace (Fin 3) ↦ h 0) hadd
    rw [hzero_fg, PiLp.add_apply, hneg_zero, add_zero, hf0] at h0
    exact unitIntervalConstOneLp_ne_zero (smul_eq_zero.mp h0.symm |>.resolve_left (by norm_num))

/-- Intended-domain sanity check on `K₃ = (⊤ : SimpleGraph (Fin 3))` with the `(1 / 3)`-Lipschitz
operator `thirdScaleLp` on `L²([-1, 1])`: the support polynomial has degree `1`, the contraction
constant is `(1 / 3) * 2 = 2 / 3 < 1`, and for every input feature assignment `f` both Picard and
PIGN (`beta = 1 / 2`) iterations converge to the unique fixed-point solution. -/
theorem completeGraphFin3_gnn_iteration_sanity (f : GraphFeatureSpace (Fin 3)) :
    (gnnSupportPoly completeGraphFin3).totalDegree = 1 ∧
    gnnMaxCoeff completeGraphFin3 = 2 ∧
    (∀ g h : GraphFeatureSpace (Fin 3),
      ‖gnnOperator completeGraphFin3 thirdScaleLp g -
          gnnOperator completeGraphFin3 thirdScaleLp h‖ ≤ (2 / 3 : ℝ) * ‖g - h‖) ∧
    (∃! y : GraphFeatureSpace (Fin 3),
      IsOperatorEqnSolution (gnnOperator completeGraphFin3 thirdScaleLp) 1 f y) ∧
    (∀ y : GraphFeatureSpace (Fin 3),
      IsOperatorEqnSolution (gnnOperator completeGraphFin3 thirdScaleLp) 1 f y →
        Tendsto (picardIterate (gnnOperator completeGraphFin3 thirdScaleLp) 1 f) atTop (𝓝 y) ∧
        Tendsto (dampedPicardIterate (gnnOperator completeGraphFin3 thirdScaleLp) 1 (1 / 2) f)
          atTop (𝓝 y)) := by
  have hLα : (1 / 3 : ℝ) * gnnMaxCoeff completeGraphFin3 < 1 := by
    rw [completeGraphFin3_maxCoeff]
    norm_num
  have hconv := theorem_gnn_iteration_convergence (Γ := completeGraphFin3)
    thirdScaleLp_norm_sub_le hLα
  refine ⟨completeGraphFin3_supportPoly_totalDegree, completeGraphFin3_maxCoeff,
    fun g h ↦ ?_, (hconv.2 f).1, fun y hy ↦ ⟨(hconv.2 f).2.1 y hy,
      (hconv.2 f).2.2 (1 / 2) (by norm_num) (by norm_num) y hy⟩⟩
  have h1 := hconv.1 g h
  rw [completeGraphFin3_maxCoeff] at h1
  norm_num at h1 ⊢
  exact h1

end Papers.arxiv_2310_01618
