module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Giovanni Bruccola, "On
   global solvability of a class of possibly nonconvex QCQP problems in Hilbert spaces",
   arXiv:2302.07004 (v1), https://arxiv.org/abs/2302.07004. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07004.Defs
public import Papers.arxiv_2302_07004.HilbertSeparation

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.Minimal

/-!
# Convexity of Generalized Image Sets for Scalar and Weighted-Scalar QCQP Problems

This module formalizes the geometric and algebraic results on scalar and weighted-scalar
quadratically constrained quadratic programming problems from Sections 1 and 4 of Bednarczuk and
Bruccola (`arXiv:2302.07004v1`) under standard Lean axioms.

First, we connect the finite-dimensional span dimension condition on a finite family of linear
coefficient vectors `(b_0, ..., b_m)` to the cardinality of maximal linearly independent subsets,
construct the continuous linear inner-product evaluation operator into `EuclideanSpace ℝ (Fin k)`,
relate its kernel and adjoint range via direct-sum decomposition and finite codimension, and deduce
both nontriviality of the ambient Hilbert space and existence of a nonzero vector orthogonal to all
`b_k`.

Second, we establish the Hilbert-space convex combination identity for self-adjoint quadratic forms
and squared norms, solve the resulting scalar quadratic equation along a nonzero ray in the
orthogonal kernel, and prove nonemptiness of the sphere-kernel intersection for both positive
definite operators and the identity operator.

Third, we prove convexity of the generalized image set `Ω₀` for scalar QCQP problems under the
infinite-dimensional or submaximal-rank condition, record the convex and affine specializations of
scalar objectives and constraints when quadratic coefficients are nonnegative or zero, and construct
a concrete counterexample on `EuclideanSpace ℝ (Fin 1)` demonstrating that `Ω₀` can fail to be
convex when the span of the linear coefficient vectors has full dimension.

Fourth, for operators whose quadratic form is nonnegative or positive definite, we establish
homogeneity, definiteness, the Cauchy-Schwarz inequality, and the triangle inequality for the
induced operator norm `normOp A`, and prove convexity of `Ω₀` for weighted-scalar QCQP problems.

## Main declarations

* Maximal linearly independent subsets, inner-product evaluation operator, and rank conditions:
  `maximal_linIndep_iff_span_eq`, `exists_finset_maximal_linIndep`,
  `card_eq_finrank_span_of_maximal_linIndep`, `finrank_span_range_lt_iff_maximal_linIndep`,
  `innerEvalCLM`, `innerEvalCLM_def`, `innerEvalCLM_apply`, `mem_ker_innerEvalCLM_iff`,
  `coe_ker_innerEvalCLM`, `adjoint_innerEvalCLM_apply`, `range_adjoint_innerEvalCLM`,
  `isCompl_ker_innerEvalCLM_range_adjoint`, `range_innerEvalCLM_eq_top`,
  `hasCodim_ker_innerEvalCLM`, `finrank_range_adjoint_innerEvalCLM`,
  `exists_basis_innerEvalCLM_eq_orthogonal_set`, `exists_ne_zero_forall_inner_eq_zero`,
  `ScalarQCQPProblem.nontrivial_of_rankCondition`,
  `ScalarQCQPProblem.rankCondition_iff_maximal_linIndep`,
  `ScalarQCQPProblem.rankCondition_of_infiniteDimensional`,
  `ScalarQCQPProblem.rankCondition_of_add_one_lt_finrank`,
  `WeightedScalarQCQPProblem.nontrivial_of_rankCondition`,
  `WeightedScalarQCQPProblem.rankCondition_iff_maximal_linIndep`,
  `WeightedScalarQCQPProblem.rankCondition_of_infiniteDimensional`,
  `WeightedScalarQCQPProblem.rankCondition_of_add_one_lt_finrank`.
* Convex combination norm identities and sphere-kernel intersection:
  `inner_self_convex_combination`, `norm_sq_convex_combination`,
  `exists_scalar_smul_inner_eq_of_ne_zero`,
  `exists_mem_orthogonal_and_inner_eq_of_isPosDefQuadForm`,
  `exists_mem_orthogonal_and_norm_sq_eq`, `norm_sq_eq_of_le_and_neg_le`.
* Convexity of `Ω₀` for scalar QCQP, Remark 1 specializations, and full-rank counterexample:
  `convex_generalizedImageSet_weightedScalarQuad`, `convex_generalizedImageSet_scalarQuad`,
  `ScalarQCQPProblem.convex_omega0`,
  `ScalarQCQPProblem.convexOn_univ_objective_of_quadCoeffObj_nonneg`,
  `ScalarQCQPProblem.objective_eq_affine_of_quadCoeffObj_eq_zero`,
  `ScalarQCQPProblem.convexOn_univ_constraint_of_quadCoeffConstr_nonneg`,
  `ScalarQCQPProblem.constraint_eq_affine_of_quadCoeffConstr_eq_zero`,
  `exists_not_convex_omega0_of_rank_eq_finrank`.
* Positive-definite operator norm properties and weighted-scalar QCQP convexity:
  `normOp_zero`, `normOp_neg`, `normOp_smul`, `normOp_eq_zero_iff`, `normOp_pos_iff`,
  `inner_le_normOp_mul_normOp`, `normOp_add_le`, `normOp_sub_le`,
  `WeightedScalarQCQPProblem.convex_omega0`.

## Source correspondence

* `\label{assumaI}`, and Remark 1 (Section 1):
  `ScalarQCQPProblem.convexOn_univ_objective_of_quadCoeffObj_nonneg`,
  `ScalarQCQPProblem.objective_eq_affine_of_quadCoeffObj_eq_zero`,
  `ScalarQCQPProblem.convexOn_univ_constraint_of_quadCoeffConstr_nonneg`,
  `ScalarQCQPProblem.constraint_eq_affine_of_quadCoeffConstr_eq_zero`.
* Theorem 11,
  `\label{eq:range+kerB}` (Section 4):
  `maximal_linIndep_iff_span_eq`, `exists_finset_maximal_linIndep`,
  `card_eq_finrank_span_of_maximal_linIndep`, `finrank_span_range_lt_iff_maximal_linIndep`,
  `innerEvalCLM`, `isCompl_ker_innerEvalCLM_range_adjoint`, `range_innerEvalCLM_eq_top`,
  `hasCodim_ker_innerEvalCLM`, `finrank_range_adjoint_innerEvalCLM`,
  `exists_basis_innerEvalCLM_eq_orthogonal_set`, `exists_ne_zero_forall_inner_eq_zero`,
  `ScalarQCQPProblem.rankCondition_iff_maximal_linIndep`,
  `convex_generalizedImageSet_scalarQuad`, `ScalarQCQPProblem.convex_omega0`.
* `\label{sphere_blue}`, `\label{endproof}` (Section 4):
  `inner_self_convex_combination`, `norm_sq_convex_combination`,
  `exists_scalar_smul_inner_eq_of_ne_zero`,
  `exists_mem_orthogonal_and_inner_eq_of_isPosDefQuadForm`,
  `exists_mem_orthogonal_and_norm_sq_eq`.
* Remark 3 and Remark 4 items 2–3 (Section 4):
  `ScalarQCQPProblem.rankCondition_of_add_one_lt_finrank`,
  `exists_not_convex_omega0_of_rank_eq_finrank`, `norm_sq_eq_of_le_and_neg_le`.
* Remark 5 and Assumption 3 (`\label{assumaI1}`, Section 4):
  `normOp_zero`, `normOp_neg`, `normOp_smul`, `normOp_eq_zero_iff`, `normOp_pos_iff`,
  `inner_le_normOp_mul_normOp`, `normOp_add_le`, `normOp_sub_le`,
  `convex_generalizedImageSet_weightedScalarQuad`, `WeightedScalarQCQPProblem.convex_omega0`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2302_07004

/-! ### Maximal linearly independent subsets, evaluation operator, and rank conditions -/

section RankAndKernel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A subset `t` of `Set.range b` is maximal among linearly independent subsets of `Set.range b`
if and only if `t ⊆ Set.range b`, `t` is linearly independent over `ℝ`, and `t` spans the same
submodule as `Set.range b`. -/
theorem maximal_linIndep_iff_span_eq {ι : Type*} (b : ι → H) {t : Set H} :
    Maximal (fun u : Set H ↦ u ⊆ Set.range b ∧ LinearIndependent ℝ ((↑) : u → H)) t ↔
      t ⊆ Set.range b ∧ LinearIndependent ℝ ((↑) : t → H) ∧
        Submodule.span ℝ t = Submodule.span ℝ (Set.range b) := by
  have hmono : ∀ ⦃u v : Set H⦄,
      (v ⊆ Set.range b ∧ LinearIndependent ℝ ((↑) : v → H)) → u ⊆ v →
        (u ⊆ Set.range b ∧ LinearIndependent ℝ ((↑) : u → H)) := by
    intro u v hv huv
    have hv_on : LinearIndepOn ℝ id v := hv.2
    exact ⟨huv.trans hv.1, LinearIndepOn.mono hv_on huv⟩
  rw [Set.maximal_iff_forall_insert hmono]
  refine ⟨fun ⟨⟨ht_sub, ht_li⟩, hmax⟩ ↦ ⟨ht_sub, ht_li, ?_⟩,
    fun ⟨ht_sub, ht_li, hspan⟩ ↦ ⟨⟨ht_sub, ht_li⟩, fun x hx ⟨hins_sub, hins_li⟩ ↦ ?_⟩⟩
  · refine le_antisymm (Submodule.span_mono ht_sub) (Submodule.span_le.mpr fun x hx ↦ ?_)
    by_cases hxt : x ∈ t
    · exact Submodule.subset_span hxt
    · by_contra hxspan
      have ht_on : LinearIndepOn ℝ id t := ht_li
      have hins_on : LinearIndepOn ℝ id (insert x t) :=
        (linearIndepOn_id_insert hxt).mpr ⟨ht_on, hxspan⟩
      exact hmax x hxt ⟨Set.insert_subset hx ht_sub, hins_on⟩
  · have hx_range : x ∈ Set.range b := hins_sub (Set.mem_insert x t)
    have hins_on : LinearIndepOn ℝ id (insert x t) := hins_li
    have hx_not_span : x ∉ Submodule.span ℝ t :=
      ((linearIndepOn_id_insert hx).mp hins_on).2
    apply hx_not_span
    rw [hspan]
    exact Submodule.subset_span hx_range

/-- Every finite family `b : Fin n → H` admits a finite subset `s : Finset H` that is maximal among
linearly independent subsets of `Set.range b` and has cardinality equal to the `finrank` of
`Submodule.span ℝ (Set.range b)`. -/
theorem exists_finset_maximal_linIndep {n : ℕ} (b : Fin n → H) :
    ∃ s : Finset H,
      Maximal (fun t : Set H ↦ t ⊆ Set.range b ∧ LinearIndependent ℝ ((↑) : t → H)) (s : Set H) ∧
        s.card = Module.finrank ℝ (Submodule.span ℝ (Set.range b)) := by
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℝ (Set.range b)
  have ht_fin : t.Finite := (Set.finite_range b).subset ht_sub
  let s : Finset H := ht_fin.toFinset
  have hs_coe : (s : Set H) = t := ht_fin.coe_toFinset
  refine ⟨s, ?_, ?_⟩
  · rw [maximal_linIndep_iff_span_eq, hs_coe]
    exact ⟨ht_sub, ht_li, ht_span⟩
  · rw [← ht_span, ← hs_coe]
    have ht_on : LinearIndepOn ℝ id t := ht_li
    have hs_on : LinearIndepOn ℝ id (s : Set H) := hs_coe.symm ▸ ht_on
    exact (finrank_span_finset_eq_card hs_on).symm

/-- Every maximal linearly independent finite subset `s` of `Set.range b` has cardinality equal to
`Module.finrank ℝ (Submodule.span ℝ (Set.range b))`. -/
theorem card_eq_finrank_span_of_maximal_linIndep {n : ℕ} (b : Fin n → H) {s : Finset H}
    (hs : Maximal (fun t : Set H ↦ t ⊆ Set.range b ∧ LinearIndependent ℝ ((↑) : t → H))
      (s : Set H)) :
    s.card = Module.finrank ℝ (Submodule.span ℝ (Set.range b)) := by
  obtain ⟨_, hs_li, hs_span⟩ := (maximal_linIndep_iff_span_eq b).mp hs
  have hs_on : LinearIndepOn ℝ id (s : Set H) := hs_li
  rw [← hs_span]
  exact (finrank_span_finset_eq_card hs_on).symm

/-- For any `b : Fin (m + 1) → H` and `n : ℕ`, the finite-dimensional span
`Submodule.span ℝ (Set.range b)` has `Module.finrank` strictly less than `n` if and only if every
maximal linearly independent finite subset of `Set.range b` has cardinality strictly less than
`n`. -/
theorem finrank_span_range_lt_iff_maximal_linIndep {m : ℕ}
    (b : Fin (m + 1) → H) (n : ℕ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range b)) < n ↔
      ∀ s : Finset H,
        Maximal (fun t : Set H ↦ t ⊆ Set.range b ∧ LinearIndependent ℝ ((↑) : t → H))
          (s : Set H) →
          s.card < n := by
  refine ⟨fun hlt s hs ↦ ?_, fun hall ↦ ?_⟩
  · rwa [card_eq_finrank_span_of_maximal_linIndep b hs]
  · obtain ⟨s, hs_max, hs_card⟩ := exists_finset_maximal_linIndep b
    rw [← hs_card]
    exact hall s hs_max

private lemma nontrivial_of_rank_disj {n : ℕ} (b : Fin n → H)
    (hRank : ¬ FiniteDimensional ℝ H ∨
      (FiniteDimensional ℝ H ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range b)) < Module.finrank ℝ H)) :
    Nontrivial H := by
  rcases hRank with hInf | ⟨hFin, hlt⟩
  · by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have : Subsingleton H := hsub
    exact hInf inferInstance
  · have : FiniteDimensional ℝ H := hFin
    have hpos : 0 < Module.finrank ℝ H := Nat.zero_le _ |>.trans_lt hlt
    exact Module.finrank_pos_iff.mp hpos

end RankAndKernel

section InnerEvalOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Continuous linear evaluation operator `y ↦ (⟪u 0, y⟫_ℝ, ..., ⟪u (k - 1), y⟫_ℝ)` into
`EuclideanSpace ℝ (Fin k)` associated with a finite family of vectors `u : Fin k → H`. -/
@[expose]
def innerEvalCLM {k : ℕ} (u : Fin k → H) : H →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin k ↦ InnerProductSpace.toDual ℝ H (u i))

/-- Definitional unfolding of `innerEvalCLM`. -/
theorem innerEvalCLM_def {k : ℕ} (u : Fin k → H) :
    innerEvalCLM u =
      (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin k ↦ InnerProductSpace.toDual ℝ H (u i)) :=
  rfl

/-- Coordinatewise evaluation of `innerEvalCLM`. -/
@[simp, grind =]
theorem innerEvalCLM_apply {k : ℕ} (u : Fin k → H) (y : H) (i : Fin k) :
    innerEvalCLM u y i = ⟪u i, y⟫_ℝ :=
  rfl

/-- A vector `y : H` belongs to the kernel of `innerEvalCLM u` if and only if `y` is orthogonal to
every `u i`. -/
@[grind =]
theorem mem_ker_innerEvalCLM_iff {k : ℕ} (u : Fin k → H) {y : H} :
    y ∈ (innerEvalCLM u).ker ↔ ∀ i : Fin k, ⟪u i, y⟫_ℝ = 0 := by
  rw [LinearMap.mem_ker]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hi := congrArg (fun z : EuclideanSpace ℝ (Fin k) ↦ z i) h
    simpa [innerEvalCLM_apply] using hi
  · ext i
    simpa [innerEvalCLM_apply] using h i

/-- The underlying set of `(innerEvalCLM u).ker` is the intersection of the orthogonal hyperplanes
`{y : H | ⟪u i, y⟫_ℝ = 0}`. -/
theorem coe_ker_innerEvalCLM {k : ℕ} (u : Fin k → H) :
    ((innerEvalCLM u).ker : Set H) = ⋂ i : Fin k, {y : H | ⟪u i, y⟫_ℝ = 0} := by
  ext y
  simp only [SetLike.mem_coe, mem_ker_innerEvalCLM_iff, Set.mem_iInter, Set.mem_ofPred_eq]

/-- Explicit formula for the adjoint of `innerEvalCLM u`: it sends `z : EuclideanSpace ℝ (Fin k)`
to the linear combination `∑ i, z i • u i`. -/
theorem adjoint_innerEvalCLM_apply {k : ℕ} (u : Fin k → H) (z : EuclideanSpace ℝ (Fin k)) :
    ContinuousLinearMap.adjoint (innerEvalCLM u) z = ∑ i : Fin k, z i • u i := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, sum_inner]
  simp only [PiLp.inner_apply, innerEvalCLM_apply, RCLike.inner_apply, RCLike.conj_to_real,
    real_inner_smul_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The range of the adjoint of `innerEvalCLM u` coincides with `Submodule.span ℝ (Set.range u)`. -/
theorem range_adjoint_innerEvalCLM {k : ℕ} (u : Fin k → H) :
    (ContinuousLinearMap.adjoint (innerEvalCLM u)).range = Submodule.span ℝ (Set.range u) := by
  ext x
  rw [LinearMap.mem_range]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨z, rfl⟩
    rw [ContinuousLinearMap.coe_coe, adjoint_innerEvalCLM_apply]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (z i) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.mem_span_range_iff_exists_fun ℝ] at hx
    obtain ⟨c, rfl⟩ := hx
    refine ⟨WithLp.toLp 2 c, ?_⟩
    rw [ContinuousLinearMap.coe_coe, adjoint_innerEvalCLM_apply]

/-- The Hilbert space `H` decomposes as the direct sum of `(innerEvalCLM u).ker` and the range of
the adjoint of `innerEvalCLM u`. -/
theorem isCompl_ker_innerEvalCLM_range_adjoint {k : ℕ} (u : Fin k → H) :
    IsCompl (innerEvalCLM u).ker (ContinuousLinearMap.adjoint (innerEvalCLM u)).range :=
  isCompl_ker_range_adjoint_of_finiteDimensional (innerEvalCLM u)

/-- When `u : Fin k → H` is linearly independent, `innerEvalCLM u` is surjective onto
`EuclideanSpace ℝ (Fin k)`. -/
theorem range_innerEvalCLM_eq_top {k : ℕ} {u : Fin k → H} (hu : LinearIndependent ℝ u) :
    (innerEvalCLM u).range = ⊤ := by
  have hcl : IsClosed ((innerEvalCLM u).range : Set (EuclideanSpace ℝ (Fin k))) :=
    (innerEvalCLM u).range.isClosed_of_finiteDimensional
  have htop_cl : (innerEvalCLM u).range.topologicalClosure = (innerEvalCLM u).range :=
    SetLike.coe_injective hcl.closure_eq
  rw [← htop_cl, closure_range_eq_orthogonal_ker_adjoint]
  have hker : (ContinuousLinearMap.adjoint (innerEvalCLM u)).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, adjoint_innerEvalCLM_apply] at hz
    have hlin := Fintype.linearIndependent_iff.mp hu z hz
    ext i
    exact hlin i
  rw [hker, Submodule.bot_orthogonal_eq_top]

/-- When `u : Fin k → H` is linearly independent, `(innerEvalCLM u).ker` is a closed subspace of
codimension `k`. -/
theorem hasCodim_ker_innerEvalCLM {k : ℕ} {u : Fin k → H} (hu : LinearIndependent ℝ u) :
    HasCodim (innerEvalCLM u).ker k := by
  have hcl : IsClosed ((innerEvalCLM u).ker : Set H) :=
    ContinuousLinearMap.isClosed_ker (innerEvalCLM u)
  rw [hasCodim_iff_eq_iInter_orthogonal hcl k]
  exact ⟨u, hu, coe_ker_innerEvalCLM u⟩

/-- When `u : Fin k → H` is linearly independent, the range of the adjoint of `innerEvalCLM u` has
dimension `k`. -/
theorem finrank_range_adjoint_innerEvalCLM {k : ℕ} {u : Fin k → H} (hu : LinearIndependent ℝ u) :
    Module.finrank ℝ (ContinuousLinearMap.adjoint (innerEvalCLM u)).range = k := by
  rw [range_adjoint_innerEvalCLM]
  exact (finrank_span_eq_card hu).trans (Fintype.card_fin k)

/-- For any finite family `b : Fin (m + 1) → H` with span dimension `mBar`, there exists a linearly
independent family `u : Fin mBar → H` spanning `Submodule.span ℝ (Set.range b)` such that the
homogeneous orthogonal system `{y : H | ∀ k, ⟪b k, y⟫_ℝ = 0}` coincides with the kernel of
`innerEvalCLM u`, complements `(ContinuousLinearMap.adjoint (innerEvalCLM u)).range`, and has
codimension `mBar`. -/
theorem exists_basis_innerEvalCLM_eq_orthogonal_set {m : ℕ} (b : Fin (m + 1) → H) :
    ∃ u : Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range b))) → H,
      LinearIndependent ℝ u ∧
      Submodule.span ℝ (Set.range u) = Submodule.span ℝ (Set.range b) ∧
      {y : H | ∀ k : Fin (m + 1), ⟪b k, y⟫_ℝ = 0} = ((innerEvalCLM u).ker : Set H) ∧
      IsCompl (innerEvalCLM u).ker (ContinuousLinearMap.adjoint (innerEvalCLM u)).range ∧
      HasCodim (innerEvalCLM u).ker (Module.finrank ℝ (Submodule.span ℝ (Set.range b))) := by
  let W : Submodule ℝ H := Submodule.span ℝ (Set.range b)
  have hWfin : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  let B : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W := Module.finBasis ℝ W
  let u : Fin (Module.finrank ℝ W) → H := fun i ↦ (B i : H)
  have hu_li : LinearIndependent ℝ u := B.linearIndependent.map' W.subtype W.ker_subtype
  have hu_span : Submodule.span ℝ (Set.range u) = W := by
    have hmap :
        (Submodule.span ℝ (Set.range B)).map W.subtype = Submodule.span ℝ (Set.range u) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← hmap, B.span_eq, Submodule.map_top, Submodule.range_subtype]
  have horth_eq : {y : H | ∀ k : Fin (m + 1), ⟪b k, y⟫_ℝ = 0} = ((innerEvalCLM u).ker : Set H) := by
    have hspan_orth : ∀ {n : ℕ} (v : Fin n → H) (y : H),
        (∀ i, ⟪v i, y⟫_ℝ = 0) ↔ ∀ w ∈ Submodule.span ℝ (Set.range v), ⟪w, y⟫_ℝ = 0 := by
      intro n v y
      refine ⟨fun hy w hw ↦ ?_, fun hy i ↦ hy (v i) (Submodule.subset_span ⟨i, rfl⟩)⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨i, rfl⟩
        exact hy i
      · exact inner_zero_left y
      · intro w₁ w₂ _ _ ih₁ ih₂
        rw [inner_add_left, ih₁, ih₂, add_zero]
      · intro c w₀ _ ih
        rw [real_inner_smul_left, ih, mul_zero]
    ext y
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_ker_innerEvalCLM_iff]
    rw [hspan_orth b y, hspan_orth u y, hu_span]
  exact ⟨u, hu_li, hu_span, horth_eq, isCompl_ker_innerEvalCLM_range_adjoint u,
    hasCodim_ker_innerEvalCLM hu_li⟩

/-- Existence of a nonzero vector orthogonal to `b 0, ..., b m` whenever `H` is
infinite-dimensional or `H` is finite-dimensional and `Submodule.span ℝ (Set.range b)` has dimension
strictly smaller than `H`. -/
theorem exists_ne_zero_forall_inner_eq_zero {m : ℕ} (b : Fin (m + 1) → H)
    (hRank : ¬ FiniteDimensional ℝ H ∨
      (FiniteDimensional ℝ H ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range b)) < Module.finrank ℝ H)) :
    ∃ y_v : H, y_v ≠ 0 ∧ ∀ k : Fin (m + 1), ⟪b k, y_v⟫_ℝ = 0 := by
  obtain ⟨u, hu_li, -, horth_eq, hCompl, -⟩ := exists_basis_innerEvalCLM_eq_orthogonal_set b
  have hker_ne_bot : (innerEvalCLM u).ker ≠ ⊥ := by
    intro hbot
    have hsup : (ContinuousLinearMap.adjoint (innerEvalCLM u)).range = ⊤ := by
      have htop := hCompl.sup_eq_top
      rwa [hbot, bot_sup_eq] at htop
    have hAdjFin : FiniteDimensional ℝ (ContinuousLinearMap.adjoint (innerEvalCLM u)).range :=
      LinearMap.finiteDimensional_range (ContinuousLinearMap.adjoint (innerEvalCLM u)).toLinearMap
    rcases hRank with hInf | ⟨hFin, hlt⟩
    · apply hInf
      have hTopFin : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := hsup ▸ hAdjFin
      exact Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule ℝ H) ≃ₗ[ℝ] H)
    · have : FiniteDimensional ℝ H := hFin
      have hdim_adj : Module.finrank ℝ (ContinuousLinearMap.adjoint (innerEvalCLM u)).range =
          Module.finrank ℝ (Submodule.span ℝ (Set.range b)) :=
        finrank_range_adjoint_innerEvalCLM hu_li
      have hdim_top : Module.finrank ℝ (ContinuousLinearMap.adjoint (innerEvalCLM u)).range =
          Module.finrank ℝ H := by
        rw [hsup]
        exact finrank_top ℝ H
      omega
  obtain ⟨y_v, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hy_orth : y_v ∈ {y : H | ∀ k : Fin (m + 1), ⟪b k, y⟫_ℝ = 0} := by
    rw [horth_eq]
    exact hy_mem
  exact ⟨y_v, hy_ne, hy_orth⟩

/-- Any scalar QCQP problem satisfying `RankCondition` lives on a nontrivial Hilbert space `H`. -/
theorem ScalarQCQPProblem.nontrivial_of_rankCondition {m : ℕ} {S : ScalarQCQPProblem H m}
    (hRank : S.RankCondition) : Nontrivial H :=
  nontrivial_of_rank_disj S.linearCoeffFamily (S.rankCondition_iff.mp hRank)

/-- On a finite-dimensional Hilbert space `H`, `S.RankCondition` is equivalent to every maximal
linearly independent finite subset of `Set.range S.linearCoeffFamily` having cardinality strictly
smaller than `Module.finrank ℝ H`. -/
theorem ScalarQCQPProblem.rankCondition_iff_maximal_linIndep {m : ℕ} [FiniteDimensional ℝ H]
    (S : ScalarQCQPProblem H m) :
    S.RankCondition ↔
      ∀ s : Finset H,
        Maximal (fun t : Set H ↦
          t ⊆ Set.range S.linearCoeffFamily ∧ LinearIndependent ℝ ((↑) : t → H)) (s : Set H) →
          s.card < Module.finrank ℝ H := by
  have hFin : FiniteDimensional ℝ H := inferInstance
  rw [S.rankCondition_iff, or_iff_right (not_not.mpr hFin), and_iff_right hFin,
    finrank_span_range_lt_iff_maximal_linIndep]

/-- On an infinite-dimensional Hilbert space `H`, `S.RankCondition` holds automatically. -/
theorem ScalarQCQPProblem.rankCondition_of_infiniteDimensional {m : ℕ} (S : ScalarQCQPProblem H m)
    (hInf : ¬ FiniteDimensional ℝ H) : S.RankCondition :=
  S.rankCondition_iff.mpr (Or.inl hInf)

/-- On a finite-dimensional Hilbert space `H` with `m + 1 < Module.finrank ℝ H`, `S.RankCondition`
holds automatically for any scalar QCQP problem with `m` constraints. -/
theorem ScalarQCQPProblem.rankCondition_of_add_one_lt_finrank {m : ℕ} [FiniteDimensional ℝ H]
    (S : ScalarQCQPProblem H m) (hm : m + 1 < Module.finrank ℝ H) :
    S.RankCondition := by
  refine S.rankCondition_iff.mpr (Or.inr ⟨inferInstance, ?_⟩)
  calc
    Module.finrank ℝ (Submodule.span ℝ (Set.range S.linearCoeffFamily)) ≤
        Fintype.card (Fin (m + 1)) := finrank_range_le_card S.linearCoeffFamily
    _ = m + 1 := Fintype.card_fin (m + 1)
    _ < Module.finrank ℝ H := hm

/-- Any weighted-scalar QCQP problem satisfying `RankCondition` lives on a nontrivial Hilbert space
`H`. -/
theorem WeightedScalarQCQPProblem.nontrivial_of_rankCondition {m : ℕ}
    {W : WeightedScalarQCQPProblem H m} (hRank : W.RankCondition) : Nontrivial H :=
  nontrivial_of_rank_disj W.linearCoeffFamily (W.rankCondition_iff.mp hRank)

/-- On a finite-dimensional Hilbert space `H`, `W.RankCondition` is equivalent to every maximal
linearly independent finite subset of `Set.range W.linearCoeffFamily` having cardinality strictly
smaller than `Module.finrank ℝ H`. -/
theorem WeightedScalarQCQPProblem.rankCondition_iff_maximal_linIndep {m : ℕ}
    [FiniteDimensional ℝ H] (W : WeightedScalarQCQPProblem H m) :
    W.RankCondition ↔
      ∀ s : Finset H,
        Maximal (fun t : Set H ↦
          t ⊆ Set.range W.linearCoeffFamily ∧ LinearIndependent ℝ ((↑) : t → H)) (s : Set H) →
          s.card < Module.finrank ℝ H := by
  have hFin : FiniteDimensional ℝ H := inferInstance
  rw [W.rankCondition_iff, or_iff_right (not_not.mpr hFin), and_iff_right hFin,
    finrank_span_range_lt_iff_maximal_linIndep]

/-- On an infinite-dimensional Hilbert space `H`, `W.RankCondition` holds automatically. -/
theorem WeightedScalarQCQPProblem.rankCondition_of_infiniteDimensional {m : ℕ}
    (W : WeightedScalarQCQPProblem H m) (hInf : ¬ FiniteDimensional ℝ H) :
    W.RankCondition :=
  W.rankCondition_iff.mpr (Or.inl hInf)

/-- On a finite-dimensional Hilbert space `H` with `m + 1 < Module.finrank ℝ H`, `W.RankCondition`
holds automatically for any weighted-scalar QCQP problem with `m` constraints. -/
theorem WeightedScalarQCQPProblem.rankCondition_of_add_one_lt_finrank {m : ℕ}
    [FiniteDimensional ℝ H] (W : WeightedScalarQCQPProblem H m)
    (hm : m + 1 < Module.finrank ℝ H) :
    W.RankCondition := by
  refine W.rankCondition_iff.mpr (Or.inr ⟨inferInstance, ?_⟩)
  calc
    Module.finrank ℝ (Submodule.span ℝ (Set.range W.linearCoeffFamily)) ≤
        Fintype.card (Fin (m + 1)) := finrank_range_le_card W.linearCoeffFamily
    _ = m + 1 := Fintype.card_fin (m + 1)
    _ < Module.finrank ℝ H := hm

end InnerEvalOperator

/-! ### Convex combination identities and sphere-kernel intersection -/

section SphereIntersection

/-- Exact affine combination identity for the squared norm on a real inner product space:
`‖lam • x_v + (1 - lam) • x_w‖ ^ 2 = lam * ‖x_v‖ ^ 2 + (1 - lam) * ‖x_w‖ ^ 2 -
lam * (1 - lam) * ‖x_v - x_w‖ ^ 2`. -/
theorem norm_sq_convex_combination {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x_v x_w : H) (lam : ℝ) :
    ‖lam • x_v + (1 - lam) • x_w‖ ^ 2 =
      lam * ‖x_v‖ ^ 2 + (1 - lam) * ‖x_w‖ ^ 2 - lam * (1 - lam) * ‖x_v - x_w‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm x_w x_v]
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact affine combination identity for a self-adjoint quadratic form `x ↦ ⟪x, A x⟫_ℝ` on a real
Hilbert space. -/
theorem inner_self_convex_combination {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    (x_v x_w : H) (lam : ℝ) :
    ⟪lam • x_v + (1 - lam) • x_w, A (lam • x_v + (1 - lam) • x_w)⟫_ℝ =
      lam * ⟪x_v, A x_v⟫_ℝ + (1 - lam) * ⟪x_w, A x_w⟫_ℝ -
        lam * (1 - lam) * ⟪x_v - x_w, A (x_v - x_w)⟫_ℝ := by
  have hsym : ⟪x_w, A x_v⟫_ℝ = ⟪x_v, A x_w⟫_ℝ :=
    (real_inner_comm (A x_v) x_w).trans (hA.isSymmetric x_v x_w)
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, hsym]
  ring

/-- Given a self-adjoint operator `A` with positive definite quadratic form, a nonzero direction
`y_v : H`, points `x_v, x_w : H`, and `lam ∈ Set.Ioo 0 1`, the line `α ↦ α • y_v + (lam • x_v +
(1 - lam) • x_w)` meets the level surface `{x : H | ⟪x, A x⟫_ℝ = lam * ⟪x_v, A x_v⟫_ℝ +
(1 - lam) * ⟪x_w, A x_w⟫_ℝ}`. -/
theorem exists_scalar_smul_inner_eq_of_ne_zero {A : H →L[ℝ] H} (hAsa : IsSelfAdjoint A)
    (hApos : IsPosDefQuadForm A) {y_v : H} (hy : y_v ≠ 0) (x_v x_w : H) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ α : ℝ,
      ⟪α • y_v + (lam • x_v + (1 - lam) • x_w),
          A (α • y_v + (lam • x_v + (1 - lam) • x_w))⟫_ℝ =
        lam * ⟪x_v, A x_v⟫_ℝ + (1 - lam) * ⟪x_w, A x_w⟫_ℝ := by
  obtain ⟨c₀, hc₀, hcoerc⟩ := isPosDefQuadForm_iff.mp hApos
  let xBar : H := lam • x_v + (1 - lam) • x_w
  let p : ℝ := ⟪y_v, A y_v⟫_ℝ
  let q : ℝ := ⟪y_v, A xBar⟫_ℝ
  let r : ℝ := lam * (1 - lam) * ⟪x_v - x_w, A (x_v - x_w)⟫_ℝ
  have hp_pos : 0 < p := by
    have hnorm : 0 < c₀ * ‖y_v‖ ^ 2 := mul_pos hc₀ (sq_pos_of_pos (norm_pos_iff.mpr hy))
    exact hnorm.trans_le (hcoerc y_v)
  have hr_nonneg : 0 ≤ r := by
    have hlam0 : 0 ≤ lam := hlam.1.le
    have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2.le
    have hdiff : 0 ≤ ⟪x_v - x_w, A (x_v - x_w)⟫_ℝ :=
      (mul_nonneg hc₀.le (sq_nonneg ‖x_v - x_w‖)).trans (hcoerc (x_v - x_w))
    exact mul_nonneg (mul_nonneg hlam0 hlam1) hdiff
  have hdisc : 0 ≤ q ^ 2 + p * r := add_nonneg (sq_nonneg q) (mul_nonneg hp_pos.le hr_nonneg)
  let α : ℝ := (-q + √(q ^ 2 + p * r)) / p
  refine ⟨α, ?_⟩
  have hsym : ⟪xBar, A y_v⟫_ℝ = ⟪y_v, A xBar⟫_ℝ :=
    (real_inner_comm (A y_v) xBar).trans (hAsa.isSymmetric y_v xBar)
  have hexpand :
      ⟪α • y_v + xBar, A (α • y_v + xBar)⟫_ℝ = α ^ 2 * p + 2 * α * q + ⟪xBar, A xBar⟫_ℝ := by
    simp only [p, q, map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hsym]
    ring
  have hαp : α * p + q = √(q ^ 2 + p * r) := by
    dsimp [α]
    rw [div_mul_cancel₀ _ hp_pos.ne']
    ring
  have hsq : (α * p + q) ^ 2 = q ^ 2 + p * r := by
    rw [hαp, Real.sq_sqrt hdisc]
  have hquad : p * (α ^ 2 * p + 2 * α * q - r) = 0 := by
    linarith [show (α * p + q) ^ 2 = α ^ 2 * p ^ 2 + 2 * α * p * q + q ^ 2 by ring]
  have hroot : α ^ 2 * p + 2 * α * q - r = 0 :=
    (mul_eq_zero.mp hquad).resolve_left hp_pos.ne'
  have hxBar : ⟪xBar, A xBar⟫_ℝ = lam * ⟪x_v, A x_v⟫_ℝ + (1 - lam) * ⟪x_w, A x_w⟫_ℝ - r :=
    inner_self_convex_combination hAsa x_v x_w lam
  change ⟪α • y_v + xBar, A (α • y_v + xBar)⟫_ℝ =
    lam * ⟪x_v, A x_v⟫_ℝ + (1 - lam) * ⟪x_w, A x_w⟫_ℝ
  rw [hexpand, hxBar]
  linarith

/-- Nonemptiness of the intersection of the shifted orthogonal subspace `{xTilde | ∀ k,
⟪b k, xTilde - (lam • x_v + (1 - lam) • x_w)⟫_ℝ = 0}` with the positive-definite ellipsoid
`{xTilde | ⟪xTilde, A xTilde⟫_ℝ = lam * ⟪x_v, A x_v⟫_ℝ + (1 - lam) * ⟪x_w, A x_w⟫_ℝ}` under the
infinite-dimensional or submaximal-rank condition on `b`. -/
theorem exists_mem_orthogonal_and_inner_eq_of_isPosDefQuadForm {m : ℕ}
    {A : H →L[ℝ] H} (hAsa : IsSelfAdjoint A) (hApos : IsPosDefQuadForm A)
    (b : Fin (m + 1) → H)
    (hRank : ¬ FiniteDimensional ℝ H ∨
      (FiniteDimensional ℝ H ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range b)) < Module.finrank ℝ H))
    (x_v x_w : H) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ xTilde : H,
      (∀ k : Fin (m + 1), ⟪b k, xTilde - (lam • x_v + (1 - lam) • x_w)⟫_ℝ = 0) ∧
        ⟪xTilde, A xTilde⟫_ℝ = lam * ⟪x_v, A x_v⟫_ℝ + (1 - lam) * ⟪x_w, A x_w⟫_ℝ := by
  obtain ⟨y_v, hy_ne, hy_orth⟩ := exists_ne_zero_forall_inner_eq_zero b hRank
  obtain ⟨α, hα⟩ := exists_scalar_smul_inner_eq_of_ne_zero hAsa hApos hy_ne x_v x_w hlam
  refine ⟨α • y_v + (lam • x_v + (1 - lam) • x_w), fun k ↦ ?_, hα⟩
  rw [add_sub_cancel_right, inner_smul_right, hy_orth k, mul_zero]

/-- Nonemptiness of the intersection of the shifted orthogonal subspace `{xTilde | ∀ k,
⟪b k, xTilde - (lam • x_v + (1 - lam) • x_w)⟫_ℝ = 0}` with the sphere
`{xTilde | ‖xTilde‖ ^ 2 = lam * ‖x_v‖ ^ 2 + (1 - lam) * ‖x_w‖ ^ 2}` under the infinite-dimensional
or submaximal-rank condition on `b`. -/
theorem exists_mem_orthogonal_and_norm_sq_eq {m : ℕ} (b : Fin (m + 1) → H)
    (hRank : ¬ FiniteDimensional ℝ H ∨
      (FiniteDimensional ℝ H ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range b)) < Module.finrank ℝ H))
    (x_v x_w : H) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ xTilde : H,
      (∀ k : Fin (m + 1), ⟪b k, xTilde - (lam • x_v + (1 - lam) • x_w)⟫_ℝ = 0) ∧
        ‖xTilde‖ ^ 2 = lam * ‖x_v‖ ^ 2 + (1 - lam) * ‖x_w‖ ^ 2 := by
  have hIdSA : IsSelfAdjoint (ContinuousLinearMap.id ℝ H) := IsSelfAdjoint.one (H →L[ℝ] H)
  obtain ⟨xTilde, horth, hinner⟩ :=
    exists_mem_orthogonal_and_inner_eq_of_isPosDefQuadForm hIdSA isPosDefQuadForm_id b hRank
      x_v x_w hlam
  refine ⟨xTilde, horth, ?_⟩
  simpa only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] using hinner

/-- When a point `xTilde` simultaneously satisfies `‖xTilde‖ ^ 2 ≤ lam * ‖x_v‖ ^ 2 +
(1 - lam) * ‖x_w‖ ^ 2` and `-‖xTilde‖ ^ 2 ≤ -(lam * ‖x_v‖ ^ 2 + (1 - lam) * ‖x_w‖ ^ 2)` (as occurs
when both `‖·‖ ^ 2` and `-‖·‖ ^ 2` appear among the problem functionals), `xTilde` necessarily lies
on the sphere `‖xTilde‖ ^ 2 = lam * ‖x_v‖ ^ 2 + (1 - lam) * ‖x_w‖ ^ 2`. -/
theorem norm_sq_eq_of_le_and_neg_le {E : Type*} [SeminormedAddCommGroup E]
    {xTilde x_v x_w : E} {lam : ℝ}
    (hle : ‖xTilde‖ ^ 2 ≤ lam * ‖x_v‖ ^ 2 + (1 - lam) * ‖x_w‖ ^ 2)
    (hneg : -‖xTilde‖ ^ 2 ≤ -(lam * ‖x_v‖ ^ 2 + (1 - lam) * ‖x_w‖ ^ 2)) :
    ‖xTilde‖ ^ 2 = lam * ‖x_v‖ ^ 2 + (1 - lam) * ‖x_w‖ ^ 2 := by
  linarith

end SphereIntersection

/-! ### Convexity of `Ω₀` for scalar QCQP, Remark 1 specializations, and sharpness -/

section ScalarConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Convexity of the generalized image set of a finite family of weighted scalar quadratic
functionals `x ↦ a k * ⟪x, A x⟫_ℝ + 2 * ⟪b k, x⟫_ℝ + c k` for any self-adjoint operator `A` with
positive definite quadratic form under the infinite-dimensional or submaximal-rank condition on
`b`. -/
theorem convex_generalizedImageSet_weightedScalarQuad {m : ℕ}
    {A : H →L[ℝ] H} (hAsa : IsSelfAdjoint A) (hApos : IsPosDefQuadForm A)
    (a : Fin (m + 1) → ℝ) (b : Fin (m + 1) → H) (c : Fin (m + 1) → ℝ)
    (hRank : ¬ FiniteDimensional ℝ H ∨
      (FiniteDimensional ℝ H ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range b)) < Module.finrank ℝ H)) :
    Convex ℝ (generalizedImageSet (fun k x ↦ a k * ⟪x, A x⟫_ℝ + 2 * ⟪b k, x⟫_ℝ + c k)) := by
  intro v hv w hw lam μ hlam hμ hsum
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rw [zero_add] at hsum
    subst hsum
    simpa using hw
  rcases hμ.eq_or_lt with rfl | hμ_pos
  · rw [add_zero] at hsum
    subst hsum
    simpa using hv
  have hμ_eq : μ = 1 - lam := eq_sub_of_add_eq' hsum
  have hlam_lt : lam < 1 := by linarith
  obtain ⟨x_v, hxv⟩ := mem_generalizedImageSet_iff.mp hv
  obtain ⟨x_w, hxw⟩ := mem_generalizedImageSet_iff.mp hw
  obtain ⟨xTilde, horth, hinner⟩ :=
    exists_mem_orthogonal_and_inner_eq_of_isPosDefQuadForm hAsa hApos b hRank x_v x_w
      ⟨hlam_pos, hlam_lt⟩
  rw [mem_generalizedImageSet_iff]
  refine ⟨xTilde, fun k ↦ ?_⟩
  have hbk : ⟪b k, xTilde⟫_ℝ = lam * ⟪b k, x_v⟫_ℝ + (1 - lam) * ⟪b k, x_w⟫_ℝ := by
    have hsub := horth k
    rw [inner_sub_right, sub_eq_zero, inner_add_right, inner_smul_right, inner_smul_right] at hsub
    exact hsub
  have heq :
      a k * ⟪xTilde, A xTilde⟫_ℝ + 2 * ⟪b k, xTilde⟫_ℝ + c k =
        lam * (a k * ⟪x_v, A x_v⟫_ℝ + 2 * ⟪b k, x_v⟫_ℝ + c k) +
          (1 - lam) * (a k * ⟪x_w, A x_w⟫_ℝ + 2 * ⟪b k, x_w⟫_ℝ + c k) := by
    rw [hinner, hbk]
    ring
  rw [heq, hμ_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hlt_v : lam * (a k * ⟪x_v, A x_v⟫_ℝ + 2 * ⟪b k, x_v⟫_ℝ + c k) < lam * v k :=
    mul_lt_mul_of_pos_left (hxv k) hlam_pos
  have hlt_w : (1 - lam) * (a k * ⟪x_w, A x_w⟫_ℝ + 2 * ⟪b k, x_w⟫_ℝ + c k) < (1 - lam) * w k :=
    mul_lt_mul_of_pos_left (hxw k) (sub_pos.mpr hlam_lt)
  linarith

/-- Convexity of the generalized image set of a finite family of scalar quadratic functionals
`x ↦ a k * ‖x‖ ^ 2 + 2 * ⟪b k, x⟫_ℝ + c k` under the infinite-dimensional or submaximal-rank
condition on `b`. -/
theorem convex_generalizedImageSet_scalarQuad {m : ℕ}
    (a : Fin (m + 1) → ℝ) (b : Fin (m + 1) → H) (c : Fin (m + 1) → ℝ)
    (hRank : ¬ FiniteDimensional ℝ H ∨
      (FiniteDimensional ℝ H ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range b)) < Module.finrank ℝ H)) :
    Convex ℝ (generalizedImageSet (fun k x ↦ a k * ‖x‖ ^ 2 + 2 * ⟪b k, x⟫_ℝ + c k)) := by
  have hIdSA : IsSelfAdjoint (ContinuousLinearMap.id ℝ H) := IsSelfAdjoint.one (H →L[ℝ] H)
  have hconv := convex_generalizedImageSet_weightedScalarQuad hIdSA isPosDefQuadForm_id a b c hRank
  simpa only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] using hconv

/-- For any scalar QCQP problem `S` satisfying `S.RankCondition` and any reference point `xStar`,
the generalized image set `S.toQCQP.omega0 xStar` is convex. -/
theorem ScalarQCQPProblem.convex_omega0 {m : ℕ} (S : ScalarQCQPProblem H m)
    (hRank : S.RankCondition) (xStar : H) :
    Convex ℝ (S.toQCQP.omega0 xStar) := by
  rw [S.toQCQP.omega0_def]
  let a : Fin (m + 1) → ℝ := Fin.cases S.quadCoeffObj S.quadCoeffConstr
  let c : Fin (m + 1) → ℝ := Fin.cases (S.constObj - S.toQCQP.objective xStar) S.constConstr
  have hshift : S.toQCQP.shiftedCollection xStar =
      fun k x ↦ a k * ‖x‖ ^ 2 + 2 * ⟪S.linearCoeffFamily k, x⟫_ℝ + c k := by
    ext k x
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · rw [QCQPProblem.shiftedCollection_zero, S.toQCQP_objective x, S.linearCoeffFamily_zero]
      simp only [a, c, Fin.cases_zero]
      ring
    · rw [QCQPProblem.shiftedCollection_succ, S.toQCQP_constraint i x, S.linearCoeffFamily_succ]
      simp only [a, c, Fin.cases_succ]
  rw [hshift]
  exact convex_generalizedImageSet_scalarQuad a S.linearCoeffFamily c (S.rankCondition_iff.mp hRank)

/-- When the quadratic objective coefficient `S.quadCoeffObj` is nonnegative, `S.toQCQP.objective`
is convex on the whole space `H`. -/
theorem ScalarQCQPProblem.convexOn_univ_objective_of_quadCoeffObj_nonneg {m : ℕ}
    (S : ScalarQCQPProblem H m) (ha : 0 ≤ S.quadCoeffObj) :
    ConvexOn ℝ Set.univ S.toQCQP.objective := by
  rw [S.toQCQP.convexOn_univ_objective_iff, S.toQCQP_quadObj, isNonnegQuadForm_iff]
  intro x
  simp only [selfAdjoint.val_smul, selfAdjoint.val_one, smul_apply, one_apply_eq_self,
    inner_smul_right]
  exact mul_nonneg ha real_inner_self_nonneg

/-- When `S.quadCoeffObj = 0`, the objective functional `S.toQCQP.objective` reduces to the affine
functional `x ↦ 2 * ⟪S.linObj, x⟫_ℝ + S.constObj`. -/
theorem ScalarQCQPProblem.objective_eq_affine_of_quadCoeffObj_eq_zero {m : ℕ}
    (S : ScalarQCQPProblem H m) (ha : S.quadCoeffObj = 0) (x : H) :
    S.toQCQP.objective x = 2 * ⟪S.linObj, x⟫_ℝ + S.constObj := by
  rw [S.toQCQP_objective, ha, zero_mul, zero_add]

/-- When the `k`-th quadratic constraint coefficient `S.quadCoeffConstr k` is nonnegative, the
constraint functional `S.toQCQP.constraint k` is convex on `H`. -/
theorem ScalarQCQPProblem.convexOn_univ_constraint_of_quadCoeffConstr_nonneg {m : ℕ}
    (S : ScalarQCQPProblem H m) {k : Fin m} (ha : 0 ≤ S.quadCoeffConstr k) :
    ConvexOn ℝ Set.univ (S.toQCQP.constraint k) := by
  rw [S.toQCQP.convexOn_univ_constraint_iff k, S.toQCQP_quadConstr k, isNonnegQuadForm_iff]
  intro x
  simp only [selfAdjoint.val_smul, selfAdjoint.val_one, smul_apply, one_apply_eq_self,
    inner_smul_right]
  exact mul_nonneg ha real_inner_self_nonneg

/-- When `S.quadCoeffConstr k = 0`, the `k`-th constraint functional `S.toQCQP.constraint k` reduces
to the affine functional `x ↦ 2 * ⟪S.linConstr k, x⟫_ℝ + S.constConstr k`. -/
theorem ScalarQCQPProblem.constraint_eq_affine_of_quadCoeffConstr_eq_zero {m : ℕ}
    (S : ScalarQCQPProblem H m) {k : Fin m} (ha : S.quadCoeffConstr k = 0) (x : H) :
    S.toQCQP.constraint k x = 2 * ⟪S.linConstr k, x⟫_ℝ + S.constConstr k := by
  rw [S.toQCQP_constraint, ha, zero_mul, zero_add]

/-- Sharpness of the strict dimension inequality in finite dimensions: on `EuclideanSpace ℝ (Fin 1)`
there exists a scalar QCQP problem whose linear coefficient vectors span a subspace of full
dimension `Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))` and whose generalized image set `Ω₀` is not
convex. -/
theorem exists_not_convex_omega0_of_rank_eq_finrank :
    ∃ (S : ScalarQCQPProblem (EuclideanSpace ℝ (Fin 1)) 2)
      (xStar : EuclideanSpace ℝ (Fin 1)),
      Module.finrank ℝ (Submodule.span ℝ (Set.range S.linearCoeffFamily)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) ∧
      ¬ Convex ℝ (S.toQCQP.omega0 xStar) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let S : ScalarQCQPProblem (EuclideanSpace ℝ (Fin 1)) 2 :=
    { quadCoeffObj := -1
      linObj := 0
      constObj := 0
      quadCoeffConstr := ![0, 0]
      linConstr := ![e₀, -e₀]
      constConstr := ![0, 0] }
  refine ⟨S, 0, ?_, ?_⟩
  · have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range S.linearCoeffFamily)) ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) :=
      Submodule.finrank_le _
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      have h10 : (1 : ℝ) = 0 := by
        simpa [e₀] using congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h0
      exact one_ne_zero h10
    have he₀_mem : e₀ ∈ Submodule.span ℝ (Set.range S.linearCoeffFamily) := by
      apply Submodule.subset_span
      refine ⟨(0 : Fin 2).succ, ?_⟩
      rw [S.linearCoeffFamily_succ]
      rfl
    have hne_bot : Submodule.span ℝ (Set.range S.linearCoeffFamily) ≠ ⊥ := by
      intro hbot
      rw [hbot, Submodule.mem_bot] at he₀_mem
      exact he₀_ne he₀_mem
    have : Nontrivial (Submodule.span ℝ (Set.range S.linearCoeffFamily)) :=
      Submodule.nontrivial_iff_ne_bot.mpr hne_bot
    have hpos : 0 < Module.finrank ℝ (Submodule.span ℝ (Set.range S.linearCoeffFamily)) :=
      Module.finrank_pos
    have hdim1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by
      simp
    omega
  · intro hconv
    have hnorm_sq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = x 0 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hinner_e₀ (x : EuclideanSpace ℝ (Fin 1)) : ⟪e₀, x⟫_ℝ = x 0 := by
      simp [e₀, PiLp.inner_apply]
    have he₀_0 : e₀ 0 = 1 := by simp [e₀]
    have hneg_e₀_0 : (-e₀) 0 = -1 := by simp [e₀]
    have hzero_0 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-3 / 4, 9 / 4, -7 / 4]
    let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-3 / 4, -7 / 4, 9 / 4]
    have hv0 : v 0 = -3 / 4 := rfl
    have hv1 : v ((0 : Fin 2).succ) = 9 / 4 := rfl
    have hv2 : v ((1 : Fin 2).succ) = -7 / 4 := rfl
    have hw0 : w 0 = -3 / 4 := rfl
    have hw1 : w ((0 : Fin 2).succ) = -7 / 4 := rfl
    have hw2 : w ((1 : Fin 2).succ) = 9 / 4 := rfl
    have hobj (x : EuclideanSpace ℝ (Fin 1)) : S.toQCQP.objective x = -(x 0 ^ 2) := by
      rw [S.toQCQP_objective x, hnorm_sq x, show S.quadCoeffObj = -1 from rfl,
        show S.linObj = 0 from rfl, show S.constObj = 0 from rfl, inner_zero_left]
      ring
    have hconstr0 (x : EuclideanSpace ℝ (Fin 1)) : S.toQCQP.constraint 0 x = 2 * x 0 := by
      rw [S.toQCQP_constraint 0 x, show S.quadCoeffConstr 0 = 0 from rfl,
        show S.linConstr 0 = e₀ from rfl, show S.constConstr 0 = 0 from rfl, hinner_e₀ x]
      ring
    have hconstr1 (x : EuclideanSpace ℝ (Fin 1)) : S.toQCQP.constraint 1 x = -(2 * x 0) := by
      rw [S.toQCQP_constraint 1 x, show S.quadCoeffConstr 1 = 0 from rfl,
        show S.linConstr 1 = -e₀ from rfl, show S.constConstr 1 = 0 from rfl, inner_neg_left,
        hinner_e₀ x]
      ring
    have hv : v ∈ S.toQCQP.omega0 0 := by
      rw [S.toQCQP.mem_omega0_iff_zero_succ]
      refine ⟨e₀, by rw [hobj e₀, hobj 0, he₀_0, hzero_0, hv0]; norm_num,
        Fin.cases (by rw [hconstr0 e₀, he₀_0, hv1]; norm_num) fun i ↦ ?_⟩
      rw [Subsingleton.elim i 0, show (0 : Fin 1).succ = (1 : Fin 2) from rfl,
        hconstr1 e₀, he₀_0, hv2]
      norm_num
    have hw : w ∈ S.toQCQP.omega0 0 := by
      rw [S.toQCQP.mem_omega0_iff_zero_succ]
      refine ⟨-e₀, by rw [hobj (-e₀), hobj 0, hneg_e₀_0, hzero_0, hw0]; norm_num,
        Fin.cases (by rw [hconstr0 (-e₀), hneg_e₀_0, hw1]; norm_num) fun i ↦ ?_⟩
      rw [Subsingleton.elim i 0, show (0 : Fin 1).succ = (1 : Fin 2) from rfl,
        hconstr1 (-e₀), hneg_e₀_0, hw2]
      norm_num
    have hu : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w ∈ S.toQCQP.omega0 0 :=
      hconv hv hw (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨x, hx0, hxk⟩ := (S.toQCQP.mem_omega0_iff_zero_succ).mp hu
    have h0 : -(x 0 ^ 2) < -3 / 4 := by
      rw [hobj x, hobj 0, hzero_0, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, hv0, hw0] at hx0
      linarith
    have h1 : 2 * x 0 < 1 / 4 := by
      have hk0 := hxk 0
      rw [hconstr0 x, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul, hv1, hw1] at hk0
      linarith
    have h2 : -(2 * x 0) < 1 / 4 := by
      have hk1 := hxk 1
      rw [hconstr1 x, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul, hv2, hw2] at hk1
      linarith
    nlinarith

end ScalarConvexity

/-! ### Positive-definite operator norm and weighted-scalar QCQP convexity -/

section WeightedOperatorNorm

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `normOp A` vanishes at `0`. -/
@[simp]
theorem normOp_zero (A : H →L[ℝ] H) : normOp A 0 = 0 := by
  rw [normOp_def]
  simp

/-- `normOp A` is invariant under negation. -/
@[simp]
theorem normOp_neg (A : H →L[ℝ] H) (x : H) : normOp A (-x) = normOp A x := by
  rw [normOp_def, normOp_def, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Absolute homogeneity of `normOp A` with respect to real scalars:
`normOp A (c • x) = |c| * normOp A x`. -/
theorem normOp_smul (A : H →L[ℝ] H) (c : ℝ) (x : H) :
    normOp A (c • x) = |c| * normOp A x := by
  rw [normOp_def, normOp_def, map_smul, real_inner_smul_left, real_inner_smul_right,
    show c * (c * ⟪x, A x⟫_ℝ) = c ^ 2 * ⟪x, A x⟫_ℝ by ring, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- When `A` has a positive definite quadratic form, `normOp A x = 0` if and only if `x = 0`. -/
theorem normOp_eq_zero_iff {A : H →L[ℝ] H} (hA : IsPosDefQuadForm A) {x : H} :
    normOp A x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ hx ▸ normOp_zero A⟩
  by_contra hx
  have hpos : 0 < ⟪x, A x⟫_ℝ := isPosQuadForm_iff.mp hA.isPosQuadForm x hx
  rw [normOp_def, Real.sqrt_eq_zero (isNonnegQuadForm_iff.mp hA.isNonnegQuadForm x)] at h0
  linarith

/-- When `A` has a positive definite quadratic form, `0 < normOp A x` if and only if `x ≠ 0`. -/
theorem normOp_pos_iff {A : H →L[ℝ] H} (hA : IsPosDefQuadForm A) {x : H} :
    0 < normOp A x ↔ x ≠ 0 := by
  rw [← not_iff_not, not_not, ← normOp_eq_zero_iff hA]
  exact ⟨fun h ↦ le_antisymm (not_lt.mp h) (normOp_nonneg A x), fun h ↦ by linarith⟩

private lemma abs_half_symm_inner_le_normOp_mul {A : H →L[ℝ] H} (hAnn : IsNonnegQuadForm A)
    (x y : H) :
    |(⟪x, A y⟫_ℝ + ⟪y, A x⟫_ℝ) / 2| ≤ normOp A x * normOp A y := by
  let a : ℝ := ⟪y, A y⟫_ℝ
  let b : ℝ := (⟪x, A y⟫_ℝ + ⟪y, A x⟫_ℝ) / 2
  let c : ℝ := ⟪x, A x⟫_ℝ
  have ha : 0 ≤ a := isNonnegQuadForm_iff.mp hAnn y
  have hc : 0 ≤ c := isNonnegQuadForm_iff.mp hAnn x
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := by
    intro t
    have ht : 0 ≤ ⟪x + t • y, A (x + t • y)⟫_ℝ := isNonnegQuadForm_iff.mp hAnn (x + t • y)
    have hexp : ⟪x + t • y, A (x + t • y)⟫_ℝ = a * t ^ 2 + 2 * b * t + c := by
      simp only [a, b, c, map_add, map_smul, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right]
      ring
    linarith
  have hbsq : b ^ 2 ≤ c * a := by
    rcases ha.eq_or_lt with ha0 | ha_pos
    · have hb0 : b = 0 := by
        by_contra hbne
        have ht := hquad (-(c + 1) / (2 * b))
        rw [← ha0, zero_mul, zero_add] at ht
        have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hbne
        rw [mul_div_cancel₀ _ h2b] at ht
        linarith
      rw [hb0, ← ha0]
      norm_num
    · have ht := hquad (-b / a)
      have hmul : 0 ≤ a * (a * (-b / a) ^ 2 + 2 * b * (-b / a) + c) :=
        mul_nonneg ha_pos.le ht
      have hsimp : a * (a * (-b / a) ^ 2 + 2 * b * (-b / a) + c) = c * a - b ^ 2 := by
        field_simp [ha_pos.ne']
        ring
      linarith
  rw [← Real.sqrt_sq_eq_abs, normOp_def, normOp_def, ← Real.sqrt_mul hc]
  exact Real.sqrt_le_sqrt hbsq

/-- Triangle inequality for the operator seminorm `normOp A` whenever `A` has a nonnegative
quadratic form: `normOp A (x + y) ≤ normOp A x + normOp A y`. -/
theorem normOp_add_le {A : H →L[ℝ] H} (hAnn : IsNonnegQuadForm A) (x y : H) :
    normOp A (x + y) ≤ normOp A x + normOp A y := by
  have hcs := abs_half_symm_inner_le_normOp_mul hAnn x y
  have hcross : ⟪x, A y⟫_ℝ + ⟪y, A x⟫_ℝ ≤ 2 * (normOp A x * normOp A y) := by
    have hle_abs : (⟪x, A y⟫_ℝ + ⟪y, A x⟫_ℝ) / 2 ≤ |(⟪x, A y⟫_ℝ + ⟪y, A x⟫_ℝ) / 2| :=
      le_abs_self _
    linarith
  have hexp : ⟪x + y, A (x + y)⟫_ℝ =
      normOp A x ^ 2 + (⟪x, A y⟫_ℝ + ⟪y, A x⟫_ℝ) + normOp A y ^ 2 := by
    rw [normOp_sq_of_isNonnegQuadForm hAnn x, normOp_sq_of_isNonnegQuadForm hAnn y, map_add,
      inner_add_left, inner_add_right, inner_add_right]
    ring
  have hsq_le : ⟪x + y, A (x + y)⟫_ℝ ≤ (normOp A x + normOp A y) ^ 2 := by
    linarith [show (normOp A x + normOp A y) ^ 2 =
      normOp A x ^ 2 + 2 * (normOp A x * normOp A y) + normOp A y ^ 2 by ring]
  have hsum_nn : 0 ≤ normOp A x + normOp A y := add_nonneg (normOp_nonneg A x) (normOp_nonneg A y)
  rw [normOp_def, ← Real.sqrt_sq hsum_nn]
  exact Real.sqrt_le_sqrt hsq_le

/-- Subadditivity of `normOp A` on differences whenever `A` has a nonnegative quadratic form. -/
theorem normOp_sub_le {A : H →L[ℝ] H} (hAnn : IsNonnegQuadForm A) (x y : H) :
    normOp A (x - y) ≤ normOp A x + normOp A y := by
  rw [sub_eq_add_neg, ← normOp_neg A y]
  exact normOp_add_le hAnn x (-y)

end InnerProduct

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Operator Cauchy-Schwarz inequality for a self-adjoint operator `A` with nonnegative quadratic
form: `|⟪x, A y⟫_ℝ| ≤ normOp A x * normOp A y`. -/
theorem inner_le_normOp_mul_normOp {A : H →L[ℝ] H} (hAsa : IsSelfAdjoint A)
    (hAnn : IsNonnegQuadForm A) (x y : H) :
    |⟪x, A y⟫_ℝ| ≤ normOp A x * normOp A y := by
  have hsym : ⟪y, A x⟫_ℝ = ⟪x, A y⟫_ℝ :=
    (real_inner_comm (A x) y).trans (hAsa.isSymmetric x y)
  have hcs := abs_half_symm_inner_le_normOp_mul hAnn x y
  rwa [hsym, add_self_div_two] at hcs

/-- For any weighted-scalar QCQP problem `W` whose base operator `W.baseOp` has a positive definite
quadratic form and which satisfies `W.RankCondition`, the generalized image set
`W.toQCQP.omega0 xStar` is convex at every reference point `xStar : H`. -/
theorem WeightedScalarQCQPProblem.convex_omega0 {m : ℕ} (W : WeightedScalarQCQPProblem H m)
    (hA : IsPosDefQuadForm (W.baseOp : H →L[ℝ] H)) (hRank : W.RankCondition) (xStar : H) :
    Convex ℝ (W.toQCQP.omega0 xStar) := by
  rw [W.toQCQP.omega0_def]
  let a : Fin (m + 1) → ℝ := Fin.cases W.quadCoeffObj W.quadCoeffConstr
  let c : Fin (m + 1) → ℝ := Fin.cases (W.constObj - W.toQCQP.objective xStar) W.constConstr
  have hshift : W.toQCQP.shiftedCollection xStar =
      fun k x ↦
        a k * ⟪x, (W.baseOp : H →L[ℝ] H) x⟫_ℝ + 2 * ⟪W.linearCoeffFamily k, x⟫_ℝ + c k := by
    ext k x
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · rw [QCQPProblem.shiftedCollection_zero, W.toQCQP_objective x, W.linearCoeffFamily_zero]
      simp only [a, c, Fin.cases_zero]
      ring
    · rw [QCQPProblem.shiftedCollection_succ, W.toQCQP_constraint i x, W.linearCoeffFamily_succ]
      simp only [a, c, Fin.cases_succ]
  rw [hshift]
  exact convex_generalizedImageSet_weightedScalarQuad (selfAdjoint.isSelfAdjoint (x := W.baseOp))
    hA a W.linearCoeffFamily c (W.rankCondition_iff.mp hRank)

end Hilbert

end WeightedOperatorNorm

end Papers.arxiv_2302_07004
