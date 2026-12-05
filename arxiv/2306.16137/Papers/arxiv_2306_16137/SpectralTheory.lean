/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Karamehmedović, Faouzi Triki,
   "Localization and the landscape function for regular Sturm-Liouville operators",
   arXiv:2306.16137, https://arxiv.org/abs/2306.16137. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16137.Defs

import PaperLib.Analysis.Spectral.CompactCoercive
import TauCeti.Analysis.Sobolev.W1p.Truncation

/-!
# Spectral Theory, First Eigenfunction Positivity, and Landscape Bounds

Spectral decomposition, eigenspace simplicity, first eigenfunction strict interior positivity, and
the fundamental landscape lower bound for regular Sturm–Liouville operators
`op : SturmLiouville.RegularOperator 0 L`, proved under standard Lean axioms.

## Main declarations

* `eq_smul_of_isWeakEigenpair`: simplicity (`finrank = 1`) of every weak eigenspace.
* `exists_strictMono_spectral_basis`: `ℕ`-indexed Hilbert basis of `op.WeightedL2` with strictly
  increasing positive eigenvalues `eigval 0 < eigval 1 < ... → ∞`, weak eigenfunctions `eigvec n`,
  and the diagonal series expansion of `op.solutionOp`.
* `eigenspaceProj_eq_inner_smul`, `eigenspaceProj_eq_repr_smul`, `norm_eigenspaceProj_eq_abs_repr`,
  `eigenspaceProj_idempotent`, `eigenspaceProj_symmetric`, `inner_eigenspaceProj`,
  `inner_eigenspaceProj_eq_zero_of_ne`: canonical spectral projection API for `eigenspaceProj`.
* `solutionOp_basis_apply`, `solutionOp_iterate_hasSum`, `repr_solutionOp_iterate`,
  `hasSum_energyForm_solutionMap`, `energyForm_solutionMap_eq_tsum`,
  `energyForm_solutionMap_tail_le`, `norm_solutionOp_iterate_tail_le`: iterated operator
  expansions and spectral tail bounds.
* `eigval_zero_mul_norm_sq_le_energyForm`, `eq_smul_of_energyForm_eq_eigval_zero`: variational
  Rayleigh characterization of the lowest eigenvalue `eigval 0` and equality rigidity.
* `exists_abs_intervalW120`, `exists_pos_first_eigenfunction`, `eigenspaceProj_constOne_ne_zero`,
  `norm_eigenspaceProj_constOne_pos_of_pos`: positivity of the first eigenfunction `φ₁ > 0` on
  `(0, L)` and nonvanishing of `P₁ 1`.
* `abs_repFn_le_mul_landscape`, `one_le_eigval_mul_supNormOn_landscape`: pointwise and uniform
  landscape bounds `|φ x| ≤ λ ‖φ‖_∞ ℓ x` and `1 ≤ λ ‖ℓ‖_∞`.

## Source correspondence

Formalizes the spectral prerequisites and landscape positivity results in
`main.tex` (`arXiv:2306.16137`), Section 1 (lines 31–44, 163–204)
and Section 4 (lines 403–460).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2306_16137

/-! ### 1. Eigenspace Simplicity and Strictly Monotone Spectral Basis -/

section SpectralBasis

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma energyForm_smul_left {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (c : ℝ)
    (u v : SturmLiouville.IntervalW120 0 L) :
    op.energyForm (c • u) v = c * op.energyForm u v :=
  congrArg (· v) (op.energyForm.map_smul c u)

private lemma eq_smul_of_weakEigenpair_eq {L : ℝ} {op : SturmLiouville.RegularOperator 0 L}
    {lam : ℝ} {u₁ u₂ : SturmLiouville.IntervalW120 0 L}
    (hu₁ : IsWeakEigenpair op lam u₁)
    (hu₂ : ∀ v : SturmLiouville.IntervalW120 0 L,
      op.energyForm u₂ v = lam * ⟪op.valueWeightedL u₂, op.valueWeightedL v⟫_ℝ) :
    ∃ c : ℝ, u₂ = c • u₁ := by
  rw [isWeakEigenpair_iff] at hu₁
  obtain ⟨v₁, _, hv₁⟩ := op.isSturmLiouvilleSolOn_of_weakEigenpair hu₁.2
  obtain ⟨v₂, _, hv₂⟩ := op.isSturmLiouvilleSolOn_of_weakEigenpair hu₂
  simp_rw [← repFn_def] at hv₁ hv₂
  have hq_cont : ContinuousOn (fun x ↦ lam * op.w x - op.q x) (Icc 0 L) :=
    (continuousOn_const.mul op.hw_cont).sub op.hq_cont
  have h0_mem : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr op.hab.le
  have hne := exists_repFn_ne_zero_of_ne_zero op hu₁.1
  have hv₁0 : v₁ 0 ≠ 0 :=
    ODE.quasiDeriv_ne_zero_of_eq_zero op.hp_cont hq_cont hv₁ hne h0_mem (repFn_left op.hab u₁)
  let c : ℝ := v₂ 0 / v₁ 0
  have hdiff :
      ODE.IsSturmLiouvilleSolOn op.p (fun x ↦ lam * op.w x - op.q x)
        (fun x ↦ repFn op.hab u₂ x - c * repFn op.hab u₁ x)
        (fun x ↦ v₂ x - c * v₁ x) (Icc 0 L) :=
    hv₂.sub (hv₁.const_mul c)
  have hzero := ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn op.hp_cont hq_cont hdiff h0_mem
    (by rw [repFn_left, repFn_left, mul_zero, sub_zero])
    (by dsimp only [c]; rw [div_mul_cancel₀ _ hv₁0, sub_self])
  refine ⟨c, sub_eq_zero.mp (Subtype.ext (TauCeti.W1p.intervalRepresentativeL_injective op.hab ?_))⟩
  ext x
  have h1 : repFn op.hab (u₂ - c • u₁) x.1 = 0 := by
    rw [repFn_sub, repFn_smul]
    exact (hzero x.1 x.2).1
  rw [repFn_apply, projIcc_of_mem op.hab.le x.2] at h1
  simpa only [Submodule.coe_zero, map_zero, ContinuousMap.zero_apply] using h1

/-- Simplicity of every weak eigenspace of `op : RegularOperator 0 L`: any two weak eigenfunctions
with the same eigenvalue `lam` are scalar multiples of each other. -/
theorem eq_smul_of_isWeakEigenpair {L : ℝ} {op : SturmLiouville.RegularOperator 0 L}
    {lam : ℝ} {u₁ u₂ : SturmLiouville.IntervalW120 0 L}
    (hu₁ : IsWeakEigenpair op lam u₁) (hu₂ : IsWeakEigenpair op lam u₂) :
    ∃ c : ℝ, u₂ = c • u₁ :=
  eq_smul_of_weakEigenpair_eq hu₁ ((isWeakEigenpair_iff op lam u₂).mp hu₂).2

/-- Existence of a complete `ℕ`-indexed orthonormal eigenbasis of `op.WeightedL2` with strictly
increasing positive eigenvalues diverging to `+∞` and diagonal expansion of `op.solutionOp`. -/
theorem exists_strictMono_spectral_basis {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    ∃ (basis : HilbertBasis ℕ ℝ op.WeightedL2) (eigval : ℕ → ℝ)
      (eigvec : ℕ → SturmLiouville.IntervalW120 0 L),
      (∀ n, 0 < eigval n) ∧
      StrictMono eigval ∧
      Tendsto eigval atTop atTop ∧
      (∀ n, op.valueWeightedL (eigvec n) = basis n) ∧
      (∀ n, IsWeakEigenpair op (eigval n) (eigvec n)) ∧
      (∀ f : op.WeightedL2,
        HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f)) := by
  obtain ⟨basis, eigval, eigvec, hpos, hmono, htend, hval, heq, hsum⟩ :=
    op.isCoercive_energyForm.exists_hilbertBasis_nat_forall_apply_eq_smul_inner
      op.isCompactOperator_valueWeightedL op.denseRange_valueWeightedL op.energyForm_comm
      op.not_finiteDimensional_weightedL2
  have heig : ∀ n, IsWeakEigenpair op (eigval n) (eigvec n) := fun n ↦ by
    rw [isWeakEigenpair_iff]
    refine ⟨fun h0 ↦ ?_, heq n⟩
    have hb := hval n
    rw [h0, map_zero] at hb
    have hnorm := basis.orthonormal.1 n
    rw [← hb, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hstrict : StrictMono eigval := by
    intro m n hmn
    refine lt_of_le_of_ne (hmono hmn.le) fun hEq ↦ ?_
    have heig_n : IsWeakEigenpair op (eigval m) (eigvec n) := hEq ▸ heig n
    obtain ⟨c, hc⟩ := eq_smul_of_isWeakEigenpair (heig m) heig_n
    have hbc : basis n = c • basis m := by
      rw [← hval n, hc, op.valueWeightedL.map_smul, hval m]
    have horth : ⟪basis m, basis n⟫_ℝ = 0 := basis.orthonormal.2 hmn.ne
    have hnorm_m : ⟪basis m, basis m⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, basis.orthonormal.1 m, one_pow]
    rw [hbc, real_inner_smul_right, hnorm_m, mul_one] at horth
    have hnorm_n := basis.orthonormal.1 n
    rw [hbc, horth, zero_smul, norm_zero] at hnorm_n
    exact zero_ne_one hnorm_n
  refine ⟨basis, eigval, eigvec, hpos, hstrict, htend, hval, heig, fun f ↦ ?_⟩
  simpa only [← op.solutionOp_def] using hsum f

end SpectralBasis

/-! ### 2. Canonical Spectral Projections and Iterated `solutionOp` Expansions -/

section ProjectionsAndIterates

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Evaluation of `eigenspaceProj op lam` when `e = op.valueWeightedL u` is a unit vector for a
weak eigenpair `(lam, u)`: `eigenspaceProj op lam f = ⟪e, f⟫_ℝ • e`. -/
theorem eigenspaceProj_eq_inner_smul {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {lam : ℝ} {u : SturmLiouville.IntervalW120 0 L} {e : op.WeightedL2}
    (he : ‖e‖ = 1) (hu_eq : op.valueWeightedL u = e) (hu : IsWeakEigenpair op lam u)
    (f : op.WeightedL2) :
    eigenspaceProj op lam f = ⟪e, f⟫_ℝ • e := by
  have hlam : 0 < lam := hu.pos
  rw [eigenspaceProj_def]
  dsimp only
  have he_mem : e ∈ LinearMap.ker
      ((op.solutionOp - lam⁻¹ • ContinuousLinearMap.id ℝ op.WeightedL2 :
        op.WeightedL2 →L[ℝ] op.WeightedL2) : op.WeightedL2 →ₗ[ℝ] op.WeightedL2) := by
    have hmap : lam⁻¹ • u = op.solutionMap e := by
      refine op.isCoercive_energyForm.eq_formSolutionMap op.valueWeightedL fun v ↦ ?_
      rw [energyForm_smul_left, ((isWeakEigenpair_iff _ _ _).mp hu).2 v, hu_eq,
        inv_mul_cancel_left₀ hlam.ne']
    have hsol : op.solutionOp e = lam⁻¹ • e := by
      rw [op.solutionOp_apply, ← hmap, op.valueWeightedL.map_smul, hu_eq]
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, hsol, sub_self]
  have hker_le : LinearMap.ker
      ((op.solutionOp - lam⁻¹ • ContinuousLinearMap.id ℝ op.WeightedL2 :
        op.WeightedL2 →L[ℝ] op.WeightedL2) : op.WeightedL2 →ₗ[ℝ] op.WeightedL2) ≤ ℝ ∙ e := by
    intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, sub_eq_zero] at hx
    let u' : SturmLiouville.IntervalW120 0 L := lam • op.solutionMap x
    have hu'_val : op.valueWeightedL u' = x := by
      change op.valueWeightedL (lam • op.solutionMap x) = x
      rw [op.valueWeightedL.map_smul, ← op.solutionOp_apply, hx, smul_smul,
        mul_inv_cancel₀ hlam.ne', one_smul]
    have hu'_eq : ∀ v : SturmLiouville.IntervalW120 0 L,
        op.energyForm u' v = lam * ⟪op.valueWeightedL u', op.valueWeightedL v⟫_ℝ := fun v ↦ by
      change op.energyForm (lam • op.solutionMap x) v =
        lam * ⟪op.valueWeightedL u', op.valueWeightedL v⟫_ℝ
      rw [energyForm_smul_left, op.apply_solutionMap, hu'_val]
    obtain ⟨c, hc⟩ := eq_smul_of_weakEigenpair_eq hu hu'_eq
    rw [Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    rw [← hu'_val, hc, op.valueWeightedL.map_smul, hu_eq]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.smul_mem _ _ he_mem)
    fun w hw ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hker_le hw)
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [real_inner_smul_right, inner_sub_left, real_inner_smul_left, hee, mul_one,
    real_inner_comm f e, sub_self, mul_zero]

/-- Canonical action of `eigenspaceProj` on any spectral basis `(basis, eigval, eigvec)`:
`eigenspaceProj op (eigval j) f = basis.repr f j • basis j`. -/
theorem eigenspaceProj_eq_repr_smul {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    {eigvec : ℕ → SturmLiouville.IntervalW120 0 L}
    (hval : ∀ n, op.valueWeightedL (eigvec n) = basis n)
    (heig : ∀ n, IsWeakEigenpair op (eigval n) (eigvec n))
    (j : ℕ) (f : op.WeightedL2) :
    eigenspaceProj op (eigval j) f = basis.repr f j • basis j := by
  rw [basis.repr_apply_apply]
  exact eigenspaceProj_eq_inner_smul op (basis.orthonormal.1 j) (hval j) (heig j) f

/-- Norm of `eigenspaceProj op (eigval j) f` in terms of the spectral coefficient. -/
theorem norm_eigenspaceProj_eq_abs_repr {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    {eigvec : ℕ → SturmLiouville.IntervalW120 0 L}
    (hval : ∀ n, op.valueWeightedL (eigvec n) = basis n)
    (heig : ∀ n, IsWeakEigenpair op (eigval n) (eigvec n))
    (j : ℕ) (f : op.WeightedL2) :
    ‖eigenspaceProj op (eigval j) f‖ = |basis.repr f j| := by
  rw [eigenspaceProj_eq_repr_smul op basis hval heig j f, norm_smul, basis.orthonormal.1 j, mul_one,
    Real.norm_eq_abs]

/-- Idempotency of `eigenspaceProj op lam`. -/
theorem eigenspaceProj_idempotent {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (lam : ℝ)
    (f : op.WeightedL2) :
    eigenspaceProj op lam (eigenspaceProj op lam f) = eigenspaceProj op lam f := by
  rw [eigenspaceProj_def]
  dsimp only
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ f)

/-- Self-adjointness of `eigenspaceProj op lam`. -/
theorem eigenspaceProj_symmetric {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (lam : ℝ)
    (f g : op.WeightedL2) :
    ⟪eigenspaceProj op lam f, g⟫_ℝ = ⟪f, eigenspaceProj op lam g⟫_ℝ := by
  rw [eigenspaceProj_def]
  dsimp only
  exact Submodule.inner_starProjection_left_eq_right _ f g

/-- Inner product identity for `eigenspaceProj op lam`. -/
theorem inner_eigenspaceProj {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (lam : ℝ)
    (f g : op.WeightedL2) :
    ⟪eigenspaceProj op lam f, eigenspaceProj op lam g⟫_ℝ = ⟪eigenspaceProj op lam f, g⟫_ℝ := by
  rw [eigenspaceProj_symmetric, eigenspaceProj_idempotent, eigenspaceProj_symmetric]

/-- Mutual orthogonality of `eigenspaceProj` for distinct spectral parameters `lam₁ ≠ lam₂`. -/
theorem inner_eigenspaceProj_eq_zero_of_ne {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂) (f g : op.WeightedL2) :
    ⟪eigenspaceProj op lam₁ f, eigenspaceProj op lam₂ g⟫_ℝ = 0 := by
  let x := eigenspaceProj op lam₁ f
  let y := eigenspaceProj op lam₂ g
  have hx : op.solutionOp x = lam₁⁻¹ • x := by
    have hx_mem : x ∈ LinearMap.ker
        ((op.solutionOp - lam₁⁻¹ • ContinuousLinearMap.id ℝ op.WeightedL2 :
          op.WeightedL2 →L[ℝ] op.WeightedL2) : op.WeightedL2 →ₗ[ℝ] op.WeightedL2) := by
      dsimp only [x]
      rw [eigenspaceProj_def]
      exact Submodule.starProjection_apply_mem _ f
    exact sub_eq_zero.mp hx_mem
  have hy : op.solutionOp y = lam₂⁻¹ • y := by
    have hy_mem : y ∈ LinearMap.ker
        ((op.solutionOp - lam₂⁻¹ • ContinuousLinearMap.id ℝ op.WeightedL2 :
          op.WeightedL2 →L[ℝ] op.WeightedL2) : op.WeightedL2 →ₗ[ℝ] op.WeightedL2) := by
      dsimp only [y]
      rw [eigenspaceProj_def]
      exact Submodule.starProjection_apply_mem _ g
    exact sub_eq_zero.mp hy_mem
  rcases eq_or_ne lam₁ 0 with rfl | h1
  · rw [inv_zero, zero_smul] at hx
    have hx0 : x = 0 := op.injective_solutionOp (hx.trans (ContinuousLinearMap.map_zero _).symm)
    change ⟪x, y⟫_ℝ = 0
    rw [hx0, inner_zero_left]
  rcases eq_or_ne lam₂ 0 with rfl | h2
  · rw [inv_zero, zero_smul] at hy
    have hy0 : y = 0 := op.injective_solutionOp (hy.trans (ContinuousLinearMap.map_zero _).symm)
    change ⟪x, y⟫_ℝ = 0
    rw [hy0, inner_zero_right]
  have hsymm : ⟪op.solutionOp x, y⟫_ℝ = ⟪x, op.solutionOp y⟫_ℝ := op.isSymmetric_solutionOp x y
  rw [hx, hy, real_inner_smul_left, real_inner_smul_right] at hsymm
  have hinv_ne : lam₁⁻¹ - lam₂⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_injective.ne hne)
  have hprod : (lam₁⁻¹ - lam₂⁻¹) * ⟪x, y⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.mp hprod).resolve_left hinv_ne

/-- Action of `op.solutionOp` on each spectral basis vector `basis j`. -/
theorem solutionOp_basis_apply {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    (hsum : ∀ f : op.WeightedL2,
      HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f))
    (j : ℕ) :
    op.solutionOp (basis j) = (eigval j)⁻¹ • basis j := by
  have hsingle : HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr (basis j) n • basis n)
      ((eigval j)⁻¹ • basis j) := by
    have h1 : basis.repr (basis j) j = 1 := by
      rw [basis.repr_apply_apply, real_inner_self_eq_norm_sq, basis.orthonormal.1 j, one_pow]
    refine (hasSum_single j fun n hn ↦ ?_).trans_eq ?_
    · have h0 : basis.repr (basis j) n = 0 := by
        rw [basis.repr_apply_apply]
        exact basis.orthonormal.2 hn
      rw [h0, zero_smul, smul_zero]
    · rw [h1, one_smul]
  exact (hsum (basis j)).unique hsingle

/-- Spectral series expansion for the `k`-th iterate `(op.solutionOp^[k]) f`. -/
theorem solutionOp_iterate_hasSum {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    (hsum : ∀ f : op.WeightedL2,
      HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f))
    (k : ℕ) (f : op.WeightedL2) :
    HasSum (fun n ↦ (eigval n)⁻¹ ^ k • basis.repr f n • basis n)
      ((op.solutionOp^[k]) f) := by
  induction k with
  | zero => simpa only [pow_zero, one_smul, Function.iterate_zero, id_eq] using basis.hasSum_repr f
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine (op.solutionOp.hasSum ih).congr_fun fun n ↦ ?_
      rw [op.solutionOp.map_smul, op.solutionOp.map_smul, solutionOp_basis_apply op basis hsum n,
        ← mul_smul, ← mul_smul, ← mul_smul]
      refine congrArg (fun r : ℝ ↦ r • basis n) ?_
      rw [pow_succ']
      ring

/-- Spectral coordinate formula for `(op.solutionOp^[k]) f`. -/
theorem repr_solutionOp_iterate {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    (hsum : ∀ f : op.WeightedL2,
      HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f))
    (k : ℕ) (f : op.WeightedL2) (j : ℕ) :
    basis.repr ((op.solutionOp^[k]) f) j = (eigval j)⁻¹ ^ k * basis.repr f j := by
  rw [basis.repr_apply_apply]
  have h1 := (innerSL ℝ (basis j)).hasSum (solutionOp_iterate_hasSum op basis hsum k f)
  have h2 : HasSum (fun n ↦ ⟪basis j, (eigval n)⁻¹ ^ k • basis.repr f n • basis n⟫_ℝ)
      ((eigval j)⁻¹ ^ k * basis.repr f j) := by
    refine (hasSum_single j fun n hn ↦ ?_).trans_eq ?_
    · rw [real_inner_smul_right, real_inner_smul_right, basis.orthonormal.2 hn.symm, mul_zero,
        mul_zero]
    · have hjj : ⟪basis j, basis j⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, basis.orthonormal.1 j, one_pow]
      rw [real_inner_smul_right, real_inner_smul_right, hjj, mul_one]
  exact h1.unique h2

/-- Parseval identity in `HasSum` form for `basis : HilbertBasis ℕ ℝ op.WeightedL2`. -/
private lemma hasSum_sq_repr {L : ℝ} {op : SturmLiouville.RegularOperator 0 L}
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) (g : op.WeightedL2) :
    HasSum (fun n ↦ basis.repr g n ^ 2) (‖g‖ ^ 2) := by
  have h := basis.hasSum_inner_mul_inner g g
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun n ↦ ?_
  have h1 : ⟪g, basis n⟫_ℝ = basis.repr g n := by
    rw [real_inner_comm, basis.repr_apply_apply]
  have h2 : ⟪basis n, g⟫_ℝ = basis.repr g n := (basis.repr_apply_apply g n).symm
  rw [h1, h2, sq]

/-- `HasSum` spectral formula for the energy `op.energyForm (op.solutionMap g) (op.solutionMap g)`.
-/
theorem hasSum_energyForm_solutionMap {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    (hsum : ∀ f : op.WeightedL2,
      HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f))
    (g : op.WeightedL2) :
    HasSum (fun n ↦ (eigval n)⁻¹ * basis.repr g n ^ 2)
      (op.energyForm (op.solutionMap g) (op.solutionMap g)) := by
  have heq : op.energyForm (op.solutionMap g) (op.solutionMap g) = ⟪g, op.solutionOp g⟫_ℝ := by
    rw [op.apply_solutionMap, ← op.solutionOp_apply]
  rw [heq]
  refine ((innerSL ℝ g).hasSum (hsum g)).congr_fun fun n ↦ ?_
  have h1 : ⟪g, basis n⟫_ℝ = basis.repr g n := by
    rw [real_inner_comm, basis.repr_apply_apply]
  rw [innerSL_apply_apply, real_inner_smul_right, real_inner_smul_right, h1, ← sq]

/-- Spectral `tsum` formula for `op.energyForm (op.solutionMap g) (op.solutionMap g)`. -/
theorem energyForm_solutionMap_eq_tsum {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    (hsum : ∀ f : op.WeightedL2,
      HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f))
    (g : op.WeightedL2) :
    op.energyForm (op.solutionMap g) (op.solutionMap g) =
      ∑' n, (eigval n)⁻¹ * basis.repr g n ^ 2 :=
  (hasSum_energyForm_solutionMap op basis hsum g).tsum_eq.symm

/-- Tail bound for the quadratic energy form of `op.solutionMap g` when `g` is orthogonal to the
first `m` modes. -/
theorem energyForm_solutionMap_tail_le {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    (hpos : ∀ n, 0 < eigval n) (hmono : Monotone eigval)
    (hsum : ∀ f : op.WeightedL2,
      HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f))
    {m : ℕ} {g : op.WeightedL2} (htail : ∀ n < m, basis.repr g n = 0) :
    op.energyForm (op.solutionMap g) (op.solutionMap g) ≤ (eigval m)⁻¹ * ‖g‖ ^ 2 := by
  have hL := hasSum_energyForm_solutionMap op basis hsum g
  have hR := (hasSum_sq_repr basis g).mul_left (eigval m)⁻¹
  refine hasSum_le (fun n ↦ ?_) hL hR
  rcases lt_or_ge n m with hnm | hmn
  · rw [htail n hnm, zero_pow two_ne_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (inv_anti₀ (hpos m) (hmono hmn)) (sq_nonneg _)

/-- Norm tail bound for `(op.solutionOp^[k]) g` when `g` is orthogonal to the first `m` modes. -/
theorem norm_solutionOp_iterate_tail_le {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    (hpos : ∀ n, 0 < eigval n) (hmono : Monotone eigval)
    (hsum : ∀ f : op.WeightedL2,
      HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f))
    {m : ℕ} (k : ℕ) {g : op.WeightedL2} (htail : ∀ n < m, basis.repr g n = 0) :
    ‖(op.solutionOp^[k]) g‖ ≤ (eigval m)⁻¹ ^ k * ‖g‖ := by
  have hL : HasSum (fun n ↦ ((eigval n)⁻¹ ^ k * basis.repr g n) ^ 2)
      (‖(op.solutionOp^[k]) g‖ ^ 2) :=
    (hasSum_sq_repr basis ((op.solutionOp^[k]) g)).congr_fun fun n ↦ by
      rw [repr_solutionOp_iterate op basis hsum k g n]
  have hR : HasSum (fun n ↦ ((eigval m)⁻¹ ^ k) ^ 2 * basis.repr g n ^ 2)
      (((eigval m)⁻¹ ^ k) ^ 2 * ‖g‖ ^ 2) :=
    (hasSum_sq_repr basis g).mul_left _
  have hsq : ‖(op.solutionOp^[k]) g‖ ^ 2 ≤ ((eigval m)⁻¹ ^ k * ‖g‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun n ↦ ?_) hL hR
    rcases lt_or_ge n m with hnm | hmn
    · rw [htail n hnm, mul_zero, zero_pow two_ne_zero, mul_zero]
    · rw [mul_pow]
      have hinv : (eigval n)⁻¹ ≤ (eigval m)⁻¹ := inv_anti₀ (hpos m) (hmono hmn)
      have hpow : (eigval n)⁻¹ ^ k ≤ (eigval m)⁻¹ ^ k :=
        pow_le_pow_left₀ (inv_nonneg.mpr (hpos n).le) hinv k
      have hpow2 : ((eigval n)⁻¹ ^ k) ^ 2 ≤ ((eigval m)⁻¹ ^ k) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (inv_nonneg.mpr (hpos n).le) k) hpow 2
      exact mul_le_mul_of_nonneg_right hpow2 (sq_nonneg _)
  have hnonneg : 0 ≤ (eigval m)⁻¹ ^ k * ‖g‖ :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr (hpos m).le) k) (norm_nonneg g)
  nlinarith [norm_nonneg ((op.solutionOp^[k]) g), hnonneg]

end ProjectionsAndIterates

/-! ### 3. Variational Rayleigh Characterization and First Eigenfunction Positivity -/

section FirstEigenfunction

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma energyForm_sub_left {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (u₁ u₂ v : SturmLiouville.IntervalW120 0 L) :
    op.energyForm (u₁ - u₂) v = op.energyForm u₁ v - op.energyForm u₂ v :=
  congrArg (· v) (op.energyForm.map_sub u₁ u₂)

private lemma energyForm_sub_right {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (u v₁ v₂ : SturmLiouville.IntervalW120 0 L) :
    op.energyForm u (v₁ - v₂) = op.energyForm u v₁ - op.energyForm u v₂ :=
  (op.energyForm u).map_sub v₁ v₂

private lemma energyForm_sum_left {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (s : Finset ℕ) (g : ℕ → SturmLiouville.IntervalW120 0 L)
    (v : SturmLiouville.IntervalW120 0 L) :
    op.energyForm (∑ n ∈ s, g n) v = ∑ n ∈ s, op.energyForm (g n) v :=
  map_sum (op.energyForm.flip v) g s

private lemma energyForm_sum_right {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (u : SturmLiouville.IntervalW120 0 L) (s : Finset ℕ)
    (g : ℕ → SturmLiouville.IntervalW120 0 L) :
    op.energyForm u (∑ n ∈ s, g n) = ∑ n ∈ s, op.energyForm u (g n) :=
  map_sum (op.energyForm u) g s

private lemma energyForm_smul_right {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (c : ℝ)
    (u v : SturmLiouville.IntervalW120 0 L) :
    op.energyForm u (c • v) = c * op.energyForm u v :=
  (op.energyForm u).map_smul c v

private lemma energyForm_sub_self {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (u w : SturmLiouville.IntervalW120 0 L) {S : ℝ}
    (hwu : op.energyForm w u = S) (hww : op.energyForm w w = S) :
    op.energyForm (u - w) (u - w) = op.energyForm u u - S := by
  have hcomm : op.energyForm u w = op.energyForm w u := op.energyForm_comm u w
  calc op.energyForm (u - w) (u - w)
      = op.energyForm u (u - w) - op.energyForm w (u - w) := energyForm_sub_left op u w (u - w)
    _ = (op.energyForm u u - op.energyForm u w) - (op.energyForm w u - op.energyForm w w) :=
        congr_arg₂ (· - ·) (energyForm_sub_right op u u w) (energyForm_sub_right op w u w)
    _ = op.energyForm u u - S := by linarith

private lemma energyForm_sub_spectralSum {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    {eigvec : ℕ → SturmLiouville.IntervalW120 0 L}
    (hval : ∀ n, op.valueWeightedL (eigvec n) = basis n)
    (heig : ∀ n, IsWeakEigenpair op (eigval n) (eigvec n))
    (u : SturmLiouville.IntervalW120 0 L) (N : ℕ) :
    op.energyForm (u - ∑ n ∈ Finset.range N, basis.repr (op.valueWeightedL u) n • eigvec n)
        (u - ∑ n ∈ Finset.range N, basis.repr (op.valueWeightedL u) n • eigvec n) =
      op.energyForm u u -
        ∑ n ∈ Finset.range N, eigval n * basis.repr (op.valueWeightedL u) n ^ 2 := by
  let f := op.valueWeightedL u
  let uN : SturmLiouville.IntervalW120 0 L := ∑ n ∈ Finset.range N, basis.repr f n • eigvec n
  have heig_u : ∀ n, op.energyForm (eigvec n) u = eigval n * basis.repr f n := fun n ↦ by
    rw [((isWeakEigenpair_iff _ _ _).mp (heig n)).2 u, hval n, ← basis.repr_apply_apply]
  have heig_mn : ∀ m n, op.energyForm (eigvec m) (eigvec n) =
      if m = n then eigval m else 0 := fun m n ↦ by
    rw [((isWeakEigenpair_iff _ _ _).mp (heig m)).2 (eigvec n), hval m, hval n]
    by_cases hmn : m = n
    · subst hmn
      have h1 : ⟪basis m, basis m⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, basis.orthonormal.1 m, one_pow]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), h1, mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hmn h).elim), basis.orthonormal.2 hmn, mul_zero]
  have huN_left : ∀ v : SturmLiouville.IntervalW120 0 L, op.energyForm uN v =
      ∑ n ∈ Finset.range N, basis.repr f n * op.energyForm (eigvec n) v := fun v ↦ by
    change op.energyForm (∑ n ∈ Finset.range N, basis.repr f n • eigvec n) v = _
    rw [energyForm_sum_left]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact energyForm_smul_left op (basis.repr f n) (eigvec n) v
  have huNu : op.energyForm uN u = ∑ n ∈ Finset.range N, eigval n * basis.repr f n ^ 2 := by
    rw [huN_left u]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [heig_u n]; ring
  have huNuN : op.energyForm uN uN = ∑ n ∈ Finset.range N, eigval n * basis.repr f n ^ 2 := by
    rw [huN_left uN]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hinner : op.energyForm (eigvec m) uN = basis.repr f m * eigval m := by
      change op.energyForm (eigvec m) (∑ n ∈ Finset.range N, basis.repr f n • eigvec n) = _
      rw [energyForm_sum_right]
      have hterm : ∀ n ∈ Finset.range N,
          op.energyForm (eigvec m) (basis.repr f n • eigvec n) =
            if n = m then basis.repr f m * eigval m else 0 := fun n _ ↦ by
        rw [energyForm_smul_right, heig_mn m n]
        by_cases hnm : n = m
        · subst hnm
          rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_comm]
        · have hmn' : m ≠ n := Ne.symm hnm
          rw [ite_eq_right_iff.mpr (fun h ↦ (hmn' h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hnm h).elim), mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      exact ite_eq_left_iff.mpr fun h ↦ (h hm).elim
    rw [hinner]; ring
  exact energyForm_sub_self op u uN huNu huNuN

/-- **Rayleigh variational lower bound**: `eigval 0 * ‖op.valueWeightedL u‖ ^ 2 ≤ op.energyForm u u`
for every `u ∈ IntervalW120 0 L`. -/
theorem eigval_zero_mul_norm_sq_le_energyForm {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    {eigvec : ℕ → SturmLiouville.IntervalW120 0 L}
    (hmono : Monotone eigval)
    (hval : ∀ n, op.valueWeightedL (eigvec n) = basis n)
    (heig : ∀ n, IsWeakEigenpair op (eigval n) (eigvec n))
    (u : SturmLiouville.IntervalW120 0 L) :
    eigval 0 * ‖op.valueWeightedL u‖ ^ 2 ≤ op.energyForm u u := by
  have hpart : ∀ N : ℕ,
      eigval 0 * ∑ n ∈ Finset.range N, basis.repr (op.valueWeightedL u) n ^ 2 ≤
        op.energyForm u u := fun N ↦ by
    have hnonneg : 0 ≤ op.energyForm
        (u - ∑ n ∈ Finset.range N, basis.repr (op.valueWeightedL u) n • eigvec n)
        (u - ∑ n ∈ Finset.range N, basis.repr (op.valueWeightedL u) n • eigvec n) :=
      op.isCoercive_energyForm.apply_self_nonneg _
    have hid := energyForm_sub_spectralSum op basis hval heig u N
    rw [hid, sub_nonneg] at hnonneg
    calc eigval 0 * ∑ n ∈ Finset.range N, basis.repr (op.valueWeightedL u) n ^ 2
        = ∑ n ∈ Finset.range N, eigval 0 * basis.repr (op.valueWeightedL u) n ^ 2 :=
            Finset.mul_sum ..
      _ ≤ ∑ n ∈ Finset.range N, eigval n * basis.repr (op.valueWeightedL u) n ^ 2 :=
          Finset.sum_le_sum fun n _ ↦
            mul_le_mul_of_nonneg_right (hmono (Nat.zero_le n)) (sq_nonneg _)
      _ ≤ op.energyForm u u := hnonneg
  have htend : Tendsto
      (fun N ↦ eigval 0 * ∑ n ∈ Finset.range N, basis.repr (op.valueWeightedL u) n ^ 2)
      atTop (𝓝 (eigval 0 * ‖op.valueWeightedL u‖ ^ 2)) :=
    ((hasSum_sq_repr basis (op.valueWeightedL u)).tendsto_sum_nat).const_mul (eigval 0)
  exact le_of_tendsto htend (Eventually.of_forall hpart)

/-- **Rayleigh equality rigidity**: any `u ∈ IntervalW120 0 L` achieving the minimum Rayleigh
energy `op.energyForm u u = eigval 0 * ‖op.valueWeightedL u‖ ^ 2` is a scalar multiple of
`eigvec 0`. -/
theorem eq_smul_of_energyForm_eq_eigval_zero {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    {eigvec : ℕ → SturmLiouville.IntervalW120 0 L}
    (hstrict : StrictMono eigval)
    (hval : ∀ n, op.valueWeightedL (eigvec n) = basis n)
    (heig : ∀ n, IsWeakEigenpair op (eigval n) (eigvec n))
    {u : SturmLiouville.IntervalW120 0 L}
    (heq : op.energyForm u u = eigval 0 * ‖op.valueWeightedL u‖ ^ 2) :
    ∃ c : ℝ, u = c • eigvec 0 := by
  have hrepr_zero : ∀ n : ℕ, n ≠ 0 → basis.repr (op.valueWeightedL u) n = 0 := by
    intro n hn0
    have hgap : 0 < eigval n - eigval 0 := sub_pos.mpr (hstrict (Nat.pos_of_ne_zero hn0))
    have hbound : ∀ᶠ M in atTop,
        (eigval n - eigval 0) * basis.repr (op.valueWeightedL u) n ^ 2 ≤
          eigval 0 * ‖op.valueWeightedL u‖ ^ 2 -
            eigval 0 * ∑ k ∈ Finset.range M, basis.repr (op.valueWeightedL u) k ^ 2 := by
      filter_upwards [eventually_ge_atTop (n + 1)] with M hM
      have hnonneg : 0 ≤ op.energyForm
          (u - ∑ k ∈ Finset.range M, basis.repr (op.valueWeightedL u) k • eigvec k)
          (u - ∑ k ∈ Finset.range M, basis.repr (op.valueWeightedL u) k • eigvec k) :=
        op.isCoercive_energyForm.apply_self_nonneg _
      have hid := energyForm_sub_spectralSum op basis hval heig u M
      rw [hid, heq, sub_nonneg] at hnonneg
      have hterm : (eigval n - eigval 0) * basis.repr (op.valueWeightedL u) n ^ 2 ≤
          ∑ k ∈ Finset.range M,
            (eigval k - eigval 0) * basis.repr (op.valueWeightedL u) k ^ 2 :=
        Finset.single_le_sum (fun k _ ↦
          mul_nonneg (sub_nonneg.mpr (hstrict.monotone (Nat.zero_le k))) (sq_nonneg _))
          (Finset.mem_range.mpr hM)
      have hsplit :
          ∑ k ∈ Finset.range M,
            (eigval k - eigval 0) * basis.repr (op.valueWeightedL u) k ^ 2 =
          (∑ k ∈ Finset.range M, eigval k * basis.repr (op.valueWeightedL u) k ^ 2) -
            eigval 0 * ∑ k ∈ Finset.range M, basis.repr (op.valueWeightedL u) k ^ 2 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      linarith
    have htend :
        Tendsto (fun M ↦ eigval 0 * ‖op.valueWeightedL u‖ ^ 2 -
          eigval 0 * ∑ k ∈ Finset.range M, basis.repr (op.valueWeightedL u) k ^ 2)
          atTop (𝓝 0) := by
      have ht := ((hasSum_sq_repr basis (op.valueWeightedL u)).tendsto_sum_nat).const_mul (eigval 0)
      have hsub := (tendsto_const_nhds (x := eigval 0 * ‖op.valueWeightedL u‖ ^ 2)).sub ht
      rw [sub_self] at hsub
      exact hsub
    have hle0 : (eigval n - eigval 0) * basis.repr (op.valueWeightedL u) n ^ 2 ≤ 0 :=
      ge_of_tendsto htend hbound
    have hge0 : 0 ≤ (eigval n - eigval 0) * basis.repr (op.valueWeightedL u) n ^ 2 :=
      mul_nonneg hgap.le (sq_nonneg _)
    have hzero_prod : (eigval n - eigval 0) * basis.repr (op.valueWeightedL u) n ^ 2 = 0 :=
      le_antisymm hle0 hge0
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero_prod).resolve_left hgap.ne')
  have hnorm_sq : ‖op.valueWeightedL u‖ ^ 2 = basis.repr (op.valueWeightedL u) 0 ^ 2 := by
    refine (hasSum_sq_repr basis (op.valueWeightedL u)).unique ?_
    exact (hasSum_single 0 fun n hn ↦ by rw [hrepr_zero n hn, zero_pow two_ne_zero])
  have hid1 := energyForm_sub_spectralSum op basis hval heig u 1
  simp only [Finset.range_one, Finset.sum_singleton] at hid1
  rw [heq, hnorm_sq, sub_self] at hid1
  obtain ⟨c₀, hc₀, hcoerc⟩ := op.isCoercive_energyForm
  have hdiff0 : u - basis.repr (op.valueWeightedL u) 0 • eigvec 0 = 0 := by
    by_contra hne
    have hpos : 0 < ‖u - basis.repr (op.valueWeightedL u) 0 • eigvec 0‖ := norm_pos_iff.mpr hne
    have hmul : 0 < c₀ * ‖u - basis.repr (op.valueWeightedL u) 0 • eigvec 0‖ *
        ‖u - basis.repr (op.valueWeightedL u) 0 • eigvec 0‖ :=
      mul_pos (mul_pos hc₀ hpos) hpos
    have hle : c₀ * ‖u - basis.repr (op.valueWeightedL u) 0 • eigvec 0‖ *
        ‖u - basis.repr (op.valueWeightedL u) 0 • eigvec 0‖ ≤ 0 :=
      (hcoerc (u - basis.repr (op.valueWeightedL u) 0 • eigvec 0)).trans hid1.le
    exact hmul.not_ge hle
  exact ⟨basis.repr (op.valueWeightedL u) 0, sub_eq_zero.mp hdiff0⟩

private def absPart {a b : ℝ} (u : SturmLiouville.IntervalW120 a b) :
    SturmLiouville.IntervalW120 a b :=
  ⟨TauCeti.W1p.posPart ENNReal.ofNat_ne_top u.1 +
      TauCeti.W1p.posPart ENNReal.ofNat_ne_top (-u.1),
    (TauCeti.w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).add_mem
      (TauCeti.W1p.posPart_mem_w1p0Submodule ENNReal.ofNat_ne_top u.2)
      (TauCeti.W1p.posPart_mem_w1p0Submodule ENNReal.ofNat_ne_top
        ((TauCeti.w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).neg_mem u.2))⟩

private lemma value_absPart_ae {a b : ℝ} (u : SturmLiouville.IntervalW120 a b) :
    TauCeti.W1p.value (absPart u).1 =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ |TauCeti.W1p.value u.1 x| := by
  change TauCeti.W1p.value (TauCeti.W1p.posPart ENNReal.ofNat_ne_top u.1 +
      TauCeti.W1p.posPart ENNReal.ofNat_ne_top (-u.1)) =ᵐ[volume.restrict (Ioo a b)] _
  rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
    TauCeti.W1p.value_posPart, TauCeti.W1p.value_posPart]
  filter_upwards [Lp.coeFn_add (Lp.posPart (TauCeti.W1p.value u.1))
    (Lp.posPart (TauCeti.W1p.value (-u.1))),
    Lp.coeFn_posPart (TauCeti.W1p.value u.1),
    Lp.coeFn_posPart (TauCeti.W1p.value (-u.1)),
    TauCeti.W1p.value_neg_ae u.1] with x hadd hp1 hp2 hneg
  rw [hadd, Pi.add_apply, hp1, hp2, hneg, Pi.neg_apply]
  rcases le_or_gt (TauCeti.W1p.value u.1 x) 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_add, abs_of_nonpos hx]
  · rw [max_eq_left hx.le, max_eq_right (neg_nonpos.mpr hx.le), add_zero, abs_of_pos hx]

private lemma repFn_absPart {a b : ℝ} (hab : a < b) (u : SturmLiouville.IntervalW120 a b) (x : ℝ) :
    repFn hab (absPart u) x = |repFn hab u x| := by
  have hae : (fun y ↦ repFn hab (absPart u) y) =ᵐ[volume.restrict (Icc a b)]
      fun y ↦ |repFn hab u y| := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [repFn_value_ae hab (absPart u), value_absPart_ae u,
      repFn_value_ae hab u] with y h1 h2 h3
    rw [← h1, h2, h3]
  have heqOn := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae
    (continuousOn_repFn hab (absPart u)) (continuousOn_repFn hab u).abs
  have hmem : (projIcc a b hab.le x : ℝ) ∈ Icc a b := (projIcc a b hab.le x).2
  have h := heqOn hmem
  simpa only [repFn_apply, projIcc_of_mem hab.le hmem] using h

private lemma energyForm_absPart {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (u : SturmLiouville.IntervalW120 0 L) :
    op.energyForm (absPart u) (absPart u) = op.energyForm u u := by
  have hgrad_sq : (fun x ↦ TauCeti.W1p.gradient (absPart u).1 x *
      TauCeti.W1p.gradient (absPart u).1 x) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ TauCeti.W1p.gradient u.1 x * TauCeti.W1p.gradient u.1 x := by
    have hadd : TauCeti.W1p.gradient (absPart u).1 =
        TauCeti.W1p.gradient (TauCeti.W1p.posPart ENNReal.ofNat_ne_top u.1) +
          TauCeti.W1p.gradient (TauCeti.W1p.posPart ENNReal.ofNat_ne_top (-u.1)) := by
      change TauCeti.W1p.gradient (TauCeti.W1p.posPart ENNReal.ofNat_ne_top u.1 +
        TauCeti.W1p.posPart ENNReal.ofNat_ne_top (-u.1)) = _
      rw [TauCeti.W1p.gradient_add]
    filter_upwards [
      Lp.coeFn_add (TauCeti.W1p.gradient (TauCeti.W1p.posPart ENNReal.ofNat_ne_top u.1))
        (TauCeti.W1p.gradient (TauCeti.W1p.posPart ENNReal.ofNat_ne_top (-u.1))),
      TauCeti.W1p.gradient_posPart_ae ENNReal.ofNat_ne_top u.1,
      TauCeti.W1p.gradient_posPart_ae ENNReal.ofNat_ne_top (-u.1),
      TauCeti.W1p.value_neg_ae u.1,
      Lp.coeFn_neg (TauCeti.W1p.gradient u.1),
      TauCeti.W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top u.1 0]
      with x hca hg1 hg2 hvneg hgneg hlev
    have hval_grad : TauCeti.W1p.gradient (absPart u).1 x =
        TauCeti.W1p.gradient (TauCeti.W1p.posPart ENNReal.ofNat_ne_top u.1) x +
          TauCeti.W1p.gradient (TauCeti.W1p.posPart ENNReal.ofNat_ne_top (-u.1)) x := by
      rw [hadd]; exact hca
    have hgrad_neg : TauCeti.W1p.gradient (-u.1) x = -TauCeti.W1p.gradient u.1 x := by
      rw [TauCeti.W1p.gradient_neg]; exact hgneg
    rw [hval_grad, hg1, hg2]
    rcases lt_trichotomy (TauCeti.W1p.value u.1 x) 0 with hx | hx | hx
    · have h1 : {y | 0 < TauCeti.W1p.value u.1 y}.indicator (⇑(TauCeti.W1p.gradient u.1)) x = 0 :=
        Set.indicator_of_notMem (not_lt.mpr hx.le) _
      have h2 : {y | 0 < TauCeti.W1p.value (-u.1) y}.indicator
          (⇑(TauCeti.W1p.gradient (-u.1))) x = -TauCeti.W1p.gradient u.1 x := by
        have hpos : 0 < TauCeti.W1p.value (-u.1) x := by rwa [hvneg, Pi.neg_apply, neg_pos]
        rw [Set.indicator_of_mem hpos, hgrad_neg]
      rw [h1, h2, zero_add]; ring
    · have h1 : {y | 0 < TauCeti.W1p.value u.1 y}.indicator (⇑(TauCeti.W1p.gradient u.1)) x = 0 :=
        Set.indicator_of_notMem (by simp [hx]) _
      have h2 : {y | 0 < TauCeti.W1p.value (-u.1) y}.indicator
          (⇑(TauCeti.W1p.gradient (-u.1))) x = 0 :=
        Set.indicator_of_notMem (by simp [hvneg, hx]) _
      rw [h1, h2, hlev hx]; ring
    · have h1 : {y | 0 < TauCeti.W1p.value u.1 y}.indicator (⇑(TauCeti.W1p.gradient u.1)) x =
          TauCeti.W1p.gradient u.1 x :=
        Set.indicator_of_mem hx _
      have h2 : {y | 0 < TauCeti.W1p.value (-u.1) y}.indicator
          (⇑(TauCeti.W1p.gradient (-u.1))) x = 0 :=
        Set.indicator_of_notMem (by simp [hvneg, hx.le]) _
      rw [h1, h2, add_zero]
  rw [op.energyForm_apply, op.energyForm_apply]
  refine integral_congr_ae ?_
  filter_upwards [value_absPart_ae u, hgrad_sq] with x hv hg
  rw [hg, hv, abs_mul_abs_self]

private lemma norm_valueWeightedL_absPart {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (u : SturmLiouville.IntervalW120 0 L) :
    ‖op.valueWeightedL (absPart u)‖ = ‖op.valueWeightedL u‖ := by
  have hsq : ‖op.valueWeightedL (absPart u)‖ ^ 2 = ‖op.valueWeightedL u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      op.inner_weightedL2_eq_integral, op.inner_weightedL2_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [op.coeFn_valueWeightedL_ae (absPart u), op.coeFn_valueWeightedL_ae u,
      value_absPart_ae u] with x h1 h2 h3
    rw [h1, h2, h3, abs_mul_abs_self]
  nlinarith [norm_nonneg (op.valueWeightedL (absPart u)), norm_nonneg (op.valueWeightedL u)]

/-- Pointwise absolute-value Sobolev truncation in `IntervalW120 0 L`, preserving energy and
weighted `L²` norm. -/
theorem exists_abs_intervalW120 {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (u : SturmLiouville.IntervalW120 0 L) :
    ∃ w : SturmLiouville.IntervalW120 0 L,
      (∀ x, repFn op.hab w x = |repFn op.hab u x|) ∧
      op.energyForm w w = op.energyForm u u ∧
      ‖op.valueWeightedL w‖ = ‖op.valueWeightedL u‖ :=
  ⟨absPart u, repFn_absPart op.hab u, energyForm_absPart op u, norm_valueWeightedL_absPart op u⟩

/-- **Existence of a strictly interior positive first eigenfunction**: for any strictly monotone
spectral basis `(basis, eigval, eigvec)`, there exists a normalized weak eigenfunction `φ₁` at
`eigval 0` satisfying `0 < repFn op.hab φ₁ x` for all `x ∈ (0, L)` and `φ₁ = ± eigvec 0`. -/
theorem exists_pos_first_eigenfunction {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    {eigvec : ℕ → SturmLiouville.IntervalW120 0 L}
    (hstrict : StrictMono eigval)
    (hval : ∀ n, op.valueWeightedL (eigvec n) = basis n)
    (heig : ∀ n, IsWeakEigenpair op (eigval n) (eigvec n)) :
    ∃ φ₁ : SturmLiouville.IntervalW120 0 L,
      IsWeakEigenpair op (eigval 0) φ₁ ∧
      ‖op.valueWeightedL φ₁‖ = 1 ∧
      (∀ x ∈ Ioo 0 L, 0 < repFn op.hab φ₁ x) ∧
      ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ φ₁ = c • eigvec 0 ∧ op.valueWeightedL φ₁ = c • basis 0 := by
  let u₀ := eigvec 0
  let φ₁ := absPart u₀
  have hnorm : ‖op.valueWeightedL φ₁‖ = 1 := by
    rw [norm_valueWeightedL_absPart, hval 0, basis.orthonormal.1 0]
  have hu₀_eq : op.energyForm u₀ u₀ = eigval 0 * ‖op.valueWeightedL u₀‖ ^ 2 := by
    rw [((isWeakEigenpair_iff _ _ _).mp (heig 0)).2 u₀, real_inner_self_eq_norm_sq]
  have hφ₁_eq : op.energyForm φ₁ φ₁ = eigval 0 * ‖op.valueWeightedL φ₁‖ ^ 2 := by
    rw [energyForm_absPart, norm_valueWeightedL_absPart, hu₀_eq]
  obtain ⟨c, hc⟩ := eq_smul_of_energyForm_eq_eigval_zero op basis hstrict hval heig hφ₁_eq
  have hval_φ₁ : op.valueWeightedL φ₁ = c • basis 0 := by
    rw [hc, op.valueWeightedL.map_smul, hval 0]
  have hc_abs : |c| = 1 := by
    have hn := congrArg norm hval_φ₁
    rw [hnorm, norm_smul, basis.orthonormal.1 0, mul_one, Real.norm_eq_abs] at hn
    exact hn.symm
  have hc_sign : c = 1 ∨ c = -1 := abs_eq zero_le_one |>.mp hc_abs
  have hφ₁_ne : φ₁ ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hφ₁_eig : IsWeakEigenpair op (eigval 0) φ₁ := by
    rw [isWeakEigenpair_iff]
    refine ⟨hφ₁_ne, fun v ↦ ?_⟩
    rw [hc, energyForm_smul_left, ((isWeakEigenpair_iff _ _ _).mp (heig 0)).2 v,
      op.valueWeightedL.map_smul, real_inner_smul_left]
    ring
  have hnonneg : ∀ x : ℝ, 0 ≤ repFn op.hab φ₁ x := fun x ↦ by
    dsimp only [φ₁]
    rw [repFn_absPart]
    exact abs_nonneg _
  have hpos_oo : ∀ x ∈ Ioo 0 L, 0 < repFn op.hab φ₁ x := by
    obtain ⟨v₁, _, hv₁⟩ := op.isSturmLiouvilleSolOn_of_weakEigenpair
      ((isWeakEigenpair_iff _ _ _).mp hφ₁_eig).2
    simp_rw [← repFn_def] at hv₁
    have hq_cont : ContinuousOn (fun x ↦ eigval 0 * op.w x - op.q x) (Icc 0 L) :=
      (continuousOn_const.mul op.hw_cont).sub op.hq_cont
    have hne := exists_repFn_ne_zero_of_ne_zero op hφ₁_ne
    intro x₀ hx₀
    refine lt_of_le_of_ne (hnonneg x₀) (fun hzero ↦ ?_)
    have hx₀_zero : repFn op.hab φ₁ x₀ = 0 := hzero.symm
    have hmin : IsLocalMin (repFn op.hab φ₁) x₀ :=
      Eventually.of_forall fun y ↦ by rw [hx₀_zero]; exact hnonneg y
    have hd_x₀ : HasDerivAt (repFn op.hab φ₁) (v₁ x₀ / op.p x₀) x₀ :=
      (hv₁.hasDerivWithinAt_left (Ioo_subset_Icc_self hx₀)).hasDerivAt
        (Icc_mem_nhds hx₀.1 hx₀.2)
    have hv₁_x₀ : v₁ x₀ = 0 :=
      (div_eq_zero_iff.mp (hmin.hasDerivAt_eq_zero hd_x₀)).resolve_right
        (op.hp_pos x₀ (Ioo_subset_Icc_self hx₀)).ne'
    exact ODE.quasiDeriv_ne_zero_of_eq_zero op.hp_cont hq_cont hv₁ hne
      (Ioo_subset_Icc_self hx₀) hx₀_zero hv₁_x₀
  exact ⟨φ₁, hφ₁_eig, hnorm, hpos_oo, c, hc_sign, hc, hval_φ₁⟩

/-- Positivity of `⟪op.valueWeightedL φ, op.constOneWeightedL2⟫_ℝ` and identity
`op.valueWeightedL φ = ‖P_λ 1‖⁻¹ • P_λ 1` for any normalized positive weak eigenfunction `φ`. -/
theorem norm_eigenspaceProj_constOne_pos_of_pos {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {lam : ℝ} {φ : SturmLiouville.IntervalW120 0 L}
    (hφ : IsWeakEigenpair op lam φ) (hnorm : ‖op.valueWeightedL φ‖ = 1)
    (hpos : ∀ x ∈ Ioo 0 L, 0 < repFn op.hab φ x) :
    0 < ‖eigenspaceProj op lam op.constOneWeightedL2‖ ∧
      op.valueWeightedL φ =
        ‖eigenspaceProj op lam op.constOneWeightedL2‖⁻¹ •
          eigenspaceProj op lam op.constOneWeightedL2 := by
  have hint_pos : 0 < ⟪op.valueWeightedL φ, op.constOneWeightedL2⟫_ℝ := by
    rw [op.inner_weightedL2_eq_integral]
    have hae_eq : (fun x ↦ op.valueWeightedL φ x * op.constOneWeightedL2 x * op.w x) =ᵐ[
        volume.restrict (Ioo 0 L)] fun x ↦ repFn op.hab φ x * op.w x := by
      filter_upwards [op.coeFn_valueWeightedL_ae φ, repFn_value_ae op.hab φ,
        op.coeFn_toWeightedL2_ae_volume (g := fun _ ↦ 1) continuousOn_const] with x h1 h2 h3
      rw [h1, h2, SturmLiouville.RegularOperator.constOneWeightedL2_def, h3, mul_one]
    rw [integral_congr_ae hae_eq]
    have hint_int : IntegrableOn (fun x ↦ repFn op.hab φ x * op.w x) (Ioo 0 L) :=
      ((continuousOn_repFn op.hab φ).mul op.hw_cont).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hnonneg : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ repFn op.hab φ x * op.w x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact mul_nonneg (hpos x hx).le (op.hw_pos x (Ioo_subset_Icc_self hx)).le
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint_int]
    have hsup : Ioo 0 L ⊆ Function.support (fun x ↦ repFn op.hab φ x * op.w x) ∩ Ioo 0 L :=
      fun x hx ↦ ⟨Function.mem_support.mpr
        (mul_pos (hpos x hx) (op.hw_pos x (Ioo_subset_Icc_self hx))).ne', hx⟩
    exact lt_of_lt_of_le (by simp [op.hab]) (measure_mono hsup)
  have hproj : eigenspaceProj op lam op.constOneWeightedL2 =
      ⟪op.valueWeightedL φ, op.constOneWeightedL2⟫_ℝ • op.valueWeightedL φ :=
    eigenspaceProj_eq_inner_smul op hnorm rfl hφ op.constOneWeightedL2
  have hnorm_eq : ‖eigenspaceProj op lam op.constOneWeightedL2‖ =
      ⟪op.valueWeightedL φ, op.constOneWeightedL2⟫_ℝ := by
    rw [hproj, norm_smul, hnorm, mul_one, Real.norm_eq_abs, abs_of_pos hint_pos]
  refine ⟨hnorm_eq.symm ▸ hint_pos, ?_⟩
  rw [hnorm_eq, hproj, smul_smul, inv_mul_cancel₀ hint_pos.ne', one_smul]

/-- Nonvanishing of the first spectral projection of `1`:
`0 < ‖eigenspaceProj op (eigval 0) op.constOneWeightedL2‖`. -/
theorem eigenspaceProj_constOne_ne_zero {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    {eigvec : ℕ → SturmLiouville.IntervalW120 0 L}
    (hstrict : StrictMono eigval)
    (hval : ∀ n, op.valueWeightedL (eigvec n) = basis n)
    (heig : ∀ n, IsWeakEigenpair op (eigval n) (eigvec n)) :
    0 < ‖eigenspaceProj op (eigval 0) op.constOneWeightedL2‖ := by
  obtain ⟨φ₁, hφ₁, hnorm, hpos, -⟩ :=
    exists_pos_first_eigenfunction op basis hstrict hval heig
  exact (norm_eigenspaceProj_constOne_pos_of_pos op hφ₁ hnorm hpos).1

end FirstEigenfunction

/-! ### 4. Fundamental Landscape Inequality -/

section LandscapeBound

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Pointwise landscape inequality `|φ̂ x| ≤ lam * ‖φ̂‖_∞ * ℓ̂ x` for any weak eigenpair
`(lam, u)` on `[0, L]`. -/
theorem abs_repFn_le_mul_landscape {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {lam : ℝ} {u : SturmLiouville.IntervalW120 0 L} (hu : IsWeakEigenpair op lam u)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    |repFn op.hab u x| ≤
      lam * supNormOn 0 L (repFn op.hab u) *
        repFn op.hab (op.solutionMap op.constOneWeightedL2) x := by
  have h := op.eigenfunction_abs_le_mul_landscape hu.pos
    ((isWeakEigenpair_iff _ _ _).mp hu).2 ⟨x, hx⟩
  simpa only [repFn_apply, projIcc_of_mem op.hab.le hx, supNormOn_repFn_eq op.hab u] using h

/-- **Fundamental landscape lower bound**: `1 ≤ lam * ‖ℓ‖_∞` for every weak eigenpair `(lam, u)`.
-/
theorem one_le_eigval_mul_supNormOn_landscape {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {lam : ℝ} {u : SturmLiouville.IntervalW120 0 L} (hu : IsWeakEigenpair op lam u) :
    1 ≤ lam * supNormOn 0 L (repFn op.hab (op.solutionMap op.constOneWeightedL2)) := by
  obtain ⟨x₀, hx₀, hmax⟩ := exists_mem_Icc_abs_eq_supNormOn op.hab.le (continuousOn_repFn op.hab u)
  have hu_pos : 0 < supNormOn 0 L (repFn op.hab u) := by
    obtain ⟨x₁, hx₁, hx₁_ne⟩ :=
      exists_repFn_ne_zero_of_ne_zero op ((isWeakEigenpair_iff _ _ _).mp hu).1
    exact lt_of_lt_of_le (abs_pos.mpr hx₁_ne)
      (abs_le_supNormOn (continuousOn_repFn op.hab u) hx₁)
  have hpt := abs_repFn_le_mul_landscape op hu hx₀
  rw [hmax] at hpt
  have hell_le : repFn op.hab (op.solutionMap op.constOneWeightedL2) x₀ ≤
      supNormOn 0 L (repFn op.hab (op.solutionMap op.constOneWeightedL2)) :=
    (le_abs_self _).trans
      (abs_le_supNormOn (continuousOn_repFn op.hab (op.solutionMap op.constOneWeightedL2)) hx₀)
  have hmul : 1 * supNormOn 0 L (repFn op.hab u) ≤
      (lam * supNormOn 0 L (repFn op.hab (op.solutionMap op.constOneWeightedL2))) *
        supNormOn 0 L (repFn op.hab u) := by
    have hlam : 0 ≤ lam * supNormOn 0 L (repFn op.hab u) :=
      mul_nonneg hu.pos.le hu_pos.le
    calc 1 * supNormOn 0 L (repFn op.hab u)
        = supNormOn 0 L (repFn op.hab u) := one_mul _
      _ ≤ lam * supNormOn 0 L (repFn op.hab u) *
            repFn op.hab (op.solutionMap op.constOneWeightedL2) x₀ := hpt
      _ ≤ lam * supNormOn 0 L (repFn op.hab u) *
            supNormOn 0 L (repFn op.hab (op.solutionMap op.constOneWeightedL2)) :=
          mul_le_mul_of_nonneg_left hell_le hlam
      _ = (lam * supNormOn 0 L (repFn op.hab (op.solutionMap op.constOneWeightedL2))) *
            supNormOn 0 L (repFn op.hab u) := by ring
  exact le_of_mul_le_mul_right hmul hu_pos

end LandscapeBound

end Papers.arxiv_2306_16137

end
