/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amol Sasane, "On a Banach algebra of entire
   functions with a weighted Hadamard multiplication", arXiv:2303.05316,
   https://arxiv.org/abs/2303.05316, DOI: https://doi.org/10.1016/j.jmaa.2023.128000. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05316.CoronaMatrix
public import Papers.arxiv_2303_05316.ElementarySubgroup
public import Papers.arxiv_2303_05316.Exponential
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Generation of $\mathrm{SL}_n(\mathcal{A}(\mathbf{p}))$ by Elementary Matrices

This module formalizes the matrix operator-norm bounds, existence of matrix logarithms in
$\mathrm{GL}_n(\mathcal{A}(\mathbf{p}))$, and elementary generation
$\mathrm{SL}_n(\mathcal{A}(\mathbf{p})) = E_n(\mathcal{A}(\mathbf{p}))$ from Section 11 of
Amol Sasane, *On a Banach algebra of entire functions with a weighted Hadamard multiplication*
(`arXiv:2303.05316`, `6Entire_BA.tex`), proved under standard Lean
axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2303_05316`.

* `toPiLp2CLM`, `isInducing_toPiLp2CLM`, `piLp2OpMetricSpace`, `piLp2OpNormedAddCommGroup`,
  `piLp2OpNormedSpace`, `piLp2OpNormedRing`, `piLp2OpNormedAlgebra`, `norm_apply_le_piLp2_opNorm`
  (scoped in `Papers.arxiv_2303_05316.PiLp2Operator`): the `PiLp 2` operator norm and Banach
  algebra structure on $A^{n \times n}$ matching `Matrix.instUniformSpace` with zero diamonds.
* `EntireHadamardAlgebra.iSup_weight_mul_l2_opNorm_coeffMatrix_le`,
  `EntireHadamardAlgebra.mem_entireHadamardMatrix_iff_bddAbove_l2OpNorm`,
  `EntireHadamardAlgebra.l2_opNorm_eval_le`: weighted `L²`-operator-norm bounds for
  Taylor-coefficient matrices and pointwise evaluations of matrices over $\mathcal{A}(\mathbf{p})$.
* `EntireHadamardAlgebra.exists_exp_eq_of_isUnit_matrix`: existence under standard Lean axioms of
  a matrix logarithm $B \in \mathcal{A}(\mathbf{p})^{n \times n}$ with $\exp B = A$ for every
  $A \in \mathrm{GL}_n(\mathcal{A}(\mathbf{p}))$, via rotated slit planes, grid cycles,
  holomorphic functional calculus, and compactness.
* `EntireHadamardAlgebra.elementarySubgroup_eq_top`: equality
  $\mathrm{SL}_n(\mathcal{A}(\mathbf{p})) = E_n(\mathcal{A}(\mathbf{p}))$ for all
  $n \in \mathbb{N}$.

## Source correspondence

* `6Entire_BA.tex`
  (`\section{Generation of $\textrm{SL}_n(\calA(\bbp))$ by elementary matrices}`,
  lines 1191–1453):
  - Operator-norm Banach algebra $A^{n \times n}$ (lines 1191–1197):
    `toPiLp2CLM` and `PiLp2Operator`.
  - Lemma 11.2 (`\label{9_3_2023_940}`, lines 1242–1264):
    `EntireHadamardAlgebra.iSup_weight_mul_l2_opNorm_coeffMatrix_le`,
    `EntireHadamardAlgebra.mem_entireHadamardMatrix_iff_bddAbove_l2OpNorm`.
  - Lemma 11.3 (lines 1266–1269):
    `EntireHadamardAlgebra.l2_opNorm_eval_le`.
  - Theorem 11.4 (`\label{8_3_2023_1047}`, lines 1294–1297):
    `EntireHadamardAlgebra.exists_exp_eq_of_isUnit_matrix`.
  - Theorem 11.5 (lines 1305–1316):
    `EntireHadamardAlgebra.elementarySubgroup_eq_top`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter TopologicalSpace Topology
open scoped Matrix

namespace Papers.arxiv_2303_05316

/-! ### `PiLp 2` matrix operator norm and Banach algebra structure on `A^{n×n}` -/

section PiLp2OperatorNorm

open WithLp

/-- The natural `ℂ`-algebra homomorphism sending a matrix `M : Matrix (Fin n) (Fin n) A` to the
continuous `ℂ`-linear operator `v ↦ M *ᵥ v.ofLp` on `PiLp 2 (fun _ : Fin n ↦ A)`. -/
noncomputable def toPiLp2CLM {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ} :
    Matrix (Fin n) (Fin n) A →ₐ[ℂ]
      (PiLp 2 (fun _ : Fin n ↦ A) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ A)) where
  toFun M :=
    { toFun := fun v ↦ toLp 2 (M *ᵥ v.ofLp)
      map_add' := fun v w ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by ext i; simp [Matrix.mulVec, dotProduct, Finset.smul_sum]
      cont := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ A)).symm.continuous.comp
        (continuous_const.matrix_mulVec (PiLp.continuousLinearEquiv 2 ℂ _).continuous) }
  map_one' := by ext v i; change ((1 : Matrix (Fin n) (Fin n) A) *ᵥ v.ofLp) i = v.ofLp i; simp
  map_mul' M N := by
    ext v i; change ((M * N) *ᵥ v.ofLp) i = (M *ᵥ (N *ᵥ v.ofLp)) i; rw [Matrix.mulVec_mulVec]
  map_zero' := by ext v i; change ((0 : Matrix (Fin n) (Fin n) A) *ᵥ v.ofLp) i = (0 : A); simp
  map_add' M N := by
    ext v i; change ((M + N) *ᵥ v.ofLp) i = (M *ᵥ v.ofLp) i + (N *ᵥ v.ofLp) i
    rw [Matrix.add_mulVec, Pi.add_apply]
  commutes' c := by
    ext v i; rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change ((c • (1 : Matrix (Fin n) (Fin n) A)) *ᵥ v.ofLp) i = (c • v).ofLp i
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, PiLp.smul_apply, Pi.smul_apply]

/-- Coordinatewise evaluation of `toPiLp2CLM M`. -/
@[simp]
theorem toPiLp2CLM_apply {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (v : PiLp 2 (fun _ : Fin n ↦ A)) (i : Fin n) :
    toPiLp2CLM M v i = (M *ᵥ v.ofLp) i := rfl

/-- Applying `toPiLp2CLM M` to `toLp 2 x` yields `toLp 2 (M *ᵥ x)`. -/
@[simp]
theorem toPiLp2CLM_toLp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (x : Fin n → A) :
    toPiLp2CLM M (toLp 2 x) = toLp 2 (M *ᵥ x) := rfl

/-- Extracting the underlying vector from `toPiLp2CLM M v` gives `M *ᵥ v.ofLp`. -/
@[simp]
theorem ofLp_toPiLp2CLM {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (v : PiLp 2 (fun _ : Fin n ↦ A)) :
    ofLp (toPiLp2CLM M v) = M *ᵥ ofLp v := rfl

/-- `toPiLp2CLM` is injective for every dimension `n : ℕ` (including `n = 0`). -/
theorem toPiLp2CLM_injective {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ} :
    Function.Injective (toPiLp2CLM (A := A) (n := n)) := fun _ _ h ↦ Matrix.ext fun i j ↦ by
  simpa [Matrix.mulVec_single] using
    congrArg (fun T : PiLp 2 (fun _ : Fin n ↦ A) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ A) ↦
      T (PiLp.single 2 j (1 : A)) i) h

private noncomputable def fromPiLp2CLM {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ}
    (T : PiLp 2 (fun _ : Fin n ↦ A) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ A)) :
    Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j ↦ T (PiLp.single 2 j (1 : A)) i

private lemma continuous_fromPiLp2CLM {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ} :
    Continuous (fromPiLp2CLM (A := A) (n := n)) :=
  continuous_matrix fun i _ ↦ ((continuous_apply i).comp
    (PiLp.continuousLinearEquiv 2 ℂ _).continuous).comp (continuous_id.clm_apply continuous_const)

private lemma fromPiLp2CLM_toPiLp2CLM {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) : fromPiLp2CLM (toPiLp2CLM M) = M := by
  ext i j; simp [fromPiLp2CLM, Matrix.mulVec_single]

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]; nlinarith

private lemma opNorm_toPiLp2CLM_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) :
    ‖toPiLp2CLM M‖ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hpi : ‖toPiLp2CLM M v‖ ≤ ∑ i : Fin n, ‖toPiLp2CLM M v i‖ := by
    rw [PiLp.norm_eq_of_L2]
    exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
      sum_sq_le_sq_sum_nonneg Finset.univ (fun i ↦ ‖toPiLp2CLM M v i‖) fun _ _ ↦ norm_nonneg _⟩
  calc
    ‖toPiLp2CLM M v‖ ≤ ∑ i : Fin n, ‖toPiLp2CLM M v i‖ := hpi
    _ = ∑ i : Fin n, ‖∑ j : Fin n, M i j * v j‖ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [toPiLp2CLM_apply]; rfl
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ * ‖v‖ := by
      refine Finset.sum_le_sum fun i _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (norm_nonneg _))
    _ = (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖) * ‖v‖ := by simp_rw [← Finset.sum_mul]

private lemma continuous_toPiLp2CLM {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ} :
    Continuous (toPiLp2CLM (A := A) (n := n)) := by
  rw [continuous_iff_continuousAt]
  intro M₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Eventually.of_forall fun M ↦ by
      have hMN : M = M₀ := Subsingleton.elim M M₀
      simpa [hMN] using hε
  · let δ : ℝ := ε / ((n : ℝ) ^ 2 + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hset : {M : Matrix (Fin n) (Fin n) A | ∀ i j : Fin n, ‖M i j - M₀ i j‖ < δ} =
        ⋂ (i : Fin n) (j : Fin n), {M | ‖M i j - M₀ i j‖ < δ} := by
      ext M; simp
    have hopen : IsOpen {M : Matrix (Fin n) (Fin n) A | ∀ i j : Fin n, ‖M i j - M₀ i j‖ < δ} := by
      rw [hset]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
        isOpen_Iio.preimage ((continuous_id.matrix_elem i j).sub continuous_const).norm
    refine Filter.mem_of_superset (hopen.mem_nhds fun i j ↦ by simpa using hδ) fun M hM ↦ ?_
    dsimp only [Set.mem_ofPred_eq]
    rw [dist_eq_norm, ← map_sub]
    calc
      ‖toPiLp2CLM (M - M₀)‖ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖(M - M₀) i j‖ :=
        opNorm_toPiLp2CLM_le _
      _ < ∑ _i : Fin n, ∑ _j : Fin n, δ := by
        have hpos : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        exact Finset.sum_lt_sum_of_nonempty hpos fun i _ ↦
          Finset.sum_lt_sum_of_nonempty hpos fun j _ ↦ hM i j
      _ = (n : ℝ) ^ 2 * δ := by simp [sq, mul_assoc]
      _ < ε := by
        dsimp only [δ]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [show (0 : ℝ) < (n : ℝ) ^ 2 by positivity]

/-- `toPiLp2CLM` is a topological inducing map onto `ContinuousLinearMap`s on `PiLp 2`. -/
theorem isInducing_toPiLp2CLM {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ} :
    Topology.IsInducing (toPiLp2CLM (A := A) (n := n)) := by
  refine Topology.IsInducing.of_comp continuous_toPiLp2CLM continuous_fromPiLp2CLM ?_
  have hid : fromPiLp2CLM (A := A) (n := n) ∘ toPiLp2CLM = id :=
    funext fromPiLp2CLM_toPiLp2CLM
  rw [hid]
  exact Topology.IsInducing.id

/-- Auxiliary `NormedAddCommGroup` on `Matrix (Fin n) (Fin n) A` induced by `toPiLp2CLM`. -/
@[instance_reducible]
noncomputable def piLp2OpNormedAddCommGroupAux {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {n : ℕ} : NormedAddCommGroup (Matrix (Fin n) (Fin n) A) :=
  NormedAddCommGroup.induced (Matrix (Fin n) (Fin n) A)
    (PiLp 2 (fun _ : Fin n ↦ A) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ A))
    toPiLp2CLM toPiLp2CLM_injective

/-- The `MetricSpace` on `Matrix (Fin n) (Fin n) A` induced by the `PiLp 2` operator norm,
with topology and uniformity matching `Matrix.instUniformSpace`. -/
@[instance_reducible]
noncomputable def piLp2OpMetricSpace {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ} :
    MetricSpace (Matrix (Fin n) (Fin n) A) := by
  let aux := piLp2OpNormedAddCommGroupAux (A := A) (n := n)
  let replaced : NormedAddCommGroup (Matrix (Fin n) (Fin n) A) :=
    { aux.replaceTopology (isInducing_toPiLp2CLM (A := A) (n := n)).eq_induced with
      norm := aux.norm
      dist_eq := fun x y ↦ aux.dist_eq x y }
  exact replaced.replaceUniformity <| by
    congr
    rw [← @IsUniformAddGroup.rightUniformSpace_eq _
      (Matrix.instUniformSpace (Fin n) (Fin n) A) _ _,
      @IsUniformAddGroup.rightUniformSpace_eq _ replaced.toUniformSpace _
        (@SeminormedAddCommGroup.to_isUniformAddGroup _ replaced.toSeminormedAddCommGroup)]
    rfl

scoped[Papers.arxiv_2303_05316.PiLp2Operator] attribute [instance low] piLp2OpMetricSpace

section ScopedPiLp2

open scoped Papers.arxiv_2303_05316.PiLp2Operator

/-- The `NormedAddCommGroup` structure on `Matrix (Fin n) (Fin n) A` induced by the `PiLp 2`
operator norm. -/
@[instance_reducible]
noncomputable def piLp2OpNormedAddCommGroup {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {n : ℕ} : NormedAddCommGroup (Matrix (Fin n) (Fin n) A) where
  norm := (piLp2OpNormedAddCommGroupAux (A := A) (n := n)).norm
  dist_eq x y := (piLp2OpNormedAddCommGroupAux (A := A) (n := n)).dist_eq x y

scoped[Papers.arxiv_2303_05316.PiLp2Operator] attribute [instance low] piLp2OpNormedAddCommGroup

/-- The `NormedSpace ℂ` structure on `Matrix (Fin n) (Fin n) A` induced by the `PiLp 2`
operator norm. -/
@[instance_reducible]
noncomputable def piLp2OpNormedSpace {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ} :
    NormedSpace ℂ (Matrix (Fin n) (Fin n) A) where
  norm_smul_le c M := by
    change ‖toPiLp2CLM (c • M)‖ ≤ ‖c‖ * ‖toPiLp2CLM M‖
    rw [map_smul]
    exact norm_smul_le c (toPiLp2CLM M)

scoped[Papers.arxiv_2303_05316.PiLp2Operator] attribute [instance low] piLp2OpNormedSpace

/-- The `NormedRing` structure on `Matrix (Fin n) (Fin n) A` induced by the `PiLp 2`
operator norm. -/
@[instance_reducible]
noncomputable def piLp2OpNormedRing {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ} :
    NormedRing (Matrix (Fin n) (Fin n) A) where
  dist_eq x y := (piLp2OpNormedAddCommGroup (A := A) (n := n)).dist_eq x y
  norm_mul_le M N := by
    change ‖toPiLp2CLM (M * N)‖ ≤ ‖toPiLp2CLM M‖ * ‖toPiLp2CLM N‖
    rw [map_mul]
    exact norm_mul_le (toPiLp2CLM M) (toPiLp2CLM N)

scoped[Papers.arxiv_2303_05316.PiLp2Operator] attribute [instance low] piLp2OpNormedRing

/-- The `NormedAlgebra ℂ` structure on `Matrix (Fin n) (Fin n) A` induced by the `PiLp 2`
operator norm. -/
@[instance_reducible]
noncomputable def piLp2OpNormedAlgebra {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ} :
    NormedAlgebra ℂ (Matrix (Fin n) (Fin n) A) where
  norm_smul_le := (piLp2OpNormedSpace (A := A) (n := n)).norm_smul_le

scoped[Papers.arxiv_2303_05316.PiLp2Operator] attribute [instance low] piLp2OpNormedAlgebra

/-- Definitional formula for the `PiLp 2` operator norm on `Matrix (Fin n) (Fin n) A`. -/
theorem piLp2_opNorm_def {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) : ‖M‖ = ‖toPiLp2CLM M‖ := rfl

/-- Action bound `‖toLp 2 (M *ᵥ v.ofLp)‖ ≤ ‖M‖ * ‖v‖` for the `PiLp 2` operator norm. -/
theorem piLp2_opNorm_mulVec {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (v : PiLp 2 (fun _ : Fin n ↦ A)) :
    ‖toLp 2 (M *ᵥ v.ofLp)‖ ≤ ‖M‖ * ‖v‖ := by
  change ‖toPiLp2CLM M v‖ ≤ ‖toPiLp2CLM M‖ * ‖v‖
  exact (toPiLp2CLM M).le_opNorm v

/-- Entrywise norm bound `‖M i j‖ ≤ ‖M‖ * ‖(1 : A)‖` under the `PiLp 2` operator norm. -/
theorem norm_apply_le_piLp2_opNorm_mul_norm_one {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    ‖M i j‖ ≤ ‖M‖ * ‖(1 : A)‖ := by
  let e : PiLp 2 (fun _ : Fin n ↦ A) := PiLp.single 2 j (1 : A)
  have he : ‖e‖ = ‖(1 : A)‖ := by simp [e, PiLp.norm_single]
  have h1 : ‖toPiLp2CLM M e i‖ ≤ ‖toPiLp2CLM M e‖ := PiLp.norm_apply_le (toPiLp2CLM M e) i
  have hentry : toPiLp2CLM M e i = M i j := by simp [e, Matrix.mulVec_single]
  rw [hentry] at h1
  exact h1.trans (by simpa [he, piLp2_opNorm_def] using (toPiLp2CLM M).le_opNorm e)

/-- Entrywise norm bound `‖M i j‖ ≤ ‖M‖` when `[NormOneClass A]` holds. -/
theorem norm_apply_le_piLp2_opNorm {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (i j : Fin n) : ‖M i j‖ ≤ ‖M‖ := by
  simpa using norm_apply_le_piLp2_opNorm_mul_norm_one M i j

/-- The `PiLp 2` operator norm of the identity matrix is at most `1`, including at `n = 0`. -/
theorem piLp2_opNorm_one_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ} :
    ‖(1 : Matrix (Fin n) (Fin n) A)‖ ≤ 1 := by
  rw [piLp2_opNorm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

end ScopedPiLp2

end PiLp2OperatorNorm

section L2OperatorBounds

open scoped Matrix.Norms.L2Operator

/-- Entrywise-to-`L²`-operator-norm bound for complex matrices:
if `∀ i j, ‖M i j‖ ≤ C`, then `‖M‖ ≤ n * C`. -/
theorem l2_opNorm_le_card_mul_of_forall_norm_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {C : ℝ}
    (hC : ∀ i j : Fin n, ‖M i j‖ ≤ C) : ‖M‖ ≤ (n : ℝ) * C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim M 0]
  · have hC0 : 0 ≤ C := (norm_nonneg (M ⟨0, hn⟩ ⟨0, hn⟩)).trans (hC ⟨0, hn⟩ ⟨0, hn⟩)
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hsq : ‖(EuclideanSpace.equiv (Fin n) ℂ).symm (M *ᵥ x.ofLp)‖ ^ 2 ≤
        ((n : ℝ) * C * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ i : Fin n, ‖(M *ᵥ x.ofLp) i‖ ^ 2
            ≤ ∑ i : Fin n, (∑ j : Fin n, ‖M i j‖ * ‖x j‖) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
              simp only [Matrix.mulVec, dotProduct]
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _)
        _ ≤ ∑ i : Fin n, (∑ j : Fin n, ‖M i j‖ ^ 2) * (∑ j : Fin n, ‖x j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖M i j‖) (fun j ↦ ‖x j‖)
        _ ≤ ∑ _i : Fin n, ((n : ℝ) * C ^ 2) * ‖x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← EuclideanSpace.norm_sq_eq x]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          calc
            ∑ j : Fin n, ‖M i j‖ ^ 2 ≤ ∑ _j : Fin n, C ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hC i j) 2
            _ = (n : ℝ) * C ^ 2 := by simp
        _ = ((n : ℝ) * C * ‖x‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end L2OperatorBounds

/-! ### Weighted operator-norm bounds and entire matrix characterization -/

namespace EntireHadamardAlgebra

section MatrixNormBounds

open scoped Matrix.Norms.L2Operator Papers.arxiv_2303_05316.PiLp2Operator

/-- Per-index weighted `L²` operator norm bound for `coeffMatrix A k`. -/
theorem weight_mul_l2_opNorm_coeffMatrix_le (p : EntireWeight) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (𝒜 p)) (k : ℕ) :
    p.weight k * ‖coeffMatrix A k‖ ≤ (n : ℝ) * ‖A‖ := by
  have hpos : 0 < p.weight k := p.pos k
  have hscale : ‖(p.weight k : ℂ) • coeffMatrix A k‖ = p.weight k * ‖coeffMatrix A k‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [← hscale]
  refine l2_opNorm_le_card_mul_of_forall_norm_le _ fun i j ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    coeffMatrix_apply]
  exact (weight_mul_norm_coeff_le_norm (A i j) k).trans (norm_apply_le_piLp2_opNorm A i j)

/-- Supremum inequality `(⨆ k : ℕ, p.weight k * ‖coeffMatrix A k‖) ≤ (n : ℝ) * ‖A‖` for matrices
over `𝒜 p`. -/
theorem iSup_weight_mul_l2_opNorm_coeffMatrix_le (p : EntireWeight) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (𝒜 p)) :
    (⨆ k : ℕ, p.weight k * ‖coeffMatrix A k‖) ≤ (n : ℝ) * ‖A‖ :=
  Real.iSup_le (weight_mul_l2_opNorm_coeffMatrix_le p n A) (by positivity)

/-- An `n × n` matrix `A` of entire functions belongs to `Matrix (Fin n) (Fin n) (𝒜 p)` iff the
weighted `L²` operator norms of its Taylor coefficient matrices are bounded above. -/
theorem mem_entireHadamardMatrix_iff_bddAbove_l2OpNorm (p : EntireWeight) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (ℂ → ℂ)) (hA : ∀ i j : Fin n, Differentiable ℂ (A i j)) :
    (∃ B : Matrix (Fin n) (Fin n) (𝒜 p), B.map (fun f z ↦ f z) = A) ↔
      BddAbove (Set.range fun k : ℕ ↦
        p.weight k *
          ‖Matrix.of (fun i j : Fin n ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k (A i j) 0)‖) := by
  constructor
  · rintro ⟨B, rfl⟩
    refine ⟨(n : ℝ) * ‖B‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hcoeff :
        Matrix.of (fun i j : Fin n ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k (B i j) 0) =
          coeffMatrix B k := by
      ext i j
      exact (coeff_apply (B i j) k).symm
    simp only [Matrix.map_apply]
    rw [hcoeff]
    exact weight_mul_l2_opNorm_coeffMatrix_le p n B k
  · rintro ⟨C, hC⟩
    have hbdd_ij : ∀ i j : Fin n,
        BddAbove (Set.range fun k : ℕ ↦
          p.weight k * ‖(k.factorial : ℂ)⁻¹ * iteratedDeriv k (A i j) 0‖) := by
      intro i j
      refine ⟨C, ?_⟩
      rintro _ ⟨k, rfl⟩
      have hle := Matrix.norm_apply_le_l2_opNorm
        (Matrix.of fun r s : Fin n ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k (A r s) 0) i j
      dsimp only [Matrix.of_apply] at hle
      exact (mul_le_mul_of_nonneg_left hle (p.nonneg k)).trans (hC ⟨k, rfl⟩)
    refine ⟨Matrix.of fun i j ↦
      ofSeq (fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k (A i j) 0) (hbdd_ij i j), ?_⟩
    ext i j z
    simp only [Matrix.map_apply, Matrix.of_apply, ofSeq_apply]
    have htaylor := Complex.taylorSeries_eq_of_entire' (c := 0) (z := z) (hA i j)
    simpa only [sub_zero] using htaylor

/-- Pointwise operator-norm bound: for every `A : Matrix (Fin n) (Fin n) (𝒜 p)` and `z : ℂ`,
`‖A.map (fun f ↦ f z)‖ ≤ (n : ℝ) * ‖A‖ * ((1 : 𝒜 p) (‖z‖ : ℂ)).re`. -/
theorem l2_opNorm_eval_le (p : EntireWeight) (n : ℕ) (A : Matrix (Fin n) (Fin n) (𝒜 p)) (z : ℂ) :
    ‖A.map (fun f ↦ f z)‖ ≤ (n : ℝ) * ‖A‖ * ((1 : 𝒜 p) (‖z‖ : ℂ)).re := by
  let T : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦ z ^ k • coeffMatrix A k
  have hle_term : ∀ k : ℕ, ‖T k‖ ≤ ((p.weight k)⁻¹ * ‖z‖ ^ k) * ((n : ℝ) * ‖A‖) := fun k ↦ by
    have hpos : 0 < p.weight k := p.pos k
    calc
      ‖T k‖ = ‖z ^ k‖ * ‖coeffMatrix A k‖ := norm_smul _ _
      _ = ((p.weight k)⁻¹ * ‖z‖ ^ k) * (p.weight k * ‖coeffMatrix A k‖) := by
        rw [norm_pow]; field_simp [hpos.ne']
      _ ≤ ((p.weight k)⁻¹ * ‖z‖ ^ k) * ((n : ℝ) * ‖A‖) :=
        mul_le_mul_of_nonneg_left (weight_mul_l2_opNorm_coeffMatrix_le p n A k) (by positivity)
  have hs_rhs : Summable fun k : ℕ ↦ ((p.weight k)⁻¹ * ‖z‖ ^ k) * ((n : ℝ) * ‖A‖) := by
    have hs0 : Summable fun k : ℕ ↦ (p.weight k)⁻¹ * ‖z‖ ^ k := by
      simpa [abs_of_nonneg (norm_nonneg z)] using p.summable_inv_mul_pow ‖z‖
    exact hs0.mul_right _
  have hs_norm : Summable fun k : ℕ ↦ ‖T k‖ :=
    hs_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_term
  have hsum : HasSum T (A.map (fun f ↦ f z)) := by
    have hsum_T : Summable T := hs_norm.of_norm
    convert hsum_T.hasSum using 1
    ext i j
    have hev : Continuous (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X i j) :=
      continuous_id.matrix_elem i j
    let e : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun X ↦ X i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have h_entry := hsum_T.hasSum.map e.toAddMonoidHom hev
    have h_taylor : HasSum (fun k ↦ T k i j) ((A i j) z) := by
      simpa [T, mul_comm] using (A i j).hasSum_taylor z
    have h_eq : (∑' k : ℕ, T k) i j = e.toAddMonoidHom (∑' k : ℕ, T k) := rfl
    rw [Matrix.map_apply, h_eq]
    exact h_taylor.unique h_entry
  rw [re_one_norm_eq_tsum, mul_comm ((n : ℝ) * ‖A‖)]
  calc
    ‖A.map (fun f ↦ f z)‖ = ‖∑' k : ℕ, T k‖ := by rw [hsum.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖T k‖ := norm_tsum_le_tsum_norm hs_norm
    _ ≤ ∑' k : ℕ, ((p.weight k)⁻¹ * ‖z‖ ^ k) * ((n : ℝ) * ‖A‖) :=
      hs_norm.tsum_le_tsum hle_term hs_rhs
    _ = (∑' k : ℕ, (p.weight k)⁻¹ * ‖z‖ ^ k) * ((n : ℝ) * ‖A‖) := tsum_mul_right

end MatrixNormBounds

/-! ### Matrix logarithm in `GL_n(𝒜(p))` -/

section MatrixLogarithm

open TauCeti TauCeti.HolomorphicFunctions TauCeti.Contour

private lemma exp_holomorphicCalculusOn {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (a : A) (U : Opens ℂ) (ha : spectrum ℂ a ⊆ U)
    (f : holomorphicFunctions U) (hf : ∀ z : U, Complex.exp (f.val z) = z) :
    NormedSpace.exp (holomorphicCalculusOn a U ha f) = a := by
  let S : ℕ → holomorphicFunctions U :=
    fun N ↦ ∑ m ∈ Finset.range N, (m.factorial : ℂ)⁻¹ • f ^ m
  let idF : holomorphicFunctions U := of U id differentiableOn_id
  have hS_conv : Tendsto S atTop (𝓝 idF) := by
    rw [tendsto_iff_tendstoLocallyUniformlyOn,
      tendstoLocallyUniformlyOn_iff_forall_isCompact U.isOpen]
    intro K hKU hK
    have hcont_f : ContinuousOn (extend f) K := (differentiableOn_extend f).continuousOn.mono hKU
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont_f
    let M' : ℝ := max M 0
    have hM' : ∀ z ∈ K, ‖extend f z‖ ≤ M' := fun z hz ↦ (hM z hz).trans (le_max_left M 0)
    have h_unif := tendstoUniformlyOn_tsum_nat
      (f := fun m z ↦ (m.factorial : ℂ)⁻¹ * (extend f z) ^ m)
      (Real.summable_pow_div_factorial M') fun m z hz ↦ by
        rw [norm_mul, norm_inv, RCLike.norm_natCast, norm_pow, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM' z hz) m)
          (Nat.cast_nonneg _)
    refine (h_unif.congr ?_).congr_right fun z hz ↦ ?_
    · refine Eventually.of_forall fun N z hz ↦ ?_
      have hzU : z ∈ U := hKU hz
      rw [extend_apply (S N) ⟨z, hzU⟩]
      have hS_val : ∀ n : ℕ, (S n).val ⟨z, hzU⟩ =
          ∑ m ∈ Finset.range n, (m.factorial : ℂ)⁻¹ * (extend f z) ^ m := by
        intro n; induction n with
        | zero => simp [S]
        | succ n ihn =>
          simp only [S, Finset.sum_range_succ] at ihn ⊢
          have hadd : ∀ x y : holomorphicFunctions U, (x + y).val ⟨z, hzU⟩ =
              x.val ⟨z, hzU⟩ + y.val ⟨z, hzU⟩ := fun _ _ ↦ rfl
          have hsmul : ∀ (c : ℂ) (x : holomorphicFunctions U),
              (c • x).val ⟨z, hzU⟩ = c * x.val ⟨z, hzU⟩ := fun _ _ ↦ rfl
          have hpow : ∀ (x : holomorphicFunctions U) (m : ℕ),
              (x ^ m).val ⟨z, hzU⟩ = (x.val ⟨z, hzU⟩) ^ m := fun x m ↦ by
            induction m with
            | zero => rfl
            | succ m ihm => exact congrArg (· * x.val ⟨z, hzU⟩) ihm
          rw [hadd, ihn, hsmul, hpow, extend_apply f ⟨z, hzU⟩]
      exact (hS_val N).symm
    · have hzU : z ∈ U := hKU hz
      have hfz : extend f z = f.val ⟨z, hzU⟩ := extend_apply f ⟨z, hzU⟩
      rw [extend_apply idF ⟨z, hzU⟩, of_apply, id_eq, ← hf ⟨z, hzU⟩, Complex.exp_eq_exp_ℂ,
        NormedSpace.exp_eq_tsum_div]
      exact tsum_congr fun m ↦ by rw [hfz]; ring
  have hlim₁ : Tendsto (fun N ↦ holomorphicCalculusOn a U ha (S N)) atTop (𝓝 a) := by
    have hcont := (continuous_holomorphicCalculusOn a U ha).tendsto idF
    rw [holomorphicCalculusOn_id] at hcont; exact hcont.comp hS_conv
  have hlim₂ : Tendsto (fun N ↦ holomorphicCalculusOn a U ha (S N)) atTop
      (𝓝 (NormedSpace.exp (holomorphicCalculusOn a U ha f))) :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (holomorphicCalculusOn a U ha f)).tendsto_sum_nat
      |>.congr fun N ↦ by simp only [S, map_sum, map_smul, map_pow])
  exact tendsto_nhds_unique hlim₂ hlim₁

private lemma exists_rotated_slitPlane_of_finite {S : Set ℂ} (hSf : S.Finite)
    (h0 : (0 : ℂ) ∉ S) :
    ∃ θ : ℝ, ∀ z ∈ S, Complex.exp (-((θ : ℂ) * Complex.I)) * z ∈ Complex.slitPlane := by
  let D : Set ℂ := (fun z : ℂ ↦ z / (‖z‖ : ℂ)) '' S
  let φ : ℝ → ℂ := fun θ ↦ -Complex.exp ((θ : ℂ) * Complex.I)
  have hinj : Set.InjOn φ (Set.Ioo 0 1) := by
    intro θ₁ hθ₁ θ₂ hθ₂ h
    have hexp : Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) = 1 := by
      have h' : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
        neg_inj.mp h
      calc
        Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I)
            = Complex.exp ((θ₁ : ℂ) * Complex.I - (θ₂ : ℂ) * Complex.I) := by
              push_cast; ring_nf
        _ = Complex.exp ((θ₁ : ℂ) * Complex.I) / Complex.exp ((θ₂ : ℂ) * Complex.I) :=
          Complex.exp_sub _ _
        _ = 1 := by rw [h', div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    have hk_real : θ₁ - θ₂ = 2 * k * Real.pi := by
      have him := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero, zero_mul] at him
      linarith
    have hlt : |θ₁ - θ₂| < 1 := abs_sub_lt_iff.mpr ⟨by linarith [hθ₁.2, hθ₂.1],
      by linarith [hθ₁.1, hθ₂.2]⟩
    have hk0 : k = 0 := by
      by_contra hkne
      have h1k : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      have hge : 2 * Real.pi ≤ |θ₁ - θ₂| := by
        rw [hk_real, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
        nlinarith [Real.two_le_pi]
      linarith [Real.two_le_pi]
    subst hk0; simp only [Int.cast_zero, mul_zero, zero_mul] at hk_real; linarith
  obtain ⟨w, ⟨θ, _, rfl⟩, hwD⟩ :=
    (((Set.Ioo_infinite zero_lt_one).image hinj).sdiff (hSf.image _)).nonempty
  refine ⟨θ, fun z hz ↦ ?_⟩
  by_contra hnslit
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hnslit
  obtain ⟨hre, him⟩ := hnslit
  let t : ℝ := (Complex.exp (-((θ : ℂ) * Complex.I)) * z).re
  have hteq : Complex.exp (-((θ : ℂ) * Complex.I)) * z = (t : ℂ) := Complex.ext rfl him
  have hz0 : z ≠ 0 := fun h ↦ h0 (h ▸ hz)
  have hnorm_e : ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hnorm_z : ‖z‖ = -t := by
    have h1 := congrArg norm hteq
    rwa [norm_mul, hnorm_e, one_mul, Complex.norm_real, Real.norm_of_nonpos hre] at h1
  have ht_eq : t = -‖z‖ := by linarith
  have hz_eq : z = φ θ * (‖z‖ : ℂ) := by
    have hmul := congrArg (fun x : ℂ ↦ Complex.exp ((θ : ℂ) * Complex.I) * x) hteq
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul, ht_eq] at hmul
    rw [hmul]; simp [φ, mul_comm, neg_mul]
  have hzn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
  have hquot : z / (‖z‖ : ℂ) = φ θ :=
    (congrArg (· / (‖z‖ : ℂ)) hz_eq).trans (mul_div_cancel_right₀ _ hzn)
  exact hwD ⟨z, hz, hquot⟩

private lemma exists_local_log_bound_of_isUnit {n : ℕ} :
    open scoped Matrix.Norms.L2Operator in
    ∀ M₀ : Matrix (Fin n) (Fin n) ℂ, IsUnit M₀ →
      ∃ V : Set (Matrix (Fin n) (Fin n) ℂ), IsOpen V ∧ M₀ ∈ V ∧
        ∃ C : ℝ, ∀ M ∈ V, ∃ L : Matrix (Fin n) (Fin n) ℂ,
          NormedSpace.exp L = M ∧ ‖L‖ ≤ C := by
  open scoped Matrix.Norms.L2Operator in
  intro M₀ hM₀
  have h0_not_mem : (0 : ℂ) ∉ spectrum ℂ M₀ := by
    rw [spectrum.notMem_iff, map_zero, zero_sub, IsUnit.neg_iff]; exact hM₀
  obtain ⟨θ, hθ⟩ := exists_rotated_slitPlane_of_finite (Matrix.finite_spectrum M₀) h0_not_mem
  let Uθ : Opens ℂ := ⟨{z : ℂ | Complex.exp (-((θ : ℂ) * Complex.I)) * z ∈ Complex.slitPlane},
    Complex.isOpen_slitPlane.preimage (continuous_const.mul continuous_id)⟩
  obtain ⟨Γ, hΓ, hn, hw⟩ := (spectrum.isCompact M₀).exists_cycle_windingNumber_eq_one Uθ.isOpen hθ
  let W : Set ℂ := (Uθ : Set ℂ) ∩
    Subtype.val '' {z : {z : ℂ // z ∉ Cycle.trace Γ} | Cycle.windingNumber z Γ = 1}
  have hW_open : IsOpen W := Uθ.isOpen.inter <|
    (Cycle.isCompact_trace Γ).isClosed.isOpen_compl.isOpenMap_subtype_val _
      ((Cycle.isLocallyConstant_windingNumber Γ).isOpen_fiber 1)
  have hM₀_W : spectrum ℂ M₀ ⊆ W := fun z hz ↦
    ⟨hθ z hz, ⟨⟨z, fun ht ↦ (Cycle.isIn_iff.mp hΓ ht).2 hz⟩, hw z hz, rfl⟩⟩
  let Φ : Matrix (Fin n) (Fin n) ℂ × ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun p ↦ algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) p.2 - p.1
  have hΦ_cont : Continuous Φ :=
    ((continuous_algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)).comp continuous_snd).sub continuous_fst
  let Ω : Set (Matrix (Fin n) (Fin n) ℂ × ℂ) := Φ ⁻¹' {X | IsUnit X}
  have hΩ_open : IsOpen Ω := Units.isOpen.preimage hΦ_cont
  let K_out : Set ℂ := Metric.closedBall (0 : ℂ) (‖M₀‖ + 1) \ W
  have hK_out_sub : ({M₀} : Set (Matrix (Fin n) (Fin n) ℂ)) ×ˢ K_out ⊆ Ω := by
    rintro ⟨M, z⟩ ⟨hM, _, hzW⟩; rw [Set.mem_singleton_iff] at hM; subst hM
    exact spectrum.notMem_iff.mp fun h ↦ hzW (hM₀_W h)
  obtain ⟨V₁, W₁, hV₁_open, _, hM₀_V₁, hK_out_W₁, hV₁_sub⟩ := generalized_tube_lemma
    isCompact_singleton ((isCompact_closedBall 0 (‖M₀‖ + 1)).diff hW_open) hΩ_open hK_out_sub
  have hΓ_sub : ({M₀} : Set (Matrix (Fin n) (Fin n) ℂ)) ×ˢ Cycle.trace Γ ⊆ Ω := by
    rintro ⟨M, z⟩ ⟨hM, hzΓ⟩; rw [Set.mem_singleton_iff] at hM; subst hM
    exact spectrum.notMem_iff.mp (Cycle.isIn_iff.mp hΓ hzΓ).2
  obtain ⟨V₂, _, hV₂_open, _, hM₀_V₂, hΓ_sub_v₂, hV₂_sub⟩ :=
    generalized_tube_lemma isCompact_singleton (Cycle.isCompact_trace Γ) hΩ_open hΓ_sub
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hV₂_open M₀ (hM₀_V₂ rfl)
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hclosed_sub : Metric.closedBall M₀ r ⊆ V₂ :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_ball
  let K_res : Set (Matrix (Fin n) (Fin n) ℂ × ℂ) := Metric.closedBall M₀ r ×ˢ Cycle.trace Γ
  have hres_cont : ContinuousOn
      (fun p : Matrix (Fin n) (Fin n) ℂ × ℂ ↦ resolvent p.1 p.2) K_res := fun p hp ↦ by
    obtain ⟨u, hu⟩ := hV₂_sub ⟨hclosed_sub hp.1, hΓ_sub_v₂ hp.2⟩
    exact ((hu ▸ NormedRing.inverse_continuousAt u).comp hΦ_cont.continuousAt).continuousWithinAt
  obtain ⟨R_Γ, hR_Γ⟩ :=
    ((isCompact_closedBall M₀ r).prod (Cycle.isCompact_trace Γ)).exists_bound_of_continuousOn
      hres_cont
  let logθ : ℂ → ℂ := fun z ↦ Complex.log (Complex.exp (-((θ : ℂ) * Complex.I)) * z) +
    (θ : ℂ) * Complex.I
  have hlogθ_diff : DifferentiableOn ℂ logθ Uθ := fun z hz ↦
    (((Complex.differentiableAt_log hz).comp z
      ((differentiableAt_const _).mul differentiableAt_id)).add_const _).differentiableWithinAt
  have hlogθ_exp : ∀ z : Uθ, Complex.exp (logθ z) = z := fun ⟨z, hz⟩ ↦ by
    have hne : Complex.exp (-((θ : ℂ) * Complex.I)) * z ≠ 0 := Complex.slitPlane_ne_zero hz
    dsimp only [logθ]
    rw [Complex.exp_add, Complex.exp_log hne, mul_comm (Complex.exp (-((θ : ℂ) * Complex.I))),
      mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  let fθ : holomorphicFunctions Uθ := of Uθ logθ hlogθ_diff
  obtain ⟨M_log, hM_log⟩ := (Cycle.isCompact_trace Γ).exists_bound_of_continuousOn
    ((differentiableOn_extend fθ).continuousOn.mono fun z hz ↦ (Cycle.isIn_iff.mp hΓ hz).1)
  let C : ℝ := ‖(2 * Real.pi * Complex.I)⁻¹‖ *
    ((∑ γ ∈ FreeAbelianGroup.support Γ, |(FreeAbelianGroup.coeff γ Γ : ℝ)| *
      ∫ t in Set.uIoc γ.a γ.b, ‖deriv γ t‖) * (M_log * R_Γ))
  refine ⟨V₁ ∩ Metric.ball M₀ 1 ∩ Metric.ball M₀ r,
    (hV₁_open.inter Metric.isOpen_ball).inter Metric.isOpen_ball,
    ⟨⟨hM₀_V₁ rfl, Metric.mem_ball_self zero_lt_one⟩, Metric.mem_ball_self hr_pos⟩,
    C, fun M ⟨⟨hMV₁, hM_ball1⟩, hM_ballr⟩ ↦ ?_⟩
  have hM_norm : ‖M‖ ≤ ‖M₀‖ + 1 := by
    have hd : ‖M - M₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hM_ball1
    calc
      ‖M‖ = ‖(M - M₀) + M₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖M - M₀‖ + ‖M₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖M₀‖ := by linarith
      _ = ‖M₀‖ + 1 := add_comm _ _
  have hM_W : spectrum ℂ M ⊆ W := fun z hz ↦ by
    by_contra hzW
    have hz_ball : z ∈ Metric.closedBall (0 : ℂ) (‖M₀‖ + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (spectrum.norm_le_norm_mul_of_mem hz).trans
        ((mul_le_of_le_one_right (norm_nonneg M) Matrix.l2_opNorm_one_le).trans hM_norm)
    have hunit : IsUnit (Φ (M, z)) := hV₁_sub ⟨hMV₁, hK_out_W₁ ⟨hz_ball, hzW⟩⟩
    exact (spectrum.mem_iff.mp hz) hunit
  have hM_Uθ : spectrum ℂ M ⊆ Uθ := hM_W.trans Set.inter_subset_left
  have hΓ_M : Γ.IsIn (↑Uθ \ spectrum ℂ M) := Cycle.isIn_iff.mpr fun z hz ↦
    ⟨(Cycle.isIn_iff.mp hΓ hz).1, fun hσ ↦ by
      obtain ⟨-, ⟨w, -, hwz⟩⟩ := hM_W hσ; exact w.property (hwz ▸ hz)⟩
  have hw_M : ∀ z ∈ spectrum ℂ M, Cycle.windingNumber z Γ = 1 := fun z hz ↦ by
    obtain ⟨-, ⟨w, hw, hwz⟩⟩ := hM_W hz; exact hwz ▸ hw
  refine ⟨holomorphicCalculusOn M Uθ hM_Uθ fθ,
    exp_holomorphicCalculusOn M Uθ hM_Uθ fθ (fun z ↦ by rw [of_apply]; exact hlogθ_exp z), ?_⟩
  exact norm_holomorphicCalculusOn_le M Uθ hM_Uθ fθ Γ hΓ_M hn hw_M hM_log fun z hz ↦
    hR_Γ (M, z) ⟨Metric.ball_subset_closedBall hM_ballr, hz⟩

private lemma isCompact_norm_le_and_inv_norm_le {n : ℕ} (R C : ℝ) :
    open scoped Matrix.Norms.L2Operator in
    IsCompact {M : Matrix (Fin n) (Fin n) ℂ | ‖M‖ ≤ R ∧ IsUnit M ∧ ‖M⁻¹‖ ≤ C} := by
  open scoped Matrix.Norms.L2Operator in
  let P : Set (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :=
    {p | ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ C ∧ p.1 * p.2 = 1 ∧ p.2 * p.1 = 1}
  have hP_sub : P ⊆ Metric.closedBall 0 R ×ˢ Metric.closedBall 0 C := fun ⟨_, _⟩ ⟨hM, hN, _⟩ ↦
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hM,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hN⟩
  have hP_closed : IsClosed P := by
    have hP_eq : P = {p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ | ‖p.1‖ ≤ R} ∩
        ({p | ‖p.2‖ ≤ C} ∩ ({p | p.1 * p.2 = 1} ∩ {p | p.2 * p.1 = 1})) := by
      ext p; simp only [P, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [hP_eq]
    exact ((isClosed_le continuous_fst.norm continuous_const).inter
      ((isClosed_le continuous_snd.norm continuous_const).inter
        ((isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter
          (isClosed_eq (continuous_snd.mul continuous_fst) continuous_const))))
  have himg : {M : Matrix (Fin n) (Fin n) ℂ | ‖M‖ ≤ R ∧ IsUnit M ∧ ‖M⁻¹‖ ≤ C} = Prod.fst '' P := by
    ext M; simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨hMR, hMu, hMinv⟩
      exact ⟨M, M⁻¹, ⟨hMR, hMinv,
        Matrix.mul_nonsing_inv M (Matrix.isUnit_iff_isUnit_det M |>.mp hMu),
        Matrix.nonsing_inv_mul M (Matrix.isUnit_iff_isUnit_det M |>.mp hMu)⟩, rfl⟩
    · rintro ⟨M', N, ⟨hMR, hNC, h1, h2⟩, rfl⟩
      exact ⟨hMR, ⟨⟨M', N, h1, h2⟩, rfl⟩, by rwa [Matrix.inv_eq_right_inv h1]⟩
  rw [himg]
  exact (((isCompact_closedBall 0 R).prod (isCompact_closedBall 0 C)).of_isClosed_subset
    hP_closed hP_sub).image continuous_fst

/-- Every invertible matrix `A : GL (Fin n) (𝒜 p)` admits a matrix logarithm
`B : Matrix (Fin n) (Fin n) (𝒜 p)` satisfying
`NormedSpace.exp B = (A : Matrix (Fin n) (Fin n) (𝒜 p))`. -/
theorem exists_exp_eq_of_isUnit_matrix (p : EntireWeight) (n : ℕ) (A : GL (Fin n) (𝒜 p)) :
    ∃ B : Matrix (Fin n) (Fin n) (𝒜 p),
      NormedSpace.exp B = (A : Matrix (Fin n) (Fin n) (𝒜 p)) := by
  open scoped Matrix.Norms.L2Operator Papers.arxiv_2303_05316.PiLp2Operator in
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Subsingleton.elim _ _⟩
  · let A_mat : Matrix (Fin n) (Fin n) (𝒜 p) := A
    let Ainv_mat : Matrix (Fin n) (Fin n) (𝒜 p) := (A⁻¹ : GL (Fin n) (𝒜 p))
    let M_k : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦ (p.weight k : ℂ) • coeffMatrix A_mat k
    let N_k : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦ (p.weight k : ℂ) • coeffMatrix Ainv_mat k
    have hcoeff_mul : ∀ (X Y : Matrix (Fin n) (Fin n) (𝒜 p)) (_ : X * Y = 1) (k : ℕ),
        ((p.weight k : ℂ) • coeffMatrix X k) * ((p.weight k : ℂ) • coeffMatrix Y k) = 1 := by
      intro X Y hXY k
      have hk : (p.weight k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.ne_zero k)
      have hcm := coeffMatrix_mul X Y k
      rw [hXY, coeffMatrix_one] at hcm
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_smul, ← hcm, smul_smul,
        mul_inv_cancel₀ hk, one_smul]
    have hMN : ∀ k : ℕ, M_k k * N_k k = 1 := hcoeff_mul A_mat Ainv_mat A.mul_inv
    have hNM : ∀ k : ℕ, N_k k * M_k k = 1 := hcoeff_mul Ainv_mat A_mat A.inv_mul
    let R : ℝ := (n : ℝ) * ‖A_mat‖
    let C : ℝ := (n : ℝ) * ‖Ainv_mat‖
    let K : Set (Matrix (Fin n) (Fin n) ℂ) :=
      {M : Matrix (Fin n) (Fin n) ℂ | ‖M‖ ≤ R ∧ IsUnit M ∧ ‖M⁻¹‖ ≤ C}
    have hM_mem : ∀ k : ℕ, M_k k ∈ K := fun k ↦ by
      have hpos : 0 < p.weight k := p.pos k
      refine ⟨?_, ⟨⟨M_k k, N_k k, hMN k, hNM k⟩, rfl⟩, ?_⟩
      · simpa only [M_k, R, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le] using
          weight_mul_l2_opNorm_coeffMatrix_le p n A_mat k
      · rw [Matrix.inv_eq_right_inv (hMN k)]
        simpa only [N_k, C, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le] using
          weight_mul_l2_opNorm_coeffMatrix_le p n Ainv_mat k
    choose V hV_open hV_mem C₀ hC₀ using fun M₀ : K ↦
      exists_local_log_bound_of_isUnit M₀.1 M₀.2.2.1
    obtain ⟨s, hs⟩ := (isCompact_norm_le_and_inv_norm_le R C).elim_finite_subcover
      (fun M₀ : K ↦ V M₀) (fun M₀ ↦ hV_open M₀)
      (fun M₀ hM₀ ↦ Set.mem_iUnion.mpr ⟨⟨M₀, hM₀⟩, hV_mem ⟨M₀, hM₀⟩⟩)
    let Ktilde : ℝ := ∑ M₀ ∈ s, max (C₀ M₀) 0 + 1
    have hlog_k : ∀ k : ℕ, ∃ L : Matrix (Fin n) (Fin n) ℂ,
        NormedSpace.exp L = M_k k ∧ ‖L‖ ≤ Ktilde := fun k ↦ by
      obtain ⟨M₀, hM₀_s, hM_V⟩ := Set.mem_iUnion₂.mp (hs (hM_mem k))
      obtain ⟨L, hL_exp, hL_norm⟩ := hC₀ M₀ (M_k k) hM_V
      have hsum_le : max (C₀ M₀) 0 ≤ ∑ M₁ ∈ s, max (C₀ M₁) 0 :=
        Finset.single_le_sum (fun M₁ _ ↦ le_max_right _ _) hM₀_s
      exact ⟨L, hL_exp, hL_norm.trans (by linarith [le_max_left (C₀ M₀) 0])⟩
    choose L hL_exp hL_norm using hlog_k
    have hbdd_ij : ∀ i j : Fin n,
        BddAbove (Set.range fun k : ℕ ↦ p.weight k * ‖(p.weight k : ℂ)⁻¹ * L k i j‖) := by
      intro i j; refine ⟨Ktilde, ?_⟩; rintro _ ⟨k, rfl⟩; dsimp only
      have hpos : 0 < p.weight k := p.pos k
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      exact (Matrix.norm_apply_le_l2_opNorm (L k) i j).trans (hL_norm k)
    let B : Matrix (Fin n) (Fin n) (𝒜 p) :=
      Matrix.of fun i j ↦ ofSeq (fun k ↦ (p.weight k : ℂ)⁻¹ * L k i j) (hbdd_ij i j)
    refine ⟨B, Matrix.ext fun i j ↦ ext_coeff fun k ↦ ?_⟩
    let φ : Matrix (Fin n) (Fin n) (𝒜 p) →+* Matrix (Fin n) (Fin n) ℂ :=
      RingHom.mapMatrix (charAlgHom p k : 𝒜 p →+* ℂ)
    let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) (𝒜 p)) :=
      NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin n) (Fin n) (𝒜 p))
    have hmap := NormedSpace.map_exp φ (continuous_id.matrix_map (continuous_charAlgHom p k)) B
    have hB_map : φ B = L k := by
      ext r s
      have hk : (p.weight k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.ne_zero k)
      simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.coe_coe, charAlgHom_apply,
        B, Matrix.of_apply, coeff_ofSeq]
      rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul]
    have hA_map : φ A_mat = M_k k := by ext r s; simp [φ, M_k]
    rw [hB_map, hL_exp k, ← hA_map] at hmap
    have h_entry := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X i j) hmap
    simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.coe_coe,
      charAlgHom_apply] at h_entry
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (p.ne_zero k)) h_entry

end MatrixLogarithm

/-! ### Generation of `SL_n(𝒜(p))` by elementary matrices -/

section ElementaryGeneration

/-- For every weight `p : EntireWeight` and `n : ℕ`, the special linear group `SL (Fin n) (𝒜 p)`
is generated by elementary matrices: `elementarySubgroup (Fin n) (𝒜 p) = ⊤`. -/
theorem elementarySubgroup_eq_top (p : EntireWeight) (n : ℕ) :
    elementarySubgroup (Fin n) (𝒜 p) = ⊤ := by
  open scoped Papers.arxiv_2303_05316.PiLp2Operator in
  rw [eq_top_iff]
  intro M _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim M 1]; exact Subgroup.one_mem _
  · obtain ⟨B, hB⟩ := exists_exp_eq_of_isUnit_matrix p n M.toGL
    have hB' : NormedSpace.exp B = (M : Matrix (Fin n) (Fin n) (𝒜 p)) := hB
    let _ : NormedAlgebra ℚ (𝒜 p) := NormedAlgebra.restrictScalars ℚ ℂ (𝒜 p)
    let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) (𝒜 p)) :=
      NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin n) (Fin n) (𝒜 p))
    let E : ℝ → Matrix (Fin n) (Fin n) (𝒜 p) := fun t ↦ NormedSpace.exp ((1 - t) • B)
    let Einv : ℝ → Matrix (Fin n) (Fin n) (𝒜 p) := fun t ↦ NormedSpace.exp (-((1 - t) • B))
    have hE_inv : ∀ t : ℝ, E t * Einv t = 1 := fun t ↦ Matrix.exp_mul_exp_neg ((1 - t) • B)
    let d : ℝ → 𝒜 p := fun t ↦ (Einv t).det
    let G : ℝ → Matrix (Fin n) (Fin n) (𝒜 p) :=
      fun t ↦ (E t).updateCol ⟨0, hn⟩ (d t • fun i ↦ E t i ⟨0, hn⟩)
    have hG_det : ∀ t : ℝ, (G t).det = 1 := fun t ↦ by
      have hupd : (E t).updateCol ⟨0, hn⟩ (fun i ↦ E t i ⟨0, hn⟩) = E t := by
        ext i j; by_cases hj : j = ⟨0, hn⟩ <;> simp [hj]
      dsimp only [G]
      rw [Matrix.det_updateCol_smul, hupd, mul_comm (d t), ← Matrix.det_mul,
        hE_inv t, Matrix.det_one]
    have hG_cont : Continuous G := by
      refine continuous_matrix fun i j ↦ ?_
      dsimp only [G, Matrix.updateCol_apply]
      have hE_cont : Continuous E :=
        NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
      have hEinv_cont : Continuous Einv :=
        NormedSpace.exp_continuous.comp
          ((continuous_const.sub continuous_id).smul continuous_const).neg
      by_cases hj : j = ⟨0, hn⟩
      · subst hj; exact hEinv_cont.matrix_det.mul (hE_cont.matrix_elem i ⟨0, hn⟩)
      · simpa [hj] using hE_cont.matrix_elem i j
    have hG_zero : G 0 = (M : Matrix (Fin n) (Fin n) (𝒜 p)) := by
      have hE0 : E 0 = (M : Matrix (Fin n) (Fin n) (𝒜 p)) := by simp [E, hB']
      have hd0 : d 0 = 1 := by
        have hmul : (E 0).det * d 0 = 1 := by
          simpa [d, Matrix.det_mul] using congrArg Matrix.det (hE_inv 0)
        rwa [hE0, M.det_coe, one_mul] at hmul
      ext i j; dsimp only [G, Matrix.updateCol_apply]
      by_cases hj : j = ⟨0, hn⟩
      · subst hj; simp [hE0, hd0]
      · simp [hj, hE0]
    have hG_one : G 1 = 1 := by
      have hE1 : E 1 = 1 := by simp [E]
      have hd1 : d 1 = 1 := by simp [d, Einv]
      ext i j; dsimp only [G, Matrix.updateCol_apply]
      by_cases hj : j = ⟨0, hn⟩
      · subst hj; simp [hE1, hd1]
      · simp [hj, hE1]
    exact (mem_elementarySubgroup_iff_joined_one n M).mpr
      ⟨{ toFun := fun t ↦ ⟨G t, hG_det t⟩
         continuous_toFun := continuous_induced_rng.mpr (hG_cont.comp continuous_subtype_val)
         source' := Subtype.ext hG_zero
         target' := Subtype.ext hG_one }⟩

end ElementaryGeneration

end EntireHadamardAlgebra

end Papers.arxiv_2303_05316
