module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Peter Kritzer, "Homogeneous
   algorithms and solvable problems on cones", arXiv:2311.15767,
   https://arxiv.org/abs/2311.15767, DOI: https://doi.org/10.1016/j.jco.2024.101840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15767.HomogeneousExamples

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Example 3: `M`-Fold Product Lipschitz Space with Norm-Adaptive Speedup

Formalization of Example 3 (`L891-927`) from David Krieg and Peter Kritzer, *Homogeneous algorithms
and solvable problems on cones* (`arXiv:2311.15767`):

1. **Product spaces `ProdLip01 M` and `ProdLip01Max M`**: `M`-fold products of `LipIcc01` equipped
   with the `ℓ₁`-Lipschitz norm `‖f‖ = ∑ i, ‖f i‖` and the max-supremum target norm
   `‖f‖ = max_i ‖f i‖_∞`, together with the canonical linear embedding `prodEmbed M`, unit ball
   `unitBallProdLip M`, and positively homogeneous measurement pool `prodInfoLip M` consisting of
   point evaluations `f i x` and component norms `‖f i‖`.
2. **Properties `(1)`, `(2)`, `(3')`**: `ex_product_properties` and `isPosHomProblem_prodLip`.
3. **Adaptive vs non-adaptive bounds**:
   - `example3_adaptive_upper_bound`: for `0 < M < n`, measuring the `M` component norms first and
     forming clamped equispaced piecewise-linear interpolants achieves error at most `2 / (n - M)`.
   - `example3_nonAdaptive_lower_bound`: for `0 < M`, `0 < n`, `M ≤ 2 * n`, every non-adaptive
     algorithm has worst-case error at least `M / (2 * n)`.
   - `example3_nonAdaptive_literal_counterexample`: for `M = 3` and `n = 1` (where `M > 2 * n`),
     the zero algorithm is non-adaptive and homogeneous with worst-case error `≤ 1 < 3 / 2`.
   - `example3_half_specialization`: for even `n ≥ 4` with `M = n / 2`, adaptive algorithms achieve
     `≤ 4 / n` while every non-adaptive algorithm has error `≥ 1 / 4`.

## Main declarations

* `Papers.arxiv_2311_15767.ProdLip01`, `Papers.arxiv_2311_15767.ProdLip01Max`,
  `Papers.arxiv_2311_15767.prodEmbed`, `Papers.arxiv_2311_15767.unitBallProdLip`,
  `Papers.arxiv_2311_15767.prodInfoLip`.
* `Papers.arxiv_2311_15767.ex_product_properties`,
  `Papers.arxiv_2311_15767.isPosHomProblem_prodLip`.
* `Papers.arxiv_2311_15767.example3_adaptive_upper_bound`,
  `Papers.arxiv_2311_15767.example3_nonAdaptive_lower_bound`,
  `Papers.arxiv_2311_15767.example3_nonAdaptive_literal_counterexample`,
  `Papers.arxiv_2311_15767.example3_half_specialization`.

## Source correspondence

* `Krieg_Kritzer_Accepted_Manuscript_2024.tex` (`arXiv:2311.15767`), Section 3, Example 3
  (`L891-927`): `ProdLip01`, `ProdLip01Max`, `prodEmbed`, `unitBallProdLip`, `prodInfoLip`,
  `ex_product_properties`, `isPosHomProblem_prodLip`, `example3_adaptive_upper_bound`,
  `example3_nonAdaptive_lower_bound`, `example3_nonAdaptive_literal_counterexample`,
  `example3_half_specialization`.

## Formalization notes

* At `L918-924` (`Krieg_Kritzer_Accepted_Manuscript_2024.tex`, `arXiv:2311.15767`), Example 3
  states the non-adaptive lower bound `M / (2 * n)` without restricting `M` and `n`. However, for
  every `f ∈ unitBallProdLip M`, `‖prodEmbed M f‖ = max_i ‖f i‖_∞ ≤ ∑ i, ‖f i‖ = ‖f‖ ≤ 1`, so
  the zero algorithm always has worst-case error at most `1`. When `M > 2 * n` (e.g., `M = 3`,
  `n = 1`), `1 < M / (2 * n)`, refuting the literal lower bound without `M ≤ 2 * n`
  (`example3_nonAdaptive_literal_counterexample`).
* `example3_nonAdaptive_lower_bound` provides the sharp repair under `hMn : M ≤ 2 * n` (when `0`
  samples occur for `n < M ≤ 2 * n`, the constant function `1` has `‖1‖_∞ = 1 ≥ M / (2 * n)`),
  and `example3_half_specialization` (`M = n / 2` for even `n ≥ 4`) satisfies `M ≤ 2 * n`
  automatically.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2311_15767

/-! ### 1. Product Lipschitz Spaces and Problem Setup (`L893-909`) -/

section ProductSpaces

/-- `M`-fold product space `ℱ_M` of `LipIcc01` functions with norm `∑ i, ‖f i‖`. -/
@[ext] structure ProdLip01 (M : ℕ) where
  /-- Component Lipschitz functions on `[0, 1]`. -/
  toFun : Fin M → LipIcc01

instance instFunLikeProdLip01 (M : ℕ) : FunLike (ProdLip01 M) (Fin M) LipIcc01 where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem ProdLip01.coe_mk {M : ℕ} (toFun : Fin M → LipIcc01) (i : Fin M) :
    (ProdLip01.mk toFun) i = toFun i :=
  rfl

theorem ProdLip01.coe_injective (M : ℕ) :
    Function.Injective (DFunLike.coe : ProdLip01 M → Fin M → LipIcc01) :=
  DFunLike.coe_injective

instance instZeroProdLip01 (M : ℕ) : Zero (ProdLip01 M) where
  zero := ⟨0⟩

instance instInhabitedProdLip01 (M : ℕ) : Inhabited (ProdLip01 M) := ⟨0⟩

@[simp]
theorem ProdLip01.zero_apply {M : ℕ} (i : Fin M) : (0 : ProdLip01 M) i = 0 :=
  rfl

instance instAddProdLip01 (M : ℕ) : Add (ProdLip01 M) where
  add f g := ⟨f.toFun + g.toFun⟩

@[simp]
theorem ProdLip01.add_apply {M : ℕ} (f g : ProdLip01 M) (i : Fin M) :
    (f + g) i = f i + g i :=
  rfl

instance instNegProdLip01 (M : ℕ) : Neg (ProdLip01 M) where
  neg f := ⟨-f.toFun⟩

@[simp]
theorem ProdLip01.neg_apply {M : ℕ} (f : ProdLip01 M) (i : Fin M) :
    (-f) i = -f i :=
  rfl

instance instSubProdLip01 (M : ℕ) : Sub (ProdLip01 M) where
  sub f g := ⟨f.toFun - g.toFun⟩

@[simp]
theorem ProdLip01.sub_apply {M : ℕ} (f g : ProdLip01 M) (i : Fin M) :
    (f - g) i = f i - g i :=
  rfl

instance instSMulNatProdLip01 (M : ℕ) : SMul ℕ (ProdLip01 M) where
  smul n f := ⟨n • f.toFun⟩

instance instSMulIntProdLip01 (M : ℕ) : SMul ℤ (ProdLip01 M) where
  smul k f := ⟨k • f.toFun⟩

instance instSMulRealProdLip01 (M : ℕ) : SMul ℝ (ProdLip01 M) where
  smul c f := ⟨c • f.toFun⟩

@[simp]
theorem ProdLip01.smul_apply {M : ℕ} (c : ℝ) (f : ProdLip01 M) (i : Fin M) :
    (c • f) i = c • f i :=
  rfl

instance instAddCommGroupProdLip01 (M : ℕ) : AddCommGroup (ProdLip01 M) :=
  (ProdLip01.coe_injective M).addCommGroup DFunLike.coe rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleRealProdLip01 (M : ℕ) : Module ℝ (ProdLip01 M) :=
  (ProdLip01.coe_injective M).module ℝ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

/-- The `ℓ₁`-sum norm `∑ i, ‖f i‖` on `ProdLip01 M`. -/
instance instNormProdLip01 (M : ℕ) : Norm (ProdLip01 M) where
  norm f := ∑ i : Fin M, ‖f i‖

theorem ProdLip01.norm_def {M : ℕ} (f : ProdLip01 M) :
    ‖f‖ = ∑ i : Fin M, ‖f i‖ :=
  rfl

theorem ProdLip01.norm_nonneg' {M : ℕ} (f : ProdLip01 M) : 0 ≤ ‖f‖ :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem ProdLip01.norm_smul_eq {M : ℕ} (c : ℝ) (f : ProdLip01 M) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  simp only [ProdLip01.norm_def, ProdLip01.smul_apply, norm_smul, ← Finset.mul_sum]

theorem ProdLip01.norm_add_le' {M : ℕ} (f g : ProdLip01 M) : ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  simp only [ProdLip01.norm_def, ProdLip01.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ norm_add_le (f i) (g i)

theorem ProdLip01.norm_eq_zero_iff' {M : ℕ} (f : ProdLip01 M) : ‖f‖ = 0 ↔ f = 0 := by
  rw [ProdLip01.norm_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ norm_nonneg (f i)]
  simp [DFunLike.ext_iff]

instance instNormedAddCommGroupProdLip01 (M : ℕ) : NormedAddCommGroup (ProdLip01 M) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := ProdLip01.norm_nonneg'
      norm_smul := ProdLip01.norm_smul_eq
      norm_triangle := ProdLip01.norm_add_le'
      norm_eq_zero_iff := ProdLip01.norm_eq_zero_iff' }

instance instNormedSpaceRealProdLip01 (M : ℕ) : NormedSpace ℝ (ProdLip01 M) :=
  NormedSpace.ofCore
    { norm_nonneg := ProdLip01.norm_nonneg'
      norm_smul := ProdLip01.norm_smul_eq
      norm_triangle := ProdLip01.norm_add_le'
      norm_eq_zero_iff := ProdLip01.norm_eq_zero_iff' }

/-- `M`-fold target space `𝒢_M` of `LipIcc01` functions with max-supremum norm
`max_i ‖f i‖_∞`. -/
@[ext] structure ProdLip01Max (M : ℕ) where
  /-- Component Lipschitz functions on `[0, 1]`. -/
  toFun : Fin M → LipIcc01

instance instFunLikeProdLip01Max (M : ℕ) : FunLike (ProdLip01Max M) (Fin M) LipIcc01 where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem ProdLip01Max.coe_mk {M : ℕ} (toFun : Fin M → LipIcc01) (i : Fin M) :
    (ProdLip01Max.mk toFun) i = toFun i :=
  rfl

theorem ProdLip01Max.coe_injective (M : ℕ) :
    Function.Injective (DFunLike.coe : ProdLip01Max M → Fin M → LipIcc01) :=
  DFunLike.coe_injective

instance instZeroProdLip01Max (M : ℕ) : Zero (ProdLip01Max M) where
  zero := ⟨0⟩

instance instInhabitedProdLip01Max (M : ℕ) : Inhabited (ProdLip01Max M) := ⟨0⟩

@[simp]
theorem ProdLip01Max.zero_apply {M : ℕ} (i : Fin M) : (0 : ProdLip01Max M) i = 0 :=
  rfl

instance instAddProdLip01Max (M : ℕ) : Add (ProdLip01Max M) where
  add f g := ⟨f.toFun + g.toFun⟩

@[simp]
theorem ProdLip01Max.add_apply {M : ℕ} (f g : ProdLip01Max M) (i : Fin M) :
    (f + g) i = f i + g i :=
  rfl

instance instNegProdLip01Max (M : ℕ) : Neg (ProdLip01Max M) where
  neg f := ⟨-f.toFun⟩

@[simp]
theorem ProdLip01Max.neg_apply {M : ℕ} (f : ProdLip01Max M) (i : Fin M) :
    (-f) i = -f i :=
  rfl

instance instSubProdLip01Max (M : ℕ) : Sub (ProdLip01Max M) where
  sub f g := ⟨f.toFun - g.toFun⟩

@[simp]
theorem ProdLip01Max.sub_apply {M : ℕ} (f g : ProdLip01Max M) (i : Fin M) :
    (f - g) i = f i - g i :=
  rfl

instance instSMulNatProdLip01Max (M : ℕ) : SMul ℕ (ProdLip01Max M) where
  smul n f := ⟨n • f.toFun⟩

instance instSMulIntProdLip01Max (M : ℕ) : SMul ℤ (ProdLip01Max M) where
  smul k f := ⟨k • f.toFun⟩

instance instSMulRealProdLip01Max (M : ℕ) : SMul ℝ (ProdLip01Max M) where
  smul c f := ⟨c • f.toFun⟩

@[simp]
theorem ProdLip01Max.smul_apply {M : ℕ} (c : ℝ) (f : ProdLip01Max M) (i : Fin M) :
    (c • f) i = c • f i :=
  rfl

instance instAddCommGroupProdLip01Max (M : ℕ) : AddCommGroup (ProdLip01Max M) :=
  (ProdLip01Max.coe_injective M).addCommGroup DFunLike.coe rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleRealProdLip01Max (M : ℕ) : Module ℝ (ProdLip01Max M) :=
  (ProdLip01Max.coe_injective M).module ℝ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

/-- The max-supremum norm `max_i ‖f i‖_∞` on `ProdLip01Max M`. -/
instance instNormProdLip01Max (M : ℕ) : Norm (ProdLip01Max M) where
  norm f := ((Finset.univ.sup fun i : Fin M ↦ ‖(f i).toContinuousMap‖₊ : ℝ≥0) : ℝ)

theorem ProdLip01Max.norm_def {M : ℕ} (f : ProdLip01Max M) :
    ‖f‖ = ((Finset.univ.sup fun i : Fin M ↦ ‖(f i).toContinuousMap‖₊ : ℝ≥0) : ℝ) :=
  rfl

theorem ProdLip01Max.norm_nonneg' {M : ℕ} (f : ProdLip01Max M) : 0 ≤ ‖f‖ :=
  NNReal.coe_nonneg _

theorem ProdLip01Max.norm_smul_eq {M : ℕ} (c : ℝ) (f : ProdLip01Max M) :
    ‖c • f‖ = ‖c‖ * ‖f‖ := by
  rw [ProdLip01Max.norm_def, ProdLip01Max.norm_def]
  have hsup : (Finset.univ.sup fun i : Fin M ↦ ‖((c • f) i).toContinuousMap‖₊) =
      ‖c‖₊ * Finset.univ.sup fun i : Fin M ↦ ‖(f i).toContinuousMap‖₊ := by
    have hcm : ∀ i : Fin M, ((c • f) i).toContinuousMap = c • (f i).toContinuousMap :=
      fun i ↦ by ext x; simp
    simp_rw [hcm, nnNorm_smul]
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup (f := fun j : Fin M ↦ ‖(f j).toContinuousMap‖₊) (Finset.mem_univ i))
        zero_le
    · rcases eq_or_ne ‖c‖₊ 0 with hc0 | hc0
      · simp [hc0]
      · rw [← le_inv_mul_iff₀ (pos_iff_ne_zero.mpr hc0)]
        refine Finset.sup_le fun i _ ↦ ?_
        rw [le_inv_mul_iff₀ (pos_iff_ne_zero.mpr hc0)]
        exact Finset.le_sup
          (f := fun j : Fin M ↦ ‖c‖₊ * ‖(f j).toContinuousMap‖₊) (Finset.mem_univ i)
  rw [hsup, NNReal.coe_mul, coe_nnNorm]

theorem ProdLip01Max.norm_add_le' {M : ℕ} (f g : ProdLip01Max M) :
    ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  rw [ProdLip01Max.norm_def, ProdLip01Max.norm_def, ProdLip01Max.norm_def, ← NNReal.coe_add]
  norm_cast
  refine Finset.sup_le fun i _ ↦ ?_
  have hcm : ((f + g) i).toContinuousMap = (f i).toContinuousMap + (g i).toContinuousMap := by
    ext x; simp
  rw [hcm]
  exact (nnNorm_add_le _ _).trans (add_le_add
    (Finset.le_sup (f := fun j : Fin M ↦ ‖(f j).toContinuousMap‖₊) (Finset.mem_univ i))
    (Finset.le_sup (f := fun j : Fin M ↦ ‖(g j).toContinuousMap‖₊) (Finset.mem_univ i)))

theorem ProdLip01Max.norm_eq_zero_iff' {M : ℕ} (f : ProdLip01Max M) : ‖f‖ = 0 ↔ f = 0 := by
  rw [ProdLip01Max.norm_def, NNReal.coe_eq_zero]
  change (Finset.univ.sup fun i : Fin M ↦ ‖(f i).toContinuousMap‖₊) = ⊥ ↔ f = 0
  rw [Finset.sup_eq_bot_iff]
  simp only [Finset.mem_univ, bot_eq_zero, nnNorm_eq_zero, forall_true_left]
  constructor
  · intro h
    rw [DFunLike.ext_iff]
    intro i
    ext x
    have hix := congrArg (fun φ : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ φ x) (h i)
    simpa using hix
  · rintro rfl i
    ext x
    simp

instance instNormedAddCommGroupProdLip01Max (M : ℕ) : NormedAddCommGroup (ProdLip01Max M) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := ProdLip01Max.norm_nonneg'
      norm_smul := ProdLip01Max.norm_smul_eq
      norm_triangle := ProdLip01Max.norm_add_le'
      norm_eq_zero_iff := ProdLip01Max.norm_eq_zero_iff' }

instance instNormedSpaceRealProdLip01Max (M : ℕ) : NormedSpace ℝ (ProdLip01Max M) :=
  NormedSpace.ofCore
    { norm_nonneg := ProdLip01Max.norm_nonneg'
      norm_smul := ProdLip01Max.norm_smul_eq
      norm_triangle := ProdLip01Max.norm_add_le'
      norm_eq_zero_iff := ProdLip01Max.norm_eq_zero_iff' }

theorem ProdLip01Max.norm_le_iff {M : ℕ} (f : ProdLip01Max M) {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ i : Fin M, (f i).supNorm ≤ C := by
  rw [ProdLip01Max.norm_def]
  calc
    ((Finset.univ.sup fun i : Fin M ↦ ‖(f i).toContinuousMap‖₊ : ℝ≥0) : ℝ) ≤ C
        ↔ (Finset.univ.sup fun i : Fin M ↦ ‖(f i).toContinuousMap‖₊) ≤ C.toNNReal := by
          rw [← Real.le_toNNReal_iff_coe_le hC]
    _ ↔ ∀ i : Fin M, ‖(f i).toContinuousMap‖₊ ≤ C.toNNReal := by
          simp [Finset.sup_le_iff]
    _ ↔ ∀ i : Fin M, (f i).supNorm ≤ C := by
          refine forall_congr' fun i ↦ ?_
          rw [LipIcc01.supNorm_def, ← coe_nnNorm, ← Real.le_toNNReal_iff_coe_le hC]

theorem ProdLip01Max.supNorm_le_norm {M : ℕ} (f : ProdLip01Max M) (i : Fin M) :
    (f i).supNorm ≤ ‖f‖ :=
  ((ProdLip01Max.norm_le_iff f (norm_nonneg f)).mp le_rfl) i

/-- Canonical linear embedding `S : ProdLip01 M →ₗ[ℝ] ProdLip01Max M`. -/
def prodEmbed (M : ℕ) : ProdLip01 M →ₗ[ℝ] ProdLip01Max M where
  toFun f := ⟨f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem prodEmbed_apply {M : ℕ} (f : ProdLip01 M) (i : Fin M) :
    prodEmbed M f i = f i := by
  rw [prodEmbed]; rfl

/-- Unit ball `F_M = { f : ProdLip01 M | ‖f‖ ≤ 1 }`. -/
def unitBallProdLip (M : ℕ) : Set (ProdLip01 M) :=
  Metric.closedBall (0 : ProdLip01 M) 1

theorem unitBallProdLip_def (M : ℕ) :
    unitBallProdLip M = Metric.closedBall (0 : ProdLip01 M) 1 := by
  rw [unitBallProdLip]

@[simp]
theorem mem_unitBallProdLip_iff {M : ℕ} {f : ProdLip01 M} :
    f ∈ unitBallProdLip M ↔ ‖f‖ ≤ 1 := by
  rw [unitBallProdLip_def, Metric.mem_closedBall, dist_zero_right]

theorem zero_mem_unitBallProdLip (M : ℕ) : (0 : ProdLip01 M) ∈ unitBallProdLip M := by
  simp

/-- Information pool `Λ_M` consisting of point evaluations `f i x` and component norms `‖f i‖`. -/
def prodInfoLip (M : ℕ) : Set (ProdLip01 M → ℝ) :=
  { L | (∃ (i : Fin M) (x : Set.Icc (0 : ℝ) 1), L = fun f ↦ f i x) ∨
      (∃ i : Fin M, L = fun f ↦ ‖f i‖) }

theorem prodInfoLip_def (M : ℕ) :
    prodInfoLip M =
      { L : ProdLip01 M → ℝ |
        (∃ (i : Fin M) (x : Set.Icc (0 : ℝ) 1), L = fun f ↦ f i x) ∨
          (∃ i : Fin M, L = fun f ↦ ‖f i‖) } := by
  rw [prodInfoLip]

@[simp]
theorem mem_prodInfoLip_iff {M : ℕ} {L : ProdLip01 M → ℝ} :
    L ∈ prodInfoLip M ↔
      (∃ (i : Fin M) (x : Set.Icc (0 : ℝ) 1), L = fun f ↦ f i x) ∨
        (∃ i : Fin M, L = fun f ↦ ‖f i‖) := by
  rw [prodInfoLip_def]; rfl

/-- Verification of `(1)`, `(2)`, and `(3')` for Example 3. -/
theorem ex_product_properties (M : ℕ) :
    ((unitBallProdLip M).Nonempty ∧ IsRealConvex ℝ (unitBallProdLip M) ∧
        Balanced ℝ (unitBallProdLip M)) ∧
      IsLinearMap ℝ (prodEmbed M : ProdLip01 M → ProdLip01Max M) ∧
      (∀ L ∈ prodInfoLip M, IsPosHomogeneous ℝ L) := by
  refine ⟨⟨⟨0, zero_mem_unitBallProdLip M⟩, ?_, ?_⟩, ?_, ?_⟩
  · rw [isRealConvex_iff_convex, unitBallProdLip_def]
    exact convex_closedBall (0 : ProdLip01 M) 1
  · rw [unitBallProdLip_def]
    exact balanced_closedBall_zero (𝕜 := ℝ) (E := ProdLip01 M) (r := 1)
  · exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · intro L hL r hr f
    rcases mem_prodInfoLip_iff.mp hL with ⟨i, x, rfl⟩ | ⟨i, rfl⟩
    · simp [smul_eq_mul]
    · simp [norm_smul, abs_of_nonneg hr]

/-- Example 3 defines a positively homogeneous problem over `ℝ`. -/
theorem isPosHomProblem_prodLip (M : ℕ) :
    IsPosHomProblem ℝ (prodEmbed M) (unitBallProdLip M) (prodInfoLip M) := by
  have h := ex_product_properties M
  rw [isPosHomProblem_iff]
  exact ⟨h.1.1, balanced_isStarShapedAtZero h.1.2.2,
    isPosHomogeneous_of_linear (prodEmbed M), h.2.2⟩

end ProductSpaces

/-! ### 2. Equispaced Piecewise-Linear Interpolation and Adaptive Upper Bound (`L910-916`) -/

section AdaptiveUpperBound

private def equispacedNode (m r : ℕ) : ℝ :=
  ((r : ℝ) + 1 / 2) / (m : ℝ)

private lemma equispacedNode_mem_Icc {m r : ℕ} (hr : r < m) :
    equispacedNode m r ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  refine ⟨by dsimp [equispacedNode]; positivity, ?_⟩
  dsimp [equispacedNode]
  rw [div_le_one hm]
  have hr1 : (r : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hr
  linarith

private def equispacedPoint (m r : ℕ) (hr : r < m) : Set.Icc (0 : ℝ) 1 :=
  ⟨equispacedNode m r, equispacedNode_mem_Icc hr⟩

private def clampedRamp (a h x : ℝ) : ℝ :=
  min (max (x - a) 0) h

private lemma abs_clampedRamp_sub_le (a h x y : ℝ) :
    |clampedRamp a h x - clampedRamp a h y| ≤ |x - y| := by
  dsimp only [clampedRamp]
  have h1 : ∀ u v : ℝ, min u h - min v h ≤ |u - v| := fun u v ↦ by
    have hle : min u h - |u - v| ≤ min v h :=
      le_min (by linarith [min_le_left u h, le_abs_self (u - v)])
        (by linarith [min_le_right u h, abs_nonneg (u - v)])
    linarith
  have hmin : |min (max (x - a) 0) h - min (max (y - a) 0) h| ≤
      |max (x - a) 0 - max (y - a) 0| :=
    abs_sub_le_iff.mpr ⟨h1 _ _, by rw [abs_sub_comm]; exact h1 _ _⟩
  have h2 : ∀ u v : ℝ, max u 0 - max v 0 ≤ |u - v| := fun u v ↦
    sub_le_iff_le_add'.mpr (max_le (by linarith [le_max_left v 0, le_abs_self (u - v)])
      (le_add_of_le_of_nonneg (le_max_right v 0) (abs_nonneg _)))
  have hmax : |max (x - a) 0 - max (y - a) 0| ≤ |(x - a) - (y - a)| :=
    abs_sub_le_iff.mpr ⟨h2 _ _, by rw [abs_sub_comm]; exact h2 _ _⟩
  exact hmin.trans (hmax.trans_eq (by rw [show (x - a) - (y - a) = x - y by ring]))

private def pwlEquispacedRaw (m : ℕ) (vals : ℕ → ℝ) (x : ℝ) : ℝ :=
  if m = 0 then 0
  else vals 0 + ∑ r ∈ Finset.range (m - 1),
    ((vals (r + 1) - vals r) * (m : ℝ)) * clampedRamp (equispacedNode m r) (1 / (m : ℝ)) x

private lemma pwlEquispacedRaw_lipschitz (m : ℕ) (vals : ℕ → ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x : Set.Icc (0 : ℝ) 1 ↦ pwlEquispacedRaw m vals x.1) := by
  by_cases hm0 : m = 0
  · refine ⟨0, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp [pwlEquispacedRaw, hm0]
  · let Kreal : ℝ := ∑ r ∈ Finset.range (m - 1), |(vals (r + 1) - vals r) * (m : ℝ)|
    have hK0 : 0 ≤ Kreal := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨Real.toNNReal Kreal, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.coe_toNNReal Kreal hK0]
    dsimp only [pwlEquispacedRaw]
    simp only [ite_eq_right_iff.mpr (fun h ↦ (hm0 h).elim)]
    rw [show (vals 0 + ∑ r ∈ Finset.range (m - 1),
          ((vals (r + 1) - vals r) * (m : ℝ)) *
            clampedRamp (equispacedNode m r) (1 / (m : ℝ)) x.1) -
        (vals 0 + ∑ r ∈ Finset.range (m - 1),
          ((vals (r + 1) - vals r) * (m : ℝ)) *
            clampedRamp (equispacedNode m r) (1 / (m : ℝ)) y.1) =
        ∑ r ∈ Finset.range (m - 1), ((vals (r + 1) - vals r) * (m : ℝ)) *
          (clampedRamp (equispacedNode m r) (1 / (m : ℝ)) x.1 -
            clampedRamp (equispacedNode m r) (1 / (m : ℝ)) y.1) by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring]
    calc
      |∑ r ∈ Finset.range (m - 1), ((vals (r + 1) - vals r) * (m : ℝ)) *
          (clampedRamp (equispacedNode m r) (1 / (m : ℝ)) x.1 -
            clampedRamp (equispacedNode m r) (1 / (m : ℝ)) y.1)|
          ≤ ∑ r ∈ Finset.range (m - 1), |((vals (r + 1) - vals r) * (m : ℝ)) *
              (clampedRamp (equispacedNode m r) (1 / (m : ℝ)) x.1 -
                clampedRamp (equispacedNode m r) (1 / (m : ℝ)) y.1)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.range (m - 1), |(vals (r + 1) - vals r) * (m : ℝ)| * |x.1 - y.1| := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_clampedRamp_sub_le _ _ _ _) (abs_nonneg _)
      _ = Kreal * |x.1 - y.1| := (Finset.sum_mul _ _ _).symm

private def pwlEquispaced (m : ℕ) (vals : ℕ → ℝ) : LipIcc01 :=
  ⟨fun x ↦ pwlEquispacedRaw m vals x.1, pwlEquispacedRaw_lipschitz m vals⟩

private lemma pwlEquispaced_approx (f : LipIcc01) {m : ℕ} (hm : 0 < m) (vals : ℕ → ℝ)
    (hvals : ∀ r (hr : r < m), vals r = f (equispacedPoint m r hr)) :
    ((pwlEquispaced m vals) - f).supNorm ≤ ‖f‖ / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  rw [LipIcc01.supNorm_le_iff _ (div_nonneg (norm_nonneg f) hm_pos.le)]
  intro x
  rw [LipIcc01.sub_apply, abs_sub_comm]
  change |f x - pwlEquispacedRaw m vals x.1| ≤ ‖f‖ / (m : ℝ)
  dsimp only [pwlEquispacedRaw]
  rw [ite_eq_right_iff.mpr fun h ↦ (hm.ne' h).elim]
  by_cases hle0 : x.1 ≤ equispacedNode m 0
  · have hsum0 : ∑ r ∈ Finset.range (m - 1),
        ((vals (r + 1) - vals r) * (m : ℝ)) * clampedRamp (equispacedNode m r) (1 / (m : ℝ)) x.1 =
        0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hle_r : x.1 ≤ equispacedNode m r := by
        refine hle0.trans (div_le_div_of_nonneg_right ?_ hm_pos.le)
        linarith [show (0 : ℝ) ≤ r by positivity]
      have hcr : clampedRamp (equispacedNode m r) (1 / (m : ℝ)) x.1 = 0 := by
        dsimp only [clampedRamp]
        rw [max_eq_right (sub_nonpos.mpr hle_r), min_eq_left (by positivity)]
      rw [hcr, mul_zero]
    rw [hsum0, add_zero, hvals 0 hm]
    have hdist : |x.1 - (equispacedPoint m 0 hm).1| ≤ 1 / (m : ℝ) := by
      change |x.1 - equispacedNode m 0| ≤ 1 / (m : ℝ)
      rw [abs_of_nonpos (sub_nonpos.mpr hle0)]
      dsimp only [equispacedNode]
      rw [Nat.cast_zero, zero_add]
      have hx0 : 0 ≤ x.1 := x.2.1
      have h12 : (1 / 2 : ℝ) / (m : ℝ) ≤ 1 / (m : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hm_pos.le
      linarith
    exact (f.abs_sub_le_lipConst x (equispacedPoint m 0 hm)).trans
      ((mul_le_mul f.lipConst_le_norm hdist (abs_nonneg _) (norm_nonneg f)).trans_eq
        (mul_one_div _ _))
  · have hgt0 : equispacedNode m 0 < x.1 := not_le.mp hle0
    by_cases hge_end : equispacedNode m (m - 1) ≤ x.1
    · have hsum_end : ∑ r ∈ Finset.range (m - 1),
          ((vals (r + 1) - vals r) * (m : ℝ)) *
            clampedRamp (equispacedNode m r) (1 / (m : ℝ)) x.1 = vals (m - 1) - vals 0 := by
        have hterm : ∀ r ∈ Finset.range (m - 1),
            ((vals (r + 1) - vals r) * (m : ℝ)) *
              clampedRamp (equispacedNode m r) (1 / (m : ℝ)) x.1 = vals (r + 1) - vals r := by
          intro r hr
          have hr_lt : r < m - 1 := Finset.mem_range.mp hr
          have hnode : equispacedNode m r + 1 / (m : ℝ) ≤ x.1 := by
            have h1 : equispacedNode m r + 1 / (m : ℝ) = equispacedNode m (r + 1) := by
              dsimp [equispacedNode]; push_cast; ring
            have h2 : equispacedNode m (r + 1) ≤ equispacedNode m (m - 1) := by
              dsimp [equispacedNode]
              have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt hr_lt
              exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
            linarith
          have hcr : clampedRamp (equispacedNode m r) (1 / (m : ℝ)) x.1 = 1 / (m : ℝ) := by
            dsimp only [clampedRamp]
            rw [max_eq_left (by linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]),
              min_eq_right (by linarith)]
          rw [hcr, mul_assoc, mul_one_div_cancel hm_ne, mul_one]
        rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub]
      rw [hsum_end, add_sub_cancel, hvals (m - 1) (Nat.sub_lt hm zero_lt_one)]
      have hdist : |x.1 - (equispacedPoint m (m - 1) (Nat.sub_lt hm zero_lt_one)).1| ≤
          1 / (m : ℝ) := by
        change |x.1 - equispacedNode m (m - 1)| ≤ 1 / (m : ℝ)
        rw [abs_of_nonneg (sub_nonneg.mpr hge_end)]
        have hx1 : x.1 ≤ 1 := x.2.2
        have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub hm, Nat.cast_one]
        have hdiff : 1 - equispacedNode m (m - 1) = (1 / 2 : ℝ) / (m : ℝ) := by
          dsimp [equispacedNode]; rw [hm1]; field_simp [hm_ne]; ring
        have h12 : (1 / 2 : ℝ) / (m : ℝ) ≤ 1 / (m : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hm_pos.le
        linarith
      exact (f.abs_sub_le_lipConst x (equispacedPoint m (m - 1) _)).trans
        ((mul_le_mul f.lipConst_le_norm hdist (abs_nonneg _) (norm_nonneg f)).trans_eq
          (mul_one_div _ _))
    · have hlt_end : x.1 < equispacedNode m (m - 1) := not_le.mp hge_end
      have hm2 : 2 ≤ m := by
        by_contra hlt2
        have hm1 : m = 1 := by omega
        subst hm1
        simp at hgt0 hlt_end
        linarith
      let S : Finset ℕ := (Finset.range (m - 1)).filter fun r ↦ equispacedNode m r ≤ x.1
      have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt0.le⟩
      let k := S.max' ⟨0, h0S⟩
      have hk_mem := Finset.max'_mem S ⟨0, h0S⟩
      have hk_lt : k < m - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
      have hk_le : equispacedNode m k ≤ x.1 := (Finset.mem_filter.mp hk_mem).2
      have hxk1 : x.1 ≤ equispacedNode m (k + 1) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_lt) with heq | hlt'
        · rw [show k + 1 = m - 1 from heq]; exact hlt_end.le
        · by_contra hgt'
          have hk1S : k + 1 ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt', (not_le.mp hgt').le⟩
          have := Finset.le_max' S (k + 1) hk1S
          omega
      have hsplit1 : ∑ r ∈ Finset.range (m - 1),
          ((vals (r + 1) - vals r) * (m : ℝ)) *
            clampedRamp (equispacedNode m r) (1 / (m : ℝ)) x.1 =
          (∑ r ∈ Finset.range (k + 1),
            ((vals (r + 1) - vals r) * (m : ℝ)) *
              clampedRamp (equispacedNode m r) (1 / (m : ℝ)) x.1) +
          ∑ r ∈ Finset.Ico (k + 1) (m - 1),
            ((vals (r + 1) - vals r) * (m : ℝ)) *
              clampedRamp (equispacedNode m r) (1 / (m : ℝ)) x.1 :=
        (Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hk_lt)).symm
      have htail0 : ∑ r ∈ Finset.Ico (k + 1) (m - 1),
          ((vals (r + 1) - vals r) * (m : ℝ)) *
            clampedRamp (equispacedNode m r) (1 / (m : ℝ)) x.1 = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hkr : k + 1 ≤ r := (Finset.mem_Ico.mp hr).1
        have hkr' : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
        have hxr : x.1 ≤ equispacedNode m r := by
          refine hxk1.trans ?_
          dsimp [equispacedNode]
          exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
        have hcr : clampedRamp (equispacedNode m r) (1 / (m : ℝ)) x.1 = 0 := by
          dsimp only [clampedRamp]
          rw [max_eq_right (sub_nonpos.mpr hxr), min_eq_left (by positivity)]
        rw [hcr, mul_zero]
      have hpref : ∑ r ∈ Finset.range k,
          ((vals (r + 1) - vals r) * (m : ℝ)) *
            clampedRamp (equispacedNode m r) (1 / (m : ℝ)) x.1 = vals k - vals 0 := by
        have hterm : ∀ r ∈ Finset.range k,
            ((vals (r + 1) - vals r) * (m : ℝ)) *
              clampedRamp (equispacedNode m r) (1 / (m : ℝ)) x.1 = vals (r + 1) - vals r := by
          intro r hr
          have hr1 : equispacedNode m r + 1 / (m : ℝ) = equispacedNode m (r + 1) := by
            dsimp [equispacedNode]; push_cast; ring
          have hrk' : ((r + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hr
          have hrk : equispacedNode m (r + 1) ≤ equispacedNode m k := by
            dsimp [equispacedNode]
            exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
          have hcr : clampedRamp (equispacedNode m r) (1 / (m : ℝ)) x.1 = 1 / (m : ℝ) := by
            dsimp only [clampedRamp]
            rw [max_eq_left (by linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]),
              min_eq_right (by linarith)]
          rw [hcr, mul_assoc, mul_one_div_cancel hm_ne, mul_one]
        rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub]
      let θ : ℝ := (x.1 - equispacedNode m k) * (m : ℝ)
      have hstep_len : equispacedNode m (k + 1) - equispacedNode m k = 1 / (m : ℝ) := by
        dsimp [equispacedNode]; push_cast; ring
      have hθ0 : 0 ≤ θ := mul_nonneg (sub_nonneg.mpr hk_le) hm_pos.le
      have hθ1 : θ ≤ 1 := by
        dsimp [θ]
        calc
          (x.1 - equispacedNode m k) * (m : ℝ)
              ≤ (equispacedNode m (k + 1) - equispacedNode m k) * (m : ℝ) :=
                mul_le_mul_of_nonneg_right (sub_le_sub_right hxk1 _) hm_pos.le
          _ = (1 / (m : ℝ)) * (m : ℝ) := by rw [hstep_len]
          _ = 1 := one_div_mul_cancel hm_ne
      have hcr_k :
          clampedRamp (equispacedNode m k) (1 / (m : ℝ)) x.1 = x.1 - equispacedNode m k := by
        dsimp only [clampedRamp]
        rw [max_eq_left (sub_nonneg.mpr hk_le), min_eq_left (by linarith)]
      have hpwl_eq : vals 0 + ∑ r ∈ Finset.range (m - 1),
          ((vals (r + 1) - vals r) * (m : ℝ)) *
            clampedRamp (equispacedNode m r) (1 / (m : ℝ)) x.1 =
          (1 - θ) * vals k + θ * vals (k + 1) := by
        rw [hsplit1, htail0, add_zero, Finset.sum_range_succ, hpref, hcr_k]
        dsimp [θ]; ring
      rw [hpwl_eq, hvals k (by omega), hvals (k + 1) (by omega)]
      have hf_split : f x - ((1 - θ) * f (equispacedPoint m k (by omega)) +
            θ * f (equispacedPoint m (k + 1) (by omega))) =
          (1 - θ) * (f x - f (equispacedPoint m k (by omega))) +
            θ * (f x - f (equispacedPoint m (k + 1) (by omega))) := by ring
      have hd1 : |x.1 - (equispacedPoint m k (by omega)).1| ≤ 1 / (m : ℝ) := by
        change |x.1 - equispacedNode m k| ≤ 1 / (m : ℝ)
        rw [abs_of_nonneg (sub_nonneg.mpr hk_le)]
        linarith
      have hd2 : |x.1 - (equispacedPoint m (k + 1) (by omega)).1| ≤ 1 / (m : ℝ) := by
        change |x.1 - equispacedNode m (k + 1)| ≤ 1 / (m : ℝ)
        rw [abs_of_nonpos (sub_nonpos.mpr hxk1)]
        linarith
      have hb1 : |f x - f (equispacedPoint m k (by omega))| ≤ ‖f‖ / (m : ℝ) :=
        (f.abs_sub_le_lipConst _ _).trans
          ((mul_le_mul f.lipConst_le_norm hd1 (abs_nonneg _) (norm_nonneg f)).trans_eq
            (mul_one_div _ _))
      have hb2 : |f x - f (equispacedPoint m (k + 1) (by omega))| ≤ ‖f‖ / (m : ℝ) :=
        (f.abs_sub_le_lipConst _ _).trans
          ((mul_le_mul f.lipConst_le_norm hd2 (abs_nonneg _) (norm_nonneg f)).trans_eq
            (mul_one_div _ _))
      rw [hf_split]
      calc
        |(1 - θ) * (f x - f (equispacedPoint m k (by omega))) +
            θ * (f x - f (equispacedPoint m (k + 1) (by omega)))|
            ≤ |(1 - θ) * (f x - f (equispacedPoint m k (by omega)))| +
                |θ * (f x - f (equispacedPoint m (k + 1) (by omega)))| := abs_add_le _ _
        _ = (1 - θ) * |f x - f (equispacedPoint m k (by omega))| +
              θ * |f x - f (equispacedPoint m (k + 1) (by omega))| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
        _ ≤ (1 - θ) * (‖f‖ / (m : ℝ)) + θ * (‖f‖ / (m : ℝ)) :=
              add_le_add (mul_le_mul_of_nonneg_left hb1 (by linarith))
                (mul_le_mul_of_nonneg_left hb2 hθ0)
        _ = ‖f‖ / (m : ℝ) := by ring

private def allocCount (M n : ℕ) (ν : ℝ) : ℕ :=
  if ν < 2 / ((n : ℝ) - M) then 0 else Nat.ceil (ν * ((n : ℝ) - M) / 2)

private lemma allocCount_le {M n : ℕ} (hMn : M < n) {ν : ℝ} (hν : 0 ≤ ν) :
    (allocCount M n ν : ℝ) ≤ ν * ((n : ℝ) - M) := by
  have hden : (0 : ℝ) < (n : ℝ) - M := by
    have : (M : ℝ) < n := by exact_mod_cast hMn
    linarith
  dsimp only [allocCount]
  split_ifs with hlt
  · rw [Nat.cast_zero]
    exact mul_nonneg hν hden.le
  · have hge : 2 / ((n : ℝ) - M) ≤ ν := not_lt.mp hlt
    have hx1 : 1 ≤ ν * ((n : ℝ) - M) / 2 := by
      have := mul_le_mul_of_nonneg_right hge hden.le
      rw [div_mul_cancel₀ _ hden.ne'] at this
      linarith
    have hceil : (Nat.ceil (ν * ((n : ℝ) - M) / 2) : ℝ) < ν * ((n : ℝ) - M) / 2 + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    linarith

private def prefixAlloc (M : ℕ) (m : Fin M → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin M, if i.1 < k then m i else 0

private lemma prefixAlloc_zero (M : ℕ) (m : Fin M → ℕ) : prefixAlloc M m 0 = 0 := by
  simp [prefixAlloc]

private lemma prefixAlloc_succ {M : ℕ} (m : Fin M → ℕ) {k : ℕ} (hk : k < M) :
    prefixAlloc M m (k + 1) = prefixAlloc M m k + m ⟨k, hk⟩ := by
  dsimp only [prefixAlloc]
  have hterm : ∀ i : Fin M, (if i.1 < k + 1 then m i else 0) =
      (if i.1 < k then m i else 0) + (if i = ⟨k, hk⟩ then m ⟨k, hk⟩ else 0) := by
    intro i
    by_cases hi : i.1 < k
    · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by subst h; exact Nat.lt_irrefl _ hi
      simp [hi, Nat.lt_succ_of_lt hi, hne]
    · by_cases heq : i.1 = k
      · have hieq : i = ⟨k, hk⟩ := Fin.ext heq
        subst hieq
        simp
      · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ heq (congrArg Fin.val h)
        have hnot : ¬ i.1 < k + 1 := by omega
        simp [hi, hnot, hne]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma prefixAlloc_mono {M : ℕ} (m : Fin M → ℕ) {a b : ℕ} (hab : a ≤ b) :
    prefixAlloc M m a ≤ prefixAlloc M m b :=
  Finset.sum_le_sum fun i _ ↦ by
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact Nat.zero_le _
    · exact le_rfl

private lemma prefixAlloc_full (M : ℕ) (m : Fin M → ℕ) :
    prefixAlloc M m M = ∑ i : Fin M, m i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.2]

private def prodAdaptQueryAux (M : ℕ) (hM : 0 < M) (m : Fin M → ℕ) (off : ℕ) :
    ProdLip01 M → ℝ :=
  let S : Finset (Fin M) := Finset.univ.filter fun i ↦ off < prefixAlloc M m (i.1 + 1)
  if hS : S.Nonempty then
    let i := S.min' hS
    let r := off - prefixAlloc M m i.1
    if hr : r < m i then fun f ↦ f i (equispacedPoint (m i) r hr)
    else fun f ↦ ‖f ⟨0, hM⟩‖
  else fun f ↦ ‖f ⟨0, hM⟩‖

private def prodAdaptQuery (M n : ℕ) (hM : 0 < M) (j : ℕ) (prev : Fin j → ℝ) :
    ProdLip01 M → ℝ :=
  if hj : j < M then fun f ↦ ‖f ⟨j, hj⟩‖
  else prodAdaptQueryAux M hM (fun i ↦ allocCount M n (prev ⟨i.1, by omega⟩)) (j - M)

private lemma prodAdaptQuery_mem {M n : ℕ} (hM : 0 < M) (j : ℕ) (prev : Fin j → ℝ) :
    prodAdaptQuery M n hM j prev ∈ prodInfoLip M := by
  dsimp only [prodAdaptQuery, prodAdaptQueryAux]
  split_ifs with hj hS hr
  · exact mem_prodInfoLip_iff.mpr (Or.inr ⟨⟨j, hj⟩, rfl⟩)
  · exact mem_prodInfoLip_iff.mpr (Or.inl ⟨_, _, rfl⟩)
  · exact mem_prodInfoLip_iff.mpr (Or.inr ⟨⟨0, hM⟩, rfl⟩)
  · exact mem_prodInfoLip_iff.mpr (Or.inr ⟨⟨0, hM⟩, rfl⟩)

private def prodAdaptAlg (M n : ℕ) (hM : 0 < M) (hMn : M < n) :
    Alg n ℝ (ProdLip01 M) (ProdLip01Max M) (prodInfoLip M) where
  info :=
    { selector := fun j prev ↦ prodAdaptQuery M n hM j.1 prev
      mem_pool := fun j prev ↦ prodAdaptQuery_mem hM j.1 prev }
  recovery y :=
    ⟨fun i ↦
      let m : Fin M → ℕ := fun u ↦ allocCount M n (y ⟨u.1, u.2.trans hMn⟩)
      pwlEquispaced (m i) fun r ↦
        if hidx : M + prefixAlloc M m i.1 + r < n then y ⟨M + prefixAlloc M m i.1 + r, hidx⟩
        else 0⟩

/-- Adaptive upper bound for Example 3 (`L910-916`): for `0 < M < n`, an `n`-measurement adaptive
algorithm achieves worst-case error at most `2 / (n - M)` on `unitBallProdLip M`. -/
theorem example3_adaptive_upper_bound {M n : ℕ} (hM : 0 < M) (hMn : M < n) :
    ∃ A : Alg n ℝ (ProdLip01 M) (ProdLip01Max M) (prodInfoLip M),
      worstCaseErr A.eval (prodEmbed M) (unitBallProdLip M) ≤
        ENNReal.ofReal (2 / ((n : ℝ) - M)) := by
  refine ⟨prodAdaptAlg M n hM hMn, ?_⟩
  rw [worstCaseErr_def]
  refine iSup₂_le fun f hf ↦ ?_
  rw [mem_unitBallProdLip_iff, ProdLip01.norm_def] at hf
  have hMn_pos : (0 : ℝ) < (n : ℝ) - M := by
    have : (M : ℝ) < n := by exact_mod_cast hMn
    linarith
  let y := (prodAdaptAlg M n hM hMn).info.eval f
  have hy_apply : ∀ j : Fin n,
      y j = prodAdaptQuery M n hM j.1 (fun a : Fin j.1 ↦ y ⟨a.1, a.2.trans j.2⟩) f :=
    fun j ↦ (prodAdaptAlg M n hM hMn).info.eval_apply f j
  have hy_norm : ∀ i : Fin M, y ⟨i.1, i.2.trans hMn⟩ = ‖f i‖ := by
    intro i
    rw [hy_apply ⟨i.1, i.2.trans hMn⟩]
    dsimp only [prodAdaptQuery]
    rw [dite_eq_left i.2]
  let m : Fin M → ℕ := fun i ↦ allocCount M n ‖f i‖
  have hm_sum_real : ((∑ i : Fin M, m i : ℕ) : ℝ) ≤ (n : ℝ) - M := by
    rw [Nat.cast_sum]
    calc
      ∑ i : Fin M, (m i : ℝ)
          ≤ ∑ i : Fin M, ‖f i‖ * ((n : ℝ) - M) :=
            Finset.sum_le_sum fun i _ ↦ allocCount_le hMn (norm_nonneg (f i))
      _ = (∑ i : Fin M, ‖f i‖) * ((n : ℝ) - M) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ((n : ℝ) - M) := mul_le_mul_of_nonneg_right hf hMn_pos.le
      _ = (n : ℝ) - M := one_mul _
  have hm_sum_nat : ∑ i : Fin M, m i ≤ n - M := by
    have : ((∑ i : Fin M, m i : ℕ) : ℝ) ≤ ((n - M : ℕ) : ℝ) := by
      rwa [Nat.cast_sub hMn.le]
    exact_mod_cast this
  have hy_val : ∀ i : Fin M, ∀ r (hr : r < m i),
      ∃ hidx : M + prefixAlloc M m i.1 + r < n,
        y ⟨M + prefixAlloc M m i.1 + r, hidx⟩ = f i (equispacedPoint (m i) r hr) := by
    intro i r hr
    have hleM : prefixAlloc M m (i.1 + 1) ≤ ∑ u : Fin M, m u := by
      rw [← prefixAlloc_full]
      exact prefixAlloc_mono m (Nat.succ_le_of_lt i.2)
    have hsucc : prefixAlloc M m (i.1 + 1) = prefixAlloc M m i.1 + m i := by
      simpa using prefixAlloc_succ m i.2
    have hidx : M + prefixAlloc M m i.1 + r < n := by omega
    refine ⟨hidx, ?_⟩
    rw [hy_apply ⟨M + prefixAlloc M m i.1 + r, hidx⟩]
    dsimp only [prodAdaptQuery]
    have hnot : ¬ M + prefixAlloc M m i.1 + r < M := by omega
    rw [dite_eq_right hnot]
    have hm_eq : (fun u : Fin M ↦ allocCount M n (y ⟨u.1, by omega⟩)) = m := by
      ext u; simp [hy_norm u, m]
    have hoff_eq : M + prefixAlloc M m i.1 + r - M = prefixAlloc M m i.1 + r := by omega
    rw [hm_eq, hoff_eq]
    dsimp only [prodAdaptQueryAux]
    let S : Finset (Fin M) :=
      Finset.univ.filter fun u ↦ prefixAlloc M m i.1 + r < prefixAlloc M m (u.1 + 1)
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
    have hSne : S.Nonempty := ⟨i, hiS⟩
    have hmin : S.min' hSne = i := by
      apply le_antisymm (Finset.min'_le S i hiS)
      by_contra hlt
      have hmin_mem := S.min'_mem hSne
      have hmin_lt : (S.min' hSne).1 < i.1 := not_le.mp hlt
      have hle_pre : prefixAlloc M m ((S.min' hSne).1 + 1) ≤ prefixAlloc M m i.1 :=
        prefixAlloc_mono m (Nat.succ_le_of_lt hmin_lt)
      have hgt_pre := (Finset.mem_filter.mp hmin_mem).2
      omega
    rw [dite_eq_left hSne]
    have hbody : ∀ u : Fin M, u = i →
        (if hr' : prefixAlloc M m i.1 + r - prefixAlloc M m u.1 < m u then
          fun g : ProdLip01 M ↦
            g u (equispacedPoint (m u) (prefixAlloc M m i.1 + r - prefixAlloc M m u.1) hr')
        else fun g : ProdLip01 M ↦ ‖g ⟨0, hM⟩‖) f = f i (equispacedPoint (m i) r hr) := by
      rintro u rfl
      rw [show prefixAlloc M m u.1 + r - prefixAlloc M m u.1 = r by omega, dite_eq_left hr]
    exact hbody (S.min' hSne) hmin
  have hnorm_le : ‖prodEmbed M f - (prodAdaptAlg M n hM hMn).eval f‖ ≤ 2 / ((n : ℝ) - M) := by
    rw [ProdLip01Max.norm_le_iff _ (by positivity)]
    intro i
    have hy_def : (prodAdaptAlg M n hM hMn).info.eval f = y := rfl
    have hm_eq' : (fun u : Fin M ↦ allocCount M n (y ⟨u.1, u.2.trans hMn⟩)) = m := by
      ext u; simp [hy_norm u, m]
    have hmi : allocCount M n (y ⟨i.1, i.2.trans hMn⟩) = m i := by simp [hy_norm i, m]
    have hrec_i : ((prodAdaptAlg M n hM hMn).eval f) i =
        pwlEquispaced (m i) fun r ↦
          if hidx : M + prefixAlloc M m i.1 + r < n then
            y ⟨M + prefixAlloc M m i.1 + r, hidx⟩
          else 0 := by
      rw [Alg.eval_apply, hy_def]
      dsimp only [prodAdaptAlg]
      simp only [ProdLip01Max.coe_mk, hm_eq', hmi]
    have hsub_eq : (prodEmbed M f - (prodAdaptAlg M n hM hMn).eval f) i =
        -((prodAdaptAlg M n hM hMn).eval f i - f i) := by
      ext x; simp [ProdLip01Max.sub_apply, prodEmbed_apply, LipIcc01.sub_apply]
    have hsup_eq : ((prodEmbed M f - (prodAdaptAlg M n hM hMn).eval f) i).supNorm =
        ((prodAdaptAlg M n hM hMn).eval f i - f i).supNorm := by
      have hcm : ((prodEmbed M f - (prodAdaptAlg M n hM hMn).eval f) i).toContinuousMap =
          -((prodAdaptAlg M n hM hMn).eval f i - f i).toContinuousMap := by
        ext x; simp [ProdLip01Max.sub_apply, prodEmbed_apply]
      rw [LipIcc01.supNorm_def, LipIcc01.supNorm_def, hcm, norm_neg]
    rw [hsup_eq, hrec_i]
    by_cases hlt : ‖f i‖ < 2 / ((n : ℝ) - M)
    · have hm0 : m i = 0 := by dsimp [m, allocCount]; simp [hlt]
      rw [hm0]
      have hpw0 : pwlEquispaced 0 (fun r ↦
          if hidx : M + prefixAlloc M m i.1 + r < n then
            y ⟨M + prefixAlloc M m i.1 + r, hidx⟩
          else 0) = 0 := by
        ext x; simp [pwlEquispaced, pwlEquispacedRaw]
      rw [hpw0, zero_sub]
      have hneg_sup : (-f i).supNorm = (f i).supNorm := by
        have hcm : (-f i).toContinuousMap = -(f i).toContinuousMap := by ext x; simp
        rw [LipIcc01.supNorm_def, LipIcc01.supNorm_def, hcm, norm_neg]
      rw [hneg_sup]
      exact (f i).supNorm_le_norm.trans hlt.le
    · have hge : 2 / ((n : ℝ) - M) ≤ ‖f i‖ := not_lt.mp hlt
      have hm_eq_ceil : m i = Nat.ceil (‖f i‖ * ((n : ℝ) - M) / 2) := by
        dsimp [m, allocCount]; simp [hlt]
      have hm_ge : ‖f i‖ * ((n : ℝ) - M) / 2 ≤ m i := by
        rw [hm_eq_ceil]; exact Nat.le_ceil _
      have hm_pos_real : 0 < (m i : ℝ) := by
        have : 1 ≤ ‖f i‖ * ((n : ℝ) - M) / 2 := by
          have := mul_le_mul_of_nonneg_right hge hMn_pos.le
          rw [div_mul_cancel₀ _ hMn_pos.ne'] at this
          linarith
        linarith
      have hm_pos : 0 < m i := by exact_mod_cast hm_pos_real
      refine (pwlEquispaced_approx (f i) hm_pos _ fun r hr ↦ ?_).trans ?_
      · obtain ⟨hidx, heq⟩ := hy_val i r hr
        rw [dite_eq_left hidx, heq]
      · rw [div_le_iff₀ hm_pos_real]
        have hmul := mul_le_mul_of_nonneg_left hm_ge (by positivity : (0 : ℝ) ≤ 2 / ((n : ℝ) - M))
        calc
          ‖f i‖ = (2 / ((n : ℝ) - M)) * (‖f i‖ * ((n : ℝ) - M) / 2) := by
            field_simp [hMn_pos.ne']
          _ ≤ (2 / ((n : ℝ) - M)) * (m i : ℝ) := hmul
  rw [← eNorm_eq_nnNorm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hnorm_le

end AdaptiveUpperBound

/-! ### 3. Non-Adaptive Lower Bound and Half-Dimension Specialization (`L918-927`) -/

section NonAdaptiveLowerBound

private lemma fin_univ_nonempty {k : ℕ} (hk : 0 < k) :
    (Finset.univ : Finset (Fin k)).Nonempty :=
  ⟨⟨0, hk⟩, Finset.mem_univ _⟩

private lemma distInfRaw_lipschitz {k : ℕ} (hk : 0 < k) (pts : Fin k → Set.Icc (0 : ℝ) 1) :
    LipschitzWith 1 (fun x : Set.Icc (0 : ℝ) 1 ↦
      Finset.univ.inf' (fin_univ_nonempty hk) fun j : Fin k ↦ |x.1 - (pts j).1|) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  have hside : ∀ a b : Set.Icc (0 : ℝ) 1,
      (Finset.univ.inf' (fin_univ_nonempty hk) fun j : Fin k ↦ |a.1 - (pts j).1|) -
        (Finset.univ.inf' (fin_univ_nonempty hk) fun j : Fin k ↦ |b.1 - (pts j).1|) ≤
      |a.1 - b.1| := by
    intro a b
    obtain ⟨j₀, _, hj₀⟩ :=
      Finset.exists_mem_eq_inf' (fin_univ_nonempty hk) (fun j : Fin k ↦ |b.1 - (pts j).1|)
    have ha_le : (Finset.univ.inf' (fin_univ_nonempty hk) fun j : Fin k ↦ |a.1 - (pts j).1|) ≤
        |a.1 - (pts j₀).1| :=
      Finset.inf'_le _ (Finset.mem_univ j₀)
    have htri : |a.1 - (pts j₀).1| - |b.1 - (pts j₀).1| ≤ |a.1 - b.1| := by
      simpa [sub_sub_sub_cancel_right] using abs_sub_abs_le_abs_sub (a.1 - (pts j₀).1)
        (b.1 - (pts j₀).1)
    linarith
  exact abs_sub_le_iff.mpr ⟨hside x y, by rw [abs_sub_comm]; exact hside y x⟩

private def distInfLip {k : ℕ} (hk : 0 < k) (pts : Fin k → Set.Icc (0 : ℝ) 1) : LipIcc01 where
  toFun x := Finset.univ.inf' (fin_univ_nonempty hk) fun j : Fin k ↦ |x.1 - (pts j).1|
  lipschitz' := ⟨1, distInfRaw_lipschitz hk pts⟩

private lemma distInfLip_mem_unitBall {k : ℕ} (hk : 0 < k) (pts : Fin k → Set.Icc (0 : ℝ) 1) :
    distInfLip hk pts ∈ unitBallLip := by
  rw [mem_unitBallLip_iff, LipIcc01.norm_le_iff]
  refine ⟨(LipIcc01.supNorm_le_iff _ zero_le_one).mpr fun x ↦ ?_,
    LipIcc01.lipConst_le_of _ zero_le_one fun x y ↦ ?_⟩
  · dsimp only [distInfLip, LipIcc01.coe_mk]
    have h0 : 0 ≤ Finset.univ.inf' (fin_univ_nonempty hk) fun j : Fin k ↦ |x.1 - (pts j).1| :=
      (Finset.le_inf'_iff _ _).mpr fun j _ ↦ abs_nonneg _
    have h1 : (Finset.univ.inf' (fin_univ_nonempty hk) fun j : Fin k ↦
        |x.1 - (pts j).1|) ≤ 1 := by
      refine (Finset.inf'_le (fun j : Fin k ↦ |x.1 - (pts j).1|)
        (Finset.mem_univ ⟨0, hk⟩)).trans ?_
      exact abs_le.mpr ⟨by linarith [x.2.1, (pts ⟨0, hk⟩).2.2],
        by linarith [x.2.2, (pts ⟨0, hk⟩).2.1]⟩
    exact abs_le.mpr ⟨by linarith, h1⟩
  · simpa [Real.dist_eq, Subtype.dist_eq, distInfLip] using
      lipschitzWith_iff_dist_le_mul.mp (distInfRaw_lipschitz hk pts) x y

private lemma distInfLip_apply_pt {k : ℕ} (hk : 0 < k) (pts : Fin k → Set.Icc (0 : ℝ) 1)
    (j : Fin k) : distInfLip hk pts (pts j) = 0 := by
  dsimp only [distInfLip, LipIcc01.coe_mk]
  refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).mpr fun u _ ↦ abs_nonneg _)
  calc
    (Finset.univ.inf' (fin_univ_nonempty hk) fun u : Fin k ↦ |(pts j).1 - (pts u).1|)
        ≤ |(pts j).1 - (pts j).1| := Finset.inf'_le _ (Finset.mem_univ j)
    _ = 0 := by simp

private lemma distInfLip_supNorm_ge {k : ℕ} (hk : 0 < k) (pts : Fin k → Set.Icc (0 : ℝ) 1)
    {r : ℝ} (_hr0 : 0 ≤ r) (hkr : 2 * (k : ℝ) * r ≤ 1) :
    r ≤ (distInfLip hk pts).supNorm := by
  by_contra hlt
  have hs_lt : (distInfLip hk pts).supNorm < r := not_le.mp hlt
  set s := (distInfLip hk pts).supNorm
  have hs0 : 0 ≤ s := (distInfLip hk pts).supNorm_nonneg
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ j : Fin k, Set.Icc ((pts j).1 - s) ((pts j).1 + s) := by
    intro x hx
    have hx_le : distInfLip hk pts ⟨x, hx⟩ ≤ s :=
      (le_abs_self _).trans ((distInfLip hk pts).abs_apply_le_supNorm ⟨x, hx⟩)
    obtain ⟨j, _, hj⟩ :=
      Finset.exists_mem_eq_inf' (fin_univ_nonempty hk) (fun j : Fin k ↦ |x - (pts j).1|)
    have hxj : |x - (pts j).1| ≤ s := by
      dsimp only [distInfLip, LipIcc01.coe_mk] at hx_le
      linarith
    have hmem : x ∈ Set.Icc ((pts j).1 - s) ((pts j).1 + s) := by
      obtain ⟨h1, h2⟩ := abs_le.mp hxj
      exact ⟨by linarith, by linarith⟩
    exact Set.mem_iUnion.mpr ⟨j, hmem⟩
  have hmeas_le : (volume (Set.Icc (0 : ℝ) 1)) ≤
      ∑ j : Fin k, volume (Set.Icc ((pts j).1 - s) ((pts j).1 + s)) :=
    (measure_mono hcov).trans (measure_iUnion_fintype_le volume _)
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at hmeas_le
  have hsum_meas : (∑ j : Fin k, volume (Set.Icc ((pts j).1 - s) ((pts j).1 + s))) =
      ENNReal.ofReal (2 * (k : ℝ) * s) := by
    have hterm : ∀ j : Fin k,
        volume (Set.Icc ((pts j).1 - s) ((pts j).1 + s)) = ENNReal.ofReal (2 * s) := fun j ↦ by
      rw [Real.volume_Icc, show (pts j).1 + s - ((pts j).1 - s) = 2 * s by ring]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    ring_nf
  rw [hsum_meas] at hmeas_le
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have h2ks_lt : 2 * (k : ℝ) * s < 1 := by
    have : 2 * (k : ℝ) * s < 2 * (k : ℝ) * r := mul_lt_mul_of_pos_left hs_lt (by positivity)
    linarith
  have h1_le : (1 : ℝ) ≤ 2 * (k : ℝ) * s := by
    rw [← ENNReal.ofReal_one] at hmeas_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmeas_le
  linarith

private def constOneLip : LipIcc01 :=
  ⟨fun _ ↦ 1, ⟨0, LipschitzWith.const' 1⟩⟩

private lemma constOneLip_mem_unitBall : constOneLip ∈ unitBallLip := by
  rw [mem_unitBallLip_iff, LipIcc01.norm_le_iff]
  refine ⟨(LipIcc01.supNorm_le_iff _ zero_le_one).mpr fun x ↦ by simp [constOneLip],
    LipIcc01.lipConst_le_of _ zero_le_one fun x y ↦ by simp [constOneLip]⟩

private lemma constOneLip_supNorm : constOneLip.supNorm = 1 := by
  have h1 : |constOneLip ⟨0, le_rfl, zero_le_one⟩| ≤ constOneLip.supNorm :=
    constOneLip.abs_apply_le_supNorm _
  have h2 : constOneLip.supNorm ≤ 1 :=
    (LipIcc01.supNorm_le_iff _ zero_le_one).mpr fun _ ↦ by simp [constOneLip]
  have hval : constOneLip ⟨0, le_rfl, zero_le_one⟩ = 1 := rfl
  rw [hval, abs_one] at h1
  linarith

/-- Non-adaptive lower bound for Example 3 (`L918-924`): for `0 < M`, `0 < n`, and `M ≤ 2 * n`,
every non-adaptive `n`-measurement algorithm has worst-case error at least `M / (2 * n)`. -/
theorem example3_nonAdaptive_lower_bound {M n : ℕ} (hM : 0 < M) (hn : 0 < n) (hMn : M ≤ 2 * n)
    (A : Alg n ℝ (ProdLip01 M) (ProdLip01Max M) (prodInfoLip M)) (hA : A.info.IsNonAdaptive) :
    ENNReal.ofReal ((M : ℝ) / (2 * (n : ℝ))) ≤
      worstCaseErr A.eval (prodEmbed M) (unitBallProdLip M) := by
  classical
  let isPt : Fin n → Bool := fun m ↦
    if ∃ (i : Fin M) (x : Set.Icc (0 : ℝ) 1),
        A.info.selector m (fun _ ↦ 0) = fun f ↦ f i x then true else false
  let compOf : Fin n → Fin M := fun m ↦
    if h : ∃ (i : Fin M) (x : Set.Icc (0 : ℝ) 1),
        A.info.selector m (fun _ ↦ 0) = fun f ↦ f i x
    then Classical.choose h else ⟨0, hM⟩
  let ptOf : Fin n → Set.Icc (0 : ℝ) 1 := fun m ↦
    if h : ∃ (i : Fin M) (x : Set.Icc (0 : ℝ) 1),
        A.info.selector m (fun _ ↦ 0) = fun f ↦ f i x
    then Classical.choose (Classical.choose_spec h) else ⟨0, le_rfl, zero_le_one⟩
  have hsel_pt : ∀ m : Fin n, isPt m = true →
      A.info.selector m (fun _ ↦ 0) = fun f ↦ f (compOf m) (ptOf m) := by
    intro m hm
    dsimp only [isPt, compOf, ptOf] at hm ⊢
    by_cases h : ∃ (i : Fin M) (x : Set.Icc (0 : ℝ) 1),
        A.info.selector m (fun _ ↦ 0) = fun f ↦ f i x
    · simp only [dite_eq_left h]
      exact Classical.choose_spec (Classical.choose_spec h)
    · exfalso
      rw [ite_eq_right_iff.mpr fun hnot ↦ (h hnot).elim] at hm
      cases hm
  have hsel_norm : ∀ m : Fin n, isPt m = false →
      ∃ i : Fin M, A.info.selector m (fun _ ↦ 0) = fun f ↦ ‖f i‖ := by
    intro m hm
    dsimp only [isPt] at hm
    by_cases h : ∃ (i : Fin M) (x : Set.Icc (0 : ℝ) 1),
        A.info.selector m (fun _ ↦ 0) = fun f ↦ f i x
    · exfalso
      rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim] at hm
      cases hm
    · exact (mem_prodInfoLip_iff.mp (A.info.mem_pool m (fun _ ↦ 0))).resolve_left h
  let bucket : Fin M → Finset (Fin n) := fun i ↦
    Finset.univ.filter fun m ↦ isPt m = true ∧ compOf m = i
  have hsum_bucket : ∑ i : Fin M, (bucket i).card ≤ n := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M)) bucket := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      have hc₁ := (Finset.mem_filter.mp hm₁).2.2
      have hc₂ := (Finset.mem_filter.mp hm₂).2.2
      exact hne (hc₁.symm.trans hc₂)
    calc
      ∑ i : Fin M, (bucket i).card = (Finset.univ.biUnion bucket).card :=
        (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := Finset.card_fin n
  have hex_bucket : ∃ i : Fin M, (bucket i).card ≤ n / M := by
    by_contra hcon
    push Not at hcon
    have hmul_le : M * (n / M + 1) ≤ ∑ i : Fin M, (bucket i).card := by
      calc
        M * (n / M + 1) = ∑ _i : Fin M, (n / M + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ i : Fin M, (bucket i).card := Finset.sum_le_sum fun i _ ↦ hcon i
    have hlt_n : n < M * (n / M + 1) := by
      have hdm := Nat.div_add_mod n M
      have hmod := Nat.mod_lt n hM
      rw [mul_add, mul_one]
      omega
    omega
  obtain ⟨i₀, hi₀⟩ := hex_bucket
  let k := (bucket i₀).card
  let e := (bucket i₀).equivFin
  let pts : Fin k → Set.Icc (0 : ℝ) 1 := fun j ↦ ptOf (e.symm j).1
  have hkm_nat : k * M ≤ n := (Nat.mul_le_mul_right M hi₀).trans (Nat.div_mul_le_self n M)
  have hkm_real : (k : ℝ) * (M : ℝ) ≤ n := by exact_mod_cast hkm_nat
  have hfStar : ∃ fStar : LipIcc01, fStar ∈ unitBallLip ∧
      (∀ j : Fin k, fStar (pts j) = 0) ∧ (M : ℝ) / (2 * (n : ℝ)) ≤ fStar.supNorm := by
    by_cases hk0 : k = 0
    · refine ⟨constOneLip, constOneLip_mem_unitBall, fun j ↦ (Nat.not_lt_zero j.1 (hk0 ▸ j.2)).elim,
        ?_⟩
      rw [constOneLip_supNorm]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_one (by positivity)]
      exact_mod_cast hMn
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      refine ⟨distInfLip hkpos pts, distInfLip_mem_unitBall hkpos pts,
        fun j ↦ distInfLip_apply_pt hkpos pts j, ?_⟩
      refine distInfLip_supNorm_ge hkpos pts (by positivity) ?_
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      calc
        2 * (k : ℝ) * ((M : ℝ) / (2 * (n : ℝ))) = ((k : ℝ) * (M : ℝ)) / (n : ℝ) := by
          field_simp [hn_pos.ne']
        _ ≤ (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hkm_real hn_pos.le
        _ = 1 := div_self hn_pos.ne'
  obtain ⟨fStar, hfStar_ball, hfStar_zero, hfStar_sup⟩ := hfStar
  let f : ProdLip01 M := ⟨fun i ↦ if i = i₀ then fStar else 0⟩
  have hf_ball : f ∈ unitBallProdLip M := by
    rw [mem_unitBallProdLip_iff, ProdLip01.norm_def]
    have hterm : ∀ i : Fin M, ‖f i‖ = if i = i₀ then ‖fStar‖ else 0 := fun i ↦ by
      by_cases hi : i = i₀ <;> simp [f, hi]
    simp_rw [hterm, Finset.sum_ite_eq']
    simp [mem_unitBallLip_iff.mp hfStar_ball]
  have hnegf_ball : -f ∈ unitBallProdLip M := by
    rw [mem_unitBallProdLip_iff, norm_neg]
    exact mem_unitBallProdLip_iff.mp hf_ball
  have hinfo_eq : A.info.eval f = A.info.eval (-f) := by
    ext m
    rw [A.info.eval_apply, A.info.eval_apply, hA m _ (fun _ ↦ 0)]
    conv_rhs => rw [hA m _ (fun _ ↦ 0)]
    cases hpt : isPt m
    · obtain ⟨i, hi⟩ := hsel_norm m hpt
      rw [hi]
      simp
    · rw [hsel_pt m hpt]
      by_cases hic : compOf m = i₀
      · have hm_mem : m ∈ bucket i₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hpt, hic⟩
        have hzero : f (compOf m) (ptOf m) = 0 := by
          have hpt_eq : ptOf m = pts (e ⟨m, hm_mem⟩) := by
            dsimp only [pts]; rw [Equiv.symm_apply_apply]
          dsimp only [f, ProdLip01.coe_mk]
          rw [ite_eq_left_iff.mpr fun hne ↦ (hne hic).elim, hpt_eq]
          exact hfStar_zero (e ⟨m, hm_mem⟩)
        simp [hzero]
      · have hzero : f (compOf m) (ptOf m) = 0 := by
          dsimp only [f, ProdLip01.coe_mk]
          rw [ite_eq_right_iff.mpr fun heq ↦ (hic heq).elim]; rfl
        simp [hzero]
  have hAf : A.eval f = A.eval (-f) := by simp only [Alg.eval_apply, hinfo_eq]
  have hdiff_ge : 2 * ((M : ℝ) / (2 * (n : ℝ))) ≤ ‖prodEmbed M f - prodEmbed M (-f)‖ := by
    have h2 : prodEmbed M f - prodEmbed M (-f) = (2 : ℝ) • prodEmbed M f := by
      rw [map_neg, sub_neg_eq_add, ← two_smul ℝ]
    rw [h2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc
      (M : ℝ) / (2 * (n : ℝ)) ≤ fStar.supNorm := hfStar_sup
      _ = (prodEmbed M f i₀).supNorm := by simp [f]
      _ ≤ ‖prodEmbed M f‖ := ProdLip01Max.supNorm_le_norm _ i₀
  have htri : 2 * ((M : ℝ) / (2 * (n : ℝ))) ≤
      ‖prodEmbed M f - A.eval f‖ + ‖prodEmbed M (-f) - A.eval (-f)‖ := by
    calc
      2 * ((M : ℝ) / (2 * (n : ℝ))) ≤ ‖prodEmbed M f - prodEmbed M (-f)‖ := hdiff_ge
      _ = ‖(prodEmbed M f - A.eval f) - (prodEmbed M (-f) - A.eval (-f))‖ := by
            rw [hAf, sub_sub_sub_cancel_right]
      _ ≤ ‖prodEmbed M f - A.eval f‖ + ‖prodEmbed M (-f) - A.eval (-f)‖ := norm_sub_le _ _
  have hsum : ENNReal.ofReal (2 * ((M : ℝ) / (2 * (n : ℝ)))) ≤
      2 * worstCaseErr A.eval (prodEmbed M) (unitBallProdLip M) := by
    rw [worstCaseErr_def]
    calc
      ENNReal.ofReal (2 * ((M : ℝ) / (2 * (n : ℝ))))
          ≤ ENNReal.ofReal (‖prodEmbed M f - A.eval f‖ + ‖prodEmbed M (-f) - A.eval (-f)‖) :=
            ENNReal.ofReal_le_ofReal htri
      _ = (‖prodEmbed M f - A.eval f‖₊ : ℝ≥0∞) +
            (‖prodEmbed M (-f) - A.eval (-f)‖₊ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm,
            eNorm_eq_nnNorm, eNorm_eq_nnNorm]
      _ ≤ (⨆ h ∈ unitBallProdLip M, (‖prodEmbed M h - A.eval h‖₊ : ℝ≥0∞)) +
            (⨆ h ∈ unitBallProdLip M, (‖prodEmbed M h - A.eval h‖₊ : ℝ≥0∞)) :=
          add_le_add (le_iSup₂_of_le f hf_ball le_rfl) (le_iSup₂_of_le (-f) hnegf_ball le_rfl)
      _ = 2 * ⨆ h ∈ unitBallProdLip M, (‖prodEmbed M h - A.eval h‖₊ : ℝ≥0∞) := (two_mul _).symm
  calc
    ENNReal.ofReal ((M : ℝ) / (2 * (n : ℝ)))
        = (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (2 * ((M : ℝ) / (2 * (n : ℝ)))) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← mul_assoc, one_div,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ (1 / 2 : ℝ≥0∞) * (2 * worstCaseErr A.eval (prodEmbed M) (unitBallProdLip M)) :=
          mul_le_mul_of_nonneg_left hsum zero_le
    _ = worstCaseErr A.eval (prodEmbed M) (unitBallProdLip M) := by
          rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

private lemma norm_prodEmbed_le_one {M : ℕ} {f : ProdLip01 M} (hf : f ∈ unitBallProdLip M) :
    ‖prodEmbed M f‖ ≤ 1 := by
  rw [ProdLip01Max.norm_le_iff _ zero_le_one]
  intro i
  rw [prodEmbed_apply]
  calc
    (f i).supNorm ≤ ‖f i‖ := (f i).supNorm_le_norm
    _ ≤ ∑ j : Fin M, ‖f j‖ :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (f j)) (Finset.mem_univ i)
    _ = ‖f‖ := (ProdLip01.norm_def f).symm
    _ ≤ 1 := mem_unitBallProdLip_iff.mp hf

private def zeroProdInfo {M : ℕ} (hM : 0 < M) (n : ℕ) :
    InfoMapping n ℝ (ProdLip01 M) (prodInfoLip M) :=
  InfoMapping.nonAdaptive (fun _ f ↦ ‖f ⟨0, hM⟩‖)
    fun _ ↦ mem_prodInfoLip_iff.mpr (Or.inr ⟨⟨0, hM⟩, rfl⟩)

private def zeroProdAlg {M : ℕ} (hM : 0 < M) (n : ℕ) :
    Alg n ℝ (ProdLip01 M) (ProdLip01Max M) (prodInfoLip M) where
  info := zeroProdInfo hM n
  recovery _ := 0

private lemma zeroProdAlg_isNonAdaptiveHom {M : ℕ} (hM : 0 < M) (n : ℕ) :
    (zeroProdAlg hM n).IsNonAdaptiveHom := by
  refine ⟨InfoMapping.isNonAdaptive_nonAdaptive _ _, fun c _ ↦ ?_⟩
  change (0 : ProdLip01Max M) = c • (0 : ProdLip01Max M)
  exact (smul_zero c).symm

private lemma zeroProdAlg_worstCaseErr_le {M : ℕ} (hM : 0 < M) (n : ℕ) :
    worstCaseErr (zeroProdAlg hM n).eval (prodEmbed M) (unitBallProdLip M) ≤ 1 := by
  rw [worstCaseErr_def]
  refine iSup₂_le fun f hf ↦ ?_
  have hsub : ‖prodEmbed M f - (zeroProdAlg hM n).eval f‖ ≤ 1 := by
    change ‖prodEmbed M f - 0‖ ≤ 1
    rw [sub_zero]
    exact norm_prodEmbed_le_one hf
  have hnn : ‖prodEmbed M f - (zeroProdAlg hM n).eval f‖₊ ≤ 1 := by
    exact_mod_cast hsub
  exact_mod_cast hnn

/-- Literal counterexample to Example 3 (`L918-924`) without `M ≤ 2 * n`: for `M = 3` and `n = 1`,
all standing hypotheses hold (`isPosHomProblem_prodLip 3`, `1 ≤ 3`, `1 ≤ 1`), yet the zero
algorithm `A : Alg 1 ℝ (ProdLip01 3) (ProdLip01Max 3) (prodInfoLip 3)` is non-adaptive and
homogeneous with `worstCaseErr A.eval (prodEmbed 3) (unitBallProdLip 3) ≤ 1`, and hence both
`minHomNonAdapErr` and `minErr` are strictly less than `ENNReal.ofReal ((3 : ℝ) / (2 * (1 : ℕ)))`.
-/
theorem example3_nonAdaptive_literal_counterexample :
    IsPosHomProblem ℝ (prodEmbed 3) (unitBallProdLip 3) (prodInfoLip 3) ∧
      1 ≤ 3 ∧
      1 ≤ 1 ∧
      (∃ A : Alg 1 ℝ (ProdLip01 3) (ProdLip01Max 3) (prodInfoLip 3),
        A.IsNonAdaptiveHom ∧
          worstCaseErr A.eval (prodEmbed 3) (unitBallProdLip 3) ≤ 1) ∧
      minHomNonAdapErr 1 (prodEmbed 3) (unitBallProdLip 3) (prodInfoLip 3) <
        ENNReal.ofReal ((3 : ℝ) / (2 * (1 : ℕ))) ∧
      minErr 1 (prodEmbed 3) (unitBallProdLip 3) (prodInfoLip 3) <
        ENNReal.ofReal ((3 : ℝ) / (2 * (1 : ℕ))) := by
  let A : Alg 1 ℝ (ProdLip01 3) (ProdLip01Max 3) (prodInfoLip 3) :=
    zeroProdAlg (by decide : 0 < 3) 1
  have hA_hom : A.IsNonAdaptiveHom := zeroProdAlg_isNonAdaptiveHom (by decide : 0 < 3) 1
  have hA_err : worstCaseErr A.eval (prodEmbed 3) (unitBallProdLip 3) ≤ 1 :=
    zeroProdAlg_worstCaseErr_le (by decide : 0 < 3) 1
  have h1_lt : (1 : ℝ≥0∞) < ENNReal.ofReal ((3 : ℝ) / (2 * (1 : ℕ))) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  refine ⟨isPosHomProblem_prodLip 3, by decide, le_rfl, ⟨A, hA_hom, hA_err⟩, ?_, ?_⟩
  · rw [minHomNonAdapErr_def]
    exact (iInf₂_le A hA_hom).trans_lt (hA_err.trans_lt h1_lt)
  · rw [minErr_def]
    exact (iInf_le _ A).trans_lt (hA_err.trans_lt h1_lt)

/-- Specialization `M = n / 2` (`L925-926`): for even `n ≥ 4`, an adaptive algorithm achieves error
at most `4 / n` whereas every non-adaptive algorithm has error at least `1 / 4`. -/
theorem example3_half_specialization {n : ℕ} (hn : 4 ≤ n) (heven : 2 ∣ n) :
    let M := n / 2
    (∃ A : Alg n ℝ (ProdLip01 M) (ProdLip01Max M) (prodInfoLip M),
        worstCaseErr A.eval (prodEmbed M) (unitBallProdLip M) ≤
          ENNReal.ofReal (4 / (n : ℝ))) ∧
      (∀ A : Alg n ℝ (ProdLip01 M) (ProdLip01Max M) (prodInfoLip M),
        A.info.IsNonAdaptive →
          ENNReal.ofReal (1 / 4) ≤ worstCaseErr A.eval (prodEmbed M) (unitBallProdLip M)) := by
  intro M
  have hM_pos : 0 < M := by dsimp [M]; omega
  have hMn : M < n := by dsimp [M]; omega
  have hMn2 : M ≤ 2 * n := by dsimp [M]; omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hM_real : (M : ℝ) = (n : ℝ) / 2 := by
    obtain ⟨k, rfl⟩ := heven
    dsimp [M]
    rw [show 2 * k / 2 = k by omega]
    push_cast
    ring
  refine ⟨?_, fun A hA ↦ ?_⟩
  · obtain ⟨A, hA⟩ := example3_adaptive_upper_bound hM_pos hMn
    refine ⟨A, hA.trans_eq ?_⟩
    rw [hM_real]
    congr 1
    field_simp [hn_pos.ne']
    ring
  · have hlb := example3_nonAdaptive_lower_bound hM_pos (by omega : 0 < n) hMn2 A hA
    rw [hM_real] at hlb
    rwa [show ((n : ℝ) / 2) / (2 * (n : ℝ)) = 1 / 4 by field_simp [hn_pos.ne']; ring] at hlb

end NonAdaptiveLowerBound

end Papers.arxiv_2311_15767
