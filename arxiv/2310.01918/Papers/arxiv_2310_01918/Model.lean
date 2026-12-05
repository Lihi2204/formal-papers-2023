module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiming Jiang, Johann A. Gagnon-Bartsch,
   Terence P. Speed, "Building A Theoretical Foundation for Combining Negative Controls and
   Replicates", arXiv:2310.01918 (v2), https://arxiv.org/abs/2310.01918. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_01918.Asymptotics
public import Papers.arxiv_2310_01918.MatrixHelpers
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# RUV-III Linear Mixed Model, Projections, Eigendecomposition, and Estimators

This module defines the RUV-III model objects from Sections 1.2 and 2 of `aism.tex`:
- Centering projections `centeringProj` ($P_1$) and `centeringPerp` ($P_{1^\perp}$), mapping
  matrices `IsMappingMatrix`, replicate projections `repProj` ($P_M$) and `repPerp`
  ($P_{M^\perp}$), and the within-sample sum-of-squares identity
  `transpose_mul_repPerp_mul_eq_sum`.
- Column-block submatrices (`firstCols`, `extraCols`, `negControlSubmatrix`,
  `nonControlSubmatrix`), ordered eigendecomposition predicate `IsRuvEigendecomp` (Eq. (4)/(14))
  with existence theorem `exists_isRuvEigendecomp`, and `repPerp_orthogonality`.
- RUV-III estimators `ruvAlphaHat` ($\hat{\alpha}_{(k)}$) and `ruvWHat` ($\hat{W}_{(k)}$, Eq. (5)),
  Definition 1 (`ApproxUnwantedVariation`), regularity eigenvalues `lambdaMinWithin` ($\lambda_m$)
  and `lambdaMaxTotal` ($\lambda_M$), and a nontrivial non-vacuity witness.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2310_01918

/-! ### 1. Mapping Matrices, Replicate Projections, and Centering Projections -/

section Projections

/-- The all-ones column matrix `1_m : Matrix (Fin m) (Fin 1) ℝ`. -/
def onesCol (m : ℕ) : Matrix (Fin m) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (1 : ℝ)

/-- The all-ones vector `1_m : Fin m → ℝ`. -/
def onesVec (m : ℕ) : Fin m → ℝ := fun _ ↦ (1 : ℝ)

/-- The centering projection matrix `P₁ = m⁻¹ 1_m 1_mᵀ` (Section 1.2). -/
noncomputable def centeringProj (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (m : ℝ)⁻¹ • (onesCol m * (onesCol m)ᵀ)

/-- The complementary centering projection `P_{1⊥} = I_m - P₁` (Section 1.2). -/
noncomputable def centeringPerp (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - centeringProj m

theorem centeringProj_apply (m : ℕ) (i j : Fin m) :
    centeringProj m i j = (m : ℝ)⁻¹ := by
  simp [centeringProj, onesCol, Matrix.mul_apply]

theorem centeringProj_transpose (m : ℕ) : (centeringProj m)ᵀ = centeringProj m := by
  ext i j; simp [centeringProj_apply]

theorem centeringProj_idempotent {m : ℕ} (hm : 0 < m) :
    centeringProj m * centeringProj m = centeringProj m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  ext i j
  simp only [Matrix.mul_apply, centeringProj_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm0]

theorem centeringPerp_transpose (m : ℕ) : (centeringPerp m)ᵀ = centeringPerp m := by
  simp [centeringPerp, centeringProj_transpose]

theorem centeringPerp_idempotent {m : ℕ} (hm : 0 < m) :
    centeringPerp m * centeringPerp m = centeringPerp m := by
  simp only [centeringPerp, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    centeringProj_idempotent hm]
  abel

theorem l2_opNorm_centeringPerp_le_one {m : ℕ} (hm : 0 < m) :
    ‖centeringPerp m‖ ≤ 1 :=
  (isSymm_idempotent_posSemidef_and_norm_le_one (centeringProj_transpose m)
    (centeringProj_idempotent hm)).2.2.2

theorem centeringPerp_mul_onesCol {m : ℕ} (hm : 0 < m) :
    centeringPerp m * onesCol m = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  ext i j
  rw [centeringPerp, Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.sub_apply, Matrix.mul_apply, centeringProj_apply, onesCol, Matrix.of_apply,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.zero_apply]
  field_simp [hm0]
  ring

/-- If `1_mᵀ W = 0` (`(onesCol m)ᵀ * W = 0`), then `P_{1⊥} W = W`. -/
theorem centeringPerp_mul_of_onesCol_transpose_mul_eq_zero {m k : ℕ}
    {W : Matrix (Fin m) (Fin k) ℝ} (hW : (onesCol m)ᵀ * W = 0) :
    centeringPerp m * W = W := by
  rw [centeringPerp, Matrix.sub_mul, Matrix.one_mul, centeringProj, Matrix.smul_mul,
    Matrix.mul_assoc, hW, Matrix.mul_zero, smul_zero, sub_zero]

/-- An `m × s` *mapping matrix* `M` (Section 1.2) maps each of `m` assays to a unique sample in
`Fin s`, with every sample assayed at least once (so `Mᵀ M` is positive diagonal and invertible).
Equivalently, `M` is the indicator matrix of a surjection `assign : Fin m → Fin s`. -/
def IsMappingMatrix {m s : ℕ} (M : Matrix (Fin m) (Fin s) ℝ) : Prop :=
  ∃ assign : Fin m → Fin s,
    Function.Surjective assign ∧
    ∀ i h, M i h = if assign i = h then 1 else 0

theorem isMappingMatrix_def {m s : ℕ} (M : Matrix (Fin m) (Fin s) ℝ) :
    IsMappingMatrix M ↔
      ∃ assign : Fin m → Fin s,
        Function.Surjective assign ∧
        ∀ i h, M i h = if assign i = h then 1 else 0 := Iff.rfl

/-- Number of replicate assays on sample `h` for an assignment map `assign : Fin m → Fin s`. -/
def sampleCount {m s : ℕ} (assign : Fin m → Fin s) (h : Fin s) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ assign i = h).card

theorem sampleCount_pos_of_surjective {m s : ℕ} {assign : Fin m → Fin s}
    (hsurj : Function.Surjective assign) (h : Fin s) : 0 < sampleCount assign h := by
  obtain ⟨i, rfl⟩ := hsurj h
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- For a mapping matrix `M`, `Mᵀ M` is diagonal with positive diagonal entries `sampleCount`. -/
theorem IsMappingMatrix.transpose_mul_eq_diagonal {m s : ℕ} {M : Matrix (Fin m) (Fin s) ℝ}
    {assign : Fin m → Fin s} (hM : ∀ i h, M i h = if assign i = h then 1 else 0) :
    Mᵀ * M = Matrix.diagonal (fun h : Fin s ↦ (sampleCount assign h : ℝ)) := by
  ext h₁ h₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hM, Matrix.diagonal_apply]
  by_cases h12 : h₁ = h₂
  · subst h12
    simp only [↓reduceIte, sampleCount]
    have hsum : ∀ i : Fin m,
        (if assign i = h₁ then (1 : ℝ) else 0) * (if assign i = h₁ then (1 : ℝ) else 0) =
          if assign i = h₁ then (1 : ℝ) else 0 := fun i ↦ by split_ifs <;> simp
    simp_rw [hsum]
    rw [Finset.sum_boole]
  · simp only [h12, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : assign i = h₁
    · simp [hi, h12]
    · simp [hi]

theorem IsMappingMatrix.transpose_mul_posDef {m s : ℕ} {M : Matrix (Fin m) (Fin s) ℝ}
    (hM : IsMappingMatrix M) : (Mᵀ * M).PosDef := by
  rcases hM with ⟨assign, hsurj, hM⟩
  rw [IsMappingMatrix.transpose_mul_eq_diagonal hM, Matrix.posDef_diagonal_iff]
  intro h
  exact Nat.cast_pos.mpr (sampleCount_pos_of_surjective hsurj h)

theorem IsMappingMatrix.mul_onesCol {m s : ℕ} {M : Matrix (Fin m) (Fin s) ℝ}
    (hM : IsMappingMatrix M) : M * onesCol s = onesCol m := by
  rcases hM with ⟨assign, _, hM⟩
  ext i j
  simp only [Matrix.mul_apply, hM, onesCol, Matrix.of_apply, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- The replicate projection `P_M = M (Mᵀ M)⁻¹ Mᵀ` (Section 1.2). -/
noncomputable def repProj {m s : ℕ} (M : Matrix (Fin m) (Fin s) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  M * (Mᵀ * M)⁻¹ * Mᵀ

/-- The complementary replicate projection `P_{M⊥} = I_m - P_M` (Section 1.2). -/
noncomputable def repPerp {m s : ℕ} (M : Matrix (Fin m) (Fin s) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - repProj M

theorem repProj_transpose {m s : ℕ} (M : Matrix (Fin m) (Fin s) ℝ) :
    (repProj M)ᵀ = repProj M := by
  have hinv_symm : ((Mᵀ * M)⁻¹)ᵀ = (Mᵀ * M)⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_nonsing_inv,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  simp only [repProj, Matrix.transpose_mul, Matrix.transpose_transpose, hinv_symm, Matrix.mul_assoc]

theorem repProj_mul_M {m s : ℕ} {M : Matrix (Fin m) (Fin s) ℝ} (hM : IsMappingMatrix M) :
    repProj M * M = M := by
  have hunit : IsUnit (Mᵀ * M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM.transpose_mul_posDef.isUnit
  calc repProj M * M = M * ((Mᵀ * M)⁻¹ * (Mᵀ * M)) := by simp only [repProj, Matrix.mul_assoc]
    _ = M * (1 : Matrix (Fin s) (Fin s) ℝ) := by rw [Matrix.nonsing_inv_mul _ hunit]
    _ = M := Matrix.mul_one M

theorem repPerp_mul_M {m s : ℕ} {M : Matrix (Fin m) (Fin s) ℝ} (hM : IsMappingMatrix M) :
    repPerp M * M = 0 := by
  rw [repPerp, Matrix.sub_mul, Matrix.one_mul, repProj_mul_M hM, sub_self]

theorem repProj_idempotent {m s : ℕ} {M : Matrix (Fin m) (Fin s) ℝ} (hM : IsMappingMatrix M) :
    repProj M * repProj M = repProj M := by
  calc repProj M * repProj M = (repProj M * M) * (Mᵀ * M)⁻¹ * Mᵀ := by
        simp only [repProj, Matrix.mul_assoc]
    _ = repProj M := by rw [repProj_mul_M hM]; rfl

theorem repPerp_transpose {m s : ℕ} (M : Matrix (Fin m) (Fin s) ℝ) :
    (repPerp M)ᵀ = repPerp M := by
  simp [repPerp, repProj_transpose M]

theorem repPerp_idempotent {m s : ℕ} {M : Matrix (Fin m) (Fin s) ℝ} (hM : IsMappingMatrix M) :
    repPerp M * repPerp M = repPerp M := by
  simp only [repPerp, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    repProj_idempotent hM]
  abel

theorem repPerp_posSemidef {m s : ℕ} {M : Matrix (Fin m) (Fin s) ℝ} (hM : IsMappingMatrix M) :
    (repPerp M).PosSemidef :=
  (isSymm_idempotent_posSemidef_and_norm_le_one (repProj_transpose M)
    (repProj_idempotent hM)).2.1

theorem l2_opNorm_repPerp_le_one {m s : ℕ} {M : Matrix (Fin m) (Fin s) ℝ} (hM : IsMappingMatrix M) :
    ‖repPerp M‖ ≤ 1 :=
  (isSymm_idempotent_posSemidef_and_norm_le_one (repProj_transpose M)
    (repProj_idempotent hM)).2.2.2

theorem repPerp_mul_onesCol {m s : ℕ} {M : Matrix (Fin m) (Fin s) ℝ} (hM : IsMappingMatrix M) :
    repPerp M * onesCol m = 0 := by
  calc repPerp M * onesCol m = repPerp M * (M * onesCol s) := by rw [hM.mul_onesCol]
    _ = (repPerp M * M) * onesCol s := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [repPerp_mul_M hM, Matrix.zero_mul]

/-- Key rank bound for `P_{M⊥}`: `rank (repPerp M) ≤ m - s` for any `m × s` mapping matrix `M`. -/
theorem rank_repPerp_le {m s : ℕ} {M : Matrix (Fin m) (Fin s) ℝ} (hM : IsMappingMatrix M) :
    (repPerp M).rank ≤ m - s := by
  have hM_inj : Function.Injective M.mulVecLin := by
    intro x y hxy
    have hxy' : M *ᵥ x = M *ᵥ y := hxy
    have h1 : (Mᵀ * M) *ᵥ x = (Mᵀ * M) *ᵥ y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy']
    have hunit : IsUnit (Mᵀ * M).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hM.transpose_mul_posDef.isUnit
    have h2 : ((Mᵀ * M)⁻¹ * (Mᵀ * M)) *ᵥ x = ((Mᵀ * M)⁻¹ * (Mᵀ * M)) *ᵥ y := by
      rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_mulVec]
    simpa [Matrix.nonsing_inv_mul _ hunit] using h2
  have hrange_M_le_ker : LinearMap.range M.mulVecLin ≤ LinearMap.ker (repPerp M).mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change (repPerp M) *ᵥ (M *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, repPerp_mul_M hM, Matrix.zero_mulVec]
  have hker_ge : s ≤ Module.finrank ℝ (LinearMap.ker (repPerp M).mulVecLin) := by
    calc s = Module.finrank ℝ (Fin s → ℝ) := by simp
      _ = Module.finrank ℝ (LinearMap.range M.mulVecLin) :=
          (LinearMap.finrank_range_of_inj hM_inj).symm
      _ ≤ Module.finrank ℝ (LinearMap.ker (repPerp M).mulVecLin) :=
          Submodule.finrank_mono hrange_M_le_ker
  have hrn := LinearMap.finrank_range_add_finrank_ker (repPerp M).mulVecLin
  have hdom : Module.finrank ℝ (Fin m → ℝ) = m := by simp
  change Module.finrank ℝ (LinearMap.range (repPerp M).mulVecLin) ≤ m - s
  omega

/-- **Within-sample sum-of-squares identity** (Section 2 & Proof of Theorem 1):
for any mapping matrix `M` associated with `assign : Fin m → Fin s` and any `m × k` matrix `W`,
`(Wᵀ P_{M⊥} W)_{a b} = ∑_h ∑_{i ∈ I_h} (W_{i a} - \bar{W}_{h a})(W_{i b} - \bar{W}_{h b})`,
where `\bar{W}_{h a} = m_h⁻¹ ∑_{i ∈ I_h} W_{i a}`. -/
theorem transpose_mul_repPerp_mul_eq_sum {m s k : ℕ} {M : Matrix (Fin m) (Fin s) ℝ}
    {assign : Fin m → Fin s} (hsurj : Function.Surjective assign)
    (hM_eq : ∀ i h, M i h = if assign i = h then 1 else 0) (W : Matrix (Fin m) (Fin k) ℝ) :
    let meanW : Fin s → Fin k → ℝ := fun h a ↦
      (sampleCount assign h : ℝ)⁻¹ *
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ assign i = h), W i a
    Wᵀ * repPerp M * W =
      ∑ h : Fin s,
        Matrix.of fun a b ↦
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ assign i = h),
            (W i a - meanW h a) * (W i b - meanW h b) := by
  intro meanW
  have hM : IsMappingMatrix M := ⟨assign, hsurj, hM_eq⟩
  have hdiag := IsMappingMatrix.transpose_mul_eq_diagonal hM_eq
  have hinv : (Mᵀ * M)⁻¹ =
      Matrix.diagonal (fun h : Fin s ↦ (sampleCount assign h : ℝ)⁻¹) := by
    have hmul : Matrix.diagonal (fun h : Fin s ↦ (sampleCount assign h : ℝ)⁻¹) * (Mᵀ * M) = 1 := by
      rw [hdiag, Matrix.diagonal_mul_diagonal]
      ext h₁ h₂
      by_cases h12 : h₁ = h₂
      · subst h12
        have hpos : (sampleCount assign h₁ : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (sampleCount_pos_of_surjective hsurj h₁).ne'
        simp [inv_mul_cancel₀ hpos]
      · simp [h12]
    exact Matrix.inv_eq_left_inv hmul
  have hPMW : ∀ i a, (repProj M * W) i a = meanW (assign i) a := by
    intro i a
    rw [repProj, Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [Matrix.mul_apply, hM_eq, hinv, Matrix.diagonal_apply, Matrix.transpose_apply]
    calc ∑ x : Fin s, (if assign i = x then (1 : ℝ) else 0) *
            ∑ y : Fin s, (if x = y then (sampleCount assign x : ℝ)⁻¹ else 0) *
              ∑ r : Fin m, (if assign r = y then (1 : ℝ) else 0) * W r a
        = ∑ y : Fin s, (if assign i = y then (sampleCount assign (assign i) : ℝ)⁻¹ else 0) *
            ∑ r : Fin m, (if assign r = y then (1 : ℝ) else 0) * W r a := by
          rw [Finset.sum_eq_single (assign i)]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = (sampleCount assign (assign i) : ℝ)⁻¹ *
            ∑ r : Fin m, (if assign r = assign i then (1 : ℝ) else 0) * W r a := by
          rw [Finset.sum_eq_single (assign i)]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = meanW (assign i) a := by
          simp only [meanW, Finset.sum_filter, ite_mul, one_mul, zero_mul]
  have hPW : ∀ i a, (repPerp M * W) i a = W i a - meanW (assign i) a := by
    intro i a
    simp only [repPerp, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, hPMW]
  have hEq : Wᵀ * repPerp M * W = (repPerp M * W)ᵀ * (repPerp M * W) := by
    calc Wᵀ * repPerp M * W = Wᵀ * (repPerp M * repPerp M) * W := by rw [repPerp_idempotent hM]
      _ = (Wᵀ * (repPerp M)ᵀ) * (repPerp M * W) := by
          rw [repPerp_transpose M]; simp only [Matrix.mul_assoc]
      _ = (repPerp M * W)ᵀ * (repPerp M * W) := by rw [Matrix.transpose_mul]
  rw [hEq]
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hPW, Matrix.sum_apply, Matrix.of_apply]
  have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin s))) (g := assign)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i ↦ (W i a - meanW (assign i) a) * (W i b - meanW (assign i) b))
  rw [← hpart]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hassign : assign i = h := (Finset.mem_filter.mp hi).2
  rw [hassign]

/-- Loewner inequality `Wᵀ P_{M⊥} W ≤ Wᵀ W`, hence `λ_min(Wᵀ P_{M⊥} W) ≤ λ_min(Wᵀ W)`. -/
theorem posSemidef_transpose_mul_sub_repPerp {m s k : ℕ} {M : Matrix (Fin m) (Fin s) ℝ}
    (hM : IsMappingMatrix M) (W : Matrix (Fin m) (Fin k) ℝ) :
    (Wᵀ * W - Wᵀ * repPerp M * W).PosSemidef := by
  have hrew : Wᵀ * W - Wᵀ * repPerp M * W = Wᵀ * repProj M * W := by
    simp only [repPerp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  rw [hrew]
  exact posSemidef_transpose_mul_mul
    (isSymm_idempotent_posSemidef_and_norm_le_one (repProj_transpose M)
      (repProj_idempotent hM)).1 W

/-- `λ_min(Wᵀ P_{M⊥} W) ≤ λ_min(Wᵀ W)`. -/
theorem minEigenvalue_repPerp_le_minEigenvalue {m s k : ℕ} (hk : 0 < k)
    {M : Matrix (Fin m) (Fin s) ℝ} (hM : IsMappingMatrix M) (W : Matrix (Fin m) (Fin k) ℝ) :
    let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    (posSemidef_transpose_mul_mul (repPerp_posSemidef hM) W).isHermitian.minEigenvalue ≤
      (posSemidef_transpose_mul W).isHermitian.minEigenvalue := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine le_minEigenvalue_of_forall_dotProduct (posSemidef_transpose_mul W).isHermitian fun x ↦ ?_
  have h1 := (posSemidef_transpose_mul_mul (repPerp_posSemidef hM) W).isHermitian
    |>.minEigenvalue_mul_dotProduct_le x
  have h2 := (posSemidef_transpose_mul_sub_repPerp hM W).dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h2
  linarith

end Projections

/-! ### 2. Column-Block Submatrices, Eigendecomposition, and RUV-III Estimators -/

section RuvDefinitions

/-- First `k` columns `U_{(k)} : Matrix (Fin m) (Fin k) ℝ` extracted from an `m × m` matrix `U`
(with `k ≤ m`). -/
def firstCols {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) {k : ℕ} (hk : k ≤ m) :
    Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j ↦ U i ⟨j.1, lt_of_lt_of_le j.2 hk⟩

/-- Columns `k₀, ..., k - 1` (`U_{(+)} : Matrix (Fin m) (Fin (k - k₀)) ℝ`) extracted from `U`. -/
def extraCols {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) {k₀ k : ℕ} (hk : k ≤ m) :
    Matrix (Fin m) (Fin (k - k₀)) ℝ :=
  Matrix.of fun i j ↦ U i ⟨k₀ + j.1, by omega⟩

/-- Leading `n_c` columns `Y_c : Matrix (Fin m) (Fin n_c) ℝ` of `Y : Matrix (Fin m) (Fin n) ℝ`. -/
def negControlSubmatrix {m n n_c : ℕ} (hnc : n_c ≤ n) (Y : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n_c) ℝ :=
  Matrix.of fun i j ↦ Y i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩

/-- Remaining `n - n_c` columns `Y_d` of `Y : Matrix (Fin m) (Fin n) ℝ`. -/
def nonControlSubmatrix {m n n_c : ℕ} (hnc : n_c ≤ n) (Y : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin (n - n_c)) ℝ :=
  Matrix.of fun i j ↦ Y i ⟨n_c + j.1, by omega⟩

theorem l2_opNorm_negControlSubmatrix_le {m n n_c : ℕ} (hnc : n_c ≤ n)
    (Y : Matrix (Fin m) (Fin n) ℝ) : ‖negControlSubmatrix hnc Y‖ ≤ ‖Y‖ := by
  have hle : ∀ x : EuclideanSpace ℝ (Fin n_c),
      ‖(negControlSubmatrix hnc Y).toEuclideanLin x‖ ≤ ‖Y‖ * ‖x‖ := by
    intro x
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦
      if h : j.1 < n_c then x.ofLp ⟨j.1, h⟩ else 0
    have hy_norm : ‖y‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hcast : ∑ j : Fin n, ‖y j‖ ^ 2 =
          ∑ j : Fin (n_c + (n - n_c)), ‖y (Fin.cast (Nat.add_sub_of_le hnc) j)‖ ^ 2 :=
        Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hnc).symm) _ _ fun j ↦ by simp
      rw [hcast, Fin.sum_univ_add]
      have h1 : ∑ j : Fin n_c,
          ‖y (Fin.cast (Nat.add_sub_of_le hnc) (Fin.castAdd (n - n_c) j))‖ ^ 2 =
          ∑ j : Fin n_c, ‖x j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by simp [y, j.2]
      have h2 : ∑ j : Fin (n - n_c),
          ‖y (Fin.cast (Nat.add_sub_of_le hnc) (Fin.natAdd n_c j))‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [y]
      rw [h1, h2, add_zero]
    have hmul : (negControlSubmatrix hnc Y).toEuclideanLin x = Y.toEuclideanLin y := by
      ext i
      change ∑ j : Fin n_c, Y i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩ * x.ofLp j =
        ∑ j : Fin n, Y i j * y.ofLp j
      have hcast : ∑ j : Fin n, Y i j * y.ofLp j =
          ∑ j : Fin (n_c + (n - n_c)),
            Y i (Fin.cast (Nat.add_sub_of_le hnc) j) *
              y.ofLp (Fin.cast (Nat.add_sub_of_le hnc) j) :=
        Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hnc).symm) _ _ fun j ↦ by simp
      rw [hcast, Fin.sum_univ_add]
      have h1 : ∑ j : Fin n_c,
          Y i (Fin.cast (Nat.add_sub_of_le hnc) (Fin.castAdd (n - n_c) j)) *
            y.ofLp (Fin.cast (Nat.add_sub_of_le hnc) (Fin.castAdd (n - n_c) j)) =
          ∑ j : Fin n_c, Y i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩ * x.ofLp j :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hfin : Fin.cast (Nat.add_sub_of_le hnc) (Fin.castAdd (n - n_c) j) =
              ⟨j.1, lt_of_lt_of_le j.2 hnc⟩ := Fin.ext rfl
          rw [hfin]; simp [y, j.2]
      have h2 : ∑ j : Fin (n - n_c),
          Y i (Fin.cast (Nat.add_sub_of_le hnc) (Fin.natAdd n_c j)) *
            y.ofLp (Fin.cast (Nat.add_sub_of_le hnc) (Fin.natAdd n_c j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [y]
      rw [h1, h2, add_zero]
    rw [hmul, ← hy_norm]
    simpa [Matrix.spectralNorm_eq_l2OpNorm] using Matrix.norm_toEuclideanLin_le_spectralNorm Y y
  simpa [Matrix.spectralNorm_eq_l2OpNorm] using
    (Matrix.spectralNorm_le_iff (norm_nonneg Y)).mpr hle

theorem l2_opNorm_nonControlSubmatrix_le {m n n_c : ℕ} (hnc : n_c ≤ n)
    (Y : Matrix (Fin m) (Fin n) ℝ) : ‖nonControlSubmatrix hnc Y‖ ≤ ‖Y‖ := by
  have hle : ∀ x : EuclideanSpace ℝ (Fin (n - n_c)),
      ‖(nonControlSubmatrix hnc Y).toEuclideanLin x‖ ≤ ‖Y‖ * ‖x‖ := by
    intro x
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦
      if h : n_c ≤ j.1 then x.ofLp ⟨j.1 - n_c, by omega⟩ else 0
    have hy_norm : ‖y‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hcast : ∑ j : Fin n, ‖y j‖ ^ 2 =
          ∑ j : Fin (n_c + (n - n_c)), ‖y (Fin.cast (Nat.add_sub_of_le hnc) j)‖ ^ 2 :=
        Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hnc).symm) _ _ fun j ↦ by simp
      rw [hcast, Fin.sum_univ_add]
      have h1 : ∑ j : Fin n_c,
          ‖y (Fin.cast (Nat.add_sub_of_le hnc) (Fin.castAdd (n - n_c) j))‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have : ¬ n_c ≤ j.1 := Nat.not_le.mpr j.2
          simp [y, this]
      have h2 : ∑ j : Fin (n - n_c),
          ‖y (Fin.cast (Nat.add_sub_of_le hnc) (Fin.natAdd n_c j))‖ ^ 2 =
          ∑ j : Fin (n - n_c), ‖x j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by simp [y]
      rw [h1, h2, zero_add]
    have hmul : (nonControlSubmatrix hnc Y).toEuclideanLin x = Y.toEuclideanLin y := by
      ext i
      change ∑ j : Fin (n - n_c), Y i ⟨n_c + j.1, by omega⟩ * x.ofLp j =
        ∑ j : Fin n, Y i j * y.ofLp j
      have hcast : ∑ j : Fin n, Y i j * y.ofLp j =
          ∑ j : Fin (n_c + (n - n_c)),
            Y i (Fin.cast (Nat.add_sub_of_le hnc) j) *
              y.ofLp (Fin.cast (Nat.add_sub_of_le hnc) j) :=
        Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hnc).symm) _ _ fun j ↦ by simp
      rw [hcast, Fin.sum_univ_add]
      have h1 : ∑ j : Fin n_c,
          Y i (Fin.cast (Nat.add_sub_of_le hnc) (Fin.castAdd (n - n_c) j)) *
            y.ofLp (Fin.cast (Nat.add_sub_of_le hnc) (Fin.castAdd (n - n_c) j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have : ¬ n_c ≤ j.1 := Nat.not_le.mpr j.2
          simp [y, this]
      have h2 : ∑ j : Fin (n - n_c),
          Y i (Fin.cast (Nat.add_sub_of_le hnc) (Fin.natAdd n_c j)) *
            y.ofLp (Fin.cast (Nat.add_sub_of_le hnc) (Fin.natAdd n_c j)) =
          ∑ j : Fin (n - n_c), Y i ⟨n_c + j.1, by omega⟩ * x.ofLp j :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hfin : Fin.cast (Nat.add_sub_of_le hnc) (Fin.natAdd n_c j) =
              ⟨n_c + j.1, by omega⟩ := Fin.ext rfl
          rw [hfin]; simp [y]
      rw [h1, h2, zero_add]
    rw [hmul, ← hy_norm]
    simpa [Matrix.spectralNorm_eq_l2OpNorm] using Matrix.norm_toEuclideanLin_le_spectralNorm Y y
  simpa [Matrix.spectralNorm_eq_l2OpNorm] using
    (Matrix.spectralNorm_le_iff (norm_nonneg Y)).mpr hle

/-- Spectral norm of a horizontally partitioned matrix `[Y_c  Y_d]` is bounded by
`‖Y_c‖ + ‖Y_d‖`. -/
theorem l2_opNorm_le_negControl_add_nonControl {m n n_c : ℕ} (hnc : n_c ≤ n)
    (Y : Matrix (Fin m) (Fin n) ℝ) :
    ‖Y‖ ≤ ‖negControlSubmatrix hnc Y‖ + ‖nonControlSubmatrix hnc Y‖ := by
  have hle : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖Y.toEuclideanLin x‖ ≤
        (‖negControlSubmatrix hnc Y‖ + ‖nonControlSubmatrix hnc Y‖) * ‖x‖ := by
    intro x
    let xc : EuclideanSpace ℝ (Fin n_c) :=
      WithLp.toLp 2 fun j ↦ x.ofLp ⟨j.1, lt_of_lt_of_le j.2 hnc⟩
    let xd : EuclideanSpace ℝ (Fin (n - n_c)) :=
      WithLp.toLp 2 fun j ↦ x.ofLp ⟨n_c + j.1, by omega⟩
    have hsplit : Y.toEuclideanLin x =
        (negControlSubmatrix hnc Y).toEuclideanLin xc +
        (nonControlSubmatrix hnc Y).toEuclideanLin xd := by
      ext i
      change ∑ j : Fin n, Y i j * x.ofLp j =
        (∑ j : Fin n_c, Y i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩ * xc.ofLp j) +
        (∑ j : Fin (n - n_c), Y i ⟨n_c + j.1, by omega⟩ * xd.ofLp j)
      have hcast : ∑ j : Fin n, Y i j * x.ofLp j =
          ∑ j : Fin (n_c + (n - n_c)),
            Y i (Fin.cast (Nat.add_sub_of_le hnc) j) *
              x.ofLp (Fin.cast (Nat.add_sub_of_le hnc) j) :=
        Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hnc).symm) _ _ fun j ↦ by simp
      rw [hcast, Fin.sum_univ_add]
      rfl
    have hnorm_sum : ‖xc‖ ^ 2 + ‖xd‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hcast : ∑ j : Fin n, ‖x j‖ ^ 2 =
          ∑ j : Fin (n_c + (n - n_c)), ‖x (Fin.cast (Nat.add_sub_of_le hnc) j)‖ ^ 2 :=
        Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hnc).symm) _ _ fun j ↦ by simp
      rw [hcast, Fin.sum_univ_add]
      rfl
    have hxc_le : ‖xc‖ ≤ ‖x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [sq_nonneg ‖xd‖])
    have hxd_le : ‖xd‖ ≤ ‖x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [sq_nonneg ‖xc‖])
    rw [hsplit]
    calc ‖(negControlSubmatrix hnc Y).toEuclideanLin xc +
            (nonControlSubmatrix hnc Y).toEuclideanLin xd‖
        ≤ ‖(negControlSubmatrix hnc Y).toEuclideanLin xc‖ +
            ‖(nonControlSubmatrix hnc Y).toEuclideanLin xd‖ := norm_add_le _ _
      _ ≤ ‖negControlSubmatrix hnc Y‖ * ‖xc‖ + ‖nonControlSubmatrix hnc Y‖ * ‖xd‖ := by
          have h1 : ‖(negControlSubmatrix hnc Y).toEuclideanLin xc‖ ≤
              ‖negControlSubmatrix hnc Y‖ * ‖xc‖ := by
            simpa [Matrix.spectralNorm_eq_l2OpNorm] using
              Matrix.norm_toEuclideanLin_le_spectralNorm (negControlSubmatrix hnc Y) xc
          have h2 : ‖(nonControlSubmatrix hnc Y).toEuclideanLin xd‖ ≤
              ‖nonControlSubmatrix hnc Y‖ * ‖xd‖ := by
            simpa [Matrix.spectralNorm_eq_l2OpNorm] using
              Matrix.norm_toEuclideanLin_le_spectralNorm (nonControlSubmatrix hnc Y) xd
          linarith
      _ ≤ ‖negControlSubmatrix hnc Y‖ * ‖x‖ + ‖nonControlSubmatrix hnc Y‖ * ‖x‖ := by
          gcongr
      _ = (‖negControlSubmatrix hnc Y‖ + ‖nonControlSubmatrix hnc Y‖) * ‖x‖ := by ring
  simpa [Matrix.spectralNorm_eq_l2OpNorm] using
    (Matrix.spectralNorm_le_iff (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hle

/-- Ordered eigendecomposition `S = U * diagonal d * Uᵀ` (Eq. (4) / (14)): `U` is orthogonal,
`d` is antitone, and `S = U * diagonal d * Uᵀ`. -/
def IsRuvEigendecomp {m : ℕ} (S U : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ) : Prop :=
  U.IsOrthonormalCols ∧ U * Uᵀ = 1 ∧ Antitone d ∧ S = U * Matrix.diagonal d * Uᵀ

theorem isRuvEigendecomp_def {m : ℕ} (S U : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ) :
    IsRuvEigendecomp S U d ↔
      U.IsOrthonormalCols ∧ U * Uᵀ = 1 ∧ Antitone d ∧ S = U * Matrix.diagonal d * Uᵀ := Iff.rfl

/-- Every real symmetric matrix `S` admits an ordered eigendecomposition `IsRuvEigendecomp S U d`
whose diagonal `d` coincides with `hS.eigenvalues₀` (via `Matrix.IsHermitian.spectral_theorem`). -/
theorem exists_isRuvEigendecomp {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.IsHermitian) :
    ∃ U : Matrix (Fin m) (Fin m) ℝ,
      IsRuvEigendecomp S U (fun i ↦ hS.eigenvalues₀ ⟨i.1, by simp⟩) := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  let b := hT.eigenvectorBasis (n := Fintype.card (Fin m)) finrank_euclideanSpace
  let U : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun r c ↦ (b ⟨c.1, by simp⟩).ofLp r
  have hU_orth : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    have hinner : @inner ℝ _ _ (b ⟨i.1, by simp⟩) (b ⟨j.1, by simp⟩) =
        ∑ r : Fin m, (b ⟨i.1, by simp⟩).ofLp r * (b ⟨j.1, by simp⟩).ofLp r := by
      simp [PiLp.inner_apply, mul_comm]
    rw [← hinner]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]
    · have hne : (⟨i.1, by simp⟩ : Fin (Fintype.card (Fin m))) ≠
          ⟨j.1, by simp⟩ := fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
      simp only [hij, ↓reduceIte, b.orthonormal.2 hne]
  have hU_right : U * Uᵀ = 1 :=
    mul_eq_one_comm.mp (Matrix.isOrthonormalCols_iff.mp hU_orth)
  have hd_anti : Antitone (fun i : Fin m ↦ hS.eigenvalues₀ ⟨i.1, by simp⟩) :=
    fun i j hij ↦ hS.eigenvalues₀_antitone (Fin.le_def.mpr hij)
  have hS_eq : S = U * Matrix.diagonal (fun i : Fin m ↦
      hS.eigenvalues₀ ⟨i.1, by simp⟩) * Uᵀ := by
    have hmulU : S * U = U * Matrix.diagonal (fun i : Fin m ↦
        hS.eigenvalues₀ ⟨i.1, by simp⟩) := by
      ext r c
      have heig := hT.apply_eigenvectorBasis finrank_euclideanSpace ⟨c.1, by simp⟩
      have hcoord : (S *ᵥ (b ⟨c.1, by simp⟩).ofLp) r =
          hS.eigenvalues₀ ⟨c.1, by simp⟩ * (b ⟨c.1, by simp⟩).ofLp r :=
        congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp r) heig
      rw [Matrix.mul_diagonal]
      change ∑ x : Fin m, S r x * (b ⟨c.1, by simp⟩).ofLp x =
        (b ⟨c.1, by simp⟩).ofLp r * hS.eigenvalues₀ ⟨c.1, by simp⟩
      rw [mul_comm]
      exact hcoord
    calc S = S * 1 := (Matrix.mul_one S).symm
      _ = S * (U * Uᵀ) := by rw [hU_right]
      _ = (S * U) * Uᵀ := by rw [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i : Fin m ↦
            hS.eigenvalues₀ ⟨i.1, by simp⟩) * Uᵀ := by rw [hmulU]
  exact ⟨U, hU_orth, hU_right, hd_anti, hS_eq⟩

theorem IsRuvEigendecomp.isOrthonormalCols_firstCols {m k : ℕ} {S U : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin m → ℝ} (hU : IsRuvEigendecomp S U d) (hk : k ≤ m) :
    (firstCols U hk).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  have hij := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hU.1)
    ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, firstCols, Matrix.of_apply,
    Matrix.one_apply] at hij ⊢
  by_cases h : i = j
  · subst h; simpa using hij
  · have hne : (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin m) ≠ ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := fun heq ↦
      h (Fin.ext (by simpa using congrArg Fin.val heq))
    simpa [h, hne] using hij

theorem IsRuvEigendecomp.isOrthonormalCols_extraCols {m k₀ k : ℕ} {S U : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin m → ℝ} (hU : IsRuvEigendecomp S U d) (hk : k ≤ m) :
    (extraCols U (k₀ := k₀) hk).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  have hij := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hU.1)
    ⟨k₀ + i.1, by omega⟩) ⟨k₀ + j.1, by omega⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, extraCols, Matrix.of_apply,
    Matrix.one_apply] at hij ⊢
  by_cases h : i = j
  · subst h; simpa using hij
  · have hne : (⟨k₀ + i.1, by omega⟩ : Fin m) ≠ ⟨k₀ + j.1, by omega⟩ := fun heq ↦ by
      have hval : k₀ + i.1 = k₀ + j.1 := congrArg Fin.val heq
      exact h (Fin.ext (by omega))
    simpa [h, hne] using hij

theorem IsRuvEigendecomp.firstCols_transpose_mul_extraCols {m k₀ k : ℕ}
    {S U : Matrix (Fin m) (Fin m) ℝ} {d : Fin m → ℝ} (hU : IsRuvEigendecomp S U d)
    (hk₀ : k₀ ≤ m) (hk : k ≤ m) :
    (firstCols U hk₀)ᵀ * extraCols U (k₀ := k₀) hk = 0 := by
  ext i j
  have hij := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hU.1)
    ⟨i.1, lt_of_lt_of_le i.2 hk₀⟩) ⟨k₀ + j.1, by omega⟩
  have hne : (⟨i.1, lt_of_lt_of_le i.2 hk₀⟩ : Fin m) ≠ ⟨k₀ + j.1, by omega⟩ := by
    intro heq
    have hval : i.1 = k₀ + j.1 := congrArg Fin.val heq
    have hi := i.2
    omega
  simpa [Matrix.mul_apply, Matrix.transpose_apply, firstCols, extraCols, Matrix.of_apply,
    Matrix.one_apply, hne] using hij

theorem IsRuvEigendecomp.firstCols_transpose_mul_S_mul_firstCols {m k : ℕ}
    {S U : Matrix (Fin m) (Fin m) ℝ} {d : Fin m → ℝ} (hU : IsRuvEigendecomp S U d) (hk : k ≤ m) :
    (firstCols U hk)ᵀ * S * firstCols U hk =
      Matrix.diagonal (fun j : Fin k ↦ d ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
  have hUtSU : Uᵀ * S * U = Matrix.diagonal d := by
    rw [hU.2.2.2, Matrix.mul_assoc U, ← Matrix.mul_assoc Uᵀ U,
      Matrix.isOrthonormalCols_iff.mp hU.1, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.isOrthonormalCols_iff.mp hU.1, Matrix.mul_one]
  ext i j
  have hij := congrFun (congrFun hUtSU ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, firstCols, Matrix.of_apply,
    Matrix.diagonal_apply] at hij ⊢
  by_cases h : i = j
  · subst h; simpa using hij
  · have hne : (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin m) ≠ ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := fun heq ↦
      h (Fin.ext (by simpa using congrArg Fin.val heq))
    simpa [h, hne] using hij

theorem IsRuvEigendecomp.firstCols_transpose_mul_S_mul_extraCols {m k₀ k : ℕ}
    {S U : Matrix (Fin m) (Fin m) ℝ} {d : Fin m → ℝ} (hU : IsRuvEigendecomp S U d)
    (hk₀ : k₀ ≤ m) (hk : k ≤ m) :
    (firstCols U hk₀)ᵀ * S * extraCols U (k₀ := k₀) hk = 0 := by
  have hUtSU : Uᵀ * S * U = Matrix.diagonal d := by
    rw [hU.2.2.2, Matrix.mul_assoc U, ← Matrix.mul_assoc Uᵀ U,
      Matrix.isOrthonormalCols_iff.mp hU.1, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.isOrthonormalCols_iff.mp hU.1, Matrix.mul_one]
  ext i j
  have hij := congrFun (congrFun hUtSU ⟨i.1, lt_of_lt_of_le i.2 hk₀⟩) ⟨k₀ + j.1, by omega⟩
  have hne : (⟨i.1, lt_of_lt_of_le i.2 hk₀⟩ : Fin m) ≠ ⟨k₀ + j.1, by omega⟩ := by
    intro heq
    have hval : i.1 = k₀ + j.1 := congrArg Fin.val heq
    have hi := i.2
    omega
  simpa [Matrix.mul_apply, Matrix.transpose_apply, firstCols, extraCols, Matrix.of_apply,
    Matrix.diagonal_apply, hne] using hij

/-- If `S = P_{M⊥} Y Yᵀ P_{M⊥}` has ordered eigendecomposition `(U, d)` and `d j > 0` for all
`j < k`, then `P_{M⊥} U_{(k)} = U_{(k)}`, `U_{(k)}ᵀ M = 0`, and `U_{(k)}ᵀ 1_m = 0`
(Proof of Theorem 1, Eqs. (25)–(29)). -/
theorem IsRuvEigendecomp.repPerp_orthogonality {m s n k : ℕ} {M : Matrix (Fin m) (Fin s) ℝ}
    (hM : IsMappingMatrix M) (Y : Matrix (Fin m) (Fin n) ℝ)
    {U : Matrix (Fin m) (Fin m) ℝ} {d : Fin m → ℝ}
    (hU : IsRuvEigendecomp (repPerp M * Y * Yᵀ * repPerp M) U d)
    {hk : k ≤ m} (hd_pos : ∀ j : Fin k, 0 < d ⟨j.1, lt_of_lt_of_le j.2 hk⟩) :
    repPerp M * firstCols U hk = firstCols U hk ∧
      (firstCols U hk)ᵀ * M = 0 ∧
      (firstCols U hk)ᵀ * onesCol m = 0 := by
  set S := repPerp M * Y * Yᵀ * repPerp M
  have hSU : S * U = U * Matrix.diagonal d := by
    calc S * U = (U * Matrix.diagonal d * Uᵀ) * U := by rw [hU.2.2.2]
      _ = U * Matrix.diagonal d * (Uᵀ * U) := by rw [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d := by
          rw [Matrix.isOrthonormalCols_iff.mp hU.1, Matrix.mul_one]
  have hP_S : repPerp M * S = S := by
    simp only [S, ← Matrix.mul_assoc, repPerp_idempotent hM]
  have hPU_eq : ∀ j : Fin k, repPerp M *ᵥ (fun i ↦ firstCols U hk i j) =
      fun i ↦ firstCols U hk i j := by
    intro j
    let j' : Fin m := ⟨j.1, lt_of_lt_of_le j.2 hk⟩
    have hcol : S *ᵥ (fun i ↦ U i j') = d j' • (fun i ↦ U i j') := by
      ext r
      have hrc := congrFun (congrFun hSU r) j'
      rw [Matrix.mul_diagonal] at hrc
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hrc
    have hPcol : repPerp M *ᵥ (S *ᵥ (fun i ↦ U i j')) = S *ᵥ (fun i ↦ U i j') := by
      rw [Matrix.mulVec_mulVec, hP_S]
    rw [hcol, Matrix.mulVec_smul] at hPcol
    have hd_ne : d j' ≠ 0 := (hd_pos j).ne'
    have hinv := congrArg ((d j')⁻¹ • ·) hPcol
    simpa [smul_smul, inv_mul_cancel₀ hd_ne, firstCols, j'] using hinv
  have hPU : repPerp M * firstCols U hk = firstCols U hk := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hPU_eq j) i
  have hUtM : (firstCols U hk)ᵀ * M = 0 := by
    calc (firstCols U hk)ᵀ * M = (repPerp M * firstCols U hk)ᵀ * M := by rw [hPU]
      _ = (firstCols U hk)ᵀ * (repPerp M * M) := by
          rw [Matrix.transpose_mul, repPerp_transpose M, Matrix.mul_assoc]
      _ = 0 := by rw [repPerp_mul_M hM, Matrix.mul_zero]
  have hUt1 : (firstCols U hk)ᵀ * onesCol m = 0 := by
    calc (firstCols U hk)ᵀ * onesCol m = (firstCols U hk)ᵀ * (M * onesCol s) := by
          rw [hM.mul_onesCol]
      _ = ((firstCols U hk)ᵀ * M) * onesCol s := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hUtM, Matrix.zero_mul]
  exact ⟨hPU, hUtM, hUt1⟩

/-- The RUV-III estimated gene-level factor loadings `\hat{α}_{(k)} = U_{(k)}ᵀ Y` (Section 1.2). -/
def ruvAlphaHat {m n k : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (hk : k ≤ m)
    (Y : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin k) (Fin n) ℝ :=
  (firstCols U hk)ᵀ * Y

/-- The RUV-III estimated unwanted-variation covariates (Eq. (5)):
`\hat{W}_{(k)} = P_{1⊥} Y_c Y_cᵀ U_{(k)} (U_{(k)}ᵀ Y_c Y_cᵀ U_{(k)})⁻¹`. -/
noncomputable def ruvWHat {m n n_c k : ℕ} (hnc : n_c ≤ n) (U : Matrix (Fin m) (Fin m) ℝ)
    (hk : k ≤ m) (Y : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  let Yc := negControlSubmatrix hnc Y
  let Uk := firstCols U hk
  centeringPerp m * Yc * Ycᵀ * Uk * (Ukᵀ * Yc * Ycᵀ * Uk)⁻¹

/-- **Definition 1 (`aism.tex` Section 2)**:
`\hat{W}_{(k)} \hat{α}_{(k)} ≈ W α` means `‖\hat{W}_{(k)} \hat{α}_{(k)} - W α‖ = o_P(‖W α‖)`,
i.e. for every `ε > 0`, `‖Est - Target‖ ≤ ε * ‖Target‖` holds with probability tending to `1`
along the filter `l`. -/
def ApproxUnwantedVariation {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)]
    (μ : ∀ q, Measure (Ω q)) (l : Filter ι)
    {m n : ι → ℕ} (Est Target : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (n q)) ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    WithProbTendstoOne μ l fun q ω ↦ ‖Est q ω - Target q ω‖ ≤ ε * ‖Target q ω‖

theorem approxUnwantedVariation_def {ι : Type*} {Ω : ι → Type*} [∀ q, MeasurableSpace (Ω q)]
    (μ : ∀ q, Measure (Ω q)) (l : Filter ι)
    {m n : ι → ℕ} (Est Target : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (n q)) ℝ) :
    ApproxUnwantedVariation μ l Est Target ↔
      ∀ ε : ℝ, 0 < ε →
        WithProbTendstoOne μ l fun q ω ↦ ‖Est q ω - Target q ω‖ ≤ ε * ‖Target q ω‖ := Iff.rfl

/-- Bridge: if `‖Est - Target‖ = o_P(r)` with `0 ≤ r` eventually and `c * r ≤ ‖Target‖` w.p. → 1
for some `c > 0`, then `ApproxUnwantedVariation μ l Est Target`. -/
theorem approxUnwantedVariation_of_isLittleOInProb {ι : Type*} {Ω : ι → Type*}
    [∀ q, MeasurableSpace (Ω q)] {μ : ∀ q, Measure (Ω q)} [∀ q, IsFiniteMeasure (μ q)]
    {l : Filter ι} {m n : ι → ℕ} {Est Target : ∀ q, Ω q → Matrix (Fin (m q)) (Fin (n q)) ℝ}
    {r : ι → ℝ} {c : ℝ} (hc : 0 < c) (hr_nn : ∀ᶠ q in l, 0 ≤ r q)
    (herr : IsLittleOInProb μ l (fun q ω ↦ ‖Est q ω - Target q ω‖) r)
    (htgt : WithProbTendstoOne μ l fun q ω ↦ c * r q ≤ ‖Target q ω‖) :
    ApproxUnwantedVariation μ l Est Target := by
  intro ε hε
  have h1 := herr.withProbTendstoOne_le (mul_pos hε hc)
  refine (h1.and htgt).mono ?_
  filter_upwards [hr_nn] with q hq ω ⟨hE, hT⟩
  have habs : ‖Est q ω - Target q ω‖ ≤ ε * c * r q := by
    simpa only [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hq] using hE
  nlinarith

/-- Within-sample minimum eigenvalue `λ_m = λ_min(Wᵀ P_{M⊥} W)` (Section 2). -/
noncomputable def lambdaMinWithin {m s k : ℕ} (hk : 0 < k) {M : Matrix (Fin m) (Fin s) ℝ}
    (hM : IsMappingMatrix M) (W : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  (posSemidef_transpose_mul_mul (repPerp_posSemidef hM) W).isHermitian.minEigenvalue

/-- Total maximum eigenvalue `λ_M = λ_max(Wᵀ W) = ‖W‖²` (Section 2). -/
noncomputable def lambdaMaxTotal {m k : ℕ} (hk : 0 < k) (W : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  (posSemidef_transpose_mul W).isHermitian.maxEigenvalue

theorem lambdaMinWithin_nonneg {m s k : ℕ} (hk : 0 < k) {M : Matrix (Fin m) (Fin s) ℝ}
    (hM : IsMappingMatrix M) (W : Matrix (Fin m) (Fin k) ℝ) :
    0 ≤ lambdaMinWithin hk hM W := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hpsd := posSemidef_transpose_mul_mul (repPerp_posSemidef hM) W
  exact hpsd.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hpsd

theorem lambdaMaxTotal_eq_sq_l2_opNorm {m k : ℕ} (hk : 0 < k) (W : Matrix (Fin m) (Fin k) ℝ) :
    lambdaMaxTotal hk W = ‖W‖ ^ 2 := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [lambdaMaxTotal, ← (posSemidef_transpose_mul W).l2_opNorm_eq_maxEigenvalue,
    l2_opNorm_transpose_mul_self]

theorem lambdaMinWithin_le_lambdaMaxTotal {m s k : ℕ} (hk : 0 < k)
    {M : Matrix (Fin m) (Fin s) ℝ} (hM : IsMappingMatrix M) (W : Matrix (Fin m) (Fin k) ℝ) :
    lambdaMinWithin hk hM W ≤ lambdaMaxTotal hk W := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact (minEigenvalue_repPerp_le_minEigenvalue hk hM W).trans
    (posSemidef_transpose_mul W).isHermitian.minEigenvalue_le_maxEigenvalue

/-- **Non-vacuity witness for `IsMappingMatrix` and `lambdaMinWithin > 0`**:
on `m = 4, s = 2, k = 1` with two replicates per sample and `W = [1, -1, 1, -1]ᵀ`,
`M` is a mapping matrix, `1₄ᵀ W = 0`, `λ_m = 4`, and `λ_M = 4`. -/
theorem exists_nontrivial_mappingMatrix_and_W :
    ∃ (M : Matrix (Fin 4) (Fin 2) ℝ) (W : Matrix (Fin 4) (Fin 1) ℝ),
      ∃ hM : IsMappingMatrix M,
        (onesCol 4)ᵀ * W = 0 ∧
        lambdaMinWithin (by omega : 0 < 1) hM W = 4 ∧
        lambdaMaxTotal (by omega : 0 < 1) W = 4 := by
  let assign : Fin 4 → Fin 2 := fun i ↦ ⟨i.1 / 2, by omega⟩
  let M : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i h ↦ if assign i = h then 1 else 0
  let W : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 % 2 = 0 then 1 else -1
  have hsurj : Function.Surjective assign := fun h ↦ by
    refine ⟨⟨2 * h.1, by omega⟩, Fin.ext ?_⟩
    simp [assign]
  have hM : IsMappingMatrix M := ⟨assign, hsurj, fun _ _ ↦ rfl⟩
  refine ⟨M, W, hM, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, onesCol, W, Fin.sum_univ_four]
  · have hMtW : Mᵀ * W = 0 := by
      ext h a; fin_cases h <;> fin_cases a <;>
        simp [Matrix.mul_apply, Function.swap, M, assign, W, Fin.sum_univ_four]
    have hPMW : repProj M * W = 0 := by
      rw [repProj, Matrix.mul_assoc, Matrix.mul_assoc, hMtW, Matrix.mul_zero, Matrix.mul_zero]
    have hWtPW : Wᵀ * repPerp M * W = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [repPerp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc Wᵀ, hPMW,
        Matrix.mul_zero, sub_zero]
      ext a b; fin_cases a; fin_cases b
      simp [Matrix.mul_apply, Function.swap, W, Fin.sum_univ_four]
      norm_num
    let h1 := (posSemidef_transpose_mul_mul (repPerp_posSemidef hM) W).isHermitian
    have h_le : h1.minEigenvalue ≤ 4 := by
      have hq := h1.minEigenvalue_mul_dotProduct_le (fun _ ↦ 1)
      have hdot : (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ (Wᵀ * repPerp M * W) *ᵥ (fun _ ↦ 1) = 4 := by
        rw [hWtPW]; simp [dotProduct, Matrix.mulVec]
      have h11 : (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ (fun _ ↦ 1) = 1 := by simp [dotProduct]
      rw [h11, mul_one, hdot] at hq
      exact hq
    have h_ge : 4 ≤ h1.minEigenvalue := by
      refine le_minEigenvalue_of_forall_dotProduct h1 fun x ↦ ?_
      rw [hWtPW]
      simp [dotProduct, Matrix.mulVec]
      ring_nf; exact le_rfl
    exact le_antisymm h_le h_ge
  · have hWtW : Wᵀ * W = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a b; fin_cases a; fin_cases b
      simp [Matrix.mul_apply, Function.swap, W, Fin.sum_univ_four]
      norm_num
    have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
      have hle : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
      have hge : 1 ≤ ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ := by
        have hv : ‖((1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
            (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)))‖ ≤
            ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ *
              ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ := by
          rw [← Matrix.spectralNorm_eq_l2OpNorm]
          exact Matrix.norm_toEuclideanLin_le_spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))
        have h1norm : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
          rw [EuclideanSpace.norm_eq]; simp
        have hone : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
            (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) =
            WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ) := by
          ext i
          change ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ))) i = 1
          simp
        rw [hone, h1norm, mul_one] at hv
        exact hv
      exact le_antisymm hle hge
    rw [lambdaMaxTotal_eq_sq_l2_opNorm, ← l2_opNorm_transpose_mul_self, hWtW, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4), hnorm1, mul_one]

end RuvDefinitions

end Papers.arxiv_2310_01918
