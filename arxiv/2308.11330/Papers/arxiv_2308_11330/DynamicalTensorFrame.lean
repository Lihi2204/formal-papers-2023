module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabin Kumar Sahu, Vishesh Kumar,
   "Dynamical Representation of Frames in Tensor Product of Hardy Spaces", arXiv:2308.11330v1,
   https://arxiv.org/abs/2308.11330v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11330.IterativeRepresentation
public import Papers.arxiv_2308_11330.TensorCarleson

/-!
# Dynamical Tensor Frames and Bidisc Carleson Characterization

For complex Hilbert spaces `H`, `H₁`, `H₂` equipped with `ℕ`-indexed orthonormal bases and bounded
diagonalizable operators `T`, `T₁`, `T₂` with eigenvalues in `Metric.ball (0 : ℂ) 1` satisfying
`ℓ²(ℕ)` radial-defect summability, this module develops the dynamical generator
`dynamicalGenerator`, single-space dynamical frame and `HasSum` characterizations, tensor-orbit
series and Hardy synthesis-evaluation identities, compiling refutations of the literal
scalar-product dynamical frame equivalence in Section 3.2 of `arxiv-2308.11330`, the sharp repaired
`IsTensorCarlesonSeq` equivalence and its `basisDiagonalCLM` / `stdLpBasis` specializations, and
infinite-dimensional non-vacuity and Bessel-without-frame sharpness witnesses on completed tensor
Hardy space.

## Main declarations

- Dynamical generator & single-space dynamical frames (`Papers.arxiv_2308_11330`):
  `dynamicalGenerator`, `dynamicalGenerator_def`, `hasSum_dynamicalGenerator`,
  `inner_basis_dynamicalGenerator`, `repr_dynamicalGenerator_apply`,
  `hasSum_pow_dynamicalGenerator`, `pow_dynamicalGenerator_eq_tsum`,
  `inner_basis_pow_dynamicalGenerator`, `exists_isHilbertFrame_pow_dynamicalGenerator_iff`,
  `hasSum_pow_dynamicalGenerator_and_isHilbertFrame_iff`,
  `exists_isBesselFamily_pow_dynamicalGenerator_of_isCarlesonSeq`.
- Iterated tensor systems & Hardy synthesis-evaluation identities
  (`Papers.arxiv_2308_11330`):
  `inner_basis_tmul_pow_dynamicalGenerator`,
  `inner_basis_synthesisCLM_eq_weightedEvalSeq`,
  `inner_tmul_basis_synthesisCLM_eq_weightedEvalSeq_mul`,
  `synthesisCLM_tmul_lpTwoEquiv_hardyTensorLpTwoEquiv_tmul`,
  `inner_tmul_basis_tensorSynthesisCLM_eq_weightedEvalSeq_mul`.
- Sharp repaired tensor dynamical frame characterization & errata disproofs
  (`Papers.arxiv_2308_11330`):
  `exists_isHilbertFrame_tmul_pow_dynamicalGenerator_iff`,
  `exists_isHilbertFrame_tmul_pow_dynamicalGenerator_iff_prod_tprod`,
  `exists_isHilbertFrame_tmul_pow_basisDiagonalCLM_iff`,
  `exists_isHilbertFrame_tmul_pow_stdLpBasis_iff`,
  `exists_dynamical_tensor_frame_not_literal_carleson`,
  `not_literal_theorem5_iff`.
- Joint intended-domain non-vacuity & hypothesis-sharpness witnesses
  (`Papers.arxiv_2308_11330`):
  `hardyTensor_joint_dynamical_sampling_nonvacuity`,
  `bessel_and_not_isHilbertFrame_tmul_pow_dupZeroDyadicSeq`.

## Source correspondence

From `main.tex` (lines 93–98 and Section 3.2, lines 336–431):

- `main.tex:95-97` (Theorem 1): `dynamicalGenerator`,
  `exists_isHilbertFrame_pow_dynamicalGenerator_iff`,
  `hasSum_pow_dynamicalGenerator_and_isHilbertFrame_iff`.
- `main.tex:338-348` (Section 3.2 setup, Eqs. (5) and (6)): `hasSum_pow_dynamicalGenerator`,
  `pow_dynamicalGenerator_eq_tsum`, `inner_basis_pow_dynamicalGenerator`,
  `inner_basis_tmul_pow_dynamicalGenerator`, `exists_isHilbertFrame_tmul_pow_basisDiagonalCLM_iff`,
  `exists_isHilbertFrame_tmul_pow_stdLpBasis_iff`.
- `main.tex:351-355` (Theorem 5): `exists_isHilbertFrame_tmul_pow_dynamicalGenerator_iff`,
  `exists_isHilbertFrame_tmul_pow_dynamicalGenerator_iff_prod_tprod`,
  `exists_dynamical_tensor_frame_not_literal_carleson`, `not_literal_theorem5_iff`,
  `hardyTensor_joint_dynamical_sampling_nonvacuity`,
  `bessel_and_not_isHilbertFrame_tmul_pow_dupZeroDyadicSeq`.
- `main.tex:358-431` (Eq. (7) and synthesis-evaluation proof):
  `inner_basis_synthesisCLM_eq_weightedEvalSeq`,
  `inner_tmul_basis_synthesisCLM_eq_weightedEvalSeq_mul`,
  `synthesisCLM_tmul_lpTwoEquiv_hardyTensorLpTwoEquiv_tmul`,
  `inner_tmul_basis_tensorSynthesisCLM_eq_weightedEvalSeq_mul`.
-/

public noncomputable section

open Filter Metric Set Topology ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal lp

namespace Papers.arxiv_2308_11330

/-! ### 1. Dynamical Generator, Single-Space Dynamical Frames, and Iterated Systems -/

section SingleSpaceGenerator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Weighted Hilbert-basis dynamical generator
`h = ∑' k : ℕ, (√(1 - ‖α k‖ ^ 2) : ℂ) • e k` associated with `e : HilbertBasis ℕ ℂ H` and a scalar
sequence `α : ℕ → ℂ` (unconditionally summable whenever `Memℓp (fun k ↦ √(1 - ‖α k‖ ^ 2)) 2`). -/
def dynamicalGenerator (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ) : H :=
  ∑' k : ℕ, (√(1 - ‖α k‖ ^ 2) : ℂ) • e k

/-- Definitional equation for `dynamicalGenerator`. -/
theorem dynamicalGenerator_def (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ) :
    dynamicalGenerator e α = ∑' k : ℕ, (√(1 - ‖α k‖ ^ 2) : ℂ) • e k := by rfl

/-- Unconditional `HasSum` expansion of `dynamicalGenerator e α` when
`Memℓp (fun k ↦ √(1 - ‖α k‖ ^ 2)) 2`. -/
theorem hasSum_dynamicalGenerator (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hℓ2 : Memℓp (fun k : ℕ ↦ √(1 - ‖α k‖ ^ 2)) 2) :
    HasSum (fun k : ℕ ↦ (√(1 - ‖α k‖ ^ 2) : ℂ) • e k) (dynamicalGenerator e α) := by
  rw [dynamicalGenerator_def]
  exact (summable_sqrt_one_sub_norm_sq_smul_basis e hℓ2).hasSum

/-- Inner product of `e k` with `dynamicalGenerator e α` under `ℓ²` defect summability. -/
@[simp, grind =] theorem inner_basis_dynamicalGenerator (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hℓ2 : Memℓp (fun j : ℕ ↦ √(1 - ‖α j‖ ^ 2)) 2) (k : ℕ) :
    ⟪e k, dynamicalGenerator e α⟫_ℂ = (√(1 - ‖α k‖ ^ 2) : ℂ) := by
  refine ((innerSL ℂ (e k)).hasSum (hasSum_dynamicalGenerator e hℓ2)).unique
    ((hasSum_ite_eq k (√(1 - ‖α k‖ ^ 2) : ℂ)).congr_fun fun j ↦ ?_)
  rw [innerSL_apply_apply, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal k j]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, Ne.symm hjk]

/-- Coordinate of `dynamicalGenerator e α` along `e` at index `k` under `ℓ²` defect summability. -/
@[simp, grind =] theorem repr_dynamicalGenerator_apply (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hℓ2 : Memℓp (fun j : ℕ ↦ √(1 - ‖α j‖ ^ 2)) 2) (k : ℕ) :
    e.repr (dynamicalGenerator e α) k = (√(1 - ‖α k‖ ^ 2) : ℂ) := by
  rw [HilbertBasis.repr_apply_apply, inner_basis_dynamicalGenerator e hℓ2 k]

/-- Unconditional `HasSum` expansion of the `n`-th operator iterate
`(T ^ n) (dynamicalGenerator e α)` when `T` acts diagonally on `e` with eigenvalues `α`. -/
theorem hasSum_pow_dynamicalGenerator (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ} {T : H →L[ℂ] H}
    (hℓ2 : Memℓp (fun k : ℕ ↦ √(1 - ‖α k‖ ^ 2)) 2) (hT : ∀ k : ℕ, T (e k) = α k • e k) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (α k ^ n * (√(1 - ‖α k‖ ^ 2) : ℂ)) • e k)
      ((T ^ n) (dynamicalGenerator e α)) := by
  rw [dynamicalGenerator_def]
  exact hasSum_pow_apply_tsum_sqrt_one_sub_norm_sq e hℓ2 hT n

/-- Series representation `(T ^ n) (dynamicalGenerator e α) =
∑' k : ℕ, (α k ^ n * (√(1 - ‖α k‖ ^ 2) : ℂ)) • e k` for an operator `T` acting diagonally on `e`. -/
theorem pow_dynamicalGenerator_eq_tsum (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ} {T : H →L[ℂ] H}
    (hℓ2 : Memℓp (fun k : ℕ ↦ √(1 - ‖α k‖ ^ 2)) 2) (hT : ∀ k : ℕ, T (e k) = α k • e k) (n : ℕ) :
    (T ^ n) (dynamicalGenerator e α) =
      ∑' k : ℕ, (α k ^ n * (√(1 - ‖α k‖ ^ 2) : ℂ)) • e k :=
  (hasSum_pow_dynamicalGenerator e hℓ2 hT n).tsum_eq.symm

/-- Inner product of `e k` with `(T ^ n) (dynamicalGenerator e α)` when `T (e k) = α k • e k`. -/
@[grind =] theorem inner_basis_pow_dynamicalGenerator (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    {T : H →L[ℂ] H} (hℓ2 : Memℓp (fun k : ℕ ↦ √(1 - ‖α k‖ ^ 2)) 2)
    (hT : ∀ k : ℕ, T (e k) = α k • e k) (n k : ℕ) :
    ⟪e k, (T ^ n) (dynamicalGenerator e α)⟫_ℂ = α k ^ n * (√(1 - ‖α k‖ ^ 2) : ℂ) := by
  rw [dynamicalGenerator_def]
  exact inner_basis_pow_apply_tsum_sqrt_one_sub_norm_sq e hℓ2 hT n k

section CompleteSingleSpace

variable [CompleteSpace H]

/-- **Single-Space Dynamical Frame Characterization**: for a complete complex Hilbert space `H`
with `e : HilbertBasis ℕ ℂ H`, `α : ℕ → ℂ` in `Metric.ball (0 : ℂ) 1` satisfying
`Memℓp (fun k ↦ √(1 - ‖α k‖ ^ 2)) 2`, and `T : H →L[ℂ] H` satisfying `T (e k) = α k • e k`, the
orbit `n ↦ (T ^ n) (dynamicalGenerator e α)` is a Hilbert frame for `H` if and only if `α` is
uniformly Blaschke separated (`Complex.IsUniformlySeparatedSeq α`). -/
theorem exists_isHilbertFrame_pow_dynamicalGenerator_iff
    (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ} {T : H →L[ℂ] H}
    (hα : ∀ k : ℕ, α k ∈ ball (0 : ℂ) 1) (hℓ2 : Memℓp (fun k : ℕ ↦ √(1 - ‖α k‖ ^ 2)) 2)
    (hT : ∀ k : ℕ, T (e k) = α k • e k) :
    (∃ A B : ℝ, IsHilbertFrame ℂ (fun n : ℕ ↦ (T ^ n) (dynamicalGenerator e α)) A B) ↔
      Complex.IsUniformlySeparatedSeq α := by
  rw [dynamicalGenerator_def]
  exact exists_isHilbertFrame_pow_tsum_iff_isUniformlySeparatedSeq e hα hℓ2 hT

/-- **Combined Series Expansion and Single-Space Dynamical Frame Characterization**: under the
hypotheses of `exists_isHilbertFrame_pow_dynamicalGenerator_iff`, every iterate
`(T ^ n) (dynamicalGenerator e α)` admits the unconditional series expansion
`∑' k, (α k ^ n * √(1 - ‖α k‖ ^ 2)) • e k`, and the orbit `n ↦ (T ^ n) (dynamicalGenerator e α)`
forms a Hilbert frame for `H` if and only if `Complex.IsUniformlySeparatedSeq α`. -/
theorem hasSum_pow_dynamicalGenerator_and_isHilbertFrame_iff
    (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ} {T : H →L[ℂ] H}
    (hα : ∀ k : ℕ, α k ∈ ball (0 : ℂ) 1) (hℓ2 : Memℓp (fun k : ℕ ↦ √(1 - ‖α k‖ ^ 2)) 2)
    (hT : ∀ k : ℕ, T (e k) = α k • e k) :
    (∀ n : ℕ, HasSum (fun k : ℕ ↦ (α k ^ n * (√(1 - ‖α k‖ ^ 2) : ℂ)) • e k)
      ((T ^ n) (dynamicalGenerator e α))) ∧
    ((∃ A B : ℝ, IsHilbertFrame ℂ (fun n : ℕ ↦ (T ^ n) (dynamicalGenerator e α)) A B) ↔
      Complex.IsUniformlySeparatedSeq α) :=
  ⟨hasSum_pow_dynamicalGenerator e hℓ2 hT,
    exists_isHilbertFrame_pow_dynamicalGenerator_iff e hα hℓ2 hT⟩

/-- **Dynamical Carleson Bessel Bound**: if `α : ℕ → ℂ` in `Metric.ball (0 : ℂ) 1` is a Carleson
sequence (`Complex.IsCarlesonSeq α`) and `T : H →L[ℂ] H` satisfies `T (e k) = α k • e k`, then the
dynamical orbit `n ↦ (T ^ n) (dynamicalGenerator e α)` is a Bessel family in `H` (without requiring
injectivity or uniform separation of `α`). -/
theorem exists_isBesselFamily_pow_dynamicalGenerator_of_isCarlesonSeq
    (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ} {T : H →L[ℂ] H}
    (hα : ∀ k : ℕ, α k ∈ ball (0 : ℂ) 1) (hc : Complex.IsCarlesonSeq α)
    (hT : ∀ k : ℕ, T (e k) = α k • e k) :
    ∃ B : ℝ, IsBesselFamily ℂ (fun n : ℕ ↦ (T ^ n) (dynamicalGenerator e α)) B := by
  have hℓ2 := TauCeti.HardySpace.memℓp_sqrt_one_sub_norm_sq_of_isCarlesonSeq hc
  obtain ⟨B, hv_rk⟩ :=
    TauCeti.HardySpace.isBesselFamily_normalize_reproducingKernel_of_isCarlesonSeq hα hc
  let L : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H :=
    e.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      hv_rk.analysisCLM ∘L
        TauCeti.hardyBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL_single : ∀ n : ℕ,
      L (lp.single 2 n (1 : ℂ)) = (T ^ n) (dynamicalGenerator e α) := fun n ↦ by
    apply e.repr.injective; refine lp.ext (funext fun k ↦ ?_)
    change e.repr (e.repr.symm (hv_rk.analysisCLM
      (TauCeti.hardyBasis.repr.symm (lp.single 2 n (1 : ℂ))))) k =
        e.repr ((T ^ n) (dynamicalGenerator e α)) k
    rw [e.repr.apply_symm_apply, TauCeti.hardyBasis.repr_symm_single,
      IsBesselFamily.analysisCLM_apply,
      TauCeti.HardySpace.inner_normalize_reproducingKernel_eq_weightedEvalSeq hα,
      TauCeti.HardySpace.weightedEvalSeq_apply, TauCeti.HardySpace.diskFunction_hardyBasis,
      HilbertBasis.repr_apply_apply, inner_basis_pow_dynamicalGenerator e hℓ2 hT n k, mul_comm]
  have hL_coord : ∀ (x : H) (n : ℕ),
      (L.adjoint x : ℕ → ℂ) n = ⟪(T ^ n) (dynamicalGenerator e α), x⟫_ℂ := fun x n ↦ by
    have h1 : ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ), L.adjoint x⟫_ℂ =
        (L.adjoint x : ℕ → ℂ) n := by simp [lp.inner_single_left]
    rw [← h1, L.adjoint_inner_right, hL_single n]
  have hL_norm : ‖L‖ ≤ √B := L.opNorm_le_bound (Real.sqrt_nonneg B) fun c ↦ by
    change ‖e.repr.symm (hv_rk.analysisCLM (TauCeti.hardyBasis.repr.symm c))‖ ≤ √B * ‖c‖
    rw [e.repr.symm.norm_map]
    calc ‖hv_rk.analysisCLM (TauCeti.hardyBasis.repr.symm c)‖
        ≤ ‖hv_rk.analysisCLM‖ * ‖TauCeti.hardyBasis.repr.symm c‖ := hv_rk.analysisCLM.le_opNorm _
      _ = ‖hv_rk.analysisCLM‖ * ‖c‖ := by rw [TauCeti.hardyBasis.repr.symm.norm_map]
      _ ≤ √B * ‖c‖ := mul_le_mul_of_nonneg_right hv_rk.norm_analysisCLM_le (norm_nonneg c)
  refine ⟨B, isBesselFamily_iff.mpr ⟨hv_rk.nonneg, fun x ↦ ?_⟩⟩
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun n : ℕ ↦ ‖(L.adjoint x : ℕ → ℂ) n‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp (L.adjoint x)).summable (by rw [h2]; positivity)
  have htsum : (∑' n : ℕ, ‖(L.adjoint x : ℕ → ℂ) n‖ ^ 2) = ‖L.adjoint x‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (L.adjoint x)
    rw [h2] at hn; simpa [Real.rpow_two] using hn.symm
  simp_rw [hL_coord x] at hsum htsum
  refine ⟨hsum, htsum.trans_le ?_⟩
  have hadj : ‖L.adjoint x‖ ≤ √B * ‖x‖ :=
    (L.adjoint.le_opNorm x).trans <| by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right hL_norm (norm_nonneg x)
  calc ‖L.adjoint x‖ ^ 2 ≤ (√B * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hadj 2
    _ = B * ‖x‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hv_rk.nonneg]

/-- Single-factor synthesis-evaluation identity: when the dynamical orbit
`n ↦ (T ^ n) (dynamicalGenerator e α)` is `B`-Bessel (`hv`), pairing `e k` with
`hv.synthesisCLM (TauCeti.hardyBasis.repr f)` equals `TauCeti.HardySpace.weightedEvalSeq α f k`. -/
theorem inner_basis_synthesisCLM_eq_weightedEvalSeq
    (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ} {T : H →L[ℂ] H} {B : ℝ}
    (hα : ∀ k : ℕ, α k ∈ ball (0 : ℂ) 1) (hℓ2 : Memℓp (fun k : ℕ ↦ √(1 - ‖α k‖ ^ 2)) 2)
    (hT : ∀ k : ℕ, T (e k) = α k • e k)
    (hv : IsBesselFamily ℂ (fun n : ℕ ↦ (T ^ n) (dynamicalGenerator e α)) B)
    (f : TauCeti.HardySpace) (k : ℕ) :
    ⟪e k, hv.synthesisCLM (TauCeti.hardyBasis.repr f)⟫_ℂ =
      TauCeti.HardySpace.weightedEvalSeq α f k := by
  have hs1 := (innerSL ℂ (e k)).hasSum (hv.hasSum_synthesisCLM (TauCeti.hardyBasis.repr f))
  have hs2 := (f.hasSum_diskFunction (mem_ball_zero_iff.mp (hα k))).mul_left
    (√(1 - ‖α k‖ ^ 2) : ℂ)
  rw [← TauCeti.HardySpace.weightedEvalSeq_apply] at hs2
  refine hs1.unique (hs2.congr_fun fun n ↦ ?_)
  rw [innerSL_apply_apply, inner_smul_right, inner_basis_pow_dynamicalGenerator e hℓ2 hT n k,
    TauCeti.hardyBasis_repr]
  ring

end CompleteSingleSpace

end SingleSpaceGenerator

/-! ### 2. Tensor Iterated Systems and Hardy Synthesis-Evaluation Identities -/

section TensorIteratedSystems

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Inner product of a pure-tensor basis element `e k ⊗ d l` with the iterated pure tensor
`(T₁ ^ n) (dynamicalGenerator e lam) ⊗ (T₂ ^ m) (dynamicalGenerator d gam)`. -/
@[grind =] theorem inner_basis_tmul_pow_dynamicalGenerator
    (e : HilbertBasis ℕ ℂ H₁) (d : HilbertBasis ℕ ℂ H₂)
    {lam gam : ℕ → ℂ} {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂}
    (hℓ2_lam : Memℓp (fun k : ℕ ↦ √(1 - ‖lam k‖ ^ 2)) 2)
    (hℓ2_gam : Memℓp (fun l : ℕ ↦ √(1 - ‖gam l‖ ^ 2)) 2)
    (hT₁ : ∀ k : ℕ, T₁ (e k) = lam k • e k)
    (hT₂ : ∀ l : ℕ, T₂ (d l) = gam l • d l) (n m k l : ℕ) :
    ⟪HilbertTensor.tmul ℂ (e k) (d l),
      HilbertTensor.tmul ℂ ((T₁ ^ n) (dynamicalGenerator e lam))
        ((T₂ ^ m) (dynamicalGenerator d gam))⟫_ℂ =
      (lam k ^ n * (√(1 - ‖lam k‖ ^ 2) : ℂ)) *
        (gam l ^ m * (√(1 - ‖gam l‖ ^ 2) : ℂ)) := by
  rw [HilbertTensor.inner_tmul, inner_basis_pow_dynamicalGenerator e hℓ2_lam hT₁ n k,
    inner_basis_pow_dynamicalGenerator d hℓ2_gam hT₂ m l]

section CompleteTensorSynthesis

variable [CompleteSpace H₁] [CompleteSpace H₂]

/-- Pure-tensor synthesis-evaluation identity: when the factor dynamical orbits are Bessel families
(`hv₁` and `hv₂`), pairing `e k ⊗ d l` with the synthesized pure tensor
`hv₁.synthesisCLM (hardyBasis.repr f) ⊗ hv₂.synthesisCLM (hardyBasis.repr g)` reproduces the
product `weightedEvalSeq lam f k * weightedEvalSeq gam g l`. -/
theorem inner_tmul_basis_synthesisCLM_eq_weightedEvalSeq_mul
    (e : HilbertBasis ℕ ℂ H₁) (d : HilbertBasis ℕ ℂ H₂)
    {lam gam : ℕ → ℂ} {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂} {B₁ B₂ : ℝ}
    (hlam : ∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) (hgam : ∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1)
    (hℓ2_lam : Memℓp (fun k : ℕ ↦ √(1 - ‖lam k‖ ^ 2)) 2)
    (hℓ2_gam : Memℓp (fun l : ℕ ↦ √(1 - ‖gam l‖ ^ 2)) 2)
    (hT₁ : ∀ k : ℕ, T₁ (e k) = lam k • e k) (hT₂ : ∀ l : ℕ, T₂ (d l) = gam l • d l)
    (hv₁ : IsBesselFamily ℂ (fun n : ℕ ↦ (T₁ ^ n) (dynamicalGenerator e lam)) B₁)
    (hv₂ : IsBesselFamily ℂ (fun m : ℕ ↦ (T₂ ^ m) (dynamicalGenerator d gam)) B₂)
    (f g : TauCeti.HardySpace) (k l : ℕ) :
    ⟪HilbertTensor.tmul ℂ (e k) (d l),
      HilbertTensor.tmul ℂ (hv₁.synthesisCLM (TauCeti.hardyBasis.repr f))
        (hv₂.synthesisCLM (TauCeti.hardyBasis.repr g))⟫_ℂ =
      TauCeti.HardySpace.weightedEvalSeq lam f k *
        TauCeti.HardySpace.weightedEvalSeq gam g l := by
  rw [HilbertTensor.inner_tmul,
    inner_basis_synthesisCLM_eq_weightedEvalSeq e hlam hℓ2_lam hT₁ hv₁ f k,
    inner_basis_synthesisCLM_eq_weightedEvalSeq d hgam hℓ2_gam hT₂ hv₂ g l]

/-- Action of the tensor Bessel synthesis operator `(hu.tmul hv).synthesisCLM` on the `(ℕ × ℕ)`
Taylor coefficient representation of a pure tensor `f ⊗ g` in completed tensor Hardy space. -/
theorem synthesisCLM_tmul_lpTwoEquiv_hardyTensorLpTwoEquiv_tmul {u : ℕ → H₁} {v : ℕ → H₂}
    {B₁ B₂ : ℝ} (hu : IsBesselFamily ℂ u B₁) (hv : IsBesselFamily ℂ v B₂)
    (f g : TauCeti.HardySpace) :
    (hu.tmul hv).synthesisCLM
        (HilbertTensor.lpTwoEquiv (hardyTensorLpTwoEquiv (HilbertTensor.tmul ℂ f g))) =
      HilbertTensor.tmul ℂ (hu.synthesisCLM (TauCeti.hardyBasis.repr f))
        (hv.synthesisCLM (TauCeti.hardyBasis.repr g)) := by
  rw [hu.synthesisCLM_tmul hv, ContinuousLinearMap.comp_apply]
  change (HilbertTensor.mapL hu.synthesisCLM hv.synthesisCLM)
    (HilbertTensor.lpTwoEquiv.symm
      (HilbertTensor.lpTwoEquiv (hardyTensorLpTwoEquiv (HilbertTensor.tmul ℂ f g)))) = _
  rw [HilbertTensor.lpTwoEquiv.symm_apply_apply, hardyTensorLpTwoEquiv_tmul,
    HilbertTensor.mapL_tmul]

/-- Completed tensor synthesis-evaluation identity via `(hv₁.tmul hv₂).synthesisCLM`. -/
theorem inner_tmul_basis_tensorSynthesisCLM_eq_weightedEvalSeq_mul
    (e : HilbertBasis ℕ ℂ H₁) (d : HilbertBasis ℕ ℂ H₂)
    {lam gam : ℕ → ℂ} {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂} {B₁ B₂ : ℝ}
    (hlam : ∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) (hgam : ∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1)
    (hℓ2_lam : Memℓp (fun k : ℕ ↦ √(1 - ‖lam k‖ ^ 2)) 2)
    (hℓ2_gam : Memℓp (fun l : ℕ ↦ √(1 - ‖gam l‖ ^ 2)) 2)
    (hT₁ : ∀ k : ℕ, T₁ (e k) = lam k • e k) (hT₂ : ∀ l : ℕ, T₂ (d l) = gam l • d l)
    (hv₁ : IsBesselFamily ℂ (fun n : ℕ ↦ (T₁ ^ n) (dynamicalGenerator e lam)) B₁)
    (hv₂ : IsBesselFamily ℂ (fun m : ℕ ↦ (T₂ ^ m) (dynamicalGenerator d gam)) B₂)
    (f g : TauCeti.HardySpace) (k l : ℕ) :
    ⟪HilbertTensor.tmul ℂ (e k) (d l),
      (hv₁.tmul hv₂).synthesisCLM
        (HilbertTensor.lpTwoEquiv (hardyTensorLpTwoEquiv (HilbertTensor.tmul ℂ f g)))⟫_ℂ =
      TauCeti.HardySpace.weightedEvalSeq lam f k *
        TauCeti.HardySpace.weightedEvalSeq gam g l := by
  rw [synthesisCLM_tmul_lpTwoEquiv_hardyTensorLpTwoEquiv_tmul hv₁ hv₂,
    inner_tmul_basis_synthesisCLM_eq_weightedEvalSeq_mul e d
      hlam hgam hℓ2_lam hℓ2_gam hT₁ hT₂ hv₁ hv₂ f g k l]

end CompleteTensorSynthesis

end TensorIteratedSystems

/-! ### 3. Sharp Repaired Tensor Dynamical Frame Characterization and Errata Disproofs -/

section DynamicalTensorFrame

section GeneralHilbertSpaces

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- **Sharp Repaired Dynamical Tensor Frame Characterization**: for complete complex Hilbert spaces
`H₁` and `H₂` with orthonormal bases `e : HilbertBasis ℕ ℂ H₁` and `d : HilbertBasis ℕ ℂ H₂`,
sequences `lam, gam : ℕ → ℂ` in `Metric.ball (0 : ℂ) 1` with `ℓ²(ℕ)` radial-defect sequences, and
bounded operators `T₁ : H₁ →L[ℂ] H₁` and `T₂ : H₂ →L[ℂ] H₂` satisfying `T₁ (e k) = lam k • e k` and
`T₂ (d l) = gam l • d l`, the pure-tensor dynamical orbit
`p ↦ HilbertTensor.tmul ℂ ((T₁ ^ p.1) (dynamicalGenerator e lam))`
`((T₂ ^ p.2) (dynamicalGenerator d gam))` is a Hilbert frame for `HilbertTensor ℂ H₁ H₂` if and
only if `IsTensorCarlesonSeq lam gam` holds. -/
theorem exists_isHilbertFrame_tmul_pow_dynamicalGenerator_iff
    (e : HilbertBasis ℕ ℂ H₁) (d : HilbertBasis ℕ ℂ H₂)
    {lam gam : ℕ → ℂ} {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂}
    (hlam : ∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) (hgam : ∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1)
    (hℓ2_lam : Memℓp (fun k : ℕ ↦ √(1 - ‖lam k‖ ^ 2)) 2)
    (hℓ2_gam : Memℓp (fun l : ℕ ↦ √(1 - ‖gam l‖ ^ 2)) 2)
    (hT₁ : ∀ k : ℕ, T₁ (e k) = lam k • e k) (hT₂ : ∀ l : ℕ, T₂ (d l) = gam l • d l) :
    (∃ A B : ℝ, IsHilbertFrame ℂ
      (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ
        ((T₁ ^ p.1) (dynamicalGenerator e lam))
        ((T₂ ^ p.2) (dynamicalGenerator d gam))) A B) ↔
      IsTensorCarlesonSeq lam gam := by
  have : Nontrivial H₁ := ⟨⟨e 0, 0, fun h ↦ by simpa [h] using e.orthonormal.1 0⟩⟩
  have : Nontrivial H₂ := ⟨⟨d 0, 0, fun h ↦ by simpa [h] using d.orthonormal.1 0⟩⟩
  rw [exists_isHilbertFrame_tmul_iff
      (u := fun n : ℕ ↦ (T₁ ^ n) (dynamicalGenerator e lam))
      (v := fun m : ℕ ↦ (T₂ ^ m) (dynamicalGenerator d gam)),
    exists_isHilbertFrame_pow_dynamicalGenerator_iff e hlam hℓ2_lam hT₁,
    exists_isHilbertFrame_pow_dynamicalGenerator_iff d hgam hℓ2_gam hT₂,
    isTensorCarlesonSeq_iff]

/-- Equivalence of the tensor dynamical frame property with a uniform positive lower bound on the
product of punctured single-variable pseudo-hyperbolic infinite products across `(n, m) : ℕ × ℕ`. -/
theorem exists_isHilbertFrame_tmul_pow_dynamicalGenerator_iff_prod_tprod
    (e : HilbertBasis ℕ ℂ H₁) (d : HilbertBasis ℕ ℂ H₂)
    {lam gam : ℕ → ℂ} {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂}
    (hlam : ∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) (hgam : ∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1)
    (hℓ2_lam : Memℓp (fun k : ℕ ↦ √(1 - ‖lam k‖ ^ 2)) 2)
    (hℓ2_gam : Memℓp (fun l : ℕ ↦ √(1 - ‖gam l‖ ^ 2)) 2)
    (hT₁ : ∀ k : ℕ, T₁ (e k) = lam k • e k) (hT₂ : ∀ l : ℕ, T₂ (d l) = gam l • d l) :
    (∃ A B : ℝ, IsHilbertFrame ℂ
      (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ
        ((T₁ ^ p.1) (dynamicalGenerator e lam))
        ((T₂ ^ p.2) (dynamicalGenerator d gam))) A B) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ n m : ℕ,
        (Multipliable fun k : {k : ℕ // k ≠ n} ↦ TauCeti.pseudoHyperbolicExpr (lam k.1) (lam n)) ∧
        (Multipliable fun l : {l : ℕ // l ≠ m} ↦ TauCeti.pseudoHyperbolicExpr (gam l.1) (gam m)) ∧
        δ ≤ (∏' k : {k : ℕ // k ≠ n}, TauCeti.pseudoHyperbolicExpr (lam k.1) (lam n)) *
          (∏' l : {l : ℕ // l ≠ m}, TauCeti.pseudoHyperbolicExpr (gam l.1) (gam m)) := by
  rw [exists_isHilbertFrame_tmul_pow_dynamicalGenerator_iff e d
      hlam hgam hℓ2_lam hℓ2_gam hT₁ hT₂,
    isTensorCarlesonSeq_iff_exists_prod_tprod_ge]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hlam, hgam, h⟩⟩

/-- Canonical diagonal-operator specialization of
`exists_isHilbertFrame_tmul_pow_dynamicalGenerator_iff` with
`T₁ = basisDiagonalCLM e (memℓp_infty_of_mem_ball_one hlam)` and
`T₂ = basisDiagonalCLM d (memℓp_infty_of_mem_ball_one hgam)`. -/
theorem exists_isHilbertFrame_tmul_pow_basisDiagonalCLM_iff
    (e : HilbertBasis ℕ ℂ H₁) (d : HilbertBasis ℕ ℂ H₂) {lam gam : ℕ → ℂ}
    (hlam : ∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) (hgam : ∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1)
    (hℓ2_lam : Memℓp (fun k : ℕ ↦ √(1 - ‖lam k‖ ^ 2)) 2)
    (hℓ2_gam : Memℓp (fun l : ℕ ↦ √(1 - ‖gam l‖ ^ 2)) 2) :
    (∃ A B : ℝ, IsHilbertFrame ℂ
      (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ
        (((basisDiagonalCLM e (memℓp_infty_of_mem_ball_one hlam)) ^ p.1)
          (dynamicalGenerator e lam))
        (((basisDiagonalCLM d (memℓp_infty_of_mem_ball_one hgam)) ^ p.2)
          (dynamicalGenerator d gam))) A B) ↔
      IsTensorCarlesonSeq lam gam :=
  exists_isHilbertFrame_tmul_pow_dynamicalGenerator_iff e d hlam hgam hℓ2_lam hℓ2_gam
    (basisDiagonalCLM_apply_basis e (memℓp_infty_of_mem_ball_one hlam))
    (basisDiagonalCLM_apply_basis d (memℓp_infty_of_mem_ball_one hgam))

end GeneralHilbertSpaces

/-- Specialization of `exists_isHilbertFrame_tmul_pow_basisDiagonalCLM_iff` to the canonical
orthonormal basis `stdLpBasis` of `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem exists_isHilbertFrame_tmul_pow_stdLpBasis_iff {lam gam : ℕ → ℂ}
    (hlam : ∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) (hgam : ∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1)
    (hℓ2_lam : Memℓp (fun k : ℕ ↦ √(1 - ‖lam k‖ ^ 2)) 2)
    (hℓ2_gam : Memℓp (fun l : ℕ ↦ √(1 - ‖gam l‖ ^ 2)) 2) :
    (∃ A B : ℝ, IsHilbertFrame ℂ
      (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ
        (((basisDiagonalCLM stdLpBasis (memℓp_infty_of_mem_ball_one hlam)) ^ p.1)
          (dynamicalGenerator stdLpBasis lam))
        (((basisDiagonalCLM stdLpBasis (memℓp_infty_of_mem_ball_one hgam)) ^ p.2)
          (dynamicalGenerator stdLpBasis gam))) A B) ↔
      IsTensorCarlesonSeq lam gam :=
  exists_isHilbertFrame_tmul_pow_basisDiagonalCLM_iff
    stdLpBasis stdLpBasis hlam hgam hℓ2_lam hℓ2_gam

/-- Disproof of the literal scalar-product dynamical frame characterization: on
`TauCeti.HardySpace` with `TauCeti.hardyBasis`, there exist sequences `lam, gam : ℕ → ℂ` in
`Metric.ball (0 : ℂ) 1` and bounded diagonal operators `T₁, T₂` satisfying all hypotheses of the
dynamical tensor frame theorem whose pure-tensor dynamical orbit forms a Hilbert frame for
`HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace`, while both `IsScalarProductCarlesonSeq` and
`IsRowPuncturedScalarCarlesonSeq` fail. -/
theorem exists_dynamical_tensor_frame_not_literal_carleson :
    ∃ (lam gam : ℕ → ℂ) (T₁ T₂ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace),
      (∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) ∧ (∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1) ∧
      Memℓp (fun k : ℕ ↦ √(1 - ‖lam k‖ ^ 2)) 2 ∧ Memℓp (fun l : ℕ ↦ √(1 - ‖gam l‖ ^ 2)) 2 ∧
      (∀ k : ℕ, T₁ (TauCeti.hardyBasis k) = lam k • TauCeti.hardyBasis k) ∧
      (∀ l : ℕ, T₂ (TauCeti.hardyBasis l) = gam l • TauCeti.hardyBasis l) ∧
      (∃ A B : ℝ, IsHilbertFrame ℂ
        (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ
          ((T₁ ^ p.1) (dynamicalGenerator TauCeti.hardyBasis lam))
          ((T₂ ^ p.2) (dynamicalGenerator TauCeti.hardyBasis gam))) A B) ∧
      ¬ IsScalarProductCarlesonSeq lam gam ∧ ¬ IsRowPuncturedScalarCarlesonSeq lam gam := by
  have hdyad := Complex.isUniformlySeparatedSeq_dyadicBlaschkeSeq
  have hball := (Complex.isUniformlySeparatedSeq_iff.mp hdyad).1
  have hℓ2 := TauCeti.HardySpace.memℓp_sqrt_one_sub_norm_sq_of_isUniformlySeparatedSeq hdyad
  let T := basisDiagonalCLM TauCeti.hardyBasis (memℓp_infty_of_mem_ball_one hball)
  have hT := basisDiagonalCLM_apply_basis TauCeti.hardyBasis (memℓp_infty_of_mem_ball_one hball)
  exact ⟨Complex.dyadicBlaschkeSeq, Complex.dyadicBlaschkeSeq, T, T, hball, hball, hℓ2, hℓ2,
    hT, hT,
    (exists_isHilbertFrame_tmul_pow_dynamicalGenerator_iff
      TauCeti.hardyBasis TauCeti.hardyBasis hball hball hℓ2 hℓ2 hT hT).mpr ⟨hdyad, hdyad⟩,
    not_isScalarProductCarlesonSeq _ _, not_isRowPuncturedScalarCarlesonSeq _ _⟩

/-- Direct refutation of both literal scalar-product biconditionals (`IsScalarProductCarlesonSeq`
and `IsRowPuncturedScalarCarlesonSeq`) on `TauCeti.HardySpace` for `Complex.dyadicBlaschkeSeq`. -/
theorem not_literal_theorem5_iff :
    ∃ T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace,
      (∀ k : ℕ, Complex.dyadicBlaschkeSeq k ∈ ball (0 : ℂ) 1) ∧
      Memℓp (fun k : ℕ ↦ √(1 - ‖Complex.dyadicBlaschkeSeq k‖ ^ 2)) 2 ∧
      (∀ k : ℕ, T (TauCeti.hardyBasis k) =
        Complex.dyadicBlaschkeSeq k • TauCeti.hardyBasis k) ∧
      ¬ ((∃ A B : ℝ, IsHilbertFrame ℂ
            (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ
              ((T ^ p.1) (dynamicalGenerator TauCeti.hardyBasis Complex.dyadicBlaschkeSeq))
              ((T ^ p.2) (dynamicalGenerator TauCeti.hardyBasis Complex.dyadicBlaschkeSeq))) A B) ↔
          IsScalarProductCarlesonSeq Complex.dyadicBlaschkeSeq Complex.dyadicBlaschkeSeq) ∧
      ¬ ((∃ A B : ℝ, IsHilbertFrame ℂ
            (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ
              ((T ^ p.1) (dynamicalGenerator TauCeti.hardyBasis Complex.dyadicBlaschkeSeq))
              ((T ^ p.2) (dynamicalGenerator TauCeti.hardyBasis Complex.dyadicBlaschkeSeq))) A B) ↔
          IsRowPuncturedScalarCarlesonSeq Complex.dyadicBlaschkeSeq Complex.dyadicBlaschkeSeq) := by
  have hdyad := Complex.isUniformlySeparatedSeq_dyadicBlaschkeSeq
  have hball := (Complex.isUniformlySeparatedSeq_iff.mp hdyad).1
  have hℓ2 := TauCeti.HardySpace.memℓp_sqrt_one_sub_norm_sq_of_isUniformlySeparatedSeq hdyad
  let T := basisDiagonalCLM TauCeti.hardyBasis (memℓp_infty_of_mem_ball_one hball)
  have hT := basisDiagonalCLM_apply_basis TauCeti.hardyBasis (memℓp_infty_of_mem_ball_one hball)
  have hframe := (exists_isHilbertFrame_tmul_pow_dynamicalGenerator_iff
    TauCeti.hardyBasis TauCeti.hardyBasis hball hball hℓ2 hℓ2 hT hT).mpr ⟨hdyad, hdyad⟩
  exact ⟨T, hball, hℓ2, hT,
    fun hiff ↦ not_isScalarProductCarlesonSeq _ _ (hiff.mp hframe),
    fun hiff ↦ not_isRowPuncturedScalarCarlesonSeq _ _ (hiff.mp hframe)⟩

end DynamicalTensorFrame

/-! ### 4. Joint Intended-Domain Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma expRadialSeq_props {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    let z : ℕ → ℂ := fun k ↦ ((1 - q ^ (k + 1) : ℝ) : ℂ)
    (∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) ∧ Function.Injective z ∧
      ∀ k : ℕ, (1 - ‖z (k + 1)‖) / (1 - ‖z k‖) ≤ q := by
  intro z
  have hpow_pos : ∀ k : ℕ, 0 < q ^ (k + 1) := fun k ↦ pow_pos hq.1 (k + 1)
  have hpow_lt : ∀ k : ℕ, q ^ (k + 1) < 1 := fun k ↦
    pow_lt_one₀ hq.1.le hq.2 (Nat.succ_ne_zero k)
  have hnorm : ∀ k : ℕ, ‖z k‖ = 1 - q ^ (k + 1) := fun k ↦
    Complex.norm_of_nonneg (sub_pos.mpr (hpow_lt k)).le
  have hmono : StrictMono (fun k : ℕ ↦ 1 - q ^ (k + 1)) := strictMono_nat_of_lt_succ fun k ↦
    sub_lt_sub_left (pow_lt_pow_right_of_lt_one₀ hq.1 hq.2 (Nat.lt_succ_self (k + 1))) 1
  refine ⟨fun k ↦ ?_, fun _ _ h ↦ hmono.injective (Complex.ofReal_injective h), fun k ↦ ?_⟩
  · rw [mem_ball_zero_iff, hnorm k]; linarith [hpow_pos k]
  · rw [hnorm (k + 1), hnorm k]
    have h1 : 1 - (1 - q ^ (k + 2)) = q * q ^ (k + 1) := by rw [pow_succ']; ring
    have h2 : 1 - (1 - q ^ (k + 1)) = q ^ (k + 1) := by ring
    rw [h1, h2, mul_div_cancel_right₀ q (hpow_pos k).ne']

/-- Joint infinite-dimensional intended-domain non-vacuity witness on
`HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace` for the distinct positive strictly
increasing radial sequences `lam k = 1 - (1 / 2) ^ (k + 1)` and `gam l = 1 - (1 / 3) ^ (l + 1)`,
simultaneously verifying infinite-dimensionality, disc membership, pair injectivity, disjoint
ranges, exponential radial separation, `IsTensorCarlesonSeq`, surjectivity of
`tensorWeightedEvalCLM`, `ℓ²(ℕ)` defect summability, and the dynamical tensor Hilbert frame
property along `TauCeti.hardyBasis`. -/
theorem hardyTensor_joint_dynamical_sampling_nonvacuity :
    let lam : ℕ → ℂ := fun k ↦ ((1 - (1 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ)
    let gam : ℕ → ℂ := fun l ↦ ((1 - (1 / 3 : ℝ) ^ (l + 1) : ℝ) : ℂ)
    ¬ FiniteDimensional ℂ (HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace) ∧
      (∃ (hlam : ∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) (hgam : ∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1)
          (hcarl : IsTensorCarlesonSeq lam gam),
        Function.Injective (fun p : ℕ × ℕ ↦ (lam p.1, gam p.2)) ∧
        Disjoint (Set.range lam) (Set.range gam) ∧
        (∀ k : ℕ, (1 - ‖lam (k + 1)‖) / (1 - ‖lam k‖) ≤ 1 / 2) ∧
        (∀ l : ℕ, (1 - ‖gam (l + 1)‖) / (1 - ‖gam l‖) ≤ 1 / 3) ∧
        Function.Surjective (tensorWeightedEvalCLM hcarl) ∧
        Memℓp (fun k : ℕ ↦ √(1 - ‖lam k‖ ^ 2)) 2 ∧ Memℓp (fun l : ℕ ↦ √(1 - ‖gam l‖ ^ 2)) 2 ∧
        ∃ A B : ℝ, IsHilbertFrame ℂ
          (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ
            (((basisDiagonalCLM TauCeti.hardyBasis (memℓp_infty_of_mem_ball_one hlam)) ^ p.1)
              (dynamicalGenerator TauCeti.hardyBasis lam))
            (((basisDiagonalCLM TauCeti.hardyBasis (memℓp_infty_of_mem_ball_one hgam)) ^ p.2)
              (dynamicalGenerator TauCeti.hardyBasis gam))) A B) := by
  intro lam gam
  have hinf : ¬ FiniteDimensional ℂ (HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace) :=
    fun _ ↦ by
      have : Finite (ℕ × ℕ) := Cardinal.lt_aleph0_iff_finite.mp
        hardyTensorBasis.orthonormal.linearIndependent.lt_aleph0_of_finiteDimensional
      exact _root_.not_finite (ℕ × ℕ)
  have hc₁ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hc₂ : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hlam, hinj₁, hrat₁⟩ := expRadialSeq_props hc₁
  obtain ⟨hgam, hinj₂, hrat₂⟩ := expRadialSeq_props hc₂
  have hcarl := isTensorCarlesonSeq_of_one_sub_norm_succ_div_le hlam hgam hc₁ hc₂ hrat₁ hrat₂
  have hℓ2_lam := TauCeti.HardySpace.memℓp_sqrt_one_sub_norm_sq_of_isUniformlySeparatedSeq hcarl.1
  have hℓ2_gam := TauCeti.HardySpace.memℓp_sqrt_one_sub_norm_sq_of_isUniformlySeparatedSeq hcarl.2
  have hdisj : Disjoint (Set.range lam) (Set.range gam) := by
    rw [Set.disjoint_left]; rintro _ ⟨k, rfl⟩ ⟨l, hkl⟩
    have heq : (1 / 2 : ℝ) ^ (k + 1) = (1 / 3 : ℝ) ^ (l + 1) := by
      linarith [Complex.ofReal_injective hkl]
    have hreal : ((3 ^ (l + 1) : ℕ) : ℝ) = ((2 ^ (k + 1) : ℕ) : ℝ) := by
      push_cast; rw [one_div_pow, one_div_pow, one_div, one_div, inv_inj] at heq; exact heq.symm
    have hnat : 3 ^ (l + 1) = 2 ^ (k + 1) := Nat.cast_inj.mp hreal
    have hodd : ∀ n : ℕ, 3 ^ n % 2 = 1 := fun n ↦ by
      induction n with | zero => rfl | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
    have heven : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
    have hmod := congrArg (· % 2) hnat
    rw [hodd (l + 1), heven] at hmod; exact one_ne_zero hmod
  exact ⟨hinf, hlam, hgam, hcarl, injective_prod_of_injective hinj₁ hinj₂, hdisj, hrat₁, hrat₂,
    surjective_tensorWeightedEvalCLM hcarl, hℓ2_lam, hℓ2_gam,
    (exists_isHilbertFrame_tmul_pow_basisDiagonalCLM_iff
      TauCeti.hardyBasis TauCeti.hardyBasis hlam hgam hℓ2_lam hℓ2_gam).mpr hcarl⟩

/-- Hypothesis-sharpness witness on `TauCeti.HardySpace`: pairing `lam = dupZeroDyadicSeq` with
`gam = Complex.dyadicBlaschkeSeq` satisfies all operator and `ℓ²(ℕ)` defect hypotheses of the
dynamical tensor frame theorem and yields a pure-tensor dynamical orbit that IS a Bessel family in
`HilbertTensor ℂ TauCeti.HardySpace TauCeti.HardySpace`, yet fails `IsTensorCarlesonSeq lam gam` and
fails to form a Hilbert frame. -/
theorem bessel_and_not_isHilbertFrame_tmul_pow_dupZeroDyadicSeq :
    let lam : ℕ → ℂ := dupZeroDyadicSeq
    let gam : ℕ → ℂ := Complex.dyadicBlaschkeSeq
    ∃ (T₁ T₂ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace),
      (∀ k : ℕ, lam k ∈ ball (0 : ℂ) 1) ∧ (∀ l : ℕ, gam l ∈ ball (0 : ℂ) 1) ∧
      Memℓp (fun k : ℕ ↦ √(1 - ‖lam k‖ ^ 2)) 2 ∧ Memℓp (fun l : ℕ ↦ √(1 - ‖gam l‖ ^ 2)) 2 ∧
      (∀ k : ℕ, T₁ (TauCeti.hardyBasis k) = lam k • TauCeti.hardyBasis k) ∧
      (∀ l : ℕ, T₂ (TauCeti.hardyBasis l) = gam l • TauCeti.hardyBasis l) ∧
      (∃ B : ℝ, IsBesselFamily ℂ
        (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ
          ((T₁ ^ p.1) (dynamicalGenerator TauCeti.hardyBasis lam))
          ((T₂ ^ p.2) (dynamicalGenerator TauCeti.hardyBasis gam))) B) ∧
      ¬ IsTensorCarlesonSeq lam gam ∧
      ¬ ∃ A B : ℝ, IsHilbertFrame ℂ
        (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ
          ((T₁ ^ p.1) (dynamicalGenerator TauCeti.hardyBasis lam))
          ((T₂ ^ p.2) (dynamicalGenerator TauCeti.hardyBasis gam))) A B := by
  intro lam gam
  obtain ⟨hlam, hc_lam, hℓ2_lam, _, _, hnot_riesz, _⟩ :=
    dupZeroDyadicSeq_bessel_and_not_dynamical_frame
  have hdyad := Complex.isUniformlySeparatedSeq_dyadicBlaschkeSeq
  have hgam := (Complex.isUniformlySeparatedSeq_iff.mp hdyad).1
  have hℓ2_gam := TauCeti.HardySpace.memℓp_sqrt_one_sub_norm_sq_of_isUniformlySeparatedSeq hdyad
  let T₁ := basisDiagonalCLM TauCeti.hardyBasis (memℓp_infty_of_mem_ball_one hlam)
  let T₂ := basisDiagonalCLM TauCeti.hardyBasis (memℓp_infty_of_mem_ball_one hgam)
  have hT₁ := basisDiagonalCLM_apply_basis TauCeti.hardyBasis (memℓp_infty_of_mem_ball_one hlam)
  have hT₂ := basisDiagonalCLM_apply_basis TauCeti.hardyBasis (memℓp_infty_of_mem_ball_one hgam)
  obtain ⟨B₁, hb₁⟩ :=
    exists_isBesselFamily_pow_dynamicalGenerator_of_isCarlesonSeq TauCeti.hardyBasis hlam hc_lam hT₁
  obtain ⟨A₂, B₂, hf₂⟩ := (exists_isHilbertFrame_pow_dynamicalGenerator_iff
    TauCeti.hardyBasis hgam hℓ2_gam hT₂).mpr hdyad
  have hnot_tc : ¬ IsTensorCarlesonSeq lam gam := fun h ↦
    hnot_riesz ((TauCeti.HardySpace.isRieszSequence_normalize_reproducingKernel_iff hlam).mpr h.1)
  exact ⟨T₁, T₂, hlam, hgam, hℓ2_lam, hℓ2_gam, hT₁, hT₂,
    ⟨B₁ * B₂, hb₁.tmul hf₂.isBesselFamily⟩, hnot_tc,
    fun hframe ↦ hnot_tc ((exists_isHilbertFrame_tmul_pow_dynamicalGenerator_iff
      TauCeti.hardyBasis TauCeti.hardyBasis hlam hgam hℓ2_lam hℓ2_gam hT₁ hT₂).mp hframe)⟩

end Witnesses

end Papers.arxiv_2308_11330
