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

public import PaperLib.Analysis.SeipSamplingInterpolation.TensorFrame

/-!
# Iterative Representation of Sequences in Completed Hilbert Tensor Products

For complex inner product and Hilbert spaces `H₁` and `H₂`, this module formalizes operator-orbit
representations `((T₁ ^ n) (spanElem f 0) : H₁) = f n` and `((T₂ ^ n) (spanElem g 0) : H₂) = g n`
on `spanSeq f` and `spanSeq g`, the decoupling between Hilbert frame bounds and boundedness of
`TensorProduct.map T₁ T₂`, the pure-tensor synthesis operator on its exact convergence domain,
right-shift invariance of its domain and kernel, boundedness of consecutive pure-tensor norm
ratios, the finite-sequence synthesis criterion for boundedness of `TensorProduct.map T₁ T₂`, and
infinite-dimensional `ℓ²(ℕ, ℂ)` non-vacuity witnesses.

## Main declarations

- Iterative tensor representation & unilateral shift (`Papers.arxiv_2308_11330`):
  `spanSeq`, `spanElem`, `pow_spanElem_zero_eq_iff`, `continuous_map_iff_exists_bound`,
  `seqRightShift`, `pairRightShift`, `basisShiftIsometry`, `basisShift`, `basisShift_apply_basis`,
  `isometry_basisShift`, `isometry_mapL_basisShift`.
- Exponentially rescaled sequences (`Papers.arxiv_2308_11330`):
  `rescaledSeq`, `spanSeq_rescaledSeq`, `spanSeqRescaledEquiv`, `rescaledSpanElem`, `rescaledEnd`,
  `pow_two_smul_rescaledSpanElem_zero`, `pow_rescaledEnd_spanElem_zero`, `tmul_rescaledSeq_succ`,
  `ofReal_sixteen_mul_le_tsum_rescaledSeq`, `ofReal_mul_le_tsum_rescaledSeq`,
  `not_exists_isBesselFamily_tmul_rescaledSeq_prod`,
  `not_exists_isBesselFamily_tmul_rescaledSeq_diag`, `continuous_map_two_smul_iff`,
  `continuous_map_rescaledEnd_iff`.
- Adjacent orthonormal basis sums (`Papers.arxiv_2308_11330`):
  `adjacentBasisSum`, `linearIndependent_adjacentBasisSum`,
  `linearIndependent_tmul_adjacentBasisSum_prod`, `linearIndependent_tmul_adjacentBasisSum_diag`,
  `dense_span_adjacentBasisSum`, `dense_span_tmul_adjacentBasisSum`,
  `isBesselFamily_adjacentBasisSum`, `isBesselFamily_tmul_adjacentBasisSum`,
  `isBesselFamily_tmul_adjacentBasisSum_diag`, `not_exists_isHilbertFrame_adjacentBasisSum`,
  `not_exists_isHilbertFrame_tmul_adjacentBasisSum`,
  `not_exists_isHilbertFrame_tmul_adjacentBasisSum_diag`, `adjacentSpanShift`,
  `pow_adjacentSpanShift_spanElem_zero`, `isometry_map_adjacentSpanShift`,
  `norm_tmul_basisShift_sum_adjacentBasisSum_sq`.
- Tensor synthesis operator & shift criteria (`Papers.arxiv_2308_11330`):
  `partialTensorSynthesis`, `HasTensorSynthesis`, `tensorSynthesisDomain`, `tensorSynthesis`,
  `tensorSynthesisKernel`, `hasTensorSynthesis_finsupp`, `tensorSynthesis_finsupp`,
  `tensorSynthesis_pairRightShift_finsupp`, `pairRightShift_mem_tensorSynthesisDomain`,
  `pairRightShift_mem_tensorSynthesisKernel`, `memℓp_infty_norm_tmul_succ_div`,
  `norm_tensorSynthesis_pairRightShift_le`, `continuous_map_iff_finsupp_tmul_bound`,
  `continuous_map_iff_tensorSynthesis_pairRightShift_bound`,
  `rescaledSeq_stdLpBasis_nonvacuity`, `tensorSynthesis_stdLpBasis_nonvacuity`.

## Source correspondence

From `main.tex` (Section 2, lines 109–212):

- `main.tex:109-111, 153-155`: `spanSeq`, `spanElem`, `pow_spanElem_zero_eq_iff`,
  `continuous_map_iff_exists_bound`.
- `main.tex:112-123` (Example 1): `rescaledSeq`, `spanSeq_rescaledSeq`, `rescaledSpanElem`,
  `rescaledEnd`, `pow_two_smul_rescaledSpanElem_zero`, `pow_rescaledEnd_spanElem_zero`,
  `tmul_rescaledSeq_succ`, `ofReal_sixteen_mul_le_tsum_rescaledSeq`,
  `ofReal_mul_le_tsum_rescaledSeq`, `not_exists_isBesselFamily_tmul_rescaledSeq_prod`,
  `not_exists_isBesselFamily_tmul_rescaledSeq_diag`, `continuous_map_two_smul_iff`,
  `continuous_map_rescaledEnd_iff`, `rescaledSeq_stdLpBasis_nonvacuity`.
- `main.tex:130-143` (Example 2): `adjacentBasisSum`, `linearIndependent_adjacentBasisSum`,
  `linearIndependent_tmul_adjacentBasisSum_prod`, `linearIndependent_tmul_adjacentBasisSum_diag`,
  `dense_span_adjacentBasisSum`, `dense_span_tmul_adjacentBasisSum`,
  `isBesselFamily_adjacentBasisSum`, `isBesselFamily_tmul_adjacentBasisSum`,
  `isBesselFamily_tmul_adjacentBasisSum_diag`, `not_exists_isHilbertFrame_adjacentBasisSum`,
  `not_exists_isHilbertFrame_tmul_adjacentBasisSum`,
  `not_exists_isHilbertFrame_tmul_adjacentBasisSum_diag`, `basisShift`, `isometry_basisShift`,
  `isometry_mapL_basisShift`, `adjacentSpanShift`, `pow_adjacentSpanShift_spanElem_zero`,
  `isometry_map_adjacentSpanShift`, `norm_tmul_basisShift_sum_adjacentBasisSum_sq`.
- `main.tex:145-212` (synthesis operator `V` and Theorem 2(1)–(2)): `partialTensorSynthesis`,
  `HasTensorSynthesis`, `tensorSynthesisDomain`, `tensorSynthesis`, `tensorSynthesisKernel`,
  `seqRightShift`, `pairRightShift`, `pairRightShift_mem_tensorSynthesisDomain`,
  `pairRightShift_mem_tensorSynthesisKernel`, `memℓp_infty_norm_tmul_succ_div`,
  `norm_tensorSynthesis_pairRightShift_le`, `continuous_map_iff_finsupp_tmul_bound`,
  `continuous_map_iff_tensorSynthesis_pairRightShift_bound`,
  `tensorSynthesis_stdLpBasis_nonvacuity`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap UniformSpace InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate TensorProduct lp

namespace Papers.arxiv_2308_11330

/-! ### 1. Span Submodules, Iterative Representations, and Unilateral Basis Shifts -/

section IterativeSetup

variable {H H₁ H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- The `ℂ`-linear span of the range of a sequence `f : ℕ → H`. -/
def spanSeq (f : ℕ → H) : Submodule ℂ H := Submodule.span ℂ (Set.range f)
/-- Definitional equation for `spanSeq`. -/
theorem spanSeq_def (f : ℕ → H) : spanSeq f = Submodule.span ℂ (Set.range f) := by rfl

/-- The `n`-th term of `f : ℕ → H` viewed as an element of `spanSeq f`. -/
def spanElem (f : ℕ → H) (n : ℕ) : spanSeq f := ⟨f n, Submodule.subset_span ⟨n, rfl⟩⟩
/-- Definitional equation for `spanElem`. -/
theorem spanElem_def (f : ℕ → H) (n : ℕ) :
    spanElem f n = ⟨f n, by rw [spanSeq_def]; exact Submodule.subset_span ⟨n, rfl⟩⟩ := by
  ext; rfl

@[simp, grind =] theorem coe_spanElem (f : ℕ → H) (n : ℕ) : (spanElem f n : H) = f n := by rfl
/-- The norm of `spanElem f n` in `spanSeq f` equals the ambient norm `‖f n‖`. -/
@[grind =] theorem norm_spanElem (f : ℕ → H) (n : ℕ) : ‖spanElem f n‖ = ‖f n‖ := by rfl

/-- A linear endomorphism `T` of `spanSeq f` generates `f` as the orbit of `spanElem f 0` if and
only if `T` shifts `spanElem f n` to `spanElem f (n + 1)` for every `n : ℕ`. -/
theorem pow_spanElem_zero_eq_iff {f : ℕ → H} {T : Module.End ℂ (spanSeq f)} :
    (∀ n : ℕ, ((T ^ n) (spanElem f 0) : H) = f n) ↔
      ∀ n : ℕ, T (spanElem f n) = spanElem f (n + 1) := by
  refine ⟨fun h n ↦ ?_, fun h n ↦ ?_⟩
  · have hn : (T ^ n) (spanElem f 0) = spanElem f n := Subtype.ext (h n)
    have hn1 : (T ^ (n + 1)) (spanElem f 0) = spanElem f (n + 1) := Subtype.ext (h (n + 1))
    rw [← hn, ← hn1, pow_succ', mul_apply_eq_comp]
  · suffices hsub : (T ^ n) (spanElem f 0) = spanElem f n from congrArg Subtype.val hsub
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, h k]

/-- One-step shift property `T (spanElem f n) = spanElem f (n + 1)` from an orbit representation. -/
theorem apply_spanElem_of_pow_zero {f : ℕ → H} {T : Module.End ℂ (spanSeq f)}
    (hT : ∀ n : ℕ, ((T ^ n) (spanElem f 0) : H) = f n) (n : ℕ) :
    T (spanElem f n) = spanElem f (n + 1) :=
  pow_spanElem_zero_eq_iff.mp hT n

/-- Ambient coercion of `T (spanElem f n)` under an orbit representation. -/
theorem coe_apply_spanElem_of_pow_zero {f : ℕ → H} {T : Module.End ℂ (spanSeq f)}
    (hT : ∀ n : ℕ, ((T ^ n) (spanElem f 0) : H) = f n) (n : ℕ) :
    (T (spanElem f n) : H) = f (n + 1) := by
  rw [apply_spanElem_of_pow_zero hT, coe_spanElem]

/-- Continuity of `TensorProduct.map T₁ T₂` on `(spanSeq f) ⊗[ℂ] (spanSeq g)` is equivalent to
the existence of a nonnegative norm bound `C` on all algebraic tensors. -/
@[simp, grind =] theorem continuous_map_iff_exists_bound {f : ℕ → H₁} {g : ℕ → H₂}
    (T₁ : Module.End ℂ (spanSeq f)) (T₂ : Module.End ℂ (spanSeq g)) :
    Continuous (TensorProduct.map T₁ T₂) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : (spanSeq f) ⊗[ℂ] (spanSeq g),
        ‖TensorProduct.map T₁ T₂ u‖ ≤ C * ‖u‖ := by
  let : NormedSpace ℂ ((spanSeq f) ⊗[ℂ] (spanSeq g)) := InnerProductSpace.toNormedSpace
  refine ⟨fun hcont ↦ ?_, fun ⟨C, _, hC⟩ ↦
    AddMonoidHomClass.continuous_of_bound (TensorProduct.map T₁ T₂) C hC⟩
  obtain ⟨C, hC_pos, hC⟩ :=
    SemilinearMapClass.bound_of_continuous (σ₁₂ := RingHom.id ℂ) (TensorProduct.map T₁ T₂) hcont
  exact ⟨C, hC_pos.le, hC⟩

/-- Right shift `(c₀, c₁, c₂, …) ↦ (0, c₀, c₁, …)` on scalar sequences `ℕ → ℂ`. -/
def seqRightShift (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => c k

/-- Definitional equation for `seqRightShift`. -/
theorem seqRightShift_def (c : ℕ → ℂ) (n : ℕ) :
    seqRightShift c n = match n with | 0 => 0 | k + 1 => c k := by cases n <;> rfl

@[simp, grind =] theorem seqRightShift_zero (c : ℕ → ℂ) : seqRightShift c 0 = 0 := by rfl
@[simp, grind =] theorem seqRightShift_succ (c : ℕ → ℂ) (k : ℕ) :
    seqRightShift c (k + 1) = c k := by rfl

/-- Coordinatewise right shift `(c, d) ↦ (seqRightShift c, seqRightShift d)` on sequence pairs. -/
def pairRightShift (p : (ℕ → ℂ) × (ℕ → ℂ)) : (ℕ → ℂ) × (ℕ → ℂ) :=
  (seqRightShift p.1, seqRightShift p.2)

/-- Definitional equation for `pairRightShift`. -/
theorem pairRightShift_def (p : (ℕ → ℂ) × (ℕ → ℂ)) :
    pairRightShift p = (seqRightShift p.1, seqRightShift p.2) := by rfl

@[simp, grind =] theorem pairRightShift_fst (p : (ℕ → ℂ) × (ℕ → ℂ)) :
    (pairRightShift p).1 = seqRightShift p.1 := by rfl
@[simp, grind =] theorem pairRightShift_snd (p : (ℕ → ℂ) × (ℕ → ℂ)) :
    (pairRightShift p).2 = seqRightShift p.2 := by rfl

private lemma hasSum_norm_seqRightShift_sq (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun n : ℕ ↦ ‖seqRightShift (c : ℕ → ℂ) n‖ ^ 2) (‖c‖ ^ 2) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hc : HasSum (fun k : ℕ ↦ ‖(c : ℕ → ℂ) k‖ ^ 2) (‖c‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using lp.hasSum_norm (p := 2) (by rw [h2]; positivity) c
  rw [← hasSum_nat_add_iff' 1]; simpa using hc

private lemma seqRightShift_add (c₁ c₂ : ℕ → ℂ) :
    seqRightShift (c₁ + c₂) = seqRightShift c₁ + seqRightShift c₂ := by
  ext (_ | _) <;> simp

private lemma seqRightShift_smul (a : ℂ) (c : ℕ → ℂ) :
    seqRightShift (a • c) = a • seqRightShift c := by
  ext (_ | _) <;> simp

/-- Unilateral right-shift linear isometry on `ℓ²(ℕ, ℂ)`. -/
def lpRightShift : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun c := ⟨seqRightShift c, by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    exact memℓp_gen (by simpa [h2, Real.rpow_two] using (hasSum_norm_seqRightShift_sq c).summable)⟩
  map_add' c₁ c₂ :=
    lp.ext ((congrArg seqRightShift (lp.coeFn_add c₁ c₂)).trans (seqRightShift_add c₁ c₂))
  map_smul' a c :=
    lp.ext ((congrArg seqRightShift (lp.coeFn_smul a c)).trans (seqRightShift_smul a c))
  norm_map' c := by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    let sc : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨seqRightShift c, memℓp_gen (by
      simpa [h2, Real.rpow_two] using (hasSum_norm_seqRightShift_sq c).summable)⟩
    have hsc : HasSum (fun n : ℕ ↦ ‖(sc : ℕ → ℂ) n‖ ^ 2) (‖sc‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using lp.hasSum_norm (p := 2) (by rw [h2]; positivity) sc
    exact (sq_eq_sq₀ (norm_nonneg sc) (norm_nonneg c)).mp
      (hsc.unique (hasSum_norm_seqRightShift_sq c))

/-- Unilateral right-shift linear isometry along `e : HilbertBasis ℕ ℂ H`, sending `e k` to
`e (k + 1)`. -/
def basisShiftIsometry (e : HilbertBasis ℕ ℂ H) : H →ₗᵢ[ℂ] H :=
  e.repr.symm.toLinearIsometry.comp (lpRightShift.comp e.repr.toLinearIsometry)

/-- Definitional equation for `basisShiftIsometry`. -/
theorem basisShiftIsometry_def (e : HilbertBasis ℕ ℂ H) :
    basisShiftIsometry e =
      e.repr.symm.toLinearIsometry.comp (lpRightShift.comp e.repr.toLinearIsometry) := by rfl

/-- Continuous linear unilateral shift along `e : HilbertBasis ℕ ℂ H`, sending `e k` to
`e (k + 1)`. -/
def basisShift (e : HilbertBasis ℕ ℂ H) : H →L[ℂ] H :=
  (basisShiftIsometry e).toContinuousLinearMap

/-- Definitional equation for `basisShift`. -/
theorem basisShift_def (e : HilbertBasis ℕ ℂ H) :
    basisShift e = (basisShiftIsometry e).toContinuousLinearMap := by rfl

@[simp, grind =] theorem basisShift_apply_basis (e : HilbertBasis ℕ ℂ H) (k : ℕ) :
    basisShift e (e k) = e (k + 1) := by
  change e.repr.symm (lpRightShift (e.repr (e k))) = e (k + 1)
  have hsingle : lpRightShift (e.repr (e k)) = lp.single 2 (k + 1) (1 : ℂ) := by
    rw [e.repr_self]
    apply lp.ext; funext n
    cases n with
    | zero =>
      change (0 : ℂ) = (lp.single 2 (k + 1) (1 : ℂ) : ℕ → ℂ) 0
      simp [lp.single_apply]
    | succ m =>
      change (lp.single 2 k (1 : ℂ) : ℕ → ℂ) m = (lp.single 2 (k + 1) (1 : ℂ) : ℕ → ℂ) (m + 1)
      simp [lp.single_apply, Pi.single_apply]
  rw [hsingle, e.repr_symm_single]

@[simp, grind =] theorem basisShift_pow_apply_basis (e : HilbertBasis ℕ ℂ H) (n k : ℕ) :
    (basisShift e ^ n) (e k) = e (k + n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, basisShift_apply_basis, Nat.add_assoc]

/-- The unilateral shift `basisShift e` is a global metric isometry on `H`. -/
theorem isometry_basisShift (e : HilbertBasis ℕ ℂ H) : Isometry (basisShift e) :=
  (basisShiftIsometry e).isometry

@[simp, grind =] theorem norm_basisShift_apply (e : HilbertBasis ℕ ℂ H) (x : H) :
    ‖basisShift e x‖ = ‖x‖ :=
  (basisShiftIsometry e).norm_map x

/-- The completed tensor product `HilbertTensor.mapL (basisShift e) (basisShift d)` of two
unilateral basis shifts is a global metric isometry on `HilbertTensor ℂ H₁ H₂`. -/
theorem isometry_mapL_basisShift (e : HilbertBasis ℕ ℂ H₁) (d : HilbertBasis ℕ ℂ H₂) :
    Isometry (HilbertTensor.mapL (basisShift e) (basisShift d)) := by
  let iso : HilbertTensor ℂ H₁ H₂ →ₗᵢ[ℂ] HilbertTensor ℂ H₁ H₂ :=
    (TensorProduct.mapIsometry (basisShiftIsometry e) (basisShiftIsometry d)).completion
  have heq : HilbertTensor.mapL (basisShift e) (basisShift d) = iso.toContinuousLinearMap :=
    HilbertTensor.hom_ext fun x y ↦ by
      rw [HilbertTensor.mapL_tmul, HilbertTensor.tmul_def, HilbertTensor.tmul_def,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.completion_apply_coe]
      rfl
  rw [heq]; exact iso.isometry

@[simp, grind =] theorem norm_mapL_basisShift_apply (e : HilbertBasis ℕ ℂ H₁)
    (d : HilbertBasis ℕ ℂ H₂) (z : HilbertTensor ℂ H₁ H₂) :
    ‖HilbertTensor.mapL (basisShift e) (basisShift d) z‖ = ‖z‖ := by
  simpa using (isometry_mapL_basisShift e d).dist_eq z 0

private lemma map_mem_spanSeq_of_shift {f : ℕ → H} (L : H →L[ℂ] H)
    (hL : ∀ k : ℕ, L (f k) = f (k + 1)) {x : H} (hx : x ∈ spanSeq f) : L x ∈ spanSeq f := by
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun y z _ _ hy hz ↦ by rw [map_add]; exact Submodule.add_mem _ hy hz)
    (fun c y _ hy ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hy) hx
  obtain ⟨k, rfl⟩ := hy
  rw [hL k]; exact (spanElem f (k + 1)).2

end IterativeSetup

/-! ### 2. Exponentially Rescaled Tensor Sequences -/

section RescaledSequences

variable {H H₁ H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private lemma isBesselFamily_norm_sq_le {ι : Type*} {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily ℂ v B) (i : ι) : ‖v i‖ ^ 2 ≤ B := by
  rcases eq_or_ne (v i) 0 with h0 | hne
  · simp [h0, hv.nonneg]
  · have hpos : 0 < ‖v i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hle : (‖v i‖ ^ 2) ^ 2 ≤ B * ‖v i‖ ^ 2 := by
      calc (‖v i‖ ^ 2) ^ 2 = ‖⟪v i, v i⟫_ℂ‖ ^ 2 := by simp [inner_self_eq_norm_sq_to_K]
        _ ≤ ∑' j : ι, ‖⟪v j, v i⟫_ℂ‖ ^ 2 := (hv.summable (v i)).le_tsum i fun _ _ ↦ sq_nonneg _
        _ ≤ B * ‖v i‖ ^ 2 := hv.tsum_le (v i)
    nlinarith

private lemma isBesselFamily_comp_injective {ι₁ ι₂ : Type*} {v : ι₂ → H} {B : ℝ}
    (hv : IsBesselFamily ℂ v B) {j : ι₁ → ι₂} (hj : Function.Injective j) :
    IsBesselFamily ℂ (fun i ↦ v (j i)) B := by
  refine isBesselFamily_iff.mpr ⟨hv.nonneg, fun x ↦ ?_⟩
  let emb : ι₁ ↪ ι₂ := ⟨j, hj⟩
  have hfin : ∀ s : Finset ι₁, ∑ i ∈ s, ‖⟪v (j i), x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2 := fun s ↦ by
    calc ∑ i ∈ s, ‖⟪v (j i), x⟫_ℂ‖ ^ 2
        = ∑ k ∈ s.map emb, ‖⟪v k, x⟫_ℂ‖ ^ 2 :=
          (Finset.sum_map s emb fun k ↦ ‖⟪v k, x⟫_ℂ‖ ^ 2).symm
      _ ≤ ∑' k : ι₂, ‖⟪v k, x⟫_ℂ‖ ^ 2 :=
          (hv.summable x).sum_le_tsum (s.map emb) fun _ _ ↦ sq_nonneg _
      _ ≤ B * ‖x‖ ^ 2 := hv.tsum_le x
  have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- Exponentially rescaled sequence `n ↦ (2 : ℂ) ^ (n + 1) • f n` (matching 1-indexed `2 ^ k • f_k`
at `k = n + 1`). -/
def rescaledSeq (f : ℕ → H) (n : ℕ) : H := ((2 : ℂ) ^ (n + 1)) • f n
/-- Definitional equation for `rescaledSeq`. -/
theorem rescaledSeq_def (f : ℕ → H) (n : ℕ) : rescaledSeq f n = ((2 : ℂ) ^ (n + 1)) • f n := by rfl

@[simp, grind =] theorem norm_rescaledSeq (f : ℕ → H) (n : ℕ) :
    ‖rescaledSeq f n‖ = (2 : ℝ) ^ (n + 1) * ‖f n‖ := by simp [rescaledSeq_def, norm_smul]

@[simp, grind =] theorem spanSeq_rescaledSeq (f : ℕ → H) :
    spanSeq (rescaledSeq f) = spanSeq f := by
  apply le_antisymm
  · rw [spanSeq_def, Submodule.span_le]
    rintro _ ⟨n, rfl⟩; exact (spanSeq f).smul_mem ((2 : ℂ) ^ (n + 1)) (spanElem f n).2
  · rw [spanSeq_def, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    have h2 : ((2 : ℂ) ^ (n + 1)) ≠ 0 := pow_ne_zero (n + 1) two_ne_zero
    simpa [rescaledSeq_def, inv_smul_smul₀ h2] using
      (spanSeq (rescaledSeq f)).smul_mem ((2 : ℂ) ^ (n + 1))⁻¹ (spanElem (rescaledSeq f) n).2

/-- Canonical norm-preserving linear equivalence identifying `spanSeq (rescaledSeq f)` with
`spanSeq f`. -/
def spanSeqRescaledEquiv (f : ℕ → H) : spanSeq (rescaledSeq f) ≃ₗᵢ[ℂ] spanSeq f :=
  (LinearEquiv.ofEq (spanSeq (rescaledSeq f)) (spanSeq f) (spanSeq_rescaledSeq f)).isometryOfInner
    fun _ _ ↦ rfl

@[simp, grind =] theorem coe_spanSeqRescaledEquiv (f : ℕ → H) (x : spanSeq (rescaledSeq f)) :
    (spanSeqRescaledEquiv f x : H) = (x : H) := by rfl

@[simp, grind =] theorem coe_spanSeqRescaledEquiv_symm (f : ℕ → H) (x : spanSeq f) :
    ((spanSeqRescaledEquiv f).symm x : H) = (x : H) := by
  change ((LinearEquiv.ofEq _ _ (spanSeq_rescaledSeq f)).symm x : H) = (x : H); simp

/-- The `k`-th rescaled vector `(2 : ℂ) ^ (k + 1) • f k` as an element of `spanSeq f`. -/
def rescaledSpanElem (f : ℕ → H) (k : ℕ) : spanSeq f := ((2 : ℂ) ^ (k + 1)) • spanElem f k
/-- Definitional equation for `rescaledSpanElem`. -/
theorem rescaledSpanElem_def (f : ℕ → H) (k : ℕ) :
    rescaledSpanElem f k = ((2 : ℂ) ^ (k + 1)) • spanElem f k := by rfl

@[simp, grind =] theorem coe_rescaledSpanElem (f : ℕ → H) (k : ℕ) :
    (rescaledSpanElem f k : H) = rescaledSeq f k := by rfl

/-- Transported rescaled endomorphism `W = 2 • T` acting on `spanSeq (rescaledSeq f)`. -/
def rescaledEnd (f : ℕ → H) (T : Module.End ℂ (spanSeq f)) :
    Module.End ℂ (spanSeq (rescaledSeq f)) :=
  (2 : ℂ) • ((spanSeqRescaledEquiv f).symm.toLinearEquiv.toLinearMap.comp
    (T.comp (spanSeqRescaledEquiv f).toLinearEquiv.toLinearMap))

/-- Definitional equation for `rescaledEnd`. -/
theorem rescaledEnd_def (f : ℕ → H) (T : Module.End ℂ (spanSeq f)) :
    rescaledEnd f T =
      (2 : ℂ) • ((spanSeqRescaledEquiv f).symm.toLinearEquiv.toLinearMap.comp
        (T.comp (spanSeqRescaledEquiv f).toLinearEquiv.toLinearMap)) := by rfl

/-- Orbit representation of `rescaledSeq f` inside `spanSeq f` under `(2 : ℂ) • T`. -/
theorem pow_two_smul_rescaledSpanElem_zero {f : ℕ → H} {T : Module.End ℂ (spanSeq f)}
    (hT : ∀ n : ℕ, ((T ^ n) (spanElem f 0) : H) = f n) (n : ℕ) :
    ((((2 : ℂ) • T) ^ n) (rescaledSpanElem f 0) : H) = rescaledSeq f n := by
  rw [smul_pow, rescaledSpanElem_def, pow_one, LinearMap.smul_apply, map_smul,
    Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, hT n, smul_smul, ← pow_succ,
    rescaledSeq_def]

/-- Orbit representation of `rescaledSeq f` on `spanSeq (rescaledSeq f)` via `rescaledEnd f T`. -/
theorem pow_rescaledEnd_spanElem_zero {f : ℕ → H} {T : Module.End ℂ (spanSeq f)}
    (hT : ∀ n : ℕ, ((T ^ n) (spanElem f 0) : H) = f n) (n : ℕ) :
    (((rescaledEnd f T) ^ n) (spanElem (rescaledSeq f) 0) : H) = rescaledSeq f n := by
  refine pow_spanElem_zero_eq_iff.mpr (fun k ↦ Subtype.ext ?_) n
  have heq : spanSeqRescaledEquiv f (spanElem (rescaledSeq f) k) = rescaledSpanElem f k :=
    Subtype.ext (by simp [rescaledSeq_def])
  calc (rescaledEnd f T (spanElem (rescaledSeq f) k) : H)
      = (2 : ℂ) • (T (spanSeqRescaledEquiv f (spanElem (rescaledSeq f) k)) : H) := by
        simp [rescaledEnd_def]
    _ = (2 : ℂ) • ((2 : ℂ) ^ (k + 1) • f (k + 1)) := by
        rw [heq, rescaledSpanElem_def, map_smul, Submodule.coe_smul_of_tower,
          coe_apply_spanElem_of_pow_zero hT]
    _ = rescaledSeq f (k + 1) := by rw [smul_smul, ← pow_succ', rescaledSeq_def]

/-- Recurrence `φ_{k+1} ⊗ ψ_{k+1} = 4 • (T₁ φ_k ⊗ T₂ ψ_k)` for exponentially rescaled pure
tensors. -/
theorem tmul_rescaledSeq_succ {f : ℕ → H₁} {g : ℕ → H₂}
    {T₁ : Module.End ℂ (spanSeq f)} {T₂ : Module.End ℂ (spanSeq g)}
    (hT₁ : ∀ n : ℕ, ((T₁ ^ n) (spanElem f 0) : H₁) = f n)
    (hT₂ : ∀ m : ℕ, ((T₂ ^ m) (spanElem g 0) : H₂) = g m) (k : ℕ) :
    HilbertTensor.tmul ℂ (rescaledSeq f (k + 1)) (rescaledSeq g (k + 1)) =
      (4 : ℂ) • HilbertTensor.tmul ℂ (T₁ (rescaledSpanElem f k) : H₁)
        (T₂ (rescaledSpanElem g k) : H₂) := by
  rw [rescaledSpanElem_def, rescaledSpanElem_def, map_smul, map_smul,
    Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    coe_apply_spanElem_of_pow_zero hT₁, coe_apply_spanElem_of_pow_zero hT₂,
    rescaledSeq_def, rescaledSeq_def]
  simp only [HilbertTensor.smul_tmul', HilbertTensor.tmul_smul, smul_smul]
  congr 1; ring

/-- Equivalent one-step pure-tensor identity `φ_{k+1} ⊗ ψ_{k+1} = (2 T₁ φ_k) ⊗ (2 T₂ ψ_k)`. -/
theorem tmul_rescaledSeq_succ_eq_two_smul {f : ℕ → H₁} {g : ℕ → H₂}
    {T₁ : Module.End ℂ (spanSeq f)} {T₂ : Module.End ℂ (spanSeq g)}
    (hT₁ : ∀ n : ℕ, ((T₁ ^ n) (spanElem f 0) : H₁) = f n)
    (hT₂ : ∀ m : ℕ, ((T₂ ^ m) (spanElem g 0) : H₂) = g m) (k : ℕ) :
    HilbertTensor.tmul ℂ (rescaledSeq f (k + 1)) (rescaledSeq g (k + 1)) =
      HilbertTensor.tmul ℂ (((2 : ℂ) • T₁) (rescaledSpanElem f k) : H₁)
        (((2 : ℂ) • T₂) (rescaledSpanElem g k) : H₂) := by
  rw [tmul_rescaledSeq_succ hT₁ hT₂ k, LinearMap.smul_apply, LinearMap.smul_apply,
    Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    HilbertTensor.smul_tmul', HilbertTensor.tmul_smul, smul_smul]
  norm_num

/-- Sharp `ℝ≥0∞`-valued lower frame inequality with factor `16 * A` for the exponentially rescaled
product family `p ↦ tmul ℂ (rescaledSeq f p.1) (rescaledSeq g p.2)`, guarded in `ℝ≥0∞` so
divergent upper series evaluate to `⊤`. -/
theorem ofReal_sixteen_mul_le_tsum_rescaledSeq {f : ℕ → H₁} {g : ℕ → H₂} {A B : ℝ}
    (hf : IsHilbertFrame ℂ (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ (f p.1) (g p.2)) A B)
    (z : HilbertTensor ℂ H₁ H₂) :
    ENNReal.ofReal (16 * A * ‖z‖ ^ 2) ≤
      ∑' p : ℕ × ℕ, ENNReal.ofReal
        (‖⟪HilbertTensor.tmul ℂ (rescaledSeq f p.1) (rescaledSeq g p.2), z⟫_ℂ‖ ^ 2) := by
  obtain ⟨_, _, hframe⟩ := isHilbertFrame_iff.mp hf
  obtain ⟨hsum, hlow, _⟩ := hframe z
  have h16_sum := hsum.mul_left 16
  have hterm : ∀ p : ℕ × ℕ, 16 * ‖⟪HilbertTensor.tmul ℂ (f p.1) (g p.2), z⟫_ℂ‖ ^ 2 ≤
      ‖⟪HilbertTensor.tmul ℂ (rescaledSeq f p.1) (rescaledSeq g p.2), z⟫_ℂ‖ ^ 2 := fun p ↦ by
    rw [rescaledSeq_def, rescaledSeq_def, HilbertTensor.smul_tmul', HilbertTensor.tmul_smul,
      inner_smul_left, inner_smul_left, norm_mul, norm_mul]
    simp only [starRingEnd_apply, norm_star]
    have h2n : (2 : ℝ) ≤ ‖((2 : ℂ) ^ (p.1 + 1))‖ := by
      simpa [norm_pow] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left 1 p.1)
    have h2m : (2 : ℝ) ≤ ‖((2 : ℂ) ^ (p.2 + 1))‖ := by
      simpa [norm_pow] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left 1 p.2)
    have h4 : (4 : ℝ) ≤ ‖((2 : ℂ) ^ (p.1 + 1))‖ * ‖((2 : ℂ) ^ (p.2 + 1))‖ := by nlinarith
    have h16 : (16 : ℝ) ≤ (‖((2 : ℂ) ^ (p.1 + 1))‖ * ‖((2 : ℂ) ^ (p.2 + 1))‖) ^ 2 := by nlinarith
    calc 16 * ‖⟪HilbertTensor.tmul ℂ (f p.1) (g p.2), z⟫_ℂ‖ ^ 2
        ≤ (‖((2 : ℂ) ^ (p.1 + 1))‖ * ‖((2 : ℂ) ^ (p.2 + 1))‖) ^ 2 *
            ‖⟪HilbertTensor.tmul ℂ (f p.1) (g p.2), z⟫_ℂ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h16 (sq_nonneg _)
      _ = (‖((2 : ℂ) ^ (p.1 + 1))‖ * (‖((2 : ℂ) ^ (p.2 + 1))‖ *
            ‖⟪HilbertTensor.tmul ℂ (f p.1) (g p.2), z⟫_ℂ‖)) ^ 2 := by ring
  calc ENNReal.ofReal (16 * A * ‖z‖ ^ 2)
      ≤ ENNReal.ofReal (16 * ∑' p : ℕ × ℕ, ‖⟪HilbertTensor.tmul ℂ (f p.1) (g p.2), z⟫_ℂ‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = ∑' p : ℕ × ℕ, ENNReal.ofReal (16 * ‖⟪HilbertTensor.tmul ℂ (f p.1) (g p.2), z⟫_ℂ‖ ^ 2) := by
        rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h16_sum]
    _ ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal
          (‖⟪HilbertTensor.tmul ℂ (rescaledSeq f p.1) (rescaledSeq g p.2), z⟫_ℂ‖ ^ 2) :=
        tsum_le_tsum fun p ↦ ENNReal.ofReal_le_ofReal (hterm p)

/-- Lower frame inequality with the original bound `A` for the exponentially rescaled product
family, guarded in `ℝ≥0∞`. -/
theorem ofReal_mul_le_tsum_rescaledSeq {f : ℕ → H₁} {g : ℕ → H₂} {A B : ℝ}
    (hf : IsHilbertFrame ℂ (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ (f p.1) (g p.2)) A B)
    (z : HilbertTensor ℂ H₁ H₂) :
    ENNReal.ofReal (A * ‖z‖ ^ 2) ≤
      ∑' p : ℕ × ℕ, ENNReal.ofReal
        (‖⟪HilbertTensor.tmul ℂ (rescaledSeq f p.1) (rescaledSeq g p.2), z⟫_ℂ‖ ^ 2) := by
  have hA : 0 < A := (isHilbertFrame_iff.mp hf).1
  exact (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ‖z‖])).trans
    (ofReal_sixteen_mul_le_tsum_rescaledSeq hf z)

/-- Failure of the upper Bessel condition for the diagonal rescaled pure-tensor sequence whenever
`‖f k ⊗ g k‖` is uniformly bounded below by a positive constant `δ`. -/
theorem not_exists_isBesselFamily_tmul_rescaledSeq_diag {f : ℕ → H₁} {g : ℕ → H₂}
    (hδ : ∃ δ > 0, ∀ k : ℕ, δ ≤ ‖HilbertTensor.tmul ℂ (f k) (g k)‖) :
    ¬ ∃ B : ℝ, IsBesselFamily ℂ
      (fun k : ℕ ↦ HilbertTensor.tmul ℂ (rescaledSeq f k) (rescaledSeq g k)) B := by
  rintro ⟨B, hB⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ
  have hgrow : ∀ k : ℕ, ((k : ℝ) + 1) ≤ (4 : ℝ) ^ (k + 1) := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ m ih => push_cast; rw [pow_succ']; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (√B / δ)
  have hnorm_k : ((k : ℝ) + 1) * δ ≤
      ‖HilbertTensor.tmul ℂ (rescaledSeq f k) (rescaledSeq g k)‖ := by
    calc ((k : ℝ) + 1) * δ ≤ (4 : ℝ) ^ (k + 1) * δ :=
          mul_le_mul_of_nonneg_right (hgrow k) hδ_pos.le
      _ ≤ (4 : ℝ) ^ (k + 1) * ‖HilbertTensor.tmul ℂ (f k) (g k)‖ :=
          mul_le_mul_of_nonneg_left (hδ_le k) (by positivity)
      _ = ‖HilbertTensor.tmul ℂ (rescaledSeq f k) (rescaledSeq g k)‖ := by
          rw [HilbertTensor.norm_tmul, HilbertTensor.norm_tmul, norm_rescaledSeq, norm_rescaledSeq,
            show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
          ring
  have hle_sqrt : ‖HilbertTensor.tmul ℂ (rescaledSeq f k) (rescaledSeq g k)‖ ≤ √B := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (isBesselFamily_norm_sq_le hB k)
  have h1 : √B < (k : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hk
  linarith

/-- Failure of the upper Bessel condition for the full product rescaled pure-tensor family whenever
`‖f k ⊗ g k‖` is uniformly bounded below by a positive constant `δ`. -/
theorem not_exists_isBesselFamily_tmul_rescaledSeq_prod {f : ℕ → H₁} {g : ℕ → H₂}
    (hδ : ∃ δ > 0, ∀ k : ℕ, δ ≤ ‖HilbertTensor.tmul ℂ (f k) (g k)‖) :
    ¬ ∃ B : ℝ, IsBesselFamily ℂ
      (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ (rescaledSeq f p.1) (rescaledSeq g p.2)) B := by
  rintro ⟨B, hB⟩
  exact not_exists_isBesselFamily_tmul_rescaledSeq_diag hδ
    ⟨B, isBesselFamily_comp_injective hB fun _ _ h ↦ (Prod.mk.inj h).1⟩

/-- `TensorProduct.map T₁ T₂` is continuous if and only if
`TensorProduct.map ((2 : ℂ) • T₁) ((2 : ℂ) • T₂)` is continuous. -/
theorem continuous_map_two_smul_iff {f : ℕ → H₁} {g : ℕ → H₂}
    (T₁ : Module.End ℂ (spanSeq f)) (T₂ : Module.End ℂ (spanSeq g)) :
    Continuous (TensorProduct.map T₁ T₂) ↔
      Continuous (TensorProduct.map ((2 : ℂ) • T₁) ((2 : ℂ) • T₂)) := by
  let : NormedSpace ℂ ((spanSeq f) ⊗[ℂ] (spanSeq g)) := InnerProductSpace.toNormedSpace
  have hmap : TensorProduct.map ((2 : ℂ) • T₁) ((2 : ℂ) • T₂) =
      (4 : ℂ) • TensorProduct.map T₁ T₂ := by
    rw [TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul]; norm_num
  rw [hmap]
  refine ⟨fun h ↦ h.const_smul (4 : ℂ), fun h ↦ ?_⟩
  have hinv := h.const_smul (4 : ℂ)⁻¹
  have hfun : (4 : ℂ)⁻¹ • ⇑((4 : ℂ) • TensorProduct.map T₁ T₂) = ⇑(TensorProduct.map T₁ T₂) := by
    ext u; simp [inv_smul_smul₀ (by norm_num : (4 : ℂ) ≠ 0)]
  rwa [hfun] at hinv

/-- `TensorProduct.map T₁ T₂` on `(spanSeq f) ⊗[ℂ] (spanSeq g)` is continuous if and only if
`TensorProduct.map (rescaledEnd f T₁) (rescaledEnd g T₂)` is continuous. -/
theorem continuous_map_rescaledEnd_iff {f : ℕ → H₁} {g : ℕ → H₂}
    (T₁ : Module.End ℂ (spanSeq f)) (T₂ : Module.End ℂ (spanSeq g)) :
    Continuous (TensorProduct.map T₁ T₂) ↔
      Continuous (TensorProduct.map (rescaledEnd f T₁) (rescaledEnd g T₂)) := by
  let U := TensorProduct.congrIsometry (spanSeqRescaledEquiv f) (spanSeqRescaledEquiv g)
  have hconj : ⇑(TensorProduct.map (rescaledEnd f T₁) (rescaledEnd g T₂)) =
      ⇑U.symm ∘ ⇑(TensorProduct.map ((2 : ℂ) • T₁) ((2 : ℂ) • T₂)) ∘ ⇑U := by
    have hlin : TensorProduct.map (rescaledEnd f T₁) (rescaledEnd g T₂) =
        U.symm.toLinearEquiv.toLinearMap.comp
          ((TensorProduct.map ((2 : ℂ) • T₁) ((2 : ℂ) • T₂)).comp U.toLinearEquiv.toLinearMap) :=
      TensorProduct.ext' fun x y ↦ by simp [U, rescaledEnd_def]
    ext u; exact DFunLike.congr_fun hlin u
  rw [continuous_map_two_smul_iff, hconj]
  refine ⟨fun h ↦ U.symm.continuous.comp (h.comp U.continuous), fun h ↦ ?_⟩
  have h' := U.continuous.comp (h.comp U.symm.continuous)
  have hid : (⇑U ∘ (⇑U.symm ∘ ⇑(TensorProduct.map ((2 : ℂ) • T₁) ((2 : ℂ) • T₂)) ∘ ⇑U) ∘ ⇑U.symm) =
      ⇑(TensorProduct.map ((2 : ℂ) • T₁) ((2 : ℂ) • T₂)) := by ext u; simp
  rwa [hid] at h'

end RescaledSequences

/-! ### 3. Adjacent Orthonormal Basis Sums and Isometric Shift Representation -/

section AdjacentBasisSums

variable {H H₁ H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Adjacent orthonormal basis sum `k ↦ e k + e (k + 1)` for `e : HilbertBasis ℕ ℂ H`. -/
def adjacentBasisSum (e : HilbertBasis ℕ ℂ H) (k : ℕ) : H := e k + e (k + 1)
/-- Definitional equation for `adjacentBasisSum`. -/
theorem adjacentBasisSum_def (e : HilbertBasis ℕ ℂ H) (k : ℕ) :
    adjacentBasisSum e k = e k + e (k + 1) := by rfl

private lemma inner_basis_adjacentBasisSum_eq_zero_of_lt (e : HilbertBasis ℕ ℂ H) {k M : ℕ}
    (hk : k < M) : ⟪e (M + 1), adjacentBasisSum e k⟫_ℂ = 0 := by
  rw [adjacentBasisSum_def, inner_add_right, e.orthonormal.2 (by omega),
    e.orthonormal.2 (by omega), add_zero]

private lemma inner_basis_adjacentBasisSum_self (e : HilbertBasis ℕ ℂ H) (M : ℕ) :
    ⟪e (M + 1), adjacentBasisSum e M⟫_ℂ = 1 := by
  rw [adjacentBasisSum_def, inner_add_right, e.orthonormal.2 (by omega), zero_add,
    inner_self_eq_norm_sq_to_K, e.orthonormal.1 (M + 1)]
  norm_num

/-- Linear independence of the product pure-tensor family
`p ↦ HilbertTensor.tmul ℂ (adjacentBasisSum e p.1) (adjacentBasisSum d p.2)`. -/
theorem linearIndependent_tmul_adjacentBasisSum_prod
    (e : HilbertBasis ℕ ℂ H₁) (d : HilbertBasis ℕ ℂ H₂) :
    LinearIndependent ℂ
      (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ (adjacentBasisSum e p.1) (adjacentBasisSum d p.2)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum p₀ hp₀
  by_contra hcp₀
  let s₁ := (s.filter fun p ↦ c p ≠ 0).image Prod.fst
  have hs₁ : s₁.Nonempty := ⟨p₀.1, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp₀, hcp₀⟩)⟩
  let M₁ := s₁.max' hs₁
  obtain ⟨p₁, hp₁_filt, hp₁_eq⟩ := Finset.mem_image.mp (Finset.max'_mem s₁ hs₁)
  let s₂ := (s.filter fun p ↦ c p ≠ 0 ∧ p.1 = M₁).image Prod.snd
  have hs₂ : s₂.Nonempty := ⟨p₁.2, Finset.mem_image_of_mem _
    (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp₁_filt).1,
      (Finset.mem_filter.mp hp₁_filt).2, hp₁_eq⟩)⟩
  let M₂ := s₂.max' hs₂
  obtain ⟨p₂, hp₂_filt, hp₂_eq⟩ := Finset.mem_image.mp (Finset.max'_mem s₂ hs₂)
  obtain ⟨hp₂_s, hcp₂, hp₂_fst⟩ := Finset.mem_filter.mp hp₂_filt
  have hp₂_pair : p₂ = (M₁, M₂) := Prod.ext hp₂_fst hp₂_eq
  have hM_s : (M₁, M₂) ∈ s := hp₂_pair ▸ hp₂_s
  have hcM : c (M₁, M₂) ≠ 0 := hp₂_pair ▸ hcp₂
  have h0 : ⟪HilbertTensor.tmul ℂ (e (M₁ + 1)) (d (M₂ + 1)),
      ∑ p ∈ s, c p • HilbertTensor.tmul ℂ (adjacentBasisSum e p.1) (adjacentBasisSum d p.2)⟫_ℂ =
      0 := by rw [hsum, inner_zero_right]
  rw [inner_sum] at h0
  have hterm : ∀ p ∈ s, ⟪HilbertTensor.tmul ℂ (e (M₁ + 1)) (d (M₂ + 1)),
      c p • HilbertTensor.tmul ℂ (adjacentBasisSum e p.1) (adjacentBasisSum d p.2)⟫_ℂ =
      if p = (M₁, M₂) then c (M₁, M₂) else 0 := fun p hp ↦ by
    rw [inner_smul_right, HilbertTensor.inner_tmul]
    by_cases hcp : c p = 0
    · split_ifs with hpM <;> [exact absurd hcp (hpM ▸ hcM); simp [hcp]]
    · have hp₁_le : p.1 ≤ M₁ :=
        Finset.le_max' s₁ p.1 (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hcp⟩))
      rcases hp₁_le.eq_or_lt with hp₁_M | hp₁_lt
      · have hp₂_le : p.2 ≤ M₂ := Finset.le_max' s₂ p.2
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hcp, hp₁_M⟩))
        rcases hp₂_le.eq_or_lt with hp₂_M | hp₂_lt
        · have hpeq : p = (M₁, M₂) := Prod.ext hp₁_M hp₂_M
          subst hpeq; simp [inner_basis_adjacentBasisSum_self]
        · simp [show p ≠ (M₁, M₂) from fun h ↦ hp₂_lt.ne (congrArg Prod.snd h),
            inner_basis_adjacentBasisSum_eq_zero_of_lt d hp₂_lt]
      · simp [show p ≠ (M₁, M₂) from fun h ↦ hp₁_lt.ne (congrArg Prod.fst h),
          inner_basis_adjacentBasisSum_eq_zero_of_lt e hp₁_lt]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s (M₁, M₂)] at h0
  simp only [hM_s, ↓reduceIte] at h0
  exact hcM h0

/-- Linear independence of `adjacentBasisSum e` (`k ↦ e k + e (k + 1)`). -/
theorem linearIndependent_adjacentBasisSum (e : HilbertBasis ℕ ℂ H) :
    LinearIndependent ℂ (adjacentBasisSum e) := by
  have hcol : LinearIndependent ℂ
      (fun k : ℕ ↦ HilbertTensor.tmul ℂ (adjacentBasisSum e k) (adjacentBasisSum e 0)) :=
    (linearIndependent_tmul_adjacentBasisSum_prod e e).comp
      (fun k : ℕ ↦ (k, 0)) fun _ _ h ↦ (Prod.mk.inj h).1
  rw [linearIndependent_iff'] at hcol ⊢
  intro s c hsum k hk
  refine hcol s c ?_ k hk
  have hmap := congrArg (HilbertTensor.tmulLeft ℂ (adjacentBasisSum e 0)) hsum
  simpa [map_sum] using hmap

/-- Linear independence of the diagonal pure-tensor sequence
`k ↦ HilbertTensor.tmul ℂ (adjacentBasisSum e k) (adjacentBasisSum d k)`. -/
theorem linearIndependent_tmul_adjacentBasisSum_diag
    (e : HilbertBasis ℕ ℂ H₁) (d : HilbertBasis ℕ ℂ H₂) :
    LinearIndependent ℂ
      (fun k : ℕ ↦ HilbertTensor.tmul ℂ (adjacentBasisSum e k) (adjacentBasisSum d k)) :=
  (linearIndependent_tmul_adjacentBasisSum_prod e d).comp
    (fun k : ℕ ↦ (k, k)) fun _ _ h ↦ (Prod.mk.inj h).1

/-- Norm density of the `ℂ`-linear span of `adjacentBasisSum e` in `H`. -/
theorem dense_span_adjacentBasisSum (e : HilbertBasis ℕ ℂ H) :
    Dense (Submodule.span ℂ (Set.range (adjacentBasisSum e)) : Set H) := by
  have : CompleteSpace H := e.repr.toIsometryEquiv.completeSpace_iff.mpr inferInstance
  have hpf : IsHilbertFrame ℂ e 1 1 := isParsevalFrame_iff.mp e.isParsevalFrame
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro x hx
  have hstep : ∀ k : ℕ, ⟪e (k + 1), x⟫_ℂ = -⟪e k, x⟫_ℂ := fun k ↦ by
    have hmem : adjacentBasisSum e k ∈ Submodule.span ℂ (Set.range (adjacentBasisSum e)) :=
      Submodule.subset_span ⟨k, rfl⟩
    have hk : ⟪adjacentBasisSum e k, x⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hmem hx
    rwa [adjacentBasisSum_def, inner_add_left, add_eq_zero_iff_eq_neg'] at hk
  have hpow : ∀ k : ℕ, ⟪e k, x⟫_ℂ = (-1 : ℂ) ^ k * ⟪e 0, x⟫_ℂ := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih => rw [hstep m, ih, pow_succ']; ring
  have hnorm_const : ∀ k : ℕ, ‖⟪e k, x⟫_ℂ‖ ^ 2 = ‖⟪e 0, x⟫_ℂ‖ ^ 2 := fun k ↦ by
    rw [hpow k, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hsum : Summable (fun _ : ℕ ↦ ‖⟪e 0, x⟫_ℂ‖ ^ 2) := by
    simpa only [hnorm_const] using ((isHilbertFrame_iff.mp hpf).2.2 x).1
  have h0_sq : ‖⟪e 0, x⟫_ℂ‖ ^ 2 = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero
  have h0 : ⟪e 0, x⟫_ℂ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0_sq)
  exact hpf.eq_zero_of_forall_inner_eq_zero fun k ↦ by rw [hpow k, h0, mul_zero]

/-- Norm density of the `ℂ`-linear span of
`p ↦ HilbertTensor.tmul ℂ (adjacentBasisSum e p.1) (adjacentBasisSum d p.2)` in
`HilbertTensor ℂ H₁ H₂`. -/
theorem dense_span_tmul_adjacentBasisSum
    (e : HilbertBasis ℕ ℂ H₁) (d : HilbertBasis ℕ ℂ H₂) :
    Dense (Submodule.span ℂ (Set.range fun p : ℕ × ℕ ↦
      HilbertTensor.tmul ℂ (adjacentBasisSum e p.1) (adjacentBasisSum d p.2)) :
      Set (HilbertTensor ℂ H₁ H₂)) :=
  HilbertTensor.dense_span_tmul_of_dense
    (dense_span_adjacentBasisSum e) (dense_span_adjacentBasisSum d)

/-- `adjacentBasisSum e` is a `4`-Bessel sequence in `H`. -/
theorem isBesselFamily_adjacentBasisSum (e : HilbertBasis ℕ ℂ H) :
    IsBesselFamily ℂ (adjacentBasisSum e) 4 := by
  refine isBesselFamily_iff.mpr ⟨by norm_num, fun x ↦ ?_⟩
  have hb₀ := e.orthonormal.isBesselFamily
  have hsum₀ := hb₀.summable x
  have hle₀ := hb₀.tsum_le x
  have hb₁ := isBesselFamily_comp_injective hb₀ Nat.succ_injective
  have hsum₁ := hb₁.summable x
  have hle₁ := hb₁.tsum_le x
  have hbound : ∀ k : ℕ, ‖⟪adjacentBasisSum e k, x⟫_ℂ‖ ^ 2 ≤
      2 * ‖⟪e k, x⟫_ℂ‖ ^ 2 + 2 * ‖⟪e (k + 1), x⟫_ℂ‖ ^ 2 := fun k ↦ by
    rw [adjacentBasisSum_def, inner_add_left]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ⟪e k, x⟫_ℂ ⟪e (k + 1), x⟫_ℂ) 2
    nlinarith [sq_nonneg (‖⟪e k, x⟫_ℂ‖ - ‖⟪e (k + 1), x⟫_ℂ‖)]
  have hmaj := (hsum₀.mul_left 2).add (hsum₁.mul_left 2)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbound hmaj
  refine ⟨hsum, (hsum.tsum_le_tsum hbound hmaj).trans ?_⟩
  rw [(hsum₀.mul_left 2).tsum_add (hsum₁.mul_left 2), tsum_mul_left, tsum_mul_left]
  linarith

/-- The product pure-tensor family
`p ↦ HilbertTensor.tmul ℂ (adjacentBasisSum e p.1) (adjacentBasisSum d p.2)` is a `16`-Bessel
family in `HilbertTensor ℂ H₁ H₂`. -/
theorem isBesselFamily_tmul_adjacentBasisSum
    (e : HilbertBasis ℕ ℂ H₁) (d : HilbertBasis ℕ ℂ H₂) :
    IsBesselFamily ℂ
      (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ (adjacentBasisSum e p.1) (adjacentBasisSum d p.2))
      16 := by
  have h16 : (4 : ℝ) * 4 = 16 := by norm_num
  exact h16 ▸ (isBesselFamily_adjacentBasisSum e).tmul (isBesselFamily_adjacentBasisSum d)

/-- The diagonal pure-tensor sequence
`k ↦ HilbertTensor.tmul ℂ (adjacentBasisSum e k) (adjacentBasisSum d k)` is a `16`-Bessel
sequence in `HilbertTensor ℂ H₁ H₂`. -/
theorem isBesselFamily_tmul_adjacentBasisSum_diag
    (e : HilbertBasis ℕ ℂ H₁) (d : HilbertBasis ℕ ℂ H₂) :
    IsBesselFamily ℂ
      (fun k : ℕ ↦ HilbertTensor.tmul ℂ (adjacentBasisSum e k) (adjacentBasisSum d k)) 16 :=
  isBesselFamily_comp_injective (isBesselFamily_tmul_adjacentBasisSum e d)
    fun _ _ h ↦ (Prod.mk.inj h).1

/-- `adjacentBasisSum e` is not a Hilbert frame for any bounds `A, B : ℝ`. -/
theorem not_exists_isHilbertFrame_adjacentBasisSum (e : HilbertBasis ℕ ℂ H) :
    ¬ ∃ A B : ℝ, IsHilbertFrame ℂ (adjacentBasisSum e) A B := by
  rintro ⟨A, B, hf⟩
  obtain ⟨hA, _, hframe⟩ := isHilbertFrame_iff.mp hf
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / A)
  let u : H := ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j • e j
  have hu_norm : ‖u‖ ^ 2 = (m : ℝ) + 1 := by
    have hpyth : ‖u‖ ^ 2 = ∑ j ∈ Finset.range (m + 1), ‖((-1 : ℂ) ^ j)‖ ^ 2 := by
      simpa [u, LinearIsometry.toSpanSingleton_apply] using
        e.orthonormal.orthogonalFamily.norm_sum (fun j ↦ (-1 : ℂ) ^ j) (Finset.range (m + 1))
    simp [hpyth]
  have hinner_e : ∀ r : ℕ, ⟪e r, u⟫_ℂ = if r < m + 1 then (-1 : ℂ) ^ r else 0 := fun r ↦ by
    classical
    rw [inner_sum]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ⟪e r, (-1 : ℂ) ^ j • e j⟫_ℂ = if j = r then (-1 : ℂ) ^ r else 0 := fun j _ ↦ by
      rw [inner_smul_right]
      by_cases hjr : j = r
      · subst hjr; simp [inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]
      · simp [hjr, e.orthonormal.2 (Ne.symm hjr)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (m + 1)) r]
    simp only [Finset.mem_range]
  have hterm_adj : (fun k : ℕ ↦ ‖⟪adjacentBasisSum e k, u⟫_ℂ‖ ^ 2) =
      fun k : ℕ ↦ if k = m then (1 : ℝ) else 0 := by
    ext k
    rw [adjacentBasisSum_def, inner_add_left, hinner_e k, hinner_e (k + 1)]
    rcases lt_trichotomy k m with hlt | rfl | hgt
    · have hk1 : k < m + 1 := by omega
      have hk2 : k + 1 < m + 1 := by omega
      have h0 : (-1 : ℂ) ^ k + (-1 : ℂ) ^ (k + 1) = 0 := by rw [pow_succ']; ring
      simp [hk1, hk2, hlt.ne, h0]
    · simp
    · simp [show ¬ k < m + 1 by omega, show ¬ k + 1 < m + 1 by omega, hgt.ne']
  have hlow := (hframe u).2.1
  rw [hu_norm, hterm_adj, tsum_ite_eq] at hlow
  have h1 : 1 < (m : ℝ) * A := (div_lt_iff₀ hA).mp hm
  linarith

/-- The product pure-tensor family
`p ↦ HilbertTensor.tmul ℂ (adjacentBasisSum e p.1) (adjacentBasisSum d p.2)` is not a Hilbert
frame for `HilbertTensor ℂ H₁ H₂` (despite having dense span and being `16`-Bessel). -/
theorem not_exists_isHilbertFrame_tmul_adjacentBasisSum
    (e : HilbertBasis ℕ ℂ H₁) (d : HilbertBasis ℕ ℂ H₂) :
    ¬ ∃ A B : ℝ, IsHilbertFrame ℂ
      (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ (adjacentBasisSum e p.1) (adjacentBasisSum d p.2))
      A B := by
  have : Nontrivial H₁ := ⟨⟨e 0, 0, fun h ↦ by simpa [h] using e.orthonormal.1 0⟩⟩
  have : Nontrivial H₂ := ⟨⟨d 0, 0, fun h ↦ by simpa [h] using d.orthonormal.1 0⟩⟩
  rintro ⟨A, B, hf⟩
  exact not_exists_isHilbertFrame_adjacentBasisSum e hf.exists_of_tmul_left

/-- The diagonal pure-tensor sequence
`k ↦ HilbertTensor.tmul ℂ (adjacentBasisSum e k) (adjacentBasisSum d k)` is not a Hilbert frame
for `HilbertTensor ℂ H₁ H₂`. -/
theorem not_exists_isHilbertFrame_tmul_adjacentBasisSum_diag
    (e : HilbertBasis ℕ ℂ H₁) (d : HilbertBasis ℕ ℂ H₂) :
    ¬ ∃ A B : ℝ, IsHilbertFrame ℂ
      (fun k : ℕ ↦ HilbertTensor.tmul ℂ (adjacentBasisSum e k) (adjacentBasisSum d k)) A B := by
  rintro ⟨A, B, hf⟩
  have horth : ∀ k : ℕ,
      ⟪HilbertTensor.tmul ℂ (adjacentBasisSum e k) (adjacentBasisSum d k),
        HilbertTensor.tmul ℂ (e 2) (d 0)⟫_ℂ = 0 := fun k ↦ by
    rw [HilbertTensor.inner_tmul]
    rcases eq_or_ne k 0 with rfl | hk
    · rw [adjacentBasisSum_def, inner_add_left, e.orthonormal.2 (by decide),
        e.orthonormal.2 (by decide), add_zero, zero_mul]
    · rw [adjacentBasisSum_def d, inner_add_left, d.orthonormal.2 hk,
        d.orthonormal.2 (Nat.succ_ne_zero k), add_zero, mul_zero]
  have hzero := hf.eq_zero_of_forall_inner_eq_zero horth
  have hnorm : ‖HilbertTensor.tmul ℂ (e 2) (d 0)‖ = 1 := by
    rw [HilbertTensor.norm_tmul, e.orthonormal.1 2, d.orthonormal.1 0, mul_one]
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

@[simp, grind =] theorem basisShift_adjacentBasisSum (e : HilbertBasis ℕ ℂ H) (k : ℕ) :
    basisShift e (adjacentBasisSum e k) = adjacentBasisSum e (k + 1) := by
  rw [adjacentBasisSum_def, map_add, basisShift_apply_basis, basisShift_apply_basis,
    adjacentBasisSum_def]

@[simp, grind =] theorem basisShift_pow_adjacentBasisSum_zero (e : HilbertBasis ℕ ℂ H) (n : ℕ) :
    (basisShift e ^ n) (adjacentBasisSum e 0) = adjacentBasisSum e n := by
  rw [adjacentBasisSum_def, map_add, basisShift_pow_apply_basis, basisShift_pow_apply_basis,
    Nat.zero_add, Nat.add_comm 1 n, adjacentBasisSum_def]

/-- Restriction of `basisShift e` to the invariant submodule `spanSeq (adjacentBasisSum e)`. -/
def adjacentSpanShift (e : HilbertBasis ℕ ℂ H) :
    Module.End ℂ (spanSeq (adjacentBasisSum e)) :=
  (basisShift e).toLinearMap.restrict fun _ hx ↦
    map_mem_spanSeq_of_shift (basisShift e) (basisShift_adjacentBasisSum e) hx

@[simp, grind =] theorem coe_adjacentSpanShift_apply (e : HilbertBasis ℕ ℂ H)
    (x : spanSeq (adjacentBasisSum e)) :
    (adjacentSpanShift e x : H) = basisShift e x := by rfl

/-- Iterative representation `((adjacentSpanShift e ^ n) (spanElem _ 0) : H) = adjacentBasisSum e n`
of `adjacentBasisSum e` on `spanSeq (adjacentBasisSum e)`. -/
theorem pow_adjacentSpanShift_spanElem_zero (e : HilbertBasis ℕ ℂ H) (n : ℕ) :
    ((adjacentSpanShift e ^ n) (spanElem (adjacentBasisSum e) 0) : H) =
      adjacentBasisSum e n :=
  pow_spanElem_zero_eq_iff.mpr (fun _ ↦ Subtype.ext (by simp)) n

/-- `TensorProduct.map (adjacentSpanShift e) (adjacentSpanShift d)` is an isometry on
`(spanSeq (adjacentBasisSum e)) ⊗[ℂ] (spanSeq (adjacentBasisSum d))`. -/
theorem isometry_map_adjacentSpanShift
    (e : HilbertBasis ℕ ℂ H₁) (d : HilbertBasis ℕ ℂ H₂) :
    Isometry (TensorProduct.map (adjacentSpanShift e) (adjacentSpanShift d)) := by
  let i₁ : spanSeq (adjacentBasisSum e) →ₗᵢ[ℂ] spanSeq (adjacentBasisSum e) :=
    { toLinearMap := adjacentSpanShift e, norm_map' := fun x ↦ norm_basisShift_apply e x }
  let i₂ : spanSeq (adjacentBasisSum d) →ₗᵢ[ℂ] spanSeq (adjacentBasisSum d) :=
    { toLinearMap := adjacentSpanShift d, norm_map' := fun y ↦ norm_basisShift_apply d y }
  exact (TensorProduct.mapIsometry i₁ i₂).isometry

/-- Continuity (boundedness) of `TensorProduct.map (adjacentSpanShift e) (adjacentSpanShift d)`. -/
theorem continuous_map_adjacentSpanShift
    (e : HilbertBasis ℕ ℂ H₁) (d : HilbertBasis ℕ ℂ H₂) :
    Continuous (TensorProduct.map (adjacentSpanShift e) (adjacentSpanShift d)) :=
  (isometry_map_adjacentSpanShift e d).continuous

/-- Finite-combination norm-preservation identity for `basisShift` and `HilbertTensor.mapL` on
`adjacentBasisSum` pure tensors. -/
theorem norm_tmul_basisShift_sum_adjacentBasisSum_sq
    (e : HilbertBasis ℕ ℂ H₁) (d : HilbertBasis ℕ ℂ H₂) (N : ℕ) (c a : ℕ → ℂ) :
    ‖HilbertTensor.tmul ℂ
        (basisShift e (∑ k ∈ Finset.range N, c k • adjacentBasisSum e k))
        (basisShift d (∑ k ∈ Finset.range N, a k • adjacentBasisSum d k))‖ ^ 2 =
      ‖HilbertTensor.tmul ℂ (∑ k ∈ Finset.range N, c k • adjacentBasisSum e (k + 1))
          (∑ k ∈ Finset.range N, a k • adjacentBasisSum d (k + 1))‖ ^ 2 ∧
    ‖HilbertTensor.tmul ℂ (∑ k ∈ Finset.range N, c k • adjacentBasisSum e (k + 1))
        (∑ k ∈ Finset.range N, a k • adjacentBasisSum d (k + 1))‖ ^ 2 =
      ‖∑ k ∈ Finset.range N, c k • adjacentBasisSum e k‖ ^ 2 *
        ‖∑ k ∈ Finset.range N, a k • adjacentBasisSum d k‖ ^ 2 := by
  have hsum₁ : basisShift e (∑ k ∈ Finset.range N, c k • adjacentBasisSum e k) =
      ∑ k ∈ Finset.range N, c k • adjacentBasisSum e (k + 1) := by simp [map_sum]
  have hsum₂ : basisShift d (∑ k ∈ Finset.range N, a k • adjacentBasisSum d k) =
      ∑ k ∈ Finset.range N, a k • adjacentBasisSum d (k + 1) := by simp [map_sum]
  refine ⟨by rw [hsum₁, hsum₂], ?_⟩
  rw [← hsum₁, ← hsum₂, ← HilbertTensor.mapL_tmul, norm_mapL_basisShift_apply,
    HilbertTensor.norm_tmul, mul_pow]

end AdjacentBasisSums

/-! ### 4. Tensor Synthesis Operator, Shift Invariance, and Boundedness Criterion -/

section TensorSynthesis

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- `N`-th partial synthesis pure tensor
`(∑ k ∈ Finset.range N, c k • f k) ⊗ (∑ k ∈ Finset.range N, d k • g k)` in
`HilbertTensor ℂ H₁ H₂`. -/
def partialTensorSynthesis (f : ℕ → H₁) (g : ℕ → H₂) (c d : ℕ → ℂ) (N : ℕ) :
    HilbertTensor ℂ H₁ H₂ :=
  HilbertTensor.tmul ℂ (∑ k ∈ Finset.range N, c k • f k) (∑ k ∈ Finset.range N, d k • g k)

/-- Definitional equation for `partialTensorSynthesis`. -/
theorem partialTensorSynthesis_def (f : ℕ → H₁) (g : ℕ → H₂) (c d : ℕ → ℂ) (N : ℕ) :
    partialTensorSynthesis f g c d N =
      HilbertTensor.tmul ℂ (∑ k ∈ Finset.range N, c k • f k)
        (∑ k ∈ Finset.range N, d k • g k) := by rfl

@[simp, grind =] theorem partialTensorSynthesis_zero (f : ℕ → H₁) (g : ℕ → H₂) (c d : ℕ → ℂ) :
    partialTensorSynthesis f g c d 0 = 0 := by simp [partialTensorSynthesis_def]

/-- Action of `seqRightShift` on `partialTensorSynthesis` at truncation index `N + 1`. -/
theorem partialTensorSynthesis_seqRightShift_succ (f : ℕ → H₁) (g : ℕ → H₂) (c d : ℕ → ℂ)
    (N : ℕ) :
    partialTensorSynthesis f g (seqRightShift c) (seqRightShift d) (N + 1) =
      HilbertTensor.tmul ℂ (∑ k ∈ Finset.range N, c k • f (k + 1))
        (∑ k ∈ Finset.range N, d k • g (k + 1)) := by
  simp [partialTensorSynthesis_def, Finset.sum_range_succ']

/-- Convergence predicate stating that `partialTensorSynthesis f g c d` converges in norm to `z`
as `N → ∞`. -/
def HasTensorSynthesis (f : ℕ → H₁) (g : ℕ → H₂) (c d : ℕ → ℂ)
    (z : HilbertTensor ℂ H₁ H₂) : Prop :=
  Tendsto (partialTensorSynthesis f g c d) atTop (𝓝 z)

/-- Definitional equation for `HasTensorSynthesis`. -/
theorem hasTensorSynthesis_def (f : ℕ → H₁) (g : ℕ → H₂) (c d : ℕ → ℂ)
    (z : HilbertTensor ℂ H₁ H₂) :
    HasTensorSynthesis f g c d z = Tendsto (partialTensorSynthesis f g c d) atTop (𝓝 z) := by rfl

@[simp, grind =] theorem hasTensorSynthesis_iff {f : ℕ → H₁} {g : ℕ → H₂} {c d : ℕ → ℂ}
    {z : HilbertTensor ℂ H₁ H₂} :
    HasTensorSynthesis f g c d z ↔ Tendsto (partialTensorSynthesis f g c d) atTop (𝓝 z) := by rfl

/-- Uniqueness of the synthesis limit in the Hausdorff space `HilbertTensor ℂ H₁ H₂`. -/
theorem HasTensorSynthesis.unique {f : ℕ → H₁} {g : ℕ → H₂} {c d : ℕ → ℂ}
    {z₁ z₂ : HilbertTensor ℂ H₁ H₂} (h₁ : HasTensorSynthesis f g c d z₁)
    (h₂ : HasTensorSynthesis f g c d z₂) : z₁ = z₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Convergence domain `D(V)` of the pure-tensor synthesis operator, without any `ℓ²` restriction
on scalar sequences `(c, d)`. -/
def tensorSynthesisDomain (f : ℕ → H₁) (g : ℕ → H₂) : Set ((ℕ → ℂ) × (ℕ → ℂ)) :=
  {p | ∃ z : HilbertTensor ℂ H₁ H₂, Tendsto (partialTensorSynthesis f g p.1 p.2) atTop (𝓝 z)}

/-- Definitional equation for `tensorSynthesisDomain`. -/
theorem tensorSynthesisDomain_def (f : ℕ → H₁) (g : ℕ → H₂) :
    tensorSynthesisDomain f g =
      {p | ∃ z : HilbertTensor ℂ H₁ H₂,
        Tendsto (partialTensorSynthesis f g p.1 p.2) atTop (𝓝 z)} := by rfl

@[simp, grind =] theorem mem_tensorSynthesisDomain_iff {f : ℕ → H₁} {g : ℕ → H₂}
    {p : (ℕ → ℂ) × (ℕ → ℂ)} :
    p ∈ tensorSynthesisDomain f g ↔
      ∃ z : HilbertTensor ℂ H₁ H₂, HasTensorSynthesis f g p.1 p.2 z := by rfl

/-- Pure-tensor synthesis operator `V : D(V) → HilbertTensor ℂ H₁ H₂`, guarded on its exact
convergence domain `tensorSynthesisDomain f g`. -/
def tensorSynthesis (f : ℕ → H₁) (g : ℕ → H₂) (p : tensorSynthesisDomain f g) :
    HilbertTensor ℂ H₁ H₂ :=
  (mem_tensorSynthesisDomain_iff.mp p.2).choose

/-- Definitional equation for `tensorSynthesis`. -/
theorem tensorSynthesis_def (f : ℕ → H₁) (g : ℕ → H₂) (p : tensorSynthesisDomain f g) :
    tensorSynthesis f g p = (mem_tensorSynthesisDomain_iff.mp p.2).choose := by rfl

/-- Specification of `tensorSynthesis`: `partialTensorSynthesis` converges to
`tensorSynthesis f g p`. -/
theorem hasTensorSynthesis_tensorSynthesis (f : ℕ → H₁) (g : ℕ → H₂)
    (p : tensorSynthesisDomain f g) :
    HasTensorSynthesis f g p.1.1 p.1.2 (tensorSynthesis f g p) :=
  (mem_tensorSynthesisDomain_iff.mp p.2).choose_spec

@[simp] theorem tendsto_partialTensorSynthesis_tensorSynthesis (f : ℕ → H₁) (g : ℕ → H₂)
    (p : tensorSynthesisDomain f g) :
    Tendsto (partialTensorSynthesis f g p.1.1 p.1.2) atTop (𝓝 (tensorSynthesis f g p)) :=
  hasTensorSynthesis_iff.mp (hasTensorSynthesis_tensorSynthesis f g p)

/-- Identification of `tensorSynthesis f g p` from a `HasTensorSynthesis` witness. -/
theorem HasTensorSynthesis.tensorSynthesis_eq {f : ℕ → H₁} {g : ℕ → H₂}
    {p : tensorSynthesisDomain f g} {z : HilbertTensor ℂ H₁ H₂}
    (hz : HasTensorSynthesis f g p.1.1 p.1.2 z) :
    tensorSynthesis f g p = z :=
  (hasTensorSynthesis_tensorSynthesis f g p).unique hz

/-- Equivalence between `tensorSynthesis f g p = z` and `HasTensorSynthesis f g p.1.1 p.1.2 z`. -/
theorem tensorSynthesis_eq_iff {f : ℕ → H₁} {g : ℕ → H₂} (p : tensorSynthesisDomain f g)
    (z : HilbertTensor ℂ H₁ H₂) :
    tensorSynthesis f g p = z ↔ HasTensorSynthesis f g p.1.1 p.1.2 z :=
  ⟨fun h ↦ h ▸ hasTensorSynthesis_tensorSynthesis f g p, HasTensorSynthesis.tensorSynthesis_eq⟩

/-- Kernel `N(V)` of the pure-tensor synthesis operator, consisting of all sequence pairs whose
partial synthesis pure tensors converge to `0`. -/
def tensorSynthesisKernel (f : ℕ → H₁) (g : ℕ → H₂) : Set ((ℕ → ℂ) × (ℕ → ℂ)) :=
  {p | HasTensorSynthesis f g p.1 p.2 0}

/-- Definitional equation for `tensorSynthesisKernel`. -/
theorem tensorSynthesisKernel_def (f : ℕ → H₁) (g : ℕ → H₂) :
    tensorSynthesisKernel f g = {p | HasTensorSynthesis f g p.1 p.2 0} := by rfl

@[simp, grind =] theorem mem_tensorSynthesisKernel_iff {f : ℕ → H₁} {g : ℕ → H₂}
    {p : (ℕ → ℂ) × (ℕ → ℂ)} :
    p ∈ tensorSynthesisKernel f g ↔ HasTensorSynthesis f g p.1 p.2 0 := by rfl

/-- Every element of `tensorSynthesisKernel f g` belongs to `tensorSynthesisDomain f g`. -/
theorem tensorSynthesisKernel_subset_domain (f : ℕ → H₁) (g : ℕ → H₂) :
    tensorSynthesisKernel f g ⊆ tensorSynthesisDomain f g :=
  fun _ hp ↦ ⟨0, hp⟩

/-- For `p : tensorSynthesisDomain f g`, membership in `tensorSynthesisKernel f g` is equivalent to
`tensorSynthesis f g p = 0`. -/
@[grind =] theorem mem_tensorSynthesisKernel_iff_tensorSynthesis_eq_zero
    (f : ℕ → H₁) (g : ℕ → H₂) (p : tensorSynthesisDomain f g) :
    (p : (ℕ → ℂ) × (ℕ → ℂ)) ∈ tensorSynthesisKernel f g ↔ tensorSynthesis f g p = 0 :=
  (tensorSynthesis_eq_iff p 0).symm

/-- Finitely supported scalar sequences `(c, d)` have eventually constant partial synthesis equal
to `(c.sum fun k a ↦ a • f k) ⊗ (d.sum fun k b ↦ b • g k)`. -/
theorem hasTensorSynthesis_finsupp (f : ℕ → H₁) (g : ℕ → H₂) (c d : ℕ →₀ ℂ) :
    HasTensorSynthesis f g c d
      (HilbertTensor.tmul ℂ (c.sum fun k a ↦ a • f k) (d.sum fun k b ↦ b • g k)) := by
  rw [hasTensorSynthesis_iff]
  refine tendsto_atTop_of_eventually_const (i₀ := max (c.support.sup Nat.succ)
    (d.support.sup Nat.succ)) fun N hN ↦ ?_
  have hc_sub : c.support ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k)
      ((Finset.le_sup (f := Nat.succ) hk).trans (le_max_left _ _ |>.trans hN)))
  have hd_sub : d.support ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k)
      ((Finset.le_sup (f := Nat.succ) hk).trans (le_max_right _ _ |>.trans hN)))
  have hc_sum : ∑ k ∈ Finset.range N, c k • f k = c.sum fun k a ↦ a • f k := by
    rw [Finsupp.sum, Finset.sum_subset hc_sub]
    intro k _ hk; simp [Finsupp.notMem_support_iff.mp hk]
  have hd_sum : ∑ k ∈ Finset.range N, d k • g k = d.sum fun k b ↦ b • g k := by
    rw [Finsupp.sum, Finset.sum_subset hd_sub]
    intro k _ hk; simp [Finsupp.notMem_support_iff.mp hk]
  rw [partialTensorSynthesis_def, hc_sum, hd_sum]

/-- Every pair of finitely supported scalar sequences belongs to `tensorSynthesisDomain f g`. -/
theorem finsupp_mem_tensorSynthesisDomain (f : ℕ → H₁) (g : ℕ → H₂) (c d : ℕ →₀ ℂ) :
    ((c : ℕ → ℂ), (d : ℕ → ℂ)) ∈ tensorSynthesisDomain f g :=
  ⟨_, hasTensorSynthesis_finsupp f g c d⟩

@[simp, grind =] theorem tensorSynthesis_finsupp (f : ℕ → H₁) (g : ℕ → H₂) (c d : ℕ →₀ ℂ) :
    tensorSynthesis f g ⟨((c : ℕ → ℂ), (d : ℕ → ℂ)), finsupp_mem_tensorSynthesisDomain f g c d⟩ =
      HilbertTensor.tmul ℂ (c.sum fun k a ↦ a • f k) (d.sum fun k b ↦ b • g k) :=
  (hasTensorSynthesis_finsupp f g c d).tensorSynthesis_eq

private lemma coe_embDomain_succ_eq_seqRightShift (c : ℕ →₀ ℂ) :
    ⇑(c.embDomain ⟨Nat.succ, Nat.succ_injective⟩) = seqRightShift c := by
  let emb : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  ext n
  cases n with
  | zero =>
    have h0 : 0 ∉ Set.range emb := by simp [emb]
    simp [emb, Finsupp.embDomain_of_notMem_range _ _ _ h0]
  | succ k =>
    simpa [emb] using Finsupp.embDomain_apply_self emb c k

/-- Right-shifted finitely supported scalar sequences belong to `tensorSynthesisDomain f g`. -/
theorem pairRightShift_finsupp_mem_tensorSynthesisDomain (f : ℕ → H₁) (g : ℕ → H₂)
    (c d : ℕ →₀ ℂ) :
    pairRightShift ((c : ℕ → ℂ), (d : ℕ → ℂ)) ∈ tensorSynthesisDomain f g := by
  rw [pairRightShift_def, ← coe_embDomain_succ_eq_seqRightShift c,
    ← coe_embDomain_succ_eq_seqRightShift d]
  exact finsupp_mem_tensorSynthesisDomain f g _ _

@[simp, grind =] theorem tensorSynthesis_pairRightShift_finsupp (f : ℕ → H₁) (g : ℕ → H₂)
    (c d : ℕ →₀ ℂ) :
    tensorSynthesis f g ⟨pairRightShift ((c : ℕ → ℂ), (d : ℕ → ℂ)),
        pairRightShift_finsupp_mem_tensorSynthesisDomain f g c d⟩ =
      HilbertTensor.tmul ℂ (c.sum fun k a ↦ a • f (k + 1))
        (d.sum fun k b ↦ b • g (k + 1)) := by
  apply HasTensorSynthesis.tensorSynthesis_eq
  let emb : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  have h := hasTensorSynthesis_finsupp f g (c.embDomain emb) (d.embDomain emb)
  rw [coe_embDomain_succ_eq_seqRightShift, coe_embDomain_succ_eq_seqRightShift,
    Finsupp.sum_embDomain, Finsupp.sum_embDomain] at h
  exact h

private def spanTensorIncl (f : ℕ → H₁) (g : ℕ → H₂) :
    (spanSeq f) ⊗[ℂ] (spanSeq g) →ₗᵢ[ℂ] HilbertTensor ℂ H₁ H₂ :=
  Completion.toComplₗᵢ.comp (TensorProduct.mapInclIsometry (spanSeq f) (spanSeq g))

private lemma spanTensorIncl_tmul (f : ℕ → H₁) (g : ℕ → H₂)
    (x : spanSeq f) (y : spanSeq g) :
    spanTensorIncl f g (x ⊗ₜ[ℂ] y) = HilbertTensor.tmul ℂ (x : H₁) (y : H₂) := by
  rw [HilbertTensor.tmul_def]; rfl

private lemma exists_shifted_limit_and_norm_le {f : ℕ → H₁} {g : ℕ → H₂}
    {T₁ : Module.End ℂ (spanSeq f)} {T₂ : Module.End ℂ (spanSeq g)}
    (hT₁ : ∀ n : ℕ, ((T₁ ^ n) (spanElem f 0) : H₁) = f n)
    (hT₂ : ∀ n : ℕ, ((T₂ ^ n) (spanElem g 0) : H₂) = g n)
    (hBdd : Continuous (TensorProduct.map T₁ T₂)) :
    ∃ M_norm : ℝ, 0 ≤ M_norm ∧ ∀ {c d : ℕ → ℂ} {z : HilbertTensor ℂ H₁ H₂},
      HasTensorSynthesis f g c d z →
      ∃ w : HilbertTensor ℂ H₁ H₂,
        HasTensorSynthesis f g (seqRightShift c) (seqRightShift d) w ∧ ‖w‖ ≤ M_norm * ‖z‖ := by
  let : NormedSpace ℂ ((spanSeq f) ⊗[ℂ] (spanSeq g)) := InnerProductSpace.toNormedSpace
  let ι := spanTensorIncl f g
  let J : Completion ((spanSeq f) ⊗[ℂ] (spanSeq g)) →L[ℂ] HilbertTensor ℂ H₁ H₂ :=
    ι.toContinuousLinearMap.fromCompletion
  have hJ_norm : ∀ q : Completion ((spanSeq f) ⊗[ℂ] (spanSeq g)), ‖J q‖ = ‖q‖ := fun q ↦ by
    refine Completion.induction_on q
      (isClosed_eq (continuous_norm.comp J.continuous) continuous_norm) fun u ↦ ?_
    rw [ContinuousLinearMap.fromCompletion_apply_coe, Completion.norm_coe,
      LinearIsometry.coe_toContinuousLinearMap, ι.norm_map]
  let M : (spanSeq f) ⊗[ℂ] (spanSeq g) →L[ℂ] (spanSeq f) ⊗[ℂ] (spanSeq g) :=
    ⟨TensorProduct.map T₁ T₂, hBdd⟩
  let Mhat := M.completion
  refine ⟨‖M‖, norm_nonneg M, fun {c d z} hz ↦ ?_⟩
  let u : ℕ → (spanSeq f) ⊗[ℂ] (spanSeq g) := fun N ↦
    (∑ k ∈ Finset.range N, c k • spanElem f k) ⊗ₜ[ℂ]
      (∑ k ∈ Finset.range N, d k • spanElem g k)
  have hJu : ∀ N : ℕ, J (u N) = partialTensorSynthesis f g c d N := fun N ↦ by
    rw [ContinuousLinearMap.fromCompletion_apply_coe, LinearIsometry.coe_toContinuousLinearMap,
      spanTensorIncl_tmul, partialTensorSynthesis_def]
    simp
  have hJMu : ∀ N : ℕ, J (Mhat (u N)) =
      partialTensorSynthesis f g (seqRightShift c) (seqRightShift d) (N + 1) := fun N ↦ by
    rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.fromCompletion_apply_coe,
      LinearIsometry.coe_toContinuousLinearMap]
    change ι (TensorProduct.map T₁ T₂ (u N)) = _
    rw [TensorProduct.map_tmul, spanTensorIncl_tmul, partialTensorSynthesis_seqRightShift_succ,
      map_sum, map_sum]
    congr 1
    · rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [map_smul, Submodule.coe_smul_of_tower, coe_apply_spanElem_of_pow_zero hT₁]
    · rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [map_smul, Submodule.coe_smul_of_tower, coe_apply_spanElem_of_pow_zero hT₂]
  have hcauchy_ι : CauchySeq (fun N ↦ ι (u N)) := by
    have hfun : (fun N ↦ ι (u N)) = partialTensorSynthesis f g c d := funext fun N ↦ by
      rw [← LinearIsometry.coe_toContinuousLinearMap,
        ← ContinuousLinearMap.fromCompletion_apply_coe, hJu]
    rw [hfun]; exact (hasTensorSynthesis_iff.mp hz).cauchySeq
  have hcauchy_coe : CauchySeq (fun N ↦ (u N : Completion ((spanSeq f) ⊗[ℂ] (spanSeq g)))) := by
    rw [Metric.cauchySeq_iff] at hcauchy_ι ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hcauchy_ι ε hε
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    rw [Completion.dist_eq, ← ι.isometry.dist_eq]; exact hN₀ m hm n hn
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hcauchy_coe
  have hJq_lim : Tendsto (partialTensorSynthesis f g c d) atTop (𝓝 (J q)) :=
    ((J.continuous.tendsto q).comp hq).congr hJu
  have hJq : J q = z := tendsto_nhds_unique hJq_lim (hasTensorSynthesis_iff.mp hz)
  refine ⟨J (Mhat q), ?_, ?_⟩
  · rw [hasTensorSynthesis_iff, ← tendsto_add_atTop_iff_nat 1]
    exact (((J.comp Mhat).continuous.tendsto q).comp hq).congr hJMu
  · calc ‖J (Mhat q)‖ = ‖Mhat q‖ := hJ_norm (Mhat q)
      _ ≤ ‖Mhat‖ * ‖q‖ := Mhat.le_opNorm q
      _ = ‖M‖ * ‖z‖ := by rw [ContinuousLinearMap.norm_completion, ← hJ_norm q, hJq]

/-- Invariance of the synthesis domain `tensorSynthesisDomain f g` under `pairRightShift` when
`TensorProduct.map T₁ T₂` is continuous. -/
theorem pairRightShift_mem_tensorSynthesisDomain {f : ℕ → H₁} {g : ℕ → H₂}
    {T₁ : Module.End ℂ (spanSeq f)} {T₂ : Module.End ℂ (spanSeq g)}
    (hT₁ : ∀ n : ℕ, ((T₁ ^ n) (spanElem f 0) : H₁) = f n)
    (hT₂ : ∀ n : ℕ, ((T₂ ^ n) (spanElem g 0) : H₂) = g n)
    (hBdd : Continuous (TensorProduct.map T₁ T₂))
    {p : (ℕ → ℂ) × (ℕ → ℂ)} (hp : p ∈ tensorSynthesisDomain f g) :
    pairRightShift p ∈ tensorSynthesisDomain f g := by
  obtain ⟨_, _, hex⟩ := exists_shifted_limit_and_norm_le hT₁ hT₂ hBdd
  obtain ⟨z, hz⟩ := mem_tensorSynthesisDomain_iff.mp hp
  obtain ⟨w, hw, _⟩ := hex hz
  exact mem_tensorSynthesisDomain_iff.mpr ⟨w, hw⟩

/-- Invariance of the synthesis kernel `tensorSynthesisKernel f g` under `pairRightShift` when
`TensorProduct.map T₁ T₂` is continuous. -/
theorem pairRightShift_mem_tensorSynthesisKernel {f : ℕ → H₁} {g : ℕ → H₂}
    {T₁ : Module.End ℂ (spanSeq f)} {T₂ : Module.End ℂ (spanSeq g)}
    (hT₁ : ∀ n : ℕ, ((T₁ ^ n) (spanElem f 0) : H₁) = f n)
    (hT₂ : ∀ n : ℕ, ((T₂ ^ n) (spanElem g 0) : H₂) = g n)
    (hBdd : Continuous (TensorProduct.map T₁ T₂))
    {p : (ℕ → ℂ) × (ℕ → ℂ)} (hp : p ∈ tensorSynthesisKernel f g) :
    pairRightShift p ∈ tensorSynthesisKernel f g := by
  obtain ⟨_, _, hex⟩ := exists_shifted_limit_and_norm_le hT₁ hT₂ hBdd
  obtain ⟨w, hw, hnorm⟩ := hex (mem_tensorSynthesisKernel_iff.mp hp)
  rw [norm_zero, mul_zero] at hnorm
  have hw0 : w = 0 := norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg w))
  rw [mem_tensorSynthesisKernel_iff, pairRightShift_fst, pairRightShift_snd, ← hw0]
  exact hw

/-- Membership of the consecutive pure-tensor norm ratios
`k ↦ ‖tmul ℂ (f (k + 1)) (g (k + 1))‖ / ‖tmul ℂ (f k) (g k)‖` in `ℓ^∞(ℕ, ℝ)` when
`TensorProduct.map T₁ T₂` is continuous and `tmul ℂ (f k) (g k) ≠ 0` for all `k : ℕ`. -/
theorem memℓp_infty_norm_tmul_succ_div {f : ℕ → H₁} {g : ℕ → H₂}
    {T₁ : Module.End ℂ (spanSeq f)} {T₂ : Module.End ℂ (spanSeq g)}
    (hT₁ : ∀ n : ℕ, ((T₁ ^ n) (spanElem f 0) : H₁) = f n)
    (hT₂ : ∀ n : ℕ, ((T₂ ^ n) (spanElem g 0) : H₂) = g n)
    (hBdd : Continuous (TensorProduct.map T₁ T₂))
    (hnez : ∀ k : ℕ, HilbertTensor.tmul ℂ (f k) (g k) ≠ 0) :
    Memℓp (fun k : ℕ ↦
      ‖HilbertTensor.tmul ℂ (f (k + 1)) (g (k + 1))‖ /
        ‖HilbertTensor.tmul ℂ (f k) (g k)‖) ∞ := by
  obtain ⟨C, _, hC⟩ := (continuous_map_iff_exists_bound T₁ T₂).mp hBdd
  refine memℓp_infty ⟨C, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hpos : 0 < ‖HilbertTensor.tmul ℂ (f k) (g k)‖ := norm_pos_iff.mpr (hnez k)
  have hstep := hC (spanElem f k ⊗ₜ[ℂ] spanElem g k)
  rw [TensorProduct.map_tmul, apply_spanElem_of_pow_zero hT₁, apply_spanElem_of_pow_zero hT₂,
    TensorProduct.norm_tmul, TensorProduct.norm_tmul, norm_spanElem, norm_spanElem,
    norm_spanElem, norm_spanElem] at hstep
  have hdiv_nonneg : 0 ≤ ‖HilbertTensor.tmul ℂ (f (k + 1)) (g (k + 1))‖ /
      ‖HilbertTensor.tmul ℂ (f k) (g k)‖ := div_nonneg (norm_nonneg _) hpos.le
  dsimp only
  rw [Real.norm_of_nonneg hdiv_nonneg, div_le_iff₀ hpos, HilbertTensor.norm_tmul,
    HilbertTensor.norm_tmul]
  exact hstep

/-- Global norm bound `‖V(pairRightShift p)‖ ≤ K * ‖V(p)‖` across `tensorSynthesisDomain f g` when
`TensorProduct.map T₁ T₂` is continuous. -/
theorem norm_tensorSynthesis_pairRightShift_le {f : ℕ → H₁} {g : ℕ → H₂}
    {T₁ : Module.End ℂ (spanSeq f)} {T₂ : Module.End ℂ (spanSeq g)}
    (hT₁ : ∀ n : ℕ, ((T₁ ^ n) (spanElem f 0) : H₁) = f n)
    (hT₂ : ∀ n : ℕ, ((T₂ ^ n) (spanElem g 0) : H₂) = g n)
    (hBdd : Continuous (TensorProduct.map T₁ T₂)) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : tensorSynthesisDomain f g,
      ‖tensorSynthesis f g
          ⟨pairRightShift p.1, pairRightShift_mem_tensorSynthesisDomain hT₁ hT₂ hBdd p.2⟩‖ ≤
        K * ‖tensorSynthesis f g p‖ := by
  obtain ⟨M_norm, hM_nonneg, hex⟩ := exists_shifted_limit_and_norm_le hT₁ hT₂ hBdd
  refine ⟨M_norm + 1, by linarith, fun p ↦ ?_⟩
  obtain ⟨w, hw, hnorm⟩ := hex (hasTensorSynthesis_tensorSynthesis f g p)
  have hw_eq : tensorSynthesis f g
      ⟨pairRightShift p.1, pairRightShift_mem_tensorSynthesisDomain hT₁ hT₂ hBdd p.2⟩ = w :=
    hw.tensorSynthesis_eq
  rw [hw_eq]; nlinarith [norm_nonneg (tensorSynthesis f g p)]

/-- Necessary and sufficient finite-combination synthesis bound for continuity (boundedness) of
`TensorProduct.map T₁ T₂` on `(spanSeq f) ⊗[ℂ] (spanSeq g)`. -/
theorem continuous_map_iff_finsupp_tmul_bound {f : ℕ → H₁} {g : ℕ → H₂}
    {T₁ : Module.End ℂ (spanSeq f)} {T₂ : Module.End ℂ (spanSeq g)}
    (hT₁ : ∀ n : ℕ, ((T₁ ^ n) (spanElem f 0) : H₁) = f n)
    (hT₂ : ∀ n : ℕ, ((T₂ ^ n) (spanElem g 0) : H₂) = g n) :
    Continuous (TensorProduct.map T₁ T₂) ↔
      ∃ K : ℝ, 0 < K ∧ ∀ c d : ℕ →₀ ℂ,
        ‖HilbertTensor.tmul ℂ (c.sum fun k a ↦ a • f (k + 1))
            (d.sum fun k b ↦ b • g (k + 1))‖ ≤
          K * ‖HilbertTensor.tmul ℂ (c.sum fun k a ↦ a • f k)
            (d.sum fun k b ↦ b • g k)‖ := by
  refine ⟨fun hBdd ↦ ?_, fun ⟨K, hK_pos, hK⟩ ↦ ?_⟩
  · obtain ⟨K, hK_pos, hbound⟩ := norm_tensorSynthesis_pairRightShift_le hT₁ hT₂ hBdd
    refine ⟨K, hK_pos, fun c d ↦ ?_⟩
    have h := hbound ⟨((c : ℕ → ℂ), (d : ℕ → ℂ)), finsupp_mem_tensorSynthesisDomain f g c d⟩
    rwa [tensorSynthesis_pairRightShift_finsupp, tensorSynthesis_finsupp] at h
  · have hprod : ∀ (x : spanSeq f) (y : spanSeq g),
        ‖T₁ x‖ * ‖T₂ y‖ ≤ K * (‖x‖ * ‖y‖) := fun x y ↦ by
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp x.2
      obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp y.2
      have hx_eq : (c.sum fun k a ↦ a • spanElem f k) = x := by
        apply Subtype.ext; rw [Finsupp.sum, Submodule.coe_sum]; simpa [Finsupp.sum] using hc
      have hy_eq : (d.sum fun k b ↦ b • spanElem g k) = y := by
        apply Subtype.ext; rw [Finsupp.sum, Submodule.coe_sum]; simpa [Finsupp.sum] using hd
      have hTx : (T₁ x : H₁) = c.sum fun k a ↦ a • f (k + 1) := by
        rw [← hx_eq, Finsupp.sum, map_sum, Submodule.coe_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [map_smul, Submodule.coe_smul_of_tower, coe_apply_spanElem_of_pow_zero hT₁]
      have hTy : (T₂ y : H₂) = d.sum fun k b ↦ b • g (k + 1) := by
        rw [← hy_eq, Finsupp.sum, map_sum, Submodule.coe_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [map_smul, Submodule.coe_smul_of_tower, coe_apply_spanElem_of_pow_zero hT₂]
      have hcd := hK c d
      rwa [HilbertTensor.norm_tmul, HilbertTensor.norm_tmul, ← hTx, ← hTy, hc, hd] at hcd
    by_cases h1 : ∃ x₀ : spanSeq f, T₁ x₀ ≠ 0
    · by_cases h2 : ∃ y₀ : spanSeq g, T₂ y₀ ≠ 0
      · obtain ⟨x₀, hx₀⟩ := h1
        obtain ⟨y₀, hy₀⟩ := h2
        have hx₀_pos : 0 < ‖T₁ x₀‖ := norm_pos_iff.mpr hx₀
        have hy₀_pos : 0 < ‖T₂ y₀‖ := norm_pos_iff.mpr hy₀
        have hK_nonneg : 0 ≤ K := hK_pos.le
        let T₁L : spanSeq f →L[ℂ] spanSeq f :=
          T₁.mkContinuous (K * ‖y₀‖ / ‖T₂ y₀‖) fun x ↦ by
            rw [div_mul_eq_mul_div, le_div_iff₀ hy₀_pos]; linarith [hprod x y₀, hK_nonneg]
        let T₂L : spanSeq g →L[ℂ] spanSeq g :=
          T₂.mkContinuous (K * ‖x₀‖ / ‖T₁ x₀‖) fun y ↦ by
            rw [div_mul_eq_mul_div, le_div_iff₀ hx₀_pos]; nlinarith [hprod x₀ y]
        have hmap : ⇑(TensorProduct.mapL T₁L T₂L) = ⇑(TensorProduct.map T₁ T₂) := by
          ext u; simp [T₁L, T₂L]
        rw [← hmap]; exact (TensorProduct.mapL T₁L T₂L).continuous
      · push Not at h2
        have hT₂_zero : T₂ = 0 := LinearMap.ext h2
        rw [hT₂_zero, TensorProduct.map_zero_right]; exact continuous_zero
    · push Not at h1
      have hT₁_zero : T₁ = 0 := LinearMap.ext h1
      rw [hT₁_zero, TensorProduct.map_zero_left]; exact continuous_zero

/-- Equivalent formulation of the boundedness criterion directly in terms of `tensorSynthesis` and
`pairRightShift` on finitely supported scalar sequences. -/
theorem continuous_map_iff_tensorSynthesis_pairRightShift_bound {f : ℕ → H₁} {g : ℕ → H₂}
    {T₁ : Module.End ℂ (spanSeq f)} {T₂ : Module.End ℂ (spanSeq g)}
    (hT₁ : ∀ n : ℕ, ((T₁ ^ n) (spanElem f 0) : H₁) = f n)
    (hT₂ : ∀ n : ℕ, ((T₂ ^ n) (spanElem g 0) : H₂) = g n) :
    Continuous (TensorProduct.map T₁ T₂) ↔
      ∃ K : ℝ, 0 < K ∧ ∀ c d : ℕ →₀ ℂ,
        ‖tensorSynthesis f g ⟨pairRightShift ((c : ℕ → ℂ), (d : ℕ → ℂ)),
            pairRightShift_finsupp_mem_tensorSynthesisDomain f g c d⟩‖ ≤
          K * ‖tensorSynthesis f g
            ⟨((c : ℕ → ℂ), (d : ℕ → ℂ)), finsupp_mem_tensorSynthesisDomain f g c d⟩‖ := by
  simp_rw [tensorSynthesis_pairRightShift_finsupp, tensorSynthesis_finsupp]
  exact continuous_map_iff_finsupp_tmul_bound hT₁ hT₂

end TensorSynthesis

/-! ### 5. Infinite-Dimensional `ℓ²(ℕ, ℂ)` Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Canonical `ℕ`-indexed orthonormal Hilbert basis of `lp (fun _ : ℕ ↦ ℂ) 2`. -/
def stdLpBasis : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  HilbertBasis.ofRepr (.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))

/-- Unilateral shift endomorphism on `spanSeq stdLpBasis` inside `lp (fun _ : ℕ ↦ ℂ) 2`. -/
def stdLpSpanShift : Module.End ℂ (spanSeq stdLpBasis) :=
  (basisShift stdLpBasis).toLinearMap.restrict fun _ hx ↦
    map_mem_spanSeq_of_shift (basisShift stdLpBasis) (basisShift_apply_basis stdLpBasis) hx

private lemma pow_stdLpSpanShift_spanElem_zero (n : ℕ) :
    ((stdLpSpanShift ^ n) (spanElem stdLpBasis 0) : lp (fun _ : ℕ ↦ ℂ) 2) = stdLpBasis n :=
  pow_spanElem_zero_eq_iff.mpr (fun k ↦ Subtype.ext (basisShift_apply_basis stdLpBasis k)) n

private lemma continuous_map_stdLpSpanShift :
    Continuous (TensorProduct.map stdLpSpanShift stdLpSpanShift) := by
  let i : spanSeq stdLpBasis →ₗᵢ[ℂ] spanSeq stdLpBasis :=
    { toLinearMap := stdLpSpanShift, norm_map' := fun x ↦ norm_basisShift_apply stdLpBasis x }
  exact (TensorProduct.mapIsometry i i).isometry.continuous

/-- Joint infinite-dimensional `ℓ²(ℕ, ℂ)` non-vacuity witness for rescaled tensor representations:
`HilbertTensor ℂ ℓ² ℓ²` is infinite-dimensional, `stdLpBasis ⊗ stdLpBasis` is a linearly
independent `(1, 1)`-Hilbert frame with unit diagonal norms iteratively generated by the bounded
operator `TensorProduct.map stdLpSpanShift stdLpSpanShift`, while its rescaling preserves the
`16`-scaled lower frame inequality, fails the Bessel condition, and remains boundedly generated. -/
theorem rescaledSeq_stdLpBasis_nonvacuity :
    ¬ FiniteDimensional ℂ
        (HilbertTensor ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      LinearIndependent ℂ
        (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ (stdLpBasis p.1) (stdLpBasis p.2)) ∧
      IsHilbertFrame ℂ
        (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ (stdLpBasis p.1) (stdLpBasis p.2)) 1 1 ∧
      (∀ k : ℕ, (1 : ℝ) ≤ ‖HilbertTensor.tmul ℂ (stdLpBasis k) (stdLpBasis k)‖) ∧
      (∀ n : ℕ, ((stdLpSpanShift ^ n) (spanElem stdLpBasis 0) : lp (fun _ : ℕ ↦ ℂ) 2) =
        stdLpBasis n) ∧
      Continuous (TensorProduct.map stdLpSpanShift stdLpSpanShift) ∧
      (∀ z : HilbertTensor ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2),
        ENNReal.ofReal (16 * ‖z‖ ^ 2) ≤
          ∑' p : ℕ × ℕ, ENNReal.ofReal
            (‖⟪HilbertTensor.tmul ℂ (rescaledSeq stdLpBasis p.1)
                (rescaledSeq stdLpBasis p.2), z⟫_ℂ‖ ^ 2)) ∧
      (¬ ∃ B : ℝ, IsBesselFamily ℂ
        (fun k : ℕ ↦ HilbertTensor.tmul ℂ (rescaledSeq stdLpBasis k)
          (rescaledSeq stdLpBasis k)) B) ∧
      Continuous (TensorProduct.map (rescaledEnd stdLpBasis stdLpSpanShift)
        (rescaledEnd stdLpBasis stdLpSpanShift)) := by
  have hcoe : ⇑(stdLpBasis.tmul stdLpBasis) =
      fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ (stdLpBasis p.1) (stdLpBasis p.2) :=
    funext fun p ↦ stdLpBasis.tmul_apply stdLpBasis p
  have hli : LinearIndependent ℂ
      (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ (stdLpBasis p.1) (stdLpBasis p.2)) :=
    hcoe ▸ (stdLpBasis.tmul stdLpBasis).orthonormal.linearIndependent
  have hframe : IsHilbertFrame ℂ
      (fun p : ℕ × ℕ ↦ HilbertTensor.tmul ℂ (stdLpBasis p.1) (stdLpBasis p.2)) 1 1 :=
    hcoe ▸ isParsevalFrame_iff.mp (stdLpBasis.tmul stdLpBasis).isParsevalFrame
  have hnorm : ∀ k : ℕ, (1 : ℝ) ≤ ‖HilbertTensor.tmul ℂ (stdLpBasis k) (stdLpBasis k)‖ :=
    fun k ↦ by rw [HilbertTensor.norm_tmul, stdLpBasis.orthonormal.1 k, mul_one]
  refine ⟨fun _ ↦ ?_, hli, hframe, hnorm, pow_stdLpSpanShift_spanElem_zero,
    continuous_map_stdLpSpanShift, fun z ↦ ?_,
    not_exists_isBesselFamily_tmul_rescaledSeq_diag ⟨1, zero_lt_one, hnorm⟩,
    (continuous_map_rescaledEnd_iff stdLpSpanShift stdLpSpanShift).mp
      continuous_map_stdLpSpanShift⟩
  · have : Finite (ℕ × ℕ) := Cardinal.lt_aleph0_iff_finite.mp hli.lt_aleph0_of_finiteDimensional
    exact not_finite (ℕ × ℕ)
  · simpa using ofReal_sixteen_mul_le_tsum_rescaledSeq hframe z

/-- Joint infinite-dimensional `ℓ²(ℕ, ℂ)` non-vacuity witness for the synthesis domain, shift
invariance, and norm-ratio `ℓ^∞` bound on the infinite-support geometric scalar sequence
`k ↦ (2 : ℂ)⁻¹ ^ k`. -/
theorem tensorSynthesis_stdLpBasis_nonvacuity :
    ∃ c₀ : ℕ → ℂ,
      (∀ k : ℕ, c₀ k ≠ 0) ∧
      (c₀, c₀) ∈ tensorSynthesisDomain stdLpBasis stdLpBasis ∧
      pairRightShift (c₀, c₀) ∈ tensorSynthesisDomain stdLpBasis stdLpBasis ∧
      Memℓp (fun k : ℕ ↦
        ‖HilbertTensor.tmul ℂ (stdLpBasis (k + 1)) (stdLpBasis (k + 1))‖ /
          ‖HilbertTensor.tmul ℂ (stdLpBasis k) (stdLpBasis k)‖) ∞ := by
  let c₀ : ℕ → ℂ := fun k ↦ (2 : ℂ)⁻¹ ^ k
  have hc₀_ne : ∀ k : ℕ, c₀ k ≠ 0 := fun k ↦ pow_ne_zero k (inv_ne_zero two_ne_zero)
  have hsum : Summable (fun k : ℕ ↦ c₀ k • stdLpBasis k) := by
    refine Summable.of_norm ?_
    have hnorm : (fun k : ℕ ↦ ‖c₀ k • stdLpBasis k‖) = fun k : ℕ ↦ (1 / 2 : ℝ) ^ k := by
      ext k; rw [norm_smul, stdLpBasis.orthonormal.1 k, mul_one, norm_pow, norm_inv,
        Complex.norm_two, one_div]
    rw [hnorm]; exact summable_geometric_two
  obtain ⟨s, hs⟩ := hsum
  have hcont_tmul : Continuous
      (fun q : lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2 ↦ HilbertTensor.tmul ℂ q.1 q.2) := by
    have hfn : (fun q : lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2 ↦
        HilbertTensor.tmul ℂ q.1 q.2) =
        (Completion.coe' ∘ fun q ↦ q.1 ⊗ₜ[ℂ] q.2) := funext fun q ↦ HilbertTensor.tmul_def q.1 q.2
    rw [hfn]; exact (Completion.continuous_coe _).comp TensorProduct.continuous_tmul
  have hmem : (c₀, c₀) ∈ tensorSynthesisDomain stdLpBasis stdLpBasis :=
    mem_tensorSynthesisDomain_iff.mpr ⟨HilbertTensor.tmul ℂ s s, hasTensorSynthesis_iff.mpr
      ((hcont_tmul.tendsto (s, s)).comp (hs.tendsto_sum_nat.prodMk_nhds hs.tendsto_sum_nat))⟩
  have hnez : ∀ k : ℕ, HilbertTensor.tmul ℂ (stdLpBasis k) (stdLpBasis k) ≠ 0 := fun k h0 ↦ by
    have hn : ‖HilbertTensor.tmul ℂ (stdLpBasis k) (stdLpBasis k)‖ = 1 := by
      rw [HilbertTensor.norm_tmul, stdLpBasis.orthonormal.1 k, mul_one]
    rw [h0, norm_zero] at hn; exact zero_ne_one hn
  exact ⟨c₀, hc₀_ne, hmem,
    pairRightShift_mem_tensorSynthesisDomain pow_stdLpSpanShift_spanElem_zero
      pow_stdLpSpanShift_spanElem_zero continuous_map_stdLpSpanShift hmem,
    memℓp_infty_norm_tmul_succ_div pow_stdLpSpanShift_spanElem_zero
      pow_stdLpSpanShift_spanElem_zero continuous_map_stdLpSpanShift hnez⟩

end NonVacuityWitnesses

end Papers.arxiv_2308_11330
