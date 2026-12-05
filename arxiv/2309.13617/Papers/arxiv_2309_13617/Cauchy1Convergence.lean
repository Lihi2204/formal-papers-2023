module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher an William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Cauchy1Approx

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Problem 1 Repaired Smoothing and Convergence (`arXiv:2309.13617v1`)

Formalizes the Morozov-stopped Landweber convergence in `H^{σ̃}`, the repaired polynomial
smoothing schedule `i_*(δ) ~ μ⁻¹ (2/l)^{2σ̃} (log(M/δ))^{2σ̃+1}`, and the repaired Theorem 1.1
convergence results under `‖u_{+0} - u_{+0}^{δ̃}‖_{H^{σ+1}} → 0` (`fracCauchy.tex:458–463`).

All declarations live in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section` and use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Set
open scoped InnerProductSpace Real Topology

/-! ### 4. Repaired Smoothing and Repaired Theorem 1.1 -/

/-- Spectral embedding `S : H^{σ̃} →L[ℝ] H`, `S x = √μ x`, used to apply
`ContinuousLinearMap.tendsto_landweberIter_morozovStop`. -/
def smoothingScaleOp {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {μ σTilde : ℝ}
    (hμ_pos : 0 < μ) (hμ_le : ∀ j, μ ≤ (lam j) ^ σTilde) :
    b.HilbertScale (eigSqrt lam) (eigSqrt_pos hlam) σTilde →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ √μ • x.val
      map_add' := fun x y ↦ by rw [HilbertBasis.HilbertScale.val_add, smul_add]
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, HilbertBasis.HilbertScale.val_smul, smul_comm] }
    1
    (fun x ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖√μ • x.val‖ ^ 2 ≤ ‖x‖ ^ 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hμ_pos.le, ← b.hilbertScaleNorm_zero_exp (eigSqrt lam) x.val,
        hilbertScaleNorm_eigSqrt_sq b (fun j ↦ (hlam j).le),
        HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm,
        hilbertScaleNorm_eigSqrt_sq b (fun j ↦ (hlam j).le), ← tsum_mul_left]
      simp only [Real.rpow_zero, one_mul]
      have hs0 : Summable fun j ↦ μ * (b.repr x.val j) ^ 2 :=
        ((memHilbertScale_eigSqrt_iff b (fun j ↦ (hlam j).le) 0 x.val).mp
          (b.memHilbertScale_zero_exp _ x.val) |>.congr fun j ↦ by simp).mul_left μ
      have hsσ : Summable fun j ↦ (lam j) ^ σTilde * (b.repr x.val j) ^ 2 :=
        (memHilbertScale_eigSqrt_iff b (fun j ↦ (hlam j).le) σTilde x.val).mp x.mem
      exact hs0.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_right (hμ_le j) (sq_nonneg _)) hsσ)

@[simp]
theorem smoothingScaleOp_apply {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {μ σTilde : ℝ}
    (hμ_pos : 0 < μ) (hμ_le : ∀ j, μ ≤ (lam j) ^ σTilde)
    (x : b.HilbertScale (eigSqrt lam) (eigSqrt_pos hlam) σTilde) :
    smoothingScaleOp b hlam hμ_pos hμ_le x = √μ • x.val := by rfl

theorem opNorm_smoothingScaleOp_le_one {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    {μ σTilde : ℝ} (hμ_pos : 0 < μ) (hμ_le : ∀ j, μ ≤ (lam j) ^ σTilde) :
    ‖smoothingScaleOp b hlam hμ_pos hμ_le‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem ker_smoothingScaleOp_eq_bot {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    {μ σTilde : ℝ} (hμ_pos : 0 < μ) (hμ_le : ∀ j, μ ≤ (lam j) ^ σTilde) :
    LinearMap.ker (smoothingScaleOp b hlam hμ_pos hμ_le :
      b.HilbertScale (eigSqrt lam) (eigSqrt_pos hlam) σTilde →ₗ[ℝ] H) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have h1 : √μ • x.val = 0 := hx
  exact HilbertBasis.HilbertScale.ext
    ((smul_eq_zero.mp h1).resolve_left (Real.sqrt_pos.mpr hμ_pos).ne')

theorem repr_adjoint_smoothingScaleOp_val {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ι ℝ H)
    {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {μ σTilde : ℝ} (hμ_pos : 0 < μ)
    (hμ_le : ∀ j, μ ≤ (lam j) ^ σTilde)
    [CompleteSpace (b.HilbertScale (eigSqrt lam) (eigSqrt_pos hlam) σTilde)]
    (y : H) (j : ι) :
    b.repr ((smoothingScaleOp b hlam hμ_pos hμ_le).adjoint y).val j =
      √μ * (lam j) ^ (-σTilde) * b.repr y j := by
  let S := smoothingScaleOp b hlam hμ_pos hμ_le
  let ej : b.HilbertScale (eigSqrt lam) (eigSqrt_pos hlam) σTilde :=
    ⟨b j, b.memHilbertScale_basis (eigSqrt lam) σTilde j⟩
  have hinner : ⟪S.adjoint y, ej⟫_ℝ = √μ * b.repr y j := by
    rw [ContinuousLinearMap.adjoint_inner_left, smoothingScaleOp_apply]
    dsimp only [ej]; rw [inner_smul_right, real_inner_comm, ← b.repr_apply_apply]
  have hseries : ⟪S.adjoint y, ej⟫_ℝ = (lam j) ^ σTilde * b.repr (S.adjoint y).val j := by
    classical
    rw [HilbertBasis.HilbertScale.inner_def, tsum_eq_single j]
    · rw [eigSqrt_rpow_two_mul (hlam j).le σTilde]
      simp [ej, b.repr_self, lp.single_apply]
    · intro i hi
      simp [ej, b.repr_self, lp.single_apply, Pi.single_eq_of_ne hi]
  calc b.repr (S.adjoint y).val j
      = (lam j) ^ (-σTilde) * ((lam j) ^ σTilde * b.repr (S.adjoint y).val j) := by
        rw [← mul_assoc, ← Real.rpow_add (hlam j), neg_add_cancel, Real.rpow_zero, one_mul]
    _ = (lam j) ^ (-σTilde) * (√μ * b.repr y j) := by rw [← hseries, hinner]
    _ = √μ * (lam j) ^ (-σTilde) * b.repr y j := by ring

theorem landweberIter_smoothingScaleOp_val {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ι ℝ H)
    {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {μ σTilde : ℝ} (hμ_pos : 0 < μ)
    (hμ_le : ∀ j, μ ≤ (lam j) ^ σTilde)
    (hbd : ∃ C, ∀ j, |μ * (lam j) ^ (-σTilde)| ≤ C :=
      bounded_smoothingWeights hlam hμ_pos hμ_le)
    [CompleteSpace (b.HilbertScale (eigSqrt lam) (eigSqrt_pos hlam) σTilde)]
    (uPlus0Delta : H) (i : ℕ) :
    ((smoothingScaleOp b hlam hμ_pos hμ_le).landweberIter 0 (√μ • uPlus0Delta) 0 i).val =
      smoothingIter (smoothingOp b lam μ σTilde hbd) uPlus0Delta i := by
  induction i with
  | zero =>
      rw [ContinuousLinearMap.landweberIter_zero, HilbertBasis.HilbertScale.val_zero,
        smoothingIter_zero]
  | succ i ih =>
      set x := (smoothingScaleOp b hlam hμ_pos hμ_le).landweberIter 0 (√μ • uPlus0Delta) 0 i
      rw [ContinuousLinearMap.landweberIter_succ, ContinuousLinearMap.landweberStep_def,
        zero_add, HilbertBasis.HilbertScale.val_add, smoothingIter_succ, ← ih]
      apply b.repr.injective; ext j
      rw [map_add, lp.coeFn_add, Pi.add_apply, repr_adjoint_smoothingScaleOp_val,
        smoothingScaleOp_apply, ← smul_sub, map_smul, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, map_sub, lp.coeFn_sub, Pi.sub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
        repr_smoothingOp, map_sub, lp.coeFn_sub, Pi.sub_apply]
      have hsq : √μ * (lam j) ^ (-σTilde) * (√μ * (b.repr uPlus0Delta j - b.repr x.val j)) =
          -(μ * (lam j) ^ (-σTilde) * (b.repr x.val j - b.repr uPlus0Delta j)) := by
        calc _ = -(√μ * √μ * (lam j) ^ (-σTilde) * (b.repr x.val j - b.repr uPlus0Delta j)) := by
              ring
          _ = _ := by rw [Real.mul_self_sqrt hμ_pos.le]
      linarith

theorem memHilbertScale_smoothingIter {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ι ℝ H)
    {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {c : ℝ} (hc : 0 < c) (hlow : ∀ j, c ≤ lam j)
    {μ σTilde : ℝ} (hμ_pos : 0 < μ) (hσ_nn : 0 ≤ σTilde) (hμ_le : ∀ j, μ ≤ (lam j) ^ σTilde)
    (hbd : ∃ C, ∀ j, |μ * (lam j) ^ (-σTilde)| ≤ C :=
      bounded_smoothingWeights hlam hμ_pos hμ_le)
    (uPlus0Delta : H) (i : ℕ) :
    b.MemHilbertScale (eigSqrt lam) σTilde
      (smoothingIter (smoothingOp b lam μ σTilde hbd) uPlus0Delta i) := by
  have : CompleteSpace (b.HilbertScale (eigSqrt lam) (eigSqrt_pos hlam) σTilde) :=
    HilbertBasis.HilbertScale.completeSpace b (eigSqrt lam) (eigSqrt_pos hlam)
      (Real.sqrt_pos.mpr hc)
      (fun j ↦ (eigSqrt_apply lam j).symm ▸ Real.sqrt_le_sqrt (hlow j)) hσ_nn
  rw [← landweberIter_smoothingScaleOp_val b hlam hμ_pos hμ_le hbd uPlus0Delta i]
  exact ((smoothingScaleOp b hlam hμ_pos hμ_le).landweberIter 0 (√μ • uPlus0Delta) 0 i).mem

/-- Morozov discrepancy stopping index in `H` for `smoothingIter A uPlus0Delta` with residual
threshold `τ`: the least `k : ℕ` satisfying `‖uPlus0Delta - v^{(k)}‖ < τ` (totalized to `0`). -/
def morozovSmoothingStop {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (uPlus0Delta : H) (τ : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, ‖uPlus0Delta - smoothingIter A uPlus0Delta k‖ < τ
    then Nat.find h else 0

theorem morozovSmoothingStop_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (uPlus0Delta : H) (τ : ℝ) :
    morozovSmoothingStop A uPlus0Delta τ = by
      classical
      exact if h : ∃ k : ℕ, ‖uPlus0Delta - smoothingIter A uPlus0Delta k‖ < τ
        then Nat.find h else 0 := by rfl

theorem morozovSmoothingStop_eq {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    {μ σTilde : ℝ} (hμ_pos : 0 < μ) (hμ_le : ∀ j, μ ≤ (lam j) ^ σTilde)
    (hbd : ∃ C, ∀ j, |μ * (lam j) ^ (-σTilde)| ≤ C :=
      bounded_smoothingWeights hlam hμ_pos hμ_le)
    [CompleteSpace (b.HilbertScale (eigSqrt lam) (eigSqrt_pos hlam) σTilde)]
    (uPlus0Delta : H) (τ : ℝ)
    (hex : ∃ k : ℕ, ‖uPlus0Delta -
      smoothingIter (smoothingOp b lam μ σTilde hbd) uPlus0Delta k‖ < τ) :
    morozovSmoothingStop (smoothingOp b lam μ σTilde hbd) uPlus0Delta τ =
      (smoothingScaleOp b hlam hμ_pos hμ_le).morozovStop 0 (√μ • uPlus0Delta) 0 (√μ * τ) := by
  classical
  have hrt : 0 < √μ := Real.sqrt_pos.mpr hμ_pos
  have heq : ∀ k : ℕ,
      (‖uPlus0Delta - smoothingIter (smoothingOp b lam μ σTilde hbd) uPlus0Delta k‖ < τ) ↔
      (‖√μ • uPlus0Delta - (0 + smoothingScaleOp b hlam hμ_pos hμ_le
        ((smoothingScaleOp b hlam hμ_pos hμ_le).landweberIter 0 (√μ • uPlus0Delta) 0 k))‖ <
        √μ * τ) := fun k ↦ by
    rw [zero_add, smoothingScaleOp_apply,
      landweberIter_smoothingScaleOp_val b hlam hμ_pos hμ_le hbd uPlus0Delta k,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hrt]
    exact (mul_lt_mul_iff_right₀ hrt).symm
  have hex2 :
      ∃ k : ℕ, ‖√μ • uPlus0Delta - (0 + smoothingScaleOp b hlam hμ_pos hμ_le
        ((smoothingScaleOp b hlam hμ_pos hμ_le).landweberIter 0 (√μ • uPlus0Delta) 0 k))‖ <
        √μ * τ :=
    let ⟨k, hk⟩ := hex; ⟨k, (heq k).mp hk⟩
  let S := smoothingScaleOp b hlam hμ_pos hμ_le
  refine le_antisymm ?_ ?_
  · rw [morozovSmoothingStop_def, dite_eq_left hex]
    exact Nat.find_min' hex
      ((heq _).mpr (S.norm_affineResidual_landweberIter_morozovStop_lt hex2))
  · refine S.morozovStop_le_of_lt ((heq _).mp ?_)
    rw [morozovSmoothingStop_def, dite_eq_left hex]
    exact Nat.find_spec hex

/-- **Morozov-stopped Landweber convergence in `H^{σ̃}`:** for `u_{+0} ∈ H^{σ̃}`,
`‖u_{+0}^δ - u_{+0}‖_{L^2} ≤ δ`, and any `τ > 1`, `v^{(i_{stop}(δ))} → u_{+0}` in `H^{σ̃}` via
`ContinuousLinearMap.tendsto_landweberIter_morozovStop`. -/
theorem tendsto_morozov_smoothing_hilbertScale {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ι ℝ H)
    {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {c : ℝ} (hc : 0 < c) (hlow : ∀ j, c ≤ lam j)
    {μ σTilde tau : ℝ} (hμ_pos : 0 < μ) (hσ_nn : 0 ≤ σTilde)
    (hμ_le : ∀ j, μ ≤ (lam j) ^ σTilde) (htau : 1 < tau)
    (hbd : ∃ C, ∀ j, |μ * (lam j) ^ (-σTilde)| ≤ C :=
      bounded_smoothingWeights hlam hμ_pos hμ_le)
    {uPlus0 : H} (hu0 : b.MemHilbertScale (eigSqrt lam) σTilde uPlus0)
    {uPlus0Delta : ℝ → H} (hnoise : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖uPlus0Delta δ - uPlus0‖ ≤ δ) :
    Tendsto (fun δ ↦ b.hilbertScaleNorm (eigSqrt lam) σTilde
      (smoothingIter (smoothingOp b lam μ σTilde hbd) (uPlus0Delta δ)
        (morozovSmoothingStop (smoothingOp b lam μ σTilde hbd) (uPlus0Delta δ) (tau * δ)) -
          uPlus0)) (𝓝[>] 0) (𝓝 0) := by
  have : CompleteSpace (b.HilbertScale (eigSqrt lam) (eigSqrt_pos hlam) σTilde) :=
    HilbertBasis.HilbertScale.completeSpace b (eigSqrt lam) (eigSqrt_pos hlam)
      (Real.sqrt_pos.mpr hc)
      (fun j ↦ (eigSqrt_apply lam j).symm ▸ Real.sqrt_le_sqrt (hlow j)) hσ_nn
  let S := smoothingScaleOp b hlam hμ_pos hμ_le
  have hS : ‖S‖ ≤ 1 := opNorm_smoothingScaleOp_le_one b hlam hμ_pos hμ_le
  let xStar : b.HilbertScale (eigSqrt lam) (eigSqrt_pos hlam) σTilde := ⟨uPlus0, hu0⟩
  have hrt : 0 < √μ := Real.sqrt_pos.mpr hμ_pos
  have hdiv : Tendsto (fun t : ℝ ↦ t / √μ) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact div_pos ht hrt⟩
    simpa [zero_div] using ((continuous_id.div_const √μ).tendsto 0).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun δ : ℝ ↦ √μ * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, by filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ); exact mul_pos hrt hδ⟩
    simpa [mul_zero] using ((continuous_id.const_mul √μ).tendsto 0).mono_left nhdsWithin_le_nhds
  let yδ : ℝ → H := fun t ↦ √μ • uPlus0Delta (t / √μ)
  have hyδ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖yδ t - (0 + S xStar)‖ ≤ t := by
    filter_upwards [hdiv.eventually hnoise, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    dsimp only [yδ]
    rw [zero_add, smoothingScaleOp_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hrt]
    calc √μ * ‖uPlus0Delta (t / √μ) - uPlus0‖ ≤ √μ * (t / √μ) :=
          mul_le_mul_of_nonneg_left ht hrt.le
      _ = t := mul_div_cancel₀ t hrt.ne'
  have hlim := S.tendsto_landweberIter_morozovStop hS 0 0 xStar htau hyδ
  have hker : (LinearMap.ker (S :
      b.HilbertScale (eigSqrt lam) (eigSqrt_pos hlam) σTilde →ₗ[ℝ] H)).starProjection
      (0 - xStar) = 0 := by
    let K := LinearMap.ker (S : b.HilbertScale (eigSqrt lam) (eigSqrt_pos hlam) σTilde →ₗ[ℝ] H)
    have hK : K = ⊥ := ker_smoothingScaleOp_eq_bot b hlam hμ_pos hμ_le
    have hmem : K.starProjection (0 - xStar) ∈ (⊥ : Submodule ℝ _) := by
      rw [← hK, Submodule.starProjection_apply]; exact (K.orthogonalProjectionOnto (0 - xStar)).2
    exact (Submodule.mem_bot ℝ).mp hmem
  rw [hker, add_zero] at hlim
  have hnorm := ((hlim.comp hmul).sub (tendsto_const_nhds (x := xStar))).norm
  rw [sub_self, norm_zero] at hnorm
  refine hnorm.congr' ?_
  filter_upwards [hnoise, self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ)
  have hδ_sc : ‖√μ • uPlus0Delta δ - (0 + S xStar)‖ ≤ √μ * δ := by
    rw [zero_add, smoothingScaleOp_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hrt]
    exact mul_le_mul_of_nonneg_left hδ hrt.le
  obtain ⟨k, hk⟩ :=
    S.exists_norm_affineResidual_landweberIter_lt hS 0 hδ_sc htau (mul_pos hrt hδ0)
  have hex : ∃ k : ℕ, ‖uPlus0Delta δ - smoothingIter (smoothingOp b lam μ σTilde hbd)
      (uPlus0Delta δ) k‖ < tau * δ := by
    refine ⟨k, ?_⟩
    rw [zero_add, smoothingScaleOp_apply,
      landweberIter_smoothingScaleOp_val b hlam hμ_pos hμ_le hbd, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos hrt, show tau * (√μ * δ) = √μ * (tau * δ) by ring] at hk
    exact (mul_lt_mul_iff_right₀ hrt).mp hk
  dsimp only [Function.comp_def, yδ, S]
  rw [mul_div_cancel_left₀ δ hrt.ne', show tau * (√μ * δ) = √μ * (tau * δ) by ring,
    HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm, HilbertBasis.HilbertScale.val_sub,
    ← morozovSmoothingStop_eq b hlam hμ_pos hμ_le hbd (uPlus0Delta δ) (tau * δ) hex,
    landweberIter_smoothingScaleOp_val b hlam hμ_pos hμ_le hbd]

section ScheduleHelpers

private lemma rpow_mul_exp_neg_le {σTilde x : ℝ} (hσ : 0 < σTilde) (hx : 0 ≤ x) :
    x ^ σTilde * Real.exp (-x) ≤ (Nat.ceil σTilde).factorial := by
  by_cases hx1 : x ≤ 1
  · have hfac : (1 : ℝ) ≤ (Nat.ceil σTilde).factorial := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (Real.rpow_le_one hx hx1 hσ.le)).trans
      ((Real.exp_le_one_iff.mpr (by linarith)).trans hfac)
  · push Not at hx1
    have hm : x ^ σTilde ≤ x ^ (Nat.ceil σTilde : ℕ) := by
      simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hx1.le (Nat.le_ceil σTilde)
    have hfac_pos : (0 : ℝ) < (Nat.ceil σTilde).factorial := by
      exact_mod_cast Nat.factorial_pos _
    have hexp : x ^ (Nat.ceil σTilde) ≤ (Nat.ceil σTilde).factorial * Real.exp x :=
      ((div_le_iff₀ hfac_pos).mp (Real.pow_div_factorial_le_exp x hx (Nat.ceil σTilde))).trans_eq
        (mul_comm _ _)
    have hprod : x ^ (Nat.ceil σTilde) * Real.exp (-x) ≤ (Nat.ceil σTilde).factorial := by
      rw [Real.exp_neg]
      calc x ^ (Nat.ceil σTilde) * (Real.exp x)⁻¹
          ≤ ((Nat.ceil σTilde).factorial * Real.exp x) * (Real.exp x)⁻¹ :=
            mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr (Real.exp_pos _).le)
        _ = (Nat.ceil σTilde).factorial := by
            rw [mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), mul_one]
    exact (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans hprod

private lemma smoothing_schedule_mode_bound {lam_j l μ σTilde M δ : ℝ}
    (hlam : 0 < lam_j) (hl : 0 < l) (hσ : 0 < σTilde) (hμ : 0 < μ) (hμ_le : μ ≤ lam_j ^ σTilde)
    (hδ : 0 < δ) (hM : 0 < M) (hL : 1 ≤ Real.log (M / δ)) (i : ℕ)
    (hi : μ⁻¹ * (2 / l) ^ (2 * σTilde) * (Real.log (M / δ)) ^ (2 * σTilde + 1) ≤ (i : ℝ)) :
    lam_j ^ (σTilde / 2) * (1 - μ * lam_j ^ (-σTilde)) ^ i * Real.exp (-√lam_j * l) ≤
        (2 / l) ^ σTilde * (Nat.ceil σTilde).factorial * (δ / M) ∧
      lam_j ^ (σTilde / 2) * (1 - (1 - μ * lam_j ^ (-σTilde)) ^ i) ≤ √((i : ℝ) * μ) := by
  have hx0 : 0 ≤ μ * lam_j ^ (-σTilde) := mul_nonneg hμ.le (Real.rpow_nonneg hlam.le _)
  have hx1 : μ * lam_j ^ (-σTilde) ≤ 1 := by
    rw [Real.rpow_neg hlam.le, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ hμ_le (Real.rpow_pos_of_pos hlam _).le
  have h1x_nn : 0 ≤ 1 - μ * lam_j ^ (-σTilde) := sub_nonneg.mpr hx1
  have hpow_le1 : (1 - μ * lam_j ^ (-σTilde)) ^ i ≤ 1 := pow_le_one₀ h1x_nn (by linarith)
  have hlam_rt : lam_j ^ (σTilde / 2) = (√lam_j) ^ σTilde := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le]; congr 1; ring
  have hs_pos : 0 < √lam_j := Real.sqrt_pos.mpr hlam
  refine ⟨?_, ?_⟩
  · let s₀ : ℝ := (2 / l) * Real.log (M / δ)
    have hs₀ : 0 < s₀ := mul_pos (div_pos (by norm_num) hl) (by linarith)
    by_cases hs : s₀ ≤ √lam_j
    · let x : ℝ := √lam_j * l / 2
      have hx_ge : Real.log (M / δ) ≤ x := by
        dsimp only [x, s₀] at hs ⊢
        have h1 := mul_le_mul_of_nonneg_right hs hl.le
        rw [show (2 / l * Real.log (M / δ)) * l = 2 * Real.log (M / δ) by field_simp [hl.ne']] at h1
        linarith
      have hfac := rpow_mul_exp_neg_le hσ (by linarith : 0 ≤ x)
      have hs_eq : √lam_j = (2 / l) * x := by dsimp only [x]; field_simp [hl.ne']
      have hexp_eq : Real.exp (-√lam_j * l) = Real.exp (-x) * Real.exp (-x) := by
        rw [← Real.exp_add]; congr 1; dsimp only [x]; ring
      have hexp_dm : Real.exp (-x) ≤ δ / M := by
        calc Real.exp (-x) ≤ Real.exp (-Real.log (M / δ)) := Real.exp_le_exp.mpr (by linarith)
          _ = δ / M := by rw [Real.exp_neg, Real.exp_log (div_pos hM hδ), inv_div]
      calc lam_j ^ (σTilde / 2) * (1 - μ * lam_j ^ (-σTilde)) ^ i * Real.exp (-√lam_j * l)
          ≤ (√lam_j) ^ σTilde * 1 * Real.exp (-√lam_j * l) := by
            rw [hlam_rt]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le1
              (Real.rpow_nonneg hs_pos.le _)) (Real.exp_pos _).le
        _ = (2 / l) ^ σTilde * (x ^ σTilde * Real.exp (-x)) * Real.exp (-x) := by
            rw [mul_one, hexp_eq, hs_eq, Real.mul_rpow (by positivity) (by linarith : 0 ≤ x)]
            ring
        _ ≤ (2 / l) ^ σTilde * (Nat.ceil σTilde).factorial * (δ / M) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfac (by positivity)) hexp_dm
              (Real.exp_pos _).le (by positivity)
    · push Not at hs
      have hsl_eq : √lam_j = (1 / l) * (√lam_j * l) := by field_simp [hl.ne']
      have hlow_f : (√lam_j) ^ σTilde * Real.exp (-√lam_j * l) ≤
          (2 / l) ^ σTilde * (Nat.ceil σTilde).factorial := by
        have hfac := rpow_mul_exp_neg_le hσ (mul_nonneg hs_pos.le hl.le)
        have h12 : (1 / l) ^ σTilde ≤ (2 / l) ^ σTilde :=
          Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (by norm_num) hl.le) hσ.le
        calc (√lam_j) ^ σTilde * Real.exp (-√lam_j * l)
            = (1 / l) ^ σTilde * ((√lam_j * l) ^ σTilde * Real.exp (-(√lam_j * l))) := by
              conv_lhs => arg 1; rw [hsl_eq, Real.mul_rpow (by positivity) (by positivity)]
              rw [neg_mul]; ring
          _ ≤ (2 / l) ^ σTilde * (Nat.ceil σTilde).factorial :=
              mul_le_mul h12 hfac (by positivity) (by positivity)
      have hlam_ge : s₀ ^ (-2 * σTilde) ≤ lam_j ^ (-σTilde) := by
        rw [show lam_j ^ (-σTilde) = (√lam_j) ^ (-2 * σTilde) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le]; congr 1; ring]
        exact Real.rpow_le_rpow_of_nonpos hs_pos hs.le (by linarith)
      have hs0_pow : s₀ ^ (-2 * σTilde) =
          (2 / l) ^ (-2 * σTilde) * (Real.log (M / δ)) ^ (-2 * σTilde) := by
        dsimp only [s₀]
        exact Real.mul_rpow (div_pos (by norm_num) hl).le (by linarith)
      have hexp_arg : Real.log (M / δ) ≤ (i : ℝ) * (μ * lam_j ^ (-σTilde)) := by
        have hmul_ge : (i : ℝ) * (μ * s₀ ^ (-2 * σTilde)) ≤ (i : ℝ) * (μ * lam_j ^ (-σTilde)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlam_ge hμ.le) (Nat.cast_nonneg _)
        have hcancel : (μ⁻¹ * (2 / l) ^ (2 * σTilde) * (Real.log (M / δ)) ^ (2 * σTilde + 1)) *
            (μ * s₀ ^ (-2 * σTilde)) = Real.log (M / δ) := by
          rw [hs0_pow]
          have h1 : (2 / l) ^ (2 * σTilde) * (2 / l) ^ (-2 * σTilde) = 1 := by
            rw [← Real.rpow_add (div_pos (by norm_num) hl),
              show 2 * σTilde + -2 * σTilde = 0 by ring, Real.rpow_zero]
          have h2 : (Real.log (M / δ)) ^ (2 * σTilde + 1) * (Real.log (M / δ)) ^ (-2 * σTilde) =
              Real.log (M / δ) := by
            rw [← Real.rpow_add (by linarith), show 2 * σTilde + 1 + -2 * σTilde = 1 by ring,
              Real.rpow_one]
          calc _ = (μ⁻¹ * μ) * ((2 / l) ^ (2 * σTilde) * (2 / l) ^ (-2 * σTilde)) *
                ((Real.log (M / δ)) ^ (2 * σTilde + 1) * (Real.log (M / δ)) ^ (-2 * σTilde)) := by
                ring
            _ = Real.log (M / δ) := by rw [inv_mul_cancel₀ hμ.ne', h1, h2, one_mul, one_mul]
        exact hcancel ▸ (mul_le_mul_of_nonneg_right hi
          (mul_nonneg hμ.le (Real.rpow_nonneg hs₀.le _))).trans hmul_ge
      have hpow_dm : (1 - μ * lam_j ^ (-σTilde)) ^ i ≤ δ / M := by
        calc (1 - μ * lam_j ^ (-σTilde)) ^ i ≤ Real.exp (-(i : ℝ) * (μ * lam_j ^ (-σTilde))) :=
              one_sub_pow_le_exp_neg_mul hx1 i
          _ ≤ Real.exp (-Real.log (M / δ)) := Real.exp_le_exp.mpr (by linarith)
          _ = δ / M := by rw [Real.exp_neg, Real.exp_log (div_pos hM hδ), inv_div]
      calc lam_j ^ (σTilde / 2) * (1 - μ * lam_j ^ (-σTilde)) ^ i * Real.exp (-√lam_j * l)
          = ((√lam_j) ^ σTilde * Real.exp (-√lam_j * l)) * (1 - μ * lam_j ^ (-σTilde)) ^ i := by
            rw [hlam_rt]; ring
        _ ≤ ((2 / l) ^ σTilde * (Nat.ceil σTilde).factorial) * (δ / M) :=
            mul_le_mul hlow_f hpow_dm (pow_nonneg h1x_nn _) (by positivity)
  · have hbd := one_sub_one_sub_pow_bounds hx0 hx1 i
    refine (sq_le_sq₀ (mul_nonneg (Real.rpow_nonneg hlam.le _) hbd.1) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, rpow_half_sq hlam.le, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hμ.le)]
    calc lam_j ^ σTilde * (1 - (1 - μ * lam_j ^ (-σTilde)) ^ i) ^ 2
        ≤ lam_j ^ σTilde * (1 * ((i : ℝ) * (μ * lam_j ^ (-σTilde)))) :=
          mul_le_mul_of_nonneg_left (by nlinarith [hbd.1, hbd.2.1, hbd.2.2])
            (Real.rpow_nonneg hlam.le _)
      _ = (i : ℝ) * μ * (lam_j ^ σTilde * lam_j ^ (-σTilde)) := by ring
      _ = (i : ℝ) * μ := by rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, mul_one]

end ScheduleHelpers

/-- **Quantitative Landweber smoothing bound (`H^{σ̃}` norm):** for `i ≥ μ⁻¹ (2/l)^{2σ̃}
(log(M/δ))^{2σ̃+1}` and `‖u_+(·,l)‖ ≤ M`, `smoothingIter A u_{+0}^δ i - u_{+0} ∈ H^{σ̃}` with
error `≤ (2/l)^{σ̃} ⌈σ̃⌉! δ + √(i μ) ‖u_{+0}^δ - u_{+0}‖`. -/
theorem repaired_landweber_schedule_bound {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    {μ σTilde l M δ : ℝ} (hσ : 0 < σTilde) (hl : 0 < l) (hμ : 0 < μ)
    (hμ_le : ∀ j, μ ≤ (lam j) ^ σTilde) (hδ : 0 < δ) (hM : 0 < M) (hL : 1 ≤ Real.log (M / δ))
    (hbd : ∃ C, ∀ j, |μ * (lam j) ^ (-σTilde)| ≤ C :=
      bounded_smoothingWeights hlam hμ hμ_le)
    {uPlus0 uPlus_l : H}
    (huPlus_l : ∀ j, b.repr uPlus_l j = b.repr uPlus0 j * Real.exp (√(lam j) * l))
    (hM_bd : ‖uPlus_l‖ ≤ M) (uPlus0Delta : H) {i : ℕ}
    (hi : μ⁻¹ * (2 / l) ^ (2 * σTilde) * (Real.log (M / δ)) ^ (2 * σTilde + 1) ≤ (i : ℝ)) :
    b.MemHilbertScale (eigSqrt lam) σTilde
        (smoothingIter (smoothingOp b lam μ σTilde hbd) uPlus0Delta i - uPlus0) ∧
      b.hilbertScaleNorm (eigSqrt lam) σTilde
        (smoothingIter (smoothingOp b lam μ σTilde hbd) uPlus0Delta i - uPlus0) ≤
        (2 / l) ^ σTilde * (Nat.ceil σTilde).factorial * δ +
          √((i : ℝ) * μ) * ‖uPlus0Delta - uPlus0‖ := by
  have hlam_nn : ∀ j, 0 ≤ lam j := fun j ↦ (hlam j).le
  let c₁ : ℝ := (2 / l) ^ σTilde * (Nat.ceil σTilde).factorial * (δ / M)
  let c₂ : ℝ := √((i : ℝ) * μ)
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := Real.sqrt_nonneg _
  have hres := hilbertScaleNorm_le_add_of_repr_le b hlam_nn hc₁ hc₂
    (b.memHilbertScale_zero_exp (eigSqrt lam) uPlus_l)
    (b.memHilbertScale_zero_exp (eigSqrt lam) (uPlus0Delta - uPlus0))
    (z := smoothingIter (smoothingOp b lam μ σTilde hbd) uPlus0Delta i - uPlus0) fun j ↦ by
      have hm := smoothing_schedule_mode_bound (hlam j) hl hσ hμ (hμ_le j) hδ hM hL i hi
      have hrepr_sub :
          b.repr (smoothingIter (smoothingOp b lam μ σTilde hbd) uPlus0Delta i - uPlus0) j =
          (1 - (1 - μ * (lam j) ^ (-σTilde)) ^ i) * b.repr (uPlus0Delta - uPlus0) j -
            (1 - μ * (lam j) ^ (-σTilde)) ^ i * Real.exp (-√(lam j) * l) * b.repr uPlus_l j := by
        rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_smoothingIter, map_sub, lp.coeFn_sub,
          Pi.sub_apply, huPlus_l j, neg_mul, Real.exp_neg]
        field_simp [Real.exp_ne_zero _]; ring
      have hx0 : 0 ≤ μ * (lam j) ^ (-σTilde) :=
        mul_nonneg hμ.le (Real.rpow_nonneg (hlam_nn j) _)
      have hx1 : μ * (lam j) ^ (-σTilde) ≤ 1 := by
        rw [Real.rpow_neg (hlam_nn j), ← div_eq_mul_inv]
        exact div_le_one_of_le₀ (hμ_le j) (Real.rpow_pos_of_pos (hlam j) _).le
      have h1m : 0 ≤ (1 - μ * (lam j) ^ (-σTilde)) ^ i := pow_nonneg (sub_nonneg.mpr hx1) i
      have h1p : 0 ≤ 1 - (1 - μ * (lam j) ^ (-σTilde)) ^ i :=
        (one_sub_one_sub_pow_bounds hx0 hx1 i).1
      have htri :
          |b.repr (smoothingIter (smoothingOp b lam μ σTilde hbd) uPlus0Delta i - uPlus0) j| ≤
          (1 - μ * (lam j) ^ (-σTilde)) ^ i * Real.exp (-√(lam j) * l) * |b.repr uPlus_l j| +
            (1 - (1 - μ * (lam j) ^ (-σTilde)) ^ i) * |b.repr (uPlus0Delta - uPlus0) j| := by
        rw [hrepr_sub]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1m, abs_of_nonneg (Real.exp_pos _).le,
          abs_of_nonneg h1p, add_comm]
      calc (lam j) ^ (σTilde / 2) *
            |b.repr (smoothingIter (smoothingOp b lam μ σTilde hbd) uPlus0Delta i - uPlus0) j|
          ≤ (lam j) ^ (σTilde / 2) *
              ((1 - μ * (lam j) ^ (-σTilde)) ^ i * Real.exp (-√(lam j) * l) * |b.repr uPlus_l j| +
                (1 - (1 - μ * (lam j) ^ (-σTilde)) ^ i) * |b.repr (uPlus0Delta - uPlus0) j|) :=
            mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (hlam_nn j) _)
        _ ≤ c₁ * ((lam j) ^ (0 / 2 : ℝ) * |b.repr uPlus_l j|) +
              c₂ * ((lam j) ^ (0 / 2 : ℝ) * |b.repr (uPlus0Delta - uPlus0) j|) := by
            rw [zero_div, Real.rpow_zero, one_mul]
            have h1 := mul_le_mul_of_nonneg_right hm.1 (abs_nonneg (b.repr uPlus_l j))
            have h2 :=
              mul_le_mul_of_nonneg_right hm.2 (abs_nonneg (b.repr (uPlus0Delta - uPlus0) j))
            dsimp only [c₁, c₂]; linarith
  refine ⟨hres.1, hres.2.trans ?_⟩
  rw [b.hilbertScaleNorm_zero_exp, b.hilbertScaleNorm_zero_exp]
  have hc1_le : c₁ * ‖uPlus_l‖ ≤ (2 / l) ^ σTilde * (Nat.ceil σTilde).factorial * δ := by
    calc c₁ * ‖uPlus_l‖ ≤ c₁ * M := mul_le_mul_of_nonneg_left hM_bd hc₁
      _ = (2 / l) ^ σTilde * (Nat.ceil σTilde).factorial * δ := by
          dsimp only [c₁]; field_simp [hM.ne']
  linarith

/-- **Repaired smoothing convergence (`i_*(δ) ~ μ⁻¹ (2/l)^{2σ̃} (log(M/δ))^{2σ̃+1}`):**
replacing the erroneous `l^{-2} log(M/δ)` schedule of `lem:smoothing` with
`⌈μ⁻¹ (2/l)^{2σ̃} (log(M/δ))^{2σ̃+1}⌉` gives convergence in `H^{σ̃}` as `δ → 0⁺`. -/
theorem tendsto_repaired_landweber_schedule {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    {μ σTilde l M : ℝ} (hσ : 0 < σTilde) (hl : 0 < l) (hμ : 0 < μ)
    (hμ_le : ∀ j, μ ≤ (lam j) ^ σTilde) (hM : 0 < M)
    (hbd : ∃ C, ∀ j, |μ * (lam j) ^ (-σTilde)| ≤ C :=
      bounded_smoothingWeights hlam hμ hμ_le)
    {uPlus0 uPlus_l : H}
    (huPlus_l : ∀ j, b.repr uPlus_l j = b.repr uPlus0 j * Real.exp (√(lam j) * l))
    (hM_bd : ‖uPlus_l‖ ≤ M) {uPlus0Delta : ℝ → H}
    (hnoise : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖uPlus0Delta δ - uPlus0‖ ≤ δ) :
    let iStar : ℝ → ℕ := fun δ ↦
      Nat.ceil (μ⁻¹ * (2 / l) ^ (2 * σTilde) * (Real.log (M / δ)) ^ (2 * σTilde + 1))
    let δTilde : ℝ → ℝ := fun δ ↦
      ((2 / l) ^ σTilde * (Nat.ceil σTilde).factorial + (2 / l) ^ σTilde + √μ) *
        δ * (Real.log (M / δ)) ^ (σTilde + 1 / 2)
    (∀ᶠ δ in 𝓝[>] (0 : ℝ),
      b.MemHilbertScale (eigSqrt lam) σTilde
        (smoothingIter (smoothingOp b lam μ σTilde hbd) (uPlus0Delta δ) (iStar δ) - uPlus0) ∧
      b.hilbertScaleNorm (eigSqrt lam) σTilde
        (smoothingIter (smoothingOp b lam μ σTilde hbd) (uPlus0Delta δ) (iStar δ) - uPlus0) ≤
        δTilde δ) ∧
    Tendsto δTilde (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun δ ↦ b.hilbertScaleNorm (eigSqrt lam) σTilde
      (smoothingIter (smoothingOp b lam μ σTilde hbd) (uPlus0Delta δ) (iStar δ) - uPlus0))
      (𝓝[>] 0) (𝓝 0) := by
  dsimp only
  let iStar : ℝ → ℕ := fun δ ↦
    Nat.ceil (μ⁻¹ * (2 / l) ^ (2 * σTilde) * (Real.log (M / δ)) ^ (2 * σTilde + 1))
  let C₀ : ℝ := (2 / l) ^ σTilde * (Nat.ceil σTilde).factorial + (2 / l) ^ σTilde + √μ
  let δTilde : ℝ → ℝ := fun δ ↦ C₀ * δ * (Real.log (M / δ)) ^ (σTilde + 1 / 2)
  have hlog_atTop : Tendsto (fun δ : ℝ ↦ Real.log (M / δ)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun δ : ℝ ↦ M * δ⁻¹) (𝓝[>] 0) atTop :=
      (tendsto_const_nhds (x := M)).pos_mul_atTop hM
        (tendsto_inv_nhdsGT_zero : Tendsto (fun δ : ℝ ↦ δ⁻¹) (𝓝[>] 0) atTop)
    exact (Real.tendsto_log_atTop.comp hinv).congr fun δ ↦ by
      rw [Function.comp_apply, div_eq_mul_inv]
  have hbound : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      b.MemHilbertScale (eigSqrt lam) σTilde
        (smoothingIter (smoothingOp b lam μ σTilde hbd) (uPlus0Delta δ) (iStar δ) - uPlus0) ∧
      b.hilbertScaleNorm (eigSqrt lam) σTilde
        (smoothingIter (smoothingOp b lam μ σTilde hbd) (uPlus0Delta δ) (iStar δ) - uPlus0) ≤
        δTilde δ := by
    filter_upwards [hlog_atTop.eventually (Ici_mem_atTop 1), hnoise,
      self_mem_nhdsWithin] with δ hL hn (hδ0 : 0 < δ)
    have hres := repaired_landweber_schedule_bound b hlam hσ hl hμ hμ_le hδ0 hM hL hbd
      huPlus_l hM_bd (uPlus0Delta δ) (Nat.le_ceil _)
    refine ⟨hres.1, hres.2.trans ?_⟩
    let X : ℝ := μ⁻¹ * (2 / l) ^ (2 * σTilde) * (Real.log (M / δ)) ^ (2 * σTilde + 1)
    have hX : 0 ≤ X := by positivity
    have hi_lt : (iStar δ : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hX).le
    have hrt_i :
        √((iStar δ : ℝ) * μ) ≤ (2 / l) ^ σTilde * (Real.log (M / δ)) ^ (σTilde + 1 / 2) + √μ := by
      have h1 : √((iStar δ : ℝ) * μ) ≤ √(X * μ + μ) :=
        Real.sqrt_le_sqrt (by nlinarith [hi_lt, hμ.le])
      have h2 : √(X * μ + μ) ≤ √(X * μ) + √μ := by
        refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
        rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt hμ.le]
        nlinarith [mul_nonneg (Real.sqrt_nonneg (X * μ)) (Real.sqrt_nonneg μ)]
      have hXμ : √(X * μ) = (2 / l) ^ σTilde * (Real.log (M / δ)) ^ (σTilde + 1 / 2) := by
        have hXeq : X * μ = ((2 / l) ^ σTilde * (Real.log (M / δ)) ^ (σTilde + 1 / 2)) ^ 2 := by
          dsimp only [X]
          rw [mul_pow, ← Real.rpow_natCast ((2 / l) ^ σTilde), ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast ((Real.log (M / δ)) ^ _), ← Real.rpow_mul (by linarith),
            Nat.cast_ofNat, show σTilde * 2 = 2 * σTilde by ring,
            show (σTilde + 1 / 2) * 2 = 2 * σTilde + 1 by ring]
          field_simp [hμ.ne']
        rw [hXeq, Real.sqrt_sq (by positivity)]
      exact h1.trans (h2.trans_eq (by rw [hXμ]))
    have hL1 : (1 : ℝ) ≤ (Real.log (M / δ)) ^ (σTilde + 1 / 2) :=
      Real.one_le_rpow hL (by linarith)
    calc (2 / l) ^ σTilde * (Nat.ceil σTilde).factorial * δ +
          √((iStar δ : ℝ) * μ) * ‖uPlus0Delta δ - uPlus0‖
        ≤ (2 / l) ^ σTilde * (Nat.ceil σTilde).factorial * δ +
            ((2 / l) ^ σTilde * (Real.log (M / δ)) ^ (σTilde + 1 / 2) + √μ) * δ :=
          add_le_add le_rfl (mul_le_mul hrt_i hn (norm_nonneg _) (by positivity))
      _ ≤ (2 / l) ^ σTilde * (Nat.ceil σTilde).factorial *
            (δ * (Real.log (M / δ)) ^ (σTilde + 1 / 2)) +
          ((2 / l) ^ σTilde * (δ * (Real.log (M / δ)) ^ (σTilde + 1 / 2)) +
            √μ * (δ * (Real.log (M / δ)) ^ (σTilde + 1 / 2))) := by
          have h1 : δ ≤ δ * (Real.log (M / δ)) ^ (σTilde + 1 / 2) :=
            le_mul_of_one_le_right hδ0.le hL1
          have h2 : (2 / l) ^ σTilde * (Nat.ceil σTilde).factorial * δ ≤
              (2 / l) ^ σTilde * (Nat.ceil σTilde).factorial *
                (δ * (Real.log (M / δ)) ^ (σTilde + 1 / 2)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h3 : √μ * δ ≤ √μ * (δ * (Real.log (M / δ)) ^ (σTilde + 1 / 2)) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
          linarith
      _ = δTilde δ := by dsimp only [δTilde, C₀]; ring
  have hδTilde_lim : Tendsto δTilde (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := C₀)).mul
      (tendsto_self_mul_log_div_nhdsGT_zero hM (by linarith : 0 ≤ σTilde + 1 / 2))
    rw [mul_zero] at h
    exact h.congr fun δ ↦ by dsimp only [δTilde]; ring
  refine ⟨hbound, hδTilde_lim, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδTilde_lim
    (Eventually.of_forall fun _ ↦ b.hilbertScaleNorm_nonneg _ _ _) (hbound.mono fun _ h ↦ h.2)

/-- **Repaired Theorem 1.1 (`fracCauchy.tex:458–463`, `H^{σ+1}`-smoothed data):**
when `‖u_{+0}^{δ̃} - u_{+0}‖_{H^{σ+1}} ≤ δ̃(δ)` and `α(δ) ↗ 1` with `Γ(1 - α(δ)) δ̃(δ) → 0`,
`‖u - u^{α(δ), δ̃}‖_{L^2(0, \bar l; H^σ)} → 0` as `δ → 0⁺`. -/
theorem repaired_theorem_1_1 {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ j, c ≤ lam j) {σ lbar p : ℝ} (hσ : 0 ≤ σ) (hl : 0 < lbar) (hp1 : 1 ≤ p)
    (u uPlus : ℝ → H) (uPlus0 uMinus0 : H)
    (huPlus0 : b.MemHilbertScale (eigSqrt lam) 1 uPlus0)
    (hu : ∀ y ∈ Ioo 0 lbar, ∀ j,
      b.repr (u y) j = b.repr (uPlus y) j + b.repr uMinus0 j * Real.exp (-√(lam j) * y))
    (huP : ∀ y ∈ Ioo 0 lbar, ∀ j,
      b.repr (uPlus y) j = b.repr uPlus0 j * Real.exp (√(lam j) * y))
    (huPlus_mem : ∀ y ∈ Ioo 0 lbar, b.MemHilbertScale (eigSqrt lam) (σ + 1 + 1 / p) (uPlus y))
    (huPlus_int : IntegrableOn
      (fun y ↦ (b.hilbertScaleNorm (eigSqrt lam) (σ + 1 + 1 / p) (uPlus y)) ^ 2) (Ioo 0 lbar))
    (uPlus0Tilde : ℝ → H) (δTilde α : ℝ → ℝ)
    (hmem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), b.MemHilbertScale (eigSqrt lam) (σ + 1) (uPlus0Tilde δ - uPlus0))
    (hbd : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      b.hilbertScaleNorm (eigSqrt lam) (σ + 1) (uPlus0Tilde δ - uPlus0) ≤ δTilde δ)
    (hα : Tendsto α (𝓝[>] 0) (𝓝[<] 1))
    (hΓδ : Tendsto (fun δ ↦ Real.Gamma (1 - α δ) * δTilde δ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun δ ↦ cylinderScaleNorm b lam σ lbar
      (fun y ↦ u y - facLapTraj b lam (α δ) (uPlus0Tilde δ) uMinus0 y)) (𝓝[>] 0) (𝓝 0) := by
  have heig_pos : 0 < √c := Real.sqrt_pos.mpr hc
  have heig_low : ∀ j, √c ≤ eigSqrt lam j := fun j ↦
    (eigSqrt_apply lam j).symm ▸ Real.sqrt_le_sqrt (hlow j)
  obtain ⟨α₀, hα₀, _, _, happrox⟩ := approxError_le b hlam hc hlow σ lbar p hl hp1 u uPlus uPlus0
    uMinus0 huPlus0 hu huP huPlus_mem huPlus_int
  let K : ℝ := √lbar * (√c)⁻¹ + (max 1 lbar) ^ (3 / 2 : ℝ)
  have hup_lim : Tendsto (fun δ ↦
      cylinderScaleNorm b lam σ lbar (fun y ↦ u y - facLapTraj b lam (α δ) uPlus0 uMinus0 y) +
        K * (Real.Gamma (1 - α δ) * δTilde δ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_approxError_nhdsLT_one b hlam hc hlow σ lbar p hl hp1 u uPlus uPlus0
      uMinus0 huPlus0 hu huP huPlus_mem huPlus_int).comp hα
    have h2 := (tendsto_const_nhds (x := K)).mul hΓδ
    simpa [mul_zero, add_zero, Function.comp_def] using h1.add h2
  have hev_α : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      α δ ∈ Ico α₀ 1 ∧ α δ ∈ Ioo (0 : ℝ) 1 ∧ 1 ≤ Real.Gamma (1 - α δ) := by
    have hIoo := hα.eventually (Ioo_mem_nhdsLT (max_lt hα₀.2 (by norm_num : (1 / 2 : ℝ) < 1)))
    have hgam := (tendsto_one_sub_mul_Gamma_nhdsLT_one.comp hα).eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [hIoo, hgam] with δ ⟨hlo, hhi⟩ hg
    dsimp only [Function.comp_def] at hg
    have hα0 : 0 < α δ := lt_of_lt_of_le (by positivity) (le_trans (le_max_right _ _) hlo.le)
    have h1α_pos : 0 < 1 - α δ := sub_pos.mpr hhi
    have h1α_lt : 1 - α δ < 1 / 2 := by linarith [le_max_right α₀ (1 / 2 : ℝ)]
    have hΓ1 : 1 ≤ Real.Gamma (1 - α δ) :=
      (mul_le_mul_iff_right₀ h1α_pos).mp (by linarith)
    exact ⟨⟨(le_max_left α₀ (1 / 2 : ℝ)).trans hlo.le, hhi⟩, ⟨hα0, hhi⟩, hΓ1⟩
  have hev_ub : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      cylinderScaleNorm b lam σ lbar
        (fun y ↦ u y - facLapTraj b lam (α δ) (uPlus0Tilde δ) uMinus0 y) ≤
      cylinderScaleNorm b lam σ lbar (fun y ↦ u y - facLapTraj b lam (α δ) uPlus0 uMinus0 y) +
        K * (Real.Gamma (1 - α δ) * δTilde δ) := by
    filter_upwards [hev_α, hmem, hbd] with δ ⟨hα_Ico, hα_Ioo, hΓ1⟩ hmem_δ hbd_δ
    have hdiff_sig : b.MemHilbertScale (eigSqrt lam) σ (uPlus0Tilde δ - uPlus0) :=
      hmem_δ.mono heig_pos heig_low (by linarith)
    have hdiff_1 : b.MemHilbertScale (eigSqrt lam) 1 (uPlus0Tilde δ - uPlus0) :=
      hmem_δ.mono heig_pos heig_low (by linarith)
    have huTilde_1 : b.MemHilbertScale (eigSqrt lam) 1 (uPlus0Tilde δ) := by
      rw [show uPlus0Tilde δ = uPlus0 + (uPlus0Tilde δ - uPlus0) by abel]
      exact b.memHilbertScale_add (eigSqrt lam) 1 huPlus0 hdiff_1
    obtain ⟨hm12, haes12, hint12, _⟩ := happrox hα_Ico
    have haes13 := aestronglyMeasurable_u_sub_facLapTraj b (fun j ↦ (hlam j).le) σ lbar (α δ)
      hα_Ioo.1 hα_Ioo.2 u uPlus uPlus0 (uPlus0Tilde δ) uMinus0 huTilde_1 hu huP
    have htot := repaired_totalerror1 b hlam σ lbar (α δ) hl hα_Ioo.1 hα_Ioo.2 u uPlus0
      (uPlus0Tilde δ) uMinus0 huPlus0 huTilde_1 hdiff_sig hmem_δ hm12 haes13 haes12 hint12
    have hδ_nn : 0 ≤ δTilde δ := (b.hilbertScaleNorm_nonneg _ _ _).trans hbd_δ
    have hsig_le : b.hilbertScaleNorm (eigSqrt lam) σ (uPlus0Tilde δ - uPlus0) ≤
        (√c)⁻¹ * (Real.Gamma (1 - α δ) * δTilde δ) := by
      have h1 := b.hilbertScaleNorm_le_mul_of_le heig_pos heig_low (by linarith : σ ≤ σ + 1) hmem_δ
      rw [show σ - (σ + 1) = -1 by ring, Real.rpow_neg_one] at h1
      calc b.hilbertScaleNorm (eigSqrt lam) σ (uPlus0Tilde δ - uPlus0)
          ≤ (√c)⁻¹ * b.hilbertScaleNorm (eigSqrt lam) (σ + 1) (uPlus0Tilde δ - uPlus0) := h1
        _ ≤ (√c)⁻¹ * δTilde δ := mul_le_mul_of_nonneg_left hbd_δ (by positivity)
        _ ≤ (√c)⁻¹ * (Real.Gamma (1 - α δ) * δTilde δ) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ_nn hΓ1) (by positivity)
    have hl_le : lbar ^ (α δ + 1 / 2) / √(2 * α δ + 1) ≤ (max 1 lbar) ^ (3 / 2 : ℝ) := by
      have hrt1 : 1 ≤ √(2 * α δ + 1) := Real.one_le_sqrt.mpr (by linarith [hα_Ioo.1])
      have hl1 : lbar ^ (α δ + 1 / 2) ≤ (max 1 lbar) ^ (3 / 2 : ℝ) :=
        (Real.rpow_le_rpow hl.le (le_max_right 1 lbar) (by linarith [hα_Ioo.1])).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 lbar) (by linarith [hα_Ioo.2]))
      exact (div_le_self (Real.rpow_nonneg hl.le _) hrt1).trans hl1
    have hterm2 : √lbar * b.hilbertScaleNorm (eigSqrt lam) σ (uPlus0Tilde δ - uPlus0) ≤
        (√lbar * (√c)⁻¹) * (Real.Gamma (1 - α δ) * δTilde δ) :=
      (mul_le_mul_of_nonneg_left hsig_le (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hterm3 : (lbar ^ (α δ + 1 / 2) / √(2 * α δ + 1)) * Real.Gamma (1 - α δ) *
          b.hilbertScaleNorm (eigSqrt lam) (σ + 1) (uPlus0Tilde δ - uPlus0) ≤
        (max 1 lbar) ^ (3 / 2 : ℝ) * (Real.Gamma (1 - α δ) * δTilde δ) := by
      have hΓ0 : 0 ≤ Real.Gamma (1 - α δ) := zero_le_one.trans hΓ1
      calc _ ≤ (lbar ^ (α δ + 1 / 2) / √(2 * α δ + 1)) * (Real.Gamma (1 - α δ) * δTilde δ) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd_δ hΓ0) (by positivity)
        _ ≤ (max 1 lbar) ^ (3 / 2 : ℝ) * (Real.Gamma (1 - α δ) * δTilde δ) :=
            mul_le_mul_of_nonneg_right hl_le (mul_nonneg hΓ0 hδ_nn)
    calc _ ≤ _ := htot
      _ ≤ _ := by dsimp only [K]; linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim
    (Eventually.of_forall fun _ ↦ by rw [cylinderScaleNorm_def]; exact Real.sqrt_nonneg _) hev_ub

/-- **Repaired Theorem 1.1 with Morozov stopping (`σ̃ = σ + 1`):** combining
`tendsto_morozov_smoothing_hilbertScale` with `repaired_theorem_1_1` yields convergence
`‖u - u^{α(δ), δ̃}‖_{L^2(0, \bar l; H^σ)} → 0` for `L^2`-noisy data. -/
theorem repaired_theorem_1_1_morozov {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ j, c ≤ lam j) {σ lbar p μ tau : ℝ}
    (hσ : 0 ≤ σ) (hl : 0 < lbar) (hp1 : 1 ≤ p) (hμ : 0 < μ)
    (hμ_le : ∀ j, μ ≤ (lam j) ^ (σ + 1)) (htau : 1 < tau)
    (hbd : ∃ C, ∀ j, |μ * (lam j) ^ (-(σ + 1))| ≤ C :=
      bounded_smoothingWeights hlam hμ hμ_le)
    (u uPlus : ℝ → H) (uPlus0 uMinus0 : H)
    (huPlus0 : b.MemHilbertScale (eigSqrt lam) (σ + 1) uPlus0)
    (hu : ∀ y ∈ Ioo 0 lbar, ∀ j,
      b.repr (u y) j = b.repr (uPlus y) j + b.repr uMinus0 j * Real.exp (-√(lam j) * y))
    (huP : ∀ y ∈ Ioo 0 lbar, ∀ j,
      b.repr (uPlus y) j = b.repr uPlus0 j * Real.exp (√(lam j) * y))
    (huPlus_mem : ∀ y ∈ Ioo 0 lbar, b.MemHilbertScale (eigSqrt lam) (σ + 1 + 1 / p) (uPlus y))
    (huPlus_int : IntegrableOn
      (fun y ↦ (b.hilbertScaleNorm (eigSqrt lam) (σ + 1 + 1 / p) (uPlus y)) ^ 2) (Ioo 0 lbar))
    (uPlus0Delta : ℝ → H) (hnoise : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖uPlus0Delta δ - uPlus0‖ ≤ δ)
    (α : ℝ → ℝ) (hα : Tendsto α (𝓝[>] 0) (𝓝[<] 1))
    (hΓδ : Tendsto (fun δ ↦ Real.Gamma (1 - α δ) * b.hilbertScaleNorm (eigSqrt lam) (σ + 1)
      (smoothingIter (smoothingOp b lam μ (σ + 1) hbd) (uPlus0Delta δ)
        (morozovSmoothingStop (smoothingOp b lam μ (σ + 1) hbd) (uPlus0Delta δ) (tau * δ)) -
          uPlus0)) (𝓝[>] 0) (𝓝 0)) :
    let uPlus0Tilde : ℝ → H := fun δ ↦
      smoothingIter (smoothingOp b lam μ (σ + 1) hbd) (uPlus0Delta δ)
        (morozovSmoothingStop (smoothingOp b lam μ (σ + 1) hbd) (uPlus0Delta δ) (tau * δ))
    Tendsto (fun δ ↦ b.hilbertScaleNorm (eigSqrt lam) (σ + 1) (uPlus0Tilde δ - uPlus0))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun δ ↦ cylinderScaleNorm b lam σ lbar
      (fun y ↦ u y - facLapTraj b lam (α δ) (uPlus0Tilde δ) uMinus0 y)) (𝓝[>] 0) (𝓝 0) := by
  have heig_pos : 0 < √c := Real.sqrt_pos.mpr hc
  have heig_low : ∀ j, √c ≤ eigSqrt lam j := fun j ↦
    (eigSqrt_apply lam j).symm ▸ Real.sqrt_le_sqrt (hlow j)
  have hu0_1 : b.MemHilbertScale (eigSqrt lam) 1 uPlus0 :=
    huPlus0.mono heig_pos heig_low (by linarith)
  refine ⟨tendsto_morozov_smoothing_hilbertScale b hlam hc hlow hμ (by linarith) hμ_le htau hbd
      huPlus0 hnoise, ?_⟩
  refine repaired_theorem_1_1 b hlam hc hlow hσ hl hp1 u uPlus uPlus0 uMinus0 hu0_1 hu huP
    huPlus_mem huPlus_int _ _ α ?_ (Eventually.of_forall fun _ ↦ le_rfl) hα hΓδ
  exact Eventually.of_forall fun δ ↦
    b.memHilbertScale_sub _ _ (memHilbertScale_smoothingIter b hlam hc hlow hμ (by linarith)
      hμ_le hbd (uPlus0Delta δ) _) huPlus0

/-- **Repaired Theorem 1.1 with repaired schedule `i_*(δ) ~ l^{-2(σ+1)} (log(M/δ))^{2σ+3}`:**
combining `tendsto_repaired_landweber_schedule` (`σ̃ = σ + 1`) with `repaired_theorem_1_1` yields
`‖u - u^{α(δ), δ̃}‖_{L^2(0, \bar l; H^σ)} → 0` for `L^2`-noisy data. -/
theorem repaired_theorem_1_1_schedule {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ j, c ≤ lam j) {σ lbar p μ l M : ℝ}
    (hσ : 0 ≤ σ) (hlbar : 0 < lbar) (hp1 : 1 ≤ p) (hμ : 0 < μ) (hl : 0 < l) (hM : 0 < M)
    (hμ_le : ∀ j, μ ≤ (lam j) ^ (σ + 1))
    (hbd : ∃ C, ∀ j, |μ * (lam j) ^ (-(σ + 1))| ≤ C :=
      bounded_smoothingWeights hlam hμ hμ_le)
    (u uPlus : ℝ → H) (uPlus0 uPlus_l uMinus0 : H)
    (huPlus0 : b.MemHilbertScale (eigSqrt lam) 1 uPlus0)
    (hu : ∀ y ∈ Ioo 0 lbar, ∀ j,
      b.repr (u y) j = b.repr (uPlus y) j + b.repr uMinus0 j * Real.exp (-√(lam j) * y))
    (huP : ∀ y ∈ Ioo 0 lbar, ∀ j,
      b.repr (uPlus y) j = b.repr uPlus0 j * Real.exp (√(lam j) * y))
    (huPlus_l : ∀ j, b.repr uPlus_l j = b.repr uPlus0 j * Real.exp (√(lam j) * l))
    (hM_bd : ‖uPlus_l‖ ≤ M)
    (huPlus_mem : ∀ y ∈ Ioo 0 lbar, b.MemHilbertScale (eigSqrt lam) (σ + 1 + 1 / p) (uPlus y))
    (huPlus_int : IntegrableOn
      (fun y ↦ (b.hilbertScaleNorm (eigSqrt lam) (σ + 1 + 1 / p) (uPlus y)) ^ 2) (Ioo 0 lbar))
    (uPlus0Delta : ℝ → H) (hnoise : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖uPlus0Delta δ - uPlus0‖ ≤ δ)
    (α : ℝ → ℝ) (hα : Tendsto α (𝓝[>] 0) (𝓝[<] 1))
    (hΓδ : Tendsto (fun δ ↦ Real.Gamma (1 - α δ) *
      (((2 / l) ^ (σ + 1) * (Nat.ceil (σ + 1)).factorial + (2 / l) ^ (σ + 1) + √μ) *
        δ * (Real.log (M / δ)) ^ (σ + 1 + 1 / 2))) (𝓝[>] 0) (𝓝 0)) :
    let iStar : ℝ → ℕ := fun δ ↦
      Nat.ceil (μ⁻¹ * (2 / l) ^ (2 * (σ + 1)) * (Real.log (M / δ)) ^ (2 * (σ + 1) + 1))
    let uPlus0Tilde : ℝ → H := fun δ ↦
      smoothingIter (smoothingOp b lam μ (σ + 1) hbd) (uPlus0Delta δ) (iStar δ)
    Tendsto (fun δ ↦ cylinderScaleNorm b lam σ lbar
      (fun y ↦ u y - facLapTraj b lam (α δ) (uPlus0Tilde δ) uMinus0 y)) (𝓝[>] 0) (𝓝 0) := by
  have hsch := tendsto_repaired_landweber_schedule b hlam (by linarith : 0 < σ + 1) hl hμ hμ_le hM
    hbd huPlus_l hM_bd hnoise
  exact repaired_theorem_1_1 b hlam hc hlow hσ hlbar hp1 u uPlus uPlus0 uMinus0 huPlus0 hu huP
    huPlus_mem huPlus_int _ _ α (hsch.1.mono fun _ h ↦ h.1) (hsch.1.mono fun _ h ↦ h.2) hα hΓδ

end Papers.arxiv_2309_13617
