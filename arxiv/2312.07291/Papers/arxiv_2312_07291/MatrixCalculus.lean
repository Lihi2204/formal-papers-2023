module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. D. Khoroshikh, V. G. Kurbatov, "An
   approximation of matrix exponential by a truncated Laguerre series", arXiv:2312.07291,
   https://arxiv.org/abs/2312.07291. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07291.MatrixNorms
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Exponential Decay and Holomorphic Functional Calculus

Establishes exponential decay $\lVert H_A(t)\rVert_F \le C e^{-\delta t}$ for stable matrices $A$,
eigenvector preservation for $S_{n,\tau,\alpha,A}$ and $H_{N,\tau,\alpha,A}(t)$, and Proposition 2
identifying $S_{n,\tau,\alpha,A} = s_{n,\tau,\alpha}(A)$ via the holomorphic functional calculus.

## Main declarations

- `Papers.arxiv_2312_07291.exists_norm_matrixExpKernel_le`: exponential decay for stable $A$.
- `Papers.arxiv_2312_07291.matrixLaguerreCoeff_mulVec_of_eigenvector`,
  `Papers.arxiv_2312_07291.matrixExpApprox_mulVec_of_eigenvector`: eigenvector preservation.
- `Papers.arxiv_2312_07291.scalarLaguerreHolFun`,
  `Papers.arxiv_2312_07291.matrixLaguerreCoeff_eq_holomorphicCalculus`: Proposition 2
  ($S_{n,\tau,\alpha,A} = s_{n,\tau,\alpha}(A)$).

## Source correspondence

Corresponds to Section 2 (line 59 / lines 175–193), Section 3 (`\label{p:func cal}`, lines
308–355), and Section 4 (lines 487–492) of `LO.tex`
(`arXiv:2312.07291`).

## Formalization Notes

- In `LO.tex` lines 322–323, $\partial^j s_{n,\tau,\alpha,\lambda} / \partial\lambda^j$ is printed
  as $t^j s_{n,\tau,\alpha,\lambda}$ instead of $q_{n,\tau,\alpha,j,\lambda}$.
-/

public section

open MeasureTheory Set Filter Topology TopologicalSpace Complex
open scoped Matrix Interval Nat

namespace Papers.arxiv_2312_07291

/-! ### Exponential decay and holomorphic functional calculus for `exp(t • A)` -/

private noncomputable def expHolFun (t : ℝ) : TauCeti.holomorphicFunctions leftHalfPlane :=
  TauCeti.HolomorphicFunctions.of leftHalfPlane (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)))
    (by fun_prop)

private noncomputable def expTaylorPoly (t : ℝ) (K : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range K, Polynomial.C (((t : ℂ) ^ k) / (k ! : ℂ)) * Polynomial.X ^ k

private lemma tendsto_expTaylorPoly_holFun (t : ℝ) :
    Tendsto
      (fun K ↦ TauCeti.HolomorphicFunctions.of leftHalfPlane
        (fun z ↦ (expTaylorPoly t K).eval z)
        (expTaylorPoly t K).differentiable.differentiableOn)
      atTop (𝓝 (expHolFun t)) := by
  rw [TauCeti.HolomorphicFunctions.tendsto_iff_tendstoLocallyUniformlyOn,
    tendstoLocallyUniformlyOn_iff_forall_isCompact leftHalfPlane.isOpen]
  intro K hK_sub hK
  obtain ⟨R, _, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
  have hunif : TendstoUniformlyOn
      (fun N z ↦ ∑ k ∈ Finset.range N, ((z * (t : ℂ)) ^ k / (k ! : ℂ)))
      (fun z ↦ ∑' k : ℕ, ((z * (t : ℂ)) ^ k / (k ! : ℂ))) atTop K := by
    refine tendstoUniformlyOn_tsum_nat (u := fun k : ℕ ↦ (R * |t|) ^ k / (k ! : ℝ))
      (Real.summable_pow_div_factorial (R * |t|)) fun k z hz ↦ ?_
    have hzR : ‖z‖ ≤ R := by
      have hdist : dist z 0 < R := Metric.mem_ball.mp (hKR hz)
      simpa [Complex.dist_eq] using hdist.le
    rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hzR (abs_nonneg t)) k)
      (Nat.cast_nonneg _)
  refine (hunif.congr (Filter.Eventually.of_forall fun N z hz ↦ ?_)).congr_right fun z hz ↦ ?_
  · rw [TauCeti.HolomorphicFunctions.extend_apply _ ⟨z, hK_sub hz⟩,
      TauCeti.HolomorphicFunctions.of_apply]
    change ∑ k ∈ Finset.range N, (z * (t : ℂ)) ^ k / (k ! : ℂ) =
      (Polynomial.evalRingHom z) (expTaylorPoly t N)
    rw [expTaylorPoly, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
    rw [mul_pow]
    ring
  · rw [TauCeti.HolomorphicFunctions.extend_apply _ ⟨z, hK_sub hz⟩, expHolFun,
      TauCeti.HolomorphicFunctions.of_apply]
    simp_rw [Complex.exp_eq_exp_ℂ]
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    refine tsum_congr fun k ↦ ?_
    rw [smul_eq_mul, div_eq_inv_mul]

section FrobeniusCalculus

open scoped Matrix.Norms.Frobenius

private lemma holomorphicCalculusOn_expHolFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : IsStableMatrix A) (t : ℝ) :
    TauCeti.holomorphicCalculusOn A leftHalfPlane hA.subset_leftHalfPlane (expHolFun t) =
      matrixExpKernel A t := by
  have h1 : Tendsto
      (fun K ↦ TauCeti.holomorphicCalculusOn A leftHalfPlane hA.subset_leftHalfPlane
        (TauCeti.HolomorphicFunctions.of leftHalfPlane
          (fun z ↦ (expTaylorPoly t K).eval z)
          (expTaylorPoly t K).differentiable.differentiableOn))
      atTop (𝓝 (TauCeti.holomorphicCalculusOn A leftHalfPlane hA.subset_leftHalfPlane
        (expHolFun t))) :=
    (TauCeti.continuous_holomorphicCalculusOn A leftHalfPlane
      hA.subset_leftHalfPlane).continuousAt.tendsto.comp (tendsto_expTaylorPoly_holFun t)
  have h2 : Tendsto
      (fun K ↦ TauCeti.holomorphicCalculusOn A leftHalfPlane hA.subset_leftHalfPlane
        (TauCeti.HolomorphicFunctions.of leftHalfPlane
          (fun z ↦ (expTaylorPoly t K).eval z)
          (expTaylorPoly t K).differentiable.differentiableOn))
      atTop (𝓝 (matrixExpKernel A t)) := by
    have heq : (fun K ↦ TauCeti.holomorphicCalculusOn A leftHalfPlane hA.subset_leftHalfPlane
        (TauCeti.HolomorphicFunctions.of leftHalfPlane
          (fun z ↦ (expTaylorPoly t K).eval z)
          (expTaylorPoly t K).differentiable.differentiableOn)) =
        fun K ↦ ∑ k ∈ Finset.range K,
          NormedSpace.expSeries ℂ (Matrix ι ι ℂ) k (fun _ ↦ (t : ℂ) • A) := by
      funext K
      rw [TauCeti.holomorphicCalculusOn_polynomial, expTaylorPoly, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        NormedSpace.expSeries_apply_eq, smul_pow, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, smul_smul]
      congr 1
      ring
    rw [heq, matrixExpKernel_def]
    exact (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) ((t : ℂ) • A)).tendsto_sum_nat
  exact tendsto_nhds_unique h1 h2

/-- Exponential decay of `‖H_A(t)‖_F` for any stable matrix `A` (`LO.tex` line 59). -/
theorem exists_norm_matrixExpKernel_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsStableMatrix A) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → frobeniusNorm (matrixExpKernel A t) ≤ C * Real.exp (-δ * t) := by
  obtain ⟨Γ, hΓ, hn, hw⟩ :=
    (spectrum.isCompact (𝕜 := ℂ) A).exists_cycle_windingNumber_eq_one
      leftHalfPlane.isOpen hA.subset_leftHalfPlane
  have htr_comp : IsCompact (TauCeti.Contour.Cycle.trace Γ) :=
    TauCeti.Contour.Cycle.isCompact_trace Γ
  have hres := TauCeti.Contour.Cycle.continuousOn_resolvent
    (TauCeti.Contour.Cycle.isIn_iff.mpr fun _ hz ↦
      spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).2)
  obtain ⟨R, hR⟩ := htr_comp.exists_bound_of_continuousOn hres
  let R' : ℝ := max R 0
  have hR' : ∀ z ∈ TauCeti.Contour.Cycle.trace Γ, ‖resolvent A z‖ ≤ R' :=
    fun z hz ↦ (hR z hz).trans (le_max_left R 0)
  let L : ℝ := ‖(2 * Real.pi * I)⁻¹‖ *
    (∑ γ ∈ FreeAbelianGroup.support Γ, |(FreeAbelianGroup.coeff γ Γ : ℝ)| *
      ∫ s in Ι γ.a γ.b, ‖deriv γ s‖)
  by_cases hne : (TauCeti.Contour.Cycle.trace Γ).Nonempty
  · obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := htr_comp.exists_isMaxOn hne continuous_re.continuousOn
    have hz₀_lt : z₀.re < 0 :=
      mem_leftHalfPlane_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz₀_mem).1
    refine ⟨max (L * R') 1, -z₀.re, by positivity, by linarith, fun t ht ↦ ?_⟩
    rw [frobeniusNorm_eq_norm, ← holomorphicCalculusOn_expHolFun A hA t]
    have hM : ∀ z ∈ TauCeti.Contour.Cycle.trace Γ,
        ‖TauCeti.HolomorphicFunctions.extend (expHolFun t) z‖ ≤ Real.exp (-(-z₀.re) * t) := by
      intro z hz
      have hzU : z ∈ leftHalfPlane := (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).1
      simp only [TauCeti.HolomorphicFunctions.extend_apply _ ⟨z, hzU⟩, expHolFun,
        TauCeti.HolomorphicFunctions.of_apply, Complex.norm_exp, mul_re, ofReal_re, ofReal_im,
        mul_zero, sub_zero]
      have hz_le : z.re ≤ z₀.re := hz₀_max hz
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hbound := TauCeti.norm_holomorphicCalculusOn_le A leftHalfPlane
      hA.subset_leftHalfPlane (expHolFun t) Γ hΓ hn hw hM hR'
    calc
      ‖TauCeti.holomorphicCalculusOn A leftHalfPlane hA.subset_leftHalfPlane (expHolFun t)‖
        ≤ L * (Real.exp (-(-z₀.re) * t) * R') := by simpa [L, mul_assoc] using hbound
      _ = (L * R') * Real.exp (-(-z₀.re) * t) := by ring
      _ ≤ max (L * R') 1 * Real.exp (-(-z₀.re) * t) := by
            gcongr
            exact le_max_left _ _
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun t _ ↦ ?_⟩
    rw [frobeniusNorm_eq_norm, ← holomorphicCalculusOn_expHolFun A hA t]
    have hbound := TauCeti.norm_holomorphicCalculusOn_le A leftHalfPlane
      hA.subset_leftHalfPlane (expHolFun t) Γ hΓ hn hw
      (M := 0) (R := R') (fun z hz ↦ False.elim (hne ⟨z, hz⟩)) hR'
    have hzero : ‖(2 * Real.pi * I)⁻¹‖ * ((∑ γ ∈ FreeAbelianGroup.support Γ,
        |(FreeAbelianGroup.coeff γ Γ : ℝ)| * ∫ s in Ι γ.a γ.b, ‖deriv γ s‖) * (0 * R')) = 0 := by
      ring
    rw [hzero] at hbound
    exact hbound.trans (by positivity)

/-! ### Section 3: Eigenvector relations and Proposition 2 (Functional calculus) -/

private lemma memLp_const_mul_exp_neg {C δ : ℝ} (hδ : 0 < δ) :
    MemLp (fun t : ℝ ↦ C * Real.exp (-δ * t)) 2 (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hcont : AEStronglyMeasurable (fun t : ℝ ↦ C * Real.exp (-δ * t))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by fun_prop
  rw [memLp_two_iff_integrable_sq hcont]
  have hint := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one
    (by linarith : 0 < 2 * δ)).const_mul (C ^ 2)
  refine hint.congr (EventuallyEq.rfl.trans (ae_of_all _ fun t ↦ ?_))
  simp only [sub_self, Real.rpow_zero, one_mul, mul_pow, ← Real.exp_nat_mul]
  congr 2; push_cast; ring

lemma integrableOn_norm_genLaguerreFun_smul_matrixExpKernel {ι : Type*} [Fintype ι]
    [DecidableEq ι] {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (n : ℕ)
    {A : Matrix ι ι ℂ} (hA : IsStableMatrix A) :
    IntegrableOn (fun t : ℝ ↦
      ‖((genLaguerreFun n τ α t : ℝ) : ℂ) • matrixExpKernel A t‖)
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, δ, _, hδ, hdecay⟩ := exists_norm_matrixExpKernel_le hA
  let e := matrixL2Equiv ι
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ ‖((genLaguerreFun n τ α t : ℝ) : ℂ) • e.symm (matrixExpKernel A t)‖)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      (memLp_genLaguerreFun hτ hα n).aestronglyMeasurable).smul
      (e.symm.continuous.comp (matrixExpKernel_continuous A)).aestronglyMeasurable).norm
  have hmeas' : AEStronglyMeasurable
      (fun t : ℝ ↦ ‖((genLaguerreFun n τ α t : ℝ) : ℂ) • matrixExpKernel A t‖)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine hmeas.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [← map_smul, norm_matrixL2Equiv_symm]
  have hdom : IntegrableOn (fun t : ℝ ↦ |genLaguerreFun n τ α t| * (C * Real.exp (-δ * t)))
      (Set.Ioi (0 : ℝ)) :=
    (memLp_genLaguerreFun hτ hα n).norm.integrable_mul (memLp_const_mul_exp_neg hδ)
  refine hdom.mono' hmeas' ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Complex.norm_real, Real.norm_eq_abs,
    ← frobeniusNorm_eq_norm]
  exact mul_le_mul_of_nonneg_left (hdecay t (le_of_lt ht)) (abs_nonneg _)

/-- Commutativity of any bounded `ℂ`-linear functional with the Laguerre coefficient integral. -/
lemma continuousLinearMap_matrixLaguerreCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (n : ℕ) {A : Matrix ι ι ℂ} (hA : IsStableMatrix A)
    (L : Matrix ι ι ℂ →L[ℂ] ℂ) :
    L (matrixLaguerreCoeff n τ α A) =
      ∫ t : ℝ in Set.Ioi (0 : ℝ), L ((genLaguerreFun n τ α t : ℂ) • matrixExpKernel A t) := by
  rw [matrixLaguerreCoeff_def]
  exact continuousLinearMap_integral_Ioi_comp_comm
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (memLp_genLaguerreFun hτ hα n).aestronglyMeasurable)
    (matrixExpKernel_continuous A)
    (integrableOn_norm_genLaguerreFun_smul_matrixExpKernel hτ hα n hA)
    (Filter.Eventually.of_forall fun _ ↦ le_rfl) L

/-- Eigenvector action of `S_{n,τ,α,A}` (`LO.tex` line 487). -/
theorem matrixLaguerreCoeff_mulVec_of_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (n : ℕ) {A : Matrix ι ι ℂ} (hA : IsStableMatrix A)
    {lam : ℂ} {v : ι → ℂ} (hv : A *ᵥ v = lam • v) :
    matrixLaguerreCoeff n τ α A *ᵥ v = scalarLaguerreCoeff n τ α lam • v := by
  ext i
  let eval_i : Matrix ι ι ℂ →L[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun M ↦ (M *ᵥ v) i
          map_add' := fun M N ↦ by simp [Matrix.add_mulVec]
          map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec] }
      cont := by
        simp only [Matrix.mulVec, dotProduct]
        fun_prop }
  have hcomm := continuousLinearMap_matrixLaguerreCoeff hτ hα n hA eval_i
  have h1 : (matrixLaguerreCoeff n τ α A *ᵥ v) i =
      ∫ t : ℝ in Set.Ioi (0 : ℝ),
        (expKernel lam t * ((genLaguerreFun n τ α t : ℝ) : ℂ)) * v i := by
    change eval_i (matrixLaguerreCoeff n τ α A) = _
    rw [hcomm]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [eval_i, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.smul_mulVec, matrixExpKernel_mulVec_of_eigenvector hv t, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1, integral_mul_const, scalarLaguerreCoeff_def, Pi.smul_apply, smul_eq_mul]

/-- Eigenvector action of `H_{N,τ,α,A}(t)` (`LO.tex` line 490). -/
theorem matrixExpApprox_mulVec_of_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (N : ℕ) {A : Matrix ι ι ℂ} (hA : IsStableMatrix A)
    {lam : ℂ} {v : ι → ℂ} (hv : A *ᵥ v = lam • v) (t : ℝ) :
    matrixExpApprox N τ α A t *ᵥ v = scalarExpApprox N τ α lam t • v := by
  ext i
  simp only [matrixExpApprox_def, scalarExpApprox_def, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [matrixLaguerreCoeff_mulVec_of_eigenvector hτ hα n hA hv, Pi.smul_apply, smul_eq_mul]
  ring

/-- The scalar Laguerre coefficient `λ ↦ s_{n,τ,α,λ}` as an element of
`TauCeti.holomorphicFunctions leftHalfPlane`. -/
noncomputable def scalarLaguerreHolFun {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (n : ℕ) :
    TauCeti.holomorphicFunctions leftHalfPlane :=
  TauCeti.HolomorphicFunctions.of leftHalfPlane (scalarLaguerreCoeff n τ α)
    (fun _ hz ↦
      (analyticAt_scalarLaguerreCoeff hτ hα n
        (mem_leftHalfPlane_iff.mp hz)).differentiableAt.differentiableWithinAt)

@[simp]
lemma scalarLaguerreHolFun_apply {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (n : ℕ) (z : leftHalfPlane) :
    (scalarLaguerreHolFun hτ hα n).1 z = scalarLaguerreCoeff n τ α z.1 :=
  TauCeti.HolomorphicFunctions.of_apply _ _ z

private noncomputable def entryCLM {ι : Type*} (i j : ι) :
    Matrix ι ι ℂ →L[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := by fun_prop

private lemma holomorphicCalculusOn_entry_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsStableMatrix A) (f : TauCeti.holomorphicFunctions leftHalfPlane)
    {Γ : TauCeti.Contour.Cycle} (hΓ : Γ.IsIn (leftHalfPlane \ spectrum ℂ A))
    (hn : Γ.IsNullHomologous leftHalfPlane)
    (hw : ∀ z ∈ spectrum ℂ A, TauCeti.Contour.Cycle.windingNumber z Γ = 1) (i j : ι) :
    (TauCeti.holomorphicCalculusOn A leftHalfPlane hA.subset_leftHalfPlane f) i j =
      (2 * Real.pi * I)⁻¹ *
        TauCeti.Contour.Cycle.integral
          (fun z ↦ TauCeti.HolomorphicFunctions.extend f z * (resolvent A z) i j) Γ := by
  have hres := TauCeti.Contour.Cycle.continuousOn_resolvent
    (TauCeti.Contour.Cycle.isIn_iff.mpr fun _ hz ↦
      spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).2)
  change (entryCLM i j)
    (TauCeti.holomorphicCalculusOn A leftHalfPlane hA.subset_leftHalfPlane f) = _
  rw [TauCeti.holomorphicCalculusOn_eq_integral A leftHalfPlane hA.subset_leftHalfPlane
    f Γ hΓ hn hw, map_smul, smul_eq_mul]
  congr 1
  have hcont : ContinuousOn (fun z ↦ TauCeti.HolomorphicFunctions.extend f z • resolvent A z)
      (TauCeti.Contour.Cycle.trace Γ) :=
    ((TauCeti.HolomorphicFunctions.differentiableOn_extend f).continuousOn.mono
      (fun _ hz ↦ (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).1)).smul hres
  exact (TauCeti.Contour.Cycle.integral_comp_comm
    (f := fun z ↦ TauCeti.HolomorphicFunctions.extend f z • resolvent A z)
    (fun γ hγ ↦ TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support hcont hγ)
    (entryCLM i j)).symm

private lemma integral_curve_laguerre_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (n : ℕ) {A : Matrix ι ι ℂ}
    {Γ : TauCeti.Contour.Cycle} (hΓ : Γ.IsIn (leftHalfPlane \ spectrum ℂ A))
    {δ R' : ℝ} (hδ : 0 < δ) (hre_le : ∀ z ∈ TauCeti.Contour.Cycle.trace Γ, z.re ≤ -δ)
    (hR' : ∀ z ∈ TauCeti.Contour.Cycle.trace Γ, ‖resolvent A z‖ ≤ R')
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) (hγ : γ ∈ FreeAbelianGroup.support Γ) (i j : ι) :
    ∫ t : ℝ in Set.Ioi (0 : ℝ), (genLaguerreFun n τ α t : ℂ) *
      ((2 * Real.pi * I)⁻¹ *
        ((FreeAbelianGroup.coeff γ Γ : ℂ) *
          ∫ s in γ.a..γ.b, deriv γ s *
            (Complex.exp (γ s * (t : ℂ)) * (resolvent A (γ s)) i j))) =
    (2 * Real.pi * I)⁻¹ *
      ((FreeAbelianGroup.coeff γ Γ : ℂ) *
        ∫ s in γ.a..γ.b, deriv γ s *
          (scalarLaguerreCoeff n τ α (γ s) * (resolvent A (γ s)) i j)) := by
  have hres := TauCeti.Contour.Cycle.continuousOn_resolvent
    (TauCeti.Contour.Cycle.isIn_iff.mpr fun _ hz ↦
      spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).2)
  let c₀ : ℂ := (2 * Real.pi * I)⁻¹ * (FreeAbelianGroup.coeff γ Γ : ℂ)
  have hfactor : ∀ t : ℝ, (genLaguerreFun n τ α t : ℂ) *
      ((2 * Real.pi * I)⁻¹ * ((FreeAbelianGroup.coeff γ Γ : ℂ) *
        ∫ s in γ.a..γ.b, deriv γ s *
          (Complex.exp (γ s * (t : ℂ)) * (resolvent A (γ s)) i j))) =
      c₀ * ∫ s in γ.a..γ.b, (genLaguerreFun n τ α t : ℂ) * (deriv γ s *
        (Complex.exp (γ s * (t : ℂ)) * (resolvent A (γ s)) i j)) := by
    intro t
    rw [intervalIntegral.integral_const_mul]
    simp only [c₀]
    ring
  simp_rw [hfactor]
  rw [integral_const_mul]
  have hswap_lhs : (∫ t : ℝ in Set.Ioi (0 : ℝ), ∫ s in γ.a..γ.b,
      (genLaguerreFun n τ α t : ℂ) * (deriv γ s *
        (Complex.exp (γ s * (t : ℂ)) * (resolvent A (γ s)) i j))) =
      ∫ s in γ.a..γ.b, deriv γ s *
        (scalarLaguerreCoeff n τ α (γ s) * (resolvent A (γ s)) i j) := by
    conv_lhs =>
      enter [2, t]
      rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, Complex.real_smul]
    conv_rhs =>
      rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, Complex.real_smul]
    rw [integral_const_mul]
    congr 1
    let μ := volume.restrict (Set.Ioi (0 : ℝ))
    let ν := volume.restrict (Ι γ.a γ.b)
    let F : ℝ → ℝ → ℂ := fun t s ↦ (genLaguerreFun n τ α t : ℂ) * (deriv γ s *
      (Complex.exp (γ s * (t : ℂ)) * (resolvent A (γ s)) i j))
    have hint_prod : Integrable (Function.uncurry F) (μ.prod ν) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (genLaguerreFun n τ α p.1 : ℂ))
          (μ.prod ν) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (memLp_genLaguerreFun hτ hα n).aestronglyMeasurable).comp_fst
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv γ p.2) (μ.prod ν) :=
        γ.intervalIntegrable_deriv.def'.aestronglyMeasurable.comp_snd
      have h3_cont : ContinuousOn
          (fun p : ℝ × ℝ ↦ Complex.exp (γ p.2 * (p.1 : ℂ)) * (resolvent A (γ p.2)) i j)
          (Set.univ ×ˢ uIcc γ.a γ.b) := by
        have hγ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ γ p.2) (Set.univ ×ˢ uIcc γ.a γ.b) :=
          γ.continuousOn.comp continuousOn_snd fun _ hp ↦ (mem_prod.mp hp).2
        have hexp_c : ContinuousOn (fun p : ℝ × ℝ ↦ Complex.exp (γ p.2 * (p.1 : ℂ)))
            (Set.univ ×ˢ uIcc γ.a γ.b) :=
          Complex.continuous_exp.comp_continuousOn
            (hγ_cont.mul (Complex.continuous_ofReal.comp continuous_fst).continuousOn)
        have hres_c : ContinuousOn (fun p : ℝ × ℝ ↦ (resolvent A (γ p.2)) i j)
            (Set.univ ×ˢ uIcc γ.a γ.b) := by
          have h1' : ContinuousOn (fun p : ℝ × ℝ ↦ resolvent A (γ p.2))
              (Set.univ ×ˢ uIcc γ.a γ.b) :=
            hres.comp hγ_cont fun p hp ↦
              TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, p.2, (mem_prod.mp hp).2, rfl⟩
          exact (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn h1')
        exact hexp_c.mul hres_c
      have h3 : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ Complex.exp (γ p.2 * (p.1 : ℂ)) * (resolvent A (γ p.2)) i j)
          (μ.prod ν) :=
        (h3_cont.aestronglyMeasurable
          (MeasurableSet.univ.prod measurableSet_uIcc)).mono_measure
          (by
            rw [Measure.prod_restrict]
            exact Measure.restrict_mono (Set.prod_mono (subset_univ _) uIoc_subset_uIcc) le_rfl)
      have hg1 : Integrable (fun t : ℝ ↦ |genLaguerreFun n τ α t| * Real.exp (-δ * t)) μ := by
        simpa only [Pi.mul_def, one_mul, Real.norm_eq_abs] using
          (memLp_genLaguerreFun hτ hα n).norm.integrable_mul (memLp_const_mul_exp_neg (C := 1) hδ)
      have hg2 : Integrable (fun s : ℝ ↦ ‖deriv γ s‖ * R') ν :=
        γ.intervalIntegrable_deriv.def'.norm.mul_const R'
      refine (hg1.mul_prod hg2).mono' (h1.mul (h2.mul h3)) ?_
      have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p ∈ Set.Ioi (0 : ℝ) ×ˢ Ι γ.a γ.b := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_uIoc)
      filter_upwards [hprod_ae] with p hp
      have hs_mem : γ p.2 ∈ TauCeti.Contour.Cycle.trace Γ :=
        TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, p.2, uIoc_subset_uIcc hp.2, rfl⟩
      have hre : (γ p.2).re ≤ -δ := hre_le (γ p.2) hs_mem
      have hexp_b : ‖Complex.exp (γ p.2 * (p.1 : ℂ))‖ ≤ Real.exp (-δ * p.1) := by
        have ht0 : 0 ≤ p.1 := le_of_lt hp.1
        rw [Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hres_b : ‖(resolvent A (γ p.2)) i j‖ ≤ R' :=
        (Matrix.norm_apply_le_frobenius_norm (resolvent A (γ p.2)) i j).trans (hR' (γ p.2) hs_mem)
      dsimp only [F]
      rw [Function.uncurry_apply_pair, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      calc
        |genLaguerreFun n τ α p.1| * (‖deriv γ p.2‖ *
            (‖Complex.exp (γ p.2 * (p.1 : ℂ))‖ * ‖(resolvent A (γ p.2)) i j‖))
          ≤ |genLaguerreFun n τ α p.1| * (‖deriv γ p.2‖ * (Real.exp (-δ * p.1) * R')) := by
              gcongr
        _ = (|genLaguerreFun n τ α p.1| * Real.exp (-δ * p.1)) * (‖deriv γ p.2‖ * R') := by ring
    have hswap := MeasureTheory.integral_integral_swap hint_prod
    change (∫ t : ℝ in Set.Ioi (0 : ℝ), ∫ s in Ι γ.a γ.b, F t s) = _ at hswap
    rw [hswap]
    refine setIntegral_congr_fun measurableSet_uIoc fun s _ ↦ ?_
    have hrew : (fun t : ℝ ↦ F t s) = fun t : ℝ ↦
        deriv γ s * ((Complex.exp (γ s * (t : ℂ)) * (genLaguerreFun n τ α t : ℂ)) *
          (resolvent A (γ s)) i j) := by
      ext t; simp only [F]; ring
    rw [hrew, integral_const_mul, integral_mul_const, scalarLaguerreCoeff_def]
    simp_rw [expKernel_def]
    rfl
  rw [hswap_lhs]
  simp only [c₀]
  ring

private lemma integrableOn_curve_laguerre_term {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (n : ℕ) {A : Matrix ι ι ℂ}
    {Γ : TauCeti.Contour.Cycle} (hΓ : Γ.IsIn (leftHalfPlane \ spectrum ℂ A))
    {δ R' : ℝ} (hδ : 0 < δ) (hre_le : ∀ z ∈ TauCeti.Contour.Cycle.trace Γ, z.re ≤ -δ)
    (hR' : ∀ z ∈ TauCeti.Contour.Cycle.trace Γ, ‖resolvent A z‖ ≤ R')
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) (hγ : γ ∈ FreeAbelianGroup.support Γ) (i j : ι) :
    IntegrableOn (fun t : ℝ ↦ (genLaguerreFun n τ α t : ℂ) * ((2 * Real.pi * I)⁻¹ *
      ((FreeAbelianGroup.coeff γ Γ : ℂ) * ∫ s in γ.a..γ.b, deriv γ s *
        (Complex.exp (γ s * (t : ℂ)) * (resolvent A (γ s)) i j))))
      (Set.Ioi (0 : ℝ)) := by
  have hres := TauCeti.Contour.Cycle.continuousOn_resolvent
    (TauCeti.Contour.Cycle.isIn_iff.mpr fun _ hz ↦
      spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).2)
  have hres_cont : ContinuousOn (fun s ↦ (resolvent A (γ s)) i j) (uIcc γ.a γ.b) :=
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn
      (hres.comp γ.continuousOn fun s hs ↦
        TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, s, hs, rfl⟩))
  obtain ⟨Mγ_z, hMγ_z⟩ := isCompact_uIcc.exists_bound_of_continuousOn γ.continuousOn.norm
  have hcont_int : Continuous fun t : ℝ ↦ ∫ s in γ.a..γ.b, deriv γ s *
      (Complex.exp (γ s * (t : ℂ)) * (resolvent A (γ s)) i j) := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let B₀ : ℝ := max (|t₀| + 1) 0
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun s ↦ ‖deriv γ s‖ * (Real.exp (B₀ * max Mγ_z 0) * R')) (x₀ := t₀) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      have hmeas_t : AEStronglyMeasurable
          (fun s ↦ deriv γ s * (Complex.exp (γ s * (t : ℂ)) * (resolvent A (γ s)) i j))
          (volume.restrict (Ι γ.a γ.b)) :=
        (γ.intervalIntegrable_deriv.mul_continuousOn
          ((Complex.continuous_exp.comp_continuousOn
            (γ.continuousOn.mul continuousOn_const)).mul hres_cont)).def'.aestronglyMeasurable
      exact hmeas_t
    · filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      have hs_mem : γ s ∈ TauCeti.Contour.Cycle.trace Γ :=
        TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, s, uIoc_subset_uIcc hs, rfl⟩
      have ht_le : |t| ≤ B₀ := by
        have hdist : |t - t₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
        have htri := abs_add_le (t - t₀) t₀
        rw [sub_add_cancel] at htri
        exact (by linarith : |t| ≤ |t₀| + 1).trans (le_max_left _ _)
      have hγ_le : ‖γ s‖ ≤ max Mγ_z 0 := by
        simpa only [Real.norm_eq_abs, abs_norm] using
          (hMγ_z s (uIoc_subset_uIcc hs)).trans (le_max_left Mγ_z 0)
      have hexp_le : ‖Complex.exp (γ s * (t : ℂ))‖ ≤ Real.exp (B₀ * max Mγ_z 0) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        calc
          (γ s * (t : ℂ)).re ≤ ‖γ s * (t : ℂ)‖ := Complex.re_le_norm _
          _ = ‖γ s‖ * |t| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ max Mγ_z 0 * B₀ := mul_le_mul hγ_le ht_le (abs_nonneg t) (le_max_right _ _)
          _ = B₀ * max Mγ_z 0 := mul_comm _ _
      have hres_le : ‖(resolvent A (γ s)) i j‖ ≤ R' :=
        (Matrix.norm_apply_le_frobenius_norm (resolvent A (γ s)) i j).trans (hR' (γ s) hs_mem)
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hexp_le hres_le (norm_nonneg _)
        (Real.exp_pos _).le) (norm_nonneg _)
    · exact γ.intervalIntegrable_deriv.norm.mul_const _
    · refine Filter.Eventually.of_forall fun s _ ↦ ?_
      fun_prop
  have hmeas_γ : AEStronglyMeasurable
      (fun t : ℝ ↦ (genLaguerreFun n τ α t : ℂ) * ((2 * Real.pi * I)⁻¹ *
        ((FreeAbelianGroup.coeff γ Γ : ℂ) * ∫ s in γ.a..γ.b, deriv γ s *
          (Complex.exp (γ s * (t : ℂ)) * (resolvent A (γ s)) i j))))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (memLp_genLaguerreFun hτ hα n).aestronglyMeasurable).mul
      (continuous_const.mul (continuous_const.mul hcont_int)).aestronglyMeasurable
  let Mγ : ℝ := ‖(2 * Real.pi * I)⁻¹ * (FreeAbelianGroup.coeff γ Γ : ℂ)‖ *
    ((∫ s in Ι γ.a γ.b, ‖deriv γ s‖) * R')
  have hdom_γ : IntegrableOn (fun t : ℝ ↦ |genLaguerreFun n τ α t| * (Mγ * Real.exp (-δ * t)))
      (Set.Ioi (0 : ℝ)) :=
    (memLp_genLaguerreFun hτ hα n).norm.integrable_mul (memLp_const_mul_exp_neg hδ)
  refine hdom_γ.mono' hmeas_γ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  have hnorm_int : ‖∫ s in γ.a..γ.b, deriv γ s *
      (Complex.exp (γ s * (t : ℂ)) * (resolvent A (γ s)) i j)‖ ≤
      (∫ s in Ι γ.a γ.b, ‖deriv γ s‖) * (Real.exp (-δ * t) * R') := by
    have hbd : ∀ᵐ s ∂volume.restrict (Ι γ.a γ.b),
        ‖deriv γ s * (Complex.exp (γ s * (t : ℂ)) * (resolvent A (γ s)) i j)‖ ≤
          ‖deriv γ s‖ * (Real.exp (-δ * t) * R') := by
      refine ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ ?_
      have hs_mem : γ s ∈ TauCeti.Contour.Cycle.trace Γ :=
        TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, s, uIoc_subset_uIcc hs, rfl⟩
      have hre : (γ s).re ≤ -δ := hre_le (γ s) hs_mem
      have hexp_b : ‖Complex.exp (γ s * (t : ℂ))‖ ≤ Real.exp (-δ * t) := by
        rw [Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hres_b : ‖(resolvent A (γ s)) i j‖ ≤ R' :=
        (Matrix.norm_apply_le_frobenius_norm (resolvent A (γ s)) i j).trans (hR' (γ s) hs_mem)
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hexp_b hres_b (norm_nonneg _)
        (Real.exp_pos _).le) (norm_nonneg _)
    calc
      ‖∫ s in γ.a..γ.b, deriv γ s *
          (Complex.exp (γ s * (t : ℂ)) * (resolvent A (γ s)) i j)‖
        ≤ ∫ s in Ι γ.a γ.b, ‖deriv γ s *
            (Complex.exp (γ s * (t : ℂ)) * (resolvent A (γ s)) i j)‖ :=
          intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ s in Ι γ.a γ.b, ‖deriv γ s‖ * (Real.exp (-δ * t) * R') :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (γ.intervalIntegrable_deriv.norm.mul_const _).def' hbd
      _ = (∫ s in Ι γ.a γ.b, ‖deriv γ s‖) * (Real.exp (-δ * t) * R') :=
          integral_mul_const _ _
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Mγ]
  have hfactor_norm : ‖(2 * Real.pi * I)⁻¹‖ *
      (‖(FreeAbelianGroup.coeff γ Γ : ℂ)‖ *
        ‖∫ s in γ.a..γ.b, deriv γ s *
          (Complex.exp (γ s * (t : ℂ)) * (resolvent A (γ s)) i j)‖) ≤
      ‖(2 * Real.pi * I)⁻¹‖ * ‖(FreeAbelianGroup.coeff γ Γ : ℂ)‖ *
        ((∫ s in Ι γ.a γ.b, ‖deriv γ s‖) * R') * Real.exp (-δ * t) := by
    calc
      ‖(2 * Real.pi * I)⁻¹‖ *
          (‖(FreeAbelianGroup.coeff γ Γ : ℂ)‖ *
            ‖∫ s in γ.a..γ.b, deriv γ s *
              (Complex.exp (γ s * (t : ℂ)) * (resolvent A (γ s)) i j)‖)
        ≤ ‖(2 * Real.pi * I)⁻¹‖ *
            (‖(FreeAbelianGroup.coeff γ Γ : ℂ)‖ *
              ((∫ s in Ι γ.a γ.b, ‖deriv γ s‖) * (Real.exp (-δ * t) * R'))) := by
            gcongr
      _ = ‖(2 * Real.pi * I)⁻¹‖ * ‖(FreeAbelianGroup.coeff γ Γ : ℂ)‖ *
            ((∫ s in Ι γ.a γ.b, ‖deriv γ s‖) * R') * Real.exp (-δ * t) := by ring
  exact mul_le_mul_of_nonneg_left hfactor_norm (abs_nonneg _)

private lemma integrableOn_Ioi_finset_sum_complex {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi (0 : ℝ))) :
    IntegrableOn (fun t : ℝ ↦ ∑ i ∈ s, f i t) (Set.Ioi (0 : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma integral_Ioi_finset_sum_complex {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi (0 : ℝ))) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ), ∑ i ∈ s, f i t) =
      ∑ i ∈ s, ∫ t : ℝ in Set.Ioi (0 : ℝ), f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_Ioi_finset_sum_complex s fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

/-- Proposition `\ref{p:func cal}` (`LO.tex` lines 308–355): for a stable matrix `A`, the matrix
Laguerre coefficient `S_{n,τ,α,A}` equals `s_{n,τ,α}(A)` via the holomorphic functional calculus. -/
theorem matrixLaguerreCoeff_eq_holomorphicCalculus {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (n : ℕ) {A : Matrix ι ι ℂ} (hA : IsStableMatrix A) :
    matrixLaguerreCoeff n τ α A =
      TauCeti.holomorphicCalculusOn A leftHalfPlane hA.subset_leftHalfPlane
        (scalarLaguerreHolFun hτ hα n) := by
  obtain ⟨Γ, hΓ, hn, hw⟩ :=
    (spectrum.isCompact (𝕜 := ℂ) A).exists_cycle_windingNumber_eq_one
      leftHalfPlane.isOpen hA.subset_leftHalfPlane
  have htr_comp : IsCompact (TauCeti.Contour.Cycle.trace Γ) :=
    TauCeti.Contour.Cycle.isCompact_trace Γ
  have hres := TauCeti.Contour.Cycle.continuousOn_resolvent
    (TauCeti.Contour.Cycle.isIn_iff.mpr fun _ hz ↦
      spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).2)
  obtain ⟨R, hR⟩ := htr_comp.exists_bound_of_continuousOn hres
  let R' : ℝ := max R 0
  have hR' : ∀ z ∈ TauCeti.Contour.Cycle.trace Γ, ‖resolvent A z‖ ≤ R' :=
    fun z hz ↦ (hR z hz).trans (le_max_left R 0)
  ext i j
  have hLHS : (matrixLaguerreCoeff n τ α A) i j =
      ∫ t : ℝ in Set.Ioi (0 : ℝ),
        (genLaguerreFun n τ α t : ℂ) *
          ((2 * Real.pi * I)⁻¹ *
            TauCeti.Contour.Cycle.integral
              (fun z ↦ Complex.exp (z * (t : ℂ)) * (resolvent A z) i j) Γ) := by
    change entryCLM i j (matrixLaguerreCoeff n τ α A) = _
    rw [continuousLinearMap_matrixLaguerreCoeff hτ hα n hA (entryCLM i j)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hexp_int := holomorphicCalculusOn_entry_eq hA (expHolFun t) hΓ hn hw i j
    rw [holomorphicCalculusOn_expHolFun A hA t] at hexp_int
    change (genLaguerreFun n τ α t : ℂ) * (matrixExpKernel A t) i j = _
    rw [hexp_int]
    congr 2
    refine TauCeti.Contour.Cycle.integral_congr fun z hz ↦ ?_
    have hzU := (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).1
    simp [TauCeti.HolomorphicFunctions.extend_apply _ ⟨z, hzU⟩, expHolFun]
  have hRHS : (TauCeti.holomorphicCalculusOn A leftHalfPlane hA.subset_leftHalfPlane
      (scalarLaguerreHolFun hτ hα n)) i j =
      (2 * Real.pi * I)⁻¹ *
        TauCeti.Contour.Cycle.integral
          (fun z ↦ scalarLaguerreCoeff n τ α z * (resolvent A z) i j) Γ := by
    rw [holomorphicCalculusOn_entry_eq hA (scalarLaguerreHolFun hτ hα n) hΓ hn hw i j]
    congr 1
    refine TauCeti.Contour.Cycle.integral_congr fun z hz ↦ ?_
    have hzU := (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).1
    rw [TauCeti.HolomorphicFunctions.extend_apply _ ⟨z, hzU⟩]
    exact congrArg (· * resolvent A z i j)
      (TauCeti.HolomorphicFunctions.of_apply (scalarLaguerreCoeff n τ α) _ ⟨z, hzU⟩)
  rw [hLHS, hRHS]
  by_cases hne : (TauCeti.Contour.Cycle.trace Γ).Nonempty
  · obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := htr_comp.exists_isMaxOn hne continuous_re.continuousOn
    have hz₀_lt : z₀.re < 0 :=
      mem_leftHalfPlane_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz₀_mem).1
    set δ : ℝ := -z₀.re
    have hδ : 0 < δ := by simp [δ]; linarith
    have hre_le : ∀ z ∈ TauCeti.Contour.Cycle.trace Γ, z.re ≤ -δ := by
      intro z hz
      have hmax : z.re ≤ z₀.re := hz₀_max hz
      simp only [δ]
      linarith
    have hrew_sum : (fun t : ℝ ↦ (genLaguerreFun n τ α t : ℂ) * ((2 * Real.pi * I)⁻¹ *
        TauCeti.Contour.Cycle.integral
          (fun z ↦ Complex.exp (z * (t : ℂ)) * (resolvent A z) i j) Γ)) =
        fun t : ℝ ↦ ∑ γ ∈ FreeAbelianGroup.support Γ,
          (genLaguerreFun n τ α t : ℂ) * ((2 * Real.pi * I)⁻¹ *
            ((FreeAbelianGroup.coeff γ Γ : ℂ) * ∫ s in γ.a..γ.b, deriv γ s *
              (Complex.exp (γ s * (t : ℂ)) * (resolvent A (γ s)) i j))) := by
      ext t
      rw [TauCeti.Contour.Cycle.integral_eq_sum_support, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      simp [zsmul_eq_mul]
    rw [hrew_sum,
      integral_Ioi_finset_sum_complex (FreeAbelianGroup.support Γ)
        (integrableOn_curve_laguerre_term hτ hα n hΓ hδ hre_le hR' · · i j),
      TauCeti.Contour.Cycle.integral_eq_sum_support, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    simpa [zsmul_eq_mul] using
      integral_curve_laguerre_swap hτ hα n hΓ hδ hre_le hR' γ hγ i j
  · have hsupp : FreeAbelianGroup.support Γ = ∅ :=
      Finset.eq_empty_of_forall_notMem fun γ hγ ↦
        hne ⟨γ γ.a, TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, γ.a, left_mem_uIcc, rfl⟩⟩
    simp [TauCeti.Contour.Cycle.integral_eq_sum_support, hsupp]

end FrobeniusCalculus

end Papers.arxiv_2312_07291
