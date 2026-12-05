module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang,
"Minimum number-phase uncertainty states via weighted Bergman spaces",
arXiv:2307.07152 (v1), https://arxiv.org/abs/2307.07152.
Original paper copyright (c) 2023 Yi C. Huang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map

import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Hilbert-Space Structure and Orthonormal Taylor Basis on $H^2(\mathbb{D})$

This module equips the classical complex disc Hardy space `Complex.DiskHardySpace 2`
($H^2(\mathbb{D})$, denoted $\mathcal{H}_1$ in `arXiv:2307.07152v1` as the $\lambda = 1$ limit of
the weighted Bergman scale $\mathcal{H}_\lambda$) with its canonical complex Hilbert-space
structure, constructs the linear isometric equivalence with boundary Hardy space
`TauCeti.HardySpace`, proves the radial-limit inner product formula
$$\langle f, g \rangle = \lim_{r \to 1^-} \int_0^{2\pi} \overline{f(r e^{i\theta})}
  g(r e^{i\theta}) \frac{\mathrm{d}\theta}{2\pi},$$
and establishes the orthonormal Taylor Hilbert basis $\{z^n : n \ge 0\}$ together with its power
series and term-by-term Euler derivative expansion $z f'(z) = \sum_{n=0}^\infty n \langle z^n, f
\rangle z^n$ on the open unit disc `Metric.ball (0 : ℂ) 1`.

## Main declarations

* `Papers.arxiv_2307_07152.DiskHardySpace.memℓp_taylorCoeff`,
  `Papers.arxiv_2307_07152.DiskHardySpace.satisfiesHardyBound_diskFunction`:
  square-summability of Taylor coefficients on `DiskHardySpace 2` and uniform radial $L^2$ bound for
  `TauCeti.HardySpace.diskFunction`.
* `Papers.arxiv_2307_07152.DiskHardySpace.equivTauCetiHardy`,
  `Papers.arxiv_2307_07152.DiskHardySpace.repr_equivTauCetiHardy`,
  `Papers.arxiv_2307_07152.DiskHardySpace.diskFunction_equivTauCetiHardy`,
  `Papers.arxiv_2307_07152.DiskHardySpace.equivTauCetiHardy_symm_apply_of_mem`,
  `Papers.arxiv_2307_07152.DiskHardySpace.equivTauCetiHardy_symm_apply_of_notMem`:
  linear isometric equivalence `DiskHardySpace 2 ≃ₗᵢ[ℂ] TauCeti.HardySpace` identifying Taylor
  coefficients with nonnegative boundary Fourier modes and interior values with `diskFunction`.
* `Papers.arxiv_2307_07152.DiskHardySpace.instInnerTwo`,
  `Papers.arxiv_2307_07152.DiskHardySpace.instInnerProductSpaceTwo`,
  `Papers.arxiv_2307_07152.DiskHardySpace.inner_eq_equivTauCetiHardy`,
  `Papers.arxiv_2307_07152.DiskHardySpace.hasSum_conj_taylorCoeff_mul`,
  `Papers.arxiv_2307_07152.DiskHardySpace.inner_eq_tsum_taylorCoeff`,
  `Papers.arxiv_2307_07152.DiskHardySpace.tendsto_radialInner`:
  `InnerProductSpace ℂ (DiskHardySpace 2)` instance compatible with the Banach norm on
  `DiskHardySpace 2`, Taylor-coefficient Parseval inner product, and radial-limit integral formula.
* `Papers.arxiv_2307_07152.DiskHardySpace.hardyTaylorBasis`,
  `Papers.arxiv_2307_07152.DiskHardySpace.hardyTaylorBasis_def`,
  `Papers.arxiv_2307_07152.DiskHardySpace.hardyTaylorBasis_eq_monomial`,
  `Papers.arxiv_2307_07152.DiskHardySpace.hardyTaylorBasis_apply_of_mem`,
  `Papers.arxiv_2307_07152.DiskHardySpace.hardyTaylorBasis_apply_of_notMem`,
  `Papers.arxiv_2307_07152.DiskHardySpace.repr_hardyTaylorBasis`,
  `Papers.arxiv_2307_07152.DiskHardySpace.inner_hardyTaylorBasis`,
  `Papers.arxiv_2307_07152.DiskHardySpace.apply_zero_eq_inner_hardyTaylorBasis_zero`,
  `Papers.arxiv_2307_07152.DiskHardySpace.hasSum_inner_hardyTaylorBasis_mul_pow`,
  `Papers.arxiv_2307_07152.DiskHardySpace.hasSum_nat_mul_inner_hardyTaylorBasis_mul_pow`:
  the orthonormal Taylor Hilbert basis $\{z^n : n \ge 0\}$ of `DiskHardySpace 2` and its interior
  power-series and Euler-derivative expansions.

## Source correspondence

* `arXiv:2307.07152v1`, Section 1 (Introduction):
  - Display defining $\mathcal{H}_1$ with radial-limit inner product
    $\lim_{r \to 1} \int_0^{2\pi} f(r e^{i\theta}) \overline{f(r e^{i\theta})}
    \frac{\mathrm{d}\theta}{2\pi}$: `instInnerTwo`, `instInnerProductSpaceTwo`,
    `inner_eq_tsum_taylorCoeff`, `tendsto_radialInner`.
  - Orthonormal Taylor basis $\{z^n : n \ge 0\}$ of $\mathcal{H}_1$: `hardyTaylorBasis`,
    `hardyTaylorBasis_eq_monomial`, `hardyTaylorBasis_apply_of_mem`, `repr_hardyTaylorBasis`,
    `inner_hardyTaylorBasis`, `hasSum_inner_hardyTaylorBasis_mul_pow`.
  - Analytic representation of the number operator $N f(z) = z \frac{\partial}{\partial z} f(z)$
    and evaluation at $0$ for the backward shift $\Phi_1$:
    `apply_zero_eq_inner_hardyTaylorBasis_zero`, `hasSum_nat_mul_inner_hardyTaylorBasis_mul_pow`.
* `arXiv:2307.07152v1`, Section 3 (Conclusion): $\lambda \to 1$ Hardy-space limit setting on
  $\mathcal{H}_1 = H^2(\mathbb{D})$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_07152

open Complex Complex.DiskHardySpace Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Real

namespace DiskHardySpace

/-! ### Section 1: Linear Isometric Equivalence with Boundary Hardy Space -/

/-- The Taylor coefficient sequence of `f : DiskHardySpace 2` at `0` belongs to `ℓ²(ℕ, ℂ)`. -/
theorem memℓp_taylorCoeff (f : DiskHardySpace 2) :
    Memℓp (fun n : ℕ ↦ taylorCoeffCLM 2 n f) 2 :=
  memℓp_gen <| by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (parseval_diskHardySpace_two f).summable

private lemma radialMean_two_diskFunction_eq_circleAverage
    (x : TauCeti.HardySpace) (r : ℝ) :
    radialMean 2 x.diskFunction r =
      Real.circleAverage (fun w ↦ ‖x.diskFunction w‖ ^ 2) 0 r := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h1 := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
    (fun w ↦ ‖x.diskFunction w‖ ^ 2) 0 r
  simp only [add_zero] at h1
  rw [← h1, radialMean_def, PolydiscHardyCore.unitCircleMeasure_def]
  congr 1; funext t
  have hchar : PolydiscHardyCore.circleChar t = (AddCircle.toCircle t : ℂ) := by
    rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul]
  rw [hchar, Real.rpow_two]

/-- For every boundary Hardy function `x : TauCeti.HardySpace`, its holomorphic disc extension
`x.diskFunction` has uniformly bounded radial $L^2$ means on `[0, 1)`. -/
theorem satisfiesHardyBound_diskFunction (x : TauCeti.HardySpace) :
    SatisfiesHardyBound 2 x.diskFunction := by
  rw [satisfiesHardyBound_iff]
  refine ⟨‖x‖ ^ 2, fun r hr ↦ ?_⟩
  have hlim : Tendsto (radialMean 2 x.diskFunction) (𝓝[<] (1 : ℝ)) (𝓝 (‖x‖ ^ 2)) := by
    simpa only [← radialMean_two_diskFunction_eq_circleAverage] using
      x.tendsto_circleAverage_norm_sq_diskFunction
  exact ge_of_tendsto hlim <| by
    filter_upwards [Ioo_mem_nhdsLT hr.2] with s hs
    exact radialMean_mono two_pos x.differentiableOn_diskFunction hr.1 hs.1.le hs.2

private lemma repr_symm_taylorCoeff_diskFunction (f : DiskHardySpace 2) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (TauCeti.hardyBasis.repr.symm ⟨fun n ↦ taylorCoeffCLM 2 n f, memℓp_taylorCoeff f⟩).diskFunction
      z = f z := by
  set x : TauCeti.HardySpace :=
    TauCeti.hardyBasis.repr.symm ⟨fun n ↦ taylorCoeffCLM 2 n f, memℓp_taylorCoeff f⟩
  have hcoeff : ∀ n : ℕ,
      fourierCoeff (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n =
        taylorCoeffCLM 2 n f := fun n ↦ by
    rw [← TauCeti.hardyBasis_repr]
    exact congrFun (congrArg Subtype.val
      (TauCeti.hardyBasis.repr.apply_symm_apply
        ⟨fun m ↦ taylorCoeffCLM 2 m f, memℓp_taylorCoeff f⟩)) n
  rw [TauCeti.HardySpace.diskFunction_def]
  simp_rw [hcoeff]
  exact (hasSum_taylorCoeffCLM_mul_pow f hz).tsum_eq

/-- Canonical complex-linear isometric equivalence between the analytic disc Hardy space
`DiskHardySpace 2` and the boundary Hardy space `TauCeti.HardySpace`. -/
def equivTauCetiHardy : DiskHardySpace 2 ≃ₗᵢ[ℂ] TauCeti.HardySpace where
  toFun f := TauCeti.hardyBasis.repr.symm ⟨fun n ↦ taylorCoeffCLM 2 n f, memℓp_taylorCoeff f⟩
  invFun x := mkOfDifferentiableOn x.diskFunction x.differentiableOn_diskFunction
    (satisfiesHardyBound_diskFunction x)
  left_inv f := ext fun z hz ↦ by
    rw [mkOfDifferentiableOn_apply_of_mem _ _ hz]
    exact repr_symm_taylorCoeff_diskFunction f hz
  right_inv x := by
    let g : DiskHardySpace 2 := mkOfDifferentiableOn x.diskFunction
      x.differentiableOn_diskFunction (satisfiesHardyBound_diskFunction x)
    let y : TauCeti.HardySpace :=
      TauCeti.hardyBasis.repr.symm ⟨fun n ↦ taylorCoeffCLM 2 n g, memℓp_taylorCoeff g⟩
    suffices hyx : y - x = 0 from sub_eq_zero.mp hyx
    rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
    intro z hz
    have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hsub : (y - x).diskFunction z = y.diskFunction z - x.diskFunction z := by
      rw [sub_eq_add_neg, TauCeti.HardySpace.diskFunction_add y (-x) hlt,
        ← neg_one_smul ℂ x, TauCeti.HardySpace.diskFunction_smul x (-1),
        neg_one_mul, ← sub_eq_add_neg]
    rw [hsub, Pi.zero_apply, repr_symm_taylorCoeff_diskFunction g hz,
      mkOfDifferentiableOn_apply_of_mem _ _ hz, sub_self]
  map_add' f g := by
    rw [← map_add]
    congr 1
    exact lp.ext (funext fun n ↦ map_add (taylorCoeffCLM 2 n) f g)
  map_smul' c f := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    exact lp.ext (funext fun n ↦ map_smul (taylorCoeffCLM 2 n) c f)
  norm_map' f := by
    let c : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ taylorCoeffCLM 2 n f, memℓp_taylorCoeff f⟩
    change ‖TauCeti.hardyBasis.repr.symm c‖ = ‖f‖
    have hsq : ‖TauCeti.hardyBasis.repr.symm c‖ ^ 2 = ‖f‖ ^ 2 := by
      have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) c
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
      rw [LinearIsometryEquiv.norm_map, hlp]
      exact (parseval_diskHardySpace_two f).tsum_eq
    nlinarith [norm_nonneg (TauCeti.hardyBasis.repr.symm c), norm_nonneg f]

/-- The `n`-th coordinate of `equivTauCetiHardy f` in `TauCeti.hardyBasis` is the `n`-th Taylor
coefficient `taylorCoeffCLM 2 n f`. -/
@[simp, grind =]
theorem repr_equivTauCetiHardy (f : DiskHardySpace 2) (n : ℕ) :
    TauCeti.hardyBasis.repr (equivTauCetiHardy f) n = taylorCoeffCLM 2 n f :=
  congrFun (congrArg Subtype.val
    (TauCeti.hardyBasis.repr.apply_symm_apply
      ⟨fun m ↦ taylorCoeffCLM 2 m f, memℓp_taylorCoeff f⟩)) n

/-- On the open unit disc `Metric.ball (0 : ℂ) 1`, the disc extension of `equivTauCetiHardy f`
coincides with `f`. -/
@[simp, grind =]
theorem diskFunction_equivTauCetiHardy (f : DiskHardySpace 2) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (equivTauCetiHardy f).diskFunction z = f z :=
  repr_symm_taylorCoeff_diskFunction f hz

/-- On `Metric.ball (0 : ℂ) 1`, `equivTauCetiHardy.symm x` evaluates to `x.diskFunction`. -/
@[simp, grind =]
theorem equivTauCetiHardy_symm_apply_of_mem (x : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    equivTauCetiHardy.symm x z = x.diskFunction z :=
  mkOfDifferentiableOn_apply_of_mem x.differentiableOn_diskFunction
    (satisfiesHardyBound_diskFunction x) hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `equivTauCetiHardy.symm x` vanishes. -/
@[simp, grind =]
theorem equivTauCetiHardy_symm_apply_of_notMem (x : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    equivTauCetiHardy.symm x z = 0 :=
  (equivTauCetiHardy.symm x).eq_zero_of_notMem hz

/-! ### Section 2: Hilbert-Space Inner Product and Radial-Limit Formula -/

/-- Complex inner product on `DiskHardySpace 2`, transported from `TauCeti.HardySpace` via
`equivTauCetiHardy` (conjugate-linear in the first argument, linear in the second). -/
instance instInnerTwo : Inner ℂ (DiskHardySpace 2) where
  inner f g := ⟪equivTauCetiHardy f, equivTauCetiHardy g⟫_ℂ

/-- Definitional formula for the inner product on `DiskHardySpace 2` via `equivTauCetiHardy`. -/
theorem inner_eq_equivTauCetiHardy (f g : DiskHardySpace 2) :
    ⟪f, g⟫_ℂ = ⟪equivTauCetiHardy f, equivTauCetiHardy g⟫_ℂ :=
  rfl

/-- `DiskHardySpace 2` is a complex Hilbert space (`InnerProductSpace ℂ (DiskHardySpace 2)`) whose
underlying `NormedSpace ℂ (DiskHardySpace 2)` instance is definitionally the canonical Hardy
Banach-space structure. -/
instance instInnerProductSpaceTwo : InnerProductSpace ℂ (DiskHardySpace 2) where
  toNormedSpace := inferInstance
  toInner := instInnerTwo
  norm_sq_eq_re_inner f := by
    rw [inner_eq_equivTauCetiHardy, ← norm_sq_eq_re_inner (𝕜 := ℂ),
      LinearIsometryEquiv.norm_map]
  conj_inner_symm f g := inner_conj_symm (equivTauCetiHardy f) (equivTauCetiHardy g)
  add_left f g h := by
    change ⟪equivTauCetiHardy (f + g), equivTauCetiHardy h⟫_ℂ =
      ⟪equivTauCetiHardy f, equivTauCetiHardy h⟫_ℂ +
        ⟪equivTauCetiHardy g, equivTauCetiHardy h⟫_ℂ
    rw [map_add, inner_add_left]
  smul_left f g r := by
    change ⟪equivTauCetiHardy (r • f), equivTauCetiHardy g⟫_ℂ =
      starRingEnd ℂ r * ⟪equivTauCetiHardy f, equivTauCetiHardy g⟫_ℂ
    rw [equivTauCetiHardy.map_smul, inner_smul_left]

/-- The series `∑ n, conj (taylorCoeffCLM 2 n f) * taylorCoeffCLM 2 n g` converges to `⟪f, g⟫_ℂ`. -/
theorem hasSum_conj_taylorCoeff_mul (f g : DiskHardySpace 2) :
    HasSum (fun n : ℕ ↦ starRingEnd ℂ (taylorCoeffCLM 2 n f) * taylorCoeffCLM 2 n g)
      ⟪f, g⟫_ℂ := by
  rw [inner_eq_equivTauCetiHardy, ← TauCeti.hardyBasis.repr.inner_map_map]
  refine (lp.hasSum_inner _ _).congr_fun fun n ↦ ?_
  rw [RCLike.inner_apply, repr_equivTauCetiHardy, repr_equivTauCetiHardy, mul_comm]

/-- Parseval series formula for the inner product on `DiskHardySpace 2` in terms of Taylor
coefficients at `0`. -/
theorem inner_eq_tsum_taylorCoeff (f g : DiskHardySpace 2) :
    ⟪f, g⟫_ℂ = ∑' n : ℕ, starRingEnd ℂ (taylorCoeffCLM 2 n f) * taylorCoeffCLM 2 n g :=
  (hasSum_conj_taylorCoeff_mul f g).tsum_eq.symm

private lemma continuous_norm_sq_circleSlice (h : DiskHardySpace 2) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Continuous (fun θ : ℝ ↦
      ((‖h ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ : ℂ) ^ 2)) := by
  have hmaps : ∀ θ : ℝ,
      (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
      mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr.2
  have hslice : Continuous (fun θ : ℝ ↦ h ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
    h.continuousOn.comp_continuous
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))) hmaps
  exact (Complex.continuous_ofReal.comp hslice.norm).pow 2

private lemma radialMean_two_coe_eq_circleIntegral (h : DiskHardySpace 2) (r : ℝ) :
    (radialMean 2 h r : ℂ) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((‖h ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ : ℂ) ^ 2) := by
  rw [radialMean_eq_intervalIntegral]
  simp only [Real.rpow_two]
  push_cast
  congr 1
  exact (intervalIntegral.integral_ofReal.symm).trans
    (intervalIntegral.integral_congr fun θ _ ↦ by push_cast; rfl)

/-- **Radial-limit inner product formula on $H^2(\mathbb{D})$**: as $r \to 1^-$, the normalized
circle integral $\frac{1}{2\pi} \int_0^{2\pi} \overline{f(r e^{i\theta})} g(r e^{i\theta}) \,
\mathrm{d}\theta$ converges to `⟪f, g⟫_ℂ`. -/
theorem tendsto_radialInner (f g : DiskHardySpace 2) :
    Tendsto
      (fun r : ℝ ↦ (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          starRingEnd ℂ (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
            g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
      (𝓝[<] (1 : ℝ)) (𝓝 ⟪f, g⟫_ℂ) := by
  let M : DiskHardySpace 2 → ℝ → ℂ := fun h r ↦ (radialMean 2 h r : ℂ)
  have hmean_tendsto : ∀ h : DiskHardySpace 2,
      Tendsto (M h) (𝓝[<] (1 : ℝ)) (𝓝 ((‖h‖ : ℂ) ^ 2)) :=
    fun h ↦ by
      have hreal : Tendsto (fun r : ℝ ↦ radialMean 2 h r) (𝓝[<] (1 : ℝ)) (𝓝 (‖h‖ ^ 2)) := by
        simpa only [Real.rpow_two] using tendsto_radialMean h
      simpa only [M, Function.comp_def, Complex.ofReal_pow] using
        (Complex.continuous_ofReal.tendsto (‖h‖ ^ 2)).comp hreal
  have hpol_lim : Tendsto
      (fun r : ℝ ↦
        (M (f + g) r - M (f - g) r +
          (M (f - Complex.I • g) r - M (f + Complex.I • g) r) * Complex.I) / 4)
      (𝓝[<] (1 : ℝ)) (𝓝 ⟪f, g⟫_ℂ) := by
    rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) f g]
    have hI : (RCLike.I : ℂ) = Complex.I := rfl
    rw [hI]
    exact (((hmean_tendsto (f + g)).sub (hmean_tendsto (f - g))).add
      (((hmean_tendsto (f - Complex.I • g)).sub
        (hmean_tendsto (f + Complex.I • g))).mul_const Complex.I)).div_const 4
  refine hpol_lim.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  set z : ℝ → ℂ := fun θ ↦ (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hint : ∀ h : DiskHardySpace 2,
      IntervalIntegrable (fun θ : ℝ ↦ ((‖h (z θ)‖ : ℂ) ^ 2)) volume 0 (2 * Real.pi) :=
    fun h ↦ (continuous_norm_sq_circleSlice h hr).intervalIntegrable 0 (2 * Real.pi)
  have hpt : ∀ θ : ℝ,
      starRingEnd ℂ (f (z θ)) * g (z θ) =
        (((‖(f + g) (z θ)‖ : ℂ) ^ 2 - (‖(f - g) (z θ)‖ : ℂ) ^ 2 +
          ((‖(f - Complex.I • g) (z θ)‖ : ℂ) ^ 2 -
            (‖(f + Complex.I • g) (z θ)‖ : ℂ) ^ 2) * Complex.I) / 4) := fun θ ↦ by
    have hinner : starRingEnd ℂ (f (z θ)) * g (z θ) = ⟪f (z θ), g (z θ)⟫_ℂ := by
      rw [RCLike.inner_apply, mul_comm]
    rw [hinner, inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (f (z θ)) (g (z θ))]
    simp only [RCLike.I_to_complex, DiskHardySpace.add_apply, DiskHardySpace.sub_apply,
      DiskHardySpace.smul_apply, smul_eq_mul]
    rfl
  simp_rw [show ∀ θ : ℝ,
      starRingEnd ℂ (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
        g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      starRingEnd ℂ (f (z θ)) * g (z θ) from fun _ ↦ rfl, hpt]
  dsimp only [M]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add ((hint (f + g)).sub (hint (f - g)))
      (((hint (f - Complex.I • g)).sub (hint (f + Complex.I • g))).mul_const Complex.I),
    intervalIntegral.integral_sub (hint (f + g)) (hint (f - g)),
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (hint (f - Complex.I • g)) (hint (f + Complex.I • g)),
    radialMean_two_coe_eq_circleIntegral (f + g) r,
    radialMean_two_coe_eq_circleIntegral (f - g) r,
    radialMean_two_coe_eq_circleIntegral (f - Complex.I • g) r,
    radialMean_two_coe_eq_circleIntegral (f + Complex.I • g) r]
  ring

/-! ### Section 3: Orthonormal Taylor Hilbert Basis and Term-by-Term Derivative -/

/-- The canonical orthonormal Taylor Hilbert basis $\{z^n : n \ge 0\}$ of `DiskHardySpace 2`,
obtained by transporting `TauCeti.hardyBasis` along `equivTauCetiHardy.symm`. -/
def hardyTaylorBasis : HilbertBasis ℕ ℂ (DiskHardySpace 2) :=
  TauCeti.hardyBasis.mapₗᵢ equivTauCetiHardy.symm

/-- Definitional formula for `hardyTaylorBasis`. -/
theorem hardyTaylorBasis_def :
    hardyTaylorBasis = TauCeti.hardyBasis.mapₗᵢ equivTauCetiHardy.symm :=
  rfl

/-- The `n`-th vector of `hardyTaylorBasis` is the analytic monomial `monomial 2 n`. -/
@[grind =]
theorem hardyTaylorBasis_eq_monomial (n : ℕ) :
    hardyTaylorBasis n = monomial 2 n := by
  ext z hz
  rw [hardyTaylorBasis_def, HilbertBasis.mapₗᵢ_apply,
    equivTauCetiHardy_symm_apply_of_mem _ hz, TauCeti.HardySpace.diskFunction_hardyBasis,
    monomial_apply_of_mem n hz]

/-- On `Metric.ball (0 : ℂ) 1`, `hardyTaylorBasis n` evaluates to `z ^ n`. -/
@[simp, grind =]
theorem hardyTaylorBasis_apply_of_mem (n : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardyTaylorBasis n z = z ^ n := by
  rw [hardyTaylorBasis_eq_monomial, monomial_apply_of_mem n hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `hardyTaylorBasis n` vanishes. -/
@[simp, grind =]
theorem hardyTaylorBasis_apply_of_notMem (n : ℕ) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    hardyTaylorBasis n z = 0 :=
  (hardyTaylorBasis n).eq_zero_of_notMem hz

/-- Coordinates in `hardyTaylorBasis` are the Taylor coefficients at `0`. -/
@[simp, grind =]
theorem repr_hardyTaylorBasis (f : DiskHardySpace 2) (n : ℕ) :
    hardyTaylorBasis.repr f n = taylorCoeffCLM 2 n f := by
  rw [hardyTaylorBasis_def, HilbertBasis.repr_mapₗᵢ, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_apply, repr_equivTauCetiHardy]

/-- Pairing `hardyTaylorBasis n` against `f : DiskHardySpace 2` extracts the `n`-th Taylor
coefficient `taylorCoeffCLM 2 n f`. -/
@[simp, grind =]
theorem inner_hardyTaylorBasis (n : ℕ) (f : DiskHardySpace 2) :
    ⟪hardyTaylorBasis n, f⟫_ℂ = taylorCoeffCLM 2 n f := by
  rw [← hardyTaylorBasis.repr_apply_apply, repr_hardyTaylorBasis]

/-- Evaluation at the origin equals the inner product against `hardyTaylorBasis 0`. -/
theorem apply_zero_eq_inner_hardyTaylorBasis_zero (f : DiskHardySpace 2) :
    f 0 = ⟪hardyTaylorBasis 0, f⟫_ℂ := by
  rw [inner_hardyTaylorBasis, taylorCoeffCLM_eq_iteratedDeriv, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]

/-- Interior Taylor expansion of `f : DiskHardySpace 2` on `Metric.ball (0 : ℂ) 1` in terms of
its `hardyTaylorBasis` coefficients. -/
theorem hasSum_inner_hardyTaylorBasis_mul_pow (f : DiskHardySpace 2) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ⟪hardyTaylorBasis n, f⟫_ℂ * z ^ n) (f z) := by
  simpa only [inner_hardyTaylorBasis] using hasSum_taylorCoeffCLM_mul_pow f hz

/-- Term-by-term Euler-derivative expansion on `Metric.ball (0 : ℂ) 1`: for every
`f : DiskHardySpace 2` and `z ∈ Metric.ball (0 : ℂ) 1`, the series
`∑ n, n * ⟪hardyTaylorBasis n, f⟫_ℂ * z ^ n` converges to `z * deriv f z`. -/
theorem hasSum_nat_mul_inner_hardyTaylorBasis_mul_pow (f : DiskHardySpace 2) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (n : ℂ) * ⟪hardyTaylorBasis n, f⟫_ℂ * z ^ n) (z * deriv f z) := by
  have hderiv : HasSum
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * taylorCoeffCLM 2 (k + 1) f * z ^ k)
      (deriv f z) := by
    refine (Complex.hasSum_taylorSeries_on_ball
      (f.differentiableOn.deriv Metric.isOpen_ball) hz).congr_fun fun k ↦ ?_
    rw [taylorCoeffCLM_eq_iteratedDeriv, iteratedDeriv_succ', Nat.factorial_succ,
      Nat.cast_mul, sub_zero, smul_eq_mul, smul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]
  simp_rw [inner_hardyTaylorBasis]
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  exact (hderiv.mul_left z).congr_fun fun k ↦ by rw [pow_succ]; ring

end DiskHardySpace

end Papers.arxiv_2307_07152
