module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13693.Convergence
public import Papers.arxiv_2303_13693.FiniteHilbertBridge
public import Papers.arxiv_2303_13693.KoppelmanPincusEquiv

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Koppelman–Pincus Spectral Equivalence and $L^2$ Stability (Section 2.1)

This module completes the Koppelman–Pincus unitary diagonalization and $L^2$ spectral analysis
from Section 2.1 and Section 2.2 of
Martin Costabel's *Convergence of a simple discretization of the finite Hilbert transformation*
(`arXiv:2303.13693v2`):

1. **Multiplication operator `multXiOp` on $L^2(-1, 1)$**:
   `(multXiOp f)(ξ) = ξ f(ξ)`, self-adjointness (`isSelfAdjoint_multXiOp`), spectrum and closure of
   numerical range equal to $[-1, 1]$ (`spectrum_multXiOp`, `closure_numericalRange_multXiOp`),
   injectivity (`injective_sub_multXiOp`), and dense range (`denseRange_sub_multXiOp`) of
   $\lambda\,\mathrm{Id} - \mathrm{multXiOp}$ for all $\lambda \in \mathbb{C}$.
2. **Koppelman–Pincus unitary conjugation**:
   `koppelmanPincusEquiv_finiteHilbertOp`:
   $U_{\mathrm{KP}} A_\Omega U_{\mathrm{KP}}^{-1} = \mathrm{multXiOp}$, proved via cutoff Lipschitz
   approximations to the generalized eigenfunctions `genEigenfun` and extended by $L^2$-density of
   subinterval indicator functions.
3. **$L^2$ spectral consequences and unified Proposition 2.1**:
   - `injective_and_denseRange_sub_finiteHilbertOp_of_mem_unitRealInterval`: for $\lambda \in
     [-1, 1]$, $\lambda\,\mathrm{Id} - A_\Omega$ on $L^2(a, b)$ is injective and has dense range,
     yet is not surjective (Section 2.2, line 233).
   - `proposition_2_1_tfae`: `List.TFAE` between uniform $\ell^2(\omega^N)$ stability of the
     discrete system, invertibility of $\lambda\,\mathrm{Id} - A_\Omega$ in $L^2(a, b)$, and
     $\lambda \notin [-1, 1]$.

## Main declarations

- `Papers.arxiv_2303_13693.multXiOp`,
  `Papers.arxiv_2303_13693.ae_multXiOp`,
  `Papers.arxiv_2303_13693.norm_multXiOp_le`,
  `Papers.arxiv_2303_13693.isSelfAdjoint_multXiOp`,
  `Papers.arxiv_2303_13693.numericalRange_multXiOp_subset`,
  `Papers.arxiv_2303_13693.spectrum_multXiOp`,
  `Papers.arxiv_2303_13693.closure_numericalRange_multXiOp`,
  `Papers.arxiv_2303_13693.injective_sub_multXiOp`,
  `Papers.arxiv_2303_13693.denseRange_sub_multXiOp`.
- `Papers.arxiv_2303_13693.koppelmanPincusEquiv_comp_finiteHilbertOp`,
  `Papers.arxiv_2303_13693.koppelmanPincusEquiv_finiteHilbertOp_apply`,
  `Papers.arxiv_2303_13693.koppelmanPincusEquiv_finiteHilbertOp`,
  `Papers.arxiv_2303_13693.finiteHilbertOp_eq_conj_multXiOp`.
- `Papers.arxiv_2303_13693.injective_sub_finiteHilbertOp`,
  `Papers.arxiv_2303_13693.denseRange_sub_finiteHilbertOp`,
  `Papers.arxiv_2303_13693.not_surjective_sub_finiteHilbertOp_of_mem_unitRealInterval`,
  `Papers.arxiv_2303_13693.injective_and_denseRange_sub_finiteHilbertOp_of_mem_unitRealInterval`,
  `Papers.arxiv_2303_13693.proposition_2_1_tfae`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.1
  (, , lines 92–103 and 194–197) and Section 2.2
  (, line 233): all declarations above.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Interval Real
open MeasureTheory Set Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2303_13693

/-! ### 1. Multiplication Operator `multXiOp` on $L^2(-1, 1)$ -/

private lemma memLp_multXi (f : L2Interval (-1) 1) :
    MemLp (fun ξ : ℝ ↦ (ξ : ℂ) * (f : ℝ → ℂ) ξ) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ (ξ : ℂ) * (f : ℝ → ℂ) ξ)
      (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    Complex.continuous_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  refine (Lp.memLp f).mono hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
  have habs : |ξ| ≤ 1 := abs_le.mpr ⟨hξ.1.le, hξ.2.le⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) habs

/-- Multiplication operator `(multXiOp f)(ξ) = ξ f(ξ)` on $L^2((-1, 1); \mathbb{C})$. -/
def multXiOp : L2Interval (-1) 1 →L[ℂ] L2Interval (-1) 1 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_multXi f).toLp _
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(memLp_multXi (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_multXi f).toLp _) ((memLp_multXi g).toLp _),
          (memLp_multXi f).coeFn_toLp, (memLp_multXi g).coeFn_toLp, Lp.coeFn_add f g]
          with ξ h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(memLp_multXi (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_multXi f).toLp _),
          (memLp_multXi f).coeFn_toLp, Lp.coeFn_smul c f] with ξ h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply,
          smul_eq_mul]
        ring }
    1
    fun f ↦ by
      rw [one_mul]
      change ‖(memLp_multXi f).toLp _‖ ≤ ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_mono_ae (memLp_multXi f).aestronglyMeasurable ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
      have habs : |ξ| ≤ 1 := abs_le.mpr ⟨hξ.1.le, hξ.2.le⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) habs

/-- Almost-everywhere pointwise action of `multXiOp` on `(-1, 1)`. -/
theorem ae_multXiOp (f : L2Interval (-1) 1) :
    (multXiOp f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun ξ : ℝ ↦ (ξ : ℂ) * (f : ℝ → ℂ) ξ :=
  (memLp_multXi f).coeFn_toLp

/-- Operator norm bound `‖multXiOp‖ ≤ 1`. -/
theorem norm_multXiOp_le : ‖multXiOp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Self-adjointness of `multXiOp` on $L^2((-1, 1); \mathbb{C})$. -/
theorem isSelfAdjoint_multXiOp : IsSelfAdjoint multXiOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  change ∀ f g : L2Interval (-1) 1, ⟪multXiOp f, g⟫_ℂ = ⟪f, multXiOp g⟫_ℂ
  intro f g
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_multXiOp f, ae_multXiOp g] with ξ hf hg
  rw [hf, hg, RCLike.inner_apply', RCLike.inner_apply', starRingEnd_apply, starRingEnd_apply,
    star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

/-- The numerical range of `multXiOp` lies inside `[-1, 1]`. -/
theorem numericalRange_multXiOp_subset :
    multXiOp.numericalRange ⊆ unitRealIntervalℂ := by
  intro z hz
  have him : z.im = 0 :=
    (multXiOp.isSelfAdjoint_iff_im_eq_zero_on_numericalRange.mp isSelfAdjoint_multXiOp) z hz
  have hnorm : ‖z‖ ≤ 1 :=
    (norm_le_opNorm_of_mem_numericalRange hz).trans norm_multXiOp_le
  have habs : |z.re| ≤ 1 := by
    have hzq : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [him])
    rw [← hzq, Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm
  exact ⟨z.re, abs_le.mp habs, Complex.ext rfl (by simp [him])⟩

/-- The spectrum of `multXiOp` on $L^2((-1, 1); \mathbb{C})$ equals `[-1, 1]`. -/
theorem spectrum_multXiOp : spectrum ℂ multXiOp = unitRealIntervalℂ := by
  refine Subset.antisymm ?_ ?_
  · exact multXiOp.spectrum_subset_closure_numericalRange.trans
      ((closure_mono numericalRange_multXiOp_subset).trans
        isClosed_unitRealIntervalℂ.closure_eq.subset)
  · have hioo : Complex.ofReal '' Ioo (-1 : ℝ) 1 ⊆ spectrum ℂ multXiOp := by
      rintro z ⟨μ, hμ, rfl⟩
      set δ₀ : ℝ := min (μ + 1) (1 - μ) / 2
      have hδ₀ : 0 < δ₀ := half_pos (lt_min (by linarith [hμ.1]) (by linarith [hμ.2]))
      let δ : ℕ → ℝ := fun n ↦ δ₀ / ((n : ℝ) + 1)
      have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by dsimp [δ]; positivity
      have hδ_le : ∀ n : ℕ, δ n ≤ δ₀ := fun n ↦
        div_le_self hδ₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hsub : ∀ n : ℕ, Ioo (μ - δ n) (μ + δ n) ⊆ Ioo (-1 : ℝ) 1 := fun n x hx ↦ by
        have h1 : δ n ≤ (μ + 1) / 2 :=
          (hδ_le n).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
        have h2 : δ n ≤ (1 - μ) / 2 :=
          (hδ_le n).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
        exact ⟨by linarith [hx.1, hμ.1], by linarith [hx.2, hμ.2]⟩
      let χ : ℕ → L2Interval (-1) 1 := fun n ↦
        indicatorConstLp 2 (s := Ioo (μ - δ n) (μ + δ n)) measurableSet_Ioo
          ((Measure.restrict_apply_le _ _).trans_lt measure_Ioo_lt_top).ne
          (1 : ℂ)
      let u : ℕ → L2Interval (-1) 1 := fun n ↦ ((Real.sqrt (2 * δ n))⁻¹ : ℂ) • χ n
      have hvol : ∀ n : ℕ, (volume.restrict (Ioo (-1 : ℝ) 1)) (Ioo (μ - δ n) (μ + δ n)) =
          ENNReal.ofReal (2 * δ n) := fun n ↦ by
        rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr (hsub n), Real.volume_Ioo]
        congr 1; ring
      have hnorm_χ : ∀ n : ℕ, ‖χ n‖ = Real.sqrt (2 * δ n) := fun n ↦ by
        change ‖indicatorConstLp 2 (s := Ioo (μ - δ n) (μ + δ n)) measurableSet_Ioo _ (1 : ℂ)‖ =
          _
        rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul, Measure.real_def,
          hvol n, ENNReal.toReal_ofReal (by linarith [hδ_pos n]),
          show (1 : ℝ) / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      have hu_norm : ∀ n : ℕ, ‖u n‖ = 1 := fun n ↦ by
        have hsq : 0 < Real.sqrt (2 * δ n) := Real.sqrt_pos.mpr (by linarith [hδ_pos n])
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          hnorm_χ n, inv_mul_cancel₀ hsq.ne']
      have hu_tend : Tendsto (fun n : ℕ ↦
          ‖((μ : ℂ) • (1 : L2Interval (-1) 1 →L[ℂ] L2Interval (-1) 1) - multXiOp) (u n)‖)
          atTop (𝓝 0) := by
        have hle : ∀ n : ℕ,
            ‖((μ : ℂ) • (1 : L2Interval (-1) 1 →L[ℂ] L2Interval (-1) 1) - multXiOp) (u n)‖ ≤
              δ n := fun n ↦ by
          have hnorm_res : ‖((μ : ℂ) • (1 : L2Interval (-1) 1 →L[ℂ] L2Interval (-1) 1) -
              multXiOp) (u n)‖ ≤ ‖(δ n : ℝ) • u n‖ := by
            rw [Lp.norm_def, Lp.norm_def]
            refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
              (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
            have hχ_coe : (χ n : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
                (Ioo (μ - δ n) (μ + δ n)).indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
            filter_upwards [Lp.coeFn_sub ((μ : ℂ) • u n) (multXiOp (u n)),
              Lp.coeFn_smul (μ : ℂ) (u n), ae_multXiOp (u n), Lp.coeFn_smul (δ n : ℝ) (u n),
              Lp.coeFn_smul ((Real.sqrt (2 * δ n))⁻¹ : ℂ) (χ n), hχ_coe]
              with ξ h1 h2 h3 h4 h5 hχ
            change ‖(((μ : ℂ) • u n - multXiOp (u n) : L2Interval (-1) 1) : ℝ → ℂ) ξ‖ ≤ _
            rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply,
              norm_smul, Real.norm_of_nonneg (hδ_pos n).le, ← sub_mul, norm_mul]
            by_cases hmem : ξ ∈ Ioo (μ - δ n) (μ + δ n)
            · have hdiff : ‖(μ : ℂ) - ξ‖ ≤ δ n := by
                rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
                exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
              exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
            · have hu0 : (u n : ℝ → ℂ) ξ = 0 := by
                rw [h5, Pi.smul_apply, hχ, indicator_of_notMem hmem, smul_zero]
              simp [hu0]
          calc ‖((μ : ℂ) • (1 : L2Interval (-1) 1 →L[ℂ] L2Interval (-1) 1) - multXiOp) (u n)‖
              ≤ ‖(δ n : ℝ) • u n‖ := hnorm_res
            _ = δ n := by
                rw [norm_smul, Real.norm_of_nonneg (hδ_pos n).le, hu_norm n, mul_one]
        have hδ_tend : Tendsto δ atTop (𝓝 0) := by
          have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
            Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
          simpa [δ, div_eq_mul_inv] using
            (tendsto_const_nhds (x := δ₀)).mul (tendsto_inv_atTop_zero.comp hlim)
        exact squeeze_zero (fun n ↦ norm_nonneg _) hle hδ_tend
      exact mem_spectrum_of_approx_eigen multXiOp (μ : ℂ) u hu_norm hu_tend
    have hcl : unitRealIntervalℂ ⊆ closure (Complex.ofReal '' Ioo (-1 : ℝ) 1) := by
      change Complex.ofReal '' Icc (-1 : ℝ) 1 ⊆ closure (Complex.ofReal '' Ioo (-1 : ℝ) 1)
      rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
      exact image_closure_subset_closure_image Complex.continuous_ofReal
    exact hcl.trans ((closure_mono hioo).trans (spectrum.isClosed multXiOp).closure_eq.subset)

/-- The closure of the numerical range of `multXiOp` equals `[-1, 1]`. -/
theorem closure_numericalRange_multXiOp :
    closure multXiOp.numericalRange = unitRealIntervalℂ :=
  Subset.antisymm
    ((closure_mono numericalRange_multXiOp_subset).trans
      isClosed_unitRealIntervalℂ.closure_eq.subset)
    (spectrum_multXiOp ▸ multXiOp.spectrum_subset_closure_numericalRange)

/-- For every `lam : ℂ`, `lam • 1 - multXiOp` is injective on $L^2((-1, 1); \mathbb{C})$. -/
theorem injective_sub_multXiOp (lam : ℂ) :
    Function.Injective (lam • (1 : L2Interval (-1) 1 →L[ℂ] L2Interval (-1) 1) - multXiOp) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply Lp.ext
  have h0 : ((lam • (1 : L2Interval (-1) 1 →L[ℂ] L2Interval (-1) 1) - multXiOp) f : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] 0 := by
    rw [show ((lam • (1 : L2Interval (-1) 1 →L[ℂ] L2Interval (-1) 1) - multXiOp) f) = 0 from hf]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [h0, Lp.coeFn_sub (lam • f) (multXiOp f), Lp.coeFn_smul lam f, ae_multXiOp f,
    Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo (-1 : ℝ) 1)),
    ae_restrict_of_ae (Measure.ae_ne volume lam.re)] with ξ hzero hsub hsmul hmult h0_zero hne
  change (((lam • (1 : L2Interval (-1) 1 →L[ℂ] L2Interval (-1) 1) - multXiOp) f :
    L2Interval (-1) 1) : ℝ → ℂ) ξ = 0 at hzero
  have hsub' : ((lam • (1 : L2Interval (-1) 1 →L[ℂ] L2Interval (-1) 1) - multXiOp) f : ℝ → ℂ) ξ =
      (lam - ξ) * (f : ℝ → ℂ) ξ := by
    change ((((lam • f - multXiOp f : L2Interval (-1) 1)) : ℝ → ℂ) ξ) = _
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hmult]
    ring
  rw [hsub'] at hzero
  have hfac : lam - (ξ : ℂ) ≠ 0 := fun heq ↦ hne <| by
    have hre := congrArg Complex.re heq
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  rw [h0_zero, Pi.zero_apply]
  exact (mul_eq_zero.mp hzero).resolve_left hfac

/-- For every `lam : ℂ`, `lam • 1 - multXiOp` has dense range in $L^2((-1, 1); \mathbb{C})$. -/
theorem denseRange_sub_multXiOp (lam : ℂ) :
    DenseRange (lam • (1 : L2Interval (-1) 1 →L[ℂ] L2Interval (-1) 1) - multXiOp) := by
  set T : L2Interval (-1) 1 →L[ℂ] L2Interval (-1) 1 :=
    lam • (1 : L2Interval (-1) 1 →L[ℂ] L2Interval (-1) 1) - multXiOp
  have horth : T.toLinearMap.rangeᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rw [Submodule.mem_orthogonal] at hw
    have hadj : T.adjoint w = 0 := by
      refine ext_inner_left ℂ fun u ↦ ?_
      rw [adjoint_inner_right, inner_zero_right]
      exact hw (T u) (LinearMap.mem_range_self _ u)
    have hadj_eq : T.adjoint =
        star lam • (1 : L2Interval (-1) 1 →L[ℂ] L2Interval (-1) 1) - multXiOp := by
      rw [← star_eq_adjoint]
      simp only [T, star_sub, star_smul, star_one, isSelfAdjoint_multXiOp.star_eq]
    rw [hadj_eq] at hadj
    exact injective_sub_multXiOp (star lam) (hadj.trans (map_zero _).symm)
  have hcl : T.toLinearMap.range.topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr horth
  rw [DenseRange, dense_iff_closure_eq,
    show range T = (T.toLinearMap.range : Set (L2Interval (-1) 1)) from rfl,
    ← Submodule.topologicalClosure_coe, hcl]
  simp

/-! ### 2. Koppelman–Pincus Unitary Conjugation of `finiteHilbertOp` -/

private lemma abs_max_sub_max_le (c u v : ℝ) : |max c u - max c v| ≤ |u - v| := by
  rw [abs_le]
  simp only [max_def]
  constructor <;> split_ifs <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]

private lemma abs_min_sub_min_le (d u v : ℝ) : |min d u - min d v| ≤ |u - v| := by
  rw [abs_le]
  simp only [min_def]
  constructor <;> split_ifs <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]

private lemma abs_min_sub_min_le_of_le {a1 a2 b1 b2 d : ℝ}
    (h1 : |a1 - b1| ≤ d) (h2 : |a2 - b2| ≤ d) : |min a1 a2 - min b1 b2| ≤ d := by
  rw [abs_le] at h1 h2 ⊢
  simp only [min_def]
  constructor <;> split_ifs <;> linarith

private lemma genEigenfun_deriv_bound {a b ξ u₀ v₀ : ℝ} (hau : a < u₀) (huv : u₀ ≤ v₀)
    (hvb : v₀ < b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc u₀ v₀,
      DifferentiableAt ℝ (genEigenfun a b ξ) t ∧ ‖deriv (genEigenfun a b ξ) t‖ ≤ D := by
  have hab : a < b := hau.trans (huv.trans_lt hvb)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hua : 0 < u₀ - a := sub_pos.mpr hau
  have hbv : 0 < b - v₀ := sub_pos.mpr hvb
  set m_prod : ℝ := (u₀ - a) * (b - v₀)
  have hm_prod : 0 < m_prod := mul_pos hua hbv
  set A_min : ℝ := (b - a) / (2 * (b - a) ^ 2)
  have hA_min : 0 < A_min := by positivity
  set A_max : ℝ := (b - a) / (2 * m_prod)
  have hA_max : 0 < A_max := by positivity
  set k_ξ : ℝ := Real.log ((ξ + 1) / (1 - ξ)) / (2 * Real.pi)
  set D_pref : ℝ :=
    (1 / Real.pi) * (((b - a) * (2 * (b - a)) / (2 * m_prod) ^ 2) / (2 * Real.sqrt A_min))
  set M_pref : ℝ := (1 / Real.pi) * Real.sqrt A_max
  set D_exp : ℝ := |k_ξ| * ((b - a) / m_prod)
  refine ⟨D_pref + M_pref * D_exp, by positivity, fun t ht ↦ ?_⟩
  have hta : u₀ - a ≤ t - a := sub_le_sub_right ht.1 a
  have hbt : b - v₀ ≤ b - t := sub_le_sub_left ht.2 b
  have ht_oo : t ∈ Ioo a b := ⟨hau.trans_le ht.1, ht.2.trans_lt hvb⟩
  have hta_pos : 0 < t - a := sub_pos.mpr ht_oo.1
  have hbt_pos : 0 < b - t := sub_pos.mpr ht_oo.2
  have hta_le : t - a ≤ b - a := sub_le_sub_right (ht.2.trans hvb.le) a
  have hbt_le : b - t ≤ b - a := sub_le_sub_left (hau.le.trans ht.1) b
  have hprod_lo : m_prod ≤ (t - a) * (b - t) := mul_le_mul hta hbt hbv.le hta_pos.le
  have hprod_hi : (t - a) * (b - t) ≤ (b - a) ^ 2 := by
    rw [sq]; exact mul_le_mul hta_le hbt_le hbt_pos.le hba.le
  have hq_pos : 0 < 2 * (t - a) * (b - t) := mul_pos (mul_pos two_pos hta_pos) hbt_pos
  have hA_pos : 0 < (b - a) / (2 * (t - a) * (b - t)) := div_pos hba hq_pos
  have hA_lo : A_min ≤ (b - a) / (2 * (t - a) * (b - t)) :=
    div_le_div_of_nonneg_left hba.le hq_pos (by nlinarith)
  have hA_hi : (b - a) / (2 * (t - a) * (b - t)) ≤ A_max :=
    div_le_div_of_nonneg_left hba.le (by positivity) (by nlinarith)
  have hq_deriv : HasDerivAt (fun s : ℝ ↦ 2 * (s - a) * (b - s))
      (2 * ((b - t) - (t - a))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (s - a)) 2 t := by
      simpa using ((hasDerivAt_id' t).sub_const a).const_mul 2
    have h2 : HasDerivAt (fun s : ℝ ↦ b - s) (-1) t := (hasDerivAt_id' t).const_sub b
    convert h1.mul h2 using 1; ring
  have hA_deriv : HasDerivAt (fun s : ℝ ↦ (b - a) / (2 * (s - a) * (b - s)))
      (-(b - a) * (2 * ((b - t) - (t - a))) / (2 * (t - a) * (b - t)) ^ 2) t := by
    convert (hasDerivAt_const t (b - a)).div hq_deriv hq_pos.ne' using 1; ring
  have hsqrt_deriv : HasDerivAt (fun s : ℝ ↦ (1 / Real.pi) *
      Real.sqrt ((b - a) / (2 * (s - a) * (b - s))))
      ((1 / Real.pi) * ((-(b - a) * (2 * ((b - t) - (t - a))) / (2 * (t - a) * (b - t)) ^ 2) /
        (2 * Real.sqrt ((b - a) / (2 * (t - a) * (b - t)))))) t :=
    (hA_deriv.sqrt hA_pos.ne').const_mul (1 / Real.pi)
  have hpref_deriv : HasDerivAt (fun s : ℝ ↦
      ((1 / Real.pi * Real.sqrt ((b - a) / (2 * (s - a) * (b - s))) : ℝ) : ℂ)) _ t :=
    hsqrt_deriv.ofReal_comp
  have hlog_deriv : HasDerivAt (fun s : ℝ ↦ Real.log ((s - a) / (b - s)))
      ((b - a) / ((t - a) * (b - t))) t := by
    have hq' : HasDerivAt (fun s : ℝ ↦ (s - a) / (b - s))
        ((1 * (b - t) - (t - a) * (-1)) / (b - t) ^ 2) t :=
      ((hasDerivAt_id' t).sub_const a).div ((hasDerivAt_id' t).const_sub b) hbt_pos.ne'
    refine (hq'.log (div_pos hta_pos hbt_pos).ne').congr_deriv ?_
    field_simp [hta_pos.ne', hbt_pos.ne']; ring
  have hexp_deriv : HasDerivAt (fun s : ℝ ↦ Complex.exp ((Complex.I / (2 * Real.pi)) *
      (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) * (Real.log ((s - a) / (b - s)) : ℂ)))
      (((Complex.I * (k_ξ : ℂ)) * (((b - a) / ((t - a) * (b - t)) : ℝ) : ℂ)) *
        Complex.exp ((Complex.I / (2 * Real.pi)) *
          (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) * (Real.log ((t - a) / (b - t)) : ℂ))) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ (Complex.I / (2 * Real.pi)) *
        (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) * (Real.log ((s - a) / (b - s)) : ℂ))
        ((Complex.I * (k_ξ : ℂ)) * (((b - a) / ((t - a) * (b - t)) : ℝ) : ℂ)) t := by
      have h1 := hlog_deriv.ofReal_comp.const_mul
        ((Complex.I / (2 * Real.pi)) * (Real.log ((ξ + 1) / (1 - ξ)) : ℂ))
      convert h1 using 1
      dsimp [k_ξ]; push_cast; ring
    simpa [mul_comm] using hmul.cexp
  have htot := (hpref_deriv.mul hexp_deriv).congr_of_eventuallyEq
    (.of_forall fun s ↦ genEigenfun_def a b ξ s)
  refine ⟨htot.differentiableAt, ?_⟩
  rw [htot.deriv]
  have hnorm_pref : ‖((1 / Real.pi * Real.sqrt ((b - a) / (2 * (t - a) * (b - t))) : ℝ) : ℂ)‖ ≤
      M_pref := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA_hi) (by positivity)
  have hnorm_exp : ‖Complex.exp ((Complex.I / (2 * Real.pi)) *
      (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) * (Real.log ((t - a) / (b - t)) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : ((Complex.I / (2 * Real.pi)) * (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) *
        (Real.log ((t - a) / (b - t)) : ℂ)).re = 0 := by
      simp [Complex.div_re, Complex.mul_re]
    rw [hre, Real.exp_zero]
  have hnorm_dpref : ‖(((1 / Real.pi) * ((-(b - a) * (2 * ((b - t) - (t - a))) /
      (2 * (t - a) * (b - t)) ^ 2) /
      (2 * Real.sqrt ((b - a) / (2 * (t - a) * (b - t))))) : ℝ) : ℂ)‖ ≤ D_pref := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.pi)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_div, abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr hA_pos)),
      abs_div, abs_of_pos (sq_pos_of_pos hq_pos), abs_mul, abs_neg,
      abs_of_pos hba, abs_mul, abs_of_pos two_pos]
    have hdiff : |(b - t) - (t - a)| ≤ b - a := by
      rw [abs_le]; constructor <;> linarith [hta_pos, hbt_pos]
    have hden1 : (2 * m_prod) ^ 2 ≤ (2 * (t - a) * (b - t)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have hden2 : 2 * Real.sqrt A_min ≤ 2 * Real.sqrt ((b - a) / (2 * (t - a) * (b - t))) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA_lo) (by norm_num)
    have hnum_le : (b - a) * (2 * |(b - t) - (t - a)|) / (2 * (t - a) * (b - t)) ^ 2 ≤
        (b - a) * (2 * (b - a)) / (2 * m_prod) ^ 2 :=
      div_le_div₀ (by positivity) (by gcongr) (by positivity) hden1
    exact div_le_div₀ (by positivity) hnum_le (by positivity) hden2
  have hnorm_dexp : ‖((Complex.I * (k_ξ : ℂ)) * (((b - a) / ((t - a) * (b - t)) : ℝ) : ℂ)) *
      Complex.exp ((Complex.I / (2 * Real.pi)) * (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) *
        (Real.log ((t - a) / (b - t)) : ℂ))‖ ≤ D_exp := by
    rw [norm_mul, hnorm_exp, mul_one, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_of_nonneg (div_pos hba (mul_pos hta_pos hbt_pos)).le]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hba.le hm_prod hprod_lo)
      (abs_nonneg _)
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ D_pref * 1 + M_pref * D_exp := by
        rw [norm_mul, norm_mul, hnorm_exp]
        exact add_le_add (mul_le_mul_of_nonneg_right hnorm_dpref zero_le_one)
          (mul_le_mul hnorm_pref hnorm_dexp (norm_nonneg _) (by positivity))
    _ = D_pref + M_pref * D_exp := by ring

private lemma integrableOn_log_ratio_weight {a b c d : ℝ} (hac : a < c) (hcd : c < d)
    (hdb : d < b) :
    let u : L2Interval a b := indicatorConstLp 2 (s := Ioo c d) measurableSet_Ioo
      ((Measure.restrict_apply_le _ _).trans_lt measure_Ioo_lt_top).ne (1 : ℂ)
    IntegrableOn (fun x : ℝ ↦ ((x - a) * (b - x)) ^ (-1 / 2 : ℝ) *
        ‖(finiteHilbertOp a b u : ℝ → ℂ) x‖) (Ioo a b) volume := by
  intro u
  have hsub : Ioo c d ⊆ Ioo a b := Ioo_subset_Ioo hac.le hdb.le
  set Au : L2Interval a b := finiteHilbertOp a b u
  set χ : L2Real :=
    indicatorConstLp 2 (s := Ioo c d) measurableSet_Ioo measure_Ioo_lt_top.ne (1 : ℂ)
  have hext_eq : extendIntervalToL2 a b u = χ := by
    apply Lp.ext
    have hu_coe : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)]
        (Ioo c d).indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
    have hχ_coe : (χ : ℝ → ℂ) =ᵐ[volume]
        (Ioo c d).indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
    filter_upwards [ae_extendIntervalToL2 a b u,
      (ae_restrict_iff' measurableSet_Ioo).mp hu_coe, hχ_coe]
      with x h1 h2 h3
    rw [h1, h3]
    by_cases hxab : x ∈ Ioo a b
    · rw [indicator_of_mem hxab, h2 hxab]
    · rw [indicator_of_notMem hxab, indicator_of_notMem fun h ↦ hxab (hsub h)]
  have hAu_ae : (Au : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)]
      fun x : ℝ ↦ (1 / (Complex.I * Real.pi)) * (Real.log (|d - x| / |c - x|) : ℂ) := by
    have h1 : Au = restrictL2ToInterval a b (wholeLineHilbertOp χ) := by
      simp only [Au, finiteHilbertOp_def, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        hext_eq]
    rw [h1]
    exact (ae_restrictL2ToInterval a b (wholeLineHilbertOp χ)).trans
      (ae_restrict_of_ae (wholeLineHilbertOp_indicatorIoo_ae_eq hcd))
  set m₁ : ℝ := (a + c) / 2
  set m₂ : ℝ := (d + b) / 2
  have ham₁ : a < m₁ := by dsimp [m₁]; linarith
  have hm₁c : m₁ < c := by dsimp [m₁]; linarith
  have hdm₂ : d < m₂ := by dsimp [m₂]; linarith
  have hm₂b : m₂ < b := by dsimp [m₂]; linarith
  have hm₁₂ : m₁ < m₂ := hm₁c.trans (hcd.trans hdm₂)
  have hmeas_w : AEStronglyMeasurable (fun x : ℝ ↦ ((x - a) * (b - x)) ^ (-1 / 2 : ℝ))
      (volume.restrict (Ioo a b)) :=
    (((measurable_id.sub_const a).mul (measurable_const.sub measurable_id)).pow_const
      (-1 / 2 : ℝ)).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ ((x - a) * (b - x)) ^ (-1 / 2 : ℝ) * ‖(Au : ℝ → ℂ) x‖)
      (volume.restrict (Ioo a b)) :=
    hmeas_w.mul (Lp.aestronglyMeasurable Au).norm
  have hsplit : Ioo a b = Ioo a m₁ ∪ (Icc m₁ m₂ ∪ Ioo m₂ b) := by
    ext x; simp only [mem_union, mem_Ioo, mem_Icc]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hx1 : x < m₁
      · exact Or.inl ⟨h1, hx1⟩
      · by_cases hx2 : x ≤ m₂
        · exact Or.inr (Or.inl ⟨not_lt.mp hx1, hx2⟩)
        · exact Or.inr (Or.inr ⟨not_le.mp hx2, h2⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans (hm₁₂.trans hm₂b)⟩
      · exact ⟨ham₁.trans_le h1, h2.trans_lt hm₂b⟩
      · exact ⟨ham₁.trans (hm₁₂.trans h1), h2⟩
  have hL : IntegrableOn
      (fun x : ℝ ↦ ((x - a) * (b - x)) ^ (-1 / 2 : ℝ) * ‖(Au : ℝ → ℂ) x‖)
      (Ioo a m₁) volume := by
    set K₁ : ℝ := (b - m₁) ^ (-1 / 2 : ℝ) * ((1 / Real.pi) * Real.log (2 * (d - a) / (c - a)))
    have hintL : IntegrableOn (fun x : ℝ ↦ K₁ * (x - a) ^ (-1 / 2 : ℝ)) (Ioo a m₁) volume := by
      have hmp := measurePreserving_add_right volume a
      have hpre : (fun u : ℝ ↦ u + a) ⁻¹' Ioo a m₁ = Ioo (0 : ℝ) (m₁ - a) := by
        ext u; simp only [mem_preimage, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have hr : IntegrableOn (fun x : ℝ ↦ (x - a) ^ (-1 / 2 : ℝ)) (Ioo a m₁) volume := by
        rw [← hmp.integrableOn_comp_preimage (Homeomorph.addRight a).measurableEmbedding, hpre]
        have hcomp : IntegrableOn (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) (Ioo (0 : ℝ) (m₁ - a)) ↔
            IntegrableOn (fun x : ℝ ↦ ((fun y : ℝ ↦ (y - a) ^ (-1 / 2 : ℝ)) ∘ fun u ↦ u + a) x)
              (Ioo (0 : ℝ) (m₁ - a)) :=
          integrableOn_congr_fun (fun u _ ↦ by simp) measurableSet_Ioo
        rw [← hcomp, intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr ham₁)]
        norm_num
      exact hr.const_mul K₁
    refine hintL.mono' (hmeas.mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo le_rfl (hm₁₂.trans hm₂b).le) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (s := Ioo a m₁) ((ae_restrict_iff' measurableSet_Ioo).mp hAu_ae)]
      with x hx hAu
    have hxab : x ∈ Ioo a b := ⟨hx.1, hx.2.trans (hm₁₂.trans hm₂b)⟩
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    have hbx : 0 < b - x := sub_pos.mpr hxab.2
    have hcx : 0 < c - x := by linarith [hx.2]
    have hdx : 0 < d - x := by linarith [hx.2]
    have hq_lo : 1 ≤ (d - x) / (c - x) := (one_le_div hcx).mpr (by linarith)
    have hq_hi : (d - x) / (c - x) ≤ 2 * (d - a) / (c - a) := by
      have h1 : (c - a) / 2 ≤ c - x := by linarith [hx.2, show m₁ = (a + c) / 2 from rfl]
      rw [div_le_div_iff₀ hcx (sub_pos.mpr hac)]
      nlinarith [hx.1]
    have hlog_bd : |Real.log (|d - x| / |c - x|)| ≤ Real.log (2 * (d - a) / (c - a)) := by
      rw [abs_of_pos hdx, abs_of_pos hcx, abs_of_nonneg (Real.log_nonneg hq_lo)]
      exact Real.log_le_log (lt_of_lt_of_le zero_lt_one hq_lo) hq_hi
    have hAu_bd : ‖(Au : ℝ → ℂ) x‖ ≤ (1 / Real.pi) * Real.log (2 * (d - a) / (c - a)) := by
      rw [hAu hxab, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hlog_bd (by positivity)
    have hw_split : ((x - a) * (b - x)) ^ (-1 / 2 : ℝ) =
        (b - x) ^ (-1 / 2 : ℝ) * (x - a) ^ (-1 / 2 : ℝ) := by
      rw [Real.mul_rpow hxa.le hbx.le, mul_comm]
    have hbx_bd : (b - x) ^ (-1 / 2 : ℝ) ≤ (b - m₁) ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (sub_pos.mpr (hm₁₂.trans hm₂b)) (by linarith [hx.2]) (by norm_num)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (mul_pos hxa hbx).le _) (norm_nonneg _)),
      hw_split]
    calc (b - x) ^ (-1 / 2 : ℝ) * (x - a) ^ (-1 / 2 : ℝ) * ‖(Au : ℝ → ℂ) x‖
        = (b - x) ^ (-1 / 2 : ℝ) * ‖(Au : ℝ → ℂ) x‖ * (x - a) ^ (-1 / 2 : ℝ) := by ring
      _ ≤ ((b - m₁) ^ (-1 / 2 : ℝ) * ((1 / Real.pi) * Real.log (2 * (d - a) / (c - a)))) *
            (x - a) ^ (-1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hbx_bd hAu_bd (norm_nonneg _)
              (Real.rpow_nonneg (sub_pos.mpr (hm₁₂.trans hm₂b)).le _))
            (Real.rpow_nonneg hxa.le _)
  have hM : IntegrableOn
      (fun x : ℝ ↦ ((x - a) * (b - x)) ^ (-1 / 2 : ℝ) * ‖(Au : ℝ → ℂ) x‖)
      (Icc m₁ m₂) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hAu_ab : IntegrableOn (fun x : ℝ ↦ ‖(Au : ℝ → ℂ) x‖) (Ioo a b) volume :=
      ((Lp.memLp Au).integrable one_le_two).norm
    have hAu_l1 : IntegrableOn (fun x : ℝ ↦ ‖(Au : ℝ → ℂ) x‖) (Icc m₁ m₂) volume :=
      hAu_ab.mono_set (Icc_subset_Ioo ham₁ hm₂b)
    set K₂ : ℝ := ((m₁ - a) * (b - m₂)) ^ (-1 / 2 : ℝ)
    refine (hAu_l1.const_mul K₂).mono'
      (hmeas.mono_measure (Measure.restrict_mono (Icc_subset_Ioo ham₁ hm₂b) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hprod_ge : (m₁ - a) * (b - m₂) ≤ (x - a) * (b - x) :=
      mul_le_mul (by linarith [hx.1]) (by linarith [hx.2]) (sub_pos.mpr hm₂b).le
        (sub_pos.mpr (ham₁.trans_le hx.1)).le
    have hw_bd : ((x - a) * (b - x)) ^ (-1 / 2 : ℝ) ≤ K₂ :=
      Real.rpow_le_rpow_of_nonpos (mul_pos (sub_pos.mpr ham₁) (sub_pos.mpr hm₂b)) hprod_ge
        (by norm_num)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg
      (mul_pos (sub_pos.mpr (ham₁.trans_le hx.1))
        (sub_pos.mpr (hx.2.trans_lt hm₂b))).le _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right hw_bd (norm_nonneg _)
  have hR : IntegrableOn
      (fun x : ℝ ↦ ((x - a) * (b - x)) ^ (-1 / 2 : ℝ) * ‖(Au : ℝ → ℂ) x‖)
      (Ioo m₂ b) volume := by
    set q₀ : ℝ := (b - d) / (2 * (b - c))
    have hq₀_pos : 0 < q₀ :=
      div_pos (sub_pos.mpr hdb) (mul_pos two_pos (sub_pos.mpr (hcd.trans hdb)))
    set K₃ : ℝ := (m₂ - a) ^ (-1 / 2 : ℝ) * ((1 / Real.pi) * |Real.log q₀|)
    have hintR : IntegrableOn (fun x : ℝ ↦ K₃ * (b - x) ^ (-1 / 2 : ℝ)) (Ioo m₂ b) volume := by
      have hmp := Measure.measurePreserving_sub_left volume b
      have hpre : (fun u : ℝ ↦ b - u) ⁻¹' Ioo m₂ b = Ioo (0 : ℝ) (b - m₂) := by
        ext u; simp only [mem_preimage, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have hr : IntegrableOn (fun x : ℝ ↦ (b - x) ^ (-1 / 2 : ℝ)) (Ioo m₂ b) volume := by
        rw [← hmp.integrableOn_comp_preimage (Homeomorph.subLeft b).measurableEmbedding, hpre]
        have hcomp : IntegrableOn (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) (Ioo (0 : ℝ) (b - m₂)) ↔
            IntegrableOn (fun x : ℝ ↦ ((fun y : ℝ ↦ (b - y) ^ (-1 / 2 : ℝ)) ∘ fun u ↦ b - u) x)
              (Ioo (0 : ℝ) (b - m₂)) :=
          integrableOn_congr_fun (fun u _ ↦ by simp) measurableSet_Ioo
        rw [← hcomp, intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hm₂b)]
        norm_num
      exact hr.const_mul K₃
    refine hintR.mono' (hmeas.mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo (ham₁.trans hm₁₂).le le_rfl) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (s := Ioo m₂ b) ((ae_restrict_iff' measurableSet_Ioo).mp hAu_ae)]
      with x hx hAu
    have hxab : x ∈ Ioo a b := ⟨ham₁.trans (hm₁₂.trans hx.1), hx.2⟩
    have hxa : 0 < x - a := sub_pos.mpr hxab.1
    have hbx : 0 < b - x := sub_pos.mpr hx.2
    have hxc : 0 < x - c := by linarith [hx.1]
    have hxd : 0 < x - d := by linarith [hx.1]
    have hq_hi : (x - d) / (x - c) ≤ 1 := (div_le_one hxc).mpr (by linarith)
    have hq_lo : q₀ ≤ (x - d) / (x - c) := by
      have h1 : (b - d) / 2 ≤ x - d := by linarith [hx.1, show m₂ = (d + b) / 2 from rfl]
      dsimp [q₀]
      rw [div_le_div_iff₀ (by linarith [hcd.trans hdb]) hxc]
      nlinarith [hx.2]
    have hlog_bd : |Real.log (|d - x| / |c - x|)| ≤ |Real.log q₀| := by
      rw [abs_of_neg (sub_neg.mpr (hdm₂.trans hx.1)), neg_sub,
        abs_of_neg (sub_neg.mpr (hcd.trans (hdm₂.trans hx.1))), neg_sub,
        abs_of_nonpos (Real.log_nonpos (div_pos hxd hxc).le hq_hi),
        abs_of_nonpos (Real.log_nonpos hq₀_pos.le (hq_lo.trans hq_hi))]
      linarith [Real.log_le_log hq₀_pos hq_lo]
    have hAu_bd : ‖(Au : ℝ → ℂ) x‖ ≤ (1 / Real.pi) * |Real.log q₀| := by
      rw [hAu hxab, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hlog_bd (by positivity)
    have hw_split : ((x - a) * (b - x)) ^ (-1 / 2 : ℝ) =
        (x - a) ^ (-1 / 2 : ℝ) * (b - x) ^ (-1 / 2 : ℝ) :=
      Real.mul_rpow hxa.le hbx.le
    have hxa_bd : (x - a) ^ (-1 / 2 : ℝ) ≤ (m₂ - a) ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (sub_pos.mpr (ham₁.trans hm₁₂)) (by linarith [hx.1]) (by norm_num)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (mul_pos hxa hbx).le _) (norm_nonneg _)),
      hw_split]
    calc (x - a) ^ (-1 / 2 : ℝ) * (b - x) ^ (-1 / 2 : ℝ) * ‖(Au : ℝ → ℂ) x‖
        = (x - a) ^ (-1 / 2 : ℝ) * ‖(Au : ℝ → ℂ) x‖ * (b - x) ^ (-1 / 2 : ℝ) := by ring
      _ ≤ ((m₂ - a) ^ (-1 / 2 : ℝ) * ((1 / Real.pi) * |Real.log q₀|)) *
            (b - x) ^ (-1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hxa_bd hAu_bd (norm_nonneg _)
              (Real.rpow_nonneg (sub_pos.mpr (ham₁.trans hm₁₂)).le _))
            (Real.rpow_nonneg hbx.le _)
  exact (hL.union (hM.union hR)).mono_set hsplit.le

private lemma koppelmanPincusEquiv_finiteHilbertOp_indicator {a b c d : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b) :
    let u : L2Interval a b := indicatorConstLp 2 (s := Ioo c d) measurableSet_Ioo
      ((Measure.restrict_apply_le _ _).trans_lt measure_Ioo_lt_top).ne (1 : ℂ)
    koppelmanPincusEquiv (hac.trans (hcd.trans hdb)) (finiteHilbertOp a b u) =
      multXiOp (koppelmanPincusEquiv (hac.trans (hcd.trans hdb)) u) := by
  intro u
  have hab : a < b := hac.trans (hcd.trans hdb)
  have hsub_cd : Ioo c d ⊆ Ioo a b := Ioo_subset_Ioo hac.le hdb.le
  have hu_ae : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] (Ioo c d).indicator (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hu_wt : IntegrableOn
      (fun x : ℝ ↦ ((x - a) * (b - x)) ^ (-1 / 2 : ℝ) * ‖(u : ℝ → ℂ) x‖) (Ioo a b) volume := by
    have hdom : IntegrableOn (fun _ : ℝ ↦ ((c - a) * (b - d)) ^ (-1 / 2 : ℝ)) (Ioo a b) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hdom.mono' ((((measurable_id.sub_const a).mul (measurable_const.sub measurable_id)
      ).pow_const (-1 / 2 : ℝ)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u).norm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hu_ae] with x hx hux
    rw [hux, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg
      (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)).le _) (norm_nonneg _))]
    by_cases hmem : x ∈ Ioo c d
    · rw [indicator_of_mem hmem, norm_one, mul_one]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos (sub_pos.mpr hac) (sub_pos.mpr hdb))
        (mul_le_mul (by linarith [hmem.1]) (by linarith [hmem.2]) (sub_pos.mpr hdb).le
          (sub_pos.mpr hx.1).le)
        (by norm_num)
    · rw [indicator_of_notMem hmem, norm_zero, mul_zero]
      exact Real.rpow_nonneg (mul_pos (sub_pos.mpr hac) (sub_pos.mpr hdb)).le _
  have hAu_wt : IntegrableOn (fun x : ℝ ↦ ((x - a) * (b - x)) ^ (-1 / 2 : ℝ) *
      ‖(finiteHilbertOp a b u : ℝ → ℂ) x‖) (Ioo a b) volume :=
    integrableOn_log_ratio_weight hac hcd hdb
  have h_left_ae := koppelmanPincusEquiv_apply_ae hab (finiteHilbertOp a b u) hAu_wt
  have h_right_ae := koppelmanPincusEquiv_apply_ae hab u hu_wt
  have h_mult_ae := ae_multXiOp (koppelmanPincusEquiv hab u)
  apply Lp.ext
  filter_upwards [h_left_ae, h_mult_ae, h_right_ae, ae_restrict_mem measurableSet_Ioo]
    with ξ hL hM hR hξ
  rw [hL, hM, hR, mul_left_comm (ξ : ℂ)]
  congr 1
  set δ₀ : ℝ := min (c - a) (b - d) / 4
  have hδ₀ : 0 < δ₀ := div_pos (lt_min (sub_pos.mpr hac) (sub_pos.mpr hdb)) (by norm_num)
  have hδ₀_ca : 4 * δ₀ ≤ c - a := by dsimp only [δ₀]; linarith [min_le_left (c - a) (b - d)]
  have hδ₀_bd : 4 * δ₀ ≤ b - d := by dsimp only [δ₀]; linarith [min_le_right (c - a) (b - d)]
  let δ : ℕ → ℝ := fun n ↦ δ₀ / ((n : ℝ) + 1)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by dsimp [δ]; positivity
  have hδ_le : ∀ n : ℕ, δ n ≤ δ₀ := fun n ↦
    div_le_self hδ₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let φ : ℕ → ℝ → ℝ := fun n x ↦
    max 0 (min 1 (min ((x - (a + δ n)) / δ n) (((b - δ n) - x) / δ n)))
  let ρ : ℕ → ℝ → ℝ := fun n x ↦ max (a + δ n / 2) (min (b - δ n / 2) x)
  let ψ : ℕ → ℝ → ℂ := fun n x ↦ (φ n x : ℂ) * genEigenfun a b ξ (ρ n x)
  have hφ_bounds : ∀ n x, 0 ≤ φ n x ∧ φ n x ≤ 1 := fun n x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hφ_zero_out : ∀ n x, x ∉ Ioo (a + δ n) (b - δ n) → φ n x = 0 := fun n x hx ↦ by
    dsimp [φ]
    rw [max_eq_left]
    refine (min_le_right _ _).trans ?_
    rcases not_and_or.mp hx with hle | hge
    · refine (min_le_left _ _).trans ?_
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hle]) (hδ_pos n).le
    · refine (min_le_right _ _).trans ?_
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hge]) (hδ_pos n).le
  have hφ_one_in : ∀ n x, x ∈ Icc (a + 2 * δ n) (b - 2 * δ n) → φ n x = 1 := fun n x hx ↦ by
    have h1 : 1 ≤ (x - (a + δ n)) / δ n := (one_le_div (hδ_pos n)).mpr (by linarith [hx.1])
    have h2 : 1 ≤ ((b - δ n) - x) / δ n := (one_le_div (hδ_pos n)).mpr (by linarith [hx.2])
    dsimp [φ]
    rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]
  have hρ_mem : ∀ n x, ρ n x ∈ Icc (a + δ n / 2) (b - δ n / 2) := fun n x ↦ by
    have huv : a + δ n / 2 ≤ b - δ n / 2 := by have := hδ_le n; linarith
    exact ⟨le_max_left _ _, max_le huv (min_le_left _ _)⟩
  have hρ_eq : ∀ n x, x ∈ Icc (a + δ n / 2) (b - δ n / 2) → ρ n x = x := fun n x hx ↦ by
    dsimp [ρ]; rw [min_eq_right hx.2, max_eq_right hx.1]
  have hψ_eq : ∀ n x, x ∈ Ioo a b → ψ n x = (φ n x : ℂ) * genEigenfun a b ξ x := fun n x _ ↦ by
    by_cases hmem : x ∈ Ioo (a + δ n) (b - δ n)
    · dsimp [ψ]; rw [hρ_eq n x ⟨by linarith [hmem.1, hδ_pos n], by linarith [hmem.2, hδ_pos n]⟩]
    · simp [ψ, hφ_zero_out n x hmem]
  have hψ_holder : ∀ n : ℕ, ∃ K : ℝ≥0, HolderOnWith K 1 (ψ n) (Icc a b) := fun n ↦ by
    have hau : a < a + δ n / 2 := by linarith [hδ_pos n]
    have hvb : b - δ n / 2 < b := by linarith [hδ_pos n]
    have huv : a + δ n / 2 ≤ b - δ n / 2 := by have := hδ_le n; linarith
    obtain ⟨D_n, hD_n, hderiv⟩ := genEigenfun_deriv_bound (ξ := ξ) hau huv hvb
    set M_n : ℝ := (1 / Real.pi) * Real.sqrt ((b - a) / (2 * (δ n / 2) * (δ n / 2)))
    have hM_n : 0 ≤ M_n := by positivity
    have hgen_bd : ∀ t ∈ Icc (a + δ n / 2) (b - δ n / 2), ‖genEigenfun a b ξ t‖ ≤ M_n := by
      intro t ht
      have hta : δ n / 2 ≤ t - a := by linarith [ht.1]
      have hbt : δ n / 2 ≤ b - t := by linarith [ht.2]
      have hexp_norm : ‖Complex.exp ((Complex.I / (2 * Real.pi)) *
          (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) * (Real.log ((t - a) / (b - t)) : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : ((Complex.I / (2 * Real.pi)) * (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) *
            (Real.log ((t - a) / (b - t)) : ℂ)).re = 0 := by
          simp [Complex.div_re, Complex.mul_re]
        rw [hre, Real.exp_zero]
      rw [genEigenfun_def, norm_mul, hexp_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
      exact div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by positivity) (by nlinarith)
    have hφ_lip : ∀ x y : ℝ, |φ n x - φ n y| ≤ (δ n)⁻¹ * |x - y| := fun x y ↦ by
      have h1 : |min ((x - (a + δ n)) / δ n) (((b - δ n) - x) / δ n) -
          min ((y - (a + δ n)) / δ n) (((b - δ n) - y) / δ n)| ≤ (δ n)⁻¹ * |x - y| := by
        have hL : |(x - (a + δ n)) / δ n - (y - (a + δ n)) / δ n| ≤ (δ n)⁻¹ * |x - y| := by
          rw [← sub_div, show x - (a + δ n) - (y - (a + δ n)) = x - y by ring, abs_div,
            abs_of_pos (hδ_pos n), div_eq_inv_mul]
        have hR : |((b - δ n) - x) / δ n - ((b - δ n) - y) / δ n| ≤ (δ n)⁻¹ * |x - y| := by
          rw [← sub_div, show b - δ n - x - (b - δ n - y) = -(x - y) by ring, abs_div,
            abs_neg, abs_of_pos (hδ_pos n), div_eq_inv_mul]
        exact abs_min_sub_min_le_of_le hL hR
      exact (abs_max_sub_max_le 0 _ _).trans ((abs_min_sub_min_le 1 _ _).trans h1)
    have hρ_lip : ∀ x y : ℝ, |ρ n x - ρ n y| ≤ |x - y| := fun x y ↦
      (abs_max_sub_max_le _ _ _).trans (abs_min_sub_min_le _ _ _)
    have hgen_lip : ∀ x y : ℝ, ‖genEigenfun a b ξ (ρ n x) - genEigenfun a b ξ (ρ n y)‖ ≤
        D_n * |x - y| := fun x y ↦ by
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht ↦ (hderiv t ht).1)
        (fun t ht ↦ (hderiv t ht).2) (convex_Icc _ _) (hρ_mem n y) (hρ_mem n x)
      rw [Real.norm_eq_abs] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left (hρ_lip x y) hD_n)
    set K_r : ℝ := (δ n)⁻¹ * M_n + D_n
    have hK_r : 0 ≤ K_r := by positivity
    refine ⟨⟨K_r, hK_r⟩,
      LipschitzOnWith.holderOnWith (LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_)⟩
    rw [Complex.dist_eq, Real.dist_eq]
    have hsplit : ψ n x - ψ n y = ((φ n x - φ n y : ℝ) : ℂ) * genEigenfun a b ξ (ρ n y) +
        (φ n x : ℂ) * (genEigenfun a b ξ (ρ n x) - genEigenfun a b ξ (ρ n y)) := by
      dsimp [ψ]; push_cast; ring
    rw [hsplit]
    calc ‖_ + _‖ ≤ ‖((φ n x - φ n y : ℝ) : ℂ)‖ * ‖genEigenfun a b ξ (ρ n y)‖ +
            ‖(φ n x : ℂ)‖ * ‖genEigenfun a b ξ (ρ n x) - genEigenfun a b ξ (ρ n y)‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ ((δ n)⁻¹ * |x - y|) * M_n + 1 * (D_n * |x - y|) := by
          rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
            Real.norm_of_nonneg (hφ_bounds n x).1]
          exact add_le_add
            (mul_le_mul (hφ_lip x y) (hgen_bd _ (hρ_mem n y)) (norm_nonneg _) (by positivity))
            (mul_le_mul (hφ_bounds n x).2 (hgen_lip x y) (norm_nonneg _) zero_le_one)
      _ = K_r * |x - y| := by dsimp [K_r]; ring
  have hψ_mem : ∀ n : ℕ, MemLp (ψ n) 2 (volume.restrict (Ioo a b)) := fun n ↦ by
    obtain ⟨K, hK⟩ := hψ_holder n
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hK.continuousOn zero_lt_one)
    refine MemLp.of_bound
      (((hK.continuousOn zero_lt_one).mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo)
      C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hC x (Ioo_subset_Icc_self hx)
  let ψLp : ℕ → L2Interval a b := fun n ↦ (hψ_mem n).toLp (ψ n)
  have hsym :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_finiteHilbertOp a b)
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa [δ, div_eq_mul_inv] using
      (tendsto_const_nhds (x := δ₀)).mul (tendsto_inv_atTop_zero.comp hlim)
  have hlhs_tend : Tendsto (fun n : ℕ ↦ ⟪ψLp n, finiteHilbertOp a b u⟫_ℂ) atTop
      (𝓝 (∫ x in Ioo a b, star (genEigenfun a b ξ x) * (finiteHilbertOp a b u : ℝ → ℂ) x)) := by
    have hcongr_n : ∀ n : ℕ, ⟪ψLp n, finiteHilbertOp a b u⟫_ℂ =
        ∫ x in Ioo a b, star (ψ n x) * (finiteHilbertOp a b u : ℝ → ℂ) x := fun n ↦ by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hψ_mem n).coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply', starRingEnd_apply]
    simp_rw [hcongr_n]
    have hgen_int := integrableOn_star_genEigenfun_mul hab hξ
      (Lp.aestronglyMeasurable (finiteHilbertOp a b u)) hAu_wt
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖star (genEigenfun a b ξ x) * (finiteHilbertOp a b u : ℝ → ℂ) x‖) ?_ hgen_int.norm
      ?_ ?_
    · intro n
      have hmeas_star : AEStronglyMeasurable (fun x ↦ star (ψ n x)) (volume.restrict (Ioo a b)) :=
        continuous_star.comp_aestronglyMeasurable (hψ_mem n).aestronglyMeasurable
      exact hmeas_star.mul (Lp.aestronglyMeasurable (finiteHilbertOp a b u))
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [hψ_eq n x hx, star_mul, norm_mul, norm_mul, norm_star, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (hφ_bounds n x).1]
      calc ‖genEigenfun a b ξ x‖ * φ n x * ‖(finiteHilbertOp a b u : ℝ → ℂ) x‖
          ≤ ‖genEigenfun a b ξ x‖ * 1 * ‖(finiteHilbertOp a b u : ℝ → ℂ) x‖ := by
            gcongr; exact (hφ_bounds n x).2
        _ = ‖genEigenfun a b ξ x‖ * ‖(finiteHilbertOp a b u : ℝ → ℂ) x‖ := by ring
        _ = ‖star (genEigenfun a b ξ x) * (finiteHilbertOp a b u : ℝ → ℂ) x‖ := by
            rw [norm_mul, norm_star]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hmin_pos : 0 < min (x - a) (b - x) / 2 :=
        half_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
      have hev : ∀ᶠ n : ℕ in atTop,
          star (ψ n x) * (finiteHilbertOp a b u : ℝ → ℂ) x =
            star (genEigenfun a b ξ x) * (finiteHilbertOp a b u : ℝ → ℂ) x := by
        filter_upwards [hδ_tend.eventually (gt_mem_nhds hmin_pos)] with n hn
        have h1 : 2 * δ n < x - a := by
          have := lt_of_lt_of_le hn (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
          linarith
        have h2 : 2 * δ n < b - x := by
          have := lt_of_lt_of_le hn (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
          linarith
        rw [hψ_eq n x hx, hφ_one_in n x ⟨by linarith, by linarith⟩, Complex.ofReal_one, one_mul]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hrhs_tend : Tendsto (fun n : ℕ ↦ ⟪finiteHilbertOp a b (ψLp n), u⟫_ℂ) atTop
      (𝓝 ((ξ : ℂ) * ∫ x in Ioo a b, star (genEigenfun a b ξ x) * (u : ℝ → ℂ) x)) := by
    have htar : (ξ : ℂ) * ∫ x in Ioo a b, star (genEigenfun a b ξ x) * (u : ℝ → ℂ) x =
        ∫ x in Ioo c d, star ((ξ : ℂ) * genEigenfun a b ξ x) := by
      have hcongr_u : (∫ x in Ioo a b, star (genEigenfun a b ξ x) * (u : ℝ → ℂ) x) =
          ∫ x in Ioo c d, star (genEigenfun a b ξ x) := by
        have hind : (∫ x in Ioo a b, star (genEigenfun a b ξ x) * (u : ℝ → ℂ) x) =
            ∫ x in Ioo a b, (Ioo c d).indicator (fun y ↦ star (genEigenfun a b ξ y)) x := by
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hu_ae] with x hux hx
          rw [hux hx]
          by_cases hmem : x ∈ Ioo c d <;> simp [hmem]
        rw [hind, setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub_cd]
      rw [hcongr_u, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
    rw [htar]
    have hinner_eq : ∀ n : ℕ, ⟪finiteHilbertOp a b (ψLp n), u⟫_ℂ =
        ∫ x in Ioo c d, star (finiteHilbertApply a b (ψ n) x) := fun n ↦ by
      obtain ⟨K, hK⟩ := hψ_holder n
      have hbridge := finiteHilbertOp_ae_eq_finiteHilbertApply hab zero_lt_one le_rfl hK (hψ_mem n)
      rw [MeasureTheory.L2.inner_def]
      have hind : (∫ x in Ioo a b, ⟪(finiteHilbertOp a b (ψLp n) : ℝ → ℂ) x, (u : ℝ → ℂ) x⟫_ℂ) =
          ∫ x in Ioo a b,
            (Ioo c d).indicator (fun y ↦ star (finiteHilbertApply a b (ψ n) y)) x := by
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hu_ae,
          (ae_restrict_iff' measurableSet_Ioo).mp hbridge] with x hux hbx hx
        rw [RCLike.inner_apply', starRingEnd_apply, hux hx, hbx hx]
        by_cases hmem : x ∈ Ioo c d <;> simp [hmem]
      rw [hind, setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub_cd]
    simp_rw [hinner_eq]
    have hgen_l1 : IntegrableOn (genEigenfun a b ξ) (Ioo a b) volume :=
      memLp_one_iff_integrable.mp
        ((genEigenfun_memLp_and_eigen hab hξ.1 hξ.2 le_rfl (by norm_num)).1.mpr (by norm_num))
    let err : ℕ → ℝ → ℂ := fun n y ↦ ψ n y - genEigenfun a b ξ y
    have herr_zero : ∀ n y, y ∈ Ioo (c - δ₀) (d + δ₀) → err n y = 0 := fun n y hy ↦ by
      have hy_ab : y ∈ Ioo a b := ⟨by linarith [hy.1, hδ₀_ca], by linarith [hy.2, hδ₀_bd]⟩
      have h1 : a + 2 * δ n ≤ y := by linarith [hy.1, hδ₀_ca, hδ_le n]
      have h2 : y ≤ b - 2 * δ n := by linarith [hy.2, hδ₀_bd, hδ_le n]
      dsimp [err]
      rw [hψ_eq n y hy_ab, hφ_one_in n y ⟨h1, h2⟩, Complex.ofReal_one, one_mul, sub_self]
    have herr_bd : ∀ n y, y ∈ Ioo a b → ‖err n y‖ ≤ ‖genEigenfun a b ξ y‖ := fun n y hy ↦ by
      dsimp [err]
      rw [hψ_eq n y hy, show (φ n y : ℂ) * genEigenfun a b ξ y - genEigenfun a b ξ y =
        ((φ n y - 1 : ℝ) : ℂ) * genEigenfun a b ξ y by push_cast; ring, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [(hφ_bounds n y).2]),
        neg_sub]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hφ_bounds n y).1])
    have herr_pv : ∀ n x, x ∈ Ioo c d →
        ‖finiteHilbertApply a b (ψ n) x - (ξ : ℂ) * genEigenfun a b ξ x‖ ≤
          (Real.pi * δ₀)⁻¹ * ∫ y in Ioo a b, ‖err n y‖ := by
      intro n x hx
      have hx_ab : x ∈ Ioo a b := hsub_cd hx
      let g : ℝ → ℂ := fun y ↦
        if y ∈ Ioo (c - δ₀) (d + δ₀) then 0 else err n y / ((y : ℂ) - x)
      have hg_int : IntegrableOn g (Ioo a b) volume := by
        have hmeas_inv : AEStronglyMeasurable (fun y : ℝ ↦ ((y : ℂ) - x)⁻¹)
            (volume.restrict (Ioo a b)) :=
          (Complex.continuous_ofReal.measurable.sub measurable_const |>.inv).aestronglyMeasurable
        have hmeas_q : AEStronglyMeasurable (fun y : ℝ ↦ err n y / ((y : ℂ) - x))
            (volume.restrict (Ioo a b)) := by
          simp_rw [div_eq_mul_inv]
          exact ((hψ_mem n).aestronglyMeasurable.sub hgen_l1.aestronglyMeasurable).mul hmeas_inv
        have hmeas_e : AEStronglyMeasurable g (volume.restrict (Ioo a b)) := by
          refine (hmeas_q.indicator
            (measurableSet_Ioo (a := c - δ₀) (b := d + δ₀)).compl).congr (.of_forall fun y ↦ ?_)
          by_cases hy : y ∈ Ioo (c - δ₀) (d + δ₀)
          · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy)]; dsimp [g]; split_ifs; rfl
          · rw [Set.indicator_of_mem (Set.mem_compl hy)]; dsimp [g]; split_ifs; rfl
        refine (hgen_l1.norm.const_mul δ₀⁻¹).mono' hmeas_e ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        dsimp only [g]
        split_ifs with hyin
        · rw [norm_zero]; positivity
        · have hge : δ₀ ≤ |y - x| := by
            rcases not_and_or.mp hyin with h1 | h2
            · exact le_trans (by linarith [not_lt.mp h1, hx.1]) (neg_le_abs _)
            · exact le_trans (by linarith [not_lt.mp h2, hx.2]) (le_abs_self _)
          have hnorm_yx : ‖(y : ℂ) - x‖ = |y - x| := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          rw [norm_div, hnorm_yx, div_eq_inv_mul]
          exact mul_le_mul (inv_anti₀ hδ₀ hge) (herr_bd n y hy) (norm_nonneg _) (by positivity)
      have hev_split : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
          (∫ y in a..(x - ε), ψ n y / ((y : ℂ) - x)) +
            (∫ y in (x + ε)..b, ψ n y / ((y : ℂ) - x)) =
          ((∫ y in a..(x - ε), genEigenfun a b ξ y / ((y : ℂ) - x)) +
            (∫ y in (x + ε)..b, genEigenfun a b ξ y / ((y : ℂ) - x))) +
            ∫ y in Ioo a b, g y := by
        filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
        have hxL : a < x - ε := by linarith [hx.1, hε.2, hδ₀_ca]
        have hxR : x + ε < b := by linarith [hx.2, hε.2, hδ₀_bd]
        obtain ⟨K, hK⟩ := hψ_holder n
        have hcψ : ContinuousOn (ψ n) (Icc a b) := hK.continuousOn zero_lt_one
        have hψL_ii : IntervalIntegrable (fun y ↦ ψ n y / ((y : ℂ) - x)) volume a (x - ε) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hxL.le]
          exact (hcψ.mono (Icc_subset_Icc_right (by linarith [hx.2, hε.1]))).div
            (Complex.continuous_ofReal.sub continuous_const).continuousOn
            fun y hy ↦ sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith [hy.2, hε.1]))
        have hψR_ii : IntervalIntegrable (fun y ↦ ψ n y / ((y : ℂ) - x)) volume (x + ε) b := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hxR.le]
          exact (hcψ.mono (Icc_subset_Icc_left (by linarith [hx.1, hε.1]))).div
            (Complex.continuous_ofReal.sub continuous_const).continuousOn
            fun y hy ↦ sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith [hy.1, hε.1]))
        have hgen_inv_int : ∀ {u v : ℝ}, a ≤ u → v ≤ b →
            (∀ y ∈ Ioo u v, ε ≤ |y - x|) →
            IntegrableOn (fun y ↦ genEigenfun a b ξ y / ((y : ℂ) - x)) (Ioo u v) volume := by
          intro u v hau hvb hdist
          have hmeas_gd : AEStronglyMeasurable (fun y ↦ genEigenfun a b ξ y / ((y : ℂ) - x))
              (volume.restrict (Ioo u v)) := by
            simp_rw [div_eq_mul_inv]
            exact (hgen_l1.aestronglyMeasurable.mono_measure
              (Measure.restrict_mono (Ioo_subset_Ioo hau hvb) le_rfl)).mul
              (Complex.continuous_ofReal.measurable.sub measurable_const |>.inv
                ).aestronglyMeasurable
          refine ((hgen_l1.mono_set (Ioo_subset_Ioo hau hvb)).norm.const_mul ε⁻¹).mono'
            hmeas_gd ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          have hnorm_yx : ‖(y : ℂ) - x‖ = |y - x| := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          rw [norm_div, hnorm_yx, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hε.1 (hdist y hy)) (norm_nonneg _)
        have hgL_ii : IntervalIntegrable (fun y ↦ genEigenfun a b ξ y / ((y : ℂ) - x))
            volume a (x - ε) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hxL.le).mpr
            (hgen_inv_int le_rfl (by linarith [hx.2, hε.1]) fun y hy ↦
              le_trans (by linarith [hy.2]) (neg_le_abs _))
        have hgR_ii : IntervalIntegrable (fun y ↦ genEigenfun a b ξ y / ((y : ℂ) - x))
            volume (x + ε) b :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hxR.le).mpr
            (hgen_inv_int (by linarith [hx.1, hε.1]) le_rfl fun y hy ↦
              le_trans (by linarith [hy.1]) (le_abs_self _))
        have hsubL : (∫ y in a..(x - ε), ψ n y / ((y : ℂ) - x)) -
            (∫ y in a..(x - ε), genEigenfun a b ξ y / ((y : ℂ) - x)) =
            ∫ y in Ioo a (x - ε), g y := by
          rw [← intervalIntegral.integral_sub hψL_ii hgL_ii,
            intervalIntegral.integral_of_le hxL.le, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
          dsimp [err, g]
          split_ifs with hyin
          · have h0 := herr_zero n y hyin
            dsimp [err] at h0
            rw [← sub_div, h0, zero_div]
          · ring
        have hsubR : (∫ y in (x + ε)..b, ψ n y / ((y : ℂ) - x)) -
            (∫ y in (x + ε)..b, genEigenfun a b ξ y / ((y : ℂ) - x)) =
            ∫ y in Ioo (x + ε) b, g y := by
          rw [← intervalIntegral.integral_sub hψR_ii hgR_ii,
            intervalIntegral.integral_of_le hxR.le, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
          dsimp [err, g]
          split_ifs with hyin
          · have h0 := herr_zero n y hyin
            dsimp [err] at h0
            rw [← sub_div, h0, zero_div]
          · ring
        have hsum_g : (∫ y in Ioo a (x - ε), g y) + (∫ y in Ioo (x + ε) b, g y) =
            ∫ y in Ioo a b, g y := by
          have hsub1 : Ioo a (x - ε) ⊆ Ioo a b := Ioo_subset_Ioo_right (by linarith [hx.2, hε.1])
          have hsub2 : Ioo (x + ε) b ⊆ Ioo a b := Ioo_subset_Ioo_left (by linarith [hx.1, hε.1])
          have hint1 : IntegrableOn g (Ioo a (x - ε)) volume := hg_int.mono_set hsub1
          have hint2 : IntegrableOn g (Ioo (x + ε) b) volume := hg_int.mono_set hsub2
          rw [show Ioo a (x - ε) = Ioo a b ∩ Ioo a (x - ε) from
              (inter_eq_self_of_subset_right hsub1).symm,
            ← setIntegral_indicator measurableSet_Ioo (s := Ioo a b) (t := Ioo a (x - ε)),
            show Ioo (x + ε) b = Ioo a b ∩ Ioo (x + ε) b from
              (inter_eq_self_of_subset_right hsub2).symm,
            ← setIntegral_indicator measurableSet_Ioo (s := Ioo a b) (t := Ioo (x + ε) b),
            ← integral_add (hint1.integrable_indicator measurableSet_Ioo |>.mono_measure
              Measure.restrict_le_self)
              (hint2.integrable_indicator measurableSet_Ioo |>.mono_measure
              Measure.restrict_le_self)]
          refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
          rcases lt_trichotomy y (x - ε) with hy1 | rfl | hy1
          · have hmem1 : y ∈ Ioo a (x - ε) := ⟨hy.1, hy1⟩
            have hnot2 : y ∉ Ioo (x + ε) b := fun h ↦ by linarith [h.1, hε.1]
            rw [indicator_of_mem hmem1, indicator_of_notMem hnot2, add_zero]
          · have hmid : x - ε ∈ Ioo (c - δ₀) (d + δ₀) :=
              ⟨by linarith [hx.1, hε.2], by linarith [hx.2, hε.1, hδ₀]⟩
            have hnot1 : x - ε ∉ Ioo a (x - ε) := fun h ↦ lt_irrefl _ h.2
            have hnot2 : x - ε ∉ Ioo (x + ε) b := fun h ↦ by linarith [h.1, hε.1]
            have hg0 : g (x - ε) = 0 := by
              dsimp [g]; rw [ite_eq_left_iff]; exact fun h ↦ absurd hmid h
            rw [indicator_of_notMem hnot1, indicator_of_notMem hnot2, add_zero, hg0]
          · by_cases hy2 : x + ε < y
            · have hnot1 : y ∉ Ioo a (x - ε) := fun h ↦ by linarith [h.2]
              have hmem2 : y ∈ Ioo (x + ε) b := ⟨hy2, hy.2⟩
              rw [indicator_of_notMem hnot1, indicator_of_mem hmem2, zero_add]
            · have hmid : y ∈ Ioo (c - δ₀) (d + δ₀) :=
                ⟨by linarith [hx.1, hε.2, hy1], by linarith [hx.2, hε.2, not_lt.mp hy2]⟩
              have hnot1 : y ∉ Ioo a (x - ε) := fun h ↦ by linarith [h.2]
              have hnot2 : y ∉ Ioo (x + ε) b := fun h ↦ hy2 h.1
              have hg0 : g y = 0 := by
                dsimp [g]; rw [ite_eq_left_iff]; exact fun h ↦ absurd hmid h
              rw [indicator_of_notMem hnot1, indicator_of_notMem hnot2, add_zero, hg0]
        linear_combination hsubL + hsubR + hsum_g
      have hpv_ψ := (tendsto_cauchyPV_genEigenfun hξ.1 hξ.2 hx_ab).add
        (tendsto_const_nhds (x := ∫ y in Ioo a b, g y))
      have hpv_ψ' : cauchyPV a b (ψ n) x =
          Complex.I * Real.pi * ((ξ : ℂ) * genEigenfun a b ξ x) + ∫ y in Ioo a b, g y :=
        (hpv_ψ.congr' (hev_split.mono fun _ h ↦ h.symm)).limUnder_eq
      have hdiff_eq : finiteHilbertApply a b (ψ n) x - (ξ : ℂ) * genEigenfun a b ξ x =
          (1 / (Complex.I * Real.pi)) * ∫ y in Ioo a b, g y := by
        rw [finiteHilbertApply_def, hpv_ψ']
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [Complex.I_ne_zero, hpi]
        ring
      rw [hdiff_eq, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_mul, one_div]
      have hmeas_err : AEStronglyMeasurable (fun y ↦ ‖err n y‖)
          (volume.restrict (Ioo a b)) :=
        ((hψ_mem n).aestronglyMeasurable.sub hgen_l1.aestronglyMeasurable).norm
      have herr_int : IntegrableOn (fun y ↦ ‖err n y‖) (Ioo a b) volume := by
        refine hgen_l1.norm.mono' hmeas_err ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact herr_bd n y hy
      have hcalc : ‖∫ y in Ioo a b, g y‖ ≤ δ₀⁻¹ * ∫ y in Ioo a b, ‖err n y‖ := by
        calc ‖∫ y in Ioo a b, g y‖ ≤ ∫ y in Ioo a b, ‖g y‖ := norm_integral_le_integral_norm g
          _ ≤ ∫ y in Ioo a b, δ₀⁻¹ * ‖err n y‖ := by
              refine setIntegral_mono_on hg_int.norm (herr_int.const_mul δ₀⁻¹)
                measurableSet_Ioo fun y hy ↦ ?_
              dsimp only [g]
              split_ifs with hyin
              · rw [norm_zero]
                exact mul_nonneg (inv_nonneg.mpr hδ₀.le) (norm_nonneg _)
              · have hge : δ₀ ≤ |y - x| := by
                  rcases not_and_or.mp hyin with h1 | h2
                  · exact le_trans (by linarith [not_lt.mp h1, hx.1]) (neg_le_abs _)
                  · exact le_trans (by linarith [not_lt.mp h2, hx.2]) (le_abs_self _)
                have hnorm_yx : ‖(y : ℂ) - x‖ = |y - x| := by
                  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                rw [norm_div, hnorm_yx, div_eq_inv_mul]
                exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ₀ hge) (norm_nonneg _)
          _ = δ₀⁻¹ * ∫ y in Ioo a b, ‖err n y‖ := integral_const_mul _ _
      calc Real.pi⁻¹ * ‖∫ y in Ioo a b, g y‖
          ≤ Real.pi⁻¹ * (δ₀⁻¹ * ∫ y in Ioo a b, ‖err n y‖) :=
            mul_le_mul_of_nonneg_left hcalc (inv_nonneg.mpr Real.pi_pos.le)
        _ = (Real.pi * δ₀)⁻¹ * ∫ y in Ioo a b, ‖err n y‖ := by
            rw [mul_inv_rev, mul_comm δ₀⁻¹ Real.pi⁻¹, mul_assoc]
    have herr_l1_tend : Tendsto (fun n : ℕ ↦ ∫ y in Ioo a b, ‖err n y‖) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _y in Ioo a b, (0 : ℝ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖genEigenfun a b ξ y‖)
        (fun n ↦ ((hψ_mem n).aestronglyMeasurable.sub hgen_l1.aestronglyMeasurable).norm)
        hgen_l1.norm (fun n ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact herr_bd n y hy
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        have hmin_pos : 0 < min (y - a) (b - y) / 2 :=
          half_pos (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))
        have hev : ∀ᶠ n : ℕ in atTop, ‖err n y‖ = 0 := by
          filter_upwards [hδ_tend.eventually (gt_mem_nhds hmin_pos)] with n hn
          have h1 : a + 2 * δ n ≤ y := by
            have := lt_of_lt_of_le hn (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
            linarith
          have h2 : y ≤ b - 2 * δ n := by
            have := lt_of_lt_of_le hn (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
            linarith
          dsimp [err]
          rw [hψ_eq n y hy, hφ_one_in n y ⟨h1, h2⟩, Complex.ofReal_one, one_mul, sub_self,
            norm_zero]
        exact tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ hn.symm)
    have hdiff_cd_tend : Tendsto (fun n : ℕ ↦
        (Real.pi * δ₀)⁻¹ * (∫ y in Ioo a b, ‖err n y‖) * (d - c)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul herr_l1_tend).mul tendsto_const_nhds)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hdiff_cd_tend
    obtain ⟨K, hK⟩ := hψ_holder n
    have hbridge := finiteHilbertOp_ae_eq_finiteHilbertApply hab zero_lt_one le_rfl hK (hψ_mem n)
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hpsi_int : IntegrableOn (fun x ↦ star (finiteHilbertApply a b (ψ n) x))
        (Ioo c d) volume := by
      have h_ab : IntegrableOn (finiteHilbertOp a b (ψLp n) : ℝ → ℂ) (Ioo a b) volume :=
        (Lp.memLp (finiteHilbertOp a b (ψLp n))).integrable one_le_two
      have h_cd : IntegrableOn (fun x ↦ star (finiteHilbertOp a b (ψLp n) : ℝ → ℂ) x)
          (Ioo c d) volume :=
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp (h_ab.mono_set hsub_cd)).congr
          (.of_forall fun _ ↦ Complex.conjCLE_apply _)
      dsimp only [ψLp] at h_cd
      refine h_cd.congr ?_
      filter_upwards [ae_mono (Measure.restrict_mono hsub_cd le_rfl) hbridge] with x hbx
      exact congrArg star hbx
    have hgen_cd_int : IntegrableOn (fun x ↦ star ((ξ : ℂ) * genEigenfun a b ξ x))
        (Ioo c d) volume :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp
        ((hgen_l1.mono_set hsub_cd).const_mul (ξ : ℂ))).congr
        (.of_forall fun _ ↦ Complex.conjCLE_apply _)
    rw [← integral_sub hpsi_int hgen_cd_int]
    have hbd_cd := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (f := fun x ↦ star (finiteHilbertApply a b (ψ n) x) -
        star ((ξ : ℂ) * genEigenfun a b ξ x))
      (s := Ioo c d) (C := (Real.pi * δ₀)⁻¹ * ∫ y in Ioo a b, ‖err n y‖)
      (measure_Ioo_lt_top (μ := volume)) fun x hx ↦ by
        rw [← star_sub, norm_star]
        exact herr_pv n x hx
    rwa [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hcd).le] at hbd_cd
  have hsym' : ∀ f g : L2Interval a b,
      ⟪finiteHilbertOp a b f, g⟫_ℂ = ⟪f, finiteHilbertOp a b g⟫_ℂ :=
    fun f g ↦ hsym f g
  have hrhs_tend' : Tendsto (fun n : ℕ ↦ ⟪ψLp n, finiteHilbertOp a b u⟫_ℂ) atTop
      (𝓝 ((ξ : ℂ) * ∫ x in Ioo a b, star (genEigenfun a b ξ x) * (u : ℝ → ℂ) x)) :=
    hrhs_tend.congr fun n ↦ hsym' (ψLp n) u
  exact tendsto_nhds_unique hlhs_tend hrhs_tend'

/-- Unitary conjugation identity on `L2Interval a b`:
`koppelmanPincusEquiv hab ∘L finiteHilbertOp a b = multXiOp ∘L koppelmanPincusEquiv hab`. -/
theorem koppelmanPincusEquiv_comp_finiteHilbertOp {a b : ℝ} (hab : a < b) :
    (koppelmanPincusEquiv hab).toLinearIsometry.toContinuousLinearMap ∘L finiteHilbertOp a b =
      multXiOp ∘L (koppelmanPincusEquiv hab).toLinearIsometry.toContinuousLinearMap := by
  set T₁ : L2Interval a b →L[ℂ] L2Interval (-1) 1 :=
    (koppelmanPincusEquiv hab).toLinearIsometry.toContinuousLinearMap ∘L finiteHilbertOp a b
  set T₂ : L2Interval a b →L[ℂ] L2Interval (-1) 1 :=
    multXiOp ∘L (koppelmanPincusEquiv hab).toLinearIsometry.toContinuousLinearMap
  set E : Submodule ℂ (L2Interval a b) := LinearMap.eqLocus T₁.toLinearMap T₂.toLinearMap
  have hclosed : IsClosed (E : Set (L2Interval a b)) := by
    change IsClosed {f : L2Interval a b | T₁ f = T₂ f}
    exact isClosed_eq T₁.continuous T₂.continuous
  have horth : Eᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rw [Submodule.mem_orthogonal] at hw
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hw_l1 : IntegrableOn (w : ℝ → ℂ) (Ioo a b) volume :=
      (Lp.memLp w).integrable one_le_two
    have hw_zero_ae : (w : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] 0 := by
      refine ae_eq_zero_restrict_Ioo_of_integral_Ioo_eq_zero hab hw_l1 fun c d hac hcd hdb ↦ ?_
      let u : L2Interval a b := indicatorConstLp 2 (s := Ioo c d) measurableSet_Ioo
        ((Measure.restrict_apply_le _ _).trans_lt measure_Ioo_lt_top).ne (1 : ℂ)
      have hu_mem : u ∈ E := by
        change T₁ u = T₂ u
        have h1 : a < c := hac
        have h2 : c < d := hcd
        have h3 : d < b := hdb
        simpa [T₁, T₂] using koppelmanPincusEquiv_finiteHilbertOp_indicator h1 h2 h3
      have hinner : ⟪u, w⟫_ℂ = 0 := hw u hu_mem
      have hu_ae : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)]
          (Ioo c d).indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
      have hsub_cd : Ioo c d ⊆ Ioo a b := Ioo_subset_Ioo hac.le hdb.le
      have hint_eq : ⟪u, w⟫_ℂ = ∫ x in Ioo c d, (w : ℝ → ℂ) x := by
        rw [MeasureTheory.L2.inner_def]
        have hind : (∫ x in Ioo a b, ⟪(u : ℝ → ℂ) x, (w : ℝ → ℂ) x⟫_ℂ) =
            ∫ x in Ioo a b, (Ioo c d).indicator (w : ℝ → ℂ) x := by
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hu_ae] with x hux hx
          rw [RCLike.inner_apply', starRingEnd_apply, hux hx]
          by_cases hmem : x ∈ Ioo c d <;> simp [hmem]
        rw [hind, setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub_cd]
      exact hint_eq.symm.trans hinner
    exact Lp.ext (hw_zero_ae.trans (Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo a b))).symm)
  have htop : E = ⊤ := by
    rw [← hclosed.submodule_topologicalClosure_eq]
    exact Submodule.topologicalClosure_eq_top_iff.mpr horth
  exact ContinuousLinearMap.ext fun f ↦ show f ∈ E from htop ▸ Submodule.mem_top

/-- Pointwise unitary conjugation:
`koppelmanPincusEquiv hab (finiteHilbertOp a b f) = multXiOp (koppelmanPincusEquiv hab f)`. -/
theorem koppelmanPincusEquiv_finiteHilbertOp_apply {a b : ℝ} (hab : a < b)
    (f : L2Interval a b) :
    koppelmanPincusEquiv hab (finiteHilbertOp a b f) = multXiOp (koppelmanPincusEquiv hab f) :=
  DFunLike.congr_fun (koppelmanPincusEquiv_comp_finiteHilbertOp hab) f

/-- Spectral representation of `finiteHilbertOp a b` via `koppelmanPincusEquiv` (Section 2.1):
`U_KP (A_Ω (U_KP⁻¹ g)) = multXiOp g`. -/
theorem koppelmanPincusEquiv_finiteHilbertOp {a b : ℝ} (hab : a < b)
    (g : L2Interval (-1) 1) :
    koppelmanPincusEquiv hab (finiteHilbertOp a b ((koppelmanPincusEquiv hab).symm g)) =
      multXiOp g := by
  rw [koppelmanPincusEquiv_finiteHilbertOp_apply,
    (koppelmanPincusEquiv hab).apply_symm_apply g]

/-- Operator conjugation `finiteHilbertOp a b = U_KP⁻¹ ∘L multXiOp ∘L U_KP`. -/
theorem finiteHilbertOp_eq_conj_multXiOp {a b : ℝ} (hab : a < b) :
    finiteHilbertOp a b =
      (koppelmanPincusEquiv hab).symm.toLinearIsometry.toContinuousLinearMap ∘L
        multXiOp ∘L (koppelmanPincusEquiv hab).toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [← koppelmanPincusEquiv_finiteHilbertOp_apply hab f,
    (koppelmanPincusEquiv hab).symm_apply_apply]

/-! ### 3. $L^2$ Spectral Consequences and Proposition 2.1 Equivalence -/

/-- For every `lam : ℂ` and `a < b`, `lam • 1 - finiteHilbertOp a b` is injective on
$L^2((a, b); \mathbb{C})$ (Section 2.2, line 233). -/
theorem injective_sub_finiteHilbertOp {a b : ℝ} (hab : a < b) (lam : ℂ) :
    Function.Injective
      (lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b) := by
  intro f g hfg
  have heq := congrArg (koppelmanPincusEquiv hab) hfg
  simp only [sub_apply, smul_apply, ContinuousLinearMap.one_def, id_apply, map_sub, map_smul,
    koppelmanPincusEquiv_finiteHilbertOp_apply hab] at heq
  exact (koppelmanPincusEquiv hab).injective (injective_sub_multXiOp lam heq)

/-- For every `lam : ℂ` and `a < b`, `lam • 1 - finiteHilbertOp a b` has dense range in
$L^2((a, b); \mathbb{C})$ (Section 2.2, line 233). -/
theorem denseRange_sub_finiteHilbertOp {a b : ℝ} (hab : a < b) (lam : ℂ) :
    DenseRange
      (lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b) := by
  set T : L2Interval a b →L[ℂ] L2Interval a b :=
    lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b
  have horth : T.toLinearMap.rangeᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rw [Submodule.mem_orthogonal] at hw
    have hadj : T.adjoint w = 0 := by
      refine ext_inner_left ℂ fun u ↦ ?_
      rw [adjoint_inner_right, inner_zero_right]
      exact hw (T u) (LinearMap.mem_range_self _ u)
    have hadj_eq : T.adjoint =
        star lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b := by
      rw [← star_eq_adjoint]
      simp only [T, star_sub, star_smul, star_one, (isSelfAdjoint_finiteHilbertOp a b).star_eq]
    rw [hadj_eq] at hadj
    exact injective_sub_finiteHilbertOp hab (star lam) (hadj.trans (map_zero _).symm)
  have hcl : T.toLinearMap.range.topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr horth
  rw [DenseRange, dense_iff_closure_eq,
    show range T = (T.toLinearMap.range : Set (L2Interval a b)) from rfl,
    ← Submodule.topologicalClosure_coe, hcl]
  simp

/-- For `lam ∈ [-1, 1]` and `a < b`, `lam • 1 - finiteHilbertOp a b` is not surjective on
$L^2((a, b); \mathbb{C})$. -/
theorem not_surjective_sub_finiteHilbertOp_of_mem_unitRealInterval {a b : ℝ} (hab : a < b)
    {lam : ℂ} (hlam : lam ∈ unitRealIntervalℂ) :
    ¬ Function.Surjective
      (lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b) := by
  intro hsurj
  set T : L2Interval a b →L[ℂ] L2Interval a b :=
    lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b
  have hinj : Function.Injective T := injective_sub_finiteHilbertOp hab lam
  let e : L2Interval a b ≃L[ℂ] L2Interval a b :=
    ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsurj)
  have hunit : IsUnit T := by
    refine ⟨⟨T, e.symm, ?_, ?_⟩, rfl⟩
    · exact ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x
    · exact ContinuousLinearMap.ext fun x ↦ e.symm_apply_apply x
  have hmem : lam ∈ spectrum ℂ (finiteHilbertOp a b) := by
    rwa [spectrum_finiteHilbertOp hab]
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hmem
  exact hmem hunit

/-- For `lam ∈ [-1, 1]` and `a < b`, `lam • 1 - finiteHilbertOp a b` on $L^2(a, b)$ is
injective and has dense range, yet is not surjective (Section 2.2, line 233). -/
theorem injective_and_denseRange_sub_finiteHilbertOp_of_mem_unitRealInterval {a b : ℝ}
    (hab : a < b) {lam : ℂ} (hlam : lam ∈ unitRealIntervalℂ) :
    Function.Injective
        (lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b) ∧
      DenseRange
        (lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b) ∧
      ¬ Function.Surjective
        (lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b) :=
  ⟨injective_sub_finiteHilbertOp hab lam, denseRange_sub_finiteHilbertOp hab lam,
    not_surjective_sub_finiteHilbertOp_of_mem_unitRealInterval hab hlam⟩

/-- **Proposition 2.1**: full equivalence (`List.TFAE`) between uniform
$\ell^2(\omega^N)$ stability of the discrete system, asymptotic uniform $\ell^2(\omega^N)$
stability, bounded invertibility of $\lambda\,\mathrm{Id} - A_\Omega$ in $L^2(\Omega)$, and
$\lambda \notin [-1, 1]$. -/
theorem proposition_2_1_tfae {a b a0 : ℝ} (hab : a < b) (ha0 : a0 ∈ Ioo a b) (lam : ℂ) :
    List.TFAE
      [∃ C_S : ℝ, 0 ≤ C_S ∧ ∀ N : ℕ, ∃ hunit :
          IsUnit (lam • (1 : l2Sub (gridIndexSet a b a0 N) →L[ℂ] l2Sub (gridIndexSet a b a0 N)) -
            discreteHilbertSubOp (gridIndexSet a b a0 N)),
          ‖(hunit.unit.inv : l2Sub (gridIndexSet a b a0 N) →L[ℂ] _)‖ ≤ C_S,
       ∃ N₀ : ℕ, ∃ C_S : ℝ, 0 ≤ C_S ∧ ∀ N ≥ N₀, ∃ hunit :
          IsUnit (lam • (1 : l2Sub (gridIndexSet a b a0 N) →L[ℂ] l2Sub (gridIndexSet a b a0 N)) -
            discreteHilbertSubOp (gridIndexSet a b a0 N)),
          ‖(hunit.unit.inv : l2Sub (gridIndexSet a b a0 N) →L[ℂ] _)‖ ≤ C_S,
       IsUnit (lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b),
       lam ∉ unitRealIntervalℂ] := by
  tfae_have 1 → 2
  | ⟨C_S, hCS, h⟩ => ⟨0, C_S, hCS, fun N _ ↦ h N⟩
  tfae_have 2 → 4
  | ⟨N₀, C_S, hCS, h⟩ =>
      (notMem_unitRealInterval_and_inv_bound_of_uniform_resolvent_bound ha0 lam N₀ hCS h).1
  tfae_have 4 → 1 := fun hlam ↦ by
    refine ⟨(Metric.infDist lam unitRealIntervalℂ)⁻¹, inv_nonneg.mpr Metric.infDist_nonneg,
      fun N ↦ ⟨isUnit_sub_discreteHilbertSubOp _ hlam,
        norm_resolvent_discreteHilbertSubOp_le _ hlam⟩⟩
  tfae_have 4 → 3 := fun hlam ↦ by
    have hlam' : lam ∉ closure unitRealIntervalℂ := by
      rwa [isClosed_unitRealIntervalℂ.closure_eq]
    exact isUnit_sub_of_numericalRange_subset (numericalRange_finiteHilbertOp_subset a b) hlam'
  tfae_have 3 → 4 := fun hunit hmem ↦ by
    have hspec : lam ∈ spectrum ℂ (finiteHilbertOp a b) := by
      rwa [spectrum_finiteHilbertOp hab]
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hspec
    exact hspec hunit
  tfae_finish

end Papers.arxiv_2303_13693
