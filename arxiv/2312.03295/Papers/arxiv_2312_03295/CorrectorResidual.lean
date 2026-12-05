module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gung-Min Gie, Youngjoon Hong, Chang-Yeol
   Jung, Dongseok Lee, "Singular Layer Physics-Informed Neural Network Method for
   Convection-Dominated Boundary Layer Problems in Two Dimensions", arXiv:2312.03295,
   https://arxiv.org/abs/2312.03295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2312_03295.CorrectorEstimates

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Papers.arxiv_2312_03295.Compatibility
import Papers.arxiv_2312_03295.EllipticCoordinates

/-!
# Cut-off Boundary-Layer Corrector `L²` Residual Estimates

Formalizes the Appendix residual lemma (`Appendix.tex:255-325`) and the elliptical and polar
cut-off corrector operator `L²` residual bounds for `arXiv:2312.03295` under standard Lean axioms.

## Main declarations

* `corrector_cosh_diff_partialEta_L2`: `‖(cosh R - cosh(R - η)) ∂_η φ⁰‖_{L²(D)} ≤ κ √ε`
  for all `R > 0`.
* `corrector_partialTau_L2`: `‖∂_τ φ⁰‖_{L²(D)} ≤ κ √ε`.
* `corrector_diff_ellipticOp_L2`: `‖L_ε (φ⁰ - φ̄⁰)‖_{L²(D_{3R/4})} ≤ κ √ε`.
* `cutoffCorrector_ellipticOp_L2`: `‖L_ε φ̄⁰‖_{L²(D_{3R/4})} ≤ κ √ε`.
* `cutoffCorrector_polarOp_L2`: `‖P_ε φ̄⁰‖_{L²(D_{3/4})} ≤ κ √ε`.

## Source correspondence

Corresponds to the Appendix residual lemma (`Appendix.tex:255-325`) and the analogous polar
cut-off corrector residual estimate (`Circular_Domain.tex:33-65`, `Elliptical_Domain.tex:80-108`)
of `arXiv:2312.03295`.

-/

@[expose] public section

namespace Papers.arxiv_2312_03295

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology

/-! ### Auxiliary Regularity, MVT, and `L²` Helpers -/

private lemma eLpNorm_iteratedPartialEtaTau_L2_of_compat {A B R : ℝ} (hA : 0 < A) (hR : 0 < R)
    {M : ℕ} {f : E2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcomp : SatisfiesCompatibility A M f) (n s m : ℕ)
    (hord : -(s : ℤ) + m + 0 + n + 1 ≤ 1 ∨ (-(s : ℤ) + m + 0 + n + 1) - 2 ≤ (M : ℤ)) :
    ∃ κ > 0, ∀ {ε : ℝ}, 0 < ε →
      eLpNorm (fun q : ℝ × ℝ ↦ (q.1 / ε) ^ n *
          iteratedPartialEtaTau (correctorPhi0 A (boundaryTrace A B f) ε) s m q)
        2 (volume.restrict (coordDomain R)) ≤
        ENNReal.ofReal (κ * ε ^ ((2 : ℝ)⁻¹ - (s : ℝ))) := by
  obtain ⟨κ, hκ, hest⟩ := corrector_estimate_of_compat hA hR hf hcomp 0 n s m hord
  refine ⟨κ, hκ, fun {ε} hε ↦ ?_⟩
  simpa using hest hε (p := 2) (by norm_num)

private lemma abs_cosh_sub_cosh_le {R η : ℝ} (hη0 : 0 < η) (hηR : η < R) :
    |Real.cosh R - Real.cosh (R - η)| ≤ Real.sinh R * η := by
  have hlt : R - η < R := by linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.cosh Real.sinh hlt
    Real.continuous_cosh.continuousOn (fun x _ ↦ Real.hasDerivAt_cosh x)
  have hsub : R - (R - η) = η := by ring
  rw [hsub] at hslope
  have heq : Real.cosh R - Real.cosh (R - η) = Real.sinh c * η := by
    have := congrArg (· * η) hslope
    simpa [div_mul_cancel₀ _ hη0.ne'] using this.symm
  have hsh_nn : 0 ≤ Real.sinh c := (Real.sinh_pos_iff.mpr (by linarith [hc.1])).le
  rw [heq, abs_mul, abs_of_nonneg hsh_nn, abs_of_pos hη0]
  exact mul_le_mul_of_nonneg_right (Real.sinh_strictMono.monotone hc.2.le) hη0.le

private lemma contDiff_one_deriv_of_two {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 1 (deriv ψ) := by
  have hψ' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) ψ := by
    have h2 : ((1 : WithTop ℕ∞) + 1) = 2 := by norm_num
    rwa [h2]
  exact (contDiff_succ_iff_deriv.mp hψ').2.2

private lemma contDiff_two_bounds_Icc {R : ℝ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ∃ C ≥ 0, ∀ η ∈ Icc 0 R, |ψ η| ≤ C ∧ |deriv ψ η| ≤ C ∧ |deriv (deriv ψ) η| ≤ C := by
  have hd1 : ContDiff ℝ 1 (deriv ψ) := contDiff_one_deriv_of_two hψ
  have hc2 : Continuous (deriv (deriv ψ)) := (contDiff_one_iff_deriv.mp hd1).2
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    hd1.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    hc2.continuousOn
  refine ⟨max (max C₀ C₁) (max C₂ 0),
    le_trans (le_max_right C₂ 0) (le_max_right _ _), fun η hη ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (by simpa [Real.norm_eq_abs] using hC₀ η hη : |ψ η| ≤ C₀).trans
      ((le_max_left C₀ C₁).trans (le_max_left _ _))
  · exact (by simpa [Real.norm_eq_abs] using hC₁ η hη : |deriv ψ η| ≤ C₁).trans
      ((le_max_right C₀ C₁).trans (le_max_left _ _))
  · exact (by simpa [Real.norm_eq_abs] using hC₂ η hη : |deriv (deriv ψ) η| ≤ C₂).trans
      ((le_max_left C₂ 0).trans (le_max_right _ _))

private lemma mul_rpow_inv_two_sub_one {ε : ℝ} (hε : 0 < ε) :
    ε * ε ^ ((2 : ℝ)⁻¹ - (1 : ℝ)) = Real.sqrt ε := by
  rw [Real.sqrt_eq_rpow]
  conv_lhs =>
    enter [1]
    rw [← Real.rpow_one ε]
  rw [← Real.rpow_add hε]
  norm_num

private lemma correctorPhi0_eta_derivs {A ε : ℝ} (hε : 0 < ε) (v0 : ℝ → ℝ)
    {q : ℝ × ℝ} (hq : q.2 ∈ Ioo Real.pi (2 * Real.pi)) :
    partialEta (correctorPhi0 A v0 ε) q =
        (A * Real.sin q.2 / ε) * correctorPhi0 A v0 ε q ∧
      iteratedPartialEtaTau (correctorPhi0 A v0 ε) 2 0 q =
        (A * Real.sin q.2 / ε) ^ 2 * correctorPhi0 A v0 ε q ∧
      -ε * iteratedPartialEtaTau (correctorPhi0 A v0 ε) 2 0 q +
        A * Real.sin q.2 * partialEta (correctorPhi0 A v0 ε) q = 0 := by
  have hmem : q.2 ∈ Icc Real.pi (2 * Real.pi) := ⟨hq.1.le, hq.2.le⟩
  set lam := A * Real.sin q.2 / ε
  have hfun : (fun η ↦ correctorPhi0 A v0 ε (η, q.2)) =
      fun η ↦ v0 q.2 * Real.exp (lam * η) := by
    ext η; simp [correctorPhi0_apply, hmem, lam]
  have hd1 : ∀ η, HasDerivAt (fun t ↦ v0 q.2 * Real.exp (lam * t))
      (lam * (v0 q.2 * Real.exp (lam * η))) η := fun η ↦ by
    have h1 : HasDerivAt (fun t ↦ lam * t) lam η := by
      simpa using (hasDerivAt_id η).const_mul lam
    convert h1.exp.const_mul (v0 q.2) using 1
    ring
  have hpe : partialEta (correctorPhi0 A v0 ε) q = lam * correctorPhi0 A v0 ε q := by
    rw [partialEta_apply, hfun, (hd1 q.1).deriv]
    simp [correctorPhi0_apply, hmem, lam]
  have hpe2 : iteratedPartialEtaTau (correctorPhi0 A v0 ε) 2 0 q =
      lam ^ 2 * correctorPhi0 A v0 ε q := by
    rw [iteratedPartialEtaTau_apply]
    simp only [iteratedDeriv_zero]
    rw [hfun, iteratedDeriv_succ, iteratedDeriv_one]
    have hd_eq : deriv (fun t ↦ v0 q.2 * Real.exp (lam * t)) =
        fun η ↦ lam * (v0 q.2 * Real.exp (lam * η)) :=
      funext fun η ↦ (hd1 η).deriv
    rw [hd_eq, ((hd1 q.1).const_mul lam).deriv]
    simp only [correctorPhi0_apply, hmem, ite_true, lam]
    ring
  refine ⟨hpe, hpe2, ?_⟩
  rw [hpe, hpe2]
  dsimp only [lam]
  field_simp [hε.ne']
  ring

private lemma mul_eta_derivs_of_correctorPhi0 {A ε : ℝ} (hε : 0 < ε) (v0 : ℝ → ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) {q : ℝ × ℝ} (hq : q.2 ∈ Ioo Real.pi (2 * Real.pi)) :
    partialTau (fun p ↦ correctorPhi0 A v0 ε p * ψ p.1) q =
        partialTau (correctorPhi0 A v0 ε) q * ψ q.1 ∧
      iteratedPartialEtaTau (fun p ↦ correctorPhi0 A v0 ε p * ψ p.1) 0 2 q =
        iteratedPartialEtaTau (correctorPhi0 A v0 ε) 0 2 q * ψ q.1 ∧
      partialEta (fun p ↦ correctorPhi0 A v0 ε p * ψ p.1) q =
        partialEta (correctorPhi0 A v0 ε) q * ψ q.1 + correctorPhi0 A v0 ε q * deriv ψ q.1 ∧
      iteratedPartialEtaTau (fun p ↦ correctorPhi0 A v0 ε p * ψ p.1) 2 0 q =
        iteratedPartialEtaTau (correctorPhi0 A v0 ε) 2 0 q * ψ q.1 +
          2 * partialEta (correctorPhi0 A v0 ε) q * deriv ψ q.1 +
          correctorPhi0 A v0 ε q * deriv (deriv ψ) q.1 := by
  set φ := correctorPhi0 A v0 ε
  set w : ℝ × ℝ → ℝ := fun p ↦ φ p * ψ p.1
  have hpt : partialTau w q = partialTau φ q * ψ q.1 := by
    rw [partialTau_apply, partialTau_apply]
    exact deriv_mul_const_field (ψ q.1)
  have hpt2 : iteratedPartialEtaTau w 0 2 q = iteratedPartialEtaTau φ 0 2 q * ψ q.1 := by
    simp only [iteratedPartialEtaTau_apply, iteratedDeriv_succ, iteratedDeriv_zero]
    have h1 : deriv (fun τ ↦ φ (q.1, τ) * ψ q.1) =
        fun τ ↦ deriv (fun τ' ↦ φ (q.1, τ')) τ * ψ q.1 :=
      funext fun τ ↦ deriv_mul_const_field (ψ q.1)
    rw [h1]
    exact deriv_mul_const_field (ψ q.1)
  have hmem : q.2 ∈ Icc Real.pi (2 * Real.pi) := ⟨hq.1.le, hq.2.le⟩
  set lam := A * Real.sin q.2 / ε
  have hφ_fun : (fun η ↦ φ (η, q.2)) = fun η ↦ v0 q.2 * Real.exp (lam * η) := by
    ext η; simp [φ, correctorPhi0_apply, hmem, lam]
  have hdφ : ∀ η, HasDerivAt (fun t ↦ φ (t, q.2)) (lam * φ (η, q.2)) η := fun η ↦ by
    rw [hφ_fun]
    have h1 : HasDerivAt (fun t ↦ lam * t) lam η := by
      simpa using (hasDerivAt_id η).const_mul lam
    convert h1.exp.const_mul (v0 q.2) using 1
    simp [φ, correctorPhi0_apply, hmem, lam]; ring
  have hψ1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hψ2 : Differentiable ℝ (deriv ψ) :=
    (contDiff_one_deriv_of_two hψ).differentiable (by norm_num)
  have hdw1 : ∀ η, HasDerivAt (fun t ↦ w (t, q.2))
      (lam * φ (η, q.2) * ψ η + φ (η, q.2) * deriv ψ η) η := fun η ↦ by
    have hmul := (hdφ η).mul (hψ1 η).hasDerivAt
    exact hmul
  have hpe_φ := (correctorPhi0_eta_derivs (A := A) hε v0 hq).1
  have hpe2_φ := (correctorPhi0_eta_derivs (A := A) hε v0 hq).2.1
  have hpe : partialEta w q = partialEta φ q * ψ q.1 + φ q * deriv ψ q.1 := by
    rw [partialEta_apply, (hdw1 q.1).deriv, hpe_φ]
  have hpe2 : iteratedPartialEtaTau w 2 0 q =
      iteratedPartialEtaTau φ 2 0 q * ψ q.1 +
        2 * partialEta φ q * deriv ψ q.1 + φ q * deriv (deriv ψ) q.1 := by
    rw [iteratedPartialEtaTau_apply]
    simp only [iteratedDeriv_zero]
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hdeq : deriv (fun t ↦ w (t, q.2)) =
        fun η ↦ lam * φ (η, q.2) * ψ η + φ (η, q.2) * deriv ψ η :=
      funext fun η ↦ (hdw1 η).deriv
    rw [hdeq]
    have h1 := ((hdφ q.1).const_mul lam).mul (hψ1 q.1).hasDerivAt
    have h2 := (hdφ q.1).mul (hψ2 q.1).hasDerivAt
    have hsum := h1.add h2
    have hderiv_sum : deriv (fun η ↦ lam * φ (η, q.2) * ψ η + φ (η, q.2) * deriv ψ η) q.1 =
        (lam * (lam * φ (q.1, q.2)) * ψ q.1 + lam * φ (q.1, q.2) * deriv ψ q.1) +
          (lam * φ (q.1, q.2) * deriv ψ q.1 + φ (q.1, q.2) * deriv (deriv ψ) q.1) := by
      exact hsum.deriv
    rw [hderiv_sum, hpe_φ, hpe2_φ]
    ring
  exact ⟨hpt, hpt2, hpe, hpe2⟩

private lemma mul_eta_derivs_zero_upper (A ε : ℝ) (v0 ψ : ℝ → ℝ) {q : ℝ × ℝ}
    (hq : q.2 ∈ Ioo 0 Real.pi) :
    partialTau (fun p ↦ correctorPhi0 A v0 ε p * ψ p.1) q = 0 ∧
      iteratedPartialEtaTau (fun p ↦ correctorPhi0 A v0 ε p * ψ p.1) 0 2 q = 0 ∧
      partialEta (fun p ↦ correctorPhi0 A v0 ε p * ψ p.1) q = 0 ∧
      iteratedPartialEtaTau (fun p ↦ correctorPhi0 A v0 ε p * ψ p.1) 2 0 q = 0 := by
  set w : ℝ × ℝ → ℝ := fun p ↦ correctorPhi0 A v0 ε p * ψ p.1
  have hzero_tau : ∀ η, (fun τ ↦ w (η, τ)) =ᶠ[𝓝 q.2] (0 : ℝ → ℝ) := fun η ↦ by
    filter_upwards [isOpen_Ioo.mem_nhds hq] with τ hτ
    have hnot : τ ∉ Icc Real.pi (2 * Real.pi) := fun h ↦ by linarith [h.1, hτ.2]
    simp only [w, correctorPhi0_apply, hnot, ite_false, zero_mul, Pi.zero_apply]
  have hzero_eta : (fun η ↦ w (η, q.2)) = 0 := by
    ext η
    have hnot : q.2 ∉ Icc Real.pi (2 * Real.pi) := fun h ↦ by linarith [h.1, hq.2]
    simp only [w, correctorPhi0_apply, hnot, ite_false, zero_mul, Pi.zero_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialTau_apply, (hzero_tau q.1).deriv_eq]
    exact deriv_const q.2 (0 : ℝ)
  · rw [iteratedPartialEtaTau_apply, iteratedDeriv_zero, (hzero_tau q.1).iteratedDeriv_eq 2,
      iteratedDeriv_const_zero]
  · rw [partialEta_apply, hzero_eta]
    exact deriv_const q.1 (0 : ℝ)
  · rw [iteratedPartialEtaTau_apply]
    simp only [iteratedDeriv_zero]
    rw [hzero_eta, iteratedDeriv_const_zero]

private lemma eLpNorm_add_bound_sqrt {μ : Measure (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    {fs : Fin 6 → (ℝ × ℝ → ℝ)} {cs : Fin 6 → ℝ} {ε : ℝ}
    (hg : AEStronglyMeasurable g μ) (hcs : ∀ i, 0 ≤ cs i)
    (hpt : ∀ᵐ q ∂μ, |g q| ≤ ∑ i : Fin 6, cs i * |fs i q|)
    {κs : Fin 6 → ℝ} (hκs : ∀ i, 0 ≤ κs i)
    (hfs : ∀ i, eLpNorm (fs i) 2 μ ≤ ENNReal.ofReal (κs i * Real.sqrt ε)) :
    eLpNorm g 2 μ ≤ ENNReal.ofReal ((∑ i : Fin 6, cs i * κs i) * Real.sqrt ε) := by
  have h1 : eLpNorm g 2 μ ≤ eLpNorm (fun q ↦ ∑ i : Fin 6, cs i * |fs i q|) 2 μ := by
    refine eLpNorm_mono_ae hg ?_
    filter_upwards [hpt] with q hq
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hcs i) (abs_nonneg _))]
    exact hq
  have h2 : eLpNorm (fun q ↦ ∑ i : Fin 6, cs i * |fs i q|) 2 μ ≤
      ∑ i : Fin 6, eLpNorm (fun q ↦ cs i * |fs i q|) 2 μ := by
    have hfun : (fun q ↦ ∑ i : Fin 6, cs i * |fs i q|) =
        ∑ i : Fin 6, (fun q ↦ cs i * |fs i q|) := by ext q; simp
    rw [hfun]
    exact eLpNorm_sum_le (f := fun i q ↦ cs i * |fs i q|) (s := Finset.univ) (p := 2) (by norm_num)
  calc
    eLpNorm g 2 μ ≤ ∑ i : Fin 6, eLpNorm (fun q ↦ cs i * |fs i q|) 2 μ := h1.trans h2
    _ ≤ ∑ i : Fin 6, ENNReal.ofReal (cs i * κs i * Real.sqrt ε) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsmul : eLpNorm (fun q ↦ cs i * |fs i q|) 2 μ =
          ENNReal.ofReal (cs i) * eLpNorm (fun q ↦ |fs i q|) 2 μ := by
        change eLpNorm (cs i • fun q ↦ |fs i q|) 2 μ = _
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (hcs i)]
      have habs : eLpNorm (fun q ↦ |fs i q|) 2 μ ≤ eLpNorm (fs i) 2 μ := by
        by_cases hm : AEStronglyMeasurable (fs i) μ
        · have hm' : AEStronglyMeasurable (fun q ↦ |fs i q|) μ := by
            simpa [Real.norm_eq_abs] using hm.norm
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm',
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm]
          simp [Real.eNorm_eq_ofReal_abs]
        · rw [eLpNorm_of_not_aestronglyMeasurable hm]
          exact le_top
      rw [hsmul]
      refine (mul_le_mul_of_nonneg_left (habs.trans (hfs i)) zero_le).trans ?_
      rw [← ENNReal.ofReal_mul (hcs i), mul_assoc]
    _ = ENNReal.ofReal ((∑ i : Fin 6, cs i * κs i) * Real.sqrt ε) := by
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun i _ ↦ mul_nonneg (mul_nonneg (hcs i) (hκs i)) (Real.sqrt_nonneg ε)),
        ← Finset.sum_mul]

/-! ### Appendix Lemma Bounds (`Appendix.tex:255-275`) -/

/-- First bound of the Appendix Lemma (`Appendix.tex:265`), holding for all `R > 0`:
`‖(cosh R - cosh(R - η)) ∂_η φ⁰‖_{L²(D)} ≤ κ √ε`. -/
theorem corrector_cosh_diff_partialEta_L2 {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    {f : E2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ κ > 0, ∀ ε ∈ Ioc 0 1,
      eLpNorm (fun q ↦ (Real.cosh R - Real.cosh (R - q.1)) *
          partialEta (correctorPhi0 (a * Real.cosh R)
            (boundaryTrace (a * Real.cosh R) (a * Real.sinh R) f) ε) q)
        2 (volume.restrict (coordDomain R)) ≤ ENNReal.ofReal (κ * Real.sqrt ε) := by
  set A := a * Real.cosh R
  set B := a * Real.sinh R
  have hA : 0 < A := mul_pos ha (Real.cosh_pos R)
  have hv0 : ContDiffOn ℝ (⊤ : ℕ∞) (boundaryTrace A B f) (Ioo Real.pi (2 * Real.pi)) :=
    (contDiff_boundaryTrace_ext hf).contDiffOn.congr fun τ hτ ↦
      boundaryTrace_eq_boundaryTraceCS hA f ⟨hτ.1.le, hτ.2.le⟩
  obtain ⟨κ₀, hκ₀, coeffs, hmem, hest⟩ := corrector_estimate hA hR hv0 0 1 1 0
  obtain ⟨C₀, hC₀_nn, hC₀⟩ :=
    isCorrectorCoeff_bddOn_Ioo (M := 0) hA hf (Or.inl (by omega)) (hmem 0)
  have hsh_pos : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR
  refine ⟨Real.sinh R * κ₀ * (C₀ + 1), by positivity, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  let g : ℝ × ℝ → ℝ := fun q ↦ (Real.cosh R - Real.cosh (R - q.1)) *
    partialEta (correctorPhi0 A (boundaryTrace A B f) ε) q
  let h : ℝ × ℝ → ℝ := fun q ↦ (Real.sin q.2) ^ (-((0 : ℕ) : ℤ)) * (q.1 / ε) ^ 1 *
    iteratedPartialEtaTau (correctorPhi0 A (boundaryTrace A B f) ε) 1 0 q
  have hg_zero : ∀ q ∈ Ioo 0 R ×ˢ Ioo 0 Real.pi, g q = 0 := fun q hq ↦ by
    have hpe : partialEta (correctorPhi0 A (boundaryTrace A B f) ε) q = 0 := by
      rw [← iteratedPartialEtaTau_one_zero]
      exact iteratedPartialEtaTau_correctorPhi0_eq_zero A _ ε 1 0 hq.2
    simp [g, hpe]
  have hg_cont : ContinuousOn g (coordDomainLower R) := by
    have hpe_cont : ContinuousOn (partialEta (correctorPhi0 A (boundaryTrace A B f) ε))
        (coordDomainLower R) := by
      have heq : partialEta (correctorPhi0 A (boundaryTrace A B f) ε) =
          iteratedPartialEtaTau (correctorPhi0 A (boundaryTrace A B f) ε) 1 0 := by
        ext q; exact (iteratedPartialEtaTau_one_zero _ q).symm
      rw [heq]
      exact continuousOn_iteratedPartialEtaTau_correctorPhi0 hv0 hε_pos 1 0
    exact ((continuous_const.sub (Real.continuous_cosh.comp
      (continuous_const.sub continuous_fst))).continuousOn).mul hpe_cont
  have hg_meas : AEStronglyMeasurable g (volume.restrict (coordDomain R)) :=
    aestronglyMeasurable_of_coordDomain hg_zero hg_cont
  have hmono : eLpNorm g 2 (volume.restrict (coordDomain R)) ≤
      eLpNorm ((Real.sinh R * ε) • h) 2 (volume.restrict (coordDomain R)) := by
    refine eLpNorm_mono_ae hg_meas ?_
    filter_upwards [ae_restrict_mem
      (by rw [coordDomain_def]; exact measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    rw [coordDomain_def] at hq
    simp only [g, h, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Nat.cast_zero, neg_zero,
      zpow_zero, one_mul, pow_one, iteratedPartialEtaTau_one_zero]
    rw [abs_mul, abs_mul, abs_of_pos (mul_pos hsh_pos hε_pos), abs_mul,
      abs_of_pos (div_pos hq.1.1 hε_pos)]
    have hcancel : Real.sinh R * ε * (q.1 / ε) = Real.sinh R * q.1 := by
      field_simp [hε_pos.ne']
    rw [← mul_assoc, hcancel]
    exact mul_le_mul_of_nonneg_right (abs_cosh_sub_cosh_le hq.1.1 hq.1.2) (abs_nonneg _)
  have hbase : eLpNorm h 2 (volume.restrict (coordDomain R)) ≤
      ENNReal.ofReal (κ₀ * (C₀ + 1) * ε ^ (invExp 2 - (1 : ℝ))) := by
    have h0 := hest hε_pos (p := 2) (by norm_num) (M := C₀ + 1) (by linarith) fun k τ hτ ↦ by
      fin_cases k
      change |coeffs 0 τ| ≤ C₀ + 1
      linarith [hC₀ τ hτ]
    simpa [h] using h0
  calc
    eLpNorm g 2 (volume.restrict (coordDomain R))
        ≤ eLpNorm ((Real.sinh R * ε) • h) 2 (volume.restrict (coordDomain R)) := hmono
    _ = ENNReal.ofReal (Real.sinh R * ε) * eLpNorm h 2 (volume.restrict (coordDomain R)) := by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (mul_pos hsh_pos hε_pos).le]
    _ ≤ ENNReal.ofReal (Real.sinh R * ε) *
          ENNReal.ofReal (κ₀ * (C₀ + 1) * ε ^ (invExp 2 - (1 : ℝ))) :=
      mul_le_mul_of_nonneg_left hbase zero_le
    _ = ENNReal.ofReal (Real.sinh R * κ₀ * (C₀ + 1) * Real.sqrt ε) := by
      rw [← ENNReal.ofReal_mul (mul_pos hsh_pos hε_pos).le, invExp_two]
      congr 1
      calc
        Real.sinh R * ε * (κ₀ * (C₀ + 1) * ε ^ ((2 : ℝ)⁻¹ - (1 : ℝ)))
            = Real.sinh R * κ₀ * (C₀ + 1) * (ε * ε ^ ((2 : ℝ)⁻¹ - (1 : ℝ))) := by ring
        _ = Real.sinh R * κ₀ * (C₀ + 1) * Real.sqrt ε := by rw [mul_rpow_inv_two_sub_one hε_pos]

/-- Second bound of the Appendix Lemma (`Appendix.tex:268`):
`‖∂_τ φ⁰‖_{L²(D)} ≤ κ √ε`. -/
theorem corrector_partialTau_L2 {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    {f : E2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcomp : SatisfiesCompatibility (a * Real.cosh R) 2 f) :
    ∃ κ > 0, ∀ ε ∈ Ioc 0 1,
      eLpNorm (fun q ↦ partialTau (correctorPhi0 (a * Real.cosh R)
          (boundaryTrace (a * Real.cosh R) (a * Real.sinh R) f) ε) q)
        2 (volume.restrict (coordDomain R)) ≤ ENNReal.ofReal (κ * Real.sqrt ε) := by
  have hA : 0 < a * Real.cosh R := mul_pos ha (Real.cosh_pos R)
  obtain ⟨κ, hκ, hest⟩ := corrector_estimate_of_compat hA hR hf hcomp 0 0 0 1 (Or.inr (by omega))
  refine ⟨κ, hκ, fun ε hε ↦ ?_⟩
  have h := hest hε.1 (p := 2) (by norm_num)
  simpa [iteratedPartialEtaTau_zero_one, Real.sqrt_eq_rpow] using h

/-! ### Elliptic and Polar Cut-off Corrector Operator `L²` Residual Bounds -/

private lemma ellipticTransformedOp_mul_eta_L2 {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    {f : E2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcomp : SatisfiesCompatibility (a * Real.cosh R) 2 f)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ∃ κ > 0, ∀ ε ∈ Ioc 0 1,
      eLpNorm (ellipticTransformedOp a R ε
          (fun q ↦ correctorPhi0 (a * Real.cosh R)
            (boundaryTrace (a * Real.cosh R) (a * Real.sinh R) f) ε q * ψ q.1))
        2 (volume.restrict (coordDomainStrip R)) ≤ ENNReal.ofReal (κ * Real.sqrt ε) := by
  set A := a * Real.cosh R
  set B := a * Real.sinh R
  set v0 := boundaryTrace A B f
  have hA : 0 < A := mul_pos ha (Real.cosh_pos R)
  have hB : 0 < B := mul_pos ha (Real.sinh_pos_iff.mpr hR)
  have hv0 : ContDiffOn ℝ (⊤ : ℕ∞) v0 (Ioo Real.pi (2 * Real.pi)) :=
    (contDiff_boundaryTrace_ext hf).contDiffOn.congr fun τ hτ ↦
      boundaryTrace_eq_boundaryTraceCS hA f ⟨hτ.1.le, hτ.2.le⟩
  obtain ⟨Cψ, hCψ_nn, hCψ⟩ := contDiff_two_bounds_Icc (R := R) hψ
  obtain ⟨κA, hκA, hEstA⟩ := eLpNorm_iteratedPartialEtaTau_L2_of_compat (B := B) hA hR hf hcomp
    1 1 0 (Or.inl (by omega))
  obtain ⟨κB, hκB, hEstB⟩ := eLpNorm_iteratedPartialEtaTau_L2_of_compat (B := B) hA hR hf hcomp
    0 1 0 (Or.inl (by omega))
  obtain ⟨κC, hκC, hEstC⟩ := eLpNorm_iteratedPartialEtaTau_L2_of_compat (B := B) hA hR hf hcomp
    0 0 0 (Or.inl (by omega))
  obtain ⟨κE, hκE, hEstE⟩ := eLpNorm_iteratedPartialEtaTau_L2_of_compat (B := B) hA hR hf hcomp
    0 0 2 (Or.inr (by omega))
  obtain ⟨κF, hκF, hEstF⟩ := eLpNorm_iteratedPartialEtaTau_L2_of_compat (B := B) hA hR hf hcomp
    0 0 1 (Or.inr (by omega))
  set Hmin : ℝ := (a * Real.sinh (R / 4)) ^ 2
  have hHmin : 0 < Hmin := sq_pos_of_pos (mul_pos ha (Real.sinh_pos_iff.mpr (by linarith)))
  let cs : Fin 6 → ℝ :=
    ![Hmin⁻¹ * (a * Real.sinh R * Cψ), Hmin⁻¹ * (2 * Cψ), Hmin⁻¹ * Cψ,
      Hmin⁻¹ * (A * Cψ), Hmin⁻¹ * Cψ, Hmin⁻¹ * (B * Cψ)]
  let κs : Fin 6 → ℝ := ![κA, κB, κC, κC, κE, κF]
  have hcs_nn : ∀ i, 0 ≤ cs i := fun i ↦ by fin_cases i <;> dsimp [cs] <;> positivity
  have hκs_nn : ∀ i, 0 ≤ κs i := fun i ↦ by fin_cases i <;> dsimp [κs] <;> positivity
  have hsum_nn : 0 ≤ ∑ i : Fin 6, cs i * κs i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hcs_nn i) (hκs_nn i)
  refine ⟨(∑ i : Fin 6, cs i * κs i) + 1, by linarith, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_le1 : ε ≤ 1 := hε.2
  set φ := correctorPhi0 A v0 ε
  set w : ℝ × ℝ → ℝ := fun q ↦ φ q * ψ q.1
  set g := ellipticTransformedOp a R ε w
  have hstrip_eq : coordDomainStrip R = coordDomain (3 * R / 4) := rfl
  have hstrip_sub : coordDomainStrip R ⊆ coordDomain R := fun q hq ↦ by
    rw [coordDomainStrip_def] at hq; rw [coordDomain_def]
    exact ⟨⟨hq.1.1, by linarith [hq.1.2, hR]⟩, hq.2⟩
  have hg_zero : ∀ q ∈ Ioo 0 (3 * R / 4) ×ˢ Ioo 0 Real.pi, g q = 0 := fun q hq ↦ by
    have hd := mul_eta_derivs_zero_upper A ε v0 ψ hq.2
    simp [g, w, φ, ellipticTransformedOp_apply, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
  have hd1_ψ : Continuous (deriv ψ) := (contDiff_one_deriv_of_two hψ).continuous
  have hd2_ψ : Continuous (deriv (deriv ψ)) :=
    (contDiff_one_iff_deriv.mp (contDiff_one_deriv_of_two hψ)).2
  have hg_eq_low : ∀ q ∈ coordDomainLower (3 * R / 4),
      g q = (1 / ellipticJacobian a R q) *
        (a * (Real.cosh (R - q.1) - Real.cosh R) * Real.sin q.2 * partialEta φ q * ψ q.1 -
          2 * ε * partialEta φ q * deriv ψ q.1 -
          ε * φ q * deriv (deriv ψ) q.1 +
          a * Real.cosh (R - q.1) * Real.sin q.2 * φ q * deriv ψ q.1 -
          ε * iteratedPartialEtaTau φ 0 2 q * ψ q.1 -
          a * Real.sinh (R - q.1) * Real.cos q.2 * partialTau φ q * ψ q.1) := fun q hq ↦ by
    have hd := mul_eta_derivs_of_correctorPhi0 (A := A) hε_pos v0 hψ hq.2
    have hpde := (correctorPhi0_eta_derivs (A := A) hε_pos v0 hq.2).2.2
    simp only [g, ellipticTransformedOp_apply]
    congr 1
    change -ε * (iteratedPartialEtaTau (fun p ↦ φ p * ψ p.1) 2 0 q +
        iteratedPartialEtaTau (fun p ↦ φ p * ψ p.1) 0 2 q) +
      a * Real.cosh (R - q.1) * Real.sin q.2 * partialEta (fun p ↦ φ p * ψ p.1) q -
      a * Real.sinh (R - q.1) * Real.cos q.2 * partialTau (fun p ↦ φ p * ψ p.1) q = _
    rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
    linear_combination ψ q.1 * hpde
  have hg_cont : ContinuousOn g (coordDomainLower (3 * R / 4)) := by
    have hH_cont : Continuous (ellipticJacobian a R) := by
      have hfun : ellipticJacobian a R = fun p : ℝ × ℝ ↦
          (a * Real.sinh (R - p.1) * Real.cos p.2) ^ 2 +
            (a * Real.cosh (R - p.1) * Real.sin p.2) ^ 2 := funext (ellipticJacobian_apply a R)
      rw [hfun]
      exact (((continuous_const.mul (Real.continuous_sinh.comp
          (continuous_const.sub continuous_fst))).mul
        (Real.continuous_cos.comp continuous_snd)).pow 2).add
        (((continuous_const.mul (Real.continuous_cosh.comp
            (continuous_const.sub continuous_fst))).mul
          (Real.continuous_sin.comp continuous_snd)).pow 2)
    have hinvH : ContinuousOn (fun q ↦ 1 / ellipticJacobian a R q) (coordDomainLower (3 * R / 4)) :=
      continuousOn_const.div hH_cont.continuousOn fun q hq ↦
        (ellipticJacobian_pos ha (by linarith [hq.1.2, hR])).ne'
    have hφ0 : ContinuousOn φ (coordDomainLower (3 * R / 4)) := by
      have heq : φ = iteratedPartialEtaTau φ 0 0 := by
        ext q; exact (iteratedPartialEtaTau_zero_zero _ q).symm
      rw [heq]; exact continuousOn_iteratedPartialEtaTau_correctorPhi0 hv0 hε_pos 0 0
    have hφe : ContinuousOn (partialEta φ) (coordDomainLower (3 * R / 4)) := by
      have heq : partialEta φ = iteratedPartialEtaTau φ 1 0 := by
        ext q; exact (iteratedPartialEtaTau_one_zero _ q).symm
      rw [heq]; exact continuousOn_iteratedPartialEtaTau_correctorPhi0 hv0 hε_pos 1 0
    have hφt : ContinuousOn (partialTau φ) (coordDomainLower (3 * R / 4)) := by
      have heq : partialTau φ = iteratedPartialEtaTau φ 0 1 := by
        ext q; exact (iteratedPartialEtaTau_zero_one _ q).symm
      rw [heq]; exact continuousOn_iteratedPartialEtaTau_correctorPhi0 hv0 hε_pos 0 1
    have hφt2 : ContinuousOn (iteratedPartialEtaTau φ 0 2) (coordDomainLower (3 * R / 4)) :=
      continuousOn_iteratedPartialEtaTau_correctorPhi0 hv0 hε_pos 0 2
    have hc_ch : Continuous (fun q : ℝ × ℝ ↦ Real.cosh (R - q.1)) :=
      Real.continuous_cosh.comp (continuous_const.sub continuous_fst)
    have hc_sh : Continuous (fun q : ℝ × ℝ ↦ Real.sinh (R - q.1)) :=
      Real.continuous_sinh.comp (continuous_const.sub continuous_fst)
    have hnum : ContinuousOn (fun q ↦
        a * (Real.cosh (R - q.1) - Real.cosh R) * Real.sin q.2 * partialEta φ q * ψ q.1 -
          2 * ε * partialEta φ q * deriv ψ q.1 -
          ε * φ q * deriv (deriv ψ) q.1 +
          a * Real.cosh (R - q.1) * Real.sin q.2 * φ q * deriv ψ q.1 -
          ε * iteratedPartialEtaTau φ 0 2 q * ψ q.1 -
          a * Real.sinh (R - q.1) * Real.cos q.2 * partialTau φ q * ψ q.1)
        (coordDomainLower (3 * R / 4)) := by
      refine ((((((((continuousOn_const.mul (hc_ch.sub continuous_const).continuousOn).mul
        (Real.continuous_sin.comp continuous_snd).continuousOn).mul hφe).mul
        (hψ.continuous.comp continuous_fst).continuousOn).sub
        ((continuousOn_const.mul hφe).mul (hd1_ψ.comp continuous_fst).continuousOn)).sub
        ((continuousOn_const.mul hφ0).mul (hd2_ψ.comp continuous_fst).continuousOn)).add
        ((((continuousOn_const.mul hc_ch.continuousOn).mul
          (Real.continuous_sin.comp continuous_snd).continuousOn).mul hφ0).mul
          (hd1_ψ.comp continuous_fst).continuousOn)).sub
        ((continuousOn_const.mul hφt2).mul (hψ.continuous.comp continuous_fst).continuousOn)).sub
        ((((continuousOn_const.mul hc_sh.continuousOn).mul
          (Real.continuous_cos.comp continuous_snd).continuousOn).mul hφt).mul
          (hψ.continuous.comp continuous_fst).continuousOn)
    exact (hinvH.mul hnum).congr hg_eq_low
  have hg_meas : AEStronglyMeasurable g (volume.restrict (coordDomainStrip R)) := by
    rw [hstrip_eq]
    exact aestronglyMeasurable_of_coordDomain hg_zero hg_cont
  let fs : Fin 6 → (ℝ × ℝ → ℝ) :=
    ![fun q ↦ ε * ((q.1 / ε) ^ 1 * iteratedPartialEtaTau φ 1 0 q),
      fun q ↦ ε * ((q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 1 0 q),
      fun q ↦ ε * ((q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 0 q),
      fun q ↦ (q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 0 q,
      fun q ↦ ε * ((q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 2 q),
      fun q ↦ (q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 1 q]
  have hpt_ae : ∀ᵐ q ∂volume.restrict (coordDomainStrip R),
      |g q| ≤ ∑ i : Fin 6, cs i * |fs i q| := by
    rw [hstrip_eq, volume_restrict_coordDomain_eq, ae_add_measure_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
      rw [hg_zero q hq, abs_zero]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hcs_nn i) (abs_nonneg _)
    · filter_upwards [ae_restrict_mem
        (by rw [coordDomainLower_def]; exact measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
      rw [hg_eq_low q hq, abs_mul]
      have hH_ge : Hmin ≤ ellipticJacobian a R q := ellipticJacobian_ge_on_strip hR hq.1.2.le
      have hinv_le : |1 / ellipticJacobian a R q| ≤ Hmin⁻¹ := by
        rw [one_div, abs_inv, abs_of_pos (hHmin.trans_le hH_ge)]
        exact inv_anti₀ hHmin hH_ge
      have hψb := hCψ q.1 ⟨hq.1.1.le, by linarith [hq.1.2, hR]⟩
      have hch_diff : |Real.cosh (R - q.1) - Real.cosh R| ≤ Real.sinh R * q.1 := by
        rw [abs_sub_comm]; exact abs_cosh_sub_cosh_le hq.1.1 (by linarith [hq.1.2, hR])
      have hch_le : |Real.cosh (R - q.1)| ≤ Real.cosh R := by
        rw [abs_of_pos (Real.cosh_pos _), Real.cosh_le_cosh,
          abs_of_pos (by linarith [hq.1.2, hR]), abs_of_pos hR]
        linarith [hq.1.1]
      have hsh_le : |Real.sinh (R - q.1)| ≤ Real.sinh R := by
        rw [abs_of_pos (Real.sinh_pos_iff.mpr (by linarith [hq.1.2, hR]))]
        exact Real.sinh_strictMono.monotone (by linarith [hq.1.1])
      have hsin1 : |Real.sin q.2| ≤ 1 := Real.abs_sin_le_one q.2
      have hcos1 : |Real.cos q.2| ≤ 1 := Real.abs_cos_le_one q.2
      have hψ0 : |ψ q.1| ≤ Cψ := hψb.1
      have hψ1 : |deriv ψ q.1| ≤ Cψ := hψb.2.1
      have hψ2 : |deriv (deriv ψ) q.1| ≤ Cψ := hψb.2.2
      have h1 : |a * (Real.cosh (R - q.1) - Real.cosh R) * Real.sin q.2 *
          partialEta φ q * ψ q.1| ≤ (a * Real.sinh R * Cψ) * |fs 0 q| := by
        have hfs0 : fs 0 q = ε * ((q.1 / ε) ^ 1 * iteratedPartialEtaTau φ 1 0 q) := rfl
        rw [hfs0, pow_one, iteratedPartialEtaTau_one_zero]
        have hq1 : ε * (q.1 / ε) = q.1 := mul_div_cancel₀ q.1 hε_pos.ne'
        rw [← mul_assoc, hq1]
        have hshR : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR
        have hq1_pos : 0 < q.1 := hq.1.1
        simp only [abs_mul, abs_of_pos ha, abs_of_pos hq1_pos]
        calc
          a * |Real.cosh (R - q.1) - Real.cosh R| * |Real.sin q.2| * |partialEta φ q| * |ψ q.1|
              ≤ a * (Real.sinh R * q.1) * 1 * |partialEta φ q| * Cψ := by gcongr
          _ = a * Real.sinh R * Cψ * (q.1 * |partialEta φ q|) := by ring
      have h2 : |2 * ε * partialEta φ q * deriv ψ q.1| ≤ (2 * Cψ) * |fs 1 q| := by
        have hfs1 : fs 1 q = ε * ((q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 1 0 q) := rfl
        rw [hfs1, pow_zero, one_mul, iteratedPartialEtaTau_one_zero]
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hε_pos]
        calc
          2 * ε * |partialEta φ q| * |deriv ψ q.1|
              ≤ 2 * ε * |partialEta φ q| * Cψ := by gcongr
          _ = 2 * Cψ * (ε * |partialEta φ q|) := by ring
      have h3 : |ε * φ q * deriv (deriv ψ) q.1| ≤ Cψ * |fs 2 q| := by
        have hfs2 : fs 2 q = ε * ((q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 0 q) := rfl
        rw [hfs2, pow_zero, one_mul, iteratedPartialEtaTau_zero_zero]
        simp only [abs_mul, abs_of_pos hε_pos]
        calc
          ε * |φ q| * |deriv (deriv ψ) q.1| ≤ ε * |φ q| * Cψ := by gcongr
          _ = Cψ * (ε * |φ q|) := by ring
      have h4 : |a * Real.cosh (R - q.1) * Real.sin q.2 * φ q * deriv ψ q.1| ≤
          (A * Cψ) * |fs 3 q| := by
        have hfs3 : fs 3 q = (q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 0 q := rfl
        rw [hfs3, pow_zero, one_mul, iteratedPartialEtaTau_zero_zero]
        simp only [abs_mul, abs_of_pos ha]
        calc
          a * |Real.cosh (R - q.1)| * |Real.sin q.2| * |φ q| * |deriv ψ q.1|
              ≤ a * Real.cosh R * 1 * |φ q| * Cψ := by gcongr
          _ = A * Cψ * |φ q| := by dsimp only [A]; ring
      have h5 : |ε * iteratedPartialEtaTau φ 0 2 q * ψ q.1| ≤ Cψ * |fs 4 q| := by
        have hfs4 : fs 4 q = ε * ((q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 2 q) := rfl
        rw [hfs4, pow_zero, one_mul]
        simp only [abs_mul, abs_of_pos hε_pos]
        calc
          ε * |iteratedPartialEtaTau φ 0 2 q| * |ψ q.1|
              ≤ ε * |iteratedPartialEtaTau φ 0 2 q| * Cψ := by gcongr
          _ = Cψ * (ε * |iteratedPartialEtaTau φ 0 2 q|) := by ring
      have h6 : |a * Real.sinh (R - q.1) * Real.cos q.2 * partialTau φ q * ψ q.1| ≤
          (B * Cψ) * |fs 5 q| := by
        have hfs5 : fs 5 q = (q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 1 q := rfl
        rw [hfs5, pow_zero, one_mul, iteratedPartialEtaTau_zero_one]
        simp only [abs_mul, abs_of_pos ha]
        calc
          a * |Real.sinh (R - q.1)| * |Real.cos q.2| * |partialTau φ q| * |ψ q.1|
              ≤ a * Real.sinh R * 1 * |partialTau φ q| * Cψ := by gcongr
          _ = B * Cψ * |partialTau φ q| := by dsimp only [B]; ring
      have hnum_le :
          |a * (Real.cosh (R - q.1) - Real.cosh R) * Real.sin q.2 * partialEta φ q * ψ q.1 -
            2 * ε * partialEta φ q * deriv ψ q.1 -
            ε * φ q * deriv (deriv ψ) q.1 +
            a * Real.cosh (R - q.1) * Real.sin q.2 * φ q * deriv ψ q.1 -
            ε * iteratedPartialEtaTau φ 0 2 q * ψ q.1 -
            a * Real.sinh (R - q.1) * Real.cos q.2 * partialTau φ q * ψ q.1| ≤
          (a * Real.sinh R * Cψ) * |fs 0 q| + (2 * Cψ) * |fs 1 q| + Cψ * |fs 2 q| +
            (A * Cψ) * |fs 3 q| + Cψ * |fs 4 q| + (B * Cψ) * |fs 5 q| := by
        have htri := abs_sub_le
          (a * (Real.cosh (R - q.1) - Real.cosh R) * Real.sin q.2 * partialEta φ q * ψ q.1 -
            2 * ε * partialEta φ q * deriv ψ q.1 -
            ε * φ q * deriv (deriv ψ) q.1 +
            a * Real.cosh (R - q.1) * Real.sin q.2 * φ q * deriv ψ q.1 -
            ε * iteratedPartialEtaTau φ 0 2 q * ψ q.1) 0
          (a * Real.sinh (R - q.1) * Real.cos q.2 * partialTau φ q * ψ q.1)
        have ht5 := abs_sub_le
          (a * (Real.cosh (R - q.1) - Real.cosh R) * Real.sin q.2 * partialEta φ q * ψ q.1 -
            2 * ε * partialEta φ q * deriv ψ q.1 -
            ε * φ q * deriv (deriv ψ) q.1 +
            a * Real.cosh (R - q.1) * Real.sin q.2 * φ q * deriv ψ q.1) 0
          (ε * iteratedPartialEtaTau φ 0 2 q * ψ q.1)
        have ht4 := abs_add_le
          (a * (Real.cosh (R - q.1) - Real.cosh R) * Real.sin q.2 * partialEta φ q * ψ q.1 -
            2 * ε * partialEta φ q * deriv ψ q.1 -
            ε * φ q * deriv (deriv ψ) q.1)
          (a * Real.cosh (R - q.1) * Real.sin q.2 * φ q * deriv ψ q.1)
        have ht3 := abs_sub_le
          (a * (Real.cosh (R - q.1) - Real.cosh R) * Real.sin q.2 * partialEta φ q * ψ q.1 -
            2 * ε * partialEta φ q * deriv ψ q.1) 0
          (ε * φ q * deriv (deriv ψ) q.1)
        have ht2 := abs_sub_le
          (a * (Real.cosh (R - q.1) - Real.cosh R) * Real.sin q.2 * partialEta φ q * ψ q.1) 0
          (2 * ε * partialEta φ q * deriv ψ q.1)
        simp only [sub_zero, zero_sub, abs_neg] at htri ht5 ht3 ht2
        linarith
      calc
        |1 / ellipticJacobian a R q| * _
            ≤ Hmin⁻¹ *
              ((a * Real.sinh R * Cψ) * |fs 0 q| + (2 * Cψ) * |fs 1 q| + Cψ * |fs 2 q| +
                (A * Cψ) * |fs 3 q| + Cψ * |fs 4 q| + (B * Cψ) * |fs 5 q|) :=
          mul_le_mul hinv_le hnum_le (abs_nonneg _) (inv_nonneg.mpr hHmin.le)
        _ = ∑ i : Fin 6, cs i * |fs i q| := by
          rw [Fin.sum_univ_six]
          change _ = Hmin⁻¹ * (a * Real.sinh R * Cψ) * |fs 0 q| +
            Hmin⁻¹ * (2 * Cψ) * |fs 1 q| + Hmin⁻¹ * Cψ * |fs 2 q| +
            Hmin⁻¹ * (A * Cψ) * |fs 3 q| + Hmin⁻¹ * Cψ * |fs 4 q| +
            Hmin⁻¹ * (B * Cψ) * |fs 5 q|
          ring
  have hsqrt1 := mul_rpow_inv_two_sub_one hε_pos
  have hsqrt0 : ε ^ ((2 : ℝ)⁻¹ - (0 : ℝ)) = Real.sqrt ε := by
    rw [sub_zero, Real.sqrt_eq_rpow, one_div]
  have hfs_bd : ∀ i : Fin 6,
      eLpNorm (fs i) 2 (volume.restrict (coordDomainStrip R)) ≤
        ENNReal.ofReal (κs i * Real.sqrt ε) := fun i ↦ by
    have hsub : ∀ f0 : ℝ × ℝ → ℝ,
        eLpNorm f0 2 (volume.restrict (coordDomainStrip R)) ≤
          eLpNorm f0 2 (volume.restrict (coordDomain R)) := fun f0 ↦
      eLpNorm_mono_measure f0 (Measure.restrict_mono hstrip_sub le_rfl)
    fin_cases i
    · change eLpNorm (ε • fun q ↦ (q.1 / ε) ^ 1 * iteratedPartialEtaTau φ 1 0 q) 2 _ ≤
        ENNReal.ofReal (κA * Real.sqrt ε)
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hε_pos.le]
      refine (mul_le_mul_of_nonneg_left ((hsub _).trans (hEstA hε_pos)) zero_le).trans ?_
      rw [← ENNReal.ofReal_mul hε_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmul : ε * (κA * ε ^ ((2 : ℝ)⁻¹ - (1 : ℝ))) = κA * Real.sqrt ε := by
        calc ε * (κA * ε ^ ((2 : ℝ)⁻¹ - (1 : ℝ))) = κA * (ε * ε ^ ((2 : ℝ)⁻¹ - (1 : ℝ))) := by ring
          _ = κA * Real.sqrt ε := by rw [hsqrt1]
      linarith
    · change eLpNorm (ε • fun q ↦ (q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 1 0 q) 2 _ ≤
        ENNReal.ofReal (κB * Real.sqrt ε)
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hε_pos.le]
      refine (mul_le_mul_of_nonneg_left ((hsub _).trans (hEstB hε_pos)) zero_le).trans ?_
      rw [← ENNReal.ofReal_mul hε_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmul : ε * (κB * ε ^ ((2 : ℝ)⁻¹ - (1 : ℝ))) = κB * Real.sqrt ε := by
        calc ε * (κB * ε ^ ((2 : ℝ)⁻¹ - (1 : ℝ))) = κB * (ε * ε ^ ((2 : ℝ)⁻¹ - (1 : ℝ))) := by ring
          _ = κB * Real.sqrt ε := by rw [hsqrt1]
      linarith
    · change eLpNorm (ε • fun q ↦ (q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 0 q) 2 _ ≤
        ENNReal.ofReal (κC * Real.sqrt ε)
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hε_pos.le]
      refine (mul_le_mul_of_nonneg_left ((hsub _).trans (hEstC hε_pos)) zero_le).trans ?_
      rw [← ENNReal.ofReal_mul hε_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Nat.cast_zero, hsqrt0]
      exact mul_le_of_le_one_left (mul_nonneg hκC.le (Real.sqrt_nonneg ε)) hε_le1
    · change eLpNorm (fun q ↦ (q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 0 q) 2 _ ≤
        ENNReal.ofReal (κC * Real.sqrt ε)
      refine (hsub _).trans ((hEstC hε_pos).trans ?_)
      rw [Nat.cast_zero, hsqrt0]
    · change eLpNorm (ε • fun q ↦ (q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 2 q) 2 _ ≤
        ENNReal.ofReal (κE * Real.sqrt ε)
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hε_pos.le]
      refine (mul_le_mul_of_nonneg_left ((hsub _).trans (hEstE hε_pos)) zero_le).trans ?_
      rw [← ENNReal.ofReal_mul hε_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Nat.cast_zero, hsqrt0]
      exact mul_le_of_le_one_left (mul_nonneg hκE.le (Real.sqrt_nonneg ε)) hε_le1
    · change eLpNorm (fun q ↦ (q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 1 q) 2 _ ≤
        ENNReal.ofReal (κF * Real.sqrt ε)
      refine (hsub _).trans ((hEstF hε_pos).trans ?_)
      rw [Nat.cast_zero, hsqrt0]
  refine (eLpNorm_add_bound_sqrt hg_meas hcs_nn hpt_ae hκs_nn hfs_bd).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [Real.sqrt_nonneg ε]

/-- Third bound of the Appendix Lemma (`Appendix.tex:274`):
`‖L_ε (φ⁰ - φ̄⁰)‖_{L²(D_{3R/4})} ≤ κ √ε`. -/
theorem corrector_diff_ellipticOp_L2 {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    {f : E2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcomp : SatisfiesCompatibility (a * Real.cosh R) 2 f)
    {δ : ℝ → ℝ} (hδ : IsCutoff R δ) :
    ∃ κ > 0, ∀ ε ∈ Ioc 0 1,
      eLpNorm (ellipticTransformedOp a R ε
          (fun q ↦ correctorPhi0 (a * Real.cosh R)
              (boundaryTrace (a * Real.cosh R) (a * Real.sinh R) f) ε q -
            cutoffCorrectorPhi0 (a * Real.cosh R)
              (boundaryTrace (a * Real.cosh R) (a * Real.sinh R) f) δ ε q))
        2 (volume.restrict (coordDomainStrip R)) ≤ ENNReal.ofReal (κ * Real.sqrt ε) := by
  obtain ⟨κ, hκ, hbd⟩ := ellipticTransformedOp_mul_eta_L2 ha hR hf hcomp (contDiff_const.sub hδ.1)
  refine ⟨κ, hκ, fun ε hε ↦ ?_⟩
  have hfun : (fun q ↦ correctorPhi0 (a * Real.cosh R)
        (boundaryTrace (a * Real.cosh R) (a * Real.sinh R) f) ε q -
      cutoffCorrectorPhi0 (a * Real.cosh R)
        (boundaryTrace (a * Real.cosh R) (a * Real.sinh R) f) δ ε q) =
      fun q ↦ correctorPhi0 (a * Real.cosh R)
        (boundaryTrace (a * Real.cosh R) (a * Real.sinh R) f) ε q * (1 - δ q.1) := by
    ext q; rw [cutoffCorrectorPhi0_apply]; ring
  rw [hfun]
  exact hbd ε hε

/-- Elliptic cut-off corrector operator `L²(D_{3R/4})` residual bound:
`‖L_ε φ̄⁰‖_{L²(D_{3R/4})} ≤ κ √ε`. -/
theorem cutoffCorrector_ellipticOp_L2 {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    {f : E2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcomp : SatisfiesCompatibility (a * Real.cosh R) 2 f)
    {δ : ℝ → ℝ} (hδ : IsCutoff R δ) :
    ∃ κ > 0, ∀ ε ∈ Ioc 0 1,
      eLpNorm (ellipticTransformedOp a R ε
          (cutoffCorrectorPhi0 (a * Real.cosh R)
            (boundaryTrace (a * Real.cosh R) (a * Real.sinh R) f) δ ε))
        2 (volume.restrict (coordDomainStrip R)) ≤ ENNReal.ofReal (κ * Real.sqrt ε) :=
  ellipticTransformedOp_mul_eta_L2 ha hR hf hcomp hδ.1

/-- Polar cut-off corrector operator `L²(D_{3/4})` residual bound:
`‖P_ε φ̄⁰‖_{L²(D_{3/4})} ≤ κ √ε`. -/
theorem cutoffCorrector_polarOp_L2 {f : E2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcomp : SatisfiesCompatibility 1 2 f) {δ : ℝ → ℝ} (hδ : IsCutoff 1 δ) :
    ∃ κ > 0, ∀ ε ∈ Ioc 0 1,
      eLpNorm (polarTransformedOp ε (cutoffCorrectorPhi0 1 (boundaryTrace 1 1 f) δ ε))
        2 (volume.restrict (coordDomainStrip 1)) ≤ ENNReal.ofReal (κ * Real.sqrt ε) := by
  set v0 := boundaryTrace 1 1 f
  have hv0 : ContDiffOn ℝ (⊤ : ℕ∞) v0 (Ioo Real.pi (2 * Real.pi)) :=
    (contDiff_boundaryTrace_ext hf).contDiffOn.congr fun τ hτ ↦
      boundaryTrace_eq_boundaryTraceCS zero_lt_one f ⟨hτ.1.le, hτ.2.le⟩
  obtain ⟨Cδ, hCδ_nn, hCδ⟩ := contDiff_two_bounds_Icc (R := 1) hδ.1
  obtain ⟨κB, hκB, hEstB⟩ := eLpNorm_iteratedPartialEtaTau_L2_of_compat (A := 1) (B := 1) (R := 1)
    zero_lt_one zero_lt_one hf hcomp 0 1 0 (Or.inl (by omega))
  obtain ⟨κC, hκC, hEstC⟩ := eLpNorm_iteratedPartialEtaTau_L2_of_compat (A := 1) (B := 1) (R := 1)
    zero_lt_one zero_lt_one hf hcomp 0 0 0 (Or.inl (by omega))
  obtain ⟨κE, hκE, hEstE⟩ := eLpNorm_iteratedPartialEtaTau_L2_of_compat (A := 1) (B := 1) (R := 1)
    zero_lt_one zero_lt_one hf hcomp 0 0 2 (Or.inr (by omega))
  obtain ⟨κF, hκF, hEstF⟩ := eLpNorm_iteratedPartialEtaTau_L2_of_compat (A := 1) (B := 1) (R := 1)
    zero_lt_one zero_lt_one hf hcomp 0 0 1 (Or.inr (by omega))
  let cs : Fin 6 → ℝ := ![16 * Cδ, 16 * (3 * Cδ), 16 * (2 * Cδ), 16 * Cδ, 16 * Cδ, 0]
  let κs : Fin 6 → ℝ := ![κE, κB, κC, κC, κF, 0]
  have hcs_nn : ∀ i, 0 ≤ cs i := fun i ↦ by fin_cases i <;> dsimp [cs] <;> positivity
  have hκs_nn : ∀ i, 0 ≤ κs i := fun i ↦ by fin_cases i <;> dsimp [κs] <;> positivity
  have hsum_nn : 0 ≤ ∑ i : Fin 6, cs i * κs i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hcs_nn i) (hκs_nn i)
  refine ⟨(∑ i : Fin 6, cs i * κs i) + 1, by linarith, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_le1 : ε ≤ 1 := hε.2
  set φ := correctorPhi0 1 v0 ε
  set w := cutoffCorrectorPhi0 1 v0 δ ε
  set g := polarTransformedOp ε w
  have hstrip_eq : coordDomainStrip 1 = coordDomain (3 * 1 / 4) := rfl
  have hstrip_sub : coordDomainStrip 1 ⊆ coordDomain 1 := fun q hq ↦ by
    rw [coordDomainStrip_def] at hq; rw [coordDomain_def]
    exact ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, hq.2⟩
  have hg_zero : ∀ q ∈ Ioo 0 (3 * 1 / 4) ×ˢ Ioo 0 Real.pi, g q = 0 := fun q hq ↦ by
    have hd := mul_eta_derivs_zero_upper 1 ε v0 δ hq.2
    have hw_eq : w = fun p ↦ φ p * δ p.1 := funext fun p ↦ cutoffCorrectorPhi0_apply 1 v0 δ ε p
    change polarTransformedOp ε w q = 0
    rw [hw_eq, polarTransformedOp_apply, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
    ring
  have hd1_δ : Continuous (deriv δ) := (contDiff_one_deriv_of_two hδ.1).continuous
  have hd2_δ : Continuous (deriv (deriv δ)) :=
    (contDiff_one_iff_deriv.mp (contDiff_one_deriv_of_two hδ.1)).2
  have hg_eq_low : ∀ q ∈ coordDomainLower (3 * 1 / 4),
      g q = (1 / (1 - q.1) ^ 2) *
        (-ε * iteratedPartialEtaTau φ 0 2 q * δ q.1 +
          ε * ((1 - q.1) * δ q.1 - 2 * (1 - q.1) ^ 2 * deriv δ q.1) * partialEta φ q +
          ε * ((1 - q.1) * deriv δ q.1 - (1 - q.1) ^ 2 * deriv (deriv δ) q.1) * φ q +
          (1 - q.1) ^ 2 * Real.sin q.2 * deriv δ q.1 * φ q -
          (1 - q.1) * Real.cos q.2 * δ q.1 * partialTau φ q) := fun q hq ↦ by
    have hd := mul_eta_derivs_of_correctorPhi0 (A := 1) hε_pos v0 hδ.1 hq.2
    have hpde := (correctorPhi0_eta_derivs (A := 1) hε_pos v0 hq.2).2.2
    have hw_eq : w = fun p ↦ φ p * δ p.1 := funext fun p ↦ cutoffCorrectorPhi0_apply 1 v0 δ ε p
    simp only [g, polarTransformedOp_apply, hw_eq]
    congr 1
    rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
    linear_combination (1 - q.1) ^ 2 * δ q.1 * hpde
  have hg_cont : ContinuousOn g (coordDomainLower (3 * 1 / 4)) := by
    have hinv : ContinuousOn (fun q : ℝ × ℝ ↦ 1 / (1 - q.1) ^ 2) (coordDomainLower (3 * 1 / 4)) :=
      continuousOn_const.div ((continuous_const.sub continuous_fst).pow 2).continuousOn
        fun q hq ↦ pow_ne_zero 2 (by linarith [hq.1.2])
    have hφ0 : ContinuousOn φ (coordDomainLower (3 * 1 / 4)) := by
      have heq : φ = iteratedPartialEtaTau φ 0 0 := by
        ext q; exact (iteratedPartialEtaTau_zero_zero _ q).symm
      rw [heq]; exact continuousOn_iteratedPartialEtaTau_correctorPhi0 hv0 hε_pos 0 0
    have hφe : ContinuousOn (partialEta φ) (coordDomainLower (3 * 1 / 4)) := by
      have heq : partialEta φ = iteratedPartialEtaTau φ 1 0 := by
        ext q; exact (iteratedPartialEtaTau_one_zero _ q).symm
      rw [heq]; exact continuousOn_iteratedPartialEtaTau_correctorPhi0 hv0 hε_pos 1 0
    have hφt : ContinuousOn (partialTau φ) (coordDomainLower (3 * 1 / 4)) := by
      have heq : partialTau φ = iteratedPartialEtaTau φ 0 1 := by
        ext q; exact (iteratedPartialEtaTau_zero_one _ q).symm
      rw [heq]; exact continuousOn_iteratedPartialEtaTau_correctorPhi0 hv0 hε_pos 0 1
    have hφt2 : ContinuousOn (iteratedPartialEtaTau φ 0 2) (coordDomainLower (3 * 1 / 4)) :=
      continuousOn_iteratedPartialEtaTau_correctorPhi0 hv0 hε_pos 0 2
    have h1m : Continuous (fun q : ℝ × ℝ ↦ 1 - q.1) := continuous_const.sub continuous_fst
    have hδ0_c : Continuous (fun q : ℝ × ℝ ↦ δ q.1) := hδ.1.continuous.comp continuous_fst
    have hδ1_c : Continuous (fun q : ℝ × ℝ ↦ deriv δ q.1) := hd1_δ.comp continuous_fst
    have hδ2_c : Continuous (fun q : ℝ × ℝ ↦ deriv (deriv δ) q.1) := hd2_δ.comp continuous_fst
    have hnum : ContinuousOn (fun q ↦
        -ε * iteratedPartialEtaTau φ 0 2 q * δ q.1 +
          ε * ((1 - q.1) * δ q.1 - 2 * (1 - q.1) ^ 2 * deriv δ q.1) * partialEta φ q +
          ε * ((1 - q.1) * deriv δ q.1 - (1 - q.1) ^ 2 * deriv (deriv δ) q.1) * φ q +
          (1 - q.1) ^ 2 * Real.sin q.2 * deriv δ q.1 * φ q -
          (1 - q.1) * Real.cos q.2 * δ q.1 * partialTau φ q)
        (coordDomainLower (3 * 1 / 4)) := by
      have hc2 : Continuous (fun q : ℝ × ℝ ↦
          ε * ((1 - q.1) * δ q.1 - 2 * (1 - q.1) ^ 2 * deriv δ q.1)) :=
        continuous_const.mul ((h1m.mul hδ0_c).sub ((continuous_const.mul (h1m.pow 2)).mul hδ1_c))
      have hc3 : Continuous (fun q : ℝ × ℝ ↦
          ε * ((1 - q.1) * deriv δ q.1 - (1 - q.1) ^ 2 * deriv (deriv δ) q.1)) :=
        continuous_const.mul ((h1m.mul hδ1_c).sub ((h1m.pow 2).mul hδ2_c))
      have hc4 : Continuous (fun q : ℝ × ℝ ↦ (1 - q.1) ^ 2 * Real.sin q.2 * deriv δ q.1) :=
        ((h1m.pow 2).mul (Real.continuous_sin.comp continuous_snd)).mul hδ1_c
      have hc5 : Continuous (fun q : ℝ × ℝ ↦ (1 - q.1) * Real.cos q.2 * δ q.1) :=
        (h1m.mul (Real.continuous_cos.comp continuous_snd)).mul hδ0_c
      refine (((((continuousOn_const.mul hφt2).mul hδ0_c.continuousOn).add
        (hc2.continuousOn.mul hφe)).add (hc3.continuousOn.mul hφ0)).add
        (hc4.continuousOn.mul hφ0)).sub (hc5.continuousOn.mul hφt)
    exact (hinv.mul hnum).congr hg_eq_low
  have hg_meas : AEStronglyMeasurable g (volume.restrict (coordDomainStrip 1)) := by
    rw [hstrip_eq]
    exact aestronglyMeasurable_of_coordDomain hg_zero hg_cont
  let fs : Fin 6 → (ℝ × ℝ → ℝ) :=
    ![fun q ↦ ε * ((q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 2 q),
      fun q ↦ ε * ((q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 1 0 q),
      fun q ↦ ε * ((q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 0 q),
      fun q ↦ (q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 0 q,
      fun q ↦ (q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 1 q,
      fun _ ↦ 0]
  have hpt_ae : ∀ᵐ q ∂volume.restrict (coordDomainStrip 1),
      |g q| ≤ ∑ i : Fin 6, cs i * |fs i q| := by
    rw [hstrip_eq, volume_restrict_coordDomain_eq, ae_add_measure_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
      rw [hg_zero q hq, abs_zero]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hcs_nn i) (abs_nonneg _)
    · filter_upwards [ae_restrict_mem
        (by rw [coordDomainLower_def]; exact measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
      rw [hg_eq_low q hq, abs_mul]
      have h1m_pos : 0 < 1 - q.1 := by linarith [hq.1.2]
      have h1m_ge : (1 / 4 : ℝ) < 1 - q.1 := by linarith [hq.1.2]
      have h1m_le1 : 1 - q.1 ≤ 1 := by linarith [hq.1.1]
      have hinv_le : |1 / (1 - q.1) ^ 2| ≤ 16 := by
        rw [abs_of_pos (by positivity), div_le_iff₀ (sq_pos_of_pos h1m_pos)]
        nlinarith
      have hδb := hCδ q.1 ⟨hq.1.1.le, by linarith [hq.1.2]⟩
      have hδ0 : |δ q.1| ≤ Cδ := hδb.1
      have hδ1 : |deriv δ q.1| ≤ Cδ := hδb.2.1
      have hδ2 : |deriv (deriv δ) q.1| ≤ Cδ := hδb.2.2
      have h1m_sq : (1 - q.1) ^ 2 ≤ 1 := by nlinarith
      have hsin1 : |Real.sin q.2| ≤ 1 := Real.abs_sin_le_one q.2
      have hcos1 : |Real.cos q.2| ≤ 1 := Real.abs_cos_le_one q.2
      have h1 : |-ε * iteratedPartialEtaTau φ 0 2 q * δ q.1| ≤ Cδ * |fs 0 q| := by
        have hfs0 : fs 0 q = ε * ((q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 2 q) := rfl
        rw [hfs0, pow_zero, one_mul]
        simp only [abs_mul, abs_neg, abs_of_pos hε_pos]
        calc
          ε * |iteratedPartialEtaTau φ 0 2 q| * |δ q.1|
              ≤ ε * |iteratedPartialEtaTau φ 0 2 q| * Cδ := by gcongr
          _ = Cδ * (ε * |iteratedPartialEtaTau φ 0 2 q|) := by ring
      have h2 : |ε * ((1 - q.1) * δ q.1 - 2 * (1 - q.1) ^ 2 * deriv δ q.1) * partialEta φ q| ≤
          (3 * Cδ) * |fs 1 q| := by
        have hfs1 : fs 1 q = ε * ((q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 1 0 q) := rfl
        rw [hfs1, pow_zero, one_mul, iteratedPartialEtaTau_one_zero]
        simp only [abs_mul, abs_of_pos hε_pos]
        have hmid : |(1 - q.1) * δ q.1 - 2 * (1 - q.1) ^ 2 * deriv δ q.1| ≤ 3 * Cδ := by
          have ht := abs_sub_le ((1 - q.1) * δ q.1) 0 (2 * (1 - q.1) ^ 2 * deriv δ q.1)
          simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos h1m_pos,
            abs_of_pos (sq_pos_of_pos h1m_pos), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
          nlinarith
        calc
          ε * |(1 - q.1) * δ q.1 - 2 * (1 - q.1) ^ 2 * deriv δ q.1| * |partialEta φ q|
              ≤ ε * (3 * Cδ) * |partialEta φ q| := by gcongr
          _ = 3 * Cδ * (ε * |partialEta φ q|) := by ring
      have h3 : |ε * ((1 - q.1) * deriv δ q.1 - (1 - q.1) ^ 2 * deriv (deriv δ) q.1) * φ q| ≤
          (2 * Cδ) * |fs 2 q| := by
        have hfs2 : fs 2 q = ε * ((q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 0 q) := rfl
        rw [hfs2, pow_zero, one_mul, iteratedPartialEtaTau_zero_zero]
        simp only [abs_mul, abs_of_pos hε_pos]
        have hmid : |(1 - q.1) * deriv δ q.1 - (1 - q.1) ^ 2 * deriv (deriv δ) q.1| ≤ 2 * Cδ := by
          have ht := abs_sub_le ((1 - q.1) * deriv δ q.1) 0 ((1 - q.1) ^ 2 * deriv (deriv δ) q.1)
          simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos h1m_pos,
            abs_of_pos (sq_pos_of_pos h1m_pos)] at ht
          nlinarith
        calc
          ε * |(1 - q.1) * deriv δ q.1 - (1 - q.1) ^ 2 * deriv (deriv δ) q.1| * |φ q|
              ≤ ε * (2 * Cδ) * |φ q| := by gcongr
          _ = 2 * Cδ * (ε * |φ q|) := by ring
      have h4 : |(1 - q.1) ^ 2 * Real.sin q.2 * deriv δ q.1 * φ q| ≤ Cδ * |fs 3 q| := by
        have hfs3 : fs 3 q = (q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 0 q := rfl
        rw [hfs3, pow_zero, one_mul, iteratedPartialEtaTau_zero_zero]
        simp only [abs_mul, abs_of_pos (sq_pos_of_pos h1m_pos)]
        calc
          (1 - q.1) ^ 2 * |Real.sin q.2| * |deriv δ q.1| * |φ q|
              ≤ 1 * 1 * Cδ * |φ q| := by gcongr
          _ = Cδ * |φ q| := by ring
      have h5 : |(1 - q.1) * Real.cos q.2 * δ q.1 * partialTau φ q| ≤ Cδ * |fs 4 q| := by
        have hfs4 : fs 4 q = (q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 1 q := rfl
        rw [hfs4, pow_zero, one_mul, iteratedPartialEtaTau_zero_one]
        simp only [abs_mul, abs_of_pos h1m_pos]
        calc
          (1 - q.1) * |Real.cos q.2| * |δ q.1| * |partialTau φ q|
              ≤ 1 * 1 * Cδ * |partialTau φ q| := by gcongr
          _ = Cδ * |partialTau φ q| := by ring
      have hnum_le :
          |-ε * iteratedPartialEtaTau φ 0 2 q * δ q.1 +
            ε * ((1 - q.1) * δ q.1 - 2 * (1 - q.1) ^ 2 * deriv δ q.1) * partialEta φ q +
            ε * ((1 - q.1) * deriv δ q.1 - (1 - q.1) ^ 2 * deriv (deriv δ) q.1) * φ q +
            (1 - q.1) ^ 2 * Real.sin q.2 * deriv δ q.1 * φ q -
            (1 - q.1) * Real.cos q.2 * δ q.1 * partialTau φ q| ≤
          Cδ * |fs 0 q| + (3 * Cδ) * |fs 1 q| + (2 * Cδ) * |fs 2 q| +
            Cδ * |fs 3 q| + Cδ * |fs 4 q| := by
        have ht5 := abs_sub_le
          (-ε * iteratedPartialEtaTau φ 0 2 q * δ q.1 +
            ε * ((1 - q.1) * δ q.1 - 2 * (1 - q.1) ^ 2 * deriv δ q.1) * partialEta φ q +
            ε * ((1 - q.1) * deriv δ q.1 - (1 - q.1) ^ 2 * deriv (deriv δ) q.1) * φ q +
            (1 - q.1) ^ 2 * Real.sin q.2 * deriv δ q.1 * φ q) 0
          ((1 - q.1) * Real.cos q.2 * δ q.1 * partialTau φ q)
        have ht4 := abs_add_le
          (-ε * iteratedPartialEtaTau φ 0 2 q * δ q.1 +
            ε * ((1 - q.1) * δ q.1 - 2 * (1 - q.1) ^ 2 * deriv δ q.1) * partialEta φ q +
            ε * ((1 - q.1) * deriv δ q.1 - (1 - q.1) ^ 2 * deriv (deriv δ) q.1) * φ q)
          ((1 - q.1) ^ 2 * Real.sin q.2 * deriv δ q.1 * φ q)
        have ht3 := abs_add_le
          (-ε * iteratedPartialEtaTau φ 0 2 q * δ q.1 +
            ε * ((1 - q.1) * δ q.1 - 2 * (1 - q.1) ^ 2 * deriv δ q.1) * partialEta φ q)
          (ε * ((1 - q.1) * deriv δ q.1 - (1 - q.1) ^ 2 * deriv (deriv δ) q.1) * φ q)
        have ht2 := abs_add_le
          (-ε * iteratedPartialEtaTau φ 0 2 q * δ q.1)
          (ε * ((1 - q.1) * δ q.1 - 2 * (1 - q.1) ^ 2 * deriv δ q.1) * partialEta φ q)
        simp only [sub_zero, zero_sub, abs_neg] at ht5
        linarith
      calc
        |1 / (1 - q.1) ^ 2| * _
            ≤ 16 * (Cδ * |fs 0 q| + (3 * Cδ) * |fs 1 q| + (2 * Cδ) * |fs 2 q| +
                Cδ * |fs 3 q| + Cδ * |fs 4 q|) :=
          mul_le_mul hinv_le hnum_le (abs_nonneg _) (by norm_num)
        _ = ∑ i : Fin 6, cs i * |fs i q| := by
          rw [Fin.sum_univ_six]
          change _ = 16 * Cδ * |fs 0 q| + 16 * (3 * Cδ) * |fs 1 q| +
            16 * (2 * Cδ) * |fs 2 q| + 16 * Cδ * |fs 3 q| + 16 * Cδ * |fs 4 q| +
            0 * |fs 5 q|
          ring
  have hsqrt1 := mul_rpow_inv_two_sub_one hε_pos
  have hsqrt0 : ε ^ ((2 : ℝ)⁻¹ - (0 : ℝ)) = Real.sqrt ε := by
    rw [sub_zero, Real.sqrt_eq_rpow, one_div]
  have hfs_bd : ∀ i : Fin 6,
      eLpNorm (fs i) 2 (volume.restrict (coordDomainStrip 1)) ≤
        ENNReal.ofReal (κs i * Real.sqrt ε) := fun i ↦ by
    have hsub : ∀ f0 : ℝ × ℝ → ℝ,
        eLpNorm f0 2 (volume.restrict (coordDomainStrip 1)) ≤
          eLpNorm f0 2 (volume.restrict (coordDomain 1)) := fun f0 ↦
      eLpNorm_mono_measure f0 (Measure.restrict_mono hstrip_sub le_rfl)
    fin_cases i
    · change eLpNorm (ε • fun q ↦ (q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 2 q) 2 _ ≤
        ENNReal.ofReal (κE * Real.sqrt ε)
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hε_pos.le]
      refine (mul_le_mul_of_nonneg_left ((hsub _).trans (hEstE hε_pos)) zero_le).trans ?_
      rw [← ENNReal.ofReal_mul hε_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Nat.cast_zero, hsqrt0]
      exact mul_le_of_le_one_left (mul_nonneg hκE.le (Real.sqrt_nonneg ε)) hε_le1
    · change eLpNorm (ε • fun q ↦ (q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 1 0 q) 2 _ ≤
        ENNReal.ofReal (κB * Real.sqrt ε)
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hε_pos.le]
      refine (mul_le_mul_of_nonneg_left ((hsub _).trans (hEstB hε_pos)) zero_le).trans ?_
      rw [← ENNReal.ofReal_mul hε_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmul : ε * (κB * ε ^ ((2 : ℝ)⁻¹ - (1 : ℝ))) = κB * Real.sqrt ε := by
        calc ε * (κB * ε ^ ((2 : ℝ)⁻¹ - (1 : ℝ))) = κB * (ε * ε ^ ((2 : ℝ)⁻¹ - (1 : ℝ))) := by ring
          _ = κB * Real.sqrt ε := by rw [hsqrt1]
      linarith
    · change eLpNorm (ε • fun q ↦ (q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 0 q) 2 _ ≤
        ENNReal.ofReal (κC * Real.sqrt ε)
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hε_pos.le]
      refine (mul_le_mul_of_nonneg_left ((hsub _).trans (hEstC hε_pos)) zero_le).trans ?_
      rw [← ENNReal.ofReal_mul hε_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Nat.cast_zero, hsqrt0]
      exact mul_le_of_le_one_left (mul_nonneg hκC.le (Real.sqrt_nonneg ε)) hε_le1
    · change eLpNorm (fun q ↦ (q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 0 q) 2 _ ≤
        ENNReal.ofReal (κC * Real.sqrt ε)
      refine (hsub _).trans ((hEstC hε_pos).trans ?_)
      rw [Nat.cast_zero, hsqrt0]
    · change eLpNorm (fun q ↦ (q.1 / ε) ^ 0 * iteratedPartialEtaTau φ 0 1 q) 2 _ ≤
        ENNReal.ofReal (κF * Real.sqrt ε)
      refine (hsub _).trans ((hEstF hε_pos).trans ?_)
      rw [Nat.cast_zero, hsqrt0]
    · change eLpNorm (fun _ : ℝ × ℝ ↦ (0 : ℝ)) 2 _ ≤ ENNReal.ofReal (0 * Real.sqrt ε)
      simp
  refine (eLpNorm_add_bound_sqrt hg_meas hcs_nn hpt_ae hκs_nn hfs_bd).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [Real.sqrt_nonneg ε]

end Papers.arxiv_2312_03295
