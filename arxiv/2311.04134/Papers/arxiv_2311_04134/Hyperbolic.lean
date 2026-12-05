module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Santiago
   Díaz-Madrigal, Pavel Gumenyuk, "Centralizers of non-elliptic univalent self-maps and the
   embeddability problem in the unit disc", arXiv:2311.04134, https://arxiv.org/abs/2311.04134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2311_04134.CentralizerGeneral
public import Papers.arxiv_2311_04134.HyperbolicStrip
public import Papers.arxiv_2311_04134.SemigroupModels

import PaperLib.Dynamics.HolomorphicSemigroup.SpectralValue
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Basic
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification
import TauCeti.Topology.FilledHull

/-!
# Centralizers of Hyperbolic Self-Maps (`arXiv:2311.04134`, Section 6)

Formalizes Section 6 (`main.tex`, lines 1016–1170):
abelianity (`PR_abelian`), simultaneous Abel equations (`RM_h-varphi-psi-not-unique`,
`RM_c-phi-psi_unique`), the topological semigroup isomorphism `tMap`/`sMapHyperbolic`
(`TH_isomorphism`), model characterizations (`RM_hyperb-character-in-term-of-the-model`),
Bracci--Tauraso--Vlacci rigidity, equal centralizers (`Prop:equalcentralizer`), embeddability
dichotomies (`Pro:hyp-dichotomy`), and realization (`PROP_reciprocal`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Bornology Complex Filter Function Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Pointwise

/-! ### Strip Model Helper and Abelianity (`PR_abelian`) -/

private lemma isHolomorphicModel_koenigs_strip_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) :
    let a := (canonicalStripBounds φ).1; let b := (canonicalStripBounds φ).2
    let hI := canonicalModelInterval_eq_Ioo_of_isHyperbolic hφ
    IsHolomorphicModel φ (horizStripOpen (Ioo a b) isOpen_Ioo)
      (fun z ↦ ⟨koenigsFun φ z, by
        change (koenigsFun φ z).im ∈ Ioo a b; rw [← hI]
        exact koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 z⟩)
      (horizStripShift (Ioo a b) isOpen_Ioo 1) := by
  intro a b hI
  let e : horizStripOpen (canonicalModelInterval φ) (isOpen_canonicalModelInterval φ) ≃ₘ^ω⟮𝓘(ℂ),
      𝓘(ℂ)⟯ horizStripOpen (Ioo a b) isOpen_Ioo :=
    opensBiholomorph (f := _root_.id) (g := _root_.id) differentiableOn_id differentiableOn_id
      (fun w _ ↦ by change w.im ∈ Ioo a b; rwa [← hI])
      (fun w _ ↦ by change w.im ∈ canonicalModelInterval φ; rwa [hI])
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  exact (by ext w; rfl : (e.symm.trans (horizStripShift _ _ 1)).trans e =
    horizStripShift (Ioo a b) isOpen_Ioo 1) ▸
    (isHolomorphicModel_koenigs_of_isNonElliptic hφ.1).transfer e

/-- **Proposition `\label{PR_abelian}` (hyperbolic case, Koenigs form)**: for hyperbolic `φ` and
`ψ ∈ discCentralizer φ`, `koenigsFun φ ∘ ψ = koenigsFun φ + c` for some `c : ℝ`. -/
theorem exists_koenigsFun_comp_eq_add_real_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) {ψ : UnivalentSelfMap unitDisc}
    (hψ : ψ ∈ discCentralizer φ) :
    ∃ c : ℝ, ∀ z : unitDisc, koenigsFun φ (ψ z) = koenigsFun φ z + (c : ℂ) :=
  isHolomorphicModel_horizStrip_comm_shift_eq
    ((canonicalStripBounds_spec_of_isHyperbolic hφ).1.trans
      (canonicalStripBounds_spec_of_isHyperbolic hφ).2.1)
    (isHolomorphicModel_koenigs_strip_of_isHyperbolic hφ) hψ

/-- **Proposition `\label{PR_abelian}` (hyperbolic case)**: the centralizer of any hyperbolic
`φ : UnivalentSelfMap unitDisc` is abelian. -/
theorem discCentralizer_comm_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) {ψ₁ ψ₂ : UnivalentSelfMap unitDisc}
    (h₁ : ψ₁ ∈ discCentralizer φ) (h₂ : ψ₂ ∈ discCentralizer φ) : ψ₁ * ψ₂ = ψ₂ * ψ₁ := by
  obtain ⟨c₁, hc₁⟩ := exists_koenigsFun_comp_eq_add_real_of_isHyperbolic hφ h₁
  obtain ⟨c₂, hc₂⟩ := exists_koenigsFun_comp_eq_add_real_of_isHyperbolic hφ h₂
  ext z; refine congrArg Subtype.val (koenigsFun_injective φ ?_)
  change koenigsFun φ (ψ₁ (ψ₂ z)) = koenigsFun φ (ψ₂ (ψ₁ z))
  rw [hc₁ (ψ₂ z), hc₂ z, hc₂ (ψ₁ z), hc₁ z]; ring

/-! ### Simultaneous Abel Equations (`RM_h-varphi-psi-not-unique`, `RM_c-phi-psi_unique`) -/

/-- **Remark `\label{RM_h-varphi-psi-not-unique}` (part 1)**: if `φ` is hyperbolic and
`1/2 ∈ koenigsShiftSemigroup φ`, then `F ∘ koenigsFun φ` (`F w = w + κ sin (4π w)`) is a
univalent simultaneous Abel solution for `(φ, ψ_{1/2})` that is not a translate of
`koenigsFun φ`. -/
theorem exists_non_translate_abel_solution_half_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) (hhalf : (1 / 2 : ℂ) ∈ koenigsShiftSemigroup φ) :
    let ψ : UnivalentSelfMap unitDisc := (tMap φ hφ.1 ⟨1 / 2, hhalf⟩ : UnivalentSelfMap unitDisc)
    ∃ hstar : unitDisc → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) hstar ∧ Function.Injective hstar ∧
      (∀ z : unitDisc, hstar (φ z) = hstar z + 1) ∧
      (∀ z : unitDisc, hstar (ψ z) = hstar z + (1 / 2 : ℂ)) ∧
      (¬ ∃ c₀ : ℂ, ∀ z : unitDisc, hstar z = koenigsFun φ z + c₀) := by
  intro ψ; set a := (canonicalStripBounds φ).1; set b := (canonicalStripBounds φ).2
  set C : ℝ := 4 * Real.pi * max |a| |b|; set κ : ℝ := 1 / (8 * Real.pi * Real.cosh C)
  have hκ_pos : 0 < κ := by positivity
  have hI := canonicalModelInterval_eq_Ioo_of_isHyperbolic hφ
  let F : ℂ → ℂ := fun w ↦ w + (κ : ℂ) * Complex.sin (((4 * Real.pi : ℝ) : ℂ) * w)
  have hF_deriv : ∀ w : ℂ, HasDerivAt F
      (1 + (κ : ℂ) * ((4 * Real.pi : ℝ) : ℂ) * Complex.cos (((4 * Real.pi : ℝ) : ℂ) * w)) w :=
    fun w ↦ by
      have hm : HasDerivAt (fun z : ℂ ↦ ((4 * Real.pi : ℝ) : ℂ) * z)
          ((4 * Real.pi : ℝ) : ℂ) w := by simpa [mul_one] using (hasDerivAt_id w).const_mul _
      exact ((hasDerivAt_id w).add
        (((Complex.hasDerivAt_sin _).comp w hm).const_mul (κ : ℂ))).congr_deriv (by ring)
  have hF_inj : InjOn F (horizStrip (Ioo a b)) := by
    refine Convex.injOn_of_re_mul_deriv_pos (convex_horizStrip (convex_Ioo a b)) 1 fun w hw ↦ ?_
    change 0 < (1 * deriv F w).re; rw [one_mul, (hF_deriv w).deriv]
    set z := ((4 * Real.pi : ℝ) : ℂ) * w
    have him : |z.im| ≤ C := by
      simp only [z, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul,
        abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos)]
      have haC : |a| ≤ max (abs a) (abs b) := le_max_left _ _
      have hbC : |b| ≤ max (abs a) (abs b) := le_max_right _ _
      exact mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hw.1, neg_le_abs a], by linarith [hw.2, le_abs_self b]⟩)
        (by positivity)
    have hnc : ‖Complex.cos z‖ ≤ Real.cosh z.im := by
      rw [Complex.cos, norm_div, Complex.norm_ofNat]
      refine div_le_of_le_mul₀ two_pos.le (Real.cosh_pos _).le <| (norm_add_le _ _).trans_eq ?_
      simp only [Complex.norm_exp, mul_re, I_re, I_im, mul_zero, mul_one, zero_sub,
        neg_re, neg_im, neg_neg, Real.cosh_eq]; ring
    have hnorm : ‖(κ : ℂ) * ((4 * Real.pi : ℝ) : ℂ) * Complex.cos z‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hκ_pos.le, Real.norm_of_nonneg (by positivity)]
      calc κ * (4 * Real.pi) * ‖Complex.cos z‖ ≤ κ * (4 * Real.pi) * Real.cosh C :=
            mul_le_mul_of_nonneg_left (hnc.trans (Real.cosh_le_cosh.mpr <|
              by rwa [abs_of_nonneg (by positivity : 0 ≤ C)])) (by positivity)
        _ = 1 / 2 := by dsimp [κ]; field_simp [Real.pi_pos.ne', (Real.cosh_pos C).ne']; norm_num
    have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)).1
    simp only [add_re, one_re]; linarith
  refine ⟨fun z ↦ F (koenigsFun φ z), fun z ↦ (mdifferentiableAt_iff_differentiableAt.mpr
      (hF_deriv _).differentiableAt).comp z (koenigsFun_mdifferentiable φ z), ?_, ?_, ?_, ?_⟩
  · intro z₁ z₂ hEq; refine koenigsFun_injective φ (hF_inj ?_ ?_ hEq) <;>
      · change (koenigsFun φ _).im ∈ Ioo a b; rw [← hI]
        exact koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 _
  · intro z; dsimp only [F]; rw [koenigsFun_intertwine_of_isNonElliptic hφ.1 z]
    rw [show ((4 * Real.pi : ℝ) : ℂ) * (koenigsFun φ z + 1) = ((4 * Real.pi : ℝ) : ℂ) *
        koenigsFun φ z + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Complex.sin_add_nat_mul_two_pi]; ring
  · intro z; dsimp only [F]
    change koenigsFun φ ((tMap φ hφ.1 ⟨1 / 2, hhalf⟩ : UnivalentSelfMap unitDisc) z) + _ = _
    rw [koenigsFun_tMap, show ((4 * Real.pi : ℝ) : ℂ) * (koenigsFun φ z + 1 / 2) =
        ((4 * Real.pi : ℝ) : ℂ) * koenigsFun φ z + 2 * Real.pi by push_cast; ring,
      Complex.sin_add_two_pi]; ring
  · rintro ⟨c₀, hc₀⟩
    have hc₀_0 : c₀ = 0 := by
      have h0 := hc₀ ⟨0, zero_mem_unitDisc⟩; dsimp only [F] at h0
      rw [koenigsFun_zero_of_isHyperbolic hφ] at h0; simpa using h0.symm
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_koenigsDom φ) 0
      ⟨⟨0, zero_mem_unitDisc⟩, koenigsFun_zero_of_isHyperbolic hφ⟩
    set x : ℝ := min (r / 2) (1 / 8); have hx_pos : 0 < x := lt_min (half_pos hr_pos) (by norm_num)
    obtain ⟨z, hz⟩ := hr_sub (by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos))
    have hzx := hc₀ z; dsimp only [F] at hzx; rw [hc₀_0, add_zero, hz] at hzx
    have hsin0 : Complex.sin (((4 * Real.pi : ℝ) : ℂ) * (x : ℂ)) = 0 := (mul_eq_zero.mp
      (by linear_combination hzx)).resolve_left (Complex.ofReal_ne_zero.mpr hκ_pos.ne')
    have hsin_r : Real.sin (4 * Real.pi * x) = 0 := Complex.ofReal_eq_zero.mp <| by
      rw [Complex.ofReal_sin, Complex.ofReal_mul]; exact hsin0
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [min_le_right (r / 2) (1 / 8), Real.pi_pos])).ne' hsin_r

/-- **Remark `\label{RM_h-varphi-psi-not-unique}` (part 2)**: if `c` is irrational, every
holomorphic simultaneous Abel solution for `(φ, ψ)` agrees with `koenigsFun φ` up to a
constant. -/
theorem eq_koenigsFun_add_const_of_irrational_abel_ratio {φ ψ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) {c : ℝ} (hc_irr : Irrational c)
    {hstar : unitDisc → ℂ} (hhstar : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) hstar)
    (hstar_φ : ∀ z : unitDisc, hstar (φ z) = hstar z + 1)
    (hstar_ψ : ∀ z : unitDisc, hstar (ψ z) = hstar z + (c : ℂ))
    (hψ_abel : ∀ z : unitDisc, koenigsFun φ (ψ z) = koenigsFun φ z + (c : ℂ)) :
    ∃ c₀ : ℂ, ∀ z : unitDisc, hstar z = koenigsFun φ z + c₀ := by
  set a := (canonicalStripBounds φ).1; set b := (canonicalStripBounds φ).2
  have hspec := canonicalStripBounds_spec_of_isHyperbolic hφ
  let S := horizStrip (Ioo a b); let Sopen := horizStripOpen (Ioo a b) isOpen_Ioo
  have hmemS : ∀ z : unitDisc, koenigsFun φ z ∈ S := fun z ↦ by
    change (koenigsFun φ z).im ∈ Ioo a b; rw [← canonicalModelInterval_eq_Ioo_of_isHyperbolic hφ]
    exact koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 z
  obtain ⟨η, ⟨hη_diff, hη_h, hη_shift⟩, _⟩ :=
    (isHolomorphicModel_koenigs_strip_of_isHyperbolic hφ).factorization_of_isHolomorphicModel
      hhstar (complexShiftBiholomorph 1) fun z ↦ by
        rw [complexShiftBiholomorph_apply]; exact hstar_φ z
  let ηC := opensToComplexFun Sopen η
  have hηC_an : AnalyticOnNhd ℂ ηC S :=
    (differentiableOn_opensToComplexFun_of_mdifferentiable hη_diff).analyticOnNhd
      (isOpen_horizStrip isOpen_Ioo)
  have hS_conn := isConnected_horizStrip_Ioo (hspec.1.trans hspec.2.1)
  have h0S : (0 : ℂ) ∈ S := by simpa [S, mem_horizStrip_iff] using ⟨hspec.1, hspec.2.1⟩
  have h1 : ∀ w ∈ S, ηC (w + 1) = ηC w + 1 := fun w hw ↦ by
    have hw' : w + 1 ∈ S := by simpa [S, mem_horizStrip_iff] using hw
    have hsh := hη_shift ⟨w, hw⟩; rw [complexShiftBiholomorph_apply] at hsh
    dsimp only [ηC]; rwa [opensToComplexFun_apply_of_mem _ hw', opensToComplexFun_apply_of_mem _ hw]
  have hc_eq : ∀ w ∈ S, ηC (w + (c : ℂ)) = ηC w + (c : ℂ) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun w hw ↦ (hηC_an _ (by simpa [S, mem_horizStrip_iff] using hw)).comp
        (analyticAt_id.add analyticAt_const))
      (fun w hw ↦ (hηC_an w hw).add analyticAt_const) hS_conn.isPreconnected h0S ?_
    filter_upwards [(isOpen_koenigsDom φ).mem_nhds
      ⟨⟨0, zero_mem_unitDisc⟩, koenigsFun_zero_of_isHyperbolic hφ⟩] with w ⟨z, hz⟩
    have hwS : w ∈ S := hz ▸ hmemS z
    have hwcS : w + (c : ℂ) ∈ S := by simpa [S, mem_horizStrip_iff] using hwS
    have hη_add : η ⟨w + (c : ℂ), hwcS⟩ = hstar (ψ z) := (congrArg η (Subtype.ext <| by
      change w + (c : ℂ) = koenigsFun φ (ψ z); rw [hψ_abel, hz])).trans (hη_h (ψ z))
    have hη_w : η ⟨w, hwS⟩ = hstar z :=
      (congrArg η (Subtype.ext <| by change w = koenigsFun φ z; exact hz.symm)).trans (hη_h z)
    dsimp only [ηC]; rw [opensToComplexFun_apply_of_mem (U := Sopen) η hwcS,
      opensToComplexFun_apply_of_mem (U := Sopen) η hwS, hη_add, hη_w, hstar_ψ z]
  let μ : ℂ → ℂ := fun w ↦ ηC w - w
  have hμ_per : ∀ e ∈ AddSubgroup.closure ({c, (1 : ℝ)} : Set ℝ),
      ∀ w ∈ S, μ (w + (e : ℂ)) = μ w := fun e he ↦ by
    induction he using AddSubgroup.closure_induction with
    | mem x hx => intro w hw; dsimp only [μ]
                  rcases hx with rfl | rfl <;>
                    [rw [hc_eq w hw]; rw [Complex.ofReal_one, h1 w hw]] <;>
                    ring
    | zero => intro w _; simp
    | add x y _ _ ihx ihy => intro w hw; rw [Complex.ofReal_add, ← add_assoc,
        ihy _ (by simpa [S, mem_horizStrip_iff] using hw), ihx w hw]
    | neg x _ ihx => intro w hw; simpa [add_assoc] using
        (ihx (w + (-x : ℂ)) (by simpa [S, mem_horizStrip_iff] using hw)).symm
  have hline : ∀ t : ℝ, μ (t : ℂ) = μ 0 := congrFun <| Continuous.ext_on
    ((dense_addSubgroupClosure_pair_iff (a := c) (b := 1)).mpr (by simpa using hc_irr))
    ((hηC_an.continuousOn.sub continuousOn_id).comp_continuous Complex.continuous_ofReal
      fun s ↦ by simpa [S, mem_horizStrip_iff] using ⟨hspec.1, hspec.2.1⟩)
    continuous_const fun e he ↦ by simpa using hμ_per e he 0 h0S
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), μ w = μ 0 := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]; intro ε hε
    refine ⟨((min (ε / 2) 1 : ℝ) : ℂ), ?_, hline _,
      Complex.ofReal_ne_zero.mpr (lt_min (half_pos hε) one_pos).ne'⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hμ_an : AnalyticOnNhd ℂ μ S := fun w hw ↦ (hηC_an w hw).sub analyticAt_id
  refine ⟨μ 0, fun z ↦ ?_⟩
  have hμz := hμ_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
    hS_conn.isPreconnected h0S hfreq (hmemS z)
  have hηz : ηC (koenigsFun φ z) = hstar z := by
    dsimp only [ηC]; rw [opensToComplexFun_apply_of_mem _ (hmemS z)]; exact hη_h z
  dsimp only [μ] at hμz; rw [hηz] at hμz; linear_combination hμz

/-- **Remark `\label{RM_c-phi-psi_unique}`**: uniqueness of the simultaneous Abel constant for a
hyperbolic self-map `φ`. -/
theorem unique_abel_const_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) {ψ : unitDisc → unitDisc} {c₁ : ℂ}
    (hψ₁ : ∀ z : unitDisc, koenigsFun φ (ψ z) = koenigsFun φ z + c₁)
    {h₂ : unitDisc → ℂ} (hh₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h₂) {c₂ : ℂ}
    (h₂_φ : ∀ z : unitDisc, h₂ (φ z) = h₂ z + 1)
    (h₂_ψ : ∀ z : unitDisc, h₂ (ψ z) = h₂ z + c₂) : c₁.im = 0 ∧ c₂ = c₁ :=
  isHolomorphicModel_horizStrip_unique_abel_const
    ((canonicalStripBounds_spec_of_isHyperbolic hφ).1.trans
      (canonicalStripBounds_spec_of_isHyperbolic hφ).2.1)
    (isHolomorphicModel_koenigs_strip_of_isHyperbolic hφ) hψ₁ hh₂ h₂_φ h₂_ψ

/-! ### Topological Semigroup Isomorphism (`TH_isomorphism`) -/

/-- Canonical angular derivative `φ'(τ)` at `τ` when
`Complex.HasAngularDerivAt φ.toComplexFun τ τ d` exists (returning `0` otherwise). -/
@[expose] def angularDerivAt (φ : HolSelfMap unitDisc) (τ : ℂ) : ℂ := by
  classical
  exact if h : ∃ d : ℂ, Complex.HasAngularDerivAt φ.toComplexFun τ τ d then
    Classical.choose h else 0

/-- Uniqueness evaluation for `angularDerivAt`. -/
lemma angularDerivAt_eq_of_hasAngularDerivAt {φ : HolSelfMap unitDisc} {τ d : ℂ}
    (h : Complex.HasAngularDerivAt φ.toComplexFun τ τ d) : angularDerivAt φ τ = d := by
  classical
  dsimp only [angularDerivAt]; split_ifs with hex
  · exact Complex.HasAngularDerivAt.unique_deriv (Classical.choose_spec hex) h
  · exact (hex ⟨d, h⟩).elim

/-- For a non-elliptic `φ`, `angularDerivAt φ` at its Denjoy--Wolff point is `multiplier φ`. -/
lemma angularDerivAt_eq_multiplier_of_isNonElliptic {φ : HolSelfMap unitDisc}
    (hφ : φ.IsNonElliptic) :
    angularDerivAt φ (HolSelfMap.denjoyWolffPoint φ) = HolSelfMap.multiplier φ :=
  angularDerivAt_eq_of_hasAngularDerivAt
    (HolSelfMap.hasAngularDerivAt_multiplier_of_isNonElliptic hφ)

/-- The inverse map $S_\varphi(\psi) := \log \psi'(\tau) / \log \varphi'(\tau)$ on
$\mathcal{Z}(\varphi)$ for hyperbolic $\varphi$ with Denjoy--Wolff point $\tau$. -/
@[expose] def sMapHyperbolic (φ : UnivalentSelfMap unitDisc) (ψ : discCentralizer φ) : ℝ :=
  Real.log (angularDerivAt (ψ : UnivalentSelfMap unitDisc).toHolMap
    (HolSelfMap.denjoyWolffPoint φ.toHolMap)).re / Real.log (HolSelfMap.multiplier φ.toHolMap).re

lemma sMapHyperbolic_def (φ : UnivalentSelfMap unitDisc) (ψ : discCentralizer φ) :
    sMapHyperbolic φ ψ = Real.log (angularDerivAt (ψ : UnivalentSelfMap unitDisc).toHolMap
      (HolSelfMap.denjoyWolffPoint φ.toHolMap)).re /
      Real.log (HolSelfMap.multiplier φ.toHolMap).re := rfl

private lemma horizStripShift_symm_iterate (J : Set ℝ) (hJ : IsOpen J) (k : ℕ)
    (y : horizStripOpen J hJ) :
    (((⇑(horizStripShift J hJ 1).symm)^[k] y : horizStripOpen J hJ) : ℂ) = y.1 - (k : ℂ) := by
  induction k with | zero => simp | succ m ih =>
    rw [Function.iterate_succ_apply', horizStripShift_symm_apply, ih]; push_cast; ring

private lemma koenigsFun_tMap_model_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) {c : ℝ} (hc_ne : c ≠ 0)
    (hc_mem : (c : ℂ) ∈ koenigsShiftSemigroup φ) :
    let ψ : UnivalentSelfMap unitDisc :=
      (tMap φ hφ.1 ⟨(c : ℂ), hc_mem⟩ : UnivalentSelfMap unitDisc)
    HolSelfMap.IsHyperbolic ψ.toHolMap ∧
      (∀ z : unitDisc, koenigsFun ψ z = koenigsFun φ z / (c : ℂ)) ∧
      (HolSelfMap.multiplier ψ.toHolMap).re =
        Real.rpow (HolSelfMap.multiplier φ.toHolMap).re |c| := by
  intro ψ; set a := (canonicalStripBounds φ).1; set b := (canonicalStripBounds φ).2
  have hspec := canonicalStripBounds_spec_of_isHyperbolic hφ
  have hI := canonicalModelInterval_eq_Ioo_of_isHyperbolic hφ
  have hcℂ : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_ne
  let a₁ := if 0 < c then a / c else b / c; let b₁ := if 0 < c then b / c else a / c
  let SO := horizStripOpen (Ioo a₁ b₁) isOpen_Ioo
  have hab₁ : a₁ < 0 ∧ 0 < b₁ := by
    dsimp only [a₁, b₁]; split_ifs with hc_pos
    · exact ⟨div_neg_of_neg_of_pos hspec.1 hc_pos, div_pos hspec.2.1 hc_pos⟩
    · have hc_neg := lt_of_le_of_ne (not_lt.mp hc_pos) hc_ne
      exact ⟨div_neg_of_pos_of_neg hspec.2.1 hc_neg, div_pos_of_neg_of_neg hspec.1 hc_neg⟩
  have hmem₁ : ∀ z : unitDisc, (koenigsFun φ z / (c : ℂ)).im ∈ Ioo a₁ b₁ := fun z ↦ by
    have hz : (koenigsFun φ z).im ∈ Ioo a b :=
      hI ▸ koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 z
    rw [Complex.div_ofReal_im]; dsimp only [a₁, b₁]; split_ifs with hc_pos
    · exact ⟨div_lt_div_of_pos_right hz.1 hc_pos, div_lt_div_of_pos_right hz.2 hc_pos⟩
    · have hc_neg := lt_of_le_of_ne (not_lt.mp hc_pos) hc_ne
      exact ⟨div_lt_div_of_neg_of_lt hc_neg hz.2, div_lt_div_of_neg_of_lt hc_neg hz.1⟩
  let h₁ : unitDisc → SO := fun z ↦ ⟨koenigsFun φ z / (c : ℂ), hmem₁ z⟩
  have hh₁_diff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h₁ :=
    (funext fun z ↦ Subtype.ext (by simp [h₁, discToComplexFun_apply]) :
      (fun z : unitDisc ↦ (⟨discToComplexFun (koenigsFun φ) z.1 / (c : ℂ), by
        change (discToComplexFun (koenigsFun φ) z.1 / (c : ℂ)).im ∈ Ioo a₁ b₁
        rw [discToComplexFun_apply]; exact hmem₁ z⟩ : SO)) = h₁) ▸
      mdifferentiable_unitDisc_mk ((differentiableOn_discToComplexFun_koenigsFun φ).div_const _)
        fun z hz ↦ by
          change (discToComplexFun (koenigsFun φ) z / (c : ℂ)).im ∈ Ioo a₁ b₁
          rw [discToComplexFun_apply_of_mem _ hz]; exact hmem₁ ⟨z, hz⟩
  have hh₁_inj : Function.Injective h₁ := fun z₁ z₂ h ↦ koenigsFun_injective φ <| by
    simpa [h₁, div_mul_cancel₀ _ hcℂ] using congrArg (fun x : SO ↦ (x : ℂ) * (c : ℂ)) h
  have hh₁_inter : ∀ z : unitDisc,
      h₁ (ψ z) = horizStripShift (Ioo a₁ b₁) isOpen_Ioo 1 (h₁ z) := fun z ↦ Subtype.ext <| by
    change koenigsFun φ ((tMap φ hφ.1 ⟨(c : ℂ), hc_mem⟩ : UnivalentSelfMap unitDisc) z) / (c : ℂ) =
      koenigsFun φ z / (c : ℂ) + 1; rw [koenigsFun_tMap, add_div, div_self hcℂ]
  have hh₁_abs : (⋃ n : ℕ, (⇑(horizStripShift (Ioo a₁ b₁) isOpen_Ioo 1).symm)^[n] ''
      Set.range h₁) = univ := eq_univ_of_forall fun w ↦ by
    have hc_prod : ((c : ℂ) * w.1).im ∈ canonicalModelInterval φ := by
      rw [hI, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, mul_comm c]
      have hw : w.1.im ∈ Ioo a₁ b₁ := w.2; dsimp only [a₁, b₁] at hw; split_ifs at hw with hc_pos
      · exact ⟨(div_lt_iff₀ hc_pos).mp hw.1, (lt_div_iff₀ hc_pos).mp hw.2⟩
      · have hc_neg := lt_of_le_of_ne (not_lt.mp hc_pos) hc_ne
        exact ⟨(lt_div_iff_of_neg hc_neg).mp hw.2, (div_lt_iff_of_neg hc_neg).mp hw.1⟩
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · have haut : φ.IsAutomorphism := by_contra fun hnot ↦
        neg_real_notMem_koenigsShiftSemigroup_of_not_isAutomorphism hφ.1 hnot hc_neg hc_mem
      obtain ⟨z, hz⟩ : (c : ℂ) * w.1 ∈ koenigsDom φ :=
        (koenigsDom_eq_horizStrip_of_isAutomorphism hφ.1 haut).symm ▸ hc_prod
      exact mem_iUnion.mpr ⟨0, h₁ z, ⟨z, rfl⟩, Subtype.ext <| by
        change koenigsFun φ z / (c : ℂ) = w.1; rw [hz, mul_div_cancel_left₀ _ hcℂ]⟩
    · have him : (c : ℂ) * w.1 ∈ horizStrip (canonicalModelInterval φ) := hc_prod
      rw [← iUnion_sub_nat_mul_koenigsDom_eq hφ.1 hc_pos] at him
      obtain ⟨n, _, ⟨z, rfl⟩, hzn⟩ := mem_iUnion.mp him; dsimp only at hzn
      refine mem_iUnion.mpr ⟨n, h₁ z, ⟨z, rfl⟩, Subtype.ext ?_⟩
      rw [horizStripShift_symm_iterate]; change koenigsFun φ z / (c : ℂ) - (n : ℂ) = w.1
      rw [show koenigsFun φ z / (c : ℂ) - (n : ℂ) = (koenigsFun φ z - (n : ℂ) * (c : ℂ)) / (c : ℂ)
        by field_simp [hcℂ], hzn, mul_div_cancel_left₀ _ hcℂ]
  have hM₁ : IsHolomorphicModel ψ SO h₁ (horizStripShift (Ioo a₁ b₁) isOpen_Ioo 1) :=
    ⟨hh₁_diff, hh₁_inj, hh₁_inter, hh₁_abs⟩
  obtain ⟨hψ_hyp, hwidth₁⟩ := isHyperbolic_of_model_horizStrip (hab₁.1.trans hab₁.2) hM₁
  have hkoen := koenigsFun_eq_of_normalized_model_horizStrip (hab₁.1.trans hab₁.2) hM₁ <| by
    change koenigsFun φ ⟨0, zero_mem_unitDisc⟩ / (c : ℂ) = 0
    rw [koenigsFun_zero_of_isHyperbolic hφ, zero_div]
  obtain ⟨hlam0, _, _, _⟩ := HolSelfMap.multiplier_spec_of_isNonElliptic hφ.1
  obtain ⟨hmu0, _, _, _⟩ := HolSelfMap.multiplier_spec_of_isNonElliptic hψ_hyp.1
  have hlog_lam := Real.log_neg hlam0 hφ.2; have hlog_mu := Real.log_neg hmu0 hψ_hyp.2
  have hwid_rel : b₁ - a₁ = (b - a) / |c| := by
    dsimp only [a₁, b₁]; split_ifs with hc_pos
    · rw [abs_of_pos hc_pos, sub_div]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hc_pos) hc_ne)]; ring
  have hlog_eq : Real.log (HolSelfMap.multiplier ψ.toHolMap).re =
      |c| * Real.log (HolSelfMap.multiplier φ.toHolMap).re := by
    have h1 : Real.pi / |Real.log (HolSelfMap.multiplier ψ.toHolMap).re| =
        Real.pi / (|c| * |Real.log (HolSelfMap.multiplier φ.toHolMap).re|) := by
      rw [← hwidth₁, hwid_rel, hspec.2.2, div_div, mul_comm |c|]
    field_simp [Real.pi_pos.ne', abs_ne_zero.mpr hlog_mu.ne,
      mul_ne_zero (abs_ne_zero.mpr hc_ne) (abs_ne_zero.mpr hlog_lam.ne)] at h1
    rw [abs_of_neg hlog_mu, abs_of_neg hlog_lam, neg_div_neg_eq, eq_div_iff hlog_lam.ne] at h1
    linarith
  refine ⟨hψ_hyp, hkoen.2.2, ?_⟩
  change (HolSelfMap.multiplier ψ.toHolMap).re = (HolSelfMap.multiplier φ.toHolMap).re ^ |c|
  rw [Real.rpow_def_of_pos hlam0, mul_comm _ |c|, ← hlog_eq, Real.exp_log hmu0]

private lemma hyperbolicDist_chain_le {γ : ℕ → ℂ} {m : ℕ}
    (hball : ∀ i ≤ m, γ i ∈ ball (0 : ℂ) 1)
    {C : ℝ} (hstep : ∀ i < m, TauCeti.hyperbolicDist (γ i) (γ (i + 1)) ≤ C) :
    TauCeti.hyperbolicDist (γ 0) (γ m) ≤ m * C := by
  induction m with | zero => simp | succ m ih =>
    have := ih (fun i hi ↦ hball i (hi.trans (Nat.le_succ m)))
      (fun i hi ↦ hstep i (hi.trans (Nat.lt_succ_self m)))
    have := TauCeti.hyperbolicDist_triangle (hball 0 (Nat.zero_le _))
      (hball (m + 1) le_rfl) (hball m (Nat.le_succ m))
    push_cast; linarith [hstep m (Nat.lt_succ_self m)]

private lemma koenigsDom_ball_subset_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) :
    let δ := min (-(canonicalStripBounds φ).1) (canonicalStripBounds φ).2 / 2
    0 < δ ∧ ∃ N : ℕ, ∀ x : ℝ, (N : ℝ) + δ ≤ x → ball (x : ℂ) δ ⊆ koenigsDom φ := by
  set a := (canonicalStripBounds φ).1; set b := (canonicalStripBounds φ).2; set δ := min (-a) b / 2
  have hspec := canonicalStripBounds_spec_of_isHyperbolic hφ
  have hδ_pos : 0 < δ := div_pos (lt_min (neg_pos.mpr hspec.1) hspec.2.1) two_pos
  have haδ : a < -δ := by dsimp only [δ]; linarith [hspec.1, min_le_left (-a) b]
  have hbδ : δ < b := by dsimp only [δ]; linarith [hspec.2.1, min_le_right (-a) b]
  let K : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) '' (Icc 0 1 ×ˢ Icc (-δ) δ)
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hKI : K ⊆ horizStrip (canonicalModelInterval φ) := by
    rintro _ ⟨⟨s, t⟩, ⟨_, ht⟩, rfl⟩; change ((s : ℂ) + (t : ℂ) * I).im ∈ canonicalModelInterval φ
    rw [canonicalModelInterval_eq_Ioo_of_isHyperbolic hφ]; simp only [add_im, ofReal_im, mul_im,
      ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add, add_zero]
    exact ⟨haδ.trans_le ht.1, ht.2.trans_lt hbδ⟩
  obtain ⟨N, hN⟩ := exists_nat_add_mem_range_of_isCompact_horizStrip
    (isHolomorphicModel_koenigs_of_isNonElliptic hφ.1) hKc hKI
  refine ⟨hδ_pos, N, fun x hx w hw ↦ ?_⟩
  have hdist : ‖w - (x : ℂ)‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hre_ge : (N : ℝ) ≤ w.re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm (w - (x : ℂ))).trans hdist.le)).1
    simp only [sub_re, ofReal_re] at this; linarith
  have him_le : |w.im| ≤ δ := by simpa using (Complex.abs_im_le_norm (w - (x : ℂ))).trans hdist.le
  have hwK : w - ((Nat.floor w.re : ℕ) : ℂ) ∈ K := ⟨(w.re - Nat.floor w.re, w.im),
    ⟨⟨sub_nonneg.mpr (Nat.floor_le ((Nat.cast_nonneg N).trans hre_ge)),
      by linarith [Nat.lt_floor_add_one w.re]⟩, abs_le.mp him_le⟩, by apply Complex.ext <;> simp⟩
  simpa [koenigsDom_def, sub_add_cancel] using hN (Nat.floor w.re) (Nat.le_floor hre_ge) _ hwK

private lemma koenigsFun_iterate_add {φ f : UnivalentSelfMap unitDisc} {c : ℂ}
    (hf : ∀ z : unitDisc, koenigsFun φ (f z) = koenigsFun φ z + c) (n : ℕ) (z : unitDisc) :
    koenigsFun φ (f^[n] z) = koenigsFun φ z + (n : ℂ) * c := by
  induction n with | zero => simp | succ k ih =>
    rw [Function.iterate_succ_apply', hf, ih, Nat.cast_succ]; ring

private lemma denjoyWolffPoint_tMap_pos_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) {c : ℝ} (hc_pos : 0 < c)
    (hc_mem : (c : ℂ) ∈ koenigsShiftSemigroup φ) :
    HolSelfMap.denjoyWolffPoint
        (tMap φ hφ.1 ⟨(c : ℂ), hc_mem⟩ : UnivalentSelfMap unitDisc).toHolMap =
      HolSelfMap.denjoyWolffPoint φ.toHolMap := by
  let ψ : UnivalentSelfMap unitDisc :=
    (tMap φ hφ.1 ⟨(c : ℂ), hc_mem⟩ : UnivalentSelfMap unitDisc)
  have hψ_hyp := (koenigsFun_tMap_model_of_isHyperbolic hφ hc_pos.ne' hc_mem).1
  obtain ⟨hδ_pos', N, hball_mem'⟩ := koenigsDom_ball_subset_of_isHyperbolic hφ
  set δ := min (-(canonicalStripBounds φ).1) (canonicalStripBounds φ).2 / 2
  have hδ_pos : 0 < δ := hδ_pos'
  have hball_mem : ∀ x : ℝ, (N : ℝ) + δ ≤ x → ball (x : ℂ) δ ⊆ koenigsDom φ := hball_mem'
  let g := Function.invFunOn (discToComplexFun (koenigsFun φ)) unitDisc
  have himg : ∀ w ∈ koenigsDom φ, w ∈ discToComplexFun (koenigsFun φ) '' unitDisc :=
    (koenigsDom_eq_image_discToComplexFun φ).symm ▸ fun _ h ↦ h
  have hg_ball : ∀ x : ℝ, (N : ℝ) + δ ≤ x → g (x : ℂ) ∈ ball (0 : ℂ) 1 := fun x hx ↦
    Function.invFunOn_mem (himg _ (hball_mem x hx (mem_ball_self hδ_pos)))
  have hstep : ∀ x y : ℝ, (N : ℝ) + δ ≤ x → (N : ℝ) + δ ≤ y → |y - x| ≤ δ / 2 →
      TauCeti.hyperbolicDist (g (x : ℂ)) (g (y : ℂ)) ≤ Real.artanh (1 / 2) := fun x y hx _ hxy ↦ by
    let F : ℂ → ℂ := fun u ↦ g ((x : ℂ) + (δ : ℂ) * u); let u₀ : ℂ := (((y - x) / δ : ℝ) : ℂ)
    have hmaps : MapsTo (fun u : ℂ ↦ (x : ℂ) + (δ : ℂ) * u) (ball 0 1) (koenigsDom φ) :=
      fun u hu ↦ hball_mem x hx <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hδ_pos.le]
        exact mul_lt_of_lt_one_right hδ_pos (mem_ball_zero_iff.mp hu)
    have hu₀ : ‖u₀‖ ≤ 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hδ_pos, div_le_iff₀ hδ_pos]
      linarith
    have hsp := TauCeti.hyperbolicDist_map_le
      ((differentiableOn_invFunOn_koenigsFun φ).comp
        (differentiableOn_const _ |>.add (differentiableOn_const _ |>.mul differentiableOn_id))
        hmaps : DifferentiableOn ℂ F (ball 0 1))
      (fun u hu ↦ Function.invFunOn_mem (himg _ (hmaps hu))) (mem_ball_self one_pos)
      (mem_ball_zero_iff.mpr (hu₀.trans_lt (by norm_num)))
    change TauCeti.hyperbolicDist (F 0) (F u₀) ≤ TauCeti.hyperbolicDist 0 u₀ at hsp
    have hFu₀ : F u₀ = g (y : ℂ) := by dsimp only [F, u₀]; rw [← Complex.ofReal_mul,
      mul_div_cancel₀ _ hδ_pos.ne', ← Complex.ofReal_add, add_sub_cancel]
    rw [show F 0 = g (x : ℂ) by simp [F], hFu₀, TauCeti.hyperbolicDist_comm 0 u₀,
      TauCeti.hyperbolicDist_zero_right] at hsp
    exact hsp.trans (Real.artanh_le_artanh (by linarith [norm_nonneg u₀]) (by norm_num) hu₀)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 / δ)
  have hm₀_pos : 0 < m₀ := Nat.cast_pos.mp ((by positivity : (0 : ℝ) < 2 / δ).trans hm₀)
  have hm₀_bound : 1 / (m₀ : ℝ) ≤ δ / 2 :=
    (one_div_le_one_div_of_le (by positivity) hm₀.le).trans_eq (one_div_div 2 δ)
  let z₀ : unitDisc := ⟨0, zero_mem_unitDisc⟩
  have hg_koen : ∀ z : unitDisc, g (koenigsFun φ z) = (z : ℂ) := fun z ↦ by
    rw [← discToComplexFun_apply (koenigsFun φ) z]
    exact (injOn_discToComplexFun_koenigsFun φ).leftInvOn_invFunOn z.2
  have hφ_it : ∀ n : ℕ, koenigsFun φ (φ^[n] z₀) = ((n : ℝ) : ℂ) := fun n ↦ by
    rw [koenigsFun_iterate_add (koenigsFun_intertwine_of_isNonElliptic hφ.1),
      koenigsFun_zero_of_isHyperbolic hφ, zero_add, mul_one, Complex.ofReal_natCast]
  have hψ_it : ∀ k : ℕ, koenigsFun φ (ψ^[k] z₀) = (((k : ℝ) * c : ℝ) : ℂ) := fun k ↦ by
    rw [koenigsFun_iterate_add (fun z ↦ koenigsFun_tMap φ hφ.1 ⟨(c : ℂ), hc_mem⟩ z),
      koenigsFun_zero_of_isHyperbolic hφ, zero_add, Complex.ofReal_mul, Complex.ofReal_natCast]
  let n_k : ℕ → ℕ := fun k ↦ Nat.floor ((k : ℝ) * c)
  have hnk_tendsto : Tendsto n_k atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨K, hK⟩ := exists_nat_ge ((M : ℝ) / c)
    exact ⟨K, fun k hk ↦ Nat.le_floor <| (div_le_iff₀ hc_pos).mp (hK.trans (by exact_mod_cast hk))⟩
  have h_it_eq : ∀ (f : UnivalentSelfMap unitDisc) (n : ℕ),
      ((f.toHolMap^[n] z₀ : unitDisc) : ℂ) = ((f^[n] z₀ : unitDisc) : ℂ) := fun f n ↦ by
    induction n with | zero => rfl | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (fun z : unitDisc ↦ (f z : ℂ)) (Subtype.ext ih)
  let u : ℕ → ℂ := fun k ↦ ((ψ^[k] z₀ : unitDisc) : ℂ)
  let v : ℕ → ℂ := fun k ↦ ((φ^[n_k k] z₀ : unitDisc) : ℂ)
  have h_u_lim : Tendsto u atTop (𝓝 (HolSelfMap.denjoyWolffPoint ψ.toHolMap)) :=
    (hψ_hyp.1.tendsto_iterate z₀).congr fun k ↦ h_it_eq ψ k
  have h_v_lim : Tendsto v atTop (𝓝 (HolSelfMap.denjoyWolffPoint φ.toHolMap)) :=
    ((hφ.1.tendsto_iterate z₀).congr fun n ↦ h_it_eq φ n).comp hnk_tendsto
  let C : ℝ := (m₀ : ℝ) * Real.artanh (1 / 2)
  have hdist_bdd : ∀ᶠ k in atTop, TauCeti.hyperbolicDist (u k) (v k) ≤ C := by
    obtain ⟨K, hK⟩ := exists_nat_ge (((N : ℝ) + δ + 1) / c)
    refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    have hkc : (N : ℝ) + δ + 1 ≤ (k : ℝ) * c :=
      (div_le_iff₀ hc_pos).mp (hK.trans (by exact_mod_cast hk))
    have hnk : (N : ℝ) + δ ≤ (n_k k : ℝ) := by linarith [Nat.lt_floor_add_one ((k : ℝ) * c)]
    have hm_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀_pos
    let p : ℕ → ℝ := fun i ↦ (k : ℝ) * c + (i : ℝ) / m₀ * ((n_k k : ℝ) - (k : ℝ) * c)
    have hp_ge : ∀ i ≤ m₀, (N : ℝ) + δ ≤ p i := fun i hi ↦ by
      have h0 : 0 ≤ (i : ℝ) / m₀ := by positivity
      have h1 : (i : ℝ) / m₀ ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hi)
      have hn : (n_k k : ℝ) ≤ (k : ℝ) * c := Nat.floor_le (by positivity)
      dsimp only [p]; nlinarith
    have hp_step : ∀ i < m₀, |p (i + 1) - p i| ≤ δ / 2 := fun i _ ↦ by
      have hdiff : |(n_k k : ℝ) - (k : ℝ) * c| ≤ 1 := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity)))]
        linarith [Nat.lt_floor_add_one ((k : ℝ) * c)]
      rw [show p (i + 1) - p i = ((n_k k : ℝ) - (k : ℝ) * c) / m₀ by
        dsimp only [p]; push_cast; ring, abs_div, abs_of_pos hm_pos]
      exact (div_le_div_of_nonneg_right hdiff hm_pos.le).trans (by simpa using hm₀_bound)
    have hch := hyperbolicDist_chain_le (fun i hi ↦ hg_ball (p i) (hp_ge i hi))
      (fun i hi ↦ hstep (p i) (p (i + 1)) (hp_ge i hi.le) (hp_ge (i + 1) hi) (hp_step i hi))
    have hpm : p m₀ = (n_k k : ℝ) := by dsimp only [p]; field_simp [hm_pos.ne']; ring
    rw [show p 0 = (k : ℝ) * c by simp [p], hpm, ← hψ_it k, ← hφ_it (n_k k)] at hch
    change TauCeti.hyperbolicDist (g (koenigsFun φ (ψ^[k] z₀)))
      (g (koenigsFun φ (φ^[n_k k] z₀))) ≤ C at hch; rwa [hg_koen, hg_koen] at hch
  have hineq : ∀ᶠ k in atTop, 2 * ‖u k - v k‖ ^ 2 ≤
      (Real.cosh (2 * C) - 1) * ((1 - ‖u k‖ ^ 2) * (1 - ‖v k‖ ^ 2)) :=
    hdist_bdd.mono fun k hk ↦ by
      have hP : 0 < (1 - ‖u k‖ ^ 2) * (1 - ‖v k‖ ^ 2) := mul_pos
        (by nlinarith [norm_nonneg (u k), mem_unitDisc_iff.mp (ψ^[k] z₀).2])
        (by nlinarith [norm_nonneg (v k), mem_unitDisc_iff.mp (φ^[n_k k] z₀).2])
      have hcosh := TauCeti.cosh_two_mul_hyperbolicDist
        (mem_unitDisc_iff.mp (ψ^[k] z₀).2) (mem_unitDisc_iff.mp (φ^[n_k k] z₀).2)
      have h0 := mul_nonneg two_pos.le (TauCeti.hyperbolicDist_nonneg (u k) (v k))
      have hle : Real.cosh (2 * TauCeti.hyperbolicDist (u k) (v k)) ≤ Real.cosh (2 * C) :=
        Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]; linarith)
      exact (div_le_iff₀ hP).mp (by linarith)
  have hRHS : Tendsto (fun k : ℕ ↦ (Real.cosh (2 * C) - 1) *
      ((1 - ‖u k‖ ^ 2) * (1 - ‖v k‖ ^ 2))) atTop (𝓝 0) := by
    have hu1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (h_u_lim.norm.pow 2)
    have hv1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (h_v_lim.norm.pow 2)
    rw [hψ_hyp.1.norm_denjoyWolffPoint, one_pow, sub_self] at hu1
    rw [hφ.1.norm_denjoyWolffPoint, one_pow, sub_self] at hv1
    simpa using tendsto_const_nhds.mul (hu1.mul hv1)
  have hnorm_le := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul ((h_u_lim.sub h_v_lim).norm.pow 2) (a := 2)) hRHS hineq
  exact sub_eq_zero.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))

private lemma hasAngularDerivAt_of_eqOn_hasDerivAt {f M : ℂ → ℂ} {τ d : ℂ} (hτ : ‖τ‖ = 1)
    (hEq : EqOn f M (ball 0 1)) (hM_diff : HasDerivAt M d τ) (hM_τ : M τ = τ) :
    Complex.HasAngularDerivAt f τ τ d := by
  refine Complex.hasAngularDerivAt_iff.mpr
    ⟨hτ, hτ, Complex.hasNontangentialLimit_iff.mpr fun K _ ↦ ?_⟩
  have hmono : 𝓝[stolzRegion τ K] τ ≤ 𝓝[≠] τ := nhdsWithin_mono τ fun z hz hzt ↦
    (mem_ball_zero_iff.mp (stolzRegion_subset_ball τ K hz)).ne (by rw [hzt, hτ])
  refine ((hasDerivAt_iff_tendsto_slope.mp hM_diff).mono_left hmono).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzb := stolzRegion_subset_ball τ K hz
  have hne : z - τ ≠ 0 := sub_ne_zero.mpr fun h ↦ (mem_ball_zero_iff.mp hzb).ne (by rw [h, hτ])
  rw [slope_def_field, hEq hzb, hM_τ]
  field_simp [hne, sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hne))]; ring

private lemma hasAngularDerivAt_tMap_neg_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) (haut : φ.IsAutomorphism) {c : ℝ} (hc_neg : c < 0)
    (hc_mem : (c : ℂ) ∈ koenigsShiftSemigroup φ)
    (hpos_case : ∀ {r : ℝ}, 0 < r → ∀ (hr_mem : (r : ℂ) ∈ koenigsShiftSemigroup φ),
      Complex.HasAngularDerivAt
        (tMap φ hφ.1 ⟨(r : ℂ), hr_mem⟩ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun
        (HolSelfMap.denjoyWolffPoint φ.toHolMap) (HolSelfMap.denjoyWolffPoint φ.toHolMap)
        ((Real.rpow (HolSelfMap.multiplier φ.toHolMap).re r : ℝ) : ℂ)) :
    Complex.HasAngularDerivAt
      (tMap φ hφ.1 ⟨(c : ℂ), hc_mem⟩ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun
      (HolSelfMap.denjoyWolffPoint φ.toHolMap) (HolSelfMap.denjoyWolffPoint φ.toHolMap)
      ((Real.rpow (HolSelfMap.multiplier φ.toHolMap).re c : ℝ) : ℂ) := by
  set τ := HolSelfMap.denjoyWolffPoint φ.toHolMap; set lam := (HolSelfMap.multiplier φ.toHolMap).re
  have hτ : ‖τ‖ = 1 := hφ.1.norm_denjoyWolffPoint
  obtain ⟨hlam0, _, _, _⟩ := HolSelfMap.multiplier_spec_of_isNonElliptic hφ.1
  have hneg_mem : ((-c : ℝ) : ℂ) ∈ koenigsShiftSemigroup φ := by
    rw [Complex.ofReal_neg, mem_koenigsShiftSemigroup_iff,
      koenigsDom_eq_horizStrip_of_isAutomorphism hφ.1 haut]
    intro w hw; change (w + (-c : ℂ)).im ∈ canonicalModelInterval φ; simpa using hw
  let ψ : UnivalentSelfMap unitDisc := (tMap φ hφ.1 ⟨(c : ℂ), hc_mem⟩ : UnivalentSelfMap unitDisc)
  let ψinv : UnivalentSelfMap unitDisc :=
    (tMap φ hφ.1 ⟨((-c : ℝ) : ℂ), hneg_mem⟩ : UnivalentSelfMap unitDisc)
  have hinv_lr : ∀ {r₁ r₂ : ℝ} (h₁ : (r₁ : ℂ) ∈ koenigsShiftSemigroup φ)
      (h₂ : (r₂ : ℂ) ∈ koenigsShiftSemigroup φ), r₁ + r₂ = 0 → ∀ z ∈ ball (0 : ℂ) 1,
        (tMap φ hφ.1 ⟨(r₁ : ℂ), h₁⟩ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun
          ((tMap φ hφ.1 ⟨(r₂ : ℂ), h₂⟩ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z) = z :=
    fun h₁ h₂ hr z hz ↦ by
      have hab : (tMap φ hφ.1 ⟨_, h₁⟩ : UnivalentSelfMap unitDisc) *
          (tMap φ hφ.1 ⟨_, h₂⟩ : UnivalentSelfMap unitDisc) = 1 :=
        congrArg Subtype.val ((tMap_add φ hφ.1 ⟨_, h₁⟩ ⟨_, h₂⟩).symm.trans <| by
          rw [show (⟨_, add_mem_koenigsShiftSemigroup h₁ h₂⟩ : koenigsShiftSemigroup φ) =
            ⟨0, zero_mem_koenigsShiftSemigroup φ⟩ from Subtype.ext (by
              change (_ : ℂ) + _ = 0; rw [← Complex.ofReal_add, hr, Complex.ofReal_zero]),
            tMap_zero])
      have hzu := mem_unitDisc_iff.mpr (mem_ball_zero_iff.mp hz)
      rw [HolMap.toComplexFun_apply_of_mem _ hzu, UnivalentMap.coe_toHolMap,
        HolMap.toComplexFun_apply, UnivalentMap.coe_toHolMap]
      exact congrArg Subtype.val (DFunLike.congr_fun hab ⟨z, hzu⟩)
  have hinv_left := hinv_lr hneg_mem hc_mem (neg_add_cancel c)
  have hinv_right := hinv_lr hc_mem hneg_mem (add_neg_cancel c)
  obtain ⟨u, a_c, _, hM_eq⟩ := TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
    ψ.toHolMap.differentiableOn_toComplexFun ψinv.toHolMap.differentiableOn_toComplexFun
    ψ.toHolMap.mapsTo_toComplexFun ψinv.toHolMap.mapsTo_toComplexFun hinv_left hinv_right
  let M : ℂ → ℂ := fun z ↦ (u : ℂ) * ((z - (a_c : ℂ)) / (1 - starRingEnd ℂ (a_c : ℂ) * z))
  have hEqM : EqOn ψ.toHolMap.toComplexFun M (ball (0 : ℂ) 1) := fun z hz ↦ by
    simpa [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, M] using
      hM_eq (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz))
  have hden_ne : 1 - starRingEnd ℂ (a_c : ℂ) * τ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have h1 : ‖starRingEnd ℂ (a_c : ℂ) * τ‖ = 1 := by rw [← h, norm_one]
    rw [norm_mul, Complex.norm_conj, hτ, mul_one] at h1; exact a_c.norm_lt_one.ne h1
  have hM_diff : DifferentiableAt ℂ M τ :=
    (((differentiableAt_id (x := τ)).sub_const _).div ((differentiableAt_const _).sub
      ((differentiableAt_const _).mul (differentiableAt_id (x := τ)))) hden_ne).const_mul (u : ℂ)
  have hang_inv := hpos_case (neg_pos.mpr hc_neg) hneg_mem
  have hM_τ : M τ = τ := by
    have : (𝓝[stolzRegion τ 2] τ).NeBot := stolzRegion_nhdsWithin_neBot hτ one_lt_two
    have hlim := (Complex.hasNontangentialLimit_iff.mp hang_inv.hasNontangentialLimit) 2 one_lt_two
    refine tendsto_nhds_unique ((hM_diff.continuousAt.tendsto.comp hlim).congr' ?_)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzb := stolzRegion_subset_ball τ 2 hz; dsimp only [Function.comp_apply]
    rw [← hEqM (ψinv.toHolMap.mapsTo_toComplexFun hzb), hinv_right z hzb]; rfl
  have hang_M := hasAngularDerivAt_of_eqOn_hasDerivAt hτ (fun _ _ ↦ rfl) hM_diff.hasDerivAt hM_τ
  have hcomp := hang_inv.comp
    ψinv.toHolMap.differentiableOn_toComplexFun ψinv.toHolMap.mapsTo_toComplexFun hang_M
  have hid_comp : Complex.HasAngularDerivAt (M ∘ ψinv.toHolMap.toComplexFun) τ τ 1 :=
    hasAngularDerivAt_of_eqOn_hasDerivAt hτ (fun z hz ↦ by
      dsimp only [Function.comp_apply]
      rw [← hEqM (ψinv.toHolMap.mapsTo_toComplexFun hz), hinv_right z hz]; rfl)
      (hasDerivAt_id _) rfl
  have hderivM : deriv M τ = ((Real.rpow lam c : ℝ) : ℂ) := by
    have h1 : deriv M τ = (((Real.rpow lam (-c))⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv]
      exact eq_inv_of_mul_eq_one_left (Complex.HasAngularDerivAt.unique_deriv hcomp hid_comp)
    rwa [show (Real.rpow lam (-c))⁻¹ = Real.rpow lam c by
      change (lam ^ (-c))⁻¹ = lam ^ c; rw [← Real.rpow_neg hlam0.le, neg_neg]] at h1
  exact hderivM ▸ hasAngularDerivAt_of_eqOn_hasDerivAt hτ hEqM hM_diff.hasDerivAt hM_τ

/-- **Theorem `\label{TH_isomorphism}` (angular derivative formula)**: for hyperbolic `φ` with
Denjoy--Wolff point `τ` and multiplier `λ`, `tMap φ hφ.1 c` has angular derivative `λ ^ c`
at `τ`. -/
theorem hasAngularDerivAt_tMap_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) {c : ℝ}
    (hc_mem : (c : ℂ) ∈ koenigsShiftSemigroup φ) :
    Complex.HasAngularDerivAt
      (tMap φ hφ.1 ⟨(c : ℂ), hc_mem⟩ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun
      (HolSelfMap.denjoyWolffPoint φ.toHolMap) (HolSelfMap.denjoyWolffPoint φ.toHolMap)
      ((Real.rpow (HolSelfMap.multiplier φ.toHolMap).re c : ℝ) : ℂ) := by
  have hpos_case : ∀ {r : ℝ}, 0 < r → ∀ (hr_mem : (r : ℂ) ∈ koenigsShiftSemigroup φ),
      Complex.HasAngularDerivAt
        (tMap φ hφ.1 ⟨(r : ℂ), hr_mem⟩ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun
        (HolSelfMap.denjoyWolffPoint φ.toHolMap) (HolSelfMap.denjoyWolffPoint φ.toHolMap)
        ((Real.rpow (HolSelfMap.multiplier φ.toHolMap).re r : ℝ) : ℂ) :=
      fun {r} hr_pos hr_mem ↦ by
    have hmod := koenigsFun_tMap_model_of_isHyperbolic hφ hr_pos.ne' hr_mem
    have hdw := denjoyWolffPoint_tMap_pos_of_isHyperbolic hφ hr_pos hr_mem
    have hang := HolSelfMap.hasAngularDerivAt_multiplier_of_isNonElliptic hmod.1.1
    obtain ⟨_, _, _, hmult⟩ := HolSelfMap.multiplier_spec_of_isNonElliptic hmod.1.1
    rwa [hdw, hmult, hmod.2.2, abs_of_pos hr_pos] at hang
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · exact hasAngularDerivAt_tMap_neg_of_isHyperbolic hφ (by_contra fun hnot ↦
      neg_real_notMem_koenigsShiftSemigroup_of_not_isAutomorphism hφ.1 hnot hc_neg hc_mem)
      hc_neg hc_mem hpos_case
  · have h1 : (tMap φ hφ.1 ⟨((0 : ℝ) : ℂ), hc_mem⟩ : UnivalentSelfMap unitDisc) = 1 := by simp
    change Complex.HasAngularDerivAt _ _ _
      (((HolSelfMap.multiplier φ.toHolMap).re ^ (0 : ℝ) : ℝ) : ℂ)
    rw [Real.rpow_zero, Complex.ofReal_one]
    exact hasAngularDerivAt_of_eqOn_hasDerivAt hφ.1.norm_denjoyWolffPoint (fun z hz ↦ by
      have hzu := mem_unitDisc_iff.mpr (mem_ball_zero_iff.mp hz)
      rw [h1, HolMap.toComplexFun_apply_of_mem _ hzu, UnivalentMap.coe_toHolMap]; rfl)
      (hasDerivAt_id _) rfl
  · exact hpos_case hc_pos hc_mem

/-- For hyperbolic `φ`, `tMap φ hφ.1` is surjective onto `discCentralizer φ`. -/
theorem tMap_surjective_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) : Function.Surjective (tMap φ hφ.1) := by
  rintro ⟨ψ, hψ⟩; obtain ⟨c, hc⟩ := exists_koenigsFun_comp_eq_add_real_of_isHyperbolic hφ hψ
  have hc_mem : (c : ℂ) ∈ koenigsShiftSemigroup φ :=
    mem_koenigsShiftSemigroup_iff.mpr fun _ ⟨z, hz⟩ ↦ ⟨ψ z, hz ▸ hc z⟩
  refine ⟨⟨(c : ℂ), hc_mem⟩, Subtype.ext <| UnivalentMap.ext fun z ↦ Subtype.ext ?_⟩
  exact congrArg Subtype.val (koenigsFun_injective φ <| by
    change koenigsFun φ ((tMap φ hφ.1 ⟨(c : ℂ), hc_mem⟩ : UnivalentSelfMap unitDisc) z) =
      koenigsFun φ (ψ z); rw [koenigsFun_tMap, hc z])

/-- For hyperbolic `φ`, `tMap φ hφ.1` is bijective onto `discCentralizer φ`. -/
theorem tMap_bijective_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) : Function.Bijective (tMap φ hφ.1) :=
  ⟨tMap_injective φ hφ.1, tMap_surjective_of_isHyperbolic hφ⟩

/-- Left inverse identity `sMapHyperbolic φ (tMap φ hφ.1 b) = b.1.re`. -/
@[simp] theorem sMapHyperbolic_tMap {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) (b : koenigsShiftSemigroup φ) :
    sMapHyperbolic φ (tMap φ hφ.1 b) = b.1.re := by
  have hb_eq : b.1 = (b.1.re : ℂ) :=
    Complex.ext rfl (koenigsShiftSemigroup_subset_real_of_isHyperbolic hφ b.2)
  have hc_mem : (b.1.re : ℂ) ∈ koenigsShiftSemigroup φ := hb_eq ▸ b.2
  have htb : (tMap φ hφ.1 b : UnivalentSelfMap unitDisc) =
      (tMap φ hφ.1 ⟨(b.1.re : ℂ), hc_mem⟩ : UnivalentSelfMap unitDisc) := by
    congr 2; exact Subtype.ext hb_eq
  rw [sMapHyperbolic_def, htb,
    angularDerivAt_eq_of_hasAngularDerivAt (hasAngularDerivAt_tMap_of_isHyperbolic hφ hc_mem)]
  obtain ⟨hlam0, _, _, _⟩ := HolSelfMap.multiplier_spec_of_isNonElliptic hφ.1
  change Real.log ((HolSelfMap.multiplier φ.toHolMap).re ^ b.1.re) /
    Real.log (HolSelfMap.multiplier φ.toHolMap).re = b.1.re
  rw [Real.rpow_def_of_pos hlam0, Real.log_exp, mul_div_cancel_left₀ _ (Real.log_neg hlam0 hφ.2).ne]

/-- Every value `sMapHyperbolic φ ψ` belongs to `koenigsShiftSemigroup φ`. -/
lemma sMapHyperbolic_mem_koenigsShiftSemigroup {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) (ψ : discCentralizer φ) :
    (sMapHyperbolic φ ψ : ℂ) ∈ koenigsShiftSemigroup φ := by
  obtain ⟨b, hb⟩ := tMap_surjective_of_isHyperbolic hφ ψ
  have him : b.1.im = 0 := koenigsShiftSemigroup_subset_real_of_isHyperbolic hφ b.2
  rw [← hb, sMapHyperbolic_tMap hφ b]
  exact (Complex.ext rfl him.symm : (b.1.re : ℂ) = b.1).symm ▸ b.2

/-- Right inverse identity `tMap φ hφ.1 (sMapHyperbolic φ ψ) = ψ`. -/
@[simp] theorem tMap_sMapHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) (ψ : discCentralizer φ) :
    tMap φ hφ.1 ⟨(sMapHyperbolic φ ψ : ℂ), sMapHyperbolic_mem_koenigsShiftSemigroup hφ ψ⟩ = ψ := by
  obtain ⟨b, rfl⟩ := tMap_surjective_of_isHyperbolic hφ ψ
  congr 1; exact Subtype.ext <| Complex.ext (sMapHyperbolic_tMap hφ b)
    (koenigsShiftSemigroup_subset_real_of_isHyperbolic hφ b.2).symm

/-- `sMapHyperbolic φ` is a semigroup homomorphism `(discCentralizer φ, *) → (ℝ, +)`. -/
theorem sMapHyperbolic_mul {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) (ψ₁ ψ₂ : discCentralizer φ) :
    sMapHyperbolic φ (ψ₁ * ψ₂) = sMapHyperbolic φ ψ₁ + sMapHyperbolic φ ψ₂ := by
  obtain ⟨b₁, rfl⟩ := tMap_surjective_of_isHyperbolic hφ ψ₁
  obtain ⟨b₂, rfl⟩ := tMap_surjective_of_isHyperbolic hφ ψ₂
  rw [← tMap_add φ hφ.1, sMapHyperbolic_tMap hφ, sMapHyperbolic_tMap hφ, sMapHyperbolic_tMap hφ,
    Complex.add_re]

/-- `sMapHyperbolic φ 1 = 0`. -/
@[simp] theorem sMapHyperbolic_one {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) : sMapHyperbolic φ 1 = 0 := by
  rw [← tMap_zero φ hφ.1, sMapHyperbolic_tMap hφ]; simp

@[simp] theorem sMapHyperbolic_eq_zero_iff {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) {ψ : discCentralizer φ} :
    sMapHyperbolic φ ψ = 0 ↔ ψ = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ h1 ▸ sMapHyperbolic_one hφ⟩
  rw [← tMap_sMapHyperbolic hφ ψ, ← tMap_zero φ hφ.1]; congr 1; exact Subtype.ext (by simp [h0])

/-- **Theorem `\label{TH_isomorphism}`**: for hyperbolic `φ`, `tMap` is a homeomorphic semigroup
isomorphism `koenigsShiftSemigroup φ ≃ₜ discCentralizer φ` with inverse `sMapHyperbolic`. -/
@[expose] def centralizerHomeomorph_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) :
    koenigsShiftSemigroup φ ≃ₜ discCentralizer φ where
  toFun := tMap φ hφ.1
  invFun ψ := ⟨(sMapHyperbolic φ ψ : ℂ), sMapHyperbolic_mem_koenigsShiftSemigroup hφ ψ⟩
  left_inv b := Subtype.ext <| Complex.ext (sMapHyperbolic_tMap hφ b)
    (koenigsShiftSemigroup_subset_real_of_isHyperbolic hφ b.2).symm
  right_inv ψ := tMap_sMapHyperbolic hφ ψ
  continuous_toFun := continuous_tMap φ hφ.1
  continuous_invFun := continuous_iff_isClosed.mpr fun X hX ↦ by
    have hpre : (fun ψ : discCentralizer φ ↦
        (⟨(sMapHyperbolic φ ψ : ℂ), sMapHyperbolic_mem_koenigsShiftSemigroup hφ ψ⟩ :
          koenigsShiftSemigroup φ)) ⁻¹' X = Subtype.val ⁻¹' ((fun b : koenigsShiftSemigroup φ ↦
        (tMap φ hφ.1 b : UnivalentSelfMap unitDisc)) '' X) := by
      ext ψ; refine ⟨fun h ↦ ⟨_, h, congrArg Subtype.val (tMap_sMapHyperbolic hφ ψ)⟩, ?_⟩
      rintro ⟨b, hbX, h⟩; obtain rfl : ψ = tMap φ hφ.1 b := Subtype.ext h.symm
      change (⟨(sMapHyperbolic φ (tMap φ hφ.1 b) : ℂ),
        sMapHyperbolic_mem_koenigsShiftSemigroup hφ _⟩ : koenigsShiftSemigroup φ) ∈ X
      rwa [show (⟨(sMapHyperbolic φ (tMap φ hφ.1 b) : ℂ),
          sMapHyperbolic_mem_koenigsShiftSemigroup hφ _⟩ : koenigsShiftSemigroup φ) = b from
        Subtype.ext (Complex.ext (sMapHyperbolic_tMap hφ b)
          (koenigsShiftSemigroup_subset_real_of_isHyperbolic hφ b.2).symm)]
    rw [hpre]; exact (isClosed_image_tMap φ hφ.1 hX).preimage continuous_subtype_val

/-- Continuity of `sMapHyperbolic φ : discCentralizer φ → ℝ` for hyperbolic `φ`. -/
@[continuity] theorem continuous_sMapHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) : Continuous (sMapHyperbolic φ) :=
  (Complex.continuous_re.comp continuous_subtype_val).comp
    (centralizerHomeomorph_of_isHyperbolic hφ).continuous_invFun

/-- **Theorem `\label{TH_isomorphism}`**: if `φ` is a hyperbolic automorphism, then
`koenigsShiftSemigroup φ = ℝ` (viewed in `ℂ`). -/
theorem koenigsShiftSemigroup_eq_real_of_isHyperbolic_isAutomorphism
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsHyperbolic φ.toHolMap)
    (haut : φ.IsAutomorphism) : koenigsShiftSemigroup φ = {c : ℂ | c.im = 0} := by
  ext c; refine ⟨koenigsShiftSemigroup_subset_real_of_isHyperbolic hφ, fun hc_im ↦ ?_⟩
  rw [mem_koenigsShiftSemigroup_iff, koenigsDom_eq_horizStrip_of_isAutomorphism hφ.1 haut]
  intro w hw; change (w + c).im ∈ canonicalModelInterval φ
  simpa [show c.im = 0 from hc_im] using hw

/-- **Theorem `\label{TH_isomorphism}`**: if `φ` is hyperbolic and not an automorphism, then
`koenigsShiftSemigroup φ ⊆ [0, ∞)` (viewed in `ℂ`). -/
theorem koenigsShiftSemigroup_subset_nonneg_of_not_isAutomorphism
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsHyperbolic φ.toHolMap)
    (hnot : ¬ φ.IsAutomorphism) : koenigsShiftSemigroup φ ⊆ Complex.ofReal '' Ici 0 := by
  intro c hc; have him : c.im = 0 := koenigsShiftSemigroup_subset_real_of_isHyperbolic hφ hc
  refine ⟨c.re, by_contra fun hnot_nn ↦ neg_real_notMem_koenigsShiftSemigroup_of_not_isAutomorphism
    hφ.1 hnot (lt_of_not_ge hnot_nn)
    (by rwa [show (c.re : ℂ) = c from Complex.ext rfl him.symm]), Complex.ext rfl him.symm⟩

/-! ### Characterizations, Rigidity, Dichotomies, and Realization (`PROP_reciprocal`) -/

/-- **Remark `\label{RM_hyperb-character-in-term-of-the-model}` (A)**: centralizer of a
hyperbolic automorphism equals `{h⁻¹ ∘ (w ↦ w + c) ∘ h | c : ℝ}`. -/
theorem mem_discCentralizer_iff_shift_of_isHyperbolic_isAutomorphism
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsHyperbolic φ.toHolMap)
    (haut : φ.IsAutomorphism) (ψ : UnivalentSelfMap unitDisc) :
    ψ ∈ discCentralizer φ ↔
      ∃ c : ℝ, ψ = (tMap φ hφ.1 ⟨(c : ℂ),
        (koenigsShiftSemigroup_eq_real_of_isHyperbolic_isAutomorphism hφ haut).ge
          (Complex.ofReal_im c)⟩ : UnivalentSelfMap unitDisc) := by
  refine ⟨fun hψ ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ (tMap φ hφ.1 _).2⟩
  obtain ⟨b, hb⟩ := tMap_surjective_of_isHyperbolic hφ ⟨ψ, hψ⟩
  exact ⟨b.1.re, by rw [show (⟨(b.1.re : ℂ),
    (koenigsShiftSemigroup_eq_real_of_isHyperbolic_isAutomorphism hφ haut).ge
      (Complex.ofReal_im b.1.re)⟩ : koenigsShiftSemigroup φ) = b from Subtype.ext
    (Complex.ext rfl (koenigsShiftSemigroup_subset_real_of_isHyperbolic hφ b.2).symm), hb]⟩

/-- **Remark `\label{RM_hyperb-character-in-term-of-the-model}` (B)**: centralizer of a
non-automorphism hyperbolic map equals `{h⁻¹ ∘ (w ↦ w + c) ∘ h | 0 ≤ c, Ω + c ⊆ Ω}`. -/
theorem mem_discCentralizer_iff_shift_of_isHyperbolic_not_isAutomorphism
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsHyperbolic φ.toHolMap)
    (hnot : ¬ φ.IsAutomorphism) (ψ : UnivalentSelfMap unitDisc) :
    ψ ∈ discCentralizer φ ↔
      ∃ c : ℝ, 0 ≤ c ∧ ∃ hc : (c : ℂ) ∈ koenigsShiftSemigroup φ,
        ψ = (tMap φ hφ.1 ⟨(c : ℂ), hc⟩ : UnivalentSelfMap unitDisc) := by
  refine ⟨fun hψ ↦ ?_, fun ⟨c, _, hc, h⟩ ↦ h ▸ (tMap φ hφ.1 ⟨(c : ℂ), hc⟩).2⟩
  obtain ⟨b, hb⟩ := tMap_surjective_of_isHyperbolic hφ ⟨ψ, hψ⟩
  obtain ⟨c, hc0, hceq⟩ := koenigsShiftSemigroup_subset_nonneg_of_not_isAutomorphism hφ hnot b.2
  exact ⟨c, hc0, hceq ▸ b.2, by rw [show (⟨(c : ℂ), hceq ▸ b.2⟩ : koenigsShiftSemigroup φ) = b
    from Subtype.ext hceq, hb]⟩

/-- **Bracci--Tauraso--Vlacci Rigidity Remark**: if `φ` is hyperbolic with Denjoy--Wolff point `τ`
and `ψ ∈ discCentralizer φ` satisfies `ψ'(τ) = φ'(τ)`, then `ψ = φ`. -/
theorem eq_of_mem_discCentralizer_of_angularDeriv_eq
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsHyperbolic φ.toHolMap)
    {ψ : UnivalentSelfMap unitDisc} (hψ : ψ ∈ discCentralizer φ)
    (hderiv : angularDerivAt ψ.toHolMap (HolSelfMap.denjoyWolffPoint φ.toHolMap) =
      HolSelfMap.multiplier φ.toHolMap) : ψ = φ := by
  obtain ⟨hlam0, _, _, _⟩ := HolSelfMap.multiplier_spec_of_isNonElliptic hφ.1
  have hs1 : sMapHyperbolic φ ⟨ψ, hψ⟩ = 1 := by
    rw [sMapHyperbolic_def, hderiv, div_self (Real.log_neg hlam0 hφ.2).ne]
  have h1 : (tMap φ hφ.1 ⟨(sMapHyperbolic φ ⟨ψ, hψ⟩ : ℂ),
      sMapHyperbolic_mem_koenigsShiftSemigroup hφ ⟨ψ, hψ⟩⟩ : UnivalentSelfMap unitDisc) = ψ :=
    congrArg Subtype.val (tMap_sMapHyperbolic hφ ⟨ψ, hψ⟩)
  rw [← h1, show (⟨(sMapHyperbolic φ ⟨ψ, hψ⟩ : ℂ),
      sMapHyperbolic_mem_koenigsShiftSemigroup hφ ⟨ψ, hψ⟩⟩ : koenigsShiftSemigroup φ) =
      ⟨1, one_mem_koenigsShiftSemigroup hφ.1⟩ from Subtype.ext (by simp [hs1]), tMap_one φ hφ.1]

/-- **Proposition `\label{Prop:equalcentralizer}` and homothety remark**: for hyperbolic `φ` and
`ψ ∈ discCentralizer φ \ {1}`, `ψ` is hyperbolic, `discCentralizer ψ = discCentralizer φ`, and
`koenigsShiftSemigroup φ = sMapHyperbolic φ ⟨ψ, hψ⟩ • koenigsShiftSemigroup ψ`. -/
theorem discCentralizer_eq_of_mem_discCentralizer_ne_one
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsHyperbolic φ.toHolMap)
    {ψ : UnivalentSelfMap unitDisc} (hψ : ψ ∈ discCentralizer φ) (hψ_ne : ψ ≠ 1) :
    HolSelfMap.IsHyperbolic ψ.toHolMap ∧ discCentralizer ψ = discCentralizer φ ∧
      koenigsShiftSemigroup φ = sMapHyperbolic φ ⟨ψ, hψ⟩ • koenigsShiftSemigroup ψ := by
  set b : ℝ := sMapHyperbolic φ ⟨ψ, hψ⟩
  have hb_ne : b ≠ 0 :=
    fun h0 ↦ hψ_ne (congrArg Subtype.val ((sMapHyperbolic_eq_zero_iff hφ).mp h0))
  have hb_mem := sMapHyperbolic_mem_koenigsShiftSemigroup hφ ⟨ψ, hψ⟩
  have hψ_eq : ψ = (tMap φ hφ.1 ⟨(b : ℂ), hb_mem⟩ : UnivalentSelfMap unitDisc) :=
    congrArg Subtype.val (tMap_sMapHyperbolic hφ ⟨ψ, hψ⟩).symm
  obtain ⟨hψ_hyp, hkoen, _⟩ := by
    have := koenigsFun_tMap_model_of_isHyperbolic hφ hb_ne hb_mem; rwa [← hψ_eq] at this
  have hbℂ : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_ne
  refine ⟨hψ_hyp, ?_, ?_⟩
  · ext χ; refine ⟨fun hχ ↦ ?_, fun hχ ↦ ?_⟩
    · obtain ⟨r, hr⟩ := exists_koenigsFun_comp_eq_add_real_of_isHyperbolic hψ_hyp hχ
      rw [mem_discCentralizer_iff_forall]; intro z; apply koenigsFun_injective φ
      have hkz : ∀ u : unitDisc, koenigsFun φ (χ u) = koenigsFun φ u + (b : ℂ) * (r : ℂ) :=
        fun u ↦ by have := congrArg ((b : ℂ) * ·) (hr u); rwa [hkoen (χ u), hkoen u,
          mul_div_cancel₀ _ hbℂ, mul_add, mul_div_cancel₀ _ hbℂ] at this
      rw [koenigsFun_intertwine_of_isNonElliptic hφ.1, hkz z, hkz (φ z),
        koenigsFun_intertwine_of_isNonElliptic hφ.1]; ring
    · obtain ⟨r, hr⟩ := exists_koenigsFun_comp_eq_add_real_of_isHyperbolic hφ hχ
      rw [mem_discCentralizer_iff_forall]; intro z; apply koenigsFun_injective ψ
      have hkz : ∀ u : unitDisc, koenigsFun ψ (χ u) = koenigsFun ψ u + (r : ℂ) / (b : ℂ) :=
        fun u ↦ by rw [hkoen (χ u), hkoen u, hr u, add_div]
      rw [koenigsFun_intertwine_of_isNonElliptic hψ_hyp.1, hkz z, hkz (ψ z),
        koenigsFun_intertwine_of_isNonElliptic hψ_hyp.1]; ring
  · ext x; simp only [Set.mem_smul_set, Complex.real_smul]; constructor
    · intro hx; refine ⟨x / (b : ℂ), mem_koenigsShiftSemigroup_iff.mpr fun _ ⟨z, hz⟩ ↦ ?_,
        mul_div_cancel₀ _ hbℂ⟩
      obtain ⟨w, hw⟩ := mem_koenigsShiftSemigroup_iff.mp hx _ ⟨z, rfl⟩
      exact ⟨w, by rw [hkoen w, hw, ← hz, hkoen z, add_div]⟩
    · rintro ⟨y, hy, rfl⟩; refine mem_koenigsShiftSemigroup_iff.mpr fun _ ⟨z, hz⟩ ↦ ?_
      obtain ⟨w, hw⟩ := mem_koenigsShiftSemigroup_iff.mp hy _ ⟨z, rfl⟩
      have h1 := congrArg ((b : ℂ) * ·) hw
      rw [hkoen w, hkoen z, mul_div_cancel₀ _ hbℂ, mul_add, mul_div_cancel₀ _ hbℂ] at h1
      exact ⟨w, by rwa [← hz]⟩

private lemma isHolomorphicSemigroup_of_continuous_hom {Φ : ℝ → UnivalentSelfMap unitDisc}
    (hcont : Continuous Φ) (h0 : Φ 0 = 1) (hadd : ∀ s t : ℝ, Φ (s + t) = Φ s * Φ t) :
    Complex.IsHolomorphicSemigroup (fun t z ↦ (Φ t).toHolMap.toComplexFun z) :=
  Complex.isHolomorphicSemigroup_iff.mpr
    ⟨fun t _ ↦ ⟨(Φ t).differentiableOn_toComplexFun, (Φ t).mapsTo_toComplexFun⟩,
     fun z hz ↦ by
       have hzu := mem_unitDisc_iff.mpr (mem_ball_zero_iff.mp hz); dsimp only
       rw [h0, HolMap.toComplexFun_apply_of_mem _ hzu, UnivalentMap.coe_toHolMap]; rfl,
     fun t _ s _ z hz ↦ by
       have hzu := mem_unitDisc_iff.mpr (mem_ball_zero_iff.mp hz); dsimp only [Function.comp_apply]
       rw [hadd t s, HolMap.toComplexFun_apply_of_mem _ hzu, UnivalentMap.coe_toHolMap,
         UnivalentSelfMap.mul_apply, HolMap.toComplexFun_apply_of_mem _ hzu,
         UnivalentMap.coe_toHolMap, HolMap.toComplexFun_apply, UnivalentMap.coe_toHolMap],
     by have htend : Tendsto Φ (𝓝[≥] 0) (𝓝 (1 : UnivalentSelfMap unitDisc)) :=
          h0 ▸ (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        rw [UnivalentMap.tendsto_univalentMap_iff_tendstoLocallyUniformlyOn
          isOpen_unitDisc] at htend
        exact htend.congr_right fun z hz ↦ by rw [UnivalentMap.toComplexFun_apply_of_mem _ hz]; rfl⟩

/-- **Proposition `\label{Pro:hyp-dichotomy}` (1)**: a hyperbolic automorphism `φ` embeds in a
unique continuous one-parameter group `(Φ t)_{t : ℝ}` in `UnivalentSelfMap unitDisc`, and
`discCentralizer φ = Set.range Φ`. -/
theorem isAutomorphism_hyperbolic_unique_group {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) (haut : φ.IsAutomorphism) :
    (∃! Φ : ℝ → UnivalentSelfMap unitDisc,
      Continuous Φ ∧ Φ 0 = 1 ∧ (∀ s t : ℝ, Φ (s + t) = Φ s * Φ t) ∧ Φ 1 = φ) ∧
    (∀ Φ : ℝ → UnivalentSelfMap unitDisc,
      Continuous Φ → Φ 0 = 1 → (∀ s t : ℝ, Φ (s + t) = Φ s * Φ t) → Φ 1 = φ →
      (discCentralizer φ : Set (UnivalentSelfMap unitDisc)) = Set.range Φ) := by
  have hreal : ∀ t : ℝ, (t : ℂ) ∈ koenigsShiftSemigroup φ := fun t ↦
    (koenigsShiftSemigroup_eq_real_of_isHyperbolic_isAutomorphism hφ haut).ge (Complex.ofReal_im t)
  let Φ₀ : ℝ → UnivalentSelfMap unitDisc :=
    fun t ↦ (tMap φ hφ.1 ⟨(t : ℂ), hreal t⟩ : UnivalentSelfMap unitDisc)
  have hΦ₀_cont : Continuous Φ₀ := continuous_subtype_val.comp
    ((continuous_tMap φ hφ.1).comp (Complex.continuous_ofReal.subtype_mk hreal))
  have hΦ₀_zero : Φ₀ 0 = 1 := congrArg Subtype.val (tMap_zero φ hφ.1)
  have hΦ₀_add : ∀ s t : ℝ, Φ₀ (s + t) = Φ₀ s * Φ₀ t := fun s t ↦ by
    simpa [Φ₀, Complex.ofReal_add] using
      congrArg Subtype.val (tMap_add φ hφ.1 ⟨(s : ℂ), hreal s⟩ ⟨(t : ℂ), hreal t⟩)
  have hΦ₀_one : Φ₀ 1 = φ := by simpa [Φ₀] using tMap_one φ hφ.1
  have huniq : ∀ Φ : ℝ → UnivalentSelfMap unitDisc,
      Continuous Φ → Φ 0 = 1 → (∀ s t : ℝ, Φ (s + t) = Φ s * Φ t) → Φ 1 = φ → Φ = Φ₀ := by
    intro Φ hcont h0 hadd h1
    have hpos : ∀ {t : ℝ} (ht : 0 ≤ t), Φ t = Φ₀ t := fun {t} ht ↦ by
      have heq := semigroupSelfMap_eq_of_one_eq hφ.1
        (isHolomorphicSemigroup_of_continuous_hom hcont h0 hadd)
        (isHolomorphicSemigroup_of_continuous_hom hΦ₀_cont hΦ₀_zero hΦ₀_add)
        (UnivalentMap.ext fun z ↦ Subtype.ext <| by simp [coe_semigroupSelfMap, h1])
        (UnivalentMap.ext fun z ↦ Subtype.ext <| by simp [coe_semigroupSelfMap, hΦ₀_one]) ht
      exact UnivalentMap.ext fun z ↦ Subtype.ext <| by
        simpa [coe_semigroupSelfMap] using congrArg Subtype.val (DFunLike.congr_fun heq z)
    funext t; rcases le_or_gt 0 t with ht | ht
    · exact hpos ht
    · rw [← mul_one (Φ t), ← hΦ₀_zero, ← neg_add_cancel t, hΦ₀_add, ← mul_assoc,
        ← hpos (neg_pos.mpr ht).le, ← hadd, add_neg_cancel, h0, one_mul]
  refine ⟨⟨Φ₀, ⟨hΦ₀_cont, hΦ₀_zero, hΦ₀_add, hΦ₀_one⟩, fun Φ ⟨hc, h0, ha, h1⟩ ↦
      huniq Φ hc h0 ha h1⟩, fun Φ hc h0 ha h1 ↦ ?_⟩
  rw [huniq Φ hc h0 ha h1]; ext ψ
  exact (mem_discCentralizer_iff_shift_of_isHyperbolic_isAutomorphism hφ haut ψ).trans
    ⟨fun ⟨c, h⟩ ↦ ⟨c, h.symm⟩, fun ⟨c, h⟩ ↦ ⟨c, h.symm⟩⟩

private lemma semigroupSelfMap_mem_discCentralizer {Φ : ℝ → ℂ → ℂ}
    (hΦ : Complex.IsHolomorphicSemigroup Φ) {t : ℝ} (ht : 0 ≤ t) :
    semigroupSelfMap hΦ ht ∈ discCentralizer (semigroupSelfMap hΦ zero_le_one) := by
  rw [mem_discCentralizer_iff]; ext z; simp only [UnivalentSelfMap.mul_apply, coe_semigroupSelfMap]
  rw [← hΦ.add_apply zero_le_one ht z.2, ← hΦ.add_apply ht zero_le_one z.2, add_comm]

/-- **Proposition `\label{Pro:hyp-dichotomy}` (2, equivalence)**: for non-automorphism hyperbolic
`φ`, `1` is an accumulation point of `discCentralizer φ` iff `φ` is embeddable. -/
theorem accPt_one_discCentralizer_iff_isEmbeddable_of_isHyperbolic_not_aut
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsHyperbolic φ.toHolMap)
    (hnot : ¬ φ.IsAutomorphism) :
    AccPt (1 : UnivalentSelfMap unitDisc)
        (𝓟 (discCentralizer φ : Set (UnivalentSelfMap unitDisc))) ↔ IsEmbeddable φ := by
  constructor
  · intro hacc; let e := centralizerHomeomorph_of_isHyperbolic hφ
    have he0 : e ⟨0, zero_mem_koenigsShiftSemigroup φ⟩ = (1 : discCentralizer φ) :=
      Subtype.ext (congrArg Subtype.val (tMap_zero φ hφ.1))
    have hex_small : ∀ ε : ℝ, 0 < ε →
        ∃ r : ℝ, 0 < r ∧ r < ε ∧ (r : ℂ) ∈ koenigsShiftSemigroup φ := fun ε hε ↦ by
      obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp
        (e.isOpen_image.mpr (isOpen_ball.preimage continuous_subtype_val))
      have h1U : (1 : UnivalentSelfMap unitDisc) ∈ U := by
        change (1 : discCentralizer φ) ∈ Subtype.val ⁻¹' U; rw [hU_eq, ← he0]
        exact ⟨⟨0, zero_mem_koenigsShiftSemigroup φ⟩,
          show (0 : ℂ) ∈ ball (0 : ℂ) ε from mem_ball_self hε, rfl⟩
      obtain ⟨ψ, ⟨hψU, hψ_cent⟩, hψ_ne⟩ := accPt_iff_nhds.mp hacc U (hU_open.mem_nhds h1U)
      obtain ⟨b, hbB, hbe⟩ := show (⟨ψ, hψ_cent⟩ : discCentralizer φ) ∈ e ''
        (Subtype.val ⁻¹' ball (0 : ℂ) ε) by rwa [← hU_eq]
      obtain ⟨r, hr0, hr_eq⟩ :=
        koenigsShiftSemigroup_subset_nonneg_of_not_isAutomorphism hφ hnot b.2
      have hne0 : r ≠ 0 := by
        rintro rfl; rw [show b = ⟨0, zero_mem_koenigsShiftSemigroup φ⟩ from
          Subtype.ext (by simpa using hr_eq.symm), he0] at hbe
        exact hψ_ne (congrArg Subtype.val hbe.symm)
      refine ⟨r, lt_of_le_of_ne hr0 (Ne.symm hne0), ?_, hr_eq ▸ b.2⟩
      have hball : b.1 ∈ ball (0 : ℂ) ε := hbB
      rwa [← hr_eq, Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg hr0] at hball
    have hshift_nonneg : ∀ t : ℝ, 0 ≤ t → (t : ℂ) ∈ koenigsShiftSemigroup φ := fun t ht ↦ by
      choose b hb_pos hb_lt hb_mem using fun n : ℕ ↦ hex_small (1 / ((n : ℝ) + 1)) (by positivity)
      let k : ℕ → ℕ := fun n ↦ Nat.floor (t / b n)
      have htend : Tendsto (fun n : ℕ ↦ (k n : ℂ) * (b n : ℂ)) atTop (𝓝 (t : ℂ)) := by
        rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have h1 := (le_div_iff₀ (hb_pos n)).mp (Nat.floor_le (div_nonneg ht (hb_pos n).le))
        have h2 := (div_lt_iff₀ (hb_pos n)).mp (Nat.lt_floor_add_one (t / b n))
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.dist_eq, ← Complex.ofReal_sub,
          Complex.norm_real, norm_sub_rev, Real.norm_of_nonneg (sub_nonneg.mpr h1)]
        have hle2 : b n < 1 / ((N : ℝ) + 1) := (hb_lt n).trans_le <|
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        linarith
      exact (isClosed_koenigsShiftSemigroup φ).mem_of_tendsto htend
        (Eventually.of_forall fun n ↦ nsmul_mem_koenigsShiftSemigroup (hb_mem n) (k n))
    exact (isEmbeddable_iff_starlike_koenigsDom hφ.1).mpr fun w hw t ht ↦
      mem_koenigsShiftSemigroup_iff.mp (hshift_nonneg t ht) w hw
  · rintro ⟨Φ, hΦ, rfl⟩; have hne := isNonEllipticSemigroup_of_isNonElliptic_one hΦ hφ.1
    rw [accPt_iff_nhds]; intro U hU; obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      Metric.mem_nhdsWithin_iff.mp ((tendsto_semigroupSelfMap_zero_one hΦ).eventually hU)
    set t : ℝ := min (δ / 2) 1; have ht_pos : 0 < t := lt_min (half_pos hδ_pos) one_pos
    have hUt : semigroupSelfMap hΦ ht_pos.le ∈ U := by simpa [ht_pos.le] using hδ_sub ⟨by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos), ht_pos.le⟩
    exact ⟨_, ⟨hUt, semigroupSelfMap_mem_discCentralizer hΦ ht_pos.le⟩, fun h1 ↦
      (isNonElliptic_semigroupSelfMap_of_isNonEllipticSemigroup hne ht_pos).ne_one
        (by rw [h1]; rfl)⟩

/-- **Proposition `\label{Pro:hyp-dichotomy}` (2, full dichotomy)**: for non-automorphism
hyperbolic `φ`, either `1` is isolated in `discCentralizer φ` and `φ` is not embeddable, or
`φ` embeds in a unique continuous semigroup `Φ` with `discCentralizer φ = {Φ_t | t ≥ 0}`. -/
theorem hyperbolic_not_isAutomorphism_dichotomy {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) (hnot : ¬ φ.IsAutomorphism) :
    Xor
      (¬ AccPt (1 : UnivalentSelfMap unitDisc)
          (𝓟 (discCentralizer φ : Set (UnivalentSelfMap unitDisc))) ∧ ¬ IsEmbeddable φ)
      (∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ),
        semigroupSelfMap hΦ zero_le_one = φ ∧
        (∀ (Φ' : ℝ → ℂ → ℂ) (hΦ' : Complex.IsHolomorphicSemigroup Φ'),
          semigroupSelfMap hΦ' zero_le_one = φ →
          ∀ {t : ℝ} (ht : 0 ≤ t), semigroupSelfMap hΦ' ht = semigroupSelfMap hΦ ht) ∧
        (discCentralizer φ : Set (UnivalentSelfMap unitDisc)) =
          {ψ | ∃ (t : ℝ) (ht : 0 ≤ t), ψ = semigroupSelfMap hΦ ht}) := by
  have hequiv := accPt_one_discCentralizer_iff_isEmbeddable_of_isHyperbolic_not_aut hφ hnot
  by_cases hacc : AccPt (1 : UnivalentSelfMap unitDisc)
      (𝓟 (discCentralizer φ : Set (UnivalentSelfMap unitDisc)))
  · right; refine ⟨?_, fun ⟨hn, _⟩ ↦ hn hacc⟩
    obtain ⟨Φ, hΦ, hone⟩ := hequiv.mp hacc
    have hne := isNonEllipticSemigroup_of_isNonElliptic_one hΦ (hone ▸ hφ.1)
    refine ⟨Φ, hΦ, hone,
      fun Φ' hΦ' hone' t ht ↦ semigroupSelfMap_eq_of_one_eq hφ.1 hΦ' hΦ hone' hone ht, ?_⟩
    ext ψ; refine ⟨fun hψ ↦ ?_, fun ⟨t, ht, h⟩ ↦ ?_⟩
    · obtain ⟨c, hc0, _, hψ_eq⟩ :=
        (mem_discCentralizer_iff_shift_of_isHyperbolic_not_isAutomorphism hφ hnot ψ).mp hψ
      refine ⟨c, hc0, UnivalentMap.ext fun z ↦ Subtype.ext <| congrArg Subtype.val <|
        koenigsFun_injective φ ?_⟩
      have h1 := koenigsFun_semigroup_intertwine hne hc0 z
      rw [hone] at h1; rw [hψ_eq, koenigsFun_tMap, h1]
    · subst h; change semigroupSelfMap hΦ ht ∈ discCentralizer φ
      rw [← hone]; exact semigroupSelfMap_mem_discCentralizer hΦ ht
  · left; exact ⟨⟨hacc, fun hemb ↦ hacc (hequiv.mpr hemb)⟩,
      fun ⟨Φ, hΦ, hone, _⟩ ↦ hacc (hequiv.mpr ⟨Φ, hΦ, hone⟩)⟩

private lemma isSimplyConnected_slitStrip {A : Set ℝ} (hA_closed : IsClosed A) :
    let bad : Set ℂ := {w : ℂ | -w.re ∈ A ∧ w.im ∈ Icc (0 : ℝ) (1 / 2)}
    let Ω : Set ℂ := horizStrip (Ioo 0 1) \ bad
    IsOpen Ω ∧ IsConnected Ω ∧ IsSimplyConnected Ω := by
  intro bad Ω
  have hΩ_open : IsOpen Ω := (isOpen_horizStrip isOpen_Ioo).sdiff
    ((hA_closed.prod isClosed_Icc).preimage
      (Complex.continuous_re.neg.prodMk Complex.continuous_im))
  have hΩ_conn : IsConnected Ω := by
    let U : Set ℂ := horizStrip (Ioo (1 / 2 : ℝ) 1)
    have hU_sub : U ⊆ Ω := fun w (hw : w.im ∈ Ioo (1 / 2 : ℝ) 1) ↦
      ⟨⟨by linarith [hw.1], hw.2⟩, fun ⟨_, him⟩ ↦ by linarith [hw.1, him.2]⟩
    have hseg : ∀ w ∈ Ω, ∃ S ⊆ Ω, w ∈ S ∧ ((w.re : ℂ) + ((3 / 4 : ℝ) : ℂ) * I ∈ S ∩ U) ∧
        IsPreconnected S := fun w hw ↦ by
      refine ⟨(fun y : ℝ ↦ (w.re : ℂ) + (y : ℂ) * I) ''
          Icc (min w.im (3 / 4)) (max w.im (3 / 4)),
        ?_, ⟨w.im, ⟨min_le_left _ _, le_max_left _ _⟩, by apply Complex.ext <;> simp⟩,
        ⟨⟨3 / 4, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩,
          by change ((w.re : ℂ) + ((3 / 4 : ℝ) : ℂ) * I).im ∈ Ioo (1 / 2 : ℝ) 1; simp; norm_num⟩,
        isPreconnected_Icc.image _
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn⟩
      rintro _ ⟨y, hy, rfl⟩
      have hy_im : ((w.re : ℂ) + (y : ℂ) * I).im = y := by simp
      refine ⟨by change ((w.re : ℂ) + (y : ℂ) * I).im ∈ Ioo 0 1; rw [hy_im]
                 exact ⟨(lt_min hw.1.1 (by norm_num)).trans_le hy.1,
                   hy.2.trans_lt (max_lt hw.1.2 (by norm_num))⟩,
        fun ⟨hre, him⟩ ↦ hw.2 ⟨by simpa using hre, ⟨hw.1.1.le, ?_⟩⟩⟩
      by_contra hgt; push Not at hgt; rw [hy_im] at him
      linarith [(lt_min hgt (by norm_num)).trans_le hy.1, him.2]
    refine ⟨⟨((3 / 4 : ℝ) : ℂ) * I,
        hU_sub (by change (((3 / 4 : ℝ) : ℂ) * I).im ∈ Ioo (1 / 2 : ℝ) 1; simp; norm_num)⟩,
      isPreconnected_of_forall_pair fun x hx y hy ↦ ?_⟩
    obtain ⟨Sx, hSx, hxS, ⟨hxmid, hxU⟩, hSxc⟩ := hseg x hx
    obtain ⟨Sy, hSy, hyS, ⟨hymid, hyU⟩, hSyc⟩ := hseg y hy
    exact ⟨Sx ∪ U ∪ Sy, union_subset (union_subset hSx hU_sub) hSy, Or.inl (Or.inl hxS),
      Or.inr hyS, (hSxc.union _ hxmid hxU
        (convex_horizStrip (convex_Ioo _ _)).isPreconnected).union _ (Or.inr hyU) hymid hSyc⟩
  have hΩ_sc : IsSimplyConnected Ω := by
    refine TauCeti.isSimplyConnected_of_filledHull_subset hΩ_open hΩ_conn fun z hz ↦ ?_
    by_contra hzΩ
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (TauCeti.mem_filledHull_iff.mp hz)
    have hray : ∀ f : ℝ → ℂ, Continuous f → f 0 = z → (∀ t : ℝ, 0 ≤ t → f t ∈ Ωᶜ) →
        (∀ t : ℝ, 0 ≤ t → t - ‖z‖ ≤ ‖f t‖) → False := fun f hf hf0 hcomp hnorm ↦ by
      have hsub := (isPreconnected_Ici.image f hf.continuousOn).subset_connectedComponentIn
        ⟨0, le_rfl, hf0⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hcomp t ht)
      set t₀ : ℝ := max (C + ‖z‖ + 1) 0
      linarith [hC (f t₀) (hsub ⟨t₀, le_max_right _ _, rfl⟩), hnorm t₀ (le_max_right _ _),
        le_max_left (C + ‖z‖ + 1) 0]
    by_cases him1 : 1 ≤ z.im
    · exact hray (fun t ↦ z + (t : ℂ) * I)
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) (by simp)
        (fun t _ hmem ↦ by
          have hlt := hmem.1; change (z + (t : ℂ) * I).im ∈ Ioo 0 1 at hlt
          rw [show (z + (t : ℂ) * I).im = z.im + t by simp] at hlt
          linarith [hlt.2])
        fun t ht ↦ by have h1 := norm_sub_norm_le ((t : ℂ) * I) (-z); rwa [sub_neg_eq_add, add_comm,
          norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg ht] at h1
    · exact hray (fun t ↦ z - (t : ℂ) * I)
        (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)) (by simp)
        (fun t ht hmem ↦ by
          have hlt := hmem.1; change (z - (t : ℂ) * I).im ∈ Ioo 0 1 at hlt
          rw [show (z - (t : ℂ) * I).im = z.im - t by simp] at hlt
          have hz_bad : z ∈ bad := by_contra fun hnb ↦
            hzΩ ⟨⟨by linarith [hlt.1], not_le.mp him1⟩, hnb⟩
          exact hmem.2 ⟨by simpa using hz_bad.1, by
            simpa using And.intro hlt.1.le ((sub_le_self z.im ht).trans hz_bad.2.2)⟩)
        fun t ht ↦ by have h1 := norm_sub_norm_le ((t : ℂ) * I) z; rwa [norm_sub_rev, norm_mul,
          Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg ht] at h1
  exact ⟨hΩ_open, hΩ_conn, hΩ_sc⟩

/-- **Proposition `\label{PROP_reciprocal}`**: every closed additive subsemigroup `A ⊆ [0, ∞)`
containing `ℕ` (`0 ∈ A` and `1 ∈ A`) is realized as the shift semigroup of a non-automorphism
hyperbolic univalent self-map of `unitDisc`. -/
theorem exists_isHyperbolic_not_aut_koenigsShiftSemigroup_eq
    {A : Set ℝ} (hA_closed : IsClosed A) (hA_sub : A ⊆ Ici 0)
    (hA_zero : (0 : ℝ) ∈ A) (hA_one : (1 : ℝ) ∈ A) (hA_add : ∀ a ∈ A, ∀ b ∈ A, a + b ∈ A) :
    ∃ φ : UnivalentSelfMap unitDisc,
      HolSelfMap.IsHyperbolic φ.toHolMap ∧ ¬ φ.IsAutomorphism ∧
        koenigsShiftSemigroup φ = Complex.ofReal '' A := by
  let bad : Set ℂ := {w : ℂ | -w.re ∈ A ∧ w.im ∈ Icc (0 : ℝ) (1 / 2)}
  let Ω : Set ℂ := horizStrip (Ioo 0 1) \ bad
  obtain ⟨hΩ_open, _, hΩ_sc⟩ := isSimplyConnected_slitStrip hA_closed
  have hΩ_ne : Ω ≠ univ := fun h ↦ by
    have him : (0 : ℂ).im ∈ Ioo (0 : ℝ) 1 := (h ▸ mem_univ (0 : ℂ)).1; simp at him
  obtain ⟨f, hf_bij, hf_diff, hg_diff, hf_left, hf_right⟩ :=
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hΩ_open hΩ_sc hΩ_ne
  let g : ℂ → ℂ := Function.invFunOn f Ω
  have hshift_iff : ∀ c : ℝ, (∀ w ∈ Ω, w + (c : ℂ) ∈ Ω) ↔ c ∈ A := fun c ↦ by
    refine ⟨fun hsh ↦ by_contra fun hcA ↦ ?_, fun hcA w hw ↦ ?_⟩
    · have hw : (-c : ℂ) + ((1 / 4 : ℝ) : ℂ) * I ∈ Ω :=
        ⟨by change ((-c : ℂ) + ((1 / 4 : ℝ) : ℂ) * I).im ∈ Ioo 0 1; simp; norm_num,
         fun ⟨hre, _⟩ ↦ hcA (by simpa using hre)⟩
      have hbad := hsh _ hw
      rw [show (-c : ℂ) + ((1 / 4 : ℝ) : ℂ) * I + (c : ℂ) = ((1 / 4 : ℝ) : ℂ) * I by ring] at hbad
      exact hbad.2 ⟨by simpa using hA_zero, by simp; norm_num⟩
    · refine ⟨by simpa [mem_horizStrip_iff] using hw.1,
        fun ⟨hre, him⟩ ↦ hw.2 ⟨?_, by simpa using him⟩⟩
      have hre' : -w.re - c ∈ A := by
        simpa only [add_re, ofReal_re, neg_add_rev, sub_eq_neg_add] using hre
      simpa [sub_add_cancel] using hA_add _ hre' _ hcA
  have hg_maps : MapsTo g (ball 0 1) Ω := fun z hz ↦ Function.invFunOn_mem (hf_bij.surjOn hz)
  have hsh1 : ∀ w ∈ Ω, w + 1 ∈ Ω := by simpa using (hshift_iff 1).mpr hA_one
  let φ : UnivalentSelfMap unitDisc := UnivalentMap.mkOfMapsTo
    (hf_diff.comp (hg_diff.add_const 1) fun z hz ↦ hsh1 _ (hg_maps hz))
    (fun z hz ↦ hf_bij.mapsTo (hsh1 _ (hg_maps hz))) fun z₁ hz₁ z₂ hz₂ hEq ↦ by
      have h1 := hf_bij.injOn (hsh1 _ (hg_maps hz₁)) (hsh1 _ (hg_maps hz₂)) hEq
      rw [← hf_right hz₁, ← hf_right hz₂]; exact congrArg f (add_right_cancel h1)
  let w₀ : ℂ := g 0; have hw₀_im : w₀.im ∈ Ioo (0 : ℝ) 1 := (hg_maps zero_mem_unitDisc).1
  let I0 := Ioo (-w₀.im) (1 - w₀.im); let SO := horizStripOpen I0 isOpen_Ioo
  let h_s : unitDisc → SO := fun z ↦ ⟨g z.1 - w₀, by
    have hzim := (hg_maps z.2).1; change (g z.1 - w₀).im ∈ I0; rw [sub_im]
    exact ⟨by linarith [hzim.1], by linarith [hzim.2]⟩⟩
  have hM : IsHolomorphicModel φ SO h_s (horizStripShift I0 isOpen_Ioo 1) := by
    refine ⟨mdifferentiable_unitDisc_mk (hg_diff.sub_const w₀) fun z hz ↦ ?_,
      fun z₁ z₂ h ↦ Subtype.ext ?_, fun z ↦ Subtype.ext ?_, eq_univ_of_forall fun w ↦ ?_⟩
    · have hzim := (hg_maps hz).1; change (g z - w₀).im ∈ I0; rw [sub_im]
      exact ⟨by linarith [hzim.1], by linarith [hzim.2]⟩
    · have h1 := congrArg (fun x : SO ↦ (x : ℂ)) h
      dsimp only [h_s] at h1; rw [← hf_right z₁.2, ← hf_right z₂.2]
      exact congrArg f (sub_left_inj.mp h1)
    · change g (f (g z.1 + 1)) - w₀ = (g z.1 - w₀) + 1
      dsimp only [g]; rw [hf_left (hsh1 _ (hg_maps z.2))]; ring
    · obtain ⟨n, hn⟩ := exists_nat_gt (-(w.1 + w₀).re)
      have hwn : w.1 + w₀ + (n : ℂ) ∈ Ω := by
        refine ⟨by have hw := w.2; change w.1.im ∈ I0 at hw
                   change (w.1 + w₀ + (n : ℂ)).im ∈ Ioo 0 1
                   simp only [add_im, natCast_im, add_zero]; constructor <;> linarith [hw.1, hw.2],
          fun ⟨hre, _⟩ ↦ by
            have hnn : (0 : ℝ) ≤ -(w.1 + w₀ + (n : ℂ)).re := hA_sub hre
            simp only [add_re, natCast_re] at hnn hn; linarith⟩
      refine mem_iUnion.mpr ⟨n, h_s ⟨f (w.1 + w₀ + (n : ℂ)), hf_bij.mapsTo hwn⟩, ⟨_, rfl⟩,
        Subtype.ext ?_⟩
      rw [horizStripShift_symm_iterate]; change g (f (w.1 + w₀ + (n : ℂ))) - w₀ - (n : ℂ) = w.1
      dsimp only [g]; rw [hf_left hwn]; ring
  have hhyp : HolSelfMap.IsHyperbolic φ.toHolMap :=
    (isHyperbolic_of_model_horizStrip (by linarith [hw₀_im.1, hw₀_im.2]) hM).1
  have hnorm_eq := (koenigsFun_eq_of_normalized_model_horizStrip
    (by linarith [hw₀_im.1, hw₀_im.2]) hM (sub_self w₀)).2.2
  have hdom_eq : koenigsDom φ = (fun w ↦ w - w₀) '' Ω := by
    ext u; simp only [koenigsDom_def, mem_range, mem_image]; constructor
    · rintro ⟨z, hz⟩; exact ⟨g z.1, hg_maps z.2, by rw [← hz, hnorm_eq z]⟩
    · rintro ⟨w, hw, rfl⟩; refine ⟨⟨f w, hf_bij.mapsTo hw⟩, ?_⟩
      rw [hnorm_eq ⟨f w, hf_bij.mapsTo hw⟩]
      change g (f w) - w₀ = w - w₀; dsimp only [g]; rw [hf_left hw]
  have hsemi_eq : koenigsShiftSemigroup φ = Complex.ofReal '' A := by
    ext c; constructor
    · intro hc; have hc_eq : c = (c.re : ℂ) :=
        Complex.ext rfl (koenigsShiftSemigroup_subset_real_of_isHyperbolic hhyp hc)
      refine ⟨c.re, (hshift_iff c.re).mp fun w hw ↦ ?_, hc_eq.symm⟩
      have hw_mem : w - w₀ + (c.re : ℂ) ∈ koenigsDom φ := by
        rw [← hc_eq]; exact mem_koenigsShiftSemigroup_iff.mp hc (w - w₀) (hdom_eq ▸ ⟨w, hw, rfl⟩)
      rw [hdom_eq] at hw_mem; obtain ⟨w', hw', hweq⟩ := hw_mem
      rwa [show w + (c.re : ℂ) = w' by linear_combination -hweq]
    · rintro ⟨r, hr, rfl⟩; rw [mem_koenigsShiftSemigroup_iff, hdom_eq]
      rintro _ ⟨w, hw, rfl⟩; exact ⟨w + (r : ℂ), (hshift_iff r).mpr hr w hw, by ring⟩
  have hnot_aut : ¬ φ.IsAutomorphism := fun haut ↦ by
    have hm1 : (-1 : ℂ) ∈ koenigsShiftSemigroup φ := by
      simpa using intCast_mem_koenigsShiftSemigroup_of_isAutomorphism hhyp.1 haut (-1)
    rw [hsemi_eq] at hm1; obtain ⟨r, hr, hr_eq⟩ := hm1
    rw [← Complex.ofReal_one, ← Complex.ofReal_neg] at hr_eq
    exact absurd (hA_sub (Complex.ofReal_injective hr_eq ▸ hr)) (by norm_num)
  exact ⟨φ, hhyp, hnot_aut, hsemi_eq⟩

end Papers.arxiv_2311_04134

end
