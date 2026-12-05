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

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2311_04134.AngularClasses
public import Papers.arxiv_2311_04134.CentralizerGeneral
public import Papers.arxiv_2311_04134.Hyperbolic
public import Papers.arxiv_2311_04134.SemigroupModels

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Centralizers of Parabolic Self-Maps of Zero Hyperbolic Step (`arXiv:2311.04134`, §5)

Formalizes Section 5 (`main.tex`, `S_para-zero`) together with the
shared same-Denjoy--Wolff-point theorem for commuting parabolic self-maps:

1. **Abelianity (`PR_abelian`)**: for parabolic zero-step `φ`, every `ψ ∈ discCentralizer φ`
   satisfies `koenigsFun φ ∘ ψ = koenigsFun φ + b`, `discCentralizer φ` is abelian, and
   `tMap φ hφ.1` is bijective.
2. **Angular limit ratios (`positivo2`, `Eq:CDP`)**: for parabolic `φ` with Denjoy--Wolff point
   `τ` and univalent `h : unitDisc → ℂ`, `(h(φ(z)) - h(z)) / (h'(z) (φ(z) - z))` has
   nontangential limit `1` at `τ`, yielding `∠lim_{z → τ} (φ(z) - z) h'(z) = 1`.
3. **Shared Denjoy--Wolff point**: any non-identity `ψ` commuting with parabolic `φ` and sharing a
   univalent simultaneous Abel solution is parabolic with the same Denjoy--Wolff point as `φ`.
4. **Topological isomorphism & embeddability dichotomy (`Thm:0HS`, `RM_0HS`,
   `PR_emb-dichotomy-P0HS`)**: the inverse map `sMapParabolicZeroStep φ ψ` via the angular limit
   `∠lim_{z → τ} (ψ(z) - z) / (φ(z) - z)`, its homeomorphic semigroup isomorphism with `tMap φ`,
   uniqueness of the simultaneous Abel constant, model characterization, and embeddability
   dichotomy.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Bornology Complex Filter Function Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Pointwise

/-! ### Part A: Abelianity for Parabolic Zero-Step Maps (`PR_abelian`) -/

/-- **Proposition `\label{PR_abelian}` (parabolic zero-step case, Koenigs form)**: for
parabolic zero-step `φ` and `ψ ∈ discCentralizer φ`, `koenigsFun φ ∘ ψ = koenigsFun φ + b`
for some `b ∈ koenigsShiftSemigroup φ`. -/
theorem exists_koenigsFun_comp_eq_add_complex_of_isParabolic_zeroStep
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) {ψ : UnivalentSelfMap unitDisc}
    (hψ : ψ ∈ discCentralizer φ) :
    ∃ b : ℂ, b ∈ koenigsShiftSemigroup φ ∧
      ∀ z : unitDisc, koenigsFun φ (ψ z) = koenigsFun φ z + b := by
  obtain ⟨g, hg_cent, _, hg_eq⟩ :=
    (mem_discCentralizer_iff_exists_riemannCentralizer_koenigs hφ.1 ψ).mp hψ
  let SO := horizStripOpen (canonicalModelInterval φ) (isOpen_canonicalModelInterval φ)
  have hSO_eq : (SO : Set ℂ) = univ := by
    rw [coe_horizStripOpen, canonicalModelInterval_eq_univ_of_isParabolic_zeroStep hφ h0]
    exact eq_univ_of_forall fun _ ↦ mem_univ _
  have hmem : ∀ w : ℂ, w ∈ SO := fun w ↦ by
    change w ∈ (SO : Set ℂ); rw [hSO_eq]; exact mem_univ w
  let G : ℂ → ℂ := fun w ↦ (g ⟨w, hmem w⟩ : ℂ)
  have hG_eq : G = opensToComplexFun SO (fun x : SO ↦ (g x : ℂ)) := funext fun w ↦ by
    dsimp only [G]; rw [opensToComplexFun_apply_of_mem _ (hmem w)]
  have hG_diff : Differentiable ℂ G := differentiableOn_univ.mp <| by
    rw [hG_eq, ← hSO_eq]
    exact differentiableOn_opensToComplexFun_of_mdifferentiable
      ((mdifferentiable_subtype_val_opens SO).comp g.mdifferentiable)
  have hG_inj : Injective G := fun _ _ hEq ↦ congrArg Subtype.val (g.injective (Subtype.ext hEq))
  obtain ⟨a, b, _, hab⟩ := hG_diff.exists_eq_mul_add_of_injective hG_inj
  have hG_shift : ∀ w : ℂ, G (w + 1) = G w + 1 := fun w ↦ by
    have hval := congrArg (fun x : SO ↦ (x : ℂ))
      (mem_riemannCentralizer_iff_forall.mp hg_cent ⟨w, hmem w⟩)
    simp only [RiemannUnivalentSelfMap.coe_ofBiholomorph, horizStripShift_apply,
      Complex.ofReal_one] at hval
    exact hval.symm
  have ha1 : a = 1 := by
    have h1 := hG_shift 0; rw [zero_add, hab 1, hab 0] at h1; linear_combination h1
  have hkz : ∀ z : unitDisc, koenigsFun φ (ψ z) = koenigsFun φ z + b := fun z ↦ by
    rw [hg_eq z]; change G (koenigsFun φ z) = koenigsFun φ z + b; rw [hab, ha1, one_mul]
  exact ⟨b, mem_koenigsShiftSemigroup_iff.mpr fun _ ⟨z, hz⟩ ↦ ⟨ψ z, hz ▸ hkz z⟩, hkz⟩

/-- **Proposition `\label{PR_abelian}` (parabolic zero-step case)**: the centralizer of any
parabolic zero-step `φ : UnivalentSelfMap unitDisc` is abelian. -/
theorem discCentralizer_comm_of_isParabolic_zeroStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    {ψ₁ ψ₂ : UnivalentSelfMap unitDisc} (h₁ : ψ₁ ∈ discCentralizer φ)
    (h₂ : ψ₂ ∈ discCentralizer φ) : ψ₁ * ψ₂ = ψ₂ * ψ₁ := by
  obtain ⟨b₁, _, hb₁⟩ := exists_koenigsFun_comp_eq_add_complex_of_isParabolic_zeroStep hφ h0 h₁
  obtain ⟨b₂, _, hb₂⟩ := exists_koenigsFun_comp_eq_add_complex_of_isParabolic_zeroStep hφ h0 h₂
  ext z; refine congrArg Subtype.val (koenigsFun_injective φ ?_)
  change koenigsFun φ (ψ₁ (ψ₂ z)) = koenigsFun φ (ψ₂ (ψ₁ z))
  rw [hb₁ (ψ₂ z), hb₂ z, hb₂ (ψ₁ z), hb₁ z]; ring

/-- For parabolic zero-step `φ`, `tMap φ hφ.1` is surjective onto `discCentralizer φ`. -/
theorem tMap_surjective_of_isParabolic_zeroStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) :
    Function.Surjective (tMap φ hφ.1) := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨b, hb_mem, hb⟩ := exists_koenigsFun_comp_eq_add_complex_of_isParabolic_zeroStep hφ h0 hψ
  refine ⟨⟨b, hb_mem⟩, Subtype.ext <| UnivalentMap.ext fun z ↦ Subtype.ext ?_⟩
  exact congrArg Subtype.val (koenigsFun_injective φ <| by
    change koenigsFun φ ((tMap φ hφ.1 ⟨b, hb_mem⟩ : UnivalentSelfMap unitDisc) z) =
      koenigsFun φ (ψ z)
    rw [koenigsFun_tMap, hb z])

/-- For parabolic zero-step `φ`, `tMap φ hφ.1` is bijective onto `discCentralizer φ`. -/
theorem tMap_bijective_of_isParabolic_zeroStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) :
    Function.Bijective (tMap φ hφ.1) :=
  ⟨tMap_injective φ hφ.1, tMap_surjective_of_isParabolic_zeroStep hφ h0⟩

/-! ### Part B: Cauchy Distortion, `Proposition positivo2`, and `\eqref{Eq:CDP}` -/

private lemma schlicht_cauchy_sub_id_norm_le {g : ℂ → ℂ} (hg : Complex.IsSchlicht g) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) (1 / 2)) : ‖g w - w‖ ≤ 54 * ‖w‖ ^ 2 := by
  have hR_pos : (0 : ℝ) < 2 / 3 := by norm_num
  have hw_norm : ‖w‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hw_ball : w ∈ Metric.ball (0 : ℂ) (2 / 3) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hg_cb : DifferentiableOn ℂ g (Metric.closedBall 0 (2 / 3)) :=
    hg.differentiableOn.mono (Metric.closedBall_subset_ball (by norm_num))
  have hcont : ContinuousOn g (Metric.sphere 0 (2 / 3)) :=
    hg_cb.continuousOn.mono Metric.sphere_subset_closedBall
  have hzw_lb : ∀ z ∈ Metric.sphere (0 : ℂ) (2 / 3), (1 / 6 : ℝ) ≤ ‖z - w‖ := fun z hz ↦ by
    have hzR : ‖z‖ = 2 / 3 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    linarith [norm_sub_norm_le z w]
  have hz_ne : ∀ z ∈ Metric.sphere (0 : ℂ) (2 / 3), z ≠ 0 := fun z hz ↦ by
    have hzR : ‖z‖ = 2 / 3 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    exact norm_pos_iff.mp (by linarith)
  have hci_w : CircleIntegrable (fun z : ℂ ↦ (z - w)⁻¹ * g z) 0 (2 / 3) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦
      norm_pos_iff.mp (by change 0 < ‖z - w‖; linarith [hzw_lb z hz])).mul hcont
      |>.circleIntegrable hR_pos.le
  have hci_0 : CircleIntegrable (fun z : ℂ ↦ z⁻¹ * g z) 0 (2 / 3) :=
    (continuousOn_id.inv₀ fun z hz ↦ hz_ne z hz).mul hcont |>.circleIntegrable hR_pos.le
  have hci_d : CircleIntegrable (fun z : ℂ ↦ w * (1 / z ^ 2 * g z)) 0 (2 / 3) :=
    (continuousOn_const.mul ((continuousOn_const.div (continuousOn_id.pow 2) fun z hz ↦
      pow_ne_zero 2 (hz_ne z hz)).mul hcont)).circleIntegrable hR_pos.le
  have hc_w := hg_cb.circleIntegral_sub_inv_smul hw_ball
  have hc_0 := hg_cb.circleIntegral_sub_inv_smul (mem_ball_self hR_pos)
  have hc_d := hg_cb.circleIntegral_one_div_sub_center_pow_smul hR_pos 1
  simp only [Nat.reduceAdd, sub_zero, Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one,
    hg.deriv_zero, smul_eq_mul, mul_one] at hc_w hc_0 hc_d
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let c : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hgw : g w = c * (∮ z in C(0, 2 / 3), (z - w)⁻¹ * g z) := by
    rw [hc_w, ← mul_assoc, inv_mul_cancel₀ h2piI, one_mul]
  have hg0 : c * (∮ z in C(0, 2 / 3), z⁻¹ * g z) = 0 := by
    rw [hc_0, hg.map_zero, mul_zero, mul_zero]
  have hw_eq : w = c * (∮ z in C(0, 2 / 3), w * (1 / z ^ 2 * g z)) := by
    rw [circleIntegral.integral_const_mul, hc_d]; dsimp only [c]; field_simp [h2piI]
  have hdiff_eq :
      g w - w = c * (∮ z in C(0, 2 / 3), g z * (w ^ 2 / (z ^ 2 * (z - w)))) := by
    calc g w - w
        = (c * (∮ z in C(0, 2 / 3), (z - w)⁻¹ * g z) -
            c * (∮ z in C(0, 2 / 3), z⁻¹ * g z)) -
            c * (∮ z in C(0, 2 / 3), w * (1 / z ^ 2 * g z)) := by
          rw [← hgw, hg0, sub_zero, ← hw_eq]
      _ = c * (((∮ z in C(0, 2 / 3), (z - w)⁻¹ * g z) -
            (∮ z in C(0, 2 / 3), z⁻¹ * g z)) -
            (∮ z in C(0, 2 / 3), w * (1 / z ^ 2 * g z))) := by ring
      _ = c * (∮ z in C(0, 2 / 3),
            ((z - w)⁻¹ * g z - z⁻¹ * g z - w * (1 / z ^ 2 * g z))) := by
          have hci_1 : CircleIntegrable (fun z : ℂ ↦ (z - w)⁻¹ * g z - z⁻¹ * g z) 0 (2 / 3) :=
            hci_w.sub hci_0
          have hsub1 : (∮ z in C(0, 2 / 3), (z - w)⁻¹ * g z) -
              (∮ z in C(0, 2 / 3), z⁻¹ * g z) =
              ∮ z in C(0, 2 / 3), ((z - w)⁻¹ * g z - z⁻¹ * g z) :=
            (circleIntegral.integral_sub hci_w hci_0).symm
          rw [hsub1, ← circleIntegral.integral_sub hci_1 hci_d]
      _ = c * (∮ z in C(0, 2 / 3), g z * (w ^ 2 / (z ^ 2 * (z - w)))) := by
          congr 1; refine circleIntegral.integral_congr hR_pos.le fun z hz ↦ ?_
          have hzw0 : z - w ≠ 0 := norm_pos_iff.mp (by linarith [hzw_lb z hz])
          field_simp [hz_ne z hz, hzw0]; ring
  have hbd : ∀ z ∈ Metric.sphere (0 : ℂ) (2 / 3),
      ‖g z * (w ^ 2 / (z ^ 2 * (z - w)))‖ ≤ 81 * ‖w‖ ^ 2 := fun z hz ↦ by
    have hzR : ‖z‖ = 2 / 3 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (by rw [hzR]; norm_num)
    have hgz : ‖g z‖ ≤ 6 := by
      have hb := (Complex.norm_bounds_of_isSchlicht hg hz_ball).2
      rw [hzR] at hb; norm_num at hb; exact hb
    have hden_ge : (2 / 27 : ℝ) ≤ ‖z ^ 2 * (z - w)‖ := by
      rw [norm_mul, norm_pow, hzR]
      calc (2 / 27 : ℝ) = (2 / 3 : ℝ) ^ 2 * (1 / 6) := by norm_num
        _ ≤ (2 / 3 : ℝ) ^ 2 * ‖z - w‖ :=
            mul_le_mul_of_nonneg_left (hzw_lb z hz) (by positivity)
    rw [norm_mul, norm_div, norm_pow]
    calc ‖g z‖ * (‖w‖ ^ 2 / ‖z ^ 2 * (z - w)‖)
        ≤ 6 * (‖w‖ ^ 2 / (2 / 27)) :=
          mul_le_mul hgz (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_ge)
            (by positivity) (by norm_num)
      _ = 81 * ‖w‖ ^ 2 := by ring
  rw [hdiff_eq]
  have hci := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR_pos.le hbd
  rw [smul_eq_mul] at hci
  calc ‖c * (∮ z in C(0, 2 / 3), g z * (w ^ 2 / (z ^ 2 * (z - w))))‖
      ≤ (2 / 3 : ℝ) * (81 * ‖w‖ ^ 2) := hci
    _ = 54 * ‖w‖ ^ 2 := by ring

private def rhpCayley (τ z : ℂ) : ℂ := (τ + z) / (τ - z)
private def rhpCayleyInv (τ ξ : ℂ) : ℂ := τ * (ξ - 1) / (ξ + 1)

private lemma rhpCayley_eq (τ z : ℂ) : rhpCayley τ z = (-I) * cayleyAt τ z := by
  have hca : cayleyAt τ z = I * (τ + z) / (τ - z) := rfl
  rw [hca]; dsimp only [rhpCayley]; ring_nf; simp [I_sq]

private lemma rhpCayleyInv_eq (τ ξ : ℂ) : rhpCayleyInv τ ξ = cayleyInvAt τ (I * ξ) := by
  have hci : cayleyInvAt τ (I * ξ) = τ * (I * ξ - I) / (I * ξ + I) := rfl
  rw [hci]; dsimp only [rhpCayleyInv]; field_simp [I_ne_zero]

private lemma re_rhpCayley {τ z : ℂ} (hτ : ‖τ‖ = 1) :
    (rhpCayley τ z).re = (1 - ‖z‖ ^ 2) / ‖τ - z‖ ^ 2 := by
  rw [rhpCayley_eq, neg_mul, neg_re, I_mul_re, neg_neg, im_cayleyAt hτ]

private lemma rhpCayley_mem_rhp {τ z : ℂ} (hτ : ‖τ‖ = 1) (hz : z ∈ unitDisc) :
    rhpCayley τ z ∈ rightHalfPlaneSet := by
  rw [mem_rightHalfPlaneSet_iff, re_rhpCayley hτ]
  have hsub : τ - z ≠ 0 := sub_ne_zero.mpr fun h ↦
    (mem_unitDisc_iff.mp hz).ne (by rw [← h, hτ])
  exact div_pos (by nlinarith [norm_nonneg z, mem_unitDisc_iff.mp hz])
    (pow_pos (norm_pos_iff.mpr hsub) 2)

private lemma rhpCayleyInv_mem_unitDisc {τ ξ : ℂ} (hτ : ‖τ‖ = 1)
    (hξ : ξ ∈ rightHalfPlaneSet) : rhpCayleyInv τ ξ ∈ unitDisc := by
  rw [rhpCayleyInv_eq]
  exact (bijOn_cayleyInvAt hτ).mapsTo (by simpa [mem_upperHalfPlaneSet_iff] using hξ)

private lemma rhpCayleyInv_rhpCayley {τ z : ℂ} (hτ : ‖τ‖ = 1) (hz : z ∈ unitDisc) :
    rhpCayleyInv τ (rhpCayley τ z) = z := by
  rw [rhpCayleyInv_eq, rhpCayley_eq, show I * (-I * cayleyAt τ z) = cayleyAt τ z by
    ring_nf; simp [I_sq]]
  exact cayleyInvAt_cayleyAt hτ hz

private lemma rhpCayley_rhpCayleyInv {τ ξ : ℂ} (hτ : ‖τ‖ = 1) (hξ : ξ + 1 ≠ 0) :
    rhpCayley τ (rhpCayleyInv τ ξ) = ξ := by
  have hden : I * ξ + I ≠ 0 := by rw [show I * ξ + I = I * (ξ + 1) by ring]; simp [I_ne_zero, hξ]
  rw [rhpCayleyInv_eq, rhpCayley_eq, cayleyAt_cayleyInvAt hτ hden]; ring_nf; simp [I_sq]

private lemma add_one_ne_zero_of_mem_rhp {ξ : ℂ} (hξ : ξ ∈ rightHalfPlaneSet) : ξ + 1 ≠ 0 :=
  fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, one_re, zero_re] at hre
    linarith [mem_rightHalfPlaneSet_iff.mp hξ]

private lemma rhpCayley_add_one {τ z : ℂ} (hz : τ - z ≠ 0) :
    rhpCayley τ z + 1 = 2 * τ / (τ - z) := by
  dsimp only [rhpCayley]; field_simp [hz]; ring

private lemma rhpCayley_add_one_div {τ z₁ z₂ : ℂ} (hτ : ‖τ‖ = 1) (hz₁ : z₁ ∈ unitDisc)
    (hz₂ : z₂ ∈ unitDisc) :
    (rhpCayley τ z₂ + 1) / (rhpCayley τ z₁ + 1) = (τ - z₁) / (τ - z₂) := by
  have htz₁ : τ - z₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ (mem_unitDisc_iff.mp hz₁).ne (by rw [← h, hτ])
  have htz₂ : τ - z₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ (mem_unitDisc_iff.mp hz₂).ne (by rw [← h, hτ])
  have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; simp)
  rw [rhpCayley_add_one htz₂, rhpCayley_add_one htz₁]; field_simp [htz₁, htz₂, hτ0]

private lemma rhpCayley_sub_div_add_one {τ z₁ z₂ : ℂ} (hτ : ‖τ‖ = 1) (hz₁ : z₁ ∈ unitDisc)
    (hz₂ : z₂ ∈ unitDisc) :
    (rhpCayley τ z₂ - rhpCayley τ z₁) / (rhpCayley τ z₁ + 1) = (τ - z₁) / (τ - z₂) - 1 := by
  have h1 := add_one_ne_zero_of_mem_rhp (rhpCayley_mem_rhp hτ hz₁)
  rw [← rhpCayley_add_one_div hτ hz₁ hz₂]; field_simp [h1]; ring

private lemma hasDerivAt_rhpCayleyInv {τ ξ : ℂ} (hξ : ξ + 1 ≠ 0) :
    HasDerivAt (rhpCayleyInv τ) (2 * τ / (ξ + 1) ^ 2) ξ := by
  have hd := (((hasDerivAt_id' ξ).sub_const 1).const_mul τ).div
    ((hasDerivAt_id' ξ).add_const 1) hξ
  refine hd.congr_deriv ?_; field_simp [hξ]; ring

private lemma differentiableOn_rhpCayleyInv (τ : ℂ) :
    DifferentiableOn ℂ (rhpCayleyInv τ) rightHalfPlaneSet := fun _ hξ ↦
  (hasDerivAt_rhpCayleyInv
    (add_one_ne_zero_of_mem_rhp hξ)).differentiableAt.differentiableWithinAt

private lemma injOn_rhpCayleyInv {τ : ℂ} (hτ : ‖τ‖ = 1) :
    InjOn (rhpCayleyInv τ) rightHalfPlaneSet := fun ξ₁ h₁ ξ₂ h₂ hEq ↦ by
  rw [← rhpCayley_rhpCayleyInv hτ (add_one_ne_zero_of_mem_rhp h₁),
    ← rhpCayley_rhpCayleyInv hτ (add_one_ne_zero_of_mem_rhp h₂), hEq]

private lemma rhpCayleyInv_sub {τ ξ₁ ξ₂ : ℂ} (h₁ : ξ₁ + 1 ≠ 0) (h₂ : ξ₂ + 1 ≠ 0) :
    rhpCayleyInv τ ξ₁ - rhpCayleyInv τ ξ₂ = 2 * τ * (ξ₁ - ξ₂) / ((ξ₁ + 1) * (ξ₂ + 1)) := by
  dsimp only [rhpCayleyInv]; field_simp [h₁, h₂]; ring

private lemma norm_rhpCayley_lt_of_stolz {τ z : ℂ} {M : ℝ} (hτ : ‖τ‖ = 1)
    (hz : z ∈ Complex.stolzRegion τ M) : ‖rhpCayley τ z‖ < 2 * M * (rhpCayley τ z).re := by
  obtain ⟨hb, hs⟩ := Complex.mem_stolzRegion_iff.mp hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hb
  have htz : 0 < ‖τ - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
    hz1.ne (by rw [← h, hτ]))
  have hadd : ‖τ + z‖ < 2 := (norm_add_le τ z).trans_lt (by linarith)
  have hM : 0 < M :=
    pos_of_mul_pos_left ((norm_nonneg (τ - z)).trans_lt hs) (sub_nonneg.mpr hz1.le)
  have hnum : ‖τ + z‖ * ‖τ - z‖ < 2 * M * (1 - ‖z‖ ^ 2) := by
    have h1 : ‖τ + z‖ * ‖τ - z‖ < 2 * (M * (1 - ‖z‖)) :=
      mul_lt_mul' hadd.le hs (norm_nonneg _) zero_lt_two
    have h2 : 2 * M * (1 - ‖z‖) ≤ 2 * M * (1 - ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg z, hz1]) (by positivity)
    linarith
  rw [re_rhpCayley hτ]; dsimp only [rhpCayley]
  rw [norm_div, div_lt_iff₀ htz]
  calc ‖τ + z‖ < 2 * M * (1 - ‖z‖ ^ 2) / ‖τ - z‖ := (lt_div_iff₀ htz).mpr hnum
    _ = 2 * M * ((1 - ‖z‖ ^ 2) / ‖τ - z‖ ^ 2) * ‖τ - z‖ := by field_simp [htz.ne']

private lemma isSchlicht_rhpShift {H : ℂ → ℂ} (hH_diff : DifferentiableOn ℂ H rightHalfPlaneSet)
    (hH_inj : InjOn H rightHalfPlaneSet) {ξ : ℂ} (hξ : ξ ∈ rightHalfPlaneSet) :
    Complex.IsSchlicht (fun w ↦ (H (ξ + w * (ξ.re : ℂ)) - H ξ) / (deriv H ξ * (ξ.re : ℂ))) := by
  have hre : 0 < ξ.re := mem_rightHalfPlaneSet_iff.mp hξ
  have hmaps : MapsTo (fun w : ℂ ↦ ξ + w * (ξ.re : ℂ)) (Metric.ball 0 1) rightHalfPlaneSet := by
    intro w hw
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hwre : -1 < w.re :=
      lt_of_lt_of_le (neg_lt_neg hw_lt) (neg_le_of_abs_le (Complex.abs_re_le_norm w))
    rw [mem_rightHalfPlaneSet_iff]; change 0 < (ξ + w * (ξ.re : ℂ)).re
    simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]; nlinarith
  have hdH : deriv H ξ ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hH_diff isOpen_rightHalfPlaneSet hH_inj hξ
  have hreC : (ξ.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hre.ne'
  have hden : deriv H ξ * (ξ.re : ℂ) ≠ 0 := mul_ne_zero hdH hreC
  have haff_diff : DifferentiableOn ℂ (fun w : ℂ ↦ ξ + w * (ξ.re : ℂ)) (Metric.ball 0 1) :=
    (differentiableOn_const _).add (differentiableOn_id.mul (differentiableOn_const _))
  refine Complex.isSchlicht_iff.mpr ⟨((hH_diff.comp haff_diff hmaps).sub
      (differentiableOn_const _)).div_const _, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, by simp, ?_⟩
  · have heq' : H (ξ + w₁ * (ξ.re : ℂ)) = H (ξ + w₂ * (ξ.re : ℂ)) := by
      have := congrArg (· * (deriv H ξ * (ξ.re : ℂ))) heq
      rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at this; exact sub_left_injective this
    exact mul_right_cancel₀ hreC (add_left_cancel (hH_inj (hmaps hw₁) (hmaps hw₂) heq'))
  · have hd0 : HasDerivAt (fun w : ℂ ↦ ξ + w * (ξ.re : ℂ)) (ξ.re : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (ξ.re : ℂ)).const_add ξ
    have hH0 : HasDerivAt H (deriv H ξ) (ξ + 0 * (ξ.re : ℂ)) := by
      simpa using (hH_diff.differentiableAt (isOpen_rightHalfPlaneSet.mem_nhds hξ)).hasDerivAt
    have hcomp : HasDerivAt
        (fun w ↦ (H (ξ + w * (ξ.re : ℂ)) - H ξ) / (deriv H ξ * (ξ.re : ℂ)))
        (deriv H ξ * (ξ.re : ℂ) / (deriv H ξ * (ξ.re : ℂ))) 0 :=
      ((hH0.comp 0 hd0).sub_const (H ξ)).div_const (deriv H ξ * (ξ.re : ℂ))
    rw [hcomp.deriv, div_self hden]

/-- **Proposition `\label{positivo2}`**: for a parabolic holomorphic self-map `φ` of `unitDisc`
with Denjoy--Wolff point `τ` and any univalent holomorphic map `h : ℂ → ℂ` on `unitDisc`,
`(h (φ z) - h z) / (deriv h z * (φ z - z))` has nontangential limit `1` at `τ`. -/
theorem hasNontangentialLimit_sub_div_deriv_mul_sub {φ : HolSelfMap unitDisc}
    (hφ : φ.IsParabolic) {h : ℂ → ℂ} (hh_diff : DifferentiableOn ℂ h unitDisc)
    (hh_inj : InjOn h unitDisc) :
    Complex.HasNontangentialLimit
      (fun z ↦ (h (φ.toComplexFun z) - h z) / (deriv h z * (φ.toComplexFun z - z)))
      (HolSelfMap.denjoyWolffPoint φ) 1 := by
  set τ := HolSelfMap.denjoyWolffPoint φ
  have hτ : ‖τ‖ = 1 := hφ.1.norm_denjoyWolffPoint
  have hang : Complex.HasAngularDerivAt φ.toComplexFun τ τ 1 := by
    have := HolSelfMap.hasAngularDerivAt_multiplier_of_isNonElliptic hφ.1; rwa [hφ.2] at this
  let H : ℂ → ℂ := h ∘ rhpCayleyInv τ
  have hH_diff : DifferentiableOn ℂ H rightHalfPlaneSet :=
    hh_diff.comp (differentiableOn_rhpCayleyInv τ) fun _ hξ ↦ rhpCayleyInv_mem_unitDisc hτ hξ
  have hH_inj : InjOn H rightHalfPlaneSet := fun ξ₁ h₁ ξ₂ h₂ heq ↦
    injOn_rhpCayleyInv hτ h₁ h₂ (hh_inj (rhpCayleyInv_mem_unitDisc hτ h₁)
      (rhpCayleyInv_mem_unitDisc hτ h₂) heq)
  rw [Complex.hasNontangentialLimit_iff]; intro M hM
  have hz_tend : Tendsto (fun z : ℂ ↦ z) (𝓝[Complex.stolzRegion τ M] τ) (𝓝 τ) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hinv_tend : Tendsto (fun z : ℂ ↦ (τ - z) / (τ - φ.toComplexFun z))
      (𝓝[Complex.stolzRegion τ M] τ) (𝓝 1) := by
    have hratio := Complex.hasNontangentialLimit_iff.mp
      (Complex.hasAngularDerivAt_iff.mp hang).2.2 M hM
    simpa using (hratio.inv₀ one_ne_zero).congr fun z ↦ by rw [inv_div]
  have hadd1_tend : Tendsto (fun z : ℂ ↦ (rhpCayley τ z + 1) / rhpCayley τ z)
      (𝓝[Complex.stolzRegion τ M] τ) (𝓝 1) := by
    have h2τ : τ + τ ≠ 0 := by
      rw [← two_mul]; exact mul_ne_zero two_ne_zero (norm_ne_zero_iff.mp (by rw [hτ]; simp))
    have hinv_ξ0 : Tendsto (fun z : ℂ ↦ (τ - z) / (τ + z))
        (𝓝[Complex.stolzRegion τ M] τ) (𝓝 0) := by
      have h0 : Tendsto ((fun z : ℂ ↦ τ - z) / fun z : ℂ ↦ τ + z)
          (𝓝[Complex.stolzRegion τ M] τ) (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := τ)).sub hz_tend).div
          ((tendsto_const_nhds (x := τ)).add hz_tend) h2τ
      exact h0.congr fun _ ↦ rfl
    have hinv_ξ : Tendsto (fun z : ℂ ↦ (rhpCayley τ z)⁻¹) (𝓝[Complex.stolzRegion τ M] τ) (𝓝 0) :=
      hinv_ξ0.congr fun z ↦ by dsimp only [rhpCayley]; rw [inv_div]
    have hadd1' : Tendsto (fun z : ℂ ↦ (1 : ℂ) + (rhpCayley τ z)⁻¹)
        (𝓝[Complex.stolzRegion τ M] τ) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).add hinv_ξ
    refine hadd1'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hξ0 : rhpCayley τ z ≠ 0 := fun h0 ↦ by
      have hre := mem_rightHalfPlaneSet_iff.mp
        (rhpCayley_mem_rhp hτ (Complex.stolzRegion_subset_ball τ M hz))
      rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
    rw [add_div, div_self hξ0, one_div]
  have hw_tend : Tendsto
      (fun z : ℂ ↦ (rhpCayley τ (φ.toComplexFun z) - rhpCayley τ z) / (rhpCayley τ z).re)
      (𝓝[Complex.stolzRegion τ M] τ) (𝓝 0) := by
    have hdiv_ξ : Tendsto
        (fun z : ℂ ↦ (rhpCayley τ (φ.toComplexFun z) - rhpCayley τ z) / rhpCayley τ z)
        (𝓝[Complex.stolzRegion τ M] τ) (𝓝 0) := by
      have hdiv0 : Tendsto (fun z : ℂ ↦
          ((rhpCayley τ z + 1) / rhpCayley τ z) * ((τ - z) / (τ - φ.toComplexFun z) - 1))
          (𝓝[Complex.stolzRegion τ M] τ) (𝓝 0) := by
        simpa using hadd1_tend.mul (hinv_tend.sub_const 1)
      refine hdiv0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hzb := Complex.stolzRegion_subset_ball τ M hz
      have hξ0 : rhpCayley τ z ≠ 0 := fun h0 ↦ by
        have hre := mem_rightHalfPlaneSet_iff.mp (rhpCayley_mem_rhp hτ hzb)
        rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
      have hξ1 := add_one_ne_zero_of_mem_rhp (rhpCayley_mem_rhp hτ hzb)
      rw [← rhpCayley_sub_div_add_one hτ hzb (φ.mapsTo_toComplexFun hzb)]
      field_simp [hξ0, hξ1]
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [self_mem_nhdsWithin,
      Metric.tendsto_nhds.mp hdiv_ξ (ε / (2 * M)) (div_pos hε (by linarith))] with z hz hlt
    have hre : 0 < (rhpCayley τ z).re :=
      mem_rightHalfPlaneSet_iff.mp (rhpCayley_mem_rhp hτ (Complex.stolzRegion_subset_ball τ M hz))
    have hξ0 : rhpCayley τ z ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
    rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hre.le]
    rw [dist_zero_right, norm_div] at hlt
    have hsec : ‖rhpCayley τ z‖ / (rhpCayley τ z).re < 2 * M :=
      (div_lt_iff₀ hre).mpr (norm_rhpCayley_lt_of_stolz hτ hz)
    calc ‖rhpCayley τ (φ.toComplexFun z) - rhpCayley τ z‖ / (rhpCayley τ z).re
        = (‖rhpCayley τ (φ.toComplexFun z) - rhpCayley τ z‖ / ‖rhpCayley τ z‖) *
            (‖rhpCayley τ z‖ / (rhpCayley τ z).re) := by
          field_simp [norm_ne_zero_iff.mpr hξ0, hre.ne']
      _ < (ε / (2 * M)) * (2 * M) := mul_lt_mul' hlt.le hsec (by positivity) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by linarith)
  have hg_tend : Tendsto (fun z : ℂ ↦
      (H (rhpCayley τ (φ.toComplexFun z)) - H (rhpCayley τ z)) /
        (deriv H (rhpCayley τ z) * (rhpCayley τ (φ.toComplexFun z) - rhpCayley τ z)))
      (𝓝[Complex.stolzRegion τ M] τ) (𝓝 1) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hδ : 0 < min (1 / 2 : ℝ) (ε / 54) := lt_min (by norm_num) (div_pos hε (by norm_num))
    filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp hw_tend _ hδ] with z hz hwm
    have hzb := Complex.stolzRegion_subset_ball τ M hz
    have hξ : rhpCayley τ z ∈ rightHalfPlaneSet := rhpCayley_mem_rhp hτ hzb
    have hre : 0 < (rhpCayley τ z).re := mem_rightHalfPlaneSet_iff.mp hξ
    set w : ℂ := (rhpCayley τ (φ.toComplexFun z) - rhpCayley τ z) / ((rhpCayley τ z).re : ℂ)
    have hw_norm : ‖w‖ < min (1 / 2 : ℝ) (ε / 54) := by simpa [w, dist_zero_right] using hwm
    have hw_half : w ∈ Metric.ball (0 : ℂ) (1 / 2) :=
      mem_ball_zero_iff.mpr (hw_norm.trans_le (min_le_left _ _))
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have hξeq := sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right
        (Complex.ofReal_ne_zero.mpr hre.ne'))
      have hφeq : φ.toComplexFun z = z := by
        have := congrArg (rhpCayleyInv τ) hξeq
        rwa [rhpCayleyInv_rhpCayley hτ (φ.mapsTo_toComplexFun hzb),
          rhpCayleyInv_rhpCayley hτ hzb] at this
      exact HolSelfMap.isNonElliptic_iff_forall_ne.mp hφ.1 ⟨z, hzb⟩
        (Subtype.ext ((HolMap.toComplexFun_apply_of_mem φ hzb).symm.trans hφeq))
    have hsc := schlicht_cauchy_sub_id_norm_le (isSchlicht_rhpShift hH_diff hH_inj hξ) hw_half
    have hξw : rhpCayley τ z + w * ((rhpCayley τ z).re : ℂ) = rhpCayley τ (φ.toComplexFun z) := by
      dsimp only [w]; rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hre.ne')]; ring
    have hdiv_eq :
        ((H (rhpCayley τ (φ.toComplexFun z)) - H (rhpCayley τ z)) /
          (deriv H (rhpCayley τ z) * ((rhpCayley τ z).re : ℂ))) / w =
        (H (rhpCayley τ (φ.toComplexFun z)) - H (rhpCayley τ z)) /
          (deriv H (rhpCayley τ z) * (rhpCayley τ (φ.toComplexFun z) - rhpCayley τ z)) := by
      dsimp only [w]; field_simp [Complex.ofReal_ne_zero.mpr hre.ne']
    rw [dist_eq_norm, ← hdiv_eq, div_sub_one hw_ne, norm_div, ← hξw]
    calc ‖(H (rhpCayley τ z + w * ((rhpCayley τ z).re : ℂ)) - H (rhpCayley τ z)) /
            (deriv H (rhpCayley τ z) * ((rhpCayley τ z).re : ℂ)) - w‖ / ‖w‖
        ≤ (54 * ‖w‖ ^ 2) / ‖w‖ := div_le_div_of_nonneg_right hsc (norm_nonneg _)
      _ = 54 * ‖w‖ := by rw [sq]; field_simp [norm_ne_zero_iff.mpr hw_ne]
      _ < 54 * (ε / 54) :=
          mul_lt_mul_of_pos_left (hw_norm.trans_le (min_le_right _ _)) (by norm_num)
      _ = ε := mul_div_cancel₀ ε (by norm_num)
  have hprod : Tendsto (fun z : ℂ ↦
      ((H (rhpCayley τ (φ.toComplexFun z)) - H (rhpCayley τ z)) /
        (deriv H (rhpCayley τ z) * (rhpCayley τ (φ.toComplexFun z) - rhpCayley τ z))) *
        ((τ - z) / (τ - φ.toComplexFun z))) (𝓝[Complex.stolzRegion τ M] τ) (𝓝 1) := by
    simpa using hg_tend.mul hinv_tend
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzb := Complex.stolzRegion_subset_ball τ M hz
  have hφzb := φ.mapsTo_toComplexFun hzb
  have hξ := rhpCayley_mem_rhp hτ hzb
  have hξ1 := add_one_ne_zero_of_mem_rhp hξ
  have hξ'1 := add_one_ne_zero_of_mem_rhp (rhpCayley_mem_rhp hτ hφzb)
  have h2τ : 2 * τ ≠ 0 := mul_ne_zero two_ne_zero (norm_ne_zero_iff.mp (by rw [hτ]; simp))
  have hH_chain : deriv H (rhpCayley τ z) = deriv h z * (2 * τ / (rhpCayley τ z + 1) ^ 2) := by
    have hh1 : HasDerivAt h (deriv h z) z :=
      (hh_diff.differentiableAt (isOpen_ball.mem_nhds hzb)).hasDerivAt
    have hh1' : HasDerivAt h (deriv h z) (rhpCayleyInv τ (rhpCayley τ z)) := by
      rwa [rhpCayleyInv_rhpCayley hτ hzb]
    exact (hh1'.comp (rhpCayley τ z) (hasDerivAt_rhpCayleyInv hξ1)).deriv
  have hH_ξ : H (rhpCayley τ z) = h z := by
    dsimp only [H, Function.comp_apply]; rw [rhpCayleyInv_rhpCayley hτ hzb]
  have hH_ξ' : H (rhpCayley τ (φ.toComplexFun z)) = h (φ.toComplexFun z) := by
    dsimp only [H, Function.comp_apply]; rw [rhpCayleyInv_rhpCayley hτ hφzb]
  have hφ_sub : φ.toComplexFun z - z =
      2 * τ * (rhpCayley τ (φ.toComplexFun z) - rhpCayley τ z) /
        ((rhpCayley τ (φ.toComplexFun z) + 1) * (rhpCayley τ z + 1)) := by
    calc φ.toComplexFun z - z
        = rhpCayleyInv τ (rhpCayley τ (φ.toComplexFun z)) - rhpCayleyInv τ (rhpCayley τ z) := by
          rw [rhpCayleyInv_rhpCayley hτ hφzb, rhpCayleyInv_rhpCayley hτ hzb]
      _ = 2 * τ * (rhpCayley τ (φ.toComplexFun z) - rhpCayley τ z) /
            ((rhpCayley τ (φ.toComplexFun z) + 1) * (rhpCayley τ z + 1)) :=
          rhpCayleyInv_sub hξ'1 hξ1
  have hdh0 : deriv h z ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hh_diff isOpen_ball hh_inj hzb
  have hφz_ne : φ.toComplexFun z - z ≠ 0 := sub_ne_zero.mpr fun h ↦
    HolSelfMap.isNonElliptic_iff_forall_ne.mp hφ.1 ⟨z, hzb⟩
      (Subtype.ext ((HolMap.toComplexFun_apply_of_mem φ hzb).symm.trans h))
  have hξ_ne : rhpCayley τ (φ.toComplexFun z) - rhpCayley τ z ≠ 0 := fun h ↦
    hφz_ne (by rw [hφ_sub, h, mul_zero, zero_div])
  rw [hH_ξ', hH_ξ, hφ_sub, hH_chain, ← rhpCayley_add_one_div hτ hzb hφzb]
  field_simp [hξ1, hξ'1, h2τ, hdh0, hξ_ne]

/-- Convenience wrapper of `hasNontangentialLimit_sub_div_deriv_mul_sub` for `UnivalentSelfMap`
and `h : unitDisc → ℂ`. -/
theorem hasNontangentialLimit_sub_div_deriv_mul_sub' {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) {h : unitDisc → ℂ}
    (hh_diff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hh_inj : Function.Injective h) :
    Complex.HasNontangentialLimit
      (fun z ↦ (discToComplexFun h (φ.toHolMap.toComplexFun z) - discToComplexFun h z) /
        (deriv (discToComplexFun h) z * (φ.toHolMap.toComplexFun z - z)))
      (HolSelfMap.denjoyWolffPoint φ.toHolMap) 1 :=
  hasNontangentialLimit_sub_div_deriv_mul_sub hφ
    (differentiableOn_discToComplexFun_of_mdifferentiable hh_diff) fun z₁ hz₁ z₂ hz₂ hEq ↦ by
      rw [discToComplexFun_apply_of_mem _ hz₁, discToComplexFun_apply_of_mem _ hz₂] at hEq
      exact congrArg Subtype.val (hh_inj hEq)

/-- Simultaneous Abel-equation corollary of `Proposition positivo2`: if `h (φ z) = h z + b`
(`b ≠ 0`) with `h : unitDisc → ℂ` univalent, then `h'(z) (φ(z) - z)` has nontangential limit `b`
at the Denjoy--Wolff point of parabolic `φ`. -/
theorem hasNontangentialLimit_deriv_mul_sub_of_abel {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) {h : unitDisc → ℂ}
    (hh_diff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hh_inj : Function.Injective h) {b : ℂ}
    (hb : b ≠ 0) (hh_abel : ∀ z : unitDisc, h (φ z) = h z + b) :
    Complex.HasNontangentialLimit
      (fun z ↦ deriv (discToComplexFun h) z * (φ.toHolMap.toComplexFun z - z))
      (HolSelfMap.denjoyWolffPoint φ.toHolMap) b := by
  have hhc_diff := differentiableOn_discToComplexFun_of_mdifferentiable hh_diff
  have hhc_inj : InjOn (discToComplexFun h) unitDisc := fun z₁ hz₁ z₂ hz₂ hEq ↦ by
    rw [discToComplexFun_apply_of_mem _ hz₁, discToComplexFun_apply_of_mem _ hz₂] at hEq
    exact congrArg Subtype.val (hh_inj hEq)
  have hcongr : Complex.HasNontangentialLimit
      (fun z ↦ b / (deriv (discToComplexFun h) z * (φ.toHolMap.toComplexFun z - z)))
      (HolSelfMap.denjoyWolffPoint φ.toHolMap) 1 :=
    hasNontangentialLimit_congr_unitDisc (fun z hz ↦ by
      have hφz : φ.toHolMap.toComplexFun z = (φ ⟨z, hz⟩ : ℂ) := by
        rw [HolMap.toComplexFun_apply_of_mem _ hz]; rfl
      rw [hφz, discToComplexFun_apply h, discToComplexFun_apply_of_mem h hz, hh_abel ⟨z, hz⟩,
        add_sub_cancel_left]) (hasNontangentialLimit_sub_div_deriv_mul_sub' hφ hh_diff hh_inj)
  have hdiv : Complex.HasNontangentialLimit
      (fun z ↦ b / (b / (deriv (discToComplexFun h) z * (φ.toHolMap.toComplexFun z - z))))
      (HolSelfMap.denjoyWolffPoint φ.toHolMap) b := by
    simpa using hasNontangentialLimit_div (Complex.hasNontangentialLimit_const b _) hcongr
      one_ne_zero
  exact hasNontangentialLimit_congr_unitDisc (fun z hz ↦ by
    have hdh : deriv (discToComplexFun h) z ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hhc_diff isOpen_ball hhc_inj hz
    have hφz_ne : φ.toHolMap.toComplexFun z - z ≠ 0 := sub_ne_zero.mpr fun heq ↦
      HolSelfMap.isNonElliptic_iff_forall_ne.mp hφ.1 ⟨z, hz⟩
        (Subtype.ext ((HolMap.toComplexFun_apply_of_mem φ.toHolMap hz).symm.trans heq))
    field_simp [hb, hdh, hφz_ne]) hdiv

/-- **Equation `\eqref{Eq:CDP}`** (Cowen--Pommerenke--Contreras--Díaz-Madrigal--Gumenyuk):
for parabolic `φ : UnivalentSelfMap unitDisc` with Denjoy--Wolff point `τ` and Koenigs function
`h := koenigsFun φ`, `∠lim_{z → τ} h'(z) (φ(z) - z) = 1`. -/
theorem hasNontangentialLimit_deriv_koenigs_mul_sub {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) :
    Complex.HasNontangentialLimit
      (fun z ↦ deriv (discToComplexFun (koenigsFun φ)) z * (φ.toHolMap.toComplexFun z - z))
      (HolSelfMap.denjoyWolffPoint φ.toHolMap) 1 :=
  hasNontangentialLimit_deriv_mul_sub_of_abel hφ (koenigsFun_mdifferentiable φ)
    (koenigsFun_injective φ) one_ne_zero (koenigsFun_intertwine_of_isNonElliptic hφ.1)

/-! ### Part C: Shared Same-Denjoy--Wolff-Point Theorem -/

/-- Any non-identity `ψ` commuting with a parabolic `φ : UnivalentSelfMap unitDisc` is also
parabolic. -/
theorem isParabolic_of_mem_discCentralizer_of_isParabolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) {ψ : UnivalentSelfMap unitDisc}
    (hψ : ψ ∈ discCentralizer φ) (hψ_ne : ψ ≠ 1) : HolSelfMap.IsParabolic ψ.toHolMap := by
  have hφ_ne : φ ≠ 1 := UnivalentSelfMap.toHolMap_ne_one_iff.mp hφ.1.ne_one
  rcases (HolSelfMap.trichotomy ψ.toHolMap).1 with hψ_ell | hψ_hyp | hψ_par
  · exact absurd (HolSelfMap.comm_isElliptic_denjoyWolffPoint
      (UnivalentSelfMap.toHolMap_ne_one_iff.mpr hψ_ne) hφ.1.ne_one
      (mem_discCentralizer_iff_toHolMap.mp hψ).symm hψ_ell).1 hφ.1
  · have hφ_mem : φ ∈ discCentralizer ψ :=
      mem_discCentralizer_iff.mpr (mem_discCentralizer_iff.mp hψ).symm
    exact absurd (discCentralizer_eq_of_mem_discCentralizer_ne_one hψ_hyp hφ_mem hφ_ne).1
      fun h ↦ (HolSelfMap.trichotomy φ.toHolMap).2.2.2 ⟨h, hφ⟩
  · exact hψ_par

private lemma iterate_comm_eq {α : Type*} {f g : α → α} (hcomm : ∀ x, f (g x) = g (f x)) :
    ∀ n : ℕ, ∀ x : α, f^[n] (g x) = g (f^[n] x)
  | 0, _ => rfl
  | n + 1, x => by
    rw [Function.iterate_succ_apply', iterate_comm_eq hcomm n x, hcomm,
      ← Function.iterate_succ_apply' f]

/-- **Shared Denjoy--Wolff Point Theorem**: if `φ` is parabolic, `ψ ≠ 1` commutes with `φ`, and
`φ` and `ψ` admit a univalent simultaneous Abel solution `h`, then `ψ` has the same Denjoy--Wolff
point as `φ`. -/
theorem denjoyWolffPoint_eq_of_isParabolic_comm_abel {φ ψ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (hψ_ne : ψ ≠ 1) (hcomm : φ * ψ = ψ * φ)
    {h : unitDisc → ℂ} (hh_diff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hh_inj : Function.Injective h) {b : ℂ}
    (hhφ : ∀ z : unitDisc, h (φ z) = h z + 1) (hhψ : ∀ z : unitDisc, h (ψ z) = h z + b) :
    HolSelfMap.denjoyWolffPoint ψ.toHolMap = HolSelfMap.denjoyWolffPoint φ.toHolMap := by
  have hψ_mem : ψ ∈ discCentralizer φ := mem_discCentralizer_iff.mpr hcomm
  have hψ : HolSelfMap.IsParabolic ψ.toHolMap :=
    isParabolic_of_mem_discCentralizer_of_isParabolic hφ hψ_mem hψ_ne
  set τ := HolSelfMap.denjoyWolffPoint φ.toHolMap
  set τ_ψ := HolSelfMap.denjoyWolffPoint ψ.toHolMap
  have hτ : ‖τ‖ = 1 := hφ.1.norm_denjoyWolffPoint
  have hτ_ψ : ‖τ_ψ‖ = 1 := hψ.1.norm_denjoyWolffPoint
  by_contra hτ_ne
  let z₀ : unitDisc := ⟨0, zero_mem_unitDisc⟩
  let z : ℕ → ℂ := fun n ↦ ((φ^[n] z₀ : unitDisc) : ℂ)
  let w : ℕ → ℂ := fun n ↦ ψ.toHolMap.toComplexFun (z n)
  have hz_mem : ∀ n : ℕ, z n ∈ Metric.ball (0 : ℂ) 1 := fun n ↦ (φ^[n] z₀).2
  have hw_eq : ∀ n : ℕ, w n = ((φ^[n] (ψ z₀) : unitDisc) : ℂ) := fun n ↦ by
    dsimp only [w, z]; rw [HolMap.toComplexFun_apply, UnivalentMap.coe_toHolMap]
    congr 1; exact (iterate_comm_eq (fun u ↦ by
      simpa [UnivalentSelfMap.mul_apply] using DFunLike.congr_fun hcomm u) n z₀).symm
  have hw_mem : ∀ n : ℕ, w n ∈ Metric.ball (0 : ℂ) 1 :=
    fun n ↦ ψ.toHolMap.mapsTo_toComplexFun (hz_mem n)
  let r : ℝ := ‖(ψ z₀ : ℂ)‖
  have hr_lt : r < 1 := mem_unitDisc_iff.mp (ψ z₀).2
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg (ψ z₀ : ℂ), hr_lt]
  have hph : ∀ n : ℕ, TauCeti.pseudoHyperbolicExpr (w n) (z n) ≤ r := fun n ↦ by
    induction n with
    | zero => rw [hw_eq 0, Function.iterate_zero_apply]; simp [z, z₀, r]
    | succ n ih =>
      have hw' : w (n + 1) = φ.toHolMap.toComplexFun (w n) := by
        rw [hw_eq (n + 1), hw_eq n, Function.iterate_succ_apply', HolMap.toComplexFun_apply]; rfl
      have hz' : z (n + 1) = φ.toHolMap.toComplexFun (z n) := by
        dsimp only [z]; rw [Function.iterate_succ_apply', HolMap.toComplexFun_apply]; rfl
      rw [hw', hz']
      exact (TauCeti.pseudoHyperbolicExpr_map_le φ.toHolMap.differentiableOn_toComplexFun
        φ.toHolMap.mapsTo_toComplexFun (hw_mem n) (hz_mem n)).trans ih
  have hdefect : ∀ n : ℕ, (1 - r ^ 2) * ‖1 - starRingEnd ℂ (z n) * w n‖ ^ 2 ≤
      (1 - ‖w n‖ ^ 2) * (1 - ‖z n‖ ^ 2) := fun n ↦ by
    have hwn := mem_ball_zero_iff.mp (hw_mem n)
    have hzn := mem_ball_zero_iff.mp (hz_mem n)
    have h1 : 1 - r ^ 2 ≤ 1 - TauCeti.pseudoHyperbolicExpr (w n) (z n) ^ 2 := by
      have hnn : 0 ≤ TauCeti.pseudoHyperbolicExpr (w n) (z n) :=
        TauCeti.pseudoHyperbolicExpr_def (w n) (z n) ▸ norm_nonneg _
      nlinarith [hnn, hph n]
    rw [TauCeti.one_sub_pseudoHyperbolicExpr_sq hwn hzn] at h1
    exact (le_div_iff₀ (pow_pos
      (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hwn.le hzn) 2)).mp h1
  have hdil : ∀ n : ℕ, (1 - ‖w n‖) / (1 - ‖z n‖) ∈ Icc (0 : ℝ) (4 / (1 - r ^ 2)) := fun n ↦ by
    have hwn := mem_ball_zero_iff.mp (hw_mem n)
    have hzn := mem_ball_zero_iff.mp (hz_mem n)
    have h1w : 0 < 1 - ‖w n‖ := sub_pos.mpr hwn
    have h1z : 0 < 1 - ‖z n‖ := sub_pos.mpr hzn
    refine ⟨div_nonneg h1w.le h1z.le, (div_le_iff₀ h1z).mpr ?_⟩
    have hlow : 1 - ‖w n‖ ≤ ‖1 - starRingEnd ℂ (z n) * w n‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (z n) * w n)
      rw [norm_one, norm_mul, Complex.norm_conj] at h1; nlinarith [norm_nonneg (w n), hzn]
    have hsq : (1 - r ^ 2) * (1 - ‖w n‖) ^ 2 ≤ 4 * (1 - ‖w n‖) * (1 - ‖z n‖) := calc
      (1 - r ^ 2) * (1 - ‖w n‖) ^ 2
          ≤ (1 - r ^ 2) * ‖1 - starRingEnd ℂ (z n) * w n‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1w.le hlow 2) h1mr2.le
      _ ≤ (1 - ‖w n‖ ^ 2) * (1 - ‖z n‖ ^ 2) := hdefect n
      _ = ((1 - ‖w n‖) * (1 + ‖w n‖)) * ((1 - ‖z n‖) * (1 + ‖z n‖)) := by ring
      _ ≤ ((1 - ‖w n‖) * 2) * ((1 - ‖z n‖) * 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) h1w.le)
              (mul_le_mul_of_nonneg_left (by linarith) h1z.le) (by positivity) (by positivity)
      _ = 4 * (1 - ‖w n‖) * (1 - ‖z n‖) := by ring
    have hcancel : (1 - r ^ 2) * (1 - ‖w n‖) ≤ 4 * (1 - ‖z n‖) :=
      le_of_mul_le_mul_right (by linarith) h1w
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mr2]; linarith
  have hz_lim : Tendsto z atTop (𝓝 τ) := by
    have hiter : ∀ n : ℕ, φ.toHolMap^[n] z₀ = φ^[n] z₀ := fun n ↦ by
      induction n with | zero => rfl | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
    exact (hφ.1.tendsto_iterate z₀).congr fun n ↦ congrArg Subtype.val (hiter n)
  have hw_lim : Tendsto w atTop (𝓝 τ) := by
    have hnorm_sub : Tendsto (fun n : ℕ ↦ ‖w n - z n‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [hτ] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (hz_lim.norm.pow 2)).div_const (1 - r ^ 2))
        (fun n ↦ sq_nonneg _) fun n ↦ ?_
      have hwn := mem_ball_zero_iff.mp (hw_mem n)
      have hzn := mem_ball_zero_iff.mp (hz_mem n)
      have hden_le : ‖w n - z n‖ ≤ r * ‖1 - starRingEnd ℂ (z n) * w n‖ := by
        have hpos : 0 < ‖1 - starRingEnd ℂ (z n) * w n‖ :=
          TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hwn.le hzn
        have hphn := hph n
        rwa [TauCeti.pseudoHyperbolicExpr_def, norm_div, div_le_iff₀ hpos] at hphn
      calc ‖w n - z n‖ ^ 2 ≤ (r * ‖1 - starRingEnd ℂ (z n) * w n‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hden_le 2
        _ ≤ 1 * ‖1 - starRingEnd ℂ (z n) * w n‖ ^ 2 := by
            rw [mul_pow]; gcongr; nlinarith [norm_nonneg (ψ z₀ : ℂ), hr_lt]
        _ ≤ ((1 - ‖w n‖ ^ 2) * (1 - ‖z n‖ ^ 2)) / (1 - r ^ 2) :=
            (le_div_iff₀ h1mr2).mpr (by linarith [hdefect n])
        _ ≤ (1 * (1 - ‖z n‖ ^ 2)) / (1 - r ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              (by nlinarith [norm_nonneg (w n), hwn]) (by nlinarith [norm_nonneg (z n), hzn]))
              h1mr2.le
        _ = (1 - ‖z n‖ ^ 2) / (1 - r ^ 2) := by rw [one_mul]
    have hdiff0 : Tendsto (fun n : ℕ ↦ w n - z n) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa [Real.sqrt_sq (norm_nonneg _)] using hnorm_sub.sqrt)
    simpa using hz_lim.add hdiff0
  obtain ⟨d₀, _, s, hs_mono, hs_lim⟩ := isCompact_Icc.tendsto_subseq hdil
  have hjc := ((Complex.julia_caratheodory_tfae ψ.toHolMap.differentiableOn_toComplexFun
    ψ.toHolMap.mapsTo_toComplexFun hτ).out 2 3).mp
  obtain ⟨η, c₂, hang_ψ'⟩ :=
    hjc ⟨z ∘ s, d₀, fun k ↦ hz_mem (s k), hz_lim.comp hs_mono.tendsto_atTop, hs_lim⟩
  have hE_z : ∀ n : ℕ, ‖τ - z n‖ ^ 2 / (1 - ‖z n‖ ^ 2) ≤ 1 := fun n ↦ by
    have hang_φ : Complex.HasAngularDerivAt φ.toHolMap.toComplexFun τ τ 1 := by
      have := HolSelfMap.hasAngularDerivAt_multiplier_of_isNonElliptic hφ.1; rwa [hφ.2] at this
    have hjul := Complex.julia_lemma_of_hasAngularDerivAt
      φ.toHolMap.differentiableOn_toComplexFun φ.toHolMap.mapsTo_toComplexFun hang_φ
    induction n with
    | zero => simp [z, z₀, hτ]
    | succ k ih =>
      have hzk : z (k + 1) = φ.toHolMap.toComplexFun (z k) := by
        dsimp only [z]; rw [Function.iterate_succ_apply', HolMap.toComplexFun_apply]; rfl
      rw [hzk]; exact (hjul (z k) (hz_mem k)).trans (by simpa using ih)
  have hη : η = τ := by
    have hjul_ψ := Complex.julia_lemma_of_hasAngularDerivAt
      ψ.toHolMap.differentiableOn_toComplexFun ψ.toHolMap.mapsTo_toComplexFun hang_ψ'
    have hbound : ∀ n : ℕ, ‖η - w n‖ ^ 2 ≤ ‖c₂‖ * (1 - ‖w n‖ ^ 2) := fun n ↦ by
      have h1w : 0 < 1 - ‖w n‖ ^ 2 := by
        nlinarith [norm_nonneg (w n), mem_ball_zero_iff.mp (hw_mem n)]
      exact (div_le_iff₀ h1w).mp ((hjul_ψ (z n) (hz_mem n)).trans
        ((mul_le_mul_of_nonneg_left (hE_z n) (norm_nonneg c₂)).trans_eq (mul_one _)))
    have hlim_rhs : Tendsto (fun n : ℕ ↦ ‖c₂‖ * (1 - ‖w n‖ ^ 2)) atTop (𝓝 0) := by
      simpa [hτ] using (tendsto_const_nhds (x := ‖c₂‖)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hw_lim.norm.pow 2))
    have hlim0 : Tendsto (fun n : ℕ ↦ ‖η - w n‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
        (fun n ↦ sq_nonneg _) hbound
    have hw_eta : Tendsto w atTop (𝓝 η) := by
      have h0 := tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa [Real.sqrt_sq (norm_nonneg _)] using hlim0.sqrt)
      simpa using (tendsto_const_nhds (x := η)).sub h0
    exact tendsto_nhds_unique hw_eta hw_lim
  subst hη
  obtain ⟨hd_pos, hc₂_eq⟩ := Complex.HasAngularDerivAt.eq_real_of_fixedPt
    ψ.toHolMap.differentiableOn_toComplexFun ψ.toHolMap.mapsTo_toComplexFun hang_ψ'
  set d : ℝ := ‖c₂‖
  have hd_gt : 1 < d := by
    by_contra hd_le; push Not at hd_le
    let y : ℕ → ℂ := fun n ↦ ((ψ^[n] z₀ : unitDisc) : ℂ)
    have hjul_ψ := Complex.julia_lemma_of_hasAngularDerivAt
      ψ.toHolMap.differentiableOn_toComplexFun ψ.toHolMap.mapsTo_toComplexFun hang_ψ'
    have hE_y : ∀ n : ℕ, ‖τ - y n‖ ^ 2 ≤ 1 - ‖y n‖ ^ 2 := fun n ↦ by
      have hquot : ∀ k : ℕ, ‖τ - y k‖ ^ 2 / (1 - ‖y k‖ ^ 2) ≤ 1 := fun k ↦ by
        induction k with
        | zero => simp [y, z₀, hτ]
        | succ k ih =>
          have hyk : y (k + 1) = ψ.toHolMap.toComplexFun (y k) := by
            dsimp only [y]; rw [Function.iterate_succ_apply', HolMap.toComplexFun_apply]; rfl
          have hE_nn : 0 ≤ ‖τ - y k‖ ^ 2 / (1 - ‖y k‖ ^ 2) :=
            div_nonneg (sq_nonneg _)
              (by nlinarith [norm_nonneg (y k), mem_unitDisc_iff.mp (ψ^[k] z₀).2])
          rw [hyk]
          exact (hjul_ψ (y k) (ψ^[k] z₀).2).trans
            ((mul_le_mul hd_le ih hE_nn zero_le_one).trans_eq (one_mul 1))
      have h1y : 0 < 1 - ‖y n‖ ^ 2 := by
        nlinarith [norm_nonneg (y n), mem_unitDisc_iff.mp (ψ^[n] z₀).2]
      simpa using (div_le_iff₀ h1y).mp (hquot n)
    have hiter_y : ∀ n : ℕ, ψ.toHolMap^[n] z₀ = ψ^[n] z₀ := fun n ↦ by
      induction n with | zero => rfl | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
    have hy_lim : Tendsto y atTop (𝓝 τ_ψ) :=
      (hψ.1.tendsto_iterate z₀).congr fun n ↦ congrArg Subtype.val (hiter_y n)
    have hlim_le := le_of_tendsto_of_tendsto
      (((tendsto_const_nhds (x := τ)).sub hy_lim).norm.pow 2)
      (by simpa [hτ_ψ] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hy_lim.norm.pow 2))
      (Eventually.of_forall hE_y)
    exact hτ_ne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hlim_le (sq_nonneg _))))).symm
  let ξ : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ)
  have hξ_mem : ∀ n : ℕ, ξ n ∈ rightHalfPlaneSet := fun n ↦ by
    rw [mem_rightHalfPlaneSet_iff]; change 0 < ((n + 1 : ℕ) : ℂ).re; norm_cast; positivity
  have hξ_re : ∀ n : ℕ, (ξ n).re = (n : ℝ) + 1 := fun n ↦ by
    change ((n + 1 : ℕ) : ℂ).re = (n : ℝ) + 1; norm_cast
  let z_r : ℕ → ℂ := fun n ↦ rhpCayleyInv τ (ξ n)
  have hz_r_stolz : ∀ n : ℕ, z_r n ∈ Complex.stolzRegion τ 2 := fun n ↦ by
    have hz_eq : z_r n = (((n : ℝ) / ((n : ℝ) + 2) : ℝ) : ℂ) * τ := by
      dsimp only [z_r, rhpCayleyInv, ξ]; push_cast; ring
    have ht_lt : (n : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have ht_nn : 0 ≤ (n : ℝ) / ((n : ℝ) + 2) := by positivity
    have hnorm : ‖z_r n‖ = (n : ℝ) / ((n : ℝ) + 2) := by
      rw [hz_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn, hτ, mul_one]
    have hsub : ‖τ - z_r n‖ = 1 - ‖z_r n‖ := by
      rw [hnorm, hz_eq, show τ - (((n : ℝ) / ((n : ℝ) + 2) : ℝ) : ℂ) * τ =
        ((1 - (n : ℝ) / ((n : ℝ) + 2) : ℝ) : ℂ) * τ by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht_lt.le), hτ, mul_one]
    exact Complex.mem_stolzRegion_iff.mpr
      ⟨rhpCayleyInv_mem_unitDisc hτ (hξ_mem n), by rw [hsub]; linarith [sub_pos.mpr ht_lt]⟩
  have hz_r_tend : Tendsto z_r atTop (𝓝[Complex.stolzRegion τ 2] τ) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have ht1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have ht1' : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 2 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
        exact ht1'.congr fun n ↦ by
          have hden : (n : ℝ) + 2 ≠ 0 := by positivity
          rw [one_sub_div hden]; ring
      have hz_eq : z_r = fun n : ℕ ↦ (((n : ℝ) / ((n : ℝ) + 2) : ℝ) : ℂ) * τ :=
        funext fun n ↦ by dsimp only [z_r, rhpCayleyInv, ξ]; push_cast; ring
      rw [hz_eq]
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp ht1).mul_const τ,
      Eventually.of_forall hz_r_stolz⟩
  let H : ℂ → ℂ := discToComplexFun h ∘ rhpCayleyInv τ
  have hH_diff : DifferentiableOn ℂ H rightHalfPlaneSet :=
    (differentiableOn_discToComplexFun_of_mdifferentiable hh_diff).comp
      (differentiableOn_rhpCayleyInv τ) fun _ hξ ↦ rhpCayleyInv_mem_unitDisc hτ hξ
  have hH_inj : InjOn H rightHalfPlaneSet := fun ξ₁ h₁ ξ₂ h₂ hEq ↦
    injOn_rhpCayleyInv hτ h₁ h₂ <| by
      have hz₁ := rhpCayleyInv_mem_unitDisc hτ h₁
      have hz₂ := rhpCayleyInv_mem_unitDisc hτ h₂
      dsimp only [H, Function.comp_apply] at hEq
      rw [discToComplexFun_apply_of_mem _ hz₁, discToComplexFun_apply_of_mem _ hz₂] at hEq
      exact congrArg Subtype.val (hh_inj hEq)
  have hstep_lim : ∀ (f : HolSelfMap unitDisc) (c : ℝ), 0 < c →
      Complex.HasAngularDerivAt f.toComplexFun τ τ (c : ℂ) →
      Tendsto (fun n : ℕ ↦ (rhpCayley τ (f.toComplexFun (z_r n)) - ξ n) / ((ξ n).re : ℂ))
        atTop (𝓝 (((c⁻¹ - 1 : ℝ) : ℂ))) := fun f c hc hfc ↦ by
    have h1 : Tendsto (fun n : ℕ ↦ (τ - f.toComplexFun (z_r n)) / (τ - z_r n))
        atTop (𝓝 (c : ℂ)) :=
      (Complex.hasNontangentialLimit_iff.mp
        (Complex.hasAngularDerivAt_iff.mp hfc).2.2 2 one_lt_two).comp hz_r_tend
    have h2 : Tendsto (fun n : ℕ ↦ (τ - z_r n) / (τ - f.toComplexFun (z_r n)))
        atTop (𝓝 ((c : ℂ)⁻¹)) := by
      simpa using (h1.inv₀ (Complex.ofReal_ne_zero.mpr hc.ne')).congr fun n ↦ by rw [inv_div]
    have h3 : Tendsto (fun n : ℕ ↦ ((ξ n + 1) / ((ξ n).re : ℂ))) atTop (𝓝 1) := by
      have h1' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1c : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h1'
      have h3' : Tendsto (fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 1) := by
        rw [← Complex.ofReal_one]
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h1c).congr fun _ ↦ rfl
      refine h3'.congr fun n ↦ ?_
      rw [hξ_re n]
      have hden : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (n : ℝ) + 1 ≠ 0)
      dsimp only [ξ]; push_cast; field_simp [hden]
    have hlim0 := h3.mul (h2.sub_const 1)
    have hlim : Tendsto (fun n : ℕ ↦ ((ξ n + 1) / ((ξ n).re : ℂ)) *
        ((τ - z_r n) / (τ - f.toComplexFun (z_r n)) - 1))
        atTop (𝓝 (((c⁻¹ - 1 : ℝ) : ℂ))) := by
      rwa [show (1 : ℂ) * ((c : ℂ)⁻¹ - 1) = (((c⁻¹ - 1 : ℝ) : ℂ)) by push_cast; ring] at hlim0
    refine hlim.congr fun n ↦ ?_
    have hzb := rhpCayleyInv_mem_unitDisc hτ (hξ_mem n)
    have hξ1 := add_one_ne_zero_of_mem_rhp (hξ_mem n)
    have hre0 : ((ξ n).re : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mem_rightHalfPlaneSet_iff.mp (hξ_mem n)).ne'
    have hξ_id : ξ n = rhpCayley τ (z_r n) :=
      (rhpCayley_rhpCayleyInv hτ hξ1).symm
    have hz_def : z_r n = rhpCayleyInv τ (ξ n) := rfl
    have hsub := rhpCayley_sub_div_add_one hτ hzb (f.mapsTo_toComplexFun hzb)
    rw [← hξ_id, ← hz_def] at hsub
    rw [← hsub]; field_simp [hξ1, hre0]
  let u : ℕ → ℂ :=
    fun n ↦ (rhpCayley τ (φ.toHolMap.toComplexFun (z_r n)) - ξ n) / ((ξ n).re : ℂ)
  let v : ℕ → ℂ :=
    fun n ↦ (rhpCayley τ (ψ.toHolMap.toComplexFun (z_r n)) - ξ n) / ((ξ n).re : ℂ)
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    have hang_φ : Complex.HasAngularDerivAt φ.toHolMap.toComplexFun τ τ ((1 : ℝ) : ℂ) := by
      have := HolSelfMap.hasAngularDerivAt_multiplier_of_isNonElliptic hφ.1
      rwa [hφ.2, ← Complex.ofReal_one] at this
    simpa [u] using hstep_lim φ.toHolMap 1 one_pos hang_φ
  have hv_lim : Tendsto v atTop (𝓝 (((d⁻¹ - 1 : ℝ) : ℂ))) := by
    have hang_ψ1 : Complex.HasAngularDerivAt ψ.toHolMap.toComplexFun τ τ (d : ℂ) := by
      rwa [← hc₂_eq]
    simpa [v] using hstep_lim ψ.toHolMap d hd_pos hang_ψ1
  let g : ℕ → ℂ → ℂ := fun n w' ↦
    (H (ξ n + w' * ((ξ n).re : ℂ)) - H (ξ n)) / (deriv H (ξ n) * ((ξ n).re : ℂ))
  have hg_sch : ∀ n : ℕ, Complex.IsSchlicht (g n) :=
    fun n ↦ isSchlicht_rhpShift hH_diff hH_inj (hξ_mem n)
  have hg_u : ∀ n : ℕ, g n (u n) = 1 / (deriv H (ξ n) * ((ξ n).re : ℂ)) := fun n ↦ by
    have hre0 : ((ξ n).re : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mem_rightHalfPlaneSet_iff.mp (hξ_mem n)).ne'
    have harg : ξ n + u n * ((ξ n).re : ℂ) = rhpCayley τ (φ.toHolMap.toComplexFun (z_r n)) := by
      dsimp only [u]; rw [div_mul_cancel₀ _ hre0]; ring
    have hzb := Complex.stolzRegion_subset_ball τ 2 (hz_r_stolz n)
    have hφzb := φ.toHolMap.mapsTo_toComplexFun hzb
    dsimp only [g]; rw [harg]
    have hHΦ : H (rhpCayley τ (φ.toHolMap.toComplexFun (z_r n))) = H (ξ n) + 1 := by
      have hzu : z_r n ∈ unitDisc := mem_unitDisc_iff.mpr (mem_ball_zero_iff.mp hzb)
      dsimp only [H, Function.comp_apply]
      rw [rhpCayleyInv_rhpCayley hτ hφzb,
        show φ.toHolMap.toComplexFun (z_r n) = (φ ⟨z_r n, hzu⟩ : ℂ) by
          rw [HolMap.toComplexFun_apply_of_mem _ hzu]; rfl,
        discToComplexFun_apply h, discToComplexFun_apply_of_mem h hzu, hhφ ⟨z_r n, hzu⟩]
    rw [hHΦ, add_sub_cancel_left]
  have hg_v : ∀ n : ℕ, g n (v n) = b * g n (u n) := fun n ↦ by
    have hre0 : ((ξ n).re : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mem_rightHalfPlaneSet_iff.mp (hξ_mem n)).ne'
    have harg : ξ n + v n * ((ξ n).re : ℂ) = rhpCayley τ (ψ.toHolMap.toComplexFun (z_r n)) := by
      dsimp only [v]; rw [div_mul_cancel₀ _ hre0]; ring
    have hzb := Complex.stolzRegion_subset_ball τ 2 (hz_r_stolz n)
    have hψzb := ψ.toHolMap.mapsTo_toComplexFun hzb
    rw [hg_u n]; dsimp only [g]; rw [harg]
    have hHΨ : H (rhpCayley τ (ψ.toHolMap.toComplexFun (z_r n))) = H (ξ n) + b := by
      have hzu : z_r n ∈ unitDisc := mem_unitDisc_iff.mpr (mem_ball_zero_iff.mp hzb)
      dsimp only [H, Function.comp_apply]
      rw [rhpCayleyInv_rhpCayley hτ hψzb,
        show ψ.toHolMap.toComplexFun (z_r n) = (ψ ⟨z_r n, hzu⟩ : ℂ) by
          rw [HolMap.toComplexFun_apply_of_mem _ hzu]; rfl,
        discToComplexFun_apply h, discToComplexFun_apply_of_mem h hzu, hhψ ⟨z_r n, hzu⟩]
    rw [hHΨ, add_sub_cancel_left, mul_one_div]
  have hgu_lim : Tendsto (fun n : ℕ ↦ ‖g n (u n)‖) atTop (𝓝 0) := by
    have hu_norm : Tendsto (fun n : ℕ ↦ ‖u n‖) atTop (𝓝 0) := by simpa using hu_lim.norm
    have hu_ub : Tendsto (fun n : ℕ ↦ ‖u n‖ / (1 - ‖u n‖) ^ 2) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ ↦ ‖u n‖ / (1 - ‖u n‖) ^ 2) atTop (𝓝 (0 / (1 - 0) ^ 2)) :=
        hu_norm.div (((tendsto_const_nhds (x := (1 : ℝ))).sub hu_norm).pow 2) (by simp)
      simpa using hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu_ub
      (Eventually.of_forall fun n ↦ norm_nonneg _) ?_
    filter_upwards [(hu_norm.eventually (gt_mem_nhds zero_lt_one))] with n hn
    exact (Complex.norm_bounds_of_isSchlicht (hg_sch n) (mem_ball_zero_iff.mpr hn)).2
  have hgv_lim : Tendsto (fun n : ℕ ↦ ‖g n (v n)‖) atTop (𝓝 0) := by
    simpa [hg_v] using tendsto_const_nhds.mul hgu_lim
  have hdv : 0 < 1 - d⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hd_gt)
  have hdv_lt : ‖((d⁻¹ - 1 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith [inv_pos.mpr hd_pos]
  have hv_norm_lim : Tendsto (fun n : ℕ ↦ ‖v n‖) atTop (𝓝 (1 - d⁻¹)) := by
    have h1 := hv_lim.norm
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith), neg_sub] at h1
  have hgv_lb : ∀ᶠ n in atTop, ‖v n‖ / (1 + ‖v n‖) ^ 2 ≤ ‖g n (v n)‖ := by
    filter_upwards [(hv_lim.norm.eventually (gt_mem_nhds hdv_lt))] with n hn
    exact (Complex.norm_bounds_of_isSchlicht (hg_sch n) (mem_ball_zero_iff.mpr hn)).1
  have hlow_lim : Tendsto (fun n : ℕ ↦ ‖v n‖ / (1 + ‖v n‖) ^ 2) atTop
      (𝓝 ((1 - d⁻¹) / (1 + (1 - d⁻¹)) ^ 2)) :=
    hv_norm_lim.div (((tendsto_const_nhds (x := (1 : ℝ))).add hv_norm_lim).pow 2) (by positivity)
  exact absurd (le_of_tendsto_of_tendsto hlow_lim hgv_lim hgv_lb)
    (not_le.mpr (div_pos hdv (by positivity)))

/-! ### Part D: `Thm:0HS`, `RM_0HS`, and `PR_emb-dichotomy-P0HS` -/

/-- Inverse centralizer isomorphism `sMapParabolicZeroStep φ ψ := ∠lim_{z → τ} (ψ(z) - z) /
(φ(z) - z)` for parabolic zero-step `φ` (`Theorem \label{Thm:0HS}`). -/
@[expose] def sMapParabolicZeroStep (φ : UnivalentSelfMap unitDisc) (ψ : discCentralizer φ) : ℂ :=
  limUnder (𝓝[Complex.stolzRegion (HolSelfMap.denjoyWolffPoint φ.toHolMap) 2]
      (HolSelfMap.denjoyWolffPoint φ.toHolMap))
    (fun z ↦ ((ψ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z - z) /
      (φ.toHolMap.toComplexFun z - z))

/-- Definitional formula for `sMapParabolicZeroStep`. -/
lemma sMapParabolicZeroStep_def (φ : UnivalentSelfMap unitDisc) (ψ : discCentralizer φ) :
    sMapParabolicZeroStep φ ψ =
      limUnder (𝓝[Complex.stolzRegion (HolSelfMap.denjoyWolffPoint φ.toHolMap) 2]
          (HolSelfMap.denjoyWolffPoint φ.toHolMap))
        (fun z ↦ ((ψ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z - z) /
          (φ.toHolMap.toComplexFun z - z)) := rfl

private lemma sMapParabolicZeroStep_spec {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (ψ : discCentralizer φ) :
    Complex.HasNontangentialLimit
        (fun z ↦ ((ψ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z - z) /
          (φ.toHolMap.toComplexFun z - z))
        (HolSelfMap.denjoyWolffPoint φ.toHolMap) (sMapParabolicZeroStep φ ψ) ∧
      (∀ z : unitDisc, koenigsFun φ (ψ.1 z) = koenigsFun φ z + sMapParabolicZeroStep φ ψ) := by
  obtain ⟨b, _, hb⟩ := exists_koenigsFun_comp_eq_add_complex_of_isParabolic_zeroStep hφ h0 ψ.2
  set τ := HolSelfMap.denjoyWolffPoint φ.toHolMap
  have hlim : Complex.HasNontangentialLimit
      (fun z ↦ ((ψ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z - z) /
        (φ.toHolMap.toComplexFun z - z)) τ b := by
    by_cases h1 : ψ.1 = 1
    · have hb0 : b = 0 := by
        have h := hb ⟨0, zero_mem_unitDisc⟩; rw [h1] at h; exact add_eq_left.mp h.symm
      rw [hb0]
      exact hasNontangentialLimit_congr_unitDisc (fun z hz ↦ by
        rw [h1, (1 : UnivalentSelfMap unitDisc).toHolMap.toComplexFun_apply_of_mem hz]; simp)
        (Complex.hasNontangentialLimit_const 0 τ)
    · have hb0 : b ≠ 0 := fun h0' ↦ h1 <| UnivalentMap.ext fun z ↦ koenigsFun_injective φ <| by
        rw [hb z, h0', add_zero]; rfl
      have hψ_dw := denjoyWolffPoint_eq_of_isParabolic_comm_abel hφ h1
        (mem_discCentralizer_iff.mp ψ.2) (koenigsFun_mdifferentiable φ)
        (koenigsFun_injective φ) (koenigsFun_intertwine_of_isNonElliptic hφ.1) hb
      have hψ_lim := hasNontangentialLimit_deriv_mul_sub_of_abel
        (isParabolic_of_mem_discCentralizer_of_isParabolic hφ ψ.2 h1)
        (koenigsFun_mdifferentiable φ) (koenigsFun_injective φ) hb0 hb
      rw [hψ_dw] at hψ_lim
      have hdiv := hasNontangentialLimit_div hψ_lim
        (hasNontangentialLimit_deriv_koenigs_mul_sub hφ) one_ne_zero
      rw [div_one] at hdiv
      exact hasNontangentialLimit_congr_unitDisc (fun z hz ↦ by
        have hdk : deriv (discToComplexFun (koenigsFun φ)) z ≠ 0 :=
          TauCeti.deriv_ne_zero_of_injOn (differentiableOn_discToComplexFun_koenigsFun φ)
            isOpen_ball (injOn_discToComplexFun_koenigsFun φ) hz
        field_simp [hdk]) hdiv
  have : (𝓝[Complex.stolzRegion τ 2] τ).NeBot :=
    Complex.stolzRegion_nhdsWithin_neBot hφ.1.norm_denjoyWolffPoint one_lt_two
  have hs_eq : sMapParabolicZeroStep φ ψ = b :=
    (Complex.hasNontangentialLimit_iff.mp hlim 2 one_lt_two).limUnder_eq
  rw [hs_eq]; exact ⟨hlim, hb⟩

/-- **Theorem `\label{Thm:0HS}` (nontangential limit existence)**: for parabolic zero-step `φ`
and `ψ ∈ discCentralizer φ`, `(ψ(z) - z) / (φ(z) - z)` has nontangential limit
`sMapParabolicZeroStep φ ψ` at the Denjoy--Wolff point of `φ`. -/
theorem hasNontangentialLimit_sMapParabolicZeroStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (ψ : discCentralizer φ) :
    Complex.HasNontangentialLimit
      (fun z ↦ ((ψ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z - z) /
        (φ.toHolMap.toComplexFun z - z))
      (HolSelfMap.denjoyWolffPoint φ.toHolMap) (sMapParabolicZeroStep φ ψ) :=
  (sMapParabolicZeroStep_spec hφ h0 ψ).1

/-- `koenigsFun φ ∘ ψ = koenigsFun φ + sMapParabolicZeroStep φ ψ`. -/
theorem koenigsFun_comp_eq_add_sMapParabolicZeroStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (ψ : discCentralizer φ) (z : unitDisc) :
    koenigsFun φ (ψ.1 z) = koenigsFun φ z + sMapParabolicZeroStep φ ψ :=
  (sMapParabolicZeroStep_spec hφ h0 ψ).2 z

/-- Evaluation identity `sMapParabolicZeroStep φ ψ = koenigsFun φ (ψ 0)`. -/
theorem sMapParabolicZeroStep_eq_koenigsFun_zero {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (ψ : discCentralizer φ) :
    sMapParabolicZeroStep φ ψ = koenigsFun φ (ψ.1 ⟨0, zero_mem_unitDisc⟩) := by
  have h := koenigsFun_comp_eq_add_sMapParabolicZeroStep hφ h0 ψ ⟨0, zero_mem_unitDisc⟩
  rw [koenigsFun_zero_of_isParabolic_zeroStep hφ h0, zero_add] at h
  exact h.symm

/-- Every value `sMapParabolicZeroStep φ ψ` belongs to `koenigsShiftSemigroup φ`. -/
lemma sMapParabolicZeroStep_mem_koenigsShiftSemigroup {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (ψ : discCentralizer φ) : sMapParabolicZeroStep φ ψ ∈ koenigsShiftSemigroup φ :=
  mem_koenigsShiftSemigroup_iff.mpr fun _ ⟨z, hz⟩ ↦
    ⟨ψ.1 z, hz ▸ koenigsFun_comp_eq_add_sMapParabolicZeroStep hφ h0 ψ z⟩

/-- Right inverse identity `tMap φ hφ.1 (sMapParabolicZeroStep φ ψ) = ψ`. -/
@[simp] theorem tMap_sMapParabolicZeroStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (ψ : discCentralizer φ) :
    tMap φ hφ.1 ⟨sMapParabolicZeroStep φ ψ,
      sMapParabolicZeroStep_mem_koenigsShiftSemigroup hφ h0 ψ⟩ = ψ :=
  Subtype.ext <| UnivalentMap.ext fun z ↦ Subtype.ext <| congrArg Subtype.val <|
    koenigsFun_injective φ <| by
      change koenigsFun φ ((tMap φ hφ.1 _ : UnivalentSelfMap unitDisc) z) = koenigsFun φ (ψ.1 z)
      rw [koenigsFun_tMap, koenigsFun_comp_eq_add_sMapParabolicZeroStep hφ h0 ψ z]

/-- Left inverse identity `sMapParabolicZeroStep φ (tMap φ hφ.1 b) = b.1`. -/
@[simp] theorem sMapParabolicZeroStep_tMap {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (b : koenigsShiftSemigroup φ) : sMapParabolicZeroStep φ (tMap φ hφ.1 b) = b.1 := by
  rw [sMapParabolicZeroStep_eq_koenigsFun_zero hφ h0, koenigsFun_tMap,
    koenigsFun_zero_of_isParabolic_zeroStep hφ h0, zero_add]

/-- `sMapParabolicZeroStep φ 1 = 0`. -/
@[simp] theorem sMapParabolicZeroStep_one {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) :
    sMapParabolicZeroStep φ 1 = 0 := by
  rw [sMapParabolicZeroStep_eq_koenigsFun_zero hφ h0]
  exact koenigsFun_zero_of_isParabolic_zeroStep hφ h0

/-- `sMapParabolicZeroStep φ` is a semigroup homomorphism `(discCentralizer φ, *) → (ℂ, +)`. -/
theorem sMapParabolicZeroStep_mul {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (ψ₁ ψ₂ : discCentralizer φ) :
    sMapParabolicZeroStep φ (ψ₁ * ψ₂) =
      sMapParabolicZeroStep φ ψ₁ + sMapParabolicZeroStep φ ψ₂ := by
  obtain ⟨b₁, rfl⟩ := tMap_surjective_of_isParabolic_zeroStep hφ h0 ψ₁
  obtain ⟨b₂, rfl⟩ := tMap_surjective_of_isParabolic_zeroStep hφ h0 ψ₂
  rw [← tMap_add φ hφ.1, sMapParabolicZeroStep_tMap hφ h0, sMapParabolicZeroStep_tMap hφ h0,
    sMapParabolicZeroStep_tMap hφ h0]

@[simp] theorem sMapParabolicZeroStep_eq_zero_iff {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    {ψ : discCentralizer φ} : sMapParabolicZeroStep φ ψ = 0 ↔ ψ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sMapParabolicZeroStep_one hφ h0⟩
  rw [← tMap_sMapParabolicZeroStep hφ h0 ψ, ← tMap_zero φ hφ.1]; congr 1; exact Subtype.ext h

/-- Continuity of `sMapParabolicZeroStep φ : discCentralizer φ → ℂ`. -/
@[continuity] theorem continuous_sMapParabolicZeroStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) :
    Continuous (sMapParabolicZeroStep φ) := by
  have heq : sMapParabolicZeroStep φ = fun ψ : discCentralizer φ ↦
      koenigsFun φ (ψ.1 ⟨0, zero_mem_unitDisc⟩) :=
    funext (sMapParabolicZeroStep_eq_koenigsFun_zero hφ h0)
  rw [heq]
  exact (koenigsFun_mdifferentiable φ).continuous.comp
    ((HolMap.continuous_eval ⟨0, zero_mem_unitDisc⟩).comp
      (UnivalentMap.isInducing_toHolMap.continuous.comp continuous_subtype_val))

/-- **Theorem `\label{Thm:0HS}`**: for parabolic zero-step `φ`, `tMap` is a homeomorphic
semigroup isomorphism `koenigsShiftSemigroup φ ≃ₜ discCentralizer φ` with inverse
`sMapParabolicZeroStep`. -/
@[expose] def centralizerHomeomorph_of_isParabolic_zeroStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) :
    koenigsShiftSemigroup φ ≃ₜ discCentralizer φ where
  toFun := tMap φ hφ.1
  invFun ψ := ⟨sMapParabolicZeroStep φ ψ,
    sMapParabolicZeroStep_mem_koenigsShiftSemigroup hφ h0 ψ⟩
  left_inv b := Subtype.ext (sMapParabolicZeroStep_tMap hφ h0 b)
  right_inv ψ := tMap_sMapParabolicZeroStep hφ h0 ψ
  continuous_toFun := continuous_tMap φ hφ.1
  continuous_invFun := (continuous_sMapParabolicZeroStep hφ h0).subtype_mk _

@[simp, grind =] lemma centralizerHomeomorph_of_isParabolic_zeroStep_apply
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) (b : koenigsShiftSemigroup φ) :
    centralizerHomeomorph_of_isParabolic_zeroStep hφ h0 b = tMap φ hφ.1 b := rfl

@[simp, grind =] lemma centralizerHomeomorph_of_isParabolic_zeroStep_symm_apply
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) (ψ : discCentralizer φ) :
    ((centralizerHomeomorph_of_isParabolic_zeroStep hφ h0).symm ψ : ℂ) =
      sMapParabolicZeroStep φ ψ := rfl

/-- Uniqueness of the simultaneous Abel constant (`main.tex`, §5): for parabolic zero-step `φ` and
`ψ ∈ discCentralizer φ`, `sMapParabolicZeroStep φ ψ` is the unique complex constant `c` admitting
a univalent simultaneous solution to `h_* ∘ φ = h_* + 1` and `h_* ∘ ψ = h_* + c`. -/
theorem unique_abel_const_of_isParabolic_zeroStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (ψ : discCentralizer φ) {hstar : unitDisc → ℂ}
    (hh_diff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) hstar) (hh_inj : Function.Injective hstar) {c : ℂ}
    (hstar_φ : ∀ z : unitDisc, hstar (φ z) = hstar z + 1)
    (hstar_ψ : ∀ z : unitDisc, hstar (ψ.1 z) = hstar z + c) :
    c = sMapParabolicZeroStep φ ψ := by
  by_cases h1 : ψ = 1
  · subst h1; rw [sMapParabolicZeroStep_one hφ h0]
    exact add_eq_left.mp (hstar_ψ ⟨0, zero_mem_unitDisc⟩).symm
  · have hne : ψ.1 ≠ 1 := fun heq ↦ h1 (Subtype.ext heq)
    have hc0 : c ≠ 0 := fun h0' ↦ hne <| UnivalentMap.ext fun z ↦ hh_inj <| by
      rw [hstar_ψ z, h0', add_zero]; rfl
    have hψ_dw := denjoyWolffPoint_eq_of_isParabolic_comm_abel hφ hne
      (mem_discCentralizer_iff.mp ψ.2) hh_diff hh_inj hstar_φ hstar_ψ
    have hφ_lim :=
      hasNontangentialLimit_deriv_mul_sub_of_abel hφ hh_diff hh_inj one_ne_zero hstar_φ
    have hψ_lim := hasNontangentialLimit_deriv_mul_sub_of_abel
      (isParabolic_of_mem_discCentralizer_of_isParabolic hφ ψ.2 hne) hh_diff hh_inj hc0 hstar_ψ
    rw [hψ_dw] at hψ_lim
    have hdiv := hasNontangentialLimit_div hψ_lim hφ_lim one_ne_zero
    rw [div_one] at hdiv
    have hc_lim : Complex.HasNontangentialLimit
        (fun z ↦ ((ψ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z - z) /
          (φ.toHolMap.toComplexFun z - z))
        (HolSelfMap.denjoyWolffPoint φ.toHolMap) c :=
      hasNontangentialLimit_congr_unitDisc (fun z hz ↦ by
        have hdk : deriv (discToComplexFun hstar) z ≠ 0 :=
          TauCeti.deriv_ne_zero_of_injOn
            (differentiableOn_discToComplexFun_of_mdifferentiable hh_diff)
            isOpen_ball (fun z₁ hz₁ z₂ hz₂ hEq ↦ by
              rw [discToComplexFun_apply_of_mem _ hz₁,
                discToComplexFun_apply_of_mem _ hz₂] at hEq
              exact congrArg Subtype.val (hh_inj hEq)) hz
        field_simp [hdk]) hdiv
    exact hasNontangentialLimit_eq hφ.1.norm_denjoyWolffPoint hc_lim
      (hasNontangentialLimit_sMapParabolicZeroStep hφ h0 ψ)

/-- No parabolic self-map of zero hyperbolic step is an automorphism of `unitDisc`. -/
theorem not_isAutomorphism_of_isParabolic_zeroStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) :
    ¬ φ.IsAutomorphism := fun haut ↦ koenigsDom_ne_univ φ <| by
  rw [koenigsDom_eq_horizStrip_of_isAutomorphism hφ.1 haut,
    canonicalModelInterval_eq_univ_of_isParabolic_zeroStep hφ h0]
  ext; simp [mem_horizStrip_iff]

/-- **Remark `\label{RM_0HS}`**: for parabolic zero-step `φ`, `discCentralizer φ` consists
precisely of shifts `tMap φ hφ.1 c` with `c ∈ ℂ \ (-∞, 0)` and
`koenigsDom φ + c ⊆ koenigsDom φ`. -/
theorem mem_discCentralizer_iff_shift_of_isParabolic_zeroStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (ψ : UnivalentSelfMap unitDisc) :
    ψ ∈ discCentralizer φ ↔
      ∃ c : ℂ, c ∉ Complex.ofReal '' Set.Iio (0 : ℝ) ∧
        ∃ hc : c ∈ koenigsShiftSemigroup φ,
          ψ = (tMap φ hφ.1 ⟨c, hc⟩ : UnivalentSelfMap unitDisc) := by
  refine ⟨fun hψ ↦ ?_, fun ⟨c, _, hc, h⟩ ↦ h ▸ (tMap φ hφ.1 ⟨c, hc⟩).2⟩
  obtain ⟨b, hb⟩ := tMap_surjective_of_isParabolic_zeroStep hφ h0 ⟨ψ, hψ⟩
  refine ⟨b.1, ?_, b.2, congrArg Subtype.val hb.symm⟩
  rintro ⟨x, hx, hxeq⟩
  exact neg_real_notMem_koenigsShiftSemigroup_of_not_isAutomorphism hφ.1
    (not_isAutomorphism_of_isParabolic_zeroStep hφ h0) hx (hxeq ▸ b.2)

/-- **Theorem `\label{PR_emb-dichotomy-P0HS}`**: for parabolic `φ` (stated in the paper for
parabolic zero-step `φ`, and holding for all parabolic `φ`), either `0` has a sectorial
neighborhood `{0 < |c| < ρ, |Arg c| < δ}` disjoint from `koenigsShiftSemigroup φ`, or `φ` embeds
into a unique continuous one-parameter semigroup `Φ`. -/
theorem parabolic_zeroStep_dichotomy {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) :
    Xor
      (∃ ρ > 0, ∃ δ > 0,
        Disjoint (koenigsShiftSemigroup φ)
          {c : ℂ | 0 < ‖c‖ ∧ ‖c‖ < ρ ∧ |Complex.arg c| < δ})
      (∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ),
        semigroupSelfMap hΦ zero_le_one = φ ∧
        (∀ (Φ' : ℝ → ℂ → ℂ) (hΦ' : Complex.IsHolomorphicSemigroup Φ'),
          semigroupSelfMap hΦ' zero_le_one = φ →
          ∀ {t : ℝ} (ht : 0 ≤ t), semigroupSelfMap hΦ' ht = semigroupSelfMap hΦ ht)) := by
  by_cases hdisj : ∃ ρ > 0, ∃ δ > 0,
      Disjoint (koenigsShiftSemigroup φ) {c : ℂ | 0 < ‖c‖ ∧ ‖c‖ < ρ ∧ |Complex.arg c| < δ}
  · refine Or.inl ⟨hdisj, fun ⟨Φ, hΦ, hone, _⟩ ↦ ?_⟩
    obtain ⟨ρ, hρ, δ, hδ, hdj⟩ := hdisj
    have hstar := (isEmbeddable_iff_starlike_koenigsDom hφ.1).mp ⟨Φ, hΦ, hone⟩
    set t : ℝ := min (ρ / 2) 1
    have ht_pos : 0 < t := lt_min (half_pos hρ) one_pos
    have ht_mem : (t : ℂ) ∈ koenigsShiftSemigroup φ :=
      mem_koenigsShiftSemigroup_iff.mpr fun w hw ↦ hstar w hw t ht_pos.le
    have ht_sec : (t : ℂ) ∈ {c : ℂ | 0 < ‖c‖ ∧ ‖c‖ < ρ ∧ |Complex.arg c| < δ} := by
      refine ⟨by simpa [Real.norm_of_nonneg ht_pos.le] using ht_pos,
        by rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
           exact (min_le_left _ _).trans_lt (half_lt_self hρ), ?_⟩
      simpa [Complex.arg_ofReal_of_nonneg ht_pos.le] using hδ
    exact Set.disjoint_left.mp hdj ht_mem ht_sec
  · refine Or.inr ⟨?_, hdisj⟩
    have hshift_nonneg : ∀ t : ℝ, 0 ≤ t → (t : ℂ) ∈ koenigsShiftSemigroup φ := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · rw [Complex.ofReal_zero]; exact zero_mem_koenigsShiftSemigroup φ
      have hex : ∀ n : ℕ, ∃ c ∈ koenigsShiftSemigroup φ,
          0 < ‖c‖ ∧ ‖c‖ < 1 / ((n : ℝ) + 1) ∧ |Complex.arg c| < 1 / ((n : ℝ) + 1) := fun n ↦ by
        by_contra hnot; apply hdisj
        refine ⟨1 / ((n : ℝ) + 1), by positivity, 1 / ((n : ℝ) + 1), by positivity, ?_⟩
        rw [Set.disjoint_left]; intro c hc hcsec; exact hnot ⟨c, hc, hcsec⟩
      choose c hc_mem hc_pos hc_lt hθ_lt using hex
      let m : ℕ → ℕ := fun n ↦ Nat.floor (t / ‖c n‖)
      have hr_lim : Tendsto (fun n : ℕ ↦ ‖c n‖) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (fun n ↦ (hc_pos n).le) (fun n ↦ (hc_lt n).le)
      have hθ_lim : Tendsto (fun n : ℕ ↦ Complex.arg (c n)) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr <|
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            (fun n ↦ norm_nonneg _) (fun n ↦ (hθ_lt n).le)
      have hmr_lim : Tendsto (fun n : ℕ ↦ (m n : ℝ) * ‖c n‖) atTop (𝓝 t) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hr_lim.eventually (gt_mem_nhds hε))
        refine ⟨N, fun n hn ↦ ?_⟩
        have h1 : (m n : ℝ) * ‖c n‖ ≤ t :=
          (le_div_iff₀ (hc_pos n)).mp (Nat.floor_le (div_nonneg ht_pos.le (hc_pos n).le))
        have h2 : t < (m n : ℝ) * ‖c n‖ + ‖c n‖ := by
          simpa [m, add_mul, one_mul] using
            (div_lt_iff₀ (hc_pos n)).mp (Nat.lt_floor_add_one (t / ‖c n‖))
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith [hN n hn]
      have hexp_lim : Tendsto (fun n : ℕ ↦ Complex.exp ((Complex.arg (c n) : ℂ) * I))
          atTop (𝓝 1) := by
        have h := Complex.continuous_exp.continuousAt.tendsto.comp
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hθ_lim).mul_const I)
        simpa [Function.comp_def] using h
      have hseq_lim : Tendsto (fun n : ℕ ↦ (m n : ℂ) * c n) atTop (𝓝 (t : ℂ)) := by
        have heq : (fun n : ℕ ↦ (m n : ℂ) * c n) = fun n : ℕ ↦
            (((m n : ℝ) * ‖c n‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg (c n) : ℂ) * I) :=
          funext fun n ↦ by
            conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (c n)]
            push_cast; ring
        rw [heq]
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hmr_lim).mul hexp_lim
      exact (isClosed_koenigsShiftSemigroup φ).mem_of_tendsto hseq_lim
        (Eventually.of_forall fun n ↦ by
          simpa [nsmul_eq_mul] using nsmul_mem_koenigsShiftSemigroup (hc_mem n) (m n))
    obtain ⟨Φ, hΦ, hone⟩ := (isEmbeddable_iff_starlike_koenigsDom hφ.1).mpr fun w hw t ht ↦
      mem_koenigsShiftSemigroup_iff.mp (hshift_nonneg t ht) w hw
    exact ⟨Φ, hΦ, hone, fun Φ' hΦ' hone' t ht ↦
      semigroupSelfMap_eq_of_one_eq hφ.1 hΦ' hΦ hone' hone ht⟩

end Papers.arxiv_2311_04134

end
