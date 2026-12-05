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

public import PaperLib.Analysis.Complex.AngularDerivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Papers.arxiv_2311_04134.FunctionSpaces
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Dynamical Classification of Unit Disc Self-Maps (`arXiv:2311.04134`)

This module formalizes the generalized Cayley transform at boundary points, the Denjoy--Wolff
classification of holomorphic self-maps of `unitDisc`, and commuting elliptic self-maps from
`main.tex` (§2.2–§2.3):

1. **Generalized Cayley transform (`cayleyAt`, `cayleyInvAt`)**: conformal equivalence between
   `unitDisc` and `upperHalfPlaneSet` sending a boundary point `τ ∈ sphere 0 1` to `∞`, with
   exact hyperbolic distance and imaginary-part formulas.
2. **Denjoy--Wolff classification (`HolSelfMap unitDisc`)**: elliptic automorphisms
   (`IsEllipticAut`), Denjoy--Wolff point (`denjoyWolffPoint`), multiplier (`multiplier`),
   trichotomy into elliptic, hyperbolic, and parabolic self-maps (`IsElliptic`, `IsHyperbolic`,
   `IsParabolic`), and shared Denjoy--Wolff point for commuting elliptic maps.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.04134`):
- Section 2.2 (lines 362–382): `denjoyWolffPoint`, `multiplier`, `IsElliptic`, `IsNonElliptic`,
  `IsHyperbolic`, `IsParabolic`, `trichotomy`.
- Section 2.3 (lines 389–390): `comm_isElliptic_denjoyWolffPoint`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Bornology Complex Filter Metric Set Topology
open scoped ComplexConjugate Manifold UpperHalfPlane

/-! ### Generalized Cayley Transform at Boundary Points -/

section CayleyAt

/-- Generalized Cayley transform `z ↦ I * (τ + z) / (τ - z)` mapping `unitDisc` onto
`upperHalfPlaneSet` and sending `τ ∈ sphere (0 : ℂ) 1` to `∞`. -/
@[expose] def cayleyAt (τ z : ℂ) : ℂ :=
  I * (τ + z) / (τ - z)

/-- Inverse generalized Cayley transform `w ↦ τ * (w - I) / (w + I)` mapping
`upperHalfPlaneSet` onto `unitDisc`. -/
@[expose] def cayleyInvAt (τ w : ℂ) : ℂ :=
  τ * (w - I) / (w + I)

private lemma cayleyAt_eq_std {τ : ℂ} (hτ : ‖τ‖ = 1) (z : ℂ) :
    cayleyAt τ z = I * (1 + starRingEnd ℂ τ * z) / (1 - starRingEnd ℂ τ * z) := by
  have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  have hτc : τ * starRingEnd ℂ τ = 1 := by
    rw [mul_conj', hτ]
    norm_num
  dsimp only [cayleyAt]
  rw [← show τ * (1 + starRingEnd ℂ τ * z) = τ + z by linear_combination z * hτc,
    ← show τ * (1 - starRingEnd ℂ τ * z) = τ - z by linear_combination -z * hτc]
  field_simp [hτ0]

private lemma cayleyInvAt_eq_std (τ w : ℂ) :
    cayleyInvAt τ w = τ * ((w - I) / (w + I)) := by
  dsimp only [cayleyInvAt]
  ring

lemma cayleyAt_cayleyInvAt {τ w : ℂ} (hτ : ‖τ‖ = 1) (hw : w + I ≠ 0) :
    cayleyAt τ (cayleyInvAt τ w) = w := by
  have hτc : starRingEnd ℂ τ * τ = 1 := by
    rw [conj_mul', hτ]
    norm_num
  rw [cayleyAt_eq_std hτ, cayleyInvAt_eq_std, ← mul_assoc, hτc, one_mul]
  exact TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub hw

lemma cayleyInvAt_cayleyAt {τ z : ℂ} (hτ : ‖τ‖ = 1) (hz : z ∈ unitDisc) :
    cayleyInvAt τ (cayleyAt τ z) = z := by
  have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  have hsub : τ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have : ‖z‖ < 1 := mem_unitDisc_iff.mp hz
    rw [← h, hτ] at this
    exact lt_irrefl 1 this
  have hmem_uhp : cayleyAt τ z ∈ upperHalfPlaneSet := by
    rw [cayleyAt_eq_std hτ]
    have hrot : starRingEnd ℂ τ * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hτ, one_mul]
      exact mem_unitDisc_iff.mp hz
    exact TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hrot
  have hden : cayleyAt τ z + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hmem_uhp.le
  dsimp only [cayleyInvAt, cayleyAt] at hden ⊢
  field_simp [hsub, hden, hτ0]
  ring

theorem bijOn_cayleyAt {τ : ℂ} (hτ : ‖τ‖ = 1) :
    Set.BijOn (cayleyAt τ) unitDisc upperHalfPlaneSet := by
  have hrot : Set.BijOn (fun z : ℂ ↦ starRingEnd ℂ τ * z) unitDisc unitDisc := by
    refine ⟨fun z hz ↦ ?_, fun z₁ _ z₂ _ h ↦ ?_, fun w hw ↦ ⟨τ * w, ?_, ?_⟩⟩
    · rw [mem_unitDisc_iff, norm_mul, Complex.norm_conj, hτ, one_mul]
      exact mem_unitDisc_iff.mp hz
    · have hτc : starRingEnd ℂ τ ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [Complex.norm_conj, hτ]; exact one_ne_zero)
      exact mul_left_cancel₀ hτc h
    · rw [mem_unitDisc_iff, norm_mul, hτ, one_mul]
      exact mem_unitDisc_iff.mp hw
    · have hτc : starRingEnd ℂ τ * τ = 1 := by
        rw [conj_mul', hτ]
        norm_num
      dsimp only
      rw [← mul_assoc, hτc, one_mul]
  have hbij := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.comp hrot
  exact hbij.congr (fun z _ ↦ (cayleyAt_eq_std hτ z).symm)

theorem bijOn_cayleyInvAt {τ : ℂ} (hτ : ‖τ‖ = 1) :
    Set.BijOn (cayleyInvAt τ) upperHalfPlaneSet unitDisc := by
  refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ h ↦ ?_, fun z hz ↦ ?_⟩
  · rw [cayleyInvAt_eq_std, mem_unitDisc_iff, norm_mul, hτ, one_mul]
    exact mem_ball_zero_iff.mp (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hw)
  · have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
    rw [cayleyInvAt_eq_std, cayleyInvAt_eq_std] at h
    exact TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.injOn hw₁ hw₂ (mul_left_cancel₀ hτ0 h)
  · exact ⟨cayleyAt τ z, (bijOn_cayleyAt hτ).mapsTo hz, cayleyInvAt_cayleyAt hτ hz⟩

lemma differentiableOn_cayleyAt {τ : ℂ} (hτ : ‖τ‖ = 1) :
    DifferentiableOn ℂ (cayleyAt τ) unitDisc := by
  refine ((differentiableOn_const I).mul
    ((differentiableOn_const τ).add differentiableOn_id)).div
    ((differentiableOn_const τ).sub differentiableOn_id) fun z hz h0 ↦ ?_
  have : ‖z‖ < 1 := mem_unitDisc_iff.mp hz
  rw [← sub_eq_zero.mp h0, hτ] at this
  exact lt_irrefl 1 this

lemma differentiableOn_cayleyInvAt (τ : ℂ) :
    DifferentiableOn ℂ (cayleyInvAt τ) upperHalfPlaneSet := by
  refine ((differentiableOn_const τ).mul
    (differentiableOn_id.sub (differentiableOn_const I))).div
    (differentiableOn_id.add (differentiableOn_const I)) fun w hw ↦ ?_
  exact TauCeti.add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneSet_iff.mp hw).le

lemma hasDerivAt_cayleyInvAt {τ w : ℂ} (hw : w + I ≠ 0) :
    HasDerivAt (cayleyInvAt τ) (2 * τ * I / (w + I) ^ 2) w := by
  have hd := (((hasDerivAt_id' w).sub_const I).const_mul τ).div
    ((hasDerivAt_id' w).add_const I) hw
  refine hd.congr_deriv ?_
  field_simp [hw]
  ring

lemma dist_upperHalfPlane_cayleyAt {τ u v : ℂ} (hτ : ‖τ‖ = 1)
    (hu : u ∈ unitDisc) (hv : v ∈ unitDisc) :
    dist (⟨cayleyAt τ u, (bijOn_cayleyAt hτ).mapsTo hu⟩ : ℍ)
        ⟨cayleyAt τ v, (bijOn_cayleyAt hτ).mapsTo hv⟩ =
      2 * TauCeti.hyperbolicDist u v := by
  have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  have hτc : τ * starRingEnd ℂ τ = 1 := by
    rw [mul_conj', hτ]
    norm_num
  let u' : ℂ := starRingEnd ℂ τ * u
  let v' : ℂ := starRingEnd ℂ τ * v
  have hu' : u' ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hτ, one_mul]
    exact mem_unitDisc_iff.mp hu
  have hv' : v' ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hτ, one_mul]
    exact mem_unitDisc_iff.mp hv
  have hinv_u : (cayleyAt τ u - I) / (cayleyAt τ u + I) = u' := by
    rw [cayleyAt_eq_std hτ u]
    have h1u : 1 - u' ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have := mem_ball_zero_iff.mp hu'
      rw [← h, norm_one] at this
      exact lt_irrefl 1 this
    have hden : I * (1 + u') / (1 - u') + I ≠ 0 := by
      have him := (bijOn_cayleyAt hτ).mapsTo hu
      rw [cayleyAt_eq_std hτ u] at him
      exact TauCeti.add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneSet_iff.mp him).le
    rw [div_eq_iff hden]
    dsimp only [u'] at h1u hden ⊢
    field_simp [h1u]
    ring
  have hinv_v : (cayleyAt τ v - I) / (cayleyAt τ v + I) = v' := by
    rw [cayleyAt_eq_std hτ v]
    have h1v : 1 - v' ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have := mem_ball_zero_iff.mp hv'
      rw [← h, norm_one] at this
      exact lt_irrefl 1 this
    have hden : I * (1 + v') / (1 - v') + I ≠ 0 := by
      have him := (bijOn_cayleyAt hτ).mapsTo hv
      rw [cayleyAt_eq_std hτ v] at him
      exact TauCeti.add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneSet_iff.mp him).le
    rw [div_eq_iff hden]
    dsimp only [v'] at h1v hden ⊢
    field_simp [h1v]
    ring
  rw [Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley]
  dsimp only [UpperHalfPlane.coe_mk]
  rw [hinv_u, hinv_v, TauCeti.hyperbolicDist_def, TauCeti.hyperbolicDist_def]
  congr 2
  rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def, norm_div, norm_div]
  have hmul : starRingEnd ℂ v' * u' = starRingEnd ℂ v * u := by
    dsimp only [u', v']
    rw [map_mul, Complex.conj_conj]
    linear_combination u * starRingEnd ℂ v * hτc
  have hnum : ‖u' - v'‖ = ‖u - v‖ := by
    dsimp only [u', v']
    rw [← mul_sub, norm_mul, Complex.norm_conj, hτ, one_mul]
  rw [hmul, hnum]

lemma im_cayleyAt {τ z : ℂ} (hτ : ‖τ‖ = 1) :
    (cayleyAt τ z).im = (1 - ‖z‖ ^ 2) / ‖τ - z‖ ^ 2 := by
  dsimp only [cayleyAt]
  rw [show I * (τ + z) / (τ - z) = I * ((τ + z) / (τ - z)) by ring, mul_im, I_re, zero_mul,
    I_im, one_mul, zero_add, div_re, Complex.normSq_eq_norm_sq, ← add_div]
  congr 1
  have hτ2 := Complex.normSq_apply τ
  rw [Complex.normSq_eq_norm_sq, hτ] at hτ2
  have hz2 := Complex.normSq_apply z
  rw [Complex.normSq_eq_norm_sq] at hz2
  simp only [add_re, add_im, sub_re, sub_im]
  nlinarith

end CayleyAt

/-! ### Elliptic Automorphisms, Denjoy–Wolff Point, and Classification -/

namespace HolSelfMap

/-- A holomorphic self-map of `unitDisc` is an *elliptic automorphism* if it is a holomorphic
bijection onto `unitDisc` with an interior fixed point (`Complex.IsEllipticAut`). -/
@[expose] def IsEllipticAut (φ : HolSelfMap unitDisc) : Prop :=
  Complex.IsEllipticAut φ.toComplexFun

lemma isEllipticAut_def (φ : HolSelfMap unitDisc) :
    φ.IsEllipticAut ↔ Complex.IsEllipticAut φ.toComplexFun := Iff.rfl

@[simp, grind =]
lemma isEllipticAut_iff_complex {φ : HolSelfMap unitDisc} :
    φ.IsEllipticAut ↔ Complex.IsEllipticAut φ.toComplexFun := Iff.rfl

theorem isEllipticAut_one : (1 : HolSelfMap unitDisc).IsEllipticAut := by
  rw [isEllipticAut_iff_complex, Complex.isEllipticAut_iff]
  refine ⟨(1 : HolSelfMap unitDisc).differentiableOn_toComplexFun, ?_,
    0, zero_mem_unitDisc,
    by rw [(1 : HolSelfMap unitDisc).toComplexFun_apply_of_mem zero_mem_unitDisc]; rfl⟩
  refine ⟨(1 : HolSelfMap unitDisc).mapsTo_toComplexFun, fun z₁ hz₁ z₂ hz₂ h ↦ ?_,
    fun w hw ↦ ⟨w, hw, by rw [(1 : HolSelfMap unitDisc).toComplexFun_apply_of_mem hw]; rfl⟩⟩
  rwa [(1 : HolSelfMap unitDisc).toComplexFun_apply_of_mem hz₁,
    (1 : HolSelfMap unitDisc).toComplexFun_apply_of_mem hz₂] at h

theorem isEllipticAut_iff {φ : HolSelfMap unitDisc} :
    φ.IsEllipticAut ↔ Function.Bijective φ ∧ ∃ z : unitDisc, φ z = z := by
  rw [isEllipticAut_iff_complex, Complex.isEllipticAut_iff]
  constructor
  · rintro ⟨_, ⟨_, hinj, hsurj⟩, z, hz, hfz⟩
    refine ⟨⟨fun a b h ↦ ?_, fun w ↦ ?_⟩, ⟨z, hz⟩, Subtype.ext ?_⟩
    · refine Subtype.ext (hinj a.2 b.2 ?_)
      rw [φ.toComplexFun_apply, φ.toComplexFun_apply, h]
    · obtain ⟨u, hu, huw⟩ := hsurj w.2
      exact ⟨⟨u, hu⟩, Subtype.ext (by rw [← φ.toComplexFun_apply_of_mem hu, huw])⟩
    · rwa [← φ.toComplexFun_apply_of_mem hz]
  · rintro ⟨⟨hinj, hsurj⟩, z, hz⟩
    refine ⟨φ.differentiableOn_toComplexFun,
      ⟨φ.mapsTo_toComplexFun, fun z₁ hz₁ z₂ hz₂ h ↦ ?_, fun w hw ↦ ?_⟩,
      z.1, z.2, ?_⟩
    · rw [φ.toComplexFun_apply_of_mem hz₁, φ.toComplexFun_apply_of_mem hz₂] at h
      exact congrArg Subtype.val (hinj (Subtype.ext h))
    · obtain ⟨u, hu⟩ := hsurj ⟨w, hw⟩
      exact ⟨u.1, u.2, by rw [φ.toComplexFun_apply, hu]⟩
    · rw [φ.toComplexFun_apply, hz]

theorem existsUnique_fixedPt_of_exists_fixedPt_ne_one {φ : HolSelfMap unitDisc}
    (hne : φ ≠ 1) {z₀ : unitDisc} (hz₀ : φ z₀ = z₀) :
    ∃! z : unitDisc, φ z = z := by
  refine ⟨z₀, hz₀, fun z₁ hz₁ ↦ ?_⟩
  by_contra hne_z
  have hz₀_lt : ‖(z₀ : ℂ)‖ < 1 := mem_unitDisc_iff.mp z₀.2
  have hz₁_lt : ‖(z₁ : ℂ)‖ < 1 := mem_unitDisc_iff.mp z₁.2
  have hz₀_f : φ.toComplexFun z₀ = z₀ := by rw [φ.toComplexFun_apply, hz₀]
  have hz₁_f : φ.toComplexFun z₁ = z₁ := by rw [φ.toComplexFun_apply, hz₁]
  have hne_c : (z₁ : ℂ) ≠ (z₀ : ℂ) := fun h ↦ hne_z (Subtype.ext h)
  have hph : TauCeti.pseudoHyperbolicExpr (φ.toComplexFun z₁) (φ.toComplexFun z₀) =
      TauCeti.pseudoHyperbolicExpr (z₁ : ℂ) (z₀ : ℂ) := by
    rw [hz₁_f, hz₀_f]
  obtain ⟨C, _, hCeq⟩ := TauCeti.exists_norm_eq_one_forall_eq_of_pseudoHyperbolicExpr_map_eq
    φ.differentiableOn_toComplexFun φ.mapsTo_toComplexFun z₁.2 z₀.2 hne_c hph
  have hden1 : (1 : ℂ) - starRingEnd ℂ (z₀ : ℂ) * (z₁ : ℂ) ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz₁_lt.le hz₀_lt
  have hM_ne : ((z₁ : ℂ) - (z₀ : ℂ)) / (1 - starRingEnd ℂ (z₀ : ℂ) * (z₁ : ℂ)) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hne_c) hden1
  have hCz₁ := hCeq z₁ z₁.2
  rw [hz₁_f, hz₀_f] at hCz₁
  have hC1 : C = 1 := (mul_eq_right₀ hM_ne).mp hCz₁.symm
  apply hne
  ext z
  have hCz := hCeq z z.2
  rw [hz₀_f, hC1, one_mul] at hCz
  have hMinj : Function.Injective fun x : unitDisc ↦
      ((x : ℂ) - (z₀ : ℂ)) / (1 - starRingEnd ℂ (z₀ : ℂ) * (x : ℂ)) := fun a b hab ↦ by
    have la := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hz₀_lt a.2
    have lb := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hz₀_lt b.2
    exact Subtype.ext (by rw [← la, ← lb, hab])
  change (φ z : ℂ) = (z : ℂ)
  exact congrArg Subtype.val (hMinj (by simpa [φ.toComplexFun_apply] using hCz))

theorem existsUnique_fixedPt_of_isEllipticAut_ne_one {φ : HolSelfMap unitDisc}
    (hφ : φ.IsEllipticAut) (hne : φ ≠ 1) : ∃! z : unitDisc, φ z = z := by
  obtain ⟨_, _, hz₀⟩ := isEllipticAut_iff.mp hφ
  exact existsUnique_fixedPt_of_exists_fixedPt_ne_one hne hz₀

/-- The Denjoy--Wolff point of `φ : HolSelfMap unitDisc` (for `φ ≠ 1`). Returns `0` when
`φ = 1` as an unused default. -/
@[expose] noncomputable def denjoyWolffPoint (φ : HolSelfMap unitDisc) : ℂ := by
  classical
  exact if h1 : φ = 1 then 0
  else if h2 : φ.IsEllipticAut then
    ((Classical.choose (existsUnique_fixedPt_of_isEllipticAut_ne_one h2 h1).exists : unitDisc) : ℂ)
  else
    Classical.choose (Complex.denjoy_wolff φ.differentiableOn_toComplexFun
      φ.mapsTo_toComplexFun h2).exists

theorem denjoyWolffPoint_spec_of_not_isEllipticAut {φ : HolSelfMap unitDisc}
    (hnot : ¬ φ.IsEllipticAut) :
    φ.denjoyWolffPoint ∈ closedBall (0 : ℂ) 1 ∧
      TendstoLocallyUniformlyOn (fun n z ↦ (φ.toComplexFun)^[n] z)
        (fun _ ↦ φ.denjoyWolffPoint) atTop unitDisc ∧
      (φ.denjoyWolffPoint ∈ unitDisc →
        φ.toComplexFun φ.denjoyWolffPoint = φ.denjoyWolffPoint ∧
        ‖deriv φ.toComplexFun φ.denjoyWolffPoint‖ < 1) ∧
      (φ.denjoyWolffPoint ∈ sphere (0 : ℂ) 1 →
        Complex.HasNontangentialLimit φ.toComplexFun φ.denjoyWolffPoint φ.denjoyWolffPoint ∧
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
          Complex.HasAngularDerivAt φ.toComplexFun
            φ.denjoyWolffPoint φ.denjoyWolffPoint (δ : ℂ)) := by
  classical
  have hne1 : φ ≠ 1 := fun h ↦ hnot (h ▸ isEllipticAut_one)
  have hdef : φ.denjoyWolffPoint = Classical.choose
      (Complex.denjoy_wolff φ.differentiableOn_toComplexFun
        φ.mapsTo_toComplexFun hnot).exists := by
    dsimp only [denjoyWolffPoint]
    split_ifs <;> first | contradiction | rfl
  rw [hdef]
  exact Classical.choose_spec
    (Complex.denjoy_wolff φ.differentiableOn_toComplexFun φ.mapsTo_toComplexFun hnot).exists

theorem denjoyWolffPoint_eq_of_isEllipticAut {φ : HolSelfMap unitDisc}
    (hφ : φ.IsEllipticAut) (hne : φ ≠ 1) {z : unitDisc} (hz : φ z = z) :
    φ.denjoyWolffPoint = z := by
  classical
  have hdef : φ.denjoyWolffPoint =
      ((Classical.choose (existsUnique_fixedPt_of_isEllipticAut_ne_one hφ hne).exists :
        unitDisc) : ℂ) := by
    dsimp only [denjoyWolffPoint]
    split_ifs <;> first | contradiction | rfl
  rw [hdef]
  have hex := Classical.choose_spec (existsUnique_fixedPt_of_isEllipticAut_ne_one hφ hne).exists
  have huniq := (existsUnique_fixedPt_of_isEllipticAut_ne_one hφ hne).unique hex hz
  exact congrArg Subtype.val huniq

theorem denjoyWolffPoint_eq_of_tendsto_iterate {φ : HolSelfMap unitDisc}
    (hnot : ¬ φ.IsEllipticAut) {z : unitDisc} {p : ℂ}
    (hp : Tendsto (fun n : ℕ ↦ (φ.toComplexFun)^[n] z) atTop (𝓝 p)) :
    φ.denjoyWolffPoint = p := by
  have hspec := denjoyWolffPoint_spec_of_not_isEllipticAut hnot
  exact tendsto_nhds_unique (hspec.2.1.tendsto_at z.2) hp

lemma iterate_toComplexFun_eq {φ : HolSelfMap unitDisc} (n : ℕ) (z : unitDisc) :
    (φ.toComplexFun)^[n] z = ((φ^[n] z : unitDisc) : ℂ) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih z, φ.toComplexFun_apply]

theorem denjoyWolffPoint_mem_closedBall {φ : HolSelfMap unitDisc} (hne : φ ≠ 1) :
    φ.denjoyWolffPoint ∈ closedBall (0 : ℂ) 1 := by
  classical
  by_cases h2 : φ.IsEllipticAut
  · obtain ⟨_, z, hz⟩ := isEllipticAut_iff.mp h2
    rw [denjoyWolffPoint_eq_of_isEllipticAut h2 hne hz]
    exact ball_subset_closedBall z.2
  · exact (denjoyWolffPoint_spec_of_not_isEllipticAut h2).1

/-- `φ : HolSelfMap unitDisc` is *elliptic* if it is either an elliptic automorphism (including `1`)
or not an elliptic automorphism with Denjoy--Wolff point inside `unitDisc`. -/
@[expose] def IsElliptic (φ : HolSelfMap unitDisc) : Prop :=
  φ.IsEllipticAut ∨ φ.denjoyWolffPoint ∈ unitDisc

theorem isElliptic_iff_exists_fixedPt {φ : HolSelfMap unitDisc} :
    φ.IsElliptic ↔ ∃ z : unitDisc, φ z = z := by
  constructor
  · rintro (h | h)
    · exact (isEllipticAut_iff.mp h).2
    · by_cases h1 : φ = 1
      · exact ⟨⟨0, zero_mem_unitDisc⟩, by simp [h1]⟩
      · by_cases h2 : φ.IsEllipticAut
        · exact (isEllipticAut_iff.mp h2).2
        · have hspec := denjoyWolffPoint_spec_of_not_isEllipticAut h2
          refine ⟨⟨φ.denjoyWolffPoint, h⟩, Subtype.ext ?_⟩
          rw [← φ.toComplexFun_apply_of_mem h]
          exact (hspec.2.2.1 h).1
  · rintro ⟨z, hz⟩
    by_cases h2 : φ.IsEllipticAut
    · exact Or.inl h2
    · refine Or.inr ?_
      have hconv : Tendsto (fun n : ℕ ↦ (φ.toComplexFun)^[n] z) atTop (𝓝 (z : ℂ)) := by
        refine tendsto_const_nhds.congr fun n ↦ ?_
        rw [iterate_toComplexFun_eq n z, Function.IsFixedPt.iterate hz n]
      rw [denjoyWolffPoint_eq_of_tendsto_iterate h2 hconv]
      exact z.2

theorem isElliptic_one : (1 : HolSelfMap unitDisc).IsElliptic :=
  Or.inl isEllipticAut_one

/-- `φ : HolSelfMap unitDisc` is *non-elliptic* if it is not elliptic (equivalently, it has no
fixed point in `unitDisc`). -/
@[expose] def IsNonElliptic (φ : HolSelfMap unitDisc) : Prop :=
  ¬ φ.IsElliptic

theorem isNonElliptic_iff_forall_ne {φ : HolSelfMap unitDisc} :
    φ.IsNonElliptic ↔ ∀ z : unitDisc, φ z ≠ z := by
  simp [IsNonElliptic, isElliptic_iff_exists_fixedPt]

theorem isNonElliptic_iff_not_isEllipticAut_and_mem_sphere {φ : HolSelfMap unitDisc} :
    φ.IsNonElliptic ↔ ¬ φ.IsEllipticAut ∧ φ.denjoyWolffPoint ∈ sphere (0 : ℂ) 1 := by
  constructor
  · intro hne
    have hnot : ¬ φ.IsEllipticAut := fun h ↦ hne (Or.inl h)
    refine ⟨hnot, ?_⟩
    have hcl := (denjoyWolffPoint_spec_of_not_isEllipticAut hnot).1
    rcases (mem_closedBall_zero_iff.mp hcl).lt_or_eq with hlt | heq
    · exact (hne (Or.inr (mem_unitDisc_iff.mpr hlt))).elim
    · exact mem_sphere_zero_iff_norm.mpr heq
  · rintro ⟨hnot, hsph⟩ (h1 | h2)
    · exact hnot h1
    · have := mem_unitDisc_iff.mp h2
      rw [mem_sphere_zero_iff_norm.mp hsph] at this
      exact lt_irrefl 1 this

namespace IsNonElliptic

lemma not_isEllipticAut {φ : HolSelfMap unitDisc} (hφ : φ.IsNonElliptic) :
    ¬ φ.IsEllipticAut :=
  (isNonElliptic_iff_not_isEllipticAut_and_mem_sphere.mp hφ).1

lemma ne_one {φ : HolSelfMap unitDisc} (hφ : φ.IsNonElliptic) : φ ≠ 1 := fun h ↦
  hφ (h ▸ isElliptic_one)

lemma denjoyWolffPoint_mem_sphere {φ : HolSelfMap unitDisc} (hφ : φ.IsNonElliptic) :
    φ.denjoyWolffPoint ∈ sphere (0 : ℂ) 1 :=
  (isNonElliptic_iff_not_isEllipticAut_and_mem_sphere.mp hφ).2

lemma norm_denjoyWolffPoint {φ : HolSelfMap unitDisc} (hφ : φ.IsNonElliptic) :
    ‖φ.denjoyWolffPoint‖ = 1 :=
  mem_sphere_zero_iff_norm.mp hφ.denjoyWolffPoint_mem_sphere

lemma tendstoLocallyUniformlyOn {φ : HolSelfMap unitDisc} (hφ : φ.IsNonElliptic) :
    TendstoLocallyUniformlyOn (fun n z ↦ (φ.toComplexFun)^[n] z)
      (fun _ ↦ φ.denjoyWolffPoint) atTop unitDisc :=
  (denjoyWolffPoint_spec_of_not_isEllipticAut hφ.not_isEllipticAut).2.1

lemma tendsto_iterate {φ : HolSelfMap unitDisc} (hφ : φ.IsNonElliptic) (z : unitDisc) :
    Tendsto (fun n : ℕ ↦ ((φ^[n] z : unitDisc) : ℂ)) atTop (𝓝 φ.denjoyWolffPoint) := by
  refine (hφ.tendstoLocallyUniformlyOn.tendsto_at z.2).congr fun n ↦ ?_
  exact iterate_toComplexFun_eq n z

lemma hasNontangentialLimit {φ : HolSelfMap unitDisc} (hφ : φ.IsNonElliptic) :
    Complex.HasNontangentialLimit φ.toComplexFun φ.denjoyWolffPoint φ.denjoyWolffPoint :=
  ((denjoyWolffPoint_spec_of_not_isEllipticAut hφ.not_isEllipticAut).2.2.2
    hφ.denjoyWolffPoint_mem_sphere).1

lemma exists_hasAngularDerivAt {φ : HolSelfMap unitDisc} (hφ : φ.IsNonElliptic) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      Complex.HasAngularDerivAt φ.toComplexFun φ.denjoyWolffPoint φ.denjoyWolffPoint (δ : ℂ) :=
  ((denjoyWolffPoint_spec_of_not_isEllipticAut hφ.not_isEllipticAut).2.2.2
    hφ.denjoyWolffPoint_mem_sphere).2

end IsNonElliptic

/-- The multiplier `φ'(τ)` of `φ ∈ Hol(𝔻) \ {id_𝔻}` at its Denjoy--Wolff point `τ`
(ordinary derivative if `τ ∈ 𝔻`, angular derivative if `τ ∈ ∂𝔻`). -/
@[expose] noncomputable def multiplier (φ : HolSelfMap unitDisc) : ℂ := by
  classical
  exact if h1 : φ = 1 then 1
  else if hne : φ.IsNonElliptic then
    ((Classical.choose hne.exists_hasAngularDerivAt : ℝ) : ℂ)
  else
    deriv φ.toComplexFun φ.denjoyWolffPoint

theorem multiplier_eq_deriv_of_isElliptic {φ : HolSelfMap unitDisc}
    (hφ : φ.IsElliptic) (hne : φ ≠ 1) :
    φ.multiplier = deriv φ.toComplexFun φ.denjoyWolffPoint := by
  classical
  have hnot : ¬ φ.IsNonElliptic := fun h ↦ h hφ
  simp [multiplier, hne, hnot]

theorem hasAngularDerivAt_multiplier_of_isNonElliptic {φ : HolSelfMap unitDisc}
    (hφ : φ.IsNonElliptic) :
    Complex.HasAngularDerivAt φ.toComplexFun
      φ.denjoyWolffPoint φ.denjoyWolffPoint φ.multiplier := by
  classical
  have hdef : φ.multiplier = ((Classical.choose hφ.exists_hasAngularDerivAt : ℝ) : ℂ) := by
    simp [multiplier, hφ.ne_one, hφ]
  rw [hdef]
  exact (Classical.choose_spec hφ.exists_hasAngularDerivAt).2.2

theorem multiplier_spec_of_isNonElliptic {φ : HolSelfMap unitDisc} (hφ : φ.IsNonElliptic) :
    0 < (φ.multiplier).re ∧ (φ.multiplier).re ≤ 1 ∧ (φ.multiplier).im = 0 ∧
      φ.multiplier = ((φ.multiplier).re : ℂ) := by
  classical
  have hdef : φ.multiplier = ((Classical.choose hφ.exists_hasAngularDerivAt : ℝ) : ℂ) := by
    simp [multiplier, hφ.ne_one, hφ]
  obtain ⟨hδ0, hδ1, _⟩ := Classical.choose_spec hφ.exists_hasAngularDerivAt
  rw [hdef]
  exact ⟨by simpa using hδ0, by simpa using hδ1, by simp, by simp⟩

theorem hasNontangentialLimit_deriv_of_isNonElliptic {φ : HolSelfMap unitDisc}
    (hφ : φ.IsNonElliptic) :
    Complex.HasNontangentialLimit (deriv φ.toComplexFun) φ.denjoyWolffPoint φ.multiplier :=
  ((hasAngularDerivAt_multiplier_of_isNonElliptic hφ).eq_mul_lowerDilationLim
    φ.differentiableOn_toComplexFun φ.mapsTo_toComplexFun).2.2.2

/-- A holomorphic self-map `φ` of `unitDisc` is *hyperbolic* if it is non-elliptic and its
angular multiplier satisfies `φ'(τ) < 1`. -/
@[expose] def IsHyperbolic (φ : HolSelfMap unitDisc) : Prop :=
  φ.IsNonElliptic ∧ (φ.multiplier).re < 1

/-- A holomorphic self-map `φ` of `unitDisc` is *parabolic* if it is non-elliptic and its
angular multiplier satisfies `φ'(τ) = 1`. -/
@[expose] def IsParabolic (φ : HolSelfMap unitDisc) : Prop :=
  φ.IsNonElliptic ∧ φ.multiplier = 1

theorem isHyperbolic_iff_norm_lt_one {φ : HolSelfMap unitDisc} :
    φ.IsHyperbolic ↔ φ.IsNonElliptic ∧ ‖φ.multiplier‖ < 1 := by
  constructor
  · rintro ⟨hφ, hlt⟩
    obtain ⟨hre0, _, _, heq⟩ := multiplier_spec_of_isNonElliptic hφ
    refine ⟨hφ, ?_⟩
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hre0.le]
    exact hlt
  · rintro ⟨hφ, hlt⟩
    obtain ⟨hre0, _, _, heq⟩ := multiplier_spec_of_isNonElliptic hφ
    refine ⟨hφ, ?_⟩
    rwa [heq, Complex.norm_real, Real.norm_of_nonneg hre0.le] at hlt

theorem isParabolic_iff_re_eq_one {φ : HolSelfMap unitDisc} :
    φ.IsParabolic ↔ φ.IsNonElliptic ∧ (φ.multiplier).re = 1 := by
  constructor
  · rintro ⟨hφ, h⟩
    exact ⟨hφ, by rw [h, one_re]⟩
  · rintro ⟨hφ, hre⟩
    obtain ⟨_, _, _, heq⟩ := multiplier_spec_of_isNonElliptic hφ
    refine ⟨hφ, ?_⟩
    rw [heq, hre, ofReal_one]

lemma IsNonElliptic.hyperbolic_or_parabolic {φ : HolSelfMap unitDisc} (hφ : φ.IsNonElliptic) :
    (φ.IsHyperbolic ∨ φ.IsParabolic) ∧ ¬ (φ.IsHyperbolic ∧ φ.IsParabolic) := by
  obtain ⟨_, hle, _, _⟩ := multiplier_spec_of_isNonElliptic hφ
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ h1.2.ne (by rw [h2.2, one_re])⟩
  rcases hle.lt_or_eq with hlt | heq
  · exact Or.inl ⟨hφ, hlt⟩
  · exact Or.inr (isParabolic_iff_re_eq_one.mpr ⟨hφ, heq⟩)

theorem trichotomy (φ : HolSelfMap unitDisc) :
    (φ.IsElliptic ∨ φ.IsHyperbolic ∨ φ.IsParabolic) ∧
      ¬ (φ.IsElliptic ∧ φ.IsHyperbolic) ∧
      ¬ (φ.IsElliptic ∧ φ.IsParabolic) ∧
      ¬ (φ.IsHyperbolic ∧ φ.IsParabolic) := by
  by_cases h : φ.IsElliptic
  · exact ⟨Or.inl h, fun ⟨_, hh⟩ ↦ hh.1 h, fun ⟨_, hp⟩ ↦ hp.1 h,
      fun ⟨hh, _⟩ ↦ hh.1 h⟩
  · obtain ⟨hor, hnot⟩ := IsNonElliptic.hyperbolic_or_parabolic h
    exact ⟨Or.inr hor, fun ⟨he, _⟩ ↦ h he, fun ⟨he, _⟩ ↦ h he, hnot⟩

/-- Section 2.3: if `φ` and `ψ` are non-identity commuting holomorphic self-maps of `unitDisc` and
`φ` is elliptic, then `ψ` is also elliptic and shares the Denjoy--Wolff point of `φ`. -/
theorem comm_isElliptic_denjoyWolffPoint {φ ψ : HolSelfMap unitDisc}
    (hφ_ne : φ ≠ 1) (hψ_ne : ψ ≠ 1) (hcomm : φ * ψ = ψ * φ) (hell : φ.IsElliptic) :
    ψ.IsElliptic ∧ ψ.denjoyWolffPoint = φ.denjoyWolffPoint := by
  obtain ⟨z₀, hz₀⟩ := isElliptic_iff_exists_fixedPt.mp hell
  have hunique : ∀ z : unitDisc, φ z = z → z = z₀ :=
    fun z hz ↦ (existsUnique_fixedPt_of_exists_fixedPt_ne_one hφ_ne hz₀).unique hz hz₀
  have hφ_ψz₀ : φ (ψ z₀) = ψ z₀ := by
    have := DFunLike.congr_fun hcomm z₀
    simpa [HolSelfMap.mul_apply, hz₀] using this
  have hψz₀ : ψ z₀ = z₀ := hunique (ψ z₀) hφ_ψz₀
  have hψ_ell : ψ.IsElliptic := isElliptic_iff_exists_fixedPt.mpr ⟨z₀, hψz₀⟩
  refine ⟨hψ_ell, ?_⟩
  have hdw_φ : φ.denjoyWolffPoint = z₀ := by
    by_cases haut : φ.IsEllipticAut
    · exact denjoyWolffPoint_eq_of_isEllipticAut haut hφ_ne hz₀
    · exact denjoyWolffPoint_eq_of_tendsto_iterate haut (tendsto_const_nhds.congr fun n ↦ by
        rw [iterate_toComplexFun_eq n z₀, Function.IsFixedPt.iterate hz₀ n])
  have hdw_ψ : ψ.denjoyWolffPoint = z₀ := by
    by_cases haut : ψ.IsEllipticAut
    · exact denjoyWolffPoint_eq_of_isEllipticAut haut hψ_ne hψz₀
    · exact denjoyWolffPoint_eq_of_tendsto_iterate haut (tendsto_const_nhds.congr fun n ↦ by
        rw [iterate_toComplexFun_eq n z₀, Function.IsFixedPt.iterate hψz₀ n])
  exact hdw_ψ.trans hdw_φ.symm

end HolSelfMap

namespace UnivalentSelfMap

lemma toHolMap_isEllipticAut_iff {φ : UnivalentSelfMap unitDisc} :
    HolSelfMap.IsEllipticAut φ.toHolMap ↔ φ.IsAutomorphism ∧ ∃ z : unitDisc, φ z = z := by
  rw [HolSelfMap.isEllipticAut_iff]
  exact ⟨fun ⟨hb, hex⟩ ↦ ⟨hb.surjective, hex⟩,
    fun ⟨hs, hex⟩ ↦ ⟨⟨φ.injective, hs⟩, hex⟩⟩

lemma toHolMap_ne_one_iff {φ : UnivalentSelfMap unitDisc} :
    φ.toHolMap ≠ 1 ↔ φ ≠ 1 := by
  constructor <;> intro h heq <;> apply h
  · exact HolMap.ext fun z ↦ DFunLike.congr_fun heq z
  · exact UnivalentMap.ext fun z ↦ DFunLike.congr_fun heq z

end UnivalentSelfMap

end Papers.arxiv_2311_04134

end
