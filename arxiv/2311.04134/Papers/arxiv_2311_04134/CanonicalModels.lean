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

public import Papers.arxiv_2311_04134.ModelHyperbolicConverse

import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Rotation

/-!
# Canonical Holomorphic Models Classification (`arXiv:2311.04134`)

This module formalizes Theorem `\label{Thm:model}` (parts (1)–(5)) from
`main.tex` (§2.4, lines 452–469), classifying all univalent disc
self-maps `φ ∈ U(𝔻) \ {id_𝔻}` via their holomorphic models:

1. **Elliptic automorphisms** (`isEllipticAut_iff_exists_model_unitDisc`): `(𝔻, h, z ↦ λ z)`
   with `h ∈ Aut(𝔻)` and `‖λ‖ = 1`, `λ ≠ 1`.
2. **Elliptic non-automorphisms** (`isElliptic_not_aut_iff_exists_model_complex`): `(ℂ, h, λ z)`
   with `0 < ‖λ‖ < 1`.
3. **Hyperbolic self-maps** (`isHyperbolic_iff_exists_model_horizStrip`): `(S_{(a, b)}, h, z + 1)`
   with strip width `b - a = π / |log λ|`.
4. **Parabolic self-maps of positive hyperbolic step**
   (`isParabolic_posStep_iff_exists_model_halfPlane`): `(S_I, h, z + 1)` for a proper unbounded
   open interval `I ⊂ ℝ`.
5. **Parabolic self-maps of zero hyperbolic step**
   (`isParabolic_zeroStep_iff_exists_model_complex`): `(ℂ, h, z + 1)`.
6. **Combined characterization** (`thm_model`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.04134`), Section 2.4
(`\label{Thm:model}`, lines 452–469).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Complex Filter Function Metric Set Topology
open scoped ContDiff Manifold MatrixGroups UpperHalfPlane

/-! ### Shared Non-Elliptic Model Normal-Form Reductions -/

section ModelReductions

private lemma exists_model_complexShift_of_model_complex {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap)
    {h₁ : unitDisc → ℂ} {α₁ : ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ}
    (hM₁ : IsHolomorphicModel φ ℂ h₁ α₁) :
    ∃ h₂ : unitDisc → ℂ, IsHolomorphicModel φ ℂ h₂ (complexShiftBiholomorph 1) := by
  have hα₁_diff : Differentiable ℂ (α₁ : ℂ → ℂ) :=
    (mdifferentiable_biholomorph α₁).differentiable
  obtain ⟨a, b, _, hα₁_eq⟩ := (hα₁_diff.injective_iff_exists_eq_mul_add).mp α₁.injective
  have ha1 : a = 1 := by
    by_contra ha_ne
    let w₀ : ℂ := b / (1 - a)
    have hw₀ : α₁ w₀ = w₀ := by
      rw [hα₁_eq w₀]
      have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha_ne)
      dsimp only [w₀]; field_simp [h1a]; ring
    obtain ⟨n, hn⟩ := hM₁.exists_iterate_mem_range_h w₀
    rw [Function.IsFixedPt.iterate hw₀ n] at hn
    obtain ⟨z₀, hz₀⟩ := hn
    have hfix : φ z₀ = z₀ := hM₁.injective_h <| by
      rw [hM₁.intertwine z₀, hz₀, hw₀]
    exact HolSelfMap.isNonElliptic_iff_forall_ne.mp hφ z₀
      (Subtype.ext (congrArg Subtype.val hfix))
  have hb0 : b ≠ 0 := fun hb ↦ by
    let z₀ : unitDisc := ⟨0, zero_mem_unitDisc⟩
    have hfix : φ z₀ = z₀ := hM₁.injective_h <| by
      rw [hM₁.intertwine z₀, hα₁_eq, ha1, hb, one_mul, add_zero]
    exact HolSelfMap.isNonElliptic_iff_forall_ne.mp hφ z₀
      (Subtype.ext (congrArg Subtype.val hfix))
  let e := complexAffineBiholomorph (inv_ne_zero hb0) 0
  have hα₂_eq : (e.symm.trans α₁).trans e = complexShiftBiholomorph 1 := by
    ext w
    rw [show ((e.symm.trans α₁).trans e) w = e (α₁ (e.symm w)) from rfl,
      complexShiftBiholomorph_apply]
    have hsymm : e.symm w = b * w := e.symm_apply_eq.mpr <| by
      change w = e (b * w)
      rw [complexAffineBiholomorph_apply, add_zero, ← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
    rw [hsymm, show ∀ x : ℂ, e x = b⁻¹ * x from fun x ↦ by
        rw [complexAffineBiholomorph_apply, add_zero],
      hα₁_eq, ha1, one_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
  exact ⟨e ∘ h₁, hα₂_eq ▸ hM₁.transfer e⟩

private lemma false_of_model_uhp_trace_sq_lt_four {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap)
    {h₁ : unitDisc → ℍ} {α₁ : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ}
    (hM₁ : IsHolomorphicModel φ ℍ h₁ α₁)
    {A : SL(2, ℝ)} (hA : ∀ w : ℍ, α₁ w = A • w)
    (hlt : (A 0 0 + A 1 1) ^ 2 < 4) : False := by
  obtain ⟨w₀, hw₀⟩ := exists_fixedPoint_sl2R_of_trace_sq_lt_four hlt
  have hαw : α₁ w₀ = w₀ := (hA w₀).trans hw₀
  obtain ⟨n, hn⟩ := hM₁.exists_iterate_mem_range_h w₀
  rw [Function.IsFixedPt.iterate hαw n] at hn
  obtain ⟨z₀, hz₀⟩ := hn
  have hfix : φ z₀ = z₀ := hM₁.injective_h <| by
    rw [hM₁.intertwine z₀, hz₀, hαw]
  exact HolSelfMap.isNonElliptic_iff_forall_ne.mp hφ z₀
    (Subtype.ext (congrArg Subtype.val hfix))

private lemma exists_model_halfPlane_of_model_uhp_parabolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap)
    {h₁ : unitDisc → ℍ} {α₁ : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ}
    (hM₁ : IsHolomorphicModel φ ℍ h₁ α₁)
    {A : SL(2, ℝ)} (hA : ∀ w : ℍ, α₁ w = A • w)
    (htr : (A 0 0 + A 1 1) ^ 2 = 4) :
    (∃ h₂ : unitDisc → horizStripOpen (Iio 0) isOpen_Iio,
      IsHolomorphicModel φ (horizStripOpen (Iio 0) isOpen_Iio) h₂
        (horizStripShift (Iio 0) isOpen_Iio 1)) ∨
    (∃ h₂ : unitDisc → horizStripOpen (Ioi 0) isOpen_Ioi,
      IsHolomorphicModel φ (horizStripOpen (Ioi 0) isOpen_Ioi) h₂
        (horizStripShift (Ioi 0) isOpen_Ioi 1)) := by
  have hns : A ≠ 1 ∧ A ≠ -1 := by
    constructor <;> intro h1 <;>
      (let z₀ : unitDisc := ⟨0, zero_mem_unitDisc⟩
       have hfix : φ z₀ = z₀ := hM₁.injective_h <| by
         rw [hM₁.intertwine z₀, hA, h1]
         apply UpperHalfPlane.ext
         simp
       exact HolSelfMap.isNonElliptic_iff_forall_ne.mp hφ z₀
         (Subtype.ext (congrArg Subtype.val hfix)))
  obtain ⟨K, ε, t, hε, ht, hK⟩ := exists_conj_upperTriangular_of_parabolic htr hns
  let e₁ := sl2Biholomorph K⁻¹
  have he₁_conj : ∀ w : ℍ, (((e₁.symm.trans α₁).trans e₁) w : ℂ) = (w : ℂ) + (ε * t : ℂ) := by
    intro w
    rw [show (((e₁.symm.trans α₁).trans e₁) w : ℂ) = ((K⁻¹ • α₁ ((K⁻¹)⁻¹ • w) : ℍ) : ℂ) from rfl,
      inv_inv, hA (K • w), ← mul_smul, ← mul_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self_apply]
    have h00 : (K⁻¹ * A * K) 0 0 = ε := by
      rw [show (K⁻¹ * A * K) 0 0 =
        ((K⁻¹ * A * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 from rfl, hK]; rfl
    have h01 : (K⁻¹ * A * K) 0 1 = t := by
      rw [show (K⁻¹ * A * K) 0 1 =
        ((K⁻¹ * A * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 from rfl, hK]; rfl
    have h10 : (K⁻¹ * A * K) 1 0 = 0 := by
      rw [show (K⁻¹ * A * K) 1 0 =
        ((K⁻¹ * A * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 from rfl, hK]; rfl
    have h11 : (K⁻¹ * A * K) 1 1 = ε := by
      rw [show (K⁻¹ * A * K) 1 1 =
        ((K⁻¹ * A * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 from rfl, hK]; rfl
    rw [h00, h01, h10, h11, Complex.ofReal_zero, zero_mul, zero_add]
    rcases hε with rfl | rfl
    · simp
    · push_cast; field_simp; ring
  let s := ε * t
  have hs_ne : s ≠ 0 := mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) ht
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
  rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
  · let e₂ := e₁.trans (uhpNegScaleShiftEquiv hs_neg)
    have hα₂_eq : (e₂.symm.trans α₁).trans e₂ = horizStripShift (Iio 0) isOpen_Iio 1 := by
      ext w
      change (uhpNegScaleShiftEquiv hs_neg
        (((e₁.symm.trans α₁).trans e₁) ((uhpNegScaleShiftEquiv hs_neg).symm w)) : ℂ) = w.1 + 1
      rw [uhpNegScaleShiftEquiv_apply, he₁_conj]
      have hsymm : ((uhpNegScaleShiftEquiv hs_neg).symm w : ℂ) = (s : ℂ) * w.1 := by
        have h := uhpNegScaleShiftEquiv_apply hs_neg ((uhpNegScaleShiftEquiv hs_neg).symm w)
        rw [(uhpNegScaleShiftEquiv hs_neg).apply_symm_apply] at h
        calc ((uhpNegScaleShiftEquiv hs_neg).symm w : ℂ)
            = (s : ℂ) * (((s⁻¹ : ℝ) : ℂ) * ((uhpNegScaleShiftEquiv hs_neg).symm w : ℂ)) := by
              rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_ne, Complex.ofReal_one,
                one_mul]
          _ = (s : ℂ) * w.1 := by rw [← h]
      rw [hsymm, show (ε * t : ℂ) = (s : ℂ) from by push_cast [s]; rfl]
      push_cast
      field_simp [hs0]
    exact Or.inl ⟨e₂ ∘ h₁, hα₂_eq ▸ hM₁.transfer e₂⟩
  · let e₂ := e₁.trans (uhpScaleShiftEquiv hs_pos)
    have hα₂_eq : (e₂.symm.trans α₁).trans e₂ = horizStripShift (Ioi 0) isOpen_Ioi 1 := by
      ext w
      change (uhpScaleShiftEquiv hs_pos
        (((e₁.symm.trans α₁).trans e₁) ((uhpScaleShiftEquiv hs_pos).symm w)) : ℂ) = w.1 + 1
      rw [uhpScaleShiftEquiv_apply, he₁_conj]
      have hsymm : ((uhpScaleShiftEquiv hs_pos).symm w : ℂ) = (s : ℂ) * w.1 := by
        have h := uhpScaleShiftEquiv_apply hs_pos ((uhpScaleShiftEquiv hs_pos).symm w)
        rw [(uhpScaleShiftEquiv hs_pos).apply_symm_apply] at h
        calc ((uhpScaleShiftEquiv hs_pos).symm w : ℂ)
            = (s : ℂ) * (((s⁻¹ : ℝ) : ℂ) * ((uhpScaleShiftEquiv hs_pos).symm w : ℂ)) := by
              rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_ne, Complex.ofReal_one,
                one_mul]
          _ = (s : ℂ) * w.1 := by rw [← h]
      rw [hsymm, show (ε * t : ℂ) = (s : ℂ) from by push_cast [s]; rfl]
      push_cast
      field_simp [hs0]
    exact Or.inr ⟨e₂ ∘ h₁, hα₂_eq ▸ hM₁.transfer e₂⟩

private lemma exists_model_horizStrip_of_model_uhp_hyperbolic {φ : UnivalentSelfMap unitDisc}
    {h₁ : unitDisc → ℍ} {α₁ : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ}
    (hM₁ : IsHolomorphicModel φ ℍ h₁ α₁)
    {A : SL(2, ℝ)} (hA : ∀ w : ℍ, α₁ w = A • w)
    (htr : 4 < (A 0 0 + A 1 1) ^ 2) :
    ∃ (γ : ℝ) (h₂ : unitDisc → horizStripOpen (Ioo 0 γ) isOpen_Ioo),
      0 < γ ∧ IsHolomorphicModel φ (horizStripOpen (Ioo 0 γ) isOpen_Ioo) h₂
        (horizStripShift (Ioo 0 γ) isOpen_Ioo 1) := by
  obtain ⟨K, l₁, l₂, hne, hK⟩ := exists_conj_diagonal_of_hyperbolic htr
  have hdetK : l₁ * l₂ = 1 := by
    have h1 : ((K⁻¹ * A * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
      (K⁻¹ * A * K).prop
    rw [hK, Matrix.det_fin_two] at h1
    simpa using h1
  have hl2_ne : l₂ ≠ 0 := right_ne_zero_of_mul_eq_one hdetK
  have hl1_ne : l₁ ≠ 0 := left_ne_zero_of_mul_eq_one hdetK
  let μ₀ : ℝ := l₁ / l₂
  have hμ₀_pos : 0 < μ₀ := by
    have hsq : μ₀ = (l₂⁻¹) ^ 2 := by
      dsimp only [μ₀]; field_simp [hl2_ne]; linear_combination hdetK
    rw [hsq]; positivity
  have hμ₀_ne1 : μ₀ ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hl2_ne).mp h1)
  have hdiag_norm : ∃ (K_fin : SL(2, ℝ)) (μ : ℝ), 1 < μ ∧
      ∀ w : ℍ, (((K_fin⁻¹ * A * K_fin) • w : ℍ) : ℂ) = (μ : ℂ) * (w : ℂ) := by
    by_cases hlt : 1 < μ₀
    · refine ⟨K, μ₀, hlt, fun w ↦ ?_⟩
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp only [Algebra.algebraMap_self_apply]
      have h00 : (K⁻¹ * A * K) 0 0 = l₁ := by
        rw [show (K⁻¹ * A * K) 0 0 =
          ((K⁻¹ * A * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 from rfl, hK]; rfl
      have h01 : (K⁻¹ * A * K) 0 1 = 0 := by
        rw [show (K⁻¹ * A * K) 0 1 =
          ((K⁻¹ * A * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 from rfl, hK]; rfl
      have h10 : (K⁻¹ * A * K) 1 0 = 0 := by
        rw [show (K⁻¹ * A * K) 1 0 =
          ((K⁻¹ * A * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 from rfl, hK]; rfl
      have h11 : (K⁻¹ * A * K) 1 1 = l₂ := by
        rw [show (K⁻¹ * A * K) 1 1 =
          ((K⁻¹ * A * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 from rfl, hK]; rfl
      rw [h00, h01, h10, h11]
      push_cast [μ₀]
      field_simp [Complex.ofReal_ne_zero.mpr hl2_ne]
      ring
    · let S_flip : SL(2, ℝ) := ⟨Matrix.of ![![0, -1], ![1, 0]], by simp [Matrix.det_fin_two]⟩
      refine ⟨K * S_flip, μ₀⁻¹,
        one_lt_inv_iff₀.mpr ⟨hμ₀_pos, lt_of_le_of_ne (not_lt.mp hlt) hμ₀_ne1⟩, fun w ↦ ?_⟩
      have hconj : ((K * S_flip)⁻¹ * A * (K * S_flip) : SL(2, ℝ)) =
          S_flip⁻¹ * (K⁻¹ * A * K) * S_flip := by group
      rw [hconj, UpperHalfPlane.coe_specialLinearGroup_apply]
      simp only [Algebra.algebraMap_self_apply]
      have hSi : (S_flip⁻¹ : SL(2, ℝ)) = -S_flip := by
        have hSinv : S_flip * (-S_flip) = 1 := by
          apply Matrix.SpecialLinearGroup.ext
          intro i j
          change ((S_flip : Matrix (Fin 2) (Fin 2) ℝ) *
            (-(S_flip : Matrix (Fin 2) (Fin 2) ℝ))) i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
          fin_cases i <;> fin_cases j <;> simp [S_flip, Matrix.mul_apply, Fin.sum_univ_two]
        exact mul_eq_one_iff_inv_eq.mp hSinv
      have hmat : ((S_flip⁻¹ * (K⁻¹ * A * K) * S_flip : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.of ![![l₂, 0], ![0, l₁]] := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hK,
          show ((S_flip⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
            -((S_flip : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) from congrArg Subtype.val hSi]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [S_flip, Matrix.mul_apply, Fin.sum_univ_two]
      have h00 : (S_flip⁻¹ * (K⁻¹ * A * K) * S_flip) 0 0 = l₂ := by
        rw [show (S_flip⁻¹ * (K⁻¹ * A * K) * S_flip) 0 0 =
          ((S_flip⁻¹ * (K⁻¹ * A * K) * S_flip : SL(2, ℝ)) :
            Matrix (Fin 2) (Fin 2) ℝ) 0 0 from rfl, hmat]; rfl
      have h01 : (S_flip⁻¹ * (K⁻¹ * A * K) * S_flip) 0 1 = 0 := by
        rw [show (S_flip⁻¹ * (K⁻¹ * A * K) * S_flip) 0 1 =
          ((S_flip⁻¹ * (K⁻¹ * A * K) * S_flip : SL(2, ℝ)) :
            Matrix (Fin 2) (Fin 2) ℝ) 0 1 from rfl, hmat]; rfl
      have h10 : (S_flip⁻¹ * (K⁻¹ * A * K) * S_flip) 1 0 = 0 := by
        rw [show (S_flip⁻¹ * (K⁻¹ * A * K) * S_flip) 1 0 =
          ((S_flip⁻¹ * (K⁻¹ * A * K) * S_flip : SL(2, ℝ)) :
            Matrix (Fin 2) (Fin 2) ℝ) 1 0 from rfl, hmat]; rfl
      have h11 : (S_flip⁻¹ * (K⁻¹ * A * K) * S_flip) 1 1 = l₁ := by
        rw [show (S_flip⁻¹ * (K⁻¹ * A * K) * S_flip) 1 1 =
          ((S_flip⁻¹ * (K⁻¹ * A * K) * S_flip : SL(2, ℝ)) :
            Matrix (Fin 2) (Fin 2) ℝ) 1 1 from rfl, hmat]; rfl
      rw [h00, h01, h10, h11]
      push_cast [μ₀]
      field_simp [Complex.ofReal_ne_zero.mpr hl1_ne, Complex.ofReal_ne_zero.mpr hl2_ne]
      ring
  obtain ⟨K_fin, μ, hμ_gt1, hsmul⟩ := hdiag_norm
  let e₁ := sl2Biholomorph K_fin⁻¹
  let γ : ℝ := Real.pi / Real.log μ
  have hγ : 0 < γ := div_pos Real.pi_pos (Real.log_pos hμ_gt1)
  let E := horizStripIooEquivUpperHalfPlane hγ
  let e₂ := e₁.trans E.symm
  have hα₂_eq : (e₂.symm.trans α₁).trans e₂ = horizStripShift (Ioo 0 γ) isOpen_Ioo 1 := by
    ext w
    rw [show (((e₂.symm.trans α₁).trans e₂) w : ℂ) =
        (E.symm (K_fin⁻¹ • α₁ ((K_fin⁻¹)⁻¹ • E w)) : ℂ) from rfl,
      inv_inv, hA (K_fin • E w), ← mul_smul, ← mul_smul]
    have hE_eq : (K_fin⁻¹ * A * K_fin) • E w =
        E (horizStripShift (Ioo 0 γ) isOpen_Ioo 1 w) := by
      apply UpperHalfPlane.ext
      rw [hsmul (E w), horizStripIooEquivUpperHalfPlane_apply,
        horizStripIooEquivUpperHalfPlane_apply, horizStripShift_apply, Complex.ofReal_one]
      rw [show ((Real.pi / (γ - 0) : ℝ) : ℂ) = (Real.log μ : ℂ) by
          dsimp only [γ]; rw [sub_zero, div_div_eq_mul_div, mul_comm,
            mul_div_cancel_right₀ _ Real.pi_pos.ne'],
        Complex.ofReal_zero, zero_mul, sub_zero, sub_zero, mul_add, mul_one, Complex.exp_add,
        ← Complex.ofReal_exp, Real.exp_log (zero_lt_one.trans hμ_gt1), mul_comm (μ : ℂ)]
    rw [hE_eq, E.symm_apply_apply]
  exact ⟨γ, e₂ ∘ h₁, hγ, hα₂_eq ▸ hM₁.transfer e₂⟩

end ModelReductions

/-! ### Elliptic Automorphisms (`Thm:model` (1)) -/

section ModelClassification

private lemma exists_disc_biholomorph_conj_rot_of_isEllipticAut {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsEllipticAut φ.toHolMap) (hne : φ ≠ 1) :
    ‖HolSelfMap.multiplier φ.toHolMap‖ = 1 ∧
      ∃ m : unitDisc ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc,
        ∀ z : unitDisc, (m (φ z) : ℂ) = HolSelfMap.multiplier φ.toHolMap * (m z : ℂ) := by
  have hne_hol : φ.toHolMap ≠ 1 := φ.toHolMap_ne_one_iff.mpr hne
  have hτ_mem : HolSelfMap.denjoyWolffPoint φ.toHolMap ∈ unitDisc :=
    (HolSelfMap.isElliptic_iff_exists_fixedPt.mp (Or.inl hφ)).elim fun z hz ↦ by
      rw [HolSelfMap.denjoyWolffPoint_eq_of_isEllipticAut hφ hne_hol hz]; exact z.2
  let τ : unitDisc := ⟨HolSelfMap.denjoyWolffPoint φ.toHolMap, hτ_mem⟩
  have hτ_fix : φ τ = τ := by
    obtain ⟨z, hz⟩ := (HolSelfMap.isEllipticAut_iff.mp hφ).2
    have hzd : z = τ := Subtype.ext
      (HolSelfMap.denjoyWolffPoint_eq_of_isEllipticAut hφ hne_hol hz).symm
    subst hzd
    exact Subtype.ext (congrArg Subtype.val hz)
  let m := unitDiscMoebiusBiholomorph (mem_unitDisc_iff.mp τ.2)
  let ψ := (m.symm.trans (φ.toBiholomorph_unitDisc (φ.toHolMap_isEllipticAut_iff.mp hφ).1)).trans m
  have hψ0 : ψ ⟨0, zero_mem_unitDisc⟩ = ⟨0, zero_mem_unitDisc⟩ := by
    have hmτ : m τ = ⟨0, zero_mem_unitDisc⟩ := Subtype.ext <| by
      simp [m, unitDiscMoebiusBiholomorph_apply, τ]
    have hminv0 : m.symm ⟨0, zero_mem_unitDisc⟩ = τ := m.symm_apply_eq.mpr hmτ.symm
    change m (φ (m.symm ⟨0, zero_mem_unitDisc⟩)) = ⟨0, zero_mem_unitDisc⟩
    rw [hminv0, hτ_fix, hmτ]
  obtain ⟨hnorm, hrot⟩ := disc_biholomorph_apply_eq_rot_mul hψ0
  set μ : ℂ := deriv (discToComplexFun (fun z ↦ (ψ z : ℂ))) 0
  have hint : ∀ z : unitDisc, (m (φ z) : ℂ) = μ * (m z : ℂ) := fun z ↦ by
    have hm_conj : m (φ z) = ψ (m z) := by
      change m (φ z) = m (φ (m.symm (m z)))
      rw [m.symm_apply_apply]
    rw [hm_conj, hrot (m z)]
  have hm_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : unitDisc ↦ (m z : ℂ)) :=
    mdifferentiable_coe_unitDisc (mdifferentiable_biholomorph m)
  have hd_eq : deriv φ.toComplexFun τ = μ :=
    deriv_eq_mul_of_intertwine_unitDisc hm_mdiff (Subtype.val_injective.comp m.injective)
      hτ_fix hint
  have hmul_eq : HolSelfMap.multiplier φ.toHolMap = μ := by
    rw [HolSelfMap.multiplier_eq_deriv_of_isElliptic (Or.inl hφ) hne_hol]
    exact hd_eq
  rw [hmul_eq]
  exact ⟨hnorm, m, hint⟩

/-- Multiplier bounds for non-identity elliptic automorphisms: `‖λ‖ = 1` and `λ ≠ 1`. -/
theorem norm_multiplier_eq_one_and_ne_one_of_isEllipticAut {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsEllipticAut φ.toHolMap) (hne : φ ≠ 1) :
    ‖HolSelfMap.multiplier φ.toHolMap‖ = 1 ∧ HolSelfMap.multiplier φ.toHolMap ≠ 1 := by
  obtain ⟨hnorm, m, hint⟩ := exists_disc_biholomorph_conj_rot_of_isEllipticAut hφ hne
  refine ⟨hnorm, fun hμ1 ↦ hne ?_⟩
  ext z
  have hmz_eq : m (φ z) = m z := Subtype.ext <| by
    rw [hint z, hμ1, one_mul]
  exact congrArg Subtype.val (m.injective hmz_eq)

/-- Part (1) of Theorem `\label{Thm:model}`: for `λ ∈ ∂𝔻 \ {1}`, `φ` is an elliptic automorphism
with multiplier `λ` iff `φ` admits a holomorphic model `(𝔻, h, z ↦ λ z)` with `h ∈ Aut(𝔻)`. -/
theorem isEllipticAut_iff_exists_model_unitDisc {φ : UnivalentSelfMap unitDisc}
    {lam : ℂ} (hlam_norm : ‖lam‖ = 1) (hlam_ne : lam ≠ 1) :
    (HolSelfMap.IsEllipticAut φ.toHolMap ∧ HolSelfMap.multiplier φ.toHolMap = lam) ↔
      ∃ h : unitDisc ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc,
        IsHolomorphicModel φ unitDisc h (unitDiscRotBiholomorph hlam_norm) := by
  constructor
  · rintro ⟨hφ, hmult⟩
    have hne : φ ≠ 1 := fun h1 ↦ hlam_ne <| by
      have hne_hol : (1 : HolSelfMap unitDisc).multiplier = 1 := by
        classical
        change @dite ℂ ((1 : HolSelfMap unitDisc) = 1) (Classical.propDecidable _)
          (fun _ ↦ (1 : ℂ)) _ = 1
        split_ifs with h11 <;> [rfl; exact absurd rfl h11; exact absurd rfl h11]
      rw [h1] at hmult
      change (1 : HolSelfMap unitDisc).multiplier = lam at hmult
      rw [hne_hol] at hmult
      exact hmult.symm
    obtain ⟨_, m, hint⟩ := exists_disc_biholomorph_conj_rot_of_isEllipticAut hφ hne
    refine ⟨m, ⟨mdifferentiable_biholomorph m, m.injective, fun z ↦ Subtype.ext ?_, ?_⟩⟩
    · change (m (φ z) : ℂ) = lam * (m z : ℂ)
      rw [hint z, hmult]
    · refine eq_univ_of_forall fun w ↦ mem_iUnion.mpr ⟨0, w, ⟨m.symm w, m.apply_symm_apply w⟩, rfl⟩
  · rintro ⟨h, hM⟩
    have hsurj : φ.IsAutomorphism := fun w ↦ by
      refine ⟨h.symm ((unitDiscRotBiholomorph hlam_norm).symm (h w)), h.injective ?_⟩
      change h (φ (h.symm ((unitDiscRotBiholomorph hlam_norm).symm (h w)))) = h w
      rw [hM.intertwine, h.apply_symm_apply, (unitDiscRotBiholomorph hlam_norm).apply_symm_apply]
    let τ : unitDisc := h.symm ⟨0, zero_mem_unitDisc⟩
    have hτ_fix : φ τ = τ := h.injective <| by
      change h (φ τ) = h τ
      rw [hM.intertwine τ, h.apply_symm_apply]
      exact Subtype.ext (by simp [unitDiscRotBiholomorph_apply])
    have hφ_aut : HolSelfMap.IsEllipticAut φ.toHolMap :=
      φ.toHolMap_isEllipticAut_iff.mpr ⟨hsurj, τ, hτ_fix⟩
    have hne : φ ≠ 1 := fun h1 ↦ by
      let z₁ : unitDisc := h.symm ⟨1 / 2, by rw [mem_unitDisc_iff]; norm_num⟩
      have h12 := congrArg (fun x : unitDisc ↦ (x : ℂ)) (hM.intertwine z₁)
      change (h (φ z₁) : ℂ) = lam * (h z₁ : ℂ) at h12
      rw [h1, UnivalentSelfMap.one_apply, h.apply_symm_apply] at h12
      have h0 : lam * (1 / 2 : ℂ) = 1 * (1 / 2 : ℂ) := by simpa using h12.symm
      exact hlam_ne (mul_right_cancel₀ (by norm_num) h0)
    have hne_hol : φ.toHolMap ≠ 1 := φ.toHolMap_ne_one_iff.mpr hne
    have hdw : HolSelfMap.denjoyWolffPoint φ.toHolMap = τ :=
      HolSelfMap.denjoyWolffPoint_eq_of_isEllipticAut hφ_aut hne_hol hτ_fix
    have hh_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : unitDisc ↦ (h z : ℂ)) :=
      mdifferentiable_coe_unitDisc hM.mdifferentiable_h
    have hd_eq := deriv_eq_mul_of_intertwine_unitDisc hh_mdiff
      (Subtype.val_injective.comp h.injective)
      hτ_fix (fun z ↦ congrArg Subtype.val (hM.intertwine z))
    refine ⟨hφ_aut, ?_⟩
    rw [HolSelfMap.multiplier_eq_deriv_of_isElliptic (Or.inl hφ_aut) hne_hol, hdw,
      ← φ.toComplexFun_def, hd_eq]

/-! ### Elliptic Non-Automorphisms (`Thm:model` (2)) -/

/-- Multiplier bounds for elliptic non-automorphism univalent self-maps: `0 < ‖λ‖ < 1`. -/
theorem norm_multiplier_in_puncturedDisc_of_isElliptic_not_aut {φ : UnivalentSelfMap unitDisc}
    (hell : HolSelfMap.IsElliptic φ.toHolMap) (hnot : ¬ HolSelfMap.IsEllipticAut φ.toHolMap) :
    0 < ‖HolSelfMap.multiplier φ.toHolMap‖ ∧ ‖HolSelfMap.multiplier φ.toHolMap‖ < 1 := by
  have hne : φ.toHolMap ≠ 1 := fun h1 ↦ hnot (h1 ▸ HolSelfMap.isEllipticAut_one)
  have hτ : HolSelfMap.denjoyWolffPoint φ.toHolMap ∈ unitDisc := hell.resolve_left hnot
  have hspec := HolSelfMap.denjoyWolffPoint_spec_of_not_isEllipticAut hnot
  rw [HolSelfMap.multiplier_eq_deriv_of_isElliptic hell hne]
  exact ⟨norm_pos_iff.mpr (TauCeti.deriv_ne_zero_of_injOn φ.differentiableOn_toComplexFun
    isOpen_unitDisc φ.injOn_toComplexFun hτ), (hspec.2.2.1 hτ).2⟩

/-- Part (2) of Theorem `\label{Thm:model}`: for `λ ∈ 𝔻^*`, `φ` is elliptic (not an automorphism)
with multiplier `λ` iff `φ` admits a holomorphic model `(ℂ, h, z ↦ λ z)`. -/
theorem isElliptic_not_aut_iff_exists_model_complex {φ : UnivalentSelfMap unitDisc}
    {lam : ℂ} (hlam0 : lam ≠ 0) (hlam1 : ‖lam‖ < 1) :
    (HolSelfMap.IsElliptic φ.toHolMap ∧ ¬ HolSelfMap.IsEllipticAut φ.toHolMap ∧
        HolSelfMap.multiplier φ.toHolMap = lam) ↔
      ∃ h : unitDisc → ℂ, IsHolomorphicModel φ ℂ h (complexAffineBiholomorph hlam0 0) := by
  constructor
  · rintro ⟨hell, hnot, hmult⟩
    have hne : φ.toHolMap ≠ 1 := fun h1 ↦ hnot (h1 ▸ HolSelfMap.isEllipticAut_one)
    have hτ_mem : HolSelfMap.denjoyWolffPoint φ.toHolMap ∈ unitDisc := hell.resolve_left hnot
    let τ : unitDisc := ⟨HolSelfMap.denjoyWolffPoint φ.toHolMap, hτ_mem⟩
    have hτ_fix : φ τ = τ := Subtype.ext <| by
      rw [← φ.toComplexFun_apply]
      exact ((HolSelfMap.denjoyWolffPoint_spec_of_not_isEllipticAut hnot).2.2.1 hτ_mem).1
    obtain ⟨S, _, _, _, _, h₀, α₀, hM₀⟩ := exists_holomorphicModel φ
    rcases exists_model_complex_or_upperHalfPlane hM₀ with ⟨h₁, α₁, hM₁⟩ | ⟨h₁, α₁, hM₁⟩
    · have hα₁_diff : Differentiable ℂ (α₁ : ℂ → ℂ) :=
        (mdifferentiable_biholomorph α₁).differentiable
      obtain ⟨a, b, _, hα₁_eq⟩ := (hα₁_diff.injective_iff_exists_eq_mul_add).mp α₁.injective
      let c : ℂ := h₁ τ
      have hα₁_fix : α₁ c = c := by
        calc α₁ c = α₁ (h₁ τ) := rfl
          _ = h₁ (φ τ) := (hM₁.intertwine τ).symm
          _ = h₁ τ := by rw [hτ_fix]
      let e := complexShiftBiholomorph (-c)
      let h₂ : unitDisc → ℂ := e ∘ h₁
      let α₂ := (e.symm.trans α₁).trans e
      have hM₂ := hM₁.transfer e
      have hα₂_eq : ∀ w : ℂ, α₂ w = a * w := fun w ↦ by
        have he_symm : e.symm w = w - (-c) := e.symm_apply_eq.mpr <| by
          change w = e (w - -c)
          rw [complexShiftBiholomorph_apply]; ring
        have he_to : ∀ x : ℂ, e x = x + (-c) := fun x ↦ complexShiftBiholomorph_apply (-c) x
        change e (α₁ (e.symm w)) = a * w
        rw [he_symm, he_to, hα₁_eq]
        have hc : a * c + b = c := (hα₁_eq c).symm.trans hα₁_fix
        linear_combination hc
      have hd_eq : deriv φ.toComplexFun τ = a :=
        deriv_eq_mul_of_intertwine_unitDisc hM₂.mdifferentiable_h hM₂.injective_h hτ_fix
          (fun z ↦ by rw [hM₂.intertwine z, hα₂_eq])
      have ha_eq : a = lam := by
        rw [← hmult, HolSelfMap.multiplier_eq_deriv_of_isElliptic hell hne, ← φ.toComplexFun_def]
        exact hd_eq.symm
      refine ⟨h₂, ⟨hM₂.mdifferentiable_h, hM₂.injective_h, fun z ↦ ?_, ?_⟩⟩
      · calc h₂ (φ z) = α₂ (h₂ z) := hM₂.intertwine z
          _ = a * h₂ z := hα₂_eq (h₂ z)
          _ = complexAffineBiholomorph hlam0 0 (h₂ z) := by
            rw [ha_eq, complexAffineBiholomorph_apply, add_zero]
      · have hα_eq_symm : (⇑α₂.symm : ℂ → ℂ) = ⇑(complexAffineBiholomorph hlam0 0).symm := by
          ext w
          have h1 : α₂ ((complexAffineBiholomorph hlam0 0).symm w) = w := by
            rw [hα₂_eq, ha_eq]
            calc lam * (complexAffineBiholomorph hlam0 0).symm w
                = complexAffineBiholomorph hlam0 0 ((complexAffineBiholomorph hlam0 0).symm w) :=
                  by rw [complexAffineBiholomorph_apply, add_zero]
              _ = w := (complexAffineBiholomorph hlam0 0).apply_symm_apply w
          exact α₂.symm_apply_eq.mpr h1.symm
        have habs := hM₂.absorb
        rwa [hα_eq_symm] at habs
    · exfalso
      have hw₀ : α₁ (h₁ τ) = h₁ τ := by
        rw [← hM₁.intertwine τ, hτ_fix]
      let m_uhp := cayleyBiholomorphBallUpperHalfPlane.symm
      let m_rot := unitDiscMoebiusBiholomorph (mem_unitDisc_iff.mp (m_uhp (h₁ τ)).2)
      let e_disc : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc := m_uhp.trans m_rot
      let α_disc : unitDisc ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc := (e_disc.symm.trans α₁).trans e_disc
      have hα_disc_0 : α_disc ⟨0, zero_mem_unitDisc⟩ = ⟨0, zero_mem_unitDisc⟩ := by
        have heτ : e_disc (h₁ τ) = ⟨0, zero_mem_unitDisc⟩ := Subtype.ext <| by
          change ((m_uhp (h₁ τ) : ℂ) - (m_uhp (h₁ τ) : ℂ)) / _ = 0
          simp
        change e_disc (α₁ (e_disc.symm ⟨0, zero_mem_unitDisc⟩)) = ⟨0, zero_mem_unitDisc⟩
        rw [← heτ, e_disc.symm_apply_apply, hw₀, heτ]
      obtain ⟨hnorm_α, hrot_α⟩ := disc_biholomorph_apply_eq_rot_mul hα_disc_0
      set μ : ℂ := deriv (discToComplexFun (fun z ↦ (α_disc z : ℂ))) 0
      let h₂ : unitDisc → unitDisc := e_disc ∘ h₁
      have h₂_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h₂ :=
        (mdifferentiable_biholomorph e_disc).comp hM₁.mdifferentiable_h
      have h₂_c_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : unitDisc ↦ (h₂ z : ℂ)) :=
        mdifferentiable_coe_unitDisc h₂_mdiff
      have hint : ∀ z : unitDisc, (h₂ (φ z) : ℂ) = μ * (h₂ z : ℂ) := fun z ↦ by
        have h1 : h₂ (φ z) = α_disc (h₂ z) := by
          change e_disc (h₁ (φ z)) = e_disc (α₁ (e_disc.symm (e_disc (h₁ z))))
          rw [e_disc.symm_apply_apply, hM₁.intertwine z]
        rw [h1, hrot_α (h₂ z)]
      have hd_eq : deriv φ.toComplexFun τ = μ :=
        deriv_eq_mul_of_intertwine_unitDisc h₂_c_mdiff
          (Subtype.val_injective.comp (e_disc.injective.comp hM₁.injective_h)) hτ_fix hint
      have hmult_norm : ‖deriv φ.toComplexFun τ‖ = 1 := by rwa [hd_eq]
      have hlt := ((HolSelfMap.denjoyWolffPoint_spec_of_not_isEllipticAut hnot).2.2.1 hτ_mem).2
      rw [← φ.toComplexFun_def] at hlt
      change ‖deriv φ.toComplexFun τ‖ < 1 at hlt
      linarith
  · rintro ⟨h, hM⟩
    have h0_mem : (0 : ℂ) ∈ Set.range h := by
      obtain ⟨n, hn⟩ := hM.exists_iterate_mem_range_h 0
      have hfix0 : complexAffineBiholomorph hlam0 0 0 = 0 := by
        rw [complexAffineBiholomorph_apply, mul_zero, add_zero]
      rwa [Function.iterate_fixed hfix0] at hn
    obtain ⟨τ, hτ0⟩ := h0_mem
    have hτ_fix : φ τ = τ := hM.injective_h <| by
      rw [hM.intertwine τ, hτ0, complexAffineBiholomorph_apply, mul_zero, add_zero]
    have hell : HolSelfMap.IsElliptic φ.toHolMap :=
      HolSelfMap.isElliptic_iff_exists_fixedPt.mpr ⟨τ, Subtype.ext (congrArg Subtype.val hτ_fix)⟩
    have hne : φ ≠ 1 := fun h1 ↦ by
      let z₁ : unitDisc := if (τ : ℂ) = 0 then ⟨1 / 2, by rw [mem_unitDisc_iff]; norm_num⟩
        else ⟨0, zero_mem_unitDisc⟩
      have hne_z₁ : z₁ ≠ τ := by
        dsimp only [z₁]; split_ifs with h0
        · intro heq; apply (by norm_num : (1 / 2 : ℂ) ≠ 0)
          rw [← h0]; exact congrArg Subtype.val heq
        · intro heq; exact h0 (congrArg Subtype.val heq.symm)
      have hhz₁ : h z₁ ≠ 0 := fun h0 ↦ hne_z₁ (hM.injective_h (h0.trans hτ0.symm))
      have h12 := hM.intertwine z₁
      rw [h1, UnivalentSelfMap.one_apply, complexAffineBiholomorph_apply, add_zero] at h12
      have hlam1' : lam = 1 := mul_right_cancel₀ hhz₁ (by linear_combination -h12)
      rw [hlam1', norm_one] at hlam1
      exact lt_irrefl 1 hlam1
    have hne_hol : φ.toHolMap ≠ 1 := φ.toHolMap_ne_one_iff.mpr hne
    have hd_eq : deriv φ.toComplexFun τ = lam :=
      deriv_eq_mul_of_intertwine_unitDisc hM.mdifferentiable_h hM.injective_h hτ_fix
        (fun z ↦ by rw [hM.intertwine z, complexAffineBiholomorph_apply, add_zero])
    have hnot : ¬ HolSelfMap.IsEllipticAut φ.toHolMap := fun haut ↦ by
      have hnorm1 := (norm_multiplier_eq_one_and_ne_one_of_isEllipticAut haut hne).1
      rw [HolSelfMap.multiplier_eq_deriv_of_isElliptic hell hne_hol,
        HolSelfMap.denjoyWolffPoint_eq_of_isEllipticAut haut hne_hol
          (Subtype.ext (congrArg Subtype.val hτ_fix)), ← φ.toComplexFun_def, hd_eq] at hnorm1
      linarith
    have hdw : HolSelfMap.denjoyWolffPoint φ.toHolMap = τ :=
      HolSelfMap.denjoyWolffPoint_eq_of_tendsto_iterate hnot <| by
        refine tendsto_const_nhds.congr fun n ↦ ?_
        rw [HolSelfMap.iterate_toComplexFun_eq]
        have hfixn : φ.toHolMap^[n] τ = τ := by
          have : φ.toHolMap^[n] τ = φ^[n] τ := by
            induction n with
            | zero => rfl
            | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
          rw [this, Function.IsFixedPt.iterate hτ_fix n]
        rw [hfixn]
    refine ⟨hell, hnot, ?_⟩
    rw [HolSelfMap.multiplier_eq_deriv_of_isElliptic hell hne_hol, hdw, ← φ.toComplexFun_def, hd_eq]

/-! ### Non-Elliptic Classifications (`Thm:model` (3)–(5)) & Combined Theorem -/

/-- Part (3) of Theorem `\label{Thm:model}`: for `λ ∈ (0, 1)`, `φ` is hyperbolic with multiplier `λ`
iff `φ` admits a holomorphic model `(S_{(a, b)}, h, z ↦ z + 1)` with `b - a = π / |log λ|`. -/
theorem isHyperbolic_iff_exists_model_horizStrip {φ : UnivalentSelfMap unitDisc}
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (HolSelfMap.IsHyperbolic φ.toHolMap ∧ HolSelfMap.multiplier φ.toHolMap = (lam : ℂ)) ↔
      ∃ (a b : ℝ) (h : unitDisc → horizStripOpen (Ioo a b) isOpen_Ioo),
        a < b ∧ b - a = Real.pi / |Real.log lam| ∧
        IsHolomorphicModel φ (horizStripOpen (Ioo a b) isOpen_Ioo) h
          (horizStripShift (Ioo a b) isOpen_Ioo 1) := by
  constructor
  · rintro ⟨hhyp, hmult⟩
    have hφ : HolSelfMap.IsNonElliptic φ.toHolMap := hhyp.1
    obtain ⟨S, _, _, _, _, h₀, α₀, hM₀⟩ := exists_holomorphicModel φ
    rcases exists_model_complex_or_upperHalfPlane hM₀ with ⟨h₁, α₁, hM₁⟩ | ⟨h₁, α₁, hM₁⟩
    · obtain ⟨h₂, hM₂⟩ := exists_model_complexShift_of_model_complex hφ hM₁
      have hzs := (isZeroHyperbolicStep_of_model_complex hM₂).2
      exact absurd (hzs.2 ⟨0, zero_mem_unitDisc⟩)
        (hhyp.isPositiveHyperbolicStep.2 ⟨0, zero_mem_unitDisc⟩).ne'
    · obtain ⟨M, hM_smul, _⟩ := Complex.exists_psl2R_smul_eq_of_biholomorph_upperHalfPlane α₁
      refine QuotientGroup.induction_on M (fun A hA ↦ ?_) hM_smul
      have hA' : ∀ w : ℍ, α₁ w = A • w := fun w ↦ by
        rw [hA w, UpperHalfPlane.pslMk_smul]
      rcases lt_trichotomy ((A 0 0 + A 1 1) ^ 2) 4 with hlt | heq | hgt
      · exact False.elim (false_of_model_uhp_trace_sq_lt_four hφ hM₁ hA' hlt)
      · exfalso
        rcases exists_model_halfPlane_of_model_uhp_parabolic hφ hM₁ hA' heq with
            ⟨h₂, hM₂⟩ | ⟨h₂, hM₂⟩
        · exact (hφ.hyperbolic_or_parabolic).2 ⟨hhyp, (isParabolic_posStep_of_model_iio hM₂).1⟩
        · exact (hφ.hyperbolic_or_parabolic).2 ⟨hhyp, (isParabolic_posStep_of_model_ioi hM₂).1⟩
      · obtain ⟨γ, h₂, hγ, hM_strip⟩ := exists_model_horizStrip_of_model_uhp_hyperbolic hM₁ hA' hgt
        have hwidth := (isHyperbolic_of_model_horizStrip hγ hM_strip).2
        have hlam_eq : (HolSelfMap.multiplier φ.toHolMap).re = lam := by rw [hmult]; rfl
        rw [hlam_eq] at hwidth
        exact ⟨0, γ, h₂, hγ, by simpa using hwidth, hM_strip⟩
  · rintro ⟨a, b, h, hab, hwidth, hM⟩
    obtain ⟨hhyp, hwid_φ⟩ := isHyperbolic_of_model_horizStrip hab hM
    obtain ⟨hre0, _, _, hmult_eq⟩ := HolSelfMap.multiplier_spec_of_isNonElliptic hhyp.1
    have hlog_neg_φ : Real.log (HolSelfMap.multiplier φ.toHolMap).re < 0 := Real.log_neg hre0 hhyp.2
    have hlog_neg_lam : Real.log lam < 0 := Real.log_neg hlam0 hlam1
    have habs_eq : |Real.log (HolSelfMap.multiplier φ.toHolMap).re| = |Real.log lam| := by
      have h1 : Real.pi / |Real.log (HolSelfMap.multiplier φ.toHolMap).re| =
          Real.pi / |Real.log lam| :=
        hwid_φ.symm.trans hwidth
      have hne1 : |Real.log (HolSelfMap.multiplier φ.toHolMap).re| ≠ 0 :=
        abs_ne_zero.mpr hlog_neg_φ.ne
      have hne2 : |Real.log lam| ≠ 0 := abs_ne_zero.mpr hlog_neg_lam.ne
      field_simp [Real.pi_pos.ne', hne1, hne2] at h1
      linarith
    rw [abs_of_neg hlog_neg_φ, abs_of_neg hlog_neg_lam] at habs_eq
    have hre_eq : (HolSelfMap.multiplier φ.toHolMap).re = lam :=
      Real.log_injOn_pos hre0 hlam0 (by linarith)
    exact ⟨hhyp, by rw [hmult_eq, hre_eq]⟩

/-- Part (4) of Theorem `\label{Thm:model}`: `φ` is parabolic of positive hyperbolic step iff `φ`
admits a holomorphic model `(S_I, h, z ↦ z + 1)` where `I` is a proper unbounded open interval in
`ℝ`. -/
theorem isParabolic_posStep_iff_exists_model_halfPlane {φ : UnivalentSelfMap unitDisc} :
    (HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap) ↔
      ∃ (I : Set ℝ) (hIo : IsOpen I),
        OrdConnected I ∧ I ≠ univ ∧ ¬ (BddBelow I ∧ BddAbove I) ∧
        ∃ h : unitDisc → horizStripOpen I hIo,
          IsHolomorphicModel φ (horizStripOpen I hIo) h (horizStripShift I hIo 1) := by
  constructor
  · rintro ⟨hpar, hphs⟩
    have hφ : HolSelfMap.IsNonElliptic φ.toHolMap := hpar.1
    obtain ⟨S, _, _, _, _, h₀, α₀, hM₀⟩ := exists_holomorphicModel φ
    rcases exists_model_complex_or_upperHalfPlane hM₀ with ⟨h₁, α₁, hM₁⟩ | ⟨h₁, α₁, hM₁⟩
    · obtain ⟨h₂, hM₂⟩ := exists_model_complexShift_of_model_complex hφ hM₁
      have hzs := (isZeroHyperbolicStep_of_model_complex hM₂).2
      exact absurd (hzs.2 ⟨0, zero_mem_unitDisc⟩) (hphs.2 ⟨0, zero_mem_unitDisc⟩).ne'
    · obtain ⟨M, hM_smul, _⟩ := Complex.exists_psl2R_smul_eq_of_biholomorph_upperHalfPlane α₁
      refine QuotientGroup.induction_on M (fun A hA ↦ ?_) hM_smul
      have hA' : ∀ w : ℍ, α₁ w = A • w := fun w ↦ by
        rw [hA w, UpperHalfPlane.pslMk_smul]
      rcases lt_trichotomy ((A 0 0 + A 1 1) ^ 2) 4 with hlt | heq | hgt
      · exact False.elim (false_of_model_uhp_trace_sq_lt_four hφ hM₁ hA' hlt)
      · rcases exists_model_halfPlane_of_model_uhp_parabolic hφ hM₁ hA' heq with
            ⟨h₂, hM₂⟩ | ⟨h₂, hM₂⟩
        · exact ⟨Iio 0, isOpen_Iio, ordConnected_Iio, fun h ↦ by
              have : (1 : ℝ) ∈ Iio (0 : ℝ) := h ▸ mem_univ 1
              exact not_lt_of_ge (by norm_num) this,
            fun ⟨hbb, _⟩ ↦ not_bddBelow_Iio (a := (0 : ℝ)) hbb, h₂, hM₂⟩
        · exact ⟨Ioi 0, isOpen_Ioi, ordConnected_Ioi, fun h ↦ by
              have : (0 : ℝ) ∈ Ioi (0 : ℝ) := h ▸ mem_univ 0
              exact lt_irrefl 0 this,
            fun ⟨_, hba⟩ ↦ not_bddAbove_Ioi (a := (0 : ℝ)) hba, h₂, hM₂⟩
      · exfalso
        obtain ⟨γ, _, hγ, hM_strip⟩ :=
          exists_model_horizStrip_of_model_uhp_hyperbolic hM₁ hA' hgt
        exact (hφ.hyperbolic_or_parabolic).2
          ⟨(isHyperbolic_of_model_horizStrip hγ hM_strip).1, hpar⟩
  · rintro ⟨I, hIo, hIc, hInu, hunb, h, hM⟩
    have hIne : I.Nonempty := ⟨(h ⟨0, zero_mem_unitDisc⟩).1.im, (h ⟨0, zero_mem_unitDisc⟩).2⟩
    rcases isOpen_ordConnected_unbounded_ne_univ_eq hIo hIc hIne hInu hunb with
      ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact isParabolic_posStep_of_model_ioi hM
    · exact isParabolic_posStep_of_model_iio hM

/-- Part (5) of Theorem `\label{Thm:model}`: `φ` is parabolic of zero hyperbolic step iff `φ` admits
a holomorphic model `(ℂ, h, z ↦ z + 1)`. -/
theorem isParabolic_zeroStep_iff_exists_model_complex {φ : UnivalentSelfMap unitDisc} :
    (HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) ↔
      ∃ h : unitDisc → ℂ, IsHolomorphicModel φ ℂ h (complexShiftBiholomorph 1) := by
  constructor
  · rintro ⟨hpar, hzs⟩
    have hφ : HolSelfMap.IsNonElliptic φ.toHolMap := hpar.1
    obtain ⟨S, _, _, _, _, h₀, α₀, hM₀⟩ := exists_holomorphicModel φ
    rcases exists_model_complex_or_upperHalfPlane hM₀ with ⟨h₁, α₁, hM₁⟩ | ⟨h₁, α₁, hM₁⟩
    · exact exists_model_complexShift_of_model_complex hφ hM₁
    · exfalso
      obtain ⟨M, hM_smul, _⟩ := Complex.exists_psl2R_smul_eq_of_biholomorph_upperHalfPlane α₁
      refine QuotientGroup.induction_on M (fun A hA ↦ ?_) hM_smul
      have hA' : ∀ w : ℍ, α₁ w = A • w := fun w ↦ by
        rw [hA w, UpperHalfPlane.pslMk_smul]
      rcases lt_trichotomy ((A 0 0 + A 1 1) ^ 2) 4 with hlt | heq | hgt
      · exact false_of_model_uhp_trace_sq_lt_four hφ hM₁ hA' hlt
      · rcases exists_model_halfPlane_of_model_uhp_parabolic hφ hM₁ hA' heq with
            ⟨_, hM₂⟩ | ⟨_, hM₂⟩
        · exact ((isParabolic_posStep_of_model_iio hM₂).2.2 ⟨0, zero_mem_unitDisc⟩).ne'
            (hzs.2 ⟨0, zero_mem_unitDisc⟩)
        · exact ((isParabolic_posStep_of_model_ioi hM₂).2.2 ⟨0, zero_mem_unitDisc⟩).ne'
            (hzs.2 ⟨0, zero_mem_unitDisc⟩)
      · obtain ⟨γ, _, hγ, hM_strip⟩ := exists_model_horizStrip_of_model_uhp_hyperbolic hM₁ hA' hgt
        exact (hφ.hyperbolic_or_parabolic).2
          ⟨(isHyperbolic_of_model_horizStrip hγ hM_strip).1, hpar⟩
  · rintro ⟨h, hM⟩
    exact isZeroHyperbolicStep_of_model_complex hM

/-- Combined Theorem `\label{Thm:model}` (1)–(5) for any `φ ∈ U(𝔻) \ {id_𝔻}`: multiplier range
constraints and the five holomorphic-model equivalences. -/
theorem thm_model {φ : UnivalentSelfMap unitDisc} (hne : φ ≠ 1) :
    (HolSelfMap.IsEllipticAut φ.toHolMap →
      ‖HolSelfMap.multiplier φ.toHolMap‖ = 1 ∧ HolSelfMap.multiplier φ.toHolMap ≠ 1) ∧
    ((HolSelfMap.IsElliptic φ.toHolMap ∧ ¬ HolSelfMap.IsEllipticAut φ.toHolMap) →
      0 < ‖HolSelfMap.multiplier φ.toHolMap‖ ∧ ‖HolSelfMap.multiplier φ.toHolMap‖ < 1) ∧
    (∀ (lam : ℂ) (hlam : ‖lam‖ = 1), lam ≠ 1 →
      ((HolSelfMap.IsEllipticAut φ.toHolMap ∧ HolSelfMap.multiplier φ.toHolMap = lam) ↔
        ∃ h : unitDisc ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc,
          IsHolomorphicModel φ unitDisc h (unitDiscRotBiholomorph hlam))) ∧
    (∀ (lam : ℂ) (hlam0 : lam ≠ 0), ‖lam‖ < 1 →
      ((HolSelfMap.IsElliptic φ.toHolMap ∧ ¬ HolSelfMap.IsEllipticAut φ.toHolMap ∧
          HolSelfMap.multiplier φ.toHolMap = lam) ↔
        ∃ h : unitDisc → ℂ, IsHolomorphicModel φ ℂ h (complexAffineBiholomorph hlam0 0))) ∧
    (∀ (lam : ℝ), 0 < lam → lam < 1 →
      ((HolSelfMap.IsHyperbolic φ.toHolMap ∧ HolSelfMap.multiplier φ.toHolMap = (lam : ℂ)) ↔
        ∃ (a b : ℝ) (h : unitDisc → horizStripOpen (Ioo a b) isOpen_Ioo),
          a < b ∧ b - a = Real.pi / |Real.log lam| ∧
          IsHolomorphicModel φ (horizStripOpen (Ioo a b) isOpen_Ioo) h
            (horizStripShift (Ioo a b) isOpen_Ioo 1))) ∧
    ((HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap) ↔
      ∃ (I : Set ℝ) (hIo : IsOpen I),
        OrdConnected I ∧ I ≠ univ ∧ ¬ (BddBelow I ∧ BddAbove I) ∧
        ∃ h : unitDisc → horizStripOpen I hIo,
          IsHolomorphicModel φ (horizStripOpen I hIo) h (horizStripShift I hIo 1)) ∧
    ((HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) ↔
      ∃ h : unitDisc → ℂ, IsHolomorphicModel φ ℂ h (complexShiftBiholomorph 1)) :=
  ⟨fun haut ↦ norm_multiplier_eq_one_and_ne_one_of_isEllipticAut haut hne,
   fun ⟨hell, hnot⟩ ↦ norm_multiplier_in_puncturedDisc_of_isElliptic_not_aut hell hnot,
   fun _ hlam hne1 ↦ isEllipticAut_iff_exists_model_unitDisc hlam hne1,
   fun _ hlam0 hlam1 ↦ isElliptic_not_aut_iff_exists_model_complex hlam0 hlam1,
   fun _ hl0 hl1 ↦ isHyperbolic_iff_exists_model_horizStrip hl0 hl1,
   isParabolic_posStep_iff_exists_model_halfPlane,
   isParabolic_zeroStep_iff_exists_model_complex⟩

end ModelClassification

end Papers.arxiv_2311_04134

end
