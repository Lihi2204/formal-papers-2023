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

public import Papers.arxiv_2311_04134.CanonicalModels

import TauCeti.Analysis.Complex.Conformal.EntireInjection

/-!
# Canonical Model Normalization (`arXiv:2311.04134`)

This module formalizes Remark `\label{RM_normalization}` from
`main.tex` (§2.4, lines 472–481), establishing existence and
uniqueness of the normalized holomorphic model `(S, h, α)` for every
`φ ∈ U(𝔻) \ {id_𝔻}` across the five dynamical classes of Theorem `\label{Thm:model}`:

1. **Case 1 (elliptic automorphism)**: unique `(𝔻, h, λ z)` with `h ∈ Aut(𝔻)` and `h'(τ) > 0`.
2. **Case 2 (elliptic non-automorphism)**: unique `(ℂ, h, λ z)` with `h'(τ) = 1`.
3. **Case 3 (hyperbolic)**: unique `(S_{(a, b)}, h, z + 1)` with `a < 0 < b` and `h(0) = 0`.
4. **Case 4 (parabolic, positive hyperbolic step)**: unique `(S_I, h, z + 1)` with
   `I ∈ {(0, ∞), (-∞, 0)}` and `Re h(0) = 0` (mutually exclusive between `ℍ` and `-ℍ`).
5. **Case 5 (parabolic, zero hyperbolic step)**: unique `(ℂ, h, z + 1)` with `h(0) = 0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.04134`), Section 2.4
(`\label{RM_normalization}`, lines 472–481).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Complex Filter Function Metric Set Topology
open scoped ContDiff Manifold MatrixGroups UpperHalfPlane

/-! ### Derivative Helpers on `unitDisc` -/

section DerivHelpers

/-- Complex derivative of `h : unitDisc → ℂ` at `z : unitDisc`. -/
@[expose] def discDeriv (h : unitDisc → ℂ) (z : unitDisc) : ℂ :=
  deriv (discToComplexFun h) z

lemma discDeriv_def (h : unitDisc → ℂ) (z : unitDisc) :
    discDeriv h z = deriv (discToComplexFun h) z := rfl

lemma discDeriv_ne_zero {h : unitDisc → ℂ} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hinj : Function.Injective h) (z : unitDisc) : discDeriv h z ≠ 0 :=
  deriv_discToComplexFun_ne_zero hh hinj z

lemma discDeriv_affine_comp {h : unitDisc → ℂ} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (a b : ℂ) (z : unitDisc) :
    discDeriv (fun u ↦ a * h u + b) z = a * discDeriv h z := by
  have hdiff := (differentiableOn_discToComplexFun_of_mdifferentiable hh).differentiableAt
    (isOpen_unitDisc.mem_nhds z.2)
  have hd : HasDerivAt (fun w : ℂ ↦ a * discToComplexFun h w + b)
      (a * deriv (discToComplexFun h) z) z := by
    simpa only [mul_one] using (hdiff.hasDerivAt.const_mul a).add_const b
  have hev : (fun w : ℂ ↦ a * discToComplexFun h w + b) =ᶠ[𝓝 (z : ℂ)]
      discToComplexFun (fun u ↦ a * h u + b) := by
    filter_upwards [isOpen_unitDisc.mem_nhds z.2] with w hw
    rw [discToComplexFun_apply_of_mem _ hw, discToComplexFun_apply_of_mem _ hw]
  rw [discDeriv_def, discDeriv_def]
  exact (hd.congr_of_eventuallyEq hev.symm).deriv

lemma discDeriv_const_mul {h : unitDisc → ℂ} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (c : ℂ) (z : unitDisc) :
    discDeriv (fun u ↦ c * h u) z = c * discDeriv h z := by
  simpa only [add_zero] using discDeriv_affine_comp hh c 0 z

end DerivHelpers

/-! ### Uniqueness & Existence of Normalized Canonical Models (`RM_normalization`) -/

section Normalization

/-- **Case 1 of Remark `\label{RM_normalization}`**: a non-identity elliptic automorphism `φ` with
Denjoy--Wolff point `τ ∈ 𝔻` admits a unique holomorphic model `(𝔻, h, z ↦ λ z)` with
`h ∈ Aut(𝔻)` and `h'(τ) > 0`. -/
theorem existsUnique_normalized_model_unitDisc_of_isEllipticAut
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsEllipticAut φ.toHolMap) (hne : φ ≠ 1) :
    let hlam := (norm_multiplier_eq_one_and_ne_one_of_isEllipticAut hφ hne).1
    let τ : unitDisc := ⟨HolSelfMap.denjoyWolffPoint φ.toHolMap,
      (HolSelfMap.isElliptic_iff_exists_fixedPt.mp (Or.inl hφ)).elim fun z hz ↦ by
        rw [HolSelfMap.denjoyWolffPoint_eq_of_isEllipticAut hφ (φ.toHolMap_ne_one_iff.mpr hne) hz]
        exact z.2⟩
    ∃! h : unitDisc ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc,
      IsHolomorphicModel φ unitDisc h (unitDiscRotBiholomorph hlam) ∧
      0 < (discDeriv (fun z ↦ (h z : ℂ)) τ).re ∧
      (discDeriv (fun z ↦ (h z : ℂ)) τ).im = 0 := by
  intro hlam τ
  have hne_hol : φ.toHolMap ≠ 1 := φ.toHolMap_ne_one_iff.mpr hne
  have hlam_ne : HolSelfMap.multiplier φ.toHolMap ≠ 1 :=
    (norm_multiplier_eq_one_and_ne_one_of_isEllipticAut hφ hne).2
  have hτ_fix : φ τ = τ := by
    obtain ⟨z, hz⟩ := (HolSelfMap.isEllipticAut_iff.mp hφ).2
    have hzd : z = τ := Subtype.ext
      (HolSelfMap.denjoyWolffPoint_eq_of_isEllipticAut hφ hne_hol hz).symm
    subst hzd
    exact Subtype.ext (congrArg Subtype.val hz)
  have h_tau_zero : ∀ h : unitDisc ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc,
      IsHolomorphicModel φ unitDisc h (unitDiscRotBiholomorph hlam) →
      h τ = ⟨0, zero_mem_unitDisc⟩ := fun h hM ↦ Subtype.ext <| by
    have h1 := congrArg (fun x : unitDisc ↦ (x : ℂ)) (hM.intertwine τ)
    change (h (φ τ) : ℂ) = HolSelfMap.multiplier φ.toHolMap * (h τ : ℂ) at h1
    rw [hτ_fix] at h1
    have hfac : (1 - HolSelfMap.multiplier φ.toHolMap) * (h τ : ℂ) = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hlam_ne.symm)
  obtain ⟨h₀, hM₀⟩ := (isEllipticAut_iff_exists_model_unitDisc hlam hlam_ne).mp ⟨hφ, rfl⟩
  let d₀ : ℂ := discDeriv (fun z ↦ (h₀ z : ℂ)) τ
  have hd₀_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : unitDisc ↦ (h₀ z : ℂ)) :=
    mdifferentiable_coe_unitDisc (mdifferentiable_biholomorph h₀)
  have hd₀_ne : d₀ ≠ 0 := discDeriv_ne_zero hd₀_mdiff (Subtype.val_injective.comp h₀.injective) τ
  let c : ℂ := (‖d₀‖ : ℂ) / d₀
  have hc_norm : ‖c‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg d₀),
      div_self (norm_ne_zero_iff.mpr hd₀_ne)]
  let e := unitDiscRotBiholomorph hc_norm
  let h := h₀.trans e
  have hM_h : IsHolomorphicModel φ unitDisc h (unitDiscRotBiholomorph hlam) := by
    refine ⟨mdifferentiable_biholomorph h, h.injective, fun z ↦ Subtype.ext ?_, ?_⟩
    · change c * (h₀ (φ z) : ℂ) = HolSelfMap.multiplier φ.toHolMap * (c * (h₀ z : ℂ))
      have h1 := congrArg (fun x : unitDisc ↦ (x : ℂ)) (hM₀.intertwine z)
      change (h₀ (φ z) : ℂ) = HolSelfMap.multiplier φ.toHolMap * (h₀ z : ℂ) at h1
      rw [h1]; ring
    · exact eq_univ_of_forall fun w ↦ mem_iUnion.mpr ⟨0, w, ⟨h.symm w, h.apply_symm_apply w⟩, rfl⟩
  have hd_h : discDeriv (fun z ↦ (h z : ℂ)) τ = (‖d₀‖ : ℂ) := by
    change discDeriv (fun z ↦ c * (h₀ z : ℂ)) τ = (‖d₀‖ : ℂ)
    rw [discDeriv_const_mul hd₀_mdiff c τ]
    dsimp only [c]
    exact div_mul_cancel₀ _ hd₀_ne
  refine ⟨h, ⟨hM_h, ?_, ?_⟩, fun h' ⟨hM', hre', him'⟩ ↦ ?_⟩
  · rw [hd_h]; simpa using norm_pos_iff.mpr hd₀_ne
  · rw [hd_h]; simp
  · obtain ⟨η, ⟨hη_comp, _⟩, _⟩ := hM_h.holomorphicModel_unique hM'
    have hη0 : η ⟨0, zero_mem_unitDisc⟩ = ⟨0, zero_mem_unitDisc⟩ := by
      nth_rw 1 [← h_tau_zero h hM_h]
      rw [hη_comp τ, h_tau_zero h' hM']
    obtain ⟨hc_rot, hrot⟩ := disc_biholomorph_apply_eq_rot_mul hη0
    set μ : ℂ := deriv (discToComplexFun (fun z ↦ (η z : ℂ))) 0
    have hh'_eq : ∀ z : unitDisc, (h' z : ℂ) = μ * (h z : ℂ) := fun z ↦ by
      rw [← hη_comp z, hrot (h z)]
    have hmd_h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : unitDisc ↦ (h z : ℂ)) :=
      mdifferentiable_coe_unitDisc (mdifferentiable_biholomorph h)
    have hd_eq : discDeriv (fun z ↦ (h' z : ℂ)) τ = μ * discDeriv (fun z ↦ (h z : ℂ)) τ := by
      have hfun : (fun z : unitDisc ↦ (h' z : ℂ)) = fun z ↦ μ * (h z : ℂ) := funext hh'_eq
      rw [hfun, discDeriv_const_mul hmd_h μ τ]
    have hμ_pos_real : 0 < μ.re ∧ μ.im = 0 := by
      have hre_h : 0 < (discDeriv (fun z ↦ (h z : ℂ)) τ).re := by
        rw [hd_h]; exact norm_pos_iff.mpr hd₀_ne
      have him_h : (discDeriv (fun z ↦ (h z : ℂ)) τ).im = 0 := by rw [hd_h]; simp
      have h1 : discDeriv (fun z ↦ (h z : ℂ)) τ =
          ((discDeriv (fun z ↦ (h z : ℂ)) τ).re : ℂ) := Complex.ext rfl him_h
      have h2 : discDeriv (fun z ↦ (h' z : ℂ)) τ =
          ((discDeriv (fun z ↦ (h' z : ℂ)) τ).re : ℂ) := Complex.ext rfl him'
      have hμ_eq : μ = (((discDeriv (fun z ↦ (h' z : ℂ)) τ).re /
          (discDeriv (fun z ↦ (h z : ℂ)) τ).re : ℝ) : ℂ) := by
        have hne_d : ((discDeriv (fun z ↦ (h z : ℂ)) τ).re : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hre_h.ne'
        rw [h1, h2] at hd_eq
        push_cast
        exact mul_right_cancel₀ hne_d (by rw [← hd_eq, div_mul_cancel₀ _ hne_d])
      rw [hμ_eq]
      exact ⟨div_pos hre' hre_h, Complex.ofReal_im _⟩
    have hμ1 : μ = 1 := by
      have hre_norm : |μ.re| = 1 := by
        have hce : μ = (μ.re : ℂ) := Complex.ext rfl hμ_pos_real.2
        rwa [hce, Complex.norm_real] at hc_rot
      rw [abs_of_pos hμ_pos_real.1] at hre_norm
      exact Complex.ext hre_norm hμ_pos_real.2
    exact Diffeomorph.ext fun z ↦ Subtype.ext <| by rw [hh'_eq z, hμ1, one_mul]

/-- **Case 2 of Remark `\label{RM_normalization}`**: an elliptic non-automorphism `φ` with
Denjoy--Wolff point `τ ∈ 𝔻` admits a unique holomorphic model `(ℂ, h, z ↦ λ z)` normalized by
`h'(τ) = 1`. -/
theorem existsUnique_normalized_model_complex_of_isElliptic_not_aut
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsElliptic φ.toHolMap)
    (hnot : ¬ HolSelfMap.IsEllipticAut φ.toHolMap) :
    let hlam0 : HolSelfMap.multiplier φ.toHolMap ≠ 0 :=
      norm_pos_iff.mp (norm_multiplier_in_puncturedDisc_of_isElliptic_not_aut hφ hnot).1
    let τ : unitDisc := ⟨HolSelfMap.denjoyWolffPoint φ.toHolMap, hφ.resolve_left hnot⟩
    ∃! h : unitDisc → ℂ,
      IsHolomorphicModel φ ℂ h (complexAffineBiholomorph hlam0 0) ∧ discDeriv h τ = 1 := by
  intro hlam0 τ
  have hlam1 : ‖HolSelfMap.multiplier φ.toHolMap‖ < 1 :=
    (norm_multiplier_in_puncturedDisc_of_isElliptic_not_aut hφ hnot).2
  have hlam_ne1 : HolSelfMap.multiplier φ.toHolMap ≠ 1 := fun h1 ↦ by
    rw [h1, norm_one] at hlam1; exact lt_irrefl 1 hlam1
  have hτ_fix : φ τ = τ := Subtype.ext <| by
    rw [← φ.toComplexFun_apply]
    exact ((HolSelfMap.denjoyWolffPoint_spec_of_not_isEllipticAut hnot).2.2.1
      (hφ.resolve_left hnot)).1
  have h_tau_zero : ∀ h : unitDisc → ℂ,
      IsHolomorphicModel φ ℂ h (complexAffineBiholomorph hlam0 0) → h τ = 0 := fun h hM ↦ by
    have h1 := hM.intertwine τ
    rw [hτ_fix, complexAffineBiholomorph_apply, add_zero] at h1
    have hfac : (1 - HolSelfMap.multiplier φ.toHolMap) * h τ = 0 := by linear_combination h1
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hlam_ne1.symm)
  obtain ⟨h₀, hM₀⟩ := (isElliptic_not_aut_iff_exists_model_complex hlam0 hlam1).mp
    ⟨hφ, hnot, rfl⟩
  let d₀ := discDeriv h₀ τ
  have hd₀_ne : d₀ ≠ 0 := discDeriv_ne_zero hM₀.mdifferentiable_h hM₀.injective_h τ
  let e := complexAffineBiholomorph (inv_ne_zero hd₀_ne) 0
  have he_conj : (e.symm.trans (complexAffineBiholomorph hlam0 0)).trans e =
      complexAffineBiholomorph hlam0 0 := by
    ext w
    change d₀⁻¹ * (HolSelfMap.multiplier φ.toHolMap * (e.symm w) + 0) + 0 =
      HolSelfMap.multiplier φ.toHolMap * w + 0
    have hsymm : e.symm w = d₀ * w := e.symm_apply_eq.mpr <| by
      change w = e (d₀ * w)
      rw [complexAffineBiholomorph_apply, add_zero, ← mul_assoc, inv_mul_cancel₀ hd₀_ne, one_mul]
    rw [hsymm, add_zero, add_zero]
    field_simp [hd₀_ne]
    ring
  let h : unitDisc → ℂ := e ∘ h₀
  have hM_h : IsHolomorphicModel φ ℂ h (complexAffineBiholomorph hlam0 0) :=
    he_conj ▸ hM₀.transfer e
  have hd_h : discDeriv h τ = 1 := by
    have hfun : h = fun z ↦ d₀⁻¹ * h₀ z := funext fun z ↦ by
      change d₀⁻¹ * h₀ z + 0 = d₀⁻¹ * h₀ z; ring
    rw [hfun, discDeriv_const_mul hM₀.mdifferentiable_h d₀⁻¹ τ]
    exact inv_mul_cancel₀ hd₀_ne
  refine ⟨h, ⟨hM_h, hd_h⟩, fun h' ⟨hM', hd'⟩ ↦ ?_⟩
  obtain ⟨η, ⟨hη_comp, _⟩, _⟩ := hM_h.holomorphicModel_unique hM'
  have hη_diff : Differentiable ℂ (η : ℂ → ℂ) := (mdifferentiable_biholomorph η).differentiable
  obtain ⟨a, b, _, hη_eq⟩ := (hη_diff.injective_iff_exists_eq_mul_add).mp η.injective
  have hb0 : b = 0 := by
    have h0 := hη_comp τ
    rw [h_tau_zero h hM_h, h_tau_zero h' hM', hη_eq 0, mul_zero, zero_add] at h0
    exact h0
  have hh'_eq : h' = fun z ↦ a * h z := funext fun z ↦ by
    rw [← hη_comp z, hη_eq (h z), hb0, add_zero]
  have ha1 : a = 1 := by
    have hd_eq : discDeriv h' τ = a * discDeriv h τ := by
      rw [hh'_eq, discDeriv_const_mul hM_h.mdifferentiable_h a τ]
    rw [hd', hd_h, mul_one] at hd_eq
    exact hd_eq.symm
  ext z
  rw [congrFun hh'_eq z, ha1, one_mul]

/-- Uniqueness in **Case 3 of Remark `\label{RM_normalization}`**: any two holomorphic models
`(S_{(a₁, b₁)}, h₁, z + 1)` and `(S_{(a₂, b₂)}, h₂, z + 1)` of a hyperbolic `φ` normalized by
`h₁(0) = 0` and `h₂(0) = 0` coincide (`a₁ = a₂`, `b₁ = b₂`, and `h₁ = h₂`). -/
lemma eq_of_normalized_model_horizStrip {φ : UnivalentSelfMap unitDisc}
    {a₁ b₁ : ℝ} (hab₁ : a₁ < b₁) {h₁ : unitDisc → horizStripOpen (Ioo a₁ b₁) isOpen_Ioo}
    (hM₁ : IsHolomorphicModel φ (horizStripOpen (Ioo a₁ b₁) isOpen_Ioo) h₁
      (horizStripShift (Ioo a₁ b₁) isOpen_Ioo 1))
    (h0₁ : (h₁ ⟨0, zero_mem_unitDisc⟩ : ℂ) = 0)
    {a₂ b₂ : ℝ} (hab₂ : a₂ < b₂) {h₂ : unitDisc → horizStripOpen (Ioo a₂ b₂) isOpen_Ioo}
    (hM₂ : IsHolomorphicModel φ (horizStripOpen (Ioo a₂ b₂) isOpen_Ioo) h₂
      (horizStripShift (Ioo a₂ b₂) isOpen_Ioo 1))
    (h0₂ : (h₂ ⟨0, zero_mem_unitDisc⟩ : ℂ) = 0) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ ∀ z : unitDisc, (h₁ z : ℂ) = (h₂ z : ℂ) := by
  obtain ⟨_, hw₁⟩ := isHyperbolic_of_model_horizStrip hab₁ hM₁
  obtain ⟨_, hw₂⟩ := isHyperbolic_of_model_horizStrip hab₂ hM₂
  have hwid : b₁ - a₁ = b₂ - a₂ := hw₁.trans hw₂.symm
  have ha₁_neg : a₁ < 0 := by
    have hm := (h₁ ⟨0, zero_mem_unitDisc⟩).2
    change (h₁ ⟨0, zero_mem_unitDisc⟩ : ℂ).im ∈ Ioo a₁ b₁ at hm
    rw [h0₁, Complex.zero_im] at hm
    exact hm.1
  have ha₂_neg : a₂ < 0 := by
    have hm := (h₂ ⟨0, zero_mem_unitDisc⟩).2
    change (h₂ ⟨0, zero_mem_unitDisc⟩ : ℂ).im ∈ Ioo a₂ b₂ at hm
    rw [h0₂, Complex.zero_im] at hm
    exact hm.1
  have hb₁_pos : 0 < b₁ := by
    have hm := (h₁ ⟨0, zero_mem_unitDisc⟩).2
    change (h₁ ⟨0, zero_mem_unitDisc⟩ : ℂ).im ∈ Ioo a₁ b₁ at hm
    rw [h0₁, Complex.zero_im] at hm
    exact hm.2
  have hb₂_pos : 0 < b₂ := by
    have hm := (h₂ ⟨0, zero_mem_unitDisc⟩).2
    change (h₂ ⟨0, zero_mem_unitDisc⟩ : ℂ).im ∈ Ioo a₂ b₂ at hm
    rw [h0₂, Complex.zero_im] at hm
    exact hm.2
  obtain ⟨η, ⟨hη_h, hη_shift, _⟩, _⟩ := hM₁.holomorphicModel_unique hM₂
  let E₁ := horizStripIooEquivUpperHalfPlane hab₁
  let E₂ := horizStripIooEquivUpperHalfPlane hab₂
  let η_uhp : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ := (E₁.symm.trans η).trans E₂
  have hba₁ : 0 < b₁ - a₁ := sub_pos.mpr hab₁
  let α : ℝ := Real.pi / (b₁ - a₁)
  have hα_pos : 0 < α := div_pos Real.pi_pos hba₁
  have hα₂ : Real.pi / (b₂ - a₂) = α := by rw [← hwid]
  let μ : ℝ := Real.exp α
  have hμ_gt1 : 1 < μ := Real.one_lt_exp_iff.mpr hα_pos
  have hE₁_shift : ∀ w : horizStripOpen (Ioo a₁ b₁) isOpen_Ioo,
      (E₁ (horizStripShift (Ioo a₁ b₁) isOpen_Ioo 1 w) : ℂ) = (μ : ℂ) * (E₁ w : ℂ) := fun w ↦ by
    rw [horizStripIooEquivUpperHalfPlane_apply, horizStripIooEquivUpperHalfPlane_apply,
      horizStripShift_apply, Complex.ofReal_one]
    have harg : ((Real.pi / (b₁ - a₁) : ℝ) : ℂ) * ((w : ℂ) + 1 - (a₁ : ℂ) * I) =
        (α : ℂ) * ((w : ℂ) - (a₁ : ℂ) * I) + (α : ℂ) := by
      dsimp only [α]; push_cast; ring
    rw [harg, Complex.exp_add, mul_comm _ (Complex.exp (α : ℂ)), Complex.ofReal_exp]
  have hE₂_shift : ∀ w : horizStripOpen (Ioo a₂ b₂) isOpen_Ioo,
      (E₂ (horizStripShift (Ioo a₂ b₂) isOpen_Ioo 1 w) : ℂ) = (μ : ℂ) * (E₂ w : ℂ) := fun w ↦ by
    rw [horizStripIooEquivUpperHalfPlane_apply, horizStripIooEquivUpperHalfPlane_apply,
      horizStripShift_apply, Complex.ofReal_one]
    have harg : ((Real.pi / (b₂ - a₂) : ℝ) : ℂ) * ((w : ℂ) + 1 - (a₂ : ℂ) * I) =
        (α : ℂ) * ((w : ℂ) - (a₂ : ℂ) * I) + (α : ℂ) := by
      rw [hα₂]; ring
    rw [harg, Complex.exp_add, mul_comm _ (Complex.exp (α : ℂ)), Complex.ofReal_exp, ← hα₂]
  have hdil : ∀ u : ℍ, (η_uhp ⟨(μ : ℂ) * u.1,
      by simpa using mul_pos (zero_lt_one.trans hμ_gt1) u.im_pos⟩ : ℂ) =
      (μ : ℂ) * (η_uhp u : ℂ) := fun u ↦ by
    let w := E₁.symm u
    have hu_eq : (⟨(μ : ℂ) * u.1, by simpa using mul_pos (zero_lt_one.trans hμ_gt1) u.im_pos⟩ : ℍ) =
        E₁ (horizStripShift (Ioo a₁ b₁) isOpen_Ioo 1 w) := UpperHalfPlane.ext <| by
      rw [hE₁_shift w]; dsimp only [w]; rw [E₁.apply_symm_apply]
    change (E₂ (η (E₁.symm ⟨(μ : ℂ) * u.1, _⟩)) : ℂ) = _
    rw [hu_eq, E₁.symm_apply_apply, ← hη_shift w, hE₂_shift (η w)]
    rfl
  obtain ⟨c, hc_pos, hη_uhp_eq⟩ := psl2R_comm_dilation_eq η_uhp hμ_gt1 hdil
  have hc_norm : ‖(E₂ (h₂ ⟨0, zero_mem_unitDisc⟩) : ℂ)‖ =
      c * ‖(E₁ (h₁ ⟨0, zero_mem_unitDisc⟩) : ℂ)‖ := by
    have h1 := hη_uhp_eq (E₁ (h₁ ⟨0, zero_mem_unitDisc⟩))
    have h2 : η_uhp (E₁ (h₁ ⟨0, zero_mem_unitDisc⟩)) = E₂ (h₂ ⟨0, zero_mem_unitDisc⟩) := by
      change E₂ (η (E₁.symm (E₁ (h₁ ⟨0, zero_mem_unitDisc⟩)))) = _
      rw [E₁.symm_apply_apply, hη_h ⟨0, zero_mem_unitDisc⟩]
    rw [h2] at h1
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  have hE1_0 : (E₁ (h₁ ⟨0, zero_mem_unitDisc⟩) : ℂ) =
      Complex.exp (↑(-α * a₁) * I) := by
    rw [horizStripIooEquivUpperHalfPlane_apply, h0₁, zero_sub]
    dsimp only [α]
    congr 1; push_cast; ring
  have hE2_0 : (E₂ (h₂ ⟨0, zero_mem_unitDisc⟩) : ℂ) =
      Complex.exp (↑(-α * a₂) * I) := by
    rw [horizStripIooEquivUpperHalfPlane_apply, h0₂, zero_sub, hα₂]
    congr 1; push_cast; ring
  have hc1 : c = 1 := by
    rw [hE2_0, hE1_0, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      mul_one] at hc_norm
    exact hc_norm.symm
  have ha_eq : a₁ = a₂ := by
    have hexp_eq : Complex.exp (↑(-α * a₂) * I) = Complex.exp (↑(-α * a₁) * I) := by
      have h1 := hη_uhp_eq (E₁ (h₁ ⟨0, zero_mem_unitDisc⟩))
      have h2 : η_uhp (E₁ (h₁ ⟨0, zero_mem_unitDisc⟩)) = E₂ (h₂ ⟨0, zero_mem_unitDisc⟩) := by
        change E₂ (η (E₁.symm (E₁ (h₁ ⟨0, zero_mem_unitDisc⟩)))) = _
        rw [E₁.symm_apply_apply, hη_h ⟨0, zero_mem_unitDisc⟩]
      rw [h2, hc1, Complex.ofReal_one, one_mul, hE2_0, hE1_0] at h1
      exact h1
    have hexp1 : Complex.exp (↑(α * (a₁ - a₂)) * I) = 1 := by
      have hne0 : Complex.exp (↑(-α * a₁) * I) ≠ 0 := Complex.exp_ne_zero _
      calc Complex.exp (↑(α * (a₁ - a₂)) * I)
          = Complex.exp (↑(-α * a₂) * I - ↑(-α * a₁) * I) := by
            congr 1; push_cast; ring
        _ = Complex.exp (↑(-α * a₂) * I) / Complex.exp (↑(-α * a₁) * I) := Complex.exp_sub _ _
        _ = 1 := div_eq_one_iff_eq hne0 |>.mpr hexp_eq
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hk_im : α * (a₁ - a₂) = (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simpa using him
    have hlt_pi : |α * (a₁ - a₂)| < Real.pi := by
      have h1 : -Real.pi < α * a₁ := by
        have : -a₁ < b₁ - a₁ := by linarith
        have hlt := mul_lt_mul_of_pos_left this hα_pos
        rw [show α * (b₁ - a₁) = Real.pi from div_mul_cancel₀ _ hba₁.ne'] at hlt
        linarith
      have h2 : -Real.pi < α * a₂ := by
        have : -a₂ < b₂ - a₂ := by linarith
        have hlt := mul_lt_mul_of_pos_left this hα_pos
        rw [← hwid, show α * (b₁ - a₁) = Real.pi from div_mul_cancel₀ _ hba₁.ne'] at hlt
        linarith
      have h3 : α * a₁ < 0 := mul_neg_of_pos_of_neg hα_pos ha₁_neg
      have h4 : α * a₂ < 0 := mul_neg_of_pos_of_neg hα_pos ha₂_neg
      rw [abs_lt]
      constructor <;> nlinarith
    have hk0 : k = 0 := by
      rw [hk_im, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)] at hlt_pi
      have habs_k : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      have hk_lt : -1 < k ∧ k < 1 := by exact_mod_cast (abs_lt.mp habs_k)
      omega
    rw [hk0, Int.cast_zero, zero_mul] at hk_im
    linarith [(mul_eq_zero.mp hk_im).resolve_left hα_pos.ne']
  have hb_eq : b₁ = b₂ := by linarith
  refine ⟨ha_eq, hb_eq, fun z ↦ ?_⟩
  have h1 := hη_uhp_eq (E₁ (h₁ z))
  have h2 : η_uhp (E₁ (h₁ z)) = E₂ (h₂ z) := by
    change E₂ (η (E₁.symm (E₁ (h₁ z)))) = _
    rw [E₁.symm_apply_apply, hη_h z]
  rw [h2, hc1, Complex.ofReal_one, one_mul] at h1
  let h₂z' : horizStripOpen (Ioo a₁ b₁) isOpen_Ioo :=
    ⟨(h₂ z : ℂ), by rw [ha_eq, hb_eq]; exact (h₂ z).2⟩
  have hE_eq : E₁ h₂z' = E₁ (h₁ z) := UpperHalfPlane.ext <| by
    calc (E₁ h₂z' : ℂ)
        = Complex.exp (↑(Real.pi / (b₁ - a₁)) * ((h₂ z : ℂ) - (a₁ : ℂ) * I)) :=
          horizStripIooEquivUpperHalfPlane_apply hab₁ h₂z'
      _ = Complex.exp (↑(Real.pi / (b₂ - a₂)) * ((h₂ z : ℂ) - (a₂ : ℂ) * I)) := by
          rw [ha_eq, hb_eq]
      _ = (E₂ (h₂ z) : ℂ) := (horizStripIooEquivUpperHalfPlane_apply hab₂ (h₂ z)).symm
      _ = (E₁ (h₁ z) : ℂ) := h1
  exact (congrArg (fun x : horizStripOpen (Ioo a₁ b₁) isOpen_Ioo ↦ (x : ℂ))
    (E₁.injective hE_eq)).symm

/-- Existence of a normalized canonical model `(S_{(a, b)}, h, z + 1)` with `a < 0 < b` and
`h(0) = 0` for any hyperbolic univalent self-map `φ`. -/
theorem exists_normalized_model_horizStrip_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) :
    ∃ (p : ℝ × ℝ) (h : unitDisc → horizStripOpen (Ioo p.1 p.2) isOpen_Ioo),
      p.1 < 0 ∧ 0 < p.2 ∧
      p.2 - p.1 = Real.pi / |Real.log (HolSelfMap.multiplier φ.toHolMap).re| ∧
      IsHolomorphicModel φ (horizStripOpen (Ioo p.1 p.2) isOpen_Ioo) h
        (horizStripShift (Ioo p.1 p.2) isOpen_Ioo 1) ∧
      (h ⟨0, zero_mem_unitDisc⟩ : ℂ) = 0 := by
  obtain ⟨hre0, _, _, hmult_eq⟩ := HolSelfMap.multiplier_spec_of_isNonElliptic hφ.1
  set lam := (HolSelfMap.multiplier φ.toHolMap).re
  obtain ⟨a₀, b₀, h₀, hab₀, hwid₀, hM₀⟩ :=
    (isHyperbolic_iff_exists_model_horizStrip hre0 hφ.2).mp ⟨hφ, hmult_eq⟩
  let w₀ : ℂ := (h₀ ⟨0, zero_mem_unitDisc⟩ : ℂ)
  let a := a₀ - w₀.im
  let b := b₀ - w₀.im
  have hab : a < b := by linarith
  have hw₀_im : w₀.im ∈ Ioo a₀ b₀ := (h₀ ⟨0, zero_mem_unitDisc⟩).2
  have ha0 : a < 0 := sub_neg.mpr hw₀_im.1
  have hb0 : 0 < b := sub_pos.mpr hw₀_im.2
  let e : horizStripOpen (Ioo a₀ b₀) isOpen_Ioo ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      horizStripOpen (Ioo a b) isOpen_Ioo :=
    opensBiholomorph (f := fun w ↦ w - w₀) (g := fun w ↦ w + w₀)
      (differentiableOn_id.sub (differentiableOn_const _))
      (differentiableOn_id.add (differentiableOn_const _))
      (fun w hw ↦ by
        change (w - w₀).im ∈ Ioo a b
        rw [sub_im]
        exact ⟨sub_lt_sub_right hw.1 _, sub_lt_sub_right hw.2 _⟩)
      (fun w hw ↦ by
        change (w + w₀).im ∈ Ioo a₀ b₀
        rw [add_im]
        exact ⟨by linarith [hw.1], by linarith [hw.2]⟩)
      (fun w _ ↦ sub_add_cancel w w₀) (fun w _ ↦ add_sub_cancel_right w w₀)
  have hα_eq : (e.symm.trans (horizStripShift (Ioo a₀ b₀) isOpen_Ioo 1)).trans e =
      horizStripShift (Ioo a b) isOpen_Ioo 1 := by
    ext w
    change (w.1 + w₀ + 1) - w₀ = w.1 + 1
    ring
  refine ⟨(a, b), e ∘ h₀, ha0, hb0, by linarith, hα_eq ▸ hM₀.transfer e, ?_⟩
  change w₀ - w₀ = 0
  exact sub_self w₀

/-- **Case 4 exclusivity in Remark `\label{RM_normalization}`**: a hyperbolic/parabolic self-map
cannot simultaneously admit `(S_{(0, ∞)}, h₁, z + 1)` and `(S_{(-∞, 0)}, h₂, z + 1)` models. -/
lemma not_both_model_upper_and_lower_halfPlane {φ : UnivalentSelfMap unitDisc}
    {h₁ : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi}
    (hM₁ : IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h₁
      (horizStripShift (Ioi 0) isOpen_Ioi 1))
    {h₂ : unitDisc → horizStripOpen (Iio (0 : ℝ)) isOpen_Iio}
    (hM₂ : IsHolomorphicModel φ (horizStripOpen (Iio (0 : ℝ)) isOpen_Iio) h₂
      (horizStripShift (Iio 0) isOpen_Iio 1)) :
    False := by
  obtain ⟨η, ⟨_, hη_shift, _⟩, _⟩ := hM₁.holomorphicModel_unique hM₂
  let E₁ := horizStripIoiZeroEquivUpperHalfPlane
  let E₂ := horizStripIioZeroEquivUpperHalfPlane
  let η_uhp : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ := (E₁.symm.trans η).trans E₂
  refine not_biholomorph_upperHalfPlane_intertwine_shift_neg η_uhp fun u ↦ ?_
  let w : horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi := E₁.symm u
  have hw_eq : (⟨u.1 + 1, by simpa using u.im_pos⟩ : ℍ) =
      E₁ (horizStripShift (Ioi 0) isOpen_Ioi 1 w) := UpperHalfPlane.ext <| by
    rw [horizStripIoiZeroEquivUpperHalfPlane_apply, horizStripShift_apply, Complex.ofReal_one]
    dsimp only [w]
    rw [horizStripIoiZeroEquivUpperHalfPlane_symm_apply]
  change (E₂ (η (E₁.symm ⟨u.1 + 1, _⟩)) : ℂ) = (E₂ (η w) : ℂ) - 1
  rw [hw_eq, E₁.symm_apply_apply, ← hη_shift w, horizStripIioZeroEquivUpperHalfPlane_apply,
    horizStripShift_apply, Complex.ofReal_one, horizStripIioZeroEquivUpperHalfPlane_apply]
  ring

/-- Uniqueness in **Case 4 (upper half-plane)** of Remark `\label{RM_normalization}`. -/
lemma eq_of_normalized_model_upperHalfPlane {φ : UnivalentSelfMap unitDisc}
    {h₁ h₂ : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi}
    (hM₁ : IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h₁
      (horizStripShift (Ioi 0) isOpen_Ioi 1))
    (h0₁ : (h₁ ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0)
    (hM₂ : IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h₂
      (horizStripShift (Ioi 0) isOpen_Ioi 1))
    (h0₂ : (h₂ ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0) :
    h₁ = h₂ := by
  obtain ⟨η, ⟨hη_h, hη_shift, _⟩, _⟩ := hM₁.holomorphicModel_unique hM₂
  let E := horizStripIoiZeroEquivUpperHalfPlane
  let η_uhp : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ := (E.symm.trans η).trans E
  obtain ⟨r, hr⟩ := psl2R_comm_shift_eq η_uhp fun u ↦ by
    let w : horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi := E.symm u
    have hw_eq : (⟨u.1 + 1, by simpa using u.im_pos⟩ : ℍ) =
        E (horizStripShift (Ioi 0) isOpen_Ioi 1 w) := UpperHalfPlane.ext <| by
      rw [horizStripIoiZeroEquivUpperHalfPlane_apply, horizStripShift_apply, Complex.ofReal_one]
      dsimp only [w]
      rw [horizStripIoiZeroEquivUpperHalfPlane_symm_apply]
    change (E (η (E.symm ⟨u.1 + 1, _⟩)) : ℂ) = (E (η w) : ℂ) + 1
    rw [hw_eq, E.symm_apply_apply, ← hη_shift w, horizStripIoiZeroEquivUpperHalfPlane_apply,
      horizStripShift_apply, Complex.ofReal_one, horizStripIoiZeroEquivUpperHalfPlane_apply]
  have hre_r : r = 0 := by
    have h1 := congrArg Complex.re (hr (E (h₁ ⟨0, zero_mem_unitDisc⟩)))
    have h2 : (η_uhp (E (h₁ ⟨0, zero_mem_unitDisc⟩)) : ℂ) = (h₂ ⟨0, zero_mem_unitDisc⟩ : ℂ) := by
      change (E (η (E.symm (E (h₁ ⟨0, zero_mem_unitDisc⟩)))) : ℂ) = _
      rw [E.symm_apply_apply, hη_h ⟨0, zero_mem_unitDisc⟩,
        horizStripIoiZeroEquivUpperHalfPlane_apply]
    rw [h2, h0₂, horizStripIoiZeroEquivUpperHalfPlane_apply, Complex.add_re, h0₁, Complex.ofReal_re,
      zero_add] at h1
    exact h1.symm
  funext z
  apply Subtype.ext
  have h1 := hr (E (h₁ z))
  have h2 : (η_uhp (E (h₁ z)) : ℂ) = (h₂ z : ℂ) := by
    change (E (η (E.symm (E (h₁ z)))) : ℂ) = _
    rw [E.symm_apply_apply, hη_h z, horizStripIoiZeroEquivUpperHalfPlane_apply]
  rw [h2, hre_r, Complex.ofReal_zero, add_zero, horizStripIoiZeroEquivUpperHalfPlane_apply] at h1
  exact h1.symm

/-- Uniqueness in **Case 4 (lower half-plane)** of Remark `\label{RM_normalization}`. -/
lemma eq_of_normalized_model_lowerHalfPlane {φ : UnivalentSelfMap unitDisc}
    {h₁ h₂ : unitDisc → horizStripOpen (Iio (0 : ℝ)) isOpen_Iio}
    (hM₁ : IsHolomorphicModel φ (horizStripOpen (Iio (0 : ℝ)) isOpen_Iio) h₁
      (horizStripShift (Iio 0) isOpen_Iio 1))
    (h0₁ : (h₁ ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0)
    (hM₂ : IsHolomorphicModel φ (horizStripOpen (Iio (0 : ℝ)) isOpen_Iio) h₂
      (horizStripShift (Iio 0) isOpen_Iio 1))
    (h0₂ : (h₂ ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0) :
    h₁ = h₂ := by
  obtain ⟨η, ⟨hη_h, hη_shift, _⟩, _⟩ := hM₁.holomorphicModel_unique hM₂
  let E := horizStripIioZeroEquivUpperHalfPlane
  let η_uhp : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ := (E.symm.trans η).trans E
  have hshift_neg : ∀ u : ℍ,
      (η_uhp ⟨u.1 + 1, by simpa using u.im_pos⟩ : ℂ) = (η_uhp u : ℂ) + 1 := by
    intro u
    have hη_neg : ∀ x : horizStripOpen (Iio (0 : ℝ)) isOpen_Iio,
        (η ((horizStripShift (Iio 0) isOpen_Iio 1).symm x) : ℂ) = (η x : ℂ) - 1 := fun x ↦ by
      have h0 := congrArg (fun y : horizStripOpen (Iio (0 : ℝ)) isOpen_Iio ↦ (y : ℂ))
        (hη_shift ((horizStripShift (Iio 0) isOpen_Iio 1).symm x))
      rw [(horizStripShift (Iio 0) isOpen_Iio 1).apply_symm_apply, horizStripShift_apply,
        Complex.ofReal_one] at h0
      linear_combination h0
    have hw_symm : (horizStripShift (Iio 0) isOpen_Iio 1).symm (E.symm u) =
        E.symm ⟨u.1 + 1, by simpa using u.im_pos⟩ := Subtype.ext <| by
      rw [horizStripShift_symm_apply, Complex.ofReal_one,
        horizStripIioZeroEquivUpperHalfPlane_symm_apply,
        horizStripIioZeroEquivUpperHalfPlane_symm_apply]
      ring
    have h1 := hη_neg (E.symm u)
    rw [hw_symm] at h1
    change -((η (E.symm ⟨u.1 + 1, _⟩) : ℂ)) = -((η (E.symm u) : ℂ)) + 1
    rw [h1]
    ring
  obtain ⟨r, hr⟩ := psl2R_comm_shift_eq η_uhp hshift_neg
  have hre_r : r = 0 := by
    have h1 := congrArg Complex.re (hr (E (h₁ ⟨0, zero_mem_unitDisc⟩)))
    have h2 : (η_uhp (E (h₁ ⟨0, zero_mem_unitDisc⟩)) : ℂ) = -(h₂ ⟨0, zero_mem_unitDisc⟩ : ℂ) := by
      change (E (η (E.symm (E (h₁ ⟨0, zero_mem_unitDisc⟩)))) : ℂ) = _
      rw [E.symm_apply_apply, hη_h ⟨0, zero_mem_unitDisc⟩,
        horizStripIioZeroEquivUpperHalfPlane_apply]
    rw [h2, Complex.neg_re, h0₂, neg_zero, horizStripIioZeroEquivUpperHalfPlane_apply,
      Complex.add_re, Complex.neg_re, h0₁, neg_zero, Complex.ofReal_re, zero_add] at h1
    exact h1.symm
  funext z
  apply Subtype.ext
  have h1 := hr (E (h₁ z))
  have h2 : (η_uhp (E (h₁ z)) : ℂ) = -(h₂ z : ℂ) := by
    change (E (η (E.symm (E (h₁ z)))) : ℂ) = _
    rw [E.symm_apply_apply, hη_h z, horizStripIioZeroEquivUpperHalfPlane_apply]
  rw [h2, hre_r, Complex.ofReal_zero, add_zero, horizStripIioZeroEquivUpperHalfPlane_apply] at h1
  exact neg_inj.mp h1.symm

/-- Existence of a normalized half-plane canonical model `(±ℍ, h, z + 1)` with `Re h(0) = 0` for
any parabolic self-map of positive hyperbolic step. -/
theorem exists_normalized_model_halfPlane_of_isParabolic_posStep
    {φ : UnivalentSelfMap unitDisc}
    (hpar : HolSelfMap.IsParabolic φ.toHolMap)
    (hphs : HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap) :
    (∃ h : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi,
      IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h
        (horizStripShift (Ioi 0) isOpen_Ioi 1) ∧
      (h ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0) ∨
    (∃ h : unitDisc → horizStripOpen (Iio (0 : ℝ)) isOpen_Iio,
      IsHolomorphicModel φ (horizStripOpen (Iio (0 : ℝ)) isOpen_Iio) h
        (horizStripShift (Iio 0) isOpen_Iio 1) ∧
      (h ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0) := by
  obtain ⟨I, hIo, hIc, hInu, hunb, h₀, hM₀⟩ :=
    isParabolic_posStep_iff_exists_model_halfPlane.mp ⟨hpar, hphs⟩
  have hIne : I.Nonempty := ⟨(h₀ ⟨0, zero_mem_unitDisc⟩).1.im, (h₀ ⟨0, zero_mem_unitDisc⟩).2⟩
  rcases isOpen_ordConnected_unbounded_ne_univ_eq hIo hIc hIne hInu hunb with
    ⟨a, rfl⟩ | ⟨b, rfl⟩
  · let w₀ : ℂ := ((h₀ ⟨0, zero_mem_unitDisc⟩ : ℂ).re : ℂ) + (a : ℂ) * I
    let e : horizStripOpen (Ioi a) isOpen_Ioi ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
        horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi :=
      opensBiholomorph (f := fun w ↦ w - w₀) (g := fun w ↦ w + w₀)
        (differentiableOn_id.sub (differentiableOn_const _))
        (differentiableOn_id.add (differentiableOn_const _))
        (fun w hw ↦ by change 0 < (w - w₀).im; simpa [w₀] using sub_pos.mpr hw)
        (fun w hw ↦ by change a < (w + w₀).im; simpa [w₀] using lt_add_of_pos_left a hw)
        (fun w _ ↦ sub_add_cancel w w₀) (fun w _ ↦ add_sub_cancel_right w w₀)
    have hα : (e.symm.trans (horizStripShift (Ioi a) isOpen_Ioi 1)).trans e =
        horizStripShift (Ioi 0) isOpen_Ioi 1 := by
      ext w; change (w.1 + w₀ + 1) - w₀ = w.1 + 1; ring
    refine Or.inl ⟨e ∘ h₀, hα ▸ hM₀.transfer e, ?_⟩
    change ((h₀ ⟨0, zero_mem_unitDisc⟩ : ℂ) - w₀).re = 0
    simp [w₀]
  · let w₀ : ℂ := ((h₀ ⟨0, zero_mem_unitDisc⟩ : ℂ).re : ℂ) + (b : ℂ) * I
    let e : horizStripOpen (Iio b) isOpen_Iio ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
        horizStripOpen (Iio (0 : ℝ)) isOpen_Iio :=
      opensBiholomorph (f := fun w ↦ w - w₀) (g := fun w ↦ w + w₀)
        (differentiableOn_id.sub (differentiableOn_const _))
        (differentiableOn_id.add (differentiableOn_const _))
        (fun w hw ↦ by change (w - w₀).im < 0; simpa [w₀] using sub_neg.mpr hw)
        (fun w hw ↦ by change (w + w₀).im < b; simpa [w₀] using add_lt_of_neg_right b hw)
        (fun w _ ↦ sub_add_cancel w w₀) (fun w _ ↦ add_sub_cancel_right w w₀)
    have hα : (e.symm.trans (horizStripShift (Iio b) isOpen_Iio 1)).trans e =
        horizStripShift (Iio 0) isOpen_Iio 1 := by
      ext w; change (w.1 + w₀ + 1) - w₀ = w.1 + 1; ring
    refine Or.inr ⟨e ∘ h₀, hα ▸ hM₀.transfer e, ?_⟩
    change ((h₀ ⟨0, zero_mem_unitDisc⟩ : ℂ) - w₀).re = 0
    simp [w₀]

/-- **Case 5 of Remark `\label{RM_normalization}`**: a parabolic self-map of zero hyperbolic step
admits a unique holomorphic model `(ℂ, h, z ↦ z + 1)` normalized by `h(0) = 0`. -/
theorem existsUnique_normalized_model_complex_of_isParabolic_zeroStep
    {φ : UnivalentSelfMap unitDisc}
    (hpar : HolSelfMap.IsParabolic φ.toHolMap)
    (hzs : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) :
    ∃! h : unitDisc → ℂ,
      IsHolomorphicModel φ ℂ h (complexShiftBiholomorph 1) ∧ h ⟨0, zero_mem_unitDisc⟩ = 0 := by
  obtain ⟨h₀, hM₀⟩ := isParabolic_zeroStep_iff_exists_model_complex.mp ⟨hpar, hzs⟩
  let e := complexShiftBiholomorph (-h₀ ⟨0, zero_mem_unitDisc⟩)
  have hα : (e.symm.trans (complexShiftBiholomorph 1)).trans e = complexShiftBiholomorph 1 := by
    ext w
    have hs : e.symm w = w + h₀ ⟨0, zero_mem_unitDisc⟩ := e.symm_apply_eq.mpr <| by
      change w = e (w + h₀ ⟨0, zero_mem_unitDisc⟩)
      rw [complexShiftBiholomorph_apply]; ring
    simp only [Diffeomorph.coe_trans, Function.comp_apply, complexShiftBiholomorph_apply]
    rw [hs]
    dsimp only [e]
    rw [complexShiftBiholomorph_apply]
    ring
  let h : unitDisc → ℂ := e ∘ h₀
  have hM_h : IsHolomorphicModel φ ℂ h (complexShiftBiholomorph 1) := hα ▸ hM₀.transfer e
  have h0_h : h ⟨0, zero_mem_unitDisc⟩ = 0 := by
    dsimp only [h]
    simp [e, complexShiftBiholomorph_apply]
  refine ⟨h, ⟨hM_h, h0_h⟩, fun h' ⟨hM', h0'⟩ ↦ ?_⟩
  obtain ⟨η, ⟨hη_h, hη_shift, _⟩, _⟩ := hM_h.holomorphicModel_unique hM'
  have hη_diff : Differentiable ℂ (η : ℂ → ℂ) := (mdifferentiable_biholomorph η).differentiable
  obtain ⟨a, b, _, hη_eq⟩ := (hη_diff.injective_iff_exists_eq_mul_add).mp η.injective
  have hb0 : b = 0 := by
    have h0 := hη_h ⟨0, zero_mem_unitDisc⟩
    rw [h0_h, h0', hη_eq 0, mul_zero, zero_add] at h0
    exact h0
  have ha1 : a = 1 := by
    have h1 := hη_shift 0
    rw [complexShiftBiholomorph_apply, complexShiftBiholomorph_apply, zero_add, hη_eq 1, hη_eq 0,
      hb0] at h1
    linear_combination -h1
  funext z
  rw [← hη_h z, hη_eq (h z), ha1, hb0, one_mul, add_zero]

end Normalization

end Papers.arxiv_2311_04134

end
