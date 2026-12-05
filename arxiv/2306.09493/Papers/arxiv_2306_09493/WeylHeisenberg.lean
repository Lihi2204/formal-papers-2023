module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Divya Jindal, Jyoti, and Lalit Kumar Vashisht, "Sums of Frames from the Weyl--Heisenberg Group
and Applications to Frame Algorithm", arXiv:2306.09493 (v1), https://arxiv.org/abs/2306.09493
(also published in Advances in Pure and Applied Mathematics, 2026, DOI:
10.21494/ISTE.OP.2026.1441). Original paper copyright (c) 2023 the authors, licensed under CC BY
4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2306_09493/README.md. -/

public import PaperLib.Analysis.Gabor.Basic
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.Analysis.InnerProductSpace.FrameAlgorithm

/-!
# The Weyl--Heisenberg Group, its Unitary Representation, and Discrete Frames

Section 2 (`\label{sec2}` and Section 2.1) and the dual-frame definition (`\label{dualw}`) of
Divya Jindal, Jyoti, and Lalit Kumar Vashisht, *Sums of Frames from the Weyl--Heisenberg Group and
Applications to Frame Algorithm*, `arXiv:2306.09493v1`.

## Main declarations

- **Weyl--Heisenberg group** (`WeylHeisenberg`): `WeylHeisenbergGroup`,
  `WeylHeisenbergGroup.psi`, `WeylHeisenbergGroup.mul_eq_psi`,
  `WeylHeisenbergGroup.commutatorElement_eq`, `WeylHeisenbergGroup.mulEquivTauCeti`.
- **Unitary representation** (`WeylHeisenberg`): `weylRepFun`, `weylRepₗᵢ`, `weylRep`,
  `weylRepₗᵢ_apply_eq_smul_timeFreqShiftLp`, `coeFn_weylRepₗᵢ`, `coeFn_weylRepₗᵢ_toLp`,
  `weylRepₗᵢ_noncomm`, `weylRepₗᵢ_nontrivial`, `weylRep_noncomm`, `weylRep_nontrivial`.
- **Discrete Weyl--Heisenberg frames and Gabor equivalence** (`WeylHeisenberg`):
  `weylDiscreteElt`, `weylDiscreteSet`, `whAtom`, `whAtom_eq_smul_timeFreqShiftLp`,
  `whAtom_eq_smul_gaborSystemLp`, `coeFn_whAtom`, `coeFn_whAtom_toLp`, `whFamily`,
  `isHilbertFrame_whAtom_iff_gabor`, `isHilbertFrame_whAtom_iff_gabor_neg`,
  `isHilbertFrame_whAtom_iff_gabor_abs`, `isHilbertFrame_whFamily_one_iff_whAtom`,
  `isHilbertFrame_whFamily_iff`, together with positive and negative non-vacuity witnesses.
- **Dual frames (`\label{dualw}`)** (`WeylHeisenberg`): `IsDualFrame`, `isDualFrame_def`,
  `isDualFrame_iff`, `IsDualFrame.exists_isHilbertFrame_left`,
  `IsDualFrame.exists_isHilbertFrame_right`, `IsDualFrame.hasSum_right`, `IsDualFrame.symm`,
  `isDualFrame_comm`, `IsDualFrame.hasSum_left`, `isDualFrame_of_hasBounds_and_hasSum_or`.

## Source correspondence

From `LKVashisht.tex` (`\label{sec2}`):
- Section 2.1 (`\mathcal{W} = \mathbb{R}^2 \rtimes_\psi \mathbb{R}`): `WeylHeisenbergGroup`,
  `WeylHeisenbergGroup.psi`, `WeylHeisenbergGroup.mulEquivTauCeti`.
- Unitary representation `\sigma^{P, Q}`: `weylRepFun`, `weylRepₗᵢ`, `weylRep`.
- Discrete subset `\mathcal{W}_{q_0^{(l)}, p_0^{(l)}}` and multi-generator family
  `\{\phi_{m,n,l}^{P,Q}\}`: `weylDiscreteElt`, `weylDiscreteSet`, `whAtom`, `whFamily`,
  `isHilbertFrame_whAtom_iff_gabor`, `isHilbertFrame_whAtom_iff_gabor_abs`,
  `isHilbertFrame_whFamily_iff`.
- Dual frames (Section 1 & `\label{dualw}`): `IsDualFrame`, `isDualFrame_comm`,
  `isDualFrame_of_hasBounds_and_hasSum_or`.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate commutatorElement

namespace Papers.arxiv_2306_09493

namespace WeylHeisenberg

/-! ### The Weyl--Heisenberg group `ℝ² ⋊_ψ ℝ` -/

/-- Elements of the Weyl--Heisenberg group `ℝ² ⋊_ψ ℝ`, parametrized by `((x₁, x₂), lam)`. -/
@[ext]
structure WeylHeisenbergGroup where
  /-- First planar coordinate `x₁ ∈ ℝ`. -/
  x₁ : ℝ
  /-- Second planar coordinate `x₂ ∈ ℝ`. -/
  x₂ : ℝ
  /-- Semidirect-action coordinate `λ ∈ ℝ`. -/
  lam : ℝ

namespace WeylHeisenbergGroup

/-- Additive automorphism `ψ_λ (x₁, x₂) = (x₁ + λ x₂, x₂)` of `ℝ × ℝ` defining the outer
semidirect product `ℝ² ⋊_ψ ℝ`. -/
def psi (lam : ℝ) : (ℝ × ℝ) ≃+ (ℝ × ℝ) where
  toFun p := (p.1 + lam * p.2, p.2)
  invFun p := (p.1 - lam * p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by
    ext
    · simp; ring
    · simp

/-- Definitional equation for `WeylHeisenbergGroup.psi`. -/
theorem psi_def (lam : ℝ) :
    (psi lam : ℝ × ℝ → ℝ × ℝ) = fun p ↦ (p.1 + lam * p.2, p.2) := by rfl

@[simp, grind =]
theorem psi_apply (lam : ℝ) (p : ℝ × ℝ) : psi lam p = (p.1 + lam * p.2, p.2) := by rfl

@[simp, grind =]
theorem psi_symm_apply (lam : ℝ) (p : ℝ × ℝ) :
    (psi lam).symm p = (p.1 - lam * p.2, p.2) := by rfl

@[simp]
theorem psi_zero : psi 0 = AddEquiv.refl (ℝ × ℝ) := by
  ext p <;> simp

/-- Action composition law `ψ_{λ + μ} = ψ_λ ∘ ψ_μ`. -/
theorem psi_add (lam μ : ℝ) (p : ℝ × ℝ) : psi (lam + μ) p = psi lam (psi μ p) := by
  ext
  · simp; ring
  · simp

/-- Semidirect-product multiplication `((x₁, x₂), λ) * ((y₁, y₂), μ)` on `WeylHeisenbergGroup`. -/
instance : Mul WeylHeisenbergGroup :=
  ⟨fun g h ↦ ⟨g.x₁ + h.x₁ + g.lam * h.x₂, g.x₂ + h.x₂, g.lam + h.lam⟩⟩

/-- Identity element `((0, 0), 0)` of `WeylHeisenbergGroup`. -/
instance : One WeylHeisenbergGroup := ⟨⟨0, 0, 0⟩⟩

/-- Group inversion `((x₁, x₂), λ)⁻¹ = ((-x₁ + λ x₂, -x₂), -λ)` on `WeylHeisenbergGroup`. -/
instance : Inv WeylHeisenbergGroup :=
  ⟨fun g ↦ ⟨-g.x₁ + g.lam * g.x₂, -g.x₂, -g.lam⟩⟩

@[simp, grind =]
theorem mul_x₁ (g h : WeylHeisenbergGroup) :
    (g * h).x₁ = g.x₁ + h.x₁ + g.lam * h.x₂ := rfl

@[simp, grind =]
theorem mul_x₂ (g h : WeylHeisenbergGroup) : (g * h).x₂ = g.x₂ + h.x₂ := rfl

@[simp, grind =]
theorem mul_lam (g h : WeylHeisenbergGroup) : (g * h).lam = g.lam + h.lam := rfl

@[simp, grind =]
theorem one_x₁ : (1 : WeylHeisenbergGroup).x₁ = 0 := rfl

@[simp, grind =]
theorem one_x₂ : (1 : WeylHeisenbergGroup).x₂ = 0 := rfl

@[simp, grind =]
theorem one_lam : (1 : WeylHeisenbergGroup).lam = 0 := rfl

@[simp, grind =]
theorem inv_x₁ (g : WeylHeisenbergGroup) : g⁻¹.x₁ = -g.x₁ + g.lam * g.x₂ := rfl

@[simp, grind =]
theorem inv_x₂ (g : WeylHeisenbergGroup) : g⁻¹.x₂ = -g.x₂ := rfl

@[simp, grind =]
theorem inv_lam (g : WeylHeisenbergGroup) : g⁻¹.lam = -g.lam := rfl

/-- Group structure on `WeylHeisenbergGroup` (`ℝ² ⋊_ψ ℝ`). -/
instance : Group WeylHeisenbergGroup where
  mul_assoc g h k := by ext <;> simp <;> ring
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by ext <;> simp

/-- Semidirect-product law for the `ℝ²`-coordinates:
`((x₁, x₂), λ) * ((y₁, y₂), μ) = (ψ_λ(y₁, y₂) + (x₁, x₂), λ + μ)`. -/
theorem mul_eq_psi (g h : WeylHeisenbergGroup) :
    ((g * h).x₁, (g * h).x₂) = psi g.lam (h.x₁, h.x₂) + (g.x₁, g.x₂) := by
  ext
  · simp; ring
  · simp [add_comm]

/-- Commutator formula in `WeylHeisenbergGroup`: `⁅g, h⁆ = (g.lam * h.x₂ - h.lam * g.x₂, 0, 0)`. -/
theorem commutatorElement_eq (g h : WeylHeisenbergGroup) :
    ⁅g, h⁆ = ⟨g.lam * h.x₂ - h.lam * g.x₂, 0, 0⟩ := by
  ext <;> simp [commutatorElement_def]
  ring

/-- Explicit group isomorphism `WeylHeisenbergGroup ≃* TauCeti.HeisenbergGroup ℝ` sending
`((x₁, x₂), λ) ↦ (λ, x₂, x₁)`. -/
def mulEquivTauCeti : WeylHeisenbergGroup ≃* TauCeti.HeisenbergGroup ℝ where
  toFun g := ⟨g.lam, g.x₂, g.x₁⟩
  invFun h := ⟨h.z, h.y, h.x⟩
  left_inv g := by cases g; rfl
  right_inv h := by cases h; rfl
  map_mul' g k := by ext <;> simp

@[simp, grind =]
theorem mulEquivTauCeti_apply (g : WeylHeisenbergGroup) :
    mulEquivTauCeti g = ⟨g.lam, g.x₂, g.x₁⟩ := by rfl

@[simp, grind =]
theorem mulEquivTauCeti_symm_apply (h : TauCeti.HeisenbergGroup ℝ) :
    mulEquivTauCeti.symm h = ⟨h.z, h.y, h.x⟩ := by rfl

end WeylHeisenbergGroup

/-! ### Unitary representation `σ^{P, Q}` on `L²(ℝ, ℂ)` -/

/-- Pointwise Schrödinger/Weyl--Heisenberg action
`f ↦ (x ↦ exp (i * (P * (g.x₁ + x * g.x₂) + Q * g.x₂)) * f (g.lam + x))`. -/
def weylRepFun (P Q : ℝ) (g : WeylHeisenbergGroup) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (P * (g.x₁ + x * g.x₂) + Q * g.x₂)) * f (g.lam + x)

/-- Definitional equation for `WeylHeisenberg.weylRepFun`. -/
theorem weylRepFun_def (P Q : ℝ) (g : WeylHeisenbergGroup) (f : ℝ → ℂ) :
    weylRepFun P Q g f = fun x : ℝ ↦
      Complex.exp (Complex.I * (P * (g.x₁ + x * g.x₂) + Q * g.x₂)) * f (g.lam + x) := by rfl

@[simp, grind =]
theorem weylRepFun_apply (P Q : ℝ) (g : WeylHeisenbergGroup) (f : ℝ → ℂ) (x : ℝ) :
    weylRepFun P Q g f x =
      Complex.exp (Complex.I * (P * (g.x₁ + x * g.x₂) + Q * g.x₂)) * f (g.lam + x) := by rfl

private def unitSmulLinearIsometryEquiv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (c : ℂ) (hc : ‖c‖ = 1) : H ≃ₗᵢ[ℂ] H where
  toFun x := c • x
  invFun x := c⁻¹ • x
  left_inv x := by
    dsimp only
    have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
    rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
  right_inv x := by
    dsimp only
    have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
    rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
  map_add' := smul_add c
  map_smul' a x := by simp [smul_comm c a x]
  norm_map' x := by change ‖c • x‖ = ‖x‖; rw [norm_smul, hc, one_mul]

private def weylRepEquiv (P Q : ℝ) (g : WeylHeisenbergGroup) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (Gabor.timeFreqShiftLp (-g.lam) (P * g.x₂ / (2 * Real.pi))).trans
    (unitSmulLinearIsometryEquiv
      (Complex.exp (Complex.I * ((P * g.x₁ + Q * g.x₂ : ℝ) : ℂ)))
      (Complex.norm_exp_I_mul_ofReal (P * g.x₁ + Q * g.x₂)))

private lemma weylRepEquiv_apply (P Q : ℝ) (g : WeylHeisenbergGroup)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    weylRepEquiv P Q g f =
      Complex.exp (Complex.I * (P * g.x₁ + Q * g.x₂)) •
        Gabor.timeFreqShiftLp (-g.lam) (P * g.x₂ / (2 * Real.pi)) f := by
  simp only [weylRepEquiv, LinearIsometryEquiv.trans_apply]
  dsimp only [unitSmulLinearIsometryEquiv]
  push_cast
  rfl

private lemma coeFn_weylRepEquiv (P Q : ℝ) (g : WeylHeisenbergGroup)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(weylRepEquiv P Q g f) : ℝ → ℂ) =ᵐ[volume] weylRepFun P Q g f := by
  rw [weylRepEquiv_apply]
  filter_upwards [Lp.coeFn_smul (Complex.exp (Complex.I * (P * g.x₁ + Q * g.x₂)))
      (Gabor.timeFreqShiftLp (-g.lam) (P * g.x₂ / (2 * Real.pi)) f),
    Gabor.coeFn_timeFreqShiftLp (-g.lam) (P * g.x₂ / (2 * Real.pi)) f] with x hsmul htfs
  simp only [Pi.smul_apply, smul_eq_mul, Gabor.timeFreqShiftFun_apply, sub_neg_eq_add,
    weylRepFun_apply] at hsmul htfs ⊢
  rw [hsmul, htfs, ← mul_assoc, ← Complex.exp_add]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (OfNat.ofNat_ne_zero 2) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  congr 1
  · congr 1
    push_cast
    field_simp [hpi]
    ring
  · rw [add_comm x g.lam]

/-- The Weyl--Heisenberg representation `σ^{P, Q}` valued in linear isometric equivalences of
`L²(ℝ, ℂ)`. -/
def weylRepₗᵢ (P Q : ℝ) :
    WeylHeisenbergGroup →*
      (Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ)) where
  toFun := weylRepEquiv P Q
  map_one' := LinearIsometryEquiv.ext fun f ↦ by
    rw [LinearIsometryEquiv.coe_one, id_eq, weylRepEquiv_apply]
    simp [Gabor.timeFreqShiftLp_apply]
  map_mul' g h := LinearIsometryEquiv.ext fun f ↦ Lp.ext (by
    rw [LinearIsometryEquiv.coe_mul, Function.comp_apply]
    have hqmp := (measurePreserving_add_left (volume : Measure ℝ) g.lam).quasiMeasurePreserving
    filter_upwards [coeFn_weylRepEquiv P Q (g * h) f,
      coeFn_weylRepEquiv P Q g (weylRepEquiv P Q h f),
      hqmp.ae_eq_comp (coeFn_weylRepEquiv P Q h f)] with x hgh hg hh
    simp only [Function.comp_apply, weylRepFun_apply] at hgh hg hh
    rw [hgh, hg, hh, ← mul_assoc, ← Complex.exp_add]
    congr 1
    · congr 1
      simp only [WeylHeisenbergGroup.mul_x₁, WeylHeisenbergGroup.mul_x₂]
      push_cast
      ring
    · simp only [WeylHeisenbergGroup.mul_lam]
      ring_nf)

/-- Decomposition of `weylRepₗᵢ P Q g` as a phase factor times a Gabor time-frequency shift. -/
theorem weylRepₗᵢ_apply_eq_smul_timeFreqShiftLp (P Q : ℝ) (g : WeylHeisenbergGroup)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    weylRepₗᵢ P Q g f =
      Complex.exp (Complex.I * (P * g.x₁ + Q * g.x₂)) •
        Gabor.timeFreqShiftLp (-g.lam) (P * g.x₂ / (2 * Real.pi)) f :=
  weylRepEquiv_apply P Q g f

/-- Almost-everywhere evaluation formula for `WeylHeisenberg.weylRepₗᵢ`. -/
theorem coeFn_weylRepₗᵢ (P Q : ℝ) (g : WeylHeisenbergGroup) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(weylRepₗᵢ P Q g f) : ℝ → ℂ) =ᵐ[volume] weylRepFun P Q g f :=
  coeFn_weylRepEquiv P Q g f

/-- Almost-everywhere evaluation of `weylRepₗᵢ P Q g` on `hf.toLp f`. -/
theorem coeFn_weylRepₗᵢ_toLp (P Q : ℝ) (g : WeylHeisenbergGroup) {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) :
    (⇑(weylRepₗᵢ P Q g (hf.toLp f)) : ℝ → ℂ) =ᵐ[volume] weylRepFun P Q g f := by
  have hqmp := (measurePreserving_add_left (volume : Measure ℝ) g.lam).quasiMeasurePreserving
  filter_upwards [coeFn_weylRepₗᵢ P Q g (hf.toLp f),
    hqmp.ae_eq_comp hf.coeFn_toLp] with x h1 h2
  simp only [Function.comp_apply, weylRepFun_apply] at h1 h2 ⊢
  rw [h1, h2]

/-- The unitary representation `σ^{P, Q} : 𝒲 →* unitary (L²(ℝ, ℂ) →L[ℂ] L²(ℝ, ℂ))`. -/
def weylRep (P Q : ℝ) :
    WeylHeisenbergGroup →*
      unitary (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :=
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp (weylRepₗᵢ P Q)

/-- Definitional equation for `WeylHeisenberg.weylRep`. -/
theorem weylRep_def (P Q : ℝ) :
    weylRep P Q = Unitary.linearIsometryEquiv.symm.toMonoidHom.comp (weylRepₗᵢ P Q) := by rfl

@[simp, grind =]
theorem coe_weylRep_apply (P Q : ℝ) (g : WeylHeisenbergGroup)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ((weylRep P Q g :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) f) =
      weylRepₗᵢ P Q g f := by rfl

private def unitIndicatorLp : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Set.Ico (0 : ℝ) 1) measurableSet_Ico
    (by rw [Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_ne_top) (1 : ℂ)

private lemma unitIndicatorLp_ne_zero : unitIndicatorLp ≠ 0 := by
  intro h
  have hnorm : ‖unitIndicatorLp‖ = 1 := by
    rw [unitIndicatorLp, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simp [Measure.real, Real.volume_Ico]
  rw [h, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Non-commutativity of `weylRepₗᵢ P Q` whenever `P ≠ 0`. -/
theorem weylRepₗᵢ_noncomm {P : ℝ} (hP : P ≠ 0) (Q : ℝ) :
    ∃ g h : WeylHeisenbergGroup,
      weylRepₗᵢ P Q g * weylRepₗᵢ P Q h ≠ weylRepₗᵢ P Q h * weylRepₗᵢ P Q g := by
  let g : WeylHeisenbergGroup := ⟨0, 0, 1⟩
  let h : WeylHeisenbergGroup := ⟨0, Real.pi / P, 0⟩
  refine ⟨g, h, fun hcomm ↦ ?_⟩
  have hmul : g * h = (⟨Real.pi / P, 0, 0⟩ : WeylHeisenbergGroup) * (h * g) := by
    ext <;> simp [g, h]
  have hrep : weylRepₗᵢ P Q (⟨Real.pi / P, 0, 0⟩ : WeylHeisenbergGroup) = 1 := by
    have h1 : weylRepₗᵢ P Q (g * h) = weylRepₗᵢ P Q (h * g) := by
      simpa only [map_mul] using hcomm
    rw [hmul, map_mul] at h1
    exact mul_right_cancel (h1.trans (one_mul _).symm)
  have heval := congrArg
    (fun e : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) ↦
      e unitIndicatorLp) hrep
  rw [LinearIsometryEquiv.coe_one, id_eq, weylRepₗᵢ_apply_eq_smul_timeFreqShiftLp] at heval
  dsimp only at heval
  have hPpi : (P : ℂ) * ((Real.pi / P : ℝ) : ℂ) = Real.pi := by
    norm_cast
    exact mul_div_cancel₀ _ hP
  rw [hPpi, Complex.ofReal_zero, mul_zero, add_zero, neg_zero, mul_zero, zero_div,
    Gabor.timeFreqShiftLp_zero_zero, mul_comm Complex.I, Complex.exp_pi_mul_I,
    neg_one_smul] at heval
  have hzero : (2 : ℂ) • unitIndicatorLp = 0 := by
    rw [two_smul]
    nth_rw 1 [← heval]
    exact neg_add_cancel unitIndicatorLp
  exact unitIndicatorLp_ne_zero ((smul_eq_zero.mp hzero).resolve_left (by norm_num))

/-- Nontriviality of `weylRepₗᵢ P Q` whenever `P ≠ 0`. -/
theorem weylRepₗᵢ_nontrivial {P : ℝ} (hP : P ≠ 0) (Q : ℝ) :
    ∃ g : WeylHeisenbergGroup, weylRepₗᵢ P Q g ≠ 1 := by
  obtain ⟨g, h, hne⟩ := weylRepₗᵢ_noncomm hP Q
  by_cases hg : weylRepₗᵢ P Q g = 1
  · refine ⟨h, fun hh ↦ hne ?_⟩; rw [hg, hh]
  · exact ⟨g, hg⟩

/-- Non-commutativity of the unitary representation `weylRep P Q` whenever `P ≠ 0`. -/
theorem weylRep_noncomm {P : ℝ} (hP : P ≠ 0) (Q : ℝ) :
    ∃ g h : WeylHeisenbergGroup,
      weylRep P Q g * weylRep P Q h ≠ weylRep P Q h * weylRep P Q g := by
  obtain ⟨g, h, hne⟩ := weylRepₗᵢ_noncomm hP Q
  refine ⟨g, h, fun hcomm ↦ hne ?_⟩
  simpa only [weylRep_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply, ← map_mul] using
    congrArg (Unitary.linearIsometryEquiv (H := Lp ℂ 2 (volume : Measure ℝ))) hcomm

/-- Nontriviality of the unitary representation `weylRep P Q` whenever `P ≠ 0`. -/
theorem weylRep_nontrivial {P : ℝ} (hP : P ≠ 0) (Q : ℝ) :
    ∃ g : WeylHeisenbergGroup, weylRep P Q g ≠ 1 := by
  obtain ⟨g, hne⟩ := weylRepₗᵢ_nontrivial hP Q
  refine ⟨g, fun hg ↦ hne ?_⟩
  simpa only [weylRep_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Unitary.linearIsometryEquiv.apply_symm_apply, map_one] using
    congrArg (Unitary.linearIsometryEquiv (H := Lp ℂ 2 (volume : Measure ℝ))) hg

/-! ### Discrete Weyl--Heisenberg subset and multi-generator families -/

/-- Element `((m * n * p₀ * q₀ / 2, m * p₀), n * q₀)` of the discrete lattice subset
`𝒲_{q₀, p₀} ⊂ 𝒲`. -/
def weylDiscreteElt (q₀ p₀ : ℝ) (m n : ℤ) : WeylHeisenbergGroup :=
  ⟨m * n * p₀ * q₀ / 2, m * p₀, n * q₀⟩

/-- Definitional equation for `WeylHeisenberg.weylDiscreteElt`. -/
theorem weylDiscreteElt_def (q₀ p₀ : ℝ) (m n : ℤ) :
    weylDiscreteElt q₀ p₀ m n = ⟨m * n * p₀ * q₀ / 2, m * p₀, n * q₀⟩ := by rfl

@[simp, grind =]
theorem weylDiscreteElt_x₁ (q₀ p₀ : ℝ) (m n : ℤ) :
    (weylDiscreteElt q₀ p₀ m n).x₁ = m * n * p₀ * q₀ / 2 := by rfl

@[simp, grind =]
theorem weylDiscreteElt_x₂ (q₀ p₀ : ℝ) (m n : ℤ) :
    (weylDiscreteElt q₀ p₀ m n).x₂ = m * p₀ := by rfl

@[simp, grind =]
theorem weylDiscreteElt_lam (q₀ p₀ : ℝ) (m n : ℤ) :
    (weylDiscreteElt q₀ p₀ m n).lam = n * q₀ := by rfl

/-- Discrete Weyl--Heisenberg subset `𝒲_{q₀, p₀} ⊂ 𝒲`. -/
def weylDiscreteSet (q₀ p₀ : ℝ) : Set WeylHeisenbergGroup :=
  {g | ∃ m n : ℤ, g = weylDiscreteElt q₀ p₀ m n}

/-- Definitional equation for `WeylHeisenberg.weylDiscreteSet`. -/
theorem weylDiscreteSet_def (q₀ p₀ : ℝ) :
    weylDiscreteSet q₀ p₀ = {g | ∃ m n : ℤ, g = weylDiscreteElt q₀ p₀ m n} := by rfl

@[simp, grind =]
theorem mem_weylDiscreteSet_iff {q₀ p₀ : ℝ} {g : WeylHeisenbergGroup} :
    g ∈ weylDiscreteSet q₀ p₀ ↔ ∃ m n : ℤ, g = weylDiscreteElt q₀ p₀ m n := by rfl

/-- Every `weylDiscreteElt q₀ p₀ m n` belongs to `weylDiscreteSet q₀ p₀`. -/
theorem weylDiscreteElt_mem_weylDiscreteSet (q₀ p₀ : ℝ) (m n : ℤ) :
    weylDiscreteElt q₀ p₀ m n ∈ weylDiscreteSet q₀ p₀ := ⟨m, n, rfl⟩

/-- Single-generator Weyl--Heisenberg frame atom `σ^{P, Q}(weylDiscreteElt q₀ p₀ m n) φ`. -/
def whAtom (P Q q₀ p₀ : ℝ) (φ : Lp ℂ 2 (volume : Measure ℝ)) (m n : ℤ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  weylRepₗᵢ P Q (weylDiscreteElt q₀ p₀ m n) φ

/-- Definitional equation for `WeylHeisenberg.whAtom`. -/
theorem whAtom_def (P Q q₀ p₀ : ℝ) (φ : Lp ℂ 2 (volume : Measure ℝ)) (m n : ℤ) :
    whAtom P Q q₀ p₀ φ m n = weylRepₗᵢ P Q (weylDiscreteElt q₀ p₀ m n) φ := by rfl

/-- Gabor time-frequency-shift expression for `whAtom`. -/
theorem whAtom_eq_smul_timeFreqShiftLp (P Q q₀ p₀ : ℝ) (φ : Lp ℂ 2 (volume : Measure ℝ))
    (m n : ℤ) :
    whAtom P Q q₀ p₀ φ m n =
      Complex.exp (Complex.I * (P * (m * n * p₀ * q₀ / 2) + Q * (m * p₀))) •
        Gabor.timeFreqShiftLp (-(n * q₀)) (P * (m * p₀) / (2 * Real.pi)) φ := by
  rw [whAtom_def, weylRepₗᵢ_apply_eq_smul_timeFreqShiftLp]
  simp

/-- Identification of `whAtom` with a unit-modulus phase multiple of `Gabor.gaborSystemLp`. -/
theorem whAtom_eq_smul_gaborSystemLp (P Q q₀ p₀ : ℝ) (φ : Lp ℂ 2 (volume : Measure ℝ))
    (m n : ℤ) :
    whAtom P Q q₀ p₀ φ m n =
      Complex.exp (Complex.I * (P * (m * n * p₀ * q₀ / 2) + Q * (m * p₀))) •
        Gabor.gaborSystemLp φ q₀ (P * p₀ / (2 * Real.pi)) (-n, m) := by
  rw [whAtom_eq_smul_timeFreqShiftLp, Gabor.gaborSystemLp_apply,
    show -((n : ℝ) * q₀) = q₀ * ((-n : ℤ) : ℝ) by push_cast; ring,
    show P * ((m : ℝ) * p₀) / (2 * Real.pi) = P * p₀ / (2 * Real.pi) * (m : ℝ) by ring]

/-- Almost-everywhere evaluation formula for `WeylHeisenberg.whAtom`. -/
theorem coeFn_whAtom (P Q q₀ p₀ : ℝ) (φ : Lp ℂ 2 (volume : Measure ℝ)) (m n : ℤ) :
    (⇑(whAtom P Q q₀ p₀ φ m n) : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦
      Complex.exp (Complex.I * (P * (m * n * p₀ * q₀ / 2) + Q * (m * p₀))) *
        Complex.exp (Complex.I * (P * x * (m * p₀))) * φ (x + n * q₀) := by
  filter_upwards [coeFn_weylRepₗᵢ P Q (weylDiscreteElt q₀ p₀ m n) φ] with x hx
  rw [whAtom_def, hx, weylRepFun_apply, weylDiscreteElt_x₁, weylDiscreteElt_x₂,
    weylDiscreteElt_lam, add_comm (n * q₀ : ℝ) x]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Almost-everywhere evaluation of `whAtom` on `hφ.toLp φ`. -/
theorem coeFn_whAtom_toLp (P Q q₀ p₀ : ℝ) {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) (m n : ℤ) :
    (⇑(whAtom P Q q₀ p₀ (hφ.toLp φ) m n) : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦
      Complex.exp (Complex.I * (P * (m * n * p₀ * q₀ / 2) + Q * (m * p₀))) *
        Complex.exp (Complex.I * (P * x * (m * p₀))) * φ (x + n * q₀) := by
  filter_upwards [coeFn_weylRepₗᵢ_toLp P Q (weylDiscreteElt q₀ p₀ m n) hφ] with x hx
  rw [whAtom_def, hx, weylRepFun_apply, weylDiscreteElt_x₁, weylDiscreteElt_x₂,
    weylDiscreteElt_lam, add_comm (n * q₀ : ℝ) x]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Multi-generator Weyl--Heisenberg family `{φ_{m,n,l}^{P,Q}}_{l ∈ Fin N, m,n ∈ ℤ}` in
`L²(ℝ, ℂ)`. -/
def whFamily (N : ℕ) (P Q : ℝ) (q₀ p₀ : Fin N → ℝ)
    (φ : Fin N → Lp ℂ 2 (volume : Measure ℝ)) :
    Fin N × ℤ × ℤ → Lp ℂ 2 (volume : Measure ℝ) :=
  fun idx ↦ whAtom P Q (q₀ idx.1) (p₀ idx.1) (φ idx.1) idx.2.1 idx.2.2

/-- Definitional equation for `WeylHeisenberg.whFamily`. -/
theorem whFamily_def (N : ℕ) (P Q : ℝ) (q₀ p₀ : Fin N → ℝ)
    (φ : Fin N → Lp ℂ 2 (volume : Measure ℝ)) :
    whFamily N P Q q₀ p₀ φ =
      fun idx ↦ whAtom P Q (q₀ idx.1) (p₀ idx.1) (φ idx.1) idx.2.1 idx.2.2 := by rfl

@[simp, grind =]
theorem whFamily_apply (N : ℕ) (P Q : ℝ) (q₀ p₀ : Fin N → ℝ)
    (φ : Fin N → Lp ℂ 2 (volume : Measure ℝ)) (idx : Fin N × ℤ × ℤ) :
    whFamily N P Q q₀ p₀ φ idx =
      whAtom P Q (q₀ idx.1) (p₀ idx.1) (φ idx.1) idx.2.1 idx.2.2 := by rfl

private lemma isHilbertFrame_unit_smul_iff {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ι → H} {u : ι → ℂ} (hu : ∀ i, ‖u i‖ = 1) {A B : ℝ} :
    InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ u i • v i) A B ↔
      InnerProductSpace.IsHilbertFrame ℂ v A B := by
  simp only [InnerProductSpace.isHilbertFrame_iff]
  simp_rw [fun (x : H) (i : ι) ↦ show ‖⟪u i • v i, x⟫_ℂ‖ ^ 2 = ‖⟪v i, x⟫_ℂ‖ ^ 2 by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, hu i, one_mul]]

/-- **Gabor equivalence**: `whAtom P Q q₀ p₀ φ` forms an `(A, B)`-Hilbert frame iff the Gabor
system `Gabor.gaborSystemLp φ q₀ (P * p₀ / (2 * π))` forms an `(A, B)`-Hilbert frame. -/
theorem isHilbertFrame_whAtom_iff_gabor (P Q q₀ p₀ : ℝ) (φ : Lp ℂ 2 (volume : Measure ℝ))
    (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ (fun mn : ℤ × ℤ ↦ whAtom P Q q₀ p₀ φ mn.1 mn.2) A B ↔
      InnerProductSpace.IsHilbertFrame ℂ
        (Gabor.gaborSystemLp φ q₀ (P * p₀ / (2 * Real.pi))) A B := by
  let σ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun mn ↦ (-mn.2, mn.1)
      invFun := fun nm ↦ (nm.2, -nm.1)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  let u : ℤ × ℤ → ℂ := fun mn ↦
    Complex.exp (Complex.I * ((P * (mn.1 * mn.2 * p₀ * q₀ / 2) + Q * (mn.1 * p₀) : ℝ) : ℂ))
  have hu : ∀ mn : ℤ × ℤ, ‖u mn‖ = 1 := fun mn ↦
    Complex.norm_exp_I_mul_ofReal (P * (mn.1 * mn.2 * p₀ * q₀ / 2) + Q * (mn.1 * p₀))
  have hmap : (fun mn : ℤ × ℤ ↦ whAtom P Q q₀ p₀ φ mn.1 mn.2) =
      fun mn ↦ u mn • (Gabor.gaborSystemLp φ q₀ (P * p₀ / (2 * Real.pi)) ∘ σ) mn :=
    funext fun ⟨m, n⟩ ↦ by
      simpa [u, σ] using whAtom_eq_smul_gaborSystemLp P Q q₀ p₀ φ m n
  rw [hmap, isHilbertFrame_unit_smul_iff hu, InnerProductSpace.isHilbertFrame_comp_equiv_iff σ]

/-- Gabor equivalence with negated translation parameter `-q₀`. -/
theorem isHilbertFrame_whAtom_iff_gabor_neg (P Q q₀ p₀ : ℝ) (φ : Lp ℂ 2 (volume : Measure ℝ))
    (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ (fun mn : ℤ × ℤ ↦ whAtom P Q q₀ p₀ φ mn.1 mn.2) A B ↔
      InnerProductSpace.IsHilbertFrame ℂ
        (Gabor.gaborSystemLp φ (-q₀) (P * p₀ / (2 * Real.pi))) A B := by
  rw [isHilbertFrame_whAtom_iff_gabor]
  let σ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ)
  have hcomp : Gabor.gaborSystemLp φ (-q₀) (P * p₀ / (2 * Real.pi)) =
      Gabor.gaborSystemLp φ q₀ (P * p₀ / (2 * Real.pi)) ∘ σ :=
    funext fun ⟨n, m⟩ ↦ by simp [σ, Gabor.gaborSystemLp_apply, mul_neg, neg_mul]
  rw [hcomp, InnerProductSpace.isHilbertFrame_comp_equiv_iff σ]

private lemma isHilbertFrame_gaborSystemLp_abs_iff (φ : Lp ℂ 2 (volume : Measure ℝ))
    (α β A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ (Gabor.gaborSystemLp φ α β) A B ↔
      InnerProductSpace.IsHilbertFrame ℂ (Gabor.gaborSystemLp φ |α| |β|) A B := by
  let sα : ℤ ≃ ℤ := if 0 ≤ α then Equiv.refl ℤ else Equiv.neg ℤ
  let sβ : ℤ ≃ ℤ := if 0 ≤ β then Equiv.refl ℤ else Equiv.neg ℤ
  let σ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr sα sβ
  have hcomp : Gabor.gaborSystemLp φ |α| |β| = Gabor.gaborSystemLp φ α β ∘ σ := by
    funext ⟨k, m⟩
    simp only [Function.comp_apply, Gabor.gaborSystemLp_apply, σ, Equiv.prodCongr_apply,
      Prod.map_apply, sα, sβ]
    rcases le_or_gt 0 α with hα | hα <;> rcases le_or_gt 0 β with hβ | hβ
    · simp [hα, hβ, abs_of_nonneg]
    · simp [hα, hβ.not_ge, abs_of_nonneg, abs_of_neg hβ]
    · simp [hα.not_ge, hβ, abs_of_nonneg, abs_of_neg hα]
    · simp [hα.not_ge, hβ.not_ge, abs_of_neg hα, abs_of_neg hβ]
  rw [hcomp, InnerProductSpace.isHilbertFrame_comp_equiv_iff σ]

/-- Gabor equivalence with absolute lattice steps `(|q₀|, |P * p₀ / (2 * π)|)`. -/
theorem isHilbertFrame_whAtom_iff_gabor_abs (P Q q₀ p₀ : ℝ) (φ : Lp ℂ 2 (volume : Measure ℝ))
    (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ (fun mn : ℤ × ℤ ↦ whAtom P Q q₀ p₀ φ mn.1 mn.2) A B ↔
      InnerProductSpace.IsHilbertFrame ℂ
        (Gabor.gaborSystemLp φ |q₀| |P * p₀ / (2 * Real.pi)|) A B :=
  (isHilbertFrame_whAtom_iff_gabor P Q q₀ p₀ φ A B).trans
    (isHilbertFrame_gaborSystemLp_abs_iff φ q₀ (P * p₀ / (2 * Real.pi)) A B)

/-- A single-generator Weyl--Heisenberg family (`N = 1`) forms an `(A, B)`-frame iff its `whAtom`
sequence forms an `(A, B)`-frame. -/
theorem isHilbertFrame_whFamily_one_iff_whAtom (P Q q₀ p₀ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ)) (A B : ℝ) :
    InnerProductSpace.IsHilbertFrame ℂ
        (whFamily 1 P Q (fun _ ↦ q₀) (fun _ ↦ p₀) (fun _ ↦ φ)) A B ↔
      InnerProductSpace.IsHilbertFrame ℂ (fun mn : ℤ × ℤ ↦ whAtom P Q q₀ p₀ φ mn.1 mn.2) A B := by
  let σ : Fin 1 × ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun idx ↦ idx.2
      invFun := fun mn ↦ (0, mn)
      left_inv := fun ⟨i, mn⟩ ↦ by rw [Fin.eq_zero i]
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcomp : whFamily 1 P Q (fun _ ↦ q₀) (fun _ ↦ p₀) (fun _ ↦ φ) =
      (fun mn : ℤ × ℤ ↦ whAtom P Q q₀ p₀ φ mn.1 mn.2) ∘ σ :=
    funext fun ⟨_, _, _⟩ ↦ rfl
  rw [hcomp, InnerProductSpace.isHilbertFrame_comp_equiv_iff σ]

/-- Nested-sum characterization of `IsHilbertFrame` for multi-generator Weyl--Heisenberg
families `whFamily N P Q q₀ p₀ φ`. -/
theorem isHilbertFrame_whFamily_iff {N : ℕ} {P Q : ℝ} {q₀ p₀ : Fin N → ℝ}
    {φ : Fin N → Lp ℂ 2 (volume : Measure ℝ)} {A B : ℝ} :
    InnerProductSpace.IsHilbertFrame ℂ (whFamily N P Q q₀ p₀ φ) A B ↔
      0 < A ∧ A ≤ B ∧ ∀ f : Lp ℂ 2 (volume : Measure ℝ),
        (∀ l : Fin N, Summable fun mn : ℤ × ℤ ↦
          ‖⟪whAtom P Q (q₀ l) (p₀ l) (φ l) mn.1 mn.2, f⟫_ℂ‖ ^ 2) ∧
        A * ‖f‖ ^ 2 ≤ (∑ l : Fin N, ∑' mn : ℤ × ℤ,
          ‖⟪whAtom P Q (q₀ l) (p₀ l) (φ l) mn.1 mn.2, f⟫_ℂ‖ ^ 2) ∧
        (∑ l : Fin N, ∑' mn : ℤ × ℤ,
          ‖⟪whAtom P Q (q₀ l) (p₀ l) (φ l) mn.1 mn.2, f⟫_ℂ‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by
  rw [InnerProductSpace.isHilbertFrame_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun f ↦ ?_
  set g : Fin N × (ℤ × ℤ) → ℝ := fun idx ↦
    ‖⟪whAtom P Q (q₀ idx.1) (p₀ idx.1) (φ idx.1) idx.2.1 idx.2.2, f⟫_ℂ‖ ^ 2
  have hg0 : 0 ≤ g := fun _ ↦ sq_nonneg _
  have hsum_iff : Summable g ↔ ∀ l : Fin N, Summable fun mn : ℤ × ℤ ↦ g (l, mn) := by
    rw [summable_prod_of_nonneg hg0]
    exact and_iff_left Summable.of_finite
  simp only [whFamily_apply]
  refine ⟨fun ⟨hs, hA, hB⟩ ↦ ?_, fun ⟨hs, hA, hB⟩ ↦ ?_⟩
  · have htsum : ∑' idx : Fin N × (ℤ × ℤ), g idx =
        ∑ l : Fin N, ∑' mn : ℤ × ℤ, g (l, mn) := by
      rw [hs.tsum_prod' (hsum_iff.mp hs), tsum_fintype]
    exact ⟨hsum_iff.mp hs, htsum ▸ hA, htsum ▸ hB⟩
  · have hs' : Summable g := hsum_iff.mpr hs
    have htsum : ∑' idx : Fin N × (ℤ × ℤ), g idx =
        ∑ l : Fin N, ∑' mn : ℤ × ℤ, g (l, mn) := by
      rw [hs'.tsum_prod' hs, tsum_fintype]
    exact ⟨hs', htsum.symm ▸ hA, htsum.symm ▸ hB⟩

/-! ### Non-vacuity witnesses -/

/-- Positive non-vacuity witness: for `P = 1, Q = 0, q₀ = 1, p₀ = 2π` and `φ = 1_{[0, 1)}`,
`whAtom` forms a Hilbert frame for `L²(ℝ, ℂ)`. -/
theorem exists_isHilbertFrame_whAtom_witness :
    ∃ (φ : Lp ℂ 2 (volume : Measure ℝ)) (A B : ℝ),
      InnerProductSpace.IsHilbertFrame ℂ (fun mn : ℤ × ℤ ↦ whAtom 1 0 1 (2 * Real.pi) φ mn.1 mn.2)
        A B := by
  obtain ⟨hmem, hlp⟩ := Gabor.isGaborFrame_iff.mp Gabor.isGaborFrame_indicator_Ico_one_one
  obtain ⟨A, B, hframe⟩ := Gabor.isGaborFrameLp_iff.mp hlp
  refine ⟨hmem.toLp _, A, B, (isHilbertFrame_whAtom_iff_gabor 1 0 1 (2 * Real.pi) _ A B).mpr ?_⟩
  simpa [Real.pi_ne_zero] using hframe

/-- Single-generator (`N = 1`) non-vacuity witness for `whFamily`. -/
theorem exists_isHilbertFrame_whFamily_one_witness :
    ∃ (φ : Fin 1 → Lp ℂ 2 (volume : Measure ℝ)) (A B : ℝ),
      InnerProductSpace.IsHilbertFrame ℂ
        (whFamily 1 1 0 (fun _ ↦ 1) (fun _ ↦ 2 * Real.pi) φ) A B := by
  obtain ⟨φ, A, B, hframe⟩ := exists_isHilbertFrame_whAtom_witness
  exact ⟨fun _ ↦ φ, A, B,
    (isHilbertFrame_whFamily_one_iff_whAtom 1 0 1 (2 * Real.pi) φ A B).mpr hframe⟩

/-- Negative non-vacuity witness: for `P = 1, Q = 0, q₀ = 2, p₀ = 2π` and `φ = 1_{[0, 1)}`,
`whAtom` is not a Hilbert frame for any bounds `(A, B)`. -/
theorem not_isHilbertFrame_whAtom_witness :
    ∃ (hmem : MemLp (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 2 volume),
      ∀ A B : ℝ, ¬ InnerProductSpace.IsHilbertFrame ℂ
        (fun mn : ℤ × ℤ ↦ whAtom 1 0 2 (2 * Real.pi) (hmem.toLp _) mn.1 mn.2) A B := by
  let g : ℝ → ℂ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
  have hg : MemLp g 2 volume := Gabor.memWienerShiftSpace_indicator_Ico.memLp_two
  refine ⟨hg, fun A B hf ↦ Gabor.not_isGaborFrame_indicator_Ico_two_one
    (Gabor.isGaborFrame_iff.mpr ⟨hg, Gabor.isGaborFrameLp_iff.mpr ⟨A, B, ?_⟩⟩)⟩
  rw [isHilbertFrame_whAtom_iff_gabor] at hf
  simpa [Real.pi_ne_zero] using hf

/-! ### Dual frames (`\label{dualw}`) -/

section DualFrame

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- A pair `(v, w)` of `ι`-indexed families in `H` forms a dual frame pair over `𝕜` if both `v`
and `w` are Hilbert frames and `∑' i, ⟪v i, x⟫_𝕜 • w i = x` unconditionally for every `x : H`. -/
def IsDualFrame (v w : ι → H) : Prop :=
  (∃ A₁ B₁, InnerProductSpace.IsHilbertFrame 𝕜 v A₁ B₁) ∧
    (∃ A₂ B₂, InnerProductSpace.IsHilbertFrame 𝕜 w A₂ B₂) ∧
    ∀ x : H, HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) x

variable (𝕜) in
/-- Definitional equation for `WeylHeisenberg.IsDualFrame`. -/
theorem isDualFrame_def (v w : ι → H) :
    IsDualFrame 𝕜 v w =
      ((∃ A₁ B₁, InnerProductSpace.IsHilbertFrame 𝕜 v A₁ B₁) ∧
        (∃ A₂ B₂, InnerProductSpace.IsHilbertFrame 𝕜 w A₂ B₂) ∧
        ∀ x : H, HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) x) := by
  rfl

/-- Characterization of `WeylHeisenberg.IsDualFrame`. -/
@[simp, grind =]
theorem isDualFrame_iff {v w : ι → H} :
    IsDualFrame 𝕜 v w ↔
      (∃ A₁ B₁, InnerProductSpace.IsHilbertFrame 𝕜 v A₁ B₁) ∧
        (∃ A₂ B₂, InnerProductSpace.IsHilbertFrame 𝕜 w A₂ B₂) ∧
        ∀ x : H, HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) x := by
  exact Iff.rfl

/-- The first family of a dual frame pair is a Hilbert frame. -/
theorem IsDualFrame.exists_isHilbertFrame_left {v w : ι → H} (hd : IsDualFrame 𝕜 v w) :
    ∃ A₁ B₁, InnerProductSpace.IsHilbertFrame 𝕜 v A₁ B₁ :=
  (isDualFrame_iff.mp hd).1

/-- The second family of a dual frame pair is a Hilbert frame. -/
theorem IsDualFrame.exists_isHilbertFrame_right {v w : ι → H} (hd : IsDualFrame 𝕜 v w) :
    ∃ A₂ B₂, InnerProductSpace.IsHilbertFrame 𝕜 w A₂ B₂ :=
  (isDualFrame_iff.mp hd).2.1

/-- Unconditional reconstruction `∑' i, ⟪v i, x⟫_𝕜 • w i = x` for a dual frame pair `(v, w)`. -/
theorem IsDualFrame.hasSum_right {v w : ι → H} (hd : IsDualFrame 𝕜 v w) (x : H) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) x :=
  (isDualFrame_iff.mp hd).2.2 x

section CompleteDual

variable [CompleteSpace H]

/-- Symmetry of dual frame pairs: if `(v, w)` is a dual frame pair, then so is `(w, v)`. -/
theorem IsDualFrame.symm {v w : ι → H} (hd : IsDualFrame 𝕜 v w) : IsDualFrame 𝕜 w v := by
  obtain ⟨⟨A₁, B₁, hv⟩, ⟨A₂, B₂, hw⟩, hsum⟩ := isDualFrame_iff.mp hd
  exact isDualFrame_iff.mpr ⟨⟨A₂, B₂, hw⟩, ⟨A₁, B₁, hv⟩,
    (InnerProductSpace.hasSum_inner_smul_eq_iff_adjoint hv.isBesselFamily
      hw.isBesselFamily).mp hsum⟩

/-- Symmetry equivalence `IsDualFrame 𝕜 v w ↔ IsDualFrame 𝕜 w v`. -/
theorem isDualFrame_comm {v w : ι → H} : IsDualFrame 𝕜 v w ↔ IsDualFrame 𝕜 w v :=
  ⟨IsDualFrame.symm, IsDualFrame.symm⟩

/-- Transposed unconditional reconstruction `∑' i, ⟪w i, x⟫_𝕜 • v i = x` for a dual frame pair
`(v, w)`. -/
theorem IsDualFrame.hasSum_left {v w : ι → H} (hd : IsDualFrame 𝕜 v w) (x : H) :
    HasSum (fun i ↦ ⟪w i, x⟫_𝕜 • v i) x :=
  hd.symm.hasSum_right x

/-- Two Hilbert frames satisfying either reconstruction identity form a dual frame pair. -/
theorem isDualFrame_of_hasBounds_and_hasSum_or {v w : ι → H} {A₁ B₁ A₂ B₂ : ℝ}
    (hv : InnerProductSpace.IsHilbertFrame 𝕜 v A₁ B₁)
    (hw : InnerProductSpace.IsHilbertFrame 𝕜 w A₂ B₂)
    (hsum : (∀ x : H, HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) x) ∨
      (∀ x : H, HasSum (fun i ↦ ⟪w i, x⟫_𝕜 • v i) x)) :
    IsDualFrame 𝕜 v w :=
  isDualFrame_iff.mpr ⟨⟨A₁, B₁, hv⟩, ⟨A₂, B₂, hw⟩,
    hsum.elim id
      (InnerProductSpace.hasSum_inner_smul_eq_iff_adjoint hv.isBesselFamily
        hw.isBesselFamily).mpr⟩

end CompleteDual

end DualFrame

end WeylHeisenberg

end Papers.arxiv_2306_09493
