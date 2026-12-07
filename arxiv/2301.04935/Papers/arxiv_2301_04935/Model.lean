module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Schaipp, Robert M. Gower, Michael
   Ulbrich, "A Stochastic Proximal Polyak Step Size", arXiv:2301.04935 (v2),
   https://arxiv.org/abs/2301.04935v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2301_04935.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Truncated Model Properties, Basic Proximal Inequality, and Model-Based Regularity

Properties of the truncated affine model `fModel`, composite model `psiModel`, and single-step
`ProxSPS` update `proxSPSNext` on real Hilbert spaces:

* Strong and ordinary convexity of `(psiModel f g c φ x ·).toReal` on `{y | φ y ≠ ⊤}`
  (`strongConvexOn_toReal_psiModel`, `convexOn_toReal_psiModel`), exactness at `x` (`fModel_self`,
  `psiModel_self`, `toReal_psiModel_self`), and samplewise upper bounds
  (`fModel_le_add_weak_convex`, `fModel_le_of_convexOn`, `fModel_le_of_hasFDerivAt_weaklyConvex`,
  `psiModel_le_compositeEReal_of_convexOn`, `toReal_psiModel_le_compositeReal_of_convexOn`,
  `toReal_psiModel_le_add_weak_convex`).
* Proximal basic inequality (`proxSPSNext_basic_ineq`), model lower bound at the update
  (`psiModel_proxSPSNext_ge`), and combined quadratic descent estimates (`proxSPSNext_sub_sq_le`,
  `proxSPSNext_sub_sq_le_of_convexOn`, `proxSPSNext_sub_sq_le_of_hasFDerivAt_weaklyConvex`).
* Samplewise integrability of `fModel` (`integrable_fModel_of_isWeaklyConvex`), expected model
  exactness and upper bounds (`integral_fModel_self`, `integral_fModel_le_add_weak_convex`,
  `integral_fModel_le`), one-sided model Lipschitz bound (`fModel_self_sub_fModel_le`), samplewise
  and expected Lipschitz continuity on convex sets (`abs_fLoss_sub_le_of_isBoundedSubgradOn`,
  `abs_integral_fLoss_sub_le`, `integral_le_sqrt_integral_sq`), and integral preservation of
  convexity and weak convexity (`convexOn_integral_of_convexOn`,
  `isWeaklyConvex_integral_of_isWeaklyConvex`).

## Main declarations

* `Papers.arxiv_2301_04935.strongConvexOn_toReal_psiModel`,
  `Papers.arxiv_2301_04935.fModel_self`, `Papers.arxiv_2301_04935.fModel_le_add_weak_convex`
* `Papers.arxiv_2301_04935.proxSPSNext_basic_ineq`,
  `Papers.arxiv_2301_04935.psiModel_proxSPSNext_ge`,
  `Papers.arxiv_2301_04935.proxSPSNext_sub_sq_le`
* `Papers.arxiv_2301_04935.integrable_fModel_of_isWeaklyConvex`,
  `Papers.arxiv_2301_04935.integral_fModel_self`,
  `Papers.arxiv_2301_04935.integral_fModel_le_add_weak_convex`,
  `Papers.arxiv_2301_04935.integral_fModel_le`,
  `Papers.arxiv_2301_04935.fModel_self_sub_fModel_le`,
  `Papers.arxiv_2301_04935.one_sided_model_reg_properties`
* `Papers.arxiv_2301_04935.convexOn_integral_of_convexOn`,
  `Papers.arxiv_2301_04935.isWeaklyConvex_integral_of_isWeaklyConvex`

## Source correspondence

Fabian Schaipp, Robert M. Gower, and Michael Ulbrich, *"A Stochastic Proximal Polyak Step Size"*,
`arXiv:2301.04935v2`: Section 2 (integral preservation of weak convexity), Section 4.3
(`lem:sps-model-properties`, `prop:one-sided-model-reg`, `eqn:glob-bounded-grads`,
`eq:davis-b4-translated`, `lem:smooth-basic-ineq`, `eqn:general-basic-ineq-reg`,
`eqn:general-model-value-reg`), Appendix A.2 (`eqn:basic-ineq-reg`), and Appendix B
(`prop:one-sided-model-reg-appendix`). Composite objectives reuse `TauCeti.erealCompositeObj` and
`TauCeti.compositeObj`.

## Formalization Notes

None.

## Axioms

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2301_04935

noncomputable section

/-! ### Model convexity, exactness at `x`, and upper bounds -/

section ModelProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Helper rewriting `psiModel f g c φ x y ≠ ⊤` to `φ y ≠ ⊤`. -/
theorem psiModel_ne_top_iff {f : E → ℝ} {g : E} {c : ℝ} {φ : E → EReal} {x y : E} :
    psiModel f g c φ x y ≠ ⊤ ↔ φ y ≠ ⊤ := by
  rw [psiModel_def]
  rcases eq_or_ne (φ y) ⊤ with hy | hy
  · simp [hy]
  · simp [hy, EReal.add_ne_top (EReal.coe_ne_top _) hy]

/-- Evaluation of `(psiModel f g c φ x y).toReal` on the effective domain `dom φ`. -/
theorem toReal_psiModel_eq {f : E → ℝ} {g : E} {c : ℝ} {φ : E → EReal} {x y : E}
    (hy_top : φ y ≠ ⊤) (hy_bot : φ y ≠ ⊥) :
    (psiModel f g c φ x y).toReal = fModel f g c x y + (φ y).toReal := by
  rw [psiModel_def, EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hy_top hy_bot,
    EReal.toReal_coe]

/-- Strong convexity of `y ↦ (psiModel f g c φ x y).toReal` with modulus `lam` on
`{y : E | φ y ≠ ⊤}` under `IsPhiAssum lam φ`. -/
theorem strongConvexOn_toReal_psiModel {lam : ℝ} {f : E → ℝ} {g : E} {c : ℝ}
    {φ : E → EReal} (hφ : IsPhiAssum lam φ) (x : E) :
    StrongConvexOn {y : E | φ y ≠ ⊤} lam (fun y ↦ (psiModel f g c φ x y).toReal) := by
  have hstr := (VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn
    (isProperPotential_psiModel (f := f) (g := g) (c := c) hφ.isProper x).ne_bot).1
    (isStronglyConvexWith_psiModel (f := f) (g := g) (c := c) hφ x)
  have hdom : {y : E | psiModel f g c φ x y ≠ ⊤} = {y : E | φ y ≠ ⊤} := by
    ext y
    exact psiModel_ne_top_iff
  rwa [hdom] at hstr

/-- Convexity of `y ↦ (psiModel f g c φ x y).toReal` on `{y : E | φ y ≠ ⊤}` under
`IsPhiAssum lam φ`. -/
theorem convexOn_toReal_psiModel {lam : ℝ} {f : E → ℝ} {g : E} {c : ℝ}
    {φ : E → EReal} (hφ : IsPhiAssum lam φ) (x : E) :
    ConvexOn ℝ {y : E | φ y ≠ ⊤} (fun y ↦ (psiModel f g c φ x y).toReal) := by
  have h0 := (VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn
    (isProperPotential_psiModel (f := f) (g := g) (c := c) hφ.isProper x).ne_bot).1
    ((isStronglyConvexWith_psiModel (f := f) (g := g) (c := c) hφ x).mono hφ.nonneg)
  have hdom : {y : E | psiModel f g c φ x y ≠ ⊤} = {y : E | φ y ≠ ⊤} := by
    ext y
    exact psiModel_ne_top_iff
  rw [hdom, strongConvexOn_zero] at h0
  exact h0

/-- Lower bound on `fModel` from the affine linearization term. -/
theorem add_inner_le_fModel (f : E → ℝ) (g : E) (c : ℝ) (x y : E) :
    f x + ⟪g, y - x⟫ ≤ fModel f g c x y := by
  rw [fModel_def]
  exact le_max_left _ _

/-- Exactness of `fModel` at the base point `x`: `fModel f g c x x = f x` whenever `c ≤ f x`. -/
theorem fModel_self (f : E → ℝ) (g : E) {c : ℝ} {x : E} (hc : c ≤ f x) :
    fModel f g c x x = f x := by
  rw [fModel_def, sub_self, inner_zero_right, add_zero, max_eq_left hc]

/-- Sample-loss form of `fModel_self` under `HasLowerBound fLoss C`. -/
theorem fModel_self_of_hasLowerBound {𝒮 : Type*} {fLoss : E → 𝒮 → ℝ} {C : 𝒮 → ℝ}
    (hC : HasLowerBound fLoss C) (g : E) (x : E) (s : 𝒮) :
    fModel (fun z ↦ fLoss z s) g (C s) x x = fLoss x s :=
  fModel_self (fun z ↦ fLoss z s) g (hC s x)

/-- Extended-real exactness of `psiModel` at `x`:
`psiModel f g c φ x x = TauCeti.erealCompositeObj f φ x` whenever `c ≤ f x`. -/
theorem psiModel_self (f : E → ℝ) (g : E) {c : ℝ} (φ : E → EReal) {x : E} (hc : c ≤ f x) :
    psiModel f g c φ x x = TauCeti.erealCompositeObj f φ x := by
  rw [psiModel_def, fModel_self f g hc, TauCeti.erealCompositeObj_def]

/-- Real-valued exactness of `psiModel` at `x` when `φ x ≠ ⊤` and `φ x ≠ ⊥`. -/
theorem toReal_psiModel_self (f : E → ℝ) (g : E) {c : ℝ} {φ : E → EReal} {x : E}
    (hc : c ≤ f x) (hx_top : φ x ≠ ⊤) (hx_bot : φ x ≠ ⊥) :
    (psiModel f g c φ x x).toReal = TauCeti.compositeObj f φ x := by
  rw [psiModel_self f g φ hc, TauCeti.erealCompositeObj_def, ← EReal.coe_toReal hx_top hx_bot,
    ← EReal.coe_add, EReal.toReal_coe, TauCeti.compositeObj_def]

/-- Real-valued exactness of `psiModel` at `x` under `IsPhiAssum lam φ` and `φ x ≠ ⊤`. -/
theorem toReal_psiModel_self_of_isPhiAssum {lam : ℝ} (f : E → ℝ) (g : E) {c : ℝ}
    {φ : E → EReal} (hφ : IsPhiAssum lam φ) {x : E} (hc : c ≤ f x) (hx : φ x ≠ ⊤) :
    (psiModel f g c φ x x).toReal = TauCeti.compositeObj f φ x :=
  toReal_psiModel_self f g hc hx (hφ.isProper.ne_bot x)

/-- Quadratic upper bound on `fModel`: if `fLoss · s` is continuous and `ρ s`-weakly convex with
`0 ≤ ρ s`, `g ∈ clarkeGradSet (fLoss · s) x`, and `HasLowerBound fLoss C`, then
`fModel (fLoss · s) g (C s) x y ≤ fLoss y s + (ρ s / 2) * ‖y - x‖ ^ 2`. -/
theorem fModel_le_add_weak_convex [CompleteSpace E] {𝒮 : Type*} {fLoss : E → 𝒮 → ℝ}
    {C : 𝒮 → ℝ} (hC : HasLowerBound fLoss C) {ρ : 𝒮 → ℝ} {s : 𝒮} (hρ : 0 ≤ ρ s)
    (hf_cont : Continuous (fun z ↦ fLoss z s))
    (hf_wc : NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    {x : E} {g : E} (hg : g ∈ NonsmoothOptimization.clarkeGradSet (fun z ↦ fLoss z s) x)
    (y : E) :
    fModel (fun z ↦ fLoss z s) g (C s) x y ≤ fLoss y s + (ρ s / 2) * ‖y - x‖ ^ 2 := by
  have hsub := hf_wc.subgradient_le hf_cont hg y
  have hlin : fLoss x s + ⟪g, y - x⟫ ≤ fLoss y s + (ρ s / 2) * ‖y - x‖ ^ 2 := by linarith
  have hlow : C s ≤ fLoss y s + (ρ s / 2) * ‖y - x‖ ^ 2 := by
    have hnn : 0 ≤ (ρ s / 2) * ‖y - x‖ ^ 2 := by positivity
    linarith [hC s y]
  rw [fModel_def]
  exact max_le hlin hlow

/-- Convex `ρ = 0` specialization of `fModel_le_add_weak_convex` via `clarkeGradSet`. -/
theorem fModel_le_of_convexOn_clarke [CompleteSpace E] {f : E → ℝ} {g : E} {c : ℝ} {x y : E}
    (hc : c ≤ f y) (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ univ f)
    (hg : g ∈ NonsmoothOptimization.clarkeGradSet f x) :
    fModel f g c x y ≤ f y := by
  have hwc : NonsmoothOptimization.IsWeaklyConvex 0 f := hf_conv.isWeaklyConvexOn le_rfl
  have hsub := hwc.subgradient_le hf_cont hg y
  rw [fModel_def]
  exact max_le (by linarith) hc

/-- Differentiable convex upper bound `fModel f g c x y ≤ f y` assuming `ConvexOn ℝ univ f`,
`HasFDerivAt f (innerSL ℝ g) x`, and `c ≤ f y`. -/
theorem fModel_le_of_convexOn {f : E → ℝ} {g : E} {c : ℝ} {x y : E}
    (hc : c ≤ f y) (hf : ConvexOn ℝ univ f) (hd : HasFDerivAt f (innerSL ℝ g) x) :
    fModel f g c x y ≤ f y := by
  rw [fModel_def]
  exact max_le (hf.add_inner_le_of_hasFDerivAt (g := fun _ ↦ g) hd y) hc

/-- Differentiable `ρ`-weakly convex upper bound `fModel f g c x y ≤ f y + (ρ / 2) * ‖y - x‖ ^ 2`
assuming `0 ≤ ρ`, `c ≤ f y`, `IsWeaklyConvex ρ f`, and `HasFDerivAt f (innerSL ℝ g) x`. -/
theorem fModel_le_of_hasFDerivAt_weaklyConvex {ρ : ℝ} {f : E → ℝ} {g : E} {c : ℝ} {x y : E}
    (hρ : 0 ≤ ρ) (hc : c ≤ f y) (hf : NonsmoothOptimization.IsWeaklyConvex ρ f)
    (hd : HasFDerivAt f (innerSL ℝ g) x) :
    fModel f g c x y ≤ f y + (ρ / 2) * ‖y - x‖ ^ 2 := by
  let h : E → ℝ := fun z ↦ f z + (ρ / 2) * ‖z‖ ^ 2
  have hq : HasFDerivAt (fun z : E ↦ (ρ / 2) * ‖z‖ ^ 2) (innerSL ℝ (ρ • x)) x := by
    refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (ρ / 2)).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
    ring
  have hd_h : HasFDerivAt h (innerSL ℝ (g + ρ • x)) x := by
    refine (hd.add hq).congr_fderiv ?_
    ext v
    simp only [add_apply, innerSL_apply_apply, inner_add_left]
  have hconv : ConvexOn ℝ univ h := NonsmoothOptimization.isWeaklyConvex_iff.1 hf
  have hsupp := hconv.add_inner_le_of_hasFDerivAt (g := fun _ ↦ g + ρ • x) hd_h y
  dsimp only [h] at hsupp
  rw [inner_add_left, real_inner_smul_left] at hsupp
  have hsq : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫ := by
    rw [norm_sub_sq_real y x, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x y]
    ring
  have hlin : f x + ⟪g, y - x⟫ ≤ f y + (ρ / 2) * ‖y - x‖ ^ 2 := by
    rw [hsq]
    linarith
  have hlow : c ≤ f y + (ρ / 2) * ‖y - x‖ ^ 2 := by
    have hnn : 0 ≤ (ρ / 2) * ‖y - x‖ ^ 2 := by positivity
    linarith
  rw [fModel_def]
  exact max_le hlin hlow

/-- Composite `EReal` upper bound `psiModel f g c φ x y ≤ TauCeti.erealCompositeObj f φ y` under
convexity and `HasFDerivAt`. -/
theorem psiModel_le_compositeEReal_of_convexOn {f : E → ℝ} {g : E} {c : ℝ}
    (φ : E → EReal) {x y : E} (hc : c ≤ f y) (hf : ConvexOn ℝ univ f)
    (hd : HasFDerivAt f (innerSL ℝ g) x) :
    psiModel f g c φ x y ≤ TauCeti.erealCompositeObj f φ y := by
  rw [psiModel_def, TauCeti.erealCompositeObj_def]
  exact add_le_add (EReal.coe_le_coe_iff.2 (fModel_le_of_convexOn hc hf hd)) le_rfl

/-- Real-valued composite upper bound `(psiModel f g c φ x y).toReal ≤ TauCeti.compositeObj f φ y`
under convexity, `HasFDerivAt`, `φ y ≠ ⊤`, and `φ y ≠ ⊥`. -/
theorem toReal_psiModel_le_compositeReal_of_convexOn {f : E → ℝ} {g : E} {c : ℝ}
    {φ : E → EReal} {x y : E} (hc : c ≤ f y) (hf : ConvexOn ℝ univ f)
    (hd : HasFDerivAt f (innerSL ℝ g) x) (hy_top : φ y ≠ ⊤) (hy_bot : φ y ≠ ⊥) :
    (psiModel f g c φ x y).toReal ≤ TauCeti.compositeObj f φ y := by
  rw [toReal_psiModel_eq hy_top hy_bot, TauCeti.compositeObj_def]
  linarith [fModel_le_of_convexOn hc hf hd]

/-- Real-valued composite upper bound for `psiModel` under weak convexity and `clarkeGradSet`. -/
theorem toReal_psiModel_le_add_weak_convex [CompleteSpace E] {𝒮 : Type*} {fLoss : E → 𝒮 → ℝ}
    {C : 𝒮 → ℝ} (hC : HasLowerBound fLoss C) {ρ : 𝒮 → ℝ} {s : 𝒮} (hρ : 0 ≤ ρ s)
    (hf_cont : Continuous (fun z ↦ fLoss z s))
    (hf_wc : NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    {x : E} {g : E} (hg : g ∈ NonsmoothOptimization.clarkeGradSet (fun z ↦ fLoss z s) x)
    {φ : E → EReal} {y : E} (hy_top : φ y ≠ ⊤) (hy_bot : φ y ≠ ⊥) :
    (psiModel (fun z ↦ fLoss z s) g (C s) φ x y).toReal ≤
      TauCeti.compositeObj (fun z ↦ fLoss z s) φ y + (ρ s / 2) * ‖y - x‖ ^ 2 := by
  rw [toReal_psiModel_eq hy_top hy_bot, TauCeti.compositeObj_def]
  linarith [fModel_le_add_weak_convex hC hρ hf_cont hf_wc hg y]

end ModelProperties

/-! ### Basic proximal inequality and model lower bound -/

section BasicIneq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Proximal three-point basic inequality for `x⁺ = proxSPSNext fLoss gSel C φ α x s`:
`(1 + α * lam) * ‖x⁺ - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ‖x⁺ - x‖ ^ 2 +
  2 * α * ((psiModel ... x y).toReal - (psiModel ... x x⁺).toReal)`. -/
theorem proxSPSNext_basic_ineq {𝒮 : Type*} {lam : ℝ} (fLoss : E → 𝒮 → ℝ)
    (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ) {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    {α : ℝ} (hα : 0 < α) (x : E) (s : 𝒮) {y : E} (hy : φ y ≠ ⊤) :
    (1 + α * lam) * ‖proxSPSNext fLoss gSel C φ α x s - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - ‖proxSPSNext fLoss gSel C φ α x s - x‖ ^ 2 +
        2 * α * ((psiModel (fun z ↦ fLoss z s) (gSel x s) (C s) φ x y).toReal -
          (psiModel (fun z ↦ fLoss z s) (gSel x s) (C s) φ x
            (proxSPSNext fLoss gSel C φ α x s)).toReal) := by
  set p := proxSPSNext fLoss gSel C φ α x s
  have hopt := toReal_psiModel_proxSPSNext_add_le fLoss gSel C hφ hα x s hy
  change (psiModel (fun z ↦ fLoss z s) (gSel x s) (C s) φ x p).toReal +
      α⁻¹ * ⟪x - p, y - p⟫ + (lam / 2) * ‖y - p‖ ^ 2 ≤
    (psiModel (fun z ↦ fLoss z s) (gSel x s) (C s) φ x y).toReal at hopt
  have hmul := mul_le_mul_of_nonneg_left hopt (show 0 ≤ 2 * α by positivity)
  have hcos : 2 * ⟪x - p, y - p⟫ = ‖x - p‖ ^ 2 + ‖y - p‖ ^ 2 - ‖x - y‖ ^ 2 := by
    have hsq := norm_sub_sq_real (x - p) (y - p)
    rw [show (x - p) - (y - p) = x - y by abel] at hsq
    linarith
  have hcancel : 2 * α * (α⁻¹ * ⟪x - p, y - p⟫) = 2 * ⟪x - p, y - p⟫ := by
    field_simp
  have hlam : 2 * α * ((lam / 2) * ‖y - p‖ ^ 2) = α * lam * ‖p - y‖ ^ 2 := by
    rw [norm_sub_rev y p]
    ring
  rw [mul_add, mul_add, hcancel, hlam, hcos, norm_sub_rev x p, norm_sub_rev y p] at hmul
  linarith

/-- Affine-plus-regularizer lower bound at `x⁺ = proxSPSNext fLoss gSel C φ α x s`:
`fLoss x s + ⟪gSel x s, x⁺ - x⟫ + (φ x⁺).toReal ≤ (psiModel ... x x⁺).toReal`. -/
theorem psiModel_proxSPSNext_ge {𝒮 : Type*} {lam : ℝ} (fLoss : E → 𝒮 → ℝ)
    (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ) {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    {α : ℝ} (hα : 0 < α) (x : E) (s : 𝒮) :
    fLoss x s + ⟪gSel x s, proxSPSNext fLoss gSel C φ α x s - x⟫ +
        (φ (proxSPSNext fLoss gSel C φ α x s)).toReal ≤
      (psiModel (fun z ↦ fLoss z s) (gSel x s) (C s) φ x
        (proxSPSNext fLoss gSel C φ α x s)).toReal := by
  set p := proxSPSNext fLoss gSel C φ α x s
  have hp_top : φ p ≠ ⊤ := apply_proxSPSNext_ne_top fLoss gSel C hφ hα x s
  have hp_bot : φ p ≠ ⊥ := hφ.isProper.ne_bot p
  rw [toReal_psiModel_eq hp_top hp_bot]
  linarith [add_inner_le_fModel (fun z ↦ fLoss z s) (gSel x s) (C s) x p]

/-- Combined quadratic descent inequality eliminating `psiModel ... x (proxSPSNext ...)`. -/
theorem proxSPSNext_sub_sq_le {𝒮 : Type*} {lam : ℝ} (fLoss : E → 𝒮 → ℝ)
    (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ) {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    {α : ℝ} (hα : 0 < α) (x : E) (s : 𝒮) {y : E} (hy : φ y ≠ ⊤) :
    (1 + α * lam) * ‖proxSPSNext fLoss gSel C φ α x s - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - ‖proxSPSNext fLoss gSel C φ α x s - x‖ ^ 2 +
        2 * α * ((psiModel (fun z ↦ fLoss z s) (gSel x s) (C s) φ x y).toReal -
          (fLoss x s + ⟪gSel x s, proxSPSNext fLoss gSel C φ α x s - x⟫ +
            (φ (proxSPSNext fLoss gSel C φ α x s)).toReal)) := by
  have h1 := proxSPSNext_basic_ineq fLoss gSel C hφ hα x s hy
  have h2 := psiModel_proxSPSNext_ge fLoss gSel C hφ hα x s
  nlinarith

/-- Convex differentiable specialization of `proxSPSNext_sub_sq_le`. -/
theorem proxSPSNext_sub_sq_le_of_convexOn {𝒮 : Type*} {lam : ℝ} (fLoss : E → 𝒮 → ℝ)
    (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ) {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    {α : ℝ} (hα : 0 < α) (x : E) (s : 𝒮) {y : E} (hy : φ y ≠ ⊤)
    (hc : C s ≤ fLoss y s) (hf : ConvexOn ℝ univ (fun z ↦ fLoss z s))
    (hd : HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gSel x s)) x) :
    (1 + α * lam) * ‖proxSPSNext fLoss gSel C φ α x s - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - ‖proxSPSNext fLoss gSel C φ α x s - x‖ ^ 2 +
        2 * α * ((φ y).toReal - (φ (proxSPSNext fLoss gSel C φ α x s)).toReal +
          (fLoss y s - fLoss x s -
            ⟪gSel x s, proxSPSNext fLoss gSel C φ α x s - x⟫)) := by
  have hbase := proxSPSNext_sub_sq_le fLoss gSel C hφ hα x s hy
  have htop := toReal_psiModel_le_compositeReal_of_convexOn (g := gSel x s) hc hf hd hy
    (hφ.isProper.ne_bot y)
  rw [TauCeti.compositeObj_def] at htop
  nlinarith

/-- Weakly convex differentiable specialization of `proxSPSNext_sub_sq_le`. -/
theorem proxSPSNext_sub_sq_le_of_hasFDerivAt_weaklyConvex {𝒮 : Type*} {lam : ℝ}
    (fLoss : E → 𝒮 → ℝ) (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ) {φ : E → EReal}
    (hφ : IsPhiAssum lam φ) {α : ℝ} (hα : 0 < α) (x : E) (s : 𝒮) {y : E}
    (hy : φ y ≠ ⊤) {ρs : ℝ} (hρ : 0 ≤ ρs) (hc : C s ≤ fLoss y s)
    (hf : NonsmoothOptimization.IsWeaklyConvex ρs (fun z ↦ fLoss z s))
    (hd : HasFDerivAt (fun z ↦ fLoss z s) (innerSL ℝ (gSel x s)) x) :
    (1 + α * lam) * ‖proxSPSNext fLoss gSel C φ α x s - y‖ ^ 2 ≤
      (1 + α * ρs) * ‖x - y‖ ^ 2 - ‖proxSPSNext fLoss gSel C φ α x s - x‖ ^ 2 +
        2 * α * ((φ y).toReal - (φ (proxSPSNext fLoss gSel C φ α x s)).toReal +
          (fLoss y s - fLoss x s -
            ⟪gSel x s, proxSPSNext fLoss gSel C φ α x s - x⟫)) := by
  have hbase := proxSPSNext_sub_sq_le fLoss gSel C hφ hα x s hy
  have hmod := fModel_le_of_hasFDerivAt_weaklyConvex (f := fun z ↦ fLoss z s) hρ hc hf hd
  have hpsi : (psiModel (fun z ↦ fLoss z s) (gSel x s) (C s) φ x y).toReal ≤
      fLoss y s + (φ y).toReal + (ρs / 2) * ‖y - x‖ ^ 2 := by
    rw [toReal_psiModel_eq hy (hφ.isProper.ne_bot y)]
    linarith
  rw [norm_sub_rev y x] at hpsi
  have hmul : 2 * α * (psiModel (fun z ↦ fLoss z s) (gSel x s) (C s) φ x y).toReal ≤
      2 * α * (fLoss y s + (φ y).toReal) + α * ρs * ‖x - y‖ ^ 2 := by
    nlinarith
  linarith

end BasicIneq

/-! ### Expected model bounds, Lipschitz continuity, and integral convexity -/

section IntegralConvexity

/-- Integral preservation of convexity on a convex set `U` when each fiber `z ↦ fLoss z s` is
convex on `U` and each evaluation `s ↦ fLoss z s` (`z ∈ U`) is `P`-integrable. -/
theorem convexOn_integral_of_convexOn {E 𝒮 : Type*} [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace 𝒮] (P : Measure 𝒮) {U : Set E} (hU : Convex ℝ U)
    {fLoss : E → 𝒮 → ℝ} (hf_conv : ∀ s, ConvexOn ℝ U (fun z ↦ fLoss z s))
    (hf_int : ∀ z ∈ U, Integrable (fun s ↦ fLoss z s) P) :
    ConvexOn ℝ U (fun z ↦ ∫ s, fLoss z s ∂P) := by
  refine ⟨hU, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hcomb : a • x + b • y ∈ U := hU hx hy ha hb hab
  have hmono : ∫ s, fLoss (a • x + b • y) s ∂P ≤ ∫ s, (a * fLoss x s + b * fLoss y s) ∂P := by
    refine integral_mono (hf_int _ hcomb)
      (((hf_int x hx).const_mul a).add ((hf_int y hy).const_mul b)) fun s ↦ ?_
    simpa [smul_eq_mul] using (hf_conv s).2 hx hy ha hb hab
  rw [integral_add ((hf_int x hx).const_mul a) ((hf_int y hy).const_mul b),
    integral_const_mul, integral_const_mul] at hmono
  exact hmono

/-- Integral preservation of weak convexity: if `fLoss · s` is `ρ s`-weakly convex for each `s`
and both `s ↦ fLoss z s` and `ρ` are `P`-integrable, then `z ↦ ∫ s, fLoss z s ∂P` is
`(∫ s, ρ s ∂P)`-weakly convex. -/
theorem isWeaklyConvex_integral_of_isWeaklyConvex {E 𝒮 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace 𝒮] (P : Measure 𝒮)
    {fLoss : E → 𝒮 → ℝ} {ρ : 𝒮 → ℝ}
    (hf_wc : ∀ s, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    (hf_int : ∀ z : E, Integrable (fun s ↦ fLoss z s) P) (hρ_int : Integrable ρ P) :
    NonsmoothOptimization.IsWeaklyConvex (∫ s, ρ s ∂P) (fun z ↦ ∫ s, fLoss z s ∂P) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  have hconv_pt : ∀ s : 𝒮, ConvexOn ℝ univ (fun z : E ↦ fLoss z s + (ρ s / 2) * ‖z‖ ^ 2) :=
    fun s ↦ NonsmoothOptimization.isWeaklyConvex_iff.1 (hf_wc s)
  have hint_shift : ∀ z ∈ (univ : Set E),
      Integrable (fun s ↦ fLoss z s + (ρ s / 2) * ‖z‖ ^ 2) P := fun z _ ↦ by
    have heq : (fun s ↦ fLoss z s + (ρ s / 2) * ‖z‖ ^ 2) =
        fun s ↦ fLoss z s + (‖z‖ ^ 2 / 2) * ρ s := by
      ext s; ring
    rw [heq]
    exact (hf_int z).add (hρ_int.const_mul (‖z‖ ^ 2 / 2))
  have hconv := convexOn_integral_of_convexOn P convex_univ hconv_pt hint_shift
  have heq_fun : (fun z : E ↦ ∫ s, (fLoss z s + (ρ s / 2) * ‖z‖ ^ 2) ∂P) =
      fun z : E ↦ (∫ s, fLoss z s ∂P) + ((∫ s, ρ s ∂P) / 2) * ‖z‖ ^ 2 := by
    ext z
    have hsplit : (fun s ↦ fLoss z s + (ρ s / 2) * ‖z‖ ^ 2) =
        fun s ↦ fLoss z s + (‖z‖ ^ 2 / 2) * ρ s := by
      ext s; ring
    rw [hsplit, integral_add (hf_int z) (hρ_int.const_mul (‖z‖ ^ 2 / 2)),
      integral_const_mul]
    ring
  rwa [heq_fun] at hconv

end IntegralConvexity

section DavisDrusvyatskiy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expected model exactness at the base point `x`:
`∫ s, fModel (fLoss · s) (g s) (C s) x x ∂P = ∫ s, fLoss x s ∂P` under `HasLowerBound fLoss C`. -/
theorem integral_fModel_self {𝒮 : Type*} [MeasurableSpace 𝒮] (P : Measure 𝒮)
    {fLoss : E → 𝒮 → ℝ} {C : 𝒮 → ℝ} (hC : HasLowerBound fLoss C)
    (g : 𝒮 → E) (x : E) :
    ∫ s, fModel (fun z ↦ fLoss z s) (g s) (C s) x x ∂P = ∫ s, fLoss x s ∂P := by
  have heq : (fun s ↦ fModel (fun z ↦ fLoss z s) (g s) (C s) x x) = fun s ↦ fLoss x s :=
    funext fun s ↦ fModel_self_of_hasLowerBound hC (g s) x s
  rw [heq]

/-- Samplewise `P`-integrability of `s ↦ fModel (fLoss · s) (g s) (C s) x y` deduced from
pointwise `P`-integrability of `fLoss`, `P`-integrability of `ρ`, and `P`-almost everywhere strong
measurability of `g` and `C`. -/
theorem integrable_fModel_of_isWeaklyConvex [CompleteSpace E] {𝒮 : Type*} [MeasurableSpace 𝒮]
    (P : Measure 𝒮) {fLoss : E → 𝒮 → ℝ} {C : 𝒮 → ℝ} (hC : HasLowerBound fLoss C)
    {ρ : 𝒮 → ℝ} (hρ_nn : ∀ s, 0 ≤ ρ s)
    (hf_cont : ∀ s, Continuous (fun z ↦ fLoss z s))
    (hf_wc : ∀ s, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    (x : E) {g : 𝒮 → E}
    (hg : ∀ s, g s ∈ NonsmoothOptimization.clarkeGradSet (fun z ↦ fLoss z s) x)
    (hgm : AEStronglyMeasurable g P) (hCm : AEStronglyMeasurable C P)
    (hf_int : ∀ z : E, Integrable (fun s ↦ fLoss z s) P) (hρ_int : Integrable ρ P)
    (y : E) :
    Integrable (fun s ↦ fModel (fun z ↦ fLoss z s) (g s) (C s) x y) P := by
  have hinn_meas : AEStronglyMeasurable (fun s ↦ ⟪g s, y - x⟫) P := by
    have heq : (fun s ↦ ⟪g s, y - x⟫) = fun s ↦ innerSL ℝ (y - x) (g s) := by
      ext s
      rw [innerSL_apply_apply, real_inner_comm]
    rw [heq]
    exact (innerSL ℝ (y - x)).continuous.comp_aestronglyMeasurable hgm
  have hfm_meas : AEStronglyMeasurable
      (fun s ↦ fModel (fun z ↦ fLoss z s) (g s) (C s) x y) P := by
    have heq : (fun s ↦ fModel (fun z ↦ fLoss z s) (g s) (C s) x y) =
        fun s ↦ max (fLoss x s + ⟪g s, y - x⟫) (C s) :=
      funext fun s ↦ fModel_def (fun z ↦ fLoss z s) (g s) (C s) x y
    rw [heq]
    exact ((hf_int x).aestronglyMeasurable.add hinn_meas).sup hCm
  set zRefl : E := (2 : ℝ) • x - y
  set lower : 𝒮 → ℝ :=
    fun s ↦ 2 * fLoss x s - fLoss zRefl s - (‖y - x‖ ^ 2 / 2) * ρ s
  set upper : 𝒮 → ℝ := fun s ↦ fLoss y s + (‖y - x‖ ^ 2 / 2) * ρ s
  have hlower_int : Integrable lower P :=
    (((hf_int x).const_mul 2).sub (hf_int zRefl)).sub
      (hρ_int.const_mul (‖y - x‖ ^ 2 / 2))
  have hupper_int : Integrable upper P :=
    (hf_int y).add (hρ_int.const_mul (‖y - x‖ ^ 2 / 2))
  refine (hlower_int.norm.add hupper_int.norm).mono' hfm_meas
    (Filter.Eventually.of_forall fun s ↦ ?_)
  have hsub_refl : zRefl - x = -(y - x) := by dsimp only [zRefl]; module
  have hwc_refl := (hf_wc s).subgradient_le (hf_cont s) (hg s) zRefl
  rw [hsub_refl, inner_neg_right, norm_neg] at hwc_refl
  have hmul_eq : (ρ s / 2) * ‖y - x‖ ^ 2 = (‖y - x‖ ^ 2 / 2) * ρ s := by ring
  have hlb_aff : lower s ≤ fLoss x s + ⟪g s, y - x⟫ := by
    dsimp only [lower]
    linarith [hwc_refl, hmul_eq]
  have hlb : lower s ≤ fModel (fun z ↦ fLoss z s) (g s) (C s) x y :=
    hlb_aff.trans (add_inner_le_fModel (fun z ↦ fLoss z s) (g s) (C s) x y)
  have hub : fModel (fun z ↦ fLoss z s) (g s) (C s) x y ≤ upper s := by
    have h := fModel_le_add_weak_convex hC (hρ_nn s) (hf_cont s) (hf_wc s) (hg s) y
    dsimp only [upper]
    linarith [h, hmul_eq]
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (lower s), abs_nonneg (upper s)],
    by linarith [le_abs_self (upper s), abs_nonneg (lower s)]⟩

/-- Integrability and expected quadratic upper bound for `fModel` under samplewise weak convexity:
`∫ s, fModel (fLoss · s) (g s) (C s) x y ∂P ≤
  (∫ s, fLoss y s ∂P) + ((∫ s, ρ s ∂P) / 2) * ‖y - x‖ ^ 2`. -/
theorem integral_fModel_le_add_weak_convex [CompleteSpace E] {𝒮 : Type*} [MeasurableSpace 𝒮]
    (P : Measure 𝒮) {fLoss : E → 𝒮 → ℝ} {C : 𝒮 → ℝ} (hC : HasLowerBound fLoss C)
    {ρ : 𝒮 → ℝ} (hρ_nn : ∀ s, 0 ≤ ρ s)
    (hf_cont : ∀ s, Continuous (fun z ↦ fLoss z s))
    (hf_wc : ∀ s, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    (x : E) {g : 𝒮 → E}
    (hg : ∀ s, g s ∈ NonsmoothOptimization.clarkeGradSet (fun z ↦ fLoss z s) x)
    (hgm : AEStronglyMeasurable g P) (hCm : AEStronglyMeasurable C P)
    (hf_int : ∀ z : E, Integrable (fun s ↦ fLoss z s) P) (hρ_int : Integrable ρ P)
    (y : E) :
    Integrable (fun s ↦ fModel (fun z ↦ fLoss z s) (g s) (C s) x y) P ∧
      ∫ s, fModel (fun z ↦ fLoss z s) (g s) (C s) x y ∂P ≤
        (∫ s, fLoss y s ∂P) + ((∫ s, ρ s ∂P) / 2) * ‖y - x‖ ^ 2 := by
  have hfM_int : Integrable (fun s ↦ fModel (fun z ↦ fLoss z s) (g s) (C s) x y) P :=
    integrable_fModel_of_isWeaklyConvex P hC hρ_nn hf_cont hf_wc x hg hgm hCm hf_int hρ_int y
  refine ⟨hfM_int, ?_⟩
  have hrhs_eq : (fun s ↦ fLoss y s + (ρ s / 2) * ‖y - x‖ ^ 2) =
      fun s ↦ fLoss y s + (‖y - x‖ ^ 2 / 2) * ρ s := by
    ext s; ring
  have hrhs_int : Integrable (fun s ↦ fLoss y s + (ρ s / 2) * ‖y - x‖ ^ 2) P := by
    rw [hrhs_eq]
    exact (hf_int y).add (hρ_int.const_mul (‖y - x‖ ^ 2 / 2))
  have hmono : ∫ s, fModel (fun z ↦ fLoss z s) (g s) (C s) x y ∂P ≤
      ∫ s, (fLoss y s + (ρ s / 2) * ‖y - x‖ ^ 2) ∂P :=
    integral_mono hfM_int hrhs_int fun s ↦
      fModel_le_add_weak_convex hC (hρ_nn s) (hf_cont s) (hf_wc s) (hg s) y
  rw [hrhs_eq, integral_add (hf_int y) (hρ_int.const_mul (‖y - x‖ ^ 2 / 2)),
    integral_const_mul] at hmono
  linarith

/-- Integrability and expected upper bound `∫ s, fModel (fLoss · s) (g s) (C s) x y ∂P ≤
  ∫ s, fLoss y s ∂P` for convex sample losses. -/
theorem integral_fModel_le [CompleteSpace E] {𝒮 : Type*} [MeasurableSpace 𝒮] (P : Measure 𝒮)
    {fLoss : E → 𝒮 → ℝ} {C : 𝒮 → ℝ} (hC : HasLowerBound fLoss C)
    (hf_cont : ∀ s, Continuous (fun z ↦ fLoss z s))
    (hf_conv : ∀ s, ConvexOn ℝ univ (fun z ↦ fLoss z s))
    (x : E) {g : 𝒮 → E}
    (hg : ∀ s, g s ∈ NonsmoothOptimization.clarkeGradSet (fun z ↦ fLoss z s) x)
    (hgm : AEStronglyMeasurable g P) (hCm : AEStronglyMeasurable C P)
    (hf_int : ∀ z : E, Integrable (fun s ↦ fLoss z s) P) (y : E) :
    Integrable (fun s ↦ fModel (fun z ↦ fLoss z s) (g s) (C s) x y) P ∧
      ∫ s, fModel (fun z ↦ fLoss z s) (g s) (C s) x y ∂P ≤ ∫ s, fLoss y s ∂P := by
  have h := integral_fModel_le_add_weak_convex P hC (ρ := fun _ ↦ 0) (fun _ ↦ le_rfl)
    hf_cont (fun s ↦ (hf_conv s).isWeaklyConvexOn le_rfl) x hg hgm hCm hf_int
    (integrable_zero 𝒮 ℝ P) y
  simpa using h

/-- One-sided Lipschitz bound for `fModel`: for all `s : 𝒮`, `x ∈ U`,
`g ∈ clarkeGradSet (fLoss · s) x`, and `y : E`,
`fModel (fLoss · s) g (C s) x x - fModel (fLoss · s) g (C s) x y ≤ G s * ‖x - y‖`. -/
theorem fModel_self_sub_fModel_le [CompleteSpace E] {𝒮 : Type*} {fLoss : E → 𝒮 → ℝ}
    {C : 𝒮 → ℝ} {U : Set E} {G : 𝒮 → ℝ} (hC : HasLowerBound fLoss C)
    (hG : IsBoundedSubgradOn fLoss U G) {s : 𝒮} {x : E} (hx : x ∈ U)
    {g : E} (hg : g ∈ NonsmoothOptimization.clarkeGradSet (fun z ↦ fLoss z s) x) (y : E) :
    fModel (fun z ↦ fLoss z s) g (C s) x x - fModel (fun z ↦ fLoss z s) g (C s) x y ≤
      G s * ‖x - y‖ := by
  rw [fModel_self_of_hasLowerBound hC g x s]
  have hle : fLoss x s + ⟪g, y - x⟫ ≤ fModel (fun z ↦ fLoss z s) g (C s) x y :=
    add_inner_le_fModel (fun z ↦ fLoss z s) g (C s) x y
  have hcs : -⟪g, y - x⟫ ≤ ‖g‖ * ‖x - y‖ := by
    rw [← inner_neg_right, show -(y - x) = x - y by abel]
    exact real_inner_le_norm g (x - y)
  have hmul : ‖g‖ * ‖x - y‖ ≤ G s * ‖x - y‖ :=
    mul_le_mul_of_nonneg_right (hG.2 s x hx g hg) (norm_nonneg _)
  linarith

/-- Samplewise Lipschitz bound `|fLoss x s - fLoss y s| ≤ G s * ‖x - y‖` on a convex set `U`
when `fLoss · s` is locally Lipschitz on `U` with Clarke subgradients bounded by `G s`. -/
theorem abs_fLoss_sub_le_of_isBoundedSubgradOn [CompleteSpace E] {𝒮 : Type*}
    {fLoss : E → 𝒮 → ℝ} {U : Set E} {G : 𝒮 → ℝ} (hU : Convex ℝ U)
    (hG : IsBoundedSubgradOn fLoss U G) {s : 𝒮}
    (hf_lip : ∀ z ∈ U, VariationalAnalysis.IsLocallyLipschitzAt (fun w ↦ fLoss w s) z)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    |fLoss x s - fLoss y s| ≤ G s * ‖x - y‖ := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · obtain ⟨z, hz_open, ξ, hξ, heq⟩ :=
      VariationalAnalysis.exists_mem_openSegment_clarkeSubdiff_eq hxy
        (fun z hz ↦ hf_lip z (hU.segment_subset hx hy hz))
    have hzU : z ∈ U := hU.segment_subset hx hy (openSegment_subset_segment ℝ x y hz_open)
    set g : E := (InnerProductSpace.toDual ℝ E).symm ξ
    have hg : g ∈ NonsmoothOptimization.clarkeGradSet (fun w ↦ fLoss w s) z := by
      rwa [NonsmoothOptimization.mem_clarkeGradSet_iff, LinearIsometryEquiv.apply_symm_apply]
    have hdual : InnerProductSpace.toDual ℝ E g = ξ :=
      LinearIsometryEquiv.apply_symm_apply _ _
    have hinner : fLoss x s - fLoss y s = -⟪g, y - x⟫ := by
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), hdual, ← heq]
      ring
    rw [hinner, abs_neg]
    calc |⟪g, y - x⟫| ≤ ‖g‖ * ‖y - x‖ := abs_real_inner_le_norm g (y - x)
      _ = ‖g‖ * ‖x - y‖ := by rw [norm_sub_rev y x]
      _ ≤ G s * ‖x - y‖ := mul_le_mul_of_nonneg_right (hG.2 s z hzU g hg) (norm_nonneg _)

/-- Specialization of `abs_fLoss_sub_le_of_isBoundedSubgradOn` for continuous weakly convex sample
losses. -/
theorem abs_fLoss_sub_le_of_isWeaklyConvex [CompleteSpace E] {𝒮 : Type*}
    {fLoss : E → 𝒮 → ℝ} {U : Set E} {G : 𝒮 → ℝ} (hU : Convex ℝ U)
    (hG : IsBoundedSubgradOn fLoss U G) {ρs : ℝ} {s : 𝒮}
    (hf_cont : Continuous (fun w ↦ fLoss w s))
    (hf_wc : NonsmoothOptimization.IsWeaklyConvex ρs (fun w ↦ fLoss w s))
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    |fLoss x s - fLoss y s| ≤ G s * ‖x - y‖ :=
  abs_fLoss_sub_le_of_isBoundedSubgradOn hU hG
    (fun z _ ↦ hf_wc.isLocallyLipschitzAt hf_cont z) hx hy

/-- Lipschitz bound on convex `U` for the expected loss `z ↦ ∫ s, fLoss z s ∂P`. -/
theorem abs_integral_fLoss_sub_le [CompleteSpace E] {𝒮 : Type*} [MeasurableSpace 𝒮]
    (P : Measure 𝒮) {fLoss : E → 𝒮 → ℝ} {U : Set E} {G : 𝒮 → ℝ} (hU : Convex ℝ U)
    (hG : IsBoundedSubgradOn fLoss U G)
    (hf_lip : ∀ s, ∀ z ∈ U, VariationalAnalysis.IsLocallyLipschitzAt (fun w ↦ fLoss w s) z)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U)
    (hfx : Integrable (fun s ↦ fLoss x s) P) (hfy : Integrable (fun s ↦ fLoss y s) P)
    (hG_int : Integrable G P) :
    |∫ s, fLoss x s ∂P - ∫ s, fLoss y s ∂P| ≤ (∫ s, G s ∂P) * ‖x - y‖ := by
  rw [← integral_sub hfx hfy]
  have hnorm : ‖∫ s, (fLoss x s - fLoss y s) ∂P‖ ≤ ∫ s, ‖fLoss x s - fLoss y s‖ ∂P :=
    norm_integral_le_integral_norm _
  have hmono : ∫ s, |fLoss x s - fLoss y s| ∂P ≤ ∫ s, (G s * ‖x - y‖) ∂P :=
    integral_mono (hfx.sub hfy).norm (hG_int.mul_const _) fun s ↦
      abs_fLoss_sub_le_of_isBoundedSubgradOn hU hG (hf_lip s) hx hy
  rw [integral_mul_const] at hmono
  simpa only [Real.norm_eq_abs] using hnorm.trans hmono

/-- Square-integrability on a finite measure space implies integrability. -/
theorem integrable_of_integrable_sq {𝒮 : Type*} [MeasurableSpace 𝒮] (P : Measure 𝒮)
    [IsFiniteMeasure P] {G : 𝒮 → ℝ} (hGm : AEStronglyMeasurable G P)
    (hG2 : Integrable (fun s ↦ G s ^ 2) P) : Integrable G P := by
  have hbound : Integrable (fun s ↦ (1 : ℝ) + G s ^ 2) P := (integrable_const 1).add hG2
  refine hbound.mono' hGm (ae_of_all P fun s ↦ ?_)
  rw [Real.norm_eq_abs]
  nlinarith [abs_nonneg (G s), sq_abs (G s), sq_nonneg (|G s| - 1)]

/-- Cauchy–Schwarz first-to-second moment bound on a probability space:
`|∫ s, G s ∂P| ≤ √(∫ s, G s ^ 2 ∂P)`. -/
theorem abs_integral_le_sqrt_integral_sq {𝒮 : Type*} [MeasurableSpace 𝒮] (P : Measure 𝒮)
    [IsProbabilityMeasure P] {G : 𝒮 → ℝ} (hGm : AEStronglyMeasurable G P)
    (hG2 : Integrable (fun s ↦ G s ^ 2) P) :
    |∫ s, G s ∂P| ≤ Real.sqrt (∫ s, G s ^ 2 ∂P) := by
  have hG : Integrable G P := integrable_of_integrable_sq P hGm hG2
  set m : ℝ := ∫ s, G s ∂P
  have heq : (fun s ↦ (G s - m) ^ 2) = fun s ↦ G s ^ 2 - 2 * m * G s + m ^ 2 := by
    ext s; ring
  have hnn : 0 ≤ ∫ s, (G s ^ 2 - 2 * m * G s + m ^ 2) ∂P := by
    rw [← heq]
    exact integral_nonneg fun s ↦ sq_nonneg _
  have h1 := integral_add (hG2.sub (hG.const_mul (2 * m))) (integrable_const (m ^ 2))
  have h2 := integral_sub hG2 (hG.const_mul (2 * m))
  simp only [Pi.sub_apply, integral_const_mul, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, one_mul] at h1 h2
  have hsq : m ^ 2 ≤ ∫ s, G s ^ 2 ∂P := by
    change (∫ s, (G s ^ 2 - 2 * m * G s + m ^ 2) ∂P) =
      (∫ s, (G s ^ 2 - 2 * m * G s) ∂P) + m ^ 2 at h1
    change (∫ s, (G s ^ 2 - 2 * m * G s) ∂P) = (∫ s, G s ^ 2 ∂P) - 2 * m * m at h2
    linarith
  rw [← sq_abs m] at hsq
  exact Real.le_sqrt_of_sq_le hsq

/-- Cauchy–Schwarz bound `∫ s, G s ∂P ≤ √(∫ s, G s ^ 2 ∂P)` on a probability space. -/
theorem integral_le_sqrt_integral_sq {𝒮 : Type*} [MeasurableSpace 𝒮] (P : Measure 𝒮)
    [IsProbabilityMeasure P] {G : 𝒮 → ℝ} (hGm : AEStronglyMeasurable G P)
    (hG2 : Integrable (fun s ↦ G s ^ 2) P) :
    ∫ s, G s ∂P ≤ Real.sqrt (∫ s, G s ^ 2 ∂P) :=
  (le_abs_self _).trans (abs_integral_le_sqrt_integral_sq P hGm hG2)

/-- Bundled model properties `(B2)`–`(B4)` of Davis–Drusvyatskiy Assumption B for the truncated
composite model `psiModel`:
- `(B2)` expected exactness `∫ s, fModel ... x x ∂P = f x` and quadratic upper bound
  `∫ s, fModel ... x y ∂P ≤ f y + (ρ_bar / 2) * ‖y - x‖ ^ 2`;
- `(B3)` convexity of `y ↦ (psiModel ... x y).toReal` on `{y | φ y ≠ ⊤}`;
- `(B4)` one-sided Lipschitz bound `fModel ... x x - fModel ... x y ≤ G s * ‖x - y‖` for every
  `x ∈ U` and `y : E` (generalizing the paper's `y ∈ U` since `fModel` upper-bounds
  `fLoss x s + ⟪g, y - x⟫` globally), together with `0 ≤ √(∫ s, G s ^ 2 ∂P)` and integrability of
  `G`. -/
theorem one_sided_model_reg_properties [CompleteSpace E] {𝒮 : Type*} [MeasurableSpace 𝒮]
    (P : Measure 𝒮) [IsProbabilityMeasure P] {lam : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    {U : Set E} {fLoss : E → 𝒮 → ℝ} {C : 𝒮 → ℝ} (hC : HasLowerBound fLoss C)
    {ρ : 𝒮 → ℝ} (hρ_nn : ∀ s, 0 ≤ ρ s)
    (hf_cont : ∀ s, Continuous (fun z ↦ fLoss z s))
    (hf_wc : ∀ s, NonsmoothOptimization.IsWeaklyConvex (ρ s) (fun z ↦ fLoss z s))
    (hρ_int : Integrable ρ P)
    {f : E → ℝ} (hf_int : ∀ z : E, Integrable (fun s ↦ fLoss z s) P)
    (hf_eq : ∀ z : E, f z = ∫ s, fLoss z s ∂P)
    {g : E → 𝒮 → E}
    (hg : ∀ x ∈ U, ∀ s, g x s ∈ NonsmoothOptimization.clarkeGradSet (fun z ↦ fLoss z s) x)
    (hgm : ∀ x ∈ U, AEStronglyMeasurable (g x) P) (hCm : AEStronglyMeasurable C P)
    {G : 𝒮 → ℝ} (hG : IsBoundedSubgradOn fLoss U G)
    (hG2 : Integrable (fun s ↦ G s ^ 2) P) :
    let ρ_bar : ℝ := ∫ s, ρ s ∂P
    let G_const : ℝ := Real.sqrt (∫ s, G s ^ 2 ∂P)
    (0 ≤ G_const ∧ AEStronglyMeasurable G P ∧ Integrable G P ∧ ∫ s, G s ∂P ≤ G_const) ∧
      (∀ x ∈ U, ∀ y : E,
        ∫ s, fModel (fun z ↦ fLoss z s) (g x s) (C s) x x ∂P = f x ∧
        Integrable (fun s ↦ fModel (fun z ↦ fLoss z s) (g x s) (C s) x y) P ∧
        ∫ s, fModel (fun z ↦ fLoss z s) (g x s) (C s) x y ∂P ≤
          f y + (ρ_bar / 2) * ‖y - x‖ ^ 2) ∧
      (∀ x ∈ U, ∀ s : 𝒮,
        ConvexOn ℝ {y : E | φ y ≠ ⊤}
          (fun y ↦ (psiModel (fun z ↦ fLoss z s) (g x s) (C s) φ x y).toReal)) ∧
      (∀ x ∈ U, ∀ y : E, ∀ s : 𝒮,
        fModel (fun z ↦ fLoss z s) (g x s) (C s) x x -
          fModel (fun z ↦ fLoss z s) (g x s) (C s) x y ≤ G s * ‖x - y‖) := by
  have hGm : AEStronglyMeasurable G P := by
    have heq : G = fun s ↦ Real.sqrt (G s ^ 2) := funext fun s ↦ (Real.sqrt_sq (hG.1 s)).symm
    rw [heq]
    exact (Real.continuous_sqrt.measurable.comp_aemeasurable
      hG2.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hG_int : Integrable G P := integrable_of_integrable_sq P hGm hG2
  have hG_mean : ∫ s, G s ∂P ≤ Real.sqrt (∫ s, G s ^ 2 ∂P) :=
    integral_le_sqrt_integral_sq P hGm hG2
  refine ⟨⟨Real.sqrt_nonneg _, hGm, hG_int, hG_mean⟩, ?_, ?_, ?_⟩
  · intro x hx y
    obtain ⟨hInt, hUb⟩ := integral_fModel_le_add_weak_convex P hC hρ_nn hf_cont hf_wc x
      (hg x hx) (hgm x hx) hCm hf_int hρ_int y
    rw [← hf_eq y] at hUb
    exact ⟨(integral_fModel_self P hC (g x) x).trans (hf_eq x).symm, hInt, hUb⟩
  · intro x _ s
    exact convexOn_toReal_psiModel hφ x
  · intro x hx y s
    exact fModel_self_sub_fModel_le hC hG hx (hg x hx s) y

end DavisDrusvyatskiy

end

end Papers.arxiv_2301_04935

end
