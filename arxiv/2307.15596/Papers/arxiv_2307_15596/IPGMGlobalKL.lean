module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris Mordukhovich, Vo
   Thanh Phat, Dat Ba Tran, "Inexact proximal methods for weakly convex functions",
   arXiv:2307.15596, https://arxiv.org/abs/2307.15596. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15596/README.md.
-/

public import Papers.arxiv_2307_15596.Defs

import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2307_15596.ContinuousFramework
import Papers.arxiv_2307_15596.InexactPGM
import Papers.arxiv_2307_15596.InexactPPM
import Papers.arxiv_2307_15596.Preliminaries
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section 3.3 (Part 2): Forward-Backward Surrogate and Global KL Convergence of IPGM

Formalization of the second part of Section 3.3 (`main.tex:996-1294`) of `arXiv:2307.15596v1`
("Inexact Proximal Methods for Weakly Convex Functions" by Pham Duy Khanh, Boris S.
Mordukhovich, Vo Thanh Phat, and Dat Ba Tran), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- Forward-backward envelope (`Definition 3.19`, `\eqref{eq:grad FBE}`, `main.tex:996-1012`):
  `forwardBackwardEnvelope_le_composite`, `forwardBackwardEnvelope_ne_bot_of_weaklyConvex`,
  `forwardBackwardEnvelope_ne_top_of_weaklyConvex`, `toReal_forwardBackwardEnvelope_eq_moreau`,
  `hasGradientAt_forwardBackwardEnvelope_of_weaklyConvex`,
  `gradient_forwardBackwardEnvelope_of_weaklyConvex`,
  `contDiff_one_forwardBackwardEnvelope_of_weaklyConvex`.
- Augmented surrogate `\eqref{def surrogate}` (`main.tex:1013-1020`):
  `forwardBackwardSurrogate_ne_bot_of_weaklyConvex`,
  `forwardBackwardSurrogate_ne_top_of_weaklyConvex`, `toReal_forwardBackwardSurrogate_eq`,
  `hasFDerivAt_toReal_forwardBackwardSurrogate`, `contDiff_one_toReal_forwardBackwardSurrogate`,
  `norm_fderiv_toReal_forwardBackwardSurrogate_le`,
  `limitingSubdiff_forwardBackwardSurrogate_eq_singleton`.
- Surrogate descent and subgradient estimates (`Proposition 3.20`,
  `main.tex:1024-1085`): `properties_surrogate_explicit`, `properties_surrogate`.
- Global convergence, finite length, and KL convergence rates (`Theorem 3.22`,
  `main.tex:1132-1294`): `convergence_rate_ipgm`,
  `convergence_rate_ipgm_rates`.
-/

public section

namespace Papers.arxiv_2307_15596

open Filter Set
open scoped Topology ENNReal InnerProductSpace

/-! ### Forward-Backward Envelope and Augmented Surrogate Smoothness -/

section EnvelopeAndSurrogate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Majorization of the forward-backward envelope: `φ_λ(x) ≤ f x + g x`. -/
theorem forwardBackwardEnvelope_le_composite (f : H → ℝ) (g : H → EReal) (lam : ℝ) (x : H) :
    VariationalAnalysis.forwardBackwardEnvelope f g lam x ≤ (f x : EReal) + g x := by
  simpa only [sub_self, inner_zero_right, add_zero, norm_zero, zero_pow two_ne_zero, zero_div]
    using VariationalAnalysis.forwardBackwardEnvelope_le f g lam x x

/-- Lower finiteness `forwardBackwardEnvelope f g lam x ≠ ⊥` for `ϱ`-weakly convex `g`,
`0 < lam`, and `ϱ * lam < 1`. -/
theorem forwardBackwardEnvelope_ne_bot_of_weaklyConvex (f : H → ℝ) {ϱ lam : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) (x : H) :
    VariationalAnalysis.forwardBackwardEnvelope f g lam x ≠ ⊥ := by
  rw [VariationalAnalysis.forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f g hlam.ne' x]
  exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _,
    highOrderMoreauEnv_ne_bot_of_weaklyConvex hg hlam hrho_lam (x - lam • gradient f x)⟩

/-- Upper finiteness `forwardBackwardEnvelope f g lam x ≠ ⊤` for `ϱ`-weakly convex `g` and
`0 < lam`. -/
theorem forwardBackwardEnvelope_ne_top_of_weaklyConvex (f : H → ℝ) {ϱ lam : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (x : H) :
    VariationalAnalysis.forwardBackwardEnvelope f g lam x ≠ ⊤ := by
  rw [VariationalAnalysis.forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f g hlam.ne' x]
  exact EReal.add_ne_top (EReal.coe_ne_top _)
    (highOrderMoreauEnv_ne_top_of_weaklyConvex hg (x - lam • gradient f x))

/-- Exact real-valued representation of `forwardBackwardEnvelope` via `highOrderMoreauEnv`
(`main.tex:1006`):
`(φ_λ(x)).toReal = f x - (λ / 2) ‖∇f(x)‖ ^ 2 + (e_λ g (F_λ(x))).toReal`. -/
theorem toReal_forwardBackwardEnvelope_eq_moreau (f : H → ℝ) {ϱ lam : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) (x : H) :
    (VariationalAnalysis.forwardBackwardEnvelope f g lam x).toReal =
      f x - (lam / 2) * ‖gradient f x‖ ^ 2 +
        (VariationalAnalysis.highOrderMoreauEnv g 2 lam (forwardStep f lam x)).toReal := by
  rw [VariationalAnalysis.forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f g hlam.ne' x,
    forwardStep_apply]
  have hbot := highOrderMoreauEnv_ne_bot_of_weaklyConvex hg hlam hrho_lam (x - lam • gradient f x)
  have htop := highOrderMoreauEnv_ne_top_of_weaklyConvex hg (lam := lam) (x - lam • gradient f x)
  rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) htop hbot, EReal.toReal_coe]

/-- Exact Fréchet differentiability and gradient formula (`\eqref{eq:grad FBE}`,
`main.tex:1009-1012`) for `(forwardBackwardEnvelope f g lam ·).toReal` when `f` is `C²` at `x`,
`g` is `ϱ`-weakly convex, `0 < lam`, and `ϱ * lam < 1`. -/
theorem hasGradientAt_forwardBackwardEnvelope_of_weaklyConvex {f : H → ℝ} {g : H → EReal}
    {ϱ lam : ℝ} {x : H} (hf : ContDiffAt ℝ 2 f x) (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam)
    (hrho_lam : ϱ * lam < 1) :
    HasGradientAt (fun z : H ↦ (VariationalAnalysis.forwardBackwardEnvelope f g lam z).toReal)
      (lam⁻¹ • ((ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x)
        (x - compositeProxOp f g lam x))) x := by
  let e : H → ℝ := fun z ↦ (VariationalAnalysis.highOrderMoreauEnv g 2 lam z).toReal
  let G : H → H := forwardStep f lam
  let L : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x
  have hfun : (fun z : H ↦ (VariationalAnalysis.forwardBackwardEnvelope f g lam z).toReal) =
      fun z ↦ (f z + e (G z)) - (lam / 2) * ‖gradient f z‖ ^ 2 := by
    ext z; rw [toReal_forwardBackwardEnvelope_eq_moreau f hg hlam hrho_lam z]; dsimp [e, G]; ring
  rw [hfun]
  have hf_diff : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hH_diff : DifferentiableAt ℝ (gradient f) x :=
    (hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hG_fd : HasFDerivAt G L x := by
    have hEq : G = fun z : H ↦ z - lam • gradient f z := funext (forwardStep_apply f lam)
    rw [hEq]; exact (hasFDerivAt_id x).sub (hH_diff.hasFDerivAt.const_smul lam)
  have he_grad : HasGradientAt e (lam⁻¹ • (G x - compositeProxOp f g lam x)) (G x) := by
    rw [compositeProxOp_apply]
    exact hasGradientAt_moreauEnv_of_weaklyConvex hg hlam hrho_lam (G x)
  have hsymm : ∀ a b : H,
      ⟪fderiv ℝ (gradient f) x a, b⟫_ℝ = ⟪a, fderiv ℝ (gradient f) x b⟫_ℝ :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient hf_ev hH_diff.hasFDerivAt
  have heG_grad : HasGradientAt (fun z ↦ e (G z))
      (L (lam⁻¹ • (G x - compositeProxOp f g lam x))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (he_grad.hasFDerivAt.comp x hG_fd).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    change ⟪lam⁻¹ • (G x - compositeProxOp f g lam x), L v⟫_ℝ =
      ⟪L (lam⁻¹ • (G x - compositeProxOp f g lam x)), v⟫_ℝ
    simp only [L, sub_apply, ContinuousLinearMap.id_apply, smul_apply, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, hsymm _ v]
  have hfirst : HasGradientAt (fun z ↦ f z + e (G z))
      (gradient f x + L (lam⁻¹ • (G x - compositeProxOp f g lam x))) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact hf_diff.hasGradientAt.hasFDerivAt.add heG_grad.hasFDerivAt
  have hsecond := VariationalAnalysis.hasGradientAt_half_mul_norm_sq_gradient hf lam
  have hsub : HasGradientAt (fun z ↦ (f z + e (G z)) - (lam / 2) * ‖gradient f z‖ ^ 2)
      ((gradient f x + L (lam⁻¹ • (G x - compositeProxOp f g lam x))) -
        lam • fderiv ℝ (gradient f) x (gradient f x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact hfirst.hasFDerivAt.sub hsecond.hasFDerivAt
  have hvec : (gradient f x + L (lam⁻¹ • (G x - compositeProxOp f g lam x))) -
      lam • fderiv ℝ (gradient f) x (gradient f x) =
      lam⁻¹ • (L (x - compositeProxOp f g lam x)) := by
    have hGx : G x - compositeProxOp f g lam x =
        (x - compositeProxOp f g lam x) - lam • gradient f x := by
      dsimp only [G]; rw [forwardStep_apply]; abel
    rw [hGx]
    simp only [L, map_sub, map_smul, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      smul_sub, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    abel
  exact hvec ▸ hsub

/-- Gradient evaluation formula (`\eqref{eq:grad FBE}`, `main.tex:1009-1012`) for
`(forwardBackwardEnvelope f g lam ·).toReal`. -/
theorem gradient_forwardBackwardEnvelope_of_weaklyConvex {f : H → ℝ} {g : H → EReal}
    {ϱ lam : ℝ} {x : H} (hf : ContDiffAt ℝ 2 f x) (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam)
    (hrho_lam : ϱ * lam < 1) :
    gradient (fun z : H ↦ (VariationalAnalysis.forwardBackwardEnvelope f g lam z).toReal) x =
      lam⁻¹ • ((ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x)
        (x - compositeProxOp f g lam x)) :=
  (hasGradientAt_forwardBackwardEnvelope_of_weaklyConvex hf hg hlam hrho_lam).gradient

/-- `C¹` smoothness of `(forwardBackwardEnvelope f g lam ·).toReal` (`main.tex:1008`) when
`f` is `C²`, `g` is `ϱ`-weakly convex, `0 < lam`, and `ϱ * lam < 1`. -/
theorem contDiff_one_forwardBackwardEnvelope_of_weaklyConvex {f : H → ℝ} {g : H → EReal}
    {ϱ lam : ℝ} (hf : ContDiff ℝ 2 f) (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam)
    (hrho_lam : ϱ * lam < 1) :
    ContDiff ℝ 1
      (fun z : H ↦ (VariationalAnalysis.forwardBackwardEnvelope f g lam z).toReal) := by
  let φ : H → ℝ := fun z ↦ (VariationalAnalysis.forwardBackwardEnvelope f g lam z).toReal
  have hdiff : Differentiable ℝ φ := fun z ↦
    (hasGradientAt_forwardBackwardEnvelope_of_weaklyConvex hf.contDiffAt hg hlam
      hrho_lam).differentiableAt
  have hfd : fderiv ℝ φ = fun z : H ↦
      InnerProductSpace.toDual ℝ H (lam⁻¹ •
        ((ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) z)
          (z - compositeProxOp f g lam z))) :=
    funext fun z ↦
      (hasGradientAt_forwardBackwardEnvelope_of_weaklyConvex hf.contDiffAt hg hlam
        hrho_lam).hasFDerivAt.fderiv
  rw [contDiff_one_iff_fderiv]
  refine ⟨hdiff, ?_⟩
  rw [hfd]
  have hL_cont : Continuous (fun z : H ↦
      ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) z) :=
    continuous_const.sub
      (((hf.gradient_right (m := 1) le_rfl).continuous_fderiv one_ne_zero).const_smul lam)
  have hv_cont : Continuous (fun z : H ↦ z - compositeProxOp f g lam z) :=
    continuous_id.sub (continuous_compositeProxOp (hf.of_le one_le_two) hg hlam hrho_lam)
  exact (InnerProductSpace.toDual ℝ H).continuous.comp
    (continuous_const.smul (isBoundedBilinearMap_apply.continuous.comp (hL_cont.prodMk hv_cont)))

/-- Lower finiteness of `forwardBackwardSurrogate` everywhere on `H × ℝ`. -/
theorem forwardBackwardSurrogate_ne_bot_of_weaklyConvex (f : H → ℝ) {L ϱ lam : ℝ}
    {g : H → EReal} (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1)
    (p : H × ℝ) :
    forwardBackwardSurrogate f g L ϱ lam p ≠ ⊥ := by
  rw [forwardBackwardSurrogate_def]
  exact EReal.add_ne_bot_iff.2
    ⟨forwardBackwardEnvelope_ne_bot_of_weaklyConvex f hg hlam hrho_lam p.1, EReal.coe_ne_bot _⟩

/-- Upper finiteness of `forwardBackwardSurrogate` everywhere on `H × ℝ`. -/
theorem forwardBackwardSurrogate_ne_top_of_weaklyConvex (f : H → ℝ) {L ϱ lam : ℝ}
    {g : H → EReal} (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (p : H × ℝ) :
    forwardBackwardSurrogate f g L ϱ lam p ≠ ⊤ := by
  rw [forwardBackwardSurrogate_def]
  exact EReal.add_ne_top
    (forwardBackwardEnvelope_ne_top_of_weaklyConvex f hg hlam p.1) (EReal.coe_ne_top _)

/-- Real-valued formula for `forwardBackwardSurrogate` at `(x, ε)`. -/
theorem toReal_forwardBackwardSurrogate_eq (f : H → ℝ) {L ϱ lam : ℝ} {g : H → EReal}
    (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) (x : H) (ε : ℝ) :
    (forwardBackwardSurrogate f g L ϱ lam (x, ε)).toReal =
      (VariationalAnalysis.forwardBackwardEnvelope f g lam x).toReal +
        ipgmSurrogateConst L ϱ lam * ε ^ 2 := by
  rw [forwardBackwardSurrogate_apply,
    EReal.toReal_add (forwardBackwardEnvelope_ne_top_of_weaklyConvex f hg hlam x)
      (forwardBackwardEnvelope_ne_bot_of_weaklyConvex f hg hlam hrho_lam x)
      (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]

/-- Fréchet differentiability and explicit derivative of the real-valued surrogate
`(forwardBackwardSurrogate f g L ϱ lam ·).toReal` on `H × ℝ`. -/
theorem hasFDerivAt_toReal_forwardBackwardSurrogate {f : H → ℝ} {g : H → EReal} {L ϱ lam : ℝ}
    {x : H} (ε : ℝ) (hf : ContDiffAt ℝ 2 f x) (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam)
    (hrho_lam : ϱ * lam < 1) :
    HasFDerivAt (fun p : H × ℝ ↦ (forwardBackwardSurrogate f g L ϱ lam p).toReal)
      ((innerSL ℝ (gradient (fun z ↦
          (VariationalAnalysis.forwardBackwardEnvelope f g lam z).toReal) x)).comp
        (ContinuousLinearMap.fst ℝ H ℝ) +
        (2 * ipgmSurrogateConst L ϱ lam * ε) • ContinuousLinearMap.snd ℝ H ℝ) (x, ε) := by
  have hfun : (fun p : H × ℝ ↦ (forwardBackwardSurrogate f g L ϱ lam p).toReal) =
      fun p ↦ (VariationalAnalysis.forwardBackwardEnvelope f g lam p.1).toReal +
        ipgmSurrogateConst L ϱ lam * p.2 ^ 2 := by
    ext ⟨z, t⟩; exact toReal_forwardBackwardSurrogate_eq f hg hlam hrho_lam z t
  rw [hfun]
  have h1 : HasFDerivAt
      (fun p : H × ℝ ↦ (VariationalAnalysis.forwardBackwardEnvelope f g lam p.1).toReal)
      ((innerSL ℝ (gradient (fun z ↦
          (VariationalAnalysis.forwardBackwardEnvelope f g lam z).toReal) x)).comp
        (ContinuousLinearMap.fst ℝ H ℝ)) (x, ε) := by
    have hg_fd := (hasGradientAt_forwardBackwardEnvelope_of_weaklyConvex hf hg hlam
      hrho_lam).hasFDerivAt
    have hgrad_eq : gradient (fun z ↦
        (VariationalAnalysis.forwardBackwardEnvelope f g lam z).toReal) x =
        lam⁻¹ • ((ContinuousLinearMap.id ℝ H - lam • fderiv ℝ (gradient f) x)
          (x - compositeProxOp f g lam x)) :=
      gradient_forwardBackwardEnvelope_of_weaklyConvex hf hg hlam hrho_lam
    rw [hgrad_eq]
    have hfst : HasFDerivAt (fun p : H × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ H ℝ) (x, ε) :=
      hasFDerivAt_fst
    exact (hg_fd.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)).comp (x, ε) hfst
  have h2 : HasFDerivAt (fun p : H × ℝ ↦ ipgmSurrogateConst L ϱ lam * p.2 ^ 2)
      ((2 * ipgmSurrogateConst L ϱ lam * ε) • ContinuousLinearMap.snd ℝ H ℝ) (x, ε) := by
    have hsnd : HasFDerivAt (fun p : H × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ H ℝ) (x, ε) :=
      hasFDerivAt_snd
    have hmul : HasFDerivAt (fun p : H × ℝ ↦ p.2 * p.2)
        ((2 * ε) • ContinuousLinearMap.snd ℝ H ℝ) (x, ε) :=
      (hsnd.mul hsnd).congr_fderiv (by rw [← add_smul, ← two_mul])
    have hsq : HasFDerivAt (fun p : H × ℝ ↦ p.2 ^ 2)
        ((2 * ε) • ContinuousLinearMap.snd ℝ H ℝ) (x, ε) :=
      hmul.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by simp [sq])
    exact (hsq.const_mul (ipgmSurrogateConst L ϱ lam)).congr_fderiv
      (by rw [smul_smul]; congr 1; ring)
  exact h1.add h2

/-- `C¹` smoothness of `(forwardBackwardSurrogate f g L ϱ lam ·).toReal` on `H × ℝ`. -/
theorem contDiff_one_toReal_forwardBackwardSurrogate {f : H → ℝ} {g : H → EReal} {L ϱ lam : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam)
    (hrho_lam : ϱ * lam < 1) :
    ContDiff ℝ 1 (fun p : H × ℝ ↦ (forwardBackwardSurrogate f g L ϱ lam p).toReal) := by
  have hfun : (fun p : H × ℝ ↦ (forwardBackwardSurrogate f g L ϱ lam p).toReal) =
      fun p ↦ (VariationalAnalysis.forwardBackwardEnvelope f g lam p.1).toReal +
        ipgmSurrogateConst L ϱ lam * p.2 ^ 2 := by
    ext ⟨z, t⟩; exact toReal_forwardBackwardSurrogate_eq f hg hlam hrho_lam z t
  rw [hfun]
  exact ((contDiff_one_forwardBackwardEnvelope_of_weaklyConvex hf hg hlam hrho_lam).comp
    contDiff_fst).add (contDiff_const.mul (contDiff_snd.pow 2))

omit [CompleteSpace H] in
private lemma opNorm_innerSL_le (v : H) : ‖innerSL ℝ v‖ ≤ ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ ?_
  rw [innerSL_apply_apply, Real.norm_eq_abs]
  exact abs_real_inner_le_norm v w

omit [CompleteSpace H] in
private lemma opNorm_fst_le_one : ‖ContinuousLinearMap.fst ℝ H ℝ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
  simpa only [ContinuousLinearMap.coe_fst', one_mul] using norm_fst_le p

omit [CompleteSpace H] in
private lemma opNorm_snd_le_one : ‖ContinuousLinearMap.snd ℝ H ℝ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
  simpa only [ContinuousLinearMap.coe_snd', one_mul] using norm_snd_le p

/-- Norm bound on the Fréchet derivative of the real-valued surrogate (`main.tex:1079`). -/
theorem norm_fderiv_toReal_forwardBackwardSurrogate_le {f : H → ℝ} {g : H → EReal} {L ϱ lam : ℝ}
    {x : H} (ε : ℝ) (hf : ContDiffAt ℝ 2 f x) (hg : IsWeaklyConvex ϱ g) (hlam : 0 < lam)
    (hrho_lam : ϱ * lam < 1) :
    ‖fderiv ℝ (fun p : H × ℝ ↦ (forwardBackwardSurrogate f g L ϱ lam p).toReal) (x, ε)‖ ≤
      ‖gradient (fun z ↦ (VariationalAnalysis.forwardBackwardEnvelope f g lam z).toReal) x‖ +
        |2 * ipgmSurrogateConst L ϱ lam * ε| := by
  rw [(hasFDerivAt_toReal_forwardBackwardSurrogate ε hf hg hlam hrho_lam).fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖(innerSL ℝ (gradient (fun z ↦
            (VariationalAnalysis.forwardBackwardEnvelope f g lam z).toReal) x)).comp
            (ContinuousLinearMap.fst ℝ H ℝ)‖
        ≤ ‖innerSL ℝ (gradient (fun z ↦
            (VariationalAnalysis.forwardBackwardEnvelope f g lam z).toReal) x)‖ *
            ‖ContinuousLinearMap.fst ℝ H ℝ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖gradient (fun z ↦
            (VariationalAnalysis.forwardBackwardEnvelope f g lam z).toReal) x‖ * 1 :=
          mul_le_mul (opNorm_innerSL_le _) opNorm_fst_le_one (norm_nonneg _) (norm_nonneg _)
      _ = ‖gradient (fun z ↦
            (VariationalAnalysis.forwardBackwardEnvelope f g lam z).toReal) x‖ := mul_one _
  · calc ‖(2 * ipgmSurrogateConst L ϱ lam * ε) • ContinuousLinearMap.snd ℝ H ℝ‖
        = |2 * ipgmSurrogateConst L ϱ lam * ε| * ‖ContinuousLinearMap.snd ℝ H ℝ‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |2 * ipgmSurrogateConst L ϱ lam * ε| * 1 :=
          mul_le_mul_of_nonneg_left opNorm_snd_le_one (abs_nonneg _)
      _ = |2 * ipgmSurrogateConst L ϱ lam * ε| := mul_one _

/-- Limiting subdifferential singleton collapse for `forwardBackwardSurrogate`. -/
theorem limitingSubdiff_forwardBackwardSurrogate_eq_singleton {f : H → ℝ} {g : H → EReal}
    {L ϱ lam : ℝ} {x : H} (ε : ℝ) (hf : ContDiff ℝ 2 f) (hg : IsWeaklyConvex ϱ g)
    (hlam : 0 < lam) (hrho_lam : ϱ * lam < 1) :
    VariationalAnalysis.limitingSubdiff (forwardBackwardSurrogate f g L ϱ lam) (x, ε) =
      {fderiv ℝ (fun p : H × ℝ ↦ (forwardBackwardSurrogate f g L ϱ lam p).toReal) (x, ε)} := by
  have hfun : forwardBackwardSurrogate f g L ϱ lam =
      fun p : H × ℝ ↦ ((forwardBackwardSurrogate f g L ϱ lam p).toReal : EReal) :=
    funext fun p ↦ (EReal.coe_toReal
      (forwardBackwardSurrogate_ne_top_of_weaklyConvex f hg hlam p)
      (forwardBackwardSurrogate_ne_bot_of_weaklyConvex f hg hlam hrho_lam p)).symm
  conv_lhs => rw [hfun]
  exact VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
    ((contDiff_one_toReal_forwardBackwardSurrogate hf hg hlam hrho_lam).contDiffAt)

end EnvelopeAndSurrogate

/-! ### Surrogate Properties (`Proposition 3.20`) -/

section PropertiesSurrogate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma x_succ_eq_p_of_notMem_nullIter {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) {k : ℕ} (hk : k ∉ nullIterSet A.x) : A.x (k + 1) = A.p k := by
  have hgt : A.r k + A.eps k < ‖A.gSeq k‖ := by
    by_contra hle; push Not at hle
    exact hk (mem_nullIterSet_iff.2 (by rw [A.x_succ k, ite_eq_left hle]))
  rw [A.x_succ k, ite_eq_right (not_le_of_gt hgt)]

private lemma min_subproblem_tol_eq {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (hrho : ∀ k : ℕ, A.rho k = ipgmConst L ϱ A.lam * A.eps k ^ 2)
    (k : ℕ) :
    min (A.lam * (1 - A.lam * ϱ) * A.eps k ^ 2 / 2) (A.rho k) =
      ipgmSurrogateConst L ϱ A.lam * A.eps k ^ 2 := by
  rw [hrho k, ipgmSurrogateConst_def,
    show A.lam * (1 - A.lam * ϱ) * A.eps k ^ 2 / 2 =
      (A.lam * (1 - A.lam * ϱ) / 2) * A.eps k ^ 2 by ring,
    min_mul_of_nonneg _ _ (sq_nonneg (A.eps k))]

private lemma eps_le_r_of_ipgm {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (A : InexactPGM f g L ϱ) (heps_le : A.eps 0 ≤ A.r 0) (htheta_le : A.theta ≤ A.mu)
    (k : ℕ) : A.eps k ≤ A.r k := by
  induction k with
  | zero => exact heps_le
  | succ k ih =>
    rw [A.eps_succ k, A.r_succ k]
    split_ifs
    · exact mul_le_mul htheta_le ih (A.eps_pos_all k).le A.mu_mem.1.le
    · exact ih

/-- Explicit-constant form of `Proposition 3.20` (`\label{properties surrogate}`,
`main.tex:1024-1085`), holding for all `k ∉ nullIterSet A.x` with
`a₁ = ipgmC1 L ϱ A.lam / (16 * A.lam ^ 2)` and
`a₂ = 2 * (A.lam⁻¹ + L + ipgmSurrogateConst L ϱ A.lam * A.lam⁻¹)`. -/
theorem properties_surrogate_explicit [FiniteDimensional ℝ H] {f : H → ℝ} {g : H → EReal}
    {L ϱ : ℝ} (hf_c2 : ContDiff ℝ 2 f) (hL_pos : 0 < L)
    (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f)) (hg : IsWeaklyConvex ϱ g)
    (A : InexactPGM f g L ϱ) (heps_le : A.eps 0 ≤ A.r 0) (htheta_le : A.theta ≤ A.mu)
    (hrho : ∀ k : ℕ, A.rho k = ipgmConst L ϱ A.lam * A.eps k ^ 2) {k : ℕ}
    (hk : k ∉ nullIterSet A.x) :
    let a₁ : ℝ := ipgmC1 L ϱ A.lam / (16 * A.lam ^ 2)
    let a₂ : ℝ := 2 * (A.lam⁻¹ + L + ipgmSurrogateConst L ϱ A.lam * A.lam⁻¹)
    0 < a₁ ∧ 0 < a₂ ∧
      ((f (A.x (k + 1)) : EReal) + g (A.x (k + 1)) ≤
        forwardBackwardSurrogate f g L ϱ A.lam (A.x k, A.eps k)) ∧
      (forwardBackwardSurrogate f g L ϱ A.lam (A.x k, A.eps k) ≤
        (f (A.x k) : EReal) + g (A.x k) +
          ((ipgmSurrogateConst L ϱ A.lam * A.eps k ^ 2 : ℝ) : EReal)) ∧
      (((f (A.x (k + 1)) : EReal) + g (A.x (k + 1))) +
          ((a₁ * ‖A.x (k + 1) - A.x k‖ ^ 2 : ℝ) : EReal) ≤
        (f (A.x k) : EReal) + g (A.x k)) ∧
      ‖fderiv ℝ (fun p : H × ℝ ↦ (forwardBackwardSurrogate f g L ϱ A.lam p).toReal)
        (A.x k, A.eps k)‖ ≤ a₂ * ‖A.x k - A.x (k + 1)‖ := by
  have hf_c1 : ContDiff ℝ 1 f := hf_c2.of_le one_le_two
  have hf_desc : SatisfiesDescent f L := SatisfiesDescent.of_hasLipschitzGrad hL_pos hf_c1 hf_lip
  have hrl : ϱ * A.lam < 1 := A.rho_mul_lam_lt hf_desc hg
  have hlam_pos : 0 < A.lam := A.lam_pos
  have hc1_pos : 0 < ipgmC1 L ϱ A.lam := ipgmC1_pos hlam_pos A.step_lt
  have hsc_pos : 0 < ipgmSurrogateConst L ϱ A.lam :=
    ipgmSurrogateConst_pos hlam_pos hrl A.step_lt
  let a₁ : ℝ := ipgmC1 L ϱ A.lam / (16 * A.lam ^ 2)
  let a₂ : ℝ := 2 * (A.lam⁻¹ + L + ipgmSurrogateConst L ϱ A.lam * A.lam⁻¹)
  have ha₁_pos : 0 < a₁ := div_pos hc1_pos (by positivity)
  have ha₂_pos : 0 < a₂ := by positivity
  have hxp : A.x (k + 1) = A.p k := x_succ_eq_p_of_notMem_nullIter A hk
  have hpart1_a : (f (A.x (k + 1)) : EReal) + g (A.x (k + 1)) ≤
      forwardBackwardSurrogate f g L ϱ A.lam (A.x k, A.eps k) := by
    have hp := A.p_spec k
    rw [min_subproblem_tol_eq A hrho k, ← hxp] at hp
    have hadd := add_le_add le_rfl hp
      (a := ((f (A.x k) - A.lam / 2 * ‖gradient f (A.x k)‖ ^ 2 : ℝ) : EReal))
    rw [← add_assoc] at hadd
    conv at hadd =>
      rhs
      rw [forwardStep_apply,
        ← VariationalAnalysis.forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f g hlam_pos.ne'
          (A.x k), ← forwardBackwardSurrogate_apply]
    have hquad : ((f (A.x (k + 1)) : EReal) + g (A.x (k + 1))) ≤
        ((f (A.x k) - A.lam / 2 * ‖gradient f (A.x k)‖ ^ 2 : ℝ) : EReal) +
          VariationalAnalysis.highOrderProxObj g 2 A.lam (forwardStep f A.lam (A.x k))
            (A.x (k + 1)) := by
      rw [VariationalAnalysis.highOrderProxObj_apply, forwardStep_apply, Real.rpow_two]
      conv_rhs => rw [add_comm (g (A.x (k + 1))) _, ← add_assoc, ← EReal.coe_add]
      rw [add_comm ((f (A.x (k + 1)) : ℝ) : EReal) (g (A.x (k + 1))),
        add_comm _ (g (A.x (k + 1)))]
      refine add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)
      have hnorm : ‖(A.x k - A.lam • gradient f (A.x k)) - A.x (k + 1)‖ ^ 2 =
          ‖A.x (k + 1) - A.x k‖ ^ 2 + 2 * A.lam * ⟪gradient f (A.x k), A.x (k + 1) - A.x k⟫_ℝ +
            A.lam ^ 2 * ‖gradient f (A.x k)‖ ^ 2 := by
        rw [show (A.x k - A.lam • gradient f (A.x k)) - A.x (k + 1) =
            -((A.x (k + 1) - A.x k) + A.lam • gradient f (A.x k)) by module,
          norm_neg, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hlam_pos.le, mul_pow,
          real_inner_smul_right, real_inner_comm (A.x (k + 1) - A.x k)]
        ring
      have hident : f (A.x k) - A.lam / 2 * ‖gradient f (A.x k)‖ ^ 2 +
          ‖(A.x k - A.lam • gradient f (A.x k)) - A.x (k + 1)‖ ^ 2 / (2 * A.lam) =
          f (A.x k) + ⟪gradient f (A.x k), A.x (k + 1) - A.x k⟫_ℝ +
            ‖A.x (k + 1) - A.x k‖ ^ 2 / (2 * A.lam) := by
        rw [hnorm]; field_simp [hlam_pos.ne']; ring
      have hL_lam : L * A.lam < 1 := by
        have hϱ := (isWeaklyConvex_iff.1 hg).1
        nlinarith [A.step_lt]
      have hdesc_f := (satisfiesDescent_iff.1 hf_desc).2.2 (A.x (k + 1)) (A.x k)
      have hnorm_le : (L / 2) * ‖A.x (k + 1) - A.x k‖ ^ 2 ≤
          ‖A.x (k + 1) - A.x k‖ ^ 2 / (2 * A.lam) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ two_pos (by positivity)]
        nlinarith [sq_nonneg ‖A.x (k + 1) - A.x k‖, hL_lam]
      linarith [hident]
    exact hquad.trans hadd
  have hpart1_b : forwardBackwardSurrogate f g L ϱ A.lam (A.x k, A.eps k) ≤
      (f (A.x k) : EReal) + g (A.x k) +
        ((ipgmSurrogateConst L ϱ A.lam * A.eps k ^ 2 : ℝ) : EReal) := by
    rw [forwardBackwardSurrogate_apply]
    exact add_le_add (forwardBackwardEnvelope_le_composite f g A.lam (A.x k)) le_rfl
  have heps_k : A.eps k ≤ A.r k := eps_le_r_of_ipgm A heps_le htheta_le k
  have hpart2 : ((f (A.x (k + 1)) : EReal) + g (A.x (k + 1))) +
      ((a₁ * ‖A.x (k + 1) - A.x k‖ ^ 2 : ℝ) : EReal) ≤ (f (A.x k) : EReal) + g (A.x k) := by
    have hadapt := A.adaptive_descent_ereal hf_desc hg heps_le htheta_le hrho k
    have hstep_le : A.step k ≤ 2 * A.lam := A.step_le_two_mul_lam heps_k
    have hstep_pos : 0 < A.step k := lt_of_lt_of_le hlam_pos (A.lam_le_step k)
    have hdx : ‖A.x (k + 1) - A.x k‖ ≤ (2 * A.lam) * ‖A.dir k‖ := by
      rw [A.x_succ_eq_add_step_smul_dir k, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hstep_pos.le]
      exact mul_le_mul_of_nonneg_right hstep_le (norm_nonneg _)
    have ha₁_le : a₁ * ‖A.x (k + 1) - A.x k‖ ^ 2 ≤ (ipgmC1 L ϱ A.lam / 4) * ‖A.dir k‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hdx 2
      have hpow : ((2 * A.lam) * ‖A.dir k‖) ^ 2 = (4 * A.lam ^ 2) * ‖A.dir k‖ ^ 2 := by ring
      rw [hpow] at hsq
      have hid : a₁ * ((4 * A.lam ^ 2) * ‖A.dir k‖ ^ 2) =
          (ipgmC1 L ϱ A.lam / 4) * ‖A.dir k‖ ^ 2 := by
        dsimp only [a₁]; field_simp [hlam_pos.ne']; ring
      calc a₁ * ‖A.x (k + 1) - A.x k‖ ^ 2
          ≤ a₁ * ((4 * A.lam ^ 2) * ‖A.dir k‖ ^ 2) := mul_le_mul_of_nonneg_left hsq ha₁_pos.le
        _ = (ipgmC1 L ϱ A.lam / 4) * ‖A.dir k‖ ^ 2 := hid
    exact (add_le_add le_rfl (EReal.coe_le_coe_iff.2 ha₁_le)).trans hadapt
  have hpart3 : ‖fderiv ℝ (fun p : H × ℝ ↦ (forwardBackwardSurrogate f g L ϱ A.lam p).toReal)
      (A.x k, A.eps k)‖ ≤ a₂ * ‖A.x k - A.x (k + 1)‖ := by
    have hsurr := norm_fderiv_toReal_forwardBackwardSurrogate_le (L := L) (A.eps k)
      (hf_c2.contDiffAt (x := A.x k)) hg hlam_pos hrl
    have heps_pos : 0 < A.eps k := A.eps_pos_all k
    rw [abs_of_pos (by positivity)] at hsurr
    have hhess_all : ∀ x : H, ‖fderiv ℝ (gradient f) x‖ ≤ L :=
      ((prop_characterize_descent_tfae hf_c2 hL_pos).out 1 3).1
        (TauCeti.hasLipschitzGrad_iff.1 hf_lip).2.2
    have hhess_le : ‖fderiv ℝ (gradient f) (A.x k)‖ ≤ L := hhess_all (A.x k)
    have hI_le : ‖ContinuousLinearMap.id ℝ H - A.lam • fderiv ℝ (gradient f) (A.x k)‖ ≤
        1 + A.lam * L := by
      calc ‖ContinuousLinearMap.id ℝ H - A.lam • fderiv ℝ (gradient f) (A.x k)‖
          ≤ ‖ContinuousLinearMap.id ℝ H‖ + ‖A.lam • fderiv ℝ (gradient f) (A.x k)‖ :=
            norm_sub_le _ _
        _ ≤ 1 + A.lam * ‖fderiv ℝ (gradient f) (A.x k)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
            exact add_le_add ContinuousLinearMap.norm_id_le le_rfl
        _ ≤ 1 + A.lam * L := by gcongr
    have hgrad_fbe :
        ‖gradient (fun z ↦ (VariationalAnalysis.forwardBackwardEnvelope f g A.lam z).toReal)
          (A.x k)‖ ≤ (A.lam⁻¹ + L) * ‖A.x k - A.x (k + 1)‖ + (1 + A.lam * L) * A.eps k := by
      rw [gradient_forwardBackwardEnvelope_of_weaklyConvex (hf_c2.contDiffAt (x := A.x k))
        hg hlam_pos hrl, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam_pos.le)]
      have h1 : ‖(ContinuousLinearMap.id ℝ H - A.lam • fderiv ℝ (gradient f) (A.x k))
          (A.x k - compositeProxOp f g A.lam (A.x k))‖ ≤
          (1 + A.lam * L) * ‖A.x k - compositeProxOp f g A.lam (A.x k)‖ :=
        ((ContinuousLinearMap.id ℝ H - A.lam • fderiv ℝ (gradient f) (A.x k)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hI_le (norm_nonneg _))
      have htri : ‖A.x k - compositeProxOp f g A.lam (A.x k)‖ ≤
          ‖A.x k - A.x (k + 1)‖ + A.lam * A.eps k := by
        have hp_err := (A.norm_p_sub_compositeProxOp_le hf_desc hg k).trans (min_le_left _ _)
        rw [← hxp] at hp_err
        calc ‖A.x k - compositeProxOp f g A.lam (A.x k)‖
            = ‖(A.x k - A.x (k + 1)) + (A.x (k + 1) - compositeProxOp f g A.lam (A.x k))‖ := by
              congr 1; abel
          _ ≤ ‖A.x k - A.x (k + 1)‖ + ‖A.x (k + 1) - compositeProxOp f g A.lam (A.x k)‖ :=
              norm_add_le _ _
          _ ≤ ‖A.x k - A.x (k + 1)‖ + A.lam * A.eps k := add_le_add le_rfl hp_err
      calc A.lam⁻¹ * ‖(ContinuousLinearMap.id ℝ H - A.lam • fderiv ℝ (gradient f) (A.x k))
            (A.x k - compositeProxOp f g A.lam (A.x k))‖
          ≤ A.lam⁻¹ * ((1 + A.lam * L) * ‖A.x k - compositeProxOp f g A.lam (A.x k)‖) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hlam_pos.le)
        _ ≤ A.lam⁻¹ * ((1 + A.lam * L) * (‖A.x k - A.x (k + 1)‖ + A.lam * A.eps k)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left htri (by positivity)) (inv_nonneg.2 hlam_pos.le)
        _ = (A.lam⁻¹ + L) * ‖A.x k - A.x (k + 1)‖ + (1 + A.lam * L) * A.eps k := by
            field_simp [hlam_pos.ne']
    have heps_dx : A.eps k ≤ A.lam⁻¹ * ‖A.x k - A.x (k + 1)‖ := by
      have hd_ge := (A.toInexactZeroScheme hf_desc hg).eps_le_norm_d_of_notMem_nullIter
        (k := k) (by rwa [A.toInexactZeroScheme_x hf_desc hg])
        (by rwa [A.toInexactZeroScheme_eps hf_desc hg, A.toInexactZeroScheme_r hf_desc hg])
      rw [A.toInexactZeroScheme_eps hf_desc hg, A.toInexactZeroScheme_d hf_desc hg] at hd_ge
      have hstep_pos : 0 < A.step k := lt_of_lt_of_le hlam_pos (A.lam_le_step k)
      have hdx : A.lam * ‖A.dir k‖ ≤ ‖A.x k - A.x (k + 1)‖ := by
        rw [norm_sub_rev, A.x_succ_eq_add_step_smul_dir k, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hstep_pos.le]
        exact mul_le_mul_of_nonneg_right (A.lam_le_step k) (norm_nonneg _)
      calc A.eps k ≤ ‖A.dir k‖ := hd_ge
        _ = A.lam⁻¹ * (A.lam * ‖A.dir k‖) := by field_simp [hlam_pos.ne']
        _ ≤ A.lam⁻¹ * ‖A.x k - A.x (k + 1)‖ :=
            mul_le_mul_of_nonneg_left hdx (inv_nonneg.2 hlam_pos.le)
    calc ‖fderiv ℝ (fun p : H × ℝ ↦ (forwardBackwardSurrogate f g L ϱ A.lam p).toReal)
          (A.x k, A.eps k)‖
        ≤ (A.lam⁻¹ + L) * ‖A.x k - A.x (k + 1)‖ +
            (1 + A.lam * L + 2 * ipgmSurrogateConst L ϱ A.lam) * A.eps k := by linarith
      _ ≤ (A.lam⁻¹ + L) * ‖A.x k - A.x (k + 1)‖ +
            (1 + A.lam * L + 2 * ipgmSurrogateConst L ϱ A.lam) *
              (A.lam⁻¹ * ‖A.x k - A.x (k + 1)‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left heps_dx (by positivity))
      _ = a₂ * ‖A.x k - A.x (k + 1)‖ := by dsimp only [a₂]; field_simp [hlam_pos.ne']; ring
  exact ⟨ha₁_pos, ha₂_pos, hpart1_a, hpart1_b, hpart2, hpart3⟩

/-- `Proposition 3.20` (`\label{properties surrogate}`, `main.tex:1024-1085`):
surrogate value sandwich, quadratic objective descent, and surrogate gradient bound at all
non-null iterations `k ∉ nullIterSet A.x`. -/
theorem properties_surrogate [FiniteDimensional ℝ H] {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hL_pos : 0 < L)
    (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f)) (hg : IsWeaklyConvex ϱ g)
    (A : InexactPGM f g L ϱ) (heps_le : A.eps 0 ≤ A.r 0) (htheta_le : A.theta ≤ A.mu)
    (hrho : ∀ k : ℕ, A.rho k = ipgmConst L ϱ A.lam * A.eps k ^ 2) :
    ∃ a₁ > (0 : ℝ), ∃ a₂ > (0 : ℝ), ∀ k : ℕ, k ∉ nullIterSet A.x →
      ((f (A.x (k + 1)) : EReal) + g (A.x (k + 1)) ≤
        forwardBackwardSurrogate f g L ϱ A.lam (A.x k, A.eps k)) ∧
      (forwardBackwardSurrogate f g L ϱ A.lam (A.x k, A.eps k) ≤
        (f (A.x k) : EReal) + g (A.x k) +
          ((ipgmSurrogateConst L ϱ A.lam * A.eps k ^ 2 : ℝ) : EReal)) ∧
      (((f (A.x (k + 1)) : EReal) + g (A.x (k + 1))) +
          ((a₁ * ‖A.x (k + 1) - A.x k‖ ^ 2 : ℝ) : EReal) ≤
        (f (A.x k) : EReal) + g (A.x k)) ∧
      ‖fderiv ℝ (fun p : H × ℝ ↦ (forwardBackwardSurrogate f g L ϱ A.lam p).toReal)
        (A.x k, A.eps k)‖ ≤ a₂ * ‖A.x k - A.x (k + 1)‖ := by
  have hf_c1 : ContDiff ℝ 1 f := hf_c2.of_le one_le_two
  have hf_desc : SatisfiesDescent f L := SatisfiesDescent.of_hasLipschitzGrad hL_pos hf_c1 hf_lip
  have hrl : ϱ * A.lam < 1 := A.rho_mul_lam_lt hf_desc hg
  have hlam_pos : 0 < A.lam := A.lam_pos
  have hc1_pos : 0 < ipgmC1 L ϱ A.lam := ipgmC1_pos hlam_pos A.step_lt
  have hsc_pos : 0 < ipgmSurrogateConst L ϱ A.lam :=
    ipgmSurrogateConst_pos hlam_pos hrl A.step_lt
  refine ⟨ipgmC1 L ϱ A.lam / (16 * A.lam ^ 2), div_pos hc1_pos (by positivity),
    2 * (A.lam⁻¹ + L + ipgmSurrogateConst L ϱ A.lam * A.lam⁻¹), by positivity, fun k hk ↦ ?_⟩
  exact (properties_surrogate_explicit hf_c2 hL_pos hf_lip hg A heps_le htheta_le hrho hk).2.2

/-- Real-valued `.toReal` version of `Proposition 3.20` at any non-null iteration `k` with
`g (A.x k) ≠ ⊤`. -/
theorem properties_surrogate_toReal [FiniteDimensional ℝ H] {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hL_pos : 0 < L)
    (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f)) (hg : IsWeaklyConvex ϱ g)
    (A : InexactPGM f g L ϱ) (heps_le : A.eps 0 ≤ A.r 0) (htheta_le : A.theta ≤ A.mu)
    (hrho : ∀ k : ℕ, A.rho k = ipgmConst L ϱ A.lam * A.eps k ^ 2) {k : ℕ}
    (hk : k ∉ nullIterSet A.x) (hdom : g (A.x k) ≠ ⊤) :
    let a₁ : ℝ := ipgmC1 L ϱ A.lam / (16 * A.lam ^ 2)
    g (A.x (k + 1)) ≠ ⊤ ∧ g (A.x (k + 1)) ≠ ⊥ ∧
      (f (A.x (k + 1)) + (g (A.x (k + 1))).toReal ≤
        (forwardBackwardSurrogate f g L ϱ A.lam (A.x k, A.eps k)).toReal) ∧
      ((forwardBackwardSurrogate f g L ϱ A.lam (A.x k, A.eps k)).toReal ≤
        f (A.x k) + (g (A.x k)).toReal + ipgmSurrogateConst L ϱ A.lam * A.eps k ^ 2) ∧
      (a₁ * ‖A.x (k + 1) - A.x k‖ ^ 2 ≤
        (f (A.x k) + (g (A.x k)).toReal) - (f (A.x (k + 1)) + (g (A.x (k + 1))).toReal)) := by
  have hf_desc : SatisfiesDescent f L :=
    SatisfiesDescent.of_hasLipschitzGrad hL_pos (hf_c2.of_le one_le_two) hf_lip
  have hrl : ϱ * A.lam < 1 := A.rho_mul_lam_lt hf_desc hg
  have hp := (properties_surrogate_explicit hf_c2 hL_pos hf_lip hg A
    heps_le htheta_le hrho hk).2.2
  have hk1_dom : g (A.x (k + 1)) ≠ ⊥ ∧ g (A.x (k + 1)) ≠ ⊤ := by
    rw [x_succ_eq_p_of_notMem_nullIter A hk]; exact A.p_mem_dom hg k
  have hk_bot : g (A.x k) ≠ ⊥ := (isWeaklyConvex_iff.1 hg).2.1.ne_bot _
  have hℱ_bot := forwardBackwardSurrogate_ne_bot_of_weaklyConvex f (L := L) hg A.lam_pos hrl
    (A.x k, A.eps k)
  have hℱ_top := forwardBackwardSurrogate_ne_top_of_weaklyConvex f (L := L) hg A.lam_pos
    (A.x k, A.eps k)
  have h1 := EReal.toReal_le_toReal hp.1
    (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hk1_dom.1⟩) hℱ_top
  rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hk1_dom.2 hk1_dom.1,
    EReal.toReal_coe] at h1
  have h2 := EReal.toReal_le_toReal hp.2.1 hℱ_bot
    (EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hdom) (EReal.coe_ne_top _))
  rw [EReal.toReal_add (EReal.add_ne_top (EReal.coe_ne_top _) hdom)
      (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hk_bot⟩)
      (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hdom hk_bot,
    EReal.toReal_coe, EReal.toReal_coe] at h2
  have h3 := EReal.toReal_le_toReal hp.2.2.1
    (EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hk1_dom.1⟩,
      EReal.coe_ne_bot _⟩)
    (EReal.add_ne_top (EReal.coe_ne_top _) hdom)
  rw [EReal.toReal_add (EReal.add_ne_top (EReal.coe_ne_top _) hk1_dom.2)
      (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hk1_dom.1⟩)
      (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hk1_dom.2 hk1_dom.1,
    EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hdom hk_bot,
    EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe] at h3
  exact ⟨hk1_dom.2, hk1_dom.1, h1, h2, by linarith⟩

end PropertiesSurrogate

/-! ### Global Convergence and KL Convergence Rates (`Theorem 3.22`) -/

section ConvergenceRateIPGM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma isDesingularizingOn_of_isKLDesingularizer {η : ℝ≥0∞} {ψ : ℝ → ℝ}
    (h : IsKLDesingularizer η ψ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ENNReal.ofReal η₀ < η ∧ TauCeti.IsDesingularizingOn η₀ ψ := by
  have hKL := isKLDesingularizer_iff.1 h
  obtain ⟨η₀, hη₀_pos, hη₀_lt⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ ENNReal.ofReal η₀ < η := by
    rcases eq_or_lt_of_le (le_top : η ≤ ⊤) with rfl | hlt
    · exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
    · have hpos := ENNReal.toReal_pos hKL.1.ne' hlt.ne
      refine ⟨η.toReal / 2, half_pos hpos, ?_⟩
      calc ENNReal.ofReal (η.toReal / 2)
          < ENNReal.ofReal η.toReal := (ENNReal.ofReal_lt_ofReal_iff hpos).2 (half_lt_self hpos)
        _ = η := ENNReal.ofReal_toReal hlt.ne
  have hsub1 : Set.Ico 0 η₀ ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < η} := fun t ht ↦
    ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hη₀_lt⟩
  have hsub2 : Set.Ioo 0 η₀ ⊆ {t : ℝ | 0 < t ∧ ENNReal.ofReal t < η} := fun t ht ↦
    ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hη₀_lt⟩
  refine ⟨η₀, hη₀_pos, hη₀_lt, hη₀_pos, hKL.2.1, hKL.2.2.2.1.mono hsub1,
    hKL.2.2.2.2.1.subset hsub1 (convex_Ico 0 η₀), fun t ht ↦ ?_⟩
  exact ⟨((hKL.2.2.2.2.2.1.mono hsub2).contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
    one_ne_zero, hKL.2.2.2.2.2.2 t ht.1 (hsub2 ht).2⟩

private lemma nonNullIndex_zero_eq_initial_const {H' : Type*} {x : ℕ → H'}
    (hinf : (nullIterSet x)ᶜ.Infinite) : nonNullSeq x 0 = x 0 := by
  classical
  have hnull : ∀ m < nonNullIndex x 0, m ∈ nullIterSet x := fun m hm ↦ by
    by_contra hnot
    have heq : Nat.nth (fun n ↦ n ∉ nullIterSet x)
        (Nat.count (fun n ↦ n ∉ nullIterSet x) m) = m := Nat.nth_count hnot
    have hle : nonNullIndex x 0 ≤ m := by
      rw [nonNullIndex_def, ← heq]; exact Nat.nth_monotone hinf (Nat.zero_le _)
    omega
  rw [nonNullSeq_apply]
  suffices h : ∀ b ≤ nonNullIndex x 0, x b = x 0 from h _ le_rfl
  intro b hb
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [mem_nullIterSet_iff.1 (hnull b (by omega))]
    exact ih (by omega)

private lemma mapClusterPt_prod_zero_of_tendsto {H' : Type*} [TopologicalSpace H'] {z : ℕ → H'}
    {σ : ℕ → ℝ} {xBar : H'} (hz : xBar ∈ Optimization.clusterSet z)
    (hσ : Tendsto σ atTop (𝓝 0)) :
    (xBar, (0 : ℝ)) ∈ Optimization.clusterSet (fun k ↦ (z k, σ k)) := by
  rw [Optimization.mem_clusterSet_iff, mapClusterPt_iff_frequently] at hz ⊢
  intro U hU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU
  obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := hU
  have hfreq : ∃ᶠ k in atTop, z k ∈ U₁ := hz U₁ hU₁
  have hev : ∀ᶠ k in atTop, σ k ∈ U₂ := hσ hU₂
  exact (hfreq.and_eventually hev).mono fun k hk ↦ hsub ⟨hk.1, hk.2⟩

private lemma sum_range_shift_sub (a : ℕ → ℝ) (k₀ n : ℕ) :
    ∑ i ∈ Finset.range n, (a (k₀ + i) - a (k₀ + i + 1)) = a k₀ - a (k₀ + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]; ring

private lemma sum_range_norm_sub_prev_le {H' : Type*} [NormedAddCommGroup H']
    (z : ℕ → H') (p n : ℕ) :
    ∑ i ∈ Finset.range n, ‖z (p + i) - z (p + i - 1)‖ ≤
      ‖z p - z (p - 1)‖ + ∑ i ∈ Finset.range n, ‖z (p + i + 1) - z (p + i)‖ := by
  cases n with
  | zero => simp [norm_nonneg]
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have heq : ∑ i ∈ Finset.range n, ‖z (p + (i + 1)) - z (p + (i + 1) - 1)‖ =
        ∑ i ∈ Finset.range n, ‖z (p + i + 1) - z (p + i)‖ :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [show p + (i + 1) = p + i + 1 by omega, show p + i + 1 - 1 = p + i by omega]
    rw [heq, Finset.sum_range_succ]
    linarith [norm_nonneg (z (p + n + 1) - z (p + n))]

private lemma summable_norm_sub_of_nonNullSeq {H' : Type*} [NormedAddCommGroup H']
    {x : ℕ → H'} (hinf : (nullIterSet x)ᶜ.Infinite)
    (hsum : Summable (fun k : ℕ ↦ ‖nonNullSeq x (k + 1) - nonNullSeq x k‖)) :
    Summable (fun n : ℕ ↦ ‖x (n + 1) - x n‖) := by
  classical
  let p : ℕ → Prop := fun m ↦ m ∉ nullIterSet x
  let c : ℕ → ℕ := Nat.count p
  refine summable_of_sum_range_le (fun _ ↦ norm_nonneg _)
    (c := ∑' k : ℕ, ‖nonNullSeq x (k + 1) - nonNullSeq x k‖) fun N ↦ ?_
  let S : Finset ℕ := (Finset.range N).filter p
  have hsplit : ∑ n ∈ Finset.range N, ‖x (n + 1) - x n‖ =
      ∑ n ∈ S, ‖x (n + 1) - x n‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) p]
    have hzero : ∑ n ∈ (Finset.range N).filter (fun m ↦ ¬p m), ‖x (n + 1) - x n‖ = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hm : n ∈ nullIterSet x := by
          simpa [p] using (Finset.mem_filter.1 hn).2
        rw [mem_nullIterSet_iff.1 hm, sub_self, norm_zero]
    rw [hzero, add_zero]
  have hinj : Set.InjOn c (S : Set ℕ) := fun a ha b hb hab ↦ by
    have ha_p : p a := (Finset.mem_filter.1 ha).2
    have hb_p : p b := (Finset.mem_filter.1 hb).2
    calc a = Nat.nth p (c a) := (Nat.nth_count ha_p).symm
      _ = Nat.nth p (c b) := by rw [hab]
      _ = b := Nat.nth_count hb_p
  have himg : ∑ n ∈ S, ‖x (n + 1) - x n‖ =
      ∑ k ∈ S.image c, ‖nonNullSeq x (k + 1) - nonNullSeq x k‖ := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_p : p n := (Finset.mem_filter.1 hn).2
    have hj : nonNullIndex x (c n) = n := by rw [nonNullIndex_def]; exact Nat.nth_count hn_p
    rw [nonNullSeq_succ_eq hinf (c n), nonNullSeq_apply, hj]
  rw [hsplit, himg]
  exact hsum.sum_le_tsum (S.image c) fun _ _ ↦ norm_nonneg _

private lemma deriv_klPowerFun_of_pos {M q t : ℝ} (ht : 0 < t) :
    deriv (klPowerFun M q) t = M * (1 - q) * t ^ (-q) := by
  have h1 := (Real.hasDerivAt_rpow_const (x := t) (p := 1 - q) (Or.inl ht.ne')).const_mul M
  rw [show M * ((1 - q) * t ^ (1 - q - 1)) = M * (1 - q) * t ^ (-q) by
    rw [← mul_assoc]; congr 2; ring] at h1
  rw [klPowerFun_def]; exact h1.deriv

private lemma ipgm_kl_core [FiniteDimensional ℝ H] {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hL_pos : 0 < L)
    (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f)) (hg : IsWeaklyConvex ϱ g)
    (A : InexactPGM f g L ϱ) (heps_le : A.eps 0 ≤ A.r 0) (htheta_le : A.theta ≤ A.mu)
    (hrho : ∀ k : ℕ, A.rho k = ipgmConst L ϱ A.lam * A.eps k ^ 2)
    (hinf : (nullIterSet A.x)ᶜ.Infinite) {xBar : H} (hxBar : xBar ∈ Optimization.clusterSet A.x)
    {ψ : ℝ → ℝ} (hdesig : HasDesingularizedKLAt (forwardBackwardSurrogate f g L ϱ A.lam)
      (xBar, 0) ψ) :
    let z := nonNullSeq A.x
    let φReal : H → ℝ := fun x ↦ f x + (g x).toReal
    let ℱr : H × ℝ → ℝ := fun p ↦ (forwardBackwardSurrogate f g L ϱ A.lam p).toReal
    let σ : ℕ → ℝ := fun k ↦ A.eps (nonNullIndex A.x k)
    let a₁ : ℝ := ipgmC1 L ϱ A.lam / (16 * A.lam ^ 2)
    let a₂ : ℝ := 2 * (A.lam⁻¹ + L + ipgmSurrogateConst L ϱ A.lam * A.lam⁻¹)
    (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (f w : EReal) + g w) xBar ∧
      Tendsto A.x atTop (𝓝 xBar) ∧
      Summable (fun k : ℕ ↦ ‖A.x (k + 1) - A.x k‖) ∧
      Summable (fun k : ℕ ↦ ‖z (k + 1) - z k‖) ∧
      Tendsto z atTop (𝓝 xBar) ∧
      (g xBar ≠ ⊤ ∧ g xBar ≠ ⊥) ∧
      (∀ k : ℕ, 1 ≤ k → g (z k) ≠ ⊤ ∧ g (z k) ≠ ⊥) ∧
      ∃ (η₀ ν : ℝ) (k₁ : ℕ), 0 < η₀ ∧ 0 < ν ∧ 2 ≤ k₁ ∧
        TauCeti.IsDesingularizingOn η₀ ψ ∧
        (∀ k : ℕ, k₁ ≤ k →
          φReal xBar < φReal (z k) ∧
          φReal (z k) ≤ ℱr (z (k - 1), σ (k - 1)) ∧
          ℱr (z (k - 1), σ (k - 1)) < φReal xBar + η₀ ∧
          1 ≤ deriv ψ (ℱr (z (k - 1), σ (k - 1)) - φReal xBar) *
            (a₂ * ‖z k - z (k - 1)‖) ∧
          2 * ‖z (k + 1) - z k‖ ≤
            (a₂ / a₁) * (ψ (φReal (z k) - φReal xBar) - ψ (φReal (z (k + 1)) - φReal xBar)) +
              ‖z k - z (k - 1)‖) := by
  have hf_c1 : ContDiff ℝ 1 f := hf_c2.of_le one_le_two
  have hf_desc : SatisfiesDescent f L := SatisfiesDescent.of_hasLipschitzGrad hL_pos hf_c1 hf_lip
  have hrl : ϱ * A.lam < 1 := A.rho_mul_lam_lt hf_desc hg
  have hg_raw := isWeaklyConvex_iff.1 hg
  have hg_prop := hg_raw.2.1
  have hg_lsc := hg_raw.2.2.1
  let j := nonNullIndex A.x
  let z := nonNullSeq A.x
  let σ : ℕ → ℝ := fun k ↦ A.eps (j k)
  let φReal : H → ℝ := fun x ↦ f x + (g x).toReal
  let ℱ := forwardBackwardSurrogate f g L ϱ A.lam
  let ℱr : H × ℝ → ℝ := fun p ↦ (ℱ p).toReal
  let a₁ : ℝ := ipgmC1 L ϱ A.lam / (16 * A.lam ^ 2)
  let a₂ : ℝ := 2 * (A.lam⁻¹ + L + ipgmSurrogateConst L ϱ A.lam * A.lam⁻¹)
  have hlam_pos : 0 < A.lam := A.lam_pos
  have hc1_pos : 0 < ipgmC1 L ϱ A.lam := ipgmC1_pos hlam_pos A.step_lt
  have hsc_pos : 0 < ipgmSurrogateConst L ϱ A.lam :=
    ipgmSurrogateConst_pos hlam_pos hrl A.step_lt
  have ha₁_pos : 0 < a₁ := div_pos hc1_pos (by positivity)
  have ha₂_pos : 0 < a₂ := by positivity
  have hj_not : ∀ k : ℕ, j k ∉ nullIterSet A.x := nonNullIndex_notMem_nullIter hinf
  have hj_mono : StrictMono j := nonNullIndex_strictMono hinf
  have hz_dom : ∀ k : ℕ, 1 ≤ k → g (z k) ≠ ⊤ ∧ g (z k) ≠ ⊥ := fun k hk ↦ by
    refine ⟨?_, hg_prop.ne_bot _⟩
    dsimp only [z]; rw [nonNullSeq_apply]
    exact A.apply_x_ne_top_of_gt_notMem_nullIter hg (hj_not 0)
      (hj_mono (Nat.pos_of_ne_zero (by omega)))
  have hz_succ : ∀ k : ℕ, z (k + 1) = A.x (j k + 1) := nonNullSeq_succ_eq hinf
  have hz_ne : ∀ k : ℕ, z k ≠ z (k + 1) := nonNullSeq_ne_succ hinf
  have hprop_k : ∀ k : ℕ,
      ((f (z (k + 1)) : EReal) + g (z (k + 1)) ≤ ℱ (z k, σ k)) ∧
      (ℱ (z k, σ k) ≤ (f (z k) : EReal) + g (z k) +
        ((ipgmSurrogateConst L ϱ A.lam * σ k ^ 2 : ℝ) : EReal)) ∧
      (((f (z (k + 1)) : EReal) + g (z (k + 1))) + ((a₁ * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤
        (f (z k) : EReal) + g (z k)) ∧
      ‖fderiv ℝ ℱr (z k, σ k)‖ ≤ a₂ * ‖z (k + 1) - z k‖ := fun k ↦ by
    have hp := (properties_surrogate_explicit hf_c2 hL_pos hf_lip hg A heps_le htheta_le hrho
      (hj_not k)).2.2
    have hjk : A.x (j k) = z k := (nonNullSeq_apply A.x k).symm
    rw [← hz_succ k, hjk, norm_sub_rev (z k) (z (k + 1))] at hp
    exact hp
  have hreal_i : ∀ k : ℕ, φReal (z (k + 1)) ≤ ℱr (z k, σ k) := fun k ↦ by
    have hbot_l : (f (z (k + 1)) : EReal) + g (z (k + 1)) ≠ ⊥ :=
      EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, (hz_dom (k + 1) (by omega)).2⟩
    have htop_r := forwardBackwardSurrogate_ne_top_of_weaklyConvex f (L := L) hg hlam_pos
      (z k, σ k)
    have hle := EReal.toReal_le_toReal (hprop_k k).1 hbot_l htop_r
    rwa [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
      (hz_dom (k + 1) (by omega)).1 (hz_dom (k + 1) (by omega)).2, EReal.toReal_coe] at hle
  have hreal_toReal : ∀ k : ℕ, 1 ≤ k →
      (ℱr (z k, σ k) ≤ φReal (z k) + ipgmSurrogateConst L ϱ A.lam * σ k ^ 2) ∧
      (a₁ * ‖z (k + 1) - z k‖ ^ 2 ≤ φReal (z k) - φReal (z (k + 1))) := fun k hk ↦ by
    have hjk : A.x (j k) = z k := (nonNullSeq_apply A.x k).symm
    have hp := properties_surrogate_toReal hf_c2 hL_pos hf_lip hg A heps_le htheta_le hrho
      (hj_not k) (hjk.symm ▸ (hz_dom k hk).1)
    rw [← hz_succ k, hjk] at hp
    exact ⟨hp.2.2.2.1, hp.2.2.2.2⟩
  have hstrict : ∀ k : ℕ, 1 ≤ k → φReal (z (k + 1)) < φReal (z k) := fun k hk ↦ by
    have hpos : 0 < a₁ * ‖z (k + 1) - z k‖ ^ 2 :=
      mul_pos ha₁_pos (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hz_ne k).symm)))
    linarith [(hreal_toReal k hk).2]
  have hanti_shift : Antitone (fun m : ℕ ↦ φReal (z (m + 1))) :=
    antitone_nat_of_succ_le fun m ↦ by
      rw [Nat.add_right_comm]; exact (hstrict (m + 1) (by omega)).le
  have hz_cl : xBar ∈ Optimization.clusterSet z := by rwa [clusterSet_nonNullSeq_eq hinf]
  have hφ_lsc : LowerSemicontinuous (fun x : H ↦ (f x : EReal) + g x) :=
    (continuous_coe_real_ereal.comp hf_c1.continuous).lowerSemicontinuous.add' hg_lsc
      fun _ ↦ EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
  have hxBar_le_z : ∀ k : ℕ, 1 ≤ k →
      (f xBar : EReal) + g xBar ≤ (φReal (z k) : EReal) := fun k hk ↦ by
    let K : Set H := {x : H | (f x : EReal) + g x ≤ (φReal (z k) : EReal)}
    have hK_cl : IsClosed K := lowerSemicontinuous_iff_isClosed_preimage.1 hφ_lsc (φReal (z k))
    have hmem : ∀ᶠ m in atTop, z m ∈ K := (eventually_ge_atTop k).mono fun m hm ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      have h1 : φReal (z (k + d)) ≤ φReal (z k) := by
        have := hanti_shift (show k - 1 ≤ k + d - 1 by omega)
        dsimp only at this
        rwa [show k - 1 + 1 = k by omega, show k + d - 1 + 1 = k + d by omega] at this
      dsimp only [K, Set.mem_ofPred_eq]
      rw [← EReal.coe_toReal (hz_dom (k + d) (by omega)).1 (hz_dom (k + d) (by omega)).2,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact h1
    exact Optimization.clusterSet_subset_of_eventually_mem hK_cl hmem hz_cl
  have hxBar_dom : g xBar ≠ ⊤ ∧ g xBar ≠ ⊥ := by
    refine ⟨fun htop ↦ ?_, hg_prop.ne_bot xBar⟩
    have hle := hxBar_le_z 1 le_rfl
    rw [htop, EReal.coe_add_top, top_le_iff] at hle
    exact EReal.coe_ne_top _ hle
  have hxBar_lt_z : ∀ k : ℕ, 1 ≤ k → φReal xBar < φReal (z k) := fun k hk ↦ by
    have h1 := hxBar_le_z (k + 1) (by omega)
    rw [← EReal.coe_toReal hxBar_dom.1 hxBar_dom.2, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    exact h1.trans_lt (hstrict k hk)
  have hbdd : ∃ m : ℝ, ∀ n : ℕ, (m : EReal) ≤ (f (A.x n) : EReal) + g (A.x n) := by
    obtain ⟨φ, _, hφ_eq⟩ := exists_tendsto_atTop_eq_nonNullSeq hinf
    refine ⟨min (φReal xBar) (φReal (A.x 0)), fun n ↦ ?_⟩
    rw [hφ_eq n]
    rcases eq_or_ne (φ n) 0 with h0 | hne
    · rw [h0, nonNullIndex_zero_eq_initial_const hinf]
      rcases eq_or_ne (g (A.x 0)) ⊤ with htop | hntop
      · rw [htop, EReal.coe_add_top]; exact le_top
      · rw [← EReal.coe_toReal hntop (hg_prop.ne_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact min_le_right _ _
    · have hk1 : 1 ≤ φ n := Nat.pos_of_ne_zero hne
      exact (EReal.coe_le_coe_iff.2 (min_le_left _ _)).trans
        (by
          rw [← EReal.coe_toReal (hz_dom _ hk1).1 (hz_dom _ hk1).2, ← EReal.coe_add,
            EReal.coe_le_coe_iff]
          exact (hxBar_lt_z _ hk1).le)
  have hstat_pgm := stationarity_of_pgm hf_desc hg A heps_le htheta_le (Or.inr hrho) hbdd
  have heps_lim : Tendsto A.eps atTop (𝓝 0) := hstat_pgm.1.1
  have hstat : (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff (fun w ↦ (f w : EReal) + g w)
      xBar := hstat_pgm.2.1.1 xBar hxBar
  have hstep_lim : Tendsto (fun n : ℕ ↦ ‖A.x n - A.x (n + 1)‖) atTop (𝓝 0) := hstat_pgm.2.1.2
  have hσ_lim : Tendsto σ atTop (𝓝 0) := heps_lim.comp hj_mono.tendsto_atTop
  have hz_step_lim : Tendsto (fun k : ℕ ↦ ‖z (k + 1) - z k‖) atTop (𝓝 0) := by
    refine (hstep_lim.comp hj_mono.tendsto_atTop).congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← hz_succ k, show A.x (j k) = z k from (nonNullSeq_apply A.x k).symm, norm_sub_rev]
  have hφ_conv : ∃ ℓ : ℝ, Tendsto (fun k : ℕ ↦ φReal (z k)) atTop (𝓝 ℓ) := by
    refine ⟨⨅ m : ℕ, φReal (z (m + 1)), ?_⟩
    have hbdd_below : BddBelow (Set.range (fun m : ℕ ↦ φReal (z (m + 1)))) :=
      ⟨φReal xBar, Set.forall_mem_range.2 fun m ↦ (hxBar_lt_z (m + 1) (by omega)).le⟩
    exact (tendsto_add_atTop_iff_nat 1).1 (tendsto_atTop_ciInf hanti_shift hbdd_below)
  obtain ⟨ℓ, hφ_lim⟩ := hφ_conv
  have hℱ_lim : Tendsto (fun k : ℕ ↦ ℱr (z k, σ k)) atTop (𝓝 ℓ) := by
    have hlo : Tendsto (fun k : ℕ ↦ φReal (z (k + 1))) atTop (𝓝 ℓ) :=
      (tendsto_add_atTop_iff_nat 1).2 hφ_lim
    have hhi : Tendsto (fun k : ℕ ↦ φReal (z k) + ipgmSurrogateConst L ϱ A.lam * σ k ^ 2)
        atTop (𝓝 ℓ) := by
      simpa only [add_zero, mul_zero, zero_pow two_ne_zero] using
        hφ_lim.add (tendsto_const_nhds.mul (hσ_lim.pow 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (eventually_atTop.2 ⟨1, fun k _ ↦ hreal_i k⟩)
      (eventually_atTop.2 ⟨1, fun k hk ↦ (hreal_toReal k hk).1⟩)
  have hℱ_eq : ℓ = φReal xBar ∧ ℱr (xBar, 0) = φReal xBar := by
    have hℱ_cont : Continuous ℱr :=
      (contDiff_one_toReal_forwardBackwardSurrogate hf_c2 hg hlam_pos hrl).continuous
    have hcl_pair : (xBar, (0 : ℝ)) ∈ Optimization.clusterSet (fun k ↦ (z k, σ k)) :=
      mapClusterPt_prod_zero_of_tendsto hz_cl hσ_lim
    have hcl_ℱ : ℱr (xBar, 0) ∈ Optimization.clusterSet (fun k ↦ ℱr (z k, σ k)) :=
      (Optimization.mem_clusterSet_iff.1 hcl_pair).clusterPt.map hℱ_cont.continuousAt
        tendsto_map
    rw [Optimization.clusterSet_eq_singleton_of_tendsto hℱ_lim, Set.mem_singleton_iff] at hcl_ℱ
    have hle1 : ℱr (xBar, 0) ≤ φReal xBar := by
      have h1 := forwardBackwardEnvelope_le_composite f g A.lam xBar
      have h2 := EReal.toReal_le_toReal h1
        (forwardBackwardEnvelope_ne_bot_of_weaklyConvex f hg hlam_pos hrl xBar)
        (EReal.add_ne_top (EReal.coe_ne_top _) hxBar_dom.1)
      rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hxBar_dom.1 hxBar_dom.2,
        EReal.toReal_coe] at h2
      simpa only [ℱr, ℱ, toReal_forwardBackwardSurrogate_eq f hg hlam_pos hrl xBar 0,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] using h2
    have hle2 : φReal xBar ≤ ℓ :=
      ge_of_tendsto hφ_lim (eventually_atTop.2 ⟨1, fun k hk ↦ (hxBar_lt_z k hk).le⟩)
    exact ⟨by linarith, by linarith⟩
  have hφ_lim' : Tendsto (fun k : ℕ ↦ φReal (z k)) atTop (𝓝 (φReal xBar)) :=
    hℱ_eq.1 ▸ hφ_lim
  have hℱ_lim' : Tendsto (fun k : ℕ ↦ ℱr (z k, σ k)) atTop (𝓝 (φReal xBar)) :=
    hℱ_eq.1 ▸ hℱ_lim
  obtain ⟨_, η, U, hU, hKL, hineq⟩ := hasDesingularizedKLAt_iff.1 hdesig
  obtain ⟨η₀, hη₀_pos, hη₀_lt, hdes⟩ := isDesingularizingOn_of_isKLDesingularizer hKL
  obtain ⟨ν, hν_pos, hball⟩ := Metric.mem_nhds_iff.1 hU
  let E : ℕ → ℝ := fun k ↦ φReal (z k) - φReal xBar
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    simpa only [sub_self] using hφ_lim'.sub_const (φReal xBar)
  have hψ_lim : Tendsto (fun k : ℕ ↦ ψ (E k)) atTop (𝓝 0) := by
    have hev : ∀ᶠ k in atTop, E k ∈ Set.Ico 0 η₀ :=
      (hE_lim.eventually (Iio_mem_nhds hη₀_pos)).and (eventually_atTop.2 ⟨1, fun k hk ↦
        (sub_pos.2 (hxBar_lt_z k hk)).le⟩) |>.mono fun k hk ↦ ⟨hk.2, hk.1⟩
    have hcomp : Tendsto (ψ ∘ E) atTop (𝓝 0) := by
      simpa [hdes.map_zero] using (hdes.continuousOn 0 ⟨le_rfl, hη₀_pos⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hE_lim hev)
    exact hcomp.congr fun _ ↦ rfl
  have hev_cond : ∀ᶠ k in atTop,
      ℱr (z k, σ k) < φReal xBar + η₀ ∧
      E (k + 1) < η₀ ∧
      σ k < ν / 4 ∧
      ‖z (k + 1) - z k‖ < ν / 8 ∧
      (a₂ / a₁) * ψ (E (k + 1)) < ν / 4 := by
    refine (hℱ_lim'.eventually (Iio_mem_nhds (by linarith))).and ?_
    refine (((tendsto_add_atTop_iff_nat 1).2 hE_lim).eventually (Iio_mem_nhds hη₀_pos)).and ?_
    refine (hσ_lim.eventually (Iio_mem_nhds (by linarith))).and ?_
    refine (hz_step_lim.eventually (Iio_mem_nhds (by linarith))).and ?_
    have h1 := (tendsto_add_atTop_iff_nat 1).2 (hψ_lim.const_mul (a₂ / a₁))
    simpa only [mul_zero] using h1.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev_cond
  obtain ⟨m₀, hm₀_ge, hm₀_ball⟩ := Filter.frequently_atTop.1
    ((Optimization.mem_clusterSet_iff.1 hz_cl).frequently
      (Metric.ball_mem_nhds xBar (by positivity : 0 < ν / 4))) (max N₀ 1)
  let k₁ : ℕ := m₀ + 1
  have hk₁_ge2 : 2 ≤ k₁ := by omega
  have hkm1_ge : max N₀ 1 ≤ k₁ - 1 := by omega
  have hcond_all : ∀ k : ℕ, k₁ - 1 ≤ k →
      ℱr (z k, σ k) < φReal xBar + η₀ ∧
      E (k + 1) < η₀ ∧
      σ k < ν / 4 ∧
      ‖z (k + 1) - z k‖ < ν / 8 ∧
      (a₂ / a₁) * ψ (E (k + 1)) < ν / 4 := fun k hk ↦
    hN₀ k ((le_max_left N₀ 1).trans (hkm1_ge.trans hk))
  have hstep_kl : ∀ k : ℕ, k₁ ≤ k → ‖(z (k - 1), σ (k - 1)) - (xBar, 0)‖ < ν →
      (1 ≤ deriv ψ (ℱr (z (k - 1), σ (k - 1)) - φReal xBar) * (a₂ * ‖z k - z (k - 1)‖)) ∧
      2 * ‖z (k + 1) - z k‖ ≤
        (a₂ / a₁) * (ψ (E k) - ψ (E (k + 1))) + ‖z k - z (k - 1)‖ := by
    intro k hk hball_km1
    have hk_ge1 : 1 ≤ k := by omega
    have hk_eq : k - 1 + 1 = k := by omega
    have hE_lt : E k < η₀ := by
      have := (hcond_all (k - 1) (by omega)).2.1
      rwa [hk_eq] at this
    have hE_pos : 0 < E k := sub_pos.2 (hxBar_lt_z k hk_ge1)
    have hE1_pos : 0 < E (k + 1) := sub_pos.2 (hxBar_lt_z (k + 1) (by omega))
    have hE1_le : E (k + 1) ≤ E k := sub_le_sub_right (hstrict k hk_ge1).le _
    have hℱ_lo : φReal xBar < ℱr (z (k - 1), σ (k - 1)) := by
      calc φReal xBar < φReal (z k) := hxBar_lt_z k hk_ge1
        _ ≤ ℱr (z (k - 1), σ (k - 1)) := by simpa only [hk_eq] using hreal_i (k - 1)
    have hℱ_hi : ℱr (z (k - 1), σ (k - 1)) < φReal xBar + η₀ :=
      (hcond_all (k - 1) (by omega)).1
    have hξ_mem : fderiv ℝ ℱr (z (k - 1), σ (k - 1)) ∈
        VariationalAnalysis.limitingSubdiff ℱ (z (k - 1), σ (k - 1)) := by
      rw [limitingSubdiff_forwardBackwardSurrogate_eq_singleton (L := L) (σ (k - 1))
        hf_c2 hg hlam_pos hrl, Set.mem_singleton_iff]
    have hkl_ineq := hineq (z (k - 1), σ (k - 1))
      (hball (Metric.mem_ball.2 (by rwa [dist_eq_norm])))
      (forwardBackwardSurrogate_ne_bot_of_weaklyConvex f hg hlam_pos hrl _)
      (forwardBackwardSurrogate_ne_top_of_weaklyConvex f hg hlam_pos _)
      (by change ℱr (xBar, 0) < ℱr (z (k - 1), σ (k - 1)); rw [hℱ_eq.2]; exact hℱ_lo)
      (by
        change ENNReal.ofReal (ℱr (z (k - 1), σ (k - 1)) - ℱr (xBar, 0)) < η
        rw [hℱ_eq.2]; exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hη₀_lt)
      (fderiv ℝ ℱr (z (k - 1), σ (k - 1))) hξ_mem
    change 1 ≤ deriv ψ (ℱr (z (k - 1), σ (k - 1)) - ℱr (xBar, 0)) *
      ‖fderiv ℝ ℱr (z (k - 1), σ (k - 1))‖ at hkl_ineq
    rw [hℱ_eq.2] at hkl_ineq
    have hderiv_pos : 0 < deriv ψ (ℱr (z (k - 1), σ (k - 1)) - φReal xBar) :=
      hdes.deriv_pos ⟨sub_pos.2 hℱ_lo, by linarith⟩
    have hfderiv_le : ‖fderiv ℝ ℱr (z (k - 1), σ (k - 1))‖ ≤ a₂ * ‖z k - z (k - 1)‖ := by
      simpa only [hk_eq, norm_sub_rev (z (k - 1)) (z k)] using (hprop_k (k - 1)).2.2.2
    have hkl_a2 : 1 ≤ deriv ψ (ℱr (z (k - 1), σ (k - 1)) - φReal xBar) *
        (a₂ * ‖z k - z (k - 1)‖) :=
      hkl_ineq.trans (mul_le_mul_of_nonneg_left hfderiv_le hderiv_pos.le)
    have hEk_le_ℱ : E k ≤ ℱr (z (k - 1), σ (k - 1)) - φReal xBar := by
      have h1 := hreal_i (k - 1); rw [hk_eq] at h1; dsimp only [E]; linarith
    have hderiv_anti : deriv ψ (ℱr (z (k - 1), σ (k - 1)) - φReal xBar) ≤ deriv ψ (E k) :=
      hdes.antitoneOn_deriv ⟨hE_pos, hE_lt⟩ ⟨sub_pos.2 hℱ_lo, by linarith⟩ hEk_le_ℱ
    have hkl_Ek : 1 ≤ deriv ψ (E k) * (a₂ * ‖z k - z (k - 1)‖) :=
      hkl_a2.trans (mul_le_mul_of_nonneg_right hderiv_anti (by positivity))
    have hconc := hdes.mul_sub_le_sub hE1_pos.le hE1_le hE_lt hE_pos
    have hdiff_k : a₁ * ‖z (k + 1) - z k‖ ^ 2 ≤ E k - E (k + 1) := by
      have := (hreal_toReal k hk_ge1).2; dsimp only [E]; linarith
    have hprod : a₁ * ‖z (k + 1) - z k‖ ^ 2 ≤
        (a₂ * ‖z k - z (k - 1)‖) * (ψ (E k) - ψ (E (k + 1))) := by
      calc a₁ * ‖z (k + 1) - z k‖ ^ 2
          ≤ (deriv ψ (E k) * (a₂ * ‖z k - z (k - 1)‖)) * (E k - E (k + 1)) :=
            hdiff_k.trans (le_mul_of_one_le_left (sub_nonneg.2 hE1_le) hkl_Ek)
        _ = (a₂ * ‖z k - z (k - 1)‖) * (deriv ψ (E k) * (E k - E (k + 1))) := by ring
        _ ≤ (a₂ * ‖z k - z (k - 1)‖) * (ψ (E k) - ψ (E (k + 1))) :=
            mul_le_mul_of_nonneg_left hconc (by positivity)
    have hsq_le : ‖z (k + 1) - z k‖ ^ 2 ≤
        ((a₂ / a₁) * (ψ (E k) - ψ (E (k + 1)))) * ‖z k - z (k - 1)‖ := by
      have hdiv := div_le_div_of_nonneg_right hprod ha₁_pos.le
      have hl : a₁ * ‖z (k + 1) - z k‖ ^ 2 / a₁ = ‖z (k + 1) - z k‖ ^ 2 := by
        field_simp [ha₁_pos.ne']
      have hr : (a₂ * ‖z k - z (k - 1)‖) * (ψ (E k) - ψ (E (k + 1))) / a₁ =
          ((a₂ / a₁) * (ψ (E k) - ψ (E (k + 1)))) * ‖z k - z (k - 1)‖ := by ring
      linarith
    have hψ_diff_nn : 0 ≤ (a₂ / a₁) * (ψ (E k) - ψ (E (k + 1))) := by
      have hmono := hdes.strictMonoOn.monotoneOn ⟨hE1_pos.le, hE1_le.trans_lt hE_lt⟩
        ⟨hE_pos.le, hE_lt⟩ hE1_le
      exact mul_nonneg (div_pos ha₂_pos ha₁_pos).le (sub_nonneg.2 hmono)
    have h2_sq : (2 * ‖z (k + 1) - z k‖) ^ 2 ≤
        ((a₂ / a₁) * (ψ (E k) - ψ (E (k + 1))) + ‖z k - z (k - 1)‖) ^ 2 := by
      nlinarith [sq_nonneg ((a₂ / a₁) * (ψ (E k) - ψ (E (k + 1))) - ‖z k - z (k - 1)‖)]
    exact ⟨hkl_a2, (sq_le_sq₀ (by positivity) (by positivity)).1 h2_sq⟩
  have hind_strong : ∀ m : ℕ,
      ‖(z (k₁ + m - 1), σ (k₁ + m - 1)) - (xBar, 0)‖ < ν ∧
      (∀ i ≤ m,
        (1 ≤ deriv ψ (ℱr (z (k₁ + i - 1), σ (k₁ + i - 1)) - φReal xBar) *
          (a₂ * ‖z (k₁ + i) - z (k₁ + i - 1)‖)) ∧
        2 * ‖z (k₁ + i + 1) - z (k₁ + i)‖ ≤
          (a₂ / a₁) * (ψ (E (k₁ + i)) - ψ (E (k₁ + i + 1))) + ‖z (k₁ + i) - z (k₁ + i - 1)‖) ∧
      (∑ i ∈ Finset.range (m + 1), ‖z (k₁ + i + 1) - z (k₁ + i)‖ ≤
        ‖z k₁ - z (k₁ - 1)‖ + (a₂ / a₁) * ψ (E k₁)) := by
    intro m
    induction m with
    | zero =>
      have hy0_lt : ‖(z (k₁ + 0 - 1), σ (k₁ + 0 - 1)) - (xBar, 0)‖ < ν := by
        have hk_m1 : k₁ + 0 - 1 = m₀ := by omega
        rw [hk_m1, Prod.norm_def]
        simp only [Prod.fst_sub, Prod.snd_sub]
        have hx_m0 : ‖z m₀ - xBar‖ < ν / 4 := by
          simpa only [Metric.mem_ball, dist_eq_norm] using hm₀_ball
        have hσ_m0 : ‖σ m₀ - 0‖ < ν / 4 := by
          rw [sub_zero, Real.norm_eq_abs, abs_of_pos (A.eps_pos_all _)]
          exact (hcond_all m₀ (by omega)).2.2.1
        exact (max_lt hx_m0 hσ_m0).trans (by linarith)
      obtain ⟨hkl0, hstep0⟩ := hstep_kl (k₁ + 0) (by omega) hy0_lt
      refine ⟨hy0_lt, fun i hi ↦ ?_, ?_⟩
      · have hi0 : i = 0 := by omega
        subst hi0; exact ⟨hkl0, hstep0⟩
      · rw [Finset.range_one, Finset.sum_singleton, Nat.add_zero]
        simp only [Nat.add_zero] at hstep0
        have hE1_pos : 0 < E (k₁ + 1) := sub_pos.2 (hxBar_lt_z (k₁ + 1) (by omega))
        have hE1_lt : E (k₁ + 1) < η₀ := (hcond_all k₁ (by omega)).2.1
        have hψ1_nn : 0 ≤ ψ (E (k₁ + 1)) := hdes.nonneg ⟨hE1_pos.le, hE1_lt⟩
        have hmul_sub : (a₂ / a₁) * (ψ (E k₁) - ψ (E (k₁ + 1))) ≤ (a₂ / a₁) * ψ (E k₁) := by
          rw [mul_sub]; linarith [mul_nonneg (div_pos ha₂_pos ha₁_pos).le hψ1_nn]
        linarith [norm_nonneg (z (k₁ + 1) - z k₁)]
    | succ m ih =>
      have hdist_m : ‖z (k₁ + m) - z k₁‖ ≤
          ∑ i ∈ Finset.range m, ‖z (k₁ + i + 1) - z (k₁ + i)‖ := by
        clear ih
        induction m with
        | zero => simp
        | succ p ihp =>
          calc ‖z (k₁ + (p + 1)) - z k₁‖
              = ‖(z (k₁ + p + 1) - z (k₁ + p)) + (z (k₁ + p) - z k₁)‖ := by
                rw [show k₁ + (p + 1) = k₁ + p + 1 by omega]; congr 1; abel
            _ ≤ ‖z (k₁ + p + 1) - z (k₁ + p)‖ + ‖z (k₁ + p) - z k₁‖ := norm_add_le _ _
            _ ≤ ‖z (k₁ + p + 1) - z (k₁ + p)‖ +
                  ∑ i ∈ Finset.range p, ‖z (k₁ + i + 1) - z (k₁ + i)‖ :=
                add_le_add le_rfl ihp
            _ = ∑ i ∈ Finset.range (p + 1), ‖z (k₁ + i + 1) - z (k₁ + i)‖ := by
                rw [Finset.sum_range_succ, add_comm]
      have hsum_m : ∑ i ∈ Finset.range m, ‖z (k₁ + i + 1) - z (k₁ + i)‖ ≤
          ‖z k₁ - z (k₁ - 1)‖ + (a₂ / a₁) * ψ (E k₁) :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_succ m)) (fun _ _ _ ↦ norm_nonneg _)) ih.2.2
      have hxm_ball : ‖z (k₁ + m) - xBar‖ < 3 * ν / 4 := by
        have h1 : ‖z m₀ - xBar‖ < ν / 4 := by
          simpa only [Metric.mem_ball, dist_eq_norm] using hm₀_ball
        have h2 : ‖z k₁ - z (k₁ - 1)‖ < ν / 8 := by
          simpa only [show m₀ + 1 = k₁ by rfl, show k₁ - 1 = m₀ by omega] using
            (hcond_all m₀ (by omega)).2.2.2.1
        have h3 : (a₂ / a₁) * ψ (E k₁) < ν / 4 := by
          simpa only [show m₀ + 1 = k₁ by rfl] using (hcond_all m₀ (by omega)).2.2.2.2
        have htri : ‖z (k₁ + m) - xBar‖ ≤
            ‖z (k₁ + m) - z k₁‖ + ‖z k₁ - z (k₁ - 1)‖ + ‖z (k₁ - 1) - xBar‖ := by
          calc ‖z (k₁ + m) - xBar‖
              = ‖(z (k₁ + m) - z k₁) + (z k₁ - z (k₁ - 1)) + (z (k₁ - 1) - xBar)‖ := by
                congr 1; abel
            _ ≤ ‖(z (k₁ + m) - z k₁) + (z k₁ - z (k₁ - 1))‖ + ‖z (k₁ - 1) - xBar‖ :=
                norm_add_le _ _
            _ ≤ ‖z (k₁ + m) - z k₁‖ + ‖z k₁ - z (k₁ - 1)‖ + ‖z (k₁ - 1) - xBar‖ :=
                add_le_add (norm_add_le _ _) le_rfl
        have hk1_m1 : k₁ - 1 = m₀ := by omega
        rw [hk1_m1] at htri h2 hsum_m
        linarith [hdist_m, hsum_m]
      have hym_lt : ‖(z (k₁ + (m + 1) - 1), σ (k₁ + (m + 1) - 1)) - (xBar, 0)‖ < ν := by
        have heq : k₁ + (m + 1) - 1 = k₁ + m := by omega
        rw [heq, Prod.norm_def]
        simp only [Prod.fst_sub, Prod.snd_sub]
        have hσ_m : ‖σ (k₁ + m) - 0‖ < ν / 4 := by
          rw [sub_zero, Real.norm_eq_abs, abs_of_pos (A.eps_pos_all _)]
          exact (hcond_all (k₁ + m) (by omega)).2.2.1
        exact max_lt (by linarith) (by linarith)
      obtain ⟨hkl_m1, hstep_m1⟩ := hstep_kl (k₁ + (m + 1)) (by omega) hym_lt
      have hall_le : ∀ i ≤ m + 1,
          (1 ≤ deriv ψ (ℱr (z (k₁ + i - 1), σ (k₁ + i - 1)) - φReal xBar) *
            (a₂ * ‖z (k₁ + i) - z (k₁ + i - 1)‖)) ∧
          2 * ‖z (k₁ + i + 1) - z (k₁ + i)‖ ≤
            (a₂ / a₁) * (ψ (E (k₁ + i)) - ψ (E (k₁ + i + 1))) +
              ‖z (k₁ + i) - z (k₁ + i - 1)‖ := fun i hi ↦ by
        rcases eq_or_lt_of_le hi with rfl | hlt
        · exact ⟨hkl_m1, hstep_m1⟩
        · exact ih.2.1 i (Nat.lt_succ_iff.1 hlt)
      refine ⟨hym_lt, hall_le, ?_⟩
      have hsum_step : 2 * ∑ i ∈ Finset.range (m + 2), ‖z (k₁ + i + 1) - z (k₁ + i)‖ ≤
          ∑ i ∈ Finset.range (m + 2),
            ((a₂ / a₁) * (ψ (E (k₁ + i)) - ψ (E (k₁ + i + 1))) +
              ‖z (k₁ + i) - z (k₁ + i - 1)‖) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi ↦
          (hall_le i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).2
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_range_shift_sub (fun n ↦ ψ (E n)) k₁ (m + 2)] at hsum_step
      have hshift_prev := sum_range_norm_sub_prev_le z k₁ (m + 2)
      have hE_end_pos : 0 < E (k₁ + (m + 2)) := sub_pos.2 (hxBar_lt_z _ (by omega))
      have hE_end_lt : E (k₁ + (m + 2)) < η₀ := by
        have h1 : E (k₁ + (m + 2)) ≤ E (k₁ + 1) := by
          have := hanti_shift (show k₁ ≤ k₁ + (m + 1) by omega)
          simpa [Nat.add_assoc, φReal, E] using sub_le_sub_right this (φReal xBar)
        exact h1.trans_lt (hcond_all k₁ (by omega)).2.1
      have hψ_end_nn : 0 ≤ ψ (E (k₁ + (m + 2))) := hdes.nonneg ⟨hE_end_pos.le, hE_end_lt⟩
      have hmul_end : (a₂ / a₁) * (ψ (E k₁) - ψ (E (k₁ + (m + 2)))) ≤ (a₂ / a₁) * ψ (E k₁) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_pos ha₂_pos ha₁_pos).le
      linarith
  have hsum_shift : Summable (fun j : ℕ ↦ ‖z (k₁ + j + 1) - z (k₁ + j)‖) := by
    refine summable_of_sum_range_le (fun _ ↦ norm_nonneg _)
      (c := ‖z k₁ - z (k₁ - 1)‖ + (a₂ / a₁) * ψ (E k₁)) fun m ↦ ?_
    cases m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have hE1_pos : 0 < E k₁ := sub_pos.2 (hxBar_lt_z k₁ (by omega))
      have hE1_lt : E k₁ < η₀ := by
        have := (hcond_all (k₁ - 1) (by omega)).2.1
        rwa [show k₁ - 1 + 1 = k₁ by omega] at this
      have hψ_nn : 0 ≤ ψ (E k₁) := hdes.nonneg ⟨hE1_pos.le, hE1_lt⟩
      exact add_nonneg (norm_nonneg _) (mul_nonneg (div_pos ha₂_pos ha₁_pos).le hψ_nn)
    | succ m => exact (hind_strong m).2.2
  have hsum_z : Summable (fun k : ℕ ↦ ‖z (k + 1) - z k‖) := by
    rw [← summable_nat_add_iff k₁]
    exact hsum_shift.congr fun j ↦ by rw [Nat.add_comm j k₁, Nat.add_assoc k₁ j 1]
  have hsum_x : Summable (fun n : ℕ ↦ ‖A.x (n + 1) - A.x n‖) :=
    summable_norm_sub_of_nonNullSeq hinf hsum_z
  have hsum_dist : Summable (fun k : ℕ ↦ dist (z k) (z (k + 1))) :=
    hsum_z.congr fun k ↦ by rw [dist_eq_norm, norm_sub_rev]
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum_dist)
  have hx_eq : xBar = xStar := by
    have heq := Optimization.clusterSet_eq_singleton_of_tendsto hxStar
    rwa [heq, Set.mem_singleton_iff] at hz_cl
  subst hx_eq
  have hx_lim : Tendsto A.x atTop (𝓝 xBar) := (tendsto_iff_tendsto_nonNullSeq hinf).2 hxStar
  refine ⟨hstat, hx_lim, hsum_x, hsum_z, hxStar, hxBar_dom, hz_dom,
    η₀, ν, k₁, hη₀_pos, hν_pos, hk₁_ge2, hdes, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hk_ge1 : 1 ≤ k₁ + m := by omega
  have hkm1_eq : k₁ + m - 1 + 1 = k₁ + m := by omega
  have hlo : φReal xBar < φReal (z (k₁ + m)) := hxBar_lt_z (k₁ + m) hk_ge1
  have hℱ1 : φReal (z (k₁ + m)) ≤ ℱr (z (k₁ + m - 1), σ (k₁ + m - 1)) := by
    simpa only [hkm1_eq] using hreal_i (k₁ + m - 1)
  have hℱ2 : ℱr (z (k₁ + m - 1), σ (k₁ + m - 1)) < φReal xBar + η₀ :=
    (hcond_all (k₁ + m - 1) (by omega)).1
  have hind_m := (hind_strong m).2.1 m le_rfl
  exact ⟨hlo, hℱ1, hℱ2, hind_m.1, hind_m.2⟩

/-- `Theorem 3.22(i)` (`\label{convergence rate ipgm}`, `main.tex:1132-1138`):
under the KL property of `forwardBackwardSurrogate f g L ϱ A.lam` at `(xBar, 0)` for a cluster
point `xBar` when `(nullIterSet A.x)ᶜ` is infinite, `xBar` is a stationary point of `f + g`,
the full sequence `A.x` converges to `xBar`, and `A.x` has finite length
`∑ k, ‖A.x (k + 1) - A.x k‖ < ∞`. -/
theorem convergence_rate_ipgm [FiniteDimensional ℝ H] {f : H → ℝ} {g : H → EReal} {L ϱ : ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hL_pos : 0 < L)
    (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f)) (hg : IsWeaklyConvex ϱ g)
    (A : InexactPGM f g L ϱ) (heps_le : A.eps 0 ≤ A.r 0) (htheta_le : A.theta ≤ A.mu)
    (hrho : ∀ k : ℕ, A.rho k = ipgmConst L ϱ A.lam * A.eps k ^ 2)
    (hinf : (nullIterSet A.x)ᶜ.Infinite) {xBar : H} (hxBar : xBar ∈ Optimization.clusterSet A.x)
    (hkl : HasKLPropertyAt (forwardBackwardSurrogate f g L ϱ A.lam) (xBar, 0)) :
    (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal) + g z) xBar ∧
      Tendsto A.x atTop (𝓝 xBar) ∧
      Summable (fun k : ℕ ↦ ‖A.x (k + 1) - A.x k‖) := by
  obtain ⟨ψ, hdesig⟩ := hasKLPropertyAt_iff.1 hkl
  obtain ⟨hstat, hx_lim, hsum_x, -⟩ :=
    ipgm_kl_core hf_c2 hL_pos hf_lip hg A heps_le htheta_le hrho hinf hxBar hdesig
  exact ⟨hstat, hx_lim, hsum_x⟩

/-- `Theorem 3.22(ii)` (`\label{convergence rate ipgm}`, `main.tex:1140-1148`):
under a power-law KL property of `forwardBackwardSurrogate f g L ϱ A.lam` at `(xBar, 0)` with
`klPowerFun M q` (`M > 0`, `q ∈ (0, 1)`), the non-null subsequence `nonNullSeq A.x` converges
R-linearly to `xBar` when `q ≤ 1 / 2`, and satisfies
`‖nonNullSeq A.x k - xBar‖ ≤ γ * k ^ (-((1 - q) / (2 * q - 1)))` eventually when `1 / 2 < q`. -/
theorem convergence_rate_ipgm_rates [FiniteDimensional ℝ H] {f : H → ℝ} {g : H → EReal}
    {L ϱ : ℝ} (hf_c2 : ContDiff ℝ 2 f) (hL_pos : 0 < L)
    (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f)) (hg : IsWeaklyConvex ϱ g)
    (A : InexactPGM f g L ϱ) (heps_le : A.eps 0 ≤ A.r 0) (htheta_le : A.theta ≤ A.mu)
    (hrho : ∀ k : ℕ, A.rho k = ipgmConst L ϱ A.lam * A.eps k ^ 2)
    (hinf : (nullIterSet A.x)ᶜ.Infinite) {xBar : H} (hxBar : xBar ∈ Optimization.clusterSet A.x)
    {M q : ℝ} (hM : 0 < M) (hq : q ∈ Set.Ioo 0 1)
    (hkl : HasDesingularizedKLAt (forwardBackwardSurrogate f g L ϱ A.lam) (xBar, 0)
      (klPowerFun M q)) :
    (q ≤ 1 / 2 → Optimization.ConvergesRLinearlyTo (nonNullSeq A.x) xBar) ∧
      (1 / 2 < q →
        ∃ γ > (0 : ℝ), ∃ N : ℕ, ∀ k ≥ N,
          ‖nonNullSeq A.x k - xBar‖ ≤ γ * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) := by
  have hf_c1 : ContDiff ℝ 1 f := hf_c2.of_le one_le_two
  have hf_desc : SatisfiesDescent f L := SatisfiesDescent.of_hasLipschitzGrad hL_pos hf_c1 hf_lip
  have hrl : ϱ * A.lam < 1 := A.rho_mul_lam_lt hf_desc hg
  have hlam_pos : 0 < A.lam := A.lam_pos
  have hsc_pos : 0 < ipgmSurrogateConst L ϱ A.lam :=
    ipgmSurrogateConst_pos hlam_pos hrl A.step_lt
  let z := nonNullSeq A.x
  let φReal : H → ℝ := fun x ↦ f x + (g x).toReal
  let ℱr : H × ℝ → ℝ := fun p ↦ (forwardBackwardSurrogate f g L ϱ A.lam p).toReal
  let σ : ℕ → ℝ := fun k ↦ A.eps (nonNullIndex A.x k)
  let a₁ : ℝ := ipgmC1 L ϱ A.lam / (16 * A.lam ^ 2)
  let a₂ : ℝ := 2 * (A.lam⁻¹ + L + ipgmSurrogateConst L ϱ A.lam * A.lam⁻¹)
  have ha₁_pos : 0 < a₁ := div_pos (ipgmC1_pos hlam_pos A.step_lt) (by positivity)
  have ha₂_pos : 0 < a₂ := by positivity
  obtain ⟨_, _, _, hsum_z, hz_lim, _, _, η₀, ν, k₁, hη₀_pos, hν_pos, hk₁_ge2, hdes, hkl_seq⟩ :=
    ipgm_kl_core hf_c2 hL_pos hf_lip hg A heps_le htheta_le hrho hinf hxBar hkl
  let s : ℕ → ℝ := fun p ↦ ∑' k : ℕ, ‖z (p + k + 1) - z (p + k)‖
  have hsum_shift : ∀ p : ℕ, Summable (fun k : ℕ ↦ ‖z (p + k + 1) - z (p + k)‖) := fun p ↦
    ((summable_nat_add_iff p).2 hsum_z).congr fun k ↦ by
      rw [Nat.add_comm k p, Nat.add_assoc p k 1]
  have hs_sub_succ : ∀ p : ℕ, s p - s (p + 1) = ‖z (p + 1) - z p‖ := fun p ↦ by
    have hsplit := (hsum_shift p).tsum_eq_zero_add
    simp only [Nat.add_zero] at hsplit
    have htail : (∑' k : ℕ, ‖z (p + (k + 1) + 1) - z (p + (k + 1))‖) = s (p + 1) :=
      tsum_congr fun k ↦ by rw [show p + (k + 1) = p + 1 + k by omega]
    dsimp only [s] at htail ⊢
    rw [hsplit, htail, add_sub_cancel_right]
  have hs_pos : ∀ p : ℕ, 0 < s p := fun p ↦ by
    have hle : ‖z (p + 1) - z p‖ ≤ s p :=
      (hsum_shift p).le_tsum 0 (fun _ _ ↦ norm_nonneg _)
    have hpos : 0 < ‖z (p + 1) - z p‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 (nonNullSeq_ne_succ hinf p).symm)
    exact lt_of_lt_of_le hpos hle
  have hs_anti : ∀ p : ℕ, s (p + 1) ≤ s p := fun p ↦ by
    have := hs_sub_succ p; linarith [norm_nonneg (z (p + 1) - z p)]
  have hdist_le_s : ∀ p : ℕ, ‖z p - xBar‖ ≤ s p := fun p ↦ by
    have htri : ∀ n : ℕ, ‖z p - z (p + n)‖ ≤ s p := fun n ↦ by
      have h1 : ‖z p - z (p + n)‖ ≤ ∑ k ∈ Finset.range n, ‖z (p + k + 1) - z (p + k)‖ := by
        induction n with
        | zero => simp
        | succ n ihn =>
          calc ‖z p - z (p + (n + 1))‖
              = ‖(z p - z (p + n)) + -(z (p + n + 1) - z (p + n))‖ := by
                congr 1; rw [Nat.add_assoc]; abel
            _ ≤ ‖z p - z (p + n)‖ + ‖-(z (p + n + 1) - z (p + n))‖ := norm_add_le _ _
            _ = ‖z p - z (p + n)‖ + ‖z (p + n + 1) - z (p + n)‖ := by rw [norm_neg]
            _ ≤ ∑ k ∈ Finset.range n, ‖z (p + k + 1) - z (p + k)‖ +
                  ‖z (p + n + 1) - z (p + n)‖ := add_le_add ihn le_rfl
            _ = ∑ k ∈ Finset.range (n + 1), ‖z (p + k + 1) - z (p + k)‖ :=
                (Finset.sum_range_succ _ n).symm
      exact h1.trans ((hsum_shift p).sum_le_tsum (Finset.range n) fun _ _ ↦ norm_nonneg _)
    have hlim_norm : Tendsto (fun n : ℕ ↦ ‖z p - z (p + n)‖) atTop (𝓝 ‖z p - xBar‖) := by
      have hz_p : Tendsto (fun n : ℕ ↦ z (p + n)) atTop (𝓝 xBar) :=
        (hz_lim.comp (tendsto_add_atTop_nat p)).congr fun n ↦ by
          rw [Function.comp_apply, Nat.add_comm n p]
      exact (tendsto_const_nhds.sub hz_p).norm
    exact le_of_tendsto hlim_norm (Eventually.of_forall htri)
  have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
  have hq_pos : 0 < q := hq.1
  have hr_pos : 0 < (1 - q) / q := div_pos h1q_pos hq_pos
  have hs_bound : ∀ p : ℕ, k₁ ≤ p →
      s p ≤ ‖z p - z (p - 1)‖ +
        (a₂ * M / a₁) * (M * (1 - q) * a₂ * ‖z p - z (p - 1)‖) ^ ((1 - q) / q) := by
    intro p hp
    have hs_part1 : s p ≤ ‖z p - z (p - 1)‖ +
        (a₂ / a₁) * klPowerFun M q (φReal (z p) - φReal xBar) := by
      have hfin : ∀ n : ℕ, ∑ i ∈ Finset.range n, ‖z (p + i + 1) - z (p + i)‖ ≤
          ‖z p - z (p - 1)‖ + (a₂ / a₁) * klPowerFun M q (φReal (z p) - φReal xBar) := by
        intro n
        have hstep_sum : 2 * ∑ i ∈ Finset.range n, ‖z (p + i + 1) - z (p + i)‖ ≤
            ∑ i ∈ Finset.range n,
              ((a₂ / a₁) * (klPowerFun M q (φReal (z (p + i)) - φReal xBar) -
                  klPowerFun M q (φReal (z (p + i + 1)) - φReal xBar)) +
                ‖z (p + i) - z (p + i - 1)‖) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ ↦ (hkl_seq (p + i) (by omega)).2.2.2.2
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_range_shift_sub
          (fun m ↦ klPowerFun M q (φReal (z m) - φReal xBar)) p n] at hstep_sum
        have hshift_prev := sum_range_norm_sub_prev_le z p n
        have hE_nn : 0 ≤ klPowerFun M q (φReal (z (p + n)) - φReal xBar) := by
          rw [klPowerFun_apply]
          have hsub_nn := (sub_pos.2 (hkl_seq (p + n) (by omega)).1).le
          exact mul_nonneg hM.le (Real.rpow_nonneg hsub_nn _)
        have hmul_end : (a₂ / a₁) * (klPowerFun M q (φReal (z p) - φReal xBar) -
            klPowerFun M q (φReal (z (p + n)) - φReal xBar)) ≤
            (a₂ / a₁) * klPowerFun M q (φReal (z p) - φReal xBar) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_pos ha₂_pos ha₁_pos).le
        linarith
      exact le_of_tendsto (hsum_shift p).hasSum.tendsto_sum_nat (Eventually.of_forall hfin)
    have hklp := hkl_seq p hp
    have hEp_pos : 0 < φReal (z p) - φReal xBar := sub_pos.2 hklp.1
    set Δ : ℝ := ℱr (z (p - 1), σ (p - 1)) - φReal xBar
    have hEp_le_Δ : φReal (z p) - φReal xBar ≤ Δ := by dsimp [Δ]; linarith [hklp.2.1]
    have hΔ_pos : 0 < Δ := lt_of_lt_of_le hEp_pos hEp_le_Δ
    have hderiv := hklp.2.2.2.1
    rw [deriv_klPowerFun_of_pos hΔ_pos] at hderiv
    have hΔq_pos : 0 < Δ ^ q := Real.rpow_pos_of_pos hΔ_pos q
    have hΔq_le : Δ ^ q ≤ M * (1 - q) * a₂ * ‖z p - z (p - 1)‖ := by
      have hmul := mul_le_mul_of_nonneg_left hderiv hΔq_pos.le
      have hpow : Δ ^ q * Δ ^ (-q) = 1 := by
        rw [← Real.rpow_add hΔ_pos, add_neg_cancel, Real.rpow_zero]
      calc Δ ^ q = Δ ^ q * 1 := (mul_one _).symm
        _ ≤ Δ ^ q * (M * (1 - q) * Δ ^ (-q) * (a₂ * ‖z p - z (p - 1)‖)) := hmul
        _ = M * (1 - q) * a₂ * ‖z p - z (p - 1)‖ * (Δ ^ q * Δ ^ (-q)) := by ring
        _ = M * (1 - q) * a₂ * ‖z p - z (p - 1)‖ := by rw [hpow, mul_one]
    have hrpow_le : (φReal (z p) - φReal xBar) ^ (1 - q) ≤
        (M * (1 - q) * a₂ * ‖z p - z (p - 1)‖) ^ ((1 - q) / q) := by
      have h1 : (φReal (z p) - φReal xBar) ^ (1 - q) ≤ Δ ^ (1 - q) :=
        Real.rpow_le_rpow hEp_pos.le hEp_le_Δ h1q_pos.le
      have h2 : Δ ^ (1 - q) = (Δ ^ q) ^ ((1 - q) / q) := by
        rw [← Real.rpow_mul hΔ_pos.le, mul_div_cancel₀ _ hq_pos.ne']
      have h3 : (Δ ^ q) ^ ((1 - q) / q) ≤
          (M * (1 - q) * a₂ * ‖z p - z (p - 1)‖) ^ ((1 - q) / q) :=
        Real.rpow_le_rpow hΔq_pos.le hΔq_le hr_pos.le
      exact h1.trans (h2 ▸ h3)
    have hkl_mul : (a₂ / a₁) * klPowerFun M q (φReal (z p) - φReal xBar) ≤
        (a₂ * M / a₁) * (M * (1 - q) * a₂ * ‖z p - z (p - 1)‖) ^ ((1 - q) / q) := by
      rw [klPowerFun_apply, show (a₂ / a₁) * (M * (φReal (z p) - φReal xBar) ^ (1 - q)) =
          (a₂ * M / a₁) * (φReal (z p) - φReal xBar) ^ (1 - q) by ring]
      exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    linarith
  have hstep_z_zero : Tendsto (fun p : ℕ ↦ ‖z p - z (p - 1)‖) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hsum_z.tendsto_atTop_zero.congr fun p ↦ by rw [Nat.add_sub_cancel]
  constructor
  · intro hq_le
    have hexp_ge : 1 ≤ (1 - q) / q := (one_le_div hq_pos).2 (by linarith)
    have hprod_lim : Tendsto (fun p : ℕ ↦ M * (1 - q) * a₂ * ‖z p - z (p - 1)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hstep_z_zero.const_mul (M * (1 - q) * a₂)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hprod_lim.eventually (Iic_mem_nhds zero_lt_one))
    let k₂ : ℕ := max k₁ N₁
    let α : ℝ := 1 + (a₂ * M / a₁) * (M * (1 - q) * a₂)
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hs_rec : ∀ p : ℕ, k₂ ≤ p → s (p + 1) ≤ (α / (1 + α)) * s p := fun p hp ↦ by
      have hp1 : k₁ ≤ p + 1 := (le_max_left k₁ N₁).trans (hp.trans (Nat.le_succ p))
      have hpN : N₁ ≤ p + 1 := (le_max_right k₁ N₁).trans (hp.trans (Nat.le_succ p))
      have hu_le : M * (1 - q) * a₂ * ‖z (p + 1) - z p‖ ≤ 1 := by
        simpa only [Nat.add_sub_cancel] using hN₁ (p + 1) hpN
      have hrpow_u : (M * (1 - q) * a₂ * ‖z (p + 1) - z p‖) ^ ((1 - q) / q) ≤
          M * (1 - q) * a₂ * ‖z (p + 1) - z p‖ :=
        Real.rpow_le_self_of_le_one (by positivity) hu_le hexp_ge
      have hsp1 := hs_bound (p + 1) hp1
      simp only [Nat.add_sub_cancel] at hsp1
      have hlin : s (p + 1) ≤ α * ‖z (p + 1) - z p‖ := by
        have h1 : (a₂ * M / a₁) * (M * (1 - q) * a₂ * ‖z (p + 1) - z p‖) ^ ((1 - q) / q) ≤
            (a₂ * M / a₁) * (M * (1 - q) * a₂ * ‖z (p + 1) - z p‖) :=
          mul_le_mul_of_nonneg_left hrpow_u (by positivity)
        dsimp only [α]; linarith
      rw [← hs_sub_succ p] at hlin
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      linarith
    let μ : ℝ := α / (1 + α)
    have hμ_pos : 0 < μ := div_pos hα_pos (by linarith)
    have hμ_lt : μ < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have hgeom : ∀ m : ℕ, s (k₂ + m) ≤ μ ^ m * s k₂ := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← Nat.add_assoc, pow_succ', mul_assoc]
        exact (hs_rec (k₂ + m) (Nat.le_add_right k₂ m)).trans
          (mul_le_mul_of_nonneg_left ih hμ_pos.le)
    refine Optimization.convergesRLinearlyTo_of_eventually_le hμ_pos hμ_lt (C := s k₂ / μ ^ k₂) ?_
    refine eventually_atTop.2 ⟨k₂, fun p hp ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hp
    have hpow : μ ^ (k₂ + m) = μ ^ m * μ ^ k₂ := by rw [add_comm, pow_add]
    have hμk_pos : 0 < μ ^ k₂ := pow_pos hμ_pos k₂
    calc dist (z (k₂ + m)) xBar = ‖z (k₂ + m) - xBar‖ := dist_eq_norm _ _
      _ ≤ s (k₂ + m) := hdist_le_s (k₂ + m)
      _ ≤ μ ^ m * s k₂ := hgeom m
      _ = (s k₂ / μ ^ k₂) * μ ^ (k₂ + m) := by rw [hpow]; field_simp [hμk_pos.ne']
  · intro hq_gt
    have hr_lt : (1 - q) / q < 1 := (div_lt_one hq_pos).2 (by linarith)
    let α : ℝ := q / (1 - q)
    have hα_gt : 1 < α := (one_lt_div h1q_pos).2 (by linarith)
    have hα_pos : 0 < α := zero_lt_one.trans hα_gt
    have hrα : ((1 - q) / q) * α = 1 := by dsimp [α]; field_simp [hq_pos.ne', h1q_pos.ne']
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hstep_z_zero.eventually (Iic_mem_nhds zero_lt_one))
    let k₂ : ℕ := max k₁ N₁
    let c : ℝ := 1 + (a₂ * M / a₁) * (M * (1 - q) * a₂) ^ ((1 - q) / q)
    have hc_pos : 0 < c := by dsimp [c]; positivity
    let β : ℝ := c ^ α
    have hβ_pos : 0 < β := Real.rpow_pos_of_pos hc_pos α
    have hstep_rpow : ∀ p : ℕ, k₂ ≤ p → s (p + 1) ^ α ≤ β * (s p - s (p + 1)) := fun p hp ↦ by
      have hp1 : k₁ ≤ p + 1 := (le_max_left k₁ N₁).trans (hp.trans (Nat.le_succ p))
      have hpN : N₁ ≤ p + 1 := (le_max_right k₁ N₁).trans (hp.trans (Nat.le_succ p))
      have hdx_le : ‖z (p + 1) - z p‖ ≤ 1 := by
        simpa only [Nat.add_sub_cancel] using hN₁ (p + 1) hpN
      have hdx_pos : 0 < ‖z (p + 1) - z p‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 (nonNullSeq_ne_succ hinf p).symm)
      have hdx_rpow : ‖z (p + 1) - z p‖ ≤ ‖z (p + 1) - z p‖ ^ ((1 - q) / q) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hdx_pos hdx_le hr_lt.le
      have hsp1 := hs_bound (p + 1) hp1
      simp only [Nat.add_sub_cancel] at hsp1
      have hmul_rpow : (M * (1 - q) * a₂ * ‖z (p + 1) - z p‖) ^ ((1 - q) / q) =
          (M * (1 - q) * a₂) ^ ((1 - q) / q) * ‖z (p + 1) - z p‖ ^ ((1 - q) / q) :=
        Real.mul_rpow (by positivity) (norm_nonneg _)
      rw [hmul_rpow] at hsp1
      have hsc : s (p + 1) ≤ c * ‖z (p + 1) - z p‖ ^ ((1 - q) / q) := by
        have h1 : ‖z (p + 1) - z p‖ + (a₂ * M / a₁) *
            ((M * (1 - q) * a₂) ^ ((1 - q) / q) * ‖z (p + 1) - z p‖ ^ ((1 - q) / q)) ≤
            c * ‖z (p + 1) - z p‖ ^ ((1 - q) / q) := by
          have h2 : c * ‖z (p + 1) - z p‖ ^ ((1 - q) / q) =
              ‖z (p + 1) - z p‖ ^ ((1 - q) / q) +
              (a₂ * M / a₁) * ((M * (1 - q) * a₂) ^ ((1 - q) / q) *
                ‖z (p + 1) - z p‖ ^ ((1 - q) / q)) := by
            dsimp only [c]; ring
          linarith
        exact hsp1.trans h1
      have hrpow_s := Real.rpow_le_rpow (hs_pos (p + 1)).le hsc hα_pos.le
      rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), hrα, Real.rpow_one, ← hs_sub_succ p] at hrpow_s
      exact hrpow_s
    obtain ⟨γ, hγ_pos, K₀, hK₀⟩ := rpow_tail_le_of_rpow_succ_le_sub (fun k _ ↦ hs_pos k)
      (fun k _ ↦ hs_anti k) hα_gt hβ_pos hstep_rpow
    have hexp_eq : -(1 / (α - 1)) = -((1 - q) / (2 * q - 1)) := by
      dsimp only [α]
      have h2q : 2 * q - 1 ≠ 0 := by linarith
      field_simp [h1q_pos.ne', h2q]; ring
    rw [hexp_eq] at hK₀
    exact ⟨γ, hγ_pos, K₀, fun k hk ↦ (hdist_le_s k).trans (hK₀ k hk)⟩

end ConvergenceRateIPGM

end Papers.arxiv_2307_15596
