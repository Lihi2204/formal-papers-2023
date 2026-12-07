module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Escorcia, Erwin Suazo, "On explicit
   soliton solutions and blow-up for coupled variable coefficient nonlinear Schr\"{o}dinger
   equations", arXiv:2310.14440 (v2), https://arxiv.org/abs/2310.14440. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2310_14440.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # 1D Similarity Reduction, Characteristic ODE, and Multiparameter Riccati Solution

Formalizes the 1D similarity reduction from coupled VCNLS to constant-coefficient coupled NLS and
focusing Manakov systems, the characteristic second-order linear ODE under the amplitude-chirp
substitution, and the multiparameter Riccati ODE solution with its Abel–Wronskian identity and
`𝓝[≠] 0` initial-value limits, under standard Lean axioms.
## Source correspondence
- `main2.tex` (`arXiv:2310.14440v2`): Section 3, Theorem 1
  (`\ref{Th1}`, `\ref{vcNLS1}`–`\ref{vcNLS2}`, `\ref{form1}`–`\ref{Cassical 2}`) and Section 7
  (`\ref{mu}`–`\ref{kappa0}`). Source discrepancies: None. -/

public section
namespace Papers.arxiv_2310_14440
open Complex Filter MeasureTheory Real Set Topology

/-! ### 1. Similarity Reduction to Constant-Coefficient Coupled NLS (`\ref{Th1}`) -/
private lemma hasDerivAt_congr_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {g : ℝ → E} {g' : E} {t : ℝ} (hg : HasDerivAt g g' t) (hfg : ∀ s, f s = g s) :
    HasDerivAt f g' t := hg.congr_of_eventuallyEq (Filter.Eventually.of_forall hfg)
private lemma hasDerivAt_eq (f : ℝ → ℝ) {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t)
    (h : f = g := by rfl) : HasDerivAt f g' t := h ▸ hg
private lemma hasDerivAt_uncurry_comp {χ : ℝ → ℝ → ℂ} {f g : ℝ → ℝ} {t ξ' γ' : ℝ}
    (hχ : DifferentiableAt ℝ (Function.uncurry χ) (f t, g t)) (hf : HasDerivAt f ξ' t)
    (hg : HasDerivAt g γ' t) : HasDerivAt (fun s ↦ χ (f s) (g s))
      ((ξ' : ℂ) * deriv (fun y ↦ χ y (g t)) (f t) +
        (γ' : ℂ) * deriv (fun σ ↦ χ (f t) σ) (g t)) t := by
  have hy := hasDerivAt_congr_fun (fun y ↦ χ y (g t)) (hχ.hasFDerivAt.comp_hasDerivAt_of_eq (f t)
    ((hasDerivAt_id' (f t)).prodMk (hasDerivAt_const (f t) (g t))) rfl) fun _ ↦ by simp
  have hσ := hasDerivAt_congr_fun (fun σ ↦ χ (f t) σ) (hχ.hasFDerivAt.comp_hasDerivAt_of_eq (g t)
    ((hasDerivAt_const (g t) (f t)).prodMk (hasDerivAt_id' (g t))) rfl) fun _ ↦ by simp
  have hcomp := hasDerivAt_congr_fun (fun s ↦ χ (f s) (g s))
    (hχ.hasFDerivAt.comp_hasDerivAt_of_eq t (hf.prodMk hg) rfl) fun _ ↦ by simp
  have hvec : ((ξ', γ') : ℝ × ℝ) = ξ' • (1, 0) + γ' • (0, 1) := by ext <;> simp
  exact hcomp.congr_deriv (by rw [hvec, map_add, map_smul, map_smul, Complex.real_smul,
    Complex.real_smul, hy.deriv, hσ.deriv])
private lemma differentiableAt_uncurry_fst {χ : ℝ → ℝ → ℂ} {ξ τ : ℝ}
    (hχ : DifferentiableAt ℝ (Function.uncurry χ) (ξ, τ)) : DifferentiableAt ℝ (χ · τ) ξ :=
  (hasDerivAt_uncurry_comp hχ (hasDerivAt_id' ξ) (hasDerivAt_const ξ τ)).differentiableAt
private lemma norm_apply_rpow (P : SimilarityTransform1D) (χ : ℝ → ℝ → ℂ) (s x t : ℝ)
    (hμ : 0 < P.μ t) :
    ‖P.apply χ x t‖ ^ (2 * s) = ((P.μ t) ^ s)⁻¹ * ‖χ (P.xi x t) (P.γ t)‖ ^ (2 * s) := by
  rw [SimilarityTransform1D.norm_apply, Real.mul_rpow (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (norm_nonneg _), Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hμ.le,
    show (1 / 2 : ℝ) * (2 * s) = s by ring]
private lemma hasDerivAt_xi_fst (P : SimilarityTransform1D) (y t : ℝ) :
    HasDerivAt (fun z ↦ P.xi z t) (P.β t) y := by
  simp only [SimilarityTransform1D.xi_apply]
  exact (((hasDerivAt_id' y).const_mul (P.β t)).add_const (P.ε t)).congr_deriv (mul_one _)
private lemma hasDerivAt_comp_xi (P : SimilarityTransform1D) {f : ℝ → ℂ} {f' : ℂ} {y t : ℝ}
    (hf : HasDerivAt f f' (P.xi y t)) : HasDerivAt (fun z ↦ f (P.xi z t)) ((P.β t : ℂ) * f') y :=
  @Complex.real_smul (P.β t) f' ▸ hasDerivAt_congr_fun (fun z ↦ f (P.xi z t))
    (hf.scomp y (hasDerivAt_xi_fst P y t)) fun _ ↦ (Function.comp_apply).symm
private lemma apply_component_pde {C : VCNLSCoefficients1D} {P : SimilarityTransform1D}
    {l₀ lam : ℝ} {χ : ℝ → ℝ → ℂ} {x t M N : ℝ} (hl₀ : l₀ = 1 ∨ l₀ = -1)
    (hRic : IsRiccatiSolution1D C P l₀ t) (hμ : 0 < P.μ t)
    (hh : C.h t = lam * C.a t * (P.β t) ^ 2 * (P.μ t) ^ C.s) (hMN : M = ((P.μ t) ^ C.s)⁻¹ * N)
    (hχ_unc : DifferentiableAt ℝ (Function.uncurry χ) (P.xi x t, P.γ t))
    (hχ_xx : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ χ z (P.γ t)) y) (P.xi x t))
    (hχ_nhds : ∀ᶠ z in 𝓝 (P.xi x t), DifferentiableAt ℝ (fun w ↦ χ w (P.γ t)) z)
    (hpde : I * deriv (fun σ ↦ χ (P.xi x t) σ) (P.γ t) -
      (l₀ : ℂ) * deriv (fun y ↦ deriv (fun z ↦ χ z (P.γ t)) y) (P.xi x t) +
      ((l₀ * lam * N : ℝ) : ℂ) * χ (P.xi x t) (P.γ t) = 0) :
    DifferentiableAt ℝ (fun τ ↦ P.apply χ x τ) t ∧ DifferentiableAt ℝ (fun y ↦ P.apply χ y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ P.apply χ z t) y) x ∧
    I * deriv (fun τ ↦ P.apply χ x τ) t =
      -(C.a t : ℂ) * deriv (fun y ↦ deriv (fun z ↦ P.apply χ z t) y) x +
        ((C.b t * x ^ 2 : ℝ) - I * (C.d t : ℂ) - (x * C.f t : ℝ)) * P.apply χ x t +
        I * ((C.g t - C.c t * x : ℝ) : ℂ) * deriv (fun y ↦ P.apply χ y t) x +
        ((C.h t * M : ℝ) : ℂ) * P.apply χ x t := by
  rcases (isRiccatiSolution1D_iff ..).mp hRic with
    ⟨hdα, hdβ, hdγ, hdδ, hdε, hdκ, hdμ, hα, hβ, hγ, hδ, hε, hκ, hμ'⟩
  set A : ℝ := (Real.sqrt (P.μ t))⁻¹; have hsqrt_ne := (Real.sqrt_pos.mpr hμ).ne'
  set E : ℝ → ℂ := fun y ↦ Complex.exp (I * ((P.α t * y ^ 2 + P.δ t * y + P.κ t : ℝ) : ℂ))
  have hA_deriv : HasDerivAt (fun τ ↦ (((Real.sqrt (P.μ τ))⁻¹ : ℝ) : ℂ))
      (((-(2 * C.a t * P.α t + C.d t) * A : ℝ) : ℂ)) t := by
    have h1 := hasDerivAt_congr_fun (fun τ ↦ (Real.sqrt (P.μ τ))⁻¹)
      (((Real.hasDerivAt_sqrt hμ.ne').comp t hdμ.hasDerivAt).fun_inv hsqrt_ne) fun _ ↦ by simp
    refine (h1.congr_deriv ?_).ofReal_comp
    dsimp [A]; rw [Real.sq_sqrt hμ.le, hμ']; field_simp [hμ.ne', hsqrt_ne]; ring
  have hEt := (((((hdα.hasDerivAt.mul_const (x ^ 2)).fun_add
    (hdδ.hasDerivAt.mul_const x)).fun_add hdκ.hasDerivAt).ofReal_comp).const_mul I).cexp
  have hxit : HasDerivAt (fun τ ↦ P.xi x τ) (deriv P.β t * x + deriv P.ε t) t := by
    simp only [SimilarityTransform1D.xi_apply]
    exact (hdβ.hasDerivAt.mul_const x).fun_add hdε.hasDerivAt
  have hψt := hasDerivAt_congr_fun (fun τ ↦ P.apply χ x τ) ((hA_deriv.fun_mul hEt).fun_mul
    (hasDerivAt_uncurry_comp hχ_unc hxit hdγ.hasDerivAt)) (SimilarityTransform1D.apply_def P χ x)
  have hEx : ∀ y : ℝ, HasDerivAt E (E y * (I * ((2 * P.α t * y + P.δ t : ℝ) : ℂ))) y := fun y ↦
    ((((((hasDerivAt_pow 2 y).const_mul (P.α t)).fun_add ((hasDerivAt_id' y).const_mul
      (P.δ t))).add_const (P.κ t)).congr_deriv (by ring)).ofReal_comp.const_mul I).cexp
  have hψx_at : ∀ y : ℝ, DifferentiableAt ℝ (fun w ↦ χ w (P.γ t)) (P.xi y t) →
      HasDerivAt (fun z ↦ P.apply χ z t) ((A : ℂ) * E y * (I * ((2 * P.α t * y + P.δ t : ℝ) : ℂ) *
        χ (P.xi y t) (P.γ t) + (P.β t : ℂ) * deriv (fun w ↦ χ w (P.γ t)) (P.xi y t))) y :=
    fun y hdy ↦ (hasDerivAt_congr_fun (fun z ↦ P.apply χ z t) (((hEx y).const_mul (A : ℂ)).fun_mul
      (hasDerivAt_comp_xi P hdy.hasDerivAt)) fun z ↦
        SimilarityTransform1D.apply_def P χ z t).congr_deriv (by ring)
  have hχ_x0 := differentiableAt_uncurry_fst hχ_unc; have hψx := hψx_at x hχ_x0
  have hψ'_ev := ((hasDerivAt_xi_fst P x t).continuousAt.eventually hχ_nhds).mono fun y hy ↦
    (hψx_at y hy).deriv
  have hlin : HasDerivAt (fun y : ℝ ↦ I * ((2 * P.α t * y + P.δ t : ℝ) : ℂ))
      (I * ((2 * P.α t : ℝ) : ℂ)) x := (((((hasDerivAt_id' x).const_mul (2 * P.α t)).add_const
    (P.δ t)).ofReal_comp).const_mul I).congr_deriv (by push_cast; ring)
  have hψxx := (((hEx x).const_mul (A : ℂ)).fun_mul ((hlin.fun_mul
    (hasDerivAt_comp_xi P hχ_x0.hasDerivAt)).fun_add
      ((hasDerivAt_comp_xi P hχ_xx.hasDerivAt).const_mul (P.β t : ℂ)))).congr_of_eventuallyEq
    hψ'_ev
  refine ⟨hψt.differentiableAt, hψx.differentiableAt, hψxx.differentiableAt, ?_⟩
  rw [hψt.deriv, hψx.deriv, hψxx.deriv, SimilarityTransform1D.apply_def,
    show C.h t * M = lam * C.a t * (P.β t) ^ 2 * N by
      rw [hh, hMN]; field_simp [(Real.rpow_pos_of_pos hμ C.s).ne']]
  have hl₀_sq : (l₀ : ℂ) ^ 2 = 1 := by rcases hl₀ with rfl | rfl <;> norm_num
  replace hα := congrArg Complex.ofReal hα; replace hβ := congrArg Complex.ofReal hβ
  replace hγ := congrArg Complex.ofReal hγ; replace hδ := congrArg Complex.ofReal hδ
  replace hε := congrArg Complex.ofReal hε; replace hκ := congrArg Complex.ofReal hκ
  dsimp [A, E]; push_cast at hα hβ hγ hδ hε hκ hpde ⊢
  set Ex := Complex.exp (I * ((P.α t : ℂ) * (x : ℂ) ^ 2 + (P.δ t : ℂ) * (x : ℂ) + (P.κ t : ℂ)))
  set Am : ℂ := ((Real.sqrt (P.μ t) : ℂ))⁻¹
  linear_combination -Am * Ex * χ (P.xi x t) (P.γ t) * ((x : ℂ) ^ 2 * hα + (x : ℂ) * hδ + hκ) +
    I * Am * Ex * deriv (fun y ↦ χ y (P.γ t)) (P.xi x t) * ((x : ℂ) * hβ + hε) +
    I * Am * Ex * deriv (fun σ ↦ χ (P.xi x t) σ) (P.γ t) * hγ -
    Am * Ex * (C.a t : ℂ) * (P.β t : ℂ) ^ 2 * ((l₀ : ℂ) * hpde +
      (deriv (fun y ↦ deriv (fun z ↦ χ z (P.γ t)) y) (P.xi x t) -
        (lam : ℂ) * (N : ℂ) * χ (P.xi x t) (P.γ t)) * hl₀_sq) +
    Am * Ex * ((((deriv P.α t : ℝ) : ℂ) * (x : ℂ) ^ 2 + ((deriv P.δ t : ℝ) : ℂ) * (x : ℂ) +
      ((deriv P.κ t : ℝ) : ℂ) + ((C.a t : ℂ) * (2 * (P.α t : ℂ) * (x : ℂ) + (P.δ t : ℂ)) -
        ((C.g t : ℂ) - (C.c t : ℂ) * (x : ℂ))) * (2 * (P.α t : ℂ) * (x : ℂ) + (P.δ t : ℂ))) *
      χ (P.xi x t) (P.γ t)) * Complex.I_mul_I
section SimilarityReduction
variable {C : VCNLSCoefficients1D} {P : SimilarityTransform1D} {χ φ : ℝ → ℝ → ℂ} {x t : ℝ}
/-- Local similarity reduction from constant-coefficient coupled NLS near `P.xi x t` to VCNLS. -/
theorem solvesVCNLS1D_of_eventually_solvesConstNLS1D {l₀ lam : ℝ} (hl₀ : l₀ = 1 ∨ l₀ = -1)
    (hRic : IsRiccatiSolution1D C P l₀ t) (hμ : 0 < P.μ t)
    (hh : C.h t = lam * C.a t * (P.β t) ^ 2 * (P.μ t) ^ C.s)
    (hConst : ∀ᶠ ξ in 𝓝 (P.xi x t), SolvesConstNLS1D l₀ lam C.s χ φ ξ (P.γ t)) :
    SolvesVCNLS1D C (P.apply χ) (P.apply φ) x t := by
  rcases (solvesConstNLS1D_iff ..).mp hConst.self_of_nhds with ⟨hχu, hχx, hφu, hφx, hχp, hφp⟩
  have hMN : ‖P.apply φ x t‖ ^ (2 * C.s) + ‖P.apply χ x t‖ ^ (2 * C.s) = ((P.μ t) ^ C.s)⁻¹ *
      (‖φ (P.xi x t) (P.γ t)‖ ^ (2 * C.s) + ‖χ (P.xi x t) (P.γ t)‖ ^ (2 * C.s)) := by
    rw [norm_apply_rpow P φ C.s x t hμ, norm_apply_rpow P χ C.s x t hμ, mul_add]
  have hψ := apply_component_pde hl₀ hRic hμ hh hMN hχu hχx
    (hConst.mono fun _ hz ↦ differentiableAt_uncurry_fst ((solvesConstNLS1D_iff ..).mp hz).1) hχp
  have hΦ := apply_component_pde hl₀ hRic hμ hh hMN hφu hφx (hConst.mono fun _ hz ↦
    differentiableAt_uncurry_fst ((solvesConstNLS1D_iff ..).mp hz).2.2.1) hφp
  exact (solvesVCNLS1D_iff ..).mpr
    ⟨hψ.1, hψ.2.1, hψ.2.2.1, hΦ.1, hΦ.2.1, hΦ.2.2.1, hψ.2.2.2, hΦ.2.2.2⟩
/-- Similarity reduction from constant-coefficient coupled NLS to 1D VCNLS. -/
theorem solvesVCNLS1D_of_solvesConstNLS1D {l₀ lam : ℝ} (hl₀ : l₀ = 1 ∨ l₀ = -1)
    (hRic : IsRiccatiSolution1D C P l₀ t) (hμ : 0 < P.μ t)
    (hh : C.h t = lam * C.a t * (P.β t) ^ 2 * (P.μ t) ^ C.s)
    (hConst : ∀ ξ, SolvesConstNLS1D l₀ lam C.s χ φ ξ (P.γ t)) :
    SolvesVCNLS1D C (P.apply χ) (P.apply φ) x t :=
  solvesVCNLS1D_of_eventually_solvesConstNLS1D hl₀ hRic hμ hh (Filter.Eventually.of_forall hConst)
/-- Cubic (`s = 1`) similarity reduction from constant-coefficient coupled NLS to 1D VCNLS. -/
theorem solvesVCNLS1D_cubic_of_solvesConstNLS1D {l₀ lam : ℝ} (hs : C.s = 1)
    (hl₀ : l₀ = 1 ∨ l₀ = -1) (hRic : IsRiccatiSolution1D C P l₀ t) (hμ : 0 < P.μ t)
    (hh : C.h t = lam * C.a t * (P.β t) ^ 2 * P.μ t)
    (hConst : ∀ ξ, SolvesConstNLS1D l₀ lam 1 χ φ ξ (P.γ t)) :
    SolvesVCNLS1D C (P.apply χ) (P.apply φ) x t := solvesVCNLS1D_of_solvesConstNLS1D hl₀ hRic hμ
  (by rw [hs, Real.rpow_one]; exact hh) (hs ▸ hConst)
/-- Similarity reduction from focusing Manakov (`l₀ = -1`, `lam = -2`, `s = 1`) to 1D VCNLS. -/
theorem solvesVCNLS1D_of_solvesManakov1D (hs : C.s = 1) (hRic : IsRiccatiSolution1D C P (-1) t)
    (hμ : 0 < P.μ t) (hh : C.h t = -2 * C.a t * (P.β t) ^ 2 * P.μ t)
    (hMan : ∀ ξ, SolvesManakov1D χ φ ξ (P.γ t)) :
    SolvesVCNLS1D C (P.apply χ) (P.apply φ) x t := by
  refine solvesVCNLS1D_cubic_of_solvesConstNLS1D hs (Or.inr rfl) hRic hμ hh fun ξ ↦ ?_
  rcases (solvesManakov1D_iff ..).mp (hMan ξ) with ⟨h1, h2, h3, h4, hp1, hp2⟩
  rw [solvesConstNLS1D_iff]
  simp only [ofReal_neg, ofReal_one, neg_mul, one_mul, sub_neg_eq_add, mul_neg, neg_neg,
    mul_one, Real.rpow_two]
  exact ⟨h1, h2, h3, h4, hp1, hp2⟩
end SimilarityReduction

/-! ### 2. Amplitude-Chirp Substitution (`\ref{sus1}`) and Characteristic ODE (`\ref{Carac1}`) -/

/-- First-order coefficient `η(t) = a'(t) / a(t) - 2 c(t) + 4 d(t)` of the characteristic ODE. -/
noncomputable def charEta (C : VCNLSCoefficients1D) (t : ℝ) : ℝ :=
  deriv C.a t / C.a t - 2 * C.c t + 4 * C.d t
/-- Unfolding formula for `charEta`. -/
theorem charEta_def (C : VCNLSCoefficients1D) (t : ℝ) :
    charEta C t = deriv C.a t / C.a t - 2 * C.c t + 4 * C.d t := (rfl)
/-- Zeroth-order coefficient `σ(t)` of the characteristic ODE. -/
noncomputable def charSigma (C : VCNLSCoefficients1D) (t : ℝ) : ℝ :=
  C.a t * C.b t - C.c t * C.d t + (C.d t) ^ 2 + (C.d t * (deriv C.a t / C.a t) - deriv C.d t) / 2
/-- Unfolding formula for `charSigma`. -/
theorem charSigma_def (C : VCNLSCoefficients1D) (t : ℝ) : charSigma C t = C.a t * C.b t -
    C.c t * C.d t + (C.d t) ^ 2 + (C.d t * (deriv C.a t / C.a t) - deriv C.d t) / 2 := (rfl)
/-- Factored logarithmic-derivative form of `charSigma` whenever `C.d t ≠ 0`. -/
theorem charSigma_eq_of_d_ne_zero (C : VCNLSCoefficients1D) {t : ℝ} (hd : C.d t ≠ 0) :
    charSigma C t = C.a t * C.b t - C.c t * C.d t + (C.d t) ^ 2 +
      C.d t / 2 * (deriv C.a t / C.a t - deriv C.d t / C.d t) := by
  rw [charSigma_def]; field_simp [hd]
/-- Equivalence between `μ' = (4 a α + 2 d) μ` and `α = (1 / (4 a)) (μ' / μ) - d / (2 a)`. -/
theorem alpha_eq_iff_deriv_mu {C : VCNLSCoefficients1D} {P : SimilarityTransform1D} {t : ℝ}
    (ha : C.a t ≠ 0) (hμ : P.μ t ≠ 0) : deriv P.μ t = (4 * C.a t * P.α t + 2 * C.d t) * P.μ t ↔
      P.α t = 1 / (4 * C.a t) * (deriv P.μ t / P.μ t) - C.d t / (2 * C.a t) := by
  constructor <;> intro h <;> rw [h] <;> field_simp [ha, hμ] <;> ring
section CharODE
variable {C : VCNLSCoefficients1D} {α μ : ℝ → ℝ} {t : ℝ} (ha : C.a t ≠ 0) (hμ : μ t ≠ 0)
  (ha_diff : DifferentiableAt ℝ C.a t) (hd_diff : DifferentiableAt ℝ C.d t)
  (hμ_diff : DifferentiableAt ℝ μ t) (hμ'_diff : DifferentiableAt ℝ (deriv μ) t)
  (hα : α =ᶠ[𝓝 t] fun s ↦ 1 / (4 * C.a s) * (deriv μ s / μ s) - C.d s / (2 * C.a s))
include ha hμ ha_diff hd_diff hμ_diff hμ'_diff hα
/-- Under `α = (1 / (4 a)) (μ' / μ) - d / (2 a)` near `t`, `α` is differentiable at `t` and its
Riccati expression equals the characteristic ODE residual divided by `4 a(t) μ(t)`. -/
theorem riccati_alpha_eq_characteristic_div :
    DifferentiableAt ℝ α t ∧ deriv α t + C.b t + 2 * C.c t * α t + 4 * C.a t * (α t) ^ 2 =
      (deriv (deriv μ) t - charEta C t * deriv μ t + 4 * charSigma C t * μ t) /
        (4 * C.a t * μ t) := by
  have hα_quo : α =ᶠ[𝓝 t] fun s ↦ (deriv μ s - 2 * C.d s * μ s) / (4 * C.a s * μ s) := by
    filter_upwards [hα, ha_diff.continuousAt.eventually_ne ha,
      hμ_diff.continuousAt.eventually_ne hμ] with s hs has hμs
    rw [hs]; field_simp [has, hμs]; ring
  have hquo := ((hμ'_diff.hasDerivAt.fun_sub
      ((hd_diff.hasDerivAt.const_mul 2).fun_mul hμ_diff.hasDerivAt)).fun_div
    ((ha_diff.hasDerivAt.const_mul 4).fun_mul hμ_diff.hasDerivAt)
    (mul_ne_zero (mul_ne_zero (by norm_num) ha) hμ)).congr_of_eventuallyEq hα_quo
  exact ⟨hquo.differentiableAt, by
    rw [hquo.deriv, hα_quo.self_of_nhds, charEta_def, charSigma_def]; field_simp [ha, hμ]; ring⟩
/-- Equivalence between the Riccati equation for `α` and the characteristic ODE for `μ`. -/
theorem riccati_alpha_iff_characteristic_ode :
    deriv α t + C.b t + 2 * C.c t * α t + 4 * C.a t * (α t) ^ 2 = 0 ↔
      deriv (deriv μ) t - charEta C t * deriv μ t + 4 * charSigma C t * μ t = 0 := by
  rw [(riccati_alpha_eq_characteristic_div ha hμ ha_diff hd_diff hμ_diff hμ'_diff hα).2,
    div_eq_zero_iff]; exact or_iff_left (mul_ne_zero (mul_ne_zero (by norm_num) ha) hμ)
end CharODE

/-! ### 3. Multiparameter Solution of the Riccati System (`\ref{mu}`–`\ref{kappa0}`) -/

section RiccatiDefs
variable (C : VCNLSCoefficients1D)
/-- Integrating factor `w(t) = exp(-∫_0^t (c(s) - 2 d(s)) ds)` for the Riccati system. -/
noncomputable def riccatiW (t : ℝ) : ℝ := Real.exp (-∫ s in (0 : ℝ)..t, (C.c s - 2 * C.d s))
/-- Unfolding formula for `riccatiW`. -/
theorem riccatiW_def (t : ℝ) : riccatiW C t =
    Real.exp (-∫ s in (0 : ℝ)..t, (C.c s - 2 * C.d s)) := (rfl)
/-- Value of `riccatiW` at `t = 0`. -/
@[simp] theorem riccatiW_zero : riccatiW C 0 = 1 := by simp [riccatiW_def]
/-- Strict positivity of `riccatiW`. -/
theorem riccatiW_pos (t : ℝ) : 0 < riccatiW C t := Real.exp_pos _
/-- Nonvanishing of `riccatiW`. -/
theorem riccatiW_ne_zero (t : ℝ) : riccatiW C t ≠ 0 := (riccatiW_pos C t).ne'
section AuxMu0
variable (μ₀ : ℝ → ℝ)
/-- Auxiliary chirp component `α₀(t) = (1 / (4 a(t))) (μ₀'(t) / μ₀(t)) - d(t) / (2 a(t))`. -/
noncomputable def riccatiAlpha0 (t : ℝ) : ℝ :=
  1 / (4 * C.a t) * (deriv μ₀ t / μ₀ t) - C.d t / (2 * C.a t)
/-- Unfolding formula for `riccatiAlpha0`. -/
theorem riccatiAlpha0_def (t : ℝ) :
    riccatiAlpha0 C μ₀ t = 1 / (4 * C.a t) * (deriv μ₀ t / μ₀ t) - C.d t / (2 * C.a t) := (rfl)
/-- Auxiliary spatial scaling component `β₀(t) = -w(t) / μ₀(t)`. -/
noncomputable def riccatiBeta0 (t : ℝ) : ℝ := -riccatiW C t / μ₀ t
/-- Unfolding formula for `riccatiBeta0`. -/
theorem riccatiBeta0_def (t : ℝ) : riccatiBeta0 C μ₀ t = -riccatiW C t / μ₀ t := (rfl)
/-- Auxiliary linear-phase component `δ₀(t)`. -/
noncomputable def riccatiDelta0 (t : ℝ) : ℝ := riccatiW C t / μ₀ t * ∫ s in (0 : ℝ)..t,
  ((C.f s - C.d s / C.a s * C.g s) * μ₀ s + C.g s / (2 * C.a s) * deriv μ₀ s) / riccatiW C s
/-- Unfolding formula for `riccatiDelta0`. -/
theorem riccatiDelta0_def (t : ℝ) : riccatiDelta0 C μ₀ t = riccatiW C t / μ₀ t *
    ∫ s in (0 : ℝ)..t, ((C.f s - C.d s / C.a s * C.g s) * μ₀ s +
      C.g s / (2 * C.a s) * deriv μ₀ s) / riccatiW C s := (rfl)
/-- Auxiliary translation component `ε₀(t)`. -/
noncomputable def riccatiEpsilon0 (t : ℝ) : ℝ := -(2 * C.a t * riccatiW C t / deriv μ₀ t) *
  riccatiDelta0 C μ₀ t + 8 * (∫ s in (0 : ℝ)..t, C.a s * charSigma C s * riccatiW C s /
    (deriv μ₀ s) ^ 2 * (μ₀ s * riccatiDelta0 C μ₀ s)) + 2 * ∫ s in (0 : ℝ)..t,
    C.a s * riccatiW C s / deriv μ₀ s * (C.f s - C.d s / C.a s * C.g s)
/-- Unfolding formula for `riccatiEpsilon0`. -/
theorem riccatiEpsilon0_def (t : ℝ) : riccatiEpsilon0 C μ₀ t =
    -(2 * C.a t * riccatiW C t / deriv μ₀ t) * riccatiDelta0 C μ₀ t + 8 * (∫ s in (0 : ℝ)..t,
      C.a s * charSigma C s * riccatiW C s / (deriv μ₀ s) ^ 2 * (μ₀ s * riccatiDelta0 C μ₀ s)) +
      2 * ∫ s in (0 : ℝ)..t, C.a s * riccatiW C s / deriv μ₀ s *
        (C.f s - C.d s / C.a s * C.g s) := (rfl)
/-- Auxiliary time-dependent phase component `κ₀(t)`. -/
noncomputable def riccatiKappa0 (t : ℝ) : ℝ := C.a t * μ₀ t / deriv μ₀ t *
  (riccatiDelta0 C μ₀ t) ^ 2 - 4 * (∫ s in (0 : ℝ)..t, C.a s * charSigma C s / (deriv μ₀ s) ^ 2 *
    (μ₀ s * riccatiDelta0 C μ₀ s) ^ 2) - 2 * ∫ s in (0 : ℝ)..t, C.a s / deriv μ₀ s *
    (μ₀ s * riccatiDelta0 C μ₀ s) * (C.f s - C.d s / C.a s * C.g s)
/-- Unfolding formula for `riccatiKappa0`. -/
theorem riccatiKappa0_def (t : ℝ) : riccatiKappa0 C μ₀ t = C.a t * μ₀ t / deriv μ₀ t *
    (riccatiDelta0 C μ₀ t) ^ 2 - 4 * (∫ s in (0 : ℝ)..t, C.a s * charSigma C s /
      (deriv μ₀ s) ^ 2 * (μ₀ s * riccatiDelta0 C μ₀ s) ^ 2) - 2 * ∫ s in (0 : ℝ)..t,
      C.a s / deriv μ₀ s * (μ₀ s * riccatiDelta0 C μ₀ s) *
        (C.f s - C.d s / C.a s * C.g s) := (rfl)
end AuxMu0
/-- Auxiliary rescaled-time component `γ₀(t)`. -/
noncomputable def riccatiGamma0 (μ₀ μ₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / (2 * μ₁ 0) * (μ₁ t / μ₀ t) + C.d 0 / (2 * C.a 0)
/-- Unfolding formula for `riccatiGamma0`. -/
theorem riccatiGamma0_def (μ₀ μ₁ : ℝ → ℝ) (t : ℝ) :
    riccatiGamma0 C μ₀ μ₁ t = 1 / (2 * μ₁ 0) * (μ₁ t / μ₀ t) + C.d 0 / (2 * C.a 0) := (rfl)
/-- Multiparameter solution `(α, β, γ, δ, ε, κ, μ)` of the one-dimensional Riccati system. -/
noncomputable def riccatiMultiparameter (μ₀ μ₁ : ℝ → ℝ)
    (l₀ μc αc βc γc δc εc κc : ℝ) : SimilarityTransform1D where
  α t := riccatiAlpha0 C μ₀ t - (riccatiBeta0 C μ₀ t) ^ 2 / (4 * (αc + riccatiGamma0 C μ₀ μ₁ t))
  β t := -(βc * riccatiBeta0 C μ₀ t) / (2 * (αc + riccatiGamma0 C μ₀ μ₁ t))
  γ t := l₀ * γc - l₀ * βc ^ 2 / (4 * (αc + riccatiGamma0 C μ₀ μ₁ t))
  δ t := riccatiDelta0 C μ₀ t - riccatiBeta0 C μ₀ t * (δc + riccatiEpsilon0 C μ₀ t) /
    (2 * (αc + riccatiGamma0 C μ₀ μ₁ t))
  ε t := εc - βc * (δc + riccatiEpsilon0 C μ₀ t) / (2 * (αc + riccatiGamma0 C μ₀ μ₁ t))
  κ t := κc + riccatiKappa0 C μ₀ t - (δc + riccatiEpsilon0 C μ₀ t) ^ 2 /
    (4 * (αc + riccatiGamma0 C μ₀ μ₁ t))
  μ t := 2 * μc * μ₀ t * (αc + riccatiGamma0 C μ₀ μ₁ t)
section MultiparameterProjections
variable (μ₀ μ₁ : ℝ → ℝ) (l₀ μc αc βc γc δc εc κc : ℝ)
/-- Evaluation of `(riccatiMultiparameter ...).α`. -/
@[simp] theorem riccatiMultiparameter_alpha (t : ℝ) :
    (riccatiMultiparameter C μ₀ μ₁ l₀ μc αc βc γc δc εc κc).α t = riccatiAlpha0 C μ₀ t -
      (riccatiBeta0 C μ₀ t) ^ 2 / (4 * (αc + riccatiGamma0 C μ₀ μ₁ t)) := (rfl)
/-- Evaluation of `(riccatiMultiparameter ...).β`. -/
@[simp] theorem riccatiMultiparameter_beta (t : ℝ) :
    (riccatiMultiparameter C μ₀ μ₁ l₀ μc αc βc γc δc εc κc).β t =
      -(βc * riccatiBeta0 C μ₀ t) / (2 * (αc + riccatiGamma0 C μ₀ μ₁ t)) := (rfl)
/-- Evaluation of `(riccatiMultiparameter ...).γ`. -/
@[simp] theorem riccatiMultiparameter_gamma (t : ℝ) :
    (riccatiMultiparameter C μ₀ μ₁ l₀ μc αc βc γc δc εc κc).γ t =
      l₀ * γc - l₀ * βc ^ 2 / (4 * (αc + riccatiGamma0 C μ₀ μ₁ t)) := (rfl)
/-- Evaluation of `(riccatiMultiparameter ...).δ`. -/
@[simp] theorem riccatiMultiparameter_delta (t : ℝ) :
    (riccatiMultiparameter C μ₀ μ₁ l₀ μc αc βc γc δc εc κc).δ t = riccatiDelta0 C μ₀ t -
      riccatiBeta0 C μ₀ t * (δc + riccatiEpsilon0 C μ₀ t) /
        (2 * (αc + riccatiGamma0 C μ₀ μ₁ t)) := (rfl)
/-- Evaluation of `(riccatiMultiparameter ...).ε`. -/
@[simp] theorem riccatiMultiparameter_epsilon (t : ℝ) :
    (riccatiMultiparameter C μ₀ μ₁ l₀ μc αc βc γc δc εc κc).ε t =
      εc - βc * (δc + riccatiEpsilon0 C μ₀ t) / (2 * (αc + riccatiGamma0 C μ₀ μ₁ t)) := (rfl)
/-- Evaluation of `(riccatiMultiparameter ...).κ`. -/
@[simp] theorem riccatiMultiparameter_kappa (t : ℝ) :
    (riccatiMultiparameter C μ₀ μ₁ l₀ μc αc βc γc δc εc κc).κ t = κc + riccatiKappa0 C μ₀ t -
      (δc + riccatiEpsilon0 C μ₀ t) ^ 2 / (4 * (αc + riccatiGamma0 C μ₀ μ₁ t)) := (rfl)
/-- Evaluation of `(riccatiMultiparameter ...).μ`. -/
@[simp] theorem riccatiMultiparameter_mu (t : ℝ) :
    (riccatiMultiparameter C μ₀ μ₁ l₀ μc αc βc γc δc εc κc).μ t =
      2 * μc * μ₀ t * (αc + riccatiGamma0 C μ₀ μ₁ t) := (rfl)
/-- Alternative amplitude-weighted formula `β(t) = (β(0) μ(0) / μ(t)) w(t)`. -/
theorem riccatiMultiparameter_beta_eq {t : ℝ} (hμc : μc ≠ 0) (hμ₀ : μ₀ t ≠ 0)
    (hden : αc + riccatiGamma0 C μ₀ μ₁ t ≠ 0) :
    (riccatiMultiparameter C μ₀ μ₁ l₀ μc αc βc γc δc εc κc).β t =
      βc * μc / (riccatiMultiparameter C μ₀ μ₁ l₀ μc αc βc γc δc εc κc).μ t * riccatiW C t := by
  simp only [riccatiMultiparameter_beta, riccatiMultiparameter_mu, riccatiBeta0_def]
  field_simp [hμc, hμ₀, hden]
end MultiparameterProjections
end RiccatiDefs
private lemma hasDerivAt_integral_on_open {I : Set ℝ} (hI : IsOpen I) (hI_conn : IsPreconnected I)
    (h0 : (0 : ℝ) ∈ I) {f : ℝ → ℝ} (hf : ContinuousOn f I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hf.mono (hI_conn.ordConnected.uIcc_subset h0 ht)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter hI t ht) (hf.continuousAt (hI.mem_nhds ht))
private lemma continuousOn_integral_on_open {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    (h0 : (0 : ℝ) ∈ I) {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..u, f s) I := fun _ ht ↦
  (hasDerivAt_integral_on_open hI hIc h0 hf ht).continuousAt.continuousWithinAt
private lemma hasDerivAt_riccatiW {C : VCNLSCoefficients1D} {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) (h0 : 0 ∈ I) (hc : ContinuousOn C.c I) (hd : ContinuousOn C.d I)
    {t : ℝ} (ht : t ∈ I) : HasDerivAt (riccatiW C) (-(C.c t - 2 * C.d t) * riccatiW C t) t := by
  have hcd : ContinuousOn (fun s ↦ C.c s - 2 * C.d s) I := hc.sub (continuousOn_const.mul hd)
  exact (hasDerivAt_integral_on_open hI hIc h0 hcd ht).fun_neg.exp.congr_deriv (mul_comm _ _)
private lemma tendsto_fun_div {f g : ℝ → ℝ} {l : Filter ℝ} {a b : ℝ} (hf : Tendsto f l (𝓝 a))
    (hg : Tendsto g l (𝓝 b)) (hb : b ≠ 0) : Tendsto (fun t ↦ f t / g t) l (𝓝 (a / b)) :=
  (hf.div hg hb).congr (Pi.div_apply f g)
private lemma tendsto_zero_of_continuousAt {f : ℝ → ℝ} {a : ℝ} (hf : ContinuousAt f 0)
    (ha : f 0 = a) : Tendsto f (𝓝[≠] 0) (𝓝 a) := ha ▸ hf.tendsto.mono_left nhdsWithin_le_nhds
private noncomputable def riccatiDenAux (C : VCNLSCoefficients1D) (μ₀ μ₁ : ℝ → ℝ)
    (αc t : ℝ) : ℝ := μ₁ t + 2 * μ₁ 0 * (αc + C.d 0 / (2 * C.a 0)) * μ₀ t
private lemma tendsto_denom_scaling_zero {C : VCNLSCoefficients1D} {μ₀ μ₁ : ℝ → ℝ} {αc : ℝ}
    (ha0 : C.a 0 ≠ 0) (hμ₀_zero : μ₀ 0 = 0) (hμ₀_0 : HasDerivAt μ₀ (2 * C.a 0) 0)
    (hμ₁_cont : ContinuousAt μ₁ 0) (hμ₁_zero : μ₁ 0 ≠ 0) :
    (∀ᶠ t in 𝓝[≠] 0, μ₀ t ≠ 0) ∧ Tendsto (riccatiDenAux C μ₀ μ₁ αc) (𝓝[≠] 0) (𝓝 (μ₁ 0)) ∧
    Tendsto (fun t ↦ 2 * μ₀ t * (αc + riccatiGamma0 C μ₀ μ₁ t)) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun t ↦ (2 * (αc + riccatiGamma0 C μ₀ μ₁ t))⁻¹) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun t ↦ (4 * (αc + riccatiGamma0 C μ₀ μ₁ t))⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  have hμ₀_ne : ∀ᶠ t in 𝓝[≠] 0, μ₀ t ≠ 0 :=
    ((hasDerivAt_iff_tendsto_slope.mp hμ₀_0).eventually_ne (mul_ne_zero (by norm_num) ha0)).mono
      fun t ht hz ↦ ht (by simp [slope_def_field, hμ₀_zero, hz])
  have hM : Tendsto (riccatiDenAux C μ₀ μ₁ αc) (𝓝[≠] 0) (𝓝 (μ₁ 0)) := tendsto_zero_of_continuousAt
    (hμ₁_cont.add (continuousAt_const.mul hμ₀_0.continuousAt)) (by simp [riccatiDenAux, hμ₀_zero])
  have hμG : Tendsto (fun t ↦ 2 * μ₀ t * (αc + riccatiGamma0 C μ₀ μ₁ t)) (𝓝[≠] 0) (𝓝 1) :=
    (div_self hμ₁_zero ▸ hM.div_const (μ₁ 0)).congr' (hμ₀_ne.mono fun t ht ↦ by
      simp only [riccatiDenAux, riccatiGamma0_def]; field_simp [ha0, hμ₁_zero, ht]; ring)
  have hinv2 : Tendsto (fun t ↦ (2 * (αc + riccatiGamma0 C μ₀ μ₁ t))⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    have hi := tendsto_fun_div (tendsto_zero_of_continuousAt hμ₀_0.continuousAt hμ₀_zero) hμG
      one_ne_zero; rw [zero_div] at hi; exact hi.congr' (hμ₀_ne.mono fun t h ↦ by field_simp [h])
  have hinv4 : Tendsto (fun t ↦ (4 * (αc + riccatiGamma0 C μ₀ μ₁ t))⁻¹) (𝓝[≠] 0) (𝓝 0) :=
    (mul_zero (2⁻¹ : ℝ) ▸ hinv2.const_mul 2⁻¹).congr fun t ↦ by rw [← mul_inv]; congr 1; ring
  exact ⟨hμ₀_ne, hM, hμG, hinv2, hinv4⟩
section Wronskian
variable {C : VCNLSCoefficients1D} {μ₀ μ₁ : ℝ → ℝ} {I : Set ℝ}
  (hI : IsOpen I) (hI_conn : IsPreconnected I) (h0 : (0 : ℝ) ∈ I)
  (ha_diff : ∀ s ∈ I, DifferentiableAt ℝ C.a s) (ha_ne : ∀ s ∈ I, C.a s ≠ 0)
  (hc : ContinuousOn C.c I) (hd : ContinuousOn C.d I)
  (hμ₀_diff : ∀ s ∈ I, DifferentiableAt ℝ μ₀ s ∧ DifferentiableAt ℝ (deriv μ₀) s)
  (hμ₁_diff : ∀ s ∈ I, DifferentiableAt ℝ μ₁ s ∧ DifferentiableAt ℝ (deriv μ₁) s)
  (hμ₀_ode : ∀ s ∈ I,
    deriv (deriv μ₀) s - charEta C s * deriv μ₀ s + 4 * charSigma C s * μ₀ s = 0)
  (hμ₁_ode : ∀ s ∈ I,
    deriv (deriv μ₁) s - charEta C s * deriv μ₁ s + 4 * charSigma C s * μ₁ s = 0)
  (hμ₀_zero : μ₀ 0 = 0) (hμ₀'_zero : deriv μ₀ 0 = 2 * C.a 0)
include hI hI_conn h0 ha_diff ha_ne hc hd hμ₀_diff hμ₁_diff hμ₀_ode hμ₁_ode hμ₀_zero hμ₀'_zero
/-- Abel–Wronskian identity `μ₀'(t) μ₁(t) - μ₀(t) μ₁'(t) = 2 μ₁(0) a(t) w(t)^2`. -/
theorem abel_wronskian_characteristic (hμ₁'_zero : deriv μ₁ 0 = 0) {t : ℝ} (ht : t ∈ I) :
    deriv μ₀ t * μ₁ t - μ₀ t * deriv μ₁ t = 2 * μ₁ 0 * C.a t * (riccatiW C t) ^ 2 := by
  let W s := deriv μ₀ s * μ₁ s - μ₀ s * deriv μ₁ s; let Q s := C.a s * (riccatiW C s) ^ 2
  have hQ_ne : ∀ s ∈ I, Q s ≠ 0 := fun s hs ↦
    mul_ne_zero (ha_ne s hs) (pow_ne_zero 2 (riccatiW_ne_zero C s))
  have hF_deriv : ∀ s ∈ I, HasDerivAt (fun s ↦ W s / Q s) 0 s := fun s hs ↦ by
    have hW := ((hμ₀_diff s hs).2.hasDerivAt.fun_mul (hμ₁_diff s hs).1.hasDerivAt).fun_sub
      ((hμ₀_diff s hs).1.hasDerivAt.fun_mul (hμ₁_diff s hs).2.hasDerivAt)
    have hQ := (ha_diff s hs).hasDerivAt.fun_mul
      ((hasDerivAt_riccatiW hI hI_conn h0 hc hd hs).fun_pow 2)
    refine (hW.fun_div hQ (hQ_ne s hs)).congr_deriv ?_; dsimp [W, Q]; rw [div_eq_zero_iff]; left
    have hdd {μ} (h : deriv (deriv μ) s - charEta C s * deriv μ s + 4 * charSigma C s * μ s = 0) :
        deriv (deriv μ) s * C.a s = (deriv C.a s - 2 * C.a s * C.c s + 4 * C.a s * C.d s) *
          deriv μ s - 4 * C.a s * charSigma C s * μ s := by
      have h' := congrArg (· * C.a s) h; rw [charEta_def] at h'; field_simp [ha_ne s hs] at h'
      linarith
    linear_combination μ₁ s * (riccatiW C s) ^ 2 * hdd (hμ₀_ode s hs) -
      μ₀ s * (riccatiW C s) ^ 2 * hdd (hμ₁_ode s hs)
  have hconst := hI.is_const_of_deriv_eq_zero hI_conn
    (fun s hs ↦ (hF_deriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hF_deriv s hs).deriv) ht h0; dsimp [W, Q] at hconst
  rw [hμ₀_zero, hμ₀'_zero, hμ₁'_zero, riccatiW_zero, one_pow, mul_one, mul_zero, sub_zero,
    div_eq_div_iff (hQ_ne t ht) (ha_ne 0 h0)] at hconst
  exact mul_right_cancel₀ (ha_ne 0 h0) (by linear_combination hconst)
/-- Derivative formula `γ₀'(t) = -a(t) β₀(t)^2` deduced from the Abel–Wronskian identity. -/
theorem deriv_riccatiGamma0 (hμ₁0 : μ₁ 0 ≠ 0) (hμ₁'0 : deriv μ₁ 0 = 0) {t : ℝ} (ht : t ∈ I)
    (hμ₀_ne : μ₀ t ≠ 0) : HasDerivAt (riccatiGamma0 C μ₀ μ₁) (-C.a t * (riccatiBeta0 C μ₀ t) ^ 2)
      t ∧ deriv (riccatiGamma0 C μ₀ μ₁) t = -C.a t * (riccatiBeta0 C μ₀ t) ^ 2 := by
  have hd_eq : HasDerivAt (riccatiGamma0 C μ₀ μ₁) (-C.a t * (riccatiBeta0 C μ₀ t) ^ 2) t :=
    ((((hμ₁_diff t ht).1.hasDerivAt.fun_div (hμ₀_diff t ht).1.hasDerivAt hμ₀_ne).const_mul
      (1 / (2 * μ₁ 0))).add_const (C.d 0 / (2 * C.a 0))).congr_deriv (by
      rw [riccatiBeta0_def]; field_simp [hμ₁0, hμ₀_ne]
      linarith [abel_wronskian_characteristic hI hI_conn h0 ha_diff ha_ne hc hd hμ₀_diff hμ₁_diff
        hμ₀_ode hμ₁_ode hμ₀_zero hμ₀'_zero hμ₁'0 ht])
  exact ⟨hd_eq, hd_eq.deriv⟩
/-- Initial-value limit `α(t) → αc` along `𝓝[≠] 0`. -/
theorem tendsto_riccatiMultiparameter_alpha_zero (l₀ μc αc βc γc δc εc κc : ℝ)
    (hμ₁_zero : μ₁ 0 ≠ 0) (hμ₁'_zero : deriv μ₁ 0 = 0) :
    Tendsto (riccatiMultiparameter C μ₀ μ₁ l₀ μc αc βc γc δc εc κc).α (𝓝[≠] 0) (𝓝 αc) := by
  have ha0 := ha_ne 0 h0; set c₀ : ℝ := αc + C.d 0 / (2 * C.a 0) with hc₀_def
  obtain ⟨hμ₀_ne, hM, _, _, _⟩ := tendsto_denom_scaling_zero (C := C) (αc := αc) ha0
    hμ₀_zero (hμ₀'_zero ▸ (hμ₀_diff 0 h0).1.hasDerivAt) (hμ₁_diff 0 h0).1.continuousAt hμ₁_zero
  let M' : ℝ → ℝ := fun t ↦ deriv μ₁ t + 2 * μ₁ 0 * c₀ * deriv μ₀ t
  have hM' : Tendsto M' (𝓝[≠] 0) (𝓝 (2 * μ₁ 0 * c₀ * (2 * C.a 0))) := tendsto_zero_of_continuousAt
    ((hμ₁_diff 0 h0).2.continuousAt.add (continuousAt_const.mul (hμ₀_diff 0 h0).2.continuousAt))
    (by simp [M', hμ₁'_zero, hμ₀'_zero])
  have ha_lim := tendsto_zero_of_continuousAt (ha_diff 0 h0).continuousAt rfl
  have hd_lim := tendsto_zero_of_continuousAt (hd.continuousAt (hI.mem_nhds h0)) rfl
  have hraw := (tendsto_fun_div hM' ((ha_lim.const_mul 4).mul hM)
    (mul_ne_zero (mul_ne_zero (by norm_num) ha0) hμ₁_zero)).sub
    (tendsto_fun_div hd_lim (ha_lim.const_mul 2) (mul_ne_zero (by norm_num) ha0))
  rw [show 2 * μ₁ 0 * c₀ * (2 * C.a 0) / (4 * C.a 0 * μ₁ 0) - C.d 0 / (2 * C.a 0) = αc by
    rw [hc₀_def]; field_simp [ha0, hμ₁_zero]; ring] at hraw; refine hraw.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hI.mem_nhds h0), hμ₀_ne,
    hM.eventually_ne hμ₁_zero] with t htI htμ hMt
  have hW := abel_wronskian_characteristic hI hI_conn h0 ha_diff ha_ne hc hd
    hμ₀_diff hμ₁_diff hμ₀_ode hμ₁_ode hμ₀_zero hμ₀'_zero hμ₁'_zero htI; have hat := ha_ne t htI
  set R := riccatiDenAux C μ₀ μ₁ αc t
  have hDt_eq : 2 * μ₁ 0 * μ₀ t * (αc + riccatiGamma0 C μ₀ μ₁ t) = R := by
    simp only [R, riccatiDenAux, riccatiGamma0_def]; field_simp [ha0, hμ₁_zero, htμ]; ring
  have hDt_ne : αc + riccatiGamma0 C μ₀ μ₁ t ≠ 0 := fun hz ↦ hMt (by rw [← hDt_eq, hz, mul_zero])
  simp only [riccatiMultiparameter_alpha, riccatiAlpha0_def, riccatiBeta0_def]
  rw [show (-riccatiW C t / μ₀ t) ^ 2 / (4 * (αc + riccatiGamma0 C μ₀ μ₁ t)) =
      (deriv μ₀ t * μ₁ t - μ₀ t * deriv μ₁ t) / (4 * C.a t * μ₀ t * R) by
    rw [← hDt_eq]; field_simp [hat, htμ, hμ₁_zero, hDt_ne]; linear_combination -hW]
  simp only [R, riccatiDenAux, M', ← hc₀_def] at hMt ⊢; field_simp [hat, htμ, hMt]; ring
end Wronskian
private noncomputable def delta0Int (C : VCNLSCoefficients1D) (μ₀ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ((C.f s - C.d s / C.a s * C.g s) * μ₀ s + C.g s / (2 * C.a s) * deriv μ₀ s) / riccatiW C s
private noncomputable def eps0Int1 (C : VCNLSCoefficients1D) (μ₀ : ℝ → ℝ) (s : ℝ) : ℝ :=
  C.a s * charSigma C s * riccatiW C s / (deriv μ₀ s) ^ 2 * (μ₀ s * riccatiDelta0 C μ₀ s)
private noncomputable def eps0Int2 (C : VCNLSCoefficients1D) (μ₀ : ℝ → ℝ) (s : ℝ) : ℝ :=
  C.a s * riccatiW C s / deriv μ₀ s * (C.f s - C.d s / C.a s * C.g s)
private noncomputable def kap0Int1 (C : VCNLSCoefficients1D) (μ₀ : ℝ → ℝ) (s : ℝ) : ℝ :=
  C.a s * charSigma C s / (deriv μ₀ s) ^ 2 * (μ₀ s * riccatiDelta0 C μ₀ s) ^ 2
private noncomputable def kap0Int2 (C : VCNLSCoefficients1D) (μ₀ : ℝ → ℝ) (s : ℝ) : ℝ :=
  C.a s / deriv μ₀ s * (μ₀ s * riccatiDelta0 C μ₀ s) * (C.f s - C.d s / C.a s * C.g s)
private lemma tendsto_const_mul_integral_zero {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    (h0 : (0 : ℝ) ∈ I) {f : ℝ → ℝ} (hf : ContinuousOn f I) (c : ℝ) :
    Tendsto (fun t ↦ c * ∫ s in (0 : ℝ)..t, f s) (𝓝[≠] 0) (𝓝 0) := tendsto_zero_of_continuousAt
  (continuousAt_const.mul ((continuousOn_integral_on_open hI hIc h0 hf).continuousAt
    (hI.mem_nhds h0))) (by simp)

/-! ### 4. Full Riccati ODE Verification and Initial-Value Limits (`𝓝[≠] 0`) -/

/-- Exact vanishing `κ₀(0) = 0` when `μ₀(0) = 0`. -/
theorem riccatiKappa0_zero (C : VCNLSCoefficients1D) {μ₀ : ℝ → ℝ} (hμ₀_zero : μ₀ 0 = 0) :
    riccatiKappa0 C μ₀ 0 = 0 := by simp [riccatiKappa0_def, hμ₀_zero]
section BasicLimits
variable {C : VCNLSCoefficients1D} {μ₀ μ₁ : ℝ → ℝ} (l₀ μc αc βc γc δc εc κc : ℝ)
  (ha0 : C.a 0 ≠ 0) (hμ₀_zero : μ₀ 0 = 0) (hμ₀_0 : HasDerivAt μ₀ (2 * C.a 0) 0)
  (hμ₁_cont : ContinuousAt μ₁ 0) (hμ₁_zero : μ₁ 0 ≠ 0)
include ha0 hμ₀_zero hμ₀_0 hμ₁_cont hμ₁_zero
/-- Initial-value limits `μ(t) → μc` and `γ(t) → l₀ * γc` along `𝓝[≠] 0`. -/
theorem tendsto_riccatiMultiparameter_mu_and_gamma_zero :
    Tendsto (riccatiMultiparameter C μ₀ μ₁ l₀ μc αc βc γc δc εc κc).μ (𝓝[≠] 0) (𝓝 μc) ∧
    Tendsto (riccatiMultiparameter C μ₀ μ₁ l₀ μc αc βc γc δc εc κc).γ (𝓝[≠] 0) (𝓝 (l₀ * γc)) := by
  obtain ⟨_, _, hμG, _, hinv4⟩ := tendsto_denom_scaling_zero (C := C) (αc := αc)
    ha0 hμ₀_zero hμ₀_0 hμ₁_cont hμ₁_zero; have h1 := hμG.const_mul μc; rw [mul_one] at h1
  have h2 := (tendsto_const_nhds (x := l₀ * γc)).sub (hinv4.const_mul (l₀ * βc ^ 2))
  rw [mul_zero, sub_zero] at h2; exact ⟨h1.congr fun t ↦ by rw [riccatiMultiparameter_mu]; ring,
    h2.congr fun t ↦ by simp only [riccatiMultiparameter_gamma, div_eq_mul_inv]⟩
/-- Initial-value limit `β(t) → βc` along `𝓝[≠] 0`. -/
theorem tendsto_riccatiMultiparameter_beta_zero {I : Set ℝ} (hI : IsOpen I)
    (hI_conn : IsPreconnected I) (h0 : (0 : ℝ) ∈ I) (hc : ContinuousOn C.c I)
    (hd : ContinuousOn C.d I) :
    Tendsto (riccatiMultiparameter C μ₀ μ₁ l₀ μc αc βc γc δc εc κc).β (𝓝[≠] 0) (𝓝 βc) := by
  obtain ⟨hμ₀_ne, _, hμG, _, _⟩ := tendsto_denom_scaling_zero (C := C) (αc := αc)
    ha0 hμ₀_zero hμ₀_0 hμ₁_cont hμ₁_zero; have hw_lim := tendsto_zero_of_continuousAt
    (hasDerivAt_riccatiW hI hI_conn h0 hc hd h0).continuousAt (riccatiW_zero C)
  have h := tendsto_fun_div (hw_lim.const_mul βc) hμG one_ne_zero; rw [mul_one, div_one] at h
  exact h.congr' (hμ₀_ne.mono fun t ht ↦ by
    simp only [riccatiMultiparameter_beta, riccatiBeta0_def]; field_simp [ht])
end BasicLimits
section IntervalRegularity
variable {C : VCNLSCoefficients1D} {μ₀ μ₁ : ℝ → ℝ} {I : Set ℝ}
  (hI : IsOpen I) (hI_conn : IsPreconnected I) (h0 : (0 : ℝ) ∈ I)
include hI hI_conn h0
private lemma continuousOn_delta0Int (ha : ContinuousOn C.a I) (ha_ne : ∀ s ∈ I, C.a s ≠ 0)
    (hc : ContinuousOn C.c I) (hd : ContinuousOn C.d I) (hf : ContinuousOn C.f I)
    (hg : ContinuousOn C.g I) (hμ₀_diff : ∀ s ∈ I, DifferentiableAt ℝ μ₀ s)
    (hμ₀'_cont : ContinuousOn (deriv μ₀) I) : ContinuousOn (delta0Int C μ₀) I :=
  have hμ₀_c : ContinuousOn μ₀ I := fun s hs ↦ (hμ₀_diff s hs).continuousAt.continuousWithinAt
  have hw_c : ContinuousOn (riccatiW C) I := fun s hs ↦
    (hasDerivAt_riccatiW hI hI_conn h0 hc hd hs).continuousAt.continuousWithinAt
  (((hf.sub ((hd.div ha ha_ne).mul hg)).mul hμ₀_c).add ((hg.div (continuousOn_const.mul ha)
    fun s hs ↦ mul_ne_zero (by norm_num) (ha_ne s hs)).mul hμ₀'_cont)).div hw_c
    fun s _ ↦ riccatiW_ne_zero C s
/-- Initial-value limit `δ₀(t) → g(0) / (2 a(0))` along `𝓝[≠] 0`. -/
theorem tendsto_riccatiDelta0_zero (ha : ContinuousOn C.a I) (ha_ne : ∀ s ∈ I, C.a s ≠ 0)
    (hc : ContinuousOn C.c I) (hd : ContinuousOn C.d I) (hf : ContinuousOn C.f I)
    (hg : ContinuousOn C.g I) (hμ₀_diff : ∀ s ∈ I, DifferentiableAt ℝ μ₀ s)
    (hμ₀'_cont : ContinuousOn (deriv μ₀) I) (hμ₀_zero : μ₀ 0 = 0)
    (hμ₀'_zero : deriv μ₀ 0 = 2 * C.a 0) :
    Tendsto (riccatiDelta0 C μ₀) (𝓝[≠] 0) (𝓝 (C.g 0 / (2 * C.a 0))) := by
  have hfδ_c := continuousOn_delta0Int hI hI_conn h0 ha ha_ne hc hd hf hg hμ₀_diff hμ₀'_cont
  have ha0 := ha_ne 0 h0; have ha0_ne : 2 * C.a 0 ≠ 0 := mul_ne_zero (by norm_num) ha0
  have hIδ_0 : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, delta0Int C μ₀ s) (C.g 0) 0 :=
    (hasDerivAt_integral_on_open hI hI_conn h0 hfδ_c h0).congr_deriv
      (by simp only [delta0Int, hμ₀_zero, hμ₀'_zero, riccatiW_zero]; field_simp [ha0]; ring)
  have hsl_I := hasDerivAt_iff_tendsto_slope.mp hIδ_0
  have hsl_μ := hasDerivAt_iff_tendsto_slope.mp (hμ₀'_zero ▸ (hμ₀_diff 0 h0).hasDerivAt)
  have hw_lim := tendsto_zero_of_continuousAt
    (hasDerivAt_riccatiW hI hI_conn h0 hc hd h0).continuousAt (riccatiW_zero C)
  have hlim := tendsto_fun_div (hw_lim.mul hsl_I) hsl_μ ha0_ne; rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hsl_μ.eventually_ne ha0_ne] with t ht hμt_sl
  have ht0 : t ≠ 0 := ht; simp only [slope_def_field, sub_zero, hμ₀_zero,
    intervalIntegral.integral_same] at hμt_sl ⊢
  have hμt : μ₀ t ≠ 0 := fun hz ↦ hμt_sl (by simp [hz]); rw [riccatiDelta0_def]
  set Iδ := ∫ s in (0 : ℝ)..t, delta0Int C μ₀ s
  change _ = riccatiW C t / μ₀ t * Iδ; field_simp [ht0, hμt]
section SmoothCoeffs
variable (ha : ContDiffOn ℝ 1 C.a I) (ha_ne : ∀ s ∈ I, C.a s ≠ 0)
  (hb : ContinuousOn C.b I) (hc : ContinuousOn C.c I) (hd : ContDiffOn ℝ 1 C.d I)
  (hf : ContinuousOn C.f I) (hg : ContinuousOn C.g I)
include ha ha_ne hb hc hd hf hg
private lemma riccati_integrands_continuousOn (hμ₀_diff : ∀ s ∈ I, DifferentiableAt ℝ μ₀ s)
    (hμ₀'_cont : ContinuousOn (deriv μ₀) I) (hμ₀'_ne : ∀ s ∈ I, deriv μ₀ s ≠ 0)
    (hμ₀_zero : μ₀ 0 = 0) : ContinuousOn (delta0Int C μ₀) I ∧ ContinuousOn (eps0Int1 C μ₀) I ∧
    ContinuousOn (eps0Int2 C μ₀) I ∧ ContinuousOn (kap0Int1 C μ₀) I ∧
    ContinuousOn (kap0Int2 C μ₀) I := by
  have ha_c := ha.continuousOn; have hd_c := hd.continuousOn
  have hw_c : ContinuousOn (riccatiW C) I := fun s hs ↦
    (hasDerivAt_riccatiW hI hI_conn h0 hc hd_c hs).continuousAt.continuousWithinAt
  have hσ_c : ContinuousOn (charSigma C) I := (((ha_c.mul hb).sub (hc.mul hd_c)).add
    (hd_c.pow 2)).add (((hd_c.mul ((ha.continuousOn_deriv_of_isOpen hI le_rfl).div ha_c
      ha_ne)).sub (hd.continuousOn_deriv_of_isOpen hI le_rfl)).div_const 2)
  have hfg_c := hf.sub ((hd_c.div ha_c ha_ne).mul hg)
  have hfδ_c := continuousOn_delta0Int hI hI_conn h0 ha_c ha_ne hc hd_c hf hg hμ₀_diff hμ₀'_cont
  have hKδ_c : ContinuousOn (fun s ↦ μ₀ s * riccatiDelta0 C μ₀ s) I :=
    (hw_c.mul (continuousOn_integral_on_open hI hI_conn h0 hfδ_c)).congr fun s hs ↦ by
      rcases eq_or_ne s 0 with rfl | hs0; · simp [hμ₀_zero]
      have hrolle : ∀ {a b}, a < b → Icc a b ⊆ I → μ₀ a = μ₀ b → False := fun hab hsub heq ↦ by
        obtain ⟨c, hc0, hcd⟩ := exists_deriv_eq_zero hab
          (fun x hx ↦ (hμ₀_diff x (hsub hx)).continuousAt.continuousWithinAt) heq
        exact hμ₀'_ne c (hsub (Ioo_subset_Icc_self hc0)) hcd
      have hne : μ₀ s ≠ 0 := fun hsz ↦ (lt_or_gt_of_ne hs0).elim
        (fun hlt ↦ hrolle hlt (hI_conn.ordConnected.out hs h0) (hsz.trans hμ₀_zero.symm))
        (fun hgt ↦ hrolle hgt (hI_conn.ordConnected.out h0 hs) (hμ₀_zero.trans hsz.symm))
      rw [riccatiDelta0_def, ← mul_assoc, mul_div_cancel₀ _ hne]; rfl
  have hμ₀'2_ne : ∀ s ∈ I, (deriv μ₀ s) ^ 2 ≠ 0 := fun s hs ↦ pow_ne_zero 2 (hμ₀'_ne s hs)
  exact ⟨hfδ_c, (((ha_c.mul hσ_c).mul hw_c).div (hμ₀'_cont.pow 2) hμ₀'2_ne).mul hKδ_c,
    ((ha_c.mul hw_c).div hμ₀'_cont hμ₀'_ne).mul hfg_c,
    ((ha_c.mul hσ_c).div (hμ₀'_cont.pow 2) hμ₀'2_ne).mul (hKδ_c.pow 2),
    ((ha_c.div hμ₀'_cont hμ₀'_ne).mul hKδ_c).mul hfg_c⟩
/-- The multiparameter transformation `riccatiMultiparameter` solves `IsRiccatiSolution1D` at
every `t ∈ I` where `μ₀(t) ≠ 0` and `α(0) + γ₀(t) ≠ 0`. -/
theorem isRiccatiSolution1D_riccatiMultiparameter (l₀ μc αc βc γc δc εc κc : ℝ)
    (hμ₀_diff : ∀ s ∈ I, DifferentiableAt ℝ μ₀ s ∧ DifferentiableAt ℝ (deriv μ₀) s)
    (hμ₁_diff : ∀ s ∈ I, DifferentiableAt ℝ μ₁ s ∧ DifferentiableAt ℝ (deriv μ₁) s)
    (hμ₀_ode : ∀ s ∈ I,
      deriv (deriv μ₀) s - charEta C s * deriv μ₀ s + 4 * charSigma C s * μ₀ s = 0)
    (hμ₁_ode : ∀ s ∈ I,
      deriv (deriv μ₁) s - charEta C s * deriv μ₁ s + 4 * charSigma C s * μ₁ s = 0)
    (hμ₀_zero : μ₀ 0 = 0) (hμ₀'_zero : deriv μ₀ 0 = 2 * C.a 0)
    (hμ₁_zero : μ₁ 0 ≠ 0) (hμ₁'_zero : deriv μ₁ 0 = 0) (hμ₀'_ne : ∀ s ∈ I, deriv μ₀ s ≠ 0)
    {t : ℝ} (ht : t ∈ I) (hμ₀_t : μ₀ t ≠ 0) (hden : αc + riccatiGamma0 C μ₀ μ₁ t ≠ 0) :
    IsRiccatiSolution1D C (riccatiMultiparameter C μ₀ μ₁ l₀ μc αc βc γc δc εc κc) l₀ t := by
  have ha_diff s (hs : s ∈ I) := (ha.contDiffAt (hI.mem_nhds hs)).differentiableAt one_ne_zero
  have hd_diff s (hs : s ∈ I) := (hd.contDiffAt (hI.mem_nhds hs)).differentiableAt one_ne_zero
  obtain ⟨hfδ_c, hfε1_c, hfε2_c, hfκ1_c, hfκ2_c⟩ := riccati_integrands_continuousOn hI hI_conn h0
    ha ha_ne hb hc hd hf hg (fun s hs ↦ (hμ₀_diff s hs).1)
    (fun s hs ↦ (hμ₀_diff s hs).2.continuousAt.continuousWithinAt) hμ₀'_ne hμ₀_zero
  have hat := ha_ne t ht; have hμ₀'_t := hμ₀'_ne t ht
  have hα₀_all := riccati_alpha_eq_characteristic_div hat hμ₀_t (ha_diff t ht) (hd_diff t ht)
    (hμ₀_diff t ht).1 (hμ₀_diff t ht).2 (Filter.EventuallyEq.rfl : riccatiAlpha0 C μ₀ =ᶠ[𝓝 t] _)
  have hα₀_ode : deriv (riccatiAlpha0 C μ₀) t =
      -(C.b t + 2 * C.c t * riccatiAlpha0 C μ₀ t + 4 * C.a t * (riccatiAlpha0 C μ₀ t) ^ 2) := by
    have h := hα₀_all.2; rw [hμ₀_ode t ht, zero_div] at h; linarith
  have hw_t := hasDerivAt_riccatiW hI hI_conn h0 hc hd.continuousOn ht
  let intH := fun {f} (hfc : ContinuousOn f I) ↦ hasDerivAt_integral_on_open hI hI_conn h0 hfc ht
  have hβ₀_hd : HasDerivAt (riccatiBeta0 C μ₀)
      (-(C.c t + 4 * C.a t * riccatiAlpha0 C μ₀ t) * riccatiBeta0 C μ₀ t) t :=
    (hw_t.fun_neg.fun_div (hμ₀_diff t ht).1.hasDerivAt hμ₀_t).congr_deriv
      (by rw [riccatiAlpha0_def, riccatiBeta0_def]; field_simp [hat, hμ₀_t]; ring)
  have hγ₀_hd := (deriv_riccatiGamma0 hI hI_conn h0 ha_diff ha_ne hc hd.continuousOn
    hμ₀_diff hμ₁_diff hμ₀_ode hμ₁_ode hμ₀_zero hμ₀'_zero hμ₁_zero hμ₁'_zero ht hμ₀_t).1
  have hδ₀_hd : HasDerivAt (riccatiDelta0 C μ₀)
      (-(C.c t + 4 * C.a t * riccatiAlpha0 C μ₀ t) * riccatiDelta0 C μ₀ t +
        C.f t + 2 * riccatiAlpha0 C μ₀ t * C.g t) t := by
    have h1 := hasDerivAt_congr_fun (fun s ↦ riccatiW C s / μ₀ s) hβ₀_hd.fun_neg
      fun s ↦ by rw [riccatiBeta0_def]; ring
    exact (h1.fun_mul (intH hfδ_c)).congr_deriv (by
      rw [riccatiDelta0_def, riccatiAlpha0_def, riccatiBeta0_def]
      change _ * (∫ s in (0 : ℝ)..t, delta0Int C μ₀ s) + _ =
        _ * (_ * ∫ s in (0 : ℝ)..t, delta0Int C μ₀ s) + _ + _
      generalize (∫ s in (0 : ℝ)..t, delta0Int C μ₀ s) = Iδ
      dsimp only [delta0Int]; field_simp [hat, hμ₀_t, riccatiW_ne_zero C t]; ring)
  have hddμ₀_t : deriv (deriv μ₀) t = charEta C t * deriv μ₀ t - 4 * charSigma C t * μ₀ t := by
    linarith [hμ₀_ode t ht]
  have hε₀_hd : HasDerivAt (riccatiEpsilon0 C μ₀)
      ((C.g t - 2 * C.a t * riccatiDelta0 C μ₀ t) * riccatiBeta0 C μ₀ t) t :=
    (((((((ha_diff t ht).hasDerivAt.const_mul 2).fun_mul hw_t).fun_div
      (hμ₀_diff t ht).2.hasDerivAt hμ₀'_t).fun_neg.fun_mul hδ₀_hd).fun_add
      ((intH hfε1_c).const_mul 8)).fun_add ((intH hfε2_c).const_mul 2)).congr_deriv (by
        rw [hddμ₀_t, charEta_def, riccatiAlpha0_def, riccatiBeta0_def, eps0Int1, eps0Int2]
        field_simp [hat, hμ₀_t, hμ₀'_t]; ring)
  have hκ₀_hd : HasDerivAt (riccatiKappa0 C μ₀)
      (C.g t * riccatiDelta0 C μ₀ t - C.a t * (riccatiDelta0 C μ₀ t) ^ 2) t :=
    ((((((ha_diff t ht).hasDerivAt.fun_mul (hμ₀_diff t ht).1.hasDerivAt).fun_div
      (hμ₀_diff t ht).2.hasDerivAt hμ₀'_t).fun_mul (hδ₀_hd.fun_pow 2)).fun_sub
      ((intH hfκ1_c).const_mul 4)).fun_sub ((intH hfκ2_c).const_mul 2)).congr_deriv (by
        rw [hddμ₀_t, charEta_def, riccatiAlpha0_def, kap0Int1, kap0Int2]
        field_simp [hat, hμ₀_t, hμ₀'_t]; ring)
  have hD_hd := hγ₀_hd.const_add αc; have hE_hd := hε₀_hd.const_add δc
  have h4D_hd := hD_hd.const_mul 4; have h2D_hd := hD_hd.const_mul 2
  have h4D_ne : 4 * (αc + riccatiGamma0 C μ₀ μ₁ t) ≠ 0 := mul_ne_zero (by norm_num) hden
  have h2D_ne : 2 * (αc + riccatiGamma0 C μ₀ μ₁ t) ≠ 0 := mul_ne_zero (by norm_num) hden
  set P := riccatiMultiparameter C μ₀ μ₁ l₀ μc αc βc γc δc εc κc
  let hdc (c : ℝ) := hasDerivAt_const t c
  have hPα := hasDerivAt_eq P.α
    (hα₀_all.1.hasDerivAt.fun_sub ((hβ₀_hd.fun_pow 2).fun_div h4D_hd h4D_ne))
  have hPβ := hasDerivAt_eq P.β (((hβ₀_hd.const_mul βc).fun_neg).fun_div h2D_hd h2D_ne)
  have hPγ := hasDerivAt_eq P.γ ((hdc (l₀ * γc)).fun_sub ((hdc _).fun_div h4D_hd h4D_ne))
  have hPδ := hasDerivAt_eq P.δ (hδ₀_hd.fun_sub ((hβ₀_hd.fun_mul hE_hd).fun_div h2D_hd h2D_ne))
  have hPε := hasDerivAt_eq P.ε ((hdc εc).fun_sub ((hE_hd.const_mul βc).fun_div h2D_hd h2D_ne))
  have hPκ := hasDerivAt_eq P.κ
    (((hdc κc).fun_add hκ₀_hd).fun_sub ((hE_hd.fun_pow 2).fun_div h4D_hd h4D_ne))
  have hPμ := hasDerivAt_eq P.μ
    (((hμ₀_diff t ht).1.hasDerivAt.const_mul (2 * μc)).fun_mul hD_hd)
  have hμ₀'_eq : deriv μ₀ t = (4 * C.a t * riccatiAlpha0 C μ₀ t + 2 * C.d t) * μ₀ t := by
    rw [riccatiAlpha0_def]; field_simp [hat, hμ₀_t]; ring
  refine (isRiccatiSolution1D_iff ..).mpr ⟨hPα.differentiableAt, hPβ.differentiableAt,
    hPγ.differentiableAt, hPδ.differentiableAt, hPε.differentiableAt, hPκ.differentiableAt,
    hPμ.differentiableAt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · (try rw [hPα.deriv, hα₀_ode]); (try rw [hPβ.deriv]); try rw [hPγ.deriv]
    (try rw [hPδ.deriv]); (try rw [hPε.deriv]); (try rw [hPκ.deriv]); try rw [hPμ.deriv, hμ₀'_eq]
    dsimp only [P, riccatiMultiparameter]; field_simp [hden]; ring
variable (hμ₀_diff : ∀ s ∈ I, DifferentiableAt ℝ μ₀ s)
  (hμ₀'_cont : ContinuousOn (deriv μ₀) I) (hμ₀'_ne : ∀ s ∈ I, deriv μ₀ s ≠ 0)
  (hμ₀_zero : μ₀ 0 = 0) (hμ₀'_zero : deriv μ₀ 0 = 2 * C.a 0)
include hμ₀_diff hμ₀'_cont hμ₀'_ne hμ₀_zero hμ₀'_zero
/-- Initial-value limits `ε₀(t) → -g(0) / (2 a(0))` and `κ₀(t) → 0` along `𝓝[≠] 0`. -/
theorem tendsto_riccatiEpsilon0_and_kappa0_zero :
    Tendsto (riccatiEpsilon0 C μ₀) (𝓝[≠] 0) (𝓝 (-C.g 0 / (2 * C.a 0))) ∧
    Tendsto (riccatiKappa0 C μ₀) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨_, hfε1_c, hfε2_c, hfκ1_c, hfκ2_c⟩ := riccati_integrands_continuousOn hI hI_conn h0
    ha ha_ne hb hc hd hf hg hμ₀_diff hμ₀'_cont hμ₀'_ne hμ₀_zero
  have hδ0 := tendsto_riccatiDelta0_zero hI hI_conn h0 ha.continuousOn ha_ne hc hd.continuousOn
    hf hg hμ₀_diff hμ₀'_cont hμ₀_zero hμ₀'_zero
  have ha0c := ha.continuousOn.continuousAt (hI.mem_nhds h0)
  have hμ'0c := hμ₀'_cont.continuousAt (hI.mem_nhds h0)
  let int0 := fun {f} (hfc : ContinuousOn f I) ↦ tendsto_const_mul_integral_zero hI hI_conn h0 hfc
  have hprefε : Tendsto (fun t ↦ -(2 * C.a t * riccatiW C t / deriv μ₀ t)) (𝓝[≠] 0) (𝓝 (-1)) :=
    tendsto_zero_of_continuousAt ((((continuousAt_const.mul ha0c).mul
      (hasDerivAt_riccatiW hI hI_conn h0 hc hd.continuousOn h0).continuousAt).div hμ'0c
      (hμ₀'_ne 0 h0)).neg) (by
        rw [riccatiW_zero, hμ₀'_zero, mul_one, div_self (mul_ne_zero (by norm_num) (ha_ne 0 h0))])
  have hprefκ : Tendsto (fun t ↦ C.a t * μ₀ t / deriv μ₀ t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_zero_of_continuousAt ((ha0c.mul (hμ₀_diff 0 h0).continuousAt).div hμ'0c
      (hμ₀'_ne 0 h0)) (by simp [hμ₀_zero])
  have hε := ((hprefε.mul hδ0).add (int0 hfε1_c 8)).add (int0 hfε2_c 2)
  have hκ := ((hprefκ.mul (hδ0.pow 2)).sub (int0 hfκ1_c 4)).sub (int0 hfκ2_c 2)
  rw [show -1 * (C.g 0 / (2 * C.a 0)) + 0 + 0 = -C.g 0 / (2 * C.a 0) by ring] at hε
  rw [show 0 * (C.g 0 / (2 * C.a 0)) ^ 2 - 0 - 0 = (0 : ℝ) by ring] at hκ
  exact ⟨hε.congr fun t ↦ (riccatiEpsilon0_def C μ₀ t).symm,
    hκ.congr fun t ↦ (riccatiKappa0_def C μ₀ t).symm⟩
/-- Initial-value limits `δ(t) → δc`, `ε(t) → εc`, and `κ(t) → κc` along `𝓝[≠] 0`. -/
theorem tendsto_riccatiMultiparameter_delta_epsilon_kappa_zero (l₀ μc αc βc γc δc εc κc : ℝ)
    (hμ₁_cont : ContinuousAt μ₁ 0) (hμ₁_zero : μ₁ 0 ≠ 0) :
    Tendsto (riccatiMultiparameter C μ₀ μ₁ l₀ μc αc βc γc δc εc κc).δ (𝓝[≠] 0) (𝓝 δc) ∧
    Tendsto (riccatiMultiparameter C μ₀ μ₁ l₀ μc αc βc γc δc εc κc).ε (𝓝[≠] 0) (𝓝 εc) ∧
    Tendsto (riccatiMultiparameter C μ₀ μ₁ l₀ μc αc βc γc δc εc κc).κ (𝓝[≠] 0) (𝓝 κc) := by
  obtain ⟨hμ₀_ne, _, hμG, hinv2, hinv4⟩ := tendsto_denom_scaling_zero (C := C) (αc := αc)
    (ha_ne 0 h0) hμ₀_zero (hμ₀'_zero ▸ (hμ₀_diff 0 h0).hasDerivAt) hμ₁_cont hμ₁_zero
  obtain ⟨hε0, hκ0⟩ := tendsto_riccatiEpsilon0_and_kappa0_zero hI hI_conn h0 ha ha_ne hb hc hd
    hf hg hμ₀_diff hμ₀'_cont hμ₀'_ne hμ₀_zero hμ₀'_zero
  have hδ0 := tendsto_riccatiDelta0_zero hI hI_conn h0 ha.continuousOn ha_ne hc hd.continuousOn
    hf hg hμ₀_diff hμ₀'_cont hμ₀_zero hμ₀'_zero
  have hw_lim := tendsto_zero_of_continuousAt
    (hasDerivAt_riccatiW hI hI_conn h0 hc hd.continuousOn h0).continuousAt (riccatiW_zero C)
  have hδ := hδ0.add ((tendsto_fun_div hw_lim hμG one_ne_zero).mul (hε0.const_add δc))
  have hε := (tendsto_const_nhds (x := εc)).sub (((hε0.const_add δc).const_mul βc).mul hinv2)
  have hκ := ((tendsto_const_nhds (x := κc)).add hκ0).sub (((hε0.const_add δc).pow 2).mul hinv4)
  rw [show C.g 0 / (2 * C.a 0) + 1 / 1 * (δc + -C.g 0 / (2 * C.a 0)) = δc by ring] at hδ
  rw [mul_zero, sub_zero] at hε; rw [add_zero, mul_zero, sub_zero] at hκ
  exact ⟨hδ.congr' (hμ₀_ne.mono fun t ht ↦ by
      simp only [riccatiMultiparameter_delta, riccatiBeta0_def]; field_simp [ht]; ring),
    hε.congr fun t ↦ by simp only [riccatiMultiparameter_epsilon, div_eq_mul_inv],
    hκ.congr fun t ↦ by simp only [riccatiMultiparameter_kappa, div_eq_mul_inv]⟩
end SmoothCoeffs
end IntervalRegularity
end Papers.arxiv_2310_14440
