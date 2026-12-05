module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ghattassi, Nader Masmoudi, Eliot
   Pacherie, "Stability Analysis of a Non-Separable Mean-Field Games for Pedestrian Flow in
   Large Corridors", arXiv:2310.06449, https://arxiv.org/abs/2310.06449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06449.InviscidSplitWeight
public import Papers.arxiv_2310_06449.PhysicalSplitDecay

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Nonlinear Inviscid Stability on $\mathbb{R}^2 \times [0, T]$ (Theorem 1.2)

Complete proof of Theorem 1.2 (`\label{thmStab}` / `\label{aiaiaia}`, `PaperStabGMP.tex:322-340`),
lifting corollary to `IsGHSystemSol`, and explicit non-zero smooth Gaussian initial/terminal data
witnesses under standard Lean axioms (`arXiv:2310.06449v1`, Sections 1.2.2 and 3).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_06449

open Complex Filter FourierTransform Laplacian Matrix MeasureTheory Metric Real Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace NNReal Real
  Topology

private lemma fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma abs_c_le (ξ : Plane) (j : Fin 2) : |ξ j| ≤ ‖ξ‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
private lemma ppos (ξ : Plane) (k : ℕ) : 0 < (1 + ‖ξ‖) ^ k :=
  pow_pos (by linarith [norm_nonneg ξ]) k
private lemma norm_gmul (ξ : Plane) (z : ℂ) :
    ‖WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) * z)‖ = ‖ξ‖ * ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, plane_norm_sq]; ring

/-! ### Explicit smooth non-zero Gaussian perturbation data -/

/-- Smooth radial Gaussian perturbation $g_\delta(x) = \delta e^{-\|x\|^2}$ on $\mathbb{R}^2$. -/
def gaussianPerturb (δ : ℝ) (x : Plane) : ℝ := δ * Real.exp (-‖x‖ ^ 2)

@[simp] theorem gaussianPerturb_apply (δ : ℝ) (x : Plane) :
    gaussianPerturb δ x = δ * Real.exp (-‖x‖ ^ 2) := by rfl

theorem gaussianPerturb_zero_pt (δ : ℝ) : gaussianPerturb δ 0 = δ := by
  simp [gaussianPerturb]

theorem gaussianPerturb_ne_zero {δ : ℝ} (hδ : δ ≠ 0) : gaussianPerturb δ ≠ 0 := by
  intro h; exact hδ ((gaussianPerturb_zero_pt δ).symm.trans (congr_fun h 0))

theorem contDiff_gaussianPerturb (δ : ℝ) : ContDiff ℝ ∞ (gaussianPerturb δ) := by
  have heq : gaussianPerturb δ = fun x : Plane ↦
      δ * Real.exp (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x ^ 2 +
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x ^ 2)) := by
    ext x; rw [gaussianPerturb_apply, plane_norm_sq]; rfl
  rw [heq]; fun_prop

theorem integrable_gaussianPerturb (δ : ℝ) : Integrable (gaussianPerturb δ) volume := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := Plane) (b := 1) (by simp : (0 : ℝ) < (1 : ℂ).re) 0 0
  have hre : Integrable (fun x : Plane ↦ Real.exp (-‖x‖ ^ 2)) volume := by
    refine (Complex.reCLM.integrable_comp hc).congr (Eventually.of_forall fun x ↦ ?_)
    have hex : (-1 : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * ⟪(0 : Plane), x⟫_ℝ =
        ((-‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    change (cexp (-1 * (‖x‖ : ℂ) ^ 2 + 0 * ⟪(0 : Plane), x⟫_ℝ)).re = Real.exp (-‖x‖ ^ 2)
    rw [hex, ← Complex.ofReal_exp, Complex.ofReal_re]
  exact (hre.const_mul δ).congr (Eventually.of_forall fun x ↦ (gaussianPerturb_apply δ x).symm)

theorem integrable_fderiv_gaussianPerturb (δ : ℝ) :
    Integrable (fderiv ℝ (gaussianPerturb δ)) volume := by
  let P0 : Plane →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let P1 : Plane →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hfd (x : Plane) : HasFDerivAt (gaussianPerturb δ)
      ((δ * Real.exp (-‖x‖ ^ 2)) •
        -((P0 x • P0 + P0 x • P0) + (P1 x • P1 + P1 x • P1))) x := by
    have hq : HasFDerivAt (fun y : Plane ↦ P0 y * P0 y + P1 y * P1 y)
        ((P0 x • P0 + P0 x • P0) + (P1 x • P1 + P1 x • P1)) x :=
      (P0.hasFDerivAt.mul P0.hasFDerivAt).add (P1.hasFDerivAt.mul P1.hasFDerivAt)
    have h1 := hq.neg.exp.const_mul δ
    have hfun : gaussianPerturb δ =
        fun y : Plane ↦ δ * Real.exp ((-fun z : Plane ↦ P0 z * P0 z + P1 z * P1 z) y) := by
      ext y; rw [gaussianPerturb_apply, plane_norm_sq]; dsimp [P0, P1]; ring_nf
    have hx : -(P0 x * P0 x + P1 x * P1 x) = -‖x‖ ^ 2 := by
      rw [plane_norm_sq]; dsimp [P0, P1]; ring
    rw [hfun]
    convert h1 using 1
    ext v
    simp [hx, mul_assoc]
  have hf_eq : fderiv ℝ (gaussianPerturb δ) = fun x : Plane ↦
      (δ * Real.exp (-‖x‖ ^ 2)) •
        -((P0 x • P0 + P0 x • P0) + (P1 x • P1 + P1 x • P1)) :=
    funext fun x ↦ (hfd x).fderiv
  have hc_half := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := Plane) (b := (1 / 2 : ℂ)) (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re) 0 0
  have hre_half : Integrable (fun x : Plane ↦ Real.exp (-(1 / 2) * ‖x‖ ^ 2)) volume := by
    refine (Complex.reCLM.integrable_comp hc_half).congr (Eventually.of_forall fun x ↦ ?_)
    have hex : (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * ⟪(0 : Plane), x⟫_ℝ) =
        ((-(1 / 2) * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    change (cexp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * ⟪(0 : Plane), x⟫_ℝ)).re =
      Real.exp (-(1 / 2) * ‖x‖ ^ 2)
    rw [hex, ← Complex.ofReal_exp, Complex.ofReal_re]
  let C_op : ℝ := max ‖P0‖ ‖P1‖
  have hC_op : 0 ≤ C_op := le_trans (norm_nonneg P0) (le_max_left _ _)
  have hcont : Continuous (fderiv ℝ (gaussianPerturb δ)) := by
    rw [hf_eq]; fun_prop
  refine (hre_half.const_mul (16 * |δ| * C_op)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [hf_eq, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), norm_neg]
  have hop : ‖(P0 x • P0 + P0 x • P0) + (P1 x • P1 + P1 x • P1)‖ ≤
      4 * C_op * (1 + ‖x‖) := by
    have h0 : ‖P0 x • P0 + P0 x • P0‖ ≤ 2 * |x 0| * C_op := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have hx0 : |P0 x| * ‖P0‖ ≤ |x 0| * C_op :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
      linarith
    have h1 : ‖P1 x • P1 + P1 x • P1‖ ≤ 2 * |x 1| * C_op := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have hx1 : |P1 x| * ‖P1‖ ≤ |x 1| * C_op :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
      linarith
    have hc0 := abs_c_le x 0; have hc1 := abs_c_le x 1
    calc ‖(P0 x • P0 + P0 x • P0) + (P1 x • P1 + P1 x • P1)‖
        ≤ 2 * |x 0| * C_op + 2 * |x 1| * C_op := (norm_add_le _ _).trans (add_le_add h0 h1)
      _ = 2 * C_op * (|x 0| + |x 1|) := by ring
      _ ≤ 2 * C_op * (2 * (1 + ‖x‖)) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg zero_le_two hC_op)
      _ = 4 * C_op * (1 + ‖x‖) := by ring
  have hexp_dom : (1 + ‖x‖) * Real.exp (-‖x‖ ^ 2) ≤
      4 * Real.exp (-(1 / 2) * ‖x‖ ^ 2) := by
    have h1 : 1 + ‖x‖ ≤ 4 * (1 + (1 / 2) * ‖x‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
    have h2 : 1 + (1 / 2) * ‖x‖ ^ 2 ≤ Real.exp ((1 / 2) * ‖x‖ ^ 2) :=
      by linarith [Real.add_one_le_exp ((1 / 2) * ‖x‖ ^ 2)]
    calc (1 + ‖x‖) * Real.exp (-‖x‖ ^ 2)
        ≤ (4 * Real.exp ((1 / 2) * ‖x‖ ^ 2)) * Real.exp (-‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
            (Real.exp_pos _).le
      _ = 4 * (Real.exp ((1 / 2) * ‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2)) := by ring
      _ = 4 * Real.exp (-(1 / 2) * ‖x‖ ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
  calc |δ| * Real.exp (-‖x‖ ^ 2) * ‖(P0 x • P0 + P0 x • P0) + (P1 x • P1 + P1 x • P1)‖
      ≤ |δ| * Real.exp (-‖x‖ ^ 2) * (4 * C_op * (1 + ‖x‖)) :=
        mul_le_mul_of_nonneg_left hop (mul_nonneg (abs_nonneg δ) (Real.exp_pos _).le)
    _ = 4 * |δ| * C_op * ((1 + ‖x‖) * Real.exp (-‖x‖ ^ 2)) := by ring
    _ ≤ 4 * |δ| * C_op * (4 * Real.exp (-(1 / 2) * ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_dom (by positivity)
    _ = 16 * |δ| * C_op * Real.exp (-(1 / 2) * ‖x‖ ^ 2) := by ring

/-- Exact angular-frequency Fourier transform of `gaussianPerturb δ`:
$\widehat{g_\delta}(\xi) = \frac{\delta}{4\pi} e^{-\|\xi\|^2 / 4}$. -/
theorem fourierHatReal_gaussianPerturb (δ : ℝ) (ξ : Plane) :
    fourierHatReal (gaussianPerturb δ) ξ =
      ((δ / (4 * Real.pi) * Real.exp (-‖ξ‖ ^ 2 / 4) : ℝ) : ℂ) := by
  have hg : (fun x : Plane ↦ ((gaussianPerturb δ x : ℝ) : ℂ)) =
      fun x : Plane ↦ (δ : ℂ) * cexp (-1 * ‖x‖ ^ 2) := by
    ext x; simp [gaussianPerturb_apply, Complex.ofReal_exp]
  rw [fourierHatReal_apply, hg, fourierHat_const_mul, fourierHat_apply,
    _root_.fourier_gaussian_innerProductSpace (b := 1) (by simp : (0 : ℝ) < (1 : ℂ).re),
    finrank_euclideanSpace_fin]
  have h1 : ((2 : ℕ) / 2 : ℂ) = 1 := by norm_num
  rw [div_one, h1, cpow_one]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg : -(Real.pi : ℂ) ^ 2 * (‖(2 * Real.pi)⁻¹ • ξ‖ : ℂ) ^ 2 / 1 =
      ((-‖ξ‖ ^ 2 / 4 : ℝ) : ℂ) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpi_pos.le)]
    push_cast; field_simp [Real.pi_ne_zero]; ring
  rw [harg, ← Complex.ofReal_exp]
  push_cast; field_simp [hpi_ne]; ring

/-- Polynomial-weighted $L^\infty(\mathbb{R}^2)$ control of `fourierHatReal (gaussianPerturb δ)`
for every Japanese-bracket order $k \in \mathbb{N}$. -/
theorem gaussianPerturb_fourier_pow_bound {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    let Ck : ℝ := (4 * ((k + 1 : ℕ) : ℝ)) ^ k * Real.exp 1 / (4 * Real.pi)
    0 < Ck ∧
      (∀ ξ : Plane, (1 + ‖ξ‖) ^ k * ‖fourierHatReal (gaussianPerturb δ) ξ‖ ≤ δ * Ck) ∧
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ k • fourierHatReal (gaussianPerturb δ) ξ) ∞ volume ∧
      lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ k • fourierHatReal (gaussianPerturb δ) ξ) ≤
        δ * Ck := by
  intro Ck
  let a : ℝ := 4 * ((k + 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_one : 1 ≤ a := by
    dsimp [a]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    linarith
  have hCk_pos : 0 < Ck := by dsimp [Ck]; positivity
  have hpt : ∀ ξ : Plane, (1 + ‖ξ‖) ^ k * ‖fourierHatReal (gaussianPerturb δ) ξ‖ ≤ δ * Ck := by
    intro ξ
    rw [fourierHatReal_gaussianPerturb, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hu1 : 1 + ‖ξ‖ ≤ a * (1 + ‖ξ‖ / a) := by
      have : a * (1 + ‖ξ‖ / a) = a + ‖ξ‖ := by field_simp [ha_pos.ne']
      linarith [norm_nonneg ξ]
    have hu2 : (1 + ‖ξ‖ / a) ^ k ≤ Real.exp ((k : ℝ) * (‖ξ‖ / a)) := by
      have hexp := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (‖ξ‖ / a)] : 1 + ‖ξ‖ / a ≤ Real.exp (‖ξ‖ / a)) k
      rwa [← Real.exp_nat_mul] at hexp
    have hu3 : (k : ℝ) * (‖ξ‖ / a) ≤ 1 + ‖ξ‖ ^ 2 / 4 := by
      have hkle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hdiv : (k : ℝ) * (‖ξ‖ / a) ≤ ‖ξ‖ / 4 := by
        rw [← mul_div_assoc, div_le_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < 4)]
        dsimp [a]
        nlinarith [norm_nonneg ξ]
      nlinarith [sq_nonneg (‖ξ‖ / 2 - 1), norm_nonneg ξ]
    have hpow : (1 + ‖ξ‖) ^ k ≤ a ^ k * Real.exp (1 + ‖ξ‖ ^ 2 / 4) := by
      calc (1 + ‖ξ‖) ^ k ≤ (a * (1 + ‖ξ‖ / a)) ^ k :=
            pow_le_pow_left₀ (by positivity) hu1 k
        _ = a ^ k * (1 + ‖ξ‖ / a) ^ k := mul_pow _ _ _
        _ ≤ a ^ k * Real.exp ((k : ℝ) * (‖ξ‖ / a)) :=
            mul_le_mul_of_nonneg_left hu2 (by positivity)
        _ ≤ a ^ k * Real.exp (1 + ‖ξ‖ ^ 2 / 4) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu3) (by positivity)
    have hprod : (1 + ‖ξ‖) ^ k * Real.exp (-‖ξ‖ ^ 2 / 4) ≤ a ^ k * Real.exp 1 := by
      calc (1 + ‖ξ‖) ^ k * Real.exp (-‖ξ‖ ^ 2 / 4)
          ≤ (a ^ k * Real.exp (1 + ‖ξ‖ ^ 2 / 4)) * Real.exp (-‖ξ‖ ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = a ^ k * (Real.exp (1 + ‖ξ‖ ^ 2 / 4) * Real.exp (-‖ξ‖ ^ 2 / 4)) := by ring
        _ = a ^ k * Real.exp 1 := by rw [← Real.exp_add]; congr 2; ring
    calc (1 + ‖ξ‖) ^ k * (δ / (4 * Real.pi) * Real.exp (-‖ξ‖ ^ 2 / 4))
        = (δ / (4 * Real.pi)) * ((1 + ‖ξ‖) ^ k * Real.exp (-‖ξ‖ ^ 2 / 4)) := by ring
      _ ≤ (δ / (4 * Real.pi)) * (a ^ k * Real.exp 1) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = δ * Ck := by dsimp [Ck, a]; ring
  have hcw : Continuous (fun ξ : Plane ↦
      (1 + ‖ξ‖) ^ k • fourierHatReal (gaussianPerturb δ) ξ) :=
    ((continuous_const.add continuous_norm).pow k).smul
      (continuous_fourierHatReal (integrable_gaussianPerturb δ))
  have hmem : MemLp (fun ξ : Plane ↦
      (1 + ‖ξ‖) ^ k • fourierHatReal (gaussianPerturb δ) ξ) ∞ volume :=
    memLp_top_of_bound hcw.aestronglyMeasurable (δ * Ck) (Eventually.of_forall fun ξ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (ppos ξ k).le]; exact hpt ξ)
  have hlp : lpInfNorm (fun ξ : Plane ↦
      (1 + ‖ξ‖) ^ k • fourierHatReal (gaussianPerturb δ) ξ) ≤ δ * Ck := by
    rw [lpInfNorm_def, eLpNorm_exponent_top hcw.aestronglyMeasurable]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
      (Eventually.of_forall fun ξ ↦ ?_))).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hδ hCk_pos.le))
    rw [norm_smul, Real.norm_of_nonneg (ppos ξ k).le]; exact hpt ξ
  exact ⟨hCk_pos, hpt, hmem, hlp⟩

/-! ### Fourier-reconstructed nonlinear inviscid solution predicates -/

/-- Parameterized Fourier-reconstructed classical solution predicate on $\mathbb{R}^2 \times [0, T]$
for `IsPerturbationGenSol` ($\sigma = 0$) in the contraction ball of radius `R` in
`WeightedFourierPair (nonlinearDecayRate ρm ρbar) T`. -/
@[expose] def IsFourierNonlinearInviscidGenSol (ρm ρbar cPsiSq R T : ℝ) (ψ₀ φT : Plane → ℝ)
    (ψ φ : Plane → ℝ → ℝ) : Prop :=
  IsPerturbationGenSol ρm ρbar cPsiSq 0 T ψ₀ φT ψ φ ∧
    ∃ (ψHat φHat : Plane → ℝ → ℂ),
      (∀ t ∈ Icc 0 T, IsConjSymm (fun ξ ↦ ψHat ξ t)) ∧
      (∀ t ∈ Icc 0 T, IsConjSymm (fun ξ ↦ φHat ξ t)) ∧
      (∀ ξ : Plane, ContinuousOn (fun t ↦ ![ψHat ξ t, φHat ξ t]) (Icc 0 T)) ∧
      (∀ ξ : Plane, ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s ↦ ![ψHat ξ s, φHat ξ s])
          (linearSymbol ρm ρbar ξ *ᵥ ![ψHat ξ t, φHat ξ t] +
            ![nl1Hat ρm ρbar ψHat
                (fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat ν s)) ξ t,
              nl2HatGen ρm ρbar cPsiSq ψHat
                (fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat ν s)) ξ t]) t) ∧
      (∀ ξ : Plane, ψHat ξ 0 = fourierHatReal ψ₀ ξ) ∧
      (∀ ξ : Plane, φHat ξ T = fourierHatReal φT ξ) ∧
      (∀ t ∈ Icc 0 T, Integrable (fun ξ ↦ ψHat ξ t) volume ∧
        Integrable (fun ξ ↦ φHat ξ t) volume ∧
        Integrable (fun ξ ↦ ‖ξ‖ * ‖φHat ξ t‖) volume) ∧
      (∀ t ∈ Icc 0 T, ∀ ξ : Plane,
        (1 + ‖ξ‖) ^ 3 * (‖ψHat ξ t‖ + ‖ξ‖ * ‖φHat ξ t‖) ≤
          R * fbDecayWeight (nonlinearDecayRate ρm ρbar) T ξ t) ∧
      (∀ x : Plane, ∀ t ∈ Icc 0 T, ψ x t = fourierInvHatReal (fun ξ ↦ ψHat ξ t) x) ∧
      (∀ x : Plane, ∀ t ∈ Icc 0 T, φ x t = fourierInvHatReal (fun ξ ↦ φHat ξ t) x)

/-- Fourier-reconstructed classical solution predicate on $\mathbb{R}^2 \times [0, T]$ for
`IsPerturbationSol ρm ρbar 0 T ψ₀ φT ψ φ` (Theorem 1.2). -/
@[expose] def IsFourierNonlinearInviscidSol (ρm ρbar R T : ℝ) (ψ₀ φT : Plane → ℝ)
    (ψ φ : Plane → ℝ → ℝ) : Prop :=
  IsPerturbationSol ρm ρbar 0 T ψ₀ φT ψ φ ∧
    ∃ (ψHat φHat : Plane → ℝ → ℂ),
      (∀ t ∈ Icc 0 T, IsConjSymm (fun ξ ↦ ψHat ξ t)) ∧
      (∀ t ∈ Icc 0 T, IsConjSymm (fun ξ ↦ φHat ξ t)) ∧
      (∀ ξ : Plane, ContinuousOn (fun t ↦ ![ψHat ξ t, φHat ξ t]) (Icc 0 T)) ∧
      (∀ ξ : Plane, ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s ↦ ![ψHat ξ s, φHat ξ s])
          (linearSymbol ρm ρbar ξ *ᵥ ![ψHat ξ t, φHat ξ t] +
            ![nl1Hat ρm ρbar ψHat
                (fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat ν s)) ξ t,
              nl2Hat ρm ρbar ψHat
                (fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat ν s)) ξ t]) t) ∧
      (∀ ξ : Plane, ψHat ξ 0 = fourierHatReal ψ₀ ξ) ∧
      (∀ ξ : Plane, φHat ξ T = fourierHatReal φT ξ) ∧
      (∀ t ∈ Icc 0 T, Integrable (fun ξ ↦ ψHat ξ t) volume ∧
        Integrable (fun ξ ↦ φHat ξ t) volume ∧
        Integrable (fun ξ ↦ ‖ξ‖ * ‖φHat ξ t‖) volume) ∧
      (∀ t ∈ Icc 0 T, ∀ ξ : Plane,
        (1 + ‖ξ‖) ^ 3 * (‖ψHat ξ t‖ + ‖ξ‖ * ‖φHat ξ t‖) ≤
          R * fbDecayWeight (nonlinearDecayRate ρm ρbar) T ξ t) ∧
      (∀ x : Plane, ∀ t ∈ Icc 0 T, ψ x t = fourierInvHatReal (fun ξ ↦ ψHat ξ t) x) ∧
      (∀ x : Plane, ∀ t ∈ Icc 0 T, φ x t = fourierInvHatReal (fun ξ ↦ φHat ξ t) x)

theorem isFourierNonlinearInviscidSol_iff_gen (ρm ρbar R T : ℝ) (ψ₀ φT : Plane → ℝ)
    (ψ φ : Plane → ℝ → ℝ) :
    IsFourierNonlinearInviscidSol ρm ρbar R T ψ₀ φT ψ φ ↔
      IsFourierNonlinearInviscidGenSol ρm ρbar (1 / (2 * saturation ρm ρbar)) R T ψ₀ φT ψ φ := by
  rw [IsFourierNonlinearInviscidSol, IsFourierNonlinearInviscidGenSol, nl2Hat_def]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h
    exact { contDiff_ψ := h.contDiff_ψ, contDiff_φ := h.contDiff_φ, diff_φ := h.diff_φ,
            cont_t_ψ := h.cont_t_ψ, cont_t_φ := h.cont_t_φ, diff_t_ψ := h.diff_t_ψ,
            diff_t_φ := h.diff_t_φ, eq_ψ := h.eq_ψ,
            eq_φ := fun x t ht ↦ by rw [nl2Gen_eq_nl2]; exact h.eq_φ x t ht,
            init_ψ := h.init_ψ, term_φ := h.term_φ }
  · exact isPerturbationSol_of_gen

private lemma nl_slice_congr (ρm ρbar cPsiSq : ℝ) {ψ₁ ψ₂ : Plane → ℝ → ℂ}
    {g₁ g₂ : Plane → ℝ → ComplexPlane} {t : ℝ}
    (hψ : ∀ ν : Plane, ψ₁ ν t = ψ₂ ν t) (hg : ∀ ν : Plane, g₁ ν t = g₂ ν t) (ξ : Plane) :
    nl1Hat ρm ρbar ψ₁ g₁ ξ t = nl1Hat ρm ρbar ψ₂ g₂ ξ t ∧
      nl2HatGen ρm ρbar cPsiSq ψ₁ g₁ ξ t = nl2HatGen ρm ρbar cPsiSq ψ₂ g₂ ξ t := by
  have hfc {u₁ u₂ v₁ v₂ : Plane → ℝ → ℂ} (hu : ∀ ν, u₁ ν t = u₂ ν t)
      (hv : ∀ ν, v₁ ν t = v₂ ν t) (μ : Plane) : freqConv u₁ v₁ μ t = freqConv u₂ v₂ μ t := by
    simp only [freqConv_apply]
    exact integral_congr_ae (Eventually.of_forall fun ν ↦ by dsimp only; rw [hu ν, hv (μ - ν)])
  let G1 (j : Fin 2) : Plane → ℝ → ℂ := fun ν s ↦ g₁ ν s j
  let G2 (j : Fin 2) : Plane → ℝ → ℂ := fun ν s ↦ g₂ ν s j
  have hg0 : ∀ ν, G1 0 ν t = G2 0 ν t := fun ν ↦ congr_arg (fun v : ComplexPlane ↦ v 0) (hg ν)
  have hg1 : ∀ ν, G1 1 ν t = G2 1 ν t := fun ν ↦ congr_arg (fun v : ComplexPlane ↦ v 1) (hg ν)
  have hψ2 : ∀ μ, freqConv ψ₁ ψ₁ μ t = freqConv ψ₂ ψ₂ μ t := hfc hψ hψ
  have hψ3 : ∀ μ, freqConv ψ₁ (freqConv ψ₁ ψ₁) μ t = freqConv ψ₂ (freqConv ψ₂ ψ₂) μ t := hfc hψ hψ2
  have hgsq : ∀ μ, gradSqHat g₁ μ t = gradSqHat g₂ μ t := fun μ ↦ by
    simp only [gradSqHat_apply]; exact congr_arg₂ (· + ·) (hfc hg0 hg0 μ) (hfc hg1 hg1 μ)
  refine ⟨?_, ?_⟩
  · simp only [nl1Hat_apply, nl1Flux0_apply, nl1Flux1_apply]
    change I * (ξ 0 : ℂ) * (((ρbar / saturation ρm ρbar - 2 : ℝ) : ℂ) * freqConv ψ₁ ψ₁ ξ t +
        ((1 / saturation ρm ρbar : ℝ) : ℂ) * freqConv ψ₁ (freqConv ψ₁ ψ₁) ξ t +
        ((saturation ρm ρbar ^ 2 - 2 * saturation ρm ρbar * ρbar : ℝ) : ℂ) *
          freqConv ψ₁ (G1 0) ξ t +
        ((ρbar - 2 * saturation ρm ρbar : ℝ) : ℂ) * freqConv (freqConv ψ₁ ψ₁) (G1 0) ξ t +
        freqConv (freqConv ψ₁ (freqConv ψ₁ ψ₁)) (G1 0) ξ t) +
      I * (ξ 1 : ℂ) * (((saturation ρm ρbar ^ 2 - 2 * saturation ρm ρbar * ρbar : ℝ) : ℂ) *
          freqConv ψ₁ (G1 1) ξ t +
        ((ρbar - 2 * saturation ρm ρbar : ℝ) : ℂ) * freqConv (freqConv ψ₁ ψ₁) (G1 1) ξ t +
        freqConv (freqConv ψ₁ (freqConv ψ₁ ψ₁)) (G1 1) ξ t) = _
    rw [hψ2 ξ, hψ3 ξ, hfc hψ hg0 ξ, hfc hψ2 hg0 ξ, hfc hψ3 hg0 ξ,
      hfc hψ hg1 ξ, hfc hψ2 hg1 ξ, hfc hψ3 hg1 ξ]
  · simp only [nl2HatGen_apply]
    change ((1 / 2 * saturation ρm ρbar ^ 2 : ℝ) : ℂ) * gradSqHat g₁ ξ t +
      ((1 / 2 : ℝ) : ℂ) * freqConv (freqConv ψ₁ ψ₁) (gradSqHat g₁) ξ t +
      ((-saturation ρm ρbar : ℝ) : ℂ) * freqConv ψ₁ (gradSqHat g₁) ξ t +
      (cPsiSq : ℂ) * freqConv ψ₁ ψ₁ ξ t +
      ((1 / saturation ρm ρbar : ℝ) : ℂ) * freqConv (G1 0) (freqConv ψ₁ ψ₁) ξ t +
      ((-2 : ℝ) : ℂ) * freqConv (G1 0) ψ₁ ξ t = _
    rw [hgsq ξ, hfc hψ2 hgsq ξ, hfc hψ hgsq ξ, hψ2 ξ, hfc hg0 hψ2 ξ, hfc hg0 hψ ξ]

private lemma aestronglyMeasurable_phi_of_grad {Φ : Plane → ℂ} {g : Plane → ComplexPlane}
    (hg : AEStronglyMeasurable g volume)
    (heq : ∀ ξ : Plane, g ξ = WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) * Φ ξ)) :
    AEStronglyMeasurable Φ volume := by
  have hg_coord (j : Fin 2) : AEStronglyMeasurable (fun ξ : Plane ↦ g ξ j) volume :=
    ((continuous_apply j).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℂ))).comp_aestronglyMeasurable hg
  have hξm (j : Fin 2) : Measurable (fun ξ : Plane ↦ (ξ j : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  have hinv_m : Measurable (fun ξ : Plane ↦ (((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹) :=
    measurable_inv.comp (Complex.continuous_ofReal.measurable.comp
      (continuous_norm.pow 2).measurable)
  have hrec : AEStronglyMeasurable (fun ξ : Plane ↦ (((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹ *
      ((-I * (ξ 0 : ℂ)) * g ξ 0 + (-I * (ξ 1 : ℂ)) * g ξ 1)) volume :=
    hinv_m.aestronglyMeasurable.mul
      ((((measurable_const (a := -I)).mul (hξm 0)).aestronglyMeasurable.mul (hg_coord 0)).add
        (((measurable_const (a := -I)).mul (hξm 1)).aestronglyMeasurable.mul (hg_coord 1)))
  refine hrec.congr (Filter.Eventually.mono (Measure.ae_ne (volume : Measure Plane) 0)
    fun ξ (hξ : ξ ≠ 0) ↦ ?_)
  have h0 : g ξ 0 = I * (ξ 0 : ℂ) * Φ ξ := by rw [heq ξ]
  have h1 : g ξ 1 = I * (ξ 1 : ℂ) * Φ ξ := by rw [heq ξ]
  have hnsq_ne : (((‖ξ‖ ^ 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_pos_iff.mpr hξ).ne')
  dsimp only
  rw [h0, h1]
  have halg : (-I * (ξ 0 : ℂ)) * (I * (ξ 0 : ℂ) * Φ ξ) +
      (-I * (ξ 1 : ℂ)) * (I * (ξ 1 : ℂ) * Φ ξ) = (((‖ξ‖ ^ 2 : ℝ) : ℂ)) * Φ ξ := by
    rw [plane_norm_sq]; push_cast; ring_nf; rw [I_sq]; ring
  rw [halg, ← mul_assoc, inv_mul_cancel₀ hnsq_ne, one_mul]

/-! ### Generalized and standard Theorem 1.2 (`\label{thmStab}` / `\label{aiaiaia}`) -/

/-- Parameterized nonlinear inviscid forward-backward stability on $\mathbb{R}^2 \times [0, T]$
for arbitrary $\psi^2$ coefficient `cPsiSq` (`PaperStabGMP.tex:322-340`). -/
theorem nonlinearInviscid_gen_stability {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (cPsiSq : ℝ) :
    ∃ ε₀ > 0, ∃ K > 0, ∃ R_uniq > 0, ∀ {T : ℝ}, 0 < T → ∀ {ψ₀ φT : Plane → ℝ},
      Continuous ψ₀ → Integrable ψ₀ volume →
      Differentiable ℝ φT → Integrable φT volume → Integrable (fderiv ℝ φT) volume →
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ∞ volume →
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) ∞ volume →
      lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) +
        lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) ≤ ε₀ →
      ∃! pair : (Plane → ℝ → ℝ) × (Plane → ℝ → ℝ),
        (∀ x t, t ∉ Icc 0 T → pair.1 x t = 0 ∧ pair.2 x t = 0) ∧
        IsFourierNonlinearInviscidGenSol ρm ρbar cPsiSq R_uniq T ψ₀ φT pair.1 pair.2 ∧
        (∀ t ∈ Ioo 0 T, AnalyticOnNhd ℝ (fun x ↦ pair.1 x t) Set.univ ∧
          AnalyticOnNhd ℝ (fun x ↦ pair.2 x t) Set.univ) ∧
        (∀ t ∈ Icc 0 T,
          MemLp (fun x ↦ pair.1 x t) 2 volume ∧ MemLp (fun x ↦ pair.1 x t) ∞ volume ∧
          MemLp (gradient fun x ↦ pair.2 x t) 2 volume ∧
          MemLp (gradient fun x ↦ pair.2 x t) ∞ volume ∧
          lpTwoNorm (fun x ↦ pair.1 x t) + lpTwoNorm (gradient fun x ↦ pair.2 x t) ≤
            K * (lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) / (1 + t) +
              lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) / (1 + T - t)) ∧
          lpInfNorm (fun x ↦ pair.1 x t) + lpInfNorm (gradient fun x ↦ pair.2 x t) ≤
            K * (lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) / (1 + t) ^ 2 +
              lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) /
                (1 + T - t) ^ 2)) := by
  let c := nonlinearDecayRate ρm ρbar
  have hc : 0 < c := nonlinearDecayRate_pos hρ₀ hρ
  obtain ⟨K_sp, hKsp, M_sp, hMsp, hfp⟩ :=
    exists_inviscidFixedPointPair_fbSplitWeight hρ₀ hρ cPsiSq
  obtain ⟨R_uniq, hRuniq, huniq⟩ := exists_inviscidFixedPoint_uniqRadius hρ₀ hρ cPsiSq
  let ε₀ : ℝ := min M_sp (R_uniq / (2 * K_sp))
  have hε₀ : 0 < ε₀ := lt_min hMsp (div_pos hRuniq (mul_pos two_pos hKsp))
  let K : ℝ := max (3 * splitDecayTwoConst c * K_sp) (3 * splitDecayInfConst c * K_sp)
  have hK : 0 < K := lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num) (splitDecayTwoConst_pos hc)) hKsp) (le_max_left _ _)
  refine ⟨ε₀, hε₀, K, hK, R_uniq, hRuniq,
    fun {T} hT {ψ₀ φT} hψ0_cont hψ0_int hdφT hφT_int hφT' hψ0_mem hφT_mem hsmall ↦ ?_⟩
  obtain ⟨hε₁, hψH_cont, hψH_cs, hψH_int, hψH_pt⟩ := fourierHatReal_psi0_reg hψ0_int hψ0_mem
  obtain ⟨hε₂, hφH_cont, hφH_cs, hφH_int, _, hφH_pt⟩ :=
    fourierHatGrad_phiT_inviscid_reg hφT_int hdφT hφT' hφT_mem
  let ε₁ := lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ)
  let ε₂ := lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ)
  have hsum_Msp : ε₁ + ε₂ ≤ M_sp := hsmall.trans (min_le_left _ _)
  have hsum_R : K_sp * (ε₁ + ε₂) ≤ R_uniq / 2 := by
    have h1 : ε₁ + ε₂ ≤ R_uniq / (2 * K_sp) := hsmall.trans (min_le_right _ _)
    calc K_sp * (ε₁ + ε₂) ≤ K_sp * (R_uniq / (2 * K_sp)) :=
          mul_le_mul_of_nonneg_left h1 hKsp.le
      _ = R_uniq / 2 := by field_simp [hKsp.ne']
  obtain ⟨p, hp_norm, hp_cs1, hp_cs2, hp_sp, hp_bvp⟩ := hfp hT (fourierHatReal ψ₀)
    (fourierHatReal φT) hψH_cont.aestronglyMeasurable hφH_cont.aestronglyMeasurable
    hψH_cs hφH_cs hε₁ hε₂ hsum_Msp hψH_pt hφH_pt
  let F1p := nl1Hat ρm ρbar (pairPsi p) (pairGradPhi p)
  let F2p := nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p)
  let Ψ := inhomogFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) F1p F2p
  let Φ := inhomogFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) F1p F2p
  let gΦ : Plane → ℝ → ComplexPlane :=
    fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * Φ ν s)
  obtain ⟨hc0, hc1, hc2, _, _, _, _, _, _⟩ :=
    nl_pair_lipschitz_and_reg hc.le ρm ρbar cPsiSq p p le_rfl le_rfl
  have hcF1 (ξ : Plane) : ContinuousOn (F1p ξ) (Icc 0 T) :=
    (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hc0 ξ)).add
      ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hc1 ξ))).congr
      fun _ _ ↦ by simp only [F1p, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
  have hbvp_all (ξ : Plane) := inhomogFourier_solves_ode_and_bvp hρ₀ hρ hT
    (fourierHatReal ψ₀) (fourierHatReal φT) (hcF1 ξ) (hc2 ξ)
  have hΨ_cs (t : ℝ) (ht : t ∈ Icc 0 T) : IsConjSymm (fun ξ ↦ Ψ ξ t) := by
    rw [isConjSymm_iff]; intro ξ
    dsimp only [Ψ, F1p, F2p]
    rw [← (hp_bvp ξ t ht).1, ← (hp_bvp (-ξ) t ht).1]; exact hp_cs1 ξ t ht
  have hΦ_cs (t : ℝ) (ht : t ∈ Icc 0 T) : IsConjSymm (fun ξ ↦ Φ ξ t) := by
    have hF1_cs : ∀ ξ s, star (F1p ξ s) = F1p (-ξ) s := fun ξ s ↦ by
      by_cases hs : s ∈ Icc 0 T
      · exact star_nl1Hat (fun ν ↦ hp_cs1 ν s hs) (fun ν j ↦ hp_cs2 ν s hs j) ξ
      · have h1 (ν : Plane) : pairPsi p ν s = 0 := by
          rw [pairPsi_apply, WeightedFourierSpace.toFun_eq_zero_of_not_mem _ _ hs]; rfl
        have h2 (ν : Plane) (j : Fin 2) : pairGradPhi p ν s j = 0 := by
          rw [pairGradPhi_apply, WeightedFourierSpace.toFun_eq_zero_of_not_mem _ _ hs]; rfl
        simp only [F1p, nl1Hat_apply, nl1Flux0_apply, nl1Flux1_apply, freqConv_apply, h1, h2,
          mul_zero, add_zero, integral_zero, star_zero]
    have hF2_cs : ∀ ξ s, star (F2p ξ s) = F2p (-ξ) s := fun ξ s ↦ by
      by_cases hs : s ∈ Icc 0 T
      · exact star_nl2HatGen (fun ν ↦ hp_cs1 ν s hs) (fun ν j ↦ hp_cs2 ν s hs j) ξ
      · have h1 (ν : Plane) : pairPsi p ν s = 0 := by
          rw [pairPsi_apply, WeightedFourierSpace.toFun_eq_zero_of_not_mem _ _ hs]; rfl
        have h2 (ν : Plane) (j : Fin 2) : pairGradPhi p ν s j = 0 := by
          rw [pairGradPhi_apply, WeightedFourierSpace.toFun_eq_zero_of_not_mem _ _ hs]; rfl
        simp only [F2p, nl2HatGen_apply, gradSqHat_apply, freqConv_apply, h1, h2,
          mul_zero, add_zero, integral_zero, star_zero]
    rw [isConjSymm_iff]; intro ξ
    exact (star_inhomogFourier (ρm := ρm) (ρbar := ρbar) (T := T)
      ((isConjSymm_iff _).mp hψH_cs) ((isConjSymm_iff _).mp hφH_cs) hF1_cs hF2_cs ξ t).2
  have hΨ_m (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ Ψ ξ t) volume :=
    (aestronglyMeasurable_pairPsi p ht).congr (Eventually.of_forall fun ξ ↦ (hp_bvp ξ t ht).1)
  have hΦ_m (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ Φ ξ t) volume :=
    aestronglyMeasurable_phi_of_grad (aestronglyMeasurable_pairGradPhi p ht)
      fun ξ ↦ (hp_bvp ξ t ht).2
  have hsp_ΨΦ (t : ℝ) (ht : t ∈ Icc 0 T) (ξ : Plane) :
      (1 + ‖ξ‖) ^ 3 * (‖Ψ ξ t‖ + ‖ξ‖ * ‖Φ ξ t‖) ≤ K_sp * fbSplitWeight c T ε₁ ε₂ ξ t := by
    have h := hp_sp t ht ξ
    rwa [(hp_bvp ξ t ht).1, (hp_bvp ξ t ht).2, norm_gmul] at h
  have hdec_R (t : ℝ) (ht : t ∈ Icc 0 T) (ξ : Plane) :
      (1 + ‖ξ‖) ^ 3 * (‖Ψ ξ t‖ + ‖ξ‖ * ‖Φ ξ t‖) ≤ R_uniq * fbDecayWeight c T ξ t := by
    have hw : fbSplitWeight c T ε₁ ε₂ ξ t ≤ (ε₁ + ε₂) * fbDecayWeight c T ξ t := by
      rw [fbSplitWeight_apply, fbDecayWeight_def, add_mul, mul_add, mul_add]
      have h1 : ε₁ * Real.exp (-c * ‖ξ‖ * t) ≤
          ε₁ * Real.exp (-c * ‖ξ‖ * t) + ε₁ * Real.exp (-c * ‖ξ‖ * (T - t)) :=
        le_add_of_nonneg_right (mul_nonneg hε₁ (Real.exp_nonneg _))
      have h2 : ε₂ * Real.exp (-c * ‖ξ‖ * (T - t)) ≤
          ε₂ * Real.exp (-c * ‖ξ‖ * t) + ε₂ * Real.exp (-c * ‖ξ‖ * (T - t)) :=
        le_add_of_nonneg_left (mul_nonneg hε₂ (Real.exp_nonneg _))
      exact add_le_add h1 h2
    have hR_le : K_sp * (ε₁ + ε₂) ≤ R_uniq := hsum_R.trans (half_le_self hRuniq.le)
    exact (hsp_ΨΦ t ht ξ).trans ((mul_le_mul_of_nonneg_left hw hKsp.le).trans
      (by rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hR_le (fbDecayWeight_nonneg c T ξ t)))
  have hode_ΨΦ (ξ : Plane) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s ↦ ![Ψ ξ s, Φ ξ s])
        (linearSymbol ρm ρbar ξ *ᵥ ![Ψ ξ t, Φ ξ t] +
          ![nl1Hat ρm ρbar Ψ gΦ ξ t, nl2HatGen ρm ρbar cPsiSq Ψ gΦ ξ t]) t := by
    have ht_cc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨hnl1_eq, hnl2_eq⟩ := nl_slice_congr (ψ₁ := pairPsi p) (ψ₂ := Ψ)
      (g₁ := pairGradPhi p) (g₂ := gΦ) ρm ρbar cPsiSq
      (fun ν ↦ (hp_bvp ν t ht_cc).1) (fun ν ↦ (hp_bvp ν t ht_cc).2) ξ
    rw [← hnl1_eq, ← hnl2_eq]
    exact (hbvp_all ξ).2.1 t ht
  have hbridge := isPerturbationGenSol_of_fourierBVP (cPsiSq := cPsiSq) (σ := 0) (c := c)
    (M := R_uniq) hρ₀ hρ le_rfl hT hc hRuniq.le hψ0_cont hψ0_int hψH_int hdφT hφT_int hφH_int
    hΨ_cs hΦ_cs hΨ_m hΦ_m
    (fun t ht ξ ↦ by simpa only [zero_mul, add_zero] using hdec_R t ht ξ)
    (fun ξ ↦ (hbvp_all ξ).1)
    (fun ξ t ht ↦ by simpa only [linearSymbolSigma_zero_visc] using hode_ΨΦ ξ t ht)
    (fun ξ ↦ (hbvp_all ξ).2.2.1) (fun ξ ↦ (hbvp_all ξ).2.2.2.1)
  let ψ : Plane → ℝ → ℝ := fun x t ↦
    if t ∈ Icc 0 T then fourierInvHatReal (fun ξ ↦ Ψ ξ t) x else 0
  let φ : Plane → ℝ → ℝ := fun x t ↦
    if t ∈ Icc 0 T then fourierInvHatReal (fun ξ ↦ Φ ξ t) x else 0
  have hFsol : IsFourierNonlinearInviscidGenSol ρm ρbar cPsiSq R_uniq T ψ₀ φT ψ φ :=
    ⟨hbridge.1, Ψ, Φ, hΨ_cs, hΦ_cs, fun ξ ↦ (hbvp_all ξ).1, hode_ΨΦ,
      fun ξ ↦ (hbvp_all ξ).2.2.1, fun ξ ↦ (hbvp_all ξ).2.2.2.1, hbridge.2.2, hdec_R,
      fun x t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h,
      fun x t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h⟩
  refine ⟨(ψ, φ), ⟨fun x t ht ↦ ⟨ite_eq_right_iff.mpr fun h ↦ absurd h ht,
      ite_eq_right_iff.mpr fun h ↦ absurd h ht⟩, hFsol, hbridge.2.1, fun t ht ↦ ?_⟩, ?_⟩
  · have hdec_t := physical_decay_of_fbSplitWeight hc le_rfl hε₁ hε₂ hKsp.le ht (hΨ_m t ht)
      (hbridge.2.2 t ht).2.1 fun ξ ↦ by simpa only [zero_mul, add_zero] using hsp_ΨΦ t ht ξ
    have hψ_t : (fun x ↦ ψ x t) = fourierInvHatReal (fun ξ ↦ Ψ ξ t) :=
      funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
    have hφ_t : (fun x ↦ φ x t) = fourierInvHatReal (fun ξ ↦ Φ ξ t) :=
      funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
    rw [hψ_t, hφ_t]
    have hrhs2_nn : 0 ≤ ε₁ / (1 + t) + ε₂ / (1 + T - t) :=
      add_nonneg (div_nonneg hε₁ (by linarith [ht.1])) (div_nonneg hε₂ (by linarith [ht.2]))
    have hrhsInf_nn : 0 ≤ ε₁ / (1 + t) ^ 2 + ε₂ / (1 + T - t) ^ 2 :=
      add_nonneg (div_nonneg hε₁ (sq_nonneg _)) (div_nonneg hε₂ (sq_nonneg _))
    refine ⟨hdec_t.1, hdec_t.2.1, hdec_t.2.2.1, hdec_t.2.2.2.1,
      hdec_t.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrhs2_nn),
      hdec_t.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hrhsInf_nn)⟩
  · rintro ⟨ψ', φ'⟩ ⟨hzero', hFsol', _, _⟩
    rcases hFsol' with ⟨_, ψHat', φHat', _, _, hcont', hode', h0', hT', hint', hbd', hrec1',
      hrec2'⟩
    let gHat' : Plane → ℝ → ComplexPlane :=
      fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat' ν s)
    have hψ'_cont (ξ : Plane) : ContinuousOn (ψHat' ξ) (Icc 0 T) :=
      ((continuous_apply 0).comp_continuousOn (hcont' ξ)).congr fun _ _ ↦ rfl
    have hφ'_cont (ξ : Plane) : ContinuousOn (φHat' ξ) (Icc 0 T) :=
      ((continuous_apply 1).comp_continuousOn (hcont' ξ)).congr fun _ _ ↦ rfl
    have hg'_cont (ξ : Plane) : ContinuousOn (gHat' ξ) (Icc 0 T) := by
      refine ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp_continuousOn
        (continuousOn_pi.mpr fun j ↦ ?_)).congr fun _ _ ↦ rfl
      exact continuousOn_const.mul (hφ'_cont ξ)
    have hg'_m (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ gHat' ξ t) volume := by
      have hξm (j : Fin 2) : Measurable (fun ξ : Plane ↦ (ξ j : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
      have hcont_lp : Continuous (fun v : ℂ × ℂ ↦ WithLp.toLp 2 ![v.1, v.2]) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp (continuous_pi fun j ↦ by
          fin_cases j <;> [exact continuous_fst; exact continuous_snd])
      exact (hcont_lp.comp_aestronglyMeasurable
        ((((measurable_const (a := I)).mul (hξm 0)).aestronglyMeasurable.mul
            (hint' t ht).2.1.aestronglyMeasurable).prodMk
          (((measurable_const (a := I)).mul (hξm 1)).aestronglyMeasurable.mul
            (hint' t ht).2.1.aestronglyMeasurable))).congr
        (Eventually.of_forall fun ξ ↦ by ext j; fin_cases j <;> simp [gHat'])
    let q : WeightedFourierPair c T := ofPairSliceSum ψHat' gHat' hψ'_cont hg'_cont
      (fun t ht ↦ (hint' t ht).1.aestronglyMeasurable) hg'_m hRuniq.le
      (fun t ht ξ ↦ by rw [norm_gmul]; exact hbd' t ht ξ)
    have hq_norm : ‖q‖ ≤ R_uniq := norm_ofPairSliceSum_le
    have hq_psi (ν : Plane) {s : ℝ} (hs : s ∈ Icc 0 T) : pairPsi q ν s = ψHat' ν s :=
      pairPsi_ofPairSliceSum ν hs
    have hq_gphi (ν : Plane) {s : ℝ} (hs : s ∈ Icc 0 T) : pairGradPhi q ν s = gHat' ν s :=
      pairGradPhi_ofPairSliceSum ν hs
    let F1q := nl1Hat ρm ρbar (pairPsi q) (pairGradPhi q)
    let F2q := nl2HatGen ρm ρbar cPsiSq (pairPsi q) (pairGradPhi q)
    obtain ⟨hcq0, hcq1, hcq2, _, _, _, _, _, _⟩ :=
      nl_pair_lipschitz_and_reg hc.le ρm ρbar cPsiSq q q le_rfl le_rfl
    have hcqF1 (ξ : Plane) : ContinuousOn (F1q ξ) (Icc 0 T) :=
      (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hcq0 ξ)).add
        ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hcq1 ξ))).congr
        fun _ _ ↦ by simp only [F1q, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
    have hq_traj (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
        ![ψHat' ξ t, φHat' ξ t] =
          ![inhomogFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) F1q F2q ξ t,
            inhomogFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) F1q F2q ξ t] := by
      refine (inhomogFourier_solves_ode_and_bvp hρ₀ hρ hT (fourierHatReal ψ₀) (fourierHatReal φT)
        (hcqF1 ξ) (hcq2 ξ)).2.2.2.2 (fun s ↦ ![ψHat' ξ s, φHat' ξ s]) (hcont' ξ)
        (fun s hs ↦ ?_) (h0' ξ) (hT' ξ) t ht
      have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
      obtain ⟨h1, h2⟩ := nl_slice_congr ρm ρbar cPsiSq
        (fun ν ↦ (hq_psi ν hs_cc).symm) (fun ν ↦ (hq_gphi ν hs_cc).symm) ξ
      dsimp only [F1q, F2q]
      rw [← h1, ← h2]
      exact hode' ξ s hs
    have hq_traj0 (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
        ψHat' ξ t = inhomogFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT)
          F1q F2q ξ t := by
      simpa using congr_fun (hq_traj ξ t ht) 0
    have hq_traj1 (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
        φHat' ξ t = inhomogFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT)
          F1q F2q ξ t := by
      simpa using congr_fun (hq_traj ξ t ht) 1
    have hq_bvp (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
        pairPsi q ξ t = inhomogFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT)
          F1q F2q ξ t ∧
        pairGradPhi q ξ t = WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) *
          inhomogFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) F1q F2q ξ t) := by
      refine ⟨(hq_psi ξ ht).trans (hq_traj0 ξ t ht), (hq_gphi ξ ht).trans ?_⟩
      ext j; dsimp only [gHat']
      rw [hq_traj1 ξ t ht]
    have hp_norm_R : ‖p‖ ≤ R_uniq := hp_norm.trans (hsum_R.trans (half_le_self hRuniq.le))
    have hqp : q = p := huniq hT (fourierHatReal ψ₀) (fourierHatReal φT)
      hψH_cont.aestronglyMeasurable hφH_cont.aestronglyMeasurable (add_nonneg hε₁ hε₂)
      (fun ξ ↦ (hψH_pt ξ).trans (le_add_of_nonneg_right hε₂))
      (fun ξ ↦ (hφH_pt ξ).trans (le_add_of_nonneg_left hε₁)) hq_norm hp_norm_R hq_bvp hp_bvp
    have hF1_eq : F1q = F1p := by dsimp only [F1q, F1p]; rw [hqp]
    have hF2_eq : F2q = F2p := by dsimp only [F2q, F2p]; rw [hqp]
    have hΨ_eq (t : ℝ) (ht : t ∈ Icc 0 T) : (fun ξ ↦ ψHat' ξ t) = fun ξ ↦ Ψ ξ t :=
      funext fun ξ ↦ (hq_traj0 ξ t ht).trans (by dsimp only [Ψ]; rw [hF1_eq, hF2_eq])
    have hΦ_eq (t : ℝ) (ht : t ∈ Icc 0 T) : (fun ξ ↦ φHat' ξ t) = fun ξ ↦ Φ ξ t :=
      funext fun ξ ↦ (hq_traj1 ξ t ht).trans (by dsimp only [Φ]; rw [hF1_eq, hF2_eq])
    dsimp only at hzero' hrec1' hrec2'
    have heq_f : ψ' = ψ ∧ φ' = φ := by
      constructor <;> ext x t <;> by_cases ht : t ∈ Icc 0 T
      · rw [hrec1' x t ht, hΨ_eq t ht]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd ht h).symm
      · rw [(hzero' x t ht).1]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h ht).symm
      · rw [hrec2' x t ht, hΦ_eq t ht]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd ht h).symm
      · rw [(hzero' x t ht).2]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h ht).symm
    exact Prod.ext heq_f.1 heq_f.2

/-- **Theorem 1.2** (`\label{thmStab}` / `\label{aiaiaia}`, `PaperStabGMP.tex:322-340`):
Nonlinear inviscid stability for the forward-backward perturbation system `IsPerturbationSol`
($\sigma = 0$) when $0 < \bar{\rho} < \rho_m / 2$, with spatial real-analyticity on $(0, T)$ and
uniform-in-$T$ $L^2(\mathbb{R}^2)$ / $L^\infty(\mathbb{R}^2)$ algebraic decay rates `\eqref{NL2}`
and `\eqref{NLinf}`. -/
theorem nonlinearInviscid_stability {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    ∃ ε₀ > 0, ∃ K > 0, ∃ R_uniq > 0, ∀ {T : ℝ}, 0 < T → ∀ {ψ₀ φT : Plane → ℝ},
      Continuous ψ₀ → Integrable ψ₀ volume →
      Differentiable ℝ φT → Integrable φT volume → Integrable (fderiv ℝ φT) volume →
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ∞ volume →
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) ∞ volume →
      lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) +
        lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) ≤ ε₀ →
      ∃! pair : (Plane → ℝ → ℝ) × (Plane → ℝ → ℝ),
        (∀ x t, t ∉ Icc 0 T → pair.1 x t = 0 ∧ pair.2 x t = 0) ∧
        IsFourierNonlinearInviscidSol ρm ρbar R_uniq T ψ₀ φT pair.1 pair.2 ∧
        (∀ t ∈ Ioo 0 T, AnalyticOnNhd ℝ (fun x ↦ pair.1 x t) Set.univ ∧
          AnalyticOnNhd ℝ (fun x ↦ pair.2 x t) Set.univ) ∧
        (∀ t ∈ Icc 0 T,
          MemLp (fun x ↦ pair.1 x t) 2 volume ∧ MemLp (fun x ↦ pair.1 x t) ∞ volume ∧
          MemLp (gradient fun x ↦ pair.2 x t) 2 volume ∧
          MemLp (gradient fun x ↦ pair.2 x t) ∞ volume ∧
          lpTwoNorm (fun x ↦ pair.1 x t) + lpTwoNorm (gradient fun x ↦ pair.2 x t) ≤
            K * (lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) / (1 + t) +
              lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) / (1 + T - t)) ∧
          lpInfNorm (fun x ↦ pair.1 x t) + lpInfNorm (gradient fun x ↦ pair.2 x t) ≤
            K * (lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) / (1 + t) ^ 2 +
              lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) /
                (1 + T - t) ^ 2)) := by
  obtain ⟨ε₀, hε₀, K, hK, R_uniq, hR, hgen⟩ :=
    nonlinearInviscid_gen_stability hρ₀ hρ (1 / (2 * saturation ρm ρbar))
  refine ⟨ε₀, hε₀, K, hK, R_uniq, hR,
    fun {T} hT {ψ₀ φT} hψc hψi hdφ hφi hφ' hψm hφm hsm ↦ ?_⟩
  simpa only [isFourierNonlinearInviscidSol_iff_gen] using
    hgen hT hψc hψi hdφ hφi hφ' hψm hφm hsm

/-- Exact Generalized Hughes PDE stability corollary (`IsGHSystemSol`, $\sigma = 0$, $\beta = 2$)
around $(\bar{\rho}, x_0 / f(\bar{\rho}))$ using the exact HJB $\psi^2$ coefficient
$1 / (2 f(\bar{\rho})^2)$ (`PaperStabGMP.tex:214`). -/
theorem nonlinearInviscid_ghSystem_stability {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    ∃ ε₀ > 0, ∃ K > 0, ∀ {T : ℝ}, 0 < T → ∀ {ψ₀ φT : Plane → ℝ},
      Continuous ψ₀ → Integrable ψ₀ volume →
      Differentiable ℝ φT → Integrable φT volume → Integrable (fderiv ℝ φT) volume →
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ∞ volume →
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) ∞ volume →
      lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) +
        lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) ≤ ε₀ →
      ∃ ψ φ : Plane → ℝ → ℝ,
        IsGHSystemSol ρm 0 T (fun x ↦ ρbar + ψ₀ x)
          (fun x ↦ x 0 / saturation ρm ρbar + φT x)
          (fun x t ↦ ρbar + ψ x t) (fun x t ↦ x 0 / saturation ρm ρbar + φ x t) ∧
        (∀ t ∈ Ioo 0 T, AnalyticOnNhd ℝ (fun x ↦ ψ x t) Set.univ ∧
          AnalyticOnNhd ℝ (fun x ↦ φ x t) Set.univ) ∧
        (∀ t ∈ Icc 0 T,
          MemLp (fun x ↦ ψ x t) 2 volume ∧ MemLp (fun x ↦ ψ x t) ∞ volume ∧
          MemLp (gradient fun x ↦ φ x t) 2 volume ∧
          MemLp (gradient fun x ↦ φ x t) ∞ volume ∧
          lpTwoNorm (fun x ↦ ψ x t) + lpTwoNorm (gradient fun x ↦ φ x t) ≤
            K * (lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) / (1 + t) +
              lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) / (1 + T - t)) ∧
          lpInfNorm (fun x ↦ ψ x t) + lpInfNorm (gradient fun x ↦ φ x t) ≤
            K * (lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) / (1 + t) ^ 2 +
              lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) /
                (1 + T - t) ^ 2)) := by
  have hf : saturation ρm ρbar ≠ 0 := by rw [saturation_def]; linarith
  obtain ⟨ε₀, hε₀, K, hK, _, _, hgen⟩ :=
    nonlinearInviscid_gen_stability hρ₀ hρ (1 / (2 * saturation ρm ρbar ^ 2))
  refine ⟨ε₀, hε₀, K, hK, fun {T} hT {ψ₀ φT} hψc hψi hdφ hφi hφ' hψm hφm hsm ↦ ?_⟩
  obtain ⟨⟨ψ, φ⟩, ⟨_, hFsol, hana, hdec⟩, _⟩ := hgen hT hψc hψi hdφ hφi hφ' hψm hφm hsm
  exact ⟨ψ, φ, isGHSystemSol_of_gen hf hFsol.1, hana, hdec⟩

/-- Non-vacuity witness for Theorem 1.2: for every $\varepsilon_0 > 0$, there exist smooth
non-zero integrable radial Gaussian perturbations $\psi_0 \neq 0$ and $\varphi_T \neq 0$
satisfying all smallness and regularity hypotheses of `nonlinearInviscid_stability`. -/
theorem exists_nonzero_nonlinearInviscid_data {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ψ₀ φT : Plane → ℝ,
      ψ₀ ≠ 0 ∧ φT ≠ 0 ∧
      Continuous ψ₀ ∧ Integrable ψ₀ volume ∧
      Differentiable ℝ φT ∧ Integrable φT volume ∧ Integrable (fderiv ℝ φT) volume ∧
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ∞ volume ∧
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) ∞ volume ∧
      lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) +
        lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) ≤ ε₀ := by
  let C3 : ℝ := (4 * ((3 + 1 : ℕ) : ℝ)) ^ 3 * Real.exp 1 / (4 * Real.pi)
  let C4 : ℝ := (4 * ((4 + 1 : ℕ) : ℝ)) ^ 4 * Real.exp 1 / (4 * Real.pi)
  have hC3 : 0 < C3 := by dsimp [C3]; positivity
  have hC4 : 0 < C4 := by dsimp [C4]; positivity
  let δ : ℝ := ε₀ / (2 * (C3 + C4))
  have hδ : 0 < δ := div_pos hε₀ (by positivity)
  let g := gaussianPerturb δ
  have hg_cont : Continuous g := (contDiff_gaussianPerturb δ).continuous
  have hg_diff : Differentiable ℝ g :=
    (contDiff_gaussianPerturb δ).differentiable (by simp)
  have hg_int : Integrable g volume := integrable_gaussianPerturb δ
  have hg_fderiv : Integrable (fderiv ℝ g) volume := integrable_fderiv_gaussianPerturb δ
  obtain ⟨_, _, hm3, hlp3⟩ := gaussianPerturb_fourier_pow_bound hδ.le 3
  obtain ⟨_, hpt4, _, _⟩ := gaussianPerturb_fourier_pow_bound hδ.le 4
  have hcw_grad : Continuous (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad g ξ) :=
    ((continuous_const.add continuous_norm).pow 3).smul (continuous_fourierHatGrad hg_fderiv)
  have hpt_grad (ξ : Plane) : ‖(1 + ‖ξ‖) ^ 3 • fourierHatGrad g ξ‖ ≤ δ * C4 := by
    rw [norm_smul, Real.norm_of_nonneg (ppos ξ 3).le,
      norm_fourierHatGrad_eq hg_int hg_diff hg_fderiv ξ]
    have hle : (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖fourierHatReal g ξ‖) ≤
        (1 + ‖ξ‖) ^ 4 * ‖fourierHatReal g ξ‖ := by
      rw [show (1 + ‖ξ‖) ^ 4 = (1 + ‖ξ‖) ^ 3 * (1 + ‖ξ‖) by ring]
      nlinarith [ppos ξ 3, norm_nonneg (fourierHatReal g ξ)]
    exact hle.trans (hpt4 ξ)
  have hm_grad : MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad g ξ) ∞ volume :=
    memLp_top_of_bound hcw_grad.aestronglyMeasurable (δ * C4)
      (Eventually.of_forall hpt_grad)
  have hlp_grad : lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad g ξ) ≤ δ * C4 := by
    rw [lpInfNorm_def, eLpNorm_exponent_top hcw_grad.aestronglyMeasurable]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
      (Eventually.of_forall hpt_grad))).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hδ.le hC4.le))
  refine ⟨g, g, gaussianPerturb_ne_zero hδ.ne', gaussianPerturb_ne_zero hδ.ne',
    hg_cont, hg_int, hg_diff, hg_int, hg_fderiv, hm3, hm_grad, ?_⟩
  have hlp3' : lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal g ξ) ≤ δ * C3 := hlp3
  have hsum : δ * C3 + δ * C4 = ε₀ / 2 := by
    dsimp [δ]
    have hne : C3 + C4 ≠ 0 := (add_pos hC3 hC4).ne'
    field_simp [hne]
  linarith [hlp3', hlp_grad, hsum, hε₀]

end Papers.arxiv_2310_06449
