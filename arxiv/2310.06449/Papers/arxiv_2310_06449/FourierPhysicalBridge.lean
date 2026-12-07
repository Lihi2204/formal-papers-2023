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

public import Papers.arxiv_2310_06449.FourierCalculus
public import Papers.arxiv_2310_06449.NonlinearOps
public import Papers.arxiv_2310_06449.PlanarWaves
public import Papers.arxiv_2310_06449.ViscousSymbol

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convolution

/-!
# Unified Frequency-to-Physical PDE Bridge for Inviscid and Viscous Systems

Unified bridge from conjugate-symmetric frequency-space forward-backward BVP solutions to classical
physical-space solutions of `IsPerturbationSol` and `IsGHSystemSol` (for both inviscid $\sigma = 0$
and viscous $\sigma > 0$ regimes) and interior spatial real-analyticity under standard Lean axioms
(`arXiv:2310.06449v2`, Sections 1.2, 3, and 4).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_06449

open Complex Filter Laplacian Matrix MeasureTheory Metric Real Set
open scoped ComplexConjugate ContDiff Convolution ENNReal InnerProductSpace NNReal Real Topology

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

private lemma norm_plane_le_sum_abs (ξ : Plane) : ‖ξ‖ ≤ |ξ 0| + |ξ 1| := by
  have h0 : ‖ξ‖ ^ 2 ≤ (|ξ 0| + |ξ 1|) ^ 2 := by
    rw [plane_norm_sq]
    nlinarith [abs_nonneg (ξ 0), abs_nonneg (ξ 1), sq_abs (ξ 0), sq_abs (ξ 1)]
  exact (Real.sqrt_sq (norm_nonneg ξ)).symm.trans_le
    ((Real.sqrt_le_sqrt h0).trans_eq (Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))))

/-! ### Generalized Hamilton-Jacobi perturbation PDE and `IsGHSystemSol` equivalence -/

/-- Parameterized physical-space Hamilton-Jacobi perturbation nonlinearity with $\psi^2$
coefficient `cPsiSq` (`1 / (2 * f(ρbar))` for `IsPerturbationSol` and `1 / (2 * f(ρbar)^2)` for
`IsGHSystemSol`, `PaperStabGMP.tex:214`). -/
def nl2Gen (ρm ρbar cPsiSq : ℝ) (ψ φ : Plane → ℝ) (x : Plane) : ℝ :=
  (1 / 2) * saturation ρm ρbar ^ 2 * ‖gradient φ x‖ ^ 2 +
    (1 / 2) * (ψ x ^ 2 - 2 * saturation ρm ρbar * ψ x) * ‖gradient φ x‖ ^ 2 +
    cPsiSq * ψ x ^ 2 +
    partialX φ x * ((1 / saturation ρm ρbar) * ψ x ^ 2 - 2 * ψ x)

theorem nl2Gen_eq_nl2 (ρm ρbar : ℝ) (ψ φ : Plane → ℝ) (x : Plane) :
    nl2Gen ρm ρbar (1 / (2 * saturation ρm ρbar)) ψ φ x = nl2 ρm ρbar ψ φ x := by
  rw [nl2Gen, nl2_def]

/-- Parameterized classical perturbation solution predicate on $\mathbb{R}^2 \times [0, T]$. -/
structure IsPerturbationGenSol (ρm ρbar cPsiSq σ T : ℝ) (ψ₀ φT : Plane → ℝ)
    (ψ φ : Plane → ℝ → ℝ) : Prop where
  contDiff_ψ : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ ψ x t)
  contDiff_φ : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ φ x t)
  diff_φ : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x ↦ φ x t)
  cont_t_ψ : ∀ x : Plane, ContinuousOn (ψ x) (Icc 0 T)
  cont_t_φ : ∀ x : Plane, ContinuousOn (φ x) (Icc 0 T)
  diff_t_ψ : ∀ x : Plane, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (ψ x) t
  diff_t_φ : ∀ x : Plane, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (φ x) t
  eq_ψ : ∀ x : Plane, ∀ t ∈ Ioo 0 T,
    deriv (ψ x) t =
      (saturation ρm ρbar - 2 * ρbar) * partialX (fun y ↦ ψ y t) x +
        ρbar * saturation ρm ρbar ^ 2 * (Δ fun y ↦ φ y t) x +
        σ * (Δ fun y ↦ ψ y t) x +
        nl1 ρm ρbar (fun y ↦ ψ y t) (fun y ↦ φ y t) x
  eq_φ : ∀ x : Plane, ∀ t ∈ Ioo 0 T,
    deriv (φ x) t =
      saturation ρm ρbar * partialX (fun y ↦ φ y t) x -
        (1 / saturation ρm ρbar) * ψ x t -
        σ * (Δ fun y ↦ φ y t) x +
        nl2Gen ρm ρbar cPsiSq (fun y ↦ ψ y t) (fun y ↦ φ y t) x
  init_ψ : ∀ x : Plane, ψ x 0 = ψ₀ x
  term_φ : ∀ x : Plane, φ x T = φT x

/-- Specialization of `IsPerturbationGenSol` at `cPsiSq = 1 / (2 * saturation ρm ρbar)` to
`IsPerturbationSol`. -/
theorem isPerturbationSol_of_gen {ρm ρbar σ T : ℝ} {ψ₀ φT : Plane → ℝ} {ψ φ : Plane → ℝ → ℝ}
    (h : IsPerturbationGenSol ρm ρbar (1 / (2 * saturation ρm ρbar)) σ T ψ₀ φT ψ φ) :
    IsPerturbationSol ρm ρbar σ T ψ₀ φT ψ φ where
  contDiff_ψ := h.contDiff_ψ
  contDiff_φ := h.contDiff_φ
  diff_φ := h.diff_φ
  cont_t_ψ := h.cont_t_ψ
  cont_t_φ := h.cont_t_φ
  diff_t_ψ := h.diff_t_ψ
  diff_t_φ := h.diff_t_φ
  eq_ψ := h.eq_ψ
  eq_φ x t ht := by rw [← nl2Gen_eq_nl2]; exact h.eq_φ x t ht
  init_ψ := h.init_ψ
  term_φ := h.term_φ

private lemma laplacian_const_add_plane (c : ℝ) {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (x : Plane) : (Δ fun y : Plane ↦ c + u y) x = (Δ u) x := by
  have hc_u : ContDiff ℝ 2 (fun y : Plane ↦ c + u y) := contDiff_const.add hu
  have hdu : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hpx : partialX (fun y : Plane ↦ c + u y) = partialX u := by
    ext z; rw [partialX_apply]
    change fderiv ℝ ((fun _ : Plane ↦ c) + u) z e1Plane = _
    rw [((hasFDerivAt_const c z).add (hdu z).hasFDerivAt).fderiv]
    simp [partialX_apply]
  have hpy : partialY (fun y : Plane ↦ c + u y) = partialY u := by
    ext z; rw [partialY_apply]
    change fderiv ℝ ((fun _ : Plane ↦ c) + u) z e2Plane = _
    rw [((hasFDerivAt_const c z).add (hdu z).hasFDerivAt).fderiv]
    simp [partialY_apply]
  rw [laplacian_eq_partialX_add_partialY hc_u x, laplacian_eq_partialX_add_partialY hu x, hpx, hpy]

private lemma laplacian_linear0_add_plane (c : ℝ) {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (x : Plane) : (Δ fun y : Plane ↦ y 0 / c + u y) x = (Δ u) x := by
  have hlin : ContDiff ℝ 2 (fun y : Plane ↦ y 0 / c) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.div_const c
  have hc_u : ContDiff ℝ 2 (fun y : Plane ↦ y 0 / c + u y) := hlin.add hu
  have hdu : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hd_px : Differentiable ℝ (partialX u) := by
    have : partialX u = fun z ↦ fderiv ℝ u z e1Plane := funext (partialX_apply u)
    rw [this]
    exact ((ContinuousLinearMap.apply ℝ ℝ e1Plane).contDiff.comp
      (hu.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  have hpx1 : partialX (fun y : Plane ↦ y 0 / c + u y) = fun z ↦ c⁻¹ + partialX u z := by
    ext z
    have hlz : HasFDerivAt (fun y : Plane ↦ y 0 / c)
        (c⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) z := by
      simpa [div_eq_mul_inv, mul_comm] using
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := z)).mul_const c⁻¹
    rw [partialX_apply]
    change fderiv ℝ ((fun y : Plane ↦ y 0 / c) + u) z e1Plane = _
    rw [(hlz.add (hdu z).hasFDerivAt).fderiv]
    simp [partialX_apply]
  have hpx2 : partialX (fun z : Plane ↦ c⁻¹ + partialX u z) x = partialX (partialX u) x := by
    rw [partialX_apply]
    change fderiv ℝ ((fun _ : Plane ↦ c⁻¹) + partialX u) x e1Plane = _
    rw [((hasFDerivAt_const c⁻¹ x).add (hd_px x).hasFDerivAt).fderiv]
    simp [partialX_apply]
  have hpy1 : partialY (fun y : Plane ↦ y 0 / c + u y) = partialY u := by
    ext z
    have hlz : HasFDerivAt (fun y : Plane ↦ y 0 / c)
        (c⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) z := by
      simpa [div_eq_mul_inv, mul_comm] using
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := z)).mul_const c⁻¹
    rw [partialY_apply]
    change fderiv ℝ ((fun y : Plane ↦ y 0 / c) + u) z e2Plane = _
    rw [(hlz.add (hdu z).hasFDerivAt).fderiv]
    simp [partialY_apply]
  rw [laplacian_eq_partialX_add_partialY hc_u x, laplacian_eq_partialX_add_partialY hu x,
    hpx1, hpx2, hpy1]

/-- Exact lifting of `IsPerturbationGenSol` at `cPsiSq = 1 / (2 * saturation ρm ρbar ^ 2)` to
a classical solution `IsGHSystemSol` of the full Generalized Hughes system around
$(\bar{\rho}, x_0 / f(\bar{\rho}))$. -/
theorem isGHSystemSol_of_gen {ρm ρbar σ T : ℝ} (hf : saturation ρm ρbar ≠ 0)
    {ψ₀ φT : Plane → ℝ} {ψ φ : Plane → ℝ → ℝ}
    (h : IsPerturbationGenSol ρm ρbar (1 / (2 * saturation ρm ρbar ^ 2)) σ T ψ₀ φT ψ φ) :
    IsGHSystemSol ρm σ T (fun x ↦ ρbar + ψ₀ x)
      (fun x ↦ x 0 / saturation ρm ρbar + φT x)
      (fun x t ↦ ρbar + ψ x t) (fun x t ↦ x 0 / saturation ρm ρbar + φ x t) where
  contDiff_ρ t ht := contDiff_const.add (h.contDiff_ψ t ht)
  contDiff_φ t ht :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.div_const _).add (h.contDiff_φ t ht)
  diff_φ t ht :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := 2)).div_const
      (saturation ρm ρbar)).differentiable (by norm_num)).add (h.diff_φ t ht)
  cont_t_ρ x := continuousOn_const.add (h.cont_t_ψ x)
  cont_t_φ x := continuousOn_const.add (h.cont_t_φ x)
  diff_t_ρ x t ht := (differentiableAt_const ρbar).add (h.diff_t_ψ x t ht)
  diff_t_φ x t ht := (differentiableAt_const _).add (h.diff_t_φ x t ht)
  eq_ρ x t ht := by
    have hd : deriv (fun s ↦ ρbar + ψ x s) t = deriv (ψ x) t := deriv_const_add ρbar
    rw [hd, laplacian_const_add_plane ρbar (h.contDiff_ψ t ht) x,
      density_perturbation_expansion hf (h.contDiff_ψ t ht) (h.contDiff_φ t ht) x,
      h.eq_ψ x t ht]
    ring
  eq_φ x t ht := by
    have hd : deriv (fun s ↦ x 0 / saturation ρm ρbar + φ x s) t = deriv (φ x) t :=
      deriv_const_add (x 0 / saturation ρm ρbar)
    have hhjb := hjb_perturbation_expansion hf (fun y ↦ ψ y t) (h.contDiff_φ t ht) x
    have hnl : nl2 ρm ρbar (fun y ↦ ψ y t) (fun y ↦ φ y t) x +
        (1 / (2 * saturation ρm ρbar ^ 2) - 1 / (2 * saturation ρm ρbar)) * ψ x t ^ 2 =
        nl2Gen ρm ρbar (1 / (2 * saturation ρm ρbar ^ 2)) (fun y ↦ ψ y t) (fun y ↦ φ y t) x := by
      rw [nl2_def, nl2Gen]; ring
    rw [hd, laplacian_linear0_add_plane (saturation ρm ρbar) (h.contDiff_φ t ht) x,
      h.eq_φ x t ht, ← hnl]
    linarith [hhjb]
  init_ρ x := by rw [h.init_ψ]
  term_φ x := by rw [h.term_φ]

/-! ### Exponential-decay frequency convolution algebra and nonlinear operator identities -/

private def ExpDecay (δ : ℝ) (F : Plane → ℂ) : Prop :=
  IsConjSymm F ∧ AEStronglyMeasurable F volume ∧
    ∃ C ≥ 0, ∀ ξ : Plane, ‖F ξ‖ ≤ C * Real.exp (-δ * ‖ξ‖)

private lemma expDecay_mono {δ₁ δ₂ : ℝ} (hle : δ₁ ≤ δ₂) {F : Plane → ℂ} (h : ExpDecay δ₂ F) :
    ExpDecay δ₁ F := by
  obtain ⟨hcs, hm, C, hC, hbd⟩ := h
  refine ⟨hcs, hm, C, hC, fun ξ ↦ (hbd ξ).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) hC)⟩
  nlinarith [norm_nonneg ξ]

private lemma integrable_pow_mul_exp_neg {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    Integrable (fun ξ : Plane ↦ ‖ξ‖ ^ m * Real.exp (-δ * ‖ξ‖)) volume := by
  let a : ℝ := δ / ((m + 3 : ℕ) : ℝ)
  have ha : 0 < a := div_pos hδ (by positivity)
  let b : ℝ := min 1 a
  have hb : 0 < b := lt_min zero_lt_one ha
  have hm : AEStronglyMeasurable (fun ξ : Plane ↦ ‖ξ‖ ^ m * Real.exp (-δ * ‖ξ‖)) volume := by
    fun_prop
  refine ((integrable_inv_one_add_norm_pow (k := 3) le_rfl).const_mul
      (1 / (a ^ m * b ^ 3))).mono' hm (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), mul_one_div, le_div_iff₀' (ppos ξ 3),
    le_div_iff₀ (by positivity : 0 < a ^ m * b ^ 3)]
  have h1 : 1 + a * ‖ξ‖ ≤ Real.exp (a * ‖ξ‖) := by linarith [Real.add_one_le_exp (a * ‖ξ‖)]
  have h2 : (1 + a * ‖ξ‖) ^ (m + 3) ≤ Real.exp (δ * ‖ξ‖) := by
    refine (pow_le_pow_left₀ (by positivity) h1 (m + 3)).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; dsimp [a]
    have hne : (((m + 3 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp [hne]
  have hb_le : b * (1 + ‖ξ‖) ≤ 1 + a * ‖ξ‖ := by
    have b1 : b ≤ 1 := min_le_left _ _
    have ba : b ≤ a := min_le_right _ _
    nlinarith [norm_nonneg ξ]
  have ha_le : a * ‖ξ‖ ≤ 1 + a * ‖ξ‖ := by linarith [mul_nonneg ha.le (norm_nonneg ξ)]
  have h3 : (a * ‖ξ‖) ^ m * (b * (1 + ‖ξ‖)) ^ 3 ≤ (1 + a * ‖ξ‖) ^ (m + 3) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) ha_le m)
      (pow_le_pow_left₀ (by positivity) hb_le 3) (by positivity) (by positivity)
  have hprod : a ^ m * b ^ 3 * ((1 + ‖ξ‖) ^ 3 * ‖ξ‖ ^ m) ≤ Real.exp (δ * ‖ξ‖) :=
    (le_of_eq (by ring)).trans (h3.trans h2)
  calc ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ ^ m * Real.exp (-δ * ‖ξ‖))) * (a ^ m * b ^ 3)
      = (a ^ m * b ^ 3 * ((1 + ‖ξ‖) ^ 3 * ‖ξ‖ ^ m)) * Real.exp (-δ * ‖ξ‖) := by ring
    _ ≤ Real.exp (δ * ‖ξ‖) * Real.exp (-δ * ‖ξ‖) :=
        mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, show δ * ‖ξ‖ + -δ * ‖ξ‖ = 0 by ring, Real.exp_zero]

private lemma expDecay_integrable_pow {δ : ℝ} (hδ : 0 < δ) {F : Plane → ℂ} (hF : ExpDecay δ F)
    (m : ℕ) : Integrable (fun ξ : Plane ↦ ‖ξ‖ ^ m * ‖F ξ‖) volume := by
  obtain ⟨_, hm, C, _, hbd⟩ := hF
  refine ((integrable_pow_mul_exp_neg hδ m).const_mul C).mono'
    ((continuous_norm.pow m).aestronglyMeasurable.mul hm.norm) (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hbd ξ) (by positivity)).trans_eq (by ring)

private lemma expDecay_integrable {δ : ℝ} (hδ : 0 < δ) {F : Plane → ℂ} (hF : ExpDecay δ F) :
    Integrable F volume := by
  have h0 := expDecay_integrable_pow hδ hF 0
  simp only [pow_zero, one_mul] at h0
  exact h0.mono' hF.2.1 (Eventually.of_forall fun _ ↦ le_rfl)

private lemma expDecay_integrable_norm_mul {δ : ℝ} (hδ : 0 < δ) {F : Plane → ℂ}
    (hF : ExpDecay δ F) : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖F ξ‖) volume := by
  simpa only [pow_one] using expDecay_integrable_pow hδ hF 1

private lemma expDecay_add {δ : ℝ} {F G : Plane → ℂ} (hF : ExpDecay δ F) (hG : ExpDecay δ G) :
    ExpDecay δ (F + G) := by
  obtain ⟨hFs, hFm, CF, hCF, hbF⟩ := hF
  obtain ⟨hGs, hGm, CG, hCG, hbG⟩ := hG
  exact ⟨hFs.add hGs, hFm.add hGm, CF + CG, add_nonneg hCF hCG, fun ξ ↦
    (norm_add_le (F ξ) (G ξ)).trans ((add_le_add (hbF ξ) (hbG ξ)).trans_eq (by ring))⟩

private lemma expDecay_const_real_mul {δ : ℝ} (c : ℝ) {F : Plane → ℂ} (hF : ExpDecay δ F) :
    ExpDecay δ (fun ξ ↦ (c : ℂ) * F ξ) := by
  obtain ⟨hFs, hFm, CF, hCF, hbF⟩ := hF
  refine ⟨hFs.const_real_mul c,
    (measurable_const (a := (c : ℂ))).aestronglyMeasurable.mul hFm,
    |c| * CF, mul_nonneg (abs_nonneg c) hCF, fun ξ ↦ ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbF ξ) (abs_nonneg c)

private lemma expDecay_conv {δ : ℝ} (hδ : 0 < δ) {F G : Plane → ℂ} (hF : ExpDecay δ F)
    (hG : ExpDecay δ G) : ExpDecay (δ / 2) (fun ξ ↦ ∫ ν : Plane, F ν * G (ξ - ν)) := by
  have hFi := expDecay_integrable hδ hF
  have hGi := expDecay_integrable hδ hG
  obtain ⟨hFs, _, CF, hCF, hbF⟩ := hF
  obtain ⟨hGs, _, CG, hCG, hbG⟩ := hG
  have hconv_eq : (fun ξ : Plane ↦ ∫ ν : Plane, F ν * G (ξ - ν)) =
      convolution F G (ContinuousLinearMap.mul ℂ ℂ) volume := by
    ext ξ; simp [convolution]
  have hm : AEStronglyMeasurable (fun ξ : Plane ↦ ∫ ν : Plane, F ν * G (ξ - ν)) volume := by
    rw [hconv_eq]
    exact (hFi.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hGi).aestronglyMeasurable
  have hexp_int : Integrable (fun ν : Plane ↦ Real.exp (-(δ / 2) * ‖ν‖)) volume := by
    simpa only [pow_zero, one_mul] using integrable_pow_mul_exp_neg (half_pos hδ) 0
  let I₀ : ℝ := ∫ ν : Plane, Real.exp (-(δ / 2) * ‖ν‖)
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨isConjSymm_conv hFs hGs, hm, CF * CG * I₀, by positivity, fun ξ ↦ ?_⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  have hdom : ∀ ν : Plane, ‖F ν * G (ξ - ν)‖ ≤
      (CF * CG * Real.exp (-(δ / 2) * ‖ξ‖)) * Real.exp (-(δ / 2) * ‖ν‖) := fun ν ↦ by
    rw [norm_mul]
    have htri : ‖ξ‖ ≤ ‖ν‖ + ‖ξ - ν‖ := by
      simpa only [add_sub_cancel] using norm_add_le ν (ξ - ν)
    have hexp : Real.exp (-δ * ‖ν‖) * Real.exp (-δ * ‖ξ - ν‖) ≤
        Real.exp (-(δ / 2) * ‖ξ‖) * Real.exp (-(δ / 2) * ‖ν‖) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [norm_nonneg ν, norm_nonneg (ξ - ν), htri])
    calc ‖F ν‖ * ‖G (ξ - ν)‖
        ≤ (CF * Real.exp (-δ * ‖ν‖)) * (CG * Real.exp (-δ * ‖ξ - ν‖)) :=
          mul_le_mul (hbF ν) (hbG (ξ - ν)) (norm_nonneg _) (by positivity)
      _ = CF * CG * (Real.exp (-δ * ‖ν‖) * Real.exp (-δ * ‖ξ - ν‖)) := by ring
      _ ≤ CF * CG * (Real.exp (-(δ / 2) * ‖ξ‖) * Real.exp (-(δ / 2) * ‖ν‖)) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hCF hCG)
      _ = (CF * CG * Real.exp (-(δ / 2) * ‖ξ‖)) * Real.exp (-(δ / 2) * ‖ν‖) := by ring
  have hint_prod : Integrable (fun ν : Plane ↦ ‖F ν * G (ξ - ν)‖) volume := by
    refine (hexp_int.const_mul (CF * CG * Real.exp (-(δ / 2) * ‖ξ‖))).mono' ?_
      (Eventually.of_forall fun ν ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdom ν)
    exact (hFi.aestronglyMeasurable.mul
      (hGi.comp_sub_left ξ).aestronglyMeasurable).norm
  exact (integral_mono hint_prod (hexp_int.const_mul _) hdom).trans_eq
    (by rw [integral_const_mul]; dsimp [I₀]; ring)

private theorem nl1_fourierInvHatReal_eq {ρm ρbar δ : ℝ} (hδ : 0 < δ)
    {ψHat : Plane → ℝ → ℂ} {φHat : Plane → ℝ → ℂ} {t : ℝ}
    (hΨ : ExpDecay δ (fun ξ ↦ ψHat ξ t))
    (hΦ_int : Integrable (fun ξ ↦ φHat ξ t) volume)
    (hG0 : ExpDecay δ (fun ξ ↦ I * (ξ 0 : ℂ) * φHat ξ t))
    (hG1 : ExpDecay δ (fun ξ ↦ I * (ξ 1 : ℂ) * φHat ξ t)) (x : Plane) :
    let gHat : Plane → ℝ → ComplexPlane :=
      fun ξ s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) * φHat ξ s)
    nl1 ρm ρbar (fourierInvHatReal fun ξ ↦ ψHat ξ t) (fourierInvHatReal fun ξ ↦ φHat ξ t) x =
      fourierInvHatReal (fun ξ ↦ nl1Hat ρm ρbar ψHat gHat ξ t) x := by
  intro gHat
  let f0 := saturation ρm ρbar
  let Ψ : Plane → ℂ := fun ξ ↦ ψHat ξ t
  let Φ : Plane → ℂ := fun ξ ↦ φHat ξ t
  let G0 : Plane → ℂ := fun ξ ↦ I * (ξ 0 : ℂ) * Φ ξ
  let G1 : Plane → ℂ := fun ξ ↦ I * (ξ 1 : ℂ) * Φ ξ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hδ4 : 0 < δ / 4 := by positivity
  have hδ8 : 0 < δ / 8 := by positivity
  have hd24 : δ / 2 / 2 = δ / 4 := by ring
  have hd48 : δ / 4 / 2 = δ / 8 := by ring
  let conv_fn (A B : Plane → ℂ) (ξ : Plane) : ℂ := ∫ ν : Plane, A ν * B (ξ - ν)
  let Ψ2 : Plane → ℂ := conv_fn Ψ Ψ
  have hΨ2 : ExpDecay (δ / 2) Ψ2 := expDecay_conv hδ hΨ hΨ
  let Ψ3 : Plane → ℂ := conv_fn Ψ Ψ2
  have hΨ3 : ExpDecay (δ / 4) Ψ3 := by
    rw [← hd24]; exact expDecay_conv hδ2 (expDecay_mono (by linarith) hΨ) hΨ2
  have hΦ1_int : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖Φ ξ‖) volume := by
    refine ((expDecay_integrable hδ hG0).norm.add (expDecay_integrable hδ hG1).norm).mono'
      (continuous_norm.aestronglyMeasurable.mul hΦ_int.aestronglyMeasurable.norm)
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hnorm0 : ‖G0 ξ‖ = |ξ 0| * ‖Φ ξ‖ := by
      dsimp [G0]; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    have hnorm1 : ‖G1 ξ‖ = |ξ 1| * ‖Φ ξ‖ := by
      dsimp [G1]; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    calc ‖ξ‖ * ‖Φ ξ‖ ≤ (|ξ 0| + |ξ 1|) * ‖Φ ξ‖ :=
          mul_le_mul_of_nonneg_right (norm_plane_le_sum_abs ξ) (norm_nonneg _)
      _ = ‖G0 ξ‖ + ‖G1 ξ‖ := by rw [add_mul, hnorm0, hnorm1]
  have hψ2_eq : (fun y : Plane ↦ fourierInvHatReal Ψ y ^ 2) = fourierInvHatReal Ψ2 := by
    ext y; rw [sq, fourierInvHatReal_mul_eq_conv hΨ.1 hΨ.1 (expDecay_integrable hδ hΨ)
      (expDecay_integrable hδ hΨ) y]
  have hψ3_eq : (fun y : Plane ↦ fourierInvHatReal Ψ y ^ 3) = fourierInvHatReal Ψ3 := by
    ext y
    have hy2 : fourierInvHatReal Ψ y ^ 2 = fourierInvHatReal Ψ2 y := congr_fun hψ2_eq y
    rw [pow_succ', hy2, fourierInvHatReal_mul_eq_conv hΨ.1 hΨ2.1
      (expDecay_integrable hδ hΨ) (expDecay_integrable hδ2 hΨ2) y]
  have hΨG0 : ExpDecay (δ / 2) (conv_fn Ψ G0) := expDecay_conv hδ hΨ hG0
  have hΨG1 : ExpDecay (δ / 2) (conv_fn Ψ G1) := expDecay_conv hδ hΨ hG1
  have hΨ2G0 : ExpDecay (δ / 4) (conv_fn Ψ2 G0) := by
    rw [← hd24]; exact expDecay_conv hδ2 hΨ2 (expDecay_mono (by linarith) hG0)
  have hΨ2G1 : ExpDecay (δ / 4) (conv_fn Ψ2 G1) := by
    rw [← hd24]; exact expDecay_conv hδ2 hΨ2 (expDecay_mono (by linarith) hG1)
  have hΨ3G0 : ExpDecay (δ / 8) (conv_fn Ψ3 G0) := by
    rw [← hd48]; exact expDecay_conv hδ4 hΨ3 (expDecay_mono (by linarith) hG0)
  have hΨ3G1 : ExpDecay (δ / 8) (conv_fn Ψ3 G1) := by
    rw [← hd48]; exact expDecay_conv hδ4 hΨ3 (expDecay_mono (by linarith) hG1)
  let A01 : Plane → ℂ := fun ξ ↦ ((f0 ^ 2 - 2 * f0 * ρbar : ℝ) : ℂ) * conv_fn Ψ G0 ξ
  let A02 : Plane → ℂ := fun ξ ↦ ((ρbar - 2 * f0 : ℝ) : ℂ) * conv_fn Ψ2 G0 ξ
  let W0 : Plane → ℂ := A01 + A02 + conv_fn Ψ3 G0
  let A11 : Plane → ℂ := fun ξ ↦ ((f0 ^ 2 - 2 * f0 * ρbar : ℝ) : ℂ) * conv_fn Ψ G1 ξ
  let A12 : Plane → ℂ := fun ξ ↦ ((ρbar - 2 * f0 : ℝ) : ℂ) * conv_fn Ψ2 G1 ξ
  let W1 : Plane → ℂ := A11 + A12 + conv_fn Ψ3 G1
  have hA01 : ExpDecay (δ / 2) A01 := expDecay_const_real_mul (f0 ^ 2 - 2 * f0 * ρbar) hΨG0
  have hA02 : ExpDecay (δ / 4) A02 := expDecay_const_real_mul (ρbar - 2 * f0) hΨ2G0
  have hA11 : ExpDecay (δ / 2) A11 := expDecay_const_real_mul (f0 ^ 2 - 2 * f0 * ρbar) hΨG1
  have hA12 : ExpDecay (δ / 4) A12 := expDecay_const_real_mul (ρbar - 2 * f0) hΨ2G1
  have hW0 : ExpDecay (δ / 8) W0 :=
    expDecay_add (expDecay_add (expDecay_mono (by linarith) hA01)
      (expDecay_mono (by linarith) hA02)) hΨ3G0
  have hW1 : ExpDecay (δ / 8) W1 :=
    expDecay_add (expDecay_add (expDecay_mono (by linarith) hA11)
      (expDecay_mono (by linarith) hA12)) hΨ3G1
  have hvec : (fun y : Plane ↦
      (fourierInvHatReal Ψ y * f0 ^ 2 - 2 * f0 * (ρbar + fourierInvHatReal Ψ y) *
        fourierInvHatReal Ψ y + (ρbar + fourierInvHatReal Ψ y) * fourierInvHatReal Ψ y ^ 2) •
        gradient (fourierInvHatReal Φ) y) =
      fun y ↦ WithLp.toLp 2 ![fourierInvHatReal W0 y, fourierInvHatReal W1 y] := by
    ext y j
    have hg_coord := gradient_fourierInvHatReal_coord hΦ_int hΦ1_int y j
    have hpoly : (fourierInvHatReal Ψ y * f0 ^ 2 - 2 * f0 * (ρbar + fourierInvHatReal Ψ y) *
          fourierInvHatReal Ψ y + (ρbar + fourierInvHatReal Ψ y) * fourierInvHatReal Ψ y ^ 2) *
          gradient (fourierInvHatReal Φ) y j =
        (f0 ^ 2 - 2 * f0 * ρbar) * (fourierInvHatReal Ψ y * gradient (fourierInvHatReal Φ) y j) +
          (ρbar - 2 * f0) * (fourierInvHatReal Ψ2 y * gradient (fourierInvHatReal Φ) y j) +
          fourierInvHatReal Ψ3 y * gradient (fourierInvHatReal Φ) y j := by
      have h2 : fourierInvHatReal Ψ y ^ 2 = fourierInvHatReal Ψ2 y := congr_fun hψ2_eq y
      have h3 : fourierInvHatReal Ψ y ^ 3 = fourierInvHatReal Ψ3 y := congr_fun hψ3_eq y
      rw [← h2, ← h3]; ring
    rcases fin2 j with rfl | rfl
    · change _ * gradient (fourierInvHatReal Φ) y 0 = fourierInvHatReal W0 y
      have hc1 : fourierInvHatReal Ψ y * gradient (fourierInvHatReal Φ) y 0 =
          fourierInvHatReal (conv_fn Ψ G0) y := by
        rw [hg_coord]; exact fourierInvHatReal_mul_eq_conv hΨ.1 hG0.1
          (expDecay_integrable hδ hΨ) (expDecay_integrable hδ hG0) y
      have hc2 : fourierInvHatReal Ψ2 y * gradient (fourierInvHatReal Φ) y 0 =
          fourierInvHatReal (conv_fn Ψ2 G0) y := by
        rw [hg_coord]; exact fourierInvHatReal_mul_eq_conv hΨ2.1 hG0.1
          (expDecay_integrable hδ2 hΨ2) (expDecay_integrable hδ hG0) y
      have hc3 : fourierInvHatReal Ψ3 y * gradient (fourierInvHatReal Φ) y 0 =
          fourierInvHatReal (conv_fn Ψ3 G0) y := by
        rw [hg_coord]; exact fourierInvHatReal_mul_eq_conv hΨ3.1 hG0.1
          (expDecay_integrable hδ4 hΨ3) (expDecay_integrable hδ hG0) y
      have h12 := expDecay_add (expDecay_mono (by linarith) hA01) hA02
      rw [hpoly, hc1, hc2, hc3]
      dsimp only [W0]
      rw [fourierInvHatReal_add (expDecay_integrable hδ4 h12) (expDecay_integrable hδ8 hΨ3G0) y,
        fourierInvHatReal_add (expDecay_integrable hδ2 hA01) (expDecay_integrable hδ4 hA02) y]
      dsimp only [A01, A02]
      rw [fourierInvHatReal_const_real_mul, fourierInvHatReal_const_real_mul]
    · change _ * gradient (fourierInvHatReal Φ) y 1 = fourierInvHatReal W1 y
      have hc1 : fourierInvHatReal Ψ y * gradient (fourierInvHatReal Φ) y 1 =
          fourierInvHatReal (conv_fn Ψ G1) y := by
        rw [hg_coord]; exact fourierInvHatReal_mul_eq_conv hΨ.1 hG1.1
          (expDecay_integrable hδ hΨ) (expDecay_integrable hδ hG1) y
      have hc2 : fourierInvHatReal Ψ2 y * gradient (fourierInvHatReal Φ) y 1 =
          fourierInvHatReal (conv_fn Ψ2 G1) y := by
        rw [hg_coord]; exact fourierInvHatReal_mul_eq_conv hΨ2.1 hG1.1
          (expDecay_integrable hδ2 hΨ2) (expDecay_integrable hδ hG1) y
      have hc3 : fourierInvHatReal Ψ3 y * gradient (fourierInvHatReal Φ) y 1 =
          fourierInvHatReal (conv_fn Ψ3 G1) y := by
        rw [hg_coord]; exact fourierInvHatReal_mul_eq_conv hΨ3.1 hG1.1
          (expDecay_integrable hδ4 hΨ3) (expDecay_integrable hδ hG1) y
      have h12 := expDecay_add (expDecay_mono (by linarith) hA11) hA12
      rw [hpoly, hc1, hc2, hc3]
      dsimp only [W1]
      rw [fourierInvHatReal_add (expDecay_integrable hδ4 h12) (expDecay_integrable hδ8 hΨ3G1) y,
        fourierInvHatReal_add (expDecay_integrable hδ2 hA11) (expDecay_integrable hδ4 hA12) y]
      dsimp only [A11, A12]
      rw [fourierInvHatReal_const_real_mul, fourierInvHatReal_const_real_mul]
  rw [nl1_def]; dsimp only
  change (ρbar / f0 - 2) * partialX (fun y ↦ fourierInvHatReal Ψ y ^ 2) x +
      (1 / f0) * partialX (fun y ↦ fourierInvHatReal Ψ y ^ 3) x + fderivDivergence _ x = _
  rw [hψ2_eq, hψ3_eq,
    partialX_fourierInvHatReal (expDecay_integrable hδ2 hΨ2)
      (expDecay_integrable_norm_mul hδ2 hΨ2) x,
    partialX_fourierInvHatReal (expDecay_integrable hδ4 hΨ3)
      (expDecay_integrable_norm_mul hδ4 hΨ3) x,
    hvec,
    fderivDivergence_fourierInvHatReal (expDecay_integrable hδ8 hW0)
      (expDecay_integrable_norm_mul hδ8 hW0) (expDecay_integrable hδ8 hW1)
      (expDecay_integrable_norm_mul hδ8 hW1) x,
    ← fourierInvHatReal_const_real_mul (ρbar / f0 - 2),
    ← fourierInvHatReal_const_real_mul (1 / f0)]
  have hi_p2 : Integrable (fun ξ : Plane ↦ ((ρbar / f0 - 2 : ℝ) : ℂ) *
      (I * (ξ 0 : ℂ) * Ψ2 ξ)) volume := by
    refine ((expDecay_integrable_norm_mul hδ2 hΨ2).const_mul |ρbar / f0 - 2|).mono'
      ((measurable_const.aestronglyMeasurable.mul
        (((by fun_prop : Continuous fun ξ : Plane ↦ I * (ξ 0 : ℂ)).aestronglyMeasurable).mul
          hΨ2.2.1))) (Eventually.of_forall fun ξ ↦ ?_)
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (abs_c_le ξ 0) (norm_nonneg _))
      (abs_nonneg _)
  have hi_p3 : Integrable (fun ξ : Plane ↦ ((1 / f0 : ℝ) : ℂ) *
      (I * (ξ 0 : ℂ) * Ψ3 ξ)) volume := by
    refine ((expDecay_integrable_norm_mul hδ4 hΨ3).const_mul |1 / f0|).mono'
      ((measurable_const.aestronglyMeasurable.mul
        (((by fun_prop : Continuous fun ξ : Plane ↦ I * (ξ 0 : ℂ)).aestronglyMeasurable).mul
          hΨ3.2.1))) (Eventually.of_forall fun ξ ↦ ?_)
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (abs_c_le ξ 0) (norm_nonneg _))
      (abs_nonneg _)
  have hi_div : Integrable (fun ξ : Plane ↦
      I * (ξ 0 : ℂ) * W0 ξ + I * (ξ 1 : ℂ) * W1 ξ) volume := by
    have hi0 : Integrable (fun ξ : Plane ↦ I * (ξ 0 : ℂ) * W0 ξ) volume :=
      (expDecay_integrable_norm_mul hδ8 hW0).mono'
        (((by fun_prop : Continuous fun ξ : Plane ↦ I * (ξ 0 : ℂ)).aestronglyMeasurable).mul
          hW0.2.1) (Eventually.of_forall fun ξ ↦ by
          simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
          exact mul_le_mul_of_nonneg_right (abs_c_le ξ 0) (norm_nonneg _))
    have hi1 : Integrable (fun ξ : Plane ↦ I * (ξ 1 : ℂ) * W1 ξ) volume :=
      (expDecay_integrable_norm_mul hδ8 hW1).mono'
        (((by fun_prop : Continuous fun ξ : Plane ↦ I * (ξ 1 : ℂ)).aestronglyMeasurable).mul
          hW1.2.1) (Eventually.of_forall fun ξ ↦ by
          simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
          exact mul_le_mul_of_nonneg_right (abs_c_le ξ 1) (norm_nonneg _))
    exact hi0.add hi1
  rw [← fourierInvHatReal_add hi_p2 hi_p3 x, ← fourierInvHatReal_add (hi_p2.add hi_p3) hi_div x]
  congr 1; ext ξ
  simp only [Pi.add_apply, nl1Hat_apply, nl1Flux0_apply, nl1Flux1_apply, freqConv_apply,
    W0, W1, A01, A02, A11, A12, conv_fn, Ψ2, Ψ3, Ψ, G0, G1, Φ, f0, gHat]
  ring

private theorem nl2Gen_fourierInvHatReal_eq {ρm ρbar cPsiSq δ : ℝ} (hδ : 0 < δ)
    {ψHat : Plane → ℝ → ℂ} {φHat : Plane → ℝ → ℂ} {t : ℝ}
    (hΨ : ExpDecay δ (fun ξ ↦ ψHat ξ t))
    (hΦ_int : Integrable (fun ξ ↦ φHat ξ t) volume)
    (hG0 : ExpDecay δ (fun ξ ↦ I * (ξ 0 : ℂ) * φHat ξ t))
    (hG1 : ExpDecay δ (fun ξ ↦ I * (ξ 1 : ℂ) * φHat ξ t)) (x : Plane) :
    let gHat : Plane → ℝ → ComplexPlane :=
      fun ξ s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) * φHat ξ s)
    nl2Gen ρm ρbar cPsiSq (fourierInvHatReal fun ξ ↦ ψHat ξ t)
        (fourierInvHatReal fun ξ ↦ φHat ξ t) x =
      fourierInvHatReal (fun ξ ↦ nl2HatGen ρm ρbar cPsiSq ψHat gHat ξ t) x := by
  intro gHat
  let f0 := saturation ρm ρbar
  let Ψ : Plane → ℂ := fun ξ ↦ ψHat ξ t
  let Φ : Plane → ℂ := fun ξ ↦ φHat ξ t
  let G0 : Plane → ℂ := fun ξ ↦ I * (ξ 0 : ℂ) * Φ ξ
  let G1 : Plane → ℂ := fun ξ ↦ I * (ξ 1 : ℂ) * Φ ξ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hδ4 : 0 < δ / 4 := by positivity
  have hd24 : δ / 2 / 2 = δ / 4 := by ring
  let c2 (A B : Plane → ℂ) (ξ : Plane) : ℂ := ∫ ν : Plane, A ν * B (ξ - ν)
  let Ψ2 := c2 Ψ Ψ
  have hΨ2 : ExpDecay (δ / 2) Ψ2 := expDecay_conv hδ hΨ hΨ
  let GSq := c2 G0 G0 + c2 G1 G1
  have hG00 : ExpDecay (δ / 2) (c2 G0 G0) := expDecay_conv hδ hG0 hG0
  have hG11 : ExpDecay (δ / 2) (c2 G1 G1) := expDecay_conv hδ hG1 hG1
  have hGSq : ExpDecay (δ / 2) GSq := expDecay_add hG00 hG11
  have hΦ1_int : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖Φ ξ‖) volume := by
    refine ((expDecay_integrable hδ hG0).norm.add (expDecay_integrable hδ hG1).norm).mono'
      (continuous_norm.aestronglyMeasurable.mul hΦ_int.aestronglyMeasurable.norm)
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hnorm0 : ‖G0 ξ‖ = |ξ 0| * ‖Φ ξ‖ := by
      dsimp [G0]; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    have hnorm1 : ‖G1 ξ‖ = |ξ 1| * ‖Φ ξ‖ := by
      dsimp [G1]; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    calc ‖ξ‖ * ‖Φ ξ‖ ≤ (|ξ 0| + |ξ 1|) * ‖Φ ξ‖ :=
          mul_le_mul_of_nonneg_right (norm_plane_le_sum_abs ξ) (norm_nonneg _)
      _ = ‖G0 ξ‖ + ‖G1 ξ‖ := by rw [add_mul, hnorm0, hnorm1]
  have hgsq_eq : ‖gradient (fourierInvHatReal Φ) x‖ ^ 2 = fourierInvHatReal GSq x := by
    rw [plane_norm_sq, gradient_fourierInvHatReal_coord hΦ_int hΦ1_int x 0,
      gradient_fourierInvHatReal_coord hΦ_int hΦ1_int x 1, sq, sq,
      fourierInvHatReal_mul_eq_conv hG0.1 hG0.1 (expDecay_integrable hδ hG0)
        (expDecay_integrable hδ hG0) x,
      fourierInvHatReal_mul_eq_conv hG1.1 hG1.1 (expDecay_integrable hδ hG1)
        (expDecay_integrable hδ hG1) x,
      ← fourierInvHatReal_add (expDecay_integrable hδ2 hG00) (expDecay_integrable hδ2 hG11) x]
  have hψ2_eq : fourierInvHatReal Ψ x ^ 2 = fourierInvHatReal Ψ2 x := by
    rw [sq, fourierInvHatReal_mul_eq_conv hΨ.1 hΨ.1 (expDecay_integrable hδ hΨ)
      (expDecay_integrable hδ hΨ) x]
  have hpx_eq : partialX (fourierInvHatReal Φ) x = fourierInvHatReal G0 x :=
    partialX_fourierInvHatReal hΦ_int hΦ1_int x
  have hT2 : ExpDecay (δ / 4) (c2 Ψ2 GSq) := by
    rw [← hd24]; exact expDecay_conv hδ2 hΨ2 hGSq
  have hT3 : ExpDecay (δ / 4) (c2 Ψ GSq) := by
    rw [← hd24]; exact expDecay_conv hδ2 (expDecay_mono (by linarith) hΨ) hGSq
  have hT5 : ExpDecay (δ / 4) (c2 G0 Ψ2) := by
    rw [← hd24]; exact expDecay_conv hδ2 (expDecay_mono (by linarith) hG0) hΨ2
  have hT6 : ExpDecay (δ / 2) (c2 G0 Ψ) := expDecay_conv hδ hG0 hΨ
  let S1 : Plane → ℂ := fun ξ ↦ ((1 / 2 * f0 ^ 2 : ℝ) : ℂ) * GSq ξ
  let S2 : Plane → ℂ := fun ξ ↦ ((1 / 2 : ℝ) : ℂ) * c2 Ψ2 GSq ξ
  let S3 : Plane → ℂ := fun ξ ↦ ((-f0 : ℝ) : ℂ) * c2 Ψ GSq ξ
  let S4 : Plane → ℂ := fun ξ ↦ (cPsiSq : ℂ) * Ψ2 ξ
  let S5 : Plane → ℂ := fun ξ ↦ ((1 / f0 : ℝ) : ℂ) * c2 G0 Ψ2 ξ
  let S6 : Plane → ℂ := fun ξ ↦ ((-2 : ℝ) : ℂ) * c2 G0 Ψ ξ
  have hS1 : ExpDecay (δ / 4) S1 :=
    expDecay_mono (by linarith) (expDecay_const_real_mul (1 / 2 * f0 ^ 2) hGSq)
  have hS2 : ExpDecay (δ / 4) S2 := expDecay_const_real_mul (1 / 2) hT2
  have hS3 : ExpDecay (δ / 4) S3 := expDecay_const_real_mul (-f0) hT3
  have hS4 : ExpDecay (δ / 4) S4 := expDecay_mono (by linarith) (expDecay_const_real_mul cPsiSq hΨ2)
  have hS5 : ExpDecay (δ / 4) S5 := expDecay_const_real_mul (1 / f0) hT5
  have hS6 : ExpDecay (δ / 4) S6 := expDecay_mono (by linarith) (expDecay_const_real_mul (-2) hT6)
  have hpoly : nl2Gen ρm ρbar cPsiSq (fourierInvHatReal Ψ) (fourierInvHatReal Φ) x =
      (1 / 2 * f0 ^ 2) * fourierInvHatReal GSq x +
        (1 / 2) * (fourierInvHatReal Ψ2 x * fourierInvHatReal GSq x) +
        (-f0) * (fourierInvHatReal Ψ x * fourierInvHatReal GSq x) +
        cPsiSq * fourierInvHatReal Ψ2 x +
        (1 / f0) * (fourierInvHatReal G0 x * fourierInvHatReal Ψ2 x) +
        (-2) * (fourierInvHatReal G0 x * fourierInvHatReal Ψ x) := by
    rw [nl2Gen, hgsq_eq, hpx_eq, ← hψ2_eq]; dsimp only [f0]; ring
  rw [hpoly,
    fourierInvHatReal_mul_eq_conv hΨ2.1 hGSq.1 (expDecay_integrable hδ2 hΨ2)
      (expDecay_integrable hδ2 hGSq) x,
    fourierInvHatReal_mul_eq_conv hΨ.1 hGSq.1 (expDecay_integrable hδ hΨ)
      (expDecay_integrable hδ2 hGSq) x,
    fourierInvHatReal_mul_eq_conv hG0.1 hΨ2.1 (expDecay_integrable hδ hG0)
      (expDecay_integrable hδ2 hΨ2) x,
    fourierInvHatReal_mul_eq_conv hG0.1 hΨ.1 (expDecay_integrable hδ hG0)
      (expDecay_integrable hδ hΨ) x]
  have hs12 := expDecay_add hS1 hS2
  have hs123 := expDecay_add hs12 hS3
  have hs1234 := expDecay_add hs123 hS4
  have hs12345 := expDecay_add hs1234 hS5
  have htot : fourierInvHatReal (S1 + S2 + S3 + S4 + S5 + S6) x =
      fourierInvHatReal S1 x + fourierInvHatReal S2 x + fourierInvHatReal S3 x +
        fourierInvHatReal S4 x + fourierInvHatReal S5 x + fourierInvHatReal S6 x := by
    rw [fourierInvHatReal_add (expDecay_integrable hδ4 hs12345) (expDecay_integrable hδ4 hS6) x,
      fourierInvHatReal_add (expDecay_integrable hδ4 hs1234) (expDecay_integrable hδ4 hS5) x,
      fourierInvHatReal_add (expDecay_integrable hδ4 hs123) (expDecay_integrable hδ4 hS4) x,
      fourierInvHatReal_add (expDecay_integrable hδ4 hs12) (expDecay_integrable hδ4 hS3) x,
      fourierInvHatReal_add (expDecay_integrable hδ4 hS1) (expDecay_integrable hδ4 hS2) x]
  have hsc : fourierInvHatReal S1 x + fourierInvHatReal S2 x + fourierInvHatReal S3 x +
        fourierInvHatReal S4 x + fourierInvHatReal S5 x + fourierInvHatReal S6 x =
      (1 / 2 * f0 ^ 2) * fourierInvHatReal GSq x +
        (1 / 2) * fourierInvHatReal (c2 Ψ2 GSq) x +
        (-f0) * fourierInvHatReal (c2 Ψ GSq) x +
        cPsiSq * fourierInvHatReal Ψ2 x +
        (1 / f0) * fourierInvHatReal (c2 G0 Ψ2) x +
        (-2) * fourierInvHatReal (c2 G0 Ψ) x := by
    dsimp only [S1, S2, S3, S4, S5, S6]
    simp only [fourierInvHatReal_const_real_mul]
  rw [← hsc, ← htot]
  congr 1; ext ξ
  simp only [Pi.add_apply, nl2HatGen_apply, gradSqHat_apply, freqConv_apply,
    S1, S2, S3, S4, S5, S6, GSq, Ψ2, c2, Ψ, G0, G1, Φ, f0, gHat]

/-! ### Mean Value Theorem terminal bound and unified Fourier-to-physical PDE theorem -/

private lemma norm_sub_terminal_le_of_deriv_Ioo {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    {f f' : ℝ → ℂ} (hcont : ContinuousOn f (Icc 0 T))
    (hderiv : ∀ s ∈ Ioo 0 T, HasDerivAt f (f' s) s)
    (hbd : ∀ s ∈ Ioo 0 T, ‖f' s‖ ≤ C) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖f t‖ ≤ ‖f T‖ + C * T := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · simp [mul_nonneg hC hT.le]
  have hd : 0 < T - t := sub_pos.mpr ht_lt
  let u : ℕ → ℝ := fun n ↦ t + (T - t) * (1 / ((n : ℝ) + 3))
  let v : ℕ → ℝ := fun n ↦ T - (T - t) * (1 / ((n : ℝ) + 3))
  have hfrac (n : ℕ) : 0 < (T - t) * (1 / ((n : ℝ) + 3)) ∧
      (T - t) * (1 / ((n : ℝ) + 3)) < T - t := by
    have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    rw [mul_one_div]
    exact ⟨div_pos hd hn, (div_lt_iff₀ hn).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hu_mem (n : ℕ) : u n ∈ Ioo 0 T := by
    obtain ⟨hf1, hf2⟩ := hfrac n
    exact ⟨by dsimp [u]; linarith [ht.1], by dsimp [u]; linarith⟩
  have hv_mem (n : ℕ) : v n ∈ Ioo 0 T := by
    obtain ⟨hf1, hf2⟩ := hfrac n
    exact ⟨by dsimp [v]; linarith [ht.1], by dsimp [v]; linarith⟩
  have huv_le (n : ℕ) : ‖f (u n) - f (v n)‖ ≤ C * T := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) hbd (convex_Ioo 0 T) (hv_mem n) (hu_mem n)
    have hdist : ‖u n - v n‖ ≤ T := by
      rw [Real.norm_eq_abs, abs_le]
      obtain ⟨hu1, hu2⟩ := hu_mem n
      obtain ⟨hv1, hv2⟩ := hv_mem n
      exact ⟨by linarith, by linarith⟩
    exact hmvt.trans (mul_le_mul_of_nonneg_left hdist hC)
  have h0_tend : Tendsto (fun n : ℕ ↦ (T - t) * (1 / ((n : ℝ) + 3))) atTop (𝓝 0) := by
    have hsh : Tendsto (fun n : ℕ ↦ 1 / (((n + 2 : ℕ) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
    have heq : (fun n : ℕ ↦ (T - t) * (1 / ((n : ℝ) + 3))) =
        fun n : ℕ ↦ (T - t) * (1 / (((n + 2 : ℕ) : ℝ) + 1)) := by
      ext n; push_cast; ring_nf
    rw [heq]; simpa using hsh.const_mul (T - t)
  have hu_tend : Tendsto u atTop (𝓝[Icc 0 T] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [u] using tendsto_const_nhds.add h0_tend,
      Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hu_mem n)⟩
  have hv_tend : Tendsto v atTop (𝓝[Icc 0 T] T) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [v] using tendsto_const_nhds.sub h0_tend,
      Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hv_mem n)⟩
  have hfn_tend : Tendsto (fun n ↦ ‖f (u n) - f (v n)‖) atTop (𝓝 ‖f t - f T‖) :=
    (((hcont t ht).tendsto.comp hu_tend).sub
      ((hcont T ⟨hT.le, le_rfl⟩).tendsto.comp hv_tend)).norm
  have hlim : ‖f t - f T‖ ≤ C * T := le_of_tendsto' hfn_tend huv_le
  calc ‖f t‖ = ‖f T + (f t - f T)‖ := by ring_nf
    _ ≤ ‖f T‖ + ‖f t - f T‖ := norm_add_le _ _
    _ ≤ ‖f T‖ + C * T := add_le_add (le_refl _) hlim

/-- Unified frequency-to-physical PDE reconstruction ($\sigma \ge 0$): any conjugate-symmetric
Fourier trajectory solving `linearSymbolSigma` + `(nl1Hat, nl2HatGen)` with `k = 3` exponential
decay reconstructs a classical `IsPerturbationGenSol` that is real-analytic in space on $(0, T)$. -/
theorem isPerturbationGenSol_of_fourierBVP {ρm ρbar cPsiSq σ T c M : ℝ}
    (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) (hσ : 0 ≤ σ) (hT : 0 < T) (hc : 0 < c) (hM : 0 ≤ M)
    {ψ₀ φT : Plane → ℝ}
    (hψ0_cont : Continuous ψ₀) (hψ0_int : Integrable ψ₀ volume)
    (hψ0_hat : Integrable (fourierHatReal ψ₀) volume)
    (hdφT : Differentiable ℝ φT) (hφT_int : Integrable φT volume)
    (hφT_hat : Integrable (fourierHatReal φT) volume)
    {ψHat φHat : Plane → ℝ → ℂ}
    (hψ_cs : ∀ t ∈ Icc 0 T, IsConjSymm (fun ξ ↦ ψHat ξ t))
    (hφ_cs : ∀ t ∈ Icc 0 T, IsConjSymm (fun ξ ↦ φHat ξ t))
    (hψ_m : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ ψHat ξ t) volume)
    (hφ_m : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ φHat ξ t) volume)
    (hdec : ∀ t ∈ Icc 0 T, ∀ ξ : Plane,
      (1 + ‖ξ‖) ^ 3 * (‖ψHat ξ t‖ + (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φHat ξ t‖) ≤
        M * fbDecayWeight c T ξ t)
    (hcont : ∀ ξ : Plane, ContinuousOn (fun t ↦ ![ψHat ξ t, φHat ξ t]) (Icc 0 T))
    (hode : ∀ ξ : Plane, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ ![ψHat ξ s, φHat ξ s])
        (linearSymbolSigma ρm ρbar σ ξ *ᵥ ![ψHat ξ t, φHat ξ t] +
          ![nl1Hat ρm ρbar ψHat
              (fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat ν s)) ξ t,
            nl2HatGen ρm ρbar cPsiSq ψHat
              (fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat ν s)) ξ t]) t)
    (hinit : ∀ ξ : Plane, ψHat ξ 0 = fourierHatReal ψ₀ ξ)
    (hterm : ∀ ξ : Plane, φHat ξ T = fourierHatReal φT ξ) :
    let ψ : Plane → ℝ → ℝ := fun x t ↦
      if t ∈ Icc 0 T then fourierInvHatReal (fun ξ ↦ ψHat ξ t) x else 0
    let φ : Plane → ℝ → ℝ := fun x t ↦
      if t ∈ Icc 0 T then fourierInvHatReal (fun ξ ↦ φHat ξ t) x else 0
    IsPerturbationGenSol ρm ρbar cPsiSq σ T ψ₀ φT ψ φ ∧
      (∀ t ∈ Ioo 0 T, AnalyticOnNhd ℝ (fun x ↦ ψ x t) Set.univ ∧
        AnalyticOnNhd ℝ (fun x ↦ φ x t) Set.univ) ∧
      (∀ t ∈ Icc 0 T, Integrable (fun ξ ↦ ψHat ξ t) volume ∧
        Integrable (fun ξ ↦ φHat ξ t) volume ∧
        Integrable (fun ξ ↦ ‖ξ‖ * ‖φHat ξ t‖) volume) := by
  intro ψ φ
  let f0 := saturation ρm ρbar
  have hf0 : 0 < f0 := by dsimp [f0]; rw [saturation_def]; linarith
  let gHat : Plane → ℝ → ComplexPlane :=
    fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat ν s)
  have hdec_g (t : ℝ) (ht : t ∈ Icc 0 T) (ξ : Plane) :
      (1 + ‖ξ‖) ^ 3 * (‖ψHat ξ t‖ + ‖gHat ξ t‖) ≤ M * fbDecayWeight c T ξ t := by
    rw [show ‖gHat ξ t‖ = ‖ξ‖ * ‖φHat ξ t‖ from norm_gmul ξ (φHat ξ t)]
    have hle : ‖ξ‖ * ‖φHat ξ t‖ ≤ (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φHat ξ t‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hle) (ppos ξ 3).le).trans
      (hdec t ht ξ)
  have hg_m (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ gHat ξ t) volume := by
    have hξm (j : Fin 2) : Measurable (fun ξ : Plane ↦ (ξ j : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
    have hcont_lp : Continuous (fun v : ℂ × ℂ ↦ WithLp.toLp 2 ![v.1, v.2]) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp (continuous_pi fun j ↦ by
        fin_cases j <;> [exact continuous_fst; exact continuous_snd])
    exact (hcont_lp.comp_aestronglyMeasurable
      ((((measurable_const (a := I)).mul (hξm 0)).aestronglyMeasurable.mul (hφ_m t ht)).prodMk
        (((measurable_const (a := I)).mul (hξm 1)).aestronglyMeasurable.mul (hφ_m t ht)))).congr
      (Eventually.of_forall fun ξ ↦ by ext j; fin_cases j <;> simp [gHat])
  have hψ_cont (ξ : Plane) : ContinuousOn (ψHat ξ) (Icc 0 T) :=
    ((continuous_apply 0).comp_continuousOn (hcont ξ)).congr fun _ _ ↦ rfl
  have hφ_cont (ξ : Plane) : ContinuousOn (φHat ξ) (Icc 0 T) :=
    ((continuous_apply 1).comp_continuousOn (hcont ξ)).congr fun _ _ ↦ rfl
  have hnl_sp (t : ℝ) (ht : t ∈ Icc 0 T) :
      let M_nl := nlQuarticConst ρm ρbar cPsiSq * M ^ 2 * 2 * (1 + M * 2) ^ 2
      AEStronglyMeasurable (fun ξ ↦ nl1Flux0 ρm ρbar ψHat gHat ξ t) volume ∧
        AEStronglyMeasurable (fun ξ ↦ nl1Flux1 ρm ρbar ψHat gHat ξ t) volume ∧
        AEStronglyMeasurable (fun ξ ↦ nl2HatGen ρm ρbar cPsiSq ψHat gHat ξ t) volume ∧
        ∀ ξ : Plane,
          (1 + ‖ξ‖) ^ 3 * ‖nl1Flux0 ρm ρbar ψHat gHat ξ t‖ ≤ M_nl * fbDecayWeight c T ξ t ∧
          (1 + ‖ξ‖) ^ 3 * ‖nl1Flux1 ρm ρbar ψHat gHat ξ t‖ ≤ M_nl * fbDecayWeight c T ξ t ∧
          (1 + ‖ξ‖) ^ 3 * ‖nl2HatGen ρm ρbar cPsiSq ψHat gHat ξ t‖ ≤
            M_nl * fbDecayWeight c T ξ t := by
    have hw_eq (ν : Plane) (s : ℝ) : fbSplitWeight c T 1 1 ν s = fbDecayWeight c T ν s := by
      simp [fbSplitWeight_apply, fbDecayWeight_def]
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num, hw_eq] using
      nl_fbSplitWeight_le hc.le zero_le_one zero_le_one ρm ρbar cPsiSq hM ht (hψ_m t ht)
        (hg_m t ht)
        (Eventually.of_forall fun ν ↦ by
          rw [hw_eq]
          exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
            (ppos ν 3).le).trans (hdec_g t ht ν))
        (Eventually.of_forall fun ν ↦ by
          rw [hw_eq]
          exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
            (ppos ν 3).le).trans (hdec_g t ht ν))
  let M_nl : ℝ := nlQuarticConst ρm ρbar cPsiSq * M ^ 2 * 2 * (1 + M * 2) ^ 2
  have hM_nl : 0 ≤ M_nl := by
    have hq := (nlQuarticConst_pos ρm ρbar cPsiSq).le
    positivity
  let C_dφ : ℝ := 2 * ((f0⁻¹ + max f0 1) * M + M_nl)
  have hC_dφ : 0 ≤ C_dφ := by positivity
  have hd_pair (ξ : Plane) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (ψHat ξ)
        ((linearSymbolSigma ρm ρbar σ ξ *ᵥ ![ψHat ξ t, φHat ξ t] +
          ![nl1Hat ρm ρbar ψHat gHat ξ t, nl2HatGen ρm ρbar cPsiSq ψHat gHat ξ t]) 0) t ∧
      HasDerivAt (φHat ξ)
        ((linearSymbolSigma ρm ρbar σ ξ *ᵥ ![ψHat ξ t, φHat ξ t] +
          ![nl1Hat ρm ρbar ψHat gHat ξ t, nl2HatGen ρm ρbar cPsiSq ψHat gHat ξ t]) 1) t := by
    have h := hasDerivAt_pi.mp (hode ξ t ht)
    exact ⟨(h 0).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl),
      (h 1).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)⟩
  have hdφ_bd (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖(linearSymbolSigma ρm ρbar σ ξ *ᵥ ![ψHat ξ t, φHat ξ t] +
          ![nl1Hat ρm ρbar ψHat gHat ξ t, nl2HatGen ρm ρbar cPsiSq ψHat gHat ξ t]) 1‖ ≤
        C_dφ / (1 + ‖ξ‖) ^ 3 := by
    have hw2 := fbDecayWeight_le_two hc.le ξ ht
    have h1 := hdec t ht ξ
    have hψ_le : (1 + ‖ξ‖) ^ 3 * ‖ψHat ξ t‖ ≤ 2 * M :=
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (ppos ξ 3).le).trans
        h1).trans ((mul_le_mul_of_nonneg_left hw2 hM).trans_eq (mul_comm _ _))
    have hφ_le : (1 + ‖ξ‖) ^ 3 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φHat ξ t‖) ≤ 2 * M :=
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (ppos ξ 3).le).trans
        h1).trans ((mul_le_mul_of_nonneg_left hw2 hM).trans_eq (mul_comm _ _))
    have hF2_le : (1 + ‖ξ‖) ^ 3 * ‖nl2HatGen ρm ρbar cPsiSq ψHat gHat ξ t‖ ≤ 2 * M_nl :=
      ((hnl_sp t ht).2.2.2 ξ).2.2.trans
        ((mul_le_mul_of_nonneg_left hw2 hM_nl).trans_eq (mul_comm _ _))
    let sym1 := (linearSymbolSigma ρm ρbar σ ξ *ᵥ ![ψHat ξ t, φHat ξ t]) 1
    have hsym1_eq : sym1 = -((1 / (f0 : ℂ)) * ψHat ξ t) +
        (I * (f0 : ℂ) * (ξ 0 : ℂ) + ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * φHat ξ t := by
      simp only [sym1, linearSymbolSigma_apply, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, f0]
      push_cast; ring
    have hsym1_le : ‖sym1‖ ≤ f0⁻¹ * ‖ψHat ξ t‖ +
        max f0 1 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φHat ξ t‖) := by
      rw [hsym1_eq]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_neg, norm_mul, one_div, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hf0.le]
      · rw [norm_mul]
        refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hf0.le, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have h0 : f0 * |ξ 0| ≤ max f0 1 * ‖ξ‖ :=
          (mul_le_mul_of_nonneg_left (abs_c_le ξ 0) hf0.le).trans
            (mul_le_mul_of_nonneg_right (le_max_left f0 1) (norm_nonneg ξ))
        have h2 : σ * ‖ξ‖ ^ 2 ≤ max f0 1 * (σ * ‖ξ‖ ^ 2) :=
          (one_mul _).symm.trans_le
            (mul_le_mul_of_nonneg_right (le_max_right f0 1) (by positivity))
        linarith
    rw [le_div_iff₀' (ppos ξ 3)]
    have htot_norm : ‖(linearSymbolSigma ρm ρbar σ ξ *ᵥ ![ψHat ξ t, φHat ξ t] +
          ![nl1Hat ρm ρbar ψHat gHat ξ t, nl2HatGen ρm ρbar cPsiSq ψHat gHat ξ t]) 1‖ ≤
        f0⁻¹ * ‖ψHat ξ t‖ + max f0 1 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φHat ξ t‖) +
          ‖nl2HatGen ρm ρbar cPsiSq ψHat gHat ξ t‖ := by
      change ‖sym1 + nl2HatGen ρm ρbar cPsiSq ψHat gHat ξ t‖ ≤ _
      exact (norm_add_le _ _).trans (add_le_add hsym1_le (le_refl _))
    calc (1 + ‖ξ‖) ^ 3 * _
        ≤ (1 + ‖ξ‖) ^ 3 * (f0⁻¹ * ‖ψHat ξ t‖ +
            max f0 1 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φHat ξ t‖) +
            ‖nl2HatGen ρm ρbar cPsiSq ψHat gHat ξ t‖) :=
          mul_le_mul_of_nonneg_left htot_norm (ppos ξ 3).le
      _ = f0⁻¹ * ((1 + ‖ξ‖) ^ 3 * ‖ψHat ξ t‖) +
            max f0 1 * ((1 + ‖ξ‖) ^ 3 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φHat ξ t‖)) +
            (1 + ‖ξ‖) ^ 3 * ‖nl2HatGen ρm ρbar cPsiSq ψHat gHat ξ t‖ := by ring
      _ ≤ f0⁻¹ * (2 * M) + max f0 1 * (2 * M) + 2 * M_nl :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hψ_le (inv_nonneg.mpr hf0.le))
            (mul_le_mul_of_nonneg_left hφ_le (by positivity))) hF2_le
      _ = C_dφ := by dsimp [C_dφ]; ring
  have hφ_unif (t : ℝ) (ht : t ∈ Icc 0 T) (ξ : Plane) :
      ‖φHat ξ t‖ ≤ ‖fourierHatReal φT ξ‖ + C_dφ * T * (1 / (1 + ‖ξ‖) ^ 3) := by
    have hmvt := norm_sub_terminal_le_of_deriv_Ioo hT (div_nonneg hC_dφ (ppos ξ 3).le)
      (hφ_cont ξ) (fun s hs ↦ (hd_pair ξ s hs).2)
      (fun s hs ↦ hdφ_bd ξ s ⟨hs.1.le, hs.2.le⟩) ht
    rw [hterm ξ] at hmvt
    exact hmvt.trans_eq (by ring)
  have hψ_unif (t : ℝ) (ht : t ∈ Icc 0 T) (ξ : Plane) :
      ‖ψHat ξ t‖ ≤ 2 * M * (1 / (1 + ‖ξ‖) ^ 3) := by
    rw [mul_one_div, le_div_iff₀' (ppos ξ 3)]
    exact ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (ppos ξ 3).le
      ).trans (hdec t ht ξ)).trans
      ((mul_le_mul_of_nonneg_left (fbDecayWeight_le_two hc.le ξ ht) hM).trans_eq (mul_comm _ _))
  have hint_all (t : ℝ) (ht : t ∈ Icc 0 T) :
      Integrable (fun ξ ↦ ψHat ξ t) volume ∧ Integrable (fun ξ ↦ φHat ξ t) volume ∧
        Integrable (fun ξ ↦ ‖ξ‖ * ‖φHat ξ t‖) volume := by
    have hi3 := integrable_inv_one_add_norm_pow (k := 3) le_rfl
    have h1 : Integrable (fun ξ ↦ ψHat ξ t) volume :=
      (hi3.const_mul (2 * M)).mono' (hψ_m t ht) (Eventually.of_forall (hψ_unif t ht))
    have h2 : Integrable (fun ξ ↦ φHat ξ t) volume :=
      (hφT_hat.norm.add (hi3.const_mul (C_dφ * T))).mono' (hφ_m t ht)
        (Eventually.of_forall (hφ_unif t ht))
    have h3 : Integrable (fun ξ ↦ ‖ξ‖ * ‖φHat ξ t‖) volume :=
      (hi3.const_mul (2 * M)).mono'
        (continuous_norm.aestronglyMeasurable.mul (hφ_m t ht).norm)
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_of_nonneg (by positivity), mul_one_div, le_div_iff₀' (ppos ξ 3)]
          have hle : ‖ξ‖ * ‖φHat ξ t‖ ≤ (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φHat ξ t‖ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
          exact ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
            (ppos ξ 3).le).trans ((mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hle)
            (ppos ξ 3).le).trans (hdec t ht ξ))).trans
            ((mul_le_mul_of_nonneg_left (fbDecayWeight_le_two hc.le ξ ht) hM).trans_eq
              (mul_comm _ _)))
    exact ⟨h1, h2, h3⟩
  have hψ_eq_Icc {t : ℝ} (ht : t ∈ Icc 0 T) :
      (fun x ↦ ψ x t) = fourierInvHatReal (fun ξ ↦ ψHat ξ t) :=
    funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hφ_eq_Icc {t : ℝ} (ht : t ∈ Icc 0 T) :
      (fun x ↦ φ x t) = fourierInvHatReal (fun ξ ↦ φHat ξ t) :=
    funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hexp_slice {t : ℝ} (ht : t ∈ Ioo 0 T) :
      let δ := c * min t (T - t)
      0 < δ ∧ ExpDecay δ (fun ξ ↦ ψHat ξ t) ∧
        ExpDecay δ (fun ξ ↦ I * (ξ 0 : ℂ) * φHat ξ t) ∧
        ExpDecay δ (fun ξ ↦ I * (ξ 1 : ℂ) * φHat ξ t) ∧
        Integrable (fun ξ ↦ ‖ξ‖ * ‖ψHat ξ t‖) volume ∧
        Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * ‖ψHat ξ t‖) volume ∧
        Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * ‖φHat ξ t‖) volume ∧
        AnalyticOnNhd ℝ (fun x ↦ ψ x t) Set.univ ∧
        AnalyticOnNhd ℝ (fun x ↦ φ x t) Set.univ := by
    intro δ
    have ht_cc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have hδ : 0 < δ := mul_pos hc (lt_min ht.1 (sub_pos.mpr ht.2))
    have hw_exp (ξ : Plane) : fbDecayWeight c T ξ t ≤ 2 * Real.exp (-δ * ‖ξ‖) := by
      rw [fbDecayWeight_def]
      have he1 : Real.exp (-c * ‖ξ‖ * t) ≤ Real.exp (-δ * ‖ξ‖) := by
        rw [show -c * ‖ξ‖ * t = -(c * ‖ξ‖ * t) by ring,
          show -δ * ‖ξ‖ = -(c * ‖ξ‖ * min t (T - t)) by dsimp [δ]; ring]
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_left _ _)
          (mul_nonneg hc.le (norm_nonneg ξ))))
      have he2 : Real.exp (-c * ‖ξ‖ * (T - t)) ≤ Real.exp (-δ * ‖ξ‖) := by
        rw [show -c * ‖ξ‖ * (T - t) = -(c * ‖ξ‖ * (T - t)) by ring,
          show -δ * ‖ξ‖ = -(c * ‖ξ‖ * min t (T - t)) by dsimp [δ]; ring]
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_right _ _)
          (mul_nonneg hc.le (norm_nonneg ξ))))
      linarith
    have hsum_exp (ξ : Plane) : ‖ψHat ξ t‖ + ‖ξ‖ * ‖φHat ξ t‖ ≤
        2 * M * Real.exp (-δ * ‖ξ‖) := by
      have hp1 : 1 ≤ (1 + ‖ξ‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg ξ])
      have h1 := (le_mul_of_one_le_left (by positivity) hp1).trans (hdec_g t ht_cc ξ)
      rw [show ‖gHat ξ t‖ = ‖ξ‖ * ‖φHat ξ t‖ from norm_gmul ξ (φHat ξ t)] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left (hw_exp ξ) hM).trans_eq (by ring))
    have hΨ_ed : ExpDecay δ (fun ξ ↦ ψHat ξ t) :=
      ⟨hψ_cs t ht_cc, hψ_m t ht_cc, 2 * M, by positivity, fun ξ ↦
        (le_add_of_nonneg_right (by positivity)).trans (hsum_exp ξ)⟩
    have hGj_ed (j : Fin 2) : ExpDecay δ (fun ξ ↦ I * (ξ j : ℂ) * φHat ξ t) :=
      ⟨(hφ_cs t ht_cc).mul_I_coord j,
        ((by fun_prop : Continuous fun ξ : Plane ↦ I * (ξ j : ℂ)).aestronglyMeasurable).mul
          (hφ_m t ht_cc),
        2 * M, by positivity, fun ξ ↦ by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (abs_c_le ξ j) (norm_nonneg _)).trans
            ((le_add_of_nonneg_left (norm_nonneg _)).trans (hsum_exp ξ))⟩
    have hφ2_int : Integrable (fun ξ : Plane ↦ ‖ξ‖ ^ 2 * ‖φHat ξ t‖) volume := by
      refine ((integrable_pow_mul_exp_neg hδ 1).const_mul (2 * M)).mono'
        ((continuous_norm.pow 2).aestronglyMeasurable.mul (hφ_m t ht_cc).norm)
        (Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity), pow_one]
      have h1 : ‖ξ‖ * ‖φHat ξ t‖ ≤ 2 * M * Real.exp (-δ * ‖ξ‖) :=
        (le_add_of_nonneg_left (norm_nonneg _)).trans (hsum_exp ξ)
      calc ‖ξ‖ ^ 2 * ‖φHat ξ t‖ = ‖ξ‖ * (‖ξ‖ * ‖φHat ξ t‖) := by ring
        _ ≤ ‖ξ‖ * (2 * M * Real.exp (-δ * ‖ξ‖)) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg ξ)
        _ = 2 * M * (‖ξ‖ * Real.exp (-δ * ‖ξ‖)) := by ring
    have he_psi : Integrable (fun ξ : Plane ↦ Real.exp ((δ / 2) * ‖ξ‖) * ‖ψHat ξ t‖) volume := by
      refine ((integrable_pow_mul_exp_neg (half_pos hδ) 0).const_mul (2 * M)).mono'
        (((Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
          (hψ_m t ht_cc).norm) (Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity), pow_zero, one_mul]
      have h1 : ‖ψHat ξ t‖ ≤ 2 * M * Real.exp (-δ * ‖ξ‖) :=
        (le_add_of_nonneg_right (by positivity)).trans (hsum_exp ξ)
      calc Real.exp ((δ / 2) * ‖ξ‖) * ‖ψHat ξ t‖
          ≤ Real.exp ((δ / 2) * ‖ξ‖) * (2 * M * Real.exp (-δ * ‖ξ‖)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = 2 * M * (Real.exp ((δ / 2) * ‖ξ‖) * Real.exp (-δ * ‖ξ‖)) := by ring
        _ = 2 * M * Real.exp (-(δ / 2) * ‖ξ‖) := by
            rw [← Real.exp_add]; congr 2; ring
    have he_phi : Integrable (fun ξ : Plane ↦ Real.exp ((δ / 2) * ‖ξ‖) * ‖φHat ξ t‖) volume := by
      have hloc : IntegrableOn (fun ξ : Plane ↦ Real.exp ((δ / 2) * ‖ξ‖) * ‖φHat ξ t‖)
          (closedBall (0 : Plane) 1) volume := by
        refine ((hint_all t ht_cc).2.1.norm.const_mul (Real.exp (δ / 2))).integrableOn.mono'
          (((Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
            (hφ_m t ht_cc).norm).restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
        have hle : ‖ξ‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hξ
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) (le_refl _)
          (norm_nonneg _) (Real.exp_pos _).le
      have hfar : IntegrableOn (fun ξ : Plane ↦ Real.exp ((δ / 2) * ‖ξ‖) * ‖φHat ξ t‖)
          (closedBall (0 : Plane) 1)ᶜ volume := by
        refine ((integrable_pow_mul_exp_neg (half_pos hδ) 0).const_mul
            (2 * M)).integrableOn.mono'
          (((Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
            (hφ_m t ht_cc).norm).restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with ξ hξ
        have hgt : 1 ≤ ‖ξ‖ := by
          have hnot : ¬ ‖ξ‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hξ
          linarith
        rw [Real.norm_of_nonneg (by positivity), pow_zero, one_mul]
        have h1 : ‖φHat ξ t‖ ≤ 2 * M * Real.exp (-δ * ‖ξ‖) :=
          (le_mul_of_one_le_left (norm_nonneg _) hgt).trans
            ((le_add_of_nonneg_left (norm_nonneg _)).trans (hsum_exp ξ))
        calc Real.exp ((δ / 2) * ‖ξ‖) * ‖φHat ξ t‖
            ≤ Real.exp ((δ / 2) * ‖ξ‖) * (2 * M * Real.exp (-δ * ‖ξ‖)) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = 2 * M * Real.exp (-(δ / 2) * ‖ξ‖) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      refine integrableOn_univ.mp ?_
      rw [← Set.union_compl_self (closedBall (0 : Plane) 1)]
      exact integrableOn_union.mpr ⟨hloc, hfar⟩
    rw [hψ_eq_Icc ht_cc, hφ_eq_Icc ht_cc]
    exact ⟨hδ, hΨ_ed, hGj_ed 0, hGj_ed 1, expDecay_integrable_norm_mul hδ hΨ_ed,
      expDecay_integrable_pow hδ hΨ_ed 2, hφ2_int,
      analyticOnNhd_fourierInvHatReal (hint_all t ht_cc).1 ⟨δ / 2, half_pos hδ, he_psi⟩,
      analyticOnNhd_fourierInvHatReal (hint_all t ht_cc).2.1 ⟨δ / 2, half_pos hδ, he_phi⟩⟩
  have htd {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) (x : Plane) :
      HasDerivAt (ψ x)
        (fourierInvHatReal (fun ξ ↦
          (linearSymbolSigma ρm ρbar σ ξ *ᵥ ![ψHat ξ t₀, φHat ξ t₀] +
            ![nl1Hat ρm ρbar ψHat gHat ξ t₀,
              nl2HatGen ρm ρbar cPsiSq ψHat gHat ξ t₀]) 0) x) t₀ ∧
      HasDerivAt (φ x)
        (fourierInvHatReal (fun ξ ↦
          (linearSymbolSigma ρm ρbar σ ξ *ᵥ ![ψHat ξ t₀, φHat ξ t₀] +
            ![nl1Hat ρm ρbar ψHat gHat ξ t₀,
              nl2HatGen ρm ρbar cPsiSq ψHat gHat ξ t₀]) 1) x) t₀ := by
    let s : Set ℝ := Ioo (t₀ / 2) ((t₀ + T) / 2)
    have hs_nhds : s ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith [ht₀.1]) (by linarith [ht₀.2])
    have hs_sub : s ⊆ Ioo 0 T := fun t ht ↦ ⟨by linarith [ht₀.1, ht.1], by linarith [ht₀.2, ht.2]⟩
    let τ₀ : ℝ := min (t₀ / 2) ((T - t₀) / 2)
    have hτ₀ : 0 < τ₀ := lt_min (half_pos ht₀.1) (half_pos (sub_pos.mpr ht₀.2))
    let δ₀ : ℝ := c * τ₀
    have hδ₀ : 0 < δ₀ := mul_pos hc hτ₀
    have hw_s {t : ℝ} (ht : t ∈ s) (ξ : Plane) :
        fbDecayWeight c T ξ t ≤ 2 * Real.exp (-δ₀ * ‖ξ‖) := by
      rw [fbDecayWeight_def]
      have he1 : Real.exp (-c * ‖ξ‖ * t) ≤ Real.exp (-δ₀ * ‖ξ‖) := by
        have ht1 : τ₀ ≤ t := (min_le_left _ _).trans ht.1.le
        rw [show -c * ‖ξ‖ * t = -(c * ‖ξ‖ * t) by ring,
          show -δ₀ * ‖ξ‖ = -(c * ‖ξ‖ * τ₀) by dsimp [δ₀]; ring]
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht1
          (mul_nonneg hc.le (norm_nonneg ξ))))
      have he2 : Real.exp (-c * ‖ξ‖ * (T - t)) ≤ Real.exp (-δ₀ * ‖ξ‖) := by
        have ht2 : τ₀ ≤ T - t := (min_le_right _ _).trans (by linarith [ht.2])
        rw [show -c * ‖ξ‖ * (T - t) = -(c * ‖ξ‖ * (T - t)) by ring,
          show -δ₀ * ‖ξ‖ = -(c * ‖ξ‖ * τ₀) by dsimp [δ₀]; ring]
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht2
          (mul_nonneg hc.le (norm_nonneg ξ))))
      linarith
    let D0 (ξ : Plane) (t : ℝ) : ℂ :=
      (linearSymbolSigma ρm ρbar σ ξ *ᵥ ![ψHat ξ t, φHat ξ t] +
        ![nl1Hat ρm ρbar ψHat gHat ξ t, nl2HatGen ρm ρbar cPsiSq ψHat gHat ξ t]) 0
    let D1 (ξ : Plane) (t : ℝ) : ℂ :=
      (linearSymbolSigma ρm ρbar σ ξ *ᵥ ![ψHat ξ t, φHat ξ t] +
        ![nl1Hat ρm ρbar ψHat gHat ξ t, nl2HatGen ρm ρbar cPsiSq ψHat gHat ξ t]) 1
    have ht₀_cc : t₀ ∈ Icc 0 T := ⟨ht₀.1.le, ht₀.2.le⟩
    have hD0_m : AEStronglyMeasurable (fun ξ ↦ D0 ξ t₀) volume := by
      have hnl0_m := (hnl_sp t₀ ht₀_cc).1
      have hnl1_m := (hnl_sp t₀ ht₀_cc).2.1
      have hF1_m : AEStronglyMeasurable
          (fun ξ : Plane ↦ nl1Hat ρm ρbar ψHat gHat ξ t₀) volume :=
        (((by fun_prop : Continuous fun ξ : Plane ↦ I * (ξ 0 : ℂ)).aestronglyMeasurable.mul hnl0_m
          ).add ((by fun_prop : Continuous fun ξ : Plane ↦ I * (ξ 1 : ℂ)
            ).aestronglyMeasurable.mul hnl1_m)).congr
          (Eventually.of_forall fun ξ ↦ (nl1Hat_apply ρm ρbar ψHat gHat ξ t₀).symm)
      have hsym0_m : AEStronglyMeasurable (fun ξ : Plane ↦
          (linearSymbolSigma ρm ρbar σ ξ *ᵥ ![ψHat ξ t₀, φHat ξ t₀]) 0) volume := by
        have h1 : AEStronglyMeasurable (fun ξ : Plane ↦
            (I * ((f0 - 2 * ρbar : ℝ) : ℂ) * (ξ 0 : ℂ) - ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
              ψHat ξ t₀) volume :=
          (by fun_prop : Continuous fun ξ : Plane ↦
            I * ((f0 - 2 * ρbar : ℝ) : ℂ) * (ξ 0 : ℂ) -
              ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)).aestronglyMeasurable.mul (hψ_m t₀ ht₀_cc)
        have h2 : AEStronglyMeasurable (fun ξ : Plane ↦
            (-((ρbar * f0 ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * φHat ξ t₀) volume :=
          (by fun_prop : Continuous fun ξ : Plane ↦
            -((ρbar * f0 ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)).aestronglyMeasurable.mul
            (hφ_m t₀ ht₀_cc)
        refine (h1.add h2).congr (Eventually.of_forall fun ξ ↦ ?_)
        simp only [linearSymbolSigma_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, f0]
        push_cast; ring
      exact (hsym0_m.add hF1_m).congr (Eventually.of_forall fun _ ↦ rfl)
    have hD1_m : AEStronglyMeasurable (fun ξ ↦ D1 ξ t₀) volume := by
      have hnl2_m := (hnl_sp t₀ ht₀_cc).2.2.1
      have hsym1_m : AEStronglyMeasurable (fun ξ : Plane ↦
          (linearSymbolSigma ρm ρbar σ ξ *ᵥ ![ψHat ξ t₀, φHat ξ t₀]) 1) volume := by
        have h1 : AEStronglyMeasurable (fun ξ : Plane ↦
            (-((1 / f0 : ℝ) : ℂ)) * ψHat ξ t₀) volume :=
          (measurable_const (a := -((1 / f0 : ℝ) : ℂ))).aestronglyMeasurable.mul (hψ_m t₀ ht₀_cc)
        have h2 : AEStronglyMeasurable (fun ξ : Plane ↦
            (I * (f0 : ℂ) * (ξ 0 : ℂ) + ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * φHat ξ t₀) volume :=
          (by fun_prop : Continuous fun ξ : Plane ↦
            I * (f0 : ℂ) * (ξ 0 : ℂ) + ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)).aestronglyMeasurable.mul
            (hφ_m t₀ ht₀_cc)
        refine (h1.add h2).congr (Eventually.of_forall fun ξ ↦ ?_)
        simp only [linearSymbolSigma_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, f0]
      exact (hsym1_m.add hnl2_m).congr (Eventually.of_forall fun _ ↦ rfl)
    let C1_coef : ℝ := 2 * M * (|f0 - 2 * ρbar| + ρbar * f0 ^ 2) + 4 * M_nl
    let C2_coef : ℝ := 2 * M * σ
    let b0 : Plane → ℝ := fun ξ ↦
      C1_coef * (‖ξ‖ ^ 1 * Real.exp (-δ₀ * ‖ξ‖)) + C2_coef * (‖ξ‖ ^ 2 * Real.exp (-δ₀ * ‖ξ‖))
    have hb0_int : Integrable b0 volume :=
      ((integrable_pow_mul_exp_neg hδ₀ 1).const_mul C1_coef).add
        ((integrable_pow_mul_exp_neg hδ₀ 2).const_mul C2_coef)
    have hD0_bd : ∀ t ∈ s, ∀ ξ : Plane, ‖D0 ξ t‖ ≤ b0 ξ := fun t ht ξ ↦ by
      have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self (hs_sub ht)
      have hw := hw_s ht ξ
      have hp1 : 1 ≤ (1 + ‖ξ‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg ξ])
      have hsum : ‖ψHat ξ t‖ + ‖ξ‖ * ‖φHat ξ t‖ ≤ 2 * M * Real.exp (-δ₀ * ‖ξ‖) := by
        have h1 := (le_mul_of_one_le_left (by positivity) hp1).trans (hdec_g t ht_cc ξ)
        rw [show ‖gHat ξ t‖ = ‖ξ‖ * ‖φHat ξ t‖ from norm_gmul ξ (φHat ξ t)] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left hw hM).trans_eq (by ring))
      have hψ_e : ‖ψHat ξ t‖ ≤ 2 * M * Real.exp (-δ₀ * ‖ξ‖) :=
        (le_add_of_nonneg_right (by positivity)).trans hsum
      have hφ_e : ‖ξ‖ * ‖φHat ξ t‖ ≤ 2 * M * Real.exp (-δ₀ * ‖ξ‖) :=
        (le_add_of_nonneg_left (norm_nonneg _)).trans hsum
      have hnl0_e : ‖nl1Flux0 ρm ρbar ψHat gHat ξ t‖ ≤ 2 * M_nl * Real.exp (-δ₀ * ‖ξ‖) :=
        ((le_mul_of_one_le_left (norm_nonneg _) hp1).trans ((hnl_sp t ht_cc).2.2.2 ξ).1).trans
          ((mul_le_mul_of_nonneg_left hw hM_nl).trans_eq (by ring))
      have hnl1_e : ‖nl1Flux1 ρm ρbar ψHat gHat ξ t‖ ≤ 2 * M_nl * Real.exp (-δ₀ * ‖ξ‖) :=
        ((le_mul_of_one_le_left (norm_nonneg _) hp1).trans ((hnl_sp t ht_cc).2.2.2 ξ).2.1).trans
          ((mul_le_mul_of_nonneg_left hw hM_nl).trans_eq (by ring))
      have hF1_e : ‖nl1Hat ρm ρbar ψHat gHat ξ t‖ ≤
          4 * M_nl * (‖ξ‖ ^ 1 * Real.exp (-δ₀ * ‖ξ‖)) :=
        (norm_nl1Hat_le ρm ρbar ψHat gHat ξ t).trans
          ((mul_le_mul_of_nonneg_left (add_le_add hnl0_e hnl1_e) (norm_nonneg ξ)).trans_eq
            (by ring))
      have hsym0_eq : (linearSymbolSigma ρm ρbar σ ξ *ᵥ ![ψHat ξ t, φHat ξ t]) 0 =
          I * ((f0 - 2 * ρbar : ℝ) : ℂ) * (ξ 0 : ℂ) * ψHat ξ t -
            ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * ψHat ξ t -
            ((ρbar * f0 ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) * φHat ξ t := by
        simp only [linearSymbolSigma_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, f0]
        push_cast; ring
      have hsym0_le : ‖(linearSymbolSigma ρm ρbar σ ξ *ᵥ ![ψHat ξ t, φHat ξ t]) 0‖ ≤
          |f0 - 2 * ρbar| * ‖ξ‖ * (2 * M * Real.exp (-δ₀ * ‖ξ‖)) +
            σ * ‖ξ‖ ^ 2 * (2 * M * Real.exp (-δ₀ * ‖ξ‖)) +
            ρbar * f0 ^ 2 * ‖ξ‖ * (2 * M * Real.exp (-δ₀ * ‖ξ‖)) := by
        rw [hsym0_eq]
        refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (le_refl _))).trans ?_
        refine add_le_add (add_le_add ?_ ?_) ?_
        · rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_c_le ξ 0) (abs_nonneg _)) hψ_e
            (norm_nonneg _) (by positivity)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left hψ_e (by positivity)
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          calc ρbar * f0 ^ 2 * ‖ξ‖ ^ 2 * ‖φHat ξ t‖
              = ρbar * f0 ^ 2 * ‖ξ‖ * (‖ξ‖ * ‖φHat ξ t‖) := by ring
            _ ≤ ρbar * f0 ^ 2 * ‖ξ‖ * (2 * M * Real.exp (-δ₀ * ‖ξ‖)) :=
                mul_le_mul_of_nonneg_left hφ_e (by positivity)
      change ‖(linearSymbolSigma ρm ρbar σ ξ *ᵥ ![ψHat ξ t, φHat ξ t]) 0 +
        nl1Hat ρm ρbar ψHat gHat ξ t‖ ≤ b0 ξ
      exact ((norm_add_le _ _).trans (add_le_add hsym0_le hF1_e)).trans_eq
        (by dsimp [b0, C1_coef, C2_coef]; ring)
    have hb1_int : Integrable (fun ξ : Plane ↦ C_dφ * (1 / (1 + ‖ξ‖) ^ 3)) volume :=
      (integrable_inv_one_add_norm_pow (k := 3) le_rfl).const_mul C_dφ
    have hhd0 := hasDerivAt_time_fourierInvHatReal hs_nhds
      (fun t ht ↦ hψ_m t (Ioo_subset_Icc_self (hs_sub ht))) (hint_all t₀ ht₀_cc).1 hD0_m hb0_int
      hD0_bd (fun ξ t ht ↦ (hd_pair ξ t (hs_sub ht)).1) x
    have hhd1 := hasDerivAt_time_fourierInvHatReal hs_nhds
      (fun t ht ↦ hφ_m t (Ioo_subset_Icc_self (hs_sub ht))) (hint_all t₀ ht₀_cc).2.1 hD1_m hb1_int
      (fun t ht ξ ↦ (hdφ_bd ξ t (Ioo_subset_Icc_self (hs_sub ht))).trans_eq (mul_one_div _ _).symm)
      (fun ξ t ht ↦ (hd_pair ξ t (hs_sub ht)).2) x
    refine ⟨hhd0.congr_of_eventuallyEq (Eventually.mono hs_nhds fun t ht ↦ ?_),
      hhd1.congr_of_eventuallyEq (Eventually.mono hs_nhds fun t ht ↦ ?_)⟩
    · exact ite_eq_left_iff.mpr fun h ↦ absurd (Ioo_subset_Icc_self (hs_sub ht)) h
    · exact ite_eq_left_iff.mpr fun h ↦ absurd (Ioo_subset_Icc_self (hs_sub ht)) h
  refine ⟨?_, fun t ht ↦ ⟨(hexp_slice ht).2.2.2.2.2.2.2.1, (hexp_slice ht).2.2.2.2.2.2.2.2⟩,
    hint_all⟩
  refine
    { contDiff_ψ := fun t ht ↦ by
        rw [hψ_eq_Icc ⟨ht.1.le, ht.2.le⟩]
        exact contDiff_two_fourierInvHatReal (hint_all t ⟨ht.1.le, ht.2.le⟩).1
          (hexp_slice ht).2.2.2.2.1 (hexp_slice ht).2.2.2.2.2.1
      contDiff_φ := fun t ht ↦ by
        rw [hφ_eq_Icc ⟨ht.1.le, ht.2.le⟩]
        exact contDiff_two_fourierInvHatReal (hint_all t ⟨ht.1.le, ht.2.le⟩).2.1
          (hint_all t ⟨ht.1.le, ht.2.le⟩).2.2 (hexp_slice ht).2.2.2.2.2.2.1
      diff_φ := fun t ht ↦ by
        rw [hφ_eq_Icc ht]
        exact differentiable_fourierInvHatReal (hint_all t ht).2.1 (hint_all t ht).2.2
      cont_t_ψ := fun x ↦ (continuousOn_time_fourierInvHatReal hψ_cont hψ_m
        ⟨_, (integrable_inv_one_add_norm_pow (k := 3) le_rfl).const_mul (2 * M), hψ_unif⟩ x).congr
        fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
      cont_t_φ := fun x ↦ (continuousOn_time_fourierInvHatReal hφ_cont hφ_m
        ⟨_, hφT_hat.norm.add ((integrable_inv_one_add_norm_pow (k := 3) le_rfl).const_mul
          (C_dφ * T)), hφ_unif⟩ x).congr
        fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
      diff_t_ψ := fun x t ht ↦ (htd ht x).1.differentiableAt
      diff_t_φ := fun x t ht ↦ (htd ht x).2.differentiableAt
      eq_ψ := fun x t ht ↦ by
        have ht_cc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
        obtain ⟨hδ, hΨ_ed, hG0_ed, hG1_ed, hψ1_i, hψ2_i, hφ2_i, _, _⟩ := hexp_slice ht
        obtain ⟨hψ0_i, hφ0_i, hφ1_i⟩ := hint_all t ht_cc
        rw [(htd ht x).1.deriv, hψ_eq_Icc ht_cc, hφ_eq_Icc ht_cc,
          partialX_fourierInvHatReal hψ0_i hψ1_i x,
          laplacian_fourierInvHatReal hφ0_i hφ1_i hφ2_i x,
          laplacian_fourierInvHatReal hψ0_i hψ1_i hψ2_i x,
          nl1_fourierInvHatReal_eq hδ hΨ_ed hφ0_i hG0_ed hG1_ed x]
        rw [← fourierInvHatReal_const_real_mul (f0 - 2 * ρbar),
          ← fourierInvHatReal_const_real_mul (ρbar * f0 ^ 2),
          ← fourierInvHatReal_const_real_mul σ]
        have hi_px : Integrable (fun ξ : Plane ↦
            ((f0 - 2 * ρbar : ℝ) : ℂ) * (I * (ξ 0 : ℂ) * ψHat ξ t)) volume :=
          (hψ1_i.const_mul |f0 - 2 * ρbar|).mono'
            (measurable_const.aestronglyMeasurable.mul
              (((by fun_prop : Continuous fun ξ : Plane ↦ I * (ξ 0 : ℂ)).aestronglyMeasurable).mul
                (hψ_m t ht_cc)))
            (Eventually.of_forall fun ξ ↦ by
              simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (abs_c_le ξ 0) (norm_nonneg _)) (abs_nonneg _))
        have hi_lφ : Integrable (fun ξ : Plane ↦
            ((ρbar * f0 ^ 2 : ℝ) : ℂ) * (-(((‖ξ‖ ^ 2 : ℝ) : ℂ)) * φHat ξ t)) volume :=
          (hφ2_i.const_mul |ρbar * f0 ^ 2|).mono'
            (measurable_const.aestronglyMeasurable.mul
              (((by fun_prop : Continuous fun ξ : Plane ↦
                -(((‖ξ‖ ^ 2 : ℝ) : ℂ))).aestronglyMeasurable).mul (hφ_m t ht_cc)))
            (Eventually.of_forall fun ξ ↦ by
              simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (sq_nonneg ‖ξ‖)]
              rw [← abs_mul])
        have hi_lψ : Integrable (fun ξ : Plane ↦
            (σ : ℂ) * (-(((‖ξ‖ ^ 2 : ℝ) : ℂ)) * ψHat ξ t)) volume :=
          (hψ2_i.const_mul |σ|).mono'
            (measurable_const.aestronglyMeasurable.mul
              (((by fun_prop : Continuous fun ξ : Plane ↦
                -(((‖ξ‖ ^ 2 : ℝ) : ℂ))).aestronglyMeasurable).mul (hψ_m t ht_cc)))
            (Eventually.of_forall fun ξ ↦ by
              simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (sq_nonneg ‖ξ‖)]
              exact le_rfl)
        have hw_nl8 (ξ : Plane) : fbDecayWeight c T ξ t ≤
            2 * Real.exp (-(c * min t (T - t) / 8) * ‖ξ‖) := by
          rw [fbDecayWeight_def]
          have hcξ : 0 ≤ c * ‖ξ‖ := mul_nonneg hc.le (norm_nonneg ξ)
          have hm1 : c * ‖ξ‖ * min t (T - t) ≤ c * ‖ξ‖ * t :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hcξ
          have hm2 : c * ‖ξ‖ * min t (T - t) ≤ c * ‖ξ‖ * (T - t) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hcξ
          have hm0 : 0 ≤ c * ‖ξ‖ * min t (T - t) :=
            mul_nonneg hcξ (le_min ht.1.le (sub_nonneg.mpr ht.2.le))
          have he1 : Real.exp (-c * ‖ξ‖ * t) ≤
              Real.exp (-(c * min t (T - t) / 8) * ‖ξ‖) :=
            Real.exp_le_exp.mpr (by linarith)
          have he2 : Real.exp (-c * ‖ξ‖ * (T - t)) ≤
              Real.exp (-(c * min t (T - t) / 8) * ‖ξ‖) :=
            Real.exp_le_exp.mpr (by linarith)
          linarith
        have hg_cs (ν : Plane) (j : Fin 2) : star (gHat ν t j) = gHat (-ν) t j := by
          dsimp only [gHat]
          rcases fin2 j with rfl | rfl
          · exact (isConjSymm_iff _).mp hG0_ed.1 ν
          · exact (isConjSymm_iff _).mp hG1_ed.1 ν
        have hi_nl1 : Integrable (fun ξ : Plane ↦ nl1Hat ρm ρbar ψHat gHat ξ t) volume := by
          have h0 : Integrable (fun ξ : Plane ↦
              I * (ξ 0 : ℂ) * nl1Flux0 ρm ρbar ψHat gHat ξ t) volume := by
            have hed : ExpDecay (c * min t (T - t) / 8)
                (fun ξ ↦ nl1Flux0 ρm ρbar ψHat gHat ξ t) :=
              ⟨(isConjSymm_iff _).mpr fun ξ ↦
                  star_nl1Flux0 (ρm := ρm) (ρbar := ρbar) ((isConjSymm_iff _).mp hΨ_ed.1) hg_cs ξ,
                (hnl_sp t ht_cc).1, 2 * M_nl, by positivity, fun ξ ↦ by
                  have hp1 : 1 ≤ (1 + ‖ξ‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg ξ])
                  exact ((le_mul_of_one_le_left (norm_nonneg _) hp1).trans
                    ((hnl_sp t ht_cc).2.2.2 ξ).1).trans
                    ((mul_le_mul_of_nonneg_left (hw_nl8 ξ) hM_nl).trans_eq (by ring))⟩
            exact (expDecay_integrable_norm_mul (by positivity) hed).mono'
              (((by fun_prop : Continuous fun ξ : Plane ↦ I * (ξ 0 : ℂ)).aestronglyMeasurable).mul
                hed.2.1) (Eventually.of_forall fun ξ ↦ by
                simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
                exact mul_le_mul_of_nonneg_right (abs_c_le ξ 0) (norm_nonneg _))
          have h1 : Integrable (fun ξ : Plane ↦
              I * (ξ 1 : ℂ) * nl1Flux1 ρm ρbar ψHat gHat ξ t) volume := by
            have hed : ExpDecay (c * min t (T - t) / 8)
                (fun ξ ↦ nl1Flux1 ρm ρbar ψHat gHat ξ t) :=
              ⟨(isConjSymm_iff _).mpr fun ξ ↦
                  star_nl1Flux1 (ρm := ρm) (ρbar := ρbar) ((isConjSymm_iff _).mp hΨ_ed.1) hg_cs ξ,
                (hnl_sp t ht_cc).2.1, 2 * M_nl, by positivity, fun ξ ↦ by
                  have hp1 : 1 ≤ (1 + ‖ξ‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg ξ])
                  exact ((le_mul_of_one_le_left (norm_nonneg _) hp1).trans
                    ((hnl_sp t ht_cc).2.2.2 ξ).2.1).trans
                    ((mul_le_mul_of_nonneg_left (hw_nl8 ξ) hM_nl).trans_eq (by ring))⟩
            exact (expDecay_integrable_norm_mul (by positivity) hed).mono'
              (((by fun_prop : Continuous fun ξ : Plane ↦ I * (ξ 1 : ℂ)).aestronglyMeasurable).mul
                hed.2.1) (Eventually.of_forall fun ξ ↦ by
                simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
                exact mul_le_mul_of_nonneg_right (abs_c_le ξ 1) (norm_nonneg _))
          exact (h0.add h1).congr (Eventually.of_forall fun ξ ↦
            (nl1Hat_apply ρm ρbar ψHat gHat ξ t).symm)
        rw [← fourierInvHatReal_add hi_px hi_lφ x,
          ← fourierInvHatReal_add (hi_px.add hi_lφ) hi_lψ x,
          ← fourierInvHatReal_add ((hi_px.add hi_lφ).add hi_lψ) hi_nl1 x]
        congr 1; ext ξ
        simp only [Pi.add_apply, linearSymbolSigma_apply, mulVec, dotProduct, Fin.sum_univ_two,
          Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, f0]
        push_cast; ring
      eq_φ := fun x t ht ↦ by
        have ht_cc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
        obtain ⟨hδ, hΨ_ed, hG0_ed, hG1_ed, _, _, hφ2_i, _, _⟩ := hexp_slice ht
        obtain ⟨hψ0_i, hφ0_i, hφ1_i⟩ := hint_all t ht_cc
        have hψx : ψ x t = fourierInvHatReal (fun ξ ↦ ψHat ξ t) x :=
          congr_fun (hψ_eq_Icc ht_cc) x
        rw [(htd ht x).2.deriv, hψx, hψ_eq_Icc ht_cc, hφ_eq_Icc ht_cc,
          partialX_fourierInvHatReal hφ0_i hφ1_i x,
          laplacian_fourierInvHatReal hφ0_i hφ1_i hφ2_i x,
          nl2Gen_fourierInvHatReal_eq hδ hΨ_ed hφ0_i hG0_ed hG1_ed x]
        have hlin_sub : f0 * fourierInvHatReal (fun ξ ↦ I * (ξ 0 : ℂ) * φHat ξ t) x -
            1 / f0 * fourierInvHatReal (fun ξ ↦ ψHat ξ t) x -
            σ * fourierInvHatReal (fun ξ ↦ -(((‖ξ‖ ^ 2 : ℝ) : ℂ)) * φHat ξ t) x =
            fourierInvHatReal (fun ξ ↦ (f0 : ℂ) * (I * (ξ 0 : ℂ) * φHat ξ t)) x +
              fourierInvHatReal (fun ξ ↦ ((-(1 / f0) : ℝ) : ℂ) * ψHat ξ t) x +
              fourierInvHatReal (fun ξ ↦ ((-σ : ℝ) : ℂ) *
                (-(((‖ξ‖ ^ 2 : ℝ) : ℂ)) * φHat ξ t)) x := by
          rw [fourierInvHatReal_const_real_mul f0, fourierInvHatReal_const_real_mul (-(1 / f0)),
            fourierInvHatReal_const_real_mul (-σ)]; ring
        have hi1 : Integrable (fun ξ : Plane ↦ (f0 : ℂ) * (I * (ξ 0 : ℂ) * φHat ξ t)) volume :=
          (expDecay_integrable hδ hG0_ed).const_mul (f0 : ℂ)
        have hi2 : Integrable (fun ξ : Plane ↦ ((-(1 / f0) : ℝ) : ℂ) * ψHat ξ t) volume :=
          hψ0_i.const_mul _
        have hi3 : Integrable (fun ξ : Plane ↦
            ((-σ : ℝ) : ℂ) * (-(((‖ξ‖ ^ 2 : ℝ) : ℂ)) * φHat ξ t)) volume :=
          (hφ2_i.const_mul |-σ|).mono'
            (measurable_const.aestronglyMeasurable.mul
              (((by fun_prop : Continuous fun ξ : Plane ↦
                -(((‖ξ‖ ^ 2 : ℝ) : ℂ))).aestronglyMeasurable).mul (hφ_m t ht_cc)))
            (Eventually.of_forall fun ξ ↦ by
              simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (sq_nonneg ‖ξ‖)]
              rw [abs_neg])
        have hi4 : Integrable (fun ξ : Plane ↦
            nl2HatGen ρm ρbar cPsiSq ψHat gHat ξ t) volume :=
          ((integrable_inv_one_add_norm_pow (k := 3) le_rfl).const_mul (2 * M_nl)).mono'
            (hnl_sp t ht_cc).2.2.1 (Eventually.of_forall fun ξ ↦ by
              rw [mul_one_div, le_div_iff₀' (ppos ξ 3)]
              exact ((hnl_sp t ht_cc).2.2.2 ξ).2.2.trans
                ((mul_le_mul_of_nonneg_left (fbDecayWeight_le_two hc.le ξ ht_cc) hM_nl).trans_eq
                  (mul_comm _ _)))
        rw [hlin_sub, ← fourierInvHatReal_add hi1 hi2 x,
          ← fourierInvHatReal_add (hi1.add hi2) hi3 x,
          ← fourierInvHatReal_add ((hi1.add hi2).add hi3) hi4 x]
        congr 1; ext ξ
        simp only [Pi.add_apply, linearSymbolSigma_apply, mulVec, dotProduct, Fin.sum_univ_two,
          Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, f0]
        push_cast; ring
      init_ψ := fun x ↦ by
        change (if (0 : ℝ) ∈ Icc 0 T then fourierInvHatReal (fun ξ ↦ ψHat ξ 0) x else 0) = ψ₀ x
        have hhat_int : Integrable (fourierHat (fun y ↦ (ψ₀ y : ℂ))) volume :=
          hψ0_hat.congr (Eventually.of_forall fun ξ ↦ fourierHatReal_apply ψ₀ ξ)
        have hf_eq : (fun ξ ↦ ψHat ξ 0) = fourierHat (fun y ↦ (ψ₀ y : ℂ)) :=
          funext fun ξ ↦ (hinit ξ).trans (fourierHatReal_apply ψ₀ ξ)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, hT.le⟩ h, hf_eq, fourierInvHatReal_apply]
        exact congr_arg Complex.re (fourierInvHat_fourierHat (f := fun y ↦ (ψ₀ y : ℂ))
          (Complex.continuous_ofReal.comp hψ0_cont) (Complex.ofRealCLM.integrable_comp hψ0_int)
          hhat_int x)
      term_φ := fun x ↦ by
        change (if T ∈ Icc 0 T then fourierInvHatReal (fun ξ ↦ φHat ξ T) x else 0) = φT x
        have hhat_int : Integrable (fourierHat (fun y ↦ (φT y : ℂ))) volume :=
          hφT_hat.congr (Eventually.of_forall fun ξ ↦ fourierHatReal_apply φT ξ)
        have hf_eq : (fun ξ ↦ φHat ξ T) = fourierHat (fun y ↦ (φT y : ℂ)) :=
          funext fun ξ ↦ (hterm ξ).trans (fourierHatReal_apply φT ξ)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hT.le, le_rfl⟩ h, hf_eq, fourierInvHatReal_apply]
        exact congr_arg Complex.re (fourierInvHat_fourierHat (f := fun y ↦ (φT y : ℂ))
          (Complex.continuous_ofReal.comp hdφT.continuous)
          (Complex.ofRealCLM.integrable_comp hφT_int) hhat_int x) }

end Papers.arxiv_2310_06449
