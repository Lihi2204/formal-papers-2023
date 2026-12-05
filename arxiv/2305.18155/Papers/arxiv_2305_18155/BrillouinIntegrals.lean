module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v1), https://arxiv.org/abs/2305.18155v1, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.Defs
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dispersion, Initial Correlator & Brillouin Integrals (`arXiv:2305.18155v1`)

Formalization of Section 2 and Appendix Parts 1–2 of Henkel and Stoimenov,
*Dynamical symmetries in the non-equilibrium dynamics of the directed spherical model*
(`arXiv:2305.18155v1`, *Nucl. Phys. B* **997**, 116379 (2023)):
1. Lattice dispersion symmetry and preferred-direction decomposition (`eq:5`).
2. Kummer initial-correlator duplication formula and Fourier inversion (`eqs. (A.4)–(A.5)`).
3. Kummer's Euler beta-integral formula (13.2.2) and Brillouin-zone Bessel representations
   of `f(t)` and `A(t)` (`eqs. (9), (A.6)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology

section DispersionAndBrillouin

/-- The symmetric lattice dispersion $\omega(\vec{q}) = 2\sum_a (1 - \cos q_a)$ is
nonnegative. -/
theorem dispOmegaSymm_nonneg {d : ℕ} (q : Fin d → ℝ) : 0 ≤ dispOmegaSymm q := by
  rw [dispOmegaSymm_def]
  exact mul_nonneg two_pos.le (Finset.sum_nonneg fun a _ => by linarith [Real.cos_le_one (q a)])

/-- Under $\vec{q} \mapsto -\vec{q}$, the complex dispersion satisfies
$\Omega(\vec{q}) + \Omega(-\vec{q}) = 2\omega(\vec{q})$. -/
theorem dispOmega_add_neg {d : ℕ} (v q : Fin d → ℝ) :
    dispOmega v q + dispOmega v (-q) = 2 * (dispOmegaSymm q : ℂ) := by
  simp only [dispOmega_def, dispOmegaSymm_def, Pi.neg_apply, Real.cos_neg, Real.sin_neg,
    mul_neg, Complex.ofReal_neg, Finset.sum_neg_distrib]
  ring

/-- For the preferred-direction bias $\vec{v} = v\vec{e}_1$, the imaginary part of
$\Omega(\vec{q})$ depends only on $q_0$. -/
theorem dispOmega_preferredBias {d : ℕ} [NeZero d] (v : ℝ) (q : Fin d → ℝ) :
    dispOmega (preferredBias d v) q =
      (dispOmegaSymm q : ℂ) + 2 * Complex.I * ((v * Real.sin (q 0) : ℝ) : ℂ) := by
  rw [dispOmega_def, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; simp [show b.1 ≠ 0 from fun h => hb (Fin.ext h)]
  · intro h; exact False.elim (h (Finset.mem_univ 0))

private def brillouinBox (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d => Set.Icc (-Real.pi) Real.pi

private lemma measurableSet_brillouinBox (d : ℕ) : MeasurableSet (brillouinBox d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

private lemma brillouinBox_preimage (n : ℕ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm ⁻¹' brillouinBox (n + 1) =
      Set.Icc (-Real.pi) Real.pi ×ˢ brillouinBox n := by
  ext ⟨x, w⟩; simp only [Set.mem_preimage, Set.mem_prod, brillouinBox, Set.mem_univ_pi,
    MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
  exact ⟨fun h => ⟨h 0, fun i => h i.succ⟩, fun ⟨hx, hw⟩ i => Fin.cases hx hw i⟩

private lemma setIntegral_brillouinBox_step (d : ℕ) (φ₀ : ℝ → ℝ) (ψ : (Fin d → ℝ) → ℝ) :
    ∫ q in brillouinBox (d + 1), φ₀ (q 0) * ψ (fun i => q i.succ) =
      (∫ x in Set.Icc (-Real.pi) Real.pi, φ₀ x) * ∫ w in brillouinBox d, ψ w := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
      |>.setIntegral_preimage_emb e.symm.measurableEmbedding
      (fun q => φ₀ (q 0) * ψ (fun i => q i.succ)) _,
    brillouinBox_preimage d,
    setIntegral_congr_fun (measurableSet_Icc.prod (measurableSet_brillouinBox d))
      (g := fun p : ℝ × (Fin d → ℝ) => φ₀ p.1 * ψ p.2) (fun ⟨x, w⟩ _ => by
        dsimp only [e]
        simp [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]),
    Measure.volume_eq_prod, setIntegral_prod_mul]

private lemma setIntegral_brillouinBox_prod (d : ℕ) (φ : ℝ → ℝ) :
    ∫ q in brillouinBox d, (∏ a : Fin d, φ (q a)) =
      (∫ x in Set.Icc (-Real.pi) Real.pi, φ x) ^ d := by
  induction d with
  | zero => simp [show brillouinBox 0 = Set.univ from Set.eq_univ_of_forall fun _ i => Fin.elim0 i,
      Measure.real_def, volume_pi]
  | succ n ih =>
    rw [setIntegral_congr_fun (measurableSet_brillouinBox (n + 1))
        (fun q _ => Fin.prod_univ_succ (fun a => φ (q a))),
      setIntegral_brillouinBox_step n φ (fun w => ∏ a : Fin n, φ (w a)), ih, pow_succ']

private lemma exp_neg_two_dispOmegaSymm_eq_prod (d : ℕ) (t : ℝ) (q : Fin d → ℝ) :
    Real.exp (-2 * dispOmegaSymm q * t) =
      ∏ a : Fin d, (Real.exp (-4 * t) * Real.exp (4 * t * Real.cos (q a))) := by
  rw [dispOmegaSymm_def, show -2 * (2 * ∑ a : Fin d, (1 - Real.cos (q a))) * t =
      ∑ a : Fin d, (-4 * t + 4 * t * Real.cos (q a)) by
    simp only [Finset.sum_mul, Finset.mul_sum]; congr 1; ext; ring, Real.exp_sum]
  exact Finset.prod_congr rfl fun _ _ => Real.exp_add _ _

/-- One-dimensional Brillouin integral $\int_{-\pi}^{\pi} e^{-4t + 4t\cos x}\,dx =
2\pi e^{-4t} I_0(4t)$. -/
theorem integral_Icc_pi_exp_mul_cos (t : ℝ) :
    ∫ x in Set.Icc (-Real.pi) Real.pi, Real.exp (-4 * t) * Real.exp (4 * t * Real.cos x) =
      2 * Real.pi * (Real.exp (-4 * t) * Real.besselI 0 (4 * t)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_const_mul]
  simpa using (congrArg (Real.exp (-4 * t) * ·)
    (Real.integral_exp_mul_cos_mul_cos (4 * t) 0)).trans (by ring)

/-- The Brillouin-zone integral `brillouinAuxF d t` equals the Bessel representation
$f(t) = (e^{-4t} I_0(4t))^d$ for all $d \in \mathbb{N}$ and $t \in \mathbb{R}$ (eq. (9)). -/
theorem brillouinAuxF_eq_auxF (d : ℕ) (t : ℝ) : brillouinAuxF d t = auxF d t := by
  rw [brillouinAuxF_def, auxF_def]
  change (2 * Real.pi)⁻¹ ^ d * ∫ q in brillouinBox d, Real.exp (-2 * dispOmegaSymm q * t) = _
  rw [setIntegral_congr_fun (measurableSet_brillouinBox d)
      (fun q _ => exp_neg_two_dispOmegaSymm_eq_prod d t q),
    setIntegral_brillouinBox_prod d (fun x => Real.exp (-4 * t) * Real.exp (4 * t * Real.cos x)),
    integral_Icc_pi_exp_mul_cos, mul_pow, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_pow, one_mul, Real.rpow_natCast]

/-- Legendre duplication formula for the initial-correlator prefactor $c_\alpha$ (eq. (A.5)):
$c_\alpha = \frac{\sqrt{\pi}}{2^\alpha} \frac{\Gamma(1 + \alpha/2)}{\Gamma(1/2 + \alpha/2)}$. -/
theorem kummerInitCoeff_duplication {α : ℝ} (hα : -1 < α) :
    kummerInitCoeff α =
      Real.sqrt Real.pi / (2 : ℝ) ^ α * Real.Gamma (1 + α / 2) / Real.Gamma (1 / 2 + α / 2) := by
  rw [kummerInitCoeff_def, div_eq_mul_inv (Real.sqrt Real.pi)]
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 2 + α / 2)
  rw [show 1 / 2 + α / 2 + 1 / 2 = 1 + α / 2 by ring, show 2 * (1 / 2 + α / 2) = 1 + α by ring,
    show 1 - (1 + α) = -α by ring, Real.rpow_neg zero_le_two] at hdup
  rw [div_eq_div_iff (Real.Gamma_pos_of_pos (by linarith)).ne'
    (Real.Gamma_pos_of_pos (by linarith)).ne']
  linear_combination Real.Gamma (1 + α / 2) * hdup

/-- Normalization $C_0(0) = 1$ of the real-space initial correlator (eq. (A.4)). -/
theorem initCorrSpace_zero {aleph : ℝ} (h0 : -1 < aleph) (h1 : aleph < 1) :
    initCorrSpace aleph 0 = 1 := by
  rw [initCorrSpace_def, Int.cast_zero, abs_zero, zero_add, zero_add, div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
      (Real.Gamma_pos_of_pos (by linarith)).ne')]; ring

private lemma sin_half_pos {q : ℝ} (hq : q ∈ Set.Ioo 0 Real.pi) : 0 < Real.sin (q / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (div_pos hq.1 two_pos) (by linarith [hq.2, Real.pi_pos])

private lemma cos_eq_one_sub_two_sin_sq (q : ℝ) : Real.cos q = 1 - 2 * Real.sin (q / 2) ^ 2 := by
  have h := Real.cos_two_mul (q / 2); rw [show 2 * (q / 2) = q by ring] at h
  linarith [Real.sin_sq_add_cos_sq (q / 2)]

private lemma sin_half_sq_image :
    (fun q : ℝ => Real.sin (q / 2) ^ 2) '' Set.Ioo 0 Real.pi = Set.Ioo 0 1 := by
  ext s; refine ⟨fun ⟨q, hq, h⟩ => h ▸ ⟨sq_pos_of_pos (sin_half_pos hq), by
    have hlt := Real.strictMonoOn_sin ⟨by linarith [hq.1, Real.pi_pos], by linarith [hq.2]⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [hq.2] : q / 2 < Real.pi / 2)
    rw [Real.sin_pi_div_two] at hlt; nlinarith [sin_half_pos hq]⟩, fun ⟨hs0, hs1⟩ => ?_⟩
  have hrt1 : Real.sqrt s < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hs0.le hs1
  have harc := Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg s]) hrt1 le_rfl
  rw [Real.arcsin_one] at harc
  exact ⟨2 * Real.arcsin (Real.sqrt s),
    ⟨by linarith [Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hs0)], by linarith⟩, by
    dsimp only; rw [mul_div_cancel_left₀ _ two_ne_zero,
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg s]) hrt1.le, Real.sq_sqrt hs0.le]⟩

private lemma sin_half_sq_injOn :
    Set.InjOn (fun q : ℝ => Real.sin (q / 2) ^ 2) (Set.Ioo 0 Real.pi) := fun q₁ h₁ q₂ h₂ h => by
  have hsin : Real.sin (q₁ / 2) = Real.sin (q₂ / 2) := by
    nlinarith [sin_half_pos h₁, sin_half_pos h₂]
  linarith [Real.strictMonoOn_sin.injOn ⟨by linarith [h₁.1, Real.pi_pos], by linarith [h₁.2]⟩
    ⟨by linarith [h₂.1, Real.pi_pos], by linarith [h₂.2]⟩ hsin]

private lemma sin_half_sq_abs_deriv_smul (α : ℝ) (h : ℝ → ℝ) {q : ℝ} (hq : q ∈ Set.Ioo 0 Real.pi) :
    |Real.sin (q / 2) * Real.cos (q / 2)| • ((Real.sin (q / 2) ^ 2) ^ ((α - 1) / 2) *
        (1 - Real.sin (q / 2) ^ 2) ^ (-1 / 2 : ℝ) * h (Real.sin (q / 2) ^ 2)) =
      Real.sin (q / 2) ^ α * h (Real.sin (q / 2) ^ 2) := by
  have hs := sin_half_pos hq
  have hc := Real.cos_pos_of_mem_Ioo (x := q / 2)
    ⟨by linarith [hq.1, Real.pi_pos], by linarith [hq.2]⟩
  rw [smul_eq_mul, abs_of_pos (mul_pos hs hc), show 1 - Real.sin (q / 2) ^ 2 = Real.cos (q / 2) ^ 2
      by linarith [Real.sin_sq_add_cos_sq (q / 2)], ← Real.rpow_two (Real.sin (q / 2)),
    ← Real.rpow_mul hs.le, ← Real.rpow_two (Real.cos (q / 2)), ← Real.rpow_mul hc.le,
    show (2 : ℝ) * ((α - 1) / 2) = α - 1 by ring, show (2 : ℝ) * (-1 / 2 : ℝ) = -1 by ring,
    Real.rpow_sub hs, Real.rpow_one, Real.rpow_neg_one]; field_simp [hs.ne', hc.ne']

private lemma hasDerivWithinAt_sin_half_sq (q : ℝ) :
    HasDerivWithinAt (fun x : ℝ => Real.sin (x / 2) ^ 2)
      (Real.sin (q / 2) * Real.cos (q / 2)) (Set.Ioo 0 Real.pi) q :=
  ((((hasDerivAt_id q).div_const 2).sin.pow 2).congr_deriv (by simp; ring)).hasDerivWithinAt

private lemma integral_sin_half_rpow_mul_eq_beta {α : ℝ} (h : ℝ → ℝ) :
    ∫ q in Set.Ioo (0 : ℝ) Real.pi, Real.sin (q / 2) ^ α * h (Real.sin (q / 2) ^ 2) =
      ∫ s in Set.Ioo (0 : ℝ) 1, s ^ ((1 + α) / 2 - 1) * (1 - s) ^ (1 / 2 - 1 : ℝ) * h s := by
  have heq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun q _ => hasDerivWithinAt_sin_half_sq q) sin_half_sq_injOn
    (fun s : ℝ => s ^ ((α - 1) / 2) * (1 - s) ^ (-1 / 2 : ℝ) * h s)
  rw [sin_half_sq_image] at heq
  rw [setIntegral_congr_fun measurableSet_Ioo fun q hq => (sin_half_sq_abs_deriv_smul α h hq).symm,
    ← heq]; exact setIntegral_congr_fun measurableSet_Ioo fun s _ => by ring_nf

private lemma intervalIntegrable_sin_half_rpow {α : ℝ} (hα : -1 < α) :
    IntervalIntegrable (fun q : ℝ => Real.sin (q / 2) ^ α) volume 0 Real.pi :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mpr <|
    ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun q _ => hasDerivWithinAt_sin_half_sq q) sin_half_sq_injOn
      (fun s : ℝ => s ^ ((α - 1) / 2) * (1 - s) ^ (-1 / 2 : ℝ))).mp (by
        rw [sin_half_sq_image]; exact ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff
          (a := (1 + α) / 2) (b := 1 / 2)).mpr ⟨by linarith, by norm_num⟩).congr_fun
          (fun s _ => by ring_nf) measurableSet_Ioo)).congr_fun
      (fun q hq => by simpa using sin_half_sq_abs_deriv_smul α (fun _ => 1) hq) measurableSet_Ioo

private lemma integral_sin_half_rpow_zero {α : ℝ} (hα : -1 < α) :
    ∫ q in (0 : ℝ)..Real.pi, Real.sin (q / 2) ^ α =
      ProbabilityTheory.beta ((1 + α) / 2) (1 / 2) := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  have h1 := integral_sin_half_rpow_mul_eq_beta (α := α) (fun _ => 1); simp only [mul_one] at h1
  rw [h1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by norm_num)

private lemma integral_cos_mul_sin_half_rpow_one {α : ℝ} (hα : -1 < α) :
    ∫ q in (0 : ℝ)..Real.pi, Real.cos q * Real.sin (q / 2) ^ α =
      (-α / (α + 2)) * ProbabilityTheory.beta ((1 + α) / 2) (1 / 2) := by
  have hi {c : ℝ} (hc : 0 < c) : IntegrableOn
      (fun s : ℝ => s ^ (c - 1) * (1 - s) ^ (1 / 2 - 1 : ℝ)) (Set.Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hc, by norm_num⟩
  have hsub : (∫ s in Set.Ioo (0 : ℝ) 1,
        s ^ ((1 + α) / 2 - 1) * (1 - s) ^ (1 / 2 - 1 : ℝ) * (1 - 2 * s)) =
      (∫ s in (0 : ℝ)..1, s ^ ((1 + α) / 2 - 1) * (1 - s) ^ (1 / 2 - 1 : ℝ)) -
        2 * ∫ s in (0 : ℝ)..1, s ^ ((1 + α) / 2 + 1 - 1) * (1 - s) ^ (1 / 2 - 1 : ℝ) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    rw [← integral_const_mul, ← integral_sub (hi (by linarith)) ((hi (by linarith)).const_mul 2)]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs => by
      rw [show (1 + α) / 2 + 1 - 1 = (1 + α) / 2 - 1 + 1 by ring, Real.rpow_add hs.1, Real.rpow_one]
      ring
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo
      (fun q _ => by rw [cos_eq_one_sub_two_sin_sq q, mul_comm]),
    integral_sin_half_rpow_mul_eq_beta (α := α) (fun s => 1 - 2 * s), hsub,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by norm_num),
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by norm_num),
    ProbabilityTheory.beta_add_one_left (by linarith) (by linarith),
    show (1 + α) / 2 + 1 / 2 = (α + 2) / 2 by ring]
  field_simp [(by linarith : α + 2 ≠ 0)]; ring

private lemma sin_half_rpow_recurrence {α : ℝ} (hα : -1 < α) {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) + 1 + α / 2) *
        (∫ q in (0 : ℝ)..Real.pi, Real.cos (((m + 1 : ℕ) : ℝ) * q) * Real.sin (q / 2) ^ α) =
      2 * (m : ℝ) * (∫ q in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * q) * Real.sin (q / 2) ^ α) -
      ((m : ℝ) - 1 - α / 2) *
        (∫ q in (0 : ℝ)..Real.pi, Real.cos (((m - 1 : ℕ) : ℝ) * q) * Real.sin (q / 2) ^ α) := by
  let F : ℝ → ℝ := fun q => 4 * Real.sin ((m : ℝ) * q) * Real.sin (q / 2) ^ (α + 2)
  let F' : ℝ → ℝ := fun q => (2 * (m : ℝ) * Real.cos ((m : ℝ) * q) -
    ((m : ℝ) + 1 + α / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * q) -
    ((m : ℝ) - 1 - α / 2) * Real.cos (((m - 1 : ℕ) : ℝ) * q)) * Real.sin (q / 2) ^ α
  have ii (k : ℕ) : IntervalIntegrable
      (fun q : ℝ => Real.cos ((k : ℝ) * q) * Real.sin (q / 2) ^ α) volume 0 Real.pi :=
    (intervalIntegrable_sin_half_rpow hα).continuousOn_mul (by fun_prop)
  have hF_deriv : ∀ q ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt F (F' q) q := fun q hq => by
    have hs := sin_half_pos hq
    refine ((((hasDerivAt_id q).const_mul (m : ℝ)).sin.const_mul 4).mul
      (((hasDerivAt_id q).div_const 2).sin.rpow_const (p := α + 2) (Or.inl hs.ne'))).congr_deriv ?_
    have hsinq : Real.sin q = 2 * Real.sin (q / 2) * Real.cos (q / 2) := by
      simpa [show 2 * (q / 2) = q by ring] using Real.sin_two_mul (q / 2)
    dsimp only [F']; simp only [id_eq, mul_one, show α + 2 - 1 = α + 1 by ring]
    rw [show ((m + 1 : ℕ) : ℝ) * q = (m : ℝ) * q + q by push_cast; ring,
      show ((m - 1 : ℕ) : ℝ) * q = (m : ℝ) * q - q by rw [Nat.cast_sub hm]; push_cast; ring,
      Real.cos_add, Real.cos_sub, cos_eq_one_sub_two_sin_sq q, hsinq,
      show Real.sin (q / 2) ^ (α + 2) = Real.sin (q / 2) ^ 2 * Real.sin (q / 2) ^ α by
        rw [← Real.rpow_two (Real.sin (q / 2)), show α + 2 = 2 + α by ring, Real.rpow_add hs],
      show Real.sin (q / 2) ^ (α + 1) = Real.sin (q / 2) * Real.sin (q / 2) ^ α by
        rw [show α + 1 = 1 + α by ring, Real.rpow_add hs, Real.rpow_one]]; ring
  have hF_cont : Continuous F := (by fun_prop : Continuous fun q => 4 * Real.sin ((m : ℝ) * q)).mul
    ((by fun_prop : Continuous fun q => Real.sin (q / 2)).rpow_const fun _ => Or.inr (by linarith))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto Real.pi_pos hF_deriv
    ((intervalIntegrable_sin_half_rpow hα).continuousOn_mul (by fun_prop))
    (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [F, mul_zero, Real.sin_zero, zero_mul, Real.sin_nat_mul_pi, sub_zero] at hftc
  simp_rw [show ∀ q, F' q = 2 * (m : ℝ) * (Real.cos ((m : ℝ) * q) * Real.sin (q / 2) ^ α) -
      ((m : ℝ) + 1 + α / 2) * (Real.cos (((m + 1 : ℕ) : ℝ) * q) * Real.sin (q / 2) ^ α) -
      ((m : ℝ) - 1 - α / 2) * (Real.cos (((m - 1 : ℕ) : ℝ) * q) * Real.sin (q / 2) ^ α) by
    intro q; dsimp only [F']; ring] at hftc
  rw [intervalIntegral.integral_sub (((ii m).const_mul _).sub ((ii (m + 1)).const_mul _))
      ((ii (m - 1)).const_mul _),
    intervalIntegral.integral_sub ((ii m).const_mul _) ((ii (m + 1)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc; linarith

private lemma initCorrSpace_step {α : ℝ} (hα1 : -1 < α) (hα0 : α < 0) (k : ℕ) :
    initCorrSpace (α + 1) (k + 1 : ℕ) =
      (((k : ℝ) - α / 2) / ((k : ℝ) + 1 + α / 2)) * initCorrSpace (α + 1) k := by
  simp only [initCorrSpace_def, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1)),
    show (1 - (α + 1)) / 2 = -α / 2 by ring, show (1 + (α + 1)) / 2 = 1 + α / 2 by ring]
  rw [show ((k + 1 : ℕ) : ℝ) + -α / 2 = ((k : ℝ) - α / 2) + 1 by push_cast; ring,
    show ((k + 1 : ℕ) : ℝ) + (1 + α / 2) = ((k : ℝ) + 1 + α / 2) + 1 by push_cast; ring,
    Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith),
    show (k : ℝ) - α / 2 = (k : ℝ) + -α / 2 by ring,
    show (k : ℝ) + 1 + α / 2 = (k : ℝ) + (1 + α / 2) by ring]
  field_simp [(by linarith : (k : ℝ) + (1 + α / 2) ≠ 0),
    (Real.Gamma_pos_of_pos (by linarith : 0 < (k : ℝ) + (1 + α / 2))).ne']

private lemma initCorr_prefactor_mul_beta {α : ℝ} (hα1 : -1 < α) :
    Real.pi⁻¹ * kummerInitCoeff α * (2 : ℝ) ^ α *
      ProbabilityTheory.beta ((1 + α) / 2) (1 / 2) = 1 := by
  rw [kummerInitCoeff_duplication hα1, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
    show (1 + α) / 2 + 1 / 2 = (2 + α) / 2 by ring, show 1 / 2 + α / 2 = (1 + α) / 2 by ring,
    show 1 + α / 2 = (2 + α) / 2 by ring]
  field_simp [Real.pi_ne_zero, (Real.rpow_pos_of_pos zero_lt_two α).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < (2 + α) / 2)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < (1 + α) / 2)).ne']; rw [Real.sq_sqrt Real.pi_pos.le]

private lemma real_initCorrFourier_eq_initCorrSpace_nat {α : ℝ} (hα1 : -1 < α) (hα0 : α < 0)
    (m : ℕ) :
    Real.pi⁻¹ * kummerInitCoeff α * (2 : ℝ) ^ α *
        (∫ q in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * q) * Real.sin (q / 2) ^ α) =
      initCorrSpace (α + 1) m := by
  let I : ℕ → ℝ := fun k => Real.pi⁻¹ * kummerInitCoeff α * (2 : ℝ) ^ α *
    (∫ q in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * q) * Real.sin (q / 2) ^ α)
  have hstep (j : ℕ) : ((j : ℝ) + 1 + α / 2) * initCorrSpace (α + 1) (j + 1 : ℕ) =
      ((j : ℝ) - α / 2) * initCorrSpace (α + 1) j := by
    rw [initCorrSpace_step hα1 hα0 j, ← mul_assoc, mul_div_cancel₀ _ (by linarith)]
  change I m = initCorrSpace (α + 1) m
  induction m using Nat.strong_induction_on with
  | ind m ih => match m with
    | 0 => simp only [I, Nat.cast_zero, zero_mul, Real.cos_zero, one_mul,
        integral_sin_half_rpow_zero hα1, initCorr_prefactor_mul_beta hα1]
           exact (initCorrSpace_zero (by linarith) (by linarith)).symm
    | 1 =>
      have hs := initCorrSpace_step hα1 hα0 0; simp only [Nat.cast_zero, zero_sub, zero_add] at hs
      rw [hs, initCorrSpace_zero (by linarith) (by linarith), mul_one,
        show I 1 = (-α / (α + 2)) * (Real.pi⁻¹ * kummerInitCoeff α * (2 : ℝ) ^ α *
          ProbabilityTheory.beta ((1 + α) / 2) (1 / 2)) by
          simp only [I, Nat.cast_one, one_mul, integral_cos_mul_sin_half_rpow_one hα1]; ring,
        initCorr_prefactor_mul_beta hα1, mul_one, show 1 + α / 2 = (α + 2) / 2 by ring]
      field_simp [(by linarith : α + 2 ≠ 0)]
    | k + 2 =>
      have hr := sin_half_rpow_recurrence hα1 (show 1 ≤ k + 1 by omega)
      rw [show k + 1 - 1 = k by omega] at hr; rw [show k + 2 = (k + 1) + 1 by omega]
      have hrecI : ((k + 1 : ℕ) + 1 + α / 2) * I (k + 1 + 1) =
          2 * ((k + 1 : ℕ) : ℝ) * I (k + 1) - ((k + 1 : ℕ) - 1 - α / 2) * I k := by
        dsimp only [I]; linear_combination (Real.pi⁻¹ * kummerInitCoeff α * (2 : ℝ) ^ α) * hr
      have h1 := hstep (k + 1); have h0 := hstep k
      rw [ih (k + 1) (by omega), ih k (by omega)] at hrecI
      exact mul_left_cancel₀ (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) + 1 + α / 2 ≠ 0)
        (by push_cast at h1 h0 hrecI ⊢; linarith)

private lemma intervalIntegrable_initCorrFourier1D {α : ℝ} (hα : -1 < α) :
    IntervalIntegrable (initCorrFourier1D α) volume (-Real.pi) Real.pi := by
  have hp : IntervalIntegrable (initCorrFourier1D α) volume 0 Real.pi := by
    refine ((intervalIntegrable_sin_half_rpow hα).const_mul
      (kummerInitCoeff α * (2 : ℝ) ^ α)).congr fun q hq => ?_
    rw [Set.uIoc_of_le Real.pi_pos.le] at hq
    rw [initCorrFourier1D_def, abs_of_nonneg hq.1.le, Real.mul_rpow (by norm_num)
      (Real.sin_nonneg_of_nonneg_of_le_pi (div_pos hq.1 two_pos).le
        (by linarith [hq.2, Real.pi_pos]))]; ring
  have hn : IntervalIntegrable (initCorrFourier1D α) volume (-Real.pi) 0 := by
    have h := (hp.comp_sub_left 0).symm; rw [sub_zero, zero_sub] at h
    exact h.congr fun q _ => by simp [initCorrFourier1D_def, abs_neg]
  exact hn.trans hp

private lemma inv_two_pi_mul_integral_initCorrFourier1D {α : ℝ} (hα : -1 < α) {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_even : ∀ x, φ (-x) = φ x) :
    (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, initCorrFourier1D α x * φ x =
      (Real.pi⁻¹ * kummerInitCoeff α * (2 : ℝ) ^ α) *
        ∫ x in (0 : ℝ)..Real.pi, Real.sin (x / 2) ^ α * φ x := by
  have hf := (intervalIntegrable_initCorrFourier1D hα).mul_continuousOn hφ_cont.continuousOn
  have h0 : (0 : ℝ) ∈ Set.uIcc (-Real.pi) Real.pi :=
    Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hsp := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (Set.uIcc_subset_uIcc_left h0)) (hf.mono_set (Set.uIcc_subset_uIcc_right h0))
  have hc := intervalIntegral.integral_comp_neg (fun x => initCorrFourier1D α x * φ x)
    (a := 0) (b := Real.pi)
  simp_rw [neg_zero, initCorrFourier1D_def, abs_neg, hφ_even, ← initCorrFourier1D_def] at hc
  have hin : ∫ x in (0 : ℝ)..Real.pi, initCorrFourier1D α x * φ x =
      kummerInitCoeff α * (2 : ℝ) ^ α * ∫ x in (0 : ℝ)..Real.pi, Real.sin (x / 2) ^ α * φ x := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [initCorrFourier1D_def, abs_of_nonneg hx.1.le, Real.mul_rpow (by norm_num)
      (Real.sin_nonneg_of_nonneg_of_le_pi (div_pos hx.1 two_pos).le
        (by linarith [hx.2, Real.pi_pos]))]; ring
  rw [← hsp, ← hc, ← two_mul, hin]; field_simp [Real.pi_ne_zero]

/-- Fourier inversion of the 1D initial correlator (eqs. (A.4)–(A.5)):
$(2\pi)^{-1} \int_{-\pi}^{\pi} e^{\mathrm{i} q n} \widehat{C}(0, q)\,dq = C_n(0)$. -/
theorem initCorrFourier_eq_initCorrSpace {α : ℝ} (hα1 : -1 < α) (hα0 : α < 0) (n : ℤ) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ q in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (q : ℂ) * (n : ℂ)) * (initCorrFourier1D α q : ℂ) =
      (initCorrSpace (α + 1) n : ℂ) := by
  have hint := intervalIntegrable_initCorrFourier1D hα1
  let fcos : ℝ → ℝ := fun q => initCorrFourier1D α q * Real.cos ((n : ℝ) * q)
  let fsin : ℝ → ℝ := fun q => initCorrFourier1D α q * Real.sin ((n : ℝ) * q)
  have hi {f : ℝ → ℝ} (h : IntervalIntegrable f volume (-Real.pi) Real.pi) :
      IntervalIntegrable (fun q => (f q : ℂ)) volume (-Real.pi) Real.pi :=
    ⟨Complex.ofRealCLM.integrableOn_comp h.1, Complex.ofRealCLM.integrableOn_comp h.2⟩
  have hsplit : (∫ q in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (q : ℂ) * (n : ℂ)) * (initCorrFourier1D α q : ℂ)) =
      ((∫ q in (-Real.pi)..Real.pi, fcos q : ℝ) : ℂ) +
        Complex.I * ((∫ q in (-Real.pi)..Real.pi, fsin q : ℝ) : ℂ) := by
    rw [show (fun q : ℝ => Complex.exp (Complex.I * (q : ℂ) * (n : ℂ)) *
          (initCorrFourier1D α q : ℂ)) = fun q => (fcos q : ℂ) + Complex.I * (fsin q : ℂ) by
        ext q; rw [show Complex.I * (q : ℂ) * (n : ℂ) = (((n : ℝ) * q : ℝ) : ℂ) * Complex.I
          by push_cast; ring, Complex.exp_mul_I]
        simp only [fcos, fsin, Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul]; ring,
      intervalIntegral.integral_add (hi (hint.mul_continuousOn (by fun_prop)))
        ((hi (hint.mul_continuousOn (by fun_prop))).const_mul Complex.I),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  have hsin : ∫ q in (-Real.pi)..Real.pi, fsin q = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi) fsin
    simp_rw [fsin, initCorrFourier1D_def, abs_neg, mul_neg, Real.sin_neg, mul_neg,
      intervalIntegral.integral_neg, ← initCorrFourier1D_def, neg_neg] at h; linarith
  rw [hsplit, hsin, Complex.ofReal_zero, mul_zero, add_zero]; norm_cast
  dsimp only [fcos]
  rw [inv_two_pi_mul_integral_initCorrFourier1D hα1 (φ := fun q => Real.cos ((n : ℝ) * q))
      (by fun_prop) (fun q => by rw [mul_neg, Real.cos_neg]),
    show (∫ q in (0 : ℝ)..Real.pi, Real.sin (q / 2) ^ α * Real.cos ((n : ℝ) * q)) =
      ∫ q in (0 : ℝ)..Real.pi, Real.cos ((n.natAbs : ℝ) * q) * Real.sin (q / 2) ^ α from
      intervalIntegral.integral_congr fun q _ => by
        rcases Int.natAbs_eq n with h | h
        · conv_lhs => rw [h, Int.cast_natCast, mul_comm]
        · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg, mul_comm],
    real_initCorrFourier_eq_initCorrSpace_nat hα1 hα0 n.natAbs]
  simp [initCorrSpace_def]

private lemma confluentHypergeometricCoefficient_eq (a b : ℝ) (n : ℕ) :
    SpecialFunctions.confluentHypergeometricCoefficient a b n =
      (Nat.factorial n : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a *
        ((ascPochhammer ℝ n).eval b)⁻¹ := rfl

/-- Kummer's Euler integral representation (13.2.2) for $0 < a < b$ and $x \in \mathbb{R}$:
${}_1\mathrm{F}_1(a; b; x) =
\mathrm{B}(a, b - a)^{-1} \int_0^1 e^{x u} u^{a - 1} (1 - u)^{b - a - 1}\,du$. -/
theorem confluentHypergeometric_eq_beta_integral {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : ℝ) :
    SpecialFunctions.confluentHypergeometric a b x =
      (ProbabilityTheory.beta a (b - a))⁻¹ *
        ∫ u in (0 : ℝ)..1, Real.exp (x * u) * u ^ (a - 1) * (1 - u) ^ (b - a - 1) := by
  have hb_pos : 0 < b - a := sub_pos.mpr hab
  let g : ℕ → ℝ → ℝ := fun n u =>
    (x ^ n / (n.factorial : ℝ)) * (u ^ (a + n - 1) * (1 - u) ^ (b - a - 1))
  have hg_norm_le (n : ℕ) : (∫⁻ u in Set.Ioo 0 1, ‖g n u‖ₑ) ≤
      ENNReal.ofReal ((|x| ^ n / (n.factorial : ℝ)) * ProbabilityTheory.beta a (b - a)) := by
    let bd : ℝ → ℝ := fun u => (|x| ^ n / (n.factorial : ℝ)) * (u ^ (a - 1) * (1 - u) ^ (b - a - 1))
    have hint0 := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb_pos⟩).const_mul
      (|x| ^ n / (n.factorial : ℝ))
    refine (setLIntegral_mono' measurableSet_Ioo fun u hu => ?_).trans_eq (by
      rw [← ofReal_integral_eq_lintegral_ofReal hint0 (ae_restrict_of_forall_mem measurableSet_Ioo
          fun u hu => mul_nonneg (by positivity) (mul_nonneg (Real.rpow_pos_of_pos hu.1 _).le
            (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _).le)), integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        TauCeti.integral_rpow_mul_one_sub_rpow ha hb_pos])
    rw [← ofReal_norm, Real.norm_eq_abs]; refine ENNReal.ofReal_le_ofReal ?_; dsimp only [g, bd]
    rw [abs_mul, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < n.factorial),
      abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hu.1 _).le
        (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _).le),
      show a + n - 1 = (a - 1) + n by ring, Real.rpow_add hu.1, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (Real.rpow_pos_of_pos hu.1 _).le (pow_le_one₀ hu.1.le hu.2.le))
      (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _).le) (by positivity)
  have hsum_top : (∑' n : ℕ, ∫⁻ u in Set.Ioo 0 1, ‖g n u‖ₑ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hg_norm_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity)
        (ProbabilityTheory.beta_pos ha hb_pos).le)
      ((Real.summable_pow_div_factorial |x|).mul_right _)]
    exact ENNReal.ofReal_ne_top
  have hpt : (fun u : ℝ => ∑' n : ℕ, g n u) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      fun u : ℝ => Real.exp (x * u) * u ^ (a - 1) * (1 - u) ^ (b - a - 1) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => by
      dsimp only; rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, mul_assoc,
        ← (Real.summable_pow_div_factorial (x * u)).tsum_mul_right]
      exact tsum_congr fun n => by
        dsimp only [g]; rw [mul_pow, show a + (n : ℝ) - 1 = (a - 1) + n by ring,
          Real.rpow_add hu.1, Real.rpow_natCast]; ring
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_congr_ae hpt, MeasureTheory.integral_tsum (fun n =>
      ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
        ⟨by linarith, hb_pos⟩).const_mul _).aestronglyMeasurable) hsum_top,
    SpecialFunctions.confluentHypergeometric_eq_tsum, ← tsum_mul_left]
  dsimp only; symm; refine tsum_congr fun n => ?_
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) hb_pos, smul_eq_mul]
  have hg (c : ℝ) (hc : 0 < c) : Real.Gamma (c + n) / Real.Gamma c = (ascPochhammer ℝ n).eval c :=
    Real.Gamma_add_nat_div_Gamma_eq c (fun k => by linarith [Nat.cast_nonneg (α := ℝ) k]) (n := n)
  rw [confluentHypergeometricCoefficient_eq, ProbabilityTheory.beta, ProbabilityTheory.beta,
    show a + n + (b - a) = b + n by ring, show a + (b - a) = b by ring, ← hg a ha, ← hg b
    (by linarith)]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos (by linarith : 0 < b)).ne',
    (Real.Gamma_pos_of_pos hb_pos).ne',
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n] : 0 < b + n)).ne']

/-- Equivalence of the Brillouin-zone integral representation `brillouinAuxA d α t` and
$A(t) = (e^{-4t} I_0(4t))^{d-1} {}_1\mathrm{F}_1((1+\alpha)/2; (2+\alpha)/2; -8t)$
(eq. (A.6)). -/
theorem brillouinAuxA_eq_auxA (d : ℕ) [NeZero d] {α : ℝ} (hα1 : -1 < α) (hα0 : α < 0)
    (t : ℝ) : brillouinAuxA d α t = auxA d α t := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  subst hn; rw [brillouinAuxA_def, auxA_def]
  let φ₀ : ℝ → ℝ := fun x => Real.exp (-4 * t) * Real.exp (4 * t * Real.cos x)
  let φ : ℝ → ℝ := fun x => initCorrFourier1D α x * φ₀ x
  let ψ : (Fin n → ℝ) → ℝ := fun w => ∏ a : Fin n, φ₀ (w a)
  change (2 * Real.pi)⁻¹ ^ (n + 1) * ∫ q in brillouinBox (n + 1),
      initCorrFourier1D α (q 0) * Real.exp (-2 * dispOmegaSymm q * t) = _
  rw [show (∫ q in brillouinBox (n + 1),
        initCorrFourier1D α (q 0) * Real.exp (-2 * dispOmegaSymm q * t)) =
      ∫ q in brillouinBox (n + 1), φ (q 0) * ψ (fun i => q i.succ) from
      setIntegral_congr_fun (measurableSet_brillouinBox (n + 1)) fun q _ => by
        rw [exp_neg_two_dispOmegaSymm_eq_prod (n + 1) t q, Fin.prod_univ_succ]
        dsimp only [φ, φ₀, ψ]; ring,
    setIntegral_brillouinBox_step n φ ψ, setIntegral_brillouinBox_prod n φ₀,
    integral_Icc_pi_exp_mul_cos]
  have hhead : (2 * Real.pi)⁻¹ * ∫ x in Set.Icc (-Real.pi) Real.pi, φ x =
      SpecialFunctions.confluentHypergeometric ((1 + α) / 2) ((2 + α) / 2) (-8 * t) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    dsimp only [φ]
    rw [inv_two_pi_mul_integral_initCorrFourier1D hα1 (by fun_prop) (fun x => by
        dsimp only [φ₀]; rw [Real.cos_neg]),
      intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
      show (∫ x in Set.Ioo (0 : ℝ) Real.pi, Real.sin (x / 2) ^ α * φ₀ x) =
        ∫ x in Set.Ioo (0 : ℝ) Real.pi,
          Real.sin (x / 2) ^ α * Real.exp (-8 * t * Real.sin (x / 2) ^ 2) from
        setIntegral_congr_fun measurableSet_Ioo fun x _ => by
          dsimp only [φ₀]
          rw [← Real.exp_add, show -4 * t + 4 * t * Real.cos x = -8 * t * Real.sin (x / 2) ^ 2 by
            rw [cos_eq_one_sub_two_sin_sq x]; ring],
      integral_sin_half_rpow_mul_eq_beta (α := α) (fun s => Real.exp (-8 * t * s)),
      eq_inv_of_mul_eq_one_left (initCorr_prefactor_mul_beta hα1), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, confluentHypergeometric_eq_beta_integral
        (a := (1 + α) / 2) (b := (2 + α) / 2) (by linarith) (by linarith) (-8 * t),
      show (2 + α) / 2 - (1 + α) / 2 = (1 / 2 : ℝ) by ring]
    congr 1; exact intervalIntegral.integral_congr fun u _ => by ring
  rw [pow_succ', mul_assoc, mul_left_comm _ (∫ x in Set.Icc (-Real.pi) Real.pi, φ x),
    ← mul_assoc ((2 * Real.pi)⁻¹), hhead, ← mul_pow, ← mul_assoc _ (2 * Real.pi),
    inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul,
    show (((n.succ : ℕ) : ℝ) - 1) = (n : ℝ) by simp [Nat.succ_eq_add_one],
    Real.rpow_natCast, mul_comm]

/-- Integrability of $\widehat{C}(0, q_1) e^{-2\omega(\vec{q})t}$ on the $d$-dimensional
Brillouin zone for $-1 < \alpha$. -/
theorem integrableOn_initCorrFourier1D_mul_exp {d : ℕ} [NeZero d] {α : ℝ} (hα1 : -1 < α)
    (t : ℝ) : IntegrableOn (fun q : Fin d → ℝ =>
      initCorrFourier1D α (q 0) * Real.exp (-2 * dispOmegaSymm q * t))
      (Set.pi Set.univ fun _ : Fin d => Set.Icc (-Real.pi) Real.pi) := by
  change IntegrableOn _ (brillouinBox d)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  refine ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    |>.integrableOn_comp_preimage e.symm.measurableEmbedding).mp ?_
  rw [brillouinBox_preimage n]
  have h1 : Integrable (fun x : ℝ => initCorrFourier1D α x *
      (Real.exp (-4 * t) * Real.exp (4 * t * Real.cos x)))
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
    rw [← IntegrableOn, integrableOn_Icc_iff_integrableOn_Ioc]
    exact ((intervalIntegrable_initCorrFourier1D hα1).mul_continuousOn (by fun_prop)).1
  have h2 : Integrable (fun w : Fin n → ℝ => ∏ a : Fin n, Real.exp (-4 * t) *
      Real.exp (4 * t * Real.cos (w a))) (volume.restrict (brillouinBox n)) :=
    (by fun_prop : Continuous fun w : Fin n → ℝ => ∏ a, Real.exp (-4 * t) *
      Real.exp (4 * t * Real.cos (w a))).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have h12 : IntegrableOn (fun p : ℝ × (Fin n → ℝ) =>
      (initCorrFourier1D α p.1 * (Real.exp (-4 * t) * Real.exp (4 * t * Real.cos p.1))) *
        ∏ a : Fin n, Real.exp (-4 * t) * Real.exp (4 * t * Real.cos (p.2 a)))
      (Set.Icc (-Real.pi) Real.pi ×ˢ brillouinBox n) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact h1.mul_prod h2
  exact h12.congr_fun (fun ⟨x, w⟩ _ => by
    dsimp only [Function.comp_def, e]
    rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
      exp_neg_two_dispOmegaSymm_eq_prod (n + 1) t (Fin.cons x w), Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]; ring)
    (measurableSet_Icc.prod (measurableSet_brillouinBox n))

end DispersionAndBrillouin

end Papers.arxiv_2305_18155

end
