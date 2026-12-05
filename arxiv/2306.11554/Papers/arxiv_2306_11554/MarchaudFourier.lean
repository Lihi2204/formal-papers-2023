module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingwei Ma, Yahong Guo, Zhenqiu Zhang,
   "Radial symmetry and Liouville theorem for master equations", arXiv:2306.11554,
   https://arxiv.org/abs/2306.11554. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2306_11554.OperatorProperties
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier Analysis of the One-Sided Marchaud Fractional Derivative

Schwartz-space decay bounds, Fourier symbol identity, scaling, and nonvanishing of the Fourier
multiplier for the right Marchaud fractional derivative $D_{\mathrm{right}}^s$, supporting
Section 4.2 (`\label{4.2}`, Theorem 1.4 `\label{Liouville}`) of Lingwei Ma, Yahong Guo, and
Zhenqiu Zhang, *Radial symmetry and Liouville theorem for master equations* (`arXiv:2306.11554`).

## Main declarations

- `Papers.arxiv_2306_11554.marchaudRightDeriv_schwartz_bound`: pointwise $(1 + |t|)^{-(1+s)}$
  decay bound for $D_{\mathrm{right}}^s \psi(t)$ on Schwartz functions
  $\psi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$.
- `Papers.arxiv_2306_11554.marchaudMultiplier`: Fourier multiplier $m_s(\rho)$ satisfying
  $\mathcal{F}(D_{\mathrm{right}}^s \psi)(\rho) = m_s(\rho) \mathcal{F}(\psi)(\rho)$.
- `Papers.arxiv_2306_11554.fourier_marchaudRightDeriv_eq`: Fourier transform identity for
  $D_{\mathrm{right}}^s$ on $\mathcal{S}(\mathbb{R}, \mathbb{C})$.
- `Papers.arxiv_2306_11554.marchaudMultiplier_scaling`,
  `Papers.arxiv_2306_11554.marchaudMultiplier_re_pos`: homogeneity and strict positivity of
  $\mathrm{Re}(m_s(\pm 1))$.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_11554

open MeasureTheory Metric Set Real Filter Topology
open scoped FourierTransform SchwartzMap

theorem Ioi_zero_eq_Ioo_union_Ici :
    Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 ∪ Set.Ici (1 : ℝ) := by
  ext h; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
  exact ⟨fun h0 ↦ (lt_or_ge h 1).imp (⟨h0, ·⟩) id,
    fun h ↦ h.elim (·.1) (lt_of_lt_of_le zero_lt_one)⟩

theorem marchaudRightDeriv_eq_integral_Ioi (s : ℝ) (ψ : ℝ → ℂ) (t : ℝ) :
    marchaudRightDeriv s ψ t =
      ((1 / |Real.Gamma (-s)| : ℝ) : ℂ) *
        ∫ h in Set.Ioi (0 : ℝ), (ψ t - ψ (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ) := by
  rw [marchaudRightDeriv_def]; congr 1
  have hpre : (fun h : ℝ ↦ t + h) ⁻¹' Set.Ioi t = Set.Ioi (0 : ℝ) := by ext h; simp
  have hmp := (measurePreserving_add_left volume t).setIntegral_preimage_emb
    (Homeomorph.addLeft t).measurableEmbedding
    (fun τ : ℝ ↦ (ψ t - ψ τ) / (((τ - t) ^ (1 + s) : ℝ) : ℂ)) (Set.Ioi t)
  rw [hpre] at hmp; rw [← hmp]
  exact setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ by simp

theorem scale_measurePreserving {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (fun u : ℝ ↦ r • u) volume (ENNReal.ofReal r⁻¹ • volume) := by
  refine ⟨measurable_const_smul r, ?_⟩
  rw [Measure.map_addHaar_smul volume hr.ne', Module.finrank_self, pow_one,
    abs_of_pos (inv_pos.mpr hr)]

private lemma norm_div_rpow_ofReal (z : ℂ) {h : ℝ} (hh : 0 < h) (p : ℝ) :
    ‖z / ((h ^ p : ℝ) : ℂ)‖ = ‖z‖ / h ^ p := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hh.le _)]

private lemma rpow_one_add_s_sub {h s : ℝ} (hh : 0 < h) : h / h ^ (1 + s) = h ^ (-s) := by
  rw [Real.rpow_add hh, Real.rpow_one, Real.rpow_neg hh.le]
  field_simp [hh.ne', (Real.rpow_pos_of_pos hh s).ne']

theorem integrableOn_Ioi_split_rpow {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume)
    {a b C₁ C₂ : ℝ} (ha : -1 < a) (hb : b < -1)
    (h1 : ∀ h ∈ Set.Ioo (0 : ℝ) 1, ‖f h‖ ≤ C₁ * h ^ a)
    (h2 : ∀ h ∈ Set.Ici (1 : ℝ), ‖f h‖ ≤ C₂ * h ^ b) :
    IntegrableOn f (Set.Ioi (0 : ℝ)) := by
  rw [Ioi_zero_eq_Ioo_union_Ici]
  exact IntegrableOn.union
    ((((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr ha).const_mul C₁).mono'
      hf.restrict (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh using h1 h hh))
    ((((integrableOn_Ioi_rpow_of_lt hb zero_lt_one).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul
      C₂).mono' hf.restrict
      (by filter_upwards [ae_restrict_mem measurableSet_Ici] with h hh using h2 h hh))

theorem integrable_one_add_abs_rpow_neg {p : ℝ} (hp : 1 < p) :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-p)) := by
  have hIci : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ (-p)) (Set.Ici 0) := by
    refine IntegrableOn.congr_fun (f := fun t : ℝ ↦ (1 + t) ^ (-p)) ?_
      (fun t ht ↦ by simp [abs_of_nonneg ht]) measurableSet_Ici
    have hpre2 : (fun t : ℝ ↦ 1 + t) ⁻¹' Set.Ici (1 : ℝ) = Set.Ici 0 := by ext t; simp
    rw [← hpre2]
    exact ((measurePreserving_add_left volume 1).integrableOn_comp_preimage
      (Homeomorph.addLeft 1).measurableEmbedding (f := fun u : ℝ ↦ u ^ (-p))).mpr
      ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).congr_set_ae Ioi_ae_eq_Ici.symm)
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi]
  exact IntegrableOn.union
    (by
      have hpre : Neg.neg ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by ext t; simp
      have hneg := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (f := fun t : ℝ ↦ (1 + |t|) ^ (-p))).mpr hIci
      rw [hpre] at hneg; exact hneg.congr_fun (fun t _ ↦ by simp [abs_neg]) measurableSet_Iic)
    (by
      refine IntegrableOn.congr_fun (f := fun t : ℝ ↦ (1 + t) ^ (-p)) ?_
        (fun t ht ↦ by simp [abs_of_pos ht]) measurableSet_Ioi
      have hpre2 : (fun t : ℝ ↦ 1 + t) ⁻¹' Set.Ioi (1 : ℝ) = Set.Ioi 0 := by ext t; simp
      rw [← hpre2]
      exact ((measurePreserving_add_left volume 1).integrableOn_comp_preimage
        (Homeomorph.addLeft 1).measurableEmbedding (f := fun u : ℝ ↦ u ^ (-p))).mpr
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one))

/-- Decay constant in the $(1 + |t|)^{-(1+s)}$ pointwise bound for $D_{\mathrm{right}}^s f(t)$
in terms of $(1 + |x|)^3 \|f(x)\| \le B_0$ and $(1 + |x|)^2 \|f'(x)\| \le B_1$. -/
def marchaudDecayConst (s B₀ B₁ : ℝ) : ℝ :=
  (1 / |Real.Gamma (-s)|) *
    (4 * B₁ / (1 - s) + B₀ / s + 2 ^ (1 + s) * B₀ * ∫ u : ℝ, (1 + |u|) ^ (-(2 - s)))

theorem marchaudDecayConst_def (s B₀ B₁ : ℝ) :
    marchaudDecayConst s B₀ B₁ = (1 / |Real.Gamma (-s)|) *
      (4 * B₁ / (1 - s) + B₀ / s + 2 ^ (1 + s) * B₀ * ∫ u : ℝ, (1 + |u|) ^ (-(2 - s))) := by
  unfold marchaudDecayConst; rfl

theorem norm_marchaudRightDeriv_le_of_decay {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {f : ℝ → ℂ} (hf_diff : ContDiff ℝ 1 f) {B₀ B₁ : ℝ} (hB₀0 : 0 ≤ B₀) (hB₁0 : 0 ≤ B₁)
    (hB₀ : ∀ x : ℝ, (1 + |x|) ^ 3 * ‖f x‖ ≤ B₀)
    (hB₁ : ∀ x : ℝ, (1 + |x|) ^ 2 * ‖deriv f x‖ ≤ B₁) :
    (∀ t : ℝ, IntegrableOn (fun h : ℝ ↦ (f t - f (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ))) ∧
    (∀ t : ℝ, (∫ h in Set.Ioi (0 : ℝ), ‖(f t - f (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ)‖) ≤
      |Real.Gamma (-s)| * marchaudDecayConst s B₀ B₁ * (1 + |t|) ^ (-(1 + s))) ∧
    ∀ t : ℝ, ‖marchaudRightDeriv s f t‖ ≤
      marchaudDecayConst s B₀ B₁ * (1 + |t|) ^ (-(1 + s)) := by
  have hB₀_pt : ∀ x : ℝ, ‖f x‖ ≤ B₀ / (1 + |x|) ^ 3 :=
    fun x ↦ (le_div_iff₀' (by positivity)).mpr (hB₀ x)
  have hB₁_pt : ∀ x : ℝ, ‖deriv f x‖ ≤ B₁ / (1 + |x|) ^ 2 :=
    fun x ↦ (le_div_iff₀' (by positivity)).mpr (hB₁ x)
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ici (1 : ℝ)) := by
    rw [Set.disjoint_left]; intro h h1 h2; simp only [mem_Ioo, mem_Ici] at h1 h2; linarith
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable
      (fun h : ℝ ↦ (f t - f (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ)) volume := fun t ↦
    ((continuous_const.sub (hf_diff.continuous.comp
      (continuous_const.add continuous_id))).measurable.div
      (Complex.measurable_ofReal.comp (measurable_id.pow_const _))).aestronglyMeasurable
  have hpow_t_bound : ∀ t : ℝ, ∀ k : ℕ, 2 ≤ k →
      (1 + |t|)⁻¹ ^ k ≤ (1 + |t|) ^ (-(1 + s)) := fun t k hk ↦ by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [← Real.rpow_natCast _ k, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by linarith)
  have hnear_bound : ∀ t : ℝ,
      IntegrableOn (fun h : ℝ ↦ (f t - f (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ)) (Set.Ioo (0 : ℝ) 1) ∧
      (∫ h in Set.Ioo (0 : ℝ) 1, ‖(f t - f (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ)‖) ≤
        (4 * B₁ / (1 - s)) * (1 + |t|) ^ (-(1 + s)) := by
    intro t; set L : ℝ := 4 * B₁ / (1 + |t|) ^ 2
    have hpt_near : ∀ h ∈ Set.Ioo (0 : ℝ) 1,
        ‖(f t - f (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ)‖ ≤ L * h ^ (-s) := fun h hh ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (C := L)
        (fun u _ ↦ hf_diff.differentiable one_ne_zero u)
        (fun u hu ↦ by
          have : |t| ≤ |u| + 1 := by
            rcases le_or_gt 0 t with ht0 | ht0 <;> rcases le_or_gt 0 u with hu0 | hu0 <;>
              simp [abs_of_nonneg, abs_of_neg, *] at * <;> linarith [hu.1, hu.2, hh.2]
          have htri : 1 + |t| ≤ 2 * (1 + |u|) := by linarith [abs_nonneg u]
          have hsq : (1 + |t|) ^ 2 ≤ 4 * (1 + |u|) ^ 2 := by nlinarith [abs_nonneg t, abs_nonneg u]
          exact (hB₁_pt u).trans (by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            exact (mul_le_mul_of_nonneg_left hsq hB₁0).trans_eq (by ring)))
        (convex_Icc t (t + h)) (Set.left_mem_Icc.mpr (by linarith [hh.1]))
        (Set.right_mem_Icc.mpr (by linarith [hh.1]))
      rw [norm_sub_rev, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hh.1] at hmvt
      rw [norm_div_rpow_ofReal _ hh.1, ← rpow_one_add_s_sub hh.1, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hmvt (Real.rpow_pos_of_pos hh.1 _).le
    have hint_dom : IntegrableOn (fun h : ℝ ↦ L * h ^ (-s)) (Set.Ioo (0 : ℝ) 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
        (by linarith : -1 < -s)).const_mul L
    have hint_f : IntegrableOn (fun h : ℝ ↦ (f t - f (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ))
        (Set.Ioo (0 : ℝ) 1) := hint_dom.mono' (hmeas t).restrict
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh using hpt_near h hh)
    have hval : (∫ h in Set.Ioo (0 : ℝ) 1, L * h ^ (-s)) = L / (1 - s) := by
      rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
        zero_rpow (by linarith : (-s : ℝ) + 1 ≠ 0), one_rpow, sub_zero,
        show (-s : ℝ) + 1 = 1 - s by ring]; ring
    have ht_ne : 1 + |t| ≠ 0 := by positivity
    have hs_ne : 1 - s ≠ 0 := by linarith
    refine ⟨hint_f, ((setIntegral_mono_on hint_f.norm hint_dom measurableSet_Ioo
      hpt_near).trans_eq (by rw [hval]; dsimp [L]; field_simp)).trans
      (mul_le_mul_of_nonneg_left (hpow_t_bound t 2 le_rfl) (by positivity))⟩
  have hint_tail : Integrable (fun u : ℝ ↦ (1 + |u|) ^ (-(2 - s))) :=
    integrable_one_add_abs_rpow_neg (by linarith)
  have hfar_bound : ∀ t : ℝ,
      IntegrableOn (fun h : ℝ ↦ (f t - f (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ)) (Set.Ici (1 : ℝ)) ∧
      (∫ h in Set.Ici (1 : ℝ), ‖(f t - f (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ)‖) ≤
        (B₀ / s + 2 ^ (1 + s) * B₀ * ∫ u : ℝ, (1 + |u|) ^ (-(2 - s))) * (1 + |t|) ^ (-(1 + s)) := by
    intro t
    set A₁ : ℝ := B₀ * (1 + |t|) ^ (-(1 + s))
    set A₂ : ℝ := 2 ^ (1 + s) * B₀ * (1 + |t|) ^ (-(1 + s))
    have hint1 : IntegrableOn (fun h : ℝ ↦ A₁ * h ^ (-(1 + s))) (Set.Ici (1 : ℝ)) :=
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + s) < -1) zero_lt_one).congr_set_ae
        Ioi_ae_eq_Ici.symm).const_mul A₁
    have hint2 : IntegrableOn (fun h : ℝ ↦ A₂ * (1 + |t + h|) ^ (-(2 - s))) (Set.Ici (1 : ℝ)) :=
      ((hint_tail.comp_add_left t).integrableOn).const_mul A₂
    have hpt_far : ∀ h ∈ Set.Ici (1 : ℝ),
        ‖(f t - f (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ)‖ ≤
          A₁ * h ^ (-(1 + s)) + A₂ * (1 + |t + h|) ^ (-(2 - s)) := by
      intro h hh; have hh0 : 0 < h := lt_of_lt_of_le zero_lt_one hh
      rw [norm_div_rpow_ofReal _ hh0]; have ht_ne : 1 + |t| ≠ 0 := by positivity
      have hterm1 : ‖f t‖ / h ^ (1 + s) ≤ A₁ * h ^ (-(1 + s)) := by
        have hft : ‖f t‖ ≤ A₁ := (hB₀_pt t).trans_eq (by field_simp) |>.trans
          (mul_le_mul_of_nonneg_left (hpow_t_bound t 3 (by norm_num)) hB₀0)
        rw [Real.rpow_neg hh0.le, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right hft (Real.rpow_pos_of_pos hh0 _).le
      have hterm2 : ‖f (t + h)‖ / h ^ (1 + s) ≤ A₂ * (1 + |t + h|) ^ (-(2 - s)) := by
        have htri : 1 + |t| ≤ 2 * (1 + |t + h|) * h := by
          have : |t| ≤ |t + h| + h := by
            simpa [abs_neg, abs_of_pos hh0] using abs_add_le (t + h) (-h)
          nlinarith [abs_nonneg (t + h), show (1 : ℝ) ≤ h from hh]
        have hpow_tri : (1 + |t|) ^ (1 + s) ≤
            2 ^ (1 + s) * (1 + |t + h|) ^ (1 + s) * h ^ (1 + s) :=
          (Real.rpow_le_rpow (by positivity) htri (by positivity)).trans_eq (by
            rw [Real.mul_rpow (by positivity) hh0.le,
              Real.mul_rpow (by positivity) (by positivity)])
        have hinv_h : 1 / h ^ (1 + s) ≤
            2 ^ (1 + s) * (1 + |t + h|) ^ (1 + s) * (1 + |t|) ^ (-(1 + s)) := by
          rw [Real.rpow_neg (by positivity), div_le_iff₀ (Real.rpow_pos_of_pos hh0 _)]
          calc (1 : ℝ) = (1 + |t|) ^ (1 + s) * ((1 + |t|) ^ (1 + s))⁻¹ :=
                (mul_inv_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne').symm
            _ ≤ (2 ^ (1 + s) * (1 + |t + h|) ^ (1 + s) * h ^ (1 + s)) *
                  ((1 + |t|) ^ (1 + s))⁻¹ := mul_le_mul_of_nonneg_right hpow_tri (by positivity)
            _ = _ := by ring
        calc ‖f (t + h)‖ / h ^ (1 + s) = ‖f (t + h)‖ * (1 / h ^ (1 + s)) := by ring
          _ ≤ (B₀ / (1 + |t + h|) ^ 3) *
                (2 ^ (1 + s) * (1 + |t + h|) ^ (1 + s) * (1 + |t|) ^ (-(1 + s))) :=
              mul_le_mul (hB₀_pt (t + h)) hinv_h (by positivity) (by positivity)
          _ = A₂ * ((1 + |t + h|) ^ (1 + s) * ((1 + |t + h|) ^ (3 : ℝ))⁻¹) := by
              dsimp [A₂]; norm_num; ring
          _ = A₂ * (1 + |t + h|) ^ (-(2 - s)) := by
              rw [← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity),
                show 1 + s + -(3 : ℝ) = -(2 - s) by ring]
      exact (div_le_div_of_nonneg_right (norm_sub_le _ _) (Real.rpow_pos_of_pos hh0 _).le).trans
        ((add_div _ _ _).le.trans (add_le_add hterm1 hterm2))
    have hint_f : IntegrableOn (fun h : ℝ ↦ (f t - f (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ))
        (Set.Ici (1 : ℝ)) := (hint1.add hint2).mono' (hmeas t).restrict
      (by filter_upwards [ae_restrict_mem measurableSet_Ici] with h hh using hpt_far h hh)
    have hval1 : (∫ h in Set.Ici (1 : ℝ), A₁ * h ^ (-(1 + s))) =
        (B₀ / s) * (1 + |t|) ^ (-(1 + s)) := by
      rw [integral_const_mul, MeasureTheory.integral_Ici_eq_integral_Ioi,
        integral_Ioi_rpow_of_lt (by linarith : -(1 + s) < -1) zero_lt_one]
      simp only [one_rpow, show -(1 + s) + 1 = -s by ring]; dsimp [A₁]; field_simp
    have hval2 : (∫ h in Set.Ici (1 : ℝ), A₂ * (1 + |t + h|) ^ (-(2 - s))) ≤
        (2 ^ (1 + s) * B₀ * ∫ u : ℝ, (1 + |u|) ^ (-(2 - s))) * (1 + |t|) ^ (-(1 + s)) := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left
        ((setIntegral_le_integral (hint_tail.comp_add_left t)
          (Filter.Eventually.of_forall fun _ ↦ by positivity)).trans_eq
          (integral_add_left_eq_self (fun u : ℝ ↦ (1 + |u|) ^ (-(2 - s))) t))
        (by positivity)).trans_eq (by dsimp [A₂]; ring)
    refine ⟨hint_f, ?_⟩
    calc (∫ h in Set.Ici (1 : ℝ), ‖(f t - f (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ)‖)
        ≤ ∫ h in Set.Ici (1 : ℝ), (A₁ * h ^ (-(1 + s)) + A₂ * (1 + |t + h|) ^ (-(2 - s))) :=
          setIntegral_mono_on hint_f.norm (hint1.add hint2) measurableSet_Ici hpt_far
      _ = (∫ h in Set.Ici (1 : ℝ), A₁ * h ^ (-(1 + s))) +
            ∫ h in Set.Ici (1 : ℝ), A₂ * (1 + |t + h|) ^ (-(2 - s)) := integral_add hint1 hint2
      _ ≤ _ := by linarith [hval1, hval2]
  have hγ_pos := abs_gamma_neg_pos hs0 hs1
  have h_norm_int : ∀ t : ℝ,
      (∫ h in Set.Ioi (0 : ℝ), ‖(f t - f (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ)‖) ≤
        |Real.Gamma (-s)| * marchaudDecayConst s B₀ B₁ * (1 + |t|) ^ (-(1 + s)) := fun t ↦ by
    rw [Ioi_zero_eq_Ioo_union_Ici, setIntegral_union hdisj measurableSet_Ici
      (hnear_bound t).1.norm (hfar_bound t).1.norm]
    have hγ_cancel : |Real.Gamma (-s)| * marchaudDecayConst s B₀ B₁ =
        4 * B₁ / (1 - s) + B₀ / s + 2 ^ (1 + s) * B₀ * ∫ u : ℝ, (1 + |u|) ^ (-(2 - s)) := by
      dsimp [marchaudDecayConst]; field_simp [hγ_pos.ne']
    rw [hγ_cancel]; linarith [(hnear_bound t).2, (hfar_bound t).2]
  refine ⟨fun t ↦ (hnear_bound t).1.union (hfar_bound t).1 |> (Ioi_zero_eq_Ioo_union_Ici ▸ ·),
    h_norm_int, fun t ↦ ?_⟩
  rw [marchaudRightDeriv_eq_integral_Ioi, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (one_div_pos.mpr hγ_pos).le]
  exact ((mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (h_norm_int t))
    (one_div_pos.mpr hγ_pos).le).trans_eq (by field_simp [hγ_pos.ne']))

theorem schwartz_one_add_abs_sq_bound (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (1 + |x|) ^ 2 * ‖f x‖ ≤ 2 * f.seminorm ℝ 0 0 + 2 * f.seminorm ℝ 2 0 := by
  have hC₀ := f.le_seminorm ℝ 0 0 x; have hC₂ := f.le_seminorm ℝ 2 0 x
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] at hC₀ hC₂
  have h1 : (1 + |x|) ^ 2 ≤ 2 + 2 * x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by linarith)

theorem schwartz_one_add_abs_cube_bound (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (1 + |x|) ^ 3 * ‖f x‖ ≤ 4 * f.seminorm ℝ 0 0 + 4 * f.seminorm ℝ 3 0 := by
  have hC₀ := f.le_seminorm ℝ 0 0 x; have hC₃ := f.le_seminorm ℝ 3 0 x
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hC₀ hC₃
  have ha := abs_nonneg x
  have h1 : (1 + |x|) ^ 3 ≤ 4 + 4 * |x| ^ 3 := by nlinarith [sq_nonneg (|x| - 1), sq_nonneg |x|]
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by linarith)

/-- Schwartz-seminorm constant controlling the $(1 + |t|)^{-(1+s)}$ decay of
$D_{\mathrm{right}}^s \psi(t)$ for $\psi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
def schwartzMarchaudConst (s : ℝ) (ψ : 𝓢(ℝ, ℂ)) : ℝ :=
  marchaudDecayConst s (4 * ψ.seminorm ℝ 0 0 + 4 * ψ.seminorm ℝ 3 0)
    (2 * (SchwartzMap.derivCLM ℂ ℂ ψ).seminorm ℝ 0 0 +
      2 * (SchwartzMap.derivCLM ℂ ℂ ψ).seminorm ℝ 2 0)

theorem schwartzMarchaudConst_def (s : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    schwartzMarchaudConst s ψ =
      marchaudDecayConst s (4 * ψ.seminorm ℝ 0 0 + 4 * ψ.seminorm ℝ 3 0)
        (2 * (SchwartzMap.derivCLM ℂ ℂ ψ).seminorm ℝ 0 0 +
          2 * (SchwartzMap.derivCLM ℂ ℂ ψ).seminorm ℝ 2 0) := by
  unfold schwartzMarchaudConst; rfl

theorem marchaudRightDeriv_schwartz_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ψ : 𝓢(ℝ, ℂ)) :
    (∀ t : ℝ, IntegrableOn (fun h : ℝ ↦ (ψ t - ψ (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ))) ∧
    (∀ t : ℝ, (∫ h in Set.Ioi (0 : ℝ), ‖(ψ t - ψ (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ)‖) ≤
      |Real.Gamma (-s)| * schwartzMarchaudConst s ψ * (1 + |t|) ^ (-(1 + s))) ∧
    ∀ t : ℝ, ‖marchaudRightDeriv s ψ t‖ ≤
      schwartzMarchaudConst s ψ * (1 + |t|) ^ (-(1 + s)) :=
  norm_marchaudRightDeriv_le_of_decay hs0 hs1 ((ψ.smooth 1).of_le le_rfl)
    (by positivity) (by positivity) (schwartz_one_add_abs_cube_bound ψ)
    (fun x ↦ schwartz_one_add_abs_sq_bound (SchwartzMap.derivCLM ℂ ℂ ψ) x)

theorem integrable_marchaudRightDeriv_schwartz {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ψ : 𝓢(ℝ, ℂ)) : Integrable (marchaudRightDeriv s ψ) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ (ψ p.1 - ψ (p.1 + p.2)) / ((p.2 ^ (1 + s) : ℝ) : ℂ)) :=
    ((ψ.continuous.comp continuous_fst).sub
      (ψ.continuous.comp (continuous_fst.add continuous_snd))).measurable.div
      (Complex.measurable_ofReal.comp (measurable_snd.pow_const (1 + s)))
  have hmeas : AEStronglyMeasurable (marchaudRightDeriv s ψ) volume := by
    rw [funext (marchaudRightDeriv_eq_integral_Ioi s ψ)]
    exact (hm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable.const_mul _
  exact ((integrable_one_add_abs_rpow_neg (by linarith : 1 < 1 + s)).const_mul
    (schwartzMarchaudConst s ψ)).mono' hmeas
    (Filter.Eventually.of_forall (marchaudRightDeriv_schwartz_bound hs0 hs1 ψ).2.2)

theorem continuous_marchaudRightDeriv_schwartz {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ψ : 𝓢(ℝ, ℂ)) : Continuous (marchaudRightDeriv s ψ) := by
  rw [funext (marchaudRightDeriv_eq_integral_Ioi s ψ)]; refine continuous_const.mul ?_
  obtain ⟨B₀, _, hB₀⟩ := ψ.decay 0 0
  obtain ⟨B₁, _, hB₁⟩ := (SchwartzMap.derivCLM ℂ ℂ ψ).decay 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, SchwartzMap.derivCLM_apply] at hB₀ hB₁
  let dom : ℝ → ℝ := fun h ↦ if h < 1 then B₁ * h ^ (-s) else 2 * B₀ * h ^ (-(1 + s))
  have hdom_int : IntegrableOn dom (Set.Ioi (0 : ℝ)) := by
    rw [Ioi_zero_eq_Ioo_union_Ici]
    refine IntegrableOn.union
      (IntegrableOn.congr_fun (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
        (by linarith : -1 < -s)).const_mul B₁)
        (fun h hh ↦ by simp [dom, hh.2]) measurableSet_Ioo)
      (IntegrableOn.congr_fun (((integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + s) < -1)
        zero_lt_one).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul (2 * B₀))
        (fun h hh ↦ by simp [dom, not_lt.mpr hh]) measurableSet_Ici)
  refine continuous_of_dominated (bound := dom)
    (fun t ↦ ((continuous_const.sub (ψ.continuous.comp
      (continuous_const.add continuous_id))).measurable.div
      (Complex.measurable_ofReal.comp (measurable_id.pow_const _))).aestronglyMeasurable.restrict)
    (fun t ↦ ?_) hdom_int
    (Filter.Eventually.of_forall fun h ↦ (ψ.continuous.sub
      (ψ.continuous.comp (continuous_id.add continuous_const))).div_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h (hh0 : 0 < h)
  rw [norm_div_rpow_ofReal _ hh0]; dsimp [dom]; split_ifs with hlt
  · have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun _ _ ↦ ψ.differentiableAt)
      (fun u _ ↦ hB₁ u) (convex_Icc t (t + h)) (Set.left_mem_Icc.mpr (by linarith))
      (Set.right_mem_Icc.mpr (by linarith))
    rw [norm_sub_rev] at hmvt
    simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hh0] at hmvt
    rw [← rpow_one_add_s_sub hh0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmvt (Real.rpow_pos_of_pos hh0 _).le
  · rw [Real.rpow_neg hh0.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      ((norm_sub_le _ _).trans (by linarith [hB₀ t, hB₀ (t + h)]))
      (Real.rpow_pos_of_pos hh0 _).le

/-- Fourier multiplier $m_s(\rho) = \frac{1}{|\Gamma(-s)|} \int_0^\infty
\frac{1 - e^{2\pi i h \rho}}{h^{1+s}}\,dh$ associated with $D_{\mathrm{right}}^s$. -/
def marchaudMultiplier (s ρ : ℝ) : ℂ :=
  ((1 / |Real.Gamma (-s)| : ℝ) : ℂ) *
    ∫ h in Set.Ioi (0 : ℝ),
      (1 - Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (ρ : ℂ))) / ((h ^ (1 + s) : ℝ) : ℂ)

theorem marchaudMultiplier_def (s ρ : ℝ) :
    marchaudMultiplier s ρ =
      ((1 / |Real.Gamma (-s)| : ℝ) : ℂ) *
        ∫ h in Set.Ioi (0 : ℝ),
          (1 - Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (ρ : ℂ))) /
            ((h ^ (1 + s) : ℝ) : ℂ) := by
  unfold marchaudMultiplier; rfl

private lemma norm_one_sub_cexp_mul_I_le (θ : ℝ) :
    ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ |θ| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * Complex.I))
      (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := fun t ↦ by
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t
      (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ (hd t).differentiableAt)
    (fun t _ ↦ by rw [(hd t).deriv, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_exp_ofReal_mul_I]) convex_univ (Set.mem_univ (0 : ℝ)) (Set.mem_univ θ)
  rw [norm_sub_rev] at hmvt; simpa [sub_zero, Real.norm_eq_abs] using hmvt

private lemma integrableOn_marchaudMultiplier_integrand {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ρ : ℝ) :
    IntegrableOn
      (fun h : ℝ ↦
        (1 - Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (ρ : ℂ))) / ((h ^ (1 + s) : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ)) := by
  have hc : Continuous (fun h : ℝ ↦
      1 - Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (ρ : ℂ))) := by fun_prop
  refine integrableOn_Ioi_split_rpow (hc.measurable.div
      (Complex.measurable_ofReal.comp (measurable_id.pow_const _))).aestronglyMeasurable
    (by linarith : -1 < -s) (by linarith : -(1 + s) < -1)
    (C₁ := 2 * Real.pi * |ρ|) (C₂ := 2) (fun h hh ↦ ?_) (fun h hh ↦ ?_)
  · rw [norm_div_rpow_ofReal _ hh.1, ← rpow_one_add_s_sub hh.1, ← mul_div_assoc]
    have hexp : 2 * Real.pi * Complex.I * (h : ℂ) * (ρ : ℂ) =
        (((2 * Real.pi * h * ρ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    have hnum : ‖1 - Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (ρ : ℂ))‖ ≤
        (2 * Real.pi * |ρ|) * h := by
      rw [hexp]; exact (norm_one_sub_cexp_mul_I_le _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hh.1]; ring)
    exact div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hh.1 _).le
  · have hh0 : 0 < h := lt_of_lt_of_le zero_lt_one hh
    rw [norm_div_rpow_ofReal _ hh0, Real.rpow_neg hh0.le, ← div_eq_mul_inv]
    have hnum : ‖1 - Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (ρ : ℂ))‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, Complex.norm_exp,
        show (2 * Real.pi * Complex.I * (h : ℂ) * (ρ : ℂ)).re = 0 by simp, Real.exp_zero]; norm_num
    exact div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hh0 _).le

theorem fourier_marchaudRightDeriv_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ψ : 𝓢(ℝ, ℂ)) (ρ : ℝ) :
    𝓕 (marchaudRightDeriv s ψ) ρ = marchaudMultiplier s ρ * 𝓕 ψ ρ := by
  rw [Real.fourier_real_eq_integral_exp_smul, marchaudMultiplier]
  simp_rw [marchaudRightDeriv_eq_integral_Ioi s ψ, smul_eq_mul]
  have hpull : (∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * ρ) * Complex.I) *
        (((1 / |Real.Gamma (-s)| : ℝ) : ℂ) *
          ∫ h in Set.Ioi (0 : ℝ), (ψ t - ψ (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ))) =
      ((1 / |Real.Gamma (-s)| : ℝ) : ℂ) *
        ∫ t : ℝ, ∫ h in Set.Ioi (0 : ℝ), Complex.exp (↑(-2 * Real.pi * t * ρ) * Complex.I) *
            ((ψ t - ψ (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ)) := by
    rw [← integral_const_mul]; congr 1; ext t; rw [mul_left_comm, ← integral_const_mul]
  rw [hpull, mul_assoc]
  refine congrArg (((1 / |Real.Gamma (-s)| : ℝ) : ℂ) * ·) ?_
  obtain ⟨hint_t, hnorm_t, _⟩ := marchaudRightDeriv_schwartz_bound hs0 hs1 ψ
  let F : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (↑(-2 * Real.pi * p.1 * ρ) * Complex.I) *
      ((ψ p.1 - ψ (p.1 + p.2)) / ((p.2 ^ (1 + s) : ℝ) : ℂ))
  have hc1 : Continuous (fun p : ℝ × ℝ ↦ Complex.exp (↑(-2 * Real.pi * p.1 * ρ) * Complex.I)) := by
    fun_prop
  have hF_meas : AEStronglyMeasurable F (volume.prod (volume.restrict (Set.Ioi 0))) :=
    (hc1.measurable.mul (((ψ.continuous.comp continuous_fst).sub
      (ψ.continuous.comp (continuous_fst.add continuous_snd))).measurable.div
      (Complex.measurable_ofReal.comp (measurable_snd.pow_const (1 + s))))).aestronglyMeasurable
  have hF_int : Integrable F (volume.prod (volume.restrict (Set.Ioi 0))) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨Filter.Eventually.of_forall fun t ↦
        (hint_t t).const_mul (Complex.exp (↑(-2 * Real.pi * t * ρ) * Complex.I)), ?_⟩
    refine ((integrable_one_add_abs_rpow_neg (by linarith : 1 < 1 + s)).const_mul
      (|Real.Gamma (-s)| * schwartzMarchaudConst s ψ)).mono'
      (hF_meas.norm.integral_prod_right') (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hnorm_F : ∀ h : ℝ, ‖F (t, h)‖ = ‖(ψ t - ψ (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ)‖ := fun h ↦ by
      dsimp [F]; rw [norm_mul, Complex.norm_exp,
        show (↑(-2 * Real.pi * t * ρ) * Complex.I).re = 0 by simp, Real.exp_zero, one_mul]
    simp_rw [hnorm_F]; exact hnorm_t t
  change (∫ t : ℝ, ∫ h in Set.Ioi (0 : ℝ), F (t, h)) = _
  rw [MeasureTheory.integral_integral_swap hF_int]
  have hint_exp : ∀ h : ℝ,
      Integrable (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * ρ) * Complex.I) * ψ (t + h)) := by
    intro h
    have hc : Continuous (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * ρ) * Complex.I)) := by
      fun_prop
    have hm : Measurable (fun t : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * t * ρ) * Complex.I) * ψ (t + h)) :=
      hc.measurable.mul (ψ.continuous.comp (continuous_id.add continuous_const)).measurable
    exact (ψ.integrable.norm.comp_add_right h).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [norm_mul, Complex.norm_exp,
          show (↑(-2 * Real.pi * t * ρ) * Complex.I).re = 0 by simp, Real.exp_zero, one_mul])
  have hinner : ∀ h ∈ Set.Ioi (0 : ℝ), (∫ t : ℝ, F (t, h)) =
      ((1 - Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (ρ : ℂ))) /
        ((h ^ (1 + s) : ℝ) : ℂ)) * 𝓕 ψ ρ := by
    intro h _; dsimp [F]
    have hsplit_t : (fun t : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * t * ρ) * Complex.I) *
          ((ψ t - ψ (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ))) =
        fun t ↦ (1 / ((h ^ (1 + s) : ℝ) : ℂ)) *
          (Complex.exp (↑(-2 * Real.pi * t * ρ) * Complex.I) * ψ (t + 0) -
           Complex.exp (↑(-2 * Real.pi * t * ρ) * Complex.I) * ψ (t + h)) := by ext t; simp; ring
    rw [hsplit_t, integral_const_mul, integral_sub (hint_exp 0) (hint_exp h)]
    have hshift : (∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * ρ) * Complex.I) * ψ (t + h)) =
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (ρ : ℂ)) *
          ∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * u * ρ) * Complex.I) * ψ u := by
      rw [← integral_add_right_eq_self
        (fun u : ℝ ↦ Complex.exp (↑(-2 * Real.pi * u * ρ) * Complex.I) * ψ u) h,
        ← integral_const_mul]
      congr 1; ext t; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    simp only [add_zero]
    rw [hshift, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    simp_rw [smul_eq_mul]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const]

theorem marchaudMultiplier_scaling {s : ℝ} (_hs0 : 0 < s) (_hs1 : s < 1) {ρ : ℝ}
    (hρ : 0 < ρ) :
    marchaudMultiplier s ρ = ((ρ ^ s : ℝ) : ℂ) * marchaudMultiplier s 1 ∧
    marchaudMultiplier s (-ρ) = ((ρ ^ s : ℝ) : ℂ) * marchaudMultiplier s (-1) := by
  have hscale : ∀ sign : ℝ,
      marchaudMultiplier s (sign * ρ) = ((ρ ^ s : ℝ) : ℂ) * marchaudMultiplier s sign := by
    intro sign; simp only [marchaudMultiplier]
    have hpre : (fun h : ℝ ↦ ρ • h) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext h; simp [smul_eq_mul, mul_pos_iff_of_pos_left hρ]
    have hcongr : ∀ h ∈ Set.Ioi (0 : ℝ),
        (1 - Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((sign * ρ : ℝ) : ℂ))) /
          ((h ^ (1 + s) : ℝ) : ℂ) =
        ((ρ ^ (1 + s) : ℝ) : ℂ) *
          ((1 - Complex.exp (2 * Real.pi * Complex.I * ((ρ • h : ℝ) : ℂ) * (sign : ℂ))) /
            (((ρ • h) ^ (1 + s) : ℝ) : ℂ)) := by
      intro h hh; simp only [smul_eq_mul]; rw [Real.mul_rpow hρ.le hh.le]
      have hne1 : ((ρ ^ (1 + s) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hρ _).ne'
      have hne2 : ((h ^ (1 + s) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hh _).ne'
      push_cast
      rw [show 2 * Real.pi * Complex.I * (h : ℂ) * ((sign : ℂ) * (ρ : ℂ)) =
        2 * Real.pi * Complex.I * ((ρ : ℂ) * (h : ℂ)) * (sign : ℂ) by ring]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, ← hpre,
      (scale_measurePreserving hρ).setIntegral_preimage_emb
        (Homeomorph.smulOfNeZero ρ hρ.ne').measurableEmbedding
        (fun u : ℝ ↦ (1 - Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (sign : ℂ))) /
          ((u ^ (1 + s) : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)),
      Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hρ.le),
      Complex.real_smul, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, Real.rpow_add hρ,
      Real.rpow_one, ← Complex.ofReal_mul]
    rw [show (1 / |Real.Gamma (-s)| * (ρ * ρ ^ s)) * ρ⁻¹ = ρ ^ s * (1 / |Real.Gamma (-s)|) by
      field_simp [hρ.ne'], hpre, Complex.ofReal_mul, mul_assoc]
  exact ⟨by simpa using hscale 1, by simpa using hscale (-1)⟩

theorem marchaudMultiplier_re_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < (marchaudMultiplier s 1).re ∧ 0 < (marchaudMultiplier s (-1)).re := by
  have hre_pos : ∀ sign : ℝ, |sign| = 1 → 0 < (marchaudMultiplier s sign).re := by
    intro sign hsign
    simp only [marchaudMultiplier, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    refine mul_pos (one_div_pos.mpr (abs_gamma_neg_pos hs0 hs1)) ?_
    rw [← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (integrableOn_marchaudMultiplier_integrand hs0 hs1 sign)]
    have hre_fn : (fun h : ℝ ↦
        Complex.reCLM ((1 - Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (sign : ℂ))) /
          ((h ^ (1 + s) : ℝ) : ℂ))) =
        fun h : ℝ ↦ (1 - Real.cos (2 * Real.pi * h * sign)) / h ^ (1 + s) := by
      ext h
      have hexp : 2 * Real.pi * Complex.I * (h : ℂ) * (sign : ℂ) =
          (((2 * Real.pi * h * sign : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [Complex.reCLM_apply, hexp, Complex.div_ofReal_re, Complex.sub_re, Complex.one_re,
        Complex.exp_ofReal_mul_I_re]
    rw [hre_fn]
    have hint_re : IntegrableOn
        (fun h : ℝ ↦ (1 - Real.cos (2 * Real.pi * h * sign)) / h ^ (1 + s)) (Set.Ioi (0 : ℝ)) := by
      rw [← hre_fn]; exact Complex.reCLM.integrable_comp
        (integrableOn_marchaudMultiplier_integrand hs0 hs1 sign)
    let c₀ : ℝ := (1 / 2 : ℝ) * (1 / (3 / 4 : ℝ) ^ (1 + s))
    have hsub : Set.Icc (1 / 4 : ℝ) (3 / 4) ⊆ Set.Ioi (0 : ℝ) := fun h hh ↦ by
      have hhl : (1 / 4 : ℝ) ≤ h := (Set.mem_Icc.mp hh).1; change 0 < h; linarith
    have hlow : c₀ ≤ ∫ h in Set.Icc (1 / 4 : ℝ) (3 / 4),
        (1 - Real.cos (2 * Real.pi * h * sign)) / h ^ (1 + s) := by
      have hconst : (∫ _ in Set.Icc (1 / 4 : ℝ) (3 / 4), (1 / (3 / 4 : ℝ) ^ (1 + s))) = c₀ := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; dsimp [c₀]; ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hint_re.mono_set hsub) measurableSet_Icc fun h hh ↦ ?_
      have hhl : (1 / 4 : ℝ) ≤ h := (Set.mem_Icc.mp hh).1
      have hhr : h ≤ (3 / 4 : ℝ) := (Set.mem_Icc.mp hh).2
      have hh0 : 0 < h := by linarith
      have hcos_le : Real.cos (2 * Real.pi * h * sign) ≤ 0 := by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hsign with rfl | rfl
        · refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_ <;> nlinarith [Real.pi_pos]
        · rw [show 2 * Real.pi * h * -1 = -(2 * Real.pi * h) by ring, Real.cos_neg]
          refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_ <;> nlinarith [Real.pi_pos]
      exact (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hh0 _)
        (Real.rpow_le_rpow hh0.le hhr (by positivity))).trans
        (div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hh0 _).le)
    refine lt_of_lt_of_le (by positivity) (hlow.trans (setIntegral_mono_set hint_re ?_
      hsub.eventuallySubset))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
    exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (Real.rpow_nonneg hh.le _)
  exact ⟨hre_pos 1 (by simp), hre_pos (-1) (by simp)⟩

theorem continuous_of_holderOn_compact {β : ℝ} (hβ : 0 < β) {g : ℝ → ℝ}
    (hg_holder : ∀ K : Set ℝ, IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t₁ ∈ K, ∀ t₂ ∈ K, |g t₁ - g t₂| ≤ C * |t₁ - t₂| ^ β) :
    Continuous g := by
  rw [continuous_iff_continuousAt]; intro t₀
  obtain ⟨C, _, hC⟩ := hg_holder (Set.Icc (t₀ - 1) (t₀ + 1)) isCompact_Icc
  rw [Metric.continuousAt_iff]; intro δ hδ; let C' := max C 1
  refine ⟨min 1 ((δ / (2 * C')) ^ (1 / β)),
    lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _), fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢
  have ht1 : |t - t₀| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
  have hpow : |t - t₀| ^ β ≤ δ / (2 * C') :=
    (Real.rpow_le_rpow (abs_nonneg _) (lt_of_lt_of_le ht (min_le_right _ _)).le hβ.le).trans_eq
      (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one])
  have hmem : t ∈ Set.Icc (t₀ - 1) (t₀ + 1) :=
    ⟨by linarith [abs_lt.mp ht1], by linarith [abs_lt.mp ht1]⟩
  calc |g t - g t₀| ≤ C * |t - t₀| ^ β := hC t hmem t₀ ⟨by linarith, by linarith⟩
    _ ≤ C' * (δ / (2 * C')) :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hpow (by positivity))
    _ < δ := by
        have : C' * (δ / (2 * C')) = δ / 2 := by field_simp [(by positivity : (0 : ℝ) < C').ne']
        linarith

theorem hasTemperateGrowth_ofReal_timeBump_smul {r : ℝ} (hr : r ≠ 0) :
    (fun x : ℝ ↦ (timeBump (r • x) : ℂ)).HasTemperateGrowth :=
  ((timeBump.hasCompactSupport.comp_smul hr).comp_left Complex.ofReal_zero).hasTemperateGrowth
    (Complex.ofRealCLM.contDiff.comp (timeBump.contDiff.comp (contDiff_const_smul _)))

theorem exists_norm_bound_of_hasCompactSupport {f : ℝ → ℂ}
    (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖f x‖ ≤ B := by
  obtain ⟨M₁, hM₁⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M₁ 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hM₁ x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _

theorem integrable_ofReal_mul_schwartz {g : ℝ → ℝ} (hg_cont : Continuous g)
    {M : ℝ} (hM : ∀ t : ℝ, |g t| ≤ M) (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun t : ℝ ↦ (g t : ℂ) * f t) :=
  (f.integrable.norm.const_mul M).mono'
    ((Complex.continuous_ofReal.comp hg_cont).mul f.continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))

theorem integral_ofReal_mul_fourierInv_tendsto {g : ℝ → ℝ} (hg_cont : Continuous g)
    {M : ℝ} (hM : ∀ t : ℝ, |g t| ≤ M) {F : ℕ → 𝓢(ℝ, ℂ)} {L : 𝓢(ℝ, ℂ)}
    (hF : Tendsto F atTop (𝓝 L)) :
    Tendsto (fun k : ℕ ↦ ∫ t : ℝ, (g t : ℂ) * (𝓕⁻ (F k)) t)
      atTop (𝓝 (∫ t : ℝ, (g t : ℂ) * (𝓕⁻ L) t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hL1 : Tendsto (fun k : ℕ ↦ ∫ t : ℝ, ‖(𝓕⁻ (F k) - 𝓕⁻ L) t‖) atTop (𝓝 0) := by
    have h0 := (continuous_norm.comp ((SchwartzMap.toLpCLM ℂ (E := ℝ) (F := ℂ) 1).continuous.comp
      (ContinuousFourierInv.continuous_fourierInv.sub
        (continuous_const : Continuous fun _ : 𝓢(ℝ, ℂ) ↦ 𝓕⁻ L)))).continuousAt.tendsto.comp hF
    simp only [Function.comp_def, SchwartzMap.toLpCLM_apply, SchwartzMap.norm_toLp_one,
      Pi.sub_apply, sub_self] at h0
    have hz : (∫ x : ℝ, ‖(0 : 𝓢(ℝ, ℂ)) x‖) = 0 := by simp
    rwa [hz] at h0
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hL1.const_mul M)
  have hint1 := integrable_ofReal_mul_schwartz hg_cont hM (𝓕⁻ (F k))
  have hint2 := integrable_ofReal_mul_schwartz hg_cont hM (𝓕⁻ L)
  rw [← integral_sub hint1 hint2]
  calc ‖∫ t : ℝ, ((g t : ℂ) * (𝓕⁻ (F k)) t - (g t : ℂ) * (𝓕⁻ L) t)‖
      ≤ ∫ t : ℝ, ‖(g t : ℂ) * (𝓕⁻ (F k)) t - (g t : ℂ) * (𝓕⁻ L) t‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, M * ‖(𝓕⁻ (F k) - 𝓕⁻ L) t‖ :=
        integral_mono (hint1.sub hint2).norm ((𝓕⁻ (F k) - 𝓕⁻ L).integrable.norm.const_mul M)
          fun t ↦ by
            rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)
    _ = M * ∫ t : ℝ, ‖(𝓕⁻ (F k) - 𝓕⁻ L) t‖ := integral_const_mul _ _

end Papers.arxiv_2306_11554

end
