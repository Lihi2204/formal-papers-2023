module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "On the characters of a
   certain series of N=4 superconformal modules", arXiv:2301.04028,
   https://arxiv.org/abs/2301.04028. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Vertex.SmallN4Module
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.CharacteristicsModular
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp

/-!
# Section 10 Asymptotic Helpers Along `comap Complex.im atTop`

Establishes the standard-Lean-axioms $q$-asymptotic limit lemmas as
$\mathrm{Im}\,\tau \to +\infty$ (`Filter.comap Complex.im Filter.atTop`, including
`tendsto_jacobiTheta00_scale`, `tendsto_jacobiTheta01_scale`, `tendsto_jacobiTheta10_scale`,
`tendsto_jacobiTheta11_scale`, and `tendsto_eta_two_div_eta_cube`), strip-inclusion
eventuality, and denominator nonvanishing lemmas used in `ExamplesNSLeading.lean` and
`ExamplesRamond.lean` for **Propositions 10.1 `3)`** and **10.2 `3)`** of Minoru Wakimoto,
*On the characters of a certain series of N=4 superconformal modules* (`arXiv:2301.04028v2`,
`main.tex:4095–4360`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_04028

open Complex Filter Topology ModularForm PaperLib.Algebra.Vertex.SmallN4
open scoped Real ModularForm

/-! ### Asymptotic Helpers Along `comap Complex.im atTop` -/

/-- For `0 < c`, $\exp(c \pi i \tau) \to 0$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem tendsto_cexp_const_mul_tau {c : ℝ} (hc : 0 < c) :
    Tendsto (fun τ : ℂ ↦ cexp ((c : ℂ) * π * I * τ)) (comap Complex.im atTop) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hre : ∀ τ : ℂ, ((c : ℂ) * π * I * τ).re = -(c * π) * τ.im := fun τ ↦ by
    simp [Complex.mul_re]
  simp_rw [Complex.norm_exp, hre]
  have hneg : -(c * π) < 0 := neg_neg_of_pos (mul_pos hc Real.pi_pos)
  exact Real.tendsto_exp_atBot.comp (tendsto_comap.const_mul_atTop_of_neg hneg)

/-- For `0 < c`, the scaled Euler product $\prod_{n \ge 1}(1 - q^{c n}) \to 1$ as
$\mathrm{Im}\,\tau \to +\infty$. -/
theorem tendsto_tprod_euler_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun τ : ℂ ↦ ∏' n : ℕ, (1 - cexp (2 * π * I * ((c : ℂ) * τ)) ^ (n + 1)))
      (comap Complex.im atTop) (𝓝 1) := by
  have hq : Tendsto (fun τ : ℂ ↦ cexp (2 * π * I * ((c : ℂ) * τ)))
      (comap Complex.im atTop) (𝓝 0) := by
    refine (tendsto_cexp_const_mul_tau (mul_pos two_pos hc)).congr fun τ ↦ ?_
    congr 1; push_cast; ring
  simpa using TauCeti.tendsto_tprod_one_sub_pow_mul (w := fun _ ↦ (1 : ℂ)) hq (by simpa using hq)

/-- Leading $q$-asymptotics of $(\eta(2\tau)/\eta(\tau))^3$:
$e^{-\pi i \tau / 4} (\eta(2\tau)/\eta(\tau))^3 \to 1$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem tendsto_eta_two_div_eta_cube :
    Tendsto (fun τ : ℂ ↦ cexp (-π * I * τ / 4) * (η (2 * τ) / η τ) ^ 3)
      (comap Complex.im atTop) (𝓝 1) := by
  have h1 := tendsto_tprod_euler_scale one_pos
  have h2 := tendsto_tprod_euler_scale two_pos
  have hrat : Tendsto (fun τ : ℂ ↦
      (∏' n : ℕ, (1 - cexp (2 * π * I * ((2 : ℝ) * τ)) ^ (n + 1))) /
        (∏' n : ℕ, (1 - cexp (2 * π * I * ((1 : ℝ) * τ)) ^ (n + 1))))
      (comap Complex.im atTop) (𝓝 (1 / 1)) := h2.div h1 one_ne_zero
  have hcube : Tendsto (fun τ : ℂ ↦
      ((∏' n : ℕ, (1 - cexp (2 * π * I * (2 * τ)) ^ (n + 1))) /
        (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)))) ^ 3)
      (comap Complex.im atTop) (𝓝 1) := by
    simpa using (hrat.pow 3).congr fun τ ↦ by push_cast; simp
  refine hcube.congr' ?_
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with τ (_ : 0 < τ.im)
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, TauCeti.ModularForm.eta_eq_exp_mul_tprod,
    div_pow, div_pow, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  set P₂ := (∏' n : ℕ, (1 - cexp (2 * π * I * (2 * τ)) ^ (n + 1))) ^ 3
  set P₁ := (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) ^ 3
  have he1 : cexp (((3 : ℕ) : ℂ) * (2 * π * I * τ / 24)) ≠ 0 := Complex.exp_ne_zero _
  have hexp : cexp (-π * I * τ / 4) * cexp (((3 : ℕ) : ℂ) * (2 * π * I * (2 * τ) / 24)) =
      cexp (((3 : ℕ) : ℂ) * (2 * π * I * τ / 24)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc P₂ / P₁
      = (cexp (((3 : ℕ) : ℂ) * (2 * π * I * τ / 24)) * P₂) /
          (cexp (((3 : ℕ) : ℂ) * (2 * π * I * τ / 24)) * P₁) := by
        rw [mul_div_mul_left _ _ he1]
    _ = cexp (-π * I * τ / 4) *
          ((cexp (((3 : ℕ) : ℂ) * (2 * π * I * (2 * τ) / 24)) * P₂) /
            (cexp (((3 : ℕ) : ℂ) * (2 * π * I * τ / 24)) * P₁)) := by
        rw [← hexp]; ring

/-- For `0 < c` and fixed $w \in \mathbb{C}$, $\vartheta_{00}(c\tau, w) \to 1$ as
$\mathrm{Im}\,\tau \to +\infty$. -/
theorem tendsto_jacobiTheta00_scale {c : ℝ} (hc : 0 < c) (w : ℂ) :
    Tendsto (fun τ : ℂ ↦ jacobiTheta00 ((c : ℂ) * τ) w) (comap Complex.im atTop) (𝓝 1) := by
  have hs : Tendsto (fun τ : ℂ ↦ cexp (π * I * ((c : ℂ) * τ)))
      (comap Complex.im atTop) (𝓝 0) :=
    (tendsto_cexp_const_mul_tau hc).congr fun τ ↦ by congr 1; ring
  have hq : Tendsto (fun τ : ℂ ↦ cexp (2 * π * I * ((c : ℂ) * τ)))
      (comap Complex.im atTop) (𝓝 0) :=
    (tendsto_cexp_const_mul_tau (mul_pos two_pos hc)).congr fun τ ↦ by
      congr 1; push_cast; ring
  have hp0 := tendsto_tprod_euler_scale hc
  have hodd : ∀ u : ℂ, Tendsto (fun τ : ℂ ↦
      ∏' n : ℕ, (1 + cexp (π * I * ((c : ℂ) * τ)) ^ (2 * n + 1) * u))
      (comap Complex.im atTop) (𝓝 1) := fun u ↦ by
    have hqw : Tendsto (fun τ : ℂ ↦
        cexp (2 * π * I * ((c : ℂ) * τ)) * (-((cexp (π * I * ((c : ℂ) * τ)))⁻¹ * u)))
        (comap Complex.im atTop) (𝓝 0) := by
      simpa using (hs.mul_const (-u)).congr fun τ ↦ by
        rw [TauCeti.UpperHalfPlane.exp_two_pi_I_eq_exp_pi_I_sq]
        field_simp [Complex.exp_ne_zero (π * I * ((c : ℂ) * τ))]
    refine (TauCeti.tendsto_tprod_one_sub_pow_mul hq hqw).congr fun τ ↦ tprod_congr fun n ↦ ?_
    rw [TauCeti.UpperHalfPlane.exp_two_pi_I_eq_exp_pi_I_sq, ← pow_mul,
      show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ]
    field_simp [Complex.exp_ne_zero (π * I * ((c : ℂ) * τ))]; ring
  have hprod : Tendsto (fun τ : ℂ ↦
      (∏' n : ℕ, (1 - cexp (2 * π * I * ((c : ℂ) * τ)) ^ (n + 1))) *
        (∏' n : ℕ, (1 + cexp (π * I * ((c : ℂ) * τ)) ^ (2 * n + 1) * cexp (2 * π * I * w))) *
        (∏' n : ℕ, (1 + cexp (π * I * ((c : ℂ) * τ)) ^ (2 * n + 1) * (cexp (2 * π * I * w))⁻¹)))
      (comap Complex.im atTop) (𝓝 1) := by
    simpa using (hp0.mul (hodd (cexp (2 * π * I * w)))).mul (hodd (cexp (2 * π * I * w))⁻¹)
  refine hprod.congr' ?_
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with τ (hτ : 0 < τ.im)
  have hcτ : 0 < ((c : ℂ) * τ).im := by rw [Complex.im_ofReal_mul]; exact mul_pos hc hτ
  have hq_norm : ‖cexp (2 * π * I * ((c : ℂ) * τ))‖ < 1 :=
    UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨(c : ℂ) * τ, hcτ⟩
  have hq_sq := TauCeti.UpperHalfPlane.exp_two_pi_I_eq_exp_pi_I_sq ((c : ℂ) * τ)
  have hs0 : cexp (π * I * ((c : ℂ) * τ)) ≠ 0 := Complex.exp_ne_zero _
  have hm0 : Multipliable fun n : ℕ ↦ 1 - cexp (2 * π * I * ((c : ℂ) * τ)) ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq_norm 1
  have hm_odd : ∀ u : ℂ,
      Multipliable fun n : ℕ ↦ 1 + cexp (π * I * ((c : ℂ) * τ)) ^ (2 * n + 1) * u := fun u ↦ by
    refine (TauCeti.multipliable_one_sub_pow_mul hq_norm
      (-(cexp (π * I * ((c : ℂ) * τ)))⁻¹ * u)).congr fun n ↦ ?_
    rw [hq_sq, ← pow_mul, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ]
    field_simp [hs0]; ring
  rw [jacobiTheta00_eq_tprod hcτ, (hm0.mul (hm_odd _)).tprod_mul (hm_odd _),
    hm0.tprod_mul (hm_odd _)]

/-- For `0 < c` and fixed $w \in \mathbb{C}$, $\vartheta_{01}(c\tau, w) \to 1$ as
$\mathrm{Im}\,\tau \to +\infty$. -/
theorem tendsto_jacobiTheta01_scale {c : ℝ} (hc : 0 < c) (w : ℂ) :
    Tendsto (fun τ : ℂ ↦ jacobiTheta01 ((c : ℂ) * τ) w) (comap Complex.im atTop) (𝓝 1) := by
  simpa only [jacobiTheta00_add_half] using tendsto_jacobiTheta00_scale hc (w + 1 / 2)

/-- Leading $q$-asymptotics of $\vartheta_{10}(c\tau, w)$ as $\mathrm{Im}\,\tau \to +\infty$
for `0 < c` and fixed $w \in \mathbb{C}$. -/
theorem tendsto_jacobiTheta10_scale {c : ℝ} (hc : 0 < c) (w : ℂ) :
    Tendsto (fun τ : ℂ ↦ cexp (-π * I * ((c : ℂ) * τ) / 4) * jacobiTheta10 ((c : ℂ) * τ) w)
      (comap Complex.im atTop) (𝓝 (cexp (-π * I * w) * (1 + cexp (2 * π * I * w)))) := by
  have hq : Tendsto (fun τ : ℂ ↦ cexp (2 * π * I * ((c : ℂ) * τ)))
      (comap Complex.im atTop) (𝓝 0) :=
    (tendsto_cexp_const_mul_tau (mul_pos two_pos hc)).congr fun τ ↦ by
      congr 1; push_cast; ring
  have hp0 := tendsto_tprod_euler_scale hc
  have hfac : ∀ u : ℂ, Tendsto (fun τ : ℂ ↦
      ∏' n : ℕ, (1 + cexp (2 * π * I * ((c : ℂ) * τ)) ^ (n + 1) * u))
      (comap Complex.im atTop) (𝓝 1) := fun u ↦ by
    refine (TauCeti.tendsto_tprod_one_sub_pow_mul (w := fun _ ↦ -u) hq
      (by simpa using hq.mul_const (-u))).congr fun τ ↦ tprod_congr fun n ↦ by ring
  have hprod : Tendsto (fun τ : ℂ ↦
      cexp (-π * I * w) * (1 + cexp (2 * π * I * w)) *
        ((∏' n : ℕ, (1 - cexp (2 * π * I * ((c : ℂ) * τ)) ^ (n + 1))) *
          (∏' n : ℕ, (1 + cexp (2 * π * I * ((c : ℂ) * τ)) ^ (n + 1) * cexp (2 * π * I * w))) *
          (∏' n : ℕ,
            (1 + cexp (2 * π * I * ((c : ℂ) * τ)) ^ (n + 1) * (cexp (2 * π * I * w))⁻¹))))
      (comap Complex.im atTop) (𝓝 (cexp (-π * I * w) * (1 + cexp (2 * π * I * w)))) := by
    simpa using tendsto_const_nhds.mul
      ((hp0.mul (hfac (cexp (2 * π * I * w)))).mul (hfac (cexp (2 * π * I * w))⁻¹))
  refine hprod.congr' ?_
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with τ (hτ : 0 < τ.im)
  have hcτ : 0 < ((c : ℂ) * τ).im := by rw [Complex.im_ofReal_mul]; exact mul_pos hc hτ
  have hq_norm : ‖cexp (2 * π * I * ((c : ℂ) * τ))‖ < 1 :=
    UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨(c : ℂ) * τ, hcτ⟩
  have hm0 : Multipliable fun n : ℕ ↦ 1 - cexp (2 * π * I * ((c : ℂ) * τ)) ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq_norm 1
  have hm1 : Multipliable fun n : ℕ ↦
      1 + cexp (2 * π * I * ((c : ℂ) * τ)) ^ (n + 1) * cexp (2 * π * I * w) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq_norm (-cexp (2 * π * I * w))
  have hm2 : Multipliable fun n : ℕ ↦
      1 + cexp (2 * π * I * ((c : ℂ) * τ)) ^ (n + 1) * (cexp (2 * π * I * w))⁻¹ := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq_norm (-(cexp (2 * π * I * w))⁻¹)
  rw [jacobiTheta10_eq_tprod hcτ, (hm0.mul hm1).tprod_mul hm2, hm0.tprod_mul hm1]
  have hexp : cexp (-π * I * ((c : ℂ) * τ) / 4) * cexp (π * I * ((c : ℂ) * τ) / 4 - π * I * w) =
      cexp (-π * I * w) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc cexp (-π * I * w) * (1 + cexp (2 * π * I * w)) * _
      = (cexp (-π * I * ((c : ℂ) * τ) / 4) * cexp (π * I * ((c : ℂ) * τ) / 4 - π * I * w)) *
          (1 + cexp (2 * π * I * w)) * _ := by rw [hexp]
    _ = _ := by ring

/-- Leading $q$-asymptotics of $\vartheta_{11}(c\tau, w)$ as $\mathrm{Im}\,\tau \to +\infty$
for `0 < c` and fixed $w \in \mathbb{C}$. -/
theorem tendsto_jacobiTheta11_scale {c : ℝ} (hc : 0 < c) (w : ℂ) :
    Tendsto (fun τ : ℂ ↦ cexp (-π * I * ((c : ℂ) * τ) / 4) * jacobiTheta11 ((c : ℂ) * τ) w)
      (comap Complex.im atTop) (𝓝 (-I * cexp (-π * I * w) * (1 - cexp (2 * π * I * w)))) := by
  have h := tendsto_jacobiTheta10_scale hc (w + 1 / 2)
  have hlim : cexp (-π * I * (w + 1 / 2)) * (1 + cexp (2 * π * I * (w + 1 / 2))) =
      -I * cexp (-π * I * w) * (1 - cexp (2 * π * I * w)) := by
    have hpi2 : cexp (-(π / 2 * I)) = -I := by
      rw [Complex.exp_neg, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two,
        zero_add, one_mul, inv_I]
    rw [show -π * I * (w + 1 / 2) = -π * I * w + -(π / 2 * I) by ring,
      Complex.exp_add, hpi2,
      show 2 * π * I * (w + 1 / 2) = 2 * π * I * w + π * I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [hlim] at h
  simpa only [jacobiTheta10_add_half] using h

/-- For fixed $w \in \mathbb{C}$, $\vartheta_{00}(2\tau, w + \tau/2) \to 1$ as
$\mathrm{Im}\,\tau \to +\infty$. -/
theorem tendsto_jacobiTheta00_two_add_half_tau (w : ℂ) :
    Tendsto (fun τ : ℂ ↦ jacobiTheta00 (2 * τ) (w + τ / 2)) (comap Complex.im atTop) (𝓝 1) := by
  have hq2 : Tendsto (fun τ : ℂ ↦ cexp (2 * π * I * (2 * τ)))
      (comap Complex.im atTop) (𝓝 0) :=
    (tendsto_cexp_const_mul_tau (by norm_num : (0 : ℝ) < 4)).congr fun τ ↦ by
      congr 1; push_cast; ring
  have hp0 : Tendsto (fun τ : ℂ ↦ ∏' n : ℕ, (1 - cexp (2 * π * I * (2 * τ)) ^ (n + 1)))
      (comap Complex.im atTop) (𝓝 1) :=
    (tendsto_tprod_euler_scale two_pos).congr fun τ ↦ by push_cast; rfl
  have hp1 : Tendsto (fun τ : ℂ ↦
      ∏' n : ℕ, (1 + cexp (π * I * (2 * τ)) ^ (2 * n + 1) * cexp (2 * π * I * (w + τ / 2))))
      (comap Complex.im atTop) (𝓝 1) := by
    have hqw : Tendsto (fun τ : ℂ ↦
        cexp (2 * π * I * (2 * τ)) *
          (-((cexp (π * I * (2 * τ)))⁻¹ * cexp (2 * π * I * (w + τ / 2)))))
        (comap Complex.im atTop) (𝓝 0) := by
      have h3 : Tendsto (fun τ : ℂ ↦ -cexp (2 * π * I * w) * cexp (((3 : ℝ) * π * I * τ)))
          (comap Complex.im atTop) (𝓝 0) := by
        simpa using (tendsto_cexp_const_mul_tau (by norm_num : (0 : ℝ) < 3)).const_mul
          (-cexp (2 * π * I * w))
      refine h3.congr fun τ ↦ ?_
      rw [TauCeti.UpperHalfPlane.exp_two_pi_I_eq_exp_pi_I_sq (2 * τ)]
      field_simp [Complex.exp_ne_zero (π * I * (2 * τ))]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    refine (TauCeti.tendsto_tprod_one_sub_pow_mul hq2 hqw).congr fun τ ↦ tprod_congr fun n ↦ ?_
    rw [TauCeti.UpperHalfPlane.exp_two_pi_I_eq_exp_pi_I_sq (2 * τ), ← pow_mul,
      show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ]
    field_simp [Complex.exp_ne_zero (π * I * (2 * τ))]; ring
  have hp2 : Tendsto (fun τ : ℂ ↦
      ∏' n : ℕ,
        (1 + cexp (π * I * (2 * τ)) ^ (2 * n + 1) * (cexp (2 * π * I * (w + τ / 2)))⁻¹))
      (comap Complex.im atTop) (𝓝 1) := by
    have hqw : Tendsto (fun τ : ℂ ↦
        cexp (2 * π * I * (2 * τ)) *
          (-((cexp (π * I * (2 * τ)))⁻¹ * (cexp (2 * π * I * (w + τ / 2)))⁻¹)))
        (comap Complex.im atTop) (𝓝 0) := by
      have h1 : Tendsto (fun τ : ℂ ↦ -cexp (-2 * π * I * w) * cexp (((1 : ℝ) * π * I * τ)))
          (comap Complex.im atTop) (𝓝 0) := by
        simpa using (tendsto_cexp_const_mul_tau one_pos).const_mul (-cexp (-2 * π * I * w))
      refine h1.congr fun τ ↦ ?_
      rw [TauCeti.UpperHalfPlane.exp_two_pi_I_eq_exp_pi_I_sq (2 * τ), ← Complex.exp_neg]
      field_simp [Complex.exp_ne_zero (π * I * (2 * τ))]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 2; push_cast; ring
    refine (TauCeti.tendsto_tprod_one_sub_pow_mul hq2 hqw).congr fun τ ↦ tprod_congr fun n ↦ ?_
    rw [TauCeti.UpperHalfPlane.exp_two_pi_I_eq_exp_pi_I_sq (2 * τ), ← pow_mul,
      show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ]
    field_simp [Complex.exp_ne_zero (π * I * (2 * τ))]; ring
  refine ((hp0.mul hp1).mul hp2 |>.congr' ?_).trans (by simp)
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with τ (hτ : 0 < τ.im)
  have h2τ : 0 < (2 * τ).im := by
    rw [show (2 : ℂ) * τ = ((2 : ℝ) : ℂ) * τ by push_cast; rfl, Complex.im_ofReal_mul]
    linarith
  have hq_norm : ‖cexp (2 * π * I * (2 * τ))‖ < 1 :=
    UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨2 * τ, h2τ⟩
  have hq_sq := TauCeti.UpperHalfPlane.exp_two_pi_I_eq_exp_pi_I_sq (2 * τ)
  have hs0 : cexp (π * I * (2 * τ)) ≠ 0 := Complex.exp_ne_zero _
  have hm0 : Multipliable fun n : ℕ ↦ 1 - cexp (2 * π * I * (2 * τ)) ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq_norm 1
  have hm_odd : ∀ u : ℂ,
      Multipliable fun n : ℕ ↦ 1 + cexp (π * I * (2 * τ)) ^ (2 * n + 1) * u := fun u ↦ by
    refine (TauCeti.multipliable_one_sub_pow_mul hq_norm
      (-(cexp (π * I * (2 * τ)))⁻¹ * u)).congr fun n ↦ ?_
    rw [hq_sq, ← pow_mul, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ]
    field_simp [hs0]; ring
  rw [jacobiTheta00_eq_tprod h2τ, (hm0.mul (hm_odd _)).tprod_mul (hm_odd _),
    hm0.tprod_mul (hm_odd _)]

/-- For fixed $w \in \mathbb{C}$, $\vartheta_{01}(2\tau, w + \tau/2) \to 1$ as
$\mathrm{Im}\,\tau \to +\infty$. -/
theorem tendsto_jacobiTheta01_two_add_half_tau (w : ℂ) :
    Tendsto (fun τ : ℂ ↦ jacobiTheta01 (2 * τ) (w + τ / 2)) (comap Complex.im atTop) (𝓝 1) := by
  refine (tendsto_jacobiTheta00_two_add_half_tau (w + 1 / 2)).congr fun τ ↦ ?_
  rw [← jacobiTheta00_add_half]
  congr 1; ring

/-- For fixed $w \in \mathbb{C}$, $\vartheta_{10}(2\tau, w + \tau/2) \to e^{-\pi i w}$ as
$\mathrm{Im}\,\tau \to +\infty$. -/
theorem tendsto_jacobiTheta10_two_add_half_tau (w : ℂ) :
    Tendsto (fun τ : ℂ ↦ jacobiTheta10 (2 * τ) (w + τ / 2))
      (comap Complex.im atTop) (𝓝 (cexp (-π * I * w))) := by
  have hq2 : Tendsto (fun τ : ℂ ↦ cexp (2 * π * I * (2 * τ)))
      (comap Complex.im atTop) (𝓝 0) :=
    (tendsto_cexp_const_mul_tau (by norm_num : (0 : ℝ) < 4)).congr fun τ ↦ by
      congr 1; push_cast; ring
  have hu : Tendsto (fun τ : ℂ ↦ cexp (2 * π * I * (w + τ / 2)))
      (comap Complex.im atTop) (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℂ ↦ cexp (2 * π * I * w) * cexp (((1 : ℝ) * π * I * τ)))
        (comap Complex.im atTop) (𝓝 0) := by
      simpa using (tendsto_cexp_const_mul_tau one_pos).const_mul (cexp (2 * π * I * w))
    refine h1.congr fun τ ↦ ?_
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hp0 : Tendsto (fun τ : ℂ ↦ ∏' n : ℕ, (1 - cexp (2 * π * I * (2 * τ)) ^ (n + 1)))
      (comap Complex.im atTop) (𝓝 1) :=
    (tendsto_tprod_euler_scale two_pos).congr fun τ ↦ by push_cast; rfl
  have hp1 : Tendsto (fun τ : ℂ ↦
      ∏' n : ℕ, (1 + cexp (2 * π * I * (2 * τ)) ^ (n + 1) * cexp (2 * π * I * (w + τ / 2))))
      (comap Complex.im atTop) (𝓝 1) := by
    refine (TauCeti.tendsto_tprod_one_sub_pow_mul (w := fun τ ↦ -cexp (2 * π * I * (w + τ / 2)))
      hq2 (by simpa using hq2.mul hu.neg)).congr fun τ ↦ tprod_congr fun n ↦ by ring
  have hp2 : Tendsto (fun τ : ℂ ↦
      ∏' n : ℕ,
        (1 + cexp (2 * π * I * (2 * τ)) ^ (n + 1) * (cexp (2 * π * I * (w + τ / 2)))⁻¹))
      (comap Complex.im atTop) (𝓝 1) := by
    have hqw : Tendsto (fun τ : ℂ ↦
        cexp (2 * π * I * (2 * τ)) * (-(cexp (2 * π * I * (w + τ / 2)))⁻¹))
        (comap Complex.im atTop) (𝓝 0) := by
      have h3 : Tendsto (fun τ : ℂ ↦ -cexp (-2 * π * I * w) * cexp (((3 : ℝ) * π * I * τ)))
          (comap Complex.im atTop) (𝓝 0) := by
        simpa using (tendsto_cexp_const_mul_tau (by norm_num : (0 : ℝ) < 3)).const_mul
          (-cexp (-2 * π * I * w))
      refine h3.congr fun τ ↦ ?_
      have hew : (cexp (2 * π * I * (w + τ / 2)))⁻¹ = cexp (-(2 * π * I * (w + τ / 2))) :=
        (Complex.exp_neg _).symm
      rw [hew, mul_neg, neg_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    refine (TauCeti.tendsto_tprod_one_sub_pow_mul hq2 hqw).congr fun τ ↦
      tprod_congr fun n ↦ by ring
  have hmain : Tendsto (fun τ : ℂ ↦
      cexp (-π * I * w) * (1 + cexp (2 * π * I * (w + τ / 2))) *
        ((∏' n : ℕ, (1 - cexp (2 * π * I * (2 * τ)) ^ (n + 1))) *
          (∏' n : ℕ,
            (1 + cexp (2 * π * I * (2 * τ)) ^ (n + 1) * cexp (2 * π * I * (w + τ / 2)))) *
          (∏' n : ℕ,
            (1 + cexp (2 * π * I * (2 * τ)) ^ (n + 1) * (cexp (2 * π * I * (w + τ / 2)))⁻¹))))
      (comap Complex.im atTop) (𝓝 (cexp (-π * I * w))) := by
    have hpre : Tendsto (fun τ : ℂ ↦ cexp (-π * I * w) * (1 + cexp (2 * π * I * (w + τ / 2))))
        (comap Complex.im atTop) (𝓝 (cexp (-π * I * w))) := by
      simpa using (tendsto_const_nhds (x := cexp (-π * I * w))).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).add hu)
    simpa using hpre.mul ((hp0.mul hp1).mul hp2)
  refine hmain.congr' ?_
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with τ (hτ : 0 < τ.im)
  have h2τ : 0 < (2 * τ).im := by
    rw [show (2 : ℂ) * τ = ((2 : ℝ) : ℂ) * τ by push_cast; rfl, Complex.im_ofReal_mul]
    linarith
  have hq_norm : ‖cexp (2 * π * I * (2 * τ))‖ < 1 :=
    UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨2 * τ, h2τ⟩
  have hm0 : Multipliable fun n : ℕ ↦ 1 - cexp (2 * π * I * (2 * τ)) ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq_norm 1
  have hm1 : Multipliable fun n : ℕ ↦
      1 + cexp (2 * π * I * (2 * τ)) ^ (n + 1) * cexp (2 * π * I * (w + τ / 2)) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq_norm (-cexp (2 * π * I * (w + τ / 2)))
  have hm2 : Multipliable fun n : ℕ ↦
      1 + cexp (2 * π * I * (2 * τ)) ^ (n + 1) * (cexp (2 * π * I * (w + τ / 2)))⁻¹ := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq_norm (-(cexp (2 * π * I * (w + τ / 2)))⁻¹)
  rw [jacobiTheta10_eq_tprod h2τ, (hm0.mul hm1).tprod_mul hm2, hm0.tprod_mul hm1,
    show π * I * (2 * τ) / 4 - π * I * (w + τ / 2) = -π * I * w by ring]

/-- For fixed $w \in \mathbb{C}$, $\vartheta_{11}(2\tau, w + \tau/2) \to -i e^{-\pi i w}$ as
$\mathrm{Im}\,\tau \to +\infty$. -/
theorem tendsto_jacobiTheta11_two_add_half_tau (w : ℂ) :
    Tendsto (fun τ : ℂ ↦ jacobiTheta11 (2 * τ) (w + τ / 2))
      (comap Complex.im atTop) (𝓝 (-I * cexp (-π * I * w))) := by
  have h := tendsto_jacobiTheta10_two_add_half_tau (w + 1 / 2)
  have hlim : cexp (-π * I * (w + 1 / 2)) = -I * cexp (-π * I * w) := by
    have hpi2 : cexp (-(π / 2 * I)) = -I := by
      rw [Complex.exp_neg, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two,
        zero_add, one_mul, inv_I]
    rw [show -π * I * (w + 1 / 2) = -π * I * w + -(π / 2 * I) by ring,
      Complex.exp_add, hpi2]
    ring
  rw [hlim] at h
  refine h.congr fun τ ↦ ?_
  rw [← jacobiTheta10_add_half]
  congr 1; ring

/-- Any fixed $z \in \mathbb{C}$ with $\mathrm{Im}\,z < 0$ eventually lies in
`InSmallN4Strip τ z` as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem eventually_inSmallN4Strip {z : ℂ} (hz : z.im < 0) :
    ∀ᶠ τ : ℂ in comap Complex.im atTop, InSmallN4Strip τ z := by
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop (-2 * z.im))] with τ (hτ : -2 * z.im < τ.im)
  rw [inSmallN4Strip_iff]
  exact ⟨by linarith, hz⟩

/-- Nonvanishing of $1 - e^{c \pi i z}$ whenever $c \ne 0$ and $\mathrm{Im}\,z < 0$. -/
theorem one_sub_cexp_ne_zero_of_im_neg {c : ℝ} (hc : c ≠ 0) {z : ℂ} (hz : z.im < 0) :
    1 - cexp ((c : ℂ) * π * I * z) ≠ 0 := by
  intro h
  have heq : cexp ((c : ℂ) * π * I * z) = 1 := (sub_eq_zero.mp h).symm
  have hnorm := congrArg norm heq
  rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at hnorm
  have hre : ((c : ℂ) * π * I * z).re = -(c * π) * z.im := by simp [Complex.mul_re]
  rw [hre, mul_eq_zero, neg_eq_zero, mul_eq_zero] at hnorm
  rcases hnorm with (rfl | hpi) | hzim
  · exact hc rfl
  · exact Real.pi_ne_zero hpi
  · exact hz.ne hzim

end Papers.arxiv_2301_04028
