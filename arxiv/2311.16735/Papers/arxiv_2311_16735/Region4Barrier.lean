module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas L. P. Lundström, Gunnar J.
   Söderbacka, "Estimates of size of cycle in a predator-prey system II", arXiv:2311.16735 (v1),
   https://arxiv.org/abs/2311.16735. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2311.16735/README.md.
-/

public import Papers.arxiv_2311_16735.Region23

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Region 4 Barrier and Crossing Estimates

Formalizes the Region 4 barrier calculus from Section 4 of Lundström–Söderbacka
(`arXiv:2311.16735v1`): `reg4F`, `reg4B`, `etaParam`, Lemma 4.5 (`le:lemma20`),
Lemma 4.6 (`le:lemma21`), and Lemma 4.4 (`le:lemma18`).

## Main declarations

* `Papers.«arxiv-2311.16735».Params.reg4F`, `Params.reg4B`, `Params.etaParam`
* `Papers.«arxiv-2311.16735».Params.lemma4_5_barrier_lt`, `Params.lemma4_5_reg4B_lt` (`le:lemma20`)
* `Papers.«arxiv-2311.16735».Params.lemma4_6_exit` (`le:lemma21`)
* `Papers.«arxiv-2311.16735».Params.lemma4_4_crossing` (`le:lemma18`)

## Source correspondence

* `Estimates_II_2023_11_final.tex` (`arXiv:2311.16735v1`):
  - Section 4 ("Estimates in Region 4", lines 1904–1975 and 2275–2465): Eq. `eq:etadef`,
    Lemma 4.4 (`le:lemma18`), Lemma 4.5 (`le:lemma20`), and Lemma 4.6 (`le:lemma21`).

-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2311_16735

namespace Params

/-! ### 1. Region 4 Barrier Functions `F`, `B`, and `η` -/

/-- Integrating factor `F(y) = (y + a)^{k₁} / (y^{k₂} (1 - y)^{k₃})` from `Eq. (4.16)`, where
`k₁ = (a + λ) / (a (a + 1))`, `k₂ = λ / a`, and `k₃ = (1 - λ) / (1 + a)`. -/
noncomputable def reg4F (p : Params) (y : ℝ) : ℝ :=
  (y + p.a) ^ ((p.a + p.lam) / (p.a * (p.a + 1))) /
    (y ^ (p.lam / p.a) * (1 - y) ^ ((1 - p.lam) / (p.a + 1)))

theorem reg4F_def (p : Params) (y : ℝ) :
    p.reg4F y = (y + p.a) ^ ((p.a + p.lam) / (p.a * (p.a + 1))) /
      (y ^ (p.lam / p.a) * (1 - y) ^ ((1 - p.lam) / (p.a + 1))) := rfl

/-- Normalized barrier factor `B(s) = F(s) / F(λ)` written in the four-factor form of
`Lemma 4.5` (`le:lemma20`). -/
noncomputable def reg4B (p : Params) (s : ℝ) : ℝ :=
  ((s + p.a) / s) ^ (p.lam / p.a) *
    (p.lam / (p.lam + p.a)) ^ (p.lam / p.a) *
    (((1 - p.lam) * (s + p.a)) / (1 - s)) ^ ((1 - p.lam) / (1 + p.a)) *
    (1 / (p.lam + p.a)) ^ ((1 - p.lam) / (1 + p.a))

theorem reg4B_def (p : Params) (s : ℝ) :
    p.reg4B s =
      ((s + p.a) / s) ^ (p.lam / p.a) *
        (p.lam / (p.lam + p.a)) ^ (p.lam / p.a) *
        (((1 - p.lam) * (s + p.a)) / (1 - s)) ^ ((1 - p.lam) / (1 + p.a)) *
        (1 / (p.lam + p.a)) ^ ((1 - p.lam) / (1 + p.a)) := rfl

/-- Explicit exponential upper barrier `η(a, λ, m)` from `Eq. (4.9)` (`eq:etadef`). -/
noncomputable def etaParam (p : Params) (k s_gamma x₃ : ℝ) : ℝ :=
  (Real.exp (p.lam / s_gamma) * ((s_gamma + p.a) / (1 - s_gamma)) * (1 / (p.a + p.lam))) ^
    (p.m / k) * x₃

theorem etaParam_def (p : Params) (k s_gamma x₃ : ℝ) :
    p.etaParam k s_gamma x₃ =
      (Real.exp (p.lam / s_gamma) * ((s_gamma + p.a) / (1 - s_gamma)) *
        (1 / (p.a + p.lam))) ^ (p.m / k) * x₃ := rfl

lemma reg4F_pos (p : Params) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) : 0 < p.reg4F y := by
  rw [reg4F_def]
  have ha := p.ha
  have h1 : 0 < y + p.a := add_pos hy0 ha
  have h2 : 0 < 1 - y := sub_pos.mpr hy1
  exact div_pos (Real.rpow_pos_of_pos h1 _) (mul_pos (Real.rpow_pos_of_pos hy0 _)
    (Real.rpow_pos_of_pos h2 _))

lemma reg4B_pos (p : Params) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < p.reg4B s := by
  rw [reg4B_def]
  have ha := p.ha
  have hl := p.hlam
  have hl1 : 0 < 1 - p.lam := by linarith [p.hcond, p.ha]
  have h1 : 0 < (s + p.a) / s := div_pos (add_pos hs0 ha) hs0
  have h2 : 0 < p.lam / (p.lam + p.a) := div_pos hl (add_pos hl ha)
  have h3 : 0 < ((1 - p.lam) * (s + p.a)) / (1 - s) :=
    div_pos (mul_pos hl1 (add_pos hs0 ha)) (sub_pos.mpr hs1)
  have h4 : 0 < 1 / (p.lam + p.a) := one_div_pos.mpr (add_pos hl ha)
  exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _))
    (Real.rpow_pos_of_pos h3 _)) (Real.rpow_pos_of_pos h4 _)

lemma reg4B_lam (p : Params) : p.reg4B p.lam = 1 := by
  rw [reg4B_def]
  have ha := p.ha
  have hl := p.hlam
  have hl1 : 0 < 1 - p.lam := by linarith [p.hcond, p.ha]
  have h1 : ((p.lam + p.a) / p.lam) * (p.lam / (p.lam + p.a)) = 1 := by
    field_simp [hl.ne', (add_pos hl ha).ne']
  have h2 : (((1 - p.lam) * (p.lam + p.a)) / (1 - p.lam)) * (1 / (p.lam + p.a)) = 1 := by
    field_simp [hl1.ne', (add_pos hl ha).ne']
  rw [← Real.mul_rpow (div_pos (add_pos hl ha) hl).le (div_pos hl (add_pos hl ha)).le,
    h1, Real.one_rpow, one_mul,
    ← Real.mul_rpow (div_pos (mul_pos hl1 (add_pos hl ha)) hl1).le
      (one_div_pos.mpr (add_pos hl ha)).le,
    h2, Real.one_rpow]

lemma reg4F_div_reg4F_lam (p : Params) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    p.reg4F s / p.reg4F p.lam = p.reg4B s := by
  have ha := p.ha
  have hl := p.hlam
  have hl1 : 0 < 1 - p.lam := by linarith [p.hcond, p.ha]
  have hlam_lt1 : p.lam < 1 := by linarith [p.hcond, p.ha]
  have hs1_pos : 0 < 1 - s := sub_pos.mpr hs1
  have hsa_pos : 0 < s + p.a := add_pos hs0 ha
  have hla_pos : 0 < p.lam + p.a := add_pos hl ha
  let k₂ := p.lam / p.a
  let k₃ := (1 - p.lam) / (p.a + 1)
  have hk_sum : (p.a + p.lam) / (p.a * (p.a + 1)) = k₂ + k₃ := by
    dsimp [k₂, k₃]
    field_simp [ha.ne', (by positivity : p.a + 1 ≠ 0)]
    ring
  have hFs_pos : 0 < p.reg4F s := p.reg4F_pos hs0 hs1
  have hFl_pos : 0 < p.reg4F p.lam := p.reg4F_pos hl hlam_lt1
  have hBs_pos : 0 < p.reg4B s := p.reg4B_pos hs0 hs1
  have h_lF : ∀ y : ℝ, 0 < y → y < 1 →
      Real.log (p.reg4F y) =
      (k₂ + k₃) * Real.log (y + p.a) - k₂ * Real.log y - k₃ * Real.log (1 - y) :=
    fun y hy0 hy1 ↦ by
      have hya : 0 < y + p.a := add_pos hy0 ha
      have hy1' : 0 < 1 - y := sub_pos.mpr hy1
      rw [reg4F_def, Real.log_div (Real.rpow_pos_of_pos hya _).ne'
        (mul_pos (Real.rpow_pos_of_pos hy0 _) (Real.rpow_pos_of_pos hy1' _)).ne',
        Real.log_mul (Real.rpow_pos_of_pos hy0 _).ne' (Real.rpow_pos_of_pos hy1' _).ne',
        Real.log_rpow hya, Real.log_rpow hy0, Real.log_rpow hy1', hk_sum]
      dsimp [k₂, k₃]
      ring
  have h_log : Real.log (p.reg4F s / p.reg4F p.lam) = Real.log (p.reg4B s) := by
    rw [Real.log_div hFs_pos.ne' hFl_pos.ne', h_lF s hs0 hs1, h_lF p.lam hl hlam_lt1]
    have hB_pos1 : 0 < ((s + p.a) / s) ^ k₂ := Real.rpow_pos_of_pos (div_pos hsa_pos hs0) _
    have hB_pos2 : 0 < (p.lam / (p.lam + p.a)) ^ k₂ := Real.rpow_pos_of_pos (div_pos hl hla_pos) _
    have hB_pos3 : 0 < (((1 - p.lam) * (s + p.a)) / (1 - s)) ^ ((1 - p.lam) / (1 + p.a)) :=
      Real.rpow_pos_of_pos (div_pos (mul_pos hl1 hsa_pos) hs1_pos) _
    have hB_pos4 : 0 < (1 / (p.lam + p.a)) ^ ((1 - p.lam) / (1 + p.a)) :=
      Real.rpow_pos_of_pos (one_div_pos.mpr hla_pos) _
    rw [reg4B_def, Real.log_mul (mul_pos (mul_pos hB_pos1 hB_pos2) hB_pos3).ne' hB_pos4.ne',
      Real.log_mul (mul_pos hB_pos1 hB_pos2).ne' hB_pos3.ne',
      Real.log_mul hB_pos1.ne' hB_pos2.ne',
      Real.log_rpow (div_pos hsa_pos hs0), Real.log_rpow (div_pos hl hla_pos),
      Real.log_rpow (div_pos (mul_pos hl1 hsa_pos) hs1_pos),
      Real.log_rpow (one_div_pos.mpr hla_pos),
      Real.log_div hsa_pos.ne' hs0.ne', Real.log_div hl.ne' hla_pos.ne',
      Real.log_div (mul_pos hl1 hsa_pos).ne' hs1_pos.ne', Real.log_mul hl1.ne' hsa_pos.ne',
      Real.log_div one_ne_zero hla_pos.ne', Real.log_one]
    rw [show 1 + p.a = p.a + 1 by ring]
    dsimp [k₃]
    ring
  exact Real.log_injOn_pos (div_pos hFs_pos hFl_pos) hBs_pos h_log


/-! ### 2. Proof of Lemma 4.5 (`le:lemma20`) -/

private lemma reg4_partial_frac (p : Params) {s : ℝ} (hs0 : s ≠ 0) (hs1 : 1 - s ≠ 0)
    (hsa : s + p.a ≠ 0) :
    ((p.a + p.lam) / (p.a * (p.a + 1))) / (s + p.a) -
      (p.lam / p.a) / s + ((1 - p.lam) / (p.a + 1)) / (1 - s) =
      (s - p.lam) / (s * ((1 - s) * (s + p.a))) := by
  have ha0 : p.a ≠ 0 := p.ha.ne'
  have ha1 : p.a + 1 ≠ 0 := by positivity [p.ha]
  field_simp [hs0, hs1, hsa, ha0, ha1]
  ring

private lemma hasDerivAt_log_reg4F (p : Params) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    HasDerivAt (fun s ↦ Real.log (p.reg4F s))
      ((y - p.lam) / (y * p.h y)) y := by
  have h1 := sub_pos.mpr hy1
  have h2 : 0 < y + p.a := add_pos hy0 p.ha
  let k₁ := (p.a + p.lam) / (p.a * (p.a + 1))
  let k₂ := p.lam / p.a
  let k₃ := (1 - p.lam) / (p.a + 1)
  have hev : (fun s ↦ Real.log (p.reg4F s)) =ᶠ[𝓝 y]
      fun s ↦ k₁ * Real.log (s + p.a) - k₂ * Real.log s - k₃ * Real.log (1 - s) := by
    filter_upwards [Ioo_mem_nhds hy0 hy1] with s hs
    have hsa : 0 < s + p.a := add_pos hs.1 p.ha
    have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
    rw [reg4F_def, Real.log_div (Real.rpow_pos_of_pos hsa _).ne'
      (mul_pos (Real.rpow_pos_of_pos hs.1 _) (Real.rpow_pos_of_pos hs1 _)).ne',
      Real.log_mul (Real.rpow_pos_of_pos hs.1 _).ne' (Real.rpow_pos_of_pos hs1 _).ne',
      Real.log_rpow hsa, Real.log_rpow hs.1, Real.log_rpow hs1]
    ring
  have hd_sa : HasDerivAt (fun s ↦ Real.log (s + p.a)) (1 / (y + p.a)) y := by
    have h_aff : HasDerivAt (fun s ↦ s + p.a) 1 y := (hasDerivAt_id' y).add_const p.a
    have := (Real.hasDerivAt_log h2.ne').comp y h_aff
    simpa only [Function.comp_def, mul_one, one_div] using this
  have hd_s : HasDerivAt Real.log (1 / y) y := by
    simpa only [one_div] using Real.hasDerivAt_log hy0.ne'
  have hd_1s : HasDerivAt (fun s ↦ Real.log (1 - s)) (-1 / (1 - y)) y := by
    have h_aff : HasDerivAt (fun s ↦ 1 - s) (-1) y :=
      ((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)).congr_deriv (by ring)
    have := (Real.hasDerivAt_log h1.ne').comp y h_aff
    refine this.congr_deriv ?_
    ring
  have hd_rhs := ((hd_sa.const_mul k₁).fun_sub (hd_s.const_mul k₂)).fun_sub (hd_1s.const_mul k₃)
  refine (hd_rhs.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [h_apply, ← p.reg4_partial_frac hy0.ne' h1.ne' h2.ne']
  dsimp [k₁, k₂, k₃]
  ring

/-- **Lemma 4.5 (`le:lemma20`, part 1 — Eq. `e7a`)**: as long as a positive solution `γ` on
`[t₃, T]` starts at `γ t₃ = (λ, x₃)` with `x₃ < (1 - k) h(λ)` and remains in `x < (1 - k) h(s)`
and `λ < s < 1` on `(t₃, T]`, it satisfies `x(t) < x₃ · B(s(t))^{m / k}` for all `t ∈ (t₃, T]`. -/
theorem lemma4_5_barrier_lt (p : Params) {γ : ℝ → ℝ × ℝ} {t₃ T k x₃ : ℝ}
    (hγ : p.IsPositiveSolOn γ (Icc t₃ T)) (ht : t₃ < T) (hk0 : 0 < k)
    (hinit : γ t₃ = (p.lam, x₃))
    (hx_lt : ∀ t ∈ Icc t₃ T, (γ t).2 < (1 - k) * p.h (γ t).1)
    (hs_mem : ∀ t ∈ Ioc t₃ T, p.lam < (γ t).1 ∧ (γ t).1 < 1) :
    ∀ t ∈ Ioc t₃ T, (γ t).2 < x₃ * p.reg4B (γ t).1 ^ (p.m / k) := by
  have hx₃_pos : 0 < x₃ := by
    have := hγ.x_pos (left_mem_Icc.mpr ht.le)
    rwa [hinit] at this
  let L : ℝ → ℝ := fun t ↦ Real.log (γ t).2 - (p.m / k) * Real.log (p.reg4F (γ t).1)
  have hs_range : ∀ t ∈ Icc t₃ T, 0 < (γ t).1 ∧ (γ t).1 < 1 := fun t htm ↦ by
    rcases eq_or_lt_of_le htm.1 with rfl | ht_gt
    · rw [hinit]; exact ⟨p.hlam, by linarith [p.hcond, p.ha]⟩
    · have := hs_mem t ⟨ht_gt, htm.2⟩
      exact ⟨p.hlam.trans this.1, this.2⟩
  have hL_cont : ContinuousOn L (Icc t₃ T) := by
    have hcont_s : ContinuousOn (fun t ↦ (γ t).1) (Icc t₃ T) :=
      continuousOn_fst.comp hγ.continuousOn (mapsTo_univ _ _)
    have hcont_x : ContinuousOn (fun t ↦ (γ t).2) (Icc t₃ T) :=
      continuousOn_snd.comp hγ.continuousOn (mapsTo_univ _ _)
    have hlog_x : ContinuousOn (fun t ↦ Real.log (γ t).2) (Icc t₃ T) :=
      Real.continuousOn_log.comp hcont_x fun t htm ↦ (hγ.x_pos htm).ne'
    let k₁ := (p.a + p.lam) / (p.a * (p.a + 1))
    let k₂ := p.lam / p.a
    let k₃ := (1 - p.lam) / (p.a + 1)
    have hlog_F_eq : EqOn (fun t ↦ Real.log (p.reg4F (γ t).1))
        (fun t ↦ k₁ * Real.log ((γ t).1 + p.a) - k₂ * Real.log (γ t).1 -
          k₃ * Real.log (1 - (γ t).1)) (Icc t₃ T) := fun t htm ↦ by
      have hs0 := (hs_range t htm).1
      have hs1 := (hs_range t htm).2
      have hsa : 0 < (γ t).1 + p.a := add_pos hs0 p.ha
      have h1s : 0 < 1 - (γ t).1 := sub_pos.mpr hs1
      dsimp only
      rw [reg4F_def, Real.log_div (Real.rpow_pos_of_pos hsa _).ne'
        (mul_pos (Real.rpow_pos_of_pos hs0 _) (Real.rpow_pos_of_pos h1s _)).ne',
        Real.log_mul (Real.rpow_pos_of_pos hs0 _).ne' (Real.rpow_pos_of_pos h1s _).ne',
        Real.log_rpow hsa, Real.log_rpow hs0, Real.log_rpow h1s]
      ring
    have hlog_F_cont : ContinuousOn (fun t ↦ Real.log (p.reg4F (γ t).1)) (Icc t₃ T) := by
      refine ContinuousOn.congr ?_ hlog_F_eq
      exact ((continuousOn_const.mul (Real.continuousOn_log.comp (hcont_s.add continuousOn_const)
        fun t htm ↦ (add_pos (hs_range t htm).1 p.ha).ne')).sub
        (continuousOn_const.mul (Real.continuousOn_log.comp hcont_s
          fun t htm ↦ (hs_range t htm).1.ne'))).sub
        (continuousOn_const.mul (Real.continuousOn_log.comp (continuousOn_const.sub hcont_s)
          fun t htm ↦ (sub_pos.mpr (hs_range t htm).2).ne'))
    exact hlog_x.sub (continuousOn_const.mul hlog_F_cont)
  have hL_deriv : ∀ t ∈ Ioo t₃ T,
      HasDerivAt L ((p.m / (k * p.h (γ t).1)) * ((γ t).1 - p.lam) *
        ((γ t).2 - (1 - k) * p.h (γ t).1)) t := fun t htm ↦ by
    have htm_cc := Ioo_subset_Icc_self htm
    have hds := hγ.hasDerivAt_s htm_cc
    have hdx := hγ.hasDerivAt_x htm_cc
    have hx0 := (hγ.x_pos htm_cc).ne'
    have hs_r := hs_range t htm_cc
    have hh_pos := p.h_pos_of_mem_Icc hs_r.1.le hs_r.2
    have hlog_x_d := (Real.hasDerivAt_log hx0).comp t hdx
    have hlog_F_d := (p.hasDerivAt_log_reg4F hs_r.1 hs_r.2).comp t hds
    have hd := hlog_x_d.fun_sub (hlog_F_d.const_mul (p.m / k))
    refine hd.congr_deriv ?_
    have hs0 := hs_r.1.ne'
    have hh0 := hh_pos.ne'
    have hk0' := hk0.ne'
    field_simp [hx0, hs0, hh0, hk0']
    ring
  have hL_anti : StrictAntiOn L (Icc t₃ T) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc t₃ T) hL_cont
      (fun t htm ↦ (hL_deriv t (interior_Icc (a := t₃) (b := T) ▸ htm)).hasDerivWithinAt)
      fun t htm ↦ ?_
    have htm' : t ∈ Ioo t₃ T := interior_Icc (a := t₃) (b := T) ▸ htm
    have htm_cc := Ioo_subset_Icc_self htm'
    have hs_r := hs_range t htm_cc
    have hh_pos := p.h_pos_of_mem_Icc hs_r.1.le hs_r.2
    have hs_gt := (hs_mem t ⟨htm'.1, htm'.2.le⟩).1
    have hfac1 : 0 < p.m / (k * p.h (γ t).1) := div_pos p.hm (mul_pos hk0 hh_pos)
    have hfac2 : 0 < (γ t).1 - p.lam := sub_pos.mpr hs_gt
    have hfac3 : (γ t).2 - (1 - k) * p.h (γ t).1 < 0 := sub_neg.mpr (hx_lt t htm_cc)
    exact mul_neg_of_pos_of_neg (mul_pos hfac1 hfac2) hfac3
  intro t htm
  have hlt := hL_anti (left_mem_Icc.mpr ht.le) (Ioc_subset_Icc_self htm) htm.1
  have hx_pos := hγ.x_pos (Ioc_subset_Icc_self htm)
  have hB_eq : p.reg4F (γ t).1 / p.reg4F p.lam = p.reg4B (γ t).1 :=
    p.reg4F_div_reg4F_lam (hs_range t (Ioc_subset_Icc_self htm)).1
      (hs_range t (Ioc_subset_Icc_self htm)).2
  have hFs_pos : 0 < p.reg4F (γ t).1 :=
    p.reg4F_pos (hs_range t (Ioc_subset_Icc_self htm)).1
      (hs_range t (Ioc_subset_Icc_self htm)).2
  have hFl_pos : 0 < p.reg4F p.lam := p.reg4F_pos p.hlam (by linarith [p.hcond, p.ha])
  have hB_pos : 0 < p.reg4B (γ t).1 :=
    p.reg4B_pos (hs_range t (Ioc_subset_Icc_self htm)).1
      (hs_range t (Ioc_subset_Icc_self htm)).2
  rw [← Real.log_lt_log_iff hx_pos (mul_pos hx₃_pos (Real.rpow_pos_of_pos hB_pos _)),
    Real.log_mul hx₃_pos.ne' (Real.rpow_pos_of_pos hB_pos _).ne',
    Real.log_rpow hB_pos, ← hB_eq, Real.log_div hFs_pos.ne' hFl_pos.ne']
  dsimp [L] at hlt
  rw [hinit] at hlt
  dsimp only at hlt
  linarith

/-- **Lemma 4.5 (`le:lemma20`, part 2 — Eq. `e7b`)**: for `s ∈ [0.5, 1)`,
`B(s) < exp(λ / s) · ((s + a) / (1 - s)) · (1 / (a + λ))`. -/
theorem lemma4_5_reg4B_lt (p : Params) {s : ℝ} (hs_lo : 1 / 2 ≤ s) (hs_hi : s < 1) :
    p.reg4B s < Real.exp (p.lam / s) * ((s + p.a) / (1 - s)) * (1 / (p.a + p.lam)) := by
  have hs0 : 0 < s := by linarith
  have ha := p.ha
  have hl := p.hlam
  have hs1_pos : 0 < 1 - s := sub_pos.mpr hs_hi
  have hsa_pos : 0 < s + p.a := add_pos hs0 ha
  have hla_pos : 0 < p.lam + p.a := add_pos hl ha
  have hl1_pos : 0 < 1 - p.lam := by linarith [p.hcond, p.ha]
  have h_e1 : ((s + p.a) / s) ^ (p.lam / p.a) < Real.exp (p.lam / s) := by
    have h1 : (s + p.a) / s = 1 + p.a / s := by field_simp [hs0.ne']
    have h2 : 1 + p.a / s < Real.exp (p.a / s) := by
      have := Real.add_one_lt_exp (div_pos ha hs0).ne'
      linarith
    have h3 : (1 + p.a / s) ^ (p.lam / p.a) < (Real.exp (p.a / s)) ^ (p.lam / p.a) :=
      Real.rpow_lt_rpow (by positivity) h2 (div_pos hl ha)
    have h4 : (Real.exp (p.a / s)) ^ (p.lam / p.a) = Real.exp (p.lam / s) := by
      rw [← Real.exp_mul, show (p.a / s) * (p.lam / p.a) = p.lam / s by
        field_simp [ha.ne', hs0.ne']]
    rw [h1]
    exact h3.trans_eq h4
  have h_e2 : (p.lam / (p.lam + p.a)) ^ (p.lam / p.a) < 1 :=
    Real.rpow_lt_one (div_pos hl hla_pos).le (div_lt_one hla_pos |>.mpr (by linarith))
      (div_pos hl ha)
  have hk3_lt1 : (1 - p.lam) / (1 + p.a) < 1 :=
    (div_lt_one (by positivity [ha])).mpr (by linarith)
  have hk3_pos : 0 < (1 - p.lam) / (1 + p.a) := div_pos hl1_pos (by positivity [ha])
  have h_e3 : (((1 - p.lam) * (s + p.a)) / (1 - s)) ^ ((1 - p.lam) / (1 + p.a)) <
      (s + p.a) / (1 - s) := by
    have h_base_gt1 : 1 < (s + p.a) / (1 - s) := (one_lt_div hs1_pos).mpr (by linarith)
    have h_inner_lt : ((1 - p.lam) * (s + p.a)) / (1 - s) < (s + p.a) / (1 - s) := by
      refine div_lt_div_of_pos_right ?_ hs1_pos
      nlinarith
    have h1 : (((1 - p.lam) * (s + p.a)) / (1 - s)) ^ ((1 - p.lam) / (1 + p.a)) <
        ((s + p.a) / (1 - s)) ^ ((1 - p.lam) / (1 + p.a)) :=
      Real.rpow_lt_rpow (div_pos (mul_pos hl1_pos hsa_pos) hs1_pos).le h_inner_lt hk3_pos
    have h2 : ((s + p.a) / (1 - s)) ^ ((1 - p.lam) / (1 + p.a)) < ((s + p.a) / (1 - s)) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt h_base_gt1 hk3_lt1
    simpa only [Real.rpow_one] using h1.trans h2
  have h_e4 : (1 / (p.lam + p.a)) ^ ((1 - p.lam) / (1 + p.a)) < 1 / (p.a + p.lam) := by
    have hla_lt1 : p.lam + p.a < 1 := by linarith [p.hcond, p.hlam]
    have h_base_gt1 : 1 < 1 / (p.lam + p.a) := (one_lt_div hla_pos).mpr hla_lt1
    have h1 : (1 / (p.lam + p.a)) ^ ((1 - p.lam) / (1 + p.a)) <
        (1 / (p.lam + p.a)) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt h_base_gt1 hk3_lt1
    rw [Real.rpow_one] at h1
    simpa only [add_comm p.lam p.a] using h1
  rw [reg4B_def]
  have h12 : ((s + p.a) / s) ^ (p.lam / p.a) * (p.lam / (p.lam + p.a)) ^ (p.lam / p.a) <
      Real.exp (p.lam / s) := by
    have h_p1 : 0 < ((s + p.a) / s) ^ (p.lam / p.a) :=
      Real.rpow_pos_of_pos (div_pos hsa_pos hs0) _
    calc ((s + p.a) / s) ^ (p.lam / p.a) * (p.lam / (p.lam + p.a)) ^ (p.lam / p.a)
        < ((s + p.a) / s) ^ (p.lam / p.a) * 1 := mul_lt_mul_of_pos_left h_e2 h_p1
      _ = ((s + p.a) / s) ^ (p.lam / p.a) := mul_one _
      _ < Real.exp (p.lam / s) := h_e1
  have h3_pos : 0 < (((1 - p.lam) * (s + p.a)) / (1 - s)) ^ ((1 - p.lam) / (1 + p.a)) :=
    Real.rpow_pos_of_pos (div_pos (mul_pos hl1_pos hsa_pos) hs1_pos) _
  have h4_pos : 0 < (1 / (p.lam + p.a)) ^ ((1 - p.lam) / (1 + p.a)) :=
    Real.rpow_pos_of_pos (one_div_pos.mpr hla_pos) _
  have h123 : ((s + p.a) / s) ^ (p.lam / p.a) * (p.lam / (p.lam + p.a)) ^ (p.lam / p.a) *
      (((1 - p.lam) * (s + p.a)) / (1 - s)) ^ ((1 - p.lam) / (1 + p.a)) <
      Real.exp (p.lam / s) * ((s + p.a) / (1 - s)) :=
    mul_lt_mul h12 h_e3.le h3_pos (Real.exp_pos _).le
  exact mul_lt_mul h123 h_e4.le h4_pos (mul_pos (Real.exp_pos _) (div_pos hsa_pos hs1_pos)).le


/-! ### 3. Proof of Lemma 4.6 (`le:lemma21`) and Lemma 4.4 (`le:lemma18`) -/

private lemma claim_reg4B_div_h_lt (p : Params) {k s_gamma x₃ : ℝ}
    (hk0 : 0 < k) (hs_g_gt : p.lam < s_gamma) (hs_g_lt1 : s_gamma < 1)
    (hx₃_pos : 0 < x₃) (hx₃_lam : x₃ < (1 - k) * p.h p.lam)
    (hx₃_sg : x₃ * p.reg4B s_gamma ^ (p.m / k) < (1 - k) * p.h s_gamma) :
    ∀ s ∈ Icc p.lam s_gamma, x₃ * p.reg4B s ^ (p.m / k) < (1 - k) * p.h s := by
  let G : ℝ → ℝ := fun s ↦ p.reg4F s ^ (p.m / k) / p.h s
  let lG : ℝ → ℝ := fun s ↦ (p.m / k) * Real.log (p.reg4F s) - Real.log (1 - s) -
    Real.log (s + p.a)
  let A_q : ℝ := 2 * (k / p.m)
  let B_q : ℝ := p.a * (k / p.m) - k / p.m + 1
  let Q : ℝ → ℝ := fun s ↦ A_q * s ^ 2 + B_q * s - p.lam
  have hlG_eq : ∀ s ∈ Ioo 0 1, Real.log (G s) = lG s := fun s hs ↦ by
    have hF_pos := p.reg4F_pos hs.1 hs.2
    have hh_pos := p.h_pos_of_mem_Icc hs.1.le hs.2
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hsa : 0 < s + p.a := add_pos hs.1 p.ha
    dsimp [G, lG]
    rw [Real.log_div (Real.rpow_pos_of_pos hF_pos _).ne' (mul_pos h1s hsa).ne',
      Real.log_rpow hF_pos, Real.log_mul h1s.ne' hsa.ne']
    ring
  have hlG_deriv : ∀ s ∈ Ioo 0 1,
      HasDerivAt lG ((p.m / (k * s * p.h s)) * Q s) s := fun s hs ↦ by
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hsa : 0 < s + p.a := add_pos hs.1 p.ha
    have hd_F := (p.hasDerivAt_log_reg4F hs.1 hs.2).const_mul (p.m / k)
    have hd_1s : HasDerivAt (fun y ↦ Real.log (1 - y)) (-1 / (1 - s)) s := by
      have h_aff : HasDerivAt (fun y ↦ 1 - y) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).congr_deriv (by ring)
      have := (Real.hasDerivAt_log h1s.ne').comp s h_aff
      refine this.congr_deriv ?_
      ring
    have hd_sa : HasDerivAt (fun y ↦ Real.log (y + p.a)) (1 / (s + p.a)) s := by
      have h_aff : HasDerivAt (fun y ↦ y + p.a) 1 s := (hasDerivAt_id' s).add_const p.a
      have := (Real.hasDerivAt_log hsa.ne').comp s h_aff
      simpa only [Function.comp_def, mul_one, one_div] using this
    refine ((hd_F.fun_sub hd_1s).fun_sub hd_sa).congr_deriv ?_
    rw [h_apply]
    dsimp [Q, A_q, B_q]
    field_simp [hk0.ne', p.hm.ne', hs.1.ne', h1s.ne', hsa.ne']
    ring
  have hQ_lam : Q p.lam < 0 := by
    dsimp [Q, A_q, B_q]
    have h1 : 2 * (k / p.m) * p.lam ^ 2 + (p.a * (k / p.m) - k / p.m + 1) * p.lam - p.lam =
        (k / p.m) * p.lam * (2 * p.lam + p.a - 1) := by ring
    rw [h1]
    exact mul_neg_of_pos_of_neg (mul_pos (div_pos hk0 p.hm) p.hlam) (by linarith [p.hcond])
  have hQ_one : 0 < Q 1 := by
    dsimp [Q, A_q, B_q]
    have h1 : 2 * (k / p.m) * 1 ^ 2 + (p.a * (k / p.m) - k / p.m + 1) * 1 - p.lam =
        (k / p.m) * (1 + p.a) + (1 - p.lam) := by ring
    rw [h1]
    have hkm : 0 < k / p.m := div_pos hk0 p.hm
    have hlam1 : 0 < 1 - p.lam := by linarith [p.hcond, p.ha]
    nlinarith [p.ha]
  have hQ_cont : Continuous Q := by dsimp only [Q]; continuity
  have h_mem_uIcc : (0 : ℝ) ∈ uIcc (Q p.lam) (Q 1) := by
    rw [uIcc_of_le (hQ_lam.le.trans hQ_one.le)]
    exact ⟨hQ_lam.le, hQ_one.le⟩
  have hlam_lt1 : p.lam < 1 := by linarith [p.hcond, p.ha]
  obtain ⟨r_star, hr_mem, hr_eq⟩ :=
    intermediate_value_uIcc hQ_cont.continuousOn h_mem_uIcc
  rw [uIcc_of_le hlam_lt1.le] at hr_mem
  have hr_gt_lam : p.lam < r_star := lt_of_le_of_ne hr_mem.1 fun hrl ↦ by
    rw [← hrl] at hr_eq; exact hQ_lam.ne hr_eq
  have hQ_sign : ∀ s : ℝ, 0 < s →
      (s < r_star → Q s < 0) ∧ (r_star < s → 0 < Q s) := fun s hs0 ↦ by
    have h_fact : Q s = (s - r_star) * (A_q * (s + r_star) + B_q) := by
      have h0 : A_q * r_star ^ 2 + B_q * r_star - p.lam = 0 := hr_eq
      dsimp [Q, A_q, B_q] at h0 ⊢
      linear_combination h0
    have h_lin_pos : 0 < A_q * (s + r_star) + B_q := by
      have h0 : A_q * r_star ^ 2 + B_q * r_star - p.lam = 0 := hr_eq
      have hr0 : 0 < r_star := p.hlam.trans hr_gt_lam
      have h_id : r_star * (A_q * (s + r_star) + B_q) = A_q * r_star * s + p.lam := by
        linear_combination h0
      have hA_pos : 0 < A_q := mul_pos two_pos (div_pos hk0 p.hm)
      have h_rhs : 0 < A_q * r_star * s + p.lam := add_pos (mul_pos (mul_pos hA_pos hr0) hs0) p.hlam
      exact (mul_pos_iff_of_pos_left hr0).mp (h_id ▸ h_rhs)
    rw [h_fact]
    exact ⟨fun h ↦ mul_neg_of_neg_of_pos (sub_neg.mpr h) h_lin_pos,
      fun h ↦ mul_pos (sub_pos.mpr h) h_lin_pos⟩
  have hlG_cont : ContinuousOn lG (Icc p.lam s_gamma) := by
    refine ContinuousOn.sub (ContinuousOn.sub (continuousOn_const.mul ?_) ?_) ?_
    · let k₁ := (p.a + p.lam) / (p.a * (p.a + 1))
      let k₂ := p.lam / p.a
      let k₃ := (1 - p.lam) / (p.a + 1)
      have heq : EqOn (fun s ↦ Real.log (p.reg4F s))
          (fun s ↦ k₁ * Real.log (s + p.a) - k₂ * Real.log s - k₃ * Real.log (1 - s))
          (Icc p.lam s_gamma) := fun s hs ↦ by
        have hs0 : 0 < s := p.hlam.trans_le hs.1
        have hs1 : s < 1 := hs.2.trans_lt hs_g_lt1
        have hsa : 0 < s + p.a := add_pos hs0 p.ha
        have h1s : 0 < 1 - s := sub_pos.mpr hs1
        dsimp only
        rw [reg4F_def, Real.log_div (Real.rpow_pos_of_pos hsa _).ne'
          (mul_pos (Real.rpow_pos_of_pos hs0 _) (Real.rpow_pos_of_pos h1s _)).ne',
          Real.log_mul (Real.rpow_pos_of_pos hs0 _).ne' (Real.rpow_pos_of_pos h1s _).ne',
          Real.log_rpow hsa, Real.log_rpow hs0, Real.log_rpow h1s]
        ring
      refine ContinuousOn.congr ?_ heq
      exact ((continuousOn_const.mul (Real.continuousOn_log.comp
        (continuousOn_id.add continuousOn_const) fun (s : ℝ) (hs : s ∈ Icc p.lam s_gamma) ↦
          (add_pos (p.hlam.trans_le hs.1) p.ha).ne')).sub
        (continuousOn_const.mul (Real.continuousOn_log.comp continuousOn_id
          fun (s : ℝ) (hs : s ∈ Icc p.lam s_gamma) ↦ (p.hlam.trans_le hs.1).ne'))).sub
        (continuousOn_const.mul (Real.continuousOn_log.comp
          (continuousOn_const.sub continuousOn_id)
          fun (s : ℝ) (hs : s ∈ Icc p.lam s_gamma) ↦ (sub_pos.mpr (hs.2.trans_lt hs_g_lt1)).ne'))
    · exact Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ (sub_pos.mpr (hs.2.trans_lt hs_g_lt1)).ne'
    · exact Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const)
        fun s hs ↦ (add_pos (p.hlam.trans_le hs.1) p.ha).ne'
  have hlG_le_max : ∀ s ∈ Icc p.lam s_gamma, lG s ≤ max (lG p.lam) (lG s_gamma) := by
    intro s hs
    rcases le_or_gt s r_star with hs_le | hs_gt
    · have ha_anti : AntitoneOn lG (Icc p.lam (min s_gamma r_star)) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y ↦ (p.m / (k * y * p.h y)) * Q y)
          (convex_Icc _ _)
          (hlG_cont.mono (Icc_subset_Icc le_rfl (min_le_left _ _))) ?_ ?_
        · intro y hy
          rw [interior_Icc] at hy
          exact (hlG_deriv y ⟨p.hlam.trans hy.1,
            (hy.2.trans_le (min_le_left _ _)).trans hs_g_lt1⟩).hasDerivWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          have hy0 : 0 < y := p.hlam.trans hy.1
          have hy1 : y < 1 := (hy.2.trans_le (min_le_left _ _)).trans hs_g_lt1
          have hfac : 0 ≤ p.m / (k * y * p.h y) :=
            div_nonneg p.hm.le (mul_pos (mul_pos hk0 hy0) (p.h_pos_of_mem_Icc hy0.le hy1)).le
          have hQ_neg := (hQ_sign y hy0).1 (hy.2.trans_le (min_le_right _ _))
          exact mul_nonpos_of_nonneg_of_nonpos hfac hQ_neg.le
      have h1 := ha_anti (left_mem_Icc.mpr (le_min hs_g_gt.le hr_gt_lam.le))
        ⟨hs.1, le_min hs.2 hs_le⟩ hs.1
      exact h1.trans (le_max_left _ _)
    · have hs_ge_r : r_star ≤ s_gamma := hs_gt.le.trans hs.2
      have ha_mono : MonotoneOn lG (Icc r_star s_gamma) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y ↦ (p.m / (k * y * p.h y)) * Q y)
          (convex_Icc _ _)
          (hlG_cont.mono (Icc_subset_Icc hr_gt_lam.le le_rfl)) ?_ ?_
        · intro y hy
          rw [interior_Icc] at hy
          exact (hlG_deriv y
            ⟨(p.hlam.trans hr_gt_lam).trans hy.1, hy.2.trans hs_g_lt1⟩).hasDerivWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          have hy0 : 0 < y := (p.hlam.trans hr_gt_lam).trans hy.1
          have hy1 : y < 1 := hy.2.trans hs_g_lt1
          have hfac : 0 ≤ p.m / (k * y * p.h y) :=
            div_nonneg p.hm.le (mul_pos (mul_pos hk0 hy0) (p.h_pos_of_mem_Icc hy0.le hy1)).le
          have hQ_pos := (hQ_sign y hy0).2 hy.1
          exact mul_nonneg hfac hQ_pos.le
      have h1 := ha_mono ⟨hs_gt.le, hs.2⟩ (right_mem_Icc.mpr hs_ge_r) hs.2
      exact h1.trans (le_max_right _ _)
  have hG_le_max : ∀ s ∈ Icc p.lam s_gamma, G s ≤ max (G p.lam) (G s_gamma) := fun s hs ↦ by
    have hs_oo : s ∈ Ioo (0 : ℝ) 1 := ⟨p.hlam.trans_le hs.1, hs.2.trans_lt hs_g_lt1⟩
    have hlam_oo : p.lam ∈ Ioo (0 : ℝ) 1 := ⟨p.hlam, hlam_lt1⟩
    have hsg_oo : s_gamma ∈ Ioo (0 : ℝ) 1 := ⟨p.hlam.trans hs_g_gt, hs_g_lt1⟩
    have hG_pos : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < G y := fun y hy ↦
      div_pos (Real.rpow_pos_of_pos (p.reg4F_pos hy.1 hy.2) _) (p.h_pos_of_mem_Icc hy.1.le hy.2)
    have h_l_max := hlG_le_max s hs
    rw [← hlG_eq s hs_oo, ← hlG_eq p.lam hlam_oo, ← hlG_eq s_gamma hsg_oo] at h_l_max
    rcases le_max_iff.mp h_l_max with h1 | h2
    · exact ((Real.log_le_log_iff (hG_pos s hs_oo) (hG_pos p.lam hlam_oo)).mp h1).trans
        (le_max_left _ _)
    · exact ((Real.log_le_log_iff (hG_pos s hs_oo) (hG_pos s_gamma hsg_oo)).mp h2).trans
        (le_max_right _ _)
  intro s hs
  have hGs := hG_le_max s hs
  have hFl_pos : 0 < p.reg4F p.lam := p.reg4F_pos p.hlam hlam_lt1
  have hFl_pow_pos : 0 < p.reg4F p.lam ^ (p.m / k) := Real.rpow_pos_of_pos hFl_pos _
  have h_eq : ∀ y ∈ Ioo (0 : ℝ) 1,
      p.reg4B y ^ (p.m / k) / p.h y = G y / p.reg4F p.lam ^ (p.m / k) :=
    fun y hy ↦ by
      rw [← p.reg4F_div_reg4F_lam hy.1 hy.2,
        Real.div_rpow (p.reg4F_pos hy.1 hy.2).le hFl_pos.le]
      dsimp [G]
      ring
  have h_bound_lam : p.reg4B p.lam ^ (p.m / k) / p.h p.lam < (1 - k) / x₃ := by
    rw [p.reg4B_lam, Real.one_rpow, div_lt_div_iff₀ p.hlam_pos hx₃_pos, one_mul, mul_comm]
    simpa only [mul_comm] using hx₃_lam
  have h_bound_sg : p.reg4B s_gamma ^ (p.m / k) / p.h s_gamma < (1 - k) / x₃ := by
    have hh_sg := p.h_pos_of_mem_Icc (p.hlam.trans hs_g_gt).le hs_g_lt1
    rw [div_lt_div_iff₀ hh_sg hx₃_pos, mul_comm (p.reg4B s_gamma ^ (p.m / k)) x₃,
      mul_comm (1 - k) (p.h s_gamma)]
    simpa only [mul_comm] using hx₃_sg
  have h_lt : p.reg4B s ^ (p.m / k) / p.h s < (1 - k) / x₃ := by
    have hs_oo : s ∈ Ioo (0 : ℝ) 1 := ⟨p.hlam.trans_le hs.1, hs.2.trans_lt hs_g_lt1⟩
    have hlam_oo : p.lam ∈ Ioo (0 : ℝ) 1 := ⟨p.hlam, hlam_lt1⟩
    have hsg_oo : s_gamma ∈ Ioo (0 : ℝ) 1 := ⟨p.hlam.trans hs_g_gt, hs_g_lt1⟩
    rw [h_eq s hs_oo]
    have h_max_lt : max (G p.lam) (G s_gamma) / p.reg4F p.lam ^ (p.m / k) < (1 - k) / x₃ := by
      rw [div_lt_iff₀ hFl_pow_pos, max_lt_iff]
      rw [h_eq p.lam hlam_oo] at h_bound_lam
      rw [h_eq s_gamma hsg_oo] at h_bound_sg
      exact ⟨(div_lt_iff₀ hFl_pow_pos).mp h_bound_lam, (div_lt_iff₀ hFl_pow_pos).mp h_bound_sg⟩
    exact (div_le_div_of_nonneg_right hGs hFl_pow_pos.le).trans_lt h_max_lt
  have hh_s := p.h_pos_of_mem_Icc (p.hlam.trans_le hs.1).le (hs.2.trans_lt hs_g_lt1)
  rw [div_lt_div_iff₀ hh_s hx₃_pos] at h_lt
  linarith

private lemma reg4_s_strictMonoOn (p : Params) {γ : ℝ → ℝ × ℝ} {t₃ t₄ : ℝ}
    (hγ : p.IsPositiveSolOn γ (Icc t₃ t₄)) (hR4 : ∀ t ∈ Ioo t₃ t₄, p.inRegion4 (γ t)) :
    StrictMonoOn (fun t ↦ (γ t).1) (Icc t₃ t₄) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc t₃ t₄)
    (continuousOn_fst.comp hγ.continuousOn (mapsTo_univ _ _)) fun r hr ↦ ?_
  rw [interior_Icc] at hr
  rw [(hγ.hasDerivAt_s (Ioo_subset_Icc_self hr)).deriv]
  exact mul_pos (sub_pos.mpr (hR4 r hr).1) (hγ.s_pos (Ioo_subset_Icc_self hr))

/-- **Lemma 4.6 (`le:lemma21`)**: if `0 < k`, `s_γ ∈ (0.5, 1)`, `x₃ < (1 - k) h(λ)` (which forces
`k < 1`), and `x₃ · B(s_γ)^{m / k} < (1 - k) h(s_γ)`, then the trajectory starting at `(λ, x₃)`
remaining in Region 4 on `(t₃, t₄)` crosses `s = s_γ` at some `t_γ ∈ (t₃, t₄)` before exiting
Region 4 at `t₄` (`s_γ < s(t₄)`), and stays strictly inside `x < (1 - k) h(s)` throughout
`[t₃, t_γ]`. -/
theorem lemma4_6_exit (p : Params) {γ : ℝ → ℝ × ℝ} {t₃ t₄ k s_gamma x₃ : ℝ}
    (hγ : p.IsPositiveSolOn γ (Icc t₃ t₄)) (ht : t₃ < t₄)
    (hk0 : 0 < k) (hs_g_lo : 1 / 2 < s_gamma) (hs_g_lt1 : s_gamma < 1)
    (hinit : γ t₃ = (p.lam, x₃)) (hx₄ : (γ t₄).2 = p.h (γ t₄).1)
    (hR4 : ∀ t ∈ Ioo t₃ t₄, p.inRegion4 (γ t))
    (hx₃_lam : x₃ < (1 - k) * p.h p.lam)
    (hx₃_sg : x₃ * p.reg4B s_gamma ^ (p.m / k) < (1 - k) * p.h s_gamma) :
    ∃ t_gamma ∈ Ioo t₃ t₄,
      (γ t_gamma).1 = s_gamma ∧
      (∀ t ∈ Icc t₃ t_gamma, (γ t).2 < (1 - k) * p.h (γ t).1) ∧
      s_gamma < (γ t₄).1 := by
  have hs₄_pos : 0 < (γ t₄).1 := hγ.s_pos (right_mem_Icc.mpr ht.le)
  have hs₄_lt1 : (γ t₄).1 < 1 := by
    have hx₄_pos : 0 < (γ t₄).2 := hγ.x_pos (right_mem_Icc.mpr ht.le)
    rw [hx₄, h_apply] at hx₄_pos
    nlinarith [p.ha]
  have hs_mono : StrictMonoOn (fun t ↦ (γ t).1) (Icc t₃ t₄) := reg4_s_strictMonoOn p hγ hR4
  have hx₃_pos : 0 < x₃ := by
    have := hγ.x_pos (left_mem_Icc.mpr ht.le)
    rwa [hinit] at this
  have hs_g_gt : p.lam < s_gamma := by linarith [p.hcond, p.ha, hs_g_lo]
  have hclaim := p.claim_reg4B_div_h_lt hk0 hs_g_gt hs_g_lt1 hx₃_pos hx₃_lam hx₃_sg
  let f : ℝ → ℝ := fun t ↦ (γ t).2 - (1 - k) * p.h (γ t).1
  have hf_cont : ContinuousOn f (Icc t₃ t₄) :=
    (continuousOn_snd.comp hγ.continuousOn (mapsTo_univ _ _)).sub
      (continuousOn_const.mul (p.contDiff_h.continuous.comp_continuousOn
        (continuousOn_fst.comp hγ.continuousOn (mapsTo_univ _ _))))
  have hf_init : f t₃ < 0 := by
    dsimp [f]; rw [hinit]; exact sub_neg.mpr hx₃_lam
  have hf_end : 0 ≤ f t₄ := by
    dsimp [f]; rw [hx₄, h_apply]
    have hh_pos := p.h_pos_of_mem_Icc hs₄_pos.le hs₄_lt1
    rw [h_apply] at hh_pos
    nlinarith
  obtain ⟨t_star, ht_star_mem, ht_star_zero, ht_star_neg⟩ :=
    exists_first_zero_of_lt_of_ge ht.le hf_cont hf_init hf_end
  have hs_mem_star : ∀ t ∈ Ioc t₃ t_star, p.lam < (γ t).1 ∧ (γ t).1 < 1 := fun t htm ↦ by
    have hs_gt : p.lam < (γ t).1 := by
      have h1 := hs_mono (left_mem_Icc.mpr ht.le)
        ⟨htm.1.le, htm.2.trans ht_star_mem.2⟩ htm.1
      dsimp only at h1
      rwa [hinit] at h1
    have hs_lt1 : (γ t).1 < 1 := by
      rcases eq_or_lt_of_le (htm.2.trans ht_star_mem.2) with h_eq | h_lt
      · rwa [h_eq]
      · have h1 := hs_mono ⟨htm.1.le, htm.2.trans ht_star_mem.2⟩ (right_mem_Icc.mpr ht.le) h_lt
        exact h1.trans hs₄_lt1
    exact ⟨hs_gt, hs_lt1⟩
  have hs_gamma_lt_star : s_gamma < (γ t_star).1 := by
    by_contra hle
    push Not at hle
    have hx_le_bar : ∀ t ∈ Ioo t₃ t_star, (γ t).2 ≤ x₃ * p.reg4B (γ t).1 ^ (p.m / k) :=
      fun t htm ↦ by
        have hsub : Icc t₃ t ⊆ Icc t₃ t₄ :=
          Icc_subset_Icc le_rfl (htm.2.le.trans ht_star_mem.2)
        have h_lt_on : ∀ r ∈ Icc t₃ t, (γ r).2 < (1 - k) * p.h (γ r).1 := fun r hr ↦ by
          rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
          · exact sub_neg.mp (ht_star_neg r ⟨hr.1, htm.2⟩)
          · exact sub_neg.mp (ht_star_neg r ⟨hr.1, hr_lt.trans htm.2⟩)
        exact (p.lemma4_5_barrier_lt (hγ.mono hsub) htm.1 hk0 hinit h_lt_on
          (fun r hr ↦ hs_mem_star r ⟨hr.1, hr.2.trans htm.2.le⟩)
          t ⟨htm.1, le_rfl⟩).le
    have hcont_rhs : ContinuousOn (fun t ↦ x₃ * p.reg4B (γ t).1 ^ (p.m / k)) (Icc t₃ t_star) := by
      let k₂ := p.lam / p.a
      let k₃ := (1 - p.lam) / (1 + p.a)
      have h_eq : EqOn (fun t ↦ x₃ * p.reg4B (γ t).1 ^ (p.m / k))
          (fun t ↦ x₃ * Real.exp ((p.m / k) * Real.log (p.reg4B (γ t).1))) (Icc t₃ t_star) :=
        fun t htm ↦ by
          have hs_pos : 0 < (γ t).1 := hγ.s_pos ⟨htm.1, htm.2.trans ht_star_mem.2⟩
          have hs_lt1 : (γ t).1 < 1 := by
            rcases eq_or_lt_of_le htm.1 with rfl | ht_gt
            · rw [hinit]; linarith [p.hcond, p.ha]
            · exact (hs_mem_star t ⟨ht_gt, htm.2⟩).2
          dsimp only
          rw [Real.rpow_def_of_pos (p.reg4B_pos hs_pos hs_lt1), mul_comm (Real.log _) (p.m / k)]
      have hcont_s : ContinuousOn (fun t ↦ (γ t).1) (Icc t₃ t_star) :=
        continuousOn_fst.comp (hγ.continuousOn.mono (Icc_subset_Icc le_rfl ht_star_mem.2))
          (mapsTo_univ _ _)
      have hs_r : ∀ t ∈ Icc t₃ t_star, 0 < (γ t).1 ∧ (γ t).1 < 1 := fun t htm ↦ by
        rcases eq_or_lt_of_le htm.1 with rfl | ht_gt
        · rw [hinit]; exact ⟨p.hlam, by linarith [p.hcond, p.ha]⟩
        · have := hs_mem_star t ⟨ht_gt, htm.2⟩
          exact ⟨p.hlam.trans this.1, this.2⟩
      have hlogB_eq : EqOn (fun t ↦ Real.log (p.reg4B (γ t).1))
          (fun t ↦ k₂ * Real.log (((γ t).1 + p.a) / (γ t).1) +
            k₂ * Real.log (p.lam / (p.lam + p.a)) +
            k₃ * Real.log (((1 - p.lam) * ((γ t).1 + p.a)) / (1 - (γ t).1)) +
            k₃ * Real.log (1 / (p.lam + p.a))) (Icc t₃ t_star) := fun t htm ↦ by
        have hs0 := (hs_r t htm).1
        have hs1 := (hs_r t htm).2
        have hsa : 0 < (γ t).1 + p.a := add_pos hs0 p.ha
        have h1s : 0 < 1 - (γ t).1 := sub_pos.mpr hs1
        have hla : 0 < p.lam + p.a := add_pos p.hlam p.ha
        have hl1 : 0 < 1 - p.lam := by linarith [p.hcond, p.ha]
        have hp1 : 0 < (((γ t).1 + p.a) / (γ t).1) ^ k₂ := Real.rpow_pos_of_pos (div_pos hsa hs0) _
        have hp2 : 0 < (p.lam / (p.lam + p.a)) ^ k₂ := Real.rpow_pos_of_pos (div_pos p.hlam hla) _
        have hp3 : 0 < (((1 - p.lam) * ((γ t).1 + p.a)) / (1 - (γ t).1)) ^ k₃ :=
          Real.rpow_pos_of_pos (div_pos (mul_pos hl1 hsa) h1s) _
        have hp4 : 0 < (1 / (p.lam + p.a)) ^ k₃ := Real.rpow_pos_of_pos (one_div_pos.mpr hla) _
        dsimp only
        rw [reg4B_def]
        change Real.log ((((γ t).1 + p.a) / (γ t).1) ^ k₂ * (p.lam / (p.lam + p.a)) ^ k₂ *
          (((1 - p.lam) * ((γ t).1 + p.a)) / (1 - (γ t).1)) ^ k₃ * (1 / (p.lam + p.a)) ^ k₃) = _
        rw [Real.log_mul (mul_pos (mul_pos hp1 hp2) hp3).ne' hp4.ne',
          Real.log_mul (mul_pos hp1 hp2).ne' hp3.ne', Real.log_mul hp1.ne' hp2.ne',
          Real.log_rpow (div_pos hsa hs0), Real.log_rpow (div_pos p.hlam hla),
          Real.log_rpow (div_pos (mul_pos hl1 hsa) h1s),
          Real.log_rpow (one_div_pos.mpr hla)]
      have hlogB_cont : ContinuousOn (fun t ↦ Real.log (p.reg4B (γ t).1)) (Icc t₃ t_star) := by
        refine ContinuousOn.congr ?_ hlogB_eq
        refine (((ContinuousOn.mul continuousOn_const (Real.continuousOn_log.comp
          ((hcont_s.add continuousOn_const).div hcont_s fun t htm ↦ (hs_r t htm).1.ne')
          fun t htm ↦ (div_pos (add_pos (hs_r t htm).1 p.ha) (hs_r t htm).1).ne')).add
          continuousOn_const).add
          (continuousOn_const.mul (Real.continuousOn_log.comp
            ((continuousOn_const.mul (hcont_s.add continuousOn_const)).div
              (continuousOn_const.sub hcont_s) fun t htm ↦ (sub_pos.mpr (hs_r t htm).2).ne')
            fun t htm ↦ (div_pos (mul_pos (by linarith [p.hcond, p.ha])
              (add_pos (hs_r t htm).1 p.ha)) (sub_pos.mpr (hs_r t htm).2)).ne'))).add
          continuousOn_const
      refine ContinuousOn.congr ?_ h_eq
      exact continuousOn_const.mul
        (Real.continuousOn_exp.comp (continuousOn_const.mul hlogB_cont) (mapsTo_univ _ _))
    have htend_l : Tendsto (fun t ↦ (γ t).2) (𝓝[<] t_star) (𝓝 (γ t_star).2) :=
      (continuousOn_snd.comp hγ.continuousOn (mapsTo_univ _ _) t_star
        ⟨ht_star_mem.1.le, ht_star_mem.2⟩).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Icc_mem_nhdsLT ht_star_mem.1)
          fun _ h ↦ ⟨h.1, h.2.trans ht_star_mem.2⟩))
    have htend_r : Tendsto (fun t ↦ x₃ * p.reg4B (γ t).1 ^ (p.m / k)) (𝓝[<] t_star)
        (𝓝 (x₃ * p.reg4B (γ t_star).1 ^ (p.m / k))) :=
      (hcont_rhs t_star (right_mem_Icc.mpr ht_star_mem.1.le)).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsLT ht_star_mem.1))
    have hx_le_star : (γ t_star).2 ≤ x₃ * p.reg4B (γ t_star).1 ^ (p.m / k) :=
      le_of_tendsto_of_tendsto htend_l htend_r
        (mem_of_superset (Ioo_mem_nhdsLT ht_star_mem.1) fun t ht_oo ↦ hx_le_bar t ht_oo)
    have h_star_mem : (γ t_star).1 ∈ Icc p.lam s_gamma :=
      ⟨(hs_mem_star t_star ⟨ht_star_mem.1, le_rfl⟩).1.le, hle⟩
    have h_lt := hclaim (γ t_star).1 h_star_mem
    have h_eq : (γ t_star).2 = (1 - k) * p.h (γ t_star).1 := sub_eq_zero.mp ht_star_zero
    linarith
  have hcont_s : ContinuousOn (fun t ↦ (γ t).1) (Icc t₃ t_star) :=
    continuousOn_fst.comp (hγ.continuousOn.mono (Icc_subset_Icc le_rfl ht_star_mem.2))
      (mapsTo_univ _ _)
  have hmem_sg : s_gamma ∈ uIcc (γ t₃).1 (γ t_star).1 := by
    rw [hinit, uIcc_of_le (hs_g_gt.le.trans hs_gamma_lt_star.le)]
    exact ⟨hs_g_gt.le, hs_gamma_lt_star.le⟩
  obtain ⟨t_gamma, ht_g_mem, ht_g_eq⟩ := intermediate_value_uIcc (f := fun t ↦ (γ t).1)
    (hcont_s.mono (uIcc_of_le ht_star_mem.1.le).le) hmem_sg
  change (γ t_gamma).1 = s_gamma at ht_g_eq
  rw [uIcc_of_le ht_star_mem.1.le] at ht_g_mem
  have ht_g_gt : t₃ < t_gamma := lt_of_le_of_ne ht_g_mem.1 fun ht3 ↦ by
    rw [← ht3, hinit] at ht_g_eq; exact hs_g_gt.ne ht_g_eq
  have ht_g_lt_star : t_gamma < t_star := lt_of_le_of_ne ht_g_mem.2 fun hts ↦ by
    rw [hts] at ht_g_eq; exact hs_gamma_lt_star.ne' ht_g_eq
  have hs_g_lt_s4 : s_gamma < (γ t₄).1 := by
    have h1 := hs_mono.monotoneOn ⟨ht_star_mem.1.le, ht_star_mem.2⟩ (right_mem_Icc.mpr ht.le)
      ht_star_mem.2
    exact hs_gamma_lt_star.trans_le h1
  refine ⟨t_gamma, ⟨ht_g_gt, ht_g_lt_star.trans_le ht_star_mem.2⟩, ht_g_eq, fun t htm ↦ ?_,
    hs_g_lt_s4⟩
  exact sub_neg.mp (ht_star_neg t ⟨htm.1, htm.2.trans_lt ht_g_lt_star⟩)

/-- **Lemma 4.4 (`le:lemma18`)**: if `0 < k`, `s_γ ∈ (0.5, 1)`, `x₃ < (1 - k) h(λ)` (forcing
`k < 1`), and `η(a, λ, m) < (1 - k) h(s_γ)`, then a Region 4 trajectory starting at `(λ, x₃)`
intersects `s = s_γ` at `(s_γ, x_γ)` before exiting Region 4 (`s_γ < s₄`), and
`x_γ < η(a, λ, m)`. -/
theorem lemma4_4_crossing (p : Params) {γ : ℝ → ℝ × ℝ} {t₃ t₄ k s_gamma x₃ : ℝ}
    (hγ : p.IsPositiveSolOn γ (Icc t₃ t₄)) (ht : t₃ < t₄)
    (hk0 : 0 < k) (hs_g_lo : 1 / 2 < s_gamma) (hs_g_lt1 : s_gamma < 1)
    (hinit : γ t₃ = (p.lam, x₃)) (hx₄ : (γ t₄).2 = p.h (γ t₄).1)
    (hR4 : ∀ t ∈ Ioo t₃ t₄, p.inRegion4 (γ t))
    (hx₃_lam : x₃ < (1 - k) * p.h p.lam)
    (heta_lt : p.etaParam k s_gamma x₃ < (1 - k) * p.h s_gamma) :
    ∃ t_gamma ∈ Ioo t₃ t₄,
      (γ t_gamma).1 = s_gamma ∧
      (∀ t ∈ Icc t₃ t_gamma, (γ t).2 < (1 - k) * p.h (γ t).1) ∧
      (γ t_gamma).2 < p.etaParam k s_gamma x₃ ∧
      s_gamma < (γ t₄).1 := by
  have hs_mono : StrictMonoOn (fun t ↦ (γ t).1) (Icc t₃ t₄) := reg4_s_strictMonoOn p hγ hR4
  have hx₃_pos : 0 < x₃ := by
    have := hγ.x_pos (left_mem_Icc.mpr ht.le)
    rwa [hinit] at this
  have hB_pos : 0 < p.reg4B s_gamma := p.reg4B_pos (by linarith) hs_g_lt1
  have hB_lt := p.lemma4_5_reg4B_lt hs_g_lo.le hs_g_lt1
  have h_pow_lt : p.reg4B s_gamma ^ (p.m / k) <
      (Real.exp (p.lam / s_gamma) * ((s_gamma + p.a) / (1 - s_gamma)) *
        (1 / (p.a + p.lam))) ^ (p.m / k) :=
    Real.rpow_lt_rpow hB_pos.le hB_lt (div_pos p.hm hk0)
  have hx₃_B_lt_eta : x₃ * p.reg4B s_gamma ^ (p.m / k) < p.etaParam k s_gamma x₃ := by
    rw [etaParam_def, mul_comm _ x₃]
    exact mul_lt_mul_of_pos_left h_pow_lt hx₃_pos
  have hx₃_sg : x₃ * p.reg4B s_gamma ^ (p.m / k) < (1 - k) * p.h s_gamma :=
    hx₃_B_lt_eta.trans heta_lt
  obtain ⟨t_gamma, ht_g_mem, ht_g_eq, ht_g_stay, hs_g_lt_s4⟩ :=
    p.lemma4_6_exit hγ ht hk0 hs_g_lo hs_g_lt1 hinit hx₄ hR4 hx₃_lam hx₃_sg
  have hs_mem_Ioc : ∀ t ∈ Ioc t₃ t_gamma, p.lam < (γ t).1 ∧ (γ t).1 < 1 := fun t htm ↦ by
    have hs_gt : p.lam < (γ t).1 := (hR4 t ⟨htm.1, htm.2.trans_lt ht_g_mem.2⟩).2
    have hs_le_sg : (γ t).1 ≤ s_gamma := by
      have h1 := hs_mono.monotoneOn ⟨htm.1.le, htm.2.trans ht_g_mem.2.le⟩
        ⟨ht_g_mem.1.le, ht_g_mem.2.le⟩ htm.2
      exact h1.trans_eq ht_g_eq
    exact ⟨hs_gt, hs_le_sg.trans_lt hs_g_lt1⟩
  have hbar := p.lemma4_5_barrier_lt (hγ.mono (Icc_subset_Icc le_rfl ht_g_mem.2.le))
    ht_g_mem.1 hk0 hinit ht_g_stay hs_mem_Ioc t_gamma ⟨ht_g_mem.1, le_rfl⟩
  rw [ht_g_eq] at hbar
  exact ⟨t_gamma, ht_g_mem, ht_g_eq, ht_g_stay, hbar.trans hx₃_B_lt_eta, hs_g_lt_s4⟩

end Params

end Papers.arxiv_2311_16735
