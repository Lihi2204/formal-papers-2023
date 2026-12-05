module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Polychrou, "Functional separation
   solutions of the Sinh-Gordon type equations", arXiv:2310.06503 (v4),
   https://arxiv.org/abs/2310.06503, DOI: https://doi.org/10.4153/S0008439525100799. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2310_06503.Defs
public import Papers.arxiv_2310_06503.QFormsSufficiencyBase
public import Papers.arxiv_2310_06503.QFormsSufficiencyRiccati
public import TauCeti.Analysis.SpecialFunctions.Artanh

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2310_06503.FuncSepBase
import Papers.arxiv_2310_06503.FunctionalSeparation

/-!
# Sufficiency of the Eight Nonlinearity Forms and Solution Families

Local existence of non-degenerate functionally separated solutions `f(w(x, y)) = A(x) + B(y)`
to the nonlinear planar wave/Laplace PDE `w_xx - δ^2 w_yy = Q(w)` (`δ ∈ {1, i}`) for all eight
(repaired) nonlinearity forms of Proposition `\label{Q forms}`, together with existence of both
integrating solution families of Theorem `\label{Family of solutions}`
(`Functionally_separation.tex` lines 161–174) in Polychrou (`arXiv:2310.06503v4`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2310_06503.qforms_case1_sufficient` through
  `Papers.arxiv_2310_06503.qforms_case6_sufficient` (re-exported from
  `QFormsSufficiencyBase` and `QFormsSufficiencyRiccati`).
* `Papers.arxiv_2310_06503.qforms_case7_exists_factors`,
  `Papers.arxiv_2310_06503.qforms_case7_sufficient`: `C^2` factor existence and local
  sufficiency for Case 7.
* `Papers.arxiv_2310_06503.qforms_case8_exists_factors`,
  `Papers.arxiv_2310_06503.qforms_case8_sufficient`: `C^2` factor existence and local
  sufficiency for Case 8.
* `Papers.arxiv_2310_06503.prop_QForms_sufficient`: unified sufficiency direction of
  Proposition `\label{Q forms}`.
* `Papers.arxiv_2310_06503.family_of_solutions_exists`: existence of non-degenerate local
  solutions in both families of Theorem `\label{Family of solutions}` for all `δ, κ ∈ {1, i}` and
  `a ∈ ℝ`.
-/

public section

namespace Papers.arxiv_2310_06503

open Filter PlanarPDE Set
open scoped ContDiff Topology

/-! ### 1. Sufficiency for Cases 7 and 8 -/

private lemma contAt_fst0 {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    ContinuousAt (fun p : ℝ × ℝ ↦ f p.1) (0, 0) :=
  ContinuousAt.comp (g := f) (f := Prod.fst) (x := ((0 : ℝ), (0 : ℝ))) hf continuousAt_fst

private lemma contAt_snd0 {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    ContinuousAt (fun p : ℝ × ℝ ↦ f p.2) (0, 0) :=
  ContinuousAt.comp (g := f) (f := Prod.snd) (x := ((0 : ℝ), (0 : ℝ))) hf continuousAt_snd

private lemma neg_log_tan_half_eq_artanh_sin {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) Real.pi) :
    -Real.log (Real.tan (w / 2)) = Real.artanh (Real.sin (Real.pi / 2 - w)) := by
  have hw2 : w / 2 ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨half_pos hw.1, by linarith [hw.2]⟩
  have hcos2 : 0 < Real.cos (w / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hw2.1, Real.pi_pos], hw2.2⟩
  have hsin2 : 0 < Real.sin (w / 2) :=
    Real.sin_pos_of_mem_Ioo ⟨hw2.1, by linarith [hw2.2, Real.pi_pos]⟩
  have hcos_mem : Real.cos w ∈ Ioo (-1 : ℝ) 1 := by
    have hsinw := Real.sin_pos_of_mem_Ioo hw; have := Real.sin_sq_add_cos_sq w
    exact ⟨by nlinarith [sq_pos_of_pos hsinw], by nlinarith [sq_pos_of_pos hsinw]⟩
  have hfrac : (1 + Real.cos w) / (1 - Real.cos w) = (Real.tan (w / 2)) ^ (-2 : ℤ) := by
    have hcw : Real.cos w = Real.cos (w / 2) ^ 2 - Real.sin (w / 2) ^ 2 := by
      simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using Real.cos_two_mul' (w / 2)
    have := Real.sin_sq_add_cos_sq (w / 2)
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, Real.tan_eq_sin_div_cos, div_pow,
      inv_div, hcw,
      show 1 + (Real.cos (w / 2) ^ 2 - Real.sin (w / 2) ^ 2) = 2 * Real.cos (w / 2) ^ 2 by linarith,
      show 1 - (Real.cos (w / 2) ^ 2 - Real.sin (w / 2) ^ 2) = 2 * Real.sin (w / 2) ^ 2 by linarith]
    field_simp [hsin2.ne', hcos2.ne']
  rw [Real.sin_pi_div_two_sub, Real.artanh_eq_half_log (Ioo_subset_Icc_self hcos_mem),
    hfrac, Real.log_zpow]
  push_cast; ring

/-- Explicit `-log (tan (w / 2))` local non-degenerate solution data with `C^2` factors `(A, B)`
for Case 7 on a symmetric open square `Ioo (-r) r ×ˢ Ioo (-r) r` with `U = Ioo 0 π`, obtained
from Case 6 via `w = π / 2 - w₀`. -/
theorem qforms_case7_exists_factors {δ : ℂ} (hδ : IsUnitImag δ) (c₁ c₂ : ℝ) :
    ∃ r > (0 : ℝ), ∃ A B : ℝ → ℝ, ∃ w : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 2 A (Ioo (-r) r) ∧ ContDiffOn ℝ 2 B (Ioo (-r) r) ∧
      IsNonlinearWaveSol (Ioo (-r) r ×ˢ Ioo (-r) r) δ
        (fun u ↦ c₁ * Real.sin (2 * u) +
          c₂ * (2 * Real.sin u + Real.sin (2 * u) * Real.log (Real.tan (u / 2)))) w ∧
      IsFuncSepAdditive (Ioo (-r) r ×ˢ Ioo (-r) r) (Ioo 0 Real.pi)
        (fun t ↦ -Real.log (Real.tan (t / 2))) A B w ∧
      IsFuncSepCompatible (Ioo (-r) r ×ˢ Ioo (-r) r)
        (funcSepProfile (fun t ↦ -Real.log (Real.tan (t / 2)))) w ∧
      ∀ p ∈ Ioo (-r) r ×ˢ Ioo (-r) r, partialFst w p * partialSnd w p ≠ 0 := by
  obtain ⟨r, hr, A, B, w0, hA2, hB2, hsol0, hadd0, _, hnondeg0⟩ :=
    qforms_case6_exists_factors hδ (-c₁) (4 * c₂)
  let I := Ioo (-r) r
  let Ω := I ×ˢ I
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  rw [isFuncSepAdditive_iff] at hadd0
  rcases hadd0 with ⟨hw0_cd, hf0_cd, hf0', hf0_inj, hw0_mem, hw0_add⟩
  rw [isNonlinearWaveSol_iff] at hsol0
  let w : ℝ × ℝ → ℝ := fun p ↦ Real.pi / 2 - w0 p
  let f : ℝ → ℝ := fun t ↦ -Real.log (Real.tan (t / 2))
  let f0 : ℝ → ℝ := fun t ↦ Real.artanh (Real.sin t)
  have hw_cd : ContDiffOn ℝ 2 w Ω := contDiffOn_const.sub hw0_cd
  have hmap_shift : MapsTo (fun t : ℝ ↦ Real.pi / 2 - t) (Ioo 0 Real.pi)
      (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hf_eq : EqOn f (fun t ↦ f0 (Real.pi / 2 - t)) (Ioo 0 Real.pi) :=
    fun _ ht ↦ neg_log_tan_half_eq_artanh_sin ht
  have hw_mem : MapsTo w Ω (Ioo 0 Real.pi) := fun p hp ↦
    ⟨by dsimp only [w]; linarith [(hw0_mem hp).2], by dsimp only [w]; linarith [(hw0_mem hp).1]⟩
  have hadd : IsFuncSepAdditive Ω (Ioo 0 Real.pi) f A B w := by
    rw [isFuncSepAdditive_iff]
    refine ⟨hw_cd, (hf0_cd.comp (contDiffOn_const.sub contDiffOn_id) hmap_shift).congr hf_eq,
      fun u hu ↦ ?_, fun u hu v hv huv ↦ by
        rw [hf_eq hu, hf_eq hv] at huv; linarith [hf0_inj (hmap_shift hu) (hmap_shift hv) huv],
      hw_mem, fun p hp ↦ by
        rw [hf_eq (hw_mem hp)]; dsimp only [w, f0]
        rw [show Real.pi / 2 - (Real.pi / 2 - w0 p) = w0 p by ring]; exact hw0_add p hp⟩
    have hev : f =ᶠ[𝓝 u] fun t ↦ f0 (Real.pi / 2 - t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht using hf_eq ht
    have hd_sub : HasDerivAt (fun t : ℝ ↦ Real.pi / 2 - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (Real.pi / 2)
    have hd_comp : HasDerivAt (fun t ↦ f0 (Real.pi / 2 - t))
        (deriv f0 (Real.pi / 2 - u) * (-1)) u :=
      (((hf0_cd.contDiffAt (isOpen_Ioo.mem_nhds (hmap_shift hu))).differentiableAt
        (by norm_num)).hasDerivAt).comp u hd_sub
    rw [hev.deriv_eq, hd_comp.deriv]
    exact mul_ne_zero (hf0' _ (hmap_shift hu)) (by norm_num)
  have hsol : IsNonlinearWaveSol Ω δ
      (fun u ↦ c₁ * Real.sin (2 * u) +
        c₂ * (2 * Real.sin u + Real.sin (2 * u) * Real.log (Real.tan (u / 2)))) w := by
    rw [isNonlinearWaveSol_iff]
    refine ⟨hw_cd, fun p hp ↦ ?_⟩
    have hxx : iteratedPartialFst 2 w p = -iteratedPartialFst 2 w0 p := by
      dsimp only [w]
      rw [iteratedPartialFst_sub hΩ contDiffOn_const hw0_cd hp, iteratedPartialFst_const_succ]; ring
    have hyy : iteratedPartialSnd 2 w p = -iteratedPartialSnd 2 w0 p := by
      dsimp only [w]
      rw [iteratedPartialSnd_sub hΩ contDiffOn_const hw0_cd hp, iteratedPartialSnd_const_succ]; ring
    rw [show boxOp δ w p = -boxOp δ w0 p by rw [boxOp_apply, boxOp_apply, hxx, hyy]; ring,
      hsol0.2 p hp]
    have hlog : Real.log (Real.tan (w p / 2)) = -Real.artanh (Real.sin (w0 p)) := by
      have h1 := neg_log_tan_half_eq_artanh_sin (hw_mem hp); dsimp only [w] at h1 ⊢
      rw [show Real.pi / 2 - (Real.pi / 2 - w0 p) = w0 p by ring] at h1; linarith
    have hsin2 : Real.sin (2 * w p) = Real.sin (2 * w0 p) := by
      dsimp only [w]
      rw [show 2 * (Real.pi / 2 - w0 p) = Real.pi - 2 * w0 p by ring, Real.sin_pi_sub]
    have hsin1 : Real.sin (w p) = Real.cos (w0 p) := Real.sin_pi_div_two_sub (w0 p)
    rw [hlog, hsin2, hsin1]; ring
  refine ⟨r, hr, A, B, w, hA2, hB2, hsol, hadd,
    isFuncSepCompatible_of_isFuncSepAdditive hΩ isOpen_Ioo hadd, fun p hp ↦ ?_⟩
  have hfx : partialFst w p = -partialFst w0 p := by
    dsimp only [w]
    rw [partialFst_sub (F := fun _ ↦ Real.pi / 2) (differentiableAt_const _)
      (hw0_cd.differentiableAt_fst hΩ (by norm_num) hp), partialFst_const]; ring
  have hfy : partialSnd w p = -partialSnd w0 p := by
    dsimp only [w]
    rw [partialSnd_sub (F := fun _ ↦ Real.pi / 2) (differentiableAt_const _)
      (hw0_cd.differentiableAt_snd hΩ (by norm_num) hp), partialSnd_const]; ring
  rw [hfx, hfy, neg_mul_neg]; exact hnondeg0 p hp

/-- Sufficiency for Case 7 of Proposition `\label{Q forms}`:
`Q(w) = c₁ sin(2 w) + c₂ (2 sin w + sin(2 w) log(tan(w / 2)))` admits a local non-degenerate
functionally separated solution for every `δ ∈ {1, i}` and `c₁, c₂ ∈ ℝ`, obtained from Case 6
via `w = π / 2 - w₀`. -/
theorem qforms_case7_sufficient {δ : ℂ} (hδ : IsUnitImag δ) (c₁ c₂ : ℝ) :
    ∃ I J U : Set ℝ, ∃ f A B F : ℝ → ℝ, ∃ w : ℝ × ℝ → ℝ,
      IsOpen I ∧ I.Nonempty ∧ IsOpen J ∧ J.Nonempty ∧ IsOpen U ∧
      IsNonlinearWaveSol (I ×ˢ J) δ
        (fun u ↦ c₁ * Real.sin (2 * u) +
          c₂ * (2 * Real.sin u + Real.sin (2 * u) * Real.log (Real.tan (u / 2)))) w ∧
      IsFuncSepAdditive (I ×ˢ J) U f A B w ∧ IsFuncSepCompatible (I ×ˢ J) F w ∧
      ∀ p ∈ I ×ˢ J, partialFst w p * partialSnd w p ≠ 0 := by
  obtain ⟨r, hr, A, B, w, _, _, hsol, hadd, hcomp, hnondeg⟩ :=
    qforms_case7_exists_factors hδ c₁ c₂
  exact ⟨Ioo (-r) r, Ioo (-r) r, Ioo 0 Real.pi, fun t ↦ -Real.log (Real.tan (t / 2)), A, B,
    funcSepProfile (fun t ↦ -Real.log (Real.tan (t / 2))), w,
    isOpen_Ioo, ⟨0, neg_lt_zero.mpr hr, hr⟩, isOpen_Ioo, ⟨0, neg_lt_zero.mpr hr, hr⟩, isOpen_Ioo,
    hsol, hadd, hcomp, hnondeg⟩

private lemma case8_pde_alg {σ c₁ c₂ u shu chu a1 b1 a2 b2 : ℝ} (hsh : shu ≠ 0) (hch : chu ≠ 0)
    (hrel : -2 * c₁ + 2 * c₂ * u - -1 * (a1 ^ 2 - σ * b1 ^ 2) =
      (a2 - σ * b2 - -1 * (2 * c₂)) * (shu / chu)) :
    chu / shu ^ 2 * (a1 ^ 2 - σ * b1 ^ 2) + -shu⁻¹ * (a2 - σ * b2) =
      c₁ * (2 * shu⁻¹ * (chu / shu)) +
        c₂ * (2 * shu⁻¹ + 2 * shu⁻¹ * (chu / shu) * -u) := by
  have hrel' : (-2 * c₁ + 2 * c₂ * u + (a1 ^ 2 - σ * b1 ^ 2)) * chu =
      (a2 - σ * b2 + 2 * c₂) * shu := by
    field_simp [hch] at hrel; linarith
  field_simp [hsh]; linear_combination hrel'

private lemma hasDerivAt_two_artanh_exp_neg {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t ↦ 2 * Real.artanh (Real.exp (-t))) (-(Real.sinh u)⁻¹) u := by
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hmem : Real.exp (-u) ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
  have hsh : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-u) * (-1)) u :=
    (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
  refine (((Real.hasDerivAt_artanh hmem).comp u hd_exp).const_mul 2).congr_deriv ?_
  have h1 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have hden : 1 - Real.exp (-u) ^ 2 = 2 * Real.exp (-u) * Real.sinh u := by
    calc 1 - Real.exp (-u) ^ 2 = Real.exp (-u) * Real.exp u - Real.exp (-u) * Real.exp (-u) := by
          rw [h1, sq]
      _ = 2 * Real.exp (-u) * Real.sinh u := by rw [Real.sinh_eq]; ring
  rw [hden]; field_simp [hexp_pos.ne', hsh]

private lemma hasDerivAt_neg_inv_sinh {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t ↦ -(Real.sinh t)⁻¹) (Real.cosh u / Real.sinh u ^ 2) u := by
  have hsh : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
  exact ((Real.hasDerivAt_sinh u).inv hsh).neg.congr_deriv (by field_simp [hsh])

private lemma case8_g_identities {u : ℝ} (hu : 0 < u) :
    let w := 2 * Real.artanh (Real.exp (-u))
    Real.tanh (w / 2) = Real.exp (-u) ∧
    Real.sinh w = (Real.sinh u)⁻¹ ∧
    Real.cosh w = Real.cosh u / Real.sinh u := by
  intro w
  have hsh_u : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hmem : Real.exp (-u) ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [Real.exp_pos (-u)], Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
  have hth : Real.tanh (w / 2) = Real.exp (-u) := by
    dsimp only [w]
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.tanh_artanh hmem]
  have hch_half : Real.cosh (w / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have h1_sub_th : 1 - Real.tanh (w / 2) ^ 2 = (Real.cosh (w / 2) ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 hch_half),
      Real.cosh_sq_sub_sinh_sq, one_div]
  have h1 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have hden : 1 - Real.exp (-u) ^ 2 = 2 * Real.exp (-u) * Real.sinh u := by
    calc 1 - Real.exp (-u) ^ 2 = Real.exp (-u) * Real.exp u - Real.exp (-u) * Real.exp (-u) := by
          rw [h1, sq]
      _ = 2 * Real.exp (-u) * Real.sinh u := by rw [Real.sinh_eq]; ring
  have hnum_ch : 1 + Real.exp (-u) ^ 2 = 2 * Real.exp (-u) * Real.cosh u := by
    calc 1 + Real.exp (-u) ^ 2 = Real.exp (-u) * Real.exp u + Real.exp (-u) * Real.exp (-u) := by
          rw [h1, sq]
      _ = 2 * Real.exp (-u) * Real.cosh u := by rw [Real.cosh_eq]; ring
  refine ⟨hth, ?_, ?_⟩
  · have hsh2 : Real.sinh w = 2 * Real.sinh (w / 2) * Real.cosh (w / 2) := by
      simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using Real.sinh_two_mul (w / 2)
    have hq : Real.sinh w = 2 * Real.tanh (w / 2) / (1 - Real.tanh (w / 2) ^ 2) := by
      rw [h1_sub_th, Real.tanh_eq_sinh_div_cosh, hsh2]; field_simp [hch_half]
    rw [hq, hth, hden]; field_simp [(Real.exp_pos (-u)).ne', hsh_u.ne']
  · have hch2 : Real.cosh w = Real.cosh (w / 2) ^ 2 + Real.sinh (w / 2) ^ 2 := by
      simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using Real.cosh_two_mul (w / 2)
    have hq : Real.cosh w = (1 + Real.tanh (w / 2) ^ 2) / (1 - Real.tanh (w / 2) ^ 2) := by
      rw [h1_sub_th, Real.tanh_eq_sinh_div_cosh, hch2]; field_simp [hch_half]
    rw [hq, hth, hden, hnum_ch]; field_simp [(Real.exp_pos (-u)).ne', hsh_u.ne']

/-- Explicit `-log (tanh (w / 2))` local non-degenerate solution data with `C^2` factors `(A, B)`
for Case 8 on a symmetric open square `Ioo (-r) r ×ˢ Ioo (-r) r` with `U = Ioi 0`. -/
theorem qforms_case8_exists_factors {δ : ℂ} (hδ : IsUnitImag δ) (c₁ c₂ : ℝ) :
    ∃ r > (0 : ℝ), ∃ A B : ℝ → ℝ, ∃ w : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 2 A (Ioo (-r) r) ∧ ContDiffOn ℝ 2 B (Ioo (-r) r) ∧
      IsNonlinearWaveSol (Ioo (-r) r ×ˢ Ioo (-r) r) δ
        (fun u ↦ c₁ * Real.sinh (2 * u) +
          c₂ * (2 * Real.sinh u + Real.sinh (2 * u) * Real.log (Real.tanh (u / 2)))) w ∧
      IsFuncSepAdditive (Ioo (-r) r ×ˢ Ioo (-r) r) (Ioi 0)
        (fun t ↦ -Real.log (Real.tanh (t / 2))) A B w ∧
      IsFuncSepCompatible (Ioo (-r) r ×ˢ Ioo (-r) r)
        (funcSepProfile (fun t ↦ -Real.log (Real.tanh (t / 2)))) w ∧
      ∀ p ∈ Ioo (-r) r ×ˢ Ioo (-r) r, partialFst w p * partialSnd w p ≠ 0 := by
  set σ : ℝ := unitImagSign δ
  have hσ2 : σ ^ 2 = 1 := hδ.unitImagSign_sq
  obtain ⟨a₁, ha₁_ne, hD0_ne⟩ := exists_choice_a1_ne_zero (2 * c₁ - 2 * c₂ + σ)
  let D₀ : ℝ := -2 * c₁ + 2 * c₂ + (a₁ ^ 2 - σ)
  have hD0 : D₀ ≠ 0 := by intro h; exact hD0_ne (by dsimp only [D₀] at h; linarith)
  let coth1 : ℝ := Real.cosh 1 / Real.sinh 1
  obtain ⟨ε, hε, A, B, hA2, hB2, hA0, hA'0, hA''0, hB0, hB'0, hB''0,
      hA_c, hB_c, hA'_c, hB'_c, hA''_c, hB''_c, hric⟩ :=
    exists_riccati_ode_pair hσ2 (by norm_num : (-1 : ℝ) ^ 2 = 1) (-2 * c₁) (2 * c₂) (1 / 2)
      (1 / 2) a₁ (coth1 * D₀ - c₂) (D₀ * (1 + coth1 ^ 2) - 2 * a₁ ^ 2 - 2 * c₂)
      (by dsimp only [D₀]; ring)
  let D : ℝ → ℝ → ℝ := fun x y ↦
    -2 * c₁ + 2 * c₂ * (A x + B y) - (-1) * (deriv A x ^ 2 - σ * deriv B y ^ 2)
  let N : ℝ → ℝ → ℝ := fun x y ↦ iteratedDeriv 2 A x - σ * iteratedDeriv 2 B y - (-1) * (2 * c₂)
  have hD_c : ContinuousAt (fun p : ℝ × ℝ ↦ D p.1 p.2) (0, 0) :=
    contAt_riccati_D hA_c hB_c hA'_c hB'_c
  have hN_c : ContinuousAt (fun p : ℝ × ℝ ↦ N p.1 p.2) (0, 0) :=
    contAt_riccati_N hA''_c hB''_c
  have hD0_eq : D 0 0 = D₀ := by dsimp only [D, D₀]; rw [hA0, hB0, hA'0, hB'0]; ring
  have hN0_eq : N 0 0 = coth1 * D₀ := by
    dsimp only [N]; rw [hA''0, hB''0]
    calc coth1 * D₀ - c₂ - σ * -(σ * -1 * (2 * c₂) / 2) - -1 * (2 * c₂)
        = coth1 * D₀ + (1 - σ ^ 2) * c₂ := by ring
      _ = coth1 * D₀ := by rw [hσ2]; ring
  have hN0_ne : N 0 0 ≠ 0 := by
    rw [hN0_eq]
    exact mul_ne_zero (div_pos (Real.cosh_pos 1) (Real.sinh_pos_iff.mpr zero_lt_one)).ne' hD0
  have hR0 : D 0 0 / N 0 0 = Real.tanh 1 := by
    rw [hD0_eq, hN0_eq, Real.tanh_eq_sinh_div_cosh]; dsimp only [coth1]
    field_simp [hD0, (Real.cosh_pos 1).ne', (Real.sinh_pos_iff.mpr zero_lt_one).ne']
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      0 < A p.1 + B p.2 ∧ N p.1 p.2 ≠ 0 ∧ D p.1 p.2 / N p.1 p.2 ∈ Ioo (-1 : ℝ) 1 ∧
      deriv A p.1 ≠ 0 ∧ deriv B p.2 ≠ 0 :=
    (((contAt_fst0 hA_c).add (contAt_snd0 hB_c)).eventually
      (isOpen_Ioi.mem_nhds (by change (0 : ℝ) < A 0 + B 0; rw [hA0, hB0]; norm_num))).and
      ((hN_c.eventually_ne hN0_ne).and
        (((hD_c.div hN_c hN0_ne).eventually
          (isOpen_Ioo.mem_nhds (by
            change D 0 0 / N 0 0 ∈ Ioo (-1 : ℝ) 1; rw [hR0]; exact tanh_mem_Ioo 1))).and
          (((contAt_fst0 hA'_c).eventually_ne (by rw [hA'0]; exact ha₁_ne)).and
            ((contAt_snd0 hB'_c).eventually_ne (by rw [hB'0]; norm_num)))))
  obtain ⟨r, hr, hrε, hrP⟩ := exists_pos_le_of_eventually_nhds_zero_prod hε hev
  have hsubr : Ioo (-r) r ⊆ Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hrε) hrε
  have hDN : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, D x y = N x y * Real.tanh (A x + B y) :=
    tanh_quot_of_riccati hr (by rw [hR0, hA0, hB0]; norm_num)
      (fun x hx y hy ↦ (hrP (x, y) ⟨hx, hy⟩).2.1) (fun x hx y hy ↦ (hrP (x, y) ⟨hx, hy⟩).2.2.1)
      (fun x hx y hy ↦ by
        obtain ⟨hdA, _, ⟨nₓ, dₓ, hdN, hdD, heq⟩, _⟩ := hric x (hsubr hx) y (hsubr hy)
        exact ⟨hdA, dₓ, nₓ, hdD, hdN, by linear_combination -heq⟩)
      (fun x hx y hy ↦ by
        obtain ⟨_, hdB, _, ⟨nᵧ, dᵧ, hdN, hdD, heq⟩⟩ := hric x (hsubr hx) y (hsubr hy)
        exact ⟨hdB, dᵧ, nᵧ, hdD, hdN, by linear_combination -heq⟩)
  let f : ℝ → ℝ := fun w ↦ -Real.log (Real.tanh (w / 2))
  let g : ℝ → ℝ := fun u ↦ 2 * Real.artanh (Real.exp (-u))
  have htanh_half_pos : ∀ w : ℝ, 0 < w → 0 < Real.tanh (w / 2) := fun w hw ↦ by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (half_pos hw)) (Real.cosh_pos _)
  have hf_props := contDiffOn_two_of_hasDerivAt (V := Ioi (0 : ℝ)) isOpen_Ioi
    (g := f) (g₁ := fun w ↦ -(Real.sinh w)⁻¹) (g₂ := fun w ↦ Real.cosh w / Real.sinh w ^ 2)
    (fun w hw ↦ by
      have hsh2 : Real.sinh w = 2 * Real.sinh (w / 2) * Real.cosh (w / 2) := by
        simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using Real.sinh_two_mul (w / 2)
      have hd_half : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) w := by
        simpa using (hasDerivAt_id w).div_const (2 : ℝ)
      have hd_raw := ((((Real.hasDerivAt_log (htanh_half_pos w hw).ne').comp w
        ((Real.hasDerivAt_tanh (w / 2)).comp w hd_half)).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl))
      exact hd_raw.congr_deriv (by
        rw [Real.tanh_eq_sinh_div_cosh, hsh2]
        field_simp [(Real.sinh_pos_iff.mpr (half_pos hw)).ne', (Real.cosh_pos (w / 2)).ne']))
    (fun _ hw ↦ hasDerivAt_neg_inv_sinh hw)
    (Real.continuous_cosh.continuousOn.div (Real.continuous_sinh.pow 2).continuousOn
      (fun _ hw ↦ pow_ne_zero 2 (Real.sinh_pos_iff.mpr hw).ne'))
  have hg_props := contDiffOn_two_of_hasDerivAt (V := Ioi (0 : ℝ)) isOpen_Ioi
    (g := g) (g₁ := fun u ↦ -(Real.sinh u)⁻¹) (g₂ := fun u ↦ Real.cosh u / Real.sinh u ^ 2)
    (fun _ hu ↦ hasDerivAt_two_artanh_exp_neg hu) (fun _ hu ↦ hasDerivAt_neg_inv_sinh hu)
    (Real.continuous_cosh.continuousOn.div (Real.continuous_sinh.pow 2).continuousOn
      (fun _ hu ↦ pow_ne_zero 2 (Real.sinh_pos_iff.mpr hu).ne'))
  have hpack := isFuncSep_comp_add_explicit (I := Ioo (-r) r) (J := Ioo (-r) r)
    (U := Ioi 0) (V := Ioi 0) (δ := δ)
    (Q := fun u ↦ c₁ * Real.sinh (2 * u) +
      c₂ * (2 * Real.sinh u + Real.sinh (2 * u) * Real.log (Real.tanh (u / 2))))
    (f := f) (g := g) (A := A) (B := B)
    isOpen_Ioo isOpen_Ioo isOpen_Ioi isOpen_Ioi hf_props.1
    (fun u hu ↦ by
      rw [hf_props.2.1 u hu]; exact neg_ne_zero.mpr (inv_ne_zero (Real.sinh_pos_iff.mpr hu).ne'))
    (fun u hu v hv huv ↦ by
      have hlog : Real.log (Real.tanh (u / 2)) = Real.log (Real.tanh (v / 2)) := by
        dsimp only [f] at huv; linarith
      linarith [Real.tanh_injective
        (Real.log_injOn_pos (htanh_half_pos u hu) (htanh_half_pos v hv) hlog)])
    hg_props.1
    (fun u hu ↦ by
      change (0 : ℝ) < 2 * Real.artanh (Real.exp (-u))
      have hle := Real.self_le_artanh (Real.exp_pos (-u)).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
      linarith [Real.exp_pos (-u)])
    (fun u hu ↦ by
      dsimp only [f, g]
      rw [(case8_g_identities hu).1, Real.log_exp]; ring)
    (hA2.mono hsubr) (hB2.mono hsubr) (fun p hp ↦ (hrP p hp).1)
    (fun p hp ↦ by
      rw [hg_props.2.1 _ (hrP p hp).1]
      exact ⟨neg_ne_zero.mpr (inv_ne_zero (Real.sinh_pos_iff.mpr (hrP p hp).1).ne'),
        (hrP p hp).2.2.2.1, (hrP p hp).2.2.2.2⟩)
    (fun p hp ↦ by
      set u := A p.1 + B p.2
      have hu : 0 < u := (hrP p hp).1
      have hsh_u : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
      have hch_u : 0 < Real.cosh u := Real.cosh_pos u
      obtain ⟨hth, hsh_g, hch_g⟩ := case8_g_identities hu
      rw [hg_props.2.1 u hu, hg_props.2.2 u hu, Real.sinh_two_mul, hsh_g, hch_g, hth, Real.log_exp]
      have hrel := hDN p.1 hp.1 p.2 hp.2; dsimp only [N, D] at hrel
      rw [Real.tanh_eq_sinh_div_cosh] at hrel
      exact case8_pde_alg (σ := σ) hsh_u.ne' hch_u.ne' hrel)
  exact ⟨r, hr, A, B, _, hA2.mono hsubr, hB2.mono hsubr, hpack.1, hpack.2.1, hpack.2.2.1,
    hpack.2.2.2⟩

/-- Sufficiency for Case 8 of Proposition `\label{Q forms}`:
`Q(w) = c₁ sinh(2 w) + c₂ (2 sinh w + sinh(2 w) log(tanh(w / 2)))` admits a local non-degenerate
functionally separated solution for every `δ ∈ {1, i}` and `c₁, c₂ ∈ ℝ`. -/
theorem qforms_case8_sufficient {δ : ℂ} (hδ : IsUnitImag δ) (c₁ c₂ : ℝ) :
    ∃ I J U : Set ℝ, ∃ f A B F : ℝ → ℝ, ∃ w : ℝ × ℝ → ℝ,
      IsOpen I ∧ I.Nonempty ∧ IsOpen J ∧ J.Nonempty ∧ IsOpen U ∧
      IsNonlinearWaveSol (I ×ˢ J) δ
        (fun u ↦ c₁ * Real.sinh (2 * u) +
          c₂ * (2 * Real.sinh u + Real.sinh (2 * u) * Real.log (Real.tanh (u / 2)))) w ∧
      IsFuncSepAdditive (I ×ˢ J) U f A B w ∧ IsFuncSepCompatible (I ×ˢ J) F w ∧
      ∀ p ∈ I ×ˢ J, partialFst w p * partialSnd w p ≠ 0 := by
  obtain ⟨r, hr, A, B, w, _, _, hsol, hadd, hcomp, hnondeg⟩ :=
    qforms_case8_exists_factors hδ c₁ c₂
  exact ⟨Ioo (-r) r, Ioo (-r) r, Ioi 0, fun t ↦ -Real.log (Real.tanh (t / 2)), A, B,
    funcSepProfile (fun t ↦ -Real.log (Real.tanh (t / 2))), w,
    isOpen_Ioo, ⟨0, neg_lt_zero.mpr hr, hr⟩, isOpen_Ioo, ⟨0, neg_lt_zero.mpr hr, hr⟩, isOpen_Ioi,
    hsol, hadd, hcomp, hnondeg⟩

/-! ### 2. Unified Sufficiency Proposition `\label{Q forms}` -/

/-- Unified sufficiency direction of Proposition `\label{Q forms}`: if `Q` has any of the eight
(repaired) forms in Proposition `\label{Q forms}`, then `w_xx - δ^2 w_yy = Q(w)` admits a local
smooth non-degenerate functionally separated solution for every `δ ∈ {1, i}`. -/
theorem prop_QForms_sufficient {δ : ℂ} (hδ : IsUnitImag δ) {Q : ℝ → ℝ}
    (hQ :
      (∃ c₁ c₂ : ℝ, Q = fun w ↦ c₁ * w + c₂) ∨
      (∃ c₁ c₂ : ℝ, Q = fun w ↦ c₁ * Real.exp (2 * w) + c₂ * Real.exp (-w)) ∨
      (∃ c c₁ c₂ : ℝ, Q = fun w ↦ c₁ * Real.exp (2 * c * w) + c₂ * Real.exp (-c * w)) ∨
      (∃ c₁ c₂ : ℝ, Q = fun w ↦ c₁ * w + c₂ * w * Real.log w) ∨
      (∃ c₁ c₂ : ℝ, Q = fun w ↦ c₁ * Real.sinh (2 * w) +
        c₂ * (2 * Real.cosh w + Real.sinh (2 * w) * Real.arctan (Real.sinh w))) ∨
      (∃ c₁ c₂ : ℝ, Q = fun w ↦ c₁ * Real.sin (2 * w) +
        (c₂ / 4) * (Real.sin (2 * w) * Real.artanh (Real.sin w) - 2 * Real.cos w)) ∨
      (∃ c₁ c₂ : ℝ, Q = fun w ↦ c₁ * Real.sin (2 * w) +
        c₂ * (2 * Real.sin w + Real.sin (2 * w) * Real.log (Real.tan (w / 2)))) ∨
      (∃ c₁ c₂ : ℝ, Q = fun w ↦ c₁ * Real.sinh (2 * w) +
        c₂ * (2 * Real.sinh w + Real.sinh (2 * w) * Real.log (Real.tanh (w / 2))))) :
    ∃ I J U : Set ℝ, ∃ f A B F : ℝ → ℝ, ∃ w : ℝ × ℝ → ℝ,
      IsOpen I ∧ I.Nonempty ∧ IsOpen J ∧ J.Nonempty ∧ IsOpen U ∧
      IsNonlinearWaveSol (I ×ˢ J) δ Q w ∧ IsFuncSepAdditive (I ×ˢ J) U f A B w ∧
      IsFuncSepCompatible (I ×ˢ J) F w ∧ ∀ p ∈ I ×ˢ J, partialFst w p * partialSnd w p ≠ 0 := by
  rcases hQ with ⟨c₁, c₂, rfl⟩ | ⟨c₁, c₂, rfl⟩ | ⟨c, c₁, c₂, rfl⟩ | ⟨c₁, c₂, rfl⟩ |
      ⟨c₁, c₂, rfl⟩ | ⟨c₁, c₂, rfl⟩ | ⟨c₁, c₂, rfl⟩ | ⟨c₁, c₂, rfl⟩
  · exact qforms_case1_sufficient hδ c₁ c₂
  · exact qforms_case2_sufficient hδ c₁ c₂
  · exact qforms_case3_sufficient hδ c c₁ c₂
  · exact qforms_case4_sufficient hδ c₁ c₂
  · exact qforms_case5_sufficient hδ c₁ c₂
  · exact qforms_case6_sufficient hδ c₁ c₂
  · exact qforms_case7_sufficient hδ c₁ c₂
  · exact qforms_case8_sufficient hδ c₁ c₂

/-! ### 3. Unified Solution Families -/

private lemma family_of_solutions_first_exists {δ κ : ℂ} (hδ : IsUnitImag δ)
    (hκ : IsUnitImag κ) (a : ℝ) :
    ∃ I J : Set ℝ, ∃ A B : ℝ → ℝ, ∃ w : ℝ × ℝ → ℝ,
      IsOpen I ∧ I.Nonempty ∧ IsOpen J ∧ J.Nonempty ∧
      ContDiffOn ℝ 2 A I ∧ ContDiffOn ℝ 2 B J ∧
      IsGenSinhGordonSol (I ×ˢ J) δ κ a w ∧
      IsFuncSepCompatible (I ×ˢ J) (fun u ↦ (κ * Complex.tanh (κ * (u : ℂ))).re) w ∧
      (∀ p ∈ I ×ˢ J,
        Complex.sinh (κ * (w p : ℂ)) = Complex.tan (κ * Complex.ofReal (A p.1 + B p.2))) ∧
      ∀ p ∈ I ×ˢ J, partialFst w p * partialSnd w p ≠ 0 := by
  rcases (isUnitImag_iff κ).mp hκ with rfl | rfl
  · obtain ⟨r, hr, A, B, w, hA2, hB2, hsol, hadd, _, hnondeg⟩ :=
      qforms_case5_exists_factors hδ (2 * a) 0
    let I := Ioo (-r) r
    have hI : IsOpen I := isOpen_Ioo
    have hIne : I.Nonempty := ⟨0, neg_lt_zero.mpr hr, hr⟩
    rw [isNonlinearWaveSol_iff] at hsol
    have hsol' : IsGenSinhGordonSol (I ×ˢ I) δ 1 a w := by
      rw [isGenSinhGordonSol_iff_isNonlinearWaveSol _ isUnitImag_one, isNonlinearWaveSol_iff]
      refine ⟨hsol.1, fun p hp ↦ ?_⟩
      rw [hsol.2 p hp]; simp
    rw [isFuncSepAdditive_iff] at hadd
    have heq : ∀ p ∈ I ×ˢ I,
        Complex.sinh ((1 : ℂ) * (w p : ℂ)) =
          Complex.tan ((1 : ℂ) * Complex.ofReal (A p.1 + B p.2)) :=
      fun p hp ↦ by
        have hAB : Real.sinh (w p) = Real.tan (A p.1 + B p.2) := by
          rw [← hadd.2.2.2.2.2 p hp, Real.tan_arctan]
        rw [one_mul, one_mul, ← Complex.ofReal_sinh, hAB, Complex.ofReal_tan]
    have hcomp' : IsFuncSepCompatible (I ×ˢ I)
        (fun u ↦ ((1 : ℂ) * Complex.tanh ((1 : ℂ) * (u : ℂ))).re) w :=
      isFuncSepCompatible_of_sinh_eq_tan (hI.prod hI) isUnitImag_one hsol.1
        (fun p hp ↦ Or.inl ⟨rfl, by
          rw [← hadd.2.2.2.2.2 p hp]
          exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩⟩)
        heq
    exact ⟨I, I, A, B, w, hI, hIne, hI, hIne, hA2, hB2, hsol', hcomp', heq, hnondeg⟩
  · obtain ⟨r, hr, A, B, w, hA2, hB2, hsol, hadd, _, hnondeg⟩ :=
      qforms_case6_exists_factors hδ (2 * a) 0
    let I := Ioo (-r) r
    have hI : IsOpen I := isOpen_Ioo
    have hIne : I.Nonempty := ⟨0, neg_lt_zero.mpr hr, hr⟩
    have hI1 : Complex.I ≠ (1 : ℂ) := fun h ↦ by simpa using congrArg Complex.im h
    rw [isNonlinearWaveSol_iff] at hsol
    have hsol' : IsGenSinhGordonSol (I ×ˢ I) δ Complex.I a w := by
      rw [isGenSinhGordonSol_iff_isNonlinearWaveSol _ isUnitImag_I, isNonlinearWaveSol_iff]
      refine ⟨hsol.1, fun p hp ↦ ?_⟩
      rw [hsol.2 p hp]; simp only [hI1, ↓reduceIte]; ring
    rw [isFuncSepAdditive_iff] at hadd
    have heq : ∀ p ∈ I ×ˢ I,
        Complex.sinh (Complex.I * (w p : ℂ)) =
          Complex.tan (Complex.I * Complex.ofReal (A p.1 + B p.2)) := fun p hp ↦ by
      have hw_mem : w p ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := hadd.2.2.2.2.1 hp
      have hsin_mem : Real.sin (w p) ∈ Ioo (-1 : ℝ) 1 := by
        have hc := Real.cos_pos_of_mem_Ioo hw_mem
        have hs := Real.sin_sq_add_cos_sq (w p)
        exact ⟨by nlinarith [sq_pos_of_pos hc], by nlinarith [sq_pos_of_pos hc]⟩
      have hAB : Real.sin (w p) = Real.tanh (A p.1 + B p.2) := by
        rw [← hadd.2.2.2.2.2 p hp, Real.tanh_artanh hsin_mem]
      rw [mul_comm Complex.I (w p : ℂ), Complex.sinh_mul_I, ← Complex.ofReal_sin, hAB,
        mul_comm Complex.I (Complex.ofReal (A p.1 + B p.2)), Complex.tan_mul_I,
        ← Complex.ofReal_tanh]
    have hcomp' : IsFuncSepCompatible (I ×ˢ I)
        (fun u ↦ (Complex.I * Complex.tanh (Complex.I * (u : ℂ))).re) w :=
      isFuncSepCompatible_of_sinh_eq_tan (hI.prod hI) isUnitImag_I hsol.1
        (fun p hp ↦ Or.inr ⟨hI1, hadd.2.2.2.2.1 hp⟩) heq
    exact ⟨I, I, A, B, w, hI, hIne, hI, hIne, hA2, hB2, hsol', hcomp', heq, hnondeg⟩

private lemma family_of_solutions_second_exists {δ κ : ℂ} (hδ : IsUnitImag δ)
    (hκ : IsUnitImag κ) (a : ℝ) :
    ∃ I J : Set ℝ, ∃ A B : ℝ → ℝ, ∃ w : ℝ × ℝ → ℝ,
      IsOpen I ∧ I.Nonempty ∧ IsOpen J ∧ J.Nonempty ∧
      ContDiffOn ℝ 2 A I ∧ ContDiffOn ℝ 2 B J ∧
      IsGenSinhGordonSol (I ×ˢ J) δ κ a w ∧
      IsFuncSepCompatible (I ×ˢ J) (fun u ↦ (κ * Complex.coth (κ * (u : ℂ))).re) w ∧
      (∀ p ∈ I ×ˢ J,
        Complex.tanh (κ * ((w p / 2 : ℝ) : ℂ)) =
          κ * Complex.exp (-2 * Complex.ofReal (A p.1 + B p.2))) ∧
      ∀ p ∈ I ×ˢ J, partialFst w p * partialSnd w p ≠ 0 := by
  rcases (isUnitImag_iff κ).mp hκ with rfl | rfl
  · obtain ⟨r, hr, A, B, w, hA2, hB2, hsol, hadd, _, hnondeg⟩ :=
      qforms_case8_exists_factors hδ (2 * a) 0
    let I := Ioo (-r) r
    let A' : ℝ → ℝ := fun x ↦ A x / 2
    let B' : ℝ → ℝ := fun y ↦ B y / 2
    have hI : IsOpen I := isOpen_Ioo
    have hIne : I.Nonempty := ⟨0, neg_lt_zero.mpr hr, hr⟩
    rw [isNonlinearWaveSol_iff] at hsol
    have hsol' : IsGenSinhGordonSol (I ×ˢ I) δ 1 a w := by
      rw [isGenSinhGordonSol_iff_isNonlinearWaveSol _ isUnitImag_one, isNonlinearWaveSol_iff]
      refine ⟨hsol.1, fun p hp ↦ ?_⟩
      rw [hsol.2 p hp]; simp
    rw [isFuncSepAdditive_iff] at hadd
    have heq : ∀ p ∈ I ×ˢ I,
        Complex.tanh ((1 : ℂ) * ((w p / 2 : ℝ) : ℂ)) =
          (1 : ℂ) * Complex.exp (-2 * Complex.ofReal (A' p.1 + B' p.2)) := fun p hp ↦ by
      have hw_pos : 0 < w p := hadd.2.2.2.2.1 hp
      have htanh_pos : 0 < Real.tanh (w p / 2) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr (half_pos hw_pos)) (Real.cosh_pos _)
      have hlog : Real.log (Real.tanh (w p / 2)) = -2 * (A' p.1 + B' p.2) := by
        dsimp only [A', B']
        linarith [hadd.2.2.2.2.2 p hp]
      have hth : Real.tanh (w p / 2) = Real.exp (-2 * (A' p.1 + B' p.2)) := by
        rw [← Real.exp_log htanh_pos, hlog]
      rw [one_mul, one_mul, ← Complex.ofReal_tanh, hth, Complex.ofReal_exp,
        show Complex.ofReal (-2 * (A' p.1 + B' p.2)) = -2 * Complex.ofReal (A' p.1 + B' p.2) by
          push_cast; ring]
    have hcomp' : IsFuncSepCompatible (I ×ˢ I)
        (fun u ↦ ((1 : ℂ) * Complex.coth ((1 : ℂ) * (u : ℂ))).re) w :=
      isFuncSepCompatible_of_tanh_half_eq_exp (hI.prod hI) isUnitImag_one hsol.1
        (fun p hp ↦ Or.inl ⟨rfl, hadd.2.2.2.2.1 hp⟩) heq
    exact ⟨I, I, A', B', w, hI, hIne, hI, hIne, hA2.div_const 2, hB2.div_const 2,
      hsol', hcomp', heq, hnondeg⟩
  · obtain ⟨r, hr, A, B, w, hA2, hB2, hsol, hadd, _, hnondeg⟩ :=
      qforms_case7_exists_factors hδ (2 * a) 0
    let I := Ioo (-r) r
    let A' : ℝ → ℝ := fun x ↦ A x / 2
    let B' : ℝ → ℝ := fun y ↦ B y / 2
    have hI : IsOpen I := isOpen_Ioo
    have hIne : I.Nonempty := ⟨0, neg_lt_zero.mpr hr, hr⟩
    have hI1 : Complex.I ≠ (1 : ℂ) := fun h ↦ by simpa using congrArg Complex.im h
    rw [isNonlinearWaveSol_iff] at hsol
    have hsol' : IsGenSinhGordonSol (I ×ˢ I) δ Complex.I a w := by
      rw [isGenSinhGordonSol_iff_isNonlinearWaveSol _ isUnitImag_I, isNonlinearWaveSol_iff]
      refine ⟨hsol.1, fun p hp ↦ ?_⟩
      rw [hsol.2 p hp]; simp only [hI1, ↓reduceIte]; ring
    rw [isFuncSepAdditive_iff] at hadd
    have heq : ∀ p ∈ I ×ˢ I,
        Complex.tanh (Complex.I * ((w p / 2 : ℝ) : ℂ)) =
          Complex.I * Complex.exp (-2 * Complex.ofReal (A' p.1 + B' p.2)) := fun p hp ↦ by
      have hw_mem : w p ∈ Ioo (0 : ℝ) Real.pi := hadd.2.2.2.2.1 hp
      have htan_pos : 0 < Real.tan (w p / 2) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hw_mem.1) (by linarith [hw_mem.2])
      have hlog : Real.log (Real.tan (w p / 2)) = -2 * (A' p.1 + B' p.2) := by
        dsimp only [A', B']
        linarith [hadd.2.2.2.2.2 p hp]
      have htn : Real.tan (w p / 2) = Real.exp (-2 * (A' p.1 + B' p.2)) := by
        rw [← Real.exp_log htan_pos, hlog]
      rw [mul_comm Complex.I ((w p / 2 : ℝ) : ℂ), Complex.tanh_mul_I, ← Complex.ofReal_tan,
        htn, Complex.ofReal_exp, mul_comm _ Complex.I,
        show Complex.ofReal (-2 * (A' p.1 + B' p.2)) = -2 * Complex.ofReal (A' p.1 + B' p.2) by
          push_cast; ring]
    have hcomp' : IsFuncSepCompatible (I ×ˢ I)
        (fun u ↦ (Complex.I * Complex.coth (Complex.I * (u : ℂ))).re) w :=
      isFuncSepCompatible_of_tanh_half_eq_exp (hI.prod hI) isUnitImag_I hsol.1
        (fun p hp ↦ Or.inr ⟨hI1, hadd.2.2.2.2.1 hp⟩) heq
    exact ⟨I, I, A', B', w, hI, hIne, hI, hIne, hA2.div_const 2, hB2.div_const 2,
      hsol', hcomp', heq, hnondeg⟩

/-- Existence direction of Theorem `\label{Family of solutions}` (`Functionally_separation.tex`
lines 161–174): for every `δ, κ ∈ {1, i}` and every `a ∈ ℝ`, the generalized sinh-Gordon
equation `□_δ w = (2 a / κ) sinh(2 κ w)` admits local non-degenerate functionally separated
solutions in both integrating families `sinh(κ w) = tan(κ (A + B))` and
`tanh(κ w / 2) = κ exp(-2 (A + B))` with `C^2` factors `(A, B)`. -/
theorem family_of_solutions_exists {δ κ : ℂ} (hδ : IsUnitImag δ) (hκ : IsUnitImag κ)
    (a : ℝ) :
    (∃ I J : Set ℝ, ∃ A B : ℝ → ℝ, ∃ w : ℝ × ℝ → ℝ,
      IsOpen I ∧ I.Nonempty ∧ IsOpen J ∧ J.Nonempty ∧
      ContDiffOn ℝ 2 A I ∧ ContDiffOn ℝ 2 B J ∧
      IsGenSinhGordonSol (I ×ˢ J) δ κ a w ∧
      IsFuncSepCompatible (I ×ˢ J) (fun u ↦ (κ * Complex.tanh (κ * (u : ℂ))).re) w ∧
      (∀ p ∈ I ×ˢ J,
        Complex.sinh (κ * (w p : ℂ)) = Complex.tan (κ * Complex.ofReal (A p.1 + B p.2))) ∧
      ∀ p ∈ I ×ˢ J, partialFst w p * partialSnd w p ≠ 0) ∧
    (∃ I J : Set ℝ, ∃ A B : ℝ → ℝ, ∃ w : ℝ × ℝ → ℝ,
      IsOpen I ∧ I.Nonempty ∧ IsOpen J ∧ J.Nonempty ∧
      ContDiffOn ℝ 2 A I ∧ ContDiffOn ℝ 2 B J ∧
      IsGenSinhGordonSol (I ×ˢ J) δ κ a w ∧
      IsFuncSepCompatible (I ×ˢ J) (fun u ↦ (κ * Complex.coth (κ * (u : ℂ))).re) w ∧
      (∀ p ∈ I ×ˢ J,
        Complex.tanh (κ * ((w p / 2 : ℝ) : ℂ)) =
          κ * Complex.exp (-2 * Complex.ofReal (A p.1 + B p.2))) ∧
      ∀ p ∈ I ×ˢ J, partialFst w p * partialSnd w p ≠ 0) :=
  ⟨family_of_solutions_first_exists hδ hκ a, family_of_solutions_second_exists hδ hκ a⟩

end Papers.arxiv_2310_06503
