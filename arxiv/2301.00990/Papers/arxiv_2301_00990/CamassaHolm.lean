/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2301_00990.Equations

import PaperLib.Analysis.PDE.PeriodicDispersive.PeriodicCalculus
import PaperLib.Analysis.PDE.PeriodicDispersive.WaveExistence
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Periodic Invariants of the Camassa--Holm Equation (`arXiv:2301.00990v1`)

This module formalizes Section 2.2 of `arXiv:2301.00990v1`, proving conservation of the first three
periodic invariants `E₁, E₂, E₃` of the Camassa--Holm equation
`u_t - u_{xxt} + 3 u u_x = 2 u_x u_{xx} + u u_{xxx}` (Eq. (1.3)) via the energy method and
the skew-adjoint operator `∂ₓ (1 - ∂ₓ²)⁻¹`, together with a smooth non-constant periodic
traveling-wave solution witness.

## Main declarations

* `Papers.arxiv_2301_00990.camassaHolmE1`, `Papers.arxiv_2301_00990.camassaHolmE2`,
  `Papers.arxiv_2301_00990.camassaHolmE3`: periodic invariants `E₁, E₂, E₃` (`main.tex:216–218`).
* `Papers.arxiv_2301_00990.camassaHolm_energy_split_eq1_7`,
  `Papers.arxiv_2301_00990.camassaHolm_termA_eq1_8`,
  `Papers.arxiv_2301_00990.camassaHolm_termB_eq1_9`: energy-method decomposition Eq. (2.11)
  and term identities Eqs. (2.12) and (2.13) (`main.tex:327–351`).
* `Papers.arxiv_2301_00990.hasDerivAt_camassaHolmE1_zero`,
  `Papers.arxiv_2301_00990.camassaHolmE1_conserved`,
  `Papers.arxiv_2301_00990.hasDerivAt_camassaHolmE2_zero`,
  `Papers.arxiv_2301_00990.camassaHolmE2_conserved`,
  `Papers.arxiv_2301_00990.hasDerivAt_camassaHolmE3_zero`,
  `Papers.arxiv_2301_00990.camassaHolmE3_conserved`: conservation of `E₁, E₂, E₃` along periodic
  solutions of Eq. (1.3).
* `Papers.arxiv_2301_00990.exists_nontrivial_periodic_camassaHolmSol`: smooth non-constant
  periodic global solution witness for Eq. (1.3).

## Source correspondence

* Section 1 (`main.tex`, lines 208--219): Eq. (1.3) and
  invariants `E₁, E₂, E₃`.
* Section 2.2 (`main.tex`, lines 315--360): conservation of
  `E₁, E₂, E₃` and identities Eqs. (2.9)--(2.13).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_00990

open Filter Function MeasureTheory PeriodicDispersive Set
open scoped ContDiff Topology

/-! ### Internal periodic calculus and regularity helpers -/

private lemma contDiff_slice {n : ℕ} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ n (Function.uncurry u) (I ×ˢ Set.univ)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ n (u t) :=
  contDiffOn_univ.mp <|
    hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ ↦ ⟨ht, mem_univ x⟩

private lemma contDiff_timeDeriv {n : ℕ} {I : Set ℝ} (hI : IsOpen I) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ (n + 1) (Function.uncurry u) (I ×ˢ Set.univ)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ n (fun x ↦ deriv (fun s ↦ u s x) t) := by
  have hW : IsOpen (I ×ˢ (Set.univ : Set ℝ)) := hI.prod isOpen_univ
  have hu' : ContDiffOn ℝ ((n : ℕ∞ω) + 1) (Function.uncurry u) (I ×ˢ Set.univ) := by
    exact_mod_cast hu
  have hfd : ContDiffOn ℝ n
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (1, 0)) (I ×ˢ Set.univ) :=
    (hu'.fderiv_of_isOpen hW le_rfl).clm_apply contDiffOn_const
  have hslice : ContDiff ℝ n (fun x ↦ fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) :=
    contDiffOn_univ.mp <|
      hfd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ ↦ ⟨ht, mem_univ x⟩
  have heq : (fun x ↦ deriv (fun s ↦ u s x) t) =
      fun x ↦ fderiv ℝ (Function.uncurry u) (t, x) (1, 0) := funext fun x ↦ by
    have hcd : ContDiffAt ℝ 1 (Function.uncurry u) (t, x) :=
      (hu.of_le (by exact_mod_cast Nat.le_add_left 1 n)).contDiffAt
        (hW.mem_nhds ⟨ht, mem_univ x⟩)
    exact (TauCeti.hasDerivAt_parameterCurve_uncurry (hcd.differentiableAt one_ne_zero)).deriv
  rwa [heq]

private lemma hasDerivAt_iteratedDeriv {n : ℕ∞ω} {k : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (hk : ((k + 1 : ℕ) : ℕ∞ω) ≤ n) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k
    (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hk) x).hasDerivAt

private lemma hasDerivAt_self_of_cd {n : ℕ∞ω} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt f (deriv f x) x := by
  simpa only [Nat.zero_add, iteratedDeriv_zero, iteratedDeriv_one] using
    hasDerivAt_iteratedDeriv (k := 0) hf hn x

private lemma hasDerivAt_deriv_of_cd {n : ℕ∞ω} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hn : 2 ≤ n) (x : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv (k := 1) hf hn x

private lemma hasDerivAt_iteratedDeriv_two_of_cd {n : ℕ∞ω} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hn : 3 ≤ n) (x : ℝ) :
    HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x :=
  hasDerivAt_iteratedDeriv (k := 2) hf hn x

private lemma continuous_deriv_of_cd {n : ℕ∞ω} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hn : 1 ≤ n) : Continuous (deriv f) := by
  simpa only [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 hn

private lemma hasDerivAt_fst_of_contDiffOn {I : Set ℝ} (hI : IsOpen I) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Set.univ)) {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    HasDerivAt (fun s ↦ u s x) (deriv (fun s ↦ u s x) t) t := by
  simpa only [iteratedDeriv_zero] using
    hasDerivAt_iteratedDeriv_snd_of_contDiffOn (m := 0) hI hu ht x

private lemma intervalIntegral_eq_of_sub_hasDerivAt_periodic {A B F : ℝ → ℝ} {T : ℝ}
    (hA : Continuous A) (hB : Continuous B)
    (hF : ∀ x, HasDerivAt F (A x - B x) x) (hper : Periodic F T) :
    ∫ x in (0 : ℝ)..T, A x = ∫ x in (0 : ℝ)..T, B x := by
  have hzero := intervalIntegral_eq_zero_of_hasDerivAt_periodic hF (hA.sub hB) hper
  rw [intervalIntegral.integral_sub (hA.intervalIntegrable 0 T) (hB.intervalIntegrable 0 T),
    sub_eq_zero] at hzero
  exact hzero

/-! ### Section 1: Camassa--Holm periodic invariants `E₁, E₂, E₃` -/

/-- First periodic invariant `E₁ = ∫_0^T (v - v_{xx}) dx` of the Camassa--Holm equation
(`main.tex:216`). -/
def camassaHolmE1 (T : ℝ) (v : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..T, (v x - iteratedDeriv 2 v x)

/-- Definitional unfolding of `camassaHolmE1`. -/
theorem camassaHolmE1_def (T : ℝ) (v : ℝ → ℝ) :
    camassaHolmE1 T v = ∫ x in (0 : ℝ)..T, (v x - iteratedDeriv 2 v x) := by rw [camassaHolmE1]

/-- Second periodic invariant `E₂ = (1 / 2) ∫_0^T (v^2 + v_x^2) dx` of the Camassa--Holm equation
(`main.tex:217`). -/
def camassaHolmE2 (T : ℝ) (v : ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ x in (0 : ℝ)..T, (v x ^ 2 + deriv v x ^ 2)

/-- Definitional unfolding of `camassaHolmE2`. -/
theorem camassaHolmE2_def (T : ℝ) (v : ℝ → ℝ) :
    camassaHolmE2 T v = (1 / 2) * ∫ x in (0 : ℝ)..T, (v x ^ 2 + deriv v x ^ 2) := by
  rw [camassaHolmE2]

/-- Third periodic invariant `E₃ = (1 / 2) ∫_0^T v (v^2 + v_x^2) dx` of the Camassa--Holm equation
(`main.tex:218`). -/
def camassaHolmE3 (T : ℝ) (v : ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ x in (0 : ℝ)..T, v x * (v x ^ 2 + deriv v x ^ 2)

/-- Definitional unfolding of `camassaHolmE3`. -/
theorem camassaHolmE3_def (T : ℝ) (v : ℝ → ℝ) :
    camassaHolmE3 T v = (1 / 2) * ∫ x in (0 : ℝ)..T, v x * (v x ^ 2 + deriv v x ^ 2) := by
  rw [camassaHolmE3]

/-! ### Section 2: Energy-method identities Eqs. (2.11), (2.12), (2.13) -/

/-- Energy-method pairing split Eq. (2.11) (`main.tex:327–331`): multiplying
`u_t + u u_x + g_x = 0` by `3 u^2 + u_x^2 - 2 (u u_x)_x` and integrating over `[0, T]` splits into
`A + B = 0`. -/
theorem camassaHolm_energy_split_eq1_7 {T : ℝ} {u_t v g : ℝ → ℝ}
    (hut : Continuous u_t) (hv : ContDiff ℝ 3 v) (hg : ContDiff ℝ 1 g)
    (hevol : ∀ x, u_t x + v x * deriv v x + deriv g x = 0) :
    0 = (∫ x in (0 : ℝ)..T,
        (u_t x + v x * deriv v x + deriv g x) *
          (3 * v x ^ 2 + deriv v x ^ 2 - 2 * deriv (fun y ↦ v y * deriv v y) x)) ∧
      (∫ x in (0 : ℝ)..T,
        (u_t x + v x * deriv v x + deriv g x) *
          (3 * v x ^ 2 + deriv v x ^ 2 - 2 * deriv (fun y ↦ v y * deriv v y) x)) =
        (∫ x in (0 : ℝ)..T, u_t x *
          (3 * v x ^ 2 + deriv v x ^ 2 - 2 * deriv (fun y ↦ v y * deriv v y) x)) +
        ∫ x in (0 : ℝ)..T, (v x * deriv v x + deriv g x) *
          (3 * v x ^ 2 + deriv v x ^ 2 - 2 * deriv (fun y ↦ v y * deriv v y) x) := by
  have hw_cd : ContDiff ℝ 1 (fun y ↦ v y * deriv v y) :=
    (hv.of_le (by norm_num)).mul ((hv.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).deriv')
  have hc0 : Continuous v := hv.continuous
  have hc1 : Continuous (deriv v) := continuous_deriv_of_cd hv (by norm_num)
  have hcw : Continuous (deriv (fun y ↦ v y * deriv v y)) := continuous_deriv_of_cd hw_cd le_rfl
  have hcg : Continuous (deriv g) := continuous_deriv_of_cd hg le_rfl
  let M : ℝ → ℝ := fun x ↦ 3 * v x ^ 2 + deriv v x ^ 2 - 2 * deriv (fun y ↦ v y * deriv v y) x
  have hM : Continuous M := by dsimp only [M]; fun_prop
  refine ⟨?_, ?_⟩
  · have hz : (fun x ↦ (u_t x + v x * deriv v x + deriv g x) * M x) = fun _ ↦ 0 :=
      funext fun x ↦ by rw [hevol x, zero_mul]
    simp [M, hz]
  · have ia : IntervalIntegrable (fun x ↦ u_t x * M x) volume 0 T :=
      (hut.mul hM).intervalIntegrable 0 T
    have ib : IntervalIntegrable (fun x ↦ (v x * deriv v x + deriv g x) * M x) volume 0 T :=
      (((hc0.mul hc1).add hcg).mul hM).intervalIntegrable 0 T
    rw [← intervalIntegral.integral_add ia ib]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [M]; ring

/-- Energy-method identity Eq. (2.12) (`main.tex:333–339`): for a `C³` `T`-periodic family `u`
on an open time domain `I`, the time derivative of `∫_0^T (u^3 + u u_x^2) dx` at `t ∈ I` equals
`A = ∫_0^T u_t (3 u^2 + u_x^2 - 2 (u u_x)_x) dx`. -/
theorem camassaHolm_termA_eq1_8 {I : Set ℝ} (hI : IsOpen I) {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..T, (u s x ^ 3 + u s x * deriv (u s) x ^ 2))
      (∫ x in (0 : ℝ)..T, deriv (fun s ↦ u s x) t *
        (3 * u t x ^ 2 + deriv (u t) x ^ 2 -
          2 * deriv (fun y ↦ u t y * deriv (u t) y) x)) t := by
  have hu1 : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Set.univ) := hu.of_le (by norm_num)
  have hud1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (I ×ˢ Set.univ) :=
    (contDiffOn_deriv_snd_of_contDiffOn (n := 2) hI hu).of_le (by norm_num)
  have hG : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 p.2 ^ 3 + u p.1 p.2 * deriv (u p.1) p.2 ^ 2)
      (I ×ˢ Set.univ) := (hu1.pow 3).add (hu1.mul (hud1.pow 2))
  let u_t : ℝ → ℝ := fun y ↦ deriv (fun s ↦ u s y) t
  have hu_t_cd : ContDiff ℝ 2 u_t := contDiff_timeDeriv hI hu ht
  have hu_t_cont : Continuous (fun x ↦ deriv (fun s ↦ u s x) t) := hu_t_cd.continuous
  have hu_t_per : Periodic u_t T := fun y ↦ by
    change deriv (fun s ↦ u s (y + T)) t = deriv (fun s ↦ u s y) t
    rw [funext fun s ↦ hper s y]
  have hv : ContDiff ℝ 3 (u t) := contDiff_slice hu ht
  have hv_cont : Continuous (u t) := hv.continuous
  let G_t : ℝ → ℝ := fun x ↦
    3 * u t x ^ 2 * u_t x + u_t x * deriv (u t) x ^ 2 + 2 * u t x * deriv (u t) x * deriv u_t x
  have hd_int : HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..T, (u s x ^ 3 + u s x * deriv (u s) x ^ 2))
      (∫ x in (0 : ℝ)..T, G_t x) t :=
    hasDerivAt_intervalIntegral_of_contDiffOn_prod hI hG ht fun x ↦
      ((((hasDerivAt_fst_of_contDiffOn hI hu1 ht x).fun_pow 3).fun_add
        ((hasDerivAt_fst_of_contDiffOn hI hu1 ht x).fun_mul
          ((hasDerivAt_deriv_snd_of_contDiffOn hI (hu.of_le (by norm_num)) ht x).fun_pow
            2)))).congr_deriv (by simp only [G_t, u_t, Nat.cast_ofNat]; ring)
  let w : ℝ → ℝ := fun y ↦ u t y * deriv (u t) y
  have hw_cd : ContDiff ℝ 1 w :=
    (hv.of_le (by norm_num)).mul ((hv.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).deriv')
  have hw_per : Periodic w T := fun y ↦ by simp only [w, hper t y, (hper t).deriv y]
  have hdv : Continuous (deriv (u t)) := continuous_deriv_of_cd hv (by norm_num)
  have hdu_t : Continuous (deriv u_t) := continuous_deriv_of_cd hu_t_cd (by norm_num)
  have hdw : Continuous (deriv (fun y ↦ u t y * deriv (u t) y)) :=
    continuous_deriv_of_cd hw_cd le_rfl
  refine hd_int.congr_deriv (intervalIntegral_eq_of_sub_hasDerivAt_periodic
    (by dsimp only [G_t, u_t]; fun_prop) (by fun_prop)
    (F := fun x ↦ 2 * u_t x * w x) (fun x ↦ ?_)
    (fun x ↦ by simp only [hu_t_per x, hw_per x]))
  exact ((((hasDerivAt_self_of_cd hu_t_cd (by norm_num) x).const_mul 2).fun_mul
    (hasDerivAt_self_of_cd hw_cd le_rfl x))).congr_deriv (by simp only [G_t, u_t, w]; ring)

/-- Energy-method identity Eq. (2.13) (`main.tex:341–351`): for `C³` `T`-periodic functions
`v, g` satisfying `g - g_{xx} = v^2 + (1 / 2) v_x^2`, the nonlinear and nonlocal integral
`B = ∫_0^T (v v_x + g_x) (3 v^2 + v_x^2 - 2 (v v_x)_x) dx` vanishes. -/
theorem camassaHolm_termB_eq1_9 {T : ℝ} {v g : ℝ → ℝ}
    (hv : ContDiff ℝ 3 v) (hg : ContDiff ℝ 3 g)
    (hperv : Periodic v T) (hperg : Periodic g T)
    (hg_eq : ∀ x, g x - iteratedDeriv 2 g x = v x ^ 2 + (1 / 2) * deriv v x ^ 2) :
    ∫ x in (0 : ℝ)..T,
      (v x * deriv v x + deriv g x) *
        (3 * v x ^ 2 + deriv v x ^ 2 - 2 * deriv (fun y ↦ v y * deriv v y) x) = 0 := by
  let w : ℝ → ℝ := fun y ↦ v y * deriv v y
  have hw_cd : ContDiff ℝ 1 w :=
    (hv.of_le (by norm_num)).mul ((hv.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).deriv')
  have hw_per : Periodic w T := fun y ↦ by simp only [w, hperv y, hperv.deriv y]
  have hv_cont : Continuous v := hv.continuous
  have hg_cont : Continuous g := hg.continuous
  have hdv : Continuous (deriv v) := continuous_deriv_of_cd hv (by norm_num)
  have hdw : Continuous (deriv w) := continuous_deriv_of_cd hw_cd le_rfl
  have hdg : Continuous (deriv g) := continuous_deriv_of_cd hg (by norm_num)
  have hdg2 : Continuous (iteratedDeriv 2 g) := hg.continuous_iteratedDeriv 2 (by norm_num)
  calc
    (∫ x in (0 : ℝ)..T, (v x * deriv v x + deriv g x) *
        (3 * v x ^ 2 + deriv v x ^ 2 - 2 * deriv w x))
      = ∫ x in (0 : ℝ)..T, (v x * deriv v x ^ 3 +
          deriv g x * (3 * v x ^ 2 + deriv v x ^ 2) + 2 * iteratedDeriv 2 g x * w x) := by
        refine intervalIntegral_eq_of_sub_hasDerivAt_periodic (by dsimp only [w]; fun_prop)
          (by dsimp only [w]; fun_prop)
          (F := fun x ↦ (3 / 4) * v x ^ 4 - w x ^ 2 - 2 * deriv g x * w x) (fun x ↦ ?_)
          (fun x ↦ by simp only [hperv x, hw_per x, hperg.deriv x])
        exact ((((((hasDerivAt_self_of_cd hv (by norm_num) x).fun_pow 4).const_mul (3 / 4)).sub
          ((hasDerivAt_self_of_cd hw_cd le_rfl x).fun_pow 2)).sub
          (((hasDerivAt_deriv_of_cd hg (by norm_num) x).const_mul 2).fun_mul
            (hasDerivAt_self_of_cd hw_cd le_rfl x)))).congr_deriv
          (by simp only [w, Nat.cast_ofNat]; ring)
    _ = ∫ x in (0 : ℝ)..T,
          (deriv g x * (3 * v x ^ 2 + deriv v x ^ 2) + 2 * g x * (v x * deriv v x)) := by
        refine intervalIntegral_eq_of_sub_hasDerivAt_periodic (by dsimp only [w]; fun_prop)
          (by fun_prop) (F := fun x ↦ -(1 / 2) * v x ^ 4) (fun x ↦ ?_)
          (fun x ↦ by simp only [hperv x])
        have hg2 : iteratedDeriv 2 g x = g x - v x ^ 2 - (1 / 2) * deriv v x ^ 2 := by
          linarith [hg_eq x]
        exact (((hasDerivAt_self_of_cd hv (by norm_num) x).fun_pow 4).const_mul
          (-(1 / 2))).congr_deriv (by simp only [w, hg2, Nat.cast_ofNat]; ring)
    _ = ∫ x in (0 : ℝ)..T, deriv g x * (2 * v x ^ 2 + deriv v x ^ 2) := by
        refine intervalIntegral_eq_of_sub_hasDerivAt_periodic (by fun_prop) (by fun_prop)
          (F := fun x ↦ g x * v x ^ 2) (fun x ↦ ?_) (fun x ↦ by simp only [hperg x, hperv x])
        exact ((hasDerivAt_self_of_cd hg (by norm_num) x).fun_mul
          ((hasDerivAt_self_of_cd hv (by norm_num) x).fun_pow 2)).congr_deriv
          (by simp only [Nat.cast_ofNat]; ring)
    _ = 2 * ∫ x in (0 : ℝ)..T, deriv g x * (g x - 1 * iteratedDeriv 2 g x) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by
          linarith [congrArg (fun z ↦ 2 * deriv g x * z) (hg_eq x)]
    _ = 0 := by rw [intervalIntegral_deriv_mul_helmholtz_eq_zero hg hperg, mul_zero]

/-! ### Section 3: Conservation of `E₁, E₂, E₃` along periodic solutions -/

/-- Time-derivative form of conservation of `E₁` for `C³` `T`-periodic solutions of the
Camassa--Holm equation on an open time domain `I` (`main.tex:317`). -/
theorem hasDerivAt_camassaHolmE1_zero {I : Set ℝ} (hI : IsOpen I) {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsCamassaHolmSol I u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ camassaHolmE1 T (u s)) 0 t := by
  simp_rw [camassaHolmE1_def]
  rw [isCamassaHolmSol_def] at hsol
  have hu1 : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Set.univ) := hu.of_le (by norm_num)
  have hG : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 p.2 - iteratedDeriv 2 (u p.1) p.2)
      (I ×ˢ Set.univ) :=
    hu1.sub (contDiffOn_iteratedDeriv_snd_of_contDiffOn (n := 1) (m := 2) hI hu)
  have hv : ContDiff ℝ 3 (u t) := contDiff_slice hu ht
  let Q : ℝ → ℝ := fun x ↦
    -(3 / 2) * u t x ^ 2 + (1 / 2) * deriv (u t) x ^ 2 + u t x * iteratedDeriv 2 (u t) x
  let var : ℝ → ℝ := fun x ↦
    -3 * u t x * deriv (u t) x + 2 * deriv (u t) x * iteratedDeriv 2 (u t) x +
      u t x * iteratedDeriv 3 (u t) x
  have hflux : ∀ x, HasDerivAt Q (var x) x := fun x ↦
    (((((hasDerivAt_self_of_cd hv (by norm_num) x).fun_pow 2).const_mul (-(3 / 2))).fun_add
      (((hasDerivAt_deriv_of_cd hv (by norm_num) x).fun_pow 2).const_mul (1 / 2))).fun_add
      ((hasDerivAt_self_of_cd hv (by norm_num) x).fun_mul
        (hasDerivAt_iteratedDeriv_two_of_cd hv le_rfl x))).congr_deriv
      (by simp only [var, Nat.cast_ofNat]; ring)
  have hpart : ∀ x, HasDerivAt (fun s ↦ u s x - iteratedDeriv 2 (u s) x) (var x) t := fun x ↦
    ((hasDerivAt_fst_of_contDiffOn hI hu1 ht x).sub
      ((hasDerivAt_iteratedDeriv_snd_of_contDiffOn (m := 2) hI hu ht x)
        |>.differentiableAt.hasDerivAt)).congr_deriv (by dsimp only [var]; linarith [hsol t ht x])
  exact hasDerivAt_intervalIntegral_zero_of_periodic_flux (T := T) hI hG ht hflux hpart fun x ↦ by
    simp only [Q, hper t x, (hper t).deriv x, (hper t).iteratedDeriv 2 x]

/-- Conservation of the first invariant `E₁` along `C³` `T`-periodic solutions of the
Camassa--Holm equation on a preconnected open time domain `I` (`main.tex:216, 317`). -/
theorem camassaHolmE1_conserved {I : Set ℝ} (hI : IsOpen I) (hI_conn : IsPreconnected I)
    {T : ℝ} {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsCamassaHolmSol I u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    camassaHolmE1 T (u t₁) = camassaHolmE1 T (u t₂) :=
  eq_on_of_isPreconnected_hasDerivAt_zero hI_conn
    (fun t ht ↦ hasDerivAt_camassaHolmE1_zero (t := t) hI hu hper hsol ht) t₁ ht₁ t₂ ht₂

/-- Time-derivative form of conservation of `E₂` for `C³` `T`-periodic solutions of the
Camassa--Holm equation on an open time domain `I` (`main.tex:317`). -/
theorem hasDerivAt_camassaHolmE2_zero {I : Set ℝ} (hI : IsOpen I) {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsCamassaHolmSol I u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ camassaHolmE2 T (u s)) 0 t := by
  simp_rw [camassaHolmE2_def]
  rw [isCamassaHolmSol_def] at hsol
  have hu1 : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Set.univ) := hu.of_le (by norm_num)
  have hud1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (I ×ˢ Set.univ) :=
    (contDiffOn_deriv_snd_of_contDiffOn (n := 2) hI hu).of_le (by norm_num)
  have hG : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 p.2 ^ 2 + deriv (u p.1) p.2 ^ 2)
      (I ×ˢ Set.univ) := (hu1.pow 2).add (hud1.pow 2)
  let u_t : ℝ → ℝ := fun y ↦ deriv (fun s ↦ u s y) t
  have hu_t_cd : ContDiff ℝ 2 u_t := contDiff_timeDeriv hI hu ht
  have hu_t_per : Periodic u_t T := fun y ↦ by
    change deriv (fun s ↦ u s (y + T)) t = deriv (fun s ↦ u s y) t
    rw [funext fun s ↦ hper s y]
  have hv : ContDiff ℝ 3 (u t) := contDiff_slice hu ht
  let Q : ℝ → ℝ := fun x ↦
    2 * u t x * deriv u_t x - 2 * u t x ^ 3 + 2 * u t x ^ 2 * iteratedDeriv 2 (u t) x
  let var : ℝ → ℝ := fun x ↦ 2 * u t x * u_t x + 2 * deriv (u t) x * deriv u_t x
  have hflux : ∀ x, HasDerivAt Q (var x) x := fun x ↦ by
    have hd0 := hasDerivAt_self_of_cd hv (by norm_num) x
    have hd2 := hasDerivAt_iteratedDeriv_two_of_cd hv le_rfl x
    have hdt1 := hasDerivAt_deriv_of_cd hu_t_cd le_rfl x
    have hcomm : iteratedDeriv 2 u_t x = deriv (fun s ↦ iteratedDeriv 2 (u s) x) t :=
      (hasDerivAt_iteratedDeriv_snd_of_contDiffOn (m := 2) hI hu ht x).deriv.symm
    refine ((((((hd0.const_mul 2).fun_mul hdt1).sub ((hd0.fun_pow 3).const_mul 2)).fun_add
      (((hd0.fun_pow 2).const_mul 2).fun_mul hd2)))).congr_deriv ?_
    simp only [var, u_t, hcomm, Nat.cast_ofNat]
    linear_combination 2 * u t x * (Eq.symm (hsol t ht x))
  have hpart : ∀ x, HasDerivAt (fun s ↦ u s x ^ 2 + deriv (u s) x ^ 2) (var x) t := fun x ↦
    (((hasDerivAt_fst_of_contDiffOn hI hu1 ht x).fun_pow 2).fun_add
      ((hasDerivAt_deriv_snd_of_contDiffOn hI (hu.of_le (by norm_num)) ht x).fun_pow 2)).congr_deriv
      (by simp only [var, u_t, Nat.cast_ofNat]; ring)
  have hz := hasDerivAt_intervalIntegral_zero_of_periodic_flux (T := T) hI hG ht hflux hpart
    fun x ↦ by simp only [Q, hper t x, hu_t_per.deriv x, (hper t).iteratedDeriv 2 x]
  exact (hz.const_mul (1 / 2)).congr_deriv (mul_zero _)

/-- Conservation of the second invariant `E₂` along `C³` `T`-periodic solutions of the
Camassa--Holm equation on a preconnected open time domain `I` (`main.tex:217, 317`). -/
theorem camassaHolmE2_conserved {I : Set ℝ} (hI : IsOpen I) (hI_conn : IsPreconnected I)
    {T : ℝ} {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsCamassaHolmSol I u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    camassaHolmE2 T (u t₁) = camassaHolmE2 T (u t₂) :=
  eq_on_of_isPreconnected_hasDerivAt_zero hI_conn
    (fun t ht ↦ hasDerivAt_camassaHolmE2_zero (t := t) hI hu hper hsol ht) t₁ ht₁ t₂ ht₂

/-- Time-derivative form of conservation of `E₃` for `C³` `T`-periodic solutions (`T ≠ 0`) of the
Camassa--Holm equation on an open time domain `I`, combining Eqs. (2.11), (2.12), and (2.13)
(`main.tex:318–356`). -/
theorem hasDerivAt_camassaHolmE3_zero {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : T ≠ 0)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsCamassaHolmSol I u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ camassaHolmE3 T (u s)) 0 t := by
  obtain ⟨hg_cd, hg_per, hg_eq, hevol⟩ := (camassaHolm_iff_nonlocal hI hT hu hper).mp hsol t ht
  have hv : ContDiff ℝ 3 (u t) := contDiff_slice hu ht
  have hut_cont : Continuous (fun x ↦ deriv (fun s ↦ u s x) t) :=
    (contDiff_timeDeriv hI hu ht).continuous
  obtain ⟨h0, hsplit⟩ :=
    camassaHolm_energy_split_eq1_7 (T := T) hut_cont hv (hg_cd.of_le (by norm_num)) hevol
  have hB0 := camassaHolm_termB_eq1_9 hv hg_cd (hper t) hg_per hg_eq
  have hA0 : (∫ x in (0 : ℝ)..T, deriv (fun s ↦ u s x) t *
      (3 * u t x ^ 2 + deriv (u t) x ^ 2 - 2 * deriv (fun y ↦ u t y * deriv (u t) y) x)) = 0 := by
    linarith [h0.trans hsplit]
  have hfun : (fun s ↦ camassaHolmE3 T (u s)) =
      fun s ↦ (1 / 2) * ∫ x in (0 : ℝ)..T, (u s x ^ 3 + u s x * deriv (u s) x ^ 2) := by
    ext s; rw [camassaHolmE3_def]; congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hfun]
  exact (((camassaHolm_termA_eq1_8 hI hu hper ht).congr_deriv hA0).const_mul (1 / 2)).congr_deriv
    (mul_zero _)

/-- Conservation of the third invariant `E₃` along `C³` `T`-periodic solutions (`T ≠ 0`) of the
Camassa--Holm equation on a preconnected open time domain `I` (`main.tex:218, 353–356`). -/
theorem camassaHolmE3_conserved {I : Set ℝ} (hI : IsOpen I) (hI_conn : IsPreconnected I)
    {T : ℝ} (hT : T ≠ 0) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsCamassaHolmSol I u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    camassaHolmE3 T (u t₁) = camassaHolmE3 T (u t₂) :=
  eq_on_of_isPreconnected_hasDerivAt_zero hI_conn
    (fun t ht ↦ hasDerivAt_camassaHolmE3_zero (t := t) hI hT hu hper hsol ht) t₁ ht₁ t₂ ht₂

/-! ### Section 4: Smooth non-constant periodic traveling-wave solution witness -/

private lemma hasDerivAt_exp_const_mul_zero (a : ℝ) :
    HasDerivAt (fun q : ℝ ↦ Real.exp (a * q)) a 0 :=
  (((hasDerivAt_id (0 : ℝ)).const_mul a).exp).congr_deriv (by simp)

/-- Existence of a genuine smooth non-constant `T`-periodic global solution (`T > 0`) to the
Camassa--Holm equation Eq. (1.3) (`main.tex:211`). -/
theorem exists_nontrivial_periodic_camassaHolmSol :
    ∃ T > 0, ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧ (∀ t, Periodic (u t) T) ∧
        IsCamassaHolmSol Set.univ u ∧ ∃ x₁ x₂, u 0 x₁ ≠ u 0 x₂ := by
  let G : ℝ × ℝ → ℝ := fun p ↦
    -(3 / 2) * p.2 ^ 2 + (5 / 2) * Real.exp ((-2) * p.1) - 4 * Real.exp ((-1) * p.1) + 3 / 2
  have hGderiv : HasDerivAt (fun q ↦ G (q, 0)) (-1) 0 := by
    rw [show (fun q ↦ G (q, 0)) =
        fun q ↦ (5 / 2) * Real.exp ((-2) * q) - 4 * Real.exp ((-1) * q) + 3 / 2 from
      funext fun q ↦ by simp [G]]
    exact ((((hasDerivAt_exp_const_mul_zero (-2)).const_mul (5 / 2)).sub
      ((hasDerivAt_exp_const_mul_zero (-1)).const_mul 4)).add_const (3 / 2)).congr_deriv
      (by norm_num)
  obtain ⟨T, hT, q, hq_top, hq_per, hq_ode, -, y₁, y₂, hq_ne⟩ :=
    exists_periodic_secondOrderEvenODE (by fun_prop) (by simp [G]; norm_num)
      (fun q ψ ↦ by simp [G]) hGderiv zero_lt_one
  have hq : ContDiff ℝ ∞ q := hq_top.of_le le_top
  let z : ℝ → ℝ := fun τ ↦ Real.exp (q τ)
  let w : ℝ → ℝ := fun τ ↦ 2 - z τ
  have hz_cd : ContDiff ℝ ∞ z := hq.exp
  have hw_cd : ContDiff ℝ ∞ w := contDiff_const.sub hz_cd
  have hd_z : ∀ τ, HasDerivAt z (z τ * deriv q τ) τ :=
    fun τ ↦ (hasDerivAt_self_of_cd hq (by norm_num) τ).exp
  have hdz1 : ∀ y, deriv z y = z y * deriv q y := fun y ↦ (hd_z y).deriv
  have hdz2 : ∀ y, iteratedDeriv 2 z y = z y * (iteratedDeriv 2 q y + deriv q y ^ 2) := fun y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hdz1]
    exact (((hd_z y).fun_mul (hasDerivAt_deriv_of_cd hq (by norm_num) y)).congr_deriv
      (by ring)).deriv
  have hdw1 : ∀ y, deriv w y = -deriv z y := fun y ↦
    (((hasDerivAt_const y (2 : ℝ)).sub (hasDerivAt_self_of_cd hz_cd (by norm_num) y)).congr_deriv
      (zero_sub _)).deriv
  have hdw2 : ∀ y, iteratedDeriv 2 w y = -iteratedDeriv 2 z y := fun y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hdw1]
    exact (hasDerivAt_deriv_of_cd hz_cd (by norm_num) y).neg.deriv
  have hw_int : ∀ y, (w y - 2) * iteratedDeriv 2 w y + (1 / 2) * deriv w y ^ 2 -
      (3 / 2) * w y ^ 2 + 2 * w y = 1 / 2 := fun y ↦ by
    set e : ℝ := Real.exp (q y)
    set em : ℝ := Real.exp (-q y)
    have hem : e * em = 1 := by simp only [e, em, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hem2 : Real.exp ((-2) * q y) = em ^ 2 := by
      simp only [em, sq, ← Real.exp_add]; congr 1; ring
    have hode := hq_ode y
    simp only [G, hem2, neg_one_mul] at hode
    rw [hdw1 y, hdw2 y, hdz1 y, hdz2 y, hode]
    dsimp only [w, z]
    linear_combination ((5 / 2) * (e * em + 1) - 4 * e) * hem
  have hw_ode3 : ∀ y, (w y - 2) * iteratedDeriv 3 w y + 2 * deriv w y * iteratedDeriv 2 w y -
      3 * w y * deriv w y + 2 * deriv w y = 0 := fun y ↦ by
    have hd0 := hasDerivAt_self_of_cd hw_cd (by norm_num) y
    have hd1 := hasDerivAt_deriv_of_cd hw_cd (by norm_num) y
    have hd2 := hasDerivAt_iteratedDeriv_two_of_cd hw_cd (by norm_num) y
    have hd_lhs : HasDerivAt
        (fun r ↦ (w r - 2) * iteratedDeriv 2 w r + (1 / 2) * deriv w r ^ 2 -
          (3 / 2) * w r ^ 2 + 2 * w r)
        ((w y - 2) * iteratedDeriv 3 w y + 2 * deriv w y * iteratedDeriv 2 w y -
          3 * w y * deriv w y + 2 * deriv w y) y :=
      ((((((hd0.sub_const 2).fun_mul hd2).fun_add
        ((hd1.fun_pow 2).const_mul (1 / 2))).sub ((hd0.fun_pow 2).const_mul (3 / 2))).fun_add
        (hd0.const_mul 2))).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    have hd_const : HasDerivAt (fun _ : ℝ ↦ (1 / 2 : ℝ)) 0 y := hasDerivAt_const y (1 / 2)
    rw [← funext hw_int] at hd_const
    exact hd_lhs.unique hd_const
  let u : ℝ → ℝ → ℝ := fun t x ↦ w (x - 2 * t)
  have hd1 : ∀ s x, deriv (u s) x = deriv w (x - 2 * s) := fun s x ↦ by
    simpa only [u] using deriv_comp_sub_const w (2 * s) x
  have hd2 : ∀ s x, iteratedDeriv 2 (u s) x = iteratedDeriv 2 w (x - 2 * s) := fun s x ↦ by
    simpa only [u] using congr_fun (iteratedDeriv_comp_sub_const 2 w (2 * s)) x
  have hd3 : ∀ s x, iteratedDeriv 3 (u s) x = iteratedDeriv 3 w (x - 2 * s) := fun s x ↦ by
    simpa only [u] using congr_fun (iteratedDeriv_comp_sub_const 3 w (2 * s)) x
  refine ⟨T, hT, u, hw_cd.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst)),
    fun t x ↦ ?_, (isCamassaHolmSol_def Set.univ u).mpr fun t _ x ↦ ?_, y₁, y₂, ?_⟩
  · simp only [u, w, z]
    rw [show x + T - 2 * t = (x - 2 * t) + T by ring, hq_per (x - 2 * t)]
  · have hin_t : HasDerivAt (fun s : ℝ ↦ x - 2 * s) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub x
    have hdt0 : deriv (fun s ↦ u s x) t = -2 * deriv w (x - 2 * t) := by
      have hc := ((hasDerivAt_self_of_cd hw_cd (by norm_num) (x - 2 * t)).comp t hin_t).congr_deriv
        (show deriv w (x - 2 * t) * -2 = -2 * deriv w (x - 2 * t) by ring)
      exact hc.deriv
    have hdt2 : deriv (fun s ↦ iteratedDeriv 2 (u s) x) t =
        -2 * iteratedDeriv 3 w (x - 2 * t) := by
      rw [funext fun s ↦ hd2 s x]
      have hc := ((hasDerivAt_iteratedDeriv_two_of_cd hw_cd (by norm_num)
        (x - 2 * t)).comp t hin_t).congr_deriv
        (show iteratedDeriv 3 w (x - 2 * t) * -2 = -2 * iteratedDeriv 3 w (x - 2 * t) by ring)
      exact hc.deriv
    rw [hdt0, hdt2, hd1 t x, hd2 t x, hd3 t x]
    have h3 := hw_ode3 (x - 2 * t)
    dsimp only [u]
    linarith
  · intro heq
    simp only [u, w, z, mul_zero, sub_zero] at heq
    exact hq_ne (Real.exp_injective (by linarith))

end Papers.arxiv_2301_00990

end
