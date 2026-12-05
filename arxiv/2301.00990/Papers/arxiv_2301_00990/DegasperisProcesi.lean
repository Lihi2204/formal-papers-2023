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
# Periodic Invariants of the Degasperis--Procesi Equation (`arXiv:2301.00990v1`)

This module formalizes Section 2.3 of `arXiv:2301.00990v1`, proving conservation of the periodic
invariants `H₁, H₂, H₃` of the Degasperis--Procesi equation
`u_t - u_{xxt} + 4 u u_x = 3 u_x u_{xx} + u u_{xxx}` (`\eqref{eq1.4}`) via the energy method and
the skew-adjoint operator `∂ₓ (1 - ∂ₓ²)⁻¹`, together with a smooth non-constant periodic
traveling-wave solution witness.

## Main declarations

* `Papers.arxiv_2301_00990.dpPotential`,
  `Papers.arxiv_2301_00990.four_mul_dpPotential_sub_iteratedDeriv_two`,
  `Papers.arxiv_2301_00990.eq_dpPotential_of_eq`: canonical periodic potential solving
  `4 v - v_{xx} = u` (`main.tex:232`).
* `Papers.arxiv_2301_00990.degasperisProcesiH1`,
  `Papers.arxiv_2301_00990.degasperisProcesiH2Aux`,
  `Papers.arxiv_2301_00990.degasperisProcesiH2`,
  `Papers.arxiv_2301_00990.degasperisProcesiH3`: periodic invariants `H₁, H₂, H₃`
  (`main.tex:228–232`).
* `Papers.arxiv_2301_00990.degasperisProcesi_energy_split_eq1_12`,
  `Papers.arxiv_2301_00990.degasperisProcesi_H2_quadratic_eq`,
  `Papers.arxiv_2301_00990.degasperisProcesi_termC_eq1_13`,
  `Papers.arxiv_2301_00990.degasperisProcesi_termD_eq1_14`: energy-method decomposition
  `\eqref{eq1.12}` and identities `\eqref{eq1.13}` and `\eqref{eq1.14}` (`main.tex:371–393`).
* `Papers.arxiv_2301_00990.hasDerivAt_degasperisProcesiH1_zero`,
  `Papers.arxiv_2301_00990.degasperisProcesiH1_conserved`,
  `Papers.arxiv_2301_00990.hasDerivAt_degasperisProcesiH2Aux_zero`,
  `Papers.arxiv_2301_00990.degasperisProcesiH2Aux_conserved`,
  `Papers.arxiv_2301_00990.hasDerivAt_degasperisProcesiH2_zero`,
  `Papers.arxiv_2301_00990.degasperisProcesiH2_conserved`,
  `Papers.arxiv_2301_00990.hasDerivAt_degasperisProcesiH3_zero`,
  `Papers.arxiv_2301_00990.degasperisProcesiH3_conserved`: conservation of `H₁, H₂, H₃`.
* `Papers.arxiv_2301_00990.exists_nontrivial_periodic_degasperisProcesiSol`: smooth non-constant
  periodic global solution witness for `\eqref{eq1.4}`.

## Source correspondence

* Section 1 (`main.tex`, lines 221--233): `\eqref{eq1.4}` and
  invariants `H₁, H₂, H₃`.
* Section 2.3 (`main.tex`, lines 362--422): conservation of
  `H₁, H₂, H₃` and identities `\eqref{eq1.10}`--`\eqref{eq1.14}`.

## Formalization Notes

None.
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

/-! ### Section 1: Degasperis--Procesi potential `v` and invariants `H₁, H₂, H₃` -/

/-- Canonical periodic potential `v = (4 - ∂ₓ²)⁻¹ w = (1 / 4) (1 - (1 / 4) ∂ₓ²)⁻¹ w` appearing in
the second Degasperis--Procesi invariant `H₂` (`main.tex:229, 232`). -/
def dpPotential (T : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ := (1 / 4) * periodicHelmholtzInv (1 / 4) T w x

/-- Definitional unfolding of `dpPotential`. -/
theorem dpPotential_def (T : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    dpPotential T w x = (1 / 4) * periodicHelmholtzInv (1 / 4) T w x := by rw [dpPotential]

/-- For `T ≠ 0` and any continuous `T`-periodic profile `w`, `v = dpPotential T w` solves
`4 v - v_{xx} = w` (`main.tex:232`). -/
theorem four_mul_dpPotential_sub_iteratedDeriv_two {T : ℝ} (hT : T ≠ 0) {w : ℝ → ℝ}
    (hw : Continuous w) (hper : Periodic w T) (x : ℝ) :
    4 * dpPotential T w x - iteratedDeriv 2 (dpPotential T w) x = w x := by
  have hit2 : iteratedDeriv 2 (dpPotential T w) x =
      (1 / 4) * iteratedDeriv 2 (periodicHelmholtzInv (1 / 4) T w) x := by
    rw [funext (dpPotential_def T w)]
    exact iteratedDeriv_const_mul_field (1 / 4) (periodicHelmholtzInv (1 / 4) T w)
  rw [dpPotential_def, hit2]
  linarith [helmholtz_periodicHelmholtzInv (by norm_num : (0 : ℝ) < 1 / 4) hT hw hper x]

/-- Uniqueness of the `T`-periodic potential (`T ≠ 0`): any `C²` `T`-periodic solution `v` of
`4 v - v_{xx} = w` equals `dpPotential T w` (`main.tex:232`). -/
theorem eq_dpPotential_of_eq {T : ℝ} (hT : T ≠ 0) {v w : ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) (hper : Periodic v T)
    (heq : ∀ x, 4 * v x - iteratedDeriv 2 v x = w x) :
    v = dpPotential T w := by
  let g : ℝ → ℝ := fun y ↦ 4 * v y
  have hg_inv : g = periodicHelmholtzInv (1 / 4) T w := by
    refine eq_periodicHelmholtzInv_of_eq (by norm_num : (0 : ℝ) < 1 / 4) hT
      (contDiff_const.mul hv) (fun y ↦ by simp only [g, hper y]) fun x ↦ ?_
    have hit2 : iteratedDeriv 2 g x = 4 * iteratedDeriv 2 v x := iteratedDeriv_const_mul_field 4 v
    dsimp only [g]; linarith [hit2, heq x]
  ext x; rw [dpPotential_def, ← congr_fun hg_inv x]; dsimp only [g]; ring

/-- First periodic invariant `H₁ = ∫_0^T (w - w_{xx}) dx` of the Degasperis--Procesi equation
(`main.tex:228`). -/
def degasperisProcesiH1 (T : ℝ) (w : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..T, (w x - iteratedDeriv 2 w x)

/-- Definitional unfolding of `degasperisProcesiH1`. -/
theorem degasperisProcesiH1_def (T : ℝ) (w : ℝ → ℝ) :
    degasperisProcesiH1 T w = ∫ x in (0 : ℝ)..T, (w x - iteratedDeriv 2 w x) := by
  rw [degasperisProcesiH1]

/-- Two-argument form `∫_0^T (w - w_{xx}) v dx` of the second Degasperis--Procesi invariant
for a profile `w` paired with a potential `v` (`main.tex:229, 232`). -/
def degasperisProcesiH2Aux (T : ℝ) (w v : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..T, (w x - iteratedDeriv 2 w x) * v x

/-- Definitional unfolding of `degasperisProcesiH2Aux`. -/
theorem degasperisProcesiH2Aux_def (T : ℝ) (w v : ℝ → ℝ) :
    degasperisProcesiH2Aux T w v = ∫ x in (0 : ℝ)..T, (w x - iteratedDeriv 2 w x) * v x := by
  rw [degasperisProcesiH2Aux]

/-- Second periodic invariant `H₂ = ∫_0^T (w - w_{xx}) v dx` of the Degasperis--Procesi equation,
evaluated at the canonical periodic potential `v = dpPotential T w` (`main.tex:229, 232`). -/
def degasperisProcesiH2 (T : ℝ) (w : ℝ → ℝ) : ℝ := degasperisProcesiH2Aux T w (dpPotential T w)

/-- Definitional unfolding of `degasperisProcesiH2`. -/
theorem degasperisProcesiH2_def (T : ℝ) (w : ℝ → ℝ) :
    degasperisProcesiH2 T w = degasperisProcesiH2Aux T w (dpPotential T w) := by
  rw [degasperisProcesiH2]

/-- Third periodic invariant `H₃ = ∫_0^T w^3 dx` of the Degasperis--Procesi equation
(`main.tex:230`). -/
def degasperisProcesiH3 (T : ℝ) (w : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..T, w x ^ 3

/-- Definitional unfolding of `degasperisProcesiH3`. -/
theorem degasperisProcesiH3_def (T : ℝ) (w : ℝ → ℝ) :
    degasperisProcesiH3 T w = ∫ x in (0 : ℝ)..T, w x ^ 3 := by rw [degasperisProcesiH3]

/-! ### Section 2: Energy-method identities `\eqref{eq1.12}`, `\eqref{eq1.13}`, `\eqref{eq1.14}` -/

/-- Energy-method pairing split `\eqref{eq1.12}` (`main.tex:371–375`): multiplying
`u_t + u u_x + g_x = 0` by `2 u - 6 v` and integrating over `[0, T]` splits into `C + D = 0`. -/
theorem degasperisProcesi_energy_split_eq1_12 {T : ℝ} {u_t w v g : ℝ → ℝ}
    (hut : Continuous u_t) (hw : ContDiff ℝ 1 w) (hv : Continuous v) (hg : ContDiff ℝ 1 g)
    (hevol : ∀ x, u_t x + w x * deriv w x + deriv g x = 0) :
    0 = (∫ x in (0 : ℝ)..T, (u_t x + w x * deriv w x + deriv g x) * (2 * w x - 6 * v x)) ∧
      (∫ x in (0 : ℝ)..T, (u_t x + w x * deriv w x + deriv g x) * (2 * w x - 6 * v x)) =
        (∫ x in (0 : ℝ)..T, u_t x * (2 * w x - 6 * v x)) +
        ((∫ x in (0 : ℝ)..T, w x * deriv w x * (2 * w x - 6 * v x)) +
          ∫ x in (0 : ℝ)..T, deriv g x * (2 * w x - 6 * v x)) := by
  have hwc : Continuous w := hw.continuous
  have hwd : Continuous (deriv w) := continuous_deriv_of_cd hw le_rfl
  have hgd : Continuous (deriv g) := continuous_deriv_of_cd hg le_rfl
  let M : ℝ → ℝ := fun x ↦ 2 * w x - 6 * v x
  have hM : Continuous M := by dsimp only [M]; fun_prop
  refine ⟨?_, ?_⟩
  · have hz : (fun x ↦ (u_t x + w x * deriv w x + deriv g x) * M x) = fun _ ↦ 0 :=
      funext fun x ↦ by rw [hevol x, zero_mul]
    simp [M, hz]
  · have i1 : IntervalIntegrable (fun x ↦ u_t x * M x) volume 0 T :=
      (hut.mul hM).intervalIntegrable 0 T
    have i2 : IntervalIntegrable (fun x ↦ w x * deriv w x * M x) volume 0 T :=
      ((hwc.mul hwd).mul hM).intervalIntegrable 0 T
    have i3 : IntervalIntegrable (fun x ↦ deriv g x * M x) volume 0 T :=
      (hgd.mul hM).intervalIntegrable 0 T
    rw [← intervalIntegral.integral_add i2 i3, ← intervalIntegral.integral_add i1 (i2.add i3)]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [M]; ring

/-- Quadratic-form identity in `\eqref{eq1.13}` (`main.tex:379–381`): for `C²` `T`-periodic
functions `w, v` satisfying `4 v - v_{xx} = w`, `∫_0^T (w - w_{xx}) v dx` equals
`∫_0^T (w^2 - 12 v^2 - 3 v_x^2) dx`. -/
theorem degasperisProcesi_H2_quadratic_eq {T : ℝ} {w v : ℝ → ℝ}
    (hw : ContDiff ℝ 2 w) (hv : ContDiff ℝ 2 v)
    (hperw : Periodic w T) (hperv : Periodic v T)
    (hv_eq : ∀ x, 4 * v x - iteratedDeriv 2 v x = w x) :
    ∫ x in (0 : ℝ)..T, (w x - iteratedDeriv 2 w x) * v x =
      ∫ x in (0 : ℝ)..T, (w x ^ 2 - 12 * v x ^ 2 - 3 * deriv v x ^ 2) := by
  have hw0 : Continuous w := hw.continuous
  have hv0 : Continuous v := hv.continuous
  have hw2 : Continuous (iteratedDeriv 2 w) := hw.continuous_iteratedDeriv 2 le_rfl
  have hv1 : Continuous (deriv v) := continuous_deriv_of_cd hv (by norm_num)
  have hv2 : Continuous (iteratedDeriv 2 v) := hv.continuous_iteratedDeriv 2 le_rfl
  calc
    (∫ x in (0 : ℝ)..T, (w x - iteratedDeriv 2 w x) * v x)
      = ∫ x in (0 : ℝ)..T, w x * (v x - iteratedDeriv 2 v x) := by
        refine intervalIntegral_eq_of_sub_hasDerivAt_periodic (by fun_prop) (by fun_prop)
          (F := fun x ↦ w x * deriv v x - deriv w x * v x) (fun x ↦ ?_)
          (fun x ↦ by simp only [hperw x, hperv.deriv x, hperw.deriv x, hperv x])
        exact (((hasDerivAt_self_of_cd hw (by norm_num) x).fun_mul
          (hasDerivAt_deriv_of_cd hv le_rfl x)).sub
          ((hasDerivAt_deriv_of_cd hw le_rfl x).fun_mul
            (hasDerivAt_self_of_cd hv (by norm_num) x))).congr_deriv (by ring)
    _ = ∫ x in (0 : ℝ)..T, (w x ^ 2 - 3 * (4 * v x - iteratedDeriv 2 v x) * v x) :=
        intervalIntegral.integral_congr fun x _ ↦ by rw [← hv_eq x]; ring
    _ = ∫ x in (0 : ℝ)..T, (w x ^ 2 - 12 * v x ^ 2 - 3 * deriv v x ^ 2) := by
        refine intervalIntegral_eq_of_sub_hasDerivAt_periodic (by fun_prop) (by fun_prop)
          (F := fun x ↦ 3 * v x * deriv v x) (fun x ↦ ?_)
          (fun x ↦ by simp only [hperv x, hperv.deriv x])
        exact ((((hasDerivAt_self_of_cd hv (by norm_num) x).const_mul 3).fun_mul
          (hasDerivAt_deriv_of_cd hv le_rfl x))).congr_deriv (by ring)

/-- Energy-method identity `\eqref{eq1.13}` (`main.tex:378–381`): for `C³` `T`-periodic families
`u, v` on an open time domain `I` satisfying `4 v - v_{xx} = u` on `I`, the time derivative of
`degasperisProcesiH2Aux T (u s) (v s)` at `t ∈ I` equals `C = ∫_0^T u_t (2 u - 6 v) dx`. -/
theorem degasperisProcesi_termC_eq1_13 {I : Set ℝ} (hI : IsOpen I) {T : ℝ}
    {u v : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hv : ContDiffOn ℝ 3 (Function.uncurry v) (I ×ˢ Set.univ))
    (hperu : ∀ t, Periodic (u t) T) (hperv : ∀ t, Periodic (v t) T)
    (hv_eq : ∀ t ∈ I, ∀ x, 4 * v t x - iteratedDeriv 2 (v t) x = u t x)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ degasperisProcesiH2Aux T (u s) (v s))
      (∫ x in (0 : ℝ)..T, deriv (fun s ↦ u s x) t * (2 * u t x - 6 * v t x)) t := by
  let G : ℝ × ℝ → ℝ := fun p ↦ u p.1 p.2 ^ 2 - 12 * v p.1 p.2 ^ 2 - 3 * deriv (v p.1) p.2 ^ 2
  have hu1 : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Set.univ) := hu.of_le (by norm_num)
  have hv1 : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ Set.univ) := hv.of_le (by norm_num)
  have hvd1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ deriv (v p.1) p.2) (I ×ˢ Set.univ) :=
    (contDiffOn_deriv_snd_of_contDiffOn (n := 2) hI hv).of_le (by norm_num)
  have hG : ContDiffOn ℝ 1 G (I ×ˢ Set.univ) :=
    ((hu1.pow 2).sub (contDiffOn_const.mul (hv1.pow 2))).sub (contDiffOn_const.mul (hvd1.pow 2))
  let u_t : ℝ → ℝ := fun y ↦ deriv (fun s ↦ u s y) t
  let v_t : ℝ → ℝ := fun y ↦ deriv (fun s ↦ v s y) t
  have hu_t_cd : ContDiff ℝ 2 u_t := contDiff_timeDeriv hI hu ht
  have hv_t_cd : ContDiff ℝ 2 v_t := contDiff_timeDeriv hI hv ht
  have hu_t_cont : Continuous (fun y ↦ deriv (fun s ↦ u s y) t) := hu_t_cd.continuous
  have hv_t_cont : Continuous v_t := hv_t_cd.continuous
  have hv_t_per : Periodic v_t T := fun y ↦ by
    change deriv (fun s ↦ v s (y + T)) t = deriv (fun s ↦ v s y) t
    rw [funext fun s ↦ hperv s y]
  have hvt_eq : ∀ x, 4 * v_t x - iteratedDeriv 2 v_t x = u_t x := fun x ↦ by
    have hd_lhs := ((hasDerivAt_fst_of_contDiffOn hI hv1 ht x).const_mul 4).sub
      (hasDerivAt_iteratedDeriv_snd_of_contDiffOn (m := 2) hI hv ht x)
    have hev : (fun s ↦ 4 * v s x - iteratedDeriv 2 (v s) x) =ᶠ[𝓝 t] fun s ↦ u s x :=
      eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ hv_eq s hs x
    exact (hd_lhs.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_fst_of_contDiffOn hI hu1 ht x)
  let G_t : ℝ → ℝ := fun x ↦
    2 * u t x * u_t x - 24 * v t x * v_t x - 6 * deriv (v t) x * deriv v_t x
  have hd_quad : HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..T, G (s, x)) (∫ x in (0 : ℝ)..T, G_t x) t :=
    hasDerivAt_intervalIntegral_of_contDiffOn_prod hI hG ht fun x ↦
      ((((hasDerivAt_fst_of_contDiffOn hI hu1 ht x).fun_pow 2).sub
        (((hasDerivAt_fst_of_contDiffOn hI hv1 ht x).fun_pow 2).const_mul 12)).sub
        (((hasDerivAt_deriv_snd_of_contDiffOn hI (hv.of_le (by norm_num)) ht x).fun_pow 2).const_mul
          3)).congr_deriv (by simp only [G_t, u_t, v_t, Nat.cast_ofNat]; ring)
  have hut_s : ContDiff ℝ 3 (u t) := contDiff_slice hu ht
  have hvt_s : ContDiff ℝ 3 (v t) := contDiff_slice hv ht
  have hut_c : Continuous (u t) := hut_s.continuous
  have hvt_c : Continuous (v t) := hvt_s.continuous
  have hdv1 : Continuous (deriv (v t)) := continuous_deriv_of_cd hvt_s (by norm_num)
  have hdvt1 : Continuous (deriv v_t) := continuous_deriv_of_cd hv_t_cd (by norm_num)
  have hint_eq : (∫ x in (0 : ℝ)..T, G_t x) =
      ∫ x in (0 : ℝ)..T, u_t x * (2 * u t x - 6 * v t x) := by
    refine intervalIntegral_eq_of_sub_hasDerivAt_periodic (by dsimp only [G_t, u_t]; fun_prop)
      (by dsimp only [u_t]; fun_prop) (F := fun x ↦ -6 * v t x * deriv v_t x) (fun x ↦ ?_)
      (fun x ↦ by simp only [hperv t x, hv_t_per.deriv x])
    refine ((((hasDerivAt_self_of_cd hvt_s (by norm_num) x).const_mul (-6)).fun_mul
      (hasDerivAt_deriv_of_cd hv_t_cd le_rfl x))).congr_deriv ?_
    dsimp only [G_t]
    rw [← hvt_eq x]
    ring
  have hev_H2 : (fun s ↦ degasperisProcesiH2Aux T (u s) (v s)) =ᶠ[𝓝 t]
      fun s ↦ ∫ x in (0 : ℝ)..T, G (s, x) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    rw [degasperisProcesiH2Aux_def]
    exact degasperisProcesi_H2_quadratic_eq ((contDiff_slice hu hs).of_le (by norm_num))
      ((contDiff_slice hv hs).of_le (by norm_num)) (hperu s) (hperv s) (hv_eq s hs)
  exact (hd_quad.congr_deriv hint_eq).congr_of_eventuallyEq hev_H2

/-- Energy-method identity `\eqref{eq1.14}` (`main.tex:384–393`): for `C³` `T`-periodic functions
`w, v, g` satisfying `4 v - v_{xx} = w` and `g - g_{xx} = (3 / 2) w^2`, the integral
`D = ∫_0^T (w w_x + g_x) (2 w - 6 v) dx` vanishes. -/
theorem degasperisProcesi_termD_eq1_14 {T : ℝ} {w v g : ℝ → ℝ}
    (hw : ContDiff ℝ 3 w) (hv : ContDiff ℝ 3 v) (hg : ContDiff ℝ 3 g)
    (hperw : Periodic w T) (hperv : Periodic v T) (hperg : Periodic g T)
    (hv_eq : ∀ x, 4 * v x - iteratedDeriv 2 v x = w x)
    (hg_eq : ∀ x, g x - iteratedDeriv 2 g x = (3 / 2) * w x ^ 2) :
    ∫ x in (0 : ℝ)..T, (w x * deriv w x + deriv g x) * (2 * w x - 6 * v x) = 0 := by
  have hwc : Continuous w := hw.continuous
  have hvc : Continuous v := hv.continuous
  have hgc : Continuous g := hg.continuous
  have hdw : Continuous (deriv w) := continuous_deriv_of_cd hw (by norm_num)
  have hdv : Continuous (deriv v) := continuous_deriv_of_cd hv (by norm_num)
  have hdv2 : Continuous (iteratedDeriv 2 v) := hv.continuous_iteratedDeriv 2 (by norm_num)
  have hdg : Continuous (deriv g) := continuous_deriv_of_cd hg (by norm_num)
  have hdg2 : Continuous (iteratedDeriv 2 g) := hg.continuous_iteratedDeriv 2 (by norm_num)
  calc
    (∫ x in (0 : ℝ)..T, (w x * deriv w x + deriv g x) * (2 * w x - 6 * v x))
      = ∫ x in (0 : ℝ)..T, (-6 * w x * deriv w x * v x + deriv g x * (2 * w x - 6 * v x)) := by
        refine intervalIntegral_eq_of_sub_hasDerivAt_periodic (by fun_prop) (by fun_prop)
          (F := fun x ↦ (2 / 3) * w x ^ 3) (fun x ↦ ?_) (fun x ↦ by simp only [hperw x])
        exact (((hasDerivAt_self_of_cd hw (by norm_num) x).fun_pow 3).const_mul (2 / 3)).congr_deriv
          (by simp only [Nat.cast_ofNat]; ring)
    _ = ∫ x in (0 : ℝ)..T, (3 * w x ^ 2 * deriv v x + deriv g x * (2 * w x - 6 * v x)) := by
        refine intervalIntegral_eq_of_sub_hasDerivAt_periodic (by fun_prop) (by fun_prop)
          (F := fun x ↦ -3 * w x ^ 2 * v x) (fun x ↦ ?_) (fun x ↦ by simp only [hperw x, hperv x])
        exact ((((hasDerivAt_self_of_cd hw (by norm_num) x).fun_pow 2).const_mul (-3)).fun_mul
          (hasDerivAt_self_of_cd hv (by norm_num) x)).congr_deriv
          (by simp only [Nat.cast_ofNat]; ring)
    _ = ∫ x in (0 : ℝ)..T, (2 * (g x - iteratedDeriv 2 g x) * deriv v x +
          deriv g x * (2 * v x - 2 * iteratedDeriv 2 v x)) :=
        intervalIntegral.integral_congr fun x _ ↦ by
          linarith [congrArg (· * (2 * deriv v x)) (hg_eq x),
            congrArg (fun z ↦ 2 * deriv g x * z) (hv_eq x)]
    _ = 0 := by
        refine intervalIntegral_eq_zero_of_hasDerivAt_periodic
          (F := fun x ↦ 2 * g x * v x - 2 * deriv g x * deriv v x) (fun x ↦ ?_) (by fun_prop)
          (fun x ↦ by simp only [hperg x, hperv x, hperg.deriv x, hperv.deriv x])
        exact ((((hasDerivAt_self_of_cd hg (by norm_num) x).const_mul 2).fun_mul
          (hasDerivAt_self_of_cd hv (by norm_num) x)).sub
          (((hasDerivAt_deriv_of_cd hg (by norm_num) x).const_mul 2).fun_mul
            (hasDerivAt_deriv_of_cd hv (by norm_num) x))).congr_deriv (by ring)

/-! ### Section 3: Conservation of `H₁, H₂, H₃` along periodic solutions -/

/-- Time-derivative form of conservation of `H₁` for `C³` `T`-periodic solutions of the
Degasperis--Procesi equation on an open time domain `I` (`main.tex:364`). -/
theorem hasDerivAt_degasperisProcesiH1_zero {I : Set ℝ} (hI : IsOpen I) {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsDegasperisProcesiSol I u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ degasperisProcesiH1 T (u s)) 0 t := by
  simp_rw [degasperisProcesiH1_def]
  rw [isDegasperisProcesiSol_def] at hsol
  have hu1 : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Set.univ) := hu.of_le (by norm_num)
  have hG : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 p.2 - iteratedDeriv 2 (u p.1) p.2)
      (I ×ˢ Set.univ) :=
    hu1.sub (contDiffOn_iteratedDeriv_snd_of_contDiffOn (n := 1) (m := 2) hI hu)
  have hv : ContDiff ℝ 3 (u t) := contDiff_slice hu ht
  let Q : ℝ → ℝ := fun x ↦
    -2 * u t x ^ 2 + deriv (u t) x ^ 2 + u t x * iteratedDeriv 2 (u t) x
  let var : ℝ → ℝ := fun x ↦
    -4 * u t x * deriv (u t) x + 3 * deriv (u t) x * iteratedDeriv 2 (u t) x +
      u t x * iteratedDeriv 3 (u t) x
  have hflux : ∀ x, HasDerivAt Q (var x) x := fun x ↦
    (((((hasDerivAt_self_of_cd hv (by norm_num) x).fun_pow 2).const_mul (-2)).fun_add
      ((hasDerivAt_deriv_of_cd hv (by norm_num) x).fun_pow 2)).fun_add
      ((hasDerivAt_self_of_cd hv (by norm_num) x).fun_mul
        (hasDerivAt_iteratedDeriv_two_of_cd hv le_rfl x))).congr_deriv
      (by simp only [var, Nat.cast_ofNat]; ring)
  have hpart : ∀ x, HasDerivAt (fun s ↦ u s x - iteratedDeriv 2 (u s) x) (var x) t := fun x ↦
    ((hasDerivAt_fst_of_contDiffOn hI hu1 ht x).sub
      ((hasDerivAt_iteratedDeriv_snd_of_contDiffOn (m := 2) hI hu ht x)
        |>.differentiableAt.hasDerivAt)).congr_deriv (by dsimp only [var]; linarith [hsol t ht x])
  exact hasDerivAt_intervalIntegral_zero_of_periodic_flux (T := T) hI hG ht hflux hpart fun x ↦ by
    simp only [Q, hper t x, (hper t).deriv x, (hper t).iteratedDeriv 2 x]

/-- Conservation of the first invariant `H₁` along `C³` `T`-periodic solutions of the
Degasperis--Procesi equation on a preconnected open time domain `I` (`main.tex:228, 364`). -/
theorem degasperisProcesiH1_conserved {I : Set ℝ} (hI : IsOpen I) (hI_conn : IsPreconnected I)
    {T : ℝ} {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsDegasperisProcesiSol I u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    degasperisProcesiH1 T (u t₁) = degasperisProcesiH1 T (u t₂) :=
  eq_on_of_isPreconnected_hasDerivAt_zero hI_conn
    (fun t ht ↦ hasDerivAt_degasperisProcesiH1_zero (t := t) hI hu hper hsol ht) t₁ ht₁ t₂ ht₂

/-- Time-derivative form of conservation of `degasperisProcesiH2Aux` for any `C³` `T`-periodic
potential family `v` solving `4 v - v_{xx} = u` along a `C³` `T`-periodic (`T ≠ 0`) solution `u` of
the Degasperis--Procesi equation (`main.tex:370–398`). -/
theorem hasDerivAt_degasperisProcesiH2Aux_zero {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : T ≠ 0)
    {u v : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hv : ContDiffOn ℝ 3 (Function.uncurry v) (I ×ˢ Set.univ))
    (hperu : ∀ t, Periodic (u t) T) (hperv : ∀ t, Periodic (v t) T)
    (hv_eq : ∀ t ∈ I, ∀ x, 4 * v t x - iteratedDeriv 2 (v t) x = u t x)
    (hsol : IsDegasperisProcesiSol I u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ degasperisProcesiH2Aux T (u s) (v s)) 0 t := by
  obtain ⟨hg_cd, hg_per, hg_eq, hevol⟩ :=
    (degasperisProcesi_iff_nonlocal hI hT hu hperu).mp hsol t ht
  set g : ℝ → ℝ := periodicHelmholtzInv 1 T (fun y ↦ (3 / 2) * u t y ^ 2)
  have hut_s : ContDiff ℝ 3 (u t) := contDiff_slice hu ht
  have hvt_s : ContDiff ℝ 3 (v t) := contDiff_slice hv ht
  have hut_c : Continuous (u t) := hut_s.continuous
  have hvt_c : Continuous (v t) := hvt_s.continuous
  have hdu : Continuous (deriv (u t)) := continuous_deriv_of_cd hut_s (by norm_num)
  have hdg : Continuous (deriv g) := continuous_deriv_of_cd hg_cd (by norm_num)
  obtain ⟨h0, hsplit⟩ := degasperisProcesi_energy_split_eq1_12 (T := T)
    (contDiff_timeDeriv hI hu ht).continuous (hut_s.of_le (by norm_num)) hvt_c
    (hg_cd.of_le (by norm_num)) hevol
  have hD_add : (∫ x in (0 : ℝ)..T, u t x * deriv (u t) x * (2 * u t x - 6 * v t x)) +
      (∫ x in (0 : ℝ)..T, deriv g x * (2 * u t x - 6 * v t x)) =
      ∫ x in (0 : ℝ)..T, (u t x * deriv (u t) x + deriv g x) * (2 * u t x - 6 * v t x) := by
    have i1 : IntervalIntegrable
        (fun x ↦ u t x * deriv (u t) x * (2 * u t x - 6 * v t x)) volume 0 T :=
      ((hut_c.mul hdu).mul (by fun_prop)).intervalIntegrable 0 T
    have i2 : IntervalIntegrable (fun x ↦ deriv g x * (2 * u t x - 6 * v t x)) volume 0 T :=
      (hdg.mul (by fun_prop)).intervalIntegrable 0 T
    rw [← intervalIntegral.integral_add i1 i2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hD0 := degasperisProcesi_termD_eq1_14 hut_s hvt_s hg_cd (hperu t) (hperv t) hg_per
    (hv_eq t ht) hg_eq
  have hC0 : (∫ x in (0 : ℝ)..T,
      deriv (fun s ↦ u s x) t * (2 * u t x - 6 * v t x)) = 0 := by
    linarith [h0.trans hsplit, hD_add, hD0]
  exact (degasperisProcesi_termC_eq1_13 hI hu hv hperu hperv hv_eq ht).congr_deriv hC0

/-- Conservation of `degasperisProcesiH2Aux` along `C³` `T`-periodic (`T ≠ 0`) solutions of the
Degasperis--Procesi equation on a preconnected open time domain `I` (`main.tex:370–398`). -/
theorem degasperisProcesiH2Aux_conserved {I : Set ℝ} (hI : IsOpen I) (hI_conn : IsPreconnected I)
    {T : ℝ} (hT : T ≠ 0) {u v : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hv : ContDiffOn ℝ 3 (Function.uncurry v) (I ×ˢ Set.univ))
    (hperu : ∀ t, Periodic (u t) T) (hperv : ∀ t, Periodic (v t) T)
    (hv_eq : ∀ t ∈ I, ∀ x, 4 * v t x - iteratedDeriv 2 (v t) x = u t x)
    (hsol : IsDegasperisProcesiSol I u) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    degasperisProcesiH2Aux T (u t₁) (v t₁) = degasperisProcesiH2Aux T (u t₂) (v t₂) :=
  eq_on_of_isPreconnected_hasDerivAt_zero hI_conn
    (fun t ht ↦ hasDerivAt_degasperisProcesiH2Aux_zero (t := t) hI hT hu hv hperu hperv hv_eq hsol
      ht) t₁ ht₁ t₂ ht₂

/-- Time-derivative form of conservation of the canonical second invariant `H₂` for `C³`
`T`-periodic (`T ≠ 0`) solutions of the Degasperis--Procesi equation (`main.tex:229, 395–398`). -/
theorem hasDerivAt_degasperisProcesiH2_zero {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : T ≠ 0)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsDegasperisProcesiSol I u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ degasperisProcesiH2 T (u s)) 0 t := by
  simp_rw [degasperisProcesiH2_def]
  let v : ℝ → ℝ → ℝ := fun s x ↦ dpPotential T (u s) x
  have hv_cd : ContDiffOn ℝ 3 (Function.uncurry v) (I ×ˢ Set.univ) := by
    rw [show Function.uncurry v =
        fun p : ℝ × ℝ ↦ (1 / 4) * periodicHelmholtzInv (1 / 4) T (u p.1) p.2 from
      funext fun p ↦ dpPotential_def T (u p.1) p.2]
    exact contDiffOn_const.mul (contDiffOn_periodicHelmholtzInv_prod hI (μ := 1 / 4) hT hu)
  exact hasDerivAt_degasperisProcesiH2Aux_zero hI hT hu hv_cd hper
    (fun s x ↦ by simp only [v, dpPotential_def, periodic_periodicHelmholtzInv (hper s) x])
    (fun s hs x ↦ four_mul_dpPotential_sub_iteratedDeriv_two hT
      (contDiff_slice hu hs).continuous (hper s) x) hsol ht

/-- Conservation of the canonical second invariant `H₂` along `C³` `T`-periodic (`T ≠ 0`) solutions
of the Degasperis--Procesi equation on a preconnected open time domain `I`
(`main.tex:229, 395–398`). -/
theorem degasperisProcesiH2_conserved {I : Set ℝ} (hI : IsOpen I) (hI_conn : IsPreconnected I)
    {T : ℝ} (hT : T ≠ 0) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsDegasperisProcesiSol I u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    degasperisProcesiH2 T (u t₁) = degasperisProcesiH2 T (u t₂) :=
  eq_on_of_isPreconnected_hasDerivAt_zero hI_conn
    (fun t ht ↦ hasDerivAt_degasperisProcesiH2_zero (t := t) hI hT hu hper hsol ht) t₁ ht₁ t₂ ht₂

/-- Time-derivative form of conservation of `H₃` for `C³` `T`-periodic (`T ≠ 0`) solutions of the
Degasperis--Procesi equation on an open time domain `I` (`main.tex:407–422`). -/
theorem hasDerivAt_degasperisProcesiH3_zero {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : T ≠ 0)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsDegasperisProcesiSol I u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ degasperisProcesiH3 T (u s)) 0 t := by
  simp_rw [degasperisProcesiH3_def]
  obtain ⟨hg_cd, hg_per, hg_eq, hevol⟩ :=
    (degasperisProcesi_iff_nonlocal hI hT hu hper).mp hsol t ht
  set g : ℝ → ℝ := periodicHelmholtzInv 1 T (fun y ↦ (3 / 2) * u t y ^ 2)
  have hu1 : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Set.univ) := hu.of_le (by norm_num)
  have hG : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 p.2 ^ 3) (I ×ˢ Set.univ) := hu1.pow 3
  have hv : ContDiff ℝ 3 (u t) := contDiff_slice hu ht
  have hvc : Continuous (u t) := hv.continuous
  have hgc : Continuous g := hg_cd.continuous
  have hdv : Continuous (deriv (u t)) := continuous_deriv_of_cd hv (by norm_num)
  have hdg : Continuous (deriv g) := continuous_deriv_of_cd hg_cd (by norm_num)
  have hdg2 : Continuous (iteratedDeriv 2 g) := hg_cd.continuous_iteratedDeriv 2 (by norm_num)
  have hd_int : HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..T, u s x ^ 3)
      (∫ x in (0 : ℝ)..T, 3 * u t x ^ 2 * deriv (fun s ↦ u s x) t) t :=
    hasDerivAt_intervalIntegral_of_contDiffOn_prod hI hG ht fun x ↦
      ((hasDerivAt_fst_of_contDiffOn hI hu1 ht x).fun_pow 3).congr_deriv
        (by rw [Nat.cast_ofNat])
  have hint_zero : (∫ x in (0 : ℝ)..T, 3 * u t x ^ 2 * deriv (fun s ↦ u s x) t) = 0 := by
    have hcongr : (∫ x in (0 : ℝ)..T, 3 * u t x ^ 2 * deriv (fun s ↦ u s x) t) =
        ∫ x in (0 : ℝ)..T, (-3 * (u t x ^ 3 * deriv (u t) x) +
          (-2) * (deriv g x * (g x - 1 * iteratedDeriv 2 g x))) :=
      intervalIntegral.integral_congr fun x _ ↦ by
        linear_combination 3 * u t x ^ 2 * hevol x + 2 * deriv g x * hg_eq x
    rw [hcongr, intervalIntegral.integral_add
        ((show Continuous fun x ↦ -3 * (u t x ^ 3 * deriv (u t) x) by fun_prop).intervalIntegrable
          0 T)
        ((show Continuous fun x ↦ (-2) * (deriv g x * (g x - 1 * iteratedDeriv 2 g x)) by
          fun_prop).intervalIntegrable 0 T),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral_pow_mul_deriv_eq_zero (n := 3) (hv.of_le (by norm_num)) (hper t),
      intervalIntegral_deriv_mul_helmholtz_eq_zero hg_cd hg_per]
    ring
  exact hd_int.congr_deriv hint_zero

/-- Conservation of the third invariant `H₃` along `C³` `T`-periodic (`T ≠ 0`) solutions of the
Degasperis--Procesi equation on a preconnected open time domain `I` (`main.tex:230, 407–422`). -/
theorem degasperisProcesiH3_conserved {I : Set ℝ} (hI : IsOpen I) (hI_conn : IsPreconnected I)
    {T : ℝ} (hT : T ≠ 0) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsDegasperisProcesiSol I u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    degasperisProcesiH3 T (u t₁) = degasperisProcesiH3 T (u t₂) :=
  eq_on_of_isPreconnected_hasDerivAt_zero hI_conn
    (fun t ht ↦ hasDerivAt_degasperisProcesiH3_zero (t := t) hI hT hu hper hsol ht) t₁ ht₁ t₂ ht₂

/-! ### Section 4: Smooth non-constant periodic traveling-wave solution witness -/

private lemma hasDerivAt_exp_const_mul_zero (a : ℝ) :
    HasDerivAt (fun q : ℝ ↦ Real.exp (a * q)) a 0 :=
  (((hasDerivAt_id (0 : ℝ)).const_mul a).exp).congr_deriv (by simp)

/-- Existence of a genuine smooth non-constant `T`-periodic global solution (`T > 0`) to the
Degasperis--Procesi equation `\eqref{eq1.4}` (`main.tex:223`). -/
theorem exists_nontrivial_periodic_degasperisProcesiSol :
    ∃ T > 0, ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧ (∀ t, Periodic (u t) T) ∧
        IsDegasperisProcesiSol Set.univ u ∧ ∃ x₁ x₂, u 0 x₁ ≠ u 0 x₂ := by
  let G : ℝ × ℝ → ℝ := fun p ↦ -p.2 ^ 2 + 1 - 2 * Real.exp ((-1) * p.1) + Real.exp ((-4) * p.1)
  have hGderiv : HasDerivAt (fun q ↦ G (q, 0)) (-(Real.sqrt 2 ^ 2)) 0 := by
    rw [show (fun q ↦ G (q, 0)) =
        fun q ↦ 1 - 2 * Real.exp ((-1) * q) + Real.exp ((-4) * q) from funext fun q ↦ by simp [G],
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      ((hasDerivAt_exp_const_mul_zero (-1)).const_mul 2)).fun_add
      (hasDerivAt_exp_const_mul_zero (-4)))).congr_deriv (by norm_num)
  obtain ⟨T, hT, q, hq_top, hq_per, hq_ode, -, y₁, y₂, hq_ne⟩ :=
    exists_periodic_secondOrderEvenODE_of_neg (by fun_prop) (by simp [G]; norm_num)
      (fun q ψ ↦ by simp [G]) (by positivity) hGderiv zero_lt_one
  have hq : ContDiff ℝ ∞ q := hq_top.of_le le_top
  let z : ℝ → ℝ := fun y ↦ Real.exp (q y)
  let w : ℝ → ℝ := fun y ↦ 2 - z y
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
  have hdw3 : ∀ y, iteratedDeriv 3 w y = -iteratedDeriv 3 z y := fun y ↦ by
    rw [iteratedDeriv_succ, funext hdw2]
    exact (hasDerivAt_iteratedDeriv_two_of_cd hz_cd (by norm_num) y).neg.deriv
  have hz_int : ∀ y, z y ^ 3 * iteratedDeriv 2 z y + 2 * z y ^ 3 - z y ^ 4 = 1 := fun y ↦ by
    set e : ℝ := Real.exp (q y)
    set em : ℝ := Real.exp (-q y)
    have hem : e * em = 1 := by simp only [e, em, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hem4 : Real.exp ((-4) * q y) = em ^ 4 := by
      simp only [em, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hode := hq_ode y
    simp only [G, hem4, neg_one_mul] at hode
    rw [hdz2 y, hode]
    dsimp only [z]
    linear_combination (-2 * e ^ 3 + (e * em + 1) * ((e * em) ^ 2 + 1)) * hem
  have hw_ode3 : ∀ y, (w y - 2) * iteratedDeriv 3 w y + 3 * deriv w y * iteratedDeriv 2 w y -
      4 * w y * deriv w y + 2 * deriv w y = 0 := fun y ↦ by
    have hdz0 := hasDerivAt_self_of_cd hz_cd (by norm_num) y
    have hdz_2 := hasDerivAt_iteratedDeriv_two_of_cd hz_cd (by norm_num) y
    have hd_lhs : HasDerivAt (fun r ↦ z r ^ 3 * iteratedDeriv 2 z r + 2 * z r ^ 3 - z r ^ 4)
        (z y ^ 2 * (z y * iteratedDeriv 3 z y + 3 * deriv z y * iteratedDeriv 2 z y +
          (6 - 4 * z y) * deriv z y)) y :=
      (((((hdz0.fun_pow 3).fun_mul hdz_2).fun_add ((hdz0.fun_pow 3).const_mul 2)).sub
        (hdz0.fun_pow 4))).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    have hd_const : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 y := hasDerivAt_const y 1
    rw [← funext hz_int] at hd_const
    have hz_ode3 : z y * iteratedDeriv 3 z y + 3 * deriv z y * iteratedDeriv 2 z y +
        (6 - 4 * z y) * deriv z y = 0 :=
      (mul_eq_zero.mp (hd_lhs.unique hd_const)).resolve_left
        (pow_ne_zero 2 (Real.exp_pos (q y)).ne')
    rw [hdw1 y, hdw2 y, hdw3 y]
    dsimp only [w]
    linarith
  let u : ℝ → ℝ → ℝ := fun t x ↦ w (x - 2 * t)
  have hd1 : ∀ s x, deriv (u s) x = deriv w (x - 2 * s) := fun s x ↦ by
    simpa only [u] using deriv_comp_sub_const w (2 * s) x
  have hd2 : ∀ s x, iteratedDeriv 2 (u s) x = iteratedDeriv 2 w (x - 2 * s) := fun s x ↦ by
    simpa only [u] using congr_fun (iteratedDeriv_comp_sub_const 2 w (2 * s)) x
  have hd3 : ∀ s x, iteratedDeriv 3 (u s) x = iteratedDeriv 3 w (x - 2 * s) := fun s x ↦ by
    simpa only [u] using congr_fun (iteratedDeriv_comp_sub_const 3 w (2 * s)) x
  refine ⟨T, hT, u, hw_cd.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst)),
    fun t x ↦ ?_, (isDegasperisProcesiSol_def Set.univ u).mpr fun t _ x ↦ ?_, y₁, y₂, ?_⟩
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
