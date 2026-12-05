module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. A. Veliev, "On the differential
   operators of odd order with PT-symmetric periodic matrix coefficients", arXiv:2303.08703,
   https://arxiv.org/abs/2303.08703. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearPMap
public import Papers.arxiv_2303_08703.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Quasiperiodic Unit-Interval Differential Operators `T_t`

This module defines the family of unit-interval quasiperiodic differential operators `T_t`
(`Eq. (6)`) on `L²((0, 1); ℂᵐ)` for `t ∈ ℂ` (in particular `t ∈ [0, 2π)`), together with the
quasiperiodic Sobolev domain `quasiperiodicDomain`, canonical continuous boundary representatives
`quasiperiodicRep`, and the exact correspondence between `T_t` eigenpairs and global
quasiperiodic / Bloch-Floquet classical solutions of `Eq. (3)` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2303.08703».memQuasiperiodicDomain`,
  `Papers.«arxiv-2303.08703».quasiperiodicDomain`,
  `Papers.«arxiv-2303.08703».quasiperiodicWeakDeriv`,
  `Papers.«arxiv-2303.08703».quasiperiodicRep`: quasiperiodic Sobolev domain `D(T_t)` on `(0, 1)`
  with boundary conditions `y^(k)(1) = e^{it} y^(k)(0)` (`k < n`) and canonical continuous
  representatives on `[0, 1]`.
* `Papers.«arxiv-2303.08703».quasiperiodicDiffOp`,
  `Papers.«arxiv-2303.08703».quasiperiodicDiffOp_domain`,
  `Papers.«arxiv-2303.08703».quasiperiodicDiffOp_apply`,
  `Papers.«arxiv-2303.08703».coeFn_quasiperiodicDiffOp_ae`:
  the quasiperiodic differential operator `T_t` on `L²((0, 1); ℂᵐ)`.
* `Papers.«arxiv-2303.08703».isEigenpair_quasiperiodicDiffOp_iff`,
  `Papers.«arxiv-2303.08703».quasiperiodic_iff_exists_periodic`: equivalence between
  `T_t`-eigenpairs in `L²((0, 1); ℂᵐ)` and global `e^{it}`-quasiperiodic ODE solutions /
  Bloch-Floquet representations `y(x) = e^{itx} p(x)`.

## Source correspondence

* `main.tex` (`arXiv:2303.08703`, lines 221–287):
  * `Eq. (6)` and quasiperiodic boundary conditions:
    `Papers.«arxiv-2303.08703».memQuasiperiodicDomain`,
    `Papers.«arxiv-2303.08703».quasiperiodicDiffOp`.
  * Bloch-Floquet eigenpair correspondence (`Eq. (6)` and `Eq. (12)`):
    `Papers.«arxiv-2303.08703».isEigenpair_quasiperiodicDiffOp_iff`,
    `Papers.«arxiv-2303.08703».quasiperiodic_iff_exists_periodic`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_08703

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Matrix Topology

/-- Quasiperiodic `n`-th order Sobolev domain predicate on `L²((0, 1); ℂᵐ)`:
there exists an `L²` weak derivative tuple `d 0, …, d n` with `d 0 = f` and continuous
representatives `v 0, …, v (n - 1)` on `[0, 1]` satisfying `v k 1 = e^{it} v k 0` for `k < n`. -/
def memQuasiperiodicDomain (n m : ℕ) (t : ℂ)
    (f : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) : Prop :=
  ∃ d : Fin (n + 1) → Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1)),
    d 0 = f ∧
    (∀ k : Fin n, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (d k.castSucc) (d k.succ) 1) ∧
    ∃ v : Fin n → ℝ → Vec m,
      (∀ k : Fin n, ContinuousOn (v k) (Icc 0 1)) ∧
      (∀ k : Fin n, (d k.castSucc : ℝ → Vec m) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v k) ∧
      (∀ k : Fin n, v k 1 = Complex.exp (Complex.I * t) • v k 0)

/-- Definitional unfolding of `memQuasiperiodicDomain`. -/
theorem memQuasiperiodicDomain_def (n m : ℕ) (t : ℂ)
    (f : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    memQuasiperiodicDomain n m t f =
      (∃ d : Fin (n + 1) → Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1)),
        d 0 = f ∧
        (∀ k : Fin n, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
          (d k.castSucc) (d k.succ) 1) ∧
        ∃ v : Fin n → ℝ → Vec m,
          (∀ k : Fin n, ContinuousOn (v k) (Icc 0 1)) ∧
          (∀ k : Fin n, (d k.castSucc : ℝ → Vec m) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v k) ∧
          (∀ k : Fin n, v k 1 = Complex.exp (Complex.I * t) • v k 0)) := by
  rfl

/-- Characterization of `memQuasiperiodicDomain`. -/
@[simp, grind =]
theorem memQuasiperiodicDomain_iff {n m : ℕ} {t : ℂ}
    {f : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))} :
    memQuasiperiodicDomain n m t f ↔
      ∃ d : Fin (n + 1) → Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1)),
        d 0 = f ∧
        (∀ k : Fin n, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
          (d k.castSucc) (d k.succ) 1) ∧
        ∃ v : Fin n → ℝ → Vec m,
          (∀ k : Fin n, ContinuousOn (v k) (Icc 0 1)) ∧
          (∀ k : Fin n, (d k.castSucc : ℝ → Vec m) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v k) ∧
          (∀ k : Fin n, v k 1 = Complex.exp (Complex.I * t) • v k 0) := by
  rfl

/-- Uniqueness of the `L²((0, 1); ℂᵐ)` weak derivative tuple on `(0, 1)`. -/
theorem quasiperiodicWeakDeriv_unique {n m : ℕ}
    {f : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    {d₁ d₂ : Fin (n + 1) → Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (h₁0 : d₁ 0 = f) (h₂0 : d₂ 0 = f)
    (h₁ : ∀ k : Fin n, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (d₁ k.castSucc) (d₁ k.succ) 1)
    (h₂ : ∀ k : Fin n, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (d₂ k.castSucc) (d₂ k.succ) 1) :
    d₁ = d₂ := by
  funext j
  induction j using Fin.induction with
  | zero => exact h₁0.trans h₂0.symm
  | succ k ih =>
      apply Lp.ext
      exact (h₁ k).ae_eq (ih ▸ h₂ k)

/-- Uniqueness of continuous representatives on `[0, 1]` agreeing a.e. on `(0, 1)`. -/
private lemma eqOn_Icc_zero_one_of_ae_eq {m : ℕ} {v₁ v₂ : ℝ → Vec m}
    (hv₁ : ContinuousOn v₁ (Icc 0 1)) (hv₂ : ContinuousOn v₂ (Icc 0 1))
    (hae : v₁ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v₂) : EqOn v₁ v₂ (Icc 0 1) := by
  rw [restrict_Ioo_eq_restrict_Icc] at hae
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae hv₁ hv₂

/-- The domain `D(T_t)` of the quasiperiodic operator `T_t` as a complex submodule of
`L²((0, 1); ℂᵐ)`. -/
def quasiperiodicDomain (n m : ℕ) (t : ℂ) :
    Submodule ℂ (Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) where
  carrier := {f | memQuasiperiodicDomain n m t f}
  zero_mem' := by
    refine ⟨fun _ ↦ 0, rfl, fun k ↦ ?_, fun _ ↦ 0, fun _ ↦ continuousOn_const, fun k ↦ ?_,
      fun k ↦ by simp⟩
    · exact (TauCeti.hasWeakLineDerivOn_zero.congr_ae
        (Lp.coeFn_zero (Vec m) 2 _).symm).congr_ae_deriv (Lp.coeFn_zero (Vec m) 2 _).symm
    · exact Lp.coeFn_zero (Vec m) 2 _
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    rcases hf₁ with ⟨d₁, h₁0, h₁, v₁, hv₁_c, hv₁_ae, hv₁_bc⟩
    rcases hf₂ with ⟨d₂, h₂0, h₂, v₂, hv₂_c, hv₂_ae, hv₂_bc⟩
    refine ⟨d₁ + d₂, by simp [h₁0, h₂0], fun k ↦ ?_, fun k ↦ v₁ k + v₂ k,
      fun k ↦ (hv₁_c k).add (hv₂_c k), fun k ↦ ?_, fun k ↦ ?_⟩
    · exact ((h₁ k).add (h₂ k)).congr_ae
        (Lp.coeFn_add (d₁ k.castSucc) (d₂ k.castSucc)).symm |>.congr_ae_deriv
        (Lp.coeFn_add (d₁ k.succ) (d₂ k.succ)).symm
    · filter_upwards [Lp.coeFn_add (d₁ k.castSucc) (d₂ k.castSucc), hv₁_ae k, hv₂_ae k]
        with x hadd h1 h2
      change (d₁ k.castSucc + d₂ k.castSucc : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) x =
        v₁ k x + v₂ k x
      rw [hadd, Pi.add_apply, h1, h2]
    · simp only [Pi.add_apply, hv₁_bc k, hv₂_bc k, smul_add]
  smul_mem' c f hf := by
    rcases hf with ⟨d, h0, h, v, hv_c, hv_ae, hv_bc⟩
    refine ⟨fun j ↦ c • d j, by simp [h0], fun k ↦ ?_, fun k x ↦ c • v k x,
      fun k ↦ ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ c) (Icc 0 1)).smul (hv_c k)),
      fun k ↦ ?_, fun k ↦ ?_⟩
    · exact (hasWeakLineDerivOn_complex_smul (h k) c).congr_ae
        (Lp.coeFn_smul c (d k.castSucc)).symm |>.congr_ae_deriv
        (Lp.coeFn_smul c (d k.succ)).symm
    · filter_upwards [Lp.coeFn_smul c (d k.castSucc), hv_ae k] with x hs h1
      rw [hs, Pi.smul_apply, h1]
    · dsimp only
      rw [hv_bc k, smul_comm]

/-- Definitional unfolding of `quasiperiodicDomain`. -/
theorem quasiperiodicDomain_def (n m : ℕ) (t : ℂ) :
    (quasiperiodicDomain n m t : Set (Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1)))) =
      {f | memQuasiperiodicDomain n m t f} := by
  rfl

/-- Membership characterization for `quasiperiodicDomain`. -/
@[simp, grind =]
theorem mem_quasiperiodicDomain_iff {n m : ℕ} {t : ℂ}
    {f : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))} :
    f ∈ quasiperiodicDomain n m t ↔ memQuasiperiodicDomain n m t f := by
  rfl

/-- The canonical `k`-th weak derivative map on `quasiperiodicDomain n m t`. -/
noncomputable def quasiperiodicWeakDeriv (n m : ℕ) (t : ℂ) (k : Fin (n + 1)) :
    quasiperiodicDomain n m t →ₗ[ℂ] Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1)) where
  toFun u := Classical.choose u.2 k
  map_add' u v := by
    let d₁ := Classical.choose u.2
    let d₂ := Classical.choose v.2
    have h₁0 : d₁ 0 = u.1 := (Classical.choose_spec u.2).1
    have h₁ := (Classical.choose_spec u.2).2.1
    have h₂0 : d₂ 0 = v.1 := (Classical.choose_spec v.2).1
    have h₂ := (Classical.choose_spec v.2).2.1
    obtain ⟨hs0, hs, -⟩ := Classical.choose_spec (u + v).2
    have hsum : ∀ j : Fin n, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
        ((d₁ + d₂) j.castSucc) ((d₁ + d₂) j.succ) 1 := fun j ↦
      ((h₁ j).add (h₂ j)).congr_ae
        (Lp.coeFn_add (d₁ j.castSucc) (d₂ j.castSucc)).symm |>.congr_ae_deriv
        (Lp.coeFn_add (d₁ j.succ) (d₂ j.succ)).symm
    have hadd0 : (d₁ + d₂) 0 = (u + v).1 := by
      change d₁ 0 + d₂ 0 = u.1 + v.1
      rw [h₁0, h₂0]
    exact congrFun (quasiperiodicWeakDeriv_unique hs0 hadd0 hs hsum) k
  map_smul' c u := by
    let d := Classical.choose u.2
    have h0 : d 0 = u.1 := (Classical.choose_spec u.2).1
    have h := (Classical.choose_spec u.2).2.1
    obtain ⟨hs0, hs, -⟩ := Classical.choose_spec (c • u).2
    have hsm : ∀ j : Fin n, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
        ((fun i ↦ c • d i) j.castSucc) ((fun i ↦ c • d i) j.succ) 1 := fun j ↦
      (hasWeakLineDerivOn_complex_smul (h j) c).congr_ae
        (Lp.coeFn_smul c (d j.castSucc)).symm |>.congr_ae_deriv
        (Lp.coeFn_smul c (d j.succ)).symm
    have hsm0 : (fun i ↦ c • d i) 0 = (c • u).1 := by
      change c • d 0 = c • u.1
      rw [h0]
    exact congrFun (quasiperiodicWeakDeriv_unique (d₂ := fun i ↦ c • d i) hs0 hsm0 hs hsm) k

/-- Any weak derivative tuple witnessing `u ∈ quasiperiodicDomain n m t` agrees with
`quasiperiodicWeakDeriv n m t`. -/
theorem quasiperiodicWeakDeriv_eq {n m : ℕ} {t : ℂ} (u : quasiperiodicDomain n m t)
    {d : Fin (n + 1) → Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (hd0 : d 0 = u.1)
    (hd : ∀ k : Fin n, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (d k.castSucc) (d k.succ) 1)
    (k : Fin (n + 1)) :
    quasiperiodicWeakDeriv n m t k u = d k := by
  obtain ⟨h0, h, -⟩ := Classical.choose_spec u.2
  exact congrFun (quasiperiodicWeakDeriv_unique h0 hd0 h hd) k

/-- The `0`-th weak derivative in `quasiperiodicDomain` is the underlying `L²` function. -/
@[simp, grind =]
theorem quasiperiodicWeakDeriv_zero (n m : ℕ) (t : ℂ) (u : quasiperiodicDomain n m t) :
    quasiperiodicWeakDeriv n m t 0 u = u.1 :=
  (Classical.choose_spec u.2).1

/-- Consecutive entries of `quasiperiodicWeakDeriv n m t` form weak derivative pairs on `(0, 1)`. -/
theorem quasiperiodicWeakDeriv_hasWeakLineDerivOn (n m : ℕ) (t : ℂ)
    (u : quasiperiodicDomain n m t) (k : Fin n) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (quasiperiodicWeakDeriv n m t k.castSucc u) (quasiperiodicWeakDeriv n m t k.succ u) 1 :=
  (Classical.choose_spec u.2).2.1 k

/-- Canonical continuous representative of the `k`-th weak derivative (`k < n`) on `[0, 1]` for an
element of `quasiperiodicDomain n m t`. -/
noncomputable def quasiperiodicRep (n m : ℕ) (t : ℂ) (k : Fin n)
    (u : quasiperiodicDomain n m t) (x : ℝ) : Vec m :=
  Classical.choose (Classical.choose_spec u.2).2.2 k x

/-- Continuity of `quasiperiodicRep` on `[0, 1]`. -/
theorem continuousOn_quasiperiodicRep (n m : ℕ) (t : ℂ) (k : Fin n)
    (u : quasiperiodicDomain n m t) : ContinuousOn (quasiperiodicRep n m t k u) (Icc 0 1) :=
  (Classical.choose_spec (Classical.choose_spec u.2).2.2).1 k

/-- Almost-everywhere agreement of `quasiperiodicRep` with
`quasiperiodicWeakDeriv n m t k.castSucc u` on `(0, 1)`. -/
theorem quasiperiodicWeakDeriv_ae_eq_quasiperiodicRep (n m : ℕ) (t : ℂ) (k : Fin n)
    (u : quasiperiodicDomain n m t) :
    (quasiperiodicWeakDeriv n m t k.castSucc u : ℝ → Vec m) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      quasiperiodicRep n m t k u :=
  (Classical.choose_spec (Classical.choose_spec u.2).2.2).2.1 k

/-- Quasiperiodic boundary condition `v_k(1) = e^{it} v_k(0)` for `k < n`. -/
@[simp]
theorem quasiperiodicRep_one (n m : ℕ) (t : ℂ) (k : Fin n) (u : quasiperiodicDomain n m t) :
    quasiperiodicRep n m t k u 1 =
      Complex.exp (Complex.I * t) • quasiperiodicRep n m t k u 0 :=
  (Classical.choose_spec (Classical.choose_spec u.2).2.2).2.2 k

/-- Uniqueness of `quasiperiodicRep` among continuous functions on `[0, 1]` agreeing
a.e. with `quasiperiodicWeakDeriv n m t k.castSucc u`. -/
theorem eqOn_quasiperiodicRep {n m : ℕ} {t : ℂ} (k : Fin n) (u : quasiperiodicDomain n m t)
    {v : ℝ → Vec m} (hv_cont : ContinuousOn v (Icc 0 1))
    (hv_ae : (quasiperiodicWeakDeriv n m t k.castSucc u : ℝ → Vec m) =ᵐ[volume.restrict (Ioo 0 1)]
      v) :
    EqOn (quasiperiodicRep n m t k u) v (Icc 0 1) :=
  eqOn_Icc_zero_one_of_ae_eq (continuousOn_quasiperiodicRep n m t k u) hv_cont
    ((quasiperiodicWeakDeriv_ae_eq_quasiperiodicRep n m t k u).symm.trans hv_ae)

/-- The quasiperiodic unit-interval differential operator `T_t` on `L²((0, 1); ℂᵐ)`. -/
noncomputable def quasiperiodicDiffOp {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hP_cont : ∀ k, Continuous (P k)) (t : ℂ) :
    Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1)) →ₗ.[ℂ]
      Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1)) where
  domain := quasiperiodicDomain n m t
  toFun :=
    { toFun u :=
        Complex.I ^ n • quasiperiodicWeakDeriv n m t ⟨n, Nat.lt_succ_self n⟩ u +
          ∑ r : Fin n, Complex.I ^ (r : ℕ) •
            mulIntervalMatLp (P r.rev) (hP_cont r.rev)
              (quasiperiodicWeakDeriv n m t r.castSucc u)
      map_add' u v := by
        simp only [map_add, smul_add, Finset.sum_add_distrib]
        abel
      map_smul' c u := by
        simp only [RingHom.id_apply, map_smul, smul_add, Finset.smul_sum, smul_comm c] }

/-- The domain of `quasiperiodicDiffOp` equals `quasiperiodicDomain n m t`. -/
theorem quasiperiodicDiffOp_domain {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hP_cont : ∀ k, Continuous (P k)) (t : ℂ) :
    (quasiperiodicDiffOp P hP_cont t).domain = quasiperiodicDomain n m t := by
  rfl

/-- Evaluation formula for `quasiperiodicDiffOp`. -/
theorem quasiperiodicDiffOp_apply {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hP_cont : ∀ k, Continuous (P k)) (t : ℂ) (u : quasiperiodicDomain n m t) :
    quasiperiodicDiffOp P hP_cont t
        ⟨u.1, (quasiperiodicDiffOp_domain P hP_cont t).symm ▸ u.2⟩ =
      Complex.I ^ n • quasiperiodicWeakDeriv n m t ⟨n, Nat.lt_succ_self n⟩ u +
        ∑ r : Fin n, Complex.I ^ (r : ℕ) •
          mulIntervalMatLp (P r.rev) (hP_cont r.rev)
            (quasiperiodicWeakDeriv n m t r.castSucc u) := by
  rfl

/-- Almost-everywhere pointwise evaluation of `quasiperiodicDiffOp` on `(0, 1)`. -/
theorem coeFn_quasiperiodicDiffOp_ae {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hP_cont : ∀ k, Continuous (P k)) (t : ℂ) (u : (quasiperiodicDiffOp P hP_cont t).domain) :
    (quasiperiodicDiffOp P hP_cont t u : ℝ → Vec m) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ Complex.I ^ n •
          (quasiperiodicWeakDeriv n m t ⟨n, Nat.lt_succ_self n⟩
            ⟨u.1, quasiperiodicDiffOp_domain P hP_cont t ▸ u.2⟩ : ℝ → Vec m) x +
        ∑ r : Fin n, Complex.I ^ (r : ℕ) •
          matCLM (P r.rev x)
            ((quasiperiodicWeakDeriv n m t r.castSucc
              ⟨u.1, quasiperiodicDiffOp_domain P hP_cont t ▸ u.2⟩ : ℝ → Vec m) x) := by
  let u' : quasiperiodicDomain n m t := ⟨u.1, quasiperiodicDiffOp_domain P hP_cont t ▸ u.2⟩
  have hdiff : quasiperiodicDiffOp P hP_cont t u =
      Complex.I ^ n • quasiperiodicWeakDeriv n m t ⟨n, Nat.lt_succ_self n⟩ u' +
        ∑ r : Fin n, Complex.I ^ (r : ℕ) •
          mulIntervalMatLp (P r.rev) (hP_cont r.rev)
            (quasiperiodicWeakDeriv n m t r.castSucc u') :=
    quasiperiodicDiffOp_apply P hP_cont t u'
  rw [hdiff]
  have hsum_lp :
      ((∑ r : Fin n, Complex.I ^ (r : ℕ) •
          mulIntervalMatLp (P r.rev) (hP_cont r.rev)
            (quasiperiodicWeakDeriv n m t r.castSucc u') :
          Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) : ℝ → Vec m) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ ∑ r : Fin n, Complex.I ^ (r : ℕ) •
          matCLM (P r.rev x) ((quasiperiodicWeakDeriv n m t r.castSucc u' : ℝ → Vec m) x) := by
    have h1 := Lp.coeFn_fun_finsetSum Finset.univ fun r : Fin n ↦
      Complex.I ^ (r : ℕ) •
        mulIntervalMatLp (P r.rev) (hP_cont r.rev) (quasiperiodicWeakDeriv n m t r.castSucc u')
    have h2 : ∀ r : Fin n,
        ((Complex.I ^ (r : ℕ) •
          mulIntervalMatLp (P r.rev) (hP_cont r.rev)
            (quasiperiodicWeakDeriv n m t r.castSucc u') :
          Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) : ℝ → Vec m) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) 1)]
          fun x ↦ Complex.I ^ (r : ℕ) •
            matCLM (P r.rev x) ((quasiperiodicWeakDeriv n m t r.castSucc u' : ℝ → Vec m) x) :=
      fun r ↦ by
        filter_upwards [Lp.coeFn_smul (Complex.I ^ (r : ℕ))
            (mulIntervalMatLp (P r.rev) (hP_cont r.rev)
              (quasiperiodicWeakDeriv n m t r.castSucc u')),
          coeFn_mulIntervalMatLp_ae (P r.rev) (hP_cont r.rev)
            (quasiperiodicWeakDeriv n m t r.castSucc u')] with x hx1 hx2
        rw [hx1, Pi.smul_apply, hx2]
    filter_upwards [h1, ae_all_iff.2 h2] with x hx1 hx2
    rw [hx1]
    exact Finset.sum_congr rfl fun r _ ↦ hx2 r
  filter_upwards [Lp.coeFn_add
      (Complex.I ^ n • quasiperiodicWeakDeriv n m t ⟨n, Nat.lt_succ_self n⟩ u')
      (∑ r : Fin n, Complex.I ^ (r : ℕ) •
        mulIntervalMatLp (P r.rev) (hP_cont r.rev)
          (quasiperiodicWeakDeriv n m t r.castSucc u')),
    Lp.coeFn_smul (Complex.I ^ n) (quasiperiodicWeakDeriv n m t ⟨n, Nat.lt_succ_self n⟩ u'),
    hsum_lp] with x ha hs hsum
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, hsum]

private lemma inv_I_pow_smul {m : ℕ} (n : ℕ) (v : Vec m) :
    Complex.I ^ n • ((-Complex.I) ^ n • v) = v := by
  rw [smul_smul, ← mul_pow]
  simp

private lemma eq_inv_I_pow_smul_iff {m : ℕ} (n : ℕ) (u v : Vec m) :
    Complex.I ^ n • u = v ↔ u = (-Complex.I) ^ n • v := by
  constructor
  · intro h
    calc
      u = (-Complex.I) ^ n • (Complex.I ^ n • u) := by
          rw [smul_smul, ← mul_pow]; simp
      _ = (-Complex.I) ^ n • v := by rw [h]
  · intro h
    rw [h, inv_I_pow_smul]

private lemma shift_integer_fract (x : ℝ) :
    x = Int.fract x + (⌊x⌋ : ℝ) := by
  rw [Int.fract]; ring

private lemma continuous_quasiperiodic_glue {m : ℕ} {v : ℝ → Vec m} {μ : ℂ}
    (hv_cont : ContinuousOn v (Icc 0 1)) (hv_bc : v 1 = μ • v 0) (hμ : μ ≠ 0) :
    let y : ℝ → Vec m := fun x ↦ μ ^ ⌊x⌋ • v (Int.fract x)
    Continuous y ∧ ∀ x : ℝ, y (x + 1) = μ • y x := by
  intro y
  have hy_per : ∀ x : ℝ, y (x + 1) = μ • y x := fun x ↦ by
    dsimp [y]
    rw [Int.floor_add_one, Int.fract_add_one, zpow_add₀ hμ, zpow_one, mul_comm (μ ^ ⌊x⌋),
      mul_smul]
  have hy_Icc_shift : ∀ k : ℤ,
      ContinuousOn (fun x ↦ μ ^ k • v (x - k)) (Icc (k : ℝ) (k + 1 : ℝ)) := fun k ↦ by
    refine (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ μ ^ k) (Icc (k : ℝ) (k + 1 : ℝ))).smul
      (hv_cont.comp (continuous_id.sub continuous_const).continuousOn
        fun x (hx : x ∈ Icc (k : ℝ) (k + 1 : ℝ)) ↦
          ⟨sub_nonneg.2 hx.1, sub_le_iff_le_add'.2 hx.2⟩)
  have hy_eq_Ico : ∀ k : ℤ, EqOn y (fun x ↦ μ ^ k • v (x - k)) (Ico (k : ℝ) (k + 1 : ℝ)) :=
    fun k x hx ↦ by
      have hfl : ⌊x⌋ = k := Int.floor_eq_iff.2 ⟨hx.1, by exact_mod_cast hx.2⟩
      have hfr : Int.fract x = x - k := by rw [Int.fract, hfl]
      simp [y, hfl, hfr]
  have hy_eq_Ioc : ∀ k : ℤ, EqOn y (fun x ↦ μ ^ (k - 1) • v (x - (k - 1 : ℤ)))
      (Ioc ((k - 1 : ℤ) : ℝ) (k : ℝ)) := fun k x hx ↦ by
    by_cases hxk : x = k
    · subst hxk
      have hfl : ⌊(k : ℝ)⌋ = k := Int.floor_intCast k
      have hfr : Int.fract (k : ℝ) = 0 := Int.fract_intCast k
      have hk1 : (k : ℝ) - ((k - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
      simp only [y, hfl, hfr, hk1, hv_bc]
      rw [← mul_smul, ← zpow_add_one₀ hμ, sub_add_cancel]
    · have h1 : ((k - 1 : ℤ) : ℝ) ≤ x := hx.1.le
      have h2 : x < (((k - 1 : ℤ) : ℝ) + 1) := by
        have hlt : x < k := lt_of_le_of_ne hx.2 hxk
        push_cast
        linarith
      exact hy_eq_Ico (k - 1) ⟨h1, h2⟩
  have hy_cont : Continuous y := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx_int : ∃ k : ℤ, x = k
    · rcases hx_int with ⟨k, rfl⟩
      have hright : ContinuousWithinAt y (Ici (k : ℝ)) (k : ℝ) := by
        have h1 : ContinuousWithinAt (fun z ↦ μ ^ k • v (z - k)) (Ico (k : ℝ) (k + 1)) (k : ℝ) :=
          ((hy_Icc_shift k).continuousWithinAt ⟨le_rfl, by linarith⟩).mono Ico_subset_Icc_self
        have h2 : ContinuousWithinAt y (Ico (k : ℝ) (k + 1)) (k : ℝ) :=
          h1.congr (hy_eq_Ico k) (hy_eq_Ico k ⟨le_rfl, by linarith⟩)
        exact h2.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE (by linarith))
      have hleft : ContinuousWithinAt y (Iic (k : ℝ)) (k : ℝ) := by
        have hk_sub : ((k - 1 : ℤ) : ℝ) + 1 = k := by push_cast; ring
        have hmem_Icc : (k : ℝ) ∈ Icc ((k - 1 : ℤ) : ℝ) (((k - 1 : ℤ) : ℝ) + 1) :=
          ⟨by push_cast; linarith, hk_sub.ge⟩
        have h1 : ContinuousWithinAt (fun z ↦ μ ^ (k - 1) • v (z - ((k - 1 : ℤ) : ℝ)))
            (Ioc ((k - 1 : ℤ) : ℝ) (k : ℝ)) (k : ℝ) :=
          ((hy_Icc_shift (k - 1)).continuousWithinAt hmem_Icc).mono
            (fun z hz ↦ ⟨hz.1.le, hk_sub ▸ hz.2⟩)
        have h2 : ContinuousWithinAt y (Ioc ((k - 1 : ℤ) : ℝ) (k : ℝ)) (k : ℝ) :=
          h1.congr (hy_eq_Ioc k) (hy_eq_Ioc k ⟨by push_cast; linarith, le_rfl⟩)
        exact h2.mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE (by push_cast; linarith))
      exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
    · have hk : (⌊x⌋ : ℝ) < x ∧ x < (⌊x⌋ : ℝ) + 1 :=
        ⟨lt_of_le_of_ne (Int.floor_le x) fun h ↦ hx_int ⟨⌊x⌋, h.symm⟩, Int.lt_floor_add_one x⟩
      have hmem : x ∈ Ioo (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) := hk
      have hcont_Ioo : ContinuousOn y (Ioo (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1)) :=
        ((hy_Icc_shift ⌊x⌋).mono Ioo_subset_Icc_self).congr
          fun z hz ↦ hy_eq_Ico ⌊x⌋ (Ioo_subset_Ico_self hz)
      exact hcont_Ioo.continuousAt (isOpen_Ioo.mem_nhds hmem)
  exact ⟨hy_cont, hy_per⟩

private lemma hasDerivAt_quasiperiodic_glue {m : ℕ} {v w : ℝ → Vec m} {μ : ℂ}
    (_hv_cont : ContinuousOn v (Icc 0 1)) (hw_cont : ContinuousOn w (Icc 0 1))
    (hv_bc : v 1 = μ • v 0) (hw_bc : w 1 = μ • w 0) (hμ : μ ≠ 0)
    (hftc : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → ∫ s in a..b, w s = v b - v a) :
    let y : ℝ → Vec m := fun x ↦ μ ^ ⌊x⌋ • v (Int.fract x)
    let dy : ℝ → Vec m := fun x ↦ μ ^ ⌊x⌋ • w (Int.fract x)
    ∀ x : ℝ, HasDerivAt y (dy x) x := by
  intro y dy
  have hdy_cont : (Continuous dy ∧ ∀ x : ℝ, dy (x + 1) = μ • dy x) :=
    continuous_quasiperiodic_glue hw_cont hw_bc hμ
  have hy_Ioo : ∀ k : ℤ, ∀ x ∈ Ioo (k : ℝ) ((k : ℝ) + 1),
      ∫ s in (k : ℝ)..x, dy s = y x - y (k : ℝ) := by
    intro k x hx
    have hfl : ⌊x⌋ = k := Int.floor_eq_iff.2 ⟨hx.1.le, by exact_mod_cast hx.2⟩
    have hfr : Int.fract x = x - k := by rw [Int.fract, hfl]
    have hcongr : EqOn (fun s ↦ dy s) (fun s ↦ μ ^ k • w (s - k))
        (Ico (k : ℝ) ((k : ℝ) + 1)) := by
      intro s hs
      have hsfl : ⌊s⌋ = k := Int.floor_eq_iff.2 ⟨hs.1, by exact_mod_cast hs.2⟩
      have hsfr : Int.fract s = s - k := by rw [Int.fract, hsfl]
      simp [dy, hsfl, hsfr]
    have hcongr_uIoc : EqOn dy (fun s ↦ μ ^ k • w (s - k)) (uIoc (k : ℝ) x) := by
      intro s hs
      rw [uIoc_of_le hx.1.le] at hs
      exact hcongr ⟨hs.1.le, hs.2.trans_lt hx.2⟩
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ hcongr_uIoc hs)]
    rw [intervalIntegral.integral_smul]
    have hcomp := intervalIntegral.integral_comp_sub_right (f := w) (k : ℝ) (a := (k : ℝ)) (b := x)
    simp only [sub_self] at hcomp
    rw [hcomp, hftc 0 (x - k) (left_mem_Icc.2 zero_le_one)
      ⟨sub_nonneg.2 hx.1.le, by linarith [hx.2]⟩]
    simp [y, hfl, hfr, Int.floor_intCast, Int.fract_intCast, smul_sub]
  have hunit : ∫ s in (0 : ℝ)..1, dy s = y 1 - y 0 := by
    have hcongr : EqOn dy w (Ico (0 : ℝ) 1) := fun s hs ↦ by
      have hfl : ⌊s⌋ = 0 := Int.floor_eq_iff.2 ⟨by exact_mod_cast hs.1, by simp [hs.2]⟩
      have hfr : Int.fract s = s := by rw [Int.fract, hfl]; simp
      simp [dy, hfl, hfr]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_ae measurableSet_Ioo
        (Eventually.of_forall fun s hs ↦ hcongr (Ioo_subset_Ico_self hs)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      hftc 0 1 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)]
    have hy0 : y 0 = v 0 := by simp [y]
    have hy1 : y 1 = μ • v 0 := by simp [y]
    rw [hy0, hy1, hv_bc]
  have hy_int_step : ∀ k : ℤ,
      ∫ s in (k : ℝ)..((k : ℝ) + 1), dy s = y ((k : ℝ) + 1) - y (k : ℝ) := by
    intro k
    have hper_zpow : ∀ s : ℝ, dy (s + k) = μ ^ k • dy s := fun s ↦ by
      dsimp [dy]
      rw [Int.floor_add_intCast, Int.fract_add_intCast, zpow_add₀ hμ, mul_comm (μ ^ ⌊s⌋), mul_smul]
    have hy_zpow : ∀ s : ℝ, y (s + k) = μ ^ k • y s := fun s ↦ by
      dsimp [y]
      rw [Int.floor_add_intCast, Int.fract_add_intCast, zpow_add₀ hμ, mul_comm (μ ^ ⌊s⌋), mul_smul]
    have hcomp := intervalIntegral.integral_comp_add_right dy (k : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [zero_add, add_comm (1 : ℝ) (k : ℝ)] at hcomp
    have hcongr : (fun s ↦ dy (s + k)) = fun s ↦ μ ^ k • dy s := funext hper_zpow
    rw [← hcomp, hcongr, intervalIntegral.integral_smul, hunit, smul_sub, ← hy_zpow 0,
      ← hy_zpow 1, zero_add, add_comm (1 : ℝ) (k : ℝ)]
  have hy_all_int : ∀ k : ℤ, ∫ s in (0 : ℝ)..(k : ℝ), dy s = y (k : ℝ) - y 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
        have ih' : ∫ s in (0 : ℝ)..(k : ℝ), dy s = y (k : ℝ) - y 0 := by simpa using ih
        have hstep := hy_int_step k
        push_cast at hstep ⊢
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hdy_cont.1.intervalIntegrable 0 k) (hdy_cont.1.intervalIntegrable k (k + 1)),
          ih', hstep]
        abel
    | pred k ih =>
        have hstep := hy_int_step (-(k : ℤ) - 1)
        have h1 : ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = -(k : ℝ) := by push_cast; ring
        rw [h1] at hstep
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hdy_cont.1.intervalIntegrable (μ := volume) 0 (-(k : ℝ) - 1))
          (hdy_cont.1.intervalIntegrable (μ := volume) (-(k : ℝ) - 1) (-(k : ℝ)))
        have h2 : (-(k : ℝ) - 1) = ((-(k : ℤ) - 1 : ℤ) : ℝ) := by push_cast; ring
        rw [← h2] at hstep
        push_cast at ih ⊢
        calc
          ∫ (s : ℝ) in 0..(-↑k - 1), dy s
              = (∫ (x : ℝ) in 0..(-↑k), dy x) - ∫ (s : ℝ) in (-↑k - 1)..(-↑k), dy s :=
              eq_sub_of_add_eq hadd
          _ = (y (-↑k) - y 0) - (y (-↑k) - y (-↑k - 1)) := by
              rw [show (∫ (x : ℝ) in 0..(-↑k), dy x) = y (-↑k) - y 0 from ih, hstep]
          _ = y (-↑k - 1) - y 0 := by abel
  have hy_ftc : ∀ x : ℝ, ∫ s in (0 : ℝ)..x, dy s = y x - y 0 := by
    intro x
    by_cases hx_int : x = ⌊x⌋
    · rw [hx_int]; exact hy_all_int ⌊x⌋
    · have hlt : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) fun h ↦ hx_int h.symm
      have hmem : x ∈ Ioo (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) := ⟨hlt, Int.lt_floor_add_one x⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hdy_cont.1.intervalIntegrable 0 ⌊x⌋) (hdy_cont.1.intervalIntegrable ⌊x⌋ x),
        hy_all_int ⌊x⌋, hy_Ioo ⌊x⌋ x hmem]
      abel
  intro x
  have hderiv := intervalIntegral.integral_hasDerivAt_right (hdy_cont.1.intervalIntegrable 0 x)
    (hdy_cont.1.stronglyMeasurableAtFilter volume (𝓝 x)) hdy_cont.1.continuousAt
  have hy_eq : y = fun t ↦ y 0 + ∫ s in (0 : ℝ)..t, dy s := by
    ext t
    rw [hy_ftc t, add_sub_cancel]
  rw [hy_eq]
  simpa using hderiv.const_add (y 0)

/-- Equivalence between `L²((0, 1); ℂᵐ)` eigenpairs of `quasiperiodicDiffOp P hP_cont t` and
global `e^{it}`-quasiperiodic classical solutions `y ∈ solSubmodule P lam`. -/
theorem isEigenpair_quasiperiodicDiffOp_iff {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    (hn : 0 < n) (t lam : ℂ) (f : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    (∃ hf : f ∈ (quasiperiodicDiffOp P hP_cont t).domain,
        quasiperiodicDiffOp P hP_cont t ⟨f, hf⟩ = lam • f) ↔
      ∃ y : ℝ → Vec m, y ∈ solSubmodule P lam ∧
        (∀ x : ℝ, y (x + 1) = Complex.exp (Complex.I * t) • y x) ∧
        (f : ℝ → Vec m) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] y := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  let μ := Complex.exp (Complex.I * t)
  have hμ : μ ≠ 0 := Complex.exp_ne_zero _
  constructor
  · rintro ⟨hf, heig⟩
    let u : quasiperiodicDomain n m t := ⟨f, hf⟩
    let v : Fin n → ℝ → Vec m := fun k ↦ quasiperiodicRep n m t k u
    have hv_cont : ∀ k : Fin n, ContinuousOn (v k) (Icc 0 1) :=
      fun k ↦ continuousOn_quasiperiodicRep n m t k u
    have hv_ae : ∀ k : Fin n,
        (quasiperiodicWeakDeriv n m t k.castSucc u : ℝ → Vec m) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) 1)] v k :=
      fun k ↦ quasiperiodicWeakDeriv_ae_eq_quasiperiodicRep n m t k u
    have hv_bc : ∀ k : Fin n, v k 1 = μ • v k 0 :=
      fun k ↦ quasiperiodicRep_one n m t k u
    let w_n : ℝ → Vec m := fun x ↦ (-Complex.I) ^ n •
      (lam • v ⟨0, hn⟩ x - ∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (v r x))
    have hw_n_cont : ContinuousOn w_n (Icc 0 1) := by
      refine (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (-Complex.I) ^ n) (Icc 0 1)).smul
        (((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ lam) (Icc 0 1)).smul
          (hv_cont ⟨0, hn⟩)).sub ?_)
      refine continuousOn_finsetSum Finset.univ fun r _ ↦
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ Complex.I ^ (r : ℕ)) (Icc 0 1)).smul ?_
      exact (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Vec m) (F := Vec m)
        ).continuous.comp_continuousOn ((continuous_matCLM.comp (hP_cont r.rev)).continuousOn.prodMk
          (hv_cont r))
    have hwn_ae :
        (quasiperiodicWeakDeriv n m t ⟨n, Nat.lt_succ_self n⟩ u : ℝ → Vec m) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) 1)] w_n := by
      have h1 := coeFn_quasiperiodicDiffOp_ae P hP_cont t ⟨f, hf⟩
      have h2 : (quasiperiodicDiffOp P hP_cont t ⟨f, hf⟩ : ℝ → Vec m) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ lam • f x := by
        rw [heig]
        exact Lp.coeFn_smul lam f
      have h0 : (f : ℝ → Vec m) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v ⟨0, hn⟩ := by
        have h0' := hv_ae ⟨0, hn⟩
        rwa [show (⟨0, hn⟩ : Fin n).castSucc = 0 from rfl, quasiperiodicWeakDeriv_zero] at h0'
      have hae_r : ∀ r : Fin n,
          (quasiperiodicWeakDeriv n m t r.castSucc u : ℝ → Vec m) =ᵐ[
            volume.restrict (Ioo (0 : ℝ) 1)] v r := hv_ae
      filter_upwards [h1, h2, h0, ae_all_iff.2 hae_r] with x hx1 hx2 hx0 hxr
      have hx_eq : Complex.I ^ n •
          (quasiperiodicWeakDeriv n m t ⟨n, Nat.lt_succ_self n⟩ u : ℝ → Vec m) x +
          ∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (v r x) = lam • v ⟨0, hn⟩ x := by
        rw [← hx0, ← hx2, hx1]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hxr r]
      exact (eq_inv_I_pow_smul_iff n _ _).mp (eq_sub_of_add_eq hx_eq)
    have hw_n_bc : w_n 1 = μ • w_n 0 := by
      dsimp only [w_n]
      rw [hv_bc ⟨0, hn⟩]
      have hsum1 :
          ∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev 1) (v r 1) =
            μ • ∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev 0) (v r 0) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hper0 : P r.rev 1 = P r.rev 0 := (hP_per r.rev).eq
        rw [hper0, hv_bc r, map_smul, smul_comm (Complex.I ^ (r : ℕ)) μ]
      rw [hsum1, smul_comm lam μ, ← smul_sub, smul_comm ((-Complex.I) ^ n) μ]
    let d_fn : Fin (n + 1) → ℝ → Vec m := Fin.snoc v w_n
    have hd_cont : ∀ k : Fin (n + 1), ContinuousOn (d_fn k) (Icc 0 1) := fun k ↦ by
      induction k using Fin.lastCases with
      | last => simpa [d_fn] using hw_n_cont
      | cast j => simpa [d_fn] using hv_cont j
    have hd_bc : ∀ k : Fin (n + 1), d_fn k 1 = μ • d_fn k 0 := fun k ↦ by
      induction k using Fin.lastCases with
      | last => simpa [d_fn] using hw_n_bc
      | cast j => simpa [d_fn] using hv_bc j
    have hd_ae : ∀ k : Fin (n + 1),
        (quasiperiodicWeakDeriv n m t k u : ℝ → Vec m) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) 1)] d_fn k := fun k ↦ by
      induction k using Fin.lastCases with
      | last =>
          have hlast : Fin.last n = ⟨n, Nat.lt_succ_self n⟩ := rfl
          have hsnoc : d_fn (Fin.last n) = w_n := by simp [d_fn]
          rw [hlast] at hsnoc ⊢
          rw [hsnoc]
          exact hwn_ae
      | cast j => simpa [d_fn] using hv_ae j
    have hd_ftc : ∀ k : Fin n, ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
        ∫ s in a..b, d_fn k.succ s = d_fn k.castSucc b - d_fn k.castSucc a := by
      intro k a b ha hb
      have hw_k := quasiperiodicWeakDeriv_hasWeakLineDerivOn n m t u k
      have hw_k' := (hw_k.congr_ae (hd_ae k.castSucc)).congr_ae_deriv (hd_ae k.succ)
      have hint_succ : IntegrableOn (d_fn k.succ) (Ioo 0 1) volume :=
        ((hd_cont k.succ).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      exact hw_k'.integral_eq_sub hint_succ (hd_cont k.castSucc) EventuallyEq.rfl ha hb
    let Y : Fin (n + 1) → ℝ → Vec m := fun k x ↦ μ ^ ⌊x⌋ • d_fn k (Int.fract x)
    have hY_per : ∀ k : Fin (n + 1), ∀ x : ℝ, Y k (x + 1) = μ • Y k x := fun k ↦
      (continuous_quasiperiodic_glue (hd_cont k) (hd_bc k) hμ).2
    have hY_deriv : ∀ k : Fin n, ∀ x : ℝ, HasDerivAt (Y k.castSucc) (Y k.succ x) x :=
      fun k x ↦ hasDerivAt_quasiperiodic_glue (hd_cont k.castSucc) (hd_cont k.succ)
        (hd_bc k.castSucc) (hd_bc k.succ) hμ (hd_ftc k) x
    have hY_iter : ∀ k : Fin (n + 1), iteratedDeriv (k : ℕ) (Y 0) = Y k := by
      intro k
      rcases k with ⟨k, hk⟩
      induction k with
      | zero =>
          ext x
          simp [iteratedDeriv_zero]
      | succ k ih =>
          have hk' : k < n := Nat.lt_of_succ_lt_succ hk
          have ih' := ih (Nat.lt_of_succ_lt hk)
          have hderiv_k : ∀ x : ℝ,
              HasDerivAt (Y ⟨k, Nat.lt_of_succ_lt hk⟩) (Y ⟨k + 1, hk⟩ x) x :=
            hY_deriv ⟨k, hk'⟩
          funext x
          rw [iteratedDeriv_succ, ih']
          exact (hderiv_k x).deriv
    refine ⟨Y 0, mem_solSubmodule_iff.mpr (isODESolution_iff.mpr ⟨fun k ↦ ?_, fun x ↦ ?_⟩),
        hY_per 0, ?_⟩
    · have hYk : iteratedDeriv (k : ℕ) (Y 0) = Y k.castSucc := hY_iter k.castSucc
      rw [hYk]
      exact fun x ↦ (hY_deriv k x).differentiableAt
    · have hYn : iteratedDeriv n (Y 0) x = Y ⟨n, Nat.lt_succ_self n⟩ x :=
        congrFun (hY_iter ⟨n, Nat.lt_succ_self n⟩) x
      have hYr : ∀ r : Fin n, iteratedDeriv (r : ℕ) (Y 0) x = Y r.castSucc x :=
        fun r ↦ congrFun (hY_iter r.castSucc) x
      have hd_last : d_fn ⟨n, Nat.lt_succ_self n⟩ = w_n := by
        have hlast : Fin.last n = ⟨n, Nat.lt_succ_self n⟩ := rfl
        rw [← hlast]
        simp [d_fn]
      have hd_cast : ∀ r : Fin n, d_fn r.castSucc = v r := fun r ↦ by simp [d_fn]
      have hd0 : d_fn 0 = v ⟨0, hn⟩ := by
        change d_fn (⟨0, hn⟩ : Fin n).castSucc = v ⟨0, hn⟩
        exact hd_cast ⟨0, hn⟩
      have hP_fract : ∀ r : Fin n, P r.rev x = P r.rev (Int.fract x) := fun r ↦ by
        rw [Int.fract, ← (hP_per r.rev).sub_int_mul_eq ⌊x⌋, mul_one]
      rw [diffExpr_def, hYn]
      simp only [hYr, Y, hd_last, hd_cast]
      have hterm :
          Complex.I ^ n • (μ ^ ⌊x⌋ • w_n (Int.fract x)) =
            μ ^ ⌊x⌋ • (lam • v ⟨0, hn⟩ (Int.fract x) -
              ∑ r : Fin n, Complex.I ^ (r : ℕ) •
                matCLM (P r.rev (Int.fract x)) (v r (Int.fract x))) := by
        rw [smul_comm (Complex.I ^ n) (μ ^ ⌊x⌋)]
        congr 1
        dsimp only [w_n]
        exact inv_I_pow_smul n _
      rw [hterm, smul_sub, Finset.smul_sum]
      have hsum_eq :
          ∑ r : Fin n, Complex.I ^ (r : ℕ) •
              matCLM (P r.rev x) (μ ^ ⌊x⌋ • v r (Int.fract x)) =
            ∑ r : Fin n, μ ^ ⌊x⌋ • (Complex.I ^ (r : ℕ) •
              matCLM (P r.rev (Int.fract x)) (v r (Int.fract x))) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hP_fract r, map_smul, smul_comm]
      rw [hsum_eq, sub_add_cancel, hd0, smul_comm]
    · have h0_ae : (f : ℝ → Vec m) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] Y 0 := by
        have hf_v : (f : ℝ → Vec m) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v ⟨0, hn⟩ := by
          have hv0 := hv_ae ⟨0, hn⟩
          rwa [show (⟨0, hn⟩ : Fin n).castSucc = 0 from rfl, quasiperiodicWeakDeriv_zero] at hv0
        filter_upwards [hf_v, ae_restrict_mem measurableSet_Ioo] with x hx hxI
        have hfl : ⌊x⌋ = 0 :=
          Int.floor_eq_iff.2 ⟨by exact_mod_cast hxI.1.le, by simp [hxI.2]⟩
        have hfr : Int.fract x = x := by rw [Int.fract, hfl]; simp
        have hd0 : d_fn 0 = v ⟨0, hn⟩ := by
          dsimp only [d_fn, Fin.snoc]
          split_ifs with h
          · rfl
          · exact absurd hn (by simpa using h)
        simpa [Y, hfl, hfr, hd0] using hx
      exact h0_ae
  · rintro ⟨y, hy_sol, hy_per, hy_ae⟩
    rw [mem_solSubmodule_iff, isODESolution_iff] at hy_sol
    have hy_cont_k : ∀ k : Fin (n + 1), Continuous (iteratedDeriv (k : ℕ) y) := fun k ↦ by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with hk_lt | hk_eq
      · exact (hy_sol.1 ⟨k.val, hk_lt⟩).continuous
      · have hk_eq' : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk_eq
        rw [hk_eq']
        have h_ode : iteratedDeriv n y = fun x ↦ (-Complex.I) ^ n •
            (lam • y x - ∑ r : Fin n, Complex.I ^ (r : ℕ) •
              matCLM (P r.rev x) (iteratedDeriv (r : ℕ) y x)) := by
          funext x
          have hode_x := hy_sol.2 x
          rw [diffExpr_def] at hode_x
          exact (eq_inv_I_pow_smul_iff n _ _).mp (eq_sub_of_add_eq hode_x)
        rw [h_ode]
        have hy0_cont : Continuous y := by
          simpa [iteratedDeriv_zero] using (hy_sol.1 ⟨0, hn⟩).continuous
        refine (continuous_const : Continuous (fun _ : ℝ ↦ (-Complex.I) ^ n)).smul
          (((continuous_const : Continuous (fun _ : ℝ ↦ lam)).smul hy0_cont).sub ?_)
        refine continuous_finsetSum Finset.univ fun r _ ↦
          (continuous_const : Continuous (fun _ : ℝ ↦ Complex.I ^ (r : ℕ))).smul ?_
        exact (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Vec m) (F := Vec m)
          ).continuous.comp ((continuous_matCLM.comp (hP_cont r.rev)).prodMk
            (hy_sol.1 r).continuous)
    have hmem_k : ∀ k : Fin (n + 1),
        MemLp (iteratedDeriv (k : ℕ) y) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := fun k ↦
      ContinuousOn.memLp_restrict_of_subset_isCompact (hy_cont_k k).continuousOn
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
    let d : Fin (n + 1) → Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      fun k ↦ (hmem_k k).toLp (iteratedDeriv (k : ℕ) y)
    have hd0 : d 0 = f := by
      apply Lp.ext
      exact (hmem_k 0).coeFn_toLp.trans hy_ae.symm
    have hd_weak : ∀ k : Fin n, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
        (d k.castSucc) (d k.succ) 1 := fun k ↦ by
      have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
          (iteratedDeriv (k : ℕ) y) (iteratedDeriv (k.val + 1) y) 1 := by
        refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
          ((hy_cont_k k.castSucc).locallyIntegrable.locallyIntegrableOn _)
          ((hy_cont_k k.succ).locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ ?_
        rw [iteratedDeriv_succ]
        simpa using (hy_sol.1 k x).hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
      exact (hweak.congr_ae (hmem_k k.castSucc).coeFn_toLp.symm).congr_ae_deriv
        (hmem_k k.succ).coeFn_toLp.symm
    have hy_per_k : ∀ k : ℕ, ∀ x : ℝ,
        iteratedDeriv k y (x + 1) = μ • iteratedDeriv k y x := by
      intro k
      induction k with
      | zero => simpa [iteratedDeriv_zero] using hy_per
      | succ k ih =>
          intro x
          have hcomp : (fun z ↦ iteratedDeriv k y (z + 1)) = fun z ↦ μ • iteratedDeriv k y z :=
            funext ih
          have hd_comp : deriv (fun z ↦ iteratedDeriv k y (z + 1)) x =
              deriv (iteratedDeriv k y) (x + 1) := deriv_comp_add_const _ 1 x
          have hd_smul : deriv (fun z ↦ μ • iteratedDeriv k y z) x =
              μ • deriv (iteratedDeriv k y) x := deriv_const_smul_field μ _
          rw [iteratedDeriv_succ, ← hd_comp, hcomp, hd_smul]
    have hdom : f ∈ (quasiperiodicDiffOp P hP_cont t).domain := by
      refine ⟨d, hd0, hd_weak, fun k ↦ iteratedDeriv (k : ℕ) y,
        fun k ↦ (hy_cont_k k.castSucc).continuousOn,
        fun k ↦ (hmem_k k.castSucc).coeFn_toLp,
        fun k ↦ by simpa using hy_per_k k.val 0⟩
    refine ⟨hdom, ?_⟩
    apply Lp.ext
    have h1 := coeFn_quasiperiodicDiffOp_ae P hP_cont t ⟨f, hdom⟩
    have hwd : ∀ k : Fin (n + 1),
        (quasiperiodicWeakDeriv n m t k ⟨f, hdom⟩ : ℝ → Vec m) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) 1)] iteratedDeriv (k : ℕ) y := fun k ↦ by
      rw [quasiperiodicWeakDeriv_eq ⟨f, hdom⟩ hd0 hd_weak k]
      exact (hmem_k k).coeFn_toLp
    filter_upwards [h1, ae_all_iff.2 hwd, Lp.coeFn_smul lam f, hy_ae] with x hx1 hdx hsmul hyx
    rw [hx1, hsmul, Pi.smul_apply, hyx]
    have h_ode := hy_sol.2 x
    rw [diffExpr_def] at h_ode
    rw [← h_ode]
    congr 1
    · rw [hdx ⟨n, Nat.lt_succ_self n⟩]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      simpa only [Fin.val_castSucc] using
        congrArg (fun v ↦ Complex.I ^ (r : ℕ) • matCLM (P r.rev x) v) (hdx r.castSucc)

/-- **Bloch-Floquet representation**: a function `y : ℝ → Vec m` is `e^{it}`-quasiperiodic
(`∀ x, y (x + 1) = e^{it} • y x`) if and only if `y x = e^{itx} • p x` for a `1`-periodic
function `p : ℝ → Vec m` (namely `p x = e^{-itx} • y x`). -/
theorem quasiperiodic_iff_exists_periodic {m : ℕ} (t : ℂ) (y : ℝ → Vec m) :
    (∀ x : ℝ, y (x + 1) = Complex.exp (Complex.I * t) • y x) ↔
      ∃ p : ℝ → Vec m, Function.Periodic p 1 ∧
        ∀ x : ℝ, y x = Complex.exp (Complex.I * t * x) • p x := by
  constructor
  · intro hy
    refine ⟨fun x ↦ Complex.exp (-(Complex.I * t * x)) • y x, fun x ↦ ?_, fun x ↦ ?_⟩
    · dsimp only
      have hexp : Complex.exp (-(Complex.I * t * ↑(x + 1))) =
          Complex.exp (-(Complex.I * t * ↑x)) * Complex.exp (-(Complex.I * t)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp, hy x, smul_smul, mul_assoc, ← Complex.exp_add]
      simp
    · rw [smul_smul, ← Complex.exp_add]
      simp
  · rintro ⟨p, hp_per, hy_eq⟩ x
    rw [hy_eq (x + 1), hy_eq x, hp_per x, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring

end Papers.arxiv_2303_08703

end
