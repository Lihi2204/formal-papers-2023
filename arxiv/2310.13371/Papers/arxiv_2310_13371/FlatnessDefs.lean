/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Hartl, Conrad Gstöttner, Bernd Kolar,
   Markus Schöberl, "Exact Linearization of Minimally Underactuated Configuration Flat
   Lagrangian Control Systems by Quasi-Static Feedback of Classical States", arXiv:2310.13371,
   https://arxiv.org/abs/2310.13371, DOI: https://doi.org/10.1016/j.ifacol.2024.08.290. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13371.MechanicalControl

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Differential Flatness and Quasi-Static Feedback of Classical States

This module formalizes Section 3.1 (`\label{sec_4}`: Definition 1, differential independence of
flat-output prolongations, and Corollary 1) of `main.tex`
(`arXiv:2310.13371v1`, Hartl–Gstöttner–Kolar–Schöberl).

## Main declarations

* `Papers.arxiv_2310_13371.natToIntMultiIndex`, `Papers.arxiv_2310_13371.subOneIntMultiIndex`,
  `Papers.arxiv_2310_13371.subTwoIntMultiIndex`, `Papers.arxiv_2310_13371.subIntMultiIndex`,
  `Papers.arxiv_2310_13371.subSubOneIntMultiIndex`: multi-index jet bound conversions and
  continuous linear jet splittings (`jetSplitSubOneCLE`, `jetSplitNatCLE`).
* `Papers.arxiv_2310_13371.IsFlatParameterizationOn`,
  `Papers.arxiv_2310_13371.IsFlatParameterizationOn.hasDerivAt_state`,
  `Papers.arxiv_2310_13371.IsMinimalFlatOrder`,
  `Papers.arxiv_2310_13371.DifferentiallyIndependentProlongationsOn`,
  `differentiallyIndependentProlongationsOn_of_leftInv`: Definition 1 and differential
  independence of prolongations.
* `Papers.arxiv_2310_13371.partialJacLower`, `Papers.arxiv_2310_13371.squarePartialJacLower`,
  `Papers.arxiv_2310_13371.stateAndUpperJetMap`,
  `Papers.arxiv_2310_13371.extendedFeedbackJacobian`,
  `Papers.arxiv_2310_13371.reindex_extendedFeedbackJacobian_eq_fromBlocks`,
  `Papers.arxiv_2310_13371.linearIndependent_extendedFeedbackJacobian_iff`: genuine coordinate
  Jacobian of `(F_x(y_{[0, R-1]}), y_{[κ, B_ext]})` and its block-triangular reduction.
* `Papers.arxiv_2310_13371.exists_quasiStaticFeedbackLaw`,
  `Papers.arxiv_2310_13371.closedLoop_trajectory_of_quasiStaticFeedback`,
  `Papers.arxiv_2310_13371.isUnit_squarePartialJacLower_of_localInverse`,
  `quasiStaticFeedback_iff`: two-sided Corollary 1 with local uniqueness and closed-loop
  trajectory compatibility.

## Source correspondence

Corresponds to Section 3.1 of `main.tex` (`arXiv:2310.13371v1`):
* `\label{def_1}`, `\label{para_map_def}`: `IsFlatParameterizationOn`, `IsMinimalFlatOrder`,
  `DifferentiallyIndependentProlongationsOn`, `differentiallyIndependentProlongationsOn_of_leftInv`.
* `\label{cor_1}`, `\label{input_output}`: `partialJacLower`, `squarePartialJacLower`,
  `stateAndUpperJetMap`, `extendedFeedbackJacobian`,
  `linearIndependent_extendedFeedbackJacobian_iff`, `exists_quasiStaticFeedbackLaw`,
  `closedLoop_trajectory_of_quasiStaticFeedback`, `isUnit_squarePartialJacLower_of_localInverse`,
  `quasiStaticFeedback_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_13371

open Dynamics Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Multi-Index Conversions and Jet Splittings -/

section MultiIndexHelpers

/-- Cast a natural-number multi-index `R : Fin m → ℕ` to `Fin m → ℤ`. -/
def natToIntMultiIndex {m : ℕ} (R : Fin m → ℕ) : Fin m → ℤ := fun j ↦ (R j : ℤ)

lemma natToIntMultiIndex_def {m : ℕ} (R : Fin m → ℕ) :
    natToIntMultiIndex R = fun j ↦ (R j : ℤ) := rfl

@[simp, grind =] theorem natToIntMultiIndex_apply {m : ℕ} (R : Fin m → ℕ) (j : Fin m) :
    natToIntMultiIndex R j = (R j : ℤ) := rfl

/-- Integer upper bound `R - 1` associated with a multi-index `R : Fin m → ℕ`. -/
def subOneIntMultiIndex {m : ℕ} (R : Fin m → ℕ) : Fin m → ℤ := fun j ↦ (R j : ℤ) - 1

lemma subOneIntMultiIndex_def {m : ℕ} (R : Fin m → ℕ) :
    subOneIntMultiIndex R = fun j ↦ (R j : ℤ) - 1 := rfl

@[simp, grind =] theorem subOneIntMultiIndex_apply {m : ℕ} (R : Fin m → ℕ) (j : Fin m) :
    subOneIntMultiIndex R j = (R j : ℤ) - 1 := rfl

/-- Integer upper bound `R - 2` associated with a multi-index `R : Fin m → ℕ`. -/
def subTwoIntMultiIndex {m : ℕ} (R : Fin m → ℕ) : Fin m → ℤ := fun j ↦ (R j : ℤ) - 2

lemma subTwoIntMultiIndex_def {m : ℕ} (R : Fin m → ℕ) :
    subTwoIntMultiIndex R = fun j ↦ (R j : ℤ) - 2 := rfl

@[simp, grind =] theorem subTwoIntMultiIndex_apply {m : ℕ} (R : Fin m → ℕ) (j : Fin m) :
    subTwoIntMultiIndex R j = (R j : ℤ) - 2 := rfl

/-- Integer difference multi-index `R - κ` for `R κ : Fin m → ℕ`. -/
def subIntMultiIndex {m : ℕ} (R κ : Fin m → ℕ) : Fin m → ℤ := fun j ↦ (R j : ℤ) - (κ j : ℤ)

lemma subIntMultiIndex_def {m : ℕ} (R κ : Fin m → ℕ) :
    subIntMultiIndex R κ = fun j ↦ (R j : ℤ) - (κ j : ℤ) := rfl

@[simp, grind =] theorem subIntMultiIndex_apply {m : ℕ} (R κ : Fin m → ℕ) (j : Fin m) :
    subIntMultiIndex R κ j = (R j : ℤ) - (κ j : ℤ) := rfl

/-- Integer difference multi-index `R - κ - 1` for `R κ : Fin m → ℕ`. -/
def subSubOneIntMultiIndex {m : ℕ} (R κ : Fin m → ℕ) : Fin m → ℤ :=
  fun j ↦ (R j : ℤ) - (κ j : ℤ) - 1

lemma subSubOneIntMultiIndex_def {m : ℕ} (R κ : Fin m → ℕ) :
    subSubOneIntMultiIndex R κ = fun j ↦ (R j : ℤ) - (κ j : ℤ) - 1 := rfl

@[simp, grind =] theorem subSubOneIntMultiIndex_apply {m : ℕ} (R κ : Fin m → ℕ) (j : Fin m) :
    subSubOneIntMultiIndex R κ j = (R j : ℤ) - (κ j : ℤ) - 1 := rfl

lemma subTwoIntMultiIndex_le_subOne {m : ℕ} (R : Fin m → ℕ) :
    subTwoIntMultiIndex R ≤ subOneIntMultiIndex R := fun j ↦ by
  simp only [subTwoIntMultiIndex_apply, subOneIntMultiIndex_apply]; omega

lemma subOneIntMultiIndex_le_nat {m : ℕ} (R : Fin m → ℕ) :
    subOneIntMultiIndex R ≤ natToIntMultiIndex R := fun j ↦ by
  simp only [subOneIntMultiIndex_apply, natToIntMultiIndex_apply]; omega

lemma subTwoIntMultiIndex_le_nat {m : ℕ} (R : Fin m → ℕ) :
    subTwoIntMultiIndex R ≤ natToIntMultiIndex R :=
  le_trans (subTwoIntMultiIndex_le_subOne R) (subOneIntMultiIndex_le_nat R)

lemma subSubOneIntMultiIndex_le_sub {m : ℕ} (R κ : Fin m → ℕ) :
    subSubOneIntMultiIndex R κ ≤ subIntMultiIndex R κ := fun j ↦ by
  simp only [subSubOneIntMultiIndex_apply, subIntMultiIndex_apply]; omega

lemma subOneIntMultiIndex_add_one_le {m : ℕ} (R : Fin m → ℕ) :
    subOneIntMultiIndex R + 1 ≤ natToIntMultiIndex R := fun j ↦ by
  simp only [Pi.add_apply, Pi.one_apply, subOneIntMultiIndex_apply, natToIntMultiIndex_apply]
  omega

lemma subTwoIntMultiIndex_add_one_le {m : ℕ} (R : Fin m → ℕ) :
    subTwoIntMultiIndex R + 1 ≤ subOneIntMultiIndex R := fun j ↦ by
  simp only [Pi.add_apply, Pi.one_apply, subTwoIntMultiIndex_apply, subOneIntMultiIndex_apply]
  omega

lemma subOneIntMultiIndex_le_of_le {m : ℕ} {R κ : Fin m → ℕ} (hκ : κ ≤ R) :
    subOneIntMultiIndex κ ≤ subOneIntMultiIndex R := fun j ↦
  sub_le_sub_right (Nat.cast_le.mpr (hκ j)) 1

lemma subOneIntMultiIndex_le_nat_of_le {m : ℕ} {R κ : Fin m → ℕ} (hκ : κ ≤ R) :
    subOneIntMultiIndex κ ≤ natToIntMultiIndex R :=
  le_trans (subOneIntMultiIndex_le_of_le hκ) (subOneIntMultiIndex_le_nat R)

lemma kappa_sub_one_le_subOne {m : ℕ} {R κ : Fin m → ℕ} (hκ : κ ≤ R) (j : Fin m) :
    (κ j : ℤ) - 1 ≤ subOneIntMultiIndex R j :=
  sub_le_sub_right (Nat.cast_le.mpr (hκ j)) 1

lemma kappa_sub_one_le_nat {m : ℕ} {R κ : Fin m → ℕ} (hκ : κ ≤ R) (j : Fin m) :
    (κ j : ℤ) - 1 ≤ natToIntMultiIndex R j :=
  le_trans (sub_le_self _ zero_le_one) (Nat.cast_le.mpr (hκ j))

/-- Coordinate gradient of a single jet coordinate projection `Z ↦ Z p₀`. -/
theorem coordGrad_proj_jetIdx {m : ℕ} {A : Fin m → ℕ} {B : Fin m → ℤ}
    (p₀ : JetIdx A B) (Z₀ : JetSpace A B) :
    AdjointSensitivity.coordGrad (fun Z : JetSpace A B ↦ Z p₀) Z₀ =
      Pi.single p₀ (1 : ℝ) := by
  ext p
  let pr : JetSpace A B →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIdx A B ↦ ℝ) p₀
  rw [AdjointSensitivity.coordGrad_apply]
  change fderiv ℝ pr Z₀ (Pi.single (M := fun _ ↦ ℝ) p (1 : ℝ)) = _
  rw [ContinuousLinearMap.fderiv]
  change Pi.single (M := fun _ ↦ ℝ) p (1 : ℝ) p₀ = Pi.single (M := fun _ ↦ ℝ) p₀ (1 : ℝ) p
  simp only [Pi.single_apply, eq_comm]

/-- Local congruence of `jetProlong` when two curves agree on a neighborhood of `t`. -/
theorem jetProlong_congr_nhds {m : ℕ} (A : Fin m → ℕ) (B : Fin m → ℤ)
    {y₁ y₂ : ℝ → Fin m → ℝ} {t : ℝ} (heq : y₁ =ᶠ[𝓝 t] y₂) :
    jetProlong A B y₁ t = jetProlong A B y₂ t := by
  ext p
  rw [jetProlong_apply, jetProlong_apply]
  have hcomp : (fun s ↦ y₁ s p.comp) =ᶠ[𝓝 t] (fun s ↦ y₂ s p.comp) :=
    heq.mono fun s hs ↦ congr_fun hs p.comp
  exact hcomp.iteratedDeriv_eq p.order

/-- Continuous linear splitting of `JetSpace 0 (R - 1)` into lower coordinates `y_{[0, κ - 1]}`
and shifted upper coordinates `w_{[0, R - κ - 1]}` when `κ ≤ R`. -/
def jetSplitSubOneCLE {m : ℕ} (R κ : Fin m → ℕ) (hκ : κ ≤ R) :
    JetSpace 0 (subOneIntMultiIndex R) ≃L[ℝ]
      (JetSpace 0 (subOneIntMultiIndex κ) × JetSpace 0 (subSubOneIntMultiIndex R κ)) :=
  (jetSplitCLE κ (subOneIntMultiIndex R) (kappa_sub_one_le_subOne hκ)).trans
    ((ContinuousLinearEquiv.refl ℝ (JetSpace 0 (subOneIntMultiIndex κ))).prodCongr
      ((jetShiftCLE κ (subOneIntMultiIndex R)).trans
        (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ)
          { toFun := fun p ↦ ⟨p.comp, p.order, p.lower_le, by
              have h := p.order_le
              simp only [subOneIntMultiIndex_apply, subSubOneIntMultiIndex_apply] at h ⊢; omega⟩
            invFun := fun p ↦ ⟨p.comp, p.order, p.lower_le, by
              have h := p.order_le
              simp only [subOneIntMultiIndex_apply, subSubOneIntMultiIndex_apply] at h ⊢; omega⟩
            left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
            right_inv := fun ⟨_, _, _, _⟩ ↦ rfl })))

/-- Continuous linear splitting of `JetSpace 0 R` into lower coordinates `y_{[0, κ - 1]}`
and shifted upper coordinates `w_{[0, R - κ]}` when `κ ≤ R`. -/
def jetSplitNatCLE {m : ℕ} (R κ : Fin m → ℕ) (hκ : κ ≤ R) :
    JetSpace 0 (natToIntMultiIndex R) ≃L[ℝ]
      (JetSpace 0 (subOneIntMultiIndex κ) × JetSpace 0 (subIntMultiIndex R κ)) :=
  (jetSplitCLE κ (natToIntMultiIndex R) (kappa_sub_one_le_nat hκ)).trans
    ((ContinuousLinearEquiv.refl ℝ (JetSpace 0 (subOneIntMultiIndex κ))).prodCongr
      (jetShiftCLE κ (natToIntMultiIndex R)))

@[simp] theorem jetSplitSubOneCLE_symm_apply_of_lt {m : ℕ} (R κ : Fin m → ℕ) (hκ : κ ≤ R)
    (Y_low : JetSpace 0 (subOneIntMultiIndex κ))
    (W_low : JetSpace 0 (subSubOneIntMultiIndex R κ))
    (p : JetIdx 0 (subOneIntMultiIndex R)) (hlt : p.order < κ p.comp) :
    (jetSplitSubOneCLE R κ hκ).symm (Y_low, W_low) p =
      Y_low ⟨p.comp, p.order, Nat.zero_le _, lt_kappa_sub_one_bound hlt⟩ := by
  change (jetSplitCLE κ (subOneIntMultiIndex R) (kappa_sub_one_le_subOne hκ)).symm
    (Y_low, _) p = _
  rw [jetSplitCLE_symm_apply_of_lt κ (subOneIntMultiIndex R) (kappa_sub_one_le_subOne hκ)
    Y_low _ p hlt]; rfl

@[simp] theorem jetSplitSubOneCLE_symm_apply_of_le {m : ℕ} (R κ : Fin m → ℕ) (hκ : κ ≤ R)
    (Y_low : JetSpace 0 (subOneIntMultiIndex κ))
    (W_low : JetSpace 0 (subSubOneIntMultiIndex R κ))
    (p : JetIdx 0 (subOneIntMultiIndex R)) (hle : κ p.comp ≤ p.order) :
    (jetSplitSubOneCLE R κ hκ).symm (Y_low, W_low) p =
      W_low ⟨p.comp, p.order - κ p.comp, Nat.zero_le _, by
        have hb := p.order_le
        simp only [subOneIntMultiIndex_apply, subSubOneIntMultiIndex_apply] at hb ⊢; omega⟩ := by
  change (jetSplitCLE κ (subOneIntMultiIndex R) (kappa_sub_one_le_subOne hκ)).symm
    (Y_low, _) p = _
  rw [jetSplitCLE_symm_apply_of_le κ (subOneIntMultiIndex R) (kappa_sub_one_le_subOne hκ)
    Y_low _ p hle]; rfl

private lemma iteratedDeriv_add_eq (k n : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv k (iteratedDeriv n f) = iteratedDeriv (n + k) f := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ, ih, ← Nat.add_assoc, ← iteratedDeriv_succ]

/-- Along any curve `y`, prolonging `w := jetSlice y κ` up to order `R - κ` recovers the upper
component of `jetSplitNatCLE R κ hκ (jetProlong 0 R y t)`. -/
theorem jetProlong_jetSlice_eq_jetSplitNatCLE_snd {m : ℕ} (R κ : Fin m → ℕ) (hκ : κ ≤ R)
    (y : ℝ → Fin m → ℝ) (t : ℝ) :
    jetProlong 0 (subIntMultiIndex R κ) (jetSlice y κ) t =
      (jetSplitNatCLE R κ hκ (jetProlong 0 (natToIntMultiIndex R) y t)).2 := by
  ext q
  exact congr_fun (iteratedDeriv_add_eq q.order (κ q.comp) (fun τ ↦ y τ q.comp)) t

/-- Along any curve `y`, prolonging `w := jetSlice y κ` up to order `R - κ - 1` recovers the upper
component of `jetSplitSubOneCLE R κ hκ (jetProlong 0 (R - 1) y t)`. -/
theorem jetProlong_jetSlice_eq_jetSplitSubOneCLE_snd {m : ℕ} (R κ : Fin m → ℕ) (hκ : κ ≤ R)
    (y : ℝ → Fin m → ℝ) (t : ℝ) :
    jetProlong 0 (subSubOneIntMultiIndex R κ) (jetSlice y κ) t =
      (jetSplitSubOneCLE R κ hκ (jetProlong 0 (subOneIntMultiIndex R) y t)).2 := by
  ext q
  exact congr_fun (iteratedDeriv_add_eq q.order (κ q.comp) (fun τ ↦ y τ q.comp)) t

end MultiIndexHelpers

/-! ### 2. Differential Flatness (Definition 1) -/

section DifferentialFlatness

/-- **Definition 1**: local flat parameterization of a
nonlinear control system `dx/dt = f(x, u)` by an `m`-tuple `y = φ(x, u, u_{[1]}, …)` of flat
outputs with multi-index `R : Fin m → ℕ`, expressing `x = F_x(y_{[0, R-1]})` on `Ω_x` and
`u = F_u(y_{[0, R]})` on `Ω`, compatible with the state-space dynamics and local output recovery.
-/
structure IsFlatParameterizationOn {N m : ℕ}
    (f : (Fin N → ℝ) → (Fin m → ℝ) → (Fin N → ℝ))
    (l_u : ℕ)
    (φ : (Fin N → ℝ) → JetSpace 0 (fun _ : Fin m ↦ (l_u : ℤ)) → (Fin m → ℝ))
    (R : Fin m → ℕ)
    (F_x : JetSpace 0 (subOneIntMultiIndex R) → (Fin N → ℝ))
    (F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin m → ℝ))
    (Ω_x : Set (JetSpace 0 (subOneIntMultiIndex R)))
    (Ω : Set (JetSpace 0 (natToIntMultiIndex R)))
    (Ω_xu : Set ((Fin N → ℝ) × JetSpace 0 (fun _ : Fin m ↦ (l_u : ℤ)))) : Prop where
  isOpen_stateDomain : IsOpen Ω_x
  isOpen_jetDomain : IsOpen Ω
  isOpen_flatOutDomain : IsOpen Ω_xu
  mapsTo_stateDomain : MapsTo (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R)) Ω Ω_x
  contDiffOn_stateParam : ContDiffOn ℝ ∞ F_x Ω_x
  contDiffOn_inputParam : ContDiffOn ℝ ∞ F_u Ω
  contDiffOn_flatOut : ContDiffOn ℝ ∞ (Function.uncurry φ) Ω_xu
  dynamics_compat : ∀ Z ∈ Ω,
    jetTotalDeriv F_x (jetRestrict le_rfl (subOneIntMultiIndex_add_one_le R) Z) =
      f (F_x (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Z)) (F_u Z)
  leftInverse_along_curves : ∀ (y : ℝ → Fin m → ℝ) (t : ℝ),
    ContDiff ℝ ∞ y → jetProlong 0 (natToIntMultiIndex R) y t ∈ Ω →
    (F_x (jetProlong 0 (subOneIntMultiIndex R) y t),
      jetProlong 0 (fun _ : Fin m ↦ (l_u : ℤ))
        (fun s ↦ F_u (jetProlong 0 (natToIntMultiIndex R) y s)) t) ∈ Ω_xu ∧
      (∀ᶠ s in 𝓝 t,
        φ (F_x (jetProlong 0 (subOneIntMultiIndex R) y s))
          (jetProlong 0 (fun _ : Fin m ↦ (l_u : ℤ))
            (fun τ ↦ F_u (jetProlong 0 (natToIntMultiIndex R) y τ)) s) = y s)

/-- Trajectory dynamics theorem for `IsFlatParameterizationOn`: along any smooth output curve `y`
whose prolongation lies in `Ω` at time `t`, `x(s) = F_x(y_{[0, R-1]}(s))` and
`u(s) = F_u(y_{[0, R]}(s))` solve `HasDerivAt x (f (x t) (u t)) t`. -/
theorem IsFlatParameterizationOn.hasDerivAt_state {N m : ℕ}
    {f : (Fin N → ℝ) → (Fin m → ℝ) → (Fin N → ℝ)} {l_u : ℕ}
    {φ : (Fin N → ℝ) → JetSpace 0 (fun _ : Fin m ↦ (l_u : ℤ)) → (Fin m → ℝ)}
    {R : Fin m → ℕ}
    {F_x : JetSpace 0 (subOneIntMultiIndex R) → (Fin N → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin m → ℝ)}
    {Ω_x : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))}
    {Ω_xu : Set ((Fin N → ℝ) × JetSpace 0 (fun _ : Fin m ↦ (l_u : ℤ)))}
    (hflat : IsFlatParameterizationOn f l_u φ R F_x F_u Ω_x Ω Ω_xu)
    {y : ℝ → Fin m → ℝ} {t : ℝ} (hy : ContDiff ℝ ∞ y)
    (hyt : jetProlong 0 (natToIntMultiIndex R) y t ∈ Ω) :
    HasDerivAt (fun s ↦ F_x (jetProlong 0 (subOneIntMultiIndex R) y s))
      (f (F_x (jetProlong 0 (subOneIntMultiIndex R) y t))
        (F_u (jetProlong 0 (natToIntMultiIndex R) y t))) t := by
  have hmem_x : jetProlong 0 (subOneIntMultiIndex R) y t ∈ Ω_x := by
    simpa using hflat.mapsTo_stateDomain hyt
  have hdiff : DifferentiableAt ℝ F_x (jetProlong 0 (subOneIntMultiIndex R) y t) :=
    (hflat.contDiffOn_stateParam.contDiffAt
      (hflat.isOpen_stateDomain.mem_nhds hmem_x)).differentiableAt (by simp)
  have hd : HasDerivAt (fun s ↦ F_x (jetProlong 0 (subOneIntMultiIndex R) y s))
      (jetTotalDeriv F_x
        (jetRestrict le_rfl (subOneIntMultiIndex_add_one_le R)
          (jetProlong 0 (natToIntMultiIndex R) y t))) t := by
    simpa [jetRestrict_jetProlong] using hasDerivAt_comp_jetProlong hy hdiff
  rwa [hflat.dynamics_compat _ hyt, jetRestrict_jetProlong] at hd

/-- **Minimality of the Flat Parameterization Multi-Index** (`main.tex` Section 3.1): at a jet
`Z₀ ∈ Ω`, `R : Fin m → ℕ` is minimal when for every output channel `j : Fin m`, either `1 ≤ R j`
and `y^j_{[R j - 1]}` has a nonzero partial derivative in `F_x`, or `y^j_{[R j]}` has a nonzero
partial derivative in `F_u`. -/
def IsMinimalFlatOrder {N m : ℕ} (R : Fin m → ℕ)
    (F_x : JetSpace 0 (subOneIntMultiIndex R) → (Fin N → ℝ))
    (F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin m → ℝ))
    (Z₀ : JetSpace 0 (natToIntMultiIndex R)) : Prop :=
  ∀ j : Fin m,
    (∃ (h1 : 1 ≤ R j) (i : Fin N),
      AdjointSensitivity.coordJacobian F_x
        (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Z₀) i
        ⟨j, R j - 1, Nat.zero_le _, by simp; omega⟩ ≠ 0) ∨
    (∃ k : Fin m,
      AdjointSensitivity.coordJacobian F_u Z₀ k ⟨j, R j, Nat.zero_le _, by simp⟩ ≠ 0)

@[simp, grind =] theorem isMinimalFlatOrder_iff {N m : ℕ} (R : Fin m → ℕ)
    (F_x : JetSpace 0 (subOneIntMultiIndex R) → (Fin N → ℝ))
    (F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin m → ℝ))
    (Z₀ : JetSpace 0 (natToIntMultiIndex R)) :
    IsMinimalFlatOrder R F_x F_u Z₀ ↔
      ∀ j : Fin m,
        (∃ (h1 : 1 ≤ R j) (i : Fin N),
          AdjointSensitivity.coordJacobian F_x
            (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Z₀) i
            ⟨j, R j - 1, Nat.zero_le _, by simp; omega⟩ ≠ 0) ∨
        (∃ k : Fin m,
          AdjointSensitivity.coordJacobian F_u Z₀ k ⟨j, R j, Nat.zero_le _, by simp⟩ ≠ 0) :=
  Iff.rfl

/-- Differential independence of flat-output prolongations `(φ, φ_{[1]}, …, φ_{[β]})` up to
order `β`: the rows of the coordinate Jacobian of `Φ_[0, β]` are linearly independent over `ℝ`. -/
def DifferentiallyIndependentProlongationsOn {m β : ℕ} {DomIdx : Type*} [DecidableEq DomIdx]
    (Φ_prolong : (DomIdx → ℝ) → JetSpace 0 (fun _ : Fin m ↦ (β : ℤ)))
    (S : Set (DomIdx → ℝ)) : Prop :=
  ∀ z ∈ S, LinearIndependent ℝ
    (fun p : JetIdx 0 (fun _ : Fin m ↦ (β : ℤ)) ↦
      AdjointSensitivity.coordJacobian Φ_prolong z p)

@[simp, grind =] theorem differentiallyIndependentProlongationsOn_iff {m β : ℕ} {DomIdx : Type*}
    [DecidableEq DomIdx]
    (Φ_prolong : (DomIdx → ℝ) → JetSpace 0 (fun _ : Fin m ↦ (β : ℤ)))
    (S : Set (DomIdx → ℝ)) :
    DifferentiallyIndependentProlongationsOn Φ_prolong S ↔
      ∀ z ∈ S, LinearIndependent ℝ
        (fun p : JetIdx 0 (fun _ : Fin m ↦ (β : ℤ)) ↦
          AdjointSensitivity.coordJacobian Φ_prolong z p) :=
  Iff.rfl

private lemma linearIndependent_rows_of_right_inv {α γ : Type*} [Finite α] [Fintype γ]
    [DecidableEq α] {A : Matrix α γ ℝ} {B : Matrix γ α ℝ} (hAB : A * B = 1) :
    LinearIndependent ℝ (fun i : α ↦ A i) := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hvec : Matrix.vecMul c A = 0 := funext fun j ↦ by
    simpa [Matrix.vecMul, dotProduct] using congr_fun hc j
  have h1 : Matrix.vecMul (Matrix.vecMul c A) B = 0 := by rw [hvec, Matrix.zero_vecMul]
  rw [Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one] at h1
  exact congr_fun h1 i

/-- Differential independence of flat-output prolongations up to arbitrary order `β` along any
local right-inverse parameterization `P_prolong` satisfying `Φ_prolong ∘ P_prolong = id` on an
open set `U`. -/
theorem differentiallyIndependentProlongationsOn_of_leftInv {m β : ℕ} {DomIdx : Type*}
    [Fintype DomIdx] [DecidableEq DomIdx]
    {Φ_prolong : (DomIdx → ℝ) → JetSpace 0 (fun _ : Fin m ↦ (β : ℤ))}
    {P_prolong : JetSpace 0 (fun _ : Fin m ↦ (β : ℤ)) → (DomIdx → ℝ)}
    {U : Set (JetSpace 0 (fun _ : Fin m ↦ (β : ℤ)))}
    (hU : IsOpen U) (hP : ContDiffOn ℝ ∞ P_prolong U)
    (hΦ : ContDiffOn ℝ ∞ Φ_prolong (P_prolong '' U)) (hopen : IsOpen (P_prolong '' U))
    (hinv : ∀ Y ∈ U, Φ_prolong (P_prolong Y) = Y) :
    DifferentiallyIndependentProlongationsOn Φ_prolong (P_prolong '' U) := by
  rintro _ ⟨Y, hY, rfl⟩
  have hP_diff := (hP.contDiffAt (hU.mem_nhds hY)).differentiableAt (by simp)
  have hΦ_diff := (hΦ.contDiffAt (hopen.mem_nhds ⟨Y, hY, rfl⟩)).differentiableAt (by simp)
  have hev : (Φ_prolong ∘ P_prolong) =ᶠ[𝓝 Y] id := Filter.Eventually.mono (hU.mem_nhds hY) hinv
  have hcomp := AdjointSensitivity.coordJacobian_comp hP_diff hΦ_diff
  rw [AdjointSensitivity.coordJacobian_congr hev] at hcomp
  have hid : AdjointSensitivity.coordJacobian
      (id : JetSpace 0 (fun _ : Fin m ↦ (β : ℤ)) → JetSpace 0 (fun _ : Fin m ↦ (β : ℤ))) Y = 1 := by
    ext p q; rw [AdjointSensitivity.coordJacobian_apply_eq_fderiv differentiableAt_id,
      (hasFDerivAt_id Y).fderiv, ContinuousLinearMap.id_apply, Pi.single_apply, Matrix.one_apply]
  rw [hid] at hcomp; exact linearIndependent_rows_of_right_inv hcomp.symm

end DifferentialFlatness

/-! ### 3. Quasi-Static Feedback Synthesis and Partial Jacobian Regularity (Corollary 1) -/

section QuasiStaticFeedback

/-- Partial Jacobian matrix `∂_{y_{[0, κ - 1]}} F_x(Z)` of size `N × #κ` extracted from the
full jet Jacobian `coordJacobian F_x Z` when `κ ≤ R`. -/
noncomputable def partialJacLower {N m : ℕ} {R κ : Fin m → ℕ} (hκ : κ ≤ R)
    (F_x : JetSpace 0 (subOneIntMultiIndex R) → (Fin N → ℝ))
    (Z : JetSpace 0 (subOneIntMultiIndex R)) :
    Matrix (Fin N) (JetIdx 0 (subOneIntMultiIndex κ)) ℝ :=
  Matrix.of fun i p ↦
    AdjointSensitivity.coordJacobian F_x Z i
      ⟨p.comp, p.order, p.lower_le, le_trans p.order_le (subOneIntMultiIndex_le_of_le hκ p.comp)⟩

lemma partialJacLower_def {N m : ℕ} {R κ : Fin m → ℕ} (hκ : κ ≤ R)
    (F_x : JetSpace 0 (subOneIntMultiIndex R) → (Fin N → ℝ))
    (Z : JetSpace 0 (subOneIntMultiIndex R)) :
    partialJacLower hκ F_x Z = Matrix.of fun i p ↦
      AdjointSensitivity.coordJacobian F_x Z i
        ⟨p.comp, p.order, p.lower_le,
          le_trans p.order_le (subOneIntMultiIndex_le_of_le hκ p.comp)⟩ := rfl

@[simp, grind =] theorem partialJacLower_apply {N m : ℕ} {R κ : Fin m → ℕ} (hκ : κ ≤ R)
    (F_x : JetSpace 0 (subOneIntMultiIndex R) → (Fin N → ℝ))
    (Z : JetSpace 0 (subOneIntMultiIndex R))
    (i : Fin N) (p : JetIdx 0 (subOneIntMultiIndex κ)) :
    partialJacLower hκ F_x Z i p =
      AdjointSensitivity.coordJacobian F_x Z i
        ⟨p.comp, p.order, p.lower_le,
          le_trans p.order_le (subOneIntMultiIndex_le_of_le hκ p.comp)⟩ := rfl

/-- Canonical bijection `JetIdx 0 (κ - 1) ≃ Fin N` when `multiIndexWeight κ = N`. -/
noncomputable def jetIdxLowerEquivFin (N : ℕ) {m : ℕ} (κ : Fin m → ℕ)
    (hweight : multiIndexWeight κ = N) : JetIdx 0 (subOneIntMultiIndex κ) ≃ Fin N :=
  Fintype.equivFinOfCardEq (by
    change Fintype.card (JetIdx 0 (fun j ↦ (κ j : ℤ) - 1)) = N
    rw [card_jetIdx_zero_sub_one, hweight])

/-- Square `N × N` partial Jacobian `∂_{y_{[0, κ - 1]}} F_x(Z)` when `κ ≤ R` and `#κ = N`. -/
noncomputable def squarePartialJacLower {N m : ℕ} {R κ : Fin m → ℕ} (hκ : κ ≤ R)
    (hweight : multiIndexWeight κ = N)
    (F_x : JetSpace 0 (subOneIntMultiIndex R) → (Fin N → ℝ))
    (Z : JetSpace 0 (subOneIntMultiIndex R)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.reindex (Equiv.refl (Fin N)) (jetIdxLowerEquivFin N κ hweight) (partialJacLower hκ F_x Z)

lemma squarePartialJacLower_def {N m : ℕ} {R κ : Fin m → ℕ} (hκ : κ ≤ R)
    (hweight : multiIndexWeight κ = N)
    (F_x : JetSpace 0 (subOneIntMultiIndex R) → (Fin N → ℝ))
    (Z : JetSpace 0 (subOneIntMultiIndex R)) :
    squarePartialJacLower hκ hweight F_x Z =
      Matrix.reindex (Equiv.refl (Fin N)) (jetIdxLowerEquivFin N κ hweight)
        (partialJacLower hκ F_x Z) := rfl

/-- The combined state-and-upper-jet map `Y_ext ↦ (F_x(Y_ext|_{[0, R-1]}), Y_ext|_{[κ, B_ext]})`
whose differentials are `dx, dφ_{[κ]}, dφ_{[κ+1]}, …, dφ_{[B_ext]}` along the flat
parameterization. -/
noncomputable def stateAndUpperJetMap {N m : ℕ} {R : Fin m → ℕ} (κ : Fin m → ℕ)
    (B_ext : Fin m → ℤ) (hRB : subOneIntMultiIndex R ≤ B_ext)
    (F_x : JetSpace 0 (subOneIntMultiIndex R) → (Fin N → ℝ))
    (Y_ext : JetSpace 0 B_ext) : (Fin N ⊕ JetIdx κ B_ext) → ℝ :=
  Sum.elim (F_x (jetRestrict le_rfl hRB Y_ext))
    (jetRestrict (zero_le_multiIndex κ) le_rfl Y_ext)

/-- Genuine coordinate Jacobian of `stateAndUpperJetMap`, representing the differentials
`dx, dφ_{[κ]}, …, dφ_{[B_ext]}` with respect to `y_{[0, B_ext]}`. -/
noncomputable def extendedFeedbackJacobian {N m : ℕ} {R : Fin m → ℕ} (κ : Fin m → ℕ)
    (B_ext : Fin m → ℤ) (hRB : subOneIntMultiIndex R ≤ B_ext)
    (F_x : JetSpace 0 (subOneIntMultiIndex R) → (Fin N → ℝ))
    (Y_ext : JetSpace 0 B_ext) :
    Matrix (Fin N ⊕ JetIdx κ B_ext) (JetIdx 0 B_ext) ℝ :=
  AdjointSensitivity.coordJacobian (stateAndUpperJetMap κ B_ext hRB F_x) Y_ext

/-- Equivalence partitioning `JetIdx 0 B_ext` into lower indices `Fin N` (via `jetIdxLowerEquivFin`)
and upper indices `JetIdx κ B_ext`. -/
noncomputable def jetIdxSplitEquiv (N : ℕ) {m : ℕ} (κ : Fin m → ℕ)
    (hweight : multiIndexWeight κ = N) (B_ext : Fin m → ℤ)
    (hκB : ∀ j, (κ j : ℤ) - 1 ≤ B_ext j) :
    (Fin N ⊕ JetIdx κ B_ext) ≃ JetIdx 0 B_ext where
  toFun
    | Sum.inl c =>
      let p := (jetIdxLowerEquivFin N κ hweight).symm c
      ⟨p.comp, p.order, Nat.zero_le _, le_trans p.order_le (hκB p.comp)⟩
    | Sum.inr q => ⟨q.comp, q.order, Nat.zero_le _, q.order_le⟩
  invFun p :=
    if hlt : p.order < κ p.comp then
      Sum.inl (jetIdxLowerEquivFin N κ hweight
        ⟨p.comp, p.order, Nat.zero_le _, lt_kappa_sub_one_bound hlt⟩)
    else
      Sum.inr ⟨p.comp, p.order, Nat.le_of_not_lt hlt, p.order_le⟩
  left_inv x := by
    rcases x with c | q
    · dsimp only
      have hlt : ((jetIdxLowerEquivFin N κ hweight).symm c).order <
          κ ((jetIdxLowerEquivFin N κ hweight).symm c).comp := by
        have := ((jetIdxLowerEquivFin N κ hweight).symm c).order_le
        simp only [subOneIntMultiIndex_apply] at this; omega
      simp only [hlt, ↓reduceDIte]
      have hp : (⟨((jetIdxLowerEquivFin N κ hweight).symm c).comp,
          ((jetIdxLowerEquivFin N κ hweight).symm c).order,
          Nat.zero_le _, lt_kappa_sub_one_bound hlt⟩ :
          JetIdx 0 (subOneIntMultiIndex κ)) = (jetIdxLowerEquivFin N κ hweight).symm c :=
        JetIdx.ext rfl rfl
      rw [hp, Equiv.apply_symm_apply]
    · have hnlt : ¬ q.order < κ q.comp := not_lt.mpr q.lower_le
      simp only [hnlt, ↓reduceDIte]
  right_inv p := by
    dsimp only; split_ifs with hlt
    · simp only [Equiv.symm_apply_apply]
    · rfl

private lemma linearIndependent_rows_iff_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : LinearIndependent ℝ (fun i : ι ↦ M i) ↔ IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Fintype.linearIndependent_iff]
  refine ⟨fun hli hdet ↦ ?_, fun hdet c hc ↦ ?_⟩
  · obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    exact hc_ne (funext fun i ↦ hli c (funext fun j ↦ by
      simpa [Matrix.vecMul, dotProduct] using congr_fun hc0 j) i)
  · have hvec : Matrix.vecMul c M = 0 := funext fun j ↦ by
      simpa [Matrix.vecMul, dotProduct] using congr_fun hc j
    have hnot : ¬ ∃ v ≠ 0, Matrix.vecMul v M = 0 := mt Matrix.exists_vecMul_eq_zero_iff.mp hdet
    push Not at hnot; by_contra hne
    exact absurd hvec (hnot c (Function.ne_iff.mpr (not_forall.mp hne)))

/-- Column reindexing of `extendedFeedbackJacobian` by `jetIdxSplitEquiv` yields the block
upper-triangular matrix `fromBlocks (squarePartialJacLower ...) C 0 1`, directly formalizing the
differential elimination in the proof of Corollary 1 and Theorem 4. -/
theorem reindex_extendedFeedbackJacobian_eq_fromBlocks {N m : ℕ} {R κ : Fin m → ℕ}
    (hκ : κ ≤ R) (hweight : multiIndexWeight κ = N)
    (B_ext : Fin m → ℤ) (hRB : subOneIntMultiIndex R ≤ B_ext)
    (hκB : ∀ j, (κ j : ℤ) - 1 ≤ B_ext j)
    {F_x : JetSpace 0 (subOneIntMultiIndex R) → (Fin N → ℝ)} {Y_ext : JetSpace 0 B_ext}
    (hFx : DifferentiableAt ℝ F_x (jetRestrict le_rfl hRB Y_ext)) :
    Matrix.reindex (Equiv.refl (Fin N ⊕ JetIdx κ B_ext))
        (jetIdxSplitEquiv N κ hweight B_ext hκB).symm
        (extendedFeedbackJacobian κ B_ext hRB F_x Y_ext) =
      Matrix.fromBlocks
        (squarePartialJacLower hκ hweight F_x (jetRestrict le_rfl hRB Y_ext))
        (Matrix.of fun i q ↦
          extendedFeedbackJacobian κ B_ext hRB F_x Y_ext (Sum.inl i)
            ⟨q.comp, q.order, Nat.zero_le _, q.order_le⟩)
        0 1 := by
  let res := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl hRB
  ext r c
  rcases r with i | q₁ <;> rcases c with c | q₂
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
      squarePartialJacLower_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, partialJacLower_apply,
      extendedFeedbackJacobian, AdjointSensitivity.coordJacobian_apply,
      AdjointSensitivity.coordJacobian_apply]
    let p := (jetIdxLowerEquivFin N κ hweight).symm c
    have heq_f : (fun Y' ↦ stateAndUpperJetMap κ B_ext hRB F_x Y' (Sum.inl i)) =
        (fun Z ↦ F_x Z i) ∘ res := rfl
    rw [heq_f]
    have hcomp := ((differentiableAt_pi.mp hFx) i).hasFDerivAt.comp Y_ext res.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ (fun Z ↦ F_x Z i) (res Y_ext)
      (res (Pi.single ⟨p.comp, p.order, Nat.zero_le _, le_trans p.order_le (hκB p.comp)⟩ 1)) = _
    rw [jetRestrict_single_of_le hRB p.comp p.order (le_trans p.order_le (hκB p.comp))
      (le_trans p.order_le (subOneIntMultiIndex_le_of_le hκ p.comp))]; rfl
  · rfl
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm,
      extendedFeedbackJacobian, AdjointSensitivity.coordJacobian_apply]
    let p := (jetIdxLowerEquivFin N κ hweight).symm c
    let p₁ : JetIdx 0 B_ext := ⟨q₁.comp, q₁.order, Nat.zero_le _, q₁.order_le⟩
    have heq_f : (fun Y' ↦ stateAndUpperJetMap κ B_ext hRB F_x Y' (Sum.inr q₁)) =
        fun Y' ↦ Y' p₁ := rfl
    rw [heq_f, ← AdjointSensitivity.coordGrad_apply, coordGrad_proj_jetIdx]
    exact Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (fun h ↦ by
      have hc : (⟨p.comp, p.order, Nat.zero_le _, le_trans p.order_le (hκB p.comp)⟩ :
          JetIdx 0 B_ext).comp = p₁.comp := congrArg (fun x : JetIdx 0 B_ext ↦ x.comp) h
      have hp_ub := p.order_le
      have hq_lb := q₁.lower_le
      have ho : (⟨p.comp, p.order, Nat.zero_le _, le_trans p.order_le (hκB p.comp)⟩ :
          JetIdx 0 B_ext).order = p₁.order := congrArg (fun x : JetIdx 0 B_ext ↦ x.order) h
      change p.comp = q₁.comp at hc
      change p.order = q₁.order at ho
      simp only [subOneIntMultiIndex_apply] at hp_ub
      rw [hc] at hp_ub; omega) (1 : ℝ)
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
      Matrix.one_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm,
      extendedFeedbackJacobian, AdjointSensitivity.coordJacobian_apply]
    let p₁ : JetIdx 0 B_ext := ⟨q₁.comp, q₁.order, Nat.zero_le _, q₁.order_le⟩
    let p₂ : JetIdx 0 B_ext := ⟨q₂.comp, q₂.order, Nat.zero_le _, q₂.order_le⟩
    have heq_f : (fun Y' ↦ stateAndUpperJetMap κ B_ext hRB F_x Y' (Sum.inr q₁)) =
        fun Y' ↦ Y' p₁ := rfl
    rw [heq_f, ← AdjointSensitivity.coordGrad_apply, coordGrad_proj_jetIdx]
    change Pi.single (M := fun _ ↦ ℝ) p₁ (1 : ℝ) p₂ = if q₁ = q₂ then 1 else 0
    by_cases hq : q₁ = q₂
    · subst hq; simp [p₁, p₂]
    · have hne : p₂ ≠ p₁ := fun h ↦ hq (JetIdx.ext
        (congrArg (fun x : JetIdx 0 B_ext ↦ x.comp) h).symm
        (congrArg (fun x : JetIdx 0 B_ext ↦ x.order) h).symm)
      simp [hq, Pi.single_eq_of_ne hne]

/-- **Corollary 1 (`\label{cor_1}`, Rank Equivalence)**: along a flat parameterization, linear
independence of the rows of `extendedFeedbackJacobian` (representing the differentials
`dx, dφ_{[κ]}, …, dφ_{[B_ext]}`) is equivalent to invertibility of `squarePartialJacLower`. -/
theorem linearIndependent_extendedFeedbackJacobian_iff {N m : ℕ} {R κ : Fin m → ℕ}
    (hκ : κ ≤ R) (hweight : multiIndexWeight κ = N)
    (B_ext : Fin m → ℤ) (hRB : subOneIntMultiIndex R ≤ B_ext)
    (hκB : ∀ j, (κ j : ℤ) - 1 ≤ B_ext j)
    {F_x : JetSpace 0 (subOneIntMultiIndex R) → (Fin N → ℝ)} {Y_ext : JetSpace 0 B_ext}
    (hFx : DifferentiableAt ℝ F_x (jetRestrict le_rfl hRB Y_ext)) :
    LinearIndependent ℝ
        (fun r : Fin N ⊕ JetIdx κ B_ext ↦
          extendedFeedbackJacobian κ B_ext hRB F_x Y_ext r) ↔
      IsUnit (squarePartialJacLower hκ hweight F_x (jetRestrict le_rfl hRB Y_ext)) := by
  let eCol := (jetIdxSplitEquiv N κ hweight B_ext hκB).symm
  let M_reidx := Matrix.reindex (Equiv.refl (Fin N ⊕ JetIdx κ B_ext)) eCol
    (extendedFeedbackJacobian κ B_ext hRB F_x Y_ext)
  have hli_eq : LinearIndependent ℝ
      (fun r : Fin N ⊕ JetIdx κ B_ext ↦ extendedFeedbackJacobian κ B_ext hRB F_x Y_ext r) ↔
      LinearIndependent ℝ (fun r : Fin N ⊕ JetIdx κ B_ext ↦ M_reidx r) := by
    simp only [Fintype.linearIndependent_iff, M_reidx, Matrix.reindex_apply, Equiv.refl_symm]
    refine ⟨fun h c hc ↦ h c (funext fun p ↦ ?_), fun h c hc ↦ h c (funext fun q ↦ ?_)⟩
    · have := congr_fun hc (eCol p); simpa [eCol] using this
    · have := congr_fun hc (eCol.symm q); simpa [eCol] using this
  rw [hli_eq, linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    Matrix.isUnit_iff_isUnit_det]
  change IsUnit (Matrix.reindex (Equiv.refl _) eCol
    (extendedFeedbackJacobian κ B_ext hRB F_x Y_ext)).det ↔ _
  rw [reindex_extendedFeedbackJacobian_eq_fromBlocks hκ hweight B_ext hRB hκB hFx,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

private def packStateUpperEquiv (N : ℕ) {m : ℕ} (R κ : Fin m → ℕ) :
    ((Fin N → ℝ) × JetSpace 0 (subSubOneIntMultiIndex R κ)) ≃L[ℝ]
      ((Fin N ⊕ JetIdx 0 (subSubOneIntMultiIndex R κ)) → ℝ) where
  toLinearEquiv :=
    { toFun := fun p ↦ Sum.elim p.1 p.2
      map_add' := fun _ _ ↦ by ext x; cases x <;> rfl
      map_smul' := fun _ _ ↦ by ext x; cases x <;> rfl
      invFun := fun f ↦ (fun i ↦ f (Sum.inl i), fun q ↦ f (Sum.inr q))
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ by ext x; cases x <;> rfl }
  continuous_toFun := continuous_pi fun x ↦ by
    cases x with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr q => exact (continuous_apply q).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun i ↦ continuous_apply (Sum.inl i)).prodMk
      (continuous_pi fun q ↦ continuous_apply (Sum.inr q))

private lemma splitSubOne_single_inl {m : ℕ} {R κ : Fin m → ℕ} (hκ : κ ≤ R)
    (q' : JetIdx 0 (subOneIntMultiIndex κ)) :
    (jetSplitSubOneCLE R κ hκ).symm (Pi.single q' (1 : ℝ), 0) =
      Pi.single (⟨q'.comp, q'.order, q'.lower_le,
        le_trans q'.order_le (subOneIntMultiIndex_le_of_le hκ q'.comp)⟩ :
          JetIdx 0 (subOneIntMultiIndex R)) (1 : ℝ) := by
  let emb : JetIdx 0 (subOneIntMultiIndex R) :=
    ⟨q'.comp, q'.order, q'.lower_le, le_trans q'.order_le (subOneIntMultiIndex_le_of_le hκ q'.comp)⟩
  ext r; by_cases hlt : r.order < κ r.comp
  · rw [jetSplitSubOneCLE_symm_apply_of_lt R κ hκ _ _ r hlt]
    by_cases hr : r = emb
    · subst hr; simp [emb]
    · have hne1 : (⟨r.comp, r.order, Nat.zero_le _, lt_kappa_sub_one_bound hlt⟩ :
          JetIdx 0 (subOneIntMultiIndex κ)) ≠ q' := fun h ↦
        hr (JetIdx.ext (congrArg (fun x : JetIdx 0 (subOneIntMultiIndex κ) ↦ x.comp) h)
          (congrArg (fun x : JetIdx 0 (subOneIntMultiIndex κ) ↦ x.order) h))
      rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hr]
  · have hle := Nat.le_of_not_lt hlt
    rw [jetSplitSubOneCLE_symm_apply_of_le R κ hκ _ _ r hle, Pi.zero_apply]
    have hne : r ≠ emb := fun h ↦ by
      have hb := q'.order_le; simp only [subOneIntMultiIndex_apply] at hb
      have h1 : r.comp = q'.comp := congrArg JetIdx.comp h
      have h2 : r.order = q'.order := congrArg JetIdx.order h
      rw [h1] at hle; omega
    rw [Pi.single_eq_of_ne hne]

/-- **Corollary 1 (`\label{cor_1}`, Forward Direction — Synthesis & Local
Uniqueness)**: when `squarePartialJacLower hκ hweight F_x Z₀` is invertible at
`Z₀ = Y₀|_{[0, R-1]}` (`Y₀ ∈ Ω`), the Implicit Function Theorem produces an open neighborhood `V_y`
of `Y_low₀`, open neighborhoods `W_xw` and `W_full`, a locally unique smooth state-inversion map
`ψ(x, w_{[0, R-κ-1]})` solving `F_x(ψ(x, W_low), W_low) = x`, and a smooth quasi-static feedback
law `α(x, w_{[0, R-κ]}) := F_u(ψ(x, w_{[0, R-κ-1]}), w_{[0, R-κ]})`. -/
theorem exists_quasiStaticFeedbackLaw {N m : ℕ} {R κ : Fin m → ℕ}
    (hκ : κ ≤ R) (hweight : multiIndexWeight κ = N)
    {F_x : JetSpace 0 (subOneIntMultiIndex R) → (Fin N → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin m → ℝ)}
    {Ω_x : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {Y₀ : JetSpace 0 (natToIntMultiIndex R)}
    (hΩ_x : IsOpen Ω_x) (hΩ : IsOpen Ω)
    (hmaps : MapsTo (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R)) Ω Ω_x)
    (hFx : ContDiffOn ℝ ∞ F_x Ω_x) (hFu : ContDiffOn ℝ ∞ F_u Ω) (hY₀ : Y₀ ∈ Ω)
    (hreg : IsUnit (squarePartialJacLower hκ hweight F_x
      (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀))) :
    ∃ (V_y : Set (JetSpace 0 (subOneIntMultiIndex κ)))
      (W_xw : Set ((Fin N → ℝ) × JetSpace 0 (subSubOneIntMultiIndex R κ)))
      (W_full : Set ((Fin N → ℝ) × JetSpace 0 (subIntMultiIndex R κ)))
      (ψ : (Fin N → ℝ) → JetSpace 0 (subSubOneIntMultiIndex R κ) →
        JetSpace 0 (subOneIntMultiIndex κ))
      (α : (Fin N → ℝ) → JetSpace 0 (subIntMultiIndex R κ) → (Fin m → ℝ)),
      let Z₀ := jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀
      let x₀ := F_x Z₀
      let Y_low₀ := (jetSplitNatCLE R κ hκ Y₀).1
      let W₀ := (jetSplitNatCLE R κ hκ Y₀).2
      let W_low₀ := (jetSplitSubOneCLE R κ hκ Z₀).2
      IsOpen V_y ∧ IsOpen W_xw ∧ IsOpen W_full ∧
      Y_low₀ ∈ V_y ∧ (x₀, W_low₀) ∈ W_xw ∧ (x₀, W₀) ∈ W_full ∧
      ContDiffOn ℝ ∞ (Function.uncurry ψ) W_xw ∧ ContDiffOn ℝ ∞ (Function.uncurry α) W_full ∧
      ψ x₀ W_low₀ = Y_low₀ ∧ α x₀ W₀ = F_u Y₀ ∧
      (∀ (x : Fin N → ℝ) (W_low : JetSpace 0 (subSubOneIntMultiIndex R κ)),
        (x, W_low) ∈ W_xw →
        ψ x W_low ∈ V_y ∧
        (jetSplitSubOneCLE R κ hκ).symm (ψ x W_low, W_low) ∈ Ω_x ∧
        F_x ((jetSplitSubOneCLE R κ hκ).symm (ψ x W_low, W_low)) = x) ∧
      (∀ (Y_low : JetSpace 0 (subOneIntMultiIndex κ)) (x : Fin N → ℝ)
        (W_low : JetSpace 0 (subSubOneIntMultiIndex R κ)),
        Y_low ∈ V_y → (x, W_low) ∈ W_xw →
        F_x ((jetSplitSubOneCLE R κ hκ).symm (Y_low, W_low)) = x → Y_low = ψ x W_low) ∧
      (∀ (x : Fin N → ℝ) (W : JetSpace 0 (subIntMultiIndex R κ)),
        (x, W) ∈ W_full →
        (x, jetRestrict le_rfl (subSubOneIntMultiIndex_le_sub R κ) W) ∈ W_xw ∧
        (jetSplitNatCLE R κ hκ).symm
          (ψ x (jetRestrict le_rfl (subSubOneIntMultiIndex_le_sub R κ) W), W) ∈ Ω ∧
        α x W = F_u ((jetSplitNatCLE R κ hκ).symm
          (ψ x (jetRestrict le_rfl (subSubOneIntMultiIndex_le_sub R κ) W), W))) := by
  let Z₀ := jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀
  let x₀ := F_x Z₀
  let Y_low₀ := (jetSplitNatCLE R κ hκ Y₀).1
  let W₀ := (jetSplitNatCLE R κ hκ Y₀).2
  let W_low₀ := (jetSplitSubOneCLE R κ hκ Z₀).2
  let e := jetIdxLowerEquivFin N κ hweight
  let splitSub := jetSplitSubOneCLE R κ hκ
  let packP := packStateUpperEquiv N R κ
  let ParamIdx := Fin N ⊕ JetIdx 0 (subSubOneIntMultiIndex R κ)
  let domG : Set (JetSpace 0 (subOneIntMultiIndex κ) × (ParamIdx → ℝ)) :=
    {pq | splitSub.symm (pq.1, (packP.symm pq.2).2) ∈ Ω_x}
  have hdomG_open : IsOpen domG := hΩ_x.preimage <| splitSub.symm.continuous.comp
    (continuous_fst.prodMk (continuous_snd.comp (packP.symm.continuous.comp continuous_snd)))
  let g_res : JetSpace 0 (subOneIntMultiIndex κ) → (ParamIdx → ℝ) →
      JetSpace 0 (subOneIntMultiIndex κ) :=
    fun Y_low p q ↦ F_x (splitSub.symm (Y_low, (packP.symm p).2)) (e q) - (packP.symm p).1 (e q)
  have hg_cd : ContDiffOn ℝ ∞ (Function.uncurry g_res) domG := by
    rw [contDiffOn_pi]; intro q
    have hmap_cd : ContDiffOn ℝ ∞
        (fun pq : JetSpace 0 (subOneIntMultiIndex κ) × (ParamIdx → ℝ) ↦
          splitSub.symm (pq.1, (packP.symm pq.2).2)) domG :=
      (splitSub.symm.contDiff.comp (contDiff_fst.prodMk
        (contDiff_snd.comp (packP.symm.contDiff.comp contDiff_snd)))).contDiffOn
    have hsub_cd : ContDiffOn ℝ ∞
        (fun pq : JetSpace 0 (subOneIntMultiIndex κ) × (ParamIdx → ℝ) ↦ (packP.symm pq.2).1 (e q))
        domG :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) (e q)).contDiff.comp
        (contDiff_fst.comp (packP.symm.contDiff.comp contDiff_snd))).contDiffOn
    exact (((contDiffOn_pi.mp hFx) (e q)).comp hmap_cd fun _ hpq ↦ hpq).sub hsub_cd
  let p₀ := packP (x₀, W_low₀)
  have hp₀_symm : packP.symm p₀ = (x₀, W_low₀) := packP.symm_apply_apply (x₀, W_low₀)
  have hsplit_Z₀ : splitSub.symm (Y_low₀, W_low₀) = Z₀ := by
    have hyl : Y_low₀ = (splitSub Z₀).1 := by ext q; rfl
    rw [hyl]; exact splitSub.symm_apply_apply Z₀
  have hmem0 : (Y_low₀, p₀) ∈ domG := by
    change splitSub.symm (Y_low₀, (packP.symm p₀).2) ∈ Ω_x
    rw [hp₀_symm, hsplit_Z₀]; exact hmaps hY₀
  have hzero0 : g_res Y_low₀ p₀ = 0 := by
    ext q; simp only [g_res, hp₀_symm, hsplit_Z₀, Pi.zero_apply, sub_eq_zero]; rfl
  have hFx_diff := (hFx.contDiffAt (hΩ_x.mem_nhds (hmaps hY₀))).differentiableAt (by simp)
  have hJ0 : IsUnit (AdjointSensitivity.partialJacX g_res Y_low₀ p₀) := by
    have hreidx : AdjointSensitivity.partialJacX g_res Y_low₀ p₀ =
        Matrix.reindex e.symm e.symm (squarePartialJacLower hκ hweight F_x Z₀) := by
      ext q q'
      rw [AdjointSensitivity.partialJacX_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, squarePartialJacLower_def, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply, partialJacLower_apply,
        AdjointSensitivity.coordJacobian_apply]
      have hg_eq : (fun Y' ↦ g_res Y' p₀ q) =
          (fun Z' ↦ F_x Z' (e q) - x₀ (e q)) ∘ (fun Y' ↦ splitSub.symm (Y', W_low₀)) := by
        ext Y'; simp only [g_res, hp₀_symm, Function.comp_apply]
      rw [hg_eq]
      have hlin_hd : HasFDerivAt (fun Y' ↦ splitSub.symm (Y', W_low₀))
          (splitSub.symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.inl ℝ (JetSpace 0 (subOneIntMultiIndex κ))
              (JetSpace 0 (subSubOneIntMultiIndex R κ)))) Y_low₀ :=
        splitSub.symm.hasFDerivAt.comp Y_low₀
          ((hasFDerivAt_id Y_low₀).prodMk (hasFDerivAt_const W_low₀ Y_low₀))
      have houter : HasFDerivAt
          (fun Z' : JetSpace 0 (subOneIntMultiIndex R) ↦ F_x Z' (e q) - x₀ (e q))
          (fderiv ℝ (fun Z' ↦ F_x Z' (e q)) Z₀) Z₀ := by
        simpa using ((differentiableAt_pi.mp hFx_diff) (e q)).hasFDerivAt.sub_const (x₀ (e q))
      have hcomp := HasFDerivAt.comp (g := fun Z' ↦ F_x Z' (e q) - x₀ (e q))
        (f := fun Y' ↦ splitSub.symm (Y', W_low₀)) Y_low₀ (by rwa [hsplit_Z₀]) hlin_hd
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply]
      change fderiv ℝ (fun Z' ↦ F_x Z' (e q)) Z₀
        ((jetSplitSubOneCLE R κ hκ).symm (Pi.single q' 1, 0)) = _
      rw [splitSubOne_single_inl hκ q']
    rw [hreidx, Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hreg
  obtain ⟨W_p, V_prod, ψ_raw, hWp_open, hVprod_open, hY₀_Vprod, hVsub, hp₀W, hψ₀, hψ_cd, hψ_spec,
    huniq⟩ := AdjointSensitivity.exists_implicitStateMap hdomG_open hg_cd (by simp) hmem0 hzero0 hJ0
  obtain ⟨V_y, U_p, hVy_open, hUp_open, hYlow_Vy, hp₀_Up, hprod_sub⟩ :=
    isOpen_prod_iff.mp hVprod_open Y_low₀ p₀ hY₀_Vprod
  let W_p' := (W_p ∩ U_p) ∩ (W_p ∩ ψ_raw ⁻¹' V_y)
  have hWp'_open : IsOpen W_p' :=
    (hWp_open.inter hUp_open).inter (hψ_cd.continuousOn.isOpen_inter_preimage hWp_open hVy_open)
  have hp₀W' : p₀ ∈ W_p' := ⟨⟨hp₀W, hp₀_Up⟩, ⟨hp₀W, by change ψ_raw p₀ ∈ V_y; rwa [hψ₀]⟩⟩
  let W_xw := packP ⁻¹' W_p'
  let ψ : (Fin N → ℝ) → JetSpace 0 (subSubOneIntMultiIndex R κ) →
      JetSpace 0 (subOneIntMultiIndex κ) := fun x W_low ↦ ψ_raw (packP (x, W_low))
  have hψ_unc_cd : ContDiffOn ℝ ∞ (Function.uncurry ψ) W_xw :=
    (hψ_cd.comp packP.contDiff.contDiffOn (fun _ h ↦ h.1.1 : MapsTo packP W_xw W_p))
  let resSub := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subSubOneIntMultiIndex_le_sub R κ)
  let splitNat := jetSplitNatCLE R κ hκ
  let α : (Fin N → ℝ) → JetSpace 0 (subIntMultiIndex R κ) → (Fin m → ℝ) :=
    fun x W ↦ F_u (splitNat.symm (ψ x (resSub W), W))
  let toXw : (Fin N → ℝ) × JetSpace 0 (subIntMultiIndex R κ) →
      (Fin N → ℝ) × JetSpace 0 (subSubOneIntMultiIndex R κ) := fun xW ↦ (xW.1, resSub xW.2)
  have htoXw_cd : ContDiff ℝ ∞ toXw := contDiff_fst.prodMk (resSub.contDiff.comp contDiff_snd)
  let liftJet : (Fin N → ℝ) × JetSpace 0 (subIntMultiIndex R κ) →
      JetSpace 0 (natToIntMultiIndex R) := fun xW ↦ splitNat.symm (ψ xW.1 (resSub xW.2), xW.2)
  let W_full := (toXw ⁻¹' W_xw) ∩ (liftJet ⁻¹' Ω)
  have hlift_cd : ContDiffOn ℝ ∞ liftJet (toXw ⁻¹' W_xw) :=
    splitNat.symm.contDiff.comp_contDiffOn
      ((hψ_unc_cd.comp htoXw_cd.contDiffOn fun _ h ↦ h).prodMk contDiffOn_snd)
  have hW₀_res : resSub W₀ = W_low₀ := by
    ext q; dsimp only [resSub, W₀, W_low₀, jetSplitNatCLE, jetSplitSubOneCLE]; rfl
  have hlift₀ : liftJet (x₀, W₀) = Y₀ := by
    change splitNat.symm (ψ x₀ (resSub W₀), W₀) = Y₀
    rw [hW₀_res, show ψ x₀ W_low₀ = Y_low₀ from hψ₀]; exact splitNat.symm_apply_apply Y₀
  refine ⟨V_y, W_xw, W_full, ψ, α, hVy_open, hWp'_open.preimage packP.continuous,
    hlift_cd.continuousOn.isOpen_inter_preimage
      ((hWp'_open.preimage packP.continuous).preimage htoXw_cd.continuous) hΩ,
    hYlow_Vy, hp₀W', ⟨by change (x₀, resSub W₀) ∈ W_xw; rw [hW₀_res]; exact hp₀W',
      by change liftJet (x₀, W₀) ∈ Ω; rw [hlift₀]; exact hY₀⟩,
    hψ_unc_cd, hFu.comp (hlift_cd.mono Set.inter_subset_left) fun _ h ↦ h.2, hψ₀,
    by change F_u (liftJet (x₀, W₀)) = F_u Y₀; rw [hlift₀],
    fun x W_low hxw ↦ ?_, fun Y_low x W_low hYlow hxw hFx_eq ↦ ?_,
    fun _ _ hW ↦ ⟨hW.1, hW.2, rfl⟩⟩
  · obtain ⟨hV_mem, hg_zero, _⟩ := hψ_spec (packP (x, W_low)) hxw.1.1
    have hp_symm := packP.symm_apply_apply (x, W_low)
    refine ⟨hxw.2.2, ?_, ?_⟩
    · have hdom := hVsub hV_mem
      change splitSub.symm (ψ_raw (packP (x, W_low)), (packP.symm (packP (x, W_low))).2) ∈ Ω_x
        at hdom
      rwa [hp_symm] at hdom
    · ext i; obtain ⟨q, rfl⟩ := e.surjective i
      have hq0 := congr_fun hg_zero q; simp only [g_res, hp_symm, Pi.zero_apply, sub_eq_zero] at hq0
      exact hq0
  · have hp_symm := packP.symm_apply_apply (x, W_low)
    have hpair : (Y_low, packP (x, W_low)) ∈ V_prod := hprod_sub ⟨hYlow, hxw.1.2⟩
    have hg0 : g_res Y_low (packP (x, W_low)) = 0 := by
      ext q; simp only [g_res, hp_symm, Pi.zero_apply, sub_eq_zero]; exact congr_fun hFx_eq (e q)
    exact ((huniq Y_low (packP (x, W_low)) hpair).mp hg0).2

/-- **Closed-Loop Trajectory Linearization**: along any smooth output
trajectory `y` with `Y(t) = jetProlong 0 R y t ∈ Ω` and new input `w := jetSlice y κ` such that
`y_{[0, κ-1]}(t) ∈ V_y` and `(x(t), w_{[0, R-κ]}(t)) ∈ W_full`, the quasi-static feedback law `α`
from `exists_quasiStaticFeedbackLaw` reproduces `F_u(Y(t))`, drives the closed-loop ODE
`dx/dt = f(x, α(x, w_{[0, R-κ]}))`, and exhibits decoupled integrator chains `y^j_{[κ^j]} = w^j`. -/
theorem closedLoop_trajectory_of_quasiStaticFeedback {N m : ℕ} {l_u : ℕ}
    {f : (Fin N → ℝ) → (Fin m → ℝ) → (Fin N → ℝ)}
    {φ : (Fin N → ℝ) → JetSpace 0 (fun _ : Fin m ↦ (l_u : ℤ)) → (Fin m → ℝ)}
    {R κ : Fin m → ℕ} (hκ : κ ≤ R)
    {F_x : JetSpace 0 (subOneIntMultiIndex R) → (Fin N → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin m → ℝ)}
    {Ω_x : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))}
    {Ω_xu : Set ((Fin N → ℝ) × JetSpace 0 (fun _ : Fin m ↦ (l_u : ℤ)))}
    (hflat : IsFlatParameterizationOn f l_u φ R F_x F_u Ω_x Ω Ω_xu)
    {V_y : Set (JetSpace 0 (subOneIntMultiIndex κ))}
    {W_xw : Set ((Fin N → ℝ) × JetSpace 0 (subSubOneIntMultiIndex R κ))}
    {W_full : Set ((Fin N → ℝ) × JetSpace 0 (subIntMultiIndex R κ))}
    {ψ : (Fin N → ℝ) → JetSpace 0 (subSubOneIntMultiIndex R κ) →
      JetSpace 0 (subOneIntMultiIndex κ)}
    {α : (Fin N → ℝ) → JetSpace 0 (subIntMultiIndex R κ) → (Fin m → ℝ)}
    (huniq : ∀ Y_low x W_low, Y_low ∈ V_y → (x, W_low) ∈ W_xw →
      F_x ((jetSplitSubOneCLE R κ hκ).symm (Y_low, W_low)) = x → Y_low = ψ x W_low)
    (hα_spec : ∀ x W, (x, W) ∈ W_full →
      (x, jetRestrict le_rfl (subSubOneIntMultiIndex_le_sub R κ) W) ∈ W_xw ∧
      (jetSplitNatCLE R κ hκ).symm
        (ψ x (jetRestrict le_rfl (subSubOneIntMultiIndex_le_sub R κ) W), W) ∈ Ω ∧
      α x W = F_u ((jetSplitNatCLE R κ hκ).symm
        (ψ x (jetRestrict le_rfl (subSubOneIntMultiIndex_le_sub R κ) W), W)))
    {y : ℝ → Fin m → ℝ} {t : ℝ} (hy : ContDiff ℝ ∞ y)
    (hyt : jetProlong 0 (natToIntMultiIndex R) y t ∈ Ω)
    (hVy : jetProlong 0 (subOneIntMultiIndex κ) y t ∈ V_y)
    (hWfull : (F_x (jetProlong 0 (subOneIntMultiIndex R) y t),
      jetProlong 0 (subIntMultiIndex R κ) (jetSlice y κ) t) ∈ W_full) :
    let x := fun s ↦ F_x (jetProlong 0 (subOneIntMultiIndex R) y s)
    let w := jetSlice y κ
    ψ (x t) (jetProlong 0 (subSubOneIntMultiIndex R κ) w t) =
        jetProlong 0 (subOneIntMultiIndex κ) y t ∧
      α (x t) (jetProlong 0 (subIntMultiIndex R κ) w t) =
        F_u (jetProlong 0 (natToIntMultiIndex R) y t) ∧
      HasDerivAt x (f (x t) (α (x t) (jetProlong 0 (subIntMultiIndex R κ) w t))) t ∧
      (∀ j : Fin m, iteratedDeriv (κ j) (fun s ↦ y s j) t = w t j) := by
  let x := fun s ↦ F_x (jetProlong 0 (subOneIntMultiIndex R) y s)
  let w := jetSlice y κ
  let Yt := jetProlong 0 (natToIntMultiIndex R) y t
  let Zt := jetProlong 0 (subOneIntMultiIndex R) y t
  let Wt := jetProlong 0 (subIntMultiIndex R κ) w t
  let Wt_low := jetProlong 0 (subSubOneIntMultiIndex R κ) w t
  have hresW : jetRestrict le_rfl (subSubOneIntMultiIndex_le_sub R κ) Wt = Wt_low := by
    ext q; rfl
  have hxw : (x t, Wt_low) ∈ W_xw := by
    rw [← hresW]; exact (hα_spec (x t) Wt hWfull).1
  have hsplit_sub : (jetSplitSubOneCLE R κ hκ).symm
      (jetProlong 0 (subOneIntMultiIndex κ) y t, Wt_low) = Zt := by
    have h1 : jetProlong 0 (subOneIntMultiIndex κ) y t = (jetSplitSubOneCLE R κ hκ Zt).1 := by
      ext q; rfl
    have h2 : Wt_low = (jetSplitSubOneCLE R κ hκ Zt).2 :=
      jetProlong_jetSlice_eq_jetSplitSubOneCLE_snd R κ hκ y t
    rw [h1, h2]; exact (jetSplitSubOneCLE R κ hκ).symm_apply_apply Zt
  have hψ_eq : ψ (x t) Wt_low = jetProlong 0 (subOneIntMultiIndex κ) y t :=
    (huniq _ (x t) Wt_low hVy hxw (by rw [hsplit_sub])).symm
  have hsplit_nat : (jetSplitNatCLE R κ hκ).symm (ψ (x t) Wt_low, Wt) = Yt := by
    rw [hψ_eq]
    have h1 : jetProlong 0 (subOneIntMultiIndex κ) y t = (jetSplitNatCLE R κ hκ Yt).1 := by
      ext q; rfl
    have h2 : Wt = (jetSplitNatCLE R κ hκ Yt).2 :=
      jetProlong_jetSlice_eq_jetSplitNatCLE_snd R κ hκ y t
    rw [h1, h2]; exact (jetSplitNatCLE R κ hκ).symm_apply_apply Yt
  have hα_eq : α (x t) Wt = F_u Yt := by
    have h := (hα_spec (x t) Wt hWfull).2.2
    rw [hresW, hsplit_nat] at h; exact h
  refine ⟨hψ_eq, hα_eq, ?_, fun j ↦ rfl⟩
  rw [hα_eq]; exact hflat.hasDerivAt_state hy hyt

/-- **Corollary 1 (`\label{cor_1}`, Converse Direction)**: if a locally differentiable
state-inversion map `ψ(x, W_low)` exists on an open neighborhood `W_xw` of `(F_x Z₀, W_low₀)`
satisfying `ψ (F_x Z₀) W_low₀ = Y_low₀` and `F_x (splitSub.symm (ψ x W_low, W_low)) = x` near
`(x₀, W_low₀)`, then `squarePartialJacLower hκ hweight F_x Z₀` is invertible (`IsUnit`). -/
theorem isUnit_squarePartialJacLower_of_localInverse {N m : ℕ} {R κ : Fin m → ℕ}
    (hκ : κ ≤ R) (hweight : multiIndexWeight κ = N)
    {F_x : JetSpace 0 (subOneIntMultiIndex R) → (Fin N → ℝ)}
    {Z₀ : JetSpace 0 (subOneIntMultiIndex R)}
    (hFx : DifferentiableAt ℝ F_x Z₀)
    {W_xw : Set ((Fin N → ℝ) × JetSpace 0 (subSubOneIntMultiIndex R κ))}
    {ψ : (Fin N → ℝ) → JetSpace 0 (subSubOneIntMultiIndex R κ) →
      JetSpace 0 (subOneIntMultiIndex κ)}
    (hW_open : IsOpen W_xw)
    (hmem : (F_x Z₀, (jetSplitSubOneCLE R κ hκ Z₀).2) ∈ W_xw)
    (hψ_diff : DifferentiableAt ℝ (fun x ↦ ψ x (jetSplitSubOneCLE R κ hκ Z₀).2) (F_x Z₀))
    (hψ₀ : ψ (F_x Z₀) (jetSplitSubOneCLE R κ hκ Z₀).2 = (jetSplitSubOneCLE R κ hκ Z₀).1)
    (hright : ∀ x W_low, (x, W_low) ∈ W_xw →
      F_x ((jetSplitSubOneCLE R κ hκ).symm (ψ x W_low, W_low)) = x) :
    IsUnit (squarePartialJacLower hκ hweight F_x Z₀) := by
  let splitSub := jetSplitSubOneCLE R κ hκ
  let W_low₀ := (splitSub Z₀).2
  let Y_low₀ := (splitSub Z₀).1
  let e := jetIdxLowerEquivFin N κ hweight
  let Φ : JetSpace 0 (subOneIntMultiIndex κ) → (Fin N → ℝ) :=
    fun Y_low ↦ F_x (splitSub.symm (Y_low, W_low₀))
  let Ψ : (Fin N → ℝ) → JetSpace 0 (subOneIntMultiIndex κ) := fun x ↦ ψ x W_low₀
  have hsplit_Z₀ : splitSub.symm (Y_low₀, W_low₀) = Z₀ := splitSub.symm_apply_apply Z₀
  have hΦ_diff : DifferentiableAt ℝ Φ Y_low₀ := by
    have hlin : DifferentiableAt ℝ (fun Y_low ↦ splitSub.symm (Y_low, W_low₀)) Y_low₀ :=
      splitSub.symm.differentiableAt.comp Y_low₀
        (differentiableAt_id.prodMk (differentiableAt_const W_low₀))
    exact (by rwa [hsplit_Z₀] : DifferentiableAt ℝ F_x (splitSub.symm (Y_low₀, W_low₀))).comp
      Y_low₀ hlin
  have hev : (Φ ∘ Ψ) =ᶠ[𝓝 (F_x Z₀)] id := by
    have hpre : IsOpen {x : Fin N → ℝ | (x, W_low₀) ∈ W_xw} :=
      hW_open.preimage (continuous_id.prodMk continuous_const)
    exact Filter.Eventually.mono (hpre.mem_nhds hmem) fun x hx ↦ hright x W_low₀ hx
  have hΨ₀ : Ψ (F_x Z₀) = Y_low₀ := hψ₀
  have hcomp := AdjointSensitivity.coordJacobian_comp (F := Ψ) (G := Φ) hψ_diff
    (by rwa [hΨ₀] : DifferentiableAt ℝ Φ (Ψ (F_x Z₀)))
  rw [AdjointSensitivity.coordJacobian_congr hev, hΨ₀] at hcomp
  have hid : AdjointSensitivity.coordJacobian (id : (Fin N → ℝ) → (Fin N → ℝ)) (F_x Z₀) = 1 := by
    ext i j; rw [AdjointSensitivity.coordJacobian_apply_eq_fderiv differentiableAt_id,
      (hasFDerivAt_id (F_x Z₀)).fderiv, ContinuousLinearMap.id_apply, Pi.single_apply,
      Matrix.one_apply]
  rw [hid] at hcomp
  have hJΦ : AdjointSensitivity.coordJacobian Φ Y_low₀ = partialJacLower hκ F_x Z₀ := by
    ext i q
    rw [AdjointSensitivity.coordJacobian_apply, partialJacLower_apply,
      AdjointSensitivity.coordJacobian_apply]
    have hlin : HasFDerivAt (fun Y' ↦ splitSub.symm (Y', W_low₀))
        (splitSub.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ (JetSpace 0 (subOneIntMultiIndex κ))
            (JetSpace 0 (subSubOneIntMultiIndex R κ)))) Y_low₀ :=
      splitSub.symm.hasFDerivAt.comp Y_low₀
        ((hasFDerivAt_id Y_low₀).prodMk (hasFDerivAt_const W_low₀ Y_low₀))
    have hFx_i := ((differentiableAt_pi.mp hFx) i).hasFDerivAt
    have hcomp_i := HasFDerivAt.comp (g := fun Z' ↦ F_x Z' i)
      (f := fun Y' ↦ splitSub.symm (Y', W_low₀)) Y_low₀ (by rwa [hsplit_Z₀]) hlin
    change fderiv ℝ ((fun Z' ↦ F_x Z' i) ∘ (fun Y' ↦ splitSub.symm (Y', W_low₀))) Y_low₀
      (Pi.single q 1) = _
    rw [hcomp_i.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
    change fderiv ℝ (fun Z' ↦ F_x Z' i) Z₀
      ((jetSplitSubOneCLE R κ hκ).symm (Pi.single q 1, 0)) = _
    rw [splitSubOne_single_inl hκ q]
  let B : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.reindex e (Equiv.refl (Fin N)) (AdjointSensitivity.coordJacobian Ψ (F_x Z₀))
  have hmul : squarePartialJacLower hκ hweight F_x Z₀ * B = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have hrow : (AdjointSensitivity.coordJacobian Φ Y_low₀ *
        AdjointSensitivity.coordJacobian Ψ (F_x Z₀)) i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
      rw [← hcomp]
    rw [Matrix.mul_apply, hJΦ] at hrow
    rw [← hrow]
    refine (Fintype.sum_equiv e.symm
      (fun c : Fin N ↦ squarePartialJacLower hκ hweight F_x Z₀ i c * B c j)
      (fun q : JetIdx 0 (subOneIntMultiIndex κ) ↦
        partialJacLower hκ F_x Z₀ i q * AdjointSensitivity.coordJacobian Ψ (F_x Z₀) q j)
      fun c ↦ ?_)
    have h1 :
        squarePartialJacLower hκ hweight F_x Z₀ i c = partialJacLower hκ F_x Z₀ i (e.symm c) := by
      rw [squarePartialJacLower_def, Matrix.reindex_apply, Matrix.submatrix_apply]; rfl
    have h2 : B c j = AdjointSensitivity.coordJacobian Ψ (F_x Z₀) (e.symm c) j := by
      rw [show B = Matrix.reindex e (Equiv.refl (Fin N))
          (AdjointSensitivity.coordJacobian Ψ (F_x Z₀)) from rfl,
        Matrix.reindex_apply, Matrix.submatrix_apply]; rfl
    rw [h1, h2]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr <| isUnit_iff_ne_zero.mpr fun hdet ↦ by
    have h1 := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1

/-- **Corollary 1 (`\label{cor_1}`, Two-Sided Characterization)**: for a flat parameterization
`(F_x, F_u)` and a multi-index `κ ≤ R` with `#κ = N` at `Y₀ ∈ Ω` (`Z₀ = Y₀|_{[0, R-1]}`), the
following three statements are equivalent:
1. The rows of `extendedFeedbackJacobian` (differentials `dx, dφ_{[κ]}, …, dφ_{[R]}`) are linearly
   independent.
2. The `N × N` partial Jacobian `squarePartialJacLower hκ hweight F_x Z₀` is invertible.
3. There exists a local smooth state-inversion map `ψ(x, W_low)` and quasi-static feedback law
   `α(x, W) = F_u(ψ(x, W_low), W)` solving `F_x(ψ(x, W_low), W_low) = x` near `(F_x Z₀, W₀)`. -/
theorem quasiStaticFeedback_iff {N m : ℕ} {R κ : Fin m → ℕ}
    (hκ : κ ≤ R) (hweight : multiIndexWeight κ = N)
    {F_x : JetSpace 0 (subOneIntMultiIndex R) → (Fin N → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin m → ℝ)}
    {Ω_x : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {Y₀ : JetSpace 0 (natToIntMultiIndex R)}
    (hΩ_x : IsOpen Ω_x) (hΩ : IsOpen Ω)
    (hmaps : MapsTo (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R)) Ω Ω_x)
    (hFx : ContDiffOn ℝ ∞ F_x Ω_x) (hFu : ContDiffOn ℝ ∞ F_u Ω) (hY₀ : Y₀ ∈ Ω) :
    let Z₀ := jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀
    (LinearIndependent ℝ
        (fun r : Fin N ⊕ JetIdx κ (natToIntMultiIndex R) ↦
          extendedFeedbackJacobian κ (natToIntMultiIndex R) (subOneIntMultiIndex_le_nat R)
            F_x Y₀ r) ↔
      IsUnit (squarePartialJacLower hκ hweight F_x Z₀)) ∧
    (IsUnit (squarePartialJacLower hκ hweight F_x Z₀) ↔
      ∃ (W_xw : Set ((Fin N → ℝ) × JetSpace 0 (subSubOneIntMultiIndex R κ)))
        (W_full : Set ((Fin N → ℝ) × JetSpace 0 (subIntMultiIndex R κ)))
        (ψ : (Fin N → ℝ) → JetSpace 0 (subSubOneIntMultiIndex R κ) →
          JetSpace 0 (subOneIntMultiIndex κ))
        (α : (Fin N → ℝ) → JetSpace 0 (subIntMultiIndex R κ) → (Fin m → ℝ)),
        IsOpen W_xw ∧ IsOpen W_full ∧
        (F_x Z₀, (jetSplitSubOneCLE R κ hκ Z₀).2) ∈ W_xw ∧
        (F_x Z₀, (jetSplitNatCLE R κ hκ Y₀).2) ∈ W_full ∧
        ContDiffOn ℝ ∞ (Function.uncurry ψ) W_xw ∧ ContDiffOn ℝ ∞ (Function.uncurry α) W_full ∧
        ψ (F_x Z₀) (jetSplitSubOneCLE R κ hκ Z₀).2 = (jetSplitSubOneCLE R κ hκ Z₀).1 ∧
        (∀ x W_low, (x, W_low) ∈ W_xw →
          F_x ((jetSplitSubOneCLE R κ hκ).symm (ψ x W_low, W_low)) = x) ∧
        (∀ x W, (x, W) ∈ W_full →
          α x W = F_u ((jetSplitNatCLE R κ hκ).symm
            (ψ x (jetRestrict le_rfl (subSubOneIntMultiIndex_le_sub R κ) W), W)))) := by
  let Z₀ := jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀
  have hFx_d : DifferentiableAt ℝ F_x Z₀ :=
    (hFx.contDiffAt (hΩ_x.mem_nhds (hmaps hY₀))).differentiableAt (by simp)
  refine ⟨linearIndependent_extendedFeedbackJacobian_iff hκ hweight (natToIntMultiIndex R)
    (subOneIntMultiIndex_le_nat R) (kappa_sub_one_le_nat hκ) hFx_d, ?_⟩
  refine ⟨fun hreg ↦ ?_, fun ⟨W_xw, _, ψ, _, hW_open, _, hmem, _, hψ_cd, _, hψ₀, hright, _⟩ ↦ ?_⟩
  · obtain ⟨_, W_xw, W_full, ψ, α, _, hWxw, hWfull, _, hmem_xw, hmem_full, hψ_cd, hα_cd, hψ₀, _,
      hψ_spec, _, hα_spec⟩ :=
      exists_quasiStaticFeedbackLaw hκ hweight hΩ_x hΩ hmaps hFx hFu hY₀ hreg
    have hyl : (jetSplitNatCLE R κ hκ Y₀).1 = (jetSplitSubOneCLE R κ hκ Z₀).1 := by ext q; rfl
    exact ⟨W_xw, W_full, ψ, α, hWxw, hWfull, hmem_xw, hmem_full, hψ_cd, hα_cd, hψ₀.trans hyl,
      fun x W_low h ↦ (hψ_spec x W_low h).2.2, fun x W h ↦ (hα_spec x W h).2.2⟩
  · have hψ_diff : DifferentiableAt ℝ (fun x ↦ ψ x (jetSplitSubOneCLE R κ hκ Z₀).2) (F_x Z₀) :=
      DifferentiableAt.comp (g := Function.uncurry ψ)
        (f := fun x ↦ (x, (jetSplitSubOneCLE R κ hκ Z₀).2)) (F_x Z₀)
        ((hψ_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by simp))
        (differentiableAt_id.prodMk (differentiableAt_const _))
    exact isUnit_squarePartialJacLower_of_localInverse hκ hweight hFx_d hW_open hmem hψ_diff hψ₀
      hright

end QuasiStaticFeedback

end Papers.arxiv_2310_13371
