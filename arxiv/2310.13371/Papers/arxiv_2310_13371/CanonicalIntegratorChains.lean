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

public import Papers.arxiv_2310_13371.LagrangianFlatness
public import Papers.arxiv_2310_13371.LagrangianOrderBound

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Canonical Integrator-Chain Orders and Equilibrium Singularity Classification

This module formalizes Theorem 5 and Remark 1 of `main.tex`
(`arXiv:2310.13371v1`, Hartl–Gstöttner–Kolar–Schöberl).

## Main declarations

* `Papers.arxiv_2310_13371.canonicalKappa`, `Papers.arxiv_2310_13371.IsCanonicalKappa`,
  `Papers.arxiv_2310_13371.IsCanonicalKappa.le`,
  `Papers.arxiv_2310_13371.IsCanonicalKappa.weight`:
  canonical integrator-chain multi-index `κ` assigning order `4` to one distinguished flat-output
  channel `j₀` with `R j₀ = 4` and order `2` to all other channels (`#κ = 2n`).
* `Papers.arxiv_2310_13371.det_adaptedLagrangianFeedbackJacobian_canonicalKappa`: determinant
  formula `± (∂F^n_{qBar} / ∂y^{j₀}_{[2]})^2` for the `2n × 2n` feedback Jacobian at canonical `κ`
  (`\label{jacobian_1}`, Remark 1).
* `Papers.arxiv_2310_13371.not_isUnit_lagrangianFeedbackJacobian_at_equilibrium_of_not_canonical`:
  equilibrium singularity (`det = 0` and `¬ IsUnit`) for every non-canonical multi-index `κ`
  satisfying `κ ≤ R` and `#κ = 2n` under Rathinam–Murray parity vanishing.
* `Papers.arxiv_2310_13371.canonicalKappa_quasiStaticFeedback_and_equilibrium_classification`:
  full Theorem 5 combining existence of at least one canonical `κ`, local
  quasi-static feedback synthesis for every non-degenerate canonical `κ`, and equilibrium
  singularity of every non-canonical `κ`.

## Source correspondence

Corresponds to Section 4 (Theorem 5 and Remark 1) of `main.tex`
(`arXiv:2310.13371v1`):
* `\label{kappa_1}`: `canonicalKappa`, `IsCanonicalKappa`, `IsCanonicalKappa.le`,
  `IsCanonicalKappa.weight`.
* `\label{jacobian_1}`, Remark 1:
  `det_adaptedLagrangianFeedbackJacobian_canonicalKappa`.
* `\label{equi_cons_2}`:
  `not_isUnit_lagrangianFeedbackJacobian_at_equilibrium_of_not_canonical`.
* `\label{thm_5}`: `canonicalKappa_quasiStaticFeedback_and_equilibrium_classification`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_13371

open Dynamics Filter Set Topology
open scoped ContDiff Matrix

section CanonicalIntegratorChains

/-- Canonical integrator-chain multi-index `κ` assigning order `4` to a
distinguished component `j₀ : Fin m` and order `2` to all other components `j ≠ j₀`. -/
def canonicalKappa (m : ℕ) (j₀ : Fin m) : Fin m → ℕ :=
  Function.update (fun _ ↦ 2) j₀ 4

lemma canonicalKappa_def (m : ℕ) (j₀ : Fin m) :
    canonicalKappa m j₀ = Function.update (fun _ ↦ 2) j₀ 4 := rfl

@[simp, grind =] theorem canonicalKappa_apply_self (m : ℕ) (j₀ : Fin m) :
    canonicalKappa m j₀ j₀ = 4 := Function.update_self j₀ 4 _

@[simp] theorem canonicalKappa_apply_of_ne {m : ℕ} (j₀ j : Fin m) (hj : j ≠ j₀) :
    canonicalKappa m j₀ j = 2 := Function.update_of_ne hj 4 _

@[simp] theorem multiIndexWeight_canonicalKappa {m : ℕ} (j₀ : Fin m) :
    multiIndexWeight (canonicalKappa m j₀) = 2 * (m + 1) :=
  multiIndexWeight_update_const_two_four j₀

/-- Predicate asserting that `κ : Fin m → ℕ` has the canonical form:
`κ = canonicalKappa m j₀` for some `j₀ : Fin m` with `R j₀ = 4`. -/
def IsCanonicalKappa {m : ℕ} (R κ : Fin m → ℕ) : Prop :=
  ∃ j₀ : Fin m, R j₀ = 4 ∧ κ = canonicalKappa m j₀

@[simp, grind =] theorem isCanonicalKappa_iff {m : ℕ} (R κ : Fin m → ℕ) :
    IsCanonicalKappa R κ ↔ ∃ j₀ : Fin m, R j₀ = 4 ∧ κ = canonicalKappa m j₀ := Iff.rfl

theorem IsCanonicalKappa.le {m : ℕ} {R κ : Fin m → ℕ}
    (hR : ∀ j, 2 ≤ R j ∧ R j ≤ 4) (hcan : IsCanonicalKappa R κ) : κ ≤ R := by
  rcases hcan with ⟨j₀, hRj₀, rfl⟩
  intro j; by_cases hj : j = j₀
  · subst hj; simp [hRj₀]
  · simp [hj, (hR j).1]

theorem IsCanonicalKappa.weight {n : ℕ} (hn : 2 ≤ n) {R κ : Fin (n - 1) → ℕ}
    (hcan : IsCanonicalKappa R κ) : multiIndexWeight κ = 2 * n := by
  rcases hcan with ⟨j₀, _, rfl⟩
  rw [multiIndexWeight_canonicalKappa]; omega

private lemma differentiableAt_packedTangentStateMap {n : ℕ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)} {q v : Fin n → ℝ} (hg : ContDiffAt ℝ 2 g q) :
    DifferentiableAt ℝ (packedTangentStateMap g) (packStateEquiv n (q, v)) := by
  let x₀ := packStateEquiv n (q, v)
  let prQ : (Fin (2 * n) → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ) ⟨i.1, by omega⟩
  have hprQ : prQ x₀ = q := by ext i; simp [prQ, x₀, i.2]
  have hg1 : DifferentiableAt ℝ g (prQ x₀) := by
    rw [hprQ]; exact (hg.of_le one_le_two).differentiableAt one_ne_zero
  refine (packStateEquiv n).differentiableAt.comp x₀ (DifferentiableAt.prodMk ?_ ?_)
  · exact hg1.comp x₀ prQ.differentiableAt
  · rw [differentiableAt_pi]; intro i
    change DifferentiableAt ℝ (fun x : Fin (2 * n) → ℝ ↦
      ∑ k : Fin n, AdjointSensitivity.coordJacobian g (prQ x) i k * x ⟨n + k.1, by omega⟩) x₀
    refine DifferentiableAt.fun_sum fun k _ ↦ ?_
    have hfg : DifferentiableAt ℝ (fderiv ℝ (fun q' ↦ g q' i)) (prQ x₀) := by
      rw [hprQ]; exact (((contDiffAt_pi.mp hg) i).fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).differentiableAt.comp _
      (hfg.comp x₀ prQ.differentiableAt)).mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ)
        ⟨n + k.1, by omega⟩).differentiableAt

private lemma coordJacobian_comp_packedTangentStateMap {n m : ℕ} {R : Fin m → ℕ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {Z : JetSpace 0 (subOneIntMultiIndex R)}
    (hFq : ContDiffAt ℝ 2 F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z))
    (hg : ContDiffAt ℝ 2 g (F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z))) :
    AdjointSensitivity.coordJacobian
        (fun Z' ↦ packStateEquiv n
          ((g ∘ F_q) (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z'),
            jetTotalDeriv (g ∘ F_q)
              (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z'))) Z =
      AdjointSensitivity.coordJacobian (packedTangentStateMap g)
          (packStateEquiv n
            (F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z),
              jetTotalDeriv F_q
                (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z))) *
        AdjointSensitivity.coordJacobian
          (fun Z' ↦ packStateEquiv n
            (F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z'),
              jetTotalDeriv F_q
                (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z'))) Z := by
  let res_vq := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_subOne R)
  let res₁ := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_add_one_le R)
  have h1 : (fun Z' ↦ packStateEquiv n ((g ∘ F_q) (res_vq Z'),
      jetTotalDeriv (g ∘ F_q) (res₁ Z'))) =ᶠ[𝓝 Z]
      packedTangentStateMap g ∘ (fun Z' ↦ packStateEquiv n
        (F_q (res_vq Z'), jetTotalDeriv F_q (res₁ Z'))) := by
    have hevF : ∀ᶠ Z' in 𝓝 Z, DifferentiableAt ℝ F_q (res_vq Z') :=
      (res_vq.continuous.continuousAt.eventually (hFq.eventually (by simp))).mono fun _ h ↦
        (h.of_le one_le_two).differentiableAt one_ne_zero
    have hevG : ∀ᶠ Z' in 𝓝 Z, DifferentiableAt ℝ g (F_q (res_vq Z')) :=
      ((((hFq.of_le one_le_two).differentiableAt one_ne_zero).continuousAt.comp
        res_vq.continuous.continuousAt).eventually (hg.eventually (by simp))).mono fun _ h ↦
        (h.of_le one_le_two).differentiableAt one_ne_zero
    filter_upwards [hevF, hevG] with Z' hF' hg'
    have hreq : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁ Z') =
        res_vq Z' := by ext p; rfl
    have htd := tangentStateMap_jetTotalDeriv (g := g) (F_q := F_q) (Y := res₁ Z')
      (by rwa [hreq]) (by rwa [hreq])
    rw [hreq] at htd
    change packStateEquiv n ((g ∘ F_q) (res_vq Z'), jetTotalDeriv (g ∘ F_q) (res₁ Z')) =
      packedTangentStateMap g (packStateEquiv n (F_q (res_vq Z'), jetTotalDeriv F_q (res₁ Z')))
    rw [packedTangentStateMap_def, (packStateEquiv n).symm_apply_apply, htd]
  have hFq_d : DifferentiableAt ℝ F_q (res_vq Z) :=
    (hFq.of_le one_le_two).differentiableAt one_ne_zero
  have htd_c1 : ContDiffAt ℝ 1 (jetTotalDeriv F_q) (res₁ Z) := by
    have hreq : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁ Z) =
        res_vq Z := by ext p; rfl
    have h2 : ((1 : ℕ∞ω) + 1) = 2 := by norm_num
    have hFq11 : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) F_q
        (jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁ Z)) := by
      rw [h2, hreq]; exact hFq
    exact contDiffAt_jetTotalDeriv (n := 1) hFq11
  have hFqv_d : DifferentiableAt ℝ
      (fun Z' ↦ packStateEquiv n (F_q (res_vq Z'), jetTotalDeriv F_q (res₁ Z'))) Z :=
    (packStateEquiv n).differentiableAt.comp Z
      ((hFq_d.comp Z res_vq.differentiableAt).prodMk
        ((htd_c1.differentiableAt one_ne_zero).comp Z res₁.differentiableAt))
  rw [AdjointSensitivity.coordJacobian_congr h1]
  exact AdjointSensitivity.coordJacobian_comp hFqv_d
    (differentiableAt_packedTangentStateMap hg)

private lemma squareLagrangianFeedbackJacobian_comp_adapted {n m : ℕ} {R κ : Fin m → ℕ}
    (hκ : κ ≤ R) (hweight : multiIndexWeight κ = 2 * n)
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {Z : JetSpace 0 (subOneIntMultiIndex R)}
    (hFq : ContDiffAt ℝ 2 F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z))
    (hg : ContDiffAt ℝ 2 g (F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z))) :
    squareLagrangianFeedbackJacobian hκ hweight (g ∘ F_q) Z =
      AdjointSensitivity.coordJacobian (packedTangentStateMap g)
          (packStateEquiv n
            (F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z),
              jetTotalDeriv F_q
                (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z))) *
        squareLagrangianFeedbackJacobian hκ hweight F_q Z := by
  ext r c
  let p := (jetIdxLowerEquivFin (2 * n) κ hweight).symm c
  let emb : JetIdx 0 (subOneIntMultiIndex R) :=
    ⟨p.comp, p.order, p.lower_le, le_trans p.order_le (subOneIntMultiIndex_le_of_le hκ p.comp)⟩
  have hmat := congr_fun (congr_fun (coordJacobian_comp_packedTangentStateMap hFq hg) r) emb
  rw [Matrix.mul_apply] at hmat ⊢
  exact hmat

private lemma adaptedState_qBar_lt {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin (n - 1) → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)} {R : Fin (n - 1) → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin (n - 1) → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q)
    (hR2 : ∀ j : Fin (n - 1), 2 ≤ R j) (gLast : (Fin n → ℝ) → ℝ)
    {Zq : JetSpace 0 (subTwoIntMultiIndex R)} (hZq : Zq ∈ Ω_q) (j : Fin (n - 1)) :
    (adaptedConfigMap φ gLast ∘ F_q) Zq ⟨j.1, by omega⟩ =
      Zq ⟨j, 0, Nat.zero_le _, by
        have := hR2 j; simp only [subTwoIntMultiIndex_apply]; omega⟩ := by
  simp only [Function.comp_apply,
    adaptedConfigMap_apply_of_lt φ gLast (F_q Zq) (i := ⟨j.1, by omega⟩) j.2]
  exact hlag.leftInverse_configFlatOut_q Zq hZq j
    (by have := hR2 j; simp only [subTwoIntMultiIndex_apply]; omega)

private lemma coordJacobian_adaptedState_q_row {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin (n - 1) → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)} {R : Fin (n - 1) → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin (n - 1) → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q)
    (hR2 : ∀ j : Fin (n - 1), 2 ≤ R j) (gLast : (Fin n → ℝ) → ℝ)
    {Z : JetSpace 0 (subOneIntMultiIndex R)} (hZ : Z ∈ Ω_v) (j : Fin (n - 1)) :
    AdjointSensitivity.coordJacobian
        (packedLagrangianStateParam (adaptedConfigMap φ gLast ∘ F_q)) Z ⟨j.1, by omega⟩ =
      Pi.single ⟨j, 0, Nat.zero_le _, by
        have := hR2 j; simp only [subOneIntMultiIndex_apply]; omega⟩ (1 : ℝ) := by
  let p₀ : JetIdx 0 (subOneIntMultiIndex R) :=
    ⟨j, 0, Nat.zero_le _, by have := hR2 j; simp only [subOneIntMultiIndex_apply]; omega⟩
  have hev : (fun Z' ↦ packedLagrangianStateParam (adaptedConfigMap φ gLast ∘ F_q) Z'
      ⟨j.1, by omega⟩) =ᶠ[𝓝 Z] fun Z' ↦ Z' p₀ :=
    Filter.Eventually.mono (hlag.isOpen_vDomain.mem_nhds hZ) fun Z' hZ' ↦ by
      dsimp only
      rw [packedLagrangianStateParam_def,
        packStateEquiv_apply_of_lt _ (k := ⟨j.1, by omega⟩) (Nat.lt_of_lt_pred j.2)]
      dsimp only
      exact adaptedState_qBar_lt hlag hR2 gLast (hlag.mapsTo_qDomain hZ') j
  ext p
  rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq,
    ← AdjointSensitivity.coordGrad_apply, coordGrad_proj_jetIdx]

private lemma coordJacobian_adaptedState_v_row {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin (n - 1) → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)} {R : Fin (n - 1) → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin (n - 1) → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q)
    (hR2 : ∀ j : Fin (n - 1), 2 ≤ R j) (gLast : (Fin n → ℝ) → ℝ)
    {Z : JetSpace 0 (subOneIntMultiIndex R)} (hZ : Z ∈ Ω_v) (j : Fin (n - 1)) :
    AdjointSensitivity.coordJacobian
        (packedLagrangianStateParam (adaptedConfigMap φ gLast ∘ F_q)) Z ⟨n + j.1, by omega⟩ =
      Pi.single ⟨j, 1, Nat.zero_le _, by
        have := hR2 j; simp only [subOneIntMultiIndex_apply]; omega⟩ (1 : ℝ) := by
  let res_vq := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_subOne R)
  let res₁ := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_add_one_le R)
  let p₁ : JetIdx 0 (subOneIntMultiIndex R) :=
    ⟨j, 1, Nat.zero_le _, by have := hR2 j; simp only [subOneIntMultiIndex_apply]; omega⟩
  let q₀ : JetIdx 0 (subTwoIntMultiIndex R) :=
    ⟨j, 0, Nat.zero_le _, by have := hR2 j; simp only [subTwoIntMultiIndex_apply]; omega⟩
  have hev : (fun Z' ↦ packedLagrangianStateParam (adaptedConfigMap φ gLast ∘ F_q) Z'
      ⟨n + j.1, by omega⟩) =ᶠ[𝓝 Z] fun Z' ↦ Z' p₁ :=
    Filter.Eventually.mono (hlag.isOpen_vDomain.mem_nhds hZ) fun Z' hZ' ↦ by
      dsimp only
      rw [packedLagrangianStateParam_def,
        packStateEquiv_apply_of_ge _ (k := ⟨n + j.1, by omega⟩) (by simp)]
      dsimp only
      have hevq :
          (fun Zq' ↦ (adaptedConfigMap φ gLast ∘ F_q) Zq' ⟨j.1, by omega⟩) =ᶠ[𝓝 (res_vq Z')]
            fun Zq' ↦ Zq' q₀ :=
        Filter.Eventually.mono (hlag.isOpen_qDomain.mem_nhds (hlag.mapsTo_qDomain hZ'))
          fun Zq' hZq' ↦ adaptedState_qBar_lt hlag hR2 gLast hZq' j
      have hreq : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁ Z') =
          res_vq Z' := by ext q; rfl
      have hidx_eq : (⟨n + j.1 - n, by omega⟩ : Fin n) = ⟨j.1, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel_left n j.1)
      rw [hidx_eq, jetTotalDeriv_apply, hreq, hevq.fderiv_eq]
      change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q₀) (res_vq Z')
        (jetShiftCLM (subTwoIntMultiIndex R) (res₁ Z')) = Z' p₁
      rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply, jetShiftCLM_apply]; rfl
  ext p
  rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq,
    ← AdjointSensitivity.coordGrad_apply, coordGrad_proj_jetIdx]

private lemma coordJacobian_adaptedState_lastVel_row {n m : ℕ} (hn : 2 ≤ n) {R : Fin m → ℕ}
    (g : (Fin n → ℝ) → (Fin n → ℝ))
    (F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ))
    (Z : JetSpace 0 (subOneIntMultiIndex R)) :
    AdjointSensitivity.coordJacobian (packedLagrangianStateParam (g ∘ F_q)) Z
        ⟨2 * n - 1, by omega⟩ =
      AdjointSensitivity.coordJacobian
        (fun Z' ↦ jetTotalDeriv (g ∘ F_q)
          (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z'))
        Z ⟨n - 1, by omega⟩ := by
  have hev : (fun Z' ↦ packedLagrangianStateParam (g ∘ F_q) Z' ⟨2 * n - 1, by omega⟩) =ᶠ[𝓝 Z]
      fun Z' ↦ jetTotalDeriv (g ∘ F_q)
        (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z') ⟨n - 1, by omega⟩ :=
    Filter.Eventually.of_forall fun Z' ↦ by
      dsimp only
      rw [packedLagrangianStateParam_def,
        packStateEquiv_apply_of_ge _ (k := ⟨2 * n - 1, by omega⟩) (show n ≤ 2 * n - 1 by omega)]
      dsimp only
      exact congr_arg _ (Fin.ext (by dsimp only; omega))
  ext p
  rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq,
    ← AdjointSensitivity.coordJacobian_apply]

private def canonicalJetEquiv (m : ℕ) (j₀ : Fin m) :
    (Fin m ⊕ Fin m ⊕ Fin 2) ≃ JetIdx 0 (subOneIntMultiIndex (canonicalKappa m j₀)) where
  toFun
    | Sum.inl j => ⟨j, 0, Nat.zero_le _, by by_cases hj : j = j₀ <;> simp [hj]⟩
    | Sum.inr (Sum.inl j) => ⟨j, 1, Nat.zero_le _, by by_cases hj : j = j₀ <;> simp [hj]⟩
    | Sum.inr (Sum.inr 0) => ⟨j₀, 2, Nat.zero_le _, by simp⟩
    | Sum.inr (Sum.inr 1) => ⟨j₀, 3, Nat.zero_le _, by simp⟩
  invFun p :=
    if p.order = 0 then Sum.inl p.comp
    else if p.order = 1 then Sum.inr (Sum.inl p.comp)
    else if p.order = 2 then Sum.inr (Sum.inr 0)
    else Sum.inr (Sum.inr 1)
  left_inv x := by
    rcases x with j | j | idx
    · simp
    · simp
    · fin_cases idx <;> simp
  right_inv p := by
    rcases p with ⟨j, α, _, hB⟩
    by_cases hj : j = j₀
    · subst hj; simp only [subOneIntMultiIndex_apply, canonicalKappa_apply_self] at hB
      have hα : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by omega
      rcases hα with rfl | rfl | rfl | rfl <;> rfl
    · simp only [subOneIntMultiIndex_apply, canonicalKappa_apply_of_ne j₀ j hj] at hB
      have hα : α = 0 ∨ α = 1 := by omega
      rcases hα with rfl | rfl <;> rfl

private def canonicalRowEquiv (n : ℕ) (hn : 2 ≤ n) :
    (Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2) ≃ Fin (2 * n) where
  toFun
    | Sum.inl j => ⟨j.1, by omega⟩
    | Sum.inr (Sum.inl j) => ⟨n + j.1, by omega⟩
    | Sum.inr (Sum.inr 0) => ⟨n - 1, by omega⟩
    | Sum.inr (Sum.inr 1) => ⟨2 * n - 1, by omega⟩
  invFun r :=
    if h1 : r.1 < n - 1 then Sum.inl ⟨r.1, h1⟩
    else if h2 : r.1 = n - 1 then Sum.inr (Sum.inr 0)
    else if h3 : r.1 < n + (n - 1) then Sum.inr (Sum.inl ⟨r.1 - n, by omega⟩)
    else Sum.inr (Sum.inr 1)
  left_inv x := by
    rcases x with j | j | idx
    · simp [j.2]
    · simp [show ¬ (n + j.1 < n - 1) by omega, show n + j.1 ≠ n - 1 by omega,
        show n + j.1 < n + (n - 1) by omega]
    · fin_cases idx
      · simp
      · simp [show ¬ (2 * n - 1 < n - 1) by omega, show 2 * n - 1 ≠ n - 1 by omega,
          show ¬ (2 * n - 1 < n + (n - 1)) by omega]
  right_inv r := by
    dsimp only; split_ifs with h1 h2 h3
    · rfl
    · ext; dsimp only; omega
    · ext; dsimp only; omega
    · ext; dsimp only; omega

/-- **Determinant Formula for Canonical `κ` (`\label{jacobian_1}`, Remark 1)**:
for `κ = canonicalKappa (n - 1) j₀` with `R j₀ = 4`, the adapted `2n × 2n` Lagrangian feedback
Jacobian has determinant `± (∂F^n_{qBar} / ∂y^{j₀}_{[2]})^2`, so `squareLagrangianFeedbackJacobian`
is invertible at `Z ∈ Ω_v` if and only if `∂F^n_{qBar} / ∂y^{j₀}_{[2]}(Z|_{[0, R-2]}) ≠ 0`. -/
theorem det_adaptedLagrangianFeedbackJacobian_canonicalKappa {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin (n - 1) → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)} {R : Fin (n - 1) → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin (n - 1) → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q)
    (hR : ∀ j : Fin (n - 1), 2 ≤ R j ∧ R j ≤ 4)
    {gLast : (Fin n → ℝ) → ℝ}
    (hg_cd : ContDiffOn ℝ ∞ (adaptedConfigMap φ gLast) U_q)
    (hg_reg : ∀ q ∈ U_q, IsUnit (AdjointSensitivity.coordJacobian (adaptedConfigMap φ gLast) q))
    {j₀ : Fin (n - 1)} (hRj₀ : R j₀ = 4)
    {Z : JetSpace 0 (subOneIntMultiIndex R)} (hZ : Z ∈ Ω_v) :
    let κ := canonicalKappa (n - 1) j₀
    have hκ : κ ≤ R := IsCanonicalKappa.le hR ⟨j₀, hRj₀, rfl⟩
    have hw : multiIndexWeight κ = 2 * n := IsCanonicalKappa.weight hn ⟨j₀, hRj₀, rfl⟩
    let g := adaptedConfigMap φ gLast
    let Z_q := jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z
    let d₀ := AdjointSensitivity.coordJacobian (g ∘ F_q) Z_q ⟨n - 1, by omega⟩
      ⟨j₀, 2, Nat.zero_le _, by simp; omega⟩
    (∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (squareLagrangianFeedbackJacobian hκ hw (g ∘ F_q) Z).det = s * d₀ ^ 2) ∧
    (IsUnit (squareLagrangianFeedbackJacobian hκ hw F_q Z) ↔ d₀ ≠ 0) := by
  let κ := canonicalKappa (n - 1) j₀
  have hκ : κ ≤ R := IsCanonicalKappa.le hR ⟨j₀, hRj₀, rfl⟩
  have hw : multiIndexWeight κ = 2 * n := IsCanonicalKappa.weight hn ⟨j₀, hRj₀, rfl⟩
  let g := adaptedConfigMap φ gLast
  let res_vq := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_subOne R)
  let res₁ := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_add_one_le R)
  let Z_q := res_vq Z
  have hZq : Z_q ∈ Ω_q := hlag.mapsTo_qDomain hZ
  have hR2 : ∀ j : Fin (n - 1), 2 ≤ R j := fun j ↦ (hR j).1
  let d₀ := AdjointSensitivity.coordJacobian (g ∘ F_q) Z_q ⟨n - 1, by omega⟩
    ⟨j₀, 2, Nat.zero_le _, by simp; omega⟩
  let eCol := canonicalJetEquiv (n - 1) j₀
  let eRow := canonicalRowEquiv n hn
  let eColFin : ((Fin (n - 1) ⊕ Fin (n - 1)) ⊕ Fin 2) ≃ JetIdx 0 (subOneIntMultiIndex κ) :=
    (Equiv.sumAssoc (Fin (n - 1)) (Fin (n - 1)) (Fin 2)).trans eCol
  let eRowFin : ((Fin (n - 1) ⊕ Fin (n - 1)) ⊕ Fin 2) ≃ Fin (2 * n) :=
    (Equiv.sumAssoc (Fin (n - 1)) (Fin (n - 1)) (Fin 2)).trans eRow
  let M_block : Matrix ((Fin (n - 1) ⊕ Fin (n - 1)) ⊕ Fin 2)
      ((Fin (n - 1) ⊕ Fin (n - 1)) ⊕ Fin 2) ℝ :=
    Matrix.reindex eRowFin.symm eColFin.symm (lagrangianFeedbackJacobian hκ (g ∘ F_q) Z)
  have hFq_d := (hlag.contDiffOn_qParam.contDiffAt
    (hlag.isOpen_qDomain.mem_nhds hZq)).differentiableAt (by simp)
  have hg_c2 : ContDiffAt ℝ 2 g (F_q Z_q) :=
    (hg_cd.contDiffAt (hlag.isOpen_configDomain.mem_nhds
      (hlag.mapsTo_configDomain Z_q hZq))).of_le (by simp)
  have hg_d := (hg_c2.of_le one_le_two).differentiableAt one_ne_zero
  have hrow_q := coordJacobian_adaptedState_q_row hlag hR2 gLast hZ
  have hrow_v := coordJacobian_adaptedState_v_row hlag hR2 gLast hZ
  have htop_left : ∀ a b : Fin (n - 1) ⊕ Fin (n - 1),
      M_block (Sum.inl a) (Sum.inl b) = (1 : Matrix (Fin (n - 1) ⊕ Fin (n - 1)) _ ℝ) a b := by
    intro a b; rcases a with j | j <;> rcases b with k | k
    · change AdjointSensitivity.coordJacobian
          (packedLagrangianStateParam (adaptedConfigMap φ gLast ∘ F_q)) Z
          ⟨j.1, by omega⟩ ⟨k, 0, Nat.zero_le _, by
            have := hR2 k; simp only [subOneIntMultiIndex_apply]; omega⟩ =
        (1 : Matrix (Fin (n - 1) ⊕ Fin (n - 1)) _ ℝ) (Sum.inl j) (Sum.inl k)
      rw [hrow_q]
      by_cases hjk : j = k
      · subst hjk; simp
      · exact (Pi.single_eq_of_ne (M := fun _ ↦ ℝ)
          (fun h ↦ hjk (congr_arg JetIdx.comp h).symm)
          (1 : ℝ)).trans (Matrix.one_apply_ne (Sum.inl_injective.ne hjk)).symm
    · change AdjointSensitivity.coordJacobian
          (packedLagrangianStateParam (adaptedConfigMap φ gLast ∘ F_q)) Z
          ⟨j.1, by omega⟩ ⟨k, 1, Nat.zero_le _, by
            have := hR2 k; simp only [subOneIntMultiIndex_apply]; omega⟩ =
        (1 : Matrix (Fin (n - 1) ⊕ Fin (n - 1)) _ ℝ) (Sum.inl j) (Sum.inr k)
      rw [hrow_q]
      exact (Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (fun h ↦ by
        have := congr_arg JetIdx.order h; dsimp only at this; omega)
        (1 : ℝ)).trans (Matrix.one_apply_ne (by simp)).symm
    · change AdjointSensitivity.coordJacobian
          (packedLagrangianStateParam (adaptedConfigMap φ gLast ∘ F_q)) Z
          ⟨n + j.1, by omega⟩ ⟨k, 0, Nat.zero_le _, by
            have := hR2 k; simp only [subOneIntMultiIndex_apply]; omega⟩ =
        (1 : Matrix (Fin (n - 1) ⊕ Fin (n - 1)) _ ℝ) (Sum.inr j) (Sum.inl k)
      rw [hrow_v]
      exact (Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (fun h ↦ by
        have := congr_arg JetIdx.order h; dsimp only at this; omega)
        (1 : ℝ)).trans (Matrix.one_apply_ne (by simp)).symm
    · change AdjointSensitivity.coordJacobian
          (packedLagrangianStateParam (adaptedConfigMap φ gLast ∘ F_q)) Z
          ⟨n + j.1, by omega⟩ ⟨k, 1, Nat.zero_le _, by
            have := hR2 k; simp only [subOneIntMultiIndex_apply]; omega⟩ =
        (1 : Matrix (Fin (n - 1) ⊕ Fin (n - 1)) _ ℝ) (Sum.inr j) (Sum.inr k)
      rw [hrow_v]
      by_cases hjk : j = k
      · subst hjk; simp
      · exact (Pi.single_eq_of_ne (M := fun _ ↦ ℝ)
          (fun h ↦ hjk (congr_arg JetIdx.comp h).symm)
          (1 : ℝ)).trans (Matrix.one_apply_ne (Sum.inr_injective.ne hjk)).symm
  have htop_right : ∀ (a : Fin (n - 1) ⊕ Fin (n - 1)) (b : Fin 2),
      M_block (Sum.inl a) (Sum.inr b) = 0 := by
    intro a b; rcases a with j | j <;> fin_cases b
    · change AdjointSensitivity.coordJacobian
          (packedLagrangianStateParam (adaptedConfigMap φ gLast ∘ F_q)) Z
          ⟨j.1, by omega⟩ ⟨j₀, 2, Nat.zero_le _, by simp; omega⟩ = 0
      rw [hrow_q]
      exact Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (fun h ↦ by
        have := congr_arg JetIdx.order h; dsimp only at this; omega) (1 : ℝ)
    · change AdjointSensitivity.coordJacobian
          (packedLagrangianStateParam (adaptedConfigMap φ gLast ∘ F_q)) Z
          ⟨j.1, by omega⟩ ⟨j₀, 3, Nat.zero_le _, by simp; omega⟩ = 0
      rw [hrow_q]
      exact Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (fun h ↦ by
        have := congr_arg JetIdx.order h; dsimp only at this; omega) (1 : ℝ)
    · change AdjointSensitivity.coordJacobian
          (packedLagrangianStateParam (adaptedConfigMap φ gLast ∘ F_q)) Z
          ⟨n + j.1, by omega⟩ ⟨j₀, 2, Nat.zero_le _, by simp; omega⟩ = 0
      rw [hrow_v]
      exact Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (fun h ↦ by
        have := congr_arg JetIdx.order h; dsimp only at this; omega) (1 : ℝ)
    · change AdjointSensitivity.coordJacobian
          (packedLagrangianStateParam (adaptedConfigMap φ gLast ∘ F_q)) Z
          ⟨n + j.1, by omega⟩ ⟨j₀, 3, Nat.zero_le _, by simp; omega⟩ = 0
      rw [hrow_v]
      exact Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (fun h ↦ by
        have := congr_arg JetIdx.order h; dsimp only at this; omega) (1 : ℝ)
  have hb00 : M_block (Sum.inr 0) (Sum.inr 0) = d₀ := by
    have h2_le : ((2 : ℕ) : ℤ) ≤ subOneIntMultiIndex R j₀ := by
      simp only [subOneIntMultiIndex_apply]; omega
    change AdjointSensitivity.coordJacobian (packedLagrangianStateParam (g ∘ F_q)) Z
      ⟨n - 1, by omega⟩ ⟨j₀, 2, Nat.zero_le _, h2_le⟩ = d₀
    have hev : (fun Z' ↦ packedLagrangianStateParam (g ∘ F_q) Z' ⟨n - 1, by omega⟩) =ᶠ[𝓝 Z]
        fun Z' ↦ (g ∘ F_q) (res_vq Z') ⟨n - 1, by omega⟩ :=
      Filter.Eventually.of_forall fun Z' ↦
        packStateEquiv_apply_of_lt _ (k := ⟨n - 1, by omega⟩) (Nat.sub_lt (by omega) Nat.one_pos)
    rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq]
    have hcomp := ((differentiableAt_pi.mp (hg_d.comp Z_q hFq_d))
      ⟨n - 1, by omega⟩).hasFDerivAt.comp Z res_vq.hasFDerivAt
    change fderiv ℝ (((fun x ↦ (g ∘ F_q) x ⟨n - 1, by omega⟩) ∘ res_vq)) Z _ = d₀
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
      jetRestrict_single_of_le (subTwoIntMultiIndex_le_subOne R) j₀ 2 h2_le
        (by simp; omega), ← AdjointSensitivity.coordJacobian_apply]
  have hb01 : M_block (Sum.inr 0) (Sum.inr 1) = 0 := by
    have h3_le : ((3 : ℕ) : ℤ) ≤ subOneIntMultiIndex R j₀ := by
      simp only [subOneIntMultiIndex_apply]; omega
    change AdjointSensitivity.coordJacobian (packedLagrangianStateParam (g ∘ F_q)) Z
      ⟨n - 1, by omega⟩ ⟨j₀, 3, Nat.zero_le _, h3_le⟩ = 0
    have hev : (fun Z' ↦ packedLagrangianStateParam (g ∘ F_q) Z' ⟨n - 1, by omega⟩) =ᶠ[𝓝 Z]
        fun Z' ↦ (g ∘ F_q) (res_vq Z') ⟨n - 1, by omega⟩ :=
      Filter.Eventually.of_forall fun Z' ↦
        packStateEquiv_apply_of_lt _ (k := ⟨n - 1, by omega⟩) (Nat.sub_lt (by omega) Nat.one_pos)
    rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq]
    have hcomp := ((differentiableAt_pi.mp (hg_d.comp Z_q hFq_d))
      ⟨n - 1, by omega⟩).hasFDerivAt.comp Z res_vq.hasFDerivAt
    change fderiv ℝ (((fun x ↦ (g ∘ F_q) x ⟨n - 1, by omega⟩) ∘ res_vq)) Z _ = 0
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
      jetRestrict_single_of_gt (subTwoIntMultiIndex_le_subOne R) j₀ 3 (by simp; omega)
        (by simp; omega), map_zero]
  have hb11 : M_block (Sum.inr 1) (Sum.inr 1) = d₀ := by
    have h3_le : ((3 : ℕ) : ℤ) ≤ subOneIntMultiIndex R j₀ := by
      simp only [subOneIntMultiIndex_apply]; omega
    change AdjointSensitivity.coordJacobian (packedLagrangianStateParam (g ∘ F_q)) Z
      ⟨2 * n - 1, by omega⟩ ⟨j₀, 3, Nat.zero_le _, h3_le⟩ = d₀
    rw [coordJacobian_adaptedState_lastVel_row hn g F_q Z]
    have hreq : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁ Z) =
        Z_q := by ext q; rfl
    have hgFq_c2 : ContDiffAt ℝ 2 (fun Zq' ↦ (g ∘ F_q) Zq' ⟨n - 1, by omega⟩)
        (jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁ Z)) := by
      rw [hreq]
      exact (((contDiffOn_pi.mp (hg_cd.comp hlag.contDiffOn_qParam hlag.mapsTo_configDomain))
        ⟨n - 1, by omega⟩).contDiffAt (hlag.isOpen_qDomain.mem_nhds hZq)).of_le (by simp)
    have htd_d : DifferentiableAt ℝ
        (fun Y' ↦ jetTotalDeriv (g ∘ F_q) Y' ⟨n - 1, by omega⟩) (res₁ Z) := by
      have hcd := contDiffOn_jetTotalDeriv hlag.isOpen_qDomain
        (hg_cd.comp hlag.contDiffOn_qParam hlag.mapsTo_configDomain)
      exact ((contDiffOn_pi.mp hcd) ⟨n - 1, by omega⟩).contDiffAt
        ((hlag.isOpen_qDomain.preimage
          (jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R))).continuous).mem_nhds
          (by change jetRestrict _ _ (res₁ Z) ∈ Ω_q; rw [hreq]; exact hZq))
        |>.differentiableAt (by simp)
    have hcomp := htd_d.hasFDerivAt.comp Z res₁.hasFDerivAt
    rw [AdjointSensitivity.coordJacobian_apply]
    change fderiv ℝ (((fun Y' ↦ jetTotalDeriv (g ∘ F_q) Y' ⟨n - 1, by omega⟩) ∘ res₁)) Z _ = d₀
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
      jetRestrict_single_of_le (subTwoIntMultiIndex_add_one_le R) j₀ 3 h3_le
        (by simp; omega), ← AdjointSensitivity.coordJacobian_apply]
    have htop := coordJacobian_jetTotalDeriv_top (B := subTwoIntMultiIndex R)
      hgFq_c2 j₀ 2 (by simp; omega)
    rw [hreq] at htop; exact htop
  have hM_block_eq : M_block =
      Matrix.fromBlocks (1 : Matrix (Fin (n - 1) ⊕ Fin (n - 1)) _ ℝ) 0
        (Matrix.of fun i j ↦ M_block (Sum.inr i) (Sum.inl j))
        (Matrix.of fun i j ↦ M_block (Sum.inr i) (Sum.inr j)) := by
    ext a b; rcases a with a | a <;> rcases b with b | b
    · exact htop_left a b
    · exact htop_right a b
    · rfl
    · rfl
  have hdet_Mblock : M_block.det = d₀ ^ 2 := by
    rw [hM_block_eq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_fin_two]
    simp only [Matrix.of_apply, hb00, hb01, hb11]; ring
  let eColFinIdx : ((Fin (n - 1) ⊕ Fin (n - 1)) ⊕ Fin 2) ≃ Fin (2 * n) :=
    eColFin.trans (jetIdxLowerEquivFin (2 * n) κ hw)
  let σ : Equiv.Perm (Fin (2 * n)) := eRowFin.symm.trans eColFinIdx
  have hreidx_sq :
      (Matrix.reindex eColFinIdx eColFinIdx M_block).submatrix σ id =
        squareLagrangianFeedbackJacobian hκ hw (g ∘ F_q) Z := by
    ext r c
    simp [σ, eColFinIdx, eColFin, eRowFin, M_block, squareLagrangianFeedbackJacobian_def,
      squarePartialJacLower_def, Matrix.reindex_apply]
  have hdet_bar : (squareLagrangianFeedbackJacobian hκ hw (g ∘ F_q) Z).det =
      (Equiv.Perm.sign σ : ℝ) * d₀ ^ 2 := by
    rw [← hreidx_sq, Matrix.det_permute, Matrix.det_reindex_self, hdet_Mblock]
  refine ⟨⟨(Equiv.Perm.sign σ : ℝ), ?_, hdet_bar⟩, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
    · left; simp [h1]
    · right; simp [hm1]
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hchain := squareLagrangianFeedbackJacobian_comp_adapted hκ hw
      (((hlag.contDiffOn_qParam.contDiffAt (hlag.isOpen_qDomain.mem_nhds hZq)).of_le (by simp)))
      hg_c2
    have hdet_mul := congr_arg Matrix.det hchain
    rw [Matrix.det_mul, hdet_bar] at hdet_mul
    have hT_unit : IsUnit (AdjointSensitivity.coordJacobian (packedTangentStateMap g)
        (packStateEquiv n (F_q Z_q, jetTotalDeriv F_q (res₁ Z)))) := by
      rw [isUnit_coordJacobian_packedTangentStateMap_iff _ hg_c2]
      exact hg_reg (F_q Z_q) (hlag.mapsTo_configDomain Z_q hZq)
    have hT_det : (AdjointSensitivity.coordJacobian (packedTangentStateMap g)
        (packStateEquiv n (F_q Z_q, jetTotalDeriv F_q (res₁ Z)))).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hT_unit)
    have hsig_ne : ((Equiv.Perm.sign σ : ℤ) : ℝ) ≠ 0 := by simp [Units.ne_zero]
    refine ⟨fun hJ ↦ ?_, fun hd0 ↦ ?_⟩
    · have hnz : ((Equiv.Perm.sign σ : ℤ) : ℝ) * d₀ ^ 2 ≠ 0 := by
        rw [hdet_mul]; exact mul_ne_zero hT_det hJ
      intro hd0
      have hd0' : d₀ = 0 := hd0
      rw [hd0'] at hnz
      simp at hnz
    · intro hJ; rw [hJ, mul_zero] at hdet_mul
      exact mul_ne_zero hsig_ne (pow_ne_zero 2 hd0) hdet_mul

/-- **Equilibrium Singularity of Non-Canonical Multi-Indices (`\label{equi_cons_2}`,
Theorem 5(ii))**: at an equilibrium jet `Y_eq ∈ Ω_v` satisfying the Rathinam–Murray vanishing
condition `∀ j, ∂F^n_{vBar} / ∂y^j_{[2]}(Y_eq) = 0`, any multi-index `κ ≤ R` with `#κ = 2n` that
is NOT of the canonical form `IsCanonicalKappa R κ` has singular `squareLagrangianFeedbackJacobian`
(`det = 0` and `¬ IsUnit`). -/
theorem not_isUnit_lagrangianFeedbackJacobian_at_equilibrium_of_not_canonical {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin (n - 1) → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)} {R : Fin (n - 1) → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin (n - 1) → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q)
    (hR : ∀ j : Fin (n - 1), 2 ≤ R j ∧ R j ≤ 4)
    {gLast : (Fin n → ℝ) → ℝ}
    (hg_cd : ContDiffOn ℝ ∞ (adaptedConfigMap φ gLast) U_q)
    (hg_reg : ∀ q ∈ U_q, IsUnit (AdjointSensitivity.coordJacobian (adaptedConfigMap φ gLast) q))
    {Y_eq : JetSpace 0 (subOneIntMultiIndex R)} (hYeq : Y_eq ∈ Ω_v)
    (hRM : ∀ (j : Fin (n - 1)) (h2 : (2 : ℤ) ≤ subOneIntMultiIndex R j),
      AdjointSensitivity.coordJacobian
        (fun Z' ↦ jetTotalDeriv (adaptedConfigMap φ gLast ∘ F_q)
          (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z'))
        Y_eq ⟨n - 1, by omega⟩ ⟨j, 2, Nat.zero_le _, h2⟩ = 0)
    {κ : Fin (n - 1) → ℕ} (hκ : κ ≤ R) (hweight : multiIndexWeight κ = 2 * n)
    (hnot_can : ¬ IsCanonicalKappa R κ) :
    (squareLagrangianFeedbackJacobian hκ hweight (adaptedConfigMap φ gLast ∘ F_q) Y_eq).det = 0 ∧
      (squareLagrangianFeedbackJacobian hκ hweight F_q Y_eq).det = 0 ∧
      ¬ IsUnit (squareLagrangianFeedbackJacobian hκ hweight F_q Y_eq) := by
  let g := adaptedConfigMap φ gLast
  let res_vq := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_subOne R)
  let res₁ := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_add_one_le R)
  let M_bar := squareLagrangianFeedbackJacobian hκ hweight (g ∘ F_q) Y_eq
  have hZq : res_vq Y_eq ∈ Ω_q := hlag.mapsTo_qDomain hYeq
  have hR2 : ∀ j : Fin (n - 1), 2 ≤ R j := fun j ↦ (hR j).1
  have hrow_q := coordJacobian_adaptedState_q_row hlag hR2 gLast hYeq
  have hrow_v := coordJacobian_adaptedState_v_row hlag hR2 gLast hYeq
  have hdet_bar0 : M_bar.det = 0 := by
    by_cases hle1 : ∃ j : Fin (n - 1), κ j ≤ 1
    · rcases hle1 with ⟨j, hj1⟩
      refine Matrix.det_eq_zero_of_row_eq_zero ⟨n + j.1, by omega⟩ fun c ↦ ?_
      let p := (jetIdxLowerEquivFin (2 * n) κ hweight).symm c
      dsimp only [M_bar, squareLagrangianFeedbackJacobian_def, squarePartialJacLower_def,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
        partialJacLower_apply, g]
      rw [hrow_v]
      refine Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (fun h ↦ ?_) (1 : ℝ)
      have hcomp := congr_arg JetIdx.comp h
      have hord := congr_arg JetIdx.order h
      dsimp only at hcomp hord
      have hcomp' : p.comp = j := hcomp
      have hord' : p.order = 1 := hord
      have hb := p.order_le
      simp only [subOneIntMultiIndex_apply, hcomp', hord'] at hb
      omega
    · push Not at hle1
      have hge2 : ∀ j : Fin (n - 1), 2 ≤ κ j ∧ κ j ≤ 4 := fun j ↦
        ⟨hle1 j, le_trans (hκ j) (hR j).2⟩
      have hsum_excess : ∑ j : Fin (n - 1), (κ j - 2) = 2 := by
        have hadd : ∑ j : Fin (n - 1), ((κ j - 2) + 2) = multiIndexWeight κ :=
          Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hge2 j).1
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, hweight] at hadd
        omega
      have hno4 : ∀ j : Fin (n - 1), κ j ≠ 4 := by
        intro j hj4
        have hex_j : κ j - 2 = 2 := by omega
        have hothers : ∀ k : Fin (n - 1), k ≠ j → κ k = 2 := by
          intro k hkj
          have hmem : j ∈ (Finset.univ : Finset (Fin (n - 1))) := Finset.mem_univ _
          have hsum_er := hsum_excess
          rw [← Finset.add_sum_erase _ _ hmem, hex_j] at hsum_er
          have h0 : ∑ x ∈ Finset.univ.erase j, (κ x - 2) = 0 := by omega
          have hk0 := (Finset.sum_eq_zero_iff.mp h0) k
            (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ _⟩)
          have := (hge2 k).1; omega
        have hRj4 : R j = 4 := le_antisymm (hR j).2 (hj4 ▸ hκ j)
        refine hnot_can ⟨j, hRj4, funext fun k ↦ ?_⟩
        by_cases hkj : k = j
        · subst hkj; simp [hj4]
        · simp [hkj, hothers k hkj]
      have hle3 : ∀ j : Fin (n - 1), κ j - 2 ≤ 1 := fun j ↦ by
        have := (hge2 j).2; have := hno4 j; omega
      obtain ⟨j₁, hj₁_ne⟩ : ∃ j₁ : Fin (n - 1), κ j₁ - 2 ≠ 0 := by
        by_contra hall0; push Not at hall0; simp [hall0] at hsum_excess
      have hj₁_eq : κ j₁ - 2 = 1 := by have := hle3 j₁; omega
      obtain ⟨j₂, hj₂_mem, hj₂_ne⟩ : ∃ j₂ ∈ Finset.univ.erase j₁, κ j₂ - 2 ≠ 0 := by
        by_contra hall0; push Not at hall0
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), hj₁_eq,
          Finset.sum_eq_zero (fun k hk ↦ hall0 k hk)] at hsum_excess
        omega
      have hj₂_ne_j₁ : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂_mem).1
      have hj₂_eq : κ j₂ - 2 = 1 := by have := hle3 j₂; omega
      let p₁ : JetIdx 0 (subOneIntMultiIndex κ) :=
        ⟨j₁, 2, Nat.zero_le _, by simp only [subOneIntMultiIndex_apply]; omega⟩
      let p₂ : JetIdx 0 (subOneIntMultiIndex κ) :=
        ⟨j₂, 2, Nat.zero_le _, by simp only [subOneIntMultiIndex_apply]; omega⟩
      let c₁ := jetIdxLowerEquivFin (2 * n) κ hweight p₁
      let c₂ := jetIdxLowerEquivFin (2 * n) κ hweight p₂
      have hc_ne : c₁ ≠ c₂ := fun h ↦ hj₂_ne_j₁ (congr_arg JetIdx.comp
        ((jetIdxLowerEquivFin (2 * n) κ hweight).injective h)).symm
      have hcol_zero_other : ∀ (c : Fin (2 * n)) (r : Fin (2 * n)),
          (c = c₁ ∨ c = c₂) → r ≠ ⟨n - 1, by omega⟩ → M_bar r c = 0 := by
        intro c r hc hr
        have hp_ord : ((jetIdxLowerEquivFin (2 * n) κ hweight).symm c).order = 2 := by
          rcases hc with rfl | rfl <;> simp [c₁, c₂, p₁, p₂]
        have hp_kappa : κ ((jetIdxLowerEquivFin (2 * n) κ hweight).symm c).comp = 3 := by
          rcases hc with rfl | rfl <;> simp [c₁, c₂, p₁, p₂] <;> omega
        by_cases hr1 : r.1 < n - 1
        · let j : Fin (n - 1) := ⟨r.1, hr1⟩
          have hr_eq : r = ⟨j.1, by omega⟩ := rfl
          rw [hr_eq]
          dsimp only [M_bar, squareLagrangianFeedbackJacobian_def, squarePartialJacLower_def,
            Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
            partialJacLower_apply, g]
          rw [hrow_q]
          refine Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (fun h ↦ ?_) (1 : ℝ)
          have hord := congr_arg JetIdx.order h
          dsimp only at hord; omega
        · by_cases hr2 : r.1 < n + (n - 1)
          · have hge_n : n ≤ r.1 := by
              have : r.1 ≠ n - 1 := fun heq ↦ hr (Fin.ext heq); omega
            let j : Fin (n - 1) := ⟨r.1 - n, by omega⟩
            have hr_eq : r = ⟨n + j.1, by omega⟩ := by ext; dsimp [j]; omega
            rw [hr_eq]
            dsimp only [M_bar, squareLagrangianFeedbackJacobian_def, squarePartialJacLower_def,
              Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
              partialJacLower_apply, g]
            rw [hrow_v]
            refine Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (fun h ↦ ?_) (1 : ℝ)
            have hord := congr_arg JetIdx.order h
            dsimp only at hord; omega
          · have hr_last : r = ⟨2 * n - 1, by omega⟩ := by
              have : r.1 ≠ n - 1 := fun heq ↦ hr (Fin.ext heq)
              ext; dsimp only; omega
            rw [hr_last]
            dsimp only [M_bar, squareLagrangianFeedbackJacobian_def, squarePartialJacLower_def,
              Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
              partialJacLower_apply]
            rw [coordJacobian_adaptedState_lastVel_row hn g F_q Y_eq]
            let j_c := ((jetIdxLowerEquivFin (2 * n) κ hweight).symm c).comp
            have h2_le : (2 : ℤ) ≤ subOneIntMultiIndex R j_c := by
              have hle_R : κ j_c ≤ R j_c := hκ j_c
              have hk3 : κ j_c = 3 := hp_kappa
              simp only [subOneIntMultiIndex_apply]; omega
            have hidx_eq : (⟨((jetIdxLowerEquivFin (2 * n) κ hweight).symm c).comp,
                ((jetIdxLowerEquivFin (2 * n) κ hweight).symm c).order,
                ((jetIdxLowerEquivFin (2 * n) κ hweight).symm c).lower_le,
                le_trans ((jetIdxLowerEquivFin (2 * n) κ hweight).symm c).order_le
                  (subOneIntMultiIndex_le_of_le hκ _)⟩ : JetIdx 0 (subOneIntMultiIndex R)) =
                ⟨j_c, 2, Nat.zero_le _, h2_le⟩ := JetIdx.ext rfl hp_ord
            rw [hidx_eq]; exact hRM j_c h2_le
      let rLast : Fin (2 * n) := ⟨n - 1, by omega⟩
      by_cases ha1 : M_bar rLast c₁ = 0
      · exact Matrix.det_eq_zero_of_column_eq_zero c₁ fun r ↦ by
          by_cases hr : r = rLast
          · rwa [hr]
          · exact hcol_zero_other c₁ r (Or.inl rfl) hr
      · let s : ℝ := M_bar rLast c₂ / M_bar rLast c₁
        have hcol_dep : ∀ r : Fin (2 * n), M_bar r c₂ = s * M_bar r c₁ := fun r ↦ by
          by_cases hr : r = rLast
          · rw [hr]; simp [s, div_mul_cancel₀ _ ha1]
          · rw [hcol_zero_other c₂ r (Or.inr rfl) hr, hcol_zero_other c₁ r (Or.inl rfl) hr,
              mul_zero]
        have hdet_eq := Matrix.det_updateCol_add_smul_self M_bar hc_ne.symm (-s)
        have hcol0 : ∀ r : Fin (2 * n),
            (M_bar.updateCol c₂ (fun i ↦ M_bar i c₂ + (-s) • M_bar i c₁)) r c₂ = 0 := fun r ↦ by
          simp [Matrix.updateCol_self, smul_eq_mul, hcol_dep r]
        rw [← hdet_eq]; exact Matrix.det_eq_zero_of_column_eq_zero c₂ hcol0
  have hg_c2 : ContDiffAt ℝ 2 g (F_q (res_vq Y_eq)) :=
    (hg_cd.contDiffAt (hlag.isOpen_configDomain.mem_nhds
      (hlag.mapsTo_configDomain _ hZq))).of_le (by simp)
  have hchain := squareLagrangianFeedbackJacobian_comp_adapted hκ hweight
    (((hlag.contDiffOn_qParam.contDiffAt (hlag.isOpen_qDomain.mem_nhds hZq)).of_le (by simp))) hg_c2
  have hdet_mul := congr_arg Matrix.det hchain
  rw [Matrix.det_mul, hdet_bar0] at hdet_mul
  have hT_unit : IsUnit (AdjointSensitivity.coordJacobian (packedTangentStateMap g)
      (packStateEquiv n (F_q (res_vq Y_eq), jetTotalDeriv F_q (res₁ Y_eq)))) := by
    rw [isUnit_coordJacobian_packedTangentStateMap_iff _ hg_c2]
    exact hg_reg (F_q (res_vq Y_eq)) (hlag.mapsTo_configDomain _ hZq)
  have hT_det : (AdjointSensitivity.coordJacobian (packedTangentStateMap g)
      (packStateEquiv n (F_q (res_vq Y_eq), jetTotalDeriv F_q (res₁ Y_eq)))).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hT_unit)
  have hdet_F0 : (squareLagrangianFeedbackJacobian hκ hweight F_q Y_eq).det = 0 :=
    (mul_eq_zero.mp hdet_mul.symm).resolve_left hT_det
  refine ⟨hdet_bar0, hdet_F0, fun hU ↦ ?_⟩
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU) hdet_F0

/-- Helper for `canonicalKappa_quasiStaticFeedback_and_equilibrium_classification` given
`R j ≤ 4`. -/
theorem canonicalKappa_quasiStaticFeedback_and_equilibrium_classification_of_le_four {n : ℕ}
    (hn : 2 ≤ n)
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin (n - 1) → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)} {R : Fin (n - 1) → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin (n - 1) → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q)
    (hR_le4 : ∀ j : Fin (n - 1), R j ≤ 4)
    {gLast : (Fin n → ℝ) → ℝ}
    (hg_cd : ContDiffOn ℝ ∞ (adaptedConfigMap φ gLast) U_q)
    (hg_reg : ∀ q ∈ U_q, IsUnit (AdjointSensitivity.coordJacobian (adaptedConfigMap φ gLast) q))
    {Y₀ : JetSpace 0 (natToIntMultiIndex R)} (hY₀ : Y₀ ∈ Ω) :
    let Z₀ := jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀
    let Z_q₀ := jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z₀
    let g := adaptedConfigMap φ gLast
    (∃ (j₀ : Fin (n - 1)) (hRj₀ : R j₀ = 4),
      AdjointSensitivity.coordJacobian (g ∘ F_q) Z_q₀ ⟨n - 1, by omega⟩
        ⟨j₀, 2, Nat.zero_le _, by simp; omega⟩ ≠ 0) ∧
    (∀ (j₀ : Fin (n - 1)) (hRj₀ : R j₀ = 4),
      AdjointSensitivity.coordJacobian (g ∘ F_q) Z_q₀ ⟨n - 1, by omega⟩
        ⟨j₀, 2, Nat.zero_le _, by simp; omega⟩ ≠ 0 →
      let κ := canonicalKappa (n - 1) j₀
      have hκ : κ ≤ R := IsCanonicalKappa.le
        (lagrangianFlatOrder_bounds_and_explicit_derivs_of_le_four hn hlag hR_le4 hY₀).1
        ⟨j₀, hRj₀, rfl⟩
      have hw : multiIndexWeight κ = 2 * n := IsCanonicalKappa.weight hn ⟨j₀, hRj₀, rfl⟩
      IsUnit (squareLagrangianFeedbackJacobian hκ hw F_q Z₀) ∧
        ∃ (W_qv : Set ((Fin n → ℝ) × (Fin n → ℝ) × JetSpace 0 (subSubOneIntMultiIndex R κ)))
          (W_full : Set ((Fin n → ℝ) × (Fin n → ℝ) × JetSpace 0 (subIntMultiIndex R κ)))
          (ψ : (Fin n → ℝ) → (Fin n → ℝ) → JetSpace 0 (subSubOneIntMultiIndex R κ) →
            JetSpace 0 (subOneIntMultiIndex κ))
          (α : (Fin n → ℝ) → (Fin n → ℝ) → JetSpace 0 (subIntMultiIndex R κ) → (Fin (n - 1) → ℝ)),
          IsOpen W_qv ∧ IsOpen W_full ∧
          (∀ (q v : Fin n → ℝ) (W_low : JetSpace 0 (subSubOneIntMultiIndex R κ)),
            (q, v, W_low) ∈ W_qv →
            F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R)
              ((jetSplitSubOneCLE R κ hκ).symm (ψ q v W_low, W_low))) = q ∧
            jetTotalDeriv F_q (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R)
              ((jetSplitSubOneCLE R κ hκ).symm (ψ q v W_low, W_low))) = v) ∧
          (∀ (q v : Fin n → ℝ) (W : JetSpace 0 (subIntMultiIndex R κ)),
            (q, v, W) ∈ W_full →
            α q v W = F_u ((jetSplitNatCLE R κ hκ).symm
              (ψ q v (jetRestrict le_rfl (subSubOneIntMultiIndex_le_sub R κ) W), W)))) ∧
    (∀ {Y_eq : JetSpace 0 (subOneIntMultiIndex R)}, Y_eq ∈ Ω_v →
      (∀ (j : Fin (n - 1)) (h2 : (2 : ℤ) ≤ subOneIntMultiIndex R j),
        AdjointSensitivity.coordJacobian
          (fun Z' ↦ jetTotalDeriv (g ∘ F_q)
            (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z'))
          Y_eq ⟨n - 1, by omega⟩ ⟨j, 2, Nat.zero_le _, h2⟩ = 0) →
      ∀ {κ : Fin (n - 1) → ℕ} (hκ : κ ≤ R) (hweight : multiIndexWeight κ = 2 * n),
        ¬ IsCanonicalKappa R κ →
          (squareLagrangianFeedbackJacobian hκ hweight F_q Y_eq).det = 0 ∧
            ¬ IsUnit (squareLagrangianFeedbackJacobian hκ hweight F_q Y_eq)) := by
  have hthm3 := lagrangianFlatOrder_bounds_and_explicit_derivs_of_le_four hn hlag hR_le4 hY₀
  let Z₀ := jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀
  let Z_q₀ := jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z₀
  let g := adaptedConfigMap φ gLast
  have hZ₀ : Z₀ ∈ Ω_v := hlag.mapsTo_vDomain hY₀
  have hZq₀ : Z_q₀ ∈ Ω_q := hlag.mapsTo_qDomain hZ₀
  refine ⟨?_, fun j₀ hRj₀ hd₀ ↦ ?_, fun hYeq hRM κ hκ hw hnot ↦ ?_⟩
  · obtain ⟨j₀, h4, i, hi_ne⟩ := hthm3.2.1
    have hRj₀ : R j₀ = 4 := (hthm3.2.2 j₀ h4 ⟨i, hi_ne⟩).1
    refine ⟨j₀, hRj₀, fun hd0 ↦ ?_⟩
    have hFq_d := (hlag.contDiffOn_qParam.contDiffAt
      (hlag.isOpen_qDomain.mem_nhds hZq₀)).differentiableAt (by simp)
    have hg_d := (hg_cd.contDiffAt (hlag.isOpen_configDomain.mem_nhds
      (hlag.mapsTo_configDomain Z_q₀ hZq₀))).differentiableAt (by simp)
    let p₂ : JetIdx 0 (subTwoIntMultiIndex R) := ⟨j₀, 2, Nat.zero_le _, by simp; omega⟩
    have hcol0 : ∀ r : Fin n, AdjointSensitivity.coordJacobian (g ∘ F_q) Z_q₀ r p₂ = 0 := by
      intro r; by_cases hr : r = ⟨n - 1, by omega⟩
      · rwa [hr]
      · have hr_lt : r.1 < n - 1 := by
          have hne_val : r.1 ≠ n - 1 := fun h ↦ hr (Fin.ext h)
          omega
        have hev : (fun Zq' ↦ (g ∘ F_q) Zq' r) =ᶠ[𝓝 Z_q₀]
            fun Zq' ↦ Zq' ⟨⟨r.1, hr_lt⟩, 0, Nat.zero_le _, by
              have := (hthm3.1 ⟨r.1, hr_lt⟩).1; simp only [subTwoIntMultiIndex_apply]; omega⟩ :=
          Filter.Eventually.mono (hlag.isOpen_qDomain.mem_nhds hZq₀) fun Zq' hZq' ↦
            adaptedState_qBar_lt hlag (fun j ↦ (hthm3.1 j).1) gLast hZq' ⟨r.1, hr_lt⟩
        rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq,
          ← AdjointSensitivity.coordGrad_apply, coordGrad_proj_jetIdx]
        refine Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (fun h ↦ ?_) (1 : ℝ)
        have hord := congr_arg JetIdx.order h
        simp [p₂] at hord
    have hprod : AdjointSensitivity.coordJacobian g (F_q Z_q₀) *ᵥ
        (fun k : Fin n ↦ AdjointSensitivity.coordJacobian F_q Z_q₀ k p₂) = 0 := by
      ext r; rw [Matrix.mulVec, dotProduct]
      have hcomp := congr_fun (congr_fun (AdjointSensitivity.coordJacobian_comp hFq_d hg_d) r) p₂
      rw [Matrix.mul_apply] at hcomp; rw [← hcomp]; exact hcol0 r
    have hdet_g : IsUnit (AdjointSensitivity.coordJacobian g (F_q Z_q₀)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (hg_reg (F_q Z_q₀) (hlag.mapsTo_configDomain Z_q₀ hZq₀))
    have hvec0 : (fun k : Fin n ↦ AdjointSensitivity.coordJacobian F_q Z_q₀ k p₂) = 0 := by
      calc (fun k ↦ AdjointSensitivity.coordJacobian F_q Z_q₀ k p₂)
          = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ _ := (Matrix.one_mulVec _).symm
        _ = ((AdjointSensitivity.coordJacobian g (F_q Z_q₀))⁻¹ *
              AdjointSensitivity.coordJacobian g (F_q Z_q₀)) *ᵥ _ := by
            rw [Matrix.nonsing_inv_mul _ hdet_g]
        _ = (AdjointSensitivity.coordJacobian g (F_q Z_q₀))⁻¹ *ᵥ
              (AdjointSensitivity.coordJacobian g (F_q Z_q₀) *ᵥ _) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hprod, Matrix.mulVec_zero]
    exact hi_ne (congr_fun hvec0 i)
  · let κ := canonicalKappa (n - 1) j₀
    have hκ : κ ≤ R := IsCanonicalKappa.le hthm3.1 ⟨j₀, hRj₀, rfl⟩
    have hw : multiIndexWeight κ = 2 * n := IsCanonicalKappa.weight hn ⟨j₀, hRj₀, rfl⟩
    have hunit := (det_adaptedLagrangianFeedbackJacobian_canonicalKappa hn hlag hthm3.1
      hg_cd hg_reg hRj₀ hZ₀).2.mpr hd₀
    obtain ⟨_, hsynth⟩ := lagrangian_quasiStaticFeedback_iff hκ hw hlag.isOpen_qDomain
      hlag.isOpen_vDomain hlag.isOpen_jetDomain hlag.mapsTo_qDomain hlag.mapsTo_vDomain
      hlag.contDiffOn_qParam hlag.contDiffOn_uParam hY₀
    obtain ⟨W_qv, W_full, ψ, α, hWqv, hWfull, _, _, _, _, hψ_spec, hα_spec⟩ := hsynth hunit
    exact ⟨hunit, W_qv, W_full, ψ, α, hWqv, hWfull,
      fun q v W_low hmem ↦ ⟨(hψ_spec q v W_low hmem).2.1, (hψ_spec q v W_low hmem).2.2⟩,
      fun q v W hmem ↦ (hα_spec q v W hmem).2⟩
  · have hres := not_isUnit_lagrangianFeedbackJacobian_at_equilibrium_of_not_canonical hn hlag
      hthm3.1 hg_cd hg_reg hYeq hRM hκ hw hnot
    exact ⟨hres.2.1, hres.2.2⟩

/-- **Theorem 5 (`\label{thm_5}`, Unconditional Canonical Integrator-Chain Orders and Equilibrium
Singularity Classification)**:
for a minimally underactuated (`m = n - 1`, `2 ≤ n`) configuration-flat Lagrangian control system
with minimal flat parameterization order `R` and full-column-rank input coupling `∂f / ∂u`, in
adapted coordinates `qBar = (y¹, …, y^{n-1}, gLast(q))`:
(i) there exists `j₀ : Fin (n - 1)` with `R j₀ = 4` such that
`∂F^n_{qBar} / ∂y^{j₀}_{[2]}(Z_q₀) ≠ 0`,
and for every such `j₀` the canonical multi-index `κ = canonicalKappa (n - 1) j₀` (`R j₀` on `j₀`
and `2` on all other components) yields an invertible `2n × 2n` feedback Jacobian and hence a local
quasi-static state feedback law;
(ii) at any equilibrium jet `Y_eq` satisfying Rathinam–Murray vanishing, every multi-index
`κ ≤ R` with `#κ = 2n` that is NOT canonical has singular feedback Jacobian (`det = 0` and
`¬ IsUnit`), while a canonical `κ = canonicalKappa (n - 1) j₀` is invertible at `Y_eq` if and
only if `∂F^n_{qBar} / ∂y^{j₀}_{[2]}(Y_eq) ≠ 0` (Remark 1). -/
theorem canonicalKappa_quasiStaticFeedback_and_equilibrium_classification {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin (n - 1) → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)} {R : Fin (n - 1) → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin (n - 1) → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q)
    {gLast : (Fin n → ℝ) → ℝ}
    (hg_cd : ContDiffOn ℝ ∞ (adaptedConfigMap φ gLast) U_q)
    (hg_reg : ∀ q ∈ U_q, IsUnit (AdjointSensitivity.coordJacobian (adaptedConfigMap φ gLast) q))
    {Y₀ : JetSpace 0 (natToIntMultiIndex R)} (hY₀ : Y₀ ∈ Ω)
    (hmin : IsMinimalFlatOrder R (packedLagrangianStateParam F_q) F_u Y₀)
    (hinj_u : Function.Injective (fun w : Fin (n - 1) → ℝ ↦
      AdjointSensitivity.coordJacobian
        (fun u ↦ f (F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_nat R) Y₀))
          (F_v (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀)) u)
        (F_u Y₀) *ᵥ w)) :
    let Z₀ := jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀
    let Z_q₀ := jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z₀
    let g := adaptedConfigMap φ gLast
    (∃ (j₀ : Fin (n - 1)) (hRj₀ : R j₀ = 4),
      AdjointSensitivity.coordJacobian (g ∘ F_q) Z_q₀ ⟨n - 1, by omega⟩
        ⟨j₀, 2, Nat.zero_le _, by simp; omega⟩ ≠ 0) ∧
    (∀ (j₀ : Fin (n - 1)) (hRj₀ : R j₀ = 4),
      AdjointSensitivity.coordJacobian (g ∘ F_q) Z_q₀ ⟨n - 1, by omega⟩
        ⟨j₀, 2, Nat.zero_le _, by simp; omega⟩ ≠ 0 →
      let κ := canonicalKappa (n - 1) j₀
      have hκ : κ ≤ R := IsCanonicalKappa.le
        (lagrangianFlatOrder_bounds_and_explicit_derivs hn hlag hY₀ hmin hinj_u).1
        ⟨j₀, hRj₀, rfl⟩
      have hw : multiIndexWeight κ = 2 * n := IsCanonicalKappa.weight hn ⟨j₀, hRj₀, rfl⟩
      IsUnit (squareLagrangianFeedbackJacobian hκ hw F_q Z₀) ∧
        ∃ (W_qv : Set ((Fin n → ℝ) × (Fin n → ℝ) × JetSpace 0 (subSubOneIntMultiIndex R κ)))
          (W_full : Set ((Fin n → ℝ) × (Fin n → ℝ) × JetSpace 0 (subIntMultiIndex R κ)))
          (ψ : (Fin n → ℝ) → (Fin n → ℝ) → JetSpace 0 (subSubOneIntMultiIndex R κ) →
            JetSpace 0 (subOneIntMultiIndex κ))
          (α : (Fin n → ℝ) → (Fin n → ℝ) → JetSpace 0 (subIntMultiIndex R κ) → (Fin (n - 1) → ℝ)),
          IsOpen W_qv ∧ IsOpen W_full ∧
          (∀ (q v : Fin n → ℝ) (W_low : JetSpace 0 (subSubOneIntMultiIndex R κ)),
            (q, v, W_low) ∈ W_qv →
            F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R)
              ((jetSplitSubOneCLE R κ hκ).symm (ψ q v W_low, W_low))) = q ∧
            jetTotalDeriv F_q (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R)
              ((jetSplitSubOneCLE R κ hκ).symm (ψ q v W_low, W_low))) = v) ∧
          (∀ (q v : Fin n → ℝ) (W : JetSpace 0 (subIntMultiIndex R κ)),
            (q, v, W) ∈ W_full →
            α q v W = F_u ((jetSplitNatCLE R κ hκ).symm
              (ψ q v (jetRestrict le_rfl (subSubOneIntMultiIndex_le_sub R κ) W), W)))) ∧
    (∀ {Y_eq : JetSpace 0 (subOneIntMultiIndex R)}, Y_eq ∈ Ω_v →
      (∀ (j : Fin (n - 1)) (h2 : (2 : ℤ) ≤ subOneIntMultiIndex R j),
        AdjointSensitivity.coordJacobian
          (fun Z' ↦ jetTotalDeriv (g ∘ F_q)
            (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z'))
          Y_eq ⟨n - 1, by omega⟩ ⟨j, 2, Nat.zero_le _, h2⟩ = 0) →
      ∀ {κ : Fin (n - 1) → ℕ} (hκ : κ ≤ R) (hweight : multiIndexWeight κ = 2 * n),
        ¬ IsCanonicalKappa R κ →
          (squareLagrangianFeedbackJacobian hκ hweight F_q Y_eq).det = 0 ∧
            ¬ IsUnit (squareLagrangianFeedbackJacobian hκ hweight F_q Y_eq)) :=
  canonicalKappa_quasiStaticFeedback_and_equilibrium_classification_of_le_four hn hlag
    (lagrangianFlatOrder_le_four hn hlag hY₀ hmin hinj_u) hg_cd hg_reg hY₀

/-- **Appendix A + Theorem 5(ii)**:
when `F_q` is time-reversal invariant (`∀ Z_q ∈ Ω_q, F_q (parityFlipJet Z_q) = F_q Z_q`, as proved
from Rathinam–Murray's unactuated equation in `exists_rathinamMurrayImplicitSolution` and directly
from mechanical time-reversal symmetry `f(q, -v, u) = f(q, v, u)`), no external partial-derivative
vanishing hypothesis or external coordinate choice `gLast` is needed: at every equilibrium jet
`equilibriumJet y_s ∈ Ω_v`, every non-canonical multi-index `κ ≤ R` with `#κ = 2n` has singular
`squareLagrangianFeedbackJacobian` (`det = 0` and `¬ IsUnit`), whereas at least one canonical
`κ = canonicalKappa (n - 1) j₀` (`R j₀ = 4`) is regular at any flat point `Y₀ ∈ Ω`. -/
theorem canonicalKappa_intrinsic_and_equilibrium_parity_classification {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin (n - 1) → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)} {R : Fin (n - 1) → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin (n - 1) → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q)
    (hpar : ∀ Z_q ∈ Ω_q, F_q (parityFlipJet Z_q) = F_q Z_q)
    {Y_reg : JetSpace 0 (natToIntMultiIndex R)} (hY_reg : Y_reg ∈ Ω)
    (hmin_reg : IsMinimalFlatOrder R (packedLagrangianStateParam F_q) F_u Y_reg)
    (hinj_u_reg : Function.Injective (fun w : Fin (n - 1) → ℝ ↦
      AdjointSensitivity.coordJacobian
        (fun u ↦ f (F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_nat R) Y_reg))
          (F_v (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y_reg)) u)
        (F_u Y_reg) *ᵥ w)) :
    (∀ {Y₀ : JetSpace 0 (natToIntMultiIndex R)} (hY₀ : Y₀ ∈ Ω),
      ∃ (j₀ : Fin (n - 1)) (hRj₀ : R j₀ = 4),
        let κ := canonicalKappa (n - 1) j₀
        have hκ : κ ≤ R := IsCanonicalKappa.le
          (lagrangianFlatOrder_bounds_and_explicit_derivs_of_le_four hn hlag
            (lagrangianFlatOrder_le_four hn hlag hY_reg hmin_reg hinj_u_reg) hY₀).1
          ⟨j₀, hRj₀, rfl⟩
        have hw : multiIndexWeight κ = 2 * n := IsCanonicalKappa.weight hn ⟨j₀, hRj₀, rfl⟩
        IsUnit (squareLagrangianFeedbackJacobian hκ hw F_q
          (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀))) ∧
    (∀ {y_s : Fin (n - 1) → ℝ},
      equilibriumJet (B := natToIntMultiIndex R) y_s ∈ Ω →
      ∀ {κ : Fin (n - 1) → ℕ} (hκ : κ ≤ R) (hweight : multiIndexWeight κ = 2 * n),
        ¬ IsCanonicalKappa R κ →
          (squareLagrangianFeedbackJacobian hκ hweight F_q
            (equilibriumJet (B := subOneIntMultiIndex R) y_s)).det = 0 ∧
          ¬ IsUnit (squareLagrangianFeedbackJacobian hκ hweight F_q
            (equilibriumJet (B := subOneIntMultiIndex R) y_s))) := by
  have hR_le4 : ∀ j : Fin (n - 1), R j ≤ 4 :=
    lagrangianFlatOrder_le_four hn hlag hY_reg hmin_reg hinj_u_reg
  refine ⟨fun {Y₀} hY₀ ↦ ?_, fun {y_s} hYs {κ} hκ hw hnot ↦ ?_⟩
  · let Z₀ := jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀
    let Z_q₀ := jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z₀
    have hZ₀ : Z₀ ∈ Ω_v := hlag.mapsTo_vDomain hY₀
    have hZq₀ : Z_q₀ ∈ Ω_q := hlag.mapsTo_qDomain hZ₀
    obtain ⟨U₀, _, gLast, _, hU₀_open, _, hq₀U₀, hU₀_sub, hg_cd, _, _, _, _, _, hg_reg⟩ :=
      exists_adaptedConfigDiffeo (show 1 ≤ n by omega) hlag.isOpen_configDomain
        (hlag.mapsTo_configDomain Z_q₀ hZq₀) hlag.contDiffOn_configFlatOut
        (surjective_fderiv_configFlatOut_at_flatPoint hlag hY₀)
    let Ω_q' := Ω_q ∩ F_q ⁻¹' U₀
    let res_vq := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_subOne R)
    let res_v := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subOneIntMultiIndex_le_nat R)
    let Ω_v' := Ω_v ∩ res_vq ⁻¹' Ω_q'
    let Ω' := Ω ∩ res_v ⁻¹' Ω_v'
    have hΩq'_open : IsOpen Ω_q' :=
      hlag.contDiffOn_qParam.continuousOn.isOpen_inter_preimage hlag.isOpen_qDomain hU₀_open
    have hΩv'_open : IsOpen Ω_v' := hlag.isOpen_vDomain.inter (hΩq'_open.preimage res_vq.continuous)
    have hΩ'_open : IsOpen Ω' := hlag.isOpen_jetDomain.inter (hΩv'_open.preimage res_v.continuous)
    have hY₀' : Y₀ ∈ Ω' := ⟨hY₀, hZ₀, hZq₀, hq₀U₀⟩
    have hlag' : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q' Ω_v' Ω' U₀ :=
      { isOpen_qDomain := hΩq'_open
        isOpen_vDomain := hΩv'_open
        isOpen_jetDomain := hΩ'_open
        isOpen_configDomain := hU₀_open
        mapsTo_qDomain := fun _ h ↦ h.2
        mapsTo_vDomain := fun _ h ↦ h.2
        mapsTo_configDomain := fun _ h ↦ h.2
        contDiffOn_qParam := hlag.contDiffOn_qParam.mono Set.inter_subset_left
        velParam_eq_totalDeriv := fun Z hZ ↦ hlag.velParam_eq_totalDeriv Z hZ.1
        contDiffOn_uParam := hlag.contDiffOn_uParam.mono Set.inter_subset_left
        contDiffOn_configFlatOut := hlag.contDiffOn_configFlatOut.mono hU₀_sub
        contDiff_accel := hlag.contDiff_accel
        dynamics_compat := fun Y hY ↦ hlag.dynamics_compat Y hY.1
        leftInverse_configFlatOut_q := fun Zq hZq ↦ hlag.leftInverse_configFlatOut_q Zq hZq.1
        leftInverse_configFlatOut := fun Y hY ↦ hlag.leftInverse_configFlatOut Y hY.1
        param_of_trajectory := fun q v u hq hv hu hdyn hpr ↦
          hlag.param_of_trajectory q v u hq hv hu
            (fun t ↦ ⟨hU₀_sub (hdyn t).1, (hdyn t).2⟩) hpr.1
        fullRowRank_stateParam := fun Z hZ ↦ hlag.fullRowRank_stateParam Z hZ.1 }
    have hcls := canonicalKappa_quasiStaticFeedback_and_equilibrium_classification_of_le_four
      hn hlag' hR_le4 hg_cd hg_reg hY₀'
    obtain ⟨j₀, hRj₀, hd₀⟩ := hcls.1
    exact ⟨j₀, hRj₀, (hcls.2.1 j₀ hRj₀ hd₀).1⟩
  · let Y₀ := equilibriumJet (B := natToIntMultiIndex R) y_s
    have hY₀ : Y₀ ∈ Ω := hYs
    have hthm3 := lagrangianFlatOrder_bounds_and_explicit_derivs_of_le_four hn hlag hR_le4 hY₀
    let Z_eq := equilibriumJet (B := subOneIntMultiIndex R) y_s
    let Z_qeq := equilibriumJet (B := subTwoIntMultiIndex R) y_s
    let res_vq := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_subOne R)
    let res_v := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subOneIntMultiIndex_le_nat R)
    have hZeq_res : res_v Y₀ = Z_eq := jetRestrict_equilibriumJet _ _
    have hZqeq_res : res_vq Z_eq = Z_qeq := jetRestrict_equilibriumJet _ _
    have hZeq : Z_eq ∈ Ω_v := hZeq_res ▸ hlag.mapsTo_vDomain hY₀
    have hZqeq : Z_qeq ∈ Ω_q := hZqeq_res ▸ hlag.mapsTo_qDomain hZeq
    obtain ⟨U₀, _, gLast, _, hU₀_open, _, hq₀U₀, hU₀_sub, hg_cd, _, _, _, _, _, hg_reg⟩ :=
      exists_adaptedConfigDiffeo (show 1 ≤ n by omega) hlag.isOpen_configDomain
        (hlag.mapsTo_configDomain Z_qeq hZqeq) hlag.contDiffOn_configFlatOut
        (by
          have hs := surjective_fderiv_configFlatOut_at_flatPoint hlag hY₀
          rwa [show jetRestrict le_rfl (subTwoIntMultiIndex_le_nat R) Y₀ = Z_qeq from
            jetRestrict_equilibriumJet _ _] at hs)
    let Ω_q' := Ω_q ∩ F_q ⁻¹' U₀
    let Ω_v' := Ω_v ∩ res_vq ⁻¹' Ω_q'
    let Ω' := Ω ∩ res_v ⁻¹' Ω_v'
    have hΩq'_open : IsOpen Ω_q' :=
      hlag.contDiffOn_qParam.continuousOn.isOpen_inter_preimage hlag.isOpen_qDomain hU₀_open
    have hΩv'_open : IsOpen Ω_v' := hlag.isOpen_vDomain.inter (hΩq'_open.preimage res_vq.continuous)
    have hΩ'_open : IsOpen Ω' := hlag.isOpen_jetDomain.inter (hΩv'_open.preimage res_v.continuous)
    have hZqeq' : Z_qeq ∈ Ω_q' := ⟨hZqeq, hq₀U₀⟩
    have hZeq' : Z_eq ∈ Ω_v' := ⟨hZeq, by change res_vq Z_eq ∈ Ω_q'; rwa [hZqeq_res]⟩
    have hY₀' : Y₀ ∈ Ω' := ⟨hY₀, by change res_v Y₀ ∈ Ω_v'; rwa [hZeq_res]⟩
    have hlag' : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q' Ω_v' Ω' U₀ :=
      { isOpen_qDomain := hΩq'_open
        isOpen_vDomain := hΩv'_open
        isOpen_jetDomain := hΩ'_open
        isOpen_configDomain := hU₀_open
        mapsTo_qDomain := fun _ h ↦ h.2
        mapsTo_vDomain := fun _ h ↦ h.2
        mapsTo_configDomain := fun _ h ↦ h.2
        contDiffOn_qParam := hlag.contDiffOn_qParam.mono Set.inter_subset_left
        velParam_eq_totalDeriv := fun Z hZ ↦ hlag.velParam_eq_totalDeriv Z hZ.1
        contDiffOn_uParam := hlag.contDiffOn_uParam.mono Set.inter_subset_left
        contDiffOn_configFlatOut := hlag.contDiffOn_configFlatOut.mono hU₀_sub
        contDiff_accel := hlag.contDiff_accel
        dynamics_compat := fun Y hY ↦ hlag.dynamics_compat Y hY.1
        leftInverse_configFlatOut_q := fun Zq hZq ↦ hlag.leftInverse_configFlatOut_q Zq hZq.1
        leftInverse_configFlatOut := fun Y hY ↦ hlag.leftInverse_configFlatOut Y hY.1
        param_of_trajectory := fun q v u hq hv hu hdyn hpr ↦
          hlag.param_of_trajectory q v u hq hv hu
            (fun t ↦ ⟨hU₀_sub (hdyn t).1, (hdyn t).2⟩) hpr.1
        fullRowRank_stateParam := fun Z hZ ↦ hlag.fullRowRank_stateParam Z hZ.1 }
    let g := adaptedConfigMap φ gLast
    have hRM : ∀ (j : Fin (n - 1)) (h2 : (2 : ℤ) ≤ subOneIntMultiIndex R j),
        AdjointSensitivity.coordJacobian
          (fun Z' ↦ jetTotalDeriv (g ∘ F_q)
            (jetRestrict le_rfl (subTwoIntMultiIndex_add_one_le R) Z'))
          Z_eq ⟨n - 1, by omega⟩ ⟨j, 2, Nat.zero_le _, h2⟩ = 0 := by
      intro j h2
      have h1_sub2 : ((1 : ℕ) : ℤ) ≤ subTwoIntMultiIndex R j := by
        simp only [subTwoIntMultiIndex_apply]; simp only [subOneIntMultiIndex_apply] at h2; omega
      let Ω_q'' := Ω_q' ∩ parityFlipJet ⁻¹' Ω_q'
      have hΩq''_open : IsOpen Ω_q'' :=
        hΩq'_open.inter (hΩq'_open.preimage parityFlipJet.continuous)
      have hZqeq'' : Z_qeq ∈ Ω_q'' := ⟨hZqeq', by simpa [Z_qeq] using hZqeq'⟩
      have hgFq_cd : ContDiffOn ℝ ∞ (g ∘ F_q) Ω_q'' :=
        hg_cd.comp (hlag'.contDiffOn_qParam.mono Set.inter_subset_left) fun _ h ↦ h.1.2
      have hgFq_par : ∀ Zq ∈ Ω_q'', (g ∘ F_q) (parityFlipJet Zq) = (g ∘ F_q) Zq :=
        fun Zq hZq ↦ congr_arg g (hpar Zq hZq.1.1)
      have hvan := (coordJacobian_jetTotalDeriv_orderTwo_equilibrium_eq_zero hΩq''_open hZqeq''
        (by simp) hgFq_cd hgFq_par ⟨n - 1, by omega⟩ j h1_sub2).2
      let res₁ := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_add_one_le R)
      have hres₁_eq : res₁ Z_eq = equilibriumJet (B := subTwoIntMultiIndex R + 1) y_s :=
        jetRestrict_equilibriumJet _ _
      have htd_cd := contDiffOn_jetTotalDeriv hΩq''_open hgFq_cd
      have htd_d : DifferentiableAt ℝ
          (fun W' ↦ jetTotalDeriv (g ∘ F_q) W' ⟨n - 1, by omega⟩) (res₁ Z_eq) :=
        ((contDiffOn_pi.mp htd_cd) ⟨n - 1, by omega⟩).contDiffAt
          ((hΩq''_open.preimage
            (jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R))).continuous).mem_nhds
            (by change jetRestrict _ _ (res₁ Z_eq) ∈ Ω_q''
                rw [hres₁_eq, jetRestrict_equilibriumJet]; exact hZqeq''))
          |>.differentiableAt (by simp)
      have hcomp := htd_d.hasFDerivAt.comp Z_eq res₁.hasFDerivAt
      rw [AdjointSensitivity.coordJacobian_apply]
      change fderiv ℝ (((fun W' ↦ jetTotalDeriv (g ∘ F_q) W' ⟨n - 1, by omega⟩) ∘ res₁)) Z_eq _ = 0
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
        jetRestrict_single_of_le (subTwoIntMultiIndex_add_one_le R) j 2 h2
          (by simp only [Pi.add_apply, Pi.one_apply] at *; omega),
        hres₁_eq, ← AdjointSensitivity.coordJacobian_apply]
      exact hvan
    have hres := not_isUnit_lagrangianFeedbackJacobian_at_equilibrium_of_not_canonical hn hlag'
      hthm3.1 hg_cd hg_reg hZeq' hRM hκ hw hnot
    exact ⟨hres.2.1, hres.2.2⟩

end CanonicalIntegratorChains

end Papers.arxiv_2310_13371
