module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, Tom Gur,
   "Provable Advantage in Quantum PAC Learning", arXiv:2309.10887,
   https://arxiv.org/abs/2309.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10887.Defs
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak Phase-Kickback Oracle Model and Lemma 6.1 (`lem:phase_oracle_bound`)

This module defines the unitary building blocks and the weak phase-kickback oracle model from
Section 6 of *Provable Advantage in Quantum PAC Learning* (`arXiv:2309.10887`), and gives an
unconditional proof of **Lemma 6.1** (`lem:phase_oracle_bound`, originally cited from
van Apeldoorn et al. 2023):

## Main definitions

* `Papers.arxiv_2309_10887.diagUnitary`, `Papers.arxiv_2309_10887.permUnitaryLB`,
  `Papers.arxiv_2309_10887.unitaryMapUnit`, `Papers.arxiv_2309_10887.embedState`,
  `Papers.arxiv_2309_10887.extendById`: reusable finite-dimensional unitary constructors.
* `Papers.arxiv_2309_10887.PhaseOracleMode`, `Papers.arxiv_2309_10887.phaseOracleGate`,
  `Papers.arxiv_2309_10887.WeakPhaseQueryCircuit`: the weak phase-kickback oracle
  `O_u |j⟩ = exp(2 i η u_j) |j⟩` (allowing `O_u`, `O_u†`, `c-O_u`, and `c-O_u†`).

## Main results

* `Papers.arxiv_2309_10887.phase_oracle_lower_bound`: unconditional proof of **Lemma 6.1**
  (`lem:phase_oracle_bound`), showing any weak phase-kickback query circuit recovering at least
  `3/4` of the bits of `u ∈ {0, 1}^d` with probability `≥ 1 - δ` satisfies
  `((1 - 3 δ)² / 16) * d ≤ T * |sin η|`.
* `Papers.arxiv_2309_10887.phase_oracle_lower_bound_div_angle`: angle corollary
  `((1 - 3 δ)² / (16 η)) * d ≤ T` for `η > 0`.
-/

public section

namespace Papers.arxiv_2309_10887

open scoped ENNReal
open Finset Cslib.Quantum Cslib.Probability.PMF

/-! ### Elementary unitary constructors: diagonal phases, Householder maps, and embeddings -/

section UnitaryHelpers

/-- Diagonal unitary multiplying each basis coordinate `i` by a unit complex phase `f i`. -/
noncomputable def diagUnitary {ι : Type*} [Fintype ι] (f : ι → ℂ) (hf : ∀ i, ‖f i‖ = 1) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toLinearEquiv :=
    { toFun := fun v => WithLp.toLp 2 fun i => f i * v.ofLp i
      invFun := fun v => WithLp.toLp 2 fun i => star (f i) * v.ofLp i
      map_add' := fun u v => by
        ext i; change f i * (u.ofLp i + v.ofLp i) = f i * u.ofLp i + f i * v.ofLp i; ring
      map_smul' := fun c v => by
        ext i; change f i * (c * v.ofLp i) = c * (f i * v.ofLp i); ring
      left_inv := fun v => by
        ext i
        change star (f i) * (f i * v.ofLp i) = v.ofLp i
        have h1 : star (f i) * f i = 1 := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf i]
          norm_num
        rw [← mul_assoc, h1, one_mul]
      right_inv := fun v => by
        ext i
        change f i * (star (f i) * v.ofLp i) = v.ofLp i
        have h1 : f i * star (f i) = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf i]
          norm_num
        rw [← mul_assoc, h1, one_mul] }
  norm_map' := fun v => by
    have hsq : ‖WithLp.toLp 2 (fun i : ι => f i * v.ofLp i)‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, norm_mul, hf, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem diagUnitary_apply {ι : Type*} [Fintype ι] (f : ι → ℂ) (hf : ∀ i, ‖f i‖ = 1)
    (v : EuclideanSpace ℂ ι) (i : ι) :
    (diagUnitary f hf v).ofLp i = f i * v.ofLp i := by
  rfl

theorem diagUnitary_symm_apply {ι : Type*} [Fintype ι] (f : ι → ℂ) (hf : ∀ i, ‖f i‖ = 1)
    (v : EuclideanSpace ℂ ι) (i : ι) :
    ((diagUnitary f hf).symm v).ofLp i = star (f i) * v.ofLp i := by
  rfl

/-- Unitary induced by a bijection `e : ι ≃ ι` on basis indices. -/
noncomputable def permUnitaryLB {ι : Type*} [Fintype ι] (e : ι ≃ ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toLinearEquiv :=
    { toFun := fun v => WithLp.toLp 2 fun i => v.ofLp (e.symm i)
      invFun := fun v => WithLp.toLp 2 fun i => v.ofLp (e i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by ext i; simp
      right_inv := fun v => by ext i; simp }
  norm_map' := fun v => by
    have hsq : ‖WithLp.toLp 2 (fun i : ι => v.ofLp (e.symm i))‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e.symm (fun i => ‖v.ofLp i‖ ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem permUnitaryLB_apply {ι : Type*} [Fintype ι] (e : ι ≃ ι)
    (v : EuclideanSpace ℂ ι) (i : ι) :
    (permUnitaryLB e v).ofLp i = v.ofLp (e.symm i) := by
  rfl

/-- Global unit-phase multiplication `v ↦ ω • v` as a linear isometry equivalence. -/
noncomputable def phaseMulUnitary {ι : Type*} [Fintype ι] (ω : ℂ) (hω : ‖ω‖ = 1) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  diagUnitary (fun _ => ω) (fun _ => hω)

theorem phaseMulUnitary_apply {ι : Type*} [Fintype ι] (ω : ℂ) (hω : ‖ω‖ = 1)
    (v : EuclideanSpace ℂ ι) :
    phaseMulUnitary ω hω v = ω • v := by
  ext i; rfl

/-- Explicit Householder unitary mapping any unit vector `a` to any unit vector `b`. -/
noncomputable def unitaryMapUnit {ι : Type*} [Fintype ι]
    (a b : EuclideanSpace ℂ ι) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι := by
  classical
  let z : ℂ := inner ℂ a b
  let ω : ℂ := if z = 0 then 1 else -(z / (‖z‖ : ℂ))
  have hω : ‖ω‖ = 1 := by
    by_cases hz : z = 0
    · simp [ω, hz]
    · simp [ω, hz]
  let a' : EuclideanSpace ℂ ι := ω • a
  have ha' : ‖a'‖ = 1 := by simp [a', norm_smul, hω, ha]
  have hinner_a'b : inner ℂ a' b = -(‖z‖ : ℂ) := by
    change inner ℂ (ω • a) b = -(‖z‖ : ℂ)
    rw [inner_smul_left, show inner ℂ a b = z from rfl]
    by_cases hz : z = 0
    · simp [ω, hz]
    · have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hconj : (starRingEnd ℂ) z * z = ((‖z‖ : ℂ) ^ 2) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      simp only [ω, hz, ↓reduceIte, map_neg, map_div₀, Complex.conj_ofReal]
      rw [neg_mul, div_mul_eq_mul_div, hconj, sq, mul_div_cancel_right₀ _ hnz]
  let w : EuclideanSpace ℂ ι := a' - b
  have hw_sq : ‖w‖ ^ 2 = 2 * (1 + ‖z‖) := by
    have hre : RCLike.re (inner ℂ a' b) = -‖z‖ := by rw [hinner_a'b]; simp
    have hns := @norm_sub_sq ℂ _ _ _ _ a' b
    rw [ha', hb, hre] at hns
    linarith
  have hw_pos : 0 < ‖w‖ := by
    have hsq : (0 : ℝ) < ‖w‖ ^ 2 := by linarith [norm_nonneg z]
    exact lt_of_le_of_ne (norm_nonneg w) fun h0 => by
      rw [← h0, zero_pow two_ne_zero] at hsq; linarith
  let u : EuclideanSpace ℂ ι := ((‖w‖ : ℂ)⁻¹) • w
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hw_pos.ne']
  exact (phaseMulUnitary ω hω).trans (stateRefl u hu)

theorem unitaryMapUnit_apply {ι : Type*} [Fintype ι]
    (a b : EuclideanSpace ℂ ι) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    unitaryMapUnit a b ha hb a = b := by
  classical
  unfold unitaryMapUnit
  simp only [LinearIsometryEquiv.trans_apply, phaseMulUnitary_apply, stateRefl_apply]
  set z : ℂ := inner ℂ a b
  set ω : ℂ := if z = 0 then 1 else -(z / (‖z‖ : ℂ))
  have hω : ‖ω‖ = 1 := by
    by_cases hz : z = 0
    · simp [ω, hz]
    · simp [ω, hz]
  set a' : EuclideanSpace ℂ ι := ω • a
  have ha' : ‖a'‖ = 1 := by simp [a', norm_smul, hω, ha]
  have hinner_a'b : inner ℂ a' b = -(‖z‖ : ℂ) := by
    change inner ℂ (ω • a) b = -(‖z‖ : ℂ)
    rw [inner_smul_left, show inner ℂ a b = z from rfl]
    by_cases hz : z = 0
    · simp [ω, hz]
    · have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hconj : (starRingEnd ℂ) z * z = ((‖z‖ : ℂ) ^ 2) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      simp only [ω, hz, ↓reduceIte, map_neg, map_div₀, Complex.conj_ofReal]
      rw [neg_mul, div_mul_eq_mul_div, hconj, sq, mul_div_cancel_right₀ _ hnz]
  have hinner_ba' : inner ℂ b a' = -(‖z‖ : ℂ) := by
    rw [← inner_conj_symm, hinner_a'b]; simp
  set w : EuclideanSpace ℂ ι := a' - b
  have hw_sq : ‖w‖ ^ 2 = 2 * (1 + ‖z‖) := by
    have hre : RCLike.re (inner ℂ a' b) = -‖z‖ := by rw [hinner_a'b]; simp
    have hns := @norm_sub_sq ℂ _ _ _ _ a' b
    rw [ha', hb, hre] at hns
    linarith
  have hw_ne : (‖w‖ : ℂ) ≠ 0 := by
    have h1 : (0 : ℝ) < ‖w‖ ^ 2 := by linarith [norm_nonneg z]
    exact Complex.ofReal_ne_zero.mpr fun h0 => by
      rw [h0, zero_pow two_ne_zero] at h1; linarith
  have hinner_wa' : inner ℂ w a' = (1 + (‖z‖ : ℂ)) := by
    rw [show w = a' - b from rfl, inner_sub_left, inner_self_eq_norm_sq_to_K, ha', hinner_ba']
    norm_num
  have hcoeff : 2 * inner ℂ (((‖w‖ : ℂ)⁻¹) • w) a' * ((‖w‖ : ℂ)⁻¹) = 1 := by
    rw [inner_smul_left, map_inv₀, Complex.conj_ofReal, hinner_wa']
    have hw_sqC : (‖w‖ : ℂ) ^ 2 = 2 * (1 + (‖z‖ : ℂ)) := by exact_mod_cast hw_sq
    field_simp [hw_ne]
    rw [hw_sqC]
  have hsmul : (2 * inner ℂ (((‖w‖ : ℂ)⁻¹) • w) a') • (((‖w‖ : ℂ)⁻¹) • w) = w := by
    rw [smul_smul, hcoeff, one_smul]
  rw [hsmul]
  simp [w, a']

/-- Embed a state on `A` into `B` along an injection `ι : A ↪ B` (zero outside `range ι`). -/
noncomputable def embedState {A B : Type*} (ι : A ↪ B)
    (ψ : EuclideanSpace ℂ A) : EuclideanSpace ℂ B := by
  classical
  exact WithLp.toLp 2 fun b =>
    if hb : ∃ a : A, ι a = b then ψ.ofLp hb.choose else 0

theorem embedState_apply_mem {A B : Type*} (ι : A ↪ B)
    (ψ : EuclideanSpace ℂ A) (a : A) :
    (embedState ι ψ).ofLp (ι a) = ψ.ofLp a := by
  classical
  have hex : ∃ a' : A, ι a' = ι a := ⟨a, rfl⟩
  change (if hb : ∃ a' : A, ι a' = ι a then ψ.ofLp hb.choose else 0) = ψ.ofLp a
  rw [dite_eq_left hex]
  exact congrArg ψ.ofLp (ι.injective hex.choose_spec)

theorem embedState_apply_not_mem {A B : Type*} (ι : A ↪ B)
    (ψ : EuclideanSpace ℂ A) {b : B} (hb : ∀ a : A, ι a ≠ b) :
    (embedState ι ψ).ofLp b = 0 := by
  classical
  have hnex : ¬ ∃ a : A, ι a = b := fun ⟨a, ha⟩ => hb a ha
  change (if h : ∃ a : A, ι a = b then ψ.ofLp h.choose else 0) = 0
  rw [dite_eq_right hnex]

theorem norm_embedState {A B : Type*} [Fintype A] [Fintype B] (ι : A ↪ B)
    (ψ : EuclideanSpace ℂ A) :
    ‖embedState ι ψ‖ = ‖ψ‖ := by
  classical
  have hsq : ‖embedState ι ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← sum_subset (subset_univ (univ.map ι))]
    · rw [sum_map]
      refine sum_congr rfl fun a _ => by rw [embedState_apply_mem]
    · intro b _ hnot
      have hnb : ∀ a : A, ι a ≠ b := fun a ha => hnot (mem_map.mpr ⟨a, mem_univ a, ha⟩)
      rw [embedState_apply_not_mem ι ψ hnb, norm_zero, zero_pow two_ne_zero]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Extend a unitary `U` on `A` to `B` along an injection `ι : A ↪ B`, acting as the identity on
coordinates outside `range ι`. -/
noncomputable def extendById {A B : Type*} [Fintype A] [Fintype B] (ι : A ↪ B)
    (U : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A) :
    EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B := by
  classical
  refine
    { toLinearEquiv :=
        { toFun := fun v => WithLp.toLp 2 fun b =>
            if hb : ∃ a : A, ι a = b then
              (U (WithLp.toLp 2 fun a' => v.ofLp (ι a'))).ofLp hb.choose
            else v.ofLp b
          invFun := fun v => WithLp.toLp 2 fun b =>
            if hb : ∃ a : A, ι a = b then
              (U.symm (WithLp.toLp 2 fun a' => v.ofLp (ι a'))).ofLp hb.choose
            else v.ofLp b
          map_add' := fun v₁ v₂ => by
            ext b
            simp only [WithLp.ofLp_add, Pi.add_apply]
            by_cases hb : ∃ a : A, ι a = b
            · simp only [hb, ↓reduceDIte]
              have hadd : (WithLp.toLp 2 fun a' => v₁.ofLp (ι a') + v₂.ofLp (ι a')) =
                  (WithLp.toLp 2 fun a' => v₁.ofLp (ι a')) +
                  (WithLp.toLp 2 fun a' => v₂.ofLp (ι a')) := by ext a'; rfl
              rw [hadd, map_add]; rfl
            · simp only [hb, ↓reduceDIte]
          map_smul' := fun c v => by
            ext b
            simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            by_cases hb : ∃ a : A, ι a = b
            · simp only [hb, ↓reduceDIte]
              have hsm : (WithLp.toLp 2 fun a' => c * v.ofLp (ι a')) =
                  c • (WithLp.toLp 2 fun a' => v.ofLp (ι a')) := by ext a'; rfl
              rw [hsm, map_smul]; rfl
            · simp only [hb, ↓reduceDIte]
          left_inv := fun v => by
            ext b
            by_cases hb : ∃ a : A, ι a = b
            · have hslice : (WithLp.toLp 2 fun a' : A =>
                  (if h : ∃ a : A, ι a = ι a' then
                    (U (WithLp.toLp 2 fun a'' => v.ofLp (ι a''))).ofLp h.choose
                   else v.ofLp (ι a'))) =
                  U (WithLp.toLp 2 fun a'' => v.ofLp (ι a'')) := by
                ext a'
                have hex : ∃ a : A, ι a = ι a' := ⟨a', rfl⟩
                change (if h : ∃ a : A, ι a = ι a' then _ else _) = _
                rw [dite_eq_left hex, ι.injective hex.choose_spec]
              change (if h : ∃ a : A, ι a = b then _ else _) = v.ofLp b
              rw [dite_eq_left hb, hslice, U.symm_apply_apply]
              exact congrArg v.ofLp hb.choose_spec
            · change (if h : ∃ a : A, ι a = b then _ else _) = v.ofLp b
              rw [dite_eq_right hb]
              change (if h : ∃ a : A, ι a = b then _ else _) = v.ofLp b
              rw [dite_eq_right hb]
          right_inv := fun v => by
            ext b
            by_cases hb : ∃ a : A, ι a = b
            · have hslice : (WithLp.toLp 2 fun a' : A =>
                  (if h : ∃ a : A, ι a = ι a' then
                    (U.symm (WithLp.toLp 2 fun a'' => v.ofLp (ι a''))).ofLp h.choose
                   else v.ofLp (ι a'))) =
                  U.symm (WithLp.toLp 2 fun a'' => v.ofLp (ι a'')) := by
                ext a'
                have hex : ∃ a : A, ι a = ι a' := ⟨a', rfl⟩
                change (if h : ∃ a : A, ι a = ι a' then _ else _) = _
                rw [dite_eq_left hex, ι.injective hex.choose_spec]
              change (if h : ∃ a : A, ι a = b then _ else _) = v.ofLp b
              rw [dite_eq_left hb, hslice, U.apply_symm_apply]
              exact congrArg v.ofLp hb.choose_spec
            · change (if h : ∃ a : A, ι a = b then _ else _) = v.ofLp b
              rw [dite_eq_right hb]
              change (if h : ∃ a : A, ι a = b then _ else _) = v.ofLp b
              rw [dite_eq_right hb] }
      norm_map' := fun v => by
        have hsq : ‖WithLp.toLp 2 (fun b : B =>
            if hb : ∃ a : A, ι a = b then
              (U (WithLp.toLp 2 fun a' => v.ofLp (ι a'))).ofLp hb.choose
            else v.ofLp b)‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          rw [← sum_add_sum_compl (univ.map ι),
            ← sum_add_sum_compl (univ.map ι) (f := fun b => ‖v.ofLp b‖ ^ 2)]
          congr 1
          · rw [sum_map, sum_map]
            have hL : ∑ a : A,
                ‖(WithLp.toLp 2 (fun b : B =>
                  if hb : ∃ a : A, ι a = b then
                    (U (WithLp.toLp 2 fun a' => v.ofLp (ι a'))).ofLp hb.choose
                  else v.ofLp b)).ofLp (ι a)‖ ^ 2 =
                ‖U (WithLp.toLp 2 fun a' => v.ofLp (ι a'))‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine sum_congr rfl fun a _ => ?_
              have hex : ∃ a' : A, ι a' = ι a := ⟨a, rfl⟩
              change ‖if h : ∃ a' : A, ι a' = ι a then _ else _‖ ^ 2 = _
              rw [dite_eq_left hex, ι.injective hex.choose_spec]
            rw [hL, U.norm_map, EuclideanSpace.norm_sq_eq]
          · refine sum_congr rfl fun b hb => ?_
            have hnex : ¬ ∃ a : A, ι a = b := fun ⟨a, ha⟩ =>
              (mem_compl.mp hb) (mem_map.mpr ⟨a, mem_univ a, ha⟩)
            change ‖if h : ∃ a : A, ι a = b then _ else _‖ ^ 2 = _
            rw [dite_eq_right hnex]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

theorem extendById_apply_mem {A B : Type*} [Fintype A] [Fintype B] (ι : A ↪ B)
    (U : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A) (v : EuclideanSpace ℂ B) (a : A) :
    (extendById ι U v).ofLp (ι a) = (U (WithLp.toLp 2 fun a' => v.ofLp (ι a'))).ofLp a := by
  classical
  have hex : ∃ a' : A, ι a' = ι a := ⟨a, rfl⟩
  change (if h : ∃ a' : A, ι a' = ι a then _ else _) = _
  rw [dite_eq_left hex, ι.injective hex.choose_spec]

theorem extendById_apply_not_mem {A B : Type*} [Fintype A] [Fintype B] (ι : A ↪ B)
    (U : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A) (v : EuclideanSpace ℂ B)
    {b : B} (hb : ∀ a : A, ι a ≠ b) :
    (extendById ι U v).ofLp b = v.ofLp b := by
  classical
  have hnex : ¬ ∃ a : A, ι a = b := fun ⟨a, ha⟩ => hb a ha
  change (if h : ∃ a : A, ι a = b then _ else _) = _
  rw [dite_eq_right hnex]

theorem extendById_symm {A B : Type*} [Fintype A] [Fintype B] (ι : A ↪ B)
    (U : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A) :
    (extendById ι U).symm = extendById ι U.symm := by
  ext v b
  by_cases hb : ∃ a : A, ι a = b
  · obtain ⟨a, rfl⟩ := hb
    apply congrArg (fun x : EuclideanSpace ℂ B => x.ofLp (ι a))
    have h1 : extendById ι U (extendById ι U.symm v) = v := by
      ext b'
      by_cases hb' : ∃ a' : A, ι a' = b'
      · obtain ⟨a', rfl⟩ := hb'
        rw [extendById_apply_mem]
        have hslice : (WithLp.toLp 2 fun a'' => (extendById ι U.symm v).ofLp (ι a'')) =
            U.symm (WithLp.toLp 2 fun a'' => v.ofLp (ι a'')) := by
          ext a''; exact extendById_apply_mem ι U.symm v a''
        rw [hslice, U.apply_symm_apply]
      · have hnb' : ∀ a' : A, ι a' ≠ b' := fun a' ha' => hb' ⟨a', ha'⟩
        rw [extendById_apply_not_mem ι U _ hnb', extendById_apply_not_mem ι U.symm _ hnb']
    exact ((extendById ι U).symm_apply_eq.mpr h1.symm)
  · have hnb : ∀ a : A, ι a ≠ b := fun a ha => hb ⟨a, ha⟩
    have h1 : extendById ι U (extendById ι U.symm v) = v := by
      ext b'
      by_cases hb' : ∃ a' : A, ι a' = b'
      · obtain ⟨a', rfl⟩ := hb'
        rw [extendById_apply_mem]
        have hslice : (WithLp.toLp 2 fun a'' => (extendById ι U.symm v).ofLp (ι a'')) =
            U.symm (WithLp.toLp 2 fun a'' => v.ofLp (ι a'')) := by
          ext a''; exact extendById_apply_mem ι U.symm v a''
        rw [hslice, U.apply_symm_apply]
      · have hnb' : ∀ a' : A, ι a' ≠ b' := fun a' ha' => hb' ⟨a', ha'⟩
        rw [extendById_apply_not_mem ι U _ hnb', extendById_apply_not_mem ι U.symm _ hnb']
    exact congrArg (fun x : EuclideanSpace ℂ B => x.ofLp b)
      ((extendById ι U).symm_apply_eq.mpr h1.symm)

theorem extendById_embedState {A B : Type*} [Fintype A] [Fintype B] (ι : A ↪ B)
    (U : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A) (ψ : EuclideanSpace ℂ A) :
    extendById ι U (embedState ι ψ) = embedState ι (U ψ) := by
  ext b
  by_cases hb : ∃ a : A, ι a = b
  · obtain ⟨a, rfl⟩ := hb
    rw [extendById_apply_mem, embedState_apply_mem]
    have hslice : (WithLp.toLp 2 fun a' : A => (embedState ι ψ).ofLp (ι a')) = ψ := by
      ext a'; exact embedState_apply_mem ι ψ a'
    rw [hslice]
  · have hnb : ∀ a : A, ι a ≠ b := fun a ha => hb ⟨a, ha⟩
    rw [extendById_apply_not_mem ι U _ hnb, embedState_apply_not_mem ι ψ hnb,
      embedState_apply_not_mem ι (U ψ) hnb]

end UnitaryHelpers

/-! ### Weak phase-kickback oracle model and Lemma 6.1 (`lem:phase_oracle_bound`) -/

section WeakPhaseOracle

/-- Query mode for the weak phase-kickback oracle of Lemma 6.1: `O_u`, `O_u†`, `c-O_u`, or
`c-O_u†`. -/
inductive PhaseOracleMode where
  | oracle
  | oracleInv
  | ctrlOracle
  | ctrlOracleInv
  deriving DecidableEq

/-- Scalar phase applied to coordinate `(j, b)` under mode `m`, angle `η`, and bitstring `u`. -/
noncomputable def phaseFactor {d : ℕ} (m : PhaseOracleMode) (η : ℝ) (u : Fin d → Bool)
    (j : Fin d) (b : Bool) : ℂ :=
  match m with
  | .oracle => if u j then Complex.exp (2 * (η : ℂ) * Complex.I) else 1
  | .oracleInv => if u j then Complex.exp (-(2 * (η : ℂ) * Complex.I)) else 1
  | .ctrlOracle => if b && u j then Complex.exp (2 * (η : ℂ) * Complex.I) else 1
  | .ctrlOracleInv => if b && u j then Complex.exp (-(2 * (η : ℂ) * Complex.I)) else 1

theorem phaseFactor_ctrlOracle {d : ℕ} (η : ℝ) (u : Fin d → Bool) (j : Fin d) (b : Bool) :
    phaseFactor .ctrlOracle η u j b =
      if b && u j then Complex.exp (2 * (η : ℂ) * Complex.I) else 1 := by
  rfl

theorem phaseFactor_ctrlOracleInv {d : ℕ} (η : ℝ) (u : Fin d → Bool) (j : Fin d) (b : Bool) :
    phaseFactor .ctrlOracleInv η u j b =
      if b && u j then Complex.exp (-(2 * (η : ℂ) * Complex.I)) else 1 := by
  rfl

theorem norm_phaseFactor {d : ℕ} (m : PhaseOracleMode) (η : ℝ) (u : Fin d → Bool)
    (j : Fin d) (b : Bool) :
    ‖phaseFactor m η u j b‖ = 1 := by
  have h1 : ‖Complex.exp (2 * (η : ℂ) * Complex.I)‖ = 1 := by
    have := Complex.norm_exp_ofReal_mul_I (2 * η)
    simpa [mul_assoc] using this
  have h2 : ‖Complex.exp (-(2 * (η : ℂ) * Complex.I))‖ = 1 := by
    have := Complex.norm_exp_ofReal_mul_I (-(2 * η))
    simpa [mul_assoc] using this
  cases m <;> dsimp only [phaseFactor] <;> split_ifs <;> simp [h1, h2]

/-- Unitary action of `O_u`, `O_u†`, `c-O_u`, or `c-O_u†` on `(Fin d × Bool) × W`. -/
noncomputable def phaseOracleGate {d : ℕ} {W : Type*} [Fintype W] (m : PhaseOracleMode) (η : ℝ)
    (u : Fin d → Bool) :
    EuclideanSpace ℂ ((Fin d × Bool) × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((Fin d × Bool) × W) :=
  diagUnitary (fun q => phaseFactor m η u q.1.1 q.1.2) (fun q => norm_phaseFactor m η u q.1.1 q.1.2)

theorem phaseOracleGate_apply {d : ℕ} {W : Type*} [Fintype W] (m : PhaseOracleMode) (η : ℝ)
    (u : Fin d → Bool) (v : EuclideanSpace ℂ ((Fin d × Bool) × W))
    (j : Fin d) (b : Bool) (w : W) :
    (phaseOracleGate m η u v).ofLp ((j, b), w) = phaseFactor m η u j b * v.ofLp ((j, b), w) := by
  rfl

/-- Quantum query circuit making `T` calls to a weak phase-kickback oracle `O_u` (allowing
`O_u`, `O_u†`, `c-O_u`, and `c-O_u†`). -/
@[ext]
structure WeakPhaseQueryCircuit (d : ℕ) (W O : Type*) [Fintype W] (T : ℕ) where
  /-- Initial unit state (independent of `u`). -/
  init : EuclideanSpace ℂ ((Fin d × Bool) × W)
  /-- The initial state has unit norm. -/
  norm_init : ‖init‖ = 1
  /-- Oracle query mode at each step `t < T`. -/
  mode : Fin T → PhaseOracleMode
  /-- Oracle-independent unitaries applied before the first query and after each query. -/
  step : Fin (T + 1) →
    (EuclideanSpace ℂ ((Fin d × Bool) × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((Fin d × Bool) × W))
  /-- Classical readout function decoding a computational-basis measurement outcome. -/
  out : (Fin d × Bool) × W → O

/-- State of a weak phase-query circuit after `t ≤ T` queries. -/
noncomputable def WeakPhaseQueryCircuit.runPrefix {d : ℕ} {W O : Type*} [Fintype W] {T : ℕ}
    (alg : WeakPhaseQueryCircuit d W O T) (η : ℝ) (u : Fin d → Bool) :
    (t : ℕ) → t ≤ T → EuclideanSpace ℂ ((Fin d × Bool) × W)
  | 0, _ => alg.step 0 alg.init
  | t + 1, ht =>
      alg.step ⟨t + 1, Nat.lt_succ_of_le ht⟩
        (phaseOracleGate (alg.mode ⟨t, ht⟩) η u (alg.runPrefix η u t (Nat.le_of_succ_le ht)))

theorem WeakPhaseQueryCircuit.runPrefix_zero {d : ℕ} {W O : Type*} [Fintype W] {T : ℕ}
    (alg : WeakPhaseQueryCircuit d W O T) (η : ℝ) (u : Fin d → Bool) (h : 0 ≤ T) :
    alg.runPrefix η u 0 h = alg.step 0 alg.init := by
  rfl

theorem WeakPhaseQueryCircuit.runPrefix_succ {d : ℕ} {W O : Type*} [Fintype W] {T : ℕ}
    (alg : WeakPhaseQueryCircuit d W O T) (η : ℝ) (u : Fin d → Bool) (t : ℕ) (ht : t + 1 ≤ T) :
    alg.runPrefix η u (t + 1) ht =
      alg.step ⟨t + 1, Nat.lt_succ_of_le ht⟩
        (phaseOracleGate (alg.mode ⟨t, ht⟩) η u (alg.runPrefix η u t (Nat.le_of_succ_le ht))) := by
  rfl

/-- Final state of a weak phase-query circuit after all `T` queries. -/
noncomputable def WeakPhaseQueryCircuit.run {d : ℕ} {W O : Type*} [Fintype W] {T : ℕ}
    (alg : WeakPhaseQueryCircuit d W O T) (η : ℝ) (u : Fin d → Bool) :
    EuclideanSpace ℂ ((Fin d × Bool) × W) :=
  alg.runPrefix η u T le_rfl

theorem WeakPhaseQueryCircuit.run_eq_runPrefix {d : ℕ} {W O : Type*} [Fintype W] {T : ℕ}
    (alg : WeakPhaseQueryCircuit d W O T) (η : ℝ) (u : Fin d → Bool) :
    alg.run η u = alg.runPrefix η u T le_rfl := by
  rfl

theorem WeakPhaseQueryCircuit.norm_runPrefix {d : ℕ} {W O : Type*} [Fintype W] {T : ℕ}
    (alg : WeakPhaseQueryCircuit d W O T) (η : ℝ) (u : Fin d → Bool) (t : ℕ) (ht : t ≤ T) :
    ‖alg.runPrefix η u t ht‖ = 1 := by
  induction t with
  | zero => rw [runPrefix_zero, LinearIsometryEquiv.norm_map, alg.norm_init]
  | succ t ih =>
      rw [runPrefix_succ, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
        ih (Nat.le_of_succ_le ht)]

theorem WeakPhaseQueryCircuit.norm_run {d : ℕ} {W O : Type*} [Fintype W] {T : ℕ}
    (alg : WeakPhaseQueryCircuit d W O T) (η : ℝ) (u : Fin d → Bool) :
    ‖alg.run η u‖ = 1 :=
  alg.norm_runPrefix η u T le_rfl

/-- Classical output distribution of a weak phase-query circuit. -/
noncomputable def WeakPhaseQueryCircuit.outputPMF {d : ℕ} {W O : Type*} [Fintype W] {T : ℕ}
    (alg : WeakPhaseQueryCircuit d W O T) (η : ℝ) (u : Fin d → Bool) : PMF O :=
  measureOut (alg.run η u) (alg.norm_run η u) alg.out

theorem WeakPhaseQueryCircuit.outputPMF_eq_measureOut {d : ℕ} {W O : Type*} [Fintype W] {T : ℕ}
    (alg : WeakPhaseQueryCircuit d W O T) (η : ℝ) (u : Fin d → Bool) :
    alg.outputPMF η u = measureOut (alg.run η u) (alg.norm_run η u) alg.out := by
  rfl

/-- Flip coordinate `j` of a bitstring `u : Fin d → Bool`. -/
private def flipBit {d : ℕ} (u : Fin d → Bool) (j : Fin d) : Fin d → Bool :=
  Function.update u j (!u j)

private theorem flipBit_invol {d : ℕ} (j : Fin d) :
    Function.Involutive (fun u : Fin d → Bool => flipBit u j) := by
  intro u
  funext i
  by_cases hi : i = j
  · subst hi; simp [flipBit]
  · simp [flipBit, hi]

private theorem norm_exp_two_mul_I_sub_one (η : ℝ) :
    ‖Complex.exp (2 * (η : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin η| := by
  have hsq : ‖Complex.exp (2 * (η : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin η|) ^ 2 := by
    have hexp : Complex.exp (2 * (η : ℂ) * Complex.I) =
        (Real.cos (2 * η) : ℂ) + (Real.sin (2 * η) : ℂ) * Complex.I := by
      have := Complex.exp_mul_I (2 * η : ℂ)
      push_cast at this ⊢
      simpa [mul_assoc] using this
    rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.one_re,
      Complex.sub_im, Complex.add_im, zero_add, Complex.mul_im, Complex.one_im]
    have htrig := Real.sin_sq_add_cos_sq (2 * η)
    have htrig1 := Real.sin_sq_add_cos_sq η
    have hcos2 := Real.cos_two_mul η
    rw [mul_pow, sq_abs]
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private theorem norm_exp_neg_two_mul_I_sub_one (η : ℝ) :
    ‖Complex.exp (-(2 * (η : ℂ) * Complex.I)) - 1‖ = 2 * |Real.sin η| := by
  have h := norm_exp_two_mul_I_sub_one (-η)
  simpa [Real.sin_neg, abs_neg] using h

private theorem norm_phaseFactor_ratio_sub_one_le {d : ℕ} (m : PhaseOracleMode) (η : ℝ)
    (u : Fin d → Bool) (j : Fin d) (b : Bool) :
    ‖star (phaseFactor m η u j b) * phaseFactor m η (flipBit u j) j b - 1‖ ≤
      2 * |Real.sin η| := by
  have hstar_pos : star (Complex.exp (2 * (η : ℂ) * Complex.I)) =
      Complex.exp (-(2 * (η : ℂ) * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [mul_assoc, map_ofNat]
  have hstar_neg : star (Complex.exp (-(2 * (η : ℂ) * Complex.I))) =
      Complex.exp (2 * (η : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [mul_assoc, map_ofNat]
  cases m <;> cases b <;> cases hu : u j <;>
    simp [phaseFactor, flipBit, hu, hstar_pos, hstar_neg,
      norm_exp_two_mul_I_sub_one, norm_exp_neg_two_mul_I_sub_one]

private theorem phaseFactor_flipBit_of_ne {d : ℕ} (m : PhaseOracleMode) (η : ℝ)
    (u : Fin d → Bool) {j j' : Fin d} (hne : j' ≠ j) (b : Bool) :
    phaseFactor m η (flipBit u j) j' b = phaseFactor m η u j' b := by
  simp [phaseFactor, flipBit, hne]

private theorem sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * (s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
      intro i _
      have : ∀ j ∈ s, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * f j + f j ^ 2 := fun j _ => by ring
      rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum,
      sum_const, nsmul_eq_mul]
    ring
  linarith

/-- **Lemma 6.1** (`lem:phase_oracle_bound`, unconditional): any `T`-query weak phase-kickback
algorithm recovering at least `3 / 4` of the bits of `u ∈ {0, 1}^d` with probability at least
`1 - δ` (for `δ < 1 / 3`) satisfies `((1 - 3 δ)² / 16) * d ≤ T * |sin η|`. -/
theorem phase_oracle_lower_bound {d : ℕ} {W : Type*} [Fintype W] {T : ℕ}
    (hd : 0 < d) (η : ℝ) {δ : ℝ} (hδ1 : δ < 1 / 3)
    (alg : WeakPhaseQueryCircuit d W (Fin d → Bool) T)
    (hrec : ∀ u : Fin d → Bool,
      1 - δ ≤ ((alg.outputPMF η u).toOuterMeasure
        {v | (3 / 4 : ℝ) * (d : ℝ) ≤ ((univ.filter fun j : Fin d => v j = u j).card : ℝ)}).toReal) :
    (1 - 3 * δ) ^ 2 * (d : ℝ) / 16 ≤ (T : ℝ) * |Real.sin η| := by
  classical
  let F : (t : ℕ) → t ≤ T → ℝ := fun t ht =>
    ∑ u : Fin d → Bool, ∑ j : Fin d,
      (1 - (inner ℂ (alg.runPrefix η u t ht) (alg.runPrefix η (flipBit u j) t ht)).re)
  have hF_le : ∀ (t : ℕ) (ht : t ≤ T),
      F t ht ≤ 2 * (2 : ℝ) ^ d * (t : ℝ) * |Real.sin η| := by
    intro t
    induction t with
    | zero =>
        intro ht
        simp only [F, WeakPhaseQueryCircuit.runPrefix_zero, Nat.cast_zero, mul_zero, zero_mul]
        have hzero : ∀ (u : Fin d → Bool) (j : Fin d),
            1 - (inner ℂ (alg.step 0 alg.init) (alg.step 0 alg.init)).re = 0 := by
          intro u j
          rw [inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map, alg.norm_init]
          simp
        rw [sum_eq_zero fun u _ => sum_eq_zero fun j _ => hzero u j]
    | succ t ih =>
        intro ht
        have ht' : t ≤ T := Nat.le_of_succ_le ht
        set m := alg.mode ⟨t, ht⟩
        set φ : (Fin d → Bool) → EuclideanSpace ℂ ((Fin d × Bool) × W) :=
          fun u => alg.runPrefix η u t ht'
        have hstep_diff : F (t + 1) ht - F t ht' ≤ 2 * (2 : ℝ) ^ d * |Real.sin η| := by
          have hsub_eq : F (t + 1) ht - F t ht' =
              ∑ u : Fin d → Bool, ∑ j : Fin d,
                ((inner ℂ (φ u) (φ (flipBit u j))).re -
                  (inner ℂ (phaseOracleGate m η u (φ u))
                    (phaseOracleGate m η (flipBit u j) (φ (flipBit u j)))).re) := by
            simp only [F, WeakPhaseQueryCircuit.runPrefix_succ, LinearIsometryEquiv.inner_map_map,
              ← sum_sub_distrib]
            refine sum_congr rfl fun u _ => sum_congr rfl fun j _ => ?_
            ring
          rw [hsub_eq]
          have hterm_le : ∀ (u : Fin d → Bool) (j : Fin d),
              (inner ℂ (φ u) (φ (flipBit u j))).re -
                (inner ℂ (phaseOracleGate m η u (φ u))
                  (phaseOracleGate m η (flipBit u j) (φ (flipBit u j)))).re ≤
                |Real.sin η| *
                  ∑ bw : Bool × W,
                    (‖(φ u).ofLp ((j, bw.1), bw.2)‖ ^ 2 +
                      ‖(φ (flipBit u j)).ofLp ((j, bw.1), bw.2)‖ ^ 2) := by
            intro u j
            have hdiff_inner : inner ℂ (phaseOracleGate m η u (φ u))
                  (phaseOracleGate m η (flipBit u j) (φ (flipBit u j))) -
                inner ℂ (φ u) (φ (flipBit u j)) =
                ∑ bw : Bool × W,
                  (star (phaseFactor m η u j bw.1) * phaseFactor m η (flipBit u j) j bw.1 - 1) *
                    (star ((φ u).ofLp ((j, bw.1), bw.2)) *
                      (φ (flipBit u j)).ofLp ((j, bw.1), bw.2)) := by
              simp only [PiLp.inner_apply, RCLike.inner_apply', ← sum_sub_distrib]
              rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
              rw [sum_eq_single j]
              · rw [Fintype.sum_prod_type]
                refine sum_congr rfl fun b _ => sum_congr rfl fun w _ => ?_
                change (starRingEnd ℂ) ((phaseOracleGate m η u (φ u)).ofLp ((j, b), w)) *
                    (phaseOracleGate m η (flipBit u j) (φ (flipBit u j))).ofLp ((j, b), w) -
                  (starRingEnd ℂ) ((φ u).ofLp ((j, b), w)) * (φ (flipBit u j)).ofLp ((j, b), w) = _
                rw [phaseOracleGate_apply, phaseOracleGate_apply, map_mul]
                simp only [Complex.star_def]
                ring
              · intro j' _ hne
                refine sum_eq_zero fun b _ => sum_eq_zero fun w _ => ?_
                change (starRingEnd ℂ) ((phaseOracleGate m η u (φ u)).ofLp ((j', b), w)) *
                    (phaseOracleGate m η (flipBit u j) (φ (flipBit u j))).ofLp ((j', b), w) -
                  (starRingEnd ℂ) ((φ u).ofLp ((j', b), w)) * (φ (flipBit u j)).ofLp ((j', b), w) =
                  0
                rw [phaseOracleGate_apply, phaseOracleGate_apply, map_mul,
                  phaseFactor_flipBit_of_ne m η u hne b]
                have h1 : (starRingEnd ℂ) (phaseFactor m η u j' b) *
                    phaseFactor m η u j' b = 1 := by
                  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phaseFactor]
                  norm_num
                calc (starRingEnd ℂ) (phaseFactor m η u j' b) *
                      (starRingEnd ℂ) ((φ u).ofLp ((j', b), w)) *
                      (phaseFactor m η u j' b * (φ (flipBit u j)).ofLp ((j', b), w)) -
                      (starRingEnd ℂ) ((φ u).ofLp ((j', b), w)) *
                      (φ (flipBit u j)).ofLp ((j', b), w)
                    = ((starRingEnd ℂ) (phaseFactor m η u j' b) * phaseFactor m η u j' b - 1) *
                        ((starRingEnd ℂ) ((φ u).ofLp ((j', b), w)) *
                          (φ (flipBit u j)).ofLp ((j', b), w)) := by ring
                  _ = 0 := by rw [h1, sub_self, zero_mul]
              · intro hnot; exact absurd (mem_univ j) hnot
            have hre_le : (inner ℂ (φ u) (φ (flipBit u j))).re -
                (inner ℂ (phaseOracleGate m η u (φ u))
                  (phaseOracleGate m η (flipBit u j) (φ (flipBit u j)))).re ≤
                ‖inner ℂ (phaseOracleGate m η u (φ u))
                  (phaseOracleGate m η (flipBit u j) (φ (flipBit u j))) -
                  inner ℂ (φ u) (φ (flipBit u j))‖ := by
              have hneg := Complex.re_le_norm
                (inner ℂ (φ u) (φ (flipBit u j)) -
                  inner ℂ (phaseOracleGate m η u (φ u))
                    (phaseOracleGate m η (flipBit u j) (φ (flipBit u j))))
              simpa [norm_sub_rev] using hneg
            refine hre_le.trans ?_
            rw [hdiff_inner]
            calc ‖∑ bw : Bool × W,
                    (star (phaseFactor m η u j bw.1) * phaseFactor m η (flipBit u j) j bw.1 - 1) *
                      (star ((φ u).ofLp ((j, bw.1), bw.2)) *
                        (φ (flipBit u j)).ofLp ((j, bw.1), bw.2))‖
                ≤ ∑ bw : Bool × W,
                    ‖(star (phaseFactor m η u j bw.1) * phaseFactor m η (flipBit u j) j bw.1 - 1) *
                      (star ((φ u).ofLp ((j, bw.1), bw.2)) *
                        (φ (flipBit u j)).ofLp ((j, bw.1), bw.2))‖ := norm_sum_le _ _
              _ ≤ ∑ bw : Bool × W,
                    |Real.sin η| *
                      (‖(φ u).ofLp ((j, bw.1), bw.2)‖ ^ 2 +
                        ‖(φ (flipBit u j)).ofLp ((j, bw.1), bw.2)‖ ^ 2) := by
                  refine sum_le_sum fun bw _ => ?_
                  rw [norm_mul, norm_mul, norm_star]
                  have hfac := norm_phaseFactor_ratio_sub_one_le m η u j bw.1
                  have hamgm : 2 * (‖(φ u).ofLp ((j, bw.1), bw.2)‖ *
                      ‖(φ (flipBit u j)).ofLp ((j, bw.1), bw.2)‖) ≤
                      ‖(φ u).ofLp ((j, bw.1), bw.2)‖ ^ 2 +
                        ‖(φ (flipBit u j)).ofLp ((j, bw.1), bw.2)‖ ^ 2 := by
                    nlinarith [sq_nonneg (‖(φ u).ofLp ((j, bw.1), bw.2)‖ -
                      ‖(φ (flipBit u j)).ofLp ((j, bw.1), bw.2)‖)]
                  have hmul := mul_le_mul_of_nonneg_right hfac
                    (mul_nonneg (norm_nonneg ((φ u).ofLp ((j, bw.1), bw.2)))
                      (norm_nonneg ((φ (flipBit u j)).ofLp ((j, bw.1), bw.2))))
                  have hsin := mul_le_mul_of_nonneg_left hamgm (abs_nonneg (Real.sin η))
                  nlinarith
              _ = |Real.sin η| * ∑ bw : Bool × W,
                    (‖(φ u).ofLp ((j, bw.1), bw.2)‖ ^ 2 +
                      ‖(φ (flipBit u j)).ofLp ((j, bw.1), bw.2)‖ ^ 2) := by rw [mul_sum]
          have hsum_norm : ∀ u : Fin d → Bool,
              ∑ j : Fin d, ∑ bw : Bool × W, ‖(φ u).ofLp ((j, bw.1), bw.2)‖ ^ 2 = 1 := by
            intro u
            have h1 : ‖φ u‖ ^ 2 = 1 := by rw [alg.norm_runPrefix η u t ht', one_pow]
            rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
            simpa [Fintype.sum_prod_type] using h1
          have hsum_part1 : ∑ u : Fin d → Bool, ∑ j : Fin d, ∑ bw : Bool × W,
              ‖(φ u).ofLp ((j, bw.1), bw.2)‖ ^ 2 = (2 : ℝ) ^ d := by
            simp [hsum_norm, Fintype.card_pi, Fintype.card_bool]
          have hsum_part2 : ∑ u : Fin d → Bool, ∑ j : Fin d, ∑ bw : Bool × W,
              ‖(φ (flipBit u j)).ofLp ((j, bw.1), bw.2)‖ ^ 2 = (2 : ℝ) ^ d := by
            rw [sum_comm]
            have hreidx : ∀ j : Fin d,
                ∑ u : Fin d → Bool, ∑ bw : Bool × W,
                  ‖(φ (flipBit u j)).ofLp ((j, bw.1), bw.2)‖ ^ 2 =
                ∑ u : Fin d → Bool, ∑ bw : Bool × W, ‖(φ u).ofLp ((j, bw.1), bw.2)‖ ^ 2 := by
              intro j
              exact (flipBit_invol j).bijective.sum_comp
                (fun u => ∑ bw : Bool × W, ‖(φ u).ofLp ((j, bw.1), bw.2)‖ ^ 2)
            rw [sum_congr rfl fun j _ => hreidx j, sum_comm]
            exact hsum_part1
          calc ∑ u : Fin d → Bool, ∑ j : Fin d,
                ((inner ℂ (φ u) (φ (flipBit u j))).re -
                  (inner ℂ (phaseOracleGate m η u (φ u))
                    (phaseOracleGate m η (flipBit u j) (φ (flipBit u j)))).re)
              ≤ ∑ u : Fin d → Bool, ∑ j : Fin d,
                  |Real.sin η| * ∑ bw : Bool × W,
                    (‖(φ u).ofLp ((j, bw.1), bw.2)‖ ^ 2 +
                      ‖(φ (flipBit u j)).ofLp ((j, bw.1), bw.2)‖ ^ 2) :=
                sum_le_sum fun u _ => sum_le_sum fun j _ => hterm_le u j
            _ = |Real.sin η| *
                  ((∑ u : Fin d → Bool, ∑ j : Fin d, ∑ bw : Bool × W,
                      ‖(φ u).ofLp ((j, bw.1), bw.2)‖ ^ 2) +
                   (∑ u : Fin d → Bool, ∑ j : Fin d, ∑ bw : Bool × W,
                      ‖(φ (flipBit u j)).ofLp ((j, bw.1), bw.2)‖ ^ 2)) := by
                simp_rw [sum_add_distrib, ← mul_sum, ← sum_add_distrib]
            _ = 2 * (2 : ℝ) ^ d * |Real.sin η| := by rw [hsum_part1, hsum_part2]; ring
        have hprev := ih ht'
        push_cast
        linarith
  -- Lower bound on `F T` via `norm_inner_sq_add_sq_measureProb_sub_le_one` + Cauchy-Schwarz.
  let Strue : Fin d → Finset ((Fin d × Bool) × W) := fun j =>
    univ.filter fun q => alg.out q j = true
  let qProb : (Fin d → Bool) → Fin d → ℝ := fun u j => measureProb (alg.run η u) (Strue j)
  let accProb : (Fin d → Bool) → Fin d → ℝ := fun u j =>
    measureProb (alg.run η u) (univ.filter fun q => alg.out q j = u j)
  have hacc_eq : ∀ (u : Fin d → Bool) (j : Fin d),
      accProb u j = if u j then qProb u j else 1 - qProb u j := by
    intro u j
    cases huj : u j
    · simp only [accProb, qProb, huj, Bool.false_eq_true, ↓reduceIte]
      have hcompl : (univ.filter fun q => alg.out q j = false) = (Strue j)ᶜ := by
        ext q; simp [Strue]
      rw [hcompl, measureProb_compl, alg.norm_run η u, one_pow]
    · simp [accProb, qProb, Strue, huj]
  have hpair_le : ∀ (u : Fin d → Bool) (j : Fin d),
      accProb u j + accProb (flipBit u j) j ≤ 1 + |qProb u j - qProb (flipBit u j) j| := by
    intro u j
    rw [hacc_eq u j, hacc_eq (flipBit u j) j]
    cases huj : u j
    · simp only [flipBit, Function.update_self, huj, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte]
      linarith [neg_le_abs (qProb u j - qProb (Function.update u j true) j)]
    · simp only [flipBit, Function.update_self, huj, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      linarith [le_abs_self (qProb u j - qProb (Function.update u j false) j)]
  have hacc_sum_ge : ∀ u : Fin d → Bool,
      (3 / 4 : ℝ) * (d : ℝ) * (1 - δ) ≤ ∑ j : Fin d, accProb u j := by
    intro u
    have hswap : ∑ j : Fin d, accProb u j =
        ∑ q : (Fin d × Bool) × W,
          ‖(alg.run η u).ofLp q‖ ^ 2 *
            ((univ.filter fun j : Fin d => alg.out q j = u j).card : ℝ) := by
      simp only [accProb, measureProb, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [card_filter, Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hswap]
    set GoodQ : Finset ((Fin d × Bool) × W) :=
      univ.filter fun q =>
        (3 / 4 : ℝ) * (d : ℝ) ≤ ((univ.filter fun j : Fin d => alg.out q j = u j).card : ℝ)
    have hprob_good : 1 - δ ≤ measureProb (alg.run η u) GoodQ := by
      have hrecu := hrec u
      have heq : ((alg.outputPMF η u).toOuterMeasure
          {v | (3 / 4 : ℝ) * (d : ℝ) ≤
            ((univ.filter fun j : Fin d => v j = u j).card : ℝ)}).toReal =
          measureProb (alg.run η u) GoodQ := by
        rw [WeakPhaseQueryCircuit.outputPMF_eq_measureOut, measureOut_toOuterMeasure_apply,
          ENNReal.toReal_ofReal (measureProb_nonneg _ _)]
      rwa [heq] at hrecu
    calc (3 / 4 : ℝ) * (d : ℝ) * (1 - δ)
        ≤ (3 / 4 : ℝ) * (d : ℝ) * measureProb (alg.run η u) GoodQ :=
          mul_le_mul_of_nonneg_left hprob_good (by positivity)
      _ = ∑ q ∈ GoodQ, ‖(alg.run η u).ofLp q‖ ^ 2 * ((3 / 4 : ℝ) * (d : ℝ)) := by
          rw [measureProb, mul_sum]; refine sum_congr rfl fun q _ => by ring
      _ ≤ ∑ q ∈ GoodQ, ‖(alg.run η u).ofLp q‖ ^ 2 *
            ((univ.filter fun j : Fin d => alg.out q j = u j).card : ℝ) := by
          refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (mem_filter.mp hq).2 (sq_nonneg _)
      _ ≤ ∑ q : (Fin d × Bool) × W, ‖(alg.run η u).ofLp q‖ ^ 2 *
            ((univ.filter fun j : Fin d => alg.out q j = u j).card : ℝ) :=
          sum_le_univ_sum_of_nonneg fun q => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have habs_sum_ge :
      (2 : ℝ) ^ d * (d : ℝ) * ((1 - 3 * δ) / 2) ≤
        ∑ u : Fin d → Bool, ∑ j : Fin d, |qProb u j - qProb (flipBit u j) j| := by
    have hflip_sum : ∑ u : Fin d → Bool, ∑ j : Fin d, accProb (flipBit u j) j =
        ∑ u : Fin d → Bool, ∑ j : Fin d, accProb u j := by
      rw [sum_comm]
      have h1 : ∀ j : Fin d, ∑ u : Fin d → Bool, accProb (flipBit u j) j =
          ∑ u : Fin d → Bool, accProb u j := fun j =>
        (flipBit_invol j).bijective.sum_comp (fun u => accProb u j)
      rw [sum_congr rfl fun j _ => h1 j, sum_comm]
    have htot : (2 : ℝ) ^ d * ((3 / 4 : ℝ) * (d : ℝ) * (1 - δ)) ≤
        ∑ u : Fin d → Bool, ∑ j : Fin d, accProb u j := by
      calc (2 : ℝ) ^ d * ((3 / 4 : ℝ) * (d : ℝ) * (1 - δ))
          = ∑ _u : Fin d → Bool, ((3 / 4 : ℝ) * (d : ℝ) * (1 - δ)) := by
            simp [Fintype.card_pi, Fintype.card_bool]
        _ ≤ ∑ u : Fin d → Bool, ∑ j : Fin d, accProb u j :=
            sum_le_sum fun u _ => hacc_sum_ge u
    have hupper : ∑ u : Fin d → Bool, ∑ j : Fin d, (accProb u j + accProb (flipBit u j) j) ≤
        (2 : ℝ) ^ d * (d : ℝ) +
          ∑ u : Fin d → Bool, ∑ j : Fin d, |qProb u j - qProb (flipBit u j) j| := by
      have hconst : ∑ _u : Fin d → Bool, ∑ _j : Fin d, (1 : ℝ) = (2 : ℝ) ^ d * (d : ℝ) := by
        simp [Fintype.card_pi, Fintype.card_bool]
      calc ∑ u : Fin d → Bool, ∑ j : Fin d, (accProb u j + accProb (flipBit u j) j)
          ≤ ∑ u : Fin d → Bool, ∑ j : Fin d, (1 + |qProb u j - qProb (flipBit u j) j|) :=
            sum_le_sum fun u _ => sum_le_sum fun j _ => hpair_le u j
        _ = (∑ _u : Fin d → Bool, ∑ _j : Fin d, (1 : ℝ)) +
              ∑ u : Fin d → Bool, ∑ j : Fin d, |qProb u j - qProb (flipBit u j) j| := by
            simp_rw [sum_add_distrib]
        _ = _ := by rw [hconst]
    have hsplit : ∑ u : Fin d → Bool, ∑ j : Fin d, (accProb u j + accProb (flipBit u j) j) =
        2 * ∑ u : Fin d → Bool, ∑ j : Fin d, accProb u j := by
      simp_rw [sum_add_distrib]; rw [hflip_sum]; ring
    linarith
  have hsq_le_F :
      ∑ u : Fin d → Bool, ∑ j : Fin d, (qProb u j - qProb (flipBit u j) j) ^ 2 ≤
        2 * F T le_rfl := by
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hov := norm_inner_sq_add_sq_measureProb_sub_le_one
      (alg.norm_run η u) (alg.norm_run η (flipBit u j)) (Strue j)
    have hr1 : ‖inner ℂ (alg.run η u) (alg.run η (flipBit u j))‖ ≤ 1 := by
      calc ‖inner ℂ (alg.run η u) (alg.run η (flipBit u j))‖
          ≤ ‖alg.run η u‖ * ‖alg.run η (flipBit u j)‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [alg.norm_run, alg.norm_run, mul_one]
    have hre_le : (inner ℂ (alg.run η u) (alg.run η (flipBit u j))).re ≤
        ‖inner ℂ (alg.run η u) (alg.run η (flipBit u j))‖ := Complex.re_le_norm _
    have hnn : 0 ≤ ‖inner ℂ (alg.run η u) (alg.run η (flipBit u j))‖ := norm_nonneg _
    change (qProb u j - qProb (flipBit u j) j) ^ 2 ≤
      2 * (1 - (inner ℂ (alg.run η u) (alg.run η (flipBit u j))).re)
    nlinarith
  have hcs := sq_sum_le_card_mul_sum_sq' (univ : Finset ((Fin d → Bool) × Fin d))
    (fun p => |qProb p.1 p.2 - qProb (flipBit p.1 p.2) p.2|)
  have hcard : ((univ : Finset ((Fin d → Bool) × Fin d)).card : ℝ) = (2 : ℝ) ^ d * (d : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool]
  rw [hcard, Fintype.sum_prod_type, Fintype.sum_prod_type] at hcs
  simp_rw [sq_abs] at hcs
  have hFT := hF_le T le_rfl
  have hpos_scale : (0 : ℝ) < (2 : ℝ) ^ d * (d : ℝ) := by
    have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  have h13 : 0 < 1 - 3 * δ := by linarith
  have hlhs_sq : ((2 : ℝ) ^ d * (d : ℝ) * ((1 - 3 * δ) / 2)) ^ 2 ≤
      ((2 : ℝ) ^ d * (d : ℝ)) * (4 * (2 : ℝ) ^ d * (T : ℝ) * |Real.sin η|) := by
    have h1 := pow_le_pow_left₀ (by positivity) habs_sum_ge 2
    have h2 : ∑ u : Fin d → Bool, ∑ j : Fin d, (qProb u j - qProb (flipBit u j) j) ^ 2 ≤
        4 * (2 : ℝ) ^ d * (T : ℝ) * |Real.sin η| := by linarith
    have h3 : ((2 : ℝ) ^ d * (d : ℝ)) *
        (∑ u : Fin d → Bool, ∑ j : Fin d, (qProb u j - qProb (flipBit u j) j) ^ 2) ≤
        ((2 : ℝ) ^ d * (d : ℝ)) * (4 * (2 : ℝ) ^ d * (T : ℝ) * |Real.sin η|) :=
      mul_le_mul_of_nonneg_left h2 hpos_scale.le
    exact h1.trans (hcs.trans h3)
  have hpos_cancel : (0 : ℝ) < (2 : ℝ) ^ (2 * d) * (d : ℝ) := by
    have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  have hfactor : ((2 : ℝ) ^ (2 * d) * (d : ℝ)) * ((1 - 3 * δ) ^ 2 * (d : ℝ) / 16) ≤
      ((2 : ℝ) ^ (2 * d) * (d : ℝ)) * ((T : ℝ) * |Real.sin η|) := by
    have h2d : ((2 : ℝ) ^ d) ^ 2 = (2 : ℝ) ^ (2 * d) := by rw [← pow_mul, mul_comm]
    have hlhs_eq : ((2 : ℝ) ^ d * (d : ℝ) * ((1 - 3 * δ) / 2)) ^ 2 =
        4 * (((2 : ℝ) ^ (2 * d) * (d : ℝ)) * ((1 - 3 * δ) ^ 2 * (d : ℝ) / 16)) := by
      rw [← h2d]; ring
    have hrhs_eq : ((2 : ℝ) ^ d * (d : ℝ)) * (4 * (2 : ℝ) ^ d * (T : ℝ) * |Real.sin η|) =
        4 * (((2 : ℝ) ^ (2 * d) * (d : ℝ)) * ((T : ℝ) * |Real.sin η|)) := by
      rw [← h2d]; ring
    linarith
  exact le_of_mul_le_mul_left hfactor hpos_cancel

/-- Angle form of **Lemma 6.1** (`lem:phase_oracle_bound`): for `η > 0`,
`T ≥ ((1 - 3 δ)² / (16 η)) * d`. -/
theorem phase_oracle_lower_bound_div_angle {d : ℕ} {W : Type*} [Fintype W] {T : ℕ}
    (hd : 0 < d) {η δ : ℝ} (hη : 0 < η) (hδ1 : δ < 1 / 3)
    (alg : WeakPhaseQueryCircuit d W (Fin d → Bool) T)
    (hrec : ∀ u : Fin d → Bool,
      1 - δ ≤ ((alg.outputPMF η u).toOuterMeasure
        {v | (3 / 4 : ℝ) * (d : ℝ) ≤ ((univ.filter fun j : Fin d => v j = u j).card : ℝ)}).toReal) :
    (1 - 3 * δ) ^ 2 * (d : ℝ) / (16 * η) ≤ (T : ℝ) := by
  have hsin := phase_oracle_lower_bound hd η hδ1 alg hrec
  have habs : |Real.sin η| ≤ η := by
    simpa [abs_of_pos hη] using Real.abs_sin_le_abs (x := η)
  have hTsin : (T : ℝ) * |Real.sin η| ≤ (T : ℝ) * η :=
    mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg T)
  rw [div_le_iff₀ (by positivity)]
  linarith

end WeakPhaseOracle

end Papers.arxiv_2309_10887
