module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Liu, Mengting Wang, Zixian Li,
   "Quantum All-Subkeys-Recovery Attacks on 6-round Feistel-2* Structure Based on
   Multi-Equations Quantum Claw Finding", arXiv:2309.13548, https://arxiv.org/abs/2309.13548,
   DOI: https://doi.org/10.1007/s11128-023-03877-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase-Gapped Spectral Amplitude Amplification

General spectral amplitude amplification for a diagonal phase-gapped unitary `U` composed with a
rank-one reflection `I - 2 |g⟩⟨g|` about a real symmetric target state `g`, proved unconditionally
under standard Lean axioms via the secular resolvent equation and the intermediate value theorem.

## Main definitions

* `Papers.«arxiv-2309.13548».PairedIdx`: basis index `Option (Fin d × Bool)` for a `(2d + 1)`-dim
  conjugate-paired eigenbasis.
* `Papers.«arxiv-2309.13548».diagPhaseUnitary`: diagonal unitary with eigenvalue `1` at `none` and
  `exp (± i φⱼ)` at `some (j, ±)`.
* `Papers.«arxiv-2309.13548».rankOneReflect`: rank-one reflection `I - 2 |g⟩⟨g|`.
* `Papers.«arxiv-2309.13548».symmMarkedVec`, `pairedStartVec`: symmetric marked and initial states.

## Main results

* `Papers.«arxiv-2309.13548».spectral_walk_success_lower_bound`: unconditional lower bound on
  `|⟨g, G^k ψ₀⟩|` for `G = diagPhaseUnitary φ ∘ rankOneReflect g` at `k ≤ π / (4 √γ ε)`.
-/

public section

namespace Papers.arxiv_2309_13548

open Finset Real

section SpectralAmplification

/-- Basis index for a `(2d + 1)`-dimensional conjugate-paired eigenbasis:
`none` has eigenvalue `1`, `some (j, true)` has `exp (i φⱼ)`, `some (j, false)` has
`exp (-i φⱼ)`. -/
abbrev PairedIdx (d : ℕ) := Option (Fin d × Bool)

/-- Diagonal unitary with eigenvalue `1` at `none` and `exp (± i φⱼ)` at `some (j, ±)`. -/
noncomputable def diagPhaseUnitary {d : ℕ} (φ : Fin d → ℝ) :
    EuclideanSpace ℂ (PairedIdx d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (PairedIdx d) :=
  { toLinearEquiv :=
      { toFun := fun ψ ↦ WithLp.toLp 2 fun x ↦
          match x with
          | none => ψ.ofLp none
          | some (j, true) => Complex.exp (Complex.I * (φ j : ℂ)) * ψ.ofLp (some (j, true))
          | some (j, false) => Complex.exp (-Complex.I * (φ j : ℂ)) * ψ.ofLp (some (j, false))
        invFun := fun ψ ↦ WithLp.toLp 2 fun x ↦
          match x with
          | none => ψ.ofLp none
          | some (j, true) => Complex.exp (-Complex.I * (φ j : ℂ)) * ψ.ofLp (some (j, true))
          | some (j, false) => Complex.exp (Complex.I * (φ j : ℂ)) * ψ.ofLp (some (j, false))
        map_add' := fun ψ₁ ψ₂ ↦ by
          ext x; rcases x with _ | ⟨j, b⟩ <;> [simp; (cases b <;> simp [mul_add])]
        map_smul' := fun c ψ ↦ by
          ext x
          rcases x with _ | ⟨j, b⟩
          · simp
          · cases b <;> simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring
        left_inv := fun ψ ↦ by
          ext x
          rcases x with _ | ⟨j, b⟩
          · rfl
          · cases b <;> simp [← mul_assoc, ← Complex.exp_add]
        right_inv := fun ψ ↦ by
          ext x
          rcases x with _ | ⟨j, b⟩
          · rfl
          · cases b <;> simp [← mul_assoc, ← Complex.exp_add] }
    norm_map' := fun ψ ↦ by
      have hsq : ‖(WithLp.toLp 2 fun x : PairedIdx d ↦
          match x with
          | none => ψ.ofLp none
          | some (j, true) => Complex.exp (Complex.I * (φ j : ℂ)) * ψ.ofLp (some (j, true))
          | some (j, false) =>
              Complex.exp (-Complex.I * (φ j : ℂ)) * ψ.ofLp (some (j, false)) :
          EuclideanSpace ℂ (PairedIdx d))‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rcases x with _ | ⟨j, b⟩
        · rfl
        · cases b
          · simp only [norm_mul]
            rw [show -Complex.I * (φ j : ℂ) = ((-(φ j) : ℝ) : ℂ) * Complex.I by
                  rw [Complex.ofReal_neg]; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
          · simp only [norm_mul]
            rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

theorem diagPhaseUnitary_none {d : ℕ} (φ : Fin d → ℝ) (ψ : EuclideanSpace ℂ (PairedIdx d)) :
    (diagPhaseUnitary φ ψ).ofLp none = ψ.ofLp none := by
  rfl

theorem diagPhaseUnitary_some_true {d : ℕ} (φ : Fin d → ℝ) (ψ : EuclideanSpace ℂ (PairedIdx d))
    (j : Fin d) :
    (diagPhaseUnitary φ ψ).ofLp (some (j, true)) =
      Complex.exp (Complex.I * (φ j : ℂ)) * ψ.ofLp (some (j, true)) := by
  rfl

theorem diagPhaseUnitary_some_false {d : ℕ} (φ : Fin d → ℝ) (ψ : EuclideanSpace ℂ (PairedIdx d))
    (j : Fin d) :
    (diagPhaseUnitary φ ψ).ofLp (some (j, false)) =
      Complex.exp (-Complex.I * (φ j : ℂ)) * ψ.ofLp (some (j, false)) := by
  rfl

/-- Rank-one reflection `I - 2 |g⟩⟨g|` about a unit vector `g` on `EuclideanSpace ℂ ι`. -/
noncomputable def rankOneReflect {ι : Type*} [Fintype ι] (g : EuclideanSpace ℂ ι)
    (hg : ‖g‖ = 1) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  { toLinearEquiv :=
      { toFun := fun ψ ↦ ψ - (2 * @inner ℂ _ _ g ψ) • g
        invFun := fun ψ ↦ ψ - (2 * @inner ℂ _ _ g ψ) • g
        map_add' := fun ψ₁ ψ₂ ↦ by simp only [inner_add_right, mul_add, add_smul]; module
        map_smul' := fun c ψ ↦ by
          simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]; module
        left_inv := fun ψ ↦ by
          have hgg : @inner ℂ _ _ g g = 1 := by
            rw [inner_self_eq_norm_sq_to_K, hg]; norm_num
          simp only [inner_sub_right, inner_smul_right, hgg, mul_one]
          module
        right_inv := fun ψ ↦ by
          have hgg : @inner ℂ _ _ g g = 1 := by
            rw [inner_self_eq_norm_sq_to_K, hg]; norm_num
          simp only [inner_sub_right, inner_smul_right, hgg, mul_one]
          module }
    norm_map' := fun ψ ↦ by
      have hgg : @inner ℂ _ _ g g = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hg]; norm_num
      have hsq : ‖ψ - (2 * @inner ℂ _ _ g ψ) • g‖ ^ 2 = ‖ψ‖ ^ 2 := by
        have h1 : @inner ℂ _ _ (ψ - (2 * @inner ℂ _ _ g ψ) • g)
            (ψ - (2 * @inner ℂ _ _ g ψ) • g) =
            ((‖ψ - (2 * @inner ℂ _ _ g ψ) • g‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; exact (Complex.ofReal_pow _ 2).symm
        have h2 : @inner ℂ _ _ ψ ψ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; exact (Complex.ofReal_pow _ 2).symm
        have hψg : @inner ℂ _ _ ψ g = star (@inner ℂ _ _ g ψ) := (inner_conj_symm ψ g).symm
        have hexp : @inner ℂ _ _ (ψ - (2 * @inner ℂ _ _ g ψ) • g)
            (ψ - (2 * @inner ℂ _ _ g ψ) • g) = @inner ℂ _ _ ψ ψ := by
          simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            hgg, hψg, mul_one, RCLike.star_def, map_mul, map_ofNat]
          ring
        exact Complex.ofReal_injective (by rw [← h1, hexp, h2])
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

theorem rankOneReflect_apply {ι : Type*} [Fintype ι] (g : EuclideanSpace ℂ ι)
    (hg : ‖g‖ = 1) (ψ : EuclideanSpace ℂ ι) :
    rankOneReflect g hg ψ = ψ - (2 * @inner ℂ _ _ g ψ) • g := by
  rfl

/-- Real symmetric marked state `g` with `g none = ε` and `g (some (j, ±)) = c j`. -/
noncomputable def symmMarkedVec {d : ℕ} (ε : ℝ) (c : Fin d → ℝ) :
    EuclideanSpace ℂ (PairedIdx d) :=
  WithLp.toLp 2 fun x ↦
    match x with
    | none => (ε : ℂ)
    | some (j, _) => (c j : ℂ)

theorem symmMarkedVec_none {d : ℕ} (ε : ℝ) (c : Fin d → ℝ) :
    (symmMarkedVec ε c).ofLp none = (ε : ℂ) := by
  rfl

theorem symmMarkedVec_some {d : ℕ} (ε : ℝ) (c : Fin d → ℝ) (j : Fin d) (b : Bool) :
    (symmMarkedVec ε c).ofLp (some (j, b)) = (c j : ℂ) := by
  rfl

theorem norm_symmMarkedVec {d : ℕ} (ε : ℝ) (c : Fin d → ℝ)
    (hunit : ε ^ 2 + 2 * ∑ j : Fin d, c j ^ 2 = 1) :
    ‖symmMarkedVec ε c‖ = 1 := by
  have hsq : ‖symmMarkedVec ε c‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option, Fintype.sum_prod_type]
    simp only [symmMarkedVec, Fintype.sum_bool, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Finset.sum_add_distrib]
    linarith
  nlinarith [norm_nonneg (symmMarkedVec ε c)]

/-- Starting state `|ψ₀⟩ = |none⟩` in `EuclideanSpace ℂ (PairedIdx d)`. -/
noncomputable def pairedStartVec (d : ℕ) : EuclideanSpace ℂ (PairedIdx d) :=
  WithLp.toLp 2 fun x ↦ if x = none then 1 else 0

theorem pairedStartVec_none (d : ℕ) : (pairedStartVec d).ofLp none = 1 := by
  rfl

theorem pairedStartVec_some (d : ℕ) (x : Fin d × Bool) :
    (pairedStartVec d).ofLp (some x) = 0 := by
  rfl

theorem norm_pairedStartVec (d : ℕ) : ‖pairedStartVec d‖ = 1 := by
  have hsq : ‖pairedStartVec d‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
    simp [pairedStartVec]
  nlinarith [norm_nonneg (pairedStartVec d)]

private theorem complex_norm_sq_exp_sub (α β : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ ^ 2 =
      4 * Real.sin ((α - β) / 2) ^ 2 := by
  have hdiff : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
      Complex.exp (Complex.I * (((α + β) / 2 : ℝ) : ℂ)) *
        (2 * Complex.I * (Real.sin ((α - β) / 2) : ℂ)) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : Complex.I * (((α + β) / 2 : ℝ) : ℂ) + (((α - β) / 2 : ℝ) : ℂ) * Complex.I =
        Complex.I * (α : ℂ) := by push_cast; ring
    have h2 : Complex.I * (((α + β) / 2 : ℝ) : ℂ) + (-((((α - β) / 2 : ℝ) : ℂ) * Complex.I)) =
        Complex.I * (β : ℂ) := by push_cast; ring
    have hneg : -(((α - β) / 2 : ℝ) : ℂ) * Complex.I =
        -((((α - β) / 2 : ℝ) : ℂ) * Complex.I) := neg_mul _ _
    have h3 : (2 * Complex.I) *
        ((Complex.exp (-((((α - β) / 2 : ℝ) : ℂ) * Complex.I)) -
          Complex.exp ((((α - β) / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) =
        Complex.exp ((((α - β) / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-((((α - β) / 2 : ℝ) : ℂ) * Complex.I)) := by
      have : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (Complex.exp ((((α - β) / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-((((α - β) / 2 : ℝ) : ℂ) * Complex.I))) * (-this)
    rw [hneg, h3, mul_sub, ← Complex.exp_add, ← Complex.exp_add, h1, h2]
  rw [hdiff, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  norm_num
  rw [mul_pow, sq_abs]
  ring

private theorem sum_inv_sin_sq_pair (φ ω : ℝ)
    (h1 : Real.sin ((φ - ω) / 2) ≠ 0) (h2 : Real.sin ((φ + ω) / 2) ≠ 0) :
    (4 * Real.sin ((φ - ω) / 2) ^ 2)⁻¹ + (4 * Real.sin ((φ + ω) / 2) ^ 2)⁻¹ =
      (Real.sin (φ / 2) ^ 2 + Real.sin (ω / 2) ^ 2 -
        2 * Real.sin (φ / 2) ^ 2 * Real.sin (ω / 2) ^ 2) /
      (2 * (Real.sin (φ / 2) ^ 2 - Real.sin (ω / 2) ^ 2) ^ 2) := by
  have hprod : Real.sin ((φ - ω) / 2) * Real.sin ((φ + ω) / 2) =
      Real.sin (φ / 2) ^ 2 - Real.sin (ω / 2) ^ 2 := by
    rw [show (φ - ω) / 2 = φ / 2 - ω / 2 by ring,
      show (φ + ω) / 2 = φ / 2 + ω / 2 by ring,
      Real.sin_sub, Real.sin_add]
    have hsp := Real.sin_sq_add_cos_sq (φ / 2)
    have hsw := Real.sin_sq_add_cos_sq (ω / 2)
    nlinarith
  have hsum : Real.sin ((φ - ω) / 2) ^ 2 + Real.sin ((φ + ω) / 2) ^ 2 =
      2 * (Real.sin (φ / 2) ^ 2 + Real.sin (ω / 2) ^ 2 -
        2 * Real.sin (φ / 2) ^ 2 * Real.sin (ω / 2) ^ 2) := by
    rw [show (φ - ω) / 2 = φ / 2 - ω / 2 by ring,
      show (φ + ω) / 2 = φ / 2 + ω / 2 by ring,
      Real.sin_sub, Real.sin_add]
    have hsp := Real.sin_sq_add_cos_sq (φ / 2)
    have hsw := Real.sin_sq_add_cos_sq (ω / 2)
    nlinarith
  have hden : Real.sin (φ / 2) ^ 2 - Real.sin (ω / 2) ^ 2 ≠ 0 := by
    rw [← hprod]; exact mul_ne_zero h1 h2
  have hsq : Real.sin ((φ - ω) / 2) ^ 2 * Real.sin ((φ + ω) / 2) ^ 2 =
      (Real.sin (φ / 2) ^ 2 - Real.sin (ω / 2) ^ 2) ^ 2 := by
    rw [← mul_pow, hprod]
  field_simp [h1, h2, hden]
  nlinarith [hsum, hsq]

private theorem complex_pair_resolvent (φ ω : ℝ)
    (h1 : Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * (ω : ℂ)) ≠ 0)
    (h2 : Complex.exp (-Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * (ω : ℂ)) ≠ 0)
    (hden : Real.sin (φ / 2) ^ 2 - Real.sin (ω / 2) ^ 2 ≠ 0) :
    Complex.exp (Complex.I * (φ : ℂ)) /
        (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * (ω : ℂ))) +
      Complex.exp (-Complex.I * (φ : ℂ)) /
        (Complex.exp (-Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * (ω : ℂ))) =
      1 - Complex.I * (((Real.sin (ω / 2) * Real.cos (ω / 2)) /
        (Real.sin (φ / 2) ^ 2 - Real.sin (ω / 2) ^ 2) : ℝ) : ℂ) := by
  have hexp_pos : Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ)) =
      ((2 * (1 - 2 * Real.sin (φ / 2) ^ 2) : ℝ) : ℂ) := by
    have hcos := Real.cos_two_mul' (φ / 2)
    have hsc := Real.sin_sq_add_cos_sq (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at hcos
    rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
      show -Complex.I * (φ : ℂ) = (-(φ : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hc : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by linarith
    rw [hc]; push_cast; ring
  have hprod_exp : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hω_cos : Real.cos ω = 1 - 2 * Real.sin (ω / 2) ^ 2 := by
    have hcos := Real.cos_two_mul' (ω / 2)
    have hsc := Real.sin_sq_add_cos_sq (ω / 2)
    rw [show 2 * (ω / 2) = ω by ring] at hcos
    linarith
  have hω_sin : Real.sin ω = 2 * Real.sin (ω / 2) * Real.cos (ω / 2) := by
    simpa [show 2 * (ω / 2) = ω by ring] using Real.sin_two_mul (ω / 2)
  have hdenC : ((Real.sin (φ / 2) ^ 2 - Real.sin (ω / 2) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden
  rw [div_add_div _ _ h1 h2]
  have hnum_id : Complex.exp (Complex.I * (φ : ℂ)) *
        (Complex.exp (-Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * (ω : ℂ))) +
      (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * (ω : ℂ))) *
        Complex.exp (-Complex.I * (φ : ℂ)) =
      2 - Complex.exp (Complex.I * (ω : ℂ)) *
        (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ))) := by
    linear_combination 2 * hprod_exp
  have hden_id : (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * (ω : ℂ))) *
      (Complex.exp (-Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * (ω : ℂ))) =
      1 + Complex.exp (Complex.I * (ω : ℂ)) ^ 2 -
        Complex.exp (Complex.I * (ω : ℂ)) *
          (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ))) := by
    linear_combination hprod_exp
  have hden_ne : 1 + Complex.exp (Complex.I * (ω : ℂ)) ^ 2 -
      Complex.exp (Complex.I * (ω : ℂ)) *
        ((2 * (1 - 2 * Real.sin (φ / 2) ^ 2) : ℝ) : ℂ) ≠ 0 := by
    rw [← hexp_pos, ← hden_id]; exact mul_ne_zero h1 h2
  rw [hnum_id, hden_id, hexp_pos]
  have he_inv : Complex.exp (-Complex.I * (ω : ℂ)) * Complex.exp (Complex.I * (ω : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have he_neg : Complex.exp (-Complex.I * (ω : ℂ)) =
      ((1 - 2 * Real.sin (ω / 2) ^ 2 : ℝ) : ℂ) -
        ((2 * Real.sin (ω / 2) * Real.cos (ω / 2) : ℝ) : ℂ) * Complex.I := by
    rw [show -Complex.I * (ω : ℂ) = (-(ω : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hω_cos, hω_sin]
    ring
  have he_pos : Complex.exp (Complex.I * (ω : ℂ)) =
      ((1 - 2 * Real.sin (ω / 2) ^ 2 : ℝ) : ℂ) +
        ((2 * Real.sin (ω / 2) * Real.cos (ω / 2) : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hω_cos, hω_sin]
  have he_ne : Complex.exp (-Complex.I * (ω : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [div_eq_iff hden_ne]
  apply mul_left_cancel₀ he_ne
  have hmul_lhs : Complex.exp (-Complex.I * (ω : ℂ)) *
      (2 - Complex.exp (Complex.I * (ω : ℂ)) *
        ((2 * (1 - 2 * Real.sin (φ / 2) ^ 2) : ℝ) : ℂ)) =
      ((4 * (Real.sin (φ / 2) ^ 2 - Real.sin (ω / 2) ^ 2) : ℝ) : ℂ) -
        Complex.I * ((4 * Real.sin (ω / 2) * Real.cos (ω / 2) : ℝ) : ℂ) := by
    have h1' : Complex.exp (-Complex.I * (ω : ℂ)) *
        (2 - Complex.exp (Complex.I * (ω : ℂ)) *
          ((2 * (1 - 2 * Real.sin (φ / 2) ^ 2) : ℝ) : ℂ)) =
        2 * Complex.exp (-Complex.I * (ω : ℂ)) -
          ((2 * (1 - 2 * Real.sin (φ / 2) ^ 2) : ℝ) : ℂ) := by
      linear_combination -((2 * (1 - 2 * Real.sin (φ / 2) ^ 2) : ℝ) : ℂ) * he_inv
    rw [h1', he_neg]; push_cast; ring
  have hmul_den : Complex.exp (-Complex.I * (ω : ℂ)) *
      (1 + Complex.exp (Complex.I * (ω : ℂ)) ^ 2 -
        Complex.exp (Complex.I * (ω : ℂ)) *
          ((2 * (1 - 2 * Real.sin (φ / 2) ^ 2) : ℝ) : ℂ)) =
      ((4 * (Real.sin (φ / 2) ^ 2 - Real.sin (ω / 2) ^ 2) : ℝ) : ℂ) := by
    have h1' : Complex.exp (-Complex.I * (ω : ℂ)) *
        (1 + Complex.exp (Complex.I * (ω : ℂ)) ^ 2 -
          Complex.exp (Complex.I * (ω : ℂ)) *
            ((2 * (1 - 2 * Real.sin (φ / 2) ^ 2) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (ω : ℂ)) + Complex.exp (Complex.I * (ω : ℂ)) -
          ((2 * (1 - 2 * Real.sin (φ / 2) ^ 2) : ℝ) : ℂ) := by
      linear_combination
        (Complex.exp (Complex.I * (ω : ℂ)) - ((2 * (1 - 2 * Real.sin (φ / 2) ^ 2) : ℝ) : ℂ)) *
          he_inv
    rw [h1', he_neg, he_pos]; push_cast; ring
  rw [hmul_lhs, mul_left_comm, hmul_den, Complex.ofReal_div]
  field_simp [hdenC]
  push_cast
  ring

private theorem complex_zero_resolvent (ω : ℝ) (hsin : 0 < Real.sin (ω / 2))
    (h1_ne : (1 : ℂ) - Complex.exp (Complex.I * (ω : ℂ)) ≠ 0) :
    (1 : ℂ) / (1 - Complex.exp (Complex.I * (ω : ℂ))) =
      (1 / 2 : ℂ) + Complex.I * (((Real.cos (ω / 2) / (2 * Real.sin (ω / 2))) : ℝ) : ℂ) := by
  rw [div_eq_iff h1_ne]
  set s : ℂ := (Real.sin (ω / 2) : ℂ)
  set c : ℂ := (Real.cos (ω / 2) : ℂ)
  have hω_exp : Complex.exp (Complex.I * (ω : ℂ)) = (1 - 2 * s ^ 2) + (2 * s * c) * Complex.I := by
    have hc := Real.cos_two_mul' (ω / 2)
    have hs := Real.sin_two_mul (ω / 2)
    have hsc := Real.sin_sq_add_cos_sq (ω / 2)
    rw [show 2 * (ω / 2) = ω by ring] at hc hs
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hs]
    have : Real.cos ω = 1 - 2 * Real.sin (ω / 2) ^ 2 := by linarith
    rw [this]
    simp only [s, c, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [hω_exp]
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
  have hsc : s ^ 2 + c ^ 2 = 1 := by
    simp only [s, c]
    exact_mod_cast Real.sin_sq_add_cos_sq (ω / 2)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hcast : (((Real.cos (ω / 2) / (2 * Real.sin (ω / 2))) : ℝ) : ℂ) = c / (2 * s) := by
    simp [s, c]
  rw [hcast]
  field_simp [hs_ne]
  linear_combination -(2 * s) * hsc + (2 * s * c ^ 2) * hI2

private theorem one_sub_exp_factor (ω : ℝ) :
    (1 : ℂ) - Complex.exp (Complex.I * (ω : ℂ)) =
      Complex.exp (Complex.I * ((ω / 2 : ℝ) : ℂ)) *
        (-2 * Complex.I * (Real.sin (ω / 2) : ℂ)) ∧
    (1 : ℂ) - Complex.exp (-Complex.I * (ω : ℂ)) =
      Complex.exp (-Complex.I * ((ω / 2 : ℝ) : ℂ)) *
        (2 * Complex.I * (Real.sin (ω / 2) : ℂ)) := by
  have hpos : (1 : ℂ) - Complex.exp (Complex.I * (ω : ℂ)) =
      Complex.exp (Complex.I * ((ω / 2 : ℝ) : ℂ)) *
        (-2 * Complex.I * (Real.sin (ω / 2) : ℂ)) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h1 : Complex.I * ((ω / 2 : ℝ) : ℂ) + ((ω / 2 : ℝ) : ℂ) * Complex.I =
        Complex.I * (ω : ℂ) := by push_cast; ring
    have h2 : Complex.I * ((ω / 2 : ℝ) : ℂ) + (-(((ω / 2 : ℝ) : ℂ) * Complex.I)) = 0 := by
      push_cast; ring
    have hneg : -((ω / 2 : ℝ) : ℂ) * Complex.I = -(((ω / 2 : ℝ) : ℂ) * Complex.I) := neg_mul _ _
    have h3 : (-2 * Complex.I) *
        ((Complex.exp (-(((ω / 2 : ℝ) : ℂ) * Complex.I)) -
          Complex.exp (((ω / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) =
        Complex.exp (-(((ω / 2 : ℝ) : ℂ) * Complex.I)) -
          Complex.exp (((ω / 2 : ℝ) : ℂ) * Complex.I) := by
      linear_combination -(Complex.exp (-(((ω / 2 : ℝ) : ℂ) * Complex.I)) -
        Complex.exp (((ω / 2 : ℝ) : ℂ) * Complex.I)) * hI2
    rw [hneg, h3, mul_sub, ← Complex.exp_add, ← Complex.exp_add, h1, h2, Complex.exp_zero]
  refine ⟨hpos, ?_⟩
  have hconj := congrArg (starRingEnd ℂ) hpos
  simp only [map_sub, map_one, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_conj] at hconj
  convert hconj using 1; ring

private theorem continuousOn_sum_fin {d : ℕ} {f : Fin d → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ j : Fin d, ContinuousOn (f j) t) :
    ContinuousOn (fun x ↦ ∑ j : Fin d, f j x) t := by
  have h : ∀ s : Finset (Fin d), ContinuousOn (fun x ↦ ∑ j ∈ s, f j x) t := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) t)
    | insert a s ha ih =>
      have : (fun x ↦ ∑ j ∈ insert a s, f j x) = fun x ↦ f a x + ∑ j ∈ s, f j x := by
        funext x; exact Finset.sum_insert ha
      rw [this]
      exact (hf a).add ih
  exact h univ

private theorem secular_root_exists {d : ℕ} (φ : Fin d → ℝ) (ε : ℝ) (c : Fin d → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hgap : ∀ j : Fin d, γ ≤ Real.sin (φ j / 2) ^ 2)
    (hε0 : 0 < ε) (hε_small : ε ^ 2 ≤ γ / 2)
    (hunit : ε ^ 2 + 2 * ∑ j : Fin d, c j ^ 2 = 1) :
    ∃ sStar ∈ Set.Icc (γ * ε ^ 2) (ε ^ 2),
      ε ^ 2 / sStar = ∑ j : Fin d, (2 * c j ^ 2) / (Real.sin (φ j / 2) ^ 2 - sStar) := by
  set a : Fin d → ℝ := fun j ↦ Real.sin (φ j / 2) ^ 2
  have ha_ge : ∀ j, γ ≤ a j := hgap
  have ha_le : ∀ j, a j ≤ 1 := fun j ↦ Real.sin_sq_le_one _
  let F : ℝ → ℝ := fun s ↦ ε ^ 2 / s - ∑ j : Fin d, (2 * c j ^ 2) / (a j - s)
  have hlo_pos : 0 < γ * ε ^ 2 := by positivity
  have hlo_le_hi : γ * ε ^ 2 ≤ ε ^ 2 := by nlinarith
  have hsub_pos : ∀ s ∈ Set.Icc (γ * ε ^ 2) (ε ^ 2), ∀ j, 0 < a j - s := by
    intro s hs j; linarith [ha_ge j, hs.2, hε_small]
  have hcont : ContinuousOn F (Set.Icc (γ * ε ^ 2) (ε ^ 2)) := by
    refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_const.div continuousOn_id (fun s hs ↦ by linarith [hs.1, hlo_pos])
    · refine continuousOn_sum_fin fun j ↦ ?_
      exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        (fun s hs ↦ (hsub_pos s hs j).ne')
  have hF_lo : 0 ≤ F (γ * ε ^ 2) := by
    simp only [F]
    have h1 : ε ^ 2 / (γ * ε ^ 2) = 1 / γ := by field_simp [hε0.ne', hγ.ne']
    rw [h1]
    have hsum_le : ∑ j : Fin d, (2 * c j ^ 2) / (a j - γ * ε ^ 2) ≤
        (1 - ε ^ 2) / (γ - γ * ε ^ 2) := by
      have hterm : ∀ j ∈ (univ : Finset (Fin d)),
          (2 * c j ^ 2) / (a j - γ * ε ^ 2) ≤ (2 * c j ^ 2) / (γ - γ * ε ^ 2) := by
        intro j _
        have hpos : 0 < γ - γ * ε ^ 2 := by nlinarith
        exact div_le_div_of_nonneg_left (by positivity) hpos (by linarith [ha_ge j])
      calc
        _ ≤ ∑ j : Fin d, (2 * c j ^ 2) / (γ - γ * ε ^ 2) := Finset.sum_le_sum hterm
        _ = (2 * ∑ j : Fin d, c j ^ 2) / (γ - γ * ε ^ 2) := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
        _ = (1 - ε ^ 2) / (γ - γ * ε ^ 2) := by congr 1; linarith
    have heq : (1 - ε ^ 2) / (γ - γ * ε ^ 2) = 1 / γ := by
      have h1e : 1 - ε ^ 2 ≠ 0 := by nlinarith
      field_simp [hγ.ne', h1e]
    linarith
  have hF_hi : F (ε ^ 2) ≤ 0 := by
    simp only [F]
    have h1 : ε ^ 2 / ε ^ 2 = 1 := div_self (by positivity)
    rw [h1]
    have hsum_ge : 1 ≤ ∑ j : Fin d, (2 * c j ^ 2) / (a j - ε ^ 2) := by
      have hterm : ∀ j ∈ (univ : Finset (Fin d)),
          (2 * c j ^ 2) / (1 - ε ^ 2) ≤ (2 * c j ^ 2) / (a j - ε ^ 2) := by
        intro j _
        have hpos : 0 < a j - ε ^ 2 := by linarith [ha_ge j, hε_small]
        exact div_le_div_of_nonneg_left (by positivity) hpos (by linarith [ha_le j])
      calc
        1 = (1 - ε ^ 2) / (1 - ε ^ 2) := (div_self (by nlinarith)).symm
        _ = (2 * ∑ j : Fin d, c j ^ 2) / (1 - ε ^ 2) := by congr 1; linarith
        _ = ∑ j : Fin d, (2 * c j ^ 2) / (1 - ε ^ 2) := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum hterm
    linarith
  obtain ⟨sStar, hs_mem, hFs⟩ := intermediate_value_Icc' hlo_le_hi hcont ⟨hF_hi, hF_lo⟩
  exact ⟨sStar, hs_mem, sub_eq_zero.mp hFs⟩

private noncomputable def resolventVecP {d : ℕ} (φ : Fin d → ℝ) (ε : ℝ) (c : Fin d → ℝ) (ω : ℝ) :
    EuclideanSpace ℂ (PairedIdx d) :=
  WithLp.toLp 2 fun x ↦
    match x with
    | none => (ε : ℂ) / (1 - Complex.exp (Complex.I * (ω : ℂ)))
    | some (j, true) => (c j : ℂ) * Complex.exp (Complex.I * (φ j : ℂ)) /
        (Complex.exp (Complex.I * (φ j : ℂ)) - Complex.exp (Complex.I * (ω : ℂ)))
    | some (j, false) => (c j : ℂ) * Complex.exp (-Complex.I * (φ j : ℂ)) /
        (Complex.exp (-Complex.I * (φ j : ℂ)) - Complex.exp (Complex.I * (ω : ℂ)))

private noncomputable def resolventVecM {d : ℕ} (φ : Fin d → ℝ) (ε : ℝ) (c : Fin d → ℝ) (ω : ℝ) :
    EuclideanSpace ℂ (PairedIdx d) :=
  WithLp.toLp 2 fun x ↦
    match x with
    | none => (ε : ℂ) / (1 - Complex.exp (-Complex.I * (ω : ℂ)))
    | some (j, true) => (c j : ℂ) * Complex.exp (Complex.I * (φ j : ℂ)) /
        (Complex.exp (Complex.I * (φ j : ℂ)) - Complex.exp (-Complex.I * (ω : ℂ)))
    | some (j, false) => (c j : ℂ) * Complex.exp (-Complex.I * (φ j : ℂ)) /
        (Complex.exp (-Complex.I * (φ j : ℂ)) - Complex.exp (-Complex.I * (ω : ℂ)))

private theorem resolventVecM_eq_star_swap {d : ℕ} (φ : Fin d → ℝ) (ε : ℝ) (c : Fin d → ℝ) (ω : ℝ)
    (x : PairedIdx d) :
    (resolventVecM φ ε c ω).ofLp x =
      star ((resolventVecP φ ε c ω).ofLp
        (match x with | none => none | some (j, b) => some (j, !b))) := by
  rcases x with _ | ⟨j, b⟩
  · simp only [resolventVecM, resolventVecP, RCLike.star_def, map_div₀, Complex.conj_ofReal,
      map_sub, map_one, ← Complex.exp_conj, map_mul, Complex.conj_I, neg_mul]
  · cases b <;>
    · simp only [resolventVecM, resolventVecP, Bool.not_false, Bool.not_true, RCLike.star_def,
        map_div₀, map_mul, Complex.conj_ofReal, map_sub, ← Complex.exp_conj, map_neg,
        Complex.conj_I, neg_neg, neg_mul]

private theorem resolvent_eig_properties {d : ℕ} (φ : Fin d → ℝ) (ε : ℝ) (c : Fin d → ℝ)
    {γ sStar ω : ℝ} (hγ : 0 < γ) (hgap : ∀ j : Fin d, γ ≤ Real.sin (φ j / 2) ^ 2)
    (hε_small : ε ^ 2 ≤ γ / 2) (hunit : ε ^ 2 + 2 * ∑ j : Fin d, c j ^ 2 = 1)
    (hs_pos : 0 < sStar) (hs_hi : sStar ≤ ε ^ 2)
    (hsec : ε ^ 2 / sStar = ∑ j : Fin d, (2 * c j ^ 2) / (Real.sin (φ j / 2) ^ 2 - sStar))
    (hsin_half : Real.sin (ω / 2) = Real.sqrt sStar) :
    let g := symmMarkedVec ε c
    let hg : ‖g‖ = 1 := norm_symmMarkedVec ε c hunit
    let G := (rankOneReflect g hg).trans (diagPhaseUnitary φ)
    let wP := resolventVecP φ ε c ω
    let wM := resolventVecM φ ε c ω
    let A := ε ^ 2 / (4 * sStar)
    @inner ℂ _ _ g wP = (1 / 2 : ℂ) ∧
    @inner ℂ _ _ g wM = (1 / 2 : ℂ) ∧
    G wP = Complex.exp (Complex.I * (ω : ℂ)) • wP ∧
    G wM = Complex.exp (-Complex.I * (ω : ℂ)) • wM ∧
    ‖wM‖ = ‖wP‖ ∧
    2 * A ≤ ‖wP‖ ^ 2 ∧
    ‖wP‖ ^ 2 ≤ 2 * A * (1 + 2 * ε ^ 2 / γ) ∧
    ‖wP.ofLp none‖ ^ 2 = A := by
  intro g hg G wP wM A
  have hsin_sq : Real.sin (ω / 2) ^ 2 = sStar := by rw [hsin_half, Real.sq_sqrt hs_pos.le]
  have hsin_half_pos : 0 < Real.sin (ω / 2) := by rw [hsin_half]; exact Real.sqrt_pos.mpr hs_pos
  have hsub_pos : ∀ j : Fin d, 0 < Real.sin (φ j / 2) ^ 2 - sStar := fun j ↦ by
    linarith [hgap j, hs_hi, hε_small]
  have h1_ne : (1 : ℂ) - Complex.exp (Complex.I * (ω : ℂ)) ≠ 0 := by
    intro h
    have hn := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) h
    rw [norm_zero, zero_pow two_ne_zero,
      show (1 : ℂ) = Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) by simp,
      complex_norm_sq_exp_sub] at hn
    have h' : Real.sin ((0 - ω) / 2) ^ 2 = 0 := by linarith
    have hs0 : Real.sin (ω / 2) = 0 := by
      have := sq_eq_zero_iff.mp h'
      rwa [show (0 - ω) / 2 = -(ω / 2) by ring, Real.sin_neg, neg_eq_zero] at this
    exact hsin_half_pos.ne' hs0
  have hsin_diff_ne : ∀ j : Fin d, Real.sin ((φ j - ω) / 2) ≠ 0 ∧
      Real.sin ((φ j + ω) / 2) ≠ 0 := by
    intro j
    have hprod : Real.sin ((φ j - ω) / 2) * Real.sin ((φ j + ω) / 2) =
        Real.sin (φ j / 2) ^ 2 - sStar := by
      rw [show (φ j - ω) / 2 = φ j / 2 - ω / 2 by ring,
        show (φ j + ω) / 2 = φ j / 2 + ω / 2 by ring,
        Real.sin_sub, Real.sin_add, ← hsin_sq]
      nlinarith [Real.sin_sq_add_cos_sq (φ j / 2), Real.sin_sq_add_cos_sq (ω / 2)]
    exact mul_ne_zero_iff.mp (by linarith [hsub_pos j])
  have hjp_ne : ∀ j : Fin d,
      Complex.exp (Complex.I * (φ j : ℂ)) - Complex.exp (Complex.I * (ω : ℂ)) ≠ 0 := by
    intro j h
    have hn := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) h
    rw [norm_zero, zero_pow two_ne_zero, complex_norm_sq_exp_sub] at hn
    exact (hsin_diff_ne j).1 (sq_eq_zero_iff.mp (by linarith))
  have hjm_ne : ∀ j : Fin d,
      Complex.exp (-Complex.I * (φ j : ℂ)) - Complex.exp (Complex.I * (ω : ℂ)) ≠ 0 := by
    intro j h
    have hn := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) h
    rw [norm_zero, zero_pow two_ne_zero,
      show -Complex.I * (φ j : ℂ) = Complex.I * ((-(φ j) : ℝ) : ℂ) by
        rw [Complex.ofReal_neg]; ring,
      complex_norm_sq_exp_sub] at hn
    have hs0 := sq_eq_zero_iff.mp (by linarith : Real.sin ((-(φ j) - ω) / 2) ^ 2 = 0)
    rw [show (-(φ j) - ω) / 2 = -((φ j + ω) / 2) by ring, Real.sin_neg, neg_eq_zero] at hs0
    exact (hsin_diff_ne j).2 hs0
  have hgwP : @inner ℂ _ _ g wP = (1 / 2 : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Fintype.sum_option,
      Fintype.sum_prod_type, Fintype.sum_bool, g, symmMarkedVec, wP, resolventVecP,
      Complex.conj_ofReal]
    have hpair : ∀ j : Fin d,
        (c j : ℂ) * Complex.exp (Complex.I * (φ j : ℂ)) /
            (Complex.exp (Complex.I * (φ j : ℂ)) - Complex.exp (Complex.I * (ω : ℂ))) * (c j : ℂ) +
        (c j : ℂ) * Complex.exp (-Complex.I * (φ j : ℂ)) /
            (Complex.exp (-Complex.I * (φ j : ℂ)) - Complex.exp (Complex.I * (ω : ℂ))) *
              (c j : ℂ) =
        (c j : ℂ) ^ 2 * (1 - Complex.I * (((Real.sin (ω / 2) * Real.cos (ω / 2)) /
          (Real.sin (φ j / 2) ^ 2 - sStar) : ℝ) : ℂ)) := by
      intro j
      have hres := complex_pair_resolvent (φ j) ω (hjp_ne j) (hjm_ne j)
        (by simpa [hsin_sq] using (hsub_pos j).ne')
      rw [hsin_sq] at hres
      linear_combination (c j : ℂ) ^ 2 * hres
    simp_rw [hpair, mul_sub, Finset.sum_sub_distrib]
    have hnone : (ε : ℂ) / (1 - Complex.exp (Complex.I * (ω : ℂ))) * (ε : ℂ) =
        (ε : ℂ) ^ 2 * ((1 / 2 : ℂ) +
          Complex.I * (((Real.cos (ω / 2) / (2 * Real.sin (ω / 2))) : ℝ) : ℂ)) := by
      linear_combination (ε : ℂ) ^ 2 * complex_zero_resolvent ω hsin_half_pos h1_ne
    rw [hnone]
    have hre : (ε : ℂ) ^ 2 * (1 / 2 : ℂ) + ∑ j : Fin d, (c j : ℂ) ^ 2 * 1 = (1 / 2 : ℂ) := by
      have hu : (ε : ℂ) ^ 2 + 2 * ∑ j : Fin d, (c j : ℂ) ^ 2 = 1 := by exact_mod_cast hunit
      simp only [mul_one]; linear_combination (1 / 2 : ℂ) * hu
    have him : (ε : ℂ) ^ 2 * (((Real.cos (ω / 2) / (2 * Real.sin (ω / 2))) : ℝ) : ℂ) -
        ∑ j : Fin d, (c j : ℂ) ^ 2 *
          (((Real.sin (ω / 2) * Real.cos (ω / 2)) / (Real.sin (φ j / 2) ^ 2 - sStar) : ℝ) : ℂ) =
        0 := by
      have hreal : ε ^ 2 * (Real.cos (ω / 2) / (2 * Real.sin (ω / 2))) -
          ∑ j : Fin d, c j ^ 2 *
            ((Real.sin (ω / 2) * Real.cos (ω / 2)) / (Real.sin (φ j / 2) ^ 2 - sStar)) = 0 := by
        have hfactor : ∑ j : Fin d, c j ^ 2 *
            ((Real.sin (ω / 2) * Real.cos (ω / 2)) / (Real.sin (φ j / 2) ^ 2 - sStar)) =
            (Real.sin (ω / 2) * Real.cos (ω / 2) / 2) *
              ∑ j : Fin d, (2 * c j ^ 2) / (Real.sin (φ j / 2) ^ 2 - sStar) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hfactor, ← hsec, ← hsin_sq]
        field_simp [hsin_half_pos.ne']
        ring
      have hC : ((ε ^ 2 * (Real.cos (ω / 2) / (2 * Real.sin (ω / 2))) -
          ∑ j : Fin d, c j ^ 2 *
            ((Real.sin (ω / 2) * Real.cos (ω / 2)) / (Real.sin (φ j / 2) ^ 2 - sStar)) : ℝ) : ℂ) =
          0 := by exact_mod_cast hreal
      simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum,
        Complex.ofReal_pow] using hC
    have hsum_I : ∑ j : Fin d, (c j : ℂ) ^ 2 *
        (Complex.I * (((Real.sin (ω / 2) * Real.cos (ω / 2)) /
          (Real.sin (φ j / 2) ^ 2 - sStar) : ℝ) : ℂ)) =
        Complex.I * ∑ j : Fin d, (c j : ℂ) ^ 2 *
          (((Real.sin (ω / 2) * Real.cos (ω / 2)) / (Real.sin (φ j / 2) ^ 2 - sStar) : ℝ) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_I]
    linear_combination hre + Complex.I * him
  have hgwM : @inner ℂ _ _ g wM = (1 / 2 : ℂ) := by
    have hconj : @inner ℂ _ _ g wM = star (@inner ℂ _ _ g wP) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Fintype.sum_option,
        Fintype.sum_prod_type, Fintype.sum_bool, resolventVecM_eq_star_swap,
        g, symmMarkedVec, wM, wP, Bool.not_false, Bool.not_true, map_add, map_sum, map_mul,
        Complex.conj_ofReal]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hconj, hgwP]; simp
  have hGwP : G wP = Complex.exp (Complex.I * (ω : ℂ)) • wP := by
    ext x
    change (diagPhaseUnitary φ (rankOneReflect g hg wP)).ofLp x = _
    rw [rankOneReflect_apply, hgwP]
    have h2 : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
    rw [h2, one_smul]
    rcases x with _ | ⟨j, b⟩
    · simp only [diagPhaseUnitary_none, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        wP, resolventVecP, g, symmMarkedVec]
      field_simp [h1_ne]; ring
    · cases b
      · simp only [diagPhaseUnitary_some_false, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          wP, resolventVecP, g, symmMarkedVec]
        have hjm' := hjm_ne j
        rw [neg_mul] at hjm' ⊢
        field_simp [hjm']; ring
      · simp only [diagPhaseUnitary_some_true, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          wP, resolventVecP, g, symmMarkedVec]
        field_simp [hjp_ne j]; ring
  have hGwM : G wM = Complex.exp (-Complex.I * (ω : ℂ)) • wM := by
    have h1M_ne : (1 : ℂ) - Complex.exp (-(Complex.I * (ω : ℂ))) ≠ 0 := by
      have : (1 : ℂ) - Complex.exp (-(Complex.I * (ω : ℂ))) =
          star ((1 : ℂ) - Complex.exp (Complex.I * (ω : ℂ))) := by
        simp [← Complex.exp_conj]
      rw [this]; exact star_ne_zero.mpr h1_ne
    have hjpM_ne : ∀ j, Complex.exp (Complex.I * (φ j : ℂ)) -
        Complex.exp (-(Complex.I * (ω : ℂ))) ≠ 0 := by
      intro j
      have : Complex.exp (Complex.I * (φ j : ℂ)) - Complex.exp (-(Complex.I * (ω : ℂ))) =
          star (Complex.exp (-Complex.I * (φ j : ℂ)) - Complex.exp (Complex.I * (ω : ℂ))) := by
        simp [← Complex.exp_conj]
      rw [this]; exact star_ne_zero.mpr (hjm_ne j)
    have hjmM_ne : ∀ j, Complex.exp (-(Complex.I * (φ j : ℂ))) -
        Complex.exp (-(Complex.I * (ω : ℂ))) ≠ 0 := by
      intro j
      have : Complex.exp (-(Complex.I * (φ j : ℂ))) - Complex.exp (-(Complex.I * (ω : ℂ))) =
          star (Complex.exp (Complex.I * (φ j : ℂ)) - Complex.exp (Complex.I * (ω : ℂ))) := by
        simp [← Complex.exp_conj]
      rw [this]; exact star_ne_zero.mpr (hjp_ne j)
    ext x
    change (diagPhaseUnitary φ (rankOneReflect g hg wM)).ofLp x = _
    rw [rankOneReflect_apply, hgwM]
    have h2 : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
    rw [h2, one_smul]
    rcases x with _ | ⟨j, b⟩
    · simp only [diagPhaseUnitary_none, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        wM, resolventVecM, g, symmMarkedVec, neg_mul]
      field_simp [h1M_ne]; ring
    · cases b
      · simp only [diagPhaseUnitary_some_false, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          wM, resolventVecM, g, symmMarkedVec, neg_mul]
        field_simp [hjmM_ne j]; ring
      · simp only [diagPhaseUnitary_some_true, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          wM, resolventVecM, g, symmMarkedVec, neg_mul]
        field_simp [hjpM_ne j]; ring
  have hnone_sq : ‖wP.ofLp none‖ ^ 2 = A := by
    simp only [wP, resolventVecP, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
    rw [show (1 : ℂ) = Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) by simp, complex_norm_sq_exp_sub]
    simp only [show (0 - ω) / 2 = -(ω / 2) by ring, Real.sin_neg, neg_sq, hsin_sq, A]
  have hnorm_wP_sq : ‖wP‖ ^ 2 =
      2 * A + ∑ j : Fin d,
        c j ^ 2 * sStar * (1 - Real.sin (φ j / 2) ^ 2) / (Real.sin (φ j / 2) ^ 2 - sStar) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    have hpair_sq : ∀ j : Fin d,
        ‖wP.ofLp (some (j, true))‖ ^ 2 + ‖wP.ofLp (some (j, false))‖ ^ 2 =
          c j ^ 2 / (2 * (Real.sin (φ j / 2) ^ 2 - sStar)) +
          c j ^ 2 * sStar * (1 - Real.sin (φ j / 2) ^ 2) /
            (Real.sin (φ j / 2) ^ 2 - sStar) ^ 2 := by
      intro j
      simp only [wP, resolventVecP, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        div_pow, mul_pow, sq_abs]
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one,
        show -Complex.I * (φ j : ℂ) = ((-(φ j) : ℝ) : ℂ) * Complex.I by
          rw [Complex.ofReal_neg]; ring,
        Complex.norm_exp_ofReal_mul_I, one_pow, mul_one,
        show (φ j : ℂ) * Complex.I = Complex.I * (φ j : ℂ) by ring,
        show ((-(φ j) : ℝ) : ℂ) * Complex.I = Complex.I * ((-(φ j) : ℝ) : ℂ) by ring,
        complex_norm_sq_exp_sub, complex_norm_sq_exp_sub]
      rw [show (-(φ j) - ω) / 2 = -((φ j + ω) / 2) by ring, Real.sin_neg, neg_sq]
      rw [div_eq_mul_inv (c j ^ 2), div_eq_mul_inv (c j ^ 2), ← mul_add,
        sum_inv_sin_sq_pair (φ j) ω (hsin_diff_ne j).1 (hsin_diff_ne j).2, hsin_sq]
      have hden : Real.sin (φ j / 2) ^ 2 - sStar ≠ 0 := (hsub_pos j).ne'
      field_simp [hden]
      ring
    rw [hnone_sq]
    simp_rw [hpair_sq, Finset.sum_add_distrib]
    have hsumA : ∑ j : Fin d, c j ^ 2 / (2 * (Real.sin (φ j / 2) ^ 2 - sStar)) = A := by
      have : ∑ j : Fin d, c j ^ 2 / (2 * (Real.sin (φ j / 2) ^ 2 - sStar)) =
          (1 / 4) * ∑ j : Fin d, (2 * c j ^ 2) / (Real.sin (φ j / 2) ^ 2 - sStar) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by
          rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
      rw [this, ← hsec]; simp only [A]; ring
    linarith
  have hnorm_wM_eq : ‖wM‖ = ‖wP‖ := by
    have hsq : ‖wM‖ ^ 2 = ‖wP‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_option, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      simp only [wM, wP, resolventVecM_eq_star_swap, norm_star, Bool.not_false, Bool.not_true]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hwP_ge : 2 * A ≤ ‖wP‖ ^ 2 := by
    rw [hnorm_wP_sq]
    have hnn : 0 ≤ ∑ j : Fin d, c j ^ 2 * sStar * (1 - Real.sin (φ j / 2) ^ 2) /
        (Real.sin (φ j / 2) ^ 2 - sStar) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦
        div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hs_pos.le)
          (by linarith [Real.sin_sq_le_one (φ j / 2)])) (sq_nonneg _)
    linarith
  have hwP_le : ‖wP‖ ^ 2 ≤ 2 * A * (1 + 2 * ε ^ 2 / γ) := by
    rw [hnorm_wP_sq]
    have hterm : ∀ j ∈ (univ : Finset (Fin d)),
        c j ^ 2 * sStar * (1 - Real.sin (φ j / 2) ^ 2) / (Real.sin (φ j / 2) ^ 2 - sStar) ^ 2 ≤
          (4 * ε ^ 2 / γ) * (c j ^ 2 / (2 * (Real.sin (φ j / 2) ^ 2 - sStar))) := by
      intro j _
      have hden : 0 < Real.sin (φ j / 2) ^ 2 - sStar := hsub_pos j
      have hden_ge : γ / 2 ≤ Real.sin (φ j / 2) ^ 2 - sStar := by
        linarith [hgap j, hs_hi, hε_small]
      have h1a : 1 - Real.sin (φ j / 2) ^ 2 ≤ 1 := by linarith [sq_nonneg (Real.sin (φ j / 2))]
      have hfrac : sStar * (1 - Real.sin (φ j / 2) ^ 2) / (Real.sin (φ j / 2) ^ 2 - sStar) ≤
          2 * ε ^ 2 / γ := by
        rw [div_le_div_iff₀ hden hγ]
        calc
          sStar * (1 - Real.sin (φ j / 2) ^ 2) * γ
            ≤ sStar * 1 * γ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1a hs_pos.le) hγ.le
          _ ≤ ε ^ 2 * γ := by nlinarith
          _ = 2 * ε ^ 2 * (γ / 2) := by ring
          _ ≤ 2 * ε ^ 2 * (Real.sin (φ j / 2) ^ 2 - sStar) :=
              mul_le_mul_of_nonneg_left hden_ge (by positivity)
      calc
        c j ^ 2 * sStar * (1 - Real.sin (φ j / 2) ^ 2) / (Real.sin (φ j / 2) ^ 2 - sStar) ^ 2
          = (c j ^ 2 / (Real.sin (φ j / 2) ^ 2 - sStar)) *
              (sStar * (1 - Real.sin (φ j / 2) ^ 2) / (Real.sin (φ j / 2) ^ 2 - sStar)) := by
            rw [div_mul_div_comm, sq]; ring
        _ ≤ (c j ^ 2 / (Real.sin (φ j / 2) ^ 2 - sStar)) * (2 * ε ^ 2 / γ) :=
            mul_le_mul_of_nonneg_left hfrac (div_nonneg (sq_nonneg _) hden.le)
        _ = (4 * ε ^ 2 / γ) * (c j ^ 2 / (2 * (Real.sin (φ j / 2) ^ 2 - sStar))) := by
            rw [div_eq_mul_inv (c j ^ 2), div_eq_mul_inv (c j ^ 2), mul_inv]; ring
    have hsumA : ∑ j : Fin d, c j ^ 2 / (2 * (Real.sin (φ j / 2) ^ 2 - sStar)) = A := by
      have : ∑ j : Fin d, c j ^ 2 / (2 * (Real.sin (φ j / 2) ^ 2 - sStar)) =
          (1 / 4) * ∑ j : Fin d, (2 * c j ^ 2) / (Real.sin (φ j / 2) ^ 2 - sStar) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by
          rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
      rw [this, ← hsec]; simp only [A]; ring
    have hbound : ∑ j : Fin d, c j ^ 2 * sStar * (1 - Real.sin (φ j / 2) ^ 2) /
        (Real.sin (φ j / 2) ^ 2 - sStar) ^ 2 ≤ (4 * ε ^ 2 / γ) * A := by
      calc
        _ ≤ ∑ j : Fin d, (4 * ε ^ 2 / γ) *
              (c j ^ 2 / (2 * (Real.sin (φ j / 2) ^ 2 - sStar))) := Finset.sum_le_sum hterm
        _ = (4 * ε ^ 2 / γ) * A := by rw [← Finset.mul_sum, hsumA]
    have hfac : 2 * A * (1 + 2 * ε ^ 2 / γ) = 2 * A + (4 * ε ^ 2 / γ) * A := by ring
    linarith
  exact ⟨hgwP, hgwM, hGwP, hGwM, hnorm_wM_eq, hwP_ge, hwP_le, hnone_sq⟩

private theorem main_signal_formula (ε ω nw : ℝ) (k : ℕ) (hsin : 0 < Real.sin (ω / 2))
    (hnw : 0 < nw) :
    Complex.exp (Complex.I * ((k : ℝ) * ω : ℂ)) *
        (((nw⁻¹ : ℝ) : ℂ) * ((ε : ℂ) / (1 - Complex.exp (-Complex.I * (ω : ℂ))))) *
        ((2 * nw : ℝ)⁻¹ : ℂ) +
      Complex.exp (-Complex.I * ((k : ℝ) * ω : ℂ)) *
        (((nw⁻¹ : ℝ) : ℂ) * ((ε : ℂ) / (1 - Complex.exp (Complex.I * (ω : ℂ))))) *
        ((2 * nw : ℝ)⁻¹ : ℂ) =
      (((ε / (2 * Real.sin (ω / 2) * nw ^ 2)) * Real.sin (((k : ℝ) + 1 / 2) * ω) : ℝ) : ℂ) := by
  obtain ⟨h1_sub_pos, h1_sub_neg⟩ := one_sub_exp_factor ω
  rw [h1_sub_pos, h1_sub_neg]
  have hshC : (Real.sin (ω / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
  have hwC : (nw : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnw.ne'
  have he1 : Complex.exp (Complex.I * ((k : ℝ) * ω : ℂ)) /
      Complex.exp (-Complex.I * ((ω / 2 : ℝ) : ℂ)) =
      Complex.exp ((((k : ℝ) + 1 / 2) * ω : ℝ) * Complex.I) := by
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  have he2 : Complex.exp (-Complex.I * ((k : ℝ) * ω : ℂ)) /
      Complex.exp (Complex.I * ((ω / 2 : ℝ) : ℂ)) =
      Complex.exp (-((((k : ℝ) + 1 / 2) * ω : ℝ) * Complex.I)) := by
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  have hsin_eq : Complex.exp ((((k : ℝ) + 1 / 2) * ω : ℝ) * Complex.I) -
      Complex.exp (-((((k : ℝ) + 1 / 2) * ω : ℝ) * Complex.I)) =
      2 * Complex.I * (Real.sin (((k : ℝ) + 1 / 2) * ω) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hneg : -((((k : ℝ) + 1 / 2) * ω : ℝ) : ℂ) * Complex.I =
        -((((k : ℝ) + 1 / 2) * ω : ℝ) * Complex.I) := neg_mul _ _
    rw [hneg]
    linear_combination -(Complex.exp (-((((k : ℝ) + 1 / 2) * ω : ℝ) * Complex.I)) -
      Complex.exp ((((k : ℝ) + 1 / 2) * ω : ℝ) * Complex.I)) * hI2
  have hleft :
      Complex.exp (Complex.I * ((k : ℝ) * ω : ℂ)) *
        (((nw⁻¹ : ℝ) : ℂ) * ((ε : ℂ) /
          (Complex.exp (-Complex.I * ((ω / 2 : ℝ) : ℂ)) *
            (2 * Complex.I * (Real.sin (ω / 2) : ℂ))))) *
        ((2 * nw : ℝ)⁻¹ : ℂ) +
      Complex.exp (-Complex.I * ((k : ℝ) * ω : ℂ)) *
        (((nw⁻¹ : ℝ) : ℂ) * ((ε : ℂ) /
          (Complex.exp (Complex.I * ((ω / 2 : ℝ) : ℂ)) *
            (-2 * Complex.I * (Real.sin (ω / 2) : ℂ))))) *
        ((2 * nw : ℝ)⁻¹ : ℂ) =
      ((ε : ℂ) / (4 * Complex.I * (Real.sin (ω / 2) : ℂ) * (nw : ℂ) ^ 2)) *
        (Complex.exp (Complex.I * ((k : ℝ) * ω : ℂ)) /
            Complex.exp (-Complex.I * ((ω / 2 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((k : ℝ) * ω : ℂ)) /
            Complex.exp (Complex.I * ((ω / 2 : ℝ) : ℂ))) := by
    have he_ne1 := Complex.exp_ne_zero (-Complex.I * ((ω / 2 : ℝ) : ℂ))
    have he_ne2 := Complex.exp_ne_zero (Complex.I * ((ω / 2 : ℝ) : ℂ))
    simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hshC, hwC, Complex.I_ne_zero, he_ne1, he_ne2]
    ring
  rw [hleft, he1, he2, hsin_eq]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  field_simp [hshC, hwC, Complex.I_ne_zero]
  ring

private theorem phase_step_lower_bound {γ ε sStar nw : ℝ} (hγ : 0 < γ) (hε0 : 0 < ε)
    (hs_lo : γ * ε ^ 2 ≤ sStar) (hs_hi : sStar ≤ ε ^ 2) (hs_lt1 : sStar < 1)
    (hnw : 0 < nw) (hnw_le : nw ^ 2 ≤ 2 * (ε ^ 2 / (4 * sStar)) * (1 + 2 * ε ^ 2 / γ)) :
    let ω := 2 * Real.arcsin (Real.sqrt sStar)
    let k := ⌊Real.pi / (2 * ω)⌋₊
    Real.sqrt γ * Real.sqrt (1 - ε ^ 2) / (1 + 2 * ε ^ 2 / γ) ≤
      (ε / (2 * Real.sin (ω / 2) * nw ^ 2)) * Real.sin (((k : ℝ) + 1 / 2) * ω) := by
  intro ω k
  have hs_pos : 0 < sStar := lt_of_lt_of_le (by positivity) hs_lo
  have hsin_half : Real.sin (ω / 2) = Real.sqrt sStar := by
    rw [show ω / 2 = Real.arcsin (Real.sqrt sStar) by simp [ω],
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg sStar]) (Real.sqrt_le_one.mpr hs_lt1.le)]
  have hsin_sq : Real.sin (ω / 2) ^ 2 = sStar := by rw [hsin_half, Real.sq_sqrt hs_pos.le]
  have hsin_half_pos : 0 < Real.sin (ω / 2) := by rw [hsin_half]; exact Real.sqrt_pos.mpr hs_pos
  have hω_pos : 0 < ω := by
    have h := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hs_pos)
    simp only [ω]; linarith
  have hsin_lb : Real.sqrt (1 - ε ^ 2) ≤ Real.sin (((k : ℝ) + 1 / 2) * ω) := by
    have hk1 : (k : ℝ) ≤ Real.pi / (2 * ω) := Nat.floor_le (by positivity)
    have hk2 : Real.pi / (2 * ω) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    set y : ℝ := ((k : ℝ) + 1 / 2) * ω
    have hy1 : y ≤ Real.pi / 2 + ω / 2 := by
      have := (le_div_iff₀ (by positivity)).mp hk1
      nlinarith [show y = ((k : ℝ) + 1 / 2) * ω from rfl]
    have hy2 : Real.pi / 2 - ω / 2 < y := by
      have := (div_lt_iff₀ (by positivity)).mp hk2
      nlinarith [show y = ((k : ℝ) + 1 / 2) * ω from rfl]
    have hω_le_pi : ω / 2 ≤ Real.pi / 2 := by
      rw [show ω / 2 = Real.arcsin (Real.sqrt sStar) by simp [ω]]
      exact Real.arcsin_le_pi_div_two _
    have hcos_le : |Real.cos y| ≤ Real.sin (ω / 2) := by
      rw [← Real.sin_pi_div_two_sub]
      refine abs_le.mpr ⟨?_, ?_⟩
      · rw [← Real.sin_neg]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hω_le_pi (by linarith)
    have hsin_nn : 0 ≤ Real.sin y :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hsq_ge : 1 - ε ^ 2 ≤ Real.sin y ^ 2 := by
      have hcs : Real.cos y ^ 2 ≤ sStar := by
        rw [← hsin_sq, ← sq_abs (Real.cos y)]
        exact sq_le_sq' (by linarith [abs_nonneg (Real.cos y), hsin_half_pos]) hcos_le
      nlinarith [Real.sin_sq_add_cos_sq y, hs_hi]
    exact Real.sqrt_le_iff.mpr ⟨hsin_nn, hsq_ge⟩
  have hcoef_lb : Real.sqrt γ / (1 + 2 * ε ^ 2 / γ) ≤ ε / (2 * Real.sin (ω / 2) * nw ^ 2) := by
    calc
      Real.sqrt γ / (1 + 2 * ε ^ 2 / γ)
        ≤ (Real.sqrt sStar / ε) / (1 + 2 * ε ^ 2 / γ) := by
          gcongr
          rw [le_div_iff₀ hε0]
          calc Real.sqrt γ * ε = Real.sqrt (γ * ε ^ 2) := by
                rw [Real.sqrt_mul hγ.le, Real.sqrt_sq hε0.le]
            _ ≤ Real.sqrt sStar := Real.sqrt_le_sqrt hs_lo
      _ = ε / (2 * Real.sin (ω / 2) * (2 * (ε ^ 2 / (4 * sStar)) * (1 + 2 * ε ^ 2 / γ))) := by
          rw [hsin_half]
          have hss : Real.sqrt sStar ^ 2 = sStar := Real.sq_sqrt hs_pos.le
          field_simp [hε0.ne', hs_pos.ne', (Real.sqrt_pos.mpr hs_pos).ne',
            (by positivity : (0 : ℝ) < 1 + 2 * ε ^ 2 / γ).ne']
          nlinarith [hss]
      _ ≤ ε / (2 * Real.sin (ω / 2) * nw ^ 2) := by gcongr
  rw [mul_div_right_comm]
  exact mul_le_mul hcoef_lb hsin_lb (Real.sqrt_nonneg _) (by positivity)

/-- **Spectral Amplitude Amplification for Phase-Gapped Walks**:
Let `U = diagPhaseUnitary φ` have eigenvalue `1` on `none` and `exp (± i φⱼ)` on `some (j, ±)`
with spectral gap `sin²(φⱼ / 2) ≥ γ > 0`. Let `g = symmMarkedVec ε c` be a real symmetric unit
vector with overlap `ε = ⟨ψ₀, g⟩ ∈ (0, 1)` and `ε² ≤ γ / 2`. Then for
`G = U ∘ (I - 2 |g⟩⟨g|)`, there exists an iteration count `k ≤ π / (4 √γ ε)` such that
`|⟨g, G^k ψ₀⟩| ≥ √γ √(1 - ε²) / (1 + 2 ε² / γ) - √(2 ε² / γ)`. -/
theorem spectral_walk_success_lower_bound {d : ℕ} (φ : Fin d → ℝ) (ε : ℝ) (c : Fin d → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hgap : ∀ j : Fin d, γ ≤ Real.sin (φ j / 2) ^ 2)
    (hε0 : 0 < ε) (hε_small : ε ^ 2 ≤ γ / 2)
    (hunit : ε ^ 2 + 2 * ∑ j : Fin d, c j ^ 2 = 1) :
    let g := symmMarkedVec ε c
    let hg : ‖g‖ = 1 := norm_symmMarkedVec ε c hunit
    let G := (rankOneReflect g hg).trans (diagPhaseUnitary φ)
    ∃ k : ℕ, (k : ℝ) ≤ Real.pi / (4 * Real.sqrt γ * ε) ∧
      Real.sqrt γ * Real.sqrt (1 - ε ^ 2) / (1 + 2 * ε ^ 2 / γ) -
          Real.sqrt (2 * ε ^ 2 / γ) ≤
        ‖@inner ℂ _ _ g ((G ^ k) (pairedStartVec d))‖ := by
  intro g hg G
  obtain ⟨sStar, hs_mem, hsec⟩ := secular_root_exists φ ε c hγ hγ1 hgap hε0 hε_small hunit
  have hs_lo : γ * ε ^ 2 ≤ sStar := hs_mem.1
  have hs_hi : sStar ≤ ε ^ 2 := hs_mem.2
  have hs_pos : 0 < sStar := lt_of_lt_of_le (by positivity) hs_lo
  have hs_lt1 : sStar < 1 := by linarith
  set ω : ℝ := 2 * Real.arcsin (Real.sqrt sStar)
  have hsin_half : Real.sin (ω / 2) = Real.sqrt sStar := by
    rw [show ω / 2 = Real.arcsin (Real.sqrt sStar) by simp [ω],
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg sStar]) (Real.sqrt_le_one.mpr hs_lt1.le)]
  have hcos_half_pos : 0 < Real.cos (ω / 2) := by
    rw [show ω / 2 = Real.arcsin (Real.sqrt sStar) by simp [ω], Real.cos_arcsin,
      Real.sq_sqrt hs_pos.le]
    exact Real.sqrt_pos.mpr (by linarith)
  have hsin_half_pos : 0 < Real.sin (ω / 2) := by rw [hsin_half]; exact Real.sqrt_pos.mpr hs_pos
  have hω_pos : 0 < ω := by
    have h := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hs_pos)
    simp only [ω]; linarith
  have hω_ge : 2 * Real.sqrt γ * ε ≤ ω := by
    have h1 : Real.sqrt γ * ε ≤ Real.sqrt sStar := by
      rw [← Real.sqrt_sq hε0.le, ← Real.sqrt_mul hγ.le]
      exact Real.sqrt_le_sqrt hs_lo
    linarith [Real.sin_le (by linarith : (0 : ℝ) ≤ ω / 2)]
  set wP := resolventVecP φ ε c ω
  set wM := resolventVecM φ ε c ω
  set A : ℝ := ε ^ 2 / (4 * sStar)
  have hA_pos : 0 < A := by positivity
  obtain ⟨hgwP, hgwM, hGwP, hGwM, hnorm_wM_eq, hwP_ge, hwP_le, hnone_sq⟩ :=
    resolvent_eig_properties φ ε c hγ hgap hε_small hunit hs_pos hs_hi hsec hsin_half
  have hwP_pos : 0 < ‖wP‖ := by
    have : 0 < ‖wP‖ ^ 2 := by linarith
    nlinarith [norm_nonneg wP]
  let vP : EuclideanSpace ℂ (PairedIdx d) := ((‖wP‖⁻¹ : ℝ) : ℂ) • wP
  let vM : EuclideanSpace ℂ (PairedIdx d) := ((‖wP‖⁻¹ : ℝ) : ℂ) • wM
  have hvP_norm : ‖vP‖ = 1 := by
    change ‖((‖wP‖⁻¹ : ℝ) : ℂ) • wP‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwP_pos),
      inv_mul_cancel₀ hwP_pos.ne']
  have hvM_norm : ‖vM‖ = 1 := by
    change ‖((‖wP‖⁻¹ : ℝ) : ℂ) • wM‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwP_pos),
      hnorm_wM_eq, inv_mul_cancel₀ hwP_pos.ne']
  have hGvP' : G vP = Complex.exp (Complex.I * (ω : ℂ)) • vP := by
    change G (((‖wP‖⁻¹ : ℝ) : ℂ) • wP) =
      Complex.exp (Complex.I * (ω : ℂ)) • (((‖wP‖⁻¹ : ℝ) : ℂ) • wP)
    rw [map_smul, hGwP, smul_comm]
  have hGvM' : G vM = Complex.exp (-Complex.I * (ω : ℂ)) • vM := by
    change G (((‖wP‖⁻¹ : ℝ) : ℂ) • wM) =
      Complex.exp (-Complex.I * (ω : ℂ)) • (((‖wP‖⁻¹ : ℝ) : ℂ) • wM)
    rw [map_smul, hGwM, smul_comm]
  have hlam_ne : Complex.exp (Complex.I * (ω : ℂ)) ≠ Complex.exp (-Complex.I * (ω : ℂ)) := by
    intro heq
    have hd0 : Complex.exp (Complex.I * (ω : ℂ)) - Complex.exp (-Complex.I * (ω : ℂ)) = 0 :=
      sub_eq_zero.mpr heq
    have him0 := congrArg Complex.im hd0
    rw [Complex.sub_im, Complex.zero_im, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im,
      show -Complex.I * (ω : ℂ) = ((-(ω : ℝ) : ℝ) : ℂ) * Complex.I by
        rw [Complex.ofReal_neg]; ring,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him0
    have hsin0 : Real.sin ω = 0 := by linarith
    have hsin2 : Real.sin ω = 2 * Real.sin (ω / 2) * Real.cos (ω / 2) := by
      simpa [show 2 * (ω / 2) = ω by ring] using Real.sin_two_mul (ω / 2)
    nlinarith [hsin_half_pos, hcos_half_pos]
  have hvP_vM : @inner ℂ _ _ vP vM = 0 := by
    have hG_inn : @inner ℂ _ _ (G vP) (G vM) = @inner ℂ _ _ vP vM := G.inner_map_map vP vM
    rw [hGvP', hGvM', inner_smul_left, inner_smul_right] at hG_inn
    have hstar : star (Complex.exp (Complex.I * (ω : ℂ))) *
        Complex.exp (-Complex.I * (ω : ℂ)) ≠ 1 := by
      rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]
      intro h1
      apply hlam_ne
      calc
        Complex.exp (Complex.I * (ω : ℂ))
          = Complex.exp (Complex.I * (ω : ℂ)) * 1 := (mul_one _).symm
        _ = Complex.exp (Complex.I * (ω : ℂ)) *
            Complex.exp (-Complex.I * (ω : ℂ) + -Complex.I * (ω : ℂ)) := by rw [h1]
        _ = Complex.exp (-Complex.I * (ω : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; ring
    have hmul : (star (Complex.exp (Complex.I * (ω : ℂ))) *
        Complex.exp (-Complex.I * (ω : ℂ)) - 1) * @inner ℂ _ _ vP vM = 0 := by
      rw [RCLike.star_def]
      linear_combination hG_inn
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hstar)
  let ψ₀ := pairedStartVec d
  let αP := @inner ℂ _ _ vP ψ₀
  let αM := @inner ℂ _ _ vM ψ₀
  let ψperp := ψ₀ - αP • vP - αM • vM
  have hαP_inner : αP = ((‖wP‖⁻¹ : ℝ) : ℂ) * star (wP.ofLp none) := by
    change @inner ℂ _ _ (((‖wP‖⁻¹ : ℝ) : ℂ) • wP) (pairedStartVec d) = _
    rw [inner_smul_left, RCLike.star_def, Complex.conj_ofReal,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, pairedStartVec]
  have hαM_inner : αM = ((‖wP‖⁻¹ : ℝ) : ℂ) * star (wM.ofLp none) := by
    change @inner ℂ _ _ (((‖wP‖⁻¹ : ℝ) : ℂ) • wM) (pairedStartVec d) = _
    rw [inner_smul_left, RCLike.star_def, Complex.conj_ofReal,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, pairedStartVec]
  have hαP_sq : ‖αP‖ ^ 2 = A / ‖wP‖ ^ 2 := by
    rw [hαP_inner, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hwP_pos), mul_pow, inv_pow, hnone_sq, div_eq_inv_mul]
    simp only [A]; ring
  have hαM_sq : ‖αM‖ ^ 2 = A / ‖wP‖ ^ 2 := by
    rw [hαM_inner, resolventVecM_eq_star_swap φ ε c ω none, star_star, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwP_pos), mul_pow, inv_pow, hnone_sq,
      div_eq_inv_mul]
    simp only [A]; ring
  have hperp_sq : ‖ψperp‖ ^ 2 = 1 - 2 * A / ‖wP‖ ^ 2 := by
    have hi : (@inner ℂ _ _ ψperp ψperp).re = ‖ψperp‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      exact (by rw [← Complex.ofReal_pow, Complex.ofReal_re] :
        ((‖ψperp‖ : ℂ) ^ 2).re = ‖ψperp‖ ^ 2)
    have hψ0_1 : @inner ℂ _ _ ψ₀ ψ₀ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pairedStartVec]; norm_num
    have hvP_1 : @inner ℂ _ _ vP vP = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hvP_norm]; norm_num
    have hvM_1 : @inner ℂ _ _ vM vM = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hvM_norm]; norm_num
    have hvM_vP : @inner ℂ _ _ vM vP = 0 := by rw [← inner_conj_symm, hvP_vM, map_zero]
    have hψvP : @inner ℂ _ _ ψ₀ vP = star αP := (inner_conj_symm ψ₀ vP).symm
    have hψvM : @inner ℂ _ _ ψ₀ vM = star αM := (inner_conj_symm ψ₀ vM).symm
    have hexpand : @inner ℂ _ _ ψperp ψperp = 1 - star αP * αP - star αM * αM := by
      simp only [ψperp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        hψ0_1, hvP_1, hvM_1, hvP_vM, hvM_vP, hψvP, hψvM, mul_zero, mul_one, sub_zero]
      ring
    rw [← hi, hexpand]
    have hP : (star αP * αP).re = ‖αP‖ ^ 2 := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hM : (star αM * αM).re = ‖αM‖ ^ 2 := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp only [Complex.sub_re, Complex.one_re, hP, hM, hαP_sq, hαM_sq]
    ring
  have hperp_le : ‖ψperp‖ ≤ Real.sqrt (2 * ε ^ 2 / γ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [hperp_sq]
    have hdiv : 1 / (1 + 2 * ε ^ 2 / γ) ≤ 2 * A / ‖wP‖ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [hwP_le]
    have h1 : 1 - 1 / (1 + 2 * ε ^ 2 / γ) ≤ 2 * ε ^ 2 / γ := by
      have hpos : (0 : ℝ) < 1 + 2 * ε ^ 2 / γ := by positivity
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
      field_simp [hpos.ne']
      nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ 2 * ε ^ 2) hγ.le]
    linarith
  set k : ℕ := ⌊Real.pi / (2 * ω)⌋₊
  refine ⟨k, ?_, ?_⟩
  · calc
      (k : ℝ) ≤ Real.pi / (2 * ω) := Nat.floor_le (by positivity)
      _ ≤ Real.pi / (2 * (2 * Real.sqrt γ * ε)) := by gcongr
      _ = Real.pi / (4 * Real.sqrt γ * ε) := by ring
  · have hGk_vP : (G ^ k) vP = Complex.exp (Complex.I * ((k : ℝ) * ω : ℂ)) • vP := by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ']
        change G ((G ^ m) vP) = _
        rw [ih, map_smul, hGvP', smul_smul, ← Complex.exp_add]
        congr 2; push_cast; ring
    have hGk_vM : (G ^ k) vM = Complex.exp (-Complex.I * ((k : ℝ) * ω : ℂ)) • vM := by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ']
        change G ((G ^ m) vM) = _
        rw [ih, map_smul, hGvM', smul_smul, ← Complex.exp_add]
        congr 2; push_cast; ring
    have hψ₀_eq : ψ₀ = αP • vP + αM • vM + ψperp := by simp [ψperp]
    have hGk_ψ₀ : (G ^ k) ψ₀ =
        (Complex.exp (Complex.I * ((k : ℝ) * ω : ℂ)) * αP) • vP +
        (Complex.exp (-Complex.I * ((k : ℝ) * ω : ℂ)) * αM) • vM +
        (G ^ k) ψperp := by
      conv_lhs => rw [hψ₀_eq]
      simp only [map_add, map_smul, hGk_vP, hGk_vM, smul_smul, mul_comm]
    have hgvP : @inner ℂ _ _ g vP = ((2 * ‖wP‖ : ℝ)⁻¹ : ℂ) := by
      change @inner ℂ _ _ g (((‖wP‖⁻¹ : ℝ) : ℂ) • wP) = _
      rw [inner_smul_right, hgwP]
      simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [Complex.ofReal_ne_zero.mpr hwP_pos.ne']
    have hgvM : @inner ℂ _ _ g vM = ((2 * ‖wP‖ : ℝ)⁻¹ : ℂ) := by
      change @inner ℂ _ _ g (((‖wP‖⁻¹ : ℝ) : ℂ) • wM) = _
      rw [inner_smul_right, hgwM]
      simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [Complex.ofReal_ne_zero.mpr hwP_pos.ne']
    have hαP_val : αP =
        ((‖wP‖⁻¹ : ℝ) : ℂ) * ((ε : ℂ) / (1 - Complex.exp (-Complex.I * (ω : ℂ)))) := by
      rw [hαP_inner]
      simp only [wP, resolventVecP, RCLike.star_def, map_div₀, Complex.conj_ofReal, map_sub,
        map_one, ← Complex.exp_conj, map_mul, Complex.conj_I, neg_mul]
    have hαM_val : αM =
        ((‖wP‖⁻¹ : ℝ) : ℂ) * ((ε : ℂ) / (1 - Complex.exp (Complex.I * (ω : ℂ)))) := by
      rw [hαM_inner]
      simp only [wM, resolventVecM, RCLike.star_def, map_div₀, Complex.conj_ofReal, map_sub,
        map_one, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, neg_neg]
    have hmain : Complex.exp (Complex.I * ((k : ℝ) * ω : ℂ)) * αP * @inner ℂ _ _ g vP +
        Complex.exp (-Complex.I * ((k : ℝ) * ω : ℂ)) * αM * @inner ℂ _ _ g vM =
        (((ε / (2 * Real.sin (ω / 2) * ‖wP‖ ^ 2)) *
          Real.sin (((k : ℝ) + 1 / 2) * ω) : ℝ) : ℂ) := by
      rw [hαP_val, hαM_val, hgvP, hgvM]
      exact main_signal_formula ε ω ‖wP‖ k hsin_half_pos hwP_pos
    have hprod_lb : Real.sqrt γ * Real.sqrt (1 - ε ^ 2) / (1 + 2 * ε ^ 2 / γ) ≤
        (ε / (2 * Real.sin (ω / 2) * ‖wP‖ ^ 2)) * Real.sin (((k : ℝ) + 1 / 2) * ω) :=
      phase_step_lower_bound hγ hε0 hs_lo hs_hi hs_lt1 hwP_pos hwP_le
    have hsplit : @inner ℂ _ _ g ((G ^ k) ψ₀) =
        (((ε / (2 * Real.sin (ω / 2) * ‖wP‖ ^ 2)) *
          Real.sin (((k : ℝ) + 1 / 2) * ω) : ℝ) : ℂ) +
        @inner ℂ _ _ g ((G ^ k) ψperp) := by
      have h1 : @inner ℂ _ _ g ((Complex.exp (Complex.I * ((k : ℝ) * ω : ℂ)) * αP) • vP) =
          (Complex.exp (Complex.I * ((k : ℝ) * ω : ℂ)) * αP) * @inner ℂ _ _ g vP :=
        inner_smul_right g vP _
      have h2 : @inner ℂ _ _ g ((Complex.exp (-Complex.I * ((k : ℝ) * ω : ℂ)) * αM) • vM) =
          (Complex.exp (-Complex.I * ((k : ℝ) * ω : ℂ)) * αM) * @inner ℂ _ _ g vM :=
        inner_smul_right g vM _
      rw [hGk_ψ₀, inner_add_right, inner_add_right, h1, h2, ← hmain]
    have hcs : ‖@inner ℂ _ _ g ((G ^ k) ψperp)‖ ≤ Real.sqrt (2 * ε ^ 2 / γ) := by
      calc
        ‖@inner ℂ _ _ g ((G ^ k) ψperp)‖ ≤ ‖g‖ * ‖(G ^ k) ψperp‖ := norm_inner_le_norm _ _
        _ = ‖ψperp‖ := by rw [hg, one_mul, (G ^ k).norm_map]
        _ ≤ Real.sqrt (2 * ε ^ 2 / γ) := hperp_le
    have htri := norm_sub_norm_le
      (((ε / (2 * Real.sin (ω / 2) * ‖wP‖ ^ 2)) *
        Real.sin (((k : ℝ) + 1 / 2) * ω) : ℝ) : ℂ)
      (-@inner ℂ _ _ g ((G ^ k) ψperp))
    rw [sub_neg_eq_add, ← hsplit, norm_neg, Complex.norm_real, Real.norm_eq_abs] at htri
    have hprod_nn : 0 ≤ (ε / (2 * Real.sin (ω / 2) * ‖wP‖ ^ 2)) *
        Real.sin (((k : ℝ) + 1 / 2) * ω) := le_trans (by positivity) hprod_lb
    rw [abs_of_nonneg hprod_nn] at htri
    linarith

end SpectralAmplification

end Papers.arxiv_2309_13548
