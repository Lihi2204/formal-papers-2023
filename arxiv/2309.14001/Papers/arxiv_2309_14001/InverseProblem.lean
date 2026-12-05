module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Renzi, Sonia Marfia, Giuseppe
   Tomassetti, Giuseppe Zurlo, "A discrete model for layered growth", arXiv:2309.14001 (v1),
   https://arxiv.org/abs/2309.14001. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2309_14001.Equilibrium
public import Papers.arxiv_2309_14001.Accretion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inverse Problem: Programming Residual Stress

Formalizes the inverse accretion problem of finding deposition pre-stresses and block weights
delivering a prescribed self-equilibrated target horizontal residual stress distribution after
unloading, under both fast-glue and slow-glue protocols.

## Main declarations

* `Papers.«arxiv-2309.14001».IsTargetStress`, `targetIncomp`: self-equilibrated target residual
  stress distribution `\sum_{i=1}^n \tau_x^i = 0` and required inter-layer incompatibilities
  `\delta_k = (\tau_x^{k+1} - \tau_x^k) / E`.
* `Papers.«arxiv-2309.14001».weightless_stress_eq_target_iff`: exact equivalence showing an
  unloaded stack attains residual stress `τ` iff `τ` is self-balanced and `δ = targetIncomp E τ`.
* `Papers.«arxiv-2309.14001».fastInversePreStress`, `fastGlueIncomp_eq_iff_fastInversePreStress`:
  closed-form pre-deposition horizontal stress `\mathring{\sigma}_x^i` inverting the fast-glue
  protocol for prescribed incompatibilities `δ` and block weights `b`.
* `Papers.«arxiv-2309.14001».sinusoidalTarget`, `sinusoidalTarget_isTargetStress`,
  `sinusoidalTarget_realized_by_weightless`, `sinusoidalTarget_realized_by_linear_weights`:
  realization of the sinusoidal residual stress target `\tau_x^i = \sin(2 \pi i / n)` via both
  massless (`b_i = 0`) and linearly weighted (`b_i = i E`) fast-glue processes.
* `Papers.«arxiv-2309.14001».weightIndepSeq`, `fastInversePreStress_indep_of_weightRec`,
  `weightIndepSeq_eq_gamma`: characterization of the non-trivial weight family
  `\tilde{b}_i = b_1 (2^{i-1} / \Gamma(i)) \prod_{k=0}^{i-2} (1/2 + k)` for which fast-glue
  pre-stresses are independent of `b_1`.
* `Papers.«arxiv-2309.14001».slowInverseWeight`, `slowInverseWeight_iff`: closed-form slow-glue
  block weights `b_k = (\tau_x^k - \tau_x^{k+1}) / \nu` achieving a target stress `τ`.

## Source correspondence

* Section 5 (`\eqref{target}`, `\eqref{20}`): `IsTargetStress`, `targetIncomp`,
  `weightless_stress_eq_target_iff`.
* Section 5.1 (`\eqref{new}`, `\eqref{targettau}`, unnumbered equations at
  `RMTZ_EJSMA_2023_main.tex:651` and `655`, Figure 10):
  `fastInversePreStress`, `fastGlueIncomp_eq_iff_fastInversePreStress_lt`,
  `fastGlueIncomp_eq_iff_fastInversePreStress`,
  `fastInversePreStress_weightless_reproduces_target`,
  `fastInversePreStress_of_zero_prestress`, `sinusoidalTarget`, `sinusoidalTarget_isTargetStress`,
  `sinusoidalTarget_realized_by_fastGlue`, `sinusoidalTarget_realized_by_weightless`,
  `sinusoidalTarget_realized_by_linear_weights`, `fastInversePreStress_indep_of_weightRec`,
  `weightIndepSeq`, `weightIndepSeq_satisfies_rec`, `weightIndepSeq_unique`,
  `fastInversePreStress_weightIndepSeq`, `weightIndepSeq_eq_gamma`,
  `printedFastInversePreStress`, `section5_1_printed_new_and_651_erratum`.
* Section 5.2 (`\eqref{bslow}`): `slowInverseWeight`, `slowInverseWeight_iff`,
  `linearDecreasingTarget`, `section5_2_strictly_decreasing_counterexample`,
  `section5_2_general_decreasing_counterexample`, `isTargetStress_sign_change`,
  `slowInverseWeight_neg_iff`.
-/

namespace Papers.arxiv_2309_14001

public section

/-! ### Target Residual Stress and Incompatibility Inverse -/

/-- Self-equilibrated target horizontal residual stress distribution `\sum_{i=1}^n \tau_x^i = 0`
(`\eqref{target}`). -/
def IsTargetStress (n : ℕ) (τ : Fin n → ℝ) : Prop :=
  ∑ i : Fin n, τ i = 0

lemma isTargetStress_def (n : ℕ) (τ : Fin n → ℝ) :
    IsTargetStress n τ = (∑ i : Fin n, τ i = 0) := by
  rw [IsTargetStress]

/-- Inter-layer horizontal strain incompatibilities required to generate a target residual stress
distribution `τ` (`\eqref{20}`). -/
noncomputable def targetIncomp (E : ℝ) {n : ℕ} (τ : Fin n → ℝ) (k : Fin (n - 1)) : ℝ :=
  (τ ⟨(k : ℕ) + 1, by omega⟩ - τ ⟨k, by omega⟩) / E

@[simp]
lemma targetIncomp_apply (E : ℝ) {n : ℕ} (τ : Fin n → ℝ) (k : Fin (n - 1)) :
    targetIncomp E τ k = (τ ⟨(k : ℕ) + 1, by omega⟩ - τ ⟨k, by omega⟩) / E := by
  rw [targetIncomp]

/-- Inverse characterization for target residual stresses (`\eqref{target}`, `\eqref{20}`):
for `n > 0` and `E ≠ 0`, a weightless stack with incompatibilities `δ` attains residual horizontal
stress `τ` if and only if `τ` is self-balanced and `δ = targetIncomp E τ`. -/
theorem weightless_stress_eq_target_iff {n : ℕ} (hn : 0 < n) {E : ℝ} (hE : E ≠ 0)
    (δ : Fin (n - 1) → ℝ) (τ : Fin n → ℝ) :
    weightlessStressX n E δ = τ ↔ IsTargetStress n τ ∧ δ = targetIncomp E τ := by
  constructor
  · rintro rfl
    have heq := (weightless_equilibrium_iff hn hE 0 δ (weightlessStressX n E δ) (fun _ ↦ 0)
      (fun i ↦ weightlessStressX n E δ i / E) (fun _ ↦ 0)).mpr
      ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ by simp⟩
    have hbal : IsTargetStress n (weightlessStressX n E δ) := by
      rw [isTargetStress_def]
      exact ((isWeightlessEquilibrium_def _ _ _).mp heq.2.2).1
    refine ⟨hbal, ?_⟩
    ext k
    have hk : (k : ℕ) + 1 < n := by omega
    have hcomp := (isCompatible_def _ _ _).mp heq.2.1 k hk
    have hkeq : (⟨(k : ℕ), Nat.lt_sub_of_add_lt hk⟩ : Fin (n - 1)) = k := Fin.ext rfl
    rw [hkeq] at hcomp
    rw [targetIncomp_apply, sub_div, hcomp]
  · rintro ⟨htarget, rfl⟩
    have hbal : ∑ i : Fin n, τ i = 0 := (isTargetStress_def n τ).mp htarget
    have heq : IsConstitutive n E 0 τ (fun _ ↦ 0) (fun i ↦ τ i / E) (fun _ ↦ 0) ∧
        IsCompatible n (targetIncomp E τ) (fun i ↦ τ i / E) ∧
        IsWeightlessEquilibrium n τ (fun _ ↦ 0) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [isConstitutive_def]
        intro i
        rw [constitutiveEx_apply, constitutiveEy_apply]
        constructor <;> ring
      · rw [isCompatible_def]
        intro k hk
        rw [targetIncomp_apply, sub_div]
      · rw [isWeightlessEquilibrium_def]
        exact ⟨hbal, fun _ ↦ rfl⟩
    exact ((weightless_equilibrium_iff hn hE 0 (targetIncomp E τ) τ (fun _ ↦ 0)
      (fun i ↦ τ i / E) (fun _ ↦ 0)).mp heq).1.symm

/-! ### Fast Glue Inverse Problem (Section 5.1) -/

/-- Pre-deposition horizontal stress `\mathring{\sigma}_x^i` required in the fast-glue protocol
to generate incompatibilities `δ` under block weights `b` (inverse of `\eqref{17}`, corrected
from `\eqref{new}`). -/
noncomputable def fastInversePreStress (E ν : ℝ) (δ b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 =>
    (1 / ((r : ℝ) + 1)) * ∑ k ∈ Finset.range (r + 1),
      (ν * ((2 * (k : ℝ) + 1) * b k - ((k : ℝ) + 1) * b (k + 1)) +
       E * ((k : ℝ) + 1) * δ k)

@[simp]
lemma fastInversePreStress_zero (E ν : ℝ) (δ b : ℕ → ℝ) :
    fastInversePreStress E ν δ b 0 = 0 := by
  rw [fastInversePreStress]

@[simp]
lemma fastInversePreStress_succ (E ν : ℝ) (δ b : ℕ → ℝ) (r : ℕ) :
    fastInversePreStress E ν δ b (r + 1) =
      (1 / ((r : ℝ) + 1)) * ∑ k ∈ Finset.range (r + 1),
        (ν * ((2 * (k : ℝ) + 1) * b k - ((k : ℝ) + 1) * b (k + 1)) +
         E * ((k : ℝ) + 1) * δ k) := by
  rw [fastInversePreStress]

private lemma fastGlueIncomp_eq_iff_step {E : ℝ} (hE : E ≠ 0) (ν : ℝ)
    (σ0x δ b : ℕ → ℝ) (k : ℕ) :
    fastGlueIncomp E ν σ0x b k = δ k ↔
      ((k : ℝ) + 1) * σ0x (k + 1) - (k : ℝ) * σ0x k =
        ν * ((2 * (k : ℝ) + 1) * b k - ((k : ℝ) + 1) * b (k + 1)) +
          E * ((k : ℝ) + 1) * δ k := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [fastGlueIncomp_eq_stressForm]
  constructor
  · intro h
    field_simp [hE, hk1] at h
    linarith
  · intro h
    field_simp [hE, hk1]
    linarith

private lemma sum_range_sub_scaled (σ0x : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (((k : ℝ) + 1) * σ0x (k + 1) - (k : ℝ) * σ0x k) =
      (m : ℝ) * σ0x m := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Bounded-length inverse equivalence for the fast-glue protocol: for `E ≠ 0` and `σ0x 0 = 0`,
producing incompatibilities `δ_k` for `k + 1 < n` is equivalent to prescribing
`σ0x m = fastInversePreStress E ν δ b m` for all `m < n`. -/
theorem fastGlueIncomp_eq_iff_fastInversePreStress_lt (n : ℕ) {E : ℝ} (hE : E ≠ 0) (ν : ℝ)
    (σ0x δ b : ℕ → ℝ) (h0 : σ0x 0 = 0) :
    (∀ k : ℕ, k + 1 < n → fastGlueIncomp E ν σ0x b k = δ k) ↔
      (∀ m : ℕ, m < n → σ0x m = fastInversePreStress E ν δ b m) := by
  constructor
  · intro hδ m hm
    cases m with
    | zero =>
      rw [h0, fastInversePreStress_zero]
    | succ r =>
      have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
      have hsum : ∑ k ∈ Finset.range (r + 1),
          (((k : ℝ) + 1) * σ0x (k + 1) - (k : ℝ) * σ0x k) =
          ∑ k ∈ Finset.range (r + 1),
            (ν * ((2 * (k : ℝ) + 1) * b k - ((k : ℝ) + 1) * b (k + 1)) +
             E * ((k : ℝ) + 1) * δ k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        exact (fastGlueIncomp_eq_iff_step hE ν σ0x δ b k).mp (hδ k (by omega))
      rw [sum_range_sub_scaled] at hsum
      push_cast at hsum
      rw [fastInversePreStress_succ]
      field_simp [hr1]
      rw [mul_comm (σ0x (r + 1)) ((r : ℝ) + 1), hsum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
  · intro hσ k hk
    rw [fastGlueIncomp_eq_iff_step hE ν σ0x δ b k]
    have h1 := hσ (k + 1) hk
    have h0' := hσ k (Nat.lt_of_succ_lt hk)
    rw [h1, h0']
    cases k with
    | zero =>
      rw [fastInversePreStress_zero, fastInversePreStress_succ]
      simp
    | succ r =>
      have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
      have hr2 : (((r + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      rw [fastInversePreStress_succ, fastInversePreStress_succ, Finset.sum_range_succ]
      push_cast
      field_simp [hr1, hr2]
      have hcongr : ∑ x ∈ Finset.range (r + 1),
          (ν * ((2 * (x : ℝ) + 1) * b x - ((x : ℝ) + 1) * b (x + 1)) +
            ((x : ℝ) + 1) * E * δ x) =
          ∑ x ∈ Finset.range (r + 1),
          (ν * ((2 * (x : ℝ) + 1) * b x - ((x : ℝ) + 1) * b (x + 1)) +
            E * ((x : ℝ) + 1) * δ x) :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hcongr]
      ring

/-- Global inverse equivalence for the fast-glue protocol: for `E ≠ 0` and `σ0x 0 = 0`,
`fastGlueIncomp E ν σ0x b = δ` if and only if `σ0x = fastInversePreStress E ν δ b`. -/
theorem fastGlueIncomp_eq_iff_fastInversePreStress {E : ℝ} (hE : E ≠ 0) (ν : ℝ)
    (σ0x δ b : ℕ → ℝ) (h0 : σ0x 0 = 0) :
    (∀ k : ℕ, fastGlueIncomp E ν σ0x b k = δ k) ↔
      (∀ m : ℕ, σ0x m = fastInversePreStress E ν δ b m) := by
  constructor
  · intro hδ m
    exact (fastGlueIncomp_eq_iff_fastInversePreStress_lt (m + 1) hE ν σ0x δ b h0).mp
      (fun k _ ↦ hδ k) m (Nat.lt_succ_self m)
  · intro hσ k
    exact (fastGlueIncomp_eq_iff_fastInversePreStress_lt (k + 2) hE ν σ0x δ b h0).mpr
      (fun m _ ↦ hσ m) k (Nat.lt_succ_self (k + 1))

/-- Manufacturing a weightless stack (`b = 0`) with pre-stresses `fastInversePreStress E ν δ 0`
for `δ = targetIncomp E τ` reproduces the target residual stress `τ` upon completion
(Section 5.1). -/
theorem fastInversePreStress_weightless_reproduces_target {n : ℕ} (hn : 0 < n) {E : ℝ}
    (hE : E ≠ 0) (ν : ℝ) {τ : Fin n → ℝ} (htarget : IsTargetStress n τ) :
    let δ : ℕ → ℝ := fun k ↦ if hk : k < n - 1 then targetIncomp E τ ⟨k, hk⟩ else 0
    weightlessStressX n E
        (fun k : Fin (n - 1) ↦
          fastGlueIncomp E ν (fastInversePreStress E ν δ 0) 0 k.1) = τ := by
  intro δ
  have hinv := (fastGlueIncomp_eq_iff_fastInversePreStress hE ν
    (fastInversePreStress E ν δ 0) δ 0 (fastInversePreStress_zero E ν δ 0)).mpr (fun _ ↦ rfl)
  have hδeq : (fun k : Fin (n - 1) ↦
      fastGlueIncomp E ν (fastInversePreStress E ν δ 0) 0 k.1) = targetIncomp E τ := by
    ext k
    rw [hinv k.1]
    simp only [δ, dite_eq_left k.isLt]
  rw [hδeq]
  exact (weightless_stress_eq_target_iff hn hE (targetIncomp E τ) τ).mpr ⟨htarget, rfl⟩

/-- Applying `fastInversePreStress` to the incompatibilities generated by zero pre-deposition
stress (`σ0x = 0`) recovers `σ0x = 0` identically (Section 5.1). -/
theorem fastInversePreStress_of_zero_prestress {E : ℝ} (hE : E ≠ 0) (ν : ℝ) (b : ℕ → ℝ) :
    fastInversePreStress E ν (fastGlueIncomp E ν 0 b) b = 0 := by
  ext m
  have h := (fastGlueIncomp_eq_iff_fastInversePreStress hE ν 0
    (fastGlueIncomp E ν 0 b) b rfl).mp (fun _ ↦ rfl) m
  exact h.symm

/-! ### Sinusoidal Target Residual Stress (`\eqref{targettau}`, Figure 10) -/

/-- Sinusoidal target residual stress profile `\tau_x^i = \sin(2 \pi i / n)` in 1-based indexing
(`i + 1` in 0-based `Fin n` indexing) (`\eqref{targettau}`). -/
noncomputable def sinusoidalTarget (n : ℕ) (i : Fin n) : ℝ :=
  Real.sin (2 * Real.pi * ((i : ℝ) + 1) / (n : ℝ))

@[simp]
lemma sinusoidalTarget_apply (n : ℕ) (i : Fin n) :
    sinusoidalTarget n i = Real.sin (2 * Real.pi * ((i : ℝ) + 1) / (n : ℝ)) := by
  rw [sinusoidalTarget]

/-- The sinusoidal target stress profile `\eqref{targettau}` is self-equilibrated for every
`n > 0`. -/
theorem sinusoidalTarget_isTargetStress {n : ℕ} (hn : 0 < n) :
    IsTargetStress n (sinusoidalTarget n) := by
  rw [isTargetStress_def]
  simp_rw [sinusoidalTarget_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    Real.sin (2 * Real.pi * ((i : ℝ) + 1) / (n : ℝ))) n]
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt
  · simp [Real.sin_two_pi]
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hn1 : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hgt
    set a : ℝ := 2 * Real.pi / (n : ℝ)
    have ha_pos : 0 < a := by
      dsimp [a]
      positivity
    have ha_half_lt : a / 2 < Real.pi := by
      dsimp [a]
      rw [div_div, div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hsin_ne : Real.sin (a / 2) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (half_pos ha_pos) ha_half_lt)
    have hcongr : ∑ i ∈ Finset.range n,
        Real.sin (2 * Real.pi * ((i : ℝ) + 1) / (n : ℝ)) =
        ∑ i ∈ Finset.range n, Real.sin (a * (i : ℝ) + a) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [a]
      ring_nf
    rw [hcongr]
    have hmul := Real.sin_mul_sum_sin n a a
    have hna : (n : ℝ) * a / 2 = Real.pi := by
      dsimp [a]
      field_simp [hnR]
    rw [hna, Real.sin_pi, zero_mul] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hsin_ne

/-- Any prescribed weight sequence `b : ℕ → ℝ` paired with `fastInversePreStress E ν δ b`
delivers the sinusoidal target residual stress upon unloading (Section 5.1). -/
theorem sinusoidalTarget_realized_by_fastGlue {n : ℕ} (hn : 0 < n) {E : ℝ} (hE : E ≠ 0)
    (ν : ℝ) (b : ℕ → ℝ) :
    let δ : ℕ → ℝ :=
      fun k ↦ if hk : k < n - 1 then targetIncomp E (sinusoidalTarget n) ⟨k, hk⟩ else 0
    let σ0x : ℕ → ℝ := fastInversePreStress E ν δ b
    (∀ k : Fin (n - 1), fastGlueIncomp E ν σ0x b k.1 = targetIncomp E (sinusoidalTarget n) k) ∧
    weightlessStressX n E (fun k : Fin (n - 1) ↦ fastGlueIncomp E ν σ0x b k.1) =
      sinusoidalTarget n := by
  intro δ σ0x
  have hinv := (fastGlueIncomp_eq_iff_fastInversePreStress hE ν σ0x δ b
    (fastInversePreStress_zero E ν δ b)).mpr (fun _ ↦ rfl)
  have hcomp : ∀ k : Fin (n - 1),
      fastGlueIncomp E ν σ0x b k.1 = targetIncomp E (sinusoidalTarget n) k := by
    intro k
    rw [hinv k.1]
    simp only [δ, dite_eq_left k.isLt]
  refine ⟨hcomp, ?_⟩
  have hfun : (fun k : Fin (n - 1) ↦ fastGlueIncomp E ν σ0x b k.1) =
      targetIncomp E (sinusoidalTarget n) := funext hcomp
  rw [hfun]
  exact (weightless_stress_eq_target_iff hn hE (targetIncomp E (sinusoidalTarget n))
    (sinusoidalTarget n)).mpr ⟨sinusoidalTarget_isTargetStress hn, rfl⟩

/-- Realization 1 of the sinusoidal target stress (Figure 10b): deposition of pre-stretched
massless layers (`b_i = 0`). -/
theorem sinusoidalTarget_realized_by_weightless {n : ℕ} (hn : 0 < n) {E : ℝ} (hE : E ≠ 0)
    (ν : ℝ) :
    let δ : ℕ → ℝ :=
      fun k ↦ if hk : k < n - 1 then targetIncomp E (sinusoidalTarget n) ⟨k, hk⟩ else 0
    let σ0x : ℕ → ℝ := fastInversePreStress E ν δ 0
    (∀ k : Fin (n - 1), fastGlueIncomp E ν σ0x 0 k.1 = targetIncomp E (sinusoidalTarget n) k) ∧
    weightlessStressX n E (fun k : Fin (n - 1) ↦ fastGlueIncomp E ν σ0x 0 k.1) =
      sinusoidalTarget n :=
  sinusoidalTarget_realized_by_fastGlue hn hE ν 0

/-- Realization 2 of the sinusoidal target stress (Figure 10c): deposition of pre-stretched
heavy layers with linearly increasing weights `b_i = i E` (`((i : ℝ) + 1) * E` in 0-based
indexing). -/
theorem sinusoidalTarget_realized_by_linear_weights {n : ℕ} (hn : 0 < n) {E : ℝ} (hE : E ≠ 0)
    (ν : ℝ) :
    let δ : ℕ → ℝ :=
      fun k ↦ if hk : k < n - 1 then targetIncomp E (sinusoidalTarget n) ⟨k, hk⟩ else 0
    let b : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1) * E
    let σ0x : ℕ → ℝ := fastInversePreStress E ν δ b
    (∀ k : Fin (n - 1), fastGlueIncomp E ν σ0x b k.1 = targetIncomp E (sinusoidalTarget n) k) ∧
    weightlessStressX n E (fun k : Fin (n - 1) ↦ fastGlueIncomp E ν σ0x b k.1) =
      sinusoidalTarget n :=
  sinusoidalTarget_realized_by_fastGlue hn hE ν (fun i ↦ ((i : ℝ) + 1) * E)

/-! ### Weight-Independent Fast-Glue Recurrence and Section 5.1 Erratum -/

/-- If the block weights satisfy `(k + 1) * b (k + 1) + b k = 2 * (k + 1) * b k` (corrected from
the unnumbered recurrence in Section 5.1, `RMTZ_EJSMA_2023_main.tex:651`), the fast-glue
pre-stress `fastInversePreStress E ν δ b` is identically independent of the weights. -/
theorem fastInversePreStress_indep_of_weightRec (E ν : ℝ) (δ b : ℕ → ℝ)
    (hrec : ∀ k : ℕ, ((k : ℝ) + 1) * b (k + 1) + b k = 2 * ((k : ℝ) + 1) * b k) :
    fastInversePreStress E ν δ b = fastInversePreStress E ν δ 0 := by
  ext m
  cases m with
  | zero => simp
  | succ r =>
    rw [fastInversePreStress_succ, fastInversePreStress_succ]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := hrec k
    have hzero : (2 * (k : ℝ) + 1) * b k - ((k : ℝ) + 1) * b (k + 1) = 0 := by linarith
    simp [hzero]

/-- Closed-form weight sequence `\tilde{b}_i` (unnumbered Gamma-function formula in Section 5.1,
`RMTZ_EJSMA_2023_main.tex:655`, indexed from `0` so `i = 0` corresponds to `b_1 = b0`) for which
fast-glue pre-stresses are independent of `b0`. -/
noncomputable def weightIndepSeq (b0 : ℝ) (i : ℕ) : ℝ :=
  b0 * (2 ^ i / Real.Gamma ((i : ℝ) + 1)) * ∏ k ∈ Finset.range i, (1 / 2 + (k : ℝ))

lemma weightIndepSeq_def (b0 : ℝ) (i : ℕ) :
    weightIndepSeq b0 i =
      b0 * (2 ^ i / Real.Gamma ((i : ℝ) + 1)) * ∏ k ∈ Finset.range i, (1 / 2 + (k : ℝ)) := by
  rw [weightIndepSeq]

@[simp]
lemma weightIndepSeq_zero (b0 : ℝ) : weightIndepSeq b0 0 = b0 := by
  rw [weightIndepSeq_def]
  simp

/-- The closed-form sequence `weightIndepSeq b0` (unnumbered Gamma-function formula in Section 5.1,
`RMTZ_EJSMA_2023_main.tex:655`) satisfies the weight-independence recurrence
`((k : ℝ) + 1) * b (k + 1) + b k = 2 * ((k : ℝ) + 1) * b k` for every `k : ℕ`. -/
theorem weightIndepSeq_satisfies_rec (b0 : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * weightIndepSeq b0 (k + 1) + weightIndepSeq b0 k =
      2 * ((k : ℝ) + 1) * weightIndepSeq b0 k := by
  rw [weightIndepSeq_def, weightIndepSeq_def]
  have hgam1 : Real.Gamma (((k + 1 : ℕ) : ℝ) + 1) = (Nat.factorial (k + 1) : ℝ) :=
    Real.Gamma_nat_eq_factorial (k + 1)
  have hgam0 : Real.Gamma ((k : ℝ) + 1) = (Nat.factorial k : ℝ) :=
    Real.Gamma_nat_eq_factorial k
  have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hfac : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hgam1, hfac, hgam0, pow_succ, Finset.prod_range_succ]
  field_simp [hfac_ne, hk1]
  ring

/-- Uniqueness of the weight-independent sequence: any `b : ℕ → ℝ` satisfying the recurrence
`((k : ℝ) + 1) * b (k + 1) + b k = 2 * ((k : ℝ) + 1) * b k` agrees identically with
`weightIndepSeq (b 0)`. -/
theorem weightIndepSeq_unique (b : ℕ → ℝ)
    (hrec : ∀ k : ℕ, ((k : ℝ) + 1) * b (k + 1) + b k = 2 * ((k : ℝ) + 1) * b k) (i : ℕ) :
    b i = weightIndepSeq (b 0) i := by
  induction i with
  | zero => rw [weightIndepSeq_zero]
  | succ k ih =>
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h1 := weightIndepSeq_satisfies_rec (b 0) k
    have h2 := hrec k
    rw [ih] at h2
    have hmul : ((k : ℝ) + 1) * b (k + 1) = ((k : ℝ) + 1) * weightIndepSeq (b 0) (k + 1) := by
      linarith
    exact mul_left_cancel₀ hk1 hmul

/-- For every `b0 : ℝ`, the weight distribution `weightIndepSeq b0` (unnumbered Gamma-function
formula in Section 5.1, `RMTZ_EJSMA_2023_main.tex:655`) yields the exact same fast-glue deposition
pre-stresses as a weightless stack (`b = 0`). -/
theorem fastInversePreStress_weightIndepSeq (E ν b0 : ℝ) (δ : ℕ → ℝ) :
    fastInversePreStress E ν δ (weightIndepSeq b0) = fastInversePreStress E ν δ 0 :=
  fastInversePreStress_indep_of_weightRec E ν δ (weightIndepSeq b0)
    (weightIndepSeq_satisfies_rec b0)

private lemma prod_half_add_eq_gamma (i : ℕ) :
    ∏ k ∈ Finset.range i, (1 / 2 + (k : ℝ)) =
      Real.Gamma ((i : ℝ) + 1 / 2) / Real.Gamma (1 / 2) := by
  have hhalf : Real.Gamma (1 / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  induction i with
  | zero =>
    simp only [Finset.prod_range_zero, Nat.cast_zero, zero_add]
    exact (div_self hhalf).symm
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hs : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
    have hgam := Real.Gamma_add_one hs
    have hcast : (((k + 1 : ℕ) : ℝ) + 1 / 2) = ((k : ℝ) + 1 / 2) + 1 := by
      push_cast
      ring
    rw [hcast, hgam]
    field_simp [hhalf]
    ring

/-- Gamma-function representation of `weightIndepSeq b0`:
`\tilde{b}_i = b0 * (2^i / \Gamma(i + 1)) * (\Gamma(i + 1/2) / \Gamma(1/2))`. -/
theorem weightIndepSeq_eq_gamma (b0 : ℝ) (i : ℕ) :
    weightIndepSeq b0 i =
      b0 * (2 ^ i / Real.Gamma ((i : ℝ) + 1)) *
        (Real.Gamma ((i : ℝ) + 1 / 2) / Real.Gamma (1 / 2)) := by
  rw [weightIndepSeq_def, prod_half_add_eq_gamma]

/-- Printed fast-glue pre-stress formula in `\eqref{new}`, which omits the factor `k` in front
of `b_{k+1}`. -/
noncomputable def printedFastInversePreStress (E ν : ℝ) (δ b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 =>
    (1 / ((r : ℝ) + 1)) * ∑ k ∈ Finset.range (r + 1),
      (ν * ((2 * (k : ℝ) + 1) * b k - b (k + 1)) + E * ((k : ℝ) + 1) * δ k)

/-- Erratum counterexamples for `\eqref{new}` and the unnumbered recurrence in Section 5.1
(`RMTZ_EJSMA_2023_main.tex:651`):
1. With `E = 1`, `ν = 1`, `δ = 0`, and `b = [0, 0, 1, 0, ...]`, the printed formula
   `printedFastInversePreStress` gives `-1 / 2` at `i = 2` (1-based `i = 3`) and produces
   incompatibility `1 / 2 ≠ 0`, whereas `fastInversePreStress` gives `-1` and `0`.
2. For any `b0 ≠ 0`, `weightIndepSeq b0` (unnumbered Gamma-function formula at
   `RMTZ_EJSMA_2023_main.tex:655`) violates the printed recurrence `b_k + b_{k+1} = 2 k b_k`
   (at `RMTZ_EJSMA_2023_main.tex:651`) at `k = 1` (1-based `k = 2`), giving `(5 / 2) * b0`
   instead of `4 * b0`. -/
theorem section5_1_printed_new_and_651_erratum :
    let b : ℕ → ℝ := fun i ↦ if i = 2 then 1 else 0
    (printedFastInversePreStress 1 1 0 b 2 = -1 / 2 ∧
     fastGlueIncomp 1 1 (printedFastInversePreStress 1 1 0 b) b 1 = 1 / 2 ∧
     fastInversePreStress 1 1 0 b 2 = -1 ∧
     fastGlueIncomp 1 1 (fastInversePreStress 1 1 0 b) b 1 = 0) ∧
    (∀ {b0 : ℝ}, b0 ≠ 0 →
      weightIndepSeq b0 1 + weightIndepSeq b0 2 = (5 / 2) * b0 ∧
      2 * ((1 : ℝ) + 1) * weightIndepSeq b0 1 = 4 * b0 ∧
      weightIndepSeq b0 1 + weightIndepSeq b0 2 ≠
        2 * ((1 : ℝ) + 1) * weightIndepSeq b0 1) := by
  refine ⟨?_, ?_⟩
  · have hp2 : printedFastInversePreStress 1 1 0 (fun i ↦ if i = 2 then 1 else 0) 2 = -1 / 2 := by
      rw [printedFastInversePreStress, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    have hp1 : printedFastInversePreStress 1 1 0 (fun i ↦ if i = 2 then 1 else 0) 1 = 0 := by
      rw [printedFastInversePreStress, Finset.sum_range_one]
      norm_num
    have hc2 : fastInversePreStress 1 1 0 (fun i ↦ if i = 2 then 1 else 0) 2 = -1 := by
      rw [fastInversePreStress_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    have hc1 : fastInversePreStress 1 1 0 (fun i ↦ if i = 2 then 1 else 0) 1 = 0 := by
      rw [fastInversePreStress_succ, Finset.sum_range_one]
      norm_num
    refine ⟨hp2, ?_, hc2, ?_⟩
    · rw [fastGlueIncomp_apply, preStrainX_apply, preStrainX_apply, hp2, hp1]
      norm_num
    · rw [fastGlueIncomp_apply, preStrainX_apply, preStrainX_apply, hc2, hc1]
      norm_num
  · intro b0 hb0
    have h1 : weightIndepSeq b0 1 = b0 := by
      have hr := weightIndepSeq_satisfies_rec b0 0
      rw [weightIndepSeq_zero] at hr
      push_cast at hr
      linarith
    have h2 : weightIndepSeq b0 2 = (3 / 2) * b0 := by
      have hr := weightIndepSeq_satisfies_rec b0 1
      rw [h1] at hr
      push_cast at hr
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, h2]
      ring
    · rw [h1]
      ring
    · rw [h1, h2]
      intro heq
      apply hb0
      linarith

/-! ### Slow Glue Inverse Problem and Section 5.2 Erratum -/

/-- Block weights `b_k = (\tau_x^k - \tau_x^{k+1}) / \nu` required in the slow-glue protocol to
generate a target residual stress distribution `τ` (`\eqref{bslow}`). -/
noncomputable def slowInverseWeight (ν : ℝ) {n : ℕ} (τ : Fin n → ℝ) (k : Fin (n - 1)) : ℝ :=
  (τ ⟨(k : ℕ), by omega⟩ - τ ⟨(k : ℕ) + 1, by omega⟩) / ν

@[simp]
lemma slowInverseWeight_apply (ν : ℝ) {n : ℕ} (τ : Fin n → ℝ) (k : Fin (n - 1)) :
    slowInverseWeight ν τ k =
      (τ ⟨(k : ℕ), by omega⟩ - τ ⟨(k : ℕ) + 1, by omega⟩) / ν := by
  rw [slowInverseWeight]

/-- Characterization of slow-glue weights achieving a self-balanced target residual stress `τ`
(`\eqref{bslow}`, Section 5.2): for `n > 0`, `E ≠ 0`, `ν ≠ 0`, and `IsTargetStress n τ`,
unloading a stack built by slow glue with weights `b` yields residual horizontal stress `τ` if and
only if `b_k = slowInverseWeight ν τ k` for all `k < n - 1` (leaving the top block weight
`b_{n-1}` unconstrained). -/
theorem slowInverseWeight_iff {n : ℕ} (hn : 0 < n) {E ν : ℝ} (hE : E ≠ 0) (hν : ν ≠ 0)
    {τ : Fin n → ℝ} (htarget : IsTargetStress n τ) (b : Fin n → ℝ) :
    weightlessStressX n E
        (fun k : Fin (n - 1) ↦
          slowGlueIncomp E ν (fun i : ℕ ↦ if hi : i < n then b ⟨i, hi⟩ else 0) k.1) = τ ↔
      ∀ k : Fin (n - 1), b ⟨(k : ℕ), by omega⟩ = slowInverseWeight ν τ k := by
  rw [weightless_stress_eq_target_iff hn hE _ τ]
  refine ⟨fun ⟨_, hδ⟩ k ↦ ?_, fun hb ↦ ⟨htarget, ?_⟩⟩
  · have hk := congr_fun hδ k
    rw [slowGlueIncomp_apply, dite_eq_left (by omega), targetIncomp_apply] at hk
    rw [slowInverseWeight_apply]
    field_simp [hE, hν] at hk ⊢
    linarith
  · ext k
    rw [slowGlueIncomp_apply, dite_eq_left (by omega), targetIncomp_apply, hb k,
      slowInverseWeight_apply]
    field_simp [hE, hν]
    ring

/-- Two-block counterexample for the claim in Section 5.2 that zero-average target stresses cannot
be strictly decreasing: `\tau = (1, -1)` has zero sum, is strictly decreasing, and yields strictly
positive slow-glue weight `b_0 = 2 / \nu > 0` for every `\nu > 0`. -/
theorem section5_2_strictly_decreasing_counterexample {ν : ℝ} (hν : 0 < ν) :
    let τ : Fin 2 → ℝ := fun i ↦ if (i : ℕ) = 0 then 1 else -1
    IsTargetStress 2 τ ∧ StrictAnti τ ∧ ∀ k : Fin 1, 0 < slowInverseWeight ν τ k := by
  intro τ
  refine ⟨?_, ?_, ?_⟩
  · rw [isTargetStress_def, Fin.sum_univ_two]
    simp [τ]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [τ]
  · intro k
    fin_cases k
    rw [slowInverseWeight_apply]
    have hval : (τ ⟨0, by omega⟩ - τ ⟨1, by omega⟩) / ν = 2 / ν := by
      simp only [τ, ↓reduceIte, one_ne_zero]
      ring
    rw [hval]
    positivity

/-- Affine strictly decreasing target residual stress `\tau_x^i = (n + 1)/2 - (i + 1)`
(Section 5.2 counterexample for arbitrary stack height `n`). -/
noncomputable def linearDecreasingTarget (n : ℕ) (i : Fin n) : ℝ :=
  ((n : ℝ) + 1) / 2 - ((i : ℝ) + 1)

@[simp]
lemma linearDecreasingTarget_apply (n : ℕ) (i : Fin n) :
    linearDecreasingTarget n i = ((n : ℝ) + 1) / 2 - ((i : ℝ) + 1) := by
  rw [linearDecreasingTarget]

/-- General `n`-block counterexample for Section 5.2: `linearDecreasingTarget n` is
self-balanced (`IsTargetStress n`), strictly decreasing (`StrictAnti`), and requires uniform
strictly positive slow-glue weights `b_k = 1 / \nu > 0` for every `\nu > 0` (non-trivial for all
`n ≥ 2`). -/
theorem section5_2_general_decreasing_counterexample (n : ℕ) {ν : ℝ} (hν : 0 < ν) :
    IsTargetStress n (linearDecreasingTarget n) ∧
    StrictAnti (linearDecreasingTarget n) ∧
    ∀ k : Fin (n - 1),
      slowInverseWeight ν (linearDecreasingTarget n) k = 1 / ν ∧
      0 < slowInverseWeight ν (linearDecreasingTarget n) k := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isTargetStress_def]
    simp_rw [linearDecreasingTarget_apply]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((n : ℝ) + 1) / 2 - ((i : ℝ) + 1)) n]
    have hsum_id : ∀ m : ℕ,
        (2 : ℝ) * ∑ i ∈ Finset.range m, (i : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        push_cast
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith [hsum_id n]
  · intro i j hij
    rw [linearDecreasingTarget_apply, linearDecreasingTarget_apply]
    have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    linarith
  · intro k
    rw [slowInverseWeight_apply, linearDecreasingTarget_apply, linearDecreasingTarget_apply]
    have heq : (((n : ℝ) + 1) / 2 - ((k : ℝ) + 1) -
        (((n : ℝ) + 1) / 2 - ((((k : ℕ) + 1 : ℕ) : ℝ) + 1))) / ν = 1 / ν := by
      push_cast
      ring
    refine ⟨heq, ?_⟩
    rw [heq]
    positivity

/-- Repaired sign-change property (Section 5.2): any non-zero self-equilibrated target stress
distribution must take both strictly positive and strictly negative values. -/
theorem isTargetStress_sign_change {n : ℕ} {τ : Fin n → ℝ} (htarget : IsTargetStress n τ)
    (hne : ∃ i : Fin n, τ i ≠ 0) :
    (∃ i : Fin n, 0 < τ i) ∧ (∃ i : Fin n, τ i < 0) := by
  have hsum : ∑ i ∈ Finset.univ, τ i = 0 := (isTargetStress_def n τ).mp htarget
  refine ⟨?_, ?_⟩
  · by_contra hno
    push Not at hno
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)), τ i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ hno i).mp hsum
    obtain ⟨i, hi⟩ := hne
    exact hi (hall i (Finset.mem_univ i))
  · by_contra hno
    push Not at hno
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)), τ i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hno i).mp hsum
    obtain ⟨i, hi⟩ := hne
    exact hi (hall i (Finset.mem_univ i))

/-- Repaired negative-weight criterion (Section 5.2): for `\nu > 0`, the slow-glue block weight
`slowInverseWeight ν τ k` is strictly negative if and only if `\tau` strictly increases across
interface `k` (`\tau_x^k < \tau_x^{k+1}`). -/
theorem slowInverseWeight_neg_iff {ν : ℝ} (hν : 0 < ν) {n : ℕ} (τ : Fin n → ℝ)
    (k : Fin (n - 1)) :
    slowInverseWeight ν τ k < 0 ↔ τ ⟨(k : ℕ), by omega⟩ < τ ⟨(k : ℕ) + 1, by omega⟩ := by
  rw [slowInverseWeight_apply, div_neg_iff]
  constructor
  · rintro (⟨_, hden⟩ | ⟨hnum, _⟩)
    · linarith
    · linarith
  · intro hlt
    exact Or.inr ⟨by linarith, hν⟩

end

end Papers.arxiv_2309_14001
