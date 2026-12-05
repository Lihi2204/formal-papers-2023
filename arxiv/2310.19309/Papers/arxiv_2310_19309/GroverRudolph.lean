module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debora Ramacciotti, Andreea-Iulia
   Lefterovici, Antonio F. Rotundo, "A simple quantum algorithm to efficiently prepare sparse
   states", arXiv:2310.19309, https://arxiv.org/abs/2310.19309. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Input
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2310_19309.MultiControlled
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Grover–Rudolph State Preparation Algorithm (Section 2)

Formalization of Section 2 (`sec:gr`, `eq:state_to_prepare`–`eq:layer_k`, `alg:gr`,
`alg:findAngles`, and the worked 3-qubit example `sec:example`, `main.tex:72-230`) of
Ramacciotti, Lefterovici, and Rotundo (`arXiv:2310.19309`).

## Main definitions

* `coarseGrainStep`, `coarseGrain`: recursive coarse-grained states `ψ^{(k)}` from
  `eq:coarse_grained_state` (`main.tex:86-88`).
* `grAngle`, `grPhase`: Grover–Rudolph rotation angles `θ^{(k)}_{i_1 … i_k}` and phases
  `φ^{(k)}_{i_1 … i_k}` from `eq:angles_phases` (`main.tex:100-106`).
* `AngleDict`, `ValidAngleDict`, `grLayerCircuit`, `groverRudolphCircuit`: dictionary-driven
  Grover–Rudolph circuit (`alg:gr`, `eq:layer_k`, `main.tex:111-141`) over `ElementaryGateSet`
  using `n` data qubits and `n - 1` reusable clean ancillas.
* `findAnglesLayer`, `findAngles`: dense angle dictionary construction (`alg:findAngles`,
  `main.tex:143-159`, including `k = 0`).
* `examplePsi`: the 3-qubit example state `√(1/3)|001⟩ + √(2/3)|110⟩` (`sec:example`,
  `main.tex:177-229`).

## Main results

* `sum_norm_sq_coarseGrain`, `card_support_coarseGrain_le`: norm preservation and sparsity
  monotonicity (`d_k ≤ d`) under coarse-graining (`main.tex:243`).
* `groverRudolphCircuit_eval_zero`: universal state-preparation correctness (`eq:state_to_prepare`)
  for any valid dictionary family `L` (both dense `findAngles` and sparse `findSparseAngles`).
* `groverRudolph_dense_gateCount_le`, `findAngles_totalEntries_lt`: `O(n 2^n)` quantum gate
  complexity and `O(2^n)` classical preprocessing complexity (`main.tex:161-171`).
* `examplePsi_norm`, `examplePsi_angles`, `examplePsi_groverRudolph_prepares`: complete
  verification of the worked 3-qubit example (`main.tex:177-229`).
-/

public section

namespace Papers.arxiv_2310_19309

open Cslib.Quantum Finset

/-! ### Coarse-grained states `ψ^{(k)}` (`eq:coarse_grained_state`) -/

/-- One coarse-graining step (`eq:coarse_grained_state`, `main.tex:86-88`):
`ψ^{(k)}_{x} = exp(i arg(ψ^{(k+1)}_{x0})) · √(|ψ^{(k+1)}_{x0}|^2 + |ψ^{(k+1)}_{x1}|^2)`. -/
noncomputable def coarseGrainStep {k : ℕ} (ψ : (Fin (k + 1) → Bool) → ℂ)
    (x : Fin k → Bool) : ℂ :=
  Complex.exp (Complex.I * Complex.arg (ψ (Fin.snoc x false))) *
    (Real.sqrt (‖ψ (Fin.snoc x false)‖ ^ 2 + ‖ψ (Fin.snoc x true)‖ ^ 2) : ℂ)

theorem coarseGrainStep_eq_exp_mul_sqrt {k : ℕ} (ψ : (Fin (k + 1) → Bool) → ℂ)
    (x : Fin k → Bool) :
    coarseGrainStep ψ x =
      Complex.exp (Complex.I * Complex.arg (ψ (Fin.snoc x false))) *
        (Real.sqrt (‖ψ (Fin.snoc x false)‖ ^ 2 + ‖ψ (Fin.snoc x true)‖ ^ 2) : ℂ) := by rfl

theorem norm_coarseGrainStep {k : ℕ} (ψ : (Fin (k + 1) → Bool) → ℂ) (x : Fin k → Bool) :
    ‖coarseGrainStep ψ x‖ =
      Real.sqrt (‖ψ (Fin.snoc x false)‖ ^ 2 + ‖ψ (Fin.snoc x true)‖ ^ 2) := by
  rw [coarseGrainStep, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem norm_sq_coarseGrainStep {k : ℕ} (ψ : (Fin (k + 1) → Bool) → ℂ) (x : Fin k → Bool) :
    ‖coarseGrainStep ψ x‖ ^ 2 =
      ‖ψ (Fin.snoc x false)‖ ^ 2 + ‖ψ (Fin.snoc x true)‖ ^ 2 := by
  rw [norm_coarseGrainStep, Real.sq_sqrt (by positivity)]

theorem coarseGrainStep_eq_zero_iff {k : ℕ} (ψ : (Fin (k + 1) → Bool) → ℂ) (x : Fin k → Bool) :
    coarseGrainStep ψ x = 0 ↔
      ψ (Fin.snoc x false) = 0 ∧ ψ (Fin.snoc x true) = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_coarseGrainStep]
  constructor
  · intro h
    have h0 : ‖ψ (Fin.snoc x false)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖ψ (Fin.snoc x true)‖]
    have h1 : ‖ψ (Fin.snoc x true)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖ψ (Fin.snoc x false)‖]
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h0), norm_eq_zero.mp (sq_eq_zero_iff.mp h1)⟩
  · rintro ⟨h0, h1⟩
    simp [h0, h1]

private lemma sum_fin_succ_bool {k : ℕ} {α : Type*} [AddCommMonoid α]
    (f : (Fin (k + 1) → Bool) → α) :
    ∑ y : Fin (k + 1) → Bool, f y =
      ∑ x : Fin k → Bool, (f (Fin.snoc x false) + f (Fin.snoc x true)) := by
  let e : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
    { toFun := fun y => (Fin.init y, y (Fin.last k))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun y => Fin.snoc_init_self y
      right_inv := fun ⟨x, b⟩ => by simp }
  rw [Fintype.sum_equiv e f (fun p => f (Fin.snoc p.1 p.2))
    (fun y => by simp [e, Fin.snoc_init_self]), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool, add_comm]

theorem sum_norm_sq_coarseGrainStep {k : ℕ} (ψ : (Fin (k + 1) → Bool) → ℂ) :
    ∑ x : Fin k → Bool, ‖coarseGrainStep ψ x‖ ^ 2 =
      ∑ y : Fin (k + 1) → Bool, ‖ψ y‖ ^ 2 := by
  rw [sum_fin_succ_bool]
  exact Finset.sum_congr rfl fun x _ => norm_sq_coarseGrainStep ψ x

/-- Sparsity monotonicity under one coarse-graining step (`main.tex:243`). -/
theorem card_support_coarseGrainStep_le {k : ℕ} (ψ : (Fin (k + 1) → Bool) → ℂ) :
    (Finset.univ.filter fun x : Fin k → Bool => coarseGrainStep ψ x ≠ 0).card ≤
      (Finset.univ.filter fun y : Fin (k + 1) → Bool => ψ y ≠ 0).card := by
  have hsub : (Finset.univ.filter fun x : Fin k → Bool => coarseGrainStep ψ x ≠ 0) ⊆
      (Finset.univ.filter fun y : Fin (k + 1) → Bool => ψ y ≠ 0).image Fin.init := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hne : ¬(ψ (Fin.snoc x false) = 0 ∧ ψ (Fin.snoc x true) = 0) :=
      (not_congr (coarseGrainStep_eq_zero_iff ψ x)).mp hx.2
    rw [not_and_or] at hne
    rw [Finset.mem_image]
    rcases hne with h0 | h1
    · exact ⟨Fin.snoc x false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, Fin.init_snoc _ _⟩
    · exact ⟨Fin.snoc x true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, Fin.init_snoc _ _⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Iterated coarse-grained state `ψ^{(k)}` (`k ≤ n`) of an `n`-qubit amplitude vector `ψ`
(`eq:coarse_grained_state`, `main.tex:84-91`). -/
noncomputable def coarseGrain {n : ℕ} (ψ : (Fin n → Bool) → ℂ) :
    ∀ (k : ℕ), k ≤ n → (Fin k → Bool) → ℂ
  | k, hk =>
    if h : k = n then
      fun x => ψ (fun i => x (i.cast h.symm))
    else
      coarseGrainStep (coarseGrain ψ (k + 1) (by omega))
termination_by k _ => n - k

theorem coarseGrain_self {n : ℕ} (ψ : (Fin n → Bool) → ℂ) :
    coarseGrain ψ n le_rfl = ψ := by
  rw [coarseGrain, dite_eq_left rfl]
  rfl

theorem coarseGrain_lt {n k : ℕ} (ψ : (Fin n → Bool) → ℂ) (hk : k < n) :
    coarseGrain ψ k (Nat.le_of_lt hk) = coarseGrainStep (coarseGrain ψ (k + 1) hk) := by
  rw [coarseGrain, dite_eq_right (Nat.ne_of_lt hk)]

/-- Every coarse-grained state `ψ^{(k)}` has the same `ℓ²`-norm as `ψ`. -/
theorem sum_norm_sq_coarseGrain {n : ℕ} (ψ : (Fin n → Bool) → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ∑ x : Fin k → Bool, ‖coarseGrain ψ k hk x‖ ^ 2 = ∑ y : Fin n → Bool, ‖ψ y‖ ^ 2 := by
  intro k hk
  induction hd : n - k generalizing k with
  | zero =>
    have hkn : k = n := by omega
    subst hkn
    rw [coarseGrain_self]
  | succ d ih =>
    have hlt : k < n := by omega
    rw [coarseGrain_lt ψ hlt, sum_norm_sq_coarseGrainStep, ih (k + 1) hlt (by omega)]

theorem norm_coarseGrain_zero {n : ℕ} (ψ : (Fin n → Bool) → ℂ) :
    ‖coarseGrain ψ 0 (Nat.zero_le n) Fin.elim0‖ = ‖(WithLp.toLp 2 ψ : Qubits n)‖ := by
  have hsq : ‖coarseGrain ψ 0 (Nat.zero_le n) Fin.elim0‖ ^ 2 =
      ‖(WithLp.toLp 2 ψ : Qubits n)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h0 := sum_norm_sq_coarseGrain ψ 0 (Nat.zero_le n)
    have huniv : ∑ x : Fin 0 → Bool, ‖coarseGrain ψ 0 (Nat.zero_le n) x‖ ^ 2 =
        ‖coarseGrain ψ 0 (Nat.zero_le n) Fin.elim0‖ ^ 2 := by
      have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim x Fin.elim0
      rw [huniq, Finset.sum_singleton]
    rw [← huniv, h0]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Sparsity bound (`main.tex:243`): every coarse-grained state `ψ^{(k)}` has at most as many
nonzero amplitudes as `ψ` (`d_k ≤ d`). -/
theorem card_support_coarseGrain_le {n : ℕ} (ψ : (Fin n → Bool) → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (Finset.univ.filter fun x : Fin k → Bool => coarseGrain ψ k hk x ≠ 0).card ≤
        (Finset.univ.filter fun y : Fin n → Bool => ψ y ≠ 0).card := by
  intro k hk
  induction hd : n - k generalizing k with
  | zero =>
    have hkn : k = n := by omega
    subst hkn
    rw [coarseGrain_self]
  | succ d ih =>
    have hlt : k < n := by omega
    rw [coarseGrain_lt ψ hlt]
    exact (card_support_coarseGrainStep_le _).trans (ih (k + 1) hlt (by omega))

/-! ### Grover–Rudolph angles and phases (`eq:angles_phases`, `eq:recursion`) -/

/-- Rotation angle `θ^{(k)}_x = 2 arccos(|ψ^{(k+1)}_{x0}| / |ψ^{(k)}_x|)` (`eq:angles_phases`,
`main.tex:102, 106`), set to `0` when `ψ^{(k)}_x = 0`. -/
noncomputable def grAngle {n k : ℕ} (ψ : (Fin n → Bool) → ℂ) (hk : k < n)
    (x : Fin k → Bool) : ℝ :=
  let r := ‖coarseGrain ψ k (Nat.le_of_lt hk) x‖
  if r = 0 then 0
  else 2 * Real.arccos (‖coarseGrain ψ (k + 1) hk (Fin.snoc x false)‖ / r)

/-- Phase angle `φ^{(k)}_x = arg(ψ^{(k+1)}_{x1}) - arg(ψ^{(k+1)}_{x0})` (`eq:angles_phases`,
`main.tex:103`), set to `0` when `ψ^{(k)}_x = 0`. -/
noncomputable def grPhase {n k : ℕ} (ψ : (Fin n → Bool) → ℂ) (hk : k < n)
    (x : Fin k → Bool) : ℝ :=
  if coarseGrain ψ k (Nat.le_of_lt hk) x = 0 then 0
  else
    Complex.arg (coarseGrain ψ (k + 1) hk (Fin.snoc x true)) -
      Complex.arg (coarseGrain ψ (k + 1) hk (Fin.snoc x false))

/-- Exact `|0⟩`-branch recursion identity (`eq:recursion`, `main.tex:94-98`):
`ψ^{(k)}_x · cos(θ^{(k)}_x / 2) = ψ^{(k+1)}_{x0}`. -/
theorem coarseGrain_mul_cos_grAngle {n k : ℕ} (ψ : (Fin n → Bool) → ℂ) (hk : k < n)
    (x : Fin k → Bool) :
    coarseGrain ψ k (Nat.le_of_lt hk) x * (Real.cos (grAngle ψ hk x / 2) : ℂ) =
      coarseGrain ψ (k + 1) hk (Fin.snoc x false) := by
  set a := coarseGrain ψ (k + 1) hk (Fin.snoc x false)
  set b := coarseGrain ψ (k + 1) hk (Fin.snoc x true)
  set c := coarseGrain ψ k (Nat.le_of_lt hk) x
  have hc_def : c = coarseGrainStep (coarseGrain ψ (k + 1) hk) x := by
    simp only [c, coarseGrain_lt ψ hk]
  by_cases hc : c = 0
  · have ha : a = 0 := ((coarseGrainStep_eq_zero_iff _ x).mp (hc_def ▸ hc)).1
    simp [hc, ha]
  · have hr_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hr_ne : ‖c‖ ≠ 0 := ne_of_gt hr_pos
    have hr_eq : ‖c‖ = Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      rw [hc_def, norm_coarseGrainStep]
    have ha_le : ‖a‖ ≤ ‖c‖ := by
      rw [hr_eq]
      exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖b‖])
    have hdiv_nonneg : 0 ≤ ‖a‖ / ‖c‖ := div_nonneg (norm_nonneg _) (le_of_lt hr_pos)
    have hdiv_le_one : ‖a‖ / ‖c‖ ≤ 1 := (div_le_one hr_pos).mpr ha_le
    have hcos : Real.cos (grAngle ψ hk x / 2) = ‖a‖ / ‖c‖ := by
      simp only [grAngle, show ‖coarseGrain ψ k (Nat.le_of_lt hk) x‖ = ‖c‖ from rfl,
        hr_ne, ↓reduceIte]
      rw [mul_div_cancel_left₀ _ (by norm_num)]
      exact Real.cos_arccos (by linarith) hdiv_le_one
    have hc_polar : c = Complex.exp (Complex.I * Complex.arg a) * (‖c‖ : ℂ) := by
      conv_lhs => rw [hc_def, coarseGrainStep]
      rw [← hr_eq]
    have hcancel : (‖c‖ : ℂ) * ((‖a‖ / ‖c‖ : ℝ) : ℂ) = (‖a‖ : ℂ) := by
      push_cast
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_ne)
    rw [hcos]
    calc c * ((‖a‖ / ‖c‖ : ℝ) : ℂ)
        = Complex.exp (Complex.I * Complex.arg a) * (‖c‖ : ℂ) * ((‖a‖ / ‖c‖ : ℝ) : ℂ) := by
          conv_lhs => arg 1; rw [hc_polar]
      _ = Complex.exp (Complex.I * Complex.arg a) * ((‖c‖ : ℂ) * ((‖a‖ / ‖c‖ : ℝ) : ℂ)) := by
          ring
      _ = (‖a‖ : ℂ) * Complex.exp (Complex.arg a * Complex.I) := by
          rw [hcancel, mul_comm Complex.I, mul_comm]
      _ = a := Complex.norm_mul_exp_arg_mul_I a

/-- Exact `|1⟩`-branch recursion identity (`eq:recursion`, `main.tex:94-98`):
`ψ^{(k)}_x · exp(i φ^{(k)}_x) · sin(θ^{(k)}_x / 2) = ψ^{(k+1)}_{x1}`. -/
theorem coarseGrain_mul_exp_sin_grAngle {n k : ℕ} (ψ : (Fin n → Bool) → ℂ) (hk : k < n)
    (x : Fin k → Bool) :
    coarseGrain ψ k (Nat.le_of_lt hk) x *
        (Complex.exp (Complex.I * grPhase ψ hk x) * (Real.sin (grAngle ψ hk x / 2) : ℂ)) =
      coarseGrain ψ (k + 1) hk (Fin.snoc x true) := by
  set a := coarseGrain ψ (k + 1) hk (Fin.snoc x false)
  set b := coarseGrain ψ (k + 1) hk (Fin.snoc x true)
  set c := coarseGrain ψ k (Nat.le_of_lt hk) x
  have hc_def : c = coarseGrainStep (coarseGrain ψ (k + 1) hk) x := by
    simp only [c, coarseGrain_lt ψ hk]
  by_cases hc : c = 0
  · have hb : b = 0 := ((coarseGrainStep_eq_zero_iff _ x).mp (hc_def ▸ hc)).2
    simp [hc, hb]
  · have hr_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hr_ne : ‖c‖ ≠ 0 := ne_of_gt hr_pos
    have hr_sq : ‖c‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [hc_def, norm_sq_coarseGrainStep]
    have hr_eq : ‖c‖ = Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      rw [hc_def, norm_coarseGrainStep]
    have hsin : Real.sin (grAngle ψ hk x / 2) = ‖b‖ / ‖c‖ := by
      simp only [grAngle, show ‖coarseGrain ψ k (Nat.le_of_lt hk) x‖ = ‖c‖ from rfl,
        hr_ne, ↓reduceIte]
      rw [mul_div_cancel_left₀ _ (by norm_num), Real.sin_arccos]
      have h1 : 1 - (‖a‖ / ‖c‖) ^ 2 = (‖b‖ / ‖c‖) ^ 2 := by
        field_simp
        linarith [hr_sq]
      rw [h1, Real.sqrt_sq (div_nonneg (norm_nonneg _) (le_of_lt hr_pos))]
    have hphi : grPhase ψ hk x = Complex.arg b - Complex.arg a := by
      simp only [grPhase, show coarseGrain ψ k (Nat.le_of_lt hk) x = c from rfl, hc, ↓reduceIte]
      rfl
    have hc_polar : c = Complex.exp (Complex.I * Complex.arg a) * (‖c‖ : ℂ) := by
      conv_lhs => rw [hc_def, coarseGrainStep]
      rw [← hr_eq]
    have hexp : Complex.exp (Complex.I * Complex.arg a) *
        Complex.exp (Complex.I * ((Complex.arg b - Complex.arg a : ℝ) : ℂ)) =
        Complex.exp (Complex.arg b * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hcancel : (‖c‖ : ℂ) * ((‖b‖ / ‖c‖ : ℝ) : ℂ) = (‖b‖ : ℂ) := by
      push_cast
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_ne)
    rw [hsin, hphi]
    calc c * (Complex.exp (Complex.I * ((Complex.arg b - Complex.arg a : ℝ) : ℂ)) *
              ((‖b‖ / ‖c‖ : ℝ) : ℂ))
        = Complex.exp (Complex.I * Complex.arg a) * (‖c‖ : ℂ) *
            (Complex.exp (Complex.I * ((Complex.arg b - Complex.arg a : ℝ) : ℂ)) *
              ((‖b‖ / ‖c‖ : ℝ) : ℂ)) := by conv_lhs => arg 1; rw [hc_polar]
      _ = (Complex.exp (Complex.I * Complex.arg a) *
            Complex.exp (Complex.I * ((Complex.arg b - Complex.arg a : ℝ) : ℂ))) *
            ((‖c‖ : ℂ) * ((‖b‖ / ‖c‖ : ℝ) : ℂ)) := by ring
      _ = (‖b‖ : ℂ) * Complex.exp (Complex.arg b * Complex.I) := by
            rw [hexp, hcancel, mul_comm]
      _ = b := Complex.norm_mul_exp_arg_mul_I b

/-! ### Grover–Rudolph circuit construction (`alg:gr`, `eq:layer_k`) -/

/-- Total qubits for the `n`-qubit Grover–Rudolph circuit: `n` data qubits and `n - 1`
clean reusable work ancillas. -/
abbrev grWires (n : ℕ) : ℕ := n + (n - 1)

/-- Embedding of the `n` data qubits into wires `0, …, n - 1` of `grWires n`. -/
def grDataEmb (n : ℕ) : Fin n ↪ Fin (grWires n) :=
  ⟨fun i => ⟨i.val, by dsimp only [grWires]; omega⟩,
    fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

theorem grDataEmb_apply_val (n : ℕ) (i : Fin n) : (grDataEmb n i).val = i.val := by rfl

/-- Embedding of the `k` control qubits (`0, …, k - 1`) for layer `k < n`. -/
def grPrefixEmb (n k : ℕ) (hk : k < n) : Fin k ↪ Fin (grWires n) :=
  ⟨fun i => ⟨i.val, by dsimp only [grWires]; omega⟩,
    fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Target qubit `k` for layer `k < n`. -/
def grTargetWire (n k : ℕ) (hk : k < n) : Fin (grWires n) :=
  ⟨k, by dsimp only [grWires]; omega⟩

/-- Embedding of the `k - 1` work ancillas for layer `k < n` into wires `n, …, n + (k - 1) - 1`. -/
def grAncEmb (n k : ℕ) (hk : k < n) : Fin (k - 1) ↪ Fin (grWires n) :=
  ⟨fun j => ⟨n + j.val, by dsimp only [grWires]; omega⟩,
    fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

theorem grPrefixEmb_ne_target (n k : ℕ) (hk : k < n) (i : Fin k) :
    grPrefixEmb n k hk i ≠ grTargetWire n k hk := by
  intro h
  have := congrArg Fin.val h
  change i.val = k at this
  omega

theorem grAncEmb_ne_target (n k : ℕ) (hk : k < n) (j : Fin (k - 1)) :
    grAncEmb n k hk j ≠ grTargetWire n k hk := by
  intro h
  have := congrArg Fin.val h
  change n + j.val = k at this
  omega

theorem grPrefixEmb_ne_anc (n k : ℕ) (hk : k < n) (i : Fin k) (j : Fin (k - 1)) :
    grPrefixEmb n k hk i ≠ grAncEmb n k hk j := by
  intro h
  have := congrArg Fin.val h
  change i.val = n + j.val at this
  omega

/-- Dictionary `L_k` mapping `k`-bit control strings to `(θ, φ)` pairs (`main.tex:118-120`). -/
abbrev AngleDict (k : ℕ) := List ((Fin k → Bool) × ℝ × ℝ)

/-- Validity predicate for a layer-`k` dictionary `L` with respect to target state `ψ`:
distinct control keys, and every nonzero coarse-grained amplitude `ψ^{(k)}_x ≠ 0` has an entry
`(x, θ, φ) ∈ L` satisfying both single-step recursion equations (`eq:recursion`). -/
def ValidAngleDict {n k : ℕ} (ψ : (Fin n → Bool) → ℂ) (hk : k < n) (L : AngleDict k) : Prop :=
  (L.map Prod.fst).Nodup ∧
    ∀ x : Fin k → Bool, coarseGrain ψ k (Nat.le_of_lt hk) x ≠ 0 →
      ∃ θ φ : ℝ, (x, (θ, φ)) ∈ L ∧
        coarseGrain ψ k (Nat.le_of_lt hk) x * (Real.cos (θ / 2) : ℂ) =
          coarseGrain ψ (k + 1) hk (Fin.snoc x false) ∧
        coarseGrain ψ k (Nat.le_of_lt hk) x *
            (Complex.exp (Complex.I * φ) * (Real.sin (θ / 2) : ℂ)) =
          coarseGrain ψ (k + 1) hk (Fin.snoc x true)

theorem ValidAngleDict.intro {n k : ℕ} {ψ : (Fin n → Bool) → ℂ} {hk : k < n} {L : AngleDict k}
    (hnd : (L.map Prod.fst).Nodup)
    (hmem : ∀ x : Fin k → Bool, coarseGrain ψ k (Nat.le_of_lt hk) x ≠ 0 →
      ∃ θ φ : ℝ, (x, (θ, φ)) ∈ L ∧
        coarseGrain ψ k (Nat.le_of_lt hk) x * (Real.cos (θ / 2) : ℂ) =
          coarseGrain ψ (k + 1) hk (Fin.snoc x false) ∧
        coarseGrain ψ k (Nat.le_of_lt hk) x *
            (Complex.exp (Complex.I * φ) * (Real.sin (θ / 2) : ℂ)) =
          coarseGrain ψ (k + 1) hk (Fin.snoc x true)) :
    ValidAngleDict ψ hk L :=
  ⟨hnd, hmem⟩

/-- Layer-`k` circuit `U_k` (`eq:layer_k`, `alg:gr`, `main.tex:112, 130-135`) built from
dictionary `L : AngleDict k` over `ElementaryGateSet`. -/
noncomputable def grLayerCircuit (n k : ℕ) (hk : k < n) (L : AngleDict k) :
    Circuit (grWires n) :=
  L.flatMap fun entry =>
    multiCtrlPhaseRyCircuit k (grPrefixEmb n k hk) (grTargetWire n k hk) (grAncEmb n k hk)
      (grPrefixEmb_ne_target n k hk) (grAncEmb_ne_target n k hk) (grPrefixEmb_ne_anc n k hk)
      entry.1 entry.2.1 entry.2.2

/-- Prefix of the Grover–Rudolph circuit executing layers `0, 1, …, m - 1` (`m ≤ n`). -/
noncomputable def groverRudolphPrefix (n : ℕ)
    (L : ∀ k : ℕ, k < n → AngleDict k) : ∀ (m : ℕ), m ≤ n → Circuit (grWires n)
  | 0, _ => []
  | m + 1, hm =>
    groverRudolphPrefix n L m (by omega) ++ grLayerCircuit n m hm (L m hm)

/-- Complete `n`-qubit Grover–Rudolph circuit (`alg:gr`, `main.tex:123-141`) driven by angle
dictionaries `L_0, …, L_{n-1}`. -/
noncomputable def groverRudolphCircuit (n : ℕ)
    (L : ∀ k : ℕ, k < n → AngleDict k) : Circuit (grWires n) :=
  groverRudolphPrefix n L n le_rfl

private lemma grLayerCircuit_cons (n k : ℕ) (hk : k < n)
    (entry : (Fin k → Bool) × ℝ × ℝ) (L : AngleDict k) :
    grLayerCircuit n k hk (entry :: L) =
      multiCtrlPhaseRyCircuit k (grPrefixEmb n k hk) (grTargetWire n k hk) (grAncEmb n k hk)
        (grPrefixEmb_ne_target n k hk) (grAncEmb_ne_target n k hk) (grPrefixEmb_ne_anc n k hk)
        entry.1 entry.2.1 entry.2.2 ++ grLayerCircuit n k hk L := rfl

theorem grLayerCircuit_isOver (n k : ℕ) (hk : k < n) (L : AngleDict k) :
    (grLayerCircuit n k hk L).IsOver ElementaryGateSet := by
  induction L with
  | nil => intro _ h; exact (List.not_mem_nil h).elim
  | cons entry L ih =>
    rw [grLayerCircuit_cons]
    exact isOver_elementary_append (multiCtrlPhaseRyCircuit_isOver k _ _ _ _ _ _ _ _ _) ih

theorem groverRudolphCircuit_isOver (n : ℕ) (L : ∀ k : ℕ, k < n → AngleDict k) :
    (groverRudolphCircuit n L).IsOver ElementaryGateSet := by
  have hpref : ∀ (m : ℕ) (hm : m ≤ n),
      (groverRudolphPrefix n L m hm).IsOver ElementaryGateSet := by
    intro m hm
    induction m with
    | zero => intro _ h; exact (List.not_mem_nil h).elim
    | succ m ih =>
      rw [groverRudolphPrefix]
      exact isOver_elementary_append (ih (by omega)) (grLayerCircuit_isOver n m hm (L m hm))
  exact hpref n le_rfl

/-- Prefix basis state `|x⟩ |0^{n - k}⟩ |0^{n - 1}_anc⟩` in `Fin (grWires n) → Bool`. -/
def grBasis (n k : ℕ) (_hk : k ≤ n) (x : Fin k → Bool) : Fin (grWires n) → Bool :=
  fun q => if h : q.val < k then x ⟨q.val, h⟩ else false

private lemma grBasis_prefix {n k : ℕ} (hk : k < n) (x : Fin k → Bool) (i : Fin k) :
    grBasis n k (Nat.le_of_lt hk) x (grPrefixEmb n k hk i) = x i := by
  rw [grBasis, dite_eq_left (show (grPrefixEmb n k hk i).val < k from i.isLt)]
  rfl

private lemma grBasis_target {n k : ℕ} (hk : k < n) (x : Fin k → Bool) :
    grBasis n k (Nat.le_of_lt hk) x (grTargetWire n k hk) = false := by
  simp [grBasis, grTargetWire]

private lemma grBasis_anc {n k : ℕ} (hk : k < n) (x : Fin k → Bool) (j : Fin (k - 1)) :
    grBasis n k (Nat.le_of_lt hk) x (grAncEmb n k hk j) = false := by
  have h : ¬((grAncEmb n k hk j).val < k) := by change ¬(n + j.val < k); omega
  rw [grBasis, dite_eq_right h]

private lemma update_grBasis_target {n k : ℕ} (hk : k < n) (x : Fin k → Bool) (b : Bool) :
    Function.update (grBasis n k (Nat.le_of_lt hk) x) (grTargetWire n k hk) b =
      grBasis n (k + 1) hk (Fin.snoc x b) := by
  funext q
  by_cases hqk : q = grTargetWire n k hk
  · subst hqk
    rw [Function.update_self, grBasis, dite_eq_left (by simp [grTargetWire])]
    have hlast : (⟨(grTargetWire n k hk).val, by simp [grTargetWire]⟩ : Fin (k + 1)) =
        Fin.last k := Fin.ext rfl
    rw [hlast, Fin.snoc_last]
  · rw [Function.update_of_ne hqk, grBasis, grBasis]
    have hqne : q.val ≠ k := fun h => hqk (Fin.ext h)
    by_cases hlt : q.val < k
    · rw [dite_eq_left hlt, dite_eq_left (by omega)]
      have hcast : (⟨q.val, by omega⟩ : Fin (k + 1)) = (⟨q.val, hlt⟩ : Fin k).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
    · rw [dite_eq_right hlt, dite_eq_right (by omega)]

private lemma grBasis_zero_eq_false (n : ℕ) :
    grBasis n 0 (Nat.zero_le n) Fin.elim0 = fun _ => false := by
  funext q; simp [grBasis]

private lemma grBasis_self_eq_glue (n : ℕ) (x : Fin n → Bool) :
    grBasis n n le_rfl x = glue (grDataEmb n) x (fun _ => false) := by
  funext q
  by_cases hq : q.val < n
  · have heq : q = grDataEmb n ⟨q.val, hq⟩ := Fin.ext rfl
    rw [grBasis, dite_eq_left hq]
    conv_rhs => rw [heq, glue_apply_emb]
  · rw [grBasis, dite_eq_right hq, glue_of_not]
    intro i hi
    have := congrArg Fin.val hi
    change i.val = q.val at this
    omega

private lemma eval_grLayerCircuit_notMem {n k : ℕ} (hk : k < n) (L : AngleDict k)
    (x : Fin k → Bool) (b : Bool) (hnot : x ∉ L.map Prod.fst) :
    (grLayerCircuit n k hk L).eval (ket (grBasis n (k + 1) hk (Fin.snoc x b))) =
      ket (grBasis n (k + 1) hk (Fin.snoc x b)) := by
  induction L with
  | nil => simp [grLayerCircuit]
  | cons entry L ih =>
    rw [List.map_cons, List.mem_cons, not_or] at hnot
    rw [grLayerCircuit_cons, Circuit.eval_append]
    have hanc : ∀ j, grBasis n (k + 1) hk (Fin.snoc x b) (grAncEmb n k hk j) = false := by
      intro j; rw [← update_grBasis_target hk x b,
        Function.update_of_ne (grAncEmb_ne_target n k hk j), grBasis_anc]
    rw [multiCtrlPhaseRyCircuit_eval_ket _ _ _ _ _ _ _ _ _ _ _ hanc]
    have hne : ¬∀ i : Fin k,
        grBasis n (k + 1) hk (Fin.snoc x b) (grPrefixEmb n k hk i) = entry.1 i := by
      intro hall
      apply hnot.1
      funext i
      have hi := hall i
      rw [← update_grBasis_target hk x b,
        Function.update_of_ne (grPrefixEmb_ne_target n k hk i), grBasis_prefix] at hi
      exact hi
    rw [ite_eq_right hne]
    exact ih hnot.2

private lemma eval_grLayerCircuit_mem {n k : ℕ} (hk : k < n) (L : AngleDict k)
    (hnd : (L.map Prod.fst).Nodup) {x : Fin k → Bool} {θ φ : ℝ} (hmem : (x, (θ, φ)) ∈ L) :
    (grLayerCircuit n k hk L).eval (ket (grBasis n k (Nat.le_of_lt hk) x)) =
      (Real.cos (θ / 2) : ℂ) • ket (grBasis n (k + 1) hk (Fin.snoc x false)) +
        (Complex.exp (Complex.I * φ) * (Real.sin (θ / 2) : ℂ)) •
          ket (grBasis n (k + 1) hk (Fin.snoc x true)) := by
  induction L with
  | nil => exact (List.not_mem_nil hmem).elim
  | cons entry L ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [grLayerCircuit_cons, Circuit.eval_append]
    rcases List.mem_cons.mp hmem with rfl | htail
    · rw [multiCtrlPhaseRyCircuit_eval_ket _ _ _ _ _ _ _ _ _ _ _ (grBasis_anc hk x)]
      have hall : ∀ i : Fin k,
          grBasis n k (Nat.le_of_lt hk) x (grPrefixEmb n k hk i) = x i := grBasis_prefix hk x
      rw [ite_eq_left hall, eval_place1_ket, grBasis_target hk x, update_grBasis_target hk x false,
        update_grBasis_target hk x true]
      simp only [gatePhaseRy_apply, map_add, map_smul]
      rw [eval_grLayerCircuit_notMem hk L x false hnd.1,
        eval_grLayerCircuit_notMem hk L x true hnd.1]
    · have hne_key : x ≠ entry.1 := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem htail)
      rw [multiCtrlPhaseRyCircuit_eval_ket _ _ _ _ _ _ _ _ _ _ _ (grBasis_anc hk x)]
      have hne : ¬∀ i : Fin k,
          grBasis n k (Nat.le_of_lt hk) x (grPrefixEmb n k hk i) = entry.1 i := by
        intro hall
        exact hne_key (funext fun i => by simpa [grBasis_prefix] using hall i)
      rw [ite_eq_right hne]
      exact ih hnd.2 htail

/-- Layer-`k` state transformation (`eq:recursion`, `eq:layer_k`): applying `grLayerCircuit`
with any valid dictionary `L` maps the `k`-th coarse-grained superposition to the `(k + 1)`-th. -/
theorem grLayerCircuit_eval_coarseGrain {n k : ℕ} (ψ : (Fin n → Bool) → ℂ) (hk : k < n)
    {L : AngleDict k} (hL : ValidAngleDict ψ hk L) :
    (grLayerCircuit n k hk L).eval
        (∑ x : Fin k → Bool,
          coarseGrain ψ k (Nat.le_of_lt hk) x • ket (grBasis n k (Nat.le_of_lt hk) x)) =
      ∑ y : Fin (k + 1) → Bool,
        coarseGrain ψ (k + 1) hk y • ket (grBasis n (k + 1) hk y) := by
  rw [map_sum, sum_fin_succ_bool]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul]
  by_cases hx : coarseGrain ψ k (Nat.le_of_lt hk) x = 0
  · have hzero : coarseGrain ψ (k + 1) hk (Fin.snoc x false) = 0 ∧
        coarseGrain ψ (k + 1) hk (Fin.snoc x true) = 0 :=
      (coarseGrainStep_eq_zero_iff _ x).mp (coarseGrain_lt ψ hk ▸ hx)
    simp [hx, hzero.1, hzero.2]
  · obtain ⟨θ, φ, hmem, h0, h1⟩ := hL.2 x hx
    rw [eval_grLayerCircuit_mem hk L hL.1 hmem, smul_add, smul_smul, smul_smul, h0, h1]

private lemma groverRudolphPrefix_eval_coarseGrain {n : ℕ} (ψ : (Fin n → Bool) → ℂ)
    (L : ∀ k : ℕ, k < n → AngleDict k) (hL : ∀ k (hk : k < n), ValidAngleDict ψ hk (L k hk)) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (groverRudolphPrefix n L m hm).eval
          (coarseGrain ψ 0 (Nat.zero_le n) Fin.elim0 • ket (fun _ => false)) =
        ∑ x : Fin m → Bool, coarseGrain ψ m hm x • ket (grBasis n m hm x)
  | 0, _ => by
    rw [groverRudolphPrefix, Circuit.eval_nil]
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    rw [huniq, Finset.sum_singleton, grBasis_zero_eq_false]
  | m + 1, hm => by
    rw [groverRudolphPrefix, Circuit.eval_append,
      groverRudolphPrefix_eval_coarseGrain ψ L hL m (by omega),
      grLayerCircuit_eval_coarseGrain ψ hm (hL m hm)]

/-- **Main correctness theorem of Grover–Rudolph (`eq:state_to_prepare`, `alg:gr`,
`main.tex:78-80, 123-141`)**: for every nonzero amplitude vector `ψ : (Fin n → Bool) → ℂ` and
every valid dictionary family `L` (including both dense `findAngles` and sparse
`findSparseAngles`), `groverRudolphCircuit n L` prepares `(e^{iθ} / ‖ψ‖) |ψ⟩` on the `n` data
qubits with all `n - 1` ancillas cleanly restored to `|0⟩`, where
`θ = -arg(ψ^{(0)}_∅)`. -/
theorem groverRudolphCircuit_eval_zero {n : ℕ} {ψ : (Fin n → Bool) → ℂ}
    (hψ : WithLp.toLp 2 ψ ≠ (0 : Qubits n))
    (L : ∀ k : ℕ, k < n → AngleDict k) (hL : ∀ k (hk : k < n), ValidAngleDict ψ hk (L k hk)) :
    let θ₀ : ℝ := -Complex.arg (coarseGrain ψ 0 (Nat.zero_le n) Fin.elim0)
    (groverRudolphCircuit n L).eval (ket (fun _ => false)) =
      embedState (grDataEmb n) (fun _ => false)
        ((Complex.exp (Complex.I * θ₀) / (‖(WithLp.toLp 2 ψ : Qubits n)‖ : ℂ)) •
          WithLp.toLp 2 ψ) := by
  dsimp only
  set c₀ := coarseGrain ψ 0 (Nat.zero_le n) Fin.elim0
  have hnorm_pos : 0 < ‖(WithLp.toLp 2 ψ : Qubits n)‖ := norm_pos_iff.mpr hψ
  have hc₀_norm : ‖c₀‖ = ‖(WithLp.toLp 2 ψ : Qubits n)‖ := norm_coarseGrain_zero ψ
  have hc₀_ne : c₀ ≠ 0 := norm_ne_zero_iff.mp (hc₀_norm ▸ ne_of_gt hnorm_pos)
  have hinv : c₀⁻¹ = Complex.exp (Complex.I * ((-Complex.arg c₀ : ℝ) : ℂ)) /
      (‖(WithLp.toLp 2 ψ : Qubits n)‖ : ℂ) := by
    have hpolar := Complex.norm_mul_exp_arg_mul_I c₀
    have hmul : c₀ * (Complex.exp (Complex.I * ((-Complex.arg c₀ : ℝ) : ℂ)) /
        (‖(WithLp.toLp 2 ψ : Qubits n)‖ : ℂ)) = 1 := by
      conv_lhs => arg 1; rw [← hpolar, hc₀_norm]
      have hexp : Complex.exp (Complex.arg c₀ * Complex.I) *
          Complex.exp (Complex.I * ((-Complex.arg c₀ : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        have h0 : (Complex.arg c₀ : ℂ) * Complex.I +
            Complex.I * ((-Complex.arg c₀ : ℝ) : ℂ) = 0 := by push_cast; ring
        rw [h0, Complex.exp_zero]
      have hne : (‖(WithLp.toLp 2 ψ : Qubits n)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos)
      calc (‖(WithLp.toLp 2 ψ : Qubits n)‖ : ℂ) * Complex.exp (Complex.arg c₀ * Complex.I) *
              (Complex.exp (Complex.I * ((-Complex.arg c₀ : ℝ) : ℂ)) /
                (‖(WithLp.toLp 2 ψ : Qubits n)‖ : ℂ))
          = ((‖(WithLp.toLp 2 ψ : Qubits n)‖ : ℂ) / (‖(WithLp.toLp 2 ψ : Qubits n)‖ : ℂ)) *
              (Complex.exp (Complex.arg c₀ * Complex.I) *
                Complex.exp (Complex.I * ((-Complex.arg c₀ : ℝ) : ℂ))) := by ring
        _ = 1 := by rw [div_self hne, hexp, mul_one]
    exact inv_eq_of_mul_eq_one_right hmul
  have hstep := groverRudolphPrefix_eval_coarseGrain ψ L hL n le_rfl
  have hket : ket (fun _ : Fin (grWires n) => false) =
      c₀⁻¹ • (c₀ • ket (fun _ : Fin (grWires n) => false)) := by
    rw [smul_smul, inv_mul_cancel₀ hc₀_ne, one_smul]
  rw [groverRudolphCircuit, hket, map_smul, hstep, hinv, map_smul, embedState_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coarseGrain_self, grBasis_self_eq_glue]

/-! ### Layer-by-layer gate-count bounds for arbitrary dictionaries `L` -/

theorem grLayerCircuit_toffoliCount (n k : ℕ) (hk : k < n) (L : AngleDict k) :
    toffoliCount (grLayerCircuit n k hk L) =
      L.length * (if k ≤ 1 then 0 else 2 * (k - 1)) := by
  induction L with
  | nil => simp [grLayerCircuit]
  | cons entry L ih =>
    rw [grLayerCircuit_cons, toffoliCount_append,
      multiCtrlPhaseRyCircuit_toffoliCount, ih, List.length_cons]
    ring

theorem grLayerCircuit_cnotCount (n k : ℕ) (hk : k < n) (L : AngleDict k) :
    cnotCount (grLayerCircuit n k hk L) =
      L.length * (if k = 0 then 0 else 2) := by
  induction L with
  | nil => simp [grLayerCircuit]
  | cons entry L ih =>
    rw [grLayerCircuit_cons, cnotCount_append,
      multiCtrlPhaseRyCircuit_cnotCount, ih, List.length_cons]
    ring

theorem grLayerCircuit_oneQubitCount_le (n k : ℕ) (hk : k < n) (L : AngleDict k) :
    oneQubitCount (grLayerCircuit n k hk L) ≤
      L.length * (if k = 0 then 1 else 4 + 2 * k) := by
  induction L with
  | nil => simp [grLayerCircuit]
  | cons entry L ih =>
    rw [grLayerCircuit_cons, oneQubitCount_append,
      multiCtrlPhaseRyCircuit_oneQubitCount, List.length_cons]
    have h1 : (if k = 0 then 1 else 4 + 2 * (k - hammingWeight entry.1)) ≤
        if k = 0 then 1 else 4 + 2 * k := by
      split_ifs
      · exact le_rfl
      · have := Nat.sub_le k (hammingWeight entry.1); omega
    nlinarith

theorem grLayerCircuit_length_le (n k : ℕ) (hk : k < n) (L : AngleDict k) :
    (grLayerCircuit n k hk L).length ≤ L.length * (4 * k + 6) := by
  rw [length_eq_counts_of_isOver_elementary (grLayerCircuit_isOver n k hk L),
    grLayerCircuit_toffoliCount, grLayerCircuit_cnotCount]
  have h1 := grLayerCircuit_oneQubitCount_le n k hk L
  have hT : (if k ≤ 1 then 0 else 2 * (k - 1)) ≤ 2 * k := by split_ifs <;> omega
  have hC : (if k = 0 then 0 else 2) ≤ 2 := by split_ifs <;> omega
  have hO : (if k = 0 then 1 else 4 + 2 * k) ≤ 2 * k + 4 := by split_ifs <;> omega
  have hT' : L.length * (if k ≤ 1 then 0 else 2 * (k - 1)) ≤ L.length * (2 * k) :=
    Nat.mul_le_mul_left _ hT
  have hC' : L.length * (if k = 0 then 0 else 2) ≤ L.length * 2 :=
    Nat.mul_le_mul_left _ hC
  have hO' : oneQubitCount (grLayerCircuit n k hk L) ≤ L.length * (2 * k + 4) :=
    h1.trans (Nat.mul_le_mul_left _ hO)
  nlinarith

theorem groverRudolphPrefix_length_eq_sum (n : ℕ) (L : ∀ k : ℕ, k < n → AngleDict k) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (groverRudolphPrefix n L m hm).length =
        ∑ k ∈ Finset.range m,
          if hk : k < n then (grLayerCircuit n k hk (L k hk)).length else 0
  | 0, _ => by simp [groverRudolphPrefix]
  | m + 1, hm => by
    rw [groverRudolphPrefix, List.length_append, groverRudolphPrefix_length_eq_sum n L m (by omega),
      Finset.sum_range_succ, dite_eq_left (show m < n from hm)]

theorem groverRudolphCircuit_length_eq_sum (n : ℕ) (L : ∀ k : ℕ, k < n → AngleDict k) :
    (groverRudolphCircuit n L).length =
      ∑ k ∈ Finset.range n,
        if hk : k < n then (grLayerCircuit n k hk (L k hk)).length else 0 :=
  groverRudolphPrefix_length_eq_sum n L n le_rfl

private lemma groverRudolphPrefix_toffoliCount_eq_sum (n : ℕ)
    (L : ∀ k : ℕ, k < n → AngleDict k) :
    ∀ (m : ℕ) (hm : m ≤ n),
      toffoliCount (groverRudolphPrefix n L m hm) =
        ∑ k ∈ Finset.range m,
          if hk : k < n then toffoliCount (grLayerCircuit n k hk (L k hk)) else 0
  | 0, _ => by simp [groverRudolphPrefix]
  | m + 1, hm => by
    rw [groverRudolphPrefix, toffoliCount_append,
      groverRudolphPrefix_toffoliCount_eq_sum n L m (by omega), Finset.sum_range_succ,
      dite_eq_left (show m < n from hm)]

theorem groverRudolphCircuit_toffoliCount_eq_sum (n : ℕ) (L : ∀ k : ℕ, k < n → AngleDict k) :
    toffoliCount (groverRudolphCircuit n L) =
      ∑ k ∈ Finset.range n,
        if hk : k < n then toffoliCount (grLayerCircuit n k hk (L k hk)) else 0 :=
  groverRudolphPrefix_toffoliCount_eq_sum n L n le_rfl

private lemma groverRudolphPrefix_cnotCount_eq_sum (n : ℕ)
    (L : ∀ k : ℕ, k < n → AngleDict k) :
    ∀ (m : ℕ) (hm : m ≤ n),
      cnotCount (groverRudolphPrefix n L m hm) =
        ∑ k ∈ Finset.range m,
          if hk : k < n then cnotCount (grLayerCircuit n k hk (L k hk)) else 0
  | 0, _ => by simp [groverRudolphPrefix]
  | m + 1, hm => by
    rw [groverRudolphPrefix, cnotCount_append,
      groverRudolphPrefix_cnotCount_eq_sum n L m (by omega), Finset.sum_range_succ,
      dite_eq_left (show m < n from hm)]

theorem groverRudolphCircuit_cnotCount_eq_sum (n : ℕ) (L : ∀ k : ℕ, k < n → AngleDict k) :
    cnotCount (groverRudolphCircuit n L) =
      ∑ k ∈ Finset.range n,
        if hk : k < n then cnotCount (grLayerCircuit n k hk (L k hk)) else 0 :=
  groverRudolphPrefix_cnotCount_eq_sum n L n le_rfl

/-! ### Dense `FindAngles` (`alg:findAngles`) and worst-case `O(n 2^n)` / `O(2^n)` bounds -/

/-- Layer-`k` dictionary produced by Algorithm 2 (`alg:findAngles`, `main.tex:143-159`),
enumerating all `2^k` control strings `natToBits k i` for `i = 0, …, 2^k - 1`. -/
noncomputable def findAnglesLayer (n k : ℕ) (hk : k < n) (ψ : (Fin n → Bool) → ℂ) :
    AngleDict k :=
  (List.range (2 ^ k)).map fun i =>
    let x := natToBits k i
    (x, (grAngle ψ hk x, grPhase ψ hk x))

theorem findAnglesLayer_length (n k : ℕ) (hk : k < n) (ψ : (Fin n → Bool) → ℂ) :
    (findAnglesLayer n k hk ψ).length = 2 ^ k := by
  simp [findAnglesLayer]

theorem findAnglesLayer_valid (n k : ℕ) (hk : k < n) (ψ : (Fin n → Bool) → ℂ) :
    ValidAngleDict ψ hk (findAnglesLayer n k hk ψ) := by
  refine ⟨?_, ?_⟩
  · have hmap : (findAnglesLayer n k hk ψ).map Prod.fst =
        (List.range (2 ^ k)).map (natToBits k) := by
      simp [findAnglesLayer, List.map_map, Function.comp_def]
    rw [hmap, List.nodup_map_iff_inj_on (List.nodup_range)]
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    have := congrArg bitsToNat hij
    rwa [bitsToNat_natToBits hi, bitsToNat_natToBits hj] at this
  · intro x _
    refine ⟨grAngle ψ hk x, grPhase ψ hk x, ?_,
      coarseGrain_mul_cos_grAngle ψ hk x, coarseGrain_mul_exp_sin_grAngle ψ hk x⟩
    rw [findAnglesLayer, List.mem_map]
    exact ⟨bitsToNat x, List.mem_range.mpr (bitsToNat_lt x), by simp⟩

/-- Dense Grover–Rudolph circuit (`alg:gr` composed with `alg:findAngles`). -/
noncomputable def denseGroverRudolph (n : ℕ) (ψ : (Fin n → Bool) → ℂ) : Circuit (grWires n) :=
  groverRudolphCircuit n (fun k hk => findAnglesLayer n k hk ψ)

theorem denseGroverRudolph_isOver (n : ℕ) (ψ : (Fin n → Bool) → ℂ) :
    (denseGroverRudolph n ψ).IsOver ElementaryGateSet :=
  groverRudolphCircuit_isOver n _

theorem denseGroverRudolph_correct {n : ℕ} {ψ : (Fin n → Bool) → ℂ}
    (hψ : WithLp.toLp 2 ψ ≠ (0 : Qubits n)) :
    let θ₀ : ℝ := -Complex.arg (coarseGrain ψ 0 (Nat.zero_le n) Fin.elim0)
    (denseGroverRudolph n ψ).eval (ket (fun _ => false)) =
      embedState (grDataEmb n) (fun _ => false)
        ((Complex.exp (Complex.I * θ₀) / (‖(WithLp.toLp 2 ψ : Qubits n)‖ : ℂ)) •
          WithLp.toLp 2 ψ) :=
  groverRudolphCircuit_eval_zero hψ _ (fun k hk => findAnglesLayer_valid n k hk ψ)

/-- Classical preprocessing bound for `FindAngles` (`main.tex:166-171`): the total number of
angle-dictionary entries across all layers `k = 0, …, n - 1` is `∑_{k=0}^{n-1} 2^k = 2^n - 1`
(`O(2^n)`). -/
theorem findAngles_totalEntries (n : ℕ) (ψ : (Fin n → Bool) → ℂ) :
    (∑ k ∈ Finset.range n,
      if hk : k < n then (findAnglesLayer n k hk ψ).length else 0) + 1 = 2 ^ n := by
  have hsum : ∑ k ∈ Finset.range n,
      (if hk : k < n then (findAnglesLayer n k hk ψ).length else 0) =
      ∑ k ∈ Finset.range n, 2 ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [dite_eq_left (Finset.mem_range.mp hk), findAnglesLayer_length]
  rw [hsum]
  have hpow : ∀ m : ℕ, (∑ k ∈ Finset.range m, 2 ^ k) + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc (∑ k ∈ Finset.range (m + 1), 2 ^ k) + 1
          = ((∑ k ∈ Finset.range m, 2 ^ k) + 1) + 2 ^ m := by
            rw [Finset.sum_range_succ]; ring
        _ = 2 ^ m + 2 ^ m := by rw [ih]
        _ = 2 ^ (m + 1) := by rw [pow_succ']; ring
  exact hpow n

/-- Worst-case quantum gate complexity of dense Grover–Rudolph (`main.tex:165`):
`(denseGroverRudolph n ψ).length ≤ (4 * n + 6) * 2 ^ n` (`O(n 2^n)`). -/
theorem denseGroverRudolph_length_le (n : ℕ) (ψ : (Fin n → Bool) → ℂ) :
    (denseGroverRudolph n ψ).length ≤ (4 * n + 6) * 2 ^ n := by
  rw [denseGroverRudolph, groverRudolphCircuit, groverRudolphPrefix_length_eq_sum]
  have hstep : ∑ k ∈ Finset.range n,
      (if hk : k < n then (grLayerCircuit n k hk (findAnglesLayer n k hk ψ)).length else 0) ≤
      ∑ k ∈ Finset.range n, 2 ^ k * (4 * n + 6) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hklt : k < n := Finset.mem_range.mp hk
    rw [dite_eq_left hklt]
    calc (grLayerCircuit n k hklt (findAnglesLayer n k hklt ψ)).length
        ≤ (findAnglesLayer n k hklt ψ).length * (4 * k + 6) :=
          grLayerCircuit_length_le n k hklt _
      _ = 2 ^ k * (4 * k + 6) := by rw [findAnglesLayer_length]
      _ ≤ 2 ^ k * (4 * n + 6) := Nat.mul_le_mul_left _ (by omega)
  have hgeom : (∑ k ∈ Finset.range n, 2 ^ k) ≤ 2 ^ n := by
    have h := findAngles_totalEntries n ψ
    have hsum : ∑ k ∈ Finset.range n,
        (if hk : k < n then (findAnglesLayer n k hk ψ).length else 0) =
        ∑ k ∈ Finset.range n, 2 ^ k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [dite_eq_left (Finset.mem_range.mp hk), findAnglesLayer_length]
    rw [hsum] at h
    omega
  calc _ ≤ ∑ k ∈ Finset.range n, 2 ^ k * (4 * n + 6) := hstep
    _ = (∑ k ∈ Finset.range n, 2 ^ k) * (4 * n + 6) := (Finset.sum_mul ..).symm
    _ ≤ 2 ^ n * (4 * n + 6) := Nat.mul_le_mul_right _ hgeom
    _ = (4 * n + 6) * 2 ^ n := mul_comm _ _

/-! ### Worked 3-qubit example (`sec:example`, `main.tex:177-229`) -/

/-- The 3-qubit example vector `|ψ⟩ = √(1/3)|001⟩ + √(2/3)|110⟩` (`main.tex:181-188`). -/
noncomputable def examplePsi (x : Fin 3 → Bool) : ℂ :=
  if bitsToNat x = 1 then (Real.sqrt (1 / 3) : ℂ)
  else if bitsToNat x = 6 then (Real.sqrt (2 / 3) : ℂ)
  else 0

theorem examplePsi_norm : ‖(WithLp.toLp 2 examplePsi : Qubits 3)‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 examplePsi : Qubits 3)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ x : Fin 3 → Bool, ‖examplePsi x‖ ^ 2 = 1
    rw [Fintype.sum_equiv (bitsEquivFin 3) (fun x => ‖examplePsi x‖ ^ 2)
      (fun m : Fin (2 ^ 3) => ‖examplePsi (natToBits 3 m.1)‖ ^ 2)
      (fun x => by rw [bitsEquivFin_apply_val, natToBits_bitsToNat])]
    change ∑ m : Fin 8, ‖examplePsi (natToBits 3 m.1)‖ ^ 2 = 1
    rw [Fin.sum_univ_eight]
    have hval (m : ℕ) (hm : m < 8) :
        bitsToNat (natToBits 3 m) = m := bitsToNat_natToBits (by simpa using hm)
    simp only [examplePsi, Fin.val_zero, Fin.val_one, Fin.val_two, hval 0 (by omega),
      hval 1 (by omega), hval 2 (by omega), hval 3 (by omega), hval 4 (by omega),
      hval 5 (by omega), hval 6 (by omega), hval 7 (by omega),
      show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl,
      show (5 : Fin 8).1 = 5 by rfl, show (6 : Fin 8).1 = 6 by rfl,
      show (7 : Fin 8).1 = 7 by rfl, ↓reduceIte, OfNat.zero_ne_ofNat,
      Nat.reduceEqDiff, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, zero_add, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hnn : 0 ≤ ‖(WithLp.toLp 2 examplePsi : Qubits 3)‖ := norm_nonneg _
  nlinarith

private lemma complex_arg_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : Complex.arg (r : ℂ) = 0 :=
  Complex.arg_ofReal_of_nonneg hr

theorem examplePsi_coarseGrain_zero :
    coarseGrain examplePsi 0 (by omega) Fin.elim0 = 1 := by
  have h13 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have h23 : (0 : ℝ) ≤ 2 / 3 := by norm_num
  have h2 : ∀ x : Fin 2 → Bool, coarseGrain examplePsi 2 (by omega) x =
      if bitsToNat x = 0 then (Real.sqrt (1 / 3) : ℂ)
      else if bitsToNat x = 3 then (Real.sqrt (2 / 3) : ℂ)
      else 0 := by
    intro x
    rw [coarseGrain_lt examplePsi (by omega), coarseGrain_self, coarseGrainStep]
    simp only [examplePsi, bitsToNat_snoc, Bool.toNat_false, Bool.toNat_true, add_zero]
    have hlt := bitsToNat_lt x
    interval_cases h : bitsToNat x
    · simp only [mul_zero, zero_add, OfNat.zero_ne_ofNat, ↓reduceIte,
        Nat.reduceEqDiff, Complex.arg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        one_mul, norm_zero, zero_pow two_ne_zero, zero_add, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h13]
    · simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte,
        OfNat.one_ne_ofNat, Complex.arg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_zero, Complex.ofReal_zero]
    · simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte,
        Complex.arg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, norm_zero,
        zero_pow two_ne_zero, add_zero, Real.sqrt_zero, Complex.ofReal_zero]
    · simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte,
        complex_arg_ofReal_nonneg (Real.sqrt_nonneg _), Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, one_mul, norm_zero, zero_pow two_ne_zero, add_zero, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h23]
  have h1 : ∀ x : Fin 1 → Bool, coarseGrain examplePsi 1 (by omega) x =
      if bitsToNat x = 0 then (Real.sqrt (1 / 3) : ℂ)
      else (Real.sqrt (2 / 3) : ℂ) := by
    intro x
    rw [coarseGrain_lt examplePsi (by omega), coarseGrainStep, h2, h2]
    simp only [bitsToNat_snoc, Bool.toNat_false, Bool.toNat_true, add_zero]
    have hlt := bitsToNat_lt x
    interval_cases h : bitsToNat x
    · simp only [mul_zero, zero_add, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff,
        complex_arg_ofReal_nonneg (Real.sqrt_nonneg _), Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, one_mul, norm_zero, zero_pow two_ne_zero, add_zero, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h13]
    · simp only [Nat.reduceMul, Nat.reduceAdd, Nat.one_ne_zero, Nat.reduceEqDiff, ↓reduceIte,
        Complex.arg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, norm_zero,
        zero_pow two_ne_zero, zero_add, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h23]
  rw [coarseGrain_lt examplePsi (by omega), coarseGrainStep, h1, h1]
  simp only [bitsToNat_snoc, bitsToNat_zero, mul_zero, Bool.toNat_false, Bool.toNat_true, zero_add,
    ↓reduceIte, one_ne_zero, complex_arg_ofReal_nonneg (Real.sqrt_nonneg _), Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h13, Real.sq_sqrt h23]
  norm_num

/-- Complete verification of the worked 3-qubit example (`sec:example`, `main.tex:177-229`):
`denseGroverRudolph 3 examplePsi` prepares `examplePsi` on `|000⟩` with global phase `1`, and
the layer-0 angle is `2 * arccos (√(1/3))` (noting the typo `2 cos(1/√3)` at `main.tex:219`). -/
theorem examplePsi_groverRudolph_prepares :
    (denseGroverRudolph 3 examplePsi).eval (ket (fun _ => false)) =
      embedState (grDataEmb 3) (fun _ => false) (WithLp.toLp 2 examplePsi) ∧
      grAngle examplePsi (by omega) Fin.elim0 = 2 * Real.arccos (Real.sqrt (1 / 3)) := by
  have h13 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hne : WithLp.toLp 2 examplePsi ≠ (0 : Qubits 3) := by
    intro h; have := examplePsi_norm; rw [h, norm_zero] at this; norm_num at this
  have hprep := denseGroverRudolph_correct hne
  dsimp only at hprep
  rw [examplePsi_coarseGrain_zero, examplePsi_norm] at hprep
  simp only [Complex.arg_one, neg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    Complex.ofReal_one, div_one, one_smul] at hprep
  refine ⟨hprep, ?_⟩
  rw [grAngle, examplePsi_coarseGrain_zero, norm_one]
  simp only [one_ne_zero, ↓reduceIte, div_one]
  congr 2
  rw [coarseGrain_lt examplePsi (by omega), coarseGrainStep]
  have h20 : coarseGrain examplePsi 2 (by omega) (Fin.snoc (Fin.snoc Fin.elim0 false) false) =
      (Real.sqrt (1 / 3) : ℂ) := by
    rw [coarseGrain_lt examplePsi (by omega), coarseGrain_self, coarseGrainStep]
    simp only [examplePsi, bitsToNat_snoc, bitsToNat_zero, Bool.toNat_false, Bool.toNat_true,
      mul_zero, zero_add, add_zero, OfNat.zero_ne_ofNat, ↓reduceIte,
      Nat.reduceEqDiff, Complex.arg_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul,
      norm_zero, zero_pow two_ne_zero, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h13]
  have h21 : coarseGrain examplePsi 2 (by omega)
      (Fin.snoc (Fin.snoc Fin.elim0 false) true) = 0 := by
    rw [coarseGrain_lt examplePsi (by omega), coarseGrain_self, coarseGrainStep]
    simp only [examplePsi, bitsToNat_snoc, bitsToNat_zero, Bool.toNat_false, Bool.toNat_true,
      mul_zero, zero_add, add_zero, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte,
      Complex.arg_zero, Complex.ofReal_zero, Complex.exp_zero, norm_zero,
      zero_pow two_ne_zero, Real.sqrt_zero]
  rw [h20, h21]
  simp only [complex_arg_ofReal_nonneg (Real.sqrt_nonneg _), Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, norm_zero, zero_pow two_ne_zero, add_zero, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h13]

end Papers.arxiv_2310_19309
