module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Drissi, "A New cryptanalysis model
   based on random and quantum walks", arXiv:2309.11997, https://arxiv.org/abs/2309.11997.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_11997/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete-Time Hadamard Quantum Walk on `ℤ` (Section II.3)

Formalization of Section II.3 (operators `S`, `H`, `U = S (H ⊗ I)`, the four-step examples from
`|0⟩|0⟩` and `|1⟩|0⟩`, reflection symmetry and symmetric initial state
`(|0⟩ - i|1⟩)|0⟩ / √2`, and Theorems 4–5) of Ahmed Drissi,
*A New cryptanalysis model based on random and quantum walks* (`arXiv:2309.11997`).

## Main definitions

- `Papers.arxiv_2309_11997.QuantumWalkState`: the Hilbert space `ℓ²(Fin 2 × ℤ, ℂ)`.
- `Papers.arxiv_2309_11997.ket`: computational basis states `|c⟩ ⊗ |x⟩`.
- `Papers.arxiv_2309_11997.shiftOp`: conditional shift unitary `S`.
- `Papers.arxiv_2309_11997.hadamardCoinOp`: Hadamard coin unitary `H ⊗ I`.
- `Papers.arxiv_2309_11997.walkStepOp`: single-step quantum walk unitary `U = S (H ⊗ I)`.
- `Papers.arxiv_2309_11997.walkPositionProb`: Born-rule position probability
  `|(U^n ψ)(0, x)|² + |(U^n ψ)(1, x)|²`.
- `Papers.arxiv_2309_11997.uCoeff` and `vCoeff`: the explicit closed-form binomial amplitudes
  from Theorem 4 (Bannink–Buhrman [3]).

## Main results

- `Papers.arxiv_2309_11997.hasSum_walkPositionProb`: Born-rule normalization
  `∑' x : ℤ, walkPositionProb ψ n x = ‖ψ‖²`.
- `Papers.arxiv_2309_11997.walkPositionProb_ket_one_symmetry`: exact mirror symmetry
  `P_{|1⟩|0⟩}(n, x) = P_{|0⟩|0⟩}(n, -x)` for all `n` and `x`.
- `Papers.arxiv_2309_11997.symInitState_distribution_symmetric`: the initial state
  `(|0⟩ - i|1⟩)|0⟩ / √2` generates a symmetric distribution for all `n` and `x`.
- `Papers.arxiv_2309_11997.theorem4_hadamard_walk_amplitudes`: Theorem 4, exact closed-form
  amplitudes of `U^n |0⟩|0⟩`.
- `Papers.arxiv_2309_11997.theorem5_hadamard_walk_prob`: Theorem 5, exact closed-form position
  probabilities of `U^n |0⟩|0⟩` including boundary values `P(S_n = ±n) = 1 / 2^n`.
- `Papers.arxiv_2309_11997.example1_distribution_0_to_4` and `example2_distribution_0_to_4`:
  explicit verification of all table entries for `n = 0, 1, 2, 3, 4`.
-/

public section

noncomputable section

open Finset
open scoped ENNReal

namespace Papers.arxiv_2309_11997

/-- The Hilbert space `ℓ²(Fin 2 × ℤ, ℂ)` of coin-position states of the 1D quantum walk. -/
abbrev QuantumWalkState : Type := lp (fun _ : Fin 2 × ℤ ↦ ℂ) 2

/-- Computational basis ket `|c⟩ ⊗ |x⟩` in `ℓ²(Fin 2 × ℤ, ℂ)`. -/
def ket (c : Fin 2) (x : ℤ) : QuantumWalkState :=
  lp.single 2 (c, x) (1 : ℂ)

/-- Coordinate evaluation of a computational basis state `ket c x`. -/
theorem ket_apply (c : Fin 2) (x : ℤ) (p : Fin 2 × ℤ) :
    ket c x p = if p = (c, x) then 1 else 0 := by
  simp [ket, lp.single_apply, Pi.single_apply]

/-- Every basis state `|c⟩ ⊗ |x⟩` has unit norm. -/
theorem norm_ket (c : Fin 2) (x : ℤ) : ‖ket c x‖ = 1 := by
  simp [ket]

/-- Helper: characterizing `Memℓp f 2` in terms of `Summable (fun p ↦ ‖f p‖ ^ 2)`. -/
private lemma memℓp_two_iff_summable_sq (f : Fin 2 × ℤ → ℂ) :
    Memℓp f 2 ↔ Summable (fun p : Fin 2 × ℤ ↦ ‖f p‖ ^ 2) := by
  have h0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have htop : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp_rw [h2, Real.rpow_two]

/-- Helper: `HasSum (fun p ↦ ‖ψ p‖ ^ 2) (‖ψ‖ ^ 2)` for `ψ : QuantumWalkState`. -/
private lemma hasSum_norm_sq_state (ψ : QuantumWalkState) :
    HasSum (fun p : Fin 2 × ℤ ↦ ‖ψ p‖ ^ 2) (‖ψ‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ψ
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simpa only [h2, Real.rpow_two] using h

/-- Helper: splitting `HasSum` on `Fin 2 × ℤ` into a sum over `ℤ` of coin-pair sums. -/
private lemma hasSum_prod_fin2 {f : Fin 2 × ℤ → ℝ} {a : ℝ}
    (hf : HasSum f a) :
    HasSum (fun x : ℤ ↦ f (0, x) + f (1, x)) a := by
  have hinj0 : Function.Injective (fun x : ℤ ↦ ((0 : Fin 2), x)) := fun _ _ h ↦ by simpa using h
  have hinj1 : Function.Injective (fun x : ℤ ↦ ((1 : Fin 2), x)) := fun _ _ h ↦ by simpa using h
  have hs0 : Summable (fun x : ℤ ↦ f (0, x)) := hf.summable.comp_injective hinj0
  have hs1 : Summable (fun x : ℤ ↦ f (1, x)) := hf.summable.comp_injective hinj1
  have h0_ext : HasSum (fun p : Fin 2 × ℤ ↦ if p.1 = 0 then f (0, p.2) else 0)
      (∑' x : ℤ, f (0, x)) := by
    refine (hinj0.hasSum_iff ?_).mp ?_
    · intro ⟨c, x⟩ hc
      have hc0 : c ≠ 0 := fun h ↦ hc ⟨x, by simp [h]⟩
      simp [hc0]
    · simpa [Function.comp_def] using hs0.hasSum
  have h1_ext : HasSum (fun p : Fin 2 × ℤ ↦ if p.1 = 1 then f (1, p.2) else 0)
      (∑' x : ℤ, f (1, x)) := by
    refine (hinj1.hasSum_iff ?_).mp ?_
    · intro ⟨c, x⟩ hc
      have hc1 : c ≠ 1 := fun h ↦ hc ⟨x, by simp [h]⟩
      simp [hc1]
    · simpa [Function.comp_def] using hs1.hasSum
  have hcomb : HasSum f ((∑' x : ℤ, f (0, x)) + (∑' x : ℤ, f (1, x))) := by
    refine (h0_ext.add h1_ext).congr_fun fun ⟨c, x⟩ ↦ ?_
    fin_cases c <;> simp
  have ha : (∑' x : ℤ, f (0, x)) + (∑' x : ℤ, f (1, x)) = a := hcomb.unique hf
  rw [← ha]
  exact hs0.hasSum.add hs1.hasSum

/-- Helper: reconstructing `Summable` on `Fin 2 × ℤ` from `Summable` of the two `ℤ` slices. -/
private lemma summable_prod_fin2_of_slices {f : Fin 2 × ℤ → ℝ}
    (h0 : Summable (fun x : ℤ ↦ f (0, x))) (h1 : Summable (fun x : ℤ ↦ f (1, x))) :
    Summable f := by
  have hsum : Summable (fun p : Fin 2 × ℤ ↦
      (if p.1 = 0 then f (0, p.2) else 0) + (if p.1 = 1 then f (1, p.2) else 0)) := by
    refine Summable.add ?_ ?_
    · have hinj0 : Function.Injective (fun x : ℤ ↦ ((0 : Fin 2), x)) := fun _ _ h ↦ by
        simpa using h
      refine (hinj0.summable_iff ?_).mp (by simpa [Function.comp_def] using h0)
      intro ⟨c, x⟩ hc
      have hc0 : c ≠ 0 := fun h ↦ hc ⟨x, by simp [h]⟩
      simp [hc0]
    · have hinj1 : Function.Injective (fun x : ℤ ↦ ((1 : Fin 2), x)) := fun _ _ h ↦ by
        simpa using h
      refine (hinj1.summable_iff ?_).mp (by simpa [Function.comp_def] using h1)
      intro ⟨c, x⟩ hc
      have hc1 : c ≠ 1 := fun h ↦ hc ⟨x, by simp [h]⟩
      simp [hc1]
  refine hsum.congr fun ⟨c, x⟩ ↦ ?_
  fin_cases c <;> simp

/-- Underlying bijection on `Fin 2 × ℤ` for the conditional shift operator `S`:
`(0, x) ↦ (0, x + 1)` and `(1, x) ↦ (1, x - 1)`. -/
def shiftEquiv : Fin 2 × ℤ ≃ Fin 2 × ℤ where
  toFun p := if p.1 = 0 then (0, p.2 + 1) else (1, p.2 - 1)
  invFun p := if p.1 = 0 then (0, p.2 - 1) else (1, p.2 + 1)
  left_inv := fun ⟨c, x⟩ ↦ by fin_cases c <;> simp
  right_inv := fun ⟨c, x⟩ ↦ by fin_cases c <;> simp

/-- Conditional shift unitary `S` (`paper.md`, lines 166–167):
`S(|0⟩ ⊗ |x⟩) = |0⟩ ⊗ |x + 1⟩` and `S(|1⟩ ⊗ |x⟩) = |1⟩ ⊗ |x - 1⟩`. -/
def shiftOp : QuantumWalkState ≃ₗᵢ[ℂ] QuantumWalkState :=
  { toFun := fun ψ ↦
      ⟨fun p ↦ ψ (shiftEquiv.symm p),
        (memℓp_two_iff_summable_sq _).mpr
          ((shiftEquiv.symm.summable_iff).mpr (hasSum_norm_sq_state ψ).summable)⟩
    invFun := fun ψ ↦
      ⟨fun p ↦ ψ (shiftEquiv p),
        (memℓp_two_iff_summable_sq _).mpr
          ((shiftEquiv.summable_iff).mpr (hasSum_norm_sq_state ψ).summable)⟩
    left_inv := fun ψ ↦ by ext p; simp
    right_inv := fun ψ ↦ by ext p; simp
    map_add' := fun ψ φ ↦ by ext p; rfl
    map_smul' := fun c ψ ↦ by ext p; rfl
    norm_map' := fun ψ ↦ by
      have h1 : HasSum (fun p : Fin 2 × ℤ ↦ ‖ψ (shiftEquiv.symm p)‖ ^ 2) (‖ψ‖ ^ 2) :=
        (shiftEquiv.symm.hasSum_iff).mpr (hasSum_norm_sq_state ψ)
      let φ : QuantumWalkState :=
        ⟨fun p ↦ ψ (shiftEquiv.symm p), (memℓp_two_iff_summable_sq _).mpr h1.summable⟩
      have h2 := hasSum_norm_sq_state φ
      have hsq : ‖φ‖ ^ 2 = ‖ψ‖ ^ 2 := h2.unique h1
      change ‖φ‖ = ‖ψ‖
      nlinarith [norm_nonneg ψ, norm_nonneg φ] }

/-- Coordinate formula for `shiftOp` on coin `0`. -/
@[simp]
theorem shiftOp_apply_zero (ψ : QuantumWalkState) (x : ℤ) :
    shiftOp ψ (0, x) = ψ (0, x - 1) := by rfl

/-- Coordinate formula for `shiftOp` on coin `1`. -/
@[simp]
theorem shiftOp_apply_one (ψ : QuantumWalkState) (x : ℤ) :
    shiftOp ψ (1, x) = ψ (1, x + 1) := by rfl

/-- `S(|0⟩ ⊗ |x⟩) = |0⟩ ⊗ |x + 1⟩`. -/
theorem shiftOp_ket_zero (x : ℤ) : shiftOp (ket 0 x) = ket 0 (x + 1) := by
  ext ⟨c, y⟩
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
  · rw [shiftOp_apply_zero, ket_apply, ket_apply]
    by_cases h : y = x + 1
    · subst h; simp
    · have h' : y - 1 ≠ x := by omega
      simp [h, h']
  · rw [shiftOp_apply_one, ket_apply, ket_apply]
    simp

/-- `S(|1⟩ ⊗ |x⟩) = |1⟩ ⊗ |x - 1⟩`. -/
theorem shiftOp_ket_one (x : ℤ) : shiftOp (ket 1 x) = ket 1 (x - 1) := by
  ext ⟨c, y⟩
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
  · rw [shiftOp_apply_zero, ket_apply, ket_apply]
    simp
  · rw [shiftOp_apply_one, ket_apply, ket_apply]
    by_cases h : y = x - 1
    · subst h; simp
    · have h' : y + 1 ≠ x := by omega
      simp [h, h']

/-- Helper: pointwise Hadamard map preserves `‖a‖² + ‖b‖²`. -/
private lemma hadamard_pair_norm_sq (a b : ℂ) :
    ‖((Real.sqrt 2 : ℂ)⁻¹) * (a + b)‖ ^ 2 + ‖((Real.sqrt 2 : ℂ)⁻¹) * (a - b)‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hsq : ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      inv_pow, Real.sq_sqrt (by norm_num)]
  rw [norm_mul, norm_mul, mul_pow, mul_pow, hsq, ← mul_add]
  have hpar := parallelogram_law_with_norm (𝕜 := ℂ) a b
  linarith

/-- Helper: raw Hadamard coin transform on `Fin 2 × ℤ → ℂ`. -/
private def hadamardRaw (ψ : QuantumWalkState) : Fin 2 × ℤ → ℂ := fun p ↦
  if p.1 = 0 then ((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, p.2) + ψ (1, p.2))
  else ((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, p.2) - ψ (1, p.2))

private lemma memℓp_hadamardRaw (ψ : QuantumWalkState) : Memℓp (hadamardRaw ψ) 2 := by
  rw [memℓp_two_iff_summable_sq]
  have hpair : Summable (fun x : ℤ ↦ ‖ψ (0, x)‖ ^ 2 + ‖ψ (1, x)‖ ^ 2) :=
    (hasSum_prod_fin2 (hasSum_norm_sq_state ψ)).summable
  have h0 : Summable (fun x : ℤ ↦ ‖hadamardRaw ψ (0, x)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun x ↦ sq_nonneg _) (fun x ↦ ?_) hpair
    have heq := hadamard_pair_norm_sq (ψ (0, x)) (ψ (1, x))
    have hnn : 0 ≤ ‖((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, x) - ψ (1, x))‖ ^ 2 := sq_nonneg _
    simp only [hadamardRaw, ↓reduceIte]
    linarith
  have h1 : Summable (fun x : ℤ ↦ ‖hadamardRaw ψ (1, x)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun x ↦ sq_nonneg _) (fun x ↦ ?_) hpair
    have heq := hadamard_pair_norm_sq (ψ (0, x)) (ψ (1, x))
    have hnn : 0 ≤ ‖((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, x) + ψ (1, x))‖ ^ 2 := sq_nonneg _
    simp only [hadamardRaw, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
    linarith
  exact summable_prod_fin2_of_slices h0 h1

/-- Hadamard coin unitary `H ⊗ I` (`paper.md`, line 167):
`(H ⊗ I)(|0⟩ ⊗ |x⟩) = (|0⟩ + |1⟩) ⊗ |x⟩ / √2` and
`(H ⊗ I)(|1⟩ ⊗ |x⟩) = (|0⟩ - |1⟩) ⊗ |x⟩ / √2`. -/
def hadamardCoinOp : QuantumWalkState ≃ₗᵢ[ℂ] QuantumWalkState :=
  let toFun : QuantumWalkState → QuantumWalkState := fun ψ ↦
    ⟨hadamardRaw ψ, memℓp_hadamardRaw ψ⟩
  have hinv : ∀ ψ : QuantumWalkState, toFun (toFun ψ) = ψ := by
    intro ψ
    have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    ext ⟨c, x⟩
    fin_cases c
    · change ((Real.sqrt 2 : ℂ)⁻¹) *
        (((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, x) + ψ (1, x)) +
         ((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, x) - ψ (1, x))) = ψ (0, x)
      calc
        ((Real.sqrt 2 : ℂ)⁻¹) *
          (((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, x) + ψ (1, x)) +
           ((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, x) - ψ (1, x)))
            = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) * (2 * ψ (0, x)) := by ring
        _ = (2 : ℂ)⁻¹ * (2 * ψ (0, x)) := by rw [hsq]
        _ = ψ (0, x) := by ring
    · change ((Real.sqrt 2 : ℂ)⁻¹) *
        (((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, x) + ψ (1, x)) -
         ((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, x) - ψ (1, x))) = ψ (1, x)
      calc
        ((Real.sqrt 2 : ℂ)⁻¹) *
          (((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, x) + ψ (1, x)) -
           ((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, x) - ψ (1, x)))
            = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) * (2 * ψ (1, x)) := by ring
        _ = (2 : ℂ)⁻¹ * (2 * ψ (1, x)) := by rw [hsq]
        _ = ψ (1, x) := by ring
  { toFun := toFun
    invFun := toFun
    left_inv := hinv
    right_inv := hinv
    map_add' := fun ψ φ ↦ by
      ext ⟨c, x⟩
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · change ((Real.sqrt 2 : ℂ)⁻¹) * ((ψ (0, x) + φ (0, x)) + (ψ (1, x) + φ (1, x))) =
          ((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, x) + ψ (1, x)) +
          ((Real.sqrt 2 : ℂ)⁻¹) * (φ (0, x) + φ (1, x))
        ring
      · change ((Real.sqrt 2 : ℂ)⁻¹) * ((ψ (0, x) + φ (0, x)) - (ψ (1, x) + φ (1, x))) =
          ((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, x) - ψ (1, x)) +
          ((Real.sqrt 2 : ℂ)⁻¹) * (φ (0, x) - φ (1, x))
        ring
    map_smul' := fun a ψ ↦ by
      ext ⟨c, x⟩
      fin_cases c <;> simp [toFun, hadamardRaw, lp.coeFn_smul, Pi.smul_apply] <;> ring
    norm_map' := fun ψ ↦ by
      have h1 := hasSum_prod_fin2 (hasSum_norm_sq_state (toFun ψ))
      have h2 := hasSum_prod_fin2 (hasSum_norm_sq_state ψ)
      have hcongr : (fun x : ℤ ↦ ‖toFun ψ (0, x)‖ ^ 2 + ‖toFun ψ (1, x)‖ ^ 2) =
          fun x : ℤ ↦ ‖ψ (0, x)‖ ^ 2 + ‖ψ (1, x)‖ ^ 2 := by
        ext x
        exact hadamard_pair_norm_sq (ψ (0, x)) (ψ (1, x))
      rw [hcongr] at h1
      have hsq : ‖toFun ψ‖ ^ 2 = ‖ψ‖ ^ 2 := h1.unique h2
      change ‖toFun ψ‖ = ‖ψ‖
      nlinarith [norm_nonneg ψ, norm_nonneg (toFun ψ)] }

/-- Coordinate formula for `hadamardCoinOp` on coin `0`. -/
@[simp]
theorem hadamardCoinOp_apply_zero (ψ : QuantumWalkState) (x : ℤ) :
    hadamardCoinOp ψ (0, x) = ((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, x) + ψ (1, x)) := by rfl

/-- Coordinate formula for `hadamardCoinOp` on coin `1`. -/
@[simp]
theorem hadamardCoinOp_apply_one (ψ : QuantumWalkState) (x : ℤ) :
    hadamardCoinOp ψ (1, x) = ((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, x) - ψ (1, x)) := by rfl

/-- Single-step discrete-time Hadamard quantum walk unitary `U = S (H ⊗ I)` (`paper.md`,
line 167). -/
def walkStepOp : QuantumWalkState ≃ₗᵢ[ℂ] QuantumWalkState :=
  hadamardCoinOp.trans shiftOp

/-- Coordinate recurrence for `walkStepOp` on coin `0`. -/
@[simp]
theorem walkStepOp_apply_zero (ψ : QuantumWalkState) (x : ℤ) :
    walkStepOp ψ (0, x) = ((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, x - 1) + ψ (1, x - 1)) := by rfl

/-- Coordinate recurrence for `walkStepOp` on coin `1`. -/
@[simp]
theorem walkStepOp_apply_one (ψ : QuantumWalkState) (x : ℤ) :
    walkStepOp ψ (1, x) = ((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, x + 1) - ψ (1, x + 1)) := by rfl

/-- Action of `U = S (H ⊗ I)` on basis state `|0⟩ ⊗ |j⟩`:
`U(|0⟩|j⟩) = (|0⟩|j + 1⟩ + |1⟩|j - 1⟩) / √2`. -/
theorem walkStepOp_ket_zero (j : ℤ) :
    walkStepOp (ket 0 j) = ((Real.sqrt 2 : ℂ)⁻¹) • (ket 0 (j + 1) + ket 1 (j - 1)) := by
  ext ⟨c, x⟩
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
  · rw [walkStepOp_apply_zero]
    change _ = ((Real.sqrt 2 : ℂ)⁻¹) * (ket 0 (j + 1) (0, x) + ket 1 (j - 1) (0, x))
    rw [ket_apply, ket_apply, ket_apply, ket_apply]
    by_cases h : x = j + 1
    · subst h; simp
    · have h' : x - 1 ≠ j := by omega
      simp [h, h']
  · rw [walkStepOp_apply_one]
    change _ = ((Real.sqrt 2 : ℂ)⁻¹) * (ket 0 (j + 1) (1, x) + ket 1 (j - 1) (1, x))
    rw [ket_apply, ket_apply, ket_apply, ket_apply]
    by_cases h : x = j - 1
    · subst h; simp
    · have h' : x + 1 ≠ j := by omega
      simp [h, h']

/-- Action of `U = S (H ⊗ I)` on basis state `|1⟩ ⊗ |j⟩`:
`U(|1⟩|j⟩) = (|0⟩|j + 1⟩ - |1⟩|j - 1⟩) / √2`. -/
theorem walkStepOp_ket_one (j : ℤ) :
    walkStepOp (ket 1 j) = ((Real.sqrt 2 : ℂ)⁻¹) • (ket 0 (j + 1) - ket 1 (j - 1)) := by
  ext ⟨c, x⟩
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
  · rw [walkStepOp_apply_zero]
    change _ = ((Real.sqrt 2 : ℂ)⁻¹) * (ket 0 (j + 1) (0, x) - ket 1 (j - 1) (0, x))
    rw [ket_apply, ket_apply, ket_apply, ket_apply]
    by_cases h : x = j + 1
    · subst h; simp
    · have h' : x - 1 ≠ j := by omega
      simp [h, h']
  · rw [walkStepOp_apply_one]
    change _ = ((Real.sqrt 2 : ℂ)⁻¹) * (ket 0 (j + 1) (1, x) - ket 1 (j - 1) (1, x))
    rw [ket_apply, ket_apply, ket_apply, ket_apply]
    by_cases h : x = j - 1
    · subst h; simp
    · have h' : x + 1 ≠ j := by omega
      simp [h, h']

/-- Position probability distribution after `n` steps of the Hadamard quantum walk starting from
initial state `ψ`: `P(S_n = x) = |(U^n ψ)(0, x)|² + |(U^n ψ)(1, x)|²`. -/
def walkPositionProb (ψ : QuantumWalkState) (n : ℕ) (x : ℤ) : ℝ :=
  ‖(walkStepOp^[n] ψ) (0, x)‖ ^ 2 + ‖(walkStepOp^[n] ψ) (1, x)‖ ^ 2

/-- Norm preservation under `n` iterations of `walkStepOp`. -/
theorem norm_walkStepOp_iterate (ψ : QuantumWalkState) (n : ℕ) :
    ‖walkStepOp^[n] ψ‖ = ‖ψ‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', walkStepOp.norm_map, ih]

/-- Born-rule normalization: `∑' x : ℤ, walkPositionProb ψ n x = ‖ψ‖²` (equals `1` for unit
initial states). -/
theorem hasSum_walkPositionProb (ψ : QuantumWalkState) (n : ℕ) :
    HasSum (walkPositionProb ψ n) (‖ψ‖ ^ 2) := by
  have h := hasSum_prod_fin2 (hasSum_norm_sq_state (walkStepOp^[n] ψ))
  rwa [norm_walkStepOp_iterate] at h

/-! ### Reflection symmetry and the symmetric initial state `(|0⟩ - i|1⟩)|0⟩ / √2` -/

/-- Unitary reflection `R(|0⟩|x⟩) = |1⟩|-x⟩`, `R(|1⟩|x⟩) = -|0⟩|-x⟩` satisfying `R U = - U R`. -/
private def reflectRaw (ψ : QuantumWalkState) : Fin 2 × ℤ → ℂ := fun p ↦
  if p.1 = 0 then -ψ (1, -p.2) else ψ (0, -p.2)

private lemma memℓp_reflectRaw (ψ : QuantumWalkState) : Memℓp (reflectRaw ψ) 2 := by
  rw [memℓp_two_iff_summable_sq]
  let e : Fin 2 × ℤ ≃ Fin 2 × ℤ :=
    { toFun := fun p ↦ (if p.1 = 0 then 1 else 0, -p.2)
      invFun := fun p ↦ (if p.1 = 0 then 1 else 0, -p.2)
      left_inv := fun ⟨c, x⟩ ↦ by fin_cases c <;> simp
      right_inv := fun ⟨c, x⟩ ↦ by fin_cases c <;> simp }
  have h := (e.summable_iff).mpr (hasSum_norm_sq_state ψ).summable
  refine h.congr fun ⟨c, x⟩ ↦ ?_
  fin_cases c <;> simp [reflectRaw, e]

private def reflectOp : QuantumWalkState →ₗ[ℂ] QuantumWalkState where
  toFun ψ := ⟨reflectRaw ψ, memℓp_reflectRaw ψ⟩
  map_add' ψ φ := by
    ext ⟨c, x⟩
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · change -(ψ (1, -x) + φ (1, -x)) = -ψ (1, -x) + -φ (1, -x)
      ring
    · change ψ (0, -x) + φ (0, -x) = ψ (0, -x) + φ (0, -x)
      rfl
  map_smul' a ψ := by
    ext ⟨c, x⟩
    fin_cases c <;> simp [reflectRaw, lp.coeFn_smul, Pi.smul_apply]

private lemma reflectOp_walkStepOp (ψ : QuantumWalkState) :
    reflectOp (walkStepOp ψ) = -walkStepOp (reflectOp ψ) := by
  ext ⟨c, x⟩
  fin_cases c
  · change -(((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, -x + 1) - ψ (1, -x + 1))) =
      -(((Real.sqrt 2 : ℂ)⁻¹) * (-ψ (1, -(x - 1)) + ψ (0, -(x - 1))))
    have hx : -(x - 1) = -x + 1 := by ring
    rw [hx]
    ring
  · change ((Real.sqrt 2 : ℂ)⁻¹) * (ψ (0, -x - 1) + ψ (1, -x - 1)) =
      -(((Real.sqrt 2 : ℂ)⁻¹) * (-ψ (1, -(x + 1)) - ψ (0, -(x + 1))))
    have hx : -(x + 1) = -x - 1 := by ring
    rw [hx]
    ring

private lemma reflectOp_walkStepOp_iterate (ψ : QuantumWalkState) (n : ℕ) :
    reflectOp (walkStepOp^[n] ψ) = (-1 : ℂ) ^ n • walkStepOp^[n] (reflectOp ψ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', reflectOp_walkStepOp,
      ih, map_smul, pow_succ]
    ext p
    simp only [lp.coeFn_neg, lp.coeFn_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma reflectOp_ket_zero_zero : reflectOp (ket 0 0) = ket 1 0 := by
  ext ⟨c, x⟩
  fin_cases c
  · change -ket 0 0 (1, -x) = ket 1 0 (0, x)
    simp [ket_apply]
  · change ket 0 0 (0, -x) = ket 1 0 (1, x)
    simp [ket_apply]

/-- Exact amplitude relation between `U^n(|1⟩|0⟩)` and `U^n(|0⟩|0⟩)` via `R U = - U R`. -/
theorem walkStepOp_iterate_ket_one_eq (n : ℕ) (x : ℤ) :
    (walkStepOp^[n] (ket 1 0)) (0, x) = (-1 : ℂ) ^ (n + 1) * (walkStepOp^[n] (ket 0 0)) (1, -x) ∧
    (walkStepOp^[n] (ket 1 0)) (1, x) = (-1 : ℂ) ^ n * (walkStepOp^[n] (ket 0 0)) (0, -x) := by
  have h := reflectOp_walkStepOp_iterate (ket 0 0) n
  rw [reflectOp_ket_zero_zero] at h
  have h0 := congrArg (fun φ : QuantumWalkState ↦ φ (0, x)) h
  have h1 := congrArg (fun φ : QuantumWalkState ↦ φ (1, x)) h
  change -(walkStepOp^[n] (ket 0 0)) (1, -x) =
    (-1 : ℂ) ^ n * (walkStepOp^[n] (ket 1 0)) (0, x) at h0
  change (walkStepOp^[n] (ket 0 0)) (0, -x) =
    (-1 : ℂ) ^ n * (walkStepOp^[n] (ket 1 0)) (1, x) at h1
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  constructor
  · calc
      (walkStepOp^[n] (ket 1 0)) (0, x)
          = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (walkStepOp^[n] (ket 1 0)) (0, x) := by
            rw [hsq, one_mul]
      _ = (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (walkStepOp^[n] (ket 1 0)) (0, x)) := by ring
      _ = (-1 : ℂ) ^ n * (-(walkStepOp^[n] (ket 0 0)) (1, -x)) := by rw [← h0]
      _ = (-1 : ℂ) ^ (n + 1) * (walkStepOp^[n] (ket 0 0)) (1, -x) := by rw [pow_succ]; ring
  · calc
      (walkStepOp^[n] (ket 1 0)) (1, x)
          = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (walkStepOp^[n] (ket 1 0)) (1, x) := by
            rw [hsq, one_mul]
      _ = (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (walkStepOp^[n] (ket 1 0)) (1, x)) := by ring
      _ = (-1 : ℂ) ^ n * (walkStepOp^[n] (ket 0 0)) (0, -x) := by rw [← h1]

/-- **Mirror symmetry** (`paper.md`, line 224):
The position distribution starting from `|1⟩|0⟩` is the exact reflection of the distribution
starting from `|0⟩|0⟩`: `P_{|1⟩|0⟩}(n, x) = P_{|0⟩|0⟩}(n, -x)`. -/
theorem walkPositionProb_ket_one_symmetry (n : ℕ) (x : ℤ) :
    walkPositionProb (ket 1 0) n x = walkPositionProb (ket 0 0) n (-x) := by
  rcases walkStepOp_iterate_ket_one_eq n x with ⟨h0, h1⟩
  unfold walkPositionProb
  rw [h0, h1, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_pow,
    one_mul, one_mul, add_comm]

/-- The symmetric initial state `|Ψ(0)⟩ = (|0⟩ - i|1⟩)|0⟩ / √2` (`paper.md`, line 224). -/
def symInitState : QuantumWalkState :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (ket 0 0 - Complex.I • ket 1 0)

/-- `symInitState` is a normalized (unit-norm) quantum state. -/
theorem norm_symInitState : ‖symInitState‖ = 1 := by
  have hsum := hasSum_norm_sq_state symInitState
  have hfin : ∑' p : Fin 2 × ℤ, ‖symInitState p‖ ^ 2 =
      ∑ p ∈ ({((0 : Fin 2), (0 : ℤ)), ((1 : Fin 2), (0 : ℤ))} : Finset (Fin 2 × ℤ)),
        ‖symInitState p‖ ^ 2 := by
    apply tsum_eq_sum
    intro ⟨c, x⟩ hp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hp
    have hc : symInitState (c, x) = 0 := by
      simp only [symInitState, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, ket_apply, Prod.mk.injEq, hp.1, hp.2, ↓reduceIte]
      ring
    simp [hc]
  have hval : ‖symInitState‖ ^ 2 = 1 := by
    rw [← hsum.tsum_eq, hfin, Finset.sum_pair (by decide)]
    have h0 : symInitState (0, 0) = ((Real.sqrt 2 : ℂ)⁻¹) := by
      change ((Real.sqrt 2 : ℂ)⁻¹) * (ket 0 0 (0, 0) - Complex.I * ket 1 0 (0, 0)) = _
      simp [ket_apply]
    have h1 : symInitState (1, 0) = ((Real.sqrt 2 : ℂ)⁻¹) * (-Complex.I) := by
      change ((Real.sqrt 2 : ℂ)⁻¹) * (ket 0 0 (1, 0) - Complex.I * ket 1 0 (1, 0)) = _
      simp [ket_apply]
    rw [h0, h1, norm_mul, norm_neg, Complex.norm_I, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [norm_nonneg symInitState]

/-! ### Theorems 4 & 5: Exact closed-form amplitudes and probabilities (Bannink–Buhrman [3]) -/

/-- Integer path-counting numerator `A(r, l)` for the `|0⟩` amplitude at `r` right steps and `l`
left steps (`paper.md`, lines 230–233). -/
def hadamardA (r l : ℕ) : ℤ :=
  if l = 0 then 1
  else ∑ k ∈ Finset.Icc 1 l,
    (((l - 1).choose (k - 1) : ℤ) * (r.choose k : ℤ) * (-1 : ℤ) ^ (l - k))

/-- Integer path-counting numerator `B(r, l)` for the `|1⟩` amplitude at `r` right steps and `l`
left steps (`paper.md`, line 234). -/
def hadamardB (r l : ℕ) : ℤ :=
  if l = 0 then 0
  else ∑ k ∈ Finset.range l,
    (((l - 1).choose k : ℤ) * (r.choose k : ℤ) * (-1 : ℤ) ^ (l - k - 1))

private lemma hadamardA_zero_succ (l : ℕ) : hadamardA 0 (l + 1) = 0 := by
  unfold hadamardA
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hch : Nat.choose 0 k = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [hch]

private lemma hadamardA_eq_sum_range (r l : ℕ) (hl : 1 ≤ l) :
    hadamardA r l = ∑ j ∈ Finset.range l,
      (((l - 1).choose j : ℤ) * (r.choose (j + 1) : ℤ) * (-1 : ℤ) ^ (l - 1 - j)) := by
  have hl0 : l ≠ 0 := by omega
  unfold hadamardA
  simp only [hl0, ↓reduceIte]
  refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro a ha b hb hab
    rw [Finset.mem_Icc] at ha hb
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : k - 1 + 1 = k := by omega
    have hexp : l - k = l - 1 - (k - 1) := by omega
    rw [hk1, hexp]

private lemma hadamardA_succ_left (r l : ℕ) :
    hadamardA (r + 1) l = hadamardA r l + hadamardB r l := by
  by_cases hl : l = 0
  · subst hl; simp [hadamardA, hadamardB]
  · have hl1 : 1 ≤ l := by omega
    rw [hadamardA_eq_sum_range (r + 1) l hl1, hadamardA_eq_sum_range r l hl1]
    unfold hadamardB
    simp only [hl, ↓reduceIte]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hexp : l - 1 - j = l - j - 1 := by omega
    rw [hexp, Nat.choose_succ_succ r j, Nat.cast_add]
    ring

private lemma hadamardB_succ_right (r l : ℕ) :
    hadamardB r (l + 1) = hadamardA r l - hadamardB r l := by
  cases l with
  | zero =>
    simp [hadamardA, hadamardB]
  | succ m =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    rw [hadamardA_eq_sum_range r (m + 1) hm1]
    unfold hadamardB
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    -- Split the LHS `∑ k ∈ range (m + 2)` into `k = 0`, `1 ≤ k ≤ m`, and `k = m + 1`.
    have hsplit_lhs :
        ∑ k ∈ Finset.range (m + 2),
          (((m + 1).choose k : ℤ) * (r.choose k : ℤ) * (-1 : ℤ) ^ (m + 2 - k - 1)) =
        (((m + 1).choose 0 : ℤ) * (r.choose 0 : ℤ) * (-1 : ℤ) ^ (m + 1)) +
        ∑ j ∈ Finset.range (m + 1),
          (((m + 1).choose (j + 1) : ℤ) * (r.choose (j + 1) : ℤ) * (-1 : ℤ) ^ (m - j)) := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < m + 1 := Finset.mem_range.mp hj
      have hexp : m + 2 - (j + 1) - 1 = m - j := by omega
      rw [hexp]
    rw [hsplit_lhs]
    -- Expand `(m + 1).choose (j + 1) = m.choose j + m.choose (j + 1)`.
    have hpascal :
        ∑ j ∈ Finset.range (m + 1),
          (((m + 1).choose (j + 1) : ℤ) * (r.choose (j + 1) : ℤ) * (-1 : ℤ) ^ (m - j)) =
        (∑ j ∈ Finset.range (m + 1),
          ((m.choose j : ℤ) * (r.choose (j + 1) : ℤ) * (-1 : ℤ) ^ (m - j))) +
        (∑ j ∈ Finset.range (m + 1),
          ((m.choose (j + 1) : ℤ) * (r.choose (j + 1) : ℤ) * (-1 : ℤ) ^ (m - j))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ m j, Nat.cast_add]
      ring
    rw [hpascal]
    -- The second sum shifts by `k = j + 1` (the top term `j = m` has `m.choose (m + 1) = 0`).
    have hneg_B :
        -∑ k ∈ Finset.range (m + 1),
          ((m.choose k : ℤ) * (r.choose k : ℤ) * (-1 : ℤ) ^ (m + 1 - k - 1)) =
        (((m + 1).choose 0 : ℤ) * (r.choose 0 : ℤ) * (-1 : ℤ) ^ (m + 1)) +
        ∑ j ∈ Finset.range (m + 1),
          ((m.choose (j + 1) : ℤ) * (r.choose (j + 1) : ℤ) * (-1 : ℤ) ^ (m - j)) := by
      rw [Finset.sum_range_succ']
      have htop : (m.choose (m + 1) : ℤ) * (r.choose (m + 1) : ℤ) * (-1 : ℤ) ^ (m - m) = 0 := by
        simp
      rw [Finset.sum_range_succ, htop, add_zero]
      have h0_term :
          -(((m.choose 0 : ℤ) * (r.choose 0 : ℤ) * (-1 : ℤ) ^ (m + 1 - 0 - 1))) =
          ((m + 1).choose 0 : ℤ) * (r.choose 0 : ℤ) * (-1 : ℤ) ^ (m + 1) := by
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
          Nat.add_sub_cancel, pow_succ]
        ring
      have hmid :
          -∑ j ∈ Finset.range m,
            ((m.choose (j + 1) : ℤ) * (r.choose (j + 1) : ℤ) * (-1 : ℤ) ^ (m + 1 - (j + 1) - 1)) =
          ∑ j ∈ Finset.range m,
            ((m.choose (j + 1) : ℤ) * (r.choose (j + 1) : ℤ) * (-1 : ℤ) ^ (m - j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < m := Finset.mem_range.mp hj
        have hexp : m - j = (m + 1 - (j + 1) - 1) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      linarith
    rw [sub_eq_add_neg, hneg_B]
    ring

/-- Explicit amplitude `u_i` of `|0⟩ ⊗ |i⟩` in `U^n(|0⟩|0⟩)` (`paper.md`, lines 230–235). -/
def uCoeff (n : ℕ) (i : ℤ) : ℝ :=
  if Even ((n : ℤ) + i) ∧ -(n : ℤ) ≤ i ∧ i ≤ n then
    (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
      (hadamardA (((n : ℤ) + i) / 2).toNat (((n : ℤ) - i) / 2).toNat : ℝ)
  else 0

/-- Explicit amplitude `v_i` of `|1⟩ ⊗ |i⟩` in `U^n(|0⟩|0⟩)` (`paper.md`, lines 234–235). -/
def vCoeff (n : ℕ) (i : ℤ) : ℝ :=
  if Even ((n : ℤ) + i) ∧ -(n : ℤ) ≤ i ∧ i ≤ n then
    (Real.sqrt ((2 : ℝ) ^ n))⁻¹ *
      (hadamardB (((n : ℤ) + i) / 2).toNat (((n : ℤ) - i) / 2).toNat : ℝ)
  else 0

/-- Boundary values `u_n = 1 / √(2^n)` and `v_n = 0`. -/
theorem uCoeff_self (n : ℕ) : uCoeff n n = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
  have hcond : Even ((n : ℤ) + n) ∧ -(n : ℤ) ≤ n ∧ n ≤ (n : ℤ) := ⟨⟨n, by ring⟩, by omega, le_rfl⟩
  unfold uCoeff
  simp only [hcond, and_self, ↓reduceIte]
  simp [hadamardA]

theorem vCoeff_self (n : ℕ) : vCoeff n n = 0 := by
  have hcond : Even ((n : ℤ) + n) ∧ -(n : ℤ) ≤ n ∧ n ≤ (n : ℤ) := ⟨⟨n, by ring⟩, by omega, le_rfl⟩
  unfold vCoeff
  simp only [hcond, and_self, ↓reduceIte]
  simp [hadamardB]

/-- Boundary values at `i = -n` for `n ≥ 1`: `u_{-n} = 0` and `v_{-n} = (-1)^{n-1} / √(2^n)`. -/
theorem uCoeff_neg_self {n : ℕ} (hn : 1 ≤ n) : uCoeff n (-(n : ℤ)) = 0 := by
  unfold uCoeff
  split_ifs with h
  · have hzero : (((n : ℤ) + -(n : ℤ)) / 2).toNat = 0 := by omega
    have hlen : (((n : ℤ) - -(n : ℤ)) / 2).toNat = n := by omega
    rw [hzero, hlen]
    cases n with
    | zero => omega
    | succ m => simp [hadamardA_zero_succ]
  · rfl

theorem vCoeff_neg_self {n : ℕ} (hn : 1 ≤ n) :
    vCoeff n (-(n : ℤ)) = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (-1 : ℝ) ^ (n - 1) := by
  have hcond : Even ((n : ℤ) + -(n : ℤ)) ∧ -(n : ℤ) ≤ -(n : ℤ) ∧ -(n : ℤ) ≤ (n : ℤ) :=
    ⟨⟨0, by ring⟩, le_rfl, by omega⟩
  have hn0 : n ≠ 0 := by omega
  unfold vCoeff
  simp only [hcond, and_self, ↓reduceIte]
  have hzero : (((n : ℤ) + -(n : ℤ)) / 2).toNat = 0 := by omega
  have hlen : (((n : ℤ) - -(n : ℤ)) / 2).toNat = n := by omega
  rw [hzero, hlen]
  unfold hadamardB
  simp only [hn0, ↓reduceIte]
  have hsum : ∑ k ∈ Finset.range n,
      (((n - 1).choose k : ℤ) * ((0 : ℕ).choose k : ℤ) * (-1 : ℤ) ^ (n - k - 1)) =
      (-1 : ℤ) ^ (n - 1) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk0)]
    · intro h0
      exact absurd (Finset.mem_range.mpr (by omega)) h0
  rw [hsum]
  push_cast
  rfl

/-- **Theorem 4** (`paper.md`, lines 226–237; Bannink–Buhrman [3]):
Exact closed-form coordinates and finite-sum expansion of `U^n(|0⟩|0⟩)` for every `n : ℕ`. -/
theorem theorem4_hadamard_walk_amplitudes (n : ℕ) :
    (∀ i : ℤ,
      (walkStepOp^[n] (ket 0 0)) (0, i) = (uCoeff n i : ℂ) ∧
      (walkStepOp^[n] (ket 0 0)) (1, i) = (vCoeff n i : ℂ)) ∧
    walkStepOp^[n] (ket 0 0) =
      ∑ i ∈ Finset.Icc (-(n : ℤ)) n,
        ((uCoeff n i : ℂ) • ket 0 i + (vCoeff n i : ℂ) • ket 1 i) := by
  have hcoord : ∀ m : ℕ, ∀ i : ℤ,
      (walkStepOp^[m] (ket 0 0)) (0, i) = (uCoeff m i : ℂ) ∧
      (walkStepOp^[m] (ket 0 0)) (1, i) = (vCoeff m i : ℂ) := by
    intro m
    induction m with
    | zero =>
      intro i
      simp only [Function.iterate_zero_apply, ket_apply, Prod.mk.injEq, true_and,
        Fin.one_eq_zero_iff, Nat.reduceEqDiff, false_and, ↓reduceIte]
      by_cases hi : i = 0
      · subst hi
        simp [uCoeff, vCoeff, hadamardA, hadamardB]
      · have hnot : ¬ (Even i ∧ (0 : ℤ) ≤ i ∧ i ≤ 0) := by rintro ⟨_, h1, h2⟩; omega
        simp [hi, uCoeff, vCoeff, hnot]
    | succ m ih =>
      intro i
      have hsqrt : (Real.sqrt 2)⁻¹ * (Real.sqrt ((2 : ℝ) ^ m))⁻¹ =
          (Real.sqrt ((2 : ℝ) ^ (m + 1)))⁻¹ := by
        rw [← mul_inv, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), pow_succ']
      rw [Function.iterate_succ_apply', walkStepOp_apply_zero, walkStepOp_apply_one,
        (ih (i - 1)).1, (ih (i - 1)).2, (ih (i + 1)).1, (ih (i + 1)).2]
      have hreal_u : (Real.sqrt 2)⁻¹ * (uCoeff m (i - 1) + vCoeff m (i - 1)) =
          uCoeff (m + 1) i := by
        unfold uCoeff vCoeff
        have hpar : Even (((m + 1 : ℕ) : ℤ) + i) ↔ Even ((m : ℤ) + (i - 1)) := by
          constructor
          · rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
          · rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
        by_cases h1 : Even (((m + 1 : ℕ) : ℤ) + i) ∧ -((m + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ (m + 1 : ℕ)
        · simp only [h1, and_self, ↓reduceIte]
          by_cases hlo : i = -((m + 1 : ℕ) : ℤ)
          · subst hlo
            have hnot : ¬ (Even ((m : ℤ) + (-((m + 1 : ℕ) : ℤ) - 1)) ∧
                -(m : ℤ) ≤ -((m + 1 : ℕ) : ℤ) - 1 ∧ -((m + 1 : ℕ) : ℤ) - 1 ≤ (m : ℤ)) := by
              omega
            simp only [hnot, ↓reduceIte]
            have hr0 : ((((m + 1 : ℕ) : ℤ) + -((m + 1 : ℕ) : ℤ)) / 2).toNat = 0 := by omega
            have hl1 : ((((m + 1 : ℕ) : ℤ) - -((m + 1 : ℕ) : ℤ)) / 2).toNat = m + 1 := by omega
            rw [hr0, hl1, hadamardA_zero_succ]
            simp
          · rcases h1.1 with ⟨k, hk⟩
            have hprev : Even ((m : ℤ) + (i - 1)) ∧ -(m : ℤ) ≤ i - 1 ∧ i - 1 ≤ (m : ℤ) :=
              ⟨hpar.mp ⟨k, hk⟩, by omega, by omega⟩
            simp only [hprev, and_self, ↓reduceIte]
            set r := (((m : ℤ) + (i - 1)) / 2).toNat
            set l := (((m : ℤ) - (i - 1)) / 2).toNat
            have hr_succ : ((((m + 1 : ℕ) : ℤ) + i) / 2).toNat = r + 1 := by omega
            have hl_eq : ((((m + 1 : ℕ) : ℤ) - i) / 2).toNat = l := by omega
            rw [hr_succ, hl_eq, hadamardA_succ_left]
            push_cast
            calc
              (Real.sqrt 2)⁻¹ *
                  ((Real.sqrt ((2 : ℝ) ^ m))⁻¹ * (hadamardA r l : ℝ) +
                   (Real.sqrt ((2 : ℝ) ^ m))⁻¹ * (hadamardB r l : ℝ))
                  = ((Real.sqrt 2)⁻¹ * (Real.sqrt ((2 : ℝ) ^ m))⁻¹) *
                      ((hadamardA r l : ℝ) + (hadamardB r l : ℝ)) := by ring
              _ = (Real.sqrt ((2 : ℝ) ^ (m + 1)))⁻¹ *
                      ((hadamardA r l : ℝ) + (hadamardB r l : ℝ)) := by rw [hsqrt]
        · have hnot : ¬ (Even ((m : ℤ) + (i - 1)) ∧ -(m : ℤ) ≤ i - 1 ∧ i - 1 ≤ (m : ℤ)) := by
            intro hp
            apply h1
            exact ⟨hpar.mpr hp.1, by omega, by omega⟩
          simp only [h1, hnot, ↓reduceIte]
          ring
      have hreal_v : (Real.sqrt 2)⁻¹ * (uCoeff m (i + 1) - vCoeff m (i + 1)) =
          vCoeff (m + 1) i := by
        unfold uCoeff vCoeff
        have hpar : Even (((m + 1 : ℕ) : ℤ) + i) ↔ Even ((m : ℤ) + (i + 1)) := by
          constructor
          · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
          · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
        by_cases h1 : Even (((m + 1 : ℕ) : ℤ) + i) ∧ -((m + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ (m + 1 : ℕ)
        · simp only [h1, and_self, ↓reduceIte]
          by_cases hhi : i = ((m + 1 : ℕ) : ℤ)
          · subst hhi
            have hnot : ¬ (Even ((m : ℤ) + (((m + 1 : ℕ) : ℤ) + 1)) ∧
                -(m : ℤ) ≤ (((m + 1 : ℕ) : ℤ) + 1) ∧ (((m + 1 : ℕ) : ℤ) + 1) ≤ (m : ℤ)) := by
              omega
            simp only [hnot, ↓reduceIte]
            have hl0 : ((((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) / 2).toNat = 0 := by omega
            rw [hl0]
            simp [hadamardB]
          · rcases h1.1 with ⟨k, hk⟩
            have hprev : Even ((m : ℤ) + (i + 1)) ∧ -(m : ℤ) ≤ i + 1 ∧ i + 1 ≤ (m : ℤ) :=
              ⟨hpar.mp ⟨k, hk⟩, by omega, by omega⟩
            simp only [hprev, and_self, ↓reduceIte]
            set r := (((m : ℤ) + (i + 1)) / 2).toNat
            set l := (((m : ℤ) - (i + 1)) / 2).toNat
            have hr_eq : ((((m + 1 : ℕ) : ℤ) + i) / 2).toNat = r := by omega
            have hl_succ : ((((m + 1 : ℕ) : ℤ) - i) / 2).toNat = l + 1 := by omega
            rw [hr_eq, hl_succ, hadamardB_succ_right]
            push_cast
            calc
              (Real.sqrt 2)⁻¹ *
                  ((Real.sqrt ((2 : ℝ) ^ m))⁻¹ * (hadamardA r l : ℝ) -
                   (Real.sqrt ((2 : ℝ) ^ m))⁻¹ * (hadamardB r l : ℝ))
                  = ((Real.sqrt 2)⁻¹ * (Real.sqrt ((2 : ℝ) ^ m))⁻¹) *
                      ((hadamardA r l : ℝ) - (hadamardB r l : ℝ)) := by ring
              _ = (Real.sqrt ((2 : ℝ) ^ (m + 1)))⁻¹ *
                      ((hadamardA r l : ℝ) - (hadamardB r l : ℝ)) := by rw [hsqrt]
        · have hnot : ¬ (Even ((m : ℤ) + (i + 1)) ∧ -(m : ℤ) ≤ i + 1 ∧ i + 1 ≤ (m : ℤ)) := by
            intro hp
            apply h1
            exact ⟨hpar.mpr hp.1, by omega, by omega⟩
          simp only [h1, hnot, ↓reduceIte]
          ring
      constructor
      · rw [← Complex.ofReal_inv, ← Complex.ofReal_add, ← Complex.ofReal_mul, hreal_u]
      · rw [← Complex.ofReal_inv, ← Complex.ofReal_sub, ← Complex.ofReal_mul, hreal_v]
  refine ⟨hcoord n, ?_⟩
  ext ⟨c, j⟩
  have hsum_eval : ∀ s : Finset ℤ,
      (∑ i ∈ s, ((uCoeff n i : ℂ) • ket 0 i + (vCoeff n i : ℂ) • ket 1 i)) (c, j) =
      ∑ i ∈ s, ((uCoeff n i : ℂ) * ket 0 i (c, j) + (vCoeff n i : ℂ) * ket 1 i (c, j)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
      change ((uCoeff n a : ℂ) * ket 0 a (c, j) + (vCoeff n a : ℂ) * ket 1 a (c, j)) + _ = _
      rfl
  rw [hsum_eval]
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
  · rw [(hcoord n j).1]
    by_cases hj : j ∈ Finset.Icc (-(n : ℤ)) n
    · rw [Finset.sum_eq_single j]
      · simp [ket_apply]
      · intro i _ hij
        simp [ket_apply, hij.symm]
      · intro h; exact absurd hj h
    · have hnot : ¬ (Even ((n : ℤ) + j) ∧ -(n : ℤ) ≤ j ∧ j ≤ (n : ℤ)) := fun h ↦
        hj (Finset.mem_Icc.mpr ⟨h.2.1, h.2.2⟩)
      have h0 : uCoeff n j = 0 := by
        unfold uCoeff
        simp only [hnot, ↓reduceIte]
      rw [h0, Complex.ofReal_zero]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hij : j ≠ i := fun h ↦ hj (h ▸ hi)
      simp [ket_apply, hij]
  · rw [(hcoord n j).2]
    by_cases hj : j ∈ Finset.Icc (-(n : ℤ)) n
    · rw [Finset.sum_eq_single j]
      · simp [ket_apply]
      · intro i _ hij
        simp [ket_apply, hij.symm]
      · intro h; exact absurd hj h
    · have hnot : ¬ (Even ((n : ℤ) + j) ∧ -(n : ℤ) ≤ j ∧ j ≤ (n : ℤ)) := fun h ↦
        hj (Finset.mem_Icc.mpr ⟨h.2.1, h.2.2⟩)
      have h0 : vCoeff n j = 0 := by
        unfold vCoeff
        simp only [hnot, ↓reduceIte]
      rw [h0, Complex.ofReal_zero]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hij : j ≠ i := fun h ↦ hj (h ▸ hi)
      simp [ket_apply, hij]

/-- **Symmetric initial state symmetry** (`paper.md`, line 224):
Starting from `symInitState = (|0⟩ - i|1⟩)|0⟩ / √2`, the position distribution is symmetric for
all `n : ℕ` and `x : ℤ`: `P(n, x) = P(n, -x)`. -/
theorem symInitState_distribution_symmetric (n : ℕ) (x : ℤ) :
    walkPositionProb symInitState n x = walkPositionProb symInitState n (-x) := by
  have hlin : ∀ m : ℕ, walkStepOp^[m] symInitState =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        (walkStepOp^[m] (ket 0 0) - Complex.I • walkStepOp^[m] (ket 1 0)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, map_smul, map_sub, map_smul]
  have hformula : ∀ y : ℤ,
      walkPositionProb symInitState n y =
        (walkPositionProb (ket 0 0) n y + walkPositionProb (ket 0 0) n (-y)) / 2 := by
    intro y
    rcases (theorem4_hadamard_walk_amplitudes n).1 y with ⟨hu, hv⟩
    rcases (theorem4_hadamard_walk_amplitudes n).1 (-y) with ⟨hu', hv'⟩
    rcases walkStepOp_iterate_ket_one_eq n y with ⟨h10, h11⟩
    rw [hv'] at h10
    rw [hu'] at h11
    have hnorm_ri : ∀ a b : ℝ, ‖(a : ℂ) - Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
      intro a b
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have hsq2 : ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        inv_pow, Real.sq_sqrt (by norm_num)]
    unfold walkPositionProb
    rw [hlin n, lp.coeFn_smul, lp.coeFn_sub, lp.coeFn_smul,
      Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hu, hv, h10, h11, norm_mul, norm_mul, mul_pow, mul_pow, hsq2]
    have hreal0 : (-1 : ℂ) ^ (n + 1) * (vCoeff n (-y) : ℂ) =
        (((-1 : ℝ) ^ (n + 1) * vCoeff n (-y) : ℝ) : ℂ) := by push_cast; rfl
    have hreal1 : (-1 : ℂ) ^ n * (uCoeff n (-y) : ℂ) =
        (((-1 : ℝ) ^ n * uCoeff n (-y) : ℝ) : ℂ) := by push_cast; rfl
    rw [hreal0, hreal1, hnorm_ri, hnorm_ri]
    rw [hu', hv', Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, sq_abs, sq_abs, mul_pow, mul_pow,
      show ((-1 : ℝ) ^ (n + 1)) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      show ((-1 : ℝ) ^ n) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    ring
  rw [hformula x, hformula (-x), neg_neg, add_comm]

/-- **Theorem 5** (`paper.md`, lines 240–248):
Explicit position probability distribution `p(S_n = i)` for the Hadamard quantum walk started at
`|0⟩|0⟩`, including vanishing outside parity/light-cone and boundary values
`p(S_n = ±n) = 1 / 2^n`. -/
theorem theorem5_hadamard_walk_prob (n : ℕ) :
    (∀ i : ℤ, ¬ Even ((n : ℤ) + i) ∨ |i| > n → walkPositionProb (ket 0 0) n i = 0) ∧
    (∀ i : ℤ, walkPositionProb (ket 0 0) n i = uCoeff n i ^ 2 + vCoeff n i ^ 2) ∧
    walkPositionProb (ket 0 0) n n = ((2 : ℝ) ^ n)⁻¹ ∧
    walkPositionProb (ket 0 0) n (-(n : ℤ)) = ((2 : ℝ) ^ n)⁻¹ := by
  have hgen : ∀ i : ℤ, walkPositionProb (ket 0 0) n i = uCoeff n i ^ 2 + vCoeff n i ^ 2 := by
    intro i
    rcases (theorem4_hadamard_walk_amplitudes n).1 i with ⟨hu, hv⟩
    unfold walkPositionProb
    rw [hu, hv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  refine ⟨?_, hgen, ?_, ?_⟩
  · intro i hi
    rw [hgen i]
    have hnot : ¬ (Even ((n : ℤ) + i) ∧ -(n : ℤ) ≤ i ∧ i ≤ n) := by
      rintro ⟨hev, hlo, hhi⟩
      rcases hi with hodd | hgt
      · exact hodd hev
      · have : |i| ≤ (n : ℤ) := abs_le.mpr ⟨hlo, hhi⟩
        omega
    simp [uCoeff, vCoeff, hnot]
  · rw [hgen n, uCoeff_self, vCoeff_self, zero_pow two_ne_zero, add_zero, inv_pow,
      Real.sq_sqrt (by positivity)]
  · cases n with
    | zero =>
      simp only [Nat.cast_zero, neg_zero]
      rw [hgen 0]
      simp [uCoeff, vCoeff, hadamardA, hadamardB]
    | succ m =>
      rw [hgen (-((m + 1 : ℕ) : ℤ)), uCoeff_neg_self (Nat.succ_pos m),
        vCoeff_neg_self (Nat.succ_pos m), zero_pow two_ne_zero, zero_add, mul_pow, inv_pow,
        Real.sq_sqrt (by positivity),
        show ((-1 : ℝ) ^ (m + 1 - 1)) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        mul_one]

/-! ### Explicit 4-step Examples (Section II.3, lines 170–222) -/

/-- **Example 1** (`paper.md`, lines 170–194): Verification of the full probability table for
`n = 0, 1, 2, 3, 4` starting from `|0⟩|0⟩`. -/
theorem example1_distribution_0_to_4 :
    walkPositionProb (ket 0 0) 0 0 = 1 ∧
    walkPositionProb (ket 0 0) 1 (-1) = 1 / 2 ∧
    walkPositionProb (ket 0 0) 1 1 = 1 / 2 ∧
    walkPositionProb (ket 0 0) 2 (-2) = 1 / 4 ∧
    walkPositionProb (ket 0 0) 2 0 = 1 / 2 ∧
    walkPositionProb (ket 0 0) 2 2 = 1 / 4 ∧
    walkPositionProb (ket 0 0) 3 (-3) = 1 / 8 ∧
    walkPositionProb (ket 0 0) 3 (-1) = 1 / 8 ∧
    walkPositionProb (ket 0 0) 3 1 = 5 / 8 ∧
    walkPositionProb (ket 0 0) 3 3 = 1 / 8 ∧
    walkPositionProb (ket 0 0) 4 (-4) = 1 / 16 ∧
    walkPositionProb (ket 0 0) 4 (-2) = 2 / 16 ∧
    walkPositionProb (ket 0 0) 4 0 = 2 / 16 ∧
    walkPositionProb (ket 0 0) 4 2 = 10 / 16 ∧
    walkPositionProb (ket 0 0) 4 4 = 1 / 16 := by
  have h := fun n i ↦ (theorem5_hadamard_walk_prob n).2.1 i
  have hsq : ∀ n : ℕ, ((Real.sqrt ((2 : ℝ) ^ n))⁻¹) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := fun n ↦ by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [h]
    unfold uCoeff vCoeff
    simp only [show ∀ a b : ℤ, Even (a + b) ↔ (a + b) % 2 = 0 from
      fun a b ↦ Int.even_iff]
    norm_num [hadamardA, hadamardB, Finset.sum_Icc_succ_top, Finset.sum_range_succ, Nat.choose,
      mul_pow, hsq]

/-- **Example 2** (`paper.md`, lines 197–222): Verification of the full probability table for
`n = 0, 1, 2, 3, 4` starting from `|1⟩|0⟩` (exact mirror image of Example 1). -/
theorem example2_distribution_0_to_4 :
    walkPositionProb (ket 1 0) 0 0 = 1 ∧
    walkPositionProb (ket 1 0) 1 (-1) = 1 / 2 ∧
    walkPositionProb (ket 1 0) 1 1 = 1 / 2 ∧
    walkPositionProb (ket 1 0) 2 (-2) = 1 / 4 ∧
    walkPositionProb (ket 1 0) 2 0 = 1 / 2 ∧
    walkPositionProb (ket 1 0) 2 2 = 1 / 4 ∧
    walkPositionProb (ket 1 0) 3 (-3) = 1 / 8 ∧
    walkPositionProb (ket 1 0) 3 (-1) = 5 / 8 ∧
    walkPositionProb (ket 1 0) 3 1 = 1 / 8 ∧
    walkPositionProb (ket 1 0) 3 3 = 1 / 8 ∧
    walkPositionProb (ket 1 0) 4 (-4) = 1 / 16 ∧
    walkPositionProb (ket 1 0) 4 (-2) = 10 / 16 ∧
    walkPositionProb (ket 1 0) 4 0 = 2 / 16 ∧
    walkPositionProb (ket 1 0) 4 2 = 2 / 16 ∧
    walkPositionProb (ket 1 0) 4 4 = 1 / 16 := by
  simp_rw [walkPositionProb_ket_one_symmetry]
  rcases example1_distribution_0_to_4 with
    ⟨h00, h1m, h1p, h2m, h20, h2p, h3m3, h3m1, h3p1, h3p3, h4m4, h4m2, h40, h4p2, h4p4⟩
  refine ⟨by simpa using h00, by simpa using h1p, by simpa using h1m,
    by simpa using h2p, by simpa using h20, by simpa using h2m,
    by simpa using h3p3, by simpa using h3p1, by simpa using h3m1, by simpa using h3m3,
    by simpa using h4p4, by simpa using h4p2, by simpa using h40,
    by simpa using h4m2, by simpa using h4m4⟩

end Papers.arxiv_2309_11997

end
