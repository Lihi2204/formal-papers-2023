module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahay Harshvardhan, Sanil Jain, James E.
   McClure, Caleb McIrvin, Ngoc Quy Tran, "Simulating Noisy Quantum Circuits for Cryptographic
   Algorithms", arXiv:2306.02111, https://arxiv.org/abs/2306.02111. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02111.GHZ
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hidden Shift Quantum Algorithm and Bent-Function Circuit (`arXiv:2306.02111`, §3.3)

This module formalizes the seven-step Hidden Shift quantum algorithm described in Section 3.3
(`sec:HS`, `main.tex:340–360`) of `arXiv:2306.02111` (following Roetteler's bent-function circuit
and van Dam–Hallgren–Ip) both at the state-vector / Walsh–Hadamard level and as an explicit
gate-level `Cslib.Quantum.Circuit` built from Hadamard, NOT, and controlled-`Z` gates.

## Main definitions

* `Papers.arxiv_2306_02111.hadamardAll`: the full-register Hadamard transform `H^{⊗ |K|}`.
* `Papers.arxiv_2306_02111.phaseOracleMap`: the phase oracle `|x⟩ ↦ (-1)^{f x} |x⟩`.
* `Papers.arxiv_2306_02111.hiddenShiftState`: the final state
  `H^{⊗ n} O_h H^{⊗ n} O_f H^{⊗ n} |0^n⟩` of the 7-step algorithm (`main.tex:351–360`).
* `Papers.arxiv_2306_02111.IsBentWithDual`, `IsSelfDualBent`: bent and self-dual bent Boolean
  functions characterized via their Walsh–Hadamard transform.
* `Papers.arxiv_2306_02111.innerProductBent`: the canonical `2m`-qubit self-dual bent function
  `x ↦ ∑ i, x_{2i} ∧ x_{2i+1}`.
* `Papers.arxiv_2306_02111.hiddenShiftCircuit`: explicit gate-level `Circuit (2 * m)` using
  `Gate.hadamard`, `Gate.not`, and `Gate.controlled Gate.pauliZ` (`CZ`).

## Main results

* `Papers.arxiv_2306_02111.hiddenShiftState_apply`: exact final amplitude formula for arbitrary
  Boolean functions `f` and `h`.
* `Papers.arxiv_2306_02111.hiddenShiftState_eq_ket_of_bent`,
  `hiddenShift_measure_eq_one_of_bent`: for any bent function `g` with dual `gDual` and
  `f x = g (x + s)`, the algorithm deterministically outputs `|s⟩` and measures `s` with
  probability `1`.
* `Papers.arxiv_2306_02111.hiddenShiftState_eq_ket_of_selfDualBent`: when `g` is self-dual
  bent, Step 5 queries `O_g` directly (matching `main.tex:357`) and recovers `s` with certainty.
* `Papers.arxiv_2306_02111.isSelfDualBent_innerProductBent`: `innerProductBent m` is self-dual
  bent for every `m : ℕ`.
* `Papers.arxiv_2306_02111.run_hiddenShiftCircuit`, `measure_hiddenShiftCircuit`: the explicit
  gate-level circuit `hiddenShiftCircuit m s` prepares `|s⟩` from `|0^{2m}⟩` and measures `s` with
  probability `1`.
* `Papers.arxiv_2306_02111.hiddenShift_fails_zero_fn`: counterexample witnessing that the 7-step
  algorithm fails on non-bent functions (e.g., constant `g ≡ 0`).
-/

public section

namespace Papers.arxiv_2306_02111

open Cslib.Quantum Cslib.BitString Matrix Finset

/-! ### Full-Register Hadamard Transform and Phase Oracles -/

/-- The full-register Hadamard transform `H^{⊗ |K|}` acting on `EuclideanSpace ℂ (K → Bool)`,
defined via `Cslib.Quantum.hadamardTransform`. -/
noncomputable def hadamardAll (K : Type*) [Fintype K] [DecidableEq K] :
    EuclideanSpace ℂ (K → Bool) →ₗᵢ[ℂ] EuclideanSpace ℂ (K → Bool) :=
  hadamardTransform (Equiv.prodUnique (K → Bool) Unit).symm

section AbstractHiddenShift

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Entrywise formula for `hadamardAll`. -/
theorem hadamardAll_apply (ψ : EuclideanSpace ℂ (K → Bool)) (y : K → Bool) :
    (hadamardAll K ψ).ofLp y =
      (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) *
        ∑ x : K → Bool, ((signVal (x ⬝ᵥ y) : ℝ) : ℂ) * ψ.ofLp x := by
  rw [hadamardAll, hadamardTransform_apply]
  rfl

/-- Action of `hadamardAll` on a computational basis state `|x⟩`. -/
theorem hadamardAll_ket (x y : K → Bool) :
    (hadamardAll K (ket x)).ofLp y =
      (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) * ((signVal (x ⬝ᵥ y) : ℝ) : ℂ) := by
  rw [hadamardAll, hadamardTransform_ket]
  simp

/-- The phase oracle `O_f : |x⟩ ↦ (-1)^{f x} |x⟩` as a linear isometry on `K → Bool` qubits. -/
noncomputable def phaseOracleMap (f : (K → Bool) → Bool) :
    EuclideanSpace ℂ (K → Bool) →ₗᵢ[ℂ] EuclideanSpace ℂ (K → Bool) where
  toFun ψ := WithLp.toLp 2 fun x => ((signVal (f x) : ℝ) : ℂ) * ψ.ofLp x
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_signVal, one_mul]

/-- Entrywise formula for `phaseOracleMap`. -/
theorem phaseOracleMap_apply (f : (K → Bool) → Bool) (ψ : EuclideanSpace ℂ (K → Bool))
    (x : K → Bool) :
    (phaseOracleMap f ψ).ofLp x = ((signVal (f x) : ℝ) : ℂ) * ψ.ofLp x := by
  rfl

/-- Action of `phaseOracleMap` on a basis state `|x⟩`. -/
theorem phaseOracleMap_ket (f : (K → Bool) → Bool) (x : K → Bool) :
    phaseOracleMap f (ket x) = ((signVal (f x) : ℝ) : ℂ) • ket x := by
  ext y
  rw [phaseOracleMap_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- The final state `H^{⊗ |K|} O_h H^{⊗ |K|} O_f H^{⊗ |K|} |0⟩` produced by Steps 1–6 of the
Hidden Shift quantum algorithm (`main.tex:351–360`). -/
noncomputable def hiddenShiftState (f h : (K → Bool) → Bool) : EuclideanSpace ℂ (K → Bool) :=
  hadamardAll K (phaseOracleMap h (hadamardAll K (phaseOracleMap f (hadamardAll K (ket 0)))))

/-- The Hidden Shift final state is a unit vector for all Boolean functions `f` and `h`. -/
theorem norm_hiddenShiftState (f h : (K → Bool) → Bool) :
    ‖hiddenShiftState f h‖ = 1 := by
  simp only [hiddenShiftState, LinearIsometry.norm_map, norm_ket]

/-- Exact final amplitude of `hiddenShiftState f h` at any basis string `w : K → Bool`. -/
theorem hiddenShiftState_apply (f h : (K → Bool) → Bool) (w : K → Bool) :
    (hiddenShiftState f h).ofLp w =
      ((((2 : ℝ) ^ Fintype.card K)⁻¹ * (Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) *
        ∑ y : K → Bool, ((signVal (y ⬝ᵥ w) : ℝ) : ℂ) * ((signVal (h y) : ℝ) : ℂ) *
          ∑ x : K → Bool, ((signVal (x ⬝ᵥ y) : ℝ) : ℂ) * ((signVal (f x) : ℝ) : ℂ) := by
  have hsq :
      (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) =
        ((((2 : ℝ) ^ Fintype.card K)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [hiddenShiftState, hadamardAll_apply]
  simp only [phaseOracleMap_apply]
  simp_rw [hadamardAll_apply, phaseOracleMap_apply, hadamardAll_ket]
  simp only [zero_dotProduct, Bool.zero_eq_false, signVal_false, Complex.ofReal_one, mul_one]
  calc
    (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) *
        ∑ y : K → Bool, ((signVal (y ⬝ᵥ w) : ℝ) : ℂ) *
          (((signVal (h y) : ℝ) : ℂ) *
            ((((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) *
              ∑ x : K → Bool, ((signVal (x ⬝ᵥ y) : ℝ) : ℂ) *
                (((signVal (f x) : ℝ) : ℂ) *
                  (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ))))
      = (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ) : ℂ) *
          ∑ y : K → Bool, ((signVal (y ⬝ᵥ w) : ℝ) : ℂ) * ((signVal (h y) : ℝ) : ℂ) *
            ∑ x : K → Bool, ((signVal (x ⬝ᵥ y) : ℝ) : ℂ) * ((signVal (f x) : ℝ) : ℂ) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
    _ = _ := by
        rw [hsq, Complex.ofReal_mul]

/-! ### Walsh–Hadamard Transform and Bent Functions -/

/-- The unnormalized Walsh–Hadamard sum `∑_x (-1)^{g x} (-1)^{x · y}` of a Boolean function `g`. -/
noncomputable def walshSumReal (g : (K → Bool) → Bool) (y : K → Bool) : ℝ :=
  ∑ x : K → Bool, signVal (g x) * signVal (x ⬝ᵥ y)

/-- A Boolean function `g : (K → Bool) → Bool` is **bent with dual `gDual`** if every
Walsh–Hadamard coefficient satisfies `∑_x (-1)^{g x + x · y} = 2^{|K|/2} (-1)^{gDual y}`. -/
def IsBentWithDual (g gDual : (K → Bool) → Bool) : Prop :=
  ∀ y : K → Bool, walshSumReal g y = Real.sqrt (2 ^ Fintype.card K) * signVal (gDual y)

/-- A Boolean function `g : (K → Bool) → Bool` is **self-dual bent** if it is bent with dual
`gDual = g`. -/
def IsSelfDualBent (g : (K → Bool) → Bool) : Prop :=
  IsBentWithDual g g

/-- Shifting the input of `g` by `s` multiplies its Walsh–Hadamard sum at `y` by `(-1)^{s · y}`. -/
theorem walshSumReal_shift {f g : (K → Bool) → Bool} (s : K → Bool)
    (hf : ∀ x, f x = g (x + s)) (y : K → Bool) :
    walshSumReal f y = signVal (s ⬝ᵥ y) * walshSumReal g y := by
  unfold walshSumReal
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => ?_
  change signVal (f x) * signVal (x ⬝ᵥ y) =
    signVal (s ⬝ᵥ y) * (signVal (g (x + s)) * signVal ((x + s) ⬝ᵥ y))
  rw [hf]
  have hdot : (x + s) ⬝ᵥ y = (x ⬝ᵥ y ^^ s ⬝ᵥ y) := by
    rw [add_dotProduct]; rfl
  rw [hdot, signVal_xor]
  have hsq : signVal (s ⬝ᵥ y) * signVal (s ⬝ᵥ y) = 1 := signVal_mul_self _
  calc
    signVal (g (x + s)) * signVal (x ⬝ᵥ y)
      = signVal (g (x + s)) * (signVal (s ⬝ᵥ y) * signVal (s ⬝ᵥ y)) * signVal (x ⬝ᵥ y) := by
        rw [hsq, mul_one]
    _ = signVal (s ⬝ᵥ y) * (signVal (g (x + s)) * (signVal (x ⬝ᵥ y) * signVal (s ⬝ᵥ y))) := by
        ring

/-- **Hidden Shift correctness for bent functions** (`main.tex:343, 351–360`): if `g` is bent with
dual `gDual` and `f x = g (x + s)` for every `x`, then Steps 1–6 prepare the exact basis state
`|s⟩`. -/
theorem hiddenShiftState_eq_ket_of_bent {f g gDual : (K → Bool) → Bool} {s : K → Bool}
    (hf : ∀ x, f x = g (x + s)) (hbent : IsBentWithDual g gDual) :
    hiddenShiftState f gDual = ket s := by
  ext w
  rw [hiddenShiftState_apply, ket_apply]
  have hinner : ∀ y : K → Bool,
      ∑ x : K → Bool, ((signVal (x ⬝ᵥ y) : ℝ) : ℂ) * ((signVal (f x) : ℝ) : ℂ) =
        ((Real.sqrt (2 ^ Fintype.card K) : ℝ) : ℂ) *
          ((signVal (s ⬝ᵥ y) : ℝ) : ℂ) * ((signVal (gDual y) : ℝ) : ℂ) := by
    intro y
    have hw :
        ∑ x : K → Bool, ((signVal (x ⬝ᵥ y) : ℝ) : ℂ) * ((signVal (f x) : ℝ) : ℂ) =
          ((walshSumReal f y : ℝ) : ℂ) := by
      unfold walshSumReal
      push_cast
      refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hw, walshSumReal_shift s hf y, hbent y]
    push_cast
    ring
  simp_rw [hinner]
  have hsum :
      ∑ y : K → Bool,
          ((signVal (y ⬝ᵥ w) : ℝ) : ℂ) * ((signVal (gDual y) : ℝ) : ℂ) *
            (((Real.sqrt (2 ^ Fintype.card K) : ℝ) : ℂ) *
              ((signVal (s ⬝ᵥ y) : ℝ) : ℂ) * ((signVal (gDual y) : ℝ) : ℂ)) =
        ((Real.sqrt (2 ^ Fintype.card K) : ℝ) : ℂ) *
          ((∑ y : K → Bool, signVal (w ⬝ᵥ y) * signVal (s ⬝ᵥ y) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsq : ((signVal (gDual y) : ℝ) : ℂ) * ((signVal (gDual y) : ℝ) : ℂ) = 1 := by
      exact_mod_cast signVal_mul_self (gDual y)
    rw [dotProduct_comm y w]
    calc
      ((signVal (w ⬝ᵥ y) : ℝ) : ℂ) * ((signVal (gDual y) : ℝ) : ℂ) *
          (((Real.sqrt (2 ^ Fintype.card K) : ℝ) : ℂ) *
            ((signVal (s ⬝ᵥ y) : ℝ) : ℂ) * ((signVal (gDual y) : ℝ) : ℂ))
        = ((Real.sqrt (2 ^ Fintype.card K) : ℝ) : ℂ) *
            (((signVal (w ⬝ᵥ y) : ℝ) : ℂ) * ((signVal (s ⬝ᵥ y) : ℝ) : ℂ)) *
            (((signVal (gDual y) : ℝ) : ℂ) * ((signVal (gDual y) : ℝ) : ℂ)) := by ring
      _ = ((Real.sqrt (2 ^ Fintype.card K) : ℝ) : ℂ) *
            (((signVal (w ⬝ᵥ y) : ℝ) : ℂ) * ((signVal (s ⬝ᵥ y) : ℝ) : ℂ)) := by
          rw [hsq, mul_one]
  rw [hsum, sum_signVal_dotProduct_mul_signVal_dotProduct]
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (2 ^ Fintype.card K) := Real.sqrt_pos.mpr (by positivity)
  have hpow_ne : (((2 : ℝ) ^ Fintype.card K : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 : ℝ) ^ Fintype.card K ≠ 0 by positivity)
  have hsqrt_ne : ((Real.sqrt (2 ^ Fintype.card K) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hsqrt_pos.ne'
  split_ifs with hws
  · push_cast
    field_simp [hpow_ne, hsqrt_ne]
  · simp

/-- Step 7 measurement recovers `s` with probability `1` for any bent function `g` with dual
`gDual` (`main.tex:359`). -/
theorem hiddenShift_measure_eq_one_of_bent {f g gDual : (K → Bool) → Bool} {s : K → Bool}
    (hf : ∀ x, f x = g (x + s)) (hbent : IsBentWithDual g gDual) :
    measure (hiddenShiftState f gDual) (norm_hiddenShiftState f gDual) s = 1 := by
  rw [measure_apply, hiddenShiftState_eq_ket_of_bent hf hbent, ket_apply]
  simp

/-- **Self-dual bent Hidden Shift correctness**: when `g` is self-dual bent, querying `O_g`
directly in Step 5 (`main.tex:357`) prepares `|s⟩` and measures `s` with probability `1`. -/
theorem hiddenShiftState_eq_ket_of_selfDualBent {f g : (K → Bool) → Bool} {s : K → Bool}
    (hf : ∀ x, f x = g (x + s)) (hbent : IsSelfDualBent g) :
    hiddenShiftState f g = ket s :=
  hiddenShiftState_eq_ket_of_bent hf hbent

/-- Measurement recovers `s` with probability `1` for any self-dual bent function `g`. -/
theorem hiddenShift_measure_eq_one_of_selfDualBent {f g : (K → Bool) → Bool} {s : K → Bool}
    (hf : ∀ x, f x = g (x + s)) (hbent : IsSelfDualBent g) :
    measure (hiddenShiftState f g) (norm_hiddenShiftState f g) s = 1 :=
  hiddenShift_measure_eq_one_of_bent hf hbent

end AbstractHiddenShift

/-! ### Canonical `2m`-Qubit Self-Dual Bent Function Family -/

/-- Splitting a `2m`-bit string into its even-indexed and odd-indexed `m`-bit halves. -/
def evenOddEquiv (m : ℕ) : (Fin (2 * m) → Bool) ≃ (Fin m → Bool) × (Fin m → Bool) where
  toFun x := (fun i => x ⟨2 * i.val, by omega⟩, fun i => x ⟨2 * i.val + 1, by omega⟩)
  invFun p k :=
    if h : k.val % 2 = 0 then
      p.1 ⟨k.val / 2, by omega⟩
    else
      p.2 ⟨k.val / 2, by omega⟩
  left_inv x := by
    funext k
    by_cases h : k.val % 2 = 0
    · simp only [h, ↓reduceDIte]
      exact congrArg x (Fin.ext (by dsimp; omega))
    · simp only [h, ↓reduceDIte]
      exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv p := by
    ext i
    · have h : (2 * i.val) % 2 = 0 := by omega
      simp only [h, ↓reduceDIte]
      exact congrArg p.1 (Fin.ext (by dsimp; omega))
    · have h : (2 * i.val + 1) % 2 ≠ 0 := by omega
      simp only [h, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp; omega))

/-- The canonical inner-product bent function on `2m` qubits:
`innerProductBent m x = ∑_{i < m} (x_{2i} ∧ x_{2i+1}) (mod 2)`. -/
def innerProductBent (m : ℕ) (x : Fin (2 * m) → Bool) : Bool :=
  (evenOddEquiv m x).1 ⬝ᵥ (evenOddEquiv m x).2

private theorem dotProduct_evenOdd (m : ℕ) (x y : Fin (2 * m) → Bool) :
    x ⬝ᵥ y = (evenOddEquiv m x).1 ⬝ᵥ (evenOddEquiv m y).1 +
      (evenOddEquiv m x).2 ⬝ᵥ (evenOddEquiv m y).2 := by
  unfold dotProduct
  have hsplit :
      ∑ k : Fin (2 * m), x k * y k =
        ∑ i : Fin m, (x ⟨2 * i.val, by omega⟩ * y ⟨2 * i.val, by omega⟩ +
          x ⟨2 * i.val + 1, by omega⟩ * y ⟨2 * i.val + 1, by omega⟩) := by
    let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
      { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
        invFun := fun k => (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
        left_inv := fun ⟨i, b⟩ => by
          ext
          · dsimp; omega
          · dsimp; omega
        right_inv := fun k => by
          apply Fin.ext; dsimp; omega }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    simp [e]
  rw [hsplit, Finset.sum_add_distrib]
  rfl

/-- For every `m : ℕ`, `innerProductBent m` is a self-dual bent Boolean function on `2m` qubits. -/
theorem isSelfDualBent_innerProductBent (m : ℕ) : IsSelfDualBent (innerProductBent m) := by
  intro y
  unfold walshSumReal
  rw [← (evenOddEquiv m).symm.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ u v : Fin m → Bool,
      signVal (innerProductBent m ((evenOddEquiv m).symm (u, v))) *
          signVal ((evenOddEquiv m).symm (u, v) ⬝ᵥ y) =
        signVal (u ⬝ᵥ (evenOddEquiv m y).1) *
          (signVal (u ⬝ᵥ v) * signVal ((evenOddEquiv m y).2 ⬝ᵥ v)) := by
    intro u v
    rw [innerProductBent, dotProduct_evenOdd m, Equiv.apply_symm_apply]
    have hxor :
        signVal (u ⬝ᵥ (evenOddEquiv m y).1 + v ⬝ᵥ (evenOddEquiv m y).2) =
          signVal (u ⬝ᵥ (evenOddEquiv m y).1) * signVal (v ⬝ᵥ (evenOddEquiv m y).2) :=
      signVal_xor _ _
    rw [hxor, dotProduct_comm v (evenOddEquiv m y).2]
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_signVal_dotProduct_mul_signVal_dotProduct]
  simp only [Fintype.card_fin, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [dotProduct_comm (evenOddEquiv m y).2 (evenOddEquiv m y).1]
  have hsqrt : Real.sqrt ((2 : ℝ) ^ (2 * m)) = (2 : ℝ) ^ m := by
    rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    rw [show (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact Real.sqrt_sq (by positivity)
  rw [hsqrt, innerProductBent]
  ring

/-! ### Gate-Level Hidden Shift Circuit (`Cslib.Quantum.Circuit (2 * m)`) -/

/-- A placed NOT (`X`) gate on wire `i`. -/
noncomputable def placedNot {n : ℕ} (i : Fin n) : PlacedGate n :=
  ⟨1, Gate.not, singleWire i⟩

/-- A placed controlled-`Z` (`CZ`) gate on distinct wires `(c, t)`. -/
noncomputable def placedCZ {n : ℕ} (c t : Fin n) (h : c ≠ t) : PlacedGate n :=
  ⟨2, Gate.controlled Gate.pauliZ, pairWire c t h⟩

/-- Action of a placed NOT gate on a basis state `|x⟩`. -/
theorem placedNot_eval_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (placedNot i).eval (ket x) = ket (Function.update x i (!x i)) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
  change (if ∀ j, (¬∃ k : Fin 1, singleWire i k = j) → y j = x j then
      (Gate.not : Matrix _ _ ℂ) (y ∘ singleWire i) (x ∘ singleWire i) else 0) = _
  rw [Gate.not_apply]
  have heq : y = Function.update x i (!x i) ↔
      (∀ j, (¬∃ k : Fin 1, singleWire i k = j) → y j = x j) ∧
      y ∘ singleWire i = fun _ => !(x ∘ singleWire i) 0 := by
    constructor
    · rintro rfl
      refine ⟨fun j hj => ?_, ?_⟩
      · have hji : j ≠ i := fun h => hj ⟨0, by rw [singleWire_apply]; exact h.symm⟩
        simp [Function.update, hji]
      · funext _; simp [Function.update]
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hji : j = i
      · subst hji
        simpa using congrFun hon 0
      · have hnot : ¬∃ k : Fin 1, singleWire i k = j := fun ⟨k, h⟩ =>
          hji (by rw [singleWire_apply] at h; exact h.symm)
        simp [Function.update, hji, hoff j hnot]
  simp only [heq, ite_and]

/-- Action of a placed `CZ` gate on a basis state `|x⟩`: multiplies by `(-1)^{x c ∧ x t}`. -/
theorem placedCZ_eval_ket {n : ℕ} (c t : Fin n) (h : c ≠ t) (x : Fin n → Bool) :
    (placedCZ c t h).eval (ket x) = ((signVal (x c && x t) : ℝ) : ℂ) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  change (if ∀ j, (¬∃ k : Fin 2, pairWire c t h k = j) → y j = x j then
      (Gate.controlled Gate.pauliZ : Matrix _ _ ℂ)
        (y ∘ pairWire c t h) (x ∘ pairWire c t h) else 0) = _
  simp only [Gate.controlled_apply, Gate.pauliZ_apply, Function.comp_apply,
    pairWire_zero, pairWire_one]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, mul_one]
    cases y c <;> cases y t <;> simp
  · simp only [hyx, ↓reduceIte, mul_zero]
    by_cases hoff : ∀ j, (¬∃ k : Fin 2, pairWire c t h k = j) → y j = x j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hoff)]
      by_cases hc : y c = x c
      · by_cases ht : y t = x t
        · exfalso; apply hyx; funext j
          by_cases hjc : j = c
          · subst hjc; exact hc
          · by_cases hjt : j = t
            · subst hjt; exact ht
            · refine hoff j ?_
              rintro ⟨k, hk⟩
              fin_cases k
              · exact hjc (by simpa using hk.symm)
              · exact hjt (by simpa using hk.symm)
        · simp only [hc, ↓reduceIte]
          cases x c <;> simp [ht]
      · simp [hc]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hoff)]

/-- Circuit applying Hadamard to the first `k` wires (`0, ..., k - 1`) of an `n`-qubit register. -/
noncomputable def hadamardPrefix (n : ℕ) : (k : ℕ) → k ≤ n → Circuit n
  | 0, _ => []
  | k + 1, hk => hadamardPrefix n k (Nat.le_of_succ_le hk) ++ [placedHadamard ⟨k, hk⟩]

/-- Full layer of `n` Hadamard gates `H^{⊗ n}` as a `Cslib.Quantum.Circuit n`. -/
noncomputable def hadamardLayer (n : ℕ) : Circuit n :=
  hadamardPrefix n n (le_refl n)

private theorem hadamardPrefix_eval_ket {n : ℕ} (k : ℕ) (hk : k ≤ n) (x y : Fin n → Bool) :
    ((hadamardPrefix n k hk).eval (ket x)).ofLp y =
      if ∀ j : Fin n, k ≤ j.val → y j = x j then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k *
          ∏ j : Fin k, ((signVal (x ⟨j.val, by omega⟩ && y ⟨j.val, by omega⟩) : ℝ) : ℂ)
      else 0 := by
  induction k generalizing y with
  | zero =>
    simp only [hadamardPrefix, Circuit.eval_nil, ket_apply, pow_zero, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one]
    have hiff : y = x ↔ ∀ j : Fin n, 0 ≤ j.val → y j = x j :=
      ⟨fun h j _ => congrFun h j, fun h => funext fun j => h j (Nat.zero_le _)⟩
    simp only [hiff]
  | succ m ih =>
    rw [hadamardPrefix, Circuit.eval_append]
    simp only [Circuit.eval_cons, Circuit.eval_nil]
    rw [placedHadamard_eval_apply, ih (Nat.le_of_succ_le hk), ih (Nat.le_of_succ_le hk)]
    set idx : Fin n := ⟨m, hk⟩
    have htail : ∀ b : Bool,
        (∀ j : Fin n, m ≤ j.val → Function.update y idx b j = x j) ↔
          (∀ j : Fin n, m + 1 ≤ j.val → y j = x j) ∧ b = x idx := by
      intro b
      constructor
      · intro h
        refine ⟨fun j hj => ?_, ?_⟩
        · have hne : j ≠ idx := fun heq => by
            have := congrArg Fin.val heq; simp [idx] at this; omega
          simpa [Function.update, hne] using h j (by omega)
        · simpa [Function.update] using h idx (le_refl m)
      · rintro ⟨hgt, hb⟩ j hj
        by_cases hji : j = idx
        · subst hji; simpa [Function.update] using hb
        · have hne : j.val ≠ m := fun hv => hji (Fin.ext hv)
          simpa [Function.update, hji] using hgt j (by omega)
    have hprod_upd : ∀ b : Bool,
        ∏ j : Fin m,
            ((signVal (x ⟨j.val, by omega⟩ && Function.update y idx b ⟨j.val, by omega⟩) : ℝ) : ℂ) =
          ∏ j : Fin m, ((signVal (x ⟨j.val, by omega⟩ && y ⟨j.val, by omega⟩) : ℝ) : ℂ) := by
      intro b
      refine Finset.prod_congr rfl fun j _ => ?_
      have hne : (⟨j.val, by omega⟩ : Fin n) ≠ idx := fun heq => by
        have := congrArg Fin.val heq; simp [idx] at this; omega
      simp [Function.update, hne]
    simp only [htail false, htail true, hprod_upd false, hprod_upd true]
    by_cases hgt : ∀ j : Fin n, m + 1 ≤ j.val → y j = x j
    · have hl :
          ((∀ j : Fin n, m + 1 ≤ j.val → y j = x j) ∧ false = x idx) ↔ false = x idx :=
        and_iff_right hgt
      have hr :
          ((∀ j : Fin n, m + 1 ≤ j.val → y j = x j) ∧ true = x idx) ↔ true = x idx :=
        and_iff_right hgt
      rw [ite_eq_left_of_eq_true _ _ (eq_true hgt), Fin.prod_univ_castSucc]
      simp only [hl, hr]
      cases hxi : x idx <;> cases hyi : y idx <;> simp [idx, hxi, hyi, pow_succ] <;> ring
    · have hl : ¬((∀ j : Fin n, m + 1 ≤ j.val → y j = x j) ∧ false = x idx) := fun p => hgt p.1
      have hr : ¬((∀ j : Fin n, m + 1 ≤ j.val → y j = x j) ∧ true = x idx) := fun p => hgt p.1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hgt),
        ite_eq_right_of_eq_false _ _ (eq_false hl),
        ite_eq_right_of_eq_false _ _ (eq_false hr)]
      simp

private theorem prod_signVal_bool_and {n : ℕ} (x y : Fin n → Bool) :
    ∏ j : Fin n, ((signVal (x j && y j) : ℝ) : ℂ) = ((signVal (x ⬝ᵥ y) : ℝ) : ℂ) := by
  have h : ∀ (s : Finset (Fin n)),
      ∏ j ∈ s, signVal (x j && y j) = signVal (∑ j ∈ s, x j * y j) := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simp [Bool.zero_eq_false]
    · intro a s has ih
      rw [Finset.prod_insert has, Finset.sum_insert has, ih]
      exact (signVal_xor _ _).symm
  have hreal := h Finset.univ
  have hcast := congrArg (fun r : ℝ => (r : ℂ)) hreal
  simpa [dotProduct] using hcast

/-- The gate-level `hadamardLayer n` circuit realizes `hadamardAll (Fin n)` exactly. -/
theorem hadamardLayer_eval (n : ℕ) (ψ : Qubits n) :
    (hadamardLayer n).eval ψ = hadamardAll (Fin n) ψ := by
  rw [← sum_smul_ket ψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [LinearIsometryEquiv.map_smul, LinearIsometry.map_smul]
  congr 1
  ext y
  rw [hadamardLayer, hadamardPrefix_eval_ket n (le_refl n) x y, hadamardAll_ket]
  have hvac : ∀ j : Fin n, n ≤ j.val → y j = x j := fun j hj => absurd j.isLt (not_lt_of_ge hj)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hvac), prod_signVal_bool_and]
  have hsqrt_pow : Real.sqrt 2 ^ n = Real.sqrt (2 ^ n) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by positivity)]
  have hpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, inv_pow, hsqrt_pow]
  simpa [Fintype.card_fin] using congrArg (· * ((signVal (x ⬝ᵥ y) : ℝ) : ℂ)) hpow

/-- Prefix circuit applying `X` to every wire `j < k` where `s j = true`. -/
noncomputable def bitFlipPrefix {n : ℕ} (s : Fin n → Bool) : (k : ℕ) → k ≤ n → Circuit n
  | 0, _ => []
  | k + 1, hk =>
      bitFlipPrefix s k (Nat.le_of_succ_le hk) ++
        if s ⟨k, hk⟩ then [placedNot ⟨k, hk⟩] else []

/-- Circuit applying `X^s` (NOT gates on all wires where `s i = true`). -/
noncomputable def bitFlipLayer {n : ℕ} (s : Fin n → Bool) : Circuit n :=
  bitFlipPrefix s n (le_refl n)

private theorem bitFlipPrefix_eval_ket {n : ℕ} (s : Fin n → Bool) (k : ℕ) (hk : k ≤ n)
    (x : Fin n → Bool) :
    (bitFlipPrefix s k hk).eval (ket x) =
      ket (fun j : Fin n => if j.val < k then (x j ^^ s j) else x j) := by
  induction k with
  | zero =>
    simp [bitFlipPrefix]
  | succ m ih =>
    rw [bitFlipPrefix, Circuit.eval_append, ih (Nat.le_of_succ_le hk)]
    by_cases hsm : s ⟨m, hk⟩ = true
    · simp only [hsm, ↓reduceIte, Circuit.eval_cons, Circuit.eval_nil, placedNot_eval_ket]
      congr 1
      funext j
      by_cases hjm : j = ⟨m, hk⟩
      · subst hjm
        simp [Function.update, hsm]
      · have hval : j.val ≠ m := fun hv => hjm (Fin.ext hv)
        simp only [Function.update_of_ne hjm]
        by_cases hlt : j.val < m
        · have hlt' : j.val < m + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬(j.val < m + 1) := by omega
          simp [hlt, hlt']
    · have hsf : s ⟨m, hk⟩ = false := Bool.eq_false_iff.mpr hsm
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, Circuit.eval_nil]
      congr 1
      funext j
      by_cases hjm : j = ⟨m, hk⟩
      · subst hjm; simp [hsf]
      · have hval : j.val ≠ m := fun hv => hjm (Fin.ext hv)
        by_cases hlt : j.val < m
        · have hlt' : j.val < m + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬(j.val < m + 1) := by omega
          simp [hlt, hlt']

/-- The `bitFlipLayer s` circuit maps every basis state `|x⟩` to `|x + s⟩`. -/
theorem bitFlipLayer_eval_ket {n : ℕ} (s x : Fin n → Bool) :
    (bitFlipLayer s).eval (ket x) = ket (x + s) := by
  rw [bitFlipLayer, bitFlipPrefix_eval_ket s n (le_refl n) x]
  congr 1
  funext j
  simp [j.isLt]
  rfl

/-- Prefix circuit applying `CZ` to the first `k` even-odd wire pairs `(2i, 2i + 1)`. -/
noncomputable def innerProductOraclePrefix (m : ℕ) : (k : ℕ) → k ≤ m → Circuit (2 * m)
  | 0, _ => []
  | k + 1, hk =>
      innerProductOraclePrefix m k (Nat.le_of_succ_le hk) ++
        [placedCZ ⟨2 * k, by omega⟩ ⟨2 * k + 1, by omega⟩ (by
          intro heq
          have hval := congrArg Fin.val heq
          dsimp at hval
          omega)]

/-- Gate-level phase oracle circuit for `innerProductBent m`, built from `m` controlled-`Z` gates
(`main.tex:357`). -/
noncomputable def innerProductOracleCircuit (m : ℕ) : Circuit (2 * m) :=
  innerProductOraclePrefix m m (le_refl m)

private theorem innerProductOraclePrefix_eval_ket (m k : ℕ) (hk : k ≤ m)
    (x : Fin (2 * m) → Bool) :
    (innerProductOraclePrefix m k hk).eval (ket x) =
      (∏ i : Fin k,
          ((signVal (x ⟨2 * i.val, by omega⟩ && x ⟨2 * i.val + 1, by omega⟩) : ℝ) : ℂ)) •
        ket x := by
  induction k with
  | zero =>
    simp [innerProductOraclePrefix]
  | succ r ih =>
    rw [innerProductOraclePrefix, Circuit.eval_append, ih (Nat.le_of_succ_le hk)]
    simp only [LinearIsometryEquiv.map_smul, Circuit.eval_cons, Circuit.eval_nil,
      placedCZ_eval_ket, smul_smul, Fin.prod_univ_castSucc]
    congr 1

/-- The `m`-CZ circuit `innerProductOracleCircuit m` implements
`phaseOracleMap (innerProductBent m)` on all `2m`-qubit states. -/
theorem innerProductOracleCircuit_eval (m : ℕ) (ψ : Qubits (2 * m)) :
    (innerProductOracleCircuit m).eval ψ = phaseOracleMap (innerProductBent m) ψ := by
  rw [← sum_smul_ket ψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [LinearIsometryEquiv.map_smul, LinearIsometry.map_smul, innerProductOracleCircuit,
    innerProductOraclePrefix_eval_ket m m (le_refl m) x, phaseOracleMap_ket]
  congr 2
  exact prod_signVal_bool_and (evenOddEquiv m x).1 (evenOddEquiv m x).2

/-- Gate-level shifted oracle circuit `O_f = X^s O_g X^s` implementing `f(x) = g(x + s)`
(`main.tex:355`). -/
noncomputable def shiftedOracleCircuit (m : ℕ) (s : Fin (2 * m) → Bool) : Circuit (2 * m) :=
  bitFlipLayer s ++ innerProductOracleCircuit m ++ bitFlipLayer s

/-- `shiftedOracleCircuit m s` implements `phaseOracleMap (fun x => innerProductBent m (x + s))`. -/
theorem shiftedOracleCircuit_eval (m : ℕ) (s : Fin (2 * m) → Bool) (ψ : Qubits (2 * m)) :
    (shiftedOracleCircuit m s).eval ψ =
      phaseOracleMap (fun x => innerProductBent m (x + s)) ψ := by
  rw [← sum_smul_ket ψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [LinearIsometryEquiv.map_smul, LinearIsometry.map_smul, shiftedOracleCircuit,
    Circuit.eval_append, Circuit.eval_append, bitFlipLayer_eval_ket,
    innerProductOracleCircuit_eval, phaseOracleMap_ket, LinearIsometryEquiv.map_smul,
    bitFlipLayer_eval_ket, Cslib.BitString.add_cancel_right, phaseOracleMap_ket]

/-- Complete gate-level Hidden Shift circuit on `2m` qubits (`main.tex:345–360`, Figure 4) built
from `Gate.hadamard`, `Gate.not`, and `Gate.controlled Gate.pauliZ`. -/
noncomputable def hiddenShiftCircuit (m : ℕ) (s : Fin (2 * m) → Bool) : Circuit (2 * m) :=
  hadamardLayer (2 * m) ++ shiftedOracleCircuit m s ++ hadamardLayer (2 * m) ++
    innerProductOracleCircuit m ++ hadamardLayer (2 * m)

/-- Matrix decomposition of `hiddenShiftCircuit m s` into its five unitary layers. -/
theorem hiddenShiftCircuit_matrix (m : ℕ) (s : Fin (2 * m) → Bool) :
    (hiddenShiftCircuit m s).matrix =
      (hadamardLayer (2 * m)).matrix *
        ((innerProductOracleCircuit m).matrix *
          ((hadamardLayer (2 * m)).matrix *
            ((shiftedOracleCircuit m s).matrix * (hadamardLayer (2 * m)).matrix))) := by
  simp [hiddenShiftCircuit, mul_assoc]

/-- **Gate-level Hidden Shift circuit correctness**: running `hiddenShiftCircuit m s` on `|0^{2m}⟩`
prepares `|s⟩` exactly (`main.tex:351–360`). -/
theorem run_hiddenShiftCircuit (m : ℕ) (s : Fin (2 * m) → Bool) :
    (hiddenShiftCircuit m s).run 0 = ket s := by
  rw [Circuit.run, hiddenShiftCircuit]
  simp only [Circuit.eval_append, hadamardLayer_eval, shiftedOracleCircuit_eval,
    innerProductOracleCircuit_eval]
  exact hiddenShiftState_eq_ket_of_selfDualBent (fun _ => rfl) (isSelfDualBent_innerProductBent m)

/-- Measuring `hiddenShiftCircuit m s` started in `|0^{2m}⟩` yields `s` with probability `1`. -/
theorem measure_hiddenShiftCircuit (m : ℕ) (s : Fin (2 * m) → Bool) :
    (hiddenShiftCircuit m s).measure 0 s = 1 := by
  rw [Circuit.measure_apply, run_hiddenShiftCircuit, ket_apply]
  simp

/-! ### Non-Vacuity and Formalization Note Witnesses (`main.tex:351–360`) -/

/-- Non-degenerate 4-qubit (`m = 2`) joint-hypothesis witness showing that `IsSelfDualBent` is
inhabited and recovers a nontrivial shift `s = 1011` with probability `1`. -/
theorem hiddenShift_nonvacuity :
    let g := innerProductBent 2
    let s : Fin 4 → Bool := ![true, false, true, true]
    IsSelfDualBent g ∧
      hiddenShiftState (fun x => g (x + s)) g = ket s ∧
      (hiddenShiftCircuit 2 s).measure 0 s = 1 :=
  ⟨isSelfDualBent_innerProductBent 2,
    hiddenShiftState_eq_ket_of_selfDualBent (fun _ => rfl) (isSelfDualBent_innerProductBent 2),
    measure_hiddenShiftCircuit 2 ![true, false, true, true]⟩

/-- Counterexample witnessing that the 7-step Hidden Shift algorithm fails on non-bent functions:
for constant `g ≡ 0` (`f(x) = g(x + s) = 0`), the three Hadamard layers simplify to `H^{⊗ n} |0^n⟩`
so every bit string `s` is measured with uniform guessing probability `(2 ^ n)⁻¹` (strictly less
than `1` whenever `1 ≤ n`, revealing no information about `s`; `main.tex:351–360`). -/
theorem hiddenShift_fails_zero_fn {n : ℕ} (hn : 1 ≤ n) (s : Fin n → Bool) :
    hiddenShiftState (fun _ : Fin n → Bool => false) (fun _ => false) =
        hadamardAll (Fin n) (ket 0) ∧
      measure (hiddenShiftState (fun _ : Fin n → Bool => false) (fun _ => false))
        (norm_hiddenShiftState _ _) s = ((2 ^ n : ℝ)⁻¹ |> ENNReal.ofReal) ∧
      measure (hiddenShiftState (fun _ : Fin n → Bool => false) (fun _ => false))
        (norm_hiddenShiftState _ _) s < 1 := by
  have hstate :
      hiddenShiftState (fun _ : Fin n → Bool => false) (fun _ => false) =
        hadamardAll (Fin n) (ket 0) := by
    ext w
    rw [hiddenShiftState_apply, hadamardAll_ket]
    have hinner : ∀ y : Fin n → Bool,
        ∑ x : Fin n → Bool, ((signVal (x ⬝ᵥ y) : ℝ) : ℂ) * ((signVal false : ℝ) : ℂ) =
          if y = 0 then ((2 : ℝ) ^ n : ℂ) else 0 := by
      intro y
      have h0 := sum_signVal_dotProduct_mul_signVal_dotProduct (0 : Fin n → Bool) y
      have hcast := congrArg (fun r : ℝ => (r : ℂ)) h0
      simp only [zero_dotProduct, Bool.zero_eq_false, signVal_false, one_mul, Fintype.card_fin,
        Complex.ofReal_sum] at hcast
      simp only [signVal_false, Complex.ofReal_one, mul_one]
      have hcomm :
          ∑ x : Fin n → Bool, ((signVal (x ⬝ᵥ y) : ℝ) : ℂ) =
            ∑ x : Fin n → Bool, ((signVal (y ⬝ᵥ x) : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun x _ => by rw [dotProduct_comm]
      rw [hcomm, hcast]
      by_cases hy : y = 0 <;> simp [hy, eq_comm]
    simp_rw [hinner]
    simp only [signVal_false, Complex.ofReal_one, mul_one, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_dotProduct, Bool.zero_eq_false,
      Fintype.card_fin]
    have hpow_ne : (((2 : ℝ) ^ n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (2 : ℝ) ^ n ≠ 0 by positivity)
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (2 ^ n) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_ne : ((Real.sqrt (2 ^ n) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsqrt_pos.ne'
    push_cast
    field_simp [hpow_ne, hsqrt_ne]
  have hprob :
      measure (hiddenShiftState (fun _ : Fin n → Bool => false) (fun _ => false))
        (norm_hiddenShiftState _ _) s = ENNReal.ofReal ((2 ^ n : ℝ)⁻¹) := by
    rw [measure_apply, hstate, hadamardAll_ket]
    simp only [zero_dotProduct, Bool.zero_eq_false, signVal_false, Complex.ofReal_one, mul_one,
      Fintype.card_fin, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 ^ n by positivity)]
  refine ⟨hstate, hprob, ?_⟩
  rw [hprob, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr ?_
  have hgt : (1 : ℝ) < (2 : ℝ) ^ n := by
    have h2 : (2 : ℕ) ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have h2' : (1 : ℝ) < (2 : ℕ) ^ n := by
      exact_mod_cast (show 1 < 2 ^ n by omega)
    simpa using h2'
  exact inv_lt_one_of_one_lt₀ hgt

end Papers.arxiv_2306_02111
