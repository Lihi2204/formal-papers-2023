module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Christiana, Huizheng Guo, Jozef H.
   Przytycki, "Using Fibonacci Numbers and Chebyshev Polynomials to Express Fox Coloring Groups
   and Alexander-Burau-Fox Modules of Diagrams of Wheel Graphs", arXiv:2310.19979v2,
   https://arxiv.org/abs/2310.19979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19979.ChebyshevIdentities
public import Papers.arxiv_2310_19979.WheelDiagram
public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three-Braid Fox Coloring Action, Recurrences, and Matrix Presentation

Formalizes the top-to-bottom propagation action of `TauCeti.BraidGroup 3` on Fox colorings
(Proposition 2.1), the recurrence sequences `P_n, Q_n` and their coefficients
`P_n^x, P_n^y, Q_n^x, Q_n^y` for `(σ₁ σ₂⁻¹)^n` (Lemmas 2.2–2.3), their identification with
Chebyshev polynomials `S_n(3)` and Fibonacci numbers `F_{2n}` (Lemmas 2.4–2.5), and the `2 × 2`
presentation matrix `A_{2n}` (Lemma 2.7).

## Main definitions

- `Papers.arxiv_2310_19979.foxBraidHom`: anti-homomorphism
  `TauCeti.BraidGroup 3 →* ((Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ))ᵐᵒᵖ` propagating Fox colors from top
  to bottom strands of a 3-braid.
- `Papers.arxiv_2310_19979.foxPx`, `Papers.arxiv_2310_19979.foxPy`,
  `Papers.arxiv_2310_19979.foxQx`, `Papers.arxiv_2310_19979.foxQy`: integer coefficient
  sequences for `P_n(x, y)` and `Q_n(x, y)`.
- `Papers.arxiv_2310_19979.foxMatrix`: the `2 × 2` Fibonacci relation matrix `A_{2n}` of
  Lemma 2.7.

## Source correspondence

- `ArXiv-Cheb-Fib.tex` (`arXiv:2310.19979v2`):
  - Proposition 2.1: `foxBraidHom_alternating_sum`, `foxBraidHom_diff_eq_linear_comb`.
  - Lemma 2.2: `foxP_succ`, `foxQ_succ`.
  - Lemma 2.3: `foxP_add_two`, `foxQ_add_two`.
  - Lemma 2.4: `foxPx_succ_eq_chebS`, `foxQy_eq_foxPx`, `foxQx_eq_foxPy_succ`,
    `foxPy_succ_eq_chebS`.
  - Lemma 2.5: `fib_two_mul_eq_chebS`, `foxPx_eq_fib`.
  - Lemma 2.7: `foxMatrix`, `foxRelationMatrix_eq_foxMatrix`.
-/

public section

namespace Papers.arxiv_2310_19979

open TauCeti TauCeti.BraidGroup

/-! ### Three-Braid Fox Coloring Action (Proposition 2.1) -/

/-- `ℤ`-linear automorphism `(a, b, c) ↦ (b, 2b - a, c)` induced by `σ₁ ∈ B₃` (Proposition 2.1). -/
def foxSigmaZeroEquiv : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ) where
  toFun v := ![v 1, 2 * v 1 - v 0, v 2]
  invFun v := ![2 * v 0 - v 1, v 0, v 2]
  left_inv v := by
    ext i
    fin_cases i <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp
  map_add' u v := by
    ext i
    fin_cases i <;> simp; ring
  map_smul' r v := by
    ext i
    fin_cases i <;> simp; ring

/-- `ℤ`-linear automorphism `(a, b, c) ↦ (a, c, 2c - b)` induced by `σ₂ ∈ B₃` (Proposition 2.1). -/
def foxSigmaOneEquiv : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ) where
  toFun v := ![v 0, v 2, 2 * v 2 - v 1]
  invFun v := ![v 0, 2 * v 1 - v 2, v 1]
  left_inv v := by
    ext i
    fin_cases i <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp
  map_add' u v := by
    ext i
    fin_cases i <;> simp; ring
  map_smul' r v := by
    ext i
    fin_cases i <;> simp; ring

/-- Generator assignment `i ↦ σ_{i+1}` for the `3`-braid Fox coloring representation. -/
def foxGenEquiv (i : Fin 2) : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ) :=
  if i = 0 then foxSigmaZeroEquiv else foxSigmaOneEquiv

/-- Top-to-bottom Fox coloring propagation `B_3 →* GL(ℤ³)ᵐᵒᵖ`: for a braid word `β₁ * β₂`,
colors `(a, b, c)` at the top pass first through `β₁` and then through `β₂`. -/
def foxBraidHom : BraidGroup 3 →* ((Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ))ᵐᵒᵖ :=
  BraidGroup.lift (fun i ↦ MulOpposite.op (foxGenEquiv i))
    (fun {i j} h ↦ by
      exfalso
      omega)
    (fun {i j} h ↦ by
      fin_cases i <;> fin_cases j <;> simp at h
      · apply MulOpposite.unop_injective
        ext v k
        fin_cases k <;> simp [foxGenEquiv, foxSigmaZeroEquiv, foxSigmaOneEquiv]; ring
      · apply MulOpposite.unop_injective
        ext v k
        fin_cases k <;> simp [foxGenEquiv, foxSigmaZeroEquiv, foxSigmaOneEquiv]; ring)

@[simp]
theorem foxBraidHom_sigma_zero (v : Fin 3 → ℤ) :
    (foxBraidHom (sigma (0 : Fin 2))).unop v = ![v 1, 2 * v 1 - v 0, v 2] := by
  simp [foxBraidHom, foxGenEquiv, foxSigmaZeroEquiv]

@[simp]
theorem foxBraidHom_sigma_one (v : Fin 3 → ℤ) :
    (foxBraidHom (sigma (1 : Fin 2))).unop v = ![v 0, v 2, 2 * v 2 - v 1] := by
  simp [foxBraidHom, foxGenEquiv, foxSigmaOneEquiv]

theorem foxBraidHom_sigma_one_inv (v : Fin 3 → ℤ) :
    (foxBraidHom (sigma (1 : Fin 2))⁻¹).unop v = ![v 0, 2 * v 1 - v 2, v 1] := by
  simp [foxBraidHom, foxGenEquiv, foxSigmaOneEquiv]

/-- Alternating sum invariance `(a' - a) - (b' - b) + (c' - c) = 0` for any 3-braid
(Proposition 2.1 (1)). -/
theorem foxBraidHom_alternating_sum (β : BraidGroup 3) (v : Fin 3 → ℤ) :
    ((foxBraidHom β).unop v 0 - v 0) - ((foxBraidHom β).unop v 1 - v 1) +
      ((foxBraidHom β).unop v 2 - v 2) = 0 := by
  suffices hinv : ∀ γ : BraidGroup 3, ∀ w : Fin 3 → ℤ,
      (foxBraidHom γ).unop w 0 - (foxBraidHom γ).unop w 1 + (foxBraidHom γ).unop w 2 =
        w 0 - w 1 + w 2 by
    linarith [hinv β v]
  intro γ
  induction γ using BraidGroup.sigma_induction_on with
  | sigma i =>
    intro w
    fin_cases i <;> simp <;> ring
  | one =>
    intro w
    simp
  | mul γ₁ γ₂ ih₁ ih₂ =>
    intro w
    simp only [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp]
    rw [ih₂, ih₁]
  | inv γ ih =>
    intro w
    have h := ih ((foxBraidHom γ⁻¹).unop w)
    simp only [← mul_apply_eq_comp, ← MulOpposite.unop_mul, ← map_mul, inv_mul_cancel, map_one,
      MulOpposite.unop_one, FunLike.coe_one_eq_id, id_eq] at h
    exact h.symm

theorem foxBraidHom_const (β : BraidGroup 3) (c : ℤ) :
    (foxBraidHom β).unop (fun _ ↦ c) = fun _ ↦ c := by
  induction β using BraidGroup.sigma_induction_on with
  | sigma i =>
    ext k
    fin_cases i <;> fin_cases k <;> simp <;> ring
  | one => simp
  | mul β₁ β₂ ih₁ ih₂ =>
    simp [ih₁, ih₂]
  | inv β ih =>
    apply (foxBraidHom β).unop.injective
    simp only [← mul_apply_eq_comp, ← MulOpposite.unop_mul, ← map_mul, inv_mul_cancel, map_one,
      MulOpposite.unop_one, FunLike.coe_one_eq_id, id_eq]
    exact ih.symm

/-- `a' - a` and `c' - c` are integer linear combinations of `x = b - a` and `y = b - c` for
every 3-braid `β` (Proposition 2.1 (2)). -/
theorem foxBraidHom_diff_eq_linear_comb (β : BraidGroup 3) :
    ∃ Px Py Qx Qy : ℤ, ∀ v : Fin 3 → ℤ,
      (foxBraidHom β).unop v 0 - v 0 = Px * (v 1 - v 0) + Py * (v 1 - v 2) ∧
        (foxBraidHom β).unop v 2 - v 2 = Qx * (v 1 - v 0) + Qy * (v 1 - v 2) := by
  refine ⟨-((foxBraidHom β).unop ![1, 0, 0] 0 - 1), -((foxBraidHom β).unop ![0, 0, 1] 0),
    -((foxBraidHom β).unop ![1, 0, 0] 2), -((foxBraidHom β).unop ![0, 0, 1] 2 - 1), fun v ↦ ?_⟩
  have hv : v = (fun _ ↦ v 1) - (v 1 - v 0) • ![1, 0, 0] - (v 1 - v 2) • ![0, 0, 1] := by
    ext i
    fin_cases i <;> dsimp <;> ring
  have hmap : (foxBraidHom β).unop v = (fun _ ↦ v 1) -
      (v 1 - v 0) • (foxBraidHom β).unop ![1, 0, 0] -
      (v 1 - v 2) • (foxBraidHom β).unop ![0, 0, 1] := by
    conv_lhs => rw [hv]
    rw [map_sub, map_sub, map_smul, map_smul, foxBraidHom_const]
  constructor
  · have h0 := congr_fun hmap 0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0
    linarith
  · have h2 := congr_fun hmap 2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2
    linarith

/-! ### Coefficient Sequences `P_n^x, P_n^y, Q_n^x, Q_n^y` and Chebyshev / Fibonacci Laws -/

/-- Coefficient `P_n^x` in `P_n(x, y) = P_n^x * x + P_n^y * y` for `(σ₁ σ₂⁻¹)^n`. -/
def foxPx : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 3 * foxPx (n + 1) - foxPx n

/-- Coefficient `P_n^y` in `P_n(x, y) = P_n^x * x + P_n^y * y` for `(σ₁ σ₂⁻¹)^n`. -/
def foxPy : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | n + 2 => 3 * foxPy (n + 1) - foxPy n + 1

/-- Coefficient `Q_n^x` in `Q_n(x, y) = Q_n^x * x + Q_n^y * y` for `(σ₁ σ₂⁻¹)^n`. -/
def foxQx (n : ℕ) : ℤ :=
  foxPy (n + 1)

/-- Coefficient `Q_n^y` in `Q_n(x, y) = Q_n^x * x + Q_n^y * y` for `(σ₁ σ₂⁻¹)^n`. -/
def foxQy (n : ℕ) : ℤ :=
  foxPx n

/-- Linear form `P_n(x, y) = P_n^x * x + P_n^y * y` giving `a' - a` after `(σ₁ σ₂⁻¹)^n`. -/
def foxP (n : ℕ) (x y : ℤ) : ℤ :=
  foxPx n * x + foxPy n * y

theorem foxP_def (n : ℕ) (x y : ℤ) : foxP n x y = foxPx n * x + foxPy n * y := by rfl

/-- Linear form `Q_n(x, y) = Q_n^x * x + Q_n^y * y` giving `c' - c` after `(σ₁ σ₂⁻¹)^n`. -/
def foxQ (n : ℕ) (x y : ℤ) : ℤ :=
  foxQx n * x + foxQy n * y

theorem foxQ_def (n : ℕ) (x y : ℤ) : foxQ n x y = foxQx n * x + foxQy n * y := by rfl

@[simp] theorem foxPx_zero : foxPx 0 = 0 := by rfl
@[simp] theorem foxPx_one : foxPx 1 = 1 := by rfl
theorem foxPx_add_two (n : ℕ) : foxPx (n + 2) = 3 * foxPx (n + 1) - foxPx n := by rfl

@[simp] theorem foxPy_zero : foxPy 0 = 0 := by rfl
@[simp] theorem foxPy_one : foxPy 1 = 0 := by rfl
theorem foxPy_add_two (n : ℕ) : foxPy (n + 2) = 3 * foxPy (n + 1) - foxPy n + 1 := by rfl

@[simp] theorem foxQx_zero : foxQx 0 = 0 := by rfl
@[simp] theorem foxQx_one : foxQx 1 = 1 := by rfl

theorem foxQy_eq_foxPx (n : ℕ) : foxQy n = foxPx n := by rfl
theorem foxQx_eq_foxPy_succ (n : ℕ) : foxQx n = foxPy (n + 1) := by rfl

theorem foxQx_add_two (n : ℕ) : foxQx (n + 2) = 3 * foxQx (n + 1) - foxQx n + 1 :=
  foxPy_add_two (n + 1)

theorem foxQy_add_two (n : ℕ) : foxQy (n + 2) = 3 * foxQy (n + 1) - foxQy n :=
  foxPx_add_two n

@[simp] theorem foxP_zero (x y : ℤ) : foxP 0 x y = 0 := by simp [foxP]
@[simp] theorem foxQ_zero (x y : ℤ) : foxQ 0 x y = 0 := by simp [foxQ, foxQy]

private theorem foxPQ_succ (n : ℕ) (x y : ℤ) :
    foxP (n + 1) x y = foxP n x y + foxQ n x y + x ∧
      foxQ (n + 1) x y = foxP (n + 1) x y + foxQ n x y + y := by
  induction n with
  | zero =>
    constructor <;> simp [foxP, foxQ, foxQy]
  | succ k ih =>
    rcases ih with ⟨ihP, ihQ⟩
    have hP2 : foxP (k + 2) x y = 3 * foxP (k + 1) x y - foxP k x y + y := by
      simp only [foxP, foxPx_add_two, foxPy_add_two]
      ring
    have hQ2 : foxQ (k + 2) x y = 3 * foxQ (k + 1) x y - foxQ k x y + x := by
      simp only [foxQ, foxQx_add_two, foxQy_add_two]
      ring
    have hP_next : foxP (k + 2) x y = foxP (k + 1) x y + foxQ (k + 1) x y + x := by
      linarith
    refine ⟨hP_next, ?_⟩
    linarith

/-- Coupled recurrence for `P_n` (Lemma 2.2). -/
theorem foxP_succ (n : ℕ) (x y : ℤ) :
    foxP (n + 1) x y = foxP n x y + foxQ n x y + x :=
  (foxPQ_succ n x y).1

/-- Coupled recurrence for `Q_n` (Lemma 2.2). -/
theorem foxQ_succ (n : ℕ) (x y : ℤ) :
    foxQ (n + 1) x y = foxP (n + 1) x y + foxQ n x y + y :=
  (foxPQ_succ n x y).2

theorem foxQ_succ_eq_two_mul_foxP (n : ℕ) (x y : ℤ) :
    foxQ (n + 1) x y = 2 * foxP (n + 1) x y - foxP n x y + y - x := by
  linarith [foxP_succ n x y, foxQ_succ n x y]

/-- Decoupled second-order recurrences for `P_n` and `Q_n` (Lemma 2.3). -/
theorem foxP_add_two (n : ℕ) (x y : ℤ) :
    foxP (n + 2) x y = 3 * foxP (n + 1) x y - foxP n x y + y := by
  linarith [foxP_succ (n + 1) x y, foxP_succ n x y, foxQ_succ n x y]

theorem foxQ_add_two (n : ℕ) (x y : ℤ) :
    foxQ (n + 2) x y = 3 * foxQ (n + 1) x y - foxQ n x y + x := by
  linarith [foxQ_succ (n + 1) x y, foxQ_succ n x y, foxP_succ (n + 1) x y]

/-- Explicit action of `(σ₁ σ₂⁻¹)^n` on top strand colors `(a, b, c)`. -/
theorem foxBraidHom_wheelBraid (n : ℕ) (v : Fin 3 → ℤ) :
    (foxBraidHom (wheelBraid n)).unop v 0 = v 0 + foxP n (v 1 - v 0) (v 1 - v 2) ∧
      (foxBraidHom (wheelBraid n)).unop v 1 =
        v 1 + foxP n (v 1 - v 0) (v 1 - v 2) + foxQ n (v 1 - v 0) (v 1 - v 2) ∧
      (foxBraidHom (wheelBraid n)).unop v 2 = v 2 + foxQ n (v 1 - v 0) (v 1 - v 2) := by
  induction n with
  | zero =>
    simp [wheelBraid_def]
  | succ k ih =>
    rcases ih with ⟨h0, h1, h2⟩
    have hstep : wheelBraid (k + 1) =
        wheelBraid k * (sigma (0 : Fin 2) * (sigma (1 : Fin 2))⁻¹) := by
      simp [wheelBraid_def, pow_succ]
    rw [hstep, map_mul, MulOpposite.unop_mul, mul_apply_eq_comp]
    simp only [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp, foxBraidHom_sigma_zero,
      foxBraidHom_sigma_one_inv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, h0, h1, h2]
    have hp := foxP_succ k (v 1 - v 0) (v 1 - v 2)
    have hq := foxQ_succ k (v 1 - v 0) (v 1 - v 2)
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Identification `P_{n+1}^x = S_n(3)` with Chebyshev polynomials of the second kind
(Lemma 2.4 (I)). -/
theorem foxPx_succ_eq_chebS (n : ℕ) : foxPx (n + 1) = chebS (3 : ℤ) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [foxPx_add_two]
  | more k ih0 ih1 =>
    rw [foxPx_add_two, ih1, ih0]
    have h := chebS_add_two (3 : ℤ) k
    have hk2 : (↑(k + 2) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
    have hk1 : (↑(k + 1) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [hk2, hk1, h]

/-- Identification `P_{n+1}^y = S_n(3) - S_{n-1}(3) - 1` (Lemma 2.4 (II)). -/
theorem foxPy_succ_eq_chebS (n : ℕ) :
    foxPy (n + 1) = chebS (3 : ℤ) n - chebS (3 : ℤ) ((n : ℤ) - 1) - 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [foxPy_add_two]
  | more k ih0 ih1 =>
    rw [foxPy_add_two, ih1, ih0]
    have hs1 : chebS (3 : ℤ) ↑(k + 2) = 3 * chebS (3 : ℤ) ↑(k + 1) - chebS (3 : ℤ) ↑k := by
      have h := chebS_add_two (3 : ℤ) k
      have hk2 : (↑(k + 2) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have hk1 : (↑(k + 1) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hk2, hk1]
      exact h
    have hs0 : chebS (3 : ℤ) (↑(k + 2) - 1) =
        3 * chebS (3 : ℤ) (↑(k + 1) - 1) - chebS (3 : ℤ) (↑k - 1) := by
      have h := chebS_add_two (3 : ℤ) ((k : ℤ) - 1)
      have hk2 : (↑(k + 2) : ℤ) - 1 = ((k : ℤ) - 1) + 2 := by push_cast; ring
      have hk1 : (↑(k + 1) : ℤ) - 1 = ((k : ℤ) - 1) + 1 := by push_cast; ring
      rw [hk2, hk1]
      exact h
    rw [hs1, hs0]
    ring

/-- Even-index Fibonacci identity `F_{2n} = S_{n-1}(3)` (Lemma 2.5). -/
theorem fib_two_mul_eq_chebS (n : ℕ) :
    (Nat.fib (2 * n) : ℤ) = chebS (3 : ℤ) ((n : ℤ) - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hfib : Nat.fib (2 * (k + 2)) = 3 * Nat.fib (2 * (k + 1)) - Nat.fib (2 * k) := by
      have h1 : 2 * (k + 2) = (2 * k + 2) + 2 := by omega
      have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h1, h2, Nat.fib_add_two, Nat.fib_add_two (n := 2 * k + 1), Nat.fib_add_two (n := 2 * k)]
      omega
    have hle : Nat.fib (2 * k) ≤ 3 * Nat.fib (2 * (k + 1)) := by
      have hmono : Nat.fib (2 * k) ≤ Nat.fib (2 * (k + 1)) := Nat.fib_mono (by omega)
      omega
    have hz : (Nat.fib (2 * (k + 2)) : ℤ) =
        3 * (Nat.fib (2 * (k + 1)) : ℤ) - (Nat.fib (2 * k) : ℤ) := by
      rw [hfib, Nat.cast_sub hle]
      push_cast
      ring
    rw [hz, ih1, ih0]
    have hs : chebS (3 : ℤ) (↑(k + 2) - 1) =
        3 * chebS (3 : ℤ) (↑(k + 1) - 1) - chebS (3 : ℤ) (↑k - 1) := by
      have h := chebS_add_two (3 : ℤ) ((k : ℤ) - 1)
      have hk2 : (↑(k + 2) : ℤ) - 1 = ((k : ℤ) - 1) + 2 := by push_cast; ring
      have hk1 : (↑(k + 1) : ℤ) - 1 = ((k : ℤ) - 1) + 1 := by push_cast; ring
      rw [hk2, hk1]
      exact h
    rw [hs]

/-- Identification `P_n^x = F_{2n}` for all `n : ℕ`. -/
theorem foxPx_eq_fib (n : ℕ) : foxPx n = Nat.fib (2 * n) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [foxPx_succ_eq_chebS, fib_two_mul_eq_chebS]
    congr 1
    push_cast
    ring

/-! ### The `2 × 2` Fibonacci Presentation Matrix `A_{2n}` (Lemma 2.7) -/

/-- The `2 × 2` relation matrix `A_{2n}` of Lemma 2.7:
`[[F_{2n}, F_{2n-1} - 1], [F_{2n+1} - 1, F_{2n}]]`. -/
def foxMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![Int.fib (2 * (n : ℤ)), Int.fib (2 * (n : ℤ) - 1) - 1;
     Int.fib (2 * (n : ℤ) + 1) - 1, Int.fib (2 * (n : ℤ))]

theorem foxMatrix_def (n : ℕ) :
    foxMatrix n =
      !![Int.fib (2 * (n : ℤ)), Int.fib (2 * (n : ℤ) - 1) - 1;
         Int.fib (2 * (n : ℤ) + 1) - 1, Int.fib (2 * (n : ℤ))] := by rfl

/-- Equality between `[[P_n^x, P_n^y], [Q_n^x, Q_n^y]]` and `A_{2n}` (Lemma 2.7). -/
theorem foxRelationMatrix_eq_foxMatrix (n : ℕ) :
    !![foxPx n, foxPy n; foxQx n, foxQy n] = foxMatrix n := by
  have hpx : foxPx n = Int.fib (2 * (n : ℤ)) := by
    rw [foxPx_eq_fib, ← Int.fib_natCast]
    push_cast
    rfl
  have hpy : foxPy n = Int.fib (2 * (n : ℤ) - 1) - 1 := by
    cases n with
    | zero =>
      simp [Int.fib_neg_one]
    | succ k =>
      have hk1 : chebS (3 : ℤ) (↑(k + 1) - 1) = chebS (3 : ℤ) ↑k := by
        rw [Nat.cast_add_one, add_sub_cancel_right]
      rw [foxPy_succ_eq_chebS, ← hk1, ← fib_two_mul_eq_chebS (k + 1), ← fib_two_mul_eq_chebS k]
      have hfib : Nat.fib (2 * (k + 1)) = Nat.fib (2 * (k + 1) - 1) + Nat.fib (2 * k) := by
        have h1 : 2 * (k + 1) = (2 * k) + 2 := by omega
        have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [h2, h1, Nat.fib_add_two]
        omega
      have hidx : (2 * ((k + 1 : ℕ) : ℤ) - 1) = ((2 * (k + 1) - 1 : ℕ) : ℤ) := by
        push_cast; omega
      rw [hidx, Int.fib_natCast, hfib]
      push_cast
      ring
  have hqx : foxQx n = Int.fib (2 * (n : ℤ) + 1) - 1 := by
    have hn1 : chebS (3 : ℤ) (↑(n + 1) - 1) = chebS (3 : ℤ) ↑n := by
      rw [Nat.cast_add_one, add_sub_cancel_right]
    rw [foxQx_eq_foxPy_succ, foxPy_succ_eq_chebS, ← hn1, ← fib_two_mul_eq_chebS (n + 1),
      ← fib_two_mul_eq_chebS n]
    have hfib : Nat.fib (2 * (n + 1)) = Nat.fib (2 * n + 1) + Nat.fib (2 * n) := by
      have h1 : 2 * (n + 1) = (2 * n) + 2 := by omega
      rw [h1, Nat.fib_add_two]
      omega
    have hidx : (2 * (n : ℤ) + 1) = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, Int.fib_natCast, hfib]
    push_cast
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [foxMatrix, foxQy_eq_foxPx, hpx, hpy, hqx]

end Papers.arxiv_2310_19979
