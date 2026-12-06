module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Geanina Zaharia, Diana-Rodica Munteanu, "A Method for Solving quadratic Equations in Real
Quaternion Algebra by using Scilab software", arXiv:2304.08930v2,
https://arxiv.org/abs/2304.08930. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.Quaternion.QuadraticEquation
public import PaperLib.Algebra.LinearRecurrence.Lucas

/-!
# Fibonacci, Pell, and Lucas Quaternion Quadratic Examples

Formalizes Section 5 (Examples 5.9, 5.10, and 5.11) of `arXiv:2304.08930v2` over negative-parameter
real division quaternion algebras `ℍ[ℝ,α,β]`: sequence/quaternion definitions, exact `(A, B, C)`
invariants, uniqueness and decimal enclosures of both roots (`5.9a`–`5.11d`), and discrepancy
witnesses.

## Main declarations

* `Papers.arxiv_2304_08930.pellSeq`, `Papers.arxiv_2304_08930.lucasSeq`,
  `Papers.arxiv_2304_08930.pellCompanionSeq`, `Papers.arxiv_2304_08930.fibonacciQuat`,
  `Papers.arxiv_2304_08930.pellQuat`, `Papers.arxiv_2304_08930.lucasQuat`
* `Papers.arxiv_2304_08930.ex_5_9a_fib3_neg1_neg1` ..
  `Papers.arxiv_2304_08930.ex_5_11d_lucas11_lucas14_dec_params`
  (all 12 `(A, B, C)` invariants, root uniqueness, and decimal enclosures for `5.9a`–`5.11d`)
* `Papers.arxiv_2304_08930.erratum_ex_5_9d_C_sign`,
  `Papers.arxiv_2304_08930.erratum_ex_5_10_pell_sequence_mismatch`,
  `Papers.arxiv_2304_08930.erratum_ex_5_11c_parameters`,
  `Papers.arxiv_2304_08930.erratum_ex_5_9_to_5_11_printed_residuals`

## Source correspondence

* `main.tex` (lines 932–1065): Examples 5.9, 5.10, and 5.11.

## Formalization Notes

* (1) Example 5.9d (line 974) prints `C = -272916.525000`, whereas the exact invariant for
  `F_5, F_10` at `(-63/10, -21/4)` is `+272916.525` (`erratum_ex_5_9d_C_sign`). (2) Example 5.10
  states `p_0 = 0, p_1 = 1, p_k = 2 p_{k-1} + p_{k-2}` (`⟨5,12,29,70⟩` at `n = 3`), while
  `P_3, P_12, P_19` evaluate `V_{n-1}(2, -1) / 2`. (3) Example 5.11c lists `α = -1, β = -1` while
  its printed `(A, B, C)` match `(-3, -10)`. (4) All 12 printed `x_1` approximations have residual
  norm `> 0.1`; minor rounding differs in `B` for 5.10c, 5.10d, 5.11d.
-/

public section

namespace Papers.arxiv_2304_08930

open Polynomial QuaternionAlgebra
open scoped Quaternion

/-! ### 1. Fibonacci, Pell, and Lucas sequences and quaternions -/

/-- The Pell sequence `P_n` over `ℝ` defined via `LinearRecurrence.lucasU 2 (-1) n`. -/
def pellSeq (n : ℕ) : ℝ := LinearRecurrence.lucasU (2 : ℝ) (-1) n
/-- Definitional expansion of `Papers.arxiv_2304_08930.pellSeq`. -/
theorem pellSeq_def (n : ℕ) : pellSeq n = LinearRecurrence.lucasU (2 : ℝ) (-1) n := by rfl
@[simp, grind =] theorem pellSeq_zero : pellSeq 0 = 0 := by rw [pellSeq_def]; simp
@[simp, grind =] theorem pellSeq_one : pellSeq 1 = 1 := by rw [pellSeq_def]; simp
@[simp, grind =] theorem pellSeq_add_two (k : ℕ) :
    pellSeq (k + 2) = 2 * pellSeq (k + 1) + pellSeq k := by
  rw [pellSeq_def, pellSeq_def, pellSeq_def, LinearRecurrence.lucasU_add_two]; ring

/-- The Lucas sequence `L_n` over `ℝ` defined via `LinearRecurrence.lucasV 1 (-1) n`. -/
def lucasSeq (n : ℕ) : ℝ := LinearRecurrence.lucasV (1 : ℝ) (-1) n
/-- Definitional expansion of `Papers.arxiv_2304_08930.lucasSeq`. -/
theorem lucasSeq_def (n : ℕ) : lucasSeq n = LinearRecurrence.lucasV (1 : ℝ) (-1) n := by rfl
@[simp, grind =] theorem lucasSeq_zero : lucasSeq 0 = 2 := by rw [lucasSeq_def]; simp
@[simp, grind =] theorem lucasSeq_one : lucasSeq 1 = 1 := by rw [lucasSeq_def]; simp
@[simp, grind =] theorem lucasSeq_add_two (k : ℕ) :
    lucasSeq (k + 2) = lucasSeq (k + 1) + lucasSeq k := by
  rw [lucasSeq_def, lucasSeq_def, lucasSeq_def, LinearRecurrence.lucasV_add_two]; ring

/-- Shifted companion Pell sequence `3 * pellSeq n - pellSeq (n + 1)` satisfying
`u (k + 2) = 2 * u (k + 1) + u k` and `u (k + 1) = lucasV 2 (-1) k / 2`. -/
def pellCompanionSeq (n : ℕ) : ℝ := 3 * pellSeq n - pellSeq (n + 1)
/-- Definitional expansion of `Papers.arxiv_2304_08930.pellCompanionSeq`. -/
theorem pellCompanionSeq_def (n : ℕ) :
    pellCompanionSeq n = 3 * pellSeq n - pellSeq (n + 1) := by rfl
@[simp, grind =] theorem pellCompanionSeq_zero : pellCompanionSeq 0 = -1 := by
  rw [pellCompanionSeq_def, pellSeq_zero, pellSeq_one]; norm_num
@[simp, grind =] theorem pellCompanionSeq_one : pellCompanionSeq 1 = 1 := by
  rw [pellCompanionSeq_def, show (1 + 1 : ℕ) = 0 + 2 from rfl, pellSeq_add_two,
    pellSeq_one, pellSeq_zero]; norm_num
@[simp, grind =] theorem pellCompanionSeq_add_two (k : ℕ) :
    pellCompanionSeq (k + 2) = 2 * pellCompanionSeq (k + 1) + pellCompanionSeq k := by
  simp only [pellCompanionSeq_def, pellSeq_add_two]; ring
/-- Identity `pellCompanionSeq (k + 1) = pellSeq (k + 1) - pellSeq k` for all `k : ℕ`. -/
theorem pellCompanionSeq_succ_eq_sub (k : ℕ) :
    pellCompanionSeq (k + 1) = pellSeq (k + 1) - pellSeq k := by
  rw [pellCompanionSeq_def, show k + 1 + 1 = k + 2 from rfl, pellSeq_add_two]; ring
/-- Identification `pellCompanionSeq (k + 1) = LinearRecurrence.lucasV 2 (-1) k / 2`. -/
theorem pellCompanionSeq_succ_eq_lucasV (k : ℕ) :
    pellCompanionSeq (k + 1) = LinearRecurrence.lucasV (2 : ℝ) (-1) k / 2 := by
  rw [pellCompanionSeq_succ_eq_sub, pellSeq_def, pellSeq_def]
  linarith [LinearRecurrence.two_mul_lucasU_succ (2 : ℝ) (-1) k]

/-- The `n`-th Fibonacci quaternion `F_n` in `ℍ[ℝ,α,β]`. -/
def fibonacciQuat (α β : ℝ) (n : ℕ) : ℍ[ℝ,α,β] :=
  ⟨(Nat.fib n : ℝ), (Nat.fib (n + 1) : ℝ), (Nat.fib (n + 2) : ℝ), (Nat.fib (n + 3) : ℝ)⟩
/-- Definitional expansion of `Papers.arxiv_2304_08930.fibonacciQuat`. -/
theorem fibonacciQuat_def (α β : ℝ) (n : ℕ) : fibonacciQuat α β n =
    ⟨(Nat.fib n : ℝ), (Nat.fib (n + 1) : ℝ), (Nat.fib (n + 2) : ℝ), (Nat.fib (n + 3) : ℝ)⟩ := by
  rfl
/-- Alignment of `fibonacciQuat` with `LinearRecurrence.lucasU (1 : ℝ) (-1)`. -/
theorem fibonacciQuat_eq_lucasU (α β : ℝ) (n : ℕ) : fibonacciQuat α β n =
    ⟨LinearRecurrence.lucasU (1 : ℝ) (-1) n, LinearRecurrence.lucasU (1 : ℝ) (-1) (n + 1),
     LinearRecurrence.lucasU (1 : ℝ) (-1) (n + 2),
     LinearRecurrence.lucasU (1 : ℝ) (-1) (n + 3)⟩ := by
  rw [fibonacciQuat_def]; simp only [LinearRecurrence.lucasU_one_neg_one_eq_fib]

/-- The `n`-th companion-Pell quaternion `P_n` in `ℍ[ℝ,α,β]`. -/
def pellQuat (α β : ℝ) (n : ℕ) : ℍ[ℝ,α,β] :=
  ⟨pellCompanionSeq n, pellCompanionSeq (n + 1), pellCompanionSeq (n + 2), pellCompanionSeq (n + 3)⟩
/-- Definitional expansion of `Papers.arxiv_2304_08930.pellQuat`. -/
theorem pellQuat_def (α β : ℝ) (n : ℕ) : pellQuat α β n =
    ⟨pellCompanionSeq n, pellCompanionSeq (n + 1),
     pellCompanionSeq (n + 2), pellCompanionSeq (n + 3)⟩ := by rfl
/-- Identification of `pellQuat α β (k + 1)` via `LinearRecurrence.lucasV 2 (-1) _ / 2`. -/
theorem pellQuat_succ_eq_lucasV (α β : ℝ) (k : ℕ) : pellQuat α β (k + 1) =
    ⟨LinearRecurrence.lucasV (2 : ℝ) (-1) k / 2, LinearRecurrence.lucasV (2 : ℝ) (-1) (k + 1) / 2,
     LinearRecurrence.lucasV (2 : ℝ) (-1) (k + 2) / 2,
     LinearRecurrence.lucasV (2 : ℝ) (-1) (k + 3) / 2⟩ := by
  rw [pellQuat_def]
  simp only [show ∀ j, k + 1 + j = (k + j) + 1 from fun _ ↦ by ring,
    pellCompanionSeq_succ_eq_lucasV]

/-- The `n`-th Lucas quaternion `L_n` in `ℍ[ℝ,α,β]`. -/
def lucasQuat (α β : ℝ) (n : ℕ) : ℍ[ℝ,α,β] :=
  ⟨lucasSeq n, lucasSeq (n + 1), lucasSeq (n + 2), lucasSeq (n + 3)⟩
/-- Definitional expansion of `Papers.arxiv_2304_08930.lucasQuat`. -/
theorem lucasQuat_def (α β : ℝ) (n : ℕ) : lucasQuat α β n =
    ⟨lucasSeq n, lucasSeq (n + 1), lucasSeq (n + 2), lucasSeq (n + 3)⟩ := by rfl

private def fPair : ℕ → ℕ × ℕ
  | 0 => (0, 1) | n + 1 => let p := fPair n; (p.2, p.1 + p.2)
private lemma fPair_eq (n : ℕ) : (fPair n).1 = Nat.fib n ∧ (fPair n).2 = Nat.fib (n + 1) := by
  induction n with
  | zero => simp [fPair] | succ n ih => exact ⟨ih.2, by rw [fPair, ih.1, ih.2, Nat.fib_add_two]⟩
private lemma fibQ (α β : ℝ) (n : ℕ) : fibonacciQuat α β n = ⟨((fPair n).1 : ℝ),
    ((fPair n).2 : ℝ), ((fPair (n + 2)).1 : ℝ), ((fPair (n + 2)).2 : ℝ)⟩ := by
  rw [fibonacciQuat_def, (fPair_eq n).1, (fPair_eq n).2, (fPair_eq (n + 2)).1, (fPair_eq (n + 2)).2]

private def pPair : ℕ → ℤ × ℤ
  | 0 => (0, 1) | n + 1 => let p := pPair n; (p.2, 2 * p.2 + p.1)
private lemma pPair_eq (n : ℕ) :
    pellSeq n = ((pPair n).1 : ℝ) ∧ pellSeq (n + 1) = ((pPair n).2 : ℝ) := by
  induction n with
  | zero => simp [pPair] | succ n ih => exact ⟨ih.2, by
    rw [pellSeq_add_two, ih.1, ih.2]; dsimp [pPair]; push_cast; ring⟩
private lemma pellQ (α β : ℝ) (n : ℕ) :
    pellQuat α β n = ⟨((3 * (pPair n).1 - (pPair n).2 : ℤ) : ℝ),
      (((pPair n).2 - (pPair n).1 : ℤ) : ℝ),
      ((3 * (pPair (n + 2)).1 - (pPair (n + 2)).2 : ℤ) : ℝ),
      (((pPair (n + 2)).2 - (pPair (n + 2)).1 : ℤ) : ℝ)⟩ := by
  rw [pellQuat_def, pellCompanionSeq_def, pellCompanionSeq_succ_eq_sub, pellCompanionSeq_def,
    show n + 3 = n + 2 + 1 from rfl, pellCompanionSeq_succ_eq_sub,
    (pPair_eq n).1, (pPair_eq n).2, (pPair_eq (n + 2)).1, (pPair_eq (n + 2)).2]
  push_cast; ring_nf

private def lPair : ℕ → ℤ × ℤ
  | 0 => (2, 1) | n + 1 => let p := lPair n; (p.2, p.1 + p.2)
private lemma lPair_eq (n : ℕ) :
    lucasSeq n = ((lPair n).1 : ℝ) ∧ lucasSeq (n + 1) = ((lPair n).2 : ℝ) := by
  induction n with
  | zero => simp [lPair] | succ n ih => exact ⟨ih.2, by
    rw [lucasSeq_add_two, ih.1, ih.2]; dsimp [lPair]; push_cast; ring⟩
private lemma lucQ (α β : ℝ) (n : ℕ) : lucasQuat α β n = ⟨((lPair n).1 : ℝ),
    ((lPair n).2 : ℝ), ((lPair (n + 2)).1 : ℝ), ((lPair (n + 2)).2 : ℝ)⟩ := by
  rw [lucasQuat_def, (lPair_eq n).1, (lPair_eq n).2, (lPair_eq (n + 2)).1, (lPair_eq (n + 2)).2]

/-- Explicit value `fibonacciQuat α β 3 = ⟨2, 3, 5, 8⟩`. -/
theorem fibonacciQuat_three (α β : ℝ) : fibonacciQuat α β 3 = ⟨2, 3, 5, 8⟩ := by
  rw [fibQ, show fPair 3 = (2, 3) by decide, show fPair 5 = (5, 8) by decide]; norm_num
/-- Explicit value `fibonacciQuat α β 5 = ⟨5, 8, 13, 21⟩`. -/
theorem fibonacciQuat_five (α β : ℝ) : fibonacciQuat α β 5 = ⟨5, 8, 13, 21⟩ := by
  rw [fibQ, show fPair 5 = (5, 8) by decide, show fPair 7 = (13, 21) by decide]; norm_num
/-- Explicit value `fibonacciQuat α β 10 = ⟨55, 89, 144, 233⟩`. -/
theorem fibonacciQuat_ten (α β : ℝ) : fibonacciQuat α β 10 = ⟨55, 89, 144, 233⟩ := by
  rw [fibQ, show fPair 10 = (55, 89) by decide, show fPair 12 = (144, 233) by decide]; norm_num
/-- Explicit value `pellQuat α β 3 = ⟨3, 7, 17, 41⟩`. -/
theorem pellQuat_three (α β : ℝ) : pellQuat α β 3 = ⟨3, 7, 17, 41⟩ := by
  rw [pellQ, show pPair 3 = (5, 12) by decide, show pPair 5 = (29, 70) by decide]; norm_num
/-- Explicit value `pellQuat α β 12 = ⟨8119, 19601, 47321, 114243⟩`. -/
theorem pellQuat_twelve (α β : ℝ) : pellQuat α β 12 = ⟨8119, 19601, 47321, 114243⟩ := by
  rw [pellQ, show pPair 12 = (13860, 33461) by decide,
    show pPair 14 = (80782, 195025) by decide]; norm_num
/-- Explicit value `pellQuat α β 19 = ⟨3880899, 9369319, 22619537, 54608393⟩`. -/
theorem pellQuat_nineteen (α β : ℝ) : pellQuat α β 19 = ⟨3880899, 9369319, 22619537, 54608393⟩ := by
  rw [pellQ, show pPair 19 = (6625109, 15994428) by decide,
    show pPair 21 = (38613965, 93222358) by decide]; norm_num
/-- Explicit value `lucasQuat α β 3 = ⟨4, 7, 11, 18⟩`. -/
theorem lucasQuat_three (α β : ℝ) : lucasQuat α β 3 = ⟨4, 7, 11, 18⟩ := by
  rw [lucQ, show lPair 3 = (4, 7) by decide, show lPair 5 = (11, 18) by decide]; norm_num
/-- Explicit value `lucasQuat α β 8 = ⟨47, 76, 123, 199⟩`. -/
theorem lucasQuat_eight (α β : ℝ) : lucasQuat α β 8 = ⟨47, 76, 123, 199⟩ := by
  rw [lucQ, show lPair 8 = (47, 76) by decide, show lPair 10 = (123, 199) by decide]; norm_num
/-- Explicit value `lucasQuat α β 11 = ⟨199, 322, 521, 843⟩`. -/
theorem lucasQuat_eleven (α β : ℝ) : lucasQuat α β 11 = ⟨199, 322, 521, 843⟩ := by
  rw [lucQ, show lPair 11 = (199, 322) by decide, show lPair 13 = (521, 843) by decide]; norm_num
/-- Explicit value `lucasQuat α β 14 = ⟨843, 1364, 2207, 3571⟩`. -/
theorem lucasQuat_fourteen (α β : ℝ) : lucasQuat α β 14 = ⟨843, 1364, 2207, 3571⟩ := by
  rw [lucQ, show lPair 14 = (843, 1364) by decide, show lPair 16 = (2207, 3571) by decide]; norm_num

/-! ### 2. Certified Case 4 helpers and root enclosures -/

private noncomputable def case4Root {α β : ℝ} (b c : ℍ[ℝ,α,β]) (W Y : ℝ) : ℍ[ℝ,α,β] :=
  let m := W ^ 2 - α * b.imI ^ 2 - β * b.imJ ^ 2 + α * β * b.imK ^ 2
  let k := c.re - b.re ^ 2 / 4 + W * b.re / 2 - Y
  ⟨(W - b.re) / 2, (k * b.imI - W * c.imI + β * (b.imK * c.imJ - b.imJ * c.imK)) / m,
    (k * b.imJ - W * c.imJ + α * (b.imI * c.imK - b.imK * c.imI)) / m,
    (k * b.imK - W * c.imK + b.imI * c.imJ - b.imJ * c.imI) / m⟩

private lemma case4_root_pair_zeroC {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    {b c : ℍ[ℝ,α,β]} (hb : b.im ≠ 0) (hbI : b.imI ≠ 0)
    (hC : quadParamC b c = 0) (hdisc : 4 * quadParamB b c < quadParamA b c ^ 2) :
    let A := quadParamA b c; let B := quadParamB b c
    let x₁ := case4Root b c 0 ((A + Real.sqrt (A ^ 2 - 4 * B)) / 2)
    let x₂ := case4Root b c 0 ((A - Real.sqrt (A ^ 2 - 4 * B)) / 2)
    x₁ ≠ x₂ ∧ x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
      ∀ x : ℍ[ℝ,α,β], x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂ := by
  intro A B x₁ x₂
  have hB := quadParamB_nonneg hα hβ b c; have hDpos := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  have hAB : A < 0 → A ^ 2 < 4 * B := fun hA ↦ quadParamA_neg_imp_sq_lt hα hβ hb c hA
  have hm := case4_denom_pos hα hβ hb 0
  set Y₁ := (A + Real.sqrt (A ^ 2 - 4 * B)) / 2; set Y₂ := (A - Real.sqrt (A ^ 2 - 4 * B)) / 2
  have hs1 := (isHuangSoSystemSol_and_nonneg_iff hB hAB 0 Y₁).mpr
    (Or.inl ⟨rfl, hdisc.le, rfl, Or.inl rfl⟩)
  have hs2 := (isHuangSoSystemSol_and_nonneg_iff hB hAB 0 Y₂).mpr
    (Or.inl ⟨rfl, hdisc.le, rfl, Or.inr rfl⟩)
  refine ⟨fun heq ↦ ?_, (sq_add_mul_add_eq_zero_iff_case4_coords hα hβ hb c x₁).mpr
      ⟨0, Y₁, hs1.1, hC ▸ hs1.2, hm, rfl, rfl, rfl, rfl⟩,
    (sq_add_mul_add_eq_zero_iff_case4_coords hα hβ hb c x₂).mpr
      ⟨0, Y₂, hs2.1, hC ▸ hs2.2, hm, rfl, rfl, rfl, rfl⟩, fun x hx ↦ ?_⟩
  · have hi := congrArg QuaternionAlgebra.imI heq
    dsimp only [x₁, x₂, case4Root] at hi; rw [div_left_inj₀ hm.ne'] at hi
    have hYeq : Y₁ = Y₂ := mul_right_cancel₀ hbI (by dsimp only [Y₁, Y₂]; linarith)
    dsimp only [Y₁, Y₂] at hYeq; linarith
  · obtain ⟨W, Y, hY0, hsol, _, hre, hi, hj, hk⟩ :=
      (sq_add_mul_add_eq_zero_iff_case4_coords hα hβ hb c x).mp hx
    rw [hC] at hsol
    rcases (isHuangSoSystemSol_and_nonneg_iff hB hAB W Y).mp ⟨hY0, hsol⟩ with
      ⟨_, _, rfl, rfl | rfl⟩ | ⟨_, hlt, _⟩ | ⟨hCne, _⟩
    · exact Or.inl (by ext <;> [exact hre; exact hi; exact hj; exact hk])
    · exact Or.inr (by ext <;> [exact hre; exact hi; exact hj; exact hk])
    · exact absurd hdisc hlt.not_gt
    · exact absurd rfl hCne

private lemma case4_root_pair_ne_zeroC {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    {b c : ℍ[ℝ,α,β]} (hb : b.im ≠ 0) (hC : quadParamC b c ≠ 0) :
    let z := huangSoCubicPosRoot (quadParamA b c) (quadParamB b c) (quadParamC b c)
    let W := Real.sqrt z; let Y₁ := (z + quadParamA b c + quadParamC b c / W) / 2
    let Y₂ := (z + quadParamA b c - quadParamC b c / W) / 2
    let x₁ := case4Root b c W Y₁; let x₂ := case4Root b c (-W) Y₂
    x₁ ≠ x₂ ∧ x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
      ∀ x : ℍ[ℝ,α,β], x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂ := by
  intro z W Y₁ Y₂ x₁ x₂
  have hB := quadParamB_nonneg hα hβ b c
  have hAB := fun hA ↦ quadParamA_neg_imp_sq_lt hα hβ hb c hA
  have hWpos := Real.sqrt_pos.mpr (huangSoCubicPosRoot_pos hC hAB)
  have hs1 := (isHuangSoSystemSol_and_nonneg_iff hB hAB W Y₁).mpr
    (Or.inr (Or.inr ⟨hC, Or.inl ⟨rfl, rfl⟩⟩))
  have hs2 := (isHuangSoSystemSol_and_nonneg_iff hB hAB (-W) Y₂).mpr
    (Or.inr (Or.inr ⟨hC, Or.inr ⟨rfl, rfl⟩⟩))
  refine ⟨fun heq ↦ ?_, (sq_add_mul_add_eq_zero_iff_case4_coords hα hβ hb c x₁).mpr
      ⟨W, Y₁, hs1.1, hs1.2, case4_denom_pos hα hβ hb W, rfl, rfl, rfl, rfl⟩,
    (sq_add_mul_add_eq_zero_iff_case4_coords hα hβ hb c x₂).mpr
      ⟨-W, Y₂, hs2.1, hs2.2, case4_denom_pos hα hβ hb (-W), rfl, rfl, rfl, rfl⟩, fun x hx ↦ ?_⟩
  · have hre := congrArg QuaternionAlgebra.re heq; dsimp only [x₁, x₂, case4Root] at hre; linarith
  · obtain ⟨W', Y', hY0, hsol, _, hre, hi, hj, hk⟩ :=
      (sq_add_mul_add_eq_zero_iff_case4_coords hα hβ hb c x).mp hx
    rcases (isHuangSoSystemSol_and_nonneg_iff hB hAB W' Y').mp ⟨hY0, hsol⟩ with
      ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact absurd h0 hC
    · exact absurd h0 hC
    · exact Or.inl (by ext <;> [exact hre; exact hi; exact hj; exact hk])
    · exact Or.inr (by ext <;> [exact hre; exact hi; exact hj; exact hk])

private lemma lin_mul_bounds {p W wL wH : ℝ} (hw1 : wL ≤ W) (hw2 : W ≤ wH) :
    min (p * wL) (p * wH) ≤ p * W ∧ p * W ≤ max (p * wL) (p * wH) := by
  rcases le_total 0 p with hp | hp
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hw1 hp),
      le_max_of_le_right (mul_le_mul_of_nonneg_left hw2 hp)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hw2 hp),
      le_max_of_le_left (mul_le_mul_of_nonpos_left hw1 hp)⟩

private def linDivIn (p q r wL wH yL yH mL mH lo hi : ℝ) : Prop :=
  lo * (if 0 ≤ lo then mH else mL) < min (p * wL) (p * wH) + min (q * yL) (q * yH) + r ∧
    max (p * wL) (p * wH) + max (q * yL) (q * yH) + r < hi * (if 0 ≤ hi then mL else mH)

private lemma linDivIn_spec {p q r W Y m wL wH yL yH mL mH lo hi num : ℝ}
    (hnum : num = (p * W + q * Y + r) / m)
    (hw1 : wL ≤ W) (hw2 : W ≤ wH) (hy1 : yL ≤ Y) (hy2 : Y ≤ yH) (hm0 : 0 < mL)
    (hm1 : mL ≤ m) (hm2 : m ≤ mH) (h : linDivIn p q r wL wH yL yH mL mH lo hi) :
    lo < num ∧ num < hi := by
  rw [hnum]
  have hmpos := lt_of_lt_of_le hm0 hm1
  obtain ⟨hp1, hp2⟩ := lin_mul_bounds hw1 hw2 (p := p)
  obtain ⟨hq1, hq2⟩ := lin_mul_bounds hy1 hy2 (p := q)
  have hlo : lo * m < p * W + q * Y + r := by
    have h1 := h.1; split_ifs at h1 with hlo0
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm2 hlo0) (by linarith)
    · exact lt_of_le_of_lt (mul_le_mul_of_nonpos_left hm1 (le_of_not_ge hlo0)) (by linarith)
  have hhi : p * W + q * Y + r < hi * m := by
    have h2 := h.2; split_ifs at h2 with hhi0
    · exact lt_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_left hm1 hhi0)
    · exact lt_of_lt_of_le (by linarith) (mul_le_mul_of_nonpos_left hm2 (le_of_not_ge hhi0))
  exact ⟨(lt_div_iff₀ hmpos).mpr hlo, (div_lt_iff₀ hmpos).mpr hhi⟩

private lemma div_bounds_of_pos {C W wL wH : ℝ} (hw0 : 0 < wL) (hw1 : wL ≤ W) (hw2 : W ≤ wH) :
    min (C / wL) (C / wH) ≤ C / W ∧ C / W ≤ max (C / wL) (C / wH) := by
  have hinv1 := inv_anti₀ (lt_of_lt_of_le hw0 hw1) hw2; have hinv2 := inv_anti₀ hw0 hw1
  simp only [div_eq_mul_inv]
  rcases le_total 0 C with hC | hC
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonneg_left hinv1 hC),
      le_max_of_le_left (mul_le_mul_of_nonneg_left hinv2 hC)⟩
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonpos_left hinv2 hC),
      le_max_of_le_right (mul_le_mul_of_nonpos_left hinv1 hC)⟩

private def boxSpecs (α β : ℝ) (b c : ℍ[ℝ,α,β]) (A B C zL zH wL wH : ℝ)
    (r1l r1h i1l i1h j1l j1h k1l k1h r2l r2h i2l i2h j2l j2h k2l k2h : ℝ) : Prop :=
  let N := -α * b.imI ^ 2 - β * b.imJ ^ 2 + α * β * b.imK ^ 2
  let mL := zL + N; let mH := zH + N; let base := c.re - b.re ^ 2 / 4
  let y1L := (zL + A + min (C / wL) (C / wH)) / 2; let y1H := (zH + A + max (C / wL) (C / wH)) / 2
  let y2L := (zL + A - max (C / wL) (C / wH)) / 2; let y2H := (zH + A - min (C / wL) (C / wH)) / 2
  let pI := b.re / 2 * b.imI - c.imI; let rI := base * b.imI + β * (b.imK * c.imJ - b.imJ * c.imK)
  let pJ := b.re / 2 * b.imJ - c.imJ; let rJ := base * b.imJ + α * (b.imI * c.imK - b.imK * c.imI)
  let pK := b.re / 2 * b.imK - c.imK; let rK := base * b.imK + (b.imI * c.imJ - b.imJ * c.imI)
  α < 0 ∧ β < 0 ∧ b.imI ≠ 0 ∧ C ≠ 0 ∧ 0 < zL ∧ 0 < zH ∧ 0 < wL ∧ 0 < wH ∧
    wL ^ 2 ≤ zL ∧ zH ≤ wH ^ 2 ∧ 0 < mL ∧
    (2 * c.re - b.re ^ 2 / 2 - α * b.imI ^ 2 - β * b.imJ ^ 2 + α * β * b.imK ^ 2 = A) ∧
    ((c.re - b.re ^ 2 / 4) ^ 2 - α * (c.imI - b.re / 2 * b.imI) ^ 2 -
      β * (c.imJ - b.re / 2 * b.imJ) ^ 2 + α * β * (c.imK - b.re / 2 * b.imK) ^ 2 = B) ∧
    (-2 * (α * b.imI * (c.imI - b.re / 2 * b.imI) + β * b.imJ * (c.imJ - b.re / 2 * b.imJ) -
      α * β * b.imK * (c.imK - b.re / 2 * b.imK)) = C) ∧
    (zL ^ 3 + 2 * A * zL ^ 2 + (A ^ 2 - 4 * B) * zL - C ^ 2 < 0) ∧
    (0 < zH ^ 3 + 2 * A * zH ^ 2 + (A ^ 2 - 4 * B) * zH - C ^ 2) ∧
    r1l < (wL - b.re) / 2 ∧ (wH - b.re) / 2 < r1h ∧
    linDivIn pI (-b.imI) rI wL wH y1L y1H mL mH i1l i1h ∧
    linDivIn pJ (-b.imJ) rJ wL wH y1L y1H mL mH j1l j1h ∧
    linDivIn pK (-b.imK) rK wL wH y1L y1H mL mH k1l k1h ∧
    r2l < (-wH - b.re) / 2 ∧ (-wL - b.re) / 2 < r2h ∧
    linDivIn pI (-b.imI) rI (-wH) (-wL) y2L y2H mL mH i2l i2h ∧
    linDivIn pJ (-b.imJ) rJ (-wH) (-wL) y2L y2H mL mH j2l j2h ∧
    linDivIn pK (-b.imK) rK (-wH) (-wL) y2L y2H mL mH k2l k2h

private lemma case4Root_in_box {α β : ℝ} {b c : ℍ[ℝ,α,β]} (W Y z : ℝ)
    {wL wH yL yH mL mH rl rh il ih jl jh kl kh : ℝ}
    (hw1 : wL ≤ W) (hw2 : W ≤ wH) (hy1 : yL ≤ Y) (hy2 : Y ≤ yH) (hm0 : 0 < mL)
    (hm1 : mL ≤ z + (-α * b.imI ^ 2 - β * b.imJ ^ 2 + α * β * b.imK ^ 2))
    (hm2 : z + (-α * b.imI ^ 2 - β * b.imJ ^ 2 + α * β * b.imK ^ 2) ≤ mH)
    (hm_eq : W ^ 2 - α * b.imI ^ 2 - β * b.imJ ^ 2 + α * β * b.imK ^ 2 =
      z + (-α * b.imI ^ 2 - β * b.imJ ^ 2 + α * β * b.imK ^ 2))
    (hrl : rl < (wL - b.re) / 2) (hrh : (wH - b.re) / 2 < rh)
    (hI : linDivIn (b.re / 2 * b.imI - c.imI) (-b.imI)
      ((c.re - b.re ^ 2 / 4) * b.imI + β * (b.imK * c.imJ - b.imJ * c.imK)) wL wH yL yH mL mH il ih)
    (hJ : linDivIn (b.re / 2 * b.imJ - c.imJ) (-b.imJ)
      ((c.re - b.re ^ 2 / 4) * b.imJ + α * (b.imI * c.imK - b.imK * c.imI)) wL wH yL yH mL mH jl jh)
    (hK : linDivIn (b.re / 2 * b.imK - c.imK) (-b.imK)
      ((c.re - b.re ^ 2 / 4) * b.imK + (b.imI * c.imJ - b.imJ * c.imI)) wL wH yL yH mL mH kl kh) :
    let x := case4Root b c W Y
    rl < x.re ∧ x.re < rh ∧ il < x.imI ∧ x.imI < ih ∧ jl < x.imJ ∧ x.imJ < jh ∧
      kl < x.imK ∧ x.imK < kh := by
  have bI := linDivIn_spec (num := (case4Root b c W Y).imI)
    (by dsimp only [case4Root]; rw [hm_eq]; ring) hw1 hw2 hy1 hy2 hm0 hm1 hm2 hI
  have bJ := linDivIn_spec (num := (case4Root b c W Y).imJ)
    (by dsimp only [case4Root]; rw [hm_eq]; ring) hw1 hw2 hy1 hy2 hm0 hm1 hm2 hJ
  have bK := linDivIn_spec (num := (case4Root b c W Y).imK)
    (by dsimp only [case4Root]; rw [hm_eq]; ring) hw1 hw2 hy1 hy2 hm0 hm1 hm2 hK
  exact ⟨by dsimp only [case4Root]; linarith, by dsimp only [case4Root]; linarith,
    bI.1, bI.2, bJ.1, bJ.2, bK.1, bK.2⟩

private lemma case4_cubic_certify {α β : ℝ} {b c : ℍ[ℝ,α,β]} {A B C zL zH : ℝ} (wL wH : ℝ)
    {r1l r1h i1l i1h j1l j1h k1l k1h r2l r2h i2l i2h j2l j2h k2l k2h : ℝ}
    (hbox : boxSpecs α β b c A B C zL zH wL wH
      r1l r1h i1l i1h j1l j1h k1l k1h r2l r2h i2l i2h j2l j2h k2l k2h) :
    quadParamA b c = A ∧ quadParamB b c = B ∧ quadParamC b c = C ∧
      zL < huangSoCubicPosRoot (quadParamA b c) (quadParamB b c) (quadParamC b c) ∧
      huangSoCubicPosRoot (quadParamA b c) (quadParamB b c) (quadParamC b c) < zH ∧
      ∃ x₁ x₂ : ℍ[ℝ,α,β],
        x₁ ≠ x₂ ∧ x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
        (∀ x, x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
        (r1l < x₁.re ∧ x₁.re < r1h ∧ i1l < x₁.imI ∧ x₁.imI < i1h ∧
          j1l < x₁.imJ ∧ x₁.imJ < j1h ∧ k1l < x₁.imK ∧ x₁.imK < k1h) ∧
        (r2l < x₂.re ∧ x₂.re < r2h ∧ i2l < x₂.imI ∧ x₂.imI < i2h ∧
          j2l < x₂.imJ ∧ x₂.imJ < j2h ∧ k2l < x₂.imK ∧ x₂.imK < k2h) := by
  dsimp only [boxSpecs] at hbox
  rcases hbox with ⟨hα, hβ, hbI, hCne, hz0, hzH0, hw0, hwH0, hwL, hwH, hm0,
    hA0, hB0, hC0, hzL0, hzH0', hr1l, hr1h, hi1, hj1, hk1, hr2l, hr2h, hi2, hj2, hk2⟩
  have hA : quadParamA b c = A := by rw [quadParamA_eq]; exact hA0
  have hB : quadParamB b c = B := by rw [quadParamB_eq]; exact hB0
  have hC : quadParamC b c = C := by rw [quadParamC_eq]; exact hC0
  have hb : b.im ≠ 0 := fun h ↦ hbI (by simpa using congrArg QuaternionAlgebra.imI h)
  have hAB : A < 0 → A ^ 2 < 4 * B := by
    rw [← hA, ← hB]; exact fun hA' ↦ quadParamA_neg_imp_sq_lt hα hβ hb c hA'
  set z := huangSoCubicPosRoot (quadParamA b c) (quadParamB b c) (quadParamC b c)
  have hz_eq : z = huangSoCubicPosRoot A B C := by rw [← hA, ← hB, ← hC]
  have hz_gt : zL < z := by
    rw [hz_eq]
    exact lt_huangSoCubicPosRoot_of_eval_neg hCne hAB (by rw [eval_huangSoCubic]; exact hzL0)
  have hz_lt : z < zH := by
    rw [hz_eq]
    exact huangSoCubicPosRoot_lt_of_eval_pos hCne hAB hzH0 (by rw [eval_huangSoCubic]; exact hzH0')
  set W := Real.sqrt z; have hWsq : W ^ 2 = z := Real.sq_sqrt (lt_trans hz0 hz_gt).le
  have hw1 : wL ≤ W := (Real.lt_sqrt_of_sq_lt (lt_of_le_of_lt hwL hz_gt)).le
  have hw2 : W ≤ wH := (Real.sqrt_lt' hwH0 |>.mpr (lt_of_lt_of_le hz_lt hwH)).le
  obtain ⟨_, _⟩ := div_bounds_of_pos hw0 hw1 hw2 (C := C)
  set Y₁ := (z + quadParamA b c + quadParamC b c / W) / 2
  set Y₂ := (z + quadParamA b c - quadParamC b c / W) / 2
  obtain ⟨hne, hx1, hx2, huniq⟩ := case4_root_pair_ne_zeroC hα hβ hb (hC ▸ hCne)
  exact ⟨hA, hB, hC, hz_gt, hz_lt, case4Root b c W Y₁, case4Root b c (-W) Y₂, hne, hx1, hx2, huniq,
    case4Root_in_box W Y₁ z hw1 hw2 (by dsimp only [Y₁]; rw [hA, hC]; linarith)
      (by dsimp only [Y₁]; rw [hA, hC]; linarith) hm0 (by linarith) (by linarith)
      (by linarith [hWsq]) hr1l hr1h hi1 hj1 hk1,
    case4Root_in_box (-W) Y₂ z (by linarith) (by linarith)
      (by dsimp only [Y₂]; rw [hA, hC]; linarith) (by dsimp only [Y₂]; rw [hA, hC]; linarith)
      hm0 (by linarith) (by linarith) (by linarith [hWsq]) hr2l hr2h hi2 hj2 hk2⟩

/-! ### 3. Examples 5.9, 5.10, and 5.11 -/

/-- Exact invariants, closed-form roots, and 6-digit enclosures for `F_3, F_3` at `(-1, -1)`. -/
theorem ex_5_9a_fib3_neg1_neg1 :
    let b : ℍ[ℝ,-1,-1] := fibonacciQuat (-1) (-1) 3
    let Y₁ : ℝ := 50 + Real.sqrt 2499; let Y₂ : ℝ := 50 - Real.sqrt 2499
    quadParamA b b = 100 ∧ quadParamB b b = 1 ∧ quadParamC b b = 0 ∧
      IsHuangSoSystemSol 100 1 0 0 Y₁ ∧ IsHuangSoSystemSol 100 1 0 0 Y₂ ∧
      ∃ x₁ x₂ : ℍ[ℝ,-1,-1], x₁ ≠ x₂ ∧ x₁ ^ 2 + b * x₁ + b = 0 ∧ x₂ ^ 2 + b * x₂ + b = 0 ∧
        (∀ x, x ^ 2 + b * x + b = 0 → x = x₁ ∨ x = x₂) ∧
        x₁ = ⟨-1, (-49 - Real.sqrt 2499) * 3 / 98,
          (-49 - Real.sqrt 2499) * 5 / 98, (-49 - Real.sqrt 2499) * 8 / 98⟩ ∧
        x₂ = ⟨-1, (-49 + Real.sqrt 2499) * 3 / 98,
          (-49 + Real.sqrt 2499) * 5 / 98, (-49 + Real.sqrt 2499) * 8 / 98⟩ ∧
        (-3.030307 < x₁.imI ∧ x₁.imI < -3.030306 ∧ -5.050511 < x₁.imJ ∧ x₁.imJ < -5.050510 ∧
          -8.080817 < x₁.imK ∧ x₁.imK < -8.080816) ∧
        (0.030306 < x₂.imI ∧ x₂.imI < 0.030307 ∧ 0.050510 < x₂.imJ ∧ x₂.imJ < 0.050511 ∧
          0.080816 < x₂.imK ∧ x₂.imK < 0.080817) := by
  intro b Y₁ Y₂
  have hb_eq : b = ⟨2, 3, 5, 8⟩ := fibonacciQuat_three (-1) (-1)
  have hA : quadParamA b b = 100 := by rw [hb_eq, quadParamA_eq]; norm_num
  have hB : quadParamB b b = 1 := by rw [hb_eq, quadParamB_eq]; norm_num
  have hC : quadParamC b b = 0 := by rw [hb_eq, quadParamC_eq]; norm_num
  have hD : Real.sqrt (100 ^ 2 - 4 * 1) = 2 * Real.sqrt 2499 := by
    rw [show (100 ^ 2 - 4 * 1 : ℝ) = 2 ^ 2 * 2499 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  obtain ⟨hne, hx1, hx2, huniq⟩ := case4_root_pair_zeroC (by norm_num) (by norm_num)
    (fun h ↦ by have hi := congrArg imI h; rw [hb_eq] at hi; simp at hi)
    (by rw [hb_eq]; norm_num) hC (by rw [hA, hB]; norm_num)
  set A := quadParamA b b; set B := quadParamB b b
  set x₁ := case4Root b b 0 ((A + Real.sqrt (A ^ 2 - 4 * B)) / 2)
  set x₂ := case4Root b b 0 ((A - Real.sqrt (A ^ 2 - 4 * B)) / 2)
  have hx1_eq : x₁ = ⟨-1, (-49 - Real.sqrt 2499) * 3 / 98, (-49 - Real.sqrt 2499) * 5 / 98,
      (-49 - Real.sqrt 2499) * 8 / 98⟩ := by
    dsimp only [x₁, case4Root]; rw [hA, hB, hD, hb_eq]; ext <;> simp <;> ring
  have hx2_eq : x₂ = ⟨-1, (-49 + Real.sqrt 2499) * 3 / 98, (-49 + Real.sqrt 2499) * 5 / 98,
      (-49 + Real.sqrt 2499) * 8 / 98⟩ := by
    dsimp only [x₂, case4Root]; rw [hA, hB, hD, hb_eq]; ext <;> simp <;> ring
  have hsq : Real.sqrt 2499 ^ 2 = 2499 := Real.sq_sqrt (by norm_num)
  have hs1 := Real.lt_sqrt_of_sq_lt (show (49.989998 : ℝ) ^ 2 < 2499 by norm_num)
  have hs2 := (Real.sqrt_lt' (by norm_num)).mpr (show (2499 : ℝ) < 49.99 ^ 2 by norm_num)
  exact ⟨hA, hB, hC, (isHuangSoSystemSol_iff _ _ _ _ _).mpr ⟨by nlinarith [hsq], by ring⟩,
    (isHuangSoSystemSol_iff _ _ _ _ _).mpr ⟨by nlinarith [hsq], by ring⟩,
    x₁, x₂, hne, hx1, hx2, huniq, hx1_eq, hx2_eq,
    by simp only [hx1_eq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith,
    by simp only [hx2_eq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith⟩

/-- Exact invariants, uniqueness of roots, and enclosures for `F_3, F_3` at `(-63/10, -21/4)`. -/
theorem ex_5_9b_fib3_frac_params :
    let b : ℍ[ℝ,(-63 / 10 : ℝ),(-21 / 4 : ℝ)] := fibonacciQuat (-63 / 10) (-21 / 4) 3
    quadParamA b b = 2306.75 ∧ quadParamB b b = 1 ∧ quadParamC b b = 0 ∧
      ∃ x₁ x₂ : ℍ[ℝ,(-63 / 10 : ℝ),(-21 / 4 : ℝ)],
        x₁ ≠ x₂ ∧ x₁ ^ 2 + b * x₁ + b = 0 ∧ x₂ ^ 2 + b * x₂ + b = 0 ∧
        (∀ x, x ^ 2 + b * x + b = 0 → x = x₁ ∨ x = x₂) ∧
        (x₁.re = -1 ∧ -3.001302 < x₁.imI ∧ x₁.imI < -3.001301 ∧
          -5.002169 < x₁.imJ ∧ x₁.imJ < -5.002168 ∧ -8.003470 < x₁.imK ∧ x₁.imK < -8.003469) ∧
        (x₂.re = -1 ∧ 0.001301 < x₂.imI ∧ x₂.imI < 0.001302 ∧
          0.002168 < x₂.imJ ∧ x₂.imJ < 0.002169 ∧ 0.003469 < x₂.imK ∧ x₂.imK < 0.003470) := by
  intro b; have hb_eq : b = ⟨2, 3, 5, 8⟩ := fibonacciQuat_three (-63 / 10) (-21 / 4)
  have hA : quadParamA b b = 2306.75 := by rw [hb_eq, quadParamA_eq]; norm_num
  have hB : quadParamB b b = 1 := by rw [hb_eq, quadParamB_eq]; norm_num
  have hC : quadParamC b b = 0 := by rw [hb_eq, quadParamC_eq]; norm_num
  obtain ⟨hne, hx1, hx2, huniq⟩ := case4_root_pair_zeroC (by norm_num) (by norm_num)
    (fun h ↦ by have hi := congrArg imI h; rw [hb_eq] at hi; simp at hi)
    (by rw [hb_eq]; norm_num) hC (by rw [hA, hB]; norm_num)
  have hD : Real.sqrt (2306.75 ^ 2 - 4 * 1) = Real.sqrt 85137465 / 4 := by
    rw [show (2306.75 ^ 2 - 4 * 1 : ℝ) = 85137465 / 4 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs1 := Real.lt_sqrt_of_sq_lt (show (9226.9965 : ℝ) ^ 2 < 85137465 by norm_num)
  have hs2 := (Real.sqrt_lt' (by norm_num)).mpr (show (85137465 : ℝ) < 9226.9966 ^ 2 by norm_num)
  set A := quadParamA b b; set B := quadParamB b b
  set x₁ := case4Root b b 0 ((A + Real.sqrt (A ^ 2 - 4 * B)) / 2)
  set x₂ := case4Root b b 0 ((A - Real.sqrt (A ^ 2 - 4 * B)) / 2)
  have hx1_eq : x₁ = ⟨-1, (8 - 9227 - Real.sqrt 85137465) * 3 / 18438,
      (8 - 9227 - Real.sqrt 85137465) * 5 / 18438,
      (8 - 9227 - Real.sqrt 85137465) * 8 / 18438⟩ := by
    dsimp only [x₁, case4Root]; rw [hA, hB, hD, hb_eq]; ext <;> simp <;> ring
  have hx2_eq : x₂ = ⟨-1, (8 - 9227 + Real.sqrt 85137465) * 3 / 18438,
      (8 - 9227 + Real.sqrt 85137465) * 5 / 18438,
      (8 - 9227 + Real.sqrt 85137465) * 8 / 18438⟩ := by
    dsimp only [x₂, case4Root]; rw [hA, hB, hD, hb_eq]; ext <;> simp <;> ring
  exact ⟨hA, hB, hC, x₁, x₂, hne, hx1, hx2, huniq,
    by rw [hx1_eq]; refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith,
    by rw [hx2_eq]; refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith⟩

/-- Invariants, cubic interval, and root enclosures for `F_5, F_10` at `(-1, -1)`. -/
theorem ex_5_9c_fib5_fib10_neg1_neg1 :
    let b : ℍ[ℝ,-1,-1] := fibonacciQuat (-1) (-1) 5
    let c : ℍ[ℝ,-1,-1] := fibonacciQuat (-1) (-1) 10
    let z := huangSoCubicPosRoot (quadParamA b c) (quadParamB b c) (quadParamC b c)
    quadParamA b c = 771.5 ∧ quadParamB b c = 52150.0625 ∧ quadParamC b c = 11584 ∧
      188.303 < z ∧ z < 188.304 ∧
      ∃ x₁ x₂ : ℍ[ℝ,-1,-1], x₁ ≠ x₂ ∧ x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
        (∀ x, x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
        (4.3611 < x₁.re ∧ x₁.re < 4.3612 ∧ -9.0082 < x₁.imI ∧ x₁.imI < -9.0081 ∧
          -14.6319 < x₁.imJ ∧ x₁.imJ < -14.6318 ∧ -23.6575 < x₁.imK ∧ x₁.imK < -23.6573) ∧
        (-9.3612 < x₂.re ∧ x₂.re < -9.3611 ∧ 1.0197 < x₂.imI ∧ x₂.imI < 1.0198 ∧
          1.6434 < x₂.imJ ∧ x₂.imJ < 1.6435 ∧ 2.6457 < x₂.imK ∧ x₂.imK < 2.6459) := by
  intro b c z; dsimp only [b, c, z]; rw [fibonacciQuat_five, fibonacciQuat_ten]
  exact case4_cubic_certify 13.722354 13.722391 (by dsimp only [boxSpecs, linDivIn]; norm_num)

/-- Invariants, cubic interval, and root enclosures for `F_5, F_10` at `(-63/10, -21/4)`. -/
theorem ex_5_9d_fib5_fib10_frac_params :
    let b : ℍ[ℝ,(-63 / 10 : ℝ),(-21 / 4 : ℝ)] := fibonacciQuat (-63 / 10) (-21 / 4) 5
    let c : ℍ[ℝ,(-63 / 10 : ℝ),(-21 / 4 : ℝ)] := fibonacciQuat (-63 / 10) (-21 / 4) 10
    let z := huangSoCubicPosRoot (quadParamA b c) (quadParamB b c) (quadParamC b c)
    quadParamA b c = 15974.025 ∧ quadParamB b c = 1175231.94375 ∧ quadParamC b c = 272916.525 ∧
      286.791 < z ∧ z < 286.792 ∧ ∃ x₁ x₂ : ℍ[ℝ,(-63 / 10 : ℝ),(-21 / 4 : ℝ)],
        x₁ ≠ x₂ ∧ x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
        (∀ x, x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
        (5.9674 < x₁.re ∧ x₁.re < 5.9675 ∧ -8.0589 < x₁.imI ∧ x₁.imI < -8.0588 ∧
          -13.0957 < x₁.imJ ∧ x₁.imJ < -13.0956 ∧ -21.1585 < x₁.imK ∧ x₁.imK < -21.1584) ∧
        (-10.9675 < x₂.re ∧ x₂.re < -10.9674 ∧ 0.0621 < x₂.imI ∧ x₂.imI < 0.0622 ∧
          0.0995 < x₂.imJ ∧ x₂.imJ < 0.0996 ∧ 0.1578 < x₂.imK ∧ x₂.imK < 0.1579) := by
  intro b c z; dsimp only [b, c, z]; rw [fibonacciQuat_five, fibonacciQuat_ten]
  exact case4_cubic_certify 16.934904 16.934935 (by dsimp only [boxSpecs, linDivIn]; norm_num)

/-- Invariants, cubic interval, and root enclosures for `P_3, P_3` at `(-1, -1)`. -/
theorem ex_5_10a_pell3_neg1_neg1 :
    let b : ℍ[ℝ,-1,-1] := pellQuat (-1) (-1) 3
    let z := huangSoCubicPosRoot (quadParamA b b) (quadParamB b b) (quadParamC b b)
    quadParamA b b = 2020.5 ∧ quadParamB b b = 505.3125 ∧
      quadParamC b b = -2019 ∧ 0.9980 < z ∧ z < 0.9981 ∧
      ∃ x₁ x₂ : ℍ[ℝ,-1,-1], x₁ ≠ x₂ ∧ x₁ ^ 2 + b * x₁ + b = 0 ∧ x₂ ^ 2 + b * x₂ + b = 0 ∧
        (∀ x, x ^ 2 + b * x + b = 0 → x = x₁ ∨ x = x₂) ∧
        (-1.001 < x₁.re ∧ x₁.re < -1 ∧ 0.003 < x₁.imI ∧ x₁.imI < 0.004 ∧
          0.008 < x₁.imJ ∧ x₁.imJ < 0.009 ∧ 0.019 < x₁.imK ∧ x₁.imK < 0.021) ∧
        (-2 < x₂.re ∧ x₂.re < -1.999 ∧ -7.004 < x₂.imI ∧ x₂.imI < -7.003 ∧
          -17.009 < x₂.imJ ∧ x₂.imJ < -17.008 ∧ -41.021 < x₂.imK ∧ x₂.imK < -41.019) := by
  intro b z; dsimp only [b, z]; rw [pellQuat_three]
  exact case4_cubic_certify 0.998999 0.99905 (by dsimp only [boxSpecs, linDivIn]; norm_num)

/-- Invariants, cubic interval, and root enclosures for `P_3, P_3` at `(-7, -6)`. -/
theorem ex_5_10b_pell3_neg7_neg6 :
    let b : ℍ[ℝ,-7,-6] := pellQuat (-7) (-6) 3
    let z := huangSoCubicPosRoot (quadParamA b b) (quadParamB b b) (quadParamC b b)
    quadParamA b b = 72680.5 ∧ quadParamB b b = 18170.3125 ∧
      quadParamC b b = -72679 ∧ 0.99994 < z ∧ z < 0.99995 ∧
      ∃ x₁ x₂ : ℍ[ℝ,-7,-6], x₁ ≠ x₂ ∧ x₁ ^ 2 + b * x₁ + b = 0 ∧ x₂ ^ 2 + b * x₂ + b = 0 ∧
        (∀ x, x ^ 2 + b * x + b = 0 → x = x₁ ∨ x = x₂) ∧
        (-1.0001 < x₁.re ∧ x₁.re < -1 ∧ 0 < x₁.imI ∧ x₁.imI < 0.0002 ∧
          0.0002 < x₁.imJ ∧ x₁.imJ < 0.0003 ∧ 0.0005 < x₁.imK ∧ x₁.imK < 0.0007) ∧
        (-2 < x₂.re ∧ x₂.re < -1.9999 ∧ -7.0002 < x₂.imI ∧ x₂.imI < -7 ∧
          -17.0003 < x₂.imJ ∧ x₂.imJ < -17.0002 ∧ -41.0007 < x₂.imK ∧ x₂.imK < -41.0005) := by
  intro b z; dsimp only [b, z]; rw [pellQuat_three]
  exact case4_cubic_certify 0.999969 0.999975 (by dsimp only [boxSpecs, linDivIn]; norm_num)

/-- Invariants, cubic interval, and root enclosures for `P_12, P_19` at `(-1, -1)`. -/
theorem ex_5_10c_pell12_pell19_neg1_neg1 :
    let b : ℍ[ℝ,-1,-1] := pellQuat (-1) (-1) 12
    let c : ℍ[ℝ,-1,-1] := pellQuat (-1) (-1) 19
    let z := huangSoCubicPosRoot (quadParamA b c) (quadParamB b c) (quadParamC b c)
    quadParamA b c = 15649742008.5 ∧ quadParamB b c = 201223166914529938.3125 ∧
      quadParamC b c = -112279524556439 ∧ 51305527.3 < z ∧ z < 51305527.5 ∧
      ∃ x₁ x₂ : ℍ[ℝ,-1,-1], x₁ ≠ x₂ ∧ x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
        (∀ x, x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
        (-478.1062 < x₁.re ∧ x₁.re < -478.1061 ∧ 0.2847 < x₁.imI ∧ x₁.imI < 0.2848 ∧
          0.6874 < x₁.imJ ∧ x₁.imJ < 0.6876 ∧ 1.6597 < x₁.imK ∧ x₁.imK < 1.6599) ∧
        (-7640.8939 < x₂.re ∧ x₂.re < -7640.8938 ∧ -19601.2848 < x₂.imI ∧ x₂.imI < -19601.2847 ∧
          -47321.6876 < x₂.imJ ∧ x₂.imJ < -47321.6874 ∧
          -114244.6599 < x₂.imK ∧ x₂.imK < -114244.6597) := by
  intro b c z; dsimp only [b, c, z]; rw [pellQuat_twelve, pellQuat_nineteen]
  exact case4_cubic_certify 7162.787676 7162.787691 (by dsimp only [boxSpecs, linDivIn]; norm_num)

/-- Invariants, cubic interval, and root enclosures for `P_12, P_19` at `(-7, -6)`. -/
theorem ex_5_10d_pell12_pell19_neg7_neg6 :
    let b : ℍ[ℝ,-7,-6] := pellQuat (-7) (-6) 12
    let c : ℍ[ℝ,-7,-6] := pellQuat (-7) (-6) 19
    let z := huangSoCubicPosRoot (quadParamA b c) (quadParamB b c) (quadParamC b c)
    quadParamA b c = 564261307428.5 ∧ quadParamB b c = 7238333535486963611.3125 ∧
      quadParamC b c = -4041981872234103 ∧ 51308425.9 < z ∧ z < 51308426.1 ∧
      ∃ x₁ x₂ : ℍ[ℝ,-7,-6], x₁ ≠ x₂ ∧ x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
        (∀ x, x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
        (-478.0050 < x₁.re ∧ x₁.re < -478.0049 ∧ 0.0079 < x₁.imI ∧ x₁.imI < 0.0080 ∧
          0.0191 < x₁.imJ ∧ x₁.imJ < 0.0192 ∧ 0.0461 < x₁.imK ∧ x₁.imK < 0.0463) ∧
        (-7640.9951 < x₂.re ∧ x₂.re < -7640.9950 ∧ -19601.0080 < x₂.imI ∧ x₂.imI < -19601.0079 ∧
          -47321.0192 < x₂.imJ ∧ x₂.imJ < -47321.0191 ∧
          -114243.0463 < x₂.imK ∧ x₂.imK < -114243.0461) := by
  intro b c z; dsimp only [b, c, z]; rw [pellQuat_twelve, pellQuat_nineteen]
  exact case4_cubic_certify 7162.990011 7162.990026 (by dsimp only [boxSpecs, linDivIn]; norm_num)

/-- Invariants, cubic interval, and root enclosures for `L_3, L_8` at `(-1, -1)`. -/
theorem ex_5_11a_lucas3_lucas8_neg1_neg1 :
    let b : ℍ[ℝ,-1,-1] := lucasQuat (-1) (-1) 3
    let c : ℍ[ℝ,-1,-1] := lucasQuat (-1) (-1) 8
    let z := huangSoCubicPosRoot (quadParamA b c) (quadParamB b c) (quadParamC b c)
    quadParamA b c = 580 ∧ quadParamB b c = 42463 ∧ quadParamC b c = 8958 ∧
      189.813 < z ∧ z < 189.814 ∧
      ∃ x₁ x₂ : ℍ[ℝ,-1,-1], x₁ ≠ x₂ ∧ x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
        (∀ x, x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
        (4.8886 < x₁.re ∧ x₁.re < 4.8887 ∧ -8.1137 < x₁.imI ∧ x₁.imI < -8.1136 ∧
          -12.8012 < x₁.imJ ∧ x₁.imJ < -12.8011 ∧ -20.8052 < x₁.imK ∧ x₁.imK < -20.8050) ∧
        (-8.8887 < x₂.re ∧ x₂.re < -8.8886 ∧ 1.0405 < x₂.imI ∧ x₂.imI < 1.0406 ∧
          1.7279 < x₂.imJ ∧ x₂.imJ < 1.7281 ∧ 2.8782 < x₂.imK ∧ x₂.imK < 2.8783) := by
  intro b c z; dsimp only [b, c, z]; rw [lucasQuat_three, lucasQuat_eight]
  exact case4_cubic_certify 13.777263 13.777301 (by dsimp only [boxSpecs, linDivIn]; norm_num)

/-- Invariants, cubic interval, and root enclosures for `L_3, L_8` at `(-3, -10)`. -/
theorem ex_5_11b_lucas3_lucas8_neg3_neg10 :
    let b : ℍ[ℝ,-3,-10] := lucasQuat (-3) (-10) 3
    let c : ℍ[ℝ,-3,-10] := lucasQuat (-3) (-10) 8
    let z := huangSoCubicPosRoot (quadParamA b c) (quadParamB b c) (quadParamC b c)
    quadParamA b c = 11163 ∧ quadParamB b c = 912461 ∧ quadParamC b c = 200864 ∧
      314.974 < z ∧ z < 314.975 ∧
      ∃ x₁ x₂ : ℍ[ℝ,-3,-10], x₁ ≠ x₂ ∧ x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
        (∀ x, x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
        (6.8737 < x₁.re ∧ x₁.re < 6.8738 ∧ -7.0958 < x₁.imI ∧ x₁.imI < -7.0957 ∧
          -11.1282 < x₁.imJ ∧ x₁.imJ < -11.1281 ∧ -18.1933 < x₁.imK ∧ x₁.imK < -18.1931) ∧
        (-10.8738 < x₂.re ∧ x₂.re < -10.8737 ∧ 0.0518 < x₂.imI ∧ x₂.imI < 0.0519 ∧
          0.1149 < x₂.imJ ∧ x₂.imJ < 0.1150 ∧ 0.1975 < x₂.imK ∧ x₂.imK < 0.1976) := by
  intro b c z; dsimp only [b, c, z]; rw [lucasQuat_three, lucasQuat_eight]
  exact case4_cubic_certify 17.747506 17.747536 (by dsimp only [boxSpecs, linDivIn]; norm_num)

/-- Invariants, cubic interval, and root enclosures for `L_11, L_14` at `(-1, -1)`. -/
theorem ex_5_11c_lucas11_lucas14_neg1_neg1 :
    let b : ℍ[ℝ,-1,-1] := lucasQuat (-1) (-1) 11
    let c : ℍ[ℝ,-1,-1] := lucasQuat (-1) (-1) 14
    let z := huangSoCubicPosRoot (quadParamA b c) (quadParamB b c) (quadParamC b c)
    quadParamA b c = 1067659.5 ∧ quadParamB b c = 9935669015.0625 ∧ quadParamC b c = -206870210 ∧
      36298.54 < z ∧ z < 36298.55 ∧
      ∃ x₁ x₂ : ℍ[ℝ,-1,-1], x₁ ≠ x₂ ∧ x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
        (∀ x, x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
        (-4.2392 < x₁.re ∧ x₁.re < -4.2391 ∧ 0.0051 < x₁.imI ∧ x₁.imI < 0.0052 ∧
          0.0083 < x₁.imJ ∧ x₁.imJ < 0.0084 ∧ 0.0134 < x₁.imK ∧ x₁.imK < 0.0136) ∧
        (-194.7609 < x₂.re ∧ x₂.re < -194.7608 ∧ -322.0052 < x₂.imI ∧ x₂.imI < -322.0051 ∧
          -521.0084 < x₂.imJ ∧ x₂.imJ < -521.0083 ∧ -843.0136 < x₂.imK ∧ x₂.imK < -843.0134) := by
  intro b c z; dsimp only [b, c, z]; rw [lucasQuat_eleven, lucasQuat_fourteen]
  exact case4_cubic_certify 190.521757 190.521784 (by dsimp only [boxSpecs, linDivIn]; norm_num)

/-- Invariants, cubic interval, and root enclosures for `L_11, L_14` at `(-1.236, -10.023)`. -/
theorem ex_5_11d_lucas11_lucas14_dec_params :
    let b : ℍ[ℝ,(-1.236 : ℝ),(-10.023 : ℝ)] := lucasQuat (-1.236) (-10.023) 11
    let c : ℍ[ℝ,(-1.236 : ℝ),(-10.023 : ℝ)] := lucasQuat (-1.236) (-10.023) 14
    let z := huangSoCubicPosRoot (quadParamA b c) (quadParamB b c) (quadParamC b c)
    quadParamA b c = 11634516.036772 ∧ quadParamB b c = 105832184609.751325 ∧
      quadParamC b c = -2220150838.88946 ∧ 36300.64 < z ∧ z < 36300.65 ∧
      ∃ x₁ x₂ : ℍ[ℝ,(-1.236 : ℝ),(-10.023 : ℝ)],
        x₁ ≠ x₂ ∧ x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
        (∀ x, x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
        (-4.2364 < x₁.re ∧ x₁.re < -4.2363 ∧ 0.0004 < x₁.imI ∧ x₁.imI < 0.0005 ∧
          0.0007 < x₁.imJ ∧ x₁.imJ < 0.0009 ∧ 0.0012 < x₁.imK ∧ x₁.imK < 0.0014) ∧
        (-194.7637 < x₂.re ∧ x₂.re < -194.7636 ∧ -322.0006 < x₂.imI ∧ x₂.imI < -322.0004 ∧
          -521.0009 < x₂.imJ ∧ x₂.imJ < -521.0007 ∧ -843.0014 < x₂.imK ∧ x₂.imK < -843.0012) := by
  intro b c z; dsimp only [b, c, z]; rw [lucasQuat_eleven, lucasQuat_fourteen]
  exact case4_cubic_certify 190.527268 190.527295 (by dsimp only [boxSpecs, linDivIn]; norm_num)

/-! ### 4. Errata witnesses -/

/-- Invariant sign witness for `F_5, F_10` in `ℍ[ℝ,-63/10,-21/4]`: `quadParamC b c` equals
`272916.525` and differs from `-272916.525`. -/
theorem erratum_ex_5_9d_C_sign :
    let b : ℍ[ℝ,(-63 / 10 : ℝ),(-21 / 4 : ℝ)] := fibonacciQuat (-63 / 10) (-21 / 4) 5
    let c : ℍ[ℝ,(-63 / 10 : ℝ),(-21 / 4 : ℝ)] := fibonacciQuat (-63 / 10) (-21 / 4) 10
    quadParamC b c = 272916.525 ∧ quadParamC b c ≠ -272916.525 := by
  intro b c; dsimp only [b, c]
  rw [fibonacciQuat_five, fibonacciQuat_ten, quadParamC_eq]
  norm_num

/-- Discrepancy witness for the Pell sequence definition vs. `P_3`: the canonical Pell quaternion
`⟨pellSeq 3, pellSeq 4, pellSeq 5, pellSeq 6⟩` equals `⟨5, 12, 29, 70⟩`, whereas
`pellQuat α β 3` equals `⟨3, 7, 17, 41⟩`. -/
theorem erratum_ex_5_10_pell_sequence_mismatch (α β : ℝ) :
    (⟨pellSeq 3, pellSeq 4, pellSeq 5, pellSeq 6⟩ : ℍ[ℝ,α,β]) = ⟨5, 12, 29, 70⟩ ∧
      (⟨pellSeq 3, pellSeq 4, pellSeq 5, pellSeq 6⟩ : ℍ[ℝ,α,β]) ≠ pellQuat α β 3 := by
  have hq : (⟨pellSeq 3, pellSeq 4, pellSeq 5, pellSeq 6⟩ : ℍ[ℝ,α,β]) = ⟨5, 12, 29, 70⟩ := by
    rw [(pPair_eq 3).1, (pPair_eq 3).2, (pPair_eq 5).1, (pPair_eq 5).2,
      show pPair 3 = (5, 12) by decide, show pPair 5 = (29, 70) by decide]; norm_num
  exact ⟨hq, fun heq ↦ by
    rw [hq, pellQuat_three] at heq; exact absurd (congrArg re heq) (by norm_num)⟩

/-- Parameter discrepancy witness for `L_11, L_14`: at `(-1, -1)`, `quadParamA/B/C` differ from
`(24326817.5, 221017587902.5625, -4638388100)`, whereas at `(-3, -10)` they match those values
exactly. -/
theorem erratum_ex_5_11c_parameters :
    let b1 : ℍ[ℝ,-1,-1] := lucasQuat (-1) (-1) 11; let c1 : ℍ[ℝ,-1,-1] := lucasQuat (-1) (-1) 14
    let b2 : ℍ[ℝ,-3,-10] := lucasQuat (-3) (-10) 11; let c2 : ℍ[ℝ,-3,-10] := lucasQuat (-3) (-10) 14
    quadParamA b1 c1 ≠ 24326817.5 ∧ quadParamB b1 c1 ≠ 221017587902.5625 ∧
      quadParamC b1 c1 ≠ -4638388100 ∧ quadParamA b2 c2 = 24326817.5 ∧
      quadParamB b2 c2 = 221017587902.5625 ∧ quadParamC b2 c2 = -4638388100 := by
  intro b1 c1 b2 c2; dsimp only [b1, c1, b2, c2]
  rw [lucasQuat_eleven, lucasQuat_fourteen, lucasQuat_eleven, lucasQuat_fourteen]
  simp only [quadParamA_eq, quadParamB_eq, quadParamC_eq]; norm_num

private lemma imI_quad_gt_one_tenth {α β b1 b2 b3 b4 c1 c2 c3 c4 x1 x2 x3 x4 : ℝ}
    (hα : α < 0) (hβ : β < 0)
    (h : 0.1 < -α * (2 * x1 * x2 + b1 * x2 + b2 * x1 - β * b3 * x4 + β * b4 * x3 + c2) ^ 2) :
    0.1 < normForm α 0 β ((⟨x1, x2, x3, x4⟩ : ℍ[ℝ,α,β]) ^ 2 +
      ⟨b1, b2, b3, b4⟩ * ⟨x1, x2, x3, x4⟩ + ⟨c1, c2, c3, c4⟩) := by
  rw [normForm_apply_coordinates]
  set q := (⟨x1, x2, x3, x4⟩ : ℍ[ℝ,α,β]) ^ 2 +
    ⟨b1, b2, b3, b4⟩ * ⟨x1, x2, x3, x4⟩ + ⟨c1, c2, c3, c4⟩
  have h1 := sq_nonneg q.re
  have h3 := mul_nonneg (neg_pos.mpr hβ).le (sq_nonneg q.imJ)
  have h4 := mul_nonneg (mul_pos_of_neg_of_neg hα hβ).le (sq_nonneg q.imK)
  have him : q.imI = 2 * x1 * x2 + b1 * x2 + b2 * x1 - β * b3 * x4 + β * b4 * x3 + c2 := by
    simp only [q, sq, imI_add, imI_mul]; ring
  linarith [him ▸ h]

/-- Residual lower-bound witness: all twelve candidate `x_1` approximations for the Fibonacci,
companion-Pell, and Lucas quaternion equations have reduced-norm residual strictly greater than
`0.1`. -/
theorem erratum_ex_5_9_to_5_11_printed_residuals :
    let q59a : ℍ[ℝ,-1,-1] := ⟨-1, -3.030306, -4.560714, -8.080816⟩
    let q59b : ℍ[ℝ,(-63 / 10 : ℝ),(-21 / 4 : ℝ)] := ⟨-1, -3.001301, -4.870961, -8.003470⟩
    let q59c : ℍ[ℝ,-1,-1] := ⟨4.361182, -9.008123, -10.308573, -23.657396⟩
    let q59d : ℍ[ℝ,-63 / 10,-21 / 4] := ⟨5.967453, -8.058866, -11.642625, -21.158442⟩
    let q510a : ℍ[ℝ,-1,-1] := ⟨-1.000494, 0.003464, 0.292570, 0.020287⟩
    let q510b : ℍ[ℝ,-7,-6] := ⟨-1.000014, 0.000096, 0.055517, 0.000564⟩
    let q510c : ℍ[ℝ,-1,-1] := ⟨-478.106158, 0.284778, 136.813987, 1.659808⟩
    let q510d : ℍ[ℝ,-7,-6] := ⟨-478.004992, 0.007936, 26.572949, 0.046254⟩
    let q511a : ℍ[ℝ,-1,-1] := ⟨4.888642, -8.113676, -8.726917, -20.805123⟩
    let q511b : ℍ[ℝ,-3,-10] := ⟨6.873759, -7.095766, -10.394477, -18.193193⟩
    let q511c : ℍ[ℝ,-1,-1] := ⟨-4.236204, 0.000233, 0.283353, 0.000622⟩
    let q511d : ℍ[ℝ,(-1.236 : ℝ),(-10.023 : ℝ)] := ⟨-4.236359, 0.000487, 0.243975, 0.001297⟩
    0.1 < normForm (-1) 0 (-1) (q59a ^ 2 + fibonacciQuat (-1) (-1) 3 * q59a +
        fibonacciQuat (-1) (-1) 3) ∧
      0.1 < normForm (-63 / 10) 0 (-21 / 4) (q59b ^ 2 +
        fibonacciQuat (-63 / 10) (-21 / 4) 3 * q59b + fibonacciQuat (-63 / 10) (-21 / 4) 3) ∧
      0.1 < normForm (-1) 0 (-1) (q59c ^ 2 + fibonacciQuat (-1) (-1) 5 * q59c +
        fibonacciQuat (-1) (-1) 10) ∧
      0.1 < normForm (-63 / 10) 0 (-21 / 4) (q59d ^ 2 +
        fibonacciQuat (-63 / 10) (-21 / 4) 5 * q59d + fibonacciQuat (-63 / 10) (-21 / 4) 10) ∧
      0.1 < normForm (-1) 0 (-1) (q510a ^ 2 + pellQuat (-1) (-1) 3 * q510a + pellQuat (-1) (-1) 3) ∧
      0.1 < normForm (-7) 0 (-6) (q510b ^ 2 + pellQuat (-7) (-6) 3 * q510b + pellQuat (-7) (-6) 3) ∧
      0.1 < normForm (-1) 0 (-1)
        (q510c ^ 2 + pellQuat (-1) (-1) 12 * q510c + pellQuat (-1) (-1) 19) ∧
      0.1 < normForm (-7) 0 (-6)
        (q510d ^ 2 + pellQuat (-7) (-6) 12 * q510d + pellQuat (-7) (-6) 19) ∧
      0.1 < normForm (-1) 0 (-1)
        (q511a ^ 2 + lucasQuat (-1) (-1) 3 * q511a + lucasQuat (-1) (-1) 8) ∧
      0.1 < normForm (-3) 0 (-10)
        (q511b ^ 2 + lucasQuat (-3) (-10) 3 * q511b + lucasQuat (-3) (-10) 8) ∧
      0.1 < normForm (-1) 0 (-1)
        (q511c ^ 2 + lucasQuat (-1) (-1) 11 * q511c + lucasQuat (-1) (-1) 14) ∧
      0.1 < normForm (-1.236) 0 (-10.023) (q511d ^ 2 +
        lucasQuat (-1.236) (-10.023) 11 * q511d + lucasQuat (-1.236) (-10.023) 14) := by
  intro q59a q59b q59c q59d q510a q510b q510c q510d q511a q511b q511c q511d
  rw [fibonacciQuat_three, fibonacciQuat_three, fibonacciQuat_five, fibonacciQuat_ten,
    fibonacciQuat_five, fibonacciQuat_ten, pellQuat_three, pellQuat_three,
    pellQuat_twelve, pellQuat_nineteen, pellQuat_twelve, pellQuat_nineteen,
    lucasQuat_three, lucasQuat_eight, lucasQuat_three, lucasQuat_eight,
    lucasQuat_eleven, lucasQuat_fourteen, lucasQuat_eleven, lucasQuat_fourteen]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact imI_quad_gt_one_tenth (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2304_08930
