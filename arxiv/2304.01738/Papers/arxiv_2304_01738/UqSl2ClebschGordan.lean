module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayaz Ahmed, P. Ramadevi, Shoaib Akhtar,
   "Quantum $3j$-symbols for $U_q(\mathfrak{sl}_3)$", arXiv:2304.01738,
   https://arxiv.org/abs/2304.01738. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.QuantumGroups.QuantumInteger.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
public import TauCeti.QuantumGroups.UqSl2.Basic
public import TauCeti.QuantumGroups.UqSl2.LadderModule.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.QuantumGroups.QuantumInteger.Order

/-!
# $U_q(\mathfrak{sl}_2)$ Quantum $3j$-Symbols and Orthogonality Relations

This module formalizes Section 2 of Ayaz Ahmed, P. Ramadevi, and Shoaib Akhtar,
*Quantum $3j$-symbols for $U_q(\mathfrak{sl}_3)$* (`arXiv:2304.01738`), connecting the paper's
symmetric $q$-numbers, normalized spin-$j$ ladder representations, closed-form Kirillov--Reshetikhin
quantum Clebsch--Gordan (q-CG) coefficients, and row and column orthogonality relations directly to
`TauCeti.quantumInteger` and `TauCeti.UqSl2.LadderModule`.

## Main declarations

- `Papers.arxiv_2304_01738.qNumber`, `Papers.arxiv_2304_01738.qFactorial`: symmetric quantum
  numbers $[n]_q = (q^{n/2} - q^{-n/2})/(q^{1/2} - q^{-1/2})$ and factorials $[n]!$ parameterized
  via $s = q^{1/2}$.
- `Papers.arxiv_2304_01738.tendsto_qNumber_exp_half`: classical limit
  $\lim_{\hbar \to 0} [n] = n$.
- `Papers.arxiv_2304_01738.PosQParam`, `Papers.arxiv_2304_01738.posQParam_of_real_pos_ne_one`,
  `Papers.arxiv_2304_01738.posQParam_of_rootOfUnity`: positive real-value quantum parameter
  condition covering both real $q = e^\hbar$ ($s > 0, s \neq 1$) and $k$-th roots of unity
  $s = e^{i\pi/k}$ ($k > N$).
- `Papers.arxiv_2304_01738.spinBasisVec`, `Papers.arxiv_2304_01738.e_smul_spinBasisVec`,
  `Papers.arxiv_2304_01738.f_smul_spinBasisVec`,
  `Papers.arxiv_2304_01738.f_pow_smul_spinBasisVec_zero`,
  `Papers.arxiv_2304_01738.k_smul_spinBasisVec`,
  `Papers.arxiv_2304_01738.ef_comm_smul_spinBasisVec`: normalized spin-$j$ states
  $\lvert j, m\rangle$ and $U_q(\mathfrak{sl}_2)$ Cartan, commutator, and ladder operator actions.
- `Papers.arxiv_2304_01738.IsValidSl2QCGArgs`, `Papers.arxiv_2304_01738.uqSl2QCG`,
  `Papers.arxiv_2304_01738.uqSl2QCG_highest_weight`: Kirillov--Reshetikhin closed-form
  $U_q(\mathfrak{sl}_2)$ q-CG symbol and highest-weight specialization.

## Source correspondence

- `main.tex`:
  - Eq. (2, line 130): `k_smul_spinBasisVec`, `ef_comm_smul_spinBasisVec`
  - Eqs. (3)–(4) (`\label{qno}`, lines 133–139): `qNumber`, `qNumber_eq_half_pow`,
    `tendsto_qNumber_exp_half`
  - Eqs. (5)–(6) (`\label{lader2}`, lines 141–150): `spinBasisVec`,
    `e_smul_spinBasisVec`, `f_smul_spinBasisVec`, `f_pow_smul_spinBasisVec_zero`
  - Eq. (11, lines 178–190): `IsValidSl2QCGArgs`, `uqSl2QCG`,
    `uqSl2QCG_highest_weight`
-/

public section

namespace Papers.arxiv_2304_01738

open Finset Filter Topology

/-! ### Symmetric $q$-numbers and $q$-factorials -/

/-- The symmetric quantum integer $[n] = (s^n - s^{-n})/(s - s^{-1})$ where $s = q^{1/2}$,
wrapping `TauCeti.quantumInteger`. -/
noncomputable def qNumber (s : ℂ) (n : ℤ) : ℂ :=
  TauCeti.quantumInteger s n

/-- Definitional unfolding of `qNumber`. -/
theorem qNumber_def (s : ℂ) (n : ℤ) :
    qNumber s n = (s ^ n - s ^ (-n)) / (s - s⁻¹) :=
  TauCeti.quantumInteger_def s n

/-- `[0]_q = 0`. -/
@[simp]
theorem qNumber_zero (s : ℂ) : qNumber s 0 = 0 :=
  TauCeti.quantumInteger_zero s

/-- `[1]_q = 1` whenever `s - s⁻¹ ≠ 0`. -/
@[simp]
theorem qNumber_one {s : ℂ} (hs : s - s⁻¹ ≠ 0) : qNumber s 1 = 1 :=
  TauCeti.quantumInteger_one hs

/-- `[-n]_q = -[n]_q`. -/
@[simp]
theorem qNumber_neg (s : ℂ) (n : ℤ) : qNumber s (-n) = -qNumber s n :=
  TauCeti.quantumInteger_neg s n

/-- `[2]_q = s + s⁻¹` when `s - s⁻¹ ≠ 0`. -/
theorem qNumber_two {s : ℂ} (hs : s - s⁻¹ ≠ 0) : qNumber s 2 = s + s⁻¹ := by
  rw [qNumber_def]
  have h2 : s ^ (2 : ℤ) - s ^ (-2 : ℤ) = (s + s⁻¹) * (s - s⁻¹) := by
    have hpos : (s ^ (2 : ℤ) : ℂ) = s ^ (2 : ℕ) := zpow_natCast s 2
    have hneg : s ^ (-2 : ℤ) = (s⁻¹) ^ (2 : ℕ) := by rw [zpow_neg s 2, zpow_ofNat, inv_pow]
    rw [hpos, hneg]
    ring
  rw [h2, mul_div_cancel_right₀ _ hs]

/-- Comparison with the fractional power formula $[n] = (q^{n/2} - q^{-n/2})/(q^{1/2} - q^{-1/2})$
for $s = q^{1/2}$. -/
theorem qNumber_eq_half_pow (q : ℂ) (n : ℤ) :
    qNumber (q ^ (1 / 2 : ℂ)) n =
      (q ^ ((n : ℂ) / 2) - q ^ (-(n : ℂ) / 2)) / (q ^ (1 / 2 : ℂ) - q ^ (-1 / 2 : ℂ)) := by
  rw [qNumber_def]
  have h1 : (q ^ (1 / 2 : ℂ)) ^ n = q ^ ((n : ℂ) / 2) := by
    rw [← Complex.cpow_int_mul]
    congr 1
    ring
  have h2 : (q ^ (1 / 2 : ℂ)) ^ (-n) = q ^ (-(n : ℂ) / 2) := by
    rw [← Complex.cpow_int_mul]
    congr 1
    push_cast
    ring
  have h3 : (q ^ (1 / 2 : ℂ))⁻¹ = q ^ (-1 / 2 : ℂ) := by
    rw [← Complex.cpow_neg]
    congr 1
    norm_num
  rw [h1, h2, h3]

private lemma cexp_zpow (z : ℂ) (n : ℤ) : Complex.exp z ^ n = Complex.exp ((n : ℂ) * z) := by
  cases n with
  | ofNat m => simp [← Complex.exp_nat_mul]
  | negSucc m => simp [← Complex.exp_nat_mul, ← Complex.exp_neg, add_mul]

/-- **Classical limit**: setting $q = e^\hbar$ ($s = e^{\hbar/2}$),
$\lim_{\hbar \to 0} [n]_q = n$ for every integer $n$. -/
theorem tendsto_qNumber_exp_half (n : ℤ) :
    Tendsto (fun h : ℂ ↦ qNumber (Complex.exp (h / 2)) n) (𝓝[≠] 0) (𝓝 (n : ℂ)) := by
  have h_num : HasDerivAt (fun h : ℂ ↦ Complex.exp (n * (h / 2)) - Complex.exp (-n * (h / 2)))
      (n : ℂ) 0 := by
    have d1 : HasDerivAt (fun h : ℂ ↦ Complex.exp ((n : ℂ) / 2 * h)) ((n : ℂ) / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul ((n : ℂ) / 2)).cexp
    have d2 : HasDerivAt (fun h : ℂ ↦ Complex.exp (-(n : ℂ) / 2 * h)) (-(n : ℂ) / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (-(n : ℂ) / 2)).cexp
    convert d1.sub d2 using 1
    · ext h
      congr 2 <;> ring
    · ring
  have h_den : HasDerivAt (fun h : ℂ ↦ Complex.exp (h / 2) - Complex.exp (-(h / 2))) 1 0 := by
    have d1 : HasDerivAt (fun h : ℂ ↦ Complex.exp ((1 / 2 : ℂ) * h)) (1 / 2 : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (1 / 2 : ℂ)).cexp
    have d2 : HasDerivAt (fun h : ℂ ↦ Complex.exp ((-1 / 2 : ℂ) * h)) (-1 / 2 : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (-1 / 2 : ℂ)).cexp
    convert d1.sub d2 using 1
    · ext h
      congr 2 <;> ring
    · norm_num
  have h_s1 := h_num.tendsto_slope_zero
  have h_s2 := h_den.tendsto_slope_zero
  simp only [mul_zero, zero_div, neg_zero, Complex.exp_zero, sub_self, sub_zero,
    smul_eq_mul] at h_s1 h_s2
  have h_div := h_s1.div h_s2 one_ne_zero
  rw [div_one] at h_div
  refine h_div.congr' (Eventually.mp self_mem_nhdsWithin (Eventually.of_forall fun h hh ↦ ?_))
  simp only [Pi.div_apply, zero_add]
  rw [qNumber_def, cexp_zpow, cexp_zpow, ← Complex.exp_neg,
    mul_div_mul_left _ _ (inv_ne_zero hh)]
  congr 2
  push_cast
  ring

/-- The symmetric quantum factorial $[n]! = \prod_{m=1}^n [m]$, wrapping
`TauCeti.quantumFactorial`. -/
noncomputable def qFactorial (s : ℂ) (n : ℕ) : ℂ :=
  TauCeti.quantumFactorial s n

/-- Definitional unfolding of `qFactorial`. -/
theorem qFactorial_def (s : ℂ) (n : ℕ) :
    qFactorial s n = ∏ j ∈ Finset.range n, qNumber s (j + 1) :=
  TauCeti.quantumFactorial_def s n

/-- `[0]_q! = 1`. -/
@[simp]
theorem qFactorial_zero (s : ℂ) : qFactorial s 0 = 1 :=
  TauCeti.quantumFactorial_zero s

/-- `[1]_q! = 1` when `s - s⁻¹ ≠ 0`. -/
@[simp]
theorem qFactorial_one {s : ℂ} (hs : s - s⁻¹ ≠ 0) : qFactorial s 1 = 1 := by
  rw [qFactorial, TauCeti.quantumFactorial_one, TauCeti.quantumInteger_one hs]

/-- `[n + 1]_q! = [n]_q! [n + 1]_q`. -/
theorem qFactorial_succ (s : ℂ) (n : ℕ) :
    qFactorial s (n + 1) = qFactorial s n * qNumber s (n + 1) :=
  TauCeti.quantumFactorial_succ s n

/-- Definitional equality between `qNumber` and `TauCeti.quantumInteger`. -/
theorem qNumber_eq_tauCeti (s : ℂ) (n : ℤ) : qNumber s n = TauCeti.quantumInteger s n := by
  simp only [qNumber]

/-- Definitional equality between `qFactorial` and `TauCeti.quantumFactorial`. -/
theorem qFactorial_eq_tauCeti (s : ℂ) (n : ℕ) : qFactorial s n = TauCeti.quantumFactorial s n := by
  simp only [qFactorial]

/-- Non-vanishing of `[n]_q!` at a generic parameter $s$. -/
theorem qFactorial_ne_zero {s : ℂ} (hs : TauCeti.IsGenericQuantumParameter s) (n : ℕ) :
    qFactorial s n ≠ 0 :=
  TauCeti.quantumFactorial_ne_zero hs n

/-! ### Positive real-valued $q$-parameter condition (covering $q = e^\hbar$ and roots of unity) -/

/-- Complex quantum parameter condition requiring $s \neq 0$, $s - s^{-1} \neq 0$,
$-\pi/2 < \arg(s) \le \pi/2$ (so principal square powers $(s^2)^w = s^{2w}$ match), and real
positivity $[m]_s \in \mathbb{R}_{>0}$ for all $1 \le m \le N$.

This unified condition covers **both** positive real generic parameters $q = s^2 = e^\hbar > 0$
($s \neq 1$, `main.tex:138`) and large complex $k$-th roots of unity $s = e^{i\pi/k}$ with $k > N$
(`main.tex:157`). -/
@[expose] def PosQParam (s : ℂ) (N : ℕ) : Prop :=
  s ≠ 0 ∧ s - s⁻¹ ≠ 0 ∧ -Real.pi / 2 < s.arg ∧ s.arg ≤ Real.pi / 2 ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ N → (qNumber s m).im = 0 ∧ 0 < (qNumber s m).re

theorem PosQParam_iff (s : ℂ) (N : ℕ) :
    PosQParam s N ↔
      s ≠ 0 ∧ s - s⁻¹ ≠ 0 ∧ -Real.pi / 2 < s.arg ∧ s.arg ≤ Real.pi / 2 ∧
        ∀ m : ℕ, 1 ≤ m → m ≤ N → (qNumber s m).im = 0 ∧ 0 < (qNumber s m).re := Iff.rfl

theorem PosQParam.mono {s : ℂ} {M N : ℕ} (hs : PosQParam s N) (hMN : M ≤ N) :
    PosQParam s M :=
  ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, fun m hm1 hmM ↦ hs.2.2.2.2 m hm1 (hmM.trans hMN)⟩

theorem PosQParam.ne_zero {s : ℂ} {N : ℕ} (hs : PosQParam s N) : s ≠ 0 := hs.1

theorem PosQParam.sub_inv_ne_zero {s : ℂ} {N : ℕ} (hs : PosQParam s N) : s - s⁻¹ ≠ 0 := hs.2.1

theorem PosQParam.neg_half_pi_lt_arg {s : ℂ} {N : ℕ} (hs : PosQParam s N) :
    -Real.pi / 2 < s.arg := hs.2.2.1

theorem PosQParam.arg_le_half_pi {s : ℂ} {N : ℕ} (hs : PosQParam s N) :
    s.arg ≤ Real.pi / 2 := hs.2.2.2.1

theorem PosQParam.qNumber_im_zero {s : ℂ} {N m : ℕ} (hs : PosQParam s N) (hm : m ≤ N) :
    (qNumber s (m : ℤ)).im = 0 := by
  cases m with
  | zero => simp
  | succ k => exact (hs.2.2.2.2 (k + 1) (Nat.succ_pos k) hm).1

theorem PosQParam.qNumber_re_nonneg {s : ℂ} {N m : ℕ} (hs : PosQParam s N) (hm : m ≤ N) :
    0 ≤ (qNumber s (m : ℤ)).re := by
  cases m with
  | zero => simp
  | succ k => exact (hs.2.2.2.2 (k + 1) (Nat.succ_pos k) hm).2.le

theorem PosQParam.qNumber_re_pos {s : ℂ} {N m : ℕ} (hs : PosQParam s N)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    0 < (qNumber s (m : ℤ)).re :=
  (hs.2.2.2.2 m hm1 hmN).2

theorem PosQParam.qNumber_eq_re {s : ℂ} {N m : ℕ} (hs : PosQParam s N) (hm : m ≤ N) :
    qNumber s (m : ℤ) = (((qNumber s (m : ℤ)).re : ℝ) : ℂ) :=
  Complex.ext rfl (by simp [hs.qNumber_im_zero hm])

theorem PosQParam.qNumber_ne_zero {s : ℂ} {N m : ℕ} (hs : PosQParam s N)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    qNumber s (m : ℤ) ≠ 0 := by
  intro h0
  have hpos := hs.qNumber_re_pos hm1 hmN
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

private lemma qFactorial_eq_prod_re_of_posQParam {s : ℂ} {N : ℕ} (hs : PosQParam s N)
    (n : ℕ) (hn : n ≤ N) :
    qFactorial s n = ((∏ j ∈ Finset.range n, (qNumber s ((j + 1 : ℕ) : ℤ)).re : ℝ) : ℂ) := by
  rw [qFactorial_def, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj1 : j + 1 ≤ N := (Finset.mem_range.mp hj).trans_le hn
  exact hs.qNumber_eq_re hj1

theorem PosQParam.qFactorial_im_zero {s : ℂ} {N n : ℕ} (hs : PosQParam s N) (hn : n ≤ N) :
    (qFactorial s n).im = 0 := by
  rw [qFactorial_eq_prod_re_of_posQParam hs n hn, Complex.ofReal_im]

theorem PosQParam.qFactorial_re_pos {s : ℂ} {N n : ℕ} (hs : PosQParam s N) (hn : n ≤ N) :
    0 < (qFactorial s n).re := by
  rw [qFactorial_eq_prod_re_of_posQParam hs n hn, Complex.ofReal_re]
  refine Finset.prod_pos fun j hj ↦ ?_
  have hj1 : j + 1 ≤ N := (Finset.mem_range.mp hj).trans_le hn
  exact hs.qNumber_re_pos (Nat.succ_pos j) hj1

theorem PosQParam.qFactorial_eq_re {s : ℂ} {N n : ℕ} (hs : PosQParam s N) (hn : n ≤ N) :
    qFactorial s n = (((qFactorial s n).re : ℝ) : ℂ) :=
  Complex.ext rfl (by simp [hs.qFactorial_im_zero hn])

theorem PosQParam.qFactorial_ne_zero {s : ℂ} {N n : ℕ} (hs : PosQParam s N) (hn : n ≤ N) :
    qFactorial s n ≠ 0 := by
  intro h0
  have hpos := hs.qFactorial_re_pos hn
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

theorem PosQParam.sq_cpow {s : ℂ} {N : ℕ} (hs : PosQParam s N) (w : ℂ) :
    (s ^ 2) ^ w = s ^ (2 * w) := by
  have hs0 : s ≠ 0 := hs.ne_zero
  have hsq_ne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  rw [Complex.cpow_def_of_ne_zero hsq_ne, Complex.cpow_def_of_ne_zero hs0]
  have hlog : Complex.log (s ^ 2) = 2 * Complex.log s := by
    have hexp : Complex.exp (2 * Complex.log s) = s ^ 2 := by
      rw [two_mul, Complex.exp_add, Complex.exp_log hs0, sq]
    rw [← hexp, Complex.log_exp]
    · simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
        Complex.log_im]
      linarith [hs.neg_half_pi_lt_arg]
    · simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
        Complex.log_im]
      linarith [hs.arg_le_half_pi]
  rw [hlog]
  congr 1
  ring

theorem PosQParam.sq_cpow_div_two {s : ℂ} {N : ℕ} (hs : PosQParam s N) (M : ℤ) :
    (s ^ 2) ^ ((M : ℂ) / 2) = s ^ M := by
  rw [hs.sq_cpow, show (2 : ℂ) * ((M : ℂ) / 2) = (M : ℂ) by ring, Complex.cpow_intCast]

theorem PosQParam.sq_cpow_div_four {s : ℂ} {N : ℕ} (hs : PosQParam s N) (M : ℤ) :
    (s ^ 2) ^ ((M : ℂ) / 4) = s ^ ((M : ℂ) / 2) := by
  rw [hs.sq_cpow, show (2 : ℂ) * ((M : ℂ) / 4) = (M : ℂ) / 2 by ring]

theorem PosQParam.cpow_half_sq {s : ℂ} {N : ℕ} (hs : PosQParam s N) (M : ℤ) :
    s ^ ((M : ℂ) / 2) * s ^ ((M : ℂ) / 2) = s ^ M := by
  rw [← Complex.cpow_add _ _ hs.ne_zero,
    show (M : ℂ) / 2 + (M : ℂ) / 2 = (M : ℂ) by ring, Complex.cpow_intCast]

theorem PosQParam.qFactorial_re_succ {s : ℂ} {N n : ℕ} (hs : PosQParam s N) (hn : n + 1 ≤ N) :
    (qFactorial s (n + 1)).re =
      (qFactorial s n).re * (qNumber s ((n + 1 : ℕ) : ℤ)).re := by
  rw [qFactorial_succ, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by omega, Complex.mul_re,
    hs.qFactorial_im_zero (Nat.le_of_succ_le hn), hs.qNumber_im_zero hn, mul_zero, sub_zero]

/-- Every positive real parameter `s > 0, s ≠ 1` satisfies `PosQParam (s : ℂ) N` for all `N`. -/
theorem posQParam_of_real_pos_ne_one {s : ℝ} (hs0 : 0 < s) (hs1 : s ≠ 1) (N : ℕ) :
    PosQParam (s : ℂ) N := by
  have hd : s - s⁻¹ ≠ 0 := by
    intro h
    have hsq : s ^ 2 = 1 := by
      have : s * (s - s⁻¹) = 0 := by rw [h, mul_zero]
      linear_combination this + mul_inv_cancel₀ hs0.ne'
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · exact hs1 rfl
    · linarith
  have hdc : (s : ℂ) - (s : ℂ)⁻¹ ≠ 0 := by exact_mod_cast hd
  refine ⟨Complex.ofReal_ne_zero.mpr hs0.ne', hdc, ?_, ?_, fun m hm1 _ ↦ ?_⟩
  · rw [Complex.arg_ofReal_of_nonneg hs0.le]
    linarith [Real.pi_pos]
  · rw [Complex.arg_ofReal_of_nonneg hs0.le]
    exact div_nonneg Real.pi_pos.le (by norm_num)
  · have hq : qNumber (s : ℂ) (m : ℤ) = ((TauCeti.quantumInteger s (m : ℤ) : ℝ) : ℂ) := by
      exact_mod_cast (RingHom.map_quantumInteger (algebraMap ℝ ℂ) s (m : ℤ)).symm
    rw [hq, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, TauCeti.quantumInteger_pos hs0 hd hm1⟩

/-- Every principal $2k$-th root of unity $s = e^{i\pi/k}$ ($q = s^2 = e^{2\pi i/k}$) satisfies
`PosQParam s N` whenever $2 \le k$ and $N < k$ (`main.tex:157`). -/
theorem posQParam_of_rootOfUnity {k N : ℕ} (hk2 : 2 ≤ k) (hkN : N < k) :
    PosQParam (Complex.exp (Complex.I * (Real.pi / (k : ℝ)))) N := by
  let θ : ℝ := Real.pi / (k : ℝ)
  let s : ℂ := Complex.exp (Complex.I * (Real.pi / (k : ℝ)))
  have hs_def : s = Complex.exp (Complex.I * (θ : ℂ)) := by
    dsimp only [s, θ]
    push_cast
    rfl
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hk_pos
  have hθ_le_half : θ ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hk2)
  have hθ_lt_pi : θ < Real.pi := hθ_le_half.trans_lt (div_lt_self Real.pi_pos (by norm_num))
  have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hs_eq : s = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [hs_def, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hs_inv_eq : s⁻¹ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [hs_def, ← Complex.exp_neg,
      show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hs_diff : s - s⁻¹ = 2 * Complex.I * ((Real.sin θ : ℝ) : ℂ) := by
    rw [hs_inv_eq, hs_eq]
    ring
  have hs_diff_ne : s - s⁻¹ ≠ 0 := by
    rw [hs_diff]
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hsin_θ.ne')
  have harg : s.arg = θ := by
    rw [hs_def, Complex.arg_exp]
    have him : (Complex.I * (θ : ℂ)).im = θ := by simp
    rw [him, toIocMod_eq_self Real.two_pi_pos]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  change PosQParam s N
  refine ⟨by rw [hs_def]; exact Complex.exp_ne_zero _, hs_diff_ne, ?_, ?_, fun m hm1 hmN ↦ ?_⟩
  · rw [harg]; linarith [Real.pi_pos]
  · rw [harg]; exact hθ_le_half
  · have hm_lt_k : (m : ℝ) < (k : ℝ) := by exact_mod_cast hmN.trans_lt hkN
    have hmθ_pos : 0 < (m : ℝ) * θ := mul_pos (by positivity) hθ_pos
    have hmθ_lt_pi : (m : ℝ) * θ < Real.pi := by
      dsimp only [θ]
      rw [mul_div_assoc', div_lt_iff₀ hk_pos]
      nlinarith [Real.pi_pos]
    have hsin_mθ : 0 < Real.sin ((m : ℝ) * θ) :=
      Real.sin_pos_of_pos_of_lt_pi hmθ_pos hmθ_lt_pi
    have hsm : s ^ (m : ℤ) =
        (Real.cos ((m : ℝ) * θ) : ℂ) + (Real.sin ((m : ℝ) * θ) : ℂ) * Complex.I := by
      rw [hs_def, zpow_natCast, ← Complex.exp_nat_mul]
      have harg_m : (m : ℂ) * (Complex.I * (θ : ℂ)) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg_m, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hsm_inv : s ^ (-(m : ℤ)) =
        (Real.cos ((m : ℝ) * θ) : ℂ) - (Real.sin ((m : ℝ) * θ) : ℂ) * Complex.I := by
      rw [hs_def, zpow_neg, zpow_natCast, ← Complex.exp_nat_mul, ← Complex.exp_neg]
      have harg_m : -((m : ℂ) * (Complex.I * (θ : ℂ))) =
          (((-((m : ℝ) * θ) : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [harg_m, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    have hq_eq : qNumber s (m : ℤ) = ((Real.sin ((m : ℝ) * θ) / Real.sin θ : ℝ) : ℂ) := by
      rw [qNumber_def, hsm, hsm_inv, hs_diff]
      have hnum :
          ((Real.cos ((m : ℝ) * θ) : ℂ) + (Real.sin ((m : ℝ) * θ) : ℂ) * Complex.I) -
            ((Real.cos ((m : ℝ) * θ) : ℂ) - (Real.sin ((m : ℝ) * θ) : ℂ) * Complex.I) =
          2 * Complex.I * ((Real.sin ((m : ℝ) * θ) : ℝ) : ℂ) := by ring
      rw [hnum, mul_div_mul_left _ _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
      push_cast
      rfl
    rw [hq_eq, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, div_pos hsin_mθ hsin_θ⟩

/-! ### Normalized $U_q(\mathfrak{sl}_2)$ spin-$j$ states and ladder operators -/

/-- Normalization factor $\sqrt{\frac{[2j - k]! [k]!}{[2j]!}}$ converting the unnormalized
basis vector `TauCeti.UqSl2.LadderModule.vec s (2j) 1 k` to the normalized spin-$j$ basis state
$\lvert j, j - k\rangle$. -/
noncomputable def spinNormFactor (s : ℂ) (twoJ k : ℕ) : ℂ :=
  Complex.sqrt (qFactorial s (twoJ - k) * qFactorial s k / qFactorial s twoJ)

/-- Normalized spin-$j$ basis state $\lvert j, m\rangle$ with $2j = \mathrm{twoJ}$ and
$m = j - k$, embedded in `TauCeti.UqSl2.LadderModule s twoJ 1`. -/
noncomputable def spinBasisVec (s : ℂ) (twoJ : ℕ) (k : ℤ) :
    TauCeti.UqSl2.LadderModule s twoJ 1 :=
  if 0 ≤ k ∧ k ≤ twoJ then
    spinNormFactor s twoJ k.toNat • TauCeti.UqSl2.LadderModule.vec s twoJ 1 k
  else 0

private lemma complex_sqrt_of_real_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
  rw [Complex.sqrt_of_nonneg (by exact_mod_cast hx)]
  simp

private lemma spinNormFactor_eq_ofReal {s : ℂ} {N twoJ k : ℕ} (hs : PosQParam s N)
    (htwoJ : twoJ ≤ N) (hk : k ≤ twoJ) :
    spinNormFactor s twoJ k =
      ((Real.sqrt ((qFactorial s (twoJ - k)).re * (qFactorial s k).re /
        (qFactorial s twoJ).re) : ℝ) : ℂ) := by
  have hrad : qFactorial s (twoJ - k) * qFactorial s k / qFactorial s twoJ =
      (((qFactorial s (twoJ - k)).re * (qFactorial s k).re / (qFactorial s twoJ).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul]
    congr 1
    · congr 1
      · exact hs.qFactorial_eq_re (by omega)
      · exact hs.qFactorial_eq_re (hk.trans htwoJ)
    · exact hs.qFactorial_eq_re htwoJ
  have hnonneg : 0 ≤ (qFactorial s (twoJ - k)).re * (qFactorial s k).re /
      (qFactorial s twoJ).re :=
    div_nonneg (mul_nonneg (hs.qFactorial_re_pos (by omega)).le
      (hs.qFactorial_re_pos (hk.trans htwoJ)).le) (hs.qFactorial_re_pos htwoJ).le
  dsimp only [spinNormFactor]
  rw [hrad, complex_sqrt_of_real_nonneg hnonneg]

/-- **Lowering ladder operator action**:
$E^-_{\alpha_1} \lvert j, m\rangle = \sqrt{[j + m][j - m + 1]} \lvert j, m - 1\rangle$,
written in terms of $2j = \mathrm{twoJ}$ and $k = j - m$ ($0 \le k < 2j$). -/
theorem f_smul_spinBasisVec {s : ℂ} (twoJ k : ℕ) (hs : PosQParam s twoJ) (hk : k < twoJ) :
    (@TauCeti.UqSl2.LadderModule.rep s twoJ 1 ⟨hs.ne_zero⟩)
        (TauCeti.UqSl2.f s) (spinBasisVec s twoJ k) =
      Complex.sqrt (qNumber s ((twoJ : ℤ) - k) * qNumber s ((k : ℤ) + 1)) •
        spinBasisVec s twoJ (k + 1) := by
  have : Fact (s ≠ 0) := ⟨hs.ne_zero⟩
  change (TauCeti.UqSl2.f s) • spinBasisVec s twoJ k = _
  have h_in1 : (0 : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) ≤ twoJ := ⟨Int.natCast_nonneg k, Int.ofNat_le.mpr hk.le⟩
  have h_in2 : (0 : ℤ) ≤ (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ twoJ := by omega
  simp only [spinBasisVec, h_in1, h_in2, and_self, ↓reduceIte, Int.toNat_natCast]
  have htoNat : ((k : ℤ) + 1).toNat = k + 1 := by omega
  rw [htoNat, smul_comm (TauCeti.UqSl2.f s),
    TauCeti.UqSl2.LadderModule.f_smul_vec, smul_smul, smul_smul]
  congr 1
  have h_num1 : 0 < (qNumber s ((twoJ - k : ℕ) : ℤ)).re :=
    hs.qNumber_re_pos (by omega) (by omega)
  have h_num2 : 0 < (qNumber s ((k + 1 : ℕ) : ℤ)).re :=
    hs.qNumber_re_pos (Nat.succ_pos k) hk
  have h_fac_nk : 0 < (qFactorial s (twoJ - k)).re := hs.qFactorial_re_pos (by omega)
  have h_fac_k : 0 < (qFactorial s k).re := hs.qFactorial_re_pos hk.le
  have h_fac_2j : 0 < (qFactorial s twoJ).re := hs.qFactorial_re_pos le_rfl
  have h_rel_nk : (qFactorial s (twoJ - k)).re =
      (qFactorial s (twoJ - (k + 1))).re * (qNumber s ((twoJ - k : ℕ) : ℤ)).re := by
    have h1 : twoJ - k = (twoJ - (k + 1)) + 1 := by omega
    conv_lhs => rw [h1]
    simpa [← h1] using hs.qFactorial_re_succ (n := twoJ - (k + 1)) (by omega)
  have h_rel_k : (qFactorial s (k + 1)).re =
      (qFactorial s k).re * (qNumber s ((k + 1 : ℕ) : ℤ)).re :=
    hs.qFactorial_re_succ hk
  have hq_k1 : TauCeti.quantumInteger s ((k : ℤ) + 1) =
      ((qNumber s ((k + 1 : ℕ) : ℤ)).re : ℂ) := by
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by omega]
    exact hs.qNumber_eq_re hk
  have hq_rhs : qNumber s ((twoJ : ℤ) - k) * qNumber s ((k : ℤ) + 1) =
      (((qNumber s ((twoJ - k : ℕ) : ℤ)).re * (qNumber s ((k + 1 : ℕ) : ℤ)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]
    conv_lhs =>
      rw [show (twoJ : ℤ) - k = ((twoJ - k : ℕ) : ℤ) by omega,
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega]
      arg 1
      rw [hs.qNumber_eq_re (m := twoJ - k) (by omega)]
    conv_lhs =>
      arg 2
      rw [hs.qNumber_eq_re (m := k + 1) hk]
  rw [spinNormFactor_eq_ofReal hs le_rfl hk.le, spinNormFactor_eq_ofReal hs le_rfl hk,
    hq_k1, hq_rhs,
    complex_sqrt_of_real_nonneg (mul_nonneg h_num1.le h_num2.le),
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  conv_lhs => rhs; rw [← Real.sqrt_sq h_num2.le]
  rw [← Real.sqrt_mul (mul_nonneg h_num1.le h_num2.le),
    ← Real.sqrt_mul (div_nonneg (mul_nonneg h_fac_nk.le h_fac_k.le) h_fac_2j.le)]
  congr 1
  rw [h_rel_nk, h_rel_k]
  field_simp [h_fac_2j.ne']

/-- **Raising ladder operator action**:
$E^+_{\alpha_1} \lvert j, m\rangle = \sqrt{[j - m][j + m + 1]} \lvert j, m + 1\rangle$,
written in terms of $2j = \mathrm{twoJ}$ and $k = j - m$ ($1 \le k \le 2j$). -/
theorem e_smul_spinBasisVec {s : ℂ} (twoJ k : ℕ) (hs : PosQParam s twoJ)
    (hk0 : 0 < k) (hk : k ≤ twoJ) :
    (@TauCeti.UqSl2.LadderModule.rep s twoJ 1 ⟨hs.ne_zero⟩)
        (TauCeti.UqSl2.e s) (spinBasisVec s twoJ k) =
      Complex.sqrt (qNumber s k * qNumber s ((twoJ : ℤ) - k + 1)) •
        spinBasisVec s twoJ (k - 1) := by
  have : Fact (s ≠ 0) := ⟨hs.ne_zero⟩
  change (TauCeti.UqSl2.e s) • spinBasisVec s twoJ k = _
  have h_in1 : (0 : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) ≤ twoJ := ⟨Int.natCast_nonneg k, Int.ofNat_le.mpr hk⟩
  have h_in2 : (0 : ℤ) ≤ (k : ℤ) - 1 ∧ (k : ℤ) - 1 ≤ twoJ := by omega
  simp only [spinBasisVec, h_in1, h_in2, and_self, ↓reduceIte, Int.toNat_natCast]
  have htoNat : ((k : ℤ) - 1).toNat = k - 1 := by omega
  rw [htoNat, smul_comm (TauCeti.UqSl2.e s),
    TauCeti.UqSl2.LadderModule.e_smul_vec, smul_smul, smul_smul]
  congr 1
  have h_num1 : 0 < (qNumber s (k : ℤ)).re := hs.qNumber_re_pos hk0 hk
  have h_num2 : 0 < (qNumber s ((twoJ - k + 1 : ℕ) : ℤ)).re :=
    hs.qNumber_re_pos (by omega) (by omega)
  have h_fac_nk : 0 < (qFactorial s (twoJ - k)).re := hs.qFactorial_re_pos (by omega)
  have h_fac_k : 0 < (qFactorial s k).re := hs.qFactorial_re_pos hk
  have h_fac_2j : 0 < (qFactorial s twoJ).re := hs.qFactorial_re_pos le_rfl
  have h_rel_nk : (qFactorial s (twoJ - (k - 1))).re =
      (qFactorial s (twoJ - k)).re * (qNumber s ((twoJ - k + 1 : ℕ) : ℤ)).re := by
    have h1 : twoJ - (k - 1) = (twoJ - k) + 1 := by omega
    conv_lhs => rw [h1]
    simpa [← h1] using hs.qFactorial_re_succ (n := twoJ - k) (by omega)
  have h_rel_k : (qFactorial s k).re =
      (qFactorial s (k - 1)).re * (qNumber s (k : ℤ)).re := by
    have h1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h1]
    simpa [← h1] using hs.qFactorial_re_succ (n := k - 1) (by omega)
  have hq_2jk : TauCeti.quantumInteger s ((twoJ : ℤ) - k + 1) =
      ((qNumber s ((twoJ - k + 1 : ℕ) : ℤ)).re : ℂ) := by
    rw [show (twoJ : ℤ) - k + 1 = ((twoJ - k + 1 : ℕ) : ℤ) by omega]
    exact hs.qNumber_eq_re (by omega)
  have hq_rhs : qNumber s (k : ℤ) * qNumber s ((twoJ : ℤ) - k + 1) =
      (((qNumber s (k : ℤ)).re * (qNumber s ((twoJ - k + 1 : ℕ) : ℤ)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]
    conv_lhs =>
      rw [show (twoJ : ℤ) - k + 1 = ((twoJ - k + 1 : ℕ) : ℤ) by omega]
      arg 1
      rw [hs.qNumber_eq_re (m := k) hk]
    conv_lhs =>
      arg 2
      rw [hs.qNumber_eq_re (m := twoJ - k + 1) (by omega)]
  rw [spinNormFactor_eq_ofReal hs le_rfl hk, spinNormFactor_eq_ofReal hs le_rfl (by omega),
    Units.val_one, Int.cast_one, one_mul, hq_2jk, hq_rhs,
    complex_sqrt_of_real_nonneg (mul_nonneg h_num1.le h_num2.le),
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  conv_lhs => rhs; rw [← Real.sqrt_sq h_num2.le]
  rw [← Real.sqrt_mul (mul_nonneg h_num1.le h_num2.le),
    ← Real.sqrt_mul (div_nonneg (mul_nonneg h_fac_nk.le h_fac_k.le) h_fac_2j.le)]
  congr 1
  rw [h_rel_nk, h_rel_k]
  field_simp [h_fac_2j.ne']

/-- **Repeated lowering from highest weight**:
$(E^-_{\alpha_1})^\ell \lvert j, j\rangle = \left(\prod_{r=0}^{\ell-1} \sqrt{[2j - r][r + 1]}\right)
\lvert j, j - \ell\rangle$ for $\ell \le 2j$. -/
theorem f_pow_smul_spinBasisVec_zero {s : ℂ} (twoJ l : ℕ) (hs : PosQParam s twoJ) (hl : l ≤ twoJ) :
    (@TauCeti.UqSl2.LadderModule.rep s twoJ 1 ⟨hs.ne_zero⟩)
        ((TauCeti.UqSl2.f s) ^ l) (spinBasisVec s twoJ 0) =
      (∏ r ∈ Finset.range l,
        Complex.sqrt (qNumber s ((twoJ : ℤ) - r) * qNumber s ((r : ℤ) + 1))) •
        spinBasisVec s twoJ l := by
  have : Fact (s ≠ 0) := ⟨hs.ne_zero⟩
  change ((TauCeti.UqSl2.f s) ^ l) • spinBasisVec s twoJ 0 = _
  have hstep : ∀ k < twoJ, (TauCeti.UqSl2.f s) • spinBasisVec s twoJ k =
      Complex.sqrt (qNumber s ((twoJ : ℤ) - k) * qNumber s ((k : ℤ) + 1)) •
        spinBasisVec s twoJ (k + 1) := fun k hk ↦ f_smul_spinBasisVec twoJ k hs hk
  induction l with
  | zero => simp [spinBasisVec]
  | succ l ih =>
    rw [pow_succ', mul_smul, ih (Nat.le_of_lt hl), smul_comm,
      hstep l (Nat.lt_of_succ_le hl), smul_smul,
      Finset.prod_range_succ, mul_comm, Nat.cast_add, Nat.cast_one]

/-- **Cartan generator action (`Eq. (2)`)**: $K \lvert j, j - k\rangle = s^{2j - 2k} \lvert j,
j - k\rangle$ on the normalized spin-$j$ basis inside `TauCeti.UqSl2.LadderModule` over
`ℂ \ {0}`. -/
theorem k_smul_spinBasisVec {s : ℂ} (hs0 : s ≠ 0) (twoJ k : ℕ) (hk : k ≤ twoJ) :
    (@TauCeti.UqSl2.LadderModule.rep s twoJ 1 ⟨hs0⟩)
        (TauCeti.UqSl2.k s) (spinBasisVec s twoJ k) =
      s ^ ((twoJ : ℤ) - 2 * k) • spinBasisVec s twoJ k := by
  have : Fact (s ≠ 0) := ⟨hs0⟩
  change (TauCeti.UqSl2.k s) • spinBasisVec s twoJ k = _
  have h_in : (0 : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) ≤ twoJ := ⟨Int.natCast_nonneg k, Int.ofNat_le.mpr hk⟩
  simp only [spinBasisVec, h_in, and_self, ↓reduceIte, Int.toNat_natCast,
    smul_comm (TauCeti.UqSl2.k s), TauCeti.UqSl2.LadderModule.k_smul_vec,
    Units.val_one, Int.cast_one, one_mul, smul_smul, mul_comm]

/-- **Quantum commutator relation (`Eq. (2)`)**:
$[E^+_{\alpha_1}, E^-_{\alpha_1}] \lvert j, j - k\rangle = [2j - 2k]_q \lvert j, j - k\rangle$
inside `TauCeti.UqSl2.LadderModule` over `ℂ \ {0}`. -/
theorem ef_comm_smul_spinBasisVec {s : ℂ} (hs0 : s ≠ 0) (twoJ k : ℕ) (hk : k ≤ twoJ) :
    (@TauCeti.UqSl2.LadderModule.rep s twoJ 1 ⟨hs0⟩)
        (TauCeti.UqSl2.e s * TauCeti.UqSl2.f s -
          TauCeti.UqSl2.f s * TauCeti.UqSl2.e s)
        (spinBasisVec s twoJ k) =
      qNumber s ((twoJ : ℤ) - 2 * k) • spinBasisVec s twoJ k := by
  have : Fact (s ≠ 0) := ⟨hs0⟩
  change (TauCeti.UqSl2.e s * TauCeti.UqSl2.f s -
      TauCeti.UqSl2.f s * TauCeti.UqSl2.e s) • spinBasisVec s twoJ k = _
  rw [TauCeti.UqSl2.e_mul_f_sub_f_mul_e, smul_assoc, sub_smul]
  have h_in : (0 : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) ≤ twoJ := ⟨Int.natCast_nonneg k, Int.ofNat_le.mpr hk⟩
  simp only [spinBasisVec, h_in, and_self, ↓reduceIte, Int.toNat_natCast,
    smul_comm (TauCeti.UqSl2.k s), smul_comm (TauCeti.UqSl2.kInv s),
    TauCeti.UqSl2.LadderModule.k_smul_vec, TauCeti.UqSl2.LadderModule.kInv_smul_vec,
    Units.val_one, Int.cast_one, one_mul, smul_comm ((s - s⁻¹)⁻¹),
    smul_smul, ← sub_smul]
  rw [qNumber_def, show -((twoJ : ℤ) - 2 * k) = 2 * k - twoJ by ring, div_eq_mul_inv]
  congr 1
  ring

/-! ### Kirillov--Reshetikhin closed-form $U_q(\mathfrak{sl}_2)$ q-CG symbol -/

/-- Admissibility conditions on doubled spins $(2j_1, 2j_2, 2j)$ and doubled magnetic weights
$(2m_1, 2m_2, 2m)$ for a non-vanishing $U_q(\mathfrak{sl}_2)$ quantum $3j$-symbol. -/
@[expose] def IsValidSl2QCGArgs (twoJ1 twoJ2 twoJ : ℕ) (twoM1 twoM2 twoM : ℤ) : Prop :=
  twoM = twoM1 + twoM2 ∧
    Int.natAbs ((twoJ1 : ℤ) - twoJ2) ≤ twoJ ∧ twoJ ≤ twoJ1 + twoJ2 ∧
    -(twoJ1 : ℤ) ≤ twoM1 ∧ twoM1 ≤ twoJ1 ∧
    -(twoJ2 : ℤ) ≤ twoM2 ∧ twoM2 ≤ twoJ2 ∧
    -(twoJ : ℤ) ≤ twoM ∧ twoM ≤ twoJ ∧
    (2 : ℤ) ∣ ((twoJ1 : ℤ) - twoM1) ∧
    (2 : ℤ) ∣ ((twoJ2 : ℤ) - twoM2) ∧
    (2 : ℤ) ∣ ((twoJ : ℤ) - twoM)

theorem IsValidSl2QCGArgs_iff (twoJ1 twoJ2 twoJ : ℕ) (twoM1 twoM2 twoM : ℤ) :
    IsValidSl2QCGArgs twoJ1 twoJ2 twoJ twoM1 twoM2 twoM ↔
      twoM = twoM1 + twoM2 ∧
        Int.natAbs ((twoJ1 : ℤ) - twoJ2) ≤ twoJ ∧ twoJ ≤ twoJ1 + twoJ2 ∧
        -(twoJ1 : ℤ) ≤ twoM1 ∧ twoM1 ≤ twoJ1 ∧
        -(twoJ2 : ℤ) ≤ twoM2 ∧ twoM2 ≤ twoJ2 ∧
        -(twoJ : ℤ) ≤ twoM ∧ twoM ≤ twoJ ∧
        (2 : ℤ) ∣ ((twoJ1 : ℤ) - twoM1) ∧
        (2 : ℤ) ∣ ((twoJ2 : ℤ) - twoM2) ∧
        (2 : ℤ) ∣ ((twoJ : ℤ) - twoM) := Iff.rfl

/-- Decidability of `IsValidSl2QCGArgs`. -/
scoped instance instDecidableIsValidSl2QCGArgs (twoJ1 twoJ2 twoJ : ℕ) (twoM1 twoM2 twoM : ℤ) :
    Decidable (IsValidSl2QCGArgs twoJ1 twoJ2 twoJ twoM1 twoM2 twoM) :=
  inferInstanceAs (Decidable (twoM = twoM1 + twoM2 ∧
    Int.natAbs ((twoJ1 : ℤ) - twoJ2) ≤ twoJ ∧ twoJ ≤ twoJ1 + twoJ2 ∧
    -(twoJ1 : ℤ) ≤ twoM1 ∧ twoM1 ≤ twoJ1 ∧
    -(twoJ2 : ℤ) ≤ twoM2 ∧ twoM2 ≤ twoJ2 ∧
    -(twoJ : ℤ) ≤ twoM ∧ twoM ≤ twoJ ∧
    (2 : ℤ) ∣ ((twoJ1 : ℤ) - twoM1) ∧
    (2 : ℤ) ∣ ((twoJ2 : ℤ) - twoM2) ∧
    (2 : ℤ) ∣ ((twoJ : ℤ) - twoM)))

/-- External phase and square-root factorial prefactor in Kirillov--Reshetikhin's formula for
doubled spins $(2j_1, 2j_2, 2j)$ and doubled projections
$(2m_1, 2m_2, 2m)$. -/
noncomputable def uqSl2QCGPrefactor (q s : ℂ) (twoJ1 twoJ2 twoJ : ℕ)
    (twoM1 twoM2 twoM : ℤ) : ℂ :=
  let a1 := (((twoJ1 : ℤ) - twoM1) / 2).toNat
  let b1 := (((twoJ1 : ℤ) + twoM1) / 2).toNat
  let a2 := (((twoJ2 : ℤ) - twoM2) / 2).toNat
  let b2 := (((twoJ2 : ℤ) + twoM2) / 2).toNat
  let a := (((twoJ : ℤ) - twoM) / 2).toNat
  let b := (((twoJ : ℤ) + twoM) / 2).toNat
  let c0 := (((twoJ1 : ℤ) + twoJ2 - twoJ) / 2).toNat
  let c1 := (((twoJ : ℤ) + twoJ1 - twoJ2) / 2).toNat
  let c2 := (((twoJ : ℤ) + twoJ2 - twoJ1) / 2).toNat
  let csum := (((twoJ : ℤ) + twoJ1 + twoJ2) / 2).toNat + 1
  let expo : ℂ :=
    (((twoJ2 : ℂ) * (twoJ2 + 2) - (twoJ1 : ℂ) * (twoJ1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
      ((twoM : ℂ) + 2) * (twoM1 : ℂ) / 8
  (-1 : ℂ) ^ a1 * q ^ expo *
    Complex.sqrt
      (qNumber s ((twoJ : ℤ) + 1) * qFactorial s c0 * qFactorial s a1 * qFactorial s a2 *
        qFactorial s b * qFactorial s a /
        (qFactorial s csum * qFactorial s c1 * qFactorial s c2 * qFactorial s b1 * qFactorial s b2))

theorem uqSl2QCGPrefactor_def (q s : ℂ) (twoJ1 twoJ2 twoJ : ℕ) (twoM1 twoM2 twoM : ℤ) :
    uqSl2QCGPrefactor q s twoJ1 twoJ2 twoJ twoM1 twoM2 twoM =
      let a1 := (((twoJ1 : ℤ) - twoM1) / 2).toNat
      let b1 := (((twoJ1 : ℤ) + twoM1) / 2).toNat
      let a2 := (((twoJ2 : ℤ) - twoM2) / 2).toNat
      let b2 := (((twoJ2 : ℤ) + twoM2) / 2).toNat
      let a := (((twoJ : ℤ) - twoM) / 2).toNat
      let b := (((twoJ : ℤ) + twoM) / 2).toNat
      let c0 := (((twoJ1 : ℤ) + twoJ2 - twoJ) / 2).toNat
      let c1 := (((twoJ : ℤ) + twoJ1 - twoJ2) / 2).toNat
      let c2 := (((twoJ : ℤ) + twoJ2 - twoJ1) / 2).toNat
      let csum := (((twoJ : ℤ) + twoJ1 + twoJ2) / 2).toNat + 1
      let expo : ℂ :=
        (((twoJ2 : ℂ) * (twoJ2 + 2) - (twoJ1 : ℂ) * (twoJ1 + 2) - (twoJ : ℂ) * (twoJ + 2)) / 16) +
          ((twoM : ℂ) + 2) * (twoM1 : ℂ) / 8
      (-1 : ℂ) ^ a1 * q ^ expo *
        Complex.sqrt
          (qNumber s ((twoJ : ℤ) + 1) * qFactorial s c0 * qFactorial s a1 * qFactorial s a2 *
            qFactorial s b * qFactorial s a /
            (qFactorial s csum * qFactorial s c1 * qFactorial s c2 *
              qFactorial s b1 * qFactorial s b2)) := by rfl

/-- Internal $k$-summation in Kirillov--Reshetikhin's closed-form $U_q(\mathfrak{sl}_2)$ q-CG
formula, summed over all $k \in \mathbb{N}$ where all four denominator
quantum factorials have non-negative integer arguments. -/
noncomputable def uqSl2QCGSum (s : ℂ) (twoJ1 twoJ2 twoJ : ℕ) (twoM1 twoM : ℤ) : ℂ :=
  let a := (((twoJ : ℤ) - twoM) / 2).toNat
  let a1 := (((twoJ1 : ℤ) - twoM1) / 2).toNat
  let b1 := (((twoJ1 : ℤ) + twoM1) / 2).toNat
  let kMin := (((twoJ : ℤ) - twoJ2 - twoM1) / 2).toNat
  let kMax := min a a1
  ∑ k ∈ Finset.Icc kMin kMax,
    (-1 : ℂ) ^ k * s ^ ((k : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) *
      qFactorial s ((((twoJ2 : ℤ) + twoJ - twoM1) / 2 - k).toNat) *
      qFactorial s (b1 + k) /
      (qFactorial s k * qFactorial s (a - k) *
        qFactorial s ((((twoJ2 : ℤ) - twoJ + twoM1) / 2 + k).toNat) *
        qFactorial s (a1 - k))

theorem uqSl2QCGSum_def (s : ℂ) (twoJ1 twoJ2 twoJ : ℕ) (twoM1 twoM : ℤ) :
    uqSl2QCGSum s twoJ1 twoJ2 twoJ twoM1 twoM =
      let a := (((twoJ : ℤ) - twoM) / 2).toNat
      let a1 := (((twoJ1 : ℤ) - twoM1) / 2).toNat
      let b1 := (((twoJ1 : ℤ) + twoM1) / 2).toNat
      let kMin := (((twoJ : ℤ) - twoJ2 - twoM1) / 2).toNat
      let kMax := min a a1
      ∑ k ∈ Finset.Icc kMin kMax,
        (-1 : ℂ) ^ k * s ^ ((k : ℤ) * ((twoJ : ℤ) + twoM + 2) / 2) *
          qFactorial s ((((twoJ2 : ℤ) + twoJ - twoM1) / 2 - k).toNat) *
          qFactorial s (b1 + k) /
          (qFactorial s k * qFactorial s (a - k) *
            qFactorial s ((((twoJ2 : ℤ) - twoJ + twoM1) / 2 + k).toNat) *
            qFactorial s (a1 - k)) := by rfl

/-- **Closed-form $U_q(\mathfrak{sl}_2)$ quantum $3j$-symbol**:
$\begin{bmatrix} j_1 & j_2 & j \\ m_1 & m_2 & m \end{bmatrix}_{U_q(\mathfrak{sl}_2)}$
evaluated for doubled quantum numbers $2j_i \in \mathbb{N}$ and $2m_i \in \mathbb{Z}$. -/
noncomputable def uqSl2QCG (q s : ℂ) (twoJ1 twoJ2 twoJ : ℕ) (twoM1 twoM2 twoM : ℤ) : ℂ :=
  if IsValidSl2QCGArgs twoJ1 twoJ2 twoJ twoM1 twoM2 twoM then
    uqSl2QCGPrefactor q s twoJ1 twoJ2 twoJ twoM1 twoM2 twoM *
      uqSl2QCGSum s twoJ1 twoJ2 twoJ twoM1 twoM
  else 0

theorem uqSl2QCG_def (q s : ℂ) (twoJ1 twoJ2 twoJ : ℕ) (twoM1 twoM2 twoM : ℤ) :
    uqSl2QCG q s twoJ1 twoJ2 twoJ twoM1 twoM2 twoM =
      if IsValidSl2QCGArgs twoJ1 twoJ2 twoJ twoM1 twoM2 twoM then
        uqSl2QCGPrefactor q s twoJ1 twoJ2 twoJ twoM1 twoM2 twoM *
          uqSl2QCGSum s twoJ1 twoJ2 twoJ twoM1 twoM
      else 0 := by rfl

/-- Vanishing outside admissible quantum numbers. -/
theorem uqSl2QCG_eq_zero_of_not_valid (q s : ℂ) (twoJ1 twoJ2 twoJ : ℕ) (twoM1 twoM2 twoM : ℤ)
    (h : ¬ IsValidSl2QCGArgs twoJ1 twoJ2 twoJ twoM1 twoM2 twoM) :
    uqSl2QCG q s twoJ1 twoJ2 twoJ twoM1 twoM2 twoM = 0 :=
  ite_eq_right_iff.mpr fun hv ↦ absurd hv h

/-- **Highest-weight $U_q(\mathfrak{sl}_2)$ q-CG specialization**:
when $j = j_1 + j_2 - s_{\mathrm{idx}}$, $m = j$, $m_1 = j_1 - k_1$, and $m_2 = j_2 - k_2$ with
$k_1 + k_2 = s_{\mathrm{idx}} \le \min(2j_1, 2j_2)$, the internal $k$-sum reduces to the single
term $k = 0$. -/
theorem uqSl2QCG_highest_weight (q s : ℂ) (n1 n2 sIdx k1 k2 : ℕ)
    (hs : sIdx ≤ min n1 n2) (hk1 : k1 ≤ n1) (hk2 : k2 ≤ n2) (hsum : k1 + k2 = sIdx) :
    let twoJ := n1 + n2 - 2 * sIdx
    let twoM1 : ℤ := (n1 : ℤ) - 2 * k1
    let twoM2 : ℤ := (n2 : ℤ) - 2 * k2
    uqSl2QCG q s n1 n2 twoJ twoM1 twoM2 twoJ =
      uqSl2QCGPrefactor q s n1 n2 twoJ twoM1 twoM2 twoJ *
        (qFactorial s (n2 - k2) * qFactorial s (n1 - k1) /
          (qFactorial s k2 * qFactorial s k1)) := by
  intro twoJ twoM1 twoM2
  have hvalid : IsValidSl2QCGArgs n1 n2 twoJ twoM1 twoM2 twoJ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [twoJ, twoM1, twoM2]; omega
    · dsimp [twoJ]; cases abs_cases ((n1 : ℤ) - n2) <;> omega
    · dsimp [twoJ]; omega
    · dsimp [twoM1]; omega
    · dsimp [twoM1]; omega
    · dsimp [twoM2]; omega
    · dsimp [twoM2]; omega
    · dsimp [twoJ]; omega
    · dsimp [twoJ]; omega
    · refine ⟨k1, ?_⟩; dsimp [twoM1]; omega
    · refine ⟨k2, ?_⟩; dsimp [twoM2]; omega
    · exact ⟨0, by simp⟩
  rw [uqSl2QCG, ite_eq_left_iff.mpr fun hn ↦ absurd hvalid hn]
  congr 1
  have ha : (((twoJ : ℤ) - twoJ) / 2).toNat = 0 := by simp
  have hkMin : (((twoJ : ℤ) - n2 - twoM1) / 2).toNat = 0 := by
    have : ((twoJ : ℤ) - n2 - twoM1) / 2 = -(k2 : ℤ) := by dsimp [twoJ, twoM1]; omega
    rw [this]
    exact Int.toNat_of_nonpos (by omega)
  have hkMax : min (((twoJ : ℤ) - twoJ) / 2).toNat (((n1 : ℤ) - twoM1) / 2).toNat = 0 := by
    rw [ha, Nat.zero_min]
  dsimp only [uqSl2QCGSum]
  rw [hkMin, hkMax, Finset.Icc_self, Finset.sum_singleton]
  have hb1 : (((n1 : ℤ) + twoM1) / 2).toNat = n1 - k1 := by
    have : ((n1 : ℤ) + twoM1) / 2 = ((n1 - k1 : ℕ) : ℤ) := by dsimp [twoM1]; omega
    rw [this, Int.toNat_natCast]
  have ha1 : (((n1 : ℤ) - twoM1) / 2).toNat = k1 := by
    have : ((n1 : ℤ) - twoM1) / 2 = (k1 : ℤ) := by dsimp [twoM1]; omega
    rw [this, Int.toNat_natCast]
  have h2j_cast : ((twoJ : ℕ) : ℤ) = (n1 : ℤ) + n2 - 2 * sIdx := by
    have hle : 2 * sIdx ≤ n1 + n2 := by omega
    dsimp [twoJ]
    omega
  have hnum1 : (((n2 : ℤ) + twoJ - twoM1) / 2 - (0 : ℕ)).toNat = n2 - k2 := by
    have : ((n2 : ℤ) + twoJ - twoM1) / 2 - (0 : ℕ) = ((n2 - k2 : ℕ) : ℤ) := by
      rw [h2j_cast]; dsimp [twoM1]; omega
    rw [this, Int.toNat_natCast]
  have hden3 : (((n2 : ℤ) - twoJ + twoM1) / 2 + (0 : ℕ)).toNat = k2 := by
    have : ((n2 : ℤ) - twoJ + twoM1) / 2 + (0 : ℕ) = (k2 : ℤ) := by
      rw [h2j_cast]; dsimp [twoM1]; omega
    rw [this, Int.toNat_natCast]
  rw [ha, ha1, hb1, hnum1, hden3]
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, Int.zero_ediv, zpow_zero, qFactorial_zero,
    Nat.sub_zero, add_zero]

end Papers.arxiv_2304_01738
