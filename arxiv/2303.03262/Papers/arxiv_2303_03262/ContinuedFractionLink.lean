module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Batic, Marek Nowakowski, "The
   mathematical foundations of the asymptotic iteration method", arXiv:2303.03262 (v1),
   https://arxiv.org/abs/2303.03262, DOI: https://doi.org/10.1002/mma.9154. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03262.AIMRecurrence
public import PaperLib.Analysis.ODE.Riccati
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.ContinuedFractions.Basic

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.Algebra.ContinuedFractions.Euler
import Mathlib.Algebra.ContinuedFractions.TerminatedStable
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# AIM Iterative Elimination, Continued Fraction Link, and Euler Series Representation

Formalization of Section 3 and the first half of Section 4 of Davide Batic and Marek Nowakowski,
*The mathematical foundations of the asymptotic iteration method* (`arXiv:2303.03262`).

## Main declarations

* `aimP`, `aimQ`, `aimP_contDiffOn`, `aimQ_contDiffOn`: elimination sequences `p_n, q_n` and
  smoothness preservation.
* `aim_iterated_deriv_three_term`, `aimPhi`, `aim_phi_riccati`, `aim_phi_cf_step`,
  `aimFiniteCFWithTail`, `aim_phi_eq_finiteCFWithTail`, `aim_phi_termination_of_q_eq_zero`:
  three-term ODE, Riccati equation, continued-fraction step/expansion, and `q_N = 0` termination.
* `aimGenContFract`, `aimPartNumAux`, `aimPartDenAux`, `aimPartNum`, `aimPartDen`, `aimApprox`,
  `theorem_4_1_continuant_recurrence`: `GenContFract ℝ` realization, continuants, and Theorem 4.1.
* `aimPartNum_eq_aimS`, `aimPartDen_eq_aimLambda`, `aimApprox_eq_aimRatio`: exact `(A_n, B_n)`
  identification with `(s_n, λ_n)`.
* `aimDet`, `aimDet_succ`, `aimDet_eq_prod`, `aimApprox_sub_prev`, `aimApprox_eq_sum`,
  `aim_tendsto_series_iff_approx`, `aim_tendsto_series_iff_aimRatio`: Casoratian and Euler series.
* `aim_cf_golden_witness`, `aim_cf_termination_witness`,
  `aim_erratum_termination_phi_counterexample`: non-degenerate witnesses and erratum witness.

## Source correspondence

- `main.tex`, Section 3 (`\label{Abt3}`, lines 208–275):
  `\ref{RICREL1}`–`\ref{RICREL2}` (`aimP`, `aimQ`), `\ref{box}` (`aim_iterated_deriv_three_term`),
  `\ref{boxbox}` (`aimPhi`, `aim_phi_riccati`), `\ref{threedots}`–`\ref{CF}` (`aim_phi_cf_step`,
  `aimFiniteCFWithTail`, `aim_phi_eq_finiteCFWithTail`), termination remark
  (`aim_phi_termination_of_q_eq_zero`).
- `main.tex`, Section 4, Part 1 (lines 282–385):
  `\ref{mi}` (`aimGenContFract`, `aimApprox`, `aimPartNum_eq_aimS`, `aimPartDen_eq_aimLambda`,
  `aimApprox_eq_aimRatio`), Theorem 4.1 (`theorem_4_1_continuant_recurrence`),
  `\ref{ena}`–`\ref{tri}` (`aimDet`, `aimDet_succ`, `aimDet_eq_prod`), `\ref{stiri}`–`\ref{zve}`
  (`aimApprox_sub_prev`, `aimApprox_eq_sum`, `aim_tendsto_series_iff_approx`).

## Formalization Notes

- Section 3 (lines 269–272) claims `q_N ≡ 0` on `I` with `\ref{threedots}` forces `α = φ₀` to
  equal the depth-`(N - 1)` continued fraction. However, `\ref{box}` at `n = N` yields
  `y^{(N+2)} = p_N y^{(N+1)}`, giving `0 / 0` at step `N` whenever `y^{(N+1)} ≠ 0`;
  `aim_erratum_termination_phi_counterexample` refutes this on `(0, ∞)` (`λ₀ = 1 + 1/x`,
  `s₀ = -1/x`, `y = exp x`), while `aim_phi_termination_of_q_eq_zero` proves the terminating
  branch (`y^{(N+1)}(x₀) = 0`). Line 235 also prints a stray `y''` factor in `q_2` (absent in
  `\ref{RICREL2}`).
-/

public section

open Filter Set Topology
open scoped ContDiff ENNReal

namespace Papers.arxiv_2303_03262

/-! ### 1. Iterative Elimination Sequences, Three-Term ODE, and Continued-Fraction Step -/

private noncomputable def aimPQPair (lam₀ s₀ : ℝ → ℝ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (lam₀, s₀)
  | n + 1 =>
    let prev := aimPQPair lam₀ s₀ n
    (fun x ↦ prev.1 x + deriv prev.2 x / prev.2 x,
     fun x ↦ prev.2 x + deriv prev.1 x - prev.1 x * (deriv prev.2 x / prev.2 x))

/-- The `n`-th iterative elimination sequence `p_n` associated to `lam₀, s₀`. -/
noncomputable def aimP (lam₀ s₀ : ℝ → ℝ) (n : ℕ) : ℝ → ℝ := (aimPQPair lam₀ s₀ n).1
/-- The `n`-th iterative elimination sequence `q_n` associated to `lam₀, s₀`. -/
noncomputable def aimQ (lam₀ s₀ : ℝ → ℝ) (n : ℕ) : ℝ → ℝ := (aimPQPair lam₀ s₀ n).2

theorem aimP_def (lam₀ s₀ : ℝ → ℝ) : aimP lam₀ s₀ 0 = lam₀ ∧ ∀ n x,
    aimP lam₀ s₀ (n + 1) x = aimP lam₀ s₀ n x + deriv (aimQ lam₀ s₀ n) x / aimQ lam₀ s₀ n x :=
  by exact ⟨rfl, fun _ _ ↦ rfl⟩
theorem aimQ_def (lam₀ s₀ : ℝ → ℝ) : aimQ lam₀ s₀ 0 = s₀ ∧ ∀ n x, aimQ lam₀ s₀ (n + 1) x =
    aimQ lam₀ s₀ n x + deriv (aimP lam₀ s₀ n) x -
      aimP lam₀ s₀ n x * (deriv (aimQ lam₀ s₀ n) x / aimQ lam₀ s₀ n x) := by
  exact ⟨rfl, fun _ _ ↦ rfl⟩
@[simp] theorem aimP_zero (lam₀ s₀ : ℝ → ℝ) : aimP lam₀ s₀ 0 = lam₀ := by rfl
@[simp] theorem aimQ_zero (lam₀ s₀ : ℝ → ℝ) : aimQ lam₀ s₀ 0 = s₀ := by rfl
theorem aimP_succ (lam₀ s₀ : ℝ → ℝ) (n : ℕ) : aimP lam₀ s₀ (n + 1) =
    fun x ↦ aimP lam₀ s₀ n x + deriv (aimQ lam₀ s₀ n) x / aimQ lam₀ s₀ n x := by rfl
theorem aimQ_succ (lam₀ s₀ : ℝ → ℝ) (n : ℕ) : aimQ lam₀ s₀ (n + 1) = fun x ↦
    aimQ lam₀ s₀ n x + deriv (aimP lam₀ s₀ n) x -
      aimP lam₀ s₀ n x * (deriv (aimQ lam₀ s₀ n) x / aimQ lam₀ s₀ n x) := by rfl
@[simp, grind =] theorem aimP_succ_apply (lam₀ s₀ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    aimP lam₀ s₀ (n + 1) x = aimP lam₀ s₀ n x + deriv (aimQ lam₀ s₀ n) x / aimQ lam₀ s₀ n x := by
  rfl
@[simp, grind =] theorem aimQ_succ_apply (lam₀ s₀ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    aimQ lam₀ s₀ (n + 1) x = aimQ lam₀ s₀ n x + deriv (aimP lam₀ s₀ n) x -
      aimP lam₀ s₀ n x * (deriv (aimQ lam₀ s₀ n) x / aimQ lam₀ s₀ n x) := by rfl

private lemma aimPQ_contDiffOn_of_le {I : Set ℝ} (hI : IsOpen I) {m : ℕ∞ω} (hm : m + 1 ≤ m)
    {lam₀ s₀ : ℝ → ℝ} (hlam : ContDiffOn ℝ m lam₀ I) (hs : ContDiffOn ℝ m s₀ I) :
    ∀ n : ℕ, (∀ k < n, ∀ x ∈ I, aimQ lam₀ s₀ k x ≠ 0) →
      ContDiffOn ℝ m (aimP lam₀ s₀ n) I ∧ ContDiffOn ℝ m (aimQ lam₀ s₀ n) I
  | 0, _ => ⟨hlam, hs⟩
  | n + 1, hq => by
    obtain ⟨ihp, ihq⟩ :=
      aimPQ_contDiffOn_of_le hI hm hlam hs n fun k hk ↦ hq k (Nat.lt_succ_of_lt hk)
    have hq_div := (ihq.deriv_of_isOpen hI hm).fun_div ihq (hq n (Nat.lt_succ_self n))
    exact ⟨by simpa only [aimP_succ] using ihp.add hq_div,
      by simpa only [aimQ_succ] using (ihq.add (ihp.deriv_of_isOpen hI hm)).sub (ihp.mul hq_div)⟩

/-- Smoothness preservation (`C^∞`) for `aimP` on an open set `I`. -/
theorem aimP_contDiffOn_infty {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (n : ℕ)
    (hq : ∀ k < n, ∀ x ∈ I, aimQ lam₀ s₀ k x ≠ 0) : ContDiffOn ℝ ∞ (aimP lam₀ s₀ n) I :=
  (aimPQ_contDiffOn_of_le hI le_rfl hlam hs n hq).1
/-- Smoothness preservation (`C^∞`) for `aimQ` on an open set `I`. -/
theorem aimQ_contDiffOn_infty {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (n : ℕ)
    (hq : ∀ k < n, ∀ x ∈ I, aimQ lam₀ s₀ k x ≠ 0) : ContDiffOn ℝ ∞ (aimQ lam₀ s₀ n) I :=
  (aimPQ_contDiffOn_of_le hI le_rfl hlam hs n hq).2
/-- Smoothness preservation (`C^∞`) for `aimP` on an open set `I`. -/
theorem aimP_contDiffOn {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (n : ℕ)
    (hq : ∀ k < n, ∀ x ∈ I, aimQ lam₀ s₀ k x ≠ 0) : ContDiffOn ℝ ∞ (aimP lam₀ s₀ n) I :=
  aimP_contDiffOn_infty hI hlam hs n hq
/-- Smoothness preservation (`C^∞`) for `aimQ` on an open set `I`. -/
theorem aimQ_contDiffOn {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (n : ℕ)
    (hq : ∀ k < n, ∀ x ∈ I, aimQ lam₀ s₀ k x ≠ 0) : ContDiffOn ℝ ∞ (aimQ lam₀ s₀ n) I :=
  aimQ_contDiffOn_infty hI hlam hs n hq

private lemma contDiffOn_iteratedDeriv_infty {I : Set ℝ} (hI : IsOpen I) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ ∞ y I) : ∀ k : ℕ, ContDiffOn ℝ ∞ (iteratedDeriv k y) I
  | 0 => by simpa only [iteratedDeriv_zero] using hy
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact (contDiffOn_iteratedDeriv_infty hI hy k).deriv_of_isOpen hI le_rfl

private lemma diffAt_of_cd {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f I) {x : ℝ} (hx : x ∈ I) : DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp) x hx).differentiableAt (hI.mem_nhds hx)

private lemma aim_iterated_deriv_three_term_infty {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ y : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (hy : ContDiffOn ℝ ∞ y I)
    (hode : ∀ x ∈ I, iteratedDeriv 2 y x = lam₀ x * deriv y x + s₀ x * y x) :
    ∀ (n : ℕ), (∀ k < n, ∀ x ∈ I, aimQ lam₀ s₀ k x ≠ 0) → ∀ x ∈ I,
      iteratedDeriv (n + 2) y x =
        aimP lam₀ s₀ n x * iteratedDeriv (n + 1) y x + aimQ lam₀ s₀ n x * iteratedDeriv n y x
  | 0, _, x, hx => by
    simpa only [zero_add, aimP_zero, aimQ_zero, iteratedDeriv_one, iteratedDeriv_zero] using
      hode x hx
  | n + 1, hq, x, hx => by
    have hq_lt : ∀ k < n, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0 := fun k hk ↦ hq k (Nat.lt_succ_of_lt hk)
    have hqn := hq n (Nat.lt_succ_self n) x hx
    have ih := aim_iterated_deriv_three_term_infty hI hlam hs hy hode n hq_lt
    have hev : iteratedDeriv (n + 2) y =ᶠ[𝓝 x] fun t ↦
        aimP lam₀ s₀ n t * iteratedDeriv (n + 1) y t + aimQ lam₀ s₀ n t * iteratedDeriv n y t :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds hx) ih
    have hp_d := diffAt_of_cd hI (aimP_contDiffOn_infty hI hlam hs n hq_lt) hx
    have hq_d := diffAt_of_cd hI (aimQ_contDiffOn_infty hI hlam hs n hq_lt) hx
    have hy0_d := diffAt_of_cd hI (contDiffOn_iteratedDeriv_infty hI hy n) hx
    have hy1_d := diffAt_of_cd hI (contDiffOn_iteratedDeriv_infty hI hy (n + 1)) hx
    have hy0_eq : iteratedDeriv n y x =
        (iteratedDeriv (n + 2) y x - aimP lam₀ s₀ n x * iteratedDeriv (n + 1) y x) /
          aimQ lam₀ s₀ n x := eq_div_of_mul_eq hqn (by linarith [ih x hx])
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, iteratedDeriv_succ, hev.deriv_eq,
      deriv_fun_add (hp_d.fun_mul hy1_d) (hq_d.fun_mul hy0_d), deriv_fun_mul hp_d hy1_d,
      deriv_fun_mul hq_d hy0_d, ← iteratedDeriv_succ, ← iteratedDeriv_succ, hy0_eq]
    simp only [aimP_succ_apply, aimQ_succ_apply]; field_simp [hqn]; ring

/-- Three-term higher-order ODE obtained by iterative elimination on an open set `I`:
`y^{(n+2)} = p_n y^{(n+1)} + q_n y^{(n)}`. -/
theorem aim_iterated_deriv_three_term {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ y : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (hy : ContDiffOn ℝ ∞ y I)
    (hode : ∀ x ∈ I, iteratedDeriv 2 y x = lam₀ x * deriv y x + s₀ x * y x)
    (n : ℕ) (hq : ∀ k < n, ∀ x ∈ I, aimQ lam₀ s₀ k x ≠ 0) : ∀ x ∈ I, iteratedDeriv (n + 2) y x =
      aimP lam₀ s₀ n x * iteratedDeriv (n + 1) y x + aimQ lam₀ s₀ n x * iteratedDeriv n y x :=
  aim_iterated_deriv_three_term_infty hI hlam hs hy hode n hq

/-- Negative logarithmic derivative `φ_n(x) = - y^{(n+1)}(x) / y^{(n)}(x)`. -/
noncomputable def aimPhi (y : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  -(iteratedDeriv (n + 1) y x / iteratedDeriv n y x)
theorem aimPhi_def (y : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    aimPhi y n x = -(iteratedDeriv (n + 1) y x / iteratedDeriv n y x) := by rfl
@[simp] theorem aimPhi_zero (y : ℝ → ℝ) (x : ℝ) : aimPhi y 0 x = -(deriv y x / y x) := by
  simp [aimPhi_def]

/-- Associated Riccati equation for `φ_n` on an open set `I`: `φ_n' = φ_n^2 + p_n φ_n - q_n`. -/
theorem aim_phi_riccati {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ y : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (hy : ContDiffOn ℝ ∞ y I)
    (hode : ∀ x ∈ I, iteratedDeriv 2 y x = lam₀ x * deriv y x + s₀ x * y x)
    (n : ℕ) (hq : ∀ k < n, ∀ x ∈ I, aimQ lam₀ s₀ k x ≠ 0)
    (hy_ne : ∀ x ∈ I, iteratedDeriv n y x ≠ 0) :
    ODE.IsRiccatiSolOn (fun x ↦ -aimQ lam₀ s₀ n x) (aimP lam₀ s₀ n) 1 (aimPhi y n) I := by
  rw [ODE.isRiccatiSolOn_iff]; intro x hx
  have hyn_d := diffAt_of_cd hI (contDiffOn_iteratedDeriv_infty hI hy n) hx
  have hyn1_d := diffAt_of_cd hI (contDiffOn_iteratedDeriv_infty hI hy (n + 1)) hx
  refine ((hyn1_d.hasDerivAt.div hyn_d.hasDerivAt
    (hy_ne x hx)).neg.hasDerivWithinAt (s := I)).congr_deriv ?_
  rw [← iteratedDeriv_succ, ← iteratedDeriv_succ,
    aim_iterated_deriv_three_term hI hlam hs hy hode n hq x hx]
  simp only [Pi.one_apply, aimPhi_def]; field_simp [hy_ne x hx]; ring

/-- Single-step continued-fraction recurrence `φ_n(x) = q_n(x) / (p_n(x) + φ_{n+1}(x))`. -/
theorem aim_phi_cf_step {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ y : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (hy : ContDiffOn ℝ ∞ y I)
    (hode : ∀ t ∈ I, iteratedDeriv 2 y t = lam₀ t * deriv y t + s₀ t * y t)
    (n : ℕ) (hq_lt : ∀ k < n, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0)
    {x : ℝ} (hx : x ∈ I) (hqn : aimQ lam₀ s₀ n x ≠ 0)
    (hy0 : iteratedDeriv n y x ≠ 0) (hy1 : iteratedDeriv (n + 1) y x ≠ 0) :
    aimPhi y n x = aimQ lam₀ s₀ n x / (aimP lam₀ s₀ n x + aimPhi y (n + 1) x) := by
  have hsum : aimP lam₀ s₀ n x + aimPhi y (n + 1) x =
      -(aimQ lam₀ s₀ n x * iteratedDeriv n y x) / iteratedDeriv (n + 1) y x := by
    rw [aimPhi_def, aim_iterated_deriv_three_term hI hlam hs hy hode n hq_lt x hx]
    field_simp [hy1]; ring
  rw [hsum, aimPhi_def]; field_simp [hqn, hy0, hy1]

/-- Finite nested continued fraction `q₀ / (p₀ + q₁ / (p₁ + ... + q_n / (p_n + w)))`. -/
noncomputable def aimFiniteCFWithTail (p q : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, w => q 0 / (p 0 + w)
  | n + 1, w => aimFiniteCFWithTail p q n (q (n + 1) / (p (n + 1) + w))

theorem aimFiniteCFWithTail_def (p q : ℕ → ℝ) :
    (∀ w, aimFiniteCFWithTail p q 0 w = q 0 / (p 0 + w)) ∧
      (∀ n w, aimFiniteCFWithTail p q (n + 1) w =
        aimFiniteCFWithTail p q n (q (n + 1) / (p (n + 1) + w))) := by
  exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
@[simp] theorem aimFiniteCFWithTail_zero (p q : ℕ → ℝ) (w : ℝ) :
    aimFiniteCFWithTail p q 0 w = q 0 / (p 0 + w) := by rfl
@[simp] theorem aimFiniteCFWithTail_succ (p q : ℕ → ℝ) (n : ℕ) (w : ℝ) :
    aimFiniteCFWithTail p q (n + 1) w =
      aimFiniteCFWithTail p q n (q (n + 1) / (p (n + 1) + w)) := by rfl

/-- Top-down unfolding of `aimFiniteCFWithTail` at `(n + 1)` by shifting index sequences. -/
theorem aimFiniteCFWithTail_succ_shift (p q : ℕ → ℝ) :
    ∀ n w, aimFiniteCFWithTail p q (n + 1) w =
      q 0 / (p 0 + aimFiniteCFWithTail (fun k ↦ p (k + 1)) (fun k ↦ q (k + 1)) n w)
  | 0, _ => rfl
  | n + 1, w => by
    rw [aimFiniteCFWithTail_succ,
      aimFiniteCFWithTail_succ_shift p q n (q (n + 2) / (p (n + 2) + w)), aimFiniteCFWithTail_succ]

/-- Finite continued-fraction expansion of `φ₀` with tail `φ_{n+1}` on an open set `I`. -/
theorem aim_phi_eq_finiteCFWithTail {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ y : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (hy : ContDiffOn ℝ ∞ y I)
    (hode : ∀ t ∈ I, iteratedDeriv 2 y t = lam₀ t * deriv y t + s₀ t * y t) :
    ∀ (n : ℕ), (∀ k < n, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0) →
      ∀ {x : ℝ}, x ∈ I → aimQ lam₀ s₀ n x ≠ 0 → (∀ k ≤ n + 1, iteratedDeriv k y x ≠ 0) →
        aimPhi y 0 x = aimFiniteCFWithTail
          (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) n (aimPhi y (n + 1) x)
  | 0, _, x, hx, hq0, hy_ne => by
    rw [aimFiniteCFWithTail_zero]
    exact aim_phi_cf_step hI hlam hs hy hode 0 (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
      hx hq0 (hy_ne 0 (by omega)) (hy_ne 1 (by omega))
  | n + 1, hq_lt, x, hx, hqn1, hy_ne => by
    have ih := aim_phi_eq_finiteCFWithTail hI hlam hs hy hode n
      (fun k hk ↦ hq_lt k (Nat.lt_succ_of_lt hk)) hx (hq_lt n (Nat.lt_succ_self n) x hx)
      (fun k hk ↦ hy_ne k (by omega))
    have hstep := aim_phi_cf_step hI hlam hs hy hode (n + 1) hq_lt hx hqn1
      (hy_ne (n + 1) (by omega)) (hy_ne (n + 2) (by omega))
    rw [ih, hstep, aimFiniteCFWithTail_succ]

/-- If `q_N = 0` for `N ≥ 1`, `aimFiniteCFWithTail p q N w = aimFiniteCFWithTail p q (N - 1) 0`.
-/
theorem aimFiniteCFWithTail_termination_of_q_eq_zero {p q : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hqN : q N = 0) (w : ℝ) : aimFiniteCFWithTail p q N w = aimFiniteCFWithTail p q (N - 1) 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [aimFiniteCFWithTail_succ, Nat.add_sub_cancel, hqN, zero_div]

/-- Propagating vanishing of `y^{(N+1)}` across a connected open interval `I` when `q_N ≡ 0`. -/
theorem aim_iteratedDeriv_succ_eq_zero_of_q_eq_zero {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) {x₀ : ℝ} (hx₀ : x₀ ∈ I) {lam₀ s₀ y : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (hy : ContDiffOn ℝ ∞ y I)
    (hode : ∀ t ∈ I, iteratedDeriv 2 y t = lam₀ t * deriv y t + s₀ t * y t)
    (N : ℕ) (hq_lt : ∀ k < N, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0)
    (hqN : ∀ t ∈ I, aimQ lam₀ s₀ N t = 0) (hy0 : iteratedDeriv (N + 1) y x₀ = 0) :
    ∀ x ∈ I, iteratedDeriv (N + 1) y x = 0 := by
  let u := iteratedDeriv (N + 1) y; let E := ODE.coleHopfSol (fun _ ↦ 1) (aimP lam₀ s₀ N) x₀
  have hp_cont := (aimP_contDiffOn hI hlam hs N hq_lt).continuousOn
  have hE_d : ∀ t ∈ I, HasDerivWithinAt E (-(aimP lam₀ s₀ N t * E t)) I t := fun t ht ↦ by
    refine (ODE.hasDerivWithinAt_coleHopfSol hIc continuousOn_const
      (fun _ _ ↦ one_ne_zero) hp_cont hx₀ ht).congr_deriv ?_; simp [E]
  have hu_d : ∀ t ∈ I, HasDerivWithinAt u (aimP lam₀ s₀ N t * u t) I t := fun t ht ↦ by
    have hdiff := diffAt_of_cd hI (contDiffOn_iteratedDeriv_infty hI hy (N + 1)) ht
    have h3 := aim_iterated_deriv_three_term hI hlam hs hy hode N hq_lt t ht
    rw [hqN t ht, zero_mul, add_zero, show N + 2 = (N + 1) + 1 by ring, iteratedDeriv_succ] at h3
    exact h3 ▸ hdiff.hasDerivAt.hasDerivWithinAt
  intro x hx
  have hconst := hIc.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht ↦
    ((hu_d t ht).fun_mul (hE_d t ht)).congr_deriv (by ring)) (C := 0) (fun _ _ ↦ norm_zero.le)
    hx₀ hx
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  have hzero : u x * E x = 0 := by rw [hconst]; simp [u, hy0]
  exact (mul_eq_zero.mp hzero).resolve_right (ODE.coleHopfSol_ne_zero _ _ x₀ x)

/-- Continued-fraction termination for the terminating solution branch (`y^{(N+1)}(x₀) = 0`)
when `q_N ≡ 0` on a connected open interval `I`. -/
theorem aim_phi_termination_of_q_eq_zero {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) {lam₀ s₀ y : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) (hy : ContDiffOn ℝ ∞ y I)
    (hode : ∀ t ∈ I, iteratedDeriv 2 y t = lam₀ t * deriv y t + s₀ t * y t)
    {N : ℕ} (hN : 1 ≤ N) (hq_lt : ∀ k < N, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0)
    (hqN : ∀ t ∈ I, aimQ lam₀ s₀ N t = 0) (hy0 : iteratedDeriv (N + 1) y x₀ = 0)
    {x : ℝ} (hx : x ∈ I) (hy_ne : ∀ k ≤ N, iteratedDeriv k y x ≠ 0) :
    aimPhi y 0 x = aimFiniteCFWithTail
      (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) (N - 1) 0 := by
  have hphiN : aimPhi y N x = 0 := by
    rw [aimPhi_def, aim_iteratedDeriv_succ_eq_zero_of_q_eq_zero hI hIc hx₀ hlam hs hy hode N
      hq_lt hqN hy0 x hx, zero_div, neg_zero]
  have hexp := aim_phi_eq_finiteCFWithTail hI hlam hs hy hode (N - 1)
    (fun k hk ↦ hq_lt k (by omega)) hx (hq_lt (N - 1) (by omega) x hx)
    (fun k hk ↦ hy_ne k (by omega))
  rwa [Nat.sub_add_cancel hN, hphiN] at hexp

/-! ### 2. Continuants, Theorem 4.1, and Exact AIM–Continued-Fraction Identity -/

/-- The generalized continued fraction `K_{n=0}^∞ (q_n / p_n)` as `GenContFract ℝ`. -/
def aimGenContFract (p q : ℕ → ℝ) : GenContFract ℝ :=
  ⟨0, Stream'.Seq.ofStream fun n ↦ ⟨q n, p n⟩⟩
theorem aimGenContFract_def (p q : ℕ → ℝ) :
    aimGenContFract p q = ⟨0, Stream'.Seq.ofStream fun n ↦ ⟨q n, p n⟩⟩ := by rfl
@[simp] theorem aimGenContFract_h (p q : ℕ → ℝ) : (aimGenContFract p q).h = 0 := by rfl
@[simp] theorem aimGenContFract_s_get? (p q : ℕ → ℝ) (n : ℕ) :
    (aimGenContFract p q).s.get? n = some ⟨q n, p n⟩ := by rfl
@[simp] theorem aimGenContFract_not_terminatedAt (p q : ℕ → ℝ) (n : ℕ) :
    ¬ (aimGenContFract p q).TerminatedAt n := by
  simp [GenContFract.TerminatedAt, Stream'.Seq.TerminatedAt]
/-- Shifted partial numerator sequence `A_{-2} = 1, A_{-1} = 0, A_n = p_n A_{n-1} + q_n A_{n-2}`.
-/
def aimPartNumAux (p q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 | 1 => 0 | n + 2 => p n * aimPartNumAux p q (n + 1) + q n * aimPartNumAux p q n
/-- Shifted partial denominator sequence `B_{-2} = 0, B_{-1} = 1, B_n = p_n B_{n-1} + q_n B_{n-2}`.
-/
def aimPartDenAux (p q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0 | 1 => 1 | n + 2 => p n * aimPartDenAux p q (n + 1) + q n * aimPartDenAux p q n
/-- The `n`-th partial numerator `A_n` of `K_{k=0}^∞ (q_k / p_k)`. -/
def aimPartNum (p q : ℕ → ℝ) (n : ℕ) : ℝ := aimPartNumAux p q (n + 2)
/-- The `n`-th partial denominator `B_n` of `K_{k=0}^∞ (q_k / p_k)`. -/
def aimPartDen (p q : ℕ → ℝ) (n : ℕ) : ℝ := aimPartDenAux p q (n + 2)
/-- The `N`-th continued-fraction approximant `C_N = A_N / B_N`. -/
noncomputable def aimApprox (p q : ℕ → ℝ) (N : ℕ) : ℝ := aimPartNum p q N / aimPartDen p q N

@[simp] theorem aimPartNumAux_zero (p q : ℕ → ℝ) : aimPartNumAux p q 0 = 1 := by rfl
@[simp] theorem aimPartNumAux_one (p q : ℕ → ℝ) : aimPartNumAux p q 1 = 0 := by rfl
@[simp] theorem aimPartDenAux_zero (p q : ℕ → ℝ) : aimPartDenAux p q 0 = 0 := by rfl
@[simp] theorem aimPartDenAux_one (p q : ℕ → ℝ) : aimPartDenAux p q 1 = 1 := by rfl
theorem aimPartNumAux_succ_succ (p q : ℕ → ℝ) (n : ℕ) : aimPartNumAux p q (n + 2) =
    p n * aimPartNumAux p q (n + 1) + q n * aimPartNumAux p q n := by rfl
theorem aimPartDenAux_succ_succ (p q : ℕ → ℝ) (n : ℕ) : aimPartDenAux p q (n + 2) =
    p n * aimPartDenAux p q (n + 1) + q n * aimPartDenAux p q n := by rfl
theorem aimPartNum_def (p q : ℕ → ℝ) (n : ℕ) :
    aimPartNum p q n = aimPartNumAux p q (n + 2) := by rfl
theorem aimPartDen_def (p q : ℕ → ℝ) (n : ℕ) :
    aimPartDen p q n = aimPartDenAux p q (n + 2) := by rfl
theorem aimApprox_def (p q : ℕ → ℝ) (N : ℕ) :
    aimApprox p q N = aimPartNum p q N / aimPartDen p q N := by rfl
@[simp] theorem aimPartNum_zero (p q : ℕ → ℝ) : aimPartNum p q 0 = q 0 := by
  simp [aimPartNum_def, aimPartNumAux_succ_succ]
@[simp] theorem aimPartDen_zero (p q : ℕ → ℝ) : aimPartDen p q 0 = p 0 := by
  simp [aimPartDen_def, aimPartDenAux_succ_succ]
@[simp] theorem aimApprox_zero (p q : ℕ → ℝ) : aimApprox p q 0 = q 0 / p 0 := by
  simp [aimApprox_def]
theorem aimPartNum_one (p q : ℕ → ℝ) : aimPartNum p q 1 = p 1 * q 0 := by
  simp [aimPartNum_def, aimPartNumAux_succ_succ]
theorem aimPartDen_one (p q : ℕ → ℝ) : aimPartDen p q 1 = p 0 * p 1 + q 1 := by
  simp [aimPartDen_def, aimPartDenAux_succ_succ, mul_comm]
theorem aimApprox_one (p q : ℕ → ℝ) : aimApprox p q 1 = (p 1 * q 0) / (p 0 * p 1 + q 1) := by
  rw [aimApprox_def, aimPartNum_one, aimPartDen_one]
theorem aimPartNum_succ_succ (p q : ℕ → ℝ) (n : ℕ) : aimPartNum p q (n + 2) =
    p (n + 2) * aimPartNum p q (n + 1) + q (n + 2) * aimPartNum p q n := by rfl
theorem aimPartDen_succ_succ (p q : ℕ → ℝ) (n : ℕ) : aimPartDen p q (n + 2) =
    p (n + 2) * aimPartDen p q (n + 1) + q (n + 2) * aimPartDen p q n := by rfl

/-- Correspondence between Mathlib's `contsAux` on `aimGenContFract p q` and `(aimPartNumAux,
aimPartDenAux)`. -/
theorem aimGenContFract_contsAux (p q : ℕ → ℝ) :
    ∀ k : ℕ, (aimGenContFract p q).contsAux k = ⟨aimPartNumAux p q k, aimPartDenAux p q k⟩
  | 0 => by rfl
  | 1 => by rfl
  | k + 2 => by
    rw [GenContFract.contsAux_recurrence (aimGenContFract_s_get? p q k)
      (aimGenContFract_contsAux p q k) (aimGenContFract_contsAux p q (k + 1))]; rfl

private lemma aimPartNumAux_shift (p q : ℕ → ℝ) :
    ∀ m : ℕ, aimPartNumAux p q (m + 2) =
      q 0 * aimPartDenAux (fun k ↦ p (k + 1)) (fun k ↦ q (k + 1)) (m + 1)
  | 0 => by simp [aimPartNumAux_succ_succ]
  | 1 => by simp [aimPartNumAux_succ_succ, aimPartDenAux_succ_succ]; ring
  | m + 2 => by
    rw [aimPartNumAux_succ_succ, aimPartNumAux_shift p q (m + 1), aimPartNumAux_shift p q m]
    conv_rhs => rw [aimPartDenAux_succ_succ]
    ring

private lemma aimPartDenAux_shift (p q : ℕ → ℝ) :
    ∀ m : ℕ, aimPartDenAux p q (m + 2) =
      p 0 * aimPartDenAux (fun k ↦ p (k + 1)) (fun k ↦ q (k + 1)) (m + 1) +
        aimPartNumAux (fun k ↦ p (k + 1)) (fun k ↦ q (k + 1)) (m + 1)
  | 0 => by simp [aimPartDenAux_succ_succ]
  | 1 => by simp [aimPartDenAux_succ_succ, aimPartNumAux_succ_succ]; ring
  | m + 2 => by
    rw [aimPartDenAux_succ_succ, aimPartDenAux_shift p q (m + 1), aimPartDenAux_shift p q m]
    conv_rhs => rw [aimPartDenAux_succ_succ, aimPartNumAux_succ_succ]
    ring

/-- Equivalence between `aimApprox p q N` and `aimFiniteCFWithTail p q N 0` whenever all shifted
intermediate denominators are nonzero. -/
theorem aimApprox_eq_finiteCFWithTail (p q : ℕ → ℝ) :
    ∀ N : ℕ, (∀ j, 1 ≤ j → j ≤ N →
        aimPartDen (fun k ↦ p (j + k)) (fun k ↦ q (j + k)) (N - j) ≠ 0) →
      aimApprox p q N = aimFiniteCFWithTail p q N 0
  | 0, _ => by simp
  | N + 1, hden => by
    let p' : ℕ → ℝ := fun k ↦ p (k + 1); let q' : ℕ → ℝ := fun k ↦ q (k + 1)
    have hp'_den : aimPartDen p' q' N ≠ 0 := by
      simpa [p', q', add_comm] using hden 1 (le_refl 1) (Nat.le_add_left 1 N)
    have hden' : ∀ j, 1 ≤ j → j ≤ N →
        aimPartDen (fun k ↦ p' (j + k)) (fun k ↦ q' (j + k)) (N - j) ≠ 0 := fun j hj1 hjN ↦ by
      rw [show (fun k ↦ p' (j + k)) = fun k ↦ p (j + 1 + k) from funext fun k ↦ by
          dsimp only [p']; ring_nf,
        show (fun k ↦ q' (j + k)) = fun k ↦ q (j + 1 + k) from funext fun k ↦ by
          dsimp only [q']; ring_nf,
        show N - j = N + 1 - (j + 1) by omega]
      exact hden (j + 1) (by omega) (by omega)
    have ih := aimApprox_eq_finiteCFWithTail p' q' N hden'
    have hnum : aimPartNum p q (N + 1) = q 0 * aimPartDen p' q' N :=
      aimPartNumAux_shift p q (N + 1)
    have hden_eq : aimPartDen p q (N + 1) = p 0 * aimPartDen p' q' N + aimPartNum p' q' N :=
      aimPartDenAux_shift p q (N + 1)
    rw [aimApprox_def, hnum, hden_eq, aimFiniteCFWithTail_succ_shift, ← ih, aimApprox_def]
    field_simp [hp'_den]

private lemma aimPartDen_pos_of_pos {p q : ℕ → ℝ} :
    ∀ n : ℕ, (∀ k ≤ n, 0 < p k ∧ 0 ≤ q k) → 0 < aimPartDen p q n
  | 0, hpq => by simpa using (hpq 0 (le_refl 0)).1
  | 1, hpq => by
    rw [aimPartDen_one]
    nlinarith [(hpq 0 (by omega)).1, (hpq 1 (by omega)).1, (hpq 1 (by omega)).2]
  | n + 2, hpq => by
    rw [aimPartDen_succ_succ]
    have hb1 := aimPartDen_pos_of_pos (n + 1) (fun k hk ↦ hpq k (by omega))
    have hb0 := aimPartDen_pos_of_pos n (fun k hk ↦ hpq k (by omega))
    nlinarith [(hpq (n + 2) (le_refl _)).1, (hpq (n + 2) (le_refl _)).2]

/-- Under `0 < p_k` and `0 ≤ q_k` for `k ≤ N`, `aimApprox p q N = aimFiniteCFWithTail p q N 0`. -/
theorem aimApprox_eq_finiteCFWithTail_of_pos {p q : ℕ → ℝ} {N : ℕ}
    (hpq : ∀ k ≤ N, 0 < p k ∧ 0 ≤ q k) : aimApprox p q N = aimFiniteCFWithTail p q N 0 :=
  aimApprox_eq_finiteCFWithTail p q N fun j _ _ ↦
    (aimPartDen_pos_of_pos (N - j) fun k hk ↦ hpq (j + k) (by omega)).ne'

/-- Direct fraction evaluation `(aimGenContFract p q).convs' (N + 1)` coincides unconditionally
with `aimFiniteCFWithTail p q N 0`. -/
theorem aimGenContFract_convs'_eq_finiteCFWithTail (p q : ℕ → ℝ) :
    ∀ N : ℕ, (aimGenContFract p q).convs' (N + 1) = aimFiniteCFWithTail p q N 0
  | 0 => by
    have hhead : (aimGenContFract p q).s.head = some ⟨q 0, p 0⟩ := by rfl
    rw [GenContFract.convs', aimGenContFract_h, zero_add, GenContFract.convs'Aux, hhead]; simp
  | N + 1 => by
    have ih := aimGenContFract_convs'_eq_finiteCFWithTail (fun k ↦ p (k + 1)) (fun k ↦ q (k + 1)) N
    have hhead : (aimGenContFract p q).s.head = some ⟨q 0, p 0⟩ := by rfl
    have htail : (aimGenContFract p q).s.tail =
        (aimGenContFract (fun k ↦ p (k + 1)) (fun k ↦ q (k + 1))).s :=
      Stream'.Seq.ext fun k ↦ by simp [Stream'.Seq.get?_tail]
    rw [GenContFract.convs', aimGenContFract_h, zero_add, GenContFract.convs'Aux, hhead, htail,
      show GenContFract.convs'Aux
        (aimGenContFract (fun k ↦ p (k + 1)) (fun k ↦ q (k + 1))).s (N + 1) =
        aimFiniteCFWithTail (fun k ↦ p (k + 1)) (fun k ↦ q (k + 1)) N 0 by
          simpa [GenContFract.convs'] using ih,
      aimFiniteCFWithTail_succ_shift]

/-- Continuant recurrence theorem: `aimPartNumAux` and `aimPartDenAux` satisfy the three-term
recurrences with `A_{-2} = 1, A_{-1} = 0, B_{-2} = 0, B_{-1} = 1`, match Mathlib's `nums`, `dens`,
and `convs` on `aimGenContFract p q`, and agree with `aimFiniteCFWithTail p q N 0` whenever the
shifted intermediate denominators are nonzero. -/
theorem theorem_4_1_continuant_recurrence (p q : ℕ → ℝ) :
    (aimPartNumAux p q 0 = 1 ∧ aimPartNumAux p q 1 = 0 ∧
      aimPartDenAux p q 0 = 0 ∧ aimPartDenAux p q 1 = 1) ∧
    (∀ n : ℕ, aimPartNumAux p q (n + 2) =
      p n * aimPartNumAux p q (n + 1) + q n * aimPartNumAux p q n) ∧
    (∀ n : ℕ, aimPartDenAux p q (n + 2) =
      p n * aimPartDenAux p q (n + 1) + q n * aimPartDenAux p q n) ∧
    (∀ n : ℕ, aimPartNum p q n = (aimGenContFract p q).nums (n + 1)) ∧
    (∀ n : ℕ, aimPartDen p q n = (aimGenContFract p q).dens (n + 1)) ∧
    (∀ N : ℕ, aimApprox p q N = (aimGenContFract p q).convs (N + 1)) ∧
    (∀ N : ℕ, (∀ j, 1 ≤ j → j ≤ N →
        aimPartDen (fun k ↦ p (j + k)) (fun k ↦ q (j + k)) (N - j) ≠ 0) →
      aimApprox p q N = aimFiniteCFWithTail p q N 0) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, ?_,
    aimApprox_eq_finiteCFWithTail p q⟩
  · intro n; rw [GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux,
      aimGenContFract_contsAux, aimPartNum_def]
  · intro n; rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux,
      aimGenContFract_contsAux, aimPartDen_def]
  · intro N
    rw [GenContFract.conv_eq_conts_a_div_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux,
      aimGenContFract_contsAux, aimApprox_def, aimPartNum_def, aimPartDen_def]

private noncomputable def aimUStep (lam₀ s₀ : ℝ → ℝ) : ℕ → ℝ → ℝ × ℝ
  | 0, _ => (0, 1) | 1, _ => (1, 0) | m + 2, t => (aimLambda lam₀ s₀ m t, aimS lam₀ s₀ m t)

private lemma aimUStep_cd {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) :
    ∀ k : ℕ, ContDiffOn ℝ ∞ (fun t ↦ (aimUStep lam₀ s₀ k t).1) I ∧
      ContDiffOn ℝ ∞ (fun t ↦ (aimUStep lam₀ s₀ k t).2) I
  | 0 => ⟨contDiffOn_const, contDiffOn_const⟩
  | 1 => ⟨contDiffOn_const, contDiffOn_const⟩
  | m + 2 => ⟨aimLambda_contDiffOn_infty hI hlam hs m, aimS_contDiffOn_infty hI hlam hs m⟩

private lemma aimUStep_deriv (lam₀ s₀ : ℝ → ℝ) (x : ℝ) :
    ∀ k : ℕ, deriv (fun t ↦ (aimUStep lam₀ s₀ k t).1) x + lam₀ x * (aimUStep lam₀ s₀ k x).1 +
        (aimUStep lam₀ s₀ k x).2 = (aimUStep lam₀ s₀ (k + 1) x).1 ∧
      deriv (fun t ↦ (aimUStep lam₀ s₀ k t).2) x + s₀ x * (aimUStep lam₀ s₀ k x).1 =
        (aimUStep lam₀ s₀ (k + 1) x).2
  | 0 => by simp [aimUStep]
  | 1 => by simp [aimUStep]
  | m + 2 => by simp [aimUStep, aimLambda_succ_apply, aimS_succ_apply]

private lemma aimLambda_S_aux_recurrence {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) :
    ∀ (n : ℕ), (∀ k < n, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0) → ∀ x ∈ I,
      (aimUStep lam₀ s₀ (n + 2) x).1 = aimP lam₀ s₀ n x * (aimUStep lam₀ s₀ (n + 1) x).1 +
        aimQ lam₀ s₀ n x * (aimUStep lam₀ s₀ n x).1 ∧
      (aimUStep lam₀ s₀ (n + 2) x).2 = aimP lam₀ s₀ n x * (aimUStep lam₀ s₀ (n + 1) x).2 +
        aimQ lam₀ s₀ n x * (aimUStep lam₀ s₀ n x).2
  | 0, _, x, _ => by simp [aimUStep, aimP_zero, aimQ_zero]
  | n + 1, hq, x, hx => by
    have hq_lt : ∀ k < n, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0 := fun k hk ↦ hq k (Nat.lt_succ_of_lt hk)
    have hqn := hq n (Nat.lt_succ_self n) x hx
    have ih := aimLambda_S_aux_recurrence hI hlam hs n hq_lt
    have hU1_c := aimUStep_cd hI hlam hs (n + 1); have hU0_c := aimUStep_cd hI hlam hs n
    have hp_d := diffAt_of_cd hI (aimP_contDiffOn_infty hI hlam hs n hq_lt) hx
    have hq_d := diffAt_of_cd hI (aimQ_contDiffOn_infty hI hlam hs n hq_lt) hx
    have hD2 := aimUStep_deriv lam₀ s₀ x (n + 2)
    have hD1 := aimUStep_deriv lam₀ s₀ x (n + 1); have hD0 := aimUStep_deriv lam₀ s₀ x n
    refine ⟨?_, ?_⟩
    · have h1_d := diffAt_of_cd hI hU1_c.1 hx; have h0_d := diffAt_of_cd hI hU0_c.1 hx
      have hev := Filter.eventuallyEq_of_mem (hI.mem_nhds hx) fun t ht ↦ (ih t ht).1
      have hU0_eq : (aimUStep lam₀ s₀ n x).1 = ((aimUStep lam₀ s₀ (n + 2) x).1 -
          aimP lam₀ s₀ n x * (aimUStep lam₀ s₀ (n + 1) x).1) / aimQ lam₀ s₀ n x :=
        eq_div_of_mul_eq hqn (by linarith [(ih x hx).1])
      rw [← hD2.1, hev.deriv_eq, deriv_fun_add (hp_d.fun_mul h1_d) (hq_d.fun_mul h0_d),
        deriv_fun_mul hp_d h1_d, deriv_fun_mul hq_d h0_d,
        show deriv (fun t ↦ (aimUStep lam₀ s₀ (n + 1) t).1) x = (aimUStep lam₀ s₀ (n + 2) x).1 -
          lam₀ x * (aimUStep lam₀ s₀ (n + 1) x).1 - (aimUStep lam₀ s₀ (n + 1) x).2 by
          linarith [hD1.1],
        show deriv (fun t ↦ (aimUStep lam₀ s₀ n t).1) x = (aimUStep lam₀ s₀ (n + 1) x).1 -
          lam₀ x * (aimUStep lam₀ s₀ n x).1 - (aimUStep lam₀ s₀ n x).2 by linarith [hD0.1],
        (ih x hx).1, (ih x hx).2, hU0_eq]
      simp only [aimP_succ_apply, aimQ_succ_apply]; field_simp [hqn]; ring
    · have h1_d := diffAt_of_cd hI hU1_c.2 hx; have h0_d := diffAt_of_cd hI hU0_c.2 hx
      have hev := Filter.eventuallyEq_of_mem (hI.mem_nhds hx) fun t ht ↦ (ih t ht).2
      have hU0_eq : (aimUStep lam₀ s₀ n x).2 = ((aimUStep lam₀ s₀ (n + 2) x).2 -
          aimP lam₀ s₀ n x * (aimUStep lam₀ s₀ (n + 1) x).2) / aimQ lam₀ s₀ n x :=
        eq_div_of_mul_eq hqn (by linarith [(ih x hx).2])
      rw [← hD2.2, hev.deriv_eq, deriv_fun_add (hp_d.fun_mul h1_d) (hq_d.fun_mul h0_d),
        deriv_fun_mul hp_d h1_d, deriv_fun_mul hq_d h0_d,
        show deriv (fun t ↦ (aimUStep lam₀ s₀ (n + 1) t).2) x = (aimUStep lam₀ s₀ (n + 2) x).2 -
          s₀ x * (aimUStep lam₀ s₀ (n + 1) x).1 by linarith [hD1.2],
        show deriv (fun t ↦ (aimUStep lam₀ s₀ n t).2) x = (aimUStep lam₀ s₀ (n + 1) x).2 -
          s₀ x * (aimUStep lam₀ s₀ n x).1 by linarith [hD0.2], (ih x hx).1, hU0_eq]
      simp only [aimP_succ_apply, aimQ_succ_apply]; field_simp [hqn]; ring

private lemma aimPartAux_eq_aimUStep_infty {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I) :
    ∀ k : ℕ, (∀ j < k - 2, ∀ t ∈ I, aimQ lam₀ s₀ j t ≠ 0) → ∀ x ∈ I,
      aimPartDenAux (fun m ↦ aimP lam₀ s₀ m x) (fun m ↦ aimQ lam₀ s₀ m x) k =
        (aimUStep lam₀ s₀ k x).1 ∧
      aimPartNumAux (fun m ↦ aimP lam₀ s₀ m x) (fun m ↦ aimQ lam₀ s₀ m x) k =
        (aimUStep lam₀ s₀ k x).2
  | 0, _, _, _ => ⟨rfl, rfl⟩ | 1, _, _, _ => ⟨rfl, rfl⟩
  | k + 2, hq, x, hx => by
    have ih1 := aimPartAux_eq_aimUStep_infty hI hlam hs (k + 1) (fun j hj ↦ hq j (by omega)) x hx
    have ih0 := aimPartAux_eq_aimUStep_infty hI hlam hs k (fun j hj ↦ hq j (by omega)) x hx
    have hrec := aimLambda_S_aux_recurrence hI hlam hs k (fun j hj ↦ hq j (by omega)) x hx
    rw [aimPartDenAux_succ_succ, aimPartNumAux_succ_succ, ih1.1, ih1.2, ih0.1, ih0.2]
    exact ⟨hrec.1.symm, hrec.2.symm⟩

/-- Exact identification `A_n = s_n` on an open set `I`. -/
theorem aimPartNum_eq_aimS {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (n : ℕ) (hq : ∀ k < n, ∀ x ∈ I, aimQ lam₀ s₀ k x ≠ 0) {x : ℝ} (hx : x ∈ I) :
    aimPartNum (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) n = aimS lam₀ s₀ n x :=
  (aimPartAux_eq_aimUStep_infty hI hlam hs (n + 2) (fun j hj ↦ hq j (by omega)) x hx).2
/-- Exact identification `B_n = λ_n` on an open set `I`. -/
theorem aimPartDen_eq_aimLambda {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (n : ℕ) (hq : ∀ k < n, ∀ x ∈ I, aimQ lam₀ s₀ k x ≠ 0) {x : ℝ} (hx : x ∈ I) :
    aimPartDen (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) n = aimLambda lam₀ s₀ n x :=
  (aimPartAux_eq_aimUStep_infty hI hlam hs (n + 2) (fun j hj ↦ hq j (by omega)) x hx).1
/-- Exact identification `C_n = s_n / λ_n` on an open set `I`. -/
theorem aimApprox_eq_aimRatio {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (n : ℕ) (hq : ∀ k < n, ∀ x ∈ I, aimQ lam₀ s₀ k x ≠ 0) {x : ℝ} (hx : x ∈ I) :
    aimApprox (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) n =
      aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x := by
  rw [aimApprox_def, aimPartNum_eq_aimS hI hlam hs n hq hx,
    aimPartDen_eq_aimLambda hI hlam hs n hq hx]
/-- Approximant termination under `q_N = 0` (for `N ≥ 1` and `p_N ≠ 0`): `C_N = C_{N-1}`. -/
theorem aimApprox_termination_of_q_eq_zero {p q : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hqN : q N = 0) (hpN : p N ≠ 0) : aimApprox p q N = aimApprox p q (N - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN; rw [Nat.add_sub_cancel]
  cases m with
  | zero =>
    rw [aimApprox_one, aimApprox_zero, zero_add] at *
    rw [hqN, add_zero, mul_comm (p 0) (p 1), mul_div_mul_left _ _ hpN]
  | succ k =>
    rw [aimApprox_def, aimPartNum_succ_succ, aimPartDen_succ_succ, hqN, zero_mul, add_zero,
      zero_mul, add_zero, mul_div_mul_left _ _ hpN, ← aimApprox_def]
/-- AIM ratio termination `s_N / λ_N = s_{N-1} / λ_{N-1}` when `q_N(x) = 0` and `p_N(x) ≠ 0`. -/
theorem aimS_div_aimLambda_termination_of_q_eq_zero {I : Set ℝ} (hI : IsOpen I)
    {lam₀ s₀ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    {N : ℕ} (hN : 1 ≤ N) (hq_lt : ∀ k < N, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0)
    {x : ℝ} (hx : x ∈ I) (hqN : aimQ lam₀ s₀ N x = 0) (hpN : aimP lam₀ s₀ N x ≠ 0) :
    aimS lam₀ s₀ N x / aimLambda lam₀ s₀ N x =
      aimS lam₀ s₀ (N - 1) x / aimLambda lam₀ s₀ (N - 1) x := by
  rw [← aimApprox_eq_aimRatio hI hlam hs N hq_lt hx,
    ← aimApprox_eq_aimRatio hI hlam hs (N - 1) (fun k hk ↦ hq_lt k (by omega)) hx]
  exact aimApprox_termination_of_q_eq_zero hN hqN hpN

/-! ### 3. Casoratian Determinant and Euler Series Representation -/

/-- Shifted Casoratian determinant `v_{k-1} = A_{k-1} B_{k-2} - A_{k-2} B_{k-1}`. -/
def aimDetAux (p q : ℕ → ℝ) (k : ℕ) : ℝ :=
  aimPartNumAux p q (k + 1) * aimPartDenAux p q k -
    aimPartNumAux p q k * aimPartDenAux p q (k + 1)
/-- Casoratian determinant `v_n = A_n B_{n-1} - A_{n-1} B_n`. -/
def aimDet (p q : ℕ → ℝ) (n : ℕ) : ℝ := aimDetAux p q (n + 1)
theorem aimDet_def (p q : ℕ → ℝ) (n : ℕ) : aimDet p q n =
    aimPartNum p q n * aimPartDenAux p q (n + 1) -
      aimPartNumAux p q (n + 1) * aimPartDen p q n := by rfl
@[simp] theorem aimDetAux_zero (p q : ℕ → ℝ) : aimDetAux p q 0 = -1 := by simp [aimDetAux]
theorem aimDetAux_succ (p q : ℕ → ℝ) (n : ℕ) : aimDetAux p q (n + 1) = aimDet p q n := by rfl
@[simp] theorem aimDet_zero (p q : ℕ → ℝ) : aimDet p q 0 = q 0 := by
  simp [aimDet, aimDetAux, aimPartNumAux_succ_succ, aimPartDenAux_succ_succ]
/-- One-step Casoratian recurrence `v_{n+1} = -q_{n+1} * v_n`. -/
theorem aimDet_succ (p q : ℕ → ℝ) (n : ℕ) : aimDet p q (n + 1) = -q (n + 1) * aimDet p q n := by
  simp only [aimDet, aimDetAux, aimPartNumAux_succ_succ, aimPartDenAux_succ_succ]; ring
/-- Closed-form product formula `v_n = (-1)^n * ∏ j ∈ Finset.range (n + 1), q j`. -/
theorem aimDet_eq_prod (p q : ℕ → ℝ) :
    ∀ n : ℕ, aimDet p q n = (-1) ^ n * ∏ j ∈ Finset.range (n + 1), q j
  | 0 => by simp
  | n + 1 => by
    rw [aimDet_succ, aimDet_eq_prod p q n]; conv_rhs => rw [Finset.prod_range_succ, pow_succ]
    ring
/-- Link between `aimDet` and Mathlib's `GenContFract` determinant formula. -/
theorem aimDet_eq_neg_gcf_determinant (p q : ℕ → ℝ) (n : ℕ) :
    aimDet p q n = -((aimGenContFract p q).nums n * (aimGenContFract p q).dens (n + 1) -
      (aimGenContFract p q).dens n * (aimGenContFract p q).nums (n + 1)) := by
  rw [GenContFract.num_eq_conts_a, GenContFract.num_eq_conts_a, GenContFract.den_eq_conts_b,
    GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux,
    GenContFract.nth_cont_eq_succ_nth_contAux, aimGenContFract_contsAux, aimGenContFract_contsAux]
  simp only [aimDet, aimDetAux]; ring
/-- Difference between consecutive shifted approximants (including `n = 0`). -/
theorem aimApproxAux_sub_prev (p q : ℕ → ℝ) (n : ℕ)
    (hB0 : aimPartDenAux p q (n + 1) ≠ 0) (hB1 : aimPartDen p q n ≠ 0) :
    aimPartNum p q n / aimPartDen p q n -
        aimPartNumAux p q (n + 1) / aimPartDenAux p q (n + 1) =
      ((-1) ^ n * ∏ j ∈ Finset.range (n + 1), q j) /
        (aimPartDen p q n * aimPartDenAux p q (n + 1)) := by
  rw [← aimDet_eq_prod p q n, aimDet_def, div_sub_div _ _ hB1 hB0]; ring
/-- Difference between consecutive continued-fraction approximants `C_{n+1} - C_n`. -/
theorem aimApprox_sub_prev (p q : ℕ → ℝ) (n : ℕ)
    (hBn : aimPartDen p q n ≠ 0) (hBn1 : aimPartDen p q (n + 1) ≠ 0) :
    aimApprox p q (n + 1) - aimApprox p q n =
      ((-1) ^ (n + 1) * ∏ j ∈ Finset.range (n + 2), q j) /
        (aimPartDen p q (n + 1) * aimPartDen p q n) := by
  simpa only [aimApprox_def, aimPartNum_def, aimPartDen_def] using
    aimApproxAux_sub_prev p q (n + 1) hBn hBn1
/-- Euler finite-sum representation of `C_N`. -/
theorem aimApprox_eq_sum (p q : ℕ → ℝ) :
    ∀ N : ℕ, (∀ k ≤ N, aimPartDen p q k ≠ 0) → aimApprox p q N =
      ∑ k ∈ Finset.range (N + 1), ((-1) ^ k * ∏ j ∈ Finset.range (k + 1), q j) /
        (aimPartDen p q k * aimPartDenAux p q (k + 1))
  | 0, _ => by simp [aimApprox_zero]
  | N + 1, hB => by
    have ih := aimApprox_eq_sum p q N (fun k hk ↦ hB k (by omega))
    have hdiff := aimApprox_sub_prev p q N (hB N (by omega)) (hB (N + 1) (le_refl _))
    rw [Finset.sum_range_succ, ← ih,
      show aimApprox p q (N + 1) = aimApprox p q N + (aimApprox p q (N + 1) - aimApprox p q N)
        by ring, hdiff]; rfl
/-- Comparison confirming `aimApprox_eq_sum` matches Mathlib's
`GenContFract.convs_eq_sum_of_forall_le` on `aimGenContFract p q`. -/
theorem aimApprox_eq_sum_of_euler (p q : ℕ → ℝ) (N : ℕ) (hB : ∀ k ≤ N, aimPartDen p q k ≠ 0) :
    aimApprox p q N = ∑ i ∈ Finset.range (N + 1),
      -(∏ j ∈ Finset.range (i + 1), -((aimGenContFract p q).partNums.get? j).getD 0) /
        ((aimGenContFract p q).dens i * (aimGenContFract p q).dens (i + 1)) := by
  have hB' : ∀ m ≤ N + 1, (aimGenContFract p q).dens m ≠ 0 := fun m hm ↦ by
    cases m with
    | zero => simp
    | succ k => rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux,
        aimGenContFract_contsAux]; exact hB k (by omega)
  rw [(theorem_4_1_continuant_recurrence p q).2.2.2.2.2.1 N,
    GenContFract.convs_eq_sum_of_forall_le hB', aimGenContFract_h, zero_add]
/-- Pointwise convergence of Euler series partial sums is equivalent to convergence of `C_N`. -/
theorem aim_tendsto_series_iff_approx (p q : ℕ → ℝ) (L : ℝ) (hB : ∀ k : ℕ, aimPartDen p q k ≠ 0) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ((-1) ^ k * ∏ j ∈ Finset.range (k + 1), q j) /
        (aimPartDen p q k * aimPartDenAux p q (k + 1))) atTop (𝓝 L) ↔
      Tendsto (fun N ↦ aimApprox p q N) atTop (𝓝 L) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  exact tendsto_congr fun N ↦ (aimApprox_eq_sum p q N (fun k _ ↦ hB k)).symm
/-- Unconditional summability of the Euler series terms implies convergence of `aimApprox`. -/
theorem aim_tendsto_approx_of_hasSum (p q : ℕ → ℝ) (L : ℝ) (hB : ∀ k : ℕ, aimPartDen p q k ≠ 0)
    (hsum : HasSum (fun k ↦ ((-1) ^ k * ∏ j ∈ Finset.range (k + 1), q j) /
      (aimPartDen p q k * aimPartDenAux p q (k + 1))) L) :
    Tendsto (fun N ↦ aimApprox p q N) atTop (𝓝 L) :=
  (aim_tendsto_series_iff_approx p q L hB).mp hsum.tendsto_sum_nat
/-- Exact Euler series equivalence for `(s_n / λ_n)` on an open set `I`. -/
theorem aim_tendsto_series_iff_aimRatio {I : Set ℝ} (hI : IsOpen I) {lam₀ s₀ : ℝ → ℝ}
    (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hq : ∀ k : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0)
    {x : ℝ} (hx : x ∈ I) (hlam_ne : ∀ k : ℕ, aimLambda lam₀ s₀ k x ≠ 0) (L : ℝ) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
        ((-1) ^ k * ∏ j ∈ Finset.range (k + 1), aimQ lam₀ s₀ j x) /
          (aimLambda lam₀ s₀ k x * (if k = 0 then 1 else aimLambda lam₀ s₀ (k - 1) x)))
        atTop (𝓝 L) ↔
      Tendsto (fun N ↦ aimS lam₀ s₀ N x / aimLambda lam₀ s₀ N x) atTop (𝓝 L) := by
  let p := fun k ↦ aimP lam₀ s₀ k x; let q := fun k ↦ aimQ lam₀ s₀ k x
  have hB : ∀ k : ℕ, aimPartDen p q k ≠ 0 := fun k ↦ by
    rw [aimPartDen_eq_aimLambda hI hlam hs k (fun j _ ↦ hq j) hx]; exact hlam_ne k
  have heq_series : (fun n ↦ ∑ k ∈ Finset.range n,
      ((-1) ^ k * ∏ j ∈ Finset.range (k + 1), aimQ lam₀ s₀ j x) /
        (aimLambda lam₀ s₀ k x * (if k = 0 then 1 else aimLambda lam₀ s₀ (k - 1) x))) =
      fun n ↦ ∑ k ∈ Finset.range n, ((-1) ^ k * ∏ j ∈ Finset.range (k + 1), q j) /
        (aimPartDen p q k * aimPartDenAux p q (k + 1)) := by
    ext n; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [aimPartDen_eq_aimLambda hI hlam hs k (fun j _ ↦ hq j) hx]
    cases k with
    | zero => simp [p, q]
    | succ m =>
      have hm := aimPartDen_eq_aimLambda hI hlam hs m (fun j _ ↦ hq j) hx
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      simp only [p, q, aimPartDen_def] at hm ⊢; rw [hm]
  rw [heq_series, show (fun N ↦ aimS lam₀ s₀ N x / aimLambda lam₀ s₀ N x) = fun N ↦ aimApprox p q N
    from funext fun N ↦ (aimApprox_eq_aimRatio hI hlam hs N (fun j _ ↦ hq j) hx).symm]
  exact aim_tendsto_series_iff_approx p q L hB

/-! ### 4. Non-Degenerate Witnesses and Source Discrepancies Verification -/

private lemma hasDerivAt_const_div_pow_cf (k : ℕ) (c x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ c / t ^ k) (-(k : ℝ) * c / x ^ (k + 1)) x := by
  cases k with
  | zero => simpa using hasDerivAt_const x c
  | succ k =>
    refine ((hasDerivAt_const x c).div (hasDerivAt_pow (k + 1) x)
      (pow_ne_zero (k + 1) hx)).congr_deriv ?_
    rw [zero_mul, zero_sub, ← pow_mul, show (k + 1) * 2 = k + (k + 2) by omega]
    field_simp [hx]; simp [pow_add]; ring

private lemma iteratedDeriv_exp_mul_cf (r : ℝ) :
    ∀ n : ℕ, iteratedDeriv n (fun t ↦ Real.exp (r * t)) = fun t ↦ r ^ n * Real.exp (r * t)
  | 0 => by ext t; simp
  | n + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_exp_mul_cf r n]; ext t
    have he := (Real.hasDerivAt_exp (r * t)).comp t ((hasDerivAt_id t).const_mul r)
    exact ((he.const_mul (r ^ n)).congr_deriv (by simp [pow_succ']; ring)).deriv

/-- Non-terminating domain-authentic witness (`λ₀ = 1, s₀ = 1`, golden-ratio exponential solution
`y(x) = exp (φ x)` on `ℝ`). -/
theorem aim_cf_golden_witness :
    let lam₀ : ℝ → ℝ := fun _ ↦ 1; let s₀ : ℝ → ℝ := fun _ ↦ 1
    let r : ℝ := (1 + Real.sqrt 5) / 2; let y : ℝ → ℝ := fun x ↦ Real.exp (r * x)
    (∀ n, aimP lam₀ s₀ n = fun _ ↦ 1) ∧ (∀ n, aimQ lam₀ s₀ n = fun _ ↦ 1) ∧
      (∀ x : ℝ, iteratedDeriv 2 y x = lam₀ x * deriv y x + s₀ x * y x) ∧
      (∀ n, ODE.IsRiccatiSolOn (fun x ↦ -aimQ lam₀ s₀ n x) (aimP lam₀ s₀ n) 1
        (aimPhi y n) Set.univ) ∧
      (∀ n x, aimPhi y n x = aimQ lam₀ s₀ n x / (aimP lam₀ s₀ n x + aimPhi y (n + 1) x)) ∧
      (∀ n x, aimPartNum (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) n =
        aimS lam₀ s₀ n x ∧ aimPartDen (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) n =
          aimLambda lam₀ s₀ n x) := by
  intro lam₀ s₀ r y
  have hr_sq : r ^ 2 = r + 1 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); dsimp only [r]
    linarith [show ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4
      by ring]
  have hr_ne : r ≠ 0 := fun h0 ↦ by rw [h0] at hr_sq; norm_num at hr_sq
  have hpq : ∀ n : ℕ, aimP lam₀ s₀ n = (fun _ ↦ 1) ∧ aimQ lam₀ s₀ n = (fun _ ↦ 1) := fun n ↦ by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih => exact ⟨by ext x; simp [ih.1, ih.2], by ext x; simp [ih.1, ih.2]⟩
  have hode : ∀ x ∈ (Set.univ : Set ℝ), iteratedDeriv 2 y x = lam₀ x * deriv y x + s₀ x * y x := by
    intro x _; rw [← iteratedDeriv_one, iteratedDeriv_exp_mul_cf r 2, iteratedDeriv_exp_mul_cf r 1]
    dsimp only [lam₀, s₀, y]; linear_combination Real.exp (r * x) * hr_sq
  have hq_ne : ∀ k : ℕ, ∀ x ∈ (Set.univ : Set ℝ), aimQ lam₀ s₀ k x ≠ 0 := fun k _ _ ↦ by
    rw [(hpq k).2]; exact one_ne_zero
  have hy_ne : ∀ k : ℕ, ∀ x ∈ (Set.univ : Set ℝ), iteratedDeriv k y x ≠ 0 := fun k x _ ↦ by
    rw [show y = fun t ↦ Real.exp (r * t) from rfl, iteratedDeriv_exp_mul_cf]
    exact mul_ne_zero (pow_ne_zero k hr_ne) (Real.exp_ne_zero _)
  have hy_cd : ContDiffOn ℝ ∞ y Set.univ :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
  refine ⟨fun n ↦ (hpq n).1, fun n ↦ (hpq n).2, fun x ↦ hode x (Set.mem_univ x),
    fun n ↦ aim_phi_riccati isOpen_univ contDiffOn_const contDiffOn_const hy_cd hode n
      (fun k _ ↦ hq_ne k) (hy_ne n), fun n x ↦ aim_phi_cf_step isOpen_univ contDiffOn_const
      contDiffOn_const hy_cd hode n (fun k _ ↦ hq_ne k) (Set.mem_univ x)
      (hq_ne n x (Set.mem_univ x)) (hy_ne n x (Set.mem_univ x)) (hy_ne (n + 1) x (Set.mem_univ x)),
    fun n x ↦ ⟨aimPartNum_eq_aimS isOpen_univ contDiffOn_const contDiffOn_const n
        (fun k _ ↦ hq_ne k) (Set.mem_univ x), aimPartDen_eq_aimLambda isOpen_univ
        contDiffOn_const contDiffOn_const n (fun k _ ↦ hq_ne k) (Set.mem_univ x)⟩⟩

private lemma aim_erratum_coeff_setup :
    let I : Set ℝ := Set.Ioi 0
    let lam₀ : ℝ → ℝ := fun x ↦ 1 + 1 / x; let s₀ : ℝ → ℝ := fun x ↦ -1 / x
    IsOpen I ∧ ContDiffOn ℝ ∞ lam₀ I ∧ ContDiffOn ℝ ∞ s₀ I ∧
      (∀ x ∈ I, lam₀ x ≠ 0) ∧ (∀ x ∈ I, aimQ lam₀ s₀ 0 x ≠ 0) ∧
      (∀ x ∈ I, aimP lam₀ s₀ 1 x = 1) ∧ (∀ x ∈ I, aimQ lam₀ s₀ 1 x = 0) := by
  intro I lam₀ s₀
  have hne : ∀ x ∈ I, x ≠ 0 := fun x hx ↦ (Set.mem_Ioi.mp hx).ne'
  have hs_d : ∀ x ∈ I, deriv s₀ x = 1 / x ^ 2 := fun x hx ↦ by
    have h1 := hasDerivAt_const_div_pow_cf 1 (-1) x (hne x hx); simp only [pow_one] at h1
    exact (h1.congr_deriv (by ring)).deriv
  have hlam_d : ∀ x ∈ I, deriv lam₀ x = -1 / x ^ 2 := fun x hx ↦ by
    have h1 := hasDerivAt_const_div_pow_cf 1 1 x (hne x hx); simp only [pow_one] at h1
    exact (((hasDerivAt_const x (1 : ℝ)).add h1).congr_deriv (by ring)).deriv
  refine ⟨isOpen_Ioi, contDiffOn_const.add ((contDiffOn_const (c := (1 : ℝ))).div contDiffOn_id
      hne), (contDiffOn_const (c := (-1 : ℝ))).div contDiffOn_id hne,
    fun x hx ↦ by dsimp only [lam₀]; have := Set.mem_Ioi.mp hx; positivity,
    fun x hx ↦ by rw [aimQ_zero]; exact div_ne_zero (by norm_num) (hne x hx),
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [aimP_succ_apply, aimP_zero, aimQ_zero, hs_d x hx]; dsimp only [lam₀, s₀]
    field_simp [hne x hx]; ring
  · rw [aimQ_succ_apply, aimQ_zero, aimP_zero, hlam_d x hx, hs_d x hx]; dsimp only [lam₀, s₀]
    field_simp [hne x hx]; ring

/-- Terminating-branch witness on `I = (0, ∞)` for `λ₀(x) = 1 + 1/x`, `s₀(x) = -1/x`,
`y₁(x) = x + 1`. -/
theorem aim_cf_termination_witness :
    let I : Set ℝ := Set.Ioi 0
    let lam₀ : ℝ → ℝ := fun x ↦ 1 + 1 / x; let s₀ : ℝ → ℝ := fun x ↦ -1 / x
    let y₁ : ℝ → ℝ := fun x ↦ x + 1
    (∀ x ∈ I, iteratedDeriv 2 y₁ x = lam₀ x * deriv y₁ x + s₀ x * y₁ x) ∧
      (∀ x ∈ I, aimQ lam₀ s₀ 1 x = 0) ∧ (∀ x ∈ I, aimPhi y₁ 0 x =
        aimFiniteCFWithTail (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) 0 0) ∧
      (∀ x ∈ I, aimPhi y₁ 0 x = aimS lam₀ s₀ 1 x / aimLambda lam₀ s₀ 1 x) := by
  intro I lam₀ s₀ y₁; obtain ⟨hI, hlam, hs, _, hq0_ne, hp1, hq1⟩ := aim_erratum_coeff_setup
  have hne : ∀ x ∈ I, x ≠ 0 := fun x hx ↦ (Set.mem_Ioi.mp hx).ne'
  have hy₁_d : deriv y₁ = fun _ ↦ 1 := funext fun t ↦
    (((hasDerivAt_id t).add (hasDerivAt_const t (1 : ℝ))).congr_deriv (by ring)).deriv
  have hy₁_dd : ∀ x : ℝ, iteratedDeriv 2 y₁ x = 0 := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hy₁_d, deriv_const]
  have hode : ∀ x ∈ I, iteratedDeriv 2 y₁ x = lam₀ x * deriv y₁ x + s₀ x * y₁ x := fun x hx ↦ by
    rw [hy₁_dd, hy₁_d]; dsimp only [lam₀, s₀, y₁]; field_simp [hne x hx]; ring
  have hy_ne : ∀ x ∈ I, ∀ k ≤ 1, iteratedDeriv k y₁ x ≠ 0 := fun x hx k hk ↦ by
    interval_cases k <;> [ (simp [y₁]; linarith [Set.mem_Ioi.mp hx]); simp [hy₁_d] ]
  refine ⟨hode, hq1, fun x hx ↦ aim_phi_termination_of_q_eq_zero hI Set.ordConnected_Ioi hx hlam hs
      (contDiffOn_id.add contDiffOn_const) hode (le_refl 1) (fun k hk ↦ by
        rw [Nat.lt_one_iff.mp hk]; exact hq0_ne) hq1 (hy₁_dd x) hx (hy_ne x hx), fun x hx ↦ ?_⟩
  rw [aimS_div_aimLambda_termination_of_q_eq_zero hI hlam hs (le_refl 1) (fun k hk ↦ by
      rw [Nat.lt_one_iff.mp hk]; exact hq0_ne) hx (hq1 x hx) (by rw [hp1 x hx]; exact one_ne_zero),
    Nat.sub_self, aimS_zero, aimLambda_zero, aimPhi_zero, hy₁_d]
  dsimp only [lam₀, s₀, y₁]; field_simp [hne x hx, show x + 1 ≠ 0 by linarith [Set.mem_Ioi.mp hx]]

/-- Counterexample refuting the unconditional termination claim for `φ₀` under `q_N ≡ 0`: on
`I = (0, ∞)` with `λ₀(x) = 1 + 1/x`, `s₀(x) = -1/x`, and `y₂(x) = exp x`, all standing hypotheses
hold (`λ₀, s₀, y₂ ∈ C^∞`, `λ₀ ≠ 0`, `q₀ ≠ 0`, `p₁ = 1 ≠ 0`, `q₁ ≡ 0`, and `y₂^{(n)} ≠ 0`), yet
`φ₀(x) ≠ q₀(x) / p₀(x)` everywhere on `I`. -/
theorem aim_erratum_termination_phi_counterexample :
    let I : Set ℝ := Set.Ioi 0
    let lam₀ : ℝ → ℝ := fun x ↦ 1 + 1 / x; let s₀ : ℝ → ℝ := fun x ↦ -1 / x
    let y₂ : ℝ → ℝ := fun x ↦ Real.exp x
    IsOpen I ∧ ContDiffOn ℝ ∞ lam₀ I ∧ ContDiffOn ℝ ∞ s₀ I ∧ ContDiffOn ℝ ∞ y₂ I ∧
      (∀ x ∈ I, lam₀ x ≠ 0) ∧ (∀ x ∈ I, aimQ lam₀ s₀ 0 x ≠ 0) ∧
      (∀ x ∈ I, aimP lam₀ s₀ 1 x ≠ 0) ∧ (∀ x ∈ I, aimQ lam₀ s₀ 1 x = 0) ∧
      (∀ x ∈ I, iteratedDeriv 2 y₂ x = lam₀ x * deriv y₂ x + s₀ x * y₂ x) ∧
      (∀ n : ℕ, ∀ x ∈ I, iteratedDeriv n y₂ x ≠ 0) ∧ (∀ x ∈ I, aimPhi y₂ 0 x ≠
        aimFiniteCFWithTail (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) 0 0) := by
  intro I lam₀ s₀ y₂; obtain ⟨hI, hlam, hs, hlam_ne, hq0_ne, hp1, hq1⟩ := aim_erratum_coeff_setup
  have hne : ∀ x ∈ I, x ≠ 0 := fun x hx ↦ (Set.mem_Ioi.mp hx).ne'
  have hy_iter : ∀ n : ℕ, iteratedDeriv n y₂ = y₂ := fun n ↦ by
    simpa [y₂] using iteratedDeriv_exp_mul_cf 1 n
  refine ⟨hI, hlam, hs, Real.contDiff_exp.contDiffOn, hlam_ne, hq0_ne,
    fun x hx ↦ by rw [hp1 x hx]; exact one_ne_zero, hq1, fun x hx ↦ ?_,
    fun n x _ ↦ by rw [hy_iter n]; exact Real.exp_ne_zero x, fun x hx ↦ ?_⟩
  · rw [hy_iter 2, ← iteratedDeriv_one, hy_iter 1]; dsimp only [lam₀, s₀, y₂]
    field_simp [hne x hx]; ring
  · rw [aimPhi_zero, show deriv y₂ x = y₂ x from congrFun Real.deriv_exp x,
      div_self (Real.exp_ne_zero x), aimFiniteCFWithTail_zero, add_zero, aimP_zero, aimQ_zero]
    dsimp only [lam₀, s₀]; intro heq; have hxpos : 0 < x := Set.mem_Ioi.mp hx
    have h1 : -1 = (-1 / x) / (1 + 1 / x) := heq
    field_simp [hne x hx, show x + 1 ≠ 0 by linarith] at h1; linarith
end Papers.arxiv_2303_03262
