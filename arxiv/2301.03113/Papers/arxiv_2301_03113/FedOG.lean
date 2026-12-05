module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Yang Luo, "Randomized
   Block-Coordinate Optimistic Gradient Algorithms for Root-Finding Problems", arXiv:2301.03113v5,
   https://arxiv.org/abs/2301.03113v5, DOI: https://doi.org/10.1287/moor.2024.0414. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03113.Basic
public import Papers.arxiv_2301_03113.NonAccelerated
public import Papers.arxiv_2301_03113.SplittingOperators

/-!
# Federated Optimistic Gradient (FedOG) Algorithm and Convergence Analysis

This module formalizes the federated optimistic gradient (FedOG) algorithm for finite-sum
monotone/nonmonotone inclusions on real Hilbert spaces, its exact algebraic equivalence to the
non-accelerated RCOG method applied to Tseng's forward-backward-forward splitting (FBFS)
operator on the consensus reformulation, the federated weak Minty assumption, and the $O(1/K)$
ergodic convergence theorem, following Quoc Tran-Dinh and Yang Luo, *Randomized Block-Coordinate
Optimistic Gradient Algorithms for Root-Finding Problems* (`arXiv:2301.03113v5`,
DOI `10.1287/moor.2024.0414`):

- **Lifted operator and federated FBFS splitting**: `fedLiftedA` and `fedFbfsOp`, together with
  their product-operator identification (`ofFun_fedLiftedA_eq_prodOp`), Lipschitz bounds
  (`norm_fedLiftedA_sub_le`, `norm_fedFbfsOp_sub_le`), coordinatewise resolvent formula
  (`fedFbfsOp_apply`), zero-set equivalence (`fedFbfsOp_eq_zero_iff`), and squared-residual
  lower bound (`norm_fedFbfsOp_sq_ge`).
- **Federated Optimistic Gradient (FedOG) loop**: `fedOGRec` and its iterate accessors
  `fedOGX`, `fedOGXPrev`, `fedOGU`, `fedOGUBar`, `fedOGUHat`, `fedOGUHatPrev`, together with
  the exact equivalence theorem `fedOG_eq_rcog` identifying FedOG with non-accelerated RCOG
  applied to `fedFbfsOp`.
- **Federated weak Minty condition and ergodic convergence**: `IsFedWeakMinty`, its lifted
  weak Minty and star-monotonicity consequences (`IsFedWeakMinty.lifted_weakMinty`,
  `IsFedWeakMinty.fedFbfsOp_starMonotone`), and the main ergodic convergence bound
  (`fedOG_convergence`).

## Main declarations

- `fedLiftedA`, `fedLiftedA_def`, `fedLiftedA_apply`, `ofFun_fedLiftedA_eq_prodOp`,
  `norm_fedLiftedA_sub_le`
- `fedFbfsOp`, `fedFbfsOp_def`, `fedFbfsOp_apply`, `norm_fedFbfsOp_sub_le`,
  `fedFbfsOp_eq_zero_iff`, `norm_fedFbfsOp_sq_ge`
- `fedOGRec`, `fedOGRec_def`, `fedOGRec_zero`, `fedOGRec_succ`,
  `fedOGX`, `fedOGX_def`, `fedOGX_zero`,
  `fedOGXPrev`, `fedOGXPrev_def`, `fedOGXPrev_zero`, `fedOGXPrev_succ`,
  `fedOGU`, `fedOGU_def`, `fedOGU_zero`,
  `fedOGUBar`, `fedOGUBar_def`, `fedOGUBar_zero`,
  `fedOGUHat`, `fedOGUHat_def`, `fedOGUHat_zero`,
  `fedOGUHatPrev`, `fedOGUHatPrev_def`, `fedOGUHatPrev_zero`, `fedOGUHatPrev_succ`,
  `fedOG_eq_rcog`
- `IsFedWeakMinty`, `isFedWeakMinty_def`, `isFedWeakMinty_iff`,
  `IsFedWeakMinty.lifted_weakMinty`, `IsFedWeakMinty.fedFbfsOp_starMonotone`,
  `fedOG_convergence`

## Source correspondence

Anchored to `ARBC_Method_AcceptedVersion.tex`
(`arXiv:2301.03113v5`, DOI `10.1287/moor.2024.0414`):
- , : `fedLiftedA`, `fedFbfsOp`,
  `fedFbfsOp_apply`, `norm_fedFbfsOp_sub_le`, `fedFbfsOp_eq_zero_iff`, `norm_fedFbfsOp_sq_ge`.
- : `fedOGRec`, `fedOGX`, `fedOGXPrev`, `fedOGU`, `fedOGUBar`, `fedOGUHat`,
  `fedOGUHatPrev`, `fedOG_eq_rcog`.
- : `IsFedWeakMinty`, `IsFedWeakMinty.lifted_weakMinty`,
  `IsFedWeakMinty.fedFbfsOp_starMonotone`.
- , , :
  `fedOG_convergence`.

## Formalization notes

In , the condition is written per coordinate
$\langle u_i + s_i, x_i - x^\star \rangle \ge -\rho \|u_i + s_i\|^2$ for all $i \in [n]$
and all $x_i, s_i$ with $\sum_i s_i = 0$, whereas the proof of
sums these inequalities on the consensus subspace ($x_i = x_0$) to obtain
$\langle \mathbf{v}, \mathbf{x} - \mathbf{x}^\star \rangle \ge -\rho \|\mathbf{v}\|^2$.
For $n \ge 2$ on any non-zero Hilbert space, the un-summed per-coordinate condition fails
universally (`erratum5_fedWeakMinty_coordwise_vacuous`); `IsFedWeakMinty` formalizes the exact
summed consensus condition used in the proof. Moreover,  omits the
factor $n$ from $\|\mathbf{x}^0 - \mathbf{x}^\star\|^2 = n\|x^0 - x^\star\|^2$ and keeps fixed
$\psi_{\min}$, whereas `fedOG_convergence` includes $n$ and the exact `rcogPsi` dependence.
See `Papers/arxiv_2301_03113/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2301_03113

open MonotoneOperator VariationalAnalysis
open scoped InnerProductSpace MeasureTheory

/-! ### Lifted Single-Valued Operator and Federated FBFS Splitting Operator -/

section LiftedOperator

variable {H : Type*} {n : ℕ}

/-- Coordinatewise lifted single-valued operator $\mathbf{A}(\mathbf{x}) =
(A_0 x_0, \dots, A_{n-1} x_{n-1})$ on `PiLp 2 (fun _ : Fin n ↦ H)`. -/
def fedLiftedA (A : Fin n → H → H) (x : PiLp 2 (fun _ : Fin n ↦ H)) :
    PiLp 2 (fun _ : Fin n ↦ H) :=
  WithLp.toLp 2 (fun i ↦ A i (x i))

/-- Definitional unfolding of `fedLiftedA`. -/
theorem fedLiftedA_def (A : Fin n → H → H) (x : PiLp 2 (fun _ : Fin n ↦ H)) :
    fedLiftedA A x = WithLp.toLp 2 (fun i ↦ A i (x i)) :=
  by rfl

/-- Coordinatewise evaluation of `fedLiftedA`. -/
@[simp, grind =]
theorem fedLiftedA_apply (A : Fin n → H → H) (x : PiLp 2 (fun _ : Fin n ↦ H)) (i : Fin n) :
    fedLiftedA A x i = A i (x i) :=
  by rfl

/-- Lifting `fedLiftedA A` as a set-valued singleton operator coincides with the coordinatewise
product operator `prodOp (fun i ↦ ofFun (A i))`. -/
theorem ofFun_fedLiftedA_eq_prodOp (A : Fin n → H → H) :
    ofFun (fedLiftedA A) = prodOp (fun i ↦ ofFun (A i)) := by
  funext x
  ext v
  simp only [mem_ofFun_iff, mem_prodOp_iff]
  exact ⟨fun h i ↦ by rw [h, fedLiftedA_apply],
    fun h ↦ by ext i; rw [h i, fedLiftedA_apply]⟩

/-- If each local operator $A_i$ is $L$-Lipschitz continuous with $L \ge 0$, then the lifted
operator `fedLiftedA A` is globally $L$-Lipschitz continuous on `PiLp 2 (fun _ : Fin n ↦ H)`. -/
theorem norm_fedLiftedA_sub_le [SeminormedAddCommGroup H] {A : Fin n → H → H} {L : ℝ}
    (hA : ∀ i x y, ‖A i x - A i y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L)
    (x y : PiLp 2 (fun _ : Fin n ↦ H)) :
    ‖fedLiftedA A x - fedLiftedA A y‖ ≤ L * ‖x - y‖ := by
  have hsq : ‖fedLiftedA A x - fedLiftedA A y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
    calc ‖fedLiftedA A x - fedLiftedA A y‖ ^ 2
        = ∑ i : Fin n, ‖A i (x i) - A i (y i)‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            simp only [PiLp.sub_apply, fedLiftedA_apply]
      _ ≤ ∑ i : Fin n, (L * ‖x i - y i‖) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hA i (x i) (y i)) 2
      _ = L ^ 2 * ∑ i : Fin n, ‖x i - y i‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]
      _ = (L * ‖x - y‖) ^ 2 := by
            rw [mul_pow, PiLp.norm_sq_eq_of_L2]
            simp only [PiLp.sub_apply]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp hsq

end LiftedOperator

section FederatedFBFS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ} [NeZero n]

/-- Federated Tseng forward-backward-forward splitting (FBFS) operator
$\mathbf{S}^\lambda = \mathrm{fbfsOp}(\mathbf{A}, \mathbf{R}, \lambda)$ on the consensus
product space `PiLp 2 (fun _ : Fin n ↦ H)`. -/
noncomputable def fedFbfsOp (A : Fin n → H → H) (B : H → Set H) (lam : ℝ) :
    PiLp 2 (fun _ : Fin n ↦ H) → PiLp 2 (fun _ : Fin n ↦ H) :=
  fbfsOp (fedLiftedA A) (liftedR B) lam

/-- Definitional unfolding of `fedFbfsOp`. -/
theorem fedFbfsOp_def (A : Fin n → H → H) (B : H → Set H) (lam : ℝ) :
    fedFbfsOp A B lam = fbfsOp (fedLiftedA A) (liftedR B) lam :=
  by rfl

/-- Explicit coordinatewise formula for `fedFbfsOp` when $B$ is maximally monotone and
$\lambda > 0$: letting $\hat{u} = J_{\lambda B}(\frac{1}{n}\sum_j (x_j - \lambda A_j x_j))$,
each block evaluates to $x_i - \hat{u} - \lambda (A_i x_i - A_i \hat{u})$. -/
theorem fedFbfsOp_apply [CompleteSpace H] {A : Fin n → H → H} {B : H → Set H}
    (hB : IsMaximalMonotone B) {lam : ℝ} (hlam : 0 < lam)
    (x : PiLp 2 (fun _ : Fin n ↦ H)) (i : Fin n) :
    fedFbfsOp A B lam x i =
      x i - resolvent B lam ((n : ℝ)⁻¹ • ∑ j : Fin n, (x j - lam • A j (x j))) -
        lam • (A i (x i) -
          A i (resolvent B lam ((n : ℝ)⁻¹ • ∑ j : Fin n, (x j - lam • A j (x j))))) := by
  rw [fedFbfsOp_def, fbfsOp_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.sub_apply, resolvent_liftedR_eq hB hlam]
  have hsum : (∑ j : Fin n, (x - lam • fedLiftedA A x) j) =
      ∑ j : Fin n, (x j - lam • A j (x j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.sub_apply, PiLp.smul_apply, fedLiftedA_apply]
  rw [hsum, constVec_apply, fedLiftedA_apply, fedLiftedA_apply, constVec_apply]

/-- Global Lipschitz bound for `fedFbfsOp A B lam` with constant $(1 + \lambda L)(2 + \lambda L)$
when $B$ is maximally monotone, each $A_i$ is $L$-Lipschitz ($L \ge 0$), and $\lambda > 0$. -/
theorem norm_fedFbfsOp_sub_le [CompleteSpace H] {A : Fin n → H → H} {B : H → Set H} {L lam : ℝ}
    (hB : IsMaximalMonotone B) (hA : ∀ i x y, ‖A i x - A i y‖ ≤ L * ‖x - y‖)
    (hL : 0 ≤ L) (hlam : 0 < lam) (x y : PiLp 2 (fun _ : Fin n ↦ H)) :
    ‖fedFbfsOp A B lam x - fedFbfsOp A B lam y‖ ≤ (1 + lam * L) * (2 + lam * L) * ‖x - y‖ := by
  rw [fedFbfsOp_def]
  exact norm_fbfsOp_sub_le (isMaximalMonotone_liftedR hB) (norm_fedLiftedA_sub_le hA hL) hL hlam
    x y

/-- Zero-set equivalence for `fedFbfsOp`: when $B$ is maximally monotone, each $A_i$ is
$L$-Lipschitz ($L \ge 0$), $\lambda > 0$, and $\lambda L < 1$, a point $x^\star$ belongs to
$\mathrm{zer}(\frac{1}{n}\sum_i A_i + B)$ iff `fedFbfsOp A B lam (constVec n xStar) = 0`. -/
theorem fedFbfsOp_eq_zero_iff [CompleteSpace H] {A : Fin n → H → H} {B : H → Set H} {L lam : ℝ}
    (hB : IsMaximalMonotone B) (hA : ∀ i x y, ‖A i x - A i y‖ ≤ L * ‖x - y‖)
    (hL : 0 ≤ L) (hlam : 0 < lam) (hlamL : lam * L < 1) (xStar : H) :
    xStar ∈ zeroSet (finiteSumOp (fun i ↦ ofFun (A i)) B) ↔
      fedFbfsOp A B lam (constVec n xStar) = 0 := by
  rw [mem_zeroSet_finiteSum_iff_lifted, ← ofFun_fedLiftedA_eq_prodOp, fedFbfsOp_def]
  exact fbfsOp_eq_zero_iff (isMaximalMonotone_liftedR hB) (norm_fedLiftedA_sub_le hA hL)
    hlam hlamL (constVec n xStar)

/-- Squared-residual lower bound relating `fedFbfsOp A B lam x` to the consensus-resolvent
discrepancy $\sum_i \|x_i - \hat{u}\|^2$ whenever $B$ is maximally monotone, each $A_i$ is
$L$-Lipschitz, $\lambda > 0$, and $\lambda L \le 1$. -/
theorem norm_fedFbfsOp_sq_ge [CompleteSpace H] {A : Fin n → H → H} {B : H → Set H} {L lam : ℝ}
    (hB : IsMaximalMonotone B) (hA : ∀ i x y, ‖A i x - A i y‖ ≤ L * ‖x - y‖)
    (hlam : 0 < lam) (hlamL : lam * L ≤ 1) (x : PiLp 2 (fun _ : Fin n ↦ H)) :
    (1 - lam * L) ^ 2 *
        ∑ i : Fin n,
          ‖x i - resolvent B lam ((n : ℝ)⁻¹ • ∑ j : Fin n, (x j - lam • A j (x j)))‖ ^ 2 ≤
      ‖fedFbfsOp A B lam x‖ ^ 2 := by
  let uHat : H := resolvent B lam ((n : ℝ)⁻¹ • ∑ j : Fin n, (x j - lam • A j (x j)))
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hterm : (1 - lam * L) * ‖x i - uHat‖ ≤ ‖fedFbfsOp A B lam x i‖ := by
    rw [fedFbfsOp_apply hB hlam]
    have htri : ‖x i - uHat‖ - ‖lam • (A i (x i) - A i uHat)‖ ≤
        ‖(x i - uHat) - lam • (A i (x i) - A i uHat)‖ :=
      norm_sub_norm_le (x i - uHat) (lam • (A i (x i) - A i uHat))
    have hlip : ‖lam • (A i (x i) - A i uHat)‖ ≤ lam * L * ‖x i - uHat‖ := by
      rw [norm_smul, Real.norm_of_nonneg hlam.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hA i (x i) uHat) hlam.le
    linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hlamL) (norm_nonneg _)) hterm 2
  rwa [mul_pow] at hsq

end FederatedFBFS

/-! ### Federated Optimistic Gradient (FedOG) Algorithm -/

section FedOGRecurrence

variable {H : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
  (A : Fin n → H → H) (B : H → Set H) (p : Fin n → ℝ) (ω η γ lam : ℝ) (x₀ : H)
  (iSeq : ℕ → Fin n)

/-- Recursive state tuple $((x^k, x^{k-1}), (u^k, \bar{u}^k, \hat{u}^k, \hat{u}^{k-1}))$ of the
Federated Optimistic Gradient (FedOG) algorithm with incremental server average initialized at
$\bar{u}^0 = \frac{1}{n}\sum_i (x_0 - \lambda A_i x_0)$. -/
noncomputable def fedOGRec :
    ℕ → (PiLp 2 (fun _ : Fin n ↦ H) × PiLp 2 (fun _ : Fin n ↦ H)) ×
        (PiLp 2 (fun _ : Fin n ↦ H) × H × H × H)
  | 0 =>
    let xInit : PiLp 2 (fun _ : Fin n ↦ H) := constVec n x₀
    let uInit : PiLp 2 (fun _ : Fin n ↦ H) := WithLp.toLp 2 (fun i ↦ x₀ - lam • A i x₀)
    let uBarInit : H := (n : ℝ)⁻¹ • ∑ i : Fin n, uInit i
    let uHatInit : H := resolvent B lam uBarInit
    ((xInit, xInit), (uInit, uBarInit, uHatInit, uHatInit))
  | k + 1 =>
    let st := fedOGRec k
    let xCurr := st.1.1
    let xPrev := st.1.2
    let uCurr := st.2.1
    let uBarCurr := st.2.2.1
    let uHatCurr := st.2.2.2.1
    let uHatPrev := st.2.2.2.2
    let j := iSeq k
    let dPrev : H := xPrev j - uHatPrev - lam • (A j (xPrev j) - A j uHatPrev)
    let dCurr : H := xCurr j - uHatCurr - lam • (A j (xCurr j) - A j uHatCurr)
    let xNextJ : H := xCurr j - (ω / p j) • (η • dCurr - γ • dPrev)
    let xNext : PiLp 2 (fun _ : Fin n ↦ H) :=
      WithLp.toLp 2 (fun i ↦ if i = j then xNextJ else xCurr i)
    let uNextJ : H := xNextJ - lam • A j xNextJ
    let uNext : PiLp 2 (fun _ : Fin n ↦ H) :=
      WithLp.toLp 2 (fun i ↦ if i = j then uNextJ else uCurr i)
    let uBarNext : H := uBarCurr + (n : ℝ)⁻¹ • (uNextJ - uCurr j)
    let uHatNext : H := resolvent B lam uBarNext
    ((xNext, xCurr), (uNext, uBarNext, uHatNext, uHatCurr))

/-- Stepwise definitional equation for `fedOGRec`. -/
theorem fedOGRec_def :
    ∀ k : ℕ,
      fedOGRec A B p ω η γ lam x₀ iSeq k =
        match k with
        | 0 =>
          let xInit : PiLp 2 (fun _ : Fin n ↦ H) := constVec n x₀
          let uInit : PiLp 2 (fun _ : Fin n ↦ H) := WithLp.toLp 2 (fun i ↦ x₀ - lam • A i x₀)
          let uBarInit : H := (n : ℝ)⁻¹ • ∑ i : Fin n, uInit i
          let uHatInit : H := resolvent B lam uBarInit
          ((xInit, xInit), (uInit, uBarInit, uHatInit, uHatInit))
        | m + 1 =>
          let st := fedOGRec A B p ω η γ lam x₀ iSeq m
          let xCurr := st.1.1
          let xPrev := st.1.2
          let uCurr := st.2.1
          let uBarCurr := st.2.2.1
          let uHatCurr := st.2.2.2.1
          let uHatPrev := st.2.2.2.2
          let j := iSeq m
          let dPrev : H := xPrev j - uHatPrev - lam • (A j (xPrev j) - A j uHatPrev)
          let dCurr : H := xCurr j - uHatCurr - lam • (A j (xCurr j) - A j uHatCurr)
          let xNextJ : H := xCurr j - (ω / p j) • (η • dCurr - γ • dPrev)
          let xNext : PiLp 2 (fun _ : Fin n ↦ H) :=
            WithLp.toLp 2 (fun i ↦ if i = j then xNextJ else xCurr i)
          let uNextJ : H := xNextJ - lam • A j xNextJ
          let uNext : PiLp 2 (fun _ : Fin n ↦ H) :=
            WithLp.toLp 2 (fun i ↦ if i = j then uNextJ else uCurr i)
          let uBarNext : H := uBarCurr + (n : ℝ)⁻¹ • (uNextJ - uCurr j)
          let uHatNext : H := resolvent B lam uBarNext
          ((xNext, xCurr), (uNext, uBarNext, uHatNext, uHatCurr))
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial state of `fedOGRec` at iteration `0`. -/
@[simp, grind =]
theorem fedOGRec_zero :
    fedOGRec A B p ω η γ lam x₀ iSeq 0 =
      ((constVec n x₀, constVec n x₀),
        (WithLp.toLp 2 (fun i ↦ x₀ - lam • A i x₀),
          (n : ℝ)⁻¹ • ∑ i : Fin n, (x₀ - lam • A i x₀),
          resolvent B lam ((n : ℝ)⁻¹ • ∑ i : Fin n, (x₀ - lam • A i x₀)),
          resolvent B lam ((n : ℝ)⁻¹ • ∑ i : Fin n, (x₀ - lam • A i x₀)))) :=
  by rfl

/-- One-step recurrence of `fedOGRec` at iteration `k + 1`. -/
@[simp, grind =]
theorem fedOGRec_succ (k : ℕ) :
    fedOGRec A B p ω η γ lam x₀ iSeq (k + 1) =
      let st := fedOGRec A B p ω η γ lam x₀ iSeq k
      let xCurr := st.1.1
      let xPrev := st.1.2
      let uCurr := st.2.1
      let uBarCurr := st.2.2.1
      let uHatCurr := st.2.2.2.1
      let uHatPrev := st.2.2.2.2
      let j := iSeq k
      let dPrev : H := xPrev j - uHatPrev - lam • (A j (xPrev j) - A j uHatPrev)
      let dCurr : H := xCurr j - uHatCurr - lam • (A j (xCurr j) - A j uHatCurr)
      let xNextJ : H := xCurr j - (ω / p j) • (η • dCurr - γ • dPrev)
      let xNext : PiLp 2 (fun _ : Fin n ↦ H) :=
        WithLp.toLp 2 (fun i ↦ if i = j then xNextJ else xCurr i)
      let uNextJ : H := xNextJ - lam • A j xNextJ
      let uNext : PiLp 2 (fun _ : Fin n ↦ H) :=
        WithLp.toLp 2 (fun i ↦ if i = j then uNextJ else uCurr i)
      let uBarNext : H := uBarCurr + (n : ℝ)⁻¹ • (uNextJ - uCurr j)
      let uHatNext : H := resolvent B lam uBarNext
      ((xNext, xCurr), (uNext, uBarNext, uHatNext, uHatCurr)) :=
  by rfl

/-- Current local-iterate vector $\mathbf{x}^k$ of the FedOG algorithm. -/
noncomputable def fedOGX (k : ℕ) : PiLp 2 (fun _ : Fin n ↦ H) :=
  (fedOGRec A B p ω η γ lam x₀ iSeq k).1.1

/-- Definitional unfolding of `fedOGX`. -/
theorem fedOGX_def (k : ℕ) :
    fedOGX A B p ω η γ lam x₀ iSeq k = (fedOGRec A B p ω η γ lam x₀ iSeq k).1.1 :=
  by rfl

/-- Initial value `fedOGX ... 0 = constVec n x₀`. -/
@[simp, grind =]
theorem fedOGX_zero : fedOGX A B p ω η γ lam x₀ iSeq 0 = constVec n x₀ :=
  by rfl

/-- Previous local-iterate vector $\mathbf{x}^{k-1}$ of the FedOG algorithm. -/
noncomputable def fedOGXPrev (k : ℕ) : PiLp 2 (fun _ : Fin n ↦ H) :=
  (fedOGRec A B p ω η γ lam x₀ iSeq k).1.2

/-- Definitional unfolding of `fedOGXPrev`. -/
theorem fedOGXPrev_def (k : ℕ) :
    fedOGXPrev A B p ω η γ lam x₀ iSeq k = (fedOGRec A B p ω η γ lam x₀ iSeq k).1.2 :=
  by rfl

/-- Initial value `fedOGXPrev ... 0 = constVec n x₀`. -/
@[simp, grind =]
theorem fedOGXPrev_zero : fedOGXPrev A B p ω η γ lam x₀ iSeq 0 = constVec n x₀ :=
  by rfl

/-- One-step shift `fedOGXPrev ... (k + 1) = fedOGX ... k`. -/
@[simp, grind =]
theorem fedOGXPrev_succ (k : ℕ) :
    fedOGXPrev A B p ω η γ lam x₀ iSeq (k + 1) = fedOGX A B p ω η γ lam x₀ iSeq k :=
  by rfl

/-- Local forward-step vector $\mathbf{u}^k$ with coordinates $u_i^k = x_i^k - \lambda A_i x_i^k$
in the FedOG algorithm. -/
noncomputable def fedOGU (k : ℕ) : PiLp 2 (fun _ : Fin n ↦ H) :=
  (fedOGRec A B p ω η γ lam x₀ iSeq k).2.1

/-- Definitional unfolding of `fedOGU`. -/
theorem fedOGU_def (k : ℕ) :
    fedOGU A B p ω η γ lam x₀ iSeq k = (fedOGRec A B p ω η γ lam x₀ iSeq k).2.1 :=
  by rfl

/-- Initial value of `fedOGU` at iteration `0`. -/
@[simp, grind =]
theorem fedOGU_zero :
    fedOGU A B p ω η γ lam x₀ iSeq 0 = WithLp.toLp 2 (fun i ↦ x₀ - lam • A i x₀) :=
  by rfl

/-- Server incremental average $\bar{u}^k$ of the FedOG algorithm. -/
noncomputable def fedOGUBar (k : ℕ) : H :=
  (fedOGRec A B p ω η γ lam x₀ iSeq k).2.2.1

/-- Definitional unfolding of `fedOGUBar`. -/
theorem fedOGUBar_def (k : ℕ) :
    fedOGUBar A B p ω η γ lam x₀ iSeq k = (fedOGRec A B p ω η γ lam x₀ iSeq k).2.2.1 :=
  by rfl

/-- Initial value of `fedOGUBar` at iteration `0`. -/
@[simp, grind =]
theorem fedOGUBar_zero :
    fedOGUBar A B p ω η γ lam x₀ iSeq 0 = (n : ℝ)⁻¹ • ∑ i : Fin n, (x₀ - lam • A i x₀) :=
  by rfl

/-- Server resolvent iterate $\hat{u}^k = J_{\lambda B}(\bar{u}^k)$ of the FedOG algorithm. -/
noncomputable def fedOGUHat (k : ℕ) : H :=
  (fedOGRec A B p ω η γ lam x₀ iSeq k).2.2.2.1

/-- Definitional unfolding of `fedOGUHat`. -/
theorem fedOGUHat_def (k : ℕ) :
    fedOGUHat A B p ω η γ lam x₀ iSeq k = (fedOGRec A B p ω η γ lam x₀ iSeq k).2.2.2.1 :=
  by rfl

/-- Initial value of `fedOGUHat` at iteration `0`. -/
@[simp, grind =]
theorem fedOGUHat_zero :
    fedOGUHat A B p ω η γ lam x₀ iSeq 0 =
      resolvent B lam ((n : ℝ)⁻¹ • ∑ i : Fin n, (x₀ - lam • A i x₀)) :=
  by rfl

/-- Previous server resolvent iterate $\hat{u}^{k-1}$ of the FedOG algorithm. -/
noncomputable def fedOGUHatPrev (k : ℕ) : H :=
  (fedOGRec A B p ω η γ lam x₀ iSeq k).2.2.2.2

/-- Definitional unfolding of `fedOGUHatPrev`. -/
theorem fedOGUHatPrev_def (k : ℕ) :
    fedOGUHatPrev A B p ω η γ lam x₀ iSeq k = (fedOGRec A B p ω η γ lam x₀ iSeq k).2.2.2.2 :=
  by rfl

/-- Initial value of `fedOGUHatPrev` at iteration `0`. -/
@[simp, grind =]
theorem fedOGUHatPrev_zero :
    fedOGUHatPrev A B p ω η γ lam x₀ iSeq 0 =
      resolvent B lam ((n : ℝ)⁻¹ • ∑ i : Fin n, (x₀ - lam • A i x₀)) :=
  by rfl

/-- One-step shift `fedOGUHatPrev ... (k + 1) = fedOGUHat ... k`. -/
@[simp, grind =]
theorem fedOGUHatPrev_succ (k : ℕ) :
    fedOGUHatPrev A B p ω η γ lam x₀ iSeq (k + 1) = fedOGUHat A B p ω η γ lam x₀ iSeq k :=
  by rfl

end FedOGRecurrence

section FedOGEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {n : ℕ} [NeZero n]

/-- **Exact equivalence between FedOG and non-accelerated RCOG on `fedFbfsOp`**: when $B$ is
maximally monotone and $\lambda > 0$, the iterates $(\mathbf{x}^k, \mathbf{x}^{k-1}, \mathbf{u}^k,
\bar{u}^k, \hat{u}^k, \hat{u}^{k-1})$ generated by `fedOGRec` coincide at every iteration $k$
with non-accelerated RCOG applied to `fedFbfsOp A B lam` from `constVec n x₀`, while maintaining
the local forward-step, incremental-average, and server-resolvent invariants. -/
theorem fedOG_eq_rcog (A : Fin n → H → H) (B : H → Set H) (hB : IsMaximalMonotone B)
    (p : Fin n → ℝ) (ω η γ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x₀ : H) (iSeq : ℕ → Fin n) (k : ℕ) :
    fedOGX A B p ω η γ lam x₀ iSeq k =
        rcogSeq (fedFbfsOp A B lam) p ω η γ (constVec n x₀) iSeq k ∧
      fedOGXPrev A B p ω η γ lam x₀ iSeq k =
        rcogPrev (fedFbfsOp A B lam) p ω η γ (constVec n x₀) iSeq k ∧
      (∀ i : Fin n,
        fedOGU A B p ω η γ lam x₀ iSeq k i =
          fedOGX A B p ω η γ lam x₀ iSeq k i -
            lam • A i (fedOGX A B p ω η γ lam x₀ iSeq k i)) ∧
      fedOGUBar A B p ω η γ lam x₀ iSeq k =
        (n : ℝ)⁻¹ • ∑ i : Fin n, fedOGU A B p ω η γ lam x₀ iSeq k i ∧
      fedOGUHat A B p ω η γ lam x₀ iSeq k =
        resolvent B lam ((n : ℝ)⁻¹ • ∑ i : Fin n,
          (fedOGX A B p ω η γ lam x₀ iSeq k i -
            lam • A i (fedOGX A B p ω η γ lam x₀ iSeq k i))) ∧
      fedOGUHatPrev A B p ω η γ lam x₀ iSeq k =
        resolvent B lam ((n : ℝ)⁻¹ • ∑ i : Fin n,
          (fedOGXPrev A B p ω η γ lam x₀ iSeq k i -
            lam • A i (fedOGXPrev A B p ω η γ lam x₀ iSeq k i))) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, fun i ↦ ?_, ?_, ?_, ?_⟩
    · rw [fedOGX_zero, rcogSeq_zero]
    · rw [fedOGXPrev_zero, rcogPrev_zero]
    · rw [fedOGU_zero, fedOGX_zero, constVec_apply]
    · rw [fedOGUBar_zero, fedOGU_zero]
    · rw [fedOGUHat_zero, fedOGX_zero]
      simp only [constVec_apply]
    · rw [fedOGUHatPrev_zero, fedOGXPrev_zero]
      simp only [constVec_apply]
  | succ m ih =>
    obtain ⟨ihX, ihXPrev, ihU, ihUBar, ihUHat, ihUHatPrev⟩ := ih
    set xCurr := fedOGX A B p ω η γ lam x₀ iSeq m
    set xPrev := fedOGXPrev A B p ω η γ lam x₀ iSeq m
    set uCurr := fedOGU A B p ω η γ lam x₀ iSeq m
    set uBarCurr := fedOGUBar A B p ω η γ lam x₀ iSeq m
    set uHatCurr := fedOGUHat A B p ω η γ lam x₀ iSeq m
    set uHatPrev := fedOGUHatPrev A B p ω η γ lam x₀ iSeq m
    set j := iSeq m
    set dPrev : H := xPrev j - uHatPrev - lam • (A j (xPrev j) - A j uHatPrev)
    set dCurr : H := xCurr j - uHatCurr - lam • (A j (xCurr j) - A j uHatCurr)
    set xNextJ : H := xCurr j - (ω / p j) • (η • dCurr - γ • dPrev)
    set xNext : PiLp 2 (fun _ : Fin n ↦ H) :=
      WithLp.toLp 2 (fun i ↦ if i = j then xNextJ else xCurr i)
    set uNextJ : H := xNextJ - lam • A j xNextJ
    set uNext : PiLp 2 (fun _ : Fin n ↦ H) :=
      WithLp.toLp 2 (fun i ↦ if i = j then uNextJ else uCurr i)
    have hxNext_eq : fedOGX A B p ω η γ lam x₀ iSeq (m + 1) = xNext := rfl
    have huNext_eq : fedOGU A B p ω η γ lam x₀ iSeq (m + 1) = uNext := rfl
    have huBarNext_eq :
        fedOGUBar A B p ω η γ lam x₀ iSeq (m + 1) =
          uBarCurr + (n : ℝ)⁻¹ • (uNextJ - uCurr j) := rfl
    have huHatNext_eq :
        fedOGUHat A B p ω η γ lam x₀ iSeq (m + 1) =
          resolvent B lam (fedOGUBar A B p ω η γ lam x₀ iSeq (m + 1)) := rfl
    have hdCurr : dCurr = fedFbfsOp A B lam xCurr j := by
      rw [fedFbfsOp_apply hB hlam xCurr j, ← ihUHat]
    have hdPrev : dPrev = fedFbfsOp A B lam xPrev j := by
      rw [fedFbfsOp_apply hB hlam xPrev j, ← ihUHatPrev]
    have hX : fedOGX A B p ω η γ lam x₀ iSeq (m + 1) =
        rcogSeq (fedFbfsOp A B lam) p ω η γ (constVec n x₀) iSeq (m + 1) := by
      rw [hxNext_eq, rcogSeq_succ, ← ihX, ← ihXPrev]
      ext i
      change (if i = j then xNextJ else xCurr i) =
        (xCurr - (ω / p j) •
          (η • blockProj j (fedFbfsOp A B lam xCurr) -
            γ • blockProj j (fedFbfsOp A B lam xPrev))) i
      rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply]
      by_cases hi : i = j
      · subst hi
        simp only [↓reduceIte, blockProj_apply_self, xNextJ, hdCurr, hdPrev]
      · simp only [hi, ↓reduceIte, blockProj_apply_ne hi, smul_zero, sub_self, sub_zero]
    have hXPrev : fedOGXPrev A B p ω η γ lam x₀ iSeq (m + 1) =
        rcogPrev (fedFbfsOp A B lam) p ω η γ (constVec n x₀) iSeq (m + 1) := by
      rw [fedOGXPrev_succ, rcogPrev_succ]
      exact ihX
    have hU : ∀ i : Fin n,
        fedOGU A B p ω η γ lam x₀ iSeq (m + 1) i =
          fedOGX A B p ω η γ lam x₀ iSeq (m + 1) i -
            lam • A i (fedOGX A B p ω η γ lam x₀ iSeq (m + 1) i) := by
      intro i
      rw [huNext_eq, hxNext_eq]
      change (if i = j then uNextJ else uCurr i) =
        (if i = j then xNextJ else xCurr i) - lam • A i (if i = j then xNextJ else xCurr i)
      by_cases hi : i = j
      · subst hi
        simp only [↓reduceIte, uNextJ]
      · simp only [hi, ↓reduceIte, ihU i]
    have hUBar : fedOGUBar A B p ω η γ lam x₀ iSeq (m + 1) =
        (n : ℝ)⁻¹ • ∑ i : Fin n, fedOGU A B p ω η γ lam x₀ iSeq (m + 1) i := by
      rw [huBarNext_eq, huNext_eq, ihUBar, ← smul_add]
      congr 1
      have hdiff : ∑ i : Fin n, uNext i - ∑ i : Fin n, uCurr i = uNextJ - uCurr j := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · change (if j = j then uNextJ else uCurr j) - uCurr j = uNextJ - uCurr j
          simp only [↓reduceIte]
        · intro i _ hij
          have hui : uNext i = uCurr i := by
            change (if i = j then uNextJ else uCurr i) = uCurr i
            simp only [hij, ↓reduceIte]
          rw [hui, sub_self]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      rw [← hdiff, add_sub_cancel]
    have hUHat : fedOGUHat A B p ω η γ lam x₀ iSeq (m + 1) =
        resolvent B lam ((n : ℝ)⁻¹ • ∑ i : Fin n,
          (fedOGX A B p ω η γ lam x₀ iSeq (m + 1) i -
            lam • A i (fedOGX A B p ω η γ lam x₀ iSeq (m + 1) i))) := by
      rw [huHatNext_eq, hUBar]
      congr 2
      exact Finset.sum_congr rfl fun i _ ↦ hU i
    have hUHatPrev : fedOGUHatPrev A B p ω η γ lam x₀ iSeq (m + 1) =
        resolvent B lam ((n : ℝ)⁻¹ • ∑ i : Fin n,
          (fedOGXPrev A B p ω η γ lam x₀ iSeq (m + 1) i -
            lam • A i (fedOGXPrev A B p ω η γ lam x₀ iSeq (m + 1) i))) := by
      rw [fedOGUHatPrev_succ, fedOGXPrev_succ]
      exact ihUHat
    exact ⟨hX, hXPrev, hU, hUBar, hUHat, hUHatPrev⟩

end FedOGEquivalence

/-! ### Federated Weak Minty Condition and Ergodic Convergence -/

section FedWeakMinty

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ} [NeZero n]

/-- Federated weak Minty (star co-hypomonotonicity) assumption on the lifted consensus inclusion
$\mathbf{A} + \mathbf{B} + \partial \delta_{\mathcal{L}}$ at $\mathbf{x}^\star = (x^\star, \dots,
x^\star)$: each $A_i$ is $L$-Lipschitz, $B$ is maximally monotone, $\rho > 0$ satisfies
$8 L \rho \le 1$, and for every consensus point $x \in H$ (i.e. $\mathbf{x} = (x, \dots, x) \in
\mathcal{L} = \mathrm{dom}(\partial \delta_{\mathcal{L}})$), every selection
$u_0 \in (A_0 + n B)(x)$, $u_i = A_i(x)$ ($i \ne 0$), and every zero-sum normal vector $s$
($\sum_i s_i = 0$), the summed lifted weak Minty inequality
$\sum_{i=0}^{n-1} \langle u_i + s_i, x - x^\star \rangle \ge -\rho \sum_{i=0}^{n-1}
\|u_i + s_i\|^2$ holds.
Note that on $\mathcal{L}$, $\sum_i \langle s_i, x - x^\star \rangle = 0$, so this is exactly the
weak Minty condition for $\mathbf{A} + \mathbf{B} + \partial \delta_{\mathcal{L}}$ required in the
proof of Theorem 3 (whereas the un-summed per-coordinate
formulation in  with unconstrained $x_i$ and $s_i$ is vacuous for $n \ge 2$ on any
non-zero Hilbert space; see `Papers/arxiv_2301_03113/README.md`). -/
def IsFedWeakMinty (A : Fin n → H → H) (B : H → Set H) (L ρ : ℝ) (xStar : H) : Prop :=
  (∀ i x y, ‖A i x - A i y‖ ≤ L * ‖x - y‖) ∧ IsMaximalMonotone B ∧ 0 < ρ ∧ 8 * L * ρ ≤ 1 ∧
    ∀ (x : H) (u s : Fin n → H),
      u 0 ∈ opAdd (ofFun (A 0)) (opSmul (n : ℝ) B) x →
      (∀ i : Fin n, i ≠ 0 → u i = A i x) →
      ∑ i : Fin n, s i = 0 →
      -ρ * ∑ i : Fin n, ‖u i + s i‖ ^ 2 ≤ ∑ i : Fin n, ⟪u i + s i, x - xStar⟫_ℝ

/-- Definitional unfolding of `IsFedWeakMinty`. -/
theorem isFedWeakMinty_def (A : Fin n → H → H) (B : H → Set H) (L ρ : ℝ) (xStar : H) :
    IsFedWeakMinty A B L ρ xStar =
      ((∀ i x y, ‖A i x - A i y‖ ≤ L * ‖x - y‖) ∧ IsMaximalMonotone B ∧ 0 < ρ ∧ 8 * L * ρ ≤ 1 ∧
        ∀ (x : H) (u s : Fin n → H),
          u 0 ∈ opAdd (ofFun (A 0)) (opSmul (n : ℝ) B) x →
          (∀ i : Fin n, i ≠ 0 → u i = A i x) →
          ∑ i : Fin n, s i = 0 →
          -ρ * ∑ i : Fin n, ‖u i + s i‖ ^ 2 ≤ ∑ i : Fin n, ⟪u i + s i, x - xStar⟫_ℝ) :=
  by rfl

/-- Characterization of `IsFedWeakMinty`. -/
@[simp, grind =]
theorem isFedWeakMinty_iff {A : Fin n → H → H} {B : H → Set H} {L ρ : ℝ} {xStar : H} :
    IsFedWeakMinty A B L ρ xStar ↔
      (∀ i x y, ‖A i x - A i y‖ ≤ L * ‖x - y‖) ∧ IsMaximalMonotone B ∧ 0 < ρ ∧ 8 * L * ρ ≤ 1 ∧
        ∀ (x : H) (u s : Fin n → H),
          u 0 ∈ opAdd (ofFun (A 0)) (opSmul (n : ℝ) B) x →
          (∀ i : Fin n, i ≠ 0 → u i = A i x) →
          ∑ i : Fin n, s i = 0 →
          -ρ * ∑ i : Fin n, ‖u i + s i‖ ^ 2 ≤ ∑ i : Fin n, ⟪u i + s i, x - xStar⟫_ℝ :=
  Iff.rfl

/-- Under `IsFedWeakMinty A B L ρ xStar`, the lifted consensus inclusion operator
$\mathbf{A} + \mathbf{R}$ satisfies the $\rho$-weak Minty inequality at
$\mathbf{x}^\star = (x^\star, \dots, x^\star)$. -/
theorem IsFedWeakMinty.lifted_weakMinty {A : Fin n → H → H} {B : H → Set H} {L ρ : ℝ} {xStar : H}
    (h : IsFedWeakMinty A B L ρ xStar) :
    ∀ (x v : PiLp 2 (fun _ : Fin n ↦ H)),
      v ∈ opAdd (ofFun (fedLiftedA A)) (liftedR B) x →
        -ρ * ‖v‖ ^ 2 ≤ ⟪v, x - constVec n xStar⟫_ℝ := by
  intro x v hv
  rw [mem_opAdd_iff] at hv
  obtain ⟨a, ha, r, hr, rfl⟩ := hv
  rw [mem_ofFun_iff] at ha
  rw [liftedR_def, mem_opAdd_iff] at hr
  obtain ⟨b, hb, s, hs, rfl⟩ := hr
  rw [mem_liftedB_iff] at hb
  rw [mem_convexNormalCone_consensusSubspace_iff] at hs
  have hxEq : ∀ i : Fin n, x i = x 0 :=
    mem_consensusSubspace_iff_eq_zero.mp hs.1
  let u : Fin n → H := fun i ↦ a i + b i
  have hu0 : u 0 ∈ opAdd (ofFun (A 0)) (opSmul (n : ℝ) B) (x 0) := by
    rw [mem_opAdd_iff]
    refine ⟨a 0, ?_, b 0, ?_, rfl⟩
    · rw [mem_ofFun_iff, ha, fedLiftedA_apply]
    · rw [mem_opSmul_iff]
      exact hb.1
  have hui : ∀ i : Fin n, i ≠ 0 → u i = A i (x 0) := fun i hi ↦ by
    simp only [u, ha, fedLiftedA_apply, hb.2 i hi, add_zero, hxEq i]
  have hsum := h.2.2.2.2 (x 0) u (fun i ↦ s i) hu0 hui hs.2
  have hveq : ∀ i : Fin n, (a + (b + s)) i = u i + s i := fun i ↦ by
    simp only [u, PiLp.add_apply, add_assoc]
  calc -ρ * ‖a + (b + s)‖ ^ 2
      = -ρ * ∑ i : Fin n, ‖u i + s i‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hveq i]
    _ ≤ ∑ i : Fin n, ⟪u i + s i, x 0 - xStar⟫_ℝ := hsum
    _ = ⟪a + (b + s), x - constVec n xStar⟫_ℝ := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hveq i, PiLp.sub_apply, constVec_apply, hxEq i]

/-- When `IsFedWeakMinty A B L ρ xStar` holds with $L > 0$ and
$\underline{\lambda}(L, \rho) \le \lambda \le \overline{\lambda}(L, \rho)$, the federated FBFS
operator `fedFbfsOp A B lam` is star-monotone (`IsWeakMinty ... 0`) at `constVec n xStar`. -/
theorem IsFedWeakMinty.fedFbfsOp_starMonotone [CompleteSpace H] {A : Fin n → H → H}
    {B : H → Set H} {L ρ lam : ℝ} {xStar : H}
    (h : IsFedWeakMinty A B L ρ xStar) (hL : 0 < L)
    (hlamLow : fbfsLambdaMin L ρ ≤ lam) (hlamHigh : lam ≤ fbfsLambdaMax L ρ) :
    IsWeakMinty (fedFbfsOp A B lam) (constVec n xStar) 0 := by
  have hρ : 0 < ρ := h.2.2.1
  have h8 : 8 * L * ρ ≤ 1 := h.2.2.2.1
  have hlam : 0 < lam := (fbfsLambdaMin_pos hL hρ h8).trans_le hlamLow
  have hlamL : lam * L < 1 :=
    (mul_le_mul_of_nonneg_right hlamHigh hL.le).trans_lt (fbfsLambdaMax_mul_lt_one hL hρ)
  have hrhoHat : 0 ≤ (1 - lam * L) / (1 + lam * L) ^ 2 - ρ / lam :=
    fbfsRhoHat_nonneg hL hρ.le h8 hlam hlamLow hlamHigh
  rw [isWeakMinty_iff]
  intro x
  rw [neg_zero, zero_mul, fedFbfsOp_def]
  have hwm := fbfsOp_weakMinty (isMaximalMonotone_liftedR h.2.1)
    (norm_fedLiftedA_sub_le h.1 hL.le) hlam hlamL.le h.lifted_weakMinty x
  exact (mul_nonneg hrhoHat (sq_nonneg _)).trans hwm

end FedWeakMinty

section FedOGConvergence

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {n : ℕ} [NeZero n] {mΩ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {ℱ : MeasureTheory.Filtration ℕ mΩ}

/-- **Ergodic $O(1/K)$ convergence of the Federated Optimistic Gradient (FedOG) algorithm**:
under the federated weak Minty assumption `IsFedWeakMinty A B L ρ xStar` at a solution
$x^\star \in \mathrm{zer}(\frac{1}{n}\sum_i A_i + B)$ with $L > 0$, $\omega > 0$,
$\underline{\lambda}(L, \rho) \le \lambda \le \overline{\lambda}(L, \rho)$,
$0 < \gamma \le \frac{\sqrt{p_{\min}}}{2\omega(1+\lambda L)(2+\lambda L)}$, and
$\gamma < \eta < \gamma(1 + p_{\min}/2)$, the rate constant $\psi = \mathrm{rcogPsi}\, \omega\,
\eta\, \gamma\, 0\, p_{\min}$ is strictly positive and the averaged expected consensus-resolvent
discrepancy obeys
$\frac{1}{K+1}\sum_{k=0}^K \mathbb{E}\big[\sum_i \|x_i^k - \hat{u}^k\|^2\big] \le
\frac{5 n \|x_0 - x^\star\|^2}{2 \psi (1 - L\lambda)^2 (K + 1)}$. -/
theorem fedOG_convergence
    {A : Fin n → H → H} {B : H → Set H} {p : Fin n → ℝ} {iSeq : ℕ → Ω → Fin n}
    {L ρ ω η γ lam : ℝ} {xStar : H}
    (hSamp : IsBlockSampling p iSeq ℱ μ)
    (hxStar : xStar ∈ zeroSet (finiteSumOp (fun i ↦ ofFun (A i)) B))
    (hA3 : IsFedWeakMinty A B L ρ xStar)
    (hL : 0 < L) (hω : 0 < ω)
    (hlamLow : fbfsLambdaMin L ρ ≤ lam) (hlamHigh : lam ≤ fbfsLambdaMax L ρ)
    (hγPos : 0 < γ)
    (hγHigh : γ ≤ Real.sqrt (rcogPMin p) / (2 * ω * ((1 + lam * L) * (2 + lam * L))))
    (hηLow : γ < η) (hηHigh : η < γ * (1 + rcogPMin p / 2))
    (x₀ : H) :
    0 < rcogPsi ω η γ 0 (rcogPMin p) ∧
      ∀ K : ℕ,
        (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∫ ω', (∑ i : Fin n,
              ‖fedOGX A B p ω η γ lam x₀ (fun j ↦ iSeq j ω') k i -
                fedOGUHat A B p ω η γ lam x₀ (fun j ↦ iSeq j ω') k‖ ^ 2) ∂μ ≤
          5 * (n : ℝ) * ‖x₀ - xStar‖ ^ 2 /
            (2 * rcogPsi ω η γ 0 (rcogPMin p) * (1 - L * lam) ^ 2 * (K + 1 : ℝ)) := by
  have hA : ∀ i x y, ‖A i x - A i y‖ ≤ L * ‖x - y‖ := hA3.1
  have hB : IsMaximalMonotone B := hA3.2.1
  have hρ : 0 < ρ := hA3.2.2.1
  have h8 : 8 * L * ρ ≤ 1 := hA3.2.2.2.1
  have hlam : 0 < lam := (fbfsLambdaMin_pos hL hρ h8).trans_le hlamLow
  have hlamL : lam * L < 1 :=
    (mul_le_mul_of_nonneg_right hlamHigh hL.le).trans_lt (fbfsLambdaMax_mul_lt_one hL hρ)
  have hS_zero : fedFbfsOp A B lam (constVec n xStar) = 0 :=
    (fedFbfsOp_eq_zero_iff hB hA hL.le hlam hlamL xStar).mp hxStar
  have hS_lip : ∀ x y, ‖fedFbfsOp A B lam x - fedFbfsOp A B lam y‖ ≤
      ((1 + lam * L) * (2 + lam * L)) * ‖x - y‖ :=
    norm_fedFbfsOp_sub_le hB hA hL.le hlam
  have hLs_pos : 0 < (1 + lam * L) * (2 + lam * L) := by positivity
  have hS_wm : IsWeakMinty (fedFbfsOp A B lam) (constVec n xStar) 0 :=
    hA3.fedFbfsOp_starMonotone hL hlamLow hlamHigh
  have hγLow0 : max 0 (0 : ℝ) / ω < γ := by
    simpa only [max_self, zero_div] using hγPos
  have hηHigh0 : η < γ + (ω * γ - 0) * rcogPMin p / (2 * ω) := by
    have heq : γ + (ω * γ - 0) * rcogPMin p / (2 * ω) = γ * (1 + rcogPMin p / 2) := by
      field_simp [hω.ne']
      ring
    rwa [heq]
  have ⟨hψ_pos, _, hrate⟩ :=
    rcog_convergence_globalLipschitz hSamp hS_zero hS_lip hLs_pos hS_wm hω hγLow0 hγHigh
      hηLow hηHigh0 (constVec n x₀)
  refine ⟨hψ_pos, fun K ↦ ?_⟩
  let uHatOf : PiLp 2 (fun _ : Fin n ↦ H) → H :=
    fun x ↦ resolvent B lam ((n : ℝ)⁻¹ • ∑ j : Fin n, (x j - lam • A j (x j)))
  let disc : PiLp 2 (fun _ : Fin n ↦ H) → ℝ :=
    fun x ↦ ∑ i : Fin n, ‖x i - uHatOf x‖ ^ 2
  have hstep_int : ∀ k : ℕ,
      (1 - lam * L) ^ 2 *
          ∫ ω', (∑ i : Fin n,
            ‖fedOGX A B p ω η γ lam x₀ (fun j ↦ iSeq j ω') k i -
              fedOGUHat A B p ω η γ lam x₀ (fun j ↦ iSeq j ω') k‖ ^ 2) ∂μ ≤
        ∫ ω', ‖fedFbfsOp A B lam
          (rcogSeq (fedFbfsOp A B lam) p ω η γ (constVec n x₀) (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ := by
    intro k
    have hfun_eq :
        (fun ω' ↦ ∑ i : Fin n,
          ‖fedOGX A B p ω η γ lam x₀ (fun j ↦ iSeq j ω') k i -
            fedOGUHat A B p ω η γ lam x₀ (fun j ↦ iSeq j ω') k‖ ^ 2) =
        fun ω' ↦ disc
          (rcogSeq (fedFbfsOp A B lam) p ω η γ (constVec n x₀) (fun j ↦ iSeq j ω') k) := by
      ext ω'
      have heq := fedOG_eq_rcog A B hB p ω η γ hlam x₀ (fun j ↦ iSeq j ω') k
      simp only [disc, uHatOf, heq.1, heq.2.2.2.2.1]
    rw [hfun_eq, ← MeasureTheory.integral_const_mul]
    have hint1 : MeasureTheory.Integrable
        (fun ω' ↦ (1 - lam * L) ^ 2 * disc
          (rcogSeq (fedFbfsOp A B lam) p ω η γ (constVec n x₀) (fun j ↦ iSeq j ω') k)) μ := by
      simp_rw [rcogSeq_def, arcogSeq_def]
      exact hSamp.integrable_of_arcogPair (fedFbfsOp A B lam) ω (fun _ ↦ 0) (fun _ ↦ η)
        (fun _ ↦ γ) (constVec n x₀) k (fun st ↦ (1 - lam * L) ^ 2 * disc st.1)
    have hint2 : MeasureTheory.Integrable
        (fun ω' ↦ ‖fedFbfsOp A B lam
          (rcogSeq (fedFbfsOp A B lam) p ω η γ (constVec n x₀) (fun j ↦ iSeq j ω') k)‖ ^ 2) μ := by
      simp_rw [rcogSeq_def, arcogSeq_def]
      exact hSamp.integrable_of_arcogPair (fedFbfsOp A B lam) ω (fun _ ↦ 0) (fun _ ↦ η)
        (fun _ ↦ γ) (constVec n x₀) k (fun st ↦ ‖fedFbfsOp A B lam st.1‖ ^ 2)
    exact MeasureTheory.integral_mono hint1 hint2 fun ω' ↦
      norm_fedFbfsOp_sq_ge hB hA hlam hlamL.le _
  have hK1 : (0 : ℝ) < (K + 1 : ℝ) := by positivity
  have hfac_pos : 0 < (1 - L * lam) ^ 2 := pow_pos (by linarith) 2
  have hfac_eq : (1 - lam * L) ^ 2 = (1 - L * lam) ^ 2 := by ring
  have havg_le :
      (1 - L * lam) ^ 2 * ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
          ∫ ω', (∑ i : Fin n,
            ‖fedOGX A B p ω η γ lam x₀ (fun j ↦ iSeq j ω') k i -
              fedOGUHat A B p ω η γ lam x₀ (fun j ↦ iSeq j ω') k‖ ^ 2) ∂μ) ≤
        5 * (n : ℝ) * ‖x₀ - xStar‖ ^ 2 / (2 * rcogPsi ω η γ 0 (rcogPMin p) * (K + 1 : ℝ)) := by
    have hnorm0 : ‖constVec n x₀ - constVec n xStar‖ ^ 2 = (n : ℝ) * ‖x₀ - xStar‖ ^ 2 := by
      rw [← constVec_sub, norm_constVec_sq]
    have hsum_le :
        (1 - L * lam) ^ 2 * ∑ k ∈ Finset.range (K + 1),
            ∫ ω', (∑ i : Fin n,
              ‖fedOGX A B p ω η γ lam x₀ (fun j ↦ iSeq j ω') k i -
                fedOGUHat A B p ω η γ lam x₀ (fun j ↦ iSeq j ω') k‖ ^ 2) ∂μ ≤
          ∑ k ∈ Finset.range (K + 1),
            ∫ ω', ‖fedFbfsOp A B lam
              (rcogSeq (fedFbfsOp A B lam) p ω η γ (constVec n x₀)
                (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ := by
      rw [← hfac_eq, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ hstep_int k
    calc (1 - L * lam) ^ 2 * ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∫ ω', (∑ i : Fin n,
              ‖fedOGX A B p ω η γ lam x₀ (fun j ↦ iSeq j ω') k i -
                fedOGUHat A B p ω η γ lam x₀ (fun j ↦ iSeq j ω') k‖ ^ 2) ∂μ)
        = (K + 1 : ℝ)⁻¹ * ((1 - L * lam) ^ 2 * ∑ k ∈ Finset.range (K + 1),
            ∫ ω', (∑ i : Fin n,
              ‖fedOGX A B p ω η γ lam x₀ (fun j ↦ iSeq j ω') k i -
                fedOGUHat A B p ω η γ lam x₀ (fun j ↦ iSeq j ω') k‖ ^ 2) ∂μ) := by ring
      _ ≤ (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∫ ω', ‖fedFbfsOp A B lam
              (rcogSeq (fedFbfsOp A B lam) p ω η γ (constVec n x₀)
                (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hK1.le)
      _ ≤ 5 * ‖constVec n x₀ - constVec n xStar‖ ^ 2 /
            (2 * rcogPsi ω η γ 0 (rcogPMin p) * (K + 1 : ℝ)) := hrate K
      _ = 5 * (n : ℝ) * ‖x₀ - xStar‖ ^ 2 /
            (2 * rcogPsi ω η γ 0 (rcogPMin p) * (K + 1 : ℝ)) := by
          rw [hnorm0]
          ring
  have hdiv := div_le_div_of_nonneg_right havg_le hfac_pos.le
  rw [mul_div_cancel_left₀ _ hfac_pos.ne'] at hdiv
  calc (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
          ∫ ω', (∑ i : Fin n,
            ‖fedOGX A B p ω η γ lam x₀ (fun j ↦ iSeq j ω') k i -
              fedOGUHat A B p ω η γ lam x₀ (fun j ↦ iSeq j ω') k‖ ^ 2) ∂μ
      ≤ (5 * (n : ℝ) * ‖x₀ - xStar‖ ^ 2 /
            (2 * rcogPsi ω η γ 0 (rcogPMin p) * (K + 1 : ℝ))) / (1 - L * lam) ^ 2 := hdiv
    _ = 5 * (n : ℝ) * ‖x₀ - xStar‖ ^ 2 /
          (2 * rcogPsi ω η γ 0 (rcogPMin p) * (1 - L * lam) ^ 2 * (K + 1 : ℝ)) := by
        rw [div_div]
        ring

end FedOGConvergence

end Papers.arxiv_2301_03113
