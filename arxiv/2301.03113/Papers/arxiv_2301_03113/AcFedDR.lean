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
public import Papers.arxiv_2301_03113.AcceleratedKey
public import Papers.arxiv_2301_03113.AcceleratedRates
public import Papers.arxiv_2301_03113.AcceleratedAlmostSure
public import Papers.arxiv_2301_03113.SplittingOperators

import Mathlib.Algebra.Order.Chebyshev

/-!
# Accelerated Federated Douglas-Rachford (AcFedDR) Algorithm and Convergence Rates

This module formalizes the Accelerated Federated Douglas-Rachford (`AcFedDR`) algorithm for
finite-sum maximally monotone inclusions on real Hilbert spaces, its exact algebraic equivalence to
the practical and standard ARCOG methods applied to the federated Douglas-Rachford splitting (DRS)
operator on the consensus reformulation, and the summable, $\mathcal{O}(1/k^2)$, and $o(1/k^2)$
convergence rates in expectation, following Quoc Tran-Dinh and Yang Luo, *Randomized
Block-Coordinate Optimistic Gradient Algorithms for Root-Finding Problems* (`arXiv:2301.03113v5`,
DOI `10.1287/moor.2024.0414`):

- **Federated Douglas-Rachford splitting operator**: `fedDrOp`, together with its coordinatewise
  resolvent formula (`fedDrOp_apply`), $\beta$-cocoercivity and constant-weight cocoercivity
  (`isCocoercive_fedDrOp`, `isWeightedCocoercive_fedDrOp`), finite-sum zero-set characterization
  (`mem_zeroSet_finiteSum_iff_fedDrOp`), squared-residual identity (`sum_norm_dr_residual_sq_eq`),
  and average-resolvent contraction bound (`norm_resolvent_avg_sub_sq_le`).
- **Accelerated Federated Douglas-Rachford (AcFedDR) loop**: `acFedDRRec`, its state accessors
  `acFedDRW`, `acFedDRZ`, `acFedDRWPrev`, `acFedDRZPrev`, `acFedDRWBar`, `acFedDRZBar`,
  `acFedDRUHat`, `acFedDRUHatPrev`, the reconstructed block iterates `acFedDRU`, `acFedDRUPrev`,
  and the exact equivalence theorem `acFedDR_eq_arcog` identifying `AcFedDR` with both practical
  ARCOG and standard ARCOG applied to `fedDrOp`.
- **Summable, $\mathcal{O}(1/k^2)$, $o(1/k^2)$, and almost-sure convergence**:
  `acFedDR_summable_residual`, `acFedDR_tsum_residual_le`, `acFedDR_summable_step`,
  `acFedDR_tsum_step_le`, `acFedDR_rate_residual_bigO`, `acFedDR_rate_step_bigO`,
  `acFedDR_rate_uHat_step_bigO`, `acFedDR_rate_residual_littleO`, `acFedDR_rate_step_littleO`,
  `acFedDR_rate_uHat_step_littleO`, `acFedDR_ae_residual_littleO`, and
  `acFedDR_ae_tendsto_zeroSet`.

## Main declarations

- `fedDrOp`, `fedDrOp_def`, `fedDrOp_apply`, `isCocoercive_fedDrOp`,
  `isWeightedCocoercive_fedDrOp`, `mem_zeroSet_finiteSum_iff_fedDrOp`,
  `sum_norm_dr_residual_sq_eq`, `norm_resolvent_avg_sub_sq_le`
- `acFedDRRec`, `acFedDRRec_def`, `acFedDRRec_zero`, `acFedDRRec_succ`,
  `acFedDRW`, `acFedDRW_def`, `acFedDRW_zero`,
  `acFedDRZ`, `acFedDRZ_def`, `acFedDRZ_zero`,
  `acFedDRWPrev`, `acFedDRWPrev_def`, `acFedDRWPrev_zero`, `acFedDRWPrev_succ`,
  `acFedDRZPrev`, `acFedDRZPrev_def`, `acFedDRZPrev_zero`, `acFedDRZPrev_succ`,
  `acFedDRWBar`, `acFedDRWBar_def`, `acFedDRWBar_zero`,
  `acFedDRZBar`, `acFedDRZBar_def`, `acFedDRZBar_zero`,
  `acFedDRUHat`, `acFedDRUHat_def`, `acFedDRUHat_zero`,
  `acFedDRUHatPrev`, `acFedDRUHatPrev_def`, `acFedDRUHatPrev_zero`, `acFedDRUHatPrev_succ`,
  `acFedDRU`, `acFedDRU_def`, `acFedDRU_zero`,
  `acFedDRUPrev`, `acFedDRUPrev_def`, `acFedDRUPrev_zero`, `acFedDRUPrev_succ`,
  `acFedDR_eq_arcog`
- `acFedDR_summable_residual`, `acFedDR_tsum_residual_le`,
  `acFedDR_summable_step`, `acFedDR_tsum_step_le`,
  `acFedDR_rate_residual_bigO`, `acFedDR_rate_step_bigO`, `acFedDR_rate_uHat_step_bigO`,
  `acFedDR_rate_residual_littleO`, `acFedDR_rate_step_littleO`, `acFedDR_rate_uHat_step_littleO`,
  `acFedDR_ae_residual_littleO`, `acFedDR_ae_tendsto_zeroSet`

## Source correspondence

Anchored to `ARBC_Method_AcceptedVersion.tex`
(`arXiv:2301.03113v5`, DOI `10.1287/moor.2024.0414`):
- , : `fedDrOp`, `fedDrOp_apply`,
  `isCocoercive_fedDrOp`, `isWeightedCocoercive_fedDrOp`, `mem_zeroSet_finiteSum_iff_fedDrOp`,
  `sum_norm_dr_residual_sq_eq`, `norm_resolvent_avg_sub_sq_le`.
- , : `acFedDRRec`, `acFedDRW`, `acFedDRZ`,
  `acFedDRWPrev`, `acFedDRZPrev`, `acFedDRWBar`, `acFedDRZBar`, `acFedDRUHat`, `acFedDRUHatPrev`,
  `acFedDRU`, `acFedDRUPrev`, `acFedDR_eq_arcog`.
- , ,
  , :
  `acFedDR_summable_residual`, `acFedDR_tsum_residual_le`, `acFedDR_summable_step`,
  `acFedDR_tsum_step_le`, `acFedDR_rate_residual_bigO`, `acFedDR_rate_step_bigO`,
  `acFedDR_rate_uHat_step_bigO`, `acFedDR_rate_residual_littleO`, `acFedDR_rate_step_littleO`,
  `acFedDR_rate_uHat_step_littleO`, `acFedDR_ae_residual_littleO`, `acFedDR_ae_tendsto_zeroSet`.

## Formalization notes

- In  (server initialization, line 1476), the pseudocode initializes
  $\bar{z}^0 := 0$ and $\hat{u}^0 = \hat{u}^{-1} := u^0$ while initializing every user at
  $z_i^0 = u^0$ and updating $\bar{z}^{k+1} = \bar{z}^k + \frac{1}{n}\Delta z_{i_k}^k$ and
  $\hat{u}^{k+1} = J_{\beta B}(\bar{z}^{k+1} + c_{k+1}\bar{w}^{k+1})$. To maintain the invariants
  $\bar{z}^k = \frac{1}{n}\sum_i z_i^k$ and $\hat{u}^k = J_{\beta B}(\frac{1}{n}\sum_i u_i^k)$
  required for equivalence with ARCOG on `fedDrOp`, `acFedDRRec` initializes $\bar{z}^0 := u^0$
  and $\hat{u}^0 = \hat{u}^{-1} := J_{\beta B}(u^0)$.
- In  ( and
  , lines 1520–1534), the proof substitutes
  $\|\mathbf{u}^0 - \mathbf{u}^\star\|^2 = n\|u^0 - u^\star\|^2$ as if a root
  $\mathbf{u}^\star \in \mathrm{zer}(\mathbf{G}^\beta)$ were always a constant vector; in general
  $\mathbf{u}^\star = (u_1^\star, \dots, u_n^\star)$ has distinct blocks (when the local operators
  $A_i$ differ), so $\|\mathbf{u}^0 - \mathbf{u}^\star\|^2 = \sum_{i=1}^n \|u^0 - u_i^\star\|^2$
  and the $\hat{u}^{k+1} - \hat{u}^k$ rate carries the factor $\frac{1}{n}\sum_{i=1}^n
  \|u^0 - u_i^\star\|^2$. Furthermore, with the shifted schedule $t_k = (k + 2\nu + 1)/\nu$
  ($\nu > 3$), `acFedDR_tsum_step_le` carries the exact weight $(k + \nu + 2)$.
  See `Papers/arxiv_2301_03113/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2301_03113

open MonotoneOperator VariationalAnalysis
open scoped InnerProductSpace MeasureTheory

/-! ### Federated Douglas-Rachford Splitting Operator -/

section FederatedDR

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ} [NeZero n]

/-- Federated Douglas-Rachford splitting (DRS) operator
$\mathbf{G}^\beta = \mathrm{drOp}(\mathbf{A}, \mathbf{R}, \beta)$ on the consensus product space
`PiLp 2 (fun _ : Fin n ↦ H)`, where $\mathbf{A} = \mathrm{prodOp}\, A$ and
$\mathbf{R} = \mathrm{liftedR}\, B$. -/
noncomputable def fedDrOp (A : Fin n → H → Set H) (B : H → Set H) (β : ℝ) :
    PiLp 2 (fun _ : Fin n ↦ H) → PiLp 2 (fun _ : Fin n ↦ H) :=
  drOp (prodOp A) (liftedR B) β

/-- Definitional unfolding of `fedDrOp`. -/
theorem fedDrOp_def (A : Fin n → H → Set H) (B : H → Set H) (β : ℝ) :
    fedDrOp A B β = drOp (prodOp A) (liftedR B) β := by
  rfl

/-- Explicit coordinatewise formula for `fedDrOp` when each $A_i$ and $B$ are maximally monotone
and $\beta > 0$: letting $\hat{u} = J_{\beta B}(\frac{1}{n}\sum_j u_j)$, each block evaluates to
$\beta^{-1}(\hat{u} - J_{\beta A_i}(2\hat{u} - u_i))$. -/
theorem fedDrOp_apply [CompleteSpace H] {A : Fin n → H → Set H} {B : H → Set H}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B) {β : ℝ} (hβ : 0 < β)
    (u : PiLp 2 (fun _ : Fin n ↦ H)) (i : Fin n) :
    fedDrOp A B β u i =
      β⁻¹ • (resolvent B β ((n : ℝ)⁻¹ • ∑ j : Fin n, u j) -
        resolvent (A i) β (2 • resolvent B β ((n : ℝ)⁻¹ • ∑ j : Fin n, u j) - u i)) := by
  rw [fedDrOp_def]
  exact drOp_fed_apply hA hB hβ u i

/-- For maximally monotone $A_i$ ($i \in \mathrm{Fin}\, n$) and $B$ on a real Hilbert space and
$\beta > 0$, `fedDrOp A B β` is $\beta$-cocoercive. -/
theorem isCocoercive_fedDrOp [CompleteSpace H] {A : Fin n → H → Set H} {B : H → Set H}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B) {β : ℝ} (hβ : 0 < β) :
    IsCocoercive β (fedDrOp A B β) := by
  rw [fedDrOp_def]
  exact isCocoercive_drOp (IsMaximalMonotone.prodOp hA) (isMaximalMonotone_liftedR hB) hβ

/-- For maximally monotone $A_i$ and $B$ on a real Hilbert space and $\beta > 0$, `fedDrOp A B β`
is weighted cocoercive with constant block weights $\bar{\beta}_i = \beta$. -/
theorem isWeightedCocoercive_fedDrOp [CompleteSpace H] {A : Fin n → H → Set H} {B : H → Set H}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B) {β : ℝ} (hβ : 0 < β) :
    IsWeightedCocoercive (fedDrOp A B β) (fun _ ↦ β) :=
  isWeightedCocoercive_const_iff_isCocoercive.mpr (isCocoercive_fedDrOp hA hB hβ)

/-- Zero-set equivalence for the federated Douglas-Rachford operator: when each $A_i$ and $B$ are
maximally monotone and $\beta > 0$, a point $x^\star$ belongs to
$\mathrm{zer}(\frac{1}{n}\sum_i A_i + B)$ iff there exists $\mathbf{u}^\star$ with
`fedDrOp A B β uStar = 0` and $x^\star = J_{\beta B}(\frac{1}{n}\sum_i u_i^\star)$. -/
theorem mem_zeroSet_finiteSum_iff_fedDrOp [CompleteSpace H] {A : Fin n → H → Set H} {B : H → Set H}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B) {β : ℝ} (hβ : 0 < β)
    (xStar : H) :
    xStar ∈ zeroSet (finiteSumOp A B) ↔
      ∃ uStar : PiLp 2 (fun _ : Fin n ↦ H),
        fedDrOp A B β uStar = 0 ∧
          xStar = resolvent B β ((n : ℝ)⁻¹ • ∑ i : Fin n, uStar i) := by
  rw [mem_zeroSet_finiteSum_iff_lifted,
    mem_zeroSet_add_iff_drOp (IsMaximalMonotone.prodOp hA) (isMaximalMonotone_liftedR hB) hβ]
  constructor
  · rintro ⟨uStar, hzero, hres⟩
    refine ⟨uStar, hzero, ?_⟩
    rw [resolvent_liftedR_eq hB hβ uStar] at hres
    simpa only [constVec_apply] using congrFun (congrArg WithLp.ofLp hres) 0
  · rintro ⟨uStar, hzero, hx⟩
    refine ⟨uStar, hzero, ?_⟩
    rw [resolvent_liftedR_eq hB hβ uStar, hx]

/-- Squared-residual identity relating the summed local Douglas-Rachford residuals
$\sum_i \|\hat{u} - J_{\beta A_i}(2\hat{u} - u_i)\|^2$ to
$\beta^2 \|\mathbf{G}^\beta \mathbf{u}\|^2$ for maximally monotone $A_i, B$ and $\beta > 0$. -/
theorem sum_norm_dr_residual_sq_eq [CompleteSpace H] {A : Fin n → H → Set H} {B : H → Set H}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B) {β : ℝ} (hβ : 0 < β)
    (u : PiLp 2 (fun _ : Fin n ↦ H)) :
    ∑ i : Fin n,
        ‖resolvent B β ((n : ℝ)⁻¹ • ∑ j : Fin n, u j) -
          resolvent (A i) β (2 • resolvent B β ((n : ℝ)⁻¹ • ∑ j : Fin n, u j) - u i)‖ ^ 2 =
      β ^ 2 * ‖fedDrOp A B β u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fedDrOp_apply hA hB hβ u i, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le), mul_pow]
  field_simp [hβ.ne']

/-- Average-resolvent contraction bound: when $B$ is maximally monotone and $\beta > 0$,
$\|J_{\beta B}(\frac{1}{n}\sum_i u_i) - J_{\beta B}(\frac{1}{n}\sum_i v_i)\|^2 \le
\frac{1}{n}\sum_i \|u_i - v_i\|^2$. -/
theorem norm_resolvent_avg_sub_sq_le [CompleteSpace H] {B : H → Set H}
    (hB : IsMaximalMonotone B) {β : ℝ} (hβ : 0 < β)
    (u v : PiLp 2 (fun _ : Fin n ↦ H)) :
    ‖resolvent B β ((n : ℝ)⁻¹ • ∑ i : Fin n, u i) -
        resolvent B β ((n : ℝ)⁻¹ • ∑ i : Fin n, v i)‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i - v i‖ ^ 2 := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hlip : ‖resolvent B β ((n : ℝ)⁻¹ • ∑ i : Fin n, u i) -
        resolvent B β ((n : ℝ)⁻¹ • ∑ i : Fin n, v i)‖ ≤
      ‖((n : ℝ)⁻¹ • ∑ i : Fin n, u i) - ((n : ℝ)⁻¹ • ∑ i : Fin n, v i)‖ := by
    have h1 := (hB.isFirmlyNonexpansive_resolvent hβ).lipschitzWith_one.dist_le_mul
      ((n : ℝ)⁻¹ • ∑ i : Fin n, u i) ((n : ℝ)⁻¹ • ∑ i : Fin n, v i)
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using h1
  have hdiff : ((n : ℝ)⁻¹ • ∑ i : Fin n, u i) - ((n : ℝ)⁻¹ • ∑ i : Fin n, v i) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (u i - v i) := by
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  have htri : ‖∑ i : Fin n, (u i - v i)‖ ≤ ∑ i : Fin n, ‖u i - v i‖ :=
    norm_sum_le Finset.univ fun i ↦ u i - v i
  have hcs : (∑ i : Fin n, ‖u i - v i‖) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖u i - v i‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n ↦ ‖u i - v i‖)
    simpa only [Finset.card_fin] using h
  have hsum_sq : ‖∑ i : Fin n, (u i - v i)‖ ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖u i - v i‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  calc ‖resolvent B β ((n : ℝ)⁻¹ • ∑ i : Fin n, u i) -
          resolvent B β ((n : ℝ)⁻¹ • ∑ i : Fin n, v i)‖ ^ 2
      ≤ ‖((n : ℝ)⁻¹ • ∑ i : Fin n, u i) - ((n : ℝ)⁻¹ • ∑ i : Fin n, v i)‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlip 2
    _ = ((n : ℝ)⁻¹) ^ 2 * ‖∑ i : Fin n, (u i - v i)‖ ^ 2 := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnPos.le), mul_pow]
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖u i - v i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i - v i‖ ^ 2 := by
        field_simp [hnPos.ne']

end FederatedDR

/-! ### Accelerated Federated Douglas-Rachford (AcFedDR) Algorithm -/

section AcFedDRRecurrence

variable {H : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
  (A : Fin n → H → Set H) (B : H → Set H) (p : Fin n → ℝ) (ω β : ℝ)
  (θ η γ : ℕ → ℝ) (u₀ : H) (iSeq : ℕ → Fin n)

/-- Recursive state tuple
$(((\mathbf{w}^k, \mathbf{z}^k), (\mathbf{w}^{k-1}, \mathbf{z}^{k-1})),
(\bar{w}^k, \bar{z}^k, \hat{u}^k, \hat{u}^{k-1}))$ of the Accelerated Federated Douglas-Rachford
(`AcFedDR`) algorithm with server averages initialized at $\bar{w}^0 = 0$, $\bar{z}^0 = u_0$, and
$\hat{u}^0 = \hat{u}^{-1} = J_{\beta B}(u_0)$. -/
noncomputable def acFedDRRec :
    ℕ → ((PiLp 2 (fun _ : Fin n ↦ H) × PiLp 2 (fun _ : Fin n ↦ H)) ×
          (PiLp 2 (fun _ : Fin n ↦ H) × PiLp 2 (fun _ : Fin n ↦ H))) ×
        (H × H × H × H)
  | 0 =>
    let wInit : PiLp 2 (fun _ : Fin n ↦ H) := 0
    let zInit : PiLp 2 (fun _ : Fin n ↦ H) := constVec n u₀
    let uHatInit : H := resolvent B β u₀
    (((wInit, zInit), (wInit, zInit)), (0, u₀, uHatInit, uHatInit))
  | k + 1 =>
    let st := acFedDRRec k
    let wCurr := st.1.1.1
    let zCurr := st.1.1.2
    let wPrev := st.1.2.1
    let zPrev := st.1.2.2
    let wBarCurr := st.2.1
    let zBarCurr := st.2.2.1
    let uHatCurr := st.2.2.2.1
    let uHatPrev := st.2.2.2.2
    let j := iSeq k
    let dPrevJ : H :=
      uHatPrev - resolvent (A j) β (2 • uHatPrev - (zPrev j + cPrev θ k • wPrev j))
    let dCurrJ : H :=
      uHatCurr - resolvent (A j) β (2 • uHatCurr - (zCurr j + cSeq θ k • wCurr j))
    let dw : H := -(ω / (β * tauSeq θ (k + 1) * p j)) • (η k • dCurrJ - γ k • dPrevJ)
    let dz : H := (ω * cSeq θ k / (β * tauSeq θ (k + 1) * p j)) • (η k • dCurrJ - γ k • dPrevJ)
    let wNext : PiLp 2 (fun _ : Fin n ↦ H) :=
      WithLp.toLp 2 (fun i ↦ if i = j then wCurr j + dw else wCurr i)
    let zNext : PiLp 2 (fun _ : Fin n ↦ H) :=
      WithLp.toLp 2 (fun i ↦ if i = j then zCurr j + dz else zCurr i)
    let wBarNext : H := wBarCurr + (n : ℝ)⁻¹ • dw
    let zBarNext : H := zBarCurr + (n : ℝ)⁻¹ • dz
    let uHatNext : H := resolvent B β (zBarNext + cSeq θ (k + 1) • wBarNext)
    (((wNext, zNext), (wCurr, zCurr)), (wBarNext, zBarNext, uHatNext, uHatCurr))

/-- Stepwise definitional equation for `acFedDRRec`. -/
theorem acFedDRRec_def :
    ∀ k : ℕ,
      acFedDRRec A B p ω β θ η γ u₀ iSeq k =
        match k with
        | 0 =>
          let wInit : PiLp 2 (fun _ : Fin n ↦ H) := 0
          let zInit : PiLp 2 (fun _ : Fin n ↦ H) := constVec n u₀
          let uHatInit : H := resolvent B β u₀
          (((wInit, zInit), (wInit, zInit)), (0, u₀, uHatInit, uHatInit))
        | m + 1 =>
          let st := acFedDRRec A B p ω β θ η γ u₀ iSeq m
          let wCurr := st.1.1.1
          let zCurr := st.1.1.2
          let wPrev := st.1.2.1
          let zPrev := st.1.2.2
          let wBarCurr := st.2.1
          let zBarCurr := st.2.2.1
          let uHatCurr := st.2.2.2.1
          let uHatPrev := st.2.2.2.2
          let j := iSeq m
          let dPrevJ : H :=
            uHatPrev - resolvent (A j) β (2 • uHatPrev - (zPrev j + cPrev θ m • wPrev j))
          let dCurrJ : H :=
            uHatCurr - resolvent (A j) β (2 • uHatCurr - (zCurr j + cSeq θ m • wCurr j))
          let dw : H := -(ω / (β * tauSeq θ (m + 1) * p j)) • (η m • dCurrJ - γ m • dPrevJ)
          let dz : H :=
            (ω * cSeq θ m / (β * tauSeq θ (m + 1) * p j)) • (η m • dCurrJ - γ m • dPrevJ)
          let wNext : PiLp 2 (fun _ : Fin n ↦ H) :=
            WithLp.toLp 2 (fun i ↦ if i = j then wCurr j + dw else wCurr i)
          let zNext : PiLp 2 (fun _ : Fin n ↦ H) :=
            WithLp.toLp 2 (fun i ↦ if i = j then zCurr j + dz else zCurr i)
          let wBarNext : H := wBarCurr + (n : ℝ)⁻¹ • dw
          let zBarNext : H := zBarCurr + (n : ℝ)⁻¹ • dz
          let uHatNext : H := resolvent B β (zBarNext + cSeq θ (m + 1) • wBarNext)
          (((wNext, zNext), (wCurr, zCurr)), (wBarNext, zBarNext, uHatNext, uHatCurr))
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial state of `acFedDRRec` at iteration `0`. -/
@[simp, grind =]
theorem acFedDRRec_zero :
    acFedDRRec A B p ω β θ η γ u₀ iSeq 0 =
      (((0, constVec n u₀), (0, constVec n u₀)),
        (0, u₀, resolvent B β u₀, resolvent B β u₀)) := by
  rfl

/-- One-step recurrence of `acFedDRRec` at iteration `k + 1`. -/
@[simp, grind =]
theorem acFedDRRec_succ (k : ℕ) :
    acFedDRRec A B p ω β θ η γ u₀ iSeq (k + 1) =
      let st := acFedDRRec A B p ω β θ η γ u₀ iSeq k
      let wCurr := st.1.1.1
      let zCurr := st.1.1.2
      let wPrev := st.1.2.1
      let zPrev := st.1.2.2
      let wBarCurr := st.2.1
      let zBarCurr := st.2.2.1
      let uHatCurr := st.2.2.2.1
      let uHatPrev := st.2.2.2.2
      let j := iSeq k
      let dPrevJ : H :=
        uHatPrev - resolvent (A j) β (2 • uHatPrev - (zPrev j + cPrev θ k • wPrev j))
      let dCurrJ : H :=
        uHatCurr - resolvent (A j) β (2 • uHatCurr - (zCurr j + cSeq θ k • wCurr j))
      let dw : H := -(ω / (β * tauSeq θ (k + 1) * p j)) • (η k • dCurrJ - γ k • dPrevJ)
      let dz : H := (ω * cSeq θ k / (β * tauSeq θ (k + 1) * p j)) • (η k • dCurrJ - γ k • dPrevJ)
      let wNext : PiLp 2 (fun _ : Fin n ↦ H) :=
        WithLp.toLp 2 (fun i ↦ if i = j then wCurr j + dw else wCurr i)
      let zNext : PiLp 2 (fun _ : Fin n ↦ H) :=
        WithLp.toLp 2 (fun i ↦ if i = j then zCurr j + dz else zCurr i)
      let wBarNext : H := wBarCurr + (n : ℝ)⁻¹ • dw
      let zBarNext : H := zBarCurr + (n : ℝ)⁻¹ • dz
      let uHatNext : H := resolvent B β (zBarNext + cSeq θ (k + 1) • wBarNext)
      (((wNext, zNext), (wCurr, zCurr)), (wBarNext, zBarNext, uHatNext, uHatCurr)) := by
  rfl

/-- Current momentum vector $\mathbf{w}^k$ of `AcFedDR`. -/
noncomputable def acFedDRW (k : ℕ) : PiLp 2 (fun _ : Fin n ↦ H) :=
  (acFedDRRec A B p ω β θ η γ u₀ iSeq k).1.1.1

/-- Definitional unfolding of `acFedDRW`. -/
theorem acFedDRW_def (k : ℕ) :
    acFedDRW A B p ω β θ η γ u₀ iSeq k = (acFedDRRec A B p ω β θ η γ u₀ iSeq k).1.1.1 := by
  rfl

/-- Initial value `acFedDRW ... 0 = 0`. -/
@[simp, grind =]
theorem acFedDRW_zero : acFedDRW A B p ω β θ η γ u₀ iSeq 0 = 0 := by
  rfl

/-- Current base vector $\mathbf{z}^k$ of `AcFedDR`. -/
noncomputable def acFedDRZ (k : ℕ) : PiLp 2 (fun _ : Fin n ↦ H) :=
  (acFedDRRec A B p ω β θ η γ u₀ iSeq k).1.1.2

/-- Definitional unfolding of `acFedDRZ`. -/
theorem acFedDRZ_def (k : ℕ) :
    acFedDRZ A B p ω β θ η γ u₀ iSeq k = (acFedDRRec A B p ω β θ η γ u₀ iSeq k).1.1.2 := by
  rfl

/-- Initial value `acFedDRZ ... 0 = constVec n u₀`. -/
@[simp, grind =]
theorem acFedDRZ_zero : acFedDRZ A B p ω β θ η γ u₀ iSeq 0 = constVec n u₀ := by
  rfl

/-- Previous momentum vector $\mathbf{w}^{k-1}$ of `AcFedDR`. -/
noncomputable def acFedDRWPrev (k : ℕ) : PiLp 2 (fun _ : Fin n ↦ H) :=
  (acFedDRRec A B p ω β θ η γ u₀ iSeq k).1.2.1

/-- Definitional unfolding of `acFedDRWPrev`. -/
theorem acFedDRWPrev_def (k : ℕ) :
    acFedDRWPrev A B p ω β θ η γ u₀ iSeq k = (acFedDRRec A B p ω β θ η γ u₀ iSeq k).1.2.1 := by
  rfl

/-- Initial value `acFedDRWPrev ... 0 = 0`. -/
@[simp, grind =]
theorem acFedDRWPrev_zero : acFedDRWPrev A B p ω β θ η γ u₀ iSeq 0 = 0 := by
  rfl

/-- One-step shift `acFedDRWPrev ... (k + 1) = acFedDRW ... k`. -/
@[simp, grind =]
theorem acFedDRWPrev_succ (k : ℕ) :
    acFedDRWPrev A B p ω β θ η γ u₀ iSeq (k + 1) = acFedDRW A B p ω β θ η γ u₀ iSeq k := by
  rfl

/-- Previous base vector $\mathbf{z}^{k-1}$ of `AcFedDR`. -/
noncomputable def acFedDRZPrev (k : ℕ) : PiLp 2 (fun _ : Fin n ↦ H) :=
  (acFedDRRec A B p ω β θ η γ u₀ iSeq k).1.2.2

/-- Definitional unfolding of `acFedDRZPrev`. -/
theorem acFedDRZPrev_def (k : ℕ) :
    acFedDRZPrev A B p ω β θ η γ u₀ iSeq k = (acFedDRRec A B p ω β θ η γ u₀ iSeq k).1.2.2 := by
  rfl

/-- Initial value `acFedDRZPrev ... 0 = constVec n u₀`. -/
@[simp, grind =]
theorem acFedDRZPrev_zero : acFedDRZPrev A B p ω β θ η γ u₀ iSeq 0 = constVec n u₀ := by
  rfl

/-- One-step shift `acFedDRZPrev ... (k + 1) = acFedDRZ ... k`. -/
@[simp, grind =]
theorem acFedDRZPrev_succ (k : ℕ) :
    acFedDRZPrev A B p ω β θ η γ u₀ iSeq (k + 1) = acFedDRZ A B p ω β θ η γ u₀ iSeq k := by
  rfl

/-- Server incremental average $\bar{w}^k$ of `AcFedDR`. -/
noncomputable def acFedDRWBar (k : ℕ) : H :=
  (acFedDRRec A B p ω β θ η γ u₀ iSeq k).2.1

/-- Definitional unfolding of `acFedDRWBar`. -/
theorem acFedDRWBar_def (k : ℕ) :
    acFedDRWBar A B p ω β θ η γ u₀ iSeq k = (acFedDRRec A B p ω β θ η γ u₀ iSeq k).2.1 := by
  rfl

/-- Initial value `acFedDRWBar ... 0 = 0`. -/
@[simp, grind =]
theorem acFedDRWBar_zero : acFedDRWBar A B p ω β θ η γ u₀ iSeq 0 = 0 := by
  rfl

/-- Server incremental average $\bar{z}^k$ of `AcFedDR`. -/
noncomputable def acFedDRZBar (k : ℕ) : H :=
  (acFedDRRec A B p ω β θ η γ u₀ iSeq k).2.2.1

/-- Definitional unfolding of `acFedDRZBar`. -/
theorem acFedDRZBar_def (k : ℕ) :
    acFedDRZBar A B p ω β θ η γ u₀ iSeq k = (acFedDRRec A B p ω β θ η γ u₀ iSeq k).2.2.1 := by
  rfl

/-- Initial value `acFedDRZBar ... 0 = u₀`. -/
@[simp, grind =]
theorem acFedDRZBar_zero : acFedDRZBar A B p ω β θ η γ u₀ iSeq 0 = u₀ := by
  rfl

/-- Current server resolvent iterate $\hat{u}^k$ of `AcFedDR`. -/
noncomputable def acFedDRUHat (k : ℕ) : H :=
  (acFedDRRec A B p ω β θ η γ u₀ iSeq k).2.2.2.1

/-- Definitional unfolding of `acFedDRUHat`. -/
theorem acFedDRUHat_def (k : ℕ) :
    acFedDRUHat A B p ω β θ η γ u₀ iSeq k = (acFedDRRec A B p ω β θ η γ u₀ iSeq k).2.2.2.1 := by
  rfl

/-- Initial value `acFedDRUHat ... 0 = resolvent B β u₀`. -/
@[simp, grind =]
theorem acFedDRUHat_zero : acFedDRUHat A B p ω β θ η γ u₀ iSeq 0 = resolvent B β u₀ := by
  rfl

/-- Previous server resolvent iterate $\hat{u}^{k-1}$ of `AcFedDR`. -/
noncomputable def acFedDRUHatPrev (k : ℕ) : H :=
  (acFedDRRec A B p ω β θ η γ u₀ iSeq k).2.2.2.2

/-- Definitional unfolding of `acFedDRUHatPrev`. -/
theorem acFedDRUHatPrev_def (k : ℕ) :
    acFedDRUHatPrev A B p ω β θ η γ u₀ iSeq k =
      (acFedDRRec A B p ω β θ η γ u₀ iSeq k).2.2.2.2 := by
  rfl

/-- Initial value `acFedDRUHatPrev ... 0 = resolvent B β u₀`. -/
@[simp, grind =]
theorem acFedDRUHatPrev_zero : acFedDRUHatPrev A B p ω β θ η γ u₀ iSeq 0 = resolvent B β u₀ := by
  rfl

/-- One-step shift `acFedDRUHatPrev ... (k + 1) = acFedDRUHat ... k`. -/
@[simp, grind =]
theorem acFedDRUHatPrev_succ (k : ℕ) :
    acFedDRUHatPrev A B p ω β θ η γ u₀ iSeq (k + 1) =
      acFedDRUHat A B p ω β θ η γ u₀ iSeq k := by
  rfl

/-- Reconstructed current block iterate $\mathbf{u}^k = \mathbf{z}^k + c_k \mathbf{w}^k$ of
`AcFedDR`. -/
noncomputable def acFedDRU (k : ℕ) : PiLp 2 (fun _ : Fin n ↦ H) :=
  acFedDRZ A B p ω β θ η γ u₀ iSeq k + cSeq θ k • acFedDRW A B p ω β θ η γ u₀ iSeq k

/-- Definitional unfolding of `acFedDRU`. -/
theorem acFedDRU_def (k : ℕ) :
    acFedDRU A B p ω β θ η γ u₀ iSeq k =
      acFedDRZ A B p ω β θ η γ u₀ iSeq k + cSeq θ k • acFedDRW A B p ω β θ η γ u₀ iSeq k := by
  rfl

/-- Initial value `acFedDRU ... 0 = constVec n u₀`. -/
@[simp, grind =]
theorem acFedDRU_zero : acFedDRU A B p ω β θ η γ u₀ iSeq 0 = constVec n u₀ := by
  simp only [acFedDRU_def, acFedDRZ_zero, acFedDRW_zero, cSeq_zero, zero_smul, add_zero]

/-- Reconstructed previous block iterate $\mathbf{u}^{k-1} = \mathbf{z}^{k-1} +
c_{k-1} \mathbf{w}^{k-1}$ of `AcFedDR`. -/
noncomputable def acFedDRUPrev (k : ℕ) : PiLp 2 (fun _ : Fin n ↦ H) :=
  acFedDRZPrev A B p ω β θ η γ u₀ iSeq k + cPrev θ k • acFedDRWPrev A B p ω β θ η γ u₀ iSeq k

/-- Definitional unfolding of `acFedDRUPrev`. -/
theorem acFedDRUPrev_def (k : ℕ) :
    acFedDRUPrev A B p ω β θ η γ u₀ iSeq k =
      acFedDRZPrev A B p ω β θ η γ u₀ iSeq k +
        cPrev θ k • acFedDRWPrev A B p ω β θ η γ u₀ iSeq k := by
  rfl

/-- Initial value `acFedDRUPrev ... 0 = constVec n u₀`. -/
@[simp, grind =]
theorem acFedDRUPrev_zero : acFedDRUPrev A B p ω β θ η γ u₀ iSeq 0 = constVec n u₀ := by
  simp only [acFedDRUPrev_def, acFedDRZPrev_zero, acFedDRWPrev_zero, cPrev_zero, zero_smul,
    add_zero]

/-- One-step shift `acFedDRUPrev ... (k + 1) = acFedDRU ... k`. -/
@[simp, grind =]
theorem acFedDRUPrev_succ (k : ℕ) :
    acFedDRUPrev A B p ω β θ η γ u₀ iSeq (k + 1) = acFedDRU A B p ω β θ η γ u₀ iSeq k := by
  simp only [acFedDRUPrev_def, acFedDRU_def, acFedDRZPrev_succ, acFedDRWPrev_succ, cPrev_succ]

end AcFedDRRecurrence

section AcFedDREquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {n : ℕ} [NeZero n]

omit [InnerProductSpace ℝ H] [CompleteSpace H] [NeZero n] in
private lemma sum_single_update (v : PiLp 2 (fun _ : Fin n ↦ H)) (j : Fin n) (δ : H) :
    ∑ i : Fin n, (WithLp.toLp 2 (fun i ↦ if i = j then v j + δ else v i)) i =
      (∑ i : Fin n, v i) + δ := by
  have hdiff : ∑ i : Fin n,
        ((WithLp.toLp 2 (fun i ↦ if i = j then v j + δ else v i)) i - v i) = δ := by
    rw [Finset.sum_eq_single j]
    · change (if j = j then v j + δ else v j) - v j = δ
      simp only [↓reduceIte, add_sub_cancel_left]
    · intro i _ hij
      change (if i = j then v j + δ else v i) - v i = 0
      simp only [hij, ↓reduceIte, sub_self]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [Finset.sum_sub_distrib] at hdiff
  exact eq_add_of_sub_eq' hdiff

private lemma acFedDR_eq_practical (A : Fin n → H → Set H) (B : H → Set H)
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B)
    (p : Fin n → ℝ) (ω : ℝ) {β : ℝ} (hβ : 0 < β) (θ η γ : ℕ → ℝ)
    (u₀ : H) (iSeq : ℕ → Fin n) (k : ℕ) :
    (acFedDRRec A B p ω β θ η γ u₀ iSeq k).1 =
        arcogPracticalRec (fedDrOp A B β) p ω θ η γ (constVec n u₀) iSeq k ∧
      acFedDRWBar A B p ω β θ η γ u₀ iSeq k =
        (n : ℝ)⁻¹ • ∑ i : Fin n, acFedDRW A B p ω β θ η γ u₀ iSeq k i ∧
      acFedDRZBar A B p ω β θ η γ u₀ iSeq k =
        (n : ℝ)⁻¹ • ∑ i : Fin n, acFedDRZ A B p ω β θ η γ u₀ iSeq k i ∧
      acFedDRUHat A B p ω β θ η γ u₀ iSeq k =
        resolvent B β ((n : ℝ)⁻¹ • ∑ i : Fin n, acFedDRU A B p ω β θ η γ u₀ iSeq k i) ∧
      acFedDRUHatPrev A B p ω β θ η γ u₀ iSeq k =
        resolvent B β ((n : ℝ)⁻¹ • ∑ i : Fin n, acFedDRUPrev A B p ω β θ η γ u₀ iSeq k i) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have havgConst : (n : ℝ)⁻¹ • ∑ _i : Fin n, u₀ = u₀ := by
    rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ n u₀, inv_smul_smul₀ hn]
  induction k with
  | zero =>
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simp only [acFedDRWBar_zero, acFedDRW_zero, PiLp.zero_apply, Finset.sum_const_zero, smul_zero]
    · simp only [acFedDRZBar_zero, acFedDRZ_zero, constVec_apply, havgConst]
    · simp only [acFedDRUHat_zero, acFedDRU_zero, constVec_apply, havgConst]
    · simp only [acFedDRUHatPrev_zero, acFedDRUPrev_zero, constVec_apply, havgConst]
  | succ m ih =>
    obtain ⟨ihRec, ihWBar, ihZBar, ihUHat, ihUHatPrev⟩ := ih
    set wCurr := acFedDRW A B p ω β θ η γ u₀ iSeq m
    set zCurr := acFedDRZ A B p ω β θ η γ u₀ iSeq m
    set wPrev := acFedDRWPrev A B p ω β θ η γ u₀ iSeq m
    set zPrev := acFedDRZPrev A B p ω β θ η γ u₀ iSeq m
    set uCurr := acFedDRU A B p ω β θ η γ u₀ iSeq m
    set uPrev := acFedDRUPrev A B p ω β θ η γ u₀ iSeq m
    set wBarCurr := acFedDRWBar A B p ω β θ η γ u₀ iSeq m
    set zBarCurr := acFedDRZBar A B p ω β θ η γ u₀ iSeq m
    set uHatCurr := acFedDRUHat A B p ω β θ η γ u₀ iSeq m
    set uHatPrev := acFedDRUHatPrev A B p ω β θ η γ u₀ iSeq m
    set j := iSeq m
    set dPrevJ : H :=
      uHatPrev - resolvent (A j) β (2 • uHatPrev - (zPrev j + cPrev θ m • wPrev j))
    set dCurrJ : H :=
      uHatCurr - resolvent (A j) β (2 • uHatCurr - (zCurr j + cSeq θ m • wCurr j))
    set dw : H := -(ω / (β * tauSeq θ (m + 1) * p j)) • (η m • dCurrJ - γ m • dPrevJ)
    set dz : H :=
      (ω * cSeq θ m / (β * tauSeq θ (m + 1) * p j)) • (η m • dCurrJ - γ m • dPrevJ)
    set wNext : PiLp 2 (fun _ : Fin n ↦ H) :=
      WithLp.toLp 2 (fun i ↦ if i = j then wCurr j + dw else wCurr i)
    set zNext : PiLp 2 (fun _ : Fin n ↦ H) :=
      WithLp.toLp 2 (fun i ↦ if i = j then zCurr j + dz else zCurr i)
    set dG : PiLp 2 (fun _ : Fin n ↦ H) :=
      η m • fedDrOp A B β uCurr - γ m • fedDrOp A B β uPrev
    have hGC : fedDrOp A B β uCurr j = β⁻¹ • dCurrJ := by
      rw [fedDrOp_apply hA hB hβ uCurr j, ← ihUHat]
      simp only [dCurrJ, uCurr, acFedDRU_def, PiLp.add_apply, PiLp.smul_apply, zCurr, wCurr]
    have hGP : fedDrOp A B β uPrev j = β⁻¹ • dPrevJ := by
      rw [fedDrOp_apply hA hB hβ uPrev j, ← ihUHatPrev]
      simp only [dPrevJ, uPrev, acFedDRUPrev_def, PiLp.add_apply, PiLp.smul_apply, zPrev, wPrev]
    have hdG_j : dG j = β⁻¹ • (η m • dCurrJ - γ m • dPrevJ) := by
      simp only [dG, PiLp.sub_apply, PiLp.smul_apply, hGC, hGP, smul_sub, smul_comm β⁻¹]
    have hdw_eq : dw = -(ω / (p j * tauSeq θ (m + 1))) • dG j := by
      rw [hdG_j, neg_smul, smul_smul]
      change -(ω / (β * tauSeq θ (m + 1) * p j)) • (η m • dCurrJ - γ m • dPrevJ) =
        -((ω / (p j * tauSeq θ (m + 1)) * β⁻¹) • (η m • dCurrJ - γ m • dPrevJ))
      rw [neg_smul]
      congr 2
      ring
    have hdz_eq : dz = (ω * cSeq θ m / (p j * tauSeq θ (m + 1))) • dG j := by
      rw [hdG_j, smul_smul]
      change (ω * cSeq θ m / (β * tauSeq θ (m + 1) * p j)) • (η m • dCurrJ - γ m • dPrevJ) =
        ((ω * cSeq θ m / (p j * tauSeq θ (m + 1))) * β⁻¹) • (η m • dCurrJ - γ m • dPrevJ)
      congr 1
      ring
    have hwEq : wNext = wCurr - (ω / (p j * tauSeq θ (m + 1))) • blockProj j dG := by
      ext i
      change (if i = j then wCurr j + dw else wCurr i) =
        (wCurr - (ω / (p j * tauSeq θ (m + 1))) • blockProj j dG) i
      rw [PiLp.sub_apply, PiLp.smul_apply]
      by_cases hi : i = j
      · subst hi
        simp only [↓reduceIte, blockProj_apply_self, hdw_eq, neg_smul, sub_eq_add_neg]
      · simp only [hi, ↓reduceIte, blockProj_apply_ne hi, smul_zero, sub_zero]
    have hzEq : zNext = zCurr + (ω * cSeq θ m / (p j * tauSeq θ (m + 1))) • blockProj j dG := by
      ext i
      change (if i = j then zCurr j + dz else zCurr i) =
        (zCurr + (ω * cSeq θ m / (p j * tauSeq θ (m + 1))) • blockProj j dG) i
      rw [PiLp.add_apply, PiLp.smul_apply]
      by_cases hi : i = j
      · subst hi
        simp only [↓reduceIte, blockProj_apply_self, hdz_eq]
      · simp only [hi, ↓reduceIte, blockProj_apply_ne hi, smul_zero, add_zero]
    have hRec : (acFedDRRec A B p ω β θ η γ u₀ iSeq (m + 1)).1 =
        arcogPracticalRec (fedDrOp A B β) p ω θ η γ (constVec n u₀) iSeq (m + 1) := by
      rw [arcogPracticalRec_succ, ← ihRec]
      change ((wNext, zNext), (wCurr, zCurr)) =
        ((wCurr - (ω / (p j * tauSeq θ (m + 1))) • blockProj j dG,
          zCurr + (ω * cSeq θ m / (p j * tauSeq θ (m + 1))) • blockProj j dG), (wCurr, zCurr))
      rw [hwEq, hzEq]
    have hWBar : acFedDRWBar A B p ω β θ η γ u₀ iSeq (m + 1) =
        (n : ℝ)⁻¹ • ∑ i : Fin n, acFedDRW A B p ω β θ η γ u₀ iSeq (m + 1) i := by
      change wBarCurr + (n : ℝ)⁻¹ • dw = (n : ℝ)⁻¹ • ∑ i : Fin n, wNext i
      rw [ihWBar, ← smul_add, sum_single_update wCurr j dw]
    have hZBar : acFedDRZBar A B p ω β θ η γ u₀ iSeq (m + 1) =
        (n : ℝ)⁻¹ • ∑ i : Fin n, acFedDRZ A B p ω β θ η γ u₀ iSeq (m + 1) i := by
      change zBarCurr + (n : ℝ)⁻¹ • dz = (n : ℝ)⁻¹ • ∑ i : Fin n, zNext i
      rw [ihZBar, ← smul_add, sum_single_update zCurr j dz]
    have hUHat : acFedDRUHat A B p ω β θ η γ u₀ iSeq (m + 1) =
        resolvent B β ((n : ℝ)⁻¹ • ∑ i : Fin n, acFedDRU A B p ω β θ η γ u₀ iSeq (m + 1) i) := by
      change resolvent B β
          (acFedDRZBar A B p ω β θ η γ u₀ iSeq (m + 1) +
            cSeq θ (m + 1) • acFedDRWBar A B p ω β θ η γ u₀ iSeq (m + 1)) =
        resolvent B β ((n : ℝ)⁻¹ • ∑ i : Fin n, acFedDRU A B p ω β θ η γ u₀ iSeq (m + 1) i)
      congr 1
      rw [hZBar, hWBar, smul_comm (cSeq θ (m + 1)) (n : ℝ)⁻¹, ← smul_add]
      congr 1
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [acFedDRU_def, PiLp.add_apply, PiLp.smul_apply]
    have hUHatPrev : acFedDRUHatPrev A B p ω β θ η γ u₀ iSeq (m + 1) =
        resolvent B β
          ((n : ℝ)⁻¹ • ∑ i : Fin n, acFedDRUPrev A B p ω β θ η γ u₀ iSeq (m + 1) i) := by
      rw [acFedDRUHatPrev_succ, acFedDRUPrev_succ]
      exact ihUHat
    exact ⟨hRec, hWBar, hZBar, hUHat, hUHatPrev⟩

/-- **Exact equivalence between `AcFedDR` and ARCOG on `fedDrOp`**: when each $A_i$ and $B$ are
maximally monotone, $\beta > 0$, and $\theta_k \ne 0$ for all $k$, the iterates generated by
`acFedDRRec` coincide at every iteration $k$ with both the practical and standard ARCOG iterates
applied to `fedDrOp A B β` from `constVec n u₀`, while maintaining the incremental server-average
and server-resolvent invariants. -/
theorem acFedDR_eq_arcog (A : Fin n → H → Set H) (B : H → Set H)
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B)
    (p : Fin n → ℝ) (ω : ℝ) {β : ℝ} (hβ : 0 < β) {θ : ℕ → ℝ} (hθ : ∀ k, θ k ≠ 0)
    (η γ : ℕ → ℝ) (u₀ : H) (iSeq : ℕ → Fin n) (k : ℕ) :
    acFedDRW A B p ω β θ η γ u₀ iSeq k =
        arcogPracticalW (fedDrOp A B β) p ω θ η γ (constVec n u₀) iSeq k ∧
      acFedDRZ A B p ω β θ η γ u₀ iSeq k =
        arcogPracticalZ (fedDrOp A B β) p ω θ η γ (constVec n u₀) iSeq k ∧
      acFedDRU A B p ω β θ η γ u₀ iSeq k =
        arcogSeq (fedDrOp A B β) p ω θ η γ (constVec n u₀) iSeq k ∧
      acFedDRUPrev A B p ω β θ η γ u₀ iSeq k =
        arcogPrev (fedDrOp A B β) p ω θ η γ (constVec n u₀) iSeq k ∧
      acFedDRWBar A B p ω β θ η γ u₀ iSeq k =
        (n : ℝ)⁻¹ • ∑ i : Fin n, acFedDRW A B p ω β θ η γ u₀ iSeq k i ∧
      acFedDRZBar A B p ω β θ η γ u₀ iSeq k =
        (n : ℝ)⁻¹ • ∑ i : Fin n, acFedDRZ A B p ω β θ η γ u₀ iSeq k i ∧
      acFedDRUHat A B p ω β θ η γ u₀ iSeq k =
        resolvent B β ((n : ℝ)⁻¹ • ∑ i : Fin n, acFedDRU A B p ω β θ η γ u₀ iSeq k i) ∧
      acFedDRUHatPrev A B p ω β θ η γ u₀ iSeq k =
        resolvent B β ((n : ℝ)⁻¹ • ∑ i : Fin n, acFedDRUPrev A B p ω β θ η γ u₀ iSeq k i) := by
  have hMain := acFedDR_eq_practical A B hA hB p ω hβ θ η γ u₀ iSeq
  obtain ⟨hRec, hWBar, hZBar, hUHat, hUHatPrev⟩ := hMain k
  have hW : acFedDRW A B p ω β θ η γ u₀ iSeq k =
      arcogPracticalW (fedDrOp A B β) p ω θ η γ (constVec n u₀) iSeq k := by
    rw [acFedDRW_def, arcogPracticalW_def, hRec]
  have hZ : acFedDRZ A B p ω β θ η γ u₀ iSeq k =
      arcogPracticalZ (fedDrOp A B β) p ω θ η γ (constVec n u₀) iSeq k := by
    rw [acFedDRZ_def, arcogPracticalZ_def, hRec]
  have hU : ∀ m : ℕ, acFedDRU A B p ω β θ η γ u₀ iSeq m =
      arcogSeq (fedDrOp A B β) p ω θ η γ (constVec n u₀) iSeq m := fun m ↦ by
    have hm := (hMain m).1
    rw [acFedDRU_def, acFedDRZ_def, acFedDRW_def, hm, ← arcogPracticalZ_def, ← arcogPracticalW_def,
      ← arcogPracticalX_def]
    exact arcogPractical_eq_arcogSeq (fedDrOp A B β) p ω θ η γ (constVec n u₀) iSeq hθ m
  have hUPrev : acFedDRUPrev A B p ω β θ η γ u₀ iSeq k =
      arcogPrev (fedDrOp A B β) p ω θ η γ (constVec n u₀) iSeq k := by
    cases k with
    | zero => rw [acFedDRUPrev_zero, arcogPrev_zero]
    | succ m => rw [acFedDRUPrev_succ, arcogPrev_succ]; exact hU m
  exact ⟨hW, hZ, hU k, hUPrev, hWBar, hZBar, hUHat, hUHatPrev⟩

end AcFedDREquivalence

/-! ### Convergence Rates of AcFedDR -/

section AcFedDRConvergence

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {n : ℕ} [NeZero n] {mΩ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {ℱ : MeasureTheory.Filtration ℕ mΩ}

omit [InnerProductSpace ℝ H] [CompleteSpace H] [NeZero n] in
private lemma norm_constVec_sub_sq (u₀ : H) (uStar : PiLp 2 (fun _ : Fin n ↦ H)) :
    ‖constVec n u₀ - uStar‖ ^ 2 = ∑ i : Fin n, ‖u₀ - uStar i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.sub_apply, constVec_apply]

omit [MeasureTheory.IsProbabilityMeasure μ] in
private lemma acFedDR_residual_integral_eq
    {A : Fin n → H → Set H} {B : H → Set H} {p : Fin n → ℝ} {iSeq : ℕ → Ω → Fin n}
    {ω β ν : ℝ} (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B)
    (hν : 0 < ν) (hβ : 0 < β) (u₀ : H) (k : ℕ) :
    ∫ ω', (∑ i : Fin n,
        ‖acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
            (fun j ↦ iSeq j ω') k -
          resolvent (A i) β
            (2 • acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
                (fun j ↦ iSeq j ω') k -
              acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
                (fun j ↦ iSeq j ω') k i)‖ ^ 2) ∂μ =
      β ^ 2 * ∫ ω', ‖fedDrOp A B β
        (arcogSeq (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
          (constVec n u₀) (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ := by
  have hθ : ∀ m, arcogTheta ν m ≠ 0 := arcogTheta_ne_zero hν
  have hfun :
      (fun ω' ↦ ∑ i : Fin n,
        ‖acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
            (fun j ↦ iSeq j ω') k -
          resolvent (A i) β
            (2 • acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
                (fun j ↦ iSeq j ω') k -
              acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
                (fun j ↦ iSeq j ω') k i)‖ ^ 2) =
      fun ω' ↦ β ^ 2 * ‖fedDrOp A B β
        (arcogSeq (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
          (constVec n u₀) (fun j ↦ iSeq j ω') k)‖ ^ 2 := by
    ext ω'
    have heq := acFedDR_eq_arcog A B hA hB p ω hβ hθ (arcogEta ν) (arcogTheta ν) u₀
      (fun j ↦ iSeq j ω') k
    rw [heq.2.2.2.2.2.2.1, heq.2.2.1]
    exact sum_norm_dr_residual_sq_eq hA hB hβ _
  rw [hfun, MeasureTheory.integral_const_mul]

omit [MeasureTheory.IsProbabilityMeasure μ] in
private lemma acFedDR_step_integral_eq
    {A : Fin n → H → Set H} {B : H → Set H} {p : Fin n → ℝ} {iSeq : ℕ → Ω → Fin n}
    {ω β ν : ℝ} (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B)
    (hν : 0 < ν) (hβ : 0 < β) (u₀ : H) (k : ℕ) :
    ∫ ω', (∑ i : Fin n,
        ‖acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
            (fun j ↦ iSeq j ω') (k + 1) i -
          acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
            (fun j ↦ iSeq j ω') k i‖ ^ 2) ∂μ =
      ∫ ω', ‖arcogSeq (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
            (constVec n u₀) (fun j ↦ iSeq j ω') (k + 1) -
          arcogSeq (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
            (constVec n u₀) (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ := by
  have hθ : ∀ m, arcogTheta ν m ≠ 0 := arcogTheta_ne_zero hν
  congr 1
  ext ω'
  have h1 := (acFedDR_eq_arcog A B hA hB p ω hβ hθ (arcogEta ν) (arcogTheta ν) u₀
    (fun j ↦ iSeq j ω') (k + 1)).2.2.1
  have h0 := (acFedDR_eq_arcog A B hA hB p ω hβ hθ (arcogEta ν) (arcogTheta ν) u₀
    (fun j ↦ iSeq j ω') k).2.2.1
  rw [h1, h0, PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.sub_apply]

private lemma acFedDR_uHat_step_integral_le
    {A : Fin n → H → Set H} {B : H → Set H} {p : Fin n → ℝ} {iSeq : ℕ → Ω → Fin n}
    {ω β ν : ℝ} (hSamp : IsBlockSampling p iSeq ℱ μ)
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B)
    (hν : 0 < ν) (hβ : 0 < β) (u₀ : H) (k : ℕ) :
    ∫ ω', ‖acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
            (fun j ↦ iSeq j ω') (k + 1) -
          acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
            (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ ≤
      (n : ℝ)⁻¹ * ∫ ω', ‖arcogSeq (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
            (constVec n u₀) (fun j ↦ iSeq j ω') (k + 1) -
          arcogSeq (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
            (constVec n u₀) (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ := by
  have hθ : ∀ m, arcogTheta ν m ≠ 0 := arcogTheta_ne_zero hν
  let uHatOf : PiLp 2 (fun _ : Fin n ↦ H) → H :=
    fun u ↦ resolvent B β ((n : ℝ)⁻¹ • ∑ i : Fin n, u i)
  have hfun :
      (fun ω' ↦ ‖acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
            (fun j ↦ iSeq j ω') (k + 1) -
          acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
            (fun j ↦ iSeq j ω') k‖ ^ 2) =
      fun ω' ↦ ‖uHatOf (arcogPair (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
            (constVec n u₀) (fun j ↦ iSeq j ω') (k + 1)).1 -
          uHatOf (arcogPair (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
            (constVec n u₀) (fun j ↦ iSeq j ω') (k + 1)).2‖ ^ 2 := by
    ext ω'
    have h1 := acFedDR_eq_arcog A B hA hB p ω hβ hθ (arcogEta ν) (arcogTheta ν) u₀
      (fun j ↦ iSeq j ω') (k + 1)
    have h0 := acFedDR_eq_arcog A B hA hB p ω hβ hθ (arcogEta ν) (arcogTheta ν) u₀
      (fun j ↦ iSeq j ω') k
    simp only [uHatOf, h1.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.1, h1.2.2.1, h0.2.2.1,
      arcogSeq_def, ← arcogPrev_def, arcogPrev_succ]
  have hrhs :
      (fun ω' ↦ (n : ℝ)⁻¹ * ‖arcogSeq (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν)
            (arcogTheta ν) (constVec n u₀) (fun j ↦ iSeq j ω') (k + 1) -
          arcogSeq (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
            (constVec n u₀) (fun j ↦ iSeq j ω') k‖ ^ 2) =
      fun ω' ↦ (n : ℝ)⁻¹ * ‖(arcogPair (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν)
            (arcogTheta ν) (constVec n u₀) (fun j ↦ iSeq j ω') (k + 1)).1 -
          (arcogPair (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
            (constVec n u₀) (fun j ↦ iSeq j ω') (k + 1)).2‖ ^ 2 := by
    ext ω'
    simp only [arcogSeq_def, ← arcogPrev_def, arcogPrev_succ]
  rw [hfun, ← MeasureTheory.integral_const_mul, hrhs]
  have hint1 := hSamp.integrable_of_arcogPair (fedDrOp A B β) ω (arcogTheta ν) (arcogEta ν)
    (arcogTheta ν) (constVec n u₀) (k + 1) (fun st ↦ ‖uHatOf st.1 - uHatOf st.2‖ ^ 2)
  have hint2 := hSamp.integrable_of_arcogPair (fedDrOp A B β) ω (arcogTheta ν) (arcogEta ν)
    (arcogTheta ν) (constVec n u₀) (k + 1) (fun st ↦ (n : ℝ)⁻¹ * ‖st.1 - st.2‖ ^ 2)
  refine MeasureTheory.integral_mono hint1 hint2 fun ω' ↦ ?_
  have hle := norm_resolvent_avg_sub_sq_le hB hβ
    (arcogPair (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
      (constVec n u₀) (fun j ↦ iSeq j ω') (k + 1)).1
    (arcogPair (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
      (constVec n u₀) (fun j ↦ iSeq j ω') (k + 1)).2
  simpa only [uHatOf, PiLp.norm_sq_eq_of_L2, PiLp.sub_apply] using hle

/-- Summability of the weighted expected squared Douglas-Rachford residual series
$\sum_{k=0}^\infty (k + \nu + 1) \mathbb{E}[\sum_i \|\hat{u}^k -
J_{\beta A_i}(2\hat{u}^k - u_i^k)\|^2]$ for `AcFedDR`. -/
theorem acFedDR_summable_residual
    {A : Fin n → H → Set H} {B : H → Set H} {p : Fin n → ℝ} {iSeq : ℕ → Ω → Fin n}
    {ω β ν : ℝ} {uStar : PiLp 2 (fun _ : Fin n ↦ H)}
    (hSamp : IsBlockSampling p iSeq ℱ μ)
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B)
    (huStar : fedDrOp A B β uStar = 0)
    (hν : 3 < ν) (hβ : 0 < β) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β * p i) (u₀ : H) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + ν + 1) *
      ∫ ω', (∑ i : Fin n,
        ‖acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
            (fun j ↦ iSeq j ω') k -
          resolvent (A i) β
            (2 • acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
                (fun j ↦ iSeq j ω') k -
              acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
                (fun j ↦ iSeq j ω') k i)‖ ^ 2) ∂μ) := by
  have hνPos : 0 < ν := by linarith
  have hsum := arcog_summable_residual (constVec n u₀) hSamp
    (isWeightedCocoercive_fedDrOp hA hB hβ) huStar (fun _ ↦ hβ) (fun _ ↦ le_rfl) hν hω hωβ
  refine (hsum.mul_left (β ^ 2)).congr fun k ↦ ?_
  rw [acFedDR_residual_integral_eq hA hB hνPos hβ u₀ k]
  ring

/-- Summable weighted residual bound of the `AcFedDR` convergence theorem:
$\sum_{k=0}^\infty (k + \nu + 1) \mathbb{E}[\sum_i \|\hat{u}^k -
J_{\beta A_i}(2\hat{u}^k - u_i^k)\|^2] \le \beta^2 C_1 \sum_i \|u_0 - u_i^\star\|^2$. -/
theorem acFedDR_tsum_residual_le
    {A : Fin n → H → Set H} {B : H → Set H} {p : Fin n → ℝ} {iSeq : ℕ → Ω → Fin n}
    {ω β ν : ℝ} {uStar : PiLp 2 (fun _ : Fin n ↦ H)}
    (hSamp : IsBlockSampling p iSeq ℱ μ)
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B)
    (huStar : fedDrOp A B β uStar = 0)
    (hν : 3 < ν) (hβ : 0 < β) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β * p i) (u₀ : H) :
    ∑' k : ℕ, ((k : ℝ) + ν + 1) *
        ∫ ω', (∑ i : Fin n,
          ‖acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
              (fun j ↦ iSeq j ω') k -
            resolvent (A i) β
              (2 • acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
                  (fun j ↦ iSeq j ω') k -
                acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
                  (fun j ↦ iSeq j ω') k i)‖ ^ 2) ∂μ ≤
      β ^ 2 * arcogC1 p (fun _ ↦ β) (fun _ ↦ β) ω ν * ∑ i : Fin n, ‖u₀ - uStar i‖ ^ 2 := by
  have hνPos : 0 < ν := by linarith
  have htsum := arcog_tsum_residual_le (constVec n u₀) hSamp
    (isWeightedCocoercive_fedDrOp hA hB hβ) huStar (fun _ ↦ hβ) (fun _ ↦ le_rfl) hν hω hωβ
  have hrew : (fun k : ℕ ↦ ((k : ℝ) + ν + 1) *
        ∫ ω', (∑ i : Fin n,
          ‖acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
              (fun j ↦ iSeq j ω') k -
            resolvent (A i) β
              (2 • acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
                  (fun j ↦ iSeq j ω') k -
                acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
                  (fun j ↦ iSeq j ω') k i)‖ ^ 2) ∂μ) =
      fun k : ℕ ↦ β ^ 2 * (((k : ℝ) + ν + 1) *
        ∫ ω', ‖fedDrOp A B β
          (arcogSeq (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
            (constVec n u₀) (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) := by
    ext k
    rw [acFedDR_residual_integral_eq hA hB hνPos hβ u₀ k]
    ring
  rw [hrew, tsum_mul_left, ← norm_constVec_sub_sq u₀ uStar, mul_assoc]
  exact mul_le_mul_of_nonneg_left htsum (sq_nonneg β)

/-- Summability of the weighted expected squared iterate-step series
$\sum_{k=0}^\infty (k + \nu + 2) \mathbb{E}[\sum_i \|u_i^{k+1} - u_i^k\|^2]$ for `AcFedDR`. -/
theorem acFedDR_summable_step
    {A : Fin n → H → Set H} {B : H → Set H} {p : Fin n → ℝ} {iSeq : ℕ → Ω → Fin n}
    {ω β ν : ℝ} {uStar : PiLp 2 (fun _ : Fin n ↦ H)}
    (hSamp : IsBlockSampling p iSeq ℱ μ)
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B)
    (huStar : fedDrOp A B β uStar = 0)
    (hν : 3 < ν) (hβ : 0 < β) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β * p i) (u₀ : H) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + ν + 2) *
      ∫ ω', (∑ i : Fin n,
        ‖acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
            (fun j ↦ iSeq j ω') (k + 1) i -
          acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
            (fun j ↦ iSeq j ω') k i‖ ^ 2) ∂μ) := by
  have hνPos : 0 < ν := by linarith
  have hsum := arcog_summable_step (constVec n u₀) hSamp
    (isWeightedCocoercive_fedDrOp hA hB hβ) huStar (fun _ ↦ hβ) (fun _ ↦ le_rfl)
    (show (1 : ℝ) ≤ ν by linarith) hω (fun i ↦ (hωβ i).le)
  refine ((summable_nat_add_iff 1).mpr hsum).congr fun k ↦ ?_
  rw [acFedDR_step_integral_eq hA hB hνPos hβ u₀ k]
  simp_rw [arcogPrev_succ]
  congr 1
  push_cast
  ring

/-- Summable weighted step-difference bound of the `AcFedDR` convergence theorem (with the sharp
shifted weight $k + \nu + 2$):
$\sum_{k=0}^\infty (k + \nu + 2) \mathbb{E}[\sum_i \|u_i^{k+1} - u_i^k\|^2] \le
\nu (1 + \omega \bar{\Lambda}_0) \sum_i \|u_0 - u_i^\star\|^2$. -/
theorem acFedDR_tsum_step_le
    {A : Fin n → H → Set H} {B : H → Set H} {p : Fin n → ℝ} {iSeq : ℕ → Ω → Fin n}
    {ω β ν : ℝ} {uStar : PiLp 2 (fun _ : Fin n ↦ H)}
    (hSamp : IsBlockSampling p iSeq ℱ μ)
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B)
    (huStar : fedDrOp A B β uStar = 0)
    (hν : 3 < ν) (hβ : 0 < β) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β * p i) (u₀ : H) :
    ∑' k : ℕ, ((k : ℝ) + ν + 2) *
        ∫ ω', (∑ i : Fin n,
          ‖acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
              (fun j ↦ iSeq j ω') (k + 1) i -
            acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
              (fun j ↦ iSeq j ω') k i‖ ^ 2) ∂μ ≤
      ν * (1 + ω * arcogLambda0 (fun _ : Fin n ↦ β)) * ∑ i : Fin n, ‖u₀ - uStar i‖ ^ 2 := by
  have hνPos : 0 < ν := by linarith
  have hsum := arcog_summable_step (constVec n u₀) hSamp
    (isWeightedCocoercive_fedDrOp hA hB hβ) huStar (fun _ ↦ hβ) (fun _ ↦ le_rfl)
    (show (1 : ℝ) ≤ ν by linarith) hω (fun i ↦ (hωβ i).le)
  have htsum := arcog_tsum_step_le (constVec n u₀) hSamp
    (isWeightedCocoercive_fedDrOp hA hB hβ) huStar (fun _ ↦ hβ) (fun _ ↦ le_rfl)
    (show (1 : ℝ) ≤ ν by linarith) hω (fun i ↦ (hωβ i).le)
  have h0 : (((0 : ℕ) : ℝ) + ν + 1) *
      ∫ ω', ‖arcogSeq (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
            (constVec n u₀) (fun j ↦ iSeq j ω') 0 -
          arcogPrev (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
            (constVec n u₀) (fun j ↦ iSeq j ω') 0‖ ^ 2 ∂μ = 0 := by
    simp only [arcogSeq_zero, arcogPrev_zero, sub_self, norm_zero, zero_pow two_ne_zero,
      MeasureTheory.integral_zero, mul_zero]
  have hsplit := hsum.tsum_eq_zero_add
  rw [h0, zero_add] at hsplit
  have hcongr :
      (∑' k : ℕ, ((k : ℝ) + ν + 2) *
        ∫ ω', (∑ i : Fin n,
          ‖acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
              (fun j ↦ iSeq j ω') (k + 1) i -
            acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
              (fun j ↦ iSeq j ω') k i‖ ^ 2) ∂μ) =
      ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + ν + 1) *
        ∫ ω', ‖arcogSeq (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
              (constVec n u₀) (fun j ↦ iSeq j ω') (k + 1) -
            arcogPrev (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
              (constVec n u₀) (fun j ↦ iSeq j ω') (k + 1)‖ ^ 2 ∂μ := by
    refine tsum_congr fun k ↦ ?_
    rw [acFedDR_step_integral_eq hA hB hνPos hβ u₀ k]
    simp_rw [arcogPrev_succ]
    congr 1
    push_cast
    ring
  rw [hcongr, ← hsplit, ← norm_constVec_sub_sq u₀ uStar]
  exact htsum

/-- $\mathcal{O}(1/k^2)$ last-iterate convergence rate for the expected summed Douglas-Rachford
residual of `AcFedDR`. -/
theorem acFedDR_rate_residual_bigO
    {A : Fin n → H → Set H} {B : H → Set H} {p : Fin n → ℝ} {iSeq : ℕ → Ω → Fin n}
    {ω β ν : ℝ} {uStar : PiLp 2 (fun _ : Fin n ↦ H)}
    (hSamp : IsBlockSampling p iSeq ℱ μ)
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B)
    (huStar : fedDrOp A B β uStar = 0)
    (hν : 3 < ν) (hβ : 0 < β) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β * p i) (u₀ : H) (k : ℕ) :
    ∫ ω', (∑ i : Fin n,
        ‖acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
            (fun j ↦ iSeq j ω') k -
          resolvent (A i) β
            (2 • acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
                (fun j ↦ iSeq j ω') k -
              acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
                (fun j ↦ iSeq j ω') k i)‖ ^ 2) ∂μ ≤
      8 * β ^ 2 *
          (arcogC0 p (fun _ ↦ β) (fun _ ↦ β) ω ν +
            2 * ω * arcogC2 p (fun _ ↦ β) (fun _ ↦ β) ω ν) /
          (ω ^ 2 * ((k : ℝ) + ν) ^ 2) * ∑ i : Fin n, ‖u₀ - uStar i‖ ^ 2 := by
  have hνPos : 0 < ν := by linarith
  rw [acFedDR_residual_integral_eq hA hB hνPos hβ u₀ k, ← norm_constVec_sub_sq u₀ uStar]
  have hrate := arcog_rate_residual_bigO (constVec n u₀) hSamp
    (isWeightedCocoercive_fedDrOp hA hB hβ) huStar (fun _ ↦ hβ) (fun _ ↦ le_rfl) hν hω hωβ k
  have hmul := mul_le_mul_of_nonneg_left hrate (sq_nonneg β)
  refine hmul.trans_eq ?_
  ring

/-- $\mathcal{O}(1/k^2)$ last-iterate convergence rate for the expected summed squared iterate step
difference $\mathbb{E}[\sum_i \|u_i^{k+1} - u_i^k\|^2]$ of `AcFedDR`. -/
theorem acFedDR_rate_step_bigO
    {A : Fin n → H → Set H} {B : H → Set H} {p : Fin n → ℝ} {iSeq : ℕ → Ω → Fin n}
    {ω β ν : ℝ} {uStar : PiLp 2 (fun _ : Fin n ↦ H)}
    (hSamp : IsBlockSampling p iSeq ℱ μ)
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B)
    (huStar : fedDrOp A B β uStar = 0)
    (hν : 3 < ν) (hβ : 0 < β) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β * p i) (u₀ : H) (k : ℕ) :
    ∫ ω', (∑ i : Fin n,
        ‖acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
            (fun j ↦ iSeq j ω') (k + 1) i -
          acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
            (fun j ↦ iSeq j ω') k i‖ ^ 2) ∂μ ≤
      2 * ω * arcogC2 p (fun _ ↦ β) (fun _ ↦ β) ω ν / ((k : ℝ) + 2 * ν + 2) ^ 2 *
        ∑ i : Fin n, ‖u₀ - uStar i‖ ^ 2 := by
  have hνPos : 0 < ν := by linarith
  rw [acFedDR_step_integral_eq hA hB hνPos hβ u₀ k, ← norm_constVec_sub_sq u₀ uStar]
  exact arcog_rate_step_bigO (constVec n u₀) hSamp
    (isWeightedCocoercive_fedDrOp hA hB hβ) huStar (fun _ ↦ hβ) (fun _ ↦ le_rfl) hν hω hωβ k

/-- $\mathcal{O}(1/k^2)$ last-iterate convergence rate for the expected squared server-iterate step
difference $\mathbb{E}[\|\hat{u}^{k+1} - \hat{u}^k\|^2]$ of `AcFedDR`. -/
theorem acFedDR_rate_uHat_step_bigO
    {A : Fin n → H → Set H} {B : H → Set H} {p : Fin n → ℝ} {iSeq : ℕ → Ω → Fin n}
    {ω β ν : ℝ} {uStar : PiLp 2 (fun _ : Fin n ↦ H)}
    (hSamp : IsBlockSampling p iSeq ℱ μ)
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B)
    (huStar : fedDrOp A B β uStar = 0)
    (hν : 3 < ν) (hβ : 0 < β) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β * p i) (u₀ : H) (k : ℕ) :
    ∫ ω', ‖acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
            (fun j ↦ iSeq j ω') (k + 1) -
          acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
            (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ ≤
      2 * ω * arcogC2 p (fun _ ↦ β) (fun _ ↦ β) ω ν / ((n : ℝ) * ((k : ℝ) + 2 * ν + 2) ^ 2) *
        ∑ i : Fin n, ‖u₀ - uStar i‖ ^ 2 := by
  have hνPos : 0 < ν := by linarith
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hstep := arcog_rate_step_bigO (constVec n u₀) hSamp
    (isWeightedCocoercive_fedDrOp hA hB hβ) huStar (fun _ ↦ hβ) (fun _ ↦ le_rfl) hν hω hωβ k
  have hle := acFedDR_uHat_step_integral_le (ω := ω) hSamp hA hB hνPos hβ u₀ k
  calc ∫ ω', ‖acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
              (fun j ↦ iSeq j ω') (k + 1) -
            acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
              (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ
      ≤ (n : ℝ)⁻¹ * ∫ ω', ‖arcogSeq (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
            (constVec n u₀) (fun j ↦ iSeq j ω') (k + 1) -
          arcogSeq (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
            (constVec n u₀) (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ := hle
    _ ≤ (n : ℝ)⁻¹ * (2 * ω * arcogC2 p (fun _ ↦ β) (fun _ ↦ β) ω ν / ((k : ℝ) + 2 * ν + 2) ^ 2 *
          ‖constVec n u₀ - uStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hnPos.le)
    _ = 2 * ω * arcogC2 p (fun _ ↦ β) (fun _ ↦ β) ω ν / ((n : ℝ) * ((k : ℝ) + 2 * ν + 2) ^ 2) *
          ∑ i : Fin n, ‖u₀ - uStar i‖ ^ 2 := by
        rw [norm_constVec_sub_sq u₀ uStar]
        field_simp [hnPos.ne']

/-- $o(1/k^2)$ last-iterate convergence rate for the expected summed Douglas-Rachford residual of
`AcFedDR`. -/
theorem acFedDR_rate_residual_littleO
    {A : Fin n → H → Set H} {B : H → Set H} {p : Fin n → ℝ} {iSeq : ℕ → Ω → Fin n}
    {ω β ν : ℝ} {uStar : PiLp 2 (fun _ : Fin n ↦ H)}
    (hSamp : IsBlockSampling p iSeq ℱ μ)
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B)
    (huStar : fedDrOp A B β uStar = 0)
    (hν : 3 < ν) (hβ : 0 < β) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β * p i) (u₀ : H) :
    Filter.Tendsto
      (fun k : ℕ ↦ ((k : ℝ) + ν + 1) ^ 2 *
        ∫ ω', (∑ i : Fin n,
          ‖acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
              (fun j ↦ iSeq j ω') k -
            resolvent (A i) β
              (2 • acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
                  (fun j ↦ iSeq j ω') k -
                acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
                  (fun j ↦ iSeq j ω') k i)‖ ^ 2) ∂μ)
      Filter.atTop (nhds 0) := by
  have hνPos : 0 < ν := by linarith
  have hlim :=
    (arcog_rate_residual_littleO (constVec n u₀) hSamp (isWeightedCocoercive_fedDrOp hA hB hβ)
      huStar (fun _ ↦ hβ) (fun _ ↦ le_rfl) hν hω hωβ).const_mul (β ^ 2)
  rw [mul_zero] at hlim
  refine hlim.congr fun k ↦ ?_
  rw [acFedDR_residual_integral_eq hA hB hνPos hβ u₀ k]
  ring

/-- $o(1/k^2)$ last-iterate convergence rate for the expected summed squared iterate step difference
$\mathbb{E}[\sum_i \|u_i^{k+1} - u_i^k\|^2]$ of `AcFedDR`. -/
theorem acFedDR_rate_step_littleO
    {A : Fin n → H → Set H} {B : H → Set H} {p : Fin n → ℝ} {iSeq : ℕ → Ω → Fin n}
    {ω β ν : ℝ} {uStar : PiLp 2 (fun _ : Fin n ↦ H)}
    (hSamp : IsBlockSampling p iSeq ℱ μ)
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B)
    (huStar : fedDrOp A B β uStar = 0)
    (hν : 3 < ν) (hβ : 0 < β) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β * p i) (u₀ : H) :
    Filter.Tendsto
      (fun k : ℕ ↦ ((k : ℝ) + 2 * ν + 2) ^ 2 *
        ∫ ω', (∑ i : Fin n,
          ‖acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
              (fun j ↦ iSeq j ω') (k + 1) i -
            acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
              (fun j ↦ iSeq j ω') k i‖ ^ 2) ∂μ)
      Filter.atTop (nhds 0) := by
  have hνPos : 0 < ν := by linarith
  have hlim := arcog_rate_step_littleO (constVec n u₀) hSamp
    (isWeightedCocoercive_fedDrOp hA hB hβ) huStar (fun _ ↦ hβ) (fun _ ↦ le_rfl) hν hω hωβ
  refine hlim.congr fun k ↦ ?_
  rw [acFedDR_step_integral_eq hA hB hνPos hβ u₀ k]

/-- $o(1/k^2)$ last-iterate convergence rate for the expected squared server-iterate step difference
$\mathbb{E}[\|\hat{u}^{k+1} - \hat{u}^k\|^2]$ of `AcFedDR`. -/
theorem acFedDR_rate_uHat_step_littleO
    {A : Fin n → H → Set H} {B : H → Set H} {p : Fin n → ℝ} {iSeq : ℕ → Ω → Fin n}
    {ω β ν : ℝ} {uStar : PiLp 2 (fun _ : Fin n ↦ H)}
    (hSamp : IsBlockSampling p iSeq ℱ μ)
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B)
    (huStar : fedDrOp A B β uStar = 0)
    (hν : 3 < ν) (hβ : 0 < β) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β * p i) (u₀ : H) :
    Filter.Tendsto
      (fun k : ℕ ↦ ((k : ℝ) + 2 * ν + 2) ^ 2 *
        ∫ ω', ‖acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
              (fun j ↦ iSeq j ω') (k + 1) -
            acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
              (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ)
      Filter.atTop (nhds 0) := by
  have hνPos : 0 < ν := by linarith
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hupper :=
    (arcog_rate_step_littleO (constVec n u₀) hSamp (isWeightedCocoercive_fedDrOp hA hB hβ) huStar
      (fun _ ↦ hβ) (fun _ ↦ le_rfl) hν hω hωβ).const_mul ((n : ℝ)⁻¹)
  rw [mul_zero] at hupper
  refine squeeze_zero
    (fun k ↦ mul_nonneg (sq_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _))
    (fun k ↦ ?_) hupper
  have hle := mul_le_mul_of_nonneg_left
    (acFedDR_uHat_step_integral_le (ω := ω) hSamp hA hB hνPos hβ u₀ k)
    (sq_nonneg ((k : ℝ) + 2 * ν + 2))
  refine hle.trans_eq ?_
  ring

/-- Almost-sure $o(1/k)$ convergence rate for the summed Douglas-Rachford residual of `AcFedDR`:
$(k + \nu)\sum_i \|\hat{u}^k - J_{\beta A_i}(2\hat{u}^k - u_i^k)\|^2 \to 0$ almost surely. -/
theorem acFedDR_ae_residual_littleO
    {A : Fin n → H → Set H} {B : H → Set H} {p : Fin n → ℝ} {iSeq : ℕ → Ω → Fin n}
    {ω β ν : ℝ} {uStar : PiLp 2 (fun _ : Fin n ↦ H)}
    (hSamp : IsBlockSampling p iSeq ℱ μ)
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B)
    (huStar : fedDrOp A B β uStar = 0)
    (hν : 3 < ν) (hβ : 0 < β) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β * p i) (u₀ : H) :
    ∀ᵐ ω' ∂μ, Filter.Tendsto
      (fun k : ℕ ↦ ((k : ℝ) + ν) *
        ∑ i : Fin n,
          ‖acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
              (fun j ↦ iSeq j ω') k -
            resolvent (A i) β
              (2 • acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
                  (fun j ↦ iSeq j ω') k -
                acFedDRU A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
                  (fun j ↦ iSeq j ω') k i)‖ ^ 2)
      Filter.atTop (nhds 0) := by
  have hνPos : 0 < ν := by linarith
  have hθ : ∀ m, arcogTheta ν m ≠ 0 := arcogTheta_ne_zero hνPos
  have hae := arcog_ae_residual_littleO (constVec n u₀) hSamp
    (isWeightedCocoercive_fedDrOp hA hB hβ) huStar (fun _ ↦ hβ) (fun _ ↦ le_rfl) hν hω hωβ
  filter_upwards [hae] with ω' hω'
  have hlim := hω'.const_mul (β ^ 2)
  rw [mul_zero] at hlim
  refine hlim.congr fun k ↦ ?_
  have heq := acFedDR_eq_arcog A B hA hB p ω hβ hθ (arcogEta ν) (arcogTheta ν) u₀
    (fun j ↦ iSeq j ω') k
  rw [heq.2.2.2.2.2.2.1, heq.2.2.1, sum_norm_dr_residual_sq_eq hA hB hβ]
  ring

/-- Almost-sure convergence of the server iterates $\{\hat{u}^k\}$ of `AcFedDR` to a random
solution $x^\star \in \mathrm{zer}(\frac{1}{n}\sum_i A_i + B)$ in finite-dimensional Euclidean
spaces. -/
theorem acFedDR_ae_tendsto_zeroSet [FiniteDimensional ℝ H]
    {A : Fin n → H → Set H} {B : H → Set H} {p : Fin n → ℝ} {iSeq : ℕ → Ω → Fin n}
    {ω β ν : ℝ} {uStar : PiLp 2 (fun _ : Fin n ↦ H)}
    (hSamp : IsBlockSampling p iSeq ℱ μ)
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B)
    (huStar : fedDrOp A B β uStar = 0)
    (hν : 3 < ν) (hβ : 0 < β) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β * p i) (u₀ : H) :
    ∀ᵐ ω' ∂μ, ∃ xStar : H, xStar ∈ zeroSet (finiteSumOp A B) ∧
      Filter.Tendsto
        (fun k ↦ acFedDRUHat A B p ω β (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
          (fun j ↦ iSeq j ω') k)
        Filter.atTop (nhds xStar) := by
  have hνPos : 0 < ν := by linarith
  have hθ : ∀ m, arcogTheta ν m ≠ 0 := arcogTheta_ne_zero hνPos
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hae := arcog_ae_tendsto_zeroSet (constVec n u₀) hSamp
    (isWeightedCocoercive_fedDrOp hA hB hβ) huStar (fun _ ↦ hβ) (fun _ ↦ le_rfl) hν hω hωβ
  filter_upwards [hae] with ω' ⟨uLim, huLimZero, huLimTendsto⟩
  let xLim : H := resolvent B β ((n : ℝ)⁻¹ • ∑ i : Fin n, uLim i)
  refine ⟨xLim, (mem_zeroSet_finiteSum_iff_fedDrOp hA hB hβ xLim).mpr ⟨uLim, huLimZero, rfl⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hNormZero : Filter.Tendsto
      (fun k ↦ ‖arcogSeq (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
        (constVec n u₀) (fun j ↦ iSeq j ω') k - uLim‖) Filter.atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp huLimTendsto
  have hSqZero : Filter.Tendsto
      (fun k ↦ (n : ℝ)⁻¹ * ‖arcogSeq (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
        (constVec n u₀) (fun j ↦ iSeq j ω') k - uLim‖ ^ 2) Filter.atTop (nhds 0) := by
    have h1 := (hNormZero.pow 2).const_mul (n : ℝ)⁻¹
    simpa only [zero_pow two_ne_zero, mul_zero] using h1
  have hSqrtZero : Filter.Tendsto
      (fun k ↦ Real.sqrt ((n : ℝ)⁻¹ *
        ‖arcogSeq (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
          (constVec n u₀) (fun j ↦ iSeq j ω') k - uLim‖ ^ 2))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hSqZero
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hSqrtZero
  have heq := acFedDR_eq_arcog A B hA hB p ω hβ hθ (arcogEta ν) (arcogTheta ν) u₀
    (fun j ↦ iSeq j ω') k
  rw [heq.2.2.2.2.2.2.1, heq.2.2.1]
  have hsq : ‖resolvent B β ((n : ℝ)⁻¹ • ∑ i : Fin n,
          arcogSeq (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
            (constVec n u₀) (fun j ↦ iSeq j ω') k i) - xLim‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ‖arcogSeq (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
        (constVec n u₀) (fun j ↦ iSeq j ω') k - uLim‖ ^ 2 := by
    have hle := norm_resolvent_avg_sub_sq_le hB hβ
      (arcogSeq (fedDrOp A B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν)
        (constVec n u₀) (fun j ↦ iSeq j ω') k) uLim
    refine hle.trans_eq ?_
    congr 1
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

end AcFedDRConvergence

/-! ### Block-Separable Forward-Backward and Douglas-Rachford ARCOG Convergence -/

section OperatorSplittingARCOG

/-- Weighted cocoercivity of the block-separable forward-backward splitting operator
`fbsOp (prodOp A) B lam` with uniform constant weight $\frac{\lambda(4\beta - \lambda)}{4\beta}$.
-/
theorem isWeightedCocoercive_fbsOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] {A : ι → H → Set H}
    (B : PiLp 2 (fun _ : ι ↦ H) → PiLp 2 (fun _ : ι ↦ H)) {β lam : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsCocoercive β B)
    (hβ : 0 < β) (hlam : 0 < lam) :
    IsWeightedCocoercive (fbsOp (prodOp A) B lam) (fun _ ↦ lam * (4 * β - lam) / (4 * β)) :=
  isWeightedCocoercive_const_iff_isCocoercive.mpr
    (isCocoercive_fbsOp (IsMaximalMonotone.prodOp hA) hB hβ hlam)

/-- **ARCOG forward-backward splitting convergence**: for a
maximally monotone block-separable operator $A = \prod_i A_i$ and a $\beta$-cocoercive operator $B$
on a finite-dimensional Euclidean block space, applying ARCOG to `fbsOp (prodOp A) B lam` with
$\beta > 0$, $\lambda > 0$, $0 < \beta_0 < \frac{\lambda(4\beta - \lambda)}{4\beta}$ (which forces
$\lambda < 4\beta$), $\nu > 3$, and $0 < \omega < 2\beta_0 p_i$ yields both $\mathcal{O}(1/k^2)$
expected rates and almost-sure convergence to a zero of $A + B$. -/
theorem arcog_fbs_convergence
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H]
    {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {mΩ : MeasurableSpace Ω} {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ : MeasureTheory.Filtration ℕ mΩ}
    {A : ι → H → Set H} {B : PiLp 2 (fun _ : ι ↦ H) → PiLp 2 (fun _ : ι ↦ H)}
    {p : ι → ℝ} {iSeq : ℕ → Ω → ι} {xStar : PiLp 2 (fun _ : ι ↦ H)}
    {β lam β₀ ω ν : ℝ} (x₀ : PiLp 2 (fun _ : ι ↦ H))
    (hSamp : IsBlockSampling p iSeq ℱ μ)
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsCocoercive β B)
    (hxStar : xStar ∈ zeroSet (opAdd (prodOp A) (ofFun B)))
    (hβ : 0 < β) (hlam : 0 < lam)
    (hβ0 : 0 < β₀) (hβ0Lt : β₀ < lam * (4 * β - lam) / (4 * β))
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β₀ * p i) :
    (∀ k : ℕ,
      ∫ ω', ‖fbsOp (prodOp A) B lam
          (arcogSeq (fbsOp (prodOp A) B lam) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ ≤
        8 * (arcogC0 p (fun _ ↦ lam * (4 * β - lam) / (4 * β)) (fun _ ↦ β₀) ω ν +
            2 * ω * arcogC2 p (fun _ ↦ lam * (4 * β - lam) / (4 * β)) (fun _ ↦ β₀) ω ν) /
          (ω ^ 2 * ((k : ℝ) + ν) ^ 2) * ‖x₀ - xStar‖ ^ 2) ∧
    (∀ᵐ ω' ∂μ, ∃ z ∈ zeroSet (opAdd (prodOp A) (ofFun B)),
      Filter.Tendsto
        (fun k ↦ arcogSeq (fbsOp (prodOp A) B lam) p ω (arcogTheta ν) (arcogEta ν)
          (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)
        Filter.atTop (nhds z)) := by
  have hGW := isWeightedCocoercive_fbsOp B hA hB hβ hlam
  have hG0 : fbsOp (prodOp A) B lam xStar = 0 :=
    (fbsOp_eq_zero_iff (IsMaximalMonotone.prodOp hA) hlam xStar).mp hxStar
  refine ⟨?_, ?_⟩
  · intro k
    exact arcog_rate_residual_bigO (β := fun _ ↦ β₀) x₀ hSamp hGW hG0 (fun _ ↦ hβ0)
      (fun _ ↦ hβ0Lt.le) hν hω hωβ k
  · have hae := arcog_ae_tendsto_zeroSet (β := fun _ ↦ β₀) x₀ hSamp hGW hG0 (fun _ ↦ hβ0)
      (fun _ ↦ hβ0Lt.le) hν hω hωβ
    filter_upwards [hae] with ω' ⟨z, hz0, hLim⟩
    exact ⟨z, (fbsOp_eq_zero_iff (IsMaximalMonotone.prodOp hA) hlam z).mpr hz0, hLim⟩

/-- **ARCOG Douglas-Rachford splitting convergence**: for
maximally monotone operators $A = \prod_i A_i$ and $B$ on a finite-dimensional Euclidean block
space, applying ARCOG to `drOp (prodOp A) B β` with $\beta > 0$, $0 < \beta_0 < \beta$,
$\nu > 3$, and $0 < \omega < 2\beta_0 p_i$ yields $\mathcal{O}(1/k^2)$ expected residual decay
and almost-sure convergence of $J_{\beta B}(u^k)$ to a solution in $\mathrm{zer}(A + B)$. -/
theorem arcog_dr_convergence
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H]
    {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {mΩ : MeasurableSpace Ω} {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ : MeasureTheory.Filtration ℕ mΩ}
    {A : ι → H → Set H} {B : PiLp 2 (fun _ : ι ↦ H) → Set (PiLp 2 (fun _ : ι ↦ H))}
    {p : ι → ℝ} {iSeq : ℕ → Ω → ι} {xStar : PiLp 2 (fun _ : ι ↦ H)}
    {β β₀ ω ν : ℝ} (u₀ : PiLp 2 (fun _ : ι ↦ H))
    (hSamp : IsBlockSampling p iSeq ℱ μ)
    (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B)
    (hxStar : xStar ∈ zeroSet (opAdd (prodOp A) B))
    (hβ : 0 < β) (hβ0 : 0 < β₀) (hβ0Lt : β₀ < β)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β₀ * p i) :
    ∃ uStar : PiLp 2 (fun _ : ι ↦ H),
      drOp (prodOp A) B β uStar = 0 ∧
      xStar = resolvent B β uStar ∧
      (∀ k : ℕ,
        ∫ ω', ‖drOp (prodOp A) B β
            (arcogSeq (drOp (prodOp A) B β) p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) u₀
              (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ ≤
          8 * (arcogC0 p (fun _ ↦ β) (fun _ ↦ β₀) ω ν +
              2 * ω * arcogC2 p (fun _ ↦ β) (fun _ ↦ β₀) ω ν) /
            (ω ^ 2 * ((k : ℝ) + ν) ^ 2) * ‖u₀ - uStar‖ ^ 2) ∧
      (∀ᵐ ω' ∂μ, ∃ xLim ∈ zeroSet (opAdd (prodOp A) B),
        Filter.Tendsto
          (fun k ↦ resolvent B β (arcogSeq (drOp (prodOp A) B β) p ω (arcogTheta ν)
            (arcogEta ν) (arcogTheta ν) u₀ (fun j ↦ iSeq j ω') k))
          Filter.atTop (nhds xLim)) := by
  have hAProd := IsMaximalMonotone.prodOp hA
  obtain ⟨uStar, huStar, hxEq⟩ := (mem_zeroSet_add_iff_drOp hAProd hB hβ xStar).mp hxStar
  have hGW : IsWeightedCocoercive (drOp (prodOp A) B β) (fun _ : ι ↦ β) :=
    isWeightedCocoercive_const_iff_isCocoercive.mpr (isCocoercive_drOp hAProd hB hβ)
  refine ⟨uStar, huStar, hxEq, ?_, ?_⟩
  · intro k
    exact arcog_rate_residual_bigO (β := fun _ ↦ β₀) u₀ hSamp hGW huStar (fun _ ↦ hβ0)
      (fun _ ↦ hβ0Lt.le) hν hω hωβ k
  · have hae := arcog_ae_tendsto_zeroSet (β := fun _ ↦ β₀) u₀ hSamp hGW huStar (fun _ ↦ hβ0)
      (fun _ ↦ hβ0Lt.le) hν hω hωβ
    have hCont : Continuous (resolvent B β) :=
      (hB.isFirmlyNonexpansive_resolvent hβ).lipschitzWith_one.continuous
    filter_upwards [hae] with ω' ⟨uLim, huLim0, huLim⟩
    refine ⟨resolvent B β uLim,
      (mem_zeroSet_add_iff_drOp hAProd hB hβ (resolvent B β uLim)).mpr ⟨uLim, huLim0, rfl⟩,
      (hCont.tendsto uLim).comp huLim⟩

end OperatorSplittingARCOG

end Papers.arxiv_2301_03113
