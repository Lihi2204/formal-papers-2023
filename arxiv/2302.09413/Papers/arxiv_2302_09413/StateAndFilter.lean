module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Igor Furtat, "New
   Dualities in Linear Systems and Optimal Output Control under Bounded Disturbances",
   arXiv:2302.09413 (v2), https://arxiv.org/abs/2302.09413. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Papers.arxiv_2302_09413.Defs

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Topology.Algebra.Order.Field

/-!
# Optimal State-Feedback and Filtering with Respect to the $\varepsilon$-Norm (`arXiv:2302.09413v2`)

Formalization of Section 3 (Synthesis: State-Feedback and Filtering) and the corresponding Appendix
proofs of Alexey Peregudin and Igor Furtat, *New Dualities in Linear Systems and Optimal Output
Control under Bounded Disturbances* (`arXiv:2302.09413v2`,
`main.tex`).

## Main declarations

- **Closed-loop realizations and Riccati predicates**:
  `Papers.arxiv_2302_09413.stateFeedbackClosedLoop`,
  `Papers.arxiv_2302_09413.stateFeedbackClosedLoop_def`,
  `Papers.arxiv_2302_09413.observerClosedLoop`,
  `Papers.arxiv_2302_09413.observerClosedLoop_def`,
  `Papers.arxiv_2302_09413.IsStateFeedbackRiccatiEq`,
  `Papers.arxiv_2302_09413.isStateFeedbackRiccatiEq_def`,
  `Papers.arxiv_2302_09413.isStateFeedbackRiccatiEq_iff`,
  `Papers.arxiv_2302_09413.IsFilterRiccatiEq`,
  `Papers.arxiv_2302_09413.isFilterRiccatiEq_def`,
  `Papers.arxiv_2302_09413.isFilterRiccatiEq_iff`,
  `Papers.arxiv_2302_09413.stateFeedbackOptimalGain`,
  `Papers.arxiv_2302_09413.stateFeedbackOptimalGain_def`,
  `Papers.arxiv_2302_09413.filterOptimalGain`,
  `Papers.arxiv_2302_09413.filterOptimalGain_def`,
  `Papers.arxiv_2302_09413.isFilterRiccatiEq_iff_stateFeedback_transpose`,
  `Papers.arxiv_2302_09413.transpose_filterOptimalGain`.
- **Lyapunov, Hurwitz, and $\varepsilon(\alpha)$-norm bridges**:
  `Papers.arxiv_2302_09413.shifted_lyap_left`,
  `Papers.arxiv_2302_09413.shifted_lyap_right`,
  `Papers.arxiv_2302_09413.isHurwitzStable_of_add_smul_one_nonneg`,
  `Papers.arxiv_2302_09413.infiniteControllabilityGramian_shifted_eq`,
  `Papers.arxiv_2302_09413.infiniteObservabilityGramian_shifted_eq`,
  `Papers.arxiv_2302_09413.trace_mul_eq_trace_of_alpha_lyapunov`,
  `Papers.arxiv_2302_09413.epsAlphaNormSq_nonneg`,
  `Papers.arxiv_2302_09413.epsAlphaNormSq_eq_trace_of_alpha_reachability`,
  `Papers.arxiv_2302_09413.epsAlphaNormSq_eq_trace_of_alpha_observability`,
  `Papers.arxiv_2302_09413.epsAlphaNormSq_transpose`,
  `Papers.arxiv_2302_09413.isStateFeedbackRiccatiEq_iff_isContinuousARE`,
  `Papers.arxiv_2302_09413.stateFeedbackOptimalGain_closedLoop_lyap`,
  `Papers.arxiv_2302_09413.filterOptimalGain_closedLoop_lyap`.
- **Counterexamples to literal stabilizability/detectability formulations**:
  `Papers.arxiv_2302_09413.not_pr_Q_solvable_stabilizable`,
  `Papers.arxiv_2302_09413.not_pr_P_solvable_detectable`.
- **State-feedback synthesis**:
  `Papers.arxiv_2302_09413.existsUnique_stateFeedbackRiccati_of_shift_stabilizable`,
  `Papers.arxiv_2302_09413.existsUnique_stateFeedbackRiccati_of_controllable`,
  `Papers.arxiv_2302_09413.optimal_stateFeedback_epsAlpha`,
  `Papers.arxiv_2302_09413.existsUnique_stateFeedbackZeroShiftRiccati`,
  `Papers.arxiv_2302_09413.stateFeedbackRiccati_loewner_lower_bound`,
  `Papers.arxiv_2302_09413.stateFeedback_epsAlpha_blowup_near_zero`.
- **Optimal filtering**:
  `Papers.arxiv_2302_09413.existsUnique_filterRiccati_of_shift_detectable`,
  `Papers.arxiv_2302_09413.existsUnique_filterRiccati_of_observable`,
  `Papers.arxiv_2302_09413.optimal_filter_epsAlpha`,
  `Papers.arxiv_2302_09413.existsUnique_filterZeroShiftRiccati`,
  `Papers.arxiv_2302_09413.filterRiccati_loewner_lower_bound`,
  `Papers.arxiv_2302_09413.filter_epsAlpha_blowup_near_zero`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.09413v2`), Section 3 and Appendix Subsection
"Proofs for Section 3":
- Proposition 5:
  `Papers.arxiv_2302_09413.existsUnique_stateFeedbackRiccati_of_shift_stabilizable`,
  `Papers.arxiv_2302_09413.existsUnique_stateFeedbackRiccati_of_controllable` (with
  counterexample `Papers.arxiv_2302_09413.not_pr_Q_solvable_stabilizable`).
- Theorem 6:
  `Papers.arxiv_2302_09413.optimal_stateFeedback_epsAlpha`.
- Proposition 6:
  `Papers.arxiv_2302_09413.stateFeedbackRiccati_loewner_lower_bound`,
  `Papers.arxiv_2302_09413.stateFeedback_epsAlpha_blowup_near_zero`.
- Proposition 7:
  `Papers.arxiv_2302_09413.existsUnique_filterRiccati_of_shift_detectable`,
  `Papers.arxiv_2302_09413.existsUnique_filterRiccati_of_observable` (with counterexample
  `Papers.arxiv_2302_09413.not_pr_P_solvable_detectable`).
- Theorem 7:
  `Papers.arxiv_2302_09413.optimal_filter_epsAlpha`.
- Proposition 8:
  `Papers.arxiv_2302_09413.filterRiccati_loewner_lower_bound`,
  `Papers.arxiv_2302_09413.filter_epsAlpha_blowup_near_zero`.

## Formalization notes

- **Proposition 5 and Proposition 7**: The
  literal statements in Section 3 assume only stabilizability of $(A, B)$ for Proposition 5 and
  only detectability of $(C, A)$ for Proposition 7. Because the shifted Riccati equations operate
  on $A + \frac{\alpha}{2} I$, stabilizability of $(A, B)$ does not preserve stabilizability of
  $(A + \frac{\alpha}{2} I, B)$ when $\alpha / 2$ exceeds the decay rate of an uncontrollable
  stable mode (and dually for detectability). Explicit `Fin 2` counterexamples are formalized in
  `not_pr_Q_solvable_stabilizable` and `not_pr_P_solvable_detectable`, and sharp repaired
  existence/uniqueness theorems are proved under either shifted stabilizability/detectability or
  full controllability/observability.
- **Proposition 6 and Proposition 8**: The strict
  away-from-zero infimum property requires $B_w \neq 0$ (respectively $C_z \neq 0$); if $B_w = 0$
  then the trace vanishes identically for all $\alpha > 0$. This nondegeneracy hypothesis is made
  explicit.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_09413

open Filter Topology
open scoped Matrix

/-! ### 1. Closed-Loop Systems and Riccati Definitions -/

section Definitions

variable {n m m_bar k k_bar : Type*}

/-- Closed-loop strictly proper LTI system $\mathcal{S}_K$ formed by applying static state
feedback $u = K x$ to $\dot x = A x + B u + B_w w$, $z = C x + D u$. -/
def stateFeedbackClosedLoop (A : Matrix n n ℝ) (B_w : Matrix n m_bar ℝ) (C : Matrix k n ℝ)
    (D : Matrix k m ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) [Fintype m] :
    StrictProperLTI n m_bar k where
  A := A + B * K
  B := B_w
  C := C + D * K

/-- Definitional unfolding of `Papers.arxiv_2302_09413.stateFeedbackClosedLoop`. -/
theorem stateFeedbackClosedLoop_def (A : Matrix n n ℝ) (B_w : Matrix n m_bar ℝ)
    (C : Matrix k n ℝ) (D : Matrix k m ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) [Fintype m] :
    stateFeedbackClosedLoop A B_w C D B K = ⟨A + B * K, B_w, C + D * K⟩ := rfl

@[simp, grind =]
theorem stateFeedbackClosedLoop_A (A : Matrix n n ℝ) (B_w : Matrix n m_bar ℝ)
    (C : Matrix k n ℝ) (D : Matrix k m ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) [Fintype m] :
    (stateFeedbackClosedLoop A B_w C D B K).A = A + B * K := rfl

@[simp, grind =]
theorem stateFeedbackClosedLoop_B (A : Matrix n n ℝ) (B_w : Matrix n m_bar ℝ)
    (C : Matrix k n ℝ) (D : Matrix k m ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) [Fintype m] :
    (stateFeedbackClosedLoop A B_w C D B K).B = B_w := rfl

@[simp, grind =]
theorem stateFeedbackClosedLoop_C (A : Matrix n n ℝ) (B_w : Matrix n m_bar ℝ)
    (C : Matrix k n ℝ) (D : Matrix k m ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) [Fintype m] :
    (stateFeedbackClosedLoop A B_w C D B K).C = C + D * K := rfl

/-- Closed-loop observer error system $\mathcal{S}_L$ for $e = x - \hat x$:
$\dot e = (A + L C) e + (B + L D) w$, $z = C_z e$. -/
def observerClosedLoop (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix k n ℝ)
    (D : Matrix k m ℝ) (C_z : Matrix k_bar n ℝ) (L : Matrix n k ℝ) [Fintype k] :
    StrictProperLTI n m k_bar where
  A := A + L * C
  B := B + L * D
  C := C_z

/-- Definitional unfolding of `Papers.arxiv_2302_09413.observerClosedLoop`. -/
theorem observerClosedLoop_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix k n ℝ)
    (D : Matrix k m ℝ) (C_z : Matrix k_bar n ℝ) (L : Matrix n k ℝ) [Fintype k] :
    observerClosedLoop A B C D C_z L = ⟨A + L * C, B + L * D, C_z⟩ := rfl

@[simp, grind =]
theorem observerClosedLoop_A (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix k n ℝ)
    (D : Matrix k m ℝ) (C_z : Matrix k_bar n ℝ) (L : Matrix n k ℝ) [Fintype k] :
    (observerClosedLoop A B C D C_z L).A = A + L * C := rfl

@[simp, grind =]
theorem observerClosedLoop_B (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix k n ℝ)
    (D : Matrix k m ℝ) (C_z : Matrix k_bar n ℝ) (L : Matrix n k ℝ) [Fintype k] :
    (observerClosedLoop A B C D C_z L).B = B + L * D := rfl

@[simp, grind =]
theorem observerClosedLoop_C (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix k n ℝ)
    (D : Matrix k m ℝ) (C_z : Matrix k_bar n ℝ) (L : Matrix n k ℝ) [Fintype k] :
    (observerClosedLoop A B C D C_z L).C = C_z := rfl

end Definitions

section RiccatiPredicates

variable {n m k : Type*} [Fintype n] [Fintype m] [Fintype k]

/-- State-feedback parameter-dependent Riccati equation: $Q \succ 0$ and
$Q A + A^\top Q + \alpha Q - \alpha Q B (D^\top D)^{-1} B^\top Q + \alpha^{-1} C^\top C = 0$. -/
def IsStateFeedbackRiccatiEq [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix k n ℝ) (D : Matrix k m ℝ) (α : ℝ) (Q : Matrix n n ℝ) : Prop :=
  Q.PosDef ∧
    Q * A + Aᵀ * Q + α • Q - α • (Q * B * (Dᵀ * D)⁻¹ * Bᵀ * Q) + α⁻¹ • (Cᵀ * C) = 0

/-- Definitional unfolding of `Papers.arxiv_2302_09413.IsStateFeedbackRiccatiEq`. -/
theorem isStateFeedbackRiccatiEq_def [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix k n ℝ) (D : Matrix k m ℝ) (α : ℝ) (Q : Matrix n n ℝ) :
    IsStateFeedbackRiccatiEq A B C D α Q =
      (Q.PosDef ∧
        Q * A + Aᵀ * Q + α • Q - α • (Q * B * (Dᵀ * D)⁻¹ * Bᵀ * Q) + α⁻¹ • (Cᵀ * C) = 0) :=
  rfl

/-- Characterization of `Papers.arxiv_2302_09413.IsStateFeedbackRiccatiEq`. -/
@[grind =]
theorem isStateFeedbackRiccatiEq_iff [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix k n ℝ) (D : Matrix k m ℝ) (α : ℝ) (Q : Matrix n n ℝ) :
    IsStateFeedbackRiccatiEq A B C D α Q ↔
      Q.PosDef ∧
        Q * A + Aᵀ * Q + α • Q - α • (Q * B * (Dᵀ * D)⁻¹ * Bᵀ * Q) + α⁻¹ • (Cᵀ * C) = 0 :=
  Iff.rfl

/-- Filtering parameter-dependent Riccati equation: $P \succ 0$ and
$A P + P A^\top + \alpha P - \alpha P C^\top (D D^\top)^{-1} C P + \alpha^{-1} B B^\top = 0$. -/
def IsFilterRiccatiEq [DecidableEq k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix k n ℝ) (D : Matrix k m ℝ) (α : ℝ) (P : Matrix n n ℝ) : Prop :=
  P.PosDef ∧
    A * P + P * Aᵀ + α • P - α • (P * Cᵀ * (D * Dᵀ)⁻¹ * C * P) + α⁻¹ • (B * Bᵀ) = 0

/-- Definitional unfolding of `Papers.arxiv_2302_09413.IsFilterRiccatiEq`. -/
theorem isFilterRiccatiEq_def [DecidableEq k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix k n ℝ) (D : Matrix k m ℝ) (α : ℝ) (P : Matrix n n ℝ) :
    IsFilterRiccatiEq A B C D α P =
      (P.PosDef ∧
        A * P + P * Aᵀ + α • P - α • (P * Cᵀ * (D * Dᵀ)⁻¹ * C * P) + α⁻¹ • (B * Bᵀ) = 0) :=
  rfl

/-- Characterization of `Papers.arxiv_2302_09413.IsFilterRiccatiEq`. -/
@[grind =]
theorem isFilterRiccatiEq_iff [DecidableEq k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix k n ℝ) (D : Matrix k m ℝ) (α : ℝ) (P : Matrix n n ℝ) :
    IsFilterRiccatiEq A B C D α P ↔
      P.PosDef ∧
        A * P + P * Aᵀ + α • P - α • (P * Cᵀ * (D * Dᵀ)⁻¹ * C * P) + α⁻¹ • (B * Bᵀ) = 0 :=
  Iff.rfl

/-- Optimal state-feedback gain $K = -\alpha (D^\top D)^{-1} B^\top Q_\alpha$. -/
def stateFeedbackOptimalGain [DecidableEq m] (B : Matrix n m ℝ) (D : Matrix k m ℝ)
    (α : ℝ) (Q : Matrix n n ℝ) : Matrix m n ℝ :=
  -(α • ((Dᵀ * D)⁻¹ * Bᵀ * Q))

/-- Definitional unfolding of `Papers.arxiv_2302_09413.stateFeedbackOptimalGain`. -/
theorem stateFeedbackOptimalGain_def [DecidableEq m] (B : Matrix n m ℝ) (D : Matrix k m ℝ)
    (α : ℝ) (Q : Matrix n n ℝ) :
    stateFeedbackOptimalGain B D α Q = -(α • ((Dᵀ * D)⁻¹ * Bᵀ * Q)) := rfl

/-- Optimal observer gain $L = -\alpha P_\alpha C^\top (D D^\top)^{-1}$. -/
def filterOptimalGain [DecidableEq k] (C : Matrix k n ℝ) (D : Matrix k m ℝ)
    (α : ℝ) (P : Matrix n n ℝ) : Matrix n k ℝ :=
  -(α • (P * Cᵀ * (D * Dᵀ)⁻¹))

/-- Definitional unfolding of `Papers.arxiv_2302_09413.filterOptimalGain`. -/
theorem filterOptimalGain_def [DecidableEq k] (C : Matrix k n ℝ) (D : Matrix k m ℝ)
    (α : ℝ) (P : Matrix n n ℝ) :
    filterOptimalGain C D α P = -(α • (P * Cᵀ * (D * Dᵀ)⁻¹)) := rfl

/-- Transpose duality between `IsFilterRiccatiEq` and `IsStateFeedbackRiccatiEq`. -/
theorem isFilterRiccatiEq_iff_stateFeedback_transpose [DecidableEq k] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix k n ℝ) (D : Matrix k m ℝ) (α : ℝ) (P : Matrix n n ℝ) :
    IsFilterRiccatiEq A B C D α P ↔ IsStateFeedbackRiccatiEq Aᵀ Cᵀ Bᵀ Dᵀ α P := by
  simp only [isFilterRiccatiEq_iff, isStateFeedbackRiccatiEq_iff, Matrix.transpose_transpose]
  refine and_congr_right fun _ ↦ ?_
  rw [add_comm (A * P) (P * Aᵀ)]

/-- Transpose duality relating `filterOptimalGain` and `stateFeedbackOptimalGain` for symmetric
`P`. -/
theorem transpose_filterOptimalGain [DecidableEq k] (C : Matrix k n ℝ) (D : Matrix k m ℝ)
    (α : ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm) :
    (filterOptimalGain C D α P)ᵀ = stateFeedbackOptimalGain Cᵀ Dᵀ α P := by
  have hDD_symm : (D * Dᵀ).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  have hDD_inv_symm : (D * Dᵀ)⁻¹.IsSymm := hDD_symm.inv
  rw [filterOptimalGain_def, stateFeedbackOptimalGain_def, Matrix.transpose_neg,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, hP.eq, hDD_inv_symm.eq, Matrix.mul_assoc]

end RiccatiPredicates

/-! ### 2. Hurwitz Shift, Matrix Positivity, and $\varepsilon(\alpha)$-Norm Bridges -/

section Bridges

private lemma inv_smul_of_isUnit {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≠ 0)
    {M : Matrix n n ℝ} (hM : IsUnit M) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hdet_cm : IsUnit (c • M).det := by
    rw [Matrix.det_smul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hc) hdet.ne_zero)
  have hprod : (c • M) * (c⁻¹ • M⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ hdet]
  calc (c • M)⁻¹ = (c • M)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (c • M)⁻¹ * ((c • M) * (c⁻¹ • M⁻¹)) := by rw [hprod]
    _ = ((c • M)⁻¹ * (c • M)) * (c⁻¹ • M⁻¹) := (Matrix.mul_assoc _ _ _).symm
    _ = c⁻¹ • M⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdet_cm, Matrix.one_mul]

private lemma posDef_transpose_mul_self_of_isUnit {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] (D : Matrix k m ℝ) (hD : IsUnit (Dᵀ * D)) :
    (Dᵀ * D).PosDef := by
  have hpsd : (Dᵀ * D).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self D
  exact hpsd.posDef_iff_isUnit.mpr hD

private lemma posSemidef_transpose_mul_mul_real {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_mul_mul_transpose_real {n m : Type*} [Fintype n] [Finite m]
    (M : Matrix m n ℝ) {S : Matrix n n ℝ} (hS : S.PosSemidef) : (M * S * Mᵀ).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.mul_mul_conjTranspose_same M

private lemma trace_pos_of_posDef_sandwich {n m : Type*} [Fintype n] [Fintype m]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) {B : Matrix n m ℝ} (hB : B ≠ 0) :
    0 < (Bᵀ * Q * B).trace := by
  have hne : ∃ i j, B i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hB (Matrix.ext h)
  obtain ⟨i₀, j₀, hij⟩ := hne
  let v : n → ℝ := fun i ↦ B i j₀
  have hv : v ≠ 0 := fun h0 ↦ hij (congrFun h0 i₀)
  have hpos_entry : 0 < (Bᵀ * Q * B) j₀ j₀ := by
    have hq : (Bᵀ * Q * B) j₀ j₀ = v ⬝ᵥ (Q *ᵥ v) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, v,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hq]
    simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hv
  have hpsd : (Bᵀ * Q * B).PosSemidef := posSemidef_transpose_mul_mul_real B hQ.posSemidef
  have hsum : (Bᵀ * Q * B) j₀ j₀ ≤ ∑ j : m, (Bᵀ * Q * B) j j :=
    Finset.single_le_sum (fun j _ ↦ hpsd.diag_nonneg (i := j)) (Finset.mem_univ j₀)
  exact lt_of_lt_of_le hpos_entry hsum

private lemma smul_inv_sqrt_mul_self_eq {α : ℝ} (hα : 0 < α) :
    (Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹ = α⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt hα.le]

/-- Left-multiplication shifted Lyapunov expansion
$(A + \frac{\alpha}{2} I) P + P (A + \frac{\alpha}{2} I)^\top = A P + P A^\top + \alpha P$. -/
theorem shifted_lyap_left {n : Type*} [Fintype n] [DecidableEq n]
    (A P : Matrix n n ℝ) (α : ℝ) :
    (A + (α / 2) • (1 : Matrix n n ℝ)) * P +
        P * (A + (α / 2) • (1 : Matrix n n ℝ))ᵀ =
      A * P + P * Aᵀ + α • P := by
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    add_assoc (A * P) ((α / 2) • P), add_comm ((α / 2) • P) (P * Aᵀ + (α / 2) • P),
    add_assoc (P * Aᵀ) ((α / 2) • P) ((α / 2) • P), ← add_smul, add_halves, ← add_assoc]

/-- Right-multiplication shifted Lyapunov expansion
$Q (A + \frac{\alpha}{2} I) + (A + \frac{\alpha}{2} I)^\top Q = Q A + A^\top Q + \alpha Q$. -/
theorem shifted_lyap_right {n : Type*} [Fintype n] [DecidableEq n]
    (A Q : Matrix n n ℝ) (α : ℝ) :
    Q * (A + (α / 2) • (1 : Matrix n n ℝ)) +
        (A + (α / 2) • (1 : Matrix n n ℝ))ᵀ * Q =
      Q * A + Aᵀ * Q + α • Q := by
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    add_assoc (Q * A) ((α / 2) • Q), add_comm ((α / 2) • Q) (Aᵀ * Q + (α / 2) • Q),
    add_assoc (Aᵀ * Q) ((α / 2) • Q) ((α / 2) • Q), ← add_smul, add_halves, ← add_assoc]

/-- If `0 ≤ c` and `M + c • 1` is Hurwitz stable, then `M` is Hurwitz stable. -/
theorem isHurwitzStable_of_add_smul_one_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hM : (M + c • (1 : Matrix n n ℝ)).IsHurwitzStable) :
    M.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hMv
  have hlt := (Matrix.isHurwitzStable_add_smul_one_iff M c).mp hM z v hv hMv
  linarith

/-- Duality identity for solutions of the parameter-$\alpha$ controllability and observability
Lyapunov equations: for $\alpha \neq 0$, $\mathrm{trace}(C P C^\top) = \mathrm{trace}(B^\top Q B)$.
-/
theorem trace_mul_eq_trace_of_alpha_lyapunov {n m k : Type*} [Fintype n] [Fintype m] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix k n ℝ} {P Q : Matrix n n ℝ}
    {α : ℝ} (hα : α ≠ 0)
    (hP : A * P + P * Aᵀ + α • P + α⁻¹ • (B * Bᵀ) = 0)
    (hQ : Q * A + Aᵀ * Q + α • Q + α⁻¹ • (Cᵀ * C) = 0) :
    (C * P * Cᵀ).trace = (Bᵀ * Q * B).trace := by
  have hP' : A * P + P * Aᵀ + α • P = -(α⁻¹ • (B * Bᵀ)) := eq_neg_of_add_eq_zero_left hP
  have hQ' : Q * A + Aᵀ * Q + α • Q = -(α⁻¹ • (Cᵀ * C)) := eq_neg_of_add_eq_zero_left hQ
  have hcomm1 : (Aᵀ * (Q * P)).trace = (Q * (P * Aᵀ)).trace := by
    rw [Matrix.trace_mul_comm Aᵀ (Q * P), Matrix.mul_assoc Q P Aᵀ]
  have hcomm2 : (Cᵀ * (C * P)).trace = (C * P * Cᵀ).trace := by
    rw [Matrix.trace_mul_comm Cᵀ (C * P)]
  have hcomm3 : (Q * (B * Bᵀ)).trace = (Bᵀ * Q * B).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (Q * B) Bᵀ, Matrix.mul_assoc]
  have hid :
      ((Q * A + Aᵀ * Q + α • Q) * P).trace = (Q * (A * P + P * Aᵀ + α • P)).trace := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.mul_assoc]
    rw [hcomm1]
  rw [hQ', hP', Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_neg, Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.mul_assoc Cᵀ C P, hcomm2, hcomm3, smul_eq_mul, smul_eq_mul] at hid
  exact mul_left_cancel₀ (inv_ne_zero hα) (neg_inj.mp hid)

/-- The squared $\varepsilon(\alpha)$-norm is always nonnegative. -/
theorem epsAlphaNormSq_nonneg {n m k : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype k] (S : StrictProperLTI n m k) (α : ℝ) :
    0 ≤ epsAlphaNormSq S α := by
  rw [epsAlphaNormSq_def]
  exact (posSemidef_mul_mul_transpose_real S.C
    (Matrix.posSemidef_infiniteControllabilityGramian (S.A + (α / 2) • 1)
      ((Real.sqrt α)⁻¹ • S.B))).trace_nonneg

/-- The shifted infinite controllability Gramian solves the $\alpha$-reachability Lyapunov
equation $A P + P A^\top + \alpha P + \alpha^{-1} B B^\top = 0$ when $\alpha > 0$ and
$A + \frac{\alpha}{2} I$ is Hurwitz stable. -/
theorem infiniteControllabilityGramian_shifted_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℝ} (B : Matrix n m ℝ) {α : ℝ} (hα : 0 < α)
    (hH : (A + (α / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable) :
    let P := Matrix.infiniteControllabilityGramian (A + (α / 2) • 1) ((Real.sqrt α)⁻¹ • B)
    A * P + P * Aᵀ + α • P + α⁻¹ • (B * Bᵀ) = 0 := by
  intro P
  have hP := hH.mul_infiniteControllabilityGramian_add_mul_transpose ((Real.sqrt α)⁻¹ • B)
  have hR : ((Real.sqrt α)⁻¹ • B) * ((Real.sqrt α)⁻¹ • B)ᵀ = α⁻¹ • (B * Bᵀ) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      smul_inv_sqrt_mul_self_eq hα]
  change (A + (α / 2) • 1) * P + P * (A + (α / 2) • 1)ᵀ =
    -(((Real.sqrt α)⁻¹ • B) * ((Real.sqrt α)⁻¹ • B)ᵀ) at hP
  rw [shifted_lyap_left, hR] at hP
  exact add_eq_zero_iff_eq_neg.mpr hP

/-- The shifted infinite observability Gramian solves the $\alpha$-observability Lyapunov
equation $Q A + A^\top Q + \alpha Q + \alpha^{-1} C^\top C = 0$ when $\alpha > 0$ and
$A + \frac{\alpha}{2} I$ is Hurwitz stable. -/
theorem infiniteObservabilityGramian_shifted_eq {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] {A : Matrix n n ℝ} (C : Matrix k n ℝ) {α : ℝ} (hα : 0 < α)
    (hH : (A + (α / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable) :
    let Q := Matrix.infiniteControllabilityGramian (Aᵀ + (α / 2) • 1) ((Real.sqrt α)⁻¹ • Cᵀ)
    Q * A + Aᵀ * Q + α • Q + α⁻¹ • (Cᵀ * C) = 0 := by
  intro Q
  have hHt : (Aᵀ + (α / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable := by
    rw [← Matrix.transpose_one, ← Matrix.transpose_smul, ← Matrix.transpose_add]
    exact hH.transpose
  have hQ := infiniteControllabilityGramian_shifted_eq Cᵀ hα hHt
  change Aᵀ * Q + Q * Aᵀᵀ + α • Q + α⁻¹ • (Cᵀ * Cᵀᵀ) = 0 at hQ
  rw [Matrix.transpose_transpose, Matrix.transpose_transpose, add_comm (Aᵀ * Q) (Q * A)] at hQ
  exact hQ

/-- Evaluation of `epsAlphaNormSq` via any solution `P` of the $\alpha$-reachability Lyapunov
equation when $A + \frac{\alpha}{2} I$ is Hurwitz stable and $\alpha > 0$. -/
theorem epsAlphaNormSq_eq_trace_of_alpha_reachability {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k] {S : StrictProperLTI n m k} {α : ℝ} {P : Matrix n n ℝ}
    (hα : 0 < α) (hH : (S.A + (α / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable)
    (hP : S.A * P + P * S.Aᵀ + α • P + α⁻¹ • (S.B * S.Bᵀ) = 0) :
    epsAlphaNormSq S α = (S.C * P * S.Cᵀ).trace := by
  have hP_lyap :
      (S.A + (α / 2) • (1 : Matrix n n ℝ)) * P +
          P * (S.A + (α / 2) • (1 : Matrix n n ℝ))ᵀ =
        -(((Real.sqrt α)⁻¹ • S.B) * ((Real.sqrt α)⁻¹ • S.B)ᵀ) := by
    have hR : ((Real.sqrt α)⁻¹ • S.B) * ((Real.sqrt α)⁻¹ • S.B)ᵀ = α⁻¹ • (S.B * S.Bᵀ) := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_inv_sqrt_mul_self_eq hα]
    rw [shifted_lyap_left, hR]
    exact eq_neg_of_add_eq_zero_left hP
  have hP_eq :
      P = Matrix.infiniteControllabilityGramian (S.A + (α / 2) • 1) ((Real.sqrt α)⁻¹ • S.B) :=
    hH.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hP_lyap
  rw [epsAlphaNormSq_def, ← hP_eq]

/-- Dual evaluation of `epsAlphaNormSq` via any solution `Q` of the $\alpha$-observability
Lyapunov equation when $A + \frac{\alpha}{2} I$ is Hurwitz stable and $\alpha > 0$. -/
theorem epsAlphaNormSq_eq_trace_of_alpha_observability {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k] {S : StrictProperLTI n m k} {α : ℝ} {Q : Matrix n n ℝ}
    (hα : 0 < α) (hH : (S.A + (α / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable)
    (hQ : Q * S.A + S.Aᵀ * Q + α • Q + α⁻¹ • (S.Cᵀ * S.C) = 0) :
    epsAlphaNormSq S α = (S.Bᵀ * Q * S.B).trace := by
  rw [epsAlphaNormSq_def]
  exact trace_mul_eq_trace_of_alpha_lyapunov hα.ne'
    (infiniteControllabilityGramian_shifted_eq S.B hα hH) hQ

/-- Transpose invariance of `epsAlphaNormSq`: for $\alpha > 0$ and Hurwitz-stable
$A + \frac{\alpha}{2} I$, the transposed system `(Aᵀ, Cᵀ, Bᵀ)` has the same
$\varepsilon(\alpha)$-norm. -/
theorem epsAlphaNormSq_transpose {n m k : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype k] {S : StrictProperLTI n m k} {α : ℝ} (hα : 0 < α)
    (hH : (S.A + (α / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable) :
    epsAlphaNormSq ⟨S.Aᵀ, S.Cᵀ, S.Bᵀ⟩ α = epsAlphaNormSq S α := by
  rw [epsAlphaNormSq_def,
    epsAlphaNormSq_eq_trace_of_alpha_observability hα hH
      (infiniteObservabilityGramian_shifted_eq S.C hα hH)]
  simp only [Matrix.transpose_transpose]

/-- Equivalence between `IsStateFeedbackRiccatiEq` and `Matrix.IsContinuousARE` on the shifted
system $(A + \frac{\alpha}{2} I, B, \alpha^{-1} D^\top D, \alpha^{-1} C^\top C)$. -/
theorem isStateFeedbackRiccatiEq_iff_isContinuousARE {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix k n ℝ} {D : Matrix k m ℝ} {α : ℝ} (hα : 0 < α) (hD : IsUnit (Dᵀ * D))
    (Q : Matrix n n ℝ) :
    IsStateFeedbackRiccatiEq A B C D α Q ↔
      Q.PosDef ∧
        Matrix.IsContinuousARE (A + (α / 2) • (1 : Matrix n n ℝ)) B
          (α⁻¹ • (Dᵀ * D)) (α⁻¹ • (Cᵀ * C)) Q := by
  rw [isStateFeedbackRiccatiEq_iff, Matrix.isContinuousARE_iff, Matrix.careResidual_def]
  have hinv : (α⁻¹ • (Dᵀ * D))⁻¹ = α • (Dᵀ * D)⁻¹ := by
    rw [inv_smul_of_isUnit (inv_ne_zero hα.ne') hD, inv_inv]
  have hL :
      (A + (α / 2) • (1 : Matrix n n ℝ))ᵀ * Q + Q * (A + (α / 2) • (1 : Matrix n n ℝ)) -
          Q * B * (α • (Dᵀ * D)⁻¹) * Bᵀ * Q + α⁻¹ • (Cᵀ * C) =
        Q * A + Aᵀ * Q + α • Q - α • (Q * B * (Dᵀ * D)⁻¹ * Bᵀ * Q) + α⁻¹ • (Cᵀ * C) := by
    rw [add_comm ((A + (α / 2) • 1)ᵀ * Q), shifted_lyap_right, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul]
  refine ⟨fun ⟨hQ, heq⟩ ↦ ⟨hQ, hQ.isHermitian.isSymm, ?_⟩, fun ⟨hQ, _, heq⟩ ↦ ⟨hQ, ?_⟩⟩
  · rwa [hinv, hL]
  · rwa [hinv, hL] at heq

private lemma stateFeedback_output_expand {n m k : Type*} [Fintype m] [Fintype k]
    {C : Matrix k n ℝ} {D : Matrix k m ℝ} (hCD : Cᵀ * D = 0) (K : Matrix m n ℝ) :
    (C + D * K)ᵀ * (C + D * K) = Cᵀ * C + Kᵀ * (Dᵀ * D) * K := by
  have hDC : Dᵀ * C = 0 := by
    rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero]
    exact hCD
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.transpose_mul,
    Matrix.mul_assoc Kᵀ Dᵀ C, hDC, Matrix.mul_zero, zero_add,
    ← Matrix.mul_assoc Cᵀ D K, hCD, Matrix.zero_mul, add_zero]
  simp only [Matrix.mul_assoc]

/-- The optimal state-feedback gain $K_*$ renders $Q_\alpha$ a solution of the closed-loop
$\alpha$-observability Lyapunov equation for $(A + B K_*, C + D K_*)$. -/
theorem stateFeedbackOptimalGain_closedLoop_lyap {n m k : Type*} [Fintype n] [Fintype m]
    [Fintype k] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix k n ℝ}
    {D : Matrix k m ℝ} {α : ℝ} {Q_α : Matrix n n ℝ} (hα : 0 < α) (hCD : Cᵀ * D = 0)
    (hD : IsUnit (Dᵀ * D)) (hQ : IsStateFeedbackRiccatiEq A B C D α Q_α) :
    let K_star := stateFeedbackOptimalGain B D α Q_α
    Q_α * (A + B * K_star) + (A + B * K_star)ᵀ * Q_α + α • Q_α +
      α⁻¹ • ((C + D * K_star)ᵀ * (C + D * K_star)) = 0 := by
  intro K_star
  have hDinv_symm : (Dᵀ * D)⁻¹.IsSymm :=
    (posDef_transpose_mul_self_of_isUnit D hD).inv.isHermitian.isSymm
  have hDinvD : (Dᵀ * D)⁻¹ * (Dᵀ * D) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  have hQ_symm : Q_α.IsSymm := hQ.1.isHermitian.isSymm
  have h1 : Q_α * (B * K_star) = -(α • (Q_α * B * (Dᵀ * D)⁻¹ * Bᵀ * Q_α)) := by
    simp only [K_star, stateFeedbackOptimalGain_def, Matrix.mul_neg, Matrix.mul_smul,
      Matrix.mul_assoc]
  have h2 : (B * K_star)ᵀ * Q_α = -(α • (Q_α * B * (Dᵀ * D)⁻¹ * Bᵀ * Q_α)) := by
    simp only [K_star, stateFeedbackOptimalGain_def, Matrix.transpose_mul, Matrix.transpose_neg,
      Matrix.transpose_smul, Matrix.transpose_transpose, hQ_symm.eq, hDinv_symm.eq,
      Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc]
  have h3 : α⁻¹ • (K_starᵀ * (Dᵀ * D) * K_star) =
      α • (Q_α * B * (Dᵀ * D)⁻¹ * Bᵀ * Q_α) := by
    have hK_sq : K_starᵀ * (Dᵀ * D) * K_star =
        (α * α) • (Q_α * B * (Dᵀ * D)⁻¹ * Bᵀ * Q_α) := by
      simp only [K_star, stateFeedbackOptimalGain_def, Matrix.transpose_neg, Matrix.transpose_smul,
        Matrix.transpose_mul, Matrix.transpose_transpose, hQ_symm.eq, hDinv_symm.eq,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_neg, neg_neg,
        smul_smul]
      calc (α * α) • (Q_α * (B * (Dᵀ * D)⁻¹) * (Dᵀ * D) * ((Dᵀ * D)⁻¹ * Bᵀ * Q_α))
          = (α * α) • (Q_α * B * ((Dᵀ * D)⁻¹ * (Dᵀ * D)) * ((Dᵀ * D)⁻¹ * Bᵀ * Q_α)) := by
            simp only [Matrix.mul_assoc]
        _ = (α * α) • (Q_α * B * (Dᵀ * D)⁻¹ * Bᵀ * Q_α) := by
            rw [hDinvD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hK_sq, smul_smul, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  rw [stateFeedback_output_expand hCD, smul_add, Matrix.mul_add, Matrix.transpose_add,
    Matrix.add_mul, h1, h2, h3]
  have hcomb :
      Q_α * A + -(α • (Q_α * B * (Dᵀ * D)⁻¹ * Bᵀ * Q_α)) +
          (Aᵀ * Q_α + -(α • (Q_α * B * (Dᵀ * D)⁻¹ * Bᵀ * Q_α))) + α • Q_α +
          (α⁻¹ • (Cᵀ * C) + α • (Q_α * B * (Dᵀ * D)⁻¹ * Bᵀ * Q_α)) =
        Q_α * A + Aᵀ * Q_α + α • Q_α - α • (Q_α * B * (Dᵀ * D)⁻¹ * Bᵀ * Q_α) +
          α⁻¹ • (Cᵀ * C) := by
    abel
  rw [hcomb]
  exact hQ.2

/-- The optimal observer gain $L_*$ renders $P_\alpha$ a solution of the closed-loop
$\alpha$-reachability Lyapunov equation for $(A + L_* C, B + L_* D)$. -/
theorem filterOptimalGain_closedLoop_lyap {n m k : Type*} [Fintype n] [Fintype m] [Fintype k]
    [DecidableEq k] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix k n ℝ} {D : Matrix k m ℝ}
    {α : ℝ} {P_α : Matrix n n ℝ} (hα : 0 < α) (hBD : B * Dᵀ = 0) (hD : IsUnit (D * Dᵀ))
    (hP : IsFilterRiccatiEq A B C D α P_α) :
    let L_star := filterOptimalGain C D α P_α
    (A + L_star * C) * P_α + P_α * (A + L_star * C)ᵀ + α • P_α +
      α⁻¹ • ((B + L_star * D) * (B + L_star * D)ᵀ) = 0 := by
  intro L_star
  have hCD' : (Bᵀ)ᵀ * Dᵀ = 0 := by rwa [Matrix.transpose_transpose]
  have hD' : IsUnit ((Dᵀ)ᵀ * Dᵀ) := by simpa only [Matrix.transpose_transpose] using hD
  have hQ' : IsStateFeedbackRiccatiEq Aᵀ Cᵀ Bᵀ Dᵀ α P_α :=
    (isFilterRiccatiEq_iff_stateFeedback_transpose A B C D α P_α).mp hP
  have hlyap := stateFeedbackOptimalGain_closedLoop_lyap hα hCD' hD' hQ'
  have hL_tr : L_starᵀ = stateFeedbackOptimalGain Cᵀ Dᵀ α P_α :=
    transpose_filterOptimalGain C D α hP.1.isHermitian.isSymm
  rw [← hL_tr] at hlyap
  have hlyap' : P_α * (A + L_star * C)ᵀ + (A + L_star * C) * P_α + α • P_α +
      α⁻¹ • ((B + L_star * D) * (B + L_star * D)ᵀ) = 0 := by
    simpa only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose] using hlyap
  rwa [add_comm (P_α * (A + L_star * C)ᵀ) ((A + L_star * C) * P_α)] at hlyap'

end Bridges

/-! ### 3. Counterexamples to Literal Stabilizability/Detectability Formulations -/

section Counterexamples

/-- **Counterexample to literal Proposition 5**: for $n = 2$, $m = 1$,
$k = 3$, $A = -I_2$, $B = [1, 0]^\top$, $C = [[1, 0], [0, 1], [0, 0]]$, $D = [0, 0, 1]^\top$, and
$\alpha = 4 > 0$, $(A, B)$ is continuously stabilizable (indeed Hurwitz), $(C, A)$ is observable,
$C^\top D = 0$, $D^\top D = I_1$ is invertible, and $B$ has full column rank, yet the shifted
equation `\label{ricQ}` admits no positive semidefinite (hence no positive definite) solution. -/
theorem not_pr_Q_solvable_stabilizable :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let C : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let D : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 2 then 1 else 0
    Matrix.IsContinuousStabilizable A B ∧
      Matrix.IsObservable A C ∧
      Cᵀ * D = 0 ∧
      IsUnit (Dᵀ * D) ∧
      Function.Injective B.mulVec ∧
      (∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.PosSemidef →
        Q * A + Aᵀ * Q + (4 : ℝ) • Q -
          (4 : ℝ) • (Q * B * (Dᵀ * D)⁻¹ * Bᵀ * Q) + (4 : ℝ)⁻¹ • (Cᵀ * C) ≠ 0) ∧
      ¬ ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, IsStateFeedbackRiccatiEq A B C D 4 Q := by
  intro A B C D
  have hCtC : Cᵀ * C = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_three]
  have hDtD : Dᵀ * D = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [D, Matrix.mul_apply]
  have hCD : Cᵀ * D = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C, D, Matrix.mul_apply]
  have hB_inj : Function.Injective B.mulVec := by
    intro v₁ v₂ hv
    ext j
    fin_cases j
    have h0 := congrFun hv 0
    simpa [B, Matrix.mulVec, dotProduct] using h0
  have hobs : Matrix.IsObservable A C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    have h0 := hv 0
    rw [pow_zero, Matrix.mul_one] at h0
    ext i
    fin_cases i
    · simpa [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 0
    · simpa [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 1
  have hsharp := Matrix.careExistence_stabilizable_shift_sharpness_fin_two_witness
  dsimp only at hsharp
  obtain ⟨hstab, -, -, hno_psd⟩ := hsharp
  have hno : ∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.PosSemidef →
      Q * A + Aᵀ * Q + (4 : ℝ) • Q -
        (4 : ℝ) • (Q * B * (Dᵀ * D)⁻¹ * Bᵀ * Q) + (4 : ℝ)⁻¹ • (Cᵀ * C) ≠ 0 := by
    intro Q hQ hEq
    let Q4 : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • Q
    have hQ4_psd : Q4.PosSemidef := hQ.smul (by norm_num)
    have hQ4_symm : Q4.IsSymm := hQ4_psd.isHermitian.isSymm
    have hcare : Matrix.IsContinuousARE (A + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) B
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) Q4 := by
      refine ⟨hQ4_symm, ?_⟩
      rw [Matrix.careResidual_def]
      have hmul4 :
          (4 : ℝ) • (Q * A + Aᵀ * Q + (4 : ℝ) • Q -
            (4 : ℝ) • (Q * B * (Dᵀ * D)⁻¹ * Bᵀ * Q) + (4 : ℝ)⁻¹ • (Cᵀ * C)) = 0 := by
        rw [hEq, smul_zero]
      have hid :
          (A + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * Q4 +
              Q4 * (A + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
              Q4 * B * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * Bᵀ * Q4 +
              (1 : Matrix (Fin 2) (Fin 2) ℝ) =
            (4 : ℝ) • (Q * A + Aᵀ * Q + (4 : ℝ) • Q -
              (4 : ℝ) • (Q * B * (Dᵀ * D)⁻¹ * Bᵀ * Q) + (4 : ℝ)⁻¹ • (Cᵀ * C)) := by
        rw [hDtD, hCtC, inv_one, Matrix.mul_one]
        rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
        simp only [Q4, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, smul_add, smul_sub, smul_smul]
        module
      rw [hid, hmul4]
    exact hno_psd Q4 hQ4_psd hcare
  refine ⟨hstab, hobs, hCD, hDtD ▸ isUnit_one, hB_inj, hno, ?_⟩
  rintro ⟨Q, hQ⟩
  rw [isStateFeedbackRiccatiEq_iff] at hQ
  exact hno Q hQ.1.posSemidef hQ.2

/-- **Counterexample to literal Proposition 7**: dual to
`not_pr_Q_solvable_stabilizable`, for $n = 2$, $m = 3$, $k = 1$, $A = -I_2$,
$B = [[1, 0, 0], [0, 1, 0]]$, $C = [1, 0]$, $D = [0, 0, 1]$, and $\alpha = 4 > 0$, $(A, B)$ is
controllable, $(C, A)$ is continuously detectable, $B D^\top = 0$, $D D^\top = I_1$ is invertible,
and $C$ has full row rank, yet `\label{ricP}` admits no positive semidefinite (hence no positive
definite) solution. -/
theorem not_pr_P_solvable_detectable :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let D : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 2 then 1 else 0
    Matrix.IsControllable A B ∧
      Matrix.IsContinuousDetectable A C ∧
      B * Dᵀ = 0 ∧
      IsUnit (D * Dᵀ) ∧
      Function.Injective Cᵀ.mulVec ∧
      (∀ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosSemidef →
        A * P + P * Aᵀ + (4 : ℝ) • P -
          (4 : ℝ) • (P * Cᵀ * (D * Dᵀ)⁻¹ * C * P) + (4 : ℝ)⁻¹ • (B * Bᵀ) ≠ 0) ∧
      ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsFilterRiccatiEq A B C D 4 P := by
  intro A B C D
  have hQ := not_pr_Q_solvable_stabilizable
  dsimp only at hQ
  obtain ⟨hstabQ, hobsQ, hCDQ, hDtDQ, hBQ_inj, hnoQ, hnoRicQ⟩ := hQ
  have hAt : Aᵀ = A := by simp [A]
  have hBt : (Matrix.of fun i (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0)ᵀ = C := by
    ext i j; fin_cases i; fin_cases j <;> simp [C]
  have hCt : (Matrix.of fun (i : Fin 3) (j : Fin 2) ↦ if i.1 = j.1 then (1 : ℝ) else 0)ᵀ = B := by
    ext i j; simp [B, eq_comm]
  have hDt : (Matrix.of fun (i : Fin 3) (_ : Fin 1) ↦ if i = 2 then (1 : ℝ) else 0)ᵀ = D := by
    ext i j; fin_cases i; fin_cases j <;> simp [D]
  have hctrl : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_iff_isObservable_transpose_field, hAt, ← hCt]
    simpa [Matrix.transpose_transpose] using hobsQ
  have hdet : Matrix.IsContinuousDetectable A C := by
    rw [Matrix.isContinuousDetectable_iff_isContinuousStabilizable_transpose, hAt, ← hBt]
    simpa [Matrix.transpose_transpose] using hstabQ
  have hBD : B * Dᵀ = 0 := by
    rw [← hCt, ← hDt, Matrix.transpose_transpose]
    exact hCDQ
  have hDDt : IsUnit (D * Dᵀ) := by
    simpa only [← hDt, Matrix.transpose_transpose] using hDtDQ
  have hCt_inj : Function.Injective Cᵀ.mulVec := by
    simpa only [← hBt, Matrix.transpose_transpose] using hBQ_inj
  have hno : ∀ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosSemidef →
      A * P + P * Aᵀ + (4 : ℝ) • P -
        (4 : ℝ) • (P * Cᵀ * (D * Dᵀ)⁻¹ * C * P) + (4 : ℝ)⁻¹ • (B * Bᵀ) ≠ 0 := by
    intro P hP hEq
    refine hnoQ P hP ?_
    rw [← hBt, ← hCt, ← hDt, add_comm (A * P) (P * Aᵀ)] at hEq
    simpa only [A, Matrix.transpose_neg, Matrix.transpose_one,
      Matrix.transpose_transpose] using hEq
  refine ⟨hctrl, hdet, hBD, hDDt, hCt_inj, hno, ?_⟩
  rintro ⟨P, hP⟩
  rw [isFilterRiccatiEq_iff] at hP
  exact hno P hP.1.posSemidef hP.2

end Counterexamples

/-! ### 4. State-Feedback Synthesis -/

section StateFeedback

variable {n m m_bar k : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype m_bar] [Fintype k]

/-- **Repaired Proposition 5, sharp fixed-$\alpha$ form**: for
$\alpha > 0$, if $D^\top D$ is invertible, $(A + \frac{\alpha}{2} I, B)$ is continuously
stabilizable, and $(C, A)$ is observable, then `\label{ricQ}` admits a unique positive definite
solution $Q_\alpha \succ 0$. -/
theorem existsUnique_stateFeedbackRiccati_of_shift_stabilizable
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix k n ℝ} {D : Matrix k m ℝ} {α : ℝ}
    (hα : 0 < α) (hD : IsUnit (Dᵀ * D))
    (hstab : Matrix.IsContinuousStabilizable (A + (α / 2) • (1 : Matrix n n ℝ)) B)
    (hobs : Matrix.IsObservable A C) :
    ∃! Q : Matrix n n ℝ, IsStateFeedbackRiccatiEq A B C D α Q := by
  have hR_pos : (α⁻¹ • (Dᵀ * D)).PosDef :=
    (posDef_transpose_mul_self_of_isUnit D hD).smul (inv_pos.mpr hα)
  let Cα : Matrix k n ℝ := (Real.sqrt α)⁻¹ • C
  have hCα_sq : Cαᵀ * Cα = α⁻¹ • (Cᵀ * C) := by
    simp only [Cα, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      smul_inv_sqrt_mul_self_eq hα]
  have hobs_shift : Matrix.IsObservable (A + (α / 2) • (1 : Matrix n n ℝ)) Cα := by
    rw [Matrix.isObservable_smul_right_iff _ _ (inv_ne_zero (Real.sqrt_pos.mpr hα).ne'),
      Matrix.isObservable_add_smul_one_iff]
    exact hobs
  obtain ⟨⟨Q, ⟨hQ_pos, hQ_care⟩, huniq⟩, -⟩ :=
    Matrix.existsUnique_posDef_isContinuousARE_of_isObservable hR_pos hstab hobs_shift
  have hQ_eq : Q.PosDef ∧
      Matrix.IsContinuousARE (A + (α / 2) • (1 : Matrix n n ℝ)) B
        (α⁻¹ • (Dᵀ * D)) (α⁻¹ • (Cᵀ * C)) Q := ⟨hQ_pos, hCα_sq ▸ hQ_care⟩
  refine ⟨Q, (isStateFeedbackRiccatiEq_iff_isContinuousARE hα hD Q).mpr hQ_eq, fun Q' hQ' ↦ ?_⟩
  have hQ'_care := (isStateFeedbackRiccatiEq_iff_isContinuousARE hα hD Q').mp hQ'
  exact huniq Q' ⟨hQ'_care.1, hCα_sq.symm ▸ hQ'_care.2⟩

/-- **Repaired Proposition 5, all-$\alpha > 0$ controllable form**:
if $D^\top D$ is invertible, $(A, B)$ is controllable, and $(C, A)$ is observable, then for every
$\alpha > 0$, `\label{ricQ}` admits a unique positive definite solution $Q_\alpha \succ 0$. -/
theorem existsUnique_stateFeedbackRiccati_of_controllable
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix k n ℝ} {D : Matrix k m ℝ}
    (hD : IsUnit (Dᵀ * D)) (hctrl : Matrix.IsControllable A B) (hobs : Matrix.IsObservable A C)
    {α : ℝ} (hα : 0 < α) :
    ∃! Q : Matrix n n ℝ, IsStateFeedbackRiccatiEq A B C D α Q :=
  existsUnique_stateFeedbackRiccati_of_shift_stabilizable hα hD
    ((Matrix.isControllable_add_smul_one_iff A B (α / 2)).mpr hctrl).isContinuousStabilizable hobs

private lemma stateFeedback_gramian_lower_bound
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {B_w : Matrix n m_bar ℝ}
    {C : Matrix k n ℝ} {D : Matrix k m ℝ} {α : ℝ} {Q_α : Matrix n n ℝ}
    (hα : 0 < α) (hCD : Cᵀ * D = 0) (hD : IsUnit (Dᵀ * D))
    (hQ_care : Matrix.IsContinuousARE (A + (α / 2) • (1 : Matrix n n ℝ)) B
      (α⁻¹ • (Dᵀ * D)) (α⁻¹ • (Cᵀ * C)) Q_α)
    (K : Matrix m n ℝ) (hK_hurw : (A + B * K + (α / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable) :
    (B_wᵀ * Q_α * B_w).trace ≤
      epsAlphaNormSq (stateFeedbackClosedLoop A B_w C D B K) α := by
  have hR_pos : (α⁻¹ • (Dᵀ * D)).PosDef :=
    (posDef_transpose_mul_self_of_isUnit D hD).smul (inv_pos.mpr hα)
  let S_K := stateFeedbackClosedLoop A B_w C D B K
  let Y : Matrix n n ℝ :=
    Matrix.infiniteControllabilityGramian (S_K.Aᵀ + (α / 2) • 1) ((Real.sqrt α)⁻¹ • S_K.Cᵀ)
  have hY_symm : Y.IsSymm := Matrix.isSymm_infiniteControllabilityGramian _ _
  have hY_obs_eq : Y * S_K.A + S_K.Aᵀ * Y + α • Y + α⁻¹ • (S_K.Cᵀ * S_K.C) = 0 :=
    infiniteObservabilityGramian_shifted_eq S_K.C hα hK_hurw
  let A_K := S_K.A + (α / 2) • (1 : Matrix n n ℝ)
  have hAK_hurw : A_K.IsHurwitzStable := by simpa [A_K, S_K] using hK_hurw
  have hAK_eq : A + (α / 2) • (1 : Matrix n n ℝ) + B * K = A_K := by
    simp only [A_K, S_K, stateFeedbackClosedLoop_A]; abel
  have hY_care_lyap :
      (A + (α / 2) • (1 : Matrix n n ℝ) + B * K)ᵀ * Y +
          Y * (A + (α / 2) • (1 : Matrix n n ℝ) + B * K) +
          α⁻¹ • (Cᵀ * C) + Kᵀ * (α⁻¹ • (Dᵀ * D)) * K = 0 := by
    rw [hAK_eq, add_comm (A_Kᵀ * Y), shifted_lyap_right S_K.A Y α]
    have h2 : α⁻¹ • (Cᵀ * C) + Kᵀ * (α⁻¹ • (Dᵀ * D)) * K = α⁻¹ • (S_K.Cᵀ * S_K.C) := by
      simp only [S_K, stateFeedbackClosedLoop_C, stateFeedback_output_expand hCD, smul_add,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [add_assoc, h2]
    exact hY_obs_eq
  have hdiff_psd : (Y - Q_α).PosSemidef :=
    Matrix.posSemidef_sub_of_isContinuousARE_of_lyapunov_feedback
      hR_pos hQ_care hY_symm (hAK_eq ▸ hAK_hurw) hY_care_lyap
  have htr_le : (B_wᵀ * Q_α * B_w).trace ≤ (B_wᵀ * Y * B_w).trace := by
    have hnn := (posSemidef_transpose_mul_mul_real B_w hdiff_psd).trace_nonneg
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_nonneg] at hnn
    exact hnn
  rwa [epsAlphaNormSq_eq_trace_of_alpha_observability hα hK_hurw hY_obs_eq]

/-- **Theorem 6**: let $Q_\alpha \succ 0$ solve `\label{ricQ}` with
$C^\top D = 0$, invertible $D^\top D$, and observable $(C, A)$. Then
$K_* = -\alpha (D^\top D)^{-1} B^\top Q_\alpha$ renders both $A + B K_* + \frac{\alpha}{2} I$
and $A + B K_*$ Hurwitz stable, achieves
$\|\mathcal{S}_{K_*}\|_{\varepsilon(\alpha)} = \sqrt{\mathrm{trace}(B_w^\top Q_\alpha B_w)}$,
and minimizes $\|\mathcal{S}_K\|_{\varepsilon(\alpha)}$ over all gains $K$ for which
$A + B K + \frac{\alpha}{2} I$ is Hurwitz stable. -/
theorem optimal_stateFeedback_epsAlpha
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {B_w : Matrix n m_bar ℝ}
    {C : Matrix k n ℝ} {D : Matrix k m ℝ} {α : ℝ} {Q_α : Matrix n n ℝ}
    (hα : 0 < α) (hCD : Cᵀ * D = 0) (hD : IsUnit (Dᵀ * D)) (hobs : Matrix.IsObservable A C)
    (hQ : IsStateFeedbackRiccatiEq A B C D α Q_α) :
    let K_star := stateFeedbackOptimalGain B D α Q_α
    (A + B * K_star + (α / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable ∧
      (A + B * K_star).IsHurwitzStable ∧
      epsAlphaNormSq (stateFeedbackClosedLoop A B_w C D B K_star) α =
        (B_wᵀ * Q_α * B_w).trace ∧
      epsAlphaNorm (stateFeedbackClosedLoop A B_w C D B K_star) α =
        Real.sqrt (B_wᵀ * Q_α * B_w).trace ∧
      ∀ K : Matrix m n ℝ, (A + B * K + (α / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable →
        epsAlphaNormSq (stateFeedbackClosedLoop A B_w C D B K_star) α ≤
          epsAlphaNormSq (stateFeedbackClosedLoop A B_w C D B K) α ∧
        epsAlphaNorm (stateFeedbackClosedLoop A B_w C D B K_star) α ≤
          epsAlphaNorm (stateFeedbackClosedLoop A B_w C D B K) α := by
  intro K_star
  have hR_pos : (α⁻¹ • (Dᵀ * D)).PosDef :=
    (posDef_transpose_mul_self_of_isUnit D hD).smul (inv_pos.mpr hα)
  have hQ_care := (isStateFeedbackRiccatiEq_iff_isContinuousARE hα hD Q_α).mp hQ
  have hK_eq : K_star = -Matrix.careGain B (α⁻¹ • (Dᵀ * D)) Q_α := by
    dsimp only [K_star]
    rw [stateFeedbackOptimalGain_def, Matrix.careGain_def,
      inv_smul_of_isUnit (inv_ne_zero hα.ne') hD, inv_inv, Matrix.smul_mul, Matrix.smul_mul]
  have hcl_eq :
      A + B * K_star + (α / 2) • (1 : Matrix n n ℝ) =
        Matrix.careClosedLoop (A + (α / 2) • (1 : Matrix n n ℝ)) B (α⁻¹ • (Dᵀ * D)) Q_α := by
    rw [hK_eq, Matrix.careClosedLoop_def, Matrix.mul_neg]
    abel
  have hdet_shift : Matrix.IsContinuousDetectable (A + (α / 2) • (1 : Matrix n n ℝ))
      ((Real.sqrt α)⁻¹ • C) :=
    (((Matrix.isObservable_smul_right_iff _ _ (inv_ne_zero (Real.sqrt_pos.mpr hα).ne')).mpr
      ((Matrix.isObservable_add_smul_one_iff A C (α / 2)).mpr hobs))).isContinuousDetectable
  have hCα_sq : ((Real.sqrt α)⁻¹ • C)ᵀ * ((Real.sqrt α)⁻¹ • C) = α⁻¹ • (Cᵀ * C) := by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      smul_inv_sqrt_mul_self_eq hα]
  have hres_psd :
      (-(Matrix.careResidual (A + (α / 2) • (1 : Matrix n n ℝ)) B (α⁻¹ • (Dᵀ * D))⁻¹
        (((Real.sqrt α)⁻¹ • C)ᵀ * ((Real.sqrt α)⁻¹ • C)) Q_α)).PosSemidef := by
    rw [hCα_sq, hQ_care.2.2, neg_zero]
    exact Matrix.PosSemidef.zero
  have hH_shift : (A + B * K_star + (α / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable := by
    rw [hcl_eq]
    exact Matrix.isHurwitzStable_careClosedLoop_of_posSemidef_residual_nonpos
      hR_pos hQ_care.1.posSemidef hres_psd hdet_shift
  have hH_cl : (A + B * K_star).IsHurwitzStable :=
    isHurwitzStable_of_add_smul_one_nonneg (by positivity) hH_shift
  have hQ_lyap := stateFeedbackOptimalGain_closedLoop_lyap hα hCD hD hQ
  have hnorm_sq :
      epsAlphaNormSq (stateFeedbackClosedLoop A B_w C D B K_star) α =
        (B_wᵀ * Q_α * B_w).trace :=
    epsAlphaNormSq_eq_trace_of_alpha_observability hα
      (by simpa only [stateFeedbackClosedLoop_A] using hH_shift)
      (by simpa only [stateFeedbackClosedLoop_A, stateFeedbackClosedLoop_C] using hQ_lyap)
  refine ⟨hH_shift, hH_cl, hnorm_sq, by rw [epsAlphaNorm_def, hnorm_sq], fun K hK_hurw ↦ ?_⟩
  have hsq_le : epsAlphaNormSq (stateFeedbackClosedLoop A B_w C D B K_star) α ≤
      epsAlphaNormSq (stateFeedbackClosedLoop A B_w C D B K) α := by
    rw [hnorm_sq]
    exact stateFeedback_gramian_lower_bound hα hCD hD hQ_care.2 K hK_hurw
  exact ⟨hsq_le, Real.sqrt_le_sqrt hsq_le⟩

/-- Unique positive definite solution $\hat Q \succ 0$ of the zero-shift ($\alpha = 0$)
state-feedback CARE $\hat Q A + A^\top \hat Q - \hat Q B (D^\top D)^{-1} B^\top \hat Q +
C^\top C = 0$ under stabilizability of $(A, B)$, observability of $(C, A)$, and invertibility of
$D^\top D$. -/
theorem existsUnique_stateFeedbackZeroShiftRiccati
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix k n ℝ} {D : Matrix k m ℝ}
    (hD : IsUnit (Dᵀ * D)) (hstab : Matrix.IsContinuousStabilizable A B)
    (hobs : Matrix.IsObservable A C) :
    ∃! Qhat : Matrix n n ℝ,
      Qhat.PosDef ∧
        Qhat * A + Aᵀ * Qhat - Qhat * B * (Dᵀ * D)⁻¹ * Bᵀ * Qhat + Cᵀ * C = 0 := by
  have hR_pos : (Dᵀ * D).PosDef := posDef_transpose_mul_self_of_isUnit D hD
  obtain ⟨⟨Qhat, ⟨hQ_pos, hQ_care⟩, huniq⟩, -⟩ :=
    Matrix.existsUnique_posDef_isContinuousARE_of_isObservable hR_pos hstab hobs
  have heq_iff : ∀ Q : Matrix n n ℝ,
      Matrix.careResidual A B (Dᵀ * D)⁻¹ (Cᵀ * C) Q =
        Q * A + Aᵀ * Q - Q * B * (Dᵀ * D)⁻¹ * Bᵀ * Q + Cᵀ * C := fun Q ↦ by
    rw [Matrix.careResidual_def, add_comm (Aᵀ * Q) (Q * A)]
  refine ⟨Qhat, ⟨hQ_pos, ?_⟩, fun Q ⟨hQp, hQe⟩ ↦ ?_⟩
  · rw [← heq_iff Qhat]
    exact hQ_care.2
  · exact huniq Q ⟨hQp, hQp.isHermitian.isSymm, by rw [heq_iff Q]; exact hQe⟩

/-- **Loewner and trace lower bound for Proposition 6**: if $(A, B)$ is
continuously stabilizable, $(C, A)$ is observable, $D^\top D$ is invertible, and
$\hat Q \succ 0$ is the zero-shift CARE solution, then every positive definite solution $Q_\alpha$
of `\label{ricQ}` at $\alpha > 0$ satisfies $\hat Q \preceq \alpha Q_\alpha$, hence
$\mathrm{trace}(B_w^\top \hat Q B_w) / \alpha \le \mathrm{trace}(B_w^\top Q_\alpha B_w)$
(with $\mathrm{trace}(B_w^\top \hat Q B_w) > 0$ whenever $B_w \neq 0$). -/
theorem stateFeedbackRiccati_loewner_lower_bound
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {B_w : Matrix n m_bar ℝ}
    {C : Matrix k n ℝ} {D : Matrix k m ℝ} {α : ℝ} {Q_α Qhat : Matrix n n ℝ}
    (hα : 0 < α) (hD : IsUnit (Dᵀ * D)) (hstab : Matrix.IsContinuousStabilizable A B)
    (hobs : Matrix.IsObservable A C) (hQ : IsStateFeedbackRiccatiEq A B C D α Q_α)
    (hQhat : Qhat.PosDef ∧
      Qhat * A + Aᵀ * Qhat - Qhat * B * (Dᵀ * D)⁻¹ * Bᵀ * Qhat + Cᵀ * C = 0) :
    (α • Q_α - Qhat).PosSemidef ∧
      (B_wᵀ * Qhat * B_w).trace / α ≤ (B_wᵀ * Q_α * B_w).trace := by
  have hR_pos : (Dᵀ * D).PosDef := posDef_transpose_mul_self_of_isUnit D hD
  have hQhat_stab : Matrix.IsStabilizingCARE A B (Dᵀ * D) (Cᵀ * C) Qhat := by
    have hcare : Matrix.IsContinuousARE A B (Dᵀ * D) (Cᵀ * C) Qhat :=
      ⟨hQhat.1.isHermitian.isSymm, by
        rw [Matrix.careResidual_def, add_comm (Aᵀ * Qhat) (Qhat * A)]
        exact hQhat.2⟩
    exact (Matrix.existsUnique_posDef_isContinuousARE_of_isObservable hR_pos hstab hobs).2
      Qhat hQhat.1 hcare
  let X : Matrix n n ℝ := α • Q_α
  have hX_pos : X.PosDef := hQ.1.smul hα
  have hX_res : -(Matrix.careResidual A B (Dᵀ * D)⁻¹ (Cᵀ * C) X) = α • X := by
    rw [Matrix.careResidual_def]
    have hmul : α • (Q_α * A + Aᵀ * Q_α + α • Q_α -
        α • (Q_α * B * (Dᵀ * D)⁻¹ * Bᵀ * Q_α) + α⁻¹ • (Cᵀ * C)) = 0 := by
      rw [hQ.2, smul_zero]
    have hid :
        Aᵀ * X + X * A - X * B * (Dᵀ * D)⁻¹ * Bᵀ * X + Cᵀ * C + α • X =
          α • (Q_α * A + Aᵀ * Q_α + α • Q_α -
            α • (Q_α * B * (Dᵀ * D)⁻¹ * Bᵀ * Q_α) + α⁻¹ • (Cᵀ * C)) := by
      simp only [X, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul,
        mul_inv_cancel₀ hα.ne', one_smul]
      abel
    rw [← hid] at hmul
    exact neg_eq_iff_add_eq_zero.mpr hmul
  have hX_res_psd : (-(Matrix.careResidual A B (Dᵀ * D)⁻¹ (Cᵀ * C) X)).PosSemidef := by
    rw [hX_res]
    exact (hX_pos.smul hα).posSemidef
  have hdiff : (X - Qhat).PosSemidef :=
    Matrix.posSemidef_sub_of_isStabilizingCARE_of_residual_nonpos
      hR_pos hQhat_stab hX_pos.posSemidef hX_res_psd hobs.isContinuousDetectable
  refine ⟨hdiff, ?_⟩
  have htr_diff : 0 ≤ (B_wᵀ * (X - Qhat) * B_w).trace :=
    (posSemidef_transpose_mul_mul_real B_w hdiff).trace_nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_nonneg] at htr_diff
  have hX_tr : (B_wᵀ * X * B_w).trace = α * (B_wᵀ * Q_α * B_w).trace := by
    simp only [X, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hX_tr] at htr_diff
  exact (div_le_iff₀' hα).mpr htr_diff

/-- **Proposition 6**: when $D^\top D$ is invertible, $(A, B)$ is
continuously stabilizable, $(C, A)$ is observable, and $B_w \neq 0$, any family of positive
definite solutions $Q_\alpha \succ 0$ of `\label{ricQ}` satisfies
$\mathrm{trace}(B_w^\top Q_\alpha B_w) \to +\infty$ as $\alpha \to 0^+$, so no minimizing
sequence can approach $0$ and the infimum is strictly separated from $0$. -/
theorem stateFeedback_epsAlpha_blowup_near_zero
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {B_w : Matrix n m_bar ℝ}
    {C : Matrix k n ℝ} {D : Matrix k m ℝ}
    (hD : IsUnit (Dᵀ * D)) (hstab : Matrix.IsContinuousStabilizable A B)
    (hobs : Matrix.IsObservable A C) (hBw : B_w ≠ 0) (Q_α : {α : ℝ // 0 < α} → Matrix n n ℝ)
    (hQ : ∀ a : {α : ℝ // 0 < α}, IsStateFeedbackRiccatiEq A B C D a.1 (Q_α a)) :
    Tendsto (fun α : ℝ ↦ if h : 0 < α then (B_wᵀ * Q_α ⟨α, h⟩ * B_w).trace else 0)
        (𝓝[>] 0) atTop ∧
      ∃ δ > 0, ∀ (α : ℝ) (hα : 0 < α), α < δ →
        sInf (Set.range fun a : {α : ℝ // 0 < α} ↦ (B_wᵀ * Q_α a * B_w).trace) <
          (B_wᵀ * Q_α ⟨α, hα⟩ * B_w).trace := by
  obtain ⟨Qhat, hQhat, -⟩ :=
    existsUnique_stateFeedbackZeroShiftRiccati hD hstab hobs
  have hc_pos : 0 < (B_wᵀ * Qhat * B_w).trace :=
    trace_pos_of_posDef_sandwich hQhat.1 hBw
  have hlower : ∀ (α : ℝ) (hα : 0 < α),
      (B_wᵀ * Qhat * B_w).trace * α⁻¹ ≤ (B_wᵀ * Q_α ⟨α, hα⟩ * B_w).trace := by
    intro α hα
    have hbd := (stateFeedbackRiccati_loewner_lower_bound (B_w := B_w) hα hD
      hstab hobs (hQ ⟨α, hα⟩) hQhat).2
    rwa [div_eq_mul_inv] at hbd
  have htend :
      Tendsto (fun α : ℝ ↦ if h : 0 < α then (B_wᵀ * Q_α ⟨α, h⟩ * B_w).trace else 0)
        (𝓝[>] 0) atTop := by
    have hlim : Tendsto (fun α : ℝ ↦ (B_wᵀ * Qhat * B_w).trace * α⁻¹) (𝓝[>] 0) atTop :=
      Filter.Tendsto.const_mul_atTop hc_pos tendsto_inv_nhdsGT_zero
    refine Filter.tendsto_atTop_mono' (𝓝[>] 0) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hα_pos : 0 < α := hα
    simp only [hα_pos, ↓reduceDIte]
    exact hlower α hα_pos
  refine ⟨htend, ?_⟩
  let M : ℝ := (B_wᵀ * Q_α ⟨1, zero_lt_one⟩ * B_w).trace
  have hinf_le :
      sInf (Set.range fun a : {α : ℝ // 0 < α} ↦ (B_wᵀ * Q_α a * B_w).trace) ≤ M := by
    refine csInf_le ⟨0, ?_⟩ ⟨⟨1, zero_lt_one⟩, rfl⟩
    rintro _ ⟨a, rfl⟩
    exact (posSemidef_transpose_mul_mul_real B_w (hQ a).1.posSemidef).trace_nonneg
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      M + 1 ≤ if h : 0 < α then (B_wᵀ * Q_α ⟨α, h⟩ * B_w).trace else 0 :=
    htend.eventually (Filter.eventually_ge_atTop (M + 1))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨δ, hδ_pos, fun α hα hα_lt ↦ ?_⟩
  have hdist : dist α 0 < δ := by rwa [Real.dist_0_eq_abs, abs_of_pos hα]
  have hM1 : M + 1 ≤ (B_wᵀ * Q_α ⟨α, hα⟩ * B_w).trace := by
    have h := hδ hdist hα
    simpa only [hα, ↓reduceDIte] using h
  linarith

end StateFeedback

/-! ### 5. Optimal Filtering Synthesis -/

section Filtering

variable {n m k k_bar : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype k]
  [DecidableEq k] [Fintype k_bar]

/-- **Repaired Proposition 7, sharp fixed-$\alpha$ form**: for
$\alpha > 0$, if $D D^\top$ is invertible, $(A, B)$ is controllable, and
$(C, A + \frac{\alpha}{2} I)$ is continuously detectable, then `\label{ricP}` admits a unique
positive definite solution $P_\alpha \succ 0$. -/
theorem existsUnique_filterRiccati_of_shift_detectable
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix k n ℝ} {D : Matrix k m ℝ} {α : ℝ}
    (hα : 0 < α) (hD : IsUnit (D * Dᵀ)) (hctrl : Matrix.IsControllable A B)
    (hdet : Matrix.IsContinuousDetectable (A + (α / 2) • (1 : Matrix n n ℝ)) C) :
    ∃! P : Matrix n n ℝ, IsFilterRiccatiEq A B C D α P := by
  have hDt : IsUnit ((Dᵀ)ᵀ * Dᵀ) := by simpa only [Matrix.transpose_transpose] using hD
  have hstab' : Matrix.IsContinuousStabilizable (Aᵀ + (α / 2) • (1 : Matrix n n ℝ)) Cᵀ := by
    rw [← Matrix.transpose_one, ← Matrix.transpose_smul, ← Matrix.transpose_add]
    exact Matrix.isContinuousDetectable_iff_isContinuousStabilizable_transpose.mp hdet
  have hobs' : Matrix.IsObservable Aᵀ Bᵀ :=
    Matrix.isControllable_iff_isObservable_transpose_field.mp hctrl
  obtain ⟨P, hP, huniq⟩ :=
    existsUnique_stateFeedbackRiccati_of_shift_stabilizable hα hDt hstab' hobs'
  refine ⟨P, (isFilterRiccatiEq_iff_stateFeedback_transpose A B C D α P).mpr hP, fun P' hP' ↦ ?_⟩
  exact huniq P' ((isFilterRiccatiEq_iff_stateFeedback_transpose A B C D α P').mp hP')

/-- **Repaired Proposition 7, all-$\alpha > 0$ observable form**:
if $D D^\top$ is invertible, $(A, B)$ is controllable, and $(C, A)$ is observable, then for every
$\alpha > 0$, `\label{ricP}` admits a unique positive definite solution $P_\alpha \succ 0$. -/
theorem existsUnique_filterRiccati_of_observable
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix k n ℝ} {D : Matrix k m ℝ}
    (hD : IsUnit (D * Dᵀ)) (hctrl : Matrix.IsControllable A B) (hobs : Matrix.IsObservable A C)
    {α : ℝ} (hα : 0 < α) :
    ∃! P : Matrix n n ℝ, IsFilterRiccatiEq A B C D α P :=
  existsUnique_filterRiccati_of_shift_detectable hα hD hctrl
    ((Matrix.isObservable_add_smul_one_iff A C (α / 2)).mpr hobs).isContinuousDetectable

/-- **Theorem 7**: let $P_\alpha \succ 0$ solve `\label{ricP}` with
$B D^\top = 0$, invertible $D D^\top$, and controllable $(A, B)$. Then
$L_* = -\alpha P_\alpha C^\top (D D^\top)^{-1}$ renders both $A + L_* C + \frac{\alpha}{2} I$
and $A + L_* C$ Hurwitz stable, achieves
$\|\mathcal{S}_{L_*}\|_{\varepsilon(\alpha)} = \sqrt{\mathrm{trace}(C_z P_\alpha C_z^\top)}$,
and minimizes $\|\mathcal{S}_L\|_{\varepsilon(\alpha)}$ over all observer gains $L$ for which
$A + L C + \frac{\alpha}{2} I$ is Hurwitz stable. -/
theorem optimal_filter_epsAlpha
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix k n ℝ} {D : Matrix k m ℝ}
    {C_z : Matrix k_bar n ℝ} {α : ℝ} {P_α : Matrix n n ℝ}
    (hα : 0 < α) (hBD : B * Dᵀ = 0) (hD : IsUnit (D * Dᵀ)) (hctrl : Matrix.IsControllable A B)
    (hP : IsFilterRiccatiEq A B C D α P_α) :
    let L_star := filterOptimalGain C D α P_α
    (A + L_star * C + (α / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable ∧
      (A + L_star * C).IsHurwitzStable ∧
      epsAlphaNormSq (observerClosedLoop A B C D C_z L_star) α =
        (C_z * P_α * C_zᵀ).trace ∧
      epsAlphaNorm (observerClosedLoop A B C D C_z L_star) α =
        Real.sqrt (C_z * P_α * C_zᵀ).trace ∧
      ∀ L : Matrix n k ℝ, (A + L * C + (α / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable →
        epsAlphaNormSq (observerClosedLoop A B C D C_z L_star) α ≤
          epsAlphaNormSq (observerClosedLoop A B C D C_z L) α ∧
        epsAlphaNorm (observerClosedLoop A B C D C_z L_star) α ≤
          epsAlphaNorm (observerClosedLoop A B C D C_z L) α := by
  intro L_star
  have hCD' : (Bᵀ)ᵀ * Dᵀ = 0 := by
    rw [Matrix.transpose_transpose]
    exact hBD
  have hD' : IsUnit ((Dᵀ)ᵀ * Dᵀ) := by simpa only [Matrix.transpose_transpose] using hD
  have hobs' : Matrix.IsObservable Aᵀ Bᵀ :=
    Matrix.isControllable_iff_isObservable_transpose_field.mp hctrl
  have hQ' : IsStateFeedbackRiccatiEq Aᵀ Cᵀ Bᵀ Dᵀ α P_α :=
    (isFilterRiccatiEq_iff_stateFeedback_transpose A B C D α P_α).mp hP
  obtain ⟨hH_shift', hH_cl', hnorm_sq', _, hmin'⟩ :=
    optimal_stateFeedback_epsAlpha (B_w := C_zᵀ) hα hCD' hD' hobs' hQ'
  have hL_tr : L_starᵀ = stateFeedbackOptimalGain Cᵀ Dᵀ α P_α :=
    transpose_filterOptimalGain C D α hP.1.isHermitian.isSymm
  have hH_shift : (A + L_star * C + (α / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable := by
    rw [← Matrix.isHurwitzStable_transpose_iff, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul, hL_tr]
    exact hH_shift'
  have hH_cl : (A + L_star * C).IsHurwitzStable := by
    rw [← Matrix.isHurwitzStable_transpose_iff, Matrix.transpose_add, Matrix.transpose_mul, hL_tr]
    exact hH_cl'
  have hobs_tr : ∀ L : Matrix n k ℝ,
      (A + L * C + (α / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable →
      epsAlphaNormSq (observerClosedLoop A B C D C_z L) α =
        epsAlphaNormSq (stateFeedbackClosedLoop Aᵀ C_zᵀ Bᵀ Dᵀ Cᵀ Lᵀ) α := by
    intro L hL
    have heq :
        (⟨(observerClosedLoop A B C D C_z L).Aᵀ, (observerClosedLoop A B C D C_z L).Cᵀ,
            (observerClosedLoop A B C D C_z L).Bᵀ⟩ : StrictProperLTI n k_bar m) =
          stateFeedbackClosedLoop Aᵀ C_zᵀ Bᵀ Dᵀ Cᵀ Lᵀ := by
      simp only [observerClosedLoop_A, observerClosedLoop_B, observerClosedLoop_C,
        stateFeedbackClosedLoop_def, Matrix.transpose_add, Matrix.transpose_mul]
    rw [← epsAlphaNormSq_transpose hα (by simpa only [observerClosedLoop_A] using hL), heq]
  have htr_eq : ((C_zᵀ)ᵀ * P_α * C_zᵀ).trace = (C_z * P_α * C_zᵀ).trace := by
    rw [Matrix.transpose_transpose]
  have hnorm_sq :
      epsAlphaNormSq (observerClosedLoop A B C D C_z L_star) α = (C_z * P_α * C_zᵀ).trace := by
    rw [hobs_tr L_star hH_shift, hL_tr, hnorm_sq', htr_eq]
  refine ⟨hH_shift, hH_cl, hnorm_sq, by rw [epsAlphaNorm_def, hnorm_sq], fun L hL ↦ ?_⟩
  have hL_tr_hurw : (Aᵀ + Cᵀ * Lᵀ + (α / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable := by
    have htr := hL.transpose
    simpa only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.transpose_one] using htr
  have hle_sq :
      epsAlphaNormSq (observerClosedLoop A B C D C_z L_star) α ≤
        epsAlphaNormSq (observerClosedLoop A B C D C_z L) α := by
    rw [hobs_tr L_star hH_shift, hobs_tr L hL, hL_tr]
    exact (hmin' Lᵀ hL_tr_hurw).1
  exact ⟨hle_sq, Real.sqrt_le_sqrt hle_sq⟩

private lemma filter_dual_hypotheses
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix k n ℝ} {D : Matrix k m ℝ}
    (hD : IsUnit (D * Dᵀ)) (hctrl : Matrix.IsControllable A B)
    (hdet : Matrix.IsContinuousDetectable A C) :
    IsUnit ((Dᵀ)ᵀ * Dᵀ) ∧ Matrix.IsContinuousStabilizable Aᵀ Cᵀ ∧ Matrix.IsObservable Aᵀ Bᵀ :=
  ⟨by simpa only [Matrix.transpose_transpose] using hD,
    Matrix.isContinuousDetectable_iff_isContinuousStabilizable_transpose.mp hdet,
    Matrix.isControllable_iff_isObservable_transpose_field.mp hctrl⟩

/-- Unique positive definite solution $\hat P \succ 0$ of the zero-shift ($\alpha = 0$) filtering
CARE $A \hat P + \hat P A^\top - \hat P C^\top (D D^\top)^{-1} C \hat P + B B^\top = 0$ under
controllability of $(A, B)$, detectability of $(C, A)$, and invertibility of $D D^\top$. -/
theorem existsUnique_filterZeroShiftRiccati
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix k n ℝ} {D : Matrix k m ℝ}
    (hD : IsUnit (D * Dᵀ)) (hctrl : Matrix.IsControllable A B)
    (hdet : Matrix.IsContinuousDetectable A C) :
    ∃! Phat : Matrix n n ℝ,
      Phat.PosDef ∧
        A * Phat + Phat * Aᵀ - Phat * Cᵀ * (D * Dᵀ)⁻¹ * C * Phat + B * Bᵀ = 0 := by
  obtain ⟨hDt, hstab', hobs'⟩ := filter_dual_hypotheses hD hctrl hdet
  obtain ⟨Phat, hPhat, huniq⟩ := existsUnique_stateFeedbackZeroShiftRiccati hDt hstab' hobs'
  have heq : ∀ P : Matrix n n ℝ,
      P * Aᵀ + Aᵀᵀ * P - P * Cᵀ * ((Dᵀ)ᵀ * Dᵀ)⁻¹ * Cᵀᵀ * P + (Bᵀ)ᵀ * Bᵀ =
        A * P + P * Aᵀ - P * Cᵀ * (D * Dᵀ)⁻¹ * C * P + B * Bᵀ := fun P ↦ by
    simp only [Matrix.transpose_transpose]
    rw [add_comm (P * Aᵀ) (A * P)]
  refine ⟨Phat, ⟨hPhat.1, by rw [← heq Phat]; exact hPhat.2⟩, fun P ⟨hPp, hPe⟩ ↦ ?_⟩
  exact huniq P ⟨hPp, by rw [heq P]; exact hPe⟩

/-- **Loewner and trace lower bound for Proposition 8**: dual to
`stateFeedbackRiccati_loewner_lower_bound`, yielding $\hat P \preceq \alpha P_\alpha$ and
$\mathrm{trace}(C_z \hat P C_z^\top) / \alpha \le \mathrm{trace}(C_z P_\alpha C_z^\top)$. -/
theorem filterRiccati_loewner_lower_bound
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix k n ℝ} {D : Matrix k m ℝ}
    {C_z : Matrix k_bar n ℝ} {α : ℝ} {P_α Phat : Matrix n n ℝ}
    (hα : 0 < α) (hD : IsUnit (D * Dᵀ)) (hctrl : Matrix.IsControllable A B)
    (hdet : Matrix.IsContinuousDetectable A C) (hP : IsFilterRiccatiEq A B C D α P_α)
    (hPhat : Phat.PosDef ∧
      A * Phat + Phat * Aᵀ - Phat * Cᵀ * (D * Dᵀ)⁻¹ * C * Phat + B * Bᵀ = 0) :
    (α • P_α - Phat).PosSemidef ∧
      (C_z * Phat * C_zᵀ).trace / α ≤ (C_z * P_α * C_zᵀ).trace := by
  obtain ⟨hDt, hstab', hobs'⟩ := filter_dual_hypotheses hD hctrl hdet
  have hQ' : IsStateFeedbackRiccatiEq Aᵀ Cᵀ Bᵀ Dᵀ α P_α :=
    (isFilterRiccatiEq_iff_stateFeedback_transpose A B C D α P_α).mp hP
  have hQhat' : Phat.PosDef ∧
      Phat * Aᵀ + Aᵀᵀ * Phat - Phat * Cᵀ * ((Dᵀ)ᵀ * Dᵀ)⁻¹ * Cᵀᵀ * Phat + (Bᵀ)ᵀ * Bᵀ = 0 := by
    refine ⟨hPhat.1, ?_⟩
    simpa only [Matrix.transpose_transpose, add_comm (Phat * Aᵀ) (A * Phat)] using hPhat.2
  simpa only [Matrix.transpose_transpose] using
    stateFeedbackRiccati_loewner_lower_bound (B_w := C_zᵀ) hα hDt hstab' hobs' hQ' hQhat'

/-- **Proposition 8**: when $D D^\top$ is invertible, $(A, B)$ is
controllable, $(C, A)$ is continuously detectable, and $C_z \neq 0$, any family of positive
definite solutions $P_\alpha \succ 0$ of `\label{ricP}` satisfies
$\mathrm{trace}(C_z P_\alpha C_z^\top) \to +\infty$ as $\alpha \to 0^+$, so no minimizing
sequence can approach $0$ and the infimum is strictly separated from $0$. -/
theorem filter_epsAlpha_blowup_near_zero
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix k n ℝ} {D : Matrix k m ℝ}
    {C_z : Matrix k_bar n ℝ}
    (hD : IsUnit (D * Dᵀ)) (hctrl : Matrix.IsControllable A B)
    (hdet : Matrix.IsContinuousDetectable A C) (hCz : C_z ≠ 0)
    (P_α : {α : ℝ // 0 < α} → Matrix n n ℝ)
    (hP : ∀ a : {α : ℝ // 0 < α}, IsFilterRiccatiEq A B C D a.1 (P_α a)) :
    Tendsto (fun α : ℝ ↦ if h : 0 < α then (C_z * P_α ⟨α, h⟩ * C_zᵀ).trace else 0)
        (𝓝[>] 0) atTop ∧
      ∃ δ > 0, ∀ (α : ℝ) (hα : 0 < α), α < δ →
        sInf (Set.range fun a : {α : ℝ // 0 < α} ↦ (C_z * P_α a * C_zᵀ).trace) <
          (C_z * P_α ⟨α, hα⟩ * C_zᵀ).trace := by
  obtain ⟨hDt, hstab', hobs'⟩ := filter_dual_hypotheses hD hctrl hdet
  have hCz' : C_zᵀ ≠ 0 := fun h0 ↦ hCz (by rw [← Matrix.transpose_transpose C_z, h0,
    Matrix.transpose_zero])
  have hQ' : ∀ a : {α : ℝ // 0 < α}, IsStateFeedbackRiccatiEq Aᵀ Cᵀ Bᵀ Dᵀ a.1 (P_α a) :=
    fun a ↦ (isFilterRiccatiEq_iff_stateFeedback_transpose A B C D a.1 (P_α a)).mp (hP a)
  simpa only [Matrix.transpose_transpose] using
    stateFeedback_epsAlpha_blowup_near_zero hDt hstab' hobs' hCz' P_α hQ'

end Filtering

end Papers.arxiv_2302_09413

end
