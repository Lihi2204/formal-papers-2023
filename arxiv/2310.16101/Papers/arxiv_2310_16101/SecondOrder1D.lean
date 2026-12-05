module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra May, Fabian Laakmann, "Accuracy
   analysis for explicit-implicit finite volume schemes on cut cell meshes", arXiv:2310.16101v1,
   https://arxiv.org/abs/2310.16101. Original paper copyright (c) 2023 Sandra May, Fabian
   Laakmann, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16101.WendroffWhite1D
import TauCeti.Analysis.Calculus.PeriodicDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Global Second-Order Convergence of 1D Forward-Slope MUSCL-Trap (`arXiv:2310.16101v1`)

Formalizes the error-propagation stability assumption (`Assumption 2.1`),
the global second-order convergence theorem (`Theorem 1`)
in abstract, refinement-uniform, $L^\infty$, and cell-weighted $L^1$ norms on the periodic
multi-block cut-cell mesh `BlockGrid L K`, and an unconditional non-vacuity witness on a genuine
non-degenerate 1D cut-cell mesh (`L = 1`, `K = 3`, `α = 1 / 2`, `λ = 1 / 2`, `u = 1`, `h = 2 / 7`)
with non-constant smooth periodic profile `x ↦ sin (2πx)` and a Lyapunov norm equivalent to the
supremum norm. All results in this module rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_16101.IsErrorPropagationStableWith`,
  `Papers.arxiv_2310_16101.isErrorPropagationStableWith_iff`,
  `Papers.arxiv_2310_16101.IsErrorPropagationStable`,
  `Papers.arxiv_2310_16101.isErrorPropagationStable_iff`
- `Papers.arxiv_2310_16101.secondOrder_musclTrap_convergence_1D`,
  `Papers.arxiv_2310_16101.secondOrder_musclTrap_convergence_1D_uniform`,
  `Papers.arxiv_2310_16101.secondOrder_musclTrap_convergence_1D_linf`,
  `Papers.arxiv_2310_16101.secondOrder_musclTrap_convergence_1D_l1`
- `Papers.arxiv_2310_16101.exists_secondOrder_musclTrap_witness_1D`

## Source correspondence

- `paper.tex` (`arXiv:2310.16101v1`):
  - `\label{Ass: Stab}` (L834-844): `IsErrorPropagationStableWith`, `IsErrorPropagationStable`.
  - `\label{thm: 2nd order MUSCl-Trap}` (L817-927): `secondOrder_musclTrap_convergence_1D`,
    `secondOrder_musclTrap_convergence_1D_uniform`, `secondOrder_musclTrap_convergence_1D_linf`,
    `secondOrder_musclTrap_convergence_1D_l1`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_16101

/-! ### 1. Error-Propagation Stability (`Assumption 2.1`) -/

/-- Error-propagation stability with respect to a seminorm `N` on `BlockGrid L K → ℝ` and
explicit stability constant `C_stab ≥ 0`. -/
def IsErrorPropagationStableWith {L K : ℕ} (u dt lam α h : ℝ)
    (slope : (BlockGrid L K → ℝ) → BlockGrid L K → ℝ)
    (N : Seminorm ℝ (BlockGrid L K → ℝ))
    (S W : ℕ → BlockGrid L K → ℝ) (numSteps : ℕ) (C_stab : ℝ) : Prop :=
  0 ≤ C_stab ∧ ∀ n < numSteps,
    N (blockMusclTrapPhi u dt lam α h slope (S n - W n) (S (n + 1) - W (n + 1))) ≤
      N (S n - W n) + C_stab * h ^ 3

@[simp]
theorem isErrorPropagationStableWith_iff {L K : ℕ} (u dt lam α h : ℝ)
    (slope : (BlockGrid L K → ℝ) → BlockGrid L K → ℝ)
    (N : Seminorm ℝ (BlockGrid L K → ℝ))
    (S W : ℕ → BlockGrid L K → ℝ) (numSteps : ℕ) (C_stab : ℝ) :
    IsErrorPropagationStableWith u dt lam α h slope N S W numSteps C_stab ↔
      0 ≤ C_stab ∧ ∀ n < numSteps,
        N (blockMusclTrapPhi u dt lam α h slope (S n - W n) (S (n + 1) - W (n + 1))) ≤
          N (S n - W n) + C_stab * h ^ 3 := by rfl

/-- Existential form of the error-propagation stability assumption on `BlockGrid L K → ℝ`. -/
def IsErrorPropagationStable {L K : ℕ} (u dt lam α h : ℝ)
    (slope : (BlockGrid L K → ℝ) → BlockGrid L K → ℝ)
    (N : Seminorm ℝ (BlockGrid L K → ℝ))
    (S W : ℕ → BlockGrid L K → ℝ) (numSteps : ℕ) : Prop :=
  ∃ C_stab : ℝ, IsErrorPropagationStableWith u dt lam α h slope N S W numSteps C_stab

@[simp]
theorem isErrorPropagationStable_iff {L K : ℕ} (u dt lam α h : ℝ)
    (slope : (BlockGrid L K → ℝ) → BlockGrid L K → ℝ)
    (N : Seminorm ℝ (BlockGrid L K → ℝ))
    (S W : ℕ → BlockGrid L K → ℝ) (numSteps : ℕ) :
    IsErrorPropagationStable u dt lam α h slope N S W numSteps ↔
      ∃ C_stab ≥ 0, ∀ n < numSteps,
        N (blockMusclTrapPhi u dt lam α h slope (S n - W n) (S (n + 1) - W (n + 1))) ≤
          N (S n - W n) + C_stab * h ^ 3 := by rfl

/-! ### 2. Global Second-Order Convergence (`Theorem 1`) -/

/-- Global second-order convergence of 1D forward-slope MUSCL-Trap on `BlockGrid L K` with an
explicit constant independent of $h$, $L$, $K \ge 3$, and `numSteps`. -/
theorem secondOrder_musclTrap_convergence_1D {L K : ℕ} (hL : 1 ≤ L) (hK3 : 3 ≤ K)
    {u dt lam α h t₀ T C_stab C_norm C₀ M₂ M₃ M₄ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hh : 0 < h) (hu : 0 < u) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hdt : dt = lam * h / u) (hCnorm : 0 ≤ C_norm)
    {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀)
    (hper : Function.Periodic s₀ (blockDomainLength L K α h))
    (hM₂ : ∀ y, |iteratedDeriv 2 s₀ y| ≤ M₂)
    (hM₃ : ∀ y, |iteratedDeriv 3 s₀ y| ≤ M₃)
    (hM₄ : ∀ y, |iteratedDeriv 4 s₀ y| ≤ M₄)
    (N : Seminorm ℝ (BlockGrid L K → ℝ)) (hN_le : ∀ v, N v ≤ C_norm * ‖v‖)
    (S : ℕ → BlockGrid L K → ℝ) (numSteps : ℕ)
    (hsteps : ∀ n < numSteps,
      S (n + 1) = blockMusclTrapPhi u dt lam α h (blockForwardSlope α h) (S n) (S (n + 1)))
    (hnum : (numSteps : ℝ) * dt ≤ T)
    (hinit : N (S 0 - wwGridFunc α h u t₀ lam s₀ t₀) ≤ C₀ * h ^ 2)
    (hstab : IsErrorPropagationStableWith u dt lam α h (blockForwardSlope α h) N S
      (fun n ↦ wwGridFunc α h u t₀ lam s₀ (t₀ + (n : ℝ) * dt)) numSteps C_stab) :
    N (S numSteps - blockExactAvg α h u t₀ s₀ (t₀ + (numSteps : ℝ) * dt)) ≤
      (C₀ + (T * u / lam) *
        (C_stab + C_norm * wwOneStepErrConst (blockDomainLength L K α h) M₃ M₄) +
        C_norm * ((1 / 2) * M₂)) * h ^ 2 := by
  set W : ℕ → BlockGrid L K → ℝ := fun n ↦ wwGridFunc α h u t₀ lam s₀ (t₀ + (n : ℝ) * dt)
  set C₂ := wwOneStepErrConst (blockDomainLength L K α h) M₃ M₄
  have hM₃_nn : 0 ≤ M₃ := le_trans (abs_nonneg _) (hM₃ 0)
  have hM₄_nn : 0 ≤ M₄ := le_trans (abs_nonneg _) (hM₄ 0)
  have hC₂_nn : 0 ≤ C₂ := by
    dsimp only [C₂]; rw [wwOneStepErrConst_def, blockDomainLength_def]; positivity
  have htel : ∀ n ≤ numSteps,
      N (S n - W n) ≤ N (S 0 - W 0) + (n : ℝ) * (C_stab + C_norm * C₂) * h ^ 3 := by
    intro n; induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk_lt : k < numSteps := Nat.lt_of_succ_le hk
      have hdec := blockMusclTrap_error_decomp u dt lam α h (blockForwardSlope_add α h)
        (Wprev := W k) (Wcurr := W (k + 1)) (hsteps k hk_lt)
      have htri : N (S (k + 1) - W (k + 1)) ≤
          N (blockMusclTrapPhi u dt lam α h (blockForwardSlope α h) (S k - W k)
            (S (k + 1) - W (k + 1))) +
          N (blockOneStepError u dt lam α h (blockForwardSlope α h) (W k) (W (k + 1))) := by
        conv_lhs => rw [hdec]
        exact map_add_le_add N _ _
      have herr_norm :
          ‖blockOneStepError u dt lam α h (blockForwardSlope α h) (W k) (W (k + 1))‖ ≤
            C₂ * h ^ 3 := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro p; rw [Real.norm_eq_abs]
        have ht_eq : t₀ + ((k + 1 : ℕ) : ℝ) * dt = (t₀ + (k : ℝ) * dt) + dt := by push_cast; ring
        dsimp only [W]; rw [ht_eq]
        exact wwGridFunc_oneStepError_bound hL hK3 hα hα1 hh hu (le_of_lt hlam) hlam1 hdt
          hs₀ hper hM₃ hM₄ (t₀ + (k : ℝ) * dt) p
      have hNerr :
          N (blockOneStepError u dt lam α h (blockForwardSlope α h) (W k) (W (k + 1))) ≤
            C_norm * C₂ * h ^ 3 := by
        calc
          N _ ≤ C_norm *
              ‖blockOneStepError u dt lam α h (blockForwardSlope α h) (W k) (W (k + 1))‖ :=
            hN_le _
          _ ≤ C_norm * (C₂ * h ^ 3) := mul_le_mul_of_nonneg_left herr_norm hCnorm
          _ = C_norm * C₂ * h ^ 3 := by ring
      have hst := hstab.2 k hk_lt
      have hih := ih (Nat.le_of_succ_le hk)
      push_cast; linarith
  have hNW := htel numSteps le_rfl
  rw [show W 0 = wwGridFunc α h u t₀ lam s₀ t₀ by dsimp only [W]; simp] at hNW
  have hnum_h : (numSteps : ℝ) * h ^ 3 ≤ (T * u / lam) * h ^ 2 := by
    have hmul : (numSteps : ℝ) * dt * (u / lam) ≤ T * (u / lam) :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    rw [show (numSteps : ℝ) * dt * (u / lam) = (numSteps : ℝ) * h by
      rw [hdt]; field_simp] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg h)
    linarith [show (numSteps : ℝ) * h * h ^ 2 = (numSteps : ℝ) * h ^ 3 by ring,
      show T * (u / lam) * h ^ 2 = (T * u / lam) * h ^ 2 by ring]
  have hacc : (numSteps : ℝ) * (C_stab + C_norm * C₂) * h ^ 3 ≤
      (T * u / lam) * (C_stab + C_norm * C₂) * h ^ 2 := by
    have := mul_le_mul_of_nonneg_left hnum_h (add_nonneg hstab.1 (mul_nonneg hCnorm hC₂_nn))
    linarith
  have hclose :
      N (W numSteps - blockExactAvg α h u t₀ s₀ (t₀ + (numSteps : ℝ) * dt)) ≤
        C_norm * ((1 / 2) * M₂) * h ^ 2 := by
    calc
      N _ ≤ C_norm *
          ‖W numSteps - blockExactAvg α h u t₀ s₀ (t₀ + (numSteps : ℝ) * dt)‖ := hN_le _
      _ ≤ C_norm * ((1 / 2) * M₂ * h ^ 2) :=
        mul_le_mul_of_nonneg_left
          (wwGridFunc_sub_exactAvg_bound hα hα1 hh (le_of_lt hlam) hlam1 hM₂ _) hCnorm
      _ = C_norm * ((1 / 2) * M₂) * h ^ 2 := by ring
  have htri :
      N (S numSteps - blockExactAvg α h u t₀ s₀ (t₀ + (numSteps : ℝ) * dt)) ≤
        N (S numSteps - W numSteps) +
          N (W numSteps - blockExactAvg α h u t₀ s₀ (t₀ + (numSteps : ℝ) * dt)) := by
    rw [show S numSteps - blockExactAvg (L := L) (K := K) α h u t₀ s₀ (t₀ + (numSteps : ℝ) * dt) =
      (S numSteps - W numSteps) +
        (W numSteps - blockExactAvg (L := L) (K := K) α h u t₀ s₀ (t₀ + (numSteps : ℝ) * dt)) by
      abel]
    exact map_add_le_add N _ _
  linarith

/-- Mesh-refinement-uniform global second-order convergence across all refinements
$L \ge 1, K \ge 3, h > 0$ at fixed domain length $D = L(K + \alpha)h$. -/
theorem secondOrder_musclTrap_convergence_1D_uniform
    {D u lam α t₀ T C_stab C_norm : ℝ}
    (hD : 0 < D) (hα : 0 < α) (hα1 : α ≤ 1) (hu : 0 < u) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hT : 0 ≤ T) (hCstab : 0 ≤ C_stab) (hCnorm : 0 ≤ C_norm)
    {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀) (hper : Function.Periodic s₀ D) :
    ∃ C_final ≥ 0,
      ∀ (L K : ℕ), 1 ≤ L → 3 ≤ K → ∀ (h dt : ℝ), 0 < h → dt = lam * h / u →
        blockDomainLength L K α h = D →
        ∀ (N : Seminorm ℝ (BlockGrid L K → ℝ)), (∀ v, N v ≤ C_norm * ‖v‖) →
        ∀ (S : ℕ → BlockGrid L K → ℝ) (numSteps : ℕ),
          S 0 = blockExactAvg α h u t₀ s₀ t₀ →
          (∀ n < numSteps,
            S (n + 1) =
              blockMusclTrapPhi u dt lam α h (blockForwardSlope α h) (S n) (S (n + 1))) →
          (numSteps : ℝ) * dt ≤ T →
          IsErrorPropagationStableWith u dt lam α h (blockForwardSlope α h) N S
            (fun n ↦ wwGridFunc α h u t₀ lam s₀ (t₀ + (n : ℝ) * dt)) numSteps C_stab →
          N (S numSteps - blockExactAvg α h u t₀ s₀ (t₀ + (numSteps : ℝ) * dt)) ≤
            C_final * h ^ 2 := by
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_iteratedDeriv_bound_of_periodic hD hs₀ hper 2 (by norm_num)
  obtain ⟨M₃, hM₃_nn, hM₃⟩ := exists_iteratedDeriv_bound_of_periodic hD hs₀ hper 3 (by norm_num)
  obtain ⟨M₄, hM₄_nn, hM₄⟩ := exists_iteratedDeriv_bound_of_periodic hD hs₀ hper 4 (by norm_num)
  refine ⟨C_norm * ((1 / 2) * M₂) + (T * u / lam) *
      (C_stab + C_norm * wwOneStepErrConst D M₃ M₄) + C_norm * ((1 / 2) * M₂),
    by rw [wwOneStepErrConst_def]; positivity, ?_⟩
  intro L K hL hK3 h dt hh hdt hdom N hN_le S numSteps hS0 hsteps hnum hstab
  have hper' : Function.Periodic s₀ (blockDomainLength L K α h) := hdom.symm ▸ hper
  have hinit : N (S 0 - wwGridFunc α h u t₀ lam s₀ t₀) ≤ (C_norm * ((1 / 2) * M₂)) * h ^ 2 := by
    rw [hS0, show (blockExactAvg (L := L) (K := K) α h u t₀ s₀ t₀ -
        wwGridFunc (L := L) (K := K) α h u t₀ lam s₀ t₀) =
        -(wwGridFunc (L := L) (K := K) α h u t₀ lam s₀ t₀ -
          blockExactAvg (L := L) (K := K) α h u t₀ s₀ t₀) by abel, map_neg_eq_map]
    calc
      N _ ≤ C_norm * ‖wwGridFunc (L := L) (K := K) α h u t₀ lam s₀ t₀ -
            blockExactAvg (L := L) (K := K) α h u t₀ s₀ t₀‖ := hN_le _
      _ ≤ C_norm * ((1 / 2) * M₂ * h ^ 2) := mul_le_mul_of_nonneg_left
            (wwGridFunc_sub_exactAvg_bound hα hα1 hh (le_of_lt hlam) hlam1 hM₂ t₀) hCnorm
      _ = C_norm * ((1 / 2) * M₂) * h ^ 2 := by ring
  have hconv := secondOrder_musclTrap_convergence_1D hL hK3 hα hα1 hh hu hlam hlam1 hdt
    hCnorm hs₀ hper' hM₂ hM₃ hM₄ N hN_le S numSteps hsteps hnum hinit hstab
  rwa [hdom] at hconv

/-- Concrete $L^\infty$-norm corollary of global second-order convergence (`C_norm = 1`). -/
theorem secondOrder_musclTrap_convergence_1D_linf {L K : ℕ} (hL : 1 ≤ L) (hK3 : 3 ≤ K)
    {u dt lam α h t₀ T C_stab M₂ M₃ M₄ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hh : 0 < h) (hu : 0 < u) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hdt : dt = lam * h / u) {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀)
    (hper : Function.Periodic s₀ (blockDomainLength L K α h))
    (hM₂ : ∀ y, |iteratedDeriv 2 s₀ y| ≤ M₂) (hM₃ : ∀ y, |iteratedDeriv 3 s₀ y| ≤ M₃)
    (hM₄ : ∀ y, |iteratedDeriv 4 s₀ y| ≤ M₄) (S : ℕ → BlockGrid L K → ℝ) (numSteps : ℕ)
    (hS0 : S 0 = blockExactAvg α h u t₀ s₀ t₀)
    (hsteps : ∀ n < numSteps,
      S (n + 1) = blockMusclTrapPhi u dt lam α h (blockForwardSlope α h) (S n) (S (n + 1)))
    (hnum : (numSteps : ℝ) * dt ≤ T)
    (hstab : IsErrorPropagationStableWith u dt lam α h (blockForwardSlope α h)
      (normSeminorm ℝ (BlockGrid L K → ℝ)) S
      (fun n ↦ wwGridFunc α h u t₀ lam s₀ (t₀ + (n : ℝ) * dt)) numSteps C_stab) :
    ‖S numSteps - blockExactAvg α h u t₀ s₀ (t₀ + (numSteps : ℝ) * dt)‖ ≤
      (M₂ + (T * u / lam) *
        (C_stab + wwOneStepErrConst (blockDomainLength L K α h) M₃ M₄)) * h ^ 2 := by
  have hinit : normSeminorm ℝ (BlockGrid L K → ℝ) (S 0 - wwGridFunc α h u t₀ lam s₀ t₀) ≤
      ((1 / 2) * M₂) * h ^ 2 := by
    rw [hS0, coe_normSeminorm, norm_sub_rev]
    exact wwGridFunc_sub_exactAvg_bound hα hα1 hh (le_of_lt hlam) hlam1 hM₂ t₀
  have hconv := secondOrder_musclTrap_convergence_1D hL hK3 hα hα1 hh hu hlam hlam1 hdt
    zero_le_one hs₀ hper hM₂ hM₃ hM₄ (normSeminorm ℝ (BlockGrid L K → ℝ))
    (fun v ↦ by simp) S numSteps hsteps hnum hinit hstab
  simp only [coe_normSeminorm, one_mul] at hconv
  linarith [show ((1 / 2) * M₂ + (T * u / lam) *
      (C_stab + wwOneStepErrConst (blockDomainLength L K α h) M₃ M₄) + (1 / 2) * M₂) * h ^ 2 =
      (M₂ + (T * u / lam) *
      (C_stab + wwOneStepErrConst (blockDomainLength L K α h) M₃ M₄)) * h ^ 2 by ring]

/-- Concrete cell-weighted $L^1$-norm corollary of global second-order convergence. -/
theorem secondOrder_musclTrap_convergence_1D_l1 {L K : ℕ} (hL : 1 ≤ L) (hK3 : 3 ≤ K)
    {u dt lam α h t₀ T C_stab M₂ M₃ M₄ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hh : 0 < h) (hu : 0 < u) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hdt : dt = lam * h / u) {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀)
    (hper : Function.Periodic s₀ (blockDomainLength L K α h))
    (hM₂ : ∀ y, |iteratedDeriv 2 s₀ y| ≤ M₂) (hM₃ : ∀ y, |iteratedDeriv 3 s₀ y| ≤ M₃)
    (hM₄ : ∀ y, |iteratedDeriv 4 s₀ y| ≤ M₄) (S : ℕ → BlockGrid L K → ℝ) (numSteps : ℕ)
    (hS0 : S 0 = blockExactAvg α h u t₀ s₀ t₀)
    (hsteps : ∀ n < numSteps,
      S (n + 1) = blockMusclTrapPhi u dt lam α h (blockForwardSlope α h) (S n) (S (n + 1)))
    (hnum : (numSteps : ℝ) * dt ≤ T)
    (hstab : IsErrorPropagationStableWith u dt lam α h (blockForwardSlope α h)
      (weightedL1Seminorm α h hα hh) S
      (fun n ↦ wwGridFunc α h u t₀ lam s₀ (t₀ + (n : ℝ) * dt)) numSteps C_stab) :
    weightedL1Norm α h (S numSteps - blockExactAvg α h u t₀ s₀ (t₀ + (numSteps : ℝ) * dt)) ≤
      (blockDomainLength L K α h * M₂ + (T * u / lam) *
        (C_stab + blockDomainLength L K α h *
          wwOneStepErrConst (blockDomainLength L K α h) M₃ M₄)) * h ^ 2 := by
  have hD_nn : 0 ≤ blockDomainLength L K α h := by rw [blockDomainLength_def]; positivity
  have hinit : weightedL1Seminorm α h hα hh (S 0 - wwGridFunc α h u t₀ lam s₀ t₀) ≤
      (blockDomainLength L K α h * ((1 / 2) * M₂)) * h ^ 2 := by
    rw [hS0, weightedL1Seminorm_apply]
    have hle := weightedL1Norm_le_domainLength_mul_norm hα hh
      (blockExactAvg (L := L) (K := K) α h u t₀ s₀ t₀ -
        wwGridFunc (L := L) (K := K) α h u t₀ lam s₀ t₀)
    rw [norm_sub_rev] at hle
    calc
      weightedL1Norm α h _ ≤ blockDomainLength L K α h *
            ‖wwGridFunc (L := L) (K := K) α h u t₀ lam s₀ t₀ -
              blockExactAvg (L := L) (K := K) α h u t₀ s₀ t₀‖ := hle
      _ ≤ blockDomainLength L K α h * ((1 / 2) * M₂ * h ^ 2) := mul_le_mul_of_nonneg_left
            (wwGridFunc_sub_exactAvg_bound hα hα1 hh (le_of_lt hlam) hlam1 hM₂ t₀) hD_nn
      _ = blockDomainLength L K α h * ((1 / 2) * M₂) * h ^ 2 := by ring
  have hconv := secondOrder_musclTrap_convergence_1D hL hK3 hα hα1 hh hu hlam hlam1 hdt
    hD_nn hs₀ hper hM₂ hM₃ hM₄ (weightedL1Seminorm α h hα hh)
    (fun v ↦ by
      rw [weightedL1Seminorm_apply]; exact weightedL1Norm_le_domainLength_mul_norm hα hh v)
    S numSteps hsteps hnum hinit hstab
  rw [weightedL1Seminorm_apply] at hconv
  linarith [show (blockDomainLength L K α h * ((1 / 2) * M₂) + (T * u / lam) *
      (C_stab + blockDomainLength L K α h *
        wwOneStepErrConst (blockDomainLength L K α h) M₃ M₄) +
      blockDomainLength L K α h * ((1 / 2) * M₂)) * h ^ 2 =
      (blockDomainLength L K α h * M₂ + (T * u / lam) *
      (C_stab + blockDomainLength L K α h *
        wwOneStepErrConst (blockDomainLength L K α h) M₃ M₄)) * h ^ 2 by ring]

/-! ### 3. Unconditional Non-Vacuity Witness on a Genuine 1D Cut-Cell Mesh -/

private abbrev witnessCell (i : Fin 4) : BlockGrid 1 3 := (0, i)

private lemma witness_blockSucc_0 : blockSucc (witnessCell 0) = witnessCell 1 := by
  simp [witnessCell, blockSucc_def]

private lemma witness_blockSucc_1 : blockSucc (witnessCell 1) = witnessCell 2 := by
  simp [witnessCell, blockSucc_def]

private lemma witness_blockSucc_2 : blockSucc (witnessCell 2) = witnessCell 3 := by
  simp [witnessCell, blockSucc_def]

private lemma witness_blockSucc_3 : blockSucc (witnessCell 3) = witnessCell 0 := by
  simp [witnessCell, blockSucc_def]

private lemma witness_blockPred_0 : blockPred (witnessCell 0) = witnessCell 3 := by
  simp [witnessCell, blockPred_def]

private lemma witness_blockPred_1 : blockPred (witnessCell 1) = witnessCell 0 := by
  simp [witnessCell, blockPred_def]

private lemma witness_blockPred_2 : blockPred (witnessCell 2) = witnessCell 1 := by
  simp [witnessCell, blockPred_def]

private lemma witness_blockPred_3 : blockPred (witnessCell 3) = witnessCell 2 := by
  simp [witnessCell, blockPred_def]

private lemma witness_step_coords (v : BlockGrid 1 3 → ℝ) :
    let w := blockMusclTrapStep 1 (1 / 7) (1 / 2) (1 / 2) (2 / 7) v
    let v0 := v (witnessCell 0); let v1 := v (witnessCell 1)
    let v2 := v (witnessCell 2); let v3 := v (witnessCell 3)
    w (witnessCell 0) = 135 / 151 * v0 - 169 / 604 * v1 + 23 / 302 * v2 + 187 / 604 * v3 ∧
    w (witnessCell 1) = 52 / 151 * v0 + 109 / 151 * v1 - 37 / 302 * v2 + 17 / 302 * v3 ∧
    w (witnessCell 2) = 3 / 8 * v1 + 3 / 4 * v2 - 1 / 8 * v3 ∧
    w (witnessCell 3) = -44 / 151 * v0 + 13 / 302 * v1 + 101 / 302 * v2 + 138 / 151 * v3 := by
  have hdt : (1 / 7 : ℝ) = (1 / 2) * (2 / 7) / 1 := by norm_num
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hu : (1 : ℝ) ≠ 0 := by norm_num
  have hh : (2 / 7 : ℝ) ≠ 0 := by norm_num
  set r := blockMusclTrapPhi 1 (1 / 7) (1 / 2) (1 / 2) (2 / 7)
    (blockForwardSlope (1 / 2) (2 / 7)) v 0
  have hr0 : r (witnessCell 0) =
      v (witnessCell 0) - 1 / 6 * v (witnessCell 1) + 1 / 6 * v (witnessCell 3) := by
    dsimp only [r]
    rw [blockMusclTrapPhi_forward_zero (by omega) hα hu hh hdt v 0 (witnessCell 0) rfl,
      witness_blockSucc_0, witness_blockPred_0]
    simp only [Pi.zero_apply]; ring
  have hr1 : r (witnessCell 1) =
      1 / 6 * v (witnessCell 0) + 17 / 24 * v (witnessCell 1) - 1 / 8 * v (witnessCell 2) := by
    dsimp only [r]
    rw [blockMusclTrapPhi_forward_one (by omega) hα hu hh hdt v 0 (witnessCell 1) rfl,
      witness_blockSucc_1, witness_blockPred_1]
    simp only [Pi.zero_apply]; ring
  have hr2 : r (witnessCell 2) =
      3 / 8 * v (witnessCell 1) + 3 / 4 * v (witnessCell 2) - 1 / 8 * v (witnessCell 3) := by
    dsimp only [r]
    rw [blockMusclTrapPhi_forward_normal hu hh hdt v 0 (witnessCell 2) (by decide) (by decide)
      (by decide), witness_blockSucc_2, witness_blockPred_2]
    ring
  have hr3 : r (witnessCell 3) =
      -1 / 6 * v (witnessCell 0) + 3 / 8 * v (witnessCell 2) + 25 / 24 * v (witnessCell 3) := by
    dsimp only [r]
    rw [blockMusclTrapPhi_forward_K (by omega) hα hu hh hdt v 0 (witnessCell 3) rfl,
      witness_blockSucc_3, witness_blockPred_3]
    simp only [Pi.zero_apply]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [blockMusclTrapStep_def]
    change blockImplicitResolv (1 / 2) (1 / 2) r (witnessCell 0) = _
    rw [blockImplicitResolv_def, cutCellImplicitDet_def]
    simp only [show ((0 : Fin 4) : ℕ) = 0 from rfl, show (0 : ℕ) ≠ 3 by decide, ↓reduceIte,
      witness_blockPred_0, witness_blockSucc_0]
    rw [hr3, hr0, hr1]; ring
  · rw [blockMusclTrapStep_def]
    change blockImplicitResolv (1 / 2) (1 / 2) r (witnessCell 1) = _
    rw [blockImplicitResolv_def, cutCellImplicitDet_def]
    simp only [show ((1 : Fin 4) : ℕ) = 1 from rfl, show (1 : ℕ) ≠ 3 by decide,
      show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, witness_blockPred_1, witness_blockPred_0]
    rw [hr3, hr0, hr1]; ring
  · rw [blockMusclTrapStep_def]
    change blockImplicitResolv (1 / 2) (1 / 2) r (witnessCell 2) = _
    rw [blockImplicitResolv_def]
    simp only [show ((2 : Fin 4) : ℕ) = 2 from rfl, show (2 : ℕ) ≠ 3 by decide,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    exact hr2
  · rw [blockMusclTrapStep_def]
    change blockImplicitResolv (1 / 2) (1 / 2) r (witnessCell 3) = _
    rw [blockImplicitResolv_def, cutCellImplicitDet_def]
    simp only [show ((3 : Fin 4) : ℕ) = 3 from rfl, ↓reduceIte, witness_blockSucc_3,
      witness_blockSucc_0]
    rw [hr3, hr0, hr1]; ring

private noncomputable def witnessLyapunovMap :
    (BlockGrid 1 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := WithLp.toLp 2
    ![v (witnessCell 0) + 2 * v (witnessCell 1) + 2 * v (witnessCell 2) + 2 * v (witnessCell 3),
      -3 * v (witnessCell 0) + v (witnessCell 1) + 2 * v (witnessCell 2),
      -3 * v (witnessCell 1) + v (witnessCell 2) + 2 * v (witnessCell 3),
      v (witnessCell 3) - v (witnessCell 2)]
  map_add' u v := by
    ext i; fin_cases i <;> simp [Pi.add_apply] <;> ring
  map_smul' c v := by
    ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring

private noncomputable def witnessLyapunovSeminorm : Seminorm ℝ (BlockGrid 1 3 → ℝ) :=
  (normSeminorm ℝ (EuclideanSpace ℝ (Fin 4))).comp witnessLyapunovMap

private lemma witnessLyapunovSeminorm_sq (v : BlockGrid 1 3 → ℝ) :
    (witnessLyapunovSeminorm v) ^ 2 =
      (v (witnessCell 0) + 2 * v (witnessCell 1) + 2 * v (witnessCell 2) + 2 * v (witnessCell 3))
          ^ 2 +
        (-3 * v (witnessCell 0) + v (witnessCell 1) + 2 * v (witnessCell 2)) ^ 2 +
        (-3 * v (witnessCell 1) + v (witnessCell 2) + 2 * v (witnessCell 3)) ^ 2 +
        (v (witnessCell 3) - v (witnessCell 2)) ^ 2 := by
  change ‖witnessLyapunovMap v‖ ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [witnessLyapunovMap, Real.norm_eq_abs, sq_abs]

private lemma witnessLyapunovSeminorm_le_norm (v : BlockGrid 1 3 → ℝ) :
    witnessLyapunovSeminorm v ≤ 12 * ‖v‖ := by
  have h0 : |v (witnessCell 0)| ≤ ‖v‖ := norm_le_pi_norm v (witnessCell 0)
  have h1 : |v (witnessCell 1)| ≤ ‖v‖ := norm_le_pi_norm v (witnessCell 1)
  have h2 : |v (witnessCell 2)| ≤ ‖v‖ := norm_le_pi_norm v (witnessCell 2)
  have h3 : |v (witnessCell 3)| ≤ ‖v‖ := norm_le_pi_norm v (witnessCell 3)
  rw [abs_le] at h0 h1 h2 h3
  have hsq : (witnessLyapunovSeminorm v) ^ 2 ≤ (12 * ‖v‖) ^ 2 := by
    rw [witnessLyapunovSeminorm_sq]
    nlinarith [norm_nonneg v]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma norm_le_witnessLyapunovSeminorm (v : BlockGrid 1 3 → ℝ) :
    ‖v‖ ≤ witnessLyapunovSeminorm v := by
  set t0 := v (witnessCell 0) + 2 * v (witnessCell 1) + 2 * v (witnessCell 2) +
    2 * v (witnessCell 3)
  set t1 := -3 * v (witnessCell 0) + v (witnessCell 1) + 2 * v (witnessCell 2)
  set t2 := -3 * v (witnessCell 1) + v (witnessCell 2) + 2 * v (witnessCell 3)
  set t3 := v (witnessCell 3) - v (witnessCell 2)
  have hNsq : (witnessLyapunovSeminorm v) ^ 2 = t0 ^ 2 + t1 ^ 2 + t2 ^ 2 + t3 ^ 2 :=
    witnessLyapunovSeminorm_sq v
  have hNnn : 0 ≤ witnessLyapunovSeminorm v := apply_nonneg _ _
  have ht0 : |t0| ≤ witnessLyapunovSeminorm v :=
    le_of_sq_le_sq (by rw [sq_abs, hNsq]; nlinarith [sq_nonneg t1, sq_nonneg t2, sq_nonneg t3])
      hNnn
  have ht1 : |t1| ≤ witnessLyapunovSeminorm v :=
    le_of_sq_le_sq (by rw [sq_abs, hNsq]; nlinarith [sq_nonneg t0, sq_nonneg t2, sq_nonneg t3])
      hNnn
  have ht2 : |t2| ≤ witnessLyapunovSeminorm v :=
    le_of_sq_le_sq (by rw [sq_abs, hNsq]; nlinarith [sq_nonneg t0, sq_nonneg t1, sq_nonneg t3])
      hNnn
  have ht3 : |t3| ≤ witnessLyapunovSeminorm v :=
    le_of_sq_le_sq (by rw [sq_abs, hNsq]; nlinarith [sq_nonneg t0, sq_nonneg t1, sq_nonneg t2])
      hNnn
  rw [abs_le] at ht0 ht1 ht2 ht3
  rw [pi_norm_le_iff_of_nonneg hNnn]
  rintro ⟨b, r⟩
  have hb : b = 0 := Subsingleton.elim b 0
  subst hb
  rw [Real.norm_eq_abs, abs_le]
  fin_cases r
  · change -witnessLyapunovSeminorm v ≤ v (witnessCell 0) ∧
      v (witnessCell 0) ≤ witnessLyapunovSeminorm v
    have hid : 63 * v (witnessCell 0) = 9 * t0 - 18 * t1 - 18 * t3 := by
      dsimp only [t0, t1, t3]; ring
    constructor <;> linarith
  · change -witnessLyapunovSeminorm v ≤ v (witnessCell 1) ∧
      v (witnessCell 1) ≤ witnessLyapunovSeminorm v
    have hid : 63 * v (witnessCell 1) = 9 * t0 + 3 * t1 - 14 * t2 + 10 * t3 := by
      dsimp only [t0, t1, t2, t3]; ring
    constructor <;> linarith
  · change -witnessLyapunovSeminorm v ≤ v (witnessCell 2) ∧
      v (witnessCell 2) ≤ witnessLyapunovSeminorm v
    have hid : 63 * v (witnessCell 2) = 9 * t0 + 3 * t1 + 7 * t2 - 32 * t3 := by
      dsimp only [t0, t1, t2, t3]; ring
    constructor <;> linarith
  · change -witnessLyapunovSeminorm v ≤ v (witnessCell 3) ∧
      v (witnessCell 3) ≤ witnessLyapunovSeminorm v
    have hid : 63 * v (witnessCell 3) = 9 * t0 + 3 * t1 + 7 * t2 + 31 * t3 := by
      dsimp only [t0, t1, t2, t3]; ring
    constructor <;> linarith

private lemma witnessLyapunovSeminorm_step_le (v : BlockGrid 1 3 → ℝ) :
    witnessLyapunovSeminorm (blockMusclTrapStep 1 (1 / 7) (1 / 2) (1 / 2) (2 / 7) v) ≤
      witnessLyapunovSeminorm v := by
  have hsq :
      (witnessLyapunovSeminorm (blockMusclTrapStep 1 (1 / 7) (1 / 2) (1 / 2) (2 / 7) v)) ^ 2 ≤
        (witnessLyapunovSeminorm v) ^ 2 := by
    rcases witness_step_coords v with ⟨hw0, hw1, hw2, hw3⟩
    rw [witnessLyapunovSeminorm_sq, witnessLyapunovSeminorm_sq, hw0, hw1, hw2, hw3]
    set v0 := v (witnessCell 0); set v1 := v (witnessCell 1)
    set v2 := v (witnessCell 2); set v3 := v (witnessCell 3)
    set u0 := v1 - v0; set u1 := v2 - v1; set u2 := v3 - v2
    have hdiff :
        ((v0 + 2 * v1 + 2 * v2 + 2 * v3) ^ 2 + (-3 * v0 + v1 + 2 * v2) ^ 2 +
            (-3 * v1 + v2 + 2 * v3) ^ 2 + (v3 - v2) ^ 2) -
          (((135 / 151 * v0 - 169 / 604 * v1 + 23 / 302 * v2 + 187 / 604 * v3) +
              2 * (52 / 151 * v0 + 109 / 151 * v1 - 37 / 302 * v2 + 17 / 302 * v3) +
              2 * (3 / 8 * v1 + 3 / 4 * v2 - 1 / 8 * v3) +
              2 * (-44 / 151 * v0 + 13 / 302 * v1 + 101 / 302 * v2 + 138 / 151 * v3)) ^ 2 +
            (-3 * (135 / 151 * v0 - 169 / 604 * v1 + 23 / 302 * v2 + 187 / 604 * v3) +
              (52 / 151 * v0 + 109 / 151 * v1 - 37 / 302 * v2 + 17 / 302 * v3) +
              2 * (3 / 8 * v1 + 3 / 4 * v2 - 1 / 8 * v3)) ^ 2 +
            (-3 * (52 / 151 * v0 + 109 / 151 * v1 - 37 / 302 * v2 + 17 / 302 * v3) +
              (3 / 8 * v1 + 3 / 4 * v2 - 1 / 8 * v3) +
              2 * (-44 / 151 * v0 + 13 / 302 * v1 + 101 / 302 * v2 + 138 / 151 * v3)) ^ 2 +
            ((-44 / 151 * v0 + 13 / 302 * v1 + 101 / 302 * v2 + 138 / 151 * v3) -
              (3 / 8 * v1 + 3 / 4 * v2 - 1 / 8 * v3)) ^ 2) =
          (19128 / 22801 : ℝ) * (u0 + (8917 / 19128) * u1 - (7171 / 38256) * u2) ^ 2 +
            (107393 / 76512 : ℝ) * (u1 + (27713 / 107393) * u2) ^ 2 +
            (634773 / 3436576 : ℝ) * u2 ^ 2 := by
      dsimp only [u0, u1, u2]; ring
    nlinarith [sq_nonneg (u0 + (8917 / 19128 : ℝ) * u1 - (7171 / 38256 : ℝ) * u2),
      sq_nonneg (u1 + (27713 / 107393 : ℝ) * u2), sq_nonneg u2]
  exact le_of_sq_le_sq hsq (apply_nonneg _ _)

/-- Unconditional joint non-vacuity witness for `IsErrorPropagationStableWith` and
`secondOrder_musclTrap_convergence_1D`: on the genuine cut-cell mesh `BlockGrid 1 3` with
cut-cell fraction $\alpha = 1/2$, CFL number $\lambda = 1/2$, speed $u = 1$, mesh width $h = 2/7$
(domain length $D = 1$), time step $\Delta t = 1/7$, and smooth non-constant $1$-periodic profile
$s_0(x) = \sin(2\pi x)$, there exist a genuine norm `N` equivalent to `‖·‖`, a time-marching
MUSCL-Trap solution `S`, derivative bounds `M₂, M₃, M₄`, and explicit constants `C_stab, C₀ ≥ 0`
satisfying every hypothesis (and hence the convergence bound) of
`secondOrder_musclTrap_convergence_1D` for every number of time steps `numSteps`. -/
theorem exists_secondOrder_musclTrap_witness_1D :
    ∃ (N : Seminorm ℝ (BlockGrid 1 3 → ℝ)) (S : ℕ → BlockGrid 1 3 → ℝ)
      (M₂ M₃ M₄ C_stab C₀ : ℝ),
      let s₀ : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi * x)
      blockDomainLength 1 3 (1 / 2) (2 / 7) = 1 ∧
      ContDiff ℝ 4 s₀ ∧
      Function.Periodic s₀ (blockDomainLength 1 3 (1 / 2) (2 / 7)) ∧
      (∃ x y, s₀ x ≠ s₀ y) ∧
      (∀ y, |iteratedDeriv 2 s₀ y| ≤ M₂) ∧
      (∀ y, |iteratedDeriv 3 s₀ y| ≤ M₃) ∧
      (∀ y, |iteratedDeriv 4 s₀ y| ≤ M₄) ∧
      (∀ v, ‖v‖ ≤ N v ∧ N v ≤ 12 * ‖v‖) ∧
      S 0 = blockExactAvg (1 / 2) (2 / 7) 1 0 s₀ 0 ∧
      (∀ n, S (n + 1) =
        blockMusclTrapPhi 1 (1 / 7) (1 / 2) (1 / 2) (2 / 7)
          (blockForwardSlope (1 / 2) (2 / 7)) (S n) (S (n + 1))) ∧
      0 ≤ C₀ ∧
      N (S 0 - wwGridFunc (1 / 2) (2 / 7) 1 0 (1 / 2) s₀ 0) ≤ C₀ * (2 / 7) ^ 2 ∧
      (∀ numSteps : ℕ,
        IsErrorPropagationStableWith 1 (1 / 7) (1 / 2) (1 / 2) (2 / 7)
          (blockForwardSlope (1 / 2) (2 / 7)) N S
          (fun n ↦ wwGridFunc (1 / 2) (2 / 7) 1 0 (1 / 2) s₀ (0 + (n : ℝ) * (1 / 7)))
          numSteps C_stab) ∧
      (∀ (numSteps : ℕ) (T : ℝ), (numSteps : ℝ) * (1 / 7) ≤ T →
        N (S numSteps - blockExactAvg (1 / 2) (2 / 7) 1 0 s₀ (0 + (numSteps : ℝ) * (1 / 7))) ≤
          (C₀ + (T * 1 / (1 / 2)) *
            (C_stab + 12 * wwOneStepErrConst (blockDomainLength 1 3 (1 / 2) (2 / 7)) M₃ M₄) +
            12 * ((1 / 2) * M₂)) * (2 / 7) ^ 2) := by
  let s₀ : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi * x)
  have hdom : blockDomainLength 1 3 (1 / 2) (2 / 7) = 1 := by
    rw [blockDomainLength_def]; norm_num
  have hs₀ : ContDiff ℝ 4 s₀ :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hper1 : Function.Periodic s₀ 1 := fun x ↦ by
    dsimp only [s₀]
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring]
    exact Real.sin_add_two_pi _
  have hper : Function.Periodic s₀ (blockDomainLength 1 3 (1 / 2) (2 / 7)) := by
    rwa [hdom]
  have hnonconst : ∃ x y, s₀ x ≠ s₀ y := by
    refine ⟨0, 1 / 4, ?_⟩
    dsimp only [s₀]
    rw [mul_zero, Real.sin_zero, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
      Real.sin_pi_div_two]
    norm_num
  obtain ⟨M₂, hM₂_nn, hM₂⟩ :=
    exists_iteratedDeriv_bound_of_periodic zero_lt_one hs₀ hper1 2 (by norm_num)
  obtain ⟨M₃, hM₃_nn, hM₃⟩ :=
    exists_iteratedDeriv_bound_of_periodic zero_lt_one hs₀ hper1 3 (by norm_num)
  obtain ⟨M₄, hM₄_nn, hM₄⟩ :=
    exists_iteratedDeriv_bound_of_periodic zero_lt_one hs₀ hper1 4 (by norm_num)
  let S : ℕ → BlockGrid 1 3 → ℝ :=
    Nat.rec (blockExactAvg (1 / 2) (2 / 7) 1 0 s₀ 0)
      (fun _ prev ↦ blockMusclTrapStep 1 (1 / 7) (1 / 2) (1 / 2) (2 / 7) prev)
  have hS0 : S 0 = blockExactAvg (1 / 2) (2 / 7) 1 0 s₀ 0 := rfl
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hh : (0 : ℝ) < 2 / 7 := by norm_num
  have hu : (0 : ℝ) < 1 := by norm_num
  have hlam : (0 : ℝ) < 1 / 2 := by norm_num
  have hlam1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hdt : (1 / 7 : ℝ) = (1 / 2) * (2 / 7) / 1 := by norm_num
  have hsteps : ∀ n, S (n + 1) =
      blockMusclTrapPhi 1 (1 / 7) (1 / 2) (1 / 2) (2 / 7)
        (blockForwardSlope (1 / 2) (2 / 7)) (S n) (S (n + 1)) := fun n ↦
    blockMusclTrapStep_eq_phi (by omega) hα hα1 (ne_of_gt hu) (ne_of_gt hh) hdt (S n)
  let C₂ := wwOneStepErrConst (blockDomainLength 1 3 (1 / 2) (2 / 7)) M₃ M₄
  have hC₂_nn : 0 ≤ C₂ := by
    dsimp only [C₂]; rw [wwOneStepErrConst_def, hdom]; positivity
  let C_stab : ℝ := 48 * C₂
  let C₀ : ℝ := 12 * ((1 / 2) * M₂)
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hinit :
      witnessLyapunovSeminorm (S 0 - wwGridFunc (1 / 2) (2 / 7) 1 0 (1 / 2) s₀ 0) ≤
        C₀ * (2 / 7) ^ 2 := by
    rw [hS0, show (blockExactAvg (L := 1) (K := 3) (1 / 2) (2 / 7) 1 0 s₀ 0 -
        wwGridFunc (L := 1) (K := 3) (1 / 2) (2 / 7) 1 0 (1 / 2) s₀ 0) =
        -(wwGridFunc (L := 1) (K := 3) (1 / 2) (2 / 7) 1 0 (1 / 2) s₀ 0 -
          blockExactAvg (L := 1) (K := 3) (1 / 2) (2 / 7) 1 0 s₀ 0) by abel, map_neg_eq_map]
    calc
      witnessLyapunovSeminorm _ ≤
          12 * ‖wwGridFunc (L := 1) (K := 3) (1 / 2) (2 / 7) 1 0 (1 / 2) s₀ 0 -
            blockExactAvg (L := 1) (K := 3) (1 / 2) (2 / 7) 1 0 s₀ 0‖ :=
        witnessLyapunovSeminorm_le_norm _
      _ ≤ 12 * ((1 / 2) * M₂ * (2 / 7) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (wwGridFunc_sub_exactAvg_bound hα hα1 hh (le_of_lt hlam) hlam1 hM₂ 0) (by norm_num)
      _ = C₀ * (2 / 7) ^ 2 := by dsimp only [C₀]; ring
  have hstab : ∀ numSteps : ℕ,
      IsErrorPropagationStableWith 1 (1 / 7) (1 / 2) (1 / 2) (2 / 7)
        (blockForwardSlope (1 / 2) (2 / 7)) witnessLyapunovSeminorm S
        (fun n ↦ wwGridFunc (1 / 2) (2 / 7) 1 0 (1 / 2) s₀ (0 + (n : ℝ) * (1 / 7)))
        numSteps C_stab := fun numSteps ↦ by
    refine ⟨by dsimp only [C_stab]; positivity, fun n _ ↦ ?_⟩
    set W : ℕ → BlockGrid 1 3 → ℝ :=
      fun k ↦ wwGridFunc (1 / 2) (2 / 7) 1 0 (1 / 2) s₀ (0 + (k : ℝ) * (1 / 7))
    set err := blockOneStepError 1 (1 / 7) (1 / 2) (1 / 2) (2 / 7)
      (blockForwardSlope (1 / 2) (2 / 7)) (W n) (W (n + 1))
    have hdec := blockMusclTrap_error_decomp 1 (1 / 7) (1 / 2) (1 / 2) (2 / 7)
      (blockForwardSlope_add (1 / 2) (2 / 7)) (Wprev := W n) (Wcurr := W (n + 1)) (hsteps n)
    have hphi := blockMusclTrapPhi_eq_step_add_resolv_sub (by omega) hα hα1 (ne_of_gt hu)
      (ne_of_gt hh) hdt hdec
    have herr_norm : ‖err‖ ≤ C₂ * (2 / 7) ^ 3 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro p; rw [Real.norm_eq_abs]
      have ht_eq : (0 : ℝ) + ((n + 1 : ℕ) : ℝ) * (1 / 7) =
          (0 + (n : ℝ) * (1 / 7)) + (1 / 7) := by push_cast; ring
      dsimp only [err, W]; rw [ht_eq]
      exact wwGridFunc_oneStepError_bound le_rfl le_rfl hα hα1 hh hu (le_of_lt hlam) hlam1 hdt
        hs₀ hper hM₃ hM₄ (0 + (n : ℝ) * (1 / 7)) p
    have hres : ‖blockImplicitResolv (1 / 2) (1 / 2) err - err‖ ≤ 4 * ‖err‖ := by
      have h1 := norm_sub_le (blockImplicitResolv (1 / 2) (1 / 2) err) err
      have h2 := norm_blockImplicitResolv_le hα hα1 (le_of_lt hlam) hlam1 err
      linarith
    have htri :
        witnessLyapunovSeminorm
            (blockMusclTrapPhi 1 (1 / 7) (1 / 2) (1 / 2) (2 / 7)
              (blockForwardSlope (1 / 2) (2 / 7)) (S n - W n) (S (n + 1) - W (n + 1))) ≤
          witnessLyapunovSeminorm
              (blockMusclTrapStep 1 (1 / 7) (1 / 2) (1 / 2) (2 / 7) (S n - W n)) +
            witnessLyapunovSeminorm (blockImplicitResolv (1 / 2) (1 / 2) err - err) := by
      rw [hphi]; exact map_add_le_add witnessLyapunovSeminorm _ _
    have hstep_le := witnessLyapunovSeminorm_step_le (S n - W n)
    have hpert :
        witnessLyapunovSeminorm (blockImplicitResolv (1 / 2) (1 / 2) err - err) ≤
          C_stab * (2 / 7) ^ 3 := by
      calc
        witnessLyapunovSeminorm _ ≤ 12 * ‖blockImplicitResolv (1 / 2) (1 / 2) err - err‖ :=
          witnessLyapunovSeminorm_le_norm _
        _ ≤ 12 * (4 * ‖err‖) := mul_le_mul_of_nonneg_left hres (by norm_num)
        _ ≤ 12 * (4 * (C₂ * (2 / 7) ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herr_norm (by norm_num))
            (by norm_num)
        _ = C_stab * (2 / 7) ^ 3 := by dsimp only [C_stab]; ring
    linarith
  refine ⟨witnessLyapunovSeminorm, S, M₂, M₃, M₄, C_stab, C₀,
    hdom, hs₀, hper, hnonconst, hM₂, hM₃, hM₄,
    fun v ↦ ⟨norm_le_witnessLyapunovSeminorm v, witnessLyapunovSeminorm_le_norm v⟩,
    hS0, hsteps, hC₀_nn, hinit, hstab, ?_⟩
  intro numSteps T hnum
  exact secondOrder_musclTrap_convergence_1D le_rfl le_rfl hα hα1 hh hu hlam hlam1 hdt
    (by norm_num) hs₀ hper hM₂ hM₃ hM₄ witnessLyapunovSeminorm
    witnessLyapunovSeminorm_le_norm S numSteps (fun n _ ↦ hsteps n) hnum hinit (hstab numSteps)

end Papers.arxiv_2310_16101
