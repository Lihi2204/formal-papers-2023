module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Zavrakli, Andrew Parnell, and
   Subhrakanti Dey, "Output Feedback Reinforcement Learning with Parameter Optimisation for
   Temperature Control in a Material Extrusion Additive Manufacturing system",
   arXiv:2310.03599 (v1), https://arxiv.org/abs/2310.03599. Original paper copyright (c) 2023
   Eleni Zavrakli, Andrew Parnell, and Subhrakanti Dey, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Kalman Rank Criteria and Multi-Step Input-Output State Reconstruction

This module formalizes under standard Lean axioms the algebraic observability, controllability,
and multi-step input-output state reconstruction theory from Sections 3 and 4 of Eleni Zavrakli,
Andrew Parnell, and Subhrakanti Dey, *Output Feedback Reinforcement Learning with Parameter
Optimisation for Temperature Control in a Material Extrusion Additive Manufacturing system*
(`arXiv:2310.03599v1`):

1. **Kalman observability and controllability block-matrix criteria** (Section 3,
   `main.tex:126–147`): Building on `Matrix.observabilityMatrix` and `Matrix.controllabilityMatrix`
   (`PaperLib.LinearAlgebra.KalmanObservability.Decomposition`), we establish injectivity and
   full-column-rank characterizations of `Matrix.IsObservable`, unique initial-state determination
   from `|n|` input-output steps (`Matrix.eq_of_observabilityMatrix_rank_eq_card`), surjectivity
   and full-row-rank characterizations of `Matrix.IsControllable`, and `|n|`-step state-to-state
   steering (`Matrix.exists_control_of_controllabilityMatrix_rank_eq_card`).
2. **Multi-step input-output window matrices and recursive rollout identities** (Section 4,
   `main.tex:253–290`): Past-signal stacks `Matrix.pastSignalStack`, the `N`-step reachability
   window matrix `Matrix.reachabilityWindowMatrix` (`U_N`), the `N`-step reversed observability
   window matrix `Matrix.observabilityWindowMatrix` (`W_N`), the strictly upper block-Toeplitz
   Markov parameter matrix `Matrix.toeplitzMarkovMatrix` (`D_N`), specialization bridges at
   `N = Fintype.card n` (`Matrix.reachabilityWindowMatrix_card_eq_controllabilityMatrix` and
   `Matrix.observabilityWindowMatrix_card_eq_submatrix_rev`), and the exact `N`-step state, output,
   and stacked-output window identities (`Matrix.controlTrajectory_eq_pow_add_reachabilityWindow`,
   `Matrix.mulVec_controlTrajectory_eq_observability_add_reachabilityWindow`, and
   `Matrix.pastOutputStack_eq_observabilityWindow_add_toeplitz`).
3. **Moore–Penrose pseudoinverse delayed-state and augmented-state reconstruction** (Section 4,
   `main.tex:290–322`): Cayley–Hamilton rank stabilization
   `Matrix.rank_observabilityWindowMatrix_eq_of_card_le` (`rank W_N = rank O` for `|n| ≤ N`),
   full-column-rank Gramian positive definiteness and explicit left-inverse formula
   `W_N⁺ = (W_Nᵀ W_N)⁻¹ W_Nᵀ` under `Matrix.IsObservable A C` and `|n| ≤ N`, delayed-state
   recovery `Matrix.delayed_state_eq_pinv_pastOutput_sub`, the stacked input-output-reference
   history vector `Matrix.ioHistoryVec`, the augmented reconstruction matrix
   `Matrix.ioStateReconstructionMatrix` (`M`), the main exact reconstruction identity
   `Matrix.augState_eq_ioStateReconstructionMatrix_mulVec`, and a concrete non-diagonal `Fin 2`
   partial-observation benchmark (`Matrix.coupledFinTwoReconstruction_check`).

## Main declarations

- `Papers.arxiv_2310_03599.mulVec_observabilityMatrix_injective_iff_isObservable`,
  `Papers.arxiv_2310_03599.rank_observabilityMatrix_eq_card_iff_isObservable`,
  `Papers.arxiv_2310_03599.eq_of_observabilityMatrix_rank_eq_card`,
  `Papers.arxiv_2310_03599.mulVec_controllabilityMatrix_surjective_iff_isControllable`,
  `Papers.arxiv_2310_03599.rank_controllabilityMatrix_eq_card_iff_isControllable`,
  `Papers.arxiv_2310_03599.exists_control_of_controllabilityMatrix_rank_eq_card`.
- `Papers.arxiv_2310_03599.pastSignalStack`,
  `Papers.arxiv_2310_03599.reachabilityWindowMatrix`,
  `Papers.arxiv_2310_03599.reachabilityWindowMatrix_card_eq_controllabilityMatrix`,
  `Papers.arxiv_2310_03599.observabilityWindowMatrix`,
  `Papers.arxiv_2310_03599.observabilityWindowMatrix_card_eq_submatrix_rev`,
  `Papers.arxiv_2310_03599.toeplitzMarkovMatrix`.
- `Papers.arxiv_2310_03599.controlTrajectory_eq_pow_add_reachabilityWindow`,
  `Papers.arxiv_2310_03599.mulVec_controlTrajectory_eq_observability_add_reachabilityWindow`,
  `Papers.arxiv_2310_03599.pastOutputStack_eq_observabilityWindow_add_toeplitz`.
- `Papers.arxiv_2310_03599.ker_observabilityWindowMatrix_eq_unobservableSubmoduleUpTo`,
  `Papers.arxiv_2310_03599.rank_observabilityWindowMatrix_eq_of_card_le`,
  `Papers.arxiv_2310_03599.mulVec_observabilityWindowMatrix_injective`,
  `Papers.arxiv_2310_03599.rank_observabilityWindowMatrix_eq_card`,
  `Papers.arxiv_2310_03599.isUnit_transpose_mul_observabilityWindowMatrix`,
  `Papers.arxiv_2310_03599.posDef_transpose_mul_observabilityWindowMatrix`,
  `Papers.arxiv_2310_03599.pinv_observabilityWindowMatrix_eq`,
  `Papers.arxiv_2310_03599.pinv_mul_observabilityWindowMatrix`,
  `Papers.arxiv_2310_03599.delayed_state_eq_pinv_pastOutput_sub`.
- `Papers.arxiv_2310_03599.ioHistoryVec`,
  `Papers.arxiv_2310_03599.ioStateReconstructionMatrix`,
  `Papers.arxiv_2310_03599.ioStateReconstructionMatrix_mulVec_ioHistoryVec`,
  `Papers.arxiv_2310_03599.augState_eq_ioStateReconstructionMatrix_mulVec`,
  `Papers.arxiv_2310_03599.observabilityMatrix_coupledStateFinTwo_apply`,
  `Papers.arxiv_2310_03599.controllabilityMatrix_coupledStateFinTwo_apply`,
  `Papers.arxiv_2310_03599.coupledFinTwoReconstruction_check`.

## Source correspondence

Corresponds to Sections 3 and 4 of `main.tex` (`arXiv:2310.03599v1`):
- `\label{observability}` (`main.tex:126–133`): `Matrix.observabilityMatrix`,
  `mulVec_observabilityMatrix_injective_iff_isObservable`,
  `rank_observabilityMatrix_eq_card_iff_isObservable`,
  `eq_of_observabilityMatrix_rank_eq_card`.
- `\label{controllability}` (`main.tex:142–147`): `Matrix.controllabilityMatrix`,
  `mulVec_controllabilityMatrix_surjective_iff_isControllable`,
  `rank_controllabilityMatrix_eq_card_iff_isControllable`,
  `exists_control_of_controllabilityMatrix_rank_eq_card`.
- `\label{recursive state expression}` (`main.tex:254–263`): `pastSignalStack`,
  `reachabilityWindowMatrix`,
  `controlTrajectory_eq_pow_add_reachabilityWindow`.
- `\label{recursive output expression}` (`main.tex:265–267`):
  `mulVec_controlTrajectory_eq_observability_add_reachabilityWindow`.
- `\label{bary equation}` and horizon specialization (`main.tex:269–295`):
  `observabilityWindowMatrix`, `toeplitzMarkovMatrix`,
  `reachabilityWindowMatrix_card_eq_controllabilityMatrix`,
  `observabilityWindowMatrix_card_eq_submatrix_rev`,
  `pastOutputStack_eq_observabilityWindow_add_toeplitz`,
  `rank_observabilityWindowMatrix_eq_of_card_le`,
  `pinv_observabilityWindowMatrix_eq`, `pinv_mul_observabilityWindowMatrix`,
  `delayed_state_eq_pinv_pastOutput_sub`.
- `\label{aug_state_estimation}` (`main.tex:296–322`): `ioHistoryVec`,
  `ioStateReconstructionMatrix`,
  `augState_eq_ioStateReconstructionMatrix_mulVec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_03599

open Matrix

/-! ### 1. Kalman observability and controllability block-matrix criteria -/

section KalmanObservabilityCriteria
variable {n p : Type*} [Fintype n] [DecidableEq n]

/-- Matrix-vector multiplication by `Matrix.observabilityMatrix A C` is injective if and only if
`(A, C)` is observable over `ℝ`. -/
theorem mulVec_observabilityMatrix_injective_iff_isObservable
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    Function.Injective (observabilityMatrix A C).mulVec ↔ IsObservable A C := by
  rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot, ← unobservableSubmodule_eq_ker_observabilityMatrix,
    isObservable_iff]

/-- The Kalman observability matrix `Matrix.observabilityMatrix A C` has full column rank
`Fintype.card n` if and only if `(A, C)` is observable over `ℝ`. -/
theorem rank_observabilityMatrix_eq_card_iff_isObservable
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    (observabilityMatrix A C).rank = Fintype.card n ↔ IsObservable A C := by
  rw [(observabilityMatrix A C).rank_eq_card_iff_mulVec_injective,
    mulVec_observabilityMatrix_injective_iff_isObservable]

/-- **State determination from inputs and outputs**: if `Matrix.observabilityMatrix A C` has full
column rank `Fintype.card n`, then any two initial states `x₀, x₀' : n → ℝ` driven by the same
input sequence `u` that produce identical outputs `C *ᵥ controlTrajectory A B x₀ u k` for all
`k < Fintype.card n` are equal. -/
theorem eq_of_observabilityMatrix_rank_eq_card {m : Type*} [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {x₀ x₀' : n → ℝ} {u : ℕ → m → ℝ}
    (hrank : (observabilityMatrix A C).rank = Fintype.card n)
    (hy : ∀ k < Fintype.card n,
      C *ᵥ controlTrajectory A B x₀ u k = C *ᵥ controlTrajectory A B x₀' u k) :
    x₀ = x₀' := by
  have hobs : IsObservable A C := rank_observabilityMatrix_eq_card_iff_isObservable.mp hrank
  have hbot : unobservableSubmoduleUpTo A C (Fintype.card n) = ⊥ :=
    isObservable_iff_unobservableSubmoduleUpTo_card.mp hobs
  have hmem : x₀ - x₀' ∈ unobservableSubmoduleUpTo A C (Fintype.card n) := by
    rw [mem_unobservableSubmoduleUpTo_iff_controlTrajectory A B C]
    intro k hk
    have htraj :
        controlTrajectory A B (x₀ - x₀') 0 k =
          controlTrajectory A B x₀ u k - controlTrajectory A B x₀' u k := by
      simpa only [sub_self] using controlTrajectory_sub A B x₀ x₀' u u k
    rw [htraj, mulVec_sub, hy k hk, sub_self]
  rw [hbot, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

end KalmanObservabilityCriteria

section KalmanControllabilityCriteria
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Matrix-vector multiplication by `Matrix.controllabilityMatrix A B` is surjective if and only if
`(A, B)` is controllable over `ℝ`. -/
theorem mulVec_controllabilityMatrix_surjective_iff_isControllable
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    Function.Surjective (controllabilityMatrix A B).mulVec ↔ IsControllable A B := by
  rw [← coe_mulVecLin, ← LinearMap.range_eq_top, ← controllabilitySubspace_def,
    controllabilitySubspace_eq_reachableSubmodule, isControllable_iff]

/-- The Kalman controllability matrix `Matrix.controllabilityMatrix A B` has full row rank
`Fintype.card n` if and only if `(A, B)` is controllable over `ℝ`. -/
theorem rank_controllabilityMatrix_eq_card_iff_isControllable
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    (controllabilityMatrix A B).rank = Fintype.card n ↔ IsControllable A B := by
  rw [← controllabilityRank_eq_rank, controllabilityRank_eq_card_iff_isControllable]

/-- **Finite-step steering**: if `Matrix.controllabilityMatrix A B` has full row rank
`Fintype.card n`, then every initial state `x₀ : n → ℝ` can be steered to every target state
`x₁ : n → ℝ` in `Fintype.card n` steps by an input sequence `u : ℕ → m → ℝ`. -/
theorem exists_control_of_controllabilityMatrix_rank_eq_card
    {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hrank : (controllabilityMatrix A B).rank = Fintype.card n)
    (x₀ x₁ : n → ℝ) :
    ∃ u : ℕ → m → ℝ, controlTrajectory A B x₀ u (Fintype.card n) = x₁ := by
  have hctrl : IsControllable A B := rank_controllabilityMatrix_eq_card_iff_isControllable.mp hrank
  have htop : reachableSubmoduleUpTo A B (Fintype.card n) = ⊤ :=
    isControllable_iff_reachableSubmoduleUpTo_card.mp hctrl
  have hmem : x₁ - (A ^ Fintype.card n) *ᵥ x₀ ∈ reachableSubmoduleUpTo A B (Fintype.card n) := by
    rw [htop]
    trivial
  obtain ⟨u, hu⟩ := mem_reachableSubmoduleUpTo_iff_exists_control.mp hmem
  exact ⟨u, by
    rw [controlTrajectory_eq_zero_control_add_zero_init, controlTrajectory_zero_control, hu,
      add_sub_cancel]⟩

end KalmanControllabilityCriteria

/-! ### 2. Multi-step input-output window matrices and recursive rollout identities -/

section PastSignalStack

/-- Stacked `N`-step past signal vector `\bar{s}(t - 1, t - N)` indexing `[s(t - 1); s(t - 2); …;
s(t - N)]` by `(k, i) : Fin N × α ↦ s (t - 1 - k.val) i`. -/
def pastSignalStack {α : Type*} (s : ℕ → α → ℝ) (N t : ℕ) : Fin N × α → ℝ :=
  fun (k, i) ↦ s (t - 1 - k.val) i

/-- Definitional unfolding of `Matrix.pastSignalStack`. -/
theorem pastSignalStack_def {α : Type*} (s : ℕ → α → ℝ) (N t : ℕ) :
    pastSignalStack s N t = fun (k, i) ↦ s (t - 1 - k.val) i := rfl

@[simp, grind =]
lemma pastSignalStack_apply {α : Type*} (s : ℕ → α → ℝ) (N t : ℕ) (q : Fin N × α) :
    pastSignalStack s N t q = s (t - 1 - (q.1 : ℕ)) q.2 := rfl

end PastSignalStack

section WindowMatrices
variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- The `N`-step reachability window matrix `U_N = [B, A B, A² B, …, A^(N - 1) B]` with columns
indexed by `Fin N × m`. -/
def reachabilityWindowMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ) :
    Matrix n (Fin N × m) ℝ :=
  Matrix.of fun i (k, j) ↦ ((A ^ k.val) * B) i j

/-- Definitional unfolding of `Matrix.reachabilityWindowMatrix`. -/
theorem reachabilityWindowMatrix_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ) :
    reachabilityWindowMatrix A B N = Matrix.of fun i (k, j) ↦ ((A ^ k.val) * B) i j := rfl

@[simp, grind =]
lemma reachabilityWindowMatrix_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ)
    (i : n) (q : Fin N × m) :
    reachabilityWindowMatrix A B N i q = (A ^ (q.1 : ℕ) * B) i q.2 := rfl

/-- At horizon `N = Fintype.card n`, the reachability window matrix `U_N` equals the Kalman
controllability matrix `Matrix.controllabilityMatrix A B`. -/
theorem reachabilityWindowMatrix_card_eq_controllabilityMatrix
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    reachabilityWindowMatrix A B (Fintype.card n) = controllabilityMatrix A B := rfl

/-- The `N`-step reversed observability window matrix `W_N = [C A^(N - 1); C A^(N - 2); …; C A; C]`
with rows indexed by `Fin N × p`. -/
def observabilityWindowMatrix (A : Matrix n n ℝ) (C : Matrix p n ℝ) (N : ℕ) :
    Matrix (Fin N × p) n ℝ :=
  Matrix.of fun (k, i) j ↦ (C * (A ^ (N - 1 - k.val))) i j

/-- Definitional unfolding of `Matrix.observabilityWindowMatrix`. -/
theorem observabilityWindowMatrix_def (A : Matrix n n ℝ) (C : Matrix p n ℝ) (N : ℕ) :
    observabilityWindowMatrix A C N =
      Matrix.of fun (k, i) j ↦ (C * (A ^ (N - 1 - k.val))) i j := rfl

@[simp, grind =]
lemma observabilityWindowMatrix_apply (A : Matrix n n ℝ) (C : Matrix p n ℝ) (N : ℕ)
    (q : Fin N × p) (j : n) :
    observabilityWindowMatrix A C N q j = (C * (A ^ (N - 1 - (q.1 : ℕ)))) q.2 j := rfl

/-- Action of `Matrix.observabilityWindowMatrix A C N` on a state vector `x : n → ℝ`. -/
theorem observabilityWindowMatrix_mulVec_apply (A : Matrix n n ℝ) (C : Matrix p n ℝ) (N : ℕ)
    (x : n → ℝ) (q : Fin N × p) :
    (observabilityWindowMatrix A C N *ᵥ x) q = ((C * (A ^ (N - 1 - (q.1 : ℕ)))) *ᵥ x) q.2 := by
  simp [Matrix.mulVec, dotProduct]

/-- At horizon `N = Fintype.card n`, `Matrix.observabilityWindowMatrix A C (Fintype.card n)` is the
row-block reversal of `Matrix.observabilityMatrix A C` along `Fin.revPerm`. -/
theorem observabilityWindowMatrix_card_eq_submatrix_rev
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    observabilityWindowMatrix A C (Fintype.card n) =
      (observabilityMatrix A C).submatrix (Equiv.prodCongrLeft fun _ ↦ Fin.revPerm) id := by
  ext ⟨k, i⟩ j
  simp only [observabilityWindowMatrix_apply, submatrix_apply, id_eq, Equiv.prodCongrLeft_apply,
    observabilityMatrix_apply, Fin.revPerm_apply, Fin.val_rev]
  rw [show Fintype.card n - 1 - (k : ℕ) = Fintype.card n - ((k : ℕ) + 1) by omega]

/-- Strictly upper block-Toeplitz Markov parameter matrix `D_N` whose `(i, j)` block (`i, j :
Fin N`) equals `C A^(j - 1 - i) B` for `i < j` and `0` for `j ≤ i`. -/
def toeplitzMarkovMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (N : ℕ) :
    Matrix (Fin N × p) (Fin N × m) ℝ :=
  Matrix.of fun (i, a) (j, b) ↦
    if i.val < j.val then (C * (A ^ (j.val - 1 - i.val)) * B) a b else 0

/-- Definitional unfolding of `Matrix.toeplitzMarkovMatrix`. -/
theorem toeplitzMarkovMatrix_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (N : ℕ) :
    toeplitzMarkovMatrix A B C N =
      Matrix.of fun (i, a) (j, b) ↦
        if i.val < j.val then (C * (A ^ (j.val - 1 - i.val)) * B) a b else 0 := rfl

@[simp, grind =]
lemma toeplitzMarkovMatrix_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (N : ℕ) (q₁ : Fin N × p) (q₂ : Fin N × m) :
    toeplitzMarkovMatrix A B C N q₁ q₂ =
      if (q₁.1 : ℕ) < (q₂.1 : ℕ) then
        (C * (A ^ ((q₂.1 : ℕ) - 1 - (q₁.1 : ℕ))) * B) q₁.2 q₂.2
      else 0 := rfl

end WindowMatrices

section WindowIdentities
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private lemma reachabilityWindowMatrix_mulVec (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ)
    (v : Fin N × m → ℝ) :
    reachabilityWindowMatrix A B N *ᵥ v =
      ∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ (fun b ↦ v (k, b)) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]

/-- **Recursive `N`-step state window identity**: for all `t ≥ N`,
`x(t) = A^N x(t - N) + U_N \bar{u}(t - 1, t - N)`. -/
theorem controlTrajectory_eq_pow_add_reachabilityWindow
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ)
    {N t : ℕ} (ht : N ≤ t) :
    controlTrajectory A B x₀ u t =
      (A ^ N) *ᵥ controlTrajectory A B x₀ u (t - N) +
        reachabilityWindowMatrix A B N *ᵥ pastSignalStack u N t := by
  conv_lhs => rw [← Nat.sub_add_cancel ht, controlTrajectory_add_time]
  rw [controlTrajectory_eq_pow_add_sum, reachabilityWindowMatrix_mulVec]
  congr 1
  have hsum :
      (∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ (fun b ↦ pastSignalStack u N t (k, b))) =
        ∑ k ∈ Finset.range N, (A ^ k * B) *ᵥ u (t - 1 - k) :=
    Fin.sum_univ_eq_sum_range (fun k ↦ (A ^ k * B) *ᵥ u (t - 1 - k)) N
  rw [hsum, ← Finset.sum_range_reflect (fun k ↦ (A ^ k * B) *ᵥ u (t - 1 - k)) N]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjN : j < N := Finset.mem_range.mp hj
  congr 2
  omega

/-- **Recursive `N`-step output window identity**: for all `t ≥ N`,
`y(t) = C x(t) = C A^N x(t - N) + C U_N \bar{u}(t - 1, t - N)`. -/
theorem mulVec_controlTrajectory_eq_observability_add_reachabilityWindow
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ)
    {N t : ℕ} (ht : N ≤ t) :
    C *ᵥ controlTrajectory A B x₀ u t =
      (C * (A ^ N)) *ᵥ controlTrajectory A B x₀ u (t - N) +
        (C * reachabilityWindowMatrix A B N) *ᵥ pastSignalStack u N t := by
  rw [controlTrajectory_eq_pow_add_reachabilityWindow A B x₀ u ht, mulVec_add, mulVec_mulVec,
    mulVec_mulVec]

/-- **Stacked `N`-step output window identity**: for all `t ≥ N`,
`\bar{y}(t - 1, t - N) = W_N x(t - N) + D_N \bar{u}(t - 1, t - N)`. -/
theorem pastOutputStack_eq_observabilityWindow_add_toeplitz
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ)
    {N t : ℕ} (ht : N ≤ t) :
    pastSignalStack (fun s ↦ C *ᵥ controlTrajectory A B x₀ u s) N t =
      observabilityWindowMatrix A C N *ᵥ controlTrajectory A B x₀ u (t - N) +
        toeplitzMarkovMatrix A B C N *ᵥ pastSignalStack u N t := by
  ext ⟨i, a⟩
  have hiN : (i : ℕ) < N := i.isLt
  have hle : N - 1 - (i : ℕ) ≤ t - 1 - (i : ℕ) := by omega
  have hsub : (t - 1 - (i : ℕ)) - (N - 1 - (i : ℕ)) = t - N := by omega
  simp only [pastSignalStack_apply, Pi.add_apply, observabilityWindowMatrix_mulVec_apply]
  rw [mulVec_controlTrajectory_eq_observability_add_reachabilityWindow A B C x₀ u hle, hsub,
    Pi.add_apply]
  congr 1
  rw [← mulVec_mulVec, reachabilityWindowMatrix_mulVec]
  have hCsum :
      (C *ᵥ ∑ k : Fin (N - 1 - (i : ℕ)),
          (A ^ (k : ℕ) * B) *ᵥ
            (fun b ↦ pastSignalStack u (N - 1 - (i : ℕ)) (t - 1 - (i : ℕ)) (k, b))) =
        ∑ k : Fin (N - 1 - (i : ℕ)),
          ((C * A ^ (k : ℕ) * B) *ᵥ u ((t - 1 - (i : ℕ)) - 1 - (k : ℕ))) := by
    rw [show (C *ᵥ _) = C.mulVecLin _ from rfl, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change C *ᵥ ((A ^ (k : ℕ) * B) *ᵥ u ((t - 1 - (i : ℕ)) - 1 - (k : ℕ))) = _
    rw [mulVec_mulVec, Matrix.mul_assoc]
  rw [hCsum, Finset.sum_apply,
    Fin.sum_univ_eq_sum_range
      (fun l ↦ ((C * A ^ l * B) *ᵥ u ((t - 1 - (i : ℕ)) - 1 - l)) a) (N - 1 - (i : ℕ))]
  have htoep :
      (toeplitzMarkovMatrix A B C N *ᵥ pastSignalStack u N t) (i, a) =
        ∑ j ∈ Finset.range N,
          if (i : ℕ) < j then ((C * A ^ (j - 1 - (i : ℕ)) * B) *ᵥ u (t - 1 - j)) a else 0 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      ← Fin.sum_univ_eq_sum_range
        (fun j ↦
          if (i : ℕ) < j then ((C * A ^ (j - 1 - (i : ℕ)) * B) *ᵥ u (t - 1 - j)) a else 0) N]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [toeplitzMarkovMatrix_apply, pastSignalStack_apply]
    split_ifs with hij
    · rfl
    · simp
  rw [htoep, show Finset.range N = Finset.range (((i : ℕ) + 1) + (N - 1 - (i : ℕ))) by
      congr 1; omega,
    Finset.sum_range_add]
  have hzero :
      (∑ j ∈ Finset.range ((i : ℕ) + 1),
        if (i : ℕ) < j then ((C * A ^ (j - 1 - (i : ℕ)) * B) *ᵥ u (t - 1 - j)) a else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : ¬ (i : ℕ) < j := by
      have := Finset.mem_range.mp hj
      omega
    simp [hjle]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hlt : (i : ℕ) < (i : ℕ) + 1 + l := by omega
  simp only [hlt, ↓reduceIte]
  have h1 : (i : ℕ) + 1 + l - 1 - (i : ℕ) = l := by omega
  have h2 : t - 1 - ((i : ℕ) + 1 + l) = (t - 1 - (i : ℕ)) - 1 - l := by omega
  rw [h1, h2]

end WindowIdentities

/-! ### 3. Rank stabilization and Moore–Penrose pseudoinverse properties of `W_N` -/

section ObservabilityWindowRank
variable {n p : Type*} [Fintype n] [DecidableEq n]

/-- For every horizon `N : ℕ`, the kernel of `Matrix.observabilityWindowMatrix A C N` equals the
`N`-step unobservable submodule `Matrix.unobservableSubmoduleUpTo A C N`. -/
theorem ker_observabilityWindowMatrix_eq_unobservableSubmoduleUpTo
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (N : ℕ) :
    LinearMap.ker (observabilityWindowMatrix A C N).mulVecLin =
      unobservableSubmoduleUpTo A C N := by
  ext x
  rw [LinearMap.mem_ker, mulVecLin_apply, mem_unobservableSubmoduleUpTo_iff]
  constructor
  · intro hx k hk
    ext b
    have hq := congrFun hx (⟨N - 1 - k, by omega⟩, b)
    rw [observabilityWindowMatrix_mulVec_apply] at hq
    simpa [show N - 1 - (N - 1 - k) = k by omega] using hq
  · intro hx
    ext ⟨k, b⟩
    rw [observabilityWindowMatrix_mulVec_apply, hx (N - 1 - (k : ℕ)) (by omega)]
    rfl

/-- **Cayley–Hamilton rank stabilization of `W_N`**: for every horizon `N ≥ Fintype.card n`,
`Matrix.observabilityWindowMatrix A C N` has the same rank as `Matrix.observabilityMatrix A C`. -/
theorem rank_observabilityWindowMatrix_eq_of_card_le
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {N : ℕ} (hN : Fintype.card n ≤ N) :
    (observabilityWindowMatrix A C N).rank = (observabilityMatrix A C).rank := by
  have hker :
      LinearMap.ker (observabilityWindowMatrix A C N).mulVecLin =
        LinearMap.ker (observabilityMatrix A C).mulVecLin := by
    rw [ker_observabilityWindowMatrix_eq_unobservableSubmoduleUpTo,
      unobservableSubmoduleUpTo_eq_of_card_le hN, unobservableSubmodule_eq_ker_observabilityMatrix]
  have hW := (observabilityWindowMatrix A C N).mulVecLin.finrank_range_add_finrank_ker
  have hO := (observabilityMatrix A C).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank] at hW hO
  rw [hker] at hW
  omega

/-- When `(A, C)` is observable and `Fintype.card n ≤ N`, matrix-vector multiplication by
`Matrix.observabilityWindowMatrix A C N` is injective. -/
theorem mulVec_observabilityWindowMatrix_injective
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {N : ℕ}
    (hobs : IsObservable A C) (hN : Fintype.card n ≤ N) :
    Function.Injective (observabilityWindowMatrix A C N).mulVec := by
  rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot,
    ker_observabilityWindowMatrix_eq_unobservableSubmoduleUpTo,
    unobservableSubmoduleUpTo_eq_of_card_le hN]
  exact isObservable_iff.mp hobs

/-- When `(A, C)` is observable and `Fintype.card n ≤ N`, `Matrix.observabilityWindowMatrix A C N`
has full column rank `Fintype.card n`. -/
theorem rank_observabilityWindowMatrix_eq_card
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {N : ℕ}
    (hobs : IsObservable A C) (hN : Fintype.card n ≤ N) :
    (observabilityWindowMatrix A C N).rank = Fintype.card n := by
  rw [rank_observabilityWindowMatrix_eq_of_card_le hN,
    rank_observabilityMatrix_eq_card_iff_isObservable.mpr hobs]

end ObservabilityWindowRank

section ObservabilityWindowPinv
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- When `(A, C)` is observable and `Fintype.card n ≤ N`, the normal matrix `W_Nᵀ * W_N` of
`Matrix.observabilityWindowMatrix A C N` is invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_observabilityWindowMatrix
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {N : ℕ}
    (hobs : IsObservable A C) (hN : Fintype.card n ≤ N) :
    IsUnit ((observabilityWindowMatrix A C N)ᵀ * observabilityWindowMatrix A C N) := by
  rw [← conjTranspose_eq_transpose_of_trivial,
    isUnit_conjTranspose_mul_self_iff_mulVec_injective]
  exact mulVec_observabilityWindowMatrix_injective hobs hN

/-- When `(A, C)` is observable and `Fintype.card n ≤ N`, the normal matrix `W_Nᵀ * W_N` of
`Matrix.observabilityWindowMatrix A C N` is positive definite. -/
theorem posDef_transpose_mul_observabilityWindowMatrix
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {N : ℕ}
    (hobs : IsObservable A C) (hN : Fintype.card n ≤ N) :
    ((observabilityWindowMatrix A C N)ᵀ * observabilityWindowMatrix A C N).PosDef := by
  have hpsd :
      ((observabilityWindowMatrix A C N)ᵀ * observabilityWindowMatrix A C N).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self (observabilityWindowMatrix A C N)
  rw [hpsd.posDef_iff_mulVec_injective, mulVec_injective_iff_isUnit]
  exact isUnit_transpose_mul_observabilityWindowMatrix hobs hN

/-- **Moore–Penrose pseudoinverse formula for `W_N`**: when `(A, C)` is observable and
`Fintype.card n ≤ N`, `W_N⁺ = (W_Nᵀ W_N)⁻¹ W_Nᵀ`. -/
theorem pinv_observabilityWindowMatrix_eq
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {N : ℕ}
    (hobs : IsObservable A C) (hN : Fintype.card n ≤ N) :
    (observabilityWindowMatrix A C N).pinv =
      ((observabilityWindowMatrix A C N)ᵀ * observabilityWindowMatrix A C N)⁻¹ *
        (observabilityWindowMatrix A C N)ᵀ := by
  rw [pinv_eq_of_mulVec_injective (mulVec_observabilityWindowMatrix_injective hobs hN),
    conjTranspose_eq_transpose_of_trivial]

/-- Left-inverse identity `W_N⁺ * W_N = 1` when `(A, C)` is observable and `Fintype.card n ≤ N`. -/
theorem pinv_mul_observabilityWindowMatrix
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {N : ℕ}
    (hobs : IsObservable A C) (hN : Fintype.card n ≤ N) :
    (observabilityWindowMatrix A C N).pinv * observabilityWindowMatrix A C N = 1 := by
  rw [pinv_observabilityWindowMatrix_eq hobs hN, Matrix.mul_assoc]
  exact ((observabilityWindowMatrix A C N)ᵀ * observabilityWindowMatrix A C N).nonsing_inv_mul
    ((isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_observabilityWindowMatrix hobs hN))

/-- **Delayed-state Moore–Penrose reconstruction**: when `(A, C)` is observable,
`Fintype.card n ≤ N`, and `N ≤ t`, the delayed state `x(t - N)` equals
`W_N⁺ (\bar{y}(t - 1, t - N) - D_N \bar{u}(t - 1, t - N))`. -/
theorem delayed_state_eq_pinv_pastOutput_sub [Fintype m]
    {A : Matrix n n ℝ} (B : Matrix n m ℝ) {C : Matrix p n ℝ}
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) {N t : ℕ}
    (hobs : IsObservable A C) (hN : Fintype.card n ≤ N) (ht : N ≤ t) :
    controlTrajectory A B x₀ u (t - N) =
      (observabilityWindowMatrix A C N).pinv *ᵥ
        (pastSignalStack (fun s ↦ C *ᵥ controlTrajectory A B x₀ u s) N t -
          toeplitzMarkovMatrix A B C N *ᵥ pastSignalStack u N t) := by
  rw [pastOutputStack_eq_observabilityWindow_add_toeplitz A B C x₀ u ht, add_sub_cancel_right,
    mulVec_mulVec, pinv_mul_observabilityWindowMatrix hobs hN, one_mulVec]

end ObservabilityWindowPinv

/-! ### 4. Augmented state reconstruction from input-output-reference history -/

section AugmentedStateReconstruction

/-- Stacked input-output-reference history vector
`[\bar{u}(t - 1, t - N); \bar{y}(t - 1, t - N); r(t - N)]` in
`(((Fin N × m) ⊕ (Fin N × p)) ⊕ p) → ℝ`. -/
def ioHistoryVec {m p : Type*} (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) (r : ℕ → p → ℝ) (N t : ℕ) :
    ((Fin N × m) ⊕ (Fin N × p)) ⊕ p → ℝ :=
  Sum.elim (Sum.elim (pastSignalStack u N t) (pastSignalStack y N t)) (r (t - N))

/-- Definitional unfolding of `Matrix.ioHistoryVec`. -/
theorem ioHistoryVec_def {m p : Type*} (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) (r : ℕ → p → ℝ)
    (N t : ℕ) :
    ioHistoryVec u y r N t =
      Sum.elim (Sum.elim (pastSignalStack u N t) (pastSignalStack y N t)) (r (t - N)) := rfl

@[simp, grind =]
lemma ioHistoryVec_inl_inl {m p : Type*} (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) (r : ℕ → p → ℝ)
    (N t : ℕ) (q : Fin N × m) :
    ioHistoryVec u y r N t (Sum.inl (Sum.inl q)) = pastSignalStack u N t q := rfl

@[simp, grind =]
lemma ioHistoryVec_inl_inr {m p : Type*} (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) (r : ℕ → p → ℝ)
    (N t : ℕ) (q : Fin N × p) :
    ioHistoryVec u y r N t (Sum.inl (Sum.inr q)) = pastSignalStack y N t q := rfl

@[simp, grind =]
lemma ioHistoryVec_inr {m p : Type*} (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) (r : ℕ → p → ℝ)
    (N t : ℕ) (i : p) :
    ioHistoryVec u y r N t (Sum.inr i) = r (t - N) i := rfl

section ReconstructionMatrix
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- Augmented input-output state reconstruction block matrix
`M = [[U_N - A^N W_N⁺ D_N, A^N W_N⁺, 0], [0, 0, F^N]]` mapping `Matrix.ioHistoryVec` to the
augmented state `[x(t); r(t)]`. -/
noncomputable def ioStateReconstructionMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (F : Matrix p p ℝ) (N : ℕ) :
    Matrix (n ⊕ p) (((Fin N × m) ⊕ (Fin N × p)) ⊕ p) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromCols
      (reachabilityWindowMatrix A B N -
        (A ^ N) * (observabilityWindowMatrix A C N).pinv * toeplitzMarkovMatrix A B C N)
      ((A ^ N) * (observabilityWindowMatrix A C N).pinv))
    0
    0
    (F ^ N)

/-- Definitional block representation of `Matrix.ioStateReconstructionMatrix`. -/
theorem ioStateReconstructionMatrix_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (F : Matrix p p ℝ) (N : ℕ) :
    ioStateReconstructionMatrix A B C F N =
      Matrix.fromBlocks
        (Matrix.fromCols
          (reachabilityWindowMatrix A B N -
            (A ^ N) * (observabilityWindowMatrix A C N).pinv * toeplitzMarkovMatrix A B C N)
          ((A ^ N) * (observabilityWindowMatrix A C N).pinv))
        0
        0
        (F ^ N) := rfl

@[simp, grind =]
lemma ioStateReconstructionMatrix_inl_inl_inl (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (F : Matrix p p ℝ) (N : ℕ) (i : n) (q : Fin N × m) :
    ioStateReconstructionMatrix A B C F N (Sum.inl i) (Sum.inl (Sum.inl q)) =
      (reachabilityWindowMatrix A B N -
        (A ^ N) * (observabilityWindowMatrix A C N).pinv * toeplitzMarkovMatrix A B C N) i q := rfl

@[simp, grind =]
lemma ioStateReconstructionMatrix_inl_inl_inr (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (F : Matrix p p ℝ) (N : ℕ) (i : n) (q : Fin N × p) :
    ioStateReconstructionMatrix A B C F N (Sum.inl i) (Sum.inl (Sum.inr q)) =
      ((A ^ N) * (observabilityWindowMatrix A C N).pinv) i q := rfl

@[simp, grind =]
lemma ioStateReconstructionMatrix_inl_inr (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (F : Matrix p p ℝ) (N : ℕ) (i : n) (j : p) :
    ioStateReconstructionMatrix A B C F N (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp, grind =]
lemma ioStateReconstructionMatrix_inr_inl (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (F : Matrix p p ℝ) (N : ℕ) (i : p)
    (q : (Fin N × m) ⊕ (Fin N × p)) :
    ioStateReconstructionMatrix A B C F N (Sum.inr i) (Sum.inl q) = 0 := rfl

@[simp, grind =]
lemma ioStateReconstructionMatrix_inr_inr (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (F : Matrix p p ℝ) (N : ℕ) (i j : p) :
    ioStateReconstructionMatrix A B C F N (Sum.inr i) (Sum.inr j) = (F ^ N) i j := rfl

/-- Blockwise action of `Matrix.ioStateReconstructionMatrix A B C F N` on an arbitrary history
vector `Matrix.ioHistoryVec u y r N t`. -/
theorem ioStateReconstructionMatrix_mulVec_ioHistoryVec [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (F : Matrix p p ℝ)
    (u : ℕ → m → ℝ) (y : ℕ → p → ℝ) (r : ℕ → p → ℝ) (N t : ℕ) :
    ioStateReconstructionMatrix A B C F N *ᵥ ioHistoryVec u y r N t =
      Sum.elim
        ((reachabilityWindowMatrix A B N -
            (A ^ N) * (observabilityWindowMatrix A C N).pinv * toeplitzMarkovMatrix A B C N) *ᵥ
            pastSignalStack u N t +
          ((A ^ N) * (observabilityWindowMatrix A C N).pinv) *ᵥ pastSignalStack y N t)
        ((F ^ N) *ᵥ r (t - N)) := by
  rw [ioStateReconstructionMatrix_def, ioHistoryVec_def, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]
  congr 1
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- **Exact augmented state reconstruction from past inputs, outputs, and delayed reference**:
when `(A, C)` is observable, `Fintype.card n ≤ N`, and `N ≤ t`, the augmented state
`X(t) = [x(t); r(t)]` generated by `x(k + 1) = A x(k) + B u(k)` and `r(k + 1) = F r(k)` satisfies
`X(t) = M *ᵥ [\bar{u}(t - 1, t - N); \bar{y}(t - 1, t - N); r(t - N)]`. -/
theorem augState_eq_ioStateReconstructionMatrix_mulVec [Fintype m]
    {A : Matrix n n ℝ} (B : Matrix n m ℝ) {C : Matrix p n ℝ} (F : Matrix p p ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (r₀ : p → ℝ) {N t : ℕ}
    (hobs : IsObservable A C) (hN : Fintype.card n ≤ N) (ht : N ≤ t) :
    Sum.elim (controlTrajectory A B x₀ u t) ((F ^ t) *ᵥ r₀) =
      ioStateReconstructionMatrix A B C F N *ᵥ
        ioHistoryVec u (fun s ↦ C *ᵥ controlTrajectory A B x₀ u s)
          (fun s ↦ (F ^ s) *ᵥ r₀) N t := by
  rw [ioStateReconstructionMatrix_mulVec_ioHistoryVec]
  congr 1
  · set uBar := pastSignalStack u N t
    set yBar := pastSignalStack (fun s ↦ C *ᵥ controlTrajectory A B x₀ u s) N t
    set Wpinv := (observabilityWindowMatrix A C N).pinv
    set D := toeplitzMarkovMatrix A B C N
    have htop :
        (reachabilityWindowMatrix A B N - (A ^ N) * Wpinv * D) *ᵥ uBar +
            ((A ^ N) * Wpinv) *ᵥ yBar =
          (A ^ N) *ᵥ (Wpinv *ᵥ (yBar - D *ᵥ uBar)) +
            reachabilityWindowMatrix A B N *ᵥ uBar := by
      calc
        (reachabilityWindowMatrix A B N - (A ^ N) * Wpinv * D) *ᵥ uBar +
            ((A ^ N) * Wpinv) *ᵥ yBar
          = reachabilityWindowMatrix A B N *ᵥ uBar -
              (((A ^ N) * Wpinv) * D) *ᵥ uBar + ((A ^ N) * Wpinv) *ᵥ yBar := by
            rw [sub_mulVec]
        _ = reachabilityWindowMatrix A B N *ᵥ uBar +
              (((A ^ N) * Wpinv) *ᵥ yBar - ((A ^ N) * Wpinv) *ᵥ (D *ᵥ uBar)) := by
            rw [← mulVec_mulVec]
            abel
        _ = reachabilityWindowMatrix A B N *ᵥ uBar +
              ((A ^ N) * Wpinv) *ᵥ (yBar - D *ᵥ uBar) := by
            rw [← mulVec_sub]
        _ = (A ^ N) *ᵥ (Wpinv *ᵥ (yBar - D *ᵥ uBar)) +
              reachabilityWindowMatrix A B N *ᵥ uBar := by
            rw [← mulVec_mulVec, add_comm]
    rw [htop, ← delayed_state_eq_pinv_pastOutput_sub B x₀ u hobs hN ht,
      ← controlTrajectory_eq_pow_add_reachabilityWindow A B x₀ u ht]
  · rw [mulVec_mulVec, ← pow_add, Nat.add_sub_of_le ht]

end ReconstructionMatrix

end AugmentedStateReconstruction

/-! ### 5. Non-degenerate coupled `Fin 2` partial-observation sanity check -/

section FinTwoSanityCheck

/-- Non-diagonal invertible coupled `2 × 2` state transition matrix
`A = [[1, 1], [0, 1]]` on `Fin 2`. -/
def coupledStateFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then 1 else 0

/-- Definitional entry formula for `Matrix.coupledStateFinTwo`. -/
theorem coupledStateFinTwo_def :
    coupledStateFinTwo = Matrix.of fun (i j : Fin 2) ↦ if i ≤ j then (1 : ℝ) else 0 := rfl

@[simp, grind =]
lemma coupledStateFinTwo_apply (i j : Fin 2) :
    coupledStateFinTwo i j = if i ≤ j then 1 else 0 := rfl

/-- Single-channel input matrix `B = [[0], [1]]` actuating the second cell on `Fin 2`. -/
def secondCellInputFinTwo : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- Definitional entry formula for `Matrix.secondCellInputFinTwo`. -/
theorem secondCellInputFinTwo_def :
    secondCellInputFinTwo = Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 1 then (1 : ℝ) else 0 :=
  rfl

@[simp, grind =]
lemma secondCellInputFinTwo_apply (i : Fin 2) (j : Fin 1) :
    secondCellInputFinTwo i j = if i = 1 then 1 else 0 := rfl

/-- Partial-measurement output matrix `C = [[1, 0]]` observing only the first cell on `Fin 2`. -/
def firstCellOutputFinTwo : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Definitional entry formula for `Matrix.firstCellOutputFinTwo`. -/
theorem firstCellOutputFinTwo_def :
    firstCellOutputFinTwo = Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0 :=
  rfl

@[simp, grind =]
lemma firstCellOutputFinTwo_apply (i : Fin 1) (j : Fin 2) :
    firstCellOutputFinTwo i j = if j = 0 then 1 else 0 := rfl

/-- Entrywise evaluation of `Matrix.observabilityMatrix` on
`(coupledStateFinTwo, firstCellOutputFinTwo)` (`[[1, 0], [1, 1]]`). -/
theorem observabilityMatrix_coupledStateFinTwo_apply
    (q : Fin (Fintype.card (Fin 2)) × Fin 1) (j : Fin 2) :
    observabilityMatrix coupledStateFinTwo firstCellOutputFinTwo q j =
      if (q.1 : ℕ) = 0 then (if j = 0 then 1 else 0) else 1 := by
  rcases q with ⟨k, a⟩
  fin_cases a
  have hk2 : (k : ℕ) < 2 := by simpa using k.isLt
  have hk_cases : (k : ℕ) = 0 ∨ (k : ℕ) = 1 := by omega
  rcases hk_cases with hk0 | hk1
  · fin_cases j <;> simp [hk0]
  · fin_cases j <;> simp [hk1, Matrix.mul_apply, Fin.sum_univ_two]

/-- Entrywise evaluation of `Matrix.controllabilityMatrix` on
`(coupledStateFinTwo, secondCellInputFinTwo)` (`[[0, 1], [1, 1]]`). -/
theorem controllabilityMatrix_coupledStateFinTwo_apply
    (i : Fin 2) (q : Fin (Fintype.card (Fin 2)) × Fin 1) :
    controllabilityMatrix coupledStateFinTwo secondCellInputFinTwo i q =
      if (q.1 : ℕ) = 0 then (if i = 1 then 1 else 0) else 1 := by
  rcases q with ⟨k, b⟩
  fin_cases b
  have hk2 : (k : ℕ) < 2 := by simpa using k.isLt
  have hk_cases : (k : ℕ) = 0 ∨ (k : ℕ) = 1 := by omega
  rcases hk_cases with hk0 | hk1
  · fin_cases i <;> simp [hk0]
  · fin_cases i <;> simp [hk1, Matrix.mul_apply]

/-- On the coupled non-diagonal `2 × 2` system `(coupledStateFinTwo, secondCellInputFinTwo,
firstCellOutputFinTwo)`, single-step output measurement `C` is not injective, yet both Kalman
matrices `observabilityMatrix` (`[[1, 0], [1, 1]]`) and `controllabilityMatrix` (`[[0, 1], [1, 1]]`)
have full rank `2`, and `ioStateReconstructionMatrix` reconstructs the exact augmented state for
every horizon `N ≥ 2`, reference matrix `F`, initial states `(x₀, r₀)`, input `u`, and time
`t ≥ N`. -/
theorem coupledFinTwoReconstruction_check :
    ¬ Function.Injective firstCellOutputFinTwo.mulVec ∧
    IsObservable coupledStateFinTwo firstCellOutputFinTwo ∧
    (observabilityMatrix coupledStateFinTwo firstCellOutputFinTwo).rank = 2 ∧
    IsControllable coupledStateFinTwo secondCellInputFinTwo ∧
    (controllabilityMatrix coupledStateFinTwo secondCellInputFinTwo).rank = 2 ∧
    (∀ (F : Matrix (Fin 1) (Fin 1) ℝ) (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ)
        (r₀ : Fin 1 → ℝ) {N t : ℕ},
      2 ≤ N → N ≤ t →
      Sum.elim (controlTrajectory coupledStateFinTwo secondCellInputFinTwo x₀ u t)
          ((F ^ t) *ᵥ r₀) =
        ioStateReconstructionMatrix coupledStateFinTwo secondCellInputFinTwo
            firstCellOutputFinTwo F N *ᵥ
          ioHistoryVec u
            (fun s ↦
              firstCellOutputFinTwo *ᵥ
                controlTrajectory coupledStateFinTwo secondCellInputFinTwo x₀ u s)
            (fun s ↦ (F ^ s) *ᵥ r₀) N t) := by
  have hnot_inj : ¬ Function.Injective firstCellOutputFinTwo.mulVec := by
    intro hinj
    have h01 : firstCellOutputFinTwo *ᵥ (Pi.single 1 (1 : ℝ)) = firstCellOutputFinTwo *ᵥ 0 := by
      ext i
      fin_cases i
      simp [Matrix.mulVec, dotProduct]
    have heq := congrFun (hinj h01) 1
    simp at heq
  have hobs : IsObservable coupledStateFinTwo firstCellOutputFinTwo := by
    rw [← mulVec_observabilityMatrix_injective_iff_isObservable]
    intro x y hxy
    have h0 := congrFun hxy (⟨0, by simp⟩, 0)
    have h1 := congrFun hxy (⟨1, by simp⟩, 0)
    simp only [observabilityMatrix_mulVec_apply] at h0 h1
    have hx0 : x 0 = y 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hx1 : x 0 + x 1 = y 0 + y 1 := by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    ext j
    fin_cases j
    · exact hx0
    · change x 1 = y 1
      linarith
  have hobs_rank : (observabilityMatrix coupledStateFinTwo firstCellOutputFinTwo).rank = 2 := by
    simpa using
      (rank_observabilityMatrix_eq_card_iff_isObservable (A := coupledStateFinTwo)
        (C := firstCellOutputFinTwo)).mpr hobs
  have hctrl : IsControllable coupledStateFinTwo secondCellInputFinTwo := by
    rw [← mulVec_controllabilityMatrix_surjective_iff_isControllable]
    intro v
    refine ⟨fun q ↦ if (q.1 : ℕ) = 0 then v 1 - v 0 else v 0, ?_⟩
    ext i
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      ← Equiv.sum_comp (finCongr (Fintype.card_fin 2)).symm]
    fin_cases i <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hctrl_rank :
      (controllabilityMatrix coupledStateFinTwo secondCellInputFinTwo).rank = 2 := by
    simpa using
      (rank_controllabilityMatrix_eq_card_iff_isControllable (A := coupledStateFinTwo)
        (B := secondCellInputFinTwo)).mpr hctrl
  refine ⟨hnot_inj, hobs, hobs_rank, hctrl, hctrl_rank, ?_⟩
  intro F x₀ u r₀ N t hN ht
  exact augState_eq_ioStateReconstructionMatrix_mulVec secondCellInputFinTwo F x₀ u r₀ hobs
    (by simpa using hN) ht

end FinTwoSanityCheck

end Papers.arxiv_2310_03599
