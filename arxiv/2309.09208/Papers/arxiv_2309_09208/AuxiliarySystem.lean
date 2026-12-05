module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Dai, Claudio De Persis, Nima
   Monshizadeh, Pietro Tesi, "Data-driven control of nonlinear systems from input-output data",
   arXiv:2309.09208 (v1), https://arxiv.org/abs/2309.09208v1, DOI:
   https://doi.org/10.1109/CDC49753.2023.10384071. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import PaperLib.Optimization.FeedbackLinearization.Brunovsky
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Uniform Observability, Auxiliary Input-Output System, and Equivalence Lemma

This module formalizes Section II and Appendix A of `arXiv:2309.09208v1`:

1. **Nonlinear SISO discrete-time trajectories and rollout maps**:
   windowed signal slices `windowVec` ($s_{[t, t + m - 1]}$), prefix projection `initVec`
   ($v_{[0, N - 2]}$), the iterated state transition map `iteratedTransition` ($F^k$ in
   equation `(3)`), its compatibility with `Dynamics.stateRollout`, and the Brunovsky shift
   recurrence `windowVec_add_one_eq_brunovsky` (equation `(24)`).
2. **Uniform observability and auxiliary system**:
   the $N$-step observability map `observabilityMap` ($\Phi_N$ in equation `(4)`), horizon
   monotonicity `injOn_observabilityMap_of_le`, Assumption 1 (`IsUniformlyObservableOn`),
   the left inverse `observabilityLeftInv` ($\Psi_N$), and the auxiliary mappings
   `auxStateMap` ($\psi$), `auxOutputMap` ($\tilde{h}$), and `auxTransitionMap` ($\tilde{f}$)
   in equation `(5)` on the canonical Brunovsky pair `(Matrix.brunovskyA N, Matrix.brunovskyB N)`,
   together with equilibrium preservation at the origin and topological convergence
   (`IsUniformlyObservableOn.tendsto_observabilityLeftInv_zero`,
   `IsUniformlyObservableOn.tendsto_auxStateMap_zero`).
3. **Input-output equivalence (`\label{lem-equiv}` and Appendix A `\label{app:proof-lemma-1}`)**:
   `auxSystem_equivalence` proving that the auxiliary system `(6)` initialized at
   $w(k_0) = y_{[k_0 - N, k_0 - 1]}$ and driven by $v(k) = u_{[k - N, k - 1]}$ reproduces the
   past output window $w(k) = y_{[k - N, k - 1]}$, output $y_w(k) = y(k)$, and internal state
   $x(k) = \psi(w(k), v(k))$ for all $k \ge k_0$.
4. **Discretized pendulum**:
   `pendulumTransition` and `pendulumOutput` (equation `(7)`), global uniform observability for
   $N = 2$ when $T_s \ne 0$, explicit inverse $\Psi_2$, and closed-form expressions `(8)` for
   $\psi = (\psi_1, \psi_2)$ and $\tilde{h}$.

## Main declarations

- `Papers.arxiv_2309_09208.windowVec`, `Papers.arxiv_2309_09208.initVec`,
  `Papers.arxiv_2309_09208.windowVec_add_one_eq_brunovsky`.
- `Papers.arxiv_2309_09208.iteratedTransition`,
  `Papers.arxiv_2309_09208.iteratedTransition_eq_stateRollout`,
  `Papers.arxiv_2309_09208.IsSystemTrajectory`,
  `Papers.arxiv_2309_09208.IsSystemTrajectory.state_eq_iteratedTransition`.
- `Papers.arxiv_2309_09208.observabilityMap`,
  `Papers.arxiv_2309_09208.injOn_observabilityMap_of_le`,
  `Papers.arxiv_2309_09208.IsUniformlyObservableOn`,
  `Papers.arxiv_2309_09208.observabilityLeftInv`,
  `Papers.arxiv_2309_09208.auxStateMap`,
  `Papers.arxiv_2309_09208.auxOutputMap`,
  `Papers.arxiv_2309_09208.auxTransitionMap`,
  `Papers.arxiv_2309_09208.IsUniformlyObservableOn.tendsto_auxStateMap_zero`.
- `Papers.arxiv_2309_09208.auxSystem_equivalence`.
- `Papers.arxiv_2309_09208.pendulumTransition`,
  `Papers.arxiv_2309_09208.pendulumOutput`,
  `Papers.arxiv_2309_09208.pendulum_observabilityMap_two`,
  `Papers.arxiv_2309_09208.pendulum_observabilityLeftInv_two`,
  `Papers.arxiv_2309_09208.pendulum_auxStateMap_two`,
  `Papers.arxiv_2309_09208.pendulum_auxOutputMap_two`.

## Source correspondence

- `root_31-03-2023.tex` (`arXiv:2309.09208v1`, Section II and
  Appendix A):
  - `\label{nonl}` (lines 133–153): `IsSystemTrajectory`.
  - `\label{F}` (lines 159–167) and `\label{state.k}` (line 1157): `iteratedTransition`,
    `IsSystemTrajectory.state_eq_iteratedTransition`.
  - `\label{asspt-uo-on-set}` and `\label{Phi_N}` (lines 173–206): `observabilityMap`,
    `injOn_observabilityMap_of_le`, `IsUniformlyObservableOn`, `observabilityLeftInv`,
    `observabilityLeftInv_observabilityMap`.
  - `\label{mappings}` (lines 214–229): `auxStateMap`, `auxOutputMap`, `auxTransitionMap`,
    `IsUniformlyObservableOn.auxStateMap_zero`, `IsUniformlyObservableOn.auxOutputMap_zero`,
    `IsUniformlyObservableOn.auxTransitionMap_zero`,
    `IsUniformlyObservableOn.tendsto_observabilityLeftInv_zero`,
    `IsUniformlyObservableOn.tendsto_auxStateMap_zero`.
  - `\label{lem-equiv}`, `\label{nonl-eq}` (lines 239–265) and
    `\label{app:proof-lemma-1}`, `\label{mapping-returning-x}` (lines 1145–1198):
    `windowVec_add_one_eq_brunovsky`, `IsSystemTrajectory.windowVec_output_eq_observabilityMap`,
    `auxSystem_equivalence`.
  - `\label{example}`, `\label{psi}` (lines 270–341):
    `pendulumTransition`, `pendulumOutput`, `pendulum_observabilityMap_two`,
    `pendulum_observabilityLeftInv_two`, `pendulum_auxStateMap_two`,
    `pendulum_auxOutputMap_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_09208

open Filter Matrix PaperLib
open scoped Topology

/-! ### 1. Signal Windows, Iterated Transition Map, and System Trajectories -/

/-- Length-`m` window vector $s_{[t, t + m - 1]} = [s(t), s(t + 1), \dots, s(t + m - 1)]^\top$
extracted from a discrete-time signal `s : ℤ → α` starting at integer time `t`. -/
def windowVec {α : Type*} (s : ℤ → α) (t : ℤ) (m : ℕ) : Fin m → α :=
  fun i ↦ s (t + (i.1 : ℤ))

/-- Definitional unfolding of `windowVec`. -/
theorem windowVec_def {α : Type*} (s : ℤ → α) (t : ℤ) (m : ℕ) :
    windowVec s t m = fun i : Fin m ↦ s (t + (i.1 : ℤ)) := rfl

@[simp, grind =]
lemma windowVec_apply {α : Type*} (s : ℤ → α) (t : ℤ) (m : ℕ) (i : Fin m) :
    windowVec s t m i = s (t + (i.1 : ℤ)) := rfl

/-- Prefix projection extracting the first `N - 1` entries $v_{[0, N - 2]}$ (also written
$\xi_{[1, N - 1]}$ in 1-indexed notation) of a vector `v : Fin N → α`. -/
def initVec {α : Type*} {N : ℕ} (v : Fin N → α) : Fin (N - 1) → α :=
  fun i ↦ v ⟨i.1, by omega⟩

/-- Definitional unfolding of `initVec`. -/
theorem initVec_def {α : Type*} {N : ℕ} (v : Fin N → α) :
    initVec v = fun i : Fin (N - 1) ↦ v ⟨i.1, by omega⟩ := rfl

@[simp, grind =]
lemma initVec_apply {α : Type*} {N : ℕ} (v : Fin N → α) (i : Fin (N - 1)) :
    initVec v i = v ⟨i.1, by omega⟩ := rfl

@[simp]
lemma initVec_zero {N : ℕ} : initVec (0 : Fin N → ℝ) = 0 := rfl

/-- Taking the first `N - 1` entries of `windowVec s t N` yields `windowVec s t (N - 1)`. -/
@[simp]
theorem initVec_windowVec {α : Type*} (s : ℤ → α) (t : ℤ) (N : ℕ) :
    initVec (windowVec s t N) = windowVec s t (N - 1) := rfl

/-- Continuity of `initVec : (Fin N → ℝ) → (Fin (N - 1) → ℝ)`. -/
theorem continuous_initVec (N : ℕ) :
    Continuous (initVec : (Fin N → ℝ) → (Fin (N - 1) → ℝ)) :=
  continuous_pi fun i ↦ continuous_apply (⟨i.1, by omega⟩ : Fin N)

/-- **Brunovsky window-shift identity** (Appendix A, equation `(24)`): advancing the length-$N$
window $s_{[k - N, k - 1]}$ by one time step satisfies
$s_{[k - N + 1, k]} = A_c s_{[k - N, k - 1]} + B_c s(k)$ where `(A_c, B_c)` is the canonical
Brunovsky pair `(Matrix.brunovskyA N, Matrix.brunovskyB N)`. -/
theorem windowVec_add_one_eq_brunovsky {N : ℕ} (s : ℤ → ℝ) (k : ℤ) :
    windowVec s (k - (N : ℤ) + 1) N =
      brunovskyA N *ᵥ windowVec s (k - (N : ℤ)) N + s k • brunovskyB N := by
  ext i
  rw [windowVec_apply, Pi.add_apply, brunovskyA_mulVec, Pi.smul_apply, brunovskyB_apply,
    smul_eq_mul]
  dsimp only
  by_cases hi : i.1 + 1 < N
  · have hne : i.1 + 1 ≠ N := by omega
    rw [dite_eq_left hi, ite_eq_right hne, mul_zero, add_zero, windowVec_apply]
    congr 1
    push_cast
    ring
  · have heq : i.1 + 1 = N := by omega
    rw [dite_eq_right hi, ite_eq_left heq, mul_one, zero_add]
    congr 1
    omega

/-- Iterated state transition map $F^k(x, v_{[0, k - 1]})$ (equation `(3)`), recursively advancing
the state $x \in \mathbb{R}^n$ over $k$ steps under the input sequence $v \in \mathbb{R}^k$:
$F^0(x) = x$ and $F^{k + 1}(x, v_{[0, k]}) = f(F^k(x, v_{[0, k - 1]}), v_k)$. -/
def iteratedTransition {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) :
    (k : ℕ) → (Fin n → ℝ) → (Fin k → ℝ) → (Fin n → ℝ)
  | 0, x, _ => x
  | k + 1, x, v =>
      f (iteratedTransition f k x (fun i : Fin k ↦ v i.castSucc)) (v (Fin.last k))

@[simp, grind =]
lemma iteratedTransition_zero {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x : Fin n → ℝ) (v : Fin 0 → ℝ) :
    iteratedTransition f 0 x v = x := rfl

@[simp, grind =]
lemma iteratedTransition_succ {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (k : ℕ) (x : Fin n → ℝ) (v : Fin (k + 1) → ℝ) :
    iteratedTransition f (k + 1) x v =
      f (iteratedTransition f k x (fun i : Fin k ↦ v i.castSucc)) (v (Fin.last k)) := rfl

/-- One-step evaluation $F^1(x, v_0) = f(x, v_0)$ in equation `(3)`. -/
theorem iteratedTransition_one {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x : Fin n → ℝ) (v : Fin 1 → ℝ) :
    iteratedTransition f 1 x v = f x (v 0) := rfl

/-- Compatibility between `iteratedTransition` and `Dynamics.stateRollout`: rolling out a
sequence `u : ℕ → ℝ` for `k` steps agrees with `iteratedTransition f k x (fun i : Fin k ↦ u i)`. -/
theorem iteratedTransition_eq_stateRollout {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (k : ℕ) (x : Fin n → ℝ) (u : ℕ → ℝ) :
    iteratedTransition f k x (fun i : Fin k ↦ u i.1) =
      Dynamics.stateRollout (fun _ ↦ f) x u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedTransition_succ, Dynamics.stateRollout_succ, ← ih]
    rfl

/-- If $f(0, 0) = 0$, then $F^k(0, 0) = 0$ for every horizon $k \in \mathbb{N}$. -/
@[simp]
theorem iteratedTransition_zero_origin {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    (hf0 : f 0 0 = 0) (k : ℕ) :
    iteratedTransition f k 0 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedTransition_succ]
    have hinit : (fun i : Fin k ↦ (0 : Fin (k + 1) → ℝ) i.castSucc) = 0 := rfl
    rw [hinit, ih]
    exact hf0

/-- Joint continuity of $(x, v) \mapsto F^k(x, v)$ when $f$ is continuous. -/
theorem continuous_iteratedTransition {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    (hf : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2)) (k : ℕ) :
    Continuous (fun p : (Fin n → ℝ) × (Fin k → ℝ) ↦ iteratedTransition f k p.1 p.2) := by
  induction k with
  | zero => exact continuous_fst
  | succ k ih =>
    have hprev : Continuous (fun p : (Fin n → ℝ) × (Fin (k + 1) → ℝ) ↦
        iteratedTransition f k p.1 (fun i : Fin k ↦ p.2 i.castSucc)) :=
      ih.comp (continuous_fst.prodMk (continuous_pi fun i ↦ (continuous_apply i.castSucc).comp
        continuous_snd))
    have hlast : Continuous (fun p : (Fin n → ℝ) × (Fin (k + 1) → ℝ) ↦ p.2 (Fin.last k)) :=
      (continuous_apply (Fin.last k)).comp continuous_snd
    exact hf.comp (hprev.prodMk hlast)

/-- Predicate stating that $(x, u, y)$ is a trajectory of the nonlinear discrete-time system `(1)`
($x(k + 1) = f(x(k), u(k))$, $y(k) = h(x(k))$ for all $k \in \mathbb{Z}$). -/
def IsSystemTrajectory {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (h : (Fin n → ℝ) → ℝ)
    (x : ℤ → (Fin n → ℝ)) (u y : ℤ → ℝ) : Prop :=
  ∀ k : ℤ, x (k + 1) = f (x k) (u k) ∧ y k = h (x k)

/-- Definitional unfolding of `IsSystemTrajectory`. -/
theorem isSystemTrajectory_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (x : ℤ → (Fin n → ℝ)) (u y : ℤ → ℝ) :
    IsSystemTrajectory f h x u y =
      (∀ k : ℤ, x (k + 1) = f (x k) (u k) ∧ y k = h (x k)) := rfl

@[simp, grind =]
lemma isSystemTrajectory_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → ℝ} {x : ℤ → (Fin n → ℝ)} {u y : ℤ → ℝ} :
    IsSystemTrajectory f h x u y ↔
      ∀ k : ℤ, x (k + 1) = f (x k) (u k) ∧ y k = h (x k) := Iff.rfl

/-- Along any trajectory of system `(1)`, advancing `m` steps from integer time `t` satisfies
$x(t + m) = F^m(x(t), u_{[t, t + m - 1]})$. -/
theorem IsSystemTrajectory.state_add_nat {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → ℝ} {x : ℤ → (Fin n → ℝ)} {u y : ℤ → ℝ}
    (htraj : IsSystemTrajectory f h x u y) (t : ℤ) (m : ℕ) :
    x (t + (m : ℤ)) = iteratedTransition f m (x t) (windowVec u t m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := (htraj (t + (m : ℤ))).1
    have hidx : t + ((m + 1 : ℕ) : ℤ) = (t + (m : ℤ)) + 1 := by push_cast; ring
    rw [hidx, hstep, ih, iteratedTransition_succ]
    rfl

/-- State rollout identity $x(k) = F^N(x(k - N), u_{[k - N, k - 1]})$ (Section II.B line 165 and
Appendix A equation `(25)`). -/
theorem IsSystemTrajectory.state_eq_iteratedTransition {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {x : ℤ → (Fin n → ℝ)} {u y : ℤ → ℝ}
    (htraj : IsSystemTrajectory f h x u y) (k : ℤ) (N : ℕ) :
    x k = iteratedTransition f N (x (k - (N : ℤ))) (windowVec u (k - (N : ℤ)) N) := by
  have h := htraj.state_add_nat (k - (N : ℤ)) N
  rwa [sub_add_cancel] at h

/-- Output rollout identity $y(k) = h(F^N(x(k - N), u_{[k - N, k - 1]}))$ (Appendix A line 1163). -/
theorem IsSystemTrajectory.output_eq_comp_iteratedTransition {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {x : ℤ → (Fin n → ℝ)} {u y : ℤ → ℝ}
    (htraj : IsSystemTrajectory f h x u y) (k : ℤ) (N : ℕ) :
    y k = h (iteratedTransition f N (x (k - (N : ℤ))) (windowVec u (k - (N : ℤ)) N)) := by
  rw [(htraj k).2, ← htraj.state_eq_iteratedTransition k N]

/-! ### 2. Observability Map, Uniform Observability (Assumption 1), and Auxiliary System -/

/-- The $N$-step observability mapping $\Phi_N(x, v_{[0, N - 2]})$ defined in equation `(4)`,
whose $i$-th component ($0 \le i < N$) is $h(F^i(x, v_{[0, i - 1]}))$. -/
def observabilityMap {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (h : (Fin n → ℝ) → ℝ)
    (N : ℕ) (x : Fin n → ℝ) (v : Fin (N - 1) → ℝ) : Fin N → ℝ :=
  fun i ↦ h (iteratedTransition f i.1 x (fun j : Fin i.1 ↦ v ⟨j.1, by omega⟩))

/-- Definitional unfolding of `observabilityMap`. -/
theorem observabilityMap_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (N : ℕ) (x : Fin n → ℝ) (v : Fin (N - 1) → ℝ) :
    observabilityMap f h N x v =
      fun i : Fin N ↦ h (iteratedTransition f i.1 x (fun j : Fin i.1 ↦ v ⟨j.1, by omega⟩)) := rfl

@[simp, grind =]
lemma observabilityMap_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (N : ℕ) (x : Fin n → ℝ) (v : Fin (N - 1) → ℝ) (i : Fin N) :
    observabilityMap f h N x v i =
      h (iteratedTransition f i.1 x (fun j : Fin i.1 ↦ v ⟨j.1, by omega⟩)) := rfl

/-- Under $f(0, 0) = 0$ and $h(0) = 0$, the observability mapping vanishes at the origin:
$\Phi_N(0, 0) = 0$. -/
@[simp]
theorem observabilityMap_zero {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → ℝ} (hf0 : f 0 0 = 0) (hh0 : h 0 = 0) (N : ℕ) :
    observabilityMap f h N 0 0 = 0 := by
  ext i
  rw [observabilityMap_apply, Pi.zero_apply]
  have hsub : (fun j : Fin i.1 ↦ (0 : Fin (N - 1) → ℝ) ⟨j.1, by omega⟩) = 0 := rfl
  rw [hsub, iteratedTransition_zero_origin hf0, hh0]

/-- Joint continuity of $(x, v) \mapsto \Phi_N(x, v)$ when $f$ and $h$ are continuous. -/
theorem continuous_observabilityMap {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → ℝ}
    (hf : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2))
    (hh : Continuous h) (N : ℕ) :
    Continuous (fun p : (Fin n → ℝ) × (Fin (N - 1) → ℝ) ↦ observabilityMap f h N p.1 p.2) := by
  refine continuous_pi fun i ↦ hh.comp ?_
  refine (continuous_iteratedTransition hf i.1).comp (continuous_fst.prodMk ?_)
  exact continuous_pi fun j ↦ (continuous_apply (⟨j.1, by omega⟩ : Fin (N - 1))).comp continuous_snd

/-- Along any trajectory of system `(1)`, the past output window $y_{[k - N, k - 1]}$ satisfies
$y_{[k - N, k - 1]} = \Phi_N(x(k - N), u_{[k - N, k - 2]})$ (Appendix A, equation `(26)`). -/
theorem IsSystemTrajectory.windowVec_output_eq_observabilityMap {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {x : ℤ → (Fin n → ℝ)} {u y : ℤ → ℝ}
    (htraj : IsSystemTrajectory f h x u y) (k : ℤ) (N : ℕ) :
    windowVec y (k - (N : ℤ)) N =
      observabilityMap f h N (x (k - (N : ℤ))) (windowVec u (k - (N : ℤ)) (N - 1)) := by
  ext i
  rw [windowVec_apply, observabilityMap_apply, (htraj (k - (N : ℤ) + (i.1 : ℤ))).2,
    htraj.state_add_nat (k - (N : ℤ)) i.1]
  rfl

/-- **Horizon monotonicity of uniform observability** (Section II.B, lines 193–194): if
$\Phi_N(\cdot, v_{[0, N - 2]})$ is injective on $\mathcal{X}$ for the prefix of $v$ and $N \le M$,
then $\Phi_M(\cdot, v)$ is injective on $\mathcal{X}$. -/
theorem injOn_observabilityMap_of_le {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → ℝ} {𝒳 : Set (Fin n → ℝ)} {N M : ℕ} (hNM : N ≤ M)
    {v : Fin (M - 1) → ℝ}
    (hinj : Set.InjOn (fun x ↦ observabilityMap f h N x (fun i ↦ v ⟨i.1, by omega⟩)) 𝒳) :
    Set.InjOn (fun x ↦ observabilityMap f h M x v) 𝒳 := by
  intro x₁ hx₁ x₂ hx₂ hEq
  refine hinj hx₁ hx₂ ?_
  ext i
  exact congrFun hEq ⟨i.1, lt_of_lt_of_le i.2 hNM⟩

/-- **Assumption 1 (Uniform observability on $\mathcal{X}$)**:
$\mathcal{X} \subset \mathbb{R}^n$ and $\mathcal{U} \subset \mathbb{R}$ are compact sets with
$(0, 0) \in \mathcal{X} \times \mathcal{U}$, $N \in \mathbb{Z}_{>0}$, and for every
$v_{[0, N - 2]} \in \mathcal{U}^{N - 1}$ the mapping $x \mapsto \Phi_N(x, v_{[0, N - 2]})$ is
injective on $\mathcal{X}$. -/
def IsUniformlyObservableOn {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (𝒳 : Set (Fin n → ℝ)) (𝒰 : Set ℝ) (N : ℕ) : Prop :=
  IsCompact 𝒳 ∧ IsCompact 𝒰 ∧ (0 : Fin n → ℝ) ∈ 𝒳 ∧ (0 : ℝ) ∈ 𝒰 ∧ 0 < N ∧
    ∀ v : Fin (N - 1) → ℝ, (∀ i, v i ∈ 𝒰) →
      Set.InjOn (fun x ↦ observabilityMap f h N x v) 𝒳

/-- Definitional unfolding of `IsUniformlyObservableOn`. -/
theorem isUniformlyObservableOn_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (𝒳 : Set (Fin n → ℝ)) (𝒰 : Set ℝ) (N : ℕ) :
    IsUniformlyObservableOn f h 𝒳 𝒰 N =
      (IsCompact 𝒳 ∧ IsCompact 𝒰 ∧ (0 : Fin n → ℝ) ∈ 𝒳 ∧ (0 : ℝ) ∈ 𝒰 ∧ 0 < N ∧
        ∀ v : Fin (N - 1) → ℝ, (∀ i, v i ∈ 𝒰) →
          Set.InjOn (fun x ↦ observabilityMap f h N x v) 𝒳) := rfl

@[simp, grind =]
lemma isUniformlyObservableOn_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → ℝ} {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ} {N : ℕ} :
    IsUniformlyObservableOn f h 𝒳 𝒰 N ↔
      IsCompact 𝒳 ∧ IsCompact 𝒰 ∧ (0 : Fin n → ℝ) ∈ 𝒳 ∧ (0 : ℝ) ∈ 𝒰 ∧ 0 < N ∧
        ∀ v : Fin (N - 1) → ℝ, (∀ i, v i ∈ 𝒰) →
          Set.InjOn (fun x ↦ observabilityMap f h N x v) 𝒳 := Iff.rfl

/-- Left inverse $\Psi_N(w, v_{[0, N - 2]})$ of $\Phi_N(\cdot, v_{[0, N - 2]})$ on
$\Phi_N(\mathcal{X}, v_{[0, N - 2]})$ (Section II.B, lines 202–206), returning the unique
$x \in \mathcal{X}$ with $\Phi_N(x, v_{[0, N - 2]}) = w$ when $w \in \Phi_N(\mathcal{X}, v)$
and $0$ outside the image. -/
noncomputable def observabilityLeftInv {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (𝒳 : Set (Fin n → ℝ)) (N : ℕ)
    (w : Fin N → ℝ) (v : Fin (N - 1) → ℝ) : Fin n → ℝ := by
  classical
  exact if hmem : ∃ x ∈ 𝒳, observabilityMap f h N x v = w then hmem.choose else 0

/-- If $\Phi_N(\cdot, v)$ is injective on $\mathcal{X}$, then
$\Psi_N(\Phi_N(x, v), v) = x$ for every $x \in \mathcal{X}$ (Section II.B, line 205). -/
@[simp]
theorem observabilityLeftInv_observabilityMap {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {𝒳 : Set (Fin n → ℝ)} {N : ℕ} {x : Fin n → ℝ} {v : Fin (N - 1) → ℝ}
    (hinj : Set.InjOn (fun z ↦ observabilityMap f h N z v) 𝒳) (hx : x ∈ 𝒳) :
    observabilityLeftInv f h 𝒳 N (observabilityMap f h N x v) v = x := by
  classical
  have hex : ∃ z ∈ 𝒳, observabilityMap f h N z v = observabilityMap f h N x v := ⟨x, hx, rfl⟩
  rw [observabilityLeftInv, dite_eq_left hex]
  exact hinj hex.choose_spec.1 hx hex.choose_spec.2

/-- Under Assumption 1, $\Psi_N(\Phi_N(x, v), v) = x$ for all $x \in \mathcal{X}$ and
$v \in \mathcal{U}^{N - 1}$. -/
theorem IsUniformlyObservableOn.observabilityLeftInv_eq {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ} {N : ℕ}
    (huo : IsUniformlyObservableOn f h 𝒳 𝒰 N) {x : Fin n → ℝ} (hx : x ∈ 𝒳)
    {v : Fin (N - 1) → ℝ} (hv : ∀ i, v i ∈ 𝒰) :
    observabilityLeftInv f h 𝒳 N (observabilityMap f h N x v) v = x :=
  observabilityLeftInv_observabilityMap (huo.2.2.2.2.2 v hv) hx

/-- Under Assumption 1 and $f(0, 0) = 0$, $h(0) = 0$, the left inverse vanishes at the origin:
$\Psi_N(0, 0) = 0$. -/
theorem IsUniformlyObservableOn.observabilityLeftInv_zero {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ} {N : ℕ}
    (huo : IsUniformlyObservableOn f h 𝒳 𝒰 N) (hf0 : f 0 0 = 0) (hh0 : h 0 = 0) :
    observabilityLeftInv f h 𝒳 N 0 0 = 0 := by
  have h0 := huo.observabilityLeftInv_eq huo.2.2.1 (v := 0) (fun _ ↦ huo.2.2.2.1)
  rwa [observabilityMap_zero hf0 hh0] at h0

/-- Auxiliary state reconstruction mapping
$\psi(w, v_{[0, N - 1]}) := F^N(\Psi_N(w, v_{[0, N - 2]}), v_{[0, N - 1]})$ defined in equation
`(5)`. -/
noncomputable def auxStateMap {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (𝒳 : Set (Fin n → ℝ)) (N : ℕ)
    (w v : Fin N → ℝ) : Fin n → ℝ :=
  iteratedTransition f N (observabilityLeftInv f h 𝒳 N w (initVec v)) v

/-- Definitional unfolding of `auxStateMap`. -/
theorem auxStateMap_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (𝒳 : Set (Fin n → ℝ)) (N : ℕ) (w v : Fin N → ℝ) :
    auxStateMap f h 𝒳 N w v =
      iteratedTransition f N (observabilityLeftInv f h 𝒳 N w (initVec v)) v := rfl

/-- Auxiliary output mapping $\tilde{h}(w, v_{[0, N - 1]}) := h(\psi(w, v_{[0, N - 1]}))$ defined
in equation `(5)`. -/
noncomputable def auxOutputMap {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (𝒳 : Set (Fin n → ℝ)) (N : ℕ)
    (w v : Fin N → ℝ) : ℝ :=
  h (auxStateMap f h 𝒳 N w v)

/-- Definitional unfolding of `auxOutputMap`. -/
theorem auxOutputMap_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (𝒳 : Set (Fin n → ℝ)) (N : ℕ) (w v : Fin N → ℝ) :
    auxOutputMap f h 𝒳 N w v = h (auxStateMap f h 𝒳 N w v) := rfl

/-- Auxiliary state transition mapping
$\tilde{f}(w, v_{[0, N - 1]}) := A_c w + B_c \tilde{h}(w, v_{[0, N - 1]})$ defined in equation
`(5)` on the canonical Brunovsky pair `(Matrix.brunovskyA N, Matrix.brunovskyB N)`. -/
noncomputable def auxTransitionMap {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (𝒳 : Set (Fin n → ℝ)) (N : ℕ)
    (w v : Fin N → ℝ) : Fin N → ℝ :=
  brunovskyA N *ᵥ w + auxOutputMap f h 𝒳 N w v • brunovskyB N

/-- Definitional unfolding of `auxTransitionMap`. -/
theorem auxTransitionMap_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (h : (Fin n → ℝ) → ℝ) (𝒳 : Set (Fin n → ℝ)) (N : ℕ) (w v : Fin N → ℝ) :
    auxTransitionMap f h 𝒳 N w v =
      brunovskyA N *ᵥ w + auxOutputMap f h 𝒳 N w v • brunovskyB N := rfl

/-- Under Assumption 1 and the standing equilibrium hypotheses $f(0, 0) = 0$, $h(0) = 0$,
$\psi(0, 0) = 0$ (Section II.C, line 228). -/
theorem IsUniformlyObservableOn.auxStateMap_zero {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ} {N : ℕ}
    (huo : IsUniformlyObservableOn f h 𝒳 𝒰 N) (hf0 : f 0 0 = 0) (hh0 : h 0 = 0) :
    auxStateMap f h 𝒳 N 0 0 = 0 := by
  rw [auxStateMap_def, initVec_zero, huo.observabilityLeftInv_zero hf0 hh0,
    iteratedTransition_zero_origin hf0]

/-- Under Assumption 1 and $f(0, 0) = 0$, $h(0) = 0$, $\tilde{h}(0, 0) = 0$ (Section II.C,
line 228). -/
theorem IsUniformlyObservableOn.auxOutputMap_zero {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ} {N : ℕ}
    (huo : IsUniformlyObservableOn f h 𝒳 𝒰 N) (hf0 : f 0 0 = 0) (hh0 : h 0 = 0) :
    auxOutputMap f h 𝒳 N 0 0 = 0 := by
  rw [auxOutputMap_def, huo.auxStateMap_zero hf0 hh0, hh0]

/-- Under Assumption 1 and $f(0, 0) = 0$, $h(0) = 0$, $\tilde{f}(0, 0) = 0$ (Section II.C,
line 228). -/
theorem IsUniformlyObservableOn.auxTransitionMap_zero {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ} {N : ℕ}
    (huo : IsUniformlyObservableOn f h 𝒳 𝒰 N) (hf0 : f 0 0 = 0) (hh0 : h 0 = 0) :
    auxTransitionMap f h 𝒳 N 0 0 = 0 := by
  rw [auxTransitionMap_def, huo.auxOutputMap_zero hf0 hh0, mulVec_zero, zero_smul, add_zero]

/-- **Topological convergence of $\Psi_N$ to the origin on $\Phi_N(\mathcal{X}, \cdot)$**: under
Assumption 1 and continuity of $f, h$ with $f(0, 0) = 0$, $h(0) = 0$, if
$w_k \in \Phi_N(\mathcal{X}, v_k)$ with $w_k \to 0$ and $v_k \to 0$, then
$\Psi_N(w_k, v_k) \to 0$. -/
theorem IsUniformlyObservableOn.tendsto_observabilityLeftInv_zero {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ} {N : ℕ}
    (huo : IsUniformlyObservableOn f h 𝒳 𝒰 N)
    (hf : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2)) (hh : Continuous h)
    (hf0 : f 0 0 = 0) (hh0 : h 0 = 0)
    {ι : Type*} {l : Filter ι} {w : ι → (Fin N → ℝ)} {v : ι → (Fin (N - 1) → ℝ)}
    (hdom : ∀ᶠ k in l, ∃ x ∈ 𝒳, observabilityMap f h N x (v k) = w k)
    (hw : Tendsto w l (𝓝 0)) (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun k ↦ observabilityLeftInv f h 𝒳 N (w k) (v k)) l (𝓝 0) := by
  classical
  let z : ι → (Fin n → ℝ) := fun k ↦ observabilityLeftInv f h 𝒳 N (w k) (v k)
  have hz_mem : ∀ᶠ k in l, z k ∈ 𝒳 := hdom.mono fun k hk ↦ by
    dsimp [z, observabilityLeftInv]
    rw [dite_eq_left hk]
    exact hk.choose_spec.1
  have hz_obs : (fun k ↦ observabilityMap f h N (z k) (v k)) =ᶠ[l] w := hdom.mono fun k hk ↦ by
    dsimp [z, observabilityLeftInv]
    rw [dite_eq_left hk]
    exact hk.choose_spec.2
  have hw' : Tendsto (fun k ↦ observabilityMap f h N (z k) (v k)) l (𝓝 0) :=
    hw.congr' hz_obs.symm
  refine huo.1.tendsto_nhds_of_unique_mapClusterPt hz_mem fun xstar hxstar hcl ↦ ?_
  have hcl_pair : MapClusterPt (xstar, (0 : Fin (N - 1) → ℝ)) l (fun k ↦ (z k, v k)) := by
    rw [mapClusterPt_iff_frequently]
    intro s hs
    rw [mem_nhds_prod_iff] at hs
    obtain ⟨U, hU, V, hV, hUV⟩ := hs
    exact ((hcl.frequently hU).and_eventually (hv.eventually hV)).mono fun k hk ↦ hUV hk
  have hcl_obs : MapClusterPt (observabilityMap f h N xstar 0) l
      (fun k ↦ observabilityMap f h N (z k) (v k)) :=
    hcl_pair.continuousAt_comp (continuous_observabilityMap hf hh N).continuousAt
  have hcl_zero : ClusterPt (observabilityMap f h N xstar 0) (𝓝 0) :=
    hcl_obs.clusterPt.mono hw'
  have hobs_eq : observabilityMap f h N xstar 0 = 0 := by
    by_contra hne
    exact clusterPt_iff_not_disjoint.mp hcl_zero (disjoint_nhds_nhds.mpr hne)
  exact huo.2.2.2.2.2 0 (fun _ ↦ huo.2.2.2.1) hxstar huo.2.2.1
    (hobs_eq.trans (observabilityMap_zero hf0 hh0 N).symm)

/-- **Topological convergence of $\psi(w_k, v_k)$ to the origin** (Section II.C line 228 and
Section IV line 1058): under Assumption 1 and continuity of $f, h$ with $f(0, 0) = 0$, $h(0) = 0$,
if $w_k \in \Phi_N(\mathcal{X}, (v_k)_{[0, N - 2]})$ with $w_k \to 0$ and $v_k \to 0$, then
$\psi(w_k, v_k) \to 0$. -/
theorem IsUniformlyObservableOn.tendsto_auxStateMap_zero {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ} {N : ℕ}
    (huo : IsUniformlyObservableOn f h 𝒳 𝒰 N)
    (hf : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2)) (hh : Continuous h)
    (hf0 : f 0 0 = 0) (hh0 : h 0 = 0)
    {ι : Type*} {l : Filter ι} {w v : ι → (Fin N → ℝ)}
    (hdom : ∀ᶠ k in l, ∃ x ∈ 𝒳, observabilityMap f h N x (initVec (v k)) = w k)
    (hw : Tendsto w l (𝓝 0)) (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun k ↦ auxStateMap f h 𝒳 N (w k) (v k)) l (𝓝 0) := by
  have hv_init : Tendsto (fun k ↦ initVec (v k)) l (𝓝 0) :=
    ((continuous_initVec N).tendsto 0).comp hv
  have hpsi := huo.tendsto_observabilityLeftInv_zero hf hh hf0 hh0 hdom hw hv_init
  have hcont := (continuous_iteratedTransition hf N).tendsto ((0 : Fin n → ℝ), (0 : Fin N → ℝ))
  rw [iteratedTransition_zero_origin hf0] at hcont
  exact hcont.comp (hpsi.prodMk_nhds hv)

/-! ### 3. Auxiliary System Equivalence (Lemma 1 and Appendix A) -/

/-- **Equivalence between the nonlinear plant `(1)` and the auxiliary system `(6)`**
(`\label{lem-equiv}`, lines 239–261, and Appendix A `\label{app:proof-lemma-1}`, lines 1145–1198):
under Assumption 1, if $x(k - N) \in \mathcal{X}$ and $u_{[k - N, k - 1]} \in \mathcal{U}^N$ for
all $k \ge k_0$, the input to the auxiliary system `(6)` is $v(k) = u_{[k - N, k - 1]}$ for all
$k \ge k_0$, and the auxiliary state is initialized at $w(k_0) = y_{[k_0 - N, k_0 - 1]}$, then for
all $k \ge k_0$:
$w(k) = y_{[k - N, k - 1]}$, $y_w(k) = y(k)$, and $x(k) = \psi(w(k), v(k))$. -/
theorem auxSystem_equivalence {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ} {N : ℕ}
    (huo : IsUniformlyObservableOn f h 𝒳 𝒰 N)
    {x : ℤ → (Fin n → ℝ)} {u y : ℤ → ℝ}
    (htraj : IsSystemTrajectory f h x u y)
    {k₀ : ℤ}
    (hx_mem : ∀ k ≥ k₀, x (k - (N : ℤ)) ∈ 𝒳)
    (hu_mem : ∀ k ≥ k₀, ∀ i : Fin N, windowVec u (k - (N : ℤ)) N i ∈ 𝒰)
    {w v : ℤ → (Fin N → ℝ)} {y_w : ℤ → ℝ}
    (hw_step : ∀ k ≥ k₀, w (k + 1) = auxTransitionMap f h 𝒳 N (w k) (v k))
    (hyw_step : ∀ k ≥ k₀, y_w k = auxOutputMap f h 𝒳 N (w k) (v k))
    (hv_eq : ∀ k ≥ k₀, v k = windowVec u (k - (N : ℤ)) N)
    (hw_init : w k₀ = windowVec y (k₀ - (N : ℤ)) N) :
    ∀ k ≥ k₀,
      w k = windowVec y (k - (N : ℤ)) N ∧
        y_w k = y k ∧
        x k = auxStateMap f h 𝒳 N (w k) (v k) := by
  have hpoint : ∀ k ≥ k₀,
      x k = auxStateMap f h 𝒳 N (windowVec y (k - (N : ℤ)) N) (windowVec u (k - (N : ℤ)) N) ∧
        y k = auxOutputMap f h 𝒳 N (windowVec y (k - (N : ℤ)) N) (windowVec u (k - (N : ℤ)) N) := by
    intro k hk
    have hobs := htraj.windowVec_output_eq_observabilityMap k N
    have hinv : observabilityLeftInv f h 𝒳 N (windowVec y (k - (N : ℤ)) N)
        (initVec (windowVec u (k - (N : ℤ)) N)) = x (k - (N : ℤ)) := by
      rw [hobs, initVec_windowVec]
      exact huo.observabilityLeftInv_eq (hx_mem k hk) fun i ↦
        hu_mem k hk ⟨i.1, by omega⟩
    have hx_eq : x k =
        auxStateMap f h 𝒳 N (windowVec y (k - (N : ℤ)) N) (windowVec u (k - (N : ℤ)) N) := by
      rw [auxStateMap_def, hinv, ← htraj.state_eq_iteratedTransition k N]
    refine ⟨hx_eq, ?_⟩
    rw [auxOutputMap_def, ← hx_eq, (htraj k).2]
  have hw_nat : ∀ m : ℕ, w (k₀ + (m : ℤ)) = windowVec y (k₀ + (m : ℤ) - (N : ℤ)) N := by
    intro m
    induction m with
    | zero => simpa using hw_init
    | succ m ih =>
      have hkm : k₀ ≤ k₀ + (m : ℤ) := by omega
      have hidx : k₀ + ((m + 1 : ℕ) : ℤ) = (k₀ + (m : ℤ)) + 1 := by push_cast; ring
      rw [hidx, hw_step (k₀ + (m : ℤ)) hkm, ih, hv_eq (k₀ + (m : ℤ)) hkm,
        auxTransitionMap_def, ← (hpoint (k₀ + (m : ℤ)) hkm).2,
        ← windowVec_add_one_eq_brunovsky y (k₀ + (m : ℤ))]
      congr 1
      ring
  have hw_eq : ∀ k ≥ k₀, w k = windowVec y (k - (N : ℤ)) N := by
    intro k hk
    have hk_eq : k = k₀ + ((k - k₀).toNat : ℤ) := by omega
    rw [hk_eq]
    exact hw_nat (k - k₀).toNat
  intro k hk
  have hwk := hw_eq k hk
  have hvk := hv_eq k hk
  refine ⟨hwk, ?_, ?_⟩
  · rw [hyw_step k hk, hwk, hvk, ← (hpoint k hk).2]
  · rw [hwk, hvk, ← (hpoint k hk).1]

/-! ### 4. Discretized Nonlinear Pendulum Example -/

/-- State transition map $f(x, u)$ for the discretized nonlinear pendulum in Example 1
(equation `(7)`):
$x_1^+ = x_1 + T_s x_2$,
$x_2^+ = \frac{T_s g}{\ell} \sin x_1 + \left(1 - \frac{T_s \mu}{m \ell^2}\right) x_2
+ \frac{T_s}{m \ell} (\cos x_1) u$. -/
noncomputable def pendulumTransition (Ts g ell mu m : ℝ)
    (x : Fin 2 → ℝ) (u : ℝ) : Fin 2 → ℝ :=
  ![x 0 + Ts * x 1,
    (Ts * g / ell) * Real.sin (x 0) + (1 - Ts * mu / (m * ell ^ 2)) * x 1 +
      (Ts / (m * ell)) * Real.cos (x 0) * u]

/-- Output map $y = h(x) = x_1$ for the discretized nonlinear pendulum in Example 1. -/
def pendulumOutput (x : Fin 2 → ℝ) : ℝ :=
  x 0

@[simp]
lemma pendulumOutput_apply (x : Fin 2 → ℝ) : pendulumOutput x = x 0 := rfl

/-- The discretized pendulum transition vanishes at the origin: $f(0, 0) = 0$. -/
@[simp]
theorem pendulumTransition_zero (Ts g ell mu m : ℝ) :
    pendulumTransition Ts g ell mu m 0 0 = 0 := by
  ext i
  fin_cases i <;> simp [pendulumTransition]

/-- The discretized pendulum output vanishes at the origin: $h(0) = 0$. -/
@[simp]
theorem pendulumOutput_zero : pendulumOutput 0 = 0 := rfl

/-- Explicit 2-step observability mapping $\Phi_2(x, v) = [x_1, x_1 + T_s x_2]^\top$ for the
discretized pendulum (Example 1, line 282). -/
theorem pendulum_observabilityMap_two (Ts g ell mu m : ℝ)
    (x : Fin 2 → ℝ) (v : Fin 1 → ℝ) :
    observabilityMap (pendulumTransition Ts g ell mu m) pendulumOutput 2 x v =
      ![x 0, x 0 + Ts * x 1] := by
  ext i
  fin_cases i <;> rfl

/-- Global inverse formula $\Psi_2(w) = [w_1, (w_2 - w_1) / T_s]^\top$ for the discretized pendulum
observability map when $T_s \ne 0$ (Example 1, line 290). -/
noncomputable def pendulumPsi2 (Ts : ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![w 0, (w 1 - w 0) / Ts]

/-- Left-inverse identity $\Psi_2(\Phi_2(x, v)) = x$ for all $x \in \mathbb{R}^2$ when
$T_s \ne 0$. -/
@[simp]
theorem pendulumPsi2_observabilityMap (Ts g ell mu m : ℝ) (hTs : Ts ≠ 0)
    (x : Fin 2 → ℝ) (v : Fin 1 → ℝ) :
    pendulumPsi2 Ts
        (observabilityMap (pendulumTransition Ts g ell mu m) pendulumOutput 2 x v) = x := by
  rw [pendulum_observabilityMap_two]
  ext i
  fin_cases i
  · rfl
  · dsimp [pendulumPsi2]
    field_simp [hTs]
    ring

/-- Global injectivity of $x \mapsto \Phi_2(x, v)$ on $\mathbb{R}^2$ for the discretized pendulum
when $T_s \ne 0$. -/
theorem pendulum_injective_observabilityMap_two (Ts g ell mu m : ℝ) (hTs : Ts ≠ 0)
    (v : Fin 1 → ℝ) :
    Function.Injective
      (fun x : Fin 2 → ℝ ↦
        observabilityMap (pendulumTransition Ts g ell mu m) pendulumOutput 2 x v) :=
  Function.LeftInverse.injective (pendulumPsi2_observabilityMap Ts g ell mu m hTs · v)

/-- The discretized pendulum satisfies Assumption 1 (`IsUniformlyObservableOn`) with $N = 2$ on
every pair of compact sets $\mathcal{X} \subset \mathbb{R}^2$, $\mathcal{U} \subset \mathbb{R}$
containing the origin whenever $T_s \ne 0$. -/
theorem pendulum_isUniformlyObservableOn_two {Ts g ell mu m : ℝ} (hTs : Ts ≠ 0)
    {𝒳 : Set (Fin 2 → ℝ)} {𝒰 : Set ℝ}
    (h𝒳 : IsCompact 𝒳) (h𝒰 : IsCompact 𝒰) (h0𝒳 : (0 : Fin 2 → ℝ) ∈ 𝒳) (h0𝒰 : (0 : ℝ) ∈ 𝒰) :
    IsUniformlyObservableOn (pendulumTransition Ts g ell mu m) pendulumOutput 𝒳 𝒰 2 :=
  ⟨h𝒳, h𝒰, h0𝒳, h0𝒰, by decide, fun v _ ↦
    (pendulum_injective_observabilityMap_two Ts g ell mu m hTs v).injOn⟩

/-- On $\Phi_2(\mathbb{R}^2, v) = \mathbb{R}^2$, `observabilityLeftInv` for the discretized pendulum
with $\mathcal{X} = \mathbb{R}^2$ agrees everywhere with `pendulumPsi2 Ts` (Example 1, line 290). -/
theorem pendulum_observabilityLeftInv_two (Ts g ell mu m : ℝ) (hTs : Ts ≠ 0)
    (w : Fin 2 → ℝ) (v : Fin 1 → ℝ) :
    observabilityLeftInv (pendulumTransition Ts g ell mu m) pendulumOutput Set.univ 2 w v =
      pendulumPsi2 Ts w := by
  have hw : observabilityMap (pendulumTransition Ts g ell mu m) pendulumOutput 2
      (pendulumPsi2 Ts w) v = w := by
    rw [pendulum_observabilityMap_two]
    ext i
    fin_cases i
    · rfl
    · dsimp [pendulumPsi2]
      rw [mul_div_cancel₀ _ hTs]
      ring
  nth_rw 1 [← hw]
  exact observabilityLeftInv_observabilityMap
    (pendulum_injective_observabilityMap_two Ts g ell mu m hTs v).injOn (Set.mem_univ _)

/-- Closed-form expression for the auxiliary state reconstruction map
$\psi(w, v_0, v_1) = (\psi_1(w, v_0, v_1), \psi_2(w, v_0, v_1))^\top$ in Example 1
(equation `(8)`). -/
theorem pendulum_auxStateMap_two (Ts g ell mu m : ℝ) (hTs : Ts ≠ 0)
    (w v : Fin 2 → ℝ) :
    auxStateMap (pendulumTransition Ts g ell mu m) pendulumOutput Set.univ 2 w v =
      ![w 1 + (Ts ^ 2 * g / ell) * Real.sin (w 0) +
          (1 - Ts * mu / (m * ell ^ 2)) * (w 1 - w 0) +
          (Ts ^ 2 / (m * ell)) * Real.cos (w 0) * v 0,
        (Ts * g / ell) * Real.sin (w 1) +
          (1 - Ts * mu / (m * ell ^ 2)) *
            ((Ts * g / ell) * Real.sin (w 0) +
              (1 - Ts * mu / (m * ell ^ 2)) * ((w 1 - w 0) / Ts) +
              (Ts / (m * ell)) * Real.cos (w 0) * v 0) +
          (Ts / (m * ell)) * Real.cos (w 1) * v 1] := by
  rw [auxStateMap_def, pendulum_observabilityLeftInv_two Ts g ell mu m hTs]
  have hstep1 : (pendulumTransition Ts g ell mu m (pendulumPsi2 Ts w) (v 0)) 0 = w 1 := by
    dsimp [pendulumTransition, pendulumPsi2]
    rw [mul_div_cancel₀ _ hTs]
    ring
  ext i
  fin_cases i
  · change (pendulumTransition Ts g ell mu m (pendulumPsi2 Ts w) (v 0)) 0 +
        Ts * (pendulumTransition Ts g ell mu m (pendulumPsi2 Ts w) (v 0)) 1 = _
    rw [hstep1]
    dsimp [pendulumTransition, pendulumPsi2]
    have hmul : Ts * ((w 1 - w 0) / Ts) = w 1 - w 0 := mul_div_cancel₀ _ hTs
    linear_combination (1 - Ts * mu / (m * ell ^ 2)) * hmul
  · change (Ts * g / ell) *
          Real.sin ((pendulumTransition Ts g ell mu m (pendulumPsi2 Ts w) (v 0)) 0) +
        (1 - Ts * mu / (m * ell ^ 2)) *
          (pendulumTransition Ts g ell mu m (pendulumPsi2 Ts w) (v 0)) 1 +
        (Ts / (m * ell)) *
          Real.cos ((pendulumTransition Ts g ell mu m (pendulumPsi2 Ts w) (v 0)) 0) * v 1 = _
    rw [hstep1]
    dsimp [pendulumTransition, pendulumPsi2]

/-- Closed-form expression for the auxiliary output mapping $\tilde{h}(w, v_0, v_1)$ in Example 1
(lines 315–323), including both algebraic forms given in the paper. -/
theorem pendulum_auxOutputMap_two (Ts g ell mu m : ℝ) (hTs : Ts ≠ 0)
    (w v : Fin 2 → ℝ) :
    auxOutputMap (pendulumTransition Ts g ell mu m) pendulumOutput Set.univ 2 w v =
      (-1 + Ts * mu / (m * ell ^ 2)) * w 0 + (2 - Ts * mu / (m * ell ^ 2)) * w 1 +
        (Ts ^ 2 * g / ell) * Real.sin (w 0) + (Ts ^ 2 / (m * ell)) * Real.cos (w 0) * v 0 := by
  rw [auxOutputMap_def, pendulum_auxStateMap_two Ts g ell mu m hTs]
  dsimp [pendulumOutput]
  ring

end Papers.arxiv_2309_09208
