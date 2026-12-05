module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dianming Hou, Zhonghua Qiao, Lili Ju, "A
   linear doubly stabilized Crank-Nicolson scheme for the Allen-Cahn equation with a general
   mobility", arXiv:2310.19663 (v1), https://arxiv.org/abs/2310.19663. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian2D.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2310_19663.ContinuousModel

import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian2D.Consistency
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Papers.arxiv_2310_19663.ContinuousMBP

/-!
# Non-Uniform Temporal Partitions, Space–Time Truncation Bounds, and Adaptive Stepping

Non-uniform temporal partitions, temporal and fully discrete space–time truncation error bounds,
uniform $C^2$ discrete Laplacian bounds, adaptive time-stepping, and continuous model witnesses for
the linear doubly stabilized Crank–Nicolson scheme for the 2D Allen–Cahn equation:

1. **Non-uniform temporal partitions** (`Papers.arxiv_2310_19663.TimePartition`): nodes
   $0 = t_0 < t_1 < \cdots < t_N = T$, local step sizes $\tau_{n+1} = t_{n+1} - t_n$, midpoints
   $t_{n+1/2}$, maximum step size $\tau$, and uniform partitions.
2. **Temporal truncation bounds**: half-step backward Euler (`backwardEuler_time_trunc_le`),
   full-step Crank–Nicolson (`crankNicolson_time_trunc_le`), and midpoint evaluation
   (`midpoint_eval_time_trunc_le`) bounds via `ThetaMethod`.
3. **Cell-centered grid restrictions and space–time truncation errors**: `restrictToGrid`,
   `exactGrid`, `truncErr1`–`truncErr4`, uniform $\ell^\infty$ and $L^2_h$ truncation estimates
   under `HasSection3Regularity`, uniform $C^2$ discrete Laplacian bounds on exact grid slices,
   and exact PDE consistency identities (`exactGrid_bdf1_identity`, `exactGrid_cn_identity`).
4. **Adaptive time-stepping strategy and non-vacuity witnesses**: `adaptiveTimeStep`,
   `adaptiveTimeStep_bounds`, and `exists_nonvacuous_continuousModel_witness`.

## Source correspondence

- `CN-AC-older-version.tex` (`arXiv:2310.19663v1`):
  - Section 2.2: non-uniform temporal partition $0 = t_0 < t_1 < \cdots < t_N = T$ and step
    sizes $\tau_n = t_n - t_{n-1}$.
  - Section 3.1–3.2, Equations (3.4), (3.11), (3.24)–(3.25), (3.29), and (3.34): truncation
    errors $T_1^n, T_2^n, T_3^n, T_4^n$, uniform discrete Laplacian bounds, and exact PDE residual
    identities.
  - Section 4.2, Equation (4.1): energy-variation adaptive time-stepping strategy.

## Formalization Notes

See `README.md#formalization-notes` (`arXiv:2310.19663v1`): Item 1 documents the additional
mixed space–time regularity ($\partial_t^2 \Delta \phi \in L^\infty$) implicitly used in
Eqs. (3.11) and (3.25).
-/

@[expose] public section

namespace Papers.arxiv_2310_19663

open scoped Topology Interval

/-! ### Non-Uniform Temporal Partitions -/

/-- A non-uniform temporal partition `0 = t₀ < t₁ < ... < t_N = T` of `[0, T]` with `N`
subintervals. -/
@[ext]
structure TimePartition (T : ℝ) (N : ℕ) where
  /-- Strictly increasing temporal grid nodes `0 = t₀ < t₁ < ... < t_N = T`. -/
  nodes : Fin (N + 1) → ℝ
  zero_eq : nodes 0 = 0
  last_eq : nodes ⟨N, Nat.lt_succ_self N⟩ = T
  strictMono : StrictMono nodes

namespace TimePartition

variable {T : ℝ} {N : ℕ}

/-- Local time step size `τ_{n+1} = t_{n+1} - t_n` on subinterval `n`. -/
def step (pt : TimePartition T N) (n : Fin N) : ℝ := pt.nodes n.succ - pt.nodes n.castSucc

/-- Midpoint time `t_{n+1/2} = (t_n + t_{n+1}) / 2` on subinterval `n`. -/
noncomputable def midpoint (pt : TimePartition T N) (n : Fin N) : ℝ :=
  (pt.nodes n.castSucc + pt.nodes n.succ) / 2

/-- Maximum time step size `τ = max_{0 ≤ n < N} τ_{n+1}`, or `0` when `N = 0`. -/
noncomputable def maxStep (pt : TimePartition T N) : ℝ :=
  if h : 0 < N then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ pt.step else 0

lemma step_def (pt : TimePartition T N) (n : Fin N) :
    pt.step n = pt.nodes n.succ - pt.nodes n.castSucc := rfl
lemma midpoint_def (pt : TimePartition T N) (n : Fin N) :
    pt.midpoint n = (pt.nodes n.castSucc + pt.nodes n.succ) / 2 := rfl
@[simp, grind =] lemma maxStep_zero (pt : TimePartition T 0) : pt.maxStep = 0 :=
  dite_eq_right (Nat.not_lt_zero 0)
lemma maxStep_pos_eq (pt : TimePartition T N) (hN : 0 < N) :
    pt.maxStep = Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ pt.step := dite_eq_left hN

/-- Every local time step size `pt.step n` is strictly positive. -/
theorem step_pos (pt : TimePartition T N) (n : Fin N) : 0 < pt.step n :=
  sub_pos.2 (pt.strictMono (Fin.castSucc_lt_succ (i := n)))

/-- Every local time step size is bounded above by `pt.maxStep`. -/
theorem step_le_maxStep (pt : TimePartition T N) (n : Fin N) : pt.step n ≤ pt.maxStep := by
  rw [pt.maxStep_pos_eq n.pos]; exact Finset.le_sup' pt.step (Finset.mem_univ n)

/-- The maximum step size `pt.maxStep` is non-negative. -/
theorem maxStep_nonneg (pt : TimePartition T N) : 0 ≤ pt.maxStep := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact le_trans (pt.step_pos ⟨0, hN⟩).le (pt.step_le_maxStep ⟨0, hN⟩)

/-- Upper bound criterion for `pt.maxStep`. -/
theorem maxStep_le (pt : TimePartition T N) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ n : Fin N, pt.step n ≤ τ) : pt.maxStep ≤ τ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hτ
  · rw [pt.maxStep_pos_eq hN]; exact Finset.sup'_le _ _ fun n _ ↦ h n

/-- Telescoping identity: the sum of all local step sizes equals `T`. -/
theorem sum_steps_eq (pt : TimePartition T N) : ∑ n : Fin N, pt.step n = T := by
  let f : ℕ → ℝ := fun k ↦ if hk : k < N + 1 then pt.nodes ⟨k, hk⟩ else 0
  have hsum : (∑ n : Fin N, pt.step n) = ∑ k ∈ Finset.range N, (f (k + 1) - f k) := by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [step_def, f, dite_eq_left (Nat.succ_lt_succ n.isLt),
      dite_eq_left (Nat.lt_succ_of_lt n.isLt)]; rfl
  rw [hsum, Finset.sum_range_sub]; dsimp only [f]
  rw [dite_eq_left (Nat.lt_succ_self N), dite_eq_left (Nat.zero_lt_succ N)]
  have hz : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := rfl
  rw [pt.last_eq, hz, pt.zero_eq, sub_zero]

/-- All grid nodes are non-negative. -/
theorem nonneg (pt : TimePartition T N) (i : Fin (N + 1)) : 0 ≤ pt.nodes i := by
  rw [← pt.zero_eq]; exact pt.strictMono.monotone (Fin.zero_le i)

/-- All grid nodes are bounded above by `T`. -/
theorem le_terminal (pt : TimePartition T N) (i : Fin (N + 1)) : pt.nodes i ≤ T :=
  (pt.strictMono.monotone (Fin.le_last i)).trans_eq pt.last_eq

/-- Every grid node lies in `[0, T]`. -/
theorem nodes_mem_Icc (pt : TimePartition T N) (i : Fin (N + 1)) :
    pt.nodes i ∈ Set.Icc 0 T := ⟨pt.nonneg i, pt.le_terminal i⟩

/-- When `0 < N`, the terminal time `T` is strictly positive. -/
theorem terminal_pos (pt : TimePartition T N) (hN : 0 < N) : 0 < T :=
  calc (0 : ℝ) = pt.nodes 0 := pt.zero_eq.symm
    _ < pt.nodes ⟨N, Nat.lt_succ_self N⟩ := pt.strictMono (Fin.mk_lt_mk.2 hN)
    _ = T := pt.last_eq

/-- The midpoint `pt.midpoint n` lies strictly inside `(t_n, t_{n+1})`. -/
theorem midpoint_mem_Ioo (pt : TimePartition T N) (n : Fin N) :
    pt.midpoint n ∈ Set.Ioo (pt.nodes n.castSucc) (pt.nodes n.succ) := by
  have hlt := pt.strictMono (Fin.castSucc_lt_succ (i := n))
  rw [midpoint_def]; exact ⟨by linarith, by linarith⟩

/-- The midpoint `pt.midpoint n` lies in `[t_n, t_{n+1}]`. -/
theorem midpoint_mem_Icc (pt : TimePartition T N) (n : Fin N) :
    pt.midpoint n ∈ Set.Icc (pt.nodes n.castSucc) (pt.nodes n.succ) :=
  Set.Ioo_subset_Icc_self (pt.midpoint_mem_Ioo n)

/-- The midpoint `pt.midpoint n` lies strictly inside `(0, T)`. -/
theorem midpoint_mem_Ioo_terminal (pt : TimePartition T N) (n : Fin N) :
    pt.midpoint n ∈ Set.Ioo 0 T :=
  have hm := pt.midpoint_mem_Ioo n
  ⟨lt_of_le_of_lt (pt.nonneg n.castSucc) hm.1, lt_of_lt_of_le hm.2 (pt.le_terminal n.succ)⟩

/-- Relation between `pt.midpoint n` and `NumericalAnalysis.thetaTime`. -/
theorem midpoint_eq_thetaTime (pt : TimePartition T N) (n : Fin N) :
    pt.midpoint n = NumericalAnalysis.thetaTime (pt.nodes n.castSucc) (pt.step n) 0 0 := by
  rw [midpoint_def, step_def, NumericalAnalysis.thetaTime_zero]; ring

/-- Uniform partition of `[0, T]` into `N` equal subintervals of length `T / N`. -/
noncomputable def uniform {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) : TimePartition T N where
  nodes i := (i : ℝ) * (T / N)
  zero_eq := by simp
  last_eq := by have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'; field_simp
  strictMono := fun i j hij ↦
    mul_lt_mul_of_pos_right (Nat.cast_lt.2 hij) (div_pos hT (Nat.cast_pos.2 hN))

@[simp, grind =] lemma uniform_step {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) (n : Fin N) :
    (uniform hT hN).step n = T / N := by
  simp only [step_def, uniform, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring

@[simp, grind =] lemma uniform_maxStep {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) :
    (uniform hT hN).maxStep = T / N := by
  rw [maxStep_pos_eq _ hN]
  exact le_antisymm (Finset.sup'_le _ _ fun n _ ↦ (uniform_step hT hN n).le)
    (by simpa [uniform_step] using Finset.le_sup' (uniform hT hN).step (Finset.mem_univ ⟨0, hN⟩))

end TimePartition

/-! ### Temporal Truncation Bounds via Theta-Method -/

private lemma abs_iteratedDeriv_le_of_iteratedDerivWithin_Icc {T : ℝ} (hT : 0 < T) (k : ℕ)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Set.Icc 0 T)) {M : ℝ}
    (hM : ∀ s ∈ Set.Icc 0 T, |iteratedDerivWithin k f (Set.Icc 0 T) s| ≤ M) :
    ∀ s ∈ Set.Icc 0 T, |iteratedDeriv k f s| ≤ M := by
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (Set.left_mem_Icc.2 hT.le))
  have hIoo_eq : ∀ m ≤ k, ∀ y ∈ Set.Ioo 0 T,
      iteratedDeriv m f y = iteratedDerivWithin m f (Set.Icc 0 T) y := fun m hm y hy ↦
    (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT)
      ((hf.contDiffAt (Icc_mem_nhds hy.1 hy.2)).of_le (Nat.cast_le.2 hm))
      (Set.Ioo_subset_Icc_self hy)).symm
  cases k with
  | zero => intro s hs; simpa using hM s hs
  | succ m =>
    intro s hs
    by_cases hs_oo : s ∈ Set.Ioo 0 T
    · rw [hIoo_eq (m + 1) le_rfl s hs_oo]; exact hM s hs
    · rw [iteratedDeriv_succ]
      by_cases hd : DifferentiableAt ℝ (iteratedDeriv m f) s
      · have hmem_cl : s ∈ closure (Set.Ioo 0 T) := by rw [closure_Ioo hT.ne]; exact hs
        have hne : Filter.NeBot (𝓝[Set.Ioo 0 T] s) := mem_closure_iff_nhdsWithin_neBot.1 hmem_cl
        have ht1 : Filter.Tendsto (iteratedDeriv m f) (𝓝[Set.Ioo 0 T] s)
            (𝓝 (iteratedDeriv m f s)) :=
          hd.continuousAt.continuousWithinAt.mono_left (nhdsWithin_mono s Set.Ioo_subset_Icc_self)
        have ht2 : Filter.Tendsto (iteratedDerivWithin m f (Set.Icc 0 T)) (𝓝[Set.Ioo 0 T] s)
            (𝓝 (iteratedDerivWithin m f (Set.Icc 0 T) s)) :=
          ((hf.continuousOn_iteratedDerivWithin (Nat.cast_le.2 (Nat.le_succ m))
            (uniqueDiffOn_Icc hT)) s hs).mono_left (nhdsWithin_mono s Set.Ioo_subset_Icc_self)
        have hval_s : iteratedDeriv m f s = iteratedDerivWithin m f (Set.Icc 0 T) s :=
          tendsto_nhds_unique ht1 (ht2.congr' (eventually_nhdsWithin_of_forall fun y hy ↦
            (hIoo_eq m (Nat.le_succ m) y hy).symm))
        have hw_oo : HasDerivWithinAt (iteratedDerivWithin m f (Set.Icc 0 T))
            (iteratedDerivWithin (m + 1) f (Set.Icc 0 T) s) (Set.Ioo 0 T) s := by
          rw [iteratedDerivWithin_succ]
          exact (hf.differentiableOn_iteratedDerivWithin (Nat.cast_lt.2 (Nat.lt_succ_self m))
            (uniqueDiffOn_Icc hT) s hs).hasDerivWithinAt.mono Set.Ioo_subset_Icc_self
        have hud_cc : UniqueDiffWithinAt ℝ (closure (Set.Ioo 0 T)) s := by
          rw [closure_Ioo hT.ne]; exact uniqueDiffOn_Icc hT s hs
        have hd' : HasFDerivWithinAt (iteratedDerivWithin m f (Set.Icc 0 T))
            (ContinuousLinearMap.toSpanSingleton ℝ (deriv (iteratedDeriv m f) s))
            (Set.Ioo 0 T) s :=
          hd.hasDerivAt.hasDerivWithinAt.congr
            (fun y hy ↦ (hIoo_eq m (Nat.le_succ m) y hy).symm) hval_s.symm
        have hder_eq :
            deriv (iteratedDeriv m f) s = iteratedDerivWithin (m + 1) f (Set.Icc 0 T) s := by
          simpa using DFunLike.congr_fun (hud_cc.of_closure.eq hd' hw_oo.hasFDerivWithinAt) 1
        rw [hder_eq]; exact hM s hs
      · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact hM_nn

/-- Half-step backward Euler temporal truncation bound on a non-uniform `TimePartition`:
`|(f(t_{n+1/2}) - f(t_n)) / (τ_{n+1} / 2) - ∂_t f(t_{n+1/2})| ≤ (1 / 4) * M₂ * τ_{n+1}`. -/
theorem backwardEuler_time_trunc_le {T : ℝ} {N : ℕ} (pt : TimePartition T N) (n : Fin N)
    {f : ℝ → ℝ} {M₂ : ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 T))
    (hM₂ : ∀ s ∈ Set.Icc 0 T, |iteratedDerivWithin 2 f (Set.Icc 0 T) s| ≤ M₂) :
    |(f (pt.midpoint n) - f (pt.nodes n.castSucc)) / (pt.step n / 2) -
        derivWithin f (Set.Icc 0 T) (pt.midpoint n)| ≤ (1 / 4) * M₂ * pt.step n := by
  have hT : 0 < T := pt.terminal_pos n.pos
  have hmid_eq : pt.nodes n.castSucc + pt.step n / 2 = pt.midpoint n := by
    rw [TimePartition.step_def, TimePartition.midpoint_def]; ring
  have hsub : Set.Icc (pt.nodes n.castSucc) (pt.nodes n.castSucc + pt.step n / 2) ⊆
      Set.Icc 0 T := fun s hs ↦ by
    rw [hmid_eq] at hs
    exact ⟨le_trans (pt.nonneg n.castSucc) hs.1,
      le_trans hs.2 (pt.midpoint_mem_Ioo_terminal n).2.le⟩
  have hM₂_ext := abs_iteratedDeriv_le_of_iteratedDerivWithin_Icc hT 2 hf hM₂
  have hm_oo := pt.midpoint_mem_Ioo_terminal n
  have hd_mid : DifferentiableAt ℝ f (pt.midpoint n) :=
    (hf.contDiffAt (Icc_mem_nhds hm_oo.1 hm_oo.2)).differentiableAt (by norm_num)
  have hbe := NumericalAnalysis.abs_diffQuot_sub_deriv_backwardEuler_le
    (f := f) (t := pt.nodes n.castSucc) (dt := pt.step n / 2) (M₂ := M₂)
    (half_pos (pt.step_pos n)) (hf.mono hsub) (by rwa [hmid_eq]) (fun s hs ↦ hM₂_ext s (hsub hs))
  rw [hmid_eq, ← hd_mid.derivWithin (uniqueDiffOn_Icc hT _ (Set.Ioo_subset_Icc_self hm_oo))] at hbe
  convert hbe using 1; ring

/-- `deriv` variant of `backwardEuler_time_trunc_le` at the interior midpoint `pt.midpoint n`. -/
theorem backwardEuler_time_trunc_deriv_le {T : ℝ} {N : ℕ} (pt : TimePartition T N) (n : Fin N)
    {f : ℝ → ℝ} {M₂ : ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 T))
    (hM₂ : ∀ s ∈ Set.Icc 0 T, |iteratedDerivWithin 2 f (Set.Icc 0 T) s| ≤ M₂) :
    |(f (pt.midpoint n) - f (pt.nodes n.castSucc)) / (pt.step n / 2) -
        deriv f (pt.midpoint n)| ≤ (1 / 4) * M₂ * pt.step n := by
  have hm_oo := pt.midpoint_mem_Ioo_terminal n
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hm_oo.1 hm_oo.2)]
  exact backwardEuler_time_trunc_le pt n hf hM₂

/-- Full-step Crank–Nicolson centered difference-quotient temporal truncation bound on a
non-uniform `TimePartition`:
`|(f(t_{n+1}) - f(t_n)) / τ_{n+1} - ∂_t f(t_{n+1/2})| ≤ (1 / 24) * M₃ * τ_{n+1}^2`. -/
theorem crankNicolson_time_trunc_le {T : ℝ} {N : ℕ} (pt : TimePartition T N) (n : Fin N)
    {f : ℝ → ℝ} {M₃ : ℝ} (hf : ContDiffOn ℝ 3 f (Set.Icc 0 T))
    (hM₃ : ∀ s ∈ Set.Icc 0 T, |iteratedDerivWithin 3 f (Set.Icc 0 T) s| ≤ M₃) :
    |(f (pt.nodes n.succ) - f (pt.nodes n.castSucc)) / pt.step n -
        derivWithin f (Set.Icc 0 T) (pt.midpoint n)| ≤ (1 / 24) * M₃ * pt.step n ^ 2 := by
  have hT : 0 < T := pt.terminal_pos n.pos
  have hsucc_eq : pt.nodes n.castSucc + pt.step n = pt.nodes n.succ := by
    rw [TimePartition.step_def]; ring
  have hmid_eq : pt.nodes n.castSucc + pt.step n / 2 = pt.midpoint n := by
    rw [TimePartition.step_def, TimePartition.midpoint_def]; ring
  have hsub : Set.Icc (pt.nodes n.castSucc) (pt.nodes n.castSucc + pt.step n) ⊆
      Set.Icc 0 T := fun s hs ↦ by
    rw [hsucc_eq] at hs
    exact ⟨le_trans (pt.nonneg n.castSucc) hs.1, le_trans hs.2 (pt.le_terminal n.succ)⟩
  have hM₃_ext := abs_iteratedDeriv_le_of_iteratedDerivWithin_Icc hT 3 hf hM₃
  have hcn := NumericalAnalysis.abs_diffQuot_sub_deriv_crankNicolson_le
    (f := f) (t := pt.nodes n.castSucc) (dt := pt.step n) (M₃ := M₃)
    (pt.step_pos n) (hf.mono hsub) (fun s hs ↦ hM₃_ext s (hsub hs))
  have hm_oo := pt.midpoint_mem_Ioo_terminal n
  have hdw : derivWithin f (Set.Icc 0 T) (pt.midpoint n) = deriv f (pt.midpoint n) :=
    derivWithin_of_mem_nhds (Icc_mem_nhds hm_oo.1 hm_oo.2)
  rwa [hsucc_eq, hmid_eq, ← hdw] at hcn

/-- `deriv` variant of `crankNicolson_time_trunc_le` at the interior midpoint `pt.midpoint n`. -/
theorem crankNicolson_time_trunc_deriv_le {T : ℝ} {N : ℕ} (pt : TimePartition T N) (n : Fin N)
    {f : ℝ → ℝ} {M₃ : ℝ} (hf : ContDiffOn ℝ 3 f (Set.Icc 0 T))
    (hM₃ : ∀ s ∈ Set.Icc 0 T, |iteratedDerivWithin 3 f (Set.Icc 0 T) s| ≤ M₃) :
    |(f (pt.nodes n.succ) - f (pt.nodes n.castSucc)) / pt.step n -
        deriv f (pt.midpoint n)| ≤ (1 / 24) * M₃ * pt.step n ^ 2 := by
  have hm_oo := pt.midpoint_mem_Ioo_terminal n
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hm_oo.1 hm_oo.2)]
  exact crankNicolson_time_trunc_le pt n hf hM₃

/-- Midpoint evaluation truncation bound on a non-uniform `TimePartition`:
`|(f(t_n) + f(t_{n+1})) / 2 - f(t_{n+1/2})| ≤ (1 / 8) * M₂ * τ_{n+1}^2`. -/
theorem midpoint_eval_time_trunc_le {T : ℝ} {N : ℕ} (pt : TimePartition T N) (n : Fin N)
    {f : ℝ → ℝ} {M₂ : ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 T))
    (hM₂ : ∀ s ∈ Set.Icc 0 T, |iteratedDerivWithin 2 f (Set.Icc 0 T) s| ≤ M₂) :
    |(f (pt.nodes n.castSucc) + f (pt.nodes n.succ)) / 2 - f (pt.midpoint n)| ≤
      (1 / 8) * M₂ * pt.step n ^ 2 := by
  have hT : 0 < T := pt.terminal_pos n.pos
  have h0_eq : pt.nodes n.castSucc + ((0 : ℕ) : ℝ) * pt.step n = pt.nodes n.castSucc := by ring
  have h1_eq : pt.nodes n.castSucc + (((0 + 1 : ℕ) : ℝ)) * pt.step n = pt.nodes n.succ := by
    rw [TimePartition.step_def]; ring
  have hsub : Set.Icc (pt.nodes n.castSucc + ((0 : ℕ) : ℝ) * pt.step n)
      (pt.nodes n.castSucc + (((0 + 1 : ℕ) : ℝ)) * pt.step n) ⊆ Set.Icc 0 T := fun s hs ↦ by
    rw [h0_eq, h1_eq] at hs
    exact ⟨le_trans (pt.nonneg n.castSucc) hs.1, le_trans hs.2 (pt.le_terminal n.succ)⟩
  have hM₂_ext := abs_iteratedDeriv_le_of_iteratedDerivWithin_Icc hT 2 hf hM₂
  have hth := NumericalAnalysis.abs_thetaWeight_sub_eval_le
    (f := f) (t₀ := pt.nodes n.castSucc) (dt := pt.step n) (θ := 0) (M₂ := M₂) (n := 0)
    ⟨by norm_num, by norm_num⟩ (pt.step_pos n).le (hf.mono hsub) (fun s hs ↦ hM₂_ext s (hsub hs))
  rw [h0_eq, h1_eq, NumericalAnalysis.thetaWeight_zero, smul_eq_mul,
    ← pt.midpoint_eq_thetaTime n] at hth
  convert hth using 2 <;> ring

/-! ### Cell-Centered Grid Restrictions and Space–Time Truncation Errors -/

/-- Cell-center restriction operator `Π_{C_h}` sampling `u : ℝ × ℝ → ℝ` at cell centers
`(x_i, y_j)`. -/
noncomputable def restrictToGrid (M : ℕ) (h : ℝ) (u : ℝ × ℝ → ℝ) : Fin M × Fin M → ℝ :=
  fun p ↦ u (NumericalAnalysis.neumannCellCoord h p.1, NumericalAnalysis.neumannCellCoord h p.2)

lemma restrictToGrid_def (M : ℕ) (h : ℝ) (u : ℝ × ℝ → ℝ) :
    restrictToGrid M h u = fun p ↦
      u (NumericalAnalysis.neumannCellCoord h p.1, NumericalAnalysis.neumannCellCoord h p.2) :=
  rfl

@[simp, grind =] lemma restrictToGrid_apply (M : ℕ) (h : ℝ) (u : ℝ × ℝ → ℝ)
    (p : Fin M × Fin M) :
    restrictToGrid M h u p =
      u (NumericalAnalysis.neumannCellCoord h p.1, NumericalAnalysis.neumannCellCoord h p.2) :=
  rfl

lemma restrictToGrid_add (M : ℕ) (h : ℝ) (u v : ℝ × ℝ → ℝ) :
    restrictToGrid M h (fun q ↦ u q + v q) = restrictToGrid M h u + restrictToGrid M h v :=
  rfl

lemma restrictToGrid_smul (M : ℕ) (h c : ℝ) (u : ℝ × ℝ → ℝ) :
    restrictToGrid M h (fun q ↦ c * u q) = c • restrictToGrid M h u :=
  rfl

/-- Cell-center restriction `Φ(t) = Π_{C_h} φ(·, ·, t)` of a time-dependent solution `φ` at time
`t`. -/
noncomputable def exactGrid (M : ℕ) (h : ℝ) (φ : ℝ × ℝ × ℝ → ℝ) (t : ℝ) : Fin M × Fin M → ℝ :=
  restrictToGrid M h (fun q ↦ φ (q.1, q.2, t))

lemma exactGrid_def (M : ℕ) (h : ℝ) (φ : ℝ × ℝ × ℝ → ℝ) (t : ℝ) :
    exactGrid M h φ t =
      fun p ↦ φ (NumericalAnalysis.neumannCellCoord h p.1,
        NumericalAnalysis.neumannCellCoord h p.2, t) :=
  rfl

@[simp, grind =] lemma exactGrid_apply (M : ℕ) (h : ℝ) (φ : ℝ × ℝ × ℝ → ℝ) (t : ℝ)
    (p : Fin M × Fin M) :
    exactGrid M h φ t p =
      φ (NumericalAnalysis.neumannCellCoord h p.1,
        NumericalAnalysis.neumannCellCoord h p.2, t) :=
  rfl

/-- Discrete maximum bound `‖Φ(t)‖_∞ ≤ 1` for the exact grid restriction of a phase field
satisfying `|φ(x, y, t)| ≤ 1` on `[0, LΩ]^2`. -/
theorem gridLinftyNorm_exactGrid_le_one {LΩ : ℝ} (hLΩ : 0 < LΩ) {φ : ℝ × ℝ × ℝ → ℝ} {t : ℝ}
    (hbd : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |φ (x, y, t)| ≤ 1) (M : ℕ) :
    NumericalAnalysis.gridLinftyNorm (exactGrid M (LΩ / (M : ℝ)) φ t) ≤ 1 := by
  rw [NumericalAnalysis.gridLinftyNorm_le_iff zero_le_one]
  intro ⟨i, j⟩
  rw [exactGrid_apply]
  exact hbd _ (Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hLΩ i))
    _ (Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hLΩ j))

/-- Half-step backward Euler temporal truncation error `T_1^n` on `Fin M × Fin M`. -/
noncomputable def truncErr1 (LΩ T : ℝ) (M : ℕ) (φ : ℝ × ℝ × ℝ → ℝ)
    {N : ℕ} (pt : TimePartition T N) (n : Fin N) : Fin M × Fin M → ℝ :=
  let h : ℝ := LΩ / (M : ℝ)
  fun p ↦
    let x := NumericalAnalysis.neumannCellCoord h p.1
    let y := NumericalAnalysis.neumannCellCoord h p.2
    derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) (pt.midpoint n) -
      (exactGrid M h φ (pt.midpoint n) p - exactGrid M h φ (pt.nodes n.castSucc) p) /
        (pt.step n / 2)

/-- Spatial Laplacian truncation error `T_2^n` at midpoint `t_{n+1/2}` on `Fin M × Fin M`. -/
noncomputable def truncErr2 (LΩ : ℝ) (M : ℕ) (ε : ℝ) (φ : ℝ × ℝ × ℝ → ℝ)
    {T : ℝ} {N : ℕ} (pt : TimePartition T N) (n : Fin N) : Fin M × Fin M → ℝ :=
  let h : ℝ := LΩ / (M : ℝ)
  fun p ↦
    let x := NumericalAnalysis.neumannCellCoord h p.1
    let y := NumericalAnalysis.neumannCellCoord h p.2
    ε ^ 2 * laplacianWithinφ φ LΩ x y (pt.midpoint n) -
      ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h (exactGrid M h φ (pt.midpoint n)) p

/-- Full-step Crank–Nicolson temporal truncation error `T_3^n` on `Fin M × Fin M`. -/
noncomputable def truncErr3 (LΩ T : ℝ) (M : ℕ) (φ : ℝ × ℝ × ℝ → ℝ)
    {N : ℕ} (pt : TimePartition T N) (n : Fin N) : Fin M × Fin M → ℝ :=
  let h : ℝ := LΩ / (M : ℝ)
  fun p ↦
    let x := NumericalAnalysis.neumannCellCoord h p.1
    let y := NumericalAnalysis.neumannCellCoord h p.2
    derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) (pt.midpoint n) -
      (exactGrid M h φ (pt.nodes n.succ) p - exactGrid M h φ (pt.nodes n.castSucc) p) /
        pt.step n

/-- Crank–Nicolson averaged-Laplacian truncation error `T_4^n` on `Fin M × Fin M`. -/
noncomputable def truncErr4 (LΩ : ℝ) (M : ℕ) (ε : ℝ) (φ : ℝ × ℝ × ℝ → ℝ)
    {T : ℝ} {N : ℕ} (pt : TimePartition T N) (n : Fin N) : Fin M × Fin M → ℝ :=
  let h : ℝ := LΩ / (M : ℝ)
  fun p ↦
    let x := NumericalAnalysis.neumannCellCoord h p.1
    let y := NumericalAnalysis.neumannCellCoord h p.2
    ε ^ 2 * laplacianWithinφ φ LΩ x y (pt.midpoint n) -
      ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h
        ((1 / 2 : ℝ) • (exactGrid M h φ (pt.nodes n.succ) +
          exactGrid M h φ (pt.nodes n.castSucc))) p

private lemma slice_t_contDiffOn {LΩ T : ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hreg : HasSection3Regularity LΩ T φ) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 LΩ) (hy : y ∈ Set.Icc 0 LΩ) :
    ContDiffOn ℝ 3 (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) :=
  hreg.contDiff_three.comp (f := fun s : ℝ ↦ (x, y, s)) (by fun_prop) fun s hs ↦ ⟨hx, hy, hs⟩

/-- Uniform $\ell^\infty$ bound `‖T_1^n‖_∞ ≤ (1 / 4) * Mt2 * τ_{n+1}`. -/
theorem gridLinftyNorm_truncErr1_le {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) {Mt2 : ℝ} (hMt2_nn : 0 ≤ Mt2)
    (hMt2 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt2)
    (M : ℕ) {N : ℕ} (pt : TimePartition T N) (n : Fin N) :
    NumericalAnalysis.gridLinftyNorm (truncErr1 LΩ T M φ pt n) ≤ (1 / 4) * Mt2 * pt.step n := by
  have hbd_nn : 0 ≤ (1 / 4 : ℝ) * Mt2 * pt.step n :=
    mul_nonneg (mul_nonneg (by norm_num) hMt2_nn) (pt.step_pos n).le
  rw [NumericalAnalysis.gridLinftyNorm_le_iff hbd_nn]
  intro ⟨i, j⟩
  set h : ℝ := LΩ / (M : ℝ)
  have hx : NumericalAnalysis.neumannCellCoord h i ∈ Set.Icc 0 LΩ :=
    Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos i)
  have hy : NumericalAnalysis.neumannCellCoord h j ∈ Set.Icc 0 LΩ :=
    Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos j)
  have ht2 : ContDiffOn ℝ 2 (fun s ↦ φ (NumericalAnalysis.neumannCellCoord h i,
      NumericalAnalysis.neumannCellCoord h j, s)) (Set.Icc 0 T) :=
    hφ.contDiff.comp (f := fun s : ℝ ↦ (NumericalAnalysis.neumannCellCoord h i,
      NumericalAnalysis.neumannCellCoord h j, s)) (by fun_prop) fun s hs ↦ ⟨hx, hy, hs⟩
  have hbe := backwardEuler_time_trunc_le pt n ht2 (fun s hs ↦ hMt2 _ hx _ hy s hs)
  dsimp only [truncErr1, exactGrid]; rw [abs_sub_comm]; exact hbe

/-- Uniform $\ell^\infty$ bound `‖T_3^n‖_∞ ≤ (1 / 24) * Mt3 * τ_{n+1}^2`. -/
theorem gridLinftyNorm_truncErr3_le {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) (hreg : HasSection3Regularity LΩ T φ)
    {Mt3 : ℝ} (hMt3_nn : 0 ≤ Mt3)
    (hMt3 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 3 (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt3)
    (M : ℕ) {N : ℕ} (pt : TimePartition T N) (n : Fin N) :
    NumericalAnalysis.gridLinftyNorm (truncErr3 LΩ T M φ pt n) ≤
      (1 / 24) * Mt3 * pt.step n ^ 2 := by
  have hbd_nn : 0 ≤ (1 / 24 : ℝ) * Mt3 * pt.step n ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hMt3_nn) (sq_nonneg _)
  rw [NumericalAnalysis.gridLinftyNorm_le_iff hbd_nn]
  intro ⟨i, j⟩
  set h : ℝ := LΩ / (M : ℝ)
  have hx : NumericalAnalysis.neumannCellCoord h i ∈ Set.Icc 0 LΩ :=
    Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos i)
  have hy : NumericalAnalysis.neumannCellCoord h j ∈ Set.Icc 0 LΩ :=
    Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos j)
  have hcn := crankNicolson_time_trunc_le pt n (slice_t_contDiffOn hreg hx hy)
    (fun s hs ↦ hMt3 _ hx _ hy s hs)
  dsimp only [truncErr3, exactGrid]; rw [abs_sub_comm]; exact hcn

/-- Pointwise spatial Laplacian truncation bound for any time slice `t ∈ [0, T]`. -/
private lemma spatial_laplacian_consistency_at_time {LΩ T ε : ℝ} {mob : ℝ → ℝ}
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsAllenCahnSolution LΩ T ε mob φ)
    (hreg : HasSection3Regularity LΩ T φ)
    (hmbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |φ (x, y, t)| ≤ 1)
    (hmob_diff : ContDiffOn ℝ 1 mob (Set.Icc (-1) 1))
    (hmob_pos : ∀ ρ ∈ Set.Icc (-1) 1, 0 < mob ρ) {Mx4 My4 : ℝ}
    (hMx4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x| ≤ Mx4)
    (hMy4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) y| ≤ My4)
    {M : ℕ} (hM_pos : 0 < M) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i j : Fin M) :
    let h : ℝ := LΩ / (M : ℝ)
    let x := NumericalAnalysis.neumannCellCoord h i
    let y := NumericalAnalysis.neumannCellCoord h j
    |NumericalAnalysis.neumannLaplacian2DApply M h (exactGrid M h φ t) (i, j) -
        laplacianWithinφ φ LΩ x y t| ≤ (max Mx4 My4 / 6) * h ^ 2 := by
  intro h x y
  obtain ⟨hb0, hbL, hbbot, hbtop⟩ :=
    hφ.boundary_third_deriv_eq_zero hreg.contDiff_three hmbp hmob_diff hmob_pos
  have huniq := uniqueDiffOn_Icc hφ.LΩ_pos
  have hx_mem : x ∈ Set.Icc 0 LΩ :=
    Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos i)
  have hy_mem : y ∈ Set.Icc 0 LΩ :=
    Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos j)
  have hcons := NumericalAnalysis.neumannLaplacian2DApply_consistency_within M hM_pos LΩ
    hφ.LΩ_pos (fun q ↦ φ (q.1, q.2, t)) (max Mx4 My4)
    (fun η hη ↦ hφ.neumann_left η hη t ht) (fun η hη ↦ hb0 η hη t ht)
    (fun η hη ↦ hφ.neumann_right η hη t ht) (fun η hη ↦ hbL η hη t ht)
    (fun ξ hξ ↦ hφ.neumann_bottom ξ hξ t ht) (fun ξ hξ ↦ hbbot ξ hξ t ht)
    (fun ξ hξ ↦ hφ.neumann_top ξ hξ t ht) (fun ξ hξ ↦ hbtop ξ hξ t ht)
    (fun η hη ↦ hreg.contDiff_x_four η hη t ht) (fun ξ hξ ↦ hreg.contDiff_y_four ξ hξ t ht)
    (fun ξ hξ η hη ↦ le_trans (hMx4 ξ hξ η hη t ht) (le_max_left Mx4 My4))
    (fun ξ hξ η hη ↦ le_trans (hMy4 ξ hξ η hη t ht) (le_max_right Mx4 My4)) i j
  have hlap_eq :
      iteratedDeriv 2 (fun ξ ↦ φ (ξ, y, t)) x + iteratedDeriv 2 (fun η ↦ φ (x, η, t)) y =
        laplacianWithinφ φ LΩ x y t := by
    have hx_oo := NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos i
    have hy_oo := NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos j
    rw [← iteratedDerivWithin_eq_iteratedDeriv huniq
        (((hreg.contDiff_x_four y hy_mem t ht).contDiffAt (Icc_mem_nhds hx_oo.1 hx_oo.2)).of_le
          (m := 2) (by norm_num)) hx_mem,
      ← iteratedDerivWithin_eq_iteratedDeriv huniq
        (((hreg.contDiff_y_four x hx_mem t ht).contDiffAt (Icc_mem_nhds hy_oo.1 hy_oo.2)).of_le
          (m := 2) (by norm_num)) hy_mem]
    rfl
  change |NumericalAnalysis.neumannLaplacian2DApply M h (exactGrid M h φ t) (i, j) -
      (iteratedDeriv 2 (fun ξ ↦ φ (ξ, y, t)) x + iteratedDeriv 2 (fun η ↦ φ (x, η, t)) y)| ≤
    (max Mx4 My4 / 6) * h ^ 2 at hcons
  rwa [hlap_eq] at hcons

/-- Uniform $\ell^\infty$ bound `‖T_2^n‖_∞ ≤ ε^2 * (max Mx4 My4 / 6) * h^2`. -/
theorem gridLinftyNorm_truncErr2_le {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) (hreg : HasSection3Regularity LΩ T φ)
    (hmbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |φ (x, y, t)| ≤ 1)
    (hmob_diff : ContDiffOn ℝ 1 mob (Set.Icc (-1) 1))
    (hmob_pos : ∀ ρ ∈ Set.Icc (-1) 1, 0 < mob ρ)
    {Mx4 My4 : ℝ} (hMx4_nn : 0 ≤ Mx4)
    (hMx4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x| ≤ Mx4)
    (hMy4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) y| ≤ My4)
    {M : ℕ} (hM_pos : 0 < M) {N : ℕ} (pt : TimePartition T N) (n : Fin N) :
    NumericalAnalysis.gridLinftyNorm (truncErr2 LΩ M ε φ pt n) ≤
      ε ^ 2 * (max Mx4 My4 / 6) * (LΩ / (M : ℝ)) ^ 2 := by
  have hM4_nn : 0 ≤ max Mx4 My4 := le_trans hMx4_nn (le_max_left Mx4 My4)
  have hbd_nn : 0 ≤ ε ^ 2 * (max Mx4 My4 / 6) * (LΩ / (M : ℝ)) ^ 2 := by positivity
  rw [NumericalAnalysis.gridLinftyNorm_le_iff hbd_nn]
  intro ⟨i, j⟩
  have hcons := spatial_laplacian_consistency_at_time hφ hreg hmbp hmob_diff hmob_pos hMx4 hMy4
    hM_pos (Set.Ioo_subset_Icc_self (pt.midpoint_mem_Ioo_terminal n)) i j
  dsimp only [truncErr2]
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_sub_comm]
  calc ε ^ 2 * |NumericalAnalysis.neumannLaplacian2DApply M (LΩ / (M : ℝ))
          (exactGrid M (LΩ / (M : ℝ)) φ (pt.midpoint n)) (i, j) -
          laplacianWithinφ φ LΩ (NumericalAnalysis.neumannCellCoord (LΩ / (M : ℝ)) i)
            (NumericalAnalysis.neumannCellCoord (LΩ / (M : ℝ)) j) (pt.midpoint n)|
      ≤ ε ^ 2 * ((max Mx4 My4 / 6) * (LΩ / (M : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hcons (sq_nonneg ε)
    _ = ε ^ 2 * (max Mx4 My4 / 6) * (LΩ / (M : ℝ)) ^ 2 := by ring

/-- Uniform $\ell^\infty$ bound
`‖T_4^n‖_∞ ≤ ε^2 * ((Mt2Lap / 8) * τ_{n+1}^2 + (max Mx4 My4 / 6) * h^2)`. -/
theorem gridLinftyNorm_truncErr4_le {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) (hreg : HasSection3Regularity LΩ T φ)
    (hmbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |φ (x, y, t)| ≤ 1)
    (hmob_diff : ContDiffOn ℝ 1 mob (Set.Icc (-1) 1))
    (hmob_pos : ∀ ρ ∈ Set.Icc (-1) 1, 0 < mob ρ)
    {Mx4 My4 Mt2Lap : ℝ} (hMx4_nn : 0 ≤ Mx4) (hMt2Lap_nn : 0 ≤ Mt2Lap)
    (hMx4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x| ≤ Mx4)
    (hMy4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) y| ≤ My4)
    (hMt2Lap : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun s ↦ laplacianWithinφ φ LΩ x y s) (Set.Icc 0 T) t| ≤ Mt2Lap)
    {M : ℕ} (hM_pos : 0 < M) {N : ℕ} (pt : TimePartition T N) (n : Fin N) :
    NumericalAnalysis.gridLinftyNorm (truncErr4 LΩ M ε φ pt n) ≤
      ε ^ 2 * ((Mt2Lap / 8) * pt.step n ^ 2 + (max Mx4 My4 / 6) * (LΩ / (M : ℝ)) ^ 2) := by
  have hM4_nn : 0 ≤ max Mx4 My4 := le_trans hMx4_nn (le_max_left Mx4 My4)
  have hbd_nn :
      0 ≤ ε ^ 2 * ((Mt2Lap / 8) * pt.step n ^ 2 + (max Mx4 My4 / 6) * (LΩ / (M : ℝ)) ^ 2) := by
    positivity
  rw [NumericalAnalysis.gridLinftyNorm_le_iff hbd_nn]
  intro ⟨i, j⟩
  set h : ℝ := LΩ / (M : ℝ)
  set x := NumericalAnalysis.neumannCellCoord h i
  set y := NumericalAnalysis.neumannCellCoord h j
  have hx : x ∈ Set.Icc 0 LΩ :=
    Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos i)
  have hy : y ∈ Set.Icc 0 LΩ :=
    Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos j)
  have ht_mid := midpoint_eval_time_trunc_le pt n
    (hreg.contDiff_lap_t x hx y hy) (fun s hs ↦ hMt2Lap x hx y hy s hs)
  have hcons1 := spatial_laplacian_consistency_at_time hφ hreg hmbp hmob_diff hmob_pos hMx4 hMy4
    hM_pos (pt.nodes_mem_Icc n.succ) i j
  have hcons0 := spatial_laplacian_consistency_at_time hφ hreg hmbp hmob_diff hmob_pos hMx4 hMy4
    hM_pos (pt.nodes_mem_Icc n.castSucc) i j
  have hlin : NumericalAnalysis.neumannLaplacian2DApply M h
      ((1 / 2 : ℝ) • (exactGrid M h φ (pt.nodes n.succ) +
        exactGrid M h φ (pt.nodes n.castSucc))) (i, j) =
      (1 / 2 : ℝ) * (NumericalAnalysis.neumannLaplacian2DApply M h
        (exactGrid M h φ (pt.nodes n.succ)) (i, j) +
        NumericalAnalysis.neumannLaplacian2DApply M h
        (exactGrid M h φ (pt.nodes n.castSucc)) (i, j)) := by
    rw [NumericalAnalysis.neumannLaplacian2DApply_smul,
      NumericalAnalysis.neumannLaplacian2DApply_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have hsplit : laplacianWithinφ φ LΩ x y (pt.midpoint n) -
      NumericalAnalysis.neumannLaplacian2DApply M h
        ((1 / 2 : ℝ) • (exactGrid M h φ (pt.nodes n.succ) +
          exactGrid M h φ (pt.nodes n.castSucc))) (i, j) =
      -((laplacianWithinφ φ LΩ x y (pt.nodes n.castSucc) +
          laplacianWithinφ φ LΩ x y (pt.nodes n.succ)) / 2 -
          laplacianWithinφ φ LΩ x y (pt.midpoint n)) -
      (1 / 2 : ℝ) * ((NumericalAnalysis.neumannLaplacian2DApply M h
        (exactGrid M h φ (pt.nodes n.succ)) (i, j) -
          laplacianWithinφ φ LΩ x y (pt.nodes n.succ)) +
        (NumericalAnalysis.neumannLaplacian2DApply M h
          (exactGrid M h φ (pt.nodes n.castSucc)) (i, j) -
          laplacianWithinφ φ LΩ x y (pt.nodes n.castSucc))) := by
    rw [hlin]; ring
  have hinner_bd : |laplacianWithinφ φ LΩ x y (pt.midpoint n) -
      NumericalAnalysis.neumannLaplacian2DApply M h
        ((1 / 2 : ℝ) • (exactGrid M h φ (pt.nodes n.succ) +
          exactGrid M h φ (pt.nodes n.castSucc))) (i, j)| ≤
      (Mt2Lap / 8) * pt.step n ^ 2 + (max Mx4 My4 / 6) * h ^ 2 := by
    let termT := (laplacianWithinφ φ LΩ x y (pt.nodes n.castSucc) +
      laplacianWithinφ φ LΩ x y (pt.nodes n.succ)) / 2 -
      laplacianWithinφ φ LΩ x y (pt.midpoint n)
    let termS1 := NumericalAnalysis.neumannLaplacian2DApply M h
      (exactGrid M h φ (pt.nodes n.succ)) (i, j) - laplacianWithinφ φ LΩ x y (pt.nodes n.succ)
    let termS0 := NumericalAnalysis.neumannLaplacian2DApply M h
      (exactGrid M h φ (pt.nodes n.castSucc)) (i, j) -
      laplacianWithinφ φ LΩ x y (pt.nodes n.castSucc)
    have hsplit' : laplacianWithinφ φ LΩ x y (pt.midpoint n) -
        NumericalAnalysis.neumannLaplacian2DApply M h
          ((1 / 2 : ℝ) • (exactGrid M h φ (pt.nodes n.succ) +
            exactGrid M h φ (pt.nodes n.castSucc))) (i, j) =
        -termT - (1 / 2 : ℝ) * (termS1 + termS0) := hsplit
    have h1 := abs_sub (-termT) ((1 / 2 : ℝ) * (termS1 + termS0))
    rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
    have h2 : (1 / 2 : ℝ) * |termS1 + termS0| ≤ (1 / 2 : ℝ) * (|termS1| + |termS0|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    have hab : |-termT - (1 / 2 : ℝ) * (termS1 + termS0)| ≤
        |termT| + (1 / 2 : ℝ) * (|termS1| + |termS0|) := by linarith
    have ht' : |termT| ≤ (1 / 8) * Mt2Lap * pt.step n ^ 2 := ht_mid
    have hs1' : |termS1| ≤ (max Mx4 My4 / 6) * h ^ 2 := hcons1
    have hs0' : |termS0| ≤ (max Mx4 My4 / 6) * h ^ 2 := hcons0
    rw [hsplit']; linarith
  dsimp only [truncErr4]
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ε)]
  exact mul_le_mul_of_nonneg_left hinner_bd (sq_nonneg ε)

/-- Squared $L^2_h$ bound `‖T_1^n‖_h^2 ≤ (LΩ^2 * Mt2^2 / 16) * τ_{n+1}^2`. -/
theorem cellNormSq_truncErr1_le {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) {Mt2 : ℝ} (hMt2_nn : 0 ≤ Mt2)
    (hMt2 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt2)
    {M : ℕ} (hM_pos : 0 < M) {N : ℕ} (pt : TimePartition T N) (n : Fin N) :
    NumericalAnalysis.cellNormSq M (LΩ / (M : ℝ)) (truncErr1 LΩ T M φ pt n) ≤
      (LΩ ^ 2 * Mt2 ^ 2 / 16) * pt.step n ^ 2 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM_pos.ne'
  have harea : ((M : ℝ) * (LΩ / (M : ℝ))) ^ 2 = LΩ ^ 2 := by field_simp
  have hlinf := gridLinftyNorm_truncErr1_le hφ hMt2_nn hMt2 M pt n
  have hsq : NumericalAnalysis.gridLinftyNorm (truncErr1 LΩ T M φ pt n) ^ 2 ≤
      ((1 / 4) * Mt2 * pt.step n) ^ 2 :=
    pow_le_pow_left₀ (NumericalAnalysis.gridLinftyNorm_nonneg _) hlinf 2
  calc NumericalAnalysis.cellNormSq M (LΩ / (M : ℝ)) (truncErr1 LΩ T M φ pt n)
      ≤ ((M : ℝ) * (LΩ / (M : ℝ))) ^ 2 *
          NumericalAnalysis.gridLinftyNorm (truncErr1 LΩ T M φ pt n) ^ 2 :=
        NumericalAnalysis.cellNormSq_le_area_mul_gridLinftyNorm_sq M (LΩ / (M : ℝ)) _
    _ ≤ LΩ ^ 2 * ((1 / 4) * Mt2 * pt.step n) ^ 2 := by
        rw [harea]; exact mul_le_mul_of_nonneg_left hsq (sq_nonneg LΩ)
    _ = (LΩ ^ 2 * Mt2 ^ 2 / 16) * pt.step n ^ 2 := by ring

/-- Squared $L^2_h$ bound `‖T_2^n‖_h^2 ≤ ε^4 * LΩ^2 * ((max Mx4 My4)^2 / 36) * h^4`. -/
theorem cellNormSq_truncErr2_le {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) (hreg : HasSection3Regularity LΩ T φ)
    (hmbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |φ (x, y, t)| ≤ 1)
    (hmob_diff : ContDiffOn ℝ 1 mob (Set.Icc (-1) 1))
    (hmob_pos : ∀ ρ ∈ Set.Icc (-1) 1, 0 < mob ρ)
    {Mx4 My4 : ℝ} (hMx4_nn : 0 ≤ Mx4)
    (hMx4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x| ≤ Mx4)
    (hMy4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) y| ≤ My4)
    {M : ℕ} (hM_pos : 0 < M) {N : ℕ} (pt : TimePartition T N) (n : Fin N) :
    NumericalAnalysis.cellNormSq M (LΩ / (M : ℝ)) (truncErr2 LΩ M ε φ pt n) ≤
      ε ^ 4 * LΩ ^ 2 * (max Mx4 My4 ^ 2 / 36) * (LΩ / (M : ℝ)) ^ 4 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM_pos.ne'
  have harea : ((M : ℝ) * (LΩ / (M : ℝ))) ^ 2 = LΩ ^ 2 := by field_simp
  have hlinf := gridLinftyNorm_truncErr2_le hφ hreg hmbp hmob_diff hmob_pos hMx4_nn hMx4 hMy4
    hM_pos pt n
  have hsq : NumericalAnalysis.gridLinftyNorm (truncErr2 LΩ M ε φ pt n) ^ 2 ≤
      (ε ^ 2 * (max Mx4 My4 / 6) * (LΩ / (M : ℝ)) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (NumericalAnalysis.gridLinftyNorm_nonneg _) hlinf 2
  calc NumericalAnalysis.cellNormSq M (LΩ / (M : ℝ)) (truncErr2 LΩ M ε φ pt n)
      ≤ ((M : ℝ) * (LΩ / (M : ℝ))) ^ 2 *
          NumericalAnalysis.gridLinftyNorm (truncErr2 LΩ M ε φ pt n) ^ 2 :=
        NumericalAnalysis.cellNormSq_le_area_mul_gridLinftyNorm_sq M (LΩ / (M : ℝ)) _
    _ ≤ LΩ ^ 2 * (ε ^ 2 * (max Mx4 My4 / 6) * (LΩ / (M : ℝ)) ^ 2) ^ 2 := by
        rw [harea]; exact mul_le_mul_of_nonneg_left hsq (sq_nonneg LΩ)
    _ = ε ^ 4 * LΩ ^ 2 * (max Mx4 My4 ^ 2 / 36) * (LΩ / (M : ℝ)) ^ 4 := by ring

/-- Squared $L^2_h$ bound `‖T_3^n‖_h^2 ≤ (LΩ^2 * Mt3^2 / 576) * τ_{n+1}^4`. -/
theorem cellNormSq_truncErr3_le {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) (hreg : HasSection3Regularity LΩ T φ)
    {Mt3 : ℝ} (hMt3_nn : 0 ≤ Mt3)
    (hMt3 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 3 (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt3)
    {M : ℕ} (hM_pos : 0 < M) {N : ℕ} (pt : TimePartition T N) (n : Fin N) :
    NumericalAnalysis.cellNormSq M (LΩ / (M : ℝ)) (truncErr3 LΩ T M φ pt n) ≤
      (LΩ ^ 2 * Mt3 ^ 2 / 576) * pt.step n ^ 4 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM_pos.ne'
  have harea : ((M : ℝ) * (LΩ / (M : ℝ))) ^ 2 = LΩ ^ 2 := by field_simp
  have hlinf := gridLinftyNorm_truncErr3_le hφ hreg hMt3_nn hMt3 M pt n
  have hsq : NumericalAnalysis.gridLinftyNorm (truncErr3 LΩ T M φ pt n) ^ 2 ≤
      ((1 / 24) * Mt3 * pt.step n ^ 2) ^ 2 :=
    pow_le_pow_left₀ (NumericalAnalysis.gridLinftyNorm_nonneg _) hlinf 2
  calc NumericalAnalysis.cellNormSq M (LΩ / (M : ℝ)) (truncErr3 LΩ T M φ pt n)
      ≤ ((M : ℝ) * (LΩ / (M : ℝ))) ^ 2 *
          NumericalAnalysis.gridLinftyNorm (truncErr3 LΩ T M φ pt n) ^ 2 :=
        NumericalAnalysis.cellNormSq_le_area_mul_gridLinftyNorm_sq M (LΩ / (M : ℝ)) _
    _ ≤ LΩ ^ 2 * ((1 / 24) * Mt3 * pt.step n ^ 2) ^ 2 := by
        rw [harea]; exact mul_le_mul_of_nonneg_left hsq (sq_nonneg LΩ)
    _ = (LΩ ^ 2 * Mt3 ^ 2 / 576) * pt.step n ^ 4 := by ring

/-- Squared $L^2_h$ bound
`‖T_4^n‖_h^2 ≤ ε^4 * LΩ^2 * ((Mt2Lap^2 / 32) * τ_{n+1}^4 + ((max Mx4 My4)^2 / 18) * h^4)`. -/
theorem cellNormSq_truncErr4_le {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) (hreg : HasSection3Regularity LΩ T φ)
    (hmbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |φ (x, y, t)| ≤ 1)
    (hmob_diff : ContDiffOn ℝ 1 mob (Set.Icc (-1) 1))
    (hmob_pos : ∀ ρ ∈ Set.Icc (-1) 1, 0 < mob ρ)
    {Mx4 My4 Mt2Lap : ℝ} (hMx4_nn : 0 ≤ Mx4) (hMt2Lap_nn : 0 ≤ Mt2Lap)
    (hMx4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x| ≤ Mx4)
    (hMy4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) y| ≤ My4)
    (hMt2Lap : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun s ↦ laplacianWithinφ φ LΩ x y s) (Set.Icc 0 T) t| ≤ Mt2Lap)
    {M : ℕ} (hM_pos : 0 < M) {N : ℕ} (pt : TimePartition T N) (n : Fin N) :
    NumericalAnalysis.cellNormSq M (LΩ / (M : ℝ)) (truncErr4 LΩ M ε φ pt n) ≤
      ε ^ 4 * LΩ ^ 2 * ((Mt2Lap ^ 2 / 32) * pt.step n ^ 4 +
        (max Mx4 My4 ^ 2 / 18) * (LΩ / (M : ℝ)) ^ 4) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM_pos.ne'
  have harea : ((M : ℝ) * (LΩ / (M : ℝ))) ^ 2 = LΩ ^ 2 := by field_simp
  have hlinf := gridLinftyNorm_truncErr4_le hφ hreg hmbp hmob_diff hmob_pos hMx4_nn hMt2Lap_nn
    hMx4 hMy4 hMt2Lap hM_pos pt n
  set a : ℝ := (Mt2Lap / 8) * pt.step n ^ 2
  set b : ℝ := (max Mx4 My4 / 6) * (LΩ / (M : ℝ)) ^ 2
  have hsq1 : NumericalAnalysis.gridLinftyNorm (truncErr4 LΩ M ε φ pt n) ^ 2 ≤
      (ε ^ 2 * (a + b)) ^ 2 :=
    pow_le_pow_left₀ (NumericalAnalysis.gridLinftyNorm_nonneg _) hlinf 2
  have hsq2 : (ε ^ 2 * (a + b)) ^ 2 ≤ 2 * ε ^ 4 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (ε ^ 2)]
  calc NumericalAnalysis.cellNormSq M (LΩ / (M : ℝ)) (truncErr4 LΩ M ε φ pt n)
      ≤ ((M : ℝ) * (LΩ / (M : ℝ))) ^ 2 *
          NumericalAnalysis.gridLinftyNorm (truncErr4 LΩ M ε φ pt n) ^ 2 :=
        NumericalAnalysis.cellNormSq_le_area_mul_gridLinftyNorm_sq M (LΩ / (M : ℝ)) _
    _ ≤ LΩ ^ 2 * (2 * ε ^ 4 * (a ^ 2 + b ^ 2)) := by
        rw [harea]; exact mul_le_mul_of_nonneg_left (hsq1.trans hsq2) (sq_nonneg LΩ)
    _ = ε ^ 4 * LΩ ^ 2 * ((Mt2Lap ^ 2 / 32) * pt.step n ^ 4 +
          (max Mx4 My4 ^ 2 / 18) * (LΩ / (M : ℝ)) ^ 4) := by
        dsimp only [a, b]; ring

/-- Uniform $\ell^\infty$ bound `‖Δ_h Φ(t)‖_∞ ≤ 2 * (Mx2 + My2)` on any exact grid slice
`t ∈ [0, T]` of an `IsAllenCahnSolution`. -/
theorem gridLinftyNorm_laplacian_exactGrid_le {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) {Mx2 My2 : ℝ}
    (hMx2 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x| ≤ Mx2)
    (hMy2 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) y| ≤ My2)
    {M : ℕ} (hM_pos : 0 < M) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    NumericalAnalysis.gridLinftyNorm
        (NumericalAnalysis.neumannLaplacian2DApply M (LΩ / (M : ℝ))
          (exactGrid M (LΩ / (M : ℝ)) φ t)) ≤ 2 * (Mx2 + My2) := by
  exact NumericalAnalysis.gridLinftyNorm_neumannLaplacian2DApply_le M hM_pos LΩ hφ.LΩ_pos
    (fun q ↦ φ (q.1, q.2, t)) Mx2 My2
    (fun η hη ↦ hφ.neumann_left η hη t ht)
    (fun η hη ↦ hφ.neumann_right η hη t ht)
    (fun ξ hξ ↦ hφ.neumann_bottom ξ hξ t ht)
    (fun ξ hξ ↦ hφ.neumann_top ξ hξ t ht)
    (fun η hη ↦ hφ.contDiff.comp (f := fun ξ : ℝ ↦ (ξ, η, t)) (by fun_prop)
      fun ξ hξ ↦ ⟨hξ, hη, ht⟩)
    (fun ξ hξ ↦ hφ.contDiff.comp (f := fun η : ℝ ↦ (ξ, η, t)) (by fun_prop)
      fun η hη ↦ ⟨hξ, hη, ht⟩)
    (fun ξ hξ η hη ↦ hMx2 ξ hξ η hη t ht)
    (fun ξ hξ η hη ↦ hMy2 ξ hξ η hη t ht)

/-- Exact PDE consistency identity on the half-step backward Euler stencil at `t_{n+1/2}`:
`(Φ(t_{n+1/2}) - Φ(t_n)) / (τ_{n+1}/2) - ε^2 M(Φ(t_{n+1/2})) Δ_h Φ(t_{n+1/2}) + f(Φ(t_{n+1/2}))`
`= -T_1^n + M(Φ(t_{n+1/2})) T_2^n`. -/
theorem exactGrid_bdf1_identity {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) (M : ℕ) {N : ℕ} (pt : TimePartition T N)
    (n : Fin N) (p : Fin M × Fin M) :
    let h : ℝ := LΩ / (M : ℝ)
    let Φmid := exactGrid M h φ (pt.midpoint n)
    let Φ0 := exactGrid M h φ (pt.nodes n.castSucc)
    (Φmid p - Φ0 p) / (pt.step n / 2) -
        ε ^ 2 * mob (Φmid p) * NumericalAnalysis.neumannLaplacian2DApply M h Φmid p +
        allenCahnReaction mob (Φmid p) =
      -truncErr1 LΩ T M φ pt n p + mob (Φmid p) * truncErr2 LΩ M ε φ pt n p := by
  intro h Φmid Φ0
  have hx : NumericalAnalysis.neumannCellCoord h p.1 ∈ Set.Icc 0 LΩ :=
    Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos p.1)
  have hy : NumericalAnalysis.neumannCellCoord h p.2 ∈ Set.Icc 0 LΩ :=
    Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos p.2)
  have ht : pt.midpoint n ∈ Set.Icc 0 T :=
    Set.Ioo_subset_Icc_self (pt.midpoint_mem_Ioo_terminal n)
  have hpde := hφ.pde _ hx _ hy _ ht
  dsimp only [h, Φmid, Φ0, exactGrid, restrictToGrid, truncErr1, truncErr2] at hpde ⊢
  rw [allenCahnReaction_def, hpde]; ring

/-- Exact PDE consistency identity on the Crank–Nicolson stencil at `t_{n+1/2}`:
`(Φ(t_{n+1}) - Φ(t_n)) / τ_{n+1} - ε^2 M(Φ(t_{n+1/2})) Δ_h ((Φ(t_{n+1}) + Φ(t_n))/2)`
`+ f(Φ(t_{n+1/2})) = -T_3^n + M(Φ(t_{n+1/2})) T_4^n`. -/
theorem exactGrid_cn_identity {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) (M : ℕ) {N : ℕ} (pt : TimePartition T N)
    (n : Fin N) (p : Fin M × Fin M) :
    let h : ℝ := LΩ / (M : ℝ)
    let Φ1 := exactGrid M h φ (pt.nodes n.succ)
    let Φmid := exactGrid M h φ (pt.midpoint n)
    let Φ0 := exactGrid M h φ (pt.nodes n.castSucc)
    (Φ1 p - Φ0 p) / pt.step n -
        ε ^ 2 * mob (Φmid p) *
          NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φ1 + Φ0)) p +
        allenCahnReaction mob (Φmid p) =
      -truncErr3 LΩ T M φ pt n p + mob (Φmid p) * truncErr4 LΩ M ε φ pt n p := by
  intro h Φ1 Φmid Φ0
  have hx : NumericalAnalysis.neumannCellCoord h p.1 ∈ Set.Icc 0 LΩ :=
    Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos p.1)
  have hy : NumericalAnalysis.neumannCellCoord h p.2 ∈ Set.Icc 0 LΩ :=
    Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos p.2)
  have ht : pt.midpoint n ∈ Set.Icc 0 T :=
    Set.Ioo_subset_Icc_self (pt.midpoint_mem_Ioo_terminal n)
  have hpde := hφ.pde _ hx _ hy _ ht
  dsimp only [h, Φ1, Φmid, Φ0, exactGrid, restrictToGrid, truncErr3, truncErr4] at hpde ⊢
  rw [allenCahnReaction_def, hpde]; ring

/-! ### Adaptive Time-Stepping Strategy and Non-Vacuity Witnesses -/

/-- Energy-variation adaptive time-step selection rule:
`τ_{n+1} = max(τ_min, τ_max / √(1 + α * (dE/dt)^2))`. -/
noncomputable def adaptiveTimeStep (tauMin tauMax alpha dEdt : ℝ) : ℝ :=
  max tauMin (tauMax / Real.sqrt (1 + alpha * dEdt ^ 2))

lemma adaptiveTimeStep_def (tauMin tauMax alpha dEdt : ℝ) :
    adaptiveTimeStep tauMin tauMax alpha dEdt =
      max tauMin (tauMax / Real.sqrt (1 + alpha * dEdt ^ 2)) := rfl

/-- Uniform step bounds `τ_min ≤ adaptiveTimeStep τ_min τ_max α (dE/dt) ≤ max τ_min τ_max`
whenever `0 ≤ α` and `0 ≤ τ_max`. -/
theorem adaptiveTimeStep_bounds {tauMin tauMax alpha : ℝ} (halpha : 0 ≤ alpha)
    (htauMax : 0 ≤ tauMax) (dEdt : ℝ) :
    tauMin ≤ adaptiveTimeStep tauMin tauMax alpha dEdt ∧
      adaptiveTimeStep tauMin tauMax alpha dEdt ≤ max tauMin tauMax := by
  rw [adaptiveTimeStep_def]
  refine ⟨le_max_left _ _, max_le_max_left tauMin ?_⟩
  exact div_le_self htauMax (Real.one_le_sqrt.2 (by linarith [mul_nonneg halpha (sq_nonneg dEdt)]))

/-- Non-vacuity witness establishing joint satisfiability of `TimePartition.uniform`, a strictly
non-uniform 3-step `TimePartition` with distinct step sizes `1/6`, `1/3`, and `1/2`, and
non-constant strictly dissipative exact solutions `IsAllenCahnSolution` + `HasSection3Regularity`
for both constant and variable mobilities. -/
theorem exists_nonvacuous_continuousModel_witness :
    ∃ (ptUnif : TimePartition 1 4) (ptNonunif : TimePartition 1 3)
      (φ₁ : ℝ × ℝ × ℝ → ℝ) (mob₂ : ℝ → ℝ) (φ₂ : ℝ × ℝ × ℝ → ℝ),
      ptUnif.maxStep = 1 / 4 ∧ ptNonunif.step 0 = 1 / 6 ∧ ptNonunif.step 1 = 1 / 3 ∧
      ptNonunif.step 2 = 1 / 2 ∧ ptNonunif.maxStep = 1 / 2 ∧
      IsAllenCahnSolution 1 1 1 (fun _ ↦ 1) φ₁ ∧ HasSection3Regularity 1 1 φ₁ ∧
      0 < continuousFreeEnergy 1 1 (fun p ↦ φ₁ (p.1, p.2, 0)) ∧
      derivWithin (fun s ↦ continuousFreeEnergy 1 1 (fun p ↦ φ₁ (p.1, p.2, s)))
        (Set.Icc 0 1) 0 < 0 ∧
      IsAllenCahnSolution Real.pi 1 (Real.sqrt 3) mob₂ φ₂ ∧
      HasSection3Regularity Real.pi 1 φ₂ ∧
      0 < continuousFreeEnergy Real.pi (Real.sqrt 3) (fun p ↦ φ₂ (p.1, p.2, 0)) ∧
      derivWithin (fun s ↦ continuousFreeEnergy Real.pi (Real.sqrt 3)
        (fun p ↦ φ₂ (p.1, p.2, s))) (Set.Icc 0 1) 0 < 0 := by
  let ptUnif : TimePartition 1 4 :=
    TimePartition.uniform (by norm_num : (0 : ℝ) < 1) (by norm_num : 0 < 4)
  let ptNonunif : TimePartition 1 3 :=
    { nodes := ![0, 1 / 6, 1 / 2, 1], zero_eq := by norm_num, last_eq := by norm_num,
      strictMono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num }
  have hs0 : ptNonunif.step 0 = 1 / 6 := by simp [TimePartition.step_def, ptNonunif]
  have hs1 : ptNonunif.step 1 = 1 / 3 := by simp [TimePartition.step_def, ptNonunif]; norm_num
  have hs2 : ptNonunif.step 2 = 1 / 2 := by simp [TimePartition.step_def, ptNonunif]; norm_num
  have hmax : ptNonunif.maxStep = 1 / 2 := by
    refine le_antisymm (ptNonunif.maxStep_le (by norm_num) fun n ↦ ?_)
      (by rw [← hs2]; exact ptNonunif.step_le_maxStep 2)
    fin_cases n <;> dsimp
    · rw [hs0]; norm_num
    · rw [hs1]; norm_num
    · rw [hs2]
  have hE1 := exactSolConst_energy_pos_and_deriv_neg (LΩ := 1) (T := 1) (ε := 1) (t := 0)
    one_pos one_pos one_pos (Set.left_mem_Icc.2 zero_le_one)
  have hE2 := exactSolCos_energy_pos_and_deriv_neg (T := 1) (t := 0)
    one_pos (Set.left_mem_Icc.2 zero_le_one)
  exact ⟨ptUnif, ptNonunif, exactSolConst, varMobilityCos, exactSolCos,
    by simp [ptUnif], hs0, hs1, hs2, hmax,
    isAllenCahnSolution_exactSolConst one_pos one_pos one_pos,
    hasSection3Regularity_exactSolConst one_pos one_pos, hE1.1, hE1.2,
    isAllenCahnSolution_exactSolCos one_pos, hasSection3Regularity_exactSolCos one_pos,
    hE2.1, hE2.2⟩

end Papers.arxiv_2310_19663
