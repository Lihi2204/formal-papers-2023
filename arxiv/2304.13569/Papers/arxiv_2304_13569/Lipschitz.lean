module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Semiconcavity for the minimum time problem in presence of time delay effects",
   arXiv:2304.13569 (v2), https://arxiv.org/abs/2304.13569, DOI:
   https://doi.org/10.3934/mcrf.2024061. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2304_13569.DynamicProgramming

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Collar Controllability and Local Lipschitz Continuity of the Minimum-Time Functional

Petrov-collar distance estimates, uniform bounded-time Lipschitz bounds, and local Lipschitz
continuity on $\mathcal{R}_{\bar{M}}$ for the minimum-time functional $T(x)$ of the delayed
control system
$$
\begin{cases}
  y'(t) = f(y(t - \tau), u(t)), & t \ge 0, \\
  y(s) = x(s), & s \in [-\tau, 0].
\end{cases}
$$

## Main declarations

- **Petrov collar controllability and linear distance upper bound**:
  - `Papers.arxiv_2304_13569.exists_collar_minTime_bound`,
    `Papers.arxiv_2304_13569.exists_collar_controllability`,
    `Papers.arxiv_2304_13569.exists_collar_controllability_max`,
    `Papers.arxiv_2304_13569.exists_minTime_le_const_mul_infDist`,
    `Papers.arxiv_2304_13569.exists_minTime_le_const_mul_infDist_of_le`.
- **Uniform bounded-time Lipschitz bounds, openness, and local Lipschitz continuity**:
  - `Papers.arxiv_2304_13569.exists_mem_lipReachableSet_and_minTime_le`,
    `Papers.arxiv_2304_13569.exists_lipschitz_minTime_of_le`,
    `Papers.arxiv_2304_13569.locallyLipschitzOn_minTime`,
    `Papers.arxiv_2304_13569.locallyLipschitzOn_minTime_of_le`,
    `Papers.arxiv_2304_13569.locallyLipschitzOn_minTime_three_mul`,
    `Papers.arxiv_2304_13569.continuousOn_minTime`,
    `Papers.arxiv_2304_13569.exists_ball_inter_subset_lipReachableSet`,
    `Papers.arxiv_2304_13569.isOpen_lipReachableSet`,
    `Papers.arxiv_2304_13569.isOpen_and_locallyLipschitzOn_minTime`,
    `Papers.arxiv_2304_13569.isOpen_and_locallyLipschitzOn_minTime_max`,
    `Papers.arxiv_2304_13569.isOpen_and_locallyLipschitzOn_minTime_three_mul`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2304.13569v2`):

- Section 3, Proposition 3.2: for arbitrary
  $\bar{M} > 0$ with $M^* := \max\{M, \bar{M}\}$ and $\tau < \mu / (2 M^* L)$, Petrov collar
  controllability and the linear target-distance upper bound $T(x) \le C\,d_{\mathcal{K}}(x(0))$
  hold on $\mathrm{Lip}_{M^*}([-\tau, 0]; E) \cap \{x : x(0) \in \mathcal{K}_\delta\}$
  (`Papers.arxiv_2304_13569.exists_collar_controllability_max`, together with the
  $\bar{M}$-indexed statements
  `Papers.arxiv_2304_13569.exists_minTime_le_const_mul_infDist_of_le`,
  `Papers.arxiv_2304_13569.exists_minTime_le_const_mul_infDist`,
  `Papers.arxiv_2304_13569.exists_collar_controllability`, and
  `Papers.arxiv_2304_13569.exists_collar_minTime_bound`).
- Section 3, Theorem 3.3 and Remark 3.1: for arbitrary $\bar{M} > 0$ with $M^* := \max\{M,
  \bar{M}\}$ and
  $\tau < \mu / (2 M^* L)$, $\mathcal{R}_{M^*}$ is open in $\mathrm{Lip}_{M^*}([-\tau, 0]; E)$
  and $T$ is locally Lipschitz continuous on $\mathcal{R}_{M^*}$
  (`Papers.arxiv_2304_13569.isOpen_and_locallyLipschitzOn_minTime_max`, and on
  $\mathcal{R}_{3M}$ under $\tau < \mu / (6ML)$ via
  `Papers.arxiv_2304_13569.isOpen_and_locallyLipschitzOn_minTime_three_mul`), alongside the
  $\bar{M}$-indexed bounds and openness results
  (`Papers.arxiv_2304_13569.exists_ball_inter_subset_lipReachableSet`,
  `Papers.arxiv_2304_13569.isOpen_lipReachableSet`,
  `Papers.arxiv_2304_13569.isOpen_and_locallyLipschitzOn_minTime`,
  `Papers.arxiv_2304_13569.exists_mem_lipReachableSet_and_minTime_le`,
  `Papers.arxiv_2304_13569.exists_lipschitz_minTime_of_le`,
  `Papers.arxiv_2304_13569.locallyLipschitzOn_minTime_of_le`,
  `Papers.arxiv_2304_13569.locallyLipschitzOn_minTime_three_mul`,
  `Papers.arxiv_2304_13569.locallyLipschitzOn_minTime`,
  `Papers.arxiv_2304_13569.continuousOn_minTime`).

## Formalization Notes

In `arXiv:2304.13569v2`, Section 3 (`main.tex:203-571`) differs in minor respects from the
formalization:

- Proposition 3.2 and Theorem 3.3 (`main.tex:203-211, 379-382`) are stated for arbitrary
  $\bar{M} > 0$ with $M^* := \max\{M, \bar{M}\}$, and Theorem 3.3 explicitly asserts that
  $\mathcal{R}_{M^*}$ is open in $\mathrm{Lip}_{M^*}([-\tau, 0]; \mathbb{R}^n)$, while their
  proofs (`main.tex:213, 383`) assume $\bar{M} \ge M$ (and `main.tex:213` enlarges $M$ so
  $M \ge \mu$). Here both the $M^* := \max\{M, \bar{M}\}$ formulations
  (`Papers.arxiv_2304_13569.exists_collar_controllability_max`,
  `Papers.arxiv_2304_13569.isOpen_and_locallyLipschitzOn_minTime_max`) and the $\bar{M}$-indexed
  statements are formalized directly without enlarging $M$.
- In the proof of Proposition 3.2, `main.tex:225, 270` in `v2` still
  write $(H_3)$ as a typographical label for the Petrov condition $(H_4)$, and `main.tex:218, 368`
  concatenate piecewise-constant controls on $[\sum_{j=0}^{h-1} t_j, \sum_{j=0}^h t_j)$ assuming
  $x_j(0) \notin \mathcal{K}$ for all $j \ge 0$. Here a quadratic Lyapunov comparison functional
  establishes single-step distance contraction on the full Petrov collar $\mathcal{K}_\sigma$
  without requiring $M \ge \mu$ and accommodates finite-step hitting ($t_j = 0$).
- In the proof of Theorem 3.3, `main.tex:473-477` infers
  $x \in \mathcal{R}$ from $T(y_{\theta_\varepsilon}(\cdot; x, u_\varepsilon)) < C\delta$, and
  `main.tex:526` applies Proposition 3.1 before verifying in
  `main.tex:542-545` that the perturbed trajectory segment reaches $\mathcal{K}_\delta$. Combining
  collar controllability (`Papers.arxiv_2304_13569.exists_collar_minTime_bound`) with the general
  concatenation dynamic programming inequality
  (`Papers.arxiv_2304_13569.minTime_le_add_minTime_trajectorySegment_of_mem`) supplies both
  reachability of the perturbed segment and openness/local Lipschitz continuity unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2304_13569

/-! ### Countable Piecewise-Constant Control Concatenation -/

section PiecewiseStepControl

private noncomputable def piecewiseStepControl {F : Type*} (S : ℕ → ℝ) (uStep : ℕ → F)
    (uDef : F) (s : ℝ) : F := by
  classical
  exact if hs : ∃ j : ℕ, s < S (j + 1) then uStep (Nat.find hs) else uDef

private lemma piecewiseStepControl_eq_of_mem_Ico {F : Type*} {S : ℕ → ℝ} (hS : Monotone S)
    (uStep : ℕ → F) (uDef : F) {N : ℕ} {s : ℝ} (hs : s ∈ Set.Ico (S N) (S (N + 1))) :
    piecewiseStepControl S uStep uDef s = uStep N := by
  classical
  have hex : ∃ j : ℕ, s < S (j + 1) := ⟨N, hs.2⟩
  have hfind : Nat.find hex = N := by
    rw [Nat.find_eq_iff]
    refine ⟨hs.2, fun j hj ↦ not_lt.mpr ?_⟩
    exact (hS (Nat.succ_le_of_lt hj)).trans hs.1
  simp only [piecewiseStepControl, dite_eq_left hex, hfind]

private lemma isAdmissibleControl_piecewiseStepControl {F : Type*} [MeasurableSpace F]
    {U : Set F} {S : ℕ → ℝ} {uStep : ℕ → F} {uDef : F}
    (huStep : ∀ j, uStep j ∈ U) (huDef : uDef ∈ U) :
    IsAdmissibleControl U (piecewiseStepControl S uStep uDef) := by
  classical
  refine ⟨?_, fun s _ ↦ ?_⟩
  · intro A _
    let B : ℕ → Set ℝ := fun j ↦
      Set.Iio (S (j + 1)) \ ⋃ i ∈ Finset.range j, Set.Iio (S (i + 1))
    let BInf : Set ℝ := (⋃ j : ℕ, Set.Iio (S (j + 1)))ᶜ
    have hB_meas : ∀ j : ℕ, MeasurableSet (B j) := fun j ↦
      measurableSet_Iio.diff
        (Finset.measurableSet_biUnion (Finset.range j) fun _ _ ↦ measurableSet_Iio)
    have hBInf_meas : MeasurableSet BInf :=
      (MeasurableSet.iUnion fun _ ↦ measurableSet_Iio).compl
    have hpre : piecewiseStepControl S uStep uDef ⁻¹' A =
        (⋃ j : ℕ, if uStep j ∈ A then B j else ∅) ∪ (if uDef ∈ A then BInf else ∅) := by
      ext s
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion]
      by_cases hex : ∃ k : ℕ, s < S (k + 1)
      · let j₀ := Nat.find hex
        have hj₀_spec : s < S (j₀ + 1) := Nat.find_spec hex
        have hj₀_min : ∀ i < j₀, ¬ s < S (i + 1) := fun i hi ↦ Nat.find_min hex hi
        have hs_Bj₀ : s ∈ B j₀ := by
          refine ⟨hj₀_spec, ?_⟩
          simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_Iio, not_exists]
          exact hj₀_min
        have hs_not_BInf : s ∉ BInf := by
          simp only [BInf, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_Iio, not_not]
          exact ⟨j₀, hj₀_spec⟩
        have hs_B_iff : ∀ j : ℕ, s ∈ B j ↔ j = j₀ := fun j ↦ by
          refine ⟨fun hmem ↦ ?_, fun hjeq ↦ hjeq ▸ hs_Bj₀⟩
          rcases lt_trichotomy j j₀ with hlt | rfl | hgt
          · exact (hj₀_min j hlt hmem.1).elim
          · rfl
          · exfalso
            refine hmem.2 ?_
            simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_Iio]
            exact ⟨j₀, hgt, hj₀_spec⟩
        have hval : piecewiseStepControl S uStep uDef s = uStep j₀ := by
          simp only [piecewiseStepControl, dite_eq_left hex, j₀]
        rw [hval]
        constructor
        · intro huA
          left
          refine ⟨j₀, ?_⟩
          rw [ite_eq_left huA]
          exact hs_Bj₀
        · rintro (⟨j, hj⟩ | hdef)
          · by_cases huA : uStep j ∈ A
            · rw [ite_eq_left huA] at hj
              rwa [← (hs_B_iff j).mp hj]
            · rw [ite_eq_right huA] at hj
              exact hj.elim
          · by_cases huDefA : uDef ∈ A
            · rw [ite_eq_left huDefA] at hdef
              exact (hs_not_BInf hdef).elim
            · rw [ite_eq_right huDefA] at hdef
              exact hdef.elim
      · have hs_BInf : s ∈ BInf := by
          simpa [BInf, Set.mem_iUnion, Set.mem_Iio] using hex
        have hs_not_B : ∀ j : ℕ, s ∉ B j := fun j hj ↦ hex ⟨j, hj.1⟩
        have hval : piecewiseStepControl S uStep uDef s = uDef := by
          simp only [piecewiseStepControl, dite_eq_right hex]
        rw [hval]
        constructor
        · intro huDefA
          right
          rw [ite_eq_left huDefA]
          exact hs_BInf
        · rintro (⟨j, hj⟩ | hdef)
          · by_cases huA : uStep j ∈ A
            · rw [ite_eq_left huA] at hj
              exact (hs_not_B j hj).elim
            · rw [ite_eq_right huA] at hj
              exact hj.elim
          · by_cases huDefA : uDef ∈ A
            · exact huDefA
            · rw [ite_eq_right huDefA] at hdef
              exact hdef.elim
    rw [hpre]
    refine (MeasurableSet.iUnion fun j ↦ ?_).union ?_
    · split_ifs
      · exact hB_meas j
      · exact MeasurableSet.empty
    · split_ifs
      · exact hBInf_meas
      · exact MeasurableSet.empty
  · simp only [piecewiseStepControl]
    split_ifs with hs
    · exact huStep _
    · exact huDef

end PiecewiseStepControl

/-! ### Petrov Collar Controllability and Distance Estimate -/

section CollarControllability

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]

private lemma petrov_single_step {τ M M_max L μ σ : ℝ} {f : E → F → E} {U : Set F} {K : Set E}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hU : U.Nonempty)
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hP : HasPetrovCondition f U K μ σ)
    (hM_le : M ≤ M_max) (hLτ_lt : L * M_max * τ < μ)
    {x₀ : C(Set.Icc (-τ) 0, E)} (hx₀_lip : x₀ ∈ lipHistorySet τ E M_max)
    (hx₀_col : evalAtZero x₀ ∈ targetCollar K σ) :
    let α := μ - L * M_max * τ
    let β := M ^ 2 + L * M_max * σ + α ^ 2
    let k := Real.sqrt (1 - α ^ 2 / β)
    let t₀ := (α / β) * Metric.infDist (evalAtZero x₀) K
    ∃ u₀ ∈ U,
      let x₁ := trajectorySegment τ f x₀ (fun _ ↦ u₀) t₀
      x₁ ∈ lipHistorySet τ E M_max ∧
        evalAtZero x₁ ∈ targetCollar K σ ∧
        Metric.infDist (evalAtZero x₁) K ≤ k * Metric.infDist (evalAtZero x₀) K := by
  have hM_pos : 0 < M := hf.M_pos
  have hL_pos : 0 < L := hf.L_pos
  have hσ_pos : 0 < σ := hP.sigma_pos
  have hM_max_pos : 0 < M_max := hM_pos.trans_le hM_le
  let α : ℝ := μ - L * M_max * τ
  have hα_pos : 0 < α := sub_pos.mpr hLτ_lt
  let β : ℝ := M ^ 2 + L * M_max * σ + α ^ 2
  have hβ_pos : 0 < β := by positivity
  let q : ℝ := 1 - α ^ 2 / β
  have hα_sq_lt_β : α ^ 2 < β := by
    dsimp [β]
    have hpos : 0 < M ^ 2 + L * M_max * σ := by positivity
    linarith
  have hq_pos : 0 < q := sub_pos.mpr ((div_lt_one hβ_pos).mpr hα_sq_lt_β)
  have hq_lt_one : q < 1 := sub_lt_self 1 (by positivity)
  let k : ℝ := Real.sqrt q
  have hk_pos : 0 < k := Real.sqrt_pos.mpr hq_pos
  have hk_lt_one : k < 1 := by
    dsimp [k]
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hq_pos.le hq_lt_one
  let z₀ : E := evalAtZero x₀
  let d₀ : ℝ := Metric.infDist z₀ K
  have hd₀_lt_σ : d₀ < σ := mem_targetCollar_iff.mp hx₀_col
  let t₀ : ℝ := (α / β) * d₀
  by_cases hz₀_mem : z₀ ∈ K
  · obtain ⟨u₀, hu₀⟩ := hU
    have hd₀_zero : d₀ = 0 := Metric.infDist_zero_of_mem hz₀_mem
    have ht₀_zero : t₀ = 0 := by dsimp [t₀]; rw [hd₀_zero, mul_zero]
    refine ⟨u₀, hu₀, ?_⟩
    have hu_adm : IsAdmissibleControl U (fun _ ↦ u₀) := isAdmissibleControl_const hu₀
    have hseg_eq : trajectorySegment τ f x₀ (fun _ ↦ u₀) t₀ = x₀ := by
      rw [ht₀_zero]
      exact trajectorySegment_zero hτ hf hu_adm
    refine ⟨hseg_eq.symm ▸ hx₀_lip, hseg_eq.symm ▸ hx₀_col, ?_⟩
    rw [hseg_eq, show evalAtZero x₀ = z₀ from rfl, show Metric.infDist z₀ K = d₀ from rfl, hd₀_zero,
      mul_zero]
  · have hd₀_pos : 0 < d₀ := infDist_pos_of_notMem hKcomp.isClosed hKne hz₀_mem
    have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
    obtain ⟨u₀, hu₀, π₀, hπ₀K, hd₀_norm, hinner_petrov⟩ :=
      hP.exists_control_inner ⟨hx₀_col, hz₀_mem⟩
    have hu_adm : IsAdmissibleControl U (fun _ ↦ u₀) := isAdmissibleControl_const hu₀
    let y : ℝ → E := trajectory τ f x₀ (fun _ ↦ u₀)
    have hy0 : y 0 = z₀ := trajectory_zero hτ hf hu_adm
    let ψ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖y t - π₀‖ ^ 2 + α * d₀ * t - (1 / 2 : ℝ) * β * t ^ 2
    let ψ' : ℝ → ℝ := fun t ↦ inner ℝ (f (y (t - τ)) u₀) (y t - π₀) + α * d₀ - β * t
    have hψ_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ψ (ψ' t) (Set.Ici 0) t := by
      intro t ht
      have hy_d : HasDerivWithinAt (fun s ↦ y s - π₀) (f (y (t - τ)) u₀) (Set.Ici 0) t :=
        (hasDerivWithinAt_trajectory_const hτ ht hf hu₀).sub_const π₀
      have hsq_d : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ‖y s - π₀‖ ^ 2)
          (inner ℝ (f (y (t - τ)) u₀) (y t - π₀)) (Set.Ici 0) t := by
        convert hy_d.norm_sq.const_mul (1 / 2 : ℝ) using 1
        rw [real_inner_comm]
        ring
      have hlin_d : HasDerivWithinAt (fun s : ℝ ↦ α * d₀ * s) (α * d₀) (Set.Ici 0) t := by
        simpa using (hasDerivWithinAt_id t (Set.Ici 0)).const_mul (α * d₀)
      have hquad_d : HasDerivWithinAt (fun s : ℝ ↦ (1 / 2 : ℝ) * β * s ^ 2) (β * t)
          (Set.Ici 0) t := by
        have hid := hasDerivWithinAt_id t (Set.Ici 0)
        convert (hid.mul hid).const_mul ((1 / 2 : ℝ) * β) using 1
        · ext s; simp only [Pi.mul_apply, id_eq]; ring
        · simp only [id_eq]; ring
      exact (hsq_d.add hlin_d).sub hquad_d
    have hψ'_nonpos : ∀ t ∈ Set.Ici (0 : ℝ), ψ' t ≤ 0 := by
      intro t ht
      have ht0 : 0 ≤ t := ht
      have hsplit : inner ℝ (f (y (t - τ)) u₀) (y t - π₀) =
          inner ℝ (f (y (t - τ)) u₀) (y t - z₀) +
            inner ℝ (f (y (t - τ)) u₀ - f z₀ u₀) (z₀ - π₀) +
            inner ℝ (f z₀ u₀) (z₀ - π₀) := by
        have hv : y t - π₀ = (y t - z₀) + (z₀ - π₀) := by abel
        have hf_eq : f (y (t - τ)) u₀ = (f (y (t - τ)) u₀ - f z₀ u₀) + f z₀ u₀ := by abel
        have h2 : inner ℝ (f (y (t - τ)) u₀) (z₀ - π₀) =
            inner ℝ (f (y (t - τ)) u₀ - f z₀ u₀) (z₀ - π₀) +
              inner ℝ (f z₀ u₀) (z₀ - π₀) := by
          conv_lhs => rw [hf_eq]
          exact inner_add_left _ _ _
        rw [hv, inner_add_right, h2]
        ring
      have hterm1 : inner ℝ (f (y (t - τ)) u₀) (y t - z₀) ≤ M ^ 2 * t := by
        calc inner ℝ (f (y (t - τ)) u₀) (y t - z₀)
            ≤ ‖f (y (t - τ)) u₀‖ * ‖y t - z₀‖ := real_inner_le_norm _ _
          _ ≤ M * (M * t) := mul_le_mul (hf.norm_le _ hu₀)
              (norm_trajectory_sub_evalAtZero_le hτ ht0 hf hu_adm) (norm_nonneg _) hM_pos.le
          _ = M ^ 2 * t := by ring
      have hterm2 : inner ℝ (f (y (t - τ)) u₀ - f z₀ u₀) (z₀ - π₀) ≤
          L * M_max * τ * d₀ + L * M_max * d₀ * t := by
        have hy_lip : ‖y (t - τ) - y 0‖ ≤ M_max * |t - τ| := by
          simpa [sub_zero] using norm_trajectory_sub_of_mem_lipHistorySet hτ
            (by linarith : -τ ≤ t - τ) (neg_nonpos.mpr hτ) hf hu_adm hM_le hx₀_lip
        have habs : |t - τ| ≤ τ + t := abs_le.mpr ⟨by linarith, by linarith⟩
        calc inner ℝ (f (y (t - τ)) u₀ - f z₀ u₀) (z₀ - π₀)
            ≤ ‖f (y (t - τ)) u₀ - f z₀ u₀‖ * ‖z₀ - π₀‖ := real_inner_le_norm _ _
          _ = ‖f (y (t - τ)) u₀ - f (y 0) u₀‖ * d₀ := by rw [hy0, ← hd₀_norm]
          _ ≤ (L * ‖y (t - τ) - y 0‖) * d₀ :=
              mul_le_mul_of_nonneg_right (hf.norm_sub_le _ _ hu₀) hd₀_pos.le
          _ ≤ (L * (M_max * (τ + t))) * d₀ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (hy_lip.trans (mul_le_mul_of_nonneg_left habs hM_max_pos.le)) hL_pos.le)
                hd₀_pos.le
          _ = L * M_max * τ * d₀ + L * M_max * d₀ * t := by ring
      have hterm3 : inner ℝ (f z₀ u₀) (z₀ - π₀) ≤ -μ * d₀ := hinner_petrov
      have hcoeff_neg : M ^ 2 + L * M_max * d₀ - β ≤ 0 := by
        dsimp [β]
        have hLm : L * M_max * d₀ ≤ L * M_max * σ :=
          mul_le_mul_of_nonneg_left hd₀_lt_σ.le (by positivity)
        have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
        linarith
      have hprod_nonpos : (M ^ 2 + L * M_max * d₀ - β) * t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcoeff_neg ht0
      dsimp [ψ', α]
      rw [hsplit]
      linarith
    have hψ_anti : AntitoneOn ψ (Set.Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun t ht ↦ (hψ_deriv t ht).continuousWithinAt)
        (fun t ht ↦ (hψ_deriv t (interior_subset ht)).mono interior_subset)
        (fun t ht ↦ hψ'_nonpos t (interior_subset ht))
    have hψ_le : ψ t₀ ≤ ψ 0 := hψ_anti (le_rfl : (0 : ℝ) ≤ 0) ht₀_pos.le ht₀_pos.le
    have hψ0_eq : ψ 0 = (1 / 2 : ℝ) * d₀ ^ 2 := by
      dsimp [ψ]
      rw [hy0, ← hd₀_norm]
      ring
    have hψt₀_eq : ψ t₀ = (1 / 2 : ℝ) * ‖y t₀ - π₀‖ ^ 2 + (1 / 2 : ℝ) * (α ^ 2 / β) * d₀ ^ 2 := by
      dsimp [ψ, t₀]
      field_simp [hβ_pos.ne']
      ring
    have hnorm_sq_le : ‖y t₀ - π₀‖ ^ 2 ≤ (k * d₀) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq_pos.le]
      dsimp [q]
      linarith [hψ_le, hψ0_eq, hψt₀_eq]
    have hnorm_le : ‖y t₀ - π₀‖ ≤ k * d₀ := by
      have habs := abs_le_of_sq_le_sq' hnorm_sq_le (by positivity)
      exact habs.2
    refine ⟨u₀, hu₀, ?_⟩
    let x₁ := trajectorySegment τ f x₀ (fun _ ↦ u₀) t₀
    have hx₁_lip : x₁ ∈ lipHistorySet τ E M_max :=
      trajectorySegment_mem_lipHistorySet hτ ht₀_pos.le hf hu_adm hM_le hx₀_lip
    have hx₁_eval : evalAtZero x₁ = y t₀ :=
      evalAtZero_trajectorySegment hτ ht₀_pos.le hf hu_adm
    have hx₁_dist : Metric.infDist (evalAtZero x₁) K ≤ k * d₀ := by
      rw [hx₁_eval]
      calc Metric.infDist (y t₀) K
          ≤ dist (y t₀) π₀ := Metric.infDist_le_dist_of_mem hπ₀K
        _ = ‖y t₀ - π₀‖ := dist_eq_norm _ _
        _ ≤ k * d₀ := hnorm_le
    have hx₁_col : evalAtZero x₁ ∈ targetCollar K σ := by
      rw [mem_targetCollar_iff]
      have hkd : k * d₀ < 1 * d₀ := mul_lt_mul_of_pos_right hk_lt_one hd₀_pos
      linarith
    exact ⟨hx₁_lip, hx₁_col, hx₁_dist⟩

private lemma exists_collar_minTime_bound_of_mul_lt {τ M M_bar L μ σ : ℝ} {f : E → F → E}
    {U : Set F} {K : Set E} (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L)
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hP : HasPetrovCondition f U K μ σ)
    (hτ_prod : 2 * max M M_bar * L * τ < μ) :
    ∃ δ > 0, ∃ C > 0,
      U.Nonempty → ∀ x ∈ lipHistorySet τ E M_bar, evalAtZero x ∈ targetCollar K δ →
        x ∈ lipReachableSet τ f U K M_bar ∧
          minTime τ f U K x ≤ C * Metric.infDist (evalAtZero x) K := by
  let M_max : ℝ := max M M_bar
  have hM_le : M ≤ M_max := le_max_left M M_bar
  have hM_max_pos : 0 < M_max := hf.M_pos.trans_le hM_le
  have hL_pos : 0 < L := hf.L_pos
  have hLτ_nonneg : 0 ≤ L * M_max * τ := by positivity
  have hLτ_lt : L * M_max * τ < μ := by linarith
  let α : ℝ := μ - L * M_max * τ
  have hα_pos : 0 < α := sub_pos.mpr hLτ_lt
  let β : ℝ := M ^ 2 + L * M_max * σ + α ^ 2
  have hβ_pos : 0 < β := by
    have hσ : 0 < σ := hP.sigma_pos
    positivity
  have hα_sq_lt_β : α ^ 2 < β := by
    dsimp [β]
    have hσ : 0 < σ := hP.sigma_pos
    have hpos : 0 < M ^ 2 + L * M_max * σ := by positivity
    linarith
  let q : ℝ := 1 - α ^ 2 / β
  have hq_pos : 0 < q := sub_pos.mpr ((div_lt_one hβ_pos).mpr hα_sq_lt_β)
  have hq_lt_one : q < 1 := sub_lt_self 1 (by positivity)
  let k : ℝ := Real.sqrt q
  have hk_pos : 0 < k := Real.sqrt_pos.mpr hq_pos
  have hk_lt_one : k < 1 := by
    dsimp [k]
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hq_pos.le hq_lt_one
  have h1k_pos : 0 < 1 - k := sub_pos.mpr hk_lt_one
  let C : ℝ := (α / β) / (1 - k)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨σ, hP.sigma_pos, C, hC_pos, fun hU x hx_lip hx_col ↦ ?_⟩
  let State := {w : C(Set.Icc (-τ) 0, E) //
    w ∈ lipHistorySet τ E M_max ∧ evalAtZero w ∈ targetCollar K σ}
  have hstep : ∀ w : State, ∃ u₀ ∈ U,
      let t₀ := (α / β) * Metric.infDist (evalAtZero w.1) K
      let w₁ := trajectorySegment τ f w.1 (fun _ ↦ u₀) t₀
      w₁ ∈ lipHistorySet τ E M_max ∧
        evalAtZero w₁ ∈ targetCollar K σ ∧
        Metric.infDist (evalAtZero w₁) K ≤ k * Metric.infDist (evalAtZero w.1) K :=
    fun w ↦ petrov_single_step hτ hf hU hKne hKcomp hP hM_le hLτ_lt w.2.1 w.2.2
  choose uOf huOf_mem hw_lip hw_col hw_dist using hstep
  let nextState : State → State := fun w ↦
    ⟨trajectorySegment τ f w.1 (fun _ ↦ uOf w) ((α / β) * Metric.infDist (evalAtZero w.1) K),
      hw_lip w, hw_col w⟩
  let w0 : State := ⟨x, lipHistorySet_mono (le_max_right M M_bar) hx_lip, hx_col⟩
  let seq : ℕ → State := fun j ↦ nextState^[j] w0
  let uStep : ℕ → F := fun j ↦ uOf (seq j)
  let tStep : ℕ → ℝ := fun j ↦ (α / β) * Metric.infDist (evalAtZero (seq j).1) K
  have hseq_succ : ∀ j : ℕ, (seq (j + 1)).1 =
      trajectorySegment τ f (seq j).1 (fun _ ↦ uStep j) (tStep j) := fun j ↦ by
    simp only [seq, Function.iterate_succ_apply']
    rfl
  have htStep_nonneg : ∀ j : ℕ, 0 ≤ tStep j := fun j ↦
    mul_nonneg (div_nonneg hα_pos.le hβ_pos.le) Metric.infDist_nonneg
  let d₀ : ℝ := Metric.infDist (evalAtZero x) K
  have hdist_pow : ∀ j : ℕ, Metric.infDist (evalAtZero (seq j).1) K ≤ k ^ j * d₀ := by
    intro j
    induction j with
    | zero =>
      simp [seq, w0, d₀]
    | succ j ih =>
      have h1 : Metric.infDist (evalAtZero (seq (j + 1)).1) K ≤
          k * Metric.infDist (evalAtZero (seq j).1) K := by
        simp only [seq, Function.iterate_succ_apply']
        exact hw_dist (nextState^[j] w0)
      calc Metric.infDist (evalAtZero (seq (j + 1)).1) K
          ≤ k * Metric.infDist (evalAtZero (seq j).1) K := h1
        _ ≤ k * (k ^ j * d₀) := mul_le_mul_of_nonneg_left ih hk_pos.le
        _ = k ^ (j + 1) * d₀ := by rw [pow_succ', mul_assoc]
  have htStep_le : ∀ j : ℕ, tStep j ≤ ((α / β) * d₀) * k ^ j := fun j ↦ by
    dsimp [tStep]
    calc (α / β) * Metric.infDist (evalAtZero (seq j).1) K
        ≤ (α / β) * (k ^ j * d₀) :=
          mul_le_mul_of_nonneg_left (hdist_pow j) (div_nonneg hα_pos.le hβ_pos.le)
      _ = ((α / β) * d₀) * k ^ j := by ring
  let S : ℕ → ℝ := fun N ↦ ∑ j ∈ Finset.range N, tStep j
  have hS_mono : Monotone S := fun m n hmn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun i _ _ ↦ htStep_nonneg i
  have hS_nonneg : ∀ N : ℕ, 0 ≤ S N := fun N ↦
    Finset.sum_nonneg fun j _ ↦ htStep_nonneg j
  obtain ⟨uDef, huDef⟩ := hU
  let uInf : ℝ → F := piecewiseStepControl S uStep uDef
  have huInf : IsAdmissibleControl U uInf :=
    isAdmissibleControl_piecewiseStepControl (fun j ↦ huOf_mem (seq j)) huDef
  have hseg_eq : ∀ N : ℕ, trajectorySegment τ f x uInf (S N) = (seq N).1 := by
    intro N
    induction N with
    | zero =>
      simp only [S, Finset.range_zero, Finset.sum_empty]
      exact trajectorySegment_zero hτ hf huInf
    | succ N ih =>
      have hSN : S (N + 1) = S N + tStep N := Finset.sum_range_succ tStep N
      rw [hSN, ← trajectorySegment_add hτ (hS_nonneg N) (htStep_nonneg N) hf huInf, ih, hseq_succ]
      refine trajectorySegment_eq_of_control_eqOn hτ (htStep_nonneg N) hf
        (huInf.shift (hS_nonneg N)) (isAdmissibleControl_const (huOf_mem (seq N))) fun r hr ↦ ?_
      have hmem : S N + r ∈ Set.Ico (S N) (S (N + 1)) := by
        rw [hSN]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      exact piecewiseStepControl_eq_of_mem_Ico hS_mono uStep uDef hmem
  have hgeom : Summable (fun j : ℕ ↦ ((α / β) * d₀) * k ^ j) :=
    (summable_geometric_of_lt_one hk_pos.le hk_lt_one).mul_left ((α / β) * d₀)
  have hsumm : Summable tStep :=
    Summable.of_nonneg_of_le htStep_nonneg htStep_le hgeom
  let THit : ℝ := ∑' j : ℕ, tStep j
  have hTHit_nonneg : 0 ≤ THit := tsum_nonneg htStep_nonneg
  have hTHit_le : THit ≤ C * d₀ := by
    calc THit ≤ ∑' j : ℕ, ((α / β) * d₀) * k ^ j := hsumm.tsum_le_tsum htStep_le hgeom
      _ = ((α / β) * d₀) * ∑' j : ℕ, k ^ j := tsum_mul_left
      _ = ((α / β) * d₀) * (1 - k)⁻¹ := by rw [tsum_geometric_of_lt_one hk_pos.le hk_lt_one]
      _ = C * d₀ := by dsimp [C]; ring
  have hS_tendsto : Filter.Tendsto S Filter.atTop (nhdsWithin THit (Set.Ici (-τ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within S
      hsumm.hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall fun N ↦ Set.mem_Ici.mpr (by linarith [hS_nonneg N]))
  have hy_cont := (continuousOn_trajectory hτ hf huInf (x := x)).continuousWithinAt
    (Set.mem_Ici.mpr (by linarith : -τ ≤ THit))
  have hdist_tendsto_pt : Filter.Tendsto
      (fun N : ℕ ↦ Metric.infDist (trajectory τ f x uInf (S N)) K) Filter.atTop
      (nhds (Metric.infDist (trajectory τ f x uInf THit) K)) :=
    ((Metric.continuous_infDist_pt K).continuousAt.tendsto.comp hy_cont.tendsto).comp hS_tendsto
  have hpow_zero : Filter.Tendsto (fun N : ℕ ↦ k ^ N * d₀) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk_pos.le hk_lt_one).mul_const d₀
  have hdist_SN_le : ∀ N : ℕ, Metric.infDist (trajectory τ f x uInf (S N)) K ≤ k ^ N * d₀ := by
    intro N
    rw [← evalAtZero_trajectorySegment hτ (hS_nonneg N) hf huInf, hseg_eq N]
    exact hdist_pow N
  have hdist_tendsto_zero : Filter.Tendsto
      (fun N : ℕ ↦ Metric.infDist (trajectory τ f x uInf (S N)) K) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_zero
      (fun _ ↦ Metric.infDist_nonneg) hdist_SN_le
  have hdist_zero : Metric.infDist (trajectory τ f x uInf THit) K = 0 :=
    tendsto_nhds_unique hdist_tendsto_pt hdist_tendsto_zero
  have hy_mem : trajectory τ f x uInf THit ∈ K :=
    (hKcomp.isClosed.mem_iff_infDist_zero hKne).mpr hdist_zero
  have hx_reach : x ∈ reachableSet τ f U K :=
    ⟨uInf, huInf, (hittingTime_le_ofReal hTHit_nonneg hy_mem).trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨⟨hx_reach, hx_lip⟩, (minTime_le_of_mem huInf hTHit_nonneg hy_mem).trans hTHit_le⟩

/-- Uniform Petrov collar controllability and linear target-distance bound: under bounded Lipschitz
dynamics `f`, nonempty compact target `K`, Petrov condition `(μ, σ)`, and delay bound
`τ < μ / (2 * max M M_bar * L)`, there exist `δ > 0` and `C > 0` such that whenever `U` is
nonempty, every `M_bar`-Lipschitz initial history `x` with `evalAtZero x ∈ targetCollar K δ` lies in
`lipReachableSet τ f U K M_bar` and satisfies
`minTime τ f U K x ≤ C * Metric.infDist (evalAtZero x) K`. -/
theorem exists_collar_minTime_bound {τ M M_bar L μ σ : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L)
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hP : HasPetrovCondition f U K μ σ)
    (hdelay : τ < μ / (2 * max M M_bar * L)) :
    ∃ δ > 0, ∃ C > 0,
      U.Nonempty → ∀ x ∈ lipHistorySet τ E M_bar, evalAtZero x ∈ targetCollar K δ →
        x ∈ lipReachableSet τ f U K M_bar ∧
          minTime τ f U K x ≤ C * Metric.infDist (evalAtZero x) K := by
  have hM_max_pos : 0 < max M M_bar := lt_max_of_lt_left hf.M_pos
  have hden_pos : 0 < 2 * max M M_bar * L := mul_pos (mul_pos two_pos hM_max_pos) hf.L_pos
  have hτ_prod : 2 * max M M_bar * L * τ < μ := by
    linarith [(lt_div_iff₀ hden_pos).mp hdelay]
  exact exists_collar_minTime_bound_of_mul_lt hτ hf hKne hKcomp hP hτ_prod

/-- Collar controllability for nonempty control sets `U`: under bounded Lipschitz dynamics `f`,
nonempty compact target `K`, Petrov condition `(μ, σ)`, and delay bound
`τ < μ / (2 * max M M_bar * L)`, there exist `δ > 0` and `C > 0` such that every
`x ∈ lipHistorySet τ E M_bar` with `evalAtZero x ∈ targetCollar K δ` belongs to
`lipReachableSet τ f U K M_bar` and satisfies
`minTime τ f U K x ≤ C * Metric.infDist (evalAtZero x) K`. -/
theorem exists_collar_controllability {τ M M_bar L μ σ : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hU : U.Nonempty)
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hP : HasPetrovCondition f U K μ σ)
    (hdelay : τ < μ / (2 * max M M_bar * L)) :
    ∃ δ > 0, ∃ C > 0, ∀ x ∈ lipHistorySet τ E M_bar, evalAtZero x ∈ targetCollar K δ →
      x ∈ lipReachableSet τ f U K M_bar ∧
        minTime τ f U K x ≤ C * Metric.infDist (evalAtZero x) K := by
  obtain ⟨δ, hδ_pos, C, hC_pos, hcol⟩ :=
    exists_collar_minTime_bound hτ hf hKne hKcomp hP hdelay
  exact ⟨δ, hδ_pos, C, hC_pos, hcol hU⟩

/-- Collar controllability on `lipHistorySet τ E (max M M_bar)` for arbitrary `M_bar > 0` and
nonempty control set `U`: under bounded Lipschitz dynamics `f`, nonempty compact target `K`,
Petrov condition `(μ, σ)`, and delay bound `τ < μ / (2 * max M M_bar * L)`, letting
`M_star := max M M_bar`, there exist `δ > 0` and `C > 0` such that every
`x ∈ lipHistorySet τ E M_star` with `evalAtZero x ∈ targetCollar K δ` belongs to
`lipReachableSet τ f U K M_star` and satisfies
`minTime τ f U K x ≤ C * Metric.infDist (evalAtZero x) K`. -/
theorem exists_collar_controllability_max {τ M M_bar L μ σ : ℝ} {f : E → F → E}
    {U : Set F} {K : Set E} (hτ : 0 ≤ τ) (hM_bar : 0 < M_bar)
    (hf : IsBoundedLipschitzDynamics f U M L) (hU : U.Nonempty)
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hP : HasPetrovCondition f U K μ σ)
    (hdelay : τ < μ / (2 * max M M_bar * L)) :
    let M_star := max M M_bar
    ∃ δ > 0, ∃ C > 0, ∀ x ∈ lipHistorySet τ E M_star, evalAtZero x ∈ targetCollar K δ →
      x ∈ lipReachableSet τ f U K M_star ∧
        minTime τ f U K x ≤ C * Metric.infDist (evalAtZero x) K := by
  dsimp only
  have hM_star_pos : 0 < max M M_bar := lt_max_of_lt_right hM_bar
  have hden_pos : 0 < 2 * max M M_bar * L := mul_pos (mul_pos two_pos hM_star_pos) hf.L_pos
  have hdelay' : τ < μ / (2 * max M (max M M_bar) * L) := by
    rw [← max_assoc, max_self, lt_div_iff₀ hden_pos]
    exact (lt_div_iff₀ hden_pos).mp hdelay
  exact exists_collar_controllability hτ hf hU hKne hKcomp hP hdelay'

/-- Linear target-distance upper bound for the minimum-time functional on
`lipReachableSet τ f U K M_bar`: under bounded Lipschitz dynamics `f`, `0 < M_bar`, nonempty
compact target `K`, Petrov condition `(μ, σ)`, and `τ < μ / (2 * max M M_bar * L)`, there exist
`δ > 0` and `C > 0` such that `minTime τ f U K x ≤ C * Metric.infDist (evalAtZero x) K` for every
`x ∈ lipReachableSet τ f U K M_bar` with `evalAtZero x ∈ targetCollar K δ`. -/
theorem exists_minTime_le_const_mul_infDist {τ M M_bar L μ σ : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} (hτ : 0 ≤ τ) (hM_bar : 0 < M_bar) (hf : IsBoundedLipschitzDynamics f U M L)
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hP : HasPetrovCondition f U K μ σ)
    (hdelay : τ < μ / (2 * max M M_bar * L)) :
    ∃ δ > 0, ∃ C > 0, ∀ x ∈ lipReachableSet τ f U K M_bar,
      evalAtZero x ∈ targetCollar K δ →
        minTime τ f U K x ≤ C * Metric.infDist (evalAtZero x) K := by
  have hM_max_pos : 0 < max M M_bar := lt_max_of_lt_right hM_bar
  have hden_pos : 0 < 2 * max M M_bar * L := mul_pos (mul_pos two_pos hM_max_pos) hf.L_pos
  have hτ_prod : 2 * max M M_bar * L * τ < μ := by
    linarith [(lt_div_iff₀ hden_pos).mp hdelay]
  obtain ⟨δ, hδ_pos, C, hC_pos, hcol⟩ :=
    exists_collar_minTime_bound_of_mul_lt hτ hf hKne hKcomp hP hτ_prod
  refine ⟨δ, hδ_pos, C, hC_pos, fun x hx hx_col ↦ ?_⟩
  obtain ⟨⟨u, hu, _⟩, hx_lip⟩ := mem_lipReachableSet_iff.mp hx
  have hU : U.Nonempty := ⟨u 0, hu.mem_of_nonneg le_rfl⟩
  exact (hcol hU x hx_lip hx_col).2

/-- Linear target-distance upper bound for the minimum-time functional on
`lipReachableSet τ f U K M_bar` under `M ≤ M_bar` and delay bound `τ < μ / (2 * M_bar * L)`. -/
theorem exists_minTime_le_const_mul_infDist_of_le {τ M M_bar L μ σ : ℝ} {f : E → F → E}
    {U : Set F} {K : Set E} (hτ : 0 ≤ τ) (hM_bar : M ≤ M_bar)
    (hf : IsBoundedLipschitzDynamics f U M L) (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hP : HasPetrovCondition f U K μ σ) (hdelay : τ < μ / (2 * M_bar * L)) :
    ∃ δ > 0, ∃ C > 0, ∀ x ∈ lipReachableSet τ f U K M_bar,
      evalAtZero x ∈ targetCollar K δ →
        minTime τ f U K x ≤ C * Metric.infDist (evalAtZero x) K :=
  exists_minTime_le_const_mul_infDist hτ (hf.M_pos.trans_le hM_bar) hf hKne hKcomp hP
    (by rwa [max_eq_right hM_bar])

end CollarControllability

/-! ### Uniform Bounded-Time Lipschitz Estimates and Local Lipschitz Continuity -/

section LocalLipschitz

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]

private lemma minTime_asym_step_of_collar {τ M M_bar L δ C : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L) (hKc : IsClosed K)
    (hC_pos : 0 < C)
    (hcol : U.Nonempty → ∀ z ∈ lipHistorySet τ E (max M M_bar), evalAtZero z ∈ targetCollar K δ →
      z ∈ lipReachableSet τ f U K (max M M_bar) ∧
        minTime τ f U K z ≤ C * Metric.infDist (evalAtZero z) K)
    {x₁ x₂ : C(Set.Icc (-τ) 0, E)} (hx₁_lip : x₁ ∈ lipHistorySet τ E M_bar)
    (hx₂_reach : x₂ ∈ reachableSet τ f U K)
    (hdist : ‖x₁ - x₂‖ < δ * Real.exp (-L * (minTime τ f U K x₂ + 1)) / (1 + L * τ)) :
    x₁ ∈ lipReachableSet τ f U K M_bar ∧
      minTime τ f U K x₁ ≤
        minTime τ f U K x₂ +
          C * (1 + L * τ) * Real.exp (L * minTime τ f U K x₂) * ‖x₁ - x₂‖ := by
  have hL_pos : 0 < L := hf.L_pos
  have h1Lτ_pos : 0 < 1 + L * τ := by positivity
  obtain ⟨u₀, hu₀, _⟩ := mem_reachableSet_iff.mp hx₂_reach
  have hU : U.Nonempty := ⟨u₀ 0, hu₀.mem_of_nonneg le_rfl⟩
  let T₂ : ℝ := minTime τ f U K x₂
  have hstep_eps : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      x₁ ∈ reachableSet τ f U K ∧
        minTime τ f U K x₁ ≤
          T₂ + ε + C * (1 + L * τ) * Real.exp (L * (T₂ + ε)) * ‖x₁ - x₂‖ := by
    intro ε hε_pos hε_le
    obtain ⟨u, hu, hfin, hθ_lt⟩ := exists_hittingTime_lt_minTime_add hx₂_reach hε_pos
    let θ : ℝ := (hittingTime τ f K x₂ u).toReal
    have hθ_nonneg : 0 ≤ θ := ENNReal.toReal_nonneg
    have hy₂_mem : trajectory τ f x₂ u θ ∈ K :=
      trajectory_hittingTime_mem hτ hf hu hKc hfin
    have hgron := norm_trajectory_sub_le hτ hθ_nonneg hf hu x₁ x₂
    have hexp_θ : Real.exp (L * θ) ≤ Real.exp (L * (T₂ + ε)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hθ_lt.le hL_pos.le)
    have hexp_1 : Real.exp (L * (T₂ + ε)) ≤ Real.exp (L * (T₂ + 1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hL_pos.le)
    let seg := trajectorySegment τ f x₁ u θ
    have hseg_lip : seg ∈ lipHistorySet τ E (max M M_bar) :=
      trajectorySegment_mem_lipHistorySet hτ hθ_nonneg hf hu (le_max_left M M_bar)
        (lipHistorySet_mono (le_max_right M M_bar) hx₁_lip)
    have hseg_dist_le : Metric.infDist (evalAtZero seg) K ≤
        (1 + L * τ) * Real.exp (L * (T₂ + ε)) * ‖x₁ - x₂‖ := by
      rw [evalAtZero_trajectorySegment hτ hθ_nonneg hf hu]
      calc Metric.infDist (trajectory τ f x₁ u θ) K
          ≤ dist (trajectory τ f x₁ u θ) (trajectory τ f x₂ u θ) :=
            Metric.infDist_le_dist_of_mem hy₂_mem
        _ = ‖trajectory τ f x₁ u θ - trajectory τ f x₂ u θ‖ := dist_eq_norm _ _
        _ ≤ (1 + L * τ) * Real.exp (L * θ) * ‖x₁ - x₂‖ := hgron
        _ ≤ (1 + L * τ) * Real.exp (L * (T₂ + ε)) * ‖x₁ - x₂‖ := by gcongr
    have hseg_col : evalAtZero seg ∈ targetCollar K δ := by
      rw [mem_targetCollar_iff]
      have hprod_eq : (1 + L * τ) * Real.exp (L * (T₂ + 1)) *
          (δ * Real.exp (-L * (T₂ + 1)) / (1 + L * τ)) = δ := by
        have hexp_cancel : Real.exp (L * (T₂ + 1)) * Real.exp (-L * (T₂ + 1)) = 1 := by
          rw [← Real.exp_add]
          ring_nf
          exact Real.exp_zero
        calc (1 + L * τ) * Real.exp (L * (T₂ + 1)) *
                (δ * Real.exp (-L * (T₂ + 1)) / (1 + L * τ))
            = δ * (Real.exp (L * (T₂ + 1)) * Real.exp (-L * (T₂ + 1))) *
                ((1 + L * τ) / (1 + L * τ)) := by ring
          _ = δ := by rw [hexp_cancel, div_self h1Lτ_pos.ne', mul_one, mul_one]
      have hfac_pos : 0 < (1 + L * τ) * Real.exp (L * (T₂ + 1)) := by positivity
      calc Metric.infDist (evalAtZero seg) K
          ≤ (1 + L * τ) * Real.exp (L * (T₂ + ε)) * ‖x₁ - x₂‖ := hseg_dist_le
        _ ≤ (1 + L * τ) * Real.exp (L * (T₂ + 1)) * ‖x₁ - x₂‖ := by gcongr
        _ < (1 + L * τ) * Real.exp (L * (T₂ + 1)) *
              (δ * Real.exp (-L * (T₂ + 1)) / (1 + L * τ)) :=
            mul_lt_mul_of_pos_left hdist hfac_pos
        _ = δ := hprod_eq
    obtain ⟨hseg_lip_reach, hseg_minTime⟩ := hcol hU seg hseg_lip hseg_col
    have hseg_reach : seg ∈ reachableSet τ f U K := (mem_lipReachableSet_iff.mp hseg_lip_reach).1
    obtain ⟨hx₁_reach, hdpp⟩ :=
      minTime_le_add_minTime_trajectorySegment_of_mem hτ hθ_nonneg hf hKc hu hseg_reach
    refine ⟨hx₁_reach, ?_⟩
    have hC_dist : C * Metric.infDist (evalAtZero seg) K ≤
        C * (1 + L * τ) * Real.exp (L * (T₂ + ε)) * ‖x₁ - x₂‖ := by
      calc C * Metric.infDist (evalAtZero seg) K
          ≤ C * ((1 + L * τ) * Real.exp (L * (T₂ + ε)) * ‖x₁ - x₂‖) :=
            mul_le_mul_of_nonneg_left hseg_dist_le hC_pos.le
        _ = C * (1 + L * τ) * Real.exp (L * (T₂ + ε)) * ‖x₁ - x₂‖ := by ring
    linarith [hθ_lt, hseg_minTime, hdpp, hC_dist]
  have hx₁_reach : x₁ ∈ reachableSet τ f U K := (hstep_eps 1 one_pos le_rfl).1
  refine ⟨⟨hx₁_reach, hx₁_lip⟩, ?_⟩
  let εSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < εSeq n := fun n ↦ by dsimp [εSeq]; positivity
  have hε_le : ∀ n : ℕ, εSeq n ≤ 1 := fun n ↦ by
    dsimp [εSeq]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hε_tendsto : Filter.Tendsto εSeq Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hrhs_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ T₂ + εSeq n + C * (1 + L * τ) * Real.exp (L * (T₂ + εSeq n)) * ‖x₁ - x₂‖)
      Filter.atTop
      (nhds (T₂ + C * (1 + L * τ) * Real.exp (L * T₂) * ‖x₁ - x₂‖)) := by
    have hexp_t : Filter.Tendsto (fun n : ℕ ↦ Real.exp (L * (T₂ + εSeq n))) Filter.atTop
        (nhds (Real.exp (L * (T₂ + 0)))) :=
      (Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.add hε_tendsto).const_mul L)
    simpa [add_zero] using (tendsto_const_nhds.add hε_tendsto).add
      ((hexp_t.const_mul (C * (1 + L * τ))).mul_const ‖x₁ - x₂‖)
  exact ge_of_tendsto' hrhs_tendsto fun n ↦ (hstep_eps (εSeq n) (hε_pos n) (hε_le n)).2

/-- One-sided neighborhood reachability and minimum-time increment bound: under bounded Lipschitz
dynamics `f`, nonempty compact target `K`, Petrov condition `(μ, σ)`, and delay bound
`τ < μ / (2 * max M M_bar * L)`, for every `c_bar ≥ 0` there exist `ρ > 0` and `L_lip > 0` such
that whenever `x₁ ∈ lipHistorySet τ E M_bar`, `x₂ ∈ lipReachableSet τ f U K M_bar`,
`minTime τ f U K x₂ ≤ c_bar`, and `‖x₁ - x₂‖ < ρ`, `x₁` also belongs to
`lipReachableSet τ f U K M_bar` and satisfies
`minTime τ f U K x₁ ≤ minTime τ f U K x₂ + L_lip * ‖x₁ - x₂‖`. -/
theorem exists_mem_lipReachableSet_and_minTime_le {τ M M_bar L μ σ c_bar : ℝ}
    {f : E → F → E} {U : Set F} {K : Set E}
    (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L)
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hP : HasPetrovCondition f U K μ σ)
    (hdelay : τ < μ / (2 * max M M_bar * L)) (hc_bar : 0 ≤ c_bar) :
    ∃ ρ > 0, ∃ L_lip > 0,
      ∀ x₁ ∈ lipHistorySet τ E M_bar, ∀ x₂ ∈ lipReachableSet τ f U K M_bar,
        minTime τ f U K x₂ ≤ c_bar → ‖x₁ - x₂‖ < ρ →
          x₁ ∈ lipReachableSet τ f U K M_bar ∧
            minTime τ f U K x₁ ≤ minTime τ f U K x₂ + L_lip * ‖x₁ - x₂‖ := by
  have hmax_idem : max M (max M M_bar) = max M M_bar := by
    rw [← max_assoc, max_self]
  have hdelay' : τ < μ / (2 * max M (max M M_bar) * L) := by
    rwa [hmax_idem]
  obtain ⟨δ, hδ_pos, C, hC_pos, hcol⟩ :=
    exists_collar_minTime_bound hτ hf hKne hKcomp hP hdelay'
  have hL_pos : 0 < L := hf.L_pos
  have h1Lτ_pos : 0 < 1 + L * τ := by positivity
  let ρ : ℝ := δ * Real.exp (-L * (c_bar + 1)) / (1 + L * τ)
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  let L_lip : ℝ := C * (1 + L * τ) * Real.exp (L * c_bar)
  have hexp_ge_one : 1 ≤ Real.exp (L * c_bar) :=
    Real.one_le_exp (mul_nonneg hL_pos.le hc_bar)
  have hL_lip_pos : 0 < L_lip :=
    lt_of_lt_of_le (by positivity : 0 < C * (1 + L * τ) * 1)
      (mul_le_mul_of_nonneg_left hexp_ge_one (by positivity))
  refine ⟨ρ, hρ_pos, L_lip, hL_lip_pos, fun x₁ hx₁_lip x₂ hx₂ hc₂ hdist ↦ ?_⟩
  have hx₂_reach : x₂ ∈ reachableSet τ f U K := (mem_lipReachableSet_iff.mp hx₂).1
  have hρ_le : ρ ≤ δ * Real.exp (-L * (minTime τ f U K x₂ + 1)) / (1 + L * τ) := by
    dsimp [ρ]
    have hexp_le : Real.exp (-L * (c_bar + 1)) ≤ Real.exp (-L * (minTime τ f U K x₂ + 1)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hδ_pos.le) h1Lτ_pos.le
  obtain ⟨hx₁_lip_reach, hmin_le⟩ := minTime_asym_step_of_collar hτ hf hKcomp.isClosed
    hC_pos hcol hx₁_lip hx₂_reach (hdist.trans_le hρ_le)
  refine ⟨hx₁_lip_reach, hmin_le.trans ?_⟩
  have hexp_le : Real.exp (L * minTime τ f U K x₂) ≤ Real.exp (L * c_bar) := by
    gcongr
  have hmul_le : C * (1 + L * τ) * Real.exp (L * minTime τ f U K x₂) * ‖x₁ - x₂‖ ≤
      L_lip * ‖x₁ - x₂‖ := by
    dsimp [L_lip]
    gcongr
  linarith

/-- Uniform bounded-time Lipschitz estimate for `minTime` on `lipReachableSet τ f U K M_bar`:
under bounded Lipschitz dynamics `f`, nonempty compact target `K`, Petrov condition `(μ, σ)`, and
delay bound `τ < μ / (2 * max M M_bar * L)`, for every `c_bar ≥ 0` there exist `ρ > 0` and
`L_lip > 0` such that `|minTime τ f U K x₁ - minTime τ f U K x₂| ≤ L_lip * ‖x₁ - x₂‖` whenever
`x₁, x₂ ∈ lipReachableSet τ f U K M_bar` satisfy `minTime τ f U K x₁ ≤ c_bar`,
`minTime τ f U K x₂ ≤ c_bar`, and `‖x₁ - x₂‖ < ρ`. -/
theorem exists_lipschitz_minTime_of_le {τ M M_bar L μ σ c_bar : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L)
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hP : HasPetrovCondition f U K μ σ)
    (hdelay : τ < μ / (2 * max M M_bar * L)) (hc_bar : 0 ≤ c_bar) :
    ∃ ρ > 0, ∃ L_lip > 0,
      ∀ x₁ ∈ lipReachableSet τ f U K M_bar, ∀ x₂ ∈ lipReachableSet τ f U K M_bar,
        minTime τ f U K x₁ ≤ c_bar → minTime τ f U K x₂ ≤ c_bar → ‖x₁ - x₂‖ < ρ →
          |minTime τ f U K x₁ - minTime τ f U K x₂| ≤ L_lip * ‖x₁ - x₂‖ := by
  obtain ⟨ρ, hρ_pos, L_lip, hL_lip_pos, hasym⟩ :=
    exists_mem_lipReachableSet_and_minTime_le hτ hf hKne hKcomp hP hdelay hc_bar
  refine ⟨ρ, hρ_pos, L_lip, hL_lip_pos, fun x₁ hx₁ x₂ hx₂ hc₁ hc₂ hdist ↦ ?_⟩
  have h12 : minTime τ f U K x₁ - minTime τ f U K x₂ ≤ L_lip * ‖x₁ - x₂‖ := by
    have h := (hasym x₁ (mem_lipReachableSet_iff.mp hx₁).2 x₂ hx₂ hc₂ hdist).2
    linarith
  have h21 : minTime τ f U K x₂ - minTime τ f U K x₁ ≤ L_lip * ‖x₁ - x₂‖ := by
    have hdist' : ‖x₂ - x₁‖ < ρ := by rwa [norm_sub_rev]
    have h := (hasym x₂ (mem_lipReachableSet_iff.mp hx₂).2 x₁ hx₁ hc₁ hdist').2
    rw [norm_sub_rev] at h
    linarith
  exact abs_sub_le_iff.mpr ⟨h12, h21⟩

/-- Local Lipschitz continuity of `minTime τ f U K` on `lipReachableSet τ f U K M_bar` under
bounded Lipschitz dynamics `f`, `0 < M_bar`, nonempty compact target `K`, Petrov condition
`(μ, σ)`, and delay bound `τ < μ / (2 * max M M_bar * L)`. -/
theorem locallyLipschitzOn_minTime {τ M M_bar L μ σ : ℝ} {f : E → F → E} {U : Set F} {K : Set E}
    (hτ : 0 ≤ τ) (hM_bar : 0 < M_bar) (hf : IsBoundedLipschitzDynamics f U M L)
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hP : HasPetrovCondition f U K μ σ)
    (hdelay : τ < μ / (2 * max M M_bar * L)) :
    LocallyLipschitzOn (lipReachableSet τ f U K M_bar) (minTime τ f U K) := by
  have hM_max_pos : 0 < max M M_bar := lt_max_of_lt_right hM_bar
  have hden_pos : 0 < 2 * max M M_bar * L := mul_pos (mul_pos two_pos hM_max_pos) hf.L_pos
  have hτ_prod : 2 * max M M_bar * L * τ < μ := by
    linarith [(lt_div_iff₀ hden_pos).mp hdelay]
  have hmax_idem : max M (max M M_bar) = max M M_bar := by
    rw [← max_assoc, max_self]
  have hτ_prod' : 2 * max M (max M M_bar) * L * τ < μ := by
    rwa [hmax_idem]
  obtain ⟨δ, hδ_pos, C, hC_pos, hcol⟩ :=
    exists_collar_minTime_bound_of_mul_lt hτ hf hKne hKcomp hP hτ_prod'
  let s := lipReachableSet τ f U K M_bar
  intro x₀ hx₀
  have hL_pos : 0 < L := hf.L_pos
  have h1Lτ_pos : 0 < 1 + L * τ := by positivity
  let T₀ : ℝ := minTime τ f U K x₀
  let r₀ : ℝ := δ * Real.exp (-L * (T₀ + 1)) / (1 + L * τ)
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  let c_bar : ℝ := T₀ + C * δ
  have hc_bar_nonneg : 0 ≤ c_bar := by
    dsimp [c_bar, T₀]
    have hT₀ : 0 ≤ minTime τ f U K x₀ := minTime_nonneg x₀
    positivity
  have hlocal_bdd : ∀ x ∈ s, dist x x₀ < r₀ → minTime τ f U K x ≤ c_bar := by
    intro x hx hdist_x
    rw [dist_eq_norm] at hdist_x
    have hstep := (minTime_asym_step_of_collar hτ hf hKcomp.isClosed hC_pos hcol
      (mem_lipReachableSet_iff.mp hx).2 (mem_lipReachableSet_iff.mp hx₀).1 hdist_x).2
    have hr₀_le : r₀ ≤ δ * Real.exp (-L * T₀) / (1 + L * τ) := by
      dsimp [r₀]
      have hexp_le : Real.exp (-L * (T₀ + 1)) ≤ Real.exp (-L * T₀) :=
        Real.exp_le_exp.mpr (by linarith)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hδ_pos.le) h1Lτ_pos.le
    have hdist_le : ‖x - x₀‖ ≤ δ * Real.exp (-L * T₀) / (1 + L * τ) :=
      hdist_x.le.trans hr₀_le
    have hprod_eq : C * (1 + L * τ) * Real.exp (L * T₀) *
        (δ * Real.exp (-L * T₀) / (1 + L * τ)) = C * δ := by
      have hexp_cancel : Real.exp (L * T₀) * Real.exp (-L * T₀) = 1 := by
        rw [← Real.exp_add]
        ring_nf
        exact Real.exp_zero
      calc C * (1 + L * τ) * Real.exp (L * T₀) * (δ * Real.exp (-L * T₀) / (1 + L * τ))
          = C * δ * (Real.exp (L * T₀) * Real.exp (-L * T₀)) *
              ((1 + L * τ) / (1 + L * τ)) := by ring
        _ = C * δ := by rw [hexp_cancel, div_self h1Lτ_pos.ne', mul_one, mul_one]
    have hmul_le : C * (1 + L * τ) * Real.exp (L * T₀) * ‖x - x₀‖ ≤ C * δ := by
      calc C * (1 + L * τ) * Real.exp (L * T₀) * ‖x - x₀‖
          ≤ C * (1 + L * τ) * Real.exp (L * T₀) *
              (δ * Real.exp (-L * T₀) / (1 + L * τ)) := by gcongr
        _ = C * δ := hprod_eq
    dsimp [c_bar, T₀]
    linarith
  obtain ⟨ρ, hρ_pos, L_lip, hL_lip_pos, hlip_c⟩ :=
    exists_lipschitz_minTime_of_le hτ hf hKne hKcomp hP hdelay hc_bar_nonneg
  let r : ℝ := min r₀ (ρ / 2)
  have hr_pos : 0 < r := lt_min hr₀_pos (half_pos hρ_pos)
  refine ⟨Real.toNNReal L_lip, s ∩ Metric.ball x₀ r,
    inter_mem_nhdsWithin s (Metric.ball_mem_nhds x₀ hr_pos), ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  rw [Real.coe_toNNReal L_lip hL_lip_pos.le, Real.dist_eq, dist_eq_norm]
  have hx₁_r₀ : dist x₁ x₀ < r₀ := (Metric.mem_ball.mp hx₁.2).trans_le (min_le_left _ _)
  have hx₂_r₀ : dist x₂ x₀ < r₀ := (Metric.mem_ball.mp hx₂.2).trans_le (min_le_left _ _)
  have hc₁ : minTime τ f U K x₁ ≤ c_bar := hlocal_bdd x₁ hx₁.1 hx₁_r₀
  have hc₂ : minTime τ f U K x₂ ≤ c_bar := hlocal_bdd x₂ hx₂.1 hx₂_r₀
  have hx₁_ρ : dist x₁ x₀ < ρ / 2 := (Metric.mem_ball.mp hx₁.2).trans_le (min_le_right _ _)
  have hx₂_ρ : dist x₂ x₀ < ρ / 2 := (Metric.mem_ball.mp hx₂.2).trans_le (min_le_right _ _)
  have hdist_12 : ‖x₁ - x₂‖ < ρ := by
    rw [← dist_eq_norm]
    calc dist x₁ x₂ ≤ dist x₁ x₀ + dist x₀ x₂ := dist_triangle x₁ x₀ x₂
      _ = dist x₁ x₀ + dist x₂ x₀ := by rw [dist_comm x₀ x₂]
      _ < ρ / 2 + ρ / 2 := add_lt_add hx₁_ρ hx₂_ρ
      _ = ρ := add_halves ρ
  exact hlip_c x₁ hx₁.1 x₂ hx₂.1 hc₁ hc₂ hdist_12

/-- Continuity of `minTime τ f U K` on `lipReachableSet τ f U K M_bar` under bounded Lipschitz
dynamics `f`, `0 < M_bar`, nonempty compact target `K`, Petrov condition `(μ, σ)`, and delay bound
`τ < μ / (2 * max M M_bar * L)`. -/
theorem continuousOn_minTime {τ M M_bar L μ σ : ℝ} {f : E → F → E} {U : Set F} {K : Set E}
    (hτ : 0 ≤ τ) (hM_bar : 0 < M_bar) (hf : IsBoundedLipschitzDynamics f U M L)
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hP : HasPetrovCondition f U K μ σ)
    (hdelay : τ < μ / (2 * max M M_bar * L)) :
    ContinuousOn (minTime τ f U K) (lipReachableSet τ f U K M_bar) :=
  (locallyLipschitzOn_minTime hτ hM_bar hf hKne hKcomp hP hdelay).continuousOn

/-- Local Lipschitz continuity of `minTime τ f U K` on `lipReachableSet τ f U K M_bar` under
`M ≤ M_bar` and delay bound `τ < μ / (2 * M_bar * L)`. -/
theorem locallyLipschitzOn_minTime_of_le {τ M M_bar L μ σ : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} (hτ : 0 ≤ τ) (hM_bar : M ≤ M_bar) (hf : IsBoundedLipschitzDynamics f U M L)
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hP : HasPetrovCondition f U K μ σ)
    (hdelay : τ < μ / (2 * M_bar * L)) :
    LocallyLipschitzOn (lipReachableSet τ f U K M_bar) (minTime τ f U K) :=
  locallyLipschitzOn_minTime hτ (hf.M_pos.trans_le hM_bar) hf hKne hKcomp hP
    (by rwa [max_eq_right hM_bar])

/-- Local Lipschitz continuity of `minTime τ f U K` on `lipReachableSet τ f U K (3 * M)` under
delay bound `τ < μ / (6 * M * L)`. -/
theorem locallyLipschitzOn_minTime_three_mul {τ M L μ σ : ℝ} {f : E → F → E} {U : Set F}
    {K : Set E} (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L)
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hP : HasPetrovCondition f U K μ σ)
    (hdelay : τ < μ / (6 * M * L)) :
    LocallyLipschitzOn (lipReachableSet τ f U K (3 * M)) (minTime τ f U K) :=
  locallyLipschitzOn_minTime_of_le hτ (by linarith [hf.M_pos]) hf hKne hKcomp hP
    (by rwa [show 2 * (3 * M) * L = 6 * M * L by ring])

/-- Open-ball containment in `lipReachableSet τ f U K M_bar` relative to
`lipHistorySet τ E M_bar`: under bounded Lipschitz dynamics `f`, `0 < M_bar`, nonempty compact
target `K`, Petrov condition `(μ, σ)`, and delay bound `τ < μ / (2 * max M M_bar * L)`, every
`x₀ ∈ lipReachableSet τ f U K M_bar` admits `r > 0` such that
`Metric.ball x₀ r ∩ lipHistorySet τ E M_bar ⊆ lipReachableSet τ f U K M_bar`. -/
theorem exists_ball_inter_subset_lipReachableSet {τ M M_bar L μ σ : ℝ} {f : E → F → E}
    {U : Set F} {K : Set E} (hτ : 0 ≤ τ) (hM_bar : 0 < M_bar)
    (hf : IsBoundedLipschitzDynamics f U M L) (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hP : HasPetrovCondition f U K μ σ) (hdelay : τ < μ / (2 * max M M_bar * L)) :
    ∀ x₀ ∈ lipReachableSet τ f U K M_bar,
      ∃ r > 0, Metric.ball x₀ r ∩ lipHistorySet τ E M_bar ⊆ lipReachableSet τ f U K M_bar := by
  have hM_max_pos : 0 < max M M_bar := lt_max_of_lt_right hM_bar
  have hden_pos : 0 < 2 * max M M_bar * L := mul_pos (mul_pos two_pos hM_max_pos) hf.L_pos
  have hdelay' : τ < μ / (2 * max M (max M M_bar) * L) := by
    rw [← max_assoc, max_self, lt_div_iff₀ hden_pos]
    exact (lt_div_iff₀ hden_pos).mp hdelay
  obtain ⟨δ, hδ_pos, C, hC_pos, hcol⟩ :=
    exists_collar_minTime_bound hτ hf hKne hKcomp hP hdelay'
  have hL_pos : 0 < L := hf.L_pos
  have h1Lτ_pos : 0 < 1 + L * τ := by positivity
  intro x₀ hx₀
  let r : ℝ := δ * Real.exp (-L * (minTime τ f U K x₀ + 1)) / (1 + L * τ)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr_pos, fun x hx ↦ ?_⟩
  have hdist : ‖x - x₀‖ < r := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hx.1
  exact (minTime_asym_step_of_collar hτ hf hKcomp.isClosed hC_pos hcol hx.2
    (mem_lipReachableSet_iff.mp hx₀).1 hdist).1

/-- Relative openness of `lipReachableSet τ f U K M_bar` inside `lipHistorySet τ E M_bar`
under bounded Lipschitz dynamics `f`, `0 < M_bar`, nonempty compact target `K`, Petrov condition
`(μ, σ)`, and delay bound `τ < μ / (2 * max M M_bar * L)`. -/
theorem isOpen_lipReachableSet {τ M M_bar L μ σ : ℝ} {f : E → F → E} {U : Set F} {K : Set E}
    (hτ : 0 ≤ τ) (hM_bar : 0 < M_bar) (hf : IsBoundedLipschitzDynamics f U M L)
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hP : HasPetrovCondition f U K μ σ)
    (hdelay : τ < μ / (2 * max M M_bar * L)) :
    IsOpen ((Subtype.val : lipHistorySet τ E M_bar → C(Set.Icc (-τ) 0, E)) ⁻¹'
      lipReachableSet τ f U K M_bar) := by
  rw [Metric.isOpen_iff]
  intro x₀ hx₀
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    exists_ball_inter_subset_lipReachableSet hτ hM_bar hf hKne hKcomp hP hdelay x₀.1 hx₀
  refine ⟨r, hr_pos, fun x hx ↦ ?_⟩
  exact hr_sub ⟨Metric.mem_ball.mpr (Metric.mem_ball.mp hx), x.2⟩

/-- Relative openness of `lipReachableSet τ f U K M_bar` in `lipHistorySet τ E M_bar` and
local Lipschitz continuity of `minTime τ f U K` on `lipReachableSet τ f U K M_bar` under bounded
Lipschitz dynamics `f`, `0 < M_bar`, nonempty compact target `K`, Petrov condition `(μ, σ)`, and
delay bound `τ < μ / (2 * max M M_bar * L)`. -/
theorem isOpen_and_locallyLipschitzOn_minTime {τ M M_bar L μ σ : ℝ} {f : E → F → E}
    {U : Set F} {K : Set E} (hτ : 0 ≤ τ) (hM_bar : 0 < M_bar)
    (hf : IsBoundedLipschitzDynamics f U M L) (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hP : HasPetrovCondition f U K μ σ) (hdelay : τ < μ / (2 * max M M_bar * L)) :
    IsOpen ((Subtype.val : lipHistorySet τ E M_bar → C(Set.Icc (-τ) 0, E)) ⁻¹'
      lipReachableSet τ f U K M_bar) ∧
      LocallyLipschitzOn (lipReachableSet τ f U K M_bar) (minTime τ f U K) :=
  ⟨isOpen_lipReachableSet hτ hM_bar hf hKne hKcomp hP hdelay,
    locallyLipschitzOn_minTime hτ hM_bar hf hKne hKcomp hP hdelay⟩

/-- Relative openness of `lipReachableSet τ f U K (max M M_bar)` in
`lipHistorySet τ E (max M M_bar)` and local Lipschitz continuity of `minTime τ f U K` on
`lipReachableSet τ f U K (max M M_bar)` for arbitrary `M_bar > 0` under delay bound
`τ < μ / (2 * max M M_bar * L)`. -/
theorem isOpen_and_locallyLipschitzOn_minTime_max {τ M M_bar L μ σ : ℝ} {f : E → F → E}
    {U : Set F} {K : Set E} (hτ : 0 ≤ τ) (hM_bar : 0 < M_bar)
    (hf : IsBoundedLipschitzDynamics f U M L) (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hP : HasPetrovCondition f U K μ σ) (hdelay : τ < μ / (2 * max M M_bar * L)) :
    let M_star := max M M_bar
    IsOpen ((Subtype.val : lipHistorySet τ E M_star → C(Set.Icc (-τ) 0, E)) ⁻¹'
      lipReachableSet τ f U K M_star) ∧
      LocallyLipschitzOn (lipReachableSet τ f U K M_star) (minTime τ f U K) := by
  dsimp only
  have hM_star_pos : 0 < max M M_bar := lt_max_of_lt_right hM_bar
  have hmax_idem : max M (max M M_bar) = max M M_bar := by
    rw [← max_assoc, max_self]
  exact isOpen_and_locallyLipschitzOn_minTime hτ hM_star_pos hf hKne hKcomp hP
    (by rwa [hmax_idem])

/-- Relative openness of `lipReachableSet τ f U K (3 * M)` in
`lipHistorySet τ E (3 * M)` and local Lipschitz continuity of `minTime τ f U K` on
`lipReachableSet τ f U K (3 * M)` under delay bound `τ < μ / (6 * M * L)`. -/
theorem isOpen_and_locallyLipschitzOn_minTime_three_mul {τ M L μ σ : ℝ} {f : E → F → E}
    {U : Set F} {K : Set E} (hτ : 0 ≤ τ) (hf : IsBoundedLipschitzDynamics f U M L)
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hP : HasPetrovCondition f U K μ σ)
    (hdelay : τ < μ / (6 * M * L)) :
    IsOpen ((Subtype.val : lipHistorySet τ E (3 * M) → C(Set.Icc (-τ) 0, E)) ⁻¹'
      lipReachableSet τ f U K (3 * M)) ∧
      LocallyLipschitzOn (lipReachableSet τ f U K (3 * M)) (minTime τ f U K) :=
  isOpen_and_locallyLipschitzOn_minTime hτ (by linarith [hf.M_pos]) hf hKne hKcomp hP
    (by rwa [max_eq_right (by linarith [hf.M_pos] : M ≤ 3 * M),
      show 2 * (3 * M) * L = 6 * M * L by ring])

end LocalLipschitz

end Papers.arxiv_2304_13569
