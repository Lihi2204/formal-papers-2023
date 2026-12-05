module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Moya, Guang Lin, Tianqiao Zhao,
   Meng Yue, and Amirhossein Mollaali, "On Approximating the Dynamic Response of Synchronous
   Generators via Operator Learning: A Step Towards Building Deep Operator-based Power Grid
   Simulators", arXiv:2301.12538 (v1), https://arxiv.org/abs/2301.12538. Original paper
   copyright (c) 2023-2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2301_12538.ErrorAnalysis
public import Papers.arxiv_2301_12538.SynchronousGenerator

/-!
# Section 4.3 Statement Discrepancies, Repaired Bounds, and Synchronous Generator Witnesses

This module formalizes under standard Lean axioms:

1. **Repaired Section 4.3 error and approximation theorems**:
   - `cumulative_error_bound_with_solver`: cumulative error bound for the residual DeepONet
     numerical scheme incorporating baseline solver discrepancy `δApprox` alongside input
     discretization error `maxStepInputError P L κ` and residual network error `ε`.
   - `exists_residual_nn_approx_compact_with_step`: multi-output Cybenko universal approximation
     on compact sets `K ⊆ EuclideanSpace ℝ (Fin (nx + m * ny + np + 1))` when the step size `h_n`
     is included among the network inputs.
2. **Compiling counterexamples to unguarded statements in Section 4.3 (`arXiv:2301.12538v1`)**:
   - `erratum_global_uat_counterexample`: refutes global universal approximation of
     `φ(z, yFlat, lam) = [G - G_approx](z, yFlat, lam)(h_n)` over all of
     `EuclideanSpace ℝ (Fin (nx + m * ny + np))` by a single-hidden-layer `Real.sigmoid` network
     on the globally Lipschitz linear ODE `x'(t) = x(t)`, `f_approx = 0`.
   - `erratum_step_size_omission_counterexample`: refutes uniform approximation across non-uniform
     partitions `h_n ∈ (0, h]` by any step-size-independent network `G_eps(z, yFlat, lam)` on the
     constant-field ODE `x'(t) = 1`, `f_approx = 0`.
   - `erratum_solver_error_counterexample`: refutes the `δApprox = 0` cumulative error bound when
     the baseline solver `approxStepOp` differs from the exact approximate-model flow
     `approxModelLocalOp`, even when the residual DeepONet achieves zero residual error (`ε = 0`).
3. **End-to-end specialization to Section 6 synchronous generators**:
   - `clampEuclideanBox`, `boundedTwoAxisVectorField`, `twoAxis_cumulative_error_bound`, and
     `exists_twoAxis_cumulative_error_witness`, specializing `cumulative_error_bound_of_ode_lip`
     to the four-state two-axis synchronous generator `witnessGenerator`, infinite-bus network
     `witnessInfiniteBus`, equilibrium state `witnessEquilibriumState ∈ generatorStateBox`, and
     `β = 1 / 2` damped approximate generator `dampedApproxGenerator witnessGenerator (1 / 2)`.

## Main declarations

- **Repaired Section 4.3 theorems**: `cumulative_error_bound_with_solver`,
  `exists_residual_nn_approx_compact_with_step`.
- **Compiling Section 4.3 counterexamples**: `erratum_global_uat_counterexample`,
  `erratum_step_size_omission_counterexample`, `erratum_solver_error_counterexample`.
- **Section 6 synchronous generator specialization & witness**: `clampEuclideanBox`,
  `boundedTwoAxisVectorField`, `twoAxis_cumulative_error_bound`,
  `exists_twoAxis_cumulative_error_witness`.

## Source correspondence

- Section 4.3 (`residual.tex`, `arXiv:2301.12538v1`):
  - `erratum_global_uat_counterexample`: counterexample to Eq. (7) without compact domain
    restriction.
  - `erratum_step_size_omission_counterexample` and `exists_residual_nn_approx_compact_with_step`:
    counterexample and step-size-aware repair for variable step sizes `h_n ∈ (0, h]`.
  - `erratum_solver_error_counterexample` and `cumulative_error_bound_with_solver`: counterexample
    and baseline-solver error repair for Algorithm 2 and Theorem 4.4.
- Section 6.1–6.2 (`numerical-experiments.tex`): `twoAxis_cumulative_error_bound`,
  `exists_twoAxis_cumulative_error_witness`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical statements and citations.
-/

@[expose] public section

namespace Papers.arxiv_2301_12538

/-! ### 1. Repaired Section 4.3 Error and Universal Approximation Theorems -/

section RepairedErrorAnalysis

variable {nx ny np : ℕ}

private lemma deepONetScheme_congr_lt {nx : ℕ}
    (s₁ s₂ : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (x₀ : EuclideanSpace ℝ (Fin nx)) {M : ℕ}
    (hcongr : ∀ n < M, ∀ z, s₁ n z = s₂ n z) :
    ∀ k ≤ M, deepONetScheme s₁ x₀ k = deepONetScheme s₂ x₀ k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [deepONetScheme_succ, deepONetScheme_succ,
      deepONetScheme_congr_lt s₁ s₂ x₀ hcongr k (Nat.le_of_succ_le hk), hcongr k hk]

/-- Repaired cumulative error bound for the residual DeepONet numerical scheme incorporating
baseline solver error `‖Φ_approx n z - Φ_exact_approx n z‖ ≤ δApprox` alongside input
discretization error and residual network approximation error `ε`. -/
theorem cumulative_error_bound_with_solver
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {T h L : ℝ} (P : TimePartition T h) (hL : 0 < L)
    (x₀ : EuclideanSpace ℝ (Fin nx)) (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np))
    (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hf_lip_x : ∀ x₁ x₂ y', ‖f x₁ y' lam - f x₂ y' lam‖ ≤ L * ‖x₁ - x₂‖)
    (hf_lip_y : ∀ x y₁ y₂, ‖f x y₁ lam - f x y₂ lam‖ ≤ L * ‖y₁ - y₂‖)
    (yLocal : Fin P.numSteps → ℝ → EuclideanSpace ℝ (Fin ny))
    (hyLocal_cont : ∀ n : Fin P.numSteps, ContinuousOn (yLocal n) (Set.Icc 0 (P.stepSize n)))
    (κ : Fin P.numSteps → ℝ) (hκ_nonneg : ∀ n : Fin P.numSteps, 0 ≤ κ n)
    (hy_approx : ∀ n : Fin P.numSteps, ∀ s ∈ Set.Icc 0 (P.stepSize n),
      ‖y (P.node n.castSucc + s) - yLocal n s‖ ≤ κ n)
    (Φ : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (hΦ_step : ∀ n : Fin P.numSteps, ∀ z,
      Φ n.val z = localSolutionOp f (P.stepSize n) z (yLocal n) lam (P.stepSize n))
    {LΦ δApprox ε : ℝ} (hLΦ : 0 < LΦ) (hδ : 0 ≤ δApprox) (hε : 0 ≤ ε)
    (hΦ_lip : ∀ n : Fin P.numSteps, ∀ z₁ z₂, ‖Φ n.val z₁ - Φ n.val z₂‖ ≤ LΦ * ‖z₁ - z₂‖)
    (Φ_exact_approx Φ_approx R : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (hsolver : ∀ n : Fin P.numSteps, ∀ z,
      ‖Φ_approx n.val z - Φ_exact_approx n.val z‖ ≤ δApprox)
    (hres : ∀ n : Fin P.numSteps, ∀ z,
      ‖R n.val z - (Φ n.val z - Φ_exact_approx n.val z)‖ ≤ ε)
    (xHat : ℕ → EuclideanSpace ℝ (Fin nx))
    (hxHat₀ : xHat 0 = x₀)
    (hxHat_step : ∀ n : Fin P.numSteps,
      xHat (n.val + 1) = Φ_approx n.val (xHat n.val) + R n.val (xHat n.val))
    (k : Fin (P.numSteps + 1)) :
    let r := Real.exp (L * h);
    ‖solutionOp f T x₀ y lam (P.node k) - xHat k.val‖ ≤
      (1 - r ^ k.val) / (1 - r) * maxStepInputError P L κ +
        (∑ j ∈ Finset.range k.val, LΦ ^ j) * (ε + δApprox) := by
  intro r
  let xTilde : ℕ → EuclideanSpace ℝ (Fin nx) := deepONetScheme Φ x₀
  have hxTilde_fin_step : ∀ n : Fin P.numSteps,
      xTilde n.succ.val =
        localSolutionOp f (P.stepSize n) (xTilde n.castSucc.val) (yLocal n) lam
          (P.stepSize n) := fun n ↦ by
    simp only [xTilde, Fin.val_succ, Fin.val_castSucc, deepONetScheme_succ]
    exact hΦ_step n (deepONetScheme Φ x₀ n.val)
  have h1 := input_discretization_error_bound f P hL x₀ y lam hy_cont hf_lip_x hf_lip_y
    yLocal hyLocal_cont κ hκ_nonneg hy_approx (fun j : Fin (P.numSteps + 1) ↦ xTilde j.val)
    rfl hxTilde_fin_step k
  let Φ' : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) :=
    fun n z ↦ if hn : n < P.numSteps then Φ n z else 0
  let Φ_exact' : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) :=
    fun n z ↦ if hn : n < P.numSteps then Φ_exact_approx n z else 0
  let Φ_approx' : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) :=
    fun n z ↦ if hn : n < P.numSteps then Φ_approx n z else 0
  let R' : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) :=
    fun n z ↦ if hn : n < P.numSteps then R n z else 0
  let xTilde' := deepONetScheme Φ' x₀
  let xHat' := deepONetScheme (fun n z ↦ Φ_approx' n z + R' n z) x₀
  have hΦ'_lip : ∀ n : ℕ, ∀ z₁ z₂, ‖Φ' n z₁ - Φ' n z₂‖ ≤ LΦ * ‖z₁ - z₂‖ := fun n z₁ z₂ ↦ by
    by_cases hn : n < P.numSteps
    · simp only [Φ', hn, ↓reduceDIte]; exact hΦ_lip ⟨n, hn⟩ z₁ z₂
    · simp only [Φ', hn, ↓reduceDIte, sub_self, norm_zero]
      exact mul_nonneg hLΦ.le (norm_nonneg _)
  have hsolver' : ∀ n : ℕ, ∀ z, ‖Φ_approx' n z - Φ_exact' n z‖ ≤ δApprox := fun n z ↦ by
    by_cases hn : n < P.numSteps
    · simp only [Φ_approx', Φ_exact', hn, ↓reduceDIte]; exact hsolver ⟨n, hn⟩ z
    · simp only [Φ_approx', Φ_exact', hn, ↓reduceDIte, sub_self, norm_zero]; exact hδ
  have hres' : ∀ n : ℕ, ∀ z, ‖R' n z - (Φ' n z - Φ_exact' n z)‖ ≤ ε := fun n z ↦ by
    by_cases hn : n < P.numSteps
    · simp only [R', Φ', Φ_exact', hn, ↓reduceDIte]; exact hres ⟨n, hn⟩ z
    · simp only [R', Φ', Φ_exact', hn, ↓reduceDIte, sub_self, norm_zero]; exact hε
  have h2' := residual_scheme_error_bound_with_solver Φ' Φ_exact' Φ_approx' R' hLΦ.le
    hΦ'_lip hsolver' hres' xTilde' xHat' rfl (fun _ ↦ rfl) (fun _ ↦ rfl) k.val
  have hk_le : k.val ≤ P.numSteps := Nat.lt_succ_iff.mp k.isLt
  have hxTilde_eq : xTilde' k.val = xTilde k.val :=
    deepONetScheme_congr_lt Φ' Φ x₀ (fun n hn z ↦ by simp [Φ', hn]) k.val hk_le
  have hxHat_eq : xHat' k.val = xHat k.val := by
    have hrec : ∀ j ≤ P.numSteps, xHat' j = xHat j := by
      intro j
      induction j with
      | zero => intro _; exact hxHat₀.symm
      | succ j ih =>
        intro hj
        have hjlt : j < P.numSteps := hj
        have hprev : xHat' j = xHat j := ih (Nat.le_of_succ_le hj)
        have hstep_j := hxHat_step ⟨j, hjlt⟩
        simp only [xHat', deepONetScheme_succ, Φ_approx', R', hjlt, ↓reduceDIte, hprev]
        exact hstep_j.symm
    exact hrec k.val hk_le
  rw [hxTilde_eq, hxHat_eq] at h2'
  have htri : ‖solutionOp f T x₀ y lam (P.node k) - xHat k.val‖ ≤
      ‖solutionOp f T x₀ y lam (P.node k) - xTilde k.val‖ +
        ‖xHat k.val - xTilde k.val‖ := by
    rw [norm_sub_rev (xHat k.val) (xTilde k.val)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  exact htri.trans (add_le_add h1 h2')

private lemma localFlowMap_sub_eq_integral {nx ny np : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {h L : ℝ} (hh : 0 ≤ h) (z : EuclideanSpace ℝ (Fin nx))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hF_cont : ContinuousOn (fun r : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f r.2 (yLocal r.1) lam)
      (Set.Icc 0 h ×ˢ Set.univ))
    (hf_lip_x : ∀ x₁ x₂ y' lam', ‖f x₁ y' lam' - f x₂ y' lam'‖ ≤ L * ‖x₁ - x₂‖)
    {τ τ₀ : ℝ} (hτ : τ ∈ Set.Icc 0 h) (hτ₀ : τ₀ ∈ Set.Icc 0 h) :
    localFlowMap f h z yLocal lam τ - localFlowMap f h z yLocal lam τ₀ =
      ∫ s in τ₀..τ, f (localFlowMap f h z yLocal lam s) (yLocal s) lam := by
  let F : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) :=
    fun s w ↦ f w (yLocal s) lam
  have hlip : ∀ s ∈ Set.Icc 0 h, ∀ w₁ w₂, ‖F s w₁ - F s w₂‖ ≤ L * ‖w₁ - w₂‖ :=
    fun _ _ w₁ w₂ ↦ hf_lip_x w₁ w₂ _ _
  have hint1 := localSolutionOp_eq_integral f hh z yLocal lam hF_cont hlip hτ
  have hint0 := localSolutionOp_eq_integral f hh z yLocal lam hF_cont hlip hτ₀
  have hflow_on : ContinuousOn (fun s : ℝ ↦ localFlowMap f h z yLocal lam s) (Set.Icc 0 h) :=
    continuousOn_localSolutionOp f hh z yLocal lam hF_cont hlip
  have hcomp : ContinuousOn (fun s : ℝ ↦ F s (localFlowMap f h z yLocal lam s)) (Set.Icc 0 h) :=
    hF_cont.comp (continuousOn_id.prodMk hflow_on) fun s hs ↦ ⟨hs, Set.mem_univ _⟩
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ F s (localFlowMap f h z yLocal lam s))
      MeasureTheory.volume 0 τ₀ :=
    (hcomp.mono (Set.uIcc_subset_Icc ⟨le_rfl, hh⟩ hτ₀)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ F s (localFlowMap f h z yLocal lam s))
      MeasureTheory.volume τ₀ τ :=
    (hcomp.mono (Set.uIcc_subset_Icc hτ₀ hτ)).intervalIntegrable
  have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  change localSolutionOp f h z yLocal lam τ - localSolutionOp f h z yLocal lam τ₀ =
    ∫ s in τ₀..τ, F s (localFlowMap f h z yLocal lam s)
  rw [hint1, hint0]
  change (z + ∫ s in (0 : ℝ)..τ, F s (localFlowMap f h z yLocal lam s)) -
    (z + ∫ s in (0 : ℝ)..τ₀, F s (localFlowMap f h z yLocal lam s)) =
    ∫ s in τ₀..τ, F s (localFlowMap f h z yLocal lam s)
  rw [← hadj]
  abel

private lemma localFlowMap_sub_const_norm_le {nx ny np : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {h L Mf : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hMf : 0 ≤ Mf)
    (hf_lip_x : ∀ x₁ x₂ y' lam', ‖f x₁ y' lam' - f x₂ y' lam'‖ ≤ L * ‖x₁ - x₂‖)
    (z z₀ : EuclideanSpace ℝ (Fin nx))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (hF : ContinuousOn (fun r : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f r.2 (y r.1) lam)
      (Set.Icc 0 h ×ˢ Set.univ))
    (hz : ‖z - z₀‖ ≤ 1)
    (hy : ∀ t ∈ Set.Icc 0 h, ‖f z₀ (y t) lam‖ ≤ Mf)
    {s : ℝ} (hs : s ∈ Set.Icc 0 h) :
    ‖localFlowMap f h z y lam s - z₀‖ ≤ gronwallBound 1 L Mf h := by
  have hγ_cont : ContinuousOn (localFlowMap f h z y lam) (Set.Icc 0 h) :=
    continuousOn_localSolutionOp f hh z y lam hF (fun _ _ w₁ w₂ ↦ hf_lip_x w₁ w₂ _ _)
  have hderiv : ∀ t ∈ Set.Ico 0 h,
      HasDerivWithinAt (fun u ↦ localFlowMap f h z y lam u - z₀)
        (f (localFlowMap f h z y lam t) (y t) lam) (Set.Ici t) t := fun t ht ↦ by
    have hnhds : Set.Icc 0 h ∈ nhdsWithin t (Set.Ici t) :=
      mem_nhdsWithin.mpr ⟨Set.Iio h, isOpen_Iio, ht.2, fun u hu ↦ ⟨ht.1.trans hu.2, hu.1.le⟩⟩
    exact ((hasDerivWithinAt_localSolutionOp f hh z y lam hF
      (fun _ _ w₁ w₂ ↦ hf_lip_x w₁ w₂ _ _)
      (Set.Ico_subset_Icc_self ht)).sub_const z₀).mono_of_mem_nhdsWithin hnhds
  have hbound : ∀ t ∈ Set.Ico 0 h,
      ‖f (localFlowMap f h z y lam t) (y t) lam‖ ≤
        L * ‖localFlowMap f h z y lam t - z₀‖ + Mf := fun t ht ↦ by
    have hl := hf_lip_x (localFlowMap f h z y lam t) z₀ (y t) lam
    have hf := hy t (Set.Ico_subset_Icc_self ht)
    have ha := norm_add_le
      (f (localFlowMap f h z y lam t) (y t) lam - f z₀ (y t) lam) (f z₀ (y t) lam)
    rw [sub_add_cancel] at ha
    linarith only [ha, hl, hf]
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (hγ_cont.sub continuousOn_const) hderiv le_rfl hbound s hs
  rw [sub_zero] at hgr
  have hinit : ‖(fun u ↦ localFlowMap f h z y lam u - z₀) 0‖ ≤ 1 := by
    simpa [localFlowMap_zero f h hh] using hz
  have hgr_1 :
      gronwallBound ‖(fun u ↦ localFlowMap f h z y lam u - z₀) 0‖ L Mf s ≤
        gronwallBound 1 L Mf h := by
    by_cases hL0 : L = 0
    · simp only [hL0, gronwallBound_K0]
      nlinarith only [hinit, hs.1, hs.2, hMf]
    · have hpos_L : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
      rw [gronwallBound_of_K_ne_0 hL0, gronwallBound_of_K_ne_0 hL0]
      dsimp only
      have hexp : Real.exp (L * s) ≤ Real.exp (L * h) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL)
      have h0 : 0 ≤ ‖(fun u ↦ localFlowMap f h z y lam u - z₀) 0‖ := norm_nonneg _
      have hexp_pos : 0 ≤ Real.exp (L * s) := (Real.exp_pos _).le
      have hdiv_nn : 0 ≤ Mf / L := div_nonneg hMf hL
      gcongr
  exact hgr.trans hgr_1

private lemma exists_localFlowMap_uniform_norm_bound {nx ny m np : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {h L : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hf_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) ×
        EuclideanSpace ℝ (Fin np) ↦ f q.1 q.2.1 q.2.2))
    (hf_lip_x : ∀ x₁ x₂ y lam, ‖f x₁ y lam - f x₂ y lam‖ ≤ L * ‖x₁ - x₂‖)
    (reconstructY : EuclideanSpace ℝ (Fin (m * ny)) → ℝ → EuclideanSpace ℝ (Fin ny))
    (hrec_cont : Continuous (Function.uncurry reconstructY))
    (p₀ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (m * ny)) ×
      EuclideanSpace ℝ (Fin np)) :
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ Metric.closedBall p₀ 1, ∀ s ∈ Set.Icc 0 h,
      ‖f (localFlowMap f h p.1 (reconstructY p.2.1) p.2.2 s)
        (reconstructY p.2.1 s) p.2.2‖ ≤ M := by
  have hF_cont : ∀ q : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (m * ny)) ×
      EuclideanSpace ℝ (Fin np),
      ContinuousOn (fun r : ℝ × EuclideanSpace ℝ (Fin nx) ↦
        f r.2 (reconstructY q.2.1 r.1) q.2.2) (Set.Icc 0 h ×ˢ Set.univ) := fun q ↦
    (hf_cont.comp (continuous_snd.prodMk
      ((hrec_cont.comp (continuous_const.prodMk continuous_fst)).prodMk
        continuous_const))).continuousOn
  have hK0_compact : IsCompact
      ((Metric.closedBall p₀ 1).image (fun p ↦ p.2.1) ×ˢ Set.Icc (0 : ℝ) h) :=
    ((isCompact_closedBall p₀ 1).image (continuous_fst.comp continuous_snd)).prod isCompact_Icc
  obtain ⟨By, hBy⟩ :=
    (hK0_compact.image hrec_cont).isBounded.subset_closedBall 0
  have hBy_bound : ∀ p ∈ Metric.closedBall p₀ 1, ∀ s ∈ Set.Icc 0 h,
      ‖reconstructY p.2.1 s‖ ≤ By := fun p hp s hs ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hBy ⟨(p.2.1, s), ⟨⟨p, hp, rfl⟩, hs⟩, rfl⟩
  have hKin_compact : IsCompact (Metric.closedBall p₀.1 1 ×ˢ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin ny)) By ×ˢ Metric.closedBall p₀.2.2 1)) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨Mf_raw, hMf_raw⟩ :=
    (hKin_compact.image hf_cont).isBounded.subset_closedBall 0
  let Mf := max Mf_raw 0
  have hMf_nn : 0 ≤ Mf := le_max_right _ _
  let Rstate := gronwallBound 1 L Mf h + ‖p₀.1‖
  have hKfull_compact : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin nx)) Rstate ×ˢ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin ny)) By ×ˢ Metric.closedBall p₀.2.2 1)) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨Mraw, hMraw⟩ :=
    (hKfull_compact.image hf_cont).isBounded.subset_closedBall 0
  refine ⟨max Mraw 0 + 1, by positivity, fun p hp s hs ↦ ?_⟩
  have hz1 : ‖p.1 - p₀.1‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using (le_max_left _ _).trans hp
  have hlam1 : ‖p.2.2 - p₀.2.2‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using
      ((le_max_right _ _).trans (le_max_right _ _)).trans hp
  have hy_mem : ∀ q ∈ Metric.closedBall p₀ 1, ∀ t ∈ Set.Icc 0 h,
      reconstructY q.2.1 t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin ny)) By :=
    fun q hq t ht ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hBy_bound q hq t ht
  have hsub := localFlowMap_sub_const_norm_le f hh hL hMf_nn hf_lip_x p.1 p₀.1
    (reconstructY p.2.1) p.2.2 (hF_cont p) hz1
    (fun t ht ↦ by
      have hm := hMf_raw ⟨(p₀.1, reconstructY p.2.1 t, p.2.2),
        ⟨Metric.mem_closedBall_self zero_le_one, hy_mem p hp t ht,
         by simpa [Metric.mem_closedBall, dist_eq_norm] using hlam1⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hm.trans (le_max_left _ _)) hs
  have hγ_mem : localFlowMap f h p.1 (reconstructY p.2.1) p.2.2 s ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin nx)) Rstate := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri := norm_add_le
      (localFlowMap f h p.1 (reconstructY p.2.1) p.2.2 s - p₀.1) p₀.1
    rw [sub_add_cancel] at htri
    linarith only [htri, hsub]
  have hm := hMraw ⟨(localFlowMap f h p.1 (reconstructY p.2.1) p.2.2 s,
      reconstructY p.2.1 s, p.2.2),
    ⟨hγ_mem, hy_mem p hp s hs,
     by simpa [Metric.mem_closedBall, dist_eq_norm] using hlam1⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hm
  exact hm.trans ((le_max_left Mraw 0).trans (by linarith only))

private lemma continuousOn_localFlowMap_full {nx ny m np : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {h L : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hf_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) ×
        EuclideanSpace ℝ (Fin np) ↦ f q.1 q.2.1 q.2.2))
    (hf_lip_x : ∀ x₁ x₂ y lam, ‖f x₁ y lam - f x₂ y lam‖ ≤ L * ‖x₁ - x₂‖)
    (reconstructY : EuclideanSpace ℝ (Fin (m * ny)) → ℝ → EuclideanSpace ℝ (Fin ny))
    (hrec_cont : Continuous (Function.uncurry reconstructY)) :
    ContinuousOn
      (fun q : (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (m * ny)) ×
          EuclideanSpace ℝ (Fin np)) × ℝ ↦
        localFlowMap f h q.1.1 (reconstructY q.1.2.1) q.1.2.2 q.2)
      (Set.univ ×ˢ Set.Icc 0 h) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨p₀, τ₀⟩ ⟨_, hτ₀⟩ ε hε
  obtain ⟨M, hM_pos, hM_bound⟩ := exists_localFlowMap_uniform_norm_bound
    f hh hL hf_cont hf_lip_x reconstructY hrec_cont p₀
  have hcont_at := (continuous_localSolutionOp_param f hτ₀.1 hL hf_cont hf_lip_x
    reconstructY hrec_cont).continuousAt (x := p₀)
  rw [Metric.continuousAt_iff] at hcont_at
  obtain ⟨δp, hδp_pos, hdp⟩ := hcont_at (ε / 2) (half_pos hε)
  let δ := min 1 (min δp (ε / (2 * M)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδp_pos (div_pos hε (by positivity)))
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨p, τ⟩ ⟨_, hτ⟩ hdist
  have hp_dist : dist p p₀ < δ := (le_max_left _ _).trans_lt hdist
  have hτ_dist : dist τ τ₀ < δ := (le_max_right _ _).trans_lt hdist
  have hp_ball1 : p ∈ Metric.closedBall p₀ 1 :=
    Metric.mem_closedBall.mpr (hp_dist.trans_le (min_le_left _ _)).le
  have hp_dp : dist p p₀ < δp := hp_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hτ_eps : dist τ τ₀ < ε / (2 * M) :=
    hτ_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hF_cont : ∀ q : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (m * ny)) ×
      EuclideanSpace ℝ (Fin np),
      ContinuousOn (fun r : ℝ × EuclideanSpace ℝ (Fin nx) ↦
        f r.2 (reconstructY q.2.1 r.1) q.2.2) (Set.Icc 0 h ×ˢ Set.univ) := fun q ↦
    (hf_cont.comp (continuous_snd.prodMk
      ((hrec_cont.comp (continuous_const.prodMk continuous_fst)).prodMk
        continuous_const))).continuousOn
  have htime_diff :
      ‖localFlowMap f h p.1 (reconstructY p.2.1) p.2.2 τ -
        localFlowMap f h p.1 (reconstructY p.2.1) p.2.2 τ₀‖ < ε / 2 := by
    rw [localFlowMap_sub_eq_integral f hh p.1 (reconstructY p.2.1) p.2.2
      (hF_cont p) hf_lip_x hτ hτ₀]
    have hnorm_int : ‖∫ s in τ₀..τ,
        f (localFlowMap f h p.1 (reconstructY p.2.1) p.2.2 s)
          (reconstructY p.2.1 s) p.2.2‖ ≤ M * |τ - τ₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
        hM_bound p hp_ball1 s (Set.uIcc_subset_Icc hτ₀ hτ (Set.uIoc_subset_uIcc hs))
    have hmul_lt : M * |τ - τ₀| < M * (ε / (2 * M)) :=
      mul_lt_mul_of_pos_left (by simpa [Real.dist_eq] using hτ_eps) hM_pos
    have hrhs : M * (ε / (2 * M)) = ε / 2 := by field_simp [hM_pos.ne']
    exact hnorm_int.trans_lt (hmul_lt.trans_eq hrhs)
  have hparam_diff :
      ‖localFlowMap f h p.1 (reconstructY p.2.1) p.2.2 τ₀ -
        localFlowMap f h p₀.1 (reconstructY p₀.2.1) p₀.2.2 τ₀‖ < ε / 2 := by
    have h1 := localSolutionOp_eq_flowMap f hτ₀ p.1 (reconstructY p.2.1) p.2.2
      (hF_cont p) (fun _ _ w₁ w₂ ↦ hf_lip_x w₁ w₂ _ _)
    have h0 := localSolutionOp_eq_flowMap f hτ₀ p₀.1 (reconstructY p₀.2.1) p₀.2.2
      (hF_cont p₀) (fun _ _ w₁ w₂ ↦ hf_lip_x w₁ w₂ _ _)
    have hd := hdp hp_dp
    rw [dist_eq_norm, h1, h0] at hd
    exact hd
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add htime_diff hparam_diff).trans_eq (add_halves ε))

/-- Step-size-aware multi-output Cybenko universal approximation theorem for the residual
operator: when the step size `τ ∈ [0, h]` is included in the branch–trunk input vector on a
compact domain `K ⊆ EuclideanSpace ℝ (Fin (nx + m * ny + np + 1))`, a single-hidden-layer
`Real.sigmoid` network uniformly approximates `localSolutionOp f τ z (reconstructY yFlat) lam τ -`
`localSolutionOp fApprox τ z (reconstructY yFlat) lam τ` within any `ε > 0` across
`(z, yFlat, lam, τ) ∈ K`. -/
theorem exists_residual_nn_approx_compact_with_step {nx ny m np : ℕ}
    (f fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {h L LApprox : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hLApprox : 0 ≤ LApprox)
    (hf_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) ×
        EuclideanSpace ℝ (Fin np) ↦ f q.1 q.2.1 q.2.2))
    (hf_lip_x : ∀ x₁ x₂ y lam, ‖f x₁ y lam - f x₂ y lam‖ ≤ L * ‖x₁ - x₂‖)
    (hfApprox_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) ×
        EuclideanSpace ℝ (Fin np) ↦ fApprox q.1 q.2.1 q.2.2))
    (hfApprox_lip_x : ∀ x₁ x₂ y lam, ‖fApprox x₁ y lam - fApprox x₂ y lam‖ ≤ LApprox * ‖x₁ - x₂‖)
    (reconstructY : EuclideanSpace ℝ (Fin (m * ny)) → ℝ → EuclideanSpace ℝ (Fin ny))
    (hrec_cont : Continuous (Function.uncurry reconstructY))
    {K : Set (EuclideanSpace ℝ (Fin (nx + m * ny + np + 1)))} (hK : IsCompact K)
    (hK_step : ∀ v ∈ K, v ⟨nx + m * ny + np, Nat.lt_succ_self _⟩ ∈ Set.Icc 0 h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin (nx + m * ny + np + 1)) ℝ) (b₁ : Fin N → ℝ)
      (W₂ : Matrix (Fin nx) (Fin N) ℝ) (b₂ : Fin nx → ℝ),
      ∀ v ∈ K,
        let prefixVec : EuclideanSpace ℝ (Fin (nx + m * ny + np)) :=
          WithLp.toLp 2 fun i ↦ v (Fin.castAdd 1 i);
        let p := splitBranchVec (nx := nx) (m := m) (ny := ny) (np := np) prefixVec;
        let τ := v ⟨nx + m * ny + np, Nat.lt_succ_self _⟩;
        let φ := localSolutionOp f τ p.1 (reconstructY p.2.1) p.2.2 τ -
          localSolutionOp fApprox τ p.1 (reconstructY p.2.1) p.2.2 τ;
        ‖evalEuclidVec (d := nx + m * ny + np + 1) (m := nx)
          (singleHiddenLayerVec W₁ b₁ W₂ b₂) Real.sigmoid rfl rfl v - φ‖ < ε := by
  let extMap : EuclideanSpace ℝ (Fin (nx + m * ny + np + 1)) →
      (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin (m * ny)) ×
        EuclideanSpace ℝ (Fin np)) × ℝ := fun v ↦
    (splitBranchVec (nx := nx) (m := m) (ny := ny) (np := np)
      (WithLp.toLp 2 fun i ↦ v (Fin.castAdd 1 i)),
     v ⟨nx + m * ny + np, Nat.lt_succ_self _⟩)
  have hext_cont : Continuous extMap := by
    refine Continuous.prodMk ?_ ((PiLp.continuous_apply 2 _ _).comp continuous_id)
    have hpre : Continuous (fun v : EuclideanSpace ℝ (Fin (nx + m * ny + np + 1)) ↦
        (WithLp.toLp 2 fun i ↦ v (Fin.castAdd 1 i) :
          EuclideanSpace ℝ (Fin (nx + m * ny + np)))) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        (PiLp.continuous_apply 2 _ _).comp continuous_id)
    have hsp : Continuous (splitBranchVec (nx := nx) (m := m) (ny := ny) (np := np)) := by
      refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_) <;>
        exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
          (PiLp.continuous_apply 2 _ _).comp continuous_id)
    exact hsp.comp hpre
  have hflow1 : ContinuousOn
      (fun v : EuclideanSpace ℝ (Fin (nx + m * ny + np + 1)) ↦
        localFlowMap f h (extMap v).1.1 (reconstructY (extMap v).1.2.1)
          (extMap v).1.2.2 (extMap v).2) K :=
    (continuousOn_localFlowMap_full f hh hL hf_cont hf_lip_x reconstructY hrec_cont).comp
      hext_cont.continuousOn fun v hv ↦ ⟨Set.mem_univ _, hK_step v hv⟩
  have hflow2 : ContinuousOn
      (fun v : EuclideanSpace ℝ (Fin (nx + m * ny + np + 1)) ↦
        localFlowMap fApprox h (extMap v).1.1 (reconstructY (extMap v).1.2.1)
          (extMap v).1.2.2 (extMap v).2) K :=
    (continuousOn_localFlowMap_full fApprox hh hLApprox hfApprox_cont hfApprox_lip_x
      reconstructY hrec_cont).comp
      hext_cont.continuousOn fun v hv ↦ ⟨Set.mem_univ _, hK_step v hv⟩
  obtain ⟨N, W₁, b₁, W₂, b₂, happrox⟩ :=
    exists_singleHiddenLayer_sigmoid_vec_approx_compact hK (hflow1.sub hflow2) hε
  refine ⟨N, W₁, b₁, W₂, b₂, fun v hv ↦ ?_⟩
  have hτ := hK_step v hv
  have hF1 : ContinuousOn
      (fun r : ℝ × EuclideanSpace ℝ (Fin nx) ↦
        f r.2 (reconstructY (extMap v).1.2.1 r.1) (extMap v).1.2.2)
      (Set.Icc 0 h ×ˢ Set.univ) :=
    (hf_cont.comp (continuous_snd.prodMk
      ((hrec_cont.comp (continuous_const.prodMk continuous_fst)).prodMk
        continuous_const))).continuousOn
  have hF2 : ContinuousOn
      (fun r : ℝ × EuclideanSpace ℝ (Fin nx) ↦
        fApprox r.2 (reconstructY (extMap v).1.2.1 r.1) (extMap v).1.2.2)
      (Set.Icc 0 h ×ˢ Set.univ) :=
    (hfApprox_cont.comp (continuous_snd.prodMk
      ((hrec_cont.comp (continuous_const.prodMk continuous_fst)).prodMk
        continuous_const))).continuousOn
  have heq1 := localSolutionOp_eq_flowMap f hτ (extMap v).1.1
    (reconstructY (extMap v).1.2.1) (extMap v).1.2.2 hF1 (fun _ _ w₁ w₂ ↦ hf_lip_x w₁ w₂ _ _)
  have heq2 := localSolutionOp_eq_flowMap fApprox hτ (extMap v).1.1
    (reconstructY (extMap v).1.2.1) (extMap v).1.2.2 hF2
    (fun _ _ w₁ w₂ ↦ hfApprox_lip_x w₁ w₂ _ _)
  have hsub := happrox v hv
  dsimp only at hsub ⊢
  rwa [heq1, heq2]

end RepairedErrorAnalysis

/-! ### 2. Compiling Counterexamples for Section 4.3 Statement Discrepancies -/

section Counterexamples

/-- Linear-growth ODE vector field `f(x, y, λ) = x` on `ℝ^1`. -/
def linGrowthField (x _y _lam : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  x

/-- Evaluation formula for `linGrowthField`. -/
@[simp]
lemma linGrowthField_apply (x y lam : EuclideanSpace ℝ (Fin 1)) :
    linGrowthField x y lam = x := rfl

/-- Constant unit vector field `f(x, y, λ) = 1` on `ℝ^1`. -/
def constOneField (_x _y _lam : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1]

/-- Evaluation formula for `constOneField`. -/
@[simp]
lemma constOneField_apply (x y lam : EuclideanSpace ℝ (Fin 1)) :
    constOneField x y lam = WithLp.toLp 2 ![1] := rfl

/-- Zero approximate model vector field `f_approx(x, y, λ) = 0` on `ℝ^1`. -/
def zeroField (_x _y _lam : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  0

/-- Evaluation formula for `zeroField`. -/
@[simp]
lemma zeroField_apply (x y lam : EuclideanSpace ℝ (Fin 1)) :
    zeroField x y lam = 0 := rfl

private lemma localSolutionOp_linGrowth (z : EuclideanSpace ℝ (Fin 1))
    (yLocal : ℝ → EuclideanSpace ℝ (Fin 1)) (lam : EuclideanSpace ℝ (Fin 1)) :
    localSolutionOp linGrowthField 1 z yLocal lam 1 = Real.exp 1 • z := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ Real.exp s • z
  have hcont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ linGrowthField p.2 (yLocal p.1) lam)
      (Set.Icc 0 1 ×ˢ Set.univ) :=
    continuous_snd.continuousOn
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt γ (linGrowthField (γ s) (yLocal s) lam) (Set.Icc 0 1) s := fun s _ ↦ by
    have hd : HasDerivAt γ (Real.exp s • z) s := (Real.hasDerivAt_exp s).smul_const z
    exact hd.hasDerivWithinAt
  have heq := eq_localSolutionOp_of_hasDerivWithinAt linGrowthField zero_le_one z yLocal lam
    (K := 1) hcont (fun _ _ w₁ w₂ ↦ by simp) (by simp [γ]) hderiv ⟨zero_le_one, le_rfl⟩
  exact heq.symm

private lemma localSolutionOp_constOne {hn : ℝ} (hhn : 0 ≤ hn)
    (z : EuclideanSpace ℝ (Fin 1)) (yLocal : ℝ → EuclideanSpace ℝ (Fin 1))
    (lam : EuclideanSpace ℝ (Fin 1)) :
    localSolutionOp constOneField hn z yLocal lam hn = z + WithLp.toLp 2 ![hn] := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ z + WithLp.toLp 2 ![s]
  have hcont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ constOneField p.2 (yLocal p.1) lam)
      (Set.Icc 0 hn ×ˢ Set.univ) :=
    continuousOn_const
  have hderiv : ∀ s ∈ Set.Icc 0 hn,
      HasDerivWithinAt γ (constOneField (γ s) (yLocal s) lam) (Set.Icc 0 hn) s := fun s _ ↦ by
    have hline : HasDerivAt (fun r : ℝ ↦ (WithLp.toLp 2 ![r] : EuclideanSpace ℝ (Fin 1)))
        (WithLp.toLp 2 ![1]) s := by
      have hid := (hasDerivAt_id s).smul_const (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))
      convert hid using 1
      · ext r i; fin_cases i; simp
      · simp
    exact (hline.const_add z).hasDerivWithinAt
  have hinit : γ 0 = z := by
    ext i; fin_cases i; simp [γ]
  have heq := eq_localSolutionOp_of_hasDerivWithinAt constOneField hhn z yLocal lam
    (K := 0) hcont (fun _ _ w₁ w₂ ↦ by simp) hinit hderiv ⟨hhn, le_rfl⟩
  exact heq.symm

private lemma localSolutionOp_zeroField {hn : ℝ} (hhn : 0 ≤ hn)
    (z : EuclideanSpace ℝ (Fin 1)) (yLocal : ℝ → EuclideanSpace ℝ (Fin 1))
    (lam : EuclideanSpace ℝ (Fin 1)) :
    localSolutionOp zeroField hn z yLocal lam hn = z := by
  have heq := eq_localSolutionOp_of_hasDerivWithinAt zeroField hhn z yLocal lam
    (K := 0) continuousOn_const (fun _ _ w₁ w₂ ↦ by simp) rfl
    (fun s _ ↦ hasDerivWithinAt_const s (Set.Icc 0 hn) z) ⟨hhn, le_rfl⟩
  exact heq.symm

/-- **Counterexample to global (non-compact) universal approximation**: on the globally
`1`-Lipschitz linear ODE `x'(t) = x(t)` with approximate model `f_approx = 0` and step size
`h_n = 1`, the residual `φ(z, yFlat, lam) = (e - 1) z` is unbounded as `‖z‖ → ∞`, whereas every
single-hidden-layer `Real.sigmoid` network `singleHiddenLayerVec W₁ b₁ W₂ b₂` is globally bounded.
Hence for every `ε > 0` and every network architecture, there exists an input `(z, yFlat, lam)`
where the approximation error exceeds `ε`. -/
theorem erratum_global_uat_counterexample :
    (∀ x₁ x₂ y lam, ‖linGrowthField x₁ y lam - linGrowthField x₂ y lam‖ ≤ 1 * ‖x₁ - x₂‖) ∧
    (∀ x y₁ y₂ lam, ‖linGrowthField x y₁ lam - linGrowthField x y₂ lam‖ ≤ 1 * ‖y₁ - y₂‖) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ (N : ℕ) (W₁ : Matrix (Fin N) (Fin 3) ℝ) (b₁ : Fin N → ℝ)
      (W₂ : Matrix (Fin 1) (Fin N) ℝ) (b₂ : Fin 1 → ℝ),
      ∃ v : EuclideanSpace ℝ (Fin 3),
        let p := splitBranchVec (nx := 1) (m := 1) (ny := 1) (np := 1) v;
        let φ := residualOp linGrowthField zeroField 1 p.1 (fun _ ↦ 0) p.2.2 1;
        ε < ‖evalEuclidVec (d := 3) (m := 1)
          (singleHiddenLayerVec W₁ b₁ W₂ b₂) Real.sigmoid rfl rfl v - φ‖) := by
  refine ⟨fun x₁ x₂ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, ?_⟩
  intro ε hε N W₁ b₁ W₂ b₂
  let M : ℝ := (∑ k : Fin N, |W₂ 0 k|) + |b₂ 0|
  have hM_nn : 0 ≤ M := add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _)
  have hexp_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)
  let c : ℝ := (M + ε + 1) / (Real.exp 1 - 1)
  have hc_pos : 0 < c := div_pos (by linarith only [hM_nn, hε]) hexp_pos
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![c, 0, 0]
  refine ⟨v, ?_⟩
  dsimp only
  set p := splitBranchVec (nx := 1) (m := 1) (ny := 1) (np := 1) v
  set φ := residualOp linGrowthField zeroField 1 p.1 (fun _ ↦ 0) p.2.2 1
  have hp1 : p.1 = WithLp.toLp 2 ![c] := by
    ext i; fin_cases i; rfl
  have hres : φ = (Real.exp 1 - 1) • (WithLp.toLp 2 ![c] : EuclideanSpace ℝ (Fin 1)) := by
    dsimp only [φ]
    rw [residualOp_def, hp1, localSolutionOp_linGrowth,
      localSolutionOp_zeroField zero_le_one, sub_smul, one_smul]
  have hnorm_res : ‖φ‖ = M + ε + 1 := by
    rw [hres, norm_smul, Real.norm_of_nonneg hexp_pos.le]
    have hz : ‖(WithLp.toLp 2 ![c] : EuclideanSpace ℝ (Fin 1))‖ = c := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, Real.sqrt_sq hc_pos.le]
    rw [hz]
    exact mul_div_cancel₀ _ hexp_pos.ne'
  have hnorm_net : ‖evalEuclidVec (d := 3) (m := 1)
      (singleHiddenLayerVec W₁ b₁ W₂ b₂) Real.sigmoid rfl rfl v‖ ≤ M := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _),
      evalEuclidVec_singleHiddenLayerVec]
    calc |∑ k : Fin N, W₂ 0 k * Real.sigmoid ((W₁.mulVec v.ofLp) k + b₁ k) + b₂ 0|
        ≤ |∑ k : Fin N, W₂ 0 k * Real.sigmoid ((W₁.mulVec v.ofLp) k + b₁ k)| + |b₂ 0| :=
          abs_add_le _ _
      _ ≤ (∑ k : Fin N, |W₂ 0 k * Real.sigmoid ((W₁.mulVec v.ofLp) k + b₁ k)|) + |b₂ 0| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
      _ ≤ (∑ k : Fin N, |W₂ 0 k|) + |b₂ 0| := by
          refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) le_rfl
          rw [abs_mul]
          have hsig : |Real.sigmoid ((W₁.mulVec v.ofLp) k + b₁ k)| ≤ 1 := by
            rw [abs_of_pos (Real.sigmoid_pos _)]
            exact (Real.sigmoid_lt_one _).le
          exact (mul_le_mul_of_nonneg_left hsig (abs_nonneg _)).trans_eq (mul_one _)
  have hrev := abs_norm_sub_norm_le
    (evalEuclidVec (d := 3) (m := 1) (singleHiddenLayerVec W₁ b₁ W₂ b₂) Real.sigmoid rfl rfl v) φ
  have hlow := (neg_le_abs _).trans hrev
  linarith

/-- Non-uniform 2-step partition `0 < 1 / 2 < 3 / 2` with step sizes `h_0 = 1 / 2` and
`h_1 = 1` in `(0, 1]`. -/
noncomputable def nonUniformTwoStepPartition : TimePartition (3 / 2) 1 where
  numSteps := 2
  numSteps_pos := by decide
  node := ![0, 1 / 2, 3 / 2]
  node_zero := rfl
  node_last := by norm_num
  node_lt_succ n := by
    fin_cases n
    · change (0 : ℝ) < 1 / 2; norm_num
    · change (1 / 2 : ℝ) < 3 / 2; norm_num
  stepSize_le n := by
    fin_cases n
    · change (1 / 2 : ℝ) - 0 ≤ 1; norm_num
    · change (3 / 2 : ℝ) - 1 / 2 ≤ 1; norm_num

private lemma norm_fin1_eq_abs (c : ℝ) :
    ‖(WithLp.toLp 2 ![c] : EuclideanSpace ℝ (Fin 1))‖ = |c| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- **Counterexample to step-size-independent residual approximation on non-uniform partitions**:
on the constant-field ODE `x'(t) = 1`, `f_approx = 0` (which is `1`-Lipschitz in both state and
input), over the non-uniform 2-step partition `0 < 1 / 2 < 3 / 2` with step sizes `h_0 = 1 / 2` and
`h_1 = 1` in `(0, 1]`, no step-size-independent function `G_eps(z, yFlat, lam)` can approximate
`residualOp` within `< 1 / 4` at both partition steps. -/
theorem erratum_step_size_omission_counterexample :
    (∀ x₁ x₂ y lam, ‖constOneField x₁ y lam - constOneField x₂ y lam‖ ≤ 1 * ‖x₁ - x₂‖) ∧
    (∀ x y₁ y₂ lam, ‖constOneField x y₁ lam - constOneField x y₂ lam‖ ≤ 1 * ‖y₁ - y₂‖) ∧
    (¬ ∃ G_eps : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      let P := nonUniformTwoStepPartition;
      let S : SensorDiscretization 1 1 := ⟨one_pos, fun _ ↦ 0, fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩;
      let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0;
      ∀ (n : Fin P.numSteps) (z : EuclideanSpace ℝ (Fin 1)) (lam : EuclideanSpace ℝ (Fin 1)),
        ‖G_eps z (flattenSensors (sampleSensors S y (P.node n.castSucc))) lam -
          residualOp constOneField zeroField (P.stepSize n) z (fun _ ↦ 0) lam
            (P.stepSize n)‖ < 1 / 4) := by
  refine ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, ?_⟩
  rintro ⟨G_eps, hG⟩
  let P := nonUniformTwoStepPartition
  let S : SensorDiscretization 1 1 := ⟨one_pos, fun _ ↦ 0, fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩
  let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let n0 : Fin P.numSteps := ⟨0, P.numSteps_pos⟩
  let n1 : Fin P.numSteps := ⟨1, show 1 < P.numSteps from Nat.one_lt_two⟩
  have hyflat : ∀ n : Fin P.numSteps,
      flattenSensors (sampleSensors S y (P.node n.castSucc)) = 0 := fun n ↦ by
    ext idx; simp [flattenSensors_apply, sampleSensors_apply, y]
  have hs0 : P.stepSize n0 = 1 / 2 := by
    rw [P.stepSize_def]
    change nonUniformTwoStepPartition.node ⟨1, by decide⟩ -
      nonUniformTwoStepPartition.node ⟨0, by decide⟩ = 1 / 2
    simp [nonUniformTwoStepPartition]
  have hs1 : P.stepSize n1 = 1 := by
    rw [P.stepSize_def]
    change nonUniformTwoStepPartition.node ⟨2, by decide⟩ -
      nonUniformTwoStepPartition.node ⟨1, by decide⟩ = 1
    simp [nonUniformTwoStepPartition]
    norm_num
  have hres0 :
      residualOp constOneField zeroField (P.stepSize n0) 0 (fun _ ↦ 0) 0 (P.stepSize n0) =
        WithLp.toLp 2 ![1 / 2] := by
    rw [residualOp_def,
      localSolutionOp_constOne (P.stepSize_nonneg n0),
      localSolutionOp_zeroField (P.stepSize_nonneg n0), zero_add, sub_zero, hs0]
  have hres1 :
      residualOp constOneField zeroField (P.stepSize n1) 0 (fun _ ↦ 0) 0 (P.stepSize n1) =
        WithLp.toLp 2 ![1] := by
    rw [residualOp_def,
      localSolutionOp_constOne (P.stepSize_nonneg n1),
      localSolutionOp_zeroField (P.stepSize_nonneg n1), zero_add, sub_zero, hs1]
  have h0 := hG n0 0 0
  have h1 := hG n1 0 0
  rw [hyflat n0, hres0] at h0
  rw [hyflat n1, hres1] at h1
  have hdiff :
      ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) - WithLp.toLp 2 ![1 / 2]‖ = 1 / 2 := by
    have heq : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) - WithLp.toLp 2 ![1 / 2] =
        WithLp.toLp 2 ![1 / 2] := by
      ext i; fin_cases i; simp; norm_num
    rw [heq, norm_fin1_eq_abs]
    norm_num
  have htri : ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) - WithLp.toLp 2 ![1 / 2]‖ ≤
      ‖G_eps 0 0 0 - WithLp.toLp 2 ![1 / 2]‖ + ‖G_eps 0 0 0 - WithLp.toLp 2 ![1]‖ := by
    rw [norm_sub_rev (G_eps 0 0 0) (WithLp.toLp 2 ![1]), add_comm]
    exact norm_sub_le_norm_sub_add_norm_sub _ (G_eps 0 0 0) _
  linarith

/-- Concrete constant-unit `LocalDeepONet` (`q = 1`) matching `residualOp constOneField zeroField 1`
identically across all inputs. -/
noncomputable def exactConstOneResidualNet : LocalDeepONet 1 1 1 1 1 false where
  net :=
    ⟨⟨3, 1, NeuralNetwork.ANNChain.single ⟨0, fun _ ↦ 1⟩⟩,
     ⟨1, 1, NeuralNetwork.ANNChain.single ⟨0, fun _ ↦ 1⟩⟩,
     rfl, rfl, rfl, rfl⟩
  act := Real.sigmoid

private lemma exactConstOneResidualNet_eval
    (z : EuclideanSpace ℝ (Fin 1)) (yFlat : EuclideanSpace ℝ (Fin 1))
    (sensorLocs : Fin 1 → ℝ) (lam : EuclideanSpace ℝ (Fin 1)) (hn : ℝ) :
    exactConstOneResidualNet.eval z yFlat sensorLocs lam hn = WithLp.toLp 2 ![1] := by
  ext i
  fin_cases i
  rw [LocalDeepONet.eval_apply, Fin.sum_univ_one]
  simp [DeepOperator.DeepONet.branchEval_def, DeepOperator.DeepONet.trunkEval_def,
    exactConstOneResidualNet]

/-- **Counterexample to the `δApprox = 0` scheme error bound under approximate baseline solvers**:
on `x'(t) = 1`, `f_approx = 0` over `[0, 2]` with uniform step `h_n = 1`, `exactConstOneResidualNet`
achieves zero residual approximation error (`ε = 0`), yet pairing it with a baseline numerical
solver `approxStepOp n z = z + 1 / 2` (incurring baseline solver discrepancy `δApprox = 1 / 2`
against `approxModelLocalOp zeroField 1 z = z`) produces trajectory error `1 / 2` at `t_1 = 1`
and `1` at `t_2 = 2`, violating any bound with `δApprox = 0`. -/
theorem erratum_solver_error_counterexample :
    let P := TimePartition.uniform 2 (by norm_num) 1 (by norm_num);
    let S : SensorDiscretization 1 1 := ⟨one_pos, fun _ ↦ 0, fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩;
    let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0;
    let approxStepOp : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ z ↦ z + WithLp.toLp 2 ![1 / 2];
    let xHat :=
      deepONetScheme (residualDeepONetStepOp approxStepOp exactConstOneResidualNet P S y 0) 0;
    (∀ (n : Fin P.numSteps) (z : EuclideanSpace ℝ (Fin 1)),
      exactConstOneResidualNet.eval z (flattenSensors (sampleSensors S y (P.node n.castSucc)))
        S.loc 0 (P.stepSize n) =
        residualOp constOneField zeroField (P.stepSize n) z (fun _ ↦ 0) 0 (P.stepSize n)) ∧
    (∀ (n : Fin P.numSteps) (z : EuclideanSpace ℝ (Fin 1)),
      ‖approxStepOp n.val z -
        approxModelLocalOp zeroField (P.stepSize n) z (fun _ ↦ 0) 0 (P.stepSize n)‖ = 1 / 2) ∧
    ‖solutionOp constOneField 2 0 y 0 (P.node 1) - xHat 1‖ = 1 / 2 ∧
    ‖solutionOp constOneField 2 0 y 0 (P.node 2) - xHat 2‖ = 1 := by
  intro P S y approxStepOp xHat
  have hstep1 : ∀ n : Fin P.numSteps, P.stepSize n = 1 := fun n ↦ by
    simpa [P] using TimePartition.stepSize_uniform 2 (by norm_num) 1 (by norm_num) n
  have hsol : ∀ t ∈ Set.Icc (0 : ℝ) 2,
      solutionOp constOneField 2 0 y 0 t = WithLp.toLp 2 ![t] := by
    intro t ht
    let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ WithLp.toLp 2 ![s]
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 2,
        HasDerivWithinAt γ (constOneField (γ s) (y s) 0) (Set.Icc 0 2) s := fun s _ ↦ by
      have hid := (hasDerivAt_id s).smul_const (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))
      convert hid.hasDerivWithinAt using 1
      · ext r i; fin_cases i; simp [γ]
      · simp
    have hinit : γ 0 = 0 := by ext i; fin_cases i; simp [γ]
    exact (eq_solutionOp_of_hasDerivWithinAt constOneField (by norm_num) 0 y 0
      (K := 0) continuousOn_const (fun _ _ w₁ w₂ ↦ by simp) hinit hderiv ht).symm
  let n0 : Fin P.numSteps := ⟨0, P.numSteps_pos⟩
  let n1 : Fin P.numSteps := ⟨1, Nat.one_lt_two⟩
  have hx1 : xHat 1 = WithLp.toLp 2 ![3 / 2] := by
    have hstep0 := residualDeepONetStepOp_lt approxStepOp exactConstOneResidualNet P S y 0 n0 0
    change residualDeepONetStepOp approxStepOp exactConstOneResidualNet P S y 0 0 0 = _ at hstep0
    dsimp only [xHat]
    rw [deepONetScheme_succ, deepONetScheme_zero, hstep0, exactConstOneResidualNet_eval]
    ext i; fin_cases i; simp [approxStepOp]; norm_num
  refine ⟨fun n z ↦ ?_, fun n z ↦ ?_, ?_, ?_⟩
  · rw [exactConstOneResidualNet_eval, residualOp_def,
      localSolutionOp_constOne (P.stepSize_nonneg n),
      localSolutionOp_zeroField (P.stepSize_nonneg n), add_sub_cancel_left, hstep1 n]
  · rw [approxModelLocalOp_def, localSolutionOp_zeroField (P.stepSize_nonneg n)]
    have heq : approxStepOp n.val z - z = WithLp.toLp 2 ![1 / 2] := by
      simp [approxStepOp]
    rw [heq, norm_fin1_eq_abs]
    norm_num
  · have hnode1 : P.node 1 = 1 := by
      change ((1 : Fin 3).val : ℝ) * 1 = 1
      norm_num
    rw [hx1, hnode1, hsol 1 ⟨zero_le_one, by norm_num⟩]
    have hdiff : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) - WithLp.toLp 2 ![3 / 2] =
        WithLp.toLp 2 ![-1 / 2] := by
      ext i; fin_cases i; simp; norm_num
    rw [hdiff, norm_fin1_eq_abs]
    norm_num
  · have hx2 : xHat 2 = WithLp.toLp 2 ![3] := by
      have hstep1_op :=
        residualDeepONetStepOp_lt approxStepOp exactConstOneResidualNet P S y 0 n1
          (WithLp.toLp 2 ![3 / 2])
      change residualDeepONetStepOp approxStepOp exactConstOneResidualNet P S y 0 1
        (WithLp.toLp 2 ![3 / 2]) = _ at hstep1_op
      dsimp only [xHat]
      rw [deepONetScheme_succ, show deepONetScheme _ 0 1 = xHat 1 from rfl, hx1,
        hstep1_op, exactConstOneResidualNet_eval]
      ext i; fin_cases i; simp [approxStepOp]; norm_num
    have hnode2 : P.node 2 = 2 := by
      change ((2 : Fin 3).val : ℝ) * 1 = 2
      norm_num
    rw [hx2, hnode2, hsol 2 ⟨by norm_num, le_rfl⟩]
    have hdiff : (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)) - WithLp.toLp 2 ![3] =
        WithLp.toLp 2 ![-1] := by
      ext i; fin_cases i; simp; norm_num
    rw [hdiff, norm_fin1_eq_abs]
    norm_num

end Counterexamples

/-! ### 3. End-to-End Specialization to Section 6 Synchronous Generators -/

section SynchronousGeneratorSpecialization

/-- Coordinatewise clamping of a vector `v : EuclideanSpace ℝ (Fin d)` onto the compact box
`∏ i, [lo i, hi i]`. -/
def clampEuclideanBox {d : ℕ} (lo hi : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ max (lo i) (min (hi i) (v i))

private lemma clampEuclideanBox_apply {d : ℕ} (lo hi : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    clampEuclideanBox lo hi v i = max (lo i) (min (hi i) (v i)) := rfl

private lemma clampEuclideanBox_eq_self {d : ℕ} (lo hi : Fin d → ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ∀ i : Fin d, v i ∈ Set.Icc (lo i) (hi i)) :
    clampEuclideanBox lo hi v = v := by
  ext i
  rw [clampEuclideanBox_apply, min_eq_right (hv i).2, max_eq_right (hv i).1]

private lemma clampEuclideanBox_mem {d : ℕ} {lo hi : Fin d → ℝ}
    (hle : ∀ i : Fin d, lo i ≤ hi i) (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    clampEuclideanBox lo hi v i ∈ Set.Icc (lo i) (hi i) :=
  ⟨le_max_left _ _, max_le (hle i) (min_le_left _ _)⟩

private lemma abs_min_const_sub_le (b x y : ℝ) : |min b x - min b y| ≤ |x - y| := by
  rcases le_total x b with hx | hx <;> rcases le_total y b with hy | hy
  · rw [min_eq_right hx, min_eq_right hy]
  · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (sub_nonpos.mpr hx),
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
    linarith
  · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (sub_nonneg.mpr hy),
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    linarith
  · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]
    exact abs_nonneg _

private lemma abs_max_const_sub_le (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  rcases le_total a x with hx | hx <;> rcases le_total a y with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (sub_nonneg.mpr hx),
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (sub_nonpos.mpr hy),
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
    linarith
  · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]
    exact abs_nonneg _

private lemma norm_clampEuclideanBox_sub_le {d : ℕ} (lo hi : Fin d → ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ‖clampEuclideanBox lo hi u - clampEuclideanBox lo hi v‖ ≤ ‖u - v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have h1d : |max (lo i) (min (hi i) (u i)) - max (lo i) (min (hi i) (v i))| ≤
      |u i - v i| :=
    (abs_max_const_sub_le (lo i) (min (hi i) (u i)) (min (hi i) (v i))).trans
      (abs_min_const_sub_le (hi i) (u i) (v i))
  simpa [PiLp.sub_apply, Real.norm_eq_abs, clampEuclideanBox_apply, sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) h1d 2

private lemma norm_clampEuclideanBox_le {d : ℕ} {lo hi : Fin d → ℝ}
    (hle : ∀ i : Fin d, lo i ≤ hi i) (v : EuclideanSpace ℝ (Fin d)) :
    ‖clampEuclideanBox lo hi v‖ ≤ Real.sqrt (∑ i : Fin d, max |lo i| |hi i| ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hmem := clampEuclideanBox_mem hle v i
  have habs : |clampEuclideanBox lo hi v i| ≤ max |lo i| |hi i| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le (lo i), le_max_left |lo i| |hi i|, hmem.1]
    · exact hmem.2.trans ((le_abs_self (hi i)).trans (le_max_right |lo i| |hi i|))
  simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Box-clamped extension of `twoAxisVectorField g` agreeing with `twoAxisVectorField g` on
`∏ i, [xLo i, xHi i] × ∏ j, [yLo j, yHi j]` while remaining globally Lipschitz in state and
input across all of `EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def boundedTwoAxisVectorField (g : TwoAxisGenerator)
    (xLo xHi : Fin 4 → ℝ) (yLo yHi : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (y : EuclideanSpace ℝ (Fin 2))
    (_lam : EuclideanSpace ℝ (Fin 0)) : EuclideanSpace ℝ (Fin 4) :=
  twoAxisVectorField g (clampEuclideanBox xLo xHi x) (clampEuclideanBox yLo yHi y)

/-- Explicit uniform box bound `√(∑ i, max |lo i| |hi i| ^ 2)`. -/
noncomputable def boxNormBound {d : ℕ} (lo hi : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, max |lo i| |hi i| ^ 2)

/-- Combined state-and-input Lipschitz constant for `boundedTwoAxisVectorField g xLo xHi yLo yHi`.
-/
noncomputable def boundedTwoAxisLipConst (g : TwoAxisGenerator)
    (xLo xHi : Fin 4 → ℝ) (yLo yHi : Fin 2 → ℝ) : ℝ :=
  let Mx := boxNormBound xLo xHi;
  let My := boxNormBound yLo yHi;
  max (twoAxisStateLipConst g My)
    (|g.Xd - g.Xd'| / g.Tdo' + |g.Xq - g.Xq'| / g.Tqo' +
      (g.ωs / (2 * g.H)) * (2 * Mx + 2 * |g.Xq' - g.Xd'| * My)) + 1

/-- **End-to-End Cumulative Error Bound for the Two-Axis Synchronous Generator**: specializes
`cumulative_error_bound_of_ode_lip` to the four-state two-axis synchronous generator ODE
`twoAxisVectorField g` on any compact state-input box `∏ i, [xLo i, xHi i] × ∏ j, [yLo j, yHi j]`.
-/
theorem twoAxis_cumulative_error_bound (g : TwoAxisGenerator)
    (xLo xHi : Fin 4 → ℝ) (yLo yHi : Fin 2 → ℝ)
    (hx_le : ∀ i : Fin 4, xLo i ≤ xHi i) (hy_le : ∀ j : Fin 2, yLo j ≤ yHi j)
    {T h : ℝ} (P : TimePartition T h)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (y : ℝ → EuclideanSpace ℝ (Fin 2))
    (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (yLocal : Fin P.numSteps → ℝ → EuclideanSpace ℝ (Fin 2))
    (hyLocal_cont : ∀ n : Fin P.numSteps, ContinuousOn (yLocal n) (Set.Icc 0 h))
    (κ : Fin P.numSteps → ℝ) (hκ_nonneg : ∀ n : Fin P.numSteps, 0 ≤ κ n)
    (hy_approx : ∀ n : Fin P.numSteps, ∀ s ∈ Set.Icc 0 (P.stepSize n),
      ‖y (P.node n.castSucc + s) - yLocal n s‖ ≤ κ n)
    (Φ_approx R : ℕ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    {ε : ℝ}
    (hres_approx : ∀ n : Fin P.numSteps, ∀ z,
      ‖Φ_approx n.val z + R n.val z -
        localSolutionOp (boundedTwoAxisVectorField g xLo xHi yLo yHi)
          (P.stepSize n) z (yLocal n) 0 (P.stepSize n)‖ ≤ ε)
    (xHat : ℕ → EuclideanSpace ℝ (Fin 4))
    (hxHat₀ : xHat 0 = x₀)
    (hxHat_step : ∀ n : Fin P.numSteps,
      xHat (n.val + 1) = Φ_approx n.val (xHat n.val) + R n.val (xHat n.val))
    (k : Fin (P.numSteps + 1)) :
    let L := boundedTwoAxisLipConst g xLo xHi yLo yHi;
    let r := Real.exp (L * h);
    ‖solutionOp (boundedTwoAxisVectorField g xLo xHi yLo yHi) T x₀ y 0 (P.node k) - xHat k.val‖ ≤
      (1 - r ^ k.val) / (1 - r) * maxStepInputError P L κ +
        (1 - r ^ k.val) / (1 - r) * ε := by
  intro L r
  let fB := boundedTwoAxisVectorField g xLo xHi yLo yHi
  let Mx := boxNormBound xLo xHi
  let My := boxNormBound yLo yHi
  have hMx_nn : 0 ≤ Mx := Real.sqrt_nonneg _
  have hMy_nn : 0 ≤ My := Real.sqrt_nonneg _
  have hL_pos : 0 < L := by
    have hs := twoAxisStateLipConst_nonneg g My
    have h1 := g.Tdo'_pos; have h2 := g.Tqo'_pos; have h3 := g.H_pos; have h4 := g.ωs_pos
    have hle : 0 ≤ max (twoAxisStateLipConst g My)
        (|g.Xd - g.Xd'| / g.Tdo' + |g.Xq - g.Xq'| / g.Tqo' +
          (g.ωs / (2 * g.H)) * (2 * Mx + 2 * |g.Xq' - g.Xd'| * My)) := by positivity
    dsimp only [L, boundedTwoAxisLipConst]
    linarith
  have hf_lip_x : ∀ x₁ x₂ y', ‖fB x₁ y' 0 - fB x₂ y' 0‖ ≤ L * ‖x₁ - x₂‖ := fun x₁ x₂ y' ↦ by
    have hy' : ‖clampEuclideanBox yLo yHi y'‖ ≤ My := norm_clampEuclideanBox_le hy_le y'
    have hstate := norm_twoAxisVectorField_sub_state_le g hy'
      (clampEuclideanBox xLo xHi x₁) (clampEuclideanBox xLo xHi x₂)
    have hclamp := norm_clampEuclideanBox_sub_le xLo xHi x₁ x₂
    have hstate_le_L : twoAxisStateLipConst g My ≤ L := by
      dsimp only [L, boundedTwoAxisLipConst, Mx, My]
      linarith [le_max_left (twoAxisStateLipConst g (boxNormBound yLo yHi))
        (|g.Xd - g.Xd'| / g.Tdo' + |g.Xq - g.Xq'| / g.Tqo' +
          (g.ωs / (2 * g.H)) * (2 * boxNormBound xLo xHi +
            2 * |g.Xq' - g.Xd'| * boxNormBound yLo yHi))]
    calc ‖fB x₁ y' 0 - fB x₂ y' 0‖
        ≤ twoAxisStateLipConst g My *
            ‖clampEuclideanBox xLo xHi x₁ - clampEuclideanBox xLo xHi x₂‖ := hstate
      _ ≤ twoAxisStateLipConst g My * ‖x₁ - x₂‖ :=
          mul_le_mul_of_nonneg_left hclamp (twoAxisStateLipConst_nonneg g My)
      _ ≤ L * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right hstate_le_L (norm_nonneg _)
  have hf_lip_y : ∀ x y₁ y₂, ‖fB x y₁ 0 - fB x y₂ 0‖ ≤ L * ‖y₁ - y₂‖ := fun x y₁ y₂ ↦ by
    have hx' : ‖clampEuclideanBox xLo xHi x‖ ≤ Mx := norm_clampEuclideanBox_le hx_le x
    have hy₁' : ‖clampEuclideanBox yLo yHi y₁‖ ≤ My := norm_clampEuclideanBox_le hy_le y₁
    have hy₂' : ‖clampEuclideanBox yLo yHi y₂‖ ≤ My := norm_clampEuclideanBox_le hy_le y₂
    have hinp := norm_twoAxisVectorField_sub_input_le g (clampEuclideanBox xLo xHi x) hy₁' hy₂'
    have hinp_le_L : twoAxisInputLipConst g (clampEuclideanBox xLo xHi x) My ≤ L := by
      have hx0 : |clampEuclideanBox xLo xHi x 0| ≤ Mx := by
        rw [EuclideanSpace.norm_eq] at hx'
        have h0 := Finset.single_le_sum
          (f := fun i : Fin 4 ↦ ‖clampEuclideanBox xLo xHi x i‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 4))
        exact (Real.le_sqrt_of_sq_le (by simpa [Real.norm_eq_abs, sq_abs] using h0)).trans hx'
      have hx1 : |clampEuclideanBox xLo xHi x 1| ≤ Mx := by
        rw [EuclideanSpace.norm_eq] at hx'
        have h1 := Finset.single_le_sum
          (f := fun i : Fin 4 ↦ ‖clampEuclideanBox xLo xHi x i‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (1 : Fin 4))
        exact (Real.le_sqrt_of_sq_le (by simpa [Real.norm_eq_abs, sq_abs] using h1)).trans hx'
      have hcoeff : 0 ≤ g.ωs / (2 * g.H) := div_nonneg g.ωs_pos.le (by linarith [g.H_pos])
      rw [twoAxisInputLipConst_def, max_eq_left hMy_nn]
      have hbound :
          |g.Xd - g.Xd'| / g.Tdo' + |g.Xq - g.Xq'| / g.Tqo' +
            (g.ωs / (2 * g.H)) *
              (|clampEuclideanBox xLo xHi x 1| + |clampEuclideanBox xLo xHi x 0| +
                2 * |g.Xq' - g.Xd'| * My) ≤
          |g.Xd - g.Xd'| / g.Tdo' + |g.Xq - g.Xq'| / g.Tqo' +
            (g.ωs / (2 * g.H)) * (2 * Mx + 2 * |g.Xq' - g.Xd'| * My) := by
        gcongr; linarith
      have hmax := le_max_right (twoAxisStateLipConst g My)
        (|g.Xd - g.Xd'| / g.Tdo' + |g.Xq - g.Xq'| / g.Tqo' +
          (g.ωs / (2 * g.H)) * (2 * Mx + 2 * |g.Xq' - g.Xd'| * My))
      dsimp only [L, boundedTwoAxisLipConst, Mx, My]
      linarith
    have hclamp := norm_clampEuclideanBox_sub_le yLo yHi y₁ y₂
    calc ‖fB x y₁ 0 - fB x y₂ 0‖
        ≤ twoAxisInputLipConst g (clampEuclideanBox xLo xHi x) My *
            ‖clampEuclideanBox yLo yHi y₁ - clampEuclideanBox yLo yHi y₂‖ := hinp
      _ ≤ twoAxisInputLipConst g (clampEuclideanBox xLo xHi x) My * ‖y₁ - y₂‖ :=
          mul_le_mul_of_nonneg_left hclamp
            (twoAxisInputLipConst_nonneg g (clampEuclideanBox xLo xHi x) My)
      _ ≤ L * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_right hinp_le_L (norm_nonneg _)
  exact cumulative_error_bound_of_ode_lip fB P hL_pos x₀ y 0 hy_cont hf_lip_x hf_lip_y
    yLocal hyLocal_cont κ hκ_nonneg hy_approx Φ_approx R hres_approx xHat hxHat₀ hxHat_step k

/-- **Joint Non-Vacuity Witness on the Section 6 Synchronous Generator**: instantiates
`twoAxis_cumulative_error_bound` on `witnessGenerator`, `witnessEquilibriumState`,
`witnessInfiniteBus`, and the `β = 1 / 2` damped approximate generator
`dampedApproxGenerator witnessGenerator (1 / 2)` over `generatorStateBox` and
`generatorInputBox`, verifying that the vector fields agree with `twoAxisVectorField` at the
equilibrium point and all cumulative error hypotheses hold simultaneously. -/
theorem exists_twoAxis_cumulative_error_witness :
    let xLo : Fin 4 → ℝ := ![0, -1, -Real.pi, 0];
    let xHi : Fin 4 → ℝ := ![3 / 2, 1, 4 * Real.pi, Real.pi / 2];
    let yLo : Fin 2 → ℝ := ![-1, -1];
    let yHi : Fin 2 → ℝ := ![3, 1];
    let gApprox := dampedApproxGenerator witnessGenerator (1 / 2);
    let fTrue := boundedTwoAxisVectorField witnessGenerator xLo xHi yLo yHi;
    let fApprox := boundedTwoAxisVectorField gApprox xLo xHi yLo yHi;
    let yStar := infiniteBusCurrents witnessInfiniteBus witnessEquilibriumState;
    let P := TimePartition.uniform 2 (by norm_num) (1 / 2 : ℝ) (by norm_num);
    fTrue witnessEquilibriumState yStar 0 =
      twoAxisVectorField witnessGenerator witnessEquilibriumState yStar ∧
    fApprox witnessEquilibriumState yStar 0 =
      twoAxisVectorField gApprox witnessEquilibriumState yStar ∧
    (∃ (Φ_approx R : ℕ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
       (xHat : ℕ → EuclideanSpace ℝ (Fin 4)),
      (∀ n : Fin P.numSteps, ∀ z,
        ‖Φ_approx n.val z + R n.val z -
          localSolutionOp fTrue (P.stepSize n) z (fun _ ↦ yStar) 0 (P.stepSize n)‖ ≤
          (1 / 8 : ℝ)) ∧
      xHat 0 = witnessEquilibriumState ∧
      (∀ n : Fin P.numSteps,
        xHat (n.val + 1) = Φ_approx n.val (xHat n.val) + R n.val (xHat n.val)) ∧
      let L := boundedTwoAxisLipConst witnessGenerator xLo xHi yLo yHi;
      let r := Real.exp (L * (1 / 2 : ℝ));
      let kLast : Fin (P.numSteps + 1) := ⟨P.numSteps, Nat.lt_succ_self P.numSteps⟩;
      ‖solutionOp fTrue (2 * (1 / 2 : ℝ)) witnessEquilibriumState (fun _ ↦ yStar) 0
          (P.node kLast) - xHat kLast.val‖ ≤
        (1 - r ^ kLast.val) / (1 - r) * maxStepInputError P L (fun _ ↦ 0) +
          (1 - r ^ kLast.val) / (1 - r) * (1 / 8 : ℝ)) := by
  intro xLo xHi yLo yHi gApprox fTrue fApprox yStar P
  have hx_le : ∀ i : Fin 4, xLo i ≤ xHi i := by
    intro i
    fin_cases i
    · change (0 : ℝ) ≤ 3 / 2; norm_num
    · change (-1 : ℝ) ≤ 1; norm_num
    · change -Real.pi ≤ 4 * Real.pi; linarith [Real.pi_pos]
    · change (0 : ℝ) ≤ Real.pi / 2; positivity
  have hy_le : ∀ j : Fin 2, yLo j ≤ yHi j := by
    intro j
    fin_cases j <;> simp [yLo, yHi]
    norm_num
  have hx_mem : ∀ i : Fin 4, witnessEquilibriumState i ∈ Set.Icc (xLo i) (xHi i) := by
    have hbox := witnessEquilibriumState_mem_box
    intro i
    fin_cases i
    · exact hbox.1
    · exact hbox.2.1
    · exact hbox.2.2.1
    · exact hbox.2.2.2
  have hy_mem : ∀ j : Fin 2, yStar j ∈ Set.Icc (yLo j) (yHi j) := by
    have hbox := witnessEquilibriumCurrents_mem_box
    intro j
    fin_cases j
    · exact hbox.1
    · exact hbox.2
  have hf_eq : fTrue witnessEquilibriumState yStar 0 =
      twoAxisVectorField witnessGenerator witnessEquilibriumState yStar := by
    dsimp only [fTrue, boundedTwoAxisVectorField]
    rw [clampEuclideanBox_eq_self xLo xHi hx_mem, clampEuclideanBox_eq_self yLo yHi hy_mem]
  have hfApprox_eq : fApprox witnessEquilibriumState yStar 0 =
      twoAxisVectorField gApprox witnessEquilibriumState yStar := by
    dsimp only [fApprox, boundedTwoAxisVectorField]
    rw [clampEuclideanBox_eq_self xLo xHi hx_mem, clampEuclideanBox_eq_self yLo yHi hy_mem]
  refine ⟨hf_eq, hfApprox_eq, ?_⟩
  let Φ_approx : ℕ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun n z ↦
    if hn : n < P.numSteps then
      localSolutionOp fApprox (P.stepSize ⟨n, hn⟩) z (fun _ ↦ yStar) 0 (P.stepSize ⟨n, hn⟩)
    else z
  let R : ℕ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun n z ↦
    if hn : n < P.numSteps then
      localSolutionOp fTrue (P.stepSize ⟨n, hn⟩) z (fun _ ↦ yStar) 0 (P.stepSize ⟨n, hn⟩) -
        localSolutionOp fApprox (P.stepSize ⟨n, hn⟩) z (fun _ ↦ yStar) 0 (P.stepSize ⟨n, hn⟩)
    else 0
  let xHat : ℕ → EuclideanSpace ℝ (Fin 4) :=
    deepONetScheme (fun n z ↦ Φ_approx n z + R n z) witnessEquilibriumState
  have hres : ∀ n : Fin P.numSteps, ∀ z,
      ‖Φ_approx n.val z + R n.val z -
        localSolutionOp fTrue (P.stepSize n) z (fun _ ↦ yStar) 0 (P.stepSize n)‖ ≤
        (1 / 8 : ℝ) := fun n z ↦ by
    have h1 : Φ_approx n.val z =
        localSolutionOp fApprox (P.stepSize n) z (fun _ ↦ yStar) 0 (P.stepSize n) := by
      simp only [Φ_approx, n.isLt, ↓reduceDIte, Fin.eta]
    have h2 : R n.val z =
        localSolutionOp fTrue (P.stepSize n) z (fun _ ↦ yStar) 0 (P.stepSize n) -
          localSolutionOp fApprox (P.stepSize n) z (fun _ ↦ yStar) 0 (P.stepSize n) := by
      simp only [R, n.isLt, ↓reduceDIte, Fin.eta]
    rw [h1, h2, add_sub_cancel, sub_self, norm_zero]
    norm_num
  refine ⟨Φ_approx, R, xHat, hres, rfl, fun _ ↦ rfl, ?_⟩
  exact twoAxis_cumulative_error_bound witnessGenerator xLo xHi yLo yHi hx_le hy_le P
    witnessEquilibriumState (fun _ ↦ yStar) continuousOn_const (fun _ _ ↦ yStar)
    (fun _ ↦ continuousOn_const) (fun _ ↦ (0 : ℝ)) (fun _ ↦ le_rfl)
    (fun _ _ _ ↦ by rw [sub_self, norm_zero]) Φ_approx R hres xHat rfl (fun _ ↦ rfl)
    ⟨P.numSteps, Nat.lt_succ_self P.numSteps⟩

end SynchronousGeneratorSpecialization

end Papers.arxiv_2301_12538
