module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Moya, Amirhossein Mollaali,
   Guang Lin, and Meng Yue, "On Approximating the Dynamic Response of Synchronous
   Generators via Operator Learning: A Step Towards Building Deep Operator-based Power Grid
   Simulators", arXiv:2301.12538 (v2), https://arxiv.org/abs/2301.12538. Original paper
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

Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Repaired Section 4.3 bounds (`4-residual-learning.tex`, `arXiv:2301.12538v2`)**:
   `cumulative_error_bound_with_solver` (incorporating baseline solver discrepancy `δApprox`),
   `exists_residual_nn_approx_compact_with_step` (step-size-aware Cybenko UAT on compact sets),
   `exists_compact_uat_cumulative_error_bound`, and
   `exists_linGrowth_compact_uat_cumulative_error_witness` (composition on an invariant compact
   state ball, instantiated on `linGrowthField` over `nonUniformTwoStepPartition`).
2. **Compiling Section 4.3 counterexamples (`4-residual-learning.tex`)**:
   `erratum_global_uat_counterexample` (non-compact Eq. (7) refutation),
   `erratum_step_size_omission_counterexample` (step-size omission on non-uniform partitions), and
   `erratum_solver_error_counterexample` (`δApprox = 0` refutation under approximate solvers).
3. **Section 6 synchronous generator specialization (`6-numerical-experiments.tex`)**:
   `clampEuclideanBox`, `boundedTwoAxisVectorField`, `twoAxis_cumulative_error_bound`, and
   `exists_twoAxis_cumulative_error_witness` (instantiated on `witnessGenerator`,
   `witnessInfiniteBus`, `witnessEquilibriumState`, and `dampedApproxGenerator`).

See `README.md#formalization-notes` for full mathematical statements and citations.
-/

public section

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
baseline solver error `‖Φ_approx n (xHat n) - Φ_exact_approx n (xHat n)‖ ≤ δApprox` alongside
input discretization error and trajectory-pointwise residual network approximation error `ε`. -/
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
    (xHat : ℕ → EuclideanSpace ℝ (Fin nx))
    (hsolver : ∀ n : Fin P.numSteps,
      ‖Φ_approx n.val (xHat n.val) - Φ_exact_approx n.val (xHat n.val)‖ ≤ δApprox)
    (hres : ∀ n : Fin P.numSteps,
      ‖R n.val (xHat n.val) - (Φ n.val (xHat n.val) - Φ_exact_approx n.val (xHat n.val))‖ ≤ ε)
    (hxHat₀ : xHat 0 = x₀)
    (hxHat_step : ∀ n : Fin P.numSteps,
      xHat (n.val + 1) = Φ_approx n.val (xHat n.val) + R n.val (xHat n.val))
    (k : Fin (P.numSteps + 1)) :
    ‖solutionOp f T x₀ y lam (P.node k) - xHat k.val‖ ≤
      (1 - Real.exp (L * h) ^ k.val) / (1 - Real.exp (L * h)) * maxStepInputError P L κ +
        (∑ j ∈ Finset.range k.val, LΦ ^ j) * (ε + δApprox) := by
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
  have hk_le : k.val ≤ P.numSteps := Nat.lt_succ_iff.mp k.isLt
  have hxTilde_eq : xTilde' k.val = xTilde k.val :=
    deepONetScheme_congr_lt Φ' Φ x₀ (fun n hn z ↦ by simp [Φ', hn]) k.val hk_le
  have hxHat_rec : ∀ j ≤ P.numSteps, xHat' j = xHat j := fun j ↦ by
    induction j with
    | zero => exact fun _ ↦ hxHat₀.symm
    | succ j ih =>
      intro hj
      have hjlt : j < P.numSteps := hj
      simp only [xHat', deepONetScheme_succ, Φ_approx', R', hjlt, ↓reduceDIte,
        ih (Nat.le_of_succ_le hj)]
      exact (hxHat_step ⟨j, hjlt⟩).symm
  have hΦ'_lip : ∀ n : ℕ, ∀ z₁ z₂, ‖Φ' n z₁ - Φ' n z₂‖ ≤ LΦ * ‖z₁ - z₂‖ := fun n z₁ z₂ ↦ by
    by_cases hn : n < P.numSteps
    · simp only [Φ', hn, ↓reduceDIte]; exact hΦ_lip ⟨n, hn⟩ z₁ z₂
    · simp only [Φ', hn, ↓reduceDIte, sub_self, norm_zero]
      exact mul_nonneg hLΦ.le (norm_nonneg _)
  have hsolver' : ∀ n : ℕ, ‖Φ_approx' n (xHat' n) - Φ_exact' n (xHat' n)‖ ≤ δApprox := fun n ↦ by
    by_cases hn : n < P.numSteps
    · simp only [Φ_approx', Φ_exact', hn, ↓reduceDIte, hxHat_rec n hn.le]
      exact hsolver ⟨n, hn⟩
    · simp only [Φ_approx', Φ_exact', hn, ↓reduceDIte, sub_self, norm_zero]; exact hδ
  have hres' : ∀ n : ℕ, ‖R' n (xHat' n) - (Φ' n (xHat' n) - Φ_exact' n (xHat' n))‖ ≤ ε :=
    fun n ↦ by
      by_cases hn : n < P.numSteps
      · simp only [R', Φ', Φ_exact', hn, ↓reduceDIte, hxHat_rec n hn.le]
        exact hres ⟨n, hn⟩
      · simp only [R', Φ', Φ_exact', hn, ↓reduceDIte, sub_self, norm_zero]; exact hε
  have h2' := residual_scheme_error_bound_with_solver Φ' Φ_exact' Φ_approx' R' hLΦ.le
    hΦ'_lip xTilde' xHat' hsolver' hres' rfl (fun _ ↦ rfl) (fun _ ↦ rfl) k.val
  rw [hxTilde_eq, hxHat_rec k.val hk_le] at h2'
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
  let F : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) := fun s w ↦ f w (yLocal s) lam
  have hlip : ∀ s ∈ Set.Icc 0 h, ∀ w₁ w₂, ‖F s w₁ - F s w₂‖ ≤ L * ‖w₁ - w₂‖ :=
    fun _ _ w₁ w₂ ↦ hf_lip_x w₁ w₂ _ _
  have hflow_on := continuousOn_localSolutionOp f hh z yLocal lam hF_cont hlip
  have hcomp : ContinuousOn (fun s : ℝ ↦ F s (localFlowMap f h z yLocal lam s)) (Set.Icc 0 h) :=
    hF_cont.comp (continuousOn_id.prodMk hflow_on) fun s hs ↦ ⟨hs, Set.mem_univ _⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((hcomp.mono (Set.uIcc_subset_Icc ⟨le_rfl, hh⟩ hτ₀)).intervalIntegrable
      (μ := MeasureTheory.volume))
    ((hcomp.mono (Set.uIcc_subset_Icc hτ₀ hτ)).intervalIntegrable
      (μ := MeasureTheory.volume))
  change localSolutionOp f h z yLocal lam τ - localSolutionOp f h z yLocal lam τ₀ = _
  rw [localSolutionOp_eq_integral f hh z yLocal lam hF_cont hlip hτ,
    localSolutionOp_eq_integral f hh z yLocal lam hF_cont hlip hτ₀]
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
        ‖evalEuclidVec (d := nx + m * ny + np + 1) (m := nx)
          (singleHiddenLayerVec W₁ b₁ W₂ b₂) Real.sigmoid rfl rfl v -
          (fun p τ ↦
            localSolutionOp f τ p.1 (reconstructY p.2.1) p.2.2 τ -
              localSolutionOp fApprox τ p.1 (reconstructY p.2.1) p.2.2 τ)
            (splitBranchVec (nx := nx) (m := m) (ny := ny) (np := np)
              (WithLp.toLp 2 fun i ↦ v (Fin.castAdd 1 i)))
            (v ⟨nx + m * ny + np, Nat.lt_succ_self _⟩)‖ < ε := by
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

/-- Concatenate state `z`, flattened sensor values `yFlat`, parameter vector `lam`, and step
size `τ` into a vector in `EuclideanSpace ℝ (Fin (nx + m * ny + np + 1))`. -/
def packBranchStepVec {nx m ny np : ℕ}
    (z : EuclideanSpace ℝ (Fin nx)) (yFlat : EuclideanSpace ℝ (Fin (m * ny)))
    (lam : EuclideanSpace ℝ (Fin np)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin (nx + m * ny + np + 1)) :=
  WithLp.toLp 2 fun i : Fin (nx + m * ny + np + 1) ↦
    if h1 : i.val < nx then z ⟨i.val, h1⟩
    else if h2 : i.val < nx + m * ny then yFlat ⟨i.val - nx, by omega⟩
    else if h3 : i.val < nx + m * ny + np then lam ⟨i.val - (nx + m * ny), by omega⟩
    else τ

private lemma norm_le_sum_fin {nx M : ℕ}
    (u : ℕ → EuclideanSpace ℝ (Fin nx)) {m : ℕ} (hm : m ≤ M) :
    ‖u m‖ ≤ ∑ k : Fin (M + 1), ‖u k.val‖ := by
  let k : Fin (M + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  change ‖u k.val‖ ≤ _
  exact Finset.single_le_sum (f := fun j : Fin (M + 1) ↦ ‖u j.val‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)

private lemma splitBranchVec_packBranchStepVec {nx m ny np : ℕ}
    (z : EuclideanSpace ℝ (Fin nx)) (yFlat : EuclideanSpace ℝ (Fin (m * ny)))
    (lam : EuclideanSpace ℝ (Fin np)) (τ : ℝ) :
    splitBranchVec (nx := nx) (m := m) (ny := ny) (np := np)
      (WithLp.toLp 2 fun i ↦ packBranchStepVec z yFlat lam τ (Fin.castAdd 1 i)) =
      (z, yFlat, lam) := by
  let v := packBranchStepVec z yFlat lam τ
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext i
  · change v (Fin.castAdd 1 (Fin.castAdd np (Fin.castAdd (m * ny) i))) = z i
    simp only [v, packBranchStepVec, PiLp.toLp_apply, Fin.val_castAdd, i.isLt, ↓reduceDIte]
  · change v (Fin.castAdd 1 (Fin.castAdd np (Fin.natAdd nx i))) = yFlat i
    have hi := i.isLt
    simp only [v, packBranchStepVec, PiLp.toLp_apply, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> first | omega | exact congrArg yFlat (Fin.ext (by simp))
  · change v (Fin.castAdd 1 (Fin.natAdd (nx + m * ny) i)) = lam i
    have hi := i.isLt
    simp only [v, packBranchStepVec, PiLp.toLp_apply, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> first | omega | exact congrArg lam (Fin.ext (by simp))

private lemma packBranchStepVec_step {nx m ny np : ℕ}
    (z : EuclideanSpace ℝ (Fin nx)) (yFlat : EuclideanSpace ℝ (Fin (m * ny)))
    (lam : EuclideanSpace ℝ (Fin np)) (τ : ℝ) :
    packBranchStepVec z yFlat lam τ ⟨nx + m * ny + np, Nat.lt_succ_self _⟩ = τ := by
  simp only [packBranchStepVec, PiLp.toLp_apply]
  split_ifs <;> first | omega | rfl

private lemma continuous_packBranchStepVec_fst {nx m ny np : ℕ}
    (yFlat : EuclideanSpace ℝ (Fin (m * ny))) (lam : EuclideanSpace ℝ (Fin np)) (τ : ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin nx) ↦ packBranchStepVec z yFlat lam τ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  by_cases h1 : i.val < nx
  · simp only [h1, ↓reduceDIte]
    exact (PiLp.continuous_apply 2 _ (⟨i.val, h1⟩ : Fin nx)).comp continuous_id
  · simp only [h1, ↓reduceDIte]
    exact continuous_const

/-- Baseline approximate-model one-step operator on a partition `P` using sensor
discretizations `S` and reconstruction `reconstructY`. -/
@[expose] noncomputable def compactUATApproxStepOp {nx ny m np : ℕ}
    (fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {T h : ℝ} (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (reconstructY : EuclideanSpace ℝ (Fin (m * ny)) → ℝ → EuclideanSpace ℝ (Fin ny))
    (n : ℕ) (z : EuclideanSpace ℝ (Fin nx)) : EuclideanSpace ℝ (Fin nx) :=
  if hn : n < P.numSteps then
    approxModelLocalOp fApprox (P.stepSize ⟨n, hn⟩) z
      (reconstructY (flattenSensors
        (sampleSensors (S ⟨n, hn⟩) y (P.node (⟨n, hn⟩ : Fin P.numSteps).castSucc))))
      lam (P.stepSize ⟨n, hn⟩)
  else z

/-- Single-hidden-layer `Real.sigmoid` residual correction operator on a partition `P` evaluated
at `(z, yFlat_n, lam, h_n)`. -/
@[expose] noncomputable def compactUATResidualStepOp {nx ny m np N : ℕ}
    (W₁ : Matrix (Fin N) (Fin (nx + m * ny + np + 1)) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin nx) (Fin N) ℝ) (b₂ : Fin nx → ℝ)
    {T h : ℝ} (P : TimePartition T h)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (lam : EuclideanSpace ℝ (Fin np))
    (n : ℕ) (z : EuclideanSpace ℝ (Fin nx)) : EuclideanSpace ℝ (Fin nx) :=
  if hn : n < P.numSteps then
    evalEuclidVec (d := nx + m * ny + np + 1) (m := nx)
      (singleHiddenLayerVec W₁ b₁ W₂ b₂) Real.sigmoid rfl rfl
      (packBranchStepVec z (flattenSensors
          (sampleSensors (S ⟨n, hn⟩) y (P.node (⟨n, hn⟩ : Fin P.numSteps).castSucc)))
        lam (P.stepSize ⟨n, hn⟩))
  else 0

/-- **End-to-End Composition of Compact Universal Approximation and Cumulative Error Bound**:
given Lipschitz ODEs `f` and `fApprox` and a continuous sensor-reconstruction map `reconstructY`,
constructing an explicit compact invariant state ball around the `yLocal`-driven trajectory yields
a finite-width single-hidden-layer `Real.sigmoid` residual network
`singleHiddenLayerVec W₁ b₁ W₂ b₂` (taking `(z, yFlat, lam, h_n)` via `packBranchStepVec`) whose
rollout `xHat` remains inside the compact domain at every step `0 ≤ n ≤ P.numSteps` and satisfies
the full cumulative error bound from `cumulative_error_bound_of_ode_lip`, even when `f - fApprox`
is globally unbounded. -/
theorem exists_compact_uat_cumulative_error_bound {nx ny m np : ℕ}
    (f fApprox : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny) →
      EuclideanSpace ℝ (Fin np) → EuclideanSpace ℝ (Fin nx))
    {T h L LApprox : ℝ} (P : TimePartition T h) (hL : 0 < L) (hLApprox : 0 ≤ LApprox)
    (S : ∀ n : Fin P.numSteps, SensorDiscretization m (P.stepSize n))
    (x₀ : EuclideanSpace ℝ (Fin nx)) (y : ℝ → EuclideanSpace ℝ (Fin ny))
    (lam : EuclideanSpace ℝ (Fin np))
    (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hf_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) ×
        EuclideanSpace ℝ (Fin np) ↦ f q.1 q.2.1 q.2.2))
    (hf_lip_x : ∀ x₁ x₂ y' lam', ‖f x₁ y' lam' - f x₂ y' lam'‖ ≤ L * ‖x₁ - x₂‖)
    (hf_lip_y : ∀ x y₁ y₂, ‖f x y₁ lam - f x y₂ lam‖ ≤ L * ‖y₁ - y₂‖)
    (hfApprox_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin ny) ×
        EuclideanSpace ℝ (Fin np) ↦ fApprox q.1 q.2.1 q.2.2))
    (hfApprox_lip_x : ∀ x₁ x₂ y' lam',
      ‖fApprox x₁ y' lam' - fApprox x₂ y' lam'‖ ≤ LApprox * ‖x₁ - x₂‖)
    (reconstructY : EuclideanSpace ℝ (Fin (m * ny)) → ℝ → EuclideanSpace ℝ (Fin ny))
    (hrec_cont : Continuous (Function.uncurry reconstructY))
    (κ : Fin P.numSteps → ℝ) (hκ_nonneg : ∀ n : Fin P.numSteps, 0 ≤ κ n)
    (hy_approx : ∀ n : Fin P.numSteps, ∀ s ∈ Set.Icc 0 (P.stepSize n),
      ‖y (P.node n.castSucc + s) -
        reconstructY (flattenSensors (sampleSensors (S n) y (P.node n.castSucc))) s‖ ≤ κ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin (nx + m * ny + np + 1)) ℝ) (b₁ : Fin N → ℝ)
      (W₂ : Matrix (Fin nx) (Fin N) ℝ) (b₂ : Fin nx → ℝ),
      ∀ k : Fin (P.numSteps + 1),
        ‖solutionOp f T x₀ y lam (P.node k) -
          deepONetScheme
            (fun n z ↦
              compactUATApproxStepOp fApprox P S y lam reconstructY n z +
                compactUATResidualStepOp W₁ b₁ W₂ b₂ P S y lam n z) x₀ k.val‖ ≤
          (1 - Real.exp (L * h) ^ k.val) / (1 - Real.exp (L * h)) *
              maxStepInputError P L κ +
            (1 - Real.exp (L * h) ^ k.val) / (1 - Real.exp (L * h)) * ε := by
  let yFlat : Fin P.numSteps → EuclideanSpace ℝ (Fin (m * ny)) := fun n ↦
    flattenSensors (sampleSensors (S n) y (P.node n.castSucc))
  let yLocal : Fin P.numSteps → ℝ → EuclideanSpace ℝ (Fin ny) := fun n ↦ reconstructY (yFlat n)
  let Φ_exact : ℕ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) := fun n z ↦
    if hn : n < P.numSteps then
      localSolutionOp f (P.stepSize ⟨n, hn⟩) z (yLocal ⟨n, hn⟩) lam (P.stepSize ⟨n, hn⟩)
    else z
  let Φ_approx := compactUATApproxStepOp fApprox P S y lam reconstructY
  let xTilde : ℕ → EuclideanSpace ℝ (Fin nx) := deepONetScheme Φ_exact x₀
  let r : ℝ := Real.exp (L * h)
  let M_tilde : ℝ := ∑ k : Fin (P.numSteps + 1), ‖xTilde k.val‖
  let R_x : ℝ := M_tilde + (∑ j ∈ Finset.range P.numSteps, r ^ j) * ε
  let B_x : Set (EuclideanSpace ℝ (Fin nx)) := Metric.closedBall 0 R_x
  let K : Set (EuclideanSpace ℝ (Fin (nx + m * ny + np + 1))) :=
    ⋃ n : Fin P.numSteps, (fun z ↦ packBranchStepVec z (yFlat n) lam (P.stepSize n)) '' B_x
  have hK : IsCompact K := isCompact_iUnion fun n ↦
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin nx)) R_x).image
      (continuous_packBranchStepVec_fst (yFlat n) lam (P.stepSize n))
  have hK_step : ∀ v ∈ K, v ⟨nx + m * ny + np, Nat.lt_succ_self _⟩ ∈ Set.Icc 0 h := by
    rintro v hv
    rw [Set.mem_iUnion] at hv
    rcases hv with ⟨n, z, _, rfl⟩
    rw [packBranchStepVec_step]
    exact ⟨P.stepSize_nonneg n, P.stepSize_le n⟩
  obtain ⟨N, W₁, b₁, W₂, b₂, hnet⟩ :=
    exists_residual_nn_approx_compact_with_step f fApprox P.h_pos.le hL.le hLApprox
      hf_cont hf_lip_x hfApprox_cont hfApprox_lip_x reconstructY hrec_cont hK hK_step hε
  refine ⟨N, W₁, b₁, W₂, b₂, ?_⟩
  let R := compactUATResidualStepOp W₁ b₁ W₂ b₂ P S y lam
  let xHat := deepONetScheme (fun n z ↦ Φ_approx n z + R n z) x₀
  have hball : ∀ n : Fin P.numSteps, ∀ z ∈ B_x,
      ‖Φ_approx n.val z + R n.val z -
        localSolutionOp f (P.stepSize n) z (yLocal n) lam (P.stepSize n)‖ ≤ ε := by
    intro n z hz
    have hv : packBranchStepVec z (yFlat n) lam (P.stepSize n) ∈ K :=
      Set.mem_iUnion.mpr ⟨n, z, hz, rfl⟩
    have happrox_z := hnet _ hv
    dsimp only at happrox_z
    rw [splitBranchVec_packBranchStepVec, packBranchStepVec_step] at happrox_z
    have happrox_eq : Φ_approx n.val z + R n.val z -
        localSolutionOp f (P.stepSize n) z (yLocal n) lam (P.stepSize n) =
        evalEuclidVec (d := nx + m * ny + np + 1) (m := nx)
          (singleHiddenLayerVec W₁ b₁ W₂ b₂) Real.sigmoid rfl rfl
          (packBranchStepVec z (yFlat n) lam (P.stepSize n)) -
        (localSolutionOp f (P.stepSize n) z (reconstructY (yFlat n)) lam (P.stepSize n) -
          localSolutionOp fApprox (P.stepSize n) z (reconstructY (yFlat n)) lam
            (P.stepSize n)) := by
      simp only [Φ_approx, R, compactUATApproxStepOp, compactUATResidualStepOp,
        n.isLt, ↓reduceDIte, Fin.eta, approxModelLocalOp_def, yLocal, yFlat]
      abel
    rw [happrox_eq]
    exact happrox_z.le
  have hyLocal_cont : ∀ n : Fin P.numSteps, ContinuousOn (yLocal n) (Set.Icc 0 (P.stepSize n)) :=
    fun n ↦ (hrec_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hsum_nn : 0 ≤ (∑ j ∈ Finset.range P.numSteps, r ^ j) * ε :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (Real.exp_pos _).le _) hε.le
  have hinv : ∀ m : ℕ, m ≤ P.numSteps →
      ‖xHat m - xTilde m‖ ≤ (∑ j ∈ Finset.range m, r ^ j) * ε ∧ xHat m ∈ B_x := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0_eq : xHat 0 = xTilde 0 := by simp [xHat, xTilde]
      have hnorm0 : ‖xHat 0‖ ≤ R_x := by
        rw [h0_eq]
        exact (norm_le_sum_fin xTilde (Nat.zero_le P.numSteps)).trans
          (le_add_of_nonneg_right hsum_nn)
      refine ⟨by rw [h0_eq, sub_self, norm_zero]; positivity, ?_⟩
      simpa [B_x, Metric.mem_closedBall, dist_zero_right] using hnorm0
    | succ m ih =>
      intro hm
      obtain ⟨hx_dist, hx_mem⟩ := ih (Nat.le_of_succ_le hm)
      have hm_lt : m < P.numSteps := hm
      let n : Fin P.numSteps := ⟨m, hm_lt⟩
      have hΦ_eq : ∀ z, Φ_exact m z =
          localSolutionOp f (P.stepSize n) z (yLocal n) lam (P.stepSize n) := fun z ↦ by
        change (if hn : m < P.numSteps then _ else _) = _; rw [dite_eq_left hm_lt]
      have hstep_err : ‖Φ_approx m (xHat m) + R m (xHat m) - Φ_exact m (xHat m)‖ ≤ ε := by
        rw [hΦ_eq]; exact hball n (xHat m) hx_mem
      have hF_cont : ContinuousOn
          (fun p : ℝ × EuclideanSpace ℝ (Fin nx) ↦ f p.2 (yLocal n p.1) lam)
          (Set.Icc 0 h ×ˢ Set.univ) :=
        (hf_cont.comp (continuous_snd.prodMk
          ((hrec_cont.comp (continuous_const.prodMk continuous_fst)).prodMk
            continuous_const))).continuousOn
      have hlip : ‖Φ_exact m (xHat m) - Φ_exact m (xTilde m)‖ ≤ r * ‖xHat m - xTilde m‖ := by
        rw [hΦ_eq, hΦ_eq]
        exact norm_localSolutionOp_sub_le f ⟨P.stepSize_nonneg n, P.stepSize_le n⟩ hL.le
          (xHat m) (xTilde m) (yLocal n) lam hF_cont (fun _ _ w₁ w₂ ↦ hf_lip_x w₁ w₂ _ _)
      have hdiff_eq : xHat (m + 1) - xTilde (m + 1) =
          (Φ_approx m (xHat m) + R m (xHat m) - Φ_exact m (xHat m)) +
            (Φ_exact m (xHat m) - Φ_exact m (xTilde m)) := by
        dsimp only [xHat, xTilde]; rw [deepONetScheme_succ, deepONetScheme_succ]; abel
      have hsum_succ :
          ε + r * ((∑ j ∈ Finset.range m, r ^ j) * ε) =
            (∑ j ∈ Finset.range (m + 1), r ^ j) * ε := by
        rw [Finset.sum_range_succ', pow_zero, add_mul, one_mul,
          show (∑ x ∈ Finset.range m, r ^ (x + 1)) = r * ∑ x ∈ Finset.range m, r ^ x by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ pow_succ' r j]
        ring
      have hdist_succ : ‖xHat (m + 1) - xTilde (m + 1)‖ ≤
          (∑ j ∈ Finset.range (m + 1), r ^ j) * ε := by
        rw [hdiff_eq]
        calc ‖(Φ_approx m (xHat m) + R m (xHat m) - Φ_exact m (xHat m)) +
              (Φ_exact m (xHat m) - Φ_exact m (xTilde m))‖
            ≤ ‖Φ_approx m (xHat m) + R m (xHat m) - Φ_exact m (xHat m)‖ +
                ‖Φ_exact m (xHat m) - Φ_exact m (xTilde m)‖ := norm_add_le _ _
          _ ≤ ε + r * ‖xHat m - xTilde m‖ := add_le_add hstep_err hlip
          _ ≤ ε + r * ((∑ j ∈ Finset.range m, r ^ j) * ε) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hx_dist (Real.exp_pos _).le)
          _ = (∑ j ∈ Finset.range (m + 1), r ^ j) * ε := hsum_succ
      have htri : ‖xHat (m + 1)‖ ≤ ‖xHat (m + 1) - xTilde (m + 1)‖ + ‖xTilde (m + 1)‖ := by
        simpa [sub_add_cancel] using norm_add_le (xHat (m + 1) - xTilde (m + 1)) (xTilde (m + 1))
      have hsum_le : (∑ j ∈ Finset.range (m + 1), r ^ j) * ε ≤
          (∑ j ∈ Finset.range P.numSteps, r ^ j) * ε :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
          fun _ _ _ ↦ pow_nonneg (Real.exp_pos _).le _) hε.le
      have hnorm_le : ‖xHat (m + 1)‖ ≤ R_x := by
        linarith only [htri, hdist_succ, hsum_le, norm_le_sum_fin xTilde hm]
      exact ⟨hdist_succ, by simpa [B_x, Metric.mem_closedBall, dist_zero_right] using hnorm_le⟩
  have hres_approx : ∀ n : Fin P.numSteps,
      ‖Φ_approx n.val (xHat n.val) + R n.val (xHat n.val) -
        localSolutionOp f (P.stepSize n) (xHat n.val) (yLocal n) lam (P.stepSize n)‖ ≤ ε :=
    fun n ↦ hball n (xHat n.val) (hinv n.val n.isLt.le).2
  exact fun k ↦ cumulative_error_bound_of_ode_lip f P hL x₀ y lam hy_cont
    (fun x₁ x₂ y' ↦ hf_lip_x x₁ x₂ y' lam) hf_lip_y yLocal hyLocal_cont κ hκ_nonneg hy_approx
    Φ_approx R xHat hres_approx rfl (fun _ ↦ rfl) k

end RepairedErrorAnalysis

/-! ### 2. Compiling Counterexamples for Section 4.3 Statement Discrepancies -/

section Counterexamples

/-- Linear-growth ODE vector field `f(x, y, λ) = x` on `ℝ^1`. -/
@[expose] def linGrowthField (x _y _lam : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  x

/-- Evaluation formula for `linGrowthField`. -/
@[simp]
lemma linGrowthField_apply (x y lam : EuclideanSpace ℝ (Fin 1)) :
    linGrowthField x y lam = x := rfl

/-- Constant unit vector field `f(x, y, λ) = 1` on `ℝ^1`. -/
@[expose] def constOneField (_x _y _lam : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1]

/-- Evaluation formula for `constOneField`. -/
@[simp]
lemma constOneField_apply (x y lam : EuclideanSpace ℝ (Fin 1)) :
    constOneField x y lam = WithLp.toLp 2 ![1] := rfl

/-- Zero approximate model vector field `f_approx(x, y, λ) = 0` on `ℝ^1`. -/
@[expose] def zeroField (_x _y _lam : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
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
        ε < ‖evalEuclidVec (d := 3) (m := 1)
          (singleHiddenLayerVec W₁ b₁ W₂ b₂) Real.sigmoid rfl rfl v -
          (fun p ↦ residualOp linGrowthField zeroField 1 p.1 (fun _ ↦ 0) p.2.2 1)
            (splitBranchVec (nx := 1) (m := 1) (ny := 1) (np := 1) v)‖) := by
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
      ∀ (n : Fin nonUniformTwoStepPartition.numSteps)
        (z lam : EuclideanSpace ℝ (Fin 1)),
        ‖G_eps z
            (flattenSensors (sampleSensors
              (⟨one_pos, fun _ ↦ 0, fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩ :
                SensorDiscretization 1 1)
              (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
              (nonUniformTwoStepPartition.node n.castSucc)))
            lam -
          residualOp constOneField zeroField (nonUniformTwoStepPartition.stepSize n)
            z (fun _ ↦ 0) lam (nonUniformTwoStepPartition.stepSize n)‖ < 1 / 4) := by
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

/-- Uniform 2-step partition of `[0, 2]` with step size `1`. -/
@[expose] noncomputable def uniformTwoStepPartition : TimePartition (2 * (1 : ℝ)) 1 :=
  TimePartition.uniform 2 (by norm_num) (1 : ℝ) (by norm_num)

/-- Zero-order sensor discretization at the left endpoint of each step of `P`. -/
@[expose] noncomputable def uniformZeroOrderSensors {T h : ℝ} (P : TimePartition T h) :
    ∀ n : Fin P.numSteps, SensorDiscretization 1 (P.stepSize n) :=
  fun n ↦ SensorDiscretization.zeroOrder (P.stepSize n) (P.stepSize_nonneg n)

/-- Biased baseline solver `z ↦ z + 1 / 2` used in `erratum_solver_error_counterexample`. -/
@[expose] noncomputable def halfShiftApproxStepOp (_n : ℕ) (z : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  z + WithLp.toLp 2 ![1 / 2]

/-- **Counterexample to the `δApprox = 0` scheme error bound under approximate baseline solvers**:
on `x'(t) = 1`, `f_approx = 0` over `[0, 2]` with uniform step `h_n = 1`, `exactConstOneResidualNet`
achieves zero residual approximation error (`ε = 0`), yet pairing it with a baseline numerical
solver `approxStepOp n z = z + 1 / 2` (incurring baseline solver discrepancy `δApprox = 1 / 2`
against `approxModelLocalOp zeroField 1 z = z`) produces trajectory error `1 / 2` at `t_1 = 1`
and `1` at `t_2 = 2`, violating any bound with `δApprox = 0`. -/
theorem erratum_solver_error_counterexample :
    (∀ (n : Fin uniformTwoStepPartition.numSteps) (z : EuclideanSpace ℝ (Fin 1)),
      exactConstOneResidualNet.eval z
        (flattenSensors (sampleSensors (uniformZeroOrderSensors uniformTwoStepPartition n)
          (fun _ ↦ 0) (uniformTwoStepPartition.node n.castSucc)))
        (uniformZeroOrderSensors uniformTwoStepPartition n).loc 0
        (uniformTwoStepPartition.stepSize n) =
        residualOp constOneField zeroField (uniformTwoStepPartition.stepSize n) z
          (fun _ ↦ 0) 0 (uniformTwoStepPartition.stepSize n)) ∧
    (∀ (n : Fin uniformTwoStepPartition.numSteps) (z : EuclideanSpace ℝ (Fin 1)),
      ‖halfShiftApproxStepOp n.val z -
        approxModelLocalOp zeroField (uniformTwoStepPartition.stepSize n) z
          (fun _ ↦ 0) 0 (uniformTwoStepPartition.stepSize n)‖ = 1 / 2) ∧
    ‖solutionOp constOneField (2 * (1 : ℝ)) 0 (fun _ ↦ 0) 0 (uniformTwoStepPartition.node 1) -
      deepONetScheme
        (residualDeepONetStepOp halfShiftApproxStepOp exactConstOneResidualNet
          uniformTwoStepPartition (uniformZeroOrderSensors uniformTwoStepPartition)
          (fun _ ↦ 0) 0) 0 1‖ = 1 / 2 ∧
    ‖solutionOp constOneField (2 * (1 : ℝ)) 0 (fun _ ↦ 0) 0 (uniformTwoStepPartition.node 2) -
      deepONetScheme
        (residualDeepONetStepOp halfShiftApproxStepOp exactConstOneResidualNet
          uniformTwoStepPartition (uniformZeroOrderSensors uniformTwoStepPartition)
          (fun _ ↦ 0) 0) 0 2‖ = 1 := by
  let P := uniformTwoStepPartition
  let S := uniformZeroOrderSensors uniformTwoStepPartition
  let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let approxStepOp := halfShiftApproxStepOp
  let xHat :=
    deepONetScheme (residualDeepONetStepOp approxStepOp exactConstOneResidualNet P S y 0) 0
  have hstep1 : ∀ n : Fin P.numSteps, P.stepSize n = 1 :=
    fun n ↦ TimePartition.stepSize_uniform 2 (by norm_num) (1 : ℝ) (by norm_num) n
  have hsol : ∀ t ∈ Set.Icc (0 : ℝ) (2 * (1 : ℝ)),
      solutionOp constOneField (2 * (1 : ℝ)) 0 y 0 t = WithLp.toLp 2 ![t] := by
    intro t ht
    let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ WithLp.toLp 2 ![s]
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) (2 * (1 : ℝ)),
        HasDerivWithinAt γ (constOneField (γ s) (y s) 0)
          (Set.Icc 0 (2 * (1 : ℝ))) s := fun s _ ↦ by
      have hid := (hasDerivAt_id s).smul_const (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))
      convert hid.hasDerivWithinAt using 1
      · ext r i; fin_cases i; simp [γ]
      · simp
    exact (eq_solutionOp_of_hasDerivWithinAt constOneField (by norm_num) 0 y 0 (K := 0)
      continuousOn_const (fun _ _ w₁ w₂ ↦ by simp) (by ext i; fin_cases i; simp [γ])
      hderiv ht).symm
  let n0 : Fin P.numSteps := ⟨0, P.numSteps_pos⟩
  let n1 : Fin P.numSteps := ⟨1, show 1 < P.numSteps from Nat.one_lt_two⟩
  have hx1 : xHat 1 = WithLp.toLp 2 ![3 / 2] := by
    have hstep0 := residualDeepONetStepOp_lt approxStepOp exactConstOneResidualNet P S y 0 n0 0
    change residualDeepONetStepOp approxStepOp exactConstOneResidualNet P S y 0 0 0 = _ at hstep0
    dsimp only [xHat]
    rw [deepONetScheme_succ, deepONetScheme_zero, hstep0, exactConstOneResidualNet_eval]
    ext i; fin_cases i; simp [approxStepOp, halfShiftApproxStepOp]; norm_num
  refine ⟨fun n z ↦ ?_, fun n z ↦ ?_, ?_, ?_⟩
  · rw [exactConstOneResidualNet_eval, residualOp_def,
      localSolutionOp_constOne (P.stepSize_nonneg n),
      localSolutionOp_zeroField (P.stepSize_nonneg n), add_sub_cancel_left, hstep1 n]
  · rw [approxModelLocalOp_def, localSolutionOp_zeroField (P.stepSize_nonneg n),
      show approxStepOp n.val z - z = WithLp.toLp 2 ![1 / 2] by
        simp [approxStepOp, halfShiftApproxStepOp],
      norm_fin1_eq_abs]
    norm_num
  · have hnode1 : P.node 1 = 1 := by
      change ((1 : Fin 3).val : ℝ) * 1 = 1; norm_num
    change ‖solutionOp constOneField (2 * (1 : ℝ)) 0 y 0 (P.node 1) - xHat 1‖ = 1 / 2
    rw [hx1, hnode1, hsol 1 ⟨zero_le_one, by norm_num⟩,
      show (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) - WithLp.toLp 2 ![3 / 2] =
          WithLp.toLp 2 ![-1 / 2] by ext i; fin_cases i; simp; norm_num,
      norm_fin1_eq_abs]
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
      ext i; fin_cases i; simp [approxStepOp, halfShiftApproxStepOp]; norm_num
    have hnode2 : P.node 2 = 2 := by
      change ((2 : Fin 3).val : ℝ) * 1 = 2; norm_num
    change ‖solutionOp constOneField (2 * (1 : ℝ)) 0 y 0 (P.node 2) - xHat 2‖ = 1
    rw [hx2, hnode2, hsol 2 ⟨by norm_num, by norm_num⟩,
      show (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)) - WithLp.toLp 2 ![3] =
          WithLp.toLp 2 ![-1] by ext i; fin_cases i; simp; norm_num,
      norm_fin1_eq_abs]
    norm_num

/-- **Joint Non-Vacuity Witness for `exists_compact_uat_cumulative_error_bound`**: instantiates
the compact-UAT + cumulative error composition theorem on the unbounded-residual linear-growth ODE
`linGrowthField` (`f(x, y, λ) = x`), `zeroField` (`f_approx = 0`), and the non-uniform partition
`nonUniformTwoStepPartition`, showing that restricting to the invariant compact state ball restores
finite-width `Real.sigmoid` universal approximation and the full cumulative error bound even though
no global network exists (`erratum_global_uat_counterexample`). -/
theorem exists_linGrowth_compact_uat_cumulative_error_witness :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin 4) ℝ) (b₁ : Fin N → ℝ)
      (W₂ : Matrix (Fin 1) (Fin N) ℝ) (b₂ : Fin 1 → ℝ),
      ∀ k : Fin (nonUniformTwoStepPartition.numSteps + 1),
        ‖solutionOp linGrowthField (3 / 2) (WithLp.toLp 2 ![1]) (fun _ ↦ 0) 0
            (nonUniformTwoStepPartition.node k) -
          deepONetScheme
            (fun n z ↦
              compactUATApproxStepOp zeroField nonUniformTwoStepPartition
                (uniformZeroOrderSensors nonUniformTwoStepPartition)
                (fun _ ↦ 0) 0 (fun _ _ ↦ 0) n z +
              compactUATResidualStepOp (nx := 1) (ny := 1) (m := 1) (np := 1)
                W₁ b₁ W₂ b₂ nonUniformTwoStepPartition
                (uniformZeroOrderSensors nonUniformTwoStepPartition)
                (fun _ ↦ 0) 0 n z)
            (WithLp.toLp 2 ![1]) k.val‖ ≤
          (1 - Real.exp (1 * 1) ^ k.val) / (1 - Real.exp (1 * 1)) *
              maxStepInputError nonUniformTwoStepPartition 1 (fun _ ↦ 0) +
            (1 - Real.exp (1 * 1) ^ k.val) / (1 - Real.exp (1 * 1)) * (1 / 8 : ℝ) := by
  exact exists_compact_uat_cumulative_error_bound (nx := 1) (ny := 1) (m := 1) (np := 1)
    linGrowthField zeroField nonUniformTwoStepPartition one_pos zero_le_one
    (uniformZeroOrderSensors nonUniformTwoStepPartition) (WithLp.toLp 2 ![1]) (fun _ ↦ 0) 0
    continuousOn_const continuous_fst (fun x₁ x₂ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    continuous_const (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ 0) continuous_const
    (fun _ ↦ 0) (fun _ ↦ le_rfl) (fun _ _ _ ↦ by simp) (by norm_num : (0 : ℝ) < 1 / 8)

end Counterexamples

/-! ### 3. End-to-End Specialization to Section 6 Synchronous Generators -/

section SynchronousGeneratorSpecialization

/-- Coordinatewise clamping of a vector `v : EuclideanSpace ℝ (Fin d)` onto the compact box
`∏ i, [lo i, hi i]`. -/
@[expose] def clampEuclideanBox {d : ℕ} (lo hi : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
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
    (hyLocal_cont : ∀ n : Fin P.numSteps, ContinuousOn (yLocal n) (Set.Icc 0 (P.stepSize n)))
    (κ : Fin P.numSteps → ℝ) (hκ_nonneg : ∀ n : Fin P.numSteps, 0 ≤ κ n)
    (hy_approx : ∀ n : Fin P.numSteps, ∀ s ∈ Set.Icc 0 (P.stepSize n),
      ‖y (P.node n.castSucc + s) - yLocal n s‖ ≤ κ n)
    (Φ_approx R : ℕ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    {ε : ℝ}
    (xHat : ℕ → EuclideanSpace ℝ (Fin 4))
    (hres_approx : ∀ n : Fin P.numSteps,
      ‖Φ_approx n.val (xHat n.val) + R n.val (xHat n.val) -
        localSolutionOp (boundedTwoAxisVectorField g xLo xHi yLo yHi)
          (P.stepSize n) (xHat n.val) (yLocal n) 0 (P.stepSize n)‖ ≤ ε)
    (hxHat₀ : xHat 0 = x₀)
    (hxHat_step : ∀ n : Fin P.numSteps,
      xHat (n.val + 1) = Φ_approx n.val (xHat n.val) + R n.val (xHat n.val))
    (k : Fin (P.numSteps + 1)) :
    ‖solutionOp (boundedTwoAxisVectorField g xLo xHi yLo yHi) T x₀ y 0 (P.node k) - xHat k.val‖ ≤
      (1 - Real.exp (boundedTwoAxisLipConst g xLo xHi yLo yHi * h) ^ k.val) /
          (1 - Real.exp (boundedTwoAxisLipConst g xLo xHi yLo yHi * h)) *
        maxStepInputError P (boundedTwoAxisLipConst g xLo xHi yLo yHi) κ +
      (1 - Real.exp (boundedTwoAxisLipConst g xLo xHi yLo yHi * h) ^ k.val) /
          (1 - Real.exp (boundedTwoAxisLipConst g xLo xHi yLo yHi * h)) * ε := by
  let L := boundedTwoAxisLipConst g xLo xHi yLo yHi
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
    yLocal hyLocal_cont κ hκ_nonneg hy_approx Φ_approx R xHat hres_approx hxHat₀ hxHat_step k

/-- Lower state-box coordinate bounds for `generatorStateBox`. -/
@[expose] noncomputable def witnessStateBoxLo : Fin 4 → ℝ := ![0, -1, -Real.pi, 0]

/-- Upper state-box coordinate bounds for `generatorStateBox`. -/
@[expose] noncomputable def witnessStateBoxHi : Fin 4 → ℝ := ![3 / 2, 1, 4 * Real.pi, Real.pi / 2]

/-- Lower input-box coordinate bounds for `generatorInputBox`. -/
@[expose] def witnessInputBoxLo : Fin 2 → ℝ := ![-1, -1]

/-- Upper input-box coordinate bounds for `generatorInputBox`. -/
@[expose] def witnessInputBoxHi : Fin 2 → ℝ := ![3, 1]

/-- Uniform 2-step partition of `[0, 1]` with step size `1 / 2`. -/
@[expose] noncomputable def witnessTwoAxisPartition : TimePartition (2 * (1 / 2 : ℝ)) (1 / 2 : ℝ) :=
  TimePartition.uniform 2 (by norm_num) (1 / 2 : ℝ) (by norm_num)

/-- **Joint Non-Vacuity Witness on the Section 6 Synchronous Generator**: instantiates
`twoAxis_cumulative_error_bound` on `witnessGenerator`, `witnessEquilibriumState`,
`witnessInfiniteBus`, and the `β = 1 / 2` damped approximate generator
`dampedApproxGenerator witnessGenerator (1 / 2)` over `generatorStateBox` and
`generatorInputBox`, verifying that the vector fields agree with `twoAxisVectorField` at the
equilibrium point and all cumulative error hypotheses hold simultaneously. -/
theorem exists_twoAxis_cumulative_error_witness :
    boundedTwoAxisVectorField witnessGenerator witnessStateBoxLo witnessStateBoxHi
        witnessInputBoxLo witnessInputBoxHi witnessEquilibriumState
        (infiniteBusCurrents witnessInfiniteBus witnessEquilibriumState) 0 =
      twoAxisVectorField witnessGenerator witnessEquilibriumState
        (infiniteBusCurrents witnessInfiniteBus witnessEquilibriumState) ∧
    boundedTwoAxisVectorField (dampedApproxGenerator witnessGenerator (1 / 2))
        witnessStateBoxLo witnessStateBoxHi witnessInputBoxLo witnessInputBoxHi
        witnessEquilibriumState
        (infiniteBusCurrents witnessInfiniteBus witnessEquilibriumState) 0 =
      twoAxisVectorField (dampedApproxGenerator witnessGenerator (1 / 2))
        witnessEquilibriumState
        (infiniteBusCurrents witnessInfiniteBus witnessEquilibriumState) ∧
    (∃ (Φ_approx R : ℕ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
       (xHat : ℕ → EuclideanSpace ℝ (Fin 4)),
      (∀ n : Fin witnessTwoAxisPartition.numSteps, ∀ z,
        ‖Φ_approx n.val z + R n.val z -
          localSolutionOp
            (boundedTwoAxisVectorField witnessGenerator witnessStateBoxLo witnessStateBoxHi
              witnessInputBoxLo witnessInputBoxHi)
            (witnessTwoAxisPartition.stepSize n) z
            (fun _ ↦ infiniteBusCurrents witnessInfiniteBus witnessEquilibriumState) 0
            (witnessTwoAxisPartition.stepSize n)‖ ≤ (1 / 8 : ℝ)) ∧
      xHat 0 = witnessEquilibriumState ∧
      (∀ n : Fin witnessTwoAxisPartition.numSteps,
        xHat (n.val + 1) = Φ_approx n.val (xHat n.val) + R n.val (xHat n.val)) ∧
      ‖solutionOp
          (boundedTwoAxisVectorField witnessGenerator witnessStateBoxLo witnessStateBoxHi
            witnessInputBoxLo witnessInputBoxHi)
          (2 * (1 / 2 : ℝ)) witnessEquilibriumState
          (fun _ ↦ infiniteBusCurrents witnessInfiniteBus witnessEquilibriumState) 0
          (witnessTwoAxisPartition.node
            ⟨witnessTwoAxisPartition.numSteps,
              Nat.lt_succ_self witnessTwoAxisPartition.numSteps⟩) -
          xHat witnessTwoAxisPartition.numSteps‖ ≤
        (1 - Real.exp (boundedTwoAxisLipConst witnessGenerator witnessStateBoxLo witnessStateBoxHi
              witnessInputBoxLo witnessInputBoxHi * (1 / 2 : ℝ)) ^
            witnessTwoAxisPartition.numSteps) /
          (1 - Real.exp (boundedTwoAxisLipConst witnessGenerator witnessStateBoxLo witnessStateBoxHi
              witnessInputBoxLo witnessInputBoxHi * (1 / 2 : ℝ))) *
          maxStepInputError witnessTwoAxisPartition
            (boundedTwoAxisLipConst witnessGenerator witnessStateBoxLo witnessStateBoxHi
              witnessInputBoxLo witnessInputBoxHi) (fun _ ↦ 0) +
        (1 - Real.exp (boundedTwoAxisLipConst witnessGenerator witnessStateBoxLo witnessStateBoxHi
              witnessInputBoxLo witnessInputBoxHi * (1 / 2 : ℝ)) ^
            witnessTwoAxisPartition.numSteps) /
          (1 - Real.exp (boundedTwoAxisLipConst witnessGenerator witnessStateBoxLo witnessStateBoxHi
              witnessInputBoxLo witnessInputBoxHi * (1 / 2 : ℝ))) * (1 / 8 : ℝ)) := by
  let xLo := witnessStateBoxLo
  let xHi := witnessStateBoxHi
  let yLo := witnessInputBoxLo
  let yHi := witnessInputBoxHi
  let gApprox := dampedApproxGenerator witnessGenerator (1 / 2)
  let fTrue := boundedTwoAxisVectorField witnessGenerator xLo xHi yLo yHi
  let fApprox := boundedTwoAxisVectorField gApprox xLo xHi yLo yHi
  let yStar := infiniteBusCurrents witnessInfiniteBus witnessEquilibriumState
  let P := witnessTwoAxisPartition
  have hx_le : ∀ i : Fin 4, xLo i ≤ xHi i := fun i ↦ by
    fin_cases i
    · change (0 : ℝ) ≤ 3 / 2; norm_num
    · change (-1 : ℝ) ≤ 1; norm_num
    · change -Real.pi ≤ 4 * Real.pi; linarith [Real.pi_pos]
    · change (0 : ℝ) ≤ Real.pi / 2; positivity
  have hy_le : ∀ j : Fin 2, yLo j ≤ yHi j := fun j ↦ by
    fin_cases j <;> [norm_num [yLo, yHi, witnessInputBoxLo, witnessInputBoxHi];
      norm_num [yLo, yHi, witnessInputBoxLo, witnessInputBoxHi]]
  have hx_mem : ∀ i : Fin 4, witnessEquilibriumState i ∈ Set.Icc (xLo i) (xHi i) := fun i ↦ by
    have hbox := witnessEquilibriumState_mem_box
    fin_cases i <;> first | exact hbox.1 | exact hbox.2.1 | exact hbox.2.2.1 | exact hbox.2.2.2
  have hy_mem : ∀ j : Fin 2, yStar j ∈ Set.Icc (yLo j) (yHi j) := fun j ↦ by
    have hbox := witnessEquilibriumCurrents_mem_box
    fin_cases j <;> first | exact hbox.1 | exact hbox.2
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
    simp only [Φ_approx, R, n.isLt, ↓reduceDIte, Fin.eta, add_sub_cancel, sub_self, norm_zero]
    norm_num
  refine ⟨Φ_approx, R, xHat, hres, rfl, fun _ ↦ rfl, ?_⟩
  exact twoAxis_cumulative_error_bound witnessGenerator xLo xHi yLo yHi hx_le hy_le P
    witnessEquilibriumState (fun _ ↦ yStar) continuousOn_const (fun _ _ ↦ yStar)
    (fun _ ↦ continuousOn_const) (fun _ ↦ (0 : ℝ)) (fun _ ↦ le_rfl)
    (fun _ _ _ ↦ by rw [sub_self, norm_zero]) Φ_approx R xHat
    (fun n ↦ hres n (xHat n.val)) rfl (fun _ ↦ rfl)
    ⟨P.numSteps, Nat.lt_succ_self P.numSteps⟩

end SynchronousGeneratorSpecialization

end Papers.arxiv_2301_12538
