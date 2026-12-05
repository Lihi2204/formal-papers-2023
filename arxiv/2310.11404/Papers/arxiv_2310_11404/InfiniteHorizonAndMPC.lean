module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Gramlich, Carsten W. Scherer, Hannah
   Häring, Christian Ebenbauer, "Synthesis of constrained robust feedback policies and model
   predictive control", arXiv:2310.11404, https://arxiv.org/abs/2310.11404. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11404.RobustFiniteHorizon
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Infinite-Horizon Robust Control and Receding Horizon (MPC) Stability

Formalization of Section 4 (`\eqref{eq:robustinfiniteDP}`, `\eqref{eq:relaxedRobustTailCost}`,
`\eqref{eq:feasibilityForTail}`, Proposition 5, `\eqref{eq:infiniteCostInequality}`, Theorem 6
`thm:infiniteRobustPeakGainControllerSynthesis`, `\eqref{eq:relaxedRobustInfiniteDP}`) and
Section 5 / Appendix C (receding-horizon policy `\pi_j^{\mathrm{MPC}}` and Theorem 7 `thm:MPC`)
of `arXiv:2310.11404` (*Synthesis of constrained robust feedback policies and model predictive
control*).

## Main declarations

- `Papers.«arxiv-2310.11404».IsStationarySystem`: time-invariance `G_k = G_N` for all `k ≥ N`
  (`main.tex:705-715`).
- `Papers.«arxiv-2310.11404».extendTail`: stationary tail extension `(X_0, ..., X_{N-1}, X_N,
  X_N, ...)` (`main.tex:716-719`).
- `Papers.«arxiv-2310.11404».prop_infinite_horizon_robust_inequalities`: Proposition 5
  (`main.tex:740-768`), proving that `\eqref{eq:robustCostInequality}` (`k < N`),
  `\eqref{eq:constraintInequality1}` (`k ≤ N`), and `\eqref{eq:infiniteCostInequality}` imply
  `\eqref{eq:relaxedRobustCostBound}` and `\eqref{eq:feasibility}` for all `k ∈ ℕ`, robust
  constraint satisfaction, and uniform upper bound `ν` on all finite-horizon partial costs.
- `Papers.«arxiv-2310.11404».thm_infinite_robust_peak_gain_controller_synthesis`: Theorem 6
  (`thm:infiniteRobustPeakGainControllerSynthesis`, `main.tex:772-830`).
- `Papers.«arxiv-2310.11404».RelaxedInfiniteDPSol` and `IsRelaxedInfiniteDPFeasible`:
  feasible certificates for the infinite-horizon SDP `\eqref{eq:relaxedRobustInfiniteDP}`.
- `Papers.«arxiv-2310.11404».mpc_step_warm_start`: one-step warm-start shift from `j` to `j + 1`
  with `\nu_{j+1}' = \nu_j - y_jᵀ y_j` (`main.tex:1229-1255`).
- `Papers.«arxiv-2310.11404».thm_mpc_recursive_feasibility_and_convergence` and
  `exists_mpc_closed_loop_trajectory`: Theorem 7 (`thm:MPC`, `main.tex:854-864` and Appendix C),
  establishing recursive feasibility, robust constraint satisfaction, summability
  `∑_{j=0}^∞ y_jᵀ y_j ≤ ν_0`, and convergence `y_j → 0`.

## Formalization notes

- In Theorem 4 (`main.tex:790`), the `(4,4)` block of the inner matrix defining `\widetilde{Q}_N`
  is printed as `\tilde{\nu} I` instead of `I` (unlike `\eqref{eq:infiniteCostInequality}` at
  `main.tex:751` and Theorem 4 at `main.tex:621`); we use `I` so the equivalence holds for all
  `\tilde{\nu} > 0`.
- In `\eqref{eq:robustinfiniteDP}` (`main.tex:702`) and Theorem 6 (`main.tex:784, 800, 806, 820`),
  the uncertainty channel `z` is misprinted with superscript `2` instead of `3`; we use the
  channel-3 matrices `(g_N^3, C_N^3, D_N^{31}, D_N^{32})`.
-/

@[expose] public section

namespace Papers.arxiv_2310_11404

open Matrix Filter Topology
open scoped MatrixOrder

/-! ### 1. Section 4: Infinite-Horizon Robust Control (Proposition 5 & Theorem 6) -/

section InfiniteHorizon

variable {n m l p r s q : ℕ}

/-- Stationarity assumption `G_k = G_N` for all `k ≥ N` (`main.tex:705-715`). -/
def IsStationarySystem (sys : ℕ → UncertainStepData n m l p r s q) (N : ℕ) : Prop :=
  ∀ k ≥ N, sys k = sys N

/-- Time-shifting a system stationary for `k ≥ N` preserves stationarity for `k ≥ N`. -/
theorem IsStationarySystem.shift {sys : ℕ → UncertainStepData n m l p r s q} {N : ℕ}
    (hstat : IsStationarySystem sys N) (j : ℕ) :
    IsStationarySystem (fun k ↦ sys (j + k)) N := by
  intro k hk
  exact (hstat (j + k) (by omega)).trans (hstat (j + N) (by omega)).symm

/-- Constant tail extension `(X_0, ..., X_{N-1}, X_N, X_N, ...)` (`main.tex:716-719`). -/
def extendTail {α : Type*} (seq : ℕ → α) (N : ℕ) : ℕ → α :=
  fun k ↦ if k < N then seq k else seq N

@[simp]
theorem extendTail_of_lt {α : Type*} (seq : ℕ → α) {N k : ℕ} (hk : k < N) :
    extendTail seq N k = seq k := by
  simp [extendTail, hk]

@[simp]
theorem extendTail_of_ge {α : Type*} (seq : ℕ → α) {N k : ℕ} (hk : N ≤ k) :
    extendTail seq N k = seq N := by
  simp [extendTail, not_lt.mpr hk]

/-- Infinite-horizon admissibility of a disturbance sequence `(w_k)_{k=0}^\infty`. -/
def IsInfiniteAdmissibleDisturbanceSeq
    (M_cone : Set (Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ))
    (sys : ℕ → UncertainStepData n m l p r s q) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin l → ℝ) : Prop :=
  ∀ k : ℕ, IsAdmissibleDisturbance M_cone (uncertainChannelOut sys x₀ u w k) (w k)

/-- **Proposition 5 (`main.tex:740-768`)**:
Under stationarity `G_k = G_N` for `k ≥ N` and stationary extensions `(P_k), (K_k), (M_k)` for
`k ≥ N`, the finite family of conditions:
- `\eqref{eq:robustCostInequality}` for `k = 0, ..., N - 1`,
- `\eqref{eq:constraintInequality1}` for `k = 0, ..., N`,
- `\eqref{eq:infiniteCostInequality}` (`robustCostLMI (sys N) (P N) (P N) (K N) (M N)`)
implies `\eqref{eq:relaxedRobustCostBound}` and `\eqref{eq:feasibility}` for all `k ∈ ℕ`,
robust constraint satisfaction on every horizon `T`, and `∑_{k < T} y_kᵀ y_k ≤ ν` whenever
`P N` is positive semidefinite. -/
theorem prop_infinite_horizon_robust_inequalities
    (sys : ℕ → UncertainStepData n m l p r s q) (x₀ : Fin n → ℝ)
    (N : ℕ) (hstat : IsStationarySystem sys N)
    (P : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (hP : ∀ k ≤ N, (P k).IsSymm)
    (hPN_psd : (P N).PosSemidef)
    (K : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    {ν : ℝ} (hν : 0 < ν)
    (M_cone : Set (Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ))
    (M : ℕ → Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ)
    (hM_mem : ∀ k ≤ N, M k ∈ M_cone)
    (hM_symm : ∀ k ≤ N, (M k).IsSymm)
    (hcost : ∀ k < N, robustCostLMI (sys k) (P k) (P (k + 1)) (K k) (M k))
    (htail : robustCostLMI (sys N) (P N) (P N) (K N) (M N))
    (hinit : initialLMI (P 0) x₀ ν)
    (hconstr : ∀ k ≤ N, constraintLMI (sys k).toNominal (P k) (K k) ν) :
    let P_ext := extendTail P N
    let K_ext := extendTail K N
    let M_ext := extendTail M N
    (∀ k : ℕ, ∀ (x : Fin n → ℝ) (w : Fin l → ℝ),
      lyapEval (P_ext (k + 1)) (robustClStateVec (sys k) (K_ext k) *ᵥ Sum.elim (augVec x) w) +
        (robustClPerfMat (sys k) (K_ext k) *ᵥ Sum.elim (augVec x) w ⬝ᵥ
          robustClPerfMat (sys k) (K_ext k) *ᵥ Sum.elim (augVec x) w) +
        quadForm (M_ext k)
          (Sum.elim (robustClChannelMat (sys k) (K_ext k) *ᵥ Sum.elim (augVec x) w) w) ≤
      lyapEval (P_ext k) x) ∧
    (∀ w : ℕ → Fin l → ℝ,
      let u : ℕ → Fin m → ℝ := fun k ↦ K_ext k *ᵥ augVec (robustClosedLoopState sys x₀ K_ext w k)
      IsInfiniteAdmissibleDisturbanceSeq M_cone sys x₀ u w →
        ∀ T : ℕ,
          IsRobustlyFeasible sys x₀ T u w ∧
            (∑ k ∈ Finset.range T,
              uncertainPerfOut sys x₀ u w k ⬝ᵥ uncertainPerfOut sys x₀ u w k) ≤ ν) := by
  dsimp only
  let P_ext := extendTail P N
  let K_ext := extendTail K N
  let M_ext := extendTail M N
  have hP_ext_symm : ∀ k : ℕ, (P_ext k).IsSymm := by
    intro k
    dsimp [P_ext]
    by_cases hk : k < N
    · rw [extendTail_of_lt P hk]; exact hP k (Nat.le_of_lt hk)
    · rw [extendTail_of_ge P (not_lt.mp hk)]; exact hP N (le_refl N)
  have hM_ext_mem : ∀ k : ℕ, M_ext k ∈ M_cone := by
    intro k
    dsimp [M_ext]
    by_cases hk : k < N
    · rw [extendTail_of_lt M hk]; exact hM_mem k (Nat.le_of_lt hk)
    · rw [extendTail_of_ge M (not_lt.mp hk)]; exact hM_mem N (le_refl N)
  have hM_ext_symm : ∀ k : ℕ, (M_ext k).IsSymm := by
    intro k
    dsimp [M_ext]
    by_cases hk : k < N
    · rw [extendTail_of_lt M hk]; exact hM_symm k (Nat.le_of_lt hk)
    · rw [extendTail_of_ge M (not_lt.mp hk)]; exact hM_symm N (le_refl N)
  have hcost_ext :
      ∀ k : ℕ, robustCostLMI (sys k) (P_ext k) (P_ext (k + 1)) (K_ext k) (M_ext k) := by
    intro k
    dsimp [P_ext, K_ext, M_ext]
    by_cases hk : k < N
    · by_cases hk1 : k + 1 < N
      · rw [extendTail_of_lt P hk, extendTail_of_lt P hk1,
          extendTail_of_lt K hk, extendTail_of_lt M hk]
        exact hcost k hk
      · have hkN : k + 1 = N := by omega
        have h1 : extendTail P N k = P k := extendTail_of_lt P hk
        have h2 : extendTail P N (k + 1) = P (k + 1) := by
          rw [hkN, extendTail_of_ge P (le_refl N)]
        have h3 : extendTail K N k = K k := extendTail_of_lt K hk
        have h4 : extendTail M N k = M k := extendTail_of_lt M hk
        rw [h1, h2, h3, h4]
        exact hcost k hk
    · have hge : N ≤ k := not_lt.mp hk
      have hge1 : N ≤ k + 1 := Nat.le_succ_of_le hge
      rw [extendTail_of_ge P hge, extendTail_of_ge P hge1,
        extendTail_of_ge K hge, extendTail_of_ge M hge, hstat k hge]
      exact htail
  have hconstr_ext : ∀ k : ℕ, constraintLMI (sys k).toNominal (P_ext k) (K_ext k) ν := by
    intro k
    dsimp [P_ext, K_ext]
    by_cases hk : k < N
    · rw [extendTail_of_lt P hk, extendTail_of_lt K hk]
      exact hconstr k (Nat.le_of_lt hk)
    · have hge : N ≤ k := not_lt.mp hk
      rw [extendTail_of_ge P hge, extendTail_of_ge K hge, hstat k hge]
      exact hconstr N (le_refl N)
  have hinit_ext : initialLMI (P_ext 0) x₀ ν := by
    dsimp [P_ext]
    by_cases hN : 0 < N
    · rwa [extendTail_of_lt P hN]
    · have hN0 : N = 0 := by omega
      subst hN0
      rwa [extendTail_of_ge P (le_refl 0)]
  refine ⟨fun k x w ↦ ?_, fun w hw_adm T ↦ ?_⟩
  · have hq0 : quadForm (robustCostInequalityMatrix (sys k) (P_ext k) (P_ext (k + 1))
        (K_ext k) (M_ext k)) (Sum.elim (augVec x) w) ≤ 0 := by
      have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (Matrix.le_iff.mp (hcost_ext k))).2 (Sum.elim (augVec x) w)
      simp only [star_trivial, zero_sub, Matrix.neg_mulVec, dotProduct_neg,
        Left.nonneg_neg_iff] at hpsd
      exact hpsd
    rw [quadForm_robustCostInequalityMatrix] at hq0
    linarith
  · let M_hor : ℕ := max T N
    have hM_ge_N : N ≤ M_hor := le_max_right T N
    have hM_ge_T : T ≤ M_hor := le_max_left T N
    have hterm_M : terminalLMI (P_ext M_hor) 0 := by
      dsimp [P_ext]
      rw [terminalLMI_def, Matrix.le_iff, sub_zero, extendTail_of_ge P hM_ge_N]
      exact hPN_psd
    have hfin := (prop_preliminary_robust_inequalities sys x₀ (by ext i j; rfl) M_hor
      P_ext (fun j _ ↦ hP_ext_symm j) K_ext hν M_cone M_ext
      (fun j _ ↦ hM_ext_mem j) (fun j _ ↦ hM_ext_symm j)
      (fun j _ ↦ hcost_ext j) hinit_ext hterm_M
      (fun j _ ↦ hconstr_ext j)).2 w (fun k _ ↦ hw_adm k)
    refine ⟨fun k hk i ↦ hfin.1 k (lt_of_lt_of_le hk hM_ge_T) i, ?_⟩
    have hsum_le :
        (∑ k ∈ Finset.range T,
          uncertainPerfOut sys x₀
            (fun j ↦ K_ext j *ᵥ augVec (robustClosedLoopState sys x₀ K_ext w j)) w k ⬝ᵥ
          uncertainPerfOut sys x₀
            (fun j ↦ K_ext j *ᵥ augVec (robustClosedLoopState sys x₀ K_ext w j)) w k) ≤
        (∑ k ∈ Finset.range M_hor,
          uncertainPerfOut sys x₀
            (fun j ↦ K_ext j *ᵥ augVec (robustClosedLoopState sys x₀ K_ext w j)) w k ⬝ᵥ
          uncertainPerfOut sys x₀
            (fun j ↦ K_ext j *ᵥ augVec (robustClosedLoopState sys x₀ K_ext w j)) w k) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM_ge_T) fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hcost_M :
        (∑ k ∈ Finset.range M_hor,
          uncertainPerfOut sys x₀
            (fun j ↦ K_ext j *ᵥ augVec (robustClosedLoopState sys x₀ K_ext w j)) w k ⬝ᵥ
          uncertainPerfOut sys x₀
            (fun j ↦ K_ext j *ᵥ augVec (robustClosedLoopState sys x₀ K_ext w j)) w k) ≤ ν := by
      simpa [uncertainCost_def, quadForm_def] using hfin.2
    exact le_trans hsum_le hcost_M

/-- **Theorem 6 (`thm:infiniteRobustPeakGainControllerSynthesis`, `main.tex:772-830`)**:
For positive definite `\widetilde{P}_k` (`k ≤ N`), multiplier blocks `M_k` (`k ≤ N`) with
`\widetilde{M}_k = M_k⁻¹`, `P_k = \widetilde{P}_k⁻¹`, `K_k = \widetilde{K}_k P_k`, and
`\tilde{\nu} = \nu⁻¹ > 0`, the infinite-horizon primal conditions `\eqref{eq:robustCostInequality}`
(`k < N`), `\eqref{eq:initialInequality1}`, `\eqref{eq:infiniteCostInequality}` (`k = N`), and
`\eqref{eq:constraintInequality1}` (`k ≤ N`) are equivalent to the LMIs
`\eqref{eq:robustLinearCostInequality}` (`k < N`), `\eqref{eq:linearInitialInequality}`,
`\eqref{eq:infiniteRobustLinearCostInequality}` (`k = N`), and
`\eqref{eq:constraintInequality2}` (`k ≤ N`). -/
theorem thm_infinite_robust_peak_gain_controller_synthesis
    (sys : ℕ → UncertainStepData n m l p r s q) (x₀ : Fin n → ℝ) (N : ℕ)
    (P_tilde : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (hP : ∀ k ≤ N, (P_tilde k).PosDef)
    (K_tilde : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    (M : ℕ → Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ)
    (hM : ∀ k ≤ N, IsMultiplierBlock (M k))
    {ν_tilde : ℝ} (hν : 0 < ν_tilde) :
    let P : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := fun k ↦ (P_tilde k)⁻¹
    let K : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ := fun k ↦ K_tilde k * P k
    let M_tilde : ℕ → Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ := fun k ↦ (M k)⁻¹
    let ν : ℝ := ν_tilde⁻¹
    ((∀ k < N, robustCostLMI (sys k) (P k) (P (k + 1)) (K k) (M k)) ∧
      initialLMI (P 0) x₀ ν ∧
      robustCostLMI (sys N) (P N) (P N) (K N) (M N) ∧
      ∀ k ≤ N, constraintLMI (sys k).toNominal (P k) (K k) ν) ↔
    ((∀ k < N,
        0 ≤ robustLinearCostMatrix (sys k) (P_tilde k) (P_tilde (k + 1))
          (K_tilde k) (M_tilde k)) ∧
      (∃ Z : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ,
        0 ≤ linearInitialMatrix x₀ (P_tilde 0) Z ν_tilde ∧ Z.trace ≤ ν_tilde) ∧
      0 ≤ robustLinearCostMatrix (sys N) (P_tilde N) (P_tilde N) (K_tilde N) (M_tilde N) ∧
      ∀ k ≤ N, ∀ i : Fin s,
        0 ≤ linearConstraintMatrix (sys k).toNominal (P_tilde k) (K_tilde k) ν_tilde i) := by
  dsimp only
  have hcost_iff :
      (∀ k < N, robustCostLMI (sys k) (P_tilde k)⁻¹ (P_tilde (k + 1))⁻¹
        (K_tilde k * (P_tilde k)⁻¹) (M k)) ↔
      ∀ k < N,
        0 ≤ robustLinearCostMatrix (sys k) (P_tilde k) (P_tilde (k + 1))
          (K_tilde k) (M k)⁻¹ := by
    refine forall₂_congr fun k hk ↦ ?_
    exact (thm_robust_peak_gain_controller_synthesis (sys k)
      (hP k (Nat.le_of_lt hk)) (hP (k + 1) (Nat.succ_le_of_lt hk)) (hP N (le_refl N))
      Matrix.PosDef.one (K_tilde k) (hM k (Nat.le_of_lt hk)) hν x₀).1
  have hinit_iff :
      initialLMI (P_tilde 0)⁻¹ x₀ ν_tilde⁻¹ ↔
      ∃ Z : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ,
        0 ≤ linearInitialMatrix x₀ (P_tilde 0) Z ν_tilde ∧ Z.trace ≤ ν_tilde :=
    (thm_robust_peak_gain_controller_synthesis (sys 0)
      (hP 0 (Nat.zero_le N)) (hP 0 (Nat.zero_le N)) (hP N (le_refl N))
      Matrix.PosDef.one (K_tilde 0) (hM 0 (Nat.zero_le N)) hν x₀).2.1
  have htail_iff :
      robustCostLMI (sys N) (P_tilde N)⁻¹ (P_tilde N)⁻¹ (K_tilde N * (P_tilde N)⁻¹) (M N) ↔
      0 ≤ robustLinearCostMatrix (sys N) (P_tilde N) (P_tilde N) (K_tilde N) (M N)⁻¹ :=
    (thm_robust_peak_gain_controller_synthesis (sys N)
      (hP N (le_refl N)) (hP N (le_refl N)) (hP N (le_refl N))
      Matrix.PosDef.one (K_tilde N) (hM N (le_refl N)) hν x₀).1
  have hconstr_iff :
      (∀ k ≤ N, constraintLMI (sys k).toNominal (P_tilde k)⁻¹
        (K_tilde k * (P_tilde k)⁻¹) ν_tilde⁻¹) ↔
      ∀ k ≤ N, ∀ i : Fin s,
        0 ≤ linearConstraintMatrix (sys k).toNominal (P_tilde k) (K_tilde k) ν_tilde i := by
    refine forall₂_congr fun k hk ↦ ?_
    exact (thm_robust_peak_gain_controller_synthesis (sys k)
      (hP k hk) (hP k hk) (hP N (le_refl N))
      Matrix.PosDef.one (K_tilde k) (hM k hk) hν x₀).2.2.2
  rw [hcost_iff, hinit_iff, htail_iff, hconstr_iff]

end InfiniteHorizon

/-! ### 2. Section 5 & Appendix C: Receding Horizon Control with Uncertainty (Theorem 7) -/

section RecedingHorizonMPC

variable {n m l p r s q : ℕ}

/-- Feasible solution to the infinite-horizon synthesis SDP `\eqref{eq:relaxedRobustInfiniteDP}`
(`main.tex:833-838`) at state `\bar{x}` and horizon `N` with multiplier cone `M_cone`. -/
structure RelaxedInfiniteDPSol
    (M_cone : Set (Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ))
    (sys : ℕ → UncertainStepData n m l p r s q)
    (N : ℕ) (xBar : Fin n → ℝ) where
  /-- Dual Lyapunov matrices `\widetilde{P}_k \succ 0` for `k = 0, \dots, N`. -/
  P_tilde : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ
  /-- Dual feedback gain matrices `\widetilde{K}_k` for `k = 0, \dots, N`. -/
  K_tilde : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ
  /-- Dual multiplier matrices `\widetilde{M}_k` for `k = 0, \dots, N`. -/
  M_tilde : ℕ → Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ
  /-- Positive inverse cost-bound scalar `\tilde{\nu} > 0`. -/
  ν_tilde : ℝ
  /-- Epigraph slack matrix `Z` bounding initial value. -/
  Z : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ
  hν_tilde : 0 < ν_tilde
  hP_tilde : ∀ k ≤ N, (P_tilde k).PosDef
  hM_block : ∀ k ≤ N, IsMultiplierBlock (M_tilde k)⁻¹
  hM_mem : ∀ k ≤ N, (M_tilde k)⁻¹ ∈ M_cone
  hcost : ∀ k < N,
    0 ≤ robustLinearCostMatrix (sys k) (P_tilde k) (P_tilde (k + 1)) (K_tilde k) (M_tilde k)
  hconstr : ∀ k ≤ N, ∀ i : Fin s,
    0 ≤ linearConstraintMatrix (sys k).toNominal (P_tilde k) (K_tilde k) ν_tilde i
  hinit : 0 ≤ linearInitialMatrix xBar (P_tilde 0) Z ν_tilde
  hZ_trace : Z.trace ≤ ν_tilde
  htail : 0 ≤ robustLinearCostMatrix (sys N) (P_tilde N) (P_tilde N) (K_tilde N) (M_tilde N)

/-- Feasibility predicate for `\eqref{eq:relaxedRobustInfiniteDP}` at `(sys, \bar{x})`. -/
def IsRelaxedInfiniteDPFeasible
    (M_cone : Set (Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ))
    (sys : ℕ → UncertainStepData n m l p r s q)
    (N : ℕ) (xBar : Fin n → ℝ) : Prop :=
  Nonempty (RelaxedInfiniteDPSol M_cone sys N xBar)

/-- Cost upper bound `ν = \tilde{\nu}^{-1} > 0` certified by a solution of
`\eqref{eq:relaxedRobustInfiniteDP}`. -/
noncomputable def RelaxedInfiniteDPSol.costBound
    {M_cone : Set (Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ)}
    {sys : ℕ → UncertainStepData n m l p r s q} {N : ℕ} {xBar : Fin n → ℝ}
    (sol : RelaxedInfiniteDPSol M_cone sys N xBar) : ℝ :=
  sol.ν_tilde⁻¹

theorem RelaxedInfiniteDPSol.costBound_pos
    {M_cone : Set (Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ)}
    {sys : ℕ → UncertainStepData n m l p r s q} {N : ℕ} {xBar : Fin n → ℝ}
    (sol : RelaxedInfiniteDPSol M_cone sys N xBar) :
    0 < sol.costBound :=
  inv_pos.mpr sol.hν_tilde

/-- Receding-horizon control law `\pi_j^{\mathrm{MPC}}(\bar{x}_j) = \widetilde{K}_{0,j}
\widetilde{P}_{0,j}^{-1} (1; \bar{x}_j)` (`main.tex:844-851`). -/
noncomputable def RelaxedInfiniteDPSol.control
    {M_cone : Set (Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ)}
    {sys : ℕ → UncertainStepData n m l p r s q} {N : ℕ} {xBar : Fin n → ℝ}
    (sol : RelaxedInfiniteDPSol M_cone sys N xBar) : Fin m → ℝ :=
  (sol.K_tilde 0 * (sol.P_tilde 0)⁻¹) *ᵥ augVec xBar

private theorem robustCostLMI_congr {n m l p r s q : ℕ}
    {step₁ step₂ : UncertainStepData n m l p r s q}
    {P₁ P₂ P_next₁ P_next₂ : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ}
    {K₁ K₂ : Matrix (Fin m) (Unit ⊕ Fin n) ℝ}
    {M₁ M₂ : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ}
    (hs : step₁ = step₂) (hP : P₁ = P₂) (hPn : P_next₁ = P_next₂)
    (hK : K₁ = K₂) (hM : M₁ = M₂) :
    robustCostLMI step₁ P₁ P_next₁ K₁ M₁ = robustCostLMI step₂ P₂ P_next₂ K₂ M₂ := by
  subst hs; subst hP; subst hPn; subst hK; subst hM; rfl

private theorem constraintLMI_congr {n m p r s : ℕ}
    {step₁ step₂ : NominalStepData n m p r s}
    {P₁ P₂ : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ}
    {K₁ K₂ : Matrix (Fin m) (Unit ⊕ Fin n) ℝ} {ν₁ ν₂ : ℝ}
    (hs : step₁ = step₂) (hP : P₁ = P₂) (hK : K₁ = K₂) (hν : ν₁ = ν₂) :
    constraintLMI step₁ P₁ K₁ ν₁ = constraintLMI step₂ P₂ K₂ ν₂ := by
  subst hs; subst hP; subst hK; subst hν; rfl

/-- **One-Step Warm-Start Shift Lemma (`main.tex:1229-1255`)**:
Given a feasible solution `sol` of `\eqref{eq:relaxedRobustInfiniteDP}` at step `j` and state
`\bar{x}`, applying `u = sol.control` under any admissible disturbance `w` satisfies all control
constraints at step `j` and yields a shifted feasible solution `sol'` at
`(fun k ↦ sys (j + 1 + k), x_next)` with `sol'.costBound = sol.costBound - y ⬝ᵥ y`. -/
theorem mpc_step_warm_start
    {M_cone : Set (Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ)}
    {sys : ℕ → UncertainStepData n m l p r s q} {N : ℕ}
    (hstat : IsStationarySystem sys N)
    (j : ℕ) (xBar : Fin n → ℝ)
    (sol : RelaxedInfiniteDPSol M_cone (fun k ↦ sys (j + k)) N xBar)
    (w : Fin l → ℝ)
    (hw_adm : IsAdmissibleDisturbance M_cone
      ((sys j).g3 + (sys j).C3 *ᵥ xBar + (sys j).D31 *ᵥ sol.control + (sys j).D32 *ᵥ w) w) :
    let u := sol.control
    let x_next := (sys j).f + (sys j).A *ᵥ xBar + (sys j).B1 *ᵥ u + (sys j).B2 *ᵥ w
    let y := (sys j).g1 + (sys j).C1 *ᵥ xBar + (sys j).D11 *ᵥ u + (sys j).D12 *ᵥ w
    (∀ i : Fin s,
      ((sys j).g2 i + (sys j).C2 i *ᵥ xBar + (sys j).D21 i *ᵥ u) ⬝ᵥ
        ((sys j).g2 i + (sys j).C2 i *ᵥ xBar + (sys j).D21 i *ᵥ u) ≤ 1) ∧
    ∃ sol_next : RelaxedInfiniteDPSol M_cone (fun k ↦ sys (j + 1 + k)) N x_next,
      sol_next.costBound = sol.costBound - y ⬝ᵥ y := by
  dsimp only
  let sys_j : ℕ → UncertainStepData n m l p r s q := fun k ↦ sys (j + k)
  let sys_j1 : ℕ → UncertainStepData n m l p r s q := fun k ↦ sys (j + 1 + k)
  obtain ⟨P, hP_def⟩ : ∃ P, P = fun k ↦ (sol.P_tilde k)⁻¹ := ⟨_, rfl⟩
  obtain ⟨K, hK_def⟩ : ∃ K, K = fun k ↦ sol.K_tilde k * P k := ⟨_, rfl⟩
  obtain ⟨M, hM_def⟩ : ∃ M, M = fun k ↦ (sol.M_tilde k)⁻¹ := ⟨_, rfl⟩
  let ν : ℝ := sol.ν_tilde⁻¹
  have hν_pos : 0 < ν := sol.costBound_pos
  have hP_posDef : ∀ k ≤ N, (P k).PosDef := fun k hk ↦
    (congrFun hP_def k) ▸ (sol.hP_tilde k hk).inv
  have hP_symm : ∀ k ≤ N, (P k).IsSymm := fun k hk ↦ (hP_posDef k hk).1.eq
  have hM_inv : ∀ k ≤ N, (M k)⁻¹ = sol.M_tilde k := by
    intro k hk
    rw [congrFun hM_def k]
    have hMu : IsUnit (sol.M_tilde k)⁻¹.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (sol.hM_block k hk).isUnit
    refine Matrix.nonsing_inv_nonsing_inv (sol.M_tilde k) ?_
    by_cases hne : Nonempty (Fin q ⊕ Fin l)
    · by_contra h0
      have hinv0 : (sol.M_tilde k)⁻¹ = 0 := by
        rw [Matrix.inv_def, Ring.inverse_non_unit _ h0, zero_smul]
      have hdet0 : (sol.M_tilde k)⁻¹.det = 0 := by rw [hinv0]; simp
      exact absurd (hdet0 ▸ hMu) not_isUnit_zero
    · have : IsEmpty (Fin q ⊕ Fin l) := not_nonempty_iff.mp hne
      rw [Matrix.det_isEmpty]
      exact isUnit_one
  have hM_block : ∀ k ≤ N, IsMultiplierBlock (M k) := fun k hk ↦
    (congrFun hM_def k).symm ▸ sol.hM_block k hk
  have hthm6 := (thm_infinite_robust_peak_gain_controller_synthesis sys_j xBar N
    sol.P_tilde sol.hP_tilde sol.K_tilde M hM_block sol.hν_tilde).mpr
    ⟨fun k hk ↦ by
        dsimp only
        rw [hM_inv k (Nat.le_of_lt hk)]
        exact sol.hcost k hk,
     ⟨sol.Z, sol.hinit, sol.hZ_trace⟩,
     by
        dsimp only
        rw [hM_inv N (le_refl N)]
        exact sol.htail,
     sol.hconstr⟩
  obtain ⟨hcost_p, hinit_p, htail_p, hconstr_p⟩ := hthm6
  have hcost_p' : ∀ k < N, robustCostLMI (sys_j k) (P k) (P (k + 1)) (K k) (M k) := by
    intro k hk
    have hP1 : P k = (sol.P_tilde k)⁻¹ := congrFun hP_def k
    have hP2 : P (k + 1) = (sol.P_tilde (k + 1))⁻¹ := congrFun hP_def (k + 1)
    have hK1 : K k = sol.K_tilde k * (sol.P_tilde k)⁻¹ := by
      rw [congrFun hK_def k, congrFun hP_def k]
    exact Eq.mp (robustCostLMI_congr rfl hP1 hP2 hK1 rfl).symm (hcost_p k hk)
  have htail_p' : robustCostLMI (sys_j N) (P N) (P N) (K N) (M N) := by
    have hPN : P N = (sol.P_tilde N)⁻¹ := congrFun hP_def N
    have hKN : K N = sol.K_tilde N * (sol.P_tilde N)⁻¹ := by
      rw [congrFun hK_def N, congrFun hP_def N]
    exact Eq.mp (robustCostLMI_congr rfl hPN hPN hKN rfl).symm htail_p
  have hconstr_p' : ∀ k ≤ N, constraintLMI (sys_j k).toNominal (P k) (K k) ν := by
    intro k hk
    have hPk : P k = (sol.P_tilde k)⁻¹ := congrFun hP_def k
    have hKk : K k = sol.K_tilde k * (sol.P_tilde k)⁻¹ := by
      rw [congrFun hK_def k, congrFun hP_def k]
    exact Eq.mp (constraintLMI_congr rfl hPk hKk rfl).symm (hconstr_p k hk)
  let u := sol.control
  let x_next := (sys j).f + (sys j).A *ᵥ xBar + (sys j).B1 *ᵥ u + (sys j).B2 *ᵥ w
  let y := (sys j).g1 + (sys j).C1 *ᵥ xBar + (sys j).D11 *ᵥ u + (sys j).D12 *ᵥ w
  let z := (sys j).g3 + (sys j).C3 *ᵥ xBar + (sys j).D31 *ᵥ u + (sys j).D32 *ᵥ w
  have hu_eq : u = K 0 *ᵥ augVec xBar := by
    dsimp [u, RelaxedInfiniteDPSol.control]
    rw [congrFun hK_def 0, congrFun hP_def 0]
  have hinit_p' : initialLMI (P 0) xBar ν := by
    rw [congrFun hP_def 0]
    exact hinit_p
  have hV0_le : lyapEval (P 0) xBar ≤ ν :=
    (prop_preliminary_inequalities (sys_j 0).toNominal (P 0) (hP_symm 0 (Nat.zero_le N))
      (hP_symm 0 (Nat.zero_le N)) (hP_symm N (le_refl N)) (hP_symm N (le_refl N))
      (K 0) xBar hν_pos).2.1.mp hinit_p'
  have hconstr_0 : ∀ i : Fin s,
      ((sys j).g2 i + (sys j).C2 i *ᵥ xBar + (sys j).D21 i *ᵥ u) ⬝ᵥ
        ((sys j).g2 i + (sys j).C2 i *ᵥ xBar + (sys j).D21 i *ᵥ u) ≤ 1 := by
    intro i
    have hc := (prop_preliminary_inequalities (sys_j 0).toNominal (P 0) (hP_symm 0 (Nat.zero_le N))
      (hP_symm 0 (Nat.zero_le N)) (hP_symm N (le_refl N)) (hP_symm N (le_refl N))
      (K 0) xBar hν_pos).2.2.2 (hconstr_p' 0 (Nat.zero_le N)) xBar hV0_le i
    have hv_eq : clConstrMat (sys_j 0).toNominal (K 0) i *ᵥ augVec xBar =
        (sys j).g2 i + (sys j).C2 i *ᵥ xBar + (sys j).D21 i *ᵥ u := by
      rw [clConstrMat_mulVec_augVec, ← hu_eq]
      simp [sys_j, UncertainStepData.toNominal_def]
    rwa [hv_eq] at hc
  refine ⟨hconstr_0, ?_⟩
  -- Shifted candidate P', K', M'
  obtain ⟨P_shift, hP_shift_def⟩ : ∃ P_shift : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ,
      P_shift = fun k ↦ if k < N then P (k + 1) else P N := ⟨_, rfl⟩
  obtain ⟨K_shift, hK_shift_def⟩ : ∃ K_shift : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ,
      K_shift = fun k ↦ if k < N then K (k + 1) else K N := ⟨_, rfl⟩
  obtain ⟨M_shift, hM_shift_def⟩ : ∃ M_shift : ℕ → Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ,
      M_shift = fun k ↦ if k < N then M (k + 1) else M N := ⟨_, rfl⟩
  obtain ⟨P_tilde_shift, hP_tilde_shift_def⟩ :
      ∃ P_tilde_shift : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ,
      P_tilde_shift = fun k ↦ if k < N then sol.P_tilde (k + 1) else sol.P_tilde N := ⟨_, rfl⟩
  obtain ⟨K_tilde_shift, hK_tilde_shift_def⟩ :
      ∃ K_tilde_shift : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ,
      K_tilde_shift = fun k ↦ if k < N then sol.K_tilde (k + 1) else sol.K_tilde N := ⟨_, rfl⟩
  obtain ⟨M_tilde_shift, hM_tilde_shift_def⟩ :
      ∃ M_tilde_shift : ℕ → Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ,
      M_tilde_shift = fun k ↦ if k < N then sol.M_tilde (k + 1) else sol.M_tilde N := ⟨_, rfl⟩
  have hP_shift_pos : ∀ k ≤ N, (P_shift k).PosDef := by
    intro k hk
    rw [congrFun hP_shift_def k]
    split_ifs with hlt
    · exact hP_posDef (k + 1) (Nat.succ_le_of_lt hlt)
    · exact hP_posDef N (le_refl N)
  have hP_shift_symm : ∀ k ≤ N, (P_shift k).IsSymm := fun k hk ↦ (hP_shift_pos k hk).1.eq
  have hstep0_lmi : robustCostLMI (sys j) (P 0) (P_shift 0) (K 0) (M 0) := by
    by_cases hN : 0 < N
    · have hP0 : P_shift 0 = P 1 := by rw [congrFun hP_shift_def 0]; simp [hN]
      have hsys0 : sys j = sys_j 0 := rfl
      exact Eq.mp (robustCostLMI_congr hsys0 rfl hP0 rfl rfl).symm (hcost_p' 0 hN)
    · have hN0 : N = 0 := by omega
      have hP0 : P_shift 0 = P N := by rw [congrFun hP_shift_def 0]; simp [hN]
      have hP_eq0 : P 0 = P N := by rw [hN0]
      have hK_eq0 : K 0 = K N := by rw [hN0]
      have hM_eq0 : M 0 = M N := by rw [hN0]
      have hsys_eq0 : sys j = sys_j N := by dsimp [sys_j]; rw [hN0, add_zero]
      exact Eq.mp (robustCostLMI_congr hsys_eq0 hP_eq0 hP0 hK_eq0 hM_eq0).symm htail_p'
  have hdiss0' : lyapEval (P_shift 0) x_next + y ⬝ᵥ y + quadForm (M 0) (Sum.elim z w) ≤
      lyapEval (P 0) xBar := by
    have hq0 : quadForm (robustCostInequalityMatrix (sys j) (P 0) (P_shift 0) (K 0) (M 0))
        (Sum.elim (augVec xBar) w) ≤ 0 := by
      have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (Matrix.le_iff.mp hstep0_lmi)).2 (Sum.elim (augVec xBar) w)
      simp only [star_trivial, zero_sub, Matrix.neg_mulVec, dotProduct_neg,
        Left.nonneg_neg_iff] at hpsd
      exact hpsd
    rw [quadForm_robustCostInequalityMatrix, robustClStateVec_mulVec, robustClPerfMat_mulVec,
      robustClChannelMat_mulVec, ← hu_eq] at hq0
    linarith
  have hM0_nn : 0 ≤ quadForm (M 0) (Sum.elim z w) :=
    hw_adm (M 0) ((congrFun hM_def 0).symm ▸ sol.hM_mem 0 (Nat.zero_le N))
  let ν_next : ℝ := ν - y ⬝ᵥ y
  have hV_next_le : lyapEval (P_shift 0) x_next ≤ ν_next := by
    dsimp [ν_next]
    linarith
  have hν_next_pos : 0 < ν_next := by
    have hpos_quad : 0 < lyapEval (P_shift 0) x_next :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp (hP_shift_pos 0 (Nat.zero_le N))).2
        (augVec_ne_zero x_next)
    linarith
  let ν_tilde_next : ℝ := ν_next⁻¹
  have hν_tilde_next_pos : 0 < ν_tilde_next := inv_pos.mpr hν_next_pos
  have hP_tilde_shift_pos : ∀ k ≤ N, (P_tilde_shift k).PosDef := by
    intro k hk
    rw [congrFun hP_tilde_shift_def k]
    split_ifs with hlt
    · exact sol.hP_tilde (k + 1) (Nat.succ_le_of_lt hlt)
    · exact sol.hP_tilde N (le_refl N)
  have hM_shift_block : ∀ k ≤ N, IsMultiplierBlock (M_tilde_shift k)⁻¹ := by
    intro k hk
    rw [congrFun hM_tilde_shift_def k]
    split_ifs with hlt
    · exact sol.hM_block (k + 1) (Nat.succ_le_of_lt hlt)
    · exact sol.hM_block N (le_refl N)
  have hM_shift_mem : ∀ k ≤ N, (M_tilde_shift k)⁻¹ ∈ M_cone := by
    intro k hk
    rw [congrFun hM_tilde_shift_def k]
    split_ifs with hlt
    · exact sol.hM_mem (k + 1) (Nat.succ_le_of_lt hlt)
    · exact sol.hM_mem N (le_refl N)
  have hP_shift_eq : ∀ k, P_shift k = (P_tilde_shift k)⁻¹ := by
    intro k
    rw [congrFun hP_shift_def k, congrFun hP_tilde_shift_def k]
    split_ifs <;> simp [hP_def]
  have hK_shift_eq : ∀ k, K_shift k = K_tilde_shift k * (P_tilde_shift k)⁻¹ := by
    intro k
    rw [congrFun hK_shift_def k, congrFun hK_tilde_shift_def k, congrFun hP_tilde_shift_def k]
    split_ifs <;> simp [hK_def, hP_def]
  have hM_shift_eq : ∀ k, M_shift k = (M_tilde_shift k)⁻¹ := by
    intro k
    rw [congrFun hM_shift_def k, congrFun hM_tilde_shift_def k]
    split_ifs <;> simp [hM_def]
  have hM_shift_block' : ∀ k ≤ N, IsMultiplierBlock (M_shift k) := fun k hk ↦
    (hM_shift_eq k).symm ▸ hM_shift_block k hk
  have hM_shift_inv : ∀ k ≤ N, (M_shift k)⁻¹ = M_tilde_shift k := by
    intro k hk
    rw [hM_shift_eq k]
    have hMu : IsUnit (M_tilde_shift k)⁻¹.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hM_shift_block k hk).isUnit
    refine Matrix.nonsing_inv_nonsing_inv (M_tilde_shift k) ?_
    by_cases hne : Nonempty (Fin q ⊕ Fin l)
    · by_contra h0
      have hinv0 : (M_tilde_shift k)⁻¹ = 0 := by
        rw [Matrix.inv_def, Ring.inverse_non_unit _ h0, zero_smul]
      have hdet0 : (M_tilde_shift k)⁻¹.det = 0 := by rw [hinv0]; simp
      exact absurd (hdet0 ▸ hMu) not_isUnit_zero
    · have : IsEmpty (Fin q ⊕ Fin l) := not_nonempty_iff.mp hne
      rw [Matrix.det_isEmpty]
      exact isUnit_one
  have hsys_shift_N : sys_j1 N = sys_j N := by
    dsimp [sys_j1, sys_j]
    exact (hstat (j + 1 + N) (by omega)).trans (hstat (j + N) (by omega)).symm
  have hcost_shift : ∀ k < N,
      robustCostLMI (sys_j1 k) (P_shift k) (P_shift (k + 1)) (K_shift k) (M_shift k) := by
    intro k hk
    have hsys_k : sys_j1 k = sys_j (k + 1) := by
      dsimp [sys_j1, sys_j]
      congr 1
      omega
    by_cases hk1 : k + 1 < N
    · have h1 : P_shift k = P (k + 1) := by rw [congrFun hP_shift_def k]; simp [hk]
      have h2 : P_shift (k + 1) = P (k + 1 + 1) := by
        rw [congrFun hP_shift_def (k + 1)]; simp [hk1]
      have h3 : K_shift k = K (k + 1) := by rw [congrFun hK_shift_def k]; simp [hk]
      have h4 : M_shift k = M (k + 1) := by rw [congrFun hM_shift_def k]; simp [hk]
      exact Eq.mp (robustCostLMI_congr hsys_k h1 h2 h3 h4).symm (hcost_p' (k + 1) hk1)
    · have hkN : k + 1 = N := by omega
      have hsys_kN : sys_j1 k = sys_j N := by rw [hsys_k, hkN]
      have h1 : P_shift k = P N := by rw [congrFun hP_shift_def k]; simp [hk, hkN]
      have h2 : P_shift (k + 1) = P N := by rw [congrFun hP_shift_def (k + 1)]; simp [hkN]
      have h3 : K_shift k = K N := by rw [congrFun hK_shift_def k]; simp [hk, hkN]
      have h4 : M_shift k = M N := by rw [congrFun hM_shift_def k]; simp [hk, hkN]
      exact Eq.mp (robustCostLMI_congr hsys_kN h1 h2 h3 h4).symm htail_p'
  have htail_shift :
      robustCostLMI (sys_j1 N) (P_shift N) (P_shift N) (K_shift N) (M_shift N) := by
    have h1 : P_shift N = P N := by rw [congrFun hP_shift_def N]; simp
    have h2 : K_shift N = K N := by rw [congrFun hK_shift_def N]; simp
    have h3 : M_shift N = M N := by rw [congrFun hM_shift_def N]; simp
    exact Eq.mp (robustCostLMI_congr hsys_shift_N h1 h1 h2 h3).symm htail_p'
  have hinit_shift : initialLMI (P_shift 0) x_next ν_tilde_next⁻¹ := by
    rw [initialLMI_def, trace_mul_sigmaZero, show ν_tilde_next⁻¹ = ν_next from inv_inv ν_next]
    exact hV_next_le
  have hconstr_shift : ∀ k ≤ N,
      constraintLMI (sys_j1 k).toNominal (P_shift k) (K_shift k) ν_tilde_next⁻¹ := by
    intro k hk
    rw [show ν_tilde_next⁻¹ = ν_next from inv_inv ν_next]
    have hν_le : ν_next ≤ ν := by
      have hy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _
      dsimp [ν_next]
      linarith
    have hbase : constraintLMI (sys_j1 k).toNominal (P_shift k) (K_shift k) ν := by
      by_cases hlt : k < N
      · have hsys_k : sys_j1 k = sys_j (k + 1) := by
          dsimp [sys_j1, sys_j]; congr 1; omega
        have h1 : P_shift k = P (k + 1) := by rw [congrFun hP_shift_def k]; simp [hlt]
        have h2 : K_shift k = K (k + 1) := by rw [congrFun hK_shift_def k]; simp [hlt]
        rw [hsys_k, h1, h2]
        exact hconstr_p' (k + 1) (Nat.succ_le_of_lt hlt)
      · have hkN : k = N := by omega
        have h1 : P_shift k = P N := by rw [congrFun hP_shift_def k]; simp [hkN]
        have h2 : K_shift k = K N := by rw [congrFun hK_shift_def k]; simp [hkN]
        have hsys_k : sys_j1 k = sys_j N := by rw [hkN]; exact hsys_shift_N
        rw [hsys_k, h1, h2]
        exact hconstr_p' N (le_refl N)
    intro i
    have hi := hbase i
    rw [Matrix.le_iff] at hi ⊢
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hi ⊢
    refine ⟨?_, fun v ↦ ?_⟩
    · ext a b
      simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        (hP_shift_symm k hk).apply a b, mul_comm]
    · have h1 := hi.2 v
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul] at h1 ⊢
      have hq_nn : 0 ≤ v ⬝ᵥ (((clConstrMat (sys_j1 k).toNominal (K_shift k) i)ᵀ *
          clConstrMat (sys_j1 k).toNominal (K_shift k) i) *ᵥ v) := by
        have hq := quadForm_conjTranspose_mul_mul
          (1 : Matrix (Fin r) (Fin r) ℝ) (clConstrMat (sys_j1 k).toNominal (K_shift k) i) v
        simp only [quadForm_def, Matrix.mul_one, Matrix.one_mulVec] at hq
        rw [hq]
        exact Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _
      have hmul : ν_next * (v ⬝ᵥ ((clConstrMat (sys_j1 k).toNominal (K_shift k) i)ᵀ *
          clConstrMat (sys_j1 k).toNominal (K_shift k) i) *ᵥ v) ≤
        ν * (v ⬝ᵥ ((clConstrMat (sys_j1 k).toNominal (K_shift k) i)ᵀ *
          clConstrMat (sys_j1 k).toNominal (K_shift k) i) *ᵥ v) :=
        mul_le_mul_of_nonneg_right hν_le hq_nn
      exact sub_nonneg.mpr (le_trans hmul (sub_nonneg.mp h1))
  have hthm6_next := (thm_infinite_robust_peak_gain_controller_synthesis sys_j1 x_next N
    P_tilde_shift hP_tilde_shift_pos K_tilde_shift M_shift hM_shift_block' hν_tilde_next_pos).mp
    ⟨fun k hk ↦ Eq.mp (robustCostLMI_congr rfl (hP_shift_eq k) (hP_shift_eq (k + 1))
        (hK_shift_eq k) rfl) (hcost_shift k hk),
     by
        dsimp only
        rw [← hP_shift_eq]
        exact hinit_shift,
     Eq.mp (robustCostLMI_congr rfl (hP_shift_eq N) (hP_shift_eq N) (hK_shift_eq N) rfl)
       htail_shift,
     fun k hk ↦ Eq.mp (constraintLMI_congr rfl (hP_shift_eq k) (hK_shift_eq k) rfl)
       (hconstr_shift k hk)⟩
  obtain ⟨hcost_d, ⟨Z_next, hinit_d, hZ_d⟩, htail_d, hconstr_d⟩ := hthm6_next
  refine ⟨{
    P_tilde := P_tilde_shift
    K_tilde := K_tilde_shift
    M_tilde := M_tilde_shift
    ν_tilde := ν_tilde_next
    Z := Z_next
    hν_tilde := hν_tilde_next_pos
    hP_tilde := hP_tilde_shift_pos
    hM_block := hM_shift_block
    hM_mem := hM_shift_mem
    hcost := fun k hk ↦ by
      rw [← hM_shift_inv k (Nat.le_of_lt hk)]
      exact hcost_d k hk
    hconstr := hconstr_d
    hinit := hinit_d
    hZ_trace := hZ_d
    htail := by
      rw [← hM_shift_inv N (le_refl N)]
      exact htail_d
  }, ?_⟩
  simp only [RelaxedInfiniteDPSol.costBound, ν_tilde_next, ν_next, ν, inv_inv, y,
    dotProduct_add, add_dotProduct]
  ring

/-- **Theorem 7 (`thm:MPC`, `main.tex:854-864` and Appendix C `main.tex:1208-1258`) — Universal
Closed-Loop Stability and Constraint Satisfaction**:
Along any closed-loop receding-horizon trajectory `x_mpc` driven by feasible solutions `sol j` of
`\eqref{eq:relaxedRobustInfiniteDP}` satisfying the optimality/monotonicity bound
`(sol (j + 1)).costBound ≤ (sol j).costBound - y_j ⬝ᵥ y_j` (`main.tex:1254-1255`), for every
admissible disturbance realization `(w_j)_{j=0}^\infty`:
1. All control constraints `v_{j,i}ᵀ v_{j,i} ≤ 1` hold for all `j : ℕ` and `i : Fin s`.
2. Partial performance costs satisfy `∑_{j < T} y_jᵀ y_j ≤ (sol 0).costBound` for all `T : ℕ`.
3. The infinite cost series is summable (`Summable (fun j ↦ y_jᵀ y_j)`) with
   `∑' j, y_jᵀ y_j ≤ (sol 0).costBound`.
4. The output signal converges to zero: `Filter.Tendsto y Filter.atTop (nhds 0)`. -/
theorem thm_mpc_recursive_feasibility_and_convergence
    {M_cone : Set (Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ)}
    {sys : ℕ → UncertainStepData n m l p r s q} {N : ℕ}
    (hstat : IsStationarySystem sys N)
    (x_mpc : ℕ → Fin n → ℝ)
    (sol : (j : ℕ) → RelaxedInfiniteDPSol M_cone (fun k ↦ sys (j + k)) N (x_mpc j))
    (w : ℕ → Fin l → ℝ)
    (hw_adm : ∀ j : ℕ, IsAdmissibleDisturbance M_cone
      ((sys j).g3 + (sys j).C3 *ᵥ x_mpc j +
        (sys j).D31 *ᵥ (sol j).control + (sys j).D32 *ᵥ w j) (w j))
    (hmono : ∀ j : ℕ,
      let y_j := (sys j).g1 + (sys j).C1 *ᵥ x_mpc j +
        (sys j).D11 *ᵥ (sol j).control + (sys j).D12 *ᵥ w j
      (sol (j + 1)).costBound ≤ (sol j).costBound - y_j ⬝ᵥ y_j) :
    let u_mpc : ℕ → Fin m → ℝ := fun j ↦ (sol j).control
    let y_mpc : ℕ → Fin p → ℝ := fun j ↦
      (sys j).g1 + (sys j).C1 *ᵥ x_mpc j + (sys j).D11 *ᵥ u_mpc j + (sys j).D12 *ᵥ w j
    let v_mpc : ℕ → Fin s → Fin r → ℝ := fun j i ↦
      (sys j).g2 i + (sys j).C2 i *ᵥ x_mpc j + (sys j).D21 i *ᵥ u_mpc j
    (∀ j : ℕ, ∀ i : Fin s, v_mpc j i ⬝ᵥ v_mpc j i ≤ 1) ∧
    (∀ T : ℕ, (∑ j ∈ Finset.range T, y_mpc j ⬝ᵥ y_mpc j) ≤ (sol 0).costBound) ∧
    Summable (fun j : ℕ ↦ y_mpc j ⬝ᵥ y_mpc j) ∧
    (∑' j : ℕ, y_mpc j ⬝ᵥ y_mpc j) ≤ (sol 0).costBound ∧
    Filter.Tendsto y_mpc Filter.atTop (nhds 0) := by
  dsimp only
  let u_mpc : ℕ → Fin m → ℝ := fun j ↦ (sol j).control
  let y_mpc : ℕ → Fin p → ℝ := fun j ↦
    (sys j).g1 + (sys j).C1 *ᵥ x_mpc j + (sys j).D11 *ᵥ u_mpc j + (sys j).D12 *ᵥ w j
  let v_mpc : ℕ → Fin s → Fin r → ℝ := fun j i ↦
    (sys j).g2 i + (sys j).C2 i *ᵥ x_mpc j + (sys j).D21 i *ᵥ u_mpc j
  have hconstr_all : ∀ j : ℕ, ∀ i : Fin s, v_mpc j i ⬝ᵥ v_mpc j i ≤ 1 := fun j ↦
    (mpc_step_warm_start hstat j (x_mpc j) (sol j) (w j) (hw_adm j)).1
  have hpartial : ∀ T : ℕ,
      (∑ j ∈ Finset.range T, y_mpc j ⬝ᵥ y_mpc j) + (sol T).costBound ≤ (sol 0).costBound := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ]
      have hm := hmono T
      dsimp only at hm
      linarith
  have hpartial_le : ∀ T : ℕ, (∑ j ∈ Finset.range T, y_mpc j ⬝ᵥ y_mpc j) ≤ (sol 0).costBound := by
    intro T
    have hpos := (sol T).costBound_pos
    linarith [hpartial T]
  have hy_nn : ∀ j : ℕ, 0 ≤ y_mpc j ⬝ᵥ y_mpc j := fun j ↦
    Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _
  have hsummable : Summable (fun j : ℕ ↦ y_mpc j ⬝ᵥ y_mpc j) :=
    summable_of_sum_range_le hy_nn hpartial_le
  have htsum_le : (∑' j : ℕ, y_mpc j ⬝ᵥ y_mpc j) ≤ (sol 0).costBound :=
    hsummable.tsum_le_of_sum_range_le hpartial_le
  have htendsto_sq : Filter.Tendsto (fun j : ℕ ↦ y_mpc j ⬝ᵥ y_mpc j) Filter.atTop (nhds 0) :=
    hsummable.tendsto_atTop_zero
  have htendsto_y : Filter.Tendsto y_mpc Filter.atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro a
    have hsq_coord : Filter.Tendsto (fun j : ℕ ↦ (y_mpc j a) ^ 2) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htendsto_sq
        (fun j ↦ sq_nonneg (y_mpc j a)) (fun j ↦ ?_)
      simp only [dotProduct, sq]
      exact Finset.single_le_sum (fun b _ ↦ mul_self_nonneg (y_mpc j b)) (Finset.mem_univ a)
    rw [Metric.tendsto_atTop] at hsq_coord ⊢
    intro ε hε
    obtain ⟨M, hM⟩ := hsq_coord (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨M, fun j hj ↦ ?_⟩
    have h1 := hM j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, Pi.zero_apply, sub_zero]
    have habs_sq : |y_mpc j a| ^ 2 < ε ^ 2 := by simpa [sq_abs] using h1
    nlinarith [abs_nonneg (y_mpc j a)]
  exact ⟨hconstr_all, hpartial_le, hsummable, htsum_le, htendsto_y⟩

/-- **Theorem 7 (`thm:MPC`, `main.tex:854-864` and Appendix C) — Existential Closed-Loop
Realization**:
If `\eqref{eq:relaxedRobustInfiniteDP}` is feasible at `\bar{x}_0` (`sol₀`), then for every causal
disturbance realization law `w_law` producing admissible disturbances at each step, there exists
a recursively feasible closed-loop MPC trajectory `(x_mpc, sol)` initialized at `(\bar{x}_0, sol₀)`
that satisfies all control constraints at all times `j ∈ ℕ`, achieves
`∑' j, y_jᵀ y_j ≤ sol₀.costBound`, and drives `y_j → 0` as `j → ∞`. -/
theorem exists_mpc_closed_loop_trajectory
    {M_cone : Set (Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ)}
    {sys : ℕ → UncertainStepData n m l p r s q} {N : ℕ}
    (hstat : IsStationarySystem sys N)
    (xBar₀ : Fin n → ℝ)
    (sol₀ : RelaxedInfiniteDPSol M_cone (fun k ↦ sys (0 + k)) N xBar₀)
    (w_law : (j : ℕ) → (Fin n → ℝ) → (Fin m → ℝ) → Fin l → ℝ)
    (hw_law_adm : ∀ (j : ℕ) (x : Fin n → ℝ) (u : Fin m → ℝ),
      IsAdmissibleDisturbance M_cone
        ((sys j).g3 + (sys j).C3 *ᵥ x + (sys j).D31 *ᵥ u + (sys j).D32 *ᵥ w_law j x u)
        (w_law j x u)) :
    ∃ (x_mpc : ℕ → Fin n → ℝ)
      (sol : (j : ℕ) → RelaxedInfiniteDPSol M_cone (fun k ↦ sys (j + k)) N (x_mpc j)),
      x_mpc 0 = xBar₀ ∧
      let u_mpc : ℕ → Fin m → ℝ := fun j ↦ (sol j).control
      let w_mpc : ℕ → Fin l → ℝ := fun j ↦ w_law j (x_mpc j) (u_mpc j)
      let y_mpc : ℕ → Fin p → ℝ := fun j ↦
        (sys j).g1 + (sys j).C1 *ᵥ x_mpc j + (sys j).D11 *ᵥ u_mpc j + (sys j).D12 *ᵥ w_mpc j
      let v_mpc : ℕ → Fin s → Fin r → ℝ := fun j i ↦
        (sys j).g2 i + (sys j).C2 i *ᵥ x_mpc j + (sys j).D21 i *ᵥ u_mpc j
      (∀ j : ℕ, x_mpc (j + 1) =
        (sys j).f + (sys j).A *ᵥ x_mpc j + (sys j).B1 *ᵥ u_mpc j + (sys j).B2 *ᵥ w_mpc j) ∧
      (∀ j : ℕ, ∀ i : Fin s, v_mpc j i ⬝ᵥ v_mpc j i ≤ 1) ∧
      Summable (fun j : ℕ ↦ y_mpc j ⬝ᵥ y_mpc j) ∧
      (∑' j : ℕ, y_mpc j ⬝ᵥ y_mpc j) ≤ sol₀.costBound ∧
      Filter.Tendsto y_mpc Filter.atTop (nhds 0) := by
  let stepFn : (j : ℕ) →
      (Σ x : Fin n → ℝ, RelaxedInfiniteDPSol M_cone (fun k ↦ sys (j + k)) N x) →
      (Σ x : Fin n → ℝ, RelaxedInfiniteDPSol M_cone (fun k ↦ sys (j + 1 + k)) N x) :=
    fun j ⟨x, s_j⟩ ↦
      let u := s_j.control
      let w := w_law j x u
      let x_next := (sys j).f + (sys j).A *ᵥ x + (sys j).B1 *ᵥ u + (sys j).B2 *ᵥ w
      let s_next := (mpc_step_warm_start hstat j x s_j w (hw_law_adm j x u)).2.choose
      ⟨x_next, s_next⟩
  let traj : (j : ℕ) → Σ x : Fin n → ℝ, RelaxedInfiniteDPSol M_cone (fun k ↦ sys (j + k)) N x :=
    Nat.rec ⟨xBar₀, sol₀⟩ stepFn
  let x_mpc : ℕ → Fin n → ℝ := fun j ↦ (traj j).1
  let sol : (j : ℕ) → RelaxedInfiniteDPSol M_cone (fun k ↦ sys (j + k)) N (x_mpc j) :=
    fun j ↦ (traj j).2
  have hdyn : ∀ j : ℕ,
      x_mpc (j + 1) = (sys j).f + (sys j).A *ᵥ x_mpc j +
        (sys j).B1 *ᵥ (sol j).control + (sys j).B2 *ᵥ w_law j (x_mpc j) (sol j).control :=
    fun _ ↦ rfl
  have hmono : ∀ j : ℕ,
      let y_j := (sys j).g1 + (sys j).C1 *ᵥ x_mpc j +
        (sys j).D11 *ᵥ (sol j).control + (sys j).D12 *ᵥ w_law j (x_mpc j) (sol j).control
      (sol (j + 1)).costBound ≤ (sol j).costBound - y_j ⬝ᵥ y_j := by
    intro j
    have hspec := (mpc_step_warm_start hstat j (x_mpc j) (sol j)
      (w_law j (x_mpc j) (sol j).control)
      (hw_law_adm j (x_mpc j) (sol j).control)).2.choose_spec
    exact le_of_eq hspec
  have hthm7 := thm_mpc_recursive_feasibility_and_convergence hstat x_mpc sol
    (fun j ↦ w_law j (x_mpc j) (sol j).control)
    (fun j ↦ hw_law_adm j (x_mpc j) (sol j).control) hmono
  refine ⟨x_mpc, sol, rfl, hdyn, hthm7.1, hthm7.2.2.1, hthm7.2.2.2.1, hthm7.2.2.2.2⟩

/-- **State-Input Stability Corollary (`main.tex:866-868`)**:
When the performance output `y_j` dominates the state and input norms (for instance, when
`y_jᵀ = (\bar{x}_jᵀ, u_jᵀ)`), convergence `y_j → 0` implies `\bar{x}_j → 0` and `u_j → 0`. -/
theorem mpc_state_input_tendsto_zero
    {x_mpc : ℕ → Fin n → ℝ} {u_mpc : ℕ → Fin m → ℝ} {y_mpc : ℕ → Fin p → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ j : ℕ, x_mpc j ⬝ᵥ x_mpc j + u_mpc j ⬝ᵥ u_mpc j ≤ C * (y_mpc j ⬝ᵥ y_mpc j))
    (hy : Filter.Tendsto y_mpc Filter.atTop (nhds 0)) :
    Filter.Tendsto x_mpc Filter.atTop (nhds 0) ∧
    Filter.Tendsto u_mpc Filter.atTop (nhds 0) := by
  have hy_sq : Filter.Tendsto (fun j : ℕ ↦ y_mpc j ⬝ᵥ y_mpc j) Filter.atTop (nhds 0) := by
    have hsum : ∀ S : Finset (Fin p),
        Filter.Tendsto (fun j : ℕ ↦ ∑ a ∈ S, (y_mpc j a) ^ 2) Filter.atTop (nhds 0) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        simp only [Finset.sum_insert ha]
        have ha_sq : Filter.Tendsto (fun j : ℕ ↦ (y_mpc j a) ^ 2) Filter.atTop (nhds 0) := by
          simpa using ((tendsto_pi_nhds.mp hy) a).pow 2
        simpa using ha_sq.add ih
    simpa [dotProduct, sq] using hsum Finset.univ
  have hCy : Filter.Tendsto (fun j : ℕ ↦ (C + 1) * (y_mpc j ⬝ᵥ y_mpc j)) Filter.atTop (nhds 0) := by
    simpa using hy_sq.const_mul (C + 1)
  have hdom1 : ∀ j : ℕ,
      x_mpc j ⬝ᵥ x_mpc j + u_mpc j ⬝ᵥ u_mpc j ≤ (C + 1) * (y_mpc j ⬝ᵥ y_mpc j) := by
    intro j
    have hy_nn : 0 ≤ y_mpc j ⬝ᵥ y_mpc j := Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _
    have hC_pos : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
    nlinarith [hdom j]
  refine ⟨tendsto_pi_nhds.mpr fun i ↦ ?_, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  · have hsq : Filter.Tendsto (fun j : ℕ ↦ (x_mpc j i) ^ 2) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCy
        (fun j ↦ sq_nonneg _) (fun j ↦ ?_)
      have h1 : (x_mpc j i) ^ 2 ≤ x_mpc j ⬝ᵥ x_mpc j := by
        simp only [dotProduct, sq]
        exact Finset.single_le_sum (fun b _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
      have h2 : 0 ≤ u_mpc j ⬝ᵥ u_mpc j := Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _
      linarith [hdom1 j]
    rw [Metric.tendsto_atTop] at hsq ⊢
    intro ε hε
    obtain ⟨M, hM⟩ := hsq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨M, fun j hj ↦ ?_⟩
    have h1 := hM j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, Pi.zero_apply, sub_zero]
    have habs_sq : |x_mpc j i| ^ 2 < ε ^ 2 := by simpa [sq_abs] using h1
    nlinarith [abs_nonneg (x_mpc j i)]
  · have hsq : Filter.Tendsto (fun j : ℕ ↦ (u_mpc j i) ^ 2) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCy
        (fun j ↦ sq_nonneg _) (fun j ↦ ?_)
      have h1 : (u_mpc j i) ^ 2 ≤ u_mpc j ⬝ᵥ u_mpc j := by
        simp only [dotProduct, sq]
        exact Finset.single_le_sum (fun b _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
      have h2 : 0 ≤ x_mpc j ⬝ᵥ x_mpc j := Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _
      linarith [hdom1 j]
    rw [Metric.tendsto_atTop] at hsq ⊢
    intro ε hε
    obtain ⟨M, hM⟩ := hsq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨M, fun j hj ↦ ?_⟩
    have h1 := hM j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, Pi.zero_apply, sub_zero]
    have habs_sq : |u_mpc j i| ^ 2 < ε ^ 2 := by simpa [sq_abs] using h1
    nlinarith [abs_nonneg (u_mpc j i)]

end RecedingHorizonMPC

end Papers.arxiv_2310_11404
