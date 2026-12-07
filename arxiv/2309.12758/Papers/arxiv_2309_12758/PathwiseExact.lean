module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert D. McAllister, Peyman Mohajerin
   Esfahani, "Distributionally Robust Model Predictive Control: Closed-loop Guarantees and
   Scalable Algorithms", arXiv:2309.12758v2, https://arxiv.org/abs/2309.12758v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12758.DetectablePathwiseISS
public import Papers.arxiv_2309_12758.DetectablePerformance
public import Papers.arxiv_2309_12758.OptimalTerminalCost

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Exact Long-Term Performance, Terminal Convergence, and DRMPC/SMPC Equivalence

Formalization of Section 4.4 (`Lemma 4.4` `\label{lem:bc}`, Borel–Cantelli almost-sure entry
into $\mathbb{X}_f$), Section 3.2 (`Theorem 3.5` `\label{thm:performance_opt}`,
`Corollary 3.6` `\label{cor:equal}`), their Remark 3.1 (`\label{rem:detectable}`) extensions
under `DetectableStageCost`, and an end-to-end joint two-state benchmark instantiation from
Robert D. McAllister and Peyman Mohajerin Esfahani, *Distributionally Robust Model Predictive
Control: Closed-loop Guarantees and Scalable Algorithms*, `arXiv:2309.12758v2`
(`paper.tex:488-518, 839-906`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2309.12758».closedLoopTraj_add`,
  `Papers.«arxiv-2309.12758».closedLoopTraj_eq_of_prefix`,
  `Papers.«arxiv-2309.12758».closedLoopTraj_mem_Xf_of_le`,
  `Papers.«arxiv-2309.12758».kappa_mem_U_of_mem_feasibleSet`: trajectory shift, prefix
  locality, RPI persistence in $\mathbb{X}_f$, and control-input constraint membership.
- `Papers.«arxiv-2309.12758».lemma_bc_of_detectable`, `Papers.«arxiv-2309.12758».lemma_bc`:
  summable terminal-set exit probabilities (`Lemma 4.4`, `\label{lem:bc}`, and `Remark 3.1`).
- `Papers.«arxiv-2309.12758».ae_eventually_mem_terminalSet_of_detectable`,
  `Papers.«arxiv-2309.12758».ae_eventually_mem_terminalSet`: Borel–Cantelli almost-sure
  eventual entry into $\mathbb{X}_f$ (`paper.tex:850-853`).
- `Papers.«arxiv-2309.12758».theorem_performance_opt_of_detectable`,
  `Papers.«arxiv-2309.12758».theorem_performance_opt`: exact long-term average stage cost
  limit $\lim_{k \to \infty} \mathcal{J}_k(x, d, \mathbb{P}) = \mathrm{tr}(G' P G \Sigma)$
  (`Theorem 3.5`, `\label{thm:performance_opt}`, and `Remark 3.1`).
- `Papers.«arxiv-2309.12758».corollary_equal_of_detectable`,
  `Papers.«arxiv-2309.12758».corollary_equal`: asymptotic equivalence of DRMPC, SMPC, and
  RMPC under DARE terminal cost (`Corollary 3.6`, `\label{cor:equal}`, and `Remark 3.1`).
- `Papers.«arxiv-2309.12758».dare_twoState_exact_longTerm_guarantees`: non-vacuity witness
  instantiating `lemma_bc`, `ae_eventually_mem_terminalSet`, `theorem_performance_opt`,
  `corollary_equal`, and `theorem_iss` on `dare_twoState_benchmark`.

## Source correspondence

In `paper.tex` (`arXiv:2309.12758v2`):
- Section 3.2 (`488-510`) and Section 3.3, Remark 3.1 (`516-518`):
  `theorem_performance_opt_of_detectable`, `theorem_performance_opt`,
  `corollary_equal_of_detectable`, `corollary_equal`.
- Section 4.4 (`839-906`): `lemma_bc_of_detectable`, `lemma_bc`,
  `ae_eventually_mem_terminalSet_of_detectable`, `ae_eventually_mem_terminalSet`, and the
  proof of `theorem_performance_opt`.

## Formalization notes

The proof of `theorem_performance_opt` uses uniform `μ`-a.e. bounds from
`theorem_iss_uniform_of_detectable` and `hreg` so that it holds directly even when
$\mathbb{X}_f = \mathbb{R}^n$ with unbounded $\mathcal{X}$ or when $\mathbb{P} \in
\mathcal{Q} \setminus \mathcal{P}_d^\infty$, avoiding the paper proof's unnecessary appeal
to bounded $\mathcal{X}$ and `cor:mss` at `paper.tex:866, 900`.
-/

public section

namespace Papers.arxiv_2309_12758

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace BigOperators MatrixOrder ENNReal Topology

/-! ### 1. Trajectory Shift, Prefix Locality, and Input Membership Helpers -/

section TrajectoryHelpers

/-- Time-shift composition identity for the closed-loop trajectory $\phi_d(k + m; x, \mathbf{w})$
starting from time $k$ with shifted disturbance tail $j \mapsto w(k + j)$. -/
theorem closedLoopTraj_add {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (κ : AmbiguityParam q → StateSpace n → InputSpace m) (d : AmbiguityParam q)
    (k m' : ℕ) (x : StateSpace n) (w : ℕ → DistSpace q) :
    closedLoopTraj A B G κ d (k + m') x w =
      closedLoopTraj A B G κ d m' (closedLoopTraj A B G κ d k x w) (fun j ↦ w (k + j)) := by
  induction m' with
  | zero => simp [closedLoopTraj_zero]
  | succ m' ih =>
    rw [← Nat.add_assoc, closedLoopTraj_succ, ih, closedLoopTraj_succ]

/-- Prefix locality: $\phi_d(k; x, \mathbf{w}_1) = \phi_d(k; x, \mathbf{w}_2)$ whenever
$\mathbf{w}_1$ and $\mathbf{w}_2$ agree on $\{0, \dots, k - 1\}$. -/
theorem closedLoopTraj_eq_of_prefix {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (κ : AmbiguityParam q → StateSpace n → InputSpace m) (d : AmbiguityParam q)
    (k : ℕ) (x : StateSpace n) {w₁ w₂ : ℕ → DistSpace q}
    (hw : ∀ j < k, w₁ j = w₂ j) :
    closedLoopTraj A B G κ d k x w₁ = closedLoopTraj A B G κ d k x w₂ := by
  induction k with
  | zero => simp [closedLoopTraj_zero]
  | succ k ih =>
    rw [closedLoopTraj_succ, closedLoopTraj_succ,
      ih fun j hj ↦ hw j (Nat.lt_succ_of_lt hj), hw k (Nat.lt_succ_self k)]

/-- Persistence in the terminal set $\mathbb{X}_f$: under `DARETerminalCost`, once
$\phi_d(k_0; x, \mathbf{w}) \in \mathbb{X}_f$, every future state $\phi_d(k; x, \mathbf{w})$
($k \ge k_0$) stays in $\mathbb{X}_f$ provided $w(i) \in \mathbb{W}$ for all $i$. -/
theorem closedLoopTraj_mem_Xf_of_le {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hdare : DARETerminalCost A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsPointwiseOptimalControl A B G Q R P Z Xf W N κ)
    {d : AmbiguityParam q} (hd : d ∈ compatibleAmbiguityParams W)
    {x : StateSpace n} {w : ℕ → DistSpace q} (hw : ∀ i : ℕ, w i ∈ W)
    {k₀ k : ℕ} (hk₀ : closedLoopTraj A B G κ d k₀ x w ∈ Xf) (hk : k₀ ≤ k) :
    closedLoopTraj A B G κ d k x w ∈ Xf := by
  have hrpi : IsRPI A B G Z Xf W N κ Xf := (lemma_K_f hN hreg hcost hdare hκ).2
  have hrpi_step := ((isRPI_iff).mp hrpi).2
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m' with
  | zero => simpa using hk₀
  | succ m' ih =>
    rw [← Nat.add_assoc, closedLoopTraj_succ]
    exact hrpi_step _ (ih (Nat.le_add_right k₀ m')) _ (hw (k₀ + m')) d hd

/-- Any pointwise optimal DRMPC control input $\kappa_d(y)$ at a feasible state $y \in
\mathcal{X}$ lies in $\mathbb{U}$. -/
theorem kappa_mem_U_of_mem_feasibleSet {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsPointwiseOptimalControl A B G Q R P Z Xf W N κ)
    {d : AmbiguityParam q} (hd : d ∈ compatibleAmbiguityParams W)
    {y : StateSpace n} (hy : y ∈ feasibleSet A B G Z Xf W N) :
    κ d y ∈ U := by
  rcases (dynamicsRegularities_iff).mp hreg with ⟨hZU, _, _, _, _, _, _, h0W, _⟩
  obtain ⟨θ, hθ_opt, hθ_u⟩ :=
    (mem_firstInputSet_iff).mp ((isPointwiseOptimalControl_iff).mp hκ d hd y hy)
  have hθ_feas := ((mem_optimalPolicySet_iff).mp hθ_opt).1
  have hz := (((mem_feasiblePolicies_iff).mp hθ_feas).2 0 fun _ ↦ h0W).1 ⟨0, hN⟩
  rw [← hθ_u, firstInput_of_pos hN, ← policyInput_zero_dist_eq_unstack θ.1 θ.2]
  exact (hZU hz).2

private noncomputable def trajPrefix {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (κ : AmbiguityParam q → StateSpace n → InputSpace m) (d : AmbiguityParam q)
    (x : StateSpace n) : (k : ℕ) → (Fin k → DistSpace q) → StateSpace n
  | 0, _ => x
  | k + 1, v => closedLoopStep A B G κ d
      (trajPrefix A B G κ d x k fun i ↦ v i.castSucc) (v (Fin.last k))

private lemma trajPrefix_eq_closedLoopTraj {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (κ : AmbiguityParam q → StateSpace n → InputSpace m) (d : AmbiguityParam q)
    (x : StateSpace n) (w : ℕ → DistSpace q) :
    ∀ k : ℕ, trajPrefix A B G κ d x k (fun i ↦ w i.1) = closedLoopTraj A B G κ d k x w
  | 0 => by rw [trajPrefix, closedLoopTraj_zero]
  | k + 1 => by
    rw [trajPrefix, closedLoopTraj_succ, ← trajPrefix_eq_closedLoopTraj A B G κ d x w k]
    rfl

private lemma measurable_trajPrefix {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m} {d : AmbiguityParam q}
    (hκ : Measurable (κ d)) (x : StateSpace n) :
    ∀ k : ℕ, Measurable (trajPrefix A B G κ d x k)
  | 0 => measurable_const
  | k + 1 => by
    have hstep : Measurable (fun p : StateSpace n × DistSpace q ↦
        closedLoopStep A B G κ d p.1 p.2) := by
      simp_rw [closedLoopStep_def]
      exact ((A.toEuclideanLin.toContinuousLinearMap.continuous.comp
          continuous_fst).measurable.add
        (B.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
          (hκ.comp measurable_fst))).add
        (G.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_snd).measurable
    exact hstep.comp (((measurable_trajPrefix A B G hκ x k).comp
      (measurable_pi_iff.mpr fun i ↦ (continuous_apply i.castSucc).measurable)).prodMk
      (continuous_apply (Fin.last k)).measurable)

private lemma measure_inter_block_eq_mul {q : ℕ} {μ : Measure (ℕ → DistSpace q)}
    (hind : iIndepFun (fun (k : ℕ) (w : ℕ → DistSpace q) ↦ w k) μ)
    {s t : Finset ℕ} (hst : Disjoint s t)
    {A : Set (↥s → DistSpace q)} (hAm : MeasurableSet A)
    {B : Set (↥t → DistSpace q)} (hBm : MeasurableSet B) :
    μ ({w | (fun i : ↥s ↦ w i.1) ∈ A} ∩ {w | (fun j : ↥t ↦ w j.1) ∈ B}) =
      μ {w | (fun i : ↥s ↦ w i.1) ∈ A} * μ {w | (fun j : ↥t ↦ w j.1) ∈ B} := by
  let φ : (↥s → DistSpace q) → ℝ := A.indicator (fun _ ↦ 1)
  let ψ : (↥t → DistSpace q) → ℝ := B.indicator (fun _ ↦ 1)
  have hφ : Measurable φ := measurable_const.indicator hAm
  have hψ : Measurable ψ := measurable_const.indicator hBm
  have hind_ind := iIndepFun_comp_set hind
    (fun i ↦ measurable_pi_apply (X := fun _ : ℕ ↦ DistSpace q) i) hst hφ hψ
  have hmeas := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_ind)
    {1} {1} (measurableSet_singleton 1) (measurableSet_singleton 1)
  have hpreA : (fun w : ℕ → DistSpace q ↦ φ fun i : ↥s ↦ w i.1) ⁻¹' {1} =
      {w | (fun i : ↥s ↦ w i.1) ∈ A} := by
    ext w
    simp [φ]
  have hpreB : (fun w : ℕ → DistSpace q ↦ ψ fun j : ↥t ↦ w j.1) ⁻¹' {1} =
      {w | (fun j : ↥t ↦ w j.1) ∈ B} := by
    ext w
    simp [ψ]
  simpa only [hpreA, hpreB] using hmeas

end TrajectoryHelpers

/-! ### 2. Lemma 4.4 (`lem:bc`): Terminal-Set Convergence and Borel–Cantelli Corollary -/

section TerminalConvergence

private lemma measure_smallBlock {q : ℕ} {μ : Measure (ℕ → DistSpace q)}
    [IsProbabilityMeasure μ]
    (hind : iIndepFun (fun (k : ℕ) (w : ℕ → DistSpace q) ↦ w k) μ)
    (hmarg : ∀ k : ℕ, μ.map (fun w ↦ w k) = μ.map (fun w ↦ w 0))
    (δ : ℝ) (k : ℕ) :
    ∀ m' : ℕ,
      μ {w : ℕ → DistSpace q | ∀ j < m', ‖w (k + j)‖ ≤ δ} =
        (μ {w : ℕ → DistSpace q | ‖w 0‖ ≤ δ}) ^ m'
  | 0 => by simp [measure_univ]
  | m' + 1 => by
    let S_fin : Set (↥(Finset.Ico k (k + m')) → DistSpace q) :=
      {f | ∀ j : Fin m', ‖f ⟨k + j.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩‖ ≤ δ}
    let T_fin : Set (↥({k + m'} : Finset ℕ) → DistSpace q) :=
      {g | ‖g ⟨k + m', Finset.mem_singleton_self (k + m')⟩‖ ≤ δ}
    have hSm : MeasurableSet S_fin := by
      rw [show S_fin = ⋂ j : Fin m',
          {f : ↥(Finset.Ico k (k + m')) → DistSpace q |
            ‖f ⟨k + j.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩‖ ≤ δ} by ext; simp [S_fin]]
      exact MeasurableSet.iInter fun j ↦
        (isClosed_le (continuous_norm.comp (continuous_apply _)) continuous_const).measurableSet
    have hTm : MeasurableSet T_fin :=
      (isClosed_le (continuous_norm.comp (continuous_apply _)) continuous_const).measurableSet
    have hdisj : Disjoint (Finset.Ico k (k + m')) ({k + m'} : Finset ℕ) :=
      Finset.disjoint_singleton_right.mpr (by simp)
    have hsplit : {w : ℕ → DistSpace q | ∀ j < m' + 1, ‖w (k + j)‖ ≤ δ} =
        {w | (fun i : ↥(Finset.Ico k (k + m')) ↦ w i.1) ∈ S_fin} ∩
          {w | (fun j : ↥({k + m'} : Finset ℕ) ↦ w j.1) ∈ T_fin} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, S_fin, T_fin]
      constructor
      · intro h
        exact ⟨fun j ↦ h j.1 (Nat.lt_succ_of_lt j.2), h m' (Nat.lt_succ_self m')⟩
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
        · exact h1 ⟨j, hj_lt⟩
        · exact h2
    have hprev : {w : ℕ → DistSpace q | (fun i : ↥(Finset.Ico k (k + m')) ↦ w i.1) ∈ S_fin} =
        {w | ∀ j < m', ‖w (k + j)‖ ≤ δ} := by
      ext w
      simp only [Set.mem_ofPred_eq, S_fin]
      exact ⟨fun h j hj ↦ h ⟨j, hj⟩, fun h j ↦ h j.1 j.2⟩
    have hball_m : MeasurableSet {z : DistSpace q | ‖z‖ ≤ δ} :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    have hlast : μ {w : ℕ → DistSpace q | (fun j : ↥({k + m'} : Finset ℕ) ↦ w j.1) ∈ T_fin} =
        μ {w : ℕ → DistSpace q | ‖w 0‖ ≤ δ} := by
      have heq1 : {w : ℕ → DistSpace q | (fun j : ↥({k + m'} : Finset ℕ) ↦ w j.1) ∈ T_fin} =
          (fun w : ℕ → DistSpace q ↦ w (k + m')) ⁻¹' {z | ‖z‖ ≤ δ} := by
        ext w; simp [T_fin]
      have heq0 : {w : ℕ → DistSpace q | ‖w 0‖ ≤ δ} =
          (fun w : ℕ → DistSpace q ↦ w 0) ⁻¹' {z | ‖z‖ ≤ δ} := rfl
      rw [heq1, heq0,
        ← Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ ↦ DistSpace q) (k + m')) hball_m,
        ← Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ ↦ DistSpace q) 0) hball_m,
        hmarg (k + m')]
    rw [hsplit, measure_inter_block_eq_mul hind hdisj hSm hTm, hprev, hlast,
      measure_smallBlock hind hmarg δ k m', pow_succ]

private lemma measure_allBlocksFail {q : ℕ} {μ : Measure (ℕ → DistSpace q)}
    [IsProbabilityMeasure μ]
    (hind : iIndepFun (fun (k : ℕ) (w : ℕ → DistSpace q) ↦ w k) μ)
    (hmarg : ∀ k : ℕ, μ.map (fun w ↦ w k) = μ.map (fun w ↦ w 0))
    (δ : ℝ) (M : ℕ) :
    ∀ n : ℕ,
      μ {w : ℕ → DistSpace q | ∀ b < n, ∃ j < M, δ < ‖w (b * M + j)‖} =
        (1 - (μ {w : ℕ → DistSpace q | ‖w 0‖ ≤ δ}) ^ M) ^ n
  | 0 => by simp [measure_univ]
  | n + 1 => by
    let S_fin : Set (↥(Finset.range (n * M)) → DistSpace q) :=
      {f | ∀ b : Fin n, ∃ j : Fin M,
        δ < ‖f ⟨b.1 * M + j.1, Finset.mem_range.mpr
          (by nlinarith [b.isLt, j.isLt])⟩‖}
    let T_fin : Set (↥(Finset.Ico (n * M) ((n + 1) * M)) → DistSpace q) :=
      {g | ∃ j : Fin M, δ < ‖g ⟨n * M + j.1, Finset.mem_Ico.mpr
        ⟨Nat.le_add_right _ _, by nlinarith [j.isLt]⟩⟩‖}
    have hSm : MeasurableSet S_fin := by
      have h_eq : S_fin = ⋂ b : Fin n, ⋃ j : Fin M,
          {f : ↥(Finset.range (n * M)) → DistSpace q |
            δ < ‖f ⟨b.1 * M + j.1, Finset.mem_range.mpr
              (by nlinarith [b.isLt, j.isLt])⟩‖} := by
        ext f; simp [S_fin]
      rw [h_eq]
      exact MeasurableSet.iInter fun b ↦ MeasurableSet.iUnion fun j ↦
        (isOpen_lt continuous_const (continuous_norm.comp (continuous_apply _))).measurableSet
    have hTm : MeasurableSet T_fin := by
      have h_eq : T_fin = ⋃ j : Fin M,
          {g : ↥(Finset.Ico (n * M) ((n + 1) * M)) → DistSpace q |
            δ < ‖g ⟨n * M + j.1, Finset.mem_Ico.mpr
              ⟨Nat.le_add_right _ _, by nlinarith [j.isLt]⟩⟩‖} := by
        ext g; simp [T_fin]
      rw [h_eq]
      exact MeasurableSet.iUnion fun j ↦
        (isOpen_lt continuous_const (continuous_norm.comp (continuous_apply _))).measurableSet
    have hdisj : Disjoint (Finset.range (n * M)) (Finset.Ico (n * M) ((n + 1) * M)) := by
      rw [Finset.disjoint_left]
      intro a ha ha'
      rw [Finset.mem_range] at ha
      rw [Finset.mem_Ico] at ha'
      omega
    have hsplit : {w : ℕ → DistSpace q | ∀ b < n + 1, ∃ j < M, δ < ‖w (b * M + j)‖} =
        {w | (fun i : ↥(Finset.range (n * M)) ↦ w i.1) ∈ S_fin} ∩
          {w | (fun j : ↥(Finset.Ico (n * M) ((n + 1) * M)) ↦ w j.1) ∈ T_fin} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, S_fin, T_fin]
      constructor
      · intro h
        refine ⟨fun b ↦ ?_, ?_⟩
        · obtain ⟨j, hj, hnorm⟩ := h b.1 (Nat.lt_succ_of_lt b.2)
          exact ⟨⟨j, hj⟩, hnorm⟩
        · obtain ⟨j, hj, hnorm⟩ := h n (Nat.lt_succ_self n)
          exact ⟨⟨j, hj⟩, hnorm⟩
      · rintro ⟨h1, ⟨j₀, hj₀⟩⟩ b hb
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb_lt | rfl
        · obtain ⟨j, hj⟩ := h1 ⟨b, hb_lt⟩
          exact ⟨j.1, j.2, hj⟩
        · exact ⟨j₀.1, j₀.2, hj₀⟩
    have hprev : {w : ℕ → DistSpace q | (fun i : ↥(Finset.range (n * M)) ↦ w i.1) ∈ S_fin} =
        {w | ∀ b < n, ∃ j < M, δ < ‖w (b * M + j)‖} := by
      ext w
      simp only [Set.mem_ofPred_eq, S_fin]
      constructor
      · intro h b hb
        obtain ⟨j, hj⟩ := h ⟨b, hb⟩
        exact ⟨j.1, j.2, hj⟩
      · intro h b
        obtain ⟨j, hj, hnorm⟩ := h b.1 b.2
        exact ⟨⟨j, hj⟩, hnorm⟩
    have hT_eq : {w : ℕ → DistSpace q |
        (fun j : ↥(Finset.Ico (n * M) ((n + 1) * M)) ↦ w j.1) ∈ T_fin} =
        ({w : ℕ → DistSpace q | ∀ j < M, ‖w (n * M + j)‖ ≤ δ})ᶜ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, not_le, T_fin]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.1, j.2, hj⟩, fun ⟨j, hj, hnorm⟩ ↦ ⟨⟨j, hj⟩, hnorm⟩⟩
    have hblock_meas : MeasurableSet {w : ℕ → DistSpace q | ∀ j < M, ‖w (n * M + j)‖ ≤ δ} := by
      have h_eq : {w : ℕ → DistSpace q | ∀ j < M, ‖w (n * M + j)‖ ≤ δ} = ⋂ j : Fin M,
          {w : ℕ → DistSpace q | ‖w (n * M + j.1)‖ ≤ δ} := by
        ext w
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        exact ⟨fun h j ↦ h j.1 j.2, fun h j hj ↦ h ⟨j, hj⟩⟩
      rw [h_eq]
      exact MeasurableSet.iInter fun j ↦
        (isClosed_le (continuous_norm.comp (continuous_apply _)) continuous_const).measurableSet
    rw [hsplit, measure_inter_block_eq_mul hind hdisj hSm hTm, hprev, hT_eq,
      measure_compl hblock_meas (measure_ne_top μ _), measure_univ,
      measure_smallBlock hind hmarg δ (n * M) M, measure_allBlocksFail hind hmarg δ M n, pow_succ]

private lemma sum_range_mul_geom_div_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {M : ℕ}
    (hM : 1 ≤ M) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ (k / M) ≤ (M : ℝ) * (1 - r)⁻¹ := by
  have hM_pos : 0 < M := hM
  have hsplit : ∑ k ∈ Finset.range (n * M), r ^ (k / M) =
      ∑ q ∈ Finset.range n, ∑ j ∈ Finset.range M, r ^ ((q * M + j) / M) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  have hinner (q : ℕ) :
      ∑ j ∈ Finset.range M, r ^ ((q * M + j) / M) = (M : ℝ) * r ^ q := by
    have hterm : ∀ j ∈ Finset.range M, r ^ ((q * M + j) / M) = r ^ q := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt hj, zero_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsub : Finset.range n ⊆ Finset.range (n * M) :=
    Finset.range_mono (Nat.le_mul_of_pos_right n hM_pos)
  have hle1 : ∑ k ∈ Finset.range n, r ^ (k / M) ≤ ∑ k ∈ Finset.range (n * M), r ^ (k / M) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ pow_nonneg hr0 _
  have hgeom : ∑ q ∈ Finset.range n, r ^ q ≤ (1 - r)⁻¹ := by
    have hsum := summable_geometric_of_lt_one hr0 hr1
    exact (hsum.sum_le_tsum (Finset.range n) fun i _ ↦ pow_nonneg hr0 i).trans_eq
      (tsum_geometric_of_lt_one hr0 hr1)
  calc ∑ k ∈ Finset.range n, r ^ (k / M)
      ≤ ∑ k ∈ Finset.range (n * M), r ^ (k / M) := hle1
    _ = ∑ q ∈ Finset.range n, (M : ℝ) * r ^ q := by
        rw [hsplit]
        exact Finset.sum_congr rfl fun q _ ↦ hinner q
    _ = (M : ℝ) * ∑ q ∈ Finset.range n, r ^ q := by rw [← Finset.mul_sum]
    _ ≤ (M : ℝ) * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg M)

/-- **Remark 3.1 extension of Lemma 4.4 (`\label{lem:bc}`, `\label{rem:detectable}`,
`paper.tex:516-518, 843-848`)**: under `DynamicsRegularities`, `PosSemidefCost`,
`DetectableStageCost`, and `DARETerminalCost`, for every $\mathbb{P} \in \mathcal{Q}$,
$d \in \mathcal{D}$, and $x \in \mathcal{X}$, the exit probabilities
$\mathbb{P}(\phi_d(k; x, \mathbf{w}_\infty) \notin \mathbb{X}_f)$ are summable with
explicitly bounded total mass. -/
theorem lemma_bc_of_detectable {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hdet : DetectableStageCost A B G Q Z Xf W N)
    (hdare : DARETerminalCost A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsPointwiseOptimalControl A B G Q R P Z Xf W N κ) :
    ∀ μ ∈ iidSmallBallMeasures W, ∀ d ∈ compatibleAmbiguityParams W,
      ∀ x ∈ feasibleSet A B G Z Xf W N,
        ∃ p : ℝ, 0 ≤ p ∧
          Summable (fun k : ℕ ↦ (μ {w | closedLoopTraj A B G κ d k x w ∉ Xf}).toReal) ∧
          (∑' k : ℕ, (μ {w | closedLoopTraj A B G κ d k x w ∉ Xf}).toReal) ≤ p := by
  intro μ hμ d hd x hx
  rcases (detectableStageCost_iff).mp hdet with ⟨_, _, hX_bdd | hXf_univ⟩
  · rcases (mem_iidSmallBallMeasures_iff).mp hμ with ⟨hadm, hmarg, _, hsmall⟩
    rcases (isAdmissibleDisturbanceSeq_iff).mp hadm with ⟨hprob, hsupp, hind, _⟩
    have : IsProbabilityMeasure μ := hprob
    obtain ⟨lam, hlam, c, hc, γ, hγ, hiss⟩ :=
      theorem_iss_uniform_of_detectable hN hreg hcost hdet hdare hκ
    rcases (dareTerminalCost_iff).mp hdare with ⟨_, _, _, _, _, h0_int⟩
    rcases (isClassK_iff).mp hγ with ⟨hγ_contOn, hγ_mono, hγ_zero⟩
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int) with
      ⟨r_f, hr_f_pos, hr_f_sub⟩
    obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hX_bdd
    let R_X : ℝ := max R₀ 1
    have hR_X_pos : 0 < R_X := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have htend : Filter.Tendsto (fun M : ℕ ↦ lam ^ M * (c * R_X)) Filter.atTop (nhds 0) := by
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hlam.1.le hlam.2).mul_const (c * R_X)
      simpa using h0
    obtain ⟨M₀, hM₀⟩ :=
      Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds (half_pos hr_f_pos)))
    let M : ℕ := max M₀ 1
    have hM_pos : 1 ≤ M := le_max_right _ _
    have hlamM : lam ^ M * c * R_X < r_f / 2 := by
      simpa only [mul_assoc] using hM₀ M (le_max_left _ _)
    have hγ_cont : ContinuousWithinAt γ (Set.Ici 0) 0 := hγ_contOn 0 (Set.mem_Ici.mpr le_rfl)
    obtain ⟨δ, hδ_pos, hδ_bound⟩ :=
      Metric.continuousWithinAt_iff.mp hγ_cont (r_f / 2) (half_pos hr_f_pos)
    have hγδ : γ (δ / 2) < r_f / 2 := by
      have h0_lt : δ / 2 ∈ Set.Ici (0 : ℝ) := (half_pos hδ_pos).le
      have hdist : dist (δ / 2) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
        linarith
      have hsub := hδ_bound h0_lt hdist
      rw [Real.dist_eq, hγ_zero, sub_zero, abs_of_nonneg (hγ.nonneg h0_lt)] at hsub
      exact hsub
    let δ' : ℝ := δ / 2
    have hδ'_pos : 0 < δ' := half_pos hδ_pos
    let S_allW : Set (ℕ → DistSpace q) := Set.univ.pi fun _ : ℕ ↦ W
    have h0W : (0 : DistSpace q) ∈ W := (dynamicsRegularities_iff).mp hreg |>.2.2.2.2.2.2.2.1
    have hrpi_feas : IsRPI A B G Z Xf W N κ (feasibleSet A B G Z Xf W N) :=
      feasibleSet_isRPI hN hcost (hdare.terminalCostConstraint hcost) hκ
    have htraj_feas (w : ℕ → DistSpace q) (hw : ∀ i, w i ∈ W) (k : ℕ) :
        closedLoopTraj A B G κ d k x w ∈ feasibleSet A B G Z Xf W N := by
      induction k with
      | zero => simpa [closedLoopTraj_zero] using hx
      | succ k ih =>
        rw [closedLoopTraj_succ]
        exact ((isRPI_iff).mp hrpi_feas).2 _ ih _ (hw k) d hd
    let F_fail (n : ℕ) : Set (ℕ → DistSpace q) :=
      {w | ∀ b < n, ∃ j < M, δ' < ‖w (b * M + j)‖}
    have hsub_fail (k : ℕ) :
        {w | closedLoopTraj A B G κ d k x w ∉ Xf} ⊆ F_fail (k / M) ∪ S_allWᶜ := by
      intro w hw_not
      by_cases hwW : w ∈ S_allW
      · left
        intro b hb_lt
        by_contra hblock
        push Not at hblock
        have hw_all : ∀ i, w i ∈ W := fun i ↦ hwW i (Set.mem_univ i)
        let y := closedLoopTraj A B G κ d (b * M) x w
        have hy_feas : y ∈ feasibleSet A B G Z Xf W N := htraj_feas w hw_all (b * M)
        have hy_norm : ‖y‖ ≤ R_X := (hR₀ y hy_feas).trans (le_max_left _ _)
        let w_tr : ℕ → DistSpace q := fun j ↦ if j < M then w (b * M + j) else 0
        have hw_tr_W : ∀ j : ℕ, w_tr j ∈ W := fun j ↦ by
          dsimp only [w_tr]; split_ifs with hj
          · exact hw_all (b * M + j)
          · exact h0W
        have hwinf_le : seqInfNorm w_tr ≤ δ' := by
          rw [seqInfNorm_def]
          refine csSup_le (Set.range_nonempty _) ?_
          rintro _ ⟨j, rfl⟩
          dsimp only [w_tr]
          split_ifs with hj
          · exact hblock j hj
          · simp [hδ'_pos.le]
        have hwinf_nn : 0 ≤ seqInfNorm w_tr := by
          rw [seqInfNorm_def]
          refine (norm_nonneg (w_tr 0)).trans (le_csSup ⟨δ', ?_⟩ ⟨0, rfl⟩)
          rintro _ ⟨j, rfl⟩
          dsimp only [w_tr]
          split_ifs with hj
          · exact hblock j hj
          · simp [hδ'_pos.le]
        have hγ_le : γ (seqInfNorm w_tr) ≤ γ δ' := by
          rcases eq_or_lt_of_le hwinf_le with heq | hlt
          · rw [heq]
          · exact (hγ_mono hwinf_nn hδ'_pos.le hlt).le
        have htraj_tr : closedLoopTraj A B G κ d ((b + 1) * M) x w =
            closedLoopTraj A B G κ d M y w_tr := by
          rw [show (b + 1) * M = b * M + M by ring, closedLoopTraj_add]
          exact closedLoopTraj_eq_of_prefix A B G κ d M y fun j hj ↦ by simp [w_tr, hj]
        have hiss_M := hiss d hd M y hy_feas w_tr hw_tr_W
        rw [← htraj_tr] at hiss_M
        have hnorm_lt : ‖closedLoopTraj A B G κ d ((b + 1) * M) x w‖ < r_f := by
          have h1 : lam ^ M * c * ‖y‖ ≤ lam ^ M * c * R_X :=
            mul_le_mul_of_nonneg_left hy_norm
              (mul_nonneg (pow_nonneg hlam.1.le M) hc.le)
          linarith
        have hmem_Xf : closedLoopTraj A B G κ d ((b + 1) * M) x w ∈ Xf :=
          hr_f_sub (by simpa [Metric.mem_ball, dist_zero_right] using hnorm_lt)
        have hle_k : (b + 1) * M ≤ k :=
          (Nat.mul_le_mul_right M (Nat.succ_le_of_lt hb_lt)).trans (Nat.div_mul_le_self k M)
        exact hw_not (closedLoopTraj_mem_Xf_of_le hN hreg hcost hdare hκ hd hw_all hmem_Xf hle_k)
      · exact Or.inr hwW
    let p₀ : ENNReal := μ {w | ‖w 0‖ ≤ δ'}
    have hp₀_pos : 0 < p₀ := hsmall δ' hδ'_pos
    have hp₀_le1 : p₀ ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    let r : ℝ := 1 - p₀.toReal ^ M
    have hp₀_real_pos : 0 < p₀.toReal :=
      ENNReal.toReal_pos hp₀_pos.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hp₀_le1)
    have hp₀_real_le1 : p₀.toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp₀_le1
    have hr0 : 0 ≤ r := sub_nonneg.mpr (pow_le_one₀ hp₀_real_pos.le hp₀_real_le1)
    have hr1 : r < 1 := sub_lt_self 1 (pow_pos hp₀_real_pos M)
    have hmeas_le (k : ℕ) :
        (μ {w | closedLoopTraj A B G κ d k x w ∉ Xf}).toReal ≤ r ^ (k / M) := by
      have hμ_le : μ {w | closedLoopTraj A B G κ d k x w ∉ Xf} ≤
          μ (F_fail (k / M)) := by
        calc μ {w | closedLoopTraj A B G κ d k x w ∉ Xf}
            ≤ μ (F_fail (k / M) ∪ S_allWᶜ) := measure_mono (hsub_fail k)
          _ ≤ μ (F_fail (k / M)) + μ S_allWᶜ := measure_union_le _ _
          _ = μ (F_fail (k / M)) := by rw [hsupp, add_zero]
      rw [measure_allBlocksFail hind hmarg δ' M (k / M)] at hμ_le
      have htoReal := ENNReal.toReal_mono
        (ENNReal.pow_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)) hμ_le
      have hp₀_pow_le1 : p₀ ^ M ≤ 1 := pow_le_one₀ (bot_le : (0 : ENNReal) ≤ p₀) hp₀_le1
      have hpow_eq : ((1 - p₀ ^ M) ^ (k / M)).toReal = r ^ (k / M) := by
        rw [ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hp₀_pow_le1 ENNReal.one_ne_top,
          ENNReal.toReal_one, ENNReal.toReal_pow]
      exact htoReal.trans_eq hpow_eq
    let p : ℝ := (M : ℝ) * (1 - r)⁻¹
    have hp0 : 0 ≤ p := mul_nonneg (Nat.cast_nonneg M) (inv_nonneg.mpr (sub_nonneg.mpr hr1.le))
    have hpart (n : ℕ) :
        ∑ k ∈ Finset.range n, (μ {w | closedLoopTraj A B G κ d k x w ∉ Xf}).toReal ≤ p :=
      (Finset.sum_le_sum fun k _ ↦ hmeas_le k).trans (sum_range_mul_geom_div_le hr0 hr1 hM_pos n)
    have hsum := summable_of_sum_range_le (fun k ↦ ENNReal.toReal_nonneg) hpart
    exact ⟨p, hp0, hsum, Real.tsum_le_of_sum_range_le (fun k ↦ ENNReal.toReal_nonneg) hpart⟩
  · refine ⟨0, le_refl 0, ?_, ?_⟩
    · simp [hXf_univ, summable_zero]
    · simp [hXf_univ]

/-- **Lemma 4.4 (`\label{lem:bc}`, `paper.tex:843-848`)**: under Assumptions 2.1(ii), 2.2, 3.2,
and 3.3, for all $\mathbb{P} \in \mathcal{Q}$, $d \in \mathcal{D}$, and $x \in \mathcal{X}$,
the terminal-set exit probabilities $\mathbb{P}(\phi_d(k; x, \mathbf{w}_\infty) \notin
\mathbb{X}_f)$ are summable with finite sum bounded by some $p \in [0, \infty)$. -/
theorem lemma_bc {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (htrack : PosDefStageCost A B G Q Z Xf W N)
    (hdare : DARETerminalCost A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsPointwiseOptimalControl A B G Q R P Z Xf W N κ) :
    ∀ μ ∈ iidSmallBallMeasures W, ∀ d ∈ compatibleAmbiguityParams W,
      ∀ x ∈ feasibleSet A B G Z Xf W N,
        ∃ p : ℝ, 0 ≤ p ∧
          Summable (fun k : ℕ ↦ (μ {w | closedLoopTraj A B G κ d k x w ∉ Xf}).toReal) ∧
          (∑' k : ℕ, (μ {w | closedLoopTraj A B G κ d k x w ∉ Xf}).toReal) ≤ p :=
  lemma_bc_of_detectable hN hreg hcost (posDefStageCost_imp_detectableStageCost htrack) hdare hκ

/-- **Borel–Cantelli corollary (`paper.tex:850-853`)** under `DetectableStageCost`: for every
$\mathbb{P} \in \mathcal{Q}$, $d \in \mathcal{D}$, and $x \in \mathcal{X}$, the closed-loop
trajectory enters $\mathbb{X}_f$ and remains in $\mathbb{X}_f$ thereafter almost surely. -/
theorem ae_eventually_mem_terminalSet_of_detectable {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hdet : DetectableStageCost A B G Q Z Xf W N)
    (hdare : DARETerminalCost A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsPointwiseOptimalControl A B G Q R P Z Xf W N κ) :
    ∀ μ ∈ iidSmallBallMeasures W, ∀ d ∈ compatibleAmbiguityParams W,
      ∀ x ∈ feasibleSet A B G Z Xf W N,
        ∀ᵐ w ∂μ, ∀ᶠ k in Filter.atTop, closedLoopTraj A B G κ d k x w ∈ Xf := by
  intro μ hμ d hd x hx
  have : IsProbabilityMeasure μ :=
    ((isAdmissibleDisturbanceSeq_iff).mp ((mem_iidSmallBallMeasures_iff).mp hμ).1).1
  obtain ⟨p, hp0, hsum, htsum⟩ := lemma_bc_of_detectable hN hreg hcost hdet hdare hκ μ hμ d hd x hx
  let s : ℕ → Set (ℕ → DistSpace q) := fun k ↦ {w | closedLoopTraj A B G κ d k x w ∉ Xf}
  have hfinite : (∑' k : ℕ, μ (s k)) ≠ ⊤ := by
    have heq (k : ℕ) : μ (s k) = ENNReal.ofReal ((μ (s k)).toReal) :=
      (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    have htsum_eq : ∑' k : ℕ, μ (s k) =
        ENNReal.ofReal (∑' k : ℕ, (μ (s k)).toReal) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsum]
      exact tsum_congr heq
    rw [htsum_eq]
    exact ENNReal.ofReal_ne_top
  simpa only [s, Set.mem_ofPred_eq, not_not] using MeasureTheory.ae_eventually_notMem hfinite

/-- **Borel–Cantelli corollary (`paper.tex:850-853`)**: under Assumptions 2.1(ii), 2.2, 3.2, and
3.3, for every $\mathbb{P} \in \mathcal{Q}$, $d \in \mathcal{D}$, and $x \in \mathcal{X}$,
$\phi_d(k; x, \mathbf{w}_\infty) \in \mathbb{X}_f$ eventually almost surely. -/
theorem ae_eventually_mem_terminalSet {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (htrack : PosDefStageCost A B G Q Z Xf W N)
    (hdare : DARETerminalCost A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsPointwiseOptimalControl A B G Q R P Z Xf W N κ) :
    ∀ μ ∈ iidSmallBallMeasures W, ∀ d ∈ compatibleAmbiguityParams W,
      ∀ x ∈ feasibleSet A B G Z Xf W N,
        ∀ᵐ w ∂μ, ∀ᶠ k in Filter.atTop, closedLoopTraj A B G κ d k x w ∈ Xf :=
  ae_eventually_mem_terminalSet_of_detectable hN hreg hcost
    (posDefStageCost_imp_detectableStageCost htrack) hdare hκ

end TerminalConvergence

/-! ### 3. Theorem 3.5 (`thm:performance_opt`) and Corollary 3.6 (`cor:equal`) -/

section ExactLongTermPerformance

/-- **Remark 3.1 extension of Theorem 3.5 (`\label{thm:performance_opt}`, `\label{rem:detectable}`,
`paper.tex:494-500, 516-518, 857-906`)**: under `DynamicsRegularities`, `PosSemidefCost`,
`DetectableStageCost`, and `DARETerminalCost`, for every $x \in \mathcal{X}$, $d \in \mathcal{D}$,
and $\mathbb{P} \in \mathcal{Q}$, the stage costs are integrable and the average closed-loop cost
converges to $\mathrm{tr}(G' P G \Sigma)$ with $\Sigma = \mathbb{E}_{\mathbb{P}}[w(i) w(i)']$. -/
theorem theorem_performance_opt_of_detectable {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hdet : DetectableStageCost A B G Q Z Xf W N)
    (hdare : DARETerminalCost A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsDRMPCControlLaw A B G Q R P Z Xf W N κ) :
    ∀ x ∈ feasibleSet A B G Z Xf W N, ∀ d ∈ compatibleAmbiguityParams W,
      ∀ μ ∈ iidSmallBallMeasures W,
        (∀ k : ℕ, Integrable (fun w ↦ stageCost Q R (closedLoopTraj A B G κ d k x w)
          (κ d (closedLoopTraj A B G κ d k x w))) μ) ∧
        Filter.Tendsto (fun k : ℕ ↦ avgClosedLoopCost A B G Q R κ k x d μ)
          Filter.atTop
          (nhds ((Gᵀ * P * G * secondMomentMatrix (μ.map fun w ↦ w 0)).trace)) := by
  intro x hx d hd μ hμ
  rcases (isDRMPCControlLaw_iff).mp hκ with ⟨hκ_pt, hκ_m⟩
  have hκ_d : Measurable (κ d) := hκ_m d hd
  rcases (mem_iidSmallBallMeasures_iff).mp hμ with ⟨hadm, hmarg, hlp0_seq, _⟩
  rcases (isAdmissibleDisturbanceSeq_iff).mp hadm with ⟨hprob, hsupp, hind, hzm⟩
  have : IsProbabilityMeasure μ := hprob
  rcases (dareTerminalCost_iff).mp hdare with ⟨hR, hP, _, _, _, _⟩
  have hricc := hdare.riccatiStep_eq
  have hW_ae : ∀ᵐ w ∂μ, ∀ i : ℕ, w i ∈ W :=
    (ae_iff.mpr hsupp).mono fun w hw i ↦ hw i (Set.mem_univ i)
  have hrpi_feas : IsRPI A B G Z Xf W N κ (feasibleSet A B G Z Xf W N) :=
    feasibleSet_isRPI hN hcost (hdare.terminalCostConstraint hcost) hκ_pt
  have hX_feas_ae : ∀ᵐ w ∂μ, ∀ i : ℕ,
      closedLoopTraj A B G κ d i x w ∈ feasibleSet A B G Z Xf W N :=
    hW_ae.mono fun w hw i ↦ by
      induction i with
      | zero => simpa [closedLoopTraj_zero] using hx
      | succ i ih =>
        rw [closedLoopTraj_succ]
        exact ((isRPI_iff).mp hrpi_feas).2 _ ih _ (hw i) d hd
  obtain ⟨lam, hlam, c, hc, γ, hγ, hiss⟩ :=
    theorem_iss_uniform_of_detectable hN hreg hcost hdet hdare hκ_pt
  rcases (isClassK_iff).mp hγ with ⟨_, hγ_mono, _⟩
  rcases (dynamicsRegularities_iff).mp hreg with
    ⟨_, _, _, _, hU_bdd, _, _, _, hW_bdd, _, _, _, _, hXf_cl, _⟩
  obtain ⟨R_W₀, hR_W₀⟩ := isBounded_iff_forall_norm_le.mp hW_bdd
  obtain ⟨R_U₀, hR_U₀⟩ := isBounded_iff_forall_norm_le.mp hU_bdd
  let R_W : ℝ := max R_W₀ 0
  let R_U : ℝ := max R_U₀ 0
  have hR_W_nn : 0 ≤ R_W := le_max_right _ _
  have hR_U_nn : 0 ≤ R_U := le_max_right _ _
  let C_x : ℝ := c * ‖x‖ + γ R_W
  have hC_x_nn : 0 ≤ C_x := add_nonneg (mul_nonneg hc.le (norm_nonneg x)) (hγ.nonneg hR_W_nn)
  have hbound_ae : ∀ᵐ w ∂μ, ∀ i : ℕ,
      ‖closedLoopTraj A B G κ d i x w‖ ≤ C_x ∧
      ‖κ d (closedLoopTraj A B G κ d i x w)‖ ≤ R_U ∧
      ‖w i‖ ≤ R_W := by
    filter_upwards [hW_ae, hX_feas_ae] with w hw hfeas i
    have hwinf_le : seqInfNorm w ≤ R_W := by
      rw [seqInfNorm_def]
      exact csSup_le (Set.range_nonempty _) fun _ ⟨j, hj⟩ ↦
        hj ▸ (hR_W₀ (w j) (hw j)).trans (le_max_left _ _)
    have hwinf_nn : 0 ≤ seqInfNorm w := by
      rw [seqInfNorm_def]
      exact (norm_nonneg (w 0)).trans (le_csSup
        (⟨R_W, by rintro _ ⟨j, rfl⟩; exact (hR_W₀ (w j) (hw j)).trans (le_max_left _ _)⟩)
        ⟨0, rfl⟩)
    have hγ_le : γ (seqInfNorm w) ≤ γ R_W := by
      rcases eq_or_lt_of_le hwinf_le with heq | hlt
      · rw [heq]
      · exact (hγ_mono hwinf_nn hR_W_nn hlt).le
    have hlam_le : lam ^ i ≤ 1 := pow_le_one₀ hlam.1.le hlam.2.le
    have hx_le : ‖closedLoopTraj A B G κ d i x w‖ ≤ C_x := by
      have hiss_i := hiss d hd i x hx w hw
      have hmul : lam ^ i * c * ‖x‖ ≤ c * ‖x‖ := by
        nlinarith [mul_nonneg hc.le (norm_nonneg x)]
      linarith
    have hu_le : ‖κ d (closedLoopTraj A B G κ d i x w)‖ ≤ R_U :=
      (hR_U₀ _ (kappa_mem_U_of_mem_feasibleSet hN hreg hκ_pt hd (hfeas i))).trans
        (le_max_left _ _)
    have hw_le : ‖w i‖ ≤ R_W := (hR_W₀ (w i) (hw i)).trans (le_max_left _ _)
    exact ⟨hx_le, hu_le, hw_le⟩
  let normQ : ℝ := ‖Q.toEuclideanLin.toContinuousLinearMap‖
  let normR : ℝ := ‖R.toEuclideanLin.toContinuousLinearMap‖
  let normP : ℝ := ‖P.toEuclideanLin.toContinuousLinearMap‖
  let normG : ℝ := ‖G.toEuclideanLin.toContinuousLinearMap‖
  let B_P : ℝ := normP * C_x ^ 2
  let B_l : ℝ := normQ * C_x ^ 2 + normR * R_U ^ 2
  let B_W : ℝ := normP * (normG * R_W) ^ 2
  let η : ℝ := 2 * B_P + B_l + B_W
  have hB_P_nn : 0 ≤ B_P := mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have hB_l_nn : 0 ≤ B_l := add_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))
    (mul_nonneg (norm_nonneg _) (sq_nonneg _))
  have hB_W_nn : 0 ≤ B_W := mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have hη_nn : 0 ≤ η := by positivity
  have hquad_le (d' : ℕ) (M : Matrix (Fin d') (Fin d') ℝ) (v : EuclideanSpace ℝ (Fin d')) :
      |quadForm M v| ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ ^ 2 := by
    rw [quadForm_apply]
    calc |⟪v, M.toEuclideanLin v⟫_ℝ|
        ≤ ‖v‖ * ‖M.toEuclideanLin.toContinuousLinearMap v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (M.toEuclideanLin.toContinuousLinearMap.le_opNorm v)
            (norm_nonneg v)
      _ = ‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ ^ 2 := by ring
  let X_traj : ℕ → (ℕ → DistSpace q) → StateSpace n :=
    fun i ↦ closedLoopTraj A B G κ d i x
  let U_traj : ℕ → (ℕ → DistSpace q) → InputSpace m :=
    fun i w ↦ κ d (X_traj i w)
  let V_val : ℕ → (ℕ → DistSpace q) → ℝ := fun i w ↦ terminalCost P (X_traj i w)
  let l_val : ℕ → (ℕ → DistSpace q) → ℝ := fun i w ↦ stageCost Q R (X_traj i w) (U_traj i w)
  let W_val : ℕ → (ℕ → DistSpace q) → ℝ :=
    fun i w ↦ terminalCost P (G.toEuclideanLin (w i))
  let ζ : ℕ → (ℕ → DistSpace q) → ℝ :=
    fun i w ↦ V_val (i + 1) w - V_val i w + l_val i w - W_val i w
  have hX_meas (i : ℕ) : Measurable (X_traj i) := measurable_closedLoopTraj A B G hκ_d x i
  have hterm_cont : Continuous (terminalCost P) := by
    change Continuous (fun x ↦ terminalCost P x)
    simp_rw [terminalCost_apply]
    exact continuous_id.inner P.toEuclideanLin.toContinuousLinearMap.continuous
  have hstage_cont : Continuous (fun p : StateSpace n × InputSpace m ↦ stageCost Q R p.1 p.2) := by
    simp_rw [stageCost_apply]
    exact (continuous_fst.inner
      (Q.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_fst)).add
      (continuous_snd.inner
        (R.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_snd))
  have hV_meas (i : ℕ) : Measurable (V_val i) := hterm_cont.measurable.comp (hX_meas i)
  have hl_meas (i : ℕ) : Measurable (l_val i) :=
    hstage_cont.measurable.comp ((hX_meas i).prodMk (hκ_d.comp (hX_meas i)))
  have hW_meas (i : ℕ) : Measurable (W_val i) :=
    (hterm_cont.comp G.toEuclideanLin.toContinuousLinearMap.continuous).measurable.comp
      (measurable_pi_apply (X := fun _ : ℕ ↦ DistSpace q) i)
  have hV_int (i : ℕ) : Integrable (V_val i) μ := by
    refine (integrable_const B_P).mono' (hV_meas i).aestronglyMeasurable ?_
    refine hbound_ae.mono fun w hw ↦ ?_
    have hx_le := (hw i).1
    have hq := hquad_le n P (X_traj i w)
    have hmul : normP * ‖X_traj i w‖ ^ 2 ≤ B_P :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (X_traj i w)]) hx_le)
        (norm_nonneg _)
    dsimp only [V_val]
    rw [terminalCost_def, Real.norm_eq_abs]
    exact hq.trans hmul
  have hl_int (i : ℕ) : Integrable (l_val i) μ := by
    refine (integrable_const B_l).mono' (hl_meas i).aestronglyMeasurable ?_
    refine hbound_ae.mono fun w hw ↦ ?_
    have h1 := hquad_le n Q (X_traj i w)
    have h2 := hquad_le m R (U_traj i w)
    have h1' : normQ * ‖X_traj i w‖ ^ 2 ≤ normQ * C_x ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (X_traj i w)]) (hw i).1)
        (norm_nonneg _)
    have h2' : normR * ‖U_traj i w‖ ^ 2 ≤ normR * R_U ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (U_traj i w)]) (hw i).2.1)
        (norm_nonneg _)
    have htri : |stageCost Q R (X_traj i w) (U_traj i w)| ≤
        |quadForm Q (X_traj i w)| + |quadForm R (U_traj i w)| := by
      rw [stageCost_def]
      exact abs_add_le _ _
    dsimp only [l_val]
    rw [Real.norm_eq_abs]
    exact htri.trans (add_le_add (h1.trans h1') (h2.trans h2'))
  have hW_int (i : ℕ) : Integrable (W_val i) μ := by
    refine (integrable_const B_W).mono' (hW_meas i).aestronglyMeasurable ?_
    refine hbound_ae.mono fun w hw ↦ ?_
    have h1 := hquad_le n P (G.toEuclideanLin (w i))
    have hG_le : ‖G.toEuclideanLin (w i)‖ ≤ normG * R_W :=
      (G.toEuclideanLin.toContinuousLinearMap.le_opNorm (w i)).trans
        (mul_le_mul_of_nonneg_left (hw i).2.2 (norm_nonneg _))
    have hG_nn : 0 ≤ normG * R_W := mul_nonneg (norm_nonneg _) hR_W_nn
    have hmul : normP * ‖G.toEuclideanLin (w i)‖ ^ 2 ≤ B_W :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (G.toEuclideanLin (w i)),
        hG_nn]) hG_le) (norm_nonneg _)
    dsimp only [W_val]
    rw [terminalCost_def, Real.norm_eq_abs]
    exact h1.trans hmul
  have hζ_ae (i : ℕ) : ∀ᵐ w ∂μ, |ζ i w| ≤ η := by
    refine hbound_ae.mono fun w hw ↦ ?_
    have hVi1 : |V_val (i + 1) w| ≤ B_P := by
      have hq := hquad_le n P (X_traj (i + 1) w)
      have hmul : normP * ‖X_traj (i + 1) w‖ ^ 2 ≤ B_P :=
        mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (X_traj (i + 1) w)])
          (hw (i + 1)).1) (norm_nonneg _)
      dsimp only [V_val]; rw [terminalCost_def]; exact hq.trans hmul
    have hVi : |V_val i w| ≤ B_P := by
      have hq := hquad_le n P (X_traj i w)
      have hmul : normP * ‖X_traj i w‖ ^ 2 ≤ B_P :=
        mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (X_traj i w)])
          (hw i).1) (norm_nonneg _)
      dsimp only [V_val]; rw [terminalCost_def]; exact hq.trans hmul
    have hli : |l_val i w| ≤ B_l := by
      have h1 := hquad_le n Q (X_traj i w)
      have h2 := hquad_le m R (U_traj i w)
      have h1' : normQ * ‖X_traj i w‖ ^ 2 ≤ normQ * C_x ^ 2 := mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [norm_nonneg (X_traj i w)]) (hw i).1) (norm_nonneg _)
      have h2' : normR * ‖U_traj i w‖ ^ 2 ≤ normR * R_U ^ 2 := mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [norm_nonneg (U_traj i w)]) (hw i).2.1) (norm_nonneg _)
      dsimp only [l_val]; rw [stageCost_def]
      exact (abs_add_le _ _).trans (add_le_add (h1.trans h1') (h2.trans h2'))
    have hWi : |W_val i w| ≤ B_W := by
      have h1 := hquad_le n P (G.toEuclideanLin (w i))
      have hG_le : ‖G.toEuclideanLin (w i)‖ ≤ normG * R_W :=
        (G.toEuclideanLin.toContinuousLinearMap.le_opNorm (w i)).trans
          (mul_le_mul_of_nonneg_left (hw i).2.2 (norm_nonneg _))
      have hG_nn : 0 ≤ normG * R_W := mul_nonneg (norm_nonneg _) hR_W_nn
      have hmul : normP * ‖G.toEuclideanLin (w i)‖ ^ 2 ≤ B_W := mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [norm_nonneg (G.toEuclideanLin (w i)), hG_nn]) hG_le)
        (norm_nonneg _)
      dsimp only [W_val]; rw [terminalCost_def]; exact h1.trans hmul
    have htri : |ζ i w| ≤ |V_val (i + 1) w| + |V_val i w| + |l_val i w| + |W_val i w| := by
      dsimp only [ζ]
      linarith [abs_sub (V_val (i + 1) w) (V_val i w),
        abs_add_le (V_val (i + 1) w - V_val i w) (l_val i w),
        abs_sub (V_val (i + 1) w - V_val i w + l_val i w) (W_val i w)]
    dsimp only [η]
    linarith
  let Sigma_true : Matrix (Fin q) (Fin q) ℝ := secondMomentMatrix (μ.map fun w ↦ w 0)
  have hlp0_map : MemLp id 2 (μ.map fun w ↦ w 0) :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_pi_apply (X := fun _ : ℕ ↦ DistSpace q) 0).aemeasurable).mpr hlp0_seq
  have hW_int_eq (i : ℕ) : ∫ w, W_val i w ∂μ = (Gᵀ * P * G * Sigma_true).trace := by
    have hq_map := integral_quadForm_eq_trace_secondMoment (Gᵀ * P * G) hlp0_map
    have heq : (fun w : ℕ → DistSpace q ↦ W_val i w) =
        fun w ↦ ⟪w i, (Gᵀ * P * G).toEuclideanLin (w i)⟫_ℝ := funext fun w ↦ by
      dsimp only [W_val]; rw [terminalCost_def]
      exact quadForm_mul_matrix G P (w i)
    have hmap_int :
        ∫ z, ⟪z, (Gᵀ * P * G).toEuclideanLin z⟫_ℝ ∂(μ.map fun w ↦ w i) =
          ∫ w, ⟪w i, (Gᵀ * P * G).toEuclideanLin (w i)⟫_ℝ ∂μ :=
      integral_map (measurable_pi_apply (X := fun _ : ℕ ↦ DistSpace q) i).aemeasurable
        (hmarg i ▸ hq_map.1.aestronglyMeasurable)
    rw [heq, ← hmap_int, hmarg i, hq_map.2]
  let Kf := dareGain A B R P
  let Acl := A + B * Kf
  let M_cross : Matrix (Fin q) (Fin n) ℝ := Gᵀ * P * Acl
  have hPsym : P.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
  have hGadj : G.toEuclideanLin.adjoint = Gᵀ.toEuclideanLin := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint G).symm
  have hcross (y : StateSpace n) (z : DistSpace q) :
      ⟪Acl.toEuclideanLin y, P.toEuclideanLin (G.toEuclideanLin z)⟫_ℝ =
        ⟪M_cross.toEuclideanLin y, z⟫_ℝ := by
    rw [← hPsym (Acl.toEuclideanLin y) (G.toEuclideanLin z),
      ← LinearMap.adjoint_inner_left G.toEuclideanLin, hGadj, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply, real_inner_comm]
  have hzm0 := (mem_zeroMeanMeasures_iff).mp (hzm 0)
  have hζ_int_bound (i : ℕ) :
      |∫ w, ζ i w ∂μ| ≤ η * (μ {w | X_traj i w ∉ Xf}).toReal := by
    classical
    let S_xf : Set (ℕ → DistSpace q) := {w | X_traj i w ∈ Xf}
    have hS_meas : MeasurableSet S_xf := (hX_meas i) hXf_cl.measurableSet
    let Z_i : (ℕ → DistSpace q) → DistSpace q :=
      fun w ↦ if X_traj i w ∈ Xf then M_cross.toEuclideanLin (X_traj i w) else 0
    have hζ_eq (w : ℕ → DistSpace q) :
        ζ i w = S_xfᶜ.indicator (ζ i) w + 2 * ⟪Z_i w, w i⟫_ℝ := by
      by_cases hw : w ∈ S_xf
      · have hw_xf : X_traj i w ∈ Xf := hw
        have hu_eq : U_traj i w = Kf.toEuclideanLin (X_traj i w) :=
          (lemma_K_f hN hreg hcost hdare hκ_pt).1 (X_traj i w) hw_xf d hd
        have hx1_eq : X_traj (i + 1) w =
            A.toEuclideanLin (X_traj i w) + B.toEuclideanLin (U_traj i w) +
              G.toEuclideanLin (w i) := by
          dsimp only [X_traj]; rw [closedLoopTraj_succ, closedLoopStep_def]
        have hcomp := stageCost_add_terminalCost_sub_of_dare (G := G) hR hP.posSemidef hricc
          (X_traj i w) (U_traj i w) (w i)
        have hdiff0 : U_traj i w - Kf.toEuclideanLin (X_traj i w) = 0 := sub_eq_zero.mpr hu_eq
        have hAxBu : A.toEuclideanLin (X_traj i w) + B.toEuclideanLin (U_traj i w) =
            Acl.toEuclideanLin (X_traj i w) := by
          rw [hu_eq, ← toEuclideanLin_mul_apply B Kf]
          ext r; simp [Acl, Matrix.toLpLin_apply]
        rw [← hx1_eq] at hcomp
        rw [hdiff0, quadForm_apply, map_zero, inner_zero_right, zero_add, hAxBu,
          hcross] at hcomp
        have hW_eq : W_val i w = quadForm P (G.toEuclideanLin (w i)) := by
          dsimp only [W_val]; rw [terminalCost_def]
        have hZi : Z_i w = M_cross.toEuclideanLin (X_traj i w) := by
          dsimp only [Z_i]; split_ifs; rfl
        have hnot : w ∉ S_xfᶜ := Set.notMem_compl_iff.mpr hw
        rw [Set.indicator_of_notMem hnot, zero_add, hZi]
        dsimp only [ζ, V_val, l_val]
        rw [hW_eq]
        linarith
      · have hnot : X_traj i w ∉ Xf := hw
        have hmem_c : w ∈ S_xfᶜ := hw
        have hZi0 : Z_i w = 0 := by
          dsimp only [Z_i]; split_ifs; rfl
        rw [Set.indicator_of_mem hmem_c, hZi0, inner_zero_left, mul_zero, add_zero]
    have hZ_indep : Z_i ⟂ᵢ[μ] (fun w ↦ w i) := by
      let y_map : (↥(Finset.range i) → DistSpace q) → StateSpace n :=
        fun f ↦ trajPrefix A B G κ d x i fun j ↦ f ⟨j.1, Finset.mem_range.mpr j.2⟩
      have hy_meas : Measurable y_map := (measurable_trajPrefix A B G hκ_d x i).comp
        (measurable_pi_iff.mpr fun j ↦ (continuous_apply _).measurable)
      let φ : (↥(Finset.range i) → DistSpace q) → DistSpace q :=
        fun f ↦ if y_map f ∈ Xf then M_cross.toEuclideanLin (y_map f) else 0
      have hφ_meas : Measurable φ :=
        (M_cross.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hy_meas).ite
          (hy_meas hXf_cl.measurableSet) measurable_const
      let ψ : (↥({i} : Finset ℕ) → DistSpace q) → DistSpace q :=
        fun g ↦ g ⟨i, Finset.mem_singleton_self i⟩
      have hψ_meas : Measurable ψ := (continuous_apply _).measurable
      have hdisj : Disjoint (Finset.range i) ({i} : Finset ℕ) :=
        Finset.disjoint_singleton_right.mpr (by simp)
      have h_eq_Z : Z_i = fun w ↦ φ fun j : ↥(Finset.range i) ↦ w j.1 := by
        ext w c
        have hpref : y_map (fun j : ↥(Finset.range i) ↦ w j.1) = X_traj i w :=
          trajPrefix_eq_closedLoopTraj A B G κ d x w i
        dsimp only [φ, Z_i]
        rw [hpref]
      rw [h_eq_Z]
      exact iIndepFun_comp_set hind
        (fun j ↦ measurable_pi_apply (X := fun _ : ℕ ↦ DistSpace q) j) hdisj hφ_meas hψ_meas
    have hZ_meas : Measurable Z_i :=
      (M_cross.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp (hX_meas i)).ite
        hS_meas measurable_const
    let C_Z : ℝ := ‖M_cross.toEuclideanLin.toContinuousLinearMap‖ * C_x
    have hZ_lp : MemLp Z_i 2 μ := by
      refine MemLp.of_bound hZ_meas.aestronglyMeasurable C_Z (hbound_ae.mono fun w hw ↦ ?_)
      dsimp only [Z_i]
      split_ifs
      · exact (M_cross.toEuclideanLin.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hw i).1 (norm_nonneg _))
      · rw [norm_zero]
        exact mul_nonneg (norm_nonneg _) hC_x_nn
    have hwi_meas : Measurable (fun w : ℕ → DistSpace q ↦ w i) :=
      measurable_pi_apply (X := fun _ : ℕ ↦ DistSpace q) i
    have hwi_lp : MemLp (fun w : ℕ → DistSpace q ↦ w i) 2 μ :=
      (memLp_map_measure_iff aestronglyMeasurable_id hwi_meas.aemeasurable).mp
        (by rw [hmarg i]; exact hlp0_map)
    have hwi_int : Integrable (fun w : ℕ → DistSpace q ↦ w i) μ :=
      (integrable_map_measure aestronglyMeasurable_id hwi_meas.aemeasurable).mp
        (by rw [hmarg i, ← hmarg 0]; exact hzm0.2.2.1)
    have hwi_zero : ∫ w, w i ∂μ = 0 := by
      rw [show (∫ w, w i ∂μ) = ∫ w, id (w i) ∂μ from rfl,
        ← integral_map hwi_meas.aemeasurable aestronglyMeasurable_id, hmarg i, ← hmarg 0]
      exact hzm0.2.2.2
    have hcross_int :=
      integral_two_mul_inner_eq_zero hZ_lp hwi_lp hwi_int hwi_zero hZ_indep
    have hζ_int : Integrable (ζ i) μ :=
      (((hV_int (i + 1)).sub (hV_int i)).add (hl_int i)).sub (hW_int i)
    have hind_int : Integrable (S_xfᶜ.indicator (ζ i)) μ := hζ_int.indicator hS_meas.compl
    have hint_eq : ∫ w, ζ i w ∂μ = ∫ w, S_xfᶜ.indicator (ζ i) w ∂μ := by
      simp_rw [hζ_eq]
      rw [integral_add hind_int hcross_int.1, hcross_int.2, add_zero]
    have hnorm_le : ‖∫ w, S_xfᶜ.indicator (ζ i) w ∂μ‖ ≤
        ∫ w, S_xfᶜ.indicator (fun _ ↦ η) w ∂μ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae hind_int.norm
        ((integrable_const η).indicator hS_meas.compl) (hζ_ae i |>.mono fun w hw ↦ ?_)
      by_cases hwc : w ∈ S_xfᶜ
      · simpa [Set.indicator_of_mem hwc, Real.norm_eq_abs] using hw
      · simp [Set.indicator_of_notMem hwc]
    rw [integral_indicator_const η hS_meas.compl, smul_eq_mul, mul_comm,
      Measure.real_def] at hnorm_le
    rw [hint_eq]
    simpa only [Real.norm_eq_abs, S_xf, Set.compl_ofPred] using hnorm_le
  obtain ⟨p, hp0, hsum_bc, htsum_bc⟩ :=
    lemma_bc_of_detectable hN hreg hcost hdet hdare hκ_pt μ hμ d hd x hx
  have hsum_le (k : ℕ) :
      |∑ i ∈ Finset.range k, ∫ w, ζ i w ∂μ| ≤ η * p := by
    calc |∑ i ∈ Finset.range k, ∫ w, ζ i w ∂μ|
        ≤ ∑ i ∈ Finset.range k, |∫ w, ζ i w ∂μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range k, η * (μ {w | X_traj i w ∉ Xf}).toReal :=
          Finset.sum_le_sum fun i _ ↦ hζ_int_bound i
      _ = η * ∑ i ∈ Finset.range k, (μ {w | X_traj i w ∉ Xf}).toReal := by rw [← Finset.mul_sum]
      _ ≤ η * p := mul_le_mul_of_nonneg_left
          ((hsum_bc.sum_le_tsum (Finset.range k) fun _ _ ↦ ENNReal.toReal_nonneg).trans htsum_bc)
          hη_nn
  have hbound_diff (k : ℕ) (hk : 1 ≤ k) :
      |avgClosedLoopCost A B G Q R κ k x d μ - (Gᵀ * P * G * Sigma_true).trace| ≤
        (k : ℝ)⁻¹ * (terminalCost P x + B_P + η * p) := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have havg_eq : avgClosedLoopCost A B G Q R κ k x d μ =
        (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, ∫ w, l_val i w ∂μ := by
      rw [avgClosedLoopCost_def, integral_const_mul,
        MeasureTheory.integral_finsetSum _ fun i _ ↦ hl_int i]
    have hl_eq (i : ℕ) :
        ∫ w, l_val i w ∂μ =
          (∫ w, V_val i w ∂μ - ∫ w, V_val (i + 1) w ∂μ) +
            ∫ w, ζ i w ∂μ + (Gᵀ * P * G * Sigma_true).trace := by
      have hζ_int : Integrable (ζ i) μ :=
        (((hV_int (i + 1)).sub (hV_int i)).add (hl_int i)).sub (hW_int i)
      have hsub_int : Integrable (fun w ↦ V_val i w - V_val (i + 1) w) μ :=
        (hV_int i).sub (hV_int (i + 1))
      have h1 : ∫ w, ((V_val i w - V_val (i + 1) w + ζ i w) + W_val i w) ∂μ =
          ∫ w, (V_val i w - V_val (i + 1) w + ζ i w) ∂μ + ∫ w, W_val i w ∂μ := by
        simpa only [Pi.add_apply] using integral_add (hsub_int.add hζ_int) (hW_int i)
      have h2 : ∫ w, (V_val i w - V_val (i + 1) w + ζ i w) ∂μ =
          ∫ w, (V_val i w - V_val (i + 1) w) ∂μ + ∫ w, ζ i w ∂μ := by
        simpa only [Pi.add_apply] using integral_add hsub_int hζ_int
      have h3 := integral_sub (hV_int i) (hV_int (i + 1))
      have hpt : (fun w ↦ l_val i w) =
          fun w ↦ (V_val i w - V_val (i + 1) w + ζ i w) + W_val i w :=
        funext fun w ↦ by dsimp only [ζ]; ring
      rw [hpt, h1, h2, h3, hW_int_eq i]
    have htele : ∑ i ∈ Finset.range k, (∫ w, V_val i w ∂μ - ∫ w, V_val (i + 1) w ∂μ) =
        terminalCost P x - ∫ w, V_val k w ∂μ := by
      rw [Finset.sum_range_sub' (fun i ↦ ∫ w, V_val i w ∂μ) k]
      have h0 : ∫ w, V_val 0 w ∂μ = terminalCost P x := by
        simp [V_val, X_traj, closedLoopTraj_zero, integral_const, probReal_univ]
      rw [h0]
    have hsum_id : ∑ i ∈ Finset.range k, ∫ w, l_val i w ∂μ =
        (terminalCost P x - ∫ w, V_val k w ∂μ) + (∑ i ∈ Finset.range k, ∫ w, ζ i w ∂μ) +
          (k : ℝ) * (Gᵀ * P * G * Sigma_true).trace := by
      simp_rw [hl_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        htele]
    have hVk_bd : |∫ w, V_val k w ∂μ| ≤ B_P := by
      refine (abs_integral_le_integral_abs).trans ?_
      have hmono := integral_mono_ae (hV_int k).abs (integrable_const B_P)
        (hbound_ae.mono fun w hw ↦ by
          have hq := hquad_le n P (X_traj k w)
          have hmul : normP * ‖X_traj k w‖ ^ 2 ≤ B_P :=
            mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (X_traj k w)])
              (hw k).1) (norm_nonneg _)
          dsimp only [V_val]
          rw [terminalCost_def]
          exact hq.trans hmul)
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hmono
    have hV0_nn : 0 ≤ terminalCost P x := by
      rw [terminalCost_apply]
      simpa only [quadForm_apply] using quadForm_nonneg_of_posSemidef hP.posSemidef x
    have hdiff_eq : avgClosedLoopCost A B G Q R κ k x d μ - (Gᵀ * P * G * Sigma_true).trace =
        (k : ℝ)⁻¹ * ((terminalCost P x - ∫ w, V_val k w ∂μ) +
          ∑ i ∈ Finset.range k, ∫ w, ζ i w ∂μ) := by
      rw [havg_eq, hsum_id, mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]
      ring
    rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hk_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hk_pos.le)
    have htri1 : |(terminalCost P x - ∫ w, V_val k w ∂μ) + ∑ i ∈ Finset.range k, ∫ w, ζ i w ∂μ| ≤
        |terminalCost P x - ∫ w, V_val k w ∂μ| + |∑ i ∈ Finset.range k, ∫ w, ζ i w ∂μ| :=
      abs_add_le _ _
    have htri2 : |terminalCost P x - ∫ w, V_val k w ∂μ| ≤
        terminalCost P x + |∫ w, V_val k w ∂μ| := by
      simpa only [abs_of_nonneg hV0_nn] using abs_sub (terminalCost P x) (∫ w, V_val k w ∂μ)
    linarith [hsum_le k]
  refine ⟨hl_int, ?_⟩
  let C_tot : ℝ := terminalCost P x + B_P + η * p
  let g : ℕ → ℝ := fun k ↦ (Gᵀ * P * G * Sigma_true).trace - (k : ℝ)⁻¹ * C_tot
  let h : ℕ → ℝ := fun k ↦ (Gᵀ * P * G * Sigma_true).trace + (k : ℝ)⁻¹ * C_tot
  have htend0 : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * C_tot) Filter.atTop (nhds 0) := by
    have ht := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C_tot
    simpa only [Function.comp_def, zero_mul] using ht
  have hg : Filter.Tendsto g Filter.atTop (nhds (Gᵀ * P * G * Sigma_true).trace) := by
    simpa only [g, sub_zero] using tendsto_const_nhds.sub htend0
  have hh : Filter.Tendsto h Filter.atTop (nhds (Gᵀ * P * G * Sigma_true).trace) := by
    simpa only [h, add_zero] using tendsto_const_nhds.add htend0
  have hge : ∀ᶠ k in Filter.atTop, g k ≤ avgClosedLoopCost A B G Q R κ k x d μ :=
    Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ by
      have hb := (abs_le.mp (hbound_diff k hk)).1
      dsimp only [g]; linarith⟩
  have hle : ∀ᶠ k in Filter.atTop, avgClosedLoopCost A B G Q R κ k x d μ ≤ h k :=
    Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ by
      have hb := (abs_le.mp (hbound_diff k hk)).2
      dsimp only [h]; linarith⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh hge hle

/-- **Theorem 3.5 (`\label{thm:performance_opt}`, `paper.tex:494-500`)**: under Assumptions
2.1(ii), 2.2, 3.2, and 3.3, for every $x \in \mathcal{X}$, $d \in \mathcal{D}$, and
$\mathbb{P} \in \mathcal{Q}$, the long-term average closed-loop cost converges to
$\mathrm{tr}(G' P G \Sigma)$ with $\Sigma = \mathbb{E}_{\mathbb{P}}[w(i) w(i)']$. -/
theorem theorem_performance_opt {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (htrack : PosDefStageCost A B G Q Z Xf W N)
    (hdare : DARETerminalCost A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsDRMPCControlLaw A B G Q R P Z Xf W N κ) :
    ∀ x ∈ feasibleSet A B G Z Xf W N, ∀ d ∈ compatibleAmbiguityParams W,
      ∀ μ ∈ iidSmallBallMeasures W,
        (∀ k : ℕ, Integrable (fun w ↦ stageCost Q R (closedLoopTraj A B G κ d k x w)
          (κ d (closedLoopTraj A B G κ d k x w))) μ) ∧
        Filter.Tendsto (fun k : ℕ ↦ avgClosedLoopCost A B G Q R κ k x d μ)
          Filter.atTop
          (nhds ((Gᵀ * P * G * secondMomentMatrix (μ.map fun w ↦ w 0)).trace)) :=
  theorem_performance_opt_of_detectable hN hreg hcost
    (posDefStageCost_imp_detectableStageCost htrack) hdare hκ

/-- **Remark 3.1 extension of Corollary 3.6 (`\label{cor:equal}`, `\label{rem:detectable}`,
`paper.tex:504-510, 516-518`)**: under `DetectableStageCost` and `DARETerminalCost`, DRMPC
with $d = (\varepsilon, \widehat{\Sigma}) \in \mathcal{D}$, SMPC with $(0, \widehat{\Sigma}) \in
\mathcal{D}$, and RMPC with $(0, 0) \in \mathcal{D}$ share the identical long-term average cost
limit $\mathrm{tr}(G' P G \Sigma)$ for all $x \in \mathcal{X}$ and $\mathbb{P} \in \mathcal{Q}$. -/
theorem corollary_equal_of_detectable {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hdet : DetectableStageCost A B G Q Z Xf W N)
    (hdare : DARETerminalCost A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsDRMPCControlLaw A B G Q R P Z Xf W N κ) :
    ∀ x ∈ feasibleSet A B G Z Xf W N, ∀ d ∈ compatibleAmbiguityParams W,
      ∀ μ ∈ iidSmallBallMeasures W,
        let L := (Gᵀ * P * G * secondMomentMatrix (μ.map fun w ↦ w 0)).trace
        ((0 : ℝ), d.2) ∈ compatibleAmbiguityParams W ∧
        ((0 : ℝ), (0 : Matrix (Fin q) (Fin q) ℝ)) ∈ compatibleAmbiguityParams W ∧
        Filter.Tendsto (fun k : ℕ ↦ avgClosedLoopCost A B G Q R κ k x d μ) Filter.atTop (nhds L) ∧
        Filter.Tendsto (fun k : ℕ ↦ avgClosedLoopCost A B G Q R κ k x (0, d.2) μ)
          Filter.atTop (nhds L) ∧
        Filter.Tendsto (fun k : ℕ ↦ avgClosedLoopCost A B G Q R κ k x (0, 0) μ)
          Filter.atTop (nhds L) ∧
        Filter.limUnder Filter.atTop (fun k : ℕ ↦ avgClosedLoopCost A B G Q R κ k x d μ) =
          Filter.limUnder Filter.atTop (fun k : ℕ ↦ avgClosedLoopCost A B G Q R κ k x (0, d.2) μ) ∧
        Filter.limUnder Filter.atTop (fun k : ℕ ↦ avgClosedLoopCost A B G Q R κ k x (0, d.2) μ) =
          Filter.limUnder Filter.atTop
            (fun k : ℕ ↦ avgClosedLoopCost A B G Q R κ k x (0, 0) μ) := by
  intro x hx d hd μ hμ L
  have h0W : (0 : DistSpace q) ∈ W := (dynamicsRegularities_iff).mp hreg |>.2.2.2.2.2.2.2.1
  have hsmpc : ((0 : ℝ), d.2) ∈ compatibleAmbiguityParams W :=
    zero_radius_mem_compatibleAmbiguityParams hd
  have hrmpc : ((0 : ℝ), (0 : Matrix (Fin q) (Fin q) ℝ)) ∈ compatibleAmbiguityParams W :=
    zero_mem_compatibleAmbiguityParams h0W
  have ht_dr := (theorem_performance_opt_of_detectable hN hreg hcost hdet hdare hκ x hx d hd μ hμ).2
  have ht_sm := (theorem_performance_opt_of_detectable hN hreg hcost hdet hdare hκ
    x hx (0, d.2) hsmpc μ hμ).2
  have ht_rm := (theorem_performance_opt_of_detectable hN hreg hcost hdet hdare hκ
    x hx (0, 0) hrmpc μ hμ).2
  refine ⟨hsmpc, hrmpc, ht_dr, ht_sm, ht_rm, ?_, ?_⟩
  · rw [ht_dr.limUnder_eq, ht_sm.limUnder_eq]
  · rw [ht_sm.limUnder_eq, ht_rm.limUnder_eq]

/-- **Corollary 3.6 (`\label{cor:equal}`, `paper.tex:504-510`)**: under Assumptions 2.1(ii), 2.2,
3.2, and 3.3, the long-term average costs of DRMPC ($(\varepsilon, \widehat{\Sigma}) \in
\mathcal{D}$), SMPC ($(0, \widehat{\Sigma})$), and RMPC ($(0, 0)$) coincide. -/
theorem corollary_equal {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (htrack : PosDefStageCost A B G Q Z Xf W N)
    (hdare : DARETerminalCost A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsDRMPCControlLaw A B G Q R P Z Xf W N κ) :
    ∀ x ∈ feasibleSet A B G Z Xf W N, ∀ d ∈ compatibleAmbiguityParams W,
      ∀ μ ∈ iidSmallBallMeasures W,
        let L := (Gᵀ * P * G * secondMomentMatrix (μ.map fun w ↦ w 0)).trace
        ((0 : ℝ), d.2) ∈ compatibleAmbiguityParams W ∧
        ((0 : ℝ), (0 : Matrix (Fin q) (Fin q) ℝ)) ∈ compatibleAmbiguityParams W ∧
        Filter.Tendsto (fun k : ℕ ↦ avgClosedLoopCost A B G Q R κ k x d μ) Filter.atTop (nhds L) ∧
        Filter.Tendsto (fun k : ℕ ↦ avgClosedLoopCost A B G Q R κ k x (0, d.2) μ)
          Filter.atTop (nhds L) ∧
        Filter.Tendsto (fun k : ℕ ↦ avgClosedLoopCost A B G Q R κ k x (0, 0) μ)
          Filter.atTop (nhds L) ∧
        Filter.limUnder Filter.atTop (fun k : ℕ ↦ avgClosedLoopCost A B G Q R κ k x d μ) =
          Filter.limUnder Filter.atTop (fun k : ℕ ↦ avgClosedLoopCost A B G Q R κ k x (0, d.2) μ) ∧
        Filter.limUnder Filter.atTop (fun k : ℕ ↦ avgClosedLoopCost A B G Q R κ k x (0, d.2) μ) =
          Filter.limUnder Filter.atTop (fun k : ℕ ↦ avgClosedLoopCost A B G Q R κ k x (0, 0) μ) :=
  corollary_equal_of_detectable hN hreg hcost
    (posDefStageCost_imp_detectableStageCost htrack) hdare hκ

end ExactLongTermPerformance

/-! ### 4. Joint Two-State DARE and $\mathcal{Q}$ Non-Vacuity Instantiation -/

section BenchmarkInstantiation

/-- End-to-end instantiation of `theorem_iss`, `lemma_bc`, `ae_eventually_mem_terminalSet`,
`theorem_performance_opt`, and `corollary_equal` on the nontrivial $2 \times 2$ DARE and
$\mathcal{Q}$ benchmark `dare_twoState_benchmark` for every horizon $N \ge 1$. -/
theorem dare_twoState_exact_longTerm_guarantees {N : ℕ} (hN : 1 ≤ N) :
    let x₀ : StateSpace 2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
    ∃ κ : AmbiguityParam 2 → StateSpace 2 → InputSpace 2,
      IsDRMPCControlLaw benchA benchB benchG benchQ benchR benchP benchZ benchXf benchW N κ ∧
      (∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ : ℝ → ℝ, IsClassK γ ∧
        ∀ k : ℕ, ∀ x ∈ feasibleSet benchA benchB benchG benchZ benchXf benchW N,
          ∀ w : ℕ → DistSpace 2, (∀ i : ℕ, w i ∈ benchW) →
            ‖closedLoopTraj benchA benchB benchG κ benchD k x w‖ ≤
              lam ^ k * c * ‖x‖ + γ (seqInfNorm w)) ∧
      (∃ p : ℝ, 0 ≤ p ∧
        Summable (fun k : ℕ ↦ (benchIIDMeasure {w |
          closedLoopTraj benchA benchB benchG κ benchD k x₀ w ∉ benchXf}).toReal) ∧
        (∑' k : ℕ, (benchIIDMeasure {w |
          closedLoopTraj benchA benchB benchG κ benchD k x₀ w ∉ benchXf}).toReal) ≤ p) ∧
      (∀ᵐ w ∂benchIIDMeasure, ∀ᶠ k in Filter.atTop,
        closedLoopTraj benchA benchB benchG κ benchD k x₀ w ∈ benchXf) ∧
      Filter.Tendsto (fun k : ℕ ↦ avgClosedLoopCost benchA benchB benchG benchQ benchR
          κ k x₀ benchD benchIIDMeasure)
        Filter.atTop
        (nhds ((benchGᵀ * benchP * benchG * secondMomentMatrix benchStepDist).trace)) ∧
      Filter.limUnder Filter.atTop (fun k : ℕ ↦ avgClosedLoopCost benchA benchB benchG benchQ
          benchR κ k x₀ benchD benchIIDMeasure) =
        Filter.limUnder Filter.atTop (fun k : ℕ ↦ avgClosedLoopCost benchA benchB benchG benchQ
          benchR κ k x₀ (0, benchD.2) benchIIDMeasure) ∧
      Filter.limUnder Filter.atTop (fun k : ℕ ↦ avgClosedLoopCost benchA benchB benchG benchQ
          benchR κ k x₀ (0, benchD.2) benchIIDMeasure) =
        Filter.limUnder Filter.atTop (fun k : ℕ ↦ avgClosedLoopCost benchA benchB benchG benchQ
          benchR κ k x₀ (0, 0) benchIIDMeasure) := by
  dsimp only
  let x₀ : StateSpace 2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
  obtain ⟨hdyn, hcost, hdare, _, _, htrack, ⟨_, _, hx₀_feas⟩, ⟨_, _, hD_compat⟩,
    ⟨hiid_Q, _, _⟩⟩ := dare_twoState_benchmark hN
  obtain ⟨κ, hκ⟩ := exists_isDRMPCControlLaw (N := N) (A := benchA) (B := benchB)
    (G := benchG) (Q := benchQ) (R := benchR) (P := benchP) hdyn hcost
  have hκ_pt := ((isDRMPCControlLaw_iff).mp hκ).1
  have hiss := theorem_iss hN hdyn hcost htrack hdare hκ_pt benchD hD_compat
  have hbc := lemma_bc hN hdyn hcost htrack hdare hκ_pt benchIIDMeasure hiid_Q benchD hD_compat
    x₀ hx₀_feas
  have hae := ae_eventually_mem_terminalSet hN hdyn hcost htrack hdare hκ_pt
    benchIIDMeasure hiid_Q benchD hD_compat x₀ hx₀_feas
  have heq := corollary_equal hN hdyn hcost htrack hdare hκ x₀ hx₀_feas benchD hD_compat
    benchIIDMeasure hiid_Q
  have hmap0 : benchIIDMeasure.map (fun w ↦ w 0) = benchStepDist := by
    have hstep_prob : IsProbabilityMeasure benchStepDist := by
      refine ⟨?_⟩
      rw [benchStepDist_def]
      simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
        Pi.one_apply, mul_one]
      have h4 : (4 : ℝ≥0∞) * (1 / 8 : ℝ≥0∞) = 1 / 2 := by
        rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)]
        simp; norm_num
      calc (1 / 2 : ℝ≥0∞) + 1 / 8 + 1 / 8 + 1 / 8 + 1 / 8
          = (1 / 2 : ℝ≥0∞) + 4 * (1 / 8 : ℝ≥0∞) := by ring
        _ = (1 / 2 : ℝ≥0∞) + 1 / 2 := by rw [h4]
        _ = 1 := ENNReal.add_halves 1
    rw [benchIIDMeasure_def]
    exact @Measure.infinitePi_map_eval _ _ _ (fun _ ↦ benchStepDist) (fun _ ↦ hstep_prob) 0
  have heq_dr := heq.2.2.1
  rw [hmap0] at heq_dr
  exact ⟨κ, hκ, hiss, hbc, hae, heq_dr, heq.2.2.2.2.2.1, heq.2.2.2.2.2.2⟩

end BenchmarkInstantiation

end Papers.arxiv_2309_12758
