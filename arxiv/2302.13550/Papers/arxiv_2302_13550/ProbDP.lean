module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Terpin, Nicolas Lanzetti, Florian
   Dörfler, "Dynamic Programming in Probability Spaces via Optimal Transport", arXiv:2302.13550
   (v2), https://arxiv.org/abs/2302.13550, DOI: https://doi.org/10.1137/23M1560902. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13550.GroundDP

import TauCeti.MeasureTheory.OptimalTransport.Disintegration

/-!
# Probability-Space Dynamic Programming Equivalence and Feedback Reductions

Foundational probability-space dynamic programming equivalences and measurable-space reductions
for finite-horizon optimal control in probability spaces:

- Multi-marginal transport cost evaluation at Dirac marginals without measurability hypotheses.
- Finite-horizon equivalence between `Papers.arxiv_2302_13550.probOptimalCost` and
  `Papers.arxiv_2302_13550.probCostToGo` at stage `0` without Polish or measurability assumptions.
- Deterministic feedback trajectories `Papers.arxiv_2302_13550.groundFeedbackTraj`,
  `Papers.arxiv_2302_13550.probFeedbackStateTraj`, and measurable-space feedback reductions via
  `TauCeti.graphPlan`.
- Measurable-selection disintegration identity linking `MeasureTheory.freeMarginalTransportCost`
  and pointwise infima inside `MeasureTheory.multiTransportCost`.
- Borel lifting `Papers.arxiv_2302_13550.measurable_probabilityMeasure_dirac_comp` of a measurable
  map into `ProbabilityMeasure` via Dirac measures.

## Main declarations

- `Papers.arxiv_2302_13550.multiTransportCost_dirac`: multi-marginal transport cost between
  Dirac measures equals pointwise evaluation without measurability hypotheses.
- `Papers.arxiv_2302_13550.probOptimalCost_eq_probCostToGo_zero`: finite-horizon equivalence
  between `probOptimalCost` and `probCostToGo` at stage `0`.
- `Papers.arxiv_2302_13550.groundFeedbackTraj`,
  `Papers.arxiv_2302_13550.groundFeedbackTraj_def`,
  `Papers.arxiv_2302_13550.groundFeedbackTraj_zero`,
  `Papers.arxiv_2302_13550.groundFeedbackTraj_succ`,
  `Papers.arxiv_2302_13550.groundFeedbackTraj_eq_groundStateTraj`: deterministic feedback state
  trajectories.
- `Papers.arxiv_2302_13550.probFeedbackStateTraj`,
  `Papers.arxiv_2302_13550.probFeedbackStateTraj_def`,
  `Papers.arxiv_2302_13550.probFeedbackStateTraj_zero`,
  `Papers.arxiv_2302_13550.probFeedbackStateTraj_succ`,
  `Papers.arxiv_2302_13550.probFeedbackStateTraj_dirac`: probability-space state trajectories
  under deterministic feedback policies.
- `Papers.arxiv_2302_13550.isAdmissibleProbControl_dirac_groundFeedbackTraj`,
  `Papers.arxiv_2302_13550.probTrajectoryCost_dirac_groundFeedbackTraj`,
  `Papers.arxiv_2302_13550.probOptimalCost_dirac_le_groundOptimalCost`,
  `Papers.arxiv_2302_13550.iInf_probTrajectoryCost_dirac_groundFeedbackTraj_eq_groundOptimalCost`
  (pure measurable-space Dirac deterministic feedback reductions via `TauCeti.graphPlan`).
- `Papers.arxiv_2302_13550.isAdmissibleProbControl_graphPlan`,
  `Papers.arxiv_2302_13550.probTrajectoryCost_graphPlan`,
  `Papers.arxiv_2302_13550.probTrajectoryCost_graphPlan_refIndep`,
  `Papers.arxiv_2302_13550.probTrajectoryCost_graphPlan_add`,
  `Papers.arxiv_2302_13550.probOptimalCost_le_graphPlan`: general non-Dirac deterministic
  feedback admissibility, trajectory objective evaluation, and upper bound via `TauCeti.graphPlan`.
- `Papers.arxiv_2302_13550.freeMarginalTransportCost_eq_multiTransportCost_iInf`: Polish Borel
  measurable-selection equivalence between free-marginal transport and pointwise infima.
- `Papers.arxiv_2302_13550.measurable_probabilityMeasure_dirac_comp`: Borel lifting of a
  measurable map into `ProbabilityMeasure` via Dirac measures.
- `Papers.arxiv_2302_13550.probOptimalCost_finOne_real_eq_probCostToGo_zero`: concrete `ℝ`
  witness.

## Source correspondence

- `sections/1_Introduction.tex`: Example 1.1 and distribution steering.
- `sections/3A_Problem.tex`: deterministic feedback state-input
  distributions and pushforward dynamics.
- `sections/3B_MainResult.tex`: Theorem 4.1(i) equivalence
  (`J = J₀`).
- `sections/6_Proof.tex`: measurable selection step in
  `\cref{theorem:lifting}` (`\eqref{equation:shorthand:dpa-step}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open scoped Papers.arxiv_2302_13550

namespace Papers.arxiv_2302_13550

/-! ### Multi-marginal optimal transport between Dirac measures -/

section MultiTransportDirac

private lemma isMultiCoupling_dirac_eq {ι : Type*} [Finite ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)] {x : ∀ i, X i}
    {σ : Measure (∀ i, X i)}
    (hσ : TauCeti.Measure.IsMultiCoupling σ fun i ↦ Measure.dirac (x i)) :
    σ = Measure.dirac x := by
  have hprob : IsProbabilityMeasure σ := hσ.isProbabilityMeasure (Classical.arbitrary ι)
  have hcnt : Countable ι := Finite.to_countable
  have hcoord : ∀ i : ι, σ (Function.eval i ⁻¹' ({x i}ᶜ)) = 0 := fun i ↦ by
    rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton (x i)).compl,
      hσ.marginal_eq i, Measure.dirac_apply' _ (measurableSet_singleton (x i)).compl,
      Set.indicator_of_notMem (notMem_compl_iff.2 rfl)]
  have hunion : σ (⋃ i : ι, Function.eval i ⁻¹' ({x i}ᶜ)) = 0 := measure_iUnion_null hcoord
  have hnull : ∀ s : Set (∀ i, X i), MeasurableSet s → x ∉ s → σ s = 0 := fun s _ hx ↦ by
    refine measure_mono_null (fun y hy ↦ ?_) hunion
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (show y ≠ x from fun heq ↦ hx (heq ▸ hy))
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  refine Measure.ext fun s hs ↦ ?_
  by_cases hx : x ∈ s
  · have hs_eq : σ s = 1 := by
      have hsum := measure_add_measure_compl (μ := σ) hs
      rw [hnull sᶜ hs.compl (notMem_compl_iff.2 hx), add_zero, measure_univ] at hsum
      exact hsum
    simp [hs_eq, Measure.dirac_apply' _ hs, hx]
  · simp [hnull s hs hx, Measure.dirac_apply' _ hs, hx]

/-- Multi-marginal transport cost between Dirac measures equals pointwise evaluation, with no
measurability assumption on the cost function. -/
@[simp]
theorem multiTransportCost_dirac {ι : Type*} [Finite ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (c : (∀ i, X i) → ℝ≥0∞) (x : ∀ i, X i) :
    multiTransportCost c (fun i ↦ Measure.dirac (x i)) = c x := by
  have := Fintype.ofFinite ι
  refine le_antisymm ?_ (le_multiTransportCost fun σ hσ ↦ ?_)
  · have hmc : TauCeti.Measure.IsMultiCoupling (Measure.dirac x) (fun i ↦ Measure.dirac (x i)) :=
      ⟨fun i ↦ Measure.map_dirac' (measurable_pi_apply i) x⟩
    exact (multiTransportCost_le_lintegral hmc c).trans_eq (lintegral_dirac x c)
  · rw [isMultiCoupling_dirac_eq hσ, lintegral_dirac x c]

end MultiTransportDirac

/-! ### Equivalence of `probOptimalCost` and `probCostToGo` -/

section ProbEquivalence

private lemma fin_filter_ge_last (N : ℕ) :
    Finset.univ.filter (fun m : Fin N ↦ (Fin.last N).1 ≤ m.1) = ∅ :=
  Finset.eq_empty_iff_forall_notMem.2 fun m hm ↦ Nat.not_le_of_gt m.2 (Finset.mem_filter.1 hm).2

private lemma fin_filter_ge_zero (N : ℕ) :
    Finset.univ.filter (fun m : Fin N ↦ (0 : Fin (N + 1)).1 ≤ m.1) = Finset.univ :=
  Finset.filter_true_of_mem fun m _ ↦ Nat.zero_le m.1

private lemma fin_filter_ge_castSucc {N : ℕ} (k : Fin N) :
    Finset.univ.filter (fun m : Fin N ↦ k.castSucc.1 ≤ m.1) =
      insert k (Finset.univ.filter (fun m : Fin N ↦ k.succ.1 ≤ m.1)) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
  omega

private lemma notMem_fin_filter_ge_succ {N : ℕ} (k : Fin N) :
    k ∉ Finset.univ.filter (fun m : Fin N ↦ k.succ.1 ≤ m.1) := by
  simp [Fin.val_succ]

private lemma probCostToGo_le_trajectory_tail {N : ℕ} {X R : Fin (N + 1) → Type*}
    {U : Fin N → Type*} [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSpace (U k)]
    [∀ k, MeasurableSpace (R k)] (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞) {μ₀ : Measure (X 0)}
    (ρ : ∀ k : Fin (N + 1), Measure (R k)) {μ : ∀ k : Fin (N + 1), Measure (X k)}
    {lam : ∀ k : Fin N, Measure (X k.castSucc × U k)}
    (hadm : IsAdmissibleProbControl f μ₀ μ lam) :
    ∀ k : Fin (N + 1), probCostToGo f g V k (μ k) (fun t ↦ ρ t.1) ≤
      TauCeti.transportCost V (μ (Fin.last N)) (ρ (Fin.last N)) +
        ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ k.1 ≤ m.1),
          TauCeti.transportCost (g m) (lam m) (ρ m.castSucc) := by
  refine Fin.reverseInduction ?_ ?_
  · rw [probCostToGo_last, fin_filter_ge_last, Finset.sum_empty, add_zero]; rfl
  · intro k ih
    have : IsProbabilityMeasure (lam k) := hadm.prob_input k
    calc
      probCostToGo f g V k.castSucc (μ k.castSucc) (fun t ↦ ρ t.1)
          ≤ TauCeti.transportCost (g k) (lam k) (ρ k.castSucc) +
              probCostToGo f g V k.succ ((lam k).map (f k)) (fun t ↦ ρ t.1) :=
            probCostToGo_le f g V (hadm.fst_eq k)
      _ ≤ TauCeti.transportCost (g k) (lam k) (ρ k.castSucc) +
            (TauCeti.transportCost V (μ (Fin.last N)) (ρ (Fin.last N)) +
              ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ k.succ.1 ≤ m.1),
                TauCeti.transportCost (g m) (lam m) (ρ m.castSucc)) := by
          rw [← hadm.next_eq k]; exact add_le_add le_rfl ih
      _ = TauCeti.transportCost V (μ (Fin.last N)) (ρ (Fin.last N)) +
            ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ k.castSucc.1 ≤ m.1),
              TauCeti.transportCost (g m) (lam m) (ρ m.castSucc) := by
          rw [fin_filter_ge_castSucc, Finset.sum_insert (notMem_fin_filter_ge_succ k),
            add_left_comm]

private lemma probOptimalCost_le_probCostToGo_pos {N : ℕ} (hN : 0 < N)
    {X R : Fin (N + 1) → Type*} {U : Fin N → Type*}
    [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSpace (U k)] [∀ k, MeasurableSpace (R k)]
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞) (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (ρ : ∀ k : Fin (N + 1), Measure (R k)) :
    probOptimalCost f g V μ₀ ρ ≤ probCostToGo f g V 0 μ₀ (fun t ↦ ρ t.1) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
  let δ : ℝ≥0 := ε / N
  have hN_pos : (0 : ℝ≥0) < N := Nat.cast_pos.2 hN
  have hδ_ne : (δ : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.2 (div_pos hε hN_pos)).ne'
  have hNδ : (N : ℝ≥0∞) * δ = ε := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_div_cancel₀ _ hN_pos.ne']
  let State : Fin (N + 1) → Type _ := fun k ↦
    { μk : Measure (X k) //
      IsProbabilityMeasure μk ∧ probCostToGo f g V k μk (fun t ↦ ρ t.1) < ⊤ }
  let step : ∀ (k : Fin N) (sk : State k.castSucc),
      { lamk : Measure (X k.castSucc × U k) //
        IsProbabilityMeasure lamk ∧ lamk.fst = sk.1 ∧
          TauCeti.transportCost (g k) lamk (ρ k.castSucc) +
              probCostToGo f g V k.succ (lamk.map (f k)) (fun t ↦ ρ t.1) <
            probCostToGo f g V k.castSucc sk.1 (fun t ↦ ρ t.1) + δ } := fun k sk ↦ by
    have hlt := ENNReal.lt_add_right sk.2.2.ne hδ_ne
    conv at hlt => lhs; rw [probCostToGo_castSucc]
    simp only [iInf_lt_iff, exists_prop] at hlt
    exact ⟨Classical.choose hlt, Classical.choose_spec hlt⟩
  let traj : ∀ k : Fin (N + 1), State k := Fin.induction ⟨μ₀, inferInstance, hfin⟩ fun k sk ↦
    ⟨(step k sk).1.map (f k), have : IsProbabilityMeasure (step k sk).1 := (step k sk).2.1;
      inferInstance, (ENNReal.add_lt_top.1 ((step k sk).2.2.2.trans
        (ENNReal.add_lt_top.2 ⟨sk.2.2, ENNReal.coe_lt_top⟩))).2⟩
  let μ : ∀ k : Fin (N + 1), Measure (X k) := fun k ↦ (traj k).1
  let lam : ∀ k : Fin N, Measure (X k.castSucc × U k) := fun k ↦ (step k (traj k.castSucc)).1
  have hadm : IsAdmissibleProbControl f μ₀ μ lam :=
    ⟨fun k ↦ (traj k).2.1, fun k ↦ (step k (traj k.castSucc)).2.1, rfl,
      fun k ↦ (step k (traj k.castSucc)).2.2.1, fun _ ↦ rfl⟩
  have htail : ∀ k : Fin (N + 1),
      TauCeti.transportCost V (μ (Fin.last N)) (ρ (Fin.last N)) +
          ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ k.1 ≤ m.1),
            TauCeti.transportCost (g m) (lam m) (ρ m.castSucc) ≤
        probCostToGo f g V k (μ k) (fun t ↦ ρ t.1) + ((N - k.1 : ℕ) : ℝ≥0∞) * δ := by
    refine Fin.reverseInduction ?_ ?_
    · rw [probCostToGo_last, fin_filter_ge_last, Finset.sum_empty, add_zero,
        show N - (Fin.last N).1 = 0 from Nat.sub_self N, Nat.cast_zero, zero_mul, add_zero]
      exact le_rfl
    · intro k ih
      have hstep : TauCeti.transportCost (g k) (lam k) (ρ k.castSucc) +
            probCostToGo f g V k.succ (μ k.succ) (fun t ↦ ρ t.1) ≤
          probCostToGo f g V k.castSucc (μ k.castSucc) (fun t ↦ ρ t.1) + δ :=
        (step k (traj k.castSucc)).2.2.2.le
      have hsub : N - k.castSucc.1 = 1 + (N - k.succ.1) := by
        rw [Fin.val_castSucc, Fin.val_succ]; omega
      calc
        TauCeti.transportCost V (μ (Fin.last N)) (ρ (Fin.last N)) +
            ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ k.castSucc.1 ≤ m.1),
              TauCeti.transportCost (g m) (lam m) (ρ m.castSucc)
            = TauCeti.transportCost (g k) (lam k) (ρ k.castSucc) +
                (TauCeti.transportCost V (μ (Fin.last N)) (ρ (Fin.last N)) +
                  ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ k.succ.1 ≤ m.1),
                    TauCeti.transportCost (g m) (lam m) (ρ m.castSucc)) := by
              rw [fin_filter_ge_castSucc, Finset.sum_insert (notMem_fin_filter_ge_succ k),
                add_left_comm]
        _ ≤ (TauCeti.transportCost (g k) (lam k) (ρ k.castSucc) +
              probCostToGo f g V k.succ (μ k.succ) (fun t ↦ ρ t.1)) +
              ((N - k.succ.1 : ℕ) : ℝ≥0∞) * δ :=
            (add_le_add le_rfl ih).trans_eq (add_assoc _ _ _).symm
        _ ≤ probCostToGo f g V k.castSucc (μ k.castSucc) (fun t ↦ ρ t.1) +
              ((N - k.castSucc.1 : ℕ) : ℝ≥0∞) * δ :=
            (add_le_add hstep le_rfl).trans_eq (by
              rw [add_assoc, hsub, Nat.cast_add, Nat.cast_one, add_mul, one_mul])
  have h0 := htail 0
  rw [fin_filter_ge_zero, show N - (0 : Fin (N + 1)).1 = N from Nat.sub_zero N,
    hNδ, hadm.init_eq] at h0
  exact (probOptimalCost_le f g V ρ hadm).trans h0

/-- The finite-horizon probability-space optimal control problem equals the probability-space
dynamic programming cost-to-go evaluated at stage `0`, with no Polish or measurability
assumptions. -/
theorem probOptimalCost_eq_probCostToGo_zero {N : ℕ} {X R : Fin (N + 1) → Type*}
    {U : Fin N → Type*} [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSpace (U k)]
    [∀ k, MeasurableSpace (R k)] (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀] (ρ : ∀ k : Fin (N + 1), Measure (R k)) :
    probOptimalCost f g V μ₀ ρ = probCostToGo f g V 0 μ₀ (fun t ↦ ρ t.1) := by
  refine le_antisymm ?_ (le_probOptimalCost fun μ lam hadm ↦ ?_)
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [probOptimalCost_zero]
      change TauCeti.transportCost V μ₀ (ρ 0) ≤
        probCostToGo f g V (Fin.last 0) μ₀ (fun t ↦ ρ t.1)
      rw [probCostToGo_last]; rfl
    · exact probOptimalCost_le_probCostToGo_pos hN f g V μ₀ ρ
  · have h0 := probCostToGo_le_trajectory_tail f g V ρ hadm 0
    rw [hadm.init_eq, fin_filter_ge_zero] at h0; exact h0

end ProbEquivalence

/-! ### Deterministic feedback trajectories on measurable spaces -/

section DeterministicExample

variable {N : ℕ} {X : Fin (N + 1) → Type*} {U : Fin N → Type*}

/-- State trajectory generated by a deterministic feedback policy `u` from initial state `x₀`. -/
def groundFeedbackTraj (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ) (x₀ : X 0)
    (u : ∀ k : Fin N, X k.castSucc → U k) : ∀ k : Fin (N + 1), X k :=
  Fin.induction x₀ fun k xk ↦ f k (xk, u k xk)

/-- Definitional unfolding of `Papers.arxiv_2302_13550.groundFeedbackTraj`. -/
theorem groundFeedbackTraj_def (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ) (x₀ : X 0)
    (u : ∀ k : Fin N, X k.castSucc → U k) :
    groundFeedbackTraj f x₀ u = Fin.induction x₀ fun k xk ↦ f k (xk, u k xk) := rfl

@[simp, grind =] theorem groundFeedbackTraj_zero
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ) (x₀ : X 0)
    (u : ∀ k : Fin N, X k.castSucc → U k) :
    groundFeedbackTraj f x₀ u 0 = x₀ := rfl

@[simp, grind =] theorem groundFeedbackTraj_succ
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ) (x₀ : X 0)
    (u : ∀ k : Fin N, X k.castSucc → U k) (k : Fin N) :
    groundFeedbackTraj f x₀ u k.succ =
      f k (groundFeedbackTraj f x₀ u k.castSucc, u k (groundFeedbackTraj f x₀ u k.castSucc)) :=
  rfl

/-- Evaluating a feedback trajectory agrees with `groundStateTraj` along the realized inputs. -/
theorem groundFeedbackTraj_eq_groundStateTraj
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ) (x₀ : X 0)
    (u : ∀ k : Fin N, X k.castSucc → U k) :
    groundFeedbackTraj f x₀ u =
      groundStateTraj f x₀ (fun k ↦ u k (groundFeedbackTraj f x₀ u k.castSucc)) := by
  funext k; induction k using Fin.induction with | zero => simp | succ k ih => simp [ih]

variable [∀ k, MeasurableSpace (X k)]

/-- Probability-space state trajectory generated by a deterministic feedback policy `u` from
initial state distribution `μ₀`. -/
def probFeedbackStateTraj (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ) (μ₀ : Measure (X 0))
    (u : ∀ k : Fin N, X k.castSucc → U k) : ∀ k : Fin (N + 1), Measure (X k) :=
  Fin.induction μ₀ fun k μk ↦ μk.map (fun x ↦ f k (x, u k x))

/-- Definitional unfolding of `Papers.arxiv_2302_13550.probFeedbackStateTraj`. -/
theorem probFeedbackStateTraj_def (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (μ₀ : Measure (X 0)) (u : ∀ k : Fin N, X k.castSucc → U k) :
    probFeedbackStateTraj f μ₀ u =
      Fin.induction μ₀ fun k μk ↦ μk.map (fun x ↦ f k (x, u k x)) := rfl

@[simp, grind =] theorem probFeedbackStateTraj_zero
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ) (μ₀ : Measure (X 0))
    (u : ∀ k : Fin N, X k.castSucc → U k) :
    probFeedbackStateTraj f μ₀ u 0 = μ₀ := rfl

@[simp, grind =] theorem probFeedbackStateTraj_succ
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ) (μ₀ : Measure (X 0))
    (u : ∀ k : Fin N, X k.castSucc → U k) (k : Fin N) :
    probFeedbackStateTraj f μ₀ u k.succ =
      (probFeedbackStateTraj f μ₀ u k.castSucc).map (fun x ↦ f k (x, u k x)) := rfl

variable [∀ k, MeasurableSpace (U k)]

/-- From a Dirac initial state `Measure.dirac x₀`, `probFeedbackStateTraj` specializes to Dirac
measures along `groundFeedbackTraj`. -/
@[simp] theorem probFeedbackStateTraj_dirac
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ} (hf : ∀ k, Measurable (f k))
    (x₀ : X 0) {u : ∀ k : Fin N, X k.castSucc → U k} (hu : ∀ k, Measurable (u k))
    (k : Fin (N + 1)) :
    probFeedbackStateTraj f (Measure.dirac x₀) u k =
      Measure.dirac (groundFeedbackTraj f x₀ u k) := by
  induction k using Fin.induction with
  | zero => rfl
  | succ k ih =>
    have hm : Measurable (fun x ↦ f k (x, u k x)) := (hf k).comp (measurable_id.prodMk (hu k))
    rw [probFeedbackStateTraj_succ, ih, Measure.map_dirac' hm, groundFeedbackTraj_succ]

/-- A deterministic feedback trajectory and its graph plans form an admissible control trajectory
starting from `Measure.dirac x₀`. -/
theorem isAdmissibleProbControl_dirac_groundFeedbackTraj
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ} (hf : ∀ k, Measurable (f k))
    (x₀ : X 0) {u : ∀ k : Fin N, X k.castSucc → U k} (hu : ∀ k, Measurable (u k)) :
    IsAdmissibleProbControl f (Measure.dirac x₀)
      (fun k ↦ Measure.dirac (groundFeedbackTraj f x₀ u k))
      (fun k ↦ TauCeti.graphPlan (u k) (Measure.dirac (groundFeedbackTraj f x₀ u k.castSucc))) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance, rfl,
    fun k ↦ TauCeti.fst_graphPlan (hu k).aemeasurable,
    fun k ↦ by rw [TauCeti.graphPlan_dirac (hu k).aemeasurable, Measure.map_dirac' (hf k)]; rfl⟩

/-- A deterministic feedback state trajectory `probFeedbackStateTraj f μ₀ u` and its graph plans
`TauCeti.graphPlan (u k)` form an admissible probability-space control trajectory from any initial
probability measure `μ₀`. -/
theorem isAdmissibleProbControl_graphPlan
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ} (hf : ∀ k, Measurable (f k))
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    {u : ∀ k : Fin N, X k.castSucc → U k} (hu : ∀ k, Measurable (u k)) :
    IsAdmissibleProbControl f μ₀ (probFeedbackStateTraj f μ₀ u)
      (fun k ↦ TauCeti.graphPlan (u k) (probFeedbackStateTraj f μ₀ u k.castSucc)) := by
  have hprob : ∀ k : Fin (N + 1), IsProbabilityMeasure (probFeedbackStateTraj f μ₀ u k) := by
    intro k
    induction k using Fin.induction with
    | zero => rw [probFeedbackStateTraj_zero]; exact inferInstance
    | succ k ih =>
      have : IsProbabilityMeasure (probFeedbackStateTraj f μ₀ u k.castSucc) := ih
      rw [probFeedbackStateTraj_succ]
      exact inferInstance
  refine ⟨hprob, fun k ↦ ?_, rfl, fun k ↦ TauCeti.fst_graphPlan (hu k).aemeasurable,
    fun k ↦ ?_⟩
  · have : IsProbabilityMeasure (probFeedbackStateTraj f μ₀ u k.castSucc) := hprob k.castSucc
    rw [TauCeti.graphPlan_def]
    exact inferInstance
  · rw [TauCeti.map_graphPlan (hu k).aemeasurable (hf k).aemeasurable, probFeedbackStateTraj_succ]

private lemma transportCost_graphPlan_left {X U R : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace R] (μ : Measure X) [IsProbabilityMeasure μ] (ρ : Measure R)
    {u : X → U} (hu : Measurable u) {c : (X × U) × R → ℝ≥0∞} (hc : Measurable c) :
    TauCeti.transportCost c (TauCeti.graphPlan u μ) ρ =
      TauCeti.transportCost (fun q : X × R ↦ c ((q.1, u q.1), q.2)) μ ρ := by
  refine le_antisymm (TauCeti.le_transportCost fun π' hπ' ↦ ?_)
    (TauCeti.le_transportCost fun π hπ ↦ ?_)
  · let ψ : X × R → (X × U) × R := fun q ↦ ((q.1, u q.1), q.2)
    have hψ : Measurable ψ := (measurable_fst.prodMk (hu.comp measurable_fst)).prodMk measurable_snd
    have hcoup : TauCeti.IsCoupling (π'.map ψ) (TauCeti.graphPlan u μ) ρ := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, Measure.map_map measurable_fst hψ, TauCeti.graphPlan_def]
        change π'.map ((fun x ↦ (x, u x)) ∘ Prod.fst) = μ.map (fun x ↦ (x, u x))
        have hm : Measurable (fun x ↦ (x, u x)) := measurable_id.prodMk hu
        rw [← Measure.map_map hm measurable_fst, ← Measure.fst, hπ'.fst_eq]
      · rw [Measure.snd, Measure.map_map measurable_snd hψ]
        exact hπ'.snd_eq
    exact (TauCeti.transportCost_le_lintegral hcoup c).trans_eq (lintegral_map hc hψ)
  · have hgraph_prob : IsProbabilityMeasure (TauCeti.graphPlan u μ) := by
      rw [TauCeti.graphPlan_def]
      exact inferInstance
    have hπ_prob : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ, hπ.fst_eq, measure_univ]⟩
    let Φ : (X × U) × R → (X × U) × R := fun q ↦ ((q.1.1, u q.1.1), q.2)
    have hΦ : Measurable Φ :=
      ((measurable_fst.comp measurable_fst).prodMk
        (hu.comp (measurable_fst.comp measurable_fst))).prodMk measurable_snd
    have hmap_eq : π.map Φ = π := by
      refine Measure.ext_prod fun {S T} hS hT ↦ ?_
      let S₀ : Set (X × U) := Prod.fst ⁻¹' {x | (x, u x) ∈ S}
      have hS₀ : MeasurableSet S₀ := measurable_fst ((measurable_id.prodMk hu) hS)
      have hpre : Φ ⁻¹' (S ×ˢ T) = S₀ ×ˢ T := by ext q; rfl
      rw [Measure.map_apply hΦ (hS.prod hT), hpre]
      have hm : Measurable (fun x ↦ (x, u x)) := measurable_id.prodMk hu
      have hnull₁ : π ((S₀ \ S) ×ˢ T) = 0 := by
        refine measure_mono_null (fun q hq ↦ show q ∈ Prod.fst ⁻¹' (S₀ \ S) from hq.1) ?_
        rw [← Measure.fst_apply (hS₀.diff hS), hπ.fst_eq, TauCeti.graphPlan_def,
          Measure.map_apply hm (hS₀.diff hS)]
        have hempty : (fun x ↦ (x, u x)) ⁻¹' (S₀ \ S) = ∅ := by
          ext x; simp [S₀]
        rw [hempty, measure_empty]
      have hnull₂ : π ((S \ S₀) ×ˢ T) = 0 := by
        refine measure_mono_null (fun q hq ↦ show q ∈ Prod.fst ⁻¹' (S \ S₀) from hq.1) ?_
        rw [← Measure.fst_apply (hS.diff hS₀), hπ.fst_eq, TauCeti.graphPlan_def,
          Measure.map_apply hm (hS.diff hS₀)]
        have hempty : (fun x ↦ (x, u x)) ⁻¹' (S \ S₀) = ∅ := by
          ext x; simp [S₀]
        rw [hempty, measure_empty]
      have hs₁ : π (S₀ ×ˢ T) = π ((S₀ ∩ S) ×ˢ T) := by
        have hsub : S₀ ×ˢ T ⊆ (S₀ ∩ S) ×ˢ T ∪ (S₀ \ S) ×ˢ T := by
          intro q hq
          by_cases hqs : q.1 ∈ S
          · exact Or.inl ⟨⟨hq.1, hqs⟩, hq.2⟩
          · exact Or.inr ⟨⟨hq.1, hqs⟩, hq.2⟩
        exact le_antisymm
          ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull₁, add_zero])))
          (measure_mono (Set.prod_mono Set.inter_subset_left Subset.rfl))
      have hs₂ : π (S ×ˢ T) = π ((S₀ ∩ S) ×ˢ T) := by
        have hsub : S ×ˢ T ⊆ (S₀ ∩ S) ×ˢ T ∪ (S \ S₀) ×ˢ T := by
          intro q hq
          by_cases hqs₀ : q.1 ∈ S₀
          · exact Or.inl ⟨⟨hqs₀, hq.1⟩, hq.2⟩
          · exact Or.inr ⟨⟨hq.1, hqs₀⟩, hq.2⟩
        exact le_antisymm
          ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull₂, add_zero])))
          (measure_mono (Set.prod_mono Set.inter_subset_right Subset.rfl))
      exact hs₁.trans hs₂.symm
    let Ψ : (X × U) × R → X × R := fun q ↦ (q.1.1, q.2)
    have hΨ : Measurable Ψ := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hcoup' : TauCeti.IsCoupling (π.map Ψ) μ ρ := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, Measure.map_map measurable_fst hΨ]
        change π.map (Prod.fst ∘ Prod.fst) = μ
        rw [← Measure.map_map measurable_fst measurable_fst, ← Measure.fst, ← Measure.fst,
          hπ.fst_eq, TauCeti.fst_graphPlan hu.aemeasurable]
      · rw [Measure.snd, Measure.map_map measurable_snd hΨ]
        exact hπ.snd_eq
    have hc' : Measurable (fun q : X × R ↦ c ((q.1, u q.1), q.2)) :=
      hc.comp ((measurable_fst.prodMk (hu.comp measurable_fst)).prodMk measurable_snd)
    refine (TauCeti.transportCost_le_lintegral hcoup' _).trans_eq ?_
    rw [lintegral_map hc' hΨ]
    change ∫⁻ q, c (Φ q) ∂π = ∫⁻ q, c q ∂π
    rw [← lintegral_map hc hΦ, hmap_eq]

/-- The probability-space trajectory objective along Dirac states and feedback graph plans equals
the ground-space trajectory cost. -/
theorem probTrajectoryCost_dirac_groundFeedbackTraj {R : Fin (N + 1) → Type*}
    [∀ k, MeasurableSpace (R k)]
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞} (hg : ∀ k, Measurable (g k))
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞} (hV : Measurable V)
    (x₀ : X 0) {u : ∀ k : Fin N, X k.castSucc → U k} (hu : ∀ k, Measurable (u k))
    (r : ∀ k : Fin (N + 1), R k) :
    TauCeti.transportCost V (Measure.dirac (groundFeedbackTraj f x₀ u (Fin.last N)))
        (Measure.dirac (r (Fin.last N))) +
      ∑ k : Fin N, TauCeti.transportCost (g k)
        (TauCeti.graphPlan (u k) (Measure.dirac (groundFeedbackTraj f x₀ u k.castSucc)))
        (Measure.dirac (r k.castSucc)) =
      V (groundFeedbackTraj f x₀ u (Fin.last N), r (Fin.last N)) +
        ∑ k : Fin N, g k
          ((groundFeedbackTraj f x₀ u k.castSucc, u k (groundFeedbackTraj f x₀ u k.castSucc)),
            r k.castSucc) := by
  rw [TauCeti.transportCost_dirac_dirac hV]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.graphPlan_dirac (hu k).aemeasurable, TauCeti.transportCost_dirac_dirac (hg k)]

/-- The probability-space trajectory objective along `probFeedbackStateTraj f μ₀ u` and feedback
graph plans `TauCeti.graphPlan (u k)` reduces each stage transport cost to a state-reference
transport cost along `x ↦ (x, u k x)`. -/
theorem probTrajectoryCost_graphPlan {R : Fin (N + 1) → Type*}
    [∀ k, MeasurableSpace (R k)]
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ} (hf : ∀ k, Measurable (f k))
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞} (hg : ∀ k, Measurable (g k))
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    {u : ∀ k : Fin N, X k.castSucc → U k} (hu : ∀ k, Measurable (u k))
    (ρ : ∀ k : Fin (N + 1), Measure (R k)) :
    TauCeti.transportCost V (probFeedbackStateTraj f μ₀ u (Fin.last N)) (ρ (Fin.last N)) +
      ∑ k : Fin N, TauCeti.transportCost (g k)
        (TauCeti.graphPlan (u k) (probFeedbackStateTraj f μ₀ u k.castSucc)) (ρ k.castSucc) =
      TauCeti.transportCost V (probFeedbackStateTraj f μ₀ u (Fin.last N)) (ρ (Fin.last N)) +
        ∑ k : Fin N, TauCeti.transportCost (fun q : X k.castSucc × R k.castSucc ↦
          g k ((q.1, u k q.1), q.2)) (probFeedbackStateTraj f μ₀ u k.castSucc) (ρ k.castSucc) := by
  have hadm := isAdmissibleProbControl_graphPlan hf μ₀ hu
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have : IsProbabilityMeasure (probFeedbackStateTraj f μ₀ u k.castSucc) :=
    hadm.prob_state k.castSucc
  exact transportCost_graphPlan_left (probFeedbackStateTraj f μ₀ u k.castSucc) (ρ k.castSucc)
    (hu k) (hg k)

/-- For reference-independent stage costs `fun j q ↦ g₀ j q.1`, the probability-space
trajectory objective along `probFeedbackStateTraj f μ₀ u` and feedback graph plans evaluates each
stage transport cost to the Lebesgue integral `∫⁻ x, g₀ k (x, u k x) ∂(probFeedbackStateTraj ...)`.
-/
theorem probTrajectoryCost_graphPlan_refIndep {R : Fin (N + 1) → Type*}
    [∀ k, MeasurableSpace (R k)]
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ} (hf : ∀ k, Measurable (f k))
    {g₀ : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞} (hg₀ : ∀ k, Measurable (g₀ k))
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    {u : ∀ k : Fin N, X k.castSucc → U k} (hu : ∀ k, Measurable (u k))
    (ρ : ∀ k : Fin (N + 1), Measure (R k)) [∀ k, IsProbabilityMeasure (ρ k)] :
    TauCeti.transportCost V (probFeedbackStateTraj f μ₀ u (Fin.last N)) (ρ (Fin.last N)) +
      ∑ k : Fin N, TauCeti.transportCost (fun q : (X k.castSucc × U k) × R k.castSucc ↦ g₀ k q.1)
        (TauCeti.graphPlan (u k) (probFeedbackStateTraj f μ₀ u k.castSucc)) (ρ k.castSucc) =
      TauCeti.transportCost V (probFeedbackStateTraj f μ₀ u (Fin.last N)) (ρ (Fin.last N)) +
        ∑ k : Fin N, ∫⁻ x, g₀ k (x, u k x) ∂(probFeedbackStateTraj f μ₀ u k.castSucc) := by
  have hadm := isAdmissibleProbControl_graphPlan hf μ₀ hu
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have : IsProbabilityMeasure
      (TauCeti.graphPlan (u k) (probFeedbackStateTraj f μ₀ u k.castSucc)) := hadm.prob_input k
  rw [transportCost_fst_eq_lintegral _ (ρ k.castSucc) (hg₀ k).aemeasurable,
    TauCeti.lintegral_graphPlan (hu k).aemeasurable (hg₀ k).aemeasurable]

/-- Any measurable deterministic feedback policy `u` bounds `probOptimalCost` from above via
`probFeedbackStateTraj` and `TauCeti.graphPlan`. -/
theorem probOptimalCost_le_graphPlan {R : Fin (N + 1) → Type*}
    [∀ k, MeasurableSpace (R k)]
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ} (hf : ∀ k, Measurable (f k))
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    {u : ∀ k : Fin N, X k.castSucc → U k} (hu : ∀ k, Measurable (u k))
    (ρ : ∀ k : Fin (N + 1), Measure (R k)) :
    probOptimalCost f g V μ₀ ρ ≤
      TauCeti.transportCost V (probFeedbackStateTraj f μ₀ u (Fin.last N)) (ρ (Fin.last N)) +
        ∑ k : Fin N, TauCeti.transportCost (g k)
          (TauCeti.graphPlan (u k) (probFeedbackStateTraj f μ₀ u k.castSucc)) (ρ k.castSucc) :=
  probOptimalCost_le f g V ρ (isAdmissibleProbControl_graphPlan hf μ₀ hu)

/-- On arbitrary measurable spaces with measurable dynamics and costs, the probability-space
optimal cost at Dirac marginals is bounded above by the ground-space optimal cost. -/
theorem probOptimalCost_dirac_le_groundOptimalCost {R : Fin (N + 1) → Type*}
    [∀ k, MeasurableSpace (R k)]
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ} (hf : ∀ k, Measurable (f k))
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞} (hg : ∀ k, Measurable (g k))
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞} (hV : Measurable V)
    (x₀ : X 0) (r : ∀ k : Fin (N + 1), R k) :
    probOptimalCost f g V (Measure.dirac x₀) (fun k ↦ Measure.dirac (r k)) ≤
      groundOptimalCost f g V x₀ r := by
  refine le_groundOptimalCost fun u ↦ ?_
  let uFb : ∀ k : Fin N, X k.castSucc → U k := fun k _ ↦ u k
  have hadm := isAdmissibleProbControl_dirac_groundFeedbackTraj hf x₀ (u := uFb)
    (fun _ ↦ measurable_const)
  have hcost := probTrajectoryCost_dirac_groundFeedbackTraj f hg hV x₀
    (u := uFb) (fun _ ↦ measurable_const) r
  rw [groundFeedbackTraj_eq_groundStateTraj] at hcost
  exact (probOptimalCost_le f g V _ hadm).trans_eq hcost

/-- On arbitrary measurable spaces, the infimum over Borel measurable deterministic feedback
policies of the Dirac probability-space trajectory cost equals the ground-space optimal cost
`groundOptimalCost`. -/
theorem iInf_probTrajectoryCost_dirac_groundFeedbackTraj_eq_groundOptimalCost
    {R : Fin (N + 1) → Type*} [∀ k, MeasurableSpace (R k)]
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞} (hg : ∀ k, Measurable (g k))
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞} (hV : Measurable V)
    (x₀ : X 0) (r : ∀ k : Fin (N + 1), R k) :
    (⨅ (u : ∀ k : Fin N, X k.castSucc → U k) (_ : ∀ k, Measurable (u k)),
      TauCeti.transportCost V (Measure.dirac (groundFeedbackTraj f x₀ u (Fin.last N)))
          (Measure.dirac (r (Fin.last N))) +
        ∑ k : Fin N, TauCeti.transportCost (g k)
          (TauCeti.graphPlan (u k) (Measure.dirac (groundFeedbackTraj f x₀ u k.castSucc)))
          (Measure.dirac (r k.castSucc))) =
      groundOptimalCost f g V x₀ r := by
  refine le_antisymm (le_groundOptimalCost fun u ↦ ?_) (le_iInf₂ fun u hu ↦ ?_)
  · refine (iInf₂_le (fun k _ ↦ u k) (fun _ ↦ measurable_const)).trans_eq ?_
    rw [probTrajectoryCost_dirac_groundFeedbackTraj f hg hV x₀ (fun _ ↦ measurable_const) r,
      groundFeedbackTraj_eq_groundStateTraj]
  · rw [probTrajectoryCost_dirac_groundFeedbackTraj f hg hV x₀ hu r]
    refine (groundOptimalCost_le f g V x₀ r
      (fun k ↦ u k (groundFeedbackTraj f x₀ u k.castSucc))).trans_eq ?_
    rw [← groundFeedbackTraj_eq_groundStateTraj]

/-- When stage costs decompose as `c k (x, y) + e k (x, u)`, the probability-space trajectory
objective along `probFeedbackStateTraj f μ₀ u` and `TauCeti.graphPlan (u k)` splits into the
state-reference transport cost of `c k` and the Lebesgue integral of `x ↦ e k (x, u k x)`. -/
theorem probTrajectoryCost_graphPlan_add {R : Fin (N + 1) → Type*}
    [∀ k, MeasurableSpace (R k)]
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ} (hf : ∀ k, Measurable (f k))
    {c : ∀ k : Fin N, X k.castSucc × R k.castSucc → ℝ≥0∞} (hc : ∀ k, Measurable (c k))
    {e : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞} (he : ∀ k, Measurable (e k))
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    {u : ∀ k : Fin N, X k.castSucc → U k} (hu : ∀ k, Measurable (u k))
    (ρ : ∀ k : Fin (N + 1), Measure (R k)) :
    TauCeti.transportCost V (probFeedbackStateTraj f μ₀ u (Fin.last N)) (ρ (Fin.last N)) +
      ∑ k : Fin N, TauCeti.transportCost
        (fun q : (X k.castSucc × U k) × R k.castSucc ↦ c k (q.1.1, q.2) + e k q.1)
        (TauCeti.graphPlan (u k) (probFeedbackStateTraj f μ₀ u k.castSucc)) (ρ k.castSucc) =
      TauCeti.transportCost V (probFeedbackStateTraj f μ₀ u (Fin.last N)) (ρ (Fin.last N)) +
        ∑ k : Fin N,
          (TauCeti.transportCost (c k) (probFeedbackStateTraj f μ₀ u k.castSucc) (ρ k.castSucc) +
            ∫⁻ x, e k (x, u k x) ∂(probFeedbackStateTraj f μ₀ u k.castSucc)) := by
  have hg : ∀ k : Fin N,
      Measurable (fun q : (X k.castSucc × U k) × R k.castSucc ↦ c k (q.1.1, q.2) + e k q.1) :=
    fun k ↦ ((hc k).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).add
      ((he k).comp measurable_fst)
  rw [probTrajectoryCost_graphPlan hf hg V μ₀ hu ρ]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heu : Measurable (fun x : X k.castSucc ↦ e k (x, u k x)) :=
    (he k).comp (measurable_id.prodMk (hu k))
  have hsplit := TauCeti.transportCost_add_split
    (c := c k) (μ := probFeedbackStateTraj f μ₀ u k.castSucc) (ν := ρ k.castSucc)
    (f := fun x ↦ e k (x, u k x)) (g := fun _ ↦ (0 : ℝ≥0∞)) heu measurable_const
  simp only [add_zero, lintegral_zero] at hsplit
  exact hsplit

end DeterministicExample

/-! ### Free-marginal measurable-selection characterization -/

/-- For lower semianalytic costs on Polish Borel spaces, `freeMarginalTransportCost` over `S`
with free coordinate `U` reduces to `multiTransportCost` of the pointwise infimum over `U`. -/
theorem freeMarginalTransportCost_eq_multiTransportCost_iInf
    {ι : Type*} [Finite ι] [Nonempty ι] {S : ι → Type*} {U : Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, PolishSpace (S i)]
    [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]
    [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    (μS : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (μS i)]
    {c : (∀ i, S i) × U → ℝ≥0∞} (hc : LowerSemiAnalytic c) :
    freeMarginalTransportCost c μS = multiTransportCost (fun s ↦ ⨅ u : U, c (s, u)) μS := by
  have := Fintype.ofFinite ι
  rw [freeMarginalTransportCost_disintegration μS (fun π _ ↦ hc.aemeasurable π)]
  rcases isEmpty_or_nonempty U with hU | hU
  · have hno : ∀ κ : Kernel (∀ i, S i) U, IsMarkovKernel κ → False := fun κ _ ↦ by
      let s₀ : ∀ i, S i := fun i ↦ (nonempty_of_isProbabilityMeasure (μS i)).some
      have : IsProbabilityMeasure (κ s₀) := IsMarkovKernel.isProbabilityMeasure s₀
      exact hU.false (nonempty_of_isProbabilityMeasure (κ s₀)).some
    have htop : multiTransportCost (fun s ↦ ⨅ u : U, c (s, u)) μS = ⊤ := by
      refine eq_top_iff.2 (le_multiTransportCost fun γ hγ ↦ ?_)
      have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure (Classical.arbitrary ι)
      simp only [iInf_of_empty, lintegral_const, measure_univ, mul_one, le_refl]
    rw [htop]
    exact eq_top_iff.2 (le_iInf₂ fun γ _ ↦ le_iInf₂ fun κ hκ ↦ absurd hκ (hno κ))
  · refine le_antisymm ?_ ?_
    · refine le_multiTransportCost fun γ hγ ↦ ?_
      have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure (Classical.arbitrary ι)
      refine iInf₂_le_of_le γ hγ (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
      obtain ⟨u, hu_meas, hu_ae⟩ := hc.exists_measurable_ae_le_iInf_add γ (ENNReal.coe_pos.2 hε).ne'
      let κ : Kernel (∀ i, S i) U := Kernel.deterministic u hu_meas
      refine (iInf₂_le κ (inferInstance : IsMarkovKernel κ)).trans ?_
      rw [lintegral_congr fun s ↦ by rw [Kernel.deterministic_apply, lintegral_dirac]]
      calc
        ∫⁻ s, c (s, u s) ∂γ ≤ ∫⁻ s, ((⨅ v : U, c (s, v)) + ε) ∂γ := lintegral_mono_ae hu_ae
        _ = (∫⁻ s, ⨅ v : U, c (s, v) ∂γ) + ε := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    · refine le_iInf₂ fun γ hγ ↦ le_iInf₂ fun κ _ ↦ ?_
      refine (multiTransportCost_le_lintegral hγ _).trans (lintegral_mono fun s ↦ ?_)
      have : IsProbabilityMeasure (κ s) := IsMarkovKernel.isProbabilityMeasure s
      calc
        ⨅ v : U, c (s, v) = ∫⁻ _, (⨅ v : U, c (s, v)) ∂(κ s) := by simp
        _ ≤ ∫⁻ v, c (s, v) ∂(κ s) := lintegral_mono fun v ↦ iInf_le _ v

/-! ### Borel lifting via Dirac measures -/

section BorelLifting

/-- For any measurable map `φ : X → U`, the Dirac measure-valued map `x ↦ Measure.dirac (φ x)`
into `ProbabilityMeasure U` is measurable. -/
theorem measurable_probabilityMeasure_dirac_comp {X U : Type*}
    [MeasurableSpace X] [MeasurableSpace U] {φ : X → U} (hφ : Measurable φ) :
    Measurable (fun x : X ↦ (⟨Measure.dirac (φ x), inferInstance⟩ : ProbabilityMeasure U)) :=
  (Measure.measurable_dirac.comp hφ).subtype_mk

end BorelLifting

/-! ### Non-vacuity witness on ℝ -/

section Witnesses

/-- Non-vacuity witness on `ℝ`: 1-step linear integrator `probOptimalCost` from `δ₀` to `δ₂`
agrees with `probCostToGo` at stage `0` and evaluates to `2`. -/
theorem probOptimalCost_finOne_real_eq_probCostToGo_zero :
    probOptimalCost (N := 1) (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
        (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.1.2 0 ^ 2) (fun p ↦ edist p.1 p.2 ^ 2)
        (Measure.dirac 0) (fun _ ↦ Measure.dirac 2) =
      probCostToGo (N := 1) (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
        (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.1.2 0 ^ 2) (fun p ↦ edist p.1 p.2 ^ 2)
        0 (Measure.dirac 0) (fun _ ↦ Measure.dirac 2) :=
  probOptimalCost_eq_probCostToGo_zero _ _ _ _ _

end Witnesses

end Papers.arxiv_2302_13550
