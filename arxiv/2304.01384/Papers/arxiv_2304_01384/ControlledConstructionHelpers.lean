module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01384.AuxiliaryAndRemarks
public import Papers.arxiv_2304_01384.Examples
public import Papers.arxiv_2304_01384.HarmonicInterpolation
public import Papers.arxiv_2304_01384.NearOptimalControl
public import Papers.arxiv_2304_01384.StochasticControl

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Process.MarkovChain

/-!
# Self-Interacting Markov Chains: Controlled Construction Helpers and Parameters

This module provides the foundational lemmas and parameter bundle for Construction 6.1
(Section 6.1, `main.tex`,
lines 1604–1956) of Amarjit Budhiraja, Adam Waterbury, and Pavlos Zoubouloglou, *Large deviations
for empirical measures of self-interacting Markov chains* (`arXiv:2304.01384`). All results hold
under standard Lean axioms.

## Main declarations and source correspondence

- Block-entry support counterexample (`main.tex:1826-1881, 2505`):
  `not_isSupportFeedbackPolicy_blockEntry_const`, `klDiv_blockEntry_const_eq_top`,
  `exists_piecewiseConstant_nearOptimal_control_cycle3`.
- Finite-prefix agreement and Markov-tail factorization for feedback policies:
  `prefixCast`, `tailCast`, `feedbackPrefixPMF_eq_of_agree`,
  `feedbackPrefixPMF_eq_simcPrefixPMF_of_agree`, `markovPrefixPMF`,
  `markovPrefixPMF_toMeasure_eq_map_markovChainLaw`, `sum_feedbackPrefixPMF_tail_markov`,
  `sum_feedbackPrefixPMF_entry_markov`.
- Subdivided piecewise-constant grid (`cSub ≤ 1/2`): `SubdividedControl`.
- Section 6.1 parameter bundle (`\eqref{eq:impconst}`–`\eqref{eq:2055aa}`, `main.tex:1629-1745`):
  `ControlledConstructionParams`, `exists_controlledConstructionParams`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti
open TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Block-Entry Support Violation Counterexample -/

section BlockEntryNote

/-- Every state has first-marginal mass at least `pc.δ` under `pc.η3 s`. -/
theorem delta_le_probMass_fstProb_eta3 {S : Type*} [Fintype S] [Nonempty S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    {G : ProbabilityMeasure S → Matrix S S ℝ} {hG : ∀ m, IsStochasticMatrix (G m)}
    {A : Matrix S S ℝ} {F : ProbabilityMeasure S → ℝ} {ε : ℝ}
    (pc : PiecewiseConstantNearOptimalControl G hG A F ε) (s : ℝ) (x : S) :
    pc.δ ≤ probMass (fstProb (pc.η3 s)) x := by
  obtain ⟨y, hy⟩ := exists_row_pos_of_isIrreducible pc.hQ_irr x
  have hmem : (x, y) ∈ posSupport A := by
    by_contra hnot; exact hy.ne' ((pc.hQ_zero x y).mpr hnot)
  rw [probMass_fstProb]
  exact (pc.hη3_low s (x, y) hmem).trans
    (Finset.single_le_sum (fun z _ ↦ probMass_nonneg (pc.η3 s) (x, z)) (Finset.mem_univ y))

/-- The diagonal transition `(0, 0)` does not lie in the positive support of `cycle3Matrix`. -/
theorem notMem_posSupport_cycle3Matrix_zero_zero :
    ((0 : Fin 3), (0 : Fin 3)) ∉ posSupport (matrixPosAdjacency cycle3Matrix) := by
  simp only [mem_posSupport_iff, matrixPosAdjacency_apply, cycle3Matrix_apply]
  norm_num

/-- Existence of a `PiecewiseConstantNearOptimalControl` for the 3-cycle model on `Fin 3`. -/
theorem exists_piecewiseConstant_nearOptimal_control_cycle3
    {F : ProbabilityMeasure (Fin 3) → ℝ} {L_F : ℝ} (hLF : 0 < L_F)
    (hFLip : ∀ m₁ m₂, |F m₁ - F m₂| ≤ L_F * l1Dist m₁ m₂) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (PiecewiseConstantNearOptimalControl (constSimcKernel cycle3Matrix)
      (fun _ ↦ isStochasticMatrix_cycle3Matrix) (matrixPosAdjacency cycle3Matrix) F ε) := by
  have hreg := isRegularSelfInteractingModel_constSimcKernel_canonical
    isStochasticMatrix_cycle3Matrix isIrreducible_cycle3Matrix (0 : Fin 3)
  exact exists_piecewiseConstant_nearOptimal_control (fun _ ↦ isStochasticMatrix_cycle3Matrix)
    hreg.2.2.1 hreg.2.2.2.1 hreg.2.2.2.2.1 hLF hFLip hε

/-- Any feedback policy on `Fin 3` for `cycle3Matrix` that assigns the state-independent block
entry distribution `fstProb (pc.η3 s)` at a history ending in state `0` violates support
admissibility `IsSupportFeedbackPolicy`. -/
theorem not_isSupportFeedbackPolicy_blockEntry_const {F : ProbabilityMeasure (Fin 3) → ℝ} {ε : ℝ}
    (pc : PiecewiseConstantNearOptimalControl (constSimcKernel cycle3Matrix)
      (fun _ ↦ isStochasticMatrix_cycle3Matrix) (matrixPosAdjacency cycle3Matrix) F ε)
    (s : ℝ) {n : ℕ} (π : FeedbackPolicy (Fin 3) n) (k : Fin n) (u : Fin (k.1 + 1) → Fin 3)
    (hlast : u (Fin.last k.1) = 0) (hπ : π k u = fstProb (pc.η3 s)) :
    ¬ IsSupportFeedbackPolicy (matrixPosAdjacency cycle3Matrix) π := by
  intro hsupp
  have h0 : probMass (π k u) 0 = 0 := hsupp k u 0 (by simp [hlast])
  rw [hπ] at h0
  linarith [pc.hδ_pos, delta_le_probMass_fstProb_eta3 pc s 0]

/-- On `Fin 3` with `cycle3Matrix`, the relative entropy of the state-independent block-entry
distribution `fstProb (pc.η3 s)` against the nominal transition row at state `0` is infinite. -/
theorem klDiv_blockEntry_const_eq_top {F : ProbabilityMeasure (Fin 3) → ℝ} {ε : ℝ}
    (pc : PiecewiseConstantNearOptimalControl (constSimcKernel cycle3Matrix)
      (fun _ ↦ isStochasticMatrix_cycle3Matrix) (matrixPosAdjacency cycle3Matrix) F ε)
    (m : ProbabilityMeasure (Fin 3)) (s : ℝ) :
    klDiv (fstProb (pc.η3 s) : Measure (Fin 3))
      (kernelRowProb (constSimcKernel cycle3Matrix m)
        isStochasticMatrix_cycle3Matrix 0 : Measure (Fin 3)) = ∞ := by
  rw [klDiv_probMeasure_eq_top_iff]
  refine ⟨0, ?_, ?_⟩
  · exact (lt_of_lt_of_le pc.hδ_pos (delta_le_probMass_fstProb_eta3 pc s 0)).ne'
  · rw [probMass_kernelRowProb, constSimcKernel_apply]
    simp only [cycle3Matrix_apply]
    norm_num

end BlockEntryNote

/-! ### 2. Finite-Prefix Agreement and Markov-Tail Factorization -/

section PrefixAndMarkovAlgebra

section PrefixCasts

variable {S : Type*}

/-- Restriction of a finite path `w : Fin (m + 1) → S` to its prefix of length `k + 1` (`k ≤ m`). -/
def prefixCast {m : ℕ} (w : Fin (m + 1) → S) {k : ℕ} (hk : k ≤ m) : Fin (k + 1) → S :=
  fun i ↦ w ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.2) hk)⟩

/-- Suffix `w m₀, …, w (m₀ + d)` of a finite path `w : Fin (m₀ + d + 1) → S`. -/
def tailCast {m₀ d : ℕ} (w : Fin (m₀ + d + 1) → S) : Fin (d + 1) → S :=
  fun i ↦ w ⟨m₀ + i.1, by omega⟩

@[simp] theorem prefixCast_apply {m : ℕ} (w : Fin (m + 1) → S) {k : ℕ} (hk : k ≤ m)
    (i : Fin (k + 1)) :
    prefixCast w hk i = w ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.2) hk)⟩ :=
  rfl

@[simp] theorem tailCast_apply {m₀ d : ℕ} (w : Fin (m₀ + d + 1) → S) (i : Fin (d + 1)) :
    tailCast w i = w ⟨m₀ + i.1, by omega⟩ := rfl

@[simp] theorem prefixCast_prefixCast {m : ℕ} (w : Fin (m + 1) → S) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ m) :
    prefixCast (prefixCast w hk₂) hk₁ = prefixCast w (hk₁.trans hk₂) := rfl

@[simp] theorem prefixCast_self {m : ℕ} (w : Fin (m + 1) → S) :
    prefixCast w (le_refl m) = w := rfl

@[simp] theorem prefixCast_last {m : ℕ} (w : Fin (m + 1) → S) {k : ℕ} (hk : k ≤ m) :
    prefixCast w hk (Fin.last k) = w ⟨k, Nat.lt_succ_of_le hk⟩ := rfl

@[simp] theorem prefixCast_init {m : ℕ} (w : Fin (m + 2) → S) {k : ℕ} (hk : k ≤ m) :
    prefixCast (Fin.init w) hk = prefixCast w (hk.trans (Nat.le_succ m)) := rfl

@[simp] theorem prefixCast_snoc {m : ℕ} (u : Fin (m + 1) → S) (y : S) {k : ℕ} (hk : k ≤ m) :
    prefixCast (Fin.snoc (α := fun _ ↦ S) u y) (hk.trans (Nat.le_succ m)) = prefixCast u hk := by
  ext i
  simp only [prefixCast, Fin.snoc]
  have hi : i.1 < m + 1 := Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp i.2).trans hk)
  simp [hi]

@[simp] theorem tailCast_snoc {m₀ d : ℕ} (u : Fin (m₀ + d + 1) → S) (y : S) :
    tailCast (m₀ := m₀) (d := d + 1) (Fin.snoc (α := fun _ ↦ S) u y) =
      Fin.snoc (α := fun _ ↦ S) (tailCast u) y := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]
    change Fin.snoc (α := fun _ ↦ S) u y (Fin.last (m₀ + d + 1)) = y
    exact Fin.snoc_last _ _
  · rw [Fin.snoc_castSucc]
    change Fin.snoc (α := fun _ ↦ S) u y (Fin.castSucc ⟨m₀ + j.1, by omega⟩) =
      u ⟨m₀ + j.1, by omega⟩
    exact Fin.snoc_castSucc _ _ _

end PrefixCasts

section MarkovPrefix

variable {S : Type*} [Fintype S]

/-- Finite-prefix PMF on $S^{d+1}$ for the homogeneous Markov chain with transition matrix `Q`
started deterministically at `y`. -/
noncomputable def markovPrefixPMF (Q : Matrix S S ℝ) (hQ : IsStochasticMatrix Q) (y : S) :
    ∀ d : ℕ, PMF (Fin (d + 1) → S)
  | 0 => PMF.pure (fun _ : Fin 1 ↦ y)
  | d + 1 => (markovPrefixPMF Q hQ y d).bind fun u ↦
      (PMF.ofFintype (fun z ↦ ENNReal.ofReal (Q (u (Fin.last d)) z))
        (by rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hQ.nonneg _ _), hQ.row_sum,
              ENNReal.ofReal_one])).map (Fin.snoc (α := fun _ ↦ S) u)

@[simp] theorem markovPrefixPMF_zero (Q : Matrix S S ℝ) (hQ : IsStochasticMatrix Q) (y : S) :
    markovPrefixPMF Q hQ y 0 = PMF.pure (fun _ : Fin 1 ↦ y) := rfl

theorem markovPrefixPMF_succ_apply_snoc (Q : Matrix S S ℝ) (hQ : IsStochasticMatrix Q) (y : S)
    (d : ℕ) (u : Fin (d + 1) → S) (z : S) :
    markovPrefixPMF Q hQ y (d + 1) (Fin.snoc (α := fun _ ↦ S) u z) =
      markovPrefixPMF Q hQ y d u * ENNReal.ofReal (Q (u (Fin.last d)) z) := by
  classical
  rw [markovPrefixPMF, PMF.bind_apply, tsum_fintype]
  have hterm : ∀ v : Fin (d + 1) → S,
      markovPrefixPMF Q hQ y d v *
        ((PMF.ofFintype (fun a ↦ ENNReal.ofReal (Q (v (Fin.last d)) a))
          (by rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hQ.nonneg _ _), hQ.row_sum,
                ENNReal.ofReal_one])).map
          (Fin.snoc (α := fun _ ↦ S) v)) (Fin.snoc (α := fun _ ↦ S) u z) =
      if v = u then markovPrefixPMF Q hQ y d u * ENNReal.ofReal (Q (u (Fin.last d)) z)
      else 0 := fun v ↦ by
    rw [PMF.map_apply, tsum_fintype]; simp only [PMF.ofFintype_apply]
    by_cases hvu : v = u
    · subst hvu
      have hsnoc : ∀ a : S,
          (Fin.snoc (α := fun _ ↦ S) v z = Fin.snoc (α := fun _ ↦ S) v a) ↔ z = a := fun a ↦
        ⟨fun h ↦ by simpa [Fin.snoc_last] using congrFun h (Fin.last (d + 1)), fun h ↦ h ▸ rfl⟩
      simp [hsnoc]
    · simp only [Fin.snoc_inj, Ne.symm hvu, false_and, ↓reduceIte, Finset.sum_const_zero,
        mul_zero, hvu]
  simp_rw [hterm]; simp

end MarkovPrefix

variable {S : Type*} [Fintype S] [MeasurableSpace S]

/-- Two feedback policies whose step distributions agree along all strict prefixes of `w` assign
the same `feedbackPrefixPMF` mass to `w`. -/
theorem feedbackPrefixPMF_eq_of_agree [MeasurableSingletonClass S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S)
    {n₁ n₂ : ℕ} (π₁ : FeedbackPolicy S n₁) (π₂ : FeedbackPolicy S n₂) {m : ℕ}
    (w : Fin (m + 1) → S)
    (hagree : ∀ (k : ℕ) (hk : k < m),
      feedbackStepProb G hG π₁ k (prefixCast w hk.le) =
        feedbackStepProb G hG π₂ k (prefixCast w hk.le)) :
    feedbackPrefixPMF G hG x₀ π₁ m w = feedbackPrefixPMF G hG x₀ π₂ m w := by
  induction m with
  | zero => simp [feedbackPrefixPMF_zero]
  | succ m ih =>
    rw [← Fin.snoc_init_self w, feedbackPrefixPMF_succ_apply_snoc,
      feedbackPrefixPMF_succ_apply_snoc]
    have hprev : feedbackPrefixPMF G hG x₀ π₁ m (Fin.init w) =
        feedbackPrefixPMF G hG x₀ π₂ m (Fin.init w) :=
      ih (Fin.init w) fun k hk ↦ by
        simpa [prefixCast_init] using hagree k (hk.trans (Nat.lt_succ_self m))
    have hinit : prefixCast w (Nat.le_succ m) = Fin.init w := rfl
    have hlast : feedbackStepProb G hG π₁ m (Fin.init w) =
        feedbackStepProb G hG π₂ m (Fin.init w) := by
      rw [← hinit]; exact hagree m (Nat.lt_succ_self m)
    rw [hprev, hlast]

/-- If a feedback policy agrees with the uncontrolled kernel `G` along all strict prefixes of `w`,
then its prefix mass at `w` equals `simcPrefixPMF`. -/
theorem feedbackPrefixPMF_eq_simcPrefixPMF_of_agree [MeasurableSingletonClass S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S)
    {n : ℕ} (π : FeedbackPolicy S n) {m : ℕ} (w : Fin (m + 1) → S)
    (hagree : ∀ (k : ℕ) (hk : k < m),
      feedbackStepProb G hG π k (prefixCast w hk.le) =
        kernelRowProb (G (empiricalMeasureOfFintype (prefixCast w hk.le))) (hG _)
          (w ⟨k, Nat.lt_succ_of_le hk.le⟩)) :
    feedbackPrefixPMF G hG x₀ π m w = simcPrefixPMF G hG x₀ m w := by
  induction m with
  | zero => simp [feedbackPrefixPMF_zero, simcPrefixPMF_zero]
  | succ m ih =>
    rw [← Fin.snoc_init_self w, feedbackPrefixPMF_succ_apply_snoc, simcPrefixPMF_succ_apply_snoc]
    have hprev : feedbackPrefixPMF G hG x₀ π m (Fin.init w) =
        simcPrefixPMF G hG x₀ m (Fin.init w) :=
      ih (Fin.init w) fun k hk ↦ by
        simpa [prefixCast_init, Fin.init] using hagree k (hk.trans (Nat.lt_succ_self m))
    have hinit : prefixCast w (Nat.le_succ m) = Fin.init w := rfl
    have hlast : feedbackStepProb G hG π m (Fin.init w) =
        kernelRowProb (G (empiricalMeasureOfFintype (Fin.init w))) (hG _)
          (Fin.init w (Fin.last m)) := by
      rw [← hinit]; exact hagree m (Nat.lt_succ_self m)
    rw [hprev, hlast, probMass_kernelRowProb]

/-- Explicit product formula for `markovPrefixPMF`. -/
theorem markovPrefixPMF_apply_eq_prod [MeasurableSingletonClass S] (Q : Matrix S S ℝ)
    (hQ : IsStochasticMatrix Q) (y : S) (d : ℕ) (v : Fin (d + 1) → S) :
    markovPrefixPMF Q hQ y d v =
      (Measure.dirac y) {v 0} *
        ∏ i : Fin d, stochasticMatrixToKernel Q hQ (v i.castSucc) {v i.succ} := by
  classical
  induction d with
  | zero =>
    rw [markovPrefixPMF_zero, PMF.pure_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hv : v 0 = y
    · have hveq : v = fun _ : Fin 1 ↦ y := by ext i; rw [Fin.eq_zero i]; exact hv
      simp [hveq]
    · have hvne : v ≠ fun _ : Fin 1 ↦ y := fun h ↦ hv (congrFun h 0)
      simp [hvne, Set.mem_singleton_iff, Ne.symm hv]
  | succ d ih =>
    conv_lhs => rw [← Fin.snoc_init_self v]
    rw [markovPrefixPMF_succ_apply_snoc, ih (Fin.init v), Fin.prod_univ_castSucc, mul_assoc]
    have h0 : Fin.init v 0 = v 0 := rfl
    rw [h0]
    congr 1
    rw [stochasticMatrixToKernel_apply_singleton]
    rfl

/-- The measure of `markovPrefixPMF Q hQ y d` equals the `(d + 1)`-prefix marginal of
`markovChainLaw (Measure.dirac y) (stochasticMatrixToKernel Q hQ)`. -/
theorem markovPrefixPMF_toMeasure_eq_map_markovChainLaw [MeasurableSingletonClass S]
    (Q : Matrix S S ℝ) (hQ : IsStochasticMatrix Q) (y : S) (d : ℕ) :
    (markovPrefixPMF Q hQ y d).toMeasure =
      (markovChainLaw (Measure.dirac y) (stochasticMatrixToKernel Q hQ)).map
        (fun (ω : ℕ → S) (i : Fin (d + 1)) ↦ ω i.1) := by
  classical
  have hmeas : Measurable (fun (ω : ℕ → S) (i : Fin (d + 1)) ↦ ω i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hprob : IsProbabilityMeasure
      ((markovChainLaw (Measure.dirac y) (stochasticMatrixToKernel Q hQ)).map
        (fun (ω : ℕ → S) (i : Fin (d + 1)) ↦ ω i.1)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  suffices (⟨(markovPrefixPMF Q hQ y d).toMeasure, inferInstance⟩ :
      ProbabilityMeasure (Fin (d + 1) → S)) = ⟨_, hprob⟩ from
    congrArg ProbabilityMeasure.toMeasure this
  refine ext_probMass fun v ↦ ?_
  change ((markovPrefixPMF Q hQ y d).toMeasure).real {v} =
    (((markovChainLaw (Measure.dirac y) (stochasticMatrixToKernel Q hQ)).map
      (fun (ω : ℕ → S) (i : Fin (d + 1)) ↦ ω i.1))).real {v}
  rw [Measure.real, Measure.real,
    (markovPrefixPMF Q hQ y d).toMeasure_apply_singleton v (measurableSet_singleton v),
    markovChainLaw_map_prefix_apply_singleton, markovPrefixPMF_apply_eq_prod]

/-- Markov-tail factorization for `feedbackPrefixPMF`: if `π'` follows homogeneous transition
matrix `Q` on steps `m₀ ≤ k < m₀ + d` whenever `P₀` holds on the `m₀`-prefix, then expectations
weighted by `P₀` factor into the `m₀`-prefix law times `markovPrefixPMF Q hQ`. -/
theorem sum_feedbackPrefixPMF_tail_markov [MeasurableSingletonClass S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S)
    {n : ℕ} (π' : FeedbackPolicy S n) (m₀ d : ℕ) (P₀ : (Fin (m₀ + 1) → S) → Prop)
    [DecidablePred P₀] (Q : Matrix S S ℝ) (hQ : IsStochasticMatrix Q)
    (hstep : ∀ (k : ℕ) (hk₁ : m₀ ≤ k), k < m₀ + d → ∀ (u : Fin (k + 1) → S),
      P₀ (prefixCast u hk₁) →
        feedbackStepProb G hG π' k u = kernelRowProb Q hQ (u (Fin.last k)))
    (f : (Fin (d + 1) → S) → ℝ≥0∞) :
    ∑ w : Fin (m₀ + d + 1) → S,
        (if P₀ (prefixCast w (Nat.le_add_right m₀ d)) then
          feedbackPrefixPMF G hG x₀ π' (m₀ + d) w * f (tailCast w) else 0) =
      ∑ u : Fin (m₀ + 1) → S,
        if P₀ u then feedbackPrefixPMF G hG x₀ π' m₀ u *
          ∑ v : Fin (d + 1) → S, markovPrefixPMF Q hQ (u (Fin.last m₀)) d v * f v else 0 := by
  induction d with
  | zero =>
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hP : P₀ u
    · simp only [hP, ↓reduceIte, prefixCast_self, markovPrefixPMF_zero, PMF.pure_apply]
      have htail : tailCast (m₀ := m₀) (d := 0) u = fun _ : Fin 1 ↦ u (Fin.last m₀) := by
        ext i; rw [Fin.eq_zero i]; rfl
      rw [htail, Finset.sum_eq_single (fun _ : Fin 1 ↦ u (Fin.last m₀))]
      · simp
      · intro v _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hP]
  | succ d ih =>
    let f' : (Fin (d + 1) → S) → ℝ≥0∞ := fun v ↦
      ∑ y : S, ENNReal.ofReal (Q (v (Fin.last d)) y) * f (Fin.snoc (α := fun _ ↦ S) v y)
    have hstep' : ∀ (k : ℕ) (hk₁ : m₀ ≤ k), k < m₀ + d → ∀ (u : Fin (k + 1) → S),
        P₀ (prefixCast u hk₁) →
          feedbackStepProb G hG π' k u = kernelRowProb Q hQ (u (Fin.last k)) :=
      fun k hk₁ hk₂ u hP ↦ hstep k hk₁ (hk₂.trans (Nat.lt_succ_self _)) u hP
    rw [← (Fin.snocEquiv (fun _ : Fin (m₀ + (d + 1) + 1) ↦ S)).sum_comp (fun w ↦
      if P₀ (prefixCast w (Nat.le_add_right m₀ (d + 1))) then
        feedbackPrefixPMF G hG x₀ π' (m₀ + (d + 1)) w * f (tailCast w) else 0),
      Fintype.sum_prod_type_right]
    have hstep_sum :
        (∑ w' : Fin (m₀ + d + 1) → S, ∑ y : S,
          if P₀ (prefixCast ((Fin.snocEquiv (fun _ : Fin (m₀ + (d + 1) + 1) ↦ S)) (y, w'))
              (Nat.le_add_right m₀ (d + 1))) then
            feedbackPrefixPMF G hG x₀ π' (m₀ + (d + 1))
              ((Fin.snocEquiv (fun _ : Fin (m₀ + (d + 1) + 1) ↦ S)) (y, w')) *
              f (tailCast ((Fin.snocEquiv (fun _ : Fin (m₀ + (d + 1) + 1) ↦ S)) (y, w'))) else 0) =
        ∑ w' : Fin (m₀ + d + 1) → S,
          if P₀ (prefixCast w' (Nat.le_add_right m₀ d)) then
            feedbackPrefixPMF G hG x₀ π' (m₀ + d) w' * f' (tailCast w') else 0 := by
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      by_cases hP : P₀ (prefixCast w' (Nat.le_add_right m₀ d))
      · simp only [hP, ↓reduceIte, f', Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hP' : P₀ (prefixCast (Fin.snoc (α := fun _ ↦ S) w' y)
            (Nat.le_add_right m₀ (d + 1))) := by
          simpa [prefixCast_snoc (hk := Nat.le_add_right m₀ d)] using hP
        simp only [Fin.snocEquiv_apply, hP', ↓reduceIte, tailCast_snoc]
        change feedbackPrefixPMF G hG x₀ π' (m₀ + d + 1) (Fin.snoc (α := fun _ ↦ S) w' y) *
          f (Fin.snoc (α := fun _ ↦ S) (tailCast w') y) = _
        rw [feedbackPrefixPMF_succ_apply_snoc,
          hstep (m₀ + d) (Nat.le_add_right m₀ d) (Nat.lt_succ_self _) w' hP,
          probMass_kernelRowProb, mul_assoc]
        rfl
      · simp only [hP, ↓reduceIte]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hP' : ¬ P₀ (prefixCast (Fin.snoc (α := fun _ ↦ S) w' y)
            (Nat.le_add_right m₀ (d + 1))) := by
          simpa [prefixCast_snoc (hk := Nat.le_add_right m₀ d)] using hP
        simp only [Fin.snocEquiv_apply, hP', ↓reduceIte]
    refine hstep_sum.trans ((ih hstep' f').trans ?_)
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hP : P₀ u
    · simp only [hP, ↓reduceIte]; congr 1
      rw [← (Fin.snocEquiv (fun _ : Fin (d + 2) ↦ S)).sum_comp
        (fun v ↦ markovPrefixPMF Q hQ (u (Fin.last m₀)) (d + 1) v * f v),
        Fintype.sum_prod_type_right]
      simp only [Fin.snocEquiv_apply]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [f', Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [markovPrefixPMF_succ_apply_snoc, mul_assoc]
    · simp [hP]

/-- Shifted Markov-entry factorization for `feedbackPrefixPMF`: if `π'` uses transition matrix `Q`
at entry step `m₀` and throughout `m₀ + 1 ≤ k < m₀ + 1 + d` whenever `P₀` holds on the
`m₀`-prefix, then expectations on `tailCast (m₀ := m₀ + 1)` factor through the 1-step entry from
`u (Fin.last m₀)` followed by `markovPrefixPMF Q hQ z d`. -/
theorem sum_feedbackPrefixPMF_entry_markov [MeasurableSingletonClass S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S)
    {n : ℕ} (π' : FeedbackPolicy S n) (m₀ d : ℕ)
    (P₀ : (Fin (m₀ + 1) → S) → Prop) [DecidablePred P₀] (Q : Matrix S S ℝ)
    (hQ : IsStochasticMatrix Q)
    (hstep : ∀ (k : ℕ) (hk₁ : m₀ ≤ k), k < m₀ + 1 + d → ∀ (u : Fin (k + 1) → S),
      P₀ (prefixCast u hk₁) →
        feedbackStepProb G hG π' k u = kernelRowProb Q hQ (u (Fin.last k)))
    (f : (Fin (d + 1) → S) → ℝ≥0∞) :
    ∑ w : Fin (m₀ + 1 + d + 1) → S,
        (if P₀ (prefixCast w
            (Nat.le_trans (Nat.le_succ m₀) (Nat.le_add_right (m₀ + 1) d))) then
          feedbackPrefixPMF G hG x₀ π' (m₀ + 1 + d) w *
            f (tailCast (m₀ := m₀ + 1) (d := d) w) else 0) =
      ∑ u : Fin (m₀ + 1) → S,
        if P₀ u then
          feedbackPrefixPMF G hG x₀ π' m₀ u *
            ∑ z : S, ENNReal.ofReal (Q (u (Fin.last m₀)) z) *
              ∑ v : Fin (d + 1) → S, markovPrefixPMF Q hQ z d v * f v
        else 0 := by
  let P₀' : (Fin (m₀ + 2) → S) → Prop := fun u' ↦ P₀ (Fin.init u')
  have hstep' : ∀ (k : ℕ) (hk₁ : m₀ + 1 ≤ k) (hk₂ : k < m₀ + 1 + d) (u : Fin (k + 1) → S),
      P₀' (prefixCast u hk₁) →
        feedbackStepProb G hG π' k u = kernelRowProb Q hQ (u (Fin.last k)) := fun k hk₁ hk₂ u hP ↦
    hstep k (Nat.le_trans (Nat.le_succ m₀) hk₁) hk₂ u hP
  have h := sum_feedbackPrefixPMF_tail_markov G hG x₀ π' (m₀ + 1) d P₀' Q hQ hstep' f
  change (∑ w : Fin (m₀ + 1 + d + 1) → S,
        if P₀' (prefixCast w (Nat.le_add_right (m₀ + 1) d)) then
          feedbackPrefixPMF G hG x₀ π' (m₀ + 1 + d) w *
            f (tailCast (m₀ := m₀ + 1) (d := d) w) else 0) = _
  rw [h, ← (Fin.snocEquiv (fun _ : Fin (m₀ + 2) ↦ S)).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hP : P₀ u
  · simp only [hP, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hP' : P₀' (Fin.snoc (α := fun _ ↦ S) u z) := by simpa [P₀'] using hP
    simp only [Fin.snocEquiv_apply, hP', ↓reduceIte, Fin.snoc_last]
    rw [feedbackPrefixPMF_succ_apply_snoc,
      hstep m₀ le_rfl (by omega) u (by simpa [prefixCast_self] using hP),
      probMass_kernelRowProb]
    simp_rw [mul_assoc]
  · simp only [hP, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    have hP' : ¬ P₀' (Fin.snoc (α := fun _ ↦ S) u z) := fun hz ↦ hP (by simpa [P₀'] using hz)
    simp only [Fin.snocEquiv_apply, hP', ↓reduceIte]

/-- Total mass of `feedbackPrefixPMF` over all prefixes of length `m + 1` equals `1`. -/
theorem sum_feedbackPrefixPMF_eq_one [MeasurableSingletonClass S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S)
    {n : ℕ} (π : FeedbackPolicy S n) (m : ℕ) :
    ∑ w : Fin (m + 1) → S, feedbackPrefixPMF G hG x₀ π m w = 1 := by
  rw [← tsum_fintype (L := SummationFilter.unconditional (Fin (m + 1) → S)), PMF.tsum_coe]

/-- Any filtered sum of `feedbackPrefixPMF` is bounded above by `1`. -/
theorem sum_feedbackPrefixPMF_ite_le_one [MeasurableSingletonClass S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S)
    {n : ℕ} (π : FeedbackPolicy S n) (m : ℕ)
    (E : (Fin (m + 1) → S) → Prop) [DecidablePred E] :
    (∑ w : Fin (m + 1) → S, if E w then feedbackPrefixPMF G hG x₀ π m w else 0) ≤ 1 := by
  calc
    (∑ w : Fin (m + 1) → S, if E w then feedbackPrefixPMF G hG x₀ π m w else 0)
        ≤ ∑ w : Fin (m + 1) → S, feedbackPrefixPMF G hG x₀ π m w :=
      Finset.sum_le_sum fun w _ ↦ by split_ifs <;> simp
    _ = 1 := sum_feedbackPrefixPMF_eq_one G hG x₀ π m

omit [MeasurableSpace S] in
/-- Total mass of `markovPrefixPMF` over all prefixes of length `d + 1` equals `1`. -/
theorem sum_markovPrefixPMF_eq_one (Q : Matrix S S ℝ) (hQ : IsStochasticMatrix Q) (y : S) (d : ℕ) :
    ∑ v : Fin (d + 1) → S, markovPrefixPMF Q hQ y d v = 1 := by
  rw [← tsum_fintype (L := SummationFilter.unconditional (Fin (d + 1) → S)), PMF.tsum_coe]

omit [MeasurableSpace S] in
/-- Any filtered sum of `markovPrefixPMF` is bounded above by `1`. -/
theorem sum_markovPrefixPMF_ite_le_one (Q : Matrix S S ℝ) (hQ : IsStochasticMatrix Q) (y : S)
    (d : ℕ) (E : (Fin (d + 1) → S) → Prop) [DecidablePred E] :
    (∑ v : Fin (d + 1) → S, if E v then markovPrefixPMF Q hQ y d v else 0) ≤ 1 := by
  calc
    (∑ v : Fin (d + 1) → S, if E v then markovPrefixPMF Q hQ y d v else 0)
        ≤ ∑ v : Fin (d + 1) → S, markovPrefixPMF Q hQ y d v :=
      Finset.sum_le_sum fun v _ ↦ by split_ifs <;> simp
    _ = 1 := sum_markovPrefixPMF_eq_one Q hQ y d

/-- Prefix-event probability formula under any law whose prefix marginal is `ν.toMeasure`. -/
theorem measureReal_prefixEvent_eq_sum [MeasurableSingletonClass S] {m : ℕ}
    {μ : Measure (ℕ → S)} {ν : PMF (Fin (m + 1) → S)}
    (hmap : μ.map (fun (ω : ℕ → S) (i : Fin (m + 1)) ↦ ω i.1) = ν.toMeasure)
    (E : (Fin (m + 1) → S) → Prop) [DecidablePred E] :
    μ.real {ω : ℕ → S | E (fun i : Fin (m + 1) ↦ ω i.1)} =
      (∑ w : Fin (m + 1) → S, if E w then ν w else 0).toReal := by
  let πm : (ℕ → S) → (Fin (m + 1) → S) := fun ω i ↦ ω i.1
  have hπm : Measurable πm := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hpre : {ω : ℕ → S | E (πm ω)} = πm ⁻¹' {w | E w} := rfl
  rw [hpre, ← map_measureReal_apply hπm MeasurableSet.of_discrete, hmap, Measure.real,
    PMF.toMeasure_apply_fintype]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : E w <;> simp [hw]

/-- Pushforward sum identity for `feedbackPrefixPMF` along `prefixCast`. -/
theorem sum_feedbackPrefixPMF_prefixCast [MeasurableSingletonClass S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S)
    {n k m : ℕ} (π : FeedbackPolicy S n) (hk : k ≤ m)
    (E : (Fin (k + 1) → S) → Prop) [DecidablePred E] :
    ∑ w : Fin (m + 1) → S,
        (if E (prefixCast w hk) then feedbackPrefixPMF G hG x₀ π m w else 0) =
      ∑ u : Fin (k + 1) → S, if E u then feedbackPrefixPMF G hG x₀ π k u else 0 := by
  classical
  have hcast : ∀ u : Fin (k + 1) → S, feedbackPrefixPMF G hG x₀ π k u =
      ∑ w : Fin (m + 1) → S,
        if u = prefixCast w hk then feedbackPrefixPMF G hG x₀ π m w else 0 := fun u ↦ by
    have hmap := feedbackPrefixPMF_map_castLE G hG x₀ π hk
    have happ := congrArg (fun ν : PMF (Fin (k + 1) → S) ↦ ν u) hmap
    rw [PMF.map_apply, tsum_fintype] at happ
    refine happ.symm.trans (Finset.sum_congr rfl fun w _ ↦ ?_)
    have heq : (fun i : Fin (k + 1) ↦ w (Fin.castLE (Nat.succ_le_succ hk) i)) =
        prefixCast w hk := rfl
    rw [heq]
    by_cases hw : u = prefixCast w hk <;> simp [hw]
  simp_rw [hcast]
  trans ∑ u : Fin (k + 1) → S, ∑ w : Fin (m + 1) → S,
      if E u ∧ u = prefixCast w hk then feedbackPrefixPMF G hG x₀ π m w else 0
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hE : E (prefixCast w hk)
    · rw [Finset.sum_eq_single (prefixCast w hk)]
      · simp [hE]
      · intro u _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hE, ↓reduceIte]
      refine (Finset.sum_eq_zero fun u _ ↦ ?_).symm
      by_cases hu : u = prefixCast w hk
      · subst hu; simp [hE]
      · simp [hu]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hE : E u <;> simp [hE]

/-- Disjoint first-hitting-time equivalence: if `π₁` and `π₂` agree before the first index `s ≤ d`
where `bad s` occurs (under `P₀`), they assign the same total probability to `P₀ ∧ ∃ s ≤ d, bad s`.
-/
theorem sum_feedbackPrefixPMF_eq_of_agree_before_hit [MeasurableSingletonClass S]
    (G : ProbabilityMeasure S → Matrix S S ℝ) (hG : ∀ m, IsStochasticMatrix (G m)) (x₀ : S)
    {n₁ n₂ m₀ d : ℕ} (π₁ : FeedbackPolicy S n₁) (π₂ : FeedbackPolicy S n₂)
    (P₀ : (Fin (m₀ + 1) → S) → Prop)
    (bad : (s : ℕ) → s ≤ d → (Fin (m₀ + s + 1) → S) → Prop)
    [DecidablePred (fun w : Fin (m₀ + d + 1) → S ↦
      P₀ (prefixCast w (Nat.le_add_right m₀ d)) ∧
        ∃ s : Fin (d + 1), bad s.1 (Nat.lt_succ_iff.mp s.2) (prefixCast w (by omega)))]
    (hagree : ∀ (s : ℕ) (hs : s ≤ d) (u : Fin (m₀ + s + 1) → S),
      P₀ (prefixCast u (Nat.le_add_right m₀ s)) →
      (∀ (s' : ℕ) (hs' : s' < s),
        ¬ bad s' (hs'.le.trans hs) (prefixCast u (by omega))) →
      ∀ (k : ℕ) (hk : k < m₀ + s),
        feedbackStepProb G hG π₁ k (prefixCast u hk.le) =
          feedbackStepProb G hG π₂ k (prefixCast u hk.le)) :
    ∑ w : Fin (m₀ + d + 1) → S,
        (if P₀ (prefixCast w (Nat.le_add_right m₀ d)) ∧
            ∃ s : Fin (d + 1), bad s.1 (Nat.lt_succ_iff.mp s.2)
              (prefixCast w (by omega)) then
          feedbackPrefixPMF G hG x₀ π₁ (m₀ + d) w else 0) =
      ∑ w : Fin (m₀ + d + 1) → S,
        (if P₀ (prefixCast w (Nat.le_add_right m₀ d)) ∧
            ∃ s : Fin (d + 1), bad s.1 (Nat.lt_succ_iff.mp s.2)
              (prefixCast w (by omega)) then
          feedbackPrefixPMF G hG x₀ π₂ (m₀ + d) w else 0) := by
  classical
  let firstHit (s : Fin (d + 1)) (u : Fin (m₀ + s.1 + 1) → S) : Prop :=
    P₀ (prefixCast u (Nat.le_add_right m₀ s.1)) ∧
      (∀ (s' : ℕ) (hs' : s' < s.1), ¬ bad s' (by omega) (prefixCast u (by omega))) ∧
      bad s.1 (Nat.lt_succ_iff.mp s.2) u
  have hdecomp : ∀ {n' : ℕ} (π' : FeedbackPolicy S n'),
      ∑ w : Fin (m₀ + d + 1) → S,
          (if P₀ (prefixCast w (Nat.le_add_right m₀ d)) ∧
              ∃ s : Fin (d + 1), bad s.1 (Nat.lt_succ_iff.mp s.2)
                (prefixCast w (by omega)) then
            feedbackPrefixPMF G hG x₀ π' (m₀ + d) w else 0) =
        ∑ s : Fin (d + 1), ∑ u : Fin (m₀ + s.1 + 1) → S,
          if firstHit s u then feedbackPrefixPMF G hG x₀ π' (m₀ + s.1) u else 0 := fun π' ↦ by
    have hpull : ∀ s : Fin (d + 1),
        (∑ u : Fin (m₀ + s.1 + 1) → S,
          if firstHit s u then feedbackPrefixPMF G hG x₀ π' (m₀ + s.1) u else 0) =
        ∑ w : Fin (m₀ + d + 1) → S,
          if firstHit s (prefixCast w (by omega : m₀ + s.1 ≤ m₀ + d)) then
            feedbackPrefixPMF G hG x₀ π' (m₀ + d) w else 0 := fun s ↦
      (sum_feedbackPrefixPMF_prefixCast G hG x₀ π' (by omega : m₀ + s.1 ≤ m₀ + d)
        (firstHit s)).symm
    simp_rw [hpull]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hE : P₀ (prefixCast w (Nat.le_add_right m₀ d)) ∧
        ∃ s : Fin (d + 1), bad s.1 (Nat.lt_succ_iff.mp s.2) (prefixCast w (by omega))
    · simp only [hE]
      have hex : ∃ s : ℕ, ∃ hs : s ≤ d, bad s hs (prefixCast w (by omega)) := by
        obtain ⟨s, hs⟩ := hE.2; exact ⟨s.1, Nat.lt_succ_iff.mp s.2, hs⟩
      let s₀ : ℕ := Nat.find hex
      have hs₀_spec := Nat.find_spec hex
      have hs₀_lt : s₀ < d + 1 := Nat.lt_succ_of_le hs₀_spec.1
      rw [Finset.sum_eq_single ⟨s₀, hs₀_lt⟩]
      · have hhit : firstHit ⟨s₀, hs₀_lt⟩ (prefixCast w (by omega)) :=
          ⟨hE.1, fun s' hs' hbad ↦ Nat.find_min hex hs' ⟨hs'.le.trans hs₀_spec.1, hbad⟩, hs₀_spec.2⟩
        simp [hhit]
      · intro s _ hne
        have hnot : ¬ firstHit s (prefixCast w (by omega)) := by
          rintro ⟨_, hmin, hbad⟩
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · exact Nat.find_min hex hlt ⟨Nat.lt_succ_iff.mp s.2, hbad⟩
          · exact hmin s₀ hlt hs₀_spec.2
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hE, ↓reduceIte]
      refine (Finset.sum_eq_zero fun s _ ↦ ?_).symm
      have hnot : ¬ firstHit s (prefixCast w (by omega)) := fun ⟨hP, _, hbad⟩ ↦ hE ⟨hP, ⟨s, hbad⟩⟩
      simp [hnot]
  rw [hdecomp π₁, hdecomp π₂]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hhit : firstHit s u
  · simp only [hhit, ↓reduceIte]
    exact feedbackPrefixPMF_eq_of_agree G hG x₀ π₁ π₂ u
      (hagree s.1 (Nat.lt_succ_iff.mp s.2) u hhit.1 hhit.2.1)
  · simp [hhit]

/-- Bound on L1 distance between full empirical measure `L^{s+1}` and tail empirical measure
starting at `t₀ ≤ s`: $\|L^{s+1} - L^{\text{tail}}\| \le 2 t_0 / (s + 1)$. -/
theorem l1Dist_empiricalMeasure_tail_le [MeasurableSingletonClass S] (ω : ℕ → S) {t₀ s : ℕ}
    (ht : t₀ ≤ s) :
    l1Dist (empiricalMeasure ω s) (empiricalMeasure (fun i ↦ ω (t₀ + i)) (s - t₀)) ≤
      2 * (t₀ : ℝ) / ((s : ℝ) + 1) := by
  classical
  let m : ℕ := s - t₀ + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hsm : (s : ℝ) + 1 = (t₀ : ℝ) + (m : ℝ) := by
    have : s + 1 = t₀ + m := by omega
    exact_mod_cast this
  let A_cnt : S → ℝ := fun x ↦ ∑ r ∈ Finset.range t₀, ({x} : Set S).indicator 1 (ω r)
  let B_cnt : S → ℝ := fun x ↦ ∑ r ∈ Finset.range m, ({x} : Set S).indicator 1 (ω (t₀ + r))
  have hA_nn : ∀ x, 0 ≤ A_cnt x :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hB_nn : ∀ x, 0 ≤ B_cnt x :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hA_sum : ∑ x : S, A_cnt x = (t₀ : ℝ) := by dsimp [A_cnt]; rw [Finset.sum_comm]; simp
  have hB_sum : ∑ x : S, B_cnt x = (m : ℝ) := by dsimp [B_cnt]; rw [Finset.sum_comm]; simp
  have hsplit : ∀ x : S,
      ∑ r ∈ Finset.range (s + 1), ({x} : Set S).indicator 1 (ω r) = A_cnt x + B_cnt x := fun x ↦ by
    have hEq : s + 1 = t₀ + m := by omega
    rw [hEq, Finset.sum_range_add]
  have hdiff : ∀ x : S,
      |probMass (empiricalMeasure ω s) x -
        probMass (empiricalMeasure (fun i ↦ ω (t₀ + i)) (s - t₀)) x| ≤
      A_cnt x / ((s : ℝ) + 1) + (t₀ : ℝ) * B_cnt x / ((m : ℝ) * ((s : ℝ) + 1)) := fun x ↦ by
    rw [probMass_empiricalMeasure, probMass_empiricalMeasure, hsplit x]
    change |(((s + 1 : ℕ) : ℝ))⁻¹ * (A_cnt x + B_cnt x) - (((m : ℕ) : ℝ))⁻¹ * B_cnt x| ≤ _
    have halg : (((s + 1 : ℕ) : ℝ))⁻¹ * (A_cnt x + B_cnt x) - ((m : ℝ))⁻¹ * B_cnt x =
        A_cnt x / ((s : ℝ) + 1) - (t₀ : ℝ) * B_cnt x / ((m : ℝ) * ((s : ℝ) + 1)) := by
      push_cast; field_simp [hs1.ne', hm_pos.ne']; rw [hsm]; ring
    rw [halg]
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (div_nonneg (hA_nn x) hs1.le),
        abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg t₀) (hB_nn x))
          (mul_pos hm_pos hs1).le)])
  calc l1Dist (empiricalMeasure ω s) (empiricalMeasure (fun i ↦ ω (t₀ + i)) (s - t₀))
      ≤ ∑ x : S, (A_cnt x / ((s : ℝ) + 1) +
          (t₀ : ℝ) * B_cnt x / ((m : ℝ) * ((s : ℝ) + 1))) :=
        Finset.sum_le_sum fun x _ ↦ hdiff x
    _ = (∑ x : S, A_cnt x) / ((s : ℝ) + 1) +
          (t₀ : ℝ) * (∑ x : S, B_cnt x) / ((m : ℝ) * ((s : ℝ) + 1)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum]
    _ = 2 * (t₀ : ℝ) / ((s : ℝ) + 1) := by
        rw [hA_sum, hB_sum]; field_simp [hs1.ne', hm_pos.ne']; ring

omit [Fintype S] in
/-- Coordinate retention lower bound on empirical measures: for `a ≤ k`,
`((a + 1) / (k + 1)) * probMass (empiricalMeasure ω a) x ≤ probMass (empiricalMeasure ω k) x`. -/
theorem probMass_empiricalMeasure_ge_ratio [MeasurableSingletonClass S] (ω : ℕ → S) {a k : ℕ}
    (hak : a ≤ k) (x : S) :
    (((a : ℝ) + 1) / ((k : ℝ) + 1)) * probMass (empiricalMeasure ω a) x ≤
      probMass (empiricalMeasure ω k) x := by
  rw [probMass_empiricalMeasure, probMass_empiricalMeasure]
  have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsum : ∑ i ∈ Finset.range (a + 1), ({x} : Set S).indicator (1 : S → ℝ) (ω i) ≤
      ∑ i ∈ Finset.range (k + 1), ({x} : Set S).indicator (1 : S → ℝ) (ω i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hak 1))
      fun _ _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hsimp : (((a : ℝ) + 1) / ((k : ℝ) + 1)) * ((((a + 1 : ℕ) : ℝ))⁻¹ *
      ∑ i ∈ Finset.range (a + 1), ({x} : Set S).indicator (1 : S → ℝ) (ω i)) =
      (((k + 1 : ℕ) : ℝ))⁻¹ *
        ∑ i ∈ Finset.range (a + 1), ({x} : Set S).indicator (1 : S → ℝ) (ω i) := by
    push_cast; field_simp [ha1.ne', hk1.ne']
  rw [hsimp]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))

end PrefixAndMarkovAlgebra

/-! ### 3. Subdivided Piecewise-Constant Grid -/

section SubdividedControlSection

variable {S : Type*} [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]
  {G : ProbabilityMeasure S → Matrix S S ℝ} {hG : ∀ m, IsStochasticMatrix (G m)}
  {A : Matrix S S ℝ} {F : ProbabilityMeasure S → ℝ} {ε : ℝ}

/-- Refined uniform subdivision of `pc : PiecewiseConstantNearOptimalControl` into blocks of length
`cSub ≤ min (1 / 2) pc.κ₃`, so that `pc.η3` remains constant on every refined sub-block and
`exp (cSub - ε₀) + ε₀ ≤ 2 + cSub`. -/
structure SubdividedControl (pc : PiecewiseConstantNearOptimalControl G hG A F ε) where
  /-- Subdivision factor `max 1 ⌈2 κ₃⌉ ≥ 1`. -/
  subdivCount : ℕ
  /-- Refined block width `cSub = κ₃ / subdivCount ∈ (0, min (1/2) κ₃]`. -/
  cSub : ℝ
  /-- Number of complete refined blocks `⌊T / cSub⌋ ≥ 2`. -/
  l0Sub : ℕ
  /-- Final remainder length `T - l0Sub * cSub ∈ [0, cSub)`. -/
  remT : ℝ
  /-- Index of the final active block (`l0Sub` if `remT > 0`, else `l0Sub - 1`). -/
  lMax : ℕ
  /-- Minimum positive block length (`remT` if `remT > 0`, else `cSub`). -/
  minBlockLen : ℝ
  hone_le_subdivCount : 1 ≤ subdivCount
  h2κ_le_subdivCount : 2 * pc.κ₃ ≤ (subdivCount : ℝ)
  hcSub_eq : cSub = pc.κ₃ / (subdivCount : ℝ)
  hl0Sub_eq : l0Sub = Nat.floor (pc.T * cSub⁻¹)
  hremT_eq : remT = pc.T - (l0Sub : ℝ) * cSub
  hlMax_eq : lMax = if 0 < remT then l0Sub else l0Sub - 1
  hminBlockLen_eq : minBlockLen = if 0 < remT then remT else cSub

namespace SubdividedControl

/-- Canonical subdivision of a `PiecewiseConstantNearOptimalControl`. -/
noncomputable def ofControl (pc : PiecewiseConstantNearOptimalControl G hG A F ε) :
    SubdividedControl pc :=
  ⟨max 1 (Nat.ceil (2 * pc.κ₃)),
    pc.κ₃ / ((max 1 (Nat.ceil (2 * pc.κ₃)) : ℕ) : ℝ),
    Nat.floor (pc.T * (pc.κ₃ / ((max 1 (Nat.ceil (2 * pc.κ₃)) : ℕ) : ℝ))⁻¹),
    pc.T - ((Nat.floor (pc.T * (pc.κ₃ / ((max 1 (Nat.ceil (2 * pc.κ₃)) : ℕ) : ℝ))⁻¹) : ℕ) : ℝ) *
      (pc.κ₃ / ((max 1 (Nat.ceil (2 * pc.κ₃)) : ℕ) : ℝ)),
    if 0 < pc.T - ((Nat.floor (pc.T * (pc.κ₃ / ((max 1 (Nat.ceil (2 * pc.κ₃)) : ℕ) : ℝ))⁻¹) :
        ℕ) : ℝ) * (pc.κ₃ / ((max 1 (Nat.ceil (2 * pc.κ₃)) : ℕ) : ℝ))
      then Nat.floor (pc.T * (pc.κ₃ / ((max 1 (Nat.ceil (2 * pc.κ₃)) : ℕ) : ℝ))⁻¹)
      else Nat.floor (pc.T * (pc.κ₃ / ((max 1 (Nat.ceil (2 * pc.κ₃)) : ℕ) : ℝ))⁻¹) - 1,
    if 0 < pc.T - ((Nat.floor (pc.T * (pc.κ₃ / ((max 1 (Nat.ceil (2 * pc.κ₃)) : ℕ) : ℝ))⁻¹) :
        ℕ) : ℝ) * (pc.κ₃ / ((max 1 (Nat.ceil (2 * pc.κ₃)) : ℕ) : ℝ))
      then pc.T - ((Nat.floor (pc.T * (pc.κ₃ / ((max 1 (Nat.ceil (2 * pc.κ₃)) : ℕ) : ℝ))⁻¹) :
        ℕ) : ℝ) * (pc.κ₃ / ((max 1 (Nat.ceil (2 * pc.κ₃)) : ℕ) : ℝ))
      else pc.κ₃ / ((max 1 (Nat.ceil (2 * pc.κ₃)) : ℕ) : ℝ),
    le_max_left 1 _,
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (2 * pc.κ₃))),
    rfl, rfl, rfl, rfl, rfl⟩

variable {pc : PiecewiseConstantNearOptimalControl G hG A F ε} (sub : SubdividedControl pc)

theorem one_le_subdivCount : 1 ≤ sub.subdivCount :=
  sub.hone_le_subdivCount

theorem cSub_pos : 0 < sub.cSub := by
  rw [sub.hcSub_eq]; exact div_pos pc.hκ₃_pos (Nat.cast_pos.mpr sub.one_le_subdivCount)

theorem cSub_le_half : sub.cSub ≤ 1 / 2 := by
  rw [sub.hcSub_eq, div_le_div_iff₀ (Nat.cast_pos.mpr sub.one_le_subdivCount) (by positivity)]
  linarith [sub.h2κ_le_subdivCount]

theorem cSub_le_κ₃ : sub.cSub ≤ pc.κ₃ := by
  rw [sub.hcSub_eq]
  exact div_le_self pc.hκ₃_pos.le (by exact_mod_cast sub.one_le_subdivCount)

theorem two_le_l0Sub : 2 ≤ sub.l0Sub := by
  rw [sub.hl0Sub_eq]
  refine Nat.le_floor ?_
  have hinv : (2 : ℝ) ≤ sub.cSub⁻¹ := by
    rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ sub.cSub_pos sub.cSub_le_half
  nlinarith [pc.hT_ge1]

theorem l0_mul_subdivCount_le_l0Sub : pc.l₀ * sub.subdivCount ≤ sub.l0Sub := by
  rw [sub.hl0Sub_eq]
  refine Nat.le_floor ?_
  have hT0 : 0 ≤ pc.T := le_trans zero_le_one pc.hT_ge1
  have hl0_le : (pc.l₀ : ℝ) ≤ pc.T * pc.κ₃⁻¹ := by
    rw [pc.hl₀_def]; exact Nat.floor_le (mul_nonneg hT0 (inv_nonneg.mpr pc.hκ₃_pos.le))
  have hsub_pos : (0 : ℝ) < (sub.subdivCount : ℝ) := Nat.cast_pos.mpr sub.one_le_subdivCount
  have hcSub_inv : sub.cSub⁻¹ = pc.κ₃⁻¹ * (sub.subdivCount : ℝ) := by
    rw [sub.hcSub_eq, inv_div, div_eq_mul_inv, mul_comm]
  rw [Nat.cast_mul, hcSub_inv, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl0_le hsub_pos.le

theorem remT_nonneg : 0 ≤ sub.remT := by
  rw [sub.hremT_eq, sub_nonneg, sub.hl0Sub_eq]
  have hT0 : 0 ≤ pc.T := le_trans zero_le_one pc.hT_ge1
  have h := Nat.floor_le (mul_nonneg hT0 (inv_nonneg.mpr sub.cSub_pos.le))
  have := mul_le_mul_of_nonneg_right h sub.cSub_pos.le
  rwa [inv_mul_cancel_right₀ sub.cSub_pos.ne'] at this

theorem remT_lt_cSub : sub.remT < sub.cSub := by
  rw [sub.hremT_eq, sub.hl0Sub_eq]
  have h := Nat.lt_floor_add_one (pc.T * sub.cSub⁻¹)
  have := mul_lt_mul_of_pos_right h sub.cSub_pos
  rw [inv_mul_cancel_right₀ sub.cSub_pos.ne', add_mul, one_mul] at this
  linarith

theorem one_le_lMax : 1 ≤ sub.lMax := by
  rw [sub.hlMax_eq]; have := sub.two_le_l0Sub; split_ifs <;> omega

theorem lMax_le_l0Sub : sub.lMax ≤ sub.l0Sub := by
  rw [sub.hlMax_eq]; split_ifs <;> omega

theorem minBlockLen_pos : 0 < sub.minBlockLen := by
  rw [sub.hminBlockLen_eq]; split_ifs with h
  · exact h
  · exact sub.cSub_pos

theorem minBlockLen_le_cSub : sub.minBlockLen ≤ sub.cSub := by
  rw [sub.hminBlockLen_eq]; split_ifs
  · exact sub.remT_lt_cSub.le
  · exact le_rfl

theorem T_sub_lMax_mul_cSub : pc.T - (sub.lMax : ℝ) * sub.cSub = sub.minBlockLen := by
  rw [sub.hlMax_eq, sub.hminBlockLen_eq]
  split_ifs with h
  · exact sub.hremT_eq.symm
  · have hrem0 : sub.remT = 0 := le_antisymm (not_lt.mp h) sub.remT_nonneg
    have hT : pc.T = (sub.l0Sub : ℝ) * sub.cSub := by linarith [sub.hremT_eq]
    rw [hT, Nat.cast_sub (le_trans (by norm_num) sub.two_le_l0Sub), Nat.cast_one]
    ring

/-- Right endpoint of refined block `j`: `(j + 1) * cSub` for `j < lMax` and `pc.T` for `j = lMax`.
-/
def blockEnd (j : Fin (sub.lMax + 1)) : ℝ :=
  if j.1 < sub.lMax then ((j.1 : ℝ) + 1) * sub.cSub else pc.T

theorem blockEnd_le_succ_mul_cSub (j : Fin (sub.lMax + 1)) :
    sub.blockEnd j ≤ ((j.1 : ℝ) + 1) * sub.cSub := by
  dsimp only [blockEnd]; split_ifs with hj
  · exact le_rfl
  · have hj_eq : j.1 = sub.lMax := by omega
    rw [hj_eq]
    linarith [sub.T_sub_lMax_mul_cSub, sub.minBlockLen_le_cSub]

theorem blockEnd_le_T (j : Fin (sub.lMax + 1)) : sub.blockEnd j ≤ pc.T := by
  dsimp only [blockEnd]; split_ifs with hj
  · have hj1 : (j.1 : ℝ) + 1 ≤ (sub.lMax : ℝ) := by exact_mod_cast hj
    have h1 := mul_le_mul_of_nonneg_right hj1 sub.cSub_pos.le
    linarith [sub.T_sub_lMax_mul_cSub, sub.minBlockLen_pos]
  · exact le_rfl

/-- `pc.η3` is constant on every refined sub-block `[j * cSub, blockEnd j)`. -/
theorem eta3_const_subblock (j : Fin (sub.lMax + 1)) {s : ℝ}
    (hs : s ∈ Set.Ico ((j.1 : ℝ) * sub.cSub) (sub.blockEnd j)) :
    pc.η3 s = pc.η3 ((j.1 : ℝ) * sub.cSub) := by
  have hm_pos : 0 < sub.subdivCount := sub.one_le_subdivCount
  let q : ℕ := j.1 / sub.subdivCount
  let r : ℕ := j.1 % sub.subdivCount
  have hj_div : j.1 = sub.subdivCount * q + r := (Nat.div_add_mod j.1 sub.subdivCount).symm
  have hr_lt : r < sub.subdivCount := Nat.mod_lt j.1 hm_pos
  have hm_cSub : (sub.subdivCount : ℝ) * sub.cSub = pc.κ₃ := by
    rw [sub.hcSub_eq]; exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
  have hj_left : (q : ℝ) * pc.κ₃ ≤ (j.1 : ℝ) * sub.cSub := by
    rw [hj_div, Nat.cast_add, Nat.cast_mul, add_mul, mul_comm (sub.subdivCount : ℝ), mul_assoc,
      hm_cSub]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) sub.cSub_pos.le]
  have hj_right : ((j.1 : ℝ) + 1) * sub.cSub ≤ ((q : ℝ) + 1) * pc.κ₃ := by
    rw [hj_div, Nat.cast_add, Nat.cast_mul]
    have hr1 : (r : ℝ) + 1 ≤ (sub.subdivCount : ℝ) := by exact_mod_cast hr_lt
    have hmul : ((r : ℝ) + 1) * sub.cSub ≤ (sub.subdivCount : ℝ) * sub.cSub :=
      mul_le_mul_of_nonneg_right hr1 sub.cSub_pos.le
    nlinarith [hm_cSub]
  by_cases hq : q < pc.l₀
  · have hs_mem : s ∈ Set.Ico ((q : ℝ) * pc.κ₃) (((q : ℝ) + 1) * pc.κ₃) :=
      ⟨hj_left.trans hs.1, hs.2.trans_le ((sub.blockEnd_le_succ_mul_cSub j).trans hj_right)⟩
    have hj_mem : (j.1 : ℝ) * sub.cSub ∈ Set.Ico ((q : ℝ) * pc.κ₃) (((q : ℝ) + 1) * pc.κ₃) :=
      ⟨hj_left, lt_of_lt_of_le (by linarith [sub.cSub_pos]) hj_right⟩
    rw [pc.hη3_const_block q hq s hs_mem, pc.hη3_const_block q hq _ hj_mem]
  · have hl0_le : (pc.l₀ : ℝ) * pc.κ₃ ≤ (q : ℝ) * pc.κ₃ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.mp hq) pc.hκ₃_pos.le
    have hs_mem : s ∈ Set.Icc ((pc.l₀ : ℝ) * pc.κ₃) pc.T :=
      ⟨hl0_le.trans (hj_left.trans hs.1), hs.2.le.trans (sub.blockEnd_le_T j)⟩
    have hj_mem : (j.1 : ℝ) * sub.cSub ∈ Set.Icc ((pc.l₀ : ℝ) * pc.κ₃) pc.T :=
      ⟨hl0_le.trans hj_left, (hs.1.trans hs.2.le).trans (sub.blockEnd_le_T j)⟩
    rw [pc.hη3_const_tail s hs_mem, pc.hη3_const_tail _ hj_mem]

/-- `pc.η3` is constant on the final tail `[l0Sub * cSub, pc.T]`. -/
theorem eta3_const_subtail {s : ℝ} (hs : s ∈ Set.Icc ((sub.l0Sub : ℝ) * sub.cSub) pc.T) :
    pc.η3 s = pc.η3 ((sub.l0Sub : ℝ) * sub.cSub) := by
  have hm_cSub : (sub.subdivCount : ℝ) * sub.cSub = pc.κ₃ := by
    rw [sub.hcSub_eq]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp sub.one_le_subdivCount))
  have hl0_le : (pc.l₀ : ℝ) * pc.κ₃ ≤ (sub.l0Sub : ℝ) * sub.cSub := by
    rw [← hm_cSub, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast sub.l0_mul_subdivCount_le_l0Sub) sub.cSub_pos.le
  rw [pc.hη3_const_tail s ⟨hl0_le.trans hs.1, hs.2⟩,
    pc.hη3_const_tail _ ⟨hl0_le, hs.1.trans hs.2⟩]

/-- Joint pair distribution `β^j = η^3(j * cSub)` on refined block `j`. -/
noncomputable def blockBeta (j : Fin (sub.lMax + 1)) : ProbabilityMeasure (S × S) :=
  pc.η3 ((j.1 : ℝ) * sub.cSub)

/-- Disintegrated transition matrix `β^j_{2|1}` on refined block `j`. -/
noncomputable def blockTrans (j : Fin (sub.lMax + 1)) : Matrix S S ℝ :=
  disintegrateMatrix (sub.blockBeta j)

theorem delta_le_probMass_fstProb_blockBeta (j : Fin (sub.lMax + 1)) (x : S) :
    pc.δ ≤ probMass (fstProb (sub.blockBeta j)) x :=
  delta_le_probMass_fstProb_eta3 pc ((j.1 : ℝ) * sub.cSub) x

theorem isStochasticMatrix_blockTrans (j : Fin (sub.lMax + 1)) :
    IsStochasticMatrix (sub.blockTrans j) :=
  isStochasticMatrix_disintegrateMatrix (sub.blockBeta j)

theorem isStationaryMeasure_blockTrans (j : Fin (sub.lMax + 1)) :
    IsStationaryMeasure (sub.blockTrans j) (probMass (fstProb (sub.blockBeta j))) :=
  isStationaryMeasure_disintegrateMatrix (pc.hη3_bal ((j.1 : ℝ) * sub.cSub))

theorem blockTrans_eq_zero_iff (j : Fin (sub.lMax + 1)) (x y : S) :
    sub.blockTrans j x y = 0 ↔ (x, y) ∉ posSupport A := by
  have hfst : 0 < probMass (fstProb (sub.blockBeta j)) x :=
    lt_of_lt_of_le pc.hδ_pos (sub.delta_le_probMass_fstProb_blockBeta j x)
  rw [blockTrans, disintegrateMatrix_apply, probMass_disintegrateRow_of_pos hfst]
  by_cases hmem : (x, y) ∈ posSupport A
  · have hpos : 0 < probMass (sub.blockBeta j) (x, y) :=
      lt_of_lt_of_le pc.hδ_pos (pc.hη3_low _ (x, y) hmem)
    exact ⟨fun h ↦ absurd h (div_pos hpos hfst).ne', fun h ↦ absurd hmem h⟩
  · exact ⟨fun _ ↦ hmem, fun _ ↦ by rw [blockBeta, pc.hη3_supp _ (x, y) hmem, zero_div]⟩

theorem isIrreducible_blockTrans (j : Fin (sub.lMax + 1)) :
    (sub.blockTrans j).IsIrreducible :=
  isIrreducible_of_pos_imp_pos pc.hQ_irr (sub.isStochasticMatrix_blockTrans j).nonneg
    fun x y hQpos ↦ by
      have hmem : (x, y) ∈ posSupport A := by
        by_contra hnot; exact hQpos.ne' ((pc.hQ_zero x y).mpr hnot)
      have hne : sub.blockTrans j x y ≠ 0 :=
        mt (sub.blockTrans_eq_zero_iff j x y).mp (not_not.mpr hmem)
      exact lt_of_le_of_ne ((sub.isStochasticMatrix_blockTrans j).nonneg x y) hne.symm

theorem eq_fstProb_blockBeta_of_stationary (j : Fin (sub.lMax + 1)) {μ : ProbabilityMeasure S}
    (hμ : IsStationaryMeasure (sub.blockTrans j) (probMass μ)) :
    μ = fstProb (sub.blockBeta j) :=
  eq_of_isStationaryMeasure_of_isIrreducible (sub.isIrreducible_blockTrans j)
    (fun x ↦ lt_of_lt_of_le pc.hδ_pos (sub.delta_le_probMass_fstProb_blockBeta j x))
    (sub.isStationaryMeasure_blockTrans j) hμ

end SubdividedControl
end SubdividedControlSection

/-! ### 4. Section 6.1 Parameter Bundle and Existence -/

section ParameterBundle

variable {S : Type*} [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

omit [Nonempty S] in
/-- Transfer of `HasEmpiricalNondegeneracy` from any realization `(P, X)` of a self-interacting
Markov chain to its canonical law `simcCanonicalLaw G hG x₀`. -/
private theorem hasEmpiricalNondegeneracy_simcCanonicalLaw_of_isSelfInteractingChain {Ω : Type*}
    [MeasurableSpace Ω] {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {x₀ : S} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → S} (hX : IsSelfInteractingChain G x₀ P X)
    (hnd : HasEmpiricalNondegeneracy P X) :
    HasEmpiricalNondegeneracy (simcCanonicalLaw G hG x₀) (fun n ω ↦ ω n) := by
  intro x
  let A_can : ℕ → Set (ℕ → S) := fun n ↦ {ω | 0 < probMass (empiricalMeasure ω n) x}
  let A_X : ℕ → Set Ω := fun n ↦ {ω | 0 < probMass (empiricalMeasure (fun i ↦ X i ω) n) x}
  have hmono_fn : ∀ (f : ℕ → S) {m n : ℕ}, m ≤ n →
      0 < probMass (empiricalMeasure f m) x → 0 < probMass (empiricalMeasure f n) x := by
    intro f m n hmn hm
    rw [probMass_empiricalMeasure] at hm ⊢
    obtain ⟨i, hi, hipos⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _).mp
      ((mul_pos_iff_of_pos_left (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m)))).mp hm)
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
      (Finset.sum_pos' (fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        ⟨i, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) (by omega)), hipos⟩)
  have hmeas_set : MeasurableSet {m : ProbabilityMeasure S | 0 < probMass m x} :=
    ((measurable_iff_forall_probMass.mp measurable_id) x) measurableSet_Ioi
  have heq_n : ∀ n : ℕ, simcCanonicalLaw G hG x₀ (A_can n) = P (A_X n) := fun n ↦ by
    have h1 := map_empiricalMeasure_eq_of_isSelfInteractingChain hG hX n
    have h2 := map_empiricalMeasure_eq_of_isSelfInteractingChain hG
      (isSelfInteractingChain_canonical G hG x₀) n
    have hmeas1 : Measurable (fun ω : ℕ → S ↦ empiricalMeasure ω n) :=
      measurable_empiricalMeasure n fun i _ ↦ measurable_pi_apply i
    have hmeas2 : Measurable (fun ω : Ω ↦ empiricalMeasure (fun i ↦ X i ω) n) :=
      measurable_empiricalMeasure n fun i _ ↦ hX.measurable_step i
    have hmap := congrArg (fun μ : Measure (ProbabilityMeasure S) ↦
      μ {m : ProbabilityMeasure S | 0 < probMass m x}) (h2.trans h1.symm)
    simpa [Measure.map_apply hmeas1 hmeas_set, Measure.map_apply hmeas2 hmeas_set, A_can, A_X]
      using hmap
  have hU_can : {ω : ℕ → S | ∃ n : ℕ, 0 < probMass (empiricalMeasure ω n) x} =
      ⋃ n : ℕ, A_can n := by ext ω; simp [A_can]
  have hU_X : {ω : Ω | ∃ n : ℕ, 0 < probMass (empiricalMeasure (fun i ↦ X i ω) n) x} =
      ⋃ n : ℕ, A_X n := by ext ω; simp [A_X]
  have ht1 := tendsto_measure_iUnion_atTop (μ := simcCanonicalLaw G hG x₀) (s := A_can)
    (fun _ _ hmn ω h ↦ hmono_fn ω hmn h)
  have ht2 := tendsto_measure_iUnion_atTop (μ := P) (s := A_X)
    (fun _ _ hmn ω h ↦ hmono_fn (fun i ↦ X i ω) hmn h)
  rw [← hU_can] at ht1; rw [← hU_X, hnd x] at ht2
  exact tendsto_nhds_unique ht1 (ht2.congr fun n ↦ (heq_n n).symm)

/-- Complete parameter and threshold bundle for Construction 6.1 (`main.tex:1629-1745`). -/
structure ControlledConstructionParams (G : ProbabilityMeasure S → Matrix S S ℝ)
    (hG : ∀ m, IsStochasticMatrix (G m)) (A : Matrix S S ℝ) (x₀ : S)
    (F : ProbabilityMeasure S → ℝ) (ε L_F : ℝ) (hLF : 0 < L_F)
    (hFLip : ∀ m₁ m₂, |F m₁ - F m₂| ≤ L_F * l1Dist m₁ m₂) where
  /-- Underlying piecewise-constant near-optimal control and stationary marginals. -/
  pc : PiecewiseConstantNearOptimalControl G hG A F ε
  /-- Uniformly subdivided block grid of width `cSub ≤ min (1/2) pc.κ₃`. -/
  sub : SubdividedControl pc
  hCompat : IsCompatibleAdjacency G A
  /-- Lower transition-density floor `δ₁ = δ * δ₀^A / 8`. -/
  δ₁ : ℝ
  /-- Lipschitz constant `L_h = |S| / δ₁` for block-step relative-entropy cost. -/
  L_h : ℝ
  /-- Single-block path-error propagation factor `b₁_adj = 2 * (9 + cSub)`. -/
  b₁_adj : ℝ
  /-- Initial-block path-error propagation constant `d₁`. -/
  d₁ : ℝ
  /-- Recursive probability-inflation constant `d₂ = 6`. -/
  d₂ : ℝ
  /-- Cumulative path-error coefficient `d₃_adj` for `ε₀`. -/
  d₃_adj : ℝ
  /-- Cumulative exceptional-probability coefficient `d₄` for `ε₁`. -/
  d₄ : ℝ
  /-- Single-block KL cost error coefficient `A₁` for `ε₀`. -/
  A₁ : ℝ
  /-- Single-block KL cost error coefficient `B₁` for `ε₁`. -/
  B₁ : ℝ
  /-- Total exceptional-event KL cost penalty coefficient `C₁`. -/
  C₁ : ℝ
  /-- Small spatial tolerance parameter `ε₀`. -/
  ε₀ : ℝ
  /-- Small tail-probability tolerance parameter `ε₁`. -/
  ε₁ : ℝ
  /-- Positive lower floor `a_*` on early empirical occupancy probabilities. -/
  aStar : ℝ
  /-- Early stopping step threshold `r₁ ≥ 1` where empirical nondegeneracy holds up to `1 - ε₁`. -/
  r₁ : ℕ
  /-- Warm-up Markov mixing threshold `k₀ ≥ 1` under the stationary kernel `pc.Q`. -/
  k₀ : ℕ
  /-- Adjusted warm-up step threshold `k₁` past `r₁`. -/
  k₁ : ℕ
  /-- Uniform block mixing threshold `k_* ≥ 1` across all subdivided blocks `j`. -/
  kStar : ℕ
  /-- Asymptotic step threshold `n₁ ≥ 1` from which block index gaps and ratios hold. -/
  n₁ : ℕ
  hδ₁_eq : δ₁ = pc.δ * pc.δ₀_A / 8
  hLh_eq : L_h = (Fintype.card S : ℝ) * δ₁⁻¹
  hb₁_eq : b₁_adj = 2 * (9 + sub.cSub)
  hd₁_eq : d₁ = Real.exp sub.cSub * (12 + sub.cSub)
  hd₂_eq : d₂ = 6
  hd₃_eq : d₃_adj = d₁ + (sub.lMax : ℝ) * b₁_adj
  hd₄_eq : d₄ = (2 : ℝ) ^ sub.lMax * (3 + d₂)
  hA₁_eq : A₁ = |Real.log δ₁| + (3 + d₃_adj) * L_h
  hB₁_eq : B₁ = 2 * d₄ * L_h
  hC₁_eq : C₁ = |Real.log δ₁| * ((sub.lMax : ℝ) + 3) ^ 2
  hε₀_pos : 0 < ε₀
  hε₁_pos : 0 < ε₁
  hε₁_le_one : ε₁ ≤ 1
  hε₀_lt : ε₀ < min sub.minBlockLen (min sub.cSub (pc.δ / 16))
  hF_eps : L_F * (d₃_adj * ε₀ + 2 * d₄ * ε₁) ≤ ε
  hcost_eps : C₁ * ε₁ + ((sub.lMax : ℝ) + 1) * (A₁ * ε₀ + B₁ * ε₁) ≤ ε
  haStar_pos : 0 < aStar
  hr₁_ge1 : 1 ≤ r₁
  hr₁_bound : (simcCanonicalLaw G hG x₀).real {ω | ∀ k ∈ Finset.Icc 1 r₁,
      ∃ x : S, probMass (empiricalMeasure ω (k - 1)) x ≤ aStar} ≤ ε₁
  hk₀_ge1 : 1 ≤ k₀
  hk₀_gt : 4 / ε₀ < (k₀ : ℝ)
  hk₀_tail : ∀ y : S, (markovChainLaw (Measure.dirac y)
      (stochasticMatrixToKernel pc.Q pc.hQ_stoch)).real {ω | ∃ m ≥ k₀,
      ε₀ ≤ l1Dist (empiricalMeasure ω (m - 1)) pc.q} ≤ ε₁ / (Fintype.card S : ℝ)
  hk₁_eq : k₁ = k₀ + Nat.floor (4 * ((r₁ : ℝ) + 1) / ε₀) + 1
  hkStar_ge1 : 1 ≤ kStar
  hkStar_tail : ∀ (j : Fin (sub.lMax + 1)) (y : S),
    (markovChainLaw (Measure.dirac y) (stochasticMatrixToKernel (sub.blockTrans j)
      (sub.isStochasticMatrix_blockTrans j))).real {ω | ∃ m ≥ kStar,
      ε₀ ≤ l1Dist (empiricalMeasure ω m) (fstProb (sub.blockBeta j))} ≤
        (ε₁ / ((sub.lMax + 1 : ℕ) : ℝ)) / (Fintype.card S : ℝ)
  hkStar_exp : ∀ (j : Fin (sub.lMax + 1)) (x : S),
    ∫ ω, l1Dist (empiricalMeasure ω kStar) (fstProb (sub.blockBeta j))
      ∂markovChainLaw (Measure.dirac x) (stochasticMatrixToKernel (sub.blockTrans j)
        (sub.isStochasticMatrix_blockTrans j)) ≤ ε₀
  hn₁_ge1 : 1 ≤ n₁
  hn₁_T : ∀ n ≥ n₁, pc.T + 1 ≤ harmonicTime n
  hn₁_m0 : ∀ n ≥ n₁, r₁ + k₁ + 2 ≤ stepIndex (harmonicTime n - pc.T)
  hn₁_inv : ∀ n ≥ n₁, 4 / ((stepIndex (harmonicTime n - pc.T) : ℝ) + 1) ≤ ε₀
  hn₁_kStar_m0 : ∀ n ≥ n₁,
    4 * max (kStar : ℝ) (max sub.cSub 1) ≤ ε₀ * (stepIndex (harmonicTime n - pc.T) : ℝ)
  hn₁_gap1 : ∀ n ≥ n₁, ∀ j : Fin (sub.lMax + 1),
    kStar + 1 ≤ stepIndex (harmonicTime n - pc.T + (j.1 : ℝ) * sub.cSub + ε₀) -
      stepIndex (harmonicTime n - pc.T + (j.1 : ℝ) * sub.cSub)
  hn₁_gap2 : ∀ n ≥ n₁, ∀ j : Fin (sub.lMax + 1),
    kStar + 1 ≤ (if j.1 < sub.lMax
      then stepIndex (harmonicTime n - pc.T + ((j.1 : ℝ) + 1) * sub.cSub) else n) -
      stepIndex (harmonicTime n - pc.T + (j.1 : ℝ) * sub.cSub + ε₀)
  hn₁_ratio : ∀ n ≥ n₁, ∀ j : Fin (sub.lMax + 1),
    (((if j.1 < sub.lMax
        then stepIndex (harmonicTime n - pc.T + ((j.1 : ℝ) + 1) * sub.cSub) else n) : ℝ) + 1) /
      (stepIndex (harmonicTime n - pc.T + (j.1 : ℝ) * sub.cSub + ε₀) : ℝ) ≤ 2 + sub.cSub

/-- Existence of a `ControlledConstructionParams` bundle for any regular self-interacting model. -/
theorem exists_controlledConstructionParams {Ω : Type*} [MeasurableSpace Ω]
    {G : ProbabilityMeasure S → Matrix S S ℝ} {A : Matrix S S ℝ} {x₀ : S} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hreg : IsRegularSelfInteractingModel G A x₀ P X) {F : ProbabilityMeasure S → ℝ} {L_F : ℝ}
    (hLF : 0 < L_F) (hFLip : ∀ m₁ m₂, |F m₁ - F m₂| ≤ L_F * l1Dist m₁ m₂) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (ControlledConstructionParams G hreg.1 A x₀ F ε L_F hLF hFLip) := by
  classical
  have hG := hreg.1
  obtain ⟨pc⟩ := exists_piecewiseConstant_nearOptimal_control hG hreg.2.2.1 hreg.2.2.2.1
    hreg.2.2.2.2.1 hLF hFLip hε
  let sub := SubdividedControl.ofControl pc
  have hCompat : IsCompatibleAdjacency G A := hreg.2.2.2.1.2.2.1
  let δ₁ : ℝ := pc.δ * pc.δ₀_A / 8
  have hδ₁_pos : 0 < δ₁ := div_pos (mul_pos pc.hδ_pos pc.hδ₀A_pos) (by positivity)
  let L_h : ℝ := (Fintype.card S : ℝ) * δ₁⁻¹
  let b₁_adj : ℝ := 2 * (9 + sub.cSub)
  let d₁ : ℝ := Real.exp sub.cSub * (12 + sub.cSub)
  let d₂ : ℝ := 6
  let d₃_adj : ℝ := d₁ + (sub.lMax : ℝ) * b₁_adj
  let d₄ : ℝ := (2 : ℝ) ^ sub.lMax * (3 + d₂)
  let A₁ : ℝ := |Real.log δ₁| + (3 + d₃_adj) * L_h
  let B₁ : ℝ := 2 * d₄ * L_h
  let C₁ : ℝ := |Real.log δ₁| * ((sub.lMax : ℝ) + 3) ^ 2
  have hLh_nn : 0 ≤ L_h := by positivity
  have hb₁_pos : 0 < b₁_adj := by linarith [sub.cSub_pos]
  have hd₁_pos : 0 < d₁ := mul_pos (Real.exp_pos _) (by linarith [sub.cSub_pos])
  have hd₃_pos : 0 < d₃_adj := by positivity
  have hd₄_pos : 0 < d₄ := by positivity
  have hA₁_nn : 0 ≤ A₁ := by positivity
  have hB₁_nn : 0 ≤ B₁ := by positivity
  have hC₁_nn : 0 ≤ C₁ := by positivity
  let cap₀ : ℝ := min sub.minBlockLen (min sub.cSub (pc.δ / 16))
  have hcap₀_pos : 0 < cap₀ :=
    lt_min sub.minBlockLen_pos (lt_min sub.cSub_pos (div_pos pc.hδ_pos (by positivity)))
  let D₀ : ℝ := max (L_F * d₃_adj) (((sub.lMax : ℝ) + 1) * A₁) + 1
  let D₁ : ℝ := max (L_F * (2 * d₄)) (C₁ + ((sub.lMax : ℝ) + 1) * B₁) + 1
  have hD₀_pos : 0 < D₀ := by positivity
  have hD₁_pos : 0 < D₁ := by positivity
  let ε₀ : ℝ := min (cap₀ / 2) ((ε / 2) / D₀)
  let ε₁ : ℝ := min 1 ((ε / 2) / D₁)
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hcap₀_pos) (div_pos (half_pos hε) hD₀_pos)
  have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one (div_pos (half_pos hε) hD₁_pos)
  have hε₁_le_one : ε₁ ≤ 1 := min_le_left _ _
  have hε₀_lt : ε₀ < cap₀ := (min_le_left _ _).trans_lt (half_lt_self hcap₀_pos)
  have hε₀_D₀ : D₀ * ε₀ ≤ ε / 2 := by
    have h := (le_div_iff₀ hD₀_pos).mp (min_le_right (cap₀ / 2) ((ε / 2) / D₀))
    linarith
  have hε₁_D₁ : D₁ * ε₁ ≤ ε / 2 := by
    have h := (le_div_iff₀ hD₁_pos).mp (min_le_right 1 ((ε / 2) / D₁))
    linarith
  have hF_eps : L_F * (d₃_adj * ε₀ + 2 * d₄ * ε₁) ≤ ε := by
    have h1 : L_F * d₃_adj * ε₀ ≤ D₀ * ε₀ :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by linarith)) hε₀_pos.le
    have h2 : L_F * (2 * d₄) * ε₁ ≤ D₁ * ε₁ :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by linarith)) hε₁_pos.le
    linarith
  have hcost_eps : C₁ * ε₁ + ((sub.lMax : ℝ) + 1) * (A₁ * ε₀ + B₁ * ε₁) ≤ ε := by
    have h1 : ((sub.lMax : ℝ) + 1) * A₁ * ε₀ ≤ D₀ * ε₀ :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by linarith)) hε₀_pos.le
    have h2 : (C₁ + ((sub.lMax : ℝ) + 1) * B₁) * ε₁ ≤ D₁ * ε₁ :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by linarith)) hε₁_pos.le
    linarith
  have hnd_can := hasEmpiricalNondegeneracy_simcCanonicalLaw_of_isSelfInteractingChain hG
    hreg.2.1 hreg.2.2.2.2.2
  obtain ⟨aStar, r₁, haStar_pos, hr₁_ge1, hr₁_bound⟩ :=
    exists_empirical_positivity_stopping_bound (fun n ↦ measurable_pi_apply n) hnd_can hε₁_pos
  obtain ⟨k₀, hk₀_ge1, hk₀_gt, hk₀_tail⟩ := exists_ergodic_tail_threshold_dirac pc.hQ_stoch
    pc.hQ_irr (fun y ↦ congrFun pc.hQ_stat y) hε₀_pos hε₁_pos
  let k₁ : ℕ := k₀ + Nat.floor (4 * ((r₁ : ℝ) + 1) / ε₀) + 1
  have hε₁_blk : 0 < ε₁ / ((sub.lMax + 1 : ℕ) : ℝ) :=
    div_pos hε₁_pos (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hk_tail_j : ∀ j : Fin (sub.lMax + 1), ∃ kj : ℕ, 1 ≤ kj ∧ ∀ y : S,
      (markovChainLaw (Measure.dirac y) (stochasticMatrixToKernel (sub.blockTrans j)
        (sub.isStochasticMatrix_blockTrans j))).real {ω | ∃ m ≥ kj,
        ε₀ ≤ l1Dist (empiricalMeasure ω m) (fstProb (sub.blockBeta j))} ≤
          (ε₁ / ((sub.lMax + 1 : ℕ) : ℝ)) / (Fintype.card S : ℝ) := fun j ↦ by
    obtain ⟨kj, hkj1, _, hkj_tail⟩ := exists_ergodic_tail_threshold_dirac
      (sub.isStochasticMatrix_blockTrans j) (sub.isIrreducible_blockTrans j)
      (fun y ↦ congrFun (sub.isStationaryMeasure_blockTrans j) y) hε₀_pos hε₁_blk
    refine ⟨kj, hkj1, fun y ↦ (measureReal_mono ?_).trans (hkj_tail y)⟩
    intro ω ⟨m, hm, hd⟩; exact ⟨m + 1, by omega, by simpa using hd⟩
  choose kj hkj1 hkj_tail using hk_tail_j
  let kTailMax : ℕ := max 1 (Finset.univ.sup kj)
  have hexp_ev : ∀ (j : Fin (sub.lMax + 1)) (x : S), ∀ᶠ k : ℕ in atTop,
      ∫ ω, l1Dist (empiricalMeasure ω k) (fstProb (sub.blockBeta j))
        ∂markovChainLaw (Measure.dirac x) (stochasticMatrixToKernel (sub.blockTrans j)
          (sub.isStochasticMatrix_blockTrans j)) ≤ ε₀ := fun j x ↦ by
    let Pjx := markovChainLaw (Measure.dirac x) (stochasticMatrixToKernel (sub.blockTrans j)
      (sub.isStochasticMatrix_blockTrans j))
    have hae : ∀ᵐ ω ∂Pjx, Tendsto (fun k : ℕ ↦ l1Dist (empiricalMeasure ω k)
        (fstProb (sub.blockBeta j))) atTop (𝓝 0) :=
      (ae_tendsto_empiricalMeasure_markov (sub.isStochasticMatrix_blockTrans j)
        (sub.isIrreducible_blockTrans j)
        (fun y ↦ congrFun (sub.isStationaryMeasure_blockTrans j) y) (Measure.dirac x)).mono
        fun _ hω ↦ tendsto_iff_l1Dist_tendsto_zero.mp hω
    have hmeas_l1 : ∀ k : ℕ, Measurable (fun ω : ℕ → S ↦
        l1Dist (empiricalMeasure ω k) (fstProb (sub.blockBeta j))) := fun k ↦ by
      simp_rw [l1Dist_eq_sum]
      exact Finset.measurable_sum _ fun y _ ↦ continuous_abs.measurable.comp
        (((measurable_iff_forall_probMass.mp
          (measurable_empiricalMeasure k fun i _ ↦ measurable_pi_apply i)) y).sub measurable_const)
    have hint_tend : Tendsto (fun k : ℕ ↦
        ∫ ω, l1Dist (empiricalMeasure ω k) (fstProb (sub.blockBeta j)) ∂Pjx) atTop (𝓝 0) := by
      simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
        (fun k ↦ (hmeas_l1 k).aestronglyMeasurable) (integrable_const 2)
        (fun k ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (l1Dist_nonneg _ _)]; exact l1Dist_le_two _ _) hae
    filter_upwards [(tendsto_order.mp hint_tend).2 _ hε₀_pos] with k hk using hk.le
  obtain ⟨kStar, hkStar_ge, hkStar_exp⟩ :=
    ((eventually_ge_atTop kTailMax).and (eventually_all.mpr fun j ↦
      eventually_all.mpr (hexp_ev j))).exists
  have hkStar_ge1 : 1 ≤ kStar := (le_max_left 1 _).trans hkStar_ge
  have hkStar_tail : ∀ (j : Fin (sub.lMax + 1)) (y : S),
      (markovChainLaw (Measure.dirac y) (stochasticMatrixToKernel (sub.blockTrans j)
        (sub.isStochasticMatrix_blockTrans j))).real {ω | ∃ m ≥ kStar,
        ε₀ ≤ l1Dist (empiricalMeasure ω m) (fstProb (sub.blockBeta j))} ≤
          (ε₁ / ((sub.lMax + 1 : ℕ) : ℝ)) / (Fintype.card S : ℝ) := fun j y ↦ by
    have hkj_le : kj j ≤ kStar :=
      ((Finset.le_sup (Finset.mem_univ j)).trans (le_max_right 1 _)).trans hkStar_ge
    have hsub : {ω : ℕ → S | ∃ m ≥ kStar,
        ε₀ ≤ l1Dist (empiricalMeasure ω m) (fstProb (sub.blockBeta j))} ⊆
        {ω : ℕ → S | ∃ m ≥ kj j,
        ε₀ ≤ l1Dist (empiricalMeasure ω m) (fstProb (sub.blockBeta j))} :=
      fun _ ⟨m, hm, hd⟩ ↦ ⟨m, hkj_le.trans hm, hd⟩
    exact (measureReal_mono hsub).trans (hkj_tail j y)
  have hm0_top : Tendsto (fun n : ℕ ↦ stepIndex (harmonicTime n - pc.T)) atTop atTop := by
    have hsub : Tendsto (fun n : ℕ ↦ harmonicTime n - pc.T) atTop atTop :=
      (tendsto_harmonicTime_atTop.atTop_add (tendsto_const_nhds (x := -pc.T))).congr
        fun n ↦ by ring
    exact tendsto_stepIndex_atTop.comp hsub
  have hev_T : ∀ᶠ n : ℕ in atTop, pc.T + 1 ≤ harmonicTime n :=
    tendsto_harmonicTime_atTop.eventually_ge_atTop (pc.T + 1)
  have hev_m0 : ∀ᶠ n : ℕ in atTop, r₁ + k₁ + 2 ≤ stepIndex (harmonicTime n - pc.T) :=
    hm0_top.eventually_ge_atTop (r₁ + k₁ + 2)
  have hev_inv : ∀ᶠ n : ℕ in atTop, 4 / ((stepIndex (harmonicTime n - pc.T) : ℝ) + 1) ≤ ε₀ := by
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hm0_top).eventually_ge_atTop (4 / ε₀)] with
      n hn
    dsimp only [Function.comp_apply] at hn
    have hpos : (0 : ℝ) < (stepIndex (harmonicTime n - pc.T) : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hpos]
    have h4 := (div_le_iff₀ hε₀_pos).mp hn
    nlinarith
  have hev_kStar_m0 : ∀ᶠ n : ℕ in atTop,
      4 * max (kStar : ℝ) (max sub.cSub 1) ≤ ε₀ * (stepIndex (harmonicTime n - pc.T) : ℝ) := by
    let B := (4 * max (kStar : ℝ) (max sub.cSub 1)) / ε₀
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hm0_top).eventually_ge_atTop B] with n hn
    dsimp only [Function.comp_apply] at hn
    have h := (div_le_iff₀ hε₀_pos).mp hn
    linarith
  have hε₀_lt_min : ε₀ < sub.minBlockLen := hε₀_lt.trans_le (min_le_left _ _)
  have hε₀_lt_cSub : ε₀ < sub.cSub := hε₀_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hev_gap1 : ∀ j : Fin (sub.lMax + 1), ∀ᶠ n : ℕ in atTop,
      kStar + 1 ≤ stepIndex (harmonicTime n - pc.T + (j.1 : ℝ) * sub.cSub + ε₀) -
        stepIndex (harmonicTime n - pc.T + (j.1 : ℝ) * sub.cSub) := fun j ↦
    (tendsto_stepIndex_block_sub_atTop pc.T sub.cSub j.1 hε₀_pos).eventually_ge_atTop (kStar + 1)
  have hev_gap2 : ∀ j : Fin (sub.lMax + 1), ∀ᶠ n : ℕ in atTop,
      kStar + 1 ≤ (if j.1 < sub.lMax
        then stepIndex (harmonicTime n - pc.T + ((j.1 : ℝ) + 1) * sub.cSub) else n) -
        stepIndex (harmonicTime n - pc.T + (j.1 : ℝ) * sub.cSub + ε₀) := fun j ↦ by
    split_ifs with hj
    · have h := (tendsto_stepIndex_add_sub_atTop (-pc.T + (j.1 : ℝ) * sub.cSub + ε₀)
        (sub_pos.mpr hε₀_lt_cSub)).eventually_ge_atTop (kStar + 1)
      exact h.mono fun n hn ↦ by
        convert hn using 2 <;> congr 1 <;> ring
    · have hj_eq : j.1 = sub.lMax := by omega
      have h := (tendsto_stepIndex_add_sub_atTop (-pc.T + (j.1 : ℝ) * sub.cSub + ε₀)
        (sub_pos.mpr hε₀_lt_min)).eventually_ge_atTop (kStar + 1)
      exact h.mono fun n hn ↦ by
        have hstepn : stepIndex (harmonicTime n + (-pc.T + (j.1 : ℝ) * sub.cSub + ε₀) +
            (sub.minBlockLen - ε₀)) = n := by
          have harg : harmonicTime n + (-pc.T + (j.1 : ℝ) * sub.cSub + ε₀) +
              (sub.minBlockLen - ε₀) = harmonicTime n := by
            rw [hj_eq]; linarith [sub.T_sub_lMax_mul_cSub]
          rw [harg, stepIndex_harmonicTime]
        rw [hstepn] at hn
        convert hn using 2; congr 1; ring
  have hev_ratio : ∀ j : Fin (sub.lMax + 1), ∀ᶠ n : ℕ in atTop,
      (((if j.1 < sub.lMax
          then stepIndex (harmonicTime n - pc.T + ((j.1 : ℝ) + 1) * sub.cSub) else n) : ℝ) + 1) /
        (stepIndex (harmonicTime n - pc.T + (j.1 : ℝ) * sub.cSub + ε₀) : ℝ) ≤
          2 + sub.cSub := fun j ↦ by
    have hlt_exp : Real.exp (sub.cSub - ε₀) < 2 + sub.cSub := by
      have h1 := exp_sub_add_le_two_add (c := sub.cSub) (ε₀ := ε₀)
        (sub_nonneg.mpr hε₀_lt_cSub.le) (by linarith [sub.cSub_le_half, hε₀_pos])
      linarith
    split_ifs with hj
    · have h := (tendsto_order.mp (tendsto_stepIndex_block_ratio pc.T sub.cSub ε₀ j.1)).2
        (2 + sub.cSub) hlt_exp
      exact h.mono fun _ hn ↦ hn.le
    · have hj_eq : j.1 = sub.lMax := by omega
      have hlim := tendsto_stepIndex_add_succ_div_stepIndex_add 0
        (-pc.T + (j.1 : ℝ) * sub.cSub + ε₀)
      have hlim_lt : Real.exp (0 - (-pc.T + (j.1 : ℝ) * sub.cSub + ε₀)) < 2 + sub.cSub := by
        have heq : 0 - (-pc.T + (j.1 : ℝ) * sub.cSub + ε₀) = sub.minBlockLen - ε₀ := by
          rw [hj_eq]; linarith [sub.T_sub_lMax_mul_cSub]
        rw [heq]
        exact (Real.exp_le_exp.mpr (sub_le_sub_right sub.minBlockLen_le_cSub ε₀)).trans_lt hlt_exp
      filter_upwards [(tendsto_order.mp hlim).2 (2 + sub.cSub) hlim_lt] with n hn
      have h0 : stepIndex (harmonicTime n + 0) = n := by rw [add_zero, stepIndex_harmonicTime]
      have harg : harmonicTime n + (-pc.T + (j.1 : ℝ) * sub.cSub + ε₀) =
          harmonicTime n - pc.T + (j.1 : ℝ) * sub.cSub + ε₀ := by ring
      rw [h0, harg] at hn
      exact hn.le
  have hall : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ (pc.T + 1 ≤ harmonicTime n) ∧
      (r₁ + k₁ + 2 ≤ stepIndex (harmonicTime n - pc.T)) ∧
      (4 / ((stepIndex (harmonicTime n - pc.T) : ℝ) + 1) ≤ ε₀) ∧
      (4 * max (kStar : ℝ) (max sub.cSub 1) ≤ ε₀ * (stepIndex (harmonicTime n - pc.T) : ℝ)) ∧
      (∀ j : Fin (sub.lMax + 1),
        kStar + 1 ≤ stepIndex (harmonicTime n - pc.T + (j.1 : ℝ) * sub.cSub + ε₀) -
          stepIndex (harmonicTime n - pc.T + (j.1 : ℝ) * sub.cSub)) ∧
      (∀ j : Fin (sub.lMax + 1),
        kStar + 1 ≤ (if j.1 < sub.lMax
          then stepIndex (harmonicTime n - pc.T + ((j.1 : ℝ) + 1) * sub.cSub) else n) -
          stepIndex (harmonicTime n - pc.T + (j.1 : ℝ) * sub.cSub + ε₀)) ∧
      (∀ j : Fin (sub.lMax + 1),
        (((if j.1 < sub.lMax
            then stepIndex (harmonicTime n - pc.T + ((j.1 : ℝ) + 1) * sub.cSub) else n) : ℝ) + 1) /
          (stepIndex (harmonicTime n - pc.T + (j.1 : ℝ) * sub.cSub + ε₀) : ℝ) ≤ 2 + sub.cSub) :=
    (eventually_ge_atTop 1).and (hev_T.and (hev_m0.and (hev_inv.and (hev_kStar_m0.and
      ((eventually_all.mpr hev_gap1).and ((eventually_all.mpr hev_gap2).and
        (eventually_all.mpr hev_ratio)))))))
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp hall
  exact ⟨⟨pc, sub, hCompat, δ₁, L_h, b₁_adj, d₁, d₂, d₃_adj, d₄, A₁, B₁, C₁, ε₀, ε₁, aStar, r₁,
    k₀, k₁, kStar, n₁, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hε₀_pos, hε₁_pos,
    hε₁_le_one, hε₀_lt, hF_eps, hcost_eps, haStar_pos, hr₁_ge1, hr₁_bound, hk₀_ge1, hk₀_gt,
    hk₀_tail, rfl, hkStar_ge1, hkStar_tail, hkStar_exp, (hn₁ n₁ le_rfl).1,
    fun n hn ↦ (hn₁ n hn).2.1, fun n hn ↦ (hn₁ n hn).2.2.1, fun n hn ↦ (hn₁ n hn).2.2.2.1,
    fun n hn ↦ (hn₁ n hn).2.2.2.2.1, fun n hn ↦ (hn₁ n hn).2.2.2.2.2.1,
    fun n hn ↦ (hn₁ n hn).2.2.2.2.2.2.1, fun n hn ↦ (hn₁ n hn).2.2.2.2.2.2.2⟩⟩

end ParameterBundle

end Papers.arxiv_2304_01384
