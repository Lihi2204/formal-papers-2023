module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaoqing Chen, Ross Bannister, Gavin Shaddick, and James V. Zidek, "On the Stochasticity of
Reanalysis Outputs of 4D-Var", arXiv:2304.03648 (v1), https://arxiv.org/abs/2304.03648v1.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic
public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.LatticeShift
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Papers.arxiv_2304_03648.StochasticProcess

import Mathlib.Data.Int.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Constructions

/-!
# Perspective 2: Abstract Dynamical Systems, Shifts, Cylinders, and Theorem 2

This module formalizes Perspective 2 under standard Lean axioms (Section 4.2.1, Section 4.2.2, and
Appendix D.3 of Chen–Bannister–Shaddick–Zidek, *On the Stochasticity of Reanalysis Outputs of
4D-Var*, `arXiv:2304.03648v1`), reusing canonical `PaperLib` shift and projective-limit
carriers (`Dynamics.oneSidedShift`, `Dynamics.twoSidedShift`, `ProbabilityTheory.latticeShift`,
`ProbabilityTheory.latticeShiftMeasurableEquiv`, `Dynamics.nonempty_invariantProbMeasures`, and
`MeasureTheory.projectiveLimitExtension`) and documenting four statement discrepancies with
compiling
counterexamples and repaired theorems (`README.md#formalization-notes`):

1. **Abstract dynamical systems and shift maps (Section 4.2.1)**:
   - A measurable self-map `T : Ω → Ω` (`measurable_iterate_of_measurable`) together with a
     measurable observable `f : Ω → V` induces the one-sided stochastic process
     `dynamicalProcess T f r ω = f (T^[r] ω)` (`isStochasticProcess_dynamicalProcess`).
   - Measurability (`measurable_oneSidedShift`) and non-injectivity on nontrivial state spaces
     (`not_injective_oneSidedShift_of_nontrivial`) for `Dynamics.oneSidedShift`, alongside Borel
     measurability (`measurable_twoSidedShift`, `measurable_twoSidedShift_symm`) of the invertible
     two-sided shift homeomorphism `Dynamics.twoSidedShift`.
2. **Krylov–Bogolyubov existence vs. non-compactness of `ℝⁿ` (Section 4.2.1)**:
   - Counterexample (`not_exists_invariant_probMeasure_add_one`): on `ℝⁿ` (`n ≥ 1`), the continuous
     bijection `T(x) = x + e₀` admits no `T`-invariant Borel probability measure.
   - Repaired Krylov–Bogolyubov theorem on nonempty compact Hausdorff Borel spaces
     (`exists_invariant_probMeasure_compact`, via `Dynamics.nonempty_invariantProbMeasures`), plus
     shift-invariant infinite product probability measures on `ℕ → E`
     (`measurePreserving_oneSidedShift_infinitePi`).
3. **Theorem 2**:
   - Evaluating `temporalDynamicalReanalysis` along `Dynamics.oneSidedShift` reproduces every
     4D-Var cycle output as a single sample path (`isRealisation_temporalReanalysis_dynamical`),
     with invertible two-sided (`isRealisation_temporalReanalysis_twoSided`) and full coupled
     sequential (`isRealisation_recursiveReanalysis_dynamical`) counterparts.
4. **Spatial stochastic process via Perspective 2 (Section 4.2.2 & Appendix D.3)**:
   - Ordered 1D spatial grids (`isRealisation_orderedSpatial_dynamical`).
   - Unordered / infinite spatial grids: counterexample showing finite-dimensional cylinder sets on
     `ℕ → Fin P → ℝ` (`P ≥ 1`) are not closed under countable intersections
     (`not_isSigmaAlgebra_measurableCylinders`), paired with Kolmogorov–Carathéodory extension on
     `S → Fin P → ℝ` (`spatialCylinderMeasure`, `isProjectiveLimit_spatialCylinderMeasure`,
     `existsUnique_spatialCylinderMeasure`).
   - Counterexamples showing a single scalar-distance transformation `T^{Δs}` cannot map to distinct
     multi-dimensional neighbors (`not_exists_scalarShift_field`,
     `not_exists_scalarShift_neighborhood`), repaired via directional `ℤᵈ` translations
     `ProbabilityTheory.latticeShift` (`isRealisation_latticeSpatial_dynamical`,
     `isRealisation_neighborhoodSpatial`).

## Main declarations

* `Papers.arxiv_2304_03648.dynamicalProcess`,
  `Papers.arxiv_2304_03648.isStochasticProcess_dynamicalProcess`.
* `Papers.arxiv_2304_03648.measurable_oneSidedShift`,
  `Papers.arxiv_2304_03648.not_injective_oneSidedShift_of_nontrivial`,
  `Papers.arxiv_2304_03648.measurable_twoSidedShift`,
  `Papers.arxiv_2304_03648.measurable_twoSidedShift_symm`.
* `Papers.arxiv_2304_03648.not_exists_invariant_probMeasure_add_one`,
  `Papers.arxiv_2304_03648.exists_invariant_probMeasure_compact`,
  `Papers.arxiv_2304_03648.measurePreserving_oneSidedShift_infinitePi`.
* `Papers.arxiv_2304_03648.seqAnalysisObs`,
  `Papers.arxiv_2304_03648.temporalDynamicalReanalysis`,
  `Papers.arxiv_2304_03648.isRealisation_temporalReanalysis_dynamical`,
  `Papers.arxiv_2304_03648.isRealisation_temporalReanalysis_twoSided`,
  `Papers.arxiv_2304_03648.coupledShiftStep`,
  `Papers.arxiv_2304_03648.isRealisation_recursiveReanalysis_dynamical`.
* `Papers.arxiv_2304_03648.isRealisation_orderedSpatial_dynamical`,
  `Papers.arxiv_2304_03648.not_isSigmaAlgebra_measurableCylinders`,
  `Papers.arxiv_2304_03648.spatialCylinderMeasure`,
  `Papers.arxiv_2304_03648.isProjectiveLimit_spatialCylinderMeasure`,
  `Papers.arxiv_2304_03648.existsUnique_spatialCylinderMeasure`,
  `Papers.arxiv_2304_03648.not_exists_scalarShift_field`,
  `Papers.arxiv_2304_03648.not_exists_scalarShift_neighborhood`,
  `Papers.arxiv_2304_03648.isRealisation_latticeSpatial_dynamical`,
  `Papers.arxiv_2304_03648.isRealisation_neighborhoodSpatial`.

## Source correspondence

* `main.tex` (`arXiv:2304.03648v1`):
  * Section 4.2.1, Theorem 2 (`\label{cams-output}`, Eqs. `\eqref{eq:3}`,
    `\eqref{eq:4}`): `dynamicalProcess`, `measurable_oneSidedShift`,
    `not_injective_oneSidedShift_of_nontrivial`, `measurable_twoSidedShift`,
    `not_exists_invariant_probMeasure_add_one`, `exists_invariant_probMeasure_compact`,
    `measurePreserving_oneSidedShift_infinitePi`, `isRealisation_temporalReanalysis_dynamical`,
    `isRealisation_temporalReanalysis_twoSided`, `isRealisation_recursiveReanalysis_dynamical`.
  * Section 4.2.2 and Appendix D.3:
    `isRealisation_orderedSpatial_dynamical`, `not_isSigmaAlgebra_measurableCylinders`,
    `spatialCylinderMeasure`, `isProjectiveLimit_spatialCylinderMeasure`,
    `existsUnique_spatialCylinderMeasure`, `not_exists_scalarShift_field`,
    `not_exists_scalarShift_neighborhood`, `isRealisation_latticeSpatial_dynamical`,
    `isRealisation_neighborhoodSpatial`.

## Formalization Notes

Documents and repairs four statement discrepancies in Section 4.2 (`arXiv:2304.03648v1`) with
compiling counterexamples and repaired theorems (see `README.md#formalization-notes` items
1–4).
-/

public section

namespace Papers.arxiv_2304_03648

open MeasureTheory ProbabilityTheory Dynamics Set Function

/-! ### 1. Abstract Dynamical Systems and Induced Stochastic Processes -/

section DynamicalProcess

/-- Given a transformation `T : Ω → Ω` and an observable `f : Ω → V`, the one-sided process
generated by iterating `T` is `X_r(ω) = f(T^[r] ω)` for `r : ℕ`. -/
def dynamicalProcess {Ω V : Type*} (T : Ω → Ω) (f : Ω → V) (r : ℕ) (ω : Ω) : V :=
  f (T^[r] ω)

/-- Definitional unfolding of `dynamicalProcess`. -/
lemma dynamicalProcess_def {Ω V : Type*} (T : Ω → Ω) (f : Ω → V) (r : ℕ) (ω : Ω) :
    dynamicalProcess T f r ω = f (T^[r] ω) := by rfl

@[simp, grind =]
lemma dynamicalProcess_zero {Ω V : Type*} (T : Ω → Ω) (f : Ω → V) (ω : Ω) :
    dynamicalProcess T f 0 ω = f ω := by rfl

@[simp, grind =]
lemma dynamicalProcess_succ {Ω V : Type*} (T : Ω → Ω) (f : Ω → V) (r : ℕ) (ω : Ω) :
    dynamicalProcess T f (r + 1) ω = dynamicalProcess T f r (T ω) := by
  simp [dynamicalProcess_def, Function.iterate_succ_apply]

/-- Iterates of a measurable transformation `T : Ω → Ω` are measurable. -/
theorem measurable_iterate_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → Ω} (hT : Measurable T) (r : ℕ) : Measurable (T^[r]) := by
  induction r with
  | zero => exact measurable_id
  | succ r ih =>
    rw [Function.iterate_succ]
    exact ih.comp hT

/-- A measurable transformation `T : Ω → Ω` together with a measurable observable `f : Ω → V`
defines a one-sided stochastic process `{f ∘ T^r : r ∈ ℕ}`. -/
theorem isStochasticProcess_dynamicalProcess {Ω V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] {T : Ω → Ω} (hT : Measurable T) {f : Ω → V} (hf : Measurable f) :
    IsStochasticProcess (dynamicalProcess T f) :=
  fun r ↦ hf.comp (measurable_iterate_of_measurable hT r)

end DynamicalProcess

/-! ### 2. Measurability and Invertibility of One-Sided vs. Two-Sided Shifts -/

section Shifts

/-- Product-space measurability of `Dynamics.oneSidedShift` on `ℕ → E`. -/
theorem measurable_oneSidedShift {E : Type*} [MeasurableSpace E] :
    Measurable (oneSidedShift (A := E)) :=
  Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1)

/-- On any nontrivial state space `E`, the one-sided left shift `Dynamics.oneSidedShift` on
`ℕ → E` forgets the initial coordinate and is therefore not injective. -/
theorem not_injective_oneSidedShift_of_nontrivial {E : Type*} [Nontrivial E] :
    ¬ Function.Injective (oneSidedShift (A := E)) := by
  intro hinj
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  let ω₁ : ℕ → E := fun k ↦ if k = 0 then a else b
  let ω₂ : ℕ → E := fun _ ↦ b
  have hshift : oneSidedShift ω₁ = oneSidedShift ω₂ := by
    funext k
    simp [ω₁, ω₂]
  have heq := hinj hshift
  have h0 : a = b := by
    have := congrFun heq 0
    simpa only [ω₁, ω₂, ↓reduceIte] using this
  exact hab h0

/-- Product-space measurability of the invertible two-sided shift `Dynamics.twoSidedShift E` on
`ℤ → E`. -/
theorem measurable_twoSidedShift {E : Type*} [TopologicalSpace E] [MeasurableSpace E] :
    Measurable ⇑(twoSidedShift E) := by
  refine Measurable.of_eval fun k ↦ ?_
  simpa only [twoSidedShift_apply] using measurable_pi_apply (k + 1)

/-- Product-space measurability of the inverse `(Dynamics.twoSidedShift E).symm` on `ℤ → E`. -/
theorem measurable_twoSidedShift_symm {E : Type*} [TopologicalSpace E] [MeasurableSpace E] :
    Measurable ⇑(twoSidedShift E).symm := by
  refine Measurable.of_eval fun k ↦ ?_
  simpa only [twoSidedShift_symm_apply] using measurable_pi_apply (k - 1)

end Shifts

/-! ### 3. Krylov–Bogolyubov Existence vs. Non-Compactness of `ℝⁿ` -/

section KrylovBogolyubov

/-- On the non-compact Euclidean space `ℝⁿ` (`0 < n`), the continuous bijection
`T(x) = x + (1, 0, ..., 0)` admits no `T`-invariant Borel probability measure. -/
theorem not_exists_invariant_probMeasure_add_one {n : ℕ} (hn : 0 < n) :
    let e₀ : Fin n → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
    let T : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ x + e₀
    Continuous T ∧ Function.Bijective T ∧
      ¬ ∃ μ : Measure (Fin n → ℝ), IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ := by
  intro e₀ T
  refine ⟨continuous_id.add continuous_const,
    ⟨fun x y h ↦ by simpa [T] using h, fun y ↦ ⟨y - e₀, by simp [T]⟩⟩, ?_⟩
  rintro ⟨μ, _, hμ_mp⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let S : ℤ → Set (Fin n → ℝ) := fun k ↦ {x : Fin n → ℝ | (k : ℝ) ≤ x i₀ ∧ x i₀ < (k : ℝ) + 1}
  have hS_meas : ∀ k : ℤ, MeasurableSet (S k) := fun k ↦
    (measurableSet_le measurable_const (measurable_pi_apply i₀)).inter
      (measurableSet_lt (measurable_pi_apply i₀) measurable_const)
  have hS_disj : Pairwise (Disjoint on S) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    intro x hxj hxk
    have h1 : (j : ℝ) ≤ x i₀ ∧ x i₀ < (j : ℝ) + 1 := hxj
    have h2 : (k : ℝ) ≤ x i₀ ∧ x i₀ < (k : ℝ) + 1 := hxk
    have hlt1 : (j : ℝ) < (k : ℝ) + 1 := lt_of_le_of_lt h1.1 h2.2
    have hlt2 : (k : ℝ) < (j : ℝ) + 1 := lt_of_le_of_lt h2.1 h1.2
    have hj_le : j ≤ k := Int.lt_add_one_iff.mp (by exact_mod_cast hlt1)
    have hk_le : k ≤ j := Int.lt_add_one_iff.mp (by exact_mod_cast hlt2)
    exact hjk (le_antisymm hj_le hk_le)
  have hS_pre : ∀ k : ℤ, T ⁻¹' S (k + 1) = S k := fun k ↦ by
    ext x
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, T, Pi.add_apply, e₀, i₀, ↓reduceIte,
      Int.cast_add, Int.cast_one]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hS_eq : ∀ k : ℤ, μ (S k) = μ (S 0) := by
    have hstep : ∀ k : ℤ, μ (S (k + 1)) = μ (S k) := fun k ↦ by
      rw [← hS_pre k, hμ_mp.measure_preimage (hS_meas (k + 1)).nullMeasurableSet]
    intro k
    induction k using Int.induction_on with
    | zero => rfl
    | succ m ih => rw [hstep m, ih]
    | pred m ih =>
      have h := hstep (-(m : ℤ) - 1)
      have hsub : -(m : ℤ) - 1 + 1 = -(m : ℤ) := by ring
      rw [hsub] at h
      exact h.symm.trans ih
  have hS_union : ⋃ k : ℤ, S k = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S, Set.mem_ofPred_eq]
    exact ⟨⌊x i₀⌋, Int.floor_le (x i₀), Int.lt_floor_add_one (x i₀)⟩
  have hsum : ∑' k : ℤ, μ (S k) = 1 := by
    rw [← MeasureTheory.measure_iUnion hS_disj hS_meas, hS_union, measure_univ]
  have hconst : ∑' _ : ℤ, μ (S 0) = 1 := by
    simpa only [hS_eq] using hsum
  by_cases h0 : μ (S 0) = 0
  · simp [h0] at hconst
  · have htop : (∑' _ : ℤ, μ (S 0)) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero h0
    rw [htop] at hconst
    exact ENNReal.top_ne_one hconst

/-- Krylov–Bogolyubov existence theorem on compact spaces: every continuous self-map `T` on a
nonempty compact Hausdorff Borel space `X` admits a `T`-invariant Borel probability measure. -/
theorem exists_invariant_probMeasure_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ := by
  obtain ⟨μ, hμ⟩ := Dynamics.nonempty_invariantProbMeasures hT
  exact ⟨(μ : Measure X), inferInstance, hμ⟩

/-- For any probability measure `ν` on a measurable space `E`, the infinite product probability
measure `Measure.infinitePi (fun _ : ℕ ↦ ν)` is invariant under `Dynamics.oneSidedShift`. -/
theorem measurePreserving_oneSidedShift_infinitePi {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] :
    MeasurePreserving (oneSidedShift (A := E))
      (Measure.infinitePi (fun _ : ℕ ↦ ν)) (Measure.infinitePi (fun _ : ℕ ↦ ν)) := by
  refine ⟨measurable_oneSidedShift, ?_⟩
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ ν) fun s t ht ↦ ?_
  have hmeas_pi : MeasurableSet (Set.pi (s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
  rw [Measure.map_apply measurable_oneSidedShift hmeas_pi]
  let s' : Finset ℕ := s.map ⟨Nat.succ, Nat.succ_injective⟩
  let t' : ℕ → Set E := fun k ↦ if 0 < k then t (k - 1) else Set.univ
  have ht' : ∀ k, MeasurableSet (t' k) := fun k ↦ by
    by_cases hk : 0 < k
    · simp only [t', hk, ↓reduceIte]; exact ht (k - 1)
    · simp only [t', hk, ↓reduceIte]; exact MeasurableSet.univ
  have hpre : oneSidedShift ⁻¹' Set.pi (s : Set ℕ) t = Set.pi (s' : Set ℕ) t' := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, s', Finset.mem_map,
      Function.Embedding.coeFn_mk, oneSidedShift_apply, t']
    constructor
    · rintro h k ⟨i, hi, rfl⟩
      simp only [Nat.succ_pos, ↓reduceIte, Nat.succ_sub_one]
      exact h i hi
    · intro h i hi
      have h' := h (i + 1) ⟨i, hi, rfl⟩
      simpa only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel] using h'
  rw [hpre, Measure.infinitePi_pi (fun _ : ℕ ↦ ν) (fun k _ ↦ ht' k), Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [t']

end KrylovBogolyubov

/-! ### 4. Reanalysis Outputs as One Realisation of a Temporal Stochastic Process -/

section TemporalDynamical

variable {n m W : ℕ}

/-- Sequence-space observation functional `𝒢_seq(ω) = analysisState Binv Rinv A xB (ω 0)`
evaluating the 4D-Var analysis operator at the initial coordinate of a sequence of window
observations `ω : ℕ → Fin W → Fin m → ℝ`. -/
noncomputable def seqAnalysisObs (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (ω : ℕ → Fin W → Fin m → ℝ) : Fin n → ℝ :=
  analysisState Binv Rinv A xB (ω 0)

/-- Definitional unfolding of `seqAnalysisObs`. -/
lemma seqAnalysisObs_def (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (xB : Fin n → ℝ) (ω : ℕ → Fin W → Fin m → ℝ) :
    seqAnalysisObs Binv Rinv A xB ω = analysisState Binv Rinv A xB (ω 0) := by rfl

/-- Borel measurability of `seqAnalysisObs` on `ℕ → Fin W → Fin m → ℝ`. -/
theorem measurable_seqAnalysisObs (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) (xB : Fin n → ℝ) :
    Measurable (seqAnalysisObs Binv Rinv A xB) :=
  (measurable_analysisState Binv Rinv A xB).comp (measurable_pi_apply 0)

/-- Dynamical-system temporal stochastic process on sequence space `ℕ → (Fin W → Fin m → ℝ)`
generated by `Dynamics.oneSidedShift` and `seqAnalysisObs`. -/
noncomputable def temporalDynamicalReanalysis (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) (xB : Fin n → ℝ) :
    ℕ → (ℕ → Fin W → Fin m → ℝ) → Fin n → ℝ :=
  dynamicalProcess oneSidedShift (seqAnalysisObs Binv Rinv A xB)

/-- Evaluating `temporalDynamicalReanalysis` at cycle `t` on a sequence `ω₀` reproduces the `t`-th
4D-Var reanalysis output `analysisState Binv Rinv A xB (ω₀ t)`. -/
@[simp, grind =]
theorem temporalDynamicalReanalysis_apply (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) (xB : Fin n → ℝ)
    (t : ℕ) (ω₀ : ℕ → Fin W → Fin m → ℝ) :
    temporalDynamicalReanalysis Binv Rinv A xB t ω₀ =
      analysisState Binv Rinv A xB (ω₀ t) := by
  simp [temporalDynamicalReanalysis, dynamicalProcess_def, seqAnalysisObs_def,
    oneSidedShift_iterate_apply]

/-- For any sequence of window observations `ySeq : ℕ → Fin W → Fin m → ℝ`, the sequence of 4D-Var
reanalysis outputs `t ↦ analysisState Binv Rinv A xB (ySeq t)` is one realisation of the
single-sided temporal stochastic process `temporalDynamicalReanalysis Binv Rinv A xB`. -/
theorem isRealisation_temporalReanalysis_dynamical (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) (xB : Fin n → ℝ)
    (ySeq : ℕ → Fin W → Fin m → ℝ) :
    IsRealisation (temporalDynamicalReanalysis Binv Rinv A xB)
      (fun t ↦ analysisState Binv Rinv A xB (ySeq t)) :=
  ⟨isStochasticProcess_dynamicalProcess measurable_oneSidedShift
      (measurable_seqAnalysisObs Binv Rinv A xB),
    ySeq, fun t ↦ (temporalDynamicalReanalysis_apply Binv Rinv A xB t ySeq).symm⟩

/-- Using the invertible two-sided shift homeomorphism `Dynamics.twoSidedShift`, any sequence of
4D-Var reanalysis outputs `t ↦ analysisState Binv Rinv A xB (ySeq t)` is one realisation of the
stochastic process generated by `(ℤ → _, twoSidedShift)` and `ω ↦ analysisState Binv Rinv A xB
(ω 0)`. -/
theorem isRealisation_temporalReanalysis_twoSided (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ) (xB : Fin n → ℝ)
    (ySeq : ℕ → Fin W → Fin m → ℝ) :
    let e := twoSidedShift (Fin W → Fin m → ℝ)
    let f : (ℤ → Fin W → Fin m → ℝ) → Fin n → ℝ := fun ω ↦ analysisState Binv Rinv A xB (ω 0)
    Function.Bijective e ∧ Measurable ⇑e ∧ Measurable ⇑e.symm ∧
      IsRealisation (dynamicalProcess e f)
        (fun t : ℕ ↦ analysisState Binv Rinv A xB (ySeq t)) := by
  intro e f
  have hf : Measurable f := (measurable_analysisState Binv Rinv A xB).comp (measurable_pi_apply 0)
  refine ⟨e.bijective, measurable_twoSidedShift, measurable_twoSidedShift_symm,
    isStochasticProcess_dynamicalProcess measurable_twoSidedShift hf, ?_⟩
  let ω₀ : ℤ → Fin W → Fin m → ℝ := fun k ↦ if 0 ≤ k then ySeq k.toNat else 0
  refine ⟨ω₀, fun t ↦ ?_⟩
  have hiter : ((⇑e)^[t] ω₀) 0 = ySeq t := by
    rw [twoSidedShift_iterate_apply]
    simp [ω₀]
  change analysisState Binv Rinv A xB (ySeq t) = analysisState Binv Rinv A xB (((⇑e)^[t] ω₀) 0)
  rw [hiter]

/-- Skew-product dynamical transition map on `(Fin n → ℝ) × (ℕ → Fin W → Fin m → ℝ)` driving the
full coupled sequential 4D-Var recursion `x^B_{t+1} = Mwin · x^A_t`. -/
noncomputable def coupledShiftStep (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (Mwin : Matrix (Fin n) (Fin n) ℝ)
    (p : (Fin n → ℝ) × (ℕ → Fin W → Fin m → ℝ)) :
    (Fin n → ℝ) × (ℕ → Fin W → Fin m → ℝ) :=
  (Mwin.mulVec (analysisState Binv Rinv A p.1 (p.2 0)), oneSidedShift p.2)

/-- Definitional unfolding of `coupledShiftStep`. -/
lemma coupledShiftStep_def (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (Mwin : Matrix (Fin n) (Fin n) ℝ)
    (p : (Fin n → ℝ) × (ℕ → Fin W → Fin m → ℝ)) :
    coupledShiftStep Binv Rinv A Mwin p =
      (Mwin.mulVec (analysisState Binv Rinv A p.1 (p.2 0)), oneSidedShift p.2) := by rfl

/-- Measurability of `coupledShiftStep`. -/
theorem measurable_coupledShiftStep (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (Mwin : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (coupledShiftStep Binv Rinv A Mwin) := by
  refine Measurable.prodMk ?_ (measurable_oneSidedShift.comp measurable_snd)
  have h_an : Measurable (fun p : (Fin n → ℝ) × (ℕ → Fin W → Fin m → ℝ) ↦
      analysisState Binv Rinv A p.1 (p.2 0)) :=
    (measurable_analysisState_joint Binv Rinv A).comp
      (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  exact (Matrix.mulVecLin Mwin).continuous_of_finiteDimensional.measurable.comp h_an

/-- With full background-state feedback `x^B_{t+1} = Mwin · x^A_t` and stationary matrices, the
recursively generated 4D-Var reanalysis trajectory is one realisation of the dynamical stochastic
process driven by `coupledShiftStep`. -/
theorem isRealisation_recursiveReanalysis_dynamical (Binv : Matrix (Fin n) (Fin n) ℝ)
    (Rinv : Fin W → Matrix (Fin m) (Fin m) ℝ)
    (A : Fin W → Matrix (Fin m) (Fin n) ℝ)
    (Mwin : Matrix (Fin n) (Fin n) ℝ)
    (xB0 : Fin n → ℝ) (ySeq : ℕ → Fin W → Fin m → ℝ) :
    let T := coupledShiftStep Binv Rinv A Mwin
    let f : (Fin n → ℝ) × (ℕ → Fin W → Fin m → ℝ) → Fin n → ℝ :=
      fun p ↦ analysisState Binv Rinv A p.1 (p.2 0)
    IsRealisation (dynamicalProcess T f)
      (fun t ↦ recursiveReanalysis (fun _ ↦ Binv) (fun _ ↦ Rinv) (fun _ ↦ A) (fun _ ↦ Mwin)
        (fun _ : Unit ↦ xB0) (fun k _ ↦ ySeq k) t ()) := by
  intro T f
  have hf : Measurable f :=
    (measurable_analysisState_joint Binv Rinv A).comp
      (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  refine ⟨isStochasticProcess_dynamicalProcess (measurable_coupledShiftStep Binv Rinv A Mwin) hf,
    (xB0, ySeq), ?_⟩
  have hpair : ∀ t : ℕ,
      (T^[t] (xB0, ySeq)).2 = oneSidedShift^[t] ySeq ∧
      f (T^[t] (xB0, ySeq)) =
        recursiveReanalysis (fun _ ↦ Binv) (fun _ ↦ Rinv) (fun _ ↦ A) (fun _ ↦ Mwin)
          (fun _ : Unit ↦ xB0) (fun k _ ↦ ySeq k) t () := by
    intro t
    induction t with
    | zero => simp [f]
    | succ t ih =>
      have hstep : T^[t + 1] (xB0, ySeq) = T (T^[t] (xB0, ySeq)) :=
        Function.iterate_succ_apply' T t (xB0, ySeq)
      rw [hstep]
      have h2 : (T (T^[t] (xB0, ySeq))).2 = oneSidedShift^[t + 1] ySeq := by
        change oneSidedShift ((T^[t] (xB0, ySeq)).2) = oneSidedShift^[t + 1] ySeq
        rw [ih.1, Function.iterate_succ_apply']
      refine ⟨h2, ?_⟩
      change analysisState Binv Rinv A (Mwin.mulVec (f (T^[t] (xB0, ySeq))))
        ((oneSidedShift ((T^[t] (xB0, ySeq)).2)) 0) = _
      rw [ih.1, ih.2]
      have hy : (oneSidedShift (oneSidedShift^[t] ySeq)) 0 = ySeq (t + 1) := by
        rw [oneSidedShift_apply, oneSidedShift_iterate_apply]
        congr 1
        omega
      rw [hy, recursiveReanalysis_succ]
  intro t
  exact (hpair t).2.symm

end TemporalDynamical

/-! ### 5. Spatial Stochastic Process via Shift Systems and Cylinder Measures -/

section SpatialPerspective2

/-- On an ordered one-dimensional spatial grid `ℕ`, any Borel measurable spatial operator
`Gsp : (Fin P → ℝ) → Fin P → ℝ` composed with iterates of `Dynamics.oneSidedShift` defines a
spatial stochastic process whose sample path at `ωsp` equals `i ↦ Gsp (ωsp i)`. -/
theorem isRealisation_orderedSpatial_dynamical {P : ℕ}
    {Gsp : (Fin P → ℝ) → Fin P → ℝ} (hG : Measurable Gsp)
    (ωsp : ℕ → Fin P → ℝ) :
    IsRealisation (dynamicalProcess (oneSidedShift (A := Fin P → ℝ)) (fun ω ↦ Gsp (ω 0)))
      (fun i ↦ Gsp (ωsp i)) :=
  ⟨isStochasticProcess_dynamicalProcess measurable_oneSidedShift (hG.comp (measurable_pi_apply 0)),
    ωsp, fun i ↦ by simp [dynamicalProcess_def, oneSidedShift_iterate_apply]⟩

/-- Over an infinite spatial index set `ℕ` with `0 < P` atmospheric compositions per location, the
collection `MeasureTheory.measurableCylinders (fun _ : ℕ ↦ Fin P → ℝ)` of finite-dimensional
cylinder sets is not closed under countable intersections and is therefore not itself a
$\sigma$-algebra. -/
theorem not_isSigmaAlgebra_measurableCylinders {P : ℕ} (hP : 0 < P) :
    ∃ s : ℕ → Set (ℕ → Fin P → ℝ),
      (∀ k, s k ∈ MeasureTheory.measurableCylinders (fun _ : ℕ ↦ Fin P → ℝ)) ∧
      (⋂ k, s k) ∉ MeasureTheory.measurableCylinders (fun _ : ℕ ↦ Fin P → ℝ) := by
  let p₀ : Fin P := ⟨0, hP⟩
  refine ⟨fun k ↦ MeasureTheory.cylinder {k}
      {f : ({k} : Finset ℕ) → Fin P → ℝ | f ⟨k, by simp⟩ p₀ = 0},
    fun k ↦ ?_, ?_⟩
  · refine MeasureTheory.cylinder_mem_measurableCylinders {k} _ ?_
    have hk : k ∈ ({k} : Finset ℕ) := Finset.mem_singleton_self k
    exact (isClosed_eq ((continuous_apply p₀).comp
      (continuous_apply (⟨k, hk⟩ : ({k} : Finset ℕ)))) continuous_const).measurableSet
  · intro hmem
    rcases (MeasureTheory.mem_measurableCylinders _).mp hmem with ⟨I, S, _, hEq⟩
    let k₀ : ℕ := I.sup id + 1
    have hk₀ : k₀ ∉ I := by
      intro h
      have hle : k₀ ≤ I.sup id := Finset.le_sup (f := id) h
      omega
    let z : ℕ → Fin P → ℝ := fun _ _ ↦ 0
    let w : ℕ → Fin P → ℝ := fun k _ ↦ if k = k₀ then 1 else 0
    have hz_in : z ∈ ⋂ k, MeasureTheory.cylinder {k}
        {f : ({k} : Finset ℕ) → Fin P → ℝ | f ⟨k, by simp⟩ p₀ = 0} := by
      simp [MeasureTheory.mem_cylinder, z]
    have hz_cyl : z ∈ MeasureTheory.cylinder I S := hEq ▸ hz_in
    have hrest : I.restrict w = I.restrict z := by
      ext ⟨k, hk⟩ p
      have hne : k ≠ k₀ := fun h ↦ hk₀ (h ▸ hk)
      simp [Finset.restrict, w, z, hne]
    have hw_cyl : w ∈ MeasureTheory.cylinder I S := by
      rw [MeasureTheory.mem_cylinder, hrest]
      exact (MeasureTheory.mem_cylinder I S z).mp hz_cyl
    have hw_in : w ∈ ⋂ k, MeasureTheory.cylinder {k}
        {f : ({k} : Finset ℕ) → Fin P → ℝ | f ⟨k, by simp⟩ p₀ = 0} := hEq.symm ▸ hw_cyl
    have hw_k₀ := Set.mem_iInter.mp hw_in k₀
    simp [MeasureTheory.mem_cylinder, w] at hw_k₀

/-- Kolmogorov–Carathéodory projective-limit probability measure on `S → Fin P → ℝ` induced by any
consistent projective family `μ` of finite-dimensional Borel probability measures indexed by
`Finset S`. -/
noncomputable def spatialCylinderMeasure {S : Type*} {P : ℕ}
    (μ : ∀ I : Finset S, Measure (∀ j : I, (fun _ : S ↦ Fin P → ℝ) j.1))
    [∀ I, IsProbabilityMeasure (μ I)]
    (hμ : IsProjectiveMeasureFamily (α := fun _ : S ↦ Fin P → ℝ) μ) :
    Measure (∀ _ : S, Fin P → ℝ) :=
  MeasureTheory.projectiveLimitExtension (α := fun _ : S ↦ Fin P → ℝ) μ hμ

/-- Definitional unfolding of `spatialCylinderMeasure`. -/
lemma spatialCylinderMeasure_def {S : Type*} {P : ℕ}
    (μ : ∀ I : Finset S, Measure (∀ j : I, (fun _ : S ↦ Fin P → ℝ) j.1))
    [∀ I, IsProbabilityMeasure (μ I)]
    (hμ : IsProjectiveMeasureFamily (α := fun _ : S ↦ Fin P → ℝ) μ) :
    spatialCylinderMeasure μ hμ =
      MeasureTheory.projectiveLimitExtension (α := fun _ : S ↦ Fin P → ℝ) μ hμ := by rfl

/-- Evaluation of `spatialCylinderMeasure` on a measurable finite-dimensional cylinder set. -/
@[simp, grind =]
theorem spatialCylinderMeasure_cylinder {S : Type*} {P : ℕ}
    (μ : ∀ I : Finset S, Measure (∀ j : I, (fun _ : S ↦ Fin P → ℝ) j.1))
    [∀ I, IsProbabilityMeasure (μ I)]
    (hμ : IsProjectiveMeasureFamily (α := fun _ : S ↦ Fin P → ℝ) μ)
    (I : Finset S) {B : Set (∀ _ : I, Fin P → ℝ)} (hB : MeasurableSet B) :
    spatialCylinderMeasure μ hμ (MeasureTheory.cylinder I B) = μ I B :=
  MeasureTheory.projectiveLimit_cylinder (α := fun _ : S ↦ Fin P → ℝ) μ hμ I hB

/-- `spatialCylinderMeasure` is a probability measure on the cylinder-generated product
$\sigma$-algebra matching every finite-dimensional marginal `μ I`. -/
theorem isProjectiveLimit_spatialCylinderMeasure {S : Type*} {P : ℕ}
    (μ : ∀ I : Finset S, Measure (∀ j : I, (fun _ : S ↦ Fin P → ℝ) j.1))
    [∀ I, IsProbabilityMeasure (μ I)]
    (hμ : IsProjectiveMeasureFamily (α := fun _ : S ↦ Fin P → ℝ) μ) :
    IsProbabilityMeasure (spatialCylinderMeasure μ hμ) ∧
      IsProjectiveLimit (spatialCylinderMeasure μ hμ) μ := by
  rw [spatialCylinderMeasure_def]
  exact ⟨inferInstance, MeasureTheory.isProjectiveLimit_projectiveLimit_extension
    (α := fun _ : S ↦ Fin P → ℝ) μ hμ⟩

/-- Uniqueness of the projective-limit probability measure on `S → Fin P → ℝ` matching `μ`. -/
theorem existsUnique_spatialCylinderMeasure {S : Type*} {P : ℕ}
    (μ : ∀ I : Finset S, Measure (∀ j : I, (fun _ : S ↦ Fin P → ℝ) j.1))
    [∀ I, IsProbabilityMeasure (μ I)]
    (hμ : IsProjectiveMeasureFamily (α := fun _ : S ↦ Fin P → ℝ) μ) :
    ∃! ν : Measure (∀ _ : S, Fin P → ℝ), IsProjectiveLimit ν μ :=
  MeasureTheory.existsUnique_isProjectiveLimit (α := fun _ : S ↦ Fin P → ℝ) μ hμ

/-- On a two-dimensional spatial lattice `Fin 2 → ℤ` with `0 < P` compositions, there exists an
observation field `ω₀` such that no single field transformation
`TΔs : ((Fin 2 → ℤ) → Fin P → ℝ) → ((Fin 2 → ℤ) → Fin P → ℝ)` parameterized solely by the scalar
distance `Δs = 1` can evaluate at the origin `(TΔs ω₀) 0` to `ω₀ v` for every unit-distance
neighbor `v` satisfying `(v 0)² + (v 1)² = 1`. -/
theorem not_exists_scalarShift_field {P : ℕ} (hP : 0 < P) :
    ∃ ω₀ : (Fin 2 → ℤ) → Fin P → ℝ,
      ¬ ∃ TΔs : ((Fin 2 → ℤ) → Fin P → ℝ) → ((Fin 2 → ℤ) → Fin P → ℝ),
        ∀ v : Fin 2 → ℤ, (v 0) ^ 2 + (v 1) ^ 2 = 1 → (TΔs ω₀) 0 = ω₀ v := by
  classical
  let e₀ : Fin 2 → ℤ := ![1, 0]
  let e₁ : Fin 2 → ℤ := ![0, 1]
  let ω₀ : (Fin 2 → ℤ) → Fin P → ℝ := fun v _ ↦ if v = e₀ then 1 else 0
  refine ⟨ω₀, ?_⟩
  rintro ⟨TΔs, hT⟩
  have h0 : (e₀ 0) ^ 2 + (e₀ 1) ^ 2 = 1 := by simp [e₀]
  have h1 : (e₁ 0) ^ 2 + (e₁ 1) ^ 2 = 1 := by simp [e₁]
  have heq : ω₀ e₀ = ω₀ e₁ := (hT e₀ h0).symm.trans (hT e₁ h1)
  have hne : e₁ ≠ e₀ := by
    intro h
    have := congrFun h 0
    simp [e₀, e₁] at this
  have hval := congrFun heq ⟨0, hP⟩
  simp [ω₀, hne] at hval

/-- Sitewise corollary of `not_exists_scalarShift_field`: for `0 < P`, there exists a 2D field `ω₀`
for which no single sitewise map `TΔs : (Fin P → ℝ) → (Fin P → ℝ)` sends `ω₀ 0` simultaneously to
every unit-distance neighbor `ω₀ v` (`(v 0)² + (v 1)² = 1`). -/
theorem not_exists_scalarShift_neighborhood {P : ℕ} (hP : 0 < P) :
    ∃ ω₀ : (Fin 2 → ℤ) → Fin P → ℝ,
      ¬ ∃ TΔs : (Fin P → ℝ) → (Fin P → ℝ),
        ∀ v : Fin 2 → ℤ, (v 0) ^ 2 + (v 1) ^ 2 = 1 → TΔs (ω₀ 0) = ω₀ v := by
  obtain ⟨ω₀, hω₀⟩ := not_exists_scalarShift_field hP
  exact ⟨ω₀, fun ⟨TΔs, hT⟩ ↦ hω₀ ⟨fun ω _ ↦ TΔs (ω 0), hT⟩⟩

/-- On a `d`-dimensional spatial lattice `Fin d → ℤ`, any measurable spatial reanalysis operator
`G : ((Fin d → ℤ) → Fin P → ℝ) → Fin P → ℝ` composed with directional lattice translations
`ProbabilityTheory.latticeShift s` defines a spatial stochastic process whose sample path at a
single fixed field `ω₀` reproduces `s ↦ G (latticeShift s ω₀)` across the entire lattice. -/
theorem isRealisation_latticeSpatial_dynamical {d P : ℕ}
    {G : ((Fin d → ℤ) → Fin P → ℝ) → Fin P → ℝ} (hG : Measurable G)
    (ω₀ : (Fin d → ℤ) → Fin P → ℝ) :
    IsRealisation (fun s : Fin d → ℤ ↦ fun ω ↦ G (latticeShift s ω))
      (fun s ↦ G (latticeShift s ω₀)) :=
  ⟨fun s ↦ hG.comp (measurable_latticeShift s), ω₀, fun _ ↦ rfl⟩

/-- First-order neighborhood specialization: for any center grid point `s₁ : Fin d → ℤ` and any
finite set of displacement vectors `N : Finset (Fin d → ℤ)`, the reanalysis outputs across
`{s₁ + v : v ∈ N}` form one realisation at the single shifted field `latticeShift s₁ ω₀`. -/
theorem isRealisation_neighborhoodSpatial {d P : ℕ}
    {G : ((Fin d → ℤ) → Fin P → ℝ) → Fin P → ℝ} (hG : Measurable G)
    (ω₀ : (Fin d → ℤ) → Fin P → ℝ) (s₁ : Fin d → ℤ) (N : Finset (Fin d → ℤ)) :
    IsRealisation (fun v : N ↦ fun ω ↦ G (latticeShift v.1 ω))
      (fun v : N ↦ G (latticeShift (s₁ + v.1) ω₀)) := by
  refine ⟨fun v ↦ hG.comp (measurable_latticeShift v.1), latticeShift s₁ ω₀, fun v ↦ ?_⟩
  dsimp only
  rw [latticeShift_latticeShift, add_comm]

end SpatialPerspective2

end Papers.arxiv_2304_03648
