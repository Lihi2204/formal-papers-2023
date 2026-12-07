module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake A. Soloff, Rina Foygel Barber, Rebecca
   Willett, "Bagging Provides Assumption-free Stability", arXiv:2301.12600 (v3),
   https://arxiv.org/abs/2301.12600. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2301_12600.Defs
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.Variance

/-!
# Symmetric Resampling Distributions and Covariance Bounds

Formalizes the resampling-distribution framework from Section 3.2 and Section 4.1 of
Jake A. Soloff, Rina Foygel Barber, and Rebecca Willett, *"Bagging Provides Assumption-free
Stability"*, `arXiv:2301.12600v3`.

## Main declarations

- `Papers.arxiv_2301_12600.IsSymmetricResampling`: Assumption 5 (permutation invariance of `Q_n`).
- `Papers.arxiv_2301_12600.inclusionProb`, `Papers.arxiv_2301_12600.pairInclusionProbOf`,
  `Papers.arxiv_2301_12600.negInclusionCov`: parameters `p` and `q` (Definition 6).
- `Papers.arxiv_2301_12600.IsNondegenerateResampling`: Assumption 7 (`p ∈ (0, 1)` and `q ≥ 0`).
- `Papers.arxiv_2301_12600.condResampling`: induced resampling distribution `Q_{n-1}` on
  `List (Fin (n - 1))` conditional on excluding the `n`-th observation (Equation (6)).
- `Papers.arxiv_2301_12600.derandBagging_sub_condResampling`: Step 1 leave-one-out
  expectation identity.
- `Papers.arxiv_2301_12600.variance_sum_signed_not_mem`: Step 3 variance identity for signed
  non-inclusion indicators.
- `Papers.arxiv_2301_12600.negInclusionCov_le`: positive-semidefiniteness bound
  `q ≤ p * (1 - p) / (n - 1)`.

## Source correspondence

- `src/body.tex` (`\label{assumption:symmetry}`,
  `\label{def:p-q}`, `\label{assumption:nondegeneracy}`, `\label{eqn-define-Qn-Qn1}`,
  Theorem `\label{thm:upper}` second display).
- `src/appendix.tex` (Proof of Theorem `\label{thm:upper}`,
  Steps 1 and 3).
-/

public section

namespace Papers.arxiv_2301_12600

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

attribute [local instance] listDiscreteMeasurableSpace

local instance instMeasurableSingletonClassListResampling {α : Type*} :
    MeasurableSingletonClass (List α) :=
  ⟨fun _ ↦ trivial⟩

section SymmetryAndParameters

/-- A resampling distribution `Q_n` on `List (Fin n)` is permutation-invariant:
`Q_n {r.map σ} = Q_n {r}` for every permutation `σ : Equiv.Perm (Fin n)`. -/
def IsSymmetricResampling {n : ℕ} (Q : PMF (List (Fin n))) : Prop :=
  ∀ (r : List (Fin n)) (σ : Equiv.Perm (Fin n)), Q (r.map σ) = Q r

/-- Definitional characterization of `IsSymmetricResampling`. -/
theorem isSymmetricResampling_iff {n : ℕ} (Q : PMF (List (Fin n))) :
    IsSymmetricResampling Q ↔
      ∀ (r : List (Fin n)) (σ : Equiv.Perm (Fin n)), Q (r.map σ) = Q r :=
  Iff.rfl

/-- Mapping a symmetric `PMF` along `List.map σ` leaves it unchanged. -/
theorem IsSymmetricResampling.map_list_perm {n : ℕ} {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) (σ : Equiv.Perm (Fin n)) :
    Q.map (List.map σ) = Q := by
  ext r
  rw [PMF.map_apply]
  have hinv : ∀ r' : List (Fin n), (r = r'.map σ ↔ r' = r.map σ.symm) := by
    intro r'
    constructor
    · intro h
      subst h
      simp [List.map_map]
    · intro h
      subst h
      simp [List.map_map]
  simp_rw [hinv]
  rw [tsum_ite_eq]
  have h2 : Q ((r.map σ.symm).map σ) = Q (r.map σ.symm) := hQ (r.map σ.symm) σ
  have h3 : (r.map σ.symm).map σ = r := by simp [List.map_map]
  rw [h3] at h2
  exact h2.symm

/-- Single-index inclusion probability `p = P_{r ~ Q_n}(i ∈ r)`. -/
noncomputable def inclusionProbOf {n : ℕ} (Q : PMF (List (Fin n))) (i : Fin n) : ℝ :=
  Q.toMeasure.real {r : List (Fin n) | i ∈ r}

/-- Canonical inclusion probability `p` for a resampling distribution `Q` on `List (Fin n)`. -/
noncomputable def inclusionProb {n : ℕ} (Q : PMF (List (Fin n))) : ℝ :=
  if h : 0 < n then inclusionProbOf Q ⟨0, h⟩ else 0

/-- Definitional equality for `inclusionProbOf`. -/
theorem inclusionProbOf_def {n : ℕ} (Q : PMF (List (Fin n))) (i : Fin n) :
    inclusionProbOf Q i = Q.toMeasure.real {r : List (Fin n) | i ∈ r} := by
  unfold inclusionProbOf; rfl

/-- Definitional equality for `inclusionProb`. -/
theorem inclusionProb_def {n : ℕ} (Q : PMF (List (Fin n))) :
    inclusionProb Q = if h : 0 < n then inclusionProbOf Q ⟨0, h⟩ else 0 := by
  unfold inclusionProb; rfl

/-- `inclusionProbOf` is independent of `i` under `IsSymmetricResampling`. -/
theorem IsSymmetricResampling.inclusionProbOf_eq {n : ℕ} {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) (i j : Fin n) :
    inclusionProbOf Q i = inclusionProbOf Q j := by
  classical
  let σ := Equiv.swap i j
  have hmap : Q.toMeasure.map (List.map σ) = Q.toMeasure := by
    rw [PMF.toMeasure_map (List.map σ) Q (measurable_of_countable _), hQ.map_list_perm σ]
  have hpre : (List.map σ) ⁻¹' {r : List (Fin n) | i ∈ r} = {r : List (Fin n) | j ∈ r} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨k, hk, hEq⟩
      have hkj : k = σ.symm i := by
        rw [← hEq, Equiv.symm_apply_apply]
      have hσi : σ.symm i = j := by simp [σ]
      rw [hkj, hσi] at hk
      exact hk
    · intro hj
      exact ⟨j, hj, by simp [σ]⟩
  rw [inclusionProbOf_def, inclusionProbOf_def]
  calc Q.toMeasure.real {r | i ∈ r}
      = (Q.toMeasure.map (List.map σ)).real {r | i ∈ r} := by rw [hmap]
    _ = Q.toMeasure.real ((List.map σ) ⁻¹' {r | i ∈ r}) := by
        rw [Measure.real_def, Measure.map_apply (measurable_of_countable _) .of_discrete,
          Measure.real_def]
    _ = Q.toMeasure.real {r | j ∈ r} := by rw [hpre]

/-- For a symmetric distribution, `inclusionProb Q` equals `inclusionProbOf Q i` for every `i`. -/
theorem IsSymmetricResampling.inclusionProb_eq {n : ℕ} {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) (i : Fin n) :
    inclusionProb Q = inclusionProbOf Q i := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact Fin.elim0 i)
  unfold inclusionProb
  split_ifs
  exact hQ.inclusionProbOf_eq ⟨0, hn⟩ i

/-- `inclusionProb` lies in `[0, 1]`. -/
theorem inclusionProb_mem_Icc {n : ℕ} (Q : PMF (List (Fin n))) :
    inclusionProb Q ∈ Set.Icc (0 : ℝ) 1 := by
  unfold inclusionProb
  split_ifs
  · exact ⟨measureReal_nonneg, measureReal_le_one⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Pairwise inclusion probability `P_{r ~ Q_n}(i ∈ r ∧ j ∈ r)`. -/
noncomputable def pairInclusionProbOf {n : ℕ} (Q : PMF (List (Fin n))) (i j : Fin n) : ℝ :=
  Q.toMeasure.real {r : List (Fin n) | i ∈ r ∧ j ∈ r}

/-- Definitional equality for `pairInclusionProbOf`. -/
theorem pairInclusionProbOf_def {n : ℕ} (Q : PMF (List (Fin n))) (i j : Fin n) :
    pairInclusionProbOf Q i j = Q.toMeasure.real {r : List (Fin n) | i ∈ r ∧ j ∈ r} := by
  unfold pairInclusionProbOf; rfl

/-- Pairwise inclusion probability is constant on all pairs `i ≠ j` under symmetry. -/
theorem IsSymmetricResampling.pairInclusionProbOf_eq {n : ℕ} {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) {i j i' j' : Fin n} (hij : i ≠ j) (hij' : i' ≠ j') :
    pairInclusionProbOf Q i j = pairInclusionProbOf Q i' j' := by
  classical
  have hbij : ∃ σ : Equiv.Perm (Fin n), σ i' = i ∧ σ j' = j := by
    let σ₁ := Equiv.swap i' i
    have hneq : σ₁ j' ≠ i := by
      intro heq
      apply hij'
      have := congrArg σ₁ heq
      simp only [σ₁, Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      exact this.symm
    let σ₂ := Equiv.swap (σ₁ j') j
    refine ⟨σ₂ * σ₁, ?_, ?_⟩
    · simp only [Equiv.Perm.mul_apply, σ₁, Equiv.swap_apply_left, σ₂]
      exact Equiv.swap_apply_of_ne_of_ne hneq.symm hij
    · simp [σ₂]
  obtain ⟨σ, hσi, hσj⟩ := hbij
  have hmap : Q.toMeasure.map (List.map σ) = Q.toMeasure := by
    rw [PMF.toMeasure_map (List.map σ) Q (measurable_of_countable _), hQ.map_list_perm σ]
  have hpre : (List.map σ) ⁻¹' {r : List (Fin n) | i ∈ r ∧ j ∈ r} =
      {r : List (Fin n) | i' ∈ r ∧ j' ∈ r} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨⟨k₁, hk₁, hk₁eq⟩, ⟨k₂, hk₂, hk₂eq⟩⟩
      refine ⟨?_, ?_⟩
      · have : k₁ = i' := σ.injective (hk₁eq.trans hσi.symm)
        rwa [← this]
      · have : k₂ = j' := σ.injective (hk₂eq.trans hσj.symm)
        rwa [← this]
    · rintro ⟨hi', hj'⟩
      exact ⟨⟨i', hi', hσi⟩, ⟨j', hj', hσj⟩⟩
  unfold pairInclusionProbOf
  calc Q.toMeasure.real {r | i ∈ r ∧ j ∈ r}
      = (Q.toMeasure.map (List.map σ)).real {r | i ∈ r ∧ j ∈ r} := by rw [hmap]
    _ = Q.toMeasure.real ((List.map σ) ⁻¹' {r | i ∈ r ∧ j ∈ r}) := by
        rw [Measure.real_def, Measure.map_apply (measurable_of_countable _) .of_discrete,
          Measure.real_def]
    _ = Q.toMeasure.real {r | i' ∈ r ∧ j' ∈ r} := by rw [hpre]

/-- Negative covariance parameter `q = -Cov(1_{i ∈ r}, 1_{j ∈ r}) = p^2 - P(i ∈ r ∧ j ∈ r)`
for `n ≥ 2`. -/
noncomputable def negInclusionCov {n : ℕ} (Q : PMF (List (Fin n))) : ℝ :=
  if h : 1 < n then
    (inclusionProb Q) ^ 2 - pairInclusionProbOf Q ⟨0, by omega⟩ ⟨1, h⟩
  else 0

/-- Definitional equality for `negInclusionCov`. -/
theorem negInclusionCov_def {n : ℕ} (Q : PMF (List (Fin n))) :
    negInclusionCov Q =
      if h : 1 < n then
        (inclusionProb Q) ^ 2 - pairInclusionProbOf Q ⟨0, by omega⟩ ⟨1, h⟩
      else 0 := by
  unfold negInclusionCov; rfl

/-- Under symmetry, `negInclusionCov` equals `p^2 - P(i ∈ r ∧ j ∈ r)` for every `i ≠ j`. -/
theorem IsSymmetricResampling.negInclusionCov_eq {n : ℕ} {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) {i j : Fin n} (hij : i ≠ j) :
    negInclusionCov Q = (inclusionProb Q) ^ 2 - pairInclusionProbOf Q i j := by
  have hn : 1 < n := by
    by_contra hle
    have hle' : n ≤ 1 := not_lt.mp hle
    have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hle'
    exact hij (Subsingleton.elim i j)
  unfold negInclusionCov
  split_ifs
  have hpair := hQ.pairInclusionProbOf_eq
    (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ by simp [Fin.ext_iff]) hij
  rw [hpair]

/-- Under symmetry, `negInclusionCov Q` equals `-cov[1_{i ∈ r}, 1_{j ∈ r}; Q.toMeasure]` on
Mathlib's `ProbabilityTheory.covariance` for every pair of distinct indices `i ≠ j`. -/
theorem IsSymmetricResampling.negInclusionCov_eq_neg_covariance {n : ℕ} {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) {i j : Fin n} (hij : i ≠ j) :
    negInclusionCov Q =
      -cov[fun r : List (Fin n) ↦ if i ∈ r then (1 : ℝ) else 0,
           fun r : List (Fin n) ↦ if j ∈ r then (1 : ℝ) else 0; Q.toMeasure] := by
  let ind : Fin n → List (Fin n) → ℝ := fun k r ↦ if k ∈ r then 1 else 0
  have hmem : ∀ k : Fin n, MemLp (ind k) 2 Q.toMeasure := fun k ↦
    MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun r ↦ by dsimp [ind]; split_ifs <;> simp)
  have hmean : ∀ k : Fin n, ∫ r, ind k r ∂Q.toMeasure = inclusionProb Q := fun k ↦ by
    have hset : ind k = {r : List (Fin n) | k ∈ r}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext r; dsimp [ind]; by_cases hk : k ∈ r <;> simp [hk]
    rw [hset, integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one,
      ← inclusionProbOf_def, ← hQ.inclusionProb_eq k]
  have hprod : ∫ r, (ind i * ind j) r ∂Q.toMeasure = pairInclusionProbOf Q i j := by
    have hset : ind i * ind j =
        {r : List (Fin n) | i ∈ r ∧ j ∈ r}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext r; dsimp [ind]; by_cases hi : i ∈ r <;> by_cases hj : j ∈ r <;> simp [hi, hj]
    rw [hset, integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one,
      ← pairInclusionProbOf_def]
  change negInclusionCov Q = -cov[ind i, ind j; Q.toMeasure]
  rw [covariance_eq_sub (hmem i) (hmem j), hprod, hmean i, hmean j, hQ.negInclusionCov_eq hij]
  ring

/-- Nondegeneracy of a resampling distribution `Q_n`: `p ∈ (0, 1)` and `q ≥ 0`. -/
def IsNondegenerateResampling {n : ℕ} (Q : PMF (List (Fin n))) : Prop :=
  inclusionProb Q ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 ≤ negInclusionCov Q

/-- Characterization of `IsNondegenerateResampling`. -/
theorem isNondegenerateResampling_iff {n : ℕ} (Q : PMF (List (Fin n))) :
    IsNondegenerateResampling Q ↔
      (0 < inclusionProb Q ∧ inclusionProb Q < 1) ∧ 0 ≤ negInclusionCov Q :=
  Iff.rfl

end SymmetryAndParameters

section ConditionalDistribution

/-- Lifting an `(n - 1)`-index bag to an `n`-index bag avoiding index `i` via `looIndex i`. -/
def liftLooBag {n : ℕ} (i : Fin n) (r : List (Fin (n - 1))) : List (Fin n) :=
  r.map (looIndex i)

/-- Definitional equality for `liftLooBag`. -/
theorem liftLooBag_def {n : ℕ} (i : Fin n) (r : List (Fin (n - 1))) :
    liftLooBag i r = r.map (looIndex i) := by
  unfold liftLooBag; rfl

/-- `liftLooBag i` is injective on `List (Fin (n - 1))`. -/
theorem liftLooBag_injective {n : ℕ} (i : Fin n) :
    Function.Injective (liftLooBag i) := by
  intro r₁ r₂ h
  exact List.map_injective_iff.mpr (looIndex_injective i) h

/-- A lifted bag never contains `i`. -/
@[simp]
theorem not_mem_liftLooBag {n : ℕ} (i : Fin n) (r : List (Fin (n - 1))) :
    i ∉ liftLooBag i r := by
  simp only [liftLooBag, List.mem_map, not_exists, not_and]
  intro j _ hj
  exact looIndex_ne i j hj

/-- Every bag `r : List (Fin n)` with `i ∉ r` is `liftLooBag i r'` for a unique `r'`. -/
theorem exists_liftLooBag_eq {n : ℕ} {i : Fin n} {r : List (Fin n)} (hi : i ∉ r) :
    ∃ r' : List (Fin (n - 1)), liftLooBag i r' = r := by
  refine ⟨r.pmap (fun k hk ↦ looIndexInv i k hk) (fun k hk hki ↦ hi (hki ▸ hk)), ?_⟩
  unfold liftLooBag
  rw [List.map_pmap]
  refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
  simp only [List.getElem_pmap]
  exact looIndex_looIndexInv (fun hki ↦ hi (by
    have hmem : r[idx] ∈ r := r.getElem_mem h2
    rwa [hki] at hmem))

/-- Relates `bagDataset (looDataset D i) r'` to `bagDataset D (liftLooBag i r')`. -/
theorem derandCondExp_bagDataset_liftLooBag {𝒳 : Type*} {𝒴 : Type*} {n : ℕ}
    (A : LearningAlg 𝒳 𝒴) (D : Fin n → 𝒳 × 𝒴) (i : Fin n)
    (r' : List (Fin (n - 1))) (x : 𝒳) :
    derandCondExp (A := A) (bagDataset D (liftLooBag i r')) x =
      derandCondExp (A := A) (bagDataset (looDataset D i) r') x := by
  have hlen : (liftLooBag i r').length = r'.length := by
    rw [liftLooBag_def, List.length_map]
  have hfun : ∀ m (hm : m = r'.length)
      (f : Fin m → 𝒳 × 𝒴) (hf : ∀ (j : Fin m), f j = D (looIndex i r'[j.1])),
      derandCondExp (A := A) f x = derandCondExp (A := A) (bagDataset (looDataset D i) r') x := by
    rintro m rfl f hf
    congr 1
    ext j <;> simp [hf j, bagDataset_apply, looDataset_apply]
  refine hfun (liftLooBag i r').length hlen (bagDataset D (liftLooBag i r')) fun j ↦ ?_
  rw [bagDataset_apply]
  simp only [liftLooBag_def]
  congr 1
  exact List.getElem_map (f := looIndex i) (l := r') (i := j.1)

/-- For symmetric `Q`, the sum of `(Q (liftLooBag i r')).toReal` over `r'` equals `1 - p`. -/
theorem tsum_liftLooBag_eq_one_sub_p {n : ℕ} {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) (i : Fin n) :
    (∑' r' : List (Fin (n - 1)), (Q (liftLooBag i r')).toReal) = 1 - inclusionProb Q := by
  have hi_prob : Q.toMeasure.real {r : List (Fin n) | i ∉ r} = 1 - inclusionProb Q := by
    rw [hQ.inclusionProb_eq i, inclusionProbOf_def]
    have hcompl : {r : List (Fin n) | i ∉ r} = {r : List (Fin n) | i ∈ r}ᶜ := rfl
    rw [hcompl, measureReal_compl .of_discrete, probReal_univ]
  have hmeas : Q.toMeasure {r : List (Fin n) | i ∉ r} =
      ∑' r' : List (Fin (n - 1)), Q (liftLooBag i r') := by
    have hset : {r : List (Fin n) | i ∉ r} = Set.range (liftLooBag i) := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · exact exists_liftLooBag_eq
      · rintro ⟨r', rfl⟩
        exact not_mem_liftLooBag i r'
    rw [hset, ← Set.iUnion_singleton_eq_range,
      measure_iUnion (fun r₁ r₂ hne ↦ Set.disjoint_singleton.mpr
        (fun heq ↦ hne (liftLooBag_injective i heq))) (fun _ ↦ .of_discrete)]
    refine tsum_congr fun r' ↦ PMF.toMeasure_apply_singleton Q _ .of_discrete
  have hsum : Q.toMeasure.real {r : List (Fin n) | i ∉ r} =
      ∑' r' : List (Fin (n - 1)), (Q (liftLooBag i r')).toReal := by
    rw [Measure.real_def, hmeas, ENNReal.tsum_toReal_eq (fun r' ↦ Q.apply_ne_top _)]
  linarith

/-- For symmetric `Q`, `∑' r' : List (Fin (n - 1)), Q (liftLooBag i r') ≠ 0` when `p < 1`. -/
theorem tsum_liftLooBag_ne_zero {n : ℕ} {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) (hp : inclusionProb Q < 1) (i : Fin n) :
    (∑' r' : List (Fin (n - 1)), Q (liftLooBag i r')) ≠ 0 := by
  intro hzero
  have hr : (∑' r' : List (Fin (n - 1)), (Q (liftLooBag i r')).toReal) = 0 := by
    have : ∀ r', Q (liftLooBag i r') = 0 := fun r' ↦ tsum_eq_zero_iff.mp hzero r'
    simp [this]
  rw [tsum_liftLooBag_eq_one_sub_p hQ i] at hr
  linarith

/-- Resampling distribution `Q_{n-1}` on `List (Fin (n - 1))` conditional on excluding `i`
(normalized along `liftLooBag i`, defined via `PMF.normalize`). -/
noncomputable def condResamplingAt {n : ℕ} (Q : PMF (List (Fin n))) (i : Fin n)
    (h0 : (∑' r' : List (Fin (n - 1)), Q (liftLooBag i r')) ≠ 0) :
    PMF (List (Fin (n - 1))) :=
  PMF.normalize (fun r' ↦ Q (liftLooBag i r')) h0 (by
    have hle : (∑' r' : List (Fin (n - 1)), Q (liftLooBag i r')) ≤ ∑' r : List (Fin n), Q r :=
      tsum_comp_le_tsum_of_injective (liftLooBag_injective i) Q
    rw [PMF.tsum_coe] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle)

/-- Induced resampling distribution `Q_{n-1}` on `List (Fin (n - 1))` conditional on avoiding the
`n`-th observation. -/
noncomputable def condResampling {n : ℕ} (Q : PMF (List (Fin n)))
    (hQ : IsSymmetricResampling Q) (hn : 0 < n) (hp : inclusionProb Q < 1) :
    PMF (List (Fin (n - 1))) :=
  condResamplingAt Q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    (tsum_liftLooBag_ne_zero hQ hp ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)

/-- For symmetric `Q`, `condResamplingAt Q i` equals `condResamplingAt Q j` for any `i, j`. -/
theorem IsSymmetricResampling.condResamplingAt_eq {n : ℕ} {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) (i j : Fin n)
    (hi : (∑' r' : List (Fin (n - 1)), Q (liftLooBag i r')) ≠ 0)
    (hj : (∑' r' : List (Fin (n - 1)), Q (liftLooBag j r')) ≠ 0) :
    condResamplingAt Q i hi = condResamplingAt Q j hj := by
  classical
  let σfun : Fin n → Fin n := fun k ↦
    if hk : k = j then i else looIndex i (looIndexInv j k hk)
  have hσ_inj : Function.Injective σfun := by
    intro a b hab
    dsimp only [σfun] at hab
    split_ifs at hab with ha hb hb
    · exact ha.trans hb.symm
    · exact absurd hab.symm (looIndex_ne i _)
    · exact absurd hab (looIndex_ne i _)
    · have h1 := looIndex_injective i hab
      have h2 := congrArg (looIndex j) h1
      simpa only [looIndex_looIndexInv] using h2
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
  have hσ_eq : ∀ r' : List (Fin (n - 1)), (liftLooBag j r').map σ = liftLooBag i r' := by
    intro r'
    simp only [liftLooBag, List.map_map]
    refine List.map_congr_left fun k _ ↦ ?_
    change σ (looIndex j k) = looIndex i k
    simp only [σ, Equiv.ofBijective_apply, σfun]
    split_ifs with h
    · exact absurd h (looIndex_ne j k)
    · simp only [looIndexInv_looIndex]
  have hQ_eq : ∀ r' : List (Fin (n - 1)), Q (liftLooBag j r') = Q (liftLooBag i r') := by
    intro r'
    rw [← hσ_eq r', hQ]
  ext r'
  simp only [condResamplingAt, PMF.normalize_apply, hQ_eq]

/-- Formula for `(condResampling Q hQ hn hp r').toReal` as
`(Q (liftLooBag i r')).toReal / (1 - p)` for any index `i : Fin n` when `Q` is symmetric. -/
theorem condResampling_toReal_eq {n : ℕ} {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) (hn : 0 < n) (hp : inclusionProb Q < 1)
    (i : Fin n) (r' : List (Fin (n - 1))) :
    (condResampling Q hQ hn hp r').toReal =
      (Q (liftLooBag i r')).toReal / (1 - inclusionProb Q) := by
  have hi0 := tsum_liftLooBag_ne_zero hQ hp i
  rw [condResampling, hQ.condResamplingAt_eq ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ i _ hi0]
  simp only [condResamplingAt, PMF.normalize_apply]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.tsum_toReal_eq (fun r₀ ↦ Q.apply_ne_top _),
    tsum_liftLooBag_eq_one_sub_p hQ i, div_eq_mul_inv]

/-- Summability of `(Q r).toReal * ‖f r‖` for any `Q.toMeasure`-integrable function `f`. -/
theorem summable_pmf_mul_norm_of_integrable {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (Q : PMF α) {f : α → ℝ} (hf : Integrable f Q.toMeasure) :
    Summable fun r : α ↦ (Q r).toReal * ‖f r‖ := by
  have hsum : Measure.sum (fun r : α ↦ (Q r) • Measure.dirac r) = Q.toMeasure := by
    ext s hs
    rw [Measure.sum_apply _ hs, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hs,
      PMF.toOuterMeasure_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    refine tsum_congr fun r ↦ ?_
    by_cases hr : r ∈ s <;> simp [hr]
  rw [← hsum] at hf
  exact (integrable_sum_dirac_iff (fun r ↦ Q.apply_ne_top r)).mp hf

/-- Summability of `(Q r).toReal` on any countable `PMF`. -/
theorem summable_pmf_toReal {α : Type*} [Countable α] (Q : PMF α) :
    Summable fun r : α ↦ (Q r).toReal := by
  classical
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  simpa using summable_pmf_mul_norm_of_integrable Q (integrable_const (1 : ℝ))

/-- A function `f` on `List (Fin (n - 1))` lifted along `liftLooBag i` is integrable under
`condResampling Q hQ hn hp` whenever `g` on `List (Fin n)` is integrable under `Q`. -/
theorem integrable_condResampling_of_integrable {n : ℕ} {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) (hn : 0 < n) (hp : inclusionProb Q < 1)
    (i : Fin n) {f : List (Fin (n - 1)) → ℝ} {g : List (Fin n) → ℝ}
    (hg : Integrable g Q.toMeasure) (hfg : ∀ r', f r' = g (liftLooBag i r')) :
    Integrable f (condResampling Q hQ hn hp).toMeasure := by
  have hQ_summ : Summable fun r : List (Fin n) ↦ (Q r).toReal * ‖g r‖ :=
    summable_pmf_mul_norm_of_integrable Q hg
  have hsub_summ : Summable fun r' : List (Fin (n - 1)) ↦
      (Q (liftLooBag i r')).toReal * ‖g (liftLooBag i r')‖ :=
    hQ_summ.comp_injective (liftLooBag_injective i)
  have hcond_summ : Summable fun r' : List (Fin (n - 1)) ↦
      ((condResampling Q hQ hn hp) r').toReal * ‖f r'‖ := by
    have hfun : (fun r' : List (Fin (n - 1)) ↦
        ((condResampling Q hQ hn hp) r').toReal * ‖f r'‖) =
        fun r' ↦ (1 - inclusionProb Q)⁻¹ *
          ((Q (liftLooBag i r')).toReal * ‖g (liftLooBag i r')‖) := by
      ext r'
      rw [condResampling_toReal_eq hQ hn hp i r', hfg r', div_eq_mul_inv]
      ring
    rw [hfun]
    exact hsub_summ.mul_left _
  have hsum : Measure.sum (fun r' : List (Fin (n - 1)) ↦
      ((condResampling Q hQ hn hp) r') • Measure.dirac r') =
      (condResampling Q hQ hn hp).toMeasure := by
    ext s hs
    rw [Measure.sum_apply _ hs, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hs,
      PMF.toOuterMeasure_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    refine tsum_congr fun r' ↦ ?_
    by_cases hr' : r' ∈ s <;> simp [hr']
  rw [← hsum]
  exact integrable_sum_dirac (fun r' ↦ (condResampling Q hQ hn hp).apply_ne_top r') hcond_summ

private lemma integrable_mul_indicator_prop {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α]
    {μ : Measure α} {g : α → ℝ} (hg : Integrable g μ) (P : α → Prop) [DecidablePred P] :
    Integrable (fun r ↦ g r * (if P r then (1 : ℝ) else 0)) μ := by
  have heq : (fun r ↦ g r * (if P r then (1 : ℝ) else 0)) =
      (fun r ↦ (if P r then (1 : ℝ) else 0) * g r) := by
    ext r; ring
  rw [heq]
  have haes : AEStronglyMeasurable (fun r ↦ if P r then (1 : ℝ) else 0) μ :=
    (measurable_of_countable (fun r ↦ if P r then (1 : ℝ) else 0)).aestronglyMeasurable
  exact hg.bdd_mul (c := (1 : ℝ)) haes (ae_of_all μ fun r ↦ by split_ifs <;> norm_num)

/-- Leave-one-out expectation decomposition for `derandBagging`:
`ŷ - ŷ^{\setminus i} = (1 - p)⁻¹ * E_{r ~ Q_n}[(ŷ - ŷ^{(r)}) * 1_{i ∉ r}]`. -/
theorem derandBagging_sub_condResampling {𝒳 : Type*} {𝒴 : Type*} {n : ℕ}
    {A : LearningAlg 𝒳 𝒴} {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) (hn : 0 < n) (hp : inclusionProb Q < 1)
    (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) (i : Fin n)
    (hInt : Integrable (fun r ↦ derandCondExp (A := A) (bagDataset D r) x) Q.toMeasure) :
    derandBagging (A := A) Q D x -
        derandBagging (A := A) (condResampling Q hQ hn hp) (looDataset D i) x =
      (1 - inclusionProb Q)⁻¹ *
        ∫ r, (derandBagging (A := A) Q D x - derandCondExp (A := A) (bagDataset D r) x) *
          (if i ∉ r then (1 : ℝ) else 0) ∂Q.toMeasure := by
  classical
  set p : ℝ := inclusionProb Q
  set ybar : ℝ := derandBagging (A := A) Q D x
  have hp1 : 1 - p ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hSumm_y : Summable fun r : List (Fin n) ↦
      (Q r).toReal * derandCondExp (A := A) (bagDataset D r) x := by
    refine Summable.of_norm ?_
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
      summable_pmf_mul_norm_of_integrable Q hInt
  have hSumm_lift : Summable fun r' : List (Fin (n - 1)) ↦
      (Q (liftLooBag i r')).toReal * derandCondExp (A := A) (bagDataset D (liftLooBag i r')) x :=
    hSumm_y.comp_injective (liftLooBag_injective i)
  have hSumm_q : Summable fun r' : List (Fin (n - 1)) ↦ (Q (liftLooBag i r')).toReal :=
    (summable_pmf_toReal Q).comp_injective (liftLooBag_injective i)
  have hy_loo :
      derandBagging (A := A) (condResampling Q hQ hn hp) (looDataset D i) x =
        (1 - p)⁻¹ * ∑' r' : List (Fin (n - 1)),
          (Q (liftLooBag i r')).toReal *
            derandCondExp (A := A) (bagDataset D (liftLooBag i r')) x := by
    rw [derandBagging_def]
    have hterm : (fun r' : List (Fin (n - 1)) ↦
        (condResampling Q hQ hn hp r').toReal *
          derandCondExp (A := A) (bagDataset (looDataset D i) r') x) =
        fun r' ↦ (1 - p)⁻¹ * ((Q (liftLooBag i r')).toReal *
          derandCondExp (A := A) (bagDataset D (liftLooBag i r')) x) := by
      ext r'
      rw [condResampling_toReal_eq hQ hn hp i r',
        derandCondExp_bagDataset_liftLooBag A D i r' x, div_eq_mul_inv]
      ring
    rw [hterm, tsum_mul_left]
  have hInt_ind : Integrable
      (fun r ↦ (ybar - derandCondExp (A := A) (bagDataset D r) x) *
        (if i ∉ r then (1 : ℝ) else 0)) Q.toMeasure :=
    integrable_mul_indicator_prop ((integrable_const ybar).sub hInt) (fun r ↦ i ∉ r)
  have hInt_eq :
      ∫ r, (ybar - derandCondExp (A := A) (bagDataset D r) x) *
          (if i ∉ r then (1 : ℝ) else 0) ∂Q.toMeasure =
        ∑' r' : List (Fin (n - 1)),
          (Q (liftLooBag i r')).toReal *
            (ybar - derandCondExp (A := A) (bagDataset D (liftLooBag i r')) x) := by
    rw [PMF.integral_eq_tsum Q _ hInt_ind]
    simp_rw [smul_eq_mul]
    have hterm0 : ∀ r : List (Fin n), r ∉ Set.range (liftLooBag i) →
        (Q r).toReal * ((ybar - derandCondExp (A := A) (bagDataset D r) x) *
          (if i ∉ r then (1 : ℝ) else 0)) = 0 := by
      intro r hr
      have hir : i ∈ r := by
        by_contra hni
        obtain ⟨r', rfl⟩ := exists_liftLooBag_eq hni
        exact hr ⟨r', rfl⟩
      simp [hir]
    refine (Function.Injective.tsum_eq (liftLooBag_injective i) ?_).symm.trans ?_
    · intro r hr
      by_contra hnot
      exact hr (hterm0 r hnot)
    · refine tsum_congr fun r' ↦ ?_
      simp [not_mem_liftLooBag i r']
  have htsum_split :
      (∑' r' : List (Fin (n - 1)), (Q (liftLooBag i r')).toReal *
          (ybar - derandCondExp (A := A) (bagDataset D (liftLooBag i r')) x)) =
        ybar * (1 - p) - ∑' r' : List (Fin (n - 1)),
          (Q (liftLooBag i r')).toReal *
            derandCondExp (A := A) (bagDataset D (liftLooBag i r')) x := by
    have hmul : (fun r' : List (Fin (n - 1)) ↦ (Q (liftLooBag i r')).toReal *
        (ybar - derandCondExp (A := A) (bagDataset D (liftLooBag i r')) x)) =
        fun r' ↦ (Q (liftLooBag i r')).toReal * ybar -
          (Q (liftLooBag i r')).toReal *
            derandCondExp (A := A) (bagDataset D (liftLooBag i r')) x := by
      ext r'; ring
    rw [hmul, (hSumm_q.mul_right ybar).tsum_sub hSumm_lift, tsum_mul_right,
      tsum_liftLooBag_eq_one_sub_p hQ i]
    ring
  rw [hy_loo, hInt_eq, htsum_split]
  field_simp [hp1]

/-- Convex-combination identity for derandomized bagging:
`ŷ = p * ŷ^i + (1 - p) * ŷ^{\setminus i}` where
`p * ŷ^i = E[ŷ^{(r)} * 1_{i ∈ r}]`. -/
theorem derandBagging_eq_p_mul_add_one_sub_p {𝒳 : Type*} {𝒴 : Type*} {n : ℕ}
    {A : LearningAlg 𝒳 𝒴} {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) (hn : 0 < n) (hp : inclusionProb Q < 1)
    (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) (i : Fin n)
    (hInt : Integrable (fun r ↦ derandCondExp (A := A) (bagDataset D r) x) Q.toMeasure) :
    (1 - inclusionProb Q) *
        derandBagging (A := A) (condResampling Q hQ hn hp) (looDataset D i) x +
      ∫ r, derandCondExp (A := A) (bagDataset D r) x *
        (if i ∈ r then (1 : ℝ) else 0) ∂Q.toMeasure =
      derandBagging (A := A) Q D x := by
  classical
  have hsub := derandBagging_sub_condResampling hQ hn hp D x i hInt
  have hp1 : 1 - inclusionProb Q ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hind : Integrable (fun r ↦ derandCondExp (A := A) (bagDataset D r) x *
      (if i ∉ r then (1 : ℝ) else 0)) Q.toMeasure :=
    integrable_mul_indicator_prop hInt (fun r ↦ i ∉ r)
  have hind_in : Integrable (fun r ↦ derandCondExp (A := A) (bagDataset D r) x *
      (if i ∈ r then (1 : ℝ) else 0)) Q.toMeasure :=
    integrable_mul_indicator_prop hInt (fun r ↦ i ∈ r)
  have hconst_ind : Integrable (fun r : List (Fin n) ↦
      derandBagging (A := A) Q D x * (if i ∉ r then (1 : ℝ) else 0)) Q.toMeasure :=
    integrable_mul_indicator_prop (integrable_const _) (fun r ↦ i ∉ r)
  have hrew : (fun r : List (Fin n) ↦
      (derandBagging (A := A) Q D x - derandCondExp (A := A) (bagDataset D r) x) *
        (if i ∉ r then (1 : ℝ) else 0)) =
      fun r ↦ derandBagging (A := A) Q D x * (if i ∉ r then (1 : ℝ) else 0) -
        derandCondExp (A := A) (bagDataset D r) x * (if i ∉ r then (1 : ℝ) else 0) := by
    ext r; ring
  have hint_ind :
      ∫ r, (if i ∉ r then (1 : ℝ) else 0) ∂Q.toMeasure = 1 - inclusionProb Q := by
    have hset : (fun r : List (Fin n) ↦ if i ∉ r then (1 : ℝ) else 0) =
        {r : List (Fin n) | i ∉ r}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext r
      by_cases hr : i ∉ r <;> simp [hr]
    rw [hset, integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one,
      hQ.inclusionProb_eq i, inclusionProbOf_def]
    have hcompl : {r : List (Fin n) | i ∉ r} = {r : List (Fin n) | i ∈ r}ᶜ := rfl
    rw [hcompl, measureReal_compl .of_discrete, probReal_univ]
  have hsum_in_out :
      (∫ r, derandCondExp (A := A) (bagDataset D r) x *
          (if i ∈ r then (1 : ℝ) else 0) ∂Q.toMeasure) +
        (∫ r, derandCondExp (A := A) (bagDataset D r) x *
          (if i ∉ r then (1 : ℝ) else 0) ∂Q.toMeasure) =
        derandBagging (A := A) Q D x := by
    rw [← integral_add hind_in hind]
    have hadd : (fun a : List (Fin n) ↦
        derandCondExp (A := A) (bagDataset D a) x * (if i ∈ a then (1 : ℝ) else 0) +
          derandCondExp (A := A) (bagDataset D a) x * (if i ∉ a then (1 : ℝ) else 0)) =
        fun a ↦ derandCondExp (A := A) (bagDataset D a) x := by
      ext r
      by_cases hr : i ∈ r <;> simp [hr]
    rw [hadd, ← derandBagging_eq_integral A Q D x hInt]
  rw [hrew, integral_sub hconst_ind hind, integral_const_mul, hint_ind] at hsub
  have hmul : (1 - inclusionProb Q) *
      (derandBagging (A := A) Q D x -
        derandBagging (A := A) (condResampling Q hQ hn hp) (looDataset D i) x) =
      derandBagging (A := A) Q D x * (1 - inclusionProb Q) -
        ∫ r, derandCondExp (A := A) (bagDataset D r) x *
          (if i ∉ r then (1 : ℝ) else 0) ∂Q.toMeasure := by
    rw [hsub, mul_inv_cancel_left₀ hp1]
  linarith

end ConditionalDistribution

section IndicatorVariance

/-- Single non-inclusion indicator integral: `E[1_{i ∉ r}] = 1 - p`. -/
theorem integral_indicator_not_mem {n : ℕ} {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) (i : Fin n) :
    ∫ r : List (Fin n), (if i ∉ r then (1 : ℝ) else 0) ∂Q.toMeasure = 1 - inclusionProb Q := by
  have hset : (fun r : List (Fin n) ↦ if i ∉ r then (1 : ℝ) else 0) =
      {r : List (Fin n) | i ∉ r}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext r; by_cases hr : i ∉ r <;> simp [hr]
  rw [hset, integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one,
    hQ.inclusionProb_eq i, inclusionProbOf_def]
  have hcompl : {r : List (Fin n) | i ∉ r} = {r : List (Fin n) | i ∈ r}ᶜ := rfl
  rw [hcompl, measureReal_compl .of_discrete, probReal_univ]

/-- Pairwise non-inclusion indicator probability: `P(i ∉ r ∧ j ∉ r) = (1 - p)^2 - q`
for `i ≠ j`. -/
theorem integral_indicator_not_mem_mul {n : ℕ} {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) {i j : Fin n} (hij : i ≠ j) :
    ∫ r : List (Fin n),
        (if i ∉ r then (1 : ℝ) else 0) * (if j ∉ r then (1 : ℝ) else 0) ∂Q.toMeasure =
      (1 - inclusionProb Q) ^ 2 - negInclusionCov Q := by
  have hset : (fun r : List (Fin n) ↦
      (if i ∉ r then (1 : ℝ) else 0) * (if j ∉ r then (1 : ℝ) else 0)) =
      {r : List (Fin n) | i ∉ r ∧ j ∉ r}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext r
    by_cases hi : i ∉ r <;> by_cases hj : j ∉ r <;> simp [hi, hj]
  rw [hset, integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one]
  let A : Set (List (Fin n)) := {r | i ∈ r}
  let B : Set (List (Fin n)) := {r | j ∈ r}
  have hcompl : {r : List (Fin n) | i ∉ r ∧ j ∉ r} = (A ∪ B)ᶜ := by
    ext r
    simp [A, B]
  rw [hcompl, measureReal_compl .of_discrete, probReal_univ]
  have hunion : Q.toMeasure.real (A ∪ B) + Q.toMeasure.real (A ∩ B) =
      Q.toMeasure.real A + Q.toMeasure.real B :=
    measureReal_union_add_inter .of_discrete
  have hA : Q.toMeasure.real A = inclusionProb Q := by
    rw [hQ.inclusionProb_eq i, inclusionProbOf_def]
  have hB : Q.toMeasure.real B = inclusionProb Q := by
    rw [hQ.inclusionProb_eq j, inclusionProbOf_def]
  have hAB : Q.toMeasure.real (A ∩ B) = pairInclusionProbOf Q i j := rfl
  have hq := hQ.negInclusionCov_eq hij
  linarith

/-- Variance of a weighted sum `∑ i, s i * 1_{i ∉ r}` under symmetric `Q`:
`Var(∑ i, s i * 1_{i ∉ r}) = (p(1 - p) + q) * ∑ i, (s i)^2 - q * (∑ i, s i)^2`. -/
theorem variance_sum_signed_not_mem {n : ℕ} {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) (s : Fin n → ℝ) :
    Var[fun r : List (Fin n) ↦ ∑ i : Fin n, s i * (if i ∉ r then (1 : ℝ) else 0);
        Q.toMeasure] =
      (inclusionProb Q * (1 - inclusionProb Q) + negInclusionCov Q) * ∑ i : Fin n, s i ^ 2 -
        negInclusionCov Q * (∑ i : Fin n, s i) ^ 2 := by
  classical
  set p := inclusionProb Q
  set q := negInclusionCov Q
  let f : List (Fin n) → ℝ := fun r ↦ ∑ i : Fin n, s i * (if i ∉ r then (1 : ℝ) else 0)
  have hf_bdd : ∀ r : List (Fin n), |f r| ≤ ∑ i : Fin n, |s i| := fun r ↦ by
    calc |∑ i : Fin n, s i * (if i ∉ r then (1 : ℝ) else 0)|
        ≤ ∑ i : Fin n, |s i * (if i ∉ r then (1 : ℝ) else 0)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, |s i| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          by_cases hi : i ∉ r <;> simp [hi]
  have hf_memLp : MemLp f 2 Q.toMeasure := by
    refine MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable
      (∑ i : Fin n, |s i|) (ae_of_all Q.toMeasure fun r ↦ ?_)
    simpa [Real.norm_eq_abs] using hf_bdd r
  rw [variance_eq_sub hf_memLp]
  have hmean : ∫ r, f r ∂Q.toMeasure = (1 - p) * ∑ i : Fin n, s i := by
    have hterm_int : ∀ i ∈ Finset.univ, Integrable
        (fun r : List (Fin n) ↦ s i * (if i ∉ r then (1 : ℝ) else 0)) Q.toMeasure := by
      intro i _
      refine Integrable.const_mul ?_ (s i)
      refine Integrable.of_mem_Icc 0 1 (measurable_of_countable _).aemeasurable
        (ae_of_all Q.toMeasure fun r ↦ by split_ifs <;> norm_num)
    simp only [f]
    rw [integral_finsetSum _ hterm_int]
    have hsum_term : ∀ i : Fin n,
        ∫ r, s i * (if i ∉ r then (1 : ℝ) else 0) ∂Q.toMeasure = s i * (1 - p) := by
      intro i
      rw [integral_const_mul, integral_indicator_not_mem hQ i]
    simp_rw [hsum_term, ← Finset.sum_mul]
    ring
  have hsq : ∫ r, (f r) ^ 2 ∂Q.toMeasure =
      ∑ i : Fin n, s i ^ 2 * (1 - p) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, s i * s j * ((1 - p) ^ 2 - q) := by
    have hterm_sq_int : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ,
        Integrable (fun r : List (Fin n) ↦
          s i * s j * ((if i ∉ r then (1 : ℝ) else 0) * (if j ∉ r then (1 : ℝ) else 0)))
          Q.toMeasure := by
      intro i _ j _
      refine Integrable.const_mul ?_ (s i * s j)
      refine Integrable.of_mem_Icc 0 1 (measurable_of_countable _).aemeasurable
        (ae_of_all Q.toMeasure fun r ↦ by split_ifs <;> norm_num)
    have hf2_eq : (fun r : List (Fin n) ↦ (f r) ^ 2) =
        fun r ↦ ∑ i : Fin n, ∑ j : Fin n,
          s i * s j * ((if i ∉ r then (1 : ℝ) else 0) * (if j ∉ r then (1 : ℝ) else 0)) := by
      ext r
      simp only [f, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    change ∫ r, (f r) ^ 2 ∂Q.toMeasure = _
    rw [hf2_eq, integral_finsetSum _ (fun i hi ↦
      integrable_finsetSum _ (fun j hj ↦ hterm_sq_int i hi j hj))]
    have hinner : ∀ i : Fin n,
        (∫ r, ∑ j : Fin n, s i * s j *
          ((if i ∉ r then (1 : ℝ) else 0) * (if j ∉ r then (1 : ℝ) else 0)) ∂Q.toMeasure) =
          s i ^ 2 * (1 - p) +
            ∑ j ∈ Finset.univ.erase i, s i * s j * ((1 - p) ^ 2 - q) := by
      intro i
      rw [integral_finsetSum _ (fun j hj ↦ hterm_sq_int i (Finset.mem_univ i) j hj),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · rw [integral_const_mul]
        have hself : (fun r : List (Fin n) ↦
            (if i ∉ r then (1 : ℝ) else 0) * (if i ∉ r then (1 : ℝ) else 0)) =
            fun r ↦ if i ∉ r then (1 : ℝ) else 0 := by
          ext r; by_cases hi : i ∉ r <;> simp [hi]
        rw [hself, integral_indicator_not_mem hQ i, sq]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        rw [integral_const_mul, integral_indicator_not_mem_mul hQ hij]
    simp_rw [hinner, Finset.sum_add_distrib]
  have hoff : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, s i * s j) =
      (∑ i : Fin n, s i) ^ 2 - ∑ i : Fin n, s i ^ 2 := by
    have hfull : (∑ i : Fin n, s i) ^ 2 =
        ∑ i : Fin n, s i ^ 2 + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, s i * s j := by
      rw [sq, Finset.sum_mul]
      have hpart : ∀ i : Fin n, s i * ∑ j : Fin n, s j =
          s i ^ 2 + ∑ j ∈ Finset.univ.erase i, s i * s j := by
        intro i
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sq]
      simp_rw [hpart, Finset.sum_add_distrib]
    linarith
  have hsum_off : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, s i * s j * ((1 - p) ^ 2 - q)) =
      ((1 - p) ^ 2 - q) * ((∑ i : Fin n, s i) ^ 2 - ∑ i : Fin n, s i ^ 2) := by
    simp_rw [← Finset.sum_mul]
    rw [hoff]
    ring
  change ∫ r, (f r) ^ 2 ∂Q.toMeasure - (∫ r, f r ∂Q.toMeasure) ^ 2 = _
  rw [hsq, hmean, hsum_off, ← Finset.sum_mul]
  ring

/-- Upper bound `q ≤ p * (1 - p) / (n - 1)` from nonnegativity of the variance of
`∑ i, 1_{i ∉ r}`. -/
theorem negInclusionCov_le {n : ℕ} (hn : 1 < n) {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) :
    negInclusionCov Q ≤ inclusionProb Q * (1 - inclusionProb Q) / (n - 1 : ℝ) := by
  have hvar_nn : 0 ≤ Var[fun r : List (Fin n) ↦
      ∑ i : Fin n, (1 : ℝ) * (if i ∉ r then (1 : ℝ) else 0); Q.toMeasure] :=
    variance_nonneg _ _
  rw [variance_sum_signed_not_mem hQ (fun _ : Fin n ↦ (1 : ℝ))] at hvar_nn
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hvar_nn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
    linarith
  have hmul : (n : ℝ) * ((n : ℝ) - 1) * negInclusionCov Q ≤
      (n : ℝ) * (inclusionProb Q * (1 - inclusionProb Q)) := by
    nlinarith
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hn)
  rw [le_div_iff₀ hn1]
  nlinarith

/-- Variance-bound consequence: when `1 < n`, `p < 1`,
`(p / (1 - p) + q / (1 - p)^2) / (4n) ≤ p / (4 (n - 1) (1 - p))`. -/
theorem inv_n_mul_p_div_add_q_div_le {n : ℕ} (hn : 1 < n) {Q : PMF (List (Fin n))}
    (hQ : IsSymmetricResampling Q) (hp1 : inclusionProb Q < 1) :
    (1 / (4 * (n : ℝ))) *
        (inclusionProb Q / (1 - inclusionProb Q) +
          negInclusionCov Q / (1 - inclusionProb Q) ^ 2) ≤
      (1 / (4 * ((n : ℝ) - 1))) * (inclusionProb Q / (1 - inclusionProb Q)) := by
  have hq := negInclusionCov_le hn hQ
  have h1p : 0 < 1 - inclusionProb Q := sub_pos.mpr hp1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hn)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
    linarith
  have h1 : negInclusionCov Q / (1 - inclusionProb Q) ^ 2 ≤
      inclusionProb Q / ((n - 1 : ℝ) * (1 - inclusionProb Q)) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos h1p) (mul_pos hn1 h1p)]
    have hq' : negInclusionCov Q * ((n : ℝ) - 1) ≤ inclusionProb Q * (1 - inclusionProb Q) :=
      (le_div_iff₀ hn1).mp hq
    nlinarith
  have h2 : inclusionProb Q / (1 - inclusionProb Q) +
      negInclusionCov Q / (1 - inclusionProb Q) ^ 2 ≤
      ((n : ℝ) / ((n : ℝ) - 1)) * (inclusionProb Q / (1 - inclusionProb Q)) := by
    calc inclusionProb Q / (1 - inclusionProb Q) + negInclusionCov Q / (1 - inclusionProb Q) ^ 2
        ≤ inclusionProb Q / (1 - inclusionProb Q) +
            inclusionProb Q / ((n - 1 : ℝ) * (1 - inclusionProb Q)) := by linarith
      _ = ((n : ℝ) / ((n : ℝ) - 1)) * (inclusionProb Q / (1 - inclusionProb Q)) := by
          field_simp [h1p.ne', hn1.ne']
          ring
  calc (1 / (4 * (n : ℝ))) *
        (inclusionProb Q / (1 - inclusionProb Q) + negInclusionCov Q / (1 - inclusionProb Q) ^ 2)
      ≤ (1 / (4 * (n : ℝ))) *
          (((n : ℝ) / ((n : ℝ) - 1)) * (inclusionProb Q / (1 - inclusionProb Q))) := by
        gcongr
    _ = (1 / (4 * ((n : ℝ) - 1))) * (inclusionProb Q / (1 - inclusionProb Q)) := by
        field_simp [hn0.ne', hn1.ne', h1p.ne']

end IndicatorVariance

end Papers.arxiv_2301_12600
